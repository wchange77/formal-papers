module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hölder-Smoothness Classes and Localized Disjoint-Ball Sums

This module develops the smoothness and Euclidean-space primitives for nonparametric estimation of
ordinary differential equations (`arXiv:2407.14993v1`): strict integer floor operations, coordinate
and codimension-one Euclidean projections, scaled hypercubes, iterated Fréchet and directional
derivatives, scalar and vector-valued Hölder-smoothness classes, and scaling and disjoint-ball
summation laws for localized perturbations.

## Main declarations

* `strictFloor`, `strictFloorNat`: largest integer (and natural number for `x > 0`) strictly
  smaller than `x : ℝ`.
* `basisVec`, `coordProj`, `deleteCoordProj`: standard unit basis vectors, coordinate projections,
  and codimension-one projections on `EuclideanSpace ℝ (Fin d)`.
* `scaledCube`, `unitCube`: hypercubes `[0, R]^d` and `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)` with
  compactness, measurability, and Lebesgue volume formulas.
* `IsTimesDifferentiable`, `iteratedDirDeriv`, `UnitDirections`: recursive `k`-times Fréchet
  differentiability, iterated directional derivatives, and unit direction tuples.
* `holderSeminormClass`, `holderClassScalar`, `holderClassVec`, `odeSmoothClass`: scalar and
  vector-valued Hölder-smoothness classes.
* `scaledShift`, `scaledShift_mem_holderClassScalar`, `scaledShift_cond_one_iff_two`,
  `scaledShift_cond_one_iff_three`, `tsum_mem_holderSeminormClass_of_disjoint_balls`,
  `add_tsum_mem_holderClassScalar_of_disjoint_balls`: scaling laws and disjoint-ball summation
  stability for localized Hölder perturbations.

## Source correspondence

* Notation 2.1 (`sec_model.tex`) — `strictFloor`, `strictFloorNat`.
* Section 2 smoothness model (`sec_model.tex`) — `odeSmoothClass`, `holderClassVec`.
* Notation A.2 (`\label{not:analytical}`,
  `sec_app_kernel.tex`) — `basisVec`, `coordProj`, `deleteCoordProj`.
* Section A.1 (`sec_app_kernel.tex`) — `IsTimesDifferentiable`, `iteratedDirDeriv`,
  `UnitDirections`, `norm_iteratedFDeriv_le_iff_forall_unitDirections`.
* Definition A.3 (`\label{def:Hoelder}`, `sec_app_kernel.tex`) — `holderSeminormClass`,
  `holderClassScalar`, `holderClassVec`.
* Lemma A.4 (`\label{app:diff:lem}`, `sec_app_kernel.tex`) —
  `mem_holderSeminormClass_natCast_of_norm_iteratedFDeriv_le`.
* Lemma A.5 (`\label{lem:general:smoothness}`, `sec_app_kernel.tex`) —
  `scaledShift_mem_holderClassScalar`, `scaledShift_cond_one_iff_two`,
  `scaledShift_cond_one_iff_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open scoped ContDiff NNReal Topology

/-! ### Strict floor on `ℝ` -/


/-- The largest integer strictly smaller than `x : ℝ`, defined as `⌈x⌉ - 1`. -/
def strictFloor (x : ℝ) : ℤ := ⌈x⌉ - 1
lemma strictFloor_def (x : ℝ) : strictFloor x = ⌈x⌉ - 1 := by rfl

/-- An integer `m` is at most `strictFloor x` if and only if `(m : ℝ) < x`. -/
@[simp, grind =] lemma le_strictFloor_iff {m : ℤ} {x : ℝ} :
    m ≤ strictFloor x ↔ (m : ℝ) < x := by rw [strictFloor_def, Int.le_sub_one_iff, Int.lt_ceil]

/-- `strictFloor x` is strictly less than `x`. -/
lemma strictFloor_lt_self (x : ℝ) : (strictFloor x : ℝ) < x := le_strictFloor_iff.mp le_rfl

/-- Every real `x` satisfies `x ≤ strictFloor x + 1`. -/
lemma self_le_strictFloor_add_one (x : ℝ) : x ≤ (strictFloor x : ℝ) + 1 := by
  rw [strictFloor_def, Int.cast_sub, Int.cast_one, sub_add_cancel]; exact Int.le_ceil x
@[simp, grind =] lemma strictFloor_one : strictFloor 1 = 0 := by simp [strictFloor_def]

/-- Nonnegative-clamped strict floor `(strictFloor x).toNat`, equal to the largest natural
number strictly smaller than `x` whenever `0 < x`. -/
def strictFloorNat (x : ℝ) : ℕ := (strictFloor x).toNat
lemma strictFloorNat_def (x : ℝ) : strictFloorNat x = (strictFloor x).toNat := by rfl
lemma strictFloorNat_coe_real {β : ℝ} (hβ : 0 < β) :
    (strictFloorNat β : ℝ) = (strictFloor β : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg (le_strictFloor_iff.mpr (by simpa using hβ))

/-- For `0 < β`, `(strictFloorNat β : ℝ) < β`. -/
lemma strictFloorNat_lt_self {β : ℝ} (hβ : 0 < β) : (strictFloorNat β : ℝ) < β := by
  rw [strictFloorNat_coe_real hβ]; exact strictFloor_lt_self β

/-- For `0 < β`, `β ≤ (strictFloorNat β : ℝ) + 1`. -/
lemma self_le_strictFloorNat_add_one {β : ℝ} (hβ : 0 < β) :
    β ≤ (strictFloorNat β : ℝ) + 1 := by
  rw [strictFloorNat_coe_real hβ]; exact self_le_strictFloor_add_one β

/-- For `0 < β`, the fractional Hölder exponent `β - strictFloorNat β` is strictly positive. -/
lemma sub_strictFloorNat_pos {β : ℝ} (hβ : 0 < β) : 0 < β - (strictFloorNat β : ℝ) :=
  sub_pos.mpr (strictFloorNat_lt_self hβ)

/-- For `0 < β`, the fractional Hölder exponent `β - strictFloorNat β` is at most `1`. -/
lemma sub_strictFloorNat_le_one {β : ℝ} (hβ : 0 < β) : β - (strictFloorNat β : ℝ) ≤ 1 :=
  sub_le_iff_le_add'.mpr (self_le_strictFloorNat_add_one hβ)
lemma strictFloorNat_eq_zero_of_le_one {β : ℝ} (hβ : β ≤ 1) : strictFloorNat β = 0 := by
  rw [strictFloorNat_def, Int.toNat_eq_zero, strictFloor_def]
  have hceil : ⌈β⌉ ≤ 1 := Int.ceil_le.mpr (by simpa using hβ); omega
@[simp, grind =] lemma strictFloorNat_one : strictFloorNat 1 = 0 :=
  strictFloorNat_eq_zero_of_le_one le_rfl
lemma one_le_strictFloorNat_of_one_lt {β : ℝ} (hβ : 1 < β) : 1 ≤ strictFloorNat β := by
  have h1 : (1 : ℤ) ≤ strictFloor β := le_strictFloor_iff.mpr (by simpa using hβ)
  rw [strictFloorNat_def]; omega
@[simp, grind =] lemma strictFloorNat_natCast (k : ℕ) :
    strictFloorNat (k : ℝ) = k - 1 := by
  rw [strictFloorNat_def, strictFloor_def, Int.ceil_natCast]; omega


/-! ### Euclidean basis vectors, projections, and hypercubes -/


/-- The `j`-th standard unit basis vector in `EuclideanSpace ℝ (Fin d)`. -/
def basisVec {d : ℕ} (j : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
lemma basisVec_def {d : ℕ} (j : Fin d) : basisVec j = EuclideanSpace.single j (1 : ℝ) := by rfl
@[simp, grind =] lemma basisVec_ofLp {d : ℕ} (j i : Fin d) :
    (basisVec j).ofLp i = if i = j then 1 else 0 := by simp [basisVec_def]
@[simp, grind =] lemma norm_basisVec {d : ℕ} (j : Fin d) :
    ‖basisVec j‖ = 1 := by simp [basisVec_def]

/-- Projection onto the `j`-th Euclidean coordinate `x ↦ x_j`. -/
def coordProj {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ := x.ofLp j
lemma coordProj_def {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj j x = x.ofLp j := by rfl
@[simp, grind =] lemma coordProj_apply {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj j x = x.ofLp j := by rfl

/-- The `j`-th coordinate projection equals the inner product `⟪x, basisVec j⟫_ℝ`. -/
lemma coordProj_eq_inner {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj j x = inner ℝ x (basisVec j) := by
  rw [coordProj_def, basisVec_def, EuclideanSpace.inner_single_right]; simp

/-- Projection onto all coordinates except the `j`-th, mapping `ℝ^d → ℝ^{d - 1}`. -/
def deleteCoordProj {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 fun i : Fin (d - 1) ↦
    x.ofLp (((j.cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')).symm).succAbove i
      ).cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')))
lemma deleteCoordProj_def {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    deleteCoordProj j x = WithLp.toLp 2 fun i : Fin (d - 1) ↦
      x.ofLp (((j.cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')).symm).succAbove
        i).cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne'))) := by rfl
@[simp, grind =] lemma deleteCoordProj_ofLp {d : ℕ} (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d - 1)) : (deleteCoordProj j x).ofLp i =
      x.ofLp (((j.cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')).symm).succAbove
        i).cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne'))) := by rfl
@[simp, grind =] lemma deleteCoordProj_zero {d : ℕ} (j : Fin d) :
    deleteCoordProj j 0 = 0 := by ext; simp
@[simp, grind =] lemma deleteCoordProj_add {d : ℕ} (j : Fin d) (x y : EuclideanSpace ℝ (Fin d)) :
    deleteCoordProj j (x + y) = deleteCoordProj j x + deleteCoordProj j y := by ext; simp
@[simp, grind =] lemma deleteCoordProj_sub {d : ℕ} (j : Fin d) (x y : EuclideanSpace ℝ (Fin d)) :
    deleteCoordProj j (x - y) = deleteCoordProj j x - deleteCoordProj j y := by ext; simp
@[simp, grind =] lemma deleteCoordProj_smul {d : ℕ} (j : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    deleteCoordProj j (c • x) = c • deleteCoordProj j x := by ext; simp

/-- Pythagorean decomposition `‖x‖^2 = (coordProj j x)^2 + ‖deleteCoordProj j x‖^2`. -/
lemma norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq {d : ℕ} (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = (coordProj j x) ^ 2 + ‖deleteCoordProj j x‖ ^ 2 := by
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')
  let j' : Fin (d - 1 + 1) := j.cast hd.symm
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, coordProj_def, deleteCoordProj_ofLp]
  rw [← (finCongr hd).sum_comp fun k : Fin d ↦ (x.ofLp k) ^ 2]
  simpa [j', finCongr_apply] using
    Fin.sum_univ_succAbove (fun k : Fin (d - 1 + 1) ↦ (x.ofLp (k.cast hd)) ^ 2) j'

/-- `deleteCoordProj j` is norm-nonexpansive: `‖deleteCoordProj j x‖ ≤ ‖x‖`. -/
lemma norm_deleteCoordProj_le {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖deleteCoordProj j x‖ ≤ ‖x‖ := by
  have hsq : ‖deleteCoordProj j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq j x]; linarith [sq_nonneg (coordProj j x)]
  nlinarith [norm_nonneg (deleteCoordProj j x), norm_nonneg x]

/-- `coordProj j` is bounded in absolute value by the Euclidean norm: `|coordProj j x| ≤ ‖x‖`. -/
lemma abs_coordProj_le {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |coordProj j x| ≤ ‖x‖ := by
  simpa [coordProj_def, Real.norm_eq_abs] using PiLp.norm_apply_le x j

/-- The scaled hypercube `[0, R]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def scaledCube (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 R}
lemma scaledCube_def (d : ℕ) (R : ℝ) :
    scaledCube d R = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 R} := by rfl
@[simp, grind =] lemma mem_scaledCube_iff {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledCube d R ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 R := by rfl

/-- The unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := scaledCube d 1
lemma unitCube_def (d : ℕ) : unitCube d = scaledCube d 1 := by rfl
@[simp, grind =] lemma mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc 0 1 := by rfl

/-- The scaled hypercube `[0, R]^d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
lemma isCompact_scaledCube (d : ℕ) (R : ℝ) : IsCompact (scaledCube d R) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have heq : scaledCube d R = e ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) R) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_scaledCube_iff]; rfl
  rw [heq]; exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)
lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := isCompact_scaledCube d 1

/-- The scaled hypercube `[0, R]^d` is Borel measurable. -/
lemma measurableSet_scaledCube (d : ℕ) (R : ℝ) : MeasurableSet (scaledCube d R) :=
  (isCompact_scaledCube d R).isClosed.measurableSet
lemma measurableSet_unitCube (d : ℕ) :
    MeasurableSet (unitCube d) := measurableSet_scaledCube d 1

/-- For `0 ≤ R`, the scaled hypercube `[0, R]^d` is nonempty. -/
lemma scaledCube_nonempty {d : ℕ} {R : ℝ} (hR : 0 ≤ R) : (scaledCube d R).Nonempty :=
  ⟨0, (mem_scaledCube_iff).mpr fun _ ↦ ⟨le_rfl, hR⟩⟩
lemma unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty := scaledCube_nonempty zero_le_one

/-- For `0 ≤ R`, the Lebesgue volume of `[0, R]^d` in `EuclideanSpace ℝ (Fin d)` is `R ^ d`. -/
lemma volume_scaledCube (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume (scaledCube d R) = ENNReal.ofReal (R ^ d) := by
  have heq : scaledCube d R = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) R) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, mem_scaledCube_iff]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow hR]

/-- The Lebesgue volume of the unit hypercube `[0, 1]^d` is `1`. -/
@[simp, grind =] lemma volume_unitCube (d : ℕ) : MeasureTheory.volume (unitCube d) = 1 := by
  rw [unitCube_def, volume_scaledCube d zero_le_one, one_pow, ENNReal.ofReal_one]


/-! ### Iterated Fréchet and directional derivatives -/

/-- Recursive `k`-times Fréchet differentiability of `f : EuclideanSpace ℝ (Fin d) → ℝ` on all of
`ℝ^d`, requiring `iteratedFDeriv ℝ m f` to be differentiable everywhere for every `m < k`. -/
def IsTimesDifferentiable {d : ℕ} : ℕ → (EuclideanSpace ℝ (Fin d) → ℝ) → Prop
  | 0, _ => True
  | k + 1, f => IsTimesDifferentiable k f ∧ Differentiable ℝ (iteratedFDeriv ℝ k f)
@[simp] lemma isTimesDifferentiable_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTimesDifferentiable 0 f := by trivial
@[simp, grind =] lemma isTimesDifferentiable_succ_iff {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} : IsTimesDifferentiable (k + 1) f ↔
      IsTimesDifferentiable k f ∧ Differentiable ℝ (iteratedFDeriv ℝ k f) := by rfl
lemma IsTimesDifferentiable.of_le {d m k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTimesDifferentiable k f) (hmk : m ≤ k) : IsTimesDifferentiable m f := by
  induction k with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmk; exact isTimesDifferentiable_zero f
  | succ k ih =>
    rcases Nat.of_le_succ hmk with hle | rfl
    · exact ih (isTimesDifferentiable_succ_iff.mp hf).1 hle
    · exact hf

/-- Every `C^k` function `f : EuclideanSpace ℝ (Fin d) → ℝ` is `k`-times differentiable. -/
lemma isTimesDifferentiable_of_contDiff {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ k f) : IsTimesDifferentiable k f := by
  induction k with
  | zero => exact isTimesDifferentiable_zero f
  | succ k ih =>
    rw [isTimesDifferentiable_succ_iff]
    exact ⟨ih (hf.of_le (by norm_cast; omega)),
      hf.differentiable_iteratedFDeriv (by norm_cast; omega)⟩

/-- Every `C^∞` function `f : EuclideanSpace ℝ (Fin d) → ℝ` is `k`-times differentiable for all
`k : ℕ`. -/
lemma isTimesDifferentiable_of_contDiff_top {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) : IsTimesDifferentiable k f :=
  isTimesDifferentiable_of_contDiff (hf.of_le (by simp))

/-- The `k`-th iterated directional derivative `D^k_v f(x) = iteratedFDeriv ℝ k f x v`. -/
def iteratedDirDeriv {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ k f x v
lemma iteratedDirDeriv_def {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedDirDeriv v f x = iteratedFDeriv ℝ k f x v := by rfl
@[simp, grind =] lemma iteratedDirDeriv_apply {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedDirDeriv v f x = iteratedFDeriv ℝ k f x v := by rfl

/-- The set `𝔻_d^k` of `k`-tuples of unit vectors in `EuclideanSpace ℝ (Fin d)`. -/
def UnitDirections (d k : ℕ) : Set (Fin k → EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i : Fin k, ‖v i‖ = 1}
lemma unitDirections_def (d k : ℕ) :
    UnitDirections d k = {v | ∀ i : Fin k, ‖v i‖ = 1} := by rfl
@[simp, grind =] lemma mem_unitDirections_iff {d k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin d)} :
    v ∈ UnitDirections d k ↔ ∀ i : Fin k, ‖v i‖ = 1 := by rfl

/-- For `0 ≤ C`, the operator norm of `iteratedFDeriv ℝ k f x` is at most `C` if and only if all
unit-direction `k`-th directional derivatives at `x` have absolute value at most `C`. -/
lemma norm_iteratedFDeriv_le_iff_forall_unitDirections {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {C : ℝ} (hC : 0 ≤ C) :
    (∀ v ∈ UnitDirections d k, |iteratedDirDeriv v f x| ≤ C) ↔ ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  constructor
  · intro h
    refine (iteratedFDeriv ℝ k f x).opNorm_le_bound hC fun m ↦ ?_
    by_cases hzero : ∃ i : Fin k, m i = 0
    · rcases hzero with ⟨i, hi⟩
      rw [(iteratedFDeriv ℝ k f x).map_coord_zero i hi, norm_zero]
      exact mul_nonneg hC (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j))
    · push Not at hzero
      let u : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ (‖m i‖)⁻¹ • m i
      have hu : u ∈ UnitDirections d k := by
        rw [mem_unitDirections_iff]
        exact fun i ↦ by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero i))]
      have hm : m = fun i ↦ ‖m i‖ • u i := by
        ext i j; simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzero i))]
      have hval : iteratedFDeriv ℝ k f x m = (∏ i : Fin k, ‖m i‖) * iteratedFDeriv ℝ k f x u := by
        conv_lhs => rw [hm]; simp [ContinuousMultilinearMap.map_smul_univ]
      rw [hval, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j)), mul_comm]
      exact mul_le_mul_of_nonneg_right (h u hu) (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j))
  · intro h v hv
    calc
      |iteratedDirDeriv v f x| = ‖iteratedFDeriv ℝ k f x v‖ := by
        rw [iteratedDirDeriv_def, Real.norm_eq_abs]
      _ ≤ ‖iteratedFDeriv ℝ k f x‖ * ∏ i : Fin k, ‖v i‖ := (iteratedFDeriv ℝ k f x).le_opNorm v
      _ = ‖iteratedFDeriv ℝ k f x‖ := by simp [mem_unitDirections_iff.mp hv]
      _ ≤ C := h

/-! ### Hölder-smoothness classes -/

/-- The scalar Hölder seminorm ball `Σ^{d → 1}(β; L)` of functions
`f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def holderSeminormClass (d : ℕ) (β L : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  if β ≤ 0 then {f | ∀ x, |f x| ≤ L}
  else if β ≤ 1 then {f | ∀ x y, |f x - f y| ≤ L * ‖x - y‖ ^ β}
  else {f | IsTimesDifferentiable (strictFloorNat β) f ∧
    ∀ x y, ‖iteratedFDeriv ℝ (strictFloorNat β) f x -
        iteratedFDeriv ℝ (strictFloorNat β) f y‖ ≤
      L * ‖x - y‖ ^ (β - (strictFloorNat β : ℝ))}
lemma holderSeminormClass_def (d : ℕ) (β L : ℝ) :
    holderSeminormClass d β L = if β ≤ 0 then {f | ∀ x, |f x| ≤ L}
      else if β ≤ 1 then {f | ∀ x y, |f x - f y| ≤ L * ‖x - y‖ ^ β}
      else {f | IsTimesDifferentiable (strictFloorNat β) f ∧
        ∀ x y, ‖iteratedFDeriv ℝ (strictFloorNat β) f x -
            iteratedFDeriv ℝ (strictFloorNat β) f y‖ ≤
          L * ‖x - y‖ ^ (β - (strictFloorNat β : ℝ))} := by rfl
@[simp, grind =] lemma mem_holderSeminormClass_zero_iff {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} : f ∈ holderSeminormClass d 0 L ↔ ∀ x, |f x| ≤ L := by
  simp [holderSeminormClass_def]
lemma mem_holderSeminormClass_of_mem_Ioc {d : ℕ} {β L : ℝ} (hβ : β ∈ Set.Ioc 0 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ holderSeminormClass d β L ↔ ∀ x y, |f x - f y| ≤ L * ‖x - y‖ ^ β := by
  have hnot : ¬ β ≤ 0 := not_le.mpr hβ.1; simp [holderSeminormClass_def, hnot, hβ.2]
@[simp, grind =] lemma mem_holderSeminormClass_one_iff {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ holderSeminormClass d 1 L ↔ ∀ x y, |f x - f y| ≤ L * ‖x - y‖ := by
  rw [mem_holderSeminormClass_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩]; simp
lemma mem_holderSeminormClass_of_one_lt {d : ℕ} {β L : ℝ} (hβ : 1 < β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ holderSeminormClass d β L ↔ IsTimesDifferentiable (strictFloorNat β) f ∧
        ∀ x y, ‖iteratedFDeriv ℝ (strictFloorNat β) f x -
            iteratedFDeriv ℝ (strictFloorNat β) f y‖ ≤
          L * ‖x - y‖ ^ (β - (strictFloorNat β : ℝ)) := by
  have hnot0 : ¬ β ≤ 0 := not_le.mpr (zero_lt_one.trans hβ)
  have hnot1 : ¬ β ≤ 1 := not_le.mpr hβ
  simp [holderSeminormClass_def, hnot0, hnot1]
lemma mem_holderSeminormClass_natCast_iff {d k : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ holderSeminormClass d (k : ℝ) L ↔ if k = 0 then ∀ x, |f x| ≤ L
      else IsTimesDifferentiable (k - 1) f ∧
        ∀ x y, ‖iteratedFDeriv ℝ (k - 1) f x - iteratedFDeriv ℝ (k - 1) f y‖ ≤ L * ‖x - y‖ := by
  rcases k with _ | _ | m
  · simp
  · rw [Nat.cast_one, mem_holderSeminormClass_one_iff]
    simp only [Nat.sub_self, isTimesDifferentiable_zero, true_and]
    refine forall₂_congr fun x y ↦ ?_
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  · have hlt : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
    rw [mem_holderSeminormClass_of_one_lt hlt, strictFloorNat_natCast]
    have hsub : ((m + 2 : ℕ) : ℝ) - ((m + 2 - 1 : ℕ) : ℝ) = 1 := by
      have hm : m + 2 - 1 = m + 1 := by omega
      rw [hm]; push_cast; ring
    rw [hsub]; simp
lemma holderSeminormClass_mono {d : ℕ} {β L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    holderSeminormClass d β L₁ ⊆ holderSeminormClass d β L₂ := by
  intro f hf
  by_cases h0 : β ≤ 0
  · simp only [holderSeminormClass_def, h0, ↓reduceIte, Set.mem_ofPred_eq] at hf ⊢
    exact fun x ↦ (hf x).trans hL
  · by_cases h1 : β ≤ 1
    · simp only [holderSeminormClass_def, h0, h1, ↓reduceIte, Set.mem_ofPred_eq] at hf ⊢
      exact fun x y ↦ (hf x y).trans
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))
    · simp only [holderSeminormClass_def, h0, h1, ↓reduceIte, Set.mem_ofPred_eq] at hf ⊢
      exact ⟨hf.1, fun x y ↦ (hf.2 x y).trans
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- A `k`-times differentiable function whose `k`-th Fréchet derivative has operator norm uniformly
bounded by `L` belongs to `holderSeminormClass d (k : ℝ) L`. -/
theorem mem_holderSeminormClass_natCast_of_norm_iteratedFDeriv_le {d k : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTimesDifferentiable k f)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ L) :
    f ∈ holderSeminormClass d (k : ℝ) L := by
  rw [mem_holderSeminormClass_natCast_iff]
  rcases k with _ | m
  · simp only [↓reduceIte]; exact fun x ↦ by simpa [Real.norm_eq_abs] using hbound x
  · rw [isTimesDifferentiable_succ_iff] at hf
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨hf.1, fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hf.2 z) (fun z _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hbound z)
      (Set.mem_univ y) (Set.mem_univ x)⟩

/-- Scalar Hölder-smoothness class `Σ^{d → 1}(β; L_0, …, L_ℓ, L_β)`. -/
def holderClassScalar (d : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) := holderSeminormClass d β Lβ ∩
    ⋂ k : Fin (strictFloorNat β + 1), holderSeminormClass d (k.1 : ℝ) (L k)
lemma holderClassScalar_def (d : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) :
    holderClassScalar d β L Lβ = holderSeminormClass d β Lβ ∩
      ⋂ k : Fin (strictFloorNat β + 1), holderSeminormClass d (k.1 : ℝ) (L k) := by rfl
@[simp, grind =] lemma mem_holderClassScalar_iff {d : ℕ} {β : ℝ}
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ holderClassScalar d β L Lβ ↔ f ∈ holderSeminormClass d β Lβ ∧
      ∀ k : Fin (strictFloorNat β + 1), f ∈ holderSeminormClass d (k.1 : ℝ) (L k) := by
  simp [holderClassScalar_def]

/-- Vector-valued Hölder-smoothness class `Σ^{d_in → d_out}(β; L_0, …, L_ℓ, L_β)`. -/
def holderClassVec (dIn dOut : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) :
    Set (EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)) :=
  {f | ∀ j : Fin dOut, (fun x ↦ (f x).ofLp j) ∈ holderClassScalar dIn β L Lβ}
lemma holderClassVec_def (dIn dOut : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ)
    (Lβ : ℝ) : holderClassVec dIn dOut β L Lβ =
      {f | ∀ j : Fin dOut, (fun x ↦ (f x).ofLp j) ∈ holderClassScalar dIn β L Lβ} := by rfl
@[simp, grind =] lemma mem_holderClassVec_iff {dIn dOut : ℕ} {β : ℝ}
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}
    {f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)} :
    f ∈ holderClassVec dIn dOut β L Lβ ↔
      ∀ j : Fin dOut, (fun x ↦ (f x).ofLp j) ∈ holderClassScalar dIn β L Lβ := by rfl

/-- Smoothness class `ℱ_{d, β} = Σ^{d → d}(β; L_0, …, L_ℓ, L_β)` of autonomous ODE vector fields
`f : ℝ^d → ℝ^d`. -/
def odeSmoothClass (d : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := holderClassVec d d β L Lβ
lemma odeSmoothClass_def (d : ℕ) (β : ℝ) (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) :
    odeSmoothClass d β L Lβ = holderClassVec d d β L Lβ := by rfl
@[simp, grind =] lemma mem_odeSmoothClass_iff {d : ℕ} {β : ℝ}
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} : f ∈ odeSmoothClass d β L Lβ ↔
      ∀ j : Fin d, (fun x ↦ (f x).ofLp j) ∈ holderClassScalar d β L Lβ := by rfl

/-- Every `f ∈ holderClassVec dIn dOut β L Lβ` has coordinates bounded in absolute value by
`L 0`. -/
lemma abs_ofLp_le_of_mem_holderClassVec {dIn dOut : ℕ} {β : ℝ}
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}
    {f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)}
    (hf : f ∈ holderClassVec dIn dOut β L Lβ) (x : EuclideanSpace ℝ (Fin dIn)) (j : Fin dOut) :
    |(f x).ofLp j| ≤ L 0 := by
  have hj := (mem_holderClassScalar_iff.mp (mem_holderClassVec_iff.mp hf j)).2 0
  rw [Fin.val_zero, Nat.cast_zero, mem_holderSeminormClass_zero_iff] at hj; exact hj x

/-- Every `f ∈ holderClassVec dIn dOut β L Lβ` with `0 ≤ L 0` satisfies `‖f x‖ ≤ √dOut * L 0`. -/
lemma norm_le_of_mem_holderClassVec {dIn dOut : ℕ} {β : ℝ}
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL0 : 0 ≤ L 0)
    {f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)}
    (hf : f ∈ holderClassVec dIn dOut β L Lβ) (x : EuclideanSpace ℝ (Fin dIn)) :
    ‖f x‖ ≤ Real.sqrt dOut * L 0 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin dOut, ‖(f x).ofLp j‖ ^ 2 ≤ dOut * (L 0) ^ 2 := by
    calc
      ∑ j : Fin dOut, ‖(f x).ofLp j‖ ^ 2 ≤ ∑ _ : Fin dOut, (L 0) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hL0]
        exact abs_ofLp_le_of_mem_holderClassVec hf x j
      _ = dOut * (L 0) ^ 2 := by simp
  calc
    Real.sqrt (∑ j : Fin dOut, ‖(f x).ofLp j‖ ^ 2) ≤ Real.sqrt (dOut * (L 0) ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt dOut * L 0 := by rw [Real.sqrt_mul (Nat.cast_nonneg dOut), Real.sqrt_sq hL0]

/-- For `1 ≤ β` and nonnegative constants `L` and `Lβ`, every `f ∈ holderClassVec dIn dOut β L Lβ`
is globally Lipschitz continuous. -/
theorem exists_lipschitzWith_of_mem_holderClassVec {dIn dOut : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)}
    (hf : f ∈ holderClassVec dIn dOut β L Lβ) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have hcoord : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin dOut, ∀ x y,
      |(f x).ofLp j - (f y).ofLp j| ≤ C * ‖x - y‖ := by
    rcases eq_or_lt_of_le hβ with rfl | hlt
    · exact ⟨Lβ, hLβ, fun j x y ↦ mem_holderSeminormClass_one_iff.mp
        (mem_holderClassScalar_iff.mp (mem_holderClassVec_iff.mp hf j)).1 x y⟩
    · let k₁ : Fin (strictFloorNat β + 1) :=
        ⟨1, Nat.lt_succ_of_le (one_le_strictFloorNat_of_one_lt hlt)⟩
      refine ⟨L k₁, hL k₁, fun j x y ↦ ?_⟩
      have hj := (mem_holderClassScalar_iff.mp (mem_holderClassVec_iff.mp hf j)).2 k₁
      have hk₁ : (k₁.1 : ℝ) = 1 := by simp [k₁]
      rw [hk₁, mem_holderSeminormClass_one_iff] at hj; exact hj x y
  rcases hcoord with ⟨C, hC, hlip⟩
  let K : ℝ := Real.sqrt dOut * C
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hC
  refine ⟨⟨K, hK⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [dist_eq_norm]
  change ‖f x - f y‖ ≤ K * ‖x - y‖
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin dOut, ‖(f x - f y).ofLp j‖ ^ 2 ≤ (K * ‖x - y‖) ^ 2 := by
    calc
      ∑ j : Fin dOut, ‖(f x - f y).ofLp j‖ ^ 2 ≤ ∑ _ : Fin dOut, (C * ‖x - y‖) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hnonneg : 0 ≤ C * ‖x - y‖ := mul_nonneg hC (norm_nonneg _)
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hnonneg]
        exact hlip j x y
      _ = dOut * (C * ‖x - y‖) ^ 2 := by simp
      _ = (K * ‖x - y‖) ^ 2 := by
        have hsq : Real.sqrt (dOut : ℝ) ^ 2 = (dOut : ℝ) := Real.sq_sqrt (Nat.cast_nonneg dOut)
        dsimp [K]; linear_combination -(C ^ 2 * ‖x - y‖ ^ 2) * hsq
  calc
    Real.sqrt (∑ j : Fin dOut, ‖(f x - f y).ofLp j‖ ^ 2) ≤ Real.sqrt ((K * ‖x - y‖) ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = K * ‖x - y‖ := Real.sqrt_sq (mul_nonneg hK (norm_nonneg _))

/-- For `1 ≤ β` and nonnegative constants `L` and `Lβ`, every `f ∈ holderClassVec dIn dOut β L Lβ`
is continuous. -/
theorem continuous_of_mem_holderClassVec {dIn dOut : ℕ} {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)}
    (hf : f ∈ holderClassVec dIn dOut β L Lβ) : Continuous f :=
  (exists_lipschitzWith_of_mem_holderClassVec hβ hL hLβ hf).choose_spec.continuous

/-- For `0 < β`, a constant scalar function `x ↦ c` belongs to `holderClassScalar d β L Lβ`. -/
lemma const_mem_holderClassScalar {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} {c : ℝ}
    (hc : |c| ≤ L 0) (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ holderClassScalar d β L Lβ := by
  have hconst_pos : ∀ {γ M : ℝ}, 0 < γ → 0 ≤ M →
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ holderSeminormClass d γ M := by
    intro γ M hγ hM
    by_cases hγ1 : γ ≤ 1
    · rw [mem_holderSeminormClass_of_mem_Ioc ⟨hγ, hγ1⟩]
      exact fun x y ↦ by simpa using mul_nonneg hM (Real.rpow_nonneg (norm_nonneg (x - y)) _)
    · rw [mem_holderSeminormClass_of_one_lt (not_le.mp hγ1)]
      refine ⟨isTimesDifferentiable_of_contDiff_top contDiff_const _, fun x y ↦ ?_⟩
      have hne : strictFloorNat γ ≠ 0 :=
        Nat.ne_of_gt (one_le_strictFloorNat_of_one_lt (not_le.mp hγ1))
      rw [iteratedFDeriv_const_of_ne hne c, Pi.zero_apply, Pi.zero_apply, sub_self, norm_zero]
      exact mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)
  rw [mem_holderClassScalar_iff]
  refine ⟨hconst_pos hβ hLβ, fun k ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Fin.val_zero, Nat.cast_zero, mem_holderSeminormClass_zero_iff]; exact fun _ ↦ hc
  · exact hconst_pos (by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)) (hL k)

/-- For `0 < β`, a constant vector field `x ↦ v` belongs to `odeSmoothClass d β L Lβ`. -/
lemma const_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j : Fin d, |v.ofLp j| ≤ L 0) (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ v) ∈ odeSmoothClass d β L Lβ := by
  rw [mem_odeSmoothClass_iff]; exact fun j ↦ const_mem_holderClassScalar hβ (hv j) hL hLβ

/-- For `0 < β`, the zero vector field belongs to `odeSmoothClass d β L Lβ`. -/
lemma zero_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ) :
    (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∈ odeSmoothClass d β L Lβ :=
  const_mem_odeSmoothClass hβ (by simp [hL 0]) hL hLβ

/-! ### Scaling laws and disjoint perturbation sums -/

/-- Scaled and shifted perturbation `x ↦ L * r ^ β * h ((x - z) / r) + b`. -/
def scaledShift {d : ℕ} (β L r b : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L * r ^ β * h (r⁻¹ • (x - z)) + b
lemma scaledShift_def {d : ℕ} (β L r b : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledShift β L r b z h x = L * r ^ β * h (r⁻¹ • (x - z)) + b := by rfl
@[simp, grind =] lemma scaledShift_apply {d : ℕ} (β L r b : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledShift β L r b z h x = L * r ^ β * h (r⁻¹ • (x - z)) + b := by rfl
private lemma iteratedFDeriv_affine_step {d k : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsTimesDifferentiable k g)
    (c r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    IsTimesDifferentiable k (fun y ↦ c * g (r⁻¹ • (y - z))) ∧
      ∀ x, iteratedFDeriv ℝ k (fun y ↦ c * g (r⁻¹ • (y - z))) x =
        (c * r⁻¹ ^ k) • iteratedFDeriv ℝ k g (r⁻¹ • (x - z)) := by
  induction k with
  | zero => refine ⟨isTimesDifferentiable_zero _, fun x ↦ by ext v; simp⟩
  | succ k ih =>
    rcases isTimesDifferentiable_succ_iff.mp hg with ⟨hg_k, hg_diff⟩
    rcases ih hg_k with ⟨hk, hEq⟩
    have hEq_fun : iteratedFDeriv ℝ k (fun y ↦ c * g (r⁻¹ • (y - z))) =
        fun x ↦ (c * r⁻¹ ^ k) • iteratedFDeriv ℝ k g (r⁻¹ • (x - z)) := funext hEq
    have hdiff_aff : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • (x - z)) :=
      (differentiable_id.sub (differentiable_const z)).const_smul r⁻¹
    have hcomp_diff : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
          (c * r⁻¹ ^ k) • iteratedFDeriv ℝ k g (r⁻¹ • (x - z))) :=
      (hg_diff.comp hdiff_aff).const_smul (c * r⁻¹ ^ k)
    refine ⟨isTimesDifferentiable_succ_iff.mpr ⟨hk, hEq_fun ▸ hcomp_diff⟩, fun x ↦ ?_⟩
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hEq_fun]
    have hcomp_at : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k g (r⁻¹ • (y - z))) x :=
      (hg_diff (r⁻¹ • (x - z))).comp x (hdiff_aff x)
    have hsmul_fderiv :
        fderiv ℝ (fun x ↦ (c * r⁻¹ ^ k) • iteratedFDeriv ℝ k g (r⁻¹ • (x - z))) x =
          (c * r⁻¹ ^ k) • fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k g (r⁻¹ • (y - z))) x :=
      fderiv_const_smul hcomp_at (c * r⁻¹ ^ k)
    have hfderiv_comp : fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k g (r⁻¹ • (y - z))) x =
        (fderiv ℝ (iteratedFDeriv ℝ k g) (r⁻¹ • (x - z))).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - z)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
        simpa using (hasFDerivAt_id x).sub_const z
      exact ((hg_diff (r⁻¹ • (x - z))).hasFDerivAt.comp x (hsub.const_smul r⁻¹)).fderiv
    rw [hsmul_fderiv, hfderiv_comp]
    ext v
    simp only [continuousMultilinearCurryLeftEquiv_symm_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, iteratedFDeriv_succ_apply_left,
      smul_eq_mul, map_smul]
    rw [pow_succ']; ring
private lemma isTimesDifferentiable_add_const {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTimesDifferentiable k f) (b : ℝ) :
    IsTimesDifferentiable k (fun y ↦ f y + b) ∧
      (0 < k → ∀ x, iteratedFDeriv ℝ k (fun y ↦ f y + b) x = iteratedFDeriv ℝ k f x) := by
  induction k with
  | zero => exact ⟨isTimesDifferentiable_zero _, fun hk0 ↦ (Nat.lt_irrefl 0 hk0).elim⟩
  | succ k ih =>
    rcases isTimesDifferentiable_succ_iff.mp hf with ⟨hf_k, hf_diff⟩
    rcases ih hf_k with ⟨hk, hEq⟩
    cases k with
    | zero =>
      have hdiff0 : Differentiable ℝ (iteratedFDeriv ℝ 0 (fun y ↦ f y + b)) := by
        have hf0 : Differentiable ℝ f := by
          rw [iteratedFDeriv_zero_eq_comp] at hf_diff
          exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
            ℝ).toContinuousLinearEquiv.differentiable.comp hf_diff
        rw [iteratedFDeriv_zero_eq_comp]
        exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
          ℝ).symm.toContinuousLinearEquiv.differentiable.comp (hf0.add_const b)
      refine ⟨isTimesDifferentiable_succ_iff.mpr ⟨hk, hdiff0⟩, fun _ x ↦ ?_⟩
      ext v; rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, fderiv_add_const]
    | succ k =>
      have hEq_fun : iteratedFDeriv ℝ (k + 1) (fun y ↦ f y + b) =
          iteratedFDeriv ℝ (k + 1) f := funext (hEq (Nat.succ_pos k))
      refine ⟨isTimesDifferentiable_succ_iff.mpr ⟨hk, hEq_fun ▸ hf_diff⟩, fun _ x ↦ ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hEq_fun]; rfl
private lemma isTimesDifferentiable_affine {d k : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsTimesDifferentiable k g)
    (c r b : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    IsTimesDifferentiable k (fun y ↦ c * g (r⁻¹ • (y - z)) + b) ∧
      (0 < k → ∀ x, iteratedFDeriv ℝ k (fun y ↦ c * g (r⁻¹ • (y - z)) + b) x =
        (c * r⁻¹ ^ k) • iteratedFDeriv ℝ k g (r⁻¹ • (x - z))) := by
  rcases iteratedFDeriv_affine_step hg c r z with ⟨h1, hEq1⟩
  rcases isTimesDifferentiable_add_const h1 b with ⟨h2, hEq2⟩
  exact ⟨h2, fun hk x ↦ by rw [hEq2 hk x, hEq1 x]⟩

/-- **Lemma A.5(i)**: scaling and shifting a function
`h ∈ Σ^{d → 1}(β; 1)` with `ℓ`-times differentiability yields
`x ↦ L * r^β * h((x - z)/r) + b ∈ Σ^{d → 1}(β; L_0, …, L_ℓ, L_β)` under condition `(i)`. -/
theorem scaledShift_mem_holderClassScalar {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : h ∈ holderSeminormClass d β 1)
    (hh_diff : IsTimesDifferentiable (strictFloorNat β) h)
    {L r b : ℝ} (hL : 0 < L) (hr : 0 < r) {z : EuclideanSpace ℝ (Fin d)}
    {Lbound : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}
    {M : Fin (strictFloorNat β + 1) → ℝ} (hM0 : ∀ x, |h x| ≤ M 0)
    (hMk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → ∀ x, ‖iteratedFDeriv ℝ k.1 h x‖ ≤ M k)
    (hcond0 : L * r ^ β * M 0 + |b| ≤ Lbound 0)
    (hcondk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 →
      L * r ^ (β - (k.1 : ℝ)) * M k ≤ Lbound k) (hcondβ : L ≤ Lβ) :
    scaledShift β L r b z h ∈ holderClassScalar d β Lbound Lβ := by
  rw [mem_holderClassScalar_iff]
  have haff := isTimesDifferentiable_affine hh_diff (L * r ^ β) r b z
  have hsub_eq : ∀ x y : EuclideanSpace ℝ (Fin d),
      r⁻¹ • (x - z) - r⁻¹ • (y - z) = r⁻¹ • (x - y) := fun x y ↦ by
    rw [← smul_sub, sub_sub_sub_cancel_right]
  refine ⟨holderSeminormClass_mono hcondβ ?_, fun k ↦ ?_⟩
  · by_cases hβ1 : β ≤ 1
    · rw [mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩] at hh ⊢
      intro x y
      simp only [scaledShift_apply, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
        abs_of_pos hL, abs_of_pos (Real.rpow_pos_of_pos hr β)]
      have hxy := hh (r⁻¹ • (x - z)) (r⁻¹ • (y - z))
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        Real.mul_rpow (inv_pos.mpr hr).le (norm_nonneg _), Real.inv_rpow hr.le] at hxy
      calc L * r ^ β * |h (r⁻¹ • (x - z)) - h (r⁻¹ • (y - z))|
          ≤ L * r ^ β * (1 * ((r ^ β)⁻¹ * ‖x - y‖ ^ β)) := by gcongr
        _ = L * ‖x - y‖ ^ β := by field_simp [(Real.rpow_pos_of_pos hr β).ne']
    · have hβgt : 1 < β := not_le.mp hβ1
      have hpos_ell := one_le_strictFloorNat_of_one_lt hβgt
      rw [mem_holderSeminormClass_of_one_lt hβgt] at hh ⊢
      refine ⟨haff.1, fun x y ↦ ?_⟩
      change ‖iteratedFDeriv ℝ (strictFloorNat β)
          (fun y ↦ (L * r ^ β) * h (r⁻¹ • (y - z)) + b) x -
          iteratedFDeriv ℝ (strictFloorNat β)
          (fun y ↦ (L * r ^ β) * h (r⁻¹ • (y - z)) + b) y‖ ≤ _
      rw [haff.2 hpos_ell x, haff.2 hpos_ell y, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_of_pos (mul_pos hL (Real.rpow_pos_of_pos hr β)),
        abs_pow, abs_of_pos (inv_pos.mpr hr)]
      have hxy := hh.2 (r⁻¹ • (x - z)) (r⁻¹ • (y - z))
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        Real.mul_rpow (inv_pos.mpr hr).le (norm_nonneg _), Real.inv_rpow hr.le] at hxy
      have hpow : r ^ β * r⁻¹ ^ strictFloorNat β *
          (r ^ (β - (strictFloorNat β : ℝ)))⁻¹ = 1 := by
        rw [inv_pow, Real.rpow_sub hr, Real.rpow_natCast]
        field_simp [pow_ne_zero (strictFloorNat β) hr.ne', (Real.rpow_pos_of_pos hr β).ne']
      calc L * r ^ β * r⁻¹ ^ strictFloorNat β * _
          ≤ L * r ^ β * r⁻¹ ^ strictFloorNat β *
            (1 * ((r ^ (β - (strictFloorNat β : ℝ)))⁻¹ *
              ‖x - y‖ ^ (β - (strictFloorNat β : ℝ)))) := by gcongr
        _ = L * (r ^ β * r⁻¹ ^ strictFloorNat β *
              (r ^ (β - (strictFloorNat β : ℝ)))⁻¹) *
            ‖x - y‖ ^ (β - (strictFloorNat β : ℝ)) := by ring
        _ = L * ‖x - y‖ ^ (β - (strictFloorNat β : ℝ)) := by rw [hpow, mul_one]
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [Fin.val_zero, Nat.cast_zero, mem_holderSeminormClass_zero_iff]
      intro x
      calc |scaledShift β L r b z h x| ≤ |L * r ^ β * h (r⁻¹ • (x - z))| + |b| := abs_add_le _ _
        _ = L * r ^ β * |h (r⁻¹ • (x - z))| + |b| := by
            rw [abs_mul, abs_of_pos (mul_pos hL (Real.rpow_pos_of_pos hr β))]
        _ ≤ L * r ^ β * M 0 + |b| := by gcongr; exact hM0 _
        _ ≤ Lbound 0 := hcond0
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
      have hk_aff := isTimesDifferentiable_affine (hh_diff.of_le (Nat.lt_succ_iff.mp k.2))
        (L * r ^ β) r b z
      refine holderSeminormClass_mono (hcondk k hk)
        (mem_holderSeminormClass_natCast_of_norm_iteratedFDeriv_le hk_aff.1 fun x ↦ ?_)
      change ‖iteratedFDeriv ℝ k.1 (fun y ↦ L * r ^ β * h (r⁻¹ • (y - z)) + b) x‖ ≤ _
      rw [hk_aff.2 hk_pos x, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (mul_pos hL (Real.rpow_pos_of_pos hr β)), abs_pow, abs_of_pos (inv_pos.mpr hr)]
      have hpow : r ^ β * r⁻¹ ^ k.1 = r ^ (β - (k.1 : ℝ)) := by
        rw [inv_pow, Real.rpow_sub hr, Real.rpow_natCast, div_eq_mul_inv]
      calc L * r ^ β * r⁻¹ ^ k.1 * ‖iteratedFDeriv ℝ k.1 h (r⁻¹ • (x - z))‖
          = L * (r ^ β * r⁻¹ ^ k.1) * ‖iteratedFDeriv ℝ k.1 h (r⁻¹ • (x - z))‖ := by ring
        _ = L * r ^ (β - (k.1 : ℝ)) * ‖iteratedFDeriv ℝ k.1 h (r⁻¹ • (x - z))‖ := by rw [hpow]
        _ ≤ L * r ^ (β - (k.1 : ℝ)) * M k := by gcongr; exact hMk k hk _

/-- **Lemma A.5**, equivalence `(i) ↔ (ii)` when `0 < M k` for all `k` and `0 < r`. -/
lemma scaledShift_cond_one_iff_two {ℓ : ℕ} {β L r b Lβ : ℝ}
    {Lbound M : Fin (ℓ + 1) → ℝ} (hr : 0 < r) (hM : ∀ k, 0 < M k) :
    (L * r ^ β * M 0 + |b| ≤ Lbound 0 ∧
      (∀ k : Fin (ℓ + 1), k ≠ 0 → L * r ^ (β - (k.1 : ℝ)) * M k ≤ Lbound k) ∧ L ≤ Lβ) ↔
    (L ≤ (Lbound 0 - |b|) / (r ^ β * M 0) ∧
      (∀ k : Fin (ℓ + 1), k ≠ 0 → L ≤ Lbound k / (r ^ (β - (k.1 : ℝ)) * M k)) ∧ L ≤ Lβ) := by
  have hrβ : 0 < r ^ β * M 0 := mul_pos (Real.rpow_pos_of_pos hr β) (hM 0)
  have hrk : ∀ k : Fin (ℓ + 1), 0 < r ^ (β - (k.1 : ℝ)) * M k := fun k ↦
    mul_pos (Real.rpow_pos_of_pos hr _) (hM k)
  constructor <;> rintro ⟨h0, hk, hβ⟩
  · exact ⟨(le_div_iff₀ hrβ).mpr (by linarith),
      fun k hkne ↦ (le_div_iff₀ (hrk k)).mpr (by linarith [hk k hkne]), hβ⟩
  · exact ⟨by linarith [(le_div_iff₀ hrβ).mp h0],
      fun k hkne ↦ by linarith [(le_div_iff₀ (hrk k)).mp (hk k hkne)], hβ⟩

/-- **Lemma A.5**, equivalence `(i) ↔ (iii)` when `0 < β`, `0 < L`, `0 < M k`, `0 ≤ Lbound k`,
and `|b| < Lbound 0`. -/
lemma scaledShift_cond_one_iff_three {β L r b Lβ : ℝ} (hβ : 0 < β)
    {Lbound M : Fin (strictFloorNat β + 1) → ℝ} (hL : 0 < L) (hr : 0 < r) (hM : ∀ k, 0 < M k)
    (hb : |b| < Lbound 0) (hLk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → 0 ≤ Lbound k) :
    (L * r ^ β * M 0 + |b| ≤ Lbound 0 ∧
      (∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → L * r ^ (β - (k.1 : ℝ)) * M k ≤ Lbound k) ∧
      L ≤ Lβ) ↔
    (|b| < Lbound 0 ∧ L ≤ Lβ ∧ r ≤ ((Lbound 0 - |b|) / (L * M 0)) ^ (1 / β) ∧
      ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 →
        r ≤ (Lbound k / (L * M k)) ^ (1 / (β - (k.1 : ℝ)))) := by
  have hLM0 : 0 < L * M 0 := mul_pos hL (hM 0)
  have h0_iff : L * r ^ β * M 0 + |b| ≤ Lbound 0 ↔
      r ≤ ((Lbound 0 - |b|) / (L * M 0)) ^ (1 / β) := by
    rw [← le_sub_iff_add_le, show L * r ^ β * M 0 = r ^ β * (L * M 0) from by ring,
      ← le_div_iff₀ hLM0, one_div]
    exact (Real.le_rpow_inv_iff_of_pos hr.le (div_nonneg (sub_pos.mpr hb).le hLM0.le) hβ).symm
  have hk_iff : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 →
      (L * r ^ (β - (k.1 : ℝ)) * M k ≤ Lbound k ↔
        r ≤ (Lbound k / (L * M k)) ^ (1 / (β - (k.1 : ℝ)))) := by
    intro k hkne
    have hk_lt : (k.1 : ℝ) < β := lt_of_le_of_lt
      (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (strictFloorNat_lt_self hβ)
    have hLMk : 0 < L * M k := mul_pos hL (hM k)
    rw [show L * r ^ (β - (k.1 : ℝ)) * M k = r ^ (β - (k.1 : ℝ)) * (L * M k) from by ring,
      ← le_div_iff₀ hLMk, one_div]
    exact (Real.le_rpow_inv_iff_of_pos hr.le (div_nonneg (hLk k hkne) hLMk.le)
      (sub_pos.mpr hk_lt)).symm
  constructor
  · rintro ⟨h0, hk, hLβ⟩
    exact ⟨hb, hLβ, h0_iff.mp h0, fun k hkne ↦ (hk_iff k hkne).mp (hk k hkne)⟩
  · rintro ⟨_, hLβ, h0, hk⟩
    exact ⟨h0_iff.mpr h0, fun k hkne ↦ (hk_iff k hkne).mpr (hk k hkne), hLβ⟩
private lemma lineMap_frontier_mem_ball_exit {d : ℕ} {z x y : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hx : x ∈ Metric.ball z r) (hy : y ∉ Metric.ball z r) :
    ∃ p : EuclideanSpace ℝ (Fin d), p ∉ Metric.ball z r ∧ ‖x - p‖ + ‖p - y‖ = ‖x - y‖ := by
  let φ : ℝ → ℝ := fun t ↦ ‖AffineMap.lineMap x y t - z‖
  have hφ_cont : Continuous φ :=
    ((AffineMap.lineMap_continuous (R := ℝ) (p := x) (q := y)).sub continuous_const).norm
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn
    ⟨(by simpa [φ, dist_eq_norm] using hx : φ 0 < r).le,
      by simpa [φ, dist_eq_norm, Metric.mem_ball, not_lt] using hy⟩
  refine ⟨AffineMap.lineMap x y t, ?_, ?_⟩
  · simp [Metric.mem_ball, dist_eq_norm, show ‖AffineMap.lineMap x y t - z‖ = r from ht_eq]
  · have hxp : x - AffineMap.lineMap x y t = (-t) • (y - x) := by
      rw [AffineMap.lineMap_apply_module]; ext i; simp; ring
    have hpy : AffineMap.lineMap x y t - y = (t - 1) • (y - x) := by
      rw [AffineMap.lineMap_apply_module]; ext i; simp; ring
    rw [hxp, hpy, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg ht_mem.1, abs_of_nonpos (sub_nonpos.mpr ht_mem.2), norm_sub_rev y x]
    ring
private lemma mem_ball_pairwise_disjoint_of_dist {d : ℕ} {ι : Type*}
    {z : ι → EuclideanSpace ℝ (Fin d)} {r : ℝ} (hsep : ∀ i j, i ≠ j → 2 * r ≤ dist (z i) (z j)) :
    Pairwise fun i j ↦ Disjoint (Metric.ball (z i) r) (Metric.ball (z j) r) := by
  intro i j hij; rw [Set.disjoint_left]
  intro x hxi hxj
  have h1 : dist (z i) (z j) < 2 * r := by
    calc dist (z i) (z j) ≤ dist (z i) x + dist x (z j) := dist_triangle _ _ _
      _ = dist x (z i) + dist x (z j) := by rw [dist_comm (z i) x]
      _ < r + r := add_lt_add hxi hxj
      _ = 2 * r := by ring
  linarith [hsep i j hij]
/-- Outside an open ball containing `Function.support g`, every iterated Fréchet derivative of a
`C^k` function `g` vanishes (`0 < d`). -/
lemma iteratedFDeriv_eq_zero_of_outside_ball {d : ℕ} (hd : 0 < d) {k : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ k g)
    {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hsupp : Function.support g ⊆ Metric.ball z r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball z r) :
    iteratedFDeriv ℝ k g x = 0 := by
  have hcont : Continuous (iteratedFDeriv ℝ k g) := hg.continuous_iteratedFDeriv le_rfl
  have hzero_ext : ∀ y ∈ (Metric.closedBall z r)ᶜ, iteratedFDeriv ℝ k g y = 0 := fun y hy ↦ by
    have hev : g =ᶠ[𝓝 y] 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
      by_contra hne
      exact hw (Metric.ball_subset_closedBall (hsupp (Function.mem_support.mpr hne)))
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  have hx_mem : x ∈ closure (Metric.closedBall z r)ᶜ := by
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hx
    rcases eq_or_lt_of_le hx with hEq | hlt
    · rw [Metric.mem_closure_iff]
      intro ε hε
      by_cases hxz : x = z
      · let e₀ := basisVec ⟨0, hd⟩
        have he₀ : ‖e₀‖ = 1 := norm_basisVec ⟨0, hd⟩
        have hr0 : r ≤ 0 := by
          have h0 : ‖x - z‖ = 0 := by simp [hxz]
          linarith [hEq]
        refine ⟨x + (ε / 2) • e₀, ?_, ?_⟩
        · simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le, hxz,
            add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he₀, mul_one,
            abs_of_pos (half_pos hε)]
          linarith [half_pos hε]
        · simpa [dist_eq_norm, norm_smul, he₀, abs_of_pos hε, abs_of_pos (half_pos hε)] using
            half_lt_self hε
      · have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
        let u := (‖x - z‖)⁻¹ • (x - z)
        have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
        refine ⟨x + (ε / 2) • u, ?_, ?_⟩
        · simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
          have hvec : x + (ε / 2) • u - z = (1 + (ε / 2) / ‖x - z‖) • (x - z) := by
            ext i; simp [u]; ring
          have hcpos : 0 < 1 + (ε / 2) / ‖x - z‖ := by positivity
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, add_mul, one_mul,
            div_mul_cancel₀ _ hpos.ne', ← hEq]
          linarith [half_pos hε]
        · simpa [dist_eq_norm, norm_smul, hu, abs_of_pos hε, abs_of_pos (half_pos hε)] using
            half_lt_self hε
    · exact subset_closure (by simpa [Metric.mem_closedBall, dist_eq_norm] using hlt)
  exact (isClosed_singleton.preimage hcont).closure_subset_iff.mpr
    (fun y hy ↦ hzero_ext y hy) hx_mem
private lemma tsum_ball_norm_bridge {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    {ι : Type*} {z : ι → EuclideanSpace ℝ (Fin d)} {r α Lβ : ℝ} (hα : 0 < α) (hLβ : 0 ≤ Lβ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (z i) r) (Metric.ball (z j) r))
    {D : ι → EuclideanSpace ℝ (Fin d) → V} {G : EuclideanSpace ℝ (Fin d) → V}
    (hD_in : ∀ {i x}, x ∈ Metric.ball (z i) r → G x = D i x)
    (hD_out : ∀ {x}, (∀ i, x ∉ Metric.ball (z i) r) → G x = 0)
    (hD_zero : ∀ {i p}, p ∉ Metric.ball (z i) r → D i p = 0)
    (hsemi : ∀ i x y, ‖D i x - D i y‖ ≤ (Lβ / 2) * ‖x - y‖ ^ α) :
    ∀ x y, ‖G x - G y‖ ≤ Lβ * ‖x - y‖ ^ α := by
  intro x y
  by_cases hx : ∃ i, x ∈ Metric.ball (z i) r
  · rcases hx with ⟨i, hxi⟩; rw [hD_in hxi]
    by_cases hy : ∃ j, y ∈ Metric.ball (z j) r
    · rcases hy with ⟨j, hyj⟩; rw [hD_in hyj]
      rcases eq_or_ne i j with rfl | hij
      · exact (hsemi i x y).trans (by nlinarith [Real.rpow_nonneg (norm_nonneg (x - y)) α])
      · obtain ⟨p, hp_not, _⟩ :=
          lineMap_frontier_mem_ball_exit hxi (Set.disjoint_right.mp (hdisj hij) hyj)
        obtain ⟨q, hq_not, _⟩ :=
          lineMap_frontier_mem_ball_exit hyj (Set.disjoint_left.mp (hdisj hij) hxi)
        have hi := hsemi i x p; have hj := hsemi j q y
        rw [hD_zero hp_not, sub_zero] at hi; rw [hD_zero hq_not, zero_sub, norm_neg] at hj
        have hxp_le : ‖x - p‖ ≤ ‖x - y‖ := by linarith [norm_nonneg (p - y)]
        have hqy_le : ‖q - y‖ ≤ ‖x - y‖ := by
          rw [norm_sub_rev q y, norm_sub_rev x y]
          linarith [norm_nonneg (y - q), norm_nonneg (q - x)]
        have h1 : ‖x - p‖ ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow (norm_nonneg _) hxp_le hα.le
        have h2 : ‖q - y‖ ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow (norm_nonneg _) hqy_le hα.le
        calc ‖D i x - D j y‖ ≤ ‖D i x‖ + ‖D j y‖ := norm_sub_le _ _
          _ ≤ (Lβ / 2) * ‖x - p‖ ^ α + (Lβ / 2) * ‖q - y‖ ^ α := add_le_add hi hj
          _ ≤ (Lβ / 2) * (2 * ‖x - y‖ ^ α) := by nlinarith
          _ = Lβ * ‖x - y‖ ^ α := by ring
    · push Not at hy; rw [hD_out hy, sub_zero]
      obtain ⟨p, hp_not, hxp_eq⟩ := lineMap_frontier_mem_ball_exit hxi (hy i)
      have hi := hsemi i x p; rw [hD_zero hp_not, sub_zero] at hi
      have h1 : ‖x - p‖ ^ α ≤ ‖x - y‖ ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_nonneg (p - y)]) hα.le
      calc ‖D i x‖ ≤ (Lβ / 2) * ‖x - p‖ ^ α := hi
        _ ≤ Lβ * ‖x - y‖ ^ α := by nlinarith [Real.rpow_nonneg (norm_nonneg (x - y)) α]
  · push Not at hx; rw [hD_out hx, zero_sub, norm_neg]
    by_cases hy : ∃ j, y ∈ Metric.ball (z j) r
    · rcases hy with ⟨j, hyj⟩; rw [hD_in hyj]
      obtain ⟨q, hq_not, hyq_eq⟩ := lineMap_frontier_mem_ball_exit hyj (hx j)
      have hj := hsemi j q y; rw [hD_zero hq_not, zero_sub, norm_neg] at hj
      have hqy_le : ‖q - y‖ ≤ ‖x - y‖ := by
        rw [norm_sub_rev q y, norm_sub_rev x y]; linarith [norm_nonneg (y - q), norm_nonneg (q - x)]
      have h2 : ‖q - y‖ ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow (norm_nonneg _) hqy_le hα.le
      calc ‖D j y‖ ≤ (Lβ / 2) * ‖q - y‖ ^ α := hj
        _ ≤ Lβ * ‖x - y‖ ^ α := by nlinarith [Real.rpow_nonneg (norm_nonneg (x - y)) α]
    · push Not at hy; rw [hD_out hy, norm_zero]
      exact mul_nonneg hLβ (Real.rpow_nonneg (norm_nonneg _) _)
private lemma exists_finset_eventuallyEq_tsum {d : ℕ} {ι : Type*}
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, {i | (U ∩ Function.support (g i)).Nonempty}.Finite)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ S : Finset ι, (fun w ↦ ∑' i, g i w) =ᶠ[𝓝 x] fun w ↦ ∑ i ∈ S, g i w := by
  classical
  obtain ⟨U, hU, hfin⟩ := hloc x
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [hU] with w hw
  exact tsum_eq_sum fun i hi ↦ by
    by_contra hne; exact hi (hfin.mem_toFinset.mpr ⟨w, hw, Function.mem_support.mpr hne⟩)

/-- Pointwise sum of a family of functions supported on pairwise `2r`-separated open balls
`Metric.ball (z i) r` preserves `holderSeminormClass d β Lβ` when each summand lies in
`holderSeminormClass d β (Lβ / 2)`. -/
theorem tsum_mem_holderSeminormClass_of_disjoint_balls {d : ℕ} (hd : 0 < d) {ι : Type*}
    {β Lβ : ℝ} (hβ : 0 < β) (hLβ : 0 ≤ Lβ) {z : ι → EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hsep : ∀ i j, i ≠ j → 2 * r ≤ dist (z i) (z j)) {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ i, Function.support (g i) ⊆ Metric.ball (z i) r)
    (hsemi : ∀ i, g i ∈ holderSeminormClass d β (Lβ / 2))
    (hdiff : 1 < β → ∀ i, ContDiff ℝ (strictFloorNat β) (g i))
    (hloc : 1 < β → ∀ x, ∃ U ∈ 𝓝 x, {i | (U ∩ Function.support (g i)).Nonempty}.Finite) :
    (fun x ↦ ∑' i, g i x) ∈ holderSeminormClass d β Lβ := by
  classical
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑' i, g i x
  have hdisj := mem_ball_pairwise_disjoint_of_dist hsep
  have htsum_eq : ∀ {i x}, x ∈ Metric.ball (z i) r → G x = g i x :=
    fun {i x} hxi ↦ tsum_eq_single i fun j hji ↦ by
      by_contra hne; exact (Set.disjoint_left.mp (hdisj hji.symm)) hxi
        (hsupp j (Function.mem_support.mpr hne))
  have htsum_zero : ∀ {x}, (∀ i, x ∉ Metric.ball (z i) r) → G x = 0 := fun {x} hx ↦ by
    have hz : ∀ i ∉ (∅ : Finset ι), g i x = 0 := fun i _ ↦ by
      by_contra hne; exact hx i (hsupp i (Function.mem_support.mpr hne))
    change ∑' i, g i x = 0; rw [tsum_eq_sum hz, Finset.sum_empty]
  change G ∈ holderSeminormClass d β Lβ
  by_cases hβ1 : β ≤ 1
  · rw [mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩]
    simpa only [Real.norm_eq_abs] using tsum_ball_norm_bridge hβ hLβ hdisj htsum_eq htsum_zero
      (fun hx ↦ by by_contra hne; exact hx (hsupp _ (Function.mem_support.mpr hne)))
      fun i x y ↦ (mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩).mp (hsemi i) x y
  · have hβgt : 1 < β := not_le.mp hβ1
    have hcd := hdiff hβgt
    have hG_cd : ContDiff ℝ (strictFloorNat β) G := contDiff_iff_contDiffAt.mpr fun x ↦ by
      obtain ⟨S, hG_eq⟩ := exists_finset_eventuallyEq_tsum (hloc hβgt) x
      exact (ContDiff.sum fun i _ ↦ hcd i).contDiffAt.congr_of_eventuallyEq hG_eq
    have hD_in : ∀ {i x}, x ∈ Metric.ball (z i) r → iteratedFDeriv ℝ (strictFloorNat β) G x =
          iteratedFDeriv ℝ (strictFloorNat β) (g i) x := fun {i x} hxi ↦ by
      have hev : G =ᶠ[𝓝 x] g i := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxi] with w hw; exact htsum_eq hw
      exact (hev.iteratedFDeriv ℝ _).eq_of_nhds
    have hD_out : ∀ {x}, (∀ i, x ∉ Metric.ball (z i) r) →
        iteratedFDeriv ℝ (strictFloorNat β) G x = 0 := fun {x} hx ↦ by
      obtain ⟨S, hG_eq⟩ := exists_finset_eventuallyEq_tsum (hloc hβgt) x
      rw [(hG_eq.iteratedFDeriv ℝ _).eq_of_nhds,
        iteratedFDeriv_fun_sum_apply fun i _ ↦ (hcd i).contDiffAt]
      exact Finset.sum_eq_zero fun i _ ↦
        iteratedFDeriv_eq_zero_of_outside_ball hd (hcd i) (hsupp i) (hx i)
    rw [mem_holderSeminormClass_of_one_lt hβgt]
    exact ⟨isTimesDifferentiable_of_contDiff hG_cd,
      tsum_ball_norm_bridge (sub_strictFloorNat_pos hβ) hLβ hdisj hD_in hD_out
        (fun {i p} hp ↦ iteratedFDeriv_eq_zero_of_outside_ball hd (hcd i) (hsupp i) hp)
        (fun i x y ↦ ((mem_holderSeminormClass_of_one_lt hβgt).mp (hsemi i)).2 x y)⟩

/-- Full Hölder-class version of `tsum_mem_holderSeminormClass_of_disjoint_balls`: adding a
locally finite family `(g i)` supported on pairwise `2r`-separated open balls `Metric.ball (z i) r`
to a constant baseline `c` yields a function in `holderClassScalar d β L Lβ`. -/
theorem add_tsum_mem_holderClassScalar_of_disjoint_balls {d : ℕ} (hd : 0 < d) {ι : Type*}
    {β : ℝ} (hβ : 0 < β) {z : ι → EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hsep : ∀ i j, i ≠ j → 2 * r ≤ dist (z i) (z j)) {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ i, Function.support (g i) ⊆ Metric.ball (z i) r) (hcd : ∀ i, ContDiff ℝ ∞ (g i))
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, {i | (U ∩ Function.support (g i)).Nonempty}.Finite)
    {L_pert : Fin (strictFloorNat β + 1) → ℝ} {Lβ_pert : ℝ} (hLβ_pert : 0 ≤ Lβ_pert)
    (hsemi_g : ∀ i, g i ∈ holderSeminormClass d β (Lβ_pert / 2))
    (hbound_g : ∀ k : Fin (strictFloorNat β + 1),
      ∀ i x, ‖iteratedFDeriv ℝ k.1 (g i) x‖ ≤ L_pert k / 2)
    {c : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hc : |c| + L_pert 0 / 2 ≤ L 0)
    (hLk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → L_pert k / 2 ≤ L k)
    (hLβ : Lβ_pert ≤ Lβ) (hL_pert_nonneg : ∀ k, 0 ≤ L_pert k) :
    (fun x ↦ c + ∑' i, g i x) ∈ holderClassScalar d β L Lβ := by
  classical
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑' i, g i x
  have hdisj := mem_ball_pairwise_disjoint_of_dist hsep
  have htsum_eq : ∀ {i x}, x ∈ Metric.ball (z i) r → G x = g i x :=
    fun {i x} hxi ↦ tsum_eq_single i fun j hji ↦ by
      by_contra hne; exact (Set.disjoint_left.mp (hdisj hji.symm)) hxi
        (hsupp j (Function.mem_support.mpr hne))
  have hG_cd : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr fun x ↦ by
    obtain ⟨S, hG_eq⟩ := exists_finset_eventuallyEq_tsum hloc x
    exact (ContDiff.sum fun i _ ↦ hcd i).contDiffAt.congr_of_eventuallyEq hG_eq
  have hadd_cd : ContDiff ℝ ∞ (fun x ↦ c + G x) := contDiff_const.add hG_cd
  have hderiv_const_add : ∀ {m : ℕ} (hm : m ≠ 0) (w : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ m (fun y ↦ c + G y) w = iteratedFDeriv ℝ m G w := fun {m} hm w ↦ by
    change iteratedFDeriv ℝ m ((fun _ ↦ c) + G) w = _
    rw [iteratedFDeriv_add_apply contDiff_const.contDiffAt (hG_cd.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_of_ne hm c, Pi.zero_apply, zero_add]
  have hG_deriv_le : ∀ k : Fin (strictFloorNat β + 1),
      ∀ x, ‖iteratedFDeriv ℝ k.1 G x‖ ≤ L_pert k / 2 := fun k x ↦ by
    by_cases hx : ∃ i, x ∈ Metric.ball (z i) r
    · rcases hx with ⟨i, hxi⟩
      have hev : G =ᶠ[𝓝 x] g i := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxi] with w hw; exact htsum_eq hw
      rw [(hev.iteratedFDeriv ℝ k.1).eq_of_nhds]; exact hbound_g k i x
    · push Not at hx
      obtain ⟨S, hG_eq⟩ := exists_finset_eventuallyEq_tsum hloc x
      rw [(hG_eq.iteratedFDeriv ℝ k.1).eq_of_nhds,
        iteratedFDeriv_fun_sum_apply fun i _ ↦ (hcd i).contDiffAt.of_le (by simp),
        Finset.sum_eq_zero fun i _ ↦
          iteratedFDeriv_eq_zero_of_outside_ball hd ((hcd i).of_le (by simp)) (hsupp i) (hx i),
        norm_zero]
      linarith [hL_pert_nonneg k]
  have hG_semi : G ∈ holderSeminormClass d β Lβ :=
    holderSeminormClass_mono hLβ <| tsum_mem_holderSeminormClass_of_disjoint_balls hd hβ hLβ_pert
      hsep hsupp hsemi_g (fun _ i ↦ (hcd i).of_le (by simp)) (fun _ x ↦ hloc x)
  rw [mem_holderClassScalar_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · by_cases hβ1 : β ≤ 1
    · rw [mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩] at hG_semi ⊢
      exact fun x y ↦ by simpa using hG_semi x y
    · have hβgt : 1 < β := not_le.mp hβ1
      rw [mem_holderSeminormClass_of_one_lt hβgt] at hG_semi ⊢
      refine ⟨isTimesDifferentiable_of_contDiff_top hadd_cd _, fun x y ↦ ?_⟩
      have hne := Nat.ne_of_gt (one_le_strictFloorNat_of_one_lt hβgt)
      rw [hderiv_const_add hne x, hderiv_const_add hne y]; exact hG_semi.2 x y
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [Fin.val_zero, Nat.cast_zero, mem_holderSeminormClass_zero_iff]
      intro x
      have hGx : |G x| ≤ L_pert 0 / 2 := by
        have h0 := hG_deriv_le 0 x
        rwa [Fin.val_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      exact (abs_add_le c (G x)).trans ((add_le_add_right hGx |c|).trans hc)
    · refine holderSeminormClass_mono (hLk k hk)
        (mem_holderSeminormClass_natCast_of_norm_iteratedFDeriv_le
          (isTimesDifferentiable_of_contDiff_top hadd_cd k.1) fun x ↦ ?_)
      rw [hderiv_const_add (fun h ↦ hk (Fin.ext h)) x]; exact hG_deriv_le k x

end

end Papers.arxiv_2407_14993

end
