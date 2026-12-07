module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Liqun Qi, Xiangke Wang, Chunfeng Cui, "Augmented Quaternion and Augmented Unit Quaternion
   Optimization", arXiv:2301.03174 (v1), https://arxiv.org/abs/2301.03174. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2301_03174.Algebra

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Augmented Unit Quaternion Optimization: Hand-Eye Calibration and Pose-Graph SLAM

Optimization theory for augmented unit quaternions (`𝔸𝕌ⁿ`) and its smooth `7n`-dimensional
spherical equality-constrained reformulation from `main.tex`
(`arXiv:2301.03174v1`, Section 5), proved under standard Lean axioms:

* **Main declarations**: `auqObjective`, `auqObjective_eq_half_sum`, `auqObjective_eq_coord_sum`,
  `auqObjective_eq_zero_iff`, `isMinOn_and_sInf_eq_zero_of_eq_zero`, `sphereConstraint`,
  `IsSphericalFeasible`, `contDiff_omega_sphereConstraint`, `contDiff_infty_sphereConstraint`,
  `finrank_fin_seven_vec`, `auqVecEquivSphericalFeasible`,
  `auqObjective_spherical_constrained_equiv`, `aqCoordObjective`, `smooth_spherical_transfer_omega`,
  `smooth_spherical_transfer_infty`, `handEyeResidual`, `handEyeObjective`,
  `handEyeAmbientObjective`, `handEyeObjective_eq_zero_iff`, `handEye_seven_var_spherical_equiv`,
  `exists_nontrivial_handEye_calibration`, `robotWorldResidual`, `robotWorldObjective`,
  `robotWorldAmbientObjective`, `robotWorldObjective_eq_zero_iff`,
  `robotWorld_fourteen_var_spherical_equiv`, `robotWorldObjective_diag`,
  `exists_nontrivial_robotWorld_calibration`, `slamResidual`, `slamObjective`,
  `slamAmbientResidual`, `slamAmbientObjective`, `slamObjective_eq_zero_iff`,
  `slamResidual_mul_left`, `slamObjective_mul_left`, `slam_spherical_constrained_equiv`,
  `slamCycleDigraph`, `exists_nontrivial_slam_calibration`.
* **Source correspondence** (`arXiv:2301.03174v1`):
  Section 5 (Eqs. (28)–(31)) and Examples 5.1 (Eqs. (32)–(34)), 5.2 (Eqs. (35)–(38)),
  and 5.3 (Eqs. (39)–(41)).
-/

public section

namespace Papers.arxiv_2301_03174

open scoped ContDiff Matrix Quaternion RealInnerProductSpace

/-! ### General `7n`-dimensional augmented unit quaternion optimization -/

/-- Objective `(1 / 2) ‖z(vx)‖_σ²` of an augmented unit quaternion optimization problem. -/
noncomputable def auqObjective (σ : ℝ) {n m : ℕ}
    (z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion))
    (vx : Fin n → AugmentedUnitQuaternion) : ℝ :=
  (1 / 2 : ℝ) * AugmentedQuaternion.vecWeightedNorm σ (z vx) ^ 2
/-- Explicit definition of `auqObjective`. -/
theorem auqObjective_def (σ : ℝ) {n m : ℕ}
    (z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion))
    (vx : Fin n → AugmentedUnitQuaternion) :
    auqObjective σ z vx = (1 / 2 : ℝ) * AugmentedQuaternion.vecWeightedNorm σ (z vx) ^ 2 := by rfl

private theorem norm_trans_sq_eq_coord_sum (t : EuclideanSpace ℝ (Fin 3)) :
    ‖t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

/-- Quadratic expansion of `auqObjective σ z vx` for `0 ≤ σ`, free of square-root singularities. -/
theorem auqObjective_eq_half_sum {σ : ℝ} (hσ : 0 ≤ σ) {n m : ℕ}
    (z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion))
    (vx : Fin n → AugmentedUnitQuaternion) : auqObjective σ z vx =
      (1 / 2 : ℝ) * ∑ j : Fin m, (Quaternion.normSq (z vx j).quat + σ * ‖(z vx j).trans‖ ^ 2) := by
  rw [auqObjective_def, AugmentedQuaternion.vecWeightedNorm_sq]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun j _ ↦ AugmentedQuaternion.weightedNorm_sq hσ (z vx j))
/-- Explicit seven-component real polynomial expansion of `auqObjective σ z vx` for `0 ≤ σ`. -/
theorem auqObjective_eq_coord_sum {σ : ℝ} (hσ : 0 ≤ σ) {n m : ℕ}
    (z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion))
    (vx : Fin n → AugmentedUnitQuaternion) : auqObjective σ z vx = (1 / 2 : ℝ) * ∑ j : Fin m,
      ((z vx j).quat.re ^ 2 + (z vx j).quat.imI ^ 2 + (z vx j).quat.imJ ^ 2 +
        (z vx j).quat.imK ^ 2 + σ * ((z vx j).trans 0 ^ 2 + (z vx j).trans 1 ^ 2 +
        (z vx j).trans 2 ^ 2)) := by
  rw [auqObjective_eq_half_sum hσ]; refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl ?_)
  intro j _; rw [Quaternion.normSq_def', norm_trans_sq_eq_coord_sum]
/-- Nonnegativity of `auqObjective σ z vx`. -/
theorem auqObjective_nonneg (σ : ℝ) {n m : ℕ}
    (z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion))
    (vx : Fin n → AugmentedUnitQuaternion) : 0 ≤ auqObjective σ z vx := by
  rw [auqObjective_def]; exact mul_nonneg (by norm_num) (sq_nonneg _)
/-- The feasible domain `Fin n → AugmentedUnitQuaternion` is nonempty (`fun _ ↦ 1`). -/
theorem auqVec_nonempty (n : ℕ) : Nonempty (Fin n → AugmentedUnitQuaternion) := ⟨fun _ ↦ 1⟩
/-- The range of `auqObjective σ z` is bounded below by `0`. -/
theorem bddBelow_range_auqObjective (σ : ℝ) {n m : ℕ}
    (z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion)) :
    BddBelow (Set.range (auqObjective σ z)) :=
  ⟨0, by rintro _ ⟨vx, rfl⟩; exact auqObjective_nonneg σ z vx⟩
/-- At any zero-residual point `z vx = 0`, `auqObjective σ z vx = 0`. -/
theorem auqObjective_eq_zero_of_eq_zero (σ : ℝ) {n m : ℕ}
    {z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion)}
    {vx : Fin n → AugmentedUnitQuaternion} (hz : z vx = 0) : auqObjective σ z vx = 0 := by
  rw [auqObjective_def, hz, AugmentedQuaternion.vecWeightedNorm_zero]; norm_num
/-- For `σ > 0`, `auqObjective σ z vx = 0` if and only if the residual `z vx` vanishes. -/
theorem auqObjective_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {n m : ℕ}
    (z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion))
    (vx : Fin n → AugmentedUnitQuaternion) : auqObjective σ z vx = 0 ↔ z vx = 0 := by
  rw [auqObjective_def, mul_eq_zero, sq_eq_zero_iff,
    AugmentedQuaternion.vecWeightedNorm_eq_zero_iff hσ]
  exact ⟨fun h ↦ h.resolve_left (by norm_num), Or.inr⟩
/-- Any zero-residual configuration `z vx = 0` globally minimizes `auqObjective σ z`. -/
theorem isMinOn_and_sInf_eq_zero_of_eq_zero (σ : ℝ) {n m : ℕ}
    {z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion)}
    {vx : Fin n → AugmentedUnitQuaternion} (hz : z vx = 0) :
    IsMinOn (auqObjective σ z) Set.univ vx ∧ sInf (Set.range (auqObjective σ z)) = 0 := by
  have h0 := auqObjective_eq_zero_of_eq_zero σ hz
  exact ⟨isMinOn_iff.mpr fun y _ ↦ h0 ▸ auqObjective_nonneg σ z y,
    le_antisymm (csInf_le (bddBelow_range_auqObjective σ z) ⟨vx, h0⟩)
      (le_csInf ⟨0, ⟨vx, h0⟩⟩ (by rintro _ ⟨y, rfl⟩; exact auqObjective_nonneg σ z y))⟩

/-- Individual `i`-th unit-sphere constraint `(v i 0)² + (v i 1)² + (v i 2)² + (v i 3)² - 1`. -/
def sphereConstraint {n : ℕ} (i : Fin n) (v : Fin n → Fin 7 → ℝ) : ℝ :=
  (v i 0) ^ 2 + (v i 1) ^ 2 + (v i 2) ^ 2 + (v i 3) ^ 2 - 1
/-- Explicit unapplied definition of `sphereConstraint`. -/
theorem sphereConstraint_def {n : ℕ} (i : Fin n) : sphereConstraint i =
    fun v : Fin n → Fin 7 → ℝ ↦ (v i 0) ^ 2 + (v i 1) ^ 2 + (v i 2) ^ 2 + (v i 3) ^ 2 - 1 := by rfl
/-- Evaluation formula for `sphereConstraint`. -/
@[simp, grind =] theorem sphereConstraint_apply {n : ℕ} (i : Fin n) (v : Fin n → Fin 7 → ℝ) :
    sphereConstraint i v = (v i 0) ^ 2 + (v i 1) ^ 2 + (v i 2) ^ 2 + (v i 3) ^ 2 - 1 := by rfl
/-- Spherical feasibility predicate on `Fin n → Fin 7 → ℝ`. -/
def IsSphericalFeasible {n : ℕ} (v : Fin n → Fin 7 → ℝ) : Prop :=
  ∀ i : Fin n, (v i 0) ^ 2 + (v i 1) ^ 2 + (v i 2) ^ 2 + (v i 3) ^ 2 = 1
/-- Explicit definition of `IsSphericalFeasible`. -/
theorem isSphericalFeasible_def {n : ℕ} (v : Fin n → Fin 7 → ℝ) : IsSphericalFeasible v =
    ∀ i : Fin n, (v i 0) ^ 2 + (v i 1) ^ 2 + (v i 2) ^ 2 + (v i 3) ^ 2 = 1 := by rfl
/-- Characterization of `IsSphericalFeasible v` by the `n` unit-sphere equations. -/
@[simp, grind =] theorem isSphericalFeasible_iff {n : ℕ} {v : Fin n → Fin 7 → ℝ} :
    IsSphericalFeasible v ↔
      ∀ i : Fin n, (v i 0) ^ 2 + (v i 1) ^ 2 + (v i 2) ^ 2 + (v i 3) ^ 2 = 1 := by rfl
/-- Equivalence between `IsSphericalFeasible v` and vanishing of all `sphereConstraint i v`. -/
theorem isSphericalFeasible_iff_sphereConstraint_eq_zero {n : ℕ} (v : Fin n → Fin 7 → ℝ) :
    IsSphericalFeasible v ↔ ∀ i : Fin n, sphereConstraint i v = 0 := by
  simp only [isSphericalFeasible_iff, sphereConstraint_apply, sub_eq_zero]

private theorem contDiff_pi_apply {k : WithTop ℕ∞} {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) :
    ContDiff ℝ k (fun x : ∀ j, E j ↦ x i) := (ContinuousLinearMap.proj (R := ℝ) (φ := E) i).contDiff

/-- Each spherical constraint function `sphereConstraint i` is real-analytic (`ContDiff ℝ ω`). -/
theorem contDiff_omega_sphereConstraint {n : ℕ} (i : Fin n) :
    ContDiff ℝ ω (sphereConstraint (n := n) i) := by
  have hp (j : Fin 7) : ContDiff ℝ ω (fun v : Fin n → Fin 7 → ℝ ↦ v i j) :=
    (contDiff_pi_apply j).comp (contDiff_pi_apply i)
  rw [sphereConstraint_def]; have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  fun_prop
/-- Each spherical constraint function `sphereConstraint i` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_infty_sphereConstraint {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (sphereConstraint (n := n) i) := (contDiff_omega_sphereConstraint i).of_le le_top
/-- The ambient real coordinate space `Fin n → Fin 7 → ℝ` has dimension `7 * n`. -/
theorem finrank_fin_seven_vec (n : ℕ) : Module.finrank ℝ (Fin n → Fin 7 → ℝ) = 7 * n := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Module.finrank_fin_fun, mul_comm]

/-- Explicit bijection between `𝔸𝕌ⁿ` and `{v : Fin n → Fin 7 → ℝ // IsSphericalFeasible v}`. -/
noncomputable def auqVecEquivSphericalFeasible (n : ℕ) :
    (Fin n → AugmentedUnitQuaternion) ≃ {v : Fin n → Fin 7 → ℝ // IsSphericalFeasible v} where
  toFun vx := ⟨fun i ↦ AugmentedQuaternion.linearEquivFinSeven (vx i : AugmentedQuaternion),
    fun i ↦ by have hns := (vx i).normSq_eq; rw [Quaternion.normSq_def'] at hns; exact hns⟩
  invFun v := fun i ↦ ⟨(AugmentedQuaternion.linearEquivFinSeven.symm (v.1 i)).quat,
    (AugmentedQuaternion.linearEquivFinSeven.symm (v.1 i)).trans,
    by rw [Quaternion.normSq_def']; exact v.2 i⟩
  left_inv vx := funext fun i ↦ AugmentedUnitQuaternion.toAQ_injective
    (AugmentedQuaternion.linearEquivFinSeven.symm_apply_apply (vx i : AugmentedQuaternion))
  right_inv v := Subtype.ext (funext fun i ↦
    AugmentedQuaternion.linearEquivFinSeven.apply_symm_apply (v.1 i))
/-- Forward coordinate formula for `auqVecEquivSphericalFeasible`. -/
@[simp, grind =] theorem coe_auqVecEquivSphericalFeasible {n : ℕ}
    (vx : Fin n → AugmentedUnitQuaternion) (i : Fin n) : (auqVecEquivSphericalFeasible n vx).1 i =
      AugmentedQuaternion.linearEquivFinSeven (vx i : AugmentedQuaternion) := by rfl
/-- Inverse coercion formula for `auqVecEquivSphericalFeasible`. -/
@[simp, grind =] theorem toAQ_auqVecEquivSphericalFeasible_symm {n : ℕ}
    (v : {v : Fin n → Fin 7 → ℝ // IsSphericalFeasible v}) (i : Fin n) :
    (((auqVecEquivSphericalFeasible n).symm v i : AugmentedUnitQuaternion) :
      AugmentedQuaternion) = AugmentedQuaternion.linearEquivFinSeven.symm (v.1 i) := by rfl

/-- Exact infimum and minimizer equivalence between `auqObjective σ z` on `𝔸𝕌ⁿ` and any
`7n`-variable objective `F` agreeing with `auqObjective σ z` on the `n` unit spheres. -/
theorem auqObjective_spherical_constrained_equiv (σ : ℝ) {n m : ℕ}
    (z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion))
    {F : (Fin n → Fin 7 → ℝ) → ℝ} (hF : ∀ vx : Fin n → AugmentedUnitQuaternion,
      F (auqVecEquivSphericalFeasible n vx).1 = auqObjective σ z vx) :
    sInf (F '' {v : Fin n → Fin 7 → ℝ | ∀ i, sphereConstraint i v = 0}) =
        sInf (Set.range (auqObjective σ z)) ∧
      ∀ vx : Fin n → AugmentedUnitQuaternion,
        IsMinOn F {v : Fin n → Fin 7 → ℝ | ∀ i, sphereConstraint i v = 0}
          (auqVecEquivSphericalFeasible n vx).1 ↔ IsMinOn (auqObjective σ z) Set.univ vx := by
  have himg : F '' {v | ∀ i, sphereConstraint i v = 0} = Set.range (auqObjective σ z) := by
    ext r; refine ⟨?_, fun ⟨vx, hr⟩ ↦ ⟨_, (isSphericalFeasible_iff_sphereConstraint_eq_zero _).mp
      (auqVecEquivSphericalFeasible n vx).2, hr ▸ hF vx⟩⟩
    rintro ⟨v, hv, rfl⟩; have hfeas := (isSphericalFeasible_iff_sphereConstraint_eq_zero v).mpr hv
    let vx := (auqVecEquivSphericalFeasible n).symm ⟨v, hfeas⟩
    have hvx : (auqVecEquivSphericalFeasible n vx).1 = v :=
      congrArg Subtype.val ((auqVecEquivSphericalFeasible n).apply_symm_apply ⟨v, hfeas⟩)
    exact ⟨vx, by rw [← hF vx, hvx]⟩
  refine ⟨congrArg sInf himg, fun vx ↦ ?_⟩; rw [isMinOn_iff, isMinOn_iff, hF vx]
  refine ⟨fun h y _ ↦ (hF y) ▸ h _ ((isSphericalFeasible_iff_sphereConstraint_eq_zero _).mp
    (auqVecEquivSphericalFeasible n y).2), fun h v hv ↦ ?_⟩
  have hfeas := (isSphericalFeasible_iff_sphereConstraint_eq_zero v).mpr hv
  let y := (auqVecEquivSphericalFeasible n).symm ⟨v, hfeas⟩
  have hy : (auqVecEquivSphericalFeasible n y).1 = v :=
    congrArg Subtype.val ((auqVecEquivSphericalFeasible n).apply_symm_apply ⟨v, hfeas⟩)
  rw [← hy, hF y]; exact h y trivial

/-- Real `7n`-variable objective on `Fin n → Fin 7 → ℝ` induced by an ambient map `Z`. -/
noncomputable def aqCoordObjective (σ : ℝ) {n m : ℕ}
    (Z : (Fin n → AugmentedQuaternion) → (Fin m → AugmentedQuaternion)) (v : Fin n → Fin 7 → ℝ) :
    ℝ := (1 / 2 : ℝ) * ∑ j : Fin m,
  (Quaternion.normSq (Z (fun i ↦ AugmentedQuaternion.linearEquivFinSeven.symm (v i)) j).quat +
    σ * ‖(Z (fun i ↦ AugmentedQuaternion.linearEquivFinSeven.symm (v i)) j).trans‖ ^ 2)
/-- Explicit definition of `aqCoordObjective`. -/
theorem aqCoordObjective_def (σ : ℝ) {n m : ℕ}
    (Z : (Fin n → AugmentedQuaternion) → (Fin m → AugmentedQuaternion)) (v : Fin n → Fin 7 → ℝ) :
    aqCoordObjective σ Z v = (1 / 2 : ℝ) * ∑ j : Fin m,
      (Quaternion.normSq (Z (fun i ↦ AugmentedQuaternion.linearEquivFinSeven.symm (v i)) j).quat +
        σ * ‖(Z (fun i ↦ AugmentedQuaternion.linearEquivFinSeven.symm (v i)) j).trans‖ ^ 2) := by
  rfl

private noncomputable def cleFinSeven : AugmentedQuaternion ≃L[ℝ] (Fin 7 → ℝ) :=
  have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := AugmentedQuaternion)
    (by rw [AugmentedQuaternion.finrank_eq_seven]; norm_num)
  AugmentedQuaternion.linearEquivFinSeven.toContinuousLinearEquiv

private theorem contDiff_weightedNormSq (σ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y : AugmentedQuaternion ↦ Quaternion.normSq y.quat + σ * ‖y.trans‖ ^ 2) := by
  have hc (r : Fin 7) :
      ContDiff ℝ k (fun y : AugmentedQuaternion ↦ AugmentedQuaternion.linearEquivFinSeven y r) :=
    (contDiff_pi_apply r).comp cleFinSeven.contDiff
  have heq : (fun y : AugmentedQuaternion ↦ Quaternion.normSq y.quat + σ * ‖y.trans‖ ^ 2) =
      fun y ↦ (AugmentedQuaternion.linearEquivFinSeven y 0) ^ 2 +
        (AugmentedQuaternion.linearEquivFinSeven y 1) ^ 2 +
        (AugmentedQuaternion.linearEquivFinSeven y 2) ^ 2 +
        (AugmentedQuaternion.linearEquivFinSeven y 3) ^ 2 + σ *
          ((AugmentedQuaternion.linearEquivFinSeven y 4) ^ 2 +
            (AugmentedQuaternion.linearEquivFinSeven y 5) ^ 2 +
            (AugmentedQuaternion.linearEquivFinSeven y 6) ^ 2) := by
    ext y; rw [Quaternion.normSq_def', norm_trans_sq_eq_coord_sum]; rfl
  rw [heq]; have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; fun_prop

private theorem contDiff_coordToAQVec {k : WithTop ℕ∞} (n : ℕ) : ContDiff ℝ k
    (fun v : Fin n → Fin 7 → ℝ ↦ fun i : Fin n ↦ AugmentedQuaternion.linearEquivFinSeven.symm
      (v i)) := contDiff_pi.mpr fun i ↦ cleFinSeven.symm.contDiff.comp (contDiff_pi_apply i)

private theorem contDiff_aqCoordObjective (σ : ℝ) {k : WithTop ℕ∞} {n m : ℕ}
    {Z : (Fin n → AugmentedQuaternion) → (Fin m → AugmentedQuaternion)} (hZ : ContDiff ℝ k Z) :
    ContDiff ℝ k (aqCoordObjective σ Z) :=
  contDiff_const.mul (ContDiff.sum fun j _ ↦ (contDiff_weightedNormSq σ).comp
    ((contDiff_pi_apply j).comp (hZ.comp (contDiff_coordToAQVec n))))

/-- Real-analyticity (`ContDiff ℝ ω`) of `aqCoordObjective σ Z` on `Fin n → Fin 7 → ℝ`. -/
theorem contDiff_omega_aqCoordObjective (σ : ℝ) {n m : ℕ}
    {Z : (Fin n → AugmentedQuaternion) → (Fin m → AugmentedQuaternion)} (hZ : ContDiff ℝ ω Z) :
    ContDiff ℝ ω (aqCoordObjective σ Z) := contDiff_aqCoordObjective σ hZ
/-- Smoothness (`ContDiff ℝ ∞`) of `aqCoordObjective σ Z` on `Fin n → Fin 7 → ℝ`. -/
theorem contDiff_infty_aqCoordObjective (σ : ℝ) {n m : ℕ}
    {Z : (Fin n → AugmentedQuaternion) → (Fin m → AugmentedQuaternion)} (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (aqCoordObjective σ Z) := contDiff_aqCoordObjective σ hZ

private theorem smooth_spherical_transfer {k : WithTop ℕ∞} {σ : ℝ} (hσ : 0 ≤ σ) {n m : ℕ}
    {z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion)}
    {Z : (Fin n → AugmentedQuaternion) → (Fin m → AugmentedQuaternion)} (hZ : ContDiff ℝ k Z)
    (hz : ∀ vx, z vx = Z (fun i ↦ (vx i : AugmentedQuaternion))) :
    ContDiff ℝ k (aqCoordObjective σ Z) ∧
      sInf (aqCoordObjective σ Z '' {v : Fin n → Fin 7 → ℝ | ∀ i, sphereConstraint i v = 0}) =
        sInf (Set.range (auqObjective σ z)) ∧
      ∀ vx : Fin n → AugmentedUnitQuaternion,
        IsMinOn (aqCoordObjective σ Z) {v : Fin n → Fin 7 → ℝ | ∀ i, sphereConstraint i v = 0}
          (auqVecEquivSphericalFeasible n vx).1 ↔ IsMinOn (auqObjective σ z) Set.univ vx := by
  have hagree (vx : Fin n → AugmentedUnitQuaternion) :
      aqCoordObjective σ Z (auqVecEquivSphericalFeasible n vx).1 = auqObjective σ z vx := by
    have hfun : (fun i : Fin n ↦ AugmentedQuaternion.linearEquivFinSeven.symm
        ((auqVecEquivSphericalFeasible n vx).1 i)) = fun i ↦ (vx i : AugmentedQuaternion) :=
      funext fun i ↦ by rw [coe_auqVecEquivSphericalFeasible, LinearEquiv.symm_apply_apply]
    rw [aqCoordObjective_def, auqObjective_eq_half_sum hσ, hz vx, hfun]
  rcases auqObjective_spherical_constrained_equiv σ z hagree with ⟨hinf, hmin⟩
  exact ⟨contDiff_aqCoordObjective σ hZ, hinf, hmin⟩

/-- Real-analytic smoothness and constrained-optimization transfer to `Fin n → Fin 7 → ℝ`. -/
theorem smooth_spherical_transfer_omega {σ : ℝ} (hσ : 0 ≤ σ) {n m : ℕ}
    {z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion)}
    {Z : (Fin n → AugmentedQuaternion) → (Fin m → AugmentedQuaternion)} (hZ : ContDiff ℝ ω Z)
    (hz : ∀ vx, z vx = Z (fun i ↦ (vx i : AugmentedQuaternion))) :
    ContDiff ℝ ω (aqCoordObjective σ Z) ∧
      sInf (aqCoordObjective σ Z '' {v : Fin n → Fin 7 → ℝ | ∀ i, sphereConstraint i v = 0}) =
        sInf (Set.range (auqObjective σ z)) ∧
      ∀ vx : Fin n → AugmentedUnitQuaternion,
        IsMinOn (aqCoordObjective σ Z) {v : Fin n → Fin 7 → ℝ | ∀ i, sphereConstraint i v = 0}
          (auqVecEquivSphericalFeasible n vx).1 ↔ IsMinOn (auqObjective σ z) Set.univ vx :=
  smooth_spherical_transfer hσ hZ hz
/-- `C^∞` smoothness and constrained-optimization transfer to `Fin n → Fin 7 → ℝ`. -/
theorem smooth_spherical_transfer_infty {σ : ℝ} (hσ : 0 ≤ σ) {n m : ℕ}
    {z : (Fin n → AugmentedUnitQuaternion) → (Fin m → AugmentedQuaternion)}
    {Z : (Fin n → AugmentedQuaternion) → (Fin m → AugmentedQuaternion)} (hZ : ContDiff ℝ ∞ Z)
    (hz : ∀ vx, z vx = Z (fun i ↦ (vx i : AugmentedQuaternion))) :
    ContDiff ℝ ∞ (aqCoordObjective σ Z) ∧
      sInf (aqCoordObjective σ Z '' {v : Fin n → Fin 7 → ℝ | ∀ i, sphereConstraint i v = 0}) =
        sInf (Set.range (auqObjective σ z)) ∧
      ∀ vx : Fin n → AugmentedUnitQuaternion,
        IsMinOn (aqCoordObjective σ Z) {v : Fin n → Fin 7 → ℝ | ∀ i, sphereConstraint i v = 0}
          (auqVecEquivSphericalFeasible n vx).1 ↔ IsMinOn (auqObjective σ z) Set.univ vx :=
  smooth_spherical_transfer hσ hZ hz

/-! ### Shiu–Ahmad / Tsai–Lenz hand-eye calibration (`n = 1`) -/

/-- Hand-eye calibration residual `(a i * x) - (x * b i)` in `AugmentedQuaternion`. -/
noncomputable def handEyeResidual {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (x : AugmentedUnitQuaternion) (i : Fin m) : AugmentedQuaternion :=
  ((a i * x : AugmentedUnitQuaternion) : AugmentedQuaternion) -
    ((x * b i : AugmentedUnitQuaternion) : AugmentedQuaternion)
/-- Explicit definition of `handEyeResidual`. -/
theorem handEyeResidual_def {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (x : AugmentedUnitQuaternion) (i : Fin m) : handEyeResidual a b x i =
      ((a i * x : AugmentedUnitQuaternion) : AugmentedQuaternion) -
        ((x * b i : AugmentedUnitQuaternion) : AugmentedQuaternion) := by rfl
/-- Evaluation formula for `handEyeResidual` via ambient multiplication in `AugmentedQuaternion`. -/
@[simp, grind =] theorem handEyeResidual_apply {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (x : AugmentedUnitQuaternion) (i : Fin m) : handEyeResidual a b x i =
      (a i : AugmentedQuaternion) * (x : AugmentedQuaternion) -
        (x : AugmentedQuaternion) * (b i : AugmentedQuaternion) := by
  rw [handEyeResidual_def, AugmentedUnitQuaternion.toAQ_mul, AugmentedUnitQuaternion.toAQ_mul]
/-- Hand-eye calibration objective `(1 / 2) ‖z(x)‖_σ²` on `AugmentedUnitQuaternion`. -/
noncomputable def handEyeObjective (σ : ℝ) {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (x : AugmentedUnitQuaternion) : ℝ :=
  auqObjective σ (fun vx : Fin 1 → AugmentedUnitQuaternion ↦ handEyeResidual a b (vx 0)) (fun _ ↦ x)
/-- Explicit definition of `handEyeObjective`. -/
theorem handEyeObjective_def (σ : ℝ) {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (x : AugmentedUnitQuaternion) : handEyeObjective σ a b x = auqObjective σ
      (fun vx : Fin 1 → AugmentedUnitQuaternion ↦ handEyeResidual a b (vx 0)) (fun _ ↦ x) := by rfl
/-- Smooth ambient polynomial objective extending `handEyeObjective` to `AugmentedQuaternion`. -/
noncomputable def handEyeAmbientObjective (σ : ℝ) {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (x : AugmentedQuaternion) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin m,
  (Quaternion.normSq ((a i : AugmentedQuaternion) * x - x * (b i : AugmentedQuaternion)).quat +
    σ * ‖((a i : AugmentedQuaternion) * x - x * (b i : AugmentedQuaternion)).trans‖ ^ 2)
/-- Explicit definition of `handEyeAmbientObjective`. -/
theorem handEyeAmbientObjective_def (σ : ℝ) {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (x : AugmentedQuaternion) : handEyeAmbientObjective σ a b x = (1 / 2 : ℝ) * ∑ i : Fin m,
      (Quaternion.normSq ((a i : AugmentedQuaternion) * x - x * (b i : AugmentedQuaternion)).quat +
        σ * ‖((a i : AugmentedQuaternion) * x - x * (b i : AugmentedQuaternion)).trans‖ ^ 2) := by
  rfl
/-- Agreement of `handEyeObjective` and `handEyeAmbientObjective` on `𝔸𝕌` for `0 ≤ σ`. -/
theorem handEyeObjective_eq_ambient {σ : ℝ} (hσ : 0 ≤ σ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) (x : AugmentedUnitQuaternion) :
    handEyeObjective σ a b x = handEyeAmbientObjective σ a b (x : AugmentedQuaternion) := by
  rw [handEyeObjective_def, auqObjective_eq_half_sum hσ, handEyeAmbientObjective_def]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [handEyeResidual_apply])
/-- Exact hand-eye calibration characterization (`σ > 0`): `handEyeObjective σ a b x = 0` iff
`∀ i, a i * x = x * b i`. -/
theorem handEyeObjective_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) (x : AugmentedUnitQuaternion) :
    handEyeObjective σ a b x = 0 ↔ ∀ i : Fin m, a i * x = x * b i := by
  rw [handEyeObjective_def, auqObjective_eq_zero_iff hσ, funext_iff]
  exact forall_congr' fun i ↦ by
    rw [Pi.zero_apply, handEyeResidual_def, sub_eq_zero, AugmentedUnitQuaternion.toAQ_inj]
/-- Any exact solution of `∀ i, a i * x = x * b i` globally minimizes `handEyeObjective σ a b`. -/
theorem isMinOn_handEyeObjective_of_calibration (σ : ℝ) {m : ℕ}
    {a b : Fin m → AugmentedUnitQuaternion} {x : AugmentedUnitQuaternion}
    (hx : ∀ i : Fin m, a i * x = x * b i) : IsMinOn (handEyeObjective σ a b) Set.univ x ∧
      sInf (Set.range (handEyeObjective σ a b)) = 0 := by
  have hz : handEyeResidual a b x = 0 :=
    funext fun i ↦ by rw [Pi.zero_apply, handEyeResidual_def, hx i, sub_self]
  have h0 : handEyeObjective σ a b x = 0 := by
    rw [handEyeObjective_def]; exact auqObjective_eq_zero_of_eq_zero σ hz
  have hnn (y : AugmentedUnitQuaternion) : 0 ≤ handEyeObjective σ a b y := by
    rw [handEyeObjective_def]; exact auqObjective_nonneg σ _ _
  exact ⟨isMinOn_iff.mpr fun y _ ↦ h0 ▸ hnn y, le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact hnn y⟩ ⟨x, h0⟩)
    (le_csInf ⟨0, ⟨x, h0⟩⟩ (by rintro _ ⟨y, rfl⟩; exact hnn y))⟩

/-- Real-analyticity (`ContDiff ℝ ω`) of `handEyeAmbientObjective σ a b` on `𝔸` and `Fin 7 → ℝ`. -/
theorem contDiff_omega_handEyeAmbientObjective (σ : ℝ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) :
    ContDiff ℝ ω (handEyeAmbientObjective σ a b) ∧ ContDiff ℝ ω (fun v : Fin 7 → ℝ ↦
      handEyeAmbientObjective σ a b (AugmentedQuaternion.linearEquivFinSeven.symm v)) := by
  have hA : ContDiff ℝ ω (handEyeAmbientObjective σ a b) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_weightedNormSq σ).comp
      ((AugmentedQuaternion.contDiff_omega_mul.comp (contDiff_const.prodMk contDiff_id)).sub
        (AugmentedQuaternion.contDiff_omega_mul.comp (contDiff_id.prodMk contDiff_const))))
  exact ⟨hA, hA.comp cleFinSeven.symm.contDiff⟩
/-- Smoothness (`ContDiff ℝ ∞`) of `handEyeAmbientObjective σ a b` on `𝔸` and `Fin 7 → ℝ`. -/
theorem contDiff_infty_handEyeAmbientObjective (σ : ℝ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) :
    ContDiff ℝ ∞ (handEyeAmbientObjective σ a b) ∧ ContDiff ℝ ∞ (fun v : Fin 7 → ℝ ↦
      handEyeAmbientObjective σ a b (AugmentedQuaternion.linearEquivFinSeven.symm v)) :=
  ⟨(contDiff_omega_handEyeAmbientObjective σ a b).1.of_le le_top,
    (contDiff_omega_handEyeAmbientObjective σ a b).2.of_le le_top⟩

/-- Seven-variable single-sphere equivalence for `handEyeObjective σ a b` (`0 ≤ σ`). -/
theorem handEye_seven_var_spherical_equiv {σ : ℝ} (hσ : 0 ≤ σ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) :
    let F := fun v : Fin 7 → ℝ ↦
      handEyeAmbientObjective σ a b (AugmentedQuaternion.linearEquivFinSeven.symm v)
    Module.finrank ℝ (Fin 7 → ℝ) = 7 ∧
      sInf (F '' {v : Fin 7 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - 1 = 0}) =
        sInf (Set.range (handEyeObjective σ a b)) ∧
      ∀ x : AugmentedUnitQuaternion,
        IsMinOn F {v : Fin 7 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - 1 = 0}
          (AugmentedQuaternion.linearEquivFinSeven (x : AugmentedQuaternion)) ↔
        IsMinOn (handEyeObjective σ a b) Set.univ x := by
  intro F
  let mkAUQ (v : Fin 7 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - 1 = 0) :
      AugmentedUnitQuaternion := ⟨(AugmentedQuaternion.linearEquivFinSeven.symm v).quat,
    (AugmentedQuaternion.linearEquivFinSeven.symm v).trans,
    by rw [Quaternion.normSq_def']; exact sub_eq_zero.mp hv⟩
  have hval (y : AugmentedUnitQuaternion) :
      F (AugmentedQuaternion.linearEquivFinSeven (y : AugmentedQuaternion)) =
        handEyeObjective σ a b y := by
    dsimp only [F]; rw [LinearEquiv.symm_apply_apply, handEyeObjective_eq_ambient hσ]
  have hmem (y : AugmentedUnitQuaternion) :
      AugmentedQuaternion.linearEquivFinSeven (y : AugmentedQuaternion) ∈
        {v : Fin 7 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - 1 = 0} := by
    have hns := y.normSq_eq; rw [Quaternion.normSq_def'] at hns; exact sub_eq_zero.mpr hns
  have himg : F '' {v | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - 1 = 0} =
      Set.range (handEyeObjective σ a b) := by
    ext r; refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨_, hmem x, hx ▸ hval x⟩⟩
    rintro ⟨v, hv, rfl⟩; exact ⟨mkAUQ v hv, handEyeObjective_eq_ambient hσ a b (mkAUQ v hv)⟩
  refine ⟨Module.finrank_fin_fun ℝ, congrArg sInf himg, fun x ↦ ?_⟩
  rw [isMinOn_iff, isMinOn_iff, hval x]
  refine ⟨fun h y _ ↦ (hval y) ▸ h _ (hmem y), fun h v hv ↦ ?_⟩
  have hy : AugmentedQuaternion.linearEquivFinSeven (mkAUQ v hv : AugmentedQuaternion) = v :=
    AugmentedQuaternion.linearEquivFinSeven.apply_symm_apply v
  rw [← hy, hval (mkAUQ v hv)]; exact h (mkAUQ v hv) trivial

private noncomputable def auqSampleI : AugmentedUnitQuaternion :=
  ⟨⟨0, 1, 0, 0⟩, WithLp.toLp 2 ![1, 0, 0], by rw [Quaternion.normSq_def']; norm_num⟩
private noncomputable def auqSampleJ : AugmentedUnitQuaternion :=
  ⟨⟨0, 0, 1, 0⟩, WithLp.toLp 2 ![0, 1, 0], by rw [Quaternion.normSq_def']; norm_num⟩
private noncomputable def auqSampleK : AugmentedUnitQuaternion :=
  ⟨⟨0, 0, 0, 1⟩, WithLp.toLp 2 ![0, 0, 1], by rw [Quaternion.normSq_def']; norm_num⟩

/-- Non-degenerate two-measurement (`m = 2`) hand-eye calibration witness with non-commuting unit
quaternions and nonzero translations where `x_star ≠ 1` achieves zero objective while `1` has
strictly positive error. -/
theorem exists_nontrivial_handEye_calibration :
    ∃ (a b : Fin 2 → AugmentedUnitQuaternion) (x_star : AugmentedUnitQuaternion),
      (a 0).quat * (a 1).quat ≠ (a 1).quat * (a 0).quat ∧
      (a 0).trans ≠ 0 ∧ (a 1).trans ≠ 0 ∧ x_star.trans ≠ 0 ∧ x_star ≠ 1 ∧
      handEyeObjective 1 a b x_star = 0 ∧ 0 < handEyeObjective 1 a b 1 := by
  let a : Fin 2 → AugmentedUnitQuaternion := ![auqSampleJ, auqSampleK]
  let x_star : AugmentedUnitQuaternion := auqSampleI
  let b : Fin 2 → AugmentedUnitQuaternion := fun r ↦ x_star⁻¹ * a r * x_star
  refine ⟨a, b, x_star, ?_,
    fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h),
    fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h),
    fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h), ?_, ?_, ?_⟩
  · intro h; have hI := congrArg QuaternionAlgebra.imI h; norm_num [a, auqSampleJ, auqSampleK] at hI
  · intro h; have hre := congrArg (fun u : AugmentedUnitQuaternion ↦ u.quat.re) h
    norm_num [x_star, auqSampleI, AugmentedUnitQuaternion.one_quat] at hre
  · rw [handEyeObjective_eq_zero_iff zero_lt_one]; intro r; simp [b, mul_assoc]
  · refine lt_of_le_of_ne
      (by rw [handEyeObjective_def]; exact auqObjective_nonneg 1 _ _) fun hz ↦ ?_
    have hcal := ((handEyeObjective_eq_zero_iff zero_lt_one a b 1).mp hz.symm) 0
    rw [mul_one, one_mul] at hcal; change a 0 = x_star⁻¹ * a 0 * x_star at hcal
    have hconj : x_star * a 0 = a 0 * x_star := by nth_rw 1 [hcal]; simp [mul_assoc]
    have hk := congrArg (fun u : AugmentedUnitQuaternion ↦ u.quat.imK) hconj
    norm_num [a, x_star, auqSampleI, auqSampleJ, AugmentedUnitQuaternion.mul_quat] at hk

/-! ### Zhuang–Roth–Sudhakar robot-world / hand-eye calibration (`n = 2`) -/

/-- Robot-world / hand-eye calibration residual `(a i * vx 0) - (vx 1 * b i)`. -/
noncomputable def robotWorldResidual {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (vx : Fin 2 → AugmentedUnitQuaternion) (i : Fin m) : AugmentedQuaternion :=
  ((a i * vx 0 : AugmentedUnitQuaternion) : AugmentedQuaternion) -
    ((vx 1 * b i : AugmentedUnitQuaternion) : AugmentedQuaternion)
/-- Explicit definition of `robotWorldResidual`. -/
theorem robotWorldResidual_def {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (vx : Fin 2 → AugmentedUnitQuaternion) (i : Fin m) :
    robotWorldResidual a b vx i = ((a i * vx 0 : AugmentedUnitQuaternion) : AugmentedQuaternion) -
      ((vx 1 * b i : AugmentedUnitQuaternion) : AugmentedQuaternion) := by rfl
/-- Evaluation formula for `robotWorldResidual` via ambient multiplication in `𝔸`. -/
@[simp, grind =] theorem robotWorldResidual_apply {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (vx : Fin 2 → AugmentedUnitQuaternion) (i : Fin m) :
    robotWorldResidual a b vx i = (a i : AugmentedQuaternion) * (vx 0 : AugmentedQuaternion) -
      (vx 1 : AugmentedQuaternion) * (b i : AugmentedQuaternion) := by
  rw [robotWorldResidual_def, AugmentedUnitQuaternion.toAQ_mul, AugmentedUnitQuaternion.toAQ_mul]
/-- Robot-world / hand-eye calibration objective `(1 / 2) ‖z(vx)‖_σ²` on `𝔸𝕌²`. -/
noncomputable def robotWorldObjective (σ : ℝ) {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (vx : Fin 2 → AugmentedUnitQuaternion) : ℝ := auqObjective σ (robotWorldResidual a b) vx
/-- Explicit definition of `robotWorldObjective`. -/
theorem robotWorldObjective_def (σ : ℝ) {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (vx : Fin 2 → AugmentedUnitQuaternion) :
    robotWorldObjective σ a b vx = auqObjective σ (robotWorldResidual a b) vx := by rfl

private noncomputable def robotWorldAmbientRes {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (vx : Fin 2 → AugmentedQuaternion) (i : Fin m) : AugmentedQuaternion :=
  (a i : AugmentedQuaternion) * vx 0 - vx 1 * (b i : AugmentedQuaternion)

/-- Smooth ambient polynomial objective on `Fin 2 → AugmentedQuaternion` for robot-world
calibration. -/
noncomputable def robotWorldAmbientObjective (σ : ℝ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) (vx : Fin 2 → AugmentedQuaternion) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, (Quaternion.normSq
    ((a i : AugmentedQuaternion) * vx 0 - vx 1 * (b i : AugmentedQuaternion)).quat +
      σ * ‖((a i : AugmentedQuaternion) * vx 0 - vx 1 * (b i : AugmentedQuaternion)).trans‖ ^ 2)
/-- Explicit definition of `robotWorldAmbientObjective`. -/
theorem robotWorldAmbientObjective_def (σ : ℝ) {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (vx : Fin 2 → AugmentedQuaternion) : robotWorldAmbientObjective σ a b vx =
      (1 / 2 : ℝ) * ∑ i : Fin m, (Quaternion.normSq
        ((a i : AugmentedQuaternion) * vx 0 - vx 1 * (b i : AugmentedQuaternion)).quat + σ *
          ‖((a i : AugmentedQuaternion) * vx 0 - vx 1 * (b i : AugmentedQuaternion)).trans‖ ^ 2) :=
  by rfl
/-- Exact robot-world calibration equivalence (`σ > 0`): `robotWorldObjective σ a b vx = 0` iff
`∀ i, a i * vx 0 = vx 1 * b i`. -/
theorem robotWorldObjective_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) (vx : Fin 2 → AugmentedUnitQuaternion) :
    robotWorldObjective σ a b vx = 0 ↔ ∀ i : Fin m, a i * vx 0 = vx 1 * b i := by
  rw [robotWorldObjective_def, auqObjective_eq_zero_iff hσ, funext_iff]
  exact forall_congr' fun i ↦ by
    rw [Pi.zero_apply, robotWorldResidual_def, sub_eq_zero, AugmentedUnitQuaternion.toAQ_inj]
/-- Any exact solution of `∀ i, a i * vx 0 = vx 1 * b i` globally minimizes
`robotWorldObjective σ a b`. -/
theorem isMinOn_robotWorldObjective_of_calibration (σ : ℝ) {m : ℕ}
    {a b : Fin m → AugmentedUnitQuaternion} {vx : Fin 2 → AugmentedUnitQuaternion}
    (hvx : ∀ i : Fin m, a i * vx 0 = vx 1 * b i) :
    IsMinOn (robotWorldObjective σ a b) Set.univ vx ∧
      sInf (Set.range (robotWorldObjective σ a b)) = 0 :=
  isMinOn_and_sInf_eq_zero_of_eq_zero σ (funext fun i ↦ by
    rw [Pi.zero_apply, robotWorldResidual_def, hvx i, sub_self])
private theorem contDiff_omega_robotWorldAmbientRes {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) : ContDiff ℝ ω (robotWorldAmbientRes a b) := by
  have h0 : ContDiff ℝ ω (fun vx : Fin 2 → AugmentedQuaternion ↦ vx 0) := contDiff_pi_apply 0
  have h1 : ContDiff ℝ ω (fun vx : Fin 2 → AugmentedQuaternion ↦ vx 1) := contDiff_pi_apply 1
  exact contDiff_pi.mpr fun _ ↦
    (AugmentedQuaternion.contDiff_omega_mul.comp (contDiff_const.prodMk h0)).sub
      (AugmentedQuaternion.contDiff_omega_mul.comp (h1.prodMk contDiff_const))

/-- Real-analyticity (`ContDiff ℝ ω`) of the robot-world ambient objective on `𝔸 × 𝔸`. -/
theorem contDiff_omega_robotWorldPairAmbient (σ : ℝ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) : ContDiff ℝ ω
      (fun p : AugmentedQuaternion × AugmentedQuaternion ↦
        robotWorldAmbientObjective σ a b ![p.1, p.2]) := by
  have hpair : ContDiff ℝ ω (fun p : AugmentedQuaternion × AugmentedQuaternion ↦
      (![p.1, p.2] : Fin 2 → AugmentedQuaternion)) := by
    rw [contDiff_pi]; intro r; fin_cases r
    · simpa using contDiff_fst (E := AugmentedQuaternion) (F := AugmentedQuaternion)
    · simpa using contDiff_snd (E := AugmentedQuaternion) (F := AugmentedQuaternion)
  exact (contDiff_const.mul (ContDiff.sum fun j _ ↦ (contDiff_weightedNormSq σ).comp
    ((contDiff_pi_apply j).comp (contDiff_omega_robotWorldAmbientRes a b)))).comp hpair
/-- Smoothness (`ContDiff ℝ ∞`) of the robot-world ambient objective on `𝔸 × 𝔸`. -/
theorem contDiff_infty_robotWorldPairAmbient (σ : ℝ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) : ContDiff ℝ ∞
      (fun p : AugmentedQuaternion × AugmentedQuaternion ↦
        robotWorldAmbientObjective σ a b ![p.1, p.2]) :=
  (contDiff_omega_robotWorldPairAmbient σ a b).of_le le_top

/-- Fourteen-variable two-sphere equivalence and `C^ω` / `C^∞` smoothness on `Fin 2 → Fin 7 → ℝ`
for `robotWorldObjective σ a b` (`0 ≤ σ`). -/
theorem robotWorld_fourteen_var_spherical_equiv {σ : ℝ} (hσ : 0 ≤ σ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) :
    let F := fun v : Fin 2 → Fin 7 → ℝ ↦ robotWorldAmbientObjective σ a b
      (fun i ↦ AugmentedQuaternion.linearEquivFinSeven.symm (v i))
    Module.finrank ℝ (Fin 2 → Fin 7 → ℝ) = 14 ∧ ContDiff ℝ ω F ∧ ContDiff ℝ ∞ F ∧
      sInf (F '' {v : Fin 2 → Fin 7 → ℝ | ∀ i : Fin 2, sphereConstraint i v = 0}) =
        sInf (Set.range (robotWorldObjective σ a b)) ∧
      ∀ vx : Fin 2 → AugmentedUnitQuaternion,
        IsMinOn F {v : Fin 2 → Fin 7 → ℝ | ∀ i : Fin 2, sphereConstraint i v = 0}
          (auqVecEquivSphericalFeasible 2 vx).1 ↔
            IsMinOn (robotWorldObjective σ a b) Set.univ vx := by
  rcases smooth_spherical_transfer_omega hσ (z := robotWorldResidual a b)
    (contDiff_omega_robotWorldAmbientRes a b)
    (fun vx ↦ funext fun i ↦ by rw [robotWorldResidual_apply]; rfl) with ⟨hω, hinf, hmin⟩
  exact ⟨by simpa using finrank_fin_seven_vec 2, hω, hω.of_le le_top, hinf, hmin⟩

/-- Diagonal specialization `vx = ![x, x]` of `robotWorldResidual` recovers `handEyeResidual`. -/
@[simp, grind =] theorem robotWorldResidual_diag {m : ℕ} (a b : Fin m → AugmentedUnitQuaternion)
    (x : AugmentedUnitQuaternion) : robotWorldResidual a b ![x, x] = handEyeResidual a b x := by
  ext1 i; rw [robotWorldResidual_def, handEyeResidual_def]; rfl
/-- Diagonal specialization `vx = ![x, x]` of `robotWorldObjective` recovers `handEyeObjective`. -/
@[simp, grind =] theorem robotWorldObjective_diag (σ : ℝ) {m : ℕ}
    (a b : Fin m → AugmentedUnitQuaternion) (x : AugmentedUnitQuaternion) :
    robotWorldObjective σ a b ![x, x] = handEyeObjective σ a b x := by
  rw [robotWorldObjective_def, handEyeObjective_def, auqObjective_def, auqObjective_def,
    robotWorldResidual_diag]

/-- Non-degenerate robot-world calibration witness (`m = 2`) with distinct transformations
`x_star ≠ y_star` achieving zero objective while `![1, 1]` has strictly positive objective. -/
theorem exists_nontrivial_robotWorld_calibration :
    ∃ (a b : Fin 2 → AugmentedUnitQuaternion) (x_star y_star : AugmentedUnitQuaternion),
      x_star ≠ y_star ∧ robotWorldObjective 1 a b ![x_star, y_star] = 0 ∧
      0 < robotWorldObjective 1 a b ![1, 1] := by
  let a : Fin 2 → AugmentedUnitQuaternion := ![auqSampleJ, auqSampleK]
  let x_star : AugmentedUnitQuaternion := auqSampleI
  let y_star : AugmentedUnitQuaternion := auqSampleJ
  let b : Fin 2 → AugmentedUnitQuaternion := fun r ↦ y_star⁻¹ * a r * x_star
  refine ⟨a, b, x_star, y_star, ?_, ?_, ?_⟩
  · intro hxy; have hI := congrArg (fun u : AugmentedUnitQuaternion ↦ u.quat.imI) hxy
    norm_num [x_star, y_star, auqSampleI, auqSampleJ] at hI
  · rw [robotWorldObjective_eq_zero_iff zero_lt_one]; intro r; simp [b, mul_assoc]
  · refine lt_of_le_of_ne (by rw [robotWorldObjective_def]; exact auqObjective_nonneg 1 _ _) ?_
    intro hz; have hcal := ((robotWorldObjective_eq_zero_iff zero_lt_one a b ![1, 1]).mp hz.symm) 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul] at hcal
    change a 0 = y_star⁻¹ * a 0 * x_star at hcal
    have heq : y_star * a 0 = a 0 * x_star := by nth_rw 1 [hcal]; simp [mul_assoc]
    have hre := congrArg (fun u : AugmentedUnitQuaternion ↦ u.quat.re) heq
    norm_num [a, x_star, y_star, auqSampleI, auqSampleJ, AugmentedUnitQuaternion.mul_quat] at hre

/-! ### Pose-graph simultaneous localization and mapping (SLAM) on a directed graph -/

/-- Edge residual `((vx i)⁻¹ * vx j) - y_ij` in `AugmentedQuaternion` for pose-graph SLAM on `G`. -/
noncomputable def slamResidual {V : Type*} (G : Digraph V)
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion) (vx : V → AugmentedUnitQuaternion)
    (e : {e : V × V // G.Adj e.1 e.2}) : AugmentedQuaternion :=
  (((vx e.1.1)⁻¹ * vx e.1.2 : AugmentedUnitQuaternion) : AugmentedQuaternion) - (y e : _)
/-- Explicit definition of `slamResidual`. -/
theorem slamResidual_def {V : Type*} (G : Digraph V)
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion) (vx : V → AugmentedUnitQuaternion)
    (e : {e : V × V // G.Adj e.1 e.2}) : slamResidual G y vx e =
      (((vx e.1.1)⁻¹ * vx e.1.2 : AugmentedUnitQuaternion) : AugmentedQuaternion) -
        (y e : AugmentedQuaternion) := by rfl
/-- Ambient conjugate-inverse polynomial residual `(vx i).conjInv * vx j - y_ij` on `V → 𝔸`. -/
noncomputable def slamAmbientResidual {V : Type*} (G : Digraph V)
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion) (vx : V → AugmentedQuaternion)
    (e : {e : V × V // G.Adj e.1 e.2}) : AugmentedQuaternion :=
  (vx e.1.1).conjInv * vx e.1.2 - (y e : AugmentedQuaternion)
/-- Explicit definition of `slamAmbientResidual`. -/
theorem slamAmbientResidual_def {V : Type*} (G : Digraph V)
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion) (vx : V → AugmentedQuaternion)
    (e : {e : V × V // G.Adj e.1 e.2}) : slamAmbientResidual G y vx e =
      (vx e.1.1).conjInv * vx e.1.2 - (y e : AugmentedQuaternion) := by rfl
/-- On `V → AugmentedUnitQuaternion`, `slamResidual` coincides with `slamAmbientResidual`. -/
theorem slamResidual_eq_ambient {V : Type*} (G : Digraph V)
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion) (vx : V → AugmentedUnitQuaternion)
    (e : {e : V × V // G.Adj e.1 e.2}) :
    slamResidual G y vx e = slamAmbientResidual G y (fun i ↦ (vx i : AugmentedQuaternion)) e := by
  rw [slamResidual_def, slamAmbientResidual_def, AugmentedUnitQuaternion.toAQ_mul,
    AugmentedUnitQuaternion.toAQ_inv]

/-- Pose-graph SLAM objective `(1 / 2) ∑ e, |z_e(vx)|_σ²` over the directed edges of `G`. -/
noncomputable def slamObjective (σ : ℝ) {V : Type*} (G : Digraph V)
    [Fintype {e : V × V // G.Adj e.1 e.2}]
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion)
    (vx : V → AugmentedUnitQuaternion) : ℝ :=
  (1 / 2 : ℝ) * ∑ e, AugmentedQuaternion.weightedNorm σ (slamResidual G y vx e) ^ 2
/-- Explicit definition of `slamObjective`. -/
theorem slamObjective_def (σ : ℝ) {V : Type*} (G : Digraph V) [Fintype {e : V × V // G.Adj e.1 e.2}]
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion)
    (vx : V → AugmentedUnitQuaternion) : slamObjective σ G y vx =
      (1 / 2 : ℝ) * ∑ e, AugmentedQuaternion.weightedNorm σ (slamResidual G y vx e) ^ 2 := by rfl
/-- Ambient polynomial SLAM objective on `V → AugmentedQuaternion`. -/
noncomputable def slamAmbientObjective (σ : ℝ) {V : Type*} (G : Digraph V)
    [Fintype {e : V × V // G.Adj e.1 e.2}]
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion) (vx : V → AugmentedQuaternion) :
    ℝ := (1 / 2 : ℝ) * ∑ e, (Quaternion.normSq (slamAmbientResidual G y vx e).quat +
      σ * ‖(slamAmbientResidual G y vx e).trans‖ ^ 2)
/-- Explicit definition of `slamAmbientObjective`. -/
theorem slamAmbientObjective_def (σ : ℝ) {V : Type*} (G : Digraph V)
    [Fintype {e : V × V // G.Adj e.1 e.2}]
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion) (vx : V → AugmentedQuaternion) :
    slamAmbientObjective σ G y vx = (1 / 2 : ℝ) * ∑ e,
      (Quaternion.normSq (slamAmbientResidual G y vx e).quat +
        σ * ‖(slamAmbientResidual G y vx e).trans‖ ^ 2) := by rfl

/-- Agreement between `slamObjective` and `auqObjective` under any edge enumeration of `G`. -/
theorem slamObjective_eq_auqObjective (σ : ℝ) {n m : ℕ} (G : Digraph (Fin n))
    [Fintype {e : Fin n × Fin n // G.Adj e.1 e.2}]
    (y : {e : Fin n × Fin n // G.Adj e.1 e.2} → AugmentedUnitQuaternion)
    (eEquiv : Fin m ≃ {e : Fin n × Fin n // G.Adj e.1 e.2}) (vx : Fin n → AugmentedUnitQuaternion) :
    slamObjective σ G y vx = auqObjective σ (fun vx k ↦ slamResidual G y vx (eEquiv k)) vx := by
  rw [slamObjective_def, auqObjective_def, AugmentedQuaternion.vecWeightedNorm_sq]
  exact congrArg ((1 / 2 : ℝ) * ·) (Equiv.sum_comp eEquiv
    (fun e ↦ AugmentedQuaternion.weightedNorm σ (slamResidual G y vx e) ^ 2)).symm
/-- Nonnegativity of `slamObjective σ G y vx`. -/
theorem slamObjective_nonneg (σ : ℝ) {V : Type*} (G : Digraph V)
    [Fintype {e : V × V // G.Adj e.1 e.2}]
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion)
    (vx : V → AugmentedUnitQuaternion) : 0 ≤ slamObjective σ G y vx := by
  rw [slamObjective_def]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Exact pose-graph consistency equivalence (`σ > 0`): `slamObjective σ G y vx = 0` iff
`∀ e, y e = (vx e.1.1)⁻¹ * vx e.1.2`. -/
theorem slamObjective_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {V : Type*} (G : Digraph V)
    [Fintype {e : V × V // G.Adj e.1 e.2}]
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion)
    (vx : V → AugmentedUnitQuaternion) : slamObjective σ G y vx = 0 ↔
      ∀ e : {e : V × V // G.Adj e.1 e.2}, y e = (vx e.1.1)⁻¹ * vx e.1.2 := by
  rw [slamObjective_def, mul_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff,
    AugmentedQuaternion.weightedNorm_eq_zero_iff hσ, slamResidual_def, sub_eq_zero,
    AugmentedUnitQuaternion.toAQ_inj]
  exact ⟨fun h e ↦ (h.resolve_left (by norm_num) e).symm, fun h ↦ Or.inr fun e ↦ (h e).symm⟩
/-- Global left-multiplication gauge invariance of `slamResidual`. -/
theorem slamResidual_mul_left {V : Type*} (G : Digraph V)
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion)
    (g : AugmentedUnitQuaternion) (vx : V → AugmentedUnitQuaternion) :
    slamResidual G y (fun i ↦ g * vx i) = slamResidual G y vx := by
  ext1 e; rw [slamResidual_def, slamResidual_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
/-- Global left-multiplication gauge invariance of `slamObjective`. -/
theorem slamObjective_mul_left (σ : ℝ) {V : Type*} (G : Digraph V)
    [Fintype {e : V × V // G.Adj e.1 e.2}]
    (y : {e : V × V // G.Adj e.1 e.2} → AugmentedUnitQuaternion)
    (g : AugmentedUnitQuaternion) (vx : V → AugmentedUnitQuaternion) :
    slamObjective σ G y (fun i ↦ g * vx i) = slamObjective σ G y vx := by
  rw [slamObjective_def, slamResidual_mul_left, ← slamObjective_def]

/-- Real-analyticity (`ContDiff ℝ ω`) of `slamAmbientObjective σ G y` on `Fin n → 𝔸`. -/
theorem contDiff_omega_slamAmbientObjective (σ : ℝ) {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] (y : {e : Fin n × Fin n // G.Adj e.1 e.2} → AugmentedUnitQuaternion) :
    ContDiff ℝ ω (slamAmbientObjective σ G y) :=
  contDiff_const.mul (ContDiff.sum fun e _ ↦ (contDiff_weightedNormSq σ).comp
    ((AugmentedQuaternion.contDiff_omega_mul.comp
      ((AugmentedQuaternion.contDiff_omega_conjInv.comp (contDiff_pi_apply e.1.1)).prodMk
        (contDiff_pi_apply e.1.2))).sub contDiff_const))
/-- Smoothness (`ContDiff ℝ ∞`) of `slamAmbientObjective σ G y` on `Fin n → 𝔸`. -/
theorem contDiff_infty_slamAmbientObjective (σ : ℝ) {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] (y : {e : Fin n × Fin n // G.Adj e.1 e.2} → AugmentedUnitQuaternion) :
    ContDiff ℝ ∞ (slamAmbientObjective σ G y) :=
  (contDiff_omega_slamAmbientObjective σ G y).of_le le_top

/-- Equivalence of pose-graph SLAM on `G : Digraph (Fin n)` (`0 ≤ σ`) to a `C^ω` / `C^∞`
`7n`-variable optimization problem on `Fin n → Fin 7 → ℝ` with `n` unit-sphere constraints. -/
theorem slam_spherical_constrained_equiv {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] (y : {e : Fin n × Fin n // G.Adj e.1 e.2} → AugmentedUnitQuaternion) :
    let F := fun v : Fin n → Fin 7 → ℝ ↦ slamAmbientObjective σ G y
      (fun i ↦ AugmentedQuaternion.linearEquivFinSeven.symm (v i))
    Module.finrank ℝ (Fin n → Fin 7 → ℝ) = 7 * n ∧ ContDiff ℝ ω F ∧ ContDiff ℝ ∞ F ∧
      sInf (F '' {v : Fin n → Fin 7 → ℝ | ∀ i : Fin n, sphereConstraint i v = 0}) =
        sInf (Set.range (slamObjective σ G y)) ∧
      ∀ vx : Fin n → AugmentedUnitQuaternion,
        IsMinOn F {v : Fin n → Fin 7 → ℝ | ∀ i : Fin n, sphereConstraint i v = 0}
          (auqVecEquivSphericalFeasible n vx).1 ↔ IsMinOn (slamObjective σ G y) Set.univ vx := by
  intro F
  have hω : ContDiff ℝ ω F :=
    (contDiff_omega_slamAmbientObjective σ G y).comp (contDiff_coordToAQVec n)
  let eEquiv := (Fintype.equivFin {e : Fin n × Fin n // G.Adj e.1 e.2}).symm
  have hslam : slamObjective σ G y =
      auqObjective σ (fun vx k ↦ slamResidual G y vx (eEquiv k)) :=
    funext (slamObjective_eq_auqObjective σ G y eEquiv)
  have hagree (vx : Fin n → AugmentedUnitQuaternion) :
      F (auqVecEquivSphericalFeasible n vx).1 =
        auqObjective σ (fun vx k ↦ slamResidual G y vx (eEquiv k)) vx := by
    have hfun : (fun i : Fin n ↦ AugmentedQuaternion.linearEquivFinSeven.symm
        ((auqVecEquivSphericalFeasible n vx).1 i)) = fun i ↦ (vx i : AugmentedQuaternion) :=
      funext fun i ↦ by rw [coe_auqVecEquivSphericalFeasible, LinearEquiv.symm_apply_apply]
    dsimp only [F]; rw [slamAmbientObjective_def, hfun, auqObjective_eq_half_sum hσ]
    exact congrArg ((1 / 2 : ℝ) * ·) ((Equiv.sum_comp eEquiv fun e ↦ Quaternion.normSq
      (slamAmbientResidual G y (fun i ↦ (vx i : AugmentedQuaternion)) e).quat + σ *
      ‖(slamAmbientResidual G y (fun i ↦ (vx i : AugmentedQuaternion)) e).trans‖ ^ 2).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [slamResidual_eq_ambient]))
  rcases auqObjective_spherical_constrained_equiv σ (fun vx k ↦ slamResidual G y vx (eEquiv k))
    hagree with ⟨hinf, hmin⟩
  rw [← hslam] at hinf hmin; exact ⟨finrank_fin_seven_vec n, hω, hω.of_le le_top, hinf, hmin⟩

/-- Directed 3-cycle pose graph `0 → 1 → 2 → 0` on `Fin 3`. -/
def slamCycleDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
/-- Explicit definition of `slamCycleDigraph`. -/
theorem slamCycleDigraph_def :
    slamCycleDigraph = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩ := by rfl
/-- Adjacency characterization of `slamCycleDigraph`. -/
@[simp, grind =] theorem slamCycleDigraph_adj (u v : Fin 3) :
    slamCycleDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by rfl
/-- Decidable adjacency relation on `slamCycleDigraph`. -/
instance instDecidableRelSlamCycleDigraph : DecidableRel slamCycleDigraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (slamCycleDigraph_adj u v)

/-- Non-degenerate three-vertex directed-cycle SLAM witness with non-commuting poses achieving
zero objective at the ground-truth trajectory (and all left-gauge translates) and strictly
positive objective at the constant identity trajectory. -/
theorem exists_nontrivial_slam_calibration :
    ∃ (y : {e : Fin 3 × Fin 3 // slamCycleDigraph.Adj e.1 e.2} → AugmentedUnitQuaternion)
      (vx_star : Fin 3 → AugmentedUnitQuaternion),
      (vx_star 1).quat * (vx_star 2).quat ≠ (vx_star 2).quat * (vx_star 1).quat ∧
      slamObjective 1 slamCycleDigraph y vx_star = 0 ∧
      (∀ g : AugmentedUnitQuaternion,
        slamObjective 1 slamCycleDigraph y (fun i ↦ g * vx_star i) = 0) ∧
      0 < slamObjective 1 slamCycleDigraph y 1 := by
  let vx_star : Fin 3 → AugmentedUnitQuaternion := ![1, auqSampleI, auqSampleJ]
  let y : {e : Fin 3 × Fin 3 // slamCycleDigraph.Adj e.1 e.2} → AugmentedUnitQuaternion :=
    fun e ↦ (vx_star e.1.1)⁻¹ * vx_star e.1.2
  have hzero : slamObjective 1 slamCycleDigraph y vx_star = 0 :=
    (slamObjective_eq_zero_iff zero_lt_one slamCycleDigraph y vx_star).mpr fun _ ↦ rfl
  refine ⟨y, vx_star, ?_, hzero, fun g ↦ by rw [slamObjective_mul_left, hzero], ?_⟩
  · intro hcomm; have hk := congrArg QuaternionAlgebra.imK hcomm
    norm_num [vx_star, auqSampleI, auqSampleJ] at hk
  · refine lt_of_le_of_ne (slamObjective_nonneg 1 slamCycleDigraph y 1) fun h1 ↦ ?_
    have he := ((slamObjective_eq_zero_iff zero_lt_one slamCycleDigraph y 1).mp h1.symm)
      ⟨(0, 1), by simp⟩
    simp only [y, vx_star, Pi.one_apply, inv_one, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at he
    have hI := congrArg (fun u : AugmentedUnitQuaternion ↦ u.quat.imI) he
    norm_num [auqSampleI, AugmentedUnitQuaternion.one_quat] at hI

end Papers.arxiv_2301_03174
