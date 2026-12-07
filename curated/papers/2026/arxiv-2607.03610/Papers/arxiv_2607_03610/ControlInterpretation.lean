module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Basic.Real.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Control-Theoretic Interpretation: Linear Observability and Stealthy Attacks

Formalization of Section 12 (`Linear observability as equality reflection` and `Stealthy attacks`)
of `main.tex` (`arXiv:2607.03610v1`).

## Main declarations (`Papers.arxiv_2607_03610.*`)

- `IsEqualityReflecting`: equality-reflecting observers (`f x = f x' → x = x'`).
- `observabilityTrajectoryMap`, `observabilityStackMatrix`: finite-horizon linear observation
  map `x ↦ (t ↦ C *ᵥ (A ^ (t : ℕ) *ᵥ x))` and stacked observability matrix.
- `ker_observabilityTrajectoryMap_eq_unobservableSubmoduleUpTo`,
  `ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap`: bridges to Kalman
  unobservable submodules from `PaperLib.LinearAlgebra.KalmanObservability.Decomposition`.
- `observability_eq_equality_reflection`, `isEqualityReflecting_iff_isObservable_of_card_le`:
  characterization of equality reflection by kernel triviality, full column rank, and Kalman
  observability, and identification of hidden continuation directions with `ker 𝒪_T`.
- `ltiStateTrajectory`, `ltiStateTrajectory_sub_nominal`, `finite_horizon_stealth_iff`:
  finite-horizon LTI trajectories under adversarial inputs and the output-stealth characterization.

## Source correspondence

In `main.tex` (`arXiv:2607.03610v1`, Section 12):
- Definition (Equality-reflecting observer): `IsEqualityReflecting`.
- Theorem (Observability equals equality reflection): `observability_eq_equality_reflection`.
- Proposition (Finite-horizon stealth condition): `finite_horizon_stealth_iff`.

## Formalization notes

None.
-/

public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_03610

/-! ### Section 12: Control-Theoretic Interpretation -/

section ControlInterpretation

/-- An observer map `f : X → Y` is equality-reflecting when `f x = f x'` implies `x = x'`. -/
def IsEqualityReflecting {X Y : Type*} (f : X → Y) : Prop :=
  Function.Injective f

/-- Definitional unfolding of `IsEqualityReflecting`. -/
theorem isEqualityReflecting_def {X Y : Type*} (f : X → Y) :
    IsEqualityReflecting f = Function.Injective f := by rfl

/-- Characterization of `IsEqualityReflecting` as injectivity. -/
@[simp, grind =]
theorem isEqualityReflecting_iff {X Y : Type*} (f : X → Y) :
    IsEqualityReflecting f ↔ Function.Injective f := by rfl

/-- Finite-horizon linear observation map `x ↦ (t ↦ C *ᵥ (A ^ (t : ℕ) *ᵥ x))` over horizon
`T` (`t = 0, ..., T`). -/
def observabilityTrajectoryMap {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (T + 1) → Fin p → ℝ) where
  toFun x t := C *ᵥ (A ^ (t : ℕ) *ᵥ x)
  map_add' x y := by
    ext t i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext t i
    simp [Matrix.mulVec_smul]

/-- Definitional unfolding of `observabilityTrajectoryMap`. -/
theorem observabilityTrajectoryMap_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    (observabilityTrajectoryMap A C T : (Fin n → ℝ) → Fin (T + 1) → Fin p → ℝ) =
      fun x (t : Fin (T + 1)) ↦ C *ᵥ (A ^ (t.1 : ℕ) *ᵥ x) := by rfl

/-- Pointwise evaluation of `observabilityTrajectoryMap`. -/
@[simp, grind =]
theorem observabilityTrajectoryMap_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) (x : Fin n → ℝ) (t : Fin (T + 1)) :
    observabilityTrajectoryMap A C T x t = C *ᵥ (A ^ (t : ℕ) *ᵥ x) := by rfl

/-- Stacked horizon-`T` observability matrix with block rows `C * A ^ t` for `0 ≤ t ≤ T`. -/
def observabilityStackMatrix {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    Matrix (Fin (T + 1) × Fin p) (Fin n) ℝ :=
  Matrix.of fun idx j ↦ (C * A ^ (idx.1 : ℕ)) idx.2 j

/-- Definitional unfolding of `observabilityStackMatrix`. -/
theorem observabilityStackMatrix_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    observabilityStackMatrix A C T =
      Matrix.of fun idx j ↦ (C * A ^ (idx.1 : ℕ)) idx.2 j := by rfl

/-- Entrywise evaluation of `observabilityStackMatrix`. -/
@[simp, grind =]
theorem observabilityStackMatrix_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) (idx : Fin (T + 1) × Fin p) (j : Fin n) :
    observabilityStackMatrix A C T idx j = (C * A ^ (idx.1 : ℕ)) idx.2 j := by rfl

/-- Matrix-vector action of `observabilityStackMatrix` matches `observabilityTrajectoryMap`. -/
theorem observabilityStackMatrix_mulVec_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) (x : Fin n → ℝ) (t : Fin (T + 1)) (i : Fin p) :
    (observabilityStackMatrix A C T *ᵥ x) (t, i) = observabilityTrajectoryMap A C T x t i := by
  change ((C * A ^ (t : ℕ)) *ᵥ x) i = (C *ᵥ (A ^ (t : ℕ) *ᵥ x)) i
  rw [← Matrix.mulVec_mulVec]

/-- The kernel of `observabilityTrajectoryMap A C T` coincides with
`Matrix.unobservableSubmoduleUpTo A C (T + 1)`. -/
theorem ker_observabilityTrajectoryMap_eq_unobservableSubmoduleUpTo {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    LinearMap.ker (observabilityTrajectoryMap A C T) =
      Matrix.unobservableSubmoduleUpTo A C (T + 1) := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mem_unobservableSubmoduleUpTo_iff]
  constructor
  · intro hx k hk
    rw [← Matrix.mulVec_mulVec]
    exact congrFun hx ⟨k, hk⟩
  · intro hx
    ext t i
    have ht := congrFun (hx t.1 t.2) i
    rw [← Matrix.mulVec_mulVec] at ht
    exact ht

/-- The kernel of `observabilityStackMatrix A C T` coincides with the kernel of
`observabilityTrajectoryMap A C T`. -/
theorem ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    LinearMap.ker (observabilityStackMatrix A C T).mulVecLin =
      LinearMap.ker (observabilityTrajectoryMap A C T) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    ext t i
    have hti := congrFun hx (t, i)
    rwa [observabilityStackMatrix_mulVec_apply] at hti
  · intro hx
    ext ⟨t, i⟩
    rw [observabilityStackMatrix_mulVec_apply]
    exact congrFun (congrFun hx t) i

/-- **Observability equals equality reflection**: the horizon-`T` observer
`observabilityTrajectoryMap A C T` is equality-reflecting if and only if its kernel is `⊥`,
which holds if and only if `Matrix.rank (observabilityStackMatrix A C T) = n`; moreover, the set
of hidden continuation directions coincides with
`LinearMap.ker (observabilityTrajectoryMap A C T)`. -/
theorem observability_eq_equality_reflection {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    (IsEqualityReflecting (observabilityTrajectoryMap A C T) ↔
      LinearMap.ker (observabilityTrajectoryMap A C T) = ⊥) ∧
    (LinearMap.ker (observabilityTrajectoryMap A C T) = ⊥ ↔
      (observabilityStackMatrix A C T).rank = n) ∧
    {v : Fin n → ℝ | ∀ x, observabilityTrajectoryMap A C T (x + v) =
      observabilityTrajectoryMap A C T x} =
      (LinearMap.ker (observabilityTrajectoryMap A C T) : Set (Fin n → ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isEqualityReflecting_iff, LinearMap.ker_eq_bot]
  · rw [← ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap, LinearMap.ker_eq_bot]
    change Function.Injective (observabilityStackMatrix A C T).mulVec ↔ _
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
  · ext v
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, map_add, add_eq_left]
    exact ⟨fun h ↦ h 0, fun hv _ ↦ hv⟩

/-- For horizon `T + 1 ≥ n`, equality reflection of `observabilityTrajectoryMap A C T` is
equivalent to Kalman observability `Matrix.IsObservable A C`. -/
theorem isEqualityReflecting_iff_isObservable_of_card_le {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℕ}
    (hT : n ≤ T + 1) :
    IsEqualityReflecting (observabilityTrajectoryMap A C T) ↔ Matrix.IsObservable A C := by
  rw [(observability_eq_equality_reflection A C T).1,
    ker_observabilityTrajectoryMap_eq_unobservableSubmoduleUpTo,
    Matrix.unobservableSubmoduleUpTo_eq_of_card_le (by simpa using hT),
    Matrix.isObservable_iff]

/-- Discrete-time LTI state trajectory under control `u` and adversarial input `a`:
`x_{t+1} = A x_t + B u_t + E a_t`. -/
def ltiStateTrajectory {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (a : ℕ → Fin q → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ ltiStateTrajectory A B E x₀ u a t + B *ᵥ u t + E *ᵥ a t

/-- Definitional recursion characterization of `ltiStateTrajectory`. -/
theorem ltiStateTrajectory_def {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (a : ℕ → Fin q → ℝ) :
    ltiStateTrajectory A B E x₀ u a =
      Nat.rec x₀ (fun t xt ↦ A *ᵥ xt + B *ᵥ u t + E *ᵥ a t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [ltiStateTrajectory, ih]

/-- At time `0`, `ltiStateTrajectory` equals `x₀`. -/
@[simp, grind =]
theorem ltiStateTrajectory_zero {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (a : ℕ → Fin q → ℝ) :
    ltiStateTrajectory A B E x₀ u a 0 = x₀ := by rfl

/-- One-step recursion for `ltiStateTrajectory`. -/
@[simp, grind =]
theorem ltiStateTrajectory_succ {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (a : ℕ → Fin q → ℝ) (t : ℕ) :
    ltiStateTrajectory A B E x₀ u a (t + 1) =
      A *ᵥ ltiStateTrajectory A B E x₀ u a t + B *ᵥ u t + E *ᵥ a t := by rfl

/-- State deviation between attacked and nominal LTI trajectories starting from the same `x₀`. -/
theorem ltiStateTrajectory_sub_nominal {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (a : ℕ → Fin q → ℝ) (t : ℕ) :
    ltiStateTrajectory A B E x₀ u a t - ltiStateTrajectory A B E x₀ u 0 t =
      ∑ k ∈ Finset.range t, A ^ (t - 1 - k) *ᵥ (E *ᵥ a k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ltiStateTrajectory_succ, ltiStateTrajectory_succ, Pi.zero_apply, Matrix.mulVec_zero,
      add_zero, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mulVec]
    have hdiff :
        (A *ᵥ ltiStateTrajectory A B E x₀ u a t + B *ᵥ u t + E *ᵥ a t) -
          (A *ᵥ ltiStateTrajectory A B E x₀ u 0 t + B *ᵥ u t) =
          A *ᵥ (ltiStateTrajectory A B E x₀ u a t - ltiStateTrajectory A B E x₀ u 0 t) +
            E *ᵥ a t := by
      rw [Matrix.mulVec_sub]
      abel
    rw [hdiff, ih, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    rw [Matrix.mulVec_mulVec, ← pow_succ', show t - k = t - 1 - k + 1 by omega]

/-- **Finite-horizon stealth condition**: starting from the same initial state `x₀`, the
attacked and nominal output trajectories agree for all `t ≤ T` if and only if
`C *ᵥ (∑ k ∈ Finset.range t, A ^ ((t : ℕ) - 1 - k) *ᵥ (E *ᵥ a k)) = 0` for all
`t : Fin (T + 1)`. -/
theorem finite_horizon_stealth_iff {n m q p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (a : ℕ → Fin q → ℝ) (T : ℕ) :
    (∀ t : Fin (T + 1),
      C *ᵥ ltiStateTrajectory A B E x₀ u a t = C *ᵥ ltiStateTrajectory A B E x₀ u 0 t) ↔
    (∀ t : Fin (T + 1),
      C *ᵥ (∑ k ∈ Finset.range t, A ^ ((t : ℕ) - 1 - k) *ᵥ (E *ᵥ a k)) = 0) := by
  refine forall_congr' fun t ↦ ?_
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, ltiStateTrajectory_sub_nominal]

end ControlInterpretation

end Papers.arxiv_2607_03610
