module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byoung-Ju Jeon, Shaoming He,
   "Information-Weighted Consensus Filter with Partial Information Exchange", arXiv:2112.08121
   (v1), https://arxiv.org/abs/2112.08121. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2112_08121.Algorithm

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# ICF with Partial Information Exchange: LTI Model and Information Matrix Boundedness

This module formalizes the discrete-time linear time-invariant (LTI) multi-sensor setup and the
uniform positive-definite Loewner bounds on the prior and posterior information matrices for the
Information-Weighted Consensus Filter (ICF) with partial information exchange:

1. **LTI State-Space Model, Collective Observability, and Stability Assumptions**:
   discrete-time LTI state transition `ltiStateStep` and trajectory `ltiStateTrajectory`, linear
   multi-sensor measurement equation `ltiMeasurement`, weighted and unweighted collective
   observability Gramians `collectiveObsGramian` and `unweightedCollectiveObsGramian`, collective
   observability predicate `IsCollectivelyObservable` with Gramian positive-definiteness and
   inverse-system equivalences, and the stability hypothesis bundle `StabilityAssumptions` with
   multi-cycle primitivity and Perron–Frobenius left stationary vector properties.
2. **Recursive LTI ICF Information Matrix Trajectories and Boundedness**:
   scaled and standard recursive prior/posterior information matrix trajectories
   `icfScaledPriorInfo`, `icfScaledPostInfo`, `icfPriorInfo`, and `icfPostInfo`, exact multi-cycle
   telescoping expansions, single-step and recursive Loewner sandwich comparisons, Loewner
   monotonicity of the C(E)KF information prediction operator, and uniform positive-definite lower
   and upper bounds for all sensor nodes and time steps.

## Main declarations

* `Papers.arxiv_2112_08121.ltiStateStep`, `Papers.arxiv_2112_08121.ltiStateTrajectory`,
  `Papers.arxiv_2112_08121.ltiMeasurement`: LTI state and multi-sensor measurement model.
* `Papers.arxiv_2112_08121.collectiveObsGramian`,
  `Papers.arxiv_2112_08121.unweightedCollectiveObsGramian`,
  `Papers.arxiv_2112_08121.IsCollectivelyObservable`,
  `Papers.arxiv_2112_08121.StabilityAssumptions`,
  `Papers.arxiv_2112_08121.pow_mem_rowStochastic`: collective observability Gramians and
  stability assumptions.
* `Papers.arxiv_2112_08121.icfScaledPriorInfo`, `Papers.arxiv_2112_08121.icfScaledPostInfo`,
  `Papers.arxiv_2112_08121.icfPriorInfo`, `Papers.arxiv_2112_08121.icfPostInfo`,
  `Papers.arxiv_2112_08121.exists_posDef_bounds_icfInfo`: LTI ICF information matrix recursions
  and uniform positive-definite Loewner bounds.
-/

@[expose] public section

namespace Papers.arxiv_2112_08121

open Finset Matrix
open scoped Matrix

/-! ### Section IV Setup: LTI State-Space Model, Collective Observability, and Assumption 1 -/

section LTISetup

variable {ι n : Type*} {m : ι → Type*}

/-- Single-step discrete-time LTI state transition $\bm{x}_{t+1} = A \bm{x}_t + \bm{w}_t$. -/
def ltiStateStep [Fintype n] (A : Matrix n n ℝ) (x w : n → ℝ) : n → ℝ := A *ᵥ x + w

theorem ltiStateStep_def [Fintype n] (A : Matrix n n ℝ) (x w : n → ℝ) :
    ltiStateStep A x w = A *ᵥ x + w := rfl

@[simp, grind =]
theorem ltiStateStep_apply [Fintype n] (A : Matrix n n ℝ) (x w : n → ℝ) (r : n) :
    ltiStateStep A x w r = (A *ᵥ x) r + w r := rfl

theorem ltiStateStep_eq_nonlinearStateStep [Fintype n] (A : Matrix n n ℝ) (t : ℕ) (x w : n → ℝ) :
    ltiStateStep A x w = nonlinearStateStep (fun _ v ↦ A *ᵥ v) t x w := rfl

/-- Discrete-time LTI state trajectory $\bm{x}_t$ with initial state $\bm{x}_0$ and process noise
sequence $\bm{w}_t$. -/
def ltiStateTrajectory [Fintype n] (A : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ ltiStateTrajectory A x₀ w t + w t

@[simp, grind =]
theorem ltiStateTrajectory_zero [Fintype n] (A : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    ltiStateTrajectory A x₀ w 0 = x₀ := rfl

@[simp, grind =]
theorem ltiStateTrajectory_succ [Fintype n] (A : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ)
    (t : ℕ) :
    ltiStateTrajectory A x₀ w (t + 1) = A *ᵥ ltiStateTrajectory A x₀ w t + w t := rfl

theorem ltiStateTrajectory_succ_eq_step [Fintype n] (A : Matrix n n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (t : ℕ) :
    ltiStateTrajectory A x₀ w (t + 1) = ltiStateStep A (ltiStateTrajectory A x₀ w t) (w t) := rfl

/-- Bridge from `ltiStateTrajectory` to `nonlinearStateTrajectory` with linear drift
$v \mapsto A v$. -/
theorem ltiStateTrajectory_eq_nonlinearStateTrajectory [Fintype n] (A : Matrix n n ℝ)
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    ltiStateTrajectory A x₀ w t = nonlinearStateTrajectory (fun _ v ↦ A *ᵥ v) x₀ w t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Linear multi-sensor measurement equation $\bm{y}_t^i = C^i \bm{x}_t + \bm{v}_t^i$. -/
def ltiMeasurement [Fintype n] (C : ∀ i : ι, Matrix (m i) n ℝ) (i : ι) (x : n → ℝ)
    (v_i : m i → ℝ) : m i → ℝ := (C i) *ᵥ x + v_i

theorem ltiMeasurement_def [Fintype n] (C : ∀ i : ι, Matrix (m i) n ℝ) (i : ι) (x : n → ℝ)
    (v_i : m i → ℝ) : ltiMeasurement C i x v_i = (C i) *ᵥ x + v_i := rfl

@[simp, grind =]
theorem ltiMeasurement_apply [Fintype n] (C : ∀ i : ι, Matrix (m i) n ℝ) (i : ι) (x : n → ℝ)
    (v_i : m i → ℝ) (r : m i) : ltiMeasurement C i x v_i r = ((C i) *ᵥ x) r + v_i r := rfl

theorem ltiMeasurement_eq_nonlinearMeasurement [Fintype n] (C : ∀ i : ι, Matrix (m i) n ℝ)
    (t : ℕ) (i : ι) (x : n → ℝ) (v_i : m i → ℝ) :
    ltiMeasurement C i x v_i = nonlinearMeasurement (fun _ j v ↦ (C j) *ᵥ v) t i x v_i := rfl

/-- Collective information observability Gramian over horizon $K$:
$\sum_{s=0}^{K-1} (A^s)^T (\sum_{i \in \mathcal{N}} (C^i)^T V^i C^i) A^s$. -/
def collectiveObsGramian [Fintype ι] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (K : ℕ) : Matrix n n ℝ :=
  ∑ s ∈ Finset.range K, (A ^ s)ᵀ * (∑ i : ι, (C i)ᵀ * V i * C i) * (A ^ s)

theorem collectiveObsGramian_def [Fintype ι] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (K : ℕ) :
    collectiveObsGramian A C V K =
      ∑ s ∈ Finset.range K, (A ^ s)ᵀ * (∑ i : ι, (C i)ᵀ * V i * C i) * (A ^ s) := rfl

@[simp, grind =]
theorem collectiveObsGramian_zero [Fintype ι] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ) :
    collectiveObsGramian A C V 0 = 0 := by simp [collectiveObsGramian]

theorem collectiveObsGramian_succ [Fintype ι] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (K : ℕ) :
    collectiveObsGramian A C V (K + 1) =
      collectiveObsGramian A C V K + (A ^ K)ᵀ * (∑ i : ι, (C i)ᵀ * V i * C i) * (A ^ K) :=
  Finset.sum_range_succ _ K

/-- Unweighted collective observability Gramian over horizon $K$:
$\sum_{s=0}^{K-1} (A^s)^T (\sum_{i \in \mathcal{N}} (C^i)^T C^i) A^s$. -/
def unweightedCollectiveObsGramian [Fintype ι] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) (K : ℕ) : Matrix n n ℝ :=
  ∑ s ∈ Finset.range K, (A ^ s)ᵀ * (∑ i : ι, (C i)ᵀ * C i) * (A ^ s)

theorem unweightedCollectiveObsGramian_def [Fintype ι] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) (K : ℕ) :
    unweightedCollectiveObsGramian A C K =
      ∑ s ∈ Finset.range K, (A ^ s)ᵀ * (∑ i : ι, (C i)ᵀ * C i) * (A ^ s) := rfl

theorem unweightedCollectiveObsGramian_eq_collectiveObsGramian_one [Fintype ι] [Fintype n]
    [DecidableEq n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) (K : ℕ) :
    unweightedCollectiveObsGramian A C K =
      collectiveObsGramian A C (fun i ↦ (1 : Matrix (m i) (m i) ℝ)) K := by
  simp [unweightedCollectiveObsGramian, collectiveObsGramian]

/-- Quadratic form identity for `collectiveObsGramian`. -/
theorem dotProduct_collectiveObsGramian_mulVec [Fintype ι] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (K : ℕ) (x : n → ℝ) :
    x ⬝ᵥ (collectiveObsGramian A C V K *ᵥ x) =
      ∑ s ∈ Finset.range K, ∑ i : ι,
        ((C i) *ᵥ ((A ^ s) *ᵥ x)) ⬝ᵥ (V i *ᵥ ((C i) *ᵥ ((A ^ s) *ᵥ x))) := by
  rw [collectiveObsGramian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    Matrix.sum_mulVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_comm, dotProduct_transpose_mulVec,
    ← mulVec_mulVec, dotProduct_comm]

/-- Quadratic form identity for `unweightedCollectiveObsGramian`. -/
theorem dotProduct_unweightedCollectiveObsGramian_mulVec [Fintype ι] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) (K : ℕ) (x : n → ℝ) :
    x ⬝ᵥ (unweightedCollectiveObsGramian A C K *ᵥ x) =
      ∑ s ∈ Finset.range K, ∑ i : ι,
        ((C i) *ᵥ ((A ^ s) *ᵥ x)) ⬝ᵥ ((C i) *ᵥ ((A ^ s) *ᵥ x)) := by
  rw [unweightedCollectiveObsGramian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    Matrix.sum_mulVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mulVec_mulVec, dotProduct_comm, dotProduct_transpose_mulVec]

/-- When each $V^i$ is positive semidefinite, `collectiveObsGramian A C V K` is positive
semidefinite. -/
theorem posSemidef_collectiveObsGramian [Fintype ι] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ i, (V i).PosSemidef) (K : ℕ) :
    (collectiveObsGramian A C V K).PosSemidef := by
  refine Matrix.posSemidef_sum (Finset.range K) fun s _ ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A ^ s)]
  refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).conjTranspose_mul_mul_same (A ^ s)
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (C i)]
  exact (hV i).conjTranspose_mul_mul_same (C i)

/-- `unweightedCollectiveObsGramian A C K` is always positive semidefinite. -/
theorem posSemidef_unweightedCollectiveObsGramian [Fintype ι] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) (K : ℕ) :
    (unweightedCollectiveObsGramian A C K).PosSemidef := by
  refine Matrix.posSemidef_sum (Finset.range K) fun s _ ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A ^ s)]
  refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).conjTranspose_mul_mul_same (A ^ s)
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (C i)]
  exact Matrix.posSemidef_conjTranspose_mul_self (C i)

/-- Collective observability of the multi-sensor LTI system $(A, \{C^i\}_{i \in \mathcal{N}})$:
no nonzero state $x \in \mathbb{R}^n$ is simultaneously unobservable by all sensors over
$0 \le s < |n|$. -/
def IsCollectivelyObservable [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) : Prop :=
  ∀ x : n → ℝ, (∀ s < Fintype.card n, ∀ i : ι, (C i) *ᵥ ((A ^ s) *ᵥ x) = 0) → x = 0

theorem IsCollectivelyObservable_def [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) :
    IsCollectivelyObservable A C =
      (∀ x : n → ℝ, (∀ s < Fintype.card n, ∀ i : ι, (C i) *ᵥ ((A ^ s) *ᵥ x) = 0) → x = 0) := rfl

@[simp, grind =]
theorem isCollectivelyObservable_iff [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) :
    IsCollectivelyObservable A C ↔
      ∀ x : n → ℝ, (∀ s < Fintype.card n, ∀ i : ι, (C i) *ᵥ ((A ^ s) *ᵥ x) = 0) → x = 0 :=
  Iff.rfl

/-- By the Cayley–Hamilton theorem, collective observability over horizon $|n|$ is equivalent to
collective observability over all steps $s \in \mathbb{N}$. -/
theorem isCollectivelyObservable_iff_forall_nat [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) :
    IsCollectivelyObservable A C ↔
      ∀ x : n → ℝ, (∀ s : ℕ, ∀ i : ι, (C i) *ᵥ ((A ^ s) *ᵥ x) = 0) → x = 0 := by
  refine ⟨fun h x hx ↦ h x fun s _ i ↦ hx s i, fun h x hx ↦ h x fun s i ↦ ?_⟩
  refine Submodule.span_induction (p := fun M _ ↦ (C i) *ᵥ (M *ᵥ x) = 0)
    (fun _ hM ↦ by rcases hM with ⟨j, hj, rfl⟩; exact hx j (Finset.mem_range.mp hj) i)
    (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mulVec, Matrix.mulVec_add, h₁, h₂, add_zero])
    (fun _ _ _ hM ↦ by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, hM, smul_zero])
    (Matrix.pow_mem_span_range_card A s)

/-- Collective observability is equivalent to positive definiteness of the $|n|$-step unweighted
collective observability Gramian. -/
theorem isCollectivelyObservable_iff_posDef_unweightedCollectiveObsGramian
    [Fintype ι] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) :
    IsCollectivelyObservable A C ↔
      (unweightedCollectiveObsGramian A C (Fintype.card n)).PosDef := by
  have hpsd := posSemidef_unweightedCollectiveObsGramian A C (Fintype.card n)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun hobs ↦ ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩, fun ⟨_, hpos⟩ x hx ↦ ?_⟩
  · refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun hzero ↦ hx (hobs x ?_)
    have hsum : ∑ s ∈ Finset.range (Fintype.card n), ∑ i : ι,
        ((C i) *ᵥ ((A ^ s) *ᵥ x)) ⬝ᵥ ((C i) *ᵥ ((A ^ s) *ᵥ x)) = 0 := by
      simpa [star_trivial, dotProduct_unweightedCollectiveObsGramian_mulVec] using hzero.symm
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ Finset.sum_nonneg fun i _ ↦
      dotProduct_self_nonneg _)] at hsum
    intro s hs i
    have hsi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      dotProduct_self_nonneg _).mp (hsum s (Finset.mem_range.mpr hs)) i (Finset.mem_univ i)
    exact dotProduct_self_eq_zero.mp hsi
  · by_contra hne
    have hlt := hpos hne
    rw [star_trivial, dotProduct_unweightedCollectiveObsGramian_mulVec] at hlt
    have hzero : ∑ s ∈ Finset.range (Fintype.card n), ∑ i : ι,
        ((C i) *ᵥ ((A ^ s) *ᵥ x)) ⬝ᵥ ((C i) *ᵥ ((A ^ s) *ᵥ x)) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [hx s (Finset.mem_range.mp hs) i, dotProduct_zero]
    exact hlt.ne hzero.symm

/-- When all measurement noise information matrices $V^i$ are positive definite, collective
observability is equivalent to positive definiteness of `collectiveObsGramian A C V |n|`. -/
theorem isCollectivelyObservable_iff_posDef_collectiveObsGramian
    [Fintype ι] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ i, (V i).PosDef) :
    IsCollectivelyObservable A C ↔
      (collectiveObsGramian A C V (Fintype.card n)).PosDef := by
  have hpsd := posSemidef_collectiveObsGramian A C (fun i ↦ (hV i).posSemidef) (Fintype.card n)
  have hV_nonneg : ∀ (i : ι) (v : m i → ℝ), 0 ≤ v ⬝ᵥ (V i *ᵥ v) := fun i v ↦ by
    simpa [star_trivial] using (hV i).posSemidef.dotProduct_mulVec_nonneg v
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun hobs ↦ ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩, fun ⟨_, hpos⟩ x hx ↦ ?_⟩
  · refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun hzero ↦ hx (hobs x ?_)
    have hsum : ∑ s ∈ Finset.range (Fintype.card n), ∑ i : ι,
        ((C i) *ᵥ ((A ^ s) *ᵥ x)) ⬝ᵥ (V i *ᵥ ((C i) *ᵥ ((A ^ s) *ᵥ x))) = 0 := by
      simpa [star_trivial, dotProduct_collectiveObsGramian_mulVec] using hzero.symm
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ Finset.sum_nonneg fun i _ ↦
      hV_nonneg i _)] at hsum
    intro s hs i
    have hsi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      hV_nonneg j _).mp (hsum s (Finset.mem_range.mpr hs)) i (Finset.mem_univ i)
    by_contra hne
    have hpos_i : 0 < ((C i) *ᵥ ((A ^ s) *ᵥ x)) ⬝ᵥ (V i *ᵥ ((C i) *ᵥ ((A ^ s) *ᵥ x))) := by
      simpa [star_trivial] using (hV i).dotProduct_mulVec_pos hne
    exact hpos_i.ne' hsi
  · by_contra hne
    have hlt := hpos hne
    rw [star_trivial, dotProduct_collectiveObsGramian_mulVec] at hlt
    have hzero : ∑ s ∈ Finset.range (Fintype.card n), ∑ i : ι,
        ((C i) *ᵥ ((A ^ s) *ᵥ x)) ⬝ᵥ (V i *ᵥ ((C i) *ᵥ ((A ^ s) *ᵥ x))) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [hx s (Finset.mem_range.mp hs) i, mulVec_zero, dotProduct_zero]
    exact hlt.ne hzero.symm

/-- If $A$ is invertible and $(A, C)$ is collectively observable, then $(A^{-1}, C)$ is also
collectively observable. -/
theorem IsCollectivelyObservable.inv [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : ∀ i : ι, Matrix (m i) n ℝ}
    (hobs : IsCollectivelyObservable A C) (hA : IsUnit A) :
    IsCollectivelyObservable A⁻¹ C := by
  intro x hx
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hcard | hcard
  · have _ : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard
    exact Subsingleton.elim x 0
  · have hdet : ∀ k : ℕ, IsUnit (A ^ k).det := fun k ↦
      (Matrix.isUnit_iff_isUnit_det (A ^ k)).mp (hA.pow k)
    let K := Fintype.card n
    let y : n → ℝ := (A⁻¹ ^ (K - 1)) *ᵥ x
    have hy : y = 0 := by
      refine hobs y fun s hs i ↦ ?_
      have hpow : A ^ s * A⁻¹ ^ (K - 1) = A⁻¹ ^ (K - 1 - s) := by
        conv_lhs => rw [show K - 1 = s + (K - 1 - s) by omega]
        rw [pow_add, ← Matrix.mul_assoc, Matrix.inv_pow',
          Matrix.mul_nonsing_inv (A ^ s) (hdet s), Matrix.one_mul]
      dsimp only [y]
      rw [Matrix.mulVec_mulVec x (A ^ s) (A⁻¹ ^ (K - 1)), hpow]
      exact hx (K - 1 - s) (by omega) i
    calc
      x = ((A ^ (K - 1)) * (A⁻¹ ^ (K - 1))) *ᵥ x := by
        rw [Matrix.inv_pow', Matrix.mul_nonsing_inv (A ^ (K - 1)) (hdet (K - 1)),
          Matrix.one_mulVec]
      _ = (A ^ (K - 1)) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy, mulVec_zero]

/-- Standing assumptions for the LTI stability analysis of the ICF with partial information
exchange:
* `isUnit_sys` (A1): the system matrix $A$ is invertible;
* `collectivelyObservable` (A2): the multi-sensor system $(A, \{C^i\})$ is collectively observable;
* `mem_rowStochastic` (A3a): the consensus matrix $\Pi$ is row-stochastic;
* `isPrimitive` (A3b): the consensus matrix $\Pi$ is primitive. -/
structure StabilityAssumptions [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) (P_c : Matrix ι ι ℝ) : Prop where
  isUnit_sys : IsUnit A
  collectivelyObservable : IsCollectivelyObservable A C
  mem_rowStochastic : P_c ∈ Matrix.rowStochastic ℝ ι
  isPrimitive : P_c.IsPrimitive

@[simp, grind =]
theorem stabilityAssumptions_iff [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ) (P_c : Matrix ι ι ℝ) :
    StabilityAssumptions A C P_c ↔
      IsUnit A ∧ IsCollectivelyObservable A C ∧
        P_c ∈ Matrix.rowStochastic ℝ ι ∧ P_c.IsPrimitive :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- For any row-stochastic matrix $P_c$, every natural power $P_c^c$ is row-stochastic. -/
theorem pow_mem_rowStochastic [Fintype ι] [DecidableEq ι] {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) (c : ℕ) :
    P_c ^ c ∈ Matrix.rowStochastic ℝ ι :=
  Submonoid.pow_mem (Matrix.rowStochastic ℝ ι) hP c

/-- For any primitive row-stochastic matrix $P_c$, there exists $k_0 \ge 1$ such that all entries of
$P_c^m$ are strictly positive for every $m \ge k_0$. -/
theorem exists_pow_pos_of_ge_of_isPrimitive_rowStochastic [Fintype ι] [DecidableEq ι]
    {P_c : Matrix ι ι ℝ} (hsto : P_c ∈ Matrix.rowStochastic ℝ ι) (hprim : P_c.IsPrimitive) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ m ≥ k₀, ∀ i j : ι, 0 < (P_c ^ m) i j := by
  obtain ⟨_, k₀, hk₀_pos, hk₀⟩ := hprim
  refine ⟨k₀, hk₀_pos, fun m hm i j ↦ ?_⟩
  have hsto_sub : P_c ^ (m - k₀) ∈ Matrix.rowStochastic ℝ ι :=
    pow_mem_rowStochastic hsto (m - k₀)
  have hrow_pos : 0 < ∑ l : ι, (P_c ^ (m - k₀)) i l := by
    rw [Matrix.sum_row_of_mem_rowStochastic hsto_sub i]; exact one_pos
  obtain ⟨l, _, hl_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦
    Matrix.nonneg_of_mem_rowStochastic hsto_sub).mp hrow_pos
  rw [show m = (m - k₀) + k₀ by omega, pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun r _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hsto_sub) (le_of_lt (hk₀ r j)))
    ⟨l, Finset.mem_univ l, mul_pos hl_pos (hk₀ l j)⟩

/-- Any positive power $P_c^c$ ($c \ge 1$) of a primitive row-stochastic matrix $P_c$ is again
primitive. -/
theorem isPrimitive_pow_of_rowStochastic [Fintype ι] [DecidableEq ι]
    {P_c : Matrix ι ι ℝ} (hsto : P_c ∈ Matrix.rowStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    {c : ℕ} (hc : 1 ≤ c) :
    (P_c ^ c).IsPrimitive := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := exists_pow_pos_of_ge_of_isPrimitive_rowStochastic hsto hprim
  refine ⟨fun i j ↦ Matrix.nonneg_of_mem_rowStochastic (pow_mem_rowStochastic hsto c),
    k₀, hk₀_pos, fun i j ↦ ?_⟩
  rw [← pow_mul]
  exact hk₀ (c * k₀) (by nlinarith) i j

/-- Left invariance of a stationary vector $p$ (`p ᵥ* P_c = p`) under arbitrary powers $P_c^c$. -/
theorem vecMul_pow_eq_self [Fintype ι] [DecidableEq ι] {P_c : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : p ᵥ* P_c = p) (c : ℕ) :
    p ᵥ* (P_c ^ c) = p := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hp]

/-- Under `StabilityAssumptions A C P_c` on a nonempty sensor network, there exists a unique
strictly positive Perron–Frobenius left stationary distribution $p : \iota \to \mathbb{R}$ summing
to $1$ such that $p^T \Pi = p^T$ and $p^T \Pi^c = p^T$ for all $c \in \mathbb{N}$. -/
theorem StabilityAssumptions.existsUnique_perronLeftVec [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {C : ∀ i : ι, Matrix (m i) n ℝ}
    {P_c : Matrix ι ι ℝ} (hA : StabilityAssumptions A C P_c) :
    ∃! p : ι → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ p ᵥ* P_c = p :=
  Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    hA.mem_rowStochastic hA.isPrimitive.isIrreducible

end LTISetup

/-! ### Recursive LTI ICF Information Matrix Trajectories & Lemma 1 (Boundedness) -/

section InformationMatrixBoundedness

variable {ι n : Type*} {m : ι → Type*} [∀ i, Fintype (m i)]

/-- Scaled initial consensus matrix $B_t^j(0; \omega) = \omega^{-1} \Omega_{t|t-1}^j +
(C^j)^T V^j C^j$, generalizing $B_t^j(0)$ when $\omega$ replaces $N = |\mathcal{N}|$. -/
noncomputable def icfScaledInitMatrix (ω : ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω_prior : ι → Matrix n n ℝ) (j : ι) : Matrix n n ℝ :=
  ω⁻¹ • Ω_prior j + icfLocalDeltaOmega (C j) (V j)

theorem icfScaledInitMatrix_def (ω : ℝ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω_prior : ι → Matrix n n ℝ) (j : ι) :
    icfScaledInitMatrix ω C V Ω_prior j = ω⁻¹ • Ω_prior j + icfLocalDeltaOmega (C j) (V j) := rfl

theorem icfScaledInitMatrix_card_eq_icfInitMatrix [Fintype ι] (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω_prior : ι → Matrix n n ℝ) (j : ι) :
    icfScaledInitMatrix (Fintype.card ι : ℝ) C V Ω_prior j =
      icfInitMatrix (Fintype.card ι) (Ω_prior j) (icfLocalDeltaOmega (C j) (V j)) := rfl

variable [Fintype ι] [Fintype n] [DecidableEq n]

/-- Single-step scaled posterior information matrix update after $L = c \bar{\theta}$ consensus
iterations with scaling factor $\omega$:
$\Omega_{t|t}^i(\omega) = \omega B_t^i(c \bar{\theta}; \omega)$. -/
noncomputable def icfScaledPostStep (ω : ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω_prior : ι → Matrix n n ℝ) (i : ι) : Matrix n n ℝ :=
  ω • icfConsensusMatrixIter P_c (fun l _ ↦ entrySelectionMatrix hθ J l)
    (icfScaledInitMatrix ω C V Ω_prior) (c * θ) i

theorem icfScaledPostStep_def (ω : ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω_prior : ι → Matrix n n ℝ) (i : ι) :
    icfScaledPostStep ω P_c hθ J c C V Ω_prior i =
      ω • icfConsensusMatrixIter P_c (fun l _ ↦ entrySelectionMatrix hθ J l)
        (icfScaledInitMatrix ω C V Ω_prior) (c * θ) i := rfl

/-- Recursive prior information matrix sequence $\Omega_{t|t-1}^i(\omega)$ with scaling parameter
$\omega$ and $L = c \bar{\theta}$ consensus steps per measurement cycle. -/
noncomputable def icfScaledPriorInfo (ω : ℝ) (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) : ℕ → ι → Matrix n n ℝ
  | 0 => Ω₀
  | t + 1 => fun i ↦
      cekfPredictionInfoMatrix A W
        (icfScaledPostStep ω P_c hθ J c C V
          (icfScaledPriorInfo ω A W P_c hθ J c C V Ω₀ t) i)

/-- Posterior information matrix sequence $\Omega_{t|t}^i(\omega)$ with scaling parameter
$\omega$ and $L = c \bar{\theta}$ consensus steps per measurement cycle. -/
noncomputable def icfScaledPostInfo (ω : ℝ) (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) : Matrix n n ℝ :=
  icfScaledPostStep ω P_c hθ J c C V (icfScaledPriorInfo ω A W P_c hθ J c C V Ω₀ t) i

@[simp, grind =]
theorem icfScaledPriorInfo_zero (ω : ℝ) (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (i : ι) :
    icfScaledPriorInfo ω A W P_c hθ J c C V Ω₀ 0 i = Ω₀ i := rfl

@[simp, grind =]
theorem icfScaledPriorInfo_succ (ω : ℝ) (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) :
    icfScaledPriorInfo ω A W P_c hθ J c C V Ω₀ (t + 1) i =
      cekfPredictionInfoMatrix A W (icfScaledPostInfo ω A W P_c hθ J c C V Ω₀ t i) := rfl

/-- Standard LTI ICF prior information matrix trajectory $\Omega_{t|t-1}^i$ (with
$\omega = N = |\mathcal{N}|$). -/
noncomputable def icfPriorInfo (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) : Matrix n n ℝ :=
  icfScaledPriorInfo (Fintype.card ι : ℝ) A W P_c hθ J c C V Ω₀ t i

/-- Standard LTI ICF posterior information matrix trajectory $\Omega_{t|t}^i$ (with
$\omega = N = |\mathcal{N}|$). -/
noncomputable def icfPostInfo (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) : Matrix n n ℝ :=
  icfScaledPostInfo (Fintype.card ι : ℝ) A W P_c hθ J c C V Ω₀ t i

theorem icfPriorInfo_def (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) :
    icfPriorInfo A W P_c hθ J c C V Ω₀ t i =
      icfScaledPriorInfo (Fintype.card ι : ℝ) A W P_c hθ J c C V Ω₀ t i := rfl

theorem icfPostInfo_def (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) :
    icfPostInfo A W P_c hθ J c C V Ω₀ t i =
      icfScaledPostInfo (Fintype.card ι : ℝ) A W P_c hθ J c C V Ω₀ t i := rfl

@[simp, grind =]
theorem icfPriorInfo_zero (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (i : ι) :
    icfPriorInfo A W P_c hθ J c C V Ω₀ 0 i = Ω₀ i := rfl

@[simp, grind =]
theorem icfPriorInfo_succ (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) :
    icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i =
      cekfPredictionInfoMatrix A W (icfPostInfo A W P_c hθ J c C V Ω₀ t i) := rfl

variable [DecidableEq ι]

/-- Multi-cycle expansion of `icfScaledPostStep`: for $\omega \ne 0$, under a coordinate partition
`J` and row-stochastic consensus matrix `P_c`,
$\Omega_{t|t}^i(\omega) = \sum_j (\Pi^c)_{i, j} \Omega_{t|t-1}^j +
  \omega \sum_j (\Pi^c)_{i, j} (C^j)^T V^j C^j$. -/
theorem icfScaledPostStep_eq_sum {ω : ℝ} (hω : ω ≠ 0) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω_prior : ι → Matrix n n ℝ) (i : ι) :
    icfScaledPostStep ω P_c hθ J c C V Ω_prior i =
      (∑ j : ι, (P_c ^ c) i j • Ω_prior j) +
        ω • ∑ j : ι, (P_c ^ c) i j • ((C j)ᵀ * V j * C j) := by
  rw [icfScaledPostStep,
    icfConsensusMatrixIter_mul_period hθ hJ (Matrix.sum_row_of_mem_rowStochastic hP)]
  simp only [icfScaledInitMatrix, icfLocalDeltaOmega_def, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcancel : ω • (ω⁻¹ • Ω_prior j) = Ω_prior j := by
    rw [smul_smul, mul_inv_cancel₀ hω, one_smul]
  rw [smul_comm ω, hcancel]

/-- Multi-cycle telescoping expansion of `icfScaledPostInfo` (Eqs. (13) and (14)). -/
theorem icfScaledPostInfo_eq_telescoping {ω : ℝ} (hω : ω ≠ 0) (A W : Matrix n n ℝ)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) :
    icfScaledPostInfo ω A W P_c hθ J c C V Ω₀ t i =
      (∑ j : ι, (P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          icfScaledPriorInfo ω A W P_c hθ J c C V Ω₀ t j)) +
      ω • ∑ j : ι, (P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          ((C j)ᵀ * V j * C j)) := by
  rw [icfScaledPostInfo, icfScaledPostStep_eq_sum hω hP hθ hJ,
    selectionTelescopingSum_entrySelectionMatrix_mul_period hJ hc]
  simp

/-- Simplified multi-cycle sum expansion of `icfScaledPostInfo`. -/
theorem icfScaledPostInfo_eq_sum {ω : ℝ} (hω : ω ≠ 0) (A W : Matrix n n ℝ)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) (c : ℕ)
    (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) :
    icfScaledPostInfo ω A W P_c hθ J c C V Ω₀ t i =
      (∑ j : ι, (P_c ^ c) i j • icfScaledPriorInfo ω A W P_c hθ J c C V Ω₀ t j) +
        ω • ∑ j : ι, (P_c ^ c) i j • ((C j)ᵀ * V j * C j) :=
  icfScaledPostStep_eq_sum hω hP hθ hJ c C V _ i

/-- Multi-cycle telescoping expansion of the filter posterior information matrix `icfPostInfo`
(Eq. (10)). -/
theorem icfPostInfo_eq_telescoping [Nonempty ι] (A W : Matrix n n ℝ) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) :
    icfPostInfo A W P_c hθ J c C V Ω₀ t i =
      (∑ j : ι, (P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          icfPriorInfo A W P_c hθ J c C V Ω₀ t j)) +
      (Fintype.card ι : ℝ) • ∑ j : ι, (P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          ((C j)ᵀ * V j * C j)) :=
  icfScaledPostInfo_eq_telescoping (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    A W hP hθ hJ hc C V Ω₀ t i

/-- Simplified multi-cycle sum expansion of `icfPostInfo`. -/
theorem icfPostInfo_eq_sum [Nonempty ι] (A W : Matrix n n ℝ) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i : ι) :
    icfPostInfo A W P_c hθ J c C V Ω₀ t i =
      (∑ j : ι, (P_c ^ c) i j • icfPriorInfo A W P_c hθ J c C V Ω₀ t j) +
        (Fintype.card ι : ℝ) • ∑ j : ι, (P_c ^ c) i j • ((C j)ᵀ * V j * C j) :=
  icfScaledPostInfo_eq_sum (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    A W hP hθ hJ c C V Ω₀ t i

omit [Fintype n] [DecidableEq n] in
/-- Weighted average of local measurement information updates
$\sum_j (\Pi^c)_{i, j} (C^j)^T V^j C^j$ is positive semidefinite. -/
theorem posSemidef_measurement_avg [Finite n] {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef) (i : ι) :
    (∑ j : ι, (P_c ^ c) i j • ((C j)ᵀ * V j * C j)).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (C j)]
  exact ((hV j).conjTranspose_mul_mul_same (C j)).smul
    (Matrix.nonneg_of_mem_rowStochastic (pow_mem_rowStochastic hP c))

/-- Single-step Loewner upper bound on `icfPostInfo` for $\bar{\omega} \ge N$ (Eq. (11)). -/
theorem posSemidef_sub_icfPostInfo_singleStep_upper [Nonempty ι]
    (A W : Matrix n n ℝ) {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι)
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    (Ω₀ : ι → Matrix n n ℝ) {ω_bar : ℝ} (hω_bar : (Fintype.card ι : ℝ) ≤ ω_bar)
    (t : ℕ) (i : ι) :
    (((∑ j : ι, (P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          icfPriorInfo A W P_c hθ J c C V Ω₀ t j)) +
      ω_bar • ∑ j : ι, (P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          ((C j)ᵀ * V j * C j))) -
      icfPostInfo A W P_c hθ J c C V Ω₀ t i).PosSemidef := by
  rw [icfPostInfo_eq_telescoping A W hP hθ hJ hc,
    selectionTelescopingSum_entrySelectionMatrix_mul_period hJ hc]
  simp only [Matrix.one_mul, add_sub_add_left_eq_sub, ← sub_smul]
  exact (posSemidef_measurement_avg hP c C hV i).smul (sub_nonneg.mpr hω_bar)

/-- Single-step Loewner lower bound on `icfPostInfo` for $\underline{\omega} \le N$ (Eq. (12)). -/
theorem posSemidef_icfPostInfo_sub_singleStep_lower [Nonempty ι]
    (A W : Matrix n n ℝ) {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι)
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    (Ω₀ : ι → Matrix n n ℝ) {ω_under : ℝ} (hω_under : ω_under ≤ (Fintype.card ι : ℝ))
    (t : ℕ) (i : ι) :
    (icfPostInfo A W P_c hθ J c C V Ω₀ t i -
      ((∑ j : ι, (P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          icfPriorInfo A W P_c hθ J c C V Ω₀ t j)) +
      ω_under • ∑ j : ι, (P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          ((C j)ᵀ * V j * C j)))).PosSemidef := by
  rw [icfPostInfo_eq_telescoping A W hP hθ hJ hc,
    selectionTelescopingSum_entrySelectionMatrix_mul_period hJ hc]
  simp only [Matrix.one_mul, add_sub_add_left_eq_sub, ← sub_smul]
  exact (posSemidef_measurement_avg hP c C hV i).smul (sub_nonneg.mpr hω_under)

/-- Loewner order antitonicity of matrix inversion on positive-definite matrices via the Schur
complement: if $X, Y \succ 0$ and $Y - X \succeq 0$, then $X^{-1} - Y^{-1} \succeq 0$. -/
theorem posSemidef_inv_sub_inv_of_posDef {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : (Y - X).PosSemidef) : (X⁻¹ - Y⁻¹).PosSemidef := by
  let _ : Invertible X⁻¹ := hX.inv.isUnit.invertible
  let _ : Invertible Y := hY.isUnit.invertible
  have hXii : (X⁻¹)⁻¹ = X :=
    Matrix.nonsing_inv_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit)
  have h1 : (Matrix.fromBlocks X⁻¹ (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)ᴴ Y).PosSemidef := by
    rw [Matrix.PosDef.fromBlocks₁₁ (1 : Matrix n n ℝ) Y hX.inv]
    simpa [hXii] using hXY
  have h2 := (Matrix.PosDef.fromBlocks₂₂ X⁻¹ (1 : Matrix n n ℝ) hY).mp h1
  simpa using h2

/-- Loewner monotonicity of the C(E)KF information prediction step: if $W \succ 0$,
$\Omega_1, \Omega_2 \succ 0$, and $\Omega_2 - \Omega_1 \succeq 0$, then
$\mathrm{cekfPredictionInfoMatrix}(A, W, \Omega_2) -
 \mathrm{cekfPredictionInfoMatrix}(A, W, \Omega_1) \succeq 0$. -/
theorem posSemidef_cekfPredictionInfoMatrix_sub_of_posDef (A : Matrix n n ℝ)
    {W Ω₁ Ω₂ : Matrix n n ℝ} (hW : W.PosDef) (hΩ₁ : Ω₁.PosDef) (hΩ₂ : Ω₂.PosDef)
    (hle : (Ω₂ - Ω₁).PosSemidef) :
    (cekfPredictionInfoMatrix A W Ω₂ - cekfPredictionInfoMatrix A W Ω₁).PosSemidef := by
  rw [cekfPredictionInfoMatrix_def, cekfPredictionInfoMatrix_def]
  have hM₁ : (A * Ω₁⁻¹ * Aᵀ + W⁻¹).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.PosDef.posSemidef_add (hΩ₁.inv.posSemidef.mul_mul_conjTranspose_same A) hW.inv
  have hM₂ : (A * Ω₂⁻¹ * Aᵀ + W⁻¹).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.PosDef.posSemidef_add (hΩ₂.inv.posSemidef.mul_mul_conjTranspose_same A) hW.inv
  refine posSemidef_inv_sub_inv_of_posDef hM₂ hM₁ ?_
  have hdiff : (A * Ω₁⁻¹ * Aᵀ + W⁻¹) - (A * Ω₂⁻¹ * Aᵀ + W⁻¹) = A * (Ω₁⁻¹ - Ω₂⁻¹) * Aᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial A, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hdiff]
  exact (posSemidef_inv_sub_inv_of_posDef hΩ₁ hΩ₂ hle).mul_mul_conjTranspose_same A

/-- Positive definiteness of `icfScaledPostStep` when $\omega > 0$ and all prior information
matrices are positive definite. -/
theorem posDef_icfScaledPostStep {ω : ℝ} (hω : 0 < ω) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω_prior : ι → Matrix n n ℝ} (hΩ : ∀ j, (Ω_prior j).PosDef) (i : ι) :
    (icfScaledPostStep ω P_c hθ J c C V Ω_prior i).PosDef := by
  rw [icfScaledPostStep_eq_sum hω.ne' hP hθ hJ]
  have hsto_c : P_c ^ c ∈ Matrix.rowStochastic ℝ ι := pow_mem_rowStochastic hP c
  have hrow_pos : 0 < ∑ j : ι, (P_c ^ c) i j := by
    rw [Matrix.sum_row_of_mem_rowStochastic hsto_c i]; exact one_pos
  obtain ⟨j₀, _, hj₀_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
    Matrix.nonneg_of_mem_rowStochastic hsto_c).mp hrow_pos
  have hsum_prior : (∑ j : ι, (P_c ^ c) i j • Ω_prior j).PosDef := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    exact ((hΩ j₀).smul hj₀_pos).add_posSemidef
      (Matrix.posSemidef_sum _ fun j _ ↦
        (hΩ j).posSemidef.smul (Matrix.nonneg_of_mem_rowStochastic hsto_c))
  exact hsum_prior.add_posSemidef ((posSemidef_measurement_avg hP c C hV i).smul hω.le)

/-- Positive definiteness of `icfScaledPriorInfo` and `icfScaledPostInfo` at every time step
$t \in \mathbb{N}$ and node $i \in \mathcal{N}$. -/
theorem posDef_icfScaledPriorInfo_and_postInfo {ω : ℝ} (hω : 0 < ω)
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef) (t : ℕ) :
    (∀ i : ι, (icfScaledPriorInfo ω A W P_c hθ J c C V Ω₀ t i).PosDef) ∧
      (∀ i : ι, (icfScaledPostInfo ω A W P_c hθ J c C V Ω₀ t i).PosDef) := by
  induction t with
  | zero => exact ⟨hΩ₀, fun i ↦ posDef_icfScaledPostStep hω hP hθ hJ c C hV hΩ₀ i⟩
  | succ t ih =>
    have hprior : ∀ i, (icfScaledPriorInfo ω A W P_c hθ J c C V Ω₀ (t + 1) i).PosDef :=
      fun i ↦ posDef_cekfPredictionInfoMatrix A hW (ih.2 i).posSemidef
    exact ⟨hprior, fun i ↦ posDef_icfScaledPostStep hω hP hθ hJ c C hV hprior i⟩

theorem posDef_icfPriorInfo [Nonempty ι] (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef) (t : ℕ) (i : ι) :
    (icfPriorInfo A W P_c hθ J c C V Ω₀ t i).PosDef :=
  (posDef_icfScaledPriorInfo_and_postInfo (Nat.cast_pos.mpr Fintype.card_pos)
    A hW hP hθ hJ c C hV hΩ₀ t).1 i

theorem posDef_icfPostInfo [Nonempty ι] (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef) (t : ℕ) (i : ι) :
    (icfPostInfo A W P_c hθ J c C V Ω₀ t i).PosDef :=
  (posDef_icfScaledPriorInfo_and_postInfo (Nat.cast_pos.mpr Fintype.card_pos)
    A hW hP hθ hJ c C hV hΩ₀ t).2 i

/-- Monotonicity of `icfScaledPriorInfo` and `icfScaledPostInfo` in the scaling parameter
$0 < \omega_1 \le \omega_2$. -/
theorem posSemidef_icfScaledInfo_sub_of_le {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ ≤ ω₂)
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef) (t : ℕ) :
    (∀ i : ι, (icfScaledPriorInfo ω₂ A W P_c hθ J c C V Ω₀ t i -
        icfScaledPriorInfo ω₁ A W P_c hθ J c C V Ω₀ t i).PosSemidef) ∧
      (∀ i : ι, (icfScaledPostInfo ω₂ A W P_c hθ J c C V Ω₀ t i -
        icfScaledPostInfo ω₁ A W P_c hθ J c C V Ω₀ t i).PosSemidef) := by
  have hω₂ : 0 < ω₂ := lt_of_lt_of_le hω₁ hω
  have hsto_c : P_c ^ c ∈ Matrix.rowStochastic ℝ ι := pow_mem_rowStochastic hP c
  induction t with
  | zero =>
    refine ⟨fun i ↦ by simp [Matrix.PosSemidef.zero], fun i ↦ ?_⟩
    rw [icfScaledPostInfo_eq_sum hω₂.ne' A W hP hθ hJ,
      icfScaledPostInfo_eq_sum hω₁.ne' A W hP hθ hJ]
    simp only [icfScaledPriorInfo_zero, add_sub_add_left_eq_sub, ← sub_smul]
    exact (posSemidef_measurement_avg hP c C hV i).smul (sub_nonneg.mpr hω)
  | succ t ih =>
    have hpd₁ := posDef_icfScaledPriorInfo_and_postInfo hω₁ A hW hP hθ hJ c C hV hΩ₀ t
    have hpd₂ := posDef_icfScaledPriorInfo_and_postInfo hω₂ A hW hP hθ hJ c C hV hΩ₀ t
    have hprior : ∀ i : ι, (icfScaledPriorInfo ω₂ A W P_c hθ J c C V Ω₀ (t + 1) i -
        icfScaledPriorInfo ω₁ A W P_c hθ J c C V Ω₀ (t + 1) i).PosSemidef :=
      fun i ↦ posSemidef_cekfPredictionInfoMatrix_sub_of_posDef A hW (hpd₁.2 i) (hpd₂.2 i) (ih.2 i)
    refine ⟨hprior, fun i ↦ ?_⟩
    rw [icfScaledPostInfo_eq_sum hω₂.ne' A W hP hθ hJ,
      icfScaledPostInfo_eq_sum hω₁.ne' A W hP hθ hJ, add_sub_add_comm,
      ← Finset.sum_sub_distrib, ← sub_smul]
    refine (Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_).add
      ((posSemidef_measurement_avg hP c C hV i).smul (sub_nonneg.mpr hω))
    rw [← smul_sub]
    exact (hprior j).smul (Matrix.nonneg_of_mem_rowStochastic hsto_c)

/-- Recursive Loewner sandwich bounds on the posterior information matrix
$\underline{\Omega}_{t|t}^i \preceq \Omega_{t|t}^i \preceq \bar{\Omega}_{t|t}^i$ for
$0 < \underline{\omega} \le N \le \bar{\omega}$ (Eq. (15)). -/
theorem posSemidef_icfPostInfo_sandwich [Nonempty ι] {ω_under ω_bar : ℝ} (hω_pos : 0 < ω_under)
    (hω_under : ω_under ≤ (Fintype.card ι : ℝ)) (hω_bar : (Fintype.card ι : ℝ) ≤ ω_bar)
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef) (t : ℕ) (i : ι) :
    (icfPostInfo A W P_c hθ J c C V Ω₀ t i -
        icfScaledPostInfo ω_under A W P_c hθ J c C V Ω₀ t i).PosSemidef ∧
      (icfScaledPostInfo ω_bar A W P_c hθ J c C V Ω₀ t i -
        icfPostInfo A W P_c hθ J c C V Ω₀ t i).PosSemidef :=
  ⟨(posSemidef_icfScaledInfo_sub_of_le hω_pos hω_under A hW hP hθ hJ c C hV hΩ₀ t).2 i,
    (posSemidef_icfScaledInfo_sub_of_le (Nat.cast_pos.mpr Fintype.card_pos)
      hω_bar A hW hP hθ hJ c C hV hΩ₀ t).2 i⟩

/-- Recursive Loewner sandwich bounds on the prior information matrix
$\underline{\Omega}_{t+1|t}^i \preceq \Omega_{t+1|t}^i \preceq \bar{\Omega}_{t+1|t}^i$ for
$0 < \underline{\omega} \le N \le \bar{\omega}$ (Eq. (16)). -/
theorem posSemidef_icfPriorInfo_sandwich [Nonempty ι] {ω_under ω_bar : ℝ} (hω_pos : 0 < ω_under)
    (hω_under : ω_under ≤ (Fintype.card ι : ℝ)) (hω_bar : (Fintype.card ι : ℝ) ≤ ω_bar)
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef) (t : ℕ) (i : ι) :
    (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i -
        icfScaledPriorInfo ω_under A W P_c hθ J c C V Ω₀ (t + 1) i).PosSemidef ∧
      (icfScaledPriorInfo ω_bar A W P_c hθ J c C V Ω₀ (t + 1) i -
        icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i).PosSemidef :=
  ⟨(posSemidef_icfScaledInfo_sub_of_le hω_pos hω_under A hW hP hθ hJ c C hV hΩ₀ (t + 1)).1 i,
    (posSemidef_icfScaledInfo_sub_of_le (Nat.cast_pos.mpr Fintype.card_pos)
      hω_bar A hW hP hθ hJ c C hV hΩ₀ (t + 1)).1 i⟩

/-- Every positive-semidefinite real matrix $M$ is bounded above in the Loewner order by
$\mathrm{tr}(M) I$: $(\mathrm{tr}(M) \cdot 1 - M)$ is positive semidefinite. -/
theorem posSemidef_trace_smul_one_sub {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (M.trace • (1 : Matrix n n ℝ) - M).PosSemidef := by
  let U := hM.1.eigenvectorUnitary
  let τ : ℝ := M.trace
  change (τ • (1 : Matrix n n ℝ) - M).PosSemidef
  have hspec : M = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
      (Matrix.diagonal hM.1.eigenvalues) := by
    simpa using hM.1.spectral_theorem
  have h1 : τ • (1 : Matrix n n ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (Matrix.diagonal fun _ ↦ τ) := by
    have hdiag : Matrix.diagonal (fun _ : n ↦ τ) = τ • (1 : Matrix n n ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_smul, map_one]
  rw [h1, hspec, ← map_sub, Matrix.diagonal_sub, Unitary.conjStarAlgAut_apply,
    (Unitary.isUnit_coe).posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
  intro i
  dsimp only [τ]
  rw [sub_nonneg, hM.1.trace_eq_sum_eigenvalues]
  exact Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)

omit [Fintype n] in
/-- Every positive-definite real matrix $M$ is bounded below in the Loewner order by a strictly
positive scalar multiple $\alpha I$ ($\alpha > 0$). -/
theorem exists_pos_smul_one_le_of_posDef [Finite n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    ∃ α : ℝ, 0 < α ∧ (M - α • (1 : Matrix n n ℝ)).PosSemidef := by
  have := Fintype.ofFinite n
  have htr : 0 < M⁻¹.trace + 1 := by linarith [hM.inv.posSemidef.trace_nonneg]
  have hα : 0 < (M⁻¹.trace + 1)⁻¹ := inv_pos.mpr htr
  refine ⟨(M⁻¹.trace + 1)⁻¹, hα, ?_⟩
  let Y : Matrix n n ℝ := (M⁻¹.trace + 1)⁻¹ • (1 : Matrix n n ℝ)
  have hY : Y.PosDef := Matrix.PosDef.one.smul hα
  have hYinv : Y⁻¹ = (M⁻¹.trace + 1) • (1 : Matrix n n ℝ) := by
    apply Matrix.inv_eq_right_inv
    dsimp only [Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ htr.ne',
      one_smul]
  have hupper : (Y⁻¹ - M⁻¹).PosSemidef := by
    rw [hYinv, add_smul, one_smul, add_comm, add_sub_assoc]
    exact Matrix.PosSemidef.one.add (posSemidef_trace_smul_one_sub hM.inv.posSemidef)
  have hinv := posSemidef_inv_sub_inv_of_posDef hM.inv hY.inv hupper
  have hMii : (M⁻¹)⁻¹ = M :=
    Matrix.nonsing_inv_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hYii : (Y⁻¹)⁻¹ = Y :=
    Matrix.nonsing_inv_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit)
  rwa [hMii, hYii] at hinv

/-- For any positive-definite posterior information matrix $\Omega_{\mathrm{post}} \succ 0$ and
$W \succ 0$, the predicted information matrix is bounded above by $W$:
$(W - \mathrm{cekfPredictionInfoMatrix}(A, W, \Omega_{\mathrm{post}})) \succeq 0$. -/
theorem posSemidef_sub_cekfPredictionInfoMatrix (A : Matrix n n ℝ) {W Ω_post : Matrix n n ℝ}
    (hW : W.PosDef) (hΩ : Ω_post.PosDef) :
    (W - cekfPredictionInfoMatrix A W Ω_post).PosSemidef := by
  rw [cekfPredictionInfoMatrix_def]
  have hM : (A * Ω_post⁻¹ * Aᵀ + W⁻¹).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.PosDef.posSemidef_add (hΩ.inv.posSemidef.mul_mul_conjTranspose_same A) hW.inv
  have hsub : (A * Ω_post⁻¹ * Aᵀ + W⁻¹ - W⁻¹).PosSemidef := by
    rw [add_sub_cancel_right, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hΩ.inv.posSemidef.mul_mul_conjTranspose_same A
  have hinv := posSemidef_inv_sub_inv_of_posDef hW.inv hM hsub
  have hWii : (W⁻¹)⁻¹ = W :=
    Matrix.nonsing_inv_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit)
  rwa [hWii] at hinv

/-- For invertible $A$ and positive-definite $X$, $(A X^{-1} A^T)^{-1} = A^{-T} X A^{-1}$. -/
theorem inv_mul_inv_mul_transpose_of_posDef {A X : Matrix n n ℝ}
    (hA : IsUnit A) (hX : X.PosDef) :
    (A * X⁻¹ * Aᵀ)⁻¹ = (A⁻¹)ᵀ * X * A⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  apply Matrix.inv_eq_right_inv
  calc
    (A * X⁻¹ * Aᵀ) * ((A⁻¹)ᵀ * X * A⁻¹)
      = A * X⁻¹ * (Aᵀ * (A⁻¹)ᵀ) * X * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * (X⁻¹ * X) * A⁻¹ := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hdetA, Matrix.transpose_one,
        Matrix.mul_one, Matrix.mul_assoc A X⁻¹ X]
    _ = 1 := by
      rw [Matrix.nonsing_inv_mul X hdetX, Matrix.mul_one, Matrix.mul_nonsing_inv A hdetA]

/-- One-step prediction lower bound: if $A$ is invertible, $W \succ 0$, and $\bar{\Omega} \succ 0$,
there exists $\gamma \in (0, 1]$ such that for every $0 \prec X \preceq \bar{\Omega}$,
$\mathrm{cekfPredictionInfoMatrix}(A, W, X) \succeq \gamma (A^{-T} X A^{-1})$. -/
theorem exists_pos_cekfPredictionInfoMatrix_lower_bound {A W Ω_bar : Matrix n n ℝ}
    (hA : IsUnit A) (hW : W.PosDef) (hΩ_bar : Ω_bar.PosDef) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ X : Matrix n n ℝ, X.PosDef → (Ω_bar - X).PosSemidef →
      (cekfPredictionInfoMatrix A W X - γ • ((A⁻¹)ᵀ * X * A⁻¹)).PosSemidef := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hQ : (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A⁻¹]
    exact hW.inv.posSemidef.mul_mul_conjTranspose_same A⁻¹
  have htr_bar : 0 < Ω_bar.trace + 1 := by linarith [hΩ_bar.posSemidef.trace_nonneg]
  let η : ℝ := (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ).trace * (Ω_bar.trace + 1)
  have hη_nonneg : 0 ≤ η := mul_nonneg hQ.trace_nonneg htr_bar.le
  have h1η_pos : 0 < 1 + η := by linarith
  refine ⟨(1 + η)⁻¹, inv_pos.mpr h1η_pos, inv_le_one_of_one_le₀ (by linarith),
    fun X hX hX_le ↦ ?_⟩
  have hX_upper : ((Ω_bar.trace + 1) • (1 : Matrix n n ℝ) - X).PosSemidef := by
    rw [show (Ω_bar.trace + 1) • (1 : Matrix n n ℝ) - X =
      (1 : Matrix n n ℝ) + (Ω_bar.trace • (1 : Matrix n n ℝ) - Ω_bar) + (Ω_bar - X) by
      rw [add_smul, one_smul]; abel]
    exact (Matrix.PosSemidef.one.add (posSemidef_trace_smul_one_sub hΩ_bar.posSemidef)).add hX_le
  let Y : Matrix n n ℝ := (Ω_bar.trace + 1) • (1 : Matrix n n ℝ)
  have hY : Y.PosDef := Matrix.PosDef.one.smul htr_bar
  have hYinv : Y⁻¹ = (Ω_bar.trace + 1)⁻¹ • (1 : Matrix n n ℝ) := by
    apply Matrix.inv_eq_right_inv
    dsimp only [Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ htr_bar.ne', one_smul]
  have hXinv_lower : (X⁻¹ - (Ω_bar.trace + 1)⁻¹ • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [← hYinv]
    exact posSemidef_inv_sub_inv_of_posDef hX hY hX_upper
  have hQ_le : (η • X⁻¹ - A⁻¹ * W⁻¹ * (A⁻¹)ᵀ).PosSemidef := by
    have hη_scale := hXinv_lower.smul hη_nonneg
    rw [smul_sub, smul_smul, show η * (Ω_bar.trace + 1)⁻¹ = (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ).trace by
      dsimp only [η]; rw [mul_assoc, mul_inv_cancel₀ htr_bar.ne', mul_one]] at hη_scale
    rw [show η • X⁻¹ - A⁻¹ * W⁻¹ * (A⁻¹)ᵀ =
      (η • X⁻¹ - (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ).trace • (1 : Matrix n n ℝ)) +
        ((A⁻¹ * W⁻¹ * (A⁻¹)ᵀ).trace • (1 : Matrix n n ℝ) - A⁻¹ * W⁻¹ * (A⁻¹)ᵀ) by abel]
    exact hη_scale.add (posSemidef_trace_smul_one_sub hQ)
  have hconj := hQ_le.mul_mul_conjTranspose_same A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial A, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul] at hconj
  have hAinvA : A * (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ) * Aᵀ = W⁻¹ := by
    calc
      A * (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ) * Aᵀ = (A * A⁻¹) * W⁻¹ * (A * A⁻¹)ᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = W⁻¹ := by
        rw [Matrix.mul_nonsing_inv A hdetA, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hAinvA] at hconj
  have hAXA : (A * X⁻¹ * Aᵀ).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hX.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hA)
  have hM : (A * X⁻¹ * Aᵀ + W⁻¹).PosDef :=
    Matrix.PosDef.posSemidef_add hAXA.posSemidef hW.inv
  have hZ : ((1 + η) • (A * X⁻¹ * Aᵀ)).PosDef := hAXA.smul h1η_pos
  have hZ_sub : ((1 + η) • (A * X⁻¹ * Aᵀ) - (A * X⁻¹ * Aᵀ + W⁻¹)).PosSemidef := by
    rwa [add_smul, one_smul, add_sub_add_left_eq_sub]
  have hinv := posSemidef_inv_sub_inv_of_posDef hM hZ hZ_sub
  have hZinv : ((1 + η) • (A * X⁻¹ * Aᵀ))⁻¹ = (1 + η)⁻¹ • ((A⁻¹)ᵀ * X * A⁻¹) := by
    rw [← inv_mul_inv_mul_transpose_of_posDef hA hX]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1η_pos.ne', one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAXA.isUnit)]
  rwa [hZinv, ← cekfPredictionInfoMatrix_def] at hinv

/-- Uniform upper bounds $\bar{\Omega}^+$ and $\bar{\Omega}$ on `icfPriorInfo` and `icfPostInfo`
across all sensor nodes $i \in \mathcal{N}$ and all time steps $t \in \mathbb{N}$. -/
theorem exists_posDef_upper_bounds_icfInfo [Nonempty ι]
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef) :
    ∃ Ω_bar_plus Ω_bar : Matrix n n ℝ,
      Ω_bar_plus.PosDef ∧ Ω_bar.PosDef ∧
      (∀ t : ℕ, ∀ i : ι,
        (Ω_bar_plus - icfPriorInfo A W P_c hθ J c C V Ω₀ t i).PosSemidef) ∧
      (∀ t : ℕ, ∀ i : ι,
        (Ω_bar - icfPostInfo A W P_c hθ J c C V Ω₀ t i).PosSemidef) := by
  let Ω_bar_plus : Matrix n n ℝ := W + (∑ j : ι, (Ω₀ j).trace) • (1 : Matrix n n ℝ)
  let Ω_bar : Matrix n n ℝ :=
    Ω_bar_plus + (Fintype.card ι : ℝ) • ∑ j : ι, (C j)ᵀ * V j * C j
  have htr_sum : 0 ≤ ∑ j : ι, (Ω₀ j).trace :=
    Finset.sum_nonneg fun j _ ↦ (hΩ₀ j).posSemidef.trace_nonneg
  have hmeas_sum : (∑ j : ι, (C j)ᵀ * V j * C j).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (C j)]
    exact (hV j).conjTranspose_mul_mul_same (C j)
  have hbar_plus_pd : Ω_bar_plus.PosDef :=
    hW.add_posSemidef (Matrix.PosSemidef.one.smul htr_sum)
  have hbar_pd : Ω_bar.PosDef :=
    hbar_plus_pd.add_posSemidef (hmeas_sum.smul (Nat.cast_nonneg _))
  have hprior_le : ∀ t : ℕ, ∀ i : ι,
      (Ω_bar_plus - icfPriorInfo A W P_c hθ J c C V Ω₀ t i).PosSemidef := by
    intro t i
    cases t with
    | zero =>
      dsimp only [Ω_bar_plus]
      rw [icfPriorInfo_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_smul,
        show W + ((Ω₀ i).trace • (1 : Matrix n n ℝ) +
          (∑ x ∈ Finset.univ.erase i, (Ω₀ x).trace) • (1 : Matrix n n ℝ)) - Ω₀ i =
          W + ((Ω₀ i).trace • (1 : Matrix n n ℝ) - Ω₀ i) +
            (∑ x ∈ Finset.univ.erase i, (Ω₀ x).trace) • (1 : Matrix n n ℝ) by abel]
      exact (hW.posSemidef.add (posSemidef_trace_smul_one_sub (hΩ₀ i).posSemidef)).add
        (Matrix.PosSemidef.one.smul
          (Finset.sum_nonneg fun j _ ↦ (hΩ₀ j).posSemidef.trace_nonneg))
    | succ t =>
      dsimp only [Ω_bar_plus]
      rw [icfPriorInfo_succ, add_comm W, add_sub_assoc]
      exact (Matrix.PosSemidef.one.smul htr_sum).add
        (posSemidef_sub_cekfPredictionInfoMatrix A hW
          (posDef_icfPostInfo A hW hP hθ hJ c C hV hΩ₀ t i))
  have hsto_c : P_c ^ c ∈ Matrix.rowStochastic ℝ ι := pow_mem_rowStochastic hP c
  have hpost_le : ∀ t : ℕ, ∀ i : ι,
      (Ω_bar - icfPostInfo A W P_c hθ J c C V Ω₀ t i).PosSemidef := by
    intro t i
    dsimp only [Ω_bar]
    rw [icfPostInfo_eq_sum A W hP hθ hJ, add_sub_add_comm]
    have h1 : Ω_bar_plus - ∑ j : ι, (P_c ^ c) i j • icfPriorInfo A W P_c hθ J c C V Ω₀ t j =
        ∑ j : ι, (P_c ^ c) i j •
          (Ω_bar_plus - icfPriorInfo A W P_c hθ J c C V Ω₀ t j) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        Matrix.sum_row_of_mem_rowStochastic hsto_c i, one_smul]
    have h2 : (Fintype.card ι : ℝ) • (∑ j : ι, (C j)ᵀ * V j * C j) -
        (Fintype.card ι : ℝ) • (∑ j : ι, (P_c ^ c) i j • ((C j)ᵀ * V j * C j)) =
        (Fintype.card ι : ℝ) • ∑ j : ι, (1 - (P_c ^ c) i j) • ((C j)ᵀ * V j * C j) := by
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, one_smul]
    rw [h1, h2]
    refine (Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (hprior_le t j).smul (Matrix.nonneg_of_mem_rowStochastic hsto_c)).add
      ((Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_).smul (Nat.cast_nonneg _))
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (C j)]
    have hle_one : (P_c ^ c) i j ≤ 1 :=
      (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto_c).le_one i j
    exact ((hV j).conjTranspose_mul_mul_same (C j)).smul (sub_nonneg.mpr hle_one)
  exact ⟨Ω_bar_plus, Ω_bar, hbar_plus_pd, hbar_pd, hprior_le, hpost_le⟩

private theorem posSemidef_icfPostInfo_sub_iterated_meas [Nonempty ι]
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ)
    (hstep : ∀ t j, (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) j -
      γ • ((A⁻¹)ᵀ * icfPostInfo A W P_c hθ J c C V Ω₀ t j * A⁻¹)).PosSemidef)
    (t r : ℕ) (i : ι) :
    (icfPostInfo A W P_c hθ J c C V Ω₀ (t + r) i -
      ∑ s ∈ Finset.range (r + 1),
        ((Fintype.card ι : ℝ) * γ ^ s) •
          ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
            (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))).PosSemidef := by
  induction r generalizing i with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_one, pow_zero, mul_one, Nat.zero_add, mul_one,
      pow_zero, Matrix.transpose_one]
    simp_rw [Matrix.one_mul, Matrix.mul_one]
    rw [icfPostInfo_eq_sum A W hP hθ hJ, add_sub_cancel_right]
    exact Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (posDef_icfPriorInfo A hW hP hθ hJ c C hV hΩ₀ t j).posSemidef.smul
        (Matrix.nonneg_of_mem_rowStochastic (pow_mem_rowStochastic hP c))
  | succ r ih =>
    have hsto_c : P_c ^ c ∈ Matrix.rowStochastic ℝ ι := pow_mem_rowStochastic hP c
    rw [← Nat.add_assoc, icfPostInfo_eq_sum A W hP hθ hJ,
      Finset.sum_range_succ' _ (r + 1), pow_zero, mul_one, Nat.zero_add, mul_one,
      pow_zero, Matrix.transpose_one]
    simp_rw [Matrix.one_mul, Matrix.mul_one]
    rw [show (∑ j : ι, (P_c ^ c) i j • icfPriorInfo A W P_c hθ J c C V Ω₀ (t + r + 1) j) +
        (Fintype.card ι : ℝ) • (∑ j : ι, (P_c ^ c) i j • ((C j)ᵀ * V j * C j)) -
        ((∑ k ∈ Finset.range (r + 1),
          ((Fintype.card ι : ℝ) * γ ^ (k + 1)) •
            ∑ j : ι, (P_c ^ (c * (k + 1 + 1))) i j •
              (((A⁻¹) ^ (k + 1))ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ (k + 1)))) +
          (Fintype.card ι : ℝ) • ∑ j : ι, (P_c ^ c) i j • ((C j)ᵀ * V j * C j)) =
        (∑ j : ι, (P_c ^ c) i j •
          (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + r + 1) j -
            γ • ((A⁻¹)ᵀ * icfPostInfo A W P_c hθ J c C V Ω₀ (t + r) j * A⁻¹))) +
        ((∑ j : ι, (P_c ^ c) i j •
          (γ • ((A⁻¹)ᵀ * icfPostInfo A W P_c hθ J c C V Ω₀ (t + r) j * A⁻¹))) -
          ∑ k ∈ Finset.range (r + 1),
            ((Fintype.card ι : ℝ) * γ ^ (k + 1)) •
              ∑ j : ι, (P_c ^ (c * (k + 1 + 1))) i j •
                (((A⁻¹) ^ (k + 1))ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ (k + 1)))) by
      simp_rw [smul_sub, Finset.sum_sub_distrib]; abel]
    refine (Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (hstep (t + r) j).smul (Matrix.nonneg_of_mem_rowStochastic hsto_c)).add ?_
    have hrewrite :
        (∑ k ∈ Finset.range (r + 1),
          ((Fintype.card ι : ℝ) * γ ^ (k + 1)) •
            ∑ l : ι, (P_c ^ (c * (k + 1 + 1))) i l •
              (((A⁻¹) ^ (k + 1))ᵀ * ((C l)ᵀ * V l * C l) * ((A⁻¹) ^ (k + 1)))) =
        ∑ j : ι, (P_c ^ c) i j •
          (γ • ((A⁻¹)ᵀ *
            (∑ k ∈ Finset.range (r + 1),
              ((Fintype.card ι : ℝ) * γ ^ k) •
                ∑ l : ι, (P_c ^ (c * (k + 1))) j l •
                  (((A⁻¹) ^ k)ᵀ * ((C l)ᵀ * V l * C l) * ((A⁻¹) ^ k))) * A⁻¹)) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Finset.smul_sum, smul_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hpowA : (A⁻¹)ᵀ * (((A⁻¹) ^ k)ᵀ * ((C l)ᵀ * V l * C l) * ((A⁻¹) ^ k)) * A⁻¹ =
          ((A⁻¹) ^ (k + 1))ᵀ * ((C l)ᵀ * V l * C l) * ((A⁻¹) ^ (k + 1)) := by
        rw [pow_succ, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hpowA, ← Finset.sum_smul]
      congr 1
      have hpowP : (P_c ^ (c * (k + 1 + 1))) i l =
          ∑ x : ι, (P_c ^ c) i x * (P_c ^ (c * (k + 1))) x l := by
        rw [show c * (k + 1 + 1) = c + c * (k + 1) by ring, pow_add, Matrix.mul_apply]
      rw [hpowP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
    rw [hrewrite, ← Finset.sum_sub_distrib]
    refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
    rw [← smul_sub, ← smul_sub]
    refine ((?_ : ((A⁻¹)ᵀ * _ * A⁻¹ - _).PosSemidef).smul hγ_nonneg).smul
      (Matrix.nonneg_of_mem_rowStochastic hsto_c)
    rw [← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A⁻¹]
    exact (ih j).conjTranspose_mul_mul_same A⁻¹

/-- **Boundedness of the Information Matrix**: under `StabilityAssumptions A C P_c`,
coordinate partition `J`, $c \ge 1$, $W \succ 0$, $V^i \succ 0$, and $\Omega_{0|0}^i \succ 0$,
there exist positive-definite matrices $\underline{\Omega}, \bar{\Omega}, \underline{\Omega}^+,
\bar{\Omega}^+ \succ 0$ such that
$\underline{\Omega} \preceq \Omega_{t|t}^i \preceq \bar{\Omega}$ and
$\underline{\Omega}^+ \preceq \Omega_{t|t-1}^i \preceq \bar{\Omega}^+$
for all sensor nodes $i \in \mathcal{N}$ and all time steps $t \in \mathbb{N}$. -/
theorem exists_posDef_bounds_icfInfo [Nonempty ι]
    {A W : Matrix n n ℝ} {P_c : Matrix ι ι ℝ} {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    {C : ∀ i : ι, Matrix (m i) n ℝ} {V : ∀ i : ι, Matrix (m i) (m i) ℝ}
    (hAssump : StabilityAssumptions A C P_c)
    (hW : W.PosDef) (hV : ∀ i, (V i).PosDef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ i, (Ω₀ i).PosDef) :
    ∃ Ω_under Ω_bar Ω_under_plus Ω_bar_plus : Matrix n n ℝ,
      Ω_under.PosDef ∧ Ω_bar.PosDef ∧ Ω_under_plus.PosDef ∧ Ω_bar_plus.PosDef ∧
      (∀ t : ℕ, ∀ i : ι,
        (icfPostInfo A W P_c hθ J c C V Ω₀ t i - Ω_under).PosSemidef ∧
        (Ω_bar - icfPostInfo A W P_c hθ J c C V Ω₀ t i).PosSemidef) ∧
      (∀ t : ℕ, ∀ i : ι,
        (icfPriorInfo A W P_c hθ J c C V Ω₀ t i - Ω_under_plus).PosSemidef ∧
        (Ω_bar_plus - icfPriorInfo A W P_c hθ J c C V Ω₀ t i).PosSemidef) := by
  have hV_psd : ∀ i, (V i).PosSemidef := fun i ↦ (hV i).posSemidef
  obtain ⟨Ω_bar_plus, Ω_bar, hbar_plus_pd, hbar_pd, hprior_upper, hpost_upper⟩ :=
    exists_posDef_upper_bounds_icfInfo A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀
  obtain ⟨γ, hγ_pos, hγ_le_one, hstep_fn⟩ :=
    exists_pos_cekfPredictionInfoMatrix_lower_bound hAssump.isUnit_sys hW hbar_pd
  have hstep : ∀ t i,
      (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i -
        γ • ((A⁻¹)ᵀ * icfPostInfo A W P_c hθ J c C V Ω₀ t i * A⁻¹)).PosSemidef :=
    fun t i ↦ hstep_fn _
      (posDef_icfPostInfo A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀ t i)
      (hpost_upper t i)
  obtain ⟨k₀, hk₀_pos, hk₀⟩ :=
    exists_pow_pos_of_ge_of_isPrimitive_rowStochastic
      (pow_mem_rowStochastic hAssump.mem_rowStochastic c)
      (isPrimitive_pow_of_rowStochastic hAssump.mem_rowStochastic hAssump.isPrimitive hc)
  let m₀ : ℕ := k₀ - 1
  let K : ℕ := Fintype.card n
  let R : ℕ := m₀ + K
  let S_steady_set : Finset ((Fin (R + 1)) × ι × ι) := Finset.univ
  have hS_ne : S_steady_set.Nonempty := Finset.univ_nonempty
  let π_min : ℝ :=
    S_steady_set.inf' hS_ne fun p ↦ ((P_c ^ c) ^ (k₀ + p.1.val)) p.2.1 p.2.2
  have hπ_min_pos : 0 < π_min := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hk₀ (k₀ + p.1.val) (by omega) p.2.1 p.2.2
  have hπ_min_le : ∀ u ≤ R, ∀ i j : ι, π_min ≤ (P_c ^ (c * (m₀ + u + 1))) i j := by
    intro u hu i j
    have hm : c * (m₀ + u + 1) = c * (k₀ + u) := by congr 1; omega
    rw [hm, pow_mul]
    have hmem : (⟨u, Nat.lt_succ_of_le hu⟩, i, j) ∈ S_steady_set := Finset.mem_univ _
    exact Finset.inf'_le _ hmem
  have hAinv_unit : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.mpr hAssump.isUnit_sys
  have hgram_pd : (collectiveObsGramian A⁻¹ C V K).PosDef :=
    (isCollectivelyObservable_iff_posDef_collectiveObsGramian A⁻¹ C hV).mp
      (hAssump.collectivelyObservable.inv hAssump.isUnit_sys)
  have hconj_gram_pd : (((A⁻¹) ^ m₀)ᵀ * collectiveObsGramian A⁻¹ C V K * ((A⁻¹) ^ m₀)).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial ((A⁻¹) ^ m₀)]
    exact hgram_pd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (hAinv_unit.pow m₀))
  let c_steady : ℝ := (Fintype.card ι : ℝ) * γ ^ R * π_min
  have hc_steady_pos : 0 < c_steady :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (pow_pos hγ_pos R)) hπ_min_pos
  let G_steady : Matrix n n ℝ :=
    c_steady • (((A⁻¹) ^ m₀)ᵀ * collectiveObsGramian A⁻¹ C V K * ((A⁻¹) ^ m₀))
  have hG_steady_pd : G_steady.PosDef := hconj_gram_pd.smul hc_steady_pos
  have hpost_ge_steady : ∀ t : ℕ, ∀ i : ι,
      (icfPostInfo A W P_c hθ J c C V Ω₀ (t + R) i - G_steady).PosSemidef := by
    intro t i
    have hiter := posSemidef_icfPostInfo_sub_iterated_meas
      A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀ hγ_pos.le hstep t R i
    have hterm_psd : ∀ s : ℕ,
        (((Fintype.card ι : ℝ) * γ ^ s) •
          ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
            (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))).PosSemidef := by
      intro s
      refine (Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_).smul
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ_pos.le s))
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial ((A⁻¹) ^ s),
        ← Matrix.conjTranspose_eq_transpose_of_trivial (C j)]
      exact (((hV j).posSemidef.conjTranspose_mul_mul_same (C j)).conjTranspose_mul_mul_same
        ((A⁻¹) ^ s)).smul
        (Matrix.nonneg_of_mem_rowStochastic
          (pow_mem_rowStochastic hAssump.mem_rowStochastic (c * (s + 1))))
    have hsplit : Finset.range (R + 1) =
        Finset.range m₀ ∪ (Finset.Ico m₀ R ∪ {R}) := by
      ext s
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
      omega
    have hdisj₁ : Disjoint (Finset.range m₀) (Finset.Ico m₀ R ∪ {R}) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_singleton] at hs1 hs2
      omega
    have hdisj₂ : Disjoint (Finset.Ico m₀ R) {R} := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_Ico, Finset.mem_singleton] at hs1 hs2
      omega
    have hsum_sub :
        (∑ s ∈ Finset.range (R + 1),
          ((Fintype.card ι : ℝ) * γ ^ s) •
            ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
              (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s)) - G_steady).PosSemidef := by
      rw [hsplit, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂,
        show (∑ s ∈ Finset.range m₀,
            ((Fintype.card ι : ℝ) * γ ^ s) •
              ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
                (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))) +
          ((∑ s ∈ Finset.Ico m₀ R,
            ((Fintype.card ι : ℝ) * γ ^ s) •
              ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
                (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))) +
            ∑ s ∈ ({R} : Finset ℕ),
              ((Fintype.card ι : ℝ) * γ ^ s) •
                ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
                  (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))) - G_steady =
          (∑ s ∈ Finset.range m₀,
            ((Fintype.card ι : ℝ) * γ ^ s) •
              ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
                (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))) +
          (∑ s ∈ ({R} : Finset ℕ),
            ((Fintype.card ι : ℝ) * γ ^ s) •
              ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
                (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))) +
          ((∑ s ∈ Finset.Ico m₀ R,
            ((Fintype.card ι : ℝ) * γ ^ s) •
              ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
                (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))) - G_steady) by abel]
      refine ((Matrix.posSemidef_sum _ fun s _ ↦ hterm_psd s).add
        (Matrix.posSemidef_sum _ fun s _ ↦ hterm_psd s)).add ?_
      rw [show R = m₀ + K from rfl, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hG_eq : G_steady =
          ∑ u ∈ Finset.range K,
            c_steady • ∑ j : ι,
              (((A⁻¹) ^ (m₀ + u))ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ (m₀ + u))) := by
        dsimp only [G_steady, collectiveObsGramian]
        rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        refine congrArg (c_steady • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [add_comm m₀ u, pow_add, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hG_eq, ← Finset.sum_sub_distrib]
      refine Matrix.posSemidef_sum (Finset.range K) fun u hu ↦ ?_
      rw [Finset.smul_sum (s := Finset.univ), Finset.smul_sum (s := Finset.univ),
        ← Finset.sum_sub_distrib]
      refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
      rw [smul_smul, ← sub_smul]
      have hγ_pow : γ ^ R ≤ γ ^ (m₀ + u) :=
        pow_le_pow_of_le_one hγ_pos.le hγ_le_one (by have := Finset.mem_range.mp hu; omega)
      have hcoef : c_steady ≤ (Fintype.card ι : ℝ) * γ ^ (m₀ + u) *
          (P_c ^ (c * (m₀ + u + 1))) i j := by
        dsimp only [c_steady]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hγ_pow (Nat.cast_nonneg _))
          (hπ_min_le u (by have := Finset.mem_range.mp hu; omega) i j)
          hπ_min_pos.le
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ_pos.le _))
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial ((A⁻¹) ^ (m₀ + u)),
        ← Matrix.conjTranspose_eq_transpose_of_trivial (C j)]
      exact (((hV j).posSemidef.conjTranspose_mul_mul_same (C j)).conjTranspose_mul_mul_same
        ((A⁻¹) ^ (m₀ + u))).smul (sub_nonneg.mpr hcoef)
    rw [show icfPostInfo A W P_c hθ J c C V Ω₀ (t + R) i - G_steady =
      (icfPostInfo A W P_c hθ J c C V Ω₀ (t + R) i -
        ∑ s ∈ Finset.range (R + 1),
          ((Fintype.card ι : ℝ) * γ ^ s) •
            ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
              (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s))) +
      (∑ s ∈ Finset.range (R + 1),
        ((Fintype.card ι : ℝ) * γ ^ s) •
          ∑ j : ι, (P_c ^ (c * (s + 1))) i j •
            (((A⁻¹) ^ s)ᵀ * ((C j)ᵀ * V j * C j) * ((A⁻¹) ^ s)) - G_steady) by abel]
    exact hiter.add hsum_sub
  obtain ⟨α_G, hα_G_pos, hα_G⟩ := exists_pos_smul_one_le_of_posDef hG_steady_pd
  have hex_init : ∀ p : Fin (R + 1) × ι,
      ∃ α : ℝ, 0 < α ∧ (icfPostInfo A W P_c hθ J c C V Ω₀ p.1.val p.2 -
        α • (1 : Matrix n n ℝ)).PosSemidef := fun p ↦
    exists_pos_smul_one_le_of_posDef
      (posDef_icfPostInfo A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀ p.1.val p.2)
  choose α_init_fn hα_init_pos hα_init_le using hex_init
  let α_init : ℝ :=
    (Finset.univ : Finset (Fin (R + 1) × ι)).inf' Finset.univ_nonempty α_init_fn
  let ε_under : ℝ := min α_G α_init
  have hε_under_pos : 0 < ε_under :=
    lt_min hα_G_pos ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hα_init_pos p)
  let Ω_under : Matrix n n ℝ := ε_under • (1 : Matrix n n ℝ)
  have hunder_pd : Ω_under.PosDef := Matrix.PosDef.one.smul hε_under_pos
  have hpost_lower : ∀ t : ℕ, ∀ i : ι,
      (icfPostInfo A W P_c hθ J c C V Ω₀ t i - Ω_under).PosSemidef := by
    intro t i
    by_cases ht : t < R + 1
    · let p : Fin (R + 1) × ι := (⟨t, ht⟩, i)
      have hle : ε_under ≤ α_init_fn p :=
        le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ p))
      rw [show icfPostInfo A W P_c hθ J c C V Ω₀ t i - Ω_under =
        (icfPostInfo A W P_c hθ J c C V Ω₀ t i - α_init_fn p • (1 : Matrix n n ℝ)) +
        (α_init_fn p - ε_under) • (1 : Matrix n n ℝ) by
        dsimp only [Ω_under]; rw [sub_smul]; abel]
      exact (hα_init_le p).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hle))
    · have hle : ε_under ≤ α_G := min_le_left _ _
      have h1 := hpost_ge_steady (t - R) i
      rw [Nat.sub_add_cancel (by omega)] at h1
      rw [show icfPostInfo A W P_c hθ J c C V Ω₀ t i - Ω_under =
        (icfPostInfo A W P_c hθ J c C V Ω₀ t i - G_steady) +
        (G_steady - α_G • (1 : Matrix n n ℝ)) +
        (α_G - ε_under) • (1 : Matrix n n ℝ) by
        dsimp only [Ω_under]; rw [sub_smul]; abel]
      exact (h1.add hα_G).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hle))
  let G_prior_steady : Matrix n n ℝ := γ • ((A⁻¹)ᵀ * Ω_under * A⁻¹)
  have hG_prior_pd : G_prior_steady.PosDef := by
    dsimp only [G_prior_steady]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A⁻¹]
    exact (hunder_pd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hAinv_unit)).smul hγ_pos
  obtain ⟨α_Gp, hα_Gp_pos, hα_Gp⟩ := exists_pos_smul_one_le_of_posDef hG_prior_pd
  have hex_p0 : ∀ i : ι, ∃ α : ℝ, 0 < α ∧ (Ω₀ i - α • (1 : Matrix n n ℝ)).PosSemidef :=
    fun i ↦ exists_pos_smul_one_le_of_posDef (hΩ₀ i)
  choose α_p0_fn hα_p0_pos hα_p0_le using hex_p0
  let α_prior_init : ℝ :=
    (Finset.univ : Finset ι).inf' Finset.univ_nonempty α_p0_fn
  let ε_under_plus : ℝ := min α_Gp α_prior_init
  have hε_under_plus_pos : 0 < ε_under_plus :=
    lt_min hα_Gp_pos ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hα_p0_pos i)
  let Ω_under_plus : Matrix n n ℝ := ε_under_plus • (1 : Matrix n n ℝ)
  have hunder_plus_pd : Ω_under_plus.PosDef := Matrix.PosDef.one.smul hε_under_plus_pos
  have hprior_lower : ∀ t : ℕ, ∀ i : ι,
      (icfPriorInfo A W P_c hθ J c C V Ω₀ t i - Ω_under_plus).PosSemidef := by
    intro t i
    cases t with
    | zero =>
      rw [icfPriorInfo_zero]
      have hle : ε_under_plus ≤ α_p0_fn i :=
        le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
      rw [show Ω₀ i - Ω_under_plus =
        (Ω₀ i - α_p0_fn i • (1 : Matrix n n ℝ)) +
        (α_p0_fn i - ε_under_plus) • (1 : Matrix n n ℝ) by
        dsimp only [Ω_under_plus]; rw [sub_smul]; abel]
      exact (hα_p0_le i).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hle))
    | succ t =>
      have hle : ε_under_plus ≤ α_Gp := min_le_left _ _
      have h1 := hstep t i
      have h2 : (γ • ((A⁻¹)ᵀ * icfPostInfo A W P_c hθ J c C V Ω₀ t i * A⁻¹) -
          G_prior_steady).PosSemidef := by
        dsimp only [G_prior_steady]
        rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
          ← Matrix.conjTranspose_eq_transpose_of_trivial A⁻¹]
        exact ((hpost_lower t i).conjTranspose_mul_mul_same A⁻¹).smul hγ_pos.le
      rw [show icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i - Ω_under_plus =
        (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i -
          γ • ((A⁻¹)ᵀ * icfPostInfo A W P_c hθ J c C V Ω₀ t i * A⁻¹)) +
        (γ • ((A⁻¹)ᵀ * icfPostInfo A W P_c hθ J c C V Ω₀ t i * A⁻¹) - G_prior_steady) +
        (G_prior_steady - α_Gp • (1 : Matrix n n ℝ)) +
        (α_Gp - ε_under_plus) • (1 : Matrix n n ℝ) by
        dsimp only [Ω_under_plus]; rw [sub_smul]; abel]
      exact ((h1.add h2).add hα_Gp).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hle))
  exact ⟨Ω_under, Ω_bar, Ω_under_plus, Ω_bar_plus, hunder_pd, hbar_pd, hunder_plus_pd,
    hbar_plus_pd, fun t i ↦ ⟨hpost_lower t i, hpost_upper t i⟩,
    fun t i ↦ ⟨hprior_lower t i, hprior_upper t i⟩⟩

end InformationMatrixBoundedness

end Papers.arxiv_2112_08121
