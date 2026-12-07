module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Shuyu Zhan, Melanie N.
   Zeilinger, Glen Chou, "VISION-SLS: Safe Perception-Based Control from Learned Visual
   Representations via System Level Synthesis", arXiv:2604.24894 (v1),
   https://arxiv.org/abs/2604.24894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Optimization.Control.Riccati.Basic

import Mathlib.Tactic.Ring

/-!
# Core Definitions for VISION-SLS

Canonical block-matrix operations, discrete-time linear time-varying (LTV) and nonlinear
partially-observed systems, output-feedback System Level Synthesis (SLS) response parameterizations,
robust polytopic constraint tightenings, and LQG/observability objectives for `arXiv:2604.24894v1`.

## Main declarations

- `blkGet`, `blkOf`, `vecGet`, `vecOf`: block-matrix and stacked-vector extraction/assembly on
  `Fin m × α`.
- `IsBlockLowerTri`, `IsStrictBlockLowerTri`: block lower triangularity and strict causality.
- `unitLinfBall`, `linfNormLe`, `rowL1Norm`, `PolytopicSafeSet`, `inSafeSet`: disturbance sets,
  norms, and polytopic safety constraints (`eq:constraints`).
- `LTVSystemData`, `stateShiftA`, `stateTransitionOp`, `inputShiftOp`, `obsShiftOp`,
  `procNoiseScaleOp`, `measNoiseScaleOp`, `IsStackedLTVTrajectory`: stacked one-step
  measurement-delayed LTV dynamics (`eq:ltv`, `eq:stacked_LTV`).
- `SLSResponse`, `IsCausalSLSResponse`, `SatisfiesSLPConstraints`, `recoverControllerGain`:
  output-feedback System Level Parameterization (`eq:closed_loop_phi`, `eq:slp_convex`).
- `linearTightenedConstraintSatisfied`: linear robust constraint
  tightening (`eq:robust_constraint`).
- `NonlinearControlSystem`, `CalibratedNoise`, `IsNominalTrajectory`, `LinearizationErrorBound`,
  `PerceptionErrorBound`, `nonlinearTightenedSafeSatisfied`, `nonlinearTightenedTubeSatisfied`:
  nonlinear error dynamics, assumptions (`ass:calibrated_uncertainty`, `ass:lin_error`,
  `assum:bounded_perception_error`), and nonlinear tube tightenings
  (`eq:nonlin_constraint_tight`, `eq:nonlin_constraint_tight_tau`).
- `lqgObjectiveCost`, `nonlinearObservabilityMap`, `calibrationPolynomialLoss`: quadratic LQG
  objective (`eq:lqg`), observability map (`eq:observability`), and polynomial error-bound
  calibration cost (`eq:optimal_polynomial`).

## Source correspondence

- `main_arxiv.tex`, Section II (`Notation`, L309–312), Section III
  (`eq:system`, `ass:calibrated_uncertainty`, `eq:constraints`, L316–352), Section IV
  (`eq:ltv`–`eq:lqg`, `prop:slp`, `prop:linear_robust_constraint_satisfaction`, L367–492),
  Section V (`eq:reduced_obs_map`–`eq:optimal_polynomial`, `ass:lin_error`,
  `assum:bounded_perception_error`, `prop:robust_constraint_nonlinear`, L506–786), Section VI
  (`sec:method_scp`, L804–888).
-/

namespace Papers.arxiv_2604_24894

open Matrix BigOperators

@[expose] public section

section BlockMatrices

variable {m n p : ℕ} {α β γ : Type*}

/-- Extract the `(k, j)` block of a block-indexed matrix on `(Fin m × α) × (Fin n × β)`. -/
def blkGet (M : Matrix (Fin m × α) (Fin n × β) ℝ) (k : Fin m) (j : Fin n) : Matrix α β ℝ :=
  Matrix.of fun a b ↦ M (k, a) (j, b)

/-- Assemble a block-indexed matrix from a family of `(k, j)` blocks. -/
def blkOf (B : Fin m → Fin n → Matrix α β ℝ) : Matrix (Fin m × α) (Fin n × β) ℝ :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Extract the `k`-th subvector of a stacked vector on `Fin m × α`. -/
def vecGet (v : Fin m × α → ℝ) (k : Fin m) : α → ℝ :=
  fun a ↦ v (k, a)

/-- Assemble a stacked vector on `Fin m × α` from a family of `k`-th subvectors. -/
def vecOf (x : Fin m → α → ℝ) : Fin m × α → ℝ :=
  fun p ↦ x p.1 p.2

@[simp, grind =]
lemma blkGet_apply (M : Matrix (Fin m × α) (Fin n × β) ℝ) (k : Fin m) (j : Fin n)
    (a : α) (b : β) : blkGet M k j a b = M (k, a) (j, b) := rfl

@[simp, grind =]
lemma blkOf_apply (B : Fin m → Fin n → Matrix α β ℝ) (k : Fin m) (a : α) (j : Fin n) (b : β) :
    blkOf B (k, a) (j, b) = B k j a b := rfl

@[simp]
lemma blkGet_blkOf (B : Fin m → Fin n → Matrix α β ℝ) (k : Fin m) (j : Fin n) :
    blkGet (blkOf B) k j = B k j := by
  ext a b; rfl

@[simp]
lemma blkOf_blkGet (M : Matrix (Fin m × α) (Fin n × β) ℝ) :
    blkOf (blkGet M) = M := by
  ext ⟨k, a⟩ ⟨j, b⟩; rfl

theorem blkMatrix_ext {M N : Matrix (Fin m × α) (Fin n × β) ℝ}
    (h : ∀ k j, blkGet M k j = blkGet N k j) : M = N := by
  rw [← blkOf_blkGet M, ← blkOf_blkGet N, funext fun k ↦ funext fun j ↦ h k j]

@[simp, grind =]
lemma vecGet_apply (v : Fin m × α → ℝ) (k : Fin m) (a : α) : vecGet v k a = v (k, a) := rfl

@[simp, grind =]
lemma vecOf_apply (x : Fin m → α → ℝ) (k : Fin m) (a : α) : vecOf x (k, a) = x k a := rfl

@[simp]
lemma vecGet_vecOf (x : Fin m → α → ℝ) (k : Fin m) : vecGet (vecOf x) k = x k := rfl

@[simp]
lemma vecOf_vecGet (v : Fin m × α → ℝ) : vecOf (vecGet v) = v := by
  ext ⟨k, a⟩; rfl

theorem blkVec_ext {u v : Fin m × α → ℝ} (h : ∀ k, vecGet u k = vecGet v k) : u = v := by
  rw [← vecOf_vecGet u, ← vecOf_vecGet v, funext h]

@[simp]
lemma blkGet_zero (k : Fin m) (j : Fin n) :
    blkGet (0 : Matrix (Fin m × α) (Fin n × β) ℝ) k j = 0 := rfl

@[simp]
lemma blkGet_one [DecidableEq α] (k j : Fin m) :
    blkGet (1 : Matrix (Fin m × α) (Fin m × α) ℝ) k j = if k = j then 1 else 0 := by
  ext a b
  simp only [blkGet_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hkj : k = j
  · subst hkj; simp; rfl
  · simp [hkj]

@[simp]
lemma blkGet_add (M N : Matrix (Fin m × α) (Fin n × β) ℝ) (k : Fin m) (j : Fin n) :
    blkGet (M + N) k j = blkGet M k j + blkGet N k j := rfl

@[simp]
lemma blkGet_sub (M N : Matrix (Fin m × α) (Fin n × β) ℝ) (k : Fin m) (j : Fin n) :
    blkGet (M - N) k j = blkGet M k j - blkGet N k j := rfl

@[simp]
lemma blkGet_neg (M : Matrix (Fin m × α) (Fin n × β) ℝ) (k : Fin m) (j : Fin n) :
    blkGet (-M) k j = -blkGet M k j := rfl

@[simp]
lemma blkGet_transpose (M : Matrix (Fin m × α) (Fin n × β) ℝ) (k : Fin n) (j : Fin m) :
    blkGet Mᵀ k j = (blkGet M j k)ᵀ := rfl

@[simp]
lemma blkGet_mul [Fintype β]
    (M : Matrix (Fin m × α) (Fin n × β) ℝ) (N : Matrix (Fin n × β) (Fin p × γ) ℝ)
    (k : Fin m) (j : Fin p) :
    blkGet (M * N) k j = ∑ r : Fin n, blkGet M k r * blkGet N r j := by
  ext a c
  simp only [blkGet_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

@[simp]
lemma vecGet_zero (k : Fin m) : vecGet (0 : Fin m × α → ℝ) k = 0 := rfl

@[simp]
lemma vecGet_add (u v : Fin m × α → ℝ) (k : Fin m) :
    vecGet (u + v) k = vecGet u k + vecGet v k := rfl

@[simp]
lemma vecGet_sub (u v : Fin m × α → ℝ) (k : Fin m) :
    vecGet (u - v) k = vecGet u k - vecGet v k := rfl

@[simp]
lemma vecGet_mulVec [Fintype β]
    (M : Matrix (Fin m × α) (Fin n × β) ℝ) (v : Fin n × β → ℝ) (k : Fin m) :
    vecGet (M *ᵥ v) k = ∑ j : Fin n, blkGet M k j *ᵥ vecGet v j := by
  ext a
  simp only [vecGet_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blkGet_apply,
    Finset.sum_apply]

/-- A block matrix is block lower triangular if all blocks strictly above the diagonal vanish. -/
def IsBlockLowerTri (M : Matrix (Fin m × α) (Fin n × β) ℝ) : Prop :=
  ∀ k j, k.1 < j.1 → blkGet M k j = 0

/-- A block matrix is strictly block lower triangular if all blocks on or above the diagonal
vanish (representing one-step causal delay). -/
def IsStrictBlockLowerTri (M : Matrix (Fin m × α) (Fin n × β) ℝ) : Prop :=
  ∀ k j, k.1 ≤ j.1 → blkGet M k j = 0

theorem isBlockLowerTri_def (M : Matrix (Fin m × α) (Fin n × β) ℝ) :
    IsBlockLowerTri M = ∀ k j, k.1 < j.1 → blkGet M k j = 0 := rfl

theorem isStrictBlockLowerTri_def (M : Matrix (Fin m × α) (Fin n × β) ℝ) :
    IsStrictBlockLowerTri M = ∀ k j, k.1 ≤ j.1 → blkGet M k j = 0 := rfl

lemma IsStrictBlockLowerTri.isBlockLowerTri {M : Matrix (Fin m × α) (Fin n × β) ℝ}
    (h : IsStrictBlockLowerTri M) : IsBlockLowerTri M :=
  fun k j hkj ↦ h k j (Nat.le_of_lt hkj)

lemma isBlockLowerTri_zero : IsBlockLowerTri (0 : Matrix (Fin m × α) (Fin n × β) ℝ) :=
  fun _ _ _ ↦ rfl

lemma isStrictBlockLowerTri_zero :
    IsStrictBlockLowerTri (0 : Matrix (Fin m × α) (Fin n × β) ℝ) :=
  fun _ _ _ ↦ rfl

lemma isBlockLowerTri_one [DecidableEq α] :
    IsBlockLowerTri (1 : Matrix (Fin m × α) (Fin m × α) ℝ) := by
  intro k j hkj
  rw [blkGet_one]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hkj)

lemma IsBlockLowerTri.add {M N : Matrix (Fin m × α) (Fin n × β) ℝ}
    (hM : IsBlockLowerTri M) (hN : IsBlockLowerTri N) : IsBlockLowerTri (M + N) := by
  intro k j hkj; simp [hM k j hkj, hN k j hkj]

lemma IsBlockLowerTri.sub {M N : Matrix (Fin m × α) (Fin n × β) ℝ}
    (hM : IsBlockLowerTri M) (hN : IsBlockLowerTri N) : IsBlockLowerTri (M - N) := by
  intro k j hkj; simp [hM k j hkj, hN k j hkj]

lemma IsBlockLowerTri.neg {M : Matrix (Fin m × α) (Fin n × β) ℝ}
    (hM : IsBlockLowerTri M) : IsBlockLowerTri (-M) := by
  intro k j hkj; simp [hM k j hkj]

lemma IsStrictBlockLowerTri.add {M N : Matrix (Fin m × α) (Fin n × β) ℝ}
    (hM : IsStrictBlockLowerTri M) (hN : IsStrictBlockLowerTri N) :
    IsStrictBlockLowerTri (M + N) := by
  intro k j hkj; simp [hM k j hkj, hN k j hkj]

lemma IsStrictBlockLowerTri.sub {M N : Matrix (Fin m × α) (Fin n × β) ℝ}
    (hM : IsStrictBlockLowerTri M) (hN : IsStrictBlockLowerTri N) :
    IsStrictBlockLowerTri (M - N) := by
  intro k j hkj; simp [hM k j hkj, hN k j hkj]

lemma IsStrictBlockLowerTri.neg {M : Matrix (Fin m × α) (Fin n × β) ℝ}
    (hM : IsStrictBlockLowerTri M) : IsStrictBlockLowerTri (-M) := by
  intro k j hkj; simp [hM k j hkj]

lemma IsBlockLowerTri.mul [Fintype β]
    {M : Matrix (Fin m × α) (Fin n × β) ℝ} {N : Matrix (Fin n × β) (Fin p × γ) ℝ}
    (hM : IsBlockLowerTri M) (hN : IsBlockLowerTri N) : IsBlockLowerTri (M * N) := by
  intro k j hkj
  rw [blkGet_mul]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hkr : k.1 < r.1
  · rw [hM k r hkr, Matrix.zero_mul]
  · have hrj : r.1 < j.1 := by omega
    rw [hN r j hrj, Matrix.mul_zero]

lemma IsStrictBlockLowerTri.mul_isBlockLowerTri [Fintype β]
    {M : Matrix (Fin m × α) (Fin n × β) ℝ} {N : Matrix (Fin n × β) (Fin p × γ) ℝ}
    (hM : IsStrictBlockLowerTri M) (hN : IsBlockLowerTri N) : IsStrictBlockLowerTri (M * N) := by
  intro k j hkj
  rw [blkGet_mul]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hkr : k.1 ≤ r.1
  · rw [hM k r hkr, Matrix.zero_mul]
  · have hrj : r.1 < j.1 := by omega
    rw [hN r j hrj, Matrix.mul_zero]

lemma IsBlockLowerTri.mul_isStrictBlockLowerTri [Fintype β]
    {M : Matrix (Fin m × α) (Fin n × β) ℝ} {N : Matrix (Fin n × β) (Fin p × γ) ℝ}
    (hM : IsBlockLowerTri M) (hN : IsStrictBlockLowerTri N) : IsStrictBlockLowerTri (M * N) := by
  intro k j hkj
  rw [blkGet_mul]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hkr : k.1 < r.1
  · rw [hM k r hkr, Matrix.zero_mul]
  · have hrj : r.1 ≤ j.1 := by omega
    rw [hN r j hrj, Matrix.mul_zero]

end BlockMatrices

section NormsAndConstraints

/-- Unit $\ell_\infty$ ball $\mathcal{B}^n := \{z \in \mathbb{R}^n : \|z\|_\infty \le 1\}$. -/
def unitLinfBall (α : Type*) : Set (α → ℝ) :=
  {z | ∀ i, |z i| ≤ 1}

@[simp, grind =]
lemma mem_unitLinfBall_iff {α : Type*} (z : α → ℝ) :
    z ∈ unitLinfBall α ↔ ∀ i, |z i| ≤ 1 := Iff.rfl

/-- Coordinatewise $\ell_\infty$ norm bound $|v_i| \le \tau$ for all coordinates $i$. -/
def linfNormLe {α : Type*} (v : α → ℝ) (τ : ℝ) : Prop :=
  ∀ i, |v i| ≤ τ

@[simp, grind =]
lemma linfNormLe_iff {α : Type*} (v : α → ℝ) (τ : ℝ) :
    linfNormLe v τ ↔ ∀ i, |v i| ≤ τ := Iff.rfl

lemma linfNormLe_one_iff_mem_unitLinfBall {α : Type*} (v : α → ℝ) :
    linfNormLe v 1 ↔ v ∈ unitLinfBall α := Iff.rfl

/-- $\ell_1$ norm $\|v\|_1 = \sum_i |v_i|$ of a finite-dimensional real vector. -/
def rowL1Norm {α : Type*} [Fintype α] (v : α → ℝ) : ℝ :=
  ∑ i, |v i|

theorem rowL1Norm_def {α : Type*} [Fintype α] (v : α → ℝ) :
    rowL1Norm v = ∑ i, |v i| := rfl

lemma rowL1Norm_nonneg {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ rowL1Norm v :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)

/-- Polytopic safe set $\mathcal{S} = \{(x,u) \in \mathbb{R}^{n_x + n_u} \mid
c_i^\top (x, u) + b_i \le 0,\; i \in n_c\}$ (`eq:constraints`). -/
@[ext]
structure PolytopicSafeSet (nx nu nc : Type*) where
  /-- State-component rows $c_{i,\mathrm{x}}^\top$ of the linear constraints. -/
  cx : nc → nx → ℝ
  /-- Input-component rows $c_{i,\mathrm{u}}^\top$ of the linear constraints. -/
  cu : nc → nu → ℝ
  /-- Affine offset thresholds $b_i$. -/
  b : nc → ℝ

/-- Membership $(x, u) \in \mathcal{S}$ in a polytopic safe set (`eq:constraints`). -/
def inSafeSet {nx nu nc : Type*} [Fintype nx] [Fintype nu]
    (S : PolytopicSafeSet nx nu nc) (x : nx → ℝ) (u : nu → ℝ) : Prop :=
  ∀ i : nc, (∑ a, S.cx i a * x a) + (∑ a, S.cu i a * u a) + S.b i ≤ 0

theorem inSafeSet_def {nx nu nc : Type*} [Fintype nx] [Fintype nu]
    (S : PolytopicSafeSet nx nu nc) (x : nx → ℝ) (u : nu → ℝ) :
    inSafeSet S x u = ∀ i : nc, (∑ a, S.cx i a * x a) + (∑ a, S.cu i a * u a) + S.b i ≤ 0 := rfl

end NormsAndConstraints

section LTVAndSLP

/-- One-step measurement-delayed linear time-varying (LTV) system over horizon $T$ (`eq:ltv`). -/
@[ext]
structure LTVSystemData (T : ℕ) (nx nu ny : Type*) where
  /-- State transition matrices $A_k$ for $k = 0, \dots, T-1$. -/
  A : Fin T → Matrix nx nx ℝ
  /-- Control input matrices $B_k$ for $k = 0, \dots, T-1$. -/
  B : Fin T → Matrix nx nu ℝ
  /-- Delayed observation matrices $C_k$ for $k = 0, \dots, T-1$. -/
  C : Fin T → Matrix ny nx ℝ
  /-- Initial-state disturbance scaling matrix $\Xi$. -/
  Ξ : Matrix nx nx ℝ
  /-- Process disturbance scaling matrices $E_k$ for $k = 0, \dots, T-1$. -/
  E : Fin T → Matrix nx nx ℝ
  /-- Measurement disturbance scaling matrices $F_k$ for $k = 0, \dots, T-1$. -/
  F : Fin T → Matrix ny ny ℝ

variable {T : ℕ} {nx nu ny : Type*}

/-- Block-diagonal operator $\mathrm{blkdiag}(D_0, \dots, D_{m-1})$. -/
def blkDiagOp {m : ℕ} {α β : Type*} (D : Fin m → Matrix α β ℝ) :
    Matrix (Fin m × α) (Fin m × β) ℝ :=
  blkOf fun k j ↦ if k = j then D k else 0

@[simp]
lemma blkGet_blkDiagOp {m : ℕ} {α β : Type*} (D : Fin m → Matrix α β ℝ) (k j : Fin m) :
    blkGet (blkDiagOp D) k j = if k = j then D k else 0 :=
  blkGet_blkOf _ k j

lemma blkGet_blkDiagOp_self {m : ℕ} {α β : Type*} (D : Fin m → Matrix α β ℝ) (k : Fin m) :
    blkGet (blkDiagOp D) k k = D k := by
  simp

/-- Stacked state propagation operator $\mathbf{Z}\mathbf{A}$ placing $A_j$ on the
$(j+1, j)$ subdiagonal (`eq:stacked_LTV`). -/
def stateShiftA (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ :=
  blkOf fun k j ↦ if hj : k.1 = j.1 + 1 then sys.A ⟨j.1, by omega⟩ else 0

/-- Stacked state transition operator $\mathbf{M} := \mathbf{I} - \mathbf{Z}\mathbf{A}$. -/
def stateTransitionOp [DecidableEq nx] (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ :=
  1 - stateShiftA sys

theorem stateTransitionOp_def [DecidableEq nx] (sys : LTVSystemData T nx nu ny) :
    stateTransitionOp sys = 1 - stateShiftA sys := rfl

/-- Stacked control input shift operator $\mathbf{Z}\mathbf{B}$ placing $B_j$ on the
$(j+1, j)$ subdiagonal (`eq:stacked_LTV`). -/
def inputShiftOp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin (T + 1) × nx) (Fin T × nu) ℝ :=
  blkOf fun k j ↦ if k.1 = j.1 + 1 then sys.B j else 0

/-- Stacked delayed observation operator $\mathbf{Z}\mathbf{C}$ placing $C_k$ at block
$(k, k)$ for $k < T$ and $0$ in the final column $T$ (`eq:stacked_LTV`). -/
def obsShiftOp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin T × ny) (Fin (T + 1) × nx) ℝ :=
  blkOf fun k j ↦ if k.1 = j.1 then sys.C k else 0

/-- Stacked process disturbance scaling
$\mathbf{E} = \mathrm{blkdiag}(\Xi, E_0, \dots, E_{T-1})$. -/
def procNoiseScaleOp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ :=
  blkDiagOp fun k : Fin (T + 1) ↦
    Fin.cases sys.Ξ (fun j ↦ sys.E j) k

/-- Stacked measurement disturbance scaling $\mathbf{F} = \mathrm{blkdiag}(F_0, \dots, F_{T-1})$. -/
def measNoiseScaleOp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin T × ny) (Fin T × ny) ℝ :=
  blkDiagOp sys.F

@[simp]
lemma blkGet_stateShiftA (sys : LTVSystemData T nx nu ny) (k j : Fin (T + 1)) :
    blkGet (stateShiftA sys) k j =
      if hj : k.1 = j.1 + 1 then sys.A ⟨j.1, by omega⟩ else 0 :=
  blkGet_blkOf _ k j

@[simp]
lemma blkGet_stateTransitionOp [DecidableEq nx] (sys : LTVSystemData T nx nu ny)
    (k j : Fin (T + 1)) :
    blkGet (stateTransitionOp sys) k j =
      (if k = j then 1 else 0) -
        (if hj : k.1 = j.1 + 1 then sys.A ⟨j.1, by omega⟩ else 0) := by
  simp [stateTransitionOp]

@[simp]
lemma blkGet_inputShiftOp (sys : LTVSystemData T nx nu ny)
    (k : Fin (T + 1)) (j : Fin T) :
    blkGet (inputShiftOp sys) k j =
      if k.1 = j.1 + 1 then sys.B j else 0 :=
  blkGet_blkOf _ k j

@[simp]
lemma blkGet_obsShiftOp (sys : LTVSystemData T nx nu ny)
    (k : Fin T) (j : Fin (T + 1)) :
    blkGet (obsShiftOp sys) k j =
      if k.1 = j.1 then sys.C k else 0 :=
  blkGet_blkOf _ k j

lemma blkGet_procNoiseScaleOp_zero (sys : LTVSystemData T nx nu ny) :
    blkGet (procNoiseScaleOp sys) 0 0 = sys.Ξ := by
  simp [procNoiseScaleOp]

lemma blkGet_procNoiseScaleOp_succ (sys : LTVSystemData T nx nu ny) (j : Fin T) :
    blkGet (procNoiseScaleOp sys) j.succ j.succ = sys.E j := by
  simp [procNoiseScaleOp]

lemma blkGet_measNoiseScaleOp_self (sys : LTVSystemData T nx nu ny) (j : Fin T) :
    blkGet (measNoiseScaleOp sys) j j = sys.F j := by
  simp [measNoiseScaleOp]

lemma isBlockLowerTri_stateTransitionOp [DecidableEq nx]
    (sys : LTVSystemData T nx nu ny) :
    IsBlockLowerTri (stateTransitionOp sys) := by
  intro k j hkj
  rw [blkGet_stateTransitionOp,
    ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hkj)),
    dite_eq_right_iff.mpr (fun h ↦ by omega), sub_self]

lemma isStrictBlockLowerTri_inputShiftOp
    (sys : LTVSystemData T nx nu ny) :
    IsStrictBlockLowerTri (inputShiftOp sys) := by
  intro k j hkj
  rw [blkGet_inputShiftOp]
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

lemma isBlockLowerTri_obsShiftOp
    (sys : LTVSystemData T nx nu ny) :
    IsBlockLowerTri (obsShiftOp sys) := by
  intro k j hkj
  rw [blkGet_obsShiftOp]
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Stacked error LTV dynamics (`eq:stacked_LTV`). -/
def IsStackedLTVTrajectory [Fintype nx] [Fintype nu] [Fintype ny]
    (sys : LTVSystemData T nx nu ny)
    (Δx : Fin (T + 1) × nx → ℝ) (Δu : Fin T × nu → ℝ) (Δy : Fin T × ny → ℝ)
    (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ) : Prop :=
  Δx = stateShiftA sys *ᵥ Δx + inputShiftOp sys *ᵥ Δu + procNoiseScaleOp sys *ᵥ w ∧
    Δy = obsShiftOp sys *ᵥ Δx + measNoiseScaleOp sys *ᵥ e

theorem isStackedLTVTrajectory_def [Fintype nx] [Fintype nu] [Fintype ny]
    (sys : LTVSystemData T nx nu ny)
    (Δx : Fin (T + 1) × nx → ℝ) (Δu : Fin T × nu → ℝ) (Δy : Fin T × ny → ℝ)
    (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ) :
    IsStackedLTVTrajectory sys Δx Δu Δy w e =
      (Δx = stateShiftA sys *ᵥ Δx + inputShiftOp sys *ᵥ Δu + procNoiseScaleOp sys *ᵥ w ∧
        Δy = obsShiftOp sys *ᵥ Δx + measNoiseScaleOp sys *ᵥ e) := rfl

/-- Output-feedback SLS closed-loop response maps $\mathbf{\Phi} =
\begin{bmatrix} \mathbf{\Phi}^{\mathrm{xw}} & \mathbf{\Phi}^{\mathrm{xe}} \\
\mathbf{\Phi}^{\mathrm{uw}} & \mathbf{\Phi}^{\mathrm{ue}} \end{bmatrix}$ (`eq:closed_loop_phi`). -/
@[ext]
structure SLSResponse (T : ℕ) (nx nu ny : Type*) where
  /-- Process-to-state response $\mathbf{\Phi}^{\mathrm{xw}}$. -/
  Φxw : Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ
  /-- Measurement-to-state response $\mathbf{\Phi}^{\mathrm{xe}}$. -/
  Φxe : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ
  /-- Process-to-input response $\mathbf{\Phi}^{\mathrm{uw}}$. -/
  Φuw : Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ
  /-- Measurement-to-input response $\mathbf{\Phi}^{\mathrm{ue}}$. -/
  Φue : Matrix (Fin T × nu) (Fin T × ny) ℝ

/-- Causality of an output-feedback SLS response under one-step measurement delay:
$\mathbf{\Phi}^{\mathrm{xw}}, \mathbf{\Phi}^{\mathrm{uw}}$ are block lower triangular, while
$\mathbf{\Phi}^{\mathrm{xe}}, \mathbf{\Phi}^{\mathrm{ue}}$ are strictly block lower triangular. -/
def IsCausalSLSResponse (Φ : SLSResponse T nx nu ny) : Prop :=
  IsBlockLowerTri Φ.Φxw ∧ IsBlockLowerTri Φ.Φuw ∧
    IsStrictBlockLowerTri Φ.Φxe ∧ IsStrictBlockLowerTri Φ.Φue

/-- The affine System Level Parameterization (SLP) feasibility equations (`eq:slp_convex`). -/
def SatisfiesSLPConstraints [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (sys : LTVSystemData T nx nu ny) (Φ : SLSResponse T nx nu ny) : Prop :=
  stateTransitionOp sys * Φ.Φxw - inputShiftOp sys * Φ.Φuw = 1 ∧
    stateTransitionOp sys * Φ.Φxe - inputShiftOp sys * Φ.Φue = 0 ∧
    Φ.Φxw * stateTransitionOp sys - Φ.Φxe * obsShiftOp sys = 1 ∧
    Φ.Φuw * stateTransitionOp sys - Φ.Φue * obsShiftOp sys = 0

/-- Output-feedback controller gain recovery $\mathbf{K} = \mathbf{\Phi}^{\mathrm{ue}} -
\mathbf{\Phi}^{\mathrm{uw}} (\mathbf{\Phi}^{\mathrm{xw}})^{-1} \mathbf{\Phi}^{\mathrm{xe}}$
(`prop:slp`, L433). -/
noncomputable def recoverControllerGain [Fintype nx] [DecidableEq nx]
    (Φ : SLSResponse T nx nu ny) : Matrix (Fin T × nu) (Fin T × ny) ℝ :=
  Φ.Φue - Φ.Φuw * Φ.Φxw⁻¹ * Φ.Φxe

theorem recoverControllerGain_def [Fintype nx] [DecidableEq nx]
    (Φ : SLSResponse T nx nu ny) :
    recoverControllerGain Φ = Φ.Φue - Φ.Φuw * Φ.Φxw⁻¹ * Φ.Φxe := rfl

end LTVAndSLP

section RobustTightenings

variable {T : ℕ} {nx nu ny nc : Type*}

/-- Linear robust constraint tightening (`eq:robust_constraint`, L485):
$\sum_{j=0}^{k} (\|c_i^\top \mathbf{\Phi}^{\mathrm{w}}_{k,j} E_j\|_1 +
\|c_i^\top \mathbf{\Phi}^{\mathrm{e}}_{k,j} F_j\|_1) + c_i^\top (z_k, v_k) + b_i \le 0$. -/
def linearTightenedConstraintSatisfied [Fintype nx] [Fintype nu] [Fintype ny]
    (sys : LTVSystemData T nx nu ny) (S : PolytopicSafeSet nx nu nc)
    (Φ : SLSResponse T nx nu ny)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) : Prop :=
  ∀ (i : nc) (k : Fin T),
    (∑ j : Fin (k.1 + 1),
      (rowL1Norm (((S.cx i ᵥ* blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩ +
          S.cu i ᵥ* blkGet Φ.Φuw k ⟨j.1, by omega⟩)) ᵥ*
            blkGet (procNoiseScaleOp sys) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩) +
      rowL1Norm (((S.cx i ᵥ* blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩ +
          S.cu i ᵥ* blkGet Φ.Φue k ⟨j.1, by omega⟩)) ᵥ*
            sys.F ⟨j.1, by omega⟩))) +
    (∑ a, S.cx i a * z k.castSucc a) + (∑ a, S.cu i a * v k a) + S.b i ≤ 0

/-- Discrete-time partially-observed nonlinear system (`eq:system`, `eq:reduced_obs_map`). -/
structure NonlinearControlSystem (nx nu nr : Type*) where
  /-- Nonlinear state transition $f(x_k, u_k)$. -/
  f : (nx → ℝ) → (nu → ℝ) → (nx → ℝ)
  /-- Process disturbance scaling $E(x_k)$. -/
  E : (nx → ℝ) → Matrix nx nx ℝ
  /-- Reduced linear observation matrix $C^r \in \mathbb{R}^{n_r \times n_x}$. -/
  Cr : Matrix nr nx ℝ
  /-- Reduced observation disturbance scaling $F^r(x_k)$. -/
  Fr : (nx → ℝ) → Matrix nr nr ℝ

/-- Bounded process and measurement noise (`ass:calibrated_uncertainty`, L325–328). -/
def CalibratedNoise (T : ℕ) (nx nr : Type*)
    (w0 : nx → ℝ) (w : Fin T → nx → ℝ) (e : Fin T → nr → ℝ) : Prop :=
  w0 ∈ unitLinfBall nx ∧ (∀ k : Fin T, w k ∈ unitLinfBall nx) ∧
    (∀ k : Fin T, e k ∈ unitLinfBall nr)

/-- Nominal nonlinear trajectory $z_{k+1} = f(z_k, v_k)$ (`eq:nom_nonlinear`, L554). -/
def IsNominalTrajectory {nx nu nr : Type*} (nl : NonlinearControlSystem nx nu nr)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) : Prop :=
  ∀ k : Fin T, z k.succ = nl.f (z k.castSucc) (v k)

/-- Linearization + process disturbance overbound (`ass:lin_error`, `eq:dyn_remainder_bound`,
L584–597, L653–659): for $\|(\Delta x, \Delta u)\|_\infty \le \tau_k$ and $\|w_k\|_\infty \le 1$,
the total additive model error lies in $\sigma(\tau_k, z_k, v_k) \mathcal{B}^{n_x}$. -/
def LinearizationErrorBound [Fintype nx] [Fintype nu]
    (nl : NonlinearControlSystem nx nu ny)
    (A : Fin T → Matrix nx nx ℝ) (B : Fin T → Matrix nx nu ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ) : Prop :=
  ∀ (k : Fin T) (Δx : nx → ℝ) (Δu : nu → ℝ) (w : nx → ℝ),
    linfNormLe Δx (τ k) → linfNormLe Δu (τ k) → w ∈ unitLinfBall nx →
    linfNormLe
      (nl.f (z k.castSucc + Δx) (v k + Δu) - nl.f (z k.castSucc) (v k) -
        A k *ᵥ Δx - B k *ᵥ Δu + nl.E (z k.castSucc + Δx) *ᵥ w)
      (σ (τ k) (z k.castSucc) (v k))

/-- State-dependent perception reduction error overbound (`assum:bounded_perception_error`,
L627–637): for $\|(\Delta x, \Delta u)\|_\infty \le \tau_k$ and $\|e_k\|_\infty \le 1$,
$F^r(z_k + \Delta x) e_k = \Upsilon(z_k, \tau_k) \hat e_k$ for some
$\hat e_k \in \mathcal{B}^{n_r}$. -/
def PerceptionErrorBound [Fintype ny]
    (nl : NonlinearControlSystem nx nu ny)
    (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (τ : Fin T → ℝ) : Prop :=
  ∀ (k : Fin T) (Δx : nx → ℝ) (Δu : nu → ℝ) (e : ny → ℝ),
    linfNormLe Δx (τ k) → linfNormLe Δu (τ k) → e ∈ unitLinfBall ny →
    ∃ eHat ∈ unitLinfBall ny, nl.Fr (z k.castSucc + Δx) *ᵥ e = Υ (z k.castSucc) (τ k) *ᵥ eHat

/-- Nonlinear tightened polytopic safety inequality (`eq:nonlin_constraint_tight`, L676–682). -/
def nonlinearTightenedSafeSatisfied [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx]
    (S : PolytopicSafeSet nx nu nc) (Φ : SLSResponse T nx nu ny)
    (Ξ : Matrix nx nx ℝ) (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ)
    (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ) : Prop :=
  ∀ (i : nc) (k : Fin T),
    (∑ j : Fin (k.1 + 1),
      (rowL1Norm (((S.cx i ᵥ* blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩ +
          S.cu i ᵥ* blkGet Φ.Φuw k ⟨j.1, by omega⟩)) ᵥ*
            (if hj0 : j.1 = 0 then Ξ
              else σ (τ ⟨j.1 - 1, by omega⟩) (z ⟨j.1 - 1, by omega⟩)
                (v ⟨j.1 - 1, by omega⟩) • 1)) +
      rowL1Norm (((S.cx i ᵥ* blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩ +
          S.cu i ᵥ* blkGet Φ.Φue k ⟨j.1, by omega⟩)) ᵥ*
            Υ (z ⟨j.1, by omega⟩) (τ ⟨j.1, by omega⟩)))) +
    (∑ a, S.cx i a * z k.castSucc a) + (∑ a, S.cu i a * v k a) + S.b i ≤ 0

/-- Nonlinear tube radius self-consistency inequality (`eq:nonlin_constraint_tight_tau`,
L683–685). -/
def nonlinearTightenedTubeSatisfied [Fintype nx] [Fintype ny]
    [DecidableEq nx]
    (Φ : SLSResponse T nx nu ny)
    (Ξ : Matrix nx nx ℝ) (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ)
    (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ) : Prop :=
  ∀ (l : nx ⊕ nu) (k : Fin T),
    (∑ j : Fin (k.1 + 1),
      (rowL1Norm ((Sum.elim (fun a₀ ↦ (blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩) a₀)
            (fun b₀ ↦ (blkGet Φ.Φuw k ⟨j.1, by omega⟩) b₀) l) ᵥ*
          (if hj0 : j.1 = 0 then Ξ
            else σ (τ ⟨j.1 - 1, by omega⟩) (z ⟨j.1 - 1, by omega⟩)
              (v ⟨j.1 - 1, by omega⟩) • 1)) +
      rowL1Norm ((Sum.elim (fun a₀ ↦ (blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩) a₀)
            (fun b₀ ↦ (blkGet Φ.Φue k ⟨j.1, by omega⟩) b₀) l) ᵥ*
          Υ (z ⟨j.1, by omega⟩) (τ ⟨j.1, by omega⟩)))) ≤ τ k

end RobustTightenings

section ObjectivesAndCalibration

variable {T : ℕ} {nx nu ny : Type*}

/-- Deterministic trace / squared-Frobenius LQG cost functional (`eq:lqg`, L444–465). -/
def lqgObjectiveCost [Fintype nx] [Fintype nu] [Fintype ny]
    (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (Φ : SLSResponse T nx nu ny) : ℝ :=
  (∑ k : Fin T,
    ((Q * (∑ j : Fin (T + 1),
        blkGet Φ.Φxw k.castSucc j * blkGet (procNoiseScaleOp sys) j j *
          (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φxw k.castSucc j)ᵀ) +
      Q * (∑ j : Fin T,
        blkGet Φ.Φxe k.castSucc j * sys.F j * (sys.F j)ᵀ * (blkGet Φ.Φxe k.castSucc j)ᵀ)).trace +
     (R * (∑ j : Fin (T + 1),
        blkGet Φ.Φuw k j * blkGet (procNoiseScaleOp sys) j j *
          (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φuw k j)ᵀ) +
      R * (∑ j : Fin T,
        blkGet Φ.Φue k j * sys.F j * (sys.F j)ᵀ * (blkGet Φ.Φue k j)ᵀ)).trace)) +
  (P * (∑ j : Fin (T + 1),
      blkGet Φ.Φxw ⟨T, Nat.lt_succ_self T⟩ j * blkGet (procNoiseScaleOp sys) j j *
        (blkGet (procNoiseScaleOp sys) j j)ᵀ *
        (blkGet Φ.Φxw ⟨T, Nat.lt_succ_self T⟩ j)ᵀ) +
    P * (∑ j : Fin T,
      blkGet Φ.Φxe ⟨T, Nat.lt_succ_self T⟩ j * sys.F j * (sys.F j)ᵀ *
        (blkGet Φ.Φxe ⟨T, Nat.lt_succ_self T⟩ j)ᵀ)).trace

/-- Unfolding equation for `lqgObjectiveCost`. -/
theorem lqgObjectiveCost_def [Fintype nx] [Fintype nu] [Fintype ny]
    (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (Φ : SLSResponse T nx nu ny) :
    lqgObjectiveCost sys Q P R Φ =
      (∑ k : Fin T,
        ((Q * (∑ j : Fin (T + 1),
            blkGet Φ.Φxw k.castSucc j * blkGet (procNoiseScaleOp sys) j j *
              (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φxw k.castSucc j)ᵀ) +
          Q * (∑ j : Fin T,
            blkGet Φ.Φxe k.castSucc j * sys.F j * (sys.F j)ᵀ *
              (blkGet Φ.Φxe k.castSucc j)ᵀ)).trace +
         (R * (∑ j : Fin (T + 1),
            blkGet Φ.Φuw k j * blkGet (procNoiseScaleOp sys) j j *
              (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φuw k j)ᵀ) +
          R * (∑ j : Fin T,
            blkGet Φ.Φue k j * sys.F j * (sys.F j)ᵀ *
              (blkGet Φ.Φue k j)ᵀ)).trace)) +
      (P * (∑ j : Fin (T + 1),
          blkGet Φ.Φxw ⟨T, Nat.lt_succ_self T⟩ j * blkGet (procNoiseScaleOp sys) j j *
            (blkGet (procNoiseScaleOp sys) j j)ᵀ *
            (blkGet Φ.Φxw ⟨T, Nat.lt_succ_self T⟩ j)ᵀ) +
        P * (∑ j : Fin T,
          blkGet Φ.Φxe ⟨T, Nat.lt_succ_self T⟩ j * sys.F j * (sys.F j)ᵀ *
            (blkGet Φ.Φxe ⟨T, Nat.lt_succ_self T⟩ j)ᵀ)).trace := rfl

/-- Discrete-time nonlinear observability rollout map $\mathcal{O}(\hat x, \mathbf{u})$
(`eq:observability`, L738–743). -/
def nonlinearObservabilityMap {nr : Type*}
    (f : (nx → ℝ) → (nu → ℝ) → (nx → ℝ)) (hr : (nx → ℝ) → (nr → ℝ))
    (xHat : nx → ℝ) (n : ℕ) (u : Fin (n + 1) → nu → ℝ) : Fin (n + 1) → nr → ℝ :=
  fun i ↦ hr (Nat.rec (f xHat (u 0))
    (fun m xm ↦ if hm : m + 1 < n + 1 then f xm (u ⟨m + 1, hm⟩) else xm) i.1)

/-- Convex polynomial overbound calibration objective (`eq:optimal_polynomial`, L774–776). -/
def calibrationPolynomialLoss {N M : ℕ}
    (m : (nx → ℝ) → (Fin M → ℝ)) (xData : Fin N → nx → ℝ)
    (γ μ : ℝ) (β : Fin M → ℝ) (ξ : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ p : Fin M, β p * m (xData i) p) +
    γ * (∑ p : Fin M, (β p) ^ 2) + μ * (∑ i : Fin N, ξ i)

end ObjectivesAndCalibration

end

end Papers.arxiv_2604_24894
