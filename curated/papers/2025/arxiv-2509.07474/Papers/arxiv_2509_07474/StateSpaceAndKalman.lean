module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wu, Sicheng He, "DKFNet:
   Differentiable Kalman Filter for Field Inversion and Machine Learning", arXiv:2509.07474,
   https://arxiv.org/abs/2509.07474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion

import Mathlib.Probability.HasLawExists

/-!
# Linear State-Space Models, Two-Stage Kalman Filter, and Residual Formulation

Formalization of Section 2 (`\label{sec:KF}`) and Appendix A
(`\label{sec:Kalman filter derivation}`) of Yuan Wu and Sicheng He, *DKFNet: Differentiable Kalman
Filter for Field Inversion and Machine Learning* (`arXiv:2509.07474v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.07474».LinearStateSpaceOperators`,
  `Papers.«arxiv-2509.07474».augControlMatrix`,  `Papers.«arxiv-2509.07474».augControlVec`,
  `Papers.«arxiv-2509.07474».forcedStateTrajectory`,
  `Papers.«arxiv-2509.07474».forcedMeasurementSeq`: forced trajectories bridged to
  `ProbabilityTheory.{stateTrajectory,measurementSeq}` via `nu ⊕ Unit`, with $L^2(P)$,
  uncorrelatedness, mean/covariance propagation, and Gaussian realization theorems.
- `Papers.«arxiv-2509.07474».dkfFilteredCov`,  `Papers.«arxiv-2509.07474».dkfPredictedCov`,
  `Papers.«arxiv-2509.07474».dkfInnovCov`,  `Papers.«arxiv-2509.07474».dkfGain`,
  `Papers.«arxiv-2509.07474».dkfFilteredState`,  `Papers.«arxiv-2509.07474».dkfPredictedState`,
  `Papers.«arxiv-2509.07474».dkfInnovation`: two-stage
  Kalman recursions bridged to shifted `KalmanRecursion` sequences with PSD/PD, symmetry,
  Joseph, Riccati, and Woodbury precision theorems.
- `Papers.«arxiv-2509.07474».prevStepVal`,  `Papers.«arxiv-2509.07474».kalmanStepGain`,
  `Papers.«arxiv-2509.07474».kalmanStateStepResidual`,
  `Papers.«arxiv-2509.07474».kalmanCovStepResidual`,
  `Papers.«arxiv-2509.07474».kalmanGlobalResidual`: step/global residuals over
  `Fin n_t`, with `kalmanStepResidual_eq_zero_iff` and `kalmanGlobalResidual_eq_zero_iff`.
- `Papers.«arxiv-2509.07474».exists_dkf_realization_and_residual_zero_fin_two`,
  `Papers.«arxiv-2509.07474».exists_perturbed_trajectory_residual_ne_zero_fin_two`,
  `Papers.«arxiv-2509.07474».exists_not_isWellPosedStateSpaceCov_dkf_fin_two`: concrete `Fin 2`
  witnesses.

## Source correspondence

- `\label{sec:KF}`, `\label{eq:dynamics and measurement}`, `\label{eq:imperfect_model}`:
  `Papers.«arxiv-2509.07474».{LinearStateSpaceOperators, forcedStateTrajectory,
  forcedMeasurementSeq}`,
  `Papers.«arxiv-2509.07474».forcedStateTrajectory_eq_stateTrajectory`,
  `Papers.«arxiv-2509.07474».forcedMeasurementSeq_succ_eq_measurementSeq`.
- `\label{sec:Kalman filter derivation}`, `\label{eq:Kalman_predict}`, `\label{eq:Kalman_update}`:
  `Papers.«arxiv-2509.07474».{dkfPredictedState, dkfPredictedCov, dkfInnovCov, dkfGain,
  dkfFilteredState, dkfFilteredCov,
  dkfInnovation}` and `ProbabilityTheory.{filteredCov,predictedCov,seqInnovCov,seqKalmanGain,
  filteredState,predictedState,seqInnovation}`.
- `\label{eq:KF_residual_step}`,  `\label{eq:KF_residual}`:
  `Papers.«arxiv-2509.07474».{kalmanStepGain,
  kalmanStateStepResidual,kalmanCovStepResidual,kalmanGlobalResidual}`,
  `Papers.«arxiv-2509.07474».kalmanStepResidual_eq_zero_iff`,
  `Papers.«arxiv-2509.07474».kalmanGlobalResidual_eq_zero_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2509_07474

open Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Linear State-Space Operators and Forced Trajectories -/

section StateSpaceOperators

/-- Time-varying linear state-space operators $(F_k, B_k, H_k, u_k, f_k, Q_k, R_k)$ supporting
affine deterministic forcing `f` for both ground-truth and imperfect dynamical models. -/
@[ext]
structure LinearStateSpaceOperators (nx nu nz : Type*) where
  /-- State transition matrix sequence $F_k \in \mathbb{R}^{n_x \times n_x}$. -/
  F : ℕ → Matrix nx nx ℝ
  /-- Control input matrix sequence $B_k \in \mathbb{R}^{n_x \times n_u}$. -/
  B : ℕ → Matrix nx nu ℝ
  /-- Observation matrix sequence $H_k \in \mathbb{R}^{n_z \times n_x}$. -/
  H : ℕ → Matrix nz nx ℝ
  /-- Control input vector sequence $u_k \in \mathbb{R}^{n_u}$. -/
  u : ℕ → nu → ℝ
  /-- Deterministic forcing vector sequence $f_k \in \mathbb{R}^{n_x}$. -/
  f : ℕ → nx → ℝ
  /-- Process noise covariance sequence $Q_k \in \mathbb{R}^{n_x \times n_x}$. -/
  Q : ℕ → Matrix nx nx ℝ
  /-- Measurement noise covariance sequence $R_k \in \mathbb{R}^{n_z \times n_z}$. -/
  R : ℕ → Matrix nz nz ℝ

variable {nx nu nz : Type*}
/-- Augmented control matrix `[B_{k+1} | f_{k+1}]` over `nu ⊕ Unit` absorbing affine forcing. -/
def augControlMatrix (op : LinearStateSpaceOperators nx nu nz) (k : ℕ) :
    Matrix nx (nu ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦ match j with | Sum.inl a => op.B (k + 1) i a | Sum.inr () => op.f (k + 1) i
lemma augControlMatrix_def (op : LinearStateSpaceOperators nx nu nz) (k : ℕ) :
    augControlMatrix op k = Matrix.of fun i j ↦
      match j with | Sum.inl a => op.B (k + 1) i a | Sum.inr () => op.f (k + 1) i := rfl
@[simp, grind =] lemma augControlMatrix_apply_inl (op : LinearStateSpaceOperators nx nu nz)
    (k : ℕ) (i : nx) (a : nu) : augControlMatrix op k i (Sum.inl a) = op.B (k + 1) i a := rfl
@[simp, grind =] lemma augControlMatrix_apply_inr (op : LinearStateSpaceOperators nx nu nz)
    (k : ℕ) (i : nx) : augControlMatrix op k i (Sum.inr ()) = op.f (k + 1) i := rfl
/-- Augmented control vector `[u_{k+1}; 1]` over `nu ⊕ Unit` at step `k + 1`. -/
def augControlVec (op : LinearStateSpaceOperators nx nu nz) (k : ℕ) : (nu ⊕ Unit) → ℝ
  | Sum.inl a => op.u (k + 1) a
  | Sum.inr () => 1
lemma augControlVec_def (op : LinearStateSpaceOperators nx nu nz) (k : ℕ) :
    augControlVec op k = fun j ↦ match j with | Sum.inl a => op.u (k + 1) a | Sum.inr () => 1 :=
  rfl
@[simp, grind =] lemma augControlVec_inl (op : LinearStateSpaceOperators nx nu nz) (k : ℕ)
    (a : nu) : augControlVec op k (Sum.inl a) = op.u (k + 1) a := rfl
@[simp, grind =] lemma augControlVec_inr (op : LinearStateSpaceOperators nx nu nz) (k : ℕ) :
    augControlVec op k (Sum.inr ()) = 1 := rfl
/-- Absorbing deterministic forcing via `nu ⊕ Unit` reproduces `B_{k+1} u_{k+1} + f_{k+1}`. -/
lemma augControlMatrix_mulVec_augControlVec [Fintype nu]
    (op : LinearStateSpaceOperators nx nu nz) (k : ℕ) :
    augControlMatrix op k *ᵥ augControlVec op k = op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1) := by
  ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
end StateSpaceOperators

section ForcedTrajectories

variable {nx nu nz Ω : Type*} [Fintype nx] [Fintype nu]

/-- Affine-forced state trajectory $x_k(\omega)$ evolving via
$x_{k+1} = F_{k+1} x_k + B_{k+1} u_{k+1} + f_{k+1} + w_{k+1}$. -/
def forcedStateTrajectory (op : LinearStateSpaceOperators nx nu nz) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) : ℕ → Ω → nx → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦ op.F (k + 1) *ᵥ forcedStateTrajectory op x₀ w k ω +
      op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1) + w (k + 1) ω
lemma forcedStateTrajectory_def (op : LinearStateSpaceOperators nx nu nz) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) : forcedStateTrajectory op x₀ w = Nat.rec x₀ fun k xk ω ↦
      op.F (k + 1) *ᵥ xk ω + op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1) + w (k + 1) ω := by
  funext k; induction k with | zero => rfl | succ k ih => funext ω; simp [forcedStateTrajectory, ih]
@[simp, grind =] lemma forcedStateTrajectory_zero (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) : forcedStateTrajectory op x₀ w 0 = x₀ := rfl
@[simp, grind =] lemma forcedStateTrajectory_succ (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (k : ℕ) (ω : Ω) :
    forcedStateTrajectory op x₀ w (k + 1) ω = op.F (k + 1) *ᵥ forcedStateTrajectory op x₀ w k ω +
      op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1) + w (k + 1) ω := rfl

/-- Measurement sequence $z_k(\omega) = H_k x_k(\omega) + v_k(\omega)$. -/
def forcedMeasurementSeq (op : LinearStateSpaceOperators nx nu nz) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) : nz → ℝ :=
  op.H k *ᵥ forcedStateTrajectory op x₀ w k ω + v k ω
lemma forcedMeasurementSeq_def (op : LinearStateSpaceOperators nx nu nz) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ) : forcedMeasurementSeq op x₀ w v =
      fun k ω ↦ op.H k *ᵥ forcedStateTrajectory op x₀ w k ω + v k ω := rfl
@[simp, grind =] lemma forcedMeasurementSeq_apply (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) :
    forcedMeasurementSeq op x₀ w v k ω = op.H k *ᵥ forcedStateTrajectory op x₀ w k ω + v k ω := rfl

/-- Bridge from `forcedStateTrajectory` to shifted `ProbabilityTheory.stateTrajectory` via
`nu ⊕ Unit`. -/
theorem forcedStateTrajectory_eq_stateTrajectory [DecidableEq nx]
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ)
    (k : ℕ) (ω : Ω) : forcedStateTrajectory op x₀ w k ω = stateTrajectory (fun j ↦ op.F (j + 1))
      (augControlMatrix op) (augControlVec op) (fun _ ↦ 1) x₀ (fun j ↦ w (j + 1)) k ω := by
  induction k with
  | zero => simp [stateTrajectory_zero]
  | succ k ih =>
    rw [forcedStateTrajectory_succ, stateTrajectory_succ, ih,
      augControlMatrix_mulVec_augControlVec, Matrix.one_mulVec]
    simp only [add_assoc]

/-- Bridge from `forcedMeasurementSeq` at epoch `k + 1` to shifted
`ProbabilityTheory.measurementSeq`. -/
theorem forcedMeasurementSeq_succ_eq_measurementSeq [DecidableEq nx]
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ)
    (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) : forcedMeasurementSeq op x₀ w v (k + 1) ω =
      measurementSeq (fun j ↦ op.F (j + 1)) (augControlMatrix op) (augControlVec op)
        (fun _ ↦ 1) (fun j ↦ op.H (j + 1)) x₀ (fun j ↦ w (j + 1)) (fun j ↦ v (j + 1)) k ω := by
  rw [forcedMeasurementSeq_apply, measurementSeq_apply, forcedStateTrajectory_eq_stateTrajectory]

end ForcedTrajectories

section RealizationAndMoments

private def shiftShockIdx : Unit ⊕ ℕ ⊕ ℕ → Unit ⊕ ℕ ⊕ ℕ
  | Sum.inl () => Sum.inl ()
  | Sum.inr (Sum.inl k) => Sum.inr (Sum.inl (k + 1))
  | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr (k + 1))
private lemma shiftShockIdx_injective : Function.Injective shiftShockIdx := by
  rintro (⟨⟨⟩⟩ | k | k) (⟨⟨⟩⟩ | m | m) hab <;> cases hab <;> rfl

/-- Well-posedness of `(P₀, op.Q, op.R)` passes to the 1-step shifted sequences. -/
lemma isWellPosedStateSpaceCov_shift {nx nu nz : Type*} {P₀ : Matrix nx nx ℝ}
    {op : LinearStateSpaceOperators nx nu nz} (hCov : IsWellPosedStateSpaceCov P₀ op.Q op.R) :
    IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) := by
  rw [isWellPosedStateSpaceCov_iff] at hCov ⊢
  exact ⟨hCov.1, fun k ↦ hCov.2.1 (k + 1), fun k ↦ hCov.2.2 (k + 1)⟩
/-- Second-order white-noise realization passes to the 1-step shifted shock sequences. -/
lemma isSecondOrderRealization_shift {nx nw nz Ω : Type*} [MeasurableSpace Ω]
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {P : Measure Ω} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) :
    IsSecondOrderRealization m₀ P₀ (fun k ↦ Θ (k + 1)) (fun k ↦ R (k + 1)) P x₀
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1)) := by
  rw [isSecondOrderRealization_iff] at hSO ⊢
  rcases hSO with ⟨hx₀, hw, hv, hm₀, hmw, hmv, hP₀, hQ, hR, hx₀w, hx₀v, hwv, hww, hvv⟩
  exact ⟨hx₀, fun k ↦ hw (k + 1), fun k ↦ hv (k + 1), hm₀, fun k ↦ hmw (k + 1),
    fun k ↦ hmv (k + 1), hP₀, fun k ↦ hQ (k + 1), fun k ↦ hR (k + 1), fun k ↦ hx₀w (k + 1),
    fun k ↦ hx₀v (k + 1), fun j k ↦ hwv (j + 1) (k + 1),
    fun j k hjk ↦ hww (j + 1) (k + 1) (by omega), fun j k hjk ↦ hvv (j + 1) (k + 1) (by omega)⟩
/-- Gaussian state-space realization passes to the 1-step shifted shock sequences. -/
lemma isGaussianRealization_shift.{u} {nx nw nz : Type u} {Ω : Type*} [Fintype nx] [Fintype nw]
    [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz] [MeasurableSpace Ω]
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {P : Measure Ω} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v) :
    IsGaussianRealization m₀ P₀ (fun k ↦ Θ (k + 1)) (fun k ↦ R (k + 1)) P x₀
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1)) := by
  rw [isGaussianRealization_iff] at hG ⊢
  rcases hG with ⟨hx₀, hw, hv, hind⟩
  have hpre := (iIndepFun_iff _ _ P).mp (hind.precomp shiftShockIdx_injective)
  refine ⟨hx₀, fun k ↦ hw (k + 1), fun k ↦ hv (k + 1), (iIndepFun_iff _ _ P).mpr ?_⟩
  exact fun s f' hf' ↦ hpre s fun i hi ↦ by
    have h := hf' i hi; rcases i with ⟨⟨⟩⟩ | k | k <;> exact h
/-- Shifted Gaussian realization of well-posed covariances yields a second-order realization. -/
theorem isSecondOrderRealization_of_isGaussianRealization_shift.{u} {nx nu nz : Type u}
    {Ω : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz] [MeasurableSpace Ω]
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {op : LinearStateSpaceOperators nx nu nz}
    (hCov : IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)))
    {P : Measure Ω} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) P x₀
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1))) :
    IsSecondOrderRealization m₀ P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) P x₀
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1)) := hG.isSecondOrderRealization hCov

variable {nx nu nz Ω : Type*} [Fintype nx] [Fintype nu] [MeasurableSpace Ω]

/-- Every state in `forcedStateTrajectory` has coordinatewise $L^2(P)$ moments. -/
theorem memLp_forcedStateTrajectory {P : Measure Ω} [IsFiniteMeasure P]
    (op : LinearStateSpaceOperators nx nu nz) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) (hw : ∀ k i, MemLp (fun ω ↦ w (k + 1) ω i) 2 P)
    (k : ℕ) (i : nx) : MemLp (fun ω ↦ forcedStateTrajectory op x₀ w k ω i) 2 P := by
  classical
  simp_rw [forcedStateTrajectory_eq_stateTrajectory]
  exact memLp_stateTrajectory (fun j ↦ op.F (j + 1)) (augControlMatrix op) (augControlVec op)
    (fun _ ↦ 1) hx₀ hw k i
/-- Every measurement at epoch `k + 1` in `forcedMeasurementSeq` has $L^2(P)$ moments. -/
theorem memLp_forcedMeasurementSeq_succ {P : Measure Ω} [IsFiniteMeasure P]
    (op : LinearStateSpaceOperators nx nu nz) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ}
    {v : ℕ → Ω → nz → ℝ} (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w (k + 1) ω i) 2 P)
    (hv : ∀ k i, MemLp (fun ω ↦ v (k + 1) ω i) 2 P) (k : ℕ) (i : nz) :
    MemLp (fun ω ↦ forcedMeasurementSeq op x₀ w v (k + 1) ω i) 2 P := by
  classical
  simp_rw [forcedMeasurementSeq_succ_eq_measurementSeq]
  exact memLp_measurementSeq (fun j ↦ op.F (j + 1)) (augControlMatrix op) (augControlVec op)
    (fun _ ↦ 1) (fun j ↦ op.H (j + 1)) hx₀ hw hv k i
/-- Every measurement in `forcedMeasurementSeq` has coordinatewise $L^2(P)$ moments. -/
theorem memLp_forcedMeasurementSeq {P : Measure Ω} [IsFiniteMeasure P]
    (op : LinearStateSpaceOperators nx nu nz) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ}
    {v : ℕ → Ω → nz → ℝ} (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (hv : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 P)
    (k : ℕ) (i : nz) : MemLp (fun ω ↦ forcedMeasurementSeq op x₀ w v k ω i) 2 P := by
  cases k with
  | zero =>
    simp_rw [forcedMeasurementSeq_apply, forcedStateTrajectory_zero]
    exact (memLp_mulVec (op.H 0) hx₀ i).add (hv 0 i)
  | succ k =>
    exact memLp_forcedMeasurementSeq_succ op hx₀ (fun j ↦ hw (j + 1)) (fun j ↦ hv (j + 1)) k i
/-- Under a shifted second-order realization, `x_k` is uncorrelated with `w (m + 1)` (`k ≤ m`). -/
theorem isVecUncorrelated_forcedStateTrajectory_processNoise {P : Measure Ω}
    [IsProbabilityMeasure P] (op : LinearStateSpaceOperators nx nu nz) {m₀ : nx → ℝ}
    {P₀ : Matrix nx nx ℝ} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hSO : IsSecondOrderRealization m₀ P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) P x₀
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1))) {k m : ℕ} (hkm : k ≤ m) :
    IsVecUncorrelated P (forcedStateTrajectory op x₀ w k) (w (m + 1)) := by
  classical
  rw [show forcedStateTrajectory op x₀ w k = stateTrajectory (fun j ↦ op.F (j + 1))
    (augControlMatrix op) (augControlVec op) (fun _ ↦ 1) x₀ (fun j ↦ w (j + 1)) k from
    funext fun ω ↦ forcedStateTrajectory_eq_stateTrajectory op x₀ w k ω]
  exact isVecUncorrelated_stateTrajectory_processNoise (fun j ↦ op.F (j + 1))
    (augControlMatrix op) (augControlVec op) (fun _ ↦ 1) hSO hkm
/-- Under a shifted second-order realization, `x_k` is uncorrelated with every `v (m + 1)`. -/
theorem isVecUncorrelated_forcedStateTrajectory_measNoise {P : Measure Ω}
    [IsProbabilityMeasure P] (op : LinearStateSpaceOperators nx nu nz) {m₀ : nx → ℝ}
    {P₀ : Matrix nx nx ℝ} {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hSO : IsSecondOrderRealization m₀ P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) P x₀
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1))) (k m : ℕ) :
    IsVecUncorrelated P (forcedStateTrajectory op x₀ w k) (v (m + 1)) := by
  classical
  rw [show forcedStateTrajectory op x₀ w k = stateTrajectory (fun j ↦ op.F (j + 1))
    (augControlMatrix op) (augControlVec op) (fun _ ↦ 1) x₀ (fun j ↦ w (j + 1)) k from
    funext fun ω ↦ forcedStateTrajectory_eq_stateTrajectory op x₀ w k ω]
  exact isVecUncorrelated_stateTrajectory_measNoise (fun j ↦ op.F (j + 1))
    (augControlMatrix op) (augControlVec op) (fun _ ↦ 1) hSO k m
/-- Exact one-step state mean propagation for `forcedStateTrajectory`. -/
theorem vecMean_forcedStateTrajectory_succ {P : Measure Ω} [IsProbabilityMeasure P]
    (op : LinearStateSpaceOperators nx nu nz) {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hSO : IsSecondOrderRealization m₀ P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) P x₀
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1))) (k : ℕ) :
    vecMean P (forcedStateTrajectory op x₀ w (k + 1)) = op.F (k + 1) *ᵥ
      vecMean P (forcedStateTrajectory op x₀ w k) + op.B (k + 1) *ᵥ op.u (k + 1) +
        op.f (k + 1) := by
  rcases (isSecondOrderRealization_iff m₀ P₀ _ _ P x₀ _ _).mp hSO with ⟨hx₀, hw, _, _, hmw, _⟩
  have hxk := memLp_forcedStateTrajectory op hx₀ hw k
  have hFx_int : ∀ i, Integrable
      (fun ω ↦ (op.F (k + 1) *ᵥ forcedStateTrajectory op x₀ w k ω) i) P :=
    fun i ↦ (memLp_mulVec (op.F (k + 1)) hxk i).integrable one_le_two
  let c : nx → ℝ := op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1)
  have hFc_int : ∀ i, Integrable
      (fun ω ↦ (op.F (k + 1) *ᵥ forcedStateTrajectory op x₀ w k ω + c) i) P :=
    fun i ↦ (hFx_int i).add (integrable_const (c i))
  rw [show forcedStateTrajectory op x₀ w (k + 1) =
      fun ω ↦ (op.F (k + 1) *ᵥ forcedStateTrajectory op x₀ w k ω + c) + w (k + 1) ω from
      funext fun ω ↦ by simp [forcedStateTrajectory_succ, c, add_assoc],
    vecMean_add hFc_int (fun i ↦ (hw k i).integrable one_le_two),
    vecMean_add hFx_int (fun i ↦ integrable_const (c i)),
    vecMean_mulVec (op.F (k + 1)) (fun i ↦ (hxk i).integrable one_le_two),
    vecMean_const, hmw k, add_zero]
  simp [c, add_assoc]
/-- Exact one-step state covariance propagation for `forcedStateTrajectory`. -/
theorem vecCov_forcedStateTrajectory_succ {P : Measure Ω} [IsProbabilityMeasure P]
    (op : LinearStateSpaceOperators nx nu nz) {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hSO : IsSecondOrderRealization m₀ P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) P x₀
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1))) (k : ℕ) :
    vecCov P (forcedStateTrajectory op x₀ w (k + 1)) =
      op.F (k + 1) * vecCov P (forcedStateTrajectory op x₀ w k) * (op.F (k + 1))ᵀ +
        op.Q (k + 1) := by
  rcases (isSecondOrderRealization_iff m₀ P₀ _ _ P x₀ _ _).mp hSO with
    ⟨hx₀, hw, _, _, _, _, _, hQ, _⟩
  have hxk := memLp_forcedStateTrajectory op hx₀ hw k
  have hFx : ∀ i, MemLp (fun ω ↦ (op.F (k + 1) *ᵥ forcedStateTrajectory op x₀ w k ω) i) 2 P :=
    fun i ↦ memLp_mulVec (op.F (k + 1)) hxk i
  have hFxw := isVecUncorrelated_mulVec_left hxk (hw k)
    (isVecUncorrelated_forcedStateTrajectory_processNoise op hSO (le_refl k)) (op.F (k + 1))
  have hFxw_int : ∀ i, Integrable
      (fun ω ↦ (op.F (k + 1) *ᵥ forcedStateTrajectory op x₀ w k ω + w (k + 1) ω) i) P :=
    fun i ↦ ((hFx i).add (hw k i)).integrable one_le_two
  let c : nx → ℝ := op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1)
  rw [show forcedStateTrajectory op x₀ w (k + 1) =
      fun ω ↦ (op.F (k + 1) *ᵥ forcedStateTrajectory op x₀ w k ω + w (k + 1) ω) + c from
      funext fun ω ↦ by simp [forcedStateTrajectory_succ, c, add_left_comm, add_comm],
    vecCov_add_const hFxw_int c, vecCov_add_of_isVecUncorrelated hFx (hw k) hFxw,
    vecCov_mulVec (op.F (k + 1)) hxk, hQ k]
end RealizationAndMoments

/-! ### 2. Two-Stage Kalman Predict–Update Recursions (Appendix A) -/

section TwoStageDKF

variable {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Posterior filtered covariance sequence $P_k$ initialized at $P_0$ (Appendix A). -/
noncomputable def dkfFilteredCov (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 =>
      let PPred := op.F (k + 1) * dkfFilteredCov op P₀ k * (op.F (k + 1))ᵀ + op.Q (k + 1)
      let K := PPred * (op.H (k + 1))ᵀ *
        (op.H (k + 1) * PPred * (op.H (k + 1))ᵀ + op.R (k + 1))⁻¹
      (1 - K * op.H (k + 1)) * PPred
lemma dkfFilteredCov_def (op : LinearStateSpaceOperators nx nu nz) (P₀ : Matrix nx nx ℝ) :
    dkfFilteredCov op P₀ = Nat.rec P₀ fun k Pk ↦
      let PPred := op.F (k + 1) * Pk * (op.F (k + 1))ᵀ + op.Q (k + 1)
      let K := PPred * (op.H (k + 1))ᵀ *
        (op.H (k + 1) * PPred * (op.H (k + 1))ᵀ + op.R (k + 1))⁻¹
      (1 - K * op.H (k + 1)) * PPred := by
  funext k; induction k with | zero => rfl | succ k ih => simp [dkfFilteredCov, ih]
@[simp, grind =] lemma dkfFilteredCov_zero (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) : dkfFilteredCov op P₀ 0 = P₀ := rfl
/-- Prior predicted covariance $P_{k+1|k} = F_{k+1} P_k F_{k+1}^\top + Q_{k+1}$. -/
noncomputable def dkfPredictedCov (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : Matrix nx nx ℝ :=
  op.F (k + 1) * dkfFilteredCov op P₀ k * (op.F (k + 1))ᵀ + op.Q (k + 1)
lemma dkfPredictedCov_def (op : LinearStateSpaceOperators nx nu nz) (P₀ : Matrix nx nx ℝ) :
    dkfPredictedCov op P₀ = fun k ↦
      op.F (k + 1) * dkfFilteredCov op P₀ k * (op.F (k + 1))ᵀ + op.Q (k + 1) := rfl
@[simp, grind =] lemma dkfPredictedCov_apply (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : dkfPredictedCov op P₀ k =
      op.F (k + 1) * dkfFilteredCov op P₀ k * (op.F (k + 1))ᵀ + op.Q (k + 1) := rfl
/-- Innovation covariance $S_{k+1} = H_{k+1} P_{k+1|k} H_{k+1}^\top + R_{k+1}$. -/
noncomputable def dkfInnovCov (op : LinearStateSpaceOperators nx nu nz) (P₀ : Matrix nx nx ℝ)
    (k : ℕ) : Matrix nz nz ℝ :=
  op.H (k + 1) * dkfPredictedCov op P₀ k * (op.H (k + 1))ᵀ + op.R (k + 1)
lemma dkfInnovCov_def (op : LinearStateSpaceOperators nx nu nz) (P₀ : Matrix nx nx ℝ) :
    dkfInnovCov op P₀ = fun k ↦
      op.H (k + 1) * dkfPredictedCov op P₀ k * (op.H (k + 1))ᵀ + op.R (k + 1) := rfl
@[simp, grind =] lemma dkfInnovCov_apply (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : dkfInnovCov op P₀ k =
      op.H (k + 1) * dkfPredictedCov op P₀ k * (op.H (k + 1))ᵀ + op.R (k + 1) := rfl
/-- Optimal Kalman gain $K_{k+1} = P_{k+1|k} H_{k+1}^\top S_{k+1}^{-1}$. -/
noncomputable def dkfGain (op : LinearStateSpaceOperators nx nu nz) (P₀ : Matrix nx nx ℝ)
    (k : ℕ) : Matrix nx nz ℝ :=
  dkfPredictedCov op P₀ k * (op.H (k + 1))ᵀ * (dkfInnovCov op P₀ k)⁻¹
lemma dkfGain_def (op : LinearStateSpaceOperators nx nu nz) (P₀ : Matrix nx nx ℝ) :
    dkfGain op P₀ = fun k ↦
      dkfPredictedCov op P₀ k * (op.H (k + 1))ᵀ * (dkfInnovCov op P₀ k)⁻¹ := rfl
@[simp, grind =] lemma dkfGain_apply (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : dkfGain op P₀ k =
      dkfPredictedCov op P₀ k * (op.H (k + 1))ᵀ * (dkfInnovCov op P₀ k)⁻¹ := rfl
@[simp, grind =] lemma dkfFilteredCov_succ (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : dkfFilteredCov op P₀ (k + 1) =
      (1 - dkfGain op P₀ k * op.H (k + 1)) * dkfPredictedCov op P₀ k := rfl

/-- Equivalence between `dkfFilteredCov` and shifted `ProbabilityTheory.filteredCov`. -/
theorem dkfFilteredCov_eq_filteredCov (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : dkfFilteredCov op P₀ k =
      filteredCov P₀ (fun j ↦ op.F (j + 1)) (fun _ ↦ (1 : Matrix nx nx ℝ))
        (fun j ↦ op.Q (j + 1)) (fun j ↦ op.H (j + 1)) (fun j ↦ op.R (j + 1)) k := by
  induction k with
  | zero => rw [dkfFilteredCov_zero, filteredCov_zero]
  | succ k ih =>
    rw [dkfFilteredCov_succ, dkfGain_apply, dkfInnovCov_apply, dkfPredictedCov_apply, ih,
      filteredCov_succ, predictedCov_apply, kalmanMeasUpdateCov_def, kalmanFilterGain_def,
      kalmanTimeUpdateCov_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
/-- Equivalence between `dkfPredictedCov` and shifted `ProbabilityTheory.predictedCov`. -/
theorem dkfPredictedCov_eq_predictedCov (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : dkfPredictedCov op P₀ k =
      predictedCov P₀ (fun j ↦ op.F (j + 1)) (fun _ ↦ (1 : Matrix nx nx ℝ))
        (fun j ↦ op.Q (j + 1)) (fun j ↦ op.H (j + 1)) (fun j ↦ op.R (j + 1)) k := by
  rw [dkfPredictedCov_apply, predictedCov_apply, kalmanTimeUpdateCov_def, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one, dkfFilteredCov_eq_filteredCov]
/-- Equivalence between `dkfInnovCov` and shifted `ProbabilityTheory.seqInnovCov`. -/
theorem dkfInnovCov_eq_seqInnovCov (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : dkfInnovCov op P₀ k =
      seqInnovCov P₀ (fun j ↦ op.F (j + 1)) (fun _ ↦ (1 : Matrix nx nx ℝ))
        (fun j ↦ op.Q (j + 1)) (fun j ↦ op.H (j + 1)) (fun j ↦ op.R (j + 1)) k := by
  rw [dkfInnovCov_apply, seqInnovCov_def]; dsimp only
  rw [kalmanInnovCov_def, dkfPredictedCov_eq_predictedCov]
/-- Equivalence between `dkfGain` and shifted `ProbabilityTheory.seqKalmanGain`. -/
theorem dkfGain_eq_seqKalmanGain (op : LinearStateSpaceOperators nx nu nz)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) : dkfGain op P₀ k =
      seqKalmanGain P₀ (fun j ↦ op.F (j + 1)) (fun _ ↦ (1 : Matrix nx nx ℝ))
        (fun j ↦ op.Q (j + 1)) (fun j ↦ op.H (j + 1)) (fun j ↦ op.R (j + 1)) k := by
  rw [dkfGain_apply, dkfInnovCov_apply, seqKalmanGain_def]; dsimp only
  rw [kalmanFilterGain_def, dkfPredictedCov_eq_predictedCov]

section StateRecursion

variable [Fintype nu]

/-- Posterior filtered state estimate $\hat{x}_k$ initialized at $\hat{x}_0$ (Appendix A). -/
noncomputable def dkfFilteredState (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) : ℕ → nx → ℝ
  | 0 => x₀
  | k + 1 =>
      let xPred := op.F (k + 1) *ᵥ dkfFilteredState op x₀ P₀ z k +
        op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1)
      xPred + dkfGain op P₀ k *ᵥ (z (k + 1) - op.H (k + 1) *ᵥ xPred)
lemma dkfFilteredState_def (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ)
    (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) :
    dkfFilteredState op x₀ P₀ z = Nat.rec x₀ fun k xk ↦
      let xPred := op.F (k + 1) *ᵥ xk + op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1)
      xPred + dkfGain op P₀ k *ᵥ (z (k + 1) - op.H (k + 1) *ᵥ xPred) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [dkfFilteredState, ih]
@[simp, grind =] lemma dkfFilteredState_zero (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) :
    dkfFilteredState op x₀ P₀ z 0 = x₀ := rfl
/-- Prior predicted state $\hat{x}_{k+1|k} = F_{k+1} \hat{x}_k + B_{k+1} u_{k+1} + f_{k+1}$. -/
noncomputable def dkfPredictedState (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) (k : ℕ) : nx → ℝ :=
  op.F (k + 1) *ᵥ dkfFilteredState op x₀ P₀ z k + op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1)
lemma dkfPredictedState_def (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ)
    (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) : dkfPredictedState op x₀ P₀ z = fun k ↦ op.F (k + 1) *ᵥ
      dkfFilteredState op x₀ P₀ z k + op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1) := rfl
@[simp, grind =] lemma dkfPredictedState_apply (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    dkfPredictedState op x₀ P₀ z k = op.F (k + 1) *ᵥ dkfFilteredState op x₀ P₀ z k +
      op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1) := rfl
/-- Innovation vector $e_{k+1} = z_{k+1} - H_{k+1} \hat{x}_{k+1|k}$. -/
noncomputable def dkfInnovation (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) (k : ℕ) : nz → ℝ :=
  z (k + 1) - op.H (k + 1) *ᵥ dkfPredictedState op x₀ P₀ z k
lemma dkfInnovation_def (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ)
    (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) : dkfInnovation op x₀ P₀ z =
      fun k ↦ z (k + 1) - op.H (k + 1) *ᵥ dkfPredictedState op x₀ P₀ z k := rfl
@[simp, grind =] lemma dkfInnovation_apply (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) (k : ℕ) : dkfInnovation op x₀ P₀ z k =
      z (k + 1) - op.H (k + 1) *ᵥ dkfPredictedState op x₀ P₀ z k := rfl
@[simp, grind =] lemma dkfFilteredState_succ (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    dkfFilteredState op x₀ P₀ z (k + 1) =
      dkfPredictedState op x₀ P₀ z k + dkfGain op P₀ k *ᵥ dkfInnovation op x₀ P₀ z k := rfl

/-- Equivalence between `dkfFilteredState` and shifted `ProbabilityTheory.filteredState`. -/
theorem dkfFilteredState_eq_filteredState (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    dkfFilteredState op x₀ P₀ z k =
      filteredState x₀ P₀ (fun j ↦ op.F (j + 1)) (augControlMatrix op) (augControlVec op)
        (fun _ ↦ (1 : Matrix nx nx ℝ)) (fun j ↦ op.Q (j + 1)) (fun j ↦ op.H (j + 1))
        (fun j ↦ op.R (j + 1)) (fun j ↦ z (j + 1)) k := by
  induction k with
  | zero => rw [dkfFilteredState_zero, filteredState_zero]
  | succ k ih =>
    rw [dkfFilteredState_succ, filteredState_succ, dkfPredictedState_apply, dkfInnovation_apply,
      dkfPredictedState_apply, ih, predictedState_apply, seqInnovation_apply, predictedState_apply,
      augControlMatrix_mulVec_augControlVec, dkfGain_eq_seqKalmanGain]
    simp only [add_assoc]
/-- Equivalence between `dkfPredictedState` and shifted `ProbabilityTheory.predictedState`. -/
theorem dkfPredictedState_eq_predictedState (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    dkfPredictedState op x₀ P₀ z k =
      predictedState x₀ P₀ (fun j ↦ op.F (j + 1)) (augControlMatrix op) (augControlVec op)
        (fun _ ↦ (1 : Matrix nx nx ℝ)) (fun j ↦ op.Q (j + 1)) (fun j ↦ op.H (j + 1))
        (fun j ↦ op.R (j + 1)) (fun j ↦ z (j + 1)) k := by
  rw [dkfPredictedState_apply, predictedState_apply, dkfFilteredState_eq_filteredState,
    augControlMatrix_mulVec_augControlVec, add_assoc]
/-- Equivalence between `dkfInnovation` and shifted `ProbabilityTheory.seqInnovation`. -/
theorem dkfInnovation_eq_seqInnovation (op : LinearStateSpaceOperators nx nu nz)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    dkfInnovation op x₀ P₀ z k =
      seqInnovation x₀ P₀ (fun j ↦ op.F (j + 1)) (augControlMatrix op) (augControlVec op)
        (fun _ ↦ (1 : Matrix nx nx ℝ)) (fun j ↦ op.Q (j + 1)) (fun j ↦ op.H (j + 1))
        (fun j ↦ op.R (j + 1)) (fun j ↦ z (j + 1)) k := by
  rw [dkfInnovation_apply, seqInnovation_apply, dkfPredictedState_eq_predictedState]

end StateRecursion

section InheritedProperties

/-- Forward Riccati step for `dkfPredictedCov op P₀ (k + 1)`. -/
theorem dkfPredictedCov_succ_eq_kalmanCovarianceStep
    (op : LinearStateSpaceOperators nx nu nz) (P₀ : Matrix nx nx ℝ) (k : ℕ) :
    dkfPredictedCov op P₀ (k + 1) = kalmanCovarianceStep (op.F (k + 2)) (op.H (k + 1))
      (op.Q (k + 2)) (op.R (k + 1)) (dkfPredictedCov op P₀ k) := by
  rw [dkfPredictedCov_eq_predictedCov, dkfPredictedCov_eq_predictedCov]
  simpa using predictedCov_succ_eq_kalmanCovarianceStep P₀ (fun j ↦ op.F (j + 1))
    (fun _ ↦ (1 : Matrix nx nx ℝ)) (fun j ↦ op.Q (j + 1)) (fun j ↦ op.H (j + 1))
    (fun j ↦ op.R (j + 1)) k

section WellPosedCov
variable {op : LinearStateSpaceOperators nx nu nz} {P₀ : Matrix nx nx ℝ}
  (hCov : IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)))
include hCov
/-- Under shifted well-posedness, `dkfFilteredCov op P₀ k` is positive semidefinite. -/
theorem posSemidef_dkfFilteredCov (k : ℕ) : (dkfFilteredCov op P₀ k).PosSemidef := by
  rw [dkfFilteredCov_eq_filteredCov]; exact posSemidef_filteredCov _ _ _ hCov k
/-- Under shifted well-posedness, `dkfFilteredCov op P₀ k` is symmetric. -/
theorem isSymm_dkfFilteredCov (k : ℕ) : (dkfFilteredCov op P₀ k).IsSymm :=
  (posSemidef_dkfFilteredCov hCov k).isHermitian.isSymm
/-- Under shifted well-posedness, `dkfPredictedCov op P₀ k` is positive semidefinite. -/
theorem posSemidef_dkfPredictedCov (k : ℕ) : (dkfPredictedCov op P₀ k).PosSemidef := by
  rw [dkfPredictedCov_eq_predictedCov]; exact posSemidef_predictedCov _ _ _ hCov k
/-- Under shifted well-posedness, `dkfPredictedCov op P₀ k` is symmetric. -/
theorem isSymm_dkfPredictedCov (k : ℕ) : (dkfPredictedCov op P₀ k).IsSymm :=
  (posSemidef_dkfPredictedCov hCov k).isHermitian.isSymm
/-- Under shifted well-posedness, `dkfInnovCov op P₀ k` is strictly positive definite. -/
theorem posDef_dkfInnovCov (k : ℕ) : (dkfInnovCov op P₀ k).PosDef := by
  rw [dkfInnovCov_eq_seqInnovCov]; exact posDef_seqInnovCov _ _ _ hCov k
/-- Under shifted well-posedness, $\det(\mathrm{dkfInnovCov}\;op\;P_0\;k) > 0$. -/
theorem det_dkfInnovCov_pos (k : ℕ) : 0 < (dkfInnovCov op P₀ k).det :=
  (posDef_dkfInnovCov hCov k).det_pos
/-- Under shifted well-posedness, `dkfInnovCov op P₀ k` is invertible. -/
theorem isUnit_dkfInnovCov (k : ℕ) : IsUnit (dkfInnovCov op P₀ k) :=
  (posDef_dkfInnovCov hCov k).isUnit
/-- Under shifted well-posedness, `dkfInnovCov op P₀ k` is symmetric. -/
theorem isSymm_dkfInnovCov (k : ℕ) : (dkfInnovCov op P₀ k).IsSymm :=
  (posDef_dkfInnovCov hCov k).isHermitian.isSymm
/-- PD `dkfFilteredCov op P₀ k` and invertible `op.F (k + 1)` give PD `dkfPredictedCov`. -/
theorem posDef_dkfPredictedCov_of_isUnit_transition {k : ℕ}
    (hPk : (dkfFilteredCov op P₀ k).PosDef) (hFk : IsUnit (op.F (k + 1))) :
    (dkfPredictedCov op P₀ k).PosDef := by
  rw [dkfPredictedCov_eq_predictedCov]; rw [dkfFilteredCov_eq_filteredCov] at hPk
  exact posDef_predictedCov_of_isUnit_transition _ _ hCov hPk hFk
/-- Positive definite `op.Q (k + 1)` under well-posed covariances gives PD `dkfPredictedCov`. -/
theorem posDef_dkfPredictedCov_of_posDef_noise {k : ℕ} (hQk : (op.Q (k + 1)).PosDef) :
    (dkfPredictedCov op P₀ k).PosDef := by
  rw [dkfPredictedCov_eq_predictedCov]
  exact posDef_predictedCov_of_posDef_noise _ _ hCov (by simpa using hQk)
/-- Positive definiteness of `dkfPredictedCov op P₀ k` implies PD of `dkfFilteredCov` at
`k + 1`. -/
theorem posDef_dkfFilteredCov_succ_of_posDef_predictedCov {k : ℕ}
    (hPpred : (dkfPredictedCov op P₀ k).PosDef) : (dkfFilteredCov op P₀ (k + 1)).PosDef := by
  rw [dkfFilteredCov_eq_filteredCov]; rw [dkfPredictedCov_eq_predictedCov] at hPpred
  exact posDef_filteredCov_succ_of_posDef_predictedCov hCov hPpred
/-- Joseph-stabilized identity for `dkfFilteredCov op P₀ (k + 1)`. -/
theorem dkfFilteredCov_succ_eq_joseph (k : ℕ) : dkfFilteredCov op P₀ (k + 1) =
    (1 - dkfGain op P₀ k * op.H (k + 1)) * dkfPredictedCov op P₀ k *
      (1 - dkfGain op P₀ k * op.H (k + 1))ᵀ + dkfGain op P₀ k * op.R (k + 1) *
      (dkfGain op P₀ k)ᵀ := by
  rw [dkfFilteredCov_eq_filteredCov, filteredCov_succ, dkfGain_eq_seqKalmanGain,
    seqKalmanGain_def, dkfPredictedCov_eq_predictedCov]
  exact kalmanMeasUpdateCov_eq_joseph (op.H (k + 1)) (posSemidef_predictedCov _ _ _ hCov k)
    (((isWellPosedStateSpaceCov_iff _ _ _).mp hCov).2.2 k)
/-- Sherman–Morrison–Woodbury inverse-precision form of `dkfFilteredCov op P₀ (k + 1)`. -/
theorem dkfFilteredCov_succ_eq_inv_precision {k : ℕ} (hPpred : (dkfPredictedCov op P₀ k).PosDef) :
    dkfFilteredCov op P₀ (k + 1) =
      ((dkfPredictedCov op P₀ k)⁻¹ + (op.H (k + 1))ᵀ * (op.R (k + 1))⁻¹ * op.H (k + 1))⁻¹ := by
  rw [dkfFilteredCov_eq_filteredCov, dkfPredictedCov_eq_predictedCov]
  rw [dkfPredictedCov_eq_predictedCov] at hPpred
  exact filteredCov_succ_eq_inv_precision hCov hPpred
/-- Sherman–Morrison–Woodbury additive precision update for `dkfFilteredCov op P₀ (k + 1)`. -/
theorem inv_dkfFilteredCov_succ_eq_precision {k : ℕ} (hPpred : (dkfPredictedCov op P₀ k).PosDef) :
    (dkfFilteredCov op P₀ (k + 1))⁻¹ =
      (dkfPredictedCov op P₀ k)⁻¹ + (op.H (k + 1))ᵀ * (op.R (k + 1))⁻¹ * op.H (k + 1) := by
  rw [dkfFilteredCov_eq_filteredCov, filteredCov_succ, dkfPredictedCov_eq_predictedCov]
  rw [dkfPredictedCov_eq_predictedCov] at hPpred
  exact inv_kalmanMeasUpdateCov_eq_precision (op.H (k + 1)) hPpred
    (((isWellPosedStateSpaceCov_iff _ _ _).mp hCov).2.2 k)
/-- Posterior information-form gain identity $K_{k+1} = P_{k+1} H_{k+1}^\top R_{k+1}^{-1}$. -/
theorem dkfGain_eq_filteredCov_succ_mul_inv (k : ℕ) :
    dkfGain op P₀ k = dkfFilteredCov op P₀ (k + 1) * (op.H (k + 1))ᵀ * (op.R (k + 1))⁻¹ := by
  rw [dkfGain_eq_seqKalmanGain, dkfFilteredCov_eq_filteredCov]
  exact seqKalmanGain_eq_filteredCov_succ_mul_inv _ _ _ hCov k
end WellPosedCov
end InheritedProperties
end TwoStageDKF

/-! ### 3. Unrolled Step Residual and Stacked Global Residual (Section 2) -/

section PrevAccessors
/-- Previous entry along a `Fin n_t`-indexed sequence (`a₀` at `0`, `a ⟨m, _⟩` at `m + 1`). -/
def prevStepVal {α : Type*} {n_t : ℕ} (a₀ : α) (a : Fin n_t → α) (k : Fin n_t) : α :=
  Nat.casesOn (motive := fun m ↦ m < n_t → α) k.val (fun _ ↦ a₀)
    (fun m hm ↦ a ⟨m, Nat.lt_of_succ_lt hm⟩) k.isLt
lemma prevStepVal_def {α : Type*} {n_t : ℕ} (a₀ : α) (a : Fin n_t → α) (k : Fin n_t) :
    prevStepVal a₀ a k = Nat.casesOn (motive := fun m ↦ m < n_t → α) k.val (fun _ ↦ a₀)
      (fun m hm ↦ a ⟨m, Nat.lt_of_succ_lt hm⟩) k.isLt := rfl
@[simp, grind =] lemma prevStepVal_zero {α : Type*} {n_t : ℕ} [NeZero n_t] (a₀ : α)
    (a : Fin n_t → α) : prevStepVal a₀ a 0 = a₀ := rfl
@[simp, grind =] lemma prevStepVal_succ {α : Type*} {n : ℕ} (a₀ : α) (a : Fin (n + 1) → α)
    (j : Fin n) : prevStepVal a₀ a j.succ = a j.castSucc := rfl
private lemma prevStepVal_eq_of_zero {α : Type*} {n_t : ℕ} (a₀ : α) (a : Fin n_t → α)
    {k : Fin n_t} (hk : k.val = 0) : prevStepVal a₀ a k = a₀ := by
  rcases k with ⟨_ | k', _⟩
  · rfl
  · dsimp only at hk; exact absurd hk (Nat.succ_ne_zero k')
private lemma prevStepVal_eq_of_succ {α : Type*} {n_t : ℕ} (a₀ : α) (a : Fin n_t → α)
    {k : Fin n_t} {m : ℕ} (hm : m < n_t) (hk : k.val = m + 1) :
    prevStepVal a₀ a k = a ⟨m, hm⟩ := by
  rcases k with ⟨_ | k', _⟩
  · dsimp only at hk; exact absurd hk (Nat.zero_ne_add_one m)
  · dsimp only at hk; obtain rfl : k' = m := Nat.succ.inj hk; rfl
end PrevAccessors

section StepGain
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
/-- Unrolled Kalman gain at a single step `(F, H, Q, R, PPrev)`. -/
noncomputable def kalmanStepGain (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (PPrev : Matrix nx nx ℝ) : Matrix nx nz ℝ :=
  kalmanFilterGain H R (F * PPrev * Fᵀ + Q)
lemma kalmanStepGain_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (PPrev : Matrix nx nx ℝ) :
    kalmanStepGain F H Q R PPrev = kalmanFilterGain H R (F * PPrev * Fᵀ + Q) := rfl
@[simp, grind =] lemma kalmanStepGain_apply (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (PPrev : Matrix nx nx ℝ) (i : nx) (j : nz) :
    kalmanStepGain F H Q R PPrev i j =
      ((F * PPrev * Fᵀ + Q) * Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹) i j := by
  rw [kalmanStepGain_def, kalmanFilterGain_apply]
/-- Explicit matrix formula for the single-step Kalman gain. -/
theorem kalmanStepGain_eq (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (PPrev : Matrix nx nx ℝ) : kalmanStepGain F H Q R PPrev =
      (F * PPrev * Fᵀ + Q) * Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹ := by
  rw [kalmanStepGain_def, kalmanFilterGain_def]
end StepGain

section Residuals

variable {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Single-step state residual
$r_{x, k} = x_{\mathrm{curr}} - (I - K_k H)(F x_{\mathrm{prev}} + B u + f) - K_k z$. -/
noncomputable def kalmanStateStepResidual [Fintype nu] (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (z : nz → ℝ) (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (xCurr : nx → ℝ) : nx → ℝ :=
  let K := kalmanStepGain F H Q R PPrev
  xCurr - (1 - K * H) *ᵥ (F *ᵥ xPrev + B *ᵥ u + f) - K *ᵥ z
lemma kalmanStateStepResidual_def [Fintype nu] (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (z : nz → ℝ) (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (xCurr : nx → ℝ) :
    kalmanStateStepResidual F B H u f Q R z xPrev PPrev xCurr =
      xCurr - (1 - kalmanStepGain F H Q R PPrev * H) *ᵥ (F *ᵥ xPrev + B *ᵥ u + f) -
        kalmanStepGain F H Q R PPrev *ᵥ z := rfl
@[simp, grind =] lemma kalmanStateStepResidual_apply [Fintype nu] (F : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (z : nz → ℝ) (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ)
    (xCurr : nx → ℝ) (i : nx) : kalmanStateStepResidual F B H u f Q R z xPrev PPrev xCurr i =
      ((xCurr - (1 - kalmanStepGain F H Q R PPrev * H) *ᵥ (F *ᵥ xPrev + B *ᵥ u + f) -
        kalmanStepGain F H Q R PPrev *ᵥ z : nx → ℝ) i) := rfl

private lemma kalmanStateStepResidual_add_curr [Fintype nu] (F : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (z : nz → ℝ) (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ)
    (xCurr δ : nx → ℝ) : kalmanStateStepResidual F B H u f Q R z xPrev PPrev (xCurr + δ) =
      kalmanStateStepResidual F B H u f Q R z xPrev PPrev xCurr + δ := by
  rw [kalmanStateStepResidual_def, kalmanStateStepResidual_def]; abel
/-- Single-step covariance residual
$R_{P, k} = P_{\mathrm{curr}} - (I - K_k H)(F P_{\mathrm{prev}} F^\top + Q)$. -/
noncomputable def kalmanCovStepResidual (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (PPrev PCurr : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  PCurr - (1 - kalmanStepGain F H Q R PPrev * H) * (F * PPrev * Fᵀ + Q)
lemma kalmanCovStepResidual_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (PPrev PCurr : Matrix nx nx ℝ) :
    kalmanCovStepResidual F H Q R PPrev PCurr =
      PCurr - (1 - kalmanStepGain F H Q R PPrev * H) * (F * PPrev * Fᵀ + Q) := rfl
@[simp, grind =] lemma kalmanCovStepResidual_apply (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (PPrev PCurr : Matrix nx nx ℝ) (i j : nx) :
    kalmanCovStepResidual F H Q R PPrev PCurr i j =
      ((PCurr - (1 - kalmanStepGain F H Q R PPrev * H) *
        (F * PPrev * Fᵀ + Q) : Matrix nx nx ℝ) i j) := rfl
private lemma kalmanCovStepResidual_add_curr (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (PPrev PCurr Δ : Matrix nx nx ℝ) :
    kalmanCovStepResidual F H Q R PPrev (PCurr + Δ) =
      kalmanCovStepResidual F H Q R PPrev PCurr + Δ := by
  rw [kalmanCovStepResidual_def, kalmanCovStepResidual_def]; abel
/-- Vanishing of `(kalmanStateStepResidual, kalmanCovStepResidual)` is algebraically equivalent to
the two-stage Appendix A predict–update equations. -/
theorem kalmanStepResidual_eq_zero_iff [Fintype nu] (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (z : nz → ℝ) (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (xCurr : nx → ℝ)
    (PCurr : Matrix nx nx ℝ) :
    kalmanStateStepResidual F B H u f Q R z xPrev PPrev xCurr = 0 ∧
      kalmanCovStepResidual F H Q R PPrev PCurr = 0 ↔
      let xPred := F *ᵥ xPrev + B *ᵥ u + f; let PPred := F * PPrev * Fᵀ + Q
      let K := kalmanStepGain F H Q R PPrev
      xCurr = xPred + K *ᵥ (z - H *ᵥ xPred) ∧ PCurr = (1 - K * H) * PPred := by
  dsimp only; set xPred := F *ᵥ xPrev + B *ᵥ u + f; set PPred := F * PPrev * Fᵀ + Q
  set K := kalmanStepGain F H Q R PPrev
  have hState : xCurr - (1 - K * H) *ᵥ xPred - K *ᵥ z = 0 ↔
      xCurr = xPred + K *ᵥ (z - H *ᵥ xPred) := by
    have hid : (1 - K * H) *ᵥ xPred + K *ᵥ z = xPred + K *ᵥ (z - H *ᵥ xPred) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel
    rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm, hid]
  rw [kalmanStateStepResidual_def, kalmanCovStepResidual_def]
  exact and_congr hState sub_eq_zero
/-- Step-residual equivalence specialized to the previous Appendix A filter pair. -/
theorem kalmanStepResidual_dkf_eq_zero_iff [Fintype nu]
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (k : ℕ) (xCurr : nx → ℝ) (PCurr : Matrix nx nx ℝ) :
    kalmanStateStepResidual (op.F (k + 1)) (op.B (k + 1)) (op.H (k + 1)) (op.u (k + 1))
        (op.f (k + 1)) (op.Q (k + 1)) (op.R (k + 1)) (z (k + 1))
        (dkfFilteredState op x₀ P₀ z k) (dkfFilteredCov op P₀ k) xCurr = 0 ∧
      kalmanCovStepResidual (op.F (k + 1)) (op.H (k + 1)) (op.Q (k + 1)) (op.R (k + 1))
        (dkfFilteredCov op P₀ k) PCurr = 0 ↔
      xCurr = dkfFilteredState op x₀ P₀ z (k + 1) ∧ PCurr = dkfFilteredCov op P₀ (k + 1) := by
  rw [kalmanStepResidual_eq_zero_iff]
  have hK : kalmanStepGain (op.F (k + 1)) (op.H (k + 1)) (op.Q (k + 1)) (op.R (k + 1))
      (dkfFilteredCov op P₀ k) = dkfGain op P₀ k := by
    rw [kalmanStepGain_eq, dkfGain_apply, dkfInnovCov_apply, dkfPredictedCov_apply]
  simp only [hK]
  rw [dkfFilteredState_succ, dkfFilteredCov_succ, dkfPredictedState_apply,
    dkfInnovation_apply, dkfPredictedState_apply, dkfPredictedCov_apply]

/-- Global stacked Kalman residual $\mathbf{r}(\mathbf{x}, \mathbf{d})$ over `Fin n_t`, pairing
state and covariance step residuals at every epoch `k.val + 1` ($1 \le k + 1 \le n_t$). -/
noncomputable def kalmanGlobalResidual [Fintype nu] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) (P : Fin n_t → Matrix nx nx ℝ) :
    Fin n_t → (nx → ℝ) × Matrix nx nx ℝ := fun k ↦
  (kalmanStateStepResidual (op.F (k.val + 1)) (op.B (k.val + 1)) (op.H (k.val + 1))
    (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1)) (op.R (k.val + 1)) (z (k.val + 1))
    (prevStepVal x₀ x k) (prevStepVal P₀ P k) (x k),
   kalmanCovStepResidual (op.F (k.val + 1)) (op.H (k.val + 1)) (op.Q (k.val + 1))
    (op.R (k.val + 1)) (prevStepVal P₀ P k) (P k))
lemma kalmanGlobalResidual_def [Fintype nu] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) (P : Fin n_t → Matrix nx nx ℝ) :
    kalmanGlobalResidual op x₀ P₀ z x P = fun k ↦
      (kalmanStateStepResidual (op.F (k.val + 1)) (op.B (k.val + 1)) (op.H (k.val + 1))
        (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1)) (op.R (k.val + 1))
        (z (k.val + 1)) (prevStepVal x₀ x k) (prevStepVal P₀ P k) (x k),
       kalmanCovStepResidual (op.F (k.val + 1)) (op.H (k.val + 1)) (op.Q (k.val + 1))
        (op.R (k.val + 1)) (prevStepVal P₀ P k) (P k)) := rfl
@[simp, grind =] lemma kalmanGlobalResidual_apply [Fintype nu] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) (P : Fin n_t → Matrix nx nx ℝ) (k : Fin n_t) :
    kalmanGlobalResidual op x₀ P₀ z x P k =
      (kalmanStateStepResidual (op.F (k.val + 1)) (op.B (k.val + 1)) (op.H (k.val + 1))
        (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1)) (op.R (k.val + 1))
        (z (k.val + 1)) (prevStepVal x₀ x k) (prevStepVal P₀ P k) (x k),
       kalmanCovStepResidual (op.F (k.val + 1)) (op.H (k.val + 1)) (op.Q (k.val + 1))
        (op.R (k.val + 1)) (prevStepVal P₀ P k) (P k)) := rfl
/-- Global unique-solvability characterization: `kalmanGlobalResidual op x₀ P₀ z x P = 0` over
`Fin n_t` if and only if `(x, P)` equals `(dkfFilteredState, dkfFilteredCov)` at every step. -/
theorem kalmanGlobalResidual_eq_zero_iff [Fintype nu] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) (P : Fin n_t → Matrix nx nx ℝ) :
    kalmanGlobalResidual op x₀ P₀ z x P = 0 ↔ ∀ k : Fin n_t,
      x k = dkfFilteredState op x₀ P₀ z (k.val + 1) ∧ P k = dkfFilteredCov op P₀ (k.val + 1) := by
  constructor
  · intro hres
    have hstep : ∀ m : ℕ, ∀ k : Fin n_t, k.val = m →
        x k = dkfFilteredState op x₀ P₀ z (m + 1) ∧ P k = dkfFilteredCov op P₀ (m + 1) := by
      intro m; induction m with
      | zero =>
        intro k hk; have hpair := Prod.ext_iff.mp (congr_fun hres k)
        rw [kalmanGlobalResidual_apply, prevStepVal_eq_of_zero x₀ x hk,
          prevStepVal_eq_of_zero P₀ P hk, hk] at hpair
        exact (kalmanStepResidual_dkf_eq_zero_iff op x₀ P₀ z 0 (x k) (P k)).mp hpair
      | succ m ih =>
        intro k hk; obtain ⟨ihx, ihP⟩ := ih ⟨m, by omega⟩ rfl
        have hpair := Prod.ext_iff.mp (congr_fun hres k)
        rw [kalmanGlobalResidual_apply, prevStepVal_eq_of_succ x₀ x (by omega) hk,
          prevStepVal_eq_of_succ P₀ P (by omega) hk, ihx, ihP, hk] at hpair
        exact (kalmanStepResidual_dkf_eq_zero_iff op x₀ P₀ z (m + 1) (x k) (P k)).mp hpair
    exact fun k ↦ hstep k.val k rfl
  · intro hsol; funext k
    have hpS : prevStepVal x₀ x k = dkfFilteredState op x₀ P₀ z k.val := by
      rcases hk : k.val with _ | m
      · exact prevStepVal_eq_of_zero x₀ x hk
      · rw [prevStepVal_eq_of_succ x₀ x (by omega) hk]; exact (hsol ⟨m, by omega⟩).1
    have hpP : prevStepVal P₀ P k = dkfFilteredCov op P₀ k.val := by
      rcases hk : k.val with _ | m
      · exact prevStepVal_eq_of_zero P₀ P hk
      · rw [prevStepVal_eq_of_succ P₀ P (by omega) hk]; exact (hsol ⟨m, by omega⟩).2
    have hpair := (kalmanStepResidual_dkf_eq_zero_iff op x₀ P₀ z k.val (x k) (P k)).mpr (hsol k)
    rw [kalmanGlobalResidual_apply, hpS, hpP]; exact Prod.ext hpair.1 hpair.2
/-- Unique functional form of the solution to `kalmanGlobalResidual op x₀ P₀ z x P = 0`. -/
theorem kalmanGlobalResidual_eq_zero_unique [Fintype nu] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) (P : Fin n_t → Matrix nx nx ℝ) :
    kalmanGlobalResidual op x₀ P₀ z x P = 0 ↔
      x = (fun k ↦ dkfFilteredState op x₀ P₀ z (k.val + 1)) ∧
      P = (fun k ↦ dkfFilteredCov op P₀ (k.val + 1)) := by
  rw [kalmanGlobalResidual_eq_zero_iff]
  exact ⟨fun h ↦ ⟨funext fun k ↦ (h k).1, funext fun k ↦ (h k).2⟩,
    by rintro ⟨rfl, rfl⟩ k; exact ⟨rfl, rfl⟩⟩
/-- Under shifted covariance well-posedness, the unique zero of `kalmanGlobalResidual` has PSD
filtered/predicted covariances and PD invertible innovation covariances at every step. -/
theorem kalmanGlobalResidual_eq_zero_wellPosed [Fintype nu] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)))
    (z : ℕ → nz → ℝ) {x : Fin n_t → nx → ℝ} {P : Fin n_t → Matrix nx nx ℝ}
    (hres : kalmanGlobalResidual op x₀ P₀ z x P = 0) (k : Fin n_t) :
    (P k).PosSemidef ∧ (dkfPredictedCov op P₀ k.val).PosSemidef ∧
      (dkfInnovCov op P₀ k.val).PosDef ∧ IsUnit (dkfInnovCov op P₀ k.val) := by
  have hsol := (kalmanGlobalResidual_eq_zero_iff op x₀ P₀ z x P).mp hres k; rw [hsol.2]
  exact ⟨posSemidef_dkfFilteredCov hCov (k.val + 1), posSemidef_dkfPredictedCov hCov k.val,
    posDef_dkfInnovCov hCov k.val, isUnit_dkfInnovCov hCov k.val⟩
end Residuals

/-! ### 4. Intended-Domain `Fin 2` Non-Vacuity and Negative Witnesses -/

section Witnesses

private def twoDimWeightedCov (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => a + 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2

private lemma posDef_twoDimWeightedCov {a : ℝ} (ha : 0 < a) : (twoDimWeightedCov a).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [twoDimWeightedCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ twoDimWeightedCov a *ᵥ x =
      a * x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, twoDimWeightedCov,
      Matrix.of_apply, Fin.isValue]; ring
  rw [hquad]; rcases hne with h0 | h1
  · nlinarith [mul_pos ha (sq_pos_of_ne_zero h0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [mul_nonneg ha.le (sq_nonneg (x 0)), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

private def witnessP0 : Matrix (Fin 2) (Fin 2) ℝ := twoDimWeightedCov 1
private def witnessQ : Matrix (Fin 2) (Fin 2) ℝ := twoDimWeightedCov 2
private def witnessR : Matrix (Fin 2) (Fin 2) ℝ := twoDimWeightedCov 3
private def witnessF : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
private def witnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
private def witnessH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
private def witnessOp : LinearStateSpaceOperators (Fin 2) (Fin 2) (Fin 2) where
  F := fun _ ↦ witnessF; B := fun _ ↦ witnessB; H := fun _ ↦ witnessH
  u := fun _ ↦ ![1, 2]; f := fun _ ↦ ![1, -1]; Q := fun _ ↦ witnessQ; R := fun _ ↦ witnessR
private lemma isWellPosed_witness :
    IsWellPosedStateSpaceCov witnessP0 witnessOp.Q witnessOp.R := by
  rw [isWellPosedStateSpaceCov_iff]
  exact ⟨(posDef_twoDimWeightedCov one_pos).posSemidef,
    fun _ ↦ (posDef_twoDimWeightedCov two_pos).posSemidef,
    fun _ ↦ posDef_twoDimWeightedCov (by norm_num)⟩
private lemma ne_one_of_offDiag_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 0 1 ≠ 0) :
    M ≠ 1 := fun h1 ↦ h (by simpa using congr_fun (congr_fun h1 0) 1)

/-- Positive intended-domain witness on `Fin 2`: non-diagonal SPD `(P₀, Q, R)` satisfying
`IsWellPosedStateSpaceCov`, non-identity coupled `(F, B, H)` with nonzero forcing `f`, concrete
`IsGaussianRealization` and `IsSecondOrderRealization` on a `[Nontrivial]` probability space,
$L^2(P)$ propagation, and exact vanishing of `kalmanGlobalResidual` with nontrivial `P_1 ≠ P_0`. -/
theorem exists_dkf_realization_and_residual_zero_fin_two :
    ∃ (m₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (op : LinearStateSpaceOperators (Fin 2) (Fin 2) (Fin 2))
      (_ : IsWellPosedStateSpaceCov P₀ op.Q op.R) (Ω : Type) (_ : MeasurableSpace Ω)
      (_ : Nontrivial Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ) (v : ℕ → Ω → Fin 2 → ℝ)
      (z : ℕ → Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (Pseq : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      P₀ 0 1 ≠ 0 ∧ (∀ k, op.Q k 0 1 ≠ 0) ∧ (∀ k, op.R k 0 1 ≠ 0) ∧
      (∀ k, op.F k ≠ 1 ∧ op.B k ≠ 1 ∧ op.H k ≠ 1) ∧ (∀ k, op.u k ≠ 0 ∧ op.f k ≠ 0) ∧
      IsGaussianRealization m₀ P₀ op.Q op.R P x₀ w v ∧
      IsSecondOrderRealization m₀ P₀ op.Q op.R P x₀ w v ∧
      (∀ k i, MemLp (fun ω ↦ forcedStateTrajectory op x₀ w k ω i) 2 P) ∧
      (∀ k i, MemLp (fun ω ↦ forcedMeasurementSeq op x₀ w v k ω i) 2 P) ∧
      kalmanGlobalResidual op m₀ P₀ z x Pseq = 0 ∧
      (∀ k : Fin 2, (dkfInnovCov op P₀ k.val).PosDef) ∧ Pseq 0 ≠ P₀ := by
  let m₀ : Fin 2 → ℝ := ![1, -1]
  let μFam : Unit ⊕ ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 2))
    | Sum.inl () => multivariateGaussian (WithLp.toLp 2 m₀) witnessP0
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 witnessQ
    | Sum.inr (Sum.inr _) => multivariateGaussian 0 witnessR
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ EuclideanSpace ℝ (Fin 2)) μFam
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inl k)) ω).ofLp
  let v : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inr k)) ω).ofLp
  have hGauss : IsGaussianRealization m₀ witnessP0 witnessOp.Q witnessOp.R P x₀ w v := by
    rw [isGaussianRealization_iff]
    refine ⟨by simpa [x₀, μFam] using hX_law (Sum.inl ()),
      fun k ↦ by simpa [w, μFam, witnessOp] using hX_law (Sum.inr (Sum.inl k)),
      fun k ↦ by simpa [v, μFam, witnessOp] using hX_law (Sum.inr (Sum.inr k)), ?_⟩
    let g : (idx : Unit ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 2) →
        ShockSpace (Fin 2) (Fin 2) (Fin 2) idx
      | Sum.inl _ => WithLp.ofLp | Sum.inr (Sum.inl _) => WithLp.ofLp
      | Sum.inr (Sum.inr _) => WithLp.ofLp
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (_ | _ | _) <;> exact (PiLp.continuous_ofLp 2 _).measurable
    convert hX_ind.comp g hg_meas using 1; ext idx
    rcases idx with ⟨⟨⟩⟩ | k | k <;> simp [g, x₀, w, v, shockFamily_inl,
      shockFamily_inr_inl, shockFamily_inr_inr]
  have hSO := hGauss.isSecondOrderRealization isWellPosed_witness
  have hSO_raw := (isSecondOrderRealization_iff m₀ witnessP0 _ _ P x₀ w v).mp hSO
  have hNontriv : Nontrivial Ω := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hv0 : v 0 = fun _ ↦ v 0 ω₀ := funext fun ω ↦ congr_arg (v 0) (Subsingleton.elim ω ω₀)
    have h00 := congr_fun (congr_fun (hSO_raw.2.2.2.2.2.2.2.2.1 0) 0) 0
    rw [hv0, vecCov_const] at h00; simp [witnessOp, witnessR, twoDimWeightedCov] at h00
    norm_num at h00
  obtain ⟨ω₀⟩ := P.nonempty_of_neZero
  let z : ℕ → Fin 2 → ℝ := fun k ↦ forcedMeasurementSeq witnessOp x₀ w v k ω₀
  let x : Fin 2 → Fin 2 → ℝ := fun k ↦ dkfFilteredState witnessOp m₀ witnessP0 z (k.val + 1)
  let Pseq : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ dkfFilteredCov witnessOp witnessP0 (k.val + 1)
  have hP0_ne : Pseq 0 ≠ witnessP0 := by
    have hPpred1 : dkfPredictedCov witnessOp witnessP0 0 =
        Matrix.of fun | 0, 0 => 9 | 0, 1 => 4 | 1, 0 => 4 | 1, 1 => 4 := by
      ext i j; rw [dkfPredictedCov_apply, dkfFilteredCov_zero]; fin_cases i <;> fin_cases j <;>
        simp [witnessOp, witnessF, witnessP0, witnessQ, twoDimWeightedCov, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    have hS1 : dkfInnovCov witnessOp witnessP0 0 =
        Matrix.of fun | 0, 0 => 25 | 0, 1 => 9 | 1, 0 => 9 | 1, 1 => 6 := by
      ext i j; rw [dkfInnovCov_apply, hPpred1]; fin_cases i <;> fin_cases j <;>
        simp [witnessOp, witnessH, witnessR, twoDimWeightedCov, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    let S1Inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun
      | 0, 0 => (6 : ℝ) / 69 | 0, 1 => (-9 : ℝ) / 69
      | 1, 0 => (-9 : ℝ) / 69 | 1, 1 => (25 : ℝ) / 69
    have hS1Inv : (dkfInnovCov witnessOp witnessP0 0)⁻¹ = S1Inv := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; rw [hS1]; fin_cases i <;> fin_cases j <;>
        simp [S1Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hP1 : Pseq 0 0 0 = (143 : ℝ) / 69 := by
      dsimp only [Pseq]; rw [Fin.val_zero, zero_add, dkfFilteredCov_succ, dkfGain_apply, hS1Inv,
        hPpred1]; simp [witnessOp, witnessH, S1Inv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    intro heq; have h00 := congr_fun (congr_fun heq 0) 0
    rw [hP1] at h00; simp [witnessP0, twoDimWeightedCov] at h00; norm_num at h00
  exact ⟨m₀, witnessP0, witnessOp, isWellPosed_witness, Ω, mΩ, hNontriv, P, hP, x₀, w, v, z, x,
    Pseq, by simp [witnessP0, twoDimWeightedCov],
    fun _ ↦ by simp [witnessOp, witnessQ, twoDimWeightedCov],
    fun _ ↦ by simp [witnessOp, witnessR, twoDimWeightedCov],
    fun _ ↦ ⟨ne_one_of_offDiag_ne_zero (by simp [witnessOp, witnessF]),
      ne_one_of_offDiag_ne_zero (by simp [witnessOp, witnessB]),
      ne_one_of_offDiag_ne_zero (by simp [witnessOp, witnessH])⟩,
    fun k ↦ ⟨fun h ↦ by have h0 := congr_fun h 0; simp [witnessOp] at h0,
      fun h ↦ by have h0 := congr_fun h 0; simp [witnessOp] at h0⟩,
    hGauss, hSO, memLp_forcedStateTrajectory witnessOp hSO_raw.1 (fun k ↦ hSO_raw.2.1 (k + 1)),
    memLp_forcedMeasurementSeq witnessOp hSO_raw.1 hSO_raw.2.1 hSO_raw.2.2.1,
    (kalmanGlobalResidual_eq_zero_iff witnessOp m₀ witnessP0 z x Pseq).mpr fun _ ↦ ⟨rfl, rfl⟩,
    fun k ↦ posDef_dkfInnovCov (isWellPosedStateSpaceCov_shift isWellPosed_witness) k.val, hP0_ne⟩
/-- Negative trajectory witness on `Fin 2`: perturbing the filtered trajectory produces a
strictly nonzero `kalmanGlobalResidual` with explicit nonzero components. -/
theorem exists_perturbed_trajectory_residual_ne_zero_fin_two :
    ∃ (m₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (op : LinearStateSpaceOperators (Fin 2) (Fin 2) (Fin 2))
      (_ : IsWellPosedStateSpaceCov P₀ op.Q op.R)
      (z : ℕ → Fin 2 → ℝ) (xPert : Fin 2 → Fin 2 → ℝ) (PPert : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      kalmanGlobalResidual op m₀ P₀ z xPert PPert ≠ 0 ∧
      (kalmanGlobalResidual op m₀ P₀ z xPert PPert 0).1 0 = 1 ∧
      (kalmanGlobalResidual op m₀ P₀ z xPert PPert 0).2 0 0 = 1 := by
  let m₀ : Fin 2 → ℝ := ![1, -1]; let z : ℕ → Fin 2 → ℝ := fun _ ↦ ![2, 1]
  let xPert : Fin 2 → Fin 2 → ℝ := fun k ↦ dkfFilteredState witnessOp m₀ witnessP0 z (k.val + 1) +
    ![1, 0]
  let PPert : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ dkfFilteredCov witnessOp witnessP0
    (k.val + 1) + 1
  have hstep0 := (kalmanStepResidual_dkf_eq_zero_iff witnessOp m₀ witnessP0 z 0
    (dkfFilteredState witnessOp m₀ witnessP0 z 1) (dkfFilteredCov witnessOp witnessP0 1)).mpr
    ⟨rfl, rfl⟩
  have hState0 : (kalmanGlobalResidual witnessOp m₀ witnessP0 z xPert PPert 0).1 0 = 1 := by
    rw [kalmanGlobalResidual_apply, prevStepVal_zero, prevStepVal_zero, Fin.val_zero]
    have h0s := hstep0.1; rw [dkfFilteredState_zero, dkfFilteredCov_zero] at h0s
    rw [show xPert 0 = dkfFilteredState witnessOp m₀ witnessP0 z 1 + ![1, 0] from rfl,
      kalmanStateStepResidual_add_curr, h0s, zero_add]; simp
  have hCov0 : (kalmanGlobalResidual witnessOp m₀ witnessP0 z xPert PPert 0).2 0 0 = 1 := by
    rw [kalmanGlobalResidual_apply, prevStepVal_zero, prevStepVal_zero, Fin.val_zero]
    have h0c := hstep0.2; rw [dkfFilteredCov_zero] at h0c
    rw [show PPert 0 = dkfFilteredCov witnessOp witnessP0 1 + 1 from rfl,
      kalmanCovStepResidual_add_curr, h0c, zero_add]; simp
  exact ⟨m₀, witnessP0, witnessOp, isWellPosed_witness, z, xPert, PPert, fun hzero ↦ by
    have h0 := congr_fun (congr_arg Prod.fst (congr_fun hzero 0)) 0
    rw [hState0] at h0; norm_num at h0, hState0, hCov0⟩
/-- Negative well-posedness witness on `Fin 2`: replacing measurement covariance `R` by the
indefinite diagonal matrix `diag(-2, 3)` violates `IsWellPosedStateSpaceCov`. -/
theorem exists_not_isWellPosedStateSpaceCov_dkf_fin_two :
    ∃ (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (op : LinearStateSpaceOperators (Fin 2) (Fin 2) (Fin 2)),
      ¬ IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) := by
  let badOp : LinearStateSpaceOperators (Fin 2) (Fin 2) (Fin 2) :=
    { witnessOp with R := fun _ ↦ Matrix.diagonal ![-2, 3] }
  refine ⟨witnessP0, badOp, fun h ↦ ?_⟩
  have hpos := (((isWellPosedStateSpaceCov_iff _ _ _).mp h).2.2 0).dotProduct_mulVec_pos
    (x := (![1, 0] : Fin 2 → ℝ))
    (fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa using congr_fun h0 (0 : Fin 2)))
  simp [badOp, Fin.sum_univ_two, dotProduct, Matrix.mulVec] at hpos; linarith
end Witnesses
end Papers.arxiv_2509_07474
