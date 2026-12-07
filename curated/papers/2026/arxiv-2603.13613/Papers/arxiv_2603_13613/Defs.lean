module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos C. Rodriguez, "Robust Sequential
   Tracking via Bounded Information Geometry and Non-Parametric Field Actions", arXiv:2603.13613
   (v1), https://arxiv.org/abs/2603.13613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MahalanobisEllipsoid.Basic
public import PaperLib.InformationTheory.Divergence.AlphaDivergence.Basic
public import PaperLib.InformationTheory.Divergence.AlphaDivergence.Gaussian
public import PaperLib.InformationTheory.QuantumEntropy.BlochSphere
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.RenyiDivergence
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Shared Definitions for `arXiv:2603.13613v1`

Canonical definitions and definitional unfolding lemmas for Carlos C. Rodriguez, *Robust
Sequential Tracking via Bounded Information Geometry and Non-Parametric Field Actions*
(`arXiv:2603.13613v1`).
-/

public section

noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_13613

/-- Non-parametric field action functional $\mathcal{A}[\pi]$ (Eq. 3). -/
def fieldAction {F : Type*} [MeasurableSpace F] (ν αtilde lam : ℝ) (Iδ π : F → ℝ)
    (P₀ : Measure F) : ℝ :=
  ∫ f, ((π f ^ (1 - ν) - π f) / ν - αtilde * π f ^ (1 - ν) * Iδ f - lam * π f) ∂P₀
theorem fieldAction_def {F : Type*} [MeasurableSpace F] (ν αtilde lam : ℝ) (Iδ π : F → ℝ)
    (P₀ : Measure F) : fieldAction ν αtilde lam Iδ π P₀ =
      ∫ f, ((π f ^ (1 - ν) - π f) / ν - αtilde * π f ^ (1 - ν) * Iδ f - lam * π f) ∂P₀ := by
  rw [fieldAction]

/-- Bounded probability droplet density $\pi^*(f)$ (Eq. 5). -/
def dropletDensity {F : Type*} (ν α Z : ℝ) (Iδ : F → ℝ) (f : F) : ℝ :=
  Z⁻¹ * (max 0 (1 - ν * α * Iδ f)) ^ (1 / ν)
theorem dropletDensity_def {F : Type*} (ν α Z : ℝ) (Iδ : F → ℝ) (f : F) :
    dropletDensity ν α Z Iδ f = Z⁻¹ * (max 0 (1 - ν * α * Iδ f)) ^ (1 / ν) := by
  rw [dropletDensity]

/-- Repaired 1D Gaussian $\delta$-overlap integral (Eq. 8 repair). -/
def gaussianDeltaOverlap (δ v v₀ : ℝ) : ℝ :=
  v ^ ((1 - δ) / 2) * v₀ ^ (δ / 2) / Real.sqrt (δ * v₀ + (1 - δ) * v)
theorem gaussianDeltaOverlap_def (δ v v₀ : ℝ) : gaussianDeltaOverlap δ v v₀ =
    v ^ ((1 - δ) / 2) * v₀ ^ (δ / 2) / Real.sqrt (δ * v₀ + (1 - δ) * v) := by
  rw [gaussianDeltaOverlap]

/-- Pointwise generalized Gaussian overlap via `ProbabilityTheory.mahalanobisSq`. -/
def pointOverlap {d : ℕ} (δ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / 2) * δ * (1 - δ) * ProbabilityTheory.mahalanobisSq μ S y)
theorem pointOverlap_def {d : ℕ} (δ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ y : EuclideanSpace ℝ (Fin d)) : pointOverlap δ S μ y =
      Real.exp (-(1 / 2) * δ * (1 - δ) * ProbabilityTheory.mahalanobisSq μ S y) := by
  rw [pointOverlap]

/-- Overlap cutoff threshold $1 - \delta(1 - \delta) / (\nu \alpha)$. -/
def dropletThreshold (δ ν α : ℝ) : ℝ := 1 - δ * (1 - δ) / (ν * α)
theorem dropletThreshold_def (δ ν α : ℝ) :
    dropletThreshold δ ν α = 1 - δ * (1 - δ) / (ν * α) := by rw [dropletThreshold]
/-- Squared Mahalanobis cutoff radius corresponding to `dropletThreshold`. -/
def mahalanobisCutoffSq (δ ν α : ℝ) : ℝ :=
  -(2 / (δ * (1 - δ))) * Real.log (dropletThreshold δ ν α)
theorem mahalanobisCutoffSq_def (δ ν α : ℝ) : mahalanobisCutoffSq δ ν α =
    -(2 / (δ * (1 - δ))) * Real.log (dropletThreshold δ ν α) := by rw [mahalanobisCutoffSq]

/-- Truncated droplet point weight $w_i$. -/
def dropletPointWeight {d : ℕ} (δ ν α : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if pointOverlap δ S μ y < dropletThreshold δ ν α then 0 else pointOverlap δ S μ y
theorem dropletPointWeight_def {d : ℕ} (δ ν α : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ y : EuclideanSpace ℝ (Fin d)) : dropletPointWeight δ ν α S μ y =
      if pointOverlap δ S μ y < dropletThreshold δ ν α then 0 else pointOverlap δ S μ y := by
  rw [dropletPointWeight]
/-- Total truncated droplet weight $W = \sum_i w_i$ across a point cloud. -/
def dropletTotalWeight {n d : ℕ} (δ ν α : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, dropletPointWeight δ ν α S μ (Y i)
theorem dropletTotalWeight_def {n d : ℕ} (δ ν α : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    dropletTotalWeight δ ν α S μ Y = ∑ i, dropletPointWeight δ ν α S μ (Y i) := by
  rw [dropletTotalWeight]

/-- Fixed-point droplet mean update $\boldsymbol{\mu}_{k+1}$ (Algorithm 1, Phase 2). -/
def dropletUpdateMean {n d : ℕ} (δ ν α : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if dropletTotalWeight δ ν α S μ Y = 0 then μ
  else (dropletTotalWeight δ ν α S μ Y)⁻¹ • ∑ i, dropletPointWeight δ ν α S μ (Y i) • Y i
theorem dropletUpdateMean_def {n d : ℕ} (δ ν α : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    dropletUpdateMean δ ν α S μ Y = if dropletTotalWeight δ ν α S μ Y = 0 then μ else
      (dropletTotalWeight δ ν α S μ Y)⁻¹ • ∑ i, dropletPointWeight δ ν α S μ (Y i) • Y i := by
  rw [dropletUpdateMean]
/-- Fixed-point droplet covariance update $\boldsymbol{\Sigma}_{k+1}$ (Algorithm 1, Phase 2). -/
def dropletUpdateCov {n d : ℕ} (δ ν α : ℝ) (S Rmin : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  if dropletTotalWeight δ ν α S μ Y = 0 then S
  else let μ_next := dropletUpdateMean δ ν α S μ Y
    (dropletTotalWeight δ ν α S μ Y)⁻¹ • (∑ i, dropletPointWeight δ ν α S μ (Y i) •
      Matrix.vecMulVec (Y i - μ_next).ofLp (Y i - μ_next).ofLp) + Rmin
theorem dropletUpdateCov_def {n d : ℕ} (δ ν α : ℝ) (S Rmin : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    dropletUpdateCov δ ν α S Rmin μ Y = if dropletTotalWeight δ ν α S μ Y = 0 then S else
      let μ_next := dropletUpdateMean δ ν α S μ Y
      (dropletTotalWeight δ ν α S μ Y)⁻¹ • (∑ i, dropletPointWeight δ ν α S μ (Y i) •
        Matrix.vecMulVec (Y i - μ_next).ofLp (Y i - μ_next).ofLp) + Rmin := by
  rw [dropletUpdateCov]

/-- Unconstrained empirical sample mean over a point cloud `Y`. -/
def unconstrainedSampleMean {n d : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹) • ∑ i : Fin n, Y i
theorem unconstrainedSampleMean_def {n d : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    unconstrainedSampleMean Y = ((n : ℝ)⁻¹) • ∑ i : Fin n, Y i := by
  rw [unconstrainedSampleMean]
/-- Unconstrained empirical sample covariance over `Y` with covariance floor `Rmin`. -/
def unconstrainedSampleCov {n d : ℕ} (Rmin : Matrix (Fin d) (Fin d) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let μ_bar := unconstrainedSampleMean Y
  ((n : ℝ)⁻¹) • (∑ i : Fin n, Matrix.vecMulVec (Y i - μ_bar).ofLp (Y i - μ_bar).ofLp) + Rmin
theorem unconstrainedSampleCov_def {n d : ℕ} (Rmin : Matrix (Fin d) (Fin d) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) : unconstrainedSampleCov Rmin Y =
      let μ_bar := unconstrainedSampleMean Y
      ((n : ℝ)⁻¹) • (∑ i : Fin n, Matrix.vecMulVec (Y i - μ_bar).ofLp (Y i - μ_bar).ofLp) +
        Rmin := by rw [unconstrainedSampleCov]

/-- Phase 1 kinematic state mean prediction $\boldsymbol{\mu}_0 = F \boldsymbol{\mu}_{t-1}$. -/
def phase1PredMean {nx : ℕ} (F : Matrix (Fin nx) (Fin nx) ℝ)
    (μ : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nx) := F.toEuclideanLin μ
theorem phase1PredMean_def {nx : ℕ} (F : Matrix (Fin nx) (Fin nx) ℝ)
    (μ : EuclideanSpace ℝ (Fin nx)) : phase1PredMean F μ = F.toEuclideanLin μ := by
  rw [phase1PredMean]
/-- Phase 1 kinematic covariance prediction
$\boldsymbol{\Sigma}_0 = F \boldsymbol{\Sigma}_{t-1} F^T + Q$. -/
def phase1PredCov {nx : ℕ} (F Q Sprev : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ := ProbabilityTheory.kalmanTimeUpdateCov F 1 Q Sprev
theorem phase1PredCov_def {nx : ℕ} (F Q Sprev : Matrix (Fin nx) (Fin nx) ℝ) :
    phase1PredCov F Q Sprev = ProbabilityTheory.kalmanTimeUpdateCov F 1 Q Sprev := by
  rw [phase1PredCov]
/-- Single Phase 2 manifold projection step updating
$(\boldsymbol{\mu}_k, \boldsymbol{\Sigma}_k)$. -/
def phase2Step {n d : ℕ} (δ ν α : ℝ) (Rmin : Matrix (Fin d) (Fin d) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d))
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  (dropletUpdateMean δ ν α st.2 st.1 Y, dropletUpdateCov δ ν α st.2 Rmin st.1 Y)
theorem phase2Step_def {n d : ℕ} (δ ν α : ℝ) (Rmin : Matrix (Fin d) (Fin d) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d))
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) : phase2Step δ ν α Rmin Y st =
      (dropletUpdateMean δ ν α st.2 st.1 Y, dropletUpdateCov δ ν α st.2 Rmin st.1 Y) := by
  rw [phase2Step]
/-- `k`-fold Phase 2 fixed-point iteration on $(\boldsymbol{\mu}_k, \boldsymbol{\Sigma}_k)$. -/
def phase2Iterate {n d : ℕ} (δ ν α : ℝ) (Rmin : Matrix (Fin d) (Fin d) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ := (phase2Step δ ν α Rmin Y)^[k] st
theorem phase2Iterate_def {n d : ℕ} (δ ν α : ℝ) (Rmin : Matrix (Fin d) (Fin d) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :
    phase2Iterate δ ν α Rmin Y k st = (phase2Step δ ν α Rmin Y)^[k] st := by
  rw [phase2Iterate]
/-- Phase 3 Kalman precision mean update
$\boldsymbol{\mu}_t = \boldsymbol{\mu}_0 + K(\boldsymbol{\mu}_k - H\boldsymbol{\mu}_0)$. -/
def phase3UpdateMean {nx nz : ℕ} (H : Matrix (Fin nz) (Fin nx) ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (S₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (μk : EuclideanSpace ℝ (Fin nz)) (Sk : Matrix (Fin nz) (Fin nz) ℝ) :
    EuclideanSpace ℝ (Fin nx) :=
  μ₀ + (ProbabilityTheory.kalmanFilterGain H Sk S₀).toEuclideanLin (μk - H.toEuclideanLin μ₀)
theorem phase3UpdateMean_def {nx nz : ℕ} (H : Matrix (Fin nz) (Fin nx) ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (S₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (μk : EuclideanSpace ℝ (Fin nz)) (Sk : Matrix (Fin nz) (Fin nz) ℝ) :
    phase3UpdateMean H μ₀ S₀ μk Sk = μ₀ +
      (ProbabilityTheory.kalmanFilterGain H Sk S₀).toEuclideanLin (μk - H.toEuclideanLin μ₀) := by
  rw [phase3UpdateMean]
/-- Phase 3 Kalman precision covariance update
$\boldsymbol{\Sigma}_t = (I - KH)\boldsymbol{\Sigma}_0$. -/
def phase3UpdateCov {nx nz : ℕ} (H : Matrix (Fin nz) (Fin nx) ℝ)
    (S₀ : Matrix (Fin nx) (Fin nx) ℝ) (Sk : Matrix (Fin nz) (Fin nz) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ := ProbabilityTheory.kalmanMeasUpdateCov H Sk S₀
theorem phase3UpdateCov_def {nx nz : ℕ} (H : Matrix (Fin nz) (Fin nx) ℝ)
    (S₀ : Matrix (Fin nx) (Fin nx) ℝ) (Sk : Matrix (Fin nz) (Fin nz) ℝ) :
    phase3UpdateCov H S₀ Sk = ProbabilityTheory.kalmanMeasUpdateCov H Sk S₀ := by
  rw [phase3UpdateCov]
/-- Full three-phase fixed-point geometric tracking step (Algorithm 1). -/
def geometricTrackerStep {n nx nz : ℕ} (δ ν α : ℝ) (F Q : Matrix (Fin nx) (Fin nx) ℝ)
    (H : Matrix (Fin nz) (Fin nx) ℝ) (Rmin : Matrix (Fin nz) (Fin nz) ℝ) (k : ℕ)
    (μprev : EuclideanSpace ℝ (Fin nx)) (Sprev : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin nz)) :
    EuclideanSpace ℝ (Fin nx) × Matrix (Fin nx) (Fin nx) ℝ :=
  let μ₀ := phase1PredMean F μprev; let S₀ := phase1PredCov F Q Sprev
  let sp := phase2Iterate δ ν α Rmin Y k (H.toEuclideanLin μ₀, H * S₀ * Hᵀ)
  (phase3UpdateMean H μ₀ S₀ sp.1 sp.2, phase3UpdateCov H S₀ sp.2)
theorem geometricTrackerStep_def {n nx nz : ℕ} (δ ν α : ℝ)
    (F Q : Matrix (Fin nx) (Fin nx) ℝ) (H : Matrix (Fin nz) (Fin nx) ℝ)
    (Rmin : Matrix (Fin nz) (Fin nz) ℝ) (k : ℕ) (μprev : EuclideanSpace ℝ (Fin nx))
    (Sprev : Matrix (Fin nx) (Fin nx) ℝ) (Y : Fin n → EuclideanSpace ℝ (Fin nz)) :
    geometricTrackerStep δ ν α F Q H Rmin k μprev Sprev Y =
      let μ₀ := phase1PredMean F μprev; let S₀ := phase1PredCov F Q Sprev
      let sp := phase2Iterate δ ν α Rmin Y k (H.toEuclideanLin μ₀, H * S₀ * Hᵀ)
      (phase3UpdateMean H μ₀ S₀ sp.1 sp.2, phase3UpdateCov H S₀ sp.2) := by
  rw [geometricTrackerStep]
/-- Unconstrained sample-moment Kalman tracker baseline step for comparison with Algorithm 1. -/
def unconstrainedTrackerStep {n nx nz : ℕ} (F Q : Matrix (Fin nx) (Fin nx) ℝ)
    (H : Matrix (Fin nz) (Fin nx) ℝ) (Rmin : Matrix (Fin nz) (Fin nz) ℝ)
    (μprev : EuclideanSpace ℝ (Fin nx)) (Sprev : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin nz)) :
    EuclideanSpace ℝ (Fin nx) × Matrix (Fin nx) (Fin nx) ℝ :=
  let μ₀ := phase1PredMean F μprev; let S₀ := phase1PredCov F Q Sprev
  let μu := unconstrainedSampleMean Y; let Su := unconstrainedSampleCov Rmin Y
  (phase3UpdateMean H μ₀ S₀ μu Su, phase3UpdateCov H S₀ Su)
theorem unconstrainedTrackerStep_def {n nx nz : ℕ} (F Q : Matrix (Fin nx) (Fin nx) ℝ)
    (H : Matrix (Fin nz) (Fin nx) ℝ) (Rmin : Matrix (Fin nz) (Fin nz) ℝ)
    (μprev : EuclideanSpace ℝ (Fin nx)) (Sprev : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin nz)) :
    unconstrainedTrackerStep F Q H Rmin μprev Sprev Y =
      let μ₀ := phase1PredMean F μprev; let S₀ := phase1PredCov F Q Sprev
      let μu := unconstrainedSampleMean Y; let Su := unconstrainedSampleCov Rmin Y
      (phase3UpdateMean H μ₀ S₀ μu Su, phase3UpdateCov H S₀ Su) := by
  rw [unconstrainedTrackerStep]

/-- 6D constant-velocity transition matrix $F(\Delta t)$ (Section 4.1). -/
def kinematicF (dt : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val + 3 = j.val then dt else 0
@[simp, grind =] theorem kinematicF_apply (dt : ℝ) (i j : Fin 6) :
    kinematicF dt i j = if i = j then 1 else if i.val + 3 = j.val then dt else 0 := by
  rw [kinematicF, Matrix.of_apply]
/-- 6D white-noise-acceleration input matrix $G(\Delta t)$ (Section 4.1). -/
def kinematicG (dt : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then dt ^ 2 / 2 else if i.val = j.val + 3 then dt else 0
@[simp, grind =] theorem kinematicG_apply (dt : ℝ) (i : Fin 6) (j : Fin 3) :
    kinematicG dt i j =
      if i.val = j.val then dt ^ 2 / 2 else if i.val = j.val + 3 then dt else 0 := by
  rw [kinematicG, Matrix.of_apply]
/-- 6D discrete white-noise-acceleration process-noise covariance
$Q(\Delta t, \sigma_a)$ (Section 4.1). -/
def kinematicQ (dt σa : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.val < 3 ∧ j.val = i.val then σa ^ 2 * (dt ^ 4 / 4)
    else if i.val < 3 ∧ j.val = i.val + 3 then σa ^ 2 * (dt ^ 3 / 2)
    else if 3 ≤ i.val ∧ j.val + 3 = i.val then σa ^ 2 * (dt ^ 3 / 2)
    else if 3 ≤ i.val ∧ j.val = i.val then σa ^ 2 * dt ^ 2 else 0
@[simp, grind =] theorem kinematicQ_apply (dt σa : ℝ) (i j : Fin 6) :
    kinematicQ dt σa i j =
      if i.val < 3 ∧ j.val = i.val then σa ^ 2 * (dt ^ 4 / 4)
      else if i.val < 3 ∧ j.val = i.val + 3 then σa ^ 2 * (dt ^ 3 / 2)
      else if 3 ≤ i.val ∧ j.val + 3 = i.val then σa ^ 2 * (dt ^ 3 / 2)
      else if 3 ≤ i.val ∧ j.val = i.val then σa ^ 2 * dt ^ 2 else 0 := by
  rw [kinematicQ, Matrix.of_apply]
/-- 3D spatial position projection matrix $H = [I_3 \; 0]$ (Section 4.1). -/
def positionH : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
@[simp, grind =] theorem positionH_apply (i : Fin 3) (j : Fin 6) :
    positionH i j = if i.val = j.val then 1 else 0 := by rw [positionH, Matrix.of_apply]

/-- Single-observation scalar droplet update operator (Section 4.2). -/
def scalarDropletStep (δ ν α : ℝ) (μ₀ v₀ y : ℝ) : ℝ :=
  if Real.exp (-(1 / 2) * δ * (1 - δ) * (y - μ₀) ^ 2 / v₀) < dropletThreshold δ ν α then μ₀
  else y
theorem scalarDropletStep_def (δ ν α : ℝ) (μ₀ v₀ y : ℝ) : scalarDropletStep δ ν α μ₀ v₀ y =
    if Real.exp (-(1 / 2) * δ * (1 - δ) * (y - μ₀) ^ 2 / v₀) < dropletThreshold δ ν α then μ₀
    else y := by rw [scalarDropletStep]
/-- Unconstrained scalar Kalman mean update
$\mu_0 + \frac{v_0}{v_0 + r}(y - \mu_0)$ (Section 4.2). -/
def unconstrainedScalarKalmanStep (μ₀ v₀ r y : ℝ) : ℝ := μ₀ + (v₀ / (v₀ + r)) * (y - μ₀)
theorem unconstrainedScalarKalmanStep_def (μ₀ v₀ r y : ℝ) :
    unconstrainedScalarKalmanStep μ₀ v₀ r y = μ₀ + (v₀ / (v₀ + r)) * (y - μ₀) := by
  rw [unconstrainedScalarKalmanStep]
/-- Linearly inflating prior variance sequence $v_t = v_0 + t Q$ under outlier rejection. -/
def predictedVarSeq (v₀ Q : ℝ) (t : ℕ) : ℝ := v₀ + t * Q
theorem predictedVarSeq_def (v₀ Q : ℝ) (t : ℕ) : predictedVarSeq v₀ Q t = v₀ + t * Q := by
  rw [predictedVarSeq]
/-- Sequential scalar bounded-droplet tracker trajectory $(\mu_t, v_t)$ (Section 4.2). -/
def scalarTrackerSeq (δ ν α r Q : ℝ) (y : ℕ → ℝ) (μ₀ v₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (μ₀, v₀)
  | t + 1 => let st := scalarTrackerSeq δ ν α r Q y μ₀ v₀ t
    if Real.exp (-(1 / 2) * δ * (1 - δ) * (y t - st.1) ^ 2 / st.2) < dropletThreshold δ ν α then
      (st.1, st.2 + Q)
    else (unconstrainedScalarKalmanStep st.1 st.2 r (y t), (st.2 * r) / (st.2 + r) + Q)
@[simp] theorem scalarTrackerSeq_zero (δ ν α r Q : ℝ) (y : ℕ → ℝ) (μ₀ v₀ : ℝ) :
    scalarTrackerSeq δ ν α r Q y μ₀ v₀ 0 = (μ₀, v₀) := by rw [scalarTrackerSeq]
theorem scalarTrackerSeq_succ (δ ν α r Q : ℝ) (y : ℕ → ℝ) (μ₀ v₀ : ℝ) (t : ℕ) :
    scalarTrackerSeq δ ν α r Q y μ₀ v₀ (t + 1) =
      let st := scalarTrackerSeq δ ν α r Q y μ₀ v₀ t
      if Real.exp (-(1 / 2) * δ * (1 - δ) * (y t - st.1) ^ 2 / st.2) < dropletThreshold δ ν α
      then (st.1, st.2 + Q)
      else (unconstrainedScalarKalmanStep st.1 st.2 r (y t), (st.2 * r) / (st.2 + r) + Q) := by
  rw [scalarTrackerSeq]
/-- Sequential unconstrained scalar Kalman filter trajectory $(\mu_t, v_t)$ (Section 4.2). -/
def unconstrainedScalarKalmanSeq (r Q : ℝ) (y : ℕ → ℝ) (μ₀ v₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (μ₀, v₀)
  | t + 1 => let st := unconstrainedScalarKalmanSeq r Q y μ₀ v₀ t
    (unconstrainedScalarKalmanStep st.1 st.2 r (y t), (st.2 * r) / (st.2 + r) + Q)
@[simp] theorem unconstrainedScalarKalmanSeq_zero (r Q : ℝ) (y : ℕ → ℝ) (μ₀ v₀ : ℝ) :
    unconstrainedScalarKalmanSeq r Q y μ₀ v₀ 0 = (μ₀, v₀) := by rw [unconstrainedScalarKalmanSeq]
theorem unconstrainedScalarKalmanSeq_succ (r Q : ℝ) (y : ℕ → ℝ) (μ₀ v₀ : ℝ) (t : ℕ) :
    unconstrainedScalarKalmanSeq r Q y μ₀ v₀ (t + 1) =
      let st := unconstrainedScalarKalmanSeq r Q y μ₀ v₀ t
      (unconstrainedScalarKalmanStep st.1 st.2 r (y t), (st.2 * r) / (st.2 + r) + Q) := by
  rw [unconstrainedScalarKalmanSeq]

/-- Canonical Pauli-$X$ matrix via `TauCeti.pauli`. -/
abbrev pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
/-- Canonical Pauli-$Y$ matrix via `TauCeti.pauli`. -/
abbrev pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
/-- Canonical Pauli-$Z$ matrix via `TauCeti.pauli`. -/
abbrev pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
/-- Maximally mixed single-qubit density matrix $I / 2$. -/
abbrev maximallyMixedQubit : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.blochState 0
/-- Pure north-pole qubit state $|0\rangle\langle 0|$ at Bloch vector $(0, 0, 1)$. -/
abbrev trueQubitMatrix : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.blochState ![0, 0, 1]
/-- Single-qubit Bloch linear-inversion matrix $\frac{1}{2}(I + x X + y Y + z Z)$. -/
abbrev blochMatrix (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.blochState ![x, y, z]

/-- Single-qubit radial quantum $\delta$-information separation relative to $I / 2$. -/
def qubitDeltaDiv (δ r : ℝ) : ℝ :=
  (1 - ((1 + r) ^ δ + (1 - r) ^ δ) / 2) / (δ * (1 - δ))
theorem qubitDeltaDiv_def (δ r : ℝ) :
    qubitDeltaDiv δ r = (1 - ((1 + r) ^ δ + (1 - r) ^ δ) / 2) / (δ * (1 - δ)) := by
  rw [qubitDeltaDiv]
/-- Matrix quantum $\delta$-information separation
$\frac{1}{\delta(1-\delta)}\mathrm{Re}\,\mathrm{Tr}(\delta\rho + (1-\delta)\sigma
- \rho^\delta \sigma^{1-\delta})$. -/
def quantumDeltaDiv {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (ρ σ : Matrix n n ℂ) : ℝ :=
  let prod := cfc (fun t : ℝ ↦ t ^ δ) ρ * cfc (fun t : ℝ ↦ t ^ (1 - δ)) σ
  (1 / (δ * (1 - δ))) * RCLike.re (δ • ρ + (1 - δ) • σ - prod).trace
theorem quantumDeltaDiv_def {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (ρ σ : Matrix n n ℂ) : quantumDeltaDiv δ ρ σ =
      let prod := cfc (fun t : ℝ ↦ t ^ δ) ρ * cfc (fun t : ℝ ↦ t ^ (1 - δ)) σ
      (1 / (δ * (1 - δ))) * RCLike.re (δ • ρ + (1 - δ) • σ - prod).trace := by
  rw [quantumDeltaDiv]

/-- Gaussian Pauli readout distribution $\mathcal{N}(\mathrm{Tr}(\rho S), \sigma^2)$. -/
def pauliReadoutMeasure (ρ S : Matrix (Fin 2) (Fin 2) ℂ) (σ : ℝ≥0) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (RCLike.re (ρ * S).trace) (σ ^ 2)
theorem pauliReadoutMeasure_def (ρ S : Matrix (Fin 2) (Fin 2) ℂ) (σ : ℝ≥0) :
    pauliReadoutMeasure ρ S σ =
      ProbabilityTheory.gaussianReal (RCLike.re (ρ * S).trace) (σ ^ 2) := by
  rw [pauliReadoutMeasure]

/-- Empirical noisy Bloch vector `(-0.069, 0.323, 1.761)` from Section 4.3. -/
abbrev mleBlochVec : ℝ × ℝ × ℝ := (-69 / 1000, 323 / 1000, 1761 / 1000)
/-- Exact linear-inversion matrix $\rho_{\mathrm{MLE}}$ for `mleBlochVec` (Section 4.3, Eq. 10). -/
def mleQubitMatrix : Matrix (Fin 2) (Fin 2) ℂ := blochMatrix (-69 / 1000) (323 / 1000) (1761 / 1000)
/-- Bounded reconstruction matrix $\rho_{\mathrm{Bounded}}$ for Bloch vector
`(-0.060, 0.254, 0.392)` (Eq. 11). -/
def boundedQubitMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  blochMatrix (-60 / 1000) (254 / 1000) (392 / 1000)
/-- Three-decimal truncated matrix displayed in Eq. (10) of Section 4.3. -/
def mleQubitRounded : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1380 / 1000 : ℂ), (-34 / 1000 : ℂ) - (161 / 1000 : ℂ) * Complex.I],
    ![(-34 / 1000 : ℂ) + (161 / 1000 : ℂ) * Complex.I, (-380 / 1000 : ℂ)]]
theorem mleQubitMatrix_def :
    mleQubitMatrix = blochMatrix (-69 / 1000) (323 / 1000) (1761 / 1000) := by rw [mleQubitMatrix]
theorem boundedQubitMatrix_def :
    boundedQubitMatrix = blochMatrix (-60 / 1000) (254 / 1000) (392 / 1000) := by
  rw [boundedQubitMatrix]
@[simp, grind =] theorem mleQubitRounded_apply (i j : Fin 2) :
    mleQubitRounded i j =
      (![![(1380 / 1000 : ℂ), (-34 / 1000 : ℂ) - (161 / 1000 : ℂ) * Complex.I],
        ![(-34 / 1000 : ℂ) + (161 / 1000 : ℂ) * Complex.I, (-380 / 1000 : ℂ)]] :
        Matrix (Fin 2) (Fin 2) ℂ) i j := by rw [mleQubitRounded, Matrix.of_apply]

end Papers.arxiv_2603_13613
