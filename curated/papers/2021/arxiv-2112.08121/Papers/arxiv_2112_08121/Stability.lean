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

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2112_08121.InfoBoundedness

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# ICF with Partial Information Exchange: Error Dynamics and Stability Analysis

This module formalizes the collective estimation error dynamics, uniform exponential stability of
the noise-free estimation error, and asymptotic mean-square boundedness of the stochastic
estimation error for the Information-Weighted Consensus Filter (ICF) with partial information
exchange:

1. **Estimation Error Dynamics**: recursive LTI prior/posterior state estimate trajectories
   `icfPriorState` and `icfPostState`, prior information vector `icfPriorInfoVec`, prior estimation
   error `icfPriorError`, error transition block matrices `icfErrorTransitionBlock`, noise gain
   block matrices `icfErrorNoiseBlock`, and coupled error recursion `icfPriorError_succ_eq`.
2. **Uniform Exponential Stability of the Noise-Free Error Dynamics**: noise-free collective error
   step `icfNoiseFreeErrorStep` and trajectory `icfNoiseFreeErrorTrajectory`, Perron–Frobenius
   weighted quadratic Lyapunov function `icfLyapunov`, norm sandwich bounds, prediction contraction
   and matrix Cauchy–Schwarz inequalities, strict Lyapunov contraction `icfLyapunov_noiseFree_le`,
   and uniform exponential decay `uniformExponentialStability_icfNoiseFreeError`.
3. **Asymptotic Mean-Square Boundedness of the Stochastic Error Dynamics**: Young's quadratic form
   inequality, pointwise stochastic Lyapunov dissipation `icfLyapunov_stochastic_step_le`, uniform
   mean-square error bounds `exists_meanSquare_bound_icfPriorError`, asymptotic mean-square
   boundedness `limsup_meanSquare_icfPriorError_lt_top`, and the 4D target-tracking non-vacuity
   witness `isCollectivelyObservable_targetSystem` and `stabilityAssumptions_targetSystem_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08121

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

/-! ### Lemma 2: Recursive State Estimate Trajectories & Estimation Error Dynamics -/

section EstimationErrorDynamics

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  {m : ι → Type*} [∀ i, Fintype (m i)]

/-- Single-step LTI ICF posterior state estimate $\hat{\bm{x}}_{t|t}^i =
(\Omega_{t|t}^i)^{-1} N \bm{b}_t^i(c \bar{\theta})$. -/
noncomputable def icfPostStateStep (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω_prior Ω_post : ι → Matrix n n ℝ)
    (xHat_prior : ι → n → ℝ) (y_t : ∀ i : ι, m i → ℝ) (i : ι) : n → ℝ :=
  (Ω_post i)⁻¹ *ᵥ
    ((Fintype.card ι : ℝ) •
      icfConsensusVecIter P_c (fun l _ ↦ entrySelectionMatrix hθ J l)
        (fun j ↦ icfInitVec (Fintype.card ι) (Ω_prior j *ᵥ xHat_prior j)
          (icfLocalDeltaQ (C j) (V j) (y_t j))) (c * θ) i)

/-- Recursive LTI ICF prior state estimate trajectory $\hat{\bm{x}}_{t|t-1}^i$ starting from
initial prior estimates `xHat₀`. -/
noncomputable def icfPriorState (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) : ℕ → ι → n → ℝ
  | 0 => xHat₀
  | t + 1 => fun i ↦
      A *ᵥ icfPostStateStep P_c hθ J c C V
        (icfPriorInfo A W P_c hθ J c C V Ω₀ t)
        (icfPostInfo A W P_c hθ J c C V Ω₀ t)
        (icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t)
        (fun j ↦ ltiMeasurement C j (ltiStateTrajectory A x₀ w t) (v t j)) i

/-- LTI ICF posterior state estimate trajectory $\hat{\bm{x}}_{t|t}^i$. -/
noncomputable def icfPostState (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (t : ℕ) (i : ι) : n → ℝ :=
  icfPostStateStep P_c hθ J c C V
    (icfPriorInfo A W P_c hθ J c C V Ω₀ t)
    (icfPostInfo A W P_c hθ J c C V Ω₀ t)
    (icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t)
    (fun j ↦ ltiMeasurement C j (ltiStateTrajectory A x₀ w t) (v t j)) i

/-- LTI ICF prior information vector trajectory $\bm{q}_{t|t-1}^i =
\Omega_{t|t-1}^i \hat{\bm{x}}_{t|t-1}^i$. -/
noncomputable def icfPriorInfoVec (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (t : ℕ) (i : ι) : n → ℝ :=
  icfPriorInfo A W P_c hθ J c C V Ω₀ t i *ᵥ
    icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t i

/-- Prior estimation error vector $\bm{e}_t^i = \bm{x}_t - \hat{\bm{x}}_{t|t-1}^i$. -/
noncomputable def icfPriorError (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (t : ℕ) (i : ι) : n → ℝ :=
  ltiStateTrajectory A x₀ w t - icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t i

omit [DecidableEq ι] in
@[simp, grind =]
theorem icfPriorState_zero (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (i : ι) :
    icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v 0 i = xHat₀ i := rfl

omit [DecidableEq ι] in
@[simp, grind =]
theorem icfPriorState_succ (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (t : ℕ) (i : ι) :
    icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v (t + 1) i =
      A *ᵥ icfPostState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t i := rfl

omit [DecidableEq ι] in
@[simp, grind =]
theorem icfPriorError_zero (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (i : ι) :
    icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v 0 i = x₀ - xHat₀ i := rfl

omit [DecidableEq ι] in
/-- One-step relation between the prior estimation error $\bm{e}_{t+1}^i$ and the posterior
estimation error $\bm{x}_t - \hat{\bm{x}}_{t|t}^i$ (Eq. (18)). -/
theorem icfPriorError_succ_eq_sub_postState (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (t : ℕ) (i : ι) :
    icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v (t + 1) i =
      A *ᵥ (ltiStateTrajectory A x₀ w t -
        icfPostState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t i) + w t := by
  simp only [icfPriorError, ltiStateTrajectory_succ, icfPriorState_succ, Matrix.mulVec_sub]
  abel

/-- Multi-cycle telescoping expansion of the posterior state estimate $\hat{\bm{x}}_{t|t}^i$
(Eq. (19)). -/
theorem icfPostState_eq_telescoping [Nonempty ι] (A W : Matrix n n ℝ) {P_c : Matrix ι ι ℝ}
    (hP : P_c ∈ Matrix.rowStochastic ℝ ι) {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n}
    (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (t : ℕ) (i : ι) :
    icfPostState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t i =
      (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *ᵥ
        (∑ j : ι, (P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *ᵥ
            icfPriorInfoVec A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t j)) +
      (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *ᵥ
        ((Fintype.card ι : ℝ) • ∑ j : ι, (P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *ᵥ
            (((C j)ᵀ * V j) *ᵥ
              ltiMeasurement C j (ltiStateTrajectory A x₀ w t) (v t j)))) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [icfPostState, icfPostStateStep,
    icfConsensusVecIter_mul_period hθ hJ (Matrix.sum_row_of_mem_rowStochastic hP),
    selectionTelescopingSum_entrySelectionMatrix_mul_period hJ hc]
  simp only [icfInitVec_def, icfLocalDeltaQ_def, icfPriorInfoVec, Matrix.one_mulVec, smul_add,
    Finset.sum_add_distrib, Matrix.mulVec_add]
  congr 2
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcancel : (Fintype.card ι : ℝ) •
      ((Fintype.card ι : ℝ)⁻¹ •
        (icfPriorInfo A W P_c hθ J c C V Ω₀ t j *ᵥ
          icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t j)) =
      icfPriorInfo A W P_c hθ J c C V Ω₀ t j *ᵥ
        icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t j := by
    rw [smul_smul, mul_inv_cancel₀ hN, one_smul]
  rw [smul_comm (Fintype.card ι : ℝ), hcancel]

/-- Multi-cycle telescoping resolution of the true state vector $\bm{x}_t$ via
$(\Omega_{t|t}^i)^{-1} \Omega_{t|t}^i \bm{x}_t$ (Eq. (20)). -/
theorem ltiStateTrajectory_eq_inv_icfPostInfo_telescoping [Nonempty ι]
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι)
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef)
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (t : ℕ) (i : ι) :
    ltiStateTrajectory A x₀ w t =
      (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *ᵥ
        ((∑ j : ι, (P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
            icfPriorInfo A W P_c hθ J c C V Ω₀ t j)) *ᵥ
          ltiStateTrajectory A x₀ w t) +
      (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *ᵥ
        (((Fintype.card ι : ℝ) • ∑ j : ι, (P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
            ((C j)ᵀ * V j * C j))) *ᵥ
          ltiStateTrajectory A x₀ w t) := by
  have hpd := posDef_icfPostInfo A hW hP hθ hJ c C hV hΩ₀ t i
  have hdet : IsUnit (icfPostInfo A W P_c hθ J c C V Ω₀ t i).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [← Matrix.mulVec_add, ← Matrix.add_mulVec,
    ← icfPostInfo_eq_telescoping A W hP hθ hJ hc,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Error transition block matrix $\Phi_t^{i, j}$ (Eq. (17)). -/
noncomputable def icfErrorTransitionBlock (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (t : ℕ) (i j : ι) : Matrix n n ℝ :=
  A * (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *
    ((P_c ^ c) i j •
      (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
        icfPriorInfo A W P_c hθ J c C V Ω₀ t j))

theorem icfErrorTransitionBlock_def (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i j : ι) :
    icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t i j =
      A * (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *
        ((P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
            icfPriorInfo A W P_c hθ J c C V Ω₀ t j)) := rfl

/-- Under a coordinate partition `J` and $c \ge 1$, the error transition block simplifies to
$\Phi_t^{i, j} = (\Pi^c)_{i, j} A (\Omega_{t|t}^i)^{-1} \Omega_{t|t-1}^j$. -/
theorem icfErrorTransitionBlock_eq (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i j : ι) :
    icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t i j =
      (P_c ^ c) i j •
        (A * (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *
          icfPriorInfo A W P_c hθ J c C V Ω₀ t j) := by
  rw [icfErrorTransitionBlock, selectionTelescopingSum_entrySelectionMatrix_mul_period hJ hc,
    Matrix.one_mul, Matrix.mul_smul]

/-- Measurement noise gain block matrix $\Gamma_t^{i, j}$ (Eq. (17)). -/
noncomputable def icfErrorNoiseBlock (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (t : ℕ) (i j : ι) : Matrix n (m j) ℝ :=
  - ((Fintype.card ι : ℝ) •
    (A * (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *
      ((P_c ^ c) i j •
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
          ((C j)ᵀ * V j)))))

theorem icfErrorNoiseBlock_def (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i j : ι) :
    icfErrorNoiseBlock A W P_c hθ J c C V Ω₀ t i j =
      - ((Fintype.card ι : ℝ) •
        (A * (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *
          ((P_c ^ c) i j •
            (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
              ((C j)ᵀ * V j))))) := rfl

/-- Under a coordinate partition `J` and $c \ge 1$, the measurement noise gain block simplifies to
$\Gamma_t^{i, j} = - N (\Pi^c)_{i, j} A (\Omega_{t|t}^i)^{-1} (C^j)^T V^j$. -/
theorem icfErrorNoiseBlock_eq (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ) {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    (C : ∀ i : ι, Matrix (m i) n ℝ) (V : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (Ω₀ : ι → Matrix n n ℝ) (t : ℕ) (i j : ι) :
    icfErrorNoiseBlock A W P_c hθ J c C V Ω₀ t i j =
      - (((Fintype.card ι : ℝ) * (P_c ^ c) i j) •
        (A * (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ * ((C j)ᵀ * V j))) := by
  rw [icfErrorNoiseBlock, selectionTelescopingSum_entrySelectionMatrix_mul_period hJ hc,
    Matrix.one_mul, Matrix.mul_smul, smul_smul]

/-- **Estimation Error Dynamics**: under a coordinate partition `J`, row-stochastic consensus matrix
`P_c`, $c \ge 1$, $W \succ 0$, $V^j \succeq 0$, and $\Omega_{0|0}^j \succ 0$, the prior estimation
error evolves according to
$\bm{e}_{t+1}^i = \sum_{j \in \mathcal{N}} \Phi_t^{i, j} \bm{e}_t^j +
  \sum_{j \in \mathcal{N}} \Gamma_t^{i, j} \bm{v}_t^j + \bm{w}_t$
(Eqs. (17), (21), and (22)). -/
theorem icfPriorError_succ_eq [Nonempty ι] (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι)
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
    (v : ℕ → ∀ i : ι, m i → ℝ) (t : ℕ) (i : ι) :
    icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v (t + 1) i =
      (∑ j : ι,
        icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t i j *ᵥ
          icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t j) +
      (∑ j : ι,
        icfErrorNoiseBlock A W P_c hθ J c C V Ω₀ t i j *ᵥ v t j) +
      w t := by
  rw [icfPriorError_succ_eq_sub_postState]
  congr 1
  have hx := ltiStateTrajectory_eq_inv_icfPostInfo_telescoping A hW hP hθ hJ hc C hV hΩ₀ x₀ w t i
  have hxHat := icfPostState_eq_telescoping A W hP hθ hJ hc C V Ω₀ x₀ xHat₀ w v t i
  have hsub : ltiStateTrajectory A x₀ w t -
      icfPostState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t i =
    (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *ᵥ
      (((∑ j : ι, (P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
            icfPriorInfo A W P_c hθ J c C V Ω₀ t j)) *ᵥ
          ltiStateTrajectory A x₀ w t) -
        (∑ j : ι, (P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *ᵥ
            icfPriorInfoVec A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t j))) +
    (icfPostInfo A W P_c hθ J c C V Ω₀ t i)⁻¹ *ᵥ
      ((((Fintype.card ι : ℝ) • ∑ j : ι, (P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *
            ((C j)ᵀ * V j * C j))) *ᵥ
          ltiStateTrajectory A x₀ w t) -
        ((Fintype.card ι : ℝ) • ∑ j : ι, (P_c ^ c) i j •
          (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ) *ᵥ
            (((C j)ᵀ * V j) *ᵥ
              ltiMeasurement C j (ltiStateTrajectory A x₀ w t) (v t j))))) := by
    conv_lhs => rw [hx, hxHat]
    rw [add_sub_add_comm, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
  rw [hsub, Matrix.mulVec_add]
  congr 1
  · rw [Matrix.sum_mulVec, ← Finset.sum_sub_distrib, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [icfErrorTransitionBlock, icfPriorInfoVec, icfPriorError,
      Matrix.smul_mulVec, ← smul_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mul_smul, Matrix.smul_mulVec]
    congr 1
    rw [Matrix.mulVec_mulVec (icfPriorState A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t j),
      ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · rw [Matrix.smul_mulVec, Matrix.sum_mulVec, ← smul_sub, ← Finset.sum_sub_distrib,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [icfErrorNoiseBlock, ltiMeasurement_def, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, ← smul_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mul_smul, Matrix.smul_mulVec, ← smul_neg]
    congr 2
    rw [Matrix.mulVec_add,
      Matrix.mulVec_mulVec (ltiStateTrajectory A x₀ w t) ((C j)ᵀ * V j) (C j),
      Matrix.mulVec_add,
      Matrix.mulVec_mulVec (ltiStateTrajectory A x₀ w t)
        (selectionTelescopingSum (entrySelectionMatrix hθ J) (c * θ)) ((C j)ᵀ * V j * C j),
      sub_add_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_neg, smul_neg,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end EstimationErrorDynamics

/-! ### Lemma 3: Uniform Exponential Stability of the Noise-Free Collective Error Dynamics -/

section NoiseFreeStability

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  {m : ι → Type*} [∀ i, Fintype (m i)]

/-- Single-step noise-free collective estimation error operator $\bm{e}_{t+1} = \Phi_t \bm{e}_t$
(Eq. (23)). -/
def icfNoiseFreeErrorStep (Φ_t : ι → ι → Matrix n n ℝ) (e : ι → n → ℝ) (i : ι) : n → ℝ :=
  ∑ j : ι, Φ_t i j *ᵥ e j

omit [DecidableEq ι] [DecidableEq n] in
theorem icfNoiseFreeErrorStep_def (Φ_t : ι → ι → Matrix n n ℝ) (e : ι → n → ℝ) (i : ι) :
    icfNoiseFreeErrorStep Φ_t e i = ∑ j : ι, Φ_t i j *ᵥ e j := rfl

/-- Multi-step noise-free collective estimation error trajectory starting from $\bm{e}_{t_0} = e_0$
at initial time $t_0 \in \mathbb{N}$. -/
noncomputable def icfNoiseFreeErrorTrajectory (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (t₀ : ℕ) (e₀ : ι → n → ℝ) : ℕ → ι → n → ℝ
  | 0 => e₀
  | k + 1 =>
      icfNoiseFreeErrorStep
        (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ (t₀ + k))
        (icfNoiseFreeErrorTrajectory A W P_c hθ J c C V Ω₀ t₀ e₀ k)

@[simp, grind =]
theorem icfNoiseFreeErrorTrajectory_zero (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (t₀ : ℕ) (e₀ : ι → n → ℝ) :
    icfNoiseFreeErrorTrajectory A W P_c hθ J c C V Ω₀ t₀ e₀ 0 = e₀ := rfl

@[simp, grind =]
theorem icfNoiseFreeErrorTrajectory_succ (A W : Matrix n n ℝ) (P_c : Matrix ι ι ℝ)
    {θ : ℕ} (hθ : 0 < θ) (J : Fin θ → Finset n) (c : ℕ) (C : ∀ i : ι, Matrix (m i) n ℝ)
    (V : ∀ i : ι, Matrix (m i) (m i) ℝ) (Ω₀ : ι → Matrix n n ℝ)
    (t₀ : ℕ) (e₀ : ι → n → ℝ) (k : ℕ) :
    icfNoiseFreeErrorTrajectory A W P_c hθ J c C V Ω₀ t₀ e₀ (k + 1) =
      icfNoiseFreeErrorStep
        (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ (t₀ + k))
        (icfNoiseFreeErrorTrajectory A W P_c hθ J c C V Ω₀ t₀ e₀ k) := rfl

/-- When process and measurement noises vanish ($\bm{w} \equiv 0$, $\bm{v} \equiv 0$), the filter's
prior estimation error trajectory `icfPriorError` coincides with `icfNoiseFreeErrorTrajectory`. -/
theorem icfPriorError_zero_noise_eq_noiseFreeErrorTrajectory [Nonempty ι]
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι)
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef)
    (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (t₀ k : ℕ) :
    icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ 0 0 (t₀ + k) =
      icfNoiseFreeErrorTrajectory A W P_c hθ J c C V Ω₀ t₀
        (icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ 0 0 t₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext i
    rw [← Nat.add_assoc,
      icfPriorError_succ_eq A hW hP hθ hJ hc C hV hΩ₀ x₀ xHat₀ 0 0 (t₀ + k) i,
      icfNoiseFreeErrorTrajectory_succ, icfNoiseFreeErrorStep, ih]
    simp

/-- Perron–Frobenius weighted quadratic Lyapunov function
$V_t(\bm{e}_t) = \sum_{i \in \mathcal{N}} p^i (\bm{e}_t^i)^T \Omega_{t|t-1}^i \bm{e}_t^i$
(Eq. (24)). -/
def icfLyapunov (p : ι → ℝ) (Ω_prior : ι → Matrix n n ℝ) (e : ι → n → ℝ) : ℝ :=
  ∑ i : ι, p i * (e i ⬝ᵥ (Ω_prior i *ᵥ e i))

omit [DecidableEq ι] [DecidableEq n] in
theorem icfLyapunov_def (p : ι → ℝ) (Ω_prior : ι → Matrix n n ℝ) (e : ι → n → ℝ) :
    icfLyapunov p Ω_prior e = ∑ i : ι, p i * (e i ⬝ᵥ (Ω_prior i *ᵥ e i)) := rfl

/-- Collective squared Euclidean norm $\|\bm{e}\|^2 = \sum_{i \in \mathcal{N}} \|\bm{e}^i\|^2$. -/
def collectiveErrorSqNorm (e : ι → n → ℝ) : ℝ := ∑ i : ι, e i ⬝ᵥ e i

omit [DecidableEq ι] [DecidableEq n] in
theorem collectiveErrorSqNorm_def (e : ι → n → ℝ) :
    collectiveErrorSqNorm e = ∑ i : ι, e i ⬝ᵥ e i := rfl

omit [DecidableEq ι] [DecidableEq n] in
theorem collectiveErrorSqNorm_nonneg (e : ι → n → ℝ) : 0 ≤ collectiveErrorSqNorm e :=
  Finset.sum_nonneg fun i _ ↦ dotProduct_self_nonneg (e i)

omit [DecidableEq ι] [DecidableEq n] in
theorem single_le_collectiveErrorSqNorm (e : ι → n → ℝ) (i : ι) :
    e i ⬝ᵥ e i ≤ collectiveErrorSqNorm e :=
  Finset.single_le_sum (fun j _ ↦ dotProduct_self_nonneg (e j)) (Finset.mem_univ i)

omit [DecidableEq ι] [DecidableEq n] in
theorem collectiveErrorSqNorm_eq_zero_iff {e : ι → n → ℝ} :
    collectiveErrorSqNorm e = 0 ↔ e = 0 := by
  rw [collectiveErrorSqNorm,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ dotProduct_self_nonneg (e i)), funext_iff]
  exact ⟨fun h i ↦ dotProduct_self_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ dotProduct_self_eq_zero.mpr (h i)⟩

omit [DecidableEq n] in
private theorem dotProduct_mulVec_le_of_posSemidef_sub {X Y : Matrix n n ℝ}
    (h : (Y - X).PosSemidef) (v : n → ℝ) :
    v ⬝ᵥ (X *ᵥ v) ≤ v ⬝ᵥ (Y *ᵥ v) := by
  have h0 := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h0
  exact h0

omit [DecidableEq ι] [DecidableEq n] in
/-- Quadratic norm sandwich bounds for `icfLyapunov`: given positive weights $p^i > 0$ and uniform
positive-definite bounds $\underline{\Omega}^+ \preceq \Omega_{t|t-1}^i \preceq \bar{\Omega}^+$,
there exist $\alpha_1 > 0$ and $\alpha_2 > 0$ such that
$\alpha_1 \|\bm{e}\|^2 \le V_t(\bm{e}) \le \alpha_2 \|\bm{e}\|^2$ for all $t$ and $\bm{e}$. -/
theorem exists_norm_sandwich_icfLyapunov [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {Ω_under_plus Ω_bar_plus : Matrix n n ℝ}
    (hunder : Ω_under_plus.PosDef) (hbar : Ω_bar_plus.PosDef)
    {Ω_seq : ℕ → ι → Matrix n n ℝ}
    (hbounds : ∀ t i,
      (Ω_seq t i - Ω_under_plus).PosSemidef ∧ (Ω_bar_plus - Ω_seq t i).PosSemidef) :
    ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ α₂ : ℝ, 0 < α₂ ∧
      (∀ t : ℕ, ∀ e : ι → n → ℝ,
        α₁ * collectiveErrorSqNorm e ≤ icfLyapunov p (Ω_seq t) e ∧
        icfLyapunov p (Ω_seq t) e ≤ α₂ * collectiveErrorSqNorm e) ∧
      (∀ t : ℕ, ∀ e : ι → n → ℝ, 0 < icfLyapunov p (Ω_seq t) e ↔ e ≠ 0) := by
  classical
  let p_min : ℝ := (Finset.univ : Finset ι).inf' Finset.univ_nonempty p
  let p_max : ℝ := (Finset.univ : Finset ι).sup' Finset.univ_nonempty p
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hp i
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hp_max_pos : 0 < p_max :=
    lt_of_lt_of_le (hp i₀) (Finset.le_sup' p (Finset.mem_univ i₀))
  obtain ⟨ε₁, hε_pos, hε_le⟩ := exists_pos_smul_one_le_of_posDef hunder
  let β₂ : ℝ := Ω_bar_plus.trace + 1
  have hβ₂_pos : 0 < β₂ := by linarith [hbar.posSemidef.trace_nonneg]
  have hβ₂_le : (β₂ • (1 : Matrix n n ℝ) - Ω_bar_plus).PosSemidef := by
    dsimp only [β₂]
    rw [add_smul, one_smul, add_comm, add_sub_assoc]
    exact Matrix.PosSemidef.one.add (posSemidef_trace_smul_one_sub hbar.posSemidef)
  let α₁ : ℝ := p_min * ε₁
  let α₂ : ℝ := p_max * β₂
  have hα₁ : 0 < α₁ := mul_pos hp_min_pos hε_pos
  have hα₂ : 0 < α₂ := mul_pos hp_max_pos hβ₂_pos
  have hsand : ∀ t : ℕ, ∀ e : ι → n → ℝ,
      α₁ * collectiveErrorSqNorm e ≤ icfLyapunov p (Ω_seq t) e ∧
      icfLyapunov p (Ω_seq t) e ≤ α₂ * collectiveErrorSqNorm e := by
    intro t e
    rw [icfLyapunov, collectiveErrorSqNorm, Finset.mul_sum, Finset.mul_sum]
    have hlow_quad : ∀ i : ι, ε₁ * (e i ⬝ᵥ e i) ≤ e i ⬝ᵥ (Ω_seq t i *ᵥ e i) := fun i ↦ by
      have hlow : (Ω_seq t i - ε₁ • (1 : Matrix n n ℝ)).PosSemidef := by
        rw [show Ω_seq t i - ε₁ • (1 : Matrix n n ℝ) =
          (Ω_seq t i - Ω_under_plus) + (Ω_under_plus - ε₁ • (1 : Matrix n n ℝ)) by abel]
        exact (hbounds t i).1.add hε_le
      have hq := dotProduct_mulVec_le_of_posSemidef_sub hlow (e i)
      rwa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    constructor
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        α₁ * (e i ⬝ᵥ e i) = p_min * (ε₁ * (e i ⬝ᵥ e i)) := by dsimp only [α₁]; ring
        _ ≤ p i * (e i ⬝ᵥ (Ω_seq t i *ᵥ e i)) :=
          mul_le_mul (Finset.inf'_le p (Finset.mem_univ i)) (hlow_quad i)
            (mul_nonneg hε_pos.le (dotProduct_self_nonneg (e i))) (hp i).le
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      have hhigh : (β₂ • (1 : Matrix n n ℝ) - Ω_seq t i).PosSemidef := by
        rw [show β₂ • (1 : Matrix n n ℝ) - Ω_seq t i =
          (β₂ • (1 : Matrix n n ℝ) - Ω_bar_plus) + (Ω_bar_plus - Ω_seq t i) by abel]
        exact hβ₂_le.add (hbounds t i).2
      have hquad := dotProduct_mulVec_le_of_posSemidef_sub hhigh (e i)
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hquad
      have hq_nonneg : 0 ≤ e i ⬝ᵥ (Ω_seq t i *ᵥ e i) :=
        le_trans (mul_nonneg hε_pos.le (dotProduct_self_nonneg (e i))) (hlow_quad i)
      calc
        p i * (e i ⬝ᵥ (Ω_seq t i *ᵥ e i)) ≤ p_max * (β₂ * (e i ⬝ᵥ e i)) :=
          mul_le_mul (Finset.le_sup' p (Finset.mem_univ i)) hquad hq_nonneg hp_max_pos.le
        _ = α₂ * (e i ⬝ᵥ e i) := by dsimp only [α₂]; ring
  refine ⟨α₁, hα₁, α₂, hα₂, hsand, fun t e ↦ ?_⟩
  refine ⟨fun hpos hzero ↦ ?_, fun hne ↦ ?_⟩
  · subst hzero
    have h0 := (hsand t 0).2
    simp only [collectiveErrorSqNorm, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero,
      mul_zero] at h0
    linarith
  · have hnorm_pos : 0 < collectiveErrorSqNorm e :=
      lt_of_le_of_ne (collectiveErrorSqNorm_nonneg e)
        (fun h ↦ hne (collectiveErrorSqNorm_eq_zero_iff.mp h.symm))
    exact lt_of_lt_of_le (mul_pos hα₁ hnorm_pos) (hsand t e).1

/-- **Battistelli–Chisci prediction contraction inequality**: if $A$ is invertible, $W \succ 0$,
and $\underline{\Omega} \succ 0$, there exists a strict contraction factor
$\tilde{\beta} \in (0, 1)$ such that for every $X \succeq \underline{\Omega}$ ($X \succ 0$),
$\tilde{\beta} (A^{-T} X A^{-1}) - \mathrm{cekfPredictionInfoMatrix}(A, W, X) \succeq 0$,
and for every vector $u \in \mathbb{R}^n$,
$(A u)^T \mathrm{cekfPredictionInfoMatrix}(A, W, X) (A u) \le \tilde{\beta} u^T X u$. -/
theorem exists_iot_cekfPredictionInfoMatrix_upper_bound
    {A W Ω_under : Matrix n n ℝ} (hA : IsUnit A) (hW : W.PosDef) (hΩ_under : Ω_under.PosDef) :
    ∃ β_tilde ∈ Set.Ioo (0 : ℝ) 1, ∀ X : Matrix n n ℝ, X.PosDef → (X - Ω_under).PosSemidef →
      (β_tilde • ((A⁻¹)ᵀ * X * A⁻¹) - cekfPredictionInfoMatrix A W X).PosSemidef ∧
      ∀ u : n → ℝ,
        (A *ᵥ u) ⬝ᵥ (cekfPredictionInfoMatrix A W X *ᵥ (A *ᵥ u)) ≤
          β_tilde * (u ⬝ᵥ (X *ᵥ u)) := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAinv_unit : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.mpr hA
  have hQ_pd : (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A⁻¹]
    exact hW.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hAinv_unit)
  obtain ⟨ε_under, hε_pos, hε_le⟩ := exists_pos_smul_one_le_of_posDef hΩ_under
  obtain ⟨δ_W, hδ_pos, hδ_le⟩ := exists_pos_smul_one_le_of_posDef hQ_pd
  let β_tilde : ℝ := (1 + δ_W * ε_under)⁻¹
  have hprod_pos : 0 < δ_W * ε_under := mul_pos hδ_pos hε_pos
  have h1_pos : 0 < 1 + δ_W * ε_under := by linarith
  have hβ_pos : 0 < β_tilde := inv_pos.mpr h1_pos
  have hβ_lt : β_tilde < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨β_tilde, ⟨hβ_pos, hβ_lt⟩, fun X hX hX_ge ↦ ?_⟩
  have hX_lower : (X - ε_under • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [show X - ε_under • (1 : Matrix n n ℝ) =
      (X - Ω_under) + (Ω_under - ε_under • (1 : Matrix n n ℝ)) by abel]
    exact hX_ge.add hε_le
  let Y : Matrix n n ℝ := ε_under • (1 : Matrix n n ℝ)
  have hY : Y.PosDef := Matrix.PosDef.one.smul hε_pos
  have hYinv : Y⁻¹ = ε_under⁻¹ • (1 : Matrix n n ℝ) := by
    apply Matrix.inv_eq_right_inv
    dsimp only [Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hε_pos.ne', one_smul]
  have hXinv_upper : (ε_under⁻¹ • (1 : Matrix n n ℝ) - X⁻¹).PosSemidef := by
    rw [← hYinv]
    exact posSemidef_inv_sub_inv_of_posDef hY hX hX_lower
  have hQ_ge : (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ - (δ_W * ε_under) • X⁻¹).PosSemidef := by
    have hscale := hXinv_upper.smul hprod_pos.le
    rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one] at hscale
    rw [show A⁻¹ * W⁻¹ * (A⁻¹)ᵀ - (δ_W * ε_under) • X⁻¹ =
      (A⁻¹ * W⁻¹ * (A⁻¹)ᵀ - δ_W • (1 : Matrix n n ℝ)) +
        (δ_W • (1 : Matrix n n ℝ) - (δ_W * ε_under) • X⁻¹) by abel]
    exact hδ_le.add hscale
  have hconj := hQ_ge.mul_mul_conjTranspose_same A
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
  have hZ : ((1 + δ_W * ε_under) • (A * X⁻¹ * Aᵀ)).PosDef := hAXA.smul h1_pos
  have hM_sub : ((A * X⁻¹ * Aᵀ + W⁻¹) - (1 + δ_W * ε_under) • (A * X⁻¹ * Aᵀ)).PosSemidef := by
    rwa [add_smul, one_smul, add_sub_add_left_eq_sub]
  have hinv := posSemidef_inv_sub_inv_of_posDef hZ hM hM_sub
  have hZinv : ((1 + δ_W * ε_under) • (A * X⁻¹ * Aᵀ))⁻¹ =
      β_tilde • ((A⁻¹)ᵀ * X * A⁻¹) := by
    rw [← inv_mul_inv_mul_transpose_of_posDef hA hX]
    apply Matrix.inv_eq_right_inv
    dsimp only [β_tilde]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1_pos.ne', one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAXA.isUnit)]
  rw [hZinv, ← cekfPredictionInfoMatrix_def] at hinv
  refine ⟨hinv, fun u ↦ ?_⟩
  have hquad := dotProduct_mulVec_le_of_posSemidef_sub hinv (A *ᵥ u)
  have hAu : A⁻¹ *ᵥ (A *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec]
  have hcancel : (A *ᵥ u) ⬝ᵥ ((β_tilde • ((A⁻¹)ᵀ * X * A⁻¹)) *ᵥ (A *ᵥ u)) =
      β_tilde * (u ⬝ᵥ (X *ᵥ u)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [← Matrix.mulVec_mulVec (A *ᵥ u) ((A⁻¹)ᵀ * X) A⁻¹, hAu,
      ← Matrix.mulVec_mulVec u (A⁻¹)ᵀ X, dotProduct_transpose_mulVec, hAu,
      dotProduct_comm]
  rwa [hcancel] at hquad

omit [DecidableEq ι] in
/-- **Battistelli–Chisci matrix Cauchy–Schwarz inequality**: for any family of positive-semidefinite
matrices $M_j \succeq 0$ ($j \in \mathcal{N}$) and positive-definite matrix $\Omega \succ 0$
satisfying $\Omega - \sum_{j \in \mathcal{N}} M_j \succeq 0$, and for any vectors
$\bm{e}^j \in \mathbb{R}^n$,
$(\sum_j M_j \bm{e}^j)^T \Omega^{-1} (\sum_j M_j \bm{e}^j) \le \sum_j (\bm{e}^j)^T M_j \bm{e}^j$. -/
theorem dotProduct_inv_mulVec_sum_le {M : ι → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef)
    {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef) (hΩM : (Ω - ∑ j : ι, M j).PosSemidef)
    (e : ι → n → ℝ) :
    (∑ j : ι, M j *ᵥ e j) ⬝ᵥ (Ω⁻¹ *ᵥ (∑ j : ι, M j *ᵥ e j)) ≤
      ∑ j : ι, e j ⬝ᵥ (M j *ᵥ e j) := by
  let s : n → ℝ := ∑ j : ι, M j *ᵥ e j
  let u : n → ℝ := Ω⁻¹ *ᵥ s
  have hdetΩ : IsUnit Ω.det := (Matrix.isUnit_iff_isUnit_det Ω).mp hΩ.isUnit
  have hΩu : Ω *ᵥ u = s := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ω hdetΩ, Matrix.one_mulVec]
  have hsymmM : ∀ j, (M j)ᵀ = M j := fun j ↦ (hM j).isHermitian.isSymm
  have h1 : 0 ≤ ∑ j : ι, (e j - u) ⬝ᵥ (M j *ᵥ (e j - u)) :=
    Finset.sum_nonneg fun j _ ↦ by
      simpa [star_trivial] using (hM j).dotProduct_mulVec_nonneg (e j - u)
  have h2 : 0 ≤ u ⬝ᵥ ((Ω - ∑ j : ι, M j) *ᵥ u) := by
    simpa [star_trivial] using hΩM.dotProduct_mulVec_nonneg u
  have hexpand :
      (∑ j : ι, (e j - u) ⬝ᵥ (M j *ᵥ (e j - u))) + u ⬝ᵥ ((Ω - ∑ j : ι, M j) *ᵥ u) =
        (∑ j : ι, e j ⬝ᵥ (M j *ᵥ e j)) - s ⬝ᵥ u := by
    have hterm : ∀ j : ι,
        (e j - u) ⬝ᵥ (M j *ᵥ (e j - u)) =
          e j ⬝ᵥ (M j *ᵥ e j) - 2 * (u ⬝ᵥ (M j *ᵥ e j)) + u ⬝ᵥ (M j *ᵥ u) := fun j ↦ by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
      have hcomm : e j ⬝ᵥ (M j *ᵥ u) = u ⬝ᵥ (M j *ᵥ e j) := by
        rw [← dotProduct_transpose_mulVec, hsymmM j, dotProduct_comm]
      linarith
    have hsum_u : ∑ j : ι, u ⬝ᵥ (M j *ᵥ e j) = s ⬝ᵥ u := by
      dsimp only [s]; rw [← dotProduct_sum, dotProduct_comm]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_u, Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec,
      dotProduct_sum, hΩu, dotProduct_comm u s]
    ring
  have hnonneg : 0 ≤ (∑ j : ι, e j ⬝ᵥ (M j *ᵥ e j)) - s ⬝ᵥ u := by
    rw [← hexpand]; exact add_nonneg h1 h2
  exact sub_nonneg.mp hnonneg

/-- Nodewise quadratic form contraction along the noise-free error dynamics (Eq. (25)):
$(\bm{e}_{t+1}^i)^T \Omega_{t+1|t}^i \bm{e}_{t+1}^i \le
  \tilde{\beta} \sum_{j \in \mathcal{N}} (\Pi^c)_{i, j}
    (\bm{e}_t^j)^T \Omega_{t|t-1}^j \bm{e}_t^j$. -/
theorem nodewise_quad_noiseFree_le [Nonempty ι]
    {A W : Matrix n n ℝ} (hW : W.PosDef)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι)
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef)
    {β_tilde : ℝ} (hβ_pos : 0 ≤ β_tilde)
    (hcontract : ∀ t i, ∀ u : n → ℝ,
      (A *ᵥ u) ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ (A *ᵥ u)) ≤
        β_tilde * (u ⬝ᵥ (icfPostInfo A W P_c hθ J c C V Ω₀ t i *ᵥ u)))
    (t : ℕ) (e : ι → n → ℝ) (i : ι) :
    icfNoiseFreeErrorStep (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t) e i ⬝ᵥ
      (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ
        icfNoiseFreeErrorStep (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t) e i) ≤
      β_tilde * ∑ j : ι, (P_c ^ c) i j *
        (e j ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ t j *ᵥ e j)) := by
  let M : ι → Matrix n n ℝ := fun j ↦
    (P_c ^ c) i j • icfPriorInfo A W P_c hθ J c C V Ω₀ t j
  let Ω_post := icfPostInfo A W P_c hθ J c C V Ω₀ t i
  let s : n → ℝ := ∑ j : ι, M j *ᵥ e j
  let u : n → ℝ := Ω_post⁻¹ *ᵥ s
  have hpd_post : Ω_post.PosDef := posDef_icfPostInfo A hW hP hθ hJ c C hV hΩ₀ t i
  have hdet_post : IsUnit Ω_post.det := (Matrix.isUnit_iff_isUnit_det _).mp hpd_post.isUnit
  have he_next :
      icfNoiseFreeErrorStep (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t) e i =
        A *ᵥ u := by
    dsimp only [icfNoiseFreeErrorStep, u, s, M, Ω_post]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [icfErrorTransitionBlock_eq A W P_c hθ hJ hc C V Ω₀ t i j,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [he_next]
  have hstep1 := hcontract t i u
  have hΩu : u ⬝ᵥ (Ω_post *ᵥ u) = s ⬝ᵥ (Ω_post⁻¹ *ᵥ s) := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ω_post hdet_post,
      Matrix.one_mulVec, dotProduct_comm]
  rw [hΩu] at hstep1
  have hsto_c : P_c ^ c ∈ Matrix.rowStochastic ℝ ι := pow_mem_rowStochastic hP c
  have hM_psd : ∀ j, (M j).PosSemidef := fun j ↦
    (posDef_icfPriorInfo A hW hP hθ hJ c C hV hΩ₀ t j).posSemidef.smul
      (Matrix.nonneg_of_mem_rowStochastic hsto_c)
  have hΩM : (Ω_post - ∑ j : ι, M j).PosSemidef := by
    dsimp only [Ω_post, M]
    rw [icfPostInfo_eq_sum A W hP hθ hJ, add_sub_cancel_left]
    exact (posSemidef_measurement_avg hP c C hV i).smul (Nat.cast_nonneg _)
  have hstep2 := dotProduct_inv_mulVec_sum_le hM_psd hpd_post hΩM e
  refine le_trans hstep1 (mul_le_mul_of_nonneg_left ?_ hβ_pos)
  refine le_trans hstep2 (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [M]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
private theorem sum_mul_const_mul_sum (p : ι → ℝ) (κ : ℝ) (P : ι → ι → ℝ) (f : ι → ℝ) :
    ∑ i : ι, p i * (κ * ∑ j : ι, P i j * f j) =
      κ * ∑ j : ι, (∑ i : ι, p i * P i j) * f j := by
  simp_rw [← mul_assoc, mul_comm (p _) κ, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]

/-- Lyapunov contraction along the noise-free collective estimation error dynamics (Eq. (26)):
$V_{t+1}(\Phi_t \bm{e}_t) \le \tilde{\beta} V_t(\bm{e}_t)$ whenever $p \ge 0$ satisfies
$p^T \Pi^c = p^T$. -/
theorem icfLyapunov_noiseFree_le [Nonempty ι]
    {A W : Matrix n n ℝ} (hW : W.PosDef)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι)
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef)
    {p : ι → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_stat : p ᵥ* (P_c ^ c) = p)
    {β_tilde : ℝ} (hβ_pos : 0 ≤ β_tilde)
    (hcontract : ∀ t i, ∀ u : n → ℝ,
      (A *ᵥ u) ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ (A *ᵥ u)) ≤
        β_tilde * (u ⬝ᵥ (icfPostInfo A W P_c hθ J c C V Ω₀ t i *ᵥ u)))
    (t : ℕ) (e : ι → n → ℝ) :
    icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1))
      (icfNoiseFreeErrorStep (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t) e) ≤
      β_tilde * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ t) e := by
  rw [icfLyapunov, icfLyapunov]
  calc
    ∑ i : ι, p i *
        (icfNoiseFreeErrorStep (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t) e i ⬝ᵥ
          (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ
            icfNoiseFreeErrorStep (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t) e i))
      ≤ ∑ i : ι, p i *
          (β_tilde * ∑ j : ι, (P_c ^ c) i j *
            (e j ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ t j *ᵥ e j))) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          (nodewise_quad_noiseFree_le hW hP hθ hJ hc C hV hΩ₀ hβ_pos hcontract t e i)
          (hp_nonneg i)
    _ = β_tilde * ∑ j : ι, (∑ i : ι, p i * (P_c ^ c) i j) *
          (e j ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ t j *ᵥ e j)) :=
      sum_mul_const_mul_sum p β_tilde (P_c ^ c)
        (fun j ↦ e j ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ t j *ᵥ e j))
    _ = β_tilde * ∑ j : ι, p j *
          (e j ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ t j *ᵥ e j)) := by
      refine congrArg (β_tilde * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hj := congrFun hp_stat j
      simp only [Matrix.vecMul, dotProduct] at hj
      rw [hj]

/-- **Stability of the Noise-Free Collective Estimation Error Dynamics**: under
`StabilityAssumptions A C P_c`, coordinate partition `J`, $c \ge 1$, $W \succ 0$, $V^i \succ 0$,
and $\Omega_{0|0}^i \succ 0$, the noise-free collective estimation error system
$\bm{e}_{t+1} = \Phi_t \bm{e}_t$ is uniformly exponentially stable: there exist
$C_{\mathrm{exp}} > 0$ and $\tilde{\beta} \in (0, 1)$ such that for all $t_0, k \in \mathbb{N}$
and all initial errors $\bm{e}_{t_0}$,
$\|\bm{e}_{t_0 + k}\|^2 \le C_{\mathrm{exp}} \tilde{\beta}^k \|\bm{e}_{t_0}\|^2$. -/
theorem uniformExponentialStability_icfNoiseFreeError [Nonempty ι]
    {A W : Matrix n n ℝ} {P_c : Matrix ι ι ℝ} {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    {C : ∀ i : ι, Matrix (m i) n ℝ} {V : ∀ i : ι, Matrix (m i) (m i) ℝ}
    (hAssump : StabilityAssumptions A C P_c)
    (hW : W.PosDef) (hV : ∀ i, (V i).PosDef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ i, (Ω₀ i).PosDef) :
    ∃ C_exp : ℝ, 0 < C_exp ∧ ∃ β_tilde ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t₀ k : ℕ, ∀ e₀ : ι → n → ℝ,
        collectiveErrorSqNorm
          (icfNoiseFreeErrorTrajectory A W P_c hθ J c C V Ω₀ t₀ e₀ k) ≤
          C_exp * β_tilde ^ k * collectiveErrorSqNorm e₀ := by
  have hV_psd : ∀ i, (V i).PosSemidef := fun i ↦ (hV i).posSemidef
  obtain ⟨Ω_under, _, Ω_under_plus, Ω_bar_plus, hunder_pd, _, hunder_plus_pd,
    hbar_plus_pd, hpost_bounds, hprior_bounds⟩ :=
    exists_posDef_bounds_icfInfo hθ hJ hc hAssump hW hV hΩ₀
  obtain ⟨p, ⟨hp_pos, _, hp_stat⟩, _⟩ := hAssump.existsUnique_perronLeftVec
  have hp_stat_c : p ᵥ* (P_c ^ c) = p := vecMul_pow_eq_self hp_stat c
  obtain ⟨α₁, hα₁, α₂, hα₂, hsand, _⟩ :=
    exists_norm_sandwich_icfLyapunov hp_pos hunder_plus_pd hbar_plus_pd hprior_bounds
  obtain ⟨β_tilde, ⟨hβ_pos, hβ_lt⟩, hbc_fn⟩ :=
    exists_iot_cekfPredictionInfoMatrix_upper_bound hAssump.isUnit_sys hW hunder_pd
  have hcontract : ∀ t i, ∀ u : n → ℝ,
      (A *ᵥ u) ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ (A *ᵥ u)) ≤
        β_tilde * (u ⬝ᵥ (icfPostInfo A W P_c hθ J c C V Ω₀ t i *ᵥ u)) :=
    fun t i ↦ (hbc_fn _
      (posDef_icfPostInfo A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀ t i)
      (hpost_bounds t i).1).2
  have hlyap_iter : ∀ t₀ k : ℕ, ∀ e₀ : ι → n → ℝ,
      icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t₀ + k))
        (icfNoiseFreeErrorTrajectory A W P_c hθ J c C V Ω₀ t₀ e₀ k) ≤
        β_tilde ^ k * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ t₀) e₀ := by
    intro t₀ k e₀
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, icfNoiseFreeErrorTrajectory_succ, pow_succ', mul_assoc]
      exact le_trans
        (icfLyapunov_noiseFree_le hW hAssump.mem_rowStochastic hθ hJ hc C
          hV_psd hΩ₀ (fun i ↦ (hp_pos i).le) hp_stat_c hβ_pos.le hcontract (t₀ + k) _)
        (mul_le_mul_of_nonneg_left ih hβ_pos.le)
  refine ⟨α₂ / α₁, div_pos hα₂ hα₁, β_tilde, ⟨hβ_pos, hβ_lt⟩, fun t₀ k e₀ ↦ ?_⟩
  have hlow := (hsand (t₀ + k) (icfNoiseFreeErrorTrajectory A W P_c hθ J c C V Ω₀ t₀ e₀ k)).1
  have hhigh := (hsand t₀ e₀).2
  have hmid := le_trans (hlyap_iter t₀ k e₀)
    (mul_le_mul_of_nonneg_left hhigh (pow_nonneg hβ_pos.le k))
  have hchain := le_trans hlow hmid
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hα₁]
  linarith

end NoiseFreeStability

/-! ### Theorem 1: Asymptotic Mean-Square Boundedness of the Collective Error Dynamics -/

section StochasticStability

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  {m : ι → Type*} [∀ i, Fintype (m i)]

omit [DecidableEq n] in
/-- Young's quadratic form inequality for a positive-semidefinite real matrix $M \succeq 0$ and
$\eta > 0$:
$(a + b)^T M (a + b) \le (1 + \eta) a^T M a + (1 + \eta^{-1}) b^T M b$. -/
theorem dotProduct_add_mulVec_le_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef)
    {η : ℝ} (hη : 0 < η) (a b : n → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) ≤
      (1 + η) * (a ⬝ᵥ (M *ᵥ a)) + (1 + η⁻¹) * (b ⬝ᵥ (M *ᵥ b)) := by
  have hsymm : Mᵀ = M := hM.isHermitian.isSymm
  have hcomm : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
    rw [← dotProduct_transpose_mulVec, hsymm, dotProduct_comm]
  have h0 : 0 ≤ η⁻¹ * ((η • a - b) ⬝ᵥ (M *ᵥ (η • a - b))) :=
    mul_nonneg (inv_nonneg.mpr hη.le)
      (by simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (η • a - b))
  have hexp :
      η⁻¹ * ((η • a - b) ⬝ᵥ (M *ᵥ (η • a - b))) =
        ((1 + η) * (a ⬝ᵥ (M *ᵥ a)) + (1 + η⁻¹) * (b ⬝ᵥ (M *ᵥ b))) -
          (a + b) ⬝ᵥ (M *ᵥ (a + b)) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub,
      sub_dotProduct, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hcomm]
    have hη_inv : η⁻¹ * η = 1 := inv_mul_cancel₀ hη.ne'
    calc
      η⁻¹ * (η * (η * (a ⬝ᵥ (M *ᵥ a)) - a ⬝ᵥ (M *ᵥ b)) -
          (η * (a ⬝ᵥ (M *ᵥ b)) - b ⬝ᵥ (M *ᵥ b)))
        = (η⁻¹ * η) * η * (a ⬝ᵥ (M *ᵥ a)) - 2 * (η⁻¹ * η) * (a ⬝ᵥ (M *ᵥ b)) +
            η⁻¹ * (b ⬝ᵥ (M *ᵥ b)) := by ring
      _ = ((1 + η) * (a ⬝ᵥ (M *ᵥ a)) + (1 + η⁻¹) * (b ⬝ᵥ (M *ᵥ b))) -
            (a ⬝ᵥ (M *ᵥ a) + a ⬝ᵥ (M *ᵥ b) + (a ⬝ᵥ (M *ᵥ b) + b ⬝ᵥ (M *ᵥ b))) := by
        rw [hη_inv]; ring
  linarith

/-- Quadratic norm bound for any real matrix $K$: $\|K z\|^2 \le \mathrm{tr}(K^T K) \|z\|^2$. -/
theorem dotProduct_mulVec_self_le_trace_mul {k l : Type*} [Fintype k] [Fintype l]
    (K : Matrix k l ℝ) (z : l → ℝ) :
    (K *ᵥ z) ⬝ᵥ (K *ᵥ z) ≤ (Kᵀ * K).trace * (z ⬝ᵥ z) := by
  classical
  have hpsd : (Kᵀ * K).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial K]
    exact Matrix.posSemidef_conjTranspose_mul_self K
  have hle := dotProduct_mulVec_le_of_posSemidef_sub (posSemidef_trace_smul_one_sub hpsd) z
  rwa [← Matrix.mulVec_mulVec z Kᵀ K, dotProduct_transpose_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hle

/-- Pointwise stochastic Lyapunov dissipation inequality along the full estimation error dynamics
of Lemma 2: under `StabilityAssumptions A C P_c`, coordinate partition `J`, $c \ge 1$, $W \succ 0$,
$V^i \succ 0$, and $\Omega_{0|0}^i \succ 0$, there exist a Perron–Frobenius stationary vector
$p > 0$, a contraction rate $\rho \in (0, 1)$, and a noise gain constant $C_{\mathrm{noise}} \ge 0$
such that for all trajectories $(\bm{x}_0, \hat{\bm{x}}_0, \bm{w}, \bm{v})$ and all
$t \in \mathbb{N}$,
$V_{t+1}(\bm{e}_{t+1}) \le \rho V_t(\bm{e}_t) +
  C_{\mathrm{noise}} (\|\bm{w}_t\|^2 + \sum_{j \in \mathcal{N}} \|\bm{v}_t^j\|^2)$. -/
theorem icfLyapunov_stochastic_step_le [Nonempty ι]
    {A W : Matrix n n ℝ} {P_c : Matrix ι ι ℝ} {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    {C : ∀ i : ι, Matrix (m i) n ℝ} {V : ∀ i : ι, Matrix (m i) (m i) ℝ}
    (hAssump : StabilityAssumptions A C P_c)
    (hW : W.PosDef) (hV : ∀ i, (V i).PosDef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ i, (Ω₀ i).PosDef) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ p ᵥ* P_c = p ∧
      ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_noise : ℝ, 0 ≤ C_noise ∧
        ∀ (x₀ : n → ℝ) (xHat₀ : ι → n → ℝ) (w : ℕ → n → ℝ)
          (v : ℕ → ∀ i : ι, m i → ℝ) (t : ℕ),
          icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1))
            (icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v (t + 1)) ≤
            ρ * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ t)
              (icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t) +
            C_noise * (w t ⬝ᵥ w t + ∑ j : ι, v t j ⬝ᵥ v t j) := by
  classical
  have hV_psd : ∀ i, (V i).PosSemidef := fun i ↦ (hV i).posSemidef
  obtain ⟨Ω_under, _, Ω_under_plus, Ω_bar_plus, hunder_pd, _, hunder_plus_pd,
    hbar_plus_pd, hpost_bounds, hprior_bounds⟩ :=
    exists_posDef_bounds_icfInfo hθ hJ hc hAssump hW hV hΩ₀
  obtain ⟨p, ⟨hp_pos, hp_sum, hp_stat⟩, _⟩ := hAssump.existsUnique_perronLeftVec
  have hp_stat_c : p ᵥ* (P_c ^ c) = p := vecMul_pow_eq_self hp_stat c
  obtain ⟨α₁, hα₁, α₂, hα₂, hsand, _⟩ :=
    exists_norm_sandwich_icfLyapunov hp_pos hunder_plus_pd hbar_plus_pd hprior_bounds
  obtain ⟨β_tilde, ⟨hβ_pos, hβ_lt⟩, hbc_fn⟩ :=
    exists_iot_cekfPredictionInfoMatrix_upper_bound hAssump.isUnit_sys hW hunder_pd
  have hcontract : ∀ t i, ∀ u : n → ℝ,
      (A *ᵥ u) ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ (A *ᵥ u)) ≤
        β_tilde * (u ⬝ᵥ (icfPostInfo A W P_c hθ J c C V Ω₀ t i *ᵥ u)) :=
    fun t i ↦ (hbc_fn _
      (posDef_icfPostInfo A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀ t i)
      (hpost_bounds t i).1).2
  let η : ℝ := (1 - β_tilde) / (2 * β_tilde)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hβ_lt) (mul_pos two_pos hβ_pos)
  let ρ : ℝ := (1 + η) * β_tilde
  have hρ_eq : ρ = (1 + β_tilde) / 2 := by
    dsimp only [ρ, η]
    field_simp [hβ_pos.ne']
    ring
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; linarith
  have hρ_lt : ρ < 1 := by rw [hρ_eq]; linarith
  obtain ⟨ε_under, hε_under_pos, hε_under_le⟩ := exists_pos_smul_one_le_of_posDef hunder_pd
  let tr_fn (j : ι) : ℝ := (((C j)ᵀ * V j)ᵀ * ((C j)ᵀ * V j)).trace
  have htr_fn_nonneg : ∀ j : ι, 0 ≤ tr_fn j := fun j ↦ by
    dsimp only [tr_fn]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial ((C j)ᵀ * V j)]
    exact (Matrix.posSemidef_conjTranspose_mul_self ((C j)ᵀ * V j)).trace_nonneg
  let K_max : ℝ := ∑ j : ι, tr_fn j
  have hK_max_nonneg : 0 ≤ K_max := Finset.sum_nonneg fun j _ ↦ htr_fn_nonneg j
  let c_w : ℝ := α₂ * (Fintype.card ι : ℝ)
  let c_v : ℝ := (Fintype.card ι : ℝ) ^ 2 * β_tilde * ε_under⁻¹ * K_max
  have hc_w_nonneg : 0 ≤ c_w := mul_nonneg hα₂.le (Nat.cast_nonneg _)
  have hc_v_nonneg : 0 ≤ c_v :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) hβ_pos.le) (inv_nonneg.mpr hε_under_pos.le))
      hK_max_nonneg
  let C_noise : ℝ := 2 * (1 + η⁻¹) * max c_w c_v
  have hC_noise_nonneg : 0 ≤ C_noise :=
    mul_nonneg (mul_nonneg zero_le_two (by positivity)) (le_max_of_le_left hc_w_nonneg)
  refine ⟨p, hp_pos, hp_sum, hp_stat, ρ, ⟨hρ_pos, hρ_lt⟩, C_noise, hC_noise_nonneg,
    fun x₀ xHat₀ w v t ↦ ?_⟩
  let e_t := icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v t
  let e_free := icfNoiseFreeErrorStep (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t) e_t
  let ξ_v : ι → n → ℝ := fun i ↦
    ∑ j : ι, icfErrorNoiseBlock A W P_c hθ J c C V Ω₀ t i j *ᵥ v t j
  let ξ_t : ι → n → ℝ := fun i ↦ ξ_v i + w t
  have he_succ : icfPriorError A W P_c hθ J c C V Ω₀ x₀ xHat₀ w v (t + 1) =
      fun i ↦ e_free i + ξ_t i := by
    ext i r
    rw [icfPriorError_succ_eq A hW hAssump.mem_rowStochastic hθ hJ hc C hV_psd hΩ₀ x₀ xHat₀ w v t i]
    dsimp only [e_free, icfNoiseFreeErrorStep, e_t, ξ_t, ξ_v]
    simp [add_assoc]
  have hyoung_sum :
      icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1))
        (fun i ↦ e_free i + ξ_t i) ≤
        (1 + η) * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) e_free +
        (1 + η⁻¹) * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) ξ_t := by
    simp only [icfLyapunov, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hMi := (posDef_icfPriorInfo A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀
      (t + 1) i).posSemidef
    have hy := dotProduct_add_mulVec_le_of_posSemidef hMi hη_pos (e_free i) (ξ_t i)
    calc
      p i * ((e_free i + ξ_t i) ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ
          (e_free i + ξ_t i)))
        ≤ p i * ((1 + η) *
            (e_free i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ e_free i)) +
            (1 + η⁻¹) * (ξ_t i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ ξ_t i))) :=
        mul_le_mul_of_nonneg_left hy (hp_pos i).le
      _ = (1 + η) *
            (p i * (e_free i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ e_free i))) +
            (1 + η⁻¹) *
            (p i * (ξ_t i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ ξ_t i))) := by
        ring
  have hfree_le :
      (1 + η) * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) e_free ≤
        ρ * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ t) e_t := by
    dsimp only [ρ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (icfLyapunov_noiseFree_le hW hAssump.mem_rowStochastic hθ hJ hc C
        hV_psd hΩ₀ (fun i ↦ (hp_pos i).le) hp_stat_c hβ_pos.le hcontract t e_t)
      (by linarith)
  have hξ_split :
      icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) ξ_t ≤
        2 * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) ξ_v +
        2 * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) (fun _ ↦ w t) := by
    simp only [icfLyapunov, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hMi := (posDef_icfPriorInfo A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀
      (t + 1) i).posSemidef
    have hy := dotProduct_add_mulVec_le_of_posSemidef hMi one_pos (ξ_v i) (w t)
    rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy
    calc
      p i * (ξ_t i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ ξ_t i))
        ≤ p i * (2 * (ξ_v i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ ξ_v i)) +
            2 * (w t ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ w t))) :=
        mul_le_mul_of_nonneg_left hy (hp_pos i).le
      _ = 2 * (p i * (ξ_v i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ ξ_v i))) +
            2 * (p i * (w t ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ w t))) := by
        ring
  have hw_le :
      icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) (fun _ ↦ w t) ≤
        c_w * (w t ⬝ᵥ w t) := by
    have h1 := (hsand (t + 1) (fun _ ↦ w t)).2
    have h2 : collectiveErrorSqNorm (fun _ : ι ↦ w t) = (Fintype.card ι : ℝ) * (w t ⬝ᵥ w t) := by
      simp [collectiveErrorSqNorm, Finset.sum_const, nsmul_eq_mul]
    rw [h2, ← mul_assoc] at h1
    exact h1
  have hsto_c : P_c ^ c ∈ Matrix.rowStochastic ℝ ι :=
    pow_mem_rowStochastic hAssump.mem_rowStochastic c
  have hv_le :
      icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) ξ_v ≤
        c_v * ∑ j : ι, v t j ⬝ᵥ v t j := by
    let z : ι → n → ℝ := fun j ↦ ((C j)ᵀ * V j) *ᵥ v t j
    have hz_le : ∀ j : ι, z j ⬝ᵥ z j ≤ K_max * (v t j ⬝ᵥ v t j) := fun j ↦ by
      have htr_le : tr_fn j ≤ K_max :=
        Finset.single_le_sum (f := tr_fn) (fun l _ ↦ htr_fn_nonneg l) (Finset.mem_univ j)
      exact le_trans (dotProduct_mulVec_self_le_trace_mul ((C j)ᵀ * V j) (v t j))
        (mul_le_mul_of_nonneg_right htr_le (dotProduct_self_nonneg (v t j)))
    have hnode_v : ∀ i : ι,
        ξ_v i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ ξ_v i) ≤
          ((Fintype.card ι : ℝ) ^ 2 * β_tilde * ε_under⁻¹ * K_max) *
            ∑ j : ι, (P_c ^ c) i j * (v t j ⬝ᵥ v t j) := by
      intro i
      let Ω_post := icfPostInfo A W P_c hθ J c C V Ω₀ t i
      have hpd_post : Ω_post.PosDef :=
        posDef_icfPostInfo A hW hAssump.mem_rowStochastic hθ hJ c C hV_psd hΩ₀ t i
      have hdet_post : IsUnit Ω_post.det := (Matrix.isUnit_iff_isUnit_det _).mp hpd_post.isUnit
      let g : n → ℝ := ∑ j : ι, (P_c ^ c) i j • z j
      let u : n → ℝ := - ((Fintype.card ι : ℝ) • (Ω_post⁻¹ *ᵥ g))
      have hξ_eq : ξ_v i = A *ᵥ u := by
        dsimp only [ξ_v, u, g, z, Ω_post]
        rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sum,
          Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [icfErrorNoiseBlock_eq A W P_c hθ hJ hc C V Ω₀ t i j,
          Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_smul, smul_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hξ_eq]
      have hstep1 := hcontract t i u
      have hΩu : u ⬝ᵥ (Ω_post *ᵥ u) =
          (Fintype.card ι : ℝ) ^ 2 * (g ⬝ᵥ (Ω_post⁻¹ *ᵥ g)) := by
        dsimp only [u]
        rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
          Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ω_post hdet_post,
          Matrix.one_mulVec, dotProduct_comm (Ω_post⁻¹ *ᵥ g) g]
        ring
      rw [hΩu] at hstep1
      let Y : Matrix n n ℝ := ε_under • (1 : Matrix n n ℝ)
      have hY : Y.PosDef := Matrix.PosDef.one.smul hε_under_pos
      have hYinv : Y⁻¹ = ε_under⁻¹ • (1 : Matrix n n ℝ) := by
        apply Matrix.inv_eq_right_inv
        dsimp only [Y]
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ hε_under_pos.ne', one_smul]
      have hpost_low : (Ω_post - Y).PosSemidef := by
        rw [show Ω_post - Y = (Ω_post - Ω_under) + (Ω_under - Y) by abel]
        exact (hpost_bounds t i).1.add hε_under_le
      have hinv_up : (ε_under⁻¹ • (1 : Matrix n n ℝ) - Ω_post⁻¹).PosSemidef := by
        rw [← hYinv]
        exact posSemidef_inv_sub_inv_of_posDef hY hpd_post hpost_low
      have hg_inv : g ⬝ᵥ (Ω_post⁻¹ *ᵥ g) ≤ ε_under⁻¹ * (g ⬝ᵥ g) := by
        have hq := dotProduct_mulVec_le_of_posSemidef_sub hinv_up g
        rwa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
      let M_one : ι → Matrix n n ℝ := fun j ↦ (P_c ^ c) i j • (1 : Matrix n n ℝ)
      have hM_one_psd : ∀ j, (M_one j).PosSemidef := fun j ↦
        Matrix.PosSemidef.one.smul (Matrix.nonneg_of_mem_rowStochastic hsto_c)
      have hM_one_sum : ((1 : Matrix n n ℝ) - ∑ j : ι, M_one j).PosSemidef := by
        dsimp only [M_one]
        rw [← Finset.sum_smul, Matrix.sum_row_of_mem_rowStochastic hsto_c i, one_smul, sub_self]
        exact Matrix.PosSemidef.zero
      have hg_cs := dotProduct_inv_mulVec_sum_le hM_one_psd Matrix.PosDef.one hM_one_sum z
      have h1inv : (1 : Matrix n n ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
      have hg_M : (∑ j : ι, M_one j *ᵥ z j) = g := by
        dsimp only [M_one, g]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [h1inv, Matrix.one_mulVec, hg_M] at hg_cs
      have hg_le : g ⬝ᵥ g ≤ K_max * ∑ j : ι, (P_c ^ c) i j * (v t j ⬝ᵥ v t j) := by
        refine le_trans hg_cs ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [M_one]
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        calc
          (P_c ^ c) i j * (z j ⬝ᵥ z j)
            ≤ (P_c ^ c) i j * (K_max * (v t j ⬝ᵥ v t j)) :=
            mul_le_mul_of_nonneg_left (hz_le j) (Matrix.nonneg_of_mem_rowStochastic hsto_c)
          _ = K_max * ((P_c ^ c) i j * (v t j ⬝ᵥ v t j)) := by ring
      calc
        (A *ᵥ u) ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ (A *ᵥ u))
          ≤ β_tilde * ((Fintype.card ι : ℝ) ^ 2 * (g ⬝ᵥ (Ω_post⁻¹ *ᵥ g))) := hstep1
        _ ≤ β_tilde * ((Fintype.card ι : ℝ) ^ 2 * (ε_under⁻¹ *
              (K_max * ∑ j : ι, (P_c ^ c) i j * (v t j ⬝ᵥ v t j)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (le_trans hg_inv (mul_le_mul_of_nonneg_left hg_le (inv_nonneg.mpr hε_under_pos.le)))
              (sq_nonneg _))
            hβ_pos.le
        _ = ((Fintype.card ι : ℝ) ^ 2 * β_tilde * ε_under⁻¹ * K_max) *
              ∑ j : ι, (P_c ^ c) i j * (v t j ⬝ᵥ v t j) := by ring
    rw [icfLyapunov]
    calc
      ∑ i : ι, p i * (ξ_v i ⬝ᵥ (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1) i *ᵥ ξ_v i))
        ≤ ∑ i : ι, p i *
            (((Fintype.card ι : ℝ) ^ 2 * β_tilde * ε_under⁻¹ * K_max) *
              ∑ j : ι, (P_c ^ c) i j * (v t j ⬝ᵥ v t j)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hnode_v i) (hp_pos i).le
      _ = c_v * ∑ j : ι, (∑ i : ι, p i * (P_c ^ c) i j) * (v t j ⬝ᵥ v t j) :=
        sum_mul_const_mul_sum p c_v (P_c ^ c) (fun j ↦ v t j ⬝ᵥ v t j)
      _ ≤ c_v * ∑ j : ι, v t j ⬝ᵥ v t j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hc_v_nonneg
        have hj := congrFun hp_stat_c j
        simp only [Matrix.vecMul, dotProduct] at hj
        rw [hj]
        have hp_le_one : p j ≤ 1 := by
          rw [← hp_sum]
          exact Finset.single_le_sum (fun l _ ↦ (hp_pos l).le) (Finset.mem_univ j)
        exact mul_le_of_le_one_left (dotProduct_self_nonneg (v t j)) hp_le_one
  rw [he_succ]
  have hcw_le : c_w ≤ max c_w c_v := le_max_left c_w c_v
  have hcv_le : c_v ≤ max c_w c_v := le_max_right c_w c_v
  have hwnorm_nonneg : 0 ≤ w t ⬝ᵥ w t := dotProduct_self_nonneg (w t)
  have hvnorm_nonneg : 0 ≤ ∑ j : ι, v t j ⬝ᵥ v t j :=
    Finset.sum_nonneg fun j _ ↦ dotProduct_self_nonneg (v t j)
  have hξ_bound :
      (1 + η⁻¹) * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) ξ_t ≤
        C_noise * (w t ⬝ᵥ w t + ∑ j : ι, v t j ⬝ᵥ v t j) := by
    dsimp only [C_noise]
    have h1η_nonneg : 0 ≤ 1 + η⁻¹ := by positivity
    calc
      (1 + η⁻¹) * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ (t + 1)) ξ_t
        ≤ (1 + η⁻¹) * (2 * (c_v * ∑ j : ι, v t j ⬝ᵥ v t j) + 2 * (c_w * (w t ⬝ᵥ w t))) :=
        mul_le_mul_of_nonneg_left (by linarith [hξ_split, hw_le, hv_le]) h1η_nonneg
      _ ≤ (1 + η⁻¹) *
            (2 * (max c_w c_v * ∑ j : ι, v t j ⬝ᵥ v t j) +
              2 * (max c_w c_v * (w t ⬝ᵥ w t))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcv_le hvnorm_nonneg) zero_le_two)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcw_le hwnorm_nonneg) zero_le_two))
          h1η_nonneg
      _ = 2 * (1 + η⁻¹) * max c_w c_v * (w t ⬝ᵥ w t + ∑ j : ι, v t j ⬝ᵥ v t j) := by ring
  linarith

/-- Iterated scalar dissipation inequality: if $V_{t+1} \le \rho V_t + C d_t$ with
$\rho \in [0, 1)$, $C \ge 0$, and $d_t \le D$, then for all $t \in \mathbb{N}$,
$V_t \le \rho^t V_0 + C D (1 - \rho^t) / (1 - \rho)$. -/
theorem iterated_dissipation_bound {V d : ℕ → ℝ} {ρ C D : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hd : ∀ t, d t ≤ D)
    (hstep : ∀ t, V (t + 1) ≤ ρ * V t + C * d t) (t : ℕ) :
    V t ≤ ρ ^ t * V 0 + C * D * (1 - ρ ^ t) / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      V (t + 1) ≤ ρ * V t + C * d t := hstep t
      _ ≤ ρ * (ρ ^ t * V 0 + C * D * (1 - ρ ^ t) / (1 - ρ)) + C * D :=
        add_le_add (mul_le_mul_of_nonneg_left ih hρ0) (mul_le_mul_of_nonneg_left (hd t) hC)
      _ = ρ ^ (t + 1) * V 0 + C * D * (1 - ρ ^ (t + 1)) / (1 - ρ) := by
        rw [pow_succ']
        field_simp [h1ρ.ne']
        ring

private theorem memLp_icfPriorError {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (μ : Measure Ω_prob) [Nonempty ι]
    (A : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef)
    {P_c : Matrix ι ι ℝ} (hP : P_c ∈ Matrix.rowStochastic ℝ ι)
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {c : ℕ} (hc : 1 ≤ c) (C : ∀ i : ι, Matrix (m i) n ℝ)
    {V : ∀ i : ι, Matrix (m i) (m i) ℝ} (hV : ∀ j, (V j).PosSemidef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ j, (Ω₀ j).PosDef)
    {x₀ : Ω_prob → n → ℝ} {xHat₀ : Ω_prob → ι → n → ℝ}
    {w : ℕ → Ω_prob → n → ℝ} {v : ℕ → ∀ i : ι, Ω_prob → m i → ℝ}
    (hx₀ : ∀ r, MemLp (fun ω ↦ x₀ ω r) 2 μ)
    (hxHat₀ : ∀ i r, MemLp (fun ω ↦ xHat₀ ω i r) 2 μ)
    (hw : ∀ t r, MemLp (fun ω ↦ w t ω r) 2 μ)
    (hv : ∀ t j s, MemLp (fun ω ↦ v t j ω s) 2 μ)
    (t : ℕ) (i : ι) (r : n) :
    MemLp (fun ω ↦ icfPriorError A W P_c hθ J c C V Ω₀
      (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i r) 2 μ := by
  induction t generalizing i r with
  | zero => exact (hx₀ r).sub (hxHat₀ i r)
  | succ t ih =>
    have hpt : (fun ω ↦ icfPriorError A W P_c hθ J c C V Ω₀
        (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) (t + 1) i r) =
      fun ω ↦
        (∑ j : ι, (icfErrorTransitionBlock A W P_c hθ J c C V Ω₀ t i j *ᵥ
          icfPriorError A W P_c hθ J c C V Ω₀
            (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t j) r) +
        (∑ j : ι, (icfErrorNoiseBlock A W P_c hθ J c C V Ω₀ t i j *ᵥ v t j ω) r) +
        w t ω r := by
      ext ω
      rw [icfPriorError_succ_eq A hW hP hθ hJ hc C hV hΩ₀]
      simp [Finset.sum_apply]
    rw [hpt]
    refine ((memLp_finsetSum Finset.univ fun j _ ↦
      ProbabilityTheory.memLp_mulVec _ (fun s ↦ ih j s) r).add
      (memLp_finsetSum Finset.univ fun j _ ↦
        ProbabilityTheory.memLp_mulVec _ (fun s ↦ hv t j s) r)).add (hw t r)

private theorem integrable_quad_of_memLp {Ω_prob k : Type*} [MeasurableSpace Ω_prob]
    [Fintype k] (μ : Measure Ω_prob) (M : Matrix k k ℝ) {X : Ω_prob → k → ℝ}
    (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) μ := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) =
      fun ω ↦ ∑ r : k, ∑ s : k, M r s * (X ω r * X ω s) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦
      ((hX r).integrable_mul (hX s)).const_mul (M r s)

/-- **Uniform Mean-Square Boundedness of the Collective Estimation Error Dynamics**:
under `StabilityAssumptions A C P_c`, coordinate partition `J`, $c \ge 1$, $W \succ 0$,
$V^i \succ 0$, $\Omega_{0|0}^i \succ 0$, and second-order random initial state/estimates and
process/measurement noise sequences with uniformly bounded second moments
$\mathbb{E}[\|\bm{w}_t\|^2] \le B_w$ and $\mathbb{E}[\|\bm{v}_t^j\|^2] \le B_v$, there exists a
uniform finite bound $B_{\mathrm{ms}} \ge 0$ such that
$\mathbb{E}[\|\bm{e}_t^i\|^2] \le B_{\mathrm{ms}}$ for every sensor node $i \in \mathcal{N}$ and
every time step $t \in \mathbb{N}$. -/
theorem exists_meanSquare_bound_icfPriorError
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] (μ : Measure Ω_prob)
    [Nonempty ι] {A W : Matrix n n ℝ} {P_c : Matrix ι ι ℝ} {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    {C : ∀ i : ι, Matrix (m i) n ℝ} {V : ∀ i : ι, Matrix (m i) (m i) ℝ}
    (hAssump : StabilityAssumptions A C P_c)
    (hW : W.PosDef) (hV : ∀ i, (V i).PosDef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ i, (Ω₀ i).PosDef)
    {x₀ : Ω_prob → n → ℝ} {xHat₀ : Ω_prob → ι → n → ℝ}
    {w : ℕ → Ω_prob → n → ℝ} {v : ℕ → ∀ i : ι, Ω_prob → m i → ℝ}
    (hx₀ : ∀ r, MemLp (fun ω ↦ x₀ ω r) 2 μ)
    (hxHat₀ : ∀ i r, MemLp (fun ω ↦ xHat₀ ω i r) 2 μ)
    (hw : ∀ t r, MemLp (fun ω ↦ w t ω r) 2 μ)
    (hv : ∀ t j s, MemLp (fun ω ↦ v t j ω s) 2 μ)
    {B_w B_v : ℝ} (hB_w_nonneg : 0 ≤ B_w) (hB_v_nonneg : 0 ≤ B_v)
    (hB_w : ∀ t, ∫ ω, (w t ω ⬝ᵥ w t ω) ∂μ ≤ B_w)
    (hB_v : ∀ t j, ∫ ω, (v t j ω ⬝ᵥ v t j ω) ∂μ ≤ B_v) :
    ∃ B_ms : ℝ, 0 ≤ B_ms ∧ ∀ t : ℕ, ∀ i : ι,
      ∫ ω,
        (icfPriorError A W P_c hθ J c C V Ω₀
          (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i ⬝ᵥ
        icfPriorError A W P_c hθ J c C V Ω₀
          (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i) ∂μ ≤ B_ms := by
  classical
  have hV_psd : ∀ i, (V i).PosSemidef := fun i ↦ (hV i).posSemidef
  obtain ⟨p, hp_pos, _, _, ρ, ⟨hρ_pos, hρ_lt⟩, C_noise, hC_noise_nonneg, hstep_pt⟩ :=
    icfLyapunov_stochastic_step_le hθ hJ hc hAssump hW hV hΩ₀
  obtain ⟨_, _, Ω_under_plus, Ω_bar_plus, _, _, hunder_plus_pd, hbar_plus_pd, _, hprior_bounds⟩ :=
    exists_posDef_bounds_icfInfo hθ hJ hc hAssump hW hV hΩ₀
  obtain ⟨α₁, hα₁, _, _, hsand, _⟩ :=
    exists_norm_sandwich_icfLyapunov hp_pos hunder_plus_pd hbar_plus_pd hprior_bounds
  let e_rv (t : ℕ) (ω : Ω_prob) (i : ι) : n → ℝ :=
    icfPriorError A W P_c hθ J c C V Ω₀
      (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i
  have he_memLp : ∀ t i r, MemLp (fun ω ↦ e_rv t ω i r) 2 μ :=
    fun t i r ↦ memLp_icfPriorError μ A hW hAssump.mem_rowStochastic hθ hJ hc C
      hV_psd hΩ₀ hx₀ hxHat₀ hw hv t i r
  have hint_e_norm : ∀ t i, Integrable (fun ω ↦ e_rv t ω i ⬝ᵥ e_rv t ω i) μ := by
    intro t i
    simpa using integrable_quad_of_memLp μ (1 : Matrix n n ℝ) (he_memLp t i)
  have hint_w : ∀ t, Integrable (fun ω ↦ w t ω ⬝ᵥ w t ω) μ := by
    intro t
    simpa using integrable_quad_of_memLp μ (1 : Matrix n n ℝ) (hw t)
  have hint_v : ∀ t j, Integrable (fun ω ↦ v t j ω ⬝ᵥ v t j ω) μ := by
    intro t j
    simpa using integrable_quad_of_memLp μ (1 : Matrix (m j) (m j) ℝ) (hv t j)
  have hint_lyap : ∀ t,
      Integrable (fun ω ↦ icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ t) (e_rv t ω)) μ := by
    intro t
    unfold icfLyapunov
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_quad_of_memLp μ (icfPriorInfo A W P_c hθ J c C V Ω₀ t i)
        (he_memLp t i)).const_mul (p i)
  let V_mean (t : ℕ) : ℝ :=
    ∫ ω, icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ t) (e_rv t ω) ∂μ
  let d_mean (t : ℕ) : ℝ :=
    ∫ ω, (w t ω ⬝ᵥ w t ω + ∑ j : ι, v t j ω ⬝ᵥ v t j ω) ∂μ
  let D_bound : ℝ := B_w + (Fintype.card ι : ℝ) * B_v
  have hD_nonneg : 0 ≤ D_bound :=
    add_nonneg hB_w_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_v_nonneg)
  have hd_le : ∀ t, d_mean t ≤ D_bound := by
    intro t
    dsimp only [d_mean, D_bound]
    rw [integral_add (hint_w t) (integrable_finsetSum Finset.univ fun j _ ↦ hint_v t j),
      integral_finsetSum Finset.univ fun j _ ↦ hint_v t j]
    refine add_le_add (hB_w t) ?_
    calc
      ∑ j : ι, ∫ ω, (v t j ω ⬝ᵥ v t j ω) ∂μ
        ≤ ∑ _j : ι, B_v := Finset.sum_le_sum fun j _ ↦ hB_v t j
      _ = (Fintype.card ι : ℝ) * B_v := by simp [Finset.sum_const, nsmul_eq_mul]
  have hV_step : ∀ t, V_mean (t + 1) ≤ ρ * V_mean t + C_noise * d_mean t := by
    intro t
    dsimp only [V_mean, d_mean]
    have hint_d : Integrable (fun ω ↦ w t ω ⬝ᵥ w t ω + ∑ j : ι, v t j ω ⬝ᵥ v t j ω) μ :=
      (hint_w t).add (integrable_finsetSum Finset.univ fun j _ ↦ hint_v t j)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_lyap t).const_mul ρ) (hint_d.const_mul C_noise)]
    exact integral_mono (hint_lyap (t + 1))
      (((hint_lyap t).const_mul ρ).add (hint_d.const_mul C_noise))
      fun ω ↦ hstep_pt (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t
  have hV0_nonneg : 0 ≤ V_mean 0 :=
    integral_nonneg fun ω ↦
      le_trans (mul_nonneg hα₁.le (collectiveErrorSqNorm_nonneg (e_rv 0 ω)))
        (hsand 0 (e_rv 0 ω)).1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  let B_ms : ℝ := α₁⁻¹ * (V_mean 0 + C_noise * D_bound / (1 - ρ))
  have hB_ms_nonneg : 0 ≤ B_ms :=
    mul_nonneg (inv_nonneg.mpr hα₁.le)
      (add_nonneg hV0_nonneg (div_nonneg (mul_nonneg hC_noise_nonneg hD_nonneg) h1ρ.le))
  refine ⟨B_ms, hB_ms_nonneg, fun t i ↦ ?_⟩
  have hV_t := iterated_dissipation_bound hρ_pos.le hρ_lt hC_noise_nonneg hd_le hV_step t
  have hρ_pow_le : ρ ^ t ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt.le
  have h1_sub_pow_le : 1 - ρ ^ t ≤ 1 := by linarith [pow_nonneg hρ_pos.le t]
  have hV_t_le : V_mean t ≤ V_mean 0 + C_noise * D_bound / (1 - ρ) := by
    refine le_trans hV_t (add_le_add (mul_le_of_le_one_left hV0_nonneg hρ_pow_le) ?_)
    rw [div_le_div_iff_of_pos_right h1ρ]
    exact mul_le_of_le_one_right (mul_nonneg hC_noise_nonneg hD_nonneg) h1_sub_pow_le
  have hpt_le : ∀ ω, e_rv t ω i ⬝ᵥ e_rv t ω i ≤
      α₁⁻¹ * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ t) (e_rv t ω) := by
    intro ω
    have h1 := single_le_collectiveErrorSqNorm (e_rv t ω) i
    have h2 := (hsand t (e_rv t ω)).1
    calc
      e_rv t ω i ⬝ᵥ e_rv t ω i ≤ collectiveErrorSqNorm (e_rv t ω) := h1
      _ = α₁⁻¹ * (α₁ * collectiveErrorSqNorm (e_rv t ω)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hα₁.ne', one_mul]
      _ ≤ α₁⁻¹ * icfLyapunov p (icfPriorInfo A W P_c hθ J c C V Ω₀ t) (e_rv t ω) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα₁.le)
  have hint_le := integral_mono (hint_e_norm t i) ((hint_lyap t).const_mul α₁⁻¹) hpt_le
  rw [integral_const_mul] at hint_le
  exact le_trans hint_le (mul_le_mul_of_nonneg_left hV_t_le (inv_nonneg.mpr hα₁.le))

/-- **Asymptotic Mean-Square Boundedness of the Collective Estimation Error Dynamics**:
under `StabilityAssumptions A C P_c`, coordinate partition `J`, $c \ge 1$, $W \succ 0$,
$V^i \succ 0$, $\Omega_{0|0}^i \succ 0$, and second-order random initial state/estimates and
process/measurement noise sequences with uniformly bounded second moments, the estimation error
$\bm{e}_t^i = \bm{x}_t - \hat{\bm{x}}_{t|t-1}^i$ is asymptotically bounded in mean square for every
sensor node $i \in \mathcal{N}$:
$\limsup_{t \to \infty} \mathbb{E}[\|\bm{e}_t^i\|^2] < \top$. -/
theorem limsup_meanSquare_icfPriorError_lt_top
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] (μ : Measure Ω_prob)
    [Nonempty ι] {A W : Matrix n n ℝ} {P_c : Matrix ι ι ℝ} {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    {C : ∀ i : ι, Matrix (m i) n ℝ} {V : ∀ i : ι, Matrix (m i) (m i) ℝ}
    (hAssump : StabilityAssumptions A C P_c)
    (hW : W.PosDef) (hV : ∀ i, (V i).PosDef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ i, (Ω₀ i).PosDef)
    {x₀ : Ω_prob → n → ℝ} {xHat₀ : Ω_prob → ι → n → ℝ}
    {w : ℕ → Ω_prob → n → ℝ} {v : ℕ → ∀ i : ι, Ω_prob → m i → ℝ}
    (hx₀ : ∀ r, MemLp (fun ω ↦ x₀ ω r) 2 μ)
    (hxHat₀ : ∀ i r, MemLp (fun ω ↦ xHat₀ ω i r) 2 μ)
    (hw : ∀ t r, MemLp (fun ω ↦ w t ω r) 2 μ)
    (hv : ∀ t j s, MemLp (fun ω ↦ v t j ω s) 2 μ)
    {B_w B_v : ℝ} (hB_w_nonneg : 0 ≤ B_w) (hB_v_nonneg : 0 ≤ B_v)
    (hB_w : ∀ t, ∫ ω, (w t ω ⬝ᵥ w t ω) ∂μ ≤ B_w)
    (hB_v : ∀ t j, ∫ ω, (v t j ω ⬝ᵥ v t j ω) ∂μ ≤ B_v) (i : ι) :
    Filter.limsup
      (fun t : ℕ ↦ ENNReal.ofReal
        (∫ ω,
          (icfPriorError A W P_c hθ J c C V Ω₀
            (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i ⬝ᵥ
          icfPriorError A W P_c hθ J c C V Ω₀
            (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i) ∂μ))
      Filter.atTop < ⊤ := by
  obtain ⟨B_ms, _, hbound⟩ :=
    exists_meanSquare_bound_icfPriorError μ hθ hJ hc hAssump hW hV hΩ₀
      hx₀ hxHat₀ hw hv hB_w_nonneg hB_v_nonneg hB_w hB_v
  refine lt_of_le_of_lt
    (Filter.limsup_le_of_le
      (h := Filter.Eventually.of_forall fun t ↦ ENNReal.ofReal_le_ofReal (hbound t i)))
    ENNReal.ofReal_lt_top

end StochasticStability

/-! ### Non-Vacuity Witness: 4D Target-Tracking Multi-Sensor System -/

section TargetTrackingWitness

/-- The 4D target-tracking multi-sensor system $(A, \{C^i\})$ from Section VI is collectively
observable. -/
theorem isCollectivelyObservable_targetSystem :
    IsCollectivelyObservable targetSystemMatrix (fun _ : Fin 2 ↦ targetMeasMatrix) := by
  intro x hx
  have h0 := hx 0 (by decide) 0
  have h1 := hx 1 (by decide) 0
  rw [pow_zero, Matrix.one_mulVec] at h0
  rw [pow_one] at h1
  have hx0 : x 0 = 0 := by
    have h00 := congrFun h0 0
    revert h00
    simp [targetMeasMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hx1 : x 1 = 0 := by
    have h01 := congrFun h0 1
    revert h01
    simp [targetMeasMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hx2 : x 2 = 0 := by
    have h10 := congrFun h1 0
    revert h10
    simp [targetMeasMatrix_def, targetSystemMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hx0]
  have hx3 : x 3 = 0 := by
    have h11 := congrFun h1 1
    revert h11
    simp [targetMeasMatrix_def, targetSystemMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hx1]
  ext r
  fin_cases r <;> simp [hx0, hx1, hx2, hx3]

/-- Joint satisfiability of `StabilityAssumptions` and the hypotheses of Lemmas 1–3 on the 4D
target-tracking system from Section VI with asymmetric primitive consensus matrix
`Matrix.finTwoStochasticAsymm` and Table III Case 1 schedule `table3Case1Partition`. -/
theorem stabilityAssumptions_targetSystem_witness :
    StabilityAssumptions targetSystemMatrix (fun _ : Fin 2 ↦ targetMeasMatrix)
      Matrix.finTwoStochasticAsymm ∧
    IsCoordPartition table3Case1Partition ∧
    (processInfoMatrix targetProcessCov).PosDef ∧
    (∀ _i : Fin 2, (measInfoMatrix targetMeasCov).PosDef) := by
  have hprim : Matrix.finTwoStochasticAsymm.IsPrimitive :=
    Matrix.isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one
      Matrix.finTwoStochasticAsymm_properties.2.1
      Matrix.finTwoStochasticAsymm_properties.2.2.1
  exact ⟨⟨isUnit_targetSystemMatrix, isCollectivelyObservable_targetSystem,
      Matrix.finTwoStochasticAsymm_properties.1, hprim⟩,
    isCoordPartition_table3Case1,
    posDef_processInfoMatrix posDef_targetProcessCov,
    fun _ ↦ posDef_measInfoMatrix posDef_targetMeasCov⟩

end TargetTrackingWitness

end Papers.arxiv_2112_08121
