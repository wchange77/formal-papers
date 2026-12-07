module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Robust Covariance Control for Uncertain Linear Systems", arXiv:2312.05833 (v1),
   https://arxiv.org/abs/2312.05833. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05833.RobustCounterpart

/-!
# Double Integrator Numerical Benchmark and Joint Intended-Domain Non-Vacuity

This module formalizes Section 6 of Joshua Pilipovsky and Panagiotis
Tsiotras, *Data-Driven Robust Covariance Control for Uncertain Linear Systems*
(`arXiv:2312.05833v1`), proved under standard Lean axioms:

1. **Discrete-Time Double Integrator Model and Reported Terminal Covariance**:
   - Ground-truth discrete-time double integrator dynamics
     $A(\Delta T) = \begin{bmatrix} 1 & \Delta T \\ 0 & 1 \end{bmatrix}$,
     $B(\Delta T) = \begin{bmatrix} 0 \\ \Delta T \end{bmatrix}$ (`doubleIntegratorA`,
     `doubleIntegratorB`), sampling period $\Delta T = 1$ (`doubleIntegratorDeltaT`), disturbance
     input matrix $D = 0.1 I_2$ (`doubleIntegratorD`), boundary conditions
     $\mu_0 = [30, 1]^\intercal$, $\Sigma_0 = \mathrm{diag}(1, 0.5) \succ 0$,
     $\mu_f = [-10, 0]^\intercal$, $\Sigma_f = 0.5 I_2 \succ 0$, horizon parameters $N = 10$,
     $T = 15$, $\delta = 0.001$, and dynamics perturbations $\Delta A(\tau)$, $\Delta B(\tau)$,
     $\Delta D$.
   - Strict positive definiteness of $\Sigma_0$, $\Sigma_f$, $D D^\intercal$,
     $(D + \Delta D)(D + \Delta D)^\intercal$, and the reported RDD-CS terminal covariance
     $\Sigma_N^{\mathrm{RDD-CS}} = \begin{bmatrix} 0.2612 & 0.0252 \\ 0.0252 & 0.0941
     \end{bmatrix}$, together with strict Loewner containment
     $\Sigma_N^{\mathrm{RDD-CS}} \prec \Sigma_f$ (`posDef_doubleIntegratorSigf_sub_sigNRDDCS`,
     `doubleIntegratorSigNRDDCS_le_doubleIntegratorSigf`).
2. **Joint Intended-Domain Non-Vacuity Witnesses**:
   - Minimal-horizon ($T = 3$) exact-data joint witness
     (`exists_doubleIntegrator_robustDDCS_witness`).
   - Non-degenerate noisy ($T = 4 > n + m = 3$) joint intended-domain witness
     (`exists_doubleIntegrator_noisy_robustDDCS_witness`) with simultaneously nonzero true noise
     $\Xi_{0,T} \ne 0$, nonzero MLE estimate $\Xi_{0,T}^\star \ne 0$, nonzero estimation error
     $\Xi_{0,T} - \Xi_{0,T}^\star \ne 0$, nonzero consistency projector $\Gamma \ne 0$, full row
     rank data, data consistency, spectral ambiguity ball membership, robust and relaxed DD-CS
     feasibility, actual closed-loop terminal covariance domination, and nontrivial mean steering
     $\mu_i \ne \mu_f$.
-/

public section

noncomputable section

open Matrix Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2312_05833

/-! ### Section 6: Double Integrator Benchmark Parameters and Matrix Definiteness -/

section DoubleIntegratorBenchmark

/-- Discrete-time double integrator state transition matrix
$A(\Delta T) = \begin{bmatrix} 1 & \Delta T \\ 0 & 1 \end{bmatrix}$ from Section 6, equation
(29). -/
def doubleIntegratorA (ΔT : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, ΔT; 0, 1]

/-- Definitional expansion of `doubleIntegratorA`. -/
theorem doubleIntegratorA_def (ΔT : ℝ) :
    doubleIntegratorA ΔT = !![1, ΔT; 0, 1] := by rfl

/-- Discrete-time double integrator input matrix
$B(\Delta T) = \begin{bmatrix} 0 \\ \Delta T \end{bmatrix}$ from Section 6, equation (29). -/
def doubleIntegratorB (ΔT : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![0; ΔT]

/-- Definitional expansion of `doubleIntegratorB`. -/
theorem doubleIntegratorB_def (ΔT : ℝ) :
    doubleIntegratorB ΔT = !![0; ΔT] := by rfl

/-- Sampling period $\Delta T = 1$ from Section 6. -/
def doubleIntegratorDeltaT : ℝ := 1

/-- Definitional expansion of `doubleIntegratorDeltaT`. -/
theorem doubleIntegratorDeltaT_def : doubleIntegratorDeltaT = 1 := by rfl

/-- Nominal disturbance input matrix $D = 0.1 I_2$ from Section 6. -/
def doubleIntegratorD : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1

/-- Definitional expansion of `doubleIntegratorD`. -/
theorem doubleIntegratorD_def :
    doubleIntegratorD = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Initial state mean vector $\mu_0 = [30, 1]^\intercal$ from Section 6. -/
def doubleIntegratorMu0 : Fin 2 → ℝ := ![30, 1]

/-- Definitional expansion of `doubleIntegratorMu0`. -/
theorem doubleIntegratorMu0_def : doubleIntegratorMu0 = ![30, 1] := by rfl

/-- Initial state covariance $\Sigma_0 = \mathrm{diag}(1, 0.5)$ from Section 6. -/
def doubleIntegratorSig0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1 / 2]

/-- Definitional expansion of `doubleIntegratorSig0`. -/
theorem doubleIntegratorSig0_def : doubleIntegratorSig0 = !![1, 0; 0, 1 / 2] := by rfl

/-- Terminal target state mean vector $\mu_f = [-10, 0]^\intercal$ from Section 6. -/
def doubleIntegratorMuf : Fin 2 → ℝ := ![-10, 0]

/-- Definitional expansion of `doubleIntegratorMuf`. -/
theorem doubleIntegratorMuf_def : doubleIntegratorMuf = ![-10, 0] := by rfl

/-- Terminal target state covariance $\Sigma_f = 0.5 I_2$ from Section 6. -/
def doubleIntegratorSigf : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1

/-- Definitional expansion of `doubleIntegratorSigf`. -/
theorem doubleIntegratorSigf_def :
    doubleIntegratorSigf = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Planning horizon $N = 10$ from Section 6. -/
def doubleIntegratorHorizonN : ℕ := 10

/-- Definitional expansion of `doubleIntegratorHorizonN`. -/
theorem doubleIntegratorHorizonN_def : doubleIntegratorHorizonN = 10 := by rfl

/-- Data-collection horizon $T = 15$ from Section 6. -/
def doubleIntegratorDataT : ℕ := 15

/-- Definitional expansion of `doubleIntegratorDataT`. -/
theorem doubleIntegratorDataT_def : doubleIntegratorDataT = 15 := by rfl

/-- Risk threshold $\delta = 0.001$ from Section 6. -/
def doubleIntegratorRiskDelta : ℝ := 1 / 1000

/-- Definitional expansion of `doubleIntegratorRiskDelta`. -/
theorem doubleIntegratorRiskDelta_def : doubleIntegratorRiskDelta = 1 / 1000 := by rfl

/-- Terminal covariance matrix achieved by the Robust DD-CS controller in Section 6:
$$\Sigma_N^{\mathrm{RDD-CS}} = \begin{bmatrix} 0.2612 & 0.0252 \\ 0.0252 & 0.0941 \end{bmatrix}.$$
-/
def doubleIntegratorSigNRDDCS : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2612 / 10000, 252 / 10000; 252 / 10000, 941 / 10000]

/-- Definitional expansion of `doubleIntegratorSigNRDDCS`. -/
theorem doubleIntegratorSigNRDDCS_def :
    doubleIntegratorSigNRDDCS = !![2612 / 10000, 252 / 10000; 252 / 10000, 941 / 10000] := by rfl

/-- Perturbation magnitude $\tau = 0.05$ for the dynamics perturbation experiment in Section 6. -/
def doubleIntegratorTau : ℝ := 5 / 100

/-- Definitional expansion of `doubleIntegratorTau`. -/
theorem doubleIntegratorTau_def : doubleIntegratorTau = 5 / 100 := by rfl

/-- State-matrix perturbation $\Delta A(\tau) = \tau e_1 e_2^\intercal =
\begin{bmatrix} 0 & \tau \\ 0 & 0 \end{bmatrix}$ from Section 6. -/
def doubleIntegratorDeltaA (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, τ; 0, 0]

/-- Definitional expansion of `doubleIntegratorDeltaA`. -/
theorem doubleIntegratorDeltaA_def (τ : ℝ) :
    doubleIntegratorDeltaA τ = !![0, τ; 0, 0] := by rfl

/-- Input-matrix perturbation $\Delta B(\tau) = \tau e_2 = \begin{bmatrix} 0 \\ \tau \end{bmatrix}$
from Section 6. -/
def doubleIntegratorDeltaB (τ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![0; τ]

/-- Definitional expansion of `doubleIntegratorDeltaB`. -/
theorem doubleIntegratorDeltaB_def (τ : ℝ) :
    doubleIntegratorDeltaB τ = !![0; τ] := by rfl

/-- Disturbance-matrix perturbation $\Delta D = 0.2 I_2$ from Section 6. -/
def doubleIntegratorDeltaD : Matrix (Fin 2) (Fin 2) ℝ := (2 / 10 : ℝ) • 1

/-- Definitional expansion of `doubleIntegratorDeltaD`. -/
theorem doubleIntegratorDeltaD_def :
    doubleIntegratorDeltaD = (2 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

private lemma posDef_fin_two_of_sylvester {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 = M 1 0) (h00 : 0 < M 0 0)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  have hHerm : M.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  simp only [star_trivial]
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    refine hx (funext fun i ↦ ?_)
    fin_cases i
    · exact h.1
    · exact h.2
  have hexp : x ⬝ᵥ M *ᵥ x =
      M 0 0 * (x 0 + (M 0 1 / M 0 0) * x 1) ^ 2 +
        ((M 0 0 * M 1 1 - M 0 1 ^ 2) / M 0 0) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]
    have hne : M 0 0 ≠ 0 := h00.ne'
    field_simp [hne]; ring
  rw [hexp]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := hx_ne.resolve_right (not_not.mpr hx1)
    have hpos : 0 < M 0 0 * x 0 ^ 2 := mul_pos h00 (sq_pos_of_ne_zero hx0)
    rw [hx1]; linarith
  · have h1 : 0 ≤ M 0 0 * (x 0 + (M 0 1 / M 0 0) * x 1) ^ 2 :=
      mul_nonneg h00.le (sq_nonneg _)
    have h2 : 0 < ((M 0 0 * M 1 1 - M 0 1 ^ 2) / M 0 0) * x 1 ^ 2 :=
      mul_pos (div_pos hdet h00) (sq_pos_of_ne_zero hx1)
    linarith

/-- The initial state covariance $\Sigma_0 = \mathrm{diag}(1, 0.5)$ is positive definite. -/
theorem posDef_doubleIntegratorSig0 : doubleIntegratorSig0.PosDef := by
  refine posDef_fin_two_of_sylvester ?_ ?_ ?_ <;> norm_num [doubleIntegratorSig0_def]

/-- The target terminal covariance $\Sigma_f = 0.5 I_2$ is positive definite. -/
theorem posDef_doubleIntegratorSigf : doubleIntegratorSigf.PosDef := by
  rw [doubleIntegratorSigf_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- The nominal disturbance covariance $\Sigma_\xi = D D^\intercal = 0.01 I_2$ is positive
definite. -/
theorem posDef_noiseCov_doubleIntegratorD : (noiseCov doubleIntegratorD).PosDef := by
  have h : noiseCov doubleIntegratorD = (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [noiseCov_def, doubleIntegratorD_def]
    ext i j; simp; ring
  rw [h]; exact Matrix.PosDef.one.smul (by norm_num)

/-- The perturbed disturbance covariance $(D + \Delta D)(D + \Delta D)^\intercal = 0.09 I_2$ is
positive definite. -/
theorem posDef_noiseCov_doubleIntegratorD_add_deltaD :
    (noiseCov (doubleIntegratorD + doubleIntegratorDeltaD)).PosDef := by
  have h : noiseCov (doubleIntegratorD + doubleIntegratorDeltaD) =
      (9 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hsum : doubleIntegratorD + doubleIntegratorDeltaD =
        (3 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [doubleIntegratorD_def, doubleIntegratorDeltaD_def, ← add_smul]; norm_num
    rw [hsum, noiseCov_def]; ext i j; simp; ring
  rw [h]; exact Matrix.PosDef.one.smul (by norm_num)

/-- The RDD-CS terminal covariance $\Sigma_N^{\mathrm{RDD-CS}}$ reported in Section 6 is positive
definite. -/
theorem posDef_doubleIntegratorSigNRDDCS : doubleIntegratorSigNRDDCS.PosDef := by
  refine posDef_fin_two_of_sylvester ?_ ?_ ?_ <;> norm_num [doubleIntegratorSigNRDDCS_def]

/-- **Section 6 Terminal Covariance Strict Containment (`\Sigma_N^{\mathrm{RDD-CS}} \prec
\Sigma_f`)**: the difference $\Sigma_f - \Sigma_N^{\mathrm{RDD-CS}}$ is strictly positive definite,
hence $\Sigma_N^{\mathrm{RDD-CS}} \le \Sigma_f$ in the Loewner order. -/
theorem posDef_doubleIntegratorSigf_sub_sigNRDDCS :
    (doubleIntegratorSigf - doubleIntegratorSigNRDDCS).PosDef := by
  refine posDef_fin_two_of_sylvester ?_ ?_ ?_ <;>
    norm_num [doubleIntegratorSigf_def, doubleIntegratorSigNRDDCS_def]

/-- Loewner-order terminal covariance containment $\Sigma_N^{\mathrm{RDD-CS}} \le \Sigma_f$ in
Section 6. -/
theorem doubleIntegratorSigNRDDCS_le_doubleIntegratorSigf :
    doubleIntegratorSigNRDDCS ≤ doubleIntegratorSigf :=
  Matrix.le_iff.mpr posDef_doubleIntegratorSigf_sub_sigNRDDCS.posSemidef

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma sumElim_dotProduct_sumElim' {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u₁ v₁ : ι₁ → ℝ) (u₂ v₂ : ι₂ → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Shared robust DD-CS LMI positivity check for the double-integrator witnesses: whenever
`S₀ᵀ * S₀ = 1` and `(X₁ - Ξ_hat) * S₀ = A`, the step-0 robust DD-CS LMI with `Σ₀ = I₂`,
`Σ₁ = 6 I₂ + D Dᵀ`, `ρ = 1/2`, and `λ = 1` is positive semidefinite. -/
private lemma posSemidef_doubleIntegrator_robustDDCSLMI {T : ℕ}
    (X₁ Ξ_hat : Matrix (Fin 2) (Fin T) ℝ) (S₀ : Matrix (Fin T) (Fin 2) ℝ)
    (hS₀T_S₀ : S₀ᵀ * S₀ = 1)
    (hX₁S₀ : (X₁ - Ξ_hat) * S₀ = doubleIntegratorA doubleIntegratorDeltaT) :
    (robustDDCSLMI ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + noiseCov doubleIntegratorD)
      (noiseCov doubleIntegratorD) X₁ Ξ_hat S₀ (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 / 2 : ℝ) 1).PosSemidef := by
  set A := doubleIntegratorA doubleIntegratorDeltaT
  set D := doubleIntegratorD
  rw [robustDDCSLMI_def,
    posSemidef_robustCounterpartLMI_iff_of_pos (covPerturbL S₀) covPerturbR zero_lt_one]
  have hNom :
      nominalCovLMI ((6 : ℝ) • 1 + noiseCov D) (noiseCov D) X₁ Ξ_hat S₀ 1 =
        Matrix.fromBlocks ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) A Aᵀ 1 := by
    rw [nominalCovLMI_def, add_sub_cancel_right, ← Matrix.transpose_mul, hX₁S₀]
  have hLtL : (covPerturbL S₀)ᵀ * covPerturbL S₀ =
      Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 1 := by
    ext (i | i) (j | j)
    · simp [covPerturbL_def, Matrix.mul_apply]
    · simp [covPerturbL_def, Matrix.mul_apply]
    · simp [covPerturbL_def, Matrix.mul_apply]
    · have hij := congrFun (congrFun hS₀T_S₀ i) j
      simpa [covPerturbL_def, Matrix.mul_apply] using hij
  have hSchur :
      nominalCovLMI ((6 : ℝ) • 1 + noiseCov D) (noiseCov D) X₁ Ξ_hat S₀ 1 -
          (1 : ℝ) • ((covPerturbR (n := Fin 2))ᵀ * covPerturbR) -
          ((1 / 2 : ℝ) ^ 2 / 1) • ((covPerturbL S₀)ᵀ * covPerturbL S₀) =
        Matrix.fromBlocks ((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) A Aᵀ
          ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hNom, covPerturbR_transpose_mul_self, hLtL]
    ext (i | i) (j | j) <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, smul_eq_mul] <;>
      ring
  rw [hSchur]
  have hHerm :
      (Matrix.fromBlocks ((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) A Aᵀ
        ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_transpose]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun z ↦ ?_⟩
  simp only [star_trivial]
  let u : Fin 2 → ℝ := z ∘ Sum.inl
  let w : Fin 2 → ℝ := z ∘ Sum.inr
  have hz : z = Sum.elim u w := by ext (i | j) <;> rfl
  rw [hz, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim']
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have htr : w ⬝ᵥ Aᵀ *ᵥ u = u ⬝ᵥ (A *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr]
  simp only [A, doubleIntegratorA_def, doubleIntegratorDeltaT_def, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq1 : 0 ≤ (2 * u 0 + (1 / 2 : ℝ) * (w 0 + w 1)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (2 * u 1 + (1 / 2 : ℝ) * w 1) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (w 0 - w 1) ^ 2 := sq_nonneg _
  have hsq4 : 0 ≤ u 0 ^ 2 := sq_nonneg _
  have hsq5 : 0 ≤ u 1 ^ 2 := sq_nonneg _
  have hsq6 : 0 ≤ w 0 ^ 2 := sq_nonneg _
  linarith

/-- **Joint Intended-Domain Non-Vacuity on the Double Integrator System ($T = 3$)**: on the
Section 6 discrete-time double integrator dynamics
$A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$, $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$,
$D = 0.1 I_2$ with positive definite disturbance covariance $\Sigma_\xi = D D^\intercal \succ 0$,
there exist collected input-state-noise data matrices $(U_{0,T}, X_{0,T}, X_{1,T}, \Xi_{0,T})$ of
length $T = 3$ and decision trajectories $(\Sigma, S, Y, \lambda)$ with positive radius $\rho > 0$
jointly satisfying full row rank, data consistency, spectral-ball containment, positive definite
covariances and strictly positive multipliers, robust and relaxed DD-CS feasibility, and indirect
data-driven mean steering feasibility. -/
theorem exists_doubleIntegrator_robustDDCS_witness :
    let A := doubleIntegratorA doubleIntegratorDeltaT
    let B := doubleIntegratorB doubleIntegratorDeltaT
    let D := doubleIntegratorD
    ∃ (U₀ : Matrix (Fin 1) (Fin 3) ℝ)
      (X₀ X₁ Ξ₀ : Matrix (Fin 2) (Fin 3) ℝ)
      (ρ : ℝ)
      (Sig : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (S : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ)
      (Y : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ)
      (lam : Fin 1 → ℝ)
      (mean : ℕ → Fin 2 → ℝ) (v : Fin 1 → Fin 1 → ℝ),
      0 < ρ ∧
      X₁ = A * X₀ + B * U₀ + Ξ₀ ∧
      HasFullRowRankData U₀ X₀ ∧
      IsDataConsistent U₀ X₀ X₁ Ξ₀ ∧
      Ξ₀ - mleNoiseEst U₀ X₀ X₁ ∈ spectralUncertaintySet (n := Fin 2) (T := 3) ρ ∧
      (∀ k : Fin 1, (Sig k.1).PosDef) ∧
      (∀ k : Fin 1, 0 < lam k) ∧
      IsRobustDDCSFeasible 1 (Sig 0) (Sig 1) (noiseCov D) X₀ X₁
        (mleNoiseEst U₀ X₀ X₁) ρ Sig S Y lam ∧
      IsRelaxedDDCSFeasible 1 (Sig 0) (Sig 1) (noiseCov D) X₀ X₁ Ξ₀ Sig S Y ∧
      IsDataDrivenMeanFeasible 1 0 0 U₀ X₀ X₁ Ξ₀ mean v := by
  intro A B D
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
  let U₀ : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) (e (Sum.inl i)) j
  let X₀ : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) (e (Sum.inr i)) j
  have hW : Matrix.fromRows U₀ X₀ = (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix e (Equiv.refl _) := by
    ext (i | i) j <;> rfl
  have hWH : ((1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix e (Equiv.refl _))ᴴ =
      (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix (Equiv.refl _) e := by
    rw [conjTranspose_eq_transpose_of_trivial]; ext i j; simp [Matrix.one_apply, eq_comm]
  have hGram : Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀)ᴴ = 1 := by
    rw [hW, hWH, Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  have hUnit : IsUnit (Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀)ᴴ) :=
    hGram.symm ▸ isUnit_one
  have hRank : HasFullRowRankData U₀ X₀ :=
    (hasFullRowRankData_iff_rank_eq_card U₀ X₀).mpr
      ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mp hUnit)
  let Ξ₀ : Matrix (Fin 2) (Fin 3) ℝ := 0
  let X₁ : Matrix (Fin 2) (Fin 3) ℝ := A * X₀ + B * U₀ + Ξ₀
  have hCons : IsDataConsistent U₀ X₀ X₁ Ξ₀ :=
    (isDataConsistent_iff_exists_linear_model U₀ X₀ X₁ Ξ₀).mpr ⟨A, B, rfl⟩
  have hEst0 : mleNoiseEst U₀ X₀ X₁ = 0 := by
    have h0 := hCons.mul_consistencyProj_eq_mleNoiseEst
    simpa [Ξ₀] using h0.symm
  let ρ : ℝ := 1 / 2
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hΔΞ : Ξ₀ - mleNoiseEst U₀ X₀ X₁ ∈ spectralUncertaintySet (n := Fin 2) (T := 3) ρ := by
    rw [hEst0, sub_zero, ← l2UncertaintySet_eq_spectralUncertaintySet]
    exact zero_mem_l2UncertaintySet hρ_pos.le
  let S₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun j i ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) j (e (Sum.inr i))
  have hX₀S₀ : X₀ * S₀ = 1 := by
    ext i j
    simp only [X₀, S₀, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e (Sum.inr i))]
    · simp [e.injective.eq_iff]
    · intro k _ hk; simp [hk.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hS₀T_S₀ : S₀ᵀ * S₀ = 1 := by
    ext i j
    simp only [S₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e (Sum.inr i))]
    · simp [e.injective.eq_iff]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hU₀S₀ : U₀ * S₀ = 0 := by
    ext i j
    simp only [U₀, S₀, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : e (Sum.inl i) = k
    · subst hk
      have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h ↦ by cases e.injective h
      simp [hne]
    · simp [Matrix.one_apply, hk]
  have hX₁S₀ : (X₁ - mleNoiseEst U₀ X₀ X₁) * S₀ = A := by
    rw [hEst0, sub_zero]
    dsimp only [X₁, Ξ₀]
    rw [add_zero, Matrix.add_mul, Matrix.mul_assoc, hX₀S₀, Matrix.mul_one,
      Matrix.mul_assoc, hU₀S₀, Matrix.mul_zero, add_zero]
  let Sig : ℕ → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => 1
    | _ + 1 => (6 : ℝ) • 1 + noiseCov D
  let S : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ S₀
  let Y : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ S₀ * S₀ᵀ
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hSig : ∀ k : Fin 1, (Sig k.1).PosDef := by
    intro ⟨k, hk⟩; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Matrix.PosDef.one
  have hlam : ∀ k : Fin 1, 0 < lam k := fun _ ↦ zero_lt_one
  have hLMI₁ : (ddcsLMI₁ (Sig 0) S₀ (S₀ * S₀ᵀ)).PosSemidef := by
    rw [posSemidef_ddcsLMI₁_iff Matrix.PosDef.one S₀ (S₀ * S₀ᵀ), inv_one, Matrix.mul_one]
  have hRC :
      (robustDDCSLMI (Sig 1) (noiseCov D) X₁ (mleNoiseEst U₀ X₀ X₁) S₀ (Sig 0) ρ 1).PosSemidef :=
    posSemidef_doubleIntegrator_robustDDCSLMI X₁ (mleNoiseEst U₀ X₀ X₁) S₀ hS₀T_S₀ hX₁S₀
  have hRob : IsRobustDDCSFeasible 1 (Sig 0) (Sig 1) (noiseCov D) X₀ X₁
      (mleNoiseEst U₀ X₀ X₁) ρ Sig S Y lam := by
    rw [isRobustDDCSFeasible_def]
    refine ⟨rfl, sub_self _, fun ⟨k, hk⟩ ↦ ?_⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    refine ⟨zero_le_one, hLMI₁, hRC, ?_⟩
    rw [ddcsEq₁_eq_zero_iff]; exact hX₀S₀.symm
  have hRel : IsRelaxedDDCSFeasible 1 (Sig 0) (Sig 1) (noiseCov D) X₀ X₁ Ξ₀ Sig S Y :=
    hRob.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet hΔΞ
  have hMean : IsDataDrivenMeanFeasible 1 0 0 U₀ X₀ X₁ Ξ₀ (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨rfl, sub_self 0, fun _ ↦ ?_⟩; simp only [mulVec_zero, add_zero, sub_zero]
  exact ⟨U₀, X₀, X₁, Ξ₀, ρ, Sig, S, Y, lam, fun _ ↦ 0, fun _ ↦ 0,
    hρ_pos, rfl, hRank, hCons, hΔΞ, hSig, hlam, hRob, hRel, hMean⟩

/-- **Non-Degenerate Noisy Joint Intended-Domain Witness on the Double Integrator System
($T = 4 > n + m = 3$)**: on the Section 6 double integrator dynamics $(A, B, D)$, there exist
overdetermined input-state-noise data $(U_{0,T}, X_{0,T}, X_{1,T}, \Xi_{0,T})$ of length $T = 4$,
positive uncertainty radius $\rho > 0$, decision trajectories $(\Sigma, S, Y, \lambda)$, and
distinct mean boundary states $\mu_i \ne \mu_f$ jointly satisfying:
1. $0 < \rho$,
2. nonzero true disturbance $\Xi_{0,T} \ne 0$,
3. nonzero closed-form MLE estimate $\Xi_{0,T}^\star = X_{1,T} \Gamma \ne 0$,
4. nonzero estimation error $\Delta\Xi_{0,T} = \Xi_{0,T} - \Xi_{0,T}^\star \ne 0$,
5. nontrivial consistency projector $\Gamma = I_T - S^\dagger S \ne 0$,
6. exact data dynamics $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$,
7. full row rank `HasFullRowRankData U₀ X₀`,
8. model-free data consistency `IsDataConsistent U₀ X₀ X₁ Ξ₀`,
9. spectral ambiguity ball membership $\Delta\Xi_{0,T} \in \Delta(\rho)$,
10. positive definite covariances $\Sigma_k \succ 0$ and strictly positive multipliers
    $\lambda_k > 0$,
11. robust DD-CS feasibility `IsRobustDDCSFeasible`,
12. true relaxed DD-CS feasibility `IsRelaxedDDCSFeasible`,
13. actual closed-loop terminal covariance domination `actualCovTraj ... 1 ≤ Sig 1`, and
14. nontrivial data-driven mean steering $\mu_i \ne \mu_f$ and `IsDataDrivenMeanFeasible`. -/
theorem exists_doubleIntegrator_noisy_robustDDCS_witness :
    let A := doubleIntegratorA doubleIntegratorDeltaT
    let B := doubleIntegratorB doubleIntegratorDeltaT
    let D := doubleIntegratorD
    ∃ (U₀ : Matrix (Fin 1) (Fin 4) ℝ)
      (X₀ X₁ Ξ₀ : Matrix (Fin 2) (Fin 4) ℝ)
      (ρ : ℝ)
      (Sig : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (S : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ)
      (Y : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ)
      (lam : Fin 1 → ℝ)
      (mean : ℕ → Fin 2 → ℝ) (v : Fin 1 → Fin 1 → ℝ)
      (μ_i μ_f : Fin 2 → ℝ),
      0 < ρ ∧
      Ξ₀ ≠ 0 ∧
      mleNoiseEst U₀ X₀ X₁ ≠ 0 ∧
      Ξ₀ - mleNoiseEst U₀ X₀ X₁ ≠ 0 ∧
      consistencyProj U₀ X₀ ≠ 0 ∧
      X₁ = A * X₀ + B * U₀ + Ξ₀ ∧
      HasFullRowRankData U₀ X₀ ∧
      IsDataConsistent U₀ X₀ X₁ Ξ₀ ∧
      Ξ₀ - mleNoiseEst U₀ X₀ X₁ ∈ spectralUncertaintySet (n := Fin 2) (T := 4) ρ ∧
      ((∀ k : Fin 1, (Sig k.1).PosDef) ∧ (∀ k : Fin 1, 0 < lam k)) ∧
      IsRobustDDCSFeasible 1 (Sig 0) (Sig 1) (noiseCov D) X₀ X₁
        (mleNoiseEst U₀ X₀ X₁) ρ Sig S Y lam ∧
      IsRelaxedDDCSFeasible 1 (Sig 0) (Sig 1) (noiseCov D) X₀ X₁ Ξ₀ Sig S Y ∧
      actualCovTraj A B D 1 (Sig 0) (fun k ↦ U₀ * (S k * (Sig k.1)⁻¹)) 1 ≤ Sig 1 ∧
      (μ_i ≠ μ_f ∧ IsDataDrivenMeanFeasible 1 μ_i μ_f U₀ X₀ X₁ Ξ₀ mean v) := by
  intro A B D
  let U₀ : Matrix (Fin 1) (Fin 4) ℝ := !![1, 0, 0, 0]
  let X₀ : Matrix (Fin 2) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 1, 0]
  have hGram : stackedDataMatrix U₀ X₀ * (stackedDataMatrix U₀ X₀)ᴴ = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [stackedDataMatrix_def, U₀, X₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hUnit : IsUnit (Matrix.fromRows U₀ X₀ * (Matrix.fromRows U₀ X₀)ᴴ) := by
    rw [← stackedDataMatrix_def, hGram]; exact isUnit_one
  have hRank : HasFullRowRankData U₀ X₀ :=
    (hasFullRowRankData_iff_rank_eq_card U₀ X₀).mpr
      ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mp hUnit)
  have hPinv : (stackedDataMatrix U₀ X₀).pinv = (stackedDataMatrix U₀ X₀)ᴴ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hGram, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hGram, Matrix.mul_one]
    · rw [hGram]; exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_conjTranspose_mul_self _
  have hDataProj : dataProj U₀ X₀ = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0] := by
    rw [dataProj_def, hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stackedDataMatrix_def, U₀, X₀, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hConsProj : consistencyProj U₀ X₀ = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] := by
    rw [consistencyProj_def, hDataProj]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hConsProj_ne : consistencyProj U₀ X₀ ≠ 0 := by
    intro h
    have h33 := congrFun (congrFun h 3) 3
    norm_num [hConsProj] at h33
  let Ξ₀ : Matrix (Fin 2) (Fin 4) ℝ := !![1 / 4, 0, 0, 1 / 4; 0, 0, 0, 0]
  have hΞ₀_ne : Ξ₀ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [Ξ₀] at h00
  let X₁ : Matrix (Fin 2) (Fin 4) ℝ := A * X₀ + B * U₀ + Ξ₀
  have hCons : IsDataConsistent U₀ X₀ X₁ Ξ₀ :=
    (isDataConsistent_iff_exists_linear_model U₀ X₀ X₁ Ξ₀).mpr ⟨A, B, rfl⟩
  have hEst : mleNoiseEst U₀ X₀ X₁ = !![0, 0, 0, 1 / 4; 0, 0, 0, 0] := by
    rw [← hCons.mul_consistencyProj_eq_mleNoiseEst, hConsProj]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Ξ₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hEst_ne : mleNoiseEst U₀ X₀ X₁ ≠ 0 := by
    intro h
    have h03 := congrFun (congrFun h 0) 3
    norm_num [hEst] at h03
  have hErr : Ξ₀ - mleNoiseEst U₀ X₀ X₁ = !![1 / 4, 0, 0, 0; 0, 0, 0, 0] := by
    rw [hEst]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Ξ₀]
  have hErr_ne : Ξ₀ - mleNoiseEst U₀ X₀ X₁ ≠ 0 := by
    intro h
    rw [hErr] at h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  let ρ : ℝ := 1 / 2
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hΔΞ : Ξ₀ - mleNoiseEst U₀ X₀ X₁ ∈ spectralUncertaintySet (n := Fin 2) (T := 4) ρ := by
    refine frobeniusUncertaintySet_subset_spectralUncertaintySet ρ ?_
    rw [frobeniusUncertaintySet_def]
    open scoped Matrix.Norms.Frobenius in
    have hsq : ‖Ξ₀ - mleNoiseEst U₀ X₀ X₁‖ ^ 2 =
        ((Ξ₀ - mleNoiseEst U₀ X₀ X₁)ᵀ * (Ξ₀ - mleNoiseEst U₀ X₀ X₁)).trace :=
      (frobenius_norm_sq_eq_trace_eq_vec_dotProduct _).1
    have htr : ((Ξ₀ - mleNoiseEst U₀ X₀ X₁)ᵀ * (Ξ₀ - mleNoiseEst U₀ X₀ X₁)).trace = 1 / 16 := by
      rw [hErr]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, Fin.sum_univ_two]
      norm_num
    change ‖Ξ₀ - mleNoiseEst U₀ X₀ X₁‖ ≤ ρ
    refine (sq_le_sq₀ (norm_nonneg _) hρ_pos.le).mp ?_
    rw [hsq, htr]
    norm_num [ρ]
  let S₀ : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 1, 0; 0, 1; 0, 0]
  have hX₀S₀ : X₀ * S₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X₀, S₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hU₀S₀ : U₀ * S₀ = 0 := by
    ext i j
    fin_cases i; fin_cases j <;> norm_num [U₀, S₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hS₀T_S₀ : S₀ᵀ * S₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hΞ₀S₀ : Ξ₀ * S₀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Ξ₀, S₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hEstS₀ : mleNoiseEst U₀ X₀ X₁ * S₀ = 0 := by
    rw [hEst]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hX₁S₀ : (X₁ - mleNoiseEst U₀ X₀ X₁) * S₀ = A := by
    dsimp only [X₁]
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, hX₀S₀, Matrix.mul_one,
      Matrix.mul_assoc, hU₀S₀, Matrix.mul_zero, add_zero, hΞ₀S₀, add_zero, hEstS₀, sub_zero]
  let Sig : ℕ → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => 1
    | _ + 1 => (6 : ℝ) • 1 + noiseCov D
  let S : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ S₀
  let Y : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ S₀ * S₀ᵀ
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hSig : ∀ k : Fin 1, (Sig k.1).PosDef := by
    intro ⟨k, hk⟩; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Matrix.PosDef.one
  have hlam : ∀ k : Fin 1, 0 < lam k := fun _ ↦ zero_lt_one
  have hLMI₁ : (ddcsLMI₁ (Sig 0) S₀ (S₀ * S₀ᵀ)).PosSemidef := by
    rw [posSemidef_ddcsLMI₁_iff Matrix.PosDef.one S₀ (S₀ * S₀ᵀ), inv_one, Matrix.mul_one]
  have hRC :
      (robustDDCSLMI (Sig 1) (noiseCov D) X₁ (mleNoiseEst U₀ X₀ X₁) S₀ (Sig 0) ρ 1).PosSemidef :=
    posSemidef_doubleIntegrator_robustDDCSLMI X₁ (mleNoiseEst U₀ X₀ X₁) S₀ hS₀T_S₀ hX₁S₀
  have hRob : IsRobustDDCSFeasible 1 (Sig 0) (Sig 1) (noiseCov D) X₀ X₁
      (mleNoiseEst U₀ X₀ X₁) ρ Sig S Y lam := by
    rw [isRobustDDCSFeasible_def]
    refine ⟨rfl, sub_self _, fun ⟨k, hk⟩ ↦ ?_⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    refine ⟨zero_le_one, hLMI₁, hRC, ?_⟩
    rw [ddcsEq₁_eq_zero_iff]; exact hX₀S₀.symm
  have hRel : IsRelaxedDDCSFeasible 1 (Sig 0) (Sig 1) (noiseCov D) X₀ X₁ Ξ₀ Sig S Y :=
    hRob.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet hΔΞ
  have hActual :
      actualCovTraj A B D 1 (Sig 0) (fun k ↦ U₀ * (S k * (Sig k.1)⁻¹)) 1 ≤ Sig 1 :=
    hRel.actualCovTraj_terminal_le rfl hSig
  let μ_i : Fin 2 → ℝ := ![0, 0]
  let μ_f : Fin 2 → ℝ := ![0, 1]
  have hμ_ne : μ_i ≠ μ_f := by
    intro h
    have h1 := congrFun h 1
    norm_num [μ_i, μ_f] at h1
  let mean : ℕ → Fin 2 → ℝ
    | 0 => μ_i
    | _ + 1 => μ_f
  let v : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![1]
  have hMean : IsDataDrivenMeanFeasible 1 μ_i μ_f U₀ X₀ X₁ Ξ₀ mean v := by
    rw [hRank.isDataDrivenMeanFeasible_iff A B X₁ Ξ₀ rfl, isMeanSteeringFeasible_iff,
      isMeanTrajectory_iff, isMeanBoundary_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, rfl, rfl⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    ext i
    fin_cases i <;>
      norm_num [mean, μ_i, μ_f, v, meanNext_def, A, B, doubleIntegratorA_def, doubleIntegratorB_def,
        doubleIntegratorDeltaT_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨U₀, X₀, X₁, Ξ₀, ρ, Sig, S, Y, lam, mean, v, μ_i, μ_f,
    hρ_pos, hΞ₀_ne, hEst_ne, hErr_ne, hConsProj_ne, rfl, hRank, hCons, hΔΞ,
    ⟨hSig, hlam⟩, hRob, hRel, hActual, ⟨hμ_ne, hMean⟩⟩

end DoubleIntegratorBenchmark

end Papers.arxiv_2312_05833

end
