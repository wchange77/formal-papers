module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02777.DatasetDefs
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
public import Mathlib.Analysis.Matrix.Order

/-!
# Direct Data-Driven Covariance Steering and Relaxation Certificates (`arXiv:2408.02777`)

This module formalizes Section 3.2 and Appendix A of Joshua Pilipovsky and Panagiotis Tsiotras,
*"DUST: A Framework for Data-Driven Density Steering"* (`arXiv:2408.02777v1`,
`main_revision_v2.tex`):

1. **Direct WFL feedback gain parameterization** (`Section 3.2`,
   `eq:WFL_gains`–`eq:covCost_Svars`): the behavioral parameterization
   `[K; I_n] = [U_{0,T}; X_{0,T}] G`, existence under persistency of excitation `D.HasPEData`,
   data-driven covariance dynamics and stage costs in `G` variables and in linearized
   `S = G Σ` variables.
2. **Convex SDP relaxation and Schur complement equivalences** (`eq:convexProblem`–
   `eq:convex_program_LMI_2`, `eq:cov_relaxation_A`): relaxed covariance cost `relaxedCovCost`,
   linear matrix inequalities `covRelaxationLMI1` and `covRelaxationLMI2`, feasibility predicate
   `IsRelaxedDDCSFeasible`, and exact Schur complement characterizations via
   `Matrix.PosDef.fromBlocks₁₁` and `Matrix.PosDef.fromBlocks₂₂`.
3. **Covariance certificates** (`Appendix A`):
   - `induction_lemma` (`lem:induction_lemma`) via congruence monotonicity of
     `monotoneAffineCongruence`,
   - `posDef_sum_mul_transpose_iff_rank_eq` (`fact:gram_factorization_PD`) for block Gram
     matrices,
   - `posDef_covTrajectory_of_conds` (`lem:always_PD_cov`) covering all three
     positive-definiteness conditions via the closed-loop state-transition matrix
     `closedLoopSTM`,
   - `covTrajectory_le_of_isRelaxedDDCSFeasible` (`thm:cov_certificates`) and the relaxed cost
     certificate `relaxedCovCost_certificate`.

## Main declarations

- `Papers.arxiv_2408_02777.IsGainDataParam`,
  `Papers.arxiv_2408_02777.isGainDataParam_iff_mul`,
  `Papers.arxiv_2408_02777.exists_isGainDataParam_of_hasPEData`,
  `Papers.arxiv_2408_02777.IsGainDataParam.covStep_eq_Gvars`,
  `Papers.arxiv_2408_02777.IsGainDataParam.covStageCost_eq_Gvars`,
  `Papers.arxiv_2408_02777.IsGainDataParam.covStep_eq_Svars`,
  `Papers.arxiv_2408_02777.IsGainDataParam.covStageCost_eq_Svars`.
- `Papers.arxiv_2408_02777.relaxedCovStageCost`,
  `Papers.arxiv_2408_02777.relaxedCovCost`,
  `Papers.arxiv_2408_02777.covRelaxationLMI1`,
  `Papers.arxiv_2408_02777.covRelaxationLMI2`,
  `Papers.arxiv_2408_02777.IsRelaxedDDCSFeasible`,
  `Papers.arxiv_2408_02777.posSemidef_covRelaxationLMI1_iff`,
  `Papers.arxiv_2408_02777.posSemidef_covRelaxationLMI2_iff`.
- `Papers.arxiv_2408_02777.monotoneAffineCongruence`,
  `Papers.arxiv_2408_02777.monotoneAffineCongruence_mono`,
  `Papers.arxiv_2408_02777.induction_lemma`.
- `Papers.arxiv_2408_02777.gramBlockMatrix`,
  `Papers.arxiv_2408_02777.posDef_sum_mul_transpose_iff_rank_eq`.
- `Papers.arxiv_2408_02777.closedLoopSTM`,
  `Papers.arxiv_2408_02777.covTrajectory_eq_stm_sum`,
  `Papers.arxiv_2408_02777.gramCovMatrix`,
  `Papers.arxiv_2408_02777.posDef_covTrajectory_of_conds`,
  `Papers.arxiv_2408_02777.lem_always_PD_cov_literal_counterexample`.
- `Papers.arxiv_2408_02777.covTrajectory_le_of_isRelaxedDDCSFeasible`,
  `Papers.arxiv_2408_02777.covTrajectory_horizon_le_of_isRelaxedDDCSFeasible`,
  `Papers.arxiv_2408_02777.relaxedCovCost_certificate`.

## Formalization Notes

- **Index range in `lem:always_PD_cov` condition `(ii)` (`main_revision_v2.tex`, line 2231)**:
  the literal text writes `$A_k$ is non-singular for all $k \in \llbracket N \rrbracket$`
  (`1 ≤ k ≤ N`), omitting `k = 0`; `lem_always_PD_cov_literal_counterexample` refutes that
  literal range on `Fin 2` (`N = 1`, `K 0 = 0`, `K 1 = 1`), while
  `posDef_covTrajectory_of_isUnit_closedLoop` and `posDef_covTrajectory_of_conds` establish the
  intended `k < N` (`0 ≤ k ≤ N - 1`) condition.
-/

@[expose] public section

namespace Papers.arxiv_2408_02777

open Matrix
open scoped MatrixOrder

/-! ### 1. Direct WFL Feedback Parameterization and `G`/`S` Substitutions -/

section GainParam

variable {n m T : ℕ}

/-- Data-based parameterization of a state-feedback gain `K` by a matrix `G`:
`[K; I_n] = \mathcal{S} G = [U_{0,T}; X_{0,T}] G`. -/
def IsGainDataParam (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin T) (Fin n) ℝ) : Prop :=
  Matrix.fromRows K (1 : Matrix (Fin n) (Fin n) ℝ) = D.Smat * G

/-- Definitional equivalence for `IsGainDataParam`. -/
theorem isGainDataParam_def (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin T) (Fin n) ℝ) :
    IsGainDataParam D K G ↔ Matrix.fromRows K (1 : Matrix (Fin n) (Fin n) ℝ) = D.Smat * G :=
  Iff.rfl

@[simp, grind =]
lemma isGainDataParam_iff {D : TrajectoryDataset n m T} {K : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin T) (Fin n) ℝ} :
    IsGainDataParam D K G ↔ Matrix.fromRows K (1 : Matrix (Fin n) (Fin n) ℝ) = D.Smat * G :=
  Iff.rfl

/-- Block-row splitting equivalence for the gain parameterization:
`IsGainDataParam D K G` holds if and only if `K = D.U0T * G` and `1 = D.X0T * G`. -/
theorem isGainDataParam_iff_mul (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin T) (Fin n) ℝ) :
    IsGainDataParam D K G ↔
      K = D.U0T * G ∧ (1 : Matrix (Fin n) (Fin n) ℝ) = D.X0T * G := by
  rw [isGainDataParam_iff, TrajectoryDataset.Smat_def, Matrix.fromRows_mul]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      exact congrArg (fun M ↦ M (Sum.inl i) j) h
    · ext i j
      exact congrArg (fun M ↦ M (Sum.inr i) j) h
  · rintro ⟨hK, h1⟩
    rw [hK, h1]

/-- Extracting `K = U_{0,T} G` from `IsGainDataParam D K G`. -/
theorem IsGainDataParam.eq_U0T_mul {D : TrajectoryDataset n m T}
    {K : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin T) (Fin n) ℝ}
    (hG : IsGainDataParam D K G) : K = D.U0T * G :=
  ((isGainDataParam_iff_mul D K G).mp hG).1

/-- Extracting `I_n = X_{0,T} G` from `IsGainDataParam D K G`. -/
theorem IsGainDataParam.one_eq_X0T_mul {D : TrajectoryDataset n m T}
    {K : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin T) (Fin n) ℝ}
    (hG : IsGainDataParam D K G) : (1 : Matrix (Fin n) (Fin n) ℝ) = D.X0T * G :=
  ((isGainDataParam_iff_mul D K G).mp hG).2

/-- Extracting `X_{0,T} G = I_n` from `IsGainDataParam D K G`. -/
theorem IsGainDataParam.X0T_mul_eq_one {D : TrajectoryDataset n m T}
    {K : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin T) (Fin n) ℝ}
    (hG : IsGainDataParam D K G) : D.X0T * G = 1 :=
  hG.one_eq_X0T_mul.symm

/-- Under persistency of excitation `D.HasPEData`, choosing `G = \mathcal{S}^\dagger [K; I_n]`
satisfies `IsGainDataParam D K G`. -/
theorem isGainDataParam_pinv_mul_of_hasPEData {D : TrajectoryDataset n m T}
    (hPE : D.HasPEData) (K : Matrix (Fin m) (Fin n) ℝ) :
    IsGainDataParam D K (D.Smat.pinv * Matrix.fromRows K (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [isGainDataParam_iff, ← Matrix.mul_assoc, hPE.Smat_mul_pinv, Matrix.one_mul]

/-- Under persistency of excitation `D.HasPEData`, every feedback gain `K` admits a data-based
parameterization `G` with `IsGainDataParam D K G`. -/
theorem exists_isGainDataParam_of_hasPEData {D : TrajectoryDataset n m T}
    (hPE : D.HasPEData) (K : Matrix (Fin m) (Fin n) ℝ) :
    ∃ G : Matrix (Fin T) (Fin n) ℝ, IsGainDataParam D K G :=
  ⟨_, isGainDataParam_pinv_mul_of_hasPEData hPE K⟩

/-- Under `D.IsRealizationOf A B` and `IsGainDataParam D K G`, the closed-loop state matrix
satisfies `(X_{1,T} - \Xi_{0,T}) G = A + B K`. -/
theorem IsGainDataParam.X1T_sub_Ξ0T_mul_eq_closedLoopMatrix {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin T) (Fin n) ℝ}
    (hR : D.IsRealizationOf A B) (hG : IsGainDataParam D K G) :
    (D.X1T - D.Ξ0T) * G = closedLoopMatrix A B K := by
  rw [hR.X1T_sub_Ξ0T_eq, Matrix.mul_assoc, ← isGainDataParam_iff.mp hG,
    Matrix.fromCols_mul_fromRows, Matrix.mul_one, add_comm, closedLoopMatrix_def]

/-- Data-driven covariance step in `G` variables:
`\Sigma_{k+1} = (X_{1,T} - \Xi_{0,T}) G \Sigma_k G^\top (X_{1,T} - \Xi_{0,T})^\top + \Sigma_\xi`.
-/
theorem IsGainDataParam.covStep_eq_Gvars {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (Pξ Pk : Matrix (Fin n) (Fin n) ℝ) {K : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin T) (Fin n) ℝ}
    (hR : D.IsRealizationOf A B) (hG : IsGainDataParam D K G) :
    covStep A B Pξ K Pk =
      (D.X1T - D.Ξ0T) * G * Pk * Gᵀ * (D.X1T - D.Ξ0T)ᵀ + Pξ := by
  have hcl : A + B * K = (D.X1T - D.Ξ0T) * G := by
    rw [← closedLoopMatrix_def, hG.X1T_sub_Ξ0T_mul_eq_closedLoopMatrix hR]
  rw [covStep_def, hcl, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Data-driven covariance stage cost in `G` variables:
`J_{\Sigma,k} = \mathrm{tr}(Q \Sigma_k) +
\mathrm{tr}(R U_{0,T} G \Sigma_k G^\top U_{0,T}^\top)`. -/
theorem IsGainDataParam.covStageCost_eq_Gvars {D : TrajectoryDataset n m T}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) {K : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin T) (Fin n) ℝ} (hG : IsGainDataParam D K G) :
    covStageCost Q R Pk K =
      (Q * Pk).trace + (R * D.U0T * G * Pk * Gᵀ * D.U0Tᵀ).trace := by
  rw [covStageCost_def, hG.eq_U0T_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Under `IsGainDataParam D K G` and `S = G \Sigma_k`, the consistency constraint
`\Sigma_k = X_{0,T} S` holds. -/
theorem IsGainDataParam.P_eq_X0T_mul_of_eq {D : TrajectoryDataset n m T}
    {K : Matrix (Fin m) (Fin n) ℝ} {G S : Matrix (Fin T) (Fin n) ℝ}
    {Pk : Matrix (Fin n) (Fin n) ℝ} (hG : IsGainDataParam D K G) (hS : S = G * Pk) :
    Pk = D.X0T * S := by
  rw [hS, ← Matrix.mul_assoc, hG.X0T_mul_eq_one, Matrix.one_mul]

/-- If `Pk` is positive definite and `S = G * Pk`, then `G = S * Pk⁻¹`. -/
theorem eq_mul_inv_of_eq_mul_of_posDef {G S : Matrix (Fin T) (Fin n) ℝ}
    {Pk : Matrix (Fin n) (Fin n) ℝ} (hPk : Pk.PosDef) (hS : S = G * Pk) :
    G = S * Pk⁻¹ := by
  classical
  let _ : Invertible Pk := hPk.isUnit.invertible
  rw [hS, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

/-- Conversely, if `Pk` is positive definite and `Pk = X_{0,T} S`, then
`K = U_{0,T} (S \Sigma_k^{-1})` and `G = S \Sigma_k^{-1}` satisfy `IsGainDataParam D K G`. -/
theorem isGainDataParam_of_P_eq_X0T_mul {D : TrajectoryDataset n m T}
    {Pk : Matrix (Fin n) (Fin n) ℝ} (hPk : Pk.PosDef) {S : Matrix (Fin T) (Fin n) ℝ}
    (hX0 : Pk = D.X0T * S) :
    IsGainDataParam D (D.U0T * (S * Pk⁻¹)) (S * Pk⁻¹) := by
  classical
  let _ : Invertible Pk := hPk.isUnit.invertible
  rw [isGainDataParam_iff_mul]
  refine ⟨rfl, ?_⟩
  rw [← Matrix.mul_assoc, ← hX0, Matrix.mul_inv_of_invertible]

/-- Linearized `S`-variable covariance dynamics: with `S = G \Sigma_k` and `\Sigma_k \succ 0`,
`covStep A B Pξ K Pk = (X_{1,T} - \Xi_{0,T}) S \Sigma_k^{-1} S^\top (X_{1,T} - \Xi_{0,T})^\top
+ \Sigma_\xi`. -/
theorem IsGainDataParam.covStep_eq_Svars {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (Pξ : Matrix (Fin n) (Fin n) ℝ) {Pk : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {G S : Matrix (Fin T) (Fin n) ℝ}
    (hR : D.IsRealizationOf A B) (hG : IsGainDataParam D K G)
    (hPk : Pk.PosDef) (hS : S = G * Pk) :
    covStep A B Pξ K Pk =
      (D.X1T - D.Ξ0T) * S * Pk⁻¹ * Sᵀ * (D.X1T - D.Ξ0T)ᵀ + Pξ := by
  classical
  let _ : Invertible Pk := hPk.isUnit.invertible
  have hGeq : G = S * Pk⁻¹ := eq_mul_inv_of_eq_mul_of_posDef hPk hS
  have hPinvT : (Pk⁻¹)ᵀ = Pk⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPk.inv.isHermitian.eq
  rw [hG.covStep_eq_Gvars Pξ Pk hR, hGeq, Matrix.transpose_mul, hPinvT]
  have hmid : S * Pk⁻¹ * Pk * (Pk⁻¹ * Sᵀ) = S * Pk⁻¹ * Sᵀ := by
    rw [Matrix.mul_assoc S Pk⁻¹ Pk, Matrix.inv_mul_of_invertible, Matrix.mul_one,
      Matrix.mul_assoc]
  calc
    (D.X1T - D.Ξ0T) * (S * Pk⁻¹) * Pk * (Pk⁻¹ * Sᵀ) * (D.X1T - D.Ξ0T)ᵀ + Pξ
      = (D.X1T - D.Ξ0T) * (S * Pk⁻¹ * Pk * (Pk⁻¹ * Sᵀ)) * (D.X1T - D.Ξ0T)ᵀ + Pξ := by
          simp only [Matrix.mul_assoc]
    _ = (D.X1T - D.Ξ0T) * S * Pk⁻¹ * Sᵀ * (D.X1T - D.Ξ0T)ᵀ + Pξ := by
          rw [hmid]
          simp only [Matrix.mul_assoc]

/-- Linearized `S`-variable covariance stage cost: with `S = G \Sigma_k` and `\Sigma_k \succ 0`,
`covStageCost Q R Pk K = \mathrm{tr}(Q \Sigma_k) +
\mathrm{tr}(R U_{0,T} S \Sigma_k^{-1} S^\top U_{0,T}^\top)`. -/
theorem IsGainDataParam.covStageCost_eq_Svars {D : TrajectoryDataset n m T}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    {Pk : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {G S : Matrix (Fin T) (Fin n) ℝ} (hG : IsGainDataParam D K G)
    (hPk : Pk.PosDef) (hS : S = G * Pk) :
    covStageCost Q R Pk K =
      (Q * Pk).trace + (R * D.U0T * S * Pk⁻¹ * Sᵀ * D.U0Tᵀ).trace := by
  classical
  let _ : Invertible Pk := hPk.isUnit.invertible
  have hGeq : G = S * Pk⁻¹ := eq_mul_inv_of_eq_mul_of_posDef hPk hS
  have hPinvT : (Pk⁻¹)ᵀ = Pk⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPk.inv.isHermitian.eq
  rw [hG.covStageCost_eq_Gvars Q R Pk, hGeq, Matrix.transpose_mul, hPinvT]
  have hmid : S * Pk⁻¹ * Pk * (Pk⁻¹ * Sᵀ) = S * Pk⁻¹ * Sᵀ := by
    rw [Matrix.mul_assoc S Pk⁻¹ Pk, Matrix.inv_mul_of_invertible, Matrix.mul_one,
      Matrix.mul_assoc]
  have hprod :
      R * D.U0T * (S * Pk⁻¹) * Pk * (Pk⁻¹ * Sᵀ) * D.U0Tᵀ =
        R * D.U0T * S * Pk⁻¹ * Sᵀ * D.U0Tᵀ := by
    calc
      R * D.U0T * (S * Pk⁻¹) * Pk * (Pk⁻¹ * Sᵀ) * D.U0Tᵀ
        = R * D.U0T * (S * Pk⁻¹ * Pk * (Pk⁻¹ * Sᵀ)) * D.U0Tᵀ := by
            simp only [Matrix.mul_assoc]
      _ = R * D.U0T * S * Pk⁻¹ * Sᵀ * D.U0Tᵀ := by
            rw [hmid]
            simp only [Matrix.mul_assoc]
  rw [hprod]

end GainParam

/-! ### 2. Convex SDP Relaxation and Schur Complement Equivalences -/

section ConvexRelaxation

variable {n m T : ℕ}

/-- Relaxed single-stage covariance cost
`\mathrm{tr}(Q \Sigma_k) + \mathrm{tr}(R U_{0,T} Y_k U_{0,T}^\top)`. -/
def relaxedCovStageCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (U0T : Matrix (Fin m) (Fin T) ℝ) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  (Q * Pk).trace + (R * U0T * Y * U0Tᵀ).trace

/-- Definitional expansion of `relaxedCovStageCost`. -/
theorem relaxedCovStageCost_def (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (U0T : Matrix (Fin m) (Fin T) ℝ) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin T) (Fin T) ℝ) :
    relaxedCovStageCost Q R U0T Pk Y = (Q * Pk).trace + (R * U0T * Y * U0Tᵀ).trace := rfl

/-- Equivalent trace cyclic form
`\mathrm{tr}(Q \Sigma_k) + \mathrm{tr}((U_{0,T}^\top R U_{0,T}) Y)` appearing in Appendix A of
the relaxed covariance steering problem. -/
theorem relaxedCovStageCost_eq_trace_tildeR (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (U0T : Matrix (Fin m) (Fin T) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin T) (Fin T) ℝ) :
    relaxedCovStageCost Q R U0T Pk Y =
      (Q * Pk).trace + (U0Tᵀ * R * U0T * Y).trace := by
  rw [relaxedCovStageCost_def]
  congr 1
  rw [Matrix.trace_mul_comm (R * U0T * Y) U0Tᵀ]
  simp only [Matrix.mul_assoc]

/-- Finite-horizon relaxed covariance objective `\bar{J}_\Sigma`. -/
def relaxedCovCost (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (U0T : Matrix (Fin m) (Fin T) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, relaxedCovStageCost (Q k) (R k) U0T (Pseq k) (Y k)

/-- Definitional expansion of `relaxedCovCost`. -/
theorem relaxedCovCost_def (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (U0T : Matrix (Fin m) (Fin T) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    relaxedCovCost N Q R U0T Pseq Y =
      ∑ k ∈ Finset.range N, relaxedCovStageCost (Q k) (R k) U0T (Pseq k) (Y k) := rfl

@[simp, grind =]
lemma relaxedCovCost_zero (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (U0T : Matrix (Fin m) (Fin T) ℝ) (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    relaxedCovCost 0 Q R U0T Pseq Y = 0 := by
  simp [relaxedCovCost]

lemma relaxedCovCost_succ (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (U0T : Matrix (Fin m) (Fin T) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    relaxedCovCost (N + 1) Q R U0T Pseq Y =
      relaxedCovCost N Q R U0T Pseq Y +
        relaxedCovStageCost (Q N) (R N) U0T (Pseq N) (Y N) :=
  Finset.sum_range_succ _ N

/-- First LMI block matrix `\mathcal{M}_k = [\Sigma_k, S_k^\top; S_k, Y_k]` in the relaxed
covariance steering SDP. -/
def covRelaxationLMI1 (Pk : Matrix (Fin n) (Fin n) ℝ) (Sk : Matrix (Fin T) (Fin n) ℝ)
    (Yk : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ :=
  Matrix.fromBlocks Pk Skᵀ Sk Yk

/-- Definitional expansion of `covRelaxationLMI1`. -/
theorem covRelaxationLMI1_def (Pk : Matrix (Fin n) (Fin n) ℝ) (Sk : Matrix (Fin T) (Fin n) ℝ)
    (Yk : Matrix (Fin T) (Fin T) ℝ) :
    covRelaxationLMI1 Pk Sk Yk = Matrix.fromBlocks Pk Skᵀ Sk Yk := rfl

/-- Second LMI block matrix
`\mathcal{N}_k = [\Sigma_{k+1} - \Sigma_\xi, X S_k; S_k^\top X^\top, \Sigma_k]` in the relaxed
covariance steering SDP. -/
def covRelaxationLMI2 (X : Matrix (Fin n) (Fin T) ℝ) (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ)
    (Sk : Matrix (Fin T) (Fin n) ℝ) (Pk : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Pnext - Pξ) (X * Sk) (Skᵀ * Xᵀ) Pk

/-- Definitional expansion of `covRelaxationLMI2`. -/
theorem covRelaxationLMI2_def (X : Matrix (Fin n) (Fin T) ℝ)
    (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ) (Sk : Matrix (Fin T) (Fin n) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) :
    covRelaxationLMI2 X Pξ Pnext Sk Pk =
      Matrix.fromBlocks (Pnext - Pξ) (X * Sk) (Skᵀ * Xᵀ) Pk := rfl

/-- Feasibility predicate for the relaxed direct data-driven covariance steering SDP. -/
def IsRelaxedDDCSFeasible (D : TrajectoryDataset n m T) (N : ℕ)
    (Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ)
    (Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ) : Prop :=
  (∀ k < N,
    (Pseq k).PosSemidef ∧
    (Yseq k).PosSemidef ∧
    (covRelaxationLMI1 (Pseq k) (Sseq k) (Yseq k)).PosSemidef ∧
    (covRelaxationLMI2 (D.X1T - D.Ξ0T) Pξ (Pseq (k + 1)) (Sseq k) (Pseq k)).PosSemidef ∧
    Pseq k = D.X0T * Sseq k) ∧
    Pseq 0 = Pi ∧ Pseq N = Pf

/-- Definitional equivalence for `IsRelaxedDDCSFeasible`. -/
theorem isRelaxedDDCSFeasible_def (D : TrajectoryDataset n m T) (N : ℕ)
    (Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ)
    (Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq ↔
      (∀ k < N,
        (Pseq k).PosSemidef ∧
        (Yseq k).PosSemidef ∧
        (covRelaxationLMI1 (Pseq k) (Sseq k) (Yseq k)).PosSemidef ∧
        (covRelaxationLMI2 (D.X1T - D.Ξ0T) Pξ (Pseq (k + 1)) (Sseq k) (Pseq k)).PosSemidef ∧
        Pseq k = D.X0T * Sseq k) ∧
        Pseq 0 = Pi ∧ Pseq N = Pf :=
  Iff.rfl

@[simp, grind =]
lemma isRelaxedDDCSFeasible_iff {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ} :
    IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq ↔
      (∀ k < N,
        (Pseq k).PosSemidef ∧
        (Yseq k).PosSemidef ∧
        (covRelaxationLMI1 (Pseq k) (Sseq k) (Yseq k)).PosSemidef ∧
        (covRelaxationLMI2 (D.X1T - D.Ξ0T) Pξ (Pseq (k + 1)) (Sseq k) (Pseq k)).PosSemidef ∧
        Pseq k = D.X0T * Sseq k) ∧
        Pseq 0 = Pi ∧ Pseq N = Pf :=
  Iff.rfl

/-- Schur complement equivalence for the first LMI: for positive definite `\Sigma_k`,
`[\Sigma_k, S_k^\top; S_k, Y_k] \succeq 0` iff `S_k \Sigma_k^{-1} S_k^\top \preceq Y_k`. -/
theorem posSemidef_covRelaxationLMI1_iff {Pk : Matrix (Fin n) (Fin n) ℝ} (hPk : Pk.PosDef)
    (Sk : Matrix (Fin T) (Fin n) ℝ) (Yk : Matrix (Fin T) (Fin T) ℝ) :
    (covRelaxationLMI1 Pk Sk Yk).PosSemidef ↔ Sk * Pk⁻¹ * Skᵀ ≤ Yk := by
  classical
  let _ : Invertible Pk := hPk.isUnit.invertible
  have hLMI : covRelaxationLMI1 Pk Sk Yk = Matrix.fromBlocks Pk Skᵀ (Skᵀ)ᴴ Yk := by
    simp [covRelaxationLMI1_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hLMI, hPk.fromBlocks₁₁ Skᵀ Yk, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.le_iff]

/-- Identification of the first LMI condition with `Matrix.quadOverLin` from
`PaperLib.Analysis.Matrix.Loewner.Basic`. -/
theorem posSemidef_covRelaxationLMI1_iff_quadOverLin {Pk : Matrix (Fin n) (Fin n) ℝ}
    (hPk : Pk.PosDef) (Sk : Matrix (Fin T) (Fin n) ℝ) (Yk : Matrix (Fin T) (Fin T) ℝ) :
    (covRelaxationLMI1 Pk Sk Yk).PosSemidef ↔ Matrix.quadOverLin Skᵀ Pk ≤ Yk := by
  have hq : Matrix.quadOverLin Skᵀ Pk = Sk * Pk⁻¹ * Skᵀ := by
    simp [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hq, posSemidef_covRelaxationLMI1_iff hPk Sk Yk]

/-- Schur complement equivalence for the second LMI: for positive definite `\Sigma_k`,
`[\Sigma_{k+1} - \Sigma_\xi, X S_k; S_k^\top X^\top, \Sigma_k] \succeq 0` if and only if
`(X S_k) \Sigma_k^{-1} (X S_k)^\top + \Sigma_\xi \preceq \Sigma_{k+1}`. -/
theorem posSemidef_covRelaxationLMI2_iff (X : Matrix (Fin n) (Fin T) ℝ)
    (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ) (Sk : Matrix (Fin T) (Fin n) ℝ)
    {Pk : Matrix (Fin n) (Fin n) ℝ} (hPk : Pk.PosDef) :
    (covRelaxationLMI2 X Pξ Pnext Sk Pk).PosSemidef ↔
      (X * Sk) * Pk⁻¹ * (X * Sk)ᵀ + Pξ ≤ Pnext := by
  classical
  let _ : Invertible Pk := hPk.isUnit.invertible
  have hLMI :
      covRelaxationLMI2 X Pξ Pnext Sk Pk =
        Matrix.fromBlocks (Pnext - Pξ) (X * Sk) (X * Sk)ᴴ Pk := by
    simp [covRelaxationLMI2_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul]
  rw [hLMI, hPk.fromBlocks₂₂ (Pnext - Pξ) (X * Sk),
    Matrix.conjTranspose_eq_transpose_of_trivial, sub_sub, add_comm Pξ, Matrix.le_iff]

end ConvexRelaxation

/-! ### 3. Appendix A: Covariance Certificates -/

section AppendixA

/-- Monotone affine-congruence operator `\mathcal{T}_k(X) = A_k X A_k^\top + \Sigma_\xi`. -/
def monotoneAffineCongruence {n : ℕ} (Ak Pξ X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Ak * X * Akᵀ + Pξ

/-- Definitional expansion of `monotoneAffineCongruence`. -/
theorem monotoneAffineCongruence_def {n : ℕ} (Ak Pξ X : Matrix (Fin n) (Fin n) ℝ) :
    monotoneAffineCongruence Ak Pξ X = Ak * X * Akᵀ + Pξ := rfl

@[simp, grind =]
lemma monotoneAffineCongruence_apply {n : ℕ} (Ak Pξ X : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    monotoneAffineCongruence Ak Pξ X i j = (Ak * X * Akᵀ) i j + Pξ i j := rfl

/-- `covStep A B Pξ K X` is `monotoneAffineCongruence (closedLoopMatrix A B K) Pξ X`. -/
theorem covStep_eq_monotoneAffineCongruence {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    covStep A B Pξ K X = monotoneAffineCongruence (closedLoopMatrix A B K) Pξ X := rfl

/-- Congruence monotonicity of `\mathcal{T}_k`: if `X₁ \preceq X₂`, then
`A_k X₁ A_k^\top + \Sigma_\xi \preceq A_k X₂ A_k^\top + \Sigma_\xi`. -/
theorem monotoneAffineCongruence_mono {n : ℕ} (Ak Pξ : Matrix (Fin n) (Fin n) ℝ)
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℝ} (hX : X₁ ≤ X₂) :
    monotoneAffineCongruence Ak Pξ X₁ ≤ monotoneAffineCongruence Ak Pξ X₂ := by
  rw [Matrix.le_iff] at hX ⊢
  have hdiff :
      monotoneAffineCongruence Ak Pξ X₂ - monotoneAffineCongruence Ak Pξ X₁ =
        Ak * (X₂ - X₁) * Akᴴ := by
    simp only [monotoneAffineCongruence_def, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [add_sub_add_right_eq_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact hX.mul_mul_conjTranspose_same Ak

/-- Induction lemma (`lem:induction_lemma`): if `P_0 = \Sigma_0`,
`P_{k+1} = \mathcal{T}_k(P_k)`, and `\mathcal{T}_k(\Sigma_k) \preceq \Sigma_{k+1}` for all
`k < N`, then `P_k \preceq \Sigma_k` for all `k ≤ N`. -/
theorem induction_lemma {n : ℕ} (N : ℕ)
    (Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (P Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (h0 : P 0 = Pseq 0)
    (hP : ∀ k < N, P (k + 1) = monotoneAffineCongruence (Aseq k) Pξ (P k))
    (hPseq : ∀ k < N, monotoneAffineCongruence (Aseq k) Pξ (Pseq k) ≤ Pseq (k + 1)) :
    ∀ k ≤ N, P k ≤ Pseq k := by
  intro k hk
  induction k with
  | zero => rw [h0]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    rw [hP k hkN]
    exact (monotoneAffineCongruence_mono (Aseq k) Pξ (ih hkN.le)).trans (hPseq k hkN)

/-- Horizontal block concatenation `G = [M_1 \ M_2 \ \cdots \ M_r]` of matrices
`M_j \in \mathbb{R}^{n \times p_j}` indexed by `((j : Fin r) × Fin (p j))`. -/
def gramBlockMatrix {n r : ℕ} (p : Fin r → ℕ)
    (M : ∀ j : Fin r, Matrix (Fin n) (Fin (p j)) ℝ) :
    Matrix (Fin n) ((j : Fin r) × Fin (p j)) ℝ :=
  Matrix.of fun i ⟨j, l⟩ ↦ M j i l

/-- Definitional expansion of `gramBlockMatrix`. -/
theorem gramBlockMatrix_def {n r : ℕ} (p : Fin r → ℕ)
    (M : ∀ j : Fin r, Matrix (Fin n) (Fin (p j)) ℝ) :
    gramBlockMatrix p M = Matrix.of fun i ⟨j, l⟩ ↦ M j i l := rfl

@[simp, grind =]
lemma gramBlockMatrix_apply {n r : ℕ} (p : Fin r → ℕ)
    (M : ∀ j : Fin r, Matrix (Fin n) (Fin (p j)) ℝ)
    (i : Fin n) (c : (j : Fin r) × Fin (p j)) :
    gramBlockMatrix p M i c = M c.1 i c.2 := rfl

/-- Gram product identity `G G^\top = \sum_{j=1}^r M_j M_j^\top` for a block matrix
`G = [M_1 \ \cdots \ M_r]`. -/
theorem gramBlockMatrix_mul_transpose {n r : ℕ} (p : Fin r → ℕ)
    (M : ∀ j : Fin r, Matrix (Fin n) (Fin (p j)) ℝ) :
    gramBlockMatrix p M * (gramBlockMatrix p M)ᵀ = ∑ j : Fin r, M j * (M j)ᵀ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gramBlockMatrix_apply,
    Matrix.sum_apply]
  rw [Fintype.sum_sigma]

/-- Gram factorization positive-definiteness criterion (`fact:gram_factorization_PD`):
`\sum_{j=1}^r M_j M_j^\top \succ 0` if and only if `\mathrm{rank}([M_1 \ \cdots \ M_r]) = n`. -/
theorem posDef_sum_mul_transpose_iff_rank_eq {n r : ℕ} (p : Fin r → ℕ)
    (M : ∀ j : Fin r, Matrix (Fin n) (Fin (p j)) ℝ) :
    (∑ j : Fin r, M j * (M j)ᵀ).PosDef ↔ (gramBlockMatrix p M).rank = n := by
  classical
  have h1 : (1 : Matrix ((j : Fin r) × Fin (p j)) ((j : Fin r) × Fin (p j)) ℝ).PosDef :=
    Matrix.PosDef.one
  have hr := h1.mul_mul_transpose_same_iff_rank_eq_card (gramBlockMatrix p M)
  rw [Matrix.mul_one, gramBlockMatrix_mul_transpose, Fintype.card_fin] at hr
  exact hr

/-- Closed-loop state-transition matrix `\Phi(k, \ell)` satisfying
`\Phi(\ell, \ell) = I_n` and `\Phi(k+1, \ell) = A_k \Phi(k, \ell)` for `k ≥ \ell`. -/
def closedLoopSTM {n : ℕ} (Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | k + 1, l => if l ≤ k then Aseq k * closedLoopSTM Aseq k l else 1

@[simp, grind =]
lemma closedLoopSTM_zero_left {n : ℕ} (Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (l : ℕ) :
    closedLoopSTM Aseq 0 l = 1 := rfl

/-- When `k ≤ l`, the state-transition matrix `\Phi(k, l)` equals `1`. -/
lemma closedLoopSTM_of_le {n : ℕ} (Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ) {k l : ℕ}
    (hkl : k ≤ l) : closedLoopSTM Aseq k l = 1 := by
  cases k with
  | zero => rfl
  | succ k =>
    have hnot : ¬ l ≤ k := by omega
    simp [closedLoopSTM, hnot]

@[simp, grind =]
lemma closedLoopSTM_self {n : ℕ} (Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (l : ℕ) :
    closedLoopSTM Aseq l l = 1 :=
  closedLoopSTM_of_le Aseq le_rfl

/-- Left-step propagation `\Phi(k + 1, l) = A_k \Phi(k, l)` for `l ≤ k`. -/
lemma closedLoopSTM_succ_left {n : ℕ} (Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ) {k l : ℕ}
    (hlk : l ≤ k) :
    closedLoopSTM Aseq (k + 1) l = Aseq k * closedLoopSTM Aseq k l := by
  simp [closedLoopSTM, hlk]

/-- Right-step propagation `\Phi(k + 1, l) = \Phi(k + 1, l + 1) A_l` for `l ≤ k`. -/
lemma closedLoopSTM_succ_right {n : ℕ} (Aseq : ℕ → Matrix (Fin n) (Fin n) ℝ) {k l : ℕ}
    (hlk : l ≤ k) :
    closedLoopSTM Aseq (k + 1) l = closedLoopSTM Aseq (k + 1) (l + 1) * Aseq l := by
  induction k with
  | zero =>
    have hl0 : l = 0 := by omega
    subst hl0
    simp [closedLoopSTM_succ_left]
  | succ k ih =>
    rcases eq_or_lt_of_le hlk with rfl | hlt
    · simp [closedLoopSTM_succ_left]
    · have hle : l ≤ k := Nat.le_of_lt_succ hlt
      rw [closedLoopSTM_succ_left Aseq hlk, ih hle, ← Matrix.mul_assoc,
        ← closedLoopSTM_succ_left Aseq hlt]

/-- Closed-form state-transition-matrix expansion of the state covariance trajectory
(`eq:cov_dynamics_STM`):
`\Sigma_k = \Phi(k,0) \Sigma_0 \Phi(k,0)^\top +
\sum_{i=0}^{k-1} \Phi(k, i+1) \Sigma_\xi \Phi(k, i+1)^\top`. -/
theorem covTrajectory_eq_stm_sum {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ P₀ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    let Φ := closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i))
    covTrajectory A B Pξ P₀ K k =
      Φ k 0 * P₀ * (Φ k 0)ᵀ +
        ∑ i ∈ Finset.range k, Φ k (i + 1) * Pξ * (Φ k (i + 1))ᵀ := by
  intro Φ
  induction k with
  | zero =>
    simp [Φ]
  | succ k ih =>
    have hstep :
        covTrajectory A B Pξ P₀ K (k + 1) =
          closedLoopMatrix A B (K k) * covTrajectory A B Pξ P₀ K k *
              (closedLoopMatrix A B (K k))ᵀ + Pξ := by
      rw [covTrajectory_succ, covStep_def, closedLoopMatrix_def]
    rw [hstep, ih]
    have h0 :
        closedLoopMatrix A B (K k) * (Φ k 0 * P₀ * (Φ k 0)ᵀ) *
            (closedLoopMatrix A B (K k))ᵀ =
          Φ (k + 1) 0 * P₀ * (Φ (k + 1) 0)ᵀ := by
      have hΦ0 : Φ (k + 1) 0 = closedLoopMatrix A B (K k) * Φ k 0 :=
        closedLoopSTM_succ_left _ (Nat.zero_le k)
      rw [hΦ0, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hsum :
        closedLoopMatrix A B (K k) *
            (∑ i ∈ Finset.range k, Φ k (i + 1) * Pξ * (Φ k (i + 1))ᵀ) *
            (closedLoopMatrix A B (K k))ᵀ =
          ∑ i ∈ Finset.range k, Φ (k + 1) (i + 1) * Pξ * (Φ (k + 1) (i + 1))ᵀ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i + 1 ≤ k := Finset.mem_range.mp hi
      have hΦi : Φ (k + 1) (i + 1) = closedLoopMatrix A B (K k) * Φ k (i + 1) :=
        closedLoopSTM_succ_left _ hik
      rw [hΦi, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, h0, hsum, Finset.sum_range_succ]
    dsimp only [Φ]
    rw [closedLoopSTM_self, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, add_assoc]

/-- Block sequence `[\Phi(k,0) \Sigma_0^{1/2}, \Phi(k,1) \Sigma_\xi^{1/2}, \dots,
\Phi(k,k) \Sigma_\xi^{1/2}]` indexed by `Fin (k + 1)`. -/
noncomputable def gramCovBlocks {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ P₀ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (j : Fin (k + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if (j : ℕ) = 0 then
    closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0 * CFC.sqrt P₀
  else
    closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k (j : ℕ) * CFC.sqrt Pξ

/-- Controllability-type Gram matrix
`G_k = [\Phi(k,0)\Sigma_0^{1/2} \ \Phi(k,1)\Sigma_\xi^{1/2} \ \cdots \
\Phi(k,k)\Sigma_\xi^{1/2}]` (`eq:gram_decomposition`). -/
noncomputable def gramCovMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ P₀ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) ((_ : Fin (k + 1)) × Fin n) ℝ :=
  gramBlockMatrix (fun _ ↦ n) (gramCovBlocks A B Pξ P₀ K k)

/-- Definitional expansion of `gramCovMatrix`. -/
theorem gramCovMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ P₀ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    gramCovMatrix A B Pξ P₀ K k =
      gramBlockMatrix (fun _ ↦ n) (gramCovBlocks A B Pξ P₀ K k) := rfl

/-- Gram factorization of the covariance trajectory: for `\Sigma_0, \Sigma_\xi \succeq 0`,
`G_k G_k^\top = \Sigma_k`. -/
theorem gramCovMatrix_mul_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Pξ P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hPξ : Pξ.PosSemidef) (hP₀ : P₀.PosSemidef)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    gramCovMatrix A B Pξ P₀ K k * (gramCovMatrix A B Pξ P₀ K k)ᵀ =
      covTrajectory A B Pξ P₀ K k := by
  rw [gramCovMatrix_def, gramBlockMatrix_mul_transpose, Fin.sum_univ_succ]
  have h0 :
      gramCovBlocks A B Pξ P₀ K k 0 * (gramCovBlocks A B Pξ P₀ K k 0)ᵀ =
        closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0 * P₀ *
          (closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0)ᵀ := by
    simp only [gramCovBlocks, Fin.val_zero, ↓reduceIte, Matrix.transpose_mul]
    calc
      closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0 * CFC.sqrt P₀ *
          ((CFC.sqrt P₀)ᵀ * (closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0)ᵀ)
        = closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0 *
            (CFC.sqrt P₀ * (CFC.sqrt P₀)ᵀ) *
            (closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0 * P₀ *
            (closedLoopSTM (fun i ↦ closedLoopMatrix A B (K i)) k 0)ᵀ := by
            rw [hP₀.sqrt_mul_transpose_sqrt]
  have htail :
      (∑ i : Fin k,
          gramCovBlocks A B Pξ P₀ K k i.succ * (gramCovBlocks A B Pξ P₀ K k i.succ)ᵀ) =
        ∑ i ∈ Finset.range k,
          closedLoopSTM (fun j ↦ closedLoopMatrix A B (K j)) k (i + 1) * Pξ *
            (closedLoopSTM (fun j ↦ closedLoopMatrix A B (K j)) k (i + 1))ᵀ := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [gramCovBlocks, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Matrix.transpose_mul]
    calc
      closedLoopSTM (fun j ↦ closedLoopMatrix A B (K j)) k (↑i + 1) * CFC.sqrt Pξ *
          ((CFC.sqrt Pξ)ᵀ *
            (closedLoopSTM (fun j ↦ closedLoopMatrix A B (K j)) k (↑i + 1))ᵀ)
        = closedLoopSTM (fun j ↦ closedLoopMatrix A B (K j)) k (↑i + 1) *
            (CFC.sqrt Pξ * (CFC.sqrt Pξ)ᵀ) *
            (closedLoopSTM (fun j ↦ closedLoopMatrix A B (K j)) k (↑i + 1))ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = closedLoopSTM (fun j ↦ closedLoopMatrix A B (K j)) k (↑i + 1) * Pξ *
            (closedLoopSTM (fun j ↦ closedLoopMatrix A B (K j)) k (↑i + 1))ᵀ := by
            rw [hPξ.sqrt_mul_transpose_sqrt]
  rw [h0, htail, covTrajectory_eq_stm_sum]

/-- Case (i) of `lem:always_PD_cov`: if `\Sigma_0 \succ 0` and `\Sigma_\xi \succ 0`, then
`\Sigma_k \succ 0` for all `k ≤ N`. -/
theorem posDef_covTrajectory_of_posDef_noise {n m : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Pξ P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) (hPξ : Pξ.PosDef)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ∀ k ≤ N, (covTrajectory A B Pξ P₀ K k).PosDef := by
  intro k hk
  induction k with
  | zero => exact hP₀
  | succ k ih =>
    rw [covTrajectory_succ, covStep_def]
    have hkN : k ≤ N := Nat.le_of_succ_le hk
    have hconj : ((A + B * K k) * covTrajectory A B Pξ P₀ K k * (A + B * K k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (ih hkN).posSemidef.mul_mul_conjTranspose_same (A + B * K k)
    exact hPξ.posSemidef_add hconj

/-- Case (ii) of `lem:always_PD_cov`: if `\Sigma_0 \succ 0`, `\Sigma_\xi \succeq 0`, and
`A + B K_k` is invertible for all `k < N`, then `\Sigma_k \succ 0` for all `k ≤ N`. -/
theorem posDef_covTrajectory_of_isUnit_closedLoop {n m : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Pξ P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) (hPξ : Pξ.PosSemidef)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hUnit : ∀ k < N, IsUnit (closedLoopMatrix A B (K k))) :
    ∀ k ≤ N, (covTrajectory A B Pξ P₀ K k).PosDef := by
  intro k hk
  induction k with
  | zero => exact hP₀
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have ihk : (covTrajectory A B Pξ P₀ K k).PosDef := ih hkN.le
    have hinj : Function.Injective (closedLoopMatrix A B (K k)).vecMul :=
      Matrix.vecMul_injective_of_isUnit (hUnit k hkN)
    have hpd :
        (closedLoopMatrix A B (K k) * covTrajectory A B Pξ P₀ K k *
          (closedLoopMatrix A B (K k))ᵀ).PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ihk.mul_mul_conjTranspose_same hinj
    rw [covTrajectory_succ, covStep_def, ← closedLoopMatrix_def]
    exact hpd.add_posSemidef hPξ

/-- Case (iii) of `lem:always_PD_cov`: if `\Sigma_0 \succ 0`, `\Sigma_\xi \succeq 0`, and
`\mathrm{rank}(G_k) = n` for all `1 ≤ k ≤ N`, then `\Sigma_k \succ 0` for all `k ≤ N`. -/
theorem posDef_covTrajectory_of_gramCovMatrix_rank {n m : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Pξ P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) (hPξ : Pξ.PosSemidef)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hrank : ∀ k, 1 ≤ k → k ≤ N → (gramCovMatrix A B Pξ P₀ K k).rank = n) :
    ∀ k ≤ N, (covTrajectory A B Pξ P₀ K k).PosDef := by
  intro k hk
  cases k with
  | zero => exact hP₀
  | succ k =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [← gramCovMatrix_mul_transpose A B hPξ hP₀.posSemidef K (k + 1),
      gramCovMatrix_def, gramBlockMatrix_mul_transpose]
    exact (posDef_sum_mul_transpose_iff_rank_eq _ _).mpr (hrank (k + 1) hk1 hk)

/-- Full positive-definiteness lemma (`lem:always_PD_cov`): assuming `\Sigma_0 \succ 0`, if any of
conditions (i) `\Sigma_\xi \succ 0`, (ii) `\Sigma_\xi \succeq 0` and `A + B K_k` invertible for
`k < N`, or (iii) `\Sigma_\xi \succeq 0` and `\mathrm{rank}(G_k) = n` for `1 ≤ k ≤ N` holds, then
`\Sigma_k \succ 0` for all `k ≤ N`. -/
theorem posDef_covTrajectory_of_conds {n m : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Pξ P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hcond :
      Pξ.PosDef ∨
      (Pξ.PosSemidef ∧ ∀ k < N, IsUnit (closedLoopMatrix A B (K k))) ∨
      (Pξ.PosSemidef ∧ ∀ k, 1 ≤ k → k ≤ N → (gramCovMatrix A B Pξ P₀ K k).rank = n)) :
    ∀ k ≤ N, (covTrajectory A B Pξ P₀ K k).PosDef := by
  rcases hcond with h1 | ⟨hPξ, h2⟩ | ⟨hPξ, h3⟩
  · exact posDef_covTrajectory_of_posDef_noise N A B hP₀ h1 K
  · exact posDef_covTrajectory_of_isUnit_closedLoop N A B hP₀ hPξ K h2
  · exact posDef_covTrajectory_of_gramCovMatrix_rank N A B hP₀ hPξ K h3

/-- Literal counterexample to the unshifted index range `1 ≤ k ≤ N` in `lem:always_PD_cov`
condition `(ii)` (`main_revision_v2.tex`, line 2231): for `N = 1`, `A = 0`, `B = 1`, `P₀ = 1`
(`P₀.PosDef`), `Pξ = 0` (`Pξ.PosSemidef`), `K 0 = 0`, and `K 1 = 1`, the closed-loop matrix
`A + B * K k` is invertible for all `1 ≤ k ≤ 1` yet `covTrajectory A B Pξ P₀ K 1 = 0`, which is
not positive definite. (Under the intended `k < N` range,
`posDef_covTrajectory_of_isUnit_closedLoop` and `posDef_covTrajectory_of_conds` hold
unconditionally.) -/
theorem lem_always_PD_cov_literal_counterexample :
    ∃ (N : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℝ) (Pξ P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (K : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      P₀.PosDef ∧ Pξ.PosSemidef ∧
        (∀ k, 1 ≤ k → k ≤ N → IsUnit (closedLoopMatrix A B (K k))) ∧
        ¬ (covTrajectory A B Pξ P₀ K N).PosDef := by
  refine ⟨1, 0, (1 : Matrix (Fin 2) (Fin 2) ℝ), 0, (1 : Matrix (Fin 2) (Fin 2) ℝ),
    (fun k ↦ if k = 0 then 0 else 1), Matrix.PosDef.one,
    Matrix.PosSemidef.zero, fun k hk1 _ ↦ ?_, ?_⟩
  · have hne : k ≠ 0 := by omega
    simp [closedLoopMatrix_def, hne]
  · intro hpd
    have hcov1 : covTrajectory (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        0 1 (fun k ↦ if k = 0 then 0 else 1) 1 = 0 := by
      simp [covTrajectory_succ, covStep_def]
    rw [hcov1] at hpd
    have h0 := hpd.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
      (fun h ↦ one_ne_zero (congrFun h 0))
    simp at h0

end AppendixA

/-! ### 4. Main Covariance and Relaxed Cost Certificates (`thm:cov_certificates`) -/

section Certificates

variable {n m T : ℕ}

private lemma trace_mul_nonneg_of_posSemidef {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hBsqrt : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hsand : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [hBsqrt.eq] using hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  exact hsand.trace_nonneg

/-- Every covariance matrix `Pseq k` (`k ≤ N`) in a feasible solution to the relaxed DD-CS SDP
with `\Sigma_i \succ 0` and `\Sigma_\xi \succ 0` is positive definite. -/
theorem IsRelaxedDDCSFeasible.posDef_P {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq) :
    ∀ k ≤ N, (Pseq k).PosDef := by
  intro k hk
  cases k with
  | zero =>
    rw [hfeas.2.1]
    exact hPi
  | succ k =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hLMI2 :
        (covRelaxationLMI2 (D.X1T - D.Ξ0T) Pξ (Pseq (k + 1)) (Sseq k) (Pseq k)).PosSemidef :=
      (hfeas.1 k hkN).2.2.2.1
    have htop : (Pseq (k + 1) - Pξ).PosSemidef := by
      change ((covRelaxationLMI2 (D.X1T - D.Ξ0T) Pξ (Pseq (k + 1)) (Sseq k)
        (Pseq k)).submatrix Sum.inl Sum.inl).PosSemidef
      exact hLMI2.submatrix Sum.inl
    have hsum : ((Pseq (k + 1) - Pξ) + Pξ).PosDef := hPξ.posSemidef_add htop
    simpa [sub_add_cancel] using hsum

/-- For a feasible solution of the relaxed DD-CS SDP with `\Sigma_i, \Sigma_\xi \succ 0`, the
recovered gains `K_k = U_{0,T} S_k \Sigma_k^{-1}` and `G_k = S_k \Sigma_k^{-1}` satisfy the WFL
gain parameterization `IsGainDataParam` for every `k < N`. -/
theorem IsRelaxedDDCSFeasible.isGainDataParam_recovered {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq) :
    ∀ k < N,
      IsGainDataParam D (D.U0T * (Sseq k * (Pseq k)⁻¹)) (Sseq k * (Pseq k)⁻¹) := by
  intro k hk
  have hPk : (Pseq k).PosDef := hfeas.posDef_P hPi hPξ k hk.le
  exact isGainDataParam_of_P_eq_X0T_mul hPk (hfeas.1 k hk).2.2.2.2

/-- Along a feasible solution of the relaxed DD-CS SDP with `\Sigma_i, \Sigma_\xi \succ 0`,
`\mathcal{T}_k(\Sigma_k) \preceq \Sigma_{k+1}` holds under the recovered gain
`K_k = U_{0,T} S_k \Sigma_k^{-1}` for all `k < N`. -/
theorem IsRelaxedDDCSFeasible.monotoneAffineCongruence_le {D : TrajectoryDataset n m T} {N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hR : D.IsRealizationOf A B) (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq) :
    ∀ k < N,
      monotoneAffineCongruence
          (closedLoopMatrix A B (D.U0T * (Sseq k * (Pseq k)⁻¹))) Pξ (Pseq k) ≤
        Pseq (k + 1) := by
  classical
  intro k hk
  have hPk : (Pseq k).PosDef := hfeas.posDef_P hPi hPξ k hk.le
  let _ : Invertible (Pseq k) := hPk.isUnit.invertible
  have hG :
      IsGainDataParam D (D.U0T * (Sseq k * (Pseq k)⁻¹)) (Sseq k * (Pseq k)⁻¹) :=
    hfeas.isGainDataParam_recovered hPi hPξ k hk
  have hS : Sseq k = Sseq k * (Pseq k)⁻¹ * Pseq k := by
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hSchur :
      ((D.X1T - D.Ξ0T) * Sseq k) * (Pseq k)⁻¹ * ((D.X1T - D.Ξ0T) * Sseq k)ᵀ + Pξ ≤
        Pseq (k + 1) :=
    (posSemidef_covRelaxationLMI2_iff (D.X1T - D.Ξ0T) Pξ (Pseq (k + 1)) (Sseq k) hPk).mp
      (hfeas.1 k hk).2.2.2.1
  have hcov :
      covStep A B Pξ (D.U0T * (Sseq k * (Pseq k)⁻¹)) (Pseq k) =
        ((D.X1T - D.Ξ0T) * Sseq k) * (Pseq k)⁻¹ * ((D.X1T - D.Ξ0T) * Sseq k)ᵀ + Pξ := by
    rw [hG.covStep_eq_Svars Pξ hR hPk hS, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [← covStep_eq_monotoneAffineCongruence, hcov]
  exact hSchur

/-- Covariance certificate (`thm:cov_certificates`): under `D.IsRealizationOf A B`,
`\Sigma_i \succ 0`, and `\Sigma_\xi \succ 0`, the true closed-loop covariance trajectory `P_k`
generated by the recovered gains `K_k = U_{0,T} S_k \Sigma_k^{-1}` satisfies
`P_k \preceq \Sigma_k` for all `k ≤ N`. -/
theorem covTrajectory_le_of_isRelaxedDDCSFeasible {D : TrajectoryDataset n m T} {N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hR : D.IsRealizationOf A B) (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)
    ∀ k ≤ N, covTrajectory A B Pξ Pi Kseq k ≤ Pseq k := by
  intro Kseq
  exact induction_lemma N (fun k ↦ closedLoopMatrix A B (Kseq k)) Pξ
    (covTrajectory A B Pξ Pi Kseq) Pseq
    (by simp [hfeas.2.1])
    (fun k _ ↦ rfl)
    (hfeas.monotoneAffineCongruence_le hR hPi hPξ)

/-- Terminal covariance certificate (`thm:cov_certificates`): the true terminal covariance `P_N`
under the recovered gains satisfies `P_N \preceq \Sigma_f`. -/
theorem covTrajectory_horizon_le_of_isRelaxedDDCSFeasible {D : TrajectoryDataset n m T} {N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hR : D.IsRealizationOf A B) (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)
    covTrajectory A B Pξ Pi Kseq N ≤ Pf := by
  intro Kseq
  simpa [hfeas.2.2] using covTrajectory_le_of_isRelaxedDDCSFeasible hR hPi hPξ hfeas N le_rfl

/-- Stage covariance cost monotonicity in the covariance matrix for `Q, R \succeq 0`. -/
theorem covStageCost_mono_of_posSemidef {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} (hP : P₁ ≤ P₂) (K : Matrix (Fin m) (Fin n) ℝ) :
    covStageCost Q R P₁ K ≤ covStageCost Q R P₂ K := by
  rw [Matrix.le_iff] at hP
  rw [covStageCost_def, covStageCost_def]
  have h1 : (Q * P₁).trace ≤ (Q * P₂).trace := by
    rw [← sub_nonneg, ← Matrix.trace_sub, ← Matrix.mul_sub]
    exact trace_mul_nonneg_of_posSemidef hQ hP
  have hK : (Kᵀ * R * K).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.conjTranspose_mul_mul_same K
  have h2 : (R * K * P₁ * Kᵀ).trace ≤ (R * K * P₂ * Kᵀ).trace := by
    rw [← sub_nonneg, ← Matrix.trace_sub]
    have hdiff :
        R * K * P₂ * Kᵀ - R * K * P₁ * Kᵀ = R * K * (P₂ - P₁) * Kᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, Matrix.trace_mul_comm (R * K * (P₂ - P₁)) Kᵀ]
    have hreassoc : Kᵀ * (R * K * (P₂ - P₁)) = (Kᵀ * R * K) * (P₂ - P₁) := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc]
    exact trace_mul_nonneg_of_posSemidef hK hP
  exact add_le_add h1 h2

/-- Finite-horizon covariance cost monotonicity in the covariance trajectory for
`Q_k, R_k \succeq 0`. -/
theorem covCost_mono_of_posSemidef (N : ℕ)
    {Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {R : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ k < N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosSemidef)
    {P₁ P₂ : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ k < N, P₁ k ≤ P₂ k)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    covCost N Q R P₁ K ≤ covCost N Q R P₂ K := by
  rw [covCost_def, covCost_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  exact covStageCost_mono_of_posSemidef (hQ k hkN) (hR k hkN) (hP k hkN) (K k)

/-- Bound comparing the covariance cost evaluated at `(Pseq, Kseq)` against the relaxed SDP
objective `relaxedCovCost` for any feasible `(Pseq, Sseq, Yseq)` with `R_k \succeq 0`. -/
theorem covCost_le_relaxedCovCost_of_isRelaxedDDCSFeasible {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {R : ℕ → Matrix (Fin m) (Fin m) ℝ} (hR : ∀ k < N, (R k).PosSemidef) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)
    covCost N Q R Pseq Kseq ≤ relaxedCovCost N Q R D.U0T Pseq Yseq := by
  classical
  intro Kseq
  rw [covCost_def, relaxedCovCost_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hPk : (Pseq k).PosDef := hfeas.posDef_P hPi hPξ k hkN.le
  let _ : Invertible (Pseq k) := hPk.isUnit.invertible
  have hG : IsGainDataParam D (Kseq k) (Sseq k * (Pseq k)⁻¹) :=
    hfeas.isGainDataParam_recovered hPi hPξ k hkN
  have hS : Sseq k = Sseq k * (Pseq k)⁻¹ * Pseq k := by
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hcost :
      covStageCost (Q k) (R k) (Pseq k) (Kseq k) =
        (Q k * Pseq k).trace +
          (R k * D.U0T * (Sseq k * (Pseq k)⁻¹ * (Sseq k)ᵀ) * D.U0Tᵀ).trace := by
    rw [hG.covStageCost_eq_Svars (Q k) (R k) hPk hS]
    simp only [Matrix.mul_assoc]
  have hLMI1 : Sseq k * (Pseq k)⁻¹ * (Sseq k)ᵀ ≤ Yseq k :=
    (posSemidef_covRelaxationLMI1_iff hPk (Sseq k) (Yseq k)).mp (hfeas.1 k hkN).2.2.1
  rw [Matrix.le_iff] at hLMI1
  rw [hcost, relaxedCovStageCost_def]
  refine add_le_add_right ?_ _
  rw [← sub_nonneg, ← Matrix.trace_sub]
  have hdiff :
      R k * D.U0T * Yseq k * D.U0Tᵀ -
          R k * D.U0T * (Sseq k * (Pseq k)⁻¹ * (Sseq k)ᵀ) * D.U0Tᵀ =
        R k * D.U0T * (Yseq k - Sseq k * (Pseq k)⁻¹ * (Sseq k)ᵀ) * D.U0Tᵀ := by
    simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  have hU : (D.U0Tᵀ * R k * D.U0T).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hR k hkN).conjTranspose_mul_mul_same D.U0T
  rw [hdiff, Matrix.trace_mul_comm (R k * D.U0T * (Yseq k - Sseq k * (Pseq k)⁻¹ * (Sseq k)ᵀ))
    D.U0Tᵀ]
  have hreassoc :
      D.U0Tᵀ * (R k * D.U0T * (Yseq k - Sseq k * (Pseq k)⁻¹ * (Sseq k)ᵀ)) =
        (D.U0Tᵀ * R k * D.U0T) * (Yseq k - Sseq k * (Pseq k)⁻¹ * (Sseq k)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hreassoc]
  exact trace_mul_nonneg_of_posSemidef hU hLMI1

/-- Relaxed cost certificate: for `Q_k \succeq 0` and `R_k \succ 0`, the true closed-loop
covariance cost under the recovered gains `K_k = U_{0,T} S_k \Sigma_k^{-1}` is bounded above by
the SDP covariance cost, which is bounded above by the relaxed SDP objective:
`J_\Sigma(P, K) ≤ J_\Sigma(\Sigma, K) ≤ \bar{J}_\Sigma(\Sigma, Y)`. -/
theorem relaxedCovCost_certificate {D : TrajectoryDataset n m T} {N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hR_sys : D.IsRealizationOf A B) (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq)
    {Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {R : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ k < N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)
    let Ptrue := covTrajectory A B Pξ Pi Kseq
    covCost N Q R Ptrue Kseq ≤ covCost N Q R Pseq Kseq ∧
      covCost N Q R Pseq Kseq ≤ relaxedCovCost N Q R D.U0T Pseq Yseq := by
  intro Kseq Ptrue
  have hP_le : ∀ k ≤ N, Ptrue k ≤ Pseq k :=
    covTrajectory_le_of_isRelaxedDDCSFeasible hR_sys hPi hPξ hfeas
  have hR_psd : ∀ k < N, (R k).PosSemidef := fun k hk ↦ (hR k hk).posSemidef
  refine ⟨?_, covCost_le_relaxedCovCost_of_isRelaxedDDCSFeasible hPi hPξ hfeas Q hR_psd⟩
  exact covCost_mono_of_posSemidef N hQ hR_psd (fun k hk ↦ hP_le k hk.le) Kseq

end Certificates

end Papers.arxiv_2408_02777
