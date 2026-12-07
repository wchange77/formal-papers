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

public import Papers.arxiv_2408_02777.DirectCovarianceSteering
public import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Robust Data-Driven Covariance Steering via Uncertain LMIs (`arXiv:2408.02777`)

This module formalizes Section 6.3 (`subsec:RDDCS`) of Joshua Pilipovsky and Panagiotis
Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"* (`arXiv:2408.02777v1`,
`main_revision_v2.tex`, lines 1465–1504):

1. **Nominal and perturbation covariance LMI decomposition**:
   `nominalCovLMI`, `perturbationCovLMI`, `rddcsTheta`, and `rddcsPi`, proving the structured
   rank-bilinear factorization
   `\Delta G_k^\Sigma = \Theta(S_k)^\top \Delta\Xi^\top \Pi + \Pi^\top \Delta\Xi \Theta(S_k)`
   and the exact additive decomposition of `covRelaxationLMI2 (D.X1T - (\hat\Xi + \Delta\Xi))`.
2. **Tractable robust LMI counterpart and Petersen's lemma equivalence**:
   `robustCovPropLMI`, proving both sufficiency for all `\Delta\Xi \in spectralBall n T \rho`
   and the exact two-sided equivalence (`iff`) between semi-infinite robust positive
   semidefiniteness over the spectral-norm ball and existence of a nonnegative multiplier
   `\lambda \ge 0` via the homogeneous Yakubovich `\mathcal{S}`-lemma (`Matrix.sLemma_homog_iff`).
3. **Robust DD-CS program and closed-loop covariance/cost certificates**:
   `IsRobustDDCSFeasible`, proving that whenever the estimation error `D.noiseEstError` lies in
   `spectralBall n T \rho`, any feasible solution of the robust DD-CS SDP satisfies
   `IsRelaxedDDCSFeasible` for the true realization `D.Ξ0T` and therefore certifies state
   covariance bounds `covTrajectory A B Pξ Pi Kseq k ≤ Pseq k` (`k ≤ N`), terminal bound
   `covTrajectory A B Pξ Pi Kseq N ≤ Pf`, and relaxed cost bound
   `covCost N Q R Ptrue Kseq ≤ relaxedCovCost N Q R D.U0T Pseq Yseq`.
4. **Non-vacuity witness**:
   concrete two-dimensional (`Fin 2`) trajectory dataset and non-degenerate LTI system
   instantiating `robustCovPropLMI` and `IsRobustDDCSFeasible`.

## Main declarations

- `Papers.arxiv_2408_02777.nominalCovLMI`,
  `Papers.arxiv_2408_02777.perturbationCovLMI`,
  `Papers.arxiv_2408_02777.rddcsTheta`,
  `Papers.arxiv_2408_02777.rddcsPi`,
  `Papers.arxiv_2408_02777.perturbationCovLMI_eq_theta_pi`,
  `Papers.arxiv_2408_02777.nominalCovLMI_add_perturbationCovLMI`.
- `Papers.arxiv_2408_02777.robustCovPropLMI`,
  `Papers.arxiv_2408_02777.nonneg_lam_of_posSemidef_robustCovPropLMI`,
  `Papers.arxiv_2408_02777.posSemidef_add_perturbationCovLMI_of_robustCovPropLMI`,
  `Papers.arxiv_2408_02777.posSemidef_add_perturbationCovLMI_iff`,
  `Papers.arxiv_2408_02777.posSemidef_add_perturbationCovLMI_iff_of_pos`.
- `Papers.arxiv_2408_02777.IsRobustDDCSFeasible`,
  `Papers.arxiv_2408_02777.exists_isRobustDDCSFeasible_iff`,
  `Papers.arxiv_2408_02777.IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_spectralBall`,
  `Papers.arxiv_2408_02777.covTrajectory_le_of_isRobustDDCSFeasible`,
  `Papers.arxiv_2408_02777.covTrajectory_horizon_le_of_isRobustDDCSFeasible`,
  `Papers.arxiv_2408_02777.relaxedCovCost_certificate_of_isRobustDDCSFeasible`,
  `Papers.arxiv_2408_02777.exists_robustDDCS_fin_two_witness`.

## Source correspondence

Corresponds to `main_revision_v2.tex`, Subsection
`\label{subsec:RDDCS}` (lines 1465–1504):
- `\label{eq:nominal_matrix}`: `nominalCovLMI`.
- `\label{eq:pertburation_matrix}`: `perturbationCovLMI`.
- `\label{eq:uncertain_LMI_decomposition}`: `rddcsTheta`, `rddcsPi`,
  `perturbationCovLMI_eq_theta_pi`, `nominalCovLMI_add_perturbationCovLMI`.
- `\label{eq:uncertain_LMI_cov}` and `\label{eq:robust_covariance_prop_constraints}`:
  `robustCovPropLMI`, `posSemidef_add_perturbationCovLMI_of_robustCovPropLMI`,
  `posSemidef_add_perturbationCovLMI_iff`, `IsRobustDDCSFeasible`,
  `covTrajectory_le_of_isRobustDDCSFeasible`,
  `relaxedCovCost_certificate_of_isRobustDDCSFeasible`.
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### 1. Nominal and Perturbation Covariance LMI Decomposition -/

section Decomposition

variable {n m T : ℕ}

/-- Nominal second covariance LMI block matrix `\hat{G}_k^\Sigma` evaluated at noise realization
estimate `\hat{\Xi}_{0,T}`:
`[\Sigma_{k+1} - \Sigma_\xi, (X_{1,T} - \hat{\Xi}_{0,T}) S_k;
  S_k^\top (X_{1,T} - \hat{\Xi}_{0,T})^\top, \Sigma_k]`. -/
def nominalCovLMI (D : TrajectoryDataset n m T) (Ξhat : Matrix (Fin n) (Fin T) ℝ)
    (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin T) (Fin n) ℝ)
    (Pcur : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  covRelaxationLMI2 (D.X1T - Ξhat) Pξ Pnext S Pcur

/-- Definitional expansion of `nominalCovLMI` in terms of `covRelaxationLMI2`. -/
theorem nominalCovLMI_def (D : TrajectoryDataset n m T) (Ξhat : Matrix (Fin n) (Fin T) ℝ)
    (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin T) (Fin n) ℝ)
    (Pcur : Matrix (Fin n) (Fin n) ℝ) :
    nominalCovLMI D Ξhat Pξ Pnext S Pcur =
      covRelaxationLMI2 (D.X1T - Ξhat) Pξ Pnext S Pcur := by
  rfl

@[simp, grind =]
lemma nominalCovLMI_inl_inl (D : TrajectoryDataset n m T) (Ξhat : Matrix (Fin n) (Fin T) ℝ)
    (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin T) (Fin n) ℝ)
    (Pcur : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    nominalCovLMI D Ξhat Pξ Pnext S Pcur (Sum.inl i) (Sum.inl j) = (Pnext - Pξ) i j := by
  rfl

@[simp, grind =]
lemma nominalCovLMI_inl_inr (D : TrajectoryDataset n m T) (Ξhat : Matrix (Fin n) (Fin T) ℝ)
    (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin T) (Fin n) ℝ)
    (Pcur : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    nominalCovLMI D Ξhat Pξ Pnext S Pcur (Sum.inl i) (Sum.inr j) =
      ((D.X1T - Ξhat) * S) i j := by
  rfl

@[simp, grind =]
lemma nominalCovLMI_inr_inl (D : TrajectoryDataset n m T) (Ξhat : Matrix (Fin n) (Fin T) ℝ)
    (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin T) (Fin n) ℝ)
    (Pcur : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    nominalCovLMI D Ξhat Pξ Pnext S Pcur (Sum.inr i) (Sum.inl j) =
      (Sᵀ * (D.X1T - Ξhat)ᵀ) i j := by
  rfl

@[simp, grind =]
lemma nominalCovLMI_inr_inr (D : TrajectoryDataset n m T) (Ξhat : Matrix (Fin n) (Fin T) ℝ)
    (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin T) (Fin n) ℝ)
    (Pcur : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    nominalCovLMI D Ξhat Pξ Pnext S Pcur (Sum.inr i) (Sum.inr j) = Pcur i j := by
  rfl

/-- Perturbation matrix `\Delta G_k^\Sigma(\Delta \Xi) = [0_n, -\Delta\Xi S; -S^\top \Delta\Xi^\top,
0_n]` to the second covariance propagation LMI. -/
def perturbationCovLMI (ΔΞ : Matrix (Fin n) (Fin T) ℝ) (S : Matrix (Fin T) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (-(ΔΞ * S)) (-(Sᵀ * ΔΞᵀ)) 0

/-- Definitional expansion of `perturbationCovLMI`. -/
theorem perturbationCovLMI_def (ΔΞ : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) :
    perturbationCovLMI ΔΞ S = Matrix.fromBlocks 0 (-(ΔΞ * S)) (-(Sᵀ * ΔΞᵀ)) 0 := by
  rfl

@[simp, grind =]
lemma perturbationCovLMI_inl_inl (ΔΞ : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (i j : Fin n) :
    perturbationCovLMI ΔΞ S (Sum.inl i) (Sum.inl j) = 0 := by
  rfl

@[simp, grind =]
lemma perturbationCovLMI_inl_inr (ΔΞ : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (i j : Fin n) :
    perturbationCovLMI ΔΞ S (Sum.inl i) (Sum.inr j) = -((ΔΞ * S) i j) := by
  rfl

@[simp, grind =]
lemma perturbationCovLMI_inr_inl (ΔΞ : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (i j : Fin n) :
    perturbationCovLMI ΔΞ S (Sum.inr i) (Sum.inl j) = -((Sᵀ * ΔΞᵀ) i j) := by
  rfl

@[simp, grind =]
lemma perturbationCovLMI_inr_inr (ΔΞ : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (i j : Fin n) :
    perturbationCovLMI ΔΞ S (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- At zero disturbance error `\Delta\Xi = 0`, `perturbationCovLMI 0 S` vanishes. -/
@[simp]
theorem perturbationCovLMI_zero_left (S : Matrix (Fin T) (Fin n) ℝ) :
    perturbationCovLMI (0 : Matrix (Fin n) (Fin T) ℝ) S = 0 := by
  ext (i | i) (j | j) <;> simp

/-- `perturbationCovLMI ΔΞ S` is symmetric for all `ΔΞ` and `S`. -/
theorem isSymm_perturbationCovLMI (ΔΞ : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) :
    (perturbationCovLMI ΔΞ S).IsSymm := by
  ext (i | i) (j | j)
  · rfl
  · simp [Matrix.transpose_apply, ← Matrix.transpose_mul]
  · simp [Matrix.transpose_apply, ← Matrix.transpose_mul]
  · rfl

/-- Right factor matrix `\Theta(S) = [0_{T \times n}, -S]` in the structured perturbation
factorization (`\Theta(S)^\top = [0_{n \times T}; -S^\top]`). -/
def rddcsTheta (S : Matrix (Fin T) (Fin n) ℝ) : Matrix (Fin T) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromCols 0 (-S)

/-- Definitional expansion of `rddcsTheta`. -/
theorem rddcsTheta_def (S : Matrix (Fin T) (Fin n) ℝ) :
    rddcsTheta S = Matrix.fromCols 0 (-S) := by
  rfl

@[simp, grind =]
lemma rddcsTheta_apply_inl (S : Matrix (Fin T) (Fin n) ℝ) (t : Fin T) (j : Fin n) :
    rddcsTheta S t (Sum.inl j) = 0 := by
  rfl

@[simp, grind =]
lemma rddcsTheta_apply_inr (S : Matrix (Fin T) (Fin n) ℝ) (t : Fin T) (j : Fin n) :
    rddcsTheta S t (Sum.inr j) = -(S t j) := by
  rfl

/-- Left selector matrix `\Pi = [I_n, 0_n]` (`\Pi^\top = [I_n; 0_n]`) in the structured
perturbation factorization. -/
def rddcsPi (n : ℕ) : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromCols 1 0

/-- Definitional expansion of `rddcsPi`. -/
theorem rddcsPi_def (n : ℕ) :
    rddcsPi n = Matrix.fromCols 1 0 := by
  rfl

@[simp, grind =]
lemma rddcsPi_apply_inl (i j : Fin n) :
    rddcsPi n i (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rfl

@[simp, grind =]
lemma rddcsPi_apply_inr (i j : Fin n) :
    rddcsPi n i (Sum.inr j) = 0 := by
  rfl

/-- Action of `rddcsPi n` on a block vector `z₁ ⊕ᵥ z₂` extracts `z₁`. -/
@[simp]
theorem rddcsPi_mulVec_sumElim (z₁ z₂ : Fin n → ℝ) :
    rddcsPi n *ᵥ (z₁ ⊕ᵥ z₂) = z₁ := by
  rw [rddcsPi_def]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Action of `rddcsTheta S` on a block vector `z₁ ⊕ᵥ z₂` equals `-S *ᵥ z₂`. -/
@[simp]
theorem rddcsTheta_mulVec_sumElim (S : Matrix (Fin T) (Fin n) ℝ) (z₁ z₂ : Fin n → ℝ) :
    rddcsTheta S *ᵥ (z₁ ⊕ᵥ z₂) = -(S *ᵥ z₂) := by
  rw [rddcsTheta_def]
  ext t
  simp [Matrix.mulVec, dotProduct]

/-- Structured bilinear factorization of the covariance LMI perturbation:
`\Delta G_k^\Sigma = \Theta(S)^\top \Delta\Xi^\top \Pi + \Pi^\top \Delta\Xi \Theta(S)`. -/
theorem perturbationCovLMI_eq_theta_pi (ΔΞ : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) :
    perturbationCovLMI ΔΞ S =
      (rddcsTheta S)ᵀ * ΔΞᵀ * rddcsPi n + (rddcsPi n)ᵀ * ΔΞ * rddcsTheta S := by
  have h1 :
      (rddcsPi n)ᵀ * ΔΞ * rddcsTheta S = Matrix.fromBlocks 0 (-(ΔΞ * S)) 0 0 := by
    rw [rddcsPi_def, rddcsTheta_def, Matrix.transpose_fromCols, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
      Matrix.fromRows_mul_fromCols]
    simp
  have h2 :
      (rddcsTheta S)ᵀ * ΔΞᵀ * rddcsPi n = Matrix.fromBlocks 0 0 (-(Sᵀ * ΔΞᵀ)) 0 := by
    have htr := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.fromBlocks_transpose] using htr
  rw [perturbationCovLMI_def, h2, h1, Matrix.fromBlocks_add]
  simp

/-- Additive decomposition of the true covariance propagation LMI into nominal and perturbation
components:
`nominalCovLMI D Ξhat Pξ Pnext S Pcur + perturbationCovLMI ΔΞ S =
  covRelaxationLMI2 (D.X1T - (Ξhat + ΔΞ)) Pξ Pnext S Pcur`. -/
theorem nominalCovLMI_add_perturbationCovLMI (D : TrajectoryDataset n m T)
    (Ξhat ΔΞ : Matrix (Fin n) (Fin T) ℝ) (Pξ Pnext : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (Pcur : Matrix (Fin n) (Fin n) ℝ) :
    nominalCovLMI D Ξhat Pξ Pnext S Pcur + perturbationCovLMI ΔΞ S =
      covRelaxationLMI2 (D.X1T - (Ξhat + ΔΞ)) Pξ Pnext S Pcur := by
  rw [nominalCovLMI_def, covRelaxationLMI2_def, covRelaxationLMI2_def,
    perturbationCovLMI_def, Matrix.fromBlocks_add]
  congr 1
  · simp
  · simp only [sub_add_eq_sub_sub, Matrix.sub_mul]
    abel
  · simp only [sub_add_eq_sub_sub, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  · simp

end Decomposition

/-! ### 2. Tractable Robust LMI and Petersen's Lemma Equivalence -/

section PetersenEquivalence

variable {n T : ℕ}

/-- Tractable deterministic LMI counterpart `robustCovPropLMI Ghat S ρ lam` on
`Fin T ⊕ (Fin n ⊕ Fin n)` for the uncertain covariance propagation constraint:
`[\lambda I_T, \rho \Theta(S); \rho \Theta(S)^\top, \hat{G} - \lambda \Pi^\top \Pi]`. -/
def robustCovPropLMI (Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (ρ lam : ℝ) :
    Matrix (Fin T ⊕ (Fin n ⊕ Fin n)) (Fin T ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks (lam • (1 : Matrix (Fin T) (Fin T) ℝ)) (ρ • rddcsTheta S)
    (ρ • (rddcsTheta S)ᵀ) (Ghat - lam • ((rddcsPi n)ᵀ * rddcsPi n))

/-- Definitional expansion of `robustCovPropLMI`. -/
theorem robustCovPropLMI_def (Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (ρ lam : ℝ) :
    robustCovPropLMI Ghat S ρ lam =
      Matrix.fromBlocks (lam • (1 : Matrix (Fin T) (Fin T) ℝ)) (ρ • rddcsTheta S)
        (ρ • (rddcsTheta S)ᵀ) (Ghat - lam • ((rddcsPi n)ᵀ * rddcsPi n)) := by
  rfl

@[simp, grind =]
lemma robustCovPropLMI_inl_inl (Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (ρ lam : ℝ) (t s : Fin T) :
    robustCovPropLMI Ghat S ρ lam (Sum.inl t) (Sum.inl s) =
      (lam • (1 : Matrix (Fin T) (Fin T) ℝ)) t s := by
  rfl

@[simp, grind =]
lemma robustCovPropLMI_inl_inr (Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (ρ lam : ℝ) (t : Fin T) (j : Fin n ⊕ Fin n) :
    robustCovPropLMI Ghat S ρ lam (Sum.inl t) (Sum.inr j) = ρ * rddcsTheta S t j := by
  rfl

@[simp, grind =]
lemma robustCovPropLMI_inr_inl (Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (ρ lam : ℝ) (i : Fin n ⊕ Fin n) (s : Fin T) :
    robustCovPropLMI Ghat S ρ lam (Sum.inr i) (Sum.inl s) = ρ * rddcsTheta S s i := by
  rfl

@[simp, grind =]
lemma robustCovPropLMI_inr_inr (Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (ρ lam : ℝ) (i j : Fin n ⊕ Fin n) :
    robustCovPropLMI Ghat S ρ lam (Sum.inr i) (Sum.inr j) =
      (Ghat - lam • ((rddcsPi n)ᵀ * rddcsPi n)) i j := by
  rfl

private lemma euclidNorm_sq_eq_dotProduct {α : Type*} [Fintype α] (x : α → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma isSymm_transpose_mul_self_rect {α β : Type*} [Fintype α]
    (M : Matrix α β ℝ) : (Mᵀ * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma dotProduct_perturbationCovLMI_mulVec (ΔΞ : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    z ⬝ᵥ perturbationCovLMI ΔΞ S *ᵥ z =
      2 * ((rddcsPi n *ᵥ z) ⬝ᵥ (ΔΞ *ᵥ (rddcsTheta S *ᵥ z))) := by
  rw [perturbationCovLMI_eq_theta_pi, Matrix.add_mulVec, dotProduct_add]
  have hright :
      z ⬝ᵥ ((rddcsPi n)ᵀ * ΔΞ * rddcsTheta S) *ᵥ z =
        (rddcsPi n *ᵥ z) ⬝ᵥ (ΔΞ *ᵥ (rddcsTheta S *ᵥ z)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hleft :
      z ⬝ᵥ ((rddcsTheta S)ᵀ * ΔΞᵀ * rddcsPi n) *ᵥ z =
        (rddcsPi n *ᵥ z) ⬝ᵥ (ΔΞ *ᵥ (rddcsTheta S *ᵥ z)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm]
  rw [hleft, hright]
  ring

private lemma dotProduct_robustCovPropLMI_mulVec
    (Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (S : Matrix (Fin T) (Fin n) ℝ) (ρ lam : ℝ) (w : Fin T → ℝ) (z : Fin n ⊕ Fin n → ℝ) :
    (w ⊕ᵥ z) ⬝ᵥ robustCovPropLMI Ghat S ρ lam *ᵥ (w ⊕ᵥ z) =
      lam * (w ⬝ᵥ w) + 2 * ρ * (w ⬝ᵥ (rddcsTheta S *ᵥ z)) +
        z ⬝ᵥ Ghat *ᵥ z - lam * ((rddcsPi n *ᵥ z) ⬝ᵥ (rddcsPi n *ᵥ z)) := by
  rw [robustCovPropLMI_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have hL : (w ⊕ᵥ z) ∘ Sum.inl = w := by ext t; rfl
  have hR : (w ⊕ᵥ z) ∘ Sum.inr = z := by ext i; rfl
  rw [hL, hR]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  have htr : z ⬝ᵥ (rddcsTheta S)ᵀ *ᵥ w = w ⬝ᵥ (rddcsTheta S *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hpi : z ⬝ᵥ (rddcsPi n)ᵀ *ᵥ (rddcsPi n *ᵥ z) =
      (rddcsPi n *ᵥ z) ⬝ᵥ (rddcsPi n *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [htr, hpi]
  ring

private lemma isHermitian_of_posSemidef_robustCovPropLMI
    {Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {S : Matrix (Fin T) (Fin n) ℝ} {ρ lam : ℝ}
    (hPSD : (robustCovPropLMI Ghat S ρ lam).PosSemidef) :
    Ghat.IsHermitian := by
  have hsub : (Ghat - lam • ((rddcsPi n)ᵀ * rddcsPi n)).IsHermitian := by
    have h1 := (hPSD.submatrix Sum.inr).isHermitian
    have heq : (robustCovPropLMI Ghat S ρ lam).submatrix Sum.inr Sum.inr =
        Ghat - lam • ((rddcsPi n)ᵀ * rddcsPi n) := by
      ext i j; rfl
    rwa [heq] at h1
  have hpi : (lam • ((rddcsPi n)ᵀ * rddcsPi n)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact (isSymm_transpose_mul_self_rect (rddcsPi n)).smul lam
  simpa [sub_add_cancel] using hsub.add hpi

/-- Whenever `0 < T`, positive semidefiniteness of `robustCovPropLMI Ghat S ρ lam` automatically
forces `0 ≤ lam`. -/
theorem nonneg_lam_of_posSemidef_robustCovPropLMI
    {Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {S : Matrix (Fin T) (Fin n) ℝ} {ρ lam : ℝ} (hT : 0 < T)
    (hPSD : (robustCovPropLMI Ghat S ρ lam).PosSemidef) :
    0 ≤ lam := by
  let t₀ : Fin T := ⟨0, hT⟩
  have hq := hPSD.dotProduct_mulVec_nonneg ((Pi.single t₀ (1 : ℝ)) ⊕ᵥ (0 : Fin n ⊕ Fin n → ℝ))
  simp only [star_trivial, dotProduct_robustCovPropLMI_mulVec, Matrix.mulVec_zero,
    dotProduct_zero, mul_zero, add_zero, sub_zero] at hq
  simpa using hq

/-- **Sufficiency of the robust covariance propagation LMI**: if `0 ≤ ρ`, `0 ≤ lam`, and
`robustCovPropLMI Ghat S ρ lam` is positive semidefinite, then `Ghat + perturbationCovLMI ΔΞ S`
is positive semidefinite for every `ΔΞ ∈ spectralBall n T ρ`. -/
theorem posSemidef_add_perturbationCovLMI_of_robustCovPropLMI
    {Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {S : Matrix (Fin T) (Fin n) ℝ} {ρ lam : ℝ}
    (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam)
    (hPSD : (robustCovPropLMI Ghat S ρ lam).PosSemidef) :
    ∀ ΔΞ ∈ spectralBall n T ρ, (Ghat + perturbationCovLMI ΔΞ S).PosSemidef := by
  intro ΔΞ hΔ
  rw [mem_spectralBall_iff] at hΔ
  have hGHerm : Ghat.IsHermitian := isHermitian_of_posSemidef_robustCovPropLMI hPSD
  have hPHerm : (perturbationCovLMI ΔΞ S).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_perturbationCovLMI ΔΞ S)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hGHerm.add hPHerm, fun z ↦ ?_⟩
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hnorm0 : Matrix.spectralNorm ΔΞ = 0 :=
      le_antisymm hΔ (Matrix.spectralNorm_nonneg ΔΞ)
    have hΔ0 : ΔΞ = 0 := (Matrix.spectralNorm_eq_zero_iff ΔΞ).mp hnorm0
    subst hΔ0
    rw [perturbationCovLMI_zero_left, Matrix.zero_mulVec, dotProduct_zero, add_zero]
    have htest := hPSD.dotProduct_mulVec_nonneg ((0 : Fin T → ℝ) ⊕ᵥ z)
    simp only [star_trivial, dotProduct_robustCovPropLMI_mulVec, zero_dotProduct, mul_zero,
      zero_add] at htest
    have hu_nonneg : 0 ≤ (rddcsPi n *ᵥ z) ⬝ᵥ (rddcsPi n *ᵥ z) := by
      rw [← euclidNorm_sq_eq_dotProduct]
      positivity
    nlinarith
  · let u : Fin n → ℝ := rddcsPi n *ᵥ z
    let v : Fin T → ℝ := rddcsTheta S *ᵥ z
    let w : Fin T → ℝ := ρ⁻¹ • (ΔΞᵀ *ᵥ u)
    have htest := hPSD.dotProduct_mulVec_nonneg (w ⊕ᵥ z)
    simp only [star_trivial, dotProduct_robustCovPropLMI_mulVec] at htest
    have hcross : 2 * ρ * (w ⬝ᵥ v) = z ⬝ᵥ perturbationCovLMI ΔΞ S *ᵥ z := by
      rw [dotProduct_perturbationCovLMI_mulVec]
      dsimp only [w, u, v]
      rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_assoc 2 ρ ρ⁻¹,
        mul_inv_cancel₀ hρ_pos.ne', mul_one, dotProduct_comm (ΔΞᵀ *ᵥ _),
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hnorm_w : w ⬝ᵥ w ≤ u ⬝ᵥ u := by
      rw [← euclidNorm_sq_eq_dotProduct w, ← euclidNorm_sq_eq_dotProduct u]
      let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
      have hwE : WithLp.toLp 2 w = ρ⁻¹ • ΔΞᵀ.toEuclideanLin uE := by
        ext t; rfl
      have hle : ‖WithLp.toLp 2 w‖ ≤ ‖uE‖ := by
        rw [hwE, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm ΔΞᵀ uE
        rw [Matrix.spectralNorm_transpose] at h1
        have h2 : ρ⁻¹ * ‖ΔΞᵀ.toEuclideanLin uE‖ ≤ ρ⁻¹ * (ρ * ‖uE‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hρ_pos.le)
          exact h1.trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg uE))
        simpa [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne'] using h2
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    change 0 ≤ lam * (w ⬝ᵥ w) + 2 * ρ * (w ⬝ᵥ v) + z ⬝ᵥ Ghat *ᵥ z - lam * (u ⬝ᵥ u) at htest
    nlinarith

private lemma spectralNorm_vecMulVec_le_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (u : α → ℝ) (v : β → ℝ) :
    Matrix.spectralNorm (Matrix.vecMulVec u v) ≤
      ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  refine (Matrix.spectralNorm_le_iff (by positivity)).mpr fun x ↦ ?_
  have hmv : (Matrix.vecMulVec u v).toEuclideanLin x =
      ⟪WithLp.toLp 2 v, x⟫_ℝ • WithLp.toLp 2 u := by
    ext i
    change (Matrix.vecMulVec u v *ᵥ x.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmv, norm_smul, Real.norm_eq_abs]
  calc
    |⟪WithLp.toLp 2 v, x⟫_ℝ| * ‖WithLp.toLp 2 u‖
      ≤ (‖WithLp.toLp 2 v‖ * ‖x‖) * ‖WithLp.toLp 2 u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ * ‖x‖ := by ring

private lemma norm_mul_bound_of_forall_mem_spectralBall
    {Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {S : Matrix (Fin T) (Fin n) ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hrob : ∀ ΔΞ ∈ spectralBall n T ρ, (Ghat + perturbationCovLMI ΔΞ S).PosSemidef)
    (z : Fin n ⊕ Fin n → ℝ) :
    2 * ρ * ‖WithLp.toLp 2 (rddcsTheta S *ᵥ z)‖ * ‖WithLp.toLp 2 (rddcsPi n *ᵥ z)‖ ≤
      z ⬝ᵥ Ghat *ᵥ z := by
  let u : Fin n → ℝ := rddcsPi n *ᵥ z
  let v : Fin T → ℝ := rddcsTheta S *ᵥ z
  let nu : ℝ := ‖WithLp.toLp 2 u‖
  let nv : ℝ := ‖WithLp.toLp 2 v‖
  have hG0 : Ghat.PosSemidef := by
    have h0mem : (0 : Matrix (Fin n) (Fin T) ℝ) ∈ spectralBall n T ρ := by
      simp [mem_spectralBall_iff, hρ.le]
    simpa using hrob 0 h0mem
  by_cases hzero : nu = 0 ∨ nv = 0
  · rcases hzero with hnu | hnv
    · change 2 * ρ * nv * nu ≤ z ⬝ᵥ Ghat *ᵥ z
      rw [hnu, mul_zero]
      simpa using hG0.dotProduct_mulVec_nonneg z
    · change 2 * ρ * nv * nu ≤ z ⬝ᵥ Ghat *ᵥ z
      rw [hnv, mul_zero, zero_mul]
      simpa using hG0.dotProduct_mulVec_nonneg z
  · push Not at hzero
    rcases hzero with ⟨hnu_ne, hnv_ne⟩
    have hnu_pos : 0 < nu := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnu_ne)
    have hnv_pos : 0 < nv := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnv_ne)
    let uhat : Fin n → ℝ := nu⁻¹ • u
    let vhat : Fin T → ℝ := nv⁻¹ • v
    have huhat_norm : ‖WithLp.toLp 2 uhat‖ = 1 := by
      have h : WithLp.toLp 2 uhat = nu⁻¹ • WithLp.toLp 2 u := by ext i; rfl
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu_pos),
        inv_mul_cancel₀ hnu_ne]
    have hvhat_norm : ‖WithLp.toLp 2 vhat‖ = 1 := by
      have h : WithLp.toLp 2 vhat = nv⁻¹ • WithLp.toLp 2 v := by ext t; rfl
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv_pos),
        inv_mul_cancel₀ hnv_ne]
    let ΔΞ : Matrix (Fin n) (Fin T) ℝ := -(ρ • Matrix.vecMulVec uhat vhat)
    have hΔ_mem : ΔΞ ∈ spectralBall n T ρ := by
      rw [mem_spectralBall_iff]
      dsimp only [ΔΞ]
      rw [Matrix.spectralNorm_neg, Matrix.spectralNorm_smul, abs_of_pos hρ]
      have h1 := spectralNorm_vecMulVec_le_mul uhat vhat
      rw [huhat_norm, hvhat_norm, mul_one] at h1
      nlinarith
    have hpsd := (hrob ΔΞ hΔ_mem).dotProduct_mulVec_nonneg z
    simp only [star_trivial, Matrix.add_mulVec, dotProduct_add,
      dotProduct_perturbationCovLMI_mulVec] at hpsd
    have hval : u ⬝ᵥ (ΔΞ *ᵥ v) = -ρ * nv * nu := by
      have hv_mv : Matrix.vecMulVec uhat vhat *ᵥ v = (vhat ⬝ᵥ v) • uhat := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
      have hv_dot : vhat ⬝ᵥ v = nv := by
        dsimp only [vhat]
        rw [smul_dotProduct, smul_eq_mul, ← euclidNorm_sq_eq_dotProduct v]
        change nv⁻¹ * nv ^ 2 = nv
        field_simp [hnv_ne]
      have hu_dot : u ⬝ᵥ uhat = nu := by
        dsimp only [uhat]
        rw [dotProduct_smul, smul_eq_mul, ← euclidNorm_sq_eq_dotProduct u]
        change nu⁻¹ * nu ^ 2 = nu
        field_simp [hnu_ne]
      dsimp only [ΔΞ]
      rw [Matrix.neg_mulVec, Matrix.smul_mulVec, hv_mv, dotProduct_neg, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, hv_dot, hu_dot]
      ring
    change 0 ≤ z ⬝ᵥ Ghat *ᵥ z + 2 * (u ⬝ᵥ (ΔΞ *ᵥ v)) at hpsd
    rw [hval] at hpsd
    linarith

/-- **Petersen's lemma equivalence for the uncertain covariance propagation LMI**: for any
`0 ≤ ρ`, `Ghat + perturbationCovLMI ΔΞ S` is positive semidefinite for every
`ΔΞ ∈ spectralBall n T ρ` if and only if there exists a nonnegative multiplier `0 ≤ lam` such
that `robustCovPropLMI Ghat S ρ lam` is positive semidefinite. -/
theorem posSemidef_add_perturbationCovLMI_iff
    {Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {S : Matrix (Fin T) (Fin n) ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ ΔΞ ∈ spectralBall n T ρ, (Ghat + perturbationCovLMI ΔΞ S).PosSemidef) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (robustCovPropLMI Ghat S ρ lam).PosSemidef := by
  refine ⟨fun hrob ↦ ?_, fun ⟨lam, hlam, hPSD⟩ ↦
    posSemidef_add_perturbationCovLMI_of_robustCovPropLMI hρ hlam hPSD⟩
  have hG0 : Ghat.PosSemidef := by
    have h0mem : (0 : Matrix (Fin n) (Fin T) ℝ) ∈ spectralBall n T ρ := by
      simp [mem_spectralBall_iff, hρ]
    simpa using hrob 0 h0mem
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · refine ⟨0, le_rfl, ?_⟩
    have hblock : robustCovPropLMI Ghat S 0 0 = Matrix.fromBlocks 0 0 0 Ghat := by
      simp [robustCovPropLMI_def]
    rw [hblock, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hHerm : (Matrix.fromBlocks (0 : Matrix (Fin T) (Fin T) ℝ) 0 0 Ghat).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext (t | i) (s | j)
      · rfl
      · rfl
      · rfl
      · exact (Matrix.isHermitian_iff_isSymm.mp hG0.isHermitian).apply i j
    refine ⟨hHerm, fun x ↦ ?_⟩
    rw [← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec]
    simp only [star_trivial, Matrix.zero_mulVec, add_zero, sumElim_dotProduct_sumElim,
      dotProduct_zero, zero_add]
    have hR : (x ∘ Sum.inl ⊕ᵥ x ∘ Sum.inr) ∘ Sum.inr = x ∘ Sum.inr := by ext i; rfl
    rw [hR]
    exact hG0.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨0, le_rfl, ?_⟩
      have hzero : robustCovPropLMI Ghat S ρ 0 = 0 := by
        ext (t | (i | i)) (s | (j | j))
        · simp
        · exact Fin.elim0 j
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact Fin.elim0 i
      rw [hzero]
      exact Matrix.PosSemidef.zero
    · let A : Matrix (Fin T ⊕ (Fin n ⊕ Fin n)) (Fin T ⊕ (Fin n ⊕ Fin n)) ℝ :=
        -Matrix.fromBlocks 0 (ρ • rddcsTheta S) (ρ • (rddcsTheta S)ᵀ) Ghat
      let B : Matrix (Fin T ⊕ (Fin n ⊕ Fin n)) (Fin T ⊕ (Fin n ⊕ Fin n)) ℝ :=
        Matrix.fromBlocks 1 0 0 (-((rddcsPi n)ᵀ * rddcsPi n))
      have hGSymm : Ghat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG0.isHermitian
      have hA_symm : A.IsSymm := by
        dsimp only [A]
        refine Matrix.IsSymm.neg ?_
        ext (t | i) (s | j)
        · rfl
        · simp [Matrix.transpose_apply]
        · simp [Matrix.transpose_apply]
        · exact hGSymm.apply i j
      have hB_symm : B.IsSymm := by
        dsimp only [B]
        ext (t | i) (s | j)
        · simp [Matrix.one_apply, eq_comm]
        · rfl
        · rfl
        · exact (isSymm_transpose_mul_self_rect (rddcsPi n)).neg.apply i j
      have hSlater : ∃ x₀ : Fin T ⊕ (Fin n ⊕ Fin n) → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0 := by
        let i₀ : Fin n := ⟨0, hn_pos⟩
        let z₀ : Fin n ⊕ Fin n → ℝ := (Pi.single i₀ (1 : ℝ)) ⊕ᵥ (0 : Fin n → ℝ)
        refine ⟨(0 : Fin T → ℝ) ⊕ᵥ z₀, ?_⟩
        dsimp only [B]
        rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
        have hL : ((0 : Fin T → ℝ) ⊕ᵥ z₀) ∘ Sum.inl = 0 := by ext t; rfl
        have hR : ((0 : Fin T → ℝ) ⊕ᵥ z₀) ∘ Sum.inr = z₀ := by ext i; rfl
        rw [hL, hR]
        simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add, zero_dotProduct,
          Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        dsimp only [z₀]
        rw [rddcsPi_mulVec_sumElim]
        simp
      have himp : ∀ x : Fin T ⊕ (Fin n ⊕ Fin n) → ℝ, x ⬝ᵥ B *ᵥ x ≤ 0 → x ⬝ᵥ A *ᵥ x ≤ 0 := by
        intro x hxB
        let w : Fin T → ℝ := x ∘ Sum.inl
        let z : Fin n ⊕ Fin n → ℝ := x ∘ Sum.inr
        have hx : x = w ⊕ᵥ z := (Sum.elim_comp_inl_inr x).symm
        have hL : (w ⊕ᵥ z) ∘ Sum.inl = w := by ext t; rfl
        have hR : (w ⊕ᵥ z) ∘ Sum.inr = z := by ext i; rfl
        rw [hx] at hxB ⊢
        have hBq : (w ⊕ᵥ z) ⬝ᵥ B *ᵥ (w ⊕ᵥ z) =
            ‖WithLp.toLp 2 w‖ ^ 2 - ‖WithLp.toLp 2 (rddcsPi n *ᵥ z)‖ ^ 2 := by
          dsimp only [B]
          rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, hL, hR]
          simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
            Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            ← euclidNorm_sq_eq_dotProduct w, ← euclidNorm_sq_eq_dotProduct (rddcsPi n *ᵥ z)]
          ring
        rw [hBq] at hxB
        have hw_le : ‖WithLp.toLp 2 w‖ ≤ ‖WithLp.toLp 2 (rddcsPi n *ᵥ z)‖ := by
          have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ ‖WithLp.toLp 2 (rddcsPi n *ᵥ z)‖ ^ 2 := by
            linarith
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        have hAq : (w ⊕ᵥ z) ⬝ᵥ A *ᵥ (w ⊕ᵥ z) =
            -(2 * ρ * (w ⬝ᵥ (rddcsTheta S *ᵥ z)) + z ⬝ᵥ Ghat *ᵥ z) := by
          dsimp only [A]
          rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.fromBlocks_mulVec,
            sumElim_dotProduct_sumElim, hL, hR]
          simp only [Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul]
          have htr : z ⬝ᵥ (rddcsTheta S)ᵀ *ᵥ w = w ⬝ᵥ (rddcsTheta S *ᵥ z) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
          rw [htr]
          ring
        rw [hAq]
        have hcs : -(w ⬝ᵥ (rddcsTheta S *ᵥ z)) ≤
            ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 (rddcsTheta S *ᵥ z)‖ := by
          have hinner : w ⬝ᵥ (rddcsTheta S *ᵥ z) =
              ⟪WithLp.toLp 2 w, WithLp.toLp 2 (rddcsTheta S *ᵥ z)⟫_ℝ := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          rw [hinner]
          exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hmul1 :
            -(2 * ρ * (w ⬝ᵥ (rddcsTheta S *ᵥ z))) ≤
              2 * ρ * ‖WithLp.toLp 2 (rddcsTheta S *ᵥ z)‖ *
                ‖WithLp.toLp 2 (rddcsPi n *ᵥ z)‖ := by
          calc
            -(2 * ρ * (w ⬝ᵥ (rddcsTheta S *ᵥ z)))
              = 2 * ρ * (-(w ⬝ᵥ (rddcsTheta S *ᵥ z))) := by ring
            _ ≤ 2 * ρ * (‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 (rddcsTheta S *ᵥ z)‖) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
            _ ≤ 2 * ρ * (‖WithLp.toLp 2 (rddcsPi n *ᵥ z)‖ *
                  ‖WithLp.toLp 2 (rddcsTheta S *ᵥ z)‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
            _ = 2 * ρ * ‖WithLp.toLp 2 (rddcsTheta S *ᵥ z)‖ *
                  ‖WithLp.toLp 2 (rddcsPi n *ᵥ z)‖ := by ring
        have hmul2 := norm_mul_bound_of_forall_mem_spectralBall hρ_pos hrob z
        linarith
      obtain ⟨lam, hlam, hLMI⟩ := (Matrix.sLemma_homog_iff hA_symm hB_symm hSlater).mp himp
      refine ⟨lam, hlam, ?_⟩
      rw [Matrix.le_iff, zero_sub] at hLMI
      have heq : -(A - lam • B) = robustCovPropLMI Ghat S ρ lam := by
        dsimp only [A, B]
        ext (t | i) (s | j) <;> simp [sub_eq_add_neg, add_comm]
      rwa [heq] at hLMI

/-- When `0 < T` and `0 ≤ ρ`, `0 ≤ lam` is encoded inside the top-left block `\lambda I_T` of
`robustCovPropLMI Ghat S ρ lam`, yielding the pure LMI equivalence without a separate scalar
sign constraint. -/
theorem posSemidef_add_perturbationCovLMI_iff_of_pos
    {Ghat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {S : Matrix (Fin T) (Fin n) ℝ} {ρ : ℝ} (hT : 0 < T) (hρ : 0 ≤ ρ) :
    (∀ ΔΞ ∈ spectralBall n T ρ, (Ghat + perturbationCovLMI ΔΞ S).PosSemidef) ↔
      ∃ lam : ℝ, (robustCovPropLMI Ghat S ρ lam).PosSemidef := by
  rw [posSemidef_add_perturbationCovLMI_iff hρ]
  exact ⟨fun ⟨lam, _, hPSD⟩ ↦ ⟨lam, hPSD⟩,
    fun ⟨lam, hPSD⟩ ↦ ⟨lam, nonneg_lam_of_posSemidef_robustCovPropLMI hT hPSD, hPSD⟩⟩

end PetersenEquivalence

/-! ### 3. Robust DD-CS Program and Closed-Loop Covariance/Cost Certificates -/

section RobustDDCS

variable {n m T : ℕ}

/-- Feasibility predicate for the tractable robust data-driven covariance steering SDP
(Section 6.3), replacing the true-disturbance LMI `covRelaxationLMI2 (D.X1T - D.Ξ0T)` of
`IsRelaxedDDCSFeasible` with `0 ≤ lamSeq k` and positive semidefiniteness of
`robustCovPropLMI (nominalCovLMI D Ξhat Pξ (Pseq (k + 1)) (Sseq k) (Pseq k))`. -/
def IsRobustDDCSFeasible (D : TrajectoryDataset n m T) (N : ℕ)
    (Ξhat : Matrix (Fin n) (Fin T) ℝ) (Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ)
    (Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ) (lamSeq : ℕ → ℝ) : Prop :=
  (∀ k < N,
    (Pseq k).PosSemidef ∧
    (Yseq k).PosSemidef ∧
    (covRelaxationLMI1 (Pseq k) (Sseq k) (Yseq k)).PosSemidef ∧
    0 ≤ lamSeq k ∧
    (robustCovPropLMI (nominalCovLMI D Ξhat Pξ (Pseq (k + 1)) (Sseq k) (Pseq k))
      (Sseq k) ρ (lamSeq k)).PosSemidef ∧
    Pseq k = D.X0T * Sseq k) ∧
    Pseq 0 = Pi ∧ Pseq N = Pf

/-- Definitional equivalence for `IsRobustDDCSFeasible`. -/
theorem isRobustDDCSFeasible_def (D : TrajectoryDataset n m T) (N : ℕ)
    (Ξhat : Matrix (Fin n) (Fin T) ℝ) (Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ)
    (Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ) (lamSeq : ℕ → ℝ) :
    IsRobustDDCSFeasible D N Ξhat Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq ↔
      (∀ k < N,
        (Pseq k).PosSemidef ∧
        (Yseq k).PosSemidef ∧
        (covRelaxationLMI1 (Pseq k) (Sseq k) (Yseq k)).PosSemidef ∧
        0 ≤ lamSeq k ∧
        (robustCovPropLMI (nominalCovLMI D Ξhat Pξ (Pseq (k + 1)) (Sseq k) (Pseq k))
          (Sseq k) ρ (lamSeq k)).PosSemidef ∧
        Pseq k = D.X0T * Sseq k) ∧
        Pseq 0 = Pi ∧ Pseq N = Pf := by
  rfl

@[simp, grind =]
lemma isRobustDDCSFeasible_iff {D : TrajectoryDataset n m T} {N : ℕ}
    {Ξhat : Matrix (Fin n) (Fin T) ℝ} {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ} {lamSeq : ℕ → ℝ} :
    IsRobustDDCSFeasible D N Ξhat Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq ↔
      (∀ k < N,
        (Pseq k).PosSemidef ∧
        (Yseq k).PosSemidef ∧
        (covRelaxationLMI1 (Pseq k) (Sseq k) (Yseq k)).PosSemidef ∧
        0 ≤ lamSeq k ∧
        (robustCovPropLMI (nominalCovLMI D Ξhat Pξ (Pseq (k + 1)) (Sseq k) (Pseq k))
          (Sseq k) ρ (lamSeq k)).PosSemidef ∧
        Pseq k = D.X0T * Sseq k) ∧
        Pseq 0 = Pi ∧ Pseq N = Pf := by
  rfl

/-- Exact equivalence between existence of multiplier sequence `lamSeq` satisfying
`IsRobustDDCSFeasible` and robust satisfaction of the semi-infinite uncertain covariance LMIs
over `spectralBall n T ρ` for `0 ≤ ρ`. -/
theorem exists_isRobustDDCSFeasible_iff (D : TrajectoryDataset n m T) (N : ℕ)
    (Ξhat : Matrix (Fin n) (Fin T) ℝ) (Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ) (Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    (∃ lamSeq : ℕ → ℝ, IsRobustDDCSFeasible D N Ξhat Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq) ↔
      (∀ k < N,
        (Pseq k).PosSemidef ∧
        (Yseq k).PosSemidef ∧
        (covRelaxationLMI1 (Pseq k) (Sseq k) (Yseq k)).PosSemidef ∧
        (∀ ΔΞ ∈ spectralBall n T ρ,
          (nominalCovLMI D Ξhat Pξ (Pseq (k + 1)) (Sseq k) (Pseq k) +
            perturbationCovLMI ΔΞ (Sseq k)).PosSemidef) ∧
        Pseq k = D.X0T * Sseq k) ∧
        Pseq 0 = Pi ∧ Pseq N = Pf := by
  classical
  constructor
  · rintro ⟨lamSeq, hstep, h0, hN⟩
    refine ⟨fun k hk ↦ ?_, h0, hN⟩
    rcases hstep k hk with ⟨hP, hY, hLMI1, hlam, hLMI2, hX0⟩
    exact ⟨hP, hY, hLMI1,
      posSemidef_add_perturbationCovLMI_of_robustCovPropLMI hρ hlam hLMI2, hX0⟩
  · rintro ⟨hstep, h0, hN⟩
    have hex : ∀ k : ℕ, ∃ lam : ℝ, k < N →
        0 ≤ lam ∧
        (robustCovPropLMI (nominalCovLMI D Ξhat Pξ (Pseq (k + 1)) (Sseq k) (Pseq k))
          (Sseq k) ρ lam).PosSemidef := fun k ↦ by
      by_cases hk : k < N
      · obtain ⟨lam, hlam, hPSD⟩ :=
          (posSemidef_add_perturbationCovLMI_iff hρ).mp (hstep k hk).2.2.2.1
        exact ⟨lam, fun _ ↦ ⟨hlam, hPSD⟩⟩
      · exact ⟨0, fun h ↦ False.elim (hk h)⟩
    choose lamSeq hlamSeq using hex
    refine ⟨lamSeq, fun k hk ↦ ?_, h0, hN⟩
    rcases hstep k hk with ⟨hP, hY, hLMI1, _, hX0⟩
    rcases hlamSeq k hk with ⟨hlam, hPSD⟩
    exact ⟨hP, hY, hLMI1, hlam, hPSD, hX0⟩

/-- Whenever `D.noiseEstError ∈ spectralBall n T ρ`, any feasible solution of the robust DD-CS
SDP built around the MLE noise estimate `D.mleNoiseEst` is feasible for the true-disturbance
relaxed DD-CS SDP `IsRelaxedDDCSFeasible`. -/
theorem IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_spectralBall
    {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ} {lamSeq : ℕ → ℝ}
    (hfeas : IsRobustDDCSFeasible D N D.mleNoiseEst Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq)
    (herr : D.noiseEstError ∈ spectralBall n T ρ) :
    IsRelaxedDDCSFeasible D N Pξ Pi Pf Pseq Sseq Yseq := by
  have hρ : 0 ≤ ρ :=
    (Matrix.spectralNorm_nonneg D.noiseEstError).trans ((mem_spectralBall_iff ρ _).mp herr)
  have hsum : D.mleNoiseEst + D.noiseEstError = D.Ξ0T := by
    rw [TrajectoryDataset.noiseEstError_def, add_sub_cancel]
  rw [isRelaxedDDCSFeasible_iff]
  rcases isRobustDDCSFeasible_iff.mp hfeas with ⟨hstep, h0, hN⟩
  refine ⟨fun k hk ↦ ?_, h0, hN⟩
  rcases hstep k hk with ⟨hP, hY, hLMI1, hlam, hrobLMI, hX0⟩
  have hpert :=
    posSemidef_add_perturbationCovLMI_of_robustCovPropLMI hρ hlam hrobLMI D.noiseEstError herr
  rw [nominalCovLMI_add_perturbationCovLMI, hsum] at hpert
  exact ⟨hP, hY, hLMI1, hpert, hX0⟩

/-- **Robust DD-CS state covariance trajectory certificate**: under `D.IsRealizationOf A B`,
`Pi.PosDef`, `Pξ.PosDef`, `IsRobustDDCSFeasible` at `D.mleNoiseEst`, and
`D.noiseEstError ∈ spectralBall n T ρ`, the recovered feedback gains
`K_k = D.U0T * (Sseq k * (Pseq k)⁻¹)` guarantee `covTrajectory A B Pξ Pi Kseq k ≤ Pseq k` for
every `k ≤ N`. -/
theorem covTrajectory_le_of_isRobustDDCSFeasible {D : TrajectoryDataset n m T} {N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ} {lamSeq : ℕ → ℝ}
    (hR : D.IsRealizationOf A B) (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRobustDDCSFeasible D N D.mleNoiseEst Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq)
    (herr : D.noiseEstError ∈ spectralBall n T ρ) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)
    ∀ k ≤ N, covTrajectory A B Pξ Pi Kseq k ≤ Pseq k :=
  covTrajectory_le_of_isRelaxedDDCSFeasible hR hPi hPξ
    (hfeas.isRelaxedDDCSFeasible_of_mem_spectralBall herr)

/-- **Robust DD-CS terminal covariance certificate**: under `D.IsRealizationOf A B`,
`Pi.PosDef`, `Pξ.PosDef`, `IsRobustDDCSFeasible` at `D.mleNoiseEst`, and
`D.noiseEstError ∈ spectralBall n T ρ`, the true terminal covariance at step `N` satisfies
`covTrajectory A B Pξ Pi Kseq N ≤ Pf`. -/
theorem covTrajectory_horizon_le_of_isRobustDDCSFeasible {D : TrajectoryDataset n m T} {N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ} {lamSeq : ℕ → ℝ}
    (hR : D.IsRealizationOf A B) (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRobustDDCSFeasible D N D.mleNoiseEst Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq)
    (herr : D.noiseEstError ∈ spectralBall n T ρ) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)
    covTrajectory A B Pξ Pi Kseq N ≤ Pf :=
  covTrajectory_horizon_le_of_isRelaxedDDCSFeasible hR hPi hPξ
    (hfeas.isRelaxedDDCSFeasible_of_mem_spectralBall herr)

/-- **Robust DD-CS cost certificate**: for `Q_k \succeq 0` and `R_k \succ 0`, any feasible
solution of `IsRobustDDCSFeasible` at `D.mleNoiseEst` with
`D.noiseEstError ∈ spectralBall n T ρ` guarantees that the true closed-loop covariance cost
under `K_k = D.U0T * (Sseq k * (Pseq k)⁻¹)` is bounded above by `covCost N Q R Pseq Kseq` and
by `relaxedCovCost N Q R D.U0T Pseq Yseq`. -/
theorem relaxedCovCost_certificate_of_isRobustDDCSFeasible
    {D : TrajectoryDataset n m T} {N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ} {lamSeq : ℕ → ℝ}
    (hR_sys : D.IsRealizationOf A B) (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsRobustDDCSFeasible D N D.mleNoiseEst Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq)
    (herr : D.noiseEstError ∈ spectralBall n T ρ)
    {Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {R : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ k < N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)
    let Ptrue := covTrajectory A B Pξ Pi Kseq
    covCost N Q R Ptrue Kseq ≤ covCost N Q R Pseq Kseq ∧
      covCost N Q R Pseq Kseq ≤ relaxedCovCost N Q R D.U0T Pseq Yseq :=
  relaxedCovCost_certificate hR_sys hPi hPξ
    (hfeas.isRelaxedDDCSFeasible_of_mem_spectralBall herr) hQ hR

end RobustDDCS

/-! ### 4. Non-Vacuity Witness on `Fin 2` -/

section Witness

/-- Concrete two-dimensional (`n = 2, m = 2, T = 2, N = 1`) non-vacuity witness for
`robustCovPropLMI` and `IsRobustDDCSFeasible`: constructs a genuine nonzero 2D LTI plant
`(A, B)`, trajectory dataset `D` realizing `(A, B)` with nonzero process noise, positive
definite `Pi` and `Pξ`, positive ambiguity radius `ρ > 0`, and feasible sequences
`(Pseq, Sseq, Yseq, lamSeq)` satisfying `IsRobustDDCSFeasible` and certifying
`covTrajectory A B Pξ Pi Kseq 1 ≤ Pf`. -/
theorem exists_robustDDCS_fin_two_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (D : TrajectoryDataset 2 2 2)
      (Pξ Pi Pf : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ)
      (Pseq Sseq Yseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (lamSeq : ℕ → ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ 0 < ρ ∧ Pi.PosDef ∧ Pξ.PosDef ∧
      D.IsRealizationOf A B ∧
      D.noiseEstError ∈ spectralBall 2 2 ρ ∧
      IsRobustDDCSFeasible D 1 D.mleNoiseEst Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq ∧
      covTrajectory A B Pξ Pi (fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)) 1 ≤ Pf := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let uData : Fin 2 → Fin 2 → ℝ := fun k ↦ if k = 0 then ![-3 / 4, 1] else ![0, -1 / 2]
  let xData : Fin 3 → Fin 2 → ℝ := fun k ↦
    if k.val = 0 then ![1, 0] else if k.val = 1 then ![0, 1] else ![0, 0]
  let ξData : Fin 2 → Fin 2 → ℝ := fun k ↦ if k = 0 then ![1 / 4, 0] else ![0, 0]
  let D : TrajectoryDataset 2 2 2 := ⟨uData, xData, ξData⟩
  let Pξ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Pi : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Pf : Matrix (Fin 2) (Fin 2) ℝ := (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let ρ : ℝ := 1 / 2
  let Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then Pi else Pf
  let Sseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let Yseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let lamSeq : ℕ → ℝ := fun _ ↦ 1
  have hA_ne : A ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [A] at h00
  have hB_ne : B ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [B] at h00
  have hPi : Pi.PosDef := Matrix.PosDef.one
  have hPξ : Pξ.PosDef := Matrix.PosDef.one
  have hX0T : D.X0T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, xData, TrajectoryDataset.X0T_apply]
  have hSmat_inj : Function.Injective D.Smat.mulVec := by
    intro v w hvw
    ext i
    have hi := congrFun hvw (Sum.inr i)
    have hrow : ∀ x : Fin 2 → ℝ, (D.Smat *ᵥ x) (Sum.inr i) = (D.X0T *ᵥ x) i := fun x ↦ by
      simp [Matrix.mulVec, dotProduct]
    rw [hrow v, hrow w, hX0T, Matrix.one_mulVec, Matrix.one_mulVec] at hi
    exact hi
  have hNull0 : D.dataNullProj = 0 := by
    rw [TrajectoryDataset.dataNullProj_def, Matrix.pinv_eq_of_mulVec_injective hSmat_inj]
    have hUnit : IsUnit (D.Smatᴴ * D.Smat) :=
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective D.Smat).mpr hSmat_inj
    have hdet : IsUnit (D.Smatᴴ * D.Smat).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, sub_self]
  have hmle0 : D.mleNoiseEst = 0 := by
    rw [TrajectoryDataset.mleNoiseEst_def, hNull0, Matrix.mul_zero]
  have hReal : D.IsRealizationOf A B := by
    intro k
    fin_cases k
    · ext i
      fin_cases i <;>
        norm_num [D, A, B, uData, xData, ξData, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext i
      fin_cases i <;>
        norm_num [D, A, B, uData, xData, ξData, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have herr : D.noiseEstError ∈ spectralBall 2 2 ρ := by
    rw [mem_spectralBall_iff, TrajectoryDataset.noiseEstError_def, hmle0, sub_zero]
    refine (Matrix.spectralNorm_le_iff (by norm_num [ρ])).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hc0 : (D.Ξ0T.toEuclideanLin x).ofLp 0 = (1 / 4 : ℝ) * x.ofLp 0 := by
      change (D.Ξ0T *ᵥ x.ofLp) 0 = _
      simp [D, ξData, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hc1 : (D.Ξ0T.toEuclideanLin x).ofLp 1 = 0 := by
      change (D.Ξ0T *ᵥ x.ofLp) 1 = _
      simp [D, ξData, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hc0, hc1]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hLMI1 : (covRelaxationLMI1 Pi (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [posSemidef_covRelaxationLMI1_iff hPi]
    simp [Pi]
  have hX1T : ∀ v : Fin 2 → ℝ, (D.X1T *ᵥ v) 0 = 0 ∧ (D.X1T *ᵥ v) 1 = v 0 := fun v ↦ by
    constructor
    · simp [D, xData, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [D, xData, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hRobLMI :
      (robustCovPropLMI (nominalCovLMI D D.mleNoiseEst Pξ Pf 1 Pi)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ρ 1).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hHerm :
        (robustCovPropLMI (nominalCovLMI D D.mleNoiseEst Pξ Pf 1 Pi)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ρ 1).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext (t | (i | i)) (s | (j | j)) <;>
        simp [Pξ, Pf, Pi, hmle0, Matrix.mul_apply, Matrix.one_apply,
          Matrix.transpose_apply, eq_comm]
    refine ⟨hHerm, fun x ↦ ?_⟩
    let w : Fin 2 → ℝ := x ∘ Sum.inl
    let z : Fin 2 ⊕ Fin 2 → ℝ := x ∘ Sum.inr
    let z₁ : Fin 2 → ℝ := z ∘ Sum.inl
    let z₂ : Fin 2 → ℝ := z ∘ Sum.inr
    have hx : x = w ⊕ᵥ z := (Sum.elim_comp_inl_inr x).symm
    have hz : z = z₁ ⊕ᵥ z₂ := (Sum.elim_comp_inl_inr z).symm
    rw [hx]
    simp only [star_trivial, dotProduct_robustCovPropLMI_mulVec]
    rw [hz, rddcsTheta_mulVec_sumElim, rddcsPi_mulVec_sumElim, Matrix.one_mulVec]
    have hnom : (z₁ ⊕ᵥ z₂) ⬝ᵥ nominalCovLMI D D.mleNoiseEst Pξ Pf 1 Pi *ᵥ (z₁ ⊕ᵥ z₂) =
        7 * (z₁ ⬝ᵥ z₁) + 2 * (z₁ 1 * z₂ 0) + z₂ ⬝ᵥ z₂ := by
      rw [nominalCovLMI_def, hmle0, sub_zero, covRelaxationLMI2_def, Matrix.fromBlocks_mulVec,
        sumElim_dotProduct_sumElim]
      have hL : (z₁ ⊕ᵥ z₂) ∘ Sum.inl = z₁ := by ext i; rfl
      have hR : (z₁ ⊕ᵥ z₂) ∘ Sum.inr = z₂ := by ext i; rfl
      rw [hL, hR]
      simp only [Pf, Pξ, Pi, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have htr : z₂ ⬝ᵥ D.X1Tᵀ *ᵥ z₁ = z₁ ⬝ᵥ D.X1T *ᵥ z₂ := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      have hval : z₁ ⬝ᵥ D.X1T *ᵥ z₂ = z₁ 1 * z₂ 0 := by
        simp only [dotProduct, Fin.sum_univ_two, (hX1T z₂).1, (hX1T z₂).2, mul_zero, zero_add]
      rw [htr, hval]
      ring
    rw [hnom, dotProduct_neg]
    simp only [dotProduct, Fin.sum_univ_two, ρ]
    nlinarith [sq_nonneg (w 0 - z₂ 0 / 2), sq_nonneg (w 1 - z₂ 1 / 2),
      sq_nonneg (z₁ 1 + z₂ 0 / 2), sq_nonneg (z₁ 0), sq_nonneg (z₁ 1),
      sq_nonneg (z₂ 0), sq_nonneg (z₂ 1)]
  have hfeas : IsRobustDDCSFeasible D 1 D.mleNoiseEst Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq := by
    rw [isRobustDDCSFeasible_iff]
    refine ⟨fun k hk ↦ ?_, rfl, rfl⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    refine ⟨hPi.posSemidef, Matrix.PosDef.one.posSemidef, hLMI1, zero_le_one, hRobLMI, ?_⟩
    simp [Pseq, Sseq, Pi, hX0T]
  exact ⟨A, B, D, Pξ, Pi, Pf, ρ, Pseq, Sseq, Yseq, lamSeq, hA_ne, hB_ne, by norm_num [ρ],
    hPi, hPξ, hReal, herr, hfeas,
    covTrajectory_horizon_le_of_isRobustDDCSFeasible hReal hPi hPξ hfeas herr⟩

end Witness

end Papers.arxiv_2408_02777
