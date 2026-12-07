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

public import Papers.arxiv_2408_02777.ProblemFormulation
public import Papers.arxiv_2408_02777.DirectCovarianceSteering

/-!
# Parametric Uncertainty DD-CS (`arXiv:2408.02777`, Sections 7.1–7.2)

This module formalizes the deterministic parametric-uncertainty covariance steering equations,
SDP relaxations, and closed-loop certificates in Section 7 (`sec:PUDDCS`) of Joshua Pilipovsky
and Panagiotis Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"*
(`arXiv:2408.02777v1`, `main_revision_v2.tex`) under standard Lean
axioms:

1. **Pseudoinverse partition & error decomposition** (`Section 7.1`): `TrajectoryDataset.puS1`,
   `TrajectoryDataset.puS2`, `TrajectoryDataset.puTau`, `TrajectoryDataset.puSigma`, exact
   expansions of `B - D.ceEstB` and `A - D.ceEstA`, and `puDynamics2_repaired_eq`.
2. **Deterministic PU moment equations, SDP relaxations & certificates** (`eq:PU_relaxation1`,
   `eq:PU_relaxation2`, `eq:PUconvexProblem`): `puNominalCovStep`, `puDeltaCov1`, `puDeltaCov2`,
   `puCovStep`, `puFeedbackCovStep`, `puRelaxedCovStep`, `puCovTrajectory`, `puRelaxedCost`, Schur
   complement equivalences for `puRelaxationLMI1` and `puRelaxationLMI2`, `IsPUDDCSRelaxedFeasible`,
   positive definiteness of every `Pseq k`, closed-loop PU covariance and cost certificates, and
   the non-degenerate `Fin 2` feasibility witness `exists_puDDCSRelaxedFeasible_fin_two_witness`.

## Main declarations

- Pseudoinverse partition & error decomposition: `TrajectoryDataset.puS1`,
  `TrajectoryDataset.puS2`, `TrajectoryDataset.puTau`, `TrajectoryDataset.puSigma`,
  `TrajectoryDataset.fromCols_puS1_puS2`, `TrajectoryDataset.puDeltaA`,
  `TrajectoryDataset.puDeltaB`, `TrajectoryDataset.puDeltaA_eq_neg_mul`,
  `TrajectoryDataset.puDeltaB_eq_neg_mul`, `TrajectoryDataset.puDeltaA_mulVec`,
  `TrajectoryDataset.puDeltaB_mulVec`,
  `TrajectoryDataset.IsRealizationOf.puModelEstError_eq_neg_mul_pinv`,
  `TrajectoryDataset.IsRealizationOf.sub_ceEstB_eq_puDeltaB`,
  `TrajectoryDataset.IsRealizationOf.sub_ceEstA_eq_puDeltaA`, `puDynamics2_repaired_eq`,
  `puDynamics2_swapped_erratum_counterexample`.
- Deterministic PU covariance & SDP relaxation: `puNominalCovStep`, `puDeltaCov1`,
  `puDeltaCov2`, `puCovStep`, `puFeedbackCovStep`, `puRelaxedCovStep`, `puCovTrajectory`,
  `puRelaxedCost`, `puRelaxedCost_eq_meanCost_add`, `puRelaxationLMI1`,
  `posSemidef_puRelaxationLMI1_iff`, `puRelaxationLMI2`, `posSemidef_puRelaxationLMI2_iff`,
  `posSemidef_puRelaxationLMI2_iff_quadOverLin`, `IsPUDDCSRelaxedFeasible`,
  `puNominalCovStep_feedback_eq`, `puDeltaCov1_feedback_term_eq`, `puFeedbackCovStep_mono`,
  `puFeedbackCovStep_le_puRelaxedCovStep`, `IsPUDDCSRelaxedFeasible.posDef_P`,
  `IsPUDDCSRelaxedFeasible.puCovTrajectory_le`,
  `IsPUDDCSRelaxedFeasible.puCovTrajectory_horizon_le`,
  `IsPUDDCSRelaxedFeasible.puCost_certificate`,
  `exists_puDDCSRelaxedFeasible_fin_two_witness`.

## Source correspondence

Source paper in `main_revision_v2.tex`:
- `\label{sec:PUDDCS}`:
  `TrajectoryDataset.puS1`, `TrajectoryDataset.puS2`, `TrajectoryDataset.puTau`,
  `TrajectoryDataset.puSigma`, `TrajectoryDataset.puDeltaA`, `TrajectoryDataset.puDeltaB`,
  `TrajectoryDataset.IsRealizationOf.sub_ceEstB_eq_puDeltaB`,
  `TrajectoryDataset.IsRealizationOf.sub_ceEstA_eq_puDeltaA`, `puDynamics2_repaired_eq`,
  `puDynamics2_swapped_erratum_counterexample`.
- `\label{eq:PU_cov_dynamics}`, `\label{prob:PU-DD-DS}`: `puNominalCovStep`, `puDeltaCov1`,
  `puDeltaCov2`, `puCovStep`, `puFeedbackCovStep`, `puCovTrajectory`.
- `\label{eq:PU_relaxation1}`, `\label{eq:mean_cov_constraints}`: `puRelaxedCovStep`,
  `puRelaxedCost`, `puRelaxationLMI1`, `posSemidef_puRelaxationLMI1_iff`, `puRelaxationLMI2`,
  `posSemidef_puRelaxationLMI2_iff`, `IsPUDDCSRelaxedFeasible`,
  `IsPUDDCSRelaxedFeasible.posDef_P`, `IsPUDDCSRelaxedFeasible.puCovTrajectory_le`,
  `IsPUDDCSRelaxedFeasible.puCovTrajectory_horizon_le`,
  `IsPUDDCSRelaxedFeasible.puCost_certificate`,
  `exists_puDDCSRelaxedFeasible_fin_two_witness`.

## Formalization Notes

- **Equation `eq:PU_dynamics_2`** (`main_revision_v2.tex`, lines 1542–1544): the paper defines
  $\tau_i \in \mathbb{R}^m$ as the $i$-th row of $\mathcal{S}_1$ and $\sigma_i \in \mathbb{R}^n$ as
  the $i$-th row of $\mathcal{S}_2$ in $\mathcal{S}^\dagger = [\mathcal{S}_1\ \mathcal{S}_2]$, but
  `eq:PU_dynamics_2` swaps $\tau_i$ and $\sigma_i$, writing
  $(\hat{A} - \sum_i \xi_i^{(d)} \tau_i^\top) x_k + (\hat{B} - \sum_i \xi_i^{(d)} \sigma_i^\top) u_k
  + \xi_k$. This is ill-typed when $m \ne n$ and false in general even when $m = n$
  (`puDynamics2_swapped_erratum_counterexample`); swapping back to $\sigma_i$ with $x_k$ and
  $\tau_i$ with $u_k$ restores the exact identity (`puDynamics2_repaired_eq`) consistent with
  `eq:PU_cov_dynamics`.
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix
open scoped MatrixOrder

/-! ### 1. Partition of `S^\dagger`, Error Expansion, and Erratum on `eq:PU_dynamics_2` -/

section PseudoinversePartition

namespace TrajectoryDataset

variable {n m T : ℕ}

/-- First block $\mathcal{S}_1 \in \mathbb{R}^{T \times m}$ of $\mathcal{S}^\dagger =
[\mathcal{S}_1 \ \mathcal{S}_2]$. -/
noncomputable def puS1 (D : TrajectoryDataset n m T) : Matrix (Fin T) (Fin m) ℝ :=
  D.Smat.pinv.submatrix id Sum.inl

/-- Definitional expansion of `TrajectoryDataset.puS1`. -/
theorem puS1_def (D : TrajectoryDataset n m T) :
    D.puS1 = D.Smat.pinv.submatrix id Sum.inl := by rfl

@[simp, grind =]
lemma puS1_apply (D : TrajectoryDataset n m T) (i : Fin T) (j : Fin m) :
    D.puS1 i j = D.Smat.pinv i (Sum.inl j) := by rfl

/-- Second block $\mathcal{S}_2 \in \mathbb{R}^{T \times n}$ of $\mathcal{S}^\dagger =
[\mathcal{S}_1 \ \mathcal{S}_2]$. -/
noncomputable def puS2 (D : TrajectoryDataset n m T) : Matrix (Fin T) (Fin n) ℝ :=
  D.Smat.pinv.submatrix id Sum.inr

/-- Definitional expansion of `TrajectoryDataset.puS2`. -/
theorem puS2_def (D : TrajectoryDataset n m T) :
    D.puS2 = D.Smat.pinv.submatrix id Sum.inr := by rfl

@[simp, grind =]
lemma puS2_apply (D : TrajectoryDataset n m T) (i : Fin T) (j : Fin n) :
    D.puS2 i j = D.Smat.pinv i (Sum.inr j) := by rfl

/-- Row vector $\tau_i \in \mathbb{R}^m$ given by the $i$-th row of $\mathcal{S}_1$. -/
noncomputable def puTau (D : TrajectoryDataset n m T) (i : Fin T) : Fin m → ℝ :=
  fun j ↦ D.puS1 i j

/-- Definitional expansion of `TrajectoryDataset.puTau`. -/
theorem puTau_def (D : TrajectoryDataset n m T) (i : Fin T) :
    D.puTau i = fun j ↦ D.puS1 i j := by rfl

@[simp, grind =]
lemma puTau_apply (D : TrajectoryDataset n m T) (i : Fin T) (j : Fin m) :
    D.puTau i j = D.puS1 i j := by rfl

/-- Row vector $\sigma_i \in \mathbb{R}^n$ given by the $i$-th row of $\mathcal{S}_2$. -/
noncomputable def puSigma (D : TrajectoryDataset n m T) (i : Fin T) : Fin n → ℝ :=
  fun j ↦ D.puS2 i j

/-- Definitional expansion of `TrajectoryDataset.puSigma`. -/
theorem puSigma_def (D : TrajectoryDataset n m T) (i : Fin T) :
    D.puSigma i = fun j ↦ D.puS2 i j := by rfl

@[simp, grind =]
lemma puSigma_apply (D : TrajectoryDataset n m T) (i : Fin T) (j : Fin n) :
    D.puSigma i j = D.puS2 i j := by rfl

/-- Block concatenation identity $[\mathcal{S}_1 \ \mathcal{S}_2] = \mathcal{S}^\dagger$. -/
@[simp]
theorem fromCols_puS1_puS2 (D : TrajectoryDataset n m T) :
    Matrix.fromCols D.puS1 D.puS2 = D.Smat.pinv := by
  ext i (j | j) <;> simp [puS1_apply, puS2_apply]

/-- State-matrix uncertainty $\Delta A(\Xi) = -\sum_{i=0}^{T-1} \xi_i \sigma_i^\top$. -/
noncomputable def puDeltaA (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(∑ i : Fin T, Matrix.vecMulVec (fun r ↦ Ξ r i) (D.puSigma i))

/-- Definitional expansion of `TrajectoryDataset.puDeltaA`. -/
theorem puDeltaA_def (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.puDeltaA Ξ = -(∑ i : Fin T, Matrix.vecMulVec (fun r ↦ Ξ r i) (D.puSigma i)) := by rfl

@[simp, grind =]
lemma puDeltaA_apply (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (r c : Fin n) : D.puDeltaA Ξ r c = -∑ i : Fin T, Ξ r i * D.puSigma i c := by
  simp [puDeltaA_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Input-matrix uncertainty $\Delta B(\Xi) = -\sum_{i=0}^{T-1} \xi_i \tau_i^\top$. -/
noncomputable def puDeltaB (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  -(∑ i : Fin T, Matrix.vecMulVec (fun r ↦ Ξ r i) (D.puTau i))

/-- Definitional expansion of `TrajectoryDataset.puDeltaB`. -/
theorem puDeltaB_def (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.puDeltaB Ξ = -(∑ i : Fin T, Matrix.vecMulVec (fun r ↦ Ξ r i) (D.puTau i)) := by rfl

@[simp, grind =]
lemma puDeltaB_apply (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (r : Fin n) (c : Fin m) : D.puDeltaB Ξ r c = -∑ i : Fin T, Ξ r i * D.puTau i c := by
  simp [puDeltaB_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Matrix-product form $\Delta A(\Xi) = -\Xi \mathcal{S}_2$. -/
theorem puDeltaA_eq_neg_mul (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.puDeltaA Ξ = -(Ξ * D.puS2) := by
  ext r c; simp [Matrix.mul_apply]

/-- Matrix-product form $\Delta B(\Xi) = -\Xi \mathcal{S}_1$. -/
theorem puDeltaB_eq_neg_mul (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.puDeltaB Ξ = -(Ξ * D.puS1) := by
  ext r c; simp [Matrix.mul_apply]

/-- Action of $\Delta A(\Xi)$ on a vector:
$\Delta A(\Xi) x = -\sum_{i=0}^{T-1} (\sigma_i^\top x) \xi_i$. -/
theorem puDeltaA_mulVec (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (x : Fin n → ℝ) :
    D.puDeltaA Ξ *ᵥ x = -∑ i : Fin T, (D.puSigma i ⬝ᵥ x) • (fun r ↦ Ξ r i) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, puDeltaA_apply, Pi.neg_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

/-- Action of $\Delta B(\Xi)$ on a vector:
$\Delta B(\Xi) u = -\sum_{i=0}^{T-1} (\tau_i^\top u) \xi_i$. -/
theorem puDeltaB_mulVec (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (u : Fin m → ℝ) :
    D.puDeltaB Ξ *ᵥ u = -∑ i : Fin T, (D.puTau i ⬝ᵥ u) • (fun r ↦ Ξ r i) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, puDeltaB_apply, Pi.neg_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

/-- Under `D.IsRealizationOf A B` and `D.HasPEData`, the certainty-equivalence model error
satisfies $[\Delta B \ \Delta A] = -\Xi_{0,T} \mathcal{S}^\dagger$. -/
theorem IsRealizationOf.puModelEstError_eq_neg_mul_pinv {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    D.modelEstError A B = -(D.Ξ0T * D.Smat.pinv) := by
  have hBA : Matrix.fromCols B A = (D.X1T - D.Ξ0T) * D.Smat.pinv := by
    rw [hR.X1T_sub_Ξ0T_eq, Matrix.mul_assoc, hPE.Smat_mul_pinv, Matrix.mul_one]
  rw [D.modelEstError_def, hBA, D.ceSystemEst_def, Matrix.sub_mul]
  abel

/-- Outer-product expansion of the CE input-matrix error:
$B - \hat{B} = -\sum_{i=0}^{T-1} \xi_i^{(d)} \tau_i^\top$. -/
theorem IsRealizationOf.sub_ceEstB_eq_puDeltaB {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    B - D.ceEstB = -(∑ i : Fin T, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puTau i)) := by
  rw [← D.puDeltaB_def D.Ξ0T, D.puDeltaB_eq_neg_mul]
  ext r c
  simpa [TrajectoryDataset.modelEstError_def, TrajectoryDataset.ceEstB_def,
    Matrix.mul_apply, TrajectoryDataset.puS1_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ ↦ M r (Sum.inl c))
      (hR.puModelEstError_eq_neg_mul_pinv hPE)

/-- Outer-product expansion of the CE state-matrix error:
$A - \hat{A} = -\sum_{i=0}^{T-1} \xi_i^{(d)} \sigma_i^\top$. -/
theorem IsRealizationOf.sub_ceEstA_eq_puDeltaA {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    A - D.ceEstA = -(∑ i : Fin T, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puSigma i)) := by
  rw [← D.puDeltaA_def D.Ξ0T, D.puDeltaA_eq_neg_mul]
  ext r c
  simpa [TrajectoryDataset.modelEstError_def, TrajectoryDataset.ceEstA_def,
    Matrix.mul_apply, TrajectoryDataset.puS2_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ ↦ M r (Sum.inr c))
      (hR.puModelEstError_eq_neg_mul_pinv hPE)

end TrajectoryDataset

/-- Repaired `eq:PU_dynamics_2`: pairing $\sigma_i$ with $x_k$ and $\tau_i$ with $u_k$ recovers
the exact true dynamics $A x_k + B u_k + \xi_k$ for all dimensions `n, m, T`. -/
theorem puDynamics2_repaired_eq {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) (x ξ : Fin n → ℝ) (u : Fin m → ℝ) :
    ltiNextState
        (D.ceEstA - ∑ i : Fin T, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puSigma i))
        (D.ceEstB - ∑ i : Fin T, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puTau i)) x u ξ =
      ltiNextState A B x u ξ := by
  have hA : D.ceEstA - ∑ i : Fin T, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puSigma i) = A := by
    rw [sub_eq_add_neg, ← hR.sub_ceEstA_eq_puDeltaA hPE, add_sub_cancel]
  have hB : D.ceEstB - ∑ i : Fin T, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puTau i) = B := by
    rw [sub_eq_add_neg, ← hR.sub_ceEstB_eq_puDeltaB hPE, add_sub_cancel]
  rw [hA, hB]

private def samplePUA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

private def samplePUB : Matrix (Fin 2) (Fin 2) ℝ := 1

private def samplePUuData : Fin 4 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1], ![0, 0], ![0, 0] ]

private def samplePUxData : Fin 5 → Fin 2 → ℝ :=
  ![ ![0, 0], ![1, 0], ![2, 1], ![3, 1], ![4, 1] ]

private def samplePUξData : Fin 4 → Fin 2 → ℝ := ![ ![0, 0], ![1, 0], ![0, 0], ![0, 0] ]

private def samplePUD : TrajectoryDataset 2 2 4 :=
  ⟨samplePUuData, samplePUxData, samplePUξData⟩

private def samplePUSinv : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℝ := Matrix.of fun k j ↦
  match (k : ℕ), j with
  | 0, Sum.inl 0 => 1 | 1, Sum.inl 1 => 1
  | 2, Sum.inl 1 => 1 | 2, Sum.inr 0 => -1 | 2, Sum.inr 1 => 3
  | 3, Sum.inl 1 => -1 | 3, Sum.inr 0 => 1 | 3, Sum.inr 1 => -2
  | _, _ => 0

private lemma samplePU_isControllable : Matrix.IsControllable samplePUA samplePUB := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  exact fun v _ ↦ by
    simpa [samplePUB] using Matrix.mulVec_mem_reachableSubmodule samplePUA samplePUB v

private lemma samplePU_isRealizationOf : samplePUD.IsRealizationOf samplePUA samplePUB :=
  fun k ↦ by
    fin_cases k <;> ext i <;> fin_cases i <;>
      simp [samplePUD, samplePUA, samplePUB, samplePUuData, samplePUxData, samplePUξData,
        Matrix.vecHead, Matrix.vecTail] <;> norm_num

private lemma samplePU_Smat_mul_Sinv : samplePUD.Smat * samplePUSinv = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [samplePUSinv, samplePUD, TrajectoryDataset.Smat_def, samplePUuData, samplePUxData,
      Matrix.mul_apply, Fin.sum_univ_four]

private lemma samplePU_Sinv_mul_Smat : samplePUSinv * samplePUD.Smat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [samplePUSinv, samplePUD, TrajectoryDataset.Smat_def, samplePUuData, samplePUxData,
      Matrix.mul_apply]

private lemma samplePU_hasPEData : samplePUD.HasPEData := by
  rw [TrajectoryDataset.hasPEData_iff]
  simpa [Fintype.card_sum, Fintype.card_fin] using
    (Matrix.rank_eq_card_iff_vecMul_injective samplePUD.Smat).mpr fun v₁ v₂ hv ↦ by
      simpa [Matrix.vecMul_vecMul, samplePU_Smat_mul_Sinv, Matrix.vecMul_one] using
        congrArg (fun w ↦ w ᵥ* samplePUSinv) hv

private lemma samplePU_pinv_eq : samplePUD.Smat.pinv = samplePUSinv := by
  rw [← Matrix.one_mul samplePUD.Smat.pinv, ← samplePU_Sinv_mul_Smat, Matrix.mul_assoc,
    samplePU_hasPEData.Smat_mul_pinv, Matrix.mul_one]

private lemma samplePU_ceEstA_01 : samplePUD.ceEstA 0 1 = 1 := by
  have hp1 : ∀ j, samplePUD.puSigma 1 j = 0 := fun j ↦ by
    fin_cases j <;> norm_num [TrajectoryDataset.puSigma_apply, TrajectoryDataset.puS2_apply,
      samplePU_pinv_eq, samplePUSinv]
  have hξ0 : ∀ r : Fin 2, samplePUD.Ξ0T r 0 = 0 := fun r ↦ by
    fin_cases r <;> norm_num [samplePUD, samplePUξData]
  have hξ2 : ∀ r : Fin 2, samplePUD.Ξ0T r 2 = 0 := fun r ↦ by
    fin_cases r <;> norm_num [samplePUD, samplePUξData]
  have hξ3 : ∀ r : Fin 2, samplePUD.Ξ0T r 3 = 0 := fun r ↦ by
    fin_cases r <;> norm_num [samplePUD, samplePUξData]
  have hsub := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
    (samplePU_isRealizationOf.sub_ceEstA_eq_puDeltaA samplePU_hasPEData)
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Fin.sum_univ_four] at hsub
  simp only [Matrix.vecMulVec_apply, hξ0, hξ2, hξ3, hp1, mul_zero, zero_mul, add_zero] at hsub
  norm_num [samplePUA] at hsub
  linarith

private lemma samplePU_ceEstA_ne_zero : samplePUD.ceEstA ≠ 0 := fun h ↦ by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  rw [samplePU_ceEstA_01] at h01
  norm_num at h01

private lemma samplePU_ceEstB_ne_zero : samplePUD.ceEstB ≠ 0 := fun h ↦ by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  rw [TrajectoryDataset.ceEstB_def, Matrix.submatrix_apply, id_eq,
    TrajectoryDataset.ceSystemEst_def, samplePU_pinv_eq, Matrix.mul_apply,
    Fin.sum_univ_four] at h00
  norm_num [samplePUD, samplePUxData, samplePUSinv, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00

/-- Erratum counterexample for `eq:PU_dynamics_2` (`main_revision_v2.tex`, lines 1542–1544):
even for a controllable $2 \times 2$ LTI system with persistently exciting dataset `D` realizing
`(A, B)` and nonzero noise `D.Ξ0T ≠ 0`, swapping $\tau_i$ and $\sigma_i$ produces the wrong next
state, whereas the repaired formula (`puDynamics2_repaired_eq`) matches `ltiNextState A B x u ξ`. -/
theorem puDynamics2_swapped_erratum_counterexample :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (D : TrajectoryDataset 2 2 4)
      (x ξ : Fin 2 → ℝ) (u : Fin 2 → ℝ),
      Matrix.IsControllable A B ∧ D.IsRealizationOf A B ∧ D.HasPEData ∧ D.Ξ0T ≠ 0 ∧
      ltiNextState
          (D.ceEstA - ∑ i : Fin 4, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puTau i))
          (D.ceEstB - ∑ i : Fin 4, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puSigma i))
          x u ξ ≠ ltiNextState A B x u ξ ∧
      ltiNextState
          (D.ceEstA - ∑ i : Fin 4, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puSigma i))
          (D.ceEstB - ∑ i : Fin 4, Matrix.vecMulVec (fun r ↦ D.Ξ0T r i) (D.puTau i))
          x u ξ = ltiNextState A B x u ξ := by
  have hΞne : samplePUD.Ξ0T ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 4) ℝ ↦ M 0 1) h
    norm_num [samplePUD, samplePUξData] at h01
  let x : Fin 2 → ℝ := ![0, 1]
  let ξ : Fin 2 → ℝ := 0
  let u : Fin 2 → ℝ := 0
  have hSwap :
      ltiNextState
          (samplePUD.ceEstA -
            ∑ i : Fin 4, Matrix.vecMulVec (fun r ↦ samplePUD.Ξ0T r i) (samplePUD.puTau i))
          (samplePUD.ceEstB -
            ∑ i : Fin 4, Matrix.vecMulVec (fun r ↦ samplePUD.Ξ0T r i) (samplePUD.puSigma i))
          x u ξ ≠ ltiNextState samplePUA samplePUB x u ξ := by
    have ht1 : samplePUD.puTau 1 1 = 1 := by
      norm_num [TrajectoryDataset.puTau_apply, TrajectoryDataset.puS1_apply, samplePU_pinv_eq,
        samplePUSinv]
    have hξ0 : ∀ r : Fin 2, samplePUD.Ξ0T r 0 = 0 := fun r ↦ by
      fin_cases r <;> norm_num [samplePUD, samplePUξData]
    have hξ10 : samplePUD.Ξ0T 0 1 = 1 := by norm_num [samplePUD, samplePUξData]
    have hξ2 : ∀ r : Fin 2, samplePUD.Ξ0T r 2 = 0 := fun r ↦ by
      fin_cases r <;> norm_num [samplePUD, samplePUξData]
    have hξ3 : ∀ r : Fin 2, samplePUD.Ξ0T r 3 = 0 := fun r ↦ by
      fin_cases r <;> norm_num [samplePUD, samplePUξData]
    have hSwap0 :
        ltiNextState
            (samplePUD.ceEstA -
              ∑ i : Fin 4, Matrix.vecMulVec (fun r ↦ samplePUD.Ξ0T r i) (samplePUD.puTau i))
            (samplePUD.ceEstB -
              ∑ i : Fin 4, Matrix.vecMulVec (fun r ↦ samplePUD.Ξ0T r i) (samplePUD.puSigma i))
            x u ξ 0 = 0 := by
      rw [ltiNextState_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.sum_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Matrix.vecMulVec_apply, hξ0, hξ10, hξ2, hξ3, samplePU_ceEstA_01, ht1, x, u, ξ,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hTrue0 : ltiNextState samplePUA samplePUB x u ξ 0 = 1 := by
      norm_num [ltiNextState_apply, samplePUA, samplePUB, x, u, ξ, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    exact fun heq ↦ by linarith [hSwap0, hTrue0, congrFun heq 0]
  exact ⟨samplePUA, samplePUB, samplePUD, x, ξ, u, samplePU_isControllable,
    samplePU_isRealizationOf, samplePU_hasPEData, hΞne, hSwap,
    puDynamics2_repaired_eq samplePU_isRealizationOf samplePU_hasPEData x ξ u⟩

end PseudoinversePartition

/-! ### 2. Deterministic PU Moment Equations, SDP Relaxations, and Certificates -/

section DeterministicPUFormulation

/-- Nominal state-covariance propagation step $\hat{\Sigma}_{x_{k+1}}$ in `eq:PU_cov_dynamics`. -/
def puNominalCovStep {n m : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ Pk : Matrix (Fin n) (Fin n) ℝ)
    (Pxu : Matrix (Fin n) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Ahat * Pk * Ahatᵀ + Ahat * Pxu * Bhatᵀ + Bhat * Pxuᵀ * Ahatᵀ + Bhat * Pu * Bhatᵀ + Pξ

/-- Definitional expansion of `puNominalCovStep`. -/
theorem puNominalCovStep_def {n m : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ Pk : Matrix (Fin n) (Fin n) ℝ)
    (Pxu : Matrix (Fin n) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ) :
    puNominalCovStep Ahat Bhat Pξ Pk Pxu Pu =
      Ahat * Pk * Ahatᵀ + Ahat * Pxu * Bhatᵀ + Bhat * Pxuᵀ * Ahatᵀ + Bhat * Pu * Bhatᵀ +
        Pξ := by rfl

@[simp, grind =]
lemma puNominalCovStep_apply {n m : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ Pk : Matrix (Fin n) (Fin n) ℝ)
    (Pxu : Matrix (Fin n) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ) (i j : Fin n) :
    puNominalCovStep Ahat Bhat Pξ Pk Pxu Pu i j =
      (Ahat * Pk * Ahatᵀ + Ahat * Pxu * Bhatᵀ + Bhat * Pxuᵀ * Ahatᵀ + Bhat * Pu * Bhatᵀ + Pξ)
        i j := by rfl

/-- Multiplicative second-moment variance contribution $\Delta\Sigma_{x_{k+1}}^{(1)}$. -/
noncomputable def puDeltaCov1 {n m T : ℕ} (D : TrajectoryDataset n m T)
    (Pξ Pk : Matrix (Fin n) (Fin n) ℝ) (Pxu : Matrix (Fin n) (Fin m) ℝ)
    (Pu : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin T,
    (D.puSigma i ⬝ᵥ (Pk *ᵥ D.puSigma i) + D.puSigma i ⬝ᵥ (Pxu *ᵥ D.puTau i) +
      D.puTau i ⬝ᵥ (Pxuᵀ *ᵥ D.puSigma i) + D.puTau i ⬝ᵥ (Pu *ᵥ D.puTau i)) • Pξ

/-- Definitional expansion of `puDeltaCov1`. -/
theorem puDeltaCov1_def {n m T : ℕ} (D : TrajectoryDataset n m T)
    (Pξ Pk : Matrix (Fin n) (Fin n) ℝ) (Pxu : Matrix (Fin n) (Fin m) ℝ)
    (Pu : Matrix (Fin m) (Fin m) ℝ) :
    puDeltaCov1 D Pξ Pk Pxu Pu = ∑ i : Fin T,
      (D.puSigma i ⬝ᵥ (Pk *ᵥ D.puSigma i) + D.puSigma i ⬝ᵥ (Pxu *ᵥ D.puTau i) +
        D.puTau i ⬝ᵥ (Pxuᵀ *ᵥ D.puSigma i) + D.puTau i ⬝ᵥ (Pu *ᵥ D.puTau i)) • Pξ := by rfl

@[simp, grind =]
lemma puDeltaCov1_apply {n m T : ℕ} (D : TrajectoryDataset n m T)
    (Pξ Pk : Matrix (Fin n) (Fin n) ℝ) (Pxu : Matrix (Fin n) (Fin m) ℝ)
    (Pu : Matrix (Fin m) (Fin m) ℝ) (r c : Fin n) :
    puDeltaCov1 D Pξ Pk Pxu Pu r c = ∑ i : Fin T,
      (D.puSigma i ⬝ᵥ (Pk *ᵥ D.puSigma i) + D.puSigma i ⬝ᵥ (Pxu *ᵥ D.puTau i) +
        D.puTau i ⬝ᵥ (Pxuᵀ *ᵥ D.puSigma i) + D.puTau i ⬝ᵥ (Pu *ᵥ D.puTau i)) * Pξ r c := by
  simp [puDeltaCov1_def, Matrix.sum_apply]

/-- Mean-coupled multiplicative covariance contribution $\Delta\Sigma_{x_{k+1}}^{(2)}$
(`eq:nonlinear_covariance_delta`). -/
noncomputable def puDeltaCov2 {n m T : ℕ} (D : TrajectoryDataset n m T)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin T, (D.puSigma i ⬝ᵥ μ + D.puTau i ⬝ᵥ v) ^ 2 • Pξ

/-- Definitional expansion of `puDeltaCov2`. -/
theorem puDeltaCov2_def {n m T : ℕ} (D : TrajectoryDataset n m T)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    puDeltaCov2 D Pξ μ v = ∑ i : Fin T, (D.puSigma i ⬝ᵥ μ + D.puTau i ⬝ᵥ v) ^ 2 • Pξ := by rfl

@[simp, grind =]
lemma puDeltaCov2_apply {n m T : ℕ} (D : TrajectoryDataset n m T)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ) (r c : Fin n) :
    puDeltaCov2 D Pξ μ v r c =
      ∑ i : Fin T, (D.puSigma i ⬝ᵥ μ + D.puTau i ⬝ᵥ v) ^ 2 * Pξ r c := by
  simp [puDeltaCov2_def, Matrix.sum_apply]

/-- Full PU-DD-DS one-step covariance propagation `eq:PU_cov_dynamics`. -/
noncomputable def puCovStep {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (Pxu : Matrix (Fin n) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  puNominalCovStep Ahat Bhat Pξ Pk Pxu Pu + puDeltaCov1 D Pξ Pk Pxu Pu + puDeltaCov2 D Pξ μ v

/-- Definitional expansion of `puCovStep`. -/
theorem puCovStep_def {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (Pxu : Matrix (Fin n) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    puCovStep Ahat Bhat Pξ D Pk Pxu Pu μ v =
      puNominalCovStep Ahat Bhat Pξ Pk Pxu Pu + puDeltaCov1 D Pξ Pk Pxu Pu +
        puDeltaCov2 D Pξ μ v := by rfl

@[simp, grind =]
lemma puCovStep_apply {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (Pxu : Matrix (Fin n) (Fin m) ℝ) (Pu : Matrix (Fin m) (Fin m) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ) (r c : Fin n) :
    puCovStep Ahat Bhat Pξ D Pk Pxu Pu μ v r c =
      puNominalCovStep Ahat Bhat Pξ Pk Pxu Pu r c + puDeltaCov1 D Pξ Pk Pxu Pu r c +
        puDeltaCov2 D Pξ μ v r c := by rfl

/-- Closed-loop PU covariance propagation under affine state feedback `u_k = K (x_k - μ) + v`,
substituting $\Sigma_{x_k, u_k} = \Sigma_k K^\top$ and $\Sigma_{u_k} = K \Sigma_k K^\top$
(`eq:controlCovariances`). -/
noncomputable def puFeedbackCovStep {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  puCovStep Ahat Bhat Pξ D Pk (Pk * Kᵀ) (K * Pk * Kᵀ) μ v

/-- Definitional expansion of `puFeedbackCovStep`. -/
theorem puFeedbackCovStep_def {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    puFeedbackCovStep Ahat Bhat Pξ D K Pk μ v =
      puCovStep Ahat Bhat Pξ D Pk (Pk * Kᵀ) (K * Pk * Kᵀ) μ v := by rfl

/-- Relaxed SDP covariance propagation step in `eq:PUconvexProblem`. -/
noncomputable def puRelaxedCovStep {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (Uk : Matrix (Fin m) (Fin n) ℝ) (Yk : Matrix (Fin m) (Fin m) ℝ)
    (PΔ : Fin T → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  puNominalCovStep Ahat Bhat Pξ Pk Ukᵀ Yk + puDeltaCov1 D Pξ Pk Ukᵀ Yk + ∑ i : Fin T, PΔ i

/-- Definitional expansion of `puRelaxedCovStep`. -/
theorem puRelaxedCovStep_def {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (Uk : Matrix (Fin m) (Fin n) ℝ) (Yk : Matrix (Fin m) (Fin m) ℝ)
    (PΔ : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    puRelaxedCovStep Ahat Bhat Pξ D Pk Uk Yk PΔ =
      puNominalCovStep Ahat Bhat Pξ Pk Ukᵀ Yk + puDeltaCov1 D Pξ Pk Ukᵀ Yk +
        ∑ i : Fin T, PΔ i := by rfl

/-- True closed-loop PU state covariance trajectory generated by gains `K`, mean trajectory `μ`,
and feedforward inputs `v`. -/
noncomputable def puCovTrajectory {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => P₀
  | k + 1 => puFeedbackCovStep Ahat Bhat Pξ D (K k)
      (puCovTrajectory Ahat Bhat Pξ D K P₀ μ v k) (μ k) (v k)

/-- Structural recursion characterization of `puCovTrajectory`. -/
theorem puCovTrajectory_def {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    puCovTrajectory Ahat Bhat Pξ D K P₀ μ v =
      Nat.rec P₀ fun k Pk ↦ puFeedbackCovStep Ahat Bhat Pξ D (K k) Pk (μ k) (v k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [puCovTrajectory, ih]

@[simp, grind =]
lemma puCovTrajectory_zero {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    puCovTrajectory Ahat Bhat Pξ D K P₀ μ v 0 = P₀ := by rfl

@[simp, grind =]
lemma puCovTrajectory_succ {n m T : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (Bhat : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (D : TrajectoryDataset n m T) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) (k : ℕ) :
    puCovTrajectory Ahat Bhat Pξ D K P₀ μ v (k + 1) =
      puFeedbackCovStep Ahat Bhat Pξ D (K k)
        (puCovTrajectory Ahat Bhat Pξ D K P₀ μ v k) (μ k) (v k) := by rfl

/-- Relaxed PU-DD-DS SDP objective `eq:PUconvexProblem_cost`. -/
def puRelaxedCost {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (μ k ⬝ᵥ Q k *ᵥ μ k + v k ⬝ᵥ R k *ᵥ v k + (Q k * Pseq k).trace + (R k * Yseq k).trace)

/-- Definitional expansion of `puRelaxedCost`. -/
theorem puRelaxedCost_def {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    puRelaxedCost N Q R μ v Pseq Yseq = ∑ k ∈ Finset.range N,
      (μ k ⬝ᵥ Q k *ᵥ μ k + v k ⬝ᵥ R k *ᵥ v k + (Q k * Pseq k).trace +
        (R k * Yseq k).trace) := by rfl

@[simp, grind =]
lemma puRelaxedCost_zero {n m : ℕ} (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    puRelaxedCost 0 Q R μ v Pseq Yseq = 0 := by simp [puRelaxedCost]

/-- Decomposition of `puRelaxedCost` into `meanCost` (with zero reference) plus relaxed
covariance stage costs. -/
theorem puRelaxedCost_eq_meanCost_add {n m : ℕ} (N : ℕ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    puRelaxedCost N Q R μ v Pseq Yseq =
      meanCost N Q R (fun _ ↦ 0) μ v +
        ∑ k ∈ Finset.range N, ((Q k * Pseq k).trace + (R k * Yseq k).trace) := by
  rw [puRelaxedCost_def, meanCost_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [meanStageCost_def, sub_zero]; ring

/-- First PU SDP relaxation LMI `eq:PU_relaxation1`:
`[\Sigma_{ik}^\Delta, s I_n; s I_n, \Sigma_\xi^{-1}]`. -/
noncomputable def puRelaxationLMI1 {n : ℕ} (PΔ Pξ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks PΔ (s • (1 : Matrix (Fin n) (Fin n) ℝ))
    (s • (1 : Matrix (Fin n) (Fin n) ℝ)) Pξ⁻¹

/-- Definitional expansion of `puRelaxationLMI1`. -/
theorem puRelaxationLMI1_def {n : ℕ} (PΔ Pξ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    puRelaxationLMI1 PΔ Pξ s = Matrix.fromBlocks PΔ (s • (1 : Matrix (Fin n) (Fin n) ℝ))
      (s • (1 : Matrix (Fin n) (Fin n) ℝ)) Pξ⁻¹ := by rfl

/-- Schur complement equivalence for `eq:PU_relaxation1`: for `Pξ.PosDef`,
`puRelaxationLMI1 PΔ Pξ s` is positive semidefinite iff `s ^ 2 • Pξ ≤ PΔ`. -/
theorem posSemidef_puRelaxationLMI1_iff {n : ℕ} (PΔ : Matrix (Fin n) (Fin n) ℝ)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef) (s : ℝ) :
    (puRelaxationLMI1 PΔ Pξ s).PosSemidef ↔ s ^ 2 • Pξ ≤ PΔ := by
  classical
  have hPξinv : Pξ⁻¹.PosDef := hPξ.inv
  let _ : Invertible Pξ⁻¹ := hPξinv.isUnit.invertible
  let _ : Invertible Pξ := hPξ.isUnit.invertible
  have hsH : (s • (1 : Matrix (Fin n) (Fin n) ℝ))ᴴ = s • 1 := by simp
  have hLMI : puRelaxationLMI1 PΔ Pξ s = Matrix.fromBlocks PΔ (s • 1) (s • 1)ᴴ Pξ⁻¹ := by
    rw [puRelaxationLMI1_def, hsH]
  have hschur : (s • (1 : Matrix (Fin n) (Fin n) ℝ)) * (Pξ⁻¹)⁻¹ * (s • 1)ᴴ = s ^ 2 • Pξ := by
    rw [hsH, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPξ.isUnit)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]; ring_nf
  rw [hLMI, hPξinv.fromBlocks₂₂ PΔ (s • 1), hschur, Matrix.le_iff]

/-- Second PU SDP relaxation LMI `eq:PU_relaxation2`: `[Y_k, U_k; U_k^\top, \Sigma_{x_k}]`. -/
def puRelaxationLMI2 {n m : ℕ} (Yk : Matrix (Fin m) (Fin m) ℝ)
    (Uk : Matrix (Fin m) (Fin n) ℝ) (Pk : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks Yk Uk Ukᵀ Pk

/-- Definitional expansion of `puRelaxationLMI2`. -/
theorem puRelaxationLMI2_def {n m : ℕ} (Yk : Matrix (Fin m) (Fin m) ℝ)
    (Uk : Matrix (Fin m) (Fin n) ℝ) (Pk : Matrix (Fin n) (Fin n) ℝ) :
    puRelaxationLMI2 Yk Uk Pk = Matrix.fromBlocks Yk Uk Ukᵀ Pk := by rfl

/-- Schur complement equivalence for `eq:PU_relaxation2`: for `Pk.PosDef`,
`puRelaxationLMI2 Yk Uk Pk` is positive semidefinite iff `Uk * Pk⁻¹ * Ukᵀ ≤ Yk`. -/
theorem posSemidef_puRelaxationLMI2_iff {n m : ℕ} (Yk : Matrix (Fin m) (Fin m) ℝ)
    (Uk : Matrix (Fin m) (Fin n) ℝ) {Pk : Matrix (Fin n) (Fin n) ℝ} (hPk : Pk.PosDef) :
    (puRelaxationLMI2 Yk Uk Pk).PosSemidef ↔ Uk * Pk⁻¹ * Ukᵀ ≤ Yk := by
  classical
  let _ : Invertible Pk := hPk.isUnit.invertible
  have hLMI : puRelaxationLMI2 Yk Uk Pk = Matrix.fromBlocks Yk Uk Ukᴴ Pk := by
    simp [puRelaxationLMI2_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hLMI, hPk.fromBlocks₂₂ Yk Uk, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.le_iff]

/-- Identification of the second PU LMI condition with `Matrix.quadOverLin`. -/
theorem posSemidef_puRelaxationLMI2_iff_quadOverLin {n m : ℕ} (Yk : Matrix (Fin m) (Fin m) ℝ)
    (Uk : Matrix (Fin m) (Fin n) ℝ) {Pk : Matrix (Fin n) (Fin n) ℝ} (hPk : Pk.PosDef) :
    (puRelaxationLMI2 Yk Uk Pk).PosSemidef ↔ Matrix.quadOverLin Ukᵀ Pk ≤ Yk := by
  have hq : Matrix.quadOverLin Ukᵀ Pk = Uk * Pk⁻¹ * Ukᵀ := by
    simp [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hq, posSemidef_puRelaxationLMI2_iff Yk Uk hPk]

/-- Feasibility predicate for the relaxed PU-DD-DS convex program `eq:PUconvexProblem` (with
initial conditions `μ₀ = μi`, `Σ₀ = Σi` from Problem `prob:PU-DD-DS`). -/
def IsPUDDCSRelaxedFeasible {n m T : ℕ} (D : TrajectoryDataset n m T) (N : ℕ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (μi μf : Fin n → ℝ) (Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (μseq : ℕ → Fin n → ℝ) (vseq : ℕ → Fin m → ℝ) (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Useq : ℕ → Matrix (Fin m) (Fin n) ℝ) (Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (PΔseq : ℕ → Fin T → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k < N,
    μseq (k + 1) = meanStep D.ceEstA D.ceEstB (μseq k) (vseq k) ∧
    Pseq (k + 1) =
      puRelaxedCovStep D.ceEstA D.ceEstB Pξ D (Pseq k) (Useq k) (Yseq k) (PΔseq k) ∧
    (puRelaxationLMI2 (Yseq k) (Useq k) (Pseq k)).PosSemidef ∧
    (∀ i : Fin T, (puRelaxationLMI1 (PΔseq k i) Pξ
      (D.puSigma i ⬝ᵥ μseq k + D.puTau i ⬝ᵥ vseq k)).PosSemidef)) ∧
  μseq 0 = μi ∧ μseq N = μf ∧ Pseq 0 = Pi ∧ Pseq N ≤ Pf

/-- Definitional equivalence for `IsPUDDCSRelaxedFeasible`. -/
theorem isPUDDCSRelaxedFeasible_def {n m T : ℕ} (D : TrajectoryDataset n m T) (N : ℕ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (μi μf : Fin n → ℝ) (Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (μseq : ℕ → Fin n → ℝ) (vseq : ℕ → Fin m → ℝ) (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Useq : ℕ → Matrix (Fin m) (Fin n) ℝ) (Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (PΔseq : ℕ → Fin T → Matrix (Fin n) (Fin n) ℝ) :
    IsPUDDCSRelaxedFeasible D N Pξ μi μf Pi Pf μseq vseq Pseq Useq Yseq PΔseq ↔
      (∀ k < N,
        μseq (k + 1) = meanStep D.ceEstA D.ceEstB (μseq k) (vseq k) ∧
        Pseq (k + 1) =
          puRelaxedCovStep D.ceEstA D.ceEstB Pξ D (Pseq k) (Useq k) (Yseq k) (PΔseq k) ∧
        (puRelaxationLMI2 (Yseq k) (Useq k) (Pseq k)).PosSemidef ∧
        (∀ i : Fin T, (puRelaxationLMI1 (PΔseq k i) Pξ
          (D.puSigma i ⬝ᵥ μseq k + D.puTau i ⬝ᵥ vseq k)).PosSemidef)) ∧
      μseq 0 = μi ∧ μseq N = μf ∧ Pseq 0 = Pi ∧ Pseq N ≤ Pf := Iff.rfl

@[simp, grind =]
lemma isPUDDCSRelaxedFeasible_iff {n m T : ℕ} {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} {μi μf : Fin n → ℝ} {Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {μseq : ℕ → Fin n → ℝ} {vseq : ℕ → Fin m → ℝ} {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {Useq : ℕ → Matrix (Fin m) (Fin n) ℝ} {Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {PΔseq : ℕ → Fin T → Matrix (Fin n) (Fin n) ℝ} :
    IsPUDDCSRelaxedFeasible D N Pξ μi μf Pi Pf μseq vseq Pseq Useq Yseq PΔseq ↔
      (∀ k < N,
        μseq (k + 1) = meanStep D.ceEstA D.ceEstB (μseq k) (vseq k) ∧
        Pseq (k + 1) =
          puRelaxedCovStep D.ceEstA D.ceEstB Pξ D (Pseq k) (Useq k) (Yseq k) (PΔseq k) ∧
        (puRelaxationLMI2 (Yseq k) (Useq k) (Pseq k)).PosSemidef ∧
        (∀ i : Fin T, (puRelaxationLMI1 (PΔseq k i) Pξ
          (D.puSigma i ⬝ᵥ μseq k + D.puTau i ⬝ᵥ vseq k)).PosSemidef)) ∧
      μseq 0 = μi ∧ μseq N = μf ∧ Pseq 0 = Pi ∧ Pseq N ≤ Pf := Iff.rfl

private lemma posSemidef_sum_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    {M : ι → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero hM

private lemma trace_mul_nonneg_of_psd {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hBsqrt : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hsand : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [hBsqrt.eq] using hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  exact hsand.trace_nonneg

/-- Closed-loop simplification of `puNominalCovStep` under state-feedback covariances
`Pxu = P * Kᵀ` and `Pu = K * P * Kᵀ` for symmetric `P`. -/
theorem puNominalCovStep_feedback_eq {n m : ℕ}
    (Ahat : Matrix (Fin n) (Fin n) ℝ) (Bhat : Matrix (Fin n) (Fin m) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hPs : P.IsSymm)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    puNominalCovStep Ahat Bhat Pξ P (P * Kᵀ) (K * P * Kᵀ) =
      (Ahat + Bhat * K) * P * (Ahat + Bhat * K)ᵀ + Pξ := by
  rw [puNominalCovStep_def]
  have hPKT : (P * Kᵀ)ᵀ = K * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hPs.eq]
  rw [hPKT]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.mul_assoc]
  abel

/-- Quadratic form simplification for each summand of `puDeltaCov1` under state-feedback
covariances `Pxu = P * Kᵀ` and `Pu = K * P * Kᵀ` for symmetric `P`. -/
theorem puDeltaCov1_feedback_term_eq {n m : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hPs : P.IsSymm)
    (K : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → ℝ) (τ : Fin m → ℝ) :
    σ ⬝ᵥ (P *ᵥ σ) + σ ⬝ᵥ ((P * Kᵀ) *ᵥ τ) +
        τ ⬝ᵥ ((P * Kᵀ)ᵀ *ᵥ σ) + τ ⬝ᵥ ((K * P * Kᵀ) *ᵥ τ) =
      (σ + Kᵀ *ᵥ τ) ⬝ᵥ (P *ᵥ (σ + Kᵀ *ᵥ τ)) := by
  have hPKT : (P * Kᵀ)ᵀ = K * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hPs.eq]
  rw [hPKT]
  have h1 : σ ⬝ᵥ ((P * Kᵀ) *ᵥ τ) = σ ⬝ᵥ (P *ᵥ (Kᵀ *ᵥ τ)) := by rw [Matrix.mulVec_mulVec]
  have h2 : τ ⬝ᵥ ((K * P) *ᵥ σ) = (Kᵀ *ᵥ τ) ⬝ᵥ (P *ᵥ σ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h3 : τ ⬝ᵥ ((K * P * Kᵀ) *ᵥ τ) = (Kᵀ *ᵥ τ) ⬝ᵥ (P *ᵥ (Kᵀ *ᵥ τ)) := by
    rw [Matrix.mul_assoc K P Kᵀ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  rw [h1, h2, h3, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  ring

/-- Monotonicity of `puFeedbackCovStep` in the state covariance matrix with respect to the
Loewner order when `Pξ.PosSemidef`. -/
theorem puFeedbackCovStep_mono {n m T : ℕ}
    (Ahat : Matrix (Fin n) (Fin n) ℝ) (Bhat : Matrix (Fin n) (Fin m) ℝ)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosSemidef)
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ)
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} (hP : P₁ ≤ P₂) (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    puFeedbackCovStep Ahat Bhat Pξ D K P₁ μ v ≤
      puFeedbackCovStep Ahat Bhat Pξ D K P₂ μ v := by
  rw [Matrix.le_iff] at hP ⊢
  have hΔs : (P₂ - P₁).IsSymm := hP.isHermitian.isSymm
  have hnom :
      puNominalCovStep Ahat Bhat Pξ P₂ (P₂ * Kᵀ) (K * P₂ * Kᵀ) -
          puNominalCovStep Ahat Bhat Pξ P₁ (P₁ * Kᵀ) (K * P₁ * Kᵀ) =
        (Ahat + Bhat * K) * (P₂ - P₁) * (Ahat + Bhat * K)ᵀ := by
    have hΔT : (P₂ * Kᵀ - P₁ * Kᵀ)ᵀ = K * (P₂ - P₁) := by
      rw [← Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΔs.eq]
    have h1 : Ahat * P₂ * Ahatᵀ - Ahat * P₁ * Ahatᵀ = Ahat * (P₂ - P₁) * Ahatᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have h2 : Ahat * (P₂ * Kᵀ) * Bhatᵀ - Ahat * (P₁ * Kᵀ) * Bhatᵀ =
        Ahat * (P₂ - P₁) * (Bhat * K)ᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have h3 : Bhat * (P₂ * Kᵀ)ᵀ * Ahatᵀ - Bhat * (P₁ * Kᵀ)ᵀ * Ahatᵀ =
        (Bhat * K) * (P₂ - P₁) * Ahatᵀ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.transpose_sub, hΔT]
      simp only [Matrix.mul_assoc]
    have h4 : Bhat * (K * P₂ * Kᵀ) * Bhatᵀ - Bhat * (K * P₁ * Kᵀ) * Bhatᵀ =
        (Bhat * K) * (P₂ - P₁) * (Bhat * K)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [puNominalCovStep_def, puNominalCovStep_def]
    calc
      (Ahat * P₂ * Ahatᵀ + Ahat * (P₂ * Kᵀ) * Bhatᵀ + Bhat * (P₂ * Kᵀ)ᵀ * Ahatᵀ +
          Bhat * (K * P₂ * Kᵀ) * Bhatᵀ + Pξ) -
        (Ahat * P₁ * Ahatᵀ + Ahat * (P₁ * Kᵀ) * Bhatᵀ + Bhat * (P₁ * Kᵀ)ᵀ * Ahatᵀ +
          Bhat * (K * P₁ * Kᵀ) * Bhatᵀ + Pξ)
        = (Ahat * P₂ * Ahatᵀ - Ahat * P₁ * Ahatᵀ) +
          (Ahat * (P₂ * Kᵀ) * Bhatᵀ - Ahat * (P₁ * Kᵀ) * Bhatᵀ) +
          (Bhat * (P₂ * Kᵀ)ᵀ * Ahatᵀ - Bhat * (P₁ * Kᵀ)ᵀ * Ahatᵀ) +
          (Bhat * (K * P₂ * Kᵀ) * Bhatᵀ - Bhat * (K * P₁ * Kᵀ) * Bhatᵀ) := by abel
      _ = (Ahat + Bhat * K) * (P₂ - P₁) * (Ahat + Bhat * K)ᵀ := by
          rw [h1, h2, h3, h4]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.mul_assoc]
          abel
  have hnom_psd :
      (puNominalCovStep Ahat Bhat Pξ P₂ (P₂ * Kᵀ) (K * P₂ * Kᵀ) -
        puNominalCovStep Ahat Bhat Pξ P₁ (P₁ * Kᵀ) (K * P₁ * Kᵀ)).PosSemidef := by
    rw [hnom]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.mul_mul_conjTranspose_same (Ahat + Bhat * K)
  have hd1_psd :
      (puDeltaCov1 D Pξ P₂ (P₂ * Kᵀ) (K * P₂ * Kᵀ) -
        puDeltaCov1 D Pξ P₁ (P₁ * Kᵀ) (K * P₁ * Kᵀ)).PosSemidef := by
    rw [puDeltaCov1_def, puDeltaCov1_def, ← Finset.sum_sub_distrib]
    refine posSemidef_sum_finset Finset.univ fun i _ ↦ ?_
    rw [← sub_smul]
    have hcoeff :
        (D.puSigma i ⬝ᵥ (P₂ *ᵥ D.puSigma i) + D.puSigma i ⬝ᵥ ((P₂ * Kᵀ) *ᵥ D.puTau i) +
            D.puTau i ⬝ᵥ ((P₂ * Kᵀ)ᵀ *ᵥ D.puSigma i) +
            D.puTau i ⬝ᵥ ((K * P₂ * Kᵀ) *ᵥ D.puTau i)) -
          (D.puSigma i ⬝ᵥ (P₁ *ᵥ D.puSigma i) + D.puSigma i ⬝ᵥ ((P₁ * Kᵀ) *ᵥ D.puTau i) +
            D.puTau i ⬝ᵥ ((P₁ * Kᵀ)ᵀ *ᵥ D.puSigma i) +
            D.puTau i ⬝ᵥ ((K * P₁ * Kᵀ) *ᵥ D.puTau i)) =
          (D.puSigma i + Kᵀ *ᵥ D.puTau i) ⬝ᵥ
            ((P₂ - P₁) *ᵥ (D.puSigma i + Kᵀ *ᵥ D.puTau i)) := by
      have hterm := puDeltaCov1_feedback_term_eq hΔs K (D.puSigma i) (D.puTau i)
      have hPT : ((P₂ - P₁) * Kᵀ)ᵀ = (P₂ * Kᵀ)ᵀ - (P₁ * Kᵀ)ᵀ := by
        rw [Matrix.sub_mul, Matrix.transpose_sub]
      rw [← hterm, hPT]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub]
      ring
    rw [hcoeff]
    exact hPξ.smul (by simpa [star_trivial] using
      hP.dotProduct_mulVec_nonneg (D.puSigma i + Kᵀ *ᵥ D.puTau i))
  have htot :
      puFeedbackCovStep Ahat Bhat Pξ D K P₂ μ v -
          puFeedbackCovStep Ahat Bhat Pξ D K P₁ μ v =
        (puNominalCovStep Ahat Bhat Pξ P₂ (P₂ * Kᵀ) (K * P₂ * Kᵀ) -
          puNominalCovStep Ahat Bhat Pξ P₁ (P₁ * Kᵀ) (K * P₁ * Kᵀ)) +
        (puDeltaCov1 D Pξ P₂ (P₂ * Kᵀ) (K * P₂ * Kᵀ) -
          puDeltaCov1 D Pξ P₁ (P₁ * Kᵀ) (K * P₁ * Kᵀ)) := by
    simp only [puFeedbackCovStep_def, puCovStep_def]; abel
  rw [htot]
  exact hnom_psd.add hd1_psd

/-- Domination of the closed-loop PU feedback covariance step by the relaxed SDP covariance step
whenever `Pk.PosDef`, `Pξ.PosSemidef`, `Uk * Pk⁻¹ * Ukᵀ ≤ Yk`, and
`(σ_iᵀ μ + τ_iᵀ v)^2 • Pξ ≤ PΔ i`. -/
theorem puFeedbackCovStep_le_puRelaxedCovStep {n m T : ℕ}
    (Ahat : Matrix (Fin n) (Fin n) ℝ) (Bhat : Matrix (Fin n) (Fin m) ℝ)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosSemidef)
    (D : TrajectoryDataset n m T) {Pk : Matrix (Fin n) (Fin n) ℝ} (hPk : Pk.PosDef)
    (Uk : Matrix (Fin m) (Fin n) ℝ) (Yk : Matrix (Fin m) (Fin m) ℝ)
    (PΔ : Fin T → Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ)
    (hY : Uk * Pk⁻¹ * Ukᵀ ≤ Yk)
    (hΔ : ∀ i : Fin T, (D.puSigma i ⬝ᵥ μ + D.puTau i ⬝ᵥ v) ^ 2 • Pξ ≤ PΔ i) :
    puFeedbackCovStep Ahat Bhat Pξ D (Uk * Pk⁻¹) Pk μ v ≤
      puRelaxedCovStep Ahat Bhat Pξ D Pk Uk Yk PΔ := by
  classical
  let _ : Invertible Pk := hPk.isUnit.invertible
  have hPkinvs : (Pk⁻¹).IsSymm := hPk.inv.isHermitian.isSymm
  let K := Uk * Pk⁻¹
  have hPKT : Pk * Kᵀ = Ukᵀ := by
    dsimp [K]
    rw [Matrix.transpose_mul, hPkinvs.eq, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
      Matrix.one_mul]
  have hKPKT : K * Pk * Kᵀ = Uk * Pk⁻¹ * Ukᵀ := by
    dsimp [K]
    rw [Matrix.mul_assoc Uk Pk⁻¹ Pk, Matrix.inv_mul_of_invertible, Matrix.mul_one,
      Matrix.transpose_mul, hPkinvs.eq, Matrix.mul_assoc]
  rw [Matrix.le_iff] at hY ⊢
  have hnom_diff :
      puNominalCovStep Ahat Bhat Pξ Pk Ukᵀ Yk -
          puNominalCovStep Ahat Bhat Pξ Pk (Pk * Kᵀ) (K * Pk * Kᵀ) =
        Bhat * (Yk - Uk * Pk⁻¹ * Ukᵀ) * Bhatᵀ := by
    rw [puNominalCovStep_def, puNominalCovStep_def, hPKT, hKPKT, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hnom_psd :
      (puNominalCovStep Ahat Bhat Pξ Pk Ukᵀ Yk -
        puNominalCovStep Ahat Bhat Pξ Pk (Pk * Kᵀ) (K * Pk * Kᵀ)).PosSemidef := by
    rw [hnom_diff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hY.mul_mul_conjTranspose_same Bhat
  have hd1_psd :
      (puDeltaCov1 D Pξ Pk Ukᵀ Yk -
        puDeltaCov1 D Pξ Pk (Pk * Kᵀ) (K * Pk * Kᵀ)).PosSemidef := by
    rw [puDeltaCov1_def, puDeltaCov1_def, ← Finset.sum_sub_distrib]
    refine posSemidef_sum_finset Finset.univ fun i _ ↦ ?_
    rw [← sub_smul, hPKT, hKPKT]
    have hcoeff :
        (D.puSigma i ⬝ᵥ (Pk *ᵥ D.puSigma i) + D.puSigma i ⬝ᵥ (Ukᵀ *ᵥ D.puTau i) +
            D.puTau i ⬝ᵥ ((Ukᵀ)ᵀ *ᵥ D.puSigma i) + D.puTau i ⬝ᵥ (Yk *ᵥ D.puTau i)) -
          (D.puSigma i ⬝ᵥ (Pk *ᵥ D.puSigma i) + D.puSigma i ⬝ᵥ (Ukᵀ *ᵥ D.puTau i) +
            D.puTau i ⬝ᵥ ((Ukᵀ)ᵀ *ᵥ D.puSigma i) +
            D.puTau i ⬝ᵥ ((Uk * Pk⁻¹ * Ukᵀ) *ᵥ D.puTau i)) =
          D.puTau i ⬝ᵥ ((Yk - Uk * Pk⁻¹ * Ukᵀ) *ᵥ D.puTau i) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      ring
    rw [hcoeff]
    exact hPξ.smul (by simpa [star_trivial] using hY.dotProduct_mulVec_nonneg (D.puTau i))
  have hd2_psd : (∑ i : Fin T, PΔ i - puDeltaCov2 D Pξ μ v).PosSemidef := by
    rw [puDeltaCov2_def, ← Finset.sum_sub_distrib]
    refine posSemidef_sum_finset Finset.univ fun i _ ↦ ?_
    exact Matrix.le_iff.mp (hΔ i)
  have htot :
      puRelaxedCovStep Ahat Bhat Pξ D Pk Uk Yk PΔ -
          puFeedbackCovStep Ahat Bhat Pξ D K Pk μ v =
        (puNominalCovStep Ahat Bhat Pξ Pk Ukᵀ Yk -
          puNominalCovStep Ahat Bhat Pξ Pk (Pk * Kᵀ) (K * Pk * Kᵀ)) +
        (puDeltaCov1 D Pξ Pk Ukᵀ Yk - puDeltaCov1 D Pξ Pk (Pk * Kᵀ) (K * Pk * Kᵀ)) +
        (∑ i : Fin T, PΔ i - puDeltaCov2 D Pξ μ v) := by
    simp only [puRelaxedCovStep_def, puFeedbackCovStep_def, puCovStep_def]
    abel
  rw [htot]
  exact (hnom_psd.add hd1_psd).add hd2_psd

/-- Every covariance matrix `Pseq k` (`k ≤ N`) in a feasible solution to `IsPUDDCSRelaxedFeasible`
with `Pi.PosDef` and `Pξ.PosDef` is positive definite. -/
theorem IsPUDDCSRelaxedFeasible.posDef_P {n m T : ℕ} {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} {μi μf : Fin n → ℝ}
    {Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {μseq : ℕ → Fin n → ℝ} {vseq : ℕ → Fin m → ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Useq : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {PΔseq : ℕ → Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsPUDDCSRelaxedFeasible D N Pξ μi μf Pi Pf μseq vseq Pseq Useq Yseq PΔseq) :
    ∀ k ≤ N, (Pseq k).PosDef := by
  intro k hk
  induction k with
  | zero =>
    rw [hfeas.2.2.2.1]
    exact hPi
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hPk : (Pseq k).PosDef := ih hkN.le
    rcases hfeas.1 k hkN with ⟨_, hPnext, hLMI2, hLMI1⟩
    have hY : Useq k * (Pseq k)⁻¹ * (Useq k)ᵀ ≤ Yseq k :=
      (posSemidef_puRelaxationLMI2_iff (Yseq k) (Useq k) hPk).mp hLMI2
    have hΔ : ∀ i : Fin T,
        (D.puSigma i ⬝ᵥ μseq k + D.puTau i ⬝ᵥ vseq k) ^ 2 • Pξ ≤ PΔseq k i := fun i ↦
      (posSemidef_puRelaxationLMI1_iff (PΔseq k i) hPξ _).mp (hLMI1 i)
    have hdom := puFeedbackCovStep_le_puRelaxedCovStep D.ceEstA D.ceEstB hPξ.posSemidef D hPk
      (Useq k) (Yseq k) (PΔseq k) (μseq k) (vseq k) hY hΔ
    have hfb_pd :
        (puFeedbackCovStep D.ceEstA D.ceEstB Pξ D (Useq k * (Pseq k)⁻¹) (Pseq k)
          (μseq k) (vseq k)).PosDef := by
      have hPks : (Pseq k).IsSymm := hPk.isHermitian.isSymm
      rw [puFeedbackCovStep_def, puCovStep_def,
        puNominalCovStep_feedback_eq D.ceEstA D.ceEstB Pξ hPks (Useq k * (Pseq k)⁻¹)]
      have hcl_psd :
          ((D.ceEstA + D.ceEstB * (Useq k * (Pseq k)⁻¹)) * Pseq k *
            (D.ceEstA + D.ceEstB * (Useq k * (Pseq k)⁻¹))ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hPk.posSemidef.mul_mul_conjTranspose_same _
      have hd1_psd :
          (puDeltaCov1 D Pξ (Pseq k) (Pseq k * (Useq k * (Pseq k)⁻¹)ᵀ)
            (Useq k * (Pseq k)⁻¹ * Pseq k * (Useq k * (Pseq k)⁻¹)ᵀ)).PosSemidef := by
        rw [puDeltaCov1_def]
        refine posSemidef_sum_finset Finset.univ fun i _ ↦ ?_
        rw [puDeltaCov1_feedback_term_eq hPks]
        exact hPξ.posSemidef.smul (by
          simpa [star_trivial] using
            hPk.posSemidef.dotProduct_mulVec_nonneg
              (D.puSigma i + (Useq k * (Pseq k)⁻¹)ᵀ *ᵥ D.puTau i))
      have hd2_psd : (puDeltaCov2 D Pξ (μseq k) (vseq k)).PosSemidef := by
        rw [puDeltaCov2_def]
        exact posSemidef_sum_finset Finset.univ fun i _ ↦ hPξ.posSemidef.smul (sq_nonneg _)
      have hsum :
          (Pξ +
            ((D.ceEstA + D.ceEstB * (Useq k * (Pseq k)⁻¹)) * Pseq k *
              (D.ceEstA + D.ceEstB * (Useq k * (Pseq k)⁻¹))ᵀ +
            puDeltaCov1 D Pξ (Pseq k) (Pseq k * (Useq k * (Pseq k)⁻¹)ᵀ)
              (Useq k * (Pseq k)⁻¹ * Pseq k * (Useq k * (Pseq k)⁻¹)ᵀ) +
            puDeltaCov2 D Pξ (μseq k) (vseq k))).PosDef :=
        hPξ.add_posSemidef ((hcl_psd.add hd1_psd).add hd2_psd)
      convert hsum using 1
      abel
    rw [hPnext]
    have hadd :
        (puFeedbackCovStep D.ceEstA D.ceEstB Pξ D (Useq k * (Pseq k)⁻¹) (Pseq k)
            (μseq k) (vseq k) +
          (puRelaxedCovStep D.ceEstA D.ceEstB Pξ D (Pseq k) (Useq k) (Yseq k) (PΔseq k) -
            puFeedbackCovStep D.ceEstA D.ceEstB Pξ D (Useq k * (Pseq k)⁻¹) (Pseq k)
              (μseq k) (vseq k))).PosDef :=
      hfb_pd.add_posSemidef (Matrix.le_iff.mp hdom)
    simpa only [add_sub_cancel] using hadd

/-- **PU-DD-DS state covariance certificate**: under `Pi.PosDef`, `Pξ.PosDef`, and
`IsPUDDCSRelaxedFeasible`, the recovered gains `K_k = U_k Σ_k^{-1}` generate true PU closed-loop
covariances `puCovTrajectory ... k ≤ Pseq k` for all `k ≤ N`. -/
theorem IsPUDDCSRelaxedFeasible.puCovTrajectory_le {n m T : ℕ}
    {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} {μi μf : Fin n → ℝ}
    {Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {μseq : ℕ → Fin n → ℝ} {vseq : ℕ → Fin m → ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Useq : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {PΔseq : ℕ → Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsPUDDCSRelaxedFeasible D N Pξ μi μf Pi Pf μseq vseq Pseq Useq Yseq PΔseq) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ Useq k * (Pseq k)⁻¹
    ∀ k ≤ N, puCovTrajectory D.ceEstA D.ceEstB Pξ D Kseq Pi μseq vseq k ≤ Pseq k := by
  intro Kseq k hk
  induction k with
  | zero =>
    rw [puCovTrajectory_zero, hfeas.2.2.2.1]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hPk : (Pseq k).PosDef := hfeas.posDef_P hPi hPξ k hkN.le
    have ihk := ih hkN.le
    rcases hfeas.1 k hkN with ⟨_, hPnext, hLMI2, hLMI1⟩
    have hY : Useq k * (Pseq k)⁻¹ * (Useq k)ᵀ ≤ Yseq k :=
      (posSemidef_puRelaxationLMI2_iff (Yseq k) (Useq k) hPk).mp hLMI2
    have hΔ : ∀ i : Fin T,
        (D.puSigma i ⬝ᵥ μseq k + D.puTau i ⬝ᵥ vseq k) ^ 2 • Pξ ≤ PΔseq k i := fun i ↦
      (posSemidef_puRelaxationLMI1_iff (PΔseq k i) hPξ _).mp (hLMI1 i)
    have hmono := puFeedbackCovStep_mono D.ceEstA D.ceEstB hPξ.posSemidef D (Kseq k) ihk
      (μseq k) (vseq k)
    have hdom := puFeedbackCovStep_le_puRelaxedCovStep D.ceEstA D.ceEstB hPξ.posSemidef D hPk
      (Useq k) (Yseq k) (PΔseq k) (μseq k) (vseq k) hY hΔ
    rw [puCovTrajectory_succ]
    refine hmono.trans ?_
    simpa only [Kseq, ← hPnext] using hdom

/-- **PU-DD-DS terminal covariance certificate**: `puCovTrajectory ... N ≤ Pf`. -/
theorem IsPUDDCSRelaxedFeasible.puCovTrajectory_horizon_le {n m T : ℕ}
    {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} {μi μf : Fin n → ℝ}
    {Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {μseq : ℕ → Fin n → ℝ} {vseq : ℕ → Fin m → ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Useq : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {PΔseq : ℕ → Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsPUDDCSRelaxedFeasible D N Pξ μi μf Pi Pf μseq vseq Pseq Useq Yseq PΔseq) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ Useq k * (Pseq k)⁻¹
    puCovTrajectory D.ceEstA D.ceEstB Pξ D Kseq Pi μseq vseq N ≤ Pf := by
  intro Kseq
  exact (hfeas.puCovTrajectory_le hPi hPξ N le_rfl).trans hfeas.2.2.2.2

/-- **PU-DD-DS total cost certificate**: for `Q_k \succeq 0` and `R_k \succeq 0`, the true
closed-loop PU cost under `K_k = U_k Σ_k^{-1}` satisfies
`J(μ, v, P^{true}, K) ≤ J(μ, v, Σ, K) ≤ J_{PU}^{SDP}(μ, v, Σ, Y)`. -/
theorem IsPUDDCSRelaxedFeasible.puCost_certificate {n m T : ℕ}
    {D : TrajectoryDataset n m T} {N : ℕ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} {μi μf : Fin n → ℝ}
    {Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {μseq : ℕ → Fin n → ℝ} {vseq : ℕ → Fin m → ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Useq : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {PΔseq : ℕ → Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hPi : Pi.PosDef) (hPξ : Pξ.PosDef)
    (hfeas : IsPUDDCSRelaxedFeasible D N Pξ μi μf Pi Pf μseq vseq Pseq Useq Yseq PΔseq)
    {Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {R : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ k < N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosSemidef) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ Useq k * (Pseq k)⁻¹
    let Ptrue := puCovTrajectory D.ceEstA D.ceEstB Pξ D Kseq Pi μseq vseq
    totalSeparatedCost N Q R (fun _ ↦ 0) μseq vseq Ptrue Kseq ≤
        totalSeparatedCost N Q R (fun _ ↦ 0) μseq vseq Pseq Kseq ∧
      totalSeparatedCost N Q R (fun _ ↦ 0) μseq vseq Pseq Kseq ≤
        puRelaxedCost N Q R μseq vseq Pseq Yseq := by
  classical
  intro Kseq Ptrue
  have hP_le : ∀ k ≤ N, Ptrue k ≤ Pseq k := hfeas.puCovTrajectory_le hPi hPξ
  have h1 :
      totalSeparatedCost N Q R (fun _ ↦ 0) μseq vseq Ptrue Kseq ≤
        totalSeparatedCost N Q R (fun _ ↦ 0) μseq vseq Pseq Kseq := by
    rw [totalSeparatedCost_def, totalSeparatedCost_def]
    exact add_le_add_right
      (covCost_mono_of_posSemidef N hQ hR (fun k hk ↦ hP_le k hk.le) Kseq) _
  have h2 :
      totalSeparatedCost N Q R (fun _ ↦ 0) μseq vseq Pseq Kseq ≤
        puRelaxedCost N Q R μseq vseq Pseq Yseq := by
    rw [totalSeparatedCost_def, puRelaxedCost_eq_meanCost_add]
    refine add_le_add le_rfl ?_
    rw [covCost_def]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hPk : (Pseq k).PosDef := hfeas.posDef_P hPi hPξ k hkN.le
    let _ : Invertible (Pseq k) := hPk.isUnit.invertible
    have hPkinvs : ((Pseq k)⁻¹).IsSymm := hPk.inv.isHermitian.isSymm
    have hKPKT : Kseq k * Pseq k * (Kseq k)ᵀ = Useq k * (Pseq k)⁻¹ * (Useq k)ᵀ := by
      dsimp [Kseq]
      rw [Matrix.mul_assoc (Useq k) (Pseq k)⁻¹ (Pseq k), Matrix.inv_mul_of_invertible,
        Matrix.mul_one, Matrix.transpose_mul, hPkinvs.eq, Matrix.mul_assoc]
    have hY : Useq k * (Pseq k)⁻¹ * (Useq k)ᵀ ≤ Yseq k :=
      (posSemidef_puRelaxationLMI2_iff (Yseq k) (Useq k) hPk).mp (hfeas.1 k hkN).2.2.1
    rw [covStageCost_def, Matrix.mul_assoc (R k) (Kseq k) (Pseq k),
      Matrix.mul_assoc (R k) (Kseq k * Pseq k) (Kseq k)ᵀ, hKPKT]
    refine add_le_add le_rfl ?_
    rw [← sub_nonneg, ← Matrix.trace_sub, ← Matrix.mul_sub]
    exact trace_mul_nonneg_of_psd (hR k hkN) (Matrix.le_iff.mp hY)
  exact ⟨h1, h2⟩

/-- Non-degenerate `Fin 2` feasibility witness for `IsPUDDCSRelaxedFeasible` and the closed-loop
PU covariance bound on a controllable system with persistently exciting noisy data. -/
theorem exists_puDDCSRelaxedFeasible_fin_two_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (D : TrajectoryDataset 2 2 4)
      (Pξ Pi Pf : Matrix (Fin 2) (Fin 2) ℝ) (μi μf : Fin 2 → ℝ)
      (μseq : ℕ → Fin 2 → ℝ) (vseq : ℕ → Fin 2 → ℝ)
      (Pseq Useq Yseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (PΔseq : ℕ → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.IsControllable A B ∧ D.IsRealizationOf A B ∧ D.HasPEData ∧
        D.ceEstA ≠ 0 ∧ D.ceEstB ≠ 0 ∧ Pi.PosDef ∧ Pξ.PosDef ∧
        Useq 0 ≠ 0 ∧ μi ≠ 0 ∧ vseq 0 ≠ 0 ∧
        IsPUDDCSRelaxedFeasible D 1 Pξ μi μf Pi Pf μseq vseq Pseq Useq Yseq PΔseq ∧
        puCovTrajectory D.ceEstA D.ceEstB Pξ D (fun k ↦ Useq k * (Pseq k)⁻¹) Pi μseq vseq 1 ≤
          Pf := by
  let D := samplePUD
  let Pξ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Pi : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μi : Fin 2 → ℝ := ![1, 0]
  let vseq : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let μseq : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then μi else meanStep D.ceEstA D.ceEstB μi (vseq 0)
  let μf : Fin 2 → ℝ := μseq 1
  let Useq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let Yseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let PΔseq : ℕ → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ i ↦ (D.puSigma i ⬝ᵥ μi + D.puTau i ⬝ᵥ vseq 0) ^ 2 • Pξ
  let Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then Pi else
      puRelaxedCovStep D.ceEstA D.ceEstB Pξ D Pi (Useq 0) (Yseq 0) (PΔseq 0)
  let Pf : Matrix (Fin 2) (Fin 2) ℝ := Pseq 1
  have hPi : Pi.PosDef := Matrix.PosDef.one
  have hPξ : Pξ.PosDef := Matrix.PosDef.one
  have hμi : μi ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [μi] at h0
  have hv0 : vseq 0 ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp [vseq] at h1
  have hfeas : IsPUDDCSRelaxedFeasible D 1 Pξ μi μf Pi Pf μseq vseq Pseq Useq Yseq PΔseq := by
    rw [isPUDDCSRelaxedFeasible_iff]
    refine ⟨fun k hk ↦ ?_, rfl, rfl, rfl, le_rfl⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    refine ⟨by simp [μseq], by simp [Pseq], ?_, fun i ↦ ?_⟩
    · rw [posSemidef_puRelaxationLMI2_iff (Yseq 0) (Useq 0) (by simpa [Pseq] using hPi)]
      simp [Pseq, Pi, Useq, Yseq]
    · rw [posSemidef_puRelaxationLMI1_iff _ hPξ]
      simp [PΔseq, μseq]
  exact ⟨samplePUA, samplePUB, D, Pξ, Pi, Pf, μi, μf, μseq, vseq, Pseq, Useq, Yseq, PΔseq,
    samplePU_isControllable, samplePU_isRealizationOf, samplePU_hasPEData,
    samplePU_ceEstA_ne_zero, samplePU_ceEstB_ne_zero, hPi, hPξ,
    one_ne_zero, hμi, hv0, hfeas, hfeas.puCovTrajectory_horizon_le hPi hPξ⟩

end DeterministicPUFormulation

end Papers.arxiv_2408_02777
