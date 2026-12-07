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

public import PaperLib.Optimization.Control.QParameterization
public import PaperLib.Optimization.Control.SystemLevelSynthesis
public import Papers.arxiv_2408_02777.DatasetDefs

/-!
# Robust Data-Driven Mean Steering and SLS Parameterization (`arXiv:2408.02777v1`)

This module formalizes Section 6.1 and the system-response parameterization of Section 6.2 of
Joshua Pilipovsky and Panagiotis Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"*
(`arXiv:2408.02777v1`, `main_revision_v2.tex`, lines 1159–1346)
under standard Lean axioms:

1. **Section 6.1 (`sec:RDDMS`)**: certainty-equivalence parameter deviations (`estErrorA`,
   `estErrorB`, `modelErrorRadius`), exact error-propagation identity
   `[ΔB ΔA] S = -ΔΞ_{0,T}`, persistent-excitation singular-value error bounds, causal
   state-history feedback (`slsStage`, `slsBlock`), nominal quadratic cost (`rddmsNominalCost`),
   polyhedral constraints (`IsRDDMSStageConstrained`, `rddmsConstraintMatrix`,
   `rddmsConstraintRHS`), and robust DD-MS feasibility (`IsRDDMSFeasible`).
2. **Section 6.2 (`Lmat;def`–`thm:system_response_uncertainty`)**: block downshift (`slsDownshift`),
   lifted system matrices (`slsLiftInput`, `slsLiftState`, `slsInitVec`), compact rollout
   equivalence (`sls_compact_rollout_iff`), nominal and uncertain SLS system-response
   characterizations (`system_response_forward`, `system_response_converse`,
   `system_response_characterization`, `system_response_uncertainty`,
   `system_response_uncertainty_trajectory`), block slice operators (`slsColZero`, `slsColTail`,
   `slsRowZero`, `slsRowTail`), and the perturbation operator `slsPerturbLambda`.

## Main declarations

- `Papers.arxiv_2408_02777.TrajectoryDataset.estErrorA`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.estErrorB`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.fromCols_estErrorB_estErrorA`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.modelErrorRadius`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.meanStep_eq_ceEst_add_error`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf.modelEstError_mul_Smat`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf.spectralNorm_noiseEstError_eq`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.HasPEData.singularValue_min_Smat_pos`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.singularValue_min_mul_spectralNorm_le_mul_Smat`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.singularValue_min_mul_spectralNorm_modelEstError_le`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.spectralNorm_modelEstError_le_div`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.spectralNorm_sub_ceEstA_le`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.spectralNorm_sub_ceEstB_le`.
- `Papers.arxiv_2408_02777.slsStage`, `Papers.arxiv_2408_02777.slsBlock`,
  `Papers.arxiv_2408_02777.slsStage_mulVec_of_isBlockLowerTriangular`,
  `Papers.arxiv_2408_02777.rddmsNominalCost`,
  `Papers.arxiv_2408_02777.IsRDDMSStageConstrained`,
  `Papers.arxiv_2408_02777.rddmsConstraintMatrix`,
  `Papers.arxiv_2408_02777.rddmsConstraintRHS`,
  `Papers.arxiv_2408_02777.rddmsConstraintMatrix_mulVec_le_iff`,
  `Papers.arxiv_2408_02777.IsRDDMSFeasible`.
- `Papers.arxiv_2408_02777.slsDownshift`, `Papers.arxiv_2408_02777.slsLiftInput`,
  `Papers.arxiv_2408_02777.slsLiftState`, `Papers.arxiv_2408_02777.slsInitVec`,
  `Papers.arxiv_2408_02777.sls_compact_rollout_iff`,
  `Papers.arxiv_2408_02777.isStrictBlockLowerTriangular_slsClosedLoopOp`,
  `Papers.arxiv_2408_02777.isUnit_one_sub_slsClosedLoopOp`,
  `Papers.arxiv_2408_02777.slsNominalPhiX`, `Papers.arxiv_2408_02777.slsNominalPhiU`,
  `Papers.arxiv_2408_02777.sls_closedLoop_response_iff`,
  `Papers.arxiv_2408_02777.system_response_forward`,
  `Papers.arxiv_2408_02777.system_response_converse`,
  `Papers.arxiv_2408_02777.system_response_characterization`,
  `Papers.arxiv_2408_02777.system_response_uncertainty`,
  `Papers.arxiv_2408_02777.system_response_uncertainty_trajectory`,
  `Papers.arxiv_2408_02777.slsColZero`, `Papers.arxiv_2408_02777.slsColTail`,
  `Papers.arxiv_2408_02777.slsRowZero`, `Papers.arxiv_2408_02777.slsRowTail`,
  `Papers.arxiv_2408_02777.slsCol_mul_slsRow_decomp`,
  `Papers.arxiv_2408_02777.slsPerturbLambda`.

## Source correspondence

Corresponds to `main_revision_v2.tex`, Section `\label{sec:RDDDS}`
(lines 1159–1346):
- Subsection `\label{sec:RDDMS}` (lines 1159–1213, `\label{eq:mean_cost}`–
  `\label{eq:constraints_RDDMS}`): `TrajectoryDataset.estErrorA`,
  `TrajectoryDataset.estErrorB`, `TrajectoryDataset.modelErrorRadius`,
  `TrajectoryDataset.IsRealizationOf.modelEstError_mul_Smat`,
  `TrajectoryDataset.IsRealizationOf.spectralNorm_noiseEstError_eq`,
  `TrajectoryDataset.HasPEData.singularValue_min_Smat_pos`,
  `TrajectoryDataset.spectralNorm_modelEstError_le_div`, `slsStage`, `slsBlock`,
  `slsStage_mulVec_of_isBlockLowerTriangular`, `rddmsNominalCost`, `IsRDDMSStageConstrained`,
  `rddmsConstraintMatrix`, `rddmsConstraintRHS`, `rddmsConstraintMatrix_mulVec_le_iff`,
  `IsRDDMSFeasible`.
- Subsection 6.2: `slsDownshift`, `slsLiftInput`, `slsLiftState`,
  `slsInitVec`, `sls_compact_rollout_iff`, `slsNominalPhiX`, `slsNominalPhiU`,
  `sls_closedLoop_response_iff`.
- Theorem `\label{thm:system_response}`:
  `system_response_forward`, `system_response_converse`, `system_response_characterization`.
- Theorem `\label{thm:system_response_uncertainty}`:
  `system_response_uncertainty`, `system_response_uncertainty_trajectory`.
- Block partition and perturbation operator (`\label{eq:CL_system_response_uncertainty}`–
  `\label{eq:SLS_expansion}` and lines 1341–1346, 1380–1381): `slsColZero`, `slsColTail`,
  `slsRowZero`, `slsRowTail`, `slsCol_mul_slsRow_decomp`, `slsPerturbLambda`.
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix

/-! ### 1. Section 6.1: Model Mismatch, Error Propagation, and R-DD-MS Formulation -/

namespace TrajectoryDataset

section
variable {n m T : ℕ} (D : TrajectoryDataset n m T)

/-- State-matrix certainty-equivalence estimation deviation $\Delta A = A - \hat{A}$. -/
noncomputable def estErrorA (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A - D.ceEstA
/-- Definitional expansion of `TrajectoryDataset.estErrorA`. -/
theorem estErrorA_def (A : Matrix (Fin n) (Fin n) ℝ) : D.estErrorA A = A - D.ceEstA := by rfl
/-- Entrywise expansion of `TrajectoryDataset.estErrorA`. -/
@[simp, grind =] lemma estErrorA_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    D.estErrorA A i j = A i j - D.ceEstA i j := by rfl

/-- Input-matrix certainty-equivalence estimation deviation $\Delta B = B - \hat{B}$. -/
noncomputable def estErrorB (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  B - D.ceEstB
/-- Definitional expansion of `TrajectoryDataset.estErrorB`. -/
theorem estErrorB_def (B : Matrix (Fin n) (Fin m) ℝ) : D.estErrorB B = B - D.ceEstB := by rfl
/-- Entrywise expansion of `TrajectoryDataset.estErrorB`. -/
@[simp, grind =] lemma estErrorB_apply (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    D.estErrorB B i j = B i j - D.ceEstB i j := by rfl

/-- Block concatenation $[\Delta B \ \Delta A]$ equals `D.modelEstError A B`. -/
@[simp] theorem fromCols_estErrorB_estErrorA (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.fromCols (D.estErrorB B) (D.estErrorA A) = D.modelEstError A B := by
  ext i (j | j) <;> rfl

/-- Induced model-error spectral radius $\alpha = \rho / \sigma_{\min}(\mathcal{S})$. -/
noncomputable def modelErrorRadius (ρ : ℝ) : ℝ := ρ / D.Smat.singularValue (m + n - 1)
/-- Definitional expansion of `TrajectoryDataset.modelErrorRadius`. -/
theorem modelErrorRadius_def (ρ : ℝ) :
    D.modelErrorRadius ρ = ρ / D.Smat.singularValue (m + n - 1) := by rfl

/-- True one-step mean dynamics decomposed around the CE estimates $(\hat{A}, \hat{B})$. -/
theorem meanStep_eq_ceEst_add_error (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    meanStep A B μ v =
      meanStep (D.ceEstA + (A - D.ceEstA)) (D.ceEstB + (B - D.ceEstB)) μ v := by
  rw [add_sub_cancel, add_sub_cancel]

end

section
variable {n m T : ℕ}

/-- Exact error-propagation identity $[\Delta B \ \Delta A] \mathcal{S} = -\Delta \Xi_{0,T}$. -/
theorem IsRealizationOf.modelEstError_mul_Smat {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} (h : D.IsRealizationOf A B) :
    D.modelEstError A B * D.Smat = -D.noiseEstError := by
  rw [D.modelEstError_def, D.ceSystemEst_def, Matrix.sub_mul, h.X1T_sub_Ξ0T_eq.symm,
    Matrix.mul_assoc, D.noiseEstError_def, D.mleNoiseEst_def, D.dataNullProj_def, Matrix.mul_sub,
    Matrix.mul_one]; abel

/-- Spectral-norm identity $\|\Delta \Xi_{0,T}\| = \|[\Delta B \ \Delta A] \mathcal{S}\|$. -/
theorem IsRealizationOf.spectralNorm_noiseEstError_eq {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} (h : D.IsRealizationOf A B) :
    Matrix.spectralNorm D.noiseEstError =
      Matrix.spectralNorm (D.modelEstError A B * D.Smat) := by
  rw [h.modelEstError_mul_Smat, Matrix.spectralNorm_neg]

/-- Under persistency of excitation with $0 < m + n$, $\sigma_{\min}(\mathcal{S}) > 0$. -/
theorem HasPEData.singularValue_min_Smat_pos {D : TrajectoryDataset n m T}
    (hPE : D.HasPEData) (hmn : 0 < m + n) : 0 < D.Smat.singularValue (m + n - 1) := by
  apply Matrix.singularValue_pos_of_lt_rank; rw [D.hasPEData_def.mp hPE]; omega

private lemma spectralNorm_submatrix_col_inj_le {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (M : Matrix α γ ℝ) {f : β → γ}
    (hf : Function.Injective f) :
    Matrix.spectralNorm (M.submatrix id f) ≤ Matrix.spectralNorm M := by
  let E : Matrix γ β ℝ := (1 : Matrix γ γ ℝ).submatrix id f
  have hE : E.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    simp [Matrix.mul_apply, E, Matrix.one_apply, hf.eq_iff, eq_comm]
  rw [show M.submatrix id f = M * E from by ext i j; simp [E, Matrix.mul_apply, Matrix.one_apply]]
  exact (Matrix.spectralNorm_mul_le M E).trans
    (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg M) hE.spectralNorm_le_one)

/-- Spectral-norm lower bound $\sigma_{\min}(\mathcal{S}) \|M\| \le \|M \mathcal{S}\|$. -/
theorem singularValue_min_mul_spectralNorm_le_mul_Smat (D : TrajectoryDataset n m T)
    (M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) (hmn : 0 < m + n) :
    D.Smat.singularValue (m + n - 1) * Matrix.spectralNorm M ≤
      Matrix.spectralNorm (M * D.Smat) := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let P : Matrix (Fin m ⊕ Fin n) (Fin (m + n)) ℝ := (1 : Matrix _ _ ℝ).submatrix e id
  have hP : P.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    simp [P, Matrix.mul_apply, Matrix.one_apply, ← e.eq_symm_apply]
  have hPP : P * Pᵀ = 1 := by
    ext a b; simp [P, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff, eq_comm]
  let A_re : Matrix (Fin T) (Fin (m + n)) ℝ := D.Smatᵀ * P
  have hS_eq : D.Smatᵀ = A_re * Pᵀ := by dsimp [A_re]; rw [Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hsing : D.Smat.singularValue (m + n - 1) = A_re.singularValue (m + n - 1) := by
    rw [← Matrix.singularValue_transpose D.Smat, hS_eq, hP.singularValue_mul_transpose_right]
  by_cases hσ : D.Smat.singularValue (m + n - 1) = 0
  · rw [hσ, zero_mul]; exact Matrix.spectralNorm_nonneg _
  · have hσpos : 0 < D.Smat.singularValue (m + n - 1) :=
      lt_of_le_of_ne (Matrix.singularValue_nonneg _ _) (Ne.symm hσ)
    have hPT : (Pᵀ).IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]; exact hPP
    rw [← Matrix.spectralNorm_transpose M, ← le_div_iff₀' hσpos,
      Matrix.spectralNorm_le_iff (div_nonneg (Matrix.spectralNorm_nonneg _) hσpos.le)]
    intro y
    let x : EuclideanSpace ℝ (Fin (m + n)) := Pᵀ.toEuclideanLin (Mᵀ.toEuclideanLin y)
    have hAx : A_re.toEuclideanLin x = (M * D.Smat)ᵀ.toEuclideanLin y := by
      simp only [x, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc, ← hS_eq, Matrix.transpose_mul]
    have hmin := Matrix.singularValue_min_mul_norm_le_norm_apply hmn A_re x
    rw [← hsing, hPT.norm_toEuclideanLin, hAx] at hmin
    have hup := Matrix.norm_toEuclideanLin_le_spectralNorm (M * D.Smat)ᵀ y
    rw [Matrix.spectralNorm_transpose] at hup
    rw [div_mul_eq_mul_div, le_div_iff₀ hσpos, mul_comm _ (D.Smat.singularValue _)]
    exact hmin.trans hup

/-- Noise-to-model singular-value lower bound
$\sigma_{\min}(\mathcal{S}) \|[\Delta B \ \Delta A]\| \le \|\Delta \Xi_{0,T}\|$. -/
theorem singularValue_min_mul_spectralNorm_modelEstError_le {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (h : D.IsRealizationOf A B) (_hPE : D.HasPEData) (hmn : 0 < m + n) :
    D.Smat.singularValue (m + n - 1) * Matrix.spectralNorm (D.modelEstError A B) ≤
      Matrix.spectralNorm D.noiseEstError := by
  rw [h.spectralNorm_noiseEstError_eq]
  exact D.singularValue_min_mul_spectralNorm_le_mul_Smat (D.modelEstError A B) hmn

/-- Under persistency of excitation, $\|\Delta \Xi_{0,T}\| \le \rho$ implies
$\|[\Delta B \ \Delta A]\| \le \rho / \sigma_{\min}(\mathcal{S})$. -/
theorem spectralNorm_modelEstError_le_div {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {ρ : ℝ}
    (h : D.IsRealizationOf A B) (hPE : D.HasPEData) (hmn : 0 < m + n)
    (hρ : Matrix.spectralNorm D.noiseEstError ≤ ρ) :
    Matrix.spectralNorm (D.modelEstError A B) ≤ ρ / D.Smat.singularValue (m + n - 1) := by
  rw [le_div_iff₀ (hPE.singularValue_min_Smat_pos hmn)]
  linarith [D.singularValue_min_mul_spectralNorm_modelEstError_le h hPE hmn]

/-- Individual block bound $\|A - \hat{A}\| \le \|[\Delta B \ \Delta A]\|$. -/
theorem spectralNorm_sub_ceEstA_le (D : TrajectoryDataset n m T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.spectralNorm (A - D.ceEstA) ≤ Matrix.spectralNorm (D.modelEstError A B) := by
  rw [← show (D.modelEstError A B).submatrix id Sum.inr = A - D.ceEstA by
    rw [← D.fromCols_estErrorB_estErrorA A B, D.estErrorA_def]; rfl]
  exact spectralNorm_submatrix_col_inj_le (D.modelEstError A B) Sum.inr_injective

/-- Individual block bound $\|B - \hat{B}\| \le \|[\Delta B \ \Delta A]\|$. -/
theorem spectralNorm_sub_ceEstB_le (D : TrajectoryDataset n m T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.spectralNorm (B - D.ceEstB) ≤ Matrix.spectralNorm (D.modelEstError A B) := by
  rw [← show (D.modelEstError A B).submatrix id Sum.inl = B - D.ceEstB by
    rw [← D.fromCols_estErrorB_estErrorA A B, D.estErrorB_def]; rfl]
  exact spectralNorm_submatrix_col_inj_le (D.modelEstError A B) Sum.inl_injective

end
end TrajectoryDataset

/-- Stage-$k$ vector slice $z_k \in R^\alpha$ of $z : \mathrm{Fin}\,T \times \alpha \to R$. -/
def slsStage {T : ℕ} {α R : Type*} (z : Fin T × α → R) (k : Fin T) : α → R := fun r ↦ z (k, r)
/-- Definitional expansion of `slsStage`. -/
theorem slsStage_def {T : ℕ} {α R : Type*} (z : Fin T × α → R) (k : Fin T) :
    slsStage z k = fun r ↦ z (k, r) := by rfl
/-- Entrywise expansion of `slsStage`. -/
@[simp, grind =] lemma slsStage_apply {T : ℕ} {α R : Type*} (z : Fin T × α → R) (k : Fin T)
    (r : α) : slsStage z k r = z (k, r) := by rfl
/-- Stacking `slsStage z` recovers `z`. -/
@[simp] lemma stackVec_slsStage {T : ℕ} {α R : Type*} (z : Fin T × α → R) :
    Matrix.stackVec (slsStage z) = z := by ext ⟨k, r⟩; rfl
/-- Slicing `Matrix.stackVec x` at stage `k` returns `x k`. -/
@[simp] lemma slsStage_stackVec {T : ℕ} {α R : Type*} (x : Fin T → α → R) (k : Fin T) :
    slsStage (Matrix.stackVec x) k = x k := by rfl

/-- Block $(k, i)$ submatrix $M_{k, i} \in R^{\alpha \times \beta}$ of a horizon block matrix. -/
def slsBlock {T₁ T₂ : ℕ} {α β R : Type*} (M : Matrix (Fin T₁ × α) (Fin T₂ × β) R)
    (k : Fin T₁) (i : Fin T₂) : Matrix α β R := Matrix.of fun r c ↦ M (k, r) (i, c)
/-- Definitional expansion of `slsBlock`. -/
theorem slsBlock_def {T₁ T₂ : ℕ} {α β R : Type*} (M : Matrix (Fin T₁ × α) (Fin T₂ × β) R)
    (k : Fin T₁) (i : Fin T₂) :
    slsBlock M k i = Matrix.of fun r c ↦ M (k, r) (i, c) := by rfl
/-- Entrywise expansion of `slsBlock`. -/
@[simp, grind =] lemma slsBlock_apply {T₁ T₂ : ℕ} {α β R : Type*}
    (M : Matrix (Fin T₁ × α) (Fin T₂ × β) R) (k : Fin T₁) (i : Fin T₂) (r : α) (c : β) :
    slsBlock M k i r c = M (k, r) (i, c) := by rfl

/-- Causal state-history mean feedback identity $(L \mu)_k = \sum_{i \le k} L_{k, i} \mu_i$. -/
theorem slsStage_mulVec_of_isBlockLowerTriangular {N n m : ℕ}
    {L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ} (hL : L.IsBlockLowerTriangular)
    (μ : Fin (N + 1) × Fin n → ℝ) (k : Fin (N + 1)) :
    slsStage (L *ᵥ μ) k = ∑ i ∈ Finset.univ.filter (· ≤ k), slsBlock L k i *ᵥ slsStage μ i := by
  ext r
  simp only [slsStage_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
    slsBlock_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k)]
  conv_lhs =>
    rhs
    rw [Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun c _ ↦ by
      rw [hL k i r c (lt_of_not_ge (Finset.mem_filter.mp hi).2), zero_mul]]
  rw [add_zero]

section
variable {n m qx qxN qu N : ℕ}

/-- Nominal horizon mean objective $\bar{\mathcal{J}}_\mu$ over stages $k = 0 \dots N$. -/
def rddmsNominalCost (N : ℕ) (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ) (xr : Fin (N + 1) → Fin n → ℝ)
    (μbar : Fin (N + 1) × Fin n → ℝ) (vbar : Fin (N + 1) × Fin m → ℝ) : ℝ :=
  ∑ k : Fin (N + 1), meanStageCost (Q k) (R k) (xr k) (slsStage μbar k) (slsStage vbar k)
/-- Definitional expansion of `rddmsNominalCost`. -/
theorem rddmsNominalCost_def (N : ℕ) (Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ) (xr : Fin (N + 1) → Fin n → ℝ)
    (μbar : Fin (N + 1) × Fin n → ℝ) (vbar : Fin (N + 1) × Fin m → ℝ) :
    rddmsNominalCost N Q R xr μbar vbar =
      ∑ k : Fin (N + 1),
        meanStageCost (Q k) (R k) (xr k) (slsStage μbar k) (slsStage vbar k) := by
  rfl

/-- Polyhedral transient-state, terminal-state, and control-input constraints. -/
def IsRDDMSStageConstrained (N : ℕ)
    (Fx : Matrix (Fin qx) (Fin n) ℝ) (bx : Fin qx → ℝ)
    (FxN : Matrix (Fin qxN) (Fin n) ℝ) (bxN : Fin qxN → ℝ)
    (Fu : Matrix (Fin qu) (Fin m) ℝ) (bu : Fin qu → ℝ)
    (μ : Fin (N + 1) × Fin n → ℝ) (v : Fin (N + 1) × Fin m → ℝ) : Prop :=
  (∀ k : Fin N, Fx *ᵥ slsStage μ k.castSucc ≤ bx) ∧
    FxN *ᵥ slsStage μ (Fin.last N) ≤ bxN ∧ (∀ k : Fin (N + 1), Fu *ᵥ slsStage v k ≤ bu)
/-- Characterization of `IsRDDMSStageConstrained`. -/
@[simp, grind =] theorem isRDDMSStageConstrained_iff
    {Fx : Matrix (Fin qx) (Fin n) ℝ} {bx : Fin qx → ℝ}
    {FxN : Matrix (Fin qxN) (Fin n) ℝ} {bxN : Fin qxN → ℝ}
    {Fu : Matrix (Fin qu) (Fin m) ℝ} {bu : Fin qu → ℝ}
    {μ : Fin (N + 1) × Fin n → ℝ} {v : Fin (N + 1) × Fin m → ℝ} :
    IsRDDMSStageConstrained N Fx bx FxN bxN Fu bu μ v ↔
      (∀ k : Fin N, Fx *ᵥ slsStage μ k.castSucc ≤ bx) ∧
        FxN *ᵥ slsStage μ (Fin.last N) ≤ bxN ∧
        (∀ k : Fin (N + 1), Fu *ᵥ slsStage v k ≤ bu) := by
  exact Iff.rfl

/-- Stacked polyhedral constraint matrix $F = \mathrm{blkdiag}(F_x,\dots,F_x,F_{x_N},F_u,\dots)$. -/
def rddmsConstraintMatrix (N : ℕ) (Fx : Matrix (Fin qx) (Fin n) ℝ)
    (FxN : Matrix (Fin qxN) (Fin n) ℝ) (Fu : Matrix (Fin qu) (Fin m) ℝ) :
    Matrix ((Fin N × Fin qx ⊕ Fin qxN) ⊕ (Fin (N + 1) × Fin qu))
      ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromRows
      (Matrix.of fun (kr : Fin N × Fin qx) (sc : Fin (N + 1) × Fin n) ↦
        if kr.1.castSucc = sc.1 then Fx kr.2 sc.2 else 0)
      (Matrix.of fun (r : Fin qxN) (sc : Fin (N + 1) × Fin n) ↦
        if Fin.last N = sc.1 then FxN r sc.2 else 0))
    0 0 (Matrix.blockDiagRepeat (κ := Fin (N + 1)) Fu)
/-- Definitional expansion of `rddmsConstraintMatrix`. -/
theorem rddmsConstraintMatrix_def (N : ℕ) (Fx : Matrix (Fin qx) (Fin n) ℝ)
    (FxN : Matrix (Fin qxN) (Fin n) ℝ) (Fu : Matrix (Fin qu) (Fin m) ℝ) :
    rddmsConstraintMatrix N Fx FxN Fu = Matrix.fromBlocks
      (Matrix.fromRows
        (Matrix.of fun (kr : Fin N × Fin qx) (sc : Fin (N + 1) × Fin n) ↦
          if kr.1.castSucc = sc.1 then Fx kr.2 sc.2 else 0)
        (Matrix.of fun (r : Fin qxN) (sc : Fin (N + 1) × Fin n) ↦
          if Fin.last N = sc.1 then FxN r sc.2 else 0))
      0 0 (Matrix.blockDiagRepeat (κ := Fin (N + 1)) Fu) := by
  rfl

/-- Stacked polyhedral right-hand-side vector $b = [b_x;\dots;b_x;b_{x_N};b_u;\dots;b_u]$. -/
def rddmsConstraintRHS (N : ℕ) (bx : Fin qx → ℝ) (bxN : Fin qxN → ℝ) (bu : Fin qu → ℝ) :
    (Fin N × Fin qx ⊕ Fin qxN) ⊕ (Fin (N + 1) × Fin qu) → ℝ :=
  Sum.elim (Sum.elim (fun kr ↦ bx kr.2) bxN) (fun kr ↦ bu kr.2)
/-- Definitional expansion of `rddmsConstraintRHS`. -/
theorem rddmsConstraintRHS_def (N : ℕ) (bx : Fin qx → ℝ) (bxN : Fin qxN → ℝ) (bu : Fin qu → ℝ) :
    rddmsConstraintRHS N bx bxN bu =
      Sum.elim (Sum.elim (fun kr ↦ bx kr.2) bxN) (fun kr ↦ bu kr.2) := by
  rfl

/-- Compact stacked inequality $F [\mu; v] \le b$ is equivalent to `IsRDDMSStageConstrained`. -/
theorem rddmsConstraintMatrix_mulVec_le_iff (N : ℕ)
    (Fx : Matrix (Fin qx) (Fin n) ℝ) (bx : Fin qx → ℝ)
    (FxN : Matrix (Fin qxN) (Fin n) ℝ) (bxN : Fin qxN → ℝ)
    (Fu : Matrix (Fin qu) (Fin m) ℝ) (bu : Fin qu → ℝ)
    (μ : Fin (N + 1) × Fin n → ℝ) (v : Fin (N + 1) × Fin m → ℝ) :
    rddmsConstraintMatrix N Fx FxN Fu *ᵥ Sum.elim μ v ≤ rddmsConstraintRHS N bx bxN bu ↔
      IsRDDMSStageConstrained N Fx bx FxN bxN Fu bu μ v := by
  have hrow : ∀ j, (rddmsConstraintMatrix N Fx FxN Fu *ᵥ Sum.elim μ v) j =
      match j with
      | .inl (.inl (k, r)) => (Fx *ᵥ slsStage μ k.castSucc) r
      | .inl (.inr r) => (FxN *ᵥ slsStage μ (Fin.last N)) r
      | .inr (k, r) => (Fu *ᵥ slsStage v k) r := by
    rintro ((⟨k, r⟩ | r) | ⟨k, r⟩) <;>
      simp [rddmsConstraintMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, eq_comm]
  exact ⟨fun h ↦ ⟨fun k r ↦ by simpa [hrow, rddmsConstraintRHS_def] using h (.inl (.inl (k, r))),
      fun r ↦ by simpa [hrow, rddmsConstraintRHS_def] using h (.inl (.inr r)),
      fun k r ↦ by simpa [hrow, rddmsConstraintRHS_def] using h (.inr (k, r))⟩,
    fun ⟨hx, hxN, hu⟩ j ↦ by
      rcases j with ((⟨k, r⟩ | r) | ⟨k, r⟩) <;>
        [simpa [hrow, rddmsConstraintRHS_def] using hx k r;
         simpa [hrow, rddmsConstraintRHS_def] using hxN r;
         simpa [hrow, rddmsConstraintRHS_def] using hu k r]⟩

/-- Robust DD-MS feasibility predicate for a causal state-history feedback gain $L$. -/
def IsRDDMSFeasible (N : ℕ)
    (Ahat : Matrix (Fin n) (Fin n) ℝ) (Bhat : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (εA εB : ℝ)
    (Fx : Matrix (Fin qx) (Fin n) ℝ) (bx : Fin qx → ℝ)
    (FxN : Matrix (Fin qxN) (Fin n) ℝ) (bxN : Fin qxN → ℝ)
    (Fu : Matrix (Fin qu) (Fin m) ℝ) (bu : Fin qu → ℝ)
    (L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ) : Prop :=
  L.IsBlockLowerTriangular ∧
    ∀ (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
      (μ : Fin (N + 1) × Fin n → ℝ) (v : Fin (N + 1) × Fin m → ℝ),
      Matrix.spectralNorm ΔA ≤ εA → Matrix.spectralNorm ΔB ≤ εB → slsStage μ 0 = μ₀ →
      (∀ k : Fin N, slsStage μ k.succ =
        meanStep (Ahat + ΔA) (Bhat + ΔB)
          (slsStage μ k.castSucc) (slsStage v k.castSucc)) →
      v = L *ᵥ μ → IsRDDMSStageConstrained N Fx bx FxN bxN Fu bu μ v
/-- Characterization of `IsRDDMSFeasible`. -/
@[simp, grind =] theorem isRDDMSFeasible_iff
    {Ahat : Matrix (Fin n) (Fin n) ℝ} {Bhat : Matrix (Fin n) (Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {εA εB : ℝ}
    {Fx : Matrix (Fin qx) (Fin n) ℝ} {bx : Fin qx → ℝ}
    {FxN : Matrix (Fin qxN) (Fin n) ℝ} {bxN : Fin qxN → ℝ}
    {Fu : Matrix (Fin qu) (Fin m) ℝ} {bu : Fin qu → ℝ}
    {L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ} :
    IsRDDMSFeasible N Ahat Bhat μ₀ εA εB Fx bx FxN bxN Fu bu L ↔
      L.IsBlockLowerTriangular ∧
        ∀ (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ)
          (μ : Fin (N + 1) × Fin n → ℝ) (v : Fin (N + 1) × Fin m → ℝ),
          Matrix.spectralNorm ΔA ≤ εA → Matrix.spectralNorm ΔB ≤ εB → slsStage μ 0 = μ₀ →
          (∀ k : Fin N, slsStage μ k.succ =
            meanStep (Ahat + ΔA) (Bhat + ΔB)
              (slsStage μ k.castSucc) (slsStage v k.castSucc)) →
          v = L *ᵥ μ → IsRDDMSStageConstrained N Fx bx FxN bxN Fu bu μ v := by
  exact Iff.rfl

end

/-! ### 2. Section 6.2: System-Level Synthesis Parameterization -/

section
variable {n m N : ℕ}

/-- Block-downshift operator $Z \in \mathbb{R}^{(N+1)n \times (N+1)n}$, reusing
`Matrix.blockDownshift`. -/
abbrev slsDownshift (N n : ℕ) : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.blockDownshift N (Fin n) ℝ
/-- Definitional expansion of `slsDownshift`. -/
theorem slsDownshift_def (N n : ℕ) : slsDownshift N n =
    Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0 := by
  ext ⟨t, i⟩ ⟨τ, j⟩
  by_cases h1 : t.val = τ.val + 1 <;> by_cases h2 : i = j <;>
    simp [slsDownshift, Matrix.blockDownshift_apply, h1, h2]
/-- Entrywise expansion of `slsDownshift`. -/
@[grind =] lemma slsDownshift_apply (N n : ℕ) (p q : Fin (N + 1) × Fin n) :
    slsDownshift N n p q = if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0 := by
  rw [slsDownshift_def]; rfl

/-- `slsDownshift N n` is strictly block-lower triangular. -/
theorem isStrictBlockLowerTriangular_slsDownshift (N n : ℕ) :
    (slsDownshift N n).IsStrictBlockLowerTriangular :=
  Matrix.isStrictBlockLowerTriangular_blockDownshift N (Fin n) ℝ

/-- Concatenated input matrix $\mathcal{B} = \mathrm{blkdiag}(I_N, 0) \otimes B$. -/
def slsLiftInput (N : ℕ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin m) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.1.val < N then B p.2 q.2 else 0
/-- Definitional expansion of `slsLiftInput`. -/
theorem slsLiftInput_def (N : ℕ) (B : Matrix (Fin n) (Fin m) ℝ) :
    slsLiftInput N B = Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.1.val < N then B p.2 q.2 else 0 := by
  rfl
/-- Entrywise expansion of `slsLiftInput`. -/
@[simp, grind =] lemma slsLiftInput_apply (N : ℕ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin (N + 1) × Fin n) (q : Fin (N + 1) × Fin m) :
    slsLiftInput N B p q = if p.1 = q.1 ∧ p.1.val < N then B p.2 q.2 else 0 := by rfl
/-- `slsLiftInput N B` is block-lower triangular. -/
theorem isBlockLowerTriangular_slsLiftInput (N : ℕ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (slsLiftInput N B).IsBlockLowerTriangular := fun t τ i j hlt ↦ by
  simp [slsLiftInput_apply, hlt.ne]
/-- Additivity of `slsLiftInput` in `B`. -/
@[simp] lemma slsLiftInput_add (N : ℕ) (B₁ B₂ : Matrix (Fin n) (Fin m) ℝ) :
    slsLiftInput N (B₁ + B₂) = slsLiftInput N B₁ + slsLiftInput N B₂ := by
  ext p q; simp only [slsLiftInput_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Concatenated state matrix $\mathcal{A} = \mathrm{blkdiag}(I_N, 0) \otimes A$. -/
def slsLiftState (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ := slsLiftInput N A
/-- Definitional expansion of `slsLiftState`. -/
theorem slsLiftState_def (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    slsLiftState N A = Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.1.val < N then A p.2 q.2 else 0 := by
  rfl
/-- Identification of `slsLiftState` with `slsLiftInput`. -/
theorem slsLiftState_eq_slsLiftInput (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    slsLiftState N A = slsLiftInput N A := by
  rfl
/-- Entrywise expansion of `slsLiftState`. -/
@[simp, grind =] lemma slsLiftState_apply (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin (N + 1) × Fin n) :
    slsLiftState N A p q = if p.1 = q.1 ∧ p.1.val < N then A p.2 q.2 else 0 := by rfl
/-- `slsLiftState N A` is block-lower triangular. -/
theorem isBlockLowerTriangular_slsLiftState (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (slsLiftState N A).IsBlockLowerTriangular := isBlockLowerTriangular_slsLiftInput N A
/-- Additivity of `slsLiftState` in `A`. -/
@[simp] lemma slsLiftState_add (N : ℕ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    slsLiftState N (A₁ + A₂) = slsLiftState N A₁ + slsLiftState N A₂ := slsLiftInput_add N A₁ A₂

private lemma slsDownshift_mul_perfLiftMatrix {d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    slsDownshift N n * Matrix.perfLiftMatrix N M = slsDownshift N n * slsLiftInput N M := by
  ext ⟨t, i⟩ ⟨τ, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, slsDownshift_apply,
    Matrix.perfLiftMatrix_apply, slsLiftInput_apply]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : t.val = s.val + 1
  · have hsN : s.val < N := by omega
    simp [h, hsN]
  · simp [h]

/-- Initial-mean horizon vector $\tilde{w} = [\mu_0; 0_{Nn}] \in \mathbb{R}^{(N+1)n}$. -/
def slsInitVec (N : ℕ) (μ₀ : Fin n → ℝ) : Fin (N + 1) × Fin n → ℝ :=
  fun p ↦ if p.1 = 0 then μ₀ p.2 else 0
/-- Definitional expansion of `slsInitVec`. -/
theorem slsInitVec_def (N : ℕ) (μ₀ : Fin n → ℝ) :
    slsInitVec N μ₀ = fun p ↦ if p.1 = 0 then μ₀ p.2 else 0 := by rfl
/-- Entrywise expansion of `slsInitVec`. -/
@[simp, grind =] lemma slsInitVec_apply (N : ℕ) (μ₀ : Fin n → ℝ) (p : Fin (N + 1) × Fin n) :
    slsInitVec N μ₀ p = if p.1 = 0 then μ₀ p.2 else 0 := by rfl
/-- Stage `0` of `slsInitVec N μ₀` equals `μ₀`. -/
@[simp] lemma slsStage_slsInitVec_zero (N : ℕ) (μ₀ : Fin n → ℝ) :
    slsStage (slsInitVec N μ₀) 0 = μ₀ := by rfl
/-- Positive stages of `slsInitVec N μ₀` vanish. -/
@[simp] lemma slsStage_slsInitVec_succ (N : ℕ) (μ₀ : Fin n → ℝ) (k : Fin N) :
    slsStage (slsInitVec N μ₀) k.succ = 0 := by
  ext i; simp [slsStage_apply, slsInitVec_apply, Fin.succ_ne_zero]

/-- Entrywise expansion of `slsDownshift N n * slsLiftInput N B`. -/
@[simp] lemma slsDownshift_mul_slsLiftInput_apply (N : ℕ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin (N + 1) × Fin n) (q : Fin (N + 1) × Fin m) :
    (slsDownshift N n * slsLiftInput N B) p q =
      if p.1.val = q.1.val + 1 then B p.2 q.2 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : p.1.val = q.1.val + 1
  · have hqN : q.1.val < N := by omega
    rw [Finset.sum_eq_single q.1 (fun s _ hs ↦ Finset.sum_eq_zero fun l _ ↦ by
        have hne : p.1.val ≠ s.val + 1 := by
          have : s.val ≠ q.1.val := fun hv ↦ hs (Fin.ext hv)
          omega
        simp only [slsDownshift_apply, hne, false_and, ↓reduceIte, zero_mul])
        (fun hq ↦ False.elim (hq (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single p.2 (fun l _ hl ↦ by
        simp only [slsDownshift_apply, hl.symm, and_false, ↓reduceIte, zero_mul])
        (fun hp ↦ False.elim (hp (Finset.mem_univ _)))]
    simp only [slsDownshift_apply, slsLiftInput_apply, h, hqN, and_self, ↓reduceIte, one_mul]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hs : s = q.1
    · subst hs; simp only [slsDownshift_apply, h, false_and, ↓reduceIte, zero_mul]
    · simp only [slsLiftInput_apply, hs, false_and, ↓reduceIte, mul_zero]

/-- Entrywise expansion of `slsDownshift N n * slsLiftState N A`. -/
@[simp] lemma slsDownshift_mul_slsLiftState_apply (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin (N + 1) × Fin n) :
    (slsDownshift N n * slsLiftState N A) p q =
      if p.1.val = q.1.val + 1 then A p.2 q.2 else 0 :=
  slsDownshift_mul_slsLiftInput_apply N A p q

/-- Equivalence between compact rollout $\mu = Z(\mathcal{A} + \mathcal{B}L)\mu + \tilde{w}$ and
stage-by-stage mean dynamics. -/
theorem sls_compact_rollout_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ)
    (wtilde μ : Fin (N + 1) × Fin n → ℝ) :
    μ = (slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L)) *ᵥ μ + wtilde ↔
      slsStage μ 0 = slsStage wtilde 0 ∧
        ∀ k : Fin N, slsStage μ k.succ =
          A *ᵥ slsStage μ k.castSucc + B *ᵥ slsStage (L *ᵥ μ) k.castSucc +
            slsStage wtilde k.succ := by
  have hZ0 : ∀ z : Fin (N + 1) × Fin n → ℝ, slsStage (slsDownshift N n *ᵥ z) 0 = 0 := fun z ↦ by
    ext i; simp [slsStage_apply, Matrix.mulVec, dotProduct]
  have hZs : ∀ (z : Fin (N + 1) × Fin n → ℝ) (k : Fin N),
      slsStage (slsDownshift N n *ᵥ z) k.succ = slsStage z k.castSucc := fun z k ↦ by
    ext i
    simp only [slsStage_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, slsDownshift_apply,
      Fin.val_succ, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single k.castSucc (fun s _ hs ↦ by
        simp [show k.val ≠ s.val from fun hv ↦ hs (Fin.ext (by simpa using hv.symm))])
        (fun hk ↦ False.elim (hk (Finset.mem_univ _)))]; simp
  have hBi : ∀ {d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (v : Fin (N + 1) × Fin d → ℝ) (k : Fin N),
      slsStage (slsLiftInput N M *ᵥ v) k.castSucc = M *ᵥ slsStage v k.castSucc := fun M v k ↦ by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, k.isLt, eq_comm]
  have hstep : ∀ k : Fin N,
      slsStage ((slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L)) *ᵥ μ + wtilde)
        k.succ = A *ᵥ slsStage μ k.castSucc + B *ᵥ slsStage (L *ᵥ μ) k.castSucc +
          slsStage wtilde k.succ := fun k ↦ by
    change slsStage ((slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L)) *ᵥ μ) k.succ +
      slsStage wtilde k.succ = _
    rw [← Matrix.mulVec_mulVec, hZs, Matrix.add_mulVec,
      show slsStage (slsLiftState N A *ᵥ μ + (slsLiftInput N B * L) *ᵥ μ) k.castSucc =
        slsStage (slsLiftInput N A *ᵥ μ) k.castSucc +
          slsStage (slsLiftInput N B *ᵥ (L *ᵥ μ)) k.castSucc by rw [← Matrix.mulVec_mulVec]; rfl,
      hBi, hBi]
  have hzero :
      slsStage ((slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L)) *ᵥ μ + wtilde) 0 =
        slsStage wtilde 0 := by
    change slsStage ((slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L)) *ᵥ μ) 0 +
      slsStage wtilde 0 = _
    rw [← Matrix.mulVec_mulVec, hZ0, zero_add]
  refine ⟨fun h ↦ ⟨by rw [← hzero, ← h], fun k ↦ by rw [← hstep k, ← h]⟩, fun ⟨h0, hk⟩ ↦ ?_⟩
  ext ⟨t, i⟩
  exact Fin.cases (congrFun (h0.trans hzero.symm) i)
    (fun k ↦ congrFun ((hk k).trans (hstep k).symm) i) t

/-- Strict causality of $Z (\mathcal{A} + \mathcal{B} L)$ for block-lower triangular $L$. -/
theorem isStrictBlockLowerTriangular_slsClosedLoopOp (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    {L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ} (hL : L.IsBlockLowerTriangular) :
    (slsDownshift N n *
      (slsLiftState N A + slsLiftInput N B * L)).IsStrictBlockLowerTriangular :=
  (isStrictBlockLowerTriangular_slsDownshift N n).mul_left
    ((isBlockLowerTriangular_slsLiftState N A).add
      ((isBlockLowerTriangular_slsLiftInput N B).mul hL))

/-- For any block-lower triangular $L$, $I - Z (\mathcal{A} + \mathcal{B} L)$ is invertible. -/
theorem isUnit_one_sub_slsClosedLoopOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ} (hL : L.IsBlockLowerTriangular) :
    IsUnit (1 - slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L)) :=
  (isStrictBlockLowerTriangular_slsClosedLoopOp A B hL).isUnit_one_sub

/-- Nominal closed-loop state response map
$\bar{\Phi}_x = (I - Z(\mathcal{A}+\mathcal{B}L))^{-1}$, reusing `Matrix.slsStateResponse`. -/
noncomputable abbrev slsNominalPhiX (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.slsStateResponse N A B L
/-- Definitional expansion of `slsNominalPhiX`. -/
theorem slsNominalPhiX_def (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ) :
    slsNominalPhiX N A B L =
      (1 - slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L))⁻¹ := by
  unfold slsNominalPhiX
  rw [Matrix.slsStateResponse_def, Matrix.mul_add, ← Matrix.mul_assoc,
    slsDownshift_mul_perfLiftMatrix A, slsDownshift_mul_perfLiftMatrix B, Matrix.mul_assoc,
    ← Matrix.mul_add, slsLiftState_eq_slsLiftInput]

/-- Nominal closed-loop input response map $\bar{\Phi}_u = L \bar{\Phi}_x$, reusing
`Matrix.slsInputResponse`. -/
noncomputable abbrev slsNominalPhiU (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.slsInputResponse N A B L
/-- Definitional expansion of `slsNominalPhiU`. -/
theorem slsNominalPhiU_def (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ) :
    slsNominalPhiU N A B L = L * slsNominalPhiX N A B L := by rfl

/-- Closed-loop trajectory characterization under causal feedback $L$. -/
theorem sls_closedLoop_response_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ} (hL : L.IsBlockLowerTriangular)
    (wtilde μ : Fin (N + 1) × Fin n → ℝ) (v : Fin (N + 1) × Fin m → ℝ) :
    (μ = (slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L)) *ᵥ μ + wtilde ∧
      v = L *ᵥ μ) ↔
      (μ = slsNominalPhiX N A B L *ᵥ wtilde ∧ v = slsNominalPhiU N A B L *ᵥ wtilde) := by
  set G := slsDownshift N n * (slsLiftState N A + slsLiftInput N B * L)
  have hdet : IsUnit (1 - G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_slsClosedLoopOp A B hL)
  refine ⟨fun ⟨hμ, hv⟩ ↦ ?_, fun ⟨hμ, hv⟩ ↦ ?_⟩
  · have h1 : (1 - G) *ᵥ μ = wtilde := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; nth_rw 1 [hμ]; abel
    have hμ' : μ = slsNominalPhiX N A B L *ᵥ wtilde := by
      rw [slsNominalPhiX_def, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
    exact ⟨hμ', by rw [hv, hμ', slsNominalPhiU_def, Matrix.mulVec_mulVec]⟩
  · have h1 : (1 - G) *ᵥ μ = wtilde := by
      rw [hμ, slsNominalPhiX_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec]
    exact ⟨by rw [← h1, Matrix.sub_mulVec, Matrix.one_mulVec]; abel,
      by rw [hv, hμ, slsNominalPhiU_def, Matrix.mulVec_mulVec]⟩

/-- Forward SLS affine subspace characterization for causal feedback $L$, delegating to
`Matrix.sls_achievable_of_feedback`. -/
theorem system_response_forward (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ} (hL : L.IsBlockLowerTriangular) :
    (slsNominalPhiX N A B L).IsBlockLowerTriangular ∧
      (slsNominalPhiU N A B L).IsBlockLowerTriangular ∧
      (1 - slsDownshift N n * slsLiftState N A) * slsNominalPhiX N A B L -
        slsDownshift N n * slsLiftInput N B * slsNominalPhiU N A B L = 1 ∧
      Matrix.fromCols (1 - slsDownshift N n * slsLiftState N A)
        (-(slsDownshift N n * slsLiftInput N B)) *
        Matrix.fromRows (slsNominalPhiX N A B L) (slsNominalPhiU N A B L) = 1 := by
  rcases (Matrix.sls_achievable_of_feedback N A B (1 : Matrix (Fin n) (Fin n) ℝ) hL).1 with
    ⟨hPhiX, hPhiU, hsub⟩
  rw [slsDownshift_mul_perfLiftMatrix A, slsDownshift_mul_perfLiftMatrix B,
    ← slsLiftState_eq_slsLiftInput] at hsub
  exact ⟨hPhiX, hPhiU, hsub, by
    rw [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, ← sub_eq_add_neg, hsub]⟩

/-- Converse SLS parameterization without extra invertibility assumptions, delegating to
`Matrix.sls_feedback_of_achievable`: $\bar{\Phi}_x$ is a unit with block-lower triangular inverse,
and $L = \bar{\Phi}_u \bar{\Phi}_x^{-1}$ realizes $(\bar{\Phi}_x, \bar{\Phi}_u)$. -/
theorem system_response_converse (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (heq : (1 - slsDownshift N n * slsLiftState N A) * Φx -
      slsDownshift N n * slsLiftInput N B * Φu = 1) :
    IsUnit Φx ∧ (Φx⁻¹).IsBlockLowerTriangular ∧ (Φu * Φx⁻¹).IsBlockLowerTriangular ∧
      slsNominalPhiX N A B (Φu * Φx⁻¹) = Φx ∧ slsNominalPhiU N A B (Φu * Φx⁻¹) = Φu := by
  have hAch : Matrix.IsSLSAchievable N A B Φx Φu := by
    refine ⟨hΦx, hΦu, ?_⟩
    rwa [slsDownshift_mul_perfLiftMatrix A, slsDownshift_mul_perfLiftMatrix B,
      ← slsLiftState_eq_slsLiftInput]
  obtain ⟨hUnitΦx, hL, _⟩ :=
    Matrix.sls_feedback_of_achievable N A B (1 : Matrix (Fin n) (Fin n) ℝ) hAch
  have hInvBLT : (Φx⁻¹).IsBlockLowerTriangular := hΦx.inv_of_isUnit hUnitΦx
  have hdetΦx : IsUnit Φx.det := (Matrix.isUnit_iff_isUnit_det _).mp hUnitΦx
  have hop : 1 - slsDownshift N n * (slsLiftState N A + slsLiftInput N B * (Φu * Φx⁻¹)) =
      Φx⁻¹ := by
    have hmul := congrArg (· * Φx⁻¹) heq
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetΦx,
      Matrix.mul_one] at hmul
    simpa [Matrix.mul_add, Matrix.mul_assoc, sub_sub] using hmul
  have hNomX : slsNominalPhiX N A B (Φu * Φx⁻¹) = Φx := by
    rw [slsNominalPhiX_def, hop, Matrix.nonsing_inv_nonsing_inv Φx hdetΦx]
  exact ⟨hUnitΦx, hInvBLT, hL, hNomX, by
    rw [slsNominalPhiU_def, hNomX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetΦx,
      Matrix.mul_one]⟩

/-- Complete SLS nominal system-response subspace characterization. -/
theorem system_response_characterization (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ)
    (Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ) :
    (∃ L : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ,
      L.IsBlockLowerTriangular ∧ slsNominalPhiX N A B L = Φx ∧ slsNominalPhiU N A B L = Φu) ↔
      (Φx.IsBlockLowerTriangular ∧ Φu.IsBlockLowerTriangular ∧
        Matrix.fromCols (1 - slsDownshift N n * slsLiftState N A)
          (-(slsDownshift N n * slsLiftInput N B)) * Matrix.fromRows Φx Φu = 1) := by
  refine ⟨fun ⟨L, hL, h1, h2⟩ ↦ ?_, fun ⟨hΦx, hΦu, hmat⟩ ↦ ?_⟩
  · subst h1 h2; have h := system_response_forward A B hL; exact ⟨h.1, h.2.1, h.2.2.2⟩
  · have hc := system_response_converse A B hΦx hΦu
      (by simpa [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, sub_eq_add_neg] using hmat)
    exact ⟨Φu * Φx⁻¹, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

end

section
variable {n m N : ℕ}

private lemma isUnit_and_inv_eq_of_mul_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (h : A * B = 1) : IsUnit A ∧ A⁻¹ = B := by
  have hdet : IsUnit A.det :=
    IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, h, Matrix.det_one])
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hdet,
    by rw [← Matrix.mul_one A⁻¹, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]⟩

private lemma isUnit_and_inv_isBlockLowerTriangular_of_diag {T : ℕ}
    {M : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ} (hM : M.IsBlockLowerTriangular)
    (hdiag : ∀ i : Fin T, IsUnit (slsBlock M i i)) : IsUnit M ∧ (M⁻¹).IsBlockLowerTriangular := by
  let D := Matrix.blockDiagMatrixSeq fun i ↦ slsBlock M i i
  let Dinv := Matrix.blockDiagMatrixSeq fun i ↦ (slsBlock M i i)⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext ⟨t, r⟩ ⟨τ, c⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases ht : t = τ
    · subst ht
      simpa [D, Dinv, Matrix.blockDiagMatrixSeq_apply, Matrix.mul_apply, Matrix.one_apply]
        using congrArg (fun X ↦ X r c)
          (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hdiag t)))
    · simp [D, Dinv, Matrix.blockDiagMatrixSeq_apply, ht]
  have hDinv_blt : Dinv.IsBlockLowerTriangular := fun t τ _ _ hlt ↦ by
    simp [Dinv, Matrix.blockDiagMatrixSeq_apply, hlt.ne]
  let Nstrict : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ := 1 - Dinv * M
  have hNstrict : Nstrict.IsStrictBlockLowerTriangular := fun t τ r c hle ↦ by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · simp [Nstrict, Matrix.one_apply_ne (fun h : (t, r) = (τ, c) ↦ hlt.ne (congrArg Prod.fst h)),
        (hDinv_blt.mul hM) t τ r c hlt]
    · have hdet : IsUnit (slsBlock M t t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hdiag t)
      have hdp : (Dinv * M) (t, r) (t, c) = (1 : Matrix (Fin n) (Fin n) ℝ) r c := by
        simpa [Dinv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagMatrixSeq_apply]
          using congrArg (fun X ↦ X r c) (Matrix.nonsing_inv_mul _ hdet)
      simp [Nstrict, hdp, Matrix.one_apply]
  have hdetN : IsUnit (1 - Nstrict).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hNstrict.isUnit_one_sub
  obtain ⟨hUM, hMinv⟩ := isUnit_and_inv_eq_of_mul_eq_one (A := M) (B := (1 - Nstrict)⁻¹ * Dinv) (by
    rw [show M = D * (1 - Nstrict) by
      dsimp only [Nstrict]
      rw [sub_sub_cancel 1 (Dinv * M), ← Matrix.mul_assoc, hDDinv, Matrix.one_mul],
      Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Nstrict), Matrix.mul_nonsing_inv _ hdetN,
      Matrix.one_mul, hDDinv])
  refine ⟨hUM, hMinv ▸ hNstrict.isBlockLowerTriangular_one_sub_inv.mul hDinv_blt⟩

/-- SLS system-response theorem under uncertainty assuming only diagonal block invertibility
$\forall i,\, \mathrm{IsUnit}(I_n - \bar{\Lambda}_{i, i})$. -/
theorem system_response_uncertainty (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Λbar Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΛ : Λbar.IsBlockLowerTriangular)
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (heq : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N A)
      (-(slsDownshift N n * slsLiftInput N B)) * Matrix.fromRows Φx Φu = 1 - Λbar)
    (hdiag : ∀ i : Fin (N + 1), IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - slsBlock Λbar i i)) :
    IsUnit (1 - Λbar) ∧ ((1 - Λbar)⁻¹).IsBlockLowerTriangular ∧
      IsUnit Φx ∧ (Φx⁻¹).IsBlockLowerTriangular ∧ (Φu * Φx⁻¹).IsBlockLowerTriangular ∧
      slsNominalPhiX N A B (Φu * Φx⁻¹) = Φx * (1 - Λbar)⁻¹ ∧
      slsNominalPhiU N A B (Φu * Φx⁻¹) = Φu * (1 - Λbar)⁻¹ := by
  have h1Λ_blt : (1 - Λbar).IsBlockLowerTriangular :=
    sub_eq_add_neg (1 : Matrix _ _ ℝ) Λbar ▸ Matrix.isBlockLowerTriangular_one.add hΛ.neg
  have h1Λ_diag : ∀ i : Fin (N + 1), IsUnit (slsBlock (1 - Λbar) i i) := fun i ↦
    (show slsBlock (1 - Λbar) i i = 1 - slsBlock Λbar i i from by
      ext r c; simp [Matrix.one_apply]) ▸ hdiag i
  obtain ⟨hUnit1Λ, hInv1Λ⟩ := isUnit_and_inv_isBlockLowerTriangular_of_diag h1Λ_blt h1Λ_diag
  have heq_sub : (1 - slsDownshift N n * slsLiftState N A) * Φx -
      slsDownshift N n * slsLiftInput N B * Φu = 1 - Λbar := by
    simpa [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, sub_eq_add_neg] using heq
  have hdiff_strict := (isStrictBlockLowerTriangular_slsDownshift N n).mul_left
    (((isBlockLowerTriangular_slsLiftState N A).mul hΦx).add
      ((isBlockLowerTriangular_slsLiftInput N B).mul hΦu))
  have hΦx_diag : ∀ i : Fin (N + 1), IsUnit (slsBlock Φx i i) := fun i ↦
    (show slsBlock Φx i i = slsBlock (1 - Λbar) i i from by
      ext r c
      have hrew : (1 - slsDownshift N n * slsLiftState N A) * Φx -
          slsDownshift N n * slsLiftInput N B * Φu =
          Φx - slsDownshift N n * (slsLiftState N A * Φx + slsLiftInput N B * Φu) := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      simpa [slsBlock_apply, hdiff_strict i i r c le_rfl] using
        congrArg (fun X ↦ X (i, r) (i, c)) (hrew.symm.trans heq_sub)) ▸ h1Λ_diag i
  obtain ⟨hUnitΦx, hInvΦx⟩ := isUnit_and_inv_isBlockLowerTriangular_of_diag hΦx hΦx_diag
  have hdetΦx : IsUnit Φx.det := (Matrix.isUnit_iff_isUnit_det _).mp hUnitΦx
  have hdet1Λ : IsUnit (1 - Λbar).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit1Λ
  have hop : 1 - slsDownshift N n * (slsLiftState N A + slsLiftInput N B * (Φu * Φx⁻¹)) =
      (1 - Λbar) * Φx⁻¹ := by
    have hmul := congrArg (· * Φx⁻¹) heq_sub
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetΦx,
      Matrix.mul_one] at hmul
    rw [Matrix.sub_mul, Matrix.one_mul]
    simpa [Matrix.mul_add, Matrix.mul_assoc, sub_sub] using hmul
  have hNomX : slsNominalPhiX N A B (Φu * Φx⁻¹) = Φx * (1 - Λbar)⁻¹ := by
    rw [slsNominalPhiX_def]
    exact (isUnit_and_inv_eq_of_mul_eq_one (B := Φx * (1 - Λbar)⁻¹) (by
      rw [hop, Matrix.mul_assoc, ← Matrix.mul_assoc Φx⁻¹, Matrix.nonsing_inv_mul _ hdetΦx,
        Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet1Λ])).2
  exact ⟨hUnit1Λ, hInv1Λ, hUnitΦx, hInvΦx, hΦu.mul hInvΦx, hNomX, by
    rw [slsNominalPhiU_def, hNomX, Matrix.mul_assoc, ← Matrix.mul_assoc Φx⁻¹,
      Matrix.nonsing_inv_mul _ hdetΦx, Matrix.one_mul]⟩

/-- Closed-loop trajectory corollary under uncertainty. -/
theorem system_response_uncertainty_trajectory (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    {Λbar Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΛ : Λbar.IsBlockLowerTriangular)
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (heq : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N A)
      (-(slsDownshift N n * slsLiftInput N B)) * Matrix.fromRows Φx Φu = 1 - Λbar)
    (hdiag : ∀ i : Fin (N + 1), IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - slsBlock Λbar i i))
    (wtilde : Fin (N + 1) × Fin n → ℝ) :
    Sum.elim (slsNominalPhiX N A B (Φu * Φx⁻¹) *ᵥ wtilde)
      (slsNominalPhiU N A B (Φu * Φx⁻¹) *ᵥ wtilde) =
      (Matrix.fromRows Φx Φu * (1 - Λbar)⁻¹) *ᵥ wtilde := by
  have hu := system_response_uncertainty A B hΛ hΦx hΦu heq hdiag
  rw [hu.2.2.2.2.2.1, hu.2.2.2.2.2.2]
  ext (p | p) <;> simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Initial column block $M^0$ (column block $0$) of an SLS matrix. -/
def slsColZero {R_idx : Type*} (M : Matrix R_idx (Fin (N + 1) × Fin n) ℝ) :
    Matrix R_idx (Fin n) ℝ := M.submatrix id (fun j ↦ (0, j))
/-- Definitional expansion of `slsColZero`. -/
theorem slsColZero_def {R_idx : Type*} (M : Matrix R_idx (Fin (N + 1) × Fin n) ℝ) :
    slsColZero M = M.submatrix id (fun j ↦ (0, j)) := by rfl
/-- Entrywise expansion of `slsColZero`. -/
@[simp, grind =] lemma slsColZero_apply {R_idx : Type*}
    (M : Matrix R_idx (Fin (N + 1) × Fin n) ℝ) (r : R_idx) (j : Fin n) :
    slsColZero M r j = M r (0, j) := by rfl
/-- Action on `slsInitVec N μ₀` collapses to `slsColZero M *ᵥ μ₀`. -/
@[simp] lemma mulVec_slsInitVec {R_idx : Type*}
    (M : Matrix R_idx (Fin (N + 1) × Fin n) ℝ) (μ₀ : Fin n → ℝ) :
    M *ᵥ slsInitVec N μ₀ = slsColZero M *ᵥ μ₀ := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, slsInitVec_apply, mul_ite, mul_zero,
    slsColZero_apply]
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk])
    (fun h0 ↦ False.elim (h0 (Finset.mem_univ _)))]; simp
/-- Initial column block commutes with vertical matrix stacking `Matrix.fromRows`. -/
@[simp] lemma slsColZero_fromRows {R₁ R₂ : Type*}
    (M₁ : Matrix R₁ (Fin (N + 1) × Fin n) ℝ) (M₂ : Matrix R₂ (Fin (N + 1) × Fin n) ℝ) :
    slsColZero (Matrix.fromRows M₁ M₂) = Matrix.fromRows (slsColZero M₁) (slsColZero M₂) := by
  ext (r | r) j <;> rfl

/-- Tail column blocks $M^{\tilde{w}}$ (column blocks $1 \dots N$) of an SLS matrix. -/
def slsColTail {R_idx : Type*} (M : Matrix R_idx (Fin (N + 1) × Fin n) ℝ) :
    Matrix R_idx (Fin N × Fin n) ℝ := M.submatrix id (fun p ↦ (p.1.succ, p.2))
/-- Definitional expansion of `slsColTail`. -/
theorem slsColTail_def {R_idx : Type*} (M : Matrix R_idx (Fin (N + 1) × Fin n) ℝ) :
    slsColTail M = M.submatrix id (fun p ↦ (p.1.succ, p.2)) := by rfl
/-- Entrywise expansion of `slsColTail`. -/
@[simp, grind =] lemma slsColTail_apply {R_idx : Type*}
    (M : Matrix R_idx (Fin (N + 1) × Fin n) ℝ) (r : R_idx) (p : Fin N × Fin n) :
    slsColTail M r p = M r (p.1.succ, p.2) := by rfl
/-- Tail column block commutes with vertical matrix stacking `Matrix.fromRows`. -/
@[simp] lemma slsColTail_fromRows {R₁ R₂ : Type*}
    (M₁ : Matrix R₁ (Fin (N + 1) × Fin n) ℝ) (M₂ : Matrix R₂ (Fin (N + 1) × Fin n) ℝ) :
    slsColTail (Matrix.fromRows M₁ M₂) = Matrix.fromRows (slsColTail M₁) (slsColTail M₂) := by
  ext (r | r) p <;> rfl

/-- Initial row block $M^0$ (row block $0$) of an SLS matrix. -/
def slsRowZero {C_idx : Type*} (M : Matrix (Fin (N + 1) × Fin n) C_idx ℝ) :
    Matrix (Fin n) C_idx ℝ := M.submatrix (fun i ↦ (0, i)) id
/-- Definitional expansion of `slsRowZero`. -/
theorem slsRowZero_def {C_idx : Type*} (M : Matrix (Fin (N + 1) × Fin n) C_idx ℝ) :
    slsRowZero M = M.submatrix (fun i ↦ (0, i)) id := by rfl
/-- Entrywise expansion of `slsRowZero`. -/
@[simp, grind =] lemma slsRowZero_apply {C_idx : Type*}
    (M : Matrix (Fin (N + 1) × Fin n) C_idx ℝ) (i : Fin n) (c : C_idx) :
    slsRowZero M i c = M (0, i) c := by rfl

/-- Tail row blocks $M^{\tilde{w}}$ (row blocks $1 \dots N$) of an SLS matrix. -/
def slsRowTail {C_idx : Type*} (M : Matrix (Fin (N + 1) × Fin n) C_idx ℝ) :
    Matrix (Fin N × Fin n) C_idx ℝ := M.submatrix (fun p ↦ (p.1.succ, p.2)) id
/-- Definitional expansion of `slsRowTail`. -/
theorem slsRowTail_def {C_idx : Type*} (M : Matrix (Fin (N + 1) × Fin n) C_idx ℝ) :
    slsRowTail M = M.submatrix (fun p ↦ (p.1.succ, p.2)) id := by rfl
/-- Entrywise expansion of `slsRowTail`. -/
@[simp, grind =] lemma slsRowTail_apply {C_idx : Type*}
    (M : Matrix (Fin (N + 1) × Fin n) C_idx ℝ) (p : Fin N × Fin n) (c : C_idx) :
    slsRowTail M p c = M (p.1.succ, p.2) c := by rfl

/-- Column-row partition identity $A B = A^0 B^0 + A^{\tilde{w}} B^{\tilde{w}}$. -/
theorem slsCol_mul_slsRow_decomp {R_idx C_idx : Type*}
    (A : Matrix R_idx (Fin (N + 1) × Fin n) ℝ) (B : Matrix (Fin (N + 1) × Fin n) C_idx ℝ) :
    A * B = slsColZero A * slsRowZero B + slsColTail A * slsRowTail B := by
  ext r c; simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
    slsColZero_apply, slsRowZero_apply, slsColTail_apply, slsRowTail_apply]

/-- Concatenated SLS model-perturbation operator
$\Lambda = [Z \Delta\mathcal{A} \;\; Z \Delta\mathcal{B}]$. -/
def slsPerturbLambda (N : ℕ) (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (N + 1) × Fin n) ((Fin (N + 1) × Fin n) ⊕ (Fin (N + 1) × Fin m)) ℝ :=
  Matrix.fromCols (slsDownshift N n * slsLiftState N ΔA) (slsDownshift N n * slsLiftInput N ΔB)
/-- Definitional expansion of `slsPerturbLambda`. -/
theorem slsPerturbLambda_def (N : ℕ) (ΔA : Matrix (Fin n) (Fin n) ℝ)
    (ΔB : Matrix (Fin n) (Fin m) ℝ) : slsPerturbLambda N ΔA ΔB =
      Matrix.fromCols (slsDownshift N n * slsLiftState N ΔA)
        (slsDownshift N n * slsLiftInput N ΔB) := by
  rfl

end

end Papers.arxiv_2408_02777
