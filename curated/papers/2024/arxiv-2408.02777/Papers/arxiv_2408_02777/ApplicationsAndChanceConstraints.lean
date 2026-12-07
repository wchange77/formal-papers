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

public import Papers.arxiv_2408_02777.NoiseEstimation
public import Papers.arxiv_2408_02777.ProblemFormulation
public import Papers.arxiv_2408_02777.RobustCovarianceSteering
public import Papers.arxiv_2408_02777.RobustMeanSteeringSLS
public import Papers.arxiv_2408_02777.UncertaintyQuantification
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Probability.HasLawExists
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gamma.Quantile

/-!
# Numerical Example, Gaussian Chance Constraints, and End-to-End DUST Synthesis (`arXiv:2408.02777`)

This module formalizes Sections 8 (`sec:sims`), 8.2, and 9 (`eq:chance_constraints]`) of Joshua
Pilipovsky and Panagiotis Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"*
(`arXiv:2408.02777v1`, `main_revision_v2.tex`, lines 1660–2056)
together with the end-to-end deterministic and finite-sample synthesis theorems connecting the
entire DUST pipeline:

1. **Invariance of CE identification under MLE noise estimation (`Section 8.2`, line 1763)**:
   `mleNoiseEst_mul_pinv` (`\hat{\Xi}_{0,T} \mathcal{S}^\dagger = 0`) and exact invariance of the
   data-driven mean matrices (`dataMeanMatrix_mleNoiseEst`, `dataMeanFv_mleNoiseEst`,
   `dataMeanFμ_mleNoiseEst`, `isDDMSConstraintValid_mleNoiseEst_iff_ceEst`).
2. **Section 8 numerical example & theoretical covariance lower bound (`sec:sims`, lines 1664–1676,
   1954)**: `sec8A`–`sec8Xf`, Kalman and horizon-`2` controllability (`sec8A_isControllable`,
   `sec8_isHorizonControllable_two`), positive definiteness, theoretical lower bound
   `covTrajectory_ge_noiseCov` ($\Sigma_k \succeq \Sigma_\xi$ for $k \ge 1$), feasibility floor
   `noiseCovariance_sec8D_le_sec8Sigmaf`, and the 4-facet polytope representation of `sec8Xf`.
3. **Section 9 Gaussian polytope chance constraints (`eq:chance_constraints]`, lines 2048–2056)**:
   single-halfspace equivalence `gaussian_halfspace_chance_constraint_iff`, union-bound polytope
   theorem `gaussian_polytope_chance_constraint`, closed-loop trajectory specialization
   `stochasticStateTraj_polytope_chance_constraint`, nonnegativity of upper-tail normal quantiles
   `quantile_gaussianReal_zero_one_nonneg`, and SDP covariance-tube transfer
   `stochasticStateTraj_polytope_chance_constraint_of_cov_le`.
4. **End-to-end DUST pipeline synthesis**: `dust_pipeline_deterministic_certificate`,
   `dust_pipeline_sample_probability`, and the concrete two-dimensional non-vacuity witness
   `exists_dust_pipeline_fin_two_witness`.

## Main declarations

- `Papers.arxiv_2408_02777.mleNoiseEst_mul_pinv`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.dataMeanMatrix_mleNoiseEst`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.dataMeanFv_mleNoiseEst`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.dataMeanFμ_mleNoiseEst`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.isDDMSConstraintValid_mleNoiseEst_iff_ceEst`.
- `Papers.arxiv_2408_02777.sec8A`–`Papers.arxiv_2408_02777.sec8Xf`,
  `Papers.arxiv_2408_02777.covTrajectory_ge_noiseCov`,
  `Papers.arxiv_2408_02777.noiseCovariance_sec8D_le_sec8Sigmaf`,
  `Papers.arxiv_2408_02777.mem_sec8Xf_iff_polytope`.
- `Papers.arxiv_2408_02777.gaussian_halfspace_chance_constraint_iff`,
  `Papers.arxiv_2408_02777.gaussian_polytope_chance_constraint`,
  `Papers.arxiv_2408_02777.stochasticStateTraj_polytope_chance_constraint`,
  `Papers.arxiv_2408_02777.quantile_gaussianReal_zero_one_nonneg`,
  `Papers.arxiv_2408_02777.stochasticStateTraj_polytope_chance_constraint_of_cov_le`.
- `Papers.arxiv_2408_02777.dust_pipeline_deterministic_certificate`,
  `Papers.arxiv_2408_02777.dust_pipeline_sample_probability`,
  `Papers.arxiv_2408_02777.exists_dust_pipeline_fin_two_witness`.

## Source correspondence

Corresponds to `main_revision_v2.tex`:
- Section `\label{sec:sims}` (lines 1664–1676): `sec8A`–`sec8Xf`.
- Section 8.2 (line 1763): `mleNoiseEst_mul_pinv`, `TrajectoryDataset.dataMeanMatrix_mleNoiseEst`,
  `TrajectoryDataset.dataMeanFv_mleNoiseEst`, `TrajectoryDataset.dataMeanFμ_mleNoiseEst`.
- Section 8.3 (line 1954): `covTrajectory_ge_noiseCov`, `noiseCovariance_sec8D_le_sec8Sigmaf`.
- Section 9 (`\label{eq:chance_constraints]}`, lines 2048–2056):
  `gaussian_halfspace_chance_constraint_iff`, `gaussian_polytope_chance_constraint`,
  `stochasticStateTraj_polytope_chance_constraint`,
  `stochasticStateTraj_polytope_chance_constraint_of_cov_le`.
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix
open scoped MatrixOrder

/-! ### 1. Section 8.2: CE Invariance under MLE Noise Estimation -/

section CEInvariance

/-- Annihilation of the constrained MLE noise estimate by the data pseudoinverse (`Section 8.2`,
line 1763): $\hat{\Xi}_{0,T} \mathcal{S}^\dagger = X_{1,T} (I_T - \mathcal{S}^\dagger \mathcal{S})
\mathcal{S}^\dagger = 0$. -/
theorem mleNoiseEst_mul_pinv {n m T : ℕ} (D : TrajectoryDataset n m T) :
    D.mleNoiseEst * D.Smat.pinv = 0 :=
  D.mleNoiseEst_mul_pinv

namespace TrajectoryDataset

/-- Replacing the unknown disturbance by the MLE estimate $\hat{\Xi}_{0,T}$ leaves the
data-driven mean dynamics matrix invariant: $F(\hat{\Xi}_{0,T}) = [\hat{B} \ \hat{A}]$. -/
@[simp]
theorem dataMeanMatrix_mleNoiseEst {n m T : ℕ} (D : TrajectoryDataset n m T) :
    D.dataMeanMatrix D.mleNoiseEst = D.ceSystemEst := by
  rw [dataMeanMatrix_def, Matrix.sub_mul, D.mleNoiseEst_mul_pinv, sub_zero, ceSystemEst_def]

/-- Invariance of the feedforward data matrix under MLE noise estimation:
$F_v(\hat{\Xi}_{0,T}) = \hat{B}$. -/
@[simp]
theorem dataMeanFv_mleNoiseEst {n m T : ℕ} (D : TrajectoryDataset n m T) :
    D.dataMeanFv D.mleNoiseEst = D.ceEstB := by
  rw [dataMeanFv_def, D.dataMeanMatrix_mleNoiseEst, ceEstB_def]

/-- Invariance of the mean-state data matrix under MLE noise estimation:
$F_\mu(\hat{\Xi}_{0,T}) = \hat{A}$. -/
@[simp]
theorem dataMeanFμ_mleNoiseEst {n m T : ℕ} (D : TrajectoryDataset n m T) :
    D.dataMeanFμ D.mleNoiseEst = D.ceEstA := by
  rw [dataMeanFμ_def, D.dataMeanMatrix_mleNoiseEst, ceEstA_def]

/-- Data-driven mean-steering constraint validity evaluated at $\hat{\Xi}_{0,T}$ coincides exactly
with the certainty-equivalence dynamics using $(\hat{A}, \hat{B})$. -/
theorem isDDMSConstraintValid_mleNoiseEst_iff_ceEst {n m T : ℕ} (D : TrajectoryDataset n m T)
    (N : ℕ) (μi μf : Fin n → ℝ) (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    D.IsDDMSConstraintValid N D.mleNoiseEst μi μf μ v ↔
      (∀ k < N, D.ceEstB *ᵥ v k + D.ceEstA *ᵥ μ k - μ (k + 1) = 0) ∧
        IsMeanBoundaryValid N μi μf μ := by
  rw [isDDMSConstraintValid_iff, D.dataMeanFv_mleNoiseEst, D.dataMeanFμ_mleNoiseEst]

end TrajectoryDataset

end CEInvariance

/-! ### 2. Section 8 (`sec:sims`): Two-Dimensional Numerical System Witness -/

section Section8Witness

/-- System matrix $A = \frac{1}{2} \begin{bmatrix} 1 & -1 \\ 2 & 1 \end{bmatrix}$ in Section 8. -/
noncomputable def sec8A : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • !![1, -1; 2, 1]

/-- Definitional expansion of `sec8A`. -/
theorem sec8A_def : sec8A = (1 / 2 : ℝ) • !![1, -1; 2, 1] := by rfl

/-- Input matrix $B = I_2$ in Section 8. -/
def sec8B : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional expansion of `sec8B`. -/
theorem sec8B_def : sec8B = 1 := by rfl

/-- Disturbance input matrix $D = 0.1 I_2$ in Section 8. -/
noncomputable def sec8D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1

/-- Definitional expansion of `sec8D`. -/
theorem sec8D_def : sec8D = (1 / 10 : ℝ) • 1 := by rfl

/-- Initial mean $\mu_0 = [2, 10]^\top$ in Section 8. -/
def sec8Mu0 : Fin 2 → ℝ := ![2, 10]

/-- Definitional expansion of `sec8Mu0`. -/
theorem sec8Mu0_def : sec8Mu0 = ![2, 10] := by rfl

/-- Initial covariance $\Sigma_0 = (1/3)^2 I_2 = \frac{1}{9} I_2$ in Section 8. -/
noncomputable def sec8Sigma0 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 9 : ℝ) • 1

/-- Definitional expansion of `sec8Sigma0`. -/
theorem sec8Sigma0_def : sec8Sigma0 = (1 / 9 : ℝ) • 1 := by rfl

/-- Target terminal mean $\mu_f = [-1, -1]^\top$ in Section 8. -/
def sec8Muf : Fin 2 → ℝ := ![-1, -1]

/-- Definitional expansion of `sec8Muf`. -/
theorem sec8Muf_def : sec8Muf = ![-1, -1] := by rfl

/-- Target terminal covariance $\Sigma_f = \frac{1}{4} \Sigma_0$ in Section 8. -/
noncomputable def sec8Sigmaf : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • sec8Sigma0

/-- Definitional expansion of `sec8Sigmaf`. -/
theorem sec8Sigmaf_def : sec8Sigmaf = (1 / 4 : ℝ) • sec8Sigma0 := by rfl

/-- State cost weight $Q = I_2$ in Section 8. -/
def sec8Q : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional expansion of `sec8Q`. -/
theorem sec8Q_def : sec8Q = 1 := by rfl

/-- Control cost weight $R = 10 I_2$ in Section 8. -/
def sec8R : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • 1

/-- Definitional expansion of `sec8R`. -/
theorem sec8R_def : sec8R = (10 : ℝ) • 1 := by rfl

/-- Terminal box constraint $\mathcal{X}_f = \{x : |\mu_{f,i} - x_i| \le 1/2,\ i = 0, 1\}$. -/
def sec8Xf : Set (Fin 2 → ℝ) :=
  {x | ∀ i : Fin 2, |sec8Muf i - x i| ≤ 1 / 2}

/-- Definitional expansion of `sec8Xf`. -/
theorem sec8Xf_def : sec8Xf = {x | ∀ i : Fin 2, |sec8Muf i - x i| ≤ 1 / 2} := by rfl

/-- Membership characterization for `sec8Xf`. -/
@[simp, grind =]
lemma mem_sec8Xf_iff (x : Fin 2 → ℝ) :
    x ∈ sec8Xf ↔ ∀ i : Fin 2, |sec8Muf i - x i| ≤ 1 / 2 := by
  rfl

/-- The Section 8 LTI pair `(sec8A, sec8B)` is Kalman controllable. -/
theorem sec8A_isControllable : Matrix.IsControllable sec8A sec8B := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro v _
  simpa [sec8B] using Matrix.mulVec_mem_reachableSubmodule sec8A sec8B v

/-- The Section 8 LTI pair `(sec8A, sec8B)` is horizon-$2$ controllable (explicitly steering any
initial state $x_0$ to any target $x_f$ in $2$ steps). -/
theorem sec8_isHorizonControllable_two : IsHorizonControllable 2 sec8A sec8B := by
  intro x₀ xf
  let u : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else xf - sec8A *ᵥ (sec8A *ᵥ x₀)
  refine ⟨u, ?_⟩
  have h1 : Matrix.controlTrajectory sec8A sec8B x₀ u 1 = sec8A *ᵥ x₀ := by
    simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, u, sec8B]
  have h2 : Matrix.controlTrajectory sec8A sec8B x₀ u 2 = xf := by
    rw [Matrix.controlTrajectory_succ, h1]
    simp [u, sec8B]
  exact h2

/-- Positive definiteness of `sec8Sigma0`. -/
theorem posDef_sec8Sigma0 : sec8Sigma0.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 9)

/-- Positive definiteness of `sec8Sigmaf`. -/
theorem posDef_sec8Sigmaf : sec8Sigmaf.PosDef :=
  posDef_sec8Sigma0.smul (by norm_num : (0 : ℝ) < 1 / 4)

/-- Exact formula `noiseCovariance sec8D = (1 / 100 : ℝ) • 1`. -/
theorem noiseCovariance_sec8D : noiseCovariance sec8D = (1 / 100 : ℝ) • 1 := by
  rw [noiseCovariance_def, sec8D, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.one_mul]
  norm_num

/-- Positive definiteness of `noiseCovariance sec8D`. -/
theorem posDef_noiseCovariance_sec8D : (noiseCovariance sec8D).PosDef := by
  rw [noiseCovariance_sec8D]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100)

/-- Positive definiteness of `sec8Q`. -/
theorem posDef_sec8Q : sec8Q.PosDef := Matrix.PosDef.one

/-- Positive definiteness of `sec8R`. -/
theorem posDef_sec8R : sec8R.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10)

/-- Theoretical terminal covariance floor (cf. Section 8, line 1954): for any $k \ge 1$ and
`P₀, Pξ.PosSemidef`, the closed-loop state covariance satisfies `Pξ ≤ covTrajectory A B Pξ P₀ K k`.
-/
theorem covTrajectory_ge_noiseCov {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Pξ P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hPξ : Pξ.PosSemidef) (hP₀ : P₀.PosSemidef)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Pξ ≤ covTrajectory A B Pξ P₀ K k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [covTrajectory_succ, covStep_def, Matrix.le_iff, add_sub_cancel_right]
  have hPj : (covTrajectory A B Pξ P₀ K j).PosSemidef :=
    posSemidef_covTrajectory A B hPξ hP₀ K j
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hPj.mul_mul_conjTranspose_same (A + B * K j)

/-- For Section 8 parameters, the noise covariance `(1/100) • I₂` strictly respects the terminal
target covariance `(1/36) • I₂`. -/
theorem noiseCovariance_sec8D_le_sec8Sigmaf : noiseCovariance sec8D ≤ sec8Sigmaf := by
  rw [noiseCovariance_sec8D, sec8Sigmaf, sec8Sigma0, smul_smul, Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (by norm_num)

/-- Nonemptiness of the Section 8 terminal box constraint `sec8Xf`. -/
theorem sec8Muf_mem_sec8Xf : sec8Muf ∈ sec8Xf := by
  intro i
  simp [sec8Muf]

/-- Nonemptiness of `sec8Xf`. -/
theorem sec8Xf_nonempty : sec8Xf.Nonempty :=
  ⟨sec8Muf, sec8Muf_mem_sec8Xf⟩

/-- Halfspace representation of `sec8Xf` as the $4$-facet polytope
`{x | ∀ j : Fin 4, α j ⬝ᵥ x + β j ≤ 0}`. -/
def sec8XfHalfspaceA (j : Fin 4) : Fin 2 → ℝ :=
  if j = 0 then ![1, 0]
  else if j = 1 then ![-1, 0]
  else if j = 2 then ![0, 1]
  else ![0, -1]

/-- Definitional expansion of `sec8XfHalfspaceA`. -/
theorem sec8XfHalfspaceA_def (j : Fin 4) :
    sec8XfHalfspaceA j =
      if j = 0 then ![1, 0]
      else if j = 1 then ![-1, 0]
      else if j = 2 then ![0, 1]
      else ![0, -1] := by
  rfl

/-- Offsets `β_j` for the $4$-facet halfspace representation of `sec8Xf`. -/
noncomputable def sec8XfHalfspaceB (j : Fin 4) : ℝ :=
  if j = 0 then 1 / 2
  else if j = 1 then -3 / 2
  else if j = 2 then 1 / 2
  else -3 / 2

/-- Definitional expansion of `sec8XfHalfspaceB`. -/
theorem sec8XfHalfspaceB_def (j : Fin 4) :
    sec8XfHalfspaceB j =
      if j = 0 then 1 / 2
      else if j = 1 then -3 / 2
      else if j = 2 then 1 / 2
      else -3 / 2 := by
  rfl

/-- Equivalence between `sec8Xf` and its $4$-halfspace polytope representation. -/
theorem mem_sec8Xf_iff_polytope (x : Fin 2 → ℝ) :
    x ∈ sec8Xf ↔ ∀ j : Fin 4, sec8XfHalfspaceA j ⬝ᵥ x + sec8XfHalfspaceB j ≤ 0 := by
  simp only [sec8Xf, Set.mem_ofPred_eq, Fin.forall_fin_two, sec8Muf,
    Matrix.cons_val_zero, Matrix.cons_val_one, abs_le]
  have hfin4 :
      (∀ j : Fin 4, sec8XfHalfspaceA j ⬝ᵥ x + sec8XfHalfspaceB j ≤ 0) ↔
        (sec8XfHalfspaceA 0 ⬝ᵥ x + sec8XfHalfspaceB 0 ≤ 0 ∧
         sec8XfHalfspaceA 1 ⬝ᵥ x + sec8XfHalfspaceB 1 ≤ 0 ∧
         sec8XfHalfspaceA 2 ⬝ᵥ x + sec8XfHalfspaceB 2 ≤ 0 ∧
         sec8XfHalfspaceA 3 ⬝ᵥ x + sec8XfHalfspaceB 3 ≤ 0) := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ j; fin_cases j <;> assumption
  rw [hfin4]
  simp only [sec8XfHalfspaceA, sec8XfHalfspaceB, Fin.isValue, dotProduct, Fin.sum_univ_two]
  norm_num
  constructor
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Section8Witness

/-! ### 3. Section 9 (`eq:chance_constraints]`): Gaussian Polytope Chance Constraints -/

section GaussianChanceConstraints

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = a ⬝ᵥ b := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toLp_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (a : ι → ℝ) :
    ⟪WithLp.toLp 2 a, S.toEuclideanLin (WithLp.toLp 2 a)⟫_ℝ = a ⬝ᵥ (S *ᵥ a) := by
  simp [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm]

/-- Single-halfspace Gaussian chance-constraint equivalence (`eq:chance_constraints]`):
if $X \sim \mathcal{N}(\mu, \Sigma)$ with $\Sigma \succeq 0$ and $\delta \in (0, 1)$, then
$\alpha^\top \mu + \Phi^{-1}(1 - \delta) \sqrt{\alpha^\top \Sigma \alpha} + \beta \le 0$
holds if and only if $\mathbb{P}(\alpha^\top X + \beta \le 0) \ge 1 - \delta$ (including
directions of zero variance $\alpha^\top \Sigma \alpha = 0$). -/
theorem gaussian_halfspace_chance_constraint_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {μ : ι → ℝ} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (α : ι → ℝ) (β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    α ⬝ᵥ μ + (gaussianReal 0 1).quantile (1 - δ) * Real.sqrt (α ⬝ᵥ (S *ᵥ α)) + β ≤ 0 ↔
      ENNReal.ofReal (1 - δ) ≤ P {ω | α ⬝ᵥ (X ω).ofLp + β ≤ 0} := by
  let q : EuclideanSpace ℝ ι := WithLp.toLp 2 α
  have hu : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hquant :=
    EuclideanSpace.quantile_map_inner_multivariateGaussian (WithLp.toLp 2 μ) q hS hu
  rw [inner_toLp_eq_dotProduct, inner_toLp_toEuclideanLin] at hquant
  have hgal := Measure.quantile_le_iff
    ((multivariateGaussian (WithLp.toLp 2 μ) S).map (fun x ↦ ⟪q, x⟫_ℝ)) hu.1 hu.2 (x := -β)
  have hinner_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫_ℝ) := by fun_prop
  have hmap : Measure.map (fun ω ↦ ⟪q, X ω⟫_ℝ) P =
      (multivariateGaussian (WithLp.toLp 2 μ) S).map (fun x ↦ ⟪q, x⟫_ℝ) := by
    rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable hinner_meas.aemeasurable hX.aemeasurable]
    rfl
  have hcdf :
      cdf ((multivariateGaussian (WithLp.toLp 2 μ) S).map (fun x ↦ ⟪q, x⟫_ℝ)) (-β) =
        P.real {ω | α ⬝ᵥ (X ω).ofLp + β ≤ 0} := by
    rw [← hmap, Measure.cdf_map P (fun ω ↦ ⟪q, X ω⟫_ℝ)
      (hinner_meas.comp_aemeasurable hX.aemeasurable)]
    congr 1
    ext ω
    have hdot : ⟪q, X ω⟫_ℝ = α ⬝ᵥ (X ω).ofLp := by
      simpa [q] using inner_toLp_eq_dotProduct α (X ω).ofLp
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hdot]
    exact le_neg_iff_add_nonpos_right
  have henn :
      1 - δ ≤ P.real {ω | α ⬝ᵥ (X ω).ofLp + β ≤ 0} ↔
        ENNReal.ofReal (1 - δ) ≤ P {ω | α ⬝ᵥ (X ω).ofLp + β ≤ 0} := by
    rw [Measure.real_def, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)]
  rw [← henn, ← hcdf, ← hgal, hquant]
  constructor <;> intro h <;> linarith

/-- Sufficiency form of `gaussian_halfspace_chance_constraint_iff`. -/
theorem gaussian_halfspace_chance_constraint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {μ : ι → ℝ} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (α : ι → ℝ) (β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hineq :
      α ⬝ᵥ μ + (gaussianReal 0 1).quantile (1 - δ) * Real.sqrt (α ⬝ᵥ (S *ᵥ α)) + β ≤ 0) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | α ⬝ᵥ (X ω).ofLp + β ≤ 0} :=
  (gaussian_halfspace_chance_constraint_iff hS hX α β hδ0 hδ1).mp hineq

/-- Joint Gaussian polytope chance-constraint theorem (`eq:chance_constraints]`):
for a polytope $\{x : \forall j \in \mathrm{Fin}\ J,\, \alpha_j^\top x + \beta_j \le 0\}$ and
risk allocations $\delta_j \in (0, 1)$, if every halfspace satisfies
$\alpha_j^\top \mu + \Phi^{-1}(1 - \delta_j) \sqrt{\alpha_j^\top \Sigma \alpha_j} + \beta_j \le 0$,
then by the union bound
$1 - \sum_{j=0}^{J-1} \delta_j \le \mathbb{P}(\forall j,\, \alpha_j^\top X + \beta_j \le 0)$. -/
theorem gaussian_polytope_chance_constraint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {μ : ι → ℝ} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    {J : ℕ} (α : Fin J → ι → ℝ) (β : Fin J → ℝ) (δ : Fin J → ℝ)
    (hδ : ∀ j : Fin J, δ j ∈ Set.Ioo (0 : ℝ) 1)
    (hineq : ∀ j : Fin J,
      α j ⬝ᵥ μ + (gaussianReal 0 1).quantile (1 - δ j) * Real.sqrt (α j ⬝ᵥ (S *ᵥ α j)) +
        β j ≤ 0) :
    1 - ∑ j : Fin J, δ j ≤ (P {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0}).toReal := by
  let E : Fin J → Set Ω := fun j ↦ {ω | α j ⬝ᵥ (X ω).ofLp + β j ≤ 0}
  have hE_null : ∀ j : Fin J, NullMeasurableSet (E j) P := by
    intro j
    let f : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪WithLp.toLp 2 (α j), x⟫_ℝ + β j
    have hf : Measurable f := (Continuous.add (by fun_prop) continuous_const).measurable
    have heq : E j = (f ∘ X) ⁻¹' Set.Iic 0 := by
      ext ω
      change α j ⬝ᵥ (X ω).ofLp + β j ≤ 0 ↔ ⟪WithLp.toLp 2 (α j), X ω⟫_ℝ + β j ≤ 0
      have hdot := (inner_toLp_eq_dotProduct (α j) (X ω).ofLp).symm
      simpa using Iff.of_eq (congrArg (· + β j ≤ 0) hdot)
    rw [heq]
    exact (hf.comp_aemeasurable hX.aemeasurable).nullMeasurableSet_preimage measurableSet_Iic
  have hEj : ∀ j : Fin J, ENNReal.ofReal (1 - δ j) ≤ P (E j) := fun j ↦
    gaussian_halfspace_chance_constraint hS hX (α j) (β j) (hδ j).1 (hδ j).2 (hineq j)
  have hcompl_j : ∀ j : Fin J, P (E j)ᶜ ≤ ENNReal.ofReal (δ j) := by
    intro j
    have hadd : P (E j) + P (E j)ᶜ = 1 := by
      simpa only [measure_univ] using measure_add_measure_compl₀ (hE_null j)
    have h1 : P (E j)ᶜ = 1 - P (E j) :=
      ENNReal.eq_sub_of_add_eq (measure_ne_top P _) (by rw [add_comm, hadd])
    rw [h1]
    have hsub : 1 - P (E j) ≤ 1 - ENNReal.ofReal (1 - δ j) := tsub_le_tsub_left (hEj j) 1
    refine hsub.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [(hδ j).2])]
    ring_nf
    exact le_rfl
  have hInter_null : NullMeasurableSet (⋂ j : Fin J, E j) P :=
    NullMeasurableSet.iInter hE_null
  have hcompl_eq : {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0}ᶜ = ⋃ j : Fin J, (E j)ᶜ := by
    ext ω
    simp [E]
  have hunion : P {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0}ᶜ ≤
      ENNReal.ofReal (∑ j : Fin J, δ j) := by
    rw [hcompl_eq]
    calc
      P (⋃ j : Fin J, (E j)ᶜ) ≤ ∑' j : Fin J, P (E j)ᶜ := measure_iUnion_le _
      _ = ∑ j : Fin J, P (E j)ᶜ := tsum_fintype _
      _ ≤ ∑ j : Fin J, ENNReal.ofReal (δ j) := Finset.sum_le_sum fun j _ ↦ hcompl_j j
      _ = ENNReal.ofReal (∑ j : Fin J, δ j) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hδ j).1.le).symm
  have hInter_eq : {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0} = ⋂ j : Fin J, E j := by
    ext ω
    simp [E]
  have hadd_tot :
      P {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0} +
        P {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0}ᶜ = 1 := by
    rw [hInter_eq]
    simpa only [measure_univ] using measure_add_measure_compl₀ hInter_null
  have htoReal :
      (P {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0}).toReal +
        (P {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0}ᶜ).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal hadd_tot
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at h1
    exact h1
  have hcompl_real :
      (P {ω | ∀ j : Fin J, α j ⬝ᵥ (X ω).ofLp + β j ≤ 0}ᶜ).toReal ≤ ∑ j : Fin J, δ j :=
    ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun j _ ↦ (hδ j).1.le) hunion
  linarith

/-- Closed-loop Gaussian trajectory polytope chance-constraint corollary: under
`IsGaussianNoiseRealization`, satisfying the deterministic chance-constraint inequalities
`eq:chance_constraints]` for the mean and covariance trajectories at step `k` guarantees
polytope satisfaction probability at least `1 - ∑ j, δ j`. -/
theorem stochasticStateTraj_polytope_chance_constraint {n m d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin d) ℝ) (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ)
    {J : ℕ} (α : Fin J → Fin n → ℝ) (β : Fin J → ℝ) (δ : Fin J → ℝ)
    (hδ : ∀ j : Fin J, δ j ∈ Set.Ioo (0 : ℝ) 1)
    (hineq : ∀ j : Fin J,
      α j ⬝ᵥ meanTrajectory A B μi v k +
        (gaussianReal 0 1).quantile (1 - δ j) *
          Real.sqrt (α j ⬝ᵥ (covTrajectory A B (noiseCovariance D) P₀ K k *ᵥ α j)) +
        β j ≤ 0) :
    1 - ∑ j : Fin J, δ j ≤
      (P {ω | ∀ j : Fin J,
        α j ⬝ᵥ stochasticStateTraj A B D μi K v x₀ w k ω + β j ≤ 0}).toReal := by
  have : IsProbabilityMeasure P := hG.2.2.2.isProbabilityMeasure
  have hS := posSemidef_covTrajectory A B (posSemidef_noiseCovariance D) hG.1 K k
  have hLaw := hasLaw_stochasticStateTraj A B D μi P₀ K v hG k
  simpa using gaussian_polytope_chance_constraint hS hLaw α β δ hδ hineq

/-- Nonnegativity of upper-half standard Gaussian quantiles: for $u \in [1/2, 1)$,
$\Phi^{-1}(u) \ge 0$. -/
theorem quantile_gaussianReal_zero_one_nonneg {u : ℝ} (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    0 ≤ (gaussianReal 0 1).quantile u := by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by linarith [hu.1], hu.2⟩]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  rw [Real.le_erfInv_iff ⟨by linarith [hu.1], by linarith [hu.2]⟩, TauCeti.Real.erf_zero]
  linarith [hu.1]

/-- Upper-bounded covariance polytope chance constraint (`eq:chance_constraints]`): for risk levels
$\delta_j \in (0, 1/2]$ (so $\Phi^{-1}(1 - \delta_j) \ge 0$) and any covariance upper bound
$\Sigma_{\mathrm{true}, k} \preceq \Sigma_{\mathrm{bound}}$, checking the deterministic chance
constraint against $\Sigma_{\mathrm{bound}}$ suffices for probability at least
$1 - \sum_j \delta_j$ on the true Gaussian state trajectory. -/
theorem stochasticStateTraj_polytope_chance_constraint_of_cov_le {n m d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin d) ℝ) (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ)
    {Pbound : Matrix (Fin n) (Fin n) ℝ}
    (hbound : covTrajectory A B (noiseCovariance D) P₀ K k ≤ Pbound)
    {J : ℕ} (α : Fin J → Fin n → ℝ) (β : Fin J → ℝ) (δ : Fin J → ℝ)
    (hδ : ∀ j : Fin J, δ j ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hineq : ∀ j : Fin J,
      α j ⬝ᵥ meanTrajectory A B μi v k +
        (gaussianReal 0 1).quantile (1 - δ j) *
          Real.sqrt (α j ⬝ᵥ (Pbound *ᵥ α j)) +
        β j ≤ 0) :
    1 - ∑ j : Fin J, δ j ≤
      (P {ω | ∀ j : Fin J,
        α j ⬝ᵥ stochasticStateTraj A B D μi K v x₀ w k ω + β j ≤ 0}).toReal := by
  have hδ_Ioo : ∀ j : Fin J, δ j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨(hδ j).1, lt_of_le_of_lt (hδ j).2 (by norm_num)⟩
  refine stochasticStateTraj_polytope_chance_constraint A B D μi P₀ K v hG k α β δ hδ_Ioo ?_
  intro j
  have hquant : 0 ≤ (gaussianReal 0 1).quantile (1 - δ j) :=
    quantile_gaussianReal_zero_one_nonneg ⟨by linarith [(hδ j).2], by linarith [(hδ j).1]⟩
  have hdiff_psd :
      (Pbound - covTrajectory A B (noiseCovariance D) P₀ K k).PosSemidef :=
    Matrix.le_iff.mp hbound
  have hquad_nonneg :
      0 ≤ α j ⬝ᵥ ((Pbound - covTrajectory A B (noiseCovariance D) P₀ K k) *ᵥ α j) := by
    simpa only [star_trivial] using hdiff_psd.dotProduct_mulVec_nonneg (α j)
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hquad_nonneg
  have hsqrt :
      Real.sqrt (α j ⬝ᵥ (covTrajectory A B (noiseCovariance D) P₀ K k *ᵥ α j)) ≤
        Real.sqrt (α j ⬝ᵥ (Pbound *ᵥ α j)) :=
    Real.sqrt_le_sqrt hquad_nonneg
  have hmul :
      (gaussianReal 0 1).quantile (1 - δ j) *
          Real.sqrt (α j ⬝ᵥ (covTrajectory A B (noiseCovariance D) P₀ K k *ᵥ α j)) ≤
        (gaussianReal 0 1).quantile (1 - δ j) *
          Real.sqrt (α j ⬝ᵥ (Pbound *ᵥ α j)) :=
    mul_le_mul_of_nonneg_left hsqrt hquant
  linarith [hineq j]

end GaussianChanceConstraints

/-! ### 4. End-to-End DUST Pipeline Synthesis and Non-Vacuity Witness -/

section EndToEndSynthesis

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix.Norms.Frobenius

private lemma meanTrajectory_eq_slsStage_of_sls_dynamics {N n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ)
    {μ_true : Fin (N + 1) × Fin n → ℝ} {v_true : Fin (N + 1) × Fin m → ℝ}
    {v_nat : ℕ → Fin m → ℝ}
    (hμ0 : slsStage μ_true 0 = μ₀)
    (hμ_dyn : ∀ k : Fin N, slsStage μ_true k.succ =
      meanStep A B (slsStage μ_true k.castSucc) (slsStage v_true k.castSucc))
    (hv_nat : ∀ k : Fin N, v_nat k = slsStage v_true k.castSucc) :
    ∀ (k : ℕ) (hk : k ≤ N),
      meanTrajectory A B μ₀ v_nat k = slsStage μ_true ⟨k, Nat.lt_succ_of_le hk⟩ := by
  intro k hk
  induction k with
  | zero =>
    simpa [meanTrajectory_zero] using hμ0.symm
  | succ k ih =>
    have hkN : k < N := hk
    rw [meanTrajectory_succ, ih hkN.le, hv_nat ⟨k, hkN⟩]
    exact (hμ_dyn ⟨k, hkN⟩).symm

private lemma dotProduct_robustCovPropLMI_mulVec {n T : ℕ}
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

/-- **End-to-end deterministic DUST synthesis theorem**: given a persistently excited trajectory
dataset `D` realizing the unknown true system `(A, B)` whose MLE noise estimation error lies in
`spectralBall n T ρ` (`0 < ρ`), any feasible Robust-DD-MS SLS controller `(Φx, Φu)` around the CE
estimates `(D.ceEstA, D.ceEstB)` with mismatch radius `D.modelErrorRadius ρ` together with any
feasible Robust-DD-CS SDP solution `(Pseq, Sseq, Yseq, lamSeq)` around `D.mleNoiseEst` jointly
certifies on the true online closed-loop stochastic system:
1. transient, terminal, and input polyhedral constraint satisfaction (`IsRDDMSStageConstrained`)
   for the true-system mean and feedforward trajectories `(μ_true, v_true)`,
2. exact identification between `meanTrajectory A B μ₀ v_nat k` and `slsStage μ_true k` (`k ≤ N`),
3. state covariance tube containment `vecCov ≤ Pseq k` (`k ≤ N`) and terminal bound `≤ Pf`,
4. expected quadratic cost separation bound via `meanCost + relaxedCovCost`, and
5. Gaussian polytope chance-constraint satisfaction along the planned mean and covariance tubes
   (`k ≤ N`, and at `k = N` against `Pf`). -/
theorem dust_pipeline_deterministic_certificate {n m d T N qx qxN qu : ℕ}
    (hmn : 0 < m + n)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D_noise : Matrix (Fin n) (Fin d) ℝ) (hPξ : (noiseCovariance D_noise).PosDef)
    (D : TrajectoryDataset n m T) (hR : D.IsRealizationOf A B) (hPE : D.HasPEData)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : D.noiseEstError ∈ spectralBall n T ρ)
    {θ τ γ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hτ_pos : 0 < τ) (hτ_ne : τ ≠ 1) (hγ_pos : 0 < γ)
    (μ₀ : Fin n → ℝ)
    (Fx : Matrix (Fin qx) (Fin n) ℝ) (bx : Fin qx → ℝ)
    (FxN : Matrix (Fin qxN) (Fin n) ℝ) (bxN : Fin qxN → ℝ)
    (Fu : Matrix (Fin qu) (Fin m) ℝ) (bu : Fin qu → ℝ)
    {Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ}
    {Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ}
    (hΦx : Φx.IsBlockLowerTriangular) (hΦu : Φu.IsBlockLowerTriangular)
    (hnom : Matrix.fromCols (1 - slsDownshift N n * slsLiftState N D.ceEstA)
      (-(slsDownshift N n * slsLiftInput N D.ceEstB)) * Matrix.fromRows Φx Φu = 1)
    (hlin : ∀ j,
      rddmsConstraintMatrix N Fx FxN Fu j ⬝ᵥ (slsColZero (Matrix.fromRows Φx Φu) *ᵥ μ₀) +
        ‖WithLp.toLp 2
          ((slsColTail (Matrix.fromRows Φx Φu))ᵀ *ᵥ rddmsConstraintMatrix N Fx FxN Fu j)‖ *
          ((1 - τ ^ N) / (1 - τ)) * γ ≤ rddmsConstraintRHS N bx bxN bu j)
    (hτ : Matrix.spectralNorm
      (Matrix.fromRows
        ((D.modelErrorRadius ρ / θ) • slsColTail Φx)
        ((D.modelErrorRadius ρ / (1 - θ)) • slsColTail Φu)) ≤ τ)
    (hγ : ‖WithLp.toLp 2
      (Matrix.fromRows
        ((D.modelErrorRadius ρ / θ) • slsColZero Φx)
        ((D.modelErrorRadius ρ / (1 - θ)) • slsColZero Φu) *ᵥ μ₀)‖ ≤ γ)
    {Pi Pf : Matrix (Fin n) (Fin n) ℝ} (hPi : Pi.PosDef)
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ}
    {Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ} {lamSeq : ℕ → ℝ}
    (hfeas_cs :
      IsRobustDDCSFeasible D N D.mleNoiseEst (noiseCovariance D_noise) Pi Pf ρ Pseq Sseq Yseq
        lamSeq)
    {μ_true : Fin (N + 1) × Fin n → ℝ} {v_true : Fin (N + 1) × Fin m → ℝ}
    (hμ0 : slsStage μ_true 0 = μ₀)
    (hμ_dyn : ∀ k : Fin N, slsStage μ_true k.succ =
      meanStep A B (slsStage μ_true k.castSucc) (slsStage v_true k.castSucc))
    (hv_ctrl : v_true = (Φu * Φx⁻¹) *ᵥ μ_true)
    (v_nat : ℕ → Fin m → ℝ)
    (hv_nat : ∀ k : Fin N, v_nat k = slsStage v_true k.castSucc)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (xr : ℕ → Fin n → ℝ)
    (hQ : ∀ k < N, (Q k).PosSemidef) (hR_cost : ∀ k < N, (R k).PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {P_online : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μ₀ Pi P_online x₀ w) :
    let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ D.U0T * (Sseq k * (Pseq k)⁻¹)
    IsRDDMSStageConstrained N Fx bx FxN bxN Fu bu μ_true v_true ∧
    (∀ (k : ℕ) (hk : k ≤ N),
      meanTrajectory A B μ₀ v_nat k = slsStage μ_true ⟨k, Nat.lt_succ_of_le hk⟩) ∧
    (∀ k ≤ N, vecCov P_online (stochasticStateTraj A B D_noise μ₀ Kseq v_nat x₀ w k) ≤ Pseq k) ∧
    vecCov P_online (stochasticStateTraj A B D_noise μ₀ Kseq v_nat x₀ w N) ≤ Pf ∧
    ∫ ω, stochasticTotalCost N Q R xr A B D_noise μ₀ Kseq v_nat x₀ w ω ∂P_online ≤
      meanCost N Q R xr (meanTrajectory A B μ₀ v_nat) v_nat +
        relaxedCovCost N Q R D.U0T Pseq Yseq ∧
    (∀ (k : ℕ), k ≤ N → ∀ {J : ℕ} (α : Fin J → Fin n → ℝ) (β : Fin J → ℝ) (δ : Fin J → ℝ),
      (∀ j : Fin J, δ j ∈ Set.Ioc (0 : ℝ) (1 / 2)) →
      (∀ j : Fin J,
        α j ⬝ᵥ meanTrajectory A B μ₀ v_nat k +
          (gaussianReal 0 1).quantile (1 - δ j) * Real.sqrt (α j ⬝ᵥ (Pseq k *ᵥ α j)) +
          β j ≤ 0) →
      1 - ∑ j : Fin J, δ j ≤
        (P_online {ω | ∀ j : Fin J,
          α j ⬝ᵥ stochasticStateTraj A B D_noise μ₀ Kseq v_nat x₀ w k ω + β j ≤ 0}).toReal) ∧
    (∀ {J : ℕ} (α : Fin J → Fin n → ℝ) (β : Fin J → ℝ) (δ : Fin J → ℝ),
      (∀ j : Fin J, δ j ∈ Set.Ioc (0 : ℝ) (1 / 2)) →
      (∀ j : Fin J,
        α j ⬝ᵥ meanTrajectory A B μ₀ v_nat N +
          (gaussianReal 0 1).quantile (1 - δ j) * Real.sqrt (α j ⬝ᵥ (Pf *ᵥ α j)) +
          β j ≤ 0) →
      1 - ∑ j : Fin J, δ j ≤
        (P_online {ω | ∀ j : Fin J,
          α j ⬝ᵥ stochasticStateTraj A B D_noise μ₀ Kseq v_nat x₀ w N ω + β j ≤ 0}).toReal) := by
  intro Kseq
  have hε_pos : 0 < D.modelErrorRadius ρ := by
    rw [D.modelErrorRadius_def]
    exact div_pos hρ_pos (hPE.singularValue_min_Smat_pos hmn)
  have hnorm_err : Matrix.spectralNorm D.noiseEstError ≤ ρ := (mem_spectralBall_iff ρ _).mp hρ
  have hmod_le : Matrix.spectralNorm (D.modelEstError A B) ≤ D.modelErrorRadius ρ := by
    rw [D.modelErrorRadius_def]
    exact D.spectralNorm_modelEstError_le_div hR hPE hmn hnorm_err
  have hΔA : Matrix.spectralNorm (A - D.ceEstA) ≤ D.modelErrorRadius ρ :=
    (D.spectralNorm_sub_ceEstA_le A B).trans hmod_le
  have hΔB : Matrix.spectralNorm (B - D.ceEstB) ≤ D.modelErrorRadius ρ :=
    (D.spectralNorm_sub_ceEstB_le A B).trans hmod_le
  have hrddms := robust_control_sls_rddmsFeasible hε_pos hε_pos hθ hτ_pos hτ_ne hγ_pos
    D.ceEstA D.ceEstB μ₀ Fx bx FxN bxN Fu bu hΦx hΦu hnom hlin hτ hγ
  have hstage : IsRDDMSStageConstrained N Fx bx FxN bxN Fu bu μ_true v_true := by
    refine (isRDDMSFeasible_iff.mp hrddms).2 (A - D.ceEstA) (B - D.ceEstB) μ_true v_true
      hΔA hΔB hμ0 (fun k ↦ ?_) hv_ctrl
    simpa [add_sub_cancel] using hμ_dyn k
  have hmean_eq := meanTrajectory_eq_slsStage_of_sls_dynamics A B μ₀ hμ0 hμ_dyn hv_nat
  have hcov_seq := covTrajectory_le_of_isRobustDDCSFeasible hR hPi hPξ hfeas_cs hρ
  have hcov_N := covTrajectory_horizon_le_of_isRobustDDCSFeasible hR hPi hPξ hfeas_cs hρ
  have hcost_cert :=
    relaxedCovCost_certificate_of_isRobustDDCSFeasible hR hPi hPξ hfeas_cs hρ hQ hR_cost
  have hcost_sep :=
    integral_stochasticTotalCost_eq_totalSeparatedCost N Q R xr A B D_noise μ₀ Pi Kseq v_nat hG
  refine ⟨hstage, hmean_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [vecCov_stochasticStateTraj A B D_noise μ₀ Pi Kseq v_nat hG k]
    exact hcov_seq k hk
  · rw [vecCov_stochasticStateTraj A B D_noise μ₀ Pi Kseq v_nat hG N]
    exact hcov_N
  · rw [hcost_sep, totalSeparatedCost_def]
    linarith [hcost_cert.1, hcost_cert.2]
  · intro k hk J α β δ hδ hineq
    exact stochasticStateTraj_polytope_chance_constraint_of_cov_le A B D_noise μ₀ Pi Kseq v_nat
      hG k (hcov_seq k hk) α β δ hδ hineq
  · intro J α β δ hδ hineq
    exact stochasticStateTraj_polytope_chance_constraint_of_cov_le A B D_noise μ₀ Pi Kseq v_nat
      hG N hcov_N α β δ hδ hineq

/-- **End-to-end finite-sample DUST synthesis theorem**: under persistent excitation
`D_ref.HasPEData` (`0 < n`), positive-definite noise covariance `Pξ.PosDef`, and i.i.d. standard
Gaussian data shocks `HasLaw G (stdGaussianMatrix n T) P_data`, let
`ρ := mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))`
`  ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ_est))`.
Then `0 < ρ`, the good-dataset event `{ω | (D ω).noiseEstError ∈ spectralBall n T ρ}` has
`P_data`-probability at least `1 - δ_est`, and on every good dataset `ω` satisfying
`(D ω).IsRealizationOf A B` and `(D ω).HasPEData`, the model estimation errors are bounded by
`(D ω).modelErrorRadius ρ`, any feasible Robust-DD-CS solution certifies covariance tube,
terminal covariance, expected quadratic cost, and Gaussian polytope chance constraints, and any
feasible Robust-DD-MS SLS controller steers the true mean trajectory within all transient,
terminal, and input polyhedra. -/
theorem dust_pipeline_sample_probability {Ω_data : Type*} [MeasurableSpace Ω_data]
    {P_data : Measure Ω_data} {n m T : ℕ} (hn : 0 < n) (D_ref : TrajectoryDataset n m T)
    (hPE_ref : D_ref.HasPEData) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {G : Ω_data → Matrix (Fin n) (Fin T) ℝ} (hG : HasLaw G (stdGaussianMatrix n T) P_data)
    {D : Ω_data → TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ}
    (hreal : ∀ᵐ ω ∂P_data, (D ω).IsRealizationOf A B)
    (hΞ : ∀ᵐ ω ∂P_data, (D ω).Ξ0T = CFC.sqrt Pξ * G ω)
    (hproj : ∀ᵐ ω ∂P_data, (D ω).dataRowProj = D_ref.dataRowProj)
    {δ_est : ℝ} (hδ_est : δ_est ∈ Set.Ioo (0 : ℝ) 1) :
    let ρ := mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
      ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ_est))
    0 < ρ ∧
    ENNReal.ofReal (1 - δ_est) ≤ P_data {ω | (D ω).noiseEstError ∈ spectralBall n T ρ} ∧
    ∀ ω, (D ω).noiseEstError ∈ spectralBall n T ρ →
      (D ω).IsRealizationOf A B → (D ω).HasPEData →
      Matrix.spectralNorm ((D ω).modelEstError A B) ≤ (D ω).modelErrorRadius ρ ∧
      Matrix.spectralNorm (A - (D ω).ceEstA) ≤ (D ω).modelErrorRadius ρ ∧
      Matrix.spectralNorm (B - (D ω).ceEstB) ≤ (D ω).modelErrorRadius ρ ∧
      (∀ (N : ℕ) (Pi Pf : Matrix (Fin n) (Fin n) ℝ)
        (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (Sseq : ℕ → Matrix (Fin T) (Fin n) ℝ)
        (Yseq : ℕ → Matrix (Fin T) (Fin T) ℝ) (lamSeq : ℕ → ℝ),
        Pi.PosDef →
        IsRobustDDCSFeasible (D ω) N (D ω).mleNoiseEst Pξ Pi Pf ρ Pseq Sseq Yseq lamSeq →
        let Kseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ (D ω).U0T * (Sseq k * (Pseq k)⁻¹)
        (∀ k ≤ N, covTrajectory A B Pξ Pi Kseq k ≤ Pseq k) ∧
        covTrajectory A B Pξ Pi Kseq N ≤ Pf ∧
        (∀ (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
          (xr : ℕ → Fin n → ℝ) (μ₀ : Fin n → ℝ) (v_nat : ℕ → Fin m → ℝ)
          (d : ℕ) (D_noise : Matrix (Fin n) (Fin d) ℝ)
          (Ω_on : Type*) [MeasurableSpace Ω_on] (P_on : Measure Ω_on)
          (x₀ : Ω_on → Fin n → ℝ) (w : ℕ → Ω_on → Fin d → ℝ),
          noiseCovariance D_noise = Pξ →
          (∀ k < N, (Q k).PosSemidef) → (∀ k < N, (R k).PosDef) →
          IsGaussianNoiseRealization μ₀ Pi P_on x₀ w →
          ∫ ω', stochasticTotalCost N Q R xr A B D_noise μ₀ Kseq v_nat x₀ w ω' ∂P_on ≤
            meanCost N Q R xr (meanTrajectory A B μ₀ v_nat) v_nat +
              relaxedCovCost N Q R (D ω).U0T Pseq Yseq ∧
          (∀ (k : ℕ), k ≤ N → ∀ {J : ℕ} (α : Fin J → Fin n → ℝ) (β : Fin J → ℝ)
            (δ : Fin J → ℝ),
            (∀ j : Fin J, δ j ∈ Set.Ioc (0 : ℝ) (1 / 2)) →
            (∀ j : Fin J,
              α j ⬝ᵥ meanTrajectory A B μ₀ v_nat k +
                (gaussianReal 0 1).quantile (1 - δ j) *
                  Real.sqrt (α j ⬝ᵥ (Pseq k *ᵥ α j)) + β j ≤ 0) →
            1 - ∑ j : Fin J, δ j ≤
              (P_on {ω' | ∀ j : Fin J,
                α j ⬝ᵥ stochasticStateTraj A B D_noise μ₀ Kseq v_nat x₀ w k ω' +
                  β j ≤ 0}).toReal))) ∧
      (∀ (N qx qxN qu : ℕ) {θ τ γ : ℝ},
        θ ∈ Set.Ioo (0 : ℝ) 1 → 0 < τ → τ ≠ 1 → 0 < γ →
        ∀ (μ₀ : Fin n → ℝ)
          (Fx : Matrix (Fin qx) (Fin n) ℝ) (bx : Fin qx → ℝ)
          (FxN : Matrix (Fin qxN) (Fin n) ℝ) (bxN : Fin qxN → ℝ)
          (Fu : Matrix (Fin qu) (Fin m) ℝ) (bu : Fin qu → ℝ)
          (Φx : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ)
          (Φu : Matrix (Fin (N + 1) × Fin m) (Fin (N + 1) × Fin n) ℝ),
        Φx.IsBlockLowerTriangular → Φu.IsBlockLowerTriangular →
        Matrix.fromCols (1 - slsDownshift N n * slsLiftState N (D ω).ceEstA)
          (-(slsDownshift N n * slsLiftInput N (D ω).ceEstB)) * Matrix.fromRows Φx Φu = 1 →
        (∀ j,
          rddmsConstraintMatrix N Fx FxN Fu j ⬝ᵥ (slsColZero (Matrix.fromRows Φx Φu) *ᵥ μ₀) +
            ‖WithLp.toLp 2
              ((slsColTail (Matrix.fromRows Φx Φu))ᵀ *ᵥ
                rddmsConstraintMatrix N Fx FxN Fu j)‖ *
              ((1 - τ ^ N) / (1 - τ)) * γ ≤ rddmsConstraintRHS N bx bxN bu j) →
        Matrix.spectralNorm
          (Matrix.fromRows
            (((D ω).modelErrorRadius ρ / θ) • slsColTail Φx)
            (((D ω).modelErrorRadius ρ / (1 - θ)) • slsColTail Φu)) ≤ τ →
        ‖WithLp.toLp 2
          (Matrix.fromRows
            (((D ω).modelErrorRadius ρ / θ) • slsColZero Φx)
            (((D ω).modelErrorRadius ρ / (1 - θ)) • slsColZero Φu) *ᵥ μ₀)‖ ≤ γ →
        let L := Φu * Φx⁻¹
        IsRDDMSFeasible N (D ω).ceEstA (D ω).ceEstB μ₀
          ((D ω).modelErrorRadius ρ) ((D ω).modelErrorRadius ρ) Fx bx FxN bxN Fu bu L ∧
        ∀ (μ_true : Fin (N + 1) × Fin n → ℝ) (v_true : Fin (N + 1) × Fin m → ℝ),
          slsStage μ_true 0 = μ₀ →
          (∀ k : Fin N, slsStage μ_true k.succ =
            meanStep A B (slsStage μ_true k.castSucc) (slsStage v_true k.castSucc)) →
          v_true = L *ᵥ μ_true →
          IsRDDMSStageConstrained N Fx bx FxN bxN Fu bu μ_true v_true) := by
  intro ρ
  have hsqrt_ne : CFC.sqrt Pξ ≠ 0 := by
    intro h0
    have hPξ0 : Pξ = 0 := by
      calc Pξ = CFC.sqrt Pξ * (CFC.sqrt Pξ)ᵀ := hPξ.posSemidef.sqrt_mul_transpose_sqrt.symm
        _ = 0 := by rw [h0, Matrix.zero_mul]
    let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have he₀ : e₀ ≠ 0 := fun h ↦ by
      have := congrFun h ⟨0, hn⟩
      simp [e₀] at this
    have hpos := hPξ.dotProduct_mulVec_pos he₀
    rw [hPξ0, Matrix.zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hnorm_pos : 0 < Matrix.spectralNorm (CFC.sqrt Pξ) :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff _).not.mpr hsqrt_ne))
  have hk_pos : (0 : ℝ) < (n * (m + n) : ℕ) := by
    exact_mod_cast Nat.mul_pos hn (Nat.add_pos_right m hn)
  have hu : 1 - δ_est ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ_est.2], by linarith [hδ_est.1]⟩
  have hq_pos : 0 < (chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ_est) := by
    rw [TauCeti.Probability.quantile_chiSquaredMeasure hk_pos.le hu]
    exact mul_pos two_pos (TauCeti.inverseRegularizedGamma_pos (by positivity) hu)
  have hρ_pos : 0 < ρ := mul_pos hnorm_pos (Real.sqrt_pos.mpr hq_pos)
  have hball :=
    finite_sample_noiseEstError_spectralBall hn D_ref hPE_ref hPξ hG hreal hΞ hproj hδ_est
  refine ⟨hρ_pos, hball, fun ω hω_ball hω_real hω_PE ↦ ?_⟩
  have hmn : 0 < m + n := Nat.add_pos_right m hn
  have hnorm_err : Matrix.spectralNorm (D ω).noiseEstError ≤ ρ :=
    (mem_spectralBall_iff ρ _).mp hω_ball
  have hmod : Matrix.spectralNorm ((D ω).modelEstError A B) ≤ (D ω).modelErrorRadius ρ := by
    rw [(D ω).modelErrorRadius_def]
    exact (D ω).spectralNorm_modelEstError_le_div hω_real hω_PE hmn hnorm_err
  have hΔA : Matrix.spectralNorm (A - (D ω).ceEstA) ≤ (D ω).modelErrorRadius ρ :=
    ((D ω).spectralNorm_sub_ceEstA_le A B).trans hmod
  have hΔB : Matrix.spectralNorm (B - (D ω).ceEstB) ≤ (D ω).modelErrorRadius ρ :=
    ((D ω).spectralNorm_sub_ceEstB_le A B).trans hmod
  refine ⟨hmod, hΔA, hΔB, ?_, ?_⟩
  · intro N Pi Pf Pseq Sseq Yseq lamSeq hPi hfeas Kseq
    have hcov_seq := covTrajectory_le_of_isRobustDDCSFeasible hω_real hPi hPξ hfeas hω_ball
    have hcov_N := covTrajectory_horizon_le_of_isRobustDDCSFeasible hω_real hPi hPξ hfeas hω_ball
    refine ⟨hcov_seq, hcov_N, fun Q R xr μ₀ v_nat d D_noise Ω_on _ P_on x₀ w hD_cov hQ hR
        hG_on ↦ ?_⟩
    have hcost_cert :=
      relaxedCovCost_certificate_of_isRobustDDCSFeasible hω_real hPi hPξ hfeas hω_ball hQ hR
    have hcost_sep :=
      integral_stochasticTotalCost_eq_totalSeparatedCost N Q R xr A B D_noise μ₀ Pi Kseq v_nat
        hG_on
    refine ⟨?_, fun k hk J α β δ hδ hineq ↦ ?_⟩
    · rw [hcost_sep, totalSeparatedCost_def, hD_cov]
      linarith [hcost_cert.1, hcost_cert.2]
    · have hbound_k : covTrajectory A B (noiseCovariance D_noise) Pi Kseq k ≤ Pseq k := by
        rw [hD_cov]
        exact hcov_seq k hk
      exact stochasticStateTraj_polytope_chance_constraint_of_cov_le A B D_noise μ₀ Pi Kseq v_nat
        hG_on k hbound_k α β δ hδ hineq
  · intro N qx qxN qu θ τ γ hθ hτ_pos hτ_ne hγ_pos μ₀ Fx bx FxN bxN Fu bu Φx Φu
      hΦx hΦu hnom hlin hτ hγ L
    have hε_pos : 0 < (D ω).modelErrorRadius ρ := by
      rw [(D ω).modelErrorRadius_def]
      exact div_pos hρ_pos (hω_PE.singularValue_min_Smat_pos hmn)
    have hrddms := robust_control_sls_rddmsFeasible hε_pos hε_pos hθ hτ_pos hτ_ne hγ_pos
      (D ω).ceEstA (D ω).ceEstB μ₀ Fx bx FxN bxN Fu bu hΦx hΦu hnom hlin hτ hγ
    refine ⟨hrddms, fun μ_true v_true hμ0 hμ_dyn hv_ctrl ↦ ?_⟩
    refine (isRDDMSFeasible_iff.mp hrddms).2 (A - (D ω).ceEstA) (B - (D ω).ceEstB) μ_true v_true
      hΔA hΔB hμ0 (fun k ↦ ?_) hv_ctrl
    simpa [add_sub_cancel] using hμ_dyn k

open scoped Papers.arxiv_2408_02777 in
private lemma exists_gaussianNoiseRealization_witness (μ₀ : Fin 2 → ℝ)
    {Pi : Matrix (Fin 2) (Fin 2) ℝ} (hPi : Pi.PosDef) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ),
      IsGaussianNoiseRealization μ₀ Pi P x₀ w := by
  let μFam : Option ℕ → Measure (EuclideanSpace ℝ (Fin 2))
    | none => multivariateGaussian (WithLp.toLp 2 μ₀) Pi
    | some _ => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟩ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Option ℕ ↦ EuclideanSpace ℝ (Fin 2)) μFam
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (X none ω).ofLp
  let w : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (some k) ω).ofLp
  have hG : IsGaussianNoiseRealization μ₀ Pi P x₀ w := by
    refine ⟨hPi.posSemidef,
      by simpa [x₀, μFam] using hX_law none,
      fun k ↦ by simpa [w, μFam] using hX_law (some k), ?_⟩
    let g : (idx : Option ℕ) → EuclideanSpace ℝ (Fin 2) → LtiShockSpace 2 2 idx
      | none => id
      | some _ => id
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (⟨⟩ | _) <;> exact measurable_id
    have heq : (fun idx ↦ g idx ∘ X idx) = ltiShockFamily x₀ w := by
      ext idx ω
      rcases idx with ⟨⟩ | k <;> rfl
    rw [← heq]
    exact hX_ind.comp g hg_meas
  have hNontriv : Nontrivial Ω := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hconst :
        stochasticStateTraj (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) μ₀ (fun _ ↦ 0) (fun _ ↦ 0) x₀ w 1 =
        fun _ ↦ stochasticStateTraj 0 0 1 μ₀ (fun _ ↦ 0) (fun _ ↦ 0) x₀ w 1 ω₀ :=
      funext fun ω ↦ congrArg _ (Subsingleton.elim ω ω₀)
    have hcov := vecCov_stochasticStateTraj (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) μ₀ Pi (fun _ ↦ 0)
      (fun _ ↦ 0) hG 1
    have h00 := congrFun (congrFun hcov 0) 0
    rw [hconst, vecCov_const] at h00
    simp [covTrajectory_succ, noiseCovariance_def] at h00
  exact ⟨Ω, mΩ, hNontriv, P, hP, x₀, w, hG⟩

private noncomputable def witnessA : Matrix (Fin 2) (Fin 2) ℝ := !![15 / 64, 0; 0, 1 / 4]

private noncomputable def witnessUData : Fin 4 → Fin 2 → ℝ := fun k ↦
  if k = 0 then ![-(1 / 4), 0] else if k = 1 then ![0, 1]
  else if k = 2 then ![0, -(1 / 4)] else ![1, 0]

private noncomputable def witnessXData : Fin 5 → Fin 2 → ℝ := fun k ↦
  if k.val = 0 then ![1, 0] else if k.val = 1 then ![0, 0]
  else if k.val = 2 then ![0, 1] else if k.val = 3 then ![0, 0] else ![1, 0]

private noncomputable def witnessΞData : Fin 4 → Fin 2 → ℝ := fun k ↦
  if k = 0 then ![1 / 64, 0] else ![0, 0]

private noncomputable def witnessD : TrajectoryDataset 2 2 4 :=
  ⟨witnessUData, witnessXData, witnessΞData⟩

private noncomputable def witnessMu0 : Fin 2 → ℝ := ![1, 0]

private noncomputable def witnessBoxMat : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; -1, 0; 0, 1; 0, -1]

private noncomputable def witnessBoxRHS : Fin 4 → ℝ := ![4, 4, 4, 4]

private noncomputable def witnessL : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 ∧ p.2 = q.2 then -(1 / 4 : ℝ) else 0

private noncomputable def witnessS0 : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 1; 0, 0]

private noncomputable def witnessPseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k ↦ if k = 0 then 1 else (8 : ℝ) • 1

private lemma witness_id_certs :
    witnessD.IsRealizationOf witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    witnessD.HasPEData ∧
    witnessD.mleNoiseEst = 0 ∧
    witnessD.ceEstA = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    witnessD.ceEstB = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    witnessD.noiseEstError ∈ spectralBall 2 4 (1 / 32) ∧
    witnessD.modelErrorRadius (1 / 32) ≤ 1 / 16 ∧
    0 ≤ witnessD.modelErrorRadius (1 / 32) ∧
    witnessD.X0T * witnessS0 = 1 ∧
    witnessD.X1T * witnessS0 = 0 := by
  classical
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ρ : ℝ := 1 / 32
  have hReal : witnessD.IsRealizationOf witnessA B := by
    intro k
    fin_cases k <;> ext i <;> fin_cases i <;>
      dsimp [witnessD, witnessA, B, witnessUData, witnessXData, witnessΞData] <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  let ePerm : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := ![Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 0]
      invFun := fun
        | Sum.inr 0 => 0
        | Sum.inl 1 => 1
        | Sum.inr 1 => 2
        | Sum.inl 0 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with (i | i) <;> fin_cases i <;> rfl }
  let E : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = ePerm j then 1 else 0
  have hE_orth : E.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, ePerm, Matrix.mul_apply]
  have hE_sing : E.singularValue 3 = 1 := by
    have hmul : E * (1 : Matrix (Fin 4) (Fin 4) ℝ) = E := Matrix.mul_one E
    rw [← hmul, hE_orth.singularValue_mul_left (1 : Matrix (Fin 4) (Fin 4) ℝ) 3,
      Matrix.singularValue_def]
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    have hlin : (1 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin =
        Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal (fun _ : Fin 4 ↦ (1 : ℝ))) := by
      rw [← Matrix.diagonal_one, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hlin]
    simpa using Matrix.singularValues_toLin_diagonal b (fun _ : Fin 4 ↦ (1 : ℝ))
      (Equiv.refl (Fin 4)) (fun _ _ _ ↦ le_rfl) 3
  have hDiff_norm : Matrix.spectralNorm (witnessD.Smat - E) ≤ 1 / 2 := by
    refine (Matrix.spectralNorm_le_frobenius_norm (witnessD.Smat - E)).trans ?_
    have hsq : ‖witnessD.Smat - E‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hfrob :
          ‖witnessD.Smat - E‖ ^ 2 =
            ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin 4,
              (witnessD.Smat i j - E i j) * (witnessD.Smat i j - E i j) := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        rfl
      rw [hfrob]
      simp [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four, witnessD, E, ePerm,
        witnessUData, witnessXData, TrajectoryDataset.Smat_apply_inl,
        TrajectoryDataset.Smat_apply_inr]
      norm_num
    nlinarith [norm_nonneg (witnessD.Smat - E)]
  have hSmat_sv : (1 / 2 : ℝ) ≤ witnessD.Smat.singularValue 3 := by
    have hweyl := abs_le.mp (Matrix.abs_singularValue_sub_le witnessD.Smat E 3)
    rw [hE_sing] at hweyl
    linarith [hweyl.1, hDiff_norm]
  have hPE : witnessD.HasPEData := by
    rw [TrajectoryDataset.hasPEData_def]
    have hlt : 3 < witnessD.Smat.rank := (Matrix.singularValue_pos_iff witnessD.Smat 3).mp
      (by linarith)
    have hle : witnessD.Smat.rank ≤ 4 := by
      simpa [Fintype.card_fin] using witnessD.Smat.rank_le_card_width
    omega
  have hSmat_inj : Function.Injective witnessD.Smat.mulVec := by
    intro v w hvw
    have h0 := congrFun hvw (Sum.inr 0)
    have h2 := congrFun hvw (Sum.inr 1)
    have h1 := congrFun hvw (Sum.inl 1)
    have h3 := congrFun hvw (Sum.inl 0)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      TrajectoryDataset.Smat_apply_inl, TrajectoryDataset.Smat_apply_inr,
      witnessD, witnessXData, witnessUData, Fin.isValue] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    ext i
    fin_cases i
    · exact h0
    · change v 1 = w 1; linarith
    · exact h2
    · change v 3 = w 3; linarith
  have hNull0 : witnessD.dataNullProj = 0 := by
    rw [TrajectoryDataset.dataNullProj_def, Matrix.pinv_eq_of_mulVec_injective hSmat_inj]
    have hUnit : IsUnit (witnessD.Smatᴴ * witnessD.Smat) :=
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective witnessD.Smat).mpr hSmat_inj
    have hdet : IsUnit (witnessD.Smatᴴ * witnessD.Smat).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, sub_self]
  have hmle0 : witnessD.mleNoiseEst = 0 := by
    rw [TrajectoryDataset.mleNoiseEst_def, hNull0, Matrix.mul_zero]
  have hX1T_eq : witnessD.X1T =
      Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 4 : ℝ) • 1) * witnessD.Smat := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [witnessD, witnessUData, witnessXData, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two]
  have hceSys : witnessD.ceSystemEst =
      Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 4 : ℝ) • 1) := by
    rw [TrajectoryDataset.ceSystemEst_def, hX1T_eq, Matrix.mul_assoc, hPE.Smat_mul_pinv,
      Matrix.mul_one]
  have hceA : witnessD.ceEstA = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [TrajectoryDataset.ceEstA_def, Matrix.submatrix_apply, id_eq, hceSys]
    rfl
  have hceB : witnessD.ceEstB = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [TrajectoryDataset.ceEstB_def, Matrix.submatrix_apply, id_eq, hceSys]
    rfl
  have herr : witnessD.noiseEstError ∈ spectralBall 2 4 ρ := by
    rw [mem_spectralBall_iff, TrajectoryDataset.noiseEstError_def, hmle0, sub_zero]
    refine (Matrix.spectralNorm_le_iff (by norm_num [ρ])).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_four]
    have hc0 : (witnessD.Ξ0T.toEuclideanLin x).ofLp 0 = (1 / 64 : ℝ) * x.ofLp 0 := by
      change (witnessD.Ξ0T *ᵥ x.ofLp) 0 = _
      simp [witnessD, witnessΞData, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hc1 : (witnessD.Ξ0T.toEuclideanLin x).ofLp 1 = 0 := by
      change (witnessD.Ξ0T *ᵥ x.ofLp) 1 = _
      simp [witnessD, witnessΞData, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hc0, hc1]
    simp only [Real.norm_eq_abs, sq_abs]
    norm_num [ρ]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2),
      sq_nonneg (x.ofLp 3)]
  have hmod_le : witnessD.modelErrorRadius ρ ≤ 1 / 16 := by
    rw [witnessD.modelErrorRadius_def]
    have hdiv := div_le_div_of_nonneg_left (by norm_num [ρ] : (0 : ℝ) ≤ ρ) (by norm_num) hSmat_sv
    exact hdiv.trans (by norm_num [ρ])
  have hmod_nonneg : 0 ≤ witnessD.modelErrorRadius ρ := by
    rw [witnessD.modelErrorRadius_def]
    exact (div_pos (by norm_num [ρ]) (hPE.singularValue_min_Smat_pos (by norm_num))).le
  have hX0T_S0 : witnessD.X0T * witnessS0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessD, witnessXData, witnessS0, Matrix.mul_apply, Fin.sum_univ_four]
  have hX1T_S0 : witnessD.X1T * witnessS0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessD, witnessXData, witnessS0, Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨hReal, hPE, hmle0, hceA, hceB, herr, hmod_le, hmod_nonneg, hX0T_S0, hX1T_S0⟩

private lemma witness_sls_certs
    (hceA : witnessD.ceEstA = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hceB : witnessD.ceEstB = (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hmod_le : witnessD.modelErrorRadius (1 / 32) ≤ 1 / 16)
    (hmod_nonneg : 0 ≤ witnessD.modelErrorRadius (1 / 32)) :
    witnessL.IsBlockLowerTriangular ∧
    Matrix.fromCols (1 - slsDownshift 1 2 * slsLiftState 1 witnessD.ceEstA)
      (-(slsDownshift 1 2 * slsLiftInput 1 witnessD.ceEstB)) *
        Matrix.fromRows (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) witnessL = 1 ∧
    Matrix.spectralNorm
      (Matrix.fromRows
        ((witnessD.modelErrorRadius (1 / 32) / (1 / 2 : ℝ)) •
          slsColTail (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))
        ((witnessD.modelErrorRadius (1 / 32) / (1 - (1 / 2 : ℝ))) •
          slsColTail witnessL)) ≤ (1 / 2 : ℝ) ∧
    ‖WithLp.toLp 2
      (Matrix.fromRows
        ((witnessD.modelErrorRadius (1 / 32) / (1 / 2 : ℝ)) •
          slsColZero (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))
        ((witnessD.modelErrorRadius (1 / 32) / (1 - (1 / 2 : ℝ))) •
          slsColZero witnessL) *ᵥ witnessMu0)‖ ≤ 1 ∧
    (∀ j,
      rddmsConstraintMatrix 1 witnessBoxMat witnessBoxMat witnessBoxMat j ⬝ᵥ
          (slsColZero
            (Matrix.fromRows (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) witnessL) *ᵥ
            witnessMu0) +
        ‖WithLp.toLp 2
          ((slsColTail
            (Matrix.fromRows (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) witnessL))ᵀ *ᵥ
            rddmsConstraintMatrix 1 witnessBoxMat witnessBoxMat witnessBoxMat j)‖ *
          ((1 - (1 / 2 : ℝ) ^ 1) / (1 - (1 / 2 : ℝ))) * 1 ≤
        rddmsConstraintRHS 1 witnessBoxRHS witnessBoxRHS witnessBoxRHS j) := by
  classical
  let ρ : ℝ := 1 / 32
  let Φx : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
  let Φbar := Matrix.fromRows Φx witnessL
  have hL : witnessL.IsBlockLowerTriangular := fun t τ i j hlt ↦ by
    simp [witnessL,
      show ¬ (t = 0 ∧ τ = 0 ∧ i = j) by rintro ⟨rfl, rfl, -⟩; exact lt_irrefl 0 hlt]
  have hop0 : slsLiftState 1 witnessD.ceEstA + slsLiftInput 1 witnessD.ceEstB * witnessL = 0 := by
    rw [hceA, hceB]
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [witnessL, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hPhiX_eq : slsNominalPhiX 1 witnessD.ceEstA witnessD.ceEstB witnessL = Φx := by
    rw [slsNominalPhiX_def, hop0, Matrix.mul_zero, sub_zero, inv_one]
  have hPhiU_eq : slsNominalPhiU 1 witnessD.ceEstA witnessD.ceEstB witnessL = witnessL := by
    rw [slsNominalPhiU_def, hPhiX_eq, Matrix.mul_one]
  have hnom := (system_response_forward witnessD.ceEstA witnessD.ceEstB hL).2.2.2
  rw [hPhiX_eq, hPhiU_eq] at hnom
  let Tmat := Matrix.fromRows
    ((witnessD.modelErrorRadius ρ / (1 / 2 : ℝ)) • slsColTail Φx)
    ((witnessD.modelErrorRadius ρ / (1 - (1 / 2 : ℝ))) • slsColTail witnessL)
  have hτ : Matrix.spectralNorm Tmat ≤ (1 / 2 : ℝ) := by
    rw [Matrix.spectralNorm_le_iff (by positivity)]
    intro z
    have hsq : ‖Tmat.toEuclideanLin z‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖z‖) ^ 2 := by
      have hsc : (witnessD.modelErrorRadius ρ / (1 / 2 : ℝ)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        nlinarith [hmod_nonneg, hmod_le]
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [Tmat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_two, witnessL, Φx, Matrix.one_apply]
      nlinarith [sq_nonneg (z.ofLp (0, 0)), sq_nonneg (z.ofLp (0, 1)), hsc]
    nlinarith [norm_nonneg z, norm_nonneg (Tmat.toEuclideanLin z)]
  let Gvec := Matrix.fromRows
    ((witnessD.modelErrorRadius ρ / (1 / 2 : ℝ)) • slsColZero Φx)
    ((witnessD.modelErrorRadius ρ / (1 - (1 / 2 : ℝ))) • slsColZero witnessL) *ᵥ witnessMu0
  have hγ : ‖WithLp.toLp 2 Gvec‖ ≤ (1 : ℝ) := by
    have hsq : ‖WithLp.toLp 2 Gvec‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Gvec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec,
        dotProduct, witnessL, Φx, witnessMu0, Matrix.one_apply]
      norm_num
      nlinarith [hmod_nonneg, hmod_le]
    nlinarith [norm_nonneg (WithLp.toLp 2 Gvec)]
  let Fmat := rddmsConstraintMatrix 1 witnessBoxMat witnessBoxMat witnessBoxMat
  let bvec := rddmsConstraintRHS 1 witnessBoxRHS witnessBoxRHS witnessBoxRHS
  have hlin : ∀ j, Fmat j ⬝ᵥ (slsColZero Φbar *ᵥ witnessMu0) +
      ‖WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ Fmat j)‖ *
        ((1 - (1 / 2 : ℝ) ^ 1) / (1 - (1 / 2 : ℝ))) * 1 ≤ bvec j := fun j ↦ by
    have hcases : ‖WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ Fmat j)‖ ^ 2 ≤ 1 ∧
        Fmat j ⬝ᵥ (slsColZero Φbar *ᵥ witnessMu0) ≤ 1 ∧ bvec j = 4 := by
      rcases j with ((⟨k, r⟩ | r) | ⟨k, r⟩)
      · fin_cases k
        fin_cases r <;>
          simp [Fmat, bvec, Φbar, Φx, witnessL, witnessBoxMat, witnessBoxRHS, witnessMu0,
            PiLp.norm_sq_eq_of_L2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Fintype.sum_prod_type, Fin.sum_univ_two, rddmsConstraintMatrix_def,
            rddmsConstraintRHS_def, Matrix.one_apply, Fin.eq_zero]
      · refine ⟨?_, ?_,
          by fin_cases r <;> simp [bvec, rddmsConstraintRHS_def, witnessBoxRHS]⟩
        · rw [PiLp.norm_sq_eq_of_L2]
          simp only [Fmat, Φbar, Φx, witnessL, Fintype.sum_prod_type, Fin.sum_univ_one,
            Fin.sum_univ_two, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
            Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs, slsColTail_apply,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, rddmsConstraintMatrix_def,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            Matrix.of_apply, Matrix.one_apply, Fin.succ_zero_eq_one]
          fin_cases r <;> simp [witnessBoxMat, Fin.last]
        · simp only [Fmat, Φbar, Φx, witnessL, dotProduct, Fintype.sum_sum_type,
            Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec, rddmsConstraintMatrix_def,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
            Matrix.fromRows_apply_inr, Matrix.of_apply, slsColZero_apply,
            Matrix.fromRows_apply_inl, Matrix.one_apply]
          fin_cases r <;> norm_num [witnessBoxMat, witnessMu0, Fin.last]
      · fin_cases k <;> fin_cases r <;>
          simp [Fmat, bvec, Φbar, Φx, witnessL, witnessBoxMat, witnessBoxRHS, witnessMu0,
            PiLp.norm_sq_eq_of_L2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Fintype.sum_prod_type, Fin.sum_univ_two, rddmsConstraintMatrix_def,
            rddmsConstraintRHS_def, Matrix.one_apply, Matrix.blockDiagRepeat_apply] <;> norm_num
    have hnorm : ‖WithLp.toLp 2 ((slsColTail Φbar)ᵀ *ᵥ Fmat j)‖ ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).mp hcases.1
    linarith [hcases.2.1, hcases.2.2]
  exact ⟨hL, hnom, hτ, hγ, hlin⟩

private lemma witness_cs_certs
    (hmle0 : witnessD.mleNoiseEst = 0)
    (hX0T_S0 : witnessD.X0T * witnessS0 = 1)
    (hX1T_S0 : witnessD.X1T * witnessS0 = 0) :
    IsRobustDDCSFeasible witnessD 1 witnessD.mleNoiseEst
      (noiseCovariance (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ((8 : ℝ) • 1) (1 / 32)
      witnessPseq (fun _ ↦ witnessS0) (fun _ ↦ 1) (fun _ ↦ 1) := by
  classical
  let D_noise : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ρ : ℝ := 1 / 32
  let Pi : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Pf : Matrix (Fin 2) (Fin 2) ℝ := (8 : ℝ) • 1
  let Sseq : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ witnessS0
  let Yseq : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
  let lamSeq : ℕ → ℝ := fun _ ↦ 1
  have hPi : Pi.PosDef := Matrix.PosDef.one
  have hLMI1 : (covRelaxationLMI1 Pi witnessS0 (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef := by
    rw [posSemidef_covRelaxationLMI1_iff hPi, Matrix.le_iff,
      show Pi = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, inv_one, Matrix.mul_one]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · have hS0t : x ⬝ᵥ (witnessS0 * witnessS0ᵀ) *ᵥ x =
          (witnessS0ᵀ *ᵥ x) ⬝ᵥ (witnessS0ᵀ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hS0t]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_four,
        Fin.sum_univ_two, witnessS0, Matrix.of_apply, Fin.isValue]
      norm_num
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
  have hRobLMI :
      (robustCovPropLMI
        (nominalCovLMI witnessD witnessD.mleNoiseEst (noiseCovariance D_noise) Pf witnessS0 Pi)
        witnessS0 ρ 1).PosSemidef := by
    have hPξ_eq : noiseCovariance D_noise = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [noiseCovariance_def, transpose_one, Matrix.mul_one]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hHerm :
        (robustCovPropLMI
          (nominalCovLMI witnessD witnessD.mleNoiseEst (noiseCovariance D_noise) Pf witnessS0 Pi)
          witnessS0 ρ 1).IsHermitian := by
      have hGhatSymm :
          (nominalCovLMI witnessD witnessD.mleNoiseEst (noiseCovariance D_noise) Pf
            witnessS0 Pi)ᵀ =
            nominalCovLMI witnessD witnessD.mleNoiseEst (noiseCovariance D_noise) Pf
              witnessS0 Pi := by
        rw [nominalCovLMI_def, covRelaxationLMI2_def, Matrix.fromBlocks_transpose]
        simp [Pf, Pi, hPξ_eq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.transpose_mul]
      rw [Matrix.isHermitian_iff_isSymm, robustCovPropLMI_def, Matrix.IsSymm,
        Matrix.fromBlocks_transpose]
      simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_mul, hGhatSymm]
    refine ⟨hHerm, fun x ↦ ?_⟩
    let wv : Fin 4 → ℝ := x ∘ Sum.inl
    let z : Fin 2 ⊕ Fin 2 → ℝ := x ∘ Sum.inr
    let z₁ : Fin 2 → ℝ := z ∘ Sum.inl
    let z₂ : Fin 2 → ℝ := z ∘ Sum.inr
    have hx : x = wv ⊕ᵥ z := (Sum.elim_comp_inl_inr x).symm
    have hz : z = z₁ ⊕ᵥ z₂ := (Sum.elim_comp_inl_inr z).symm
    rw [hx]
    simp only [star_trivial, dotProduct_robustCovPropLMI_mulVec]
    rw [hz, rddcsTheta_mulVec_sumElim, rddcsPi_mulVec_sumElim]
    have hnom_cov :
        (z₁ ⊕ᵥ z₂) ⬝ᵥ
          nominalCovLMI witnessD witnessD.mleNoiseEst (noiseCovariance D_noise) Pf witnessS0 Pi *ᵥ
            (z₁ ⊕ᵥ z₂) =
        7 * (z₁ ⬝ᵥ z₁) + z₂ ⬝ᵥ z₂ := by
      rw [nominalCovLMI_def, hmle0, sub_zero, covRelaxationLMI2_def, Matrix.fromBlocks_mulVec,
        sumElim_dotProduct_sumElim]
      have hL_elim : (z₁ ⊕ᵥ z₂) ∘ Sum.inl = z₁ := by ext i; rfl
      have hR_elim : (z₁ ⊕ᵥ z₂) ∘ Sum.inr = z₂ := by ext i; rfl
      rw [hL_elim, hR_elim, ← Matrix.transpose_mul, hX1T_S0, Matrix.transpose_zero]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, hPξ_eq, Pf, Pi, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rw [hnom_cov, dotProduct_neg]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, witnessS0, ρ]
    norm_num
    nlinarith only [sq_nonneg (wv 0 - z₂ 0 / 32), sq_nonneg (wv 2 - z₂ 1 / 32),
      sq_nonneg (wv 1), sq_nonneg (wv 3), sq_nonneg (z₁ 0), sq_nonneg (z₁ 1),
      sq_nonneg (z₂ 0), sq_nonneg (z₂ 1)]
  rw [isRobustDDCSFeasible_iff]
  refine ⟨fun k hk ↦ ?_, rfl, rfl⟩
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  rw [hk0]
  rw [show witnessPseq 0 = Pi by simp [witnessPseq, Pi],
    show witnessPseq (0 + 1) = Pf by simp [witnessPseq, Pf]]
  exact ⟨hPi.posSemidef, Matrix.PosDef.one.posSemidef, hLMI1, zero_le_one, hRobLMI, hX0T_S0.symm⟩

/-- Concrete two-dimensional (`n = 2`, `m = 2`, `d = 2`, `T = 4`, `N = 1`) non-vacuity witness for
`dust_pipeline_deterministic_certificate`, constructing a genuinely nonzero plant `(A, B, D_noise)`,
a persistently excited trajectory dataset `D` with nonzero disturbance, a feasible Robust-DD-MS SLS
controller around `(D.ceEstA, D.ceEstB)`, a feasible Robust-DD-CS SDP solution around
`D.mleNoiseEst`, and an online Gaussian probability space satisfying every hypothesis and all
end-to-end closed-loop certificates jointly. -/
theorem exists_dust_pipeline_fin_two_witness :
    ∃ (A B D_noise : Matrix (Fin 2) (Fin 2) ℝ) (D : TrajectoryDataset 2 2 4)
      (ρ : ℝ) (μ₀ : Fin 2 → ℝ)
      (Fx : Matrix (Fin 4) (Fin 2) ℝ) (bx : Fin 4 → ℝ)
      (FxN : Matrix (Fin 4) (Fin 2) ℝ) (bxN : Fin 4 → ℝ)
      (Fu : Matrix (Fin 4) (Fin 2) ℝ) (bu : Fin 4 → ℝ)
      (Φx Φu : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (Pi Pf : Matrix (Fin 2) (Fin 2) ℝ)
      (Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (Sseq : ℕ → Matrix (Fin 4) (Fin 2) ℝ)
      (Yseq : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (lamSeq : ℕ → ℝ)
      (μ_true : Fin 2 × Fin 2 → ℝ) (v_true : Fin 2 × Fin 2 → ℝ) (v_nat : ℕ → Fin 2 → ℝ)
      (Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (xr : ℕ → Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P_online : Measure Ω) (_ : IsProbabilityMeasure P_online)
      (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ D_noise ≠ 0 ∧ D.Ξ0T ≠ 0 ∧ 0 < ρ ∧
      (noiseCovariance D_noise).PosDef ∧ Pi.PosDef ∧
      D.IsRealizationOf A B ∧ D.HasPEData ∧ D.noiseEstError ∈ spectralBall 2 4 ρ ∧
      Φx.IsBlockLowerTriangular ∧ Φu.IsBlockLowerTriangular ∧
      v_true = (Φu * Φx⁻¹) *ᵥ μ_true ∧
      IsRDDMSFeasible 1 D.ceEstA D.ceEstB μ₀ (D.modelErrorRadius ρ) (D.modelErrorRadius ρ)
        Fx bx FxN bxN Fu bu (Φu * Φx⁻¹) ∧
      IsRobustDDCSFeasible D 1 D.mleNoiseEst (noiseCovariance D_noise) Pi Pf ρ Pseq Sseq Yseq
        lamSeq ∧
      IsGaussianNoiseRealization μ₀ Pi P_online x₀ w ∧
      IsRDDMSStageConstrained 1 Fx bx FxN bxN Fu bu μ_true v_true ∧
      (∀ k ≤ 1, vecCov P_online (stochasticStateTraj A B D_noise μ₀
        (fun j ↦ D.U0T * (Sseq j * (Pseq j)⁻¹)) v_nat x₀ w k) ≤ Pseq k) ∧
      vecCov P_online (stochasticStateTraj A B D_noise μ₀
        (fun j ↦ D.U0T * (Sseq j * (Pseq j)⁻¹)) v_nat x₀ w 1) ≤ Pf ∧
      ∫ ω, stochasticTotalCost 1 Q R xr A B D_noise μ₀
        (fun j ↦ D.U0T * (Sseq j * (Pseq j)⁻¹)) v_nat x₀ w ω ∂P_online ≤
        meanCost 1 Q R xr (meanTrajectory A B μ₀ v_nat) v_nat +
          relaxedCovCost 1 Q R D.U0T Pseq Yseq ∧
      (∀ (k : ℕ), k ≤ 1 → ∀ {J : ℕ} (α : Fin J → Fin 2 → ℝ) (β : Fin J → ℝ) (δ : Fin J → ℝ),
        (∀ j : Fin J, δ j ∈ Set.Ioc (0 : ℝ) (1 / 2)) →
        (∀ j : Fin J,
          α j ⬝ᵥ meanTrajectory A B μ₀ v_nat k +
            (gaussianReal 0 1).quantile (1 - δ j) * Real.sqrt (α j ⬝ᵥ (Pseq k *ᵥ α j)) +
            β j ≤ 0) →
        1 - ∑ j : Fin J, δ j ≤
          (P_online {ω | ∀ j : Fin J,
            α j ⬝ᵥ stochasticStateTraj A B D_noise μ₀
              (fun j ↦ D.U0T * (Sseq j * (Pseq j)⁻¹)) v_nat x₀ w k ω + β j ≤ 0}).toReal) := by
  classical
  have hPξ : (noiseCovariance (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [show noiseCovariance (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 by
      rw [noiseCovariance_def, transpose_one, Matrix.mul_one]]
    exact Matrix.PosDef.one
  obtain ⟨hReal, hPE, hmle0, hceA, hceB, herr, hmod_le, hmod_nonneg, hX0T_S0, hX1T_S0⟩ :=
    witness_id_certs
  obtain ⟨hL, hnom, hτ, hγ, hlin⟩ := witness_sls_certs hceA hceB hmod_le hmod_nonneg
  have hfeas_cs := witness_cs_certs hmle0 hX0T_S0 hX1T_S0
  have hε_pos : 0 < witnessD.modelErrorRadius (1 / 32) := by
    rw [witnessD.modelErrorRadius_def]
    exact div_pos (by norm_num) (hPE.singularValue_min_Smat_pos (by norm_num))
  have hrddms := robust_control_sls_rddmsFeasible hε_pos hε_pos
    (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ (τ := 1 / 2) (by norm_num) (by norm_num)
    (γ := 1) (by norm_num) witnessD.ceEstA witnessD.ceEstB witnessMu0
    witnessBoxMat witnessBoxRHS witnessBoxMat witnessBoxRHS witnessBoxMat witnessBoxRHS
    Matrix.isBlockLowerTriangular_one hL hnom hlin hτ hγ
  let L_ctrl := witnessL * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)⁻¹
  have hL_ctrl_blt : L_ctrl.IsBlockLowerTriangular := by
    simpa [L_ctrl] using hL
  let μ_true :=
    slsNominalPhiX 1 witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) L_ctrl *ᵥ slsInitVec 1 witnessMu0
  let v_true :=
    slsNominalPhiU 1 witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) L_ctrl *ᵥ slsInitVec 1 witnessMu0
  let v_nat : ℕ → Fin 2 → ℝ := fun k ↦ if hk : k < 2 then slsStage v_true ⟨k, hk⟩ else 0
  have hcl :=
    (sls_closedLoop_response_iff witnessA 1 hL_ctrl_blt (slsInitVec 1 witnessMu0)
      μ_true v_true).mpr ⟨rfl, rfl⟩
  have hroll :=
    (sls_compact_rollout_iff witnessA 1 L_ctrl (slsInitVec 1 witnessMu0) μ_true).mp hcl.1
  have hμ0 : slsStage μ_true 0 = witnessMu0 := by simpa using hroll.1
  have hμ_dyn : ∀ k : Fin 1, slsStage μ_true k.succ =
      meanStep witnessA 1 (slsStage μ_true k.castSucc) (slsStage v_true k.castSucc) := fun k ↦ by
    rw [meanStep_def, hroll.2 k, hcl.2, slsStage_slsInitVec_succ, add_zero]
  have hv_nat : ∀ k : Fin 1, v_nat k = slsStage v_true k.castSucc := fun k ↦ by
    fin_cases k
    simp [v_nat]
  obtain ⟨Ω, mΩ, hNontriv, P_online, hP_online, x₀, w, hG⟩ :=
    exists_gaussianNoiseRealization_witness witnessMu0 Matrix.PosDef.one
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let xr : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  have hcert := dust_pipeline_deterministic_certificate (n := 2) (m := 2) (d := 2) (T := 4) (N := 1)
    (qx := 4) (qxN := 4) (qu := 4) (by norm_num) witnessA 1 1 hPξ witnessD hReal hPE
    (ρ := 1 / 32) (by norm_num) herr (θ := 1 / 2) (τ := 1 / 2) (γ := 1)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) witnessMu0
    witnessBoxMat witnessBoxRHS witnessBoxMat witnessBoxRHS witnessBoxMat witnessBoxRHS
    (Φx := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) (Φu := witnessL)
    Matrix.isBlockLowerTriangular_one hL hnom hlin hτ hγ
    (Pi := 1) (Pf := (8 : ℝ) • 1) Matrix.PosDef.one (Pseq := witnessPseq)
    (Sseq := fun _ ↦ witnessS0) (Yseq := fun _ ↦ 1) (lamSeq := fun _ ↦ 1) hfeas_cs
    (μ_true := μ_true) (v_true := v_true) hμ0 hμ_dyn hcl.2 v_nat hv_nat Q R xr
    (fun _ _ ↦ Matrix.PosDef.one.posSemidef) (fun _ _ ↦ Matrix.PosDef.one) hG
  have hAne : witnessA ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [witnessA] at this
  have hBne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at this
  have hΞne : witnessD.Ξ0T ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 4) ℝ ↦ M 0 0) h
    norm_num [witnessD, witnessΞData] at this
  exact ⟨witnessA, 1, 1, witnessD, 1 / 32, witnessMu0, witnessBoxMat, witnessBoxRHS,
    witnessBoxMat, witnessBoxRHS, witnessBoxMat, witnessBoxRHS, 1, witnessL, 1, (8 : ℝ) • 1,
    witnessPseq, fun _ ↦ witnessS0, fun _ ↦ 1, fun _ ↦ 1, μ_true, v_true, v_nat, Q, R, xr,
    Ω, mΩ, hNontriv, P_online, hP_online, x₀, w,
    hAne, hBne, hBne, hΞne, by norm_num, hPξ, Matrix.PosDef.one, hReal, hPE, herr,
    Matrix.isBlockLowerTriangular_one, hL, hcl.2, hrddms, hfeas_cs, hG,
    hcert.1, hcert.2.2.1, hcert.2.2.2.1, hcert.2.2.2.2.1, hcert.2.2.2.2.2.1⟩

end EndToEndSynthesis

end Papers.arxiv_2408_02777
