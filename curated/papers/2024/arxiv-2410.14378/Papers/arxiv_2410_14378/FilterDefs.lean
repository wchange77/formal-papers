module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.PropernessModel

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reduced-Dimension Centralized Fusion Filter Definitions and Innovation Decomposition

This module defines the recursive deterministic gain/covariance matrices and random estimator
processes of Theorem 1 (`teo centralized filter`, `template.tex:647-768`) of `arXiv:2410.14378v1`
for general reduced block dimension `k ≤ 4` (with `k = 1` for `𝕋_1`-proper and `k = 2` for
`𝕋_2`-proper systems), establishes their exact recursion identities (`\eqref{filter}` through
`\eqref{centralerrorpred}`), proves the three-term pointwise innovation decomposition of
Appendix A (`template.tex:1176`), and verifies that all boundary branches at `t = 1` and `t = 2`
collapse identically to the paper's literal formulas whenever `p(1) = 1`.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Remark 5 (`remark1`, `template.tex:575`) & Theorem 1 initial covariances (`\eqref{D_k(1)}`,
  `template.tex:686, 758`): `matDK1`, `matP0K`.
- Theorem 1 recursions (`template.tex:651-764`): `extractFirst`, `hatXTkFil`, `hatXKFil`
  (`\eqref{filter}`), `hatXKPred` (`\eqref{pred}`), `innovK` (`\eqref{central innovations}`),
  `hatYKPred` (`\eqref{esty}`), `matThetaK` (`\eqref{Theta}`), `matOmegaK`
  (`\eqref{Omega central filter theorem}`), `matLK`, `matHK`, `matPKFil`
  (`\eqref{centralerrorfil}`), `matPKPred` (`\eqref{centralerrorpred}`), `matPTkFil`.
- Appendix A (`template.tex:1176`): `innovK_succ_succ_decomp`,
  `boundary_formulas_agree_when_prob_one`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2410_14378

section Extraction

/-- Extraction matrix `[I_n, 0]` mapping a `k`-block vector `Fin k × ι → 𝕋` (for `0 < k`) to its
first `n` components `ι → 𝕋`. -/
noncomputable def extractFirst (k : ℕ) (hk0 : 0 < k) (ι : Type*) [DecidableEq ι] :
    Matrix ι (Fin k × ι) Tessarine :=
  Matrix.of fun i p ↦ if p.1 = ⟨0, hk0⟩ ∧ p.2 = i then 1 else 0

/-- Entrywise formula for `extractFirst`. -/
@[simp]
lemma extractFirst_apply {ι : Type*} [DecidableEq ι] (k : ℕ) (hk0 : 0 < k) (i : ι)
    (p : Fin k × ι) :
    extractFirst k hk0 ι i p = if p.1 = ⟨0, hk0⟩ ∧ p.2 = i then 1 else 0 := rfl

/-- `extractFirst` extracts the `0`-th block of a vector. -/
@[simp]
lemma extractFirst_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (hk0 : 0 < k)
    (v : Fin k × ι → Tessarine) (i : ι) :
    (extractFirst k hk0 ι *ᵥ v) i = v (⟨0, hk0⟩, i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨0, hk0⟩ : Fin k)]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro a _ ha
    refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [ha]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

/-- `(extractFirst k hk0 ι)ᴴ = (extractFirst k hk0 ι)ᵀ`. -/
lemma extractFirst_conjTranspose {ι : Type*} [DecidableEq ι] (k : ℕ) (hk0 : 0 < k) :
    (extractFirst k hk0 ι)ᴴ = (extractFirst k hk0 ι)ᵀ := by
  refine Matrix.ext fun p i ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, extractFirst_apply]
  split_ifs <;> simp

private lemma projBlock_conjTranspose {ι : Type*} [DecidableEq ι] (k : ℕ) (hk : k ≤ 4) :
    (projBlock k hk ι)ᴴ = (projBlock k hk ι)ᵀ := by
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, projBlock_apply]
  split_ifs <;> simp

end Extraction

namespace TessarinePacketDropoutModel

section StackedObs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Extracting the first `n` components of `M.stateK k hk t` recovers `M.state t`. -/
lemma extractFirst_mulVec_stateK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk0 : 0 < k) (hk : k ≤ 4) (t : ℕ) (ω : Ω) :
    extractFirst k hk0 ι *ᵥ M.stateK k hk t ω = M.state t ω := by
  funext i
  rw [extractFirst_mulVec]
  change (projBlock k hk ι *ᵥ augVec (M.state t ω)) (⟨0, hk0⟩, i) = M.state t ω i
  rw [projBlock_mulVec]
  simp [augVec_apply, conjAt_zero]

/-- Stacked reduced observations `{y_k(1), …, y_k(t)}` indexed by `Fin t × R × Fin k × ι`. -/
noncomputable def stackedObsK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : Ω → Fin t × R × Fin k × ι → Tessarine :=
  fun ω p ↦ M.obsK k hk (p.1.val + 1) ω p.2

/-- Stacked full WL observations `{y⃗(1), …, y⃗(t)}` indexed by `Fin t × R × Fin 4 × ι`. -/
noncomputable def stackedObsFull (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Ω → Fin t × R × Fin 4 × ι → Tessarine :=
  fun ω p ↦ M.vecY (p.1.val + 1) ω p.2

/-- Entrywise evaluation of `stackedObsK`. -/
@[simp]
lemma stackedObsK_apply (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (ω : Ω) (s : Fin t) (q : R × Fin k × ι) :
    M.stackedObsK k hk t ω (s, q) = M.obsK k hk (s.val + 1) ω q := rfl

/-- Entrywise evaluation of `stackedObsFull`. -/
@[simp]
lemma stackedObsFull_apply (M : TessarinePacketDropoutModel P R ι)
    (t : ℕ) (ω : Ω) (s : Fin t) (q : R × Fin 4 × ι) :
    M.stackedObsFull t ω (s, q) = M.vecY (s.val + 1) ω q := rfl

/-- `IsL2` regularity of `stackedObsK`. -/
theorem stackedObsK_L2 (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) : IsL2 P (M.stackedObsK k hk t) :=
  fun ⟨s, q⟩ ↦ M.obsK_L2 k hk (s.val + 1) q

/-- `IsL2` regularity of `stackedObsFull`. -/
theorem stackedObsFull_L2 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    IsL2 P (M.stackedObsFull t) :=
  fun ⟨s, q⟩ ↦ M.vecY_L2 (s.val + 1) q

/-- `stackedObsK k hk t` is past-measurable at any time `T > t`. -/
theorem isPastMeasurable_stackedObsK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) {T t : ℕ} (ht : t < T) :
    M.IsPastMeasurable T (M.stackedObsK k hk t) := by
  have hcoord : ∀ s : Fin t, M.IsPastMeasurable T (M.obsK k hk (s.val + 1)) := fun s ↦
    M.isPastMeasurable_obsK k hk (Nat.lt_of_le_of_lt s.isLt ht)
  choose φ hφ hEq using hcoord
  refine ⟨fun p q ↦ φ q.1 p q.2, Measurable.of_eval fun ⟨s, q⟩ ↦
    (measurable_pi_apply q).comp (hφ s), ?_⟩
  funext ω ⟨s, q⟩
  exact congrArg (fun f : R × Fin k × ι → Tessarine ↦ f q) (congrFun (hEq s) ω)

end StackedObs

section FilterRecursion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Initial reduced state covariance `D_k(1) = [I_{kn}, 0] Γ_{x̄}(1, 1) [I_{kn}, 0]ᵀ`. -/
noncomputable def matDK1 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) :
    Matrix (Fin k × ι) (Fin k × ι) Tessarine :=
  projBlock k hk ι * M.gammaBarX 1 * (projBlock k hk ι)ᵀ

/-- Initial reduced state covariance at `t = 0`:
`P_{0_k} = [I_{kn}, 0] Γ_{x̄}(0, 0) [I_{kn}, 0]ᵀ`. -/
noncomputable def matP0K (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) :
    Matrix (Fin k × ι) (Fin k × ι) Tessarine :=
  projBlock k hk ι * M.gammaBarX 0 * (projBlock k hk ι)ᵀ

/-- `D_k(1) = Γ_{x_k(1), x_k(1)}`. -/
theorem matDK1_eq_pseudoCorr (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) :
    M.matDK1 k hk = pseudoCorr P (M.stateK k hk 1) (M.stateK k hk 1) := by
  change projBlock k hk ι * pseudoCorr P (fun ω ↦ augVec (M.state 1 ω))
      (fun ω ↦ augVec (M.state 1 ω)) * (projBlock k hk ι)ᵀ =
    pseudoCorr P (fun ω ↦ projBlock k hk ι *ᵥ augVec (M.state 1 ω))
      (fun ω ↦ projBlock k hk ι *ᵥ augVec (M.state 1 ω))
  rw [pseudoCorr_mulVec_left _ (M.state_L2 1).augVec ((M.state_L2 1).augVec.mulVec _),
    pseudoCorr_mulVec_right _ (M.state_L2 1).augVec (M.state_L2 1).augVec,
    projBlock_conjTranspose, Matrix.mul_assoc]

/-- `P_{0_k} = Γ_{x_k(0), x_k(0)}`. -/
theorem matP0K_eq_pseudoCorr (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) :
    M.matP0K k hk = pseudoCorr P (M.stateK k hk 0) (M.stateK k hk 0) := by
  change projBlock k hk ι * pseudoCorr P (fun ω ↦ augVec (M.state 0 ω))
      (fun ω ↦ augVec (M.state 0 ω)) * (projBlock k hk ι)ᵀ =
    pseudoCorr P (fun ω ↦ projBlock k hk ι *ᵥ augVec (M.state 0 ω))
      (fun ω ↦ projBlock k hk ι *ᵥ augVec (M.state 0 ω))
  rw [pseudoCorr_mulVec_left _ (M.state_L2 0).augVec ((M.state_L2 0).augVec.mulVec _),
    pseudoCorr_mulVec_right _ (M.state_L2 0).augVec (M.state_L2 0).augVec,
    projBlock_conjTranspose, Matrix.mul_assoc]

/-- One-step state-innovation cross-covariance operator `Θ_k(t)` given `P_k(t | t - 1)`. -/
noncomputable def thetaOfPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (t : ℕ) (P_pred : Matrix (Fin k × ι) (Fin k × ι) Tessarine) :
    Matrix (Fin k × ι) (R × Fin k × ι) Tessarine :=
  match t with
  | 0 => 0
  | 1 => M.matDK1 k hk * (matCk k R ι)ᵀ
  | m + 2 => P_pred * (matCk k R ι)ᵀ * PiK (m + 2)

/-- First Hadamard covariance term of `Ω_k(t)`:
`Υ_k (Cov(γ⃗^r(t)) ⊙ (Ψ_1(t) - Ψ_2(t) - Ψ_2(t)ᴴ + Ψ_3(t))) Υ_kᴴ`. -/
noncomputable def matOmegaTerm1 (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine :=
  matUpsilonK k hk R ι *
    ((realCov P (M.vecGammaReal t)).map (algebraMap ℝ Tessarine) ⊙
      (M.matPsi1 t - M.matPsi2 t - (M.matPsi2 t)ᴴ + M.matPsi3 t)) *
    (matUpsilonK k hk R ι)ᴴ

/-- Second Hadamard noise term of `Ω_k(t)`:
`Υ_k (Γ_{γ⃗^r}(t, t) ⊙ (Υᴴ R⃗(t) Υ)) Υ_kᴴ`. -/
noncomputable def matOmegaTerm2 (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine :=
  matUpsilonK k hk R ι *
    ((realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ Tessarine) ⊙
      ((matUpsilon R ι)ᴴ * M.matVecR t * matUpsilon R ι)) *
    (matUpsilonK k hk R ι)ᴴ

/-- One-step innovation pseudo-covariance operator `Ω_k(t)` given `P_k(t | t - 1)`, with
`t = 1` branch `𝒞_k D_k(1) 𝒞_kᵀ + R_k(1)`. -/
noncomputable def omegaOfPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (t : ℕ) (P_pred : Matrix (Fin k × ι) (Fin k × ι) Tessarine) :
    Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine :=
  match t with
  | 0 => 0
  | 1 => matCk k R ι * M.matDK1 k hk * (matCk k R ι)ᵀ + M.matRK k hk 1
  | m + 2 =>
      M.matOmegaTerm1 k hk (m + 2) +
      M.matOmegaTerm2 k hk (m + 2) +
      PiK (m + 2) * matCk k R ι * P_pred * (matCk k R ι)ᵀ * PiK (m + 2)

/-- One-step filtering gain `L_k(t) = Θ_k(t) Ω_k(t)⁻¹`. -/
noncomputable def gainLOfPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (t : ℕ) (P_pred : Matrix (Fin k × ι) (Fin k × ι) Tessarine) :
    Matrix (Fin k × ι) (R × Fin k × ι) Tessarine :=
  M.thetaOfPred k hk PiK t P_pred * (M.omegaOfPred k hk PiK t P_pred)⁻¹

/-- One-step prediction noise gain `H_k(t)`, with `t = 1` branch `H_k(1) = S_k(1) Ω_k(1)⁻¹`
and `H_k(t) = S_k(t) Π_k(t) Ω_k(t)⁻¹` for `t ≥ 2`. -/
noncomputable def gainHOfPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (t : ℕ) (P_pred : Matrix (Fin k × ι) (Fin k × ι) Tessarine) :
    Matrix (Fin k × ι) (R × Fin k × ι) Tessarine :=
  match t with
  | 0 => 0
  | 1 => M.matSK k hk 1 * (M.omegaOfPred k hk PiK 1 P_pred)⁻¹
  | m + 2 => M.matSK k hk (m + 2) * PiK (m + 2) * (M.omegaOfPred k hk PiK (m + 2) P_pred)⁻¹

/-- One-step filtering error pseudo-covariance operator `P_k(t | t)`. -/
noncomputable def pFilOfPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (t : ℕ) (P_pred : Matrix (Fin k × ι) (Fin k × ι) Tessarine) :
    Matrix (Fin k × ι) (Fin k × ι) Tessarine :=
  let Θ := M.thetaOfPred k hk PiK t P_pred
  let Ωm := M.omegaOfPred k hk PiK t P_pred
  P_pred - Θ * Ωm⁻¹ * Θᴴ

/-- One-step prediction error pseudo-covariance operator `P_k(t + 1 | t)`. -/
noncomputable def pPredNextOfPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (t : ℕ) (P_pred : Matrix (Fin k × ι) (Fin k × ι) Tessarine) :
    Matrix (Fin k × ι) (Fin k × ι) Tessarine :=
  let Φ := M.matPhiK k hk t
  let Pfil := M.pFilOfPred k hk PiK t P_pred
  let Θ := M.thetaOfPred k hk PiK t P_pred
  let Ωm := M.omegaOfPred k hk PiK t P_pred
  let H := M.gainHOfPred k hk PiK t P_pred
  Φ * Pfil * Φᴴ - Φ * Θ * Hᴴ - H * Θᴴ * Φᴴ - H * Ωm * Hᴴ + M.matQK k hk t

/-- Recursive prediction error pseudo-covariance matrix `P_k(t | t - 1)`, initialized at
`P_k(1 | 0) = D_k(1)`. -/
noncomputable def matPKPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    ℕ → Matrix (Fin k × ι) (Fin k × ι) Tessarine
  | 0 => M.matP0K k hk
  | 1 => M.matDK1 k hk
  | m + 2 => M.pPredNextOfPred k hk PiK (m + 1) (M.matPKPred k hk PiK (m + 1))

/-- State-innovation cross-covariance matrix `Θ_k(t)`. -/
noncomputable def matThetaK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    Matrix (Fin k × ι) (R × Fin k × ι) Tessarine :=
  M.thetaOfPred k hk PiK t (M.matPKPred k hk PiK t)

/-- Innovation pseudo-covariance matrix `Ω_k(t)`. -/
noncomputable def matOmegaK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine :=
  M.omegaOfPred k hk PiK t (M.matPKPred k hk PiK t)

/-- Filtering gain matrix `L_k(t) = Θ_k(t) Ω_k(t)⁻¹`. -/
noncomputable def matLK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    Matrix (Fin k × ι) (R × Fin k × ι) Tessarine :=
  M.gainLOfPred k hk PiK t (M.matPKPred k hk PiK t)

/-- Prediction noise gain matrix `H_k(t)`. -/
noncomputable def matHK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    Matrix (Fin k × ι) (R × Fin k × ι) Tessarine :=
  M.gainHOfPred k hk PiK t (M.matPKPred k hk PiK t)

/-- Filtering error pseudo-covariance matrix `P_k(t | t)`, initialized at
`P_k(0 | 0) = P_{0_k}`. -/
noncomputable def matPKFil (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    ℕ → Matrix (Fin k × ι) (Fin k × ι) Tessarine
  | 0 => M.matP0K k hk
  | t + 1 => M.pFilOfPred k hk PiK (t + 1) (M.matPKPred k hk PiK (t + 1))

/-- Extracted `n × n` `𝕋_k`-proper filtering error pseudo-covariance matrix `P^{𝕋_k}(t | t)`. -/
noncomputable def matPTkFil (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk0 : 0 < k) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    Matrix ι ι Tessarine :=
  extractFirst k hk0 ι * M.matPKFil k hk PiK t * (extractFirst k hk0 ι)ᵀ

/-- One-step innovation operator `ε_k(t)` as a function of `x̂_k(t | t - 1)`. -/
noncomputable def innovOfPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (t : ℕ) (xhatPred : Ω → Fin k × ι → Tessarine) : Ω → R × Fin k × ι → Tessarine :=
  match t with
  | 0 => fun _ _ ↦ 0
  | 1 => M.obsK k hk 1
  | m + 2 => fun ω ↦
      M.obsK k hk (m + 2) ω -
        PiK (m + 2) *ᵥ (matCk k R ι *ᵥ xhatPred ω) -
        (1 - PiK (m + 2)) *ᵥ M.obsK k hk (m + 1) ω

/-- Recursive one-step state predictor `x̂_k(t | t - 1)`, initialized at `x̂_k(1 | 0) = 0`. -/
noncomputable def hatXKPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    ℕ → Ω → Fin k × ι → Tessarine
  | 0 => fun _ _ ↦ 0
  | 1 => fun _ _ ↦ 0
  | m + 2 => fun ω ↦
      let xp := M.hatXKPred k hk PiK (m + 1) ω
      let eps := M.innovOfPred k hk PiK (m + 1) (M.hatXKPred k hk PiK (m + 1)) ω
      let xf := xp + M.matLK k hk PiK (m + 1) *ᵥ eps
      M.matPhiK k hk (m + 1) *ᵥ xf + M.matHK k hk PiK (m + 1) *ᵥ eps

/-- Reduced-dimension innovation process `ε_k(t)`. -/
noncomputable def innovK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    Ω → R × Fin k × ι → Tessarine :=
  M.innovOfPred k hk PiK t (M.hatXKPred k hk PiK t)

/-- Recursive reduced-dimension state filter `x̂_k(t | t)`, initialized at `x̂_k(0 | 0) = 0`. -/
noncomputable def hatXKFil (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    ℕ → Ω → Fin k × ι → Tessarine
  | 0 => fun _ _ ↦ 0
  | t + 1 => fun ω ↦ M.hatXKPred k hk PiK (t + 1) ω + M.matLK k hk PiK (t + 1) *ᵥ
      M.innovK k hk PiK (t + 1) ω

/-- Extracted `n`-dimensional `𝕋_k`-proper centralized fusion filter `x̂^{𝕋_k}(t | t)`. -/
noncomputable def hatXTkFil (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk0 : 0 < k) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    Ω → ι → Tessarine :=
  fun ω ↦ extractFirst k hk0 ι *ᵥ M.hatXKFil k hk PiK t ω

/-- One-step observation predictor `ŷ_k(t | t - 1)` for `t ≥ 2`. -/
noncomputable def hatYKPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    Ω → R × Fin k × ι → Tessarine :=
  fun ω ↦
    PiK t *ᵥ (matCk k R ι *ᵥ M.hatXKPred k hk PiK t ω) +
      (1 - PiK t) *ᵥ M.obsK k hk (t - 1) ω

-- Definitional equation lemmas matching Theorem 1 verbatim

/-- Recursive filter update `x̂_k(t | t) = x̂_k(t | t - 1) + L_k(t) ε_k(t)` for `t ≥ 1`. -/
theorem hatXKFil_succ (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) (ω : Ω) :
    M.hatXKFil k hk PiK (t + 1) ω =
      M.hatXKPred k hk PiK (t + 1) ω + M.matLK k hk PiK (t + 1) *ᵥ M.innovK k hk PiK (t + 1) ω :=
  rfl

/-- Recursive one-step prediction update for `t ≥ 1`. -/
theorem hatXKPred_succ_succ (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) (ω : Ω) :
    M.hatXKPred k hk PiK (t + 2) ω =
      M.matPhiK k hk (t + 1) *ᵥ M.hatXKFil k hk PiK (t + 1) ω +
        M.matHK k hk PiK (t + 1) *ᵥ M.innovK k hk PiK (t + 1) ω :=
  rfl

/-- Initial innovation value `ε_k(1) = y_k(1)`. -/
theorem innovK_one (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    M.innovK k hk PiK 1 = M.obsK k hk 1 := rfl

/-- Recursive innovation identity for `t ≥ 2`. -/
theorem innovK_succ_succ (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (m : ℕ) (ω : Ω) :
    M.innovK k hk PiK (m + 2) ω =
      M.obsK k hk (m + 2) ω -
        PiK (m + 2) *ᵥ (matCk k R ι *ᵥ M.hatXKPred k hk PiK (m + 2) ω) -
        (1 - PiK (m + 2)) *ᵥ M.obsK k hk (m + 1) ω :=
  rfl

/-- `ε_k(t) = y_k(t) - ŷ_k(t | t - 1)` for `t ≥ 2`. -/
theorem innovK_succ_succ_eq_sub_hatYKPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (m : ℕ) (ω : Ω) :
    M.innovK k hk PiK (m + 2) ω =
      M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω := by
  change M.obsK k hk (m + 2) ω -
      PiK (m + 2) *ᵥ (matCk k R ι *ᵥ M.hatXKPred k hk PiK (m + 2) ω) -
      (1 - PiK (m + 2)) *ᵥ M.obsK k hk (m + 1) ω =
    M.obsK k hk (m + 2) ω -
      (PiK (m + 2) *ᵥ (matCk k R ι *ᵥ M.hatXKPred k hk PiK (m + 2) ω) +
        (1 - PiK (m + 2)) *ᵥ M.obsK k hk (m + 1) ω)
  abel

/-- Initial cross-covariance `Θ_k(1) = D_k(1) 𝒞_kᵀ` (`= 1_Rᵀ ⊗ D_k(1)`). -/
theorem matThetaK_one (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    M.matThetaK k hk PiK 1 = M.matDK1 k hk * (matCk k R ι)ᵀ := rfl

/-- Entrywise Kronecker form `Θ_k(1) = 1_Rᵀ ⊗ D_k(1)`. -/
theorem matThetaK_one_apply (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (a b : Fin k) (r : R) (i j : ι) :
    M.matThetaK k hk PiK 1 (a, i) (r, b, j) = M.matDK1 k hk (a, i) (b, j) := by
  rw [matThetaK_one, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.transpose_apply, matCk_apply]
    · intro l _ hlj; simp [Matrix.transpose_apply, matCk_apply, Ne.symm hlj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro c _ hcb
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Matrix.transpose_apply, matCk_apply, Ne.symm hcb]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

/-- Cross-covariance formula for `t ≥ 2`: `Θ_k(t) = P_k(t | t - 1) 𝒞_kᵀ Π_k(t)`. -/
theorem matThetaK_succ_succ (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (m : ℕ) :
    M.matThetaK k hk PiK (m + 2) =
      M.matPKPred k hk PiK (m + 2) * (matCk k R ι)ᵀ * PiK (m + 2) := rfl

/-- Exact initial innovation covariance `Ω_k(1) = 𝒞_k D_k(1) 𝒞_kᵀ + R_k(1)`. -/
theorem matOmegaK_one (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    M.matOmegaK k hk PiK 1 =
      matCk k R ι * M.matDK1 k hk * (matCk k R ι)ᵀ + M.matRK k hk 1 := rfl

/-- Innovation pseudo-covariance formula for `t ≥ 2`. -/
theorem matOmegaK_succ_succ (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (m : ℕ) :
    M.matOmegaK k hk PiK (m + 2) =
      M.matOmegaTerm1 k hk (m + 2) +
      M.matOmegaTerm2 k hk (m + 2) +
      PiK (m + 2) * matCk k R ι * M.matPKPred k hk PiK (m + 2) * (matCk k R ι)ᵀ * PiK (m + 2) :=
  rfl

/-- Unfolding identity for the filtering gain `L_k(t) = Θ_k(t) Ω_k(t)⁻¹`. -/
theorem matLK_eq (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    M.matLK k hk PiK t = M.matThetaK k hk PiK t * (M.matOmegaK k hk PiK t)⁻¹ := rfl

/-- Exact initial noise gain `H_k(1) = S_k(1) Ω_k(1)⁻¹`. -/
theorem matHK_one (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    M.matHK k hk PiK 1 = M.matSK k hk 1 * (M.matOmegaK k hk PiK 1)⁻¹ := rfl

/-- Prediction noise gain `H_k(t) = S_k(t) Π_k(t) Ω_k(t)⁻¹` for `t ≥ 2`. -/
theorem matHK_succ_succ (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (m : ℕ) :
    M.matHK k hk PiK (m + 2) =
      M.matSK k hk (m + 2) * PiK (m + 2) * (M.matOmegaK k hk PiK (m + 2))⁻¹ := rfl

/-- Filtering error pseudo-covariance update for `t ≥ 1`. -/
theorem matPKFil_succ (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    M.matPKFil k hk PiK (t + 1) =
      M.matPKPred k hk PiK (t + 1) -
        M.matThetaK k hk PiK (t + 1) * (M.matOmegaK k hk PiK (t + 1))⁻¹ *
          (M.matThetaK k hk PiK (t + 1))ᴴ := rfl

/-- Prediction error pseudo-covariance update for `t ≥ 1`. -/
theorem matPKPred_succ_succ (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    M.matPKPred k hk PiK (t + 2) =
      M.matPhiK k hk (t + 1) * M.matPKFil k hk PiK (t + 1) * (M.matPhiK k hk (t + 1))ᴴ -
        M.matPhiK k hk (t + 1) * M.matThetaK k hk PiK (t + 1) * (M.matHK k hk PiK (t + 1))ᴴ -
        M.matHK k hk PiK (t + 1) * (M.matThetaK k hk PiK (t + 1))ᴴ * (M.matPhiK k hk (t + 1))ᴴ -
        M.matHK k hk PiK (t + 1) * M.matOmegaK k hk PiK (t + 1) * (M.matHK k hk PiK (t + 1))ᴴ +
        M.matQK k hk (t + 1) := rfl

end FilterRecursion

section RegularityAndDecomposition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- `IsL2` regularity of `stateK`, `noiseUK`, and `noiseVK`. -/
theorem stateK_L2 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    IsL2 P (M.stateK k hk t) :=
  (M.state_L2 t).augVec.mulVec _

/-- `IsL2` regularity of `noiseUK`. -/
theorem noiseUK_L2 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    IsL2 P (M.noiseUK k hk t) :=
  (M.u_L2 t).augVec.mulVec _

/-- `IsL2` regularity of `noiseVK`. -/
theorem noiseVK_L2 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    IsL2 P (M.noiseVK k hk t) :=
  (M.vecV_L2 t).mulVec _

/-- `IsL2` regularity of `hatXKPred`. -/
theorem hatXKPred_L2 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    ∀ t, IsL2 P (M.hatXKPred k hk PiK t)
  | 0 => fun _ ↦ MemLp.zero'
  | 1 => fun _ ↦ MemLp.zero'
  | m + 2 => by
      have ih := M.hatXKPred_L2 k hk PiK (m + 1)
      have heps : IsL2 P (M.innovK k hk PiK (m + 1)) := by
        cases m with
        | zero => exact M.obsK_L2 k hk 1
        | succ m' =>
            exact ((M.obsK_L2 k hk (m' + 2)).sub ((ih.mulVec _).mulVec _)).sub
              ((M.obsK_L2 k hk (m' + 1)).mulVec _)
      have hxf : IsL2 P (M.hatXKFil k hk PiK (m + 1)) := ih.add (heps.mulVec _)
      exact (hxf.mulVec _).add (heps.mulVec _)

/-- `IsL2` regularity of `innovK`. -/
theorem innovK_L2 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    ∀ t, IsL2 P (M.innovK k hk PiK t)
  | 0 => fun _ ↦ MemLp.zero'
  | 1 => M.obsK_L2 k hk 1
  | m + 2 =>
      ((M.obsK_L2 k hk (m + 2)).sub (((M.hatXKPred_L2 k hk PiK (m + 2)).mulVec _).mulVec _)).sub
        ((M.obsK_L2 k hk (m + 1)).mulVec _)

/-- `IsL2` regularity of `hatXKFil`. -/
theorem hatXKFil_L2 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    ∀ t, IsL2 P (M.hatXKFil k hk PiK t)
  | 0 => fun _ ↦ MemLp.zero'
  | t + 1 => (M.hatXKPred_L2 k hk PiK (t + 1)).add ((M.innovK_L2 k hk PiK (t + 1)).mulVec _)

/-- `IsL2` regularity of `hatYKPred`. -/
theorem hatYKPred_L2 (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ) :
    IsL2 P (M.hatYKPred k hk PiK t) :=
  (((M.hatXKPred_L2 k hk PiK t).mulVec _).mulVec _).add ((M.obsK_L2 k hk (t - 1)).mulVec _)

/-- `hatXKPred t` is past-measurable at time `t` (it depends only on `{y_k(1), …, y_k(t - 1)}`). -/
theorem isPastMeasurable_hatXKPred (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    ∀ t, M.IsPastMeasurable t (M.hatXKPred k hk PiK t)
  | 0 => M.isPastMeasurable_zero 0 _
  | 1 => M.isPastMeasurable_zero 1 _
  | m + 2 => by
      have ih : M.IsPastMeasurable (m + 2) (M.hatXKPred k hk PiK (m + 1)) :=
        (M.isPastMeasurable_hatXKPred k hk PiK (m + 1)).mono (Nat.le_succ (m + 1))
      have heps : M.IsPastMeasurable (m + 2) (M.innovK k hk PiK (m + 1)) := by
        cases m with
        | zero => exact M.isPastMeasurable_obsK k hk (by omega)
        | succ m' =>
            exact ((M.isPastMeasurable_obsK k hk (Nat.lt_succ_self (m' + 2))).sub
              ((ih.mulVec _).mulVec _)).sub
              ((M.isPastMeasurable_obsK k hk (by omega)).mulVec _)
      have hxf : M.IsPastMeasurable (m + 2) (M.hatXKFil k hk PiK (m + 1)) :=
        ih.add (heps.mulVec _)
      exact (hxf.mulVec _).add (heps.mulVec _)

/-- Complement identity `D̄_k^{(1 - γ⃗)}(t) = Δ_k - D̄_k^{γ⃗}(t)`. -/
theorem matDVecOneSubGammaK_eq_sub (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (ω : Ω) :
    M.matDVecOneSubGammaK k hk t ω = matDeltaK k hk R ι - M.matDVecGammaK k hk t ω := by
  have hdiag :
      Matrix.diagonal (fun p : R × Fin 4 × ι ↦
        algebraMap ℝ Tessarine (M.vecOneSubGammaReal t ω p)) =
      1 - Matrix.diagonal (fun p : R × Fin 4 × ι ↦
        algebraMap ℝ Tessarine (M.vecGammaReal t ω p)) := by
    refine Matrix.ext fun p q ↦ ?_
    by_cases h : p = q
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq]
      change algebraMap ℝ Tessarine (1 - M.vecGammaReal t ω p) =
        1 - algebraMap ℝ Tessarine (M.vecGammaReal t ω p)
      rw [map_sub, map_one]
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]
  change matUpsilonK k hk R ι *
      Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.vecOneSubGammaReal t ω p)) *
      (matUpsilon R ι)ᴴ =
    matDeltaK k hk R ι -
      matUpsilonK k hk R ι *
        Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.vecGammaReal t ω p)) *
        (matUpsilon R ι)ᴴ
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    matUpsilonK_mul_matUpsilon_conjTranspose]

/-- **Pointwise 3-term Innovation Decomposition**: whenever `Π̄_k^{γ⃗}(t) = Π_k(t) Δ_k`, for
every `t = m + 2 ≥ 2`:
`ε_k(t) = Δ D_k^{γ⃗}(t) (𝒞 x̄(t) - y⃗(t - 1)) + Π_k(t) 𝒞_k (x_k(t) - x̂_k(t|t-1))`
`  + D_k^{γ⃗}(t) v⃗(t)`. -/
theorem innovK_succ_succ_decomp (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (m : ℕ)
    (hPiK : M.matBarPiK k hk (m + 2) = PiK (m + 2) * matDeltaK k hk R ι) (ω : Ω) :
    M.innovK k hk PiK (m + 2) ω =
      M.matDeltaDVecGammaK k hk (m + 2) ω *ᵥ
          (matC R ι *ᵥ augVec (M.state (m + 2) ω) - M.vecY (m + 1) ω) +
        PiK (m + 2) *ᵥ (matCk k R ι *ᵥ (M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω)) +
        M.matDVecGammaK k hk (m + 2) ω *ᵥ M.vecV (m + 2) ω := by
  have hyk : M.obsK k hk (m + 2) ω =
      M.matDVecGammaK k hk (m + 2) ω *ᵥ
          (matC R ι *ᵥ augVec (M.state (m + 2) ω) - M.vecY (m + 1) ω) +
        M.obsK k hk (m + 1) ω +
        M.matDVecGammaK k hk (m + 2) ω *ᵥ M.vecV (m + 2) ω := by
    rw [M.obsK_succ_succ k hk m ω, M.vecZ_eq (m + 2) ω, M.matDVecOneSubGammaK_eq_sub k hk (m + 2) ω,
      Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_sub]
    change M.matDVecGammaK k hk (m + 2) ω *ᵥ (matC R ι *ᵥ augVec (M.state (m + 2) ω)) +
        M.matDVecGammaK k hk (m + 2) ω *ᵥ M.vecV (m + 2) ω +
        (M.obsK k hk (m + 1) ω - M.matDVecGammaK k hk (m + 2) ω *ᵥ M.vecY (m + 1) ω) =
      M.matDVecGammaK k hk (m + 2) ω *ᵥ (matC R ι *ᵥ augVec (M.state (m + 2) ω)) -
        M.matDVecGammaK k hk (m + 2) ω *ᵥ M.vecY (m + 1) ω +
        M.obsK k hk (m + 1) ω +
        M.matDVecGammaK k hk (m + 2) ω *ᵥ M.vecV (m + 2) ω
    abel
  have hsplit : M.matDVecGammaK k hk (m + 2) ω =
      M.matDeltaDVecGammaK k hk (m + 2) ω + M.matBarPiK k hk (m + 2) := by
    rw [M.matDeltaDVecGammaK_eq_sub k hk (m + 2) ω, sub_add_cancel]
  have hPiC : M.matBarPiK k hk (m + 2) *ᵥ (matC R ι *ᵥ augVec (M.state (m + 2) ω)) =
      PiK (m + 2) *ᵥ (matCk k R ι *ᵥ M.stateK k hk (m + 2) ω) := by
    rw [hPiK, Matrix.mulVec_mulVec, Matrix.mul_assoc, matDeltaK_mul_matC,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hPiY : M.matBarPiK k hk (m + 2) *ᵥ M.vecY (m + 1) ω =
      PiK (m + 2) *ᵥ M.obsK k hk (m + 1) ω := by
    rw [hPiK, ← Matrix.mulVec_mulVec]; rfl
  rw [M.innovK_succ_succ, hyk]
  nth_rw 1 [hsplit]
  rw [Matrix.add_mulVec, Matrix.mulVec_sub (M.matBarPiK k hk (m + 2)), hPiC, hPiY,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
    Matrix.mulVec_sub (PiK (m + 2))]
  abel

/-- First Hadamard term `matOmegaTerm1` equals the auto-pseudo-covariance of the centered dropout
term `Δ D_k^{γ⃗}(t) (𝒞 x̄(t) - y⃗(t - 1))` for all `t = m + 2 ≥ 2`. -/
theorem pseudoCorr_deltaD_signal_eq_matOmegaTerm1 (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (m : ℕ) :
    pseudoCorr P
      (fun ω ↦ M.matDeltaDVecGammaK k hk (m + 2) ω *ᵥ
        (matC R ι *ᵥ augVec (M.state (m + 2) ω) - M.vecY (m + 1) ω))
      (fun ω ↦ M.matDeltaDVecGammaK k hk (m + 2) ω *ᵥ
        (matC R ι *ᵥ augVec (M.state (m + 2) ω) - M.vecY (m + 1) ω)) =
    M.matOmegaTerm1 k hk (m + 2) := by
  let X : Ω → R × Fin 4 × ι → Tessarine :=
    fun ω ↦ matC R ι *ᵥ augVec (M.state (m + 2) ω) - M.vecY (m + 1) ω
  have hX_L2 : IsL2 P X := ((M.state_L2 (m + 2)).augVec.mulVec _).sub (M.vecY_L2 (m + 1))
  have hX_pm : M.IsPastMeasurable (m + 2) X :=
    ((M.isPastMeasurable_augState (m + 2) (m + 2)).mulVec _).sub
      (M.isPastMeasurable_vecY (Nat.lt_succ_self (m + 1)))
  have hhad := pseudoCorr_sandwich_hadamard
    (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ
    (g := fun ω p ↦ M.vecGammaReal (m + 2) ω p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ))
    (h := fun ω p ↦ M.vecGammaReal (m + 2) ω p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ))
    (fun p ↦
      ((M.measurable_vecGammaReal_apply (m + 2) p).sub measurable_const).aestronglyMeasurable)
    (fun p ↦
      ((M.measurable_vecGammaReal_apply (m + 2) p).sub measurable_const).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.gammaReal_sub_prob_ae_abs_le_one p.1 (m + 2) p.2.1 p.2.2⟩)
    (fun p ↦ ⟨1, M.gammaReal_sub_prob_ae_abs_le_one p.1 (m + 2) p.2.1 p.2.2⟩)
    hX_L2 hX_L2
    (fun p q ↦ M.indepFun_gamma_past_mul_star (m + 2)
      (fun g ↦ (g p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ)) *
        (g q - (M.prob q.1 (m + 2) q.2.1 q.2.2 : ℝ)))
      (((measurable_pi_apply p).sub measurable_const).mul
        ((measurable_pi_apply q).sub measurable_const))
      (matUpsilon R ι)ᴴ (matUpsilon R ι)ᴴ hX_pm hX_pm p q)
  have hcov : realCorr P
      (fun ω p ↦ M.vecGammaReal (m + 2) ω p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ))
      (fun ω p ↦ M.vecGammaReal (m + 2) ω p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ)) =
      realCov P (M.vecGammaReal (m + 2)) := by
    refine Matrix.ext fun p q ↦ ?_
    rw [realCorr_apply, realCov_apply]
    have hp : ∫ ω, M.vecGammaReal (m + 2) ω p ∂P = (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ) :=
      M.exp_gammaReal p.1 (m + 2) p.2.1 p.2.2
    have hq : ∫ ω, M.vecGammaReal (m + 2) ω q ∂P = (M.prob q.1 (m + 2) q.2.1 q.2.2 : ℝ) :=
      M.exp_gammaReal q.1 (m + 2) q.2.1 q.2.2
    rw [hp, hq]
  have hXX : (matUpsilon R ι)ᴴ * pseudoCorr P X X * (matUpsilon R ι)ᴴᴴ =
      M.matPsi1 (m + 2) - M.matPsi2 (m + 2) - (M.matPsi2 (m + 2))ᴴ + M.matPsi3 (m + 2) := by
    have hCX : IsL2 P (fun ω ↦ matC R ι *ᵥ augVec (M.state (m + 2) ω)) :=
      (M.state_L2 (m + 2)).augVec.mulVec _
    have hY := M.vecY_L2 (m + 1)
    have hE : pseudoCorr P X X =
        matC R ι * M.gammaBarX (m + 2) * (matC R ι)ᵀ -
        matC R ι * M.gammaBarXYPrev (m + 2) -
        (M.gammaBarXYPrev (m + 2))ᴴ * (matC R ι)ᵀ +
        M.gammaVecY (m + 1) := by
      have h1 : pseudoCorr P X X =
          (pseudoCorr P (fun ω ↦ matC R ι *ᵥ augVec (M.state (m + 2) ω))
              (fun ω ↦ matC R ι *ᵥ augVec (M.state (m + 2) ω)) -
            pseudoCorr P (fun ω ↦ matC R ι *ᵥ augVec (M.state (m + 2) ω)) (M.vecY (m + 1))) -
          (pseudoCorr P (M.vecY (m + 1))
              (fun ω ↦ matC R ι *ᵥ augVec (M.state (m + 2) ω)) -
            pseudoCorr P (M.vecY (m + 1)) (M.vecY (m + 1))) := by
        rw [pseudoCorr_sub_left hCX hY (hCX.sub hY), pseudoCorr_sub_right hCX hCX hY,
          pseudoCorr_sub_right hY hCX hY]
      rw [h1, pseudoCorr_mulVec_left (matC R ι) (M.state_L2 (m + 2)).augVec hCX,
        pseudoCorr_mulVec_right (matC R ι) (M.state_L2 (m + 2)).augVec (M.state_L2 (m + 2)).augVec,
        pseudoCorr_mulVec_left (matC R ι) (M.state_L2 (m + 2)).augVec hY,
        pseudoCorr_mulVec_right (matC R ι) hY (M.state_L2 (m + 2)).augVec,
        ← pseudoCorr_conjTranspose (M.state_L2 (m + 2)).augVec hY,
        matC_conjTranspose, ← Matrix.mul_assoc]
      change (matC R ι * M.gammaBarX (m + 2) * (matC R ι)ᵀ - matC R ι * M.gammaBarXYPrev (m + 2)) -
          ((M.gammaBarXYPrev (m + 2))ᴴ * (matC R ι)ᵀ - M.gammaVecY (m + 1)) = _
      abel
    have hPsi2H : (M.matPsi2 (m + 2))ᴴ =
        (matUpsilon R ι)ᴴ * (M.gammaBarXYPrev (m + 2))ᴴ * (matC R ι)ᵀ * matUpsilon R ι := by
      change ((matUpsilon R ι)ᴴ * matC R ι * M.gammaBarXYPrev (m + 2) * matUpsilon R ι)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, matC_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_conjTranspose, hE, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [hPsi2H]
    change (matUpsilon R ι)ᴴ * (matC R ι * M.gammaBarX (m + 2) * (matC R ι)ᵀ) * matUpsilon R ι -
        (matUpsilon R ι)ᴴ * (matC R ι * M.gammaBarXYPrev (m + 2)) * matUpsilon R ι -
        (matUpsilon R ι)ᴴ * ((M.gammaBarXYPrev (m + 2))ᴴ * (matC R ι)ᵀ) * matUpsilon R ι +
        (matUpsilon R ι)ᴴ * M.gammaVecY (m + 1) * matUpsilon R ι =
      (matUpsilon R ι)ᴴ * matC R ι * M.gammaBarX (m + 2) * (matC R ι)ᵀ * matUpsilon R ι -
        (matUpsilon R ι)ᴴ * matC R ι * M.gammaBarXYPrev (m + 2) * matUpsilon R ι -
        (matUpsilon R ι)ᴴ * (M.gammaBarXYPrev (m + 2))ᴴ * (matC R ι)ᵀ * matUpsilon R ι +
        (matUpsilon R ι)ᴴ * M.gammaVecY (m + 1) * matUpsilon R ι
    simp only [Matrix.mul_assoc]
  change pseudoCorr P
      (fun ω ↦ (matUpsilonK k hk R ι *
        Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecGammaReal (m + 2) ω p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ))) *
        (matUpsilon R ι)ᴴ) *ᵥ X ω)
      (fun ω ↦ (matUpsilonK k hk R ι *
        Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecGammaReal (m + 2) ω p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ))) *
        (matUpsilon R ι)ᴴ) *ᵥ X ω) = _
  rw [hhad, hcov, hXX]
  rfl

/-- Second Hadamard term `matOmegaTerm2` equals the auto-pseudo-covariance of the measurement noise
term `D_k^{γ⃗}(t) v⃗(t)` for all `t`. -/
theorem pseudoCorr_matDVecGammaK_vecV_eq_matOmegaTerm2 (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    pseudoCorr P
      (fun ω ↦ M.matDVecGammaK k hk t ω *ᵥ M.vecV t ω)
      (fun ω ↦ M.matDVecGammaK k hk t ω *ᵥ M.vecV t ω) =
    M.matOmegaTerm2 k hk t := by
  have hhad := pseudoCorr_sandwich_hadamard
    (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ
    (g := M.vecGammaReal t) (h := M.vecGammaReal t)
    (fun p ↦ (M.measurable_vecGammaReal_apply t p).aestronglyMeasurable)
    (fun p ↦ (M.measurable_vecGammaReal_apply t p).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩)
    (fun p ↦ ⟨1, M.gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩)
    (M.vecV_L2 t) (M.vecV_L2 t)
    (fun p q ↦ M.indepFun_gamma_past_mul_star t (fun g ↦ g p * g q)
      ((measurable_pi_apply p).mul (measurable_pi_apply q))
      (matUpsilon R ι)ᴴ (matUpsilon R ι)ᴴ
      (M.isPastMeasurable_vecV t t) (M.isPastMeasurable_vecV t t) p q)
  rw [Matrix.conjTranspose_conjTranspose] at hhad
  exact hhad

end RegularityAndDecomposition

section BoundaryUnificationAtProbOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- When all initial Bernoulli rates satisfy `p(1) = 1`, `Π̄^{γ⃗}(1) = I` and `Π_k(1) = I`, so
the unsplit `t = 1` and `t = 2` expressions (`H_k(1) = S_k(1) Π_k(1) Ω_k(1)⁻¹`, the Hadamard
expression for `Ω_k(1)`, and `Φ̄(1) Γ_{x̄ y⃗}(1, 1) + S⃗(1) Π̄^{γ⃗}(1)`) agree identically with the
exact boundary formulas. -/
theorem boundary_formulas_agree_when_prob_one (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (hp1 : ∀ r μ j, (M.prob r 1 μ j : ℝ) = 1)
    (hPiK1 : M.matBarPiK k hk 1 = PiK 1 * matDeltaK k hk R ι) :
    M.matBarPiFull 1 = 1 ∧
    PiK 1 = 1 ∧
    M.matHK k hk PiK 1 = M.matSK k hk 1 * PiK 1 * (M.matOmegaK k hk PiK 1)⁻¹ ∧
    M.matOmegaK k hk PiK 1 =
      M.matOmegaTerm1 k hk 1 + M.matOmegaTerm2 k hk 1 +
        PiK 1 * matCk k R ι * M.matPKPred k hk PiK 1 * (matCk k R ι)ᵀ * PiK 1 ∧
    M.gammaBarXYPrev 2 =
      barPhi (M.F 1) * M.gammaBarXY 1 + M.matVecS 1 * M.matBarPiFull 1 := by
  have hdiag1 : Matrix.diagonal
      (fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine (M.prob p.1 1 p.2.1 p.2.2 : ℝ)) = 1 := by
    refine Matrix.ext fun p q ↦ ?_
    by_cases h : p = q
    · subst h; simp [hp1, mkTessarine_def]
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]
  have hPiFull1 : M.matBarPiFull 1 = 1 := by
    change matUpsilon R ι * Matrix.diagonal _ * (matUpsilon R ι)ᴴ = 1
    rw [hdiag1, Matrix.mul_one, matUpsilon_mul_conjTranspose]
  have hDeltaMulT : matDeltaK k hk R ι * (matDeltaK k hk R ι)ᴴ = 1 := by
    have hH : (matDeltaK k hk R ι)ᴴ = (1 : Matrix R R Tessarine) ⊗ₖ (projBlock k hk ι)ᴴ := by
      change ((1 : Matrix R R Tessarine) ⊗ₖ projBlock k hk ι)ᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [hH, projBlock_conjTranspose]
    change ((1 : Matrix R R Tessarine) ⊗ₖ projBlock k hk ι) *
      ((1 : Matrix R R Tessarine) ⊗ₖ (projBlock k hk ι)ᵀ) = 1
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, projBlock_mul_transpose,
      Matrix.one_kronecker_one]
  have hPiK1_eq : PiK 1 = 1 := by
    have h1 := M.matBarPiK_eq_matDeltaK_mul k hk 1
    rw [hPiFull1, Matrix.mul_one, hPiK1] at h1
    have h2 := congrArg (· * (matDeltaK k hk R ι)ᴴ) h1
    simpa [Matrix.mul_assoc, hDeltaMulT] using h2
  have hTerm1_zero : M.matOmegaTerm1 k hk 1 = 0 := by
    have hcov0 : realCov P (M.vecGammaReal 1) = 0 := by
      refine Matrix.ext fun p q ↦ ?_
      rw [M.realCov_vecGammaReal 1 p q]
      split_ifs <;> simp [hp1]
    change matUpsilonK k hk R ι *
      ((realCov P (M.vecGammaReal 1)).map (algebraMap ℝ Tessarine) ⊙ _) *
      (matUpsilonK k hk R ι)ᴴ = 0
    rw [hcov0]
    have hmap0 : ((0 : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) ℝ).map
        (algebraMap ℝ Tessarine)) = 0 := by
      refine Matrix.ext fun p q ↦ ?_; simp [mkTessarine_def]
    rw [hmap0]
    have hhad0 : ∀ A : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine,
        (0 : Matrix _ _ Tessarine) ⊙ A = 0 := fun A ↦ by
      refine Matrix.ext fun p q ↦ ?_; simp [Matrix.hadamard_apply]
    rw [hhad0, Matrix.mul_zero, Matrix.zero_mul]
  have hTerm2_eq : M.matOmegaTerm2 k hk 1 = M.matRK k hk 1 := by
    have hcorr1 : (realCorr P (M.vecGammaReal 1) (M.vecGammaReal 1)).map
        (algebraMap ℝ Tessarine) = Matrix.of fun _ _ ↦ (1 : Tessarine) := by
      refine Matrix.ext fun p q ↦ ?_
      simp only [Matrix.map_apply, M.realCorr_vecGammaReal 1 p q, Matrix.of_apply]
      split_ifs <;> simp [hp1, mkTessarine_def]
    have hhad1 : ∀ A : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine,
        (Matrix.of fun _ _ ↦ (1 : Tessarine)) ⊙ A = A := fun A ↦ by
      refine Matrix.ext fun p q ↦ ?_; simp [Matrix.hadamard_apply]
    change matUpsilonK k hk R ι *
      ((realCorr P (M.vecGammaReal 1) (M.vecGammaReal 1)).map (algebraMap ℝ Tessarine) ⊙
        ((matUpsilon R ι)ᴴ * M.matVecR 1 * matUpsilon R ι)) *
      (matUpsilonK k hk R ι)ᴴ = _
    rw [hcorr1, hhad1, matUpsilonK_eq_matDeltaK_mul_matUpsilon, Matrix.conjTranspose_mul]
    have hmul : matDeltaK k hk R ι * matUpsilon R ι *
        ((matUpsilon R ι)ᴴ * M.matVecR 1 * matUpsilon R ι) *
        ((matUpsilon R ι)ᴴ * (matDeltaK k hk R ι)ᴴ) =
        matDeltaK k hk R ι * M.matVecR 1 * (matDeltaK k hk R ι)ᴴ := by
      calc
        matDeltaK k hk R ι * matUpsilon R ι *
            ((matUpsilon R ι)ᴴ * M.matVecR 1 * matUpsilon R ι) *
            ((matUpsilon R ι)ᴴ * (matDeltaK k hk R ι)ᴴ)
          = matDeltaK k hk R ι * (matUpsilon R ι * (matUpsilon R ι)ᴴ) * M.matVecR 1 *
              (matUpsilon R ι * (matUpsilon R ι)ᴴ) * (matDeltaK k hk R ι)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = matDeltaK k hk R ι * M.matVecR 1 * (matDeltaK k hk R ι)ᴴ := by
            rw [matUpsilon_mul_conjTranspose, Matrix.mul_one, Matrix.mul_one]
    rw [hmul]
    change matDeltaK k hk R ι * pseudoCorr P (M.vecV 1) (M.vecV 1) * (matDeltaK k hk R ι)ᴴ =
      pseudoCorr P (fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecV 1 ω)
        (fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecV 1 ω)
    rw [pseudoCorr_mulVec_left _ (M.vecV_L2 1) ((M.vecV_L2 1).mulVec _),
      pseudoCorr_mulVec_right _ (M.vecV_L2 1) (M.vecV_L2 1), Matrix.mul_assoc]
  refine ⟨hPiFull1, hPiK1_eq, ?_, ?_, ?_⟩
  · rw [matHK_one, hPiK1_eq, Matrix.mul_one]
  · rw [matOmegaK_one, hTerm1_zero, hTerm2_eq, hPiK1_eq, zero_add, Matrix.one_mul,
      Matrix.mul_one, add_comm]
    rfl
  · rw [M.gammaBarXYPrev_two, hPiFull1, Matrix.mul_one]

end BoundaryUnificationAtProbOne

end TessarinePacketDropoutModel

end Papers.arxiv_2410_14378
