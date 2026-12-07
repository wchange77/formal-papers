module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistribIndep
public import Papers.arxiv_2106_16078.MalsAlgorithm
public import Papers.arxiv_2106_16078.StateBounds

/-!
# Multi-Rollout Standing Assumptions (`asmp1`, `asmp:bounded_system`) and Trajectory Bridges

This module formalizes the standing multi-rollout statistical and boundedness hypotheses of
Section 3.2.2 (`\label{asmp1}`, Assumption 1) and Section 3.3 (`\label{asmp:bounded_system}`,
Assumption 2, and Proposition 5 deviation bounds) of Yu Xing, Benjamin Gravell, Xingkang He,
Karl Henrik Johansson, and Tyler Summers, *Identification of Linear Systems with Multiplicative
Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`), together with independence,
identical-distribution, and moment-expectation bridges used across Theorem 1 (`thm:consistency`),
Theorem 2 (`thm:hatAB_bounded`), and Theorem 3 (`thm:hatSigmaAB_bounded`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2106_16078.RolloutPrimIdx`, `Papers.arxiv_2106_16078.RolloutPrimSpace`,
  `Papers.arxiv_2106_16078.rolloutPrimFamily`, `Papers.arxiv_2106_16078.rolloutBundle`,
  `Papers.arxiv_2106_16078.multiRolloutState`.
* `Papers.arxiv_2106_16078.nominalMeanTraj`, `Papers.arxiv_2106_16078.nominalCrossW`,
  `Papers.arxiv_2106_16078.nominalCrossW'`, `Papers.arxiv_2106_16078.nominalRedSecTraj`,
  `Papers.arxiv_2106_16078.nominalDesignY`, `Papers.arxiv_2106_16078.nominalDesignZ`,
  `Papers.arxiv_2106_16078.nominalDesignC`, `Papers.arxiv_2106_16078.nominalDesignD`.
* `Papers.arxiv_2106_16078.Assumption1`, `Papers.arxiv_2106_16078.Assumption2`,
  `Papers.arxiv_2106_16078.DeviationBounds`.
* `Papers.arxiv_2106_16078.Assumption1.indepFun_noise_step`,
  `Papers.arxiv_2106_16078.Assumption1.indepFun_noiseAB`,
  `Papers.arxiv_2106_16078.Assumption1.indepFun_state_input`,
  `Papers.arxiv_2106_16078.Assumption1.expected_state`,
  `Papers.arxiv_2106_16078.Assumption1.expected_crossW`,
  `Papers.arxiv_2106_16078.Assumption1.expected_crossW'`,
  `Papers.arxiv_2106_16078.Assumption1.expected_reducedSecondMoment`,
  `Papers.arxiv_2106_16078.Assumption1.iIndepFun_of_state_input`,
  `Papers.arxiv_2106_16078.Assumption1.identDistrib_of_state_input`,
  `Papers.arxiv_2106_16078.Assumption2.defaultDeviationBounds`,
  `Papers.arxiv_2106_16078.DeviationBounds.lemma1_ae`.

## Source correspondence

* Section 3.2.2 (`arxiv.tex`, lines 616–623): Assumption 1.
* Section 3.3 (`arxiv.tex`, lines 661–808): Assumption 2, Proposition 5, and Lemma 1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2106_16078

/-! ### 1. Primitive Rollout Indexing and Nominal Moment Design Matrices -/

/-- Index type for all primitive random variables within a single rollout of horizon `ℓ`:
initial state `x₀` (`Sum.inl ()`), inputs `u_0, …, u_{ℓ-1}` (`Sum.inr (Sum.inl s)`), state noises
`\bar{A}_0, …, \bar{A}_ℓ` (`Sum.inr (Sum.inr (Sum.inl s))`), and input noises
`\bar{B}_0, …, \bar{B}_ℓ` (`Sum.inr (Sum.inr (Sum.inr s))`). -/
abbrev RolloutPrimIdx (ℓ : ℕ) : Type := Unit ⊕ Fin ℓ ⊕ Fin (ℓ + 1) ⊕ Fin (ℓ + 1)

/-- Fiber sample space of each primitive component within a rollout of state dimension `n` and
input dimension `m`. -/
@[expose] def RolloutPrimSpace (n m : ℕ) {ℓ : ℕ} : RolloutPrimIdx ℓ → Type
  | Sum.inl () => Fin n → ℝ
  | Sum.inr (Sum.inl _) => Fin m → ℝ
  | Sum.inr (Sum.inr (Sum.inl _)) => Matrix (Fin n) (Fin n) ℝ
  | Sum.inr (Sum.inr (Sum.inr _)) => Matrix (Fin n) (Fin m) ℝ

instance instMeasurableSpaceRolloutPrimSpace (n m ℓ : ℕ) (j : RolloutPrimIdx ℓ) :
    MeasurableSpace (RolloutPrimSpace n m j) := by
  cases j with
  | inl u => cases u; dsimp [RolloutPrimSpace]; infer_instance
  | inr r =>
    rcases r with s | s | s <;> (dsimp [RolloutPrimSpace]; infer_instance)

/-- Family of primitive random variables within rollout `k` up to horizon `ℓ`. -/
def rolloutPrimFamily {Ω ι : Type*} {n m : ℕ}
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (k : ι) : (j : RolloutPrimIdx ℓ) → Ω → RolloutPrimSpace n m j
  | Sum.inl (), ω => x₀ k ω
  | Sum.inr (Sum.inl s), ω => u k s.1 ω
  | Sum.inr (Sum.inr (Sum.inl s)), ω => Abar k s.1 ω
  | Sum.inr (Sum.inr (Sum.inr s)), ω => Bbar k s.1 ω

@[simp]
theorem rolloutPrimFamily_inl {Ω ι : Type*} {n m : ℕ}
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) (ℓ : ℕ) (k : ι) (ω : Ω) :
    rolloutPrimFamily x₀ u Abar Bbar ℓ k (Sum.inl ()) ω = x₀ k ω := by rfl

@[simp]
theorem rolloutPrimFamily_input {Ω ι : Type*} {n m : ℕ}
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) (ℓ : ℕ) (k : ι) (s : Fin ℓ) (ω : Ω) :
    rolloutPrimFamily x₀ u Abar Bbar ℓ k (Sum.inr (Sum.inl s)) ω = u k s.1 ω := by rfl

@[simp]
theorem rolloutPrimFamily_noiseA {Ω ι : Type*} {n m : ℕ}
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) (ℓ : ℕ) (k : ι) (s : Fin (ℓ + 1)) (ω : Ω) :
    rolloutPrimFamily x₀ u Abar Bbar ℓ k (Sum.inr (Sum.inr (Sum.inl s))) ω = Abar k s.1 ω := by rfl

@[simp]
theorem rolloutPrimFamily_noiseB {Ω ι : Type*} {n m : ℕ}
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) (ℓ : ℕ) (k : ι) (s : Fin (ℓ + 1)) (ω : Ω) :
    rolloutPrimFamily x₀ u Abar Bbar ℓ k (Sum.inr (Sum.inr (Sum.inr s))) ω = Bbar k s.1 ω := by rfl

/-- Bundled primitive random tuple of rollout `k` across horizon `ℓ`. -/
def rolloutBundle {Ω ι : Type*} {n m : ℕ}
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (k : ι) (ω : Ω) : (j : RolloutPrimIdx ℓ) → RolloutPrimSpace n m j :=
  fun j ↦ rolloutPrimFamily x₀ u Abar Bbar ℓ k j ω

theorem rolloutBundle_apply {Ω ι : Type*} {n m : ℕ}
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (ℓ : ℕ) (k : ι) (ω : Ω) (j : RolloutPrimIdx ℓ) :
    rolloutBundle x₀ u Abar Bbar ℓ k ω j = rolloutPrimFamily x₀ u Abar Bbar ℓ k j ω := by rfl

/-- State `x_t^{(k)}(ω)` of rollout `k` at step `t`. -/
abbrev multiRolloutState {Ω ι : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (k : ι) (t : ℕ) (ω : Ω) : Fin n → ℝ :=
  rolloutState A B (Abar k) (Bbar k) (x₀ k) (u k) t ω

/-- Population first-moment trajectory `μ_t` starting from `μ₀` under input means `ν`. -/
abbrev nominalMeanTraj {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ :=
  firstMomentTrajectory A B μ₀ ν

/-- Population cross-moment vector `W_t = vect(μ_t ν_tᵀ)`. -/
def nominalCrossW {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) : Fin m × Fin n → ℝ :=
  vect (outerMat (firstMomentTrajectory A B μ₀ ν t) (ν t))

theorem nominalCrossW_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) :
    nominalCrossW A B μ₀ ν t = vect (outerMat (firstMomentTrajectory A B μ₀ ν t) (ν t)) := by rfl

/-- Population transposed cross-moment vector `W_t' = vect(ν_t μ_tᵀ)`. -/
def nominalCrossW' {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) : Fin n × Fin m → ℝ :=
  vect (outerMat (ν t) (firstMomentTrajectory A B μ₀ ν t))

theorem nominalCrossW'_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) :
    nominalCrossW' A B μ₀ ν t = vect (outerMat (ν t) (firstMomentTrajectory A B μ₀ ν t)) := by rfl

/-- Population reduced second-moment trajectory `\tilde{X}_t` starting from `P_1 vect(X₀)`. -/
def nominalRedSecTraj {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) : ℕ → LowerTriIdx n → ℝ :=
  reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
    (P1 n *ᵥ vect X₀) (inputReducedSecondMoment ν Ubar)
    (nominalCrossW A B μ₀ ν) (nominalCrossW' A B μ₀ ν)

theorem nominalRedSecTraj_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar =
      reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
        (P1 n *ᵥ vect X₀) (inputReducedSecondMoment ν Ubar)
        (nominalCrossW A B μ₀ ν) (nominalCrossW' A B μ₀ ν) := by rfl

/-- Population Stage-1 target matrix `Y = [μ_ℓ, …, μ_1]`. -/
def nominalDesignY {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (ℓ : ℕ) : Matrix (Fin n) (Fin ℓ) ℝ :=
  designY (ℓ := ℓ) (firstMomentTrajectory A B μ₀ ν)

theorem nominalDesignY_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (ℓ : ℕ) :
    nominalDesignY A B μ₀ ν ℓ = designY (ℓ := ℓ) (firstMomentTrajectory A B μ₀ ν) := by rfl

/-- Population Stage-1 regressor matrix `Z = [μ_{ℓ-1} … μ_0; ν_{ℓ-1} … ν_0]`. -/
def nominalDesignZ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (ℓ : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ :=
  designZ (ℓ := ℓ) (firstMomentTrajectory A B μ₀ ν) ν

theorem nominalDesignZ_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (ℓ : ℕ) :
    nominalDesignZ A B μ₀ ν ℓ = designZ (ℓ := ℓ) (firstMomentTrajectory A B μ₀ ν) ν := by rfl

/-- Population Stage-2 target matrix `C = [C_ℓ, …, C_1]`. -/
def nominalDesignC {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) (ℓ : ℕ) :
    Matrix (LowerTriIdx n) (Fin ℓ) ℝ :=
  designC (ℓ := ℓ) A B (nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar)
    (inputReducedSecondMoment ν Ubar) (nominalCrossW A B μ₀ ν) (nominalCrossW' A B μ₀ ν)

theorem nominalDesignC_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) (ℓ : ℕ) :
    nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ =
      designC (ℓ := ℓ) A B (nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar)
        (inputReducedSecondMoment ν Ubar) (nominalCrossW A B μ₀ ν) (nominalCrossW' A B μ₀ ν) := by
  rfl

/-- Population Stage-2 regressor matrix `D = [\tilde{X}_{ℓ-1} … \tilde{X}_0; \tilde{U}_{ℓ-1} …]`. -/
def nominalDesignD {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) (ℓ : ℕ) :
    Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ :=
  designD (ℓ := ℓ) (nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar)
    (inputReducedSecondMoment ν Ubar)

theorem nominalDesignD_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) (ℓ : ℕ) :
    nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ =
      designD (ℓ := ℓ) (nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar)
        (inputReducedSecondMoment ν Ubar) := by rfl

theorem nominalDesignY_eq_fromCols_mul_nominalDesignZ {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (ℓ : ℕ) :
    nominalDesignY A B μ₀ ν ℓ = Matrix.fromCols A B * nominalDesignZ A B μ₀ ν ℓ := by
  rw [nominalDesignY_def, nominalDesignZ_def]
  exact designY_eq_fromCols_mul_designZ A B _ ν fun _ _ ↦ rfl

theorem nominalDesignC_eq_fromCols_mul_nominalDesignD {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) (ℓ : ℕ) :
    nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ =
      Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB') *
        nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ := by
  rw [nominalDesignC_def, nominalDesignD_def, nominalRedSecTraj_def]
  exact designC_eq_fromCols_mul_designD A B _ _ _ _ _ _ fun _ _ ↦ rfl

/-! ### 2. Assumption 1 (`asmp1`), Assumption 2 (`asmp:bounded_system`), and Deviation Bounds -/

/-- **Assumption 1 (`\label{asmp1}`, `arxiv.tex`, lines 616–623)**: standing multi-rollout
statistical and excitation conditions for a rollout family indexed by `ι` (`ι = ℕ` for asymptotic
consistency as `n_r → ∞`, or `ι = Fin nr` for finite-sample analysis). -/
structure Assumption1 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n m : ℕ} (ℓ : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) : Prop where
  horizon_le : (n * (n + 1) + m * (m + 1)) / 2 ≤ ℓ
  init_ident : ∀ k₁ k₂ : ι, IdentDistrib (x₀ k₁) (x₀ k₂) μ μ
  init_integrable : ∀ k : ι, Integrable (x₀ k) μ
  init_outer_integrable : ∀ k : ι, Integrable (fun ω ↦ vect (outerMat (x₀ k ω) (x₀ k ω))) μ
  init_mean : ∀ k : ι, (∫ ω, x₀ k ω ∂μ) = μ₀
  init_secondMoment : ∀ k : ι, (∫ ω, outerMat (x₀ k ω) (x₀ k ω) ∂μ) = X₀
  noiseA_ident : ∀ k₁ k₂ : ι, ∀ t₁ ≤ ℓ, ∀ t₂ ≤ ℓ, IdentDistrib (Abar k₁ t₁) (Abar k₂ t₂) μ μ
  noiseB_ident : ∀ k₁ k₂ : ι, ∀ t₁ ≤ ℓ, ∀ t₂ ≤ ℓ, IdentDistrib (Bbar k₁ t₁) (Bbar k₂ t₂) μ μ
  noiseA_integrable : ∀ k : ι, ∀ t ≤ ℓ, Integrable (Abar k t) μ
  noiseB_integrable : ∀ k : ι, ∀ t ≤ ℓ, Integrable (Bbar k t) μ
  noiseA_kron_integrable : ∀ k : ι, ∀ t ≤ ℓ, Integrable (fun ω ↦ Abar k t ω ⊗ₖ Abar k t ω) μ
  noiseB_kron_integrable : ∀ k : ι, ∀ t ≤ ℓ, Integrable (fun ω ↦ Bbar k t ω ⊗ₖ Bbar k t ω) μ
  noiseA_mean_zero : ∀ k : ι, ∀ t ≤ ℓ, (∫ ω, Abar k t ω ∂μ) = 0
  noiseB_mean_zero : ∀ k : ι, ∀ t ≤ ℓ, (∫ ω, Bbar k t ω ∂μ) = 0
  noiseA_secondMoment : ∀ k : ι, ∀ t ≤ ℓ, (∫ ω, Abar k t ω ⊗ₖ Abar k t ω ∂μ) = SigmaA'
  noiseB_secondMoment : ∀ k : ι, ∀ t ≤ ℓ, (∫ ω, Bbar k t ω ⊗ₖ Bbar k t ω ∂μ) = SigmaB'
  input_ident : ∀ t < ℓ, ∀ k₁ k₂ : ι, IdentDistrib (u k₁ t) (u k₂ t) μ μ
  input_integrable : ∀ k : ι, ∀ t < ℓ, Integrable (u k t) μ
  input_outer_integrable : ∀ k : ι, ∀ t < ℓ,
    Integrable (fun ω ↦ vect (outerMat (u k t ω) (u k t ω))) μ
  input_mean : ∀ k : ι, ∀ t < ℓ, (∫ ω, u k t ω ∂μ) = ν t
  input_secondMoment : ∀ k : ι, ∀ t < ℓ,
    (∫ ω, outerMat (u k t ω) (u k t ω) ∂μ) = Ubar t + outerMat (ν t) (ν t)
  rollouts_indep : iIndepFun (rolloutBundle x₀ u Abar Bbar ℓ) μ
  within_rollout_indep : ∀ k : ι, iIndepFun (rolloutPrimFamily x₀ u Abar Bbar ℓ k) μ
  isUnit_ZZT : IsUnit (nominalDesignZ A B μ₀ ν ℓ * (nominalDesignZ A B μ₀ ν ℓ)ᵀ)
  isUnit_DDT : IsUnit (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ *
    (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)ᵀ)

/-- **Assumption 2 (`\label{asmp:bounded_system}`, `arxiv.tex`, lines 661–676)**: almost-sure
boundedness of initial states, inputs, and multiplicative noises across rollouts. -/
structure Assumption2 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n m : ℕ} (ℓ : ℕ)
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (cX cU cAbar cBbar : ℝ) : Prop where
  init_bdd : ∀ k : ι, ∀ᵐ ω ∂μ, eucNorm (x₀ k ω) ≤ cX
  input_bdd : ∀ k : ι, ∀ t < ℓ, ∀ᵐ ω ∂μ, eucNorm (u k t ω) ≤ cU
  noiseA_bdd : ∀ k : ι, ∀ t < ℓ, ∀ᵐ ω ∂μ, ‖Abar k t ω‖ ≤ cAbar
  noiseB_bdd : ∀ k : ι, ∀ t < ℓ, ∀ᵐ ω ∂μ, ‖Bbar k t ω‖ ≤ cBbar

/-- **Proposition 5 deviation bounds (`arxiv.tex`, lines 724–758)**: almost-sure deviation bounds
`(cμ, cDeltaX, cν, cSigmaA', cSigmaB')` derived from Assumption 2 (or given tighter values, e.g.
`cμ = 0` for deterministic `x₀`). -/
structure DeviationBounds {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n m : ℕ} (ℓ : ℕ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (x₀ : ι → Ω → Fin n → ℝ) (u : ι → ℕ → Ω → Fin m → ℝ)
    (Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ) : Prop where
  initStateDev_bdd : ∀ k : ι, ∀ᵐ ω ∂μ, eucNorm (x₀ k ω - ∫ ω', x₀ k ω' ∂μ) ≤ cμ
  initOuterDev_bdd : ∀ k : ι, ∀ᵐ ω ∂μ,
    eucNorm (Matrix.vec (outerMat (x₀ k ω) (x₀ k ω) -
      ∫ ω', outerMat (x₀ k ω') (x₀ k ω') ∂μ)) ≤ cDeltaX
  inputDev_bdd : ∀ k : ι, ∀ t < ℓ, ∀ᵐ ω ∂μ, eucNorm (u k t ω - ∫ ω', u k t ω' ∂μ) ≤ cν
  noiseAKronDev_bdd : ∀ k : ι, ∀ t < ℓ, ∀ᵐ ω ∂μ, ‖Abar k t ω ⊗ₖ Abar k t ω - SigmaA'‖ ≤ cSigmaA'
  noiseBKronDev_bdd : ∀ k : ι, ∀ t < ℓ, ∀ᵐ ω ∂μ, ‖Bbar k t ω ⊗ₖ Bbar k t ω - SigmaB'‖ ≤ cSigmaB'

/-! ### 3. Reindexing, Measurability, Independence, Identical Distribution, and Moment Bridges -/

section Bridges

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n m ℓ : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
  {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
  {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ}
  {ν : ℕ → Fin m → ℝ} {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ}
  {x₀ : ι → Ω → Fin n → ℝ} {u : ι → ℕ → Ω → Fin m → ℝ}
  {Abar : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Bbar : ι → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}

/-- Restrict `Assumption1` along any injective rollout-index map `f : ι' → ι` (e.g. `Fin nr → ℕ`).
-/
theorem Assumption1.precomp {ι' : Type*} {f : ι' → ι} (hf : Function.Injective f)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar) :
    Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar
      (fun k ↦ x₀ (f k)) (fun k ↦ u (f k)) (fun k ↦ Abar (f k)) (fun k ↦ Bbar (f k)) where
  horizon_le := h1.horizon_le
  init_ident k₁ k₂ := h1.init_ident (f k₁) (f k₂)
  init_integrable k := h1.init_integrable (f k)
  init_outer_integrable k := h1.init_outer_integrable (f k)
  init_mean k := h1.init_mean (f k)
  init_secondMoment k := h1.init_secondMoment (f k)
  noiseA_ident k₁ k₂ t₁ ht₁ t₂ ht₂ := h1.noiseA_ident (f k₁) (f k₂) t₁ ht₁ t₂ ht₂
  noiseB_ident k₁ k₂ t₁ ht₁ t₂ ht₂ := h1.noiseB_ident (f k₁) (f k₂) t₁ ht₁ t₂ ht₂
  noiseA_integrable k t ht := h1.noiseA_integrable (f k) t ht
  noiseB_integrable k t ht := h1.noiseB_integrable (f k) t ht
  noiseA_kron_integrable k t ht := h1.noiseA_kron_integrable (f k) t ht
  noiseB_kron_integrable k t ht := h1.noiseB_kron_integrable (f k) t ht
  noiseA_mean_zero k t ht := h1.noiseA_mean_zero (f k) t ht
  noiseB_mean_zero k t ht := h1.noiseB_mean_zero (f k) t ht
  noiseA_secondMoment k t ht := h1.noiseA_secondMoment (f k) t ht
  noiseB_secondMoment k t ht := h1.noiseB_secondMoment (f k) t ht
  input_ident t ht k₁ k₂ := h1.input_ident t ht (f k₁) (f k₂)
  input_integrable k t ht := h1.input_integrable (f k) t ht
  input_outer_integrable k t ht := h1.input_outer_integrable (f k) t ht
  input_mean k t ht := h1.input_mean (f k) t ht
  input_secondMoment k t ht := h1.input_secondMoment (f k) t ht
  rollouts_indep := by
    have hEq : rolloutBundle (fun k ↦ x₀ (f k)) (fun k ↦ u (f k))
        (fun k ↦ Abar (f k)) (fun k ↦ Bbar (f k)) ℓ =
        fun k ↦ rolloutBundle x₀ u Abar Bbar ℓ (f k) := by
      ext k ω j; cases j with
      | inl u0 => cases u0; rfl
      | inr r => rcases r with s | s | s <;> rfl
    rw [hEq]; exact h1.rollouts_indep.precomp hf
  within_rollout_indep k := by
    have hEq : rolloutPrimFamily (fun k ↦ x₀ (f k)) (fun k ↦ u (f k))
        (fun k ↦ Abar (f k)) (fun k ↦ Bbar (f k)) ℓ k =
        rolloutPrimFamily x₀ u Abar Bbar ℓ (f k) := by
      ext j ω; cases j with
      | inl u0 => cases u0; rfl
      | inr r => rcases r with s | s | s <;> rfl
    rw [hEq]; exact h1.within_rollout_indep (f k)
  isUnit_ZZT := h1.isUnit_ZZT
  isUnit_DDT := h1.isUnit_DDT

theorem Assumption2.precomp {ι' : Type*} {f : ι' → ι} {cX cU cAbar cBbar : ℝ}
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar) :
    Assumption2 μ ℓ (fun k ↦ x₀ (f k)) (fun k ↦ u (f k))
      (fun k ↦ Abar (f k)) (fun k ↦ Bbar (f k)) cX cU cAbar cBbar :=
  ⟨fun k ↦ h2.init_bdd (f k), fun k t ht ↦ h2.input_bdd (f k) t ht,
   fun k t ht ↦ h2.noiseA_bdd (f k) t ht, fun k t ht ↦ h2.noiseB_bdd (f k) t ht⟩

/-- Under `Assumption2`, Proposition 5 (`arxiv.tex`, lines 724–758) furnishes explicit almost-sure
deviation bounds `(2 * cX, 2 * cX ^ 2, 2 * cU, cAbar ^ 2 + ‖SigmaA'‖, cBbar ^ 2 + ‖SigmaB'‖)`. -/
theorem Assumption2.defaultDeviationBounds [IsProbabilityMeasure μ] {cX cU cAbar cBbar : ℝ}
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar) :
    DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar
      (2 * cX) (2 * cX ^ 2) (2 * cU) (cAbar ^ 2 + ‖SigmaA'‖) (cBbar ^ 2 + ‖SigmaB'‖) where
  initStateDev_bdd k := prop5_initStateDev_ae_le (h2.init_bdd k)
  initOuterDev_bdd k := prop5_initOuterDev_ae_le (h2.init_bdd k)
  inputDev_bdd k t ht := prop5_inputDev_ae_le (h2.input_bdd k t ht)
  noiseAKronDev_bdd k t ht := prop5_noiseKronDev_ae_le SigmaA' (h2.noiseA_bdd k t ht)
  noiseBKronDev_bdd k t ht := prop5_noiseKronDev_ae_le SigmaB' (h2.noiseB_bdd k t ht)

theorem Assumption1.aemeasurable_prim
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) (j : RolloutPrimIdx ℓ) :
    AEMeasurable (rolloutPrimFamily x₀ u Abar Bbar ℓ k j) μ := by
  cases j with
  | inl u0 => cases u0; exact (h1.init_integrable k).aemeasurable
  | inr r =>
    rcases r with s | s | s
    · exact (h1.input_integrable k s.1 s.isLt).aemeasurable
    · exact (h1.noiseA_integrable k s.1 (Nat.le_of_lt_succ s.isLt)).aemeasurable
    · exact (h1.noiseB_integrable k s.1 (Nat.le_of_lt_succ s.isLt)).aemeasurable

theorem Assumption1.aemeasurable_bundle
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar) (k : ι) :
    AEMeasurable (rolloutBundle x₀ u Abar Bbar ℓ k) μ :=
  aemeasurable_pi_iff.mpr (h1.aemeasurable_prim k)

theorem Assumption1.identDistrib_prim
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k₁ k₂ : ι) (j : RolloutPrimIdx ℓ) :
    IdentDistrib (rolloutPrimFamily x₀ u Abar Bbar ℓ k₁ j)
      (rolloutPrimFamily x₀ u Abar Bbar ℓ k₂ j) μ μ := by
  cases j with
  | inl u0 => cases u0; exact h1.init_ident k₁ k₂
  | inr r =>
    rcases r with s | s | s
    · exact h1.input_ident s.1 s.isLt k₁ k₂
    · exact h1.noiseA_ident k₁ k₂ s.1 (Nat.le_of_lt_succ s.isLt) s.1 (Nat.le_of_lt_succ s.isLt)
    · exact h1.noiseB_ident k₁ k₂ s.1 (Nat.le_of_lt_succ s.isLt) s.1 (Nat.le_of_lt_succ s.isLt)

theorem Assumption1.identDistrib_bundle
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k₁ k₂ : ι) :
    IdentDistrib (rolloutBundle x₀ u Abar Bbar ℓ k₁)
      (rolloutBundle x₀ u Abar Bbar ℓ k₂) μ μ :=
  ProbabilityTheory.IdentDistrib.pi (h1.identDistrib_prim k₁ k₂)
    (h1.within_rollout_indep k₁) (h1.within_rollout_indep k₂)

/-- Deterministic measurable extractor mapping a primitive rollout bundle to
`((x_0, …, x_ℓ), (u_0, …, u_{ℓ-1}))`. -/
def bundleToStateInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (ℓ : ℕ)
    (b : (j : RolloutPrimIdx ℓ) → RolloutPrimSpace n m j) :
    (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) :=
  (fun t : Fin (ℓ + 1) ↦ rolloutEval A B t.1
      (b (Sum.inl ()),
       fun s : Fin t.1 ↦
         b (Sum.inr (Sum.inl ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_of_lt_succ t.isLt)⟩)),
       fun s : Fin t.1 ↦ b (Sum.inr (Sum.inr (Sum.inl ⟨s.1, lt_trans s.isLt t.isLt⟩))),
       fun s : Fin t.1 ↦ b (Sum.inr (Sum.inr (Sum.inr ⟨s.1, lt_trans s.isLt t.isLt⟩)))),
   fun s : Fin ℓ ↦ b (Sum.inr (Sum.inl s)))

theorem measurable_bundleToStateInput (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (ℓ : ℕ) :
    Measurable (bundleToStateInput A B ℓ) := by
  refine (Measurable.of_eval fun t : Fin (ℓ + 1) ↦ ?_).prodMk
    (Measurable.of_eval fun s : Fin ℓ ↦
      measurable_pi_apply (Sum.inr (Sum.inl s) : RolloutPrimIdx ℓ))
  refine (measurable_rolloutEval A B t.1).comp <|
    (measurable_pi_apply (Sum.inl () : RolloutPrimIdx ℓ)).prodMk <|
    (Measurable.of_eval fun s : Fin t.1 ↦ measurable_pi_apply
      (Sum.inr (Sum.inl (⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_of_lt_succ t.isLt)⟩ : Fin ℓ)) :
        RolloutPrimIdx ℓ)).prodMk <|
    (Measurable.of_eval fun s : Fin t.1 ↦ measurable_pi_apply
      (Sum.inr (Sum.inr (Sum.inl (⟨s.1, lt_trans s.isLt t.isLt⟩ : Fin (ℓ + 1)))) :
        RolloutPrimIdx ℓ)).prodMk
    (Measurable.of_eval fun s : Fin t.1 ↦ measurable_pi_apply
      (Sum.inr (Sum.inr (Sum.inr (⟨s.1, lt_trans s.isLt t.isLt⟩ : Fin (ℓ + 1)))) :
        RolloutPrimIdx ℓ))

omit [MeasurableSpace Ω] in
theorem bundleToStateInput_rolloutBundle (k : ι) (ω : Ω) :
    bundleToStateInput A B ℓ (rolloutBundle x₀ u Abar Bbar ℓ k ω) =
      (fun t : Fin (ℓ + 1) ↦ multiRolloutState A B Abar Bbar x₀ u k t.1 ω,
       fun s : Fin ℓ ↦ u k s.1 ω) := by
  refine Prod.ext (funext fun t ↦ ?_) rfl
  exact (rolloutTrajectory_eq_rolloutEval A B (fun r ↦ Abar k r ω) (fun r ↦ Bbar k r ω)
    (x₀ k ω) (fun r ↦ u k r ω) t.1).symm

/-- Any measurable functional of a rollout's state-input trajectory
`((x_0, …, x_ℓ), (u_0, …, u_{ℓ-1}))` is mutually independent across rollouts `k : ι`. -/
theorem Assumption1.iIndepFun_of_state_input {E : ι → Type*} [∀ k, MeasurableSpace (E k)]
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (φ : (k : ι) → ((Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ)) → E k)
    (hφ : ∀ k, Measurable (φ k)) :
    iIndepFun (fun k ω ↦ φ k
      (fun t : Fin (ℓ + 1) ↦ multiRolloutState A B Abar Bbar x₀ u k t.1 ω,
       fun s : Fin ℓ ↦ u k s.1 ω)) μ := by
  have hcomp := h1.rollouts_indep.comp (fun k ↦ φ k ∘ bundleToStateInput A B ℓ)
    (fun k ↦ (hφ k).comp (measurable_bundleToStateInput A B ℓ))
  simpa only [Function.comp_def, bundleToStateInput_rolloutBundle] using hcomp

/-- Any measurable functional of a rollout's state-input trajectory is identically distributed
across rollouts `k₁, k₂ : ι`. -/
theorem Assumption1.identDistrib_of_state_input {E : Type*} [MeasurableSpace E]
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (φ : ((Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ)) → E) (hφ : Measurable φ)
    (k₁ k₂ : ι) :
    IdentDistrib
      (fun ω ↦ φ (fun t : Fin (ℓ + 1) ↦ multiRolloutState A B Abar Bbar x₀ u k₁ t.1 ω,
        fun s : Fin ℓ ↦ u k₁ s.1 ω))
      (fun ω ↦ φ (fun t : Fin (ℓ + 1) ↦ multiRolloutState A B Abar Bbar x₀ u k₂ t.1 ω,
        fun s : Fin ℓ ↦ u k₂ s.1 ω)) μ μ := by
  have hc := (h1.identDistrib_bundle k₁ k₂).comp (hφ.comp (measurable_bundleToStateInput A B ℓ))
  simpa only [Function.comp_def, bundleToStateInput_rolloutBundle] using hc

theorem Assumption1.indepFun_noiseAB
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) {t : ℕ} (ht : t ≤ ℓ) :
    IndepFun (Abar k t) (Bbar k t) μ := by
  let iA : RolloutPrimIdx ℓ := Sum.inr (Sum.inr (Sum.inl ⟨t, Nat.lt_succ_of_le ht⟩))
  let iB : RolloutPrimIdx ℓ := Sum.inr (Sum.inr (Sum.inr ⟨t, Nat.lt_succ_of_le ht⟩))
  exact (h1.within_rollout_indep k).indepFun (i := iA) (j := iB) (by simp [iA, iB])

theorem Assumption1.indepFun_noise_step
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) {t : ℕ} (ht : t < ℓ) :
    IndepFun (fun ω ↦ (Abar k t ω, Bbar k t ω))
      (fun ω ↦ (multiRolloutState A B Abar Bbar x₀ u k t ω, u k t ω)) μ := by
  classical
  let iA : RolloutPrimIdx ℓ := Sum.inr (Sum.inr (Sum.inl ⟨t, Nat.lt_succ_of_lt ht⟩))
  let iB : RolloutPrimIdx ℓ := Sum.inr (Sum.inr (Sum.inr ⟨t, Nat.lt_succ_of_lt ht⟩))
  let S : Finset (RolloutPrimIdx ℓ) := {iA, iB}
  let T : Finset (RolloutPrimIdx ℓ) := univ.filter fun j ↦ match j with
    | Sum.inl () => True
    | Sum.inr (Sum.inl s) => s.1 ≤ t
    | Sum.inr (Sum.inr (Sum.inl s)) => s.1 < t
    | Sum.inr (Sum.inr (Sum.inr s)) => s.1 < t
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j hjS hjT
    simp only [S, T, mem_insert, mem_singleton, mem_filter, mem_univ, true_and] at hjS hjT
    rcases hjS with rfl | rfl <;> exact lt_irrefl t hjT
  have hfin := (h1.within_rollout_indep k).indepFun_finset₀ S T hST (h1.aemeasurable_prim k)
  have hiA : iA ∈ S := by simp [S]
  have hiB : iB ∈ S := by simp [S]
  have hx0T : (Sum.inl () : RolloutPrimIdx ℓ) ∈ T := by simp [T]
  have hu_hist : ∀ s : Fin t,
      (Sum.inr (Sum.inl ⟨s.1, lt_trans s.isLt ht⟩) : RolloutPrimIdx ℓ) ∈ T :=
    fun s ↦ by simp [T, le_of_lt s.isLt]
  have hu_t : (Sum.inr (Sum.inl ⟨t, ht⟩) : RolloutPrimIdx ℓ) ∈ T := by simp [T]
  have hA_hist : ∀ s : Fin t,
      (Sum.inr (Sum.inr (Sum.inl ⟨s.1, lt_trans s.isLt (Nat.lt_succ_of_lt ht)⟩)) :
        RolloutPrimIdx ℓ) ∈ T := fun s ↦ by simp [T, s.isLt]
  have hB_hist : ∀ s : Fin t,
      (Sum.inr (Sum.inr (Sum.inr ⟨s.1, lt_trans s.isLt (Nat.lt_succ_of_lt ht)⟩)) :
        RolloutPrimIdx ℓ) ∈ T := fun s ↦ by simp [T, s.isLt]
  let φS : (∀ i : S, RolloutPrimSpace n m i.1) →
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
    fun f ↦ (f ⟨iA, hiA⟩, f ⟨iB, hiB⟩)
  let φT : (∀ i : T, RolloutPrimSpace n m i.1) →
      ((Fin n → ℝ) × (Fin t → Fin m → ℝ) ×
        (Fin t → Matrix (Fin n) (Fin n) ℝ) × (Fin t → Matrix (Fin n) (Fin m) ℝ)) ×
        (Fin m → ℝ) :=
    fun g ↦ ((g ⟨Sum.inl (), hx0T⟩,
      fun s ↦ g ⟨_, hu_hist s⟩,
      fun s ↦ g ⟨_, hA_hist s⟩,
      fun s ↦ g ⟨_, hB_hist s⟩),
      g ⟨_, hu_t⟩)
  have hφS : Measurable φS := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hφT : Measurable φT :=
    ((measurable_pi_apply _).prodMk <|
      (Measurable.of_eval fun s ↦ measurable_pi_apply _).prodMk <|
      (Measurable.of_eval fun s ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun s ↦ measurable_pi_apply _)).prodMk (measurable_pi_apply _)
  exact indepFun_noise_state_input_of_history A B (hfin.comp hφS hφT)

theorem Assumption1.indepFun_state_input
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) {t : ℕ} (ht : t < ℓ) :
    IndepFun (multiRolloutState A B Abar Bbar x₀ u k t) (u k t) μ := by
  classical
  let iu : RolloutPrimIdx ℓ := Sum.inr (Sum.inl ⟨t, ht⟩)
  let T : Finset (RolloutPrimIdx ℓ) := univ.filter fun j ↦ match j with
    | Sum.inl () => True
    | Sum.inr (Sum.inl s) => s.1 < t
    | Sum.inr (Sum.inr (Sum.inl s)) => s.1 < t
    | Sum.inr (Sum.inr (Sum.inr s)) => s.1 < t
  let S : Finset (RolloutPrimIdx ℓ) := {iu}
  have hTS : Disjoint T S := by
    rw [Finset.disjoint_right]
    intro j hjS hjT
    simp only [S, T, mem_singleton, mem_filter, mem_univ, true_and] at hjS hjT
    subst hjS; exact lt_irrefl t hjT
  have hfin := (h1.within_rollout_indep k).indepFun_finset₀ T S hTS (h1.aemeasurable_prim k)
  have hx0T : (Sum.inl () : RolloutPrimIdx ℓ) ∈ T := by simp [T]
  have hu_hist : ∀ s : Fin t,
      (Sum.inr (Sum.inl ⟨s.1, lt_trans s.isLt ht⟩) : RolloutPrimIdx ℓ) ∈ T :=
    fun s ↦ by simp [T, s.isLt]
  have hA_hist : ∀ s : Fin t,
      (Sum.inr (Sum.inr (Sum.inl ⟨s.1, lt_trans s.isLt (Nat.lt_succ_of_lt ht)⟩)) :
        RolloutPrimIdx ℓ) ∈ T := fun s ↦ by simp [T, s.isLt]
  have hB_hist : ∀ s : Fin t,
      (Sum.inr (Sum.inr (Sum.inr ⟨s.1, lt_trans s.isLt (Nat.lt_succ_of_lt ht)⟩)) :
        RolloutPrimIdx ℓ) ∈ T := fun s ↦ by simp [T, s.isLt]
  have hiu : iu ∈ S := by simp [S]
  let φT : (∀ i : T, RolloutPrimSpace n m i.1) →
      (Fin n → ℝ) × (Fin t → Fin m → ℝ) ×
        (Fin t → Matrix (Fin n) (Fin n) ℝ) × (Fin t → Matrix (Fin n) (Fin m) ℝ) :=
    fun g ↦ (g ⟨Sum.inl (), hx0T⟩,
      fun s ↦ g ⟨_, hu_hist s⟩,
      fun s ↦ g ⟨_, hA_hist s⟩,
      fun s ↦ g ⟨_, hB_hist s⟩)
  let φS : (∀ i : S, RolloutPrimSpace n m i.1) → (Fin m → ℝ) := fun f ↦ f ⟨iu, hiu⟩
  have hφS : Measurable φS := measurable_pi_apply (⟨iu, hiu⟩ : S)
  have hφT : Measurable φT :=
    (measurable_pi_apply _).prodMk <|
      (Measurable.of_eval fun s ↦ measurable_pi_apply _).prodMk <|
      (Measurable.of_eval fun s ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun s ↦ measurable_pi_apply _)
  exact indepFun_state_input_of_history A B (hfin.comp hφT hφS)

theorem Assumption1.integrable_state
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) {t : ℕ} (ht : t ≤ ℓ) :
    Integrable (multiRolloutState A B Abar Bbar x₀ u k t) μ :=
  integrable_rolloutTrajectory A B (h1.init_integrable k) (h1.input_integrable k)
    (fun s hs ↦ h1.noiseA_integrable k s hs.le) (fun s hs ↦ h1.noiseB_integrable k s hs.le)
    (fun _ hs ↦ (h1.indepFun_noise_step k hs).comp measurable_fst measurable_fst)
    (fun _ hs ↦ (h1.indepFun_noise_step k hs).comp measurable_snd measurable_snd) t ht

theorem Assumption1.expected_state
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) {t : ℕ} (ht : t ≤ ℓ) :
    (∫ ω, multiRolloutState A B Abar Bbar x₀ u k t ω ∂μ) = nominalMeanTraj A B μ₀ ν t := by
  have h := expected_rolloutTrajectory_eq A B (h1.init_integrable k) (h1.input_integrable k)
    (fun s hs ↦ h1.noiseA_integrable k s hs.le) (fun s hs ↦ h1.noiseB_integrable k s hs.le)
    (fun _ hs ↦ (h1.indepFun_noise_step k hs).comp measurable_fst measurable_fst)
    (fun _ hs ↦ (h1.indepFun_noise_step k hs).comp measurable_snd measurable_snd)
    (fun s hs ↦ h1.noiseA_mean_zero k s hs.le) (fun s hs ↦ h1.noiseB_mean_zero k s hs.le) t ht
  rw [h, h1.init_mean k, nominalMeanTraj, firstMomentTrajectory_eq_controlTrajectory,
    firstMomentTrajectory_eq_controlTrajectory]
  exact Matrix.controlTrajectory_congr fun s hs ↦ h1.input_mean k s (lt_of_lt_of_le hs ht)

theorem Assumption1.expected_crossW
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) {t : ℕ} (ht : t < ℓ) :
    (∫ ω, vect (outerMat (multiRolloutState A B Abar Bbar x₀ u k t ω) (u k t ω)) ∂μ) =
      nominalCrossW A B μ₀ ν t := by
  rw [(expected_crossOuter_eq (h1.indepFun_state_input k ht)
      (h1.integrable_state k ht.le) (h1.input_integrable k t ht)).1,
    h1.expected_state k ht.le, h1.input_mean k t ht, nominalCrossW_def]

theorem Assumption1.expected_crossW'
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) {t : ℕ} (ht : t < ℓ) :
    (∫ ω, vect (outerMat (u k t ω) (multiRolloutState A B Abar Bbar x₀ u k t ω)) ∂μ) =
      nominalCrossW' A B μ₀ ν t := by
  rw [(expected_crossOuter_eq (h1.indepFun_state_input k ht)
      (h1.integrable_state k ht.le) (h1.input_integrable k t ht)).2,
    h1.expected_state k ht.le, h1.input_mean k t ht, nominalCrossW'_def]

theorem Assumption1.expected_reducedSecondMoment
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (k : ι) {t : ℕ} (ht : t ≤ ℓ) :
    (∫ ω, P1 n *ᵥ vect (outerMat (multiRolloutState A B Abar Bbar x₀ u k t ω)
        (multiRolloutState A B Abar Bbar x₀ u k t ω)) ∂μ) =
      nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar t := by
  let L1 : (Fin n × Fin n → ℝ) →L[ℝ] (LowerTriIdx n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ P1 n *ᵥ v, map_add' := mulVec_add (P1 n),
        map_smul' := mulVec_smul (P1 n) }
  let L2 : (Fin m × Fin m → ℝ) →L[ℝ] (LowerTriIdx m → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ P2 m *ᵥ v, map_add' := mulVec_add (P2 m),
        map_smul' := mulVec_smul (P2 m) }
  have h := expected_reducedSecondMoment_eq A B SigmaA' SigmaB'
    (h1.init_integrable k) (h1.init_outer_integrable k)
    (h1.input_integrable k) (h1.input_outer_integrable k)
    (fun s hs ↦ h1.noiseA_integrable k s hs.le) (fun s hs ↦ h1.noiseB_integrable k s hs.le)
    (fun s hs ↦ h1.noiseA_kron_integrable k s hs.le)
    (fun s hs ↦ h1.noiseB_kron_integrable k s hs.le)
    (fun _ hs ↦ h1.indepFun_noise_step k hs)
    (fun _ hs ↦ h1.indepFun_noiseAB k hs.le)
    (fun _ hs ↦ h1.indepFun_state_input k hs)
    (fun s hs ↦ h1.noiseA_mean_zero k s hs.le) (fun s hs ↦ h1.noiseB_mean_zero k s hs.le)
    (fun s hs ↦ h1.noiseA_secondMoment k s hs.le) (fun s hs ↦ h1.noiseB_secondMoment k s hs.le)
    t ht
  have hx0_eq : (∫ ω, P1 n *ᵥ vect (outerMat (x₀ k ω) (x₀ k ω)) ∂μ) = P1 n *ᵥ vect X₀ := by
    change (∫ ω, L1 (Matrix.vec (outerMat (x₀ k ω) (x₀ k ω))) ∂μ) = P1 n *ᵥ Matrix.vec X₀
    rw [L1.integral_comp_comm (h1.init_outer_integrable k), ← vec_integral, h1.init_secondMoment k]
    rfl
  have hu_eq : ∀ s < ℓ,
      (∫ ω, P2 m *ᵥ vect (outerMat (u k s ω) (u k s ω)) ∂μ) =
        inputReducedSecondMoment ν Ubar s := fun s hs ↦ by
    change (∫ ω, L2 (Matrix.vec (outerMat (u k s ω) (u k s ω))) ∂μ) = _
    rw [L2.integral_comp_comm (h1.input_outer_integrable k s hs), ← vec_integral,
      h1.input_secondMoment k s hs, inputReducedSecondMoment_def]; rfl
  rw [h, hx0_eq, nominalRedSecTraj_def]
  have hcongr : ∀ r ≤ ℓ,
      reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
        (P1 n *ᵥ vect X₀)
        (fun s ↦ ∫ ω, P2 m *ᵥ vect (outerMat (u k s ω) (u k s ω)) ∂μ)
        (fun s ↦ ∫ ω, vect (outerMat (multiRolloutState A B Abar Bbar x₀ u k s ω) (u k s ω)) ∂μ)
        (fun s ↦ ∫ ω, vect (outerMat (u k s ω) (multiRolloutState A B Abar Bbar x₀ u k s ω)) ∂μ) r =
      reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
        (P1 n *ᵥ vect X₀) (inputReducedSecondMoment ν Ubar)
        (nominalCrossW A B μ₀ ν) (nominalCrossW' A B μ₀ ν) r := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr_lt : r < ℓ := Nat.lt_of_succ_le hr
      change reducedSecondMomentStep A B _ _ _ _ _ _ = reducedSecondMomentStep A B _ _ _ _ _ _
      dsimp only
      rw [ih hr_lt.le, hu_eq r hr_lt, h1.expected_crossW k hr_lt, h1.expected_crossW' k hr_lt]
  exact hcongr t ht

/-- Rollout-indexed wrapper for `lemma1_bounded_system` under `Assumption1`, `Assumption2`, and
`DeviationBounds`. -/
theorem DeviationBounds.lemma1_ae [IsProbabilityMeasure μ]
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar
      cμ cDeltaX cν cSigmaA' cSigmaB') (k : ι) :
    ∀ᵐ ω ∂μ,
      (∀ t ≤ ℓ,
        let xt := multiRolloutState A B Abar Bbar x₀ u k t ω
        let et := xt - nominalMeanTraj A B μ₀ ν t
        eucNorm xt ≤ constCM A B ℓ cX cU cAbar cBbar ∧
        eucNorm et ≤ constCN A B ℓ cX cU cAbar cBbar cμ cν ∧
        ‖outerMat xt xt‖ ≤ constCM A B ℓ cX cU cAbar cBbar ^ 2 ∧
        ‖outerMat et et‖ ≤ constCN A B ℓ cX cU cAbar cBbar cμ cν ^ 2 ∧
        eucNorm (Matrix.vec (outerMat xt xt -
          ∫ ω', outerMat (multiRolloutState A B Abar Bbar x₀ u k t ω')
            (multiRolloutState A B Abar Bbar x₀ u k t ω') ∂μ)) ≤
          constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB') ∧
      (∀ t < ℓ,
        eucNorm (Matrix.vec (outerMat (multiRolloutState A B Abar Bbar x₀ u k t ω) (u k t ω) -
          ∫ ω', outerMat (multiRolloutState A B Abar Bbar x₀ u k t ω') (u k t ω') ∂μ)) ≤
          constCW A B ℓ cX cU cAbar cBbar cμ cν) := by
  have hb := lemma1_bounded_system A B SigmaA' SigmaB'
    (h1.init_integrable k).aemeasurable
    (fun s hs ↦ (h1.input_integrable k s hs).aemeasurable)
    (fun s hs ↦ (h1.noiseA_integrable k s hs.le).aemeasurable)
    (fun s hs ↦ (h1.noiseB_integrable k s hs.le).aemeasurable)
    (h2.init_bdd k) (hdev.initStateDev_bdd k) (hdev.initOuterDev_bdd k)
    (h2.input_bdd k) (hdev.inputDev_bdd k)
    (h2.noiseA_bdd k) (h2.noiseB_bdd k)
    (hdev.noiseAKronDev_bdd k) (hdev.noiseBKronDev_bdd k)
    (fun _ hs ↦ h1.indepFun_noise_step k hs)
    (fun _ hs ↦ h1.indepFun_noiseAB k hs.le)
    (fun _ hs ↦ h1.indepFun_state_input k hs)
    (fun s hs ↦ h1.noiseA_mean_zero k s hs.le) (fun s hs ↦ h1.noiseB_mean_zero k s hs.le)
    (fun s hs ↦ h1.noiseA_secondMoment k s hs.le) (fun s hs ↦ h1.noiseB_secondMoment k s hs.le)
  filter_upwards [hb] with ω hω
  refine ⟨fun t ht ↦ ?_, hω.2⟩
  have hmean := h1.expected_state k ht
  simpa only [hmean] using hω.1 t ht

end Bridges

end Papers.arxiv_2106_16078
