module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengying Zhu, Jinchi Chen, Weiguo Gao,
   "Blind super-resolution of point sources via fast iterative hard thresholding",
   arXiv:2109.11414 (v3), https://arxiv.org/abs/2109.11414. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11414.HankelLift

import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-!
# Deterministic Linear Convergence of Vectorized Hankel Lifted FIHT

This module formalizes Algorithm 1 (VHL-FIHT), the orthogonal projector perturbation bounds on
fixed-rank matrix tangent spaces, the perturbed tangent-space sensing bounds, and the deterministic
linear convergence theorem for `arXiv:2109.11414v3`:

1. **VHL-FIHT algorithm (`vhlFihtInitZ`, `vhlFihtStepZWithStep`, `vhlFihtIterZWithStep`,
   `vhlFihtStepZ`, `vhlFihtIterZ`, `vhlFihtIterX`)**:
   spectral initialization `Z^0 = 𝒯_r(ℋ(𝒜^*(y)))` and `X^0 = ℋ†(Z^0)`, tangent-space projected
   gradient and hard-thresholding updates
   `Z^{t+1} = 𝒯_r(𝒫_{T(Z^t)}(ℋ(X^t - α 𝒜^*(𝒜(X^t) - y))))` for arbitrary step size `α : ℝ`
   (`vhlFihtStepZWithStep`, `vhlFihtIterZWithStep`, `vhlFihtIterXWithStep`) together with their
   `α = 1` specializations (`vhlFihtStepZ`, `vhlFihtIterZ`, `vhlFihtIterX`), rank bounds `≤ r`, and
   the exact noiseless lifted step identity in terms of the normalized Hankel lift `𝒢 = ℋ 𝒟⁻¹` and
   `𝒢^* = 𝒟⁻¹ ℋ^*`.
2. **Orthogonal projector and tangent-space perturbation**:
   equal-rank spectral projector bounds
   `‖colProj L - colProj X‖ ≤ ‖L - X‖ / X.minPosSingularValue` and
   `‖rowProj L - rowProj X‖ ≤ ‖L - X‖ / X.minPosSingularValue` via `Submodule.projectionGap` and
   Moore--Penrose factorization, together with the Frobenius tangent-projector perturbation bound
   `matrixFrobNorm (lowRankTangentProj L H - lowRankTangentProj X H) ≤
   (2 * matrixFrobNorm (L - X) / X.minPosSingularValue) * matrixFrobNorm H`.
3. **Perturbed tangent-space sensing bounds and deterministic linear convergence**:
   tangent-restricted sensing deviation operator `tangentSensingDeviation`, Weyl rank preservation
   `Zt.rank = r` in the local basin, perturbed one-sided sensing bound `≤ 3 √(1 + ε) ‖H‖_F`,
   perturbed local RIP bound `≤ 2 ε ‖H‖_F`, one-step contraction with factor `(37 / 8) * ε` (and
   `1 / 2` for `ε ≤ 4 / 37`), and full inductive linear convergence
   `vhlFiht_deterministic_convergence` in both the lifted and signal Frobenius norms.

## Main declarations

- `Papers.arxiv_2109_11414.vhlFihtInitZ`, `Papers.arxiv_2109_11414.vhlFihtInitX`,
  `Papers.arxiv_2109_11414.vhlFihtStepZWithStep`, `Papers.arxiv_2109_11414.vhlFihtStepXWithStep`,
  `Papers.arxiv_2109_11414.vhlFihtIterZWithStep`, `Papers.arxiv_2109_11414.vhlFihtIterXWithStep`,
  `Papers.arxiv_2109_11414.vhlFihtStepZ`, `Papers.arxiv_2109_11414.vhlFihtStepX`,
  `Papers.arxiv_2109_11414.vhlFihtIterZ`, `Papers.arxiv_2109_11414.vhlFihtIterX`,
  `Papers.arxiv_2109_11414.rank_vhlFihtInitZ_le`,
  `Papers.arxiv_2109_11414.rank_vhlFihtStepZWithStep_le`,
  `Papers.arxiv_2109_11414.rank_vhlFihtIterZWithStep_le`,
  `Papers.arxiv_2109_11414.rank_vhlFihtStepZ_le`,
  `Papers.arxiv_2109_11414.rank_vhlFihtIterZ_le`,
  `Papers.arxiv_2109_11414.vhlFihtStepZ_noiseless_eq`.
- `Papers.arxiv_2109_11414.l2_opNorm_colProj_sub_le`,
  `Papers.arxiv_2109_11414.l2_opNorm_rowProj_sub_le`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_lowRankTangentProj_sub_le`.
- `Papers.arxiv_2109_11414.tangentSensingDeviation`,
  `Papers.arxiv_2109_11414.rank_eq_of_matrixFrobNorm_sub_le`,
  `Papers.arxiv_2109_11414.norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_le`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_tangentSensingDeviation_le`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_vhlFihtStepZ_sub_le`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_vhlFihtStepZ_sub_le_half`,
  `Papers.arxiv_2109_11414.vhlFiht_deterministic_convergence`.

## Source correspondence

- `main.tex` (`arXiv:2109.11414v3`):
  - Section 2, Algorithm 1: `vhlFihtInitZ`, `vhlFihtInitX`, `vhlFihtStepZWithStep`,
    `vhlFihtStepXWithStep`, `vhlFihtIterZWithStep`, `vhlFihtIterXWithStep`, and their `α = 1`
    specializations `vhlFihtStepZ`, `vhlFihtStepX`, `vhlFihtIterZ`, `vhlFihtIterX`, together with
    `vhlFihtStepZ_noiseless_eq`.
  - Section 5, Lemma 5.3: `tangentSensingDeviation`,
    `norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_le`, and
    `matrixFrobNorm_tangentSensingDeviation_le`.
  - Section 5, deterministic contraction step of Theorem 3.1:
    `matrixFrobNorm_vhlFihtStepZ_sub_le`, `matrixFrobNorm_vhlFihtStepZ_sub_le_half`, and
    `vhlFiht_deterministic_convergence` (tracking the exact factor `√((1 + ε)(μ₀ * s))` in the
    normal-component sensing estimate, yielding `(37 / 8) * ε ≤ 1 / 2` for `ε ≤ 4 / 37`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2109_11414

section FrobeniusInnerHelper

open scoped Matrix.Norms.Frobenius

private lemma re_trace_conjTranspose_mul_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    RCLike.re (Aᴴ * B).trace ≤ Matrix.matrixFrobNorm A * Matrix.matrixFrobNorm B := by
  calc RCLike.re (Aᴴ * B).trace
      ≤ ‖(Aᴴ * B).trace‖ := RCLike.re_le_norm _
    _ = ‖⟪A, B⟫_ℂ‖ := by rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    _ ≤ ‖A‖ * ‖B‖ := norm_inner_le_norm A B
    _ = Matrix.matrixFrobNorm A * Matrix.matrixFrobNorm B := by
        rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm]

end FrobeniusInnerHelper

open scoped Matrix.Norms.L2Operator

/-! ### 1. VHL-FIHT Algorithm (Algorithm 1) -/

section Algorithm

/-- Spectral initialization `Z^0 = 𝒯_r(ℋ(𝒜^*(y)))` of VHL-FIHT in the lifted block-Hankel
domain. -/
@[expose, nolint defsWithUnderscore] def vhlFihtInitZ (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  Matrix.bestRankApprox r (hankelLift s n n₁ n₂ hn (sensingAdjoint B y))

/-- Definitional expansion of `vhlFihtInitZ`. -/
theorem vhlFihtInitZ_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) :
    vhlFihtInitZ s n n₁ n₂ hn B y r =
      Matrix.bestRankApprox r (hankelLift s n n₁ n₂ hn (sensingAdjoint B y)) := rfl

/-- Spectral initialization `X^0 = ℋ†(Z^0) = ℋ†(𝒯_r(ℋ(𝒜^*(y))))` of VHL-FIHT in the signal
domain. -/
@[expose, nolint defsWithUnderscore] def vhlFihtInitX (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) :
    Matrix (Fin s) (Fin n) ℂ :=
  hankelPseudoinv s n n₁ n₂ hn (vhlFihtInitZ s n n₁ n₂ hn B y r)

/-- Definitional expansion of `vhlFihtInitX`. -/
theorem vhlFihtInitX_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) :
    vhlFihtInitX s n n₁ n₂ hn B y r =
      hankelPseudoinv s n n₁ n₂ hn (vhlFihtInitZ s n n₁ n₂ hn B y r) := rfl

/-- One VHL-FIHT step `Z ↦ 𝒯_r(𝒫_{T(Z)}(ℋ(ℋ†(Z) - α 𝒜^*(𝒜(ℋ†(Z)) - y))))` with general step
size `α : ℝ` in the lifted block-Hankel domain (Algorithm 1). -/
@[expose, nolint defsWithUnderscore]
def vhlFihtStepZWithStep (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  Matrix.bestRankApprox r
    (Matrix.lowRankTangentProj Z
      (hankelLift s n n₁ n₂ hn
        (hankelPseudoinv s n n₁ n₂ hn Z -
          (α : ℂ) • sensingAdjoint B (sensingOp B (hankelPseudoinv s n n₁ n₂ hn Z) - y))))

/-- Definitional expansion of `vhlFihtStepZWithStep`. -/
theorem vhlFihtStepZWithStep_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    vhlFihtStepZWithStep s n n₁ n₂ hn B y r α Z =
      Matrix.bestRankApprox r
        (Matrix.lowRankTangentProj Z
          (hankelLift s n n₁ n₂ hn
            (hankelPseudoinv s n n₁ n₂ hn Z -
              (α : ℂ) •
                sensingAdjoint B (sensingOp B (hankelPseudoinv s n n₁ n₂ hn Z) - y)))) := rfl

/-- One VHL-FIHT step `X^{t+1} = ℋ†(Z^{t+1})` with general step size `α : ℝ` in the signal
domain (Algorithm 1). -/
@[expose, nolint defsWithUnderscore]
def vhlFihtStepXWithStep (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  hankelPseudoinv s n n₁ n₂ hn (vhlFihtStepZWithStep s n n₁ n₂ hn B y r α Z)

/-- Definitional expansion of `vhlFihtStepXWithStep`. -/
theorem vhlFihtStepXWithStep_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    vhlFihtStepXWithStep s n n₁ n₂ hn B y r α Z =
      hankelPseudoinv s n n₁ n₂ hn (vhlFihtStepZWithStep s n n₁ n₂ hn B y r α Z) := rfl

/-- Lifted VHL-FIHT iterate sequence `t ↦ Z^t` with step size `α : ℝ` (Algorithm 1). -/
@[expose, nolint defsWithUnderscore]
def vhlFihtIterZWithStep (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ) :
    ℕ → Matrix (Fin (s * n₁)) (Fin n₂) ℂ
  | 0 => vhlFihtInitZ s n n₁ n₂ hn B y r
  | t + 1 => vhlFihtStepZWithStep s n n₁ n₂ hn B y r α (vhlFihtIterZWithStep s n n₁ n₂ hn B y r α t)

/-- Base-case unfolding `vhlFihtIterZWithStep ... 0 = vhlFihtInitZ ...`. -/
@[simp] theorem vhlFihtIterZWithStep_zero (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ) :
    vhlFihtIterZWithStep s n n₁ n₂ hn B y r α 0 = vhlFihtInitZ s n n₁ n₂ hn B y r := rfl

/-- Step unfolding `vhlFihtIterZWithStep ... (t + 1)`. -/
@[simp] theorem vhlFihtIterZWithStep_succ (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (t : ℕ) :
    vhlFihtIterZWithStep s n n₁ n₂ hn B y r α (t + 1) =
      vhlFihtStepZWithStep s n n₁ n₂ hn B y r α (vhlFihtIterZWithStep s n n₁ n₂ hn B y r α t) :=
  rfl

/-- Definitional pointwise unfolding of `vhlFihtIterZWithStep`. -/
theorem vhlFihtIterZWithStep_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (t : ℕ) :
    vhlFihtIterZWithStep s n n₁ n₂ hn B y r α t =
      match t with
      | 0 => vhlFihtInitZ s n n₁ n₂ hn B y r
      | t + 1 =>
          vhlFihtStepZWithStep s n n₁ n₂ hn B y r α
            (vhlFihtIterZWithStep s n n₁ n₂ hn B y r α t) := by
  cases t <;> rfl

/-- Signal-domain VHL-FIHT iterate sequence `t ↦ X^t = ℋ†(Z^t)` with step size `α : ℝ`
(Algorithm 1). -/
@[expose, nolint defsWithUnderscore]
def vhlFihtIterXWithStep (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (t : ℕ) : Matrix (Fin s) (Fin n) ℂ :=
  hankelPseudoinv s n n₁ n₂ hn (vhlFihtIterZWithStep s n n₁ n₂ hn B y r α t)

/-- Definitional expansion of `vhlFihtIterXWithStep`. -/
theorem vhlFihtIterXWithStep_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (t : ℕ) :
    vhlFihtIterXWithStep s n n₁ n₂ hn B y r α t =
      hankelPseudoinv s n n₁ n₂ hn (vhlFihtIterZWithStep s n n₁ n₂ hn B y r α t) := rfl

/-- Base-case unfolding `vhlFihtIterXWithStep ... 0 = vhlFihtInitX ...`. -/
@[simp] theorem vhlFihtIterXWithStep_zero (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ) :
    vhlFihtIterXWithStep s n n₁ n₂ hn B y r α 0 = vhlFihtInitX s n n₁ n₂ hn B y r := rfl

/-- Step unfolding `vhlFihtIterXWithStep ... (t + 1)`. -/
@[simp] theorem vhlFihtIterXWithStep_succ (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (t : ℕ) :
    vhlFihtIterXWithStep s n n₁ n₂ hn B y r α (t + 1) =
      vhlFihtStepXWithStep s n n₁ n₂ hn B y r α (vhlFihtIterZWithStep s n n₁ n₂ hn B y r α t) :=
  rfl

/-- One VHL-FIHT step `Z ↦ 𝒯_r(𝒫_{T(Z)}(ℋ(ℋ†(Z) - 𝒜^*(𝒜(ℋ†(Z)) - y))))` at step size
`α = 1` in the lifted block-Hankel domain (as used in Theorem 3.1). -/
@[expose, nolint defsWithUnderscore] def vhlFihtStepZ (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  Matrix.bestRankApprox r
    (Matrix.lowRankTangentProj Z
      (hankelLift s n n₁ n₂ hn
        (hankelPseudoinv s n n₁ n₂ hn Z -
          sensingAdjoint B (sensingOp B (hankelPseudoinv s n n₁ n₂ hn Z) - y))))

/-- Definitional expansion of `vhlFihtStepZ`. -/
theorem vhlFihtStepZ_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    vhlFihtStepZ s n n₁ n₂ hn B y r Z =
      Matrix.bestRankApprox r
        (Matrix.lowRankTangentProj Z
          (hankelLift s n n₁ n₂ hn
            (hankelPseudoinv s n n₁ n₂ hn Z -
              sensingAdjoint B (sensingOp B (hankelPseudoinv s n n₁ n₂ hn Z) - y)))) := rfl

/-- `vhlFihtStepZ` is the `α = 1` specialization of `vhlFihtStepZWithStep`. -/
theorem vhlFihtStepZ_eq_withStep_one (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    vhlFihtStepZ s n n₁ n₂ hn B y r Z = vhlFihtStepZWithStep s n n₁ n₂ hn B y r 1 Z := by
  simp [vhlFihtStepZ_def, vhlFihtStepZWithStep_def]

/-- One VHL-FIHT step `X^{t+1} = ℋ†(Z^{t+1})` at step size `α = 1` in the signal domain. -/
@[expose, nolint defsWithUnderscore] def vhlFihtStepX (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  hankelPseudoinv s n n₁ n₂ hn (vhlFihtStepZ s n n₁ n₂ hn B y r Z)

/-- Definitional expansion of `vhlFihtStepX`. -/
theorem vhlFihtStepX_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    vhlFihtStepX s n n₁ n₂ hn B y r Z =
      hankelPseudoinv s n n₁ n₂ hn (vhlFihtStepZ s n n₁ n₂ hn B y r Z) := rfl

/-- `vhlFihtStepX` is the `α = 1` specialization of `vhlFihtStepXWithStep`. -/
theorem vhlFihtStepX_eq_withStep_one (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    vhlFihtStepX s n n₁ n₂ hn B y r Z = vhlFihtStepXWithStep s n n₁ n₂ hn B y r 1 Z := by
  rw [vhlFihtStepX_def, vhlFihtStepXWithStep_def, vhlFihtStepZ_eq_withStep_one]

/-- Lifted VHL-FIHT iterate sequence `t ↦ Z^t` at step size `α = 1`. -/
@[expose, nolint defsWithUnderscore] def vhlFihtIterZ (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) :
    ℕ → Matrix (Fin (s * n₁)) (Fin n₂) ℂ
  | 0 => vhlFihtInitZ s n n₁ n₂ hn B y r
  | t + 1 => vhlFihtStepZ s n n₁ n₂ hn B y r (vhlFihtIterZ s n n₁ n₂ hn B y r t)

/-- Base-case unfolding `vhlFihtIterZ ... 0 = vhlFihtInitZ ...`. -/
@[simp] theorem vhlFihtIterZ_zero (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) :
    vhlFihtIterZ s n n₁ n₂ hn B y r 0 = vhlFihtInitZ s n n₁ n₂ hn B y r := rfl

/-- Step unfolding `vhlFihtIterZ ... (t + 1) = vhlFihtStepZ ... (vhlFihtIterZ ... t)`. -/
@[simp] theorem vhlFihtIterZ_succ (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (t : ℕ) :
    vhlFihtIterZ s n n₁ n₂ hn B y r (t + 1) =
      vhlFihtStepZ s n n₁ n₂ hn B y r (vhlFihtIterZ s n n₁ n₂ hn B y r t) := rfl

/-- Definitional pointwise unfolding of `vhlFihtIterZ`. -/
theorem vhlFihtIterZ_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (t : ℕ) :
    vhlFihtIterZ s n n₁ n₂ hn B y r t =
      match t with
      | 0 => vhlFihtInitZ s n n₁ n₂ hn B y r
      | t + 1 => vhlFihtStepZ s n n₁ n₂ hn B y r (vhlFihtIterZ s n n₁ n₂ hn B y r t) := by
  cases t <;> rfl

/-- `vhlFihtIterZ` is the `α = 1` specialization of `vhlFihtIterZWithStep`. -/
theorem vhlFihtIterZ_eq_withStep_one (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (t : ℕ) :
    vhlFihtIterZ s n n₁ n₂ hn B y r t = vhlFihtIterZWithStep s n n₁ n₂ hn B y r 1 t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [vhlFihtIterZ_succ, vhlFihtIterZWithStep_succ, vhlFihtStepZ_eq_withStep_one, ih]

/-- Signal-domain VHL-FIHT iterate sequence `t ↦ X^t = ℋ†(Z^t)` at step size `α = 1`. -/
@[expose, nolint defsWithUnderscore] def vhlFihtIterX (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (t : ℕ) :
    Matrix (Fin s) (Fin n) ℂ :=
  hankelPseudoinv s n n₁ n₂ hn (vhlFihtIterZ s n n₁ n₂ hn B y r t)

/-- Definitional expansion of `vhlFihtIterX`. -/
theorem vhlFihtIterX_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (t : ℕ) :
    vhlFihtIterX s n n₁ n₂ hn B y r t =
      hankelPseudoinv s n n₁ n₂ hn (vhlFihtIterZ s n n₁ n₂ hn B y r t) := rfl

/-- Base-case unfolding `vhlFihtIterX ... 0 = vhlFihtInitX ...`. -/
@[simp] theorem vhlFihtIterX_zero (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) :
    vhlFihtIterX s n n₁ n₂ hn B y r 0 = vhlFihtInitX s n n₁ n₂ hn B y r := rfl

/-- Step unfolding `vhlFihtIterX ... (t + 1) = vhlFihtStepX ... (vhlFihtIterZ ... t)`. -/
@[simp] theorem vhlFihtIterX_succ (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (t : ℕ) :
    vhlFihtIterX s n n₁ n₂ hn B y r (t + 1) =
      vhlFihtStepX s n n₁ n₂ hn B y r (vhlFihtIterZ s n n₁ n₂ hn B y r t) := rfl

/-- `vhlFihtIterX` is the `α = 1` specialization of `vhlFihtIterXWithStep`. -/
theorem vhlFihtIterX_eq_withStep_one (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (t : ℕ) :
    vhlFihtIterX s n n₁ n₂ hn B y r t = vhlFihtIterXWithStep s n n₁ n₂ hn B y r 1 t := by
  rw [vhlFihtIterX_def, vhlFihtIterXWithStep_def, vhlFihtIterZ_eq_withStep_one]

/-- The spectral initialization `vhlFihtInitZ` has matrix rank at most `r`. -/
theorem rank_vhlFihtInitZ_le (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) :
    (vhlFihtInitZ s n n₁ n₂ hn B y r).rank ≤ r := Matrix.rank_bestRankApprox_le r _

/-- Every general-step-size output `vhlFihtStepZWithStep` has matrix rank at most `r`. -/
theorem rank_vhlFihtStepZWithStep_le (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    (vhlFihtStepZWithStep s n n₁ n₂ hn B y r α Z).rank ≤ r := Matrix.rank_bestRankApprox_le r _

/-- Every general-step-size lifted iterate `vhlFihtIterZWithStep ... t` has matrix rank at most
`r`. -/
theorem rank_vhlFihtIterZWithStep_le (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (α : ℝ)
    (t : ℕ) :
    (vhlFihtIterZWithStep s n n₁ n₂ hn B y r α t).rank ≤ r := by
  cases t with
  | zero => exact rank_vhlFihtInitZ_le s n n₁ n₂ hn B y r
  | succ t => exact rank_vhlFihtStepZWithStep_le s n n₁ n₂ hn B y r α _

/-- Every step output `vhlFihtStepZ` has matrix rank at most `r`. -/
theorem rank_vhlFihtStepZ_le (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    (vhlFihtStepZ s n n₁ n₂ hn B y r Z).rank ≤ r :=
  Matrix.rank_bestRankApprox_le r _

/-- Every lifted iterate `vhlFihtIterZ ... t` has matrix rank at most `r`. -/
theorem rank_vhlFihtIterZ_le (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (y : EuclideanSpace ℂ (Fin n)) (r : ℕ) (t : ℕ) :
    (vhlFihtIterZ s n n₁ n₂ hn B y r t).rank ≤ r := by
  cases t with
  | zero => exact rank_vhlFihtInitZ_le s n n₁ n₂ hn B y r
  | succ t => exact rank_vhlFihtStepZ_le s n n₁ n₂ hn B y r _

/-- Exact noiseless lifted step identity for VHL-FIHT: when `y = 𝒜(X_true)`, `n₁, n₂ > 0`, and
`Z_true = ℋ(X_true)`, `vhlFihtStepZ` rewrites in terms of the normalized Hankel lift `𝒢 = ℋ 𝒟⁻¹`
and its adjoint `𝒢^* = 𝒟⁻¹ ℋ^*`. -/
theorem vhlFihtStepZ_noiseless_eq (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X_true : Matrix (Fin s) (Fin n) ℂ) (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ)
    (hZ : Z_true = hankelLift s n n₁ n₂ hn X_true) (r : ℕ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    vhlFihtStepZ s n n₁ n₂ hn B (sensingOp B X_true) r Z =
      Matrix.bestRankApprox r
        (Matrix.lowRankTangentProj Z
          (Z_true +
            (hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn (Z - Z_true)) -
              hankelNormLift s n n₁ n₂ hn
                (sensingAdjoint B
                  (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Z - Z_true))))))) := by
  subst hZ
  rw [vhlFihtStepZ_def]
  congr 2
  have hX : X_true = hankelPseudoinv s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X_true) :=
    (hankelPseudoinv_hankelLift s n n₁ n₂ hn hn₁ hn₂ X_true).symm
  have hdiff_pinv :
      hankelPseudoinv s n n₁ n₂ hn Z - X_true =
        hankelPseudoinv s n n₁ n₂ hn (Z - hankelLift s n n₁ n₂ hn X_true) := by
    conv_lhs => rw [hX]
    exact ((hankelPseudoinvLinearMap s n n₁ n₂ hn).map_sub Z _).symm
  have hlift_pinv :
      hankelLift s n n₁ n₂ hn (hankelPseudoinv s n n₁ n₂ hn Z) =
        hankelLift s n n₁ n₂ hn X_true +
          hankelNormLift s n n₁ n₂ hn
            (hankelNormAdjoint s n n₁ n₂ hn (Z - hankelLift s n n₁ n₂ hn X_true)) := by
    rw [hankelNormAdjoint_sub, hankelNormLift_sub, hankelNormLift_proj_hankelLift,
      add_sub_cancel, hankelNormLift_hankelNormAdjoint_eq]
  have hlift_sens :
      hankelLift s n n₁ n₂ hn
          (sensingAdjoint B (sensingOp B (hankelPseudoinv s n n₁ n₂ hn Z) -
            sensingOp B X_true)) =
        hankelNormLift s n n₁ n₂ hn
          (sensingAdjoint B
            (sensingOp B
              (hankelNormAdjoint s n n₁ n₂ hn (Z - hankelLift s n n₁ n₂ hn X_true)))) := by
    rw [← sensingOp_sub, hdiff_pinv,
      hankelLift_sensingAdjoint_sensingOp_hankelPseudoinv s n n₁ n₂ hn B]
  rw [hankelLift_sub, hlift_pinv, hlift_sens, add_sub_assoc]

end Algorithm

/-! ### 2. Orthogonal Projector and Tangent-Space Perturbation -/

section ProjectorPerturbation

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma norm_le_inv_minPosSingularValue_of_isMoorePenroseInverse {X : Matrix m n 𝕜}
    {B : Matrix n m 𝕜} (hMP : X.toEuclideanLin.IsMoorePenroseInverse B.toEuclideanLin) :
    ‖B‖ ≤ (X.minPosSingularValue)⁻¹ := by
  rcases eq_or_ne X 0 with rfl | hX0
  · have hB0 : B = 0 := Matrix.toEuclideanLin.injective <| by
      rw [map_zero] at hMP
      simpa only [map_zero] using (hMP.unique LinearMap.isMoorePenroseInverse_zero)
    simp only [hB0, norm_zero, Matrix.minPosSingularValue_zero, inv_zero, le_refl]
  have hσpos : 0 < X.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hX0
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσpos.le) fun y ↦ ?_
  have hap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B) y =
      B.toEuclideanLin y := rfl
  rw [hap]
  have hmem : B.toEuclideanLin y ∈ (LinearMap.ker X.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    calc ⟪u, B.toEuclideanLin y⟫_𝕜
        = ⟪u, (B.toEuclideanLin ∘ₗ X.toEuclideanLin) (B.toEuclideanLin y)⟫_𝕜 := by
          rw [LinearMap.comp_apply, hMP.apply_apply_apply' y]
      _ = ⟪(B.toEuclideanLin ∘ₗ X.toEuclideanLin) u, B.toEuclideanLin y⟫_𝕜 :=
          (hMP.isSymmetric_comp' u _).symm
      _ = 0 := by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero, inner_zero_left]
  have hcoerc := X.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hmem
  have hproj : X.toEuclideanLin (B.toEuclideanLin y) =
      (LinearMap.range X.toEuclideanLin).starProjection y := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
    rintro _ ⟨u, rfl⟩
    rw [inner_sub_left, ← LinearMap.comp_apply (f := X.toEuclideanLin),
      hMP.isSymmetric_comp y (X.toEuclideanLin u), LinearMap.comp_apply,
      hMP.apply_apply_apply u, sub_self]
  have hle_y : ‖X.toEuclideanLin (B.toEuclideanLin y)‖ ≤ ‖y‖ :=
    hproj ▸ (LinearMap.range X.toEuclideanLin).norm_starProjection_apply_le y
  exact (le_inv_mul_iff₀ hσpos).mpr (hcoerc.trans hle_y)

private lemma norm_moorePenroseInverse_matrix_le (X : Matrix m n 𝕜) :
    ‖Matrix.toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse‖ ≤
      (X.minPosSingularValue)⁻¹ :=
  norm_le_inv_minPosSingularValue_of_isMoorePenroseInverse
    (by simpa only [LinearEquiv.apply_symm_apply] using
      X.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse)

private lemma mul_moorePenroseInverse_matrix_eq_colProj (X : Matrix m n 𝕜) :
    X * Matrix.toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse = Matrix.colProj X := by
  let Xplus : Matrix n m 𝕜 := Matrix.toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun y ↦ ?_
  have hmul : (X * Xplus).toEuclideanLin = X.toEuclideanLin ∘ₗ Xplus.toEuclideanLin :=
    Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) X Xplus
  have hXplus : Xplus.toEuclideanLin = X.toEuclideanLin.moorePenroseInverse :=
    Matrix.toEuclideanLin.apply_symm_apply _
  rw [hmul, LinearMap.comp_apply, hXplus, Matrix.toEuclideanLin_colProj,
    ContinuousLinearMap.coe_coe]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
  rintro _ ⟨u, rfl⟩
  have hMP := X.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse
  rw [inner_sub_left, ← LinearMap.comp_apply (f := X.toEuclideanLin),
    hMP.isSymmetric_comp y (X.toEuclideanLin u), LinearMap.comp_apply,
    hMP.apply_apply_apply u, sub_self]

/-- Equal-rank column-space orthogonal projector perturbation bound:
when `L.rank = X.rank`,
`‖Matrix.colProj L - Matrix.colProj X‖ ≤ ‖L - X‖ / X.minPosSingularValue`. -/
theorem l2_opNorm_colProj_sub_le {L X : Matrix m n 𝕜} (h : L.rank = X.rank) :
    ‖Matrix.colProj L - Matrix.colProj X‖ ≤ ‖L - X‖ / X.minPosSingularValue := by
  let U : Submodule 𝕜 (EuclideanSpace 𝕜 m) := LinearMap.range X.toEuclideanLin
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 m) := LinearMap.range L.toEuclideanLin
  have hfin : Module.finrank 𝕜 U = Module.finrank 𝕜 V := by
    rw [← X.rank_eq_finrank_range_toEuclideanLin, ← L.rank_eq_finrank_range_toEuclideanLin, h]
  have hclm :
      Matrix.toEuclideanCLM (n := m) (𝕜 := 𝕜) ((1 - Matrix.colProj L) * Matrix.colProj X) =
        Vᗮ.starProjection ∘L U.starProjection := by
    rw [map_mul, map_sub, map_one, Matrix.toEuclideanCLM_colProj, Matrix.toEuclideanCLM_colProj,
      ContinuousLinearMap.one_def, ← Submodule.starProjection_orthogonal]
    rfl
  have hgap :
      ‖Matrix.colProj L - Matrix.colProj X‖ =
        ‖(1 - Matrix.colProj L) * Matrix.colProj X‖ := by
    rw [norm_sub_rev, ← Matrix.l2_opNorm_toEuclideanCLM, map_sub,
      Matrix.toEuclideanCLM_colProj, Matrix.toEuclideanCLM_colProj,
      ← Submodule.projectionGap_def U V,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U V hfin,
      Submodule.directedProjectionGap_def, ← hclm, Matrix.l2_opNorm_toEuclideanCLM]
  let Xplus : Matrix n m 𝕜 := Matrix.toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse
  have hfac :
      (1 - Matrix.colProj L) * Matrix.colProj X =
        (1 - Matrix.colProj L) * (X - L) * Xplus := by
    rw [← mul_moorePenroseInverse_matrix_eq_colProj X, ← Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_sub, Matrix.one_sub_colProj_mul_self, sub_zero]
  rw [hgap, hfac, div_eq_mul_inv]
  calc ‖(1 - Matrix.colProj L) * (X - L) * Xplus‖
      ≤ ‖(1 - Matrix.colProj L) * (X - L)‖ * ‖Xplus‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖1 - Matrix.colProj L‖ * ‖X - L‖) * ‖Xplus‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖L - X‖) * (X.minPosSingularValue)⁻¹ := by
        rw [norm_sub_rev X L]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (Matrix.norm_one_sub_colProj_le_one L) (norm_nonneg _))
          (norm_moorePenroseInverse_matrix_le X) (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖L - X‖ * (X.minPosSingularValue)⁻¹ := by ring

/-- Equal-rank row-space orthogonal projector perturbation bound:
when `L.rank = X.rank`,
`‖Matrix.rowProj L - Matrix.rowProj X‖ ≤ ‖L - X‖ / X.minPosSingularValue`. -/
theorem l2_opNorm_rowProj_sub_le {L X : Matrix m n 𝕜} (h : L.rank = X.rank) :
    ‖Matrix.rowProj L - Matrix.rowProj X‖ ≤ ‖L - X‖ / X.minPosSingularValue := by
  have hrank : Lᴴ.rank = Xᴴ.rank := by
    rw [Matrix.rank_conjTranspose, Matrix.rank_conjTranspose, h]
  have hmin : Xᴴ.minPosSingularValue = X.minPosSingularValue := by
    rw [Matrix.minPosSingularValue_def, Matrix.minPosSingularValue_def,
      Matrix.rank_conjTranspose, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.singularValues_adjoint]
  rw [Matrix.rowProj_def, Matrix.rowProj_def]
  refine (l2_opNorm_colProj_sub_le hrank).trans_eq ?_
  rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose, hmin]

/-- Equal-rank Frobenius tangent-space projector perturbation bound:
when `L.rank = X.rank`,
`matrixFrobNorm (lowRankTangentProj L H - lowRankTangentProj X H) ≤
(2 * matrixFrobNorm (L - X) / X.minPosSingularValue) * matrixFrobNorm H`. -/
theorem matrixFrobNorm_lowRankTangentProj_sub_le {L X : Matrix m n 𝕜} (h : L.rank = X.rank)
    (H : Matrix m n 𝕜) :
    Matrix.matrixFrobNorm (Matrix.lowRankTangentProj L H - Matrix.lowRankTangentProj X H) ≤
      (2 * Matrix.matrixFrobNorm (L - X) / X.minPosSingularValue) * Matrix.matrixFrobNorm H := by
  have hsplit :
      Matrix.lowRankTangentProj L H - Matrix.lowRankTangentProj X H =
        (Matrix.colProj L - Matrix.colProj X) * H * (1 - Matrix.rowProj X) +
          (1 - Matrix.colProj L) * H * (Matrix.rowProj L - Matrix.rowProj X) := by
    simp only [Matrix.lowRankTangentProj_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one]
    abel
  have hterm1 :
      Matrix.matrixFrobNorm
          ((Matrix.colProj L - Matrix.colProj X) * H * (1 - Matrix.rowProj X)) ≤
        ‖Matrix.colProj L - Matrix.colProj X‖ * Matrix.matrixFrobNorm H := by
    calc Matrix.matrixFrobNorm
            ((Matrix.colProj L - Matrix.colProj X) * H * (1 - Matrix.rowProj X))
        ≤ Matrix.matrixFrobNorm ((Matrix.colProj L - Matrix.colProj X) * H) *
            ‖1 - Matrix.rowProj X‖ := Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm _ _
      _ ≤ (‖Matrix.colProj L - Matrix.colProj X‖ * Matrix.matrixFrobNorm H) * 1 :=
          mul_le_mul (Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul _ _)
            (Matrix.norm_one_sub_rowProj_le_one X) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg _))
      _ = ‖Matrix.colProj L - Matrix.colProj X‖ * Matrix.matrixFrobNorm H := mul_one _
  have hterm2 :
      Matrix.matrixFrobNorm
          ((1 - Matrix.colProj L) * H * (Matrix.rowProj L - Matrix.rowProj X)) ≤
        ‖Matrix.rowProj L - Matrix.rowProj X‖ * Matrix.matrixFrobNorm H := by
    calc Matrix.matrixFrobNorm
            ((1 - Matrix.colProj L) * H * (Matrix.rowProj L - Matrix.rowProj X))
        ≤ Matrix.matrixFrobNorm ((1 - Matrix.colProj L) * H) *
            ‖Matrix.rowProj L - Matrix.rowProj X‖ := Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm _ _
      _ ≤ (‖1 - Matrix.colProj L‖ * Matrix.matrixFrobNorm H) *
            ‖Matrix.rowProj L - Matrix.rowProj X‖ :=
          mul_le_mul_of_nonneg_right (Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul _ _)
            (norm_nonneg _)
      _ ≤ (1 * Matrix.matrixFrobNorm H) * ‖Matrix.rowProj L - Matrix.rowProj X‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.norm_one_sub_colProj_le_one L)
              (Matrix.matrixFrobNorm_nonneg _)) (norm_nonneg _)
      _ = ‖Matrix.rowProj L - Matrix.rowProj X‖ * Matrix.matrixFrobNorm H := by ring
  have hσ_nonneg : 0 ≤ X.minPosSingularValue := by
    rw [Matrix.minPosSingularValue_def]
    exact X.toEuclideanLin.singularValues_nonneg (X.rank - 1)
  have hop_le :
      ‖Matrix.colProj L - Matrix.colProj X‖ + ‖Matrix.rowProj L - Matrix.rowProj X‖ ≤
        2 * Matrix.matrixFrobNorm (L - X) / X.minPosSingularValue := by
    calc ‖Matrix.colProj L - Matrix.colProj X‖ + ‖Matrix.rowProj L - Matrix.rowProj X‖
        ≤ ‖L - X‖ / X.minPosSingularValue + ‖L - X‖ / X.minPosSingularValue :=
          add_le_add (l2_opNorm_colProj_sub_le h) (l2_opNorm_rowProj_sub_le h)
      _ = 2 * ‖L - X‖ / X.minPosSingularValue := by ring
      _ ≤ 2 * Matrix.matrixFrobNorm (L - X) / X.minPosSingularValue := by
          gcongr
          exact Matrix.l2_opNorm_le_matrixFrobNorm (L - X)
  have hadd :
      Matrix.matrixFrobNorm (Matrix.lowRankTangentProj L H - Matrix.lowRankTangentProj X H) ≤
        Matrix.matrixFrobNorm
            ((Matrix.colProj L - Matrix.colProj X) * H * (1 - Matrix.rowProj X)) +
          Matrix.matrixFrobNorm
            ((1 - Matrix.colProj L) * H * (Matrix.rowProj L - Matrix.rowProj X)) := by
    rw [hsplit]
    exact Matrix.matrixFrobNorm_add_le _ _
  calc Matrix.matrixFrobNorm (Matrix.lowRankTangentProj L H - Matrix.lowRankTangentProj X H)
      ≤ Matrix.matrixFrobNorm
            ((Matrix.colProj L - Matrix.colProj X) * H * (1 - Matrix.rowProj X)) +
          Matrix.matrixFrobNorm
            ((1 - Matrix.colProj L) * H * (Matrix.rowProj L - Matrix.rowProj X)) := hadd
    _ ≤ ‖Matrix.colProj L - Matrix.colProj X‖ * Matrix.matrixFrobNorm H +
          ‖Matrix.rowProj L - Matrix.rowProj X‖ * Matrix.matrixFrobNorm H :=
        add_le_add hterm1 hterm2
    _ = (‖Matrix.colProj L - Matrix.colProj X‖ + ‖Matrix.rowProj L - Matrix.rowProj X‖) *
          Matrix.matrixFrobNorm H := (add_mul _ _ _).symm
    _ ≤ (2 * Matrix.matrixFrobNorm (L - X) / X.minPosSingularValue) * Matrix.matrixFrobNorm H :=
        mul_le_mul_of_nonneg_right hop_le (Matrix.matrixFrobNorm_nonneg H)

end ProjectorPerturbation

/-! ### 3. Perturbed Tangent-Space Sensing Bounds (Lemma 5.3) & Deterministic Contraction -/

section DeterministicConvergence

/-- Tangent-restricted sensing deviation operator
`𝒫_{T(Z)}(𝒢 𝒢^* - 𝒢 𝒜^* 𝒜 𝒢^*) 𝒫_{T(Z)}` on `ℂ^{(s * n₁) × n₂}`. -/
@[expose, nolint defsWithUnderscore]
def tangentSensingDeviation (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ)
    (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  Matrix.lowRankTangentProj Z_true
    (hankelNormLift s n n₁ n₂ hn
      (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H)) -
      hankelNormLift s n n₁ n₂ hn
        (sensingAdjoint B
          (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H)))))

/-- Definitional expansion of `tangentSensingDeviation`. -/
theorem tangentSensingDeviation_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ)
    (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    tangentSensingDeviation s n n₁ n₂ hn B Z_true H =
      Matrix.lowRankTangentProj Z_true
        (hankelNormLift s n n₁ n₂ hn
          (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H)) -
          hankelNormLift s n n₁ n₂ hn
            (sensingAdjoint B
              (sensingOp B
                (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H))))) :=
  rfl

private def liftedSensingDiff (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (M : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn M) -
    hankelNormLift s n n₁ n₂ hn
      (sensingAdjoint B (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn M)))

private lemma tangentSensingDeviation_eq_liftedSensingDiff (s n n₁ n₂ : ℕ)
    (hn : n₁ + n₂ = n + 1) (B : Fin n → EuclideanSpace ℂ (Fin s))
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    tangentSensingDeviation s n n₁ n₂ hn B Z H =
      Matrix.lowRankTangentProj Z
        (liftedSensingDiff s n n₁ n₂ hn B (Matrix.lowRankTangentProj Z H)) :=
  rfl

private lemma liftedSensingDiff_add (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (M₁ M₂ : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    liftedSensingDiff s n n₁ n₂ hn B (M₁ + M₂) =
      liftedSensingDiff s n n₁ n₂ hn B M₁ + liftedSensingDiff s n n₁ n₂ hn B M₂ := by
  simp only [liftedSensingDiff, hankelNormAdjoint_add, hankelNormLift_add, sensingOp_add,
    sensingAdjoint_add]
  abel

private lemma liftedSensingDiff_sub (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (M₁ M₂ : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    liftedSensingDiff s n n₁ n₂ hn B (M₁ - M₂) =
      liftedSensingDiff s n n₁ n₂ hn B M₁ - liftedSensingDiff s n n₁ n₂ hn B M₂ := by
  simp only [liftedSensingDiff, hankelNormAdjoint_sub, hankelNormLift_sub, sensingOp_sub,
    sensingAdjoint_sub]
  abel

private lemma sqrt_one_add_mul_ge_one {ε μ₀ : ℝ} {s : ℕ} (hε : 0 < ε) (hμs : 1 ≤ μ₀ * s) :
    1 ≤ Real.sqrt ((1 + ε) * (μ₀ * s)) := by
  have h1 : (1 : ℝ) ≤ (1 + ε) * (μ₀ * s) := by nlinarith
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1

private lemma two_mul_frobNorm_div_minPos_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {Zt Z_true : Matrix m n 𝕜} {r : ℕ} {ε μ₀ : ℝ} {s : ℕ}
    (hZ_rank : Z_true.rank = r) (hr : 1 ≤ r) (hε_pos : 0 < ε) (hμs : 1 ≤ μ₀ * s)
    (hdist : Matrix.matrixFrobNorm (Zt - Z_true) ≤
      Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))) :
    2 * Matrix.matrixFrobNorm (Zt - Z_true) / Z_true.minPosSingularValue ≤
      ε / (8 * Real.sqrt ((1 + ε) * (μ₀ * s))) := by
  have hσ : 0 < Z_true.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by omega)
  have hR : 0 < Real.sqrt ((1 + ε) * (μ₀ * s)) :=
    lt_of_lt_of_le zero_lt_one (sqrt_one_add_mul_ge_one hε_pos hμs)
  rw [div_le_div_iff₀ hσ (by positivity)]
  have hmul := (le_div_iff₀ (by positivity)).mp hdist
  calc 2 * Matrix.matrixFrobNorm (Zt - Z_true) * (8 * Real.sqrt ((1 + ε) * (μ₀ * s)))
      = Matrix.matrixFrobNorm (Zt - Z_true) * (16 * Real.sqrt ((1 + ε) * (μ₀ * s))) := by ring
    _ ≤ Z_true.minPosSingularValue * ε := hmul
    _ = ε * Z_true.minPosSingularValue := by ring

private lemma sqrt_mul_div_le_two_mul_sqrt {ε μ₀ : ℝ} {s : ℕ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hμs : 1 ≤ μ₀ * s) :
    Real.sqrt (μ₀ * s) * (ε / (8 * Real.sqrt ((1 + ε) * (μ₀ * s)))) ≤
      2 * Real.sqrt (1 + ε) := by
  have hμs_pos : 0 < μ₀ * s := lt_of_lt_of_le zero_lt_one hμs
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hsqrt_prod :
      Real.sqrt ((1 + ε) * (μ₀ * s)) = Real.sqrt (1 + ε) * Real.sqrt (μ₀ * s) :=
    Real.sqrt_mul h1pε_pos.le (μ₀ * s)
  have hsqrt_μs : 0 < Real.sqrt (μ₀ * s) := Real.sqrt_pos.mpr hμs_pos
  have hsqrt_1pε : 1 ≤ Real.sqrt (1 + ε) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + ε)
  have hdiv_eq :
      Real.sqrt (μ₀ * s) * (ε / (8 * Real.sqrt ((1 + ε) * (μ₀ * s)))) =
        ε / (8 * Real.sqrt (1 + ε)) := by
    rw [hsqrt_prod]
    have hne1 : Real.sqrt (μ₀ * s) ≠ 0 := hsqrt_μs.ne'
    have hne2 : Real.sqrt (1 + ε) ≠ 0 := (zero_lt_one.trans_le hsqrt_1pε).ne'
    field_simp [hne1, hne2]
  have hdiv_le : ε / (8 * Real.sqrt (1 + ε)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [hdiv_eq]
  linarith

private lemma two_mul_add_four_mul_sqrt_le {ε δ R : ℝ}
    (hε_pos : 0 < ε) (hR_ge : 1 ≤ R) (hδ_le : δ ≤ ε / (8 * R)) :
    2 * δ + 4 * R * δ + ε ≤ 2 * ε := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  have h2δ : 2 * δ ≤ ε / 4 := by
    calc 2 * δ
        ≤ 2 * (ε / (8 * R)) := mul_le_mul_of_nonneg_left hδ_le (by norm_num)
      _ ≤ 2 * (ε / (8 * 1)) := by gcongr
      _ = ε / 4 := by ring
  have h4Rδ : 4 * R * δ ≤ ε / 2 := by
    have heq : 4 * R * (ε / (8 * R)) = ε / 2 := by
      have hne : R ≠ 0 := hR_pos.ne'
      field_simp [hne]
      norm_num
    calc 4 * R * δ
        ≤ 4 * R * (ε / (8 * R)) := mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = ε / 2 := heq
  linarith

private lemma two_add_three_mul_sqrt_mul_le {ε R σ E : ℝ}
    (hR_ge : 1 ≤ R) (hσ_pos : 0 < σ) (hE_nonneg : 0 ≤ E) (hdist : E ≤ σ * ε / (16 * R)) :
    (2 + 3 * R) * (E ^ 2 / σ) ≤ (5 / 16) * ε * E := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  have hE_div : E / σ ≤ ε / (16 * R) := by
    rw [div_le_div_iff₀ hσ_pos (by positivity)]
    have hmul := (le_div_iff₀ (by positivity)).mp hdist
    calc E * (16 * R)
        ≤ σ * ε := hmul
      _ = ε * σ := by ring
  have h5R_eq : 5 * R * (ε / (16 * R)) * E = (5 / 16) * ε * E := by
    have hne : R ≠ 0 := hR_pos.ne'
    field_simp [hne]
  calc (2 + 3 * R) * (E ^ 2 / σ)
      ≤ (5 * R) * (E ^ 2 / σ) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg E) hσ_pos.le)
    _ = 5 * R * (E / σ) * E := by ring
    _ ≤ 5 * R * (ε / (16 * R)) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_div (by positivity)) hE_nonneg
    _ = (5 / 16) * ε * E := h5R_eq

/-- Weyl rank preservation inside the local convergence neighborhood:
if `Z_true.rank = r` with `1 ≤ r`, `Zt.rank ≤ r`, and
`matrixFrobNorm (Zt - Z_true) ≤ Z_true.minPosSingularValue * ε / (16 * √((1 + ε) * (μ₀ * s)))`,
then `Zt.rank = r`. -/
theorem rank_eq_of_matrixFrobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Zt Z_true : Matrix m n ℂ} {r s : ℕ} {ε μ₀ : ℝ}
    (hZ_rank : Z_true.rank = r) (hr : 1 ≤ r) (hZt_rank : Zt.rank ≤ r)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hμs : 1 ≤ μ₀ * s)
    (hdist : Matrix.matrixFrobNorm (Zt - Z_true) ≤
      Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))) :
    Zt.rank = r := by
  have hσ : 0 < Z_true.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by omega)
  have hR : 1 ≤ Real.sqrt ((1 + ε) * (μ₀ * s)) := sqrt_one_add_mul_ge_one hε_pos hμs
  have hpert : ‖Zt - Z_true‖ < Z_true.minPosSingularValue := by
    calc ‖Zt - Z_true‖
        ≤ Matrix.matrixFrobNorm (Zt - Z_true) := Matrix.l2_opNorm_le_matrixFrobNorm _
      _ ≤ Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s))) := hdist
      _ ≤ Z_true.minPosSingularValue * 1 / (16 * 1) := by gcongr
      _ < Z_true.minPosSingularValue := by linarith
  exact Matrix.rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue hZ_rank hr hZt_rank hpert

private lemma matrixFrobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℂ) :
    Matrix.matrixFrobNorm (X - Y) ≤ Matrix.matrixFrobNorm X + Matrix.matrixFrobNorm Y := by
  rw [sub_eq_add_neg, ← Matrix.matrixFrobNorm_neg Y]
  exact Matrix.matrixFrobNorm_add_le X (-Y)

private lemma frobNorm_five_term_le {m n : Type*} [Fintype m] [Fintype n]
    (a b c d e : Matrix m n ℂ) :
    Matrix.matrixFrobNorm (a + b - c - d + e) ≤
      Matrix.matrixFrobNorm a + Matrix.matrixFrobNorm b + Matrix.matrixFrobNorm c +
        Matrix.matrixFrobNorm d + Matrix.matrixFrobNorm e := by
  calc Matrix.matrixFrobNorm (a + b - c - d + e)
      ≤ Matrix.matrixFrobNorm (a + b - c - d) + Matrix.matrixFrobNorm e :=
        Matrix.matrixFrobNorm_add_le _ _
    _ ≤ (Matrix.matrixFrobNorm (a + b - c) + Matrix.matrixFrobNorm d) + Matrix.matrixFrobNorm e :=
        add_le_add (matrixFrobNorm_sub_le (a + b - c) d) le_rfl
    _ ≤ ((Matrix.matrixFrobNorm (a + b) + Matrix.matrixFrobNorm c) + Matrix.matrixFrobNorm d) +
          Matrix.matrixFrobNorm e :=
        add_le_add (add_le_add (matrixFrobNorm_sub_le (a + b) c) le_rfl) le_rfl
    _ ≤ (((Matrix.matrixFrobNorm a + Matrix.matrixFrobNorm b) + Matrix.matrixFrobNorm c) +
          Matrix.matrixFrobNorm d) + Matrix.matrixFrobNorm e :=
        add_le_add (add_le_add (add_le_add (Matrix.matrixFrobNorm_add_le a b) le_rfl) le_rfl)
          le_rfl

private lemma frobNorm_four_term_le {m n : Type*} [Fintype m] [Fintype n]
    (a b c d : Matrix m n ℂ) :
    Matrix.matrixFrobNorm (-a + b - c + d) ≤
      Matrix.matrixFrobNorm a + Matrix.matrixFrobNorm b + Matrix.matrixFrobNorm c +
        Matrix.matrixFrobNorm d := by
  calc Matrix.matrixFrobNorm (-a + b - c + d)
      ≤ Matrix.matrixFrobNorm (-a + b - c) + Matrix.matrixFrobNorm d :=
        Matrix.matrixFrobNorm_add_le _ _
    _ ≤ (Matrix.matrixFrobNorm (-a + b) + Matrix.matrixFrobNorm c) + Matrix.matrixFrobNorm d :=
        add_le_add (matrixFrobNorm_sub_le (-a + b) c) le_rfl
    _ ≤ ((Matrix.matrixFrobNorm (-a) + Matrix.matrixFrobNorm b) + Matrix.matrixFrobNorm c) +
          Matrix.matrixFrobNorm d :=
        add_le_add (add_le_add (Matrix.matrixFrobNorm_add_le (-a) b) le_rfl) le_rfl
    _ = Matrix.matrixFrobNorm a + Matrix.matrixFrobNorm b + Matrix.matrixFrobNorm c +
          Matrix.matrixFrobNorm d := by rw [Matrix.matrixFrobNorm_neg]

private lemma norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_true_le
    (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (B : Fin n → EuclideanSpace ℂ (Fin s))
    (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) {ε : ℝ} (hε_pos : 0 < ε)
    (hrip : ∀ H, Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) ≤
      ε * Matrix.matrixFrobNorm H)
    (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H))‖ ≤
      Real.sqrt (1 + ε) * Matrix.matrixFrobNorm H := by
  let T := Matrix.lowRankTangentProj Z_true H
  let GstarT := hankelNormAdjoint s n n₁ n₂ hn T
  let y := sensingOp B GstarT
  let M := hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y)
  have h1pε : 0 ≤ 1 + ε := by linarith
  refine (sq_le_sq₀ (norm_nonneg y)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.matrixFrobNorm_nonneg H))).mp ?_
  rw [mul_pow, Real.sq_sqrt h1pε]
  have hy_sq : ‖y‖ ^ 2 = RCLike.re (Hᴴ * Matrix.lowRankTangentProj Z_true M).trace := by
    have hinner : ⟪y, y⟫_ℂ = ((sensingAdjoint B y)ᴴ * GstarT).trace :=
      inner_sensingOp_left B GstarT y
    have htr1 : ((sensingAdjoint B y)ᴴ * GstarT).trace = (Mᴴ * T).trace :=
      (trace_conjTranspose_hankelNormLift_mul s n n₁ n₂ hn (sensingAdjoint B y) T).symm
    have htr2 : (Mᴴ * T).trace = ((Matrix.lowRankTangentProj Z_true M)ᴴ * H).trace :=
      (Matrix.trace_conjTranspose_lowRankTangentProj_mul Z_true M H).symm
    have htr3 : ((Matrix.lowRankTangentProj Z_true M)ᴴ * H).trace =
        star ((Hᴴ * Matrix.lowRankTangentProj Z_true M).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner, htr1, htr2, htr3, RCLike.star_def,
      RCLike.re_to_complex, Complex.conj_re]
    rfl
  have hM_split :
      Matrix.lowRankTangentProj Z_true M =
        Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn GstarT) -
          tangentSensingDeviation s n n₁ n₂ hn B Z_true H := by
    rw [tangentSensingDeviation_def, ← Matrix.lowRankTangentProj_sub, sub_sub_cancel]
  have hterm1 :
      RCLike.re (Hᴴ * Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn GstarT)).trace ≤
        Matrix.matrixFrobNorm H ^ 2 := by
    have htr1 :
        (Hᴴ * Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn GstarT)).trace =
          (Tᴴ * hankelNormLift s n n₁ n₂ hn GstarT).trace :=
      (Matrix.trace_conjTranspose_lowRankTangentProj_mul Z_true H _).symm
    have htr2 :
        (Tᴴ * hankelNormLift s n n₁ n₂ hn GstarT).trace =
          star (((hankelNormLift s n n₁ n₂ hn GstarT)ᴴ * T).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have htr3 :
        ((hankelNormLift s n n₁ n₂ hn GstarT)ᴴ * T).trace = (GstarTᴴ * GstarT).trace :=
      trace_conjTranspose_hankelNormLift_mul s n n₁ n₂ hn GstarT T
    have hre :
        RCLike.re
            (Hᴴ * Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn GstarT)).trace =
          Matrix.matrixFrobNorm GstarT ^ 2 := by
      rw [htr1, htr2, RCLike.star_def, RCLike.re_to_complex, Complex.conj_re]
      change RCLike.re ((hankelNormLift s n n₁ n₂ hn GstarT)ᴴ * T).trace = _
      rw [htr3, ← Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    rw [hre]
    have hle : Matrix.matrixFrobNorm GstarT ≤ Matrix.matrixFrobNorm H :=
      (matrixFrobNorm_hankelNormAdjoint_le s n n₁ n₂ hn T).trans
        (Matrix.matrixFrobNorm_lowRankTangentProj_le Z_true H)
    exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hle 2
  have hterm2 :
      -RCLike.re (Hᴴ * tangentSensingDeviation s n n₁ n₂ hn B Z_true H).trace ≤
        ε * Matrix.matrixFrobNorm H ^ 2 := by
    have hneg :
        -RCLike.re (Hᴴ * tangentSensingDeviation s n n₁ n₂ hn B Z_true H).trace =
          RCLike.re (Hᴴ * (-tangentSensingDeviation s n n₁ n₂ hn B Z_true H)).trace := by
      rw [Matrix.mul_neg, Matrix.trace_neg, map_neg]
    rw [hneg]
    calc RCLike.re (Hᴴ * (-tangentSensingDeviation s n n₁ n₂ hn B Z_true H)).trace
        ≤ Matrix.matrixFrobNorm H *
            Matrix.matrixFrobNorm (-tangentSensingDeviation s n n₁ n₂ hn B Z_true H) :=
          re_trace_conjTranspose_mul_le_frobNorm H _
      _ = Matrix.matrixFrobNorm H *
            Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) := by
          rw [Matrix.matrixFrobNorm_neg]
      _ ≤ Matrix.matrixFrobNorm H * (ε * Matrix.matrixFrobNorm H) :=
          mul_le_mul_of_nonneg_left (hrip H) (Matrix.matrixFrobNorm_nonneg H)
      _ = ε * Matrix.matrixFrobNorm H ^ 2 := by ring
  have hsub_tr :
      RCLike.re (Hᴴ * Matrix.lowRankTangentProj Z_true M).trace =
        RCLike.re
            (Hᴴ * Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn GstarT)).trace +
          (-RCLike.re (Hᴴ * tangentSensingDeviation s n n₁ n₂ hn B Z_true H).trace) := by
    rw [hM_split, Matrix.mul_sub, Matrix.trace_sub, map_sub, sub_eq_add_neg]
  rw [hy_sq, hsub_tr]
  calc RCLike.re
          (Hᴴ * Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn GstarT)).trace +
        (-RCLike.re (Hᴴ * tangentSensingDeviation s n n₁ n₂ hn B Z_true H).trace)
      ≤ Matrix.matrixFrobNorm H ^ 2 + ε * Matrix.matrixFrobNorm H ^ 2 :=
        add_le_add hterm1 hterm2
    _ = (1 + ε) * Matrix.matrixFrobNorm H ^ 2 := by ring

private lemma norm_proj_hankelNormLift_sensingAdjoint_le
    (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (B : Fin n → EuclideanSpace ℂ (Fin s))
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ H, ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z H))‖ ≤
      C * Matrix.matrixFrobNorm H)
    (y : EuclideanSpace ℂ (Fin n)) :
    Matrix.matrixFrobNorm
        (Matrix.lowRankTangentProj Z (hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y))) ≤
      C * ‖y‖ := by
  let W := Matrix.lowRankTangentProj Z (hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y))
  rcases eq_or_ne W 0 with hW0 | hWne
  · rw [show Matrix.lowRankTangentProj Z (hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y)) = 0
      from hW0, Matrix.matrixFrobNorm_zero]
    exact mul_nonneg hC (norm_nonneg y)
  have hWpos : 0 < Matrix.matrixFrobNorm W :=
    lt_of_le_of_ne (Matrix.matrixFrobNorm_nonneg W) fun h ↦
      hWne (Matrix.matrixFrobNorm_eq_zero_iff.mp h.symm)
  have hW_idem : Matrix.lowRankTangentProj Z W = W := Matrix.lowRankTangentProj_idem Z _
  have hsq : Matrix.matrixFrobNorm W ^ 2 ≤ (C * ‖y‖) * Matrix.matrixFrobNorm W := by
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    have htr1 :
        (Wᴴ *
            Matrix.lowRankTangentProj Z (hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y))).trace =
          ((Matrix.lowRankTangentProj Z W)ᴴ *
            hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y)).trace :=
      (Matrix.trace_conjTranspose_lowRankTangentProj_mul Z W _).symm
    have htr2 :
        (Wᴴ * hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y)).trace =
          star (((hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y))ᴴ * W).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have htr3 :
        ((hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y))ᴴ * W).trace =
          ((sensingAdjoint B y)ᴴ * hankelNormAdjoint s n n₁ n₂ hn W).trace :=
      trace_conjTranspose_hankelNormLift_mul s n n₁ n₂ hn (sensingAdjoint B y) W
    have htr4 :
        ((sensingAdjoint B y)ᴴ * hankelNormAdjoint s n n₁ n₂ hn W).trace =
          ⟪y, sensingOp B (hankelNormAdjoint s n n₁ n₂ hn W)⟫_ℂ :=
      (inner_sensingOp_left B (hankelNormAdjoint s n n₁ n₂ hn W) y).symm
    have hre :
        RCLike.re (Wᴴ * W).trace =
          RCLike.re ⟪y, sensingOp B (hankelNormAdjoint s n n₁ n₂ hn W)⟫_ℂ := by
      conv_lhs =>
        change RCLike.re
          (Wᴴ *
            Matrix.lowRankTangentProj Z (hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y))).trace
      rw [htr1, hW_idem, htr2, RCLike.star_def, RCLike.re_to_complex, Complex.conj_re]
      change RCLike.re ((hankelNormLift s n n₁ n₂ hn (sensingAdjoint B y))ᴴ * W).trace = _
      rw [htr3, htr4]
    rw [hre]
    calc RCLike.re ⟪y, sensingOp B (hankelNormAdjoint s n n₁ n₂ hn W)⟫_ℂ
        ≤ ‖y‖ * ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn W)‖ := re_inner_le_norm _ _
      _ = ‖y‖ * ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z W))‖ := by
          rw [hW_idem]
      _ ≤ ‖y‖ * (C * Matrix.matrixFrobNorm W) :=
          mul_le_mul_of_nonneg_left (hbound W) (norm_nonneg y)
      _ = (C * ‖y‖) * Matrix.matrixFrobNorm W := by ring
  rw [sq] at hsq
  exact le_of_mul_le_mul_right hsq hWpos

/-- Perturbed one-sided tangent-space sensing bound:
`‖𝒜 𝒢^* 𝒫_{T(Z^t)}(H)‖ ≤ 3 √(1 + ε) ‖H‖_F`. -/
theorem norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_le
    (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (B : Fin n → EuclideanSpace ℂ (Fin s))
    (Z_true Zt : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) {r : ℕ} {ε μ₀ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hμ₀ : 0 ≤ μ₀) (hμs : 1 ≤ μ₀ * s)
    (hB : ∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ μ₀)
    (hZ_rank : Z_true.rank = r) (hr : 1 ≤ r) (hZt_rank : Zt.rank ≤ r)
    (hdist : Matrix.matrixFrobNorm (Zt - Z_true) ≤
      Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s))))
    (hrip : ∀ H, Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) ≤
      ε * Matrix.matrixFrobNorm H)
    (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Zt H))‖ ≤
      3 * Real.sqrt (1 + ε) * Matrix.matrixFrobNorm H := by
  have hrank : Zt.rank = Z_true.rank :=
    (rank_eq_of_matrixFrobNorm_sub_le hZ_rank hr hZt_rank hε_pos hε_le hμs hdist).trans hZ_rank.symm
  have hsplit :
      sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Zt H)) =
        sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H)) +
          sensingOp B
            (hankelNormAdjoint s n n₁ n₂ hn
              (Matrix.lowRankTangentProj Zt H - Matrix.lowRankTangentProj Z_true H)) := by
    rw [← sensingOp_add, ← hankelNormAdjoint_add, add_sub_cancel]
  have h1 :
      ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H))‖ ≤
        Real.sqrt (1 + ε) * Matrix.matrixFrobNorm H :=
    norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_true_le s n n₁ n₂ hn B Z_true hε_pos hrip H
  have hδ :
      2 * Matrix.matrixFrobNorm (Zt - Z_true) / Z_true.minPosSingularValue ≤
        ε / (8 * Real.sqrt ((1 + ε) * (μ₀ * s))) :=
    two_mul_frobNorm_div_minPos_le hZ_rank hr hε_pos hμs hdist
  have hcoef :
      Real.sqrt (μ₀ * s) * (2 * Matrix.matrixFrobNorm (Zt - Z_true) / Z_true.minPosSingularValue) ≤
        2 * Real.sqrt (1 + ε) :=
    (mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _)).trans
      (sqrt_mul_div_le_two_mul_sqrt hε_pos hε_le hμs)
  have h2 :
      ‖sensingOp B
          (hankelNormAdjoint s n n₁ n₂ hn
            (Matrix.lowRankTangentProj Zt H - Matrix.lowRankTangentProj Z_true H))‖ ≤
        2 * Real.sqrt (1 + ε) * Matrix.matrixFrobNorm H := by
    calc ‖sensingOp B
            (hankelNormAdjoint s n n₁ n₂ hn
              (Matrix.lowRankTangentProj Zt H - Matrix.lowRankTangentProj Z_true H))‖
        ≤ Real.sqrt (μ₀ * s) *
            Matrix.matrixFrobNorm
              (hankelNormAdjoint s n n₁ n₂ hn
                (Matrix.lowRankTangentProj Zt H - Matrix.lowRankTangentProj Z_true H)) :=
          norm_sensingOp_le_sqrt_mul hμ₀ hB _
      _ ≤ Real.sqrt (μ₀ * s) *
            Matrix.matrixFrobNorm
              (Matrix.lowRankTangentProj Zt H - Matrix.lowRankTangentProj Z_true H) :=
          mul_le_mul_of_nonneg_left (matrixFrobNorm_hankelNormAdjoint_le s n n₁ n₂ hn _)
            (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (μ₀ * s) *
            ((2 * Matrix.matrixFrobNorm (Zt - Z_true) / Z_true.minPosSingularValue) *
              Matrix.matrixFrobNorm H) :=
          mul_le_mul_of_nonneg_left (matrixFrobNorm_lowRankTangentProj_sub_le hrank H)
            (Real.sqrt_nonneg _)
      _ = (Real.sqrt (μ₀ * s) *
            (2 * Matrix.matrixFrobNorm (Zt - Z_true) / Z_true.minPosSingularValue)) *
            Matrix.matrixFrobNorm H := by ring
      _ ≤ (2 * Real.sqrt (1 + ε)) * Matrix.matrixFrobNorm H :=
          mul_le_mul_of_nonneg_right hcoef (Matrix.matrixFrobNorm_nonneg H)
  have htri :
      ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Zt H))‖ ≤
        ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H))‖ +
          ‖sensingOp B
            (hankelNormAdjoint s n n₁ n₂ hn
              (Matrix.lowRankTangentProj Zt H - Matrix.lowRankTangentProj Z_true H))‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  calc ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Zt H))‖
      ≤ ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H))‖ +
          ‖sensingOp B
            (hankelNormAdjoint s n n₁ n₂ hn
              (Matrix.lowRankTangentProj Zt H - Matrix.lowRankTangentProj Z_true H))‖ := htri
    _ ≤ Real.sqrt (1 + ε) * Matrix.matrixFrobNorm H +
          2 * Real.sqrt (1 + ε) * Matrix.matrixFrobNorm H := add_le_add h1 h2
    _ = 3 * Real.sqrt (1 + ε) * Matrix.matrixFrobNorm H := by ring

/-- Perturbed tangent-space restricted isometry deviation bound:
`‖𝒫_{T(Z^t)}(𝒢 𝒢^* - 𝒢 𝒜^* 𝒜 𝒢^*) 𝒫_{T(Z^t)}(H)‖_F ≤ 2 ε ‖H‖_F`. -/
theorem matrixFrobNorm_tangentSensingDeviation_le
    (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B : Fin n → EuclideanSpace ℂ (Fin s))
    (Z_true Zt : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) {r : ℕ} {ε μ₀ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hμ₀ : 0 ≤ μ₀) (hμs : 1 ≤ μ₀ * s)
    (hB : ∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ μ₀)
    (hZ_rank : Z_true.rank = r) (hr : 1 ≤ r) (hZt_rank : Zt.rank ≤ r)
    (hdist : Matrix.matrixFrobNorm (Zt - Z_true) ≤
      Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s))))
    (hrip : ∀ H, Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) ≤
      ε * Matrix.matrixFrobNorm H)
    (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Zt H) ≤
      2 * ε * Matrix.matrixFrobNorm H := by
  have hrank : Zt.rank = Z_true.rank :=
    (rank_eq_of_matrixFrobNorm_sub_le hZ_rank hr hZt_rank hε_pos hε_le hμs hdist).trans hZ_rank.symm
  let Pt := Matrix.lowRankTangentProj Zt
  let P := Matrix.lowRankTangentProj Z_true
  let Δ : Matrix (Fin (s * n₁)) (Fin n₂) ℂ → Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
    fun M ↦ Pt M - P M
  let Φ : Matrix (Fin (s * n₁)) (Fin n₂) ℂ → Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
    fun M ↦ hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn M)
  let Ψ : Matrix (Fin (s * n₁)) (Fin n₂) ℂ → Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
    fun M ↦ hankelNormLift s n n₁ n₂ hn
      (sensingAdjoint B (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn M)))
  have htele :
      tangentSensingDeviation s n n₁ n₂ hn B Zt H =
        Δ (Φ (Pt H)) + P (Φ (Δ H)) - Δ (Ψ (Pt H)) - P (Ψ (Δ H)) +
          tangentSensingDeviation s n n₁ n₂ hn B Z_true H := by
    have hPtH : Pt H = Δ H + P H := by
      dsimp only [Δ]
      abel
    have hL_PtH :
        liftedSensingDiff s n n₁ n₂ hn B (Pt H) =
          liftedSensingDiff s n n₁ n₂ hn B (Δ H) + liftedSensingDiff s n n₁ n₂ hn B (P H) := by
      rw [hPtH]
      exact liftedSensingDiff_add s n n₁ n₂ hn B (Δ H) (P H)
    have hP_add :
        P (liftedSensingDiff s n n₁ n₂ hn B (Pt H)) =
          (P (Φ (Δ H)) - P (Ψ (Δ H))) + tangentSensingDeviation s n n₁ n₂ hn B Z_true H := by
      rw [hL_PtH, tangentSensingDeviation_eq_liftedSensingDiff]
      have hP_linear :
          P (liftedSensingDiff s n n₁ n₂ hn B (Δ H) + liftedSensingDiff s n n₁ n₂ hn B (P H)) =
            P (liftedSensingDiff s n n₁ n₂ hn B (Δ H)) +
              P (liftedSensingDiff s n n₁ n₂ hn B (P H)) :=
        Matrix.lowRankTangentProj_add Z_true _ _
      have hP_sub :
          P (liftedSensingDiff s n n₁ n₂ hn B (Δ H)) = P (Φ (Δ H)) - P (Ψ (Δ H)) :=
        Matrix.lowRankTangentProj_sub Z_true (Φ (Δ H)) (Ψ (Δ H))
      rw [hP_linear, hP_sub]
    have hΔ_eq :
        Δ (liftedSensingDiff s n n₁ n₂ hn B (Pt H)) = Δ (Φ (Pt H)) - Δ (Ψ (Pt H)) := by
      have h1 : Pt (liftedSensingDiff s n n₁ n₂ hn B (Pt H)) = Pt (Φ (Pt H)) - Pt (Ψ (Pt H)) :=
        Matrix.lowRankTangentProj_sub Zt (Φ (Pt H)) (Ψ (Pt H))
      have h2 : P (liftedSensingDiff s n n₁ n₂ hn B (Pt H)) = P (Φ (Pt H)) - P (Ψ (Pt H)) :=
        Matrix.lowRankTangentProj_sub Z_true (Φ (Pt H)) (Ψ (Pt H))
      dsimp only [Δ]
      rw [h1, h2]
      abel
    rw [tangentSensingDeviation_eq_liftedSensingDiff]
    change Pt (liftedSensingDiff s n n₁ n₂ hn B (Pt H)) = _
    have hsplit_Pt :
        Pt (liftedSensingDiff s n n₁ n₂ hn B (Pt H)) =
          Δ (liftedSensingDiff s n n₁ n₂ hn B (Pt H)) +
            P (liftedSensingDiff s n n₁ n₂ hn B (Pt H)) := by
      dsimp only [Δ]
      abel
    rw [hsplit_Pt, hΔ_eq, hP_add]
    abel
  let δ := 2 * Matrix.matrixFrobNorm (Zt - Z_true) / Z_true.minPosSingularValue
  have hδ_nonneg : 0 ≤ δ := by
    dsimp only [δ]
    rw [Matrix.minPosSingularValue_def]
    exact div_nonneg (mul_nonneg (by norm_num) (Matrix.matrixFrobNorm_nonneg _))
      (Z_true.toEuclideanLin.singularValues_nonneg (Z_true.rank - 1))
  have hδ_le : δ ≤ ε / (8 * Real.sqrt ((1 + ε) * (μ₀ * s))) :=
    two_mul_frobNorm_div_minPos_le hZ_rank hr hε_pos hμs hdist
  have hΔ_bound : ∀ M, Matrix.matrixFrobNorm (Δ M) ≤ δ * Matrix.matrixFrobNorm M :=
    fun M ↦ matrixFrobNorm_lowRankTangentProj_sub_le hrank M
  have hΦ_bound : ∀ M, Matrix.matrixFrobNorm (Φ M) ≤ Matrix.matrixFrobNorm M :=
    fun M ↦ matrixFrobNorm_hankelNormLift_proj_le s n n₁ n₂ hn M
  have h1 : Matrix.matrixFrobNorm (Δ (Φ (Pt H))) ≤ δ * Matrix.matrixFrobNorm H := by
    calc Matrix.matrixFrobNorm (Δ (Φ (Pt H)))
        ≤ δ * Matrix.matrixFrobNorm (Φ (Pt H)) := hΔ_bound _
      _ ≤ δ * Matrix.matrixFrobNorm (Pt H) := mul_le_mul_of_nonneg_left (hΦ_bound _) hδ_nonneg
      _ ≤ δ * Matrix.matrixFrobNorm H :=
          mul_le_mul_of_nonneg_left (Matrix.matrixFrobNorm_lowRankTangentProj_le Zt H) hδ_nonneg
  have h2 : Matrix.matrixFrobNorm (P (Φ (Δ H))) ≤ δ * Matrix.matrixFrobNorm H := by
    calc Matrix.matrixFrobNorm (P (Φ (Δ H)))
        ≤ Matrix.matrixFrobNorm (Φ (Δ H)) := Matrix.matrixFrobNorm_lowRankTangentProj_le Z_true _
      _ ≤ Matrix.matrixFrobNorm (Δ H) := hΦ_bound _
      _ ≤ δ * Matrix.matrixFrobNorm H := hΔ_bound H
  have h1pε_nonneg : 0 ≤ 1 + ε := by linarith
  have hsqrt_prod :
      Real.sqrt (1 + ε) * Real.sqrt (μ₀ * s) = Real.sqrt ((1 + ε) * (μ₀ * s)) :=
    (Real.sqrt_mul h1pε_nonneg (μ₀ * s)).symm
  have h3 :
      Matrix.matrixFrobNorm (Δ (Ψ (Pt H))) ≤
        3 * Real.sqrt ((1 + ε) * (μ₀ * s)) * δ * Matrix.matrixFrobNorm H := by
    have h53a := norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_le s n n₁ n₂ hn B Z_true Zt
      hε_pos hε_le hμ₀ hμs hB hZ_rank hr hZt_rank hdist hrip H
    calc Matrix.matrixFrobNorm (Δ (Ψ (Pt H)))
        ≤ δ * Matrix.matrixFrobNorm (Ψ (Pt H)) := hΔ_bound _
      _ = δ * Matrix.matrixFrobNorm
            (sensingAdjoint B (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Pt H)))) := by
          dsimp only [Ψ]
          rw [matrixFrobNorm_hankelNormLift s n n₁ n₂ hn hn₁ hn₂]
      _ ≤ δ * (Real.sqrt (μ₀ * s) *
            ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Pt H))‖) :=
          mul_le_mul_of_nonneg_left (matrixFrobNorm_sensingAdjoint_le_sqrt_mul hμ₀ hB _) hδ_nonneg
      _ ≤ δ * (Real.sqrt (μ₀ * s) * (3 * Real.sqrt (1 + ε) * Matrix.matrixFrobNorm H)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h53a (Real.sqrt_nonneg _)) hδ_nonneg
      _ = 3 * (Real.sqrt (1 + ε) * Real.sqrt (μ₀ * s)) * δ * Matrix.matrixFrobNorm H := by ring
      _ = 3 * Real.sqrt ((1 + ε) * (μ₀ * s)) * δ * Matrix.matrixFrobNorm H := by rw [hsqrt_prod]
  have h4 :
      Matrix.matrixFrobNorm (P (Ψ (Δ H))) ≤
        Real.sqrt ((1 + ε) * (μ₀ * s)) * δ * Matrix.matrixFrobNorm H := by
    have hP_adj := norm_proj_hankelNormLift_sensingAdjoint_le s n n₁ n₂ hn B Z_true
      (Real.sqrt_nonneg _)
      (norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_true_le s n n₁ n₂ hn B Z_true
        hε_pos hrip)
      (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Δ H)))
    calc Matrix.matrixFrobNorm (P (Ψ (Δ H)))
        ≤ Real.sqrt (1 + ε) * ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn (Δ H))‖ := hP_adj
      _ ≤ Real.sqrt (1 + ε) *
            (Real.sqrt (μ₀ * s) * Matrix.matrixFrobNorm (hankelNormAdjoint s n n₁ n₂ hn (Δ H))) :=
          mul_le_mul_of_nonneg_left (norm_sensingOp_le_sqrt_mul hμ₀ hB _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (1 + ε) * (Real.sqrt (μ₀ * s) * Matrix.matrixFrobNorm (Δ H)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (matrixFrobNorm_hankelNormAdjoint_le s n n₁ n₂ hn _)
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (1 + ε) * (Real.sqrt (μ₀ * s) * (δ * Matrix.matrixFrobNorm H)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hΔ_bound H) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (1 + ε) * Real.sqrt (μ₀ * s)) * δ * Matrix.matrixFrobNorm H := by ring
      _ = Real.sqrt ((1 + ε) * (μ₀ * s)) * δ * Matrix.matrixFrobNorm H := by rw [hsqrt_prod]
  have hsum_le :
      Matrix.matrixFrobNorm (Δ (Φ (Pt H))) + Matrix.matrixFrobNorm (P (Φ (Δ H))) +
        Matrix.matrixFrobNorm (Δ (Ψ (Pt H))) + Matrix.matrixFrobNorm (P (Ψ (Δ H))) +
        Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) ≤
      δ * Matrix.matrixFrobNorm H + δ * Matrix.matrixFrobNorm H +
        3 * Real.sqrt ((1 + ε) * (μ₀ * s)) * δ * Matrix.matrixFrobNorm H +
        Real.sqrt ((1 + ε) * (μ₀ * s)) * δ * Matrix.matrixFrobNorm H +
        ε * Matrix.matrixFrobNorm H :=
    add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) (hrip H)
  have hcoef_le : (2 * δ + 4 * Real.sqrt ((1 + ε) * (μ₀ * s)) * δ + ε) ≤ 2 * ε :=
    two_mul_add_four_mul_sqrt_le hε_pos (sqrt_one_add_mul_ge_one hε_pos hμs) hδ_le
  calc Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Zt H)
      = Matrix.matrixFrobNorm (Δ (Φ (Pt H)) + P (Φ (Δ H)) - Δ (Ψ (Pt H)) - P (Ψ (Δ H)) +
          tangentSensingDeviation s n n₁ n₂ hn B Z_true H) := by rw [htele]
    _ ≤ Matrix.matrixFrobNorm (Δ (Φ (Pt H))) + Matrix.matrixFrobNorm (P (Φ (Δ H))) +
          Matrix.matrixFrobNorm (Δ (Ψ (Pt H))) + Matrix.matrixFrobNorm (P (Ψ (Δ H))) +
          Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) :=
        frobNorm_five_term_le _ _ _ _ _
    _ ≤ δ * Matrix.matrixFrobNorm H + δ * Matrix.matrixFrobNorm H +
          3 * Real.sqrt ((1 + ε) * (μ₀ * s)) * δ * Matrix.matrixFrobNorm H +
          Real.sqrt ((1 + ε) * (μ₀ * s)) * δ * Matrix.matrixFrobNorm H +
          ε * Matrix.matrixFrobNorm H := hsum_le
    _ = (2 * δ + 4 * Real.sqrt ((1 + ε) * (μ₀ * s)) * δ + ε) * Matrix.matrixFrobNorm H := by ring
    _ ≤ (2 * ε) * Matrix.matrixFrobNorm H :=
        mul_le_mul_of_nonneg_right hcoef_le (Matrix.matrixFrobNorm_nonneg H)
    _ = 2 * ε * Matrix.matrixFrobNorm H := by ring

/-- One-step VHL-FIHT Frobenius error contraction with explicit rate `(37 / 8) * ε`:
under the local basin condition and tangent-space RIP,
`matrixFrobNorm (vhlFihtStepZ ... Zt - Z_true) ≤ (37 / 8) * ε * matrixFrobNorm (Zt - Z_true)`. -/
theorem matrixFrobNorm_vhlFihtStepZ_sub_le
    (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X_true : Matrix (Fin s) (Fin n) ℂ) (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ)
    (hZ_eq : Z_true = hankelLift s n n₁ n₂ hn X_true) (r : ℕ) (hr : 1 ≤ r)
    (hZ_rank : Z_true.rank = r) (ε μ₀ : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hμ₀ : 0 ≤ μ₀) (hμs : 1 ≤ μ₀ * s) (hB : ∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ μ₀)
    (hrip : ∀ H, Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) ≤
      ε * Matrix.matrixFrobNorm H)
    (Zt : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (hZt_rank : Zt.rank ≤ r)
    (hdist : Matrix.matrixFrobNorm (Zt - Z_true) ≤
      Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))) :
    Matrix.matrixFrobNorm
        (vhlFihtStepZ s n n₁ n₂ hn B (sensingOp B X_true) r Zt - Z_true) ≤
      (37 / 8) * ε * Matrix.matrixFrobNorm (Zt - Z_true) := by
  let E := Zt - Z_true
  let Pt := Matrix.lowRankTangentProj Zt
  let N := Z_true - Pt Z_true
  let W := Pt (Z_true + liftedSensingDiff s n n₁ n₂ hn B E)
  have hstep : vhlFihtStepZ s n n₁ n₂ hn B (sensingOp B X_true) r Zt = Matrix.bestRankApprox r W :=
    vhlFihtStepZ_noiseless_eq s n n₁ n₂ hn hn₁ hn₂ B X_true Z_true hZ_eq r Zt
  have hquasi : Matrix.matrixFrobNorm (Matrix.bestRankApprox r W - Z_true) ≤
      2 * Matrix.matrixFrobNorm (W - Z_true) :=
    Matrix.matrixFrobNorm_bestRankApprox_sub_le_two_mul_of_rank_le W hZ_rank.le
  have hE_split : E = Pt E - N := by
    have hPtE : Pt E = Zt - Pt Z_true := by
      dsimp only [Pt, E]
      rw [Matrix.lowRankTangentProj_sub, Matrix.lowRankTangentProj_self]
    rw [hPtE]
    exact (sub_sub_sub_cancel_right Zt Z_true (Pt Z_true)).symm
  let ΦN := hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn N)
  let ΨN := hankelNormLift s n n₁ n₂ hn
    (sensingAdjoint B (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn N)))
  have hW_sub :
      W - Z_true =
        -N + tangentSensingDeviation s n n₁ n₂ hn B Zt E - Pt ΦN + Pt ΨN := by
    have hdiff :
        liftedSensingDiff s n n₁ n₂ hn B E =
          liftedSensingDiff s n n₁ n₂ hn B (Pt E) - (ΦN - ΨN) := by
      conv_lhs => rw [hE_split]
      exact liftedSensingDiff_sub s n n₁ n₂ hn B (Pt E) N
    have hW_add :
        W - Z_true = (Pt Z_true - Z_true) + Pt (liftedSensingDiff s n n₁ n₂ hn B E) := by
      dsimp only [W, Pt]
      rw [Matrix.lowRankTangentProj_add]
      abel
    have hPt_diff :
        Pt (liftedSensingDiff s n n₁ n₂ hn B E) =
          Pt (liftedSensingDiff s n n₁ n₂ hn B (Pt E)) - (Pt ΦN - Pt ΨN) := by
      rw [hdiff]
      exact (Matrix.lowRankTangentProj_sub Zt (liftedSensingDiff s n n₁ n₂ hn B (Pt E))
        (ΦN - ΨN)).trans
        (congrArg (fun M ↦ Pt (liftedSensingDiff s n n₁ n₂ hn B (Pt E)) - M)
          (Matrix.lowRankTangentProj_sub Zt ΦN ΨN))
    rw [hW_add, hPt_diff, tangentSensingDeviation_eq_liftedSensingDiff]
    change (Pt Z_true - Z_true) + _ = _
    dsimp only [N]
    abel
  have hN_bound :
      Matrix.matrixFrobNorm N ≤ Matrix.matrixFrobNorm E ^ 2 / Z_true.minPosSingularValue :=
    Matrix.matrixFrobNorm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue Zt (by omega)
  have h53b :
      Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Zt E) ≤
        2 * ε * Matrix.matrixFrobNorm E :=
    matrixFrobNorm_tangentSensingDeviation_le s n n₁ n₂ hn hn₁ hn₂ B Z_true Zt
      hε_pos hε_le hμ₀ hμs hB hZ_rank hr hZt_rank hdist hrip E
  have hPtΦN : Matrix.matrixFrobNorm (Pt ΦN) ≤ Matrix.matrixFrobNorm N :=
    (Matrix.matrixFrobNorm_lowRankTangentProj_le Zt ΦN).trans
      (matrixFrobNorm_hankelNormLift_proj_le s n n₁ n₂ hn N)
  have hPtΨN :
      Matrix.matrixFrobNorm (Pt ΨN) ≤
        3 * Real.sqrt ((1 + ε) * (μ₀ * s)) * Matrix.matrixFrobNorm N := by
    have h53a_all := norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_le s n n₁ n₂ hn B Z_true Zt
      hε_pos hε_le hμ₀ hμs hB hZ_rank hr hZt_rank hdist hrip
    have hP_adj := norm_proj_hankelNormLift_sensingAdjoint_le s n n₁ n₂ hn B Zt (by positivity)
      h53a_all (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn N))
    have hsqrt_prod :
        Real.sqrt (1 + ε) * Real.sqrt (μ₀ * s) = Real.sqrt ((1 + ε) * (μ₀ * s)) :=
      (Real.sqrt_mul (by linarith) (μ₀ * s)).symm
    calc Matrix.matrixFrobNorm (Pt ΨN)
        ≤ 3 * Real.sqrt (1 + ε) * ‖sensingOp B (hankelNormAdjoint s n n₁ n₂ hn N)‖ := hP_adj
      _ ≤ 3 * Real.sqrt (1 + ε) *
            (Real.sqrt (μ₀ * s) * Matrix.matrixFrobNorm (hankelNormAdjoint s n n₁ n₂ hn N)) :=
          mul_le_mul_of_nonneg_left (norm_sensingOp_le_sqrt_mul hμ₀ hB _) (by positivity)
      _ ≤ 3 * Real.sqrt (1 + ε) * (Real.sqrt (μ₀ * s) * Matrix.matrixFrobNorm N) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (matrixFrobNorm_hankelNormAdjoint_le s n n₁ n₂ hn N)
              (Real.sqrt_nonneg _)) (by positivity)
      _ = 3 * (Real.sqrt (1 + ε) * Real.sqrt (μ₀ * s)) * Matrix.matrixFrobNorm N := by ring
      _ = 3 * Real.sqrt ((1 + ε) * (μ₀ * s)) * Matrix.matrixFrobNorm N := by rw [hsqrt_prod]
  let R := Real.sqrt ((1 + ε) * (μ₀ * s))
  have hR_ge : 1 ≤ R := sqrt_one_add_mul_ge_one hε_pos hμs
  have hσ_pos : 0 < Z_true.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by omega)
  have hN_term :
      (2 + 3 * R) * Matrix.matrixFrobNorm N ≤ (5 / 16) * ε * Matrix.matrixFrobNorm E :=
    (mul_le_mul_of_nonneg_left hN_bound (by positivity)).trans
      (two_add_three_mul_sqrt_mul_le hR_ge hσ_pos (Matrix.matrixFrobNorm_nonneg E) hdist)
  have hsum4 :
      Matrix.matrixFrobNorm N +
          Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Zt E) +
          Matrix.matrixFrobNorm (Pt ΦN) + Matrix.matrixFrobNorm (Pt ΨN) ≤
        Matrix.matrixFrobNorm N + 2 * ε * Matrix.matrixFrobNorm E +
          Matrix.matrixFrobNorm N + 3 * R * Matrix.matrixFrobNorm N :=
    add_le_add (add_le_add (add_le_add le_rfl h53b) hPtΦN) hPtΨN
  have hW_norm : Matrix.matrixFrobNorm (W - Z_true) ≤ (37 / 16) * ε * Matrix.matrixFrobNorm E := by
    calc Matrix.matrixFrobNorm (W - Z_true)
        = Matrix.matrixFrobNorm
            (-N + tangentSensingDeviation s n n₁ n₂ hn B Zt E - Pt ΦN + Pt ΨN) := by
          rw [hW_sub]
      _ ≤ Matrix.matrixFrobNorm N +
            Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Zt E) +
            Matrix.matrixFrobNorm (Pt ΦN) + Matrix.matrixFrobNorm (Pt ΨN) :=
          frobNorm_four_term_le _ _ _ _
      _ ≤ Matrix.matrixFrobNorm N + 2 * ε * Matrix.matrixFrobNorm E +
            Matrix.matrixFrobNorm N + 3 * R * Matrix.matrixFrobNorm N := hsum4
      _ = 2 * ε * Matrix.matrixFrobNorm E + (2 + 3 * R) * Matrix.matrixFrobNorm N := by ring
      _ ≤ 2 * ε * Matrix.matrixFrobNorm E + (5 / 16) * ε * Matrix.matrixFrobNorm E :=
          add_le_add le_rfl hN_term
      _ = (37 / 16) * ε * Matrix.matrixFrobNorm E := by ring
  calc Matrix.matrixFrobNorm (vhlFihtStepZ s n n₁ n₂ hn B (sensingOp B X_true) r Zt - Z_true)
      = Matrix.matrixFrobNorm (Matrix.bestRankApprox r W - Z_true) := by rw [hstep]
    _ ≤ 2 * Matrix.matrixFrobNorm (W - Z_true) := hquasi
    _ ≤ 2 * ((37 / 16) * ε * Matrix.matrixFrobNorm E) :=
        mul_le_mul_of_nonneg_left hW_norm (by norm_num)
    _ = (37 / 8) * ε * Matrix.matrixFrobNorm E := by ring

/-- One-step VHL-FIHT Frobenius contraction by `1 / 2` when `ε ≤ 4 / 37`. -/
theorem matrixFrobNorm_vhlFihtStepZ_sub_le_half
    (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X_true : Matrix (Fin s) (Fin n) ℂ) (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ)
    (hZ_eq : Z_true = hankelLift s n n₁ n₂ hn X_true) (r : ℕ) (hr : 1 ≤ r)
    (hZ_rank : Z_true.rank = r) (ε μ₀ : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 4 / 37)
    (hμ₀ : 0 ≤ μ₀) (hμs : 1 ≤ μ₀ * s) (hB : ∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ μ₀)
    (hrip : ∀ H, Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) ≤
      ε * Matrix.matrixFrobNorm H)
    (Zt : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (hZt_rank : Zt.rank ≤ r)
    (hdist : Matrix.matrixFrobNorm (Zt - Z_true) ≤
      Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))) :
    Matrix.matrixFrobNorm
        (vhlFihtStepZ s n n₁ n₂ hn B (sensingOp B X_true) r Zt - Z_true) ≤
      (1 / 2) * Matrix.matrixFrobNorm (Zt - Z_true) := by
  have h1 := matrixFrobNorm_vhlFihtStepZ_sub_le s n n₁ n₂ hn hn₁ hn₂ B X_true Z_true hZ_eq
    r hr hZ_rank ε μ₀ hε_pos (by linarith) hμ₀ hμs hB hrip Zt hZt_rank hdist
  have hrate : (37 / 8) * ε ≤ 1 / 2 := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hrate (Matrix.matrixFrobNorm_nonneg _))

/-- **Deterministic Linear Convergence of VHL-FIHT**:
under the local basin initialization bound, tangent-space RIP with `ε ≤ 4 / 37`, and entrywise
incoherence `‖(B j)[ℓ]‖^2 ≤ μ₀` with `1 ≤ μ₀ * s`, the VHL-FIHT iterates satisfy
`‖Z^t - Z_true‖_F ≤ (1 / 2)^t ‖Z^0 - Z_true‖_F` and `‖X^t - X_true‖_F ≤ (1 / 2)^t ‖Z^0 - Z_true‖_F`
for every `t : ℕ`. -/
theorem vhlFiht_deterministic_convergence
    (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X_true : Matrix (Fin s) (Fin n) ℂ) (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ)
    (hZ_eq : Z_true = hankelLift s n n₁ n₂ hn X_true) (r : ℕ) (hr : 1 ≤ r)
    (hZ_rank : Z_true.rank = r) (ε μ₀ : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 4 / 37)
    (hμ₀ : 0 ≤ μ₀) (hμs : 1 ≤ μ₀ * s) (hB : ∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ μ₀)
    (hrip : ∀ H, Matrix.matrixFrobNorm (tangentSensingDeviation s n n₁ n₂ hn B Z_true H) ≤
      ε * Matrix.matrixFrobNorm H)
    (hinit : Matrix.matrixFrobNorm
        (vhlFihtInitZ s n n₁ n₂ hn B (sensingOp B X_true) r - Z_true) ≤
      Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))) :
    ∀ t : ℕ,
      Matrix.matrixFrobNorm
          (vhlFihtIterZ s n n₁ n₂ hn B (sensingOp B X_true) r t - Z_true) ≤
        (1 / 2) ^ t *
          Matrix.matrixFrobNorm
            (vhlFihtInitZ s n n₁ n₂ hn B (sensingOp B X_true) r - Z_true) ∧
      Matrix.matrixFrobNorm
          (vhlFihtIterX s n n₁ n₂ hn B (sensingOp B X_true) r t - X_true) ≤
        (1 / 2) ^ t *
          Matrix.matrixFrobNorm
            (vhlFihtInitZ s n n₁ n₂ hn B (sensingOp B X_true) r - Z_true) := by
  let y := sensingOp B X_true
  have hZ_bound :
      ∀ t : ℕ,
        Matrix.matrixFrobNorm (vhlFihtIterZ s n n₁ n₂ hn B y r t - Z_true) ≤
          (1 / 2) ^ t *
            Matrix.matrixFrobNorm (vhlFihtInitZ s n n₁ n₂ hn B y r - Z_true) := by
    intro t
    induction t with
    | zero =>
      simp only [vhlFihtIterZ_zero, pow_zero, one_mul, le_refl]
    | succ t ih =>
      have hpow_le : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hZt_dist :
          Matrix.matrixFrobNorm (vhlFihtIterZ s n n₁ n₂ hn B y r t - Z_true) ≤
            Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s))) := by
        calc Matrix.matrixFrobNorm (vhlFihtIterZ s n n₁ n₂ hn B y r t - Z_true)
            ≤ (1 / 2) ^ t *
                Matrix.matrixFrobNorm (vhlFihtInitZ s n n₁ n₂ hn B y r - Z_true) := ih
          _ ≤ 1 * Matrix.matrixFrobNorm (vhlFihtInitZ s n n₁ n₂ hn B y r - Z_true) :=
              mul_le_mul_of_nonneg_right hpow_le (Matrix.matrixFrobNorm_nonneg _)
          _ = Matrix.matrixFrobNorm (vhlFihtInitZ s n n₁ n₂ hn B y r - Z_true) := one_mul _
          _ ≤ Z_true.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * (μ₀ * s))) := hinit
      have hstep := matrixFrobNorm_vhlFihtStepZ_sub_le_half s n n₁ n₂ hn hn₁ hn₂ B
        X_true Z_true hZ_eq r hr hZ_rank ε μ₀ hε_pos hε_le hμ₀ hμs hB hrip
        (vhlFihtIterZ s n n₁ n₂ hn B y r t) (rank_vhlFihtIterZ_le s n n₁ n₂ hn B y r t) hZt_dist
      rw [vhlFihtIterZ_succ]
      calc Matrix.matrixFrobNorm
              (vhlFihtStepZ s n n₁ n₂ hn B y r (vhlFihtIterZ s n n₁ n₂ hn B y r t) - Z_true)
          ≤ (1 / 2) * Matrix.matrixFrobNorm (vhlFihtIterZ s n n₁ n₂ hn B y r t - Z_true) := hstep
        _ ≤ (1 / 2) * ((1 / 2) ^ t *
              Matrix.matrixFrobNorm (vhlFihtInitZ s n n₁ n₂ hn B y r - Z_true)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2) ^ (t + 1) *
              Matrix.matrixFrobNorm (vhlFihtInitZ s n n₁ n₂ hn B y r - Z_true) := by
            rw [pow_succ']
            ring
  have hX_true : X_true = hankelPseudoinv s n n₁ n₂ hn Z_true := by
    rw [hZ_eq]
    exact (hankelPseudoinv_hankelLift s n n₁ n₂ hn hn₁ hn₂ X_true).symm
  intro t
  refine ⟨hZ_bound t, ?_⟩
  have hX_diff :
      vhlFihtIterX s n n₁ n₂ hn B y r t - X_true =
        hankelPseudoinv s n n₁ n₂ hn (vhlFihtIterZ s n n₁ n₂ hn B y r t - Z_true) := by
    rw [vhlFihtIterX_def]
    conv_lhs => rw [hX_true]
    exact ((hankelPseudoinvLinearMap s n n₁ n₂ hn).map_sub _ _).symm
  rw [hX_diff]
  exact (matrixFrobNorm_hankelPseudoinv_le s n n₁ n₂ hn _).trans (hZ_bound t)

end DeterministicConvergence

end Papers.arxiv_2109_11414

end
