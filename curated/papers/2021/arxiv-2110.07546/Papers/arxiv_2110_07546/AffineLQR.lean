module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Arash Asgharivaskasi, Nikolay
   Atanasov, "Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback
   Approach", arXiv:2110.07546 (v1), https://arxiv.org/abs/2110.07546. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Linearized Coupled Error Dynamics and Affine-Quadratic LQR (Section 3)

Formalization of Section 3 (``) of Shumon Koga, Arash Asgharivaskasi, and
Nikolay Atanasov, *Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback
Approach* (`arXiv:2110.07546v1`):

1. **Augmented state-covariance error dynamics and quadratic-linear cost (`Section 3.1`)**:
   - Augmented error vector `augErrorState` on `ι_x ⊕ ι_σ`, block transition matrix
     `augSystemMatrix`, block control matrix `augControlMatrix`, block noise matrix
     `augNoiseMatrix`, block state-cost matrix `augCostMatrix`, and linear state-cost vector
     `augLinearCost`.
   - Exact algebraic equivalence `augErrorDynamics_eq_coupled` between the augmented linear
     system and the coupled linearized robot-covariance error dynamics, together with
     `augStageCost_eq_coupled`, `augTerminalCost_eq_coupled`, and positive semidefiniteness of
     `augCostMatrix`.
2. **Backward affine-quadratic Riccati recursions and Proposition 1 (`Section 3.2`)**:
   - Time-varying backward recursions `affineRiccatiP`, `affineLinearD`, and `affineConstDelta`,
     optimal feedback gain `affineFeedbackGain`, feedforward bias `affineFeedforwardBias`,
     affine feedback policy `affineOptimalPolicy`, and quadratic-linear value function
     `affineValueFunction`.
   - Symmetry and positive semidefiniteness of `affineRiccatiP` (`isSymm_affineRiccatiP`,
     `posSemidef_affineRiccatiP`) and positive definiteness of the control Hessian
     (`posDef_affineControlHessian`).
   - Exact pathwise dynamic programming completion-of-squares identity
     (`affineLqr_pathwise_completion_of_squares`), expected cost formula for causal
     square-integrable control processes (`proposition1_affineLqr_expectedCost_eq`), and global
     optimality of `affineOptimalPolicy` (`proposition1_affineLqr_optimalCost`,
     `proposition1_affineLqr_optimality`).
3. **Specialization to standard finite-horizon LQR**:
   - Exact reduction (`affineRiccatiP_eq_riccatiIter`, `affineLinearD_zero`,
     `affineConstDelta_zero`, `affineOptimalPolicy_eq_lqrOptimalControl`,
     `affineOptimalTrajectory_eq_lqrOptimalTrajectory`) to `Matrix.riccatiIter`,
     `Matrix.lqrOptimalControl`, and `Matrix.lqrOptimalTrajectory` from
     `PaperLib.Optimization.Control.Riccati.FiniteHorizon` when `b = 0`, `W = 0`, and the
     system and cost matrices are time-invariant.

## Main declarations

- `augErrorState`, `augSystemMatrix`, `augControlMatrix`, `augNoiseMatrix`, `augCostMatrix`,
  `augLinearCost`, `augErrorDynamics_eq_coupled`, `augStageCost_eq_coupled`,
  `posSemidef_augCostMatrix`.
- `affineControlHessian`, `affineRiccatiP`, `affineLinearD`, `affineConstDelta`,
  `affineFeedbackGain`, `affineFeedforwardBias`, `affineOptimalPolicy`, `affineValueFunction`,
  `affineStageCost`, `affineTotalCost`.
- `isSymm_affineRiccatiP`, `posSemidef_affineRiccatiP`, `posDef_affineControlHessian`,
  `affineLqr_step_completion_of_squares`, `affineLqr_pathwise_completion_of_squares`.
- `affineStochasticState`, `affineStochasticControl`, `proposition1_affineLqr_expectedCost_eq`,
  `proposition1_affineLqr_optimalCost`, `proposition1_affineLqr_optimality`.
- `affineRiccatiP_eq_riccatiIter`, `affineLinearD_zero`, `affineConstDelta_zero`,
  `affineOptimalPolicy_eq_lqrOptimalControl`, `affineOptimalTrajectory_eq_lqrOptimalTrajectory`.

## Source correspondence

Compiled source `root.tex` (`arXiv:2110.07546v1`), Section 3
(``, lines 272–415):
- `\eqref{eq:def-cal}`, `\eqref{eq:motion-LQR}` (lines 301–360): `augErrorState`,
  `augSystemMatrix`, `augControlMatrix`, `augNoiseMatrix`, `augErrorDynamics_eq_coupled`.
- `\eqref{eq:cost-LQR}`, `\eqref{eq:calQ-def}` (lines 335–375): `augCostMatrix`, `augLinearCost`,
  `augStageCost_eq_coupled`, `augTerminalCost_eq_coupled`, `isSymm_augCostMatrix`,
  `posSemidef_augCostMatrix`.
- Proposition 1, `\eqref{eq:Kgain}`–`\eqref{eq:delta-update}` (lines 385–412): `affineRiccatiP`,
  `affineLinearD`, `affineConstDelta`, `affineFeedbackGain`, `affineFeedforwardBias`,
  `affineOptimalPolicy`, `affineValueFunction`, `isSymm_affineRiccatiP`,
  `posSemidef_affineRiccatiP`, `posDef_affineControlHessian`,
  `affineLqr_pathwise_completion_of_squares`, `proposition1_affineLqr_expectedCost_eq`,
  `proposition1_affineLqr_optimalCost`, `proposition1_affineLqr_optimality`.

## Formalization Notes

None. (In `\eqref{eq:cost-LQR}` the control weight is denoted $R_k$, whereas Proposition 1 in
`\eqref{eq:Kgain}`–`\eqref{eq:delta-update}` writes $R$ without a time subscript; we parameterize
$R : \mathbb{N} \to M_{\iota_u}(\mathbb{R})$ and allow a general finite noise index type $\iota_w$,
specializing directly to constant $R$ and $\iota_w = \iota_x$.)
-/

@[expose] public section

open scoped Matrix ProbabilityTheory

namespace Papers.arxiv_2110_07546

/-! ### Private matrix, quadratic-form, and integration helpers -/

section PrivateHelpers

open MeasureTheory

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma dotProduct_mulVec_eq_trace_mul {n : Type*} [Fintype n]
    (M W : Matrix n n ℝ) (hW : ∀ i j, W j i = W i j) :
    (∑ i, ∑ j, M i j * W i j) = Matrix.trace (M * W) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW i j]

private lemma transpose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (ℙ : MeasureTheory.Measure Ω)]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) ℙ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_finset_sum' {Ω ι : Type*} [MeasureSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MeasureTheory.MemLp (f i) 2 ℙ) :
    MeasureTheory.MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (ℙ : MeasureTheory.Measure Ω)]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) ℙ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂ℙ = ∑ i ∈ s, ∫ ω, f i ω ∂ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end PrivateHelpers

/-! ### Section 3.1: Augmented state-covariance error system and cost -/

section AugmentedErrorSystem

variable {ι_x ι_σ ι_u ι_w : Type*}

/-- Augmented state-covariance error vector $\mathbf{s}_k = [\tilde{\mathbf{x}}_k^\top,
\tilde{\boldsymbol{\sigma}}_k^\top]^\top \in \mathbb{R}^{\iota_x \oplus \iota_\sigma}$. -/
def augErrorState (x : ι_x → ℝ) (σ : ι_σ → ℝ) : ι_x ⊕ ι_σ → ℝ :=
  Sum.elim x σ

/-- Definitional formula for `augErrorState`. -/
theorem augErrorState_def (x : ι_x → ℝ) (σ : ι_σ → ℝ) :
    augErrorState x σ = Sum.elim x σ := rfl

/-- Evaluation of `augErrorState` on the system-state component `Sum.inl ix`. -/
@[simp, grind =]
lemma augErrorState_inl (x : ι_x → ℝ) (σ : ι_σ → ℝ) (ix : ι_x) :
    augErrorState x σ (Sum.inl ix) = x ix := rfl

/-- Evaluation of `augErrorState` on the covariance-vector component `Sum.inr iσ`. -/
@[simp, grind =]
lemma augErrorState_inr (x : ι_x → ℝ) (σ : ι_σ → ℝ) (iσ : ι_σ) :
    augErrorState x σ (Sum.inr iσ) = σ iσ := rfl

/-- Augmented system transition matrix
$\mathcal{A}_k = \begin{bmatrix} E_k & 0 \\ G_k E_k & F_k \end{bmatrix}$. -/
def augSystemMatrix [Fintype ι_x] (E : Matrix ι_x ι_x ℝ) (G : Matrix ι_σ ι_x ℝ)
    (F : Matrix ι_σ ι_σ ℝ) : Matrix (ι_x ⊕ ι_σ) (ι_x ⊕ ι_σ) ℝ :=
  Matrix.fromBlocks E 0 (G * E) F

/-- Definitional block formula for `augSystemMatrix`. -/
theorem augSystemMatrix_def [Fintype ι_x] (E : Matrix ι_x ι_x ℝ) (G : Matrix ι_σ ι_x ℝ)
    (F : Matrix ι_σ ι_σ ℝ) :
    augSystemMatrix E G F = Matrix.fromBlocks E 0 (G * E) F := rfl

/-- Entrywise evaluation of `augSystemMatrix`. -/
@[simp, grind =]
lemma augSystemMatrix_apply [Fintype ι_x] (E : Matrix ι_x ι_x ℝ) (G : Matrix ι_σ ι_x ℝ)
    (F : Matrix ι_σ ι_σ ℝ) (i j : ι_x ⊕ ι_σ) :
    augSystemMatrix E G F i j = Matrix.fromBlocks E 0 (G * E) F i j := rfl

/-- Augmented control input matrix
$\mathcal{B}_k = \begin{bmatrix} B_k \\ G_k B_k \end{bmatrix}$. -/
def augControlMatrix [Fintype ι_x] (B : Matrix ι_x ι_u ℝ) (G : Matrix ι_σ ι_x ℝ) :
    Matrix (ι_x ⊕ ι_σ) ι_u ℝ :=
  Matrix.of (Sum.elim (fun i j ↦ B i j) (fun i j ↦ (G * B) i j))

/-- Definitional block formula for `augControlMatrix`. -/
theorem augControlMatrix_def [Fintype ι_x] (B : Matrix ι_x ι_u ℝ) (G : Matrix ι_σ ι_x ℝ) :
    augControlMatrix B G = Matrix.of (Sum.elim (fun i j ↦ B i j) (fun i j ↦ (G * B) i j)) := rfl

/-- Entrywise evaluation of `augControlMatrix`. -/
@[simp, grind =]
lemma augControlMatrix_apply [Fintype ι_x] (B : Matrix ι_x ι_u ℝ) (G : Matrix ι_σ ι_x ℝ)
    (i : ι_x ⊕ ι_σ) (j : ι_u) :
    augControlMatrix B G i j = Sum.elim (fun r c ↦ B r c) (fun r c ↦ (G * B) r c) i j := rfl

/-- Augmented process-noise input matrix
$\mathcal{D}_k = \begin{bmatrix} D_k \\ G_k D_k \end{bmatrix}$. -/
def augNoiseMatrix [Fintype ι_x] (D : Matrix ι_x ι_w ℝ) (G : Matrix ι_σ ι_x ℝ) :
    Matrix (ι_x ⊕ ι_σ) ι_w ℝ :=
  Matrix.of (Sum.elim (fun i j ↦ D i j) (fun i j ↦ (G * D) i j))

/-- Definitional block formula for `augNoiseMatrix`. -/
theorem augNoiseMatrix_def [Fintype ι_x] (D : Matrix ι_x ι_w ℝ) (G : Matrix ι_σ ι_x ℝ) :
    augNoiseMatrix D G = Matrix.of (Sum.elim (fun i j ↦ D i j) (fun i j ↦ (G * D) i j)) := rfl

/-- Entrywise evaluation of `augNoiseMatrix`. -/
@[simp, grind =]
lemma augNoiseMatrix_apply [Fintype ι_x] (D : Matrix ι_x ι_w ℝ) (G : Matrix ι_σ ι_x ℝ)
    (i : ι_x ⊕ ι_σ) (j : ι_w) :
    augNoiseMatrix D G i j = Sum.elim (fun r c ↦ D r c) (fun r c ↦ (G * D) r c) i j := rfl

/-- Augmented quadratic state-cost weight matrix
$\mathcal{Q}_k = \begin{bmatrix} Q_k^{(1)} & 0 \\ 0 & Q_k^{(2)} + C_k \end{bmatrix}$. -/
def augCostMatrix (Q₁ : Matrix ι_x ι_x ℝ) (Q₂ C : Matrix ι_σ ι_σ ℝ) :
    Matrix (ι_x ⊕ ι_σ) (ι_x ⊕ ι_σ) ℝ :=
  Matrix.fromBlocks Q₁ 0 0 (Q₂ + C)

/-- Definitional block formula for `augCostMatrix`. -/
theorem augCostMatrix_def (Q₁ : Matrix ι_x ι_x ℝ) (Q₂ C : Matrix ι_σ ι_σ ℝ) :
    augCostMatrix Q₁ Q₂ C = Matrix.fromBlocks Q₁ 0 0 (Q₂ + C) := rfl

/-- Entrywise evaluation of `augCostMatrix`. -/
@[simp, grind =]
lemma augCostMatrix_apply (Q₁ : Matrix ι_x ι_x ℝ) (Q₂ C : Matrix ι_σ ι_σ ℝ)
    (i j : ι_x ⊕ ι_σ) :
    augCostMatrix Q₁ Q₂ C i j = Matrix.fromBlocks Q₁ 0 0 (Q₂ + C) i j := rfl

/-- Augmented linear state-cost vector
$\mathbf{b}_k = [\mathbf{0}^\top, \bar{\mathbf{b}}_k^\top]^\top$. -/
def augLinearCost (b : ι_σ → ℝ) : ι_x ⊕ ι_σ → ℝ :=
  Sum.elim (0 : ι_x → ℝ) b

/-- Definitional formula for `augLinearCost`. -/
theorem augLinearCost_def (b : ι_σ → ℝ) :
    augLinearCost (ι_x := ι_x) b = Sum.elim (0 : ι_x → ℝ) b := rfl

/-- Entrywise evaluation of `augLinearCost`. -/
@[simp, grind =]
lemma augLinearCost_apply (b : ι_σ → ℝ) (i : ι_x ⊕ ι_σ) :
    augLinearCost (ι_x := ι_x) b i = Sum.elim (0 : ι_x → ℝ) b i := rfl

/-- Exact equivalence between the augmented linear dynamics
$\mathcal{A}_k \mathbf{s}_k + \mathcal{B}_k \tilde{\mathbf{u}}_k + \mathcal{D}_k \mathbf{w}_k$
and the coupled linearized robot-covariance error dynamics. -/
theorem augErrorDynamics_eq_coupled [Fintype ι_x] [Fintype ι_σ] [Fintype ι_u] [Fintype ι_w]
    (E : Matrix ι_x ι_x ℝ) (B : Matrix ι_x ι_u ℝ) (D : Matrix ι_x ι_w ℝ)
    (F : Matrix ι_σ ι_σ ℝ) (G : Matrix ι_σ ι_x ℝ)
    (x : ι_x → ℝ) (σ : ι_σ → ℝ) (u : ι_u → ℝ) (w : ι_w → ℝ) :
    augSystemMatrix E G F *ᵥ augErrorState x σ + augControlMatrix B G *ᵥ u +
        augNoiseMatrix D G *ᵥ w =
      augErrorState (E *ᵥ x + B *ᵥ u + D *ᵥ w)
        (F *ᵥ σ + G *ᵥ (E *ᵥ x + B *ᵥ u + D *ᵥ w)) := by
  funext i
  cases i with
  | inl ix =>
    simp only [Pi.add_apply, augErrorState_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      augSystemMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, augControlMatrix_apply,
      Sum.elim_inl, augNoiseMatrix_apply]
  | inr iσ =>
    have hge : ((G * E) *ᵥ x) iσ = (G *ᵥ (E *ᵥ x)) iσ := by rw [Matrix.mulVec_mulVec]
    have hgb : ((G * B) *ᵥ u) iσ = (G *ᵥ (B *ᵥ u)) iσ := by rw [Matrix.mulVec_mulVec]
    have hgd : ((G * D) *ᵥ w) iσ = (G *ᵥ (D *ᵥ w)) iσ := by rw [Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, augErrorState_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      augSystemMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      augErrorState_inl, augControlMatrix_apply, Sum.elim_inr, augNoiseMatrix_apply]
    change ((G * E) *ᵥ x) iσ + (F *ᵥ σ) iσ + ((G * B) *ᵥ u) iσ + ((G * D) *ᵥ w) iσ =
      (F *ᵥ σ) iσ + (G *ᵥ (E *ᵥ x + B *ᵥ u + D *ᵥ w)) iσ
    rw [hge, hgb, hgd, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
    ring

/-- Exact equivalence between the augmented quadratic-linear stage cost and the coupled
state-covariance-control stage cost. -/
theorem augStageCost_eq_coupled [Fintype ι_x] [Fintype ι_σ] [Fintype ι_u]
    (Q₁ : Matrix ι_x ι_x ℝ) (Q₂ C : Matrix ι_σ ι_σ ℝ) (b : ι_σ → ℝ) (R : Matrix ι_u ι_u ℝ)
    (x : ι_x → ℝ) (σ : ι_σ → ℝ) (u : ι_u → ℝ) :
    augErrorState x σ ⬝ᵥ (augCostMatrix Q₁ Q₂ C *ᵥ augErrorState x σ) +
        augLinearCost b ⬝ᵥ augErrorState x σ + u ⬝ᵥ (R *ᵥ u) =
      x ⬝ᵥ (Q₁ *ᵥ x) + σ ⬝ᵥ ((Q₂ + C) *ᵥ σ) + b ⬝ᵥ σ + u ⬝ᵥ (R *ᵥ u) := by
  simp only [dotProduct, Fintype.sum_sum_type, augErrorState_inl, augErrorState_inr,
    augLinearCost_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, Matrix.mulVec, augCostMatrix_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, add_zero]

/-- Exact equivalence between the augmented terminal cost and the coupled terminal cost. -/
theorem augTerminalCost_eq_coupled [Fintype ι_x] [Fintype ι_σ]
    (Q₁ : Matrix ι_x ι_x ℝ) (Q₂ C : Matrix ι_σ ι_σ ℝ) (b : ι_σ → ℝ)
    (x : ι_x → ℝ) (σ : ι_σ → ℝ) :
    augErrorState x σ ⬝ᵥ (augCostMatrix Q₁ Q₂ C *ᵥ augErrorState x σ) +
        augLinearCost b ⬝ᵥ augErrorState x σ =
      x ⬝ᵥ (Q₁ *ᵥ x) + σ ⬝ᵥ ((Q₂ + C) *ᵥ σ) + b ⬝ᵥ σ := by
  have h := augStageCost_eq_coupled Q₁ Q₂ C b (0 : Matrix Unit Unit ℝ) x σ 0
  simpa using h

/-- Symmetry of `augCostMatrix Q₁ Q₂ C` when `Q₁` and `Q₂ + C` are symmetric. -/
theorem isSymm_augCostMatrix {Q₁ : Matrix ι_x ι_x ℝ} {Q₂ C : Matrix ι_σ ι_σ ℝ}
    (hQ₁ : Q₁.IsSymm) (hQ₂C : (Q₂ + C).IsSymm) : (augCostMatrix Q₁ Q₂ C).IsSymm := by
  rw [augCostMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_zero, hQ₁.eq, hQ₂C.eq]

/-- Positive semidefiniteness of `augCostMatrix Q₁ Q₂ C` when `Q₁` and `Q₂ + C` are positive
semidefinite. -/
theorem posSemidef_augCostMatrix [Finite ι_x] [Finite ι_σ]
    {Q₁ : Matrix ι_x ι_x ℝ} {Q₂ C : Matrix ι_σ ι_σ ℝ}
    (hQ₁ : Q₁.PosSemidef) (hQ₂C : (Q₂ + C).PosSemidef) :
    (augCostMatrix Q₁ Q₂ C).PosSemidef := by
  have := Fintype.ofFinite ι_x
  have := Fintype.ofFinite ι_σ
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (isSymm_augCostMatrix hQ₁.isHermitian.isSymm hQ₂C.isHermitian.isSymm) fun v ↦ ?_
  have hv : v = augErrorState (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    funext i; cases i <;> rfl
  rw [hv]
  have hq : augErrorState (v ∘ Sum.inl) (v ∘ Sum.inr) ⬝ᵥ
      (augCostMatrix Q₁ Q₂ C *ᵥ augErrorState (v ∘ Sum.inl) (v ∘ Sum.inr)) =
      (v ∘ Sum.inl) ⬝ᵥ (Q₁ *ᵥ (v ∘ Sum.inl)) +
        (v ∘ Sum.inr) ⬝ᵥ ((Q₂ + C) *ᵥ (v ∘ Sum.inr)) := by
    have h := augTerminalCost_eq_coupled Q₁ Q₂ C 0 (v ∘ Sum.inl) (v ∘ Sum.inr)
    simpa [augLinearCost] using h
  rw [hq]
  exact add_nonneg (posSemidef_quad_nonneg hQ₁ _) (posSemidef_quad_nonneg hQ₂C _)

end AugmentedErrorSystem

/-! ### Section 3.2: Backward affine-quadratic Riccati recursions and policy -/

section AffineRiccatiDefinitions

variable {ι_s ι_u ι_w : Type*} [Fintype ι_s]

/-- Time-varying control Hessian $S_k = R_k + \mathcal{B}_k^\top P_{k+1} \mathcal{B}_k$. -/
def affineControlHessian (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ)
    (P : ℕ → Matrix ι_s ι_s ℝ) (k : ℕ) : Matrix ι_u ι_u ℝ :=
  R k + (ℬ k)ᵀ * P (k + 1) * ℬ k

/-- Definitional formula for `affineControlHessian`. -/
theorem affineControlHessian_def (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ)
    (P : ℕ → Matrix ι_s ι_s ℝ) (k : ℕ) :
    affineControlHessian ℬ R P k = R k + (ℬ k)ᵀ * P (k + 1) * ℬ k := rfl

/-- Entrywise evaluation of `affineControlHessian`. -/
@[simp, grind =]
lemma affineControlHessian_apply (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ)
    (P : ℕ → Matrix ι_s ι_s ℝ) (k : ℕ) (i j : ι_u) :
    affineControlHessian ℬ R P k i j = (R k + (ℬ k)ᵀ * P (k + 1) * ℬ k) i j := rfl

/-- Backward Riccati matrix sequence $P_k$ for $k \le K$, initialized at $P_K = \mathcal{Q}_K$. -/
noncomputable def affineRiccatiP [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) : Matrix ι_s ι_s ℝ :=
  Nat.rec (𝒬 K) (fun rem Pnext ↦
    let j := K - (rem + 1)
    𝒬 j + (𝒜 j)ᵀ * Pnext * 𝒜 j -
      (𝒜 j)ᵀ * Pnext * ℬ j * (R j + (ℬ j)ᵀ * Pnext * ℬ j)⁻¹ * (ℬ j)ᵀ * Pnext * 𝒜 j) (K - k)

/-- Terminal and post-horizon value $P_k = \mathcal{Q}_K$ for $k \ge K$. -/
@[simp, grind =]
lemma affineRiccatiP_of_le [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) {k : ℕ} (hk : K ≤ k) :
    affineRiccatiP K 𝒬 𝒜 ℬ R k = 𝒬 K := by
  simp [affineRiccatiP, Nat.sub_eq_zero_of_le hk]

/-- Terminal boundary condition $P_K = \mathcal{Q}_K$. -/
lemma affineRiccatiP_self [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) :
    affineRiccatiP K 𝒬 𝒜 ℬ R K = 𝒬 K :=
  affineRiccatiP_of_le K 𝒬 𝒜 ℬ R le_rfl

/-- Backward Riccati recursion for $k < K$:
$P_k = \mathcal{Q}_k + \mathcal{A}_k^\top P_{k+1} \mathcal{A}_k -
\mathcal{A}_k^\top P_{k+1} \mathcal{B}_k (R_k + \mathcal{B}_k^\top P_{k+1} \mathcal{B}_k)^{-1}
\mathcal{B}_k^\top P_{k+1} \mathcal{A}_k$. -/
theorem affineRiccatiP_of_lt [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) {k : ℕ} (hk : k < K) :
    affineRiccatiP K 𝒬 𝒜 ℬ R k =
      𝒬 k + (𝒜 k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * 𝒜 k -
        (𝒜 k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k *
          (R k + (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k)⁻¹ *
          (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * 𝒜 k := by
  have hsub : K - k = (K - (k + 1)) + 1 := by omega
  have hidx : K - ((K - (k + 1)) + 1) = k := by omega
  simp only [affineRiccatiP, hsub, hidx]

/-- Identification of the $k < K$ step of `affineRiccatiP` with `Matrix.riccatiStep`. -/
theorem affineRiccatiP_of_lt_eq_riccatiStep [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) {k : ℕ} (hk : k < K) :
    affineRiccatiP K 𝒬 𝒜 ℬ R k =
      Matrix.riccatiStep (𝒜 k) (ℬ k) (𝒬 k) (R k) (affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1)) := by
  rw [affineRiccatiP_of_lt K 𝒬 𝒜 ℬ R hk, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.mul_assoc]

/-- Backward linear value-gradient sequence $\mathbf{d}_k$ for $k \le K$, initialized at
$\mathbf{d}_K = \mathbf{b}_K$. -/
noncomputable def affineLinearD [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) : ι_s → ℝ :=
  Nat.rec (b K) (fun rem dnext ↦
    let j := K - (rem + 1)
    let Pnext := affineRiccatiP K 𝒬 𝒜 ℬ R (j + 1)
    b j + (𝒜 j)ᵀ *ᵥ dnext -
      ((𝒜 j)ᵀ * Pnext * ℬ j * (R j + (ℬ j)ᵀ * Pnext * ℬ j)⁻¹ * (ℬ j)ᵀ) *ᵥ dnext) (K - k)

/-- Terminal and post-horizon value $\mathbf{d}_k = \mathbf{b}_K$ for $k \ge K$. -/
@[simp, grind =]
lemma affineLinearD_of_le [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) {k : ℕ} (hk : K ≤ k) :
    affineLinearD K 𝒬 b 𝒜 ℬ R k = b K := by
  simp [affineLinearD, Nat.sub_eq_zero_of_le hk]

/-- Terminal boundary condition $\mathbf{d}_K = \mathbf{b}_K$. -/
lemma affineLinearD_self [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) :
    affineLinearD K 𝒬 b 𝒜 ℬ R K = b K :=
  affineLinearD_of_le K 𝒬 b 𝒜 ℬ R le_rfl

/-- Backward linear-term recursion for $k < K$:
$\mathbf{d}_k = \mathbf{b}_k + \mathcal{A}_k^\top \mathbf{d}_{k+1} -
\mathcal{A}_k^\top P_{k+1} \mathcal{B}_k (R_k + \mathcal{B}_k^\top P_{k+1} \mathcal{B}_k)^{-1}
\mathcal{B}_k^\top \mathbf{d}_{k+1}$. -/
theorem affineLinearD_of_lt [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) {k : ℕ} (hk : k < K) :
    affineLinearD K 𝒬 b 𝒜 ℬ R k =
      b k + (𝒜 k)ᵀ *ᵥ affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1) -
        ((𝒜 k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k *
          (R k + (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k)⁻¹ * (ℬ k)ᵀ) *ᵥ
            affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1) := by
  have hsub : K - k = (K - (k + 1)) + 1 := by omega
  have hidx : K - ((K - (k + 1)) + 1) = k := by omega
  simp only [affineLinearD, hsub, hidx]

/-- Backward scalar offset sequence $\delta_k$ for $k \le K$, initialized at $\delta_K = 0$. -/
noncomputable def affineConstDelta [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_w] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (W : ℕ → Matrix ι_w ι_w ℝ) (k : ℕ) : ℝ :=
  Nat.rec (0 : ℝ) (fun rem δnext ↦
    let j := K - (rem + 1)
    let Pnext := affineRiccatiP K 𝒬 𝒜 ℬ R (j + 1)
    let dnext := affineLinearD K 𝒬 b 𝒜 ℬ R (j + 1)
    δnext + Matrix.trace ((𝒟 j)ᵀ * Pnext * 𝒟 j * W j) -
      (1 / 4 : ℝ) * (dnext ⬝ᵥ ((ℬ j * (R j + (ℬ j)ᵀ * Pnext * ℬ j)⁻¹ * (ℬ j)ᵀ) *ᵥ dnext)))
    (K - k)

/-- Terminal and post-horizon value $\delta_k = 0$ for $k \ge K$. -/
@[simp, grind =]
lemma affineConstDelta_of_le [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_w] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (W : ℕ → Matrix ι_w ι_w ℝ) {k : ℕ} (hk : K ≤ k) :
    affineConstDelta K 𝒬 b 𝒜 ℬ 𝒟 R W k = 0 := by
  simp [affineConstDelta, Nat.sub_eq_zero_of_le hk]

/-- Terminal boundary condition $\delta_K = 0$. -/
lemma affineConstDelta_self [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_w] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (W : ℕ → Matrix ι_w ι_w ℝ) :
    affineConstDelta K 𝒬 b 𝒜 ℬ 𝒟 R W K = 0 :=
  affineConstDelta_of_le K 𝒬 b 𝒜 ℬ 𝒟 R W le_rfl

/-- Backward scalar-offset recursion for $k < K$:
$\delta_k = \delta_{k+1} + \mathrm{tr}(\mathcal{D}_k^\top P_{k+1} \mathcal{D}_k W_k) -
\frac{1}{4} \mathbf{d}_{k+1}^\top \mathcal{B}_k
(R_k + \mathcal{B}_k^\top P_{k+1} \mathcal{B}_k)^{-1}
\mathcal{B}_k^\top \mathbf{d}_{k+1}$. -/
theorem affineConstDelta_of_lt [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_w] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (W : ℕ → Matrix ι_w ι_w ℝ) {k : ℕ} (hk : k < K) :
    affineConstDelta K 𝒬 b 𝒜 ℬ 𝒟 R W k =
      affineConstDelta K 𝒬 b 𝒜 ℬ 𝒟 R W (k + 1) +
        Matrix.trace ((𝒟 k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * 𝒟 k * W k) -
        (1 / 4 : ℝ) *
          (affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1) ⬝ᵥ
            ((ℬ k * (R k + (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k)⁻¹ * (ℬ k)ᵀ) *ᵥ
              affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1))) := by
  have hsub : K - k = (K - (k + 1)) + 1 := by omega
  have hidx : K - ((K - (k + 1)) + 1) = k := by omega
  simp only [affineConstDelta, hsub, hidx]

/-- Optimal linear state-feedback gain
$L^*_k = -(R_k + \mathcal{B}_k^\top P_{k+1} \mathcal{B}_k)^{-1}
\mathcal{B}_k^\top P_{k+1} \mathcal{A}_k$. -/
noncomputable def affineFeedbackGain [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) : Matrix ι_u ι_s ℝ :=
  -((R k + (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k)⁻¹ *
      (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * 𝒜 k)

/-- Definitional formula for `affineFeedbackGain`. -/
theorem affineFeedbackGain_def [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) :
    affineFeedbackGain K 𝒬 𝒜 ℬ R k =
      -((R k + (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k)⁻¹ *
          (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * 𝒜 k) := rfl

/-- Optimal feedforward affine bias term
$\boldsymbol{\varepsilon}^*_k = -\frac{1}{2}
(R_k + \mathcal{B}_k^\top P_{k+1} \mathcal{B}_k)^{-1} \mathcal{B}_k^\top \mathbf{d}_{k+1}$. -/
noncomputable def affineFeedforwardBias [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) : ι_u → ℝ :=
  -(1 / 2 : ℝ) •
    (((R k + (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k)⁻¹ * (ℬ k)ᵀ) *ᵥ
      affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1))

/-- Definitional formula for `affineFeedforwardBias`. -/
theorem affineFeedforwardBias_def [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) :
    affineFeedforwardBias K 𝒬 b 𝒜 ℬ R k =
      -(1 / 2 : ℝ) •
        (((R k + (ℬ k)ᵀ * affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1) * ℬ k)⁻¹ * (ℬ k)ᵀ) *ᵥ
          affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1)) := rfl

/-- Optimal affine closed-loop feedback control law
$\tilde{\boldsymbol{\pi}}^*_k(\mathbf{s}_k) = L^*_k \mathbf{s}_k + \boldsymbol{\varepsilon}^*_k$. -/
noncomputable def affineOptimalPolicy [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) (s : ι_s → ℝ) : ι_u → ℝ :=
  affineFeedbackGain K 𝒬 𝒜 ℬ R k *ᵥ s + affineFeedforwardBias K 𝒬 b 𝒜 ℬ R k

/-- Definitional formula for `affineOptimalPolicy`. -/
theorem affineOptimalPolicy_def [Fintype ι_u] [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) (s : ι_s → ℝ) :
    affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k s =
      affineFeedbackGain K 𝒬 𝒜 ℬ R k *ᵥ s + affineFeedforwardBias K 𝒬 b 𝒜 ℬ R k := rfl

/-- Quadratic-linear value function at time step $k$:
$V_k(\mathbf{s}) = \mathbf{s}^\top P_k \mathbf{s} + \mathbf{d}_k^\top \mathbf{s} + \delta_k$. -/
noncomputable def affineValueFunction [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_w] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (W : ℕ → Matrix ι_w ι_w ℝ) (k : ℕ) (s : ι_s → ℝ) : ℝ :=
  s ⬝ᵥ (affineRiccatiP K 𝒬 𝒜 ℬ R k *ᵥ s) +
    affineLinearD K 𝒬 b 𝒜 ℬ R k ⬝ᵥ s +
    affineConstDelta K 𝒬 b 𝒜 ℬ 𝒟 R W k

/-- Definitional formula for `affineValueFunction`. -/
theorem affineValueFunction_def [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_w] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (W : ℕ → Matrix ι_w ι_w ℝ) (k : ℕ) (s : ι_s → ℝ) :
    affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W k s =
      s ⬝ᵥ (affineRiccatiP K 𝒬 𝒜 ℬ R k *ᵥ s) +
        affineLinearD K 𝒬 b 𝒜 ℬ R k ⬝ᵥ s +
        affineConstDelta K 𝒬 b 𝒜 ℬ 𝒟 R W k := rfl

/-- Single-step stage cost
$\mathbf{s}_k^\top \mathcal{Q}_k \mathbf{s}_k + \mathbf{b}_k^\top \mathbf{s}_k +
\mathbf{u}_k^\top R_k \mathbf{u}_k$. -/
def affineStageCost [Fintype ι_u] (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) (s : ι_s → ℝ) (u : ι_u → ℝ) : ℝ :=
  s ⬝ᵥ (𝒬 k *ᵥ s) + b k ⬝ᵥ s + u ⬝ᵥ (R k *ᵥ u)

/-- Cumulative finite-horizon pathwise cost
$\sum_{k=0}^{K-1} (\mathbf{s}_k^\top \mathcal{Q}_k \mathbf{s}_k + \mathbf{b}_k^\top \mathbf{s}_k +
\mathbf{u}_k^\top R_k \mathbf{u}_k) +
(\mathbf{s}_K^\top \mathcal{Q}_K \mathbf{s}_K + \mathbf{b}_K^\top \mathbf{s}_K)$. -/
def affineTotalCost [Fintype ι_u] (K : ℕ) (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (s : ℕ → ι_s → ℝ) (u : ℕ → ι_u → ℝ) : ℝ :=
  (∑ k ∈ Finset.range K, affineStageCost 𝒬 b R k (s k) (u k)) +
    (s K ⬝ᵥ (𝒬 K *ᵥ s K) + b K ⬝ᵥ s K)

end AffineRiccatiDefinitions

/-! ### Symmetry, positive semidefiniteness, and Hessian positivity -/

section Positivity

variable {ι_s ι_u : Type*} [Fintype ι_s] [Fintype ι_u] [DecidableEq ι_u]

/-- Every backward Riccati matrix `affineRiccatiP K 𝒬 𝒜 ℬ R k` is symmetric whenever `𝒬 j` is
symmetric for `j ≤ K` and `R j` is symmetric for `j < K`. -/
theorem isSymm_affineRiccatiP (K : ℕ) {𝒬 : ℕ → Matrix ι_s ι_s ℝ}
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    {R : ℕ → Matrix ι_u ι_u ℝ}
    (h𝒬 : ∀ j ≤ K, (𝒬 j).IsSymm) (hR : ∀ j < K, (R j).IsSymm) (k : ℕ) :
    (affineRiccatiP K 𝒬 𝒜 ℬ R k).IsSymm := by
  obtain ⟨rem, hrem⟩ : ∃ rem, K - k = rem := ⟨K - k, rfl⟩
  induction rem generalizing k with
  | zero =>
    rw [affineRiccatiP_of_le K 𝒬 𝒜 ℬ R (Nat.sub_eq_zero_iff_le.mp hrem)]
    exact h𝒬 K le_rfl
  | succ rem ih =>
    have hk : k < K := by omega
    rw [affineRiccatiP_of_lt_eq_riccatiStep K 𝒬 𝒜 ℬ R hk]
    exact Matrix.isSymm_riccatiStep (𝒜 k) (ℬ k) (h𝒬 k (Nat.le_of_lt hk)) (hR k hk)
      (ih (k + 1) (by omega))

/-- Every backward Riccati matrix `affineRiccatiP K 𝒬 𝒜 ℬ R k` is positive semidefinite whenever
`𝒬 j` is positive semidefinite for `j ≤ K` and `R j` is positive definite for `j < K`. -/
theorem posSemidef_affineRiccatiP (K : ℕ) {𝒬 : ℕ → Matrix ι_s ι_s ℝ}
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    {R : ℕ → Matrix ι_u ι_u ℝ}
    (h𝒬 : ∀ j ≤ K, (𝒬 j).PosSemidef) (hR : ∀ j < K, (R j).PosDef) (k : ℕ) :
    (affineRiccatiP K 𝒬 𝒜 ℬ R k).PosSemidef := by
  obtain ⟨rem, hrem⟩ : ∃ rem, K - k = rem := ⟨K - k, rfl⟩
  induction rem generalizing k with
  | zero =>
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp hrem
    rw [affineRiccatiP_of_le K 𝒬 𝒜 ℬ R hk]
    exact h𝒬 K le_rfl
  | succ rem ih =>
    have hk : k < K := by omega
    rw [affineRiccatiP_of_lt_eq_riccatiStep K 𝒬 𝒜 ℬ R hk]
    exact Matrix.posSemidef_riccatiStep (𝒜 k) (ℬ k) (h𝒬 k (Nat.le_of_lt hk)) (hR k hk)
      (ih (k + 1) (by omega))

/-- At every step $k < K$, the control Hessian
$S_k = R_k + \mathcal{B}_k^\top P_{k+1} \mathcal{B}_k$ is strictly positive definite. -/
theorem posDef_affineControlHessian (K : ℕ) {𝒬 : ℕ → Matrix ι_s ι_s ℝ}
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    {R : ℕ → Matrix ι_u ι_u ℝ}
    (h𝒬 : ∀ j ≤ K, (𝒬 j).PosSemidef) (hR : ∀ j < K, (R j).PosDef) {k : ℕ} (hk : k < K) :
    (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k).PosDef :=
  Matrix.posDef_lqrControlHessian (ℬ k) (hR k hk)
    (posSemidef_affineRiccatiP K 𝒜 ℬ h𝒬 hR (k + 1))

end Positivity

/-! ### Pathwise dynamic programming completion of squares -/

section PathwiseCompletionOfSquares

variable {ι_s ι_u ι_w : Type*} [Fintype ι_s] [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_w]

/-- Pathwise zero-mean noise fluctuation term at step $k$:
$2(\mathcal{A}_k \mathbf{s}_k + \mathcal{B}_k \mathbf{u}_k)^\top P_{k+1} \mathcal{D}_k \mathbf{w}_k
+ \mathbf{d}_{k+1}^\top \mathcal{D}_k \mathbf{w}_k +
(\mathbf{w}_k^\top \mathcal{D}_k^\top P_{k+1} \mathcal{D}_k \mathbf{w}_k -
\mathrm{tr}(\mathcal{D}_k^\top P_{k+1} \mathcal{D}_k W_k))$. -/
noncomputable def affineNoiseFluctuation (K : ℕ) (𝒬 : ℕ → Matrix ι_s ι_s ℝ)
    (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    (𝒟 : ℕ → Matrix ι_s ι_w ℝ) (R : ℕ → Matrix ι_u ι_u ℝ)
    (W : ℕ → Matrix ι_w ι_w ℝ) (k : ℕ)
    (sk : ι_s → ℝ) (uk : ι_u → ℝ) (wk : ι_w → ℝ) : ℝ :=
  let Pnext := affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1)
  let dnext := affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1)
  2 * ((𝒜 k *ᵥ sk + ℬ k *ᵥ uk) ⬝ᵥ (Pnext *ᵥ (𝒟 k *ᵥ wk))) +
    dnext ⬝ᵥ (𝒟 k *ᵥ wk) +
    (wk ⬝ᵥ (((𝒟 k)ᵀ * Pnext * 𝒟 k) *ᵥ wk) -
      Matrix.trace ((𝒟 k)ᵀ * Pnext * 𝒟 k * W k))

/-- **Single-step affine-quadratic Bellman completion of squares**: for $k < K$, $R_k \succ 0$,
and $P_{k+1} \succeq 0$, expanding the stage cost plus $V_{k+1}(\mathbf{s}_{k+1})$ along
$\mathbf{s}_{k+1} = \mathcal{A}_k \mathbf{s}_k + \mathcal{B}_k \mathbf{u}_k +
\mathcal{D}_k \mathbf{w}_k$ yields $V_k(\mathbf{s}_k)$, the quadratic control-deviation penalty
$(\mathbf{u}_k - \tilde{\boldsymbol{\pi}}^*_k(\mathbf{s}_k))^\top S_k
(\mathbf{u}_k - \tilde{\boldsymbol{\pi}}^*_k(\mathbf{s}_k))$, and the noise fluctuation term. -/
theorem affineLqr_step_completion_of_squares (K : ℕ) (𝒬 : ℕ → Matrix ι_s ι_s ℝ)
    (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    (𝒟 : ℕ → Matrix ι_s ι_w ℝ) {R : ℕ → Matrix ι_u ι_u ℝ}
    (W : ℕ → Matrix ι_w ι_w ℝ) {k : ℕ} (hk : k < K)
    (hRk : (R k).PosDef) (hPnext : (affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1)).PosSemidef)
    (sk : ι_s → ℝ) (uk : ι_u → ℝ) (wk : ι_w → ℝ) :
    affineStageCost 𝒬 b R k sk uk +
        affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W (k + 1)
          (𝒜 k *ᵥ sk + ℬ k *ᵥ uk + 𝒟 k *ᵥ wk) =
      affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W k sk +
        (uk - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k sk) ⬝ᵥ
          (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k *ᵥ
            (uk - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k sk)) +
        affineNoiseFluctuation K 𝒬 b 𝒜 ℬ 𝒟 R W k sk uk wk := by
  let Pnext := affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1)
  let dnext := affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1)
  let δnext := affineConstDelta K 𝒬 b 𝒜 ℬ 𝒟 R W (k + 1)
  let Sk := affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k
  let ukOpt := affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k sk
  have hPsymm : Pnext.IsSymm := hPnext.isHermitian.isSymm
  have hSpos : Sk.PosDef := Matrix.posDef_lqrControlHessian (ℬ k) hRk hPnext
  have hSsymm : Sk.IsSymm := hSpos.isHermitian.isSymm
  have hSinv_symm : Sk⁻¹.IsSymm := hSsymm.inv
  have hS_mul_inv : Sk * Sk⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Sk ((Matrix.isUnit_iff_isUnit_det Sk).mp hSpos.isUnit)
  let a : ι_u → ℝ := (ℬ k)ᵀ *ᵥ (Pnext *ᵥ (𝒜 k *ᵥ sk))
  let c : ι_u → ℝ := (ℬ k)ᵀ *ᵥ dnext
  have huk_eq : ukOpt = -(Sk⁻¹ *ᵥ a + (1 / 2 : ℝ) • (Sk⁻¹ *ᵥ c)) := by
    dsimp only [ukOpt, Sk, Pnext, dnext, affineOptimalPolicy, affineFeedbackGain,
      affineFeedforwardBias, affineControlHessian, a, c]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.neg_mulVec, neg_smul, neg_add_rev,
      add_comm]
  have hS_mul_ukOpt : Sk *ᵥ ukOpt = -(a + (1 / 2 : ℝ) • c) := by
    rw [huk_eq, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hS_mul_inv, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hS_mul_inv, Matrix.one_mulVec]
  have h_quad_opt : ukOpt ⬝ᵥ (Sk *ᵥ ukOpt) =
      sk ⬝ᵥ (((𝒜 k)ᵀ * Pnext * ℬ k * Sk⁻¹ * (ℬ k)ᵀ * Pnext * 𝒜 k) *ᵥ sk) +
        (((𝒜 k)ᵀ * Pnext * ℬ k * Sk⁻¹ * (ℬ k)ᵀ) *ᵥ dnext) ⬝ᵥ sk +
        (1 / 4 : ℝ) * (dnext ⬝ᵥ ((ℬ k * Sk⁻¹ * (ℬ k)ᵀ) *ᵥ dnext)) := by
    rw [hSsymm.dotProduct_mulVec_comm (x := ukOpt) (y := ukOpt), hS_mul_ukOpt, huk_eq,
      neg_dotProduct_neg, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, dotProduct_comm (Sk⁻¹ *ᵥ a) c, dotProduct_comm (Sk⁻¹ *ᵥ a) a,
      dotProduct_comm (Sk⁻¹ *ᵥ c) c, dotProduct_comm (Sk⁻¹ *ᵥ c) a,
      ← hSinv_symm.dotProduct_mulVec_comm (x := c) (y := a)]
    have haa : a ⬝ᵥ (Sk⁻¹ *ᵥ a) =
        sk ⬝ᵥ (((𝒜 k)ᵀ * Pnext * ℬ k * Sk⁻¹ * (ℬ k)ᵀ * Pnext * 𝒜 k) *ᵥ sk) := by
      dsimp only [a]
      rw [transpose_mulVec_dotProduct (ℬ k), dotProduct_comm (Pnext *ᵥ _),
        hPsymm.dotProduct_mulVec_comm, dotProduct_comm (𝒜 k *ᵥ sk),
        ← transpose_mulVec_dotProduct (𝒜 k), dotProduct_comm]
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hca : c ⬝ᵥ (Sk⁻¹ *ᵥ a) =
        (((𝒜 k)ᵀ * Pnext * ℬ k * Sk⁻¹ * (ℬ k)ᵀ) *ᵥ dnext) ⬝ᵥ sk := by
      dsimp only [a, c]
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [transpose_mulVec_dotProduct (𝒜 k), dotProduct_comm (Pnext *ᵥ _),
        hPsymm.dotProduct_mulVec_comm, dotProduct_comm (ℬ k *ᵥ _),
        ← transpose_mulVec_dotProduct (ℬ k), hSinv_symm.dotProduct_mulVec_comm]
    have hcc : c ⬝ᵥ (Sk⁻¹ *ᵥ c) = dnext ⬝ᵥ ((ℬ k * Sk⁻¹ * (ℬ k)ᵀ) *ᵥ dnext) := by
      dsimp only [c]
      rw [transpose_mulVec_dotProduct (ℬ k)]
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [haa, hca, hcc]; ring
  have h_dev : (uk - ukOpt) ⬝ᵥ (Sk *ᵥ (uk - ukOpt)) =
      uk ⬝ᵥ (R k *ᵥ uk) + uk ⬝ᵥ (((ℬ k)ᵀ * Pnext * ℬ k) *ᵥ uk) +
        2 * ((𝒜 k *ᵥ sk) ⬝ᵥ (Pnext *ᵥ (ℬ k *ᵥ uk))) +
        dnext ⬝ᵥ (ℬ k *ᵥ uk) + ukOpt ⬝ᵥ (Sk *ᵥ ukOpt) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hSsymm.dotProduct_mulVec_comm (x := ukOpt) (y := uk), hS_mul_ukOpt]
    have hSu : uk ⬝ᵥ (Sk *ᵥ uk) = uk ⬝ᵥ (R k *ᵥ uk) + uk ⬝ᵥ (((ℬ k)ᵀ * Pnext * ℬ k) *ᵥ uk) := by
      dsimp only [Sk, affineControlHessian]; rw [Matrix.add_mulVec, dotProduct_add]
    have h1 : uk ⬝ᵥ a = (𝒜 k *ᵥ sk) ⬝ᵥ (Pnext *ᵥ (ℬ k *ᵥ uk)) := by
      dsimp only [a]
      rw [Matrix.dotProduct_mulVec uk (ℬ k)ᵀ _, Matrix.vecMul_transpose,
        hPsymm.dotProduct_mulVec_comm]
    have h2 : uk ⬝ᵥ c = dnext ⬝ᵥ (ℬ k *ᵥ uk) := by
      dsimp only [c]
      rw [Matrix.dotProduct_mulVec uk (ℬ k)ᵀ _, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hSu, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2]; ring
  have h_next :
      (𝒜 k *ᵥ sk + ℬ k *ᵥ uk + 𝒟 k *ᵥ wk) ⬝ᵥ
          (Pnext *ᵥ (𝒜 k *ᵥ sk + ℬ k *ᵥ uk + 𝒟 k *ᵥ wk)) +
        dnext ⬝ᵥ (𝒜 k *ᵥ sk + ℬ k *ᵥ uk + 𝒟 k *ᵥ wk) + δnext =
      sk ⬝ᵥ (((𝒜 k)ᵀ * Pnext * 𝒜 k) *ᵥ sk) +
        2 * ((𝒜 k *ᵥ sk) ⬝ᵥ (Pnext *ᵥ (ℬ k *ᵥ uk))) +
        uk ⬝ᵥ (((ℬ k)ᵀ * Pnext * ℬ k) *ᵥ uk) +
        dnext ⬝ᵥ (𝒜 k *ᵥ sk) + dnext ⬝ᵥ (ℬ k *ᵥ uk) + δnext +
        (2 * ((𝒜 k *ᵥ sk + ℬ k *ᵥ uk) ⬝ᵥ (Pnext *ᵥ (𝒟 k *ᵥ wk))) +
          dnext ⬝ᵥ (𝒟 k *ᵥ wk) +
          wk ⬝ᵥ (((𝒟 k)ᵀ * Pnext * 𝒟 k) *ᵥ wk)) := by
    rw [hPsymm.add_dotProduct_mulVec_add (𝒜 k *ᵥ sk + ℬ k *ᵥ uk) (𝒟 k *ᵥ wk),
      hPsymm.add_dotProduct_mulVec_add (𝒜 k *ᵥ sk) (ℬ k *ᵥ uk),
      dotProduct_add dnext, dotProduct_add dnext,
      ← dotProduct_transpose_mul_mul_mulVec (𝒜 k) Pnext sk,
      ← dotProduct_transpose_mul_mul_mulVec (ℬ k) Pnext uk,
      ← dotProduct_transpose_mul_mul_mulVec (𝒟 k) Pnext wk]
    ring
  have h_Vk : affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W k sk =
      sk ⬝ᵥ (𝒬 k *ᵥ sk) + sk ⬝ᵥ (((𝒜 k)ᵀ * Pnext * 𝒜 k) *ᵥ sk) -
        sk ⬝ᵥ (((𝒜 k)ᵀ * Pnext * ℬ k * Sk⁻¹ * (ℬ k)ᵀ * Pnext * 𝒜 k) *ᵥ sk) +
        (b k ⬝ᵥ sk + ((𝒜 k)ᵀ *ᵥ dnext) ⬝ᵥ sk -
          (((𝒜 k)ᵀ * Pnext * ℬ k * Sk⁻¹ * (ℬ k)ᵀ) *ᵥ dnext) ⬝ᵥ sk) +
        (δnext + Matrix.trace ((𝒟 k)ᵀ * Pnext * 𝒟 k * W k) -
          (1 / 4 : ℝ) * (dnext ⬝ᵥ ((ℬ k * Sk⁻¹ * (ℬ k)ᵀ) *ᵥ dnext))) := by
    rw [affineValueFunction_def, affineRiccatiP_of_lt K 𝒬 𝒜 ℬ R hk,
      affineLinearD_of_lt K 𝒬 b 𝒜 ℬ R hk, affineConstDelta_of_lt K 𝒬 b 𝒜 ℬ 𝒟 R W hk]
    change sk ⬝ᵥ ((𝒬 k + (𝒜 k)ᵀ * Pnext * 𝒜 k -
        (𝒜 k)ᵀ * Pnext * ℬ k * Sk⁻¹ * (ℬ k)ᵀ * Pnext * 𝒜 k) *ᵥ sk) +
      (b k + (𝒜 k)ᵀ *ᵥ dnext -
        ((𝒜 k)ᵀ * Pnext * ℬ k * Sk⁻¹ * (ℬ k)ᵀ) *ᵥ dnext) ⬝ᵥ sk +
      (δnext + Matrix.trace ((𝒟 k)ᵀ * Pnext * 𝒟 k * W k) -
        (1 / 4 : ℝ) * (dnext ⬝ᵥ ((ℬ k * Sk⁻¹ * (ℬ k)ᵀ) *ᵥ dnext))) = _
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      sub_dotProduct, add_dotProduct]
  have h_At_d : ((𝒜 k)ᵀ *ᵥ dnext) ⬝ᵥ sk = dnext ⬝ᵥ (𝒜 k *ᵥ sk) := by
    rw [dotProduct_comm ((𝒜 k)ᵀ *ᵥ dnext) sk, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm]
  dsimp only [affineStageCost, affineValueFunction, affineNoiseFluctuation]
  change sk ⬝ᵥ (𝒬 k *ᵥ sk) + b k ⬝ᵥ sk + uk ⬝ᵥ (R k *ᵥ uk) +
      ((𝒜 k *ᵥ sk + ℬ k *ᵥ uk + 𝒟 k *ᵥ wk) ⬝ᵥ
          (Pnext *ᵥ (𝒜 k *ᵥ sk + ℬ k *ᵥ uk + 𝒟 k *ᵥ wk)) +
        dnext ⬝ᵥ (𝒜 k *ᵥ sk + ℬ k *ᵥ uk + 𝒟 k *ᵥ wk) + δnext) =
    affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W k sk +
      (uk - ukOpt) ⬝ᵥ (Sk *ᵥ (uk - ukOpt)) +
      (2 * ((𝒜 k *ᵥ sk + ℬ k *ᵥ uk) ⬝ᵥ (Pnext *ᵥ (𝒟 k *ᵥ wk))) +
        dnext ⬝ᵥ (𝒟 k *ᵥ wk) +
        (wk ⬝ᵥ (((𝒟 k)ᵀ * Pnext * 𝒟 k) *ᵥ wk) -
          Matrix.trace ((𝒟 k)ᵀ * Pnext * 𝒟 k * W k)))
  rw [h_next, h_Vk, h_dev, h_quad_opt, h_At_d]
  ring

/-- **Finite-horizon pathwise completion-of-squares identity**: along any trajectory `(s, u, w)`
satisfying `s (k + 1) = 𝒜 k *ᵥ s k + ℬ k *ᵥ u k + 𝒟 k *ᵥ w k` for `k < K`, the cumulative cost
equals `V₀(s₀)` plus the sum of quadratic control-deviation penalties plus the sum of pathwise
noise fluctuation terms. -/
theorem affineLqr_pathwise_completion_of_squares (K : ℕ) {𝒬 : ℕ → Matrix ι_s ι_s ℝ}
    (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    (𝒟 : ℕ → Matrix ι_s ι_w ℝ) {R : ℕ → Matrix ι_u ι_u ℝ}
    (W : ℕ → Matrix ι_w ι_w ℝ)
    (h𝒬 : ∀ j ≤ K, (𝒬 j).PosSemidef) (hR : ∀ j < K, (R j).PosDef)
    (s : ℕ → ι_s → ℝ) (u : ℕ → ι_u → ℝ) (w : ℕ → ι_w → ℝ)
    (hdyn : ∀ k < K, s (k + 1) = 𝒜 k *ᵥ s k + ℬ k *ᵥ u k + 𝒟 k *ᵥ w k) :
    affineTotalCost K 𝒬 b R s u =
      affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W 0 (s 0) +
        (∑ k ∈ Finset.range K,
          (u k - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k)) ⬝ᵥ
            (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k *ᵥ
              (u k - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k)))) +
        ∑ k ∈ Finset.range K,
          affineNoiseFluctuation K 𝒬 b 𝒜 ℬ 𝒟 R W k (s k) (u k) (w k) := by
  have hstep : ∀ k ∈ Finset.range K,
      affineStageCost 𝒬 b R k (s k) (u k) =
        (affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W k (s k) -
            affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W (k + 1) (s (k + 1))) +
          (u k - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k)) ⬝ᵥ
            (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k *ᵥ
              (u k - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k))) +
          affineNoiseFluctuation K 𝒬 b 𝒜 ℬ 𝒟 R W k (s k) (u k) (w k) := fun k hk ↦ by
    have hk' : k < K := Finset.mem_range.mp hk
    have hcomp := affineLqr_step_completion_of_squares K 𝒬 b 𝒜 ℬ 𝒟 W hk' (hR k hk')
      (posSemidef_affineRiccatiP K 𝒜 ℬ h𝒬 hR (k + 1)) (s k) (u k) (w k)
    rw [← hdyn k hk'] at hcomp
    linarith
  have htele : ∀ M ≤ K,
      (∑ k ∈ Finset.range M,
          (affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W k (s k) -
            affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W (k + 1) (s (k + 1)))) =
        affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W 0 (s 0) -
          affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W M (s M) := by
    intro M hMK
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hMK)]
      ring
  have hVK : affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W K (s K) =
      s K ⬝ᵥ (𝒬 K *ᵥ s K) + b K ⬝ᵥ s K := by
    simp [affineValueFunction]
  rw [affineTotalCost, Finset.sum_congr rfl hstep]
  simp only [Finset.sum_add_distrib]
  rw [htele K le_rfl, hVK]
  ring

end PathwiseCompletionOfSquares

/-! ### Section 3.2 (Proposition 1): Stochastic dynamic programming optimality -/

section StochasticOptimality

open MeasureTheory ProbabilityTheory

variable {ι_s ι_u ι_w : Type*} [Fintype ι_s] [Fintype ι_u] [Fintype ι_w]

/-- Closed-loop stochastic state trajectory generated by a state-feedback policy
$\boldsymbol{\pi}_k : \mathbb{R}^{\iota_s} \to \mathbb{R}^{\iota_u}$ from initial state
$\mathbf{s}_0$ under noise sequence $\mathbf{w}_k$. -/
def affineStochasticState {Ω : Type*} (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (s₀ : ι_s → ℝ) (π : ℕ → (ι_s → ℝ) → (ι_u → ℝ))
    (w : ℕ → Ω → ι_w → ℝ) : ℕ → Ω → ι_s → ℝ
  | 0 => fun _ ↦ s₀
  | k + 1 => fun ω ↦
    let sk := affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω
    𝒜 k *ᵥ sk + ℬ k *ᵥ π k sk + 𝒟 k *ᵥ w k ω

/-- At step $0$, `affineStochasticState` equals the deterministic initial state `s₀`. -/
@[simp, grind =]
lemma affineStochasticState_zero {Ω : Type*} (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (s₀ : ι_s → ℝ) (π : ℕ → (ι_s → ℝ) → (ι_u → ℝ))
    (w : ℕ → Ω → ι_w → ℝ) (ω : Ω) :
    affineStochasticState 𝒜 ℬ 𝒟 s₀ π w 0 ω = s₀ := rfl

/-- One-step state transition for `affineStochasticState` at step $k + 1$. -/
@[simp, grind =]
lemma affineStochasticState_succ {Ω : Type*} (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (s₀ : ι_s → ℝ) (π : ℕ → (ι_s → ℝ) → (ι_u → ℝ))
    (w : ℕ → Ω → ι_w → ℝ) (k : ℕ) (ω : Ω) :
    affineStochasticState 𝒜 ℬ 𝒟 s₀ π w (k + 1) ω =
      𝒜 k *ᵥ affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω +
        ℬ k *ᵥ π k (affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω) +
        𝒟 k *ᵥ w k ω := rfl

/-- Closed-loop stochastic control process
$\mathbf{u}_k(\omega) = \boldsymbol{\pi}_k(\mathbf{s}_k(\omega))$. -/
def affineStochasticControl {Ω : Type*} (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (s₀ : ι_s → ℝ) (π : ℕ → (ι_s → ℝ) → (ι_u → ℝ))
    (w : ℕ → Ω → ι_w → ℝ) (k : ℕ) (ω : Ω) : ι_u → ℝ :=
  π k (affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω)

/-- Definitional evaluation of `affineStochasticControl`. -/
theorem affineStochasticControl_def {Ω : Type*} (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (s₀ : ι_s → ℝ) (π : ℕ → (ι_s → ℝ) → (ι_u → ℝ))
    (w : ℕ → Ω → ι_w → ℝ) (k : ℕ) (ω : Ω) :
    affineStochasticControl 𝒜 ℬ 𝒟 s₀ π w k ω =
      π k (affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω) := rfl

private lemma integrable_quad_of_memLp {Ω ι : Type*} [Fintype ι] [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (M : Matrix ι ι ℝ) {x : Ω → ι → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 ℙ) :
    Integrable (fun ω ↦ x ω ⬝ᵥ (M *ᵥ x ω)) ℙ := by
  have hsum : (fun ω ↦ x ω ⬝ᵥ (M *ᵥ x ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (x ω i * x ω j) := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact integrable_finset_sum' Finset.univ
    (fun i ω ↦ ∑ j : ι, M i j * (x ω i * x ω j)) fun i _ ↦
    integrable_finset_sum' Finset.univ (fun j ω ↦ M i j * (x ω i * x ω j)) fun j _ ↦
      ((hx i).integrable_mul (hx j)).const_mul (M i j)

private lemma integrable_linear_of_memLp {Ω ι : Type*} [Fintype ι] [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (v : ι → ℝ) {x : Ω → ι → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 ℙ) :
    Integrable (fun ω ↦ v ⬝ᵥ x ω) ℙ :=
  integrable_finset_sum' Finset.univ (fun i ω ↦ v i * x ω i) fun i _ ↦
    ((hx i).integrable one_le_two).const_mul (v i)

private lemma integrable_bilinear_of_memLp {Ω ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] (M : Matrix ι₁ ι₂ ℝ)
    {x : Ω → ι₁ → ℝ} {y : Ω → ι₂ → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 ℙ) (hy : ∀ j, MemLp (fun ω ↦ y ω j) 2 ℙ) :
    Integrable (fun ω ↦ x ω ⬝ᵥ (M *ᵥ y ω)) ℙ := by
  have hsum : (fun ω ↦ x ω ⬝ᵥ (M *ᵥ y ω)) =
      fun ω ↦ ∑ i : ι₁, ∑ j : ι₂, M i j * (x ω i * y ω j) := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact integrable_finset_sum' Finset.univ
    (fun i ω ↦ ∑ j : ι₂, M i j * (x ω i * y ω j)) fun i _ ↦
    integrable_finset_sum' Finset.univ (fun j ω ↦ M i j * (x ω i * y ω j)) fun j _ ↦
      ((hx i).integrable_mul (hy j)).const_mul (M i j)

private lemma memLp_matrix_mulVec {Ω ι₁ ι₂ : Type*} [Fintype ι₂]
    [MeasureSpace Ω]
    (M : Matrix ι₁ ι₂ ℝ) {x : Ω → ι₂ → ℝ}
    (hx : ∀ j, MemLp (fun ω ↦ x ω j) 2 ℙ) (i : ι₁) :
    MemLp (fun ω ↦ (M *ᵥ x ω) i) 2 ℙ := by
  have hsum : (fun ω ↦ (M *ᵥ x ω) i) = fun ω ↦ ∑ j : ι₂, M i j • x ω j := by
    funext ω; simp [Matrix.mulVec, dotProduct, smul_eq_mul]
  rw [hsum]
  exact memLp_finset_sum' Finset.univ (fun j ω ↦ M i j • x ω j) fun j _ ↦
    (hx j).const_smul (M i j)

private lemma measurable_matrix_mulVec {ι₁ ι₂ : Type*} [Fintype ι₂] (M : Matrix ι₁ ι₂ ℝ) :
    Measurable fun x : ι₂ → ℝ ↦ M *ᵥ x :=
  Measurable.of_eval fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.measurable_sum Finset.univ (f := fun j (x : ι₂ → ℝ) ↦ M i j * x j) fun j _ ↦
        measurable_const.mul (measurable_pi_apply j)

/-- Under centered square-integrable noise $\mathbf{w}_k$ with covariance $W_k$ independent of
$(\mathbf{s}_k, \mathbf{u}_k)$, the pathwise noise fluctuation term has zero expectation. -/
theorem integral_affineNoiseFluctuation_eq_zero [DecidableEq ι_u] {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (K : ℕ) (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ)
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    (𝒟 : ℕ → Matrix ι_s ι_w ℝ) (R : ℕ → Matrix ι_u ι_u ℝ)
    (W : ℕ → Matrix ι_w ι_w ℝ) (k : ℕ)
    {sk : Ω → ι_s → ℝ} {uk : Ω → ι_u → ℝ} {wk : Ω → ι_w → ℝ}
    (hsk : ∀ i, MemLp (fun ω ↦ sk ω i) 2 ℙ)
    (huk : ∀ i, MemLp (fun ω ↦ uk ω i) 2 ℙ)
    (hwk : ∀ i, MemLp (fun ω ↦ wk ω i) 2 ℙ)
    (hindep : IndepFun (fun ω ↦ (sk ω, uk ω)) wk ℙ)
    (hw_mean : ∀ i, ∫ ω, wk ω i ∂ℙ = 0)
    (hw_cov : ∀ i j, ∫ ω, wk ω i * wk ω j ∂ℙ = W k i j) :
    ∫ ω, affineNoiseFluctuation K 𝒬 b 𝒜 ℬ 𝒟 R W k (sk ω) (uk ω) (wk ω) ∂ℙ = 0 := by
  let Pnext := affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1)
  let dnext := affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1)
  let z : Ω → ι_s → ℝ := fun ω ↦ 𝒜 k *ᵥ sk ω + ℬ k *ᵥ uk ω
  have hz_memLp : ∀ i, MemLp (fun ω ↦ z ω i) 2 ℙ := fun i ↦
    (memLp_matrix_mulVec (𝒜 k) hsk i).add (memLp_matrix_mulVec (ℬ k) huk i)
  have hDw_memLp : ∀ i, MemLp (fun ω ↦ (𝒟 k *ᵥ wk ω) i) 2 ℙ := fun i ↦
    memLp_matrix_mulVec (𝒟 k) hwk i
  have h1_int : Integrable (fun ω ↦ 2 * (z ω ⬝ᵥ (Pnext *ᵥ (𝒟 k *ᵥ wk ω)))) ℙ :=
    (integrable_bilinear_of_memLp Pnext hz_memLp hDw_memLp).const_mul 2
  have h2_int : Integrable (fun ω ↦ dnext ⬝ᵥ (𝒟 k *ᵥ wk ω)) ℙ :=
    integrable_linear_of_memLp dnext hDw_memLp
  have h3_int : Integrable
      (fun ω ↦ wk ω ⬝ᵥ (((𝒟 k)ᵀ * Pnext * 𝒟 k) *ᵥ wk ω) -
        Matrix.trace ((𝒟 k)ᵀ * Pnext * 𝒟 k * W k)) ℙ :=
    (integrable_quad_of_memLp ((𝒟 k)ᵀ * Pnext * 𝒟 k) hwk).sub (integrable_const _)
  have h1_zero : ∫ ω, 2 * (z ω ⬝ᵥ (Pnext *ᵥ (𝒟 k *ᵥ wk ω))) ∂ℙ = 0 := by
    have hsum : (fun ω ↦ z ω ⬝ᵥ (Pnext *ᵥ (𝒟 k *ᵥ wk ω))) =
        fun ω ↦ ∑ i : ι_s, ∑ j : ι_w, (Pnext * 𝒟 k) i j * (z ω i * wk ω j) := by
      funext ω
      rw [Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_eq : (∫ ω, ∑ i : ι_s, ∑ j : ι_w, (Pnext * 𝒟 k) i j * (z ω i * wk ω j) ∂ℙ) =
        ∑ i : ι_s, ∑ j : ι_w, (Pnext * 𝒟 k) i j * ∫ ω, z ω i * wk ω j ∂ℙ := by
      rw [integral_finset_sum' Finset.univ
        (fun i ω ↦ ∑ j : ι_w, (Pnext * 𝒟 k) i j * (z ω i * wk ω j)) fun i _ ↦
        integrable_finset_sum' Finset.univ (fun j ω ↦ (Pnext * 𝒟 k) i j * (z ω i * wk ω j))
          fun j _ ↦ ((hz_memLp i).integrable_mul (hwk j)).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum' Finset.univ (fun j ω ↦ (Pnext * 𝒟 k) i j * (z ω i * wk ω j))
        fun j _ ↦ ((hz_memLp i).integrable_mul (hwk j)).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
    rw [MeasureTheory.integral_const_mul, hsum, hsum_eq]
    have hprod : ∀ i j, ∫ ω, z ω i * wk ω j ∂ℙ = 0 := fun i j ↦ by
      have hφ : Measurable (fun p : (ι_s → ℝ) × (ι_u → ℝ) ↦ (𝒜 k *ᵥ p.1 + ℬ k *ᵥ p.2) i) :=
        (measurable_pi_apply i).comp
          (((measurable_matrix_mulVec (𝒜 k)).comp measurable_fst).add
            ((measurable_matrix_mulVec (ℬ k)).comp measurable_snd))
      have hind_ij : IndepFun (fun ω ↦ z ω i) (fun ω ↦ wk ω j) ℙ :=
        hindep.comp hφ (measurable_pi_apply j)
      rw [hind_ij.integral_fun_mul_eq_mul_integral
        ((hz_memLp i).integrable one_le_two).aestronglyMeasurable
        ((hwk j).integrable one_le_two).aestronglyMeasurable, hw_mean j, mul_zero]
    simp [hprod]
  have h2_zero : ∫ ω, dnext ⬝ᵥ (𝒟 k *ᵥ wk ω) ∂ℙ = 0 := by
    have hsum : (fun ω ↦ dnext ⬝ᵥ (𝒟 k *ᵥ wk ω)) =
        fun ω ↦ ∑ j : ι_w, ((𝒟 k)ᵀ *ᵥ dnext) j * wk ω j := by
      funext ω
      rw [← transpose_mulVec_dotProduct (𝒟 k)]
      rfl
    rw [hsum, integral_finset_sum' Finset.univ (fun j ω ↦ ((𝒟 k)ᵀ *ᵥ dnext) j * wk ω j)
      fun j _ ↦ ((hwk j).integrable one_le_two).const_mul _]
    simp [MeasureTheory.integral_const_mul, hw_mean]
  have h3_zero : ∫ ω, (wk ω ⬝ᵥ (((𝒟 k)ᵀ * Pnext * 𝒟 k) *ᵥ wk ω) -
      Matrix.trace ((𝒟 k)ᵀ * Pnext * 𝒟 k * W k)) ∂ℙ = 0 := by
    let M := (𝒟 k)ᵀ * Pnext * 𝒟 k
    have hsum : (fun ω ↦ wk ω ⬝ᵥ (M *ᵥ wk ω)) =
        fun ω ↦ ∑ i : ι_w, ∑ j : ι_w, M i j * (wk ω i * wk ω j) := by
      funext ω
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hWsymm : ∀ i j, W k j i = W k i j := fun i j ↦ by
      rw [← hw_cov j i, ← hw_cov i j]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
    have hsum_eq : (∫ ω, ∑ i : ι_w, ∑ j : ι_w, M i j * (wk ω i * wk ω j) ∂ℙ) =
        ∑ i : ι_w, ∑ j : ι_w, M i j * ∫ ω, wk ω i * wk ω j ∂ℙ := by
      rw [integral_finset_sum' Finset.univ
        (fun i ω ↦ ∑ j : ι_w, M i j * (wk ω i * wk ω j)) fun i _ ↦
        integrable_finset_sum' Finset.univ (fun j ω ↦ M i j * (wk ω i * wk ω j))
          fun j _ ↦ ((hwk i).integrable_mul (hwk j)).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum' Finset.univ (fun j ω ↦ M i j * (wk ω i * wk ω j))
        fun j _ ↦ ((hwk i).integrable_mul (hwk j)).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
    rw [MeasureTheory.integral_sub (integrable_quad_of_memLp M hwk) (integrable_const _),
      hsum, hsum_eq, MeasureTheory.integral_const, probReal_univ, one_smul]
    simp only [hw_cov]
    rw [dotProduct_mulVec_eq_trace_mul M (W k) hWsymm, sub_self]
  let g₁ : Ω → ℝ := fun ω ↦ 2 * (z ω ⬝ᵥ (Pnext *ᵥ (𝒟 k *ᵥ wk ω)))
  let g₂ : Ω → ℝ := fun ω ↦ dnext ⬝ᵥ (𝒟 k *ᵥ wk ω)
  let g₃ : Ω → ℝ := fun ω ↦ wk ω ⬝ᵥ (((𝒟 k)ᵀ * Pnext * 𝒟 k) *ᵥ wk ω) -
    Matrix.trace ((𝒟 k)ᵀ * Pnext * 𝒟 k * W k)
  change ∫ ω, (g₁ ω + g₂ ω + g₃ ω) ∂ℙ = 0
  rw [MeasureTheory.integral_add (f := fun ω ↦ g₁ ω + g₂ ω) (g := g₃) (h1_int.add h2_int) h3_int,
    MeasureTheory.integral_add (f := g₁) (g := g₂) h1_int h2_int, h1_zero, h2_zero, h3_zero]
  ring

/-- **Expected cost identity for any causal square-integrable control process**: for any
non-anticipative process `(s, u)` driven by centered noise `w` with covariance `W`,
$\mathbb{E}[\tilde{J}] = V_0(\mathbf{s}_0) + \sum_{k=0}^{K-1}
\mathbb{E}[(\mathbf{u}_k - \tilde{\boldsymbol{\pi}}^*_k(\mathbf{s}_k))^\top S_k
(\mathbf{u}_k - \tilde{\boldsymbol{\pi}}^*_k(\mathbf{s}_k))]$. -/
theorem proposition1_affineLqr_expectedCost_eq [DecidableEq ι_u] {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (K : ℕ) {𝒬 : ℕ → Matrix ι_s ι_s ℝ} (b : ℕ → ι_s → ℝ)
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    (𝒟 : ℕ → Matrix ι_s ι_w ℝ) {R : ℕ → Matrix ι_u ι_u ℝ}
    (W : ℕ → Matrix ι_w ι_w ℝ)
    (h𝒬 : ∀ j ≤ K, (𝒬 j).PosSemidef) (hR : ∀ j < K, (R j).PosDef)
    (s₀ : ι_s → ℝ) (s : ℕ → Ω → ι_s → ℝ) (u : ℕ → Ω → ι_u → ℝ) (w : ℕ → Ω → ι_w → ℝ)
    (hs₀ : ∀ ω, s 0 ω = s₀)
    (hdyn : ∀ k < K, ∀ ω, s (k + 1) ω = 𝒜 k *ᵥ s k ω + ℬ k *ᵥ u k ω + 𝒟 k *ᵥ w k ω)
    (hs_memLp : ∀ k ≤ K, ∀ i, MemLp (fun ω ↦ s k ω i) 2 ℙ)
    (hu_memLp : ∀ k < K, ∀ i, MemLp (fun ω ↦ u k ω i) 2 ℙ)
    (hw_memLp : ∀ k < K, ∀ i, MemLp (fun ω ↦ w k ω i) 2 ℙ)
    (hcausal : ∀ k < K, IndepFun (fun ω ↦ (s k ω, u k ω)) (w k) ℙ)
    (hw_mean : ∀ k < K, ∀ i, ∫ ω, w k ω i ∂ℙ = 0)
    (hw_cov : ∀ k < K, ∀ i j, ∫ ω, w k ω i * w k ω j ∂ℙ = W k i j) :
    ∫ ω, affineTotalCost K 𝒬 b R (fun k ↦ s k ω) (fun k ↦ u k ω) ∂ℙ =
      affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W 0 s₀ +
        ∑ k ∈ Finset.range K,
          ∫ ω, (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω)) ⬝ᵥ
            (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k *ᵥ
              (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω))) ∂ℙ := by
  have hpath : (fun ω ↦ affineTotalCost K 𝒬 b R (fun k ↦ s k ω) (fun k ↦ u k ω)) =
      fun ω ↦ affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W 0 s₀ +
        (∑ k ∈ Finset.range K,
          (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω)) ⬝ᵥ
            (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k *ᵥ
              (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω)))) +
        ∑ k ∈ Finset.range K,
          affineNoiseFluctuation K 𝒬 b 𝒜 ℬ 𝒟 R W k (s k ω) (u k ω) (w k ω) := by
    funext ω
    rw [affineLqr_pathwise_completion_of_squares K b 𝒜 ℬ 𝒟 W h𝒬 hR
      (fun k ↦ s k ω) (fun k ↦ u k ω) (fun k ↦ w k ω) (fun k hk ↦ hdyn k hk ω), hs₀ ω]
  have hdev_memLp : ∀ k < K, ∀ i,
      MemLp (fun ω ↦ (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω)) i) 2 ℙ := fun k hk i ↦
    (hu_memLp k hk i).sub
      ((memLp_matrix_mulVec _ (hs_memLp k (Nat.le_of_lt hk)) i).add (memLp_const _))
  have hdev_int : ∀ k ∈ Finset.range K,
      Integrable (fun ω ↦ (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω)) ⬝ᵥ
        (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k *ᵥ
          (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω)))) ℙ := fun k hk ↦
    integrable_quad_of_memLp _ (hdev_memLp k (Finset.mem_range.mp hk))
  have hfluct_int : ∀ k ∈ Finset.range K,
      Integrable (fun ω ↦
        affineNoiseFluctuation K 𝒬 b 𝒜 ℬ 𝒟 R W k (s k ω) (u k ω) (w k ω)) ℙ := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    let Pnext := affineRiccatiP K 𝒬 𝒜 ℬ R (k + 1)
    let dnext := affineLinearD K 𝒬 b 𝒜 ℬ R (k + 1)
    have hz : ∀ i, MemLp (fun ω ↦ (𝒜 k *ᵥ s k ω + ℬ k *ᵥ u k ω) i) 2 ℙ := fun i ↦
      (memLp_matrix_mulVec (𝒜 k) (hs_memLp k (Nat.le_of_lt hk')) i).add
        (memLp_matrix_mulVec (ℬ k) (hu_memLp k hk') i)
    have hDw : ∀ i, MemLp (fun ω ↦ (𝒟 k *ᵥ w k ω) i) 2 ℙ := fun i ↦
      memLp_matrix_mulVec (𝒟 k) (hw_memLp k hk') i
    exact (((integrable_bilinear_of_memLp Pnext hz hDw).const_mul 2).add
      (integrable_linear_of_memLp dnext hDw)).add
      ((integrable_quad_of_memLp ((𝒟 k)ᵀ * Pnext * 𝒟 k) (hw_memLp k hk')).sub
        (integrable_const _))
  let f₀ : Ω → ℝ := fun _ ↦ affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W 0 s₀
  let f₁ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range K,
    (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω)) ⬝ᵥ
      (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k *ᵥ
        (u k ω - affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k (s k ω)))
  let f₂ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range K,
    affineNoiseFluctuation K 𝒬 b 𝒜 ℬ 𝒟 R W k (s k ω) (u k ω) (w k ω)
  have hf₀ : Integrable f₀ ℙ := integrable_const _
  have hf₁ : Integrable f₁ ℙ := integrable_finset_sum' (Finset.range K) _ hdev_int
  have hf₂ : Integrable f₂ ℙ := integrable_finset_sum' (Finset.range K) _ hfluct_int
  rw [hpath,
    MeasureTheory.integral_add (f := fun ω ↦ f₀ ω + f₁ ω) (g := f₂) (hf₀.add hf₁) hf₂,
    MeasureTheory.integral_add (f := f₀) (g := f₁) hf₀ hf₁,
    MeasureTheory.integral_const, probReal_univ, one_smul,
    integral_finset_sum' (Finset.range K) _ hdev_int,
    integral_finset_sum' (Finset.range K) _ hfluct_int]
  have hfluct_zero : (∑ k ∈ Finset.range K,
      ∫ ω, affineNoiseFluctuation K 𝒬 b 𝒜 ℬ 𝒟 R W k (s k ω) (u k ω) (w k ω) ∂ℙ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      exact integral_affineNoiseFluctuation_eq_zero K 𝒬 b 𝒜 ℬ 𝒟 R W k
        (hs_memLp k (Nat.le_of_lt hk')) (hu_memLp k hk') (hw_memLp k hk')
        (hcausal k hk') (hw_mean k hk') (hw_cov k hk')
  rw [hfluct_zero, add_zero]

private lemma affineStochasticState_factors_past {Ω : Type*}
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (s₀ : ι_s → ℝ) (π : ℕ → (ι_s → ℝ) → (ι_u → ℝ)) (k : ℕ)
    (hπ : ∀ j < k, Measurable (π j)) :
    ∃ Φ : (Fin k → ι_w → ℝ) → ι_s → ℝ,
      Measurable Φ ∧
      ∀ (w : ℕ → Ω → ι_w → ℝ) (ω : Ω),
        affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω = Φ (fun j ↦ w j.1 ω) := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ s₀, measurable_const, fun _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨Φk, hΦk_meas, hΦk_eq⟩ := ih fun j hj ↦ hπ j (Nat.lt_succ_of_lt hj)
    have hprev : Measurable (fun hist : Fin (k + 1) → ι_w → ℝ ↦
        fun j : Fin k ↦ hist (Fin.castSucc j)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castSucc j)
    have hcurr : Measurable (fun hist : Fin (k + 1) → ι_w → ℝ ↦ hist (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    have hsk : Measurable (fun hist : Fin (k + 1) → ι_w → ℝ ↦
        Φk (fun j : Fin k ↦ hist (Fin.castSucc j))) := hΦk_meas.comp hprev
    have huk : Measurable (fun hist : Fin (k + 1) → ι_w → ℝ ↦
        π k (Φk (fun j : Fin k ↦ hist (Fin.castSucc j)))) :=
      (hπ k (Nat.lt_succ_self k)).comp hsk
    refine ⟨fun hist ↦
      let sk := Φk (fun j : Fin k ↦ hist (Fin.castSucc j))
      𝒜 k *ᵥ sk + ℬ k *ᵥ π k sk + 𝒟 k *ᵥ hist (Fin.last k), ?_, ?_⟩
    · exact (((measurable_matrix_mulVec (𝒜 k)).comp hsk).add
        ((measurable_matrix_mulVec (ℬ k)).comp huk)).add
        ((measurable_matrix_mulVec (𝒟 k)).comp hcurr)
    · intro w ω
      rw [affineStochasticState_succ, hΦk_eq w ω]
      rfl

private lemma affineStochasticState_causal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (s₀ : ι_s → ℝ) (π : ℕ → (ι_s → ℝ) → (ι_u → ℝ))
    (w : ℕ → Ω → ι_w → ℝ) (hw_meas : ∀ j, Measurable (w j))
    (hw_indep : iIndepFun w μ) (k : ℕ) (hπ : ∀ j ≤ k, Measurable (π j)) :
    IndepFun
      (fun ω ↦ (affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω,
        affineStochasticControl 𝒜 ℬ 𝒟 s₀ π w k ω))
      (w k) μ := by
  obtain ⟨Φk, hΦk_meas, hΦk_eq⟩ :=
    affineStochasticState_factors_past 𝒜 ℬ 𝒟 s₀ π k fun j hj ↦ hπ j (Nat.le_of_lt hj)
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hind_finset := hw_indep.indepFun_finset (Finset.range k) ({k} : Finset ℕ) hdisj hw_meas
  have h_eval_k : Measurable (fun f : ({k} : Finset ℕ) → ι_w → ℝ ↦
      f ⟨k, Finset.mem_singleton_self k⟩) :=
    measurable_pi_apply _
  have h_to_fin : Measurable (fun f : (Finset.range k) → ι_w → ℝ ↦
      fun j : Fin k ↦ f ⟨j.1, Finset.mem_range.mpr j.2⟩) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  have h_pair : Measurable (fun f : (Finset.range k) → ι_w → ℝ ↦
      let hist := fun j : Fin k ↦ f ⟨j.1, Finset.mem_range.mpr j.2⟩
      (Φk hist, π k (Φk hist))) :=
    (hΦk_meas.comp h_to_fin).prodMk (((hπ k le_rfl).comp hΦk_meas).comp h_to_fin)
  have hcomp := hind_finset.comp h_pair h_eval_k
  have heq : (fun f : (Finset.range k) → ι_w → ℝ ↦
        let hist := fun j : Fin k ↦ f ⟨j.1, Finset.mem_range.mpr j.2⟩
        (Φk hist, π k (Φk hist))) ∘
      (fun ω (j : Finset.range k) ↦ w j.1 ω) =
      fun ω ↦ (affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω,
        affineStochasticControl 𝒜 ℬ 𝒟 s₀ π w k ω) := by
    funext ω
    simp only [Function.comp_apply, affineStochasticControl_def]
    rw [hΦk_eq w ω]
  rwa [heq] at hcomp

private lemma affineOptimalPolicy_measurable [DecidableEq ι_u] (K : ℕ)
    (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) :
    Measurable (affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k) :=
  ((measurable_matrix_mulVec (affineFeedbackGain K 𝒬 𝒜 ℬ R k)).add measurable_const)

private lemma affineOptimalPolicy_memLp [DecidableEq ι_u] {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (K : ℕ) (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (b : ℕ → ι_s → ℝ)
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    (𝒟 : ℕ → Matrix ι_s ι_w ℝ) (R : ℕ → Matrix ι_u ι_u ℝ)
    (s₀ : ι_s → ℝ) (w : ℕ → Ω → ι_w → ℝ)
    (hw_memLp : ∀ k < K, ∀ i, MemLp (fun ω ↦ w k ω i) 2 ℙ) :
    ∀ k ≤ K, ∀ i,
      MemLp (fun ω ↦ affineStochasticState 𝒜 ℬ 𝒟 s₀
        (affineOptimalPolicy K 𝒬 b 𝒜 ℬ R) w k ω i) 2 ℙ := by
  intro k hk i
  induction k generalizing i with
  | zero =>
    simp only [affineStochasticState_zero]
    exact memLp_const _
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    have hsk : ∀ j, MemLp (fun ω ↦ affineStochasticState 𝒜 ℬ 𝒟 s₀
        (affineOptimalPolicy K 𝒬 b 𝒜 ℬ R) w k ω j) 2 ℙ := fun j ↦
      ih (Nat.le_of_lt hk_lt) j
    have huk : ∀ j, MemLp (fun ω ↦ affineOptimalPolicy K 𝒬 b 𝒜 ℬ R k
        (affineStochasticState 𝒜 ℬ 𝒟 s₀ (affineOptimalPolicy K 𝒬 b 𝒜 ℬ R) w k ω) j) 2 ℙ :=
      fun j ↦ (memLp_matrix_mulVec _ hsk j).add (memLp_const _)
    simp only [affineStochasticState_succ, Pi.add_apply]
    exact ((memLp_matrix_mulVec (𝒜 k) hsk i).add (memLp_matrix_mulVec (ℬ k) huk i)).add
      (memLp_matrix_mulVec (𝒟 k) (hw_memLp k hk_lt) i)

/-- **Proposition 1 (Optimal expected cost)**: when $\mathcal{Q}_k \succeq 0$ and $R_k \succ 0$,
under independent centered square-integrable noise $\mathbf{w}_k$ with covariance $W_k$, the
expected finite-horizon cost of the affine feedback policy
$\tilde{\boldsymbol{\pi}}^*_k(\mathbf{s}_k) = L^*_k \mathbf{s}_k + \boldsymbol{\varepsilon}^*_k$
equals $V_0(\mathbf{s}_0) = \mathbf{s}_0^\top P_0 \mathbf{s}_0 + \mathbf{d}_0^\top \mathbf{s}_0 +
\delta_0$. -/
theorem proposition1_affineLqr_optimalCost [DecidableEq ι_u] {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (K : ℕ) {𝒬 : ℕ → Matrix ι_s ι_s ℝ} (b : ℕ → ι_s → ℝ)
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    (𝒟 : ℕ → Matrix ι_s ι_w ℝ) {R : ℕ → Matrix ι_u ι_u ℝ}
    (W : ℕ → Matrix ι_w ι_w ℝ)
    (h𝒬 : ∀ j ≤ K, (𝒬 j).PosSemidef) (hR : ∀ j < K, (R j).PosDef)
    (s₀ : ι_s → ℝ) (w : ℕ → Ω → ι_w → ℝ)
    (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w ℙ)
    (hw_memLp : ∀ k < K, ∀ i, MemLp (fun ω ↦ w k ω i) 2 ℙ)
    (hw_mean : ∀ k < K, ∀ i, ∫ ω, w k ω i ∂ℙ = 0)
    (hw_cov : ∀ k < K, ∀ i j, ∫ ω, w k ω i * w k ω j ∂ℙ = W k i j) :
    ∫ ω, affineTotalCost K 𝒬 b R
        (fun k ↦ affineStochasticState 𝒜 ℬ 𝒟 s₀ (affineOptimalPolicy K 𝒬 b 𝒜 ℬ R) w k ω)
        (fun k ↦ affineStochasticControl 𝒜 ℬ 𝒟 s₀ (affineOptimalPolicy K 𝒬 b 𝒜 ℬ R) w k ω) ∂ℙ =
      affineValueFunction K 𝒬 b 𝒜 ℬ 𝒟 R W 0 s₀ := by
  let πOpt := affineOptimalPolicy K 𝒬 b 𝒜 ℬ R
  let sOpt := affineStochasticState 𝒜 ℬ 𝒟 s₀ πOpt w
  let uOpt := affineStochasticControl 𝒜 ℬ 𝒟 s₀ πOpt w
  have hs_memLp : ∀ k ≤ K, ∀ i, MemLp (fun ω ↦ sOpt k ω i) 2 ℙ :=
    affineOptimalPolicy_memLp K 𝒬 b 𝒜 ℬ 𝒟 R s₀ w hw_memLp
  have hu_memLp : ∀ k < K, ∀ i, MemLp (fun ω ↦ uOpt k ω i) 2 ℙ := fun k hk i ↦
    (memLp_matrix_mulVec _ (hs_memLp k (Nat.le_of_lt hk)) i).add (memLp_const _)
  have hcausal : ∀ k < K, IndepFun (fun ω ↦ (sOpt k ω, uOpt k ω)) (w k) ℙ := fun k _ ↦
    affineStochasticState_causal 𝒜 ℬ 𝒟 s₀ πOpt w hw_meas hw_indep k fun j _ ↦
      affineOptimalPolicy_measurable K 𝒬 b 𝒜 ℬ R j
  rw [proposition1_affineLqr_expectedCost_eq K b 𝒜 ℬ 𝒟 W h𝒬 hR s₀ sOpt uOpt w
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hs_memLp hu_memLp hw_memLp hcausal hw_mean hw_cov]
  have hzero : (∑ k ∈ Finset.range K,
      ∫ ω, (uOpt k ω - πOpt k (sOpt k ω)) ⬝ᵥ
        (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k *ᵥ
          (uOpt k ω - πOpt k (sOpt k ω))) ∂ℙ) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hsub : ∀ ω, uOpt k ω - πOpt k (sOpt k ω) = 0 := fun _ ↦ sub_self _
      simp [hsub]
  rw [hzero, add_zero]

/-- **Proposition 1 (Global optimality over causal feedback policies)**: when
$\mathcal{Q}_k \succeq 0$ and $R_k \succ 0$, for any measurable state-feedback policy
$\boldsymbol{\pi}_k : \mathbb{R}^{\iota_s} \to \mathbb{R}^{\iota_u}$ inducing a
square-integrable closed-loop trajectory, the expected cost of `affineOptimalPolicy` is less than
or equal to the expected cost of $\boldsymbol{\pi}$. -/
theorem proposition1_affineLqr_optimality [DecidableEq ι_u] {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (K : ℕ) {𝒬 : ℕ → Matrix ι_s ι_s ℝ} (b : ℕ → ι_s → ℝ)
    (𝒜 : ℕ → Matrix ι_s ι_s ℝ) (ℬ : ℕ → Matrix ι_s ι_u ℝ)
    (𝒟 : ℕ → Matrix ι_s ι_w ℝ) {R : ℕ → Matrix ι_u ι_u ℝ}
    (W : ℕ → Matrix ι_w ι_w ℝ)
    (h𝒬 : ∀ j ≤ K, (𝒬 j).PosSemidef) (hR : ∀ j < K, (R j).PosDef)
    (s₀ : ι_s → ℝ) (w : ℕ → Ω → ι_w → ℝ)
    (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w ℙ)
    (hw_memLp : ∀ k < K, ∀ i, MemLp (fun ω ↦ w k ω i) 2 ℙ)
    (hw_mean : ∀ k < K, ∀ i, ∫ ω, w k ω i ∂ℙ = 0)
    (hw_cov : ∀ k < K, ∀ i j, ∫ ω, w k ω i * w k ω j ∂ℙ = W k i j)
    (π : ℕ → (ι_s → ℝ) → (ι_u → ℝ))
    (hπ_meas : ∀ k < K, Measurable (π k))
    (hsπ_memLp : ∀ k ≤ K, ∀ i,
      MemLp (fun ω ↦ affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω i) 2 ℙ)
    (huπ_memLp : ∀ k < K, ∀ i,
      MemLp (fun ω ↦ affineStochasticControl 𝒜 ℬ 𝒟 s₀ π w k ω i) 2 ℙ) :
    ∫ ω, affineTotalCost K 𝒬 b R
        (fun k ↦ affineStochasticState 𝒜 ℬ 𝒟 s₀
          (affineOptimalPolicy K 𝒬 b 𝒜 ℬ R) w k ω)
        (fun k ↦ affineStochasticControl 𝒜 ℬ 𝒟 s₀
          (affineOptimalPolicy K 𝒬 b 𝒜 ℬ R) w k ω) ∂ℙ ≤
      ∫ ω, affineTotalCost K 𝒬 b R
        (fun k ↦ affineStochasticState 𝒜 ℬ 𝒟 s₀ π w k ω)
        (fun k ↦ affineStochasticControl 𝒜 ℬ 𝒟 s₀ π w k ω) ∂ℙ := by
  let sπ := affineStochasticState 𝒜 ℬ 𝒟 s₀ π w
  let uπ := affineStochasticControl 𝒜 ℬ 𝒟 s₀ π w
  have hcausal : ∀ k < K, IndepFun (fun ω ↦ (sπ k ω, uπ k ω)) (w k) ℙ := fun k hk ↦
    affineStochasticState_causal 𝒜 ℬ 𝒟 s₀ π w hw_meas hw_indep k fun j hj ↦
      hπ_meas j (lt_of_le_of_lt hj hk)
  rw [proposition1_affineLqr_optimalCost K b 𝒜 ℬ 𝒟 W h𝒬 hR s₀ w
      hw_meas hw_indep hw_memLp hw_mean hw_cov,
    proposition1_affineLqr_expectedCost_eq K b 𝒜 ℬ 𝒟 W h𝒬 hR s₀ sπ uπ w
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hsπ_memLp huπ_memLp hw_memLp hcausal hw_mean hw_cov]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ ?_)
  have hk' := Finset.mem_range.mp hk
  have hS_pos : (affineControlHessian ℬ R (affineRiccatiP K 𝒬 𝒜 ℬ R) k).PosDef :=
    posDef_affineControlHessian K 𝒜 ℬ h𝒬 hR hk'
  exact MeasureTheory.integral_nonneg fun ω ↦
    posSemidef_quad_nonneg hS_pos.posSemidef _

end StochasticOptimality

/-! ### Reduction to standard time-invariant finite-horizon LQR (`PaperLib`) -/

section HomogeneousLqrBridge

variable {ι_s ι_u ι_w : Type*}

/-- For time-invariant `(A, B, Q, R)`, `affineRiccatiP` at step `k` equals
`Matrix.riccatiIter A B Q R Q (K - k)`. -/
theorem affineRiccatiP_eq_riccatiIter [Fintype ι_s] [Fintype ι_u] [DecidableEq ι_u]
    (K : ℕ) (A : Matrix ι_s ι_s ℝ) (B : Matrix ι_s ι_u ℝ)
    (Q : Matrix ι_s ι_s ℝ) (R : Matrix ι_u ι_u ℝ) (k : ℕ) :
    affineRiccatiP K (fun _ ↦ Q) (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ R) k =
      Matrix.riccatiIter A B Q R Q (K - k) := by
  obtain ⟨rem, hrem⟩ : ∃ rem, K - k = rem := ⟨K - k, rfl⟩
  induction rem generalizing k with
  | zero =>
    rw [affineRiccatiP_of_le K (fun _ ↦ Q) (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ R)
      (Nat.sub_eq_zero_iff_le.mp hrem), hrem, Matrix.riccatiIter_zero]
  | succ rem ih =>
    have hk : k < K := by omega
    have hidx : K - (k + 1) = rem := by omega
    rw [affineRiccatiP_of_lt_eq_riccatiStep K (fun _ ↦ Q) (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ R) hk,
      ih (k + 1) hidx, hrem, Matrix.riccatiIter_succ, hidx]

/-- When the linear state cost vanishes (`b = 0`), `affineLinearD` vanishes at every step. -/
theorem affineLinearD_zero [Fintype ι_s] [Fintype ι_u] [DecidableEq ι_u]
    (K : ℕ) (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) :
    affineLinearD K 𝒬 0 𝒜 ℬ R k = 0 := by
  obtain ⟨rem, hrem⟩ : ∃ rem, K - k = rem := ⟨K - k, rfl⟩
  induction rem generalizing k with
  | zero =>
    rw [affineLinearD_of_le K 𝒬 0 𝒜 ℬ R (Nat.sub_eq_zero_iff_le.mp hrem)]
    rfl
  | succ rem ih =>
    have hk : k < K := by omega
    have hidx : K - (k + 1) = rem := by omega
    rw [affineLinearD_of_lt K 𝒬 0 𝒜 ℬ R hk, ih (k + 1) hidx]
    simp

/-- When both the linear state cost (`b = 0`) and noise covariance (`W = 0`) vanish,
`affineConstDelta` vanishes at every step. -/
theorem affineConstDelta_zero [Fintype ι_s] [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_w]
    (K : ℕ) (𝒬 : ℕ → Matrix ι_s ι_s ℝ) (𝒜 : ℕ → Matrix ι_s ι_s ℝ)
    (ℬ : ℕ → Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (R : ℕ → Matrix ι_u ι_u ℝ) (k : ℕ) :
    affineConstDelta K 𝒬 0 𝒜 ℬ 𝒟 R 0 k = 0 := by
  obtain ⟨rem, hrem⟩ : ∃ rem, K - k = rem := ⟨K - k, rfl⟩
  induction rem generalizing k with
  | zero =>
    rw [affineConstDelta_of_le K 𝒬 0 𝒜 ℬ 𝒟 R 0 (Nat.sub_eq_zero_iff_le.mp hrem)]
  | succ rem ih =>
    have hk : k < K := by omega
    have hidx : K - (k + 1) = rem := by omega
    rw [affineConstDelta_of_lt K 𝒬 0 𝒜 ℬ 𝒟 R 0 hk, ih (k + 1) hidx, affineLinearD_zero]
    simp

/-- When `b = 0` and `(A, B, Q, R)` are time-invariant, `affineOptimalPolicy` evaluated along
`Matrix.lqrOptimalTrajectory` agrees for all `k < K` with `Matrix.lqrOptimalControl` from
`PaperLib.Optimization.Control.Riccati.FiniteHorizon`. -/
theorem affineOptimalPolicy_eq_lqrOptimalControl [Fintype ι_s] [Fintype ι_u] [DecidableEq ι_u]
    (K : ℕ) (A : Matrix ι_s ι_s ℝ) (B : Matrix ι_s ι_u ℝ)
    (Q : Matrix ι_s ι_s ℝ) (R : Matrix ι_u ι_u ℝ)
    (s₀ : ι_s → ℝ) {k : ℕ} (hk : k < K) :
    affineOptimalPolicy K (fun _ ↦ Q) 0 (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ R) k
        (Matrix.lqrOptimalTrajectory A B Q R Q K s₀ k) =
      Matrix.lqrOptimalControl A B Q R Q K s₀ k := by
  have hsub : K - (k + 1) = K - 1 - k := by omega
  rw [affineOptimalPolicy_def, affineFeedbackGain_def, affineFeedforwardBias_def,
    affineLinearD_zero, Matrix.mulVec_zero, smul_zero, add_zero,
    affineRiccatiP_eq_riccatiIter, hsub, Matrix.lqrOptimalControl_of_lt A B Q R Q K s₀ hk,
    Matrix.lqrGain_def, Matrix.lqrControlHessian_def, Matrix.neg_mulVec]
  simp only [Matrix.mul_assoc]

/-- Under zero noise (`w = 0`), zero linear cost (`b = 0`), and time-invariant `(A, B, Q, R)`,
`affineStochasticState` under `affineOptimalPolicy` coincides for all `k ≤ K` with
`Matrix.lqrOptimalTrajectory` from `PaperLib.Optimization.Control.Riccati.FiniteHorizon`. -/
theorem affineOptimalTrajectory_eq_lqrOptimalTrajectory [Fintype ι_s] [Fintype ι_u]
    [DecidableEq ι_u] [Fintype ι_w] {Ω : Type*}
    (K : ℕ) (A : Matrix ι_s ι_s ℝ) (B : Matrix ι_s ι_u ℝ) (𝒟 : ℕ → Matrix ι_s ι_w ℝ)
    (Q : Matrix ι_s ι_s ℝ) (R : Matrix ι_u ι_u ℝ)
    (s₀ : ι_s → ℝ) (ω : Ω) {k : ℕ} (hk : k ≤ K) :
    affineStochasticState (fun _ ↦ A) (fun _ ↦ B) 𝒟 s₀
        (affineOptimalPolicy K (fun _ ↦ Q) 0 (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ R))
        (fun _ _ ↦ 0) k ω =
      Matrix.lqrOptimalTrajectory A B Q R Q K s₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    rw [affineStochasticState_succ, ih (Nat.le_of_lt hk_lt),
      affineOptimalPolicy_eq_lqrOptimalControl K A B Q R s₀ hk_lt,
      Matrix.lqrOptimalControl_of_lt A B Q R Q K s₀ hk_lt,
      Matrix.mulVec_zero, add_zero, Matrix.lqrOptimalTrajectory_succ]
    simp [hk_lt]

end HomogeneousLqrBridge

end Papers.arxiv_2110_07546
