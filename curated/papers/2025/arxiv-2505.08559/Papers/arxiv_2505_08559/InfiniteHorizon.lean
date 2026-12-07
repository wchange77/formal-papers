module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Fochesato, Han Wang, Antonis
   Papachristodoulou, Paul Goulart, "Synthesis of safety certificates for discrete-time
   uncertain systems via convex optimization", arXiv:2505.08559,
   https://arxiv.org/abs/2505.08559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2505_08559.Setup

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Infinite-Horizon Convex CBF and Controller Co-Design (`arXiv:2505.08559` §3.1, App. A.1)

## Main declarations
- `IsRobustInvariantStep`, `IsGlobalCBFDecay`, `isRobustInvariantStep_of_isGlobalCBFDecay`,
  `isRobustInvariantStep_iff_isRobustPositiveInvariantSet`.
- `infHorizonInvarianceLMI`, `infHorizonInvarianceLMI_isSymm`, `IsInfHorizonFeasible`,
  `convex_setOf_isInfHorizonFeasible`, `quadForm_inv_step_*`, `*_of_infHorizonInvarianceLMI`,
  `quadCBF_step_ge_*`, `exists_infHorizonInvarianceLMI_not_isGlobalCBFDecay`.
- `ellipsoidalInitSet_zero_subset_quadraticEllipsoid_*`,
  `quadraticEllipsoid_subset_polytopicSafeSet_iff*`, `exists_sLemma_lmi_iff_dotProduct_le_one`,
  `volume_quadraticEllipsoid_*`, `quadraticEllipsoid_subset_ellipsoidalInitSet_zero_iff`,
  `convex_design_*`, `isInfHorizonFeasible_false_*`, `exists_isInfHorizonFeasible_finTwo`.

## Source correspondence (`sections_new/synthesis_new_v2.tex` §3.1, `appendix_new.tex` App. A.1)
- `\label{eq:robust:c1}`, `\label{eq:robust:c2}`: `IsRobustInvariantStep`, `IsGlobalCBFDecay`.
- `\label{eq:convex-without-input-constraints}`–`\label{eq:convex-h}`, `\label{eq:16}`:
  `infHorizonInvarianceLMI`, `IsInfHorizonFeasible`, `convex_setOf_isInfHorizonFeasible`,
  `*_of_infHorizonInvarianceLMI`, `ellipsoidalInitSet_zero_subset_*`,
  `quadraticEllipsoid_subset_polytopicSafeSet_iff*`.
- `\label{th:convex-design}`, `\lambda`/`\beta` remark, L70–76: `convex_design_*`,
  `volume_quadraticEllipsoid_*`, `isInfHorizonFeasible_false_*`,
  `quadraticEllipsoid_subset_ellipsoidalInitSet_zero_iff`.

## Formalization Notes
1. **Theorem 3.3(3) (`synthesis_new_v2.tex:58`)**: `\log \det \Omega` maximization certifies max
   volume among feasible solutions of `(8)` (`convex_design_max_volume`).
2. **Global decay vs. invariance (`appendix_new.tex:4-44`)**: `(8c)` gives `(eq:robust:c2)`
   outside `\mathcal{B}`; global decay needs `\lambda \le \beta` (`exists_infHorizon...`).
3. **Parameter feasibility (`synthesis_new_v2.tex:66-68`)**: `(8)` is infeasible for
   `1 - \beta < \lambda` (`\lambda = 1` when `\beta > 0`), and at `\lambda = 0` needs `D \ne 0`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2505_08559
open MeasureTheory Matrix Set
open scoped MatrixOrder ENNReal InnerProductSpace

/-! ### 1. Robust Forward Invariance and Global CBF Decay -/
section InvarianceAndDecay
variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
  [Fintype ιw] [DecidableEq ιw]

/-- **One-step robust forward invariance** of `Matrix.quadraticEllipsoid 0 Ω`. -/
def IsRobustInvariantStep (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (Ω : Matrix ιx ιx ℝ) : Prop :=
  ∀ x ∈ Matrix.quadraticEllipsoid 0 Ω, ∀ w ∈ unitBallSupport ιw,
    A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin w ∈
      Matrix.quadraticEllipsoid 0 Ω
/-- Definitional expansion of `IsRobustInvariantStep`. -/
lemma isRobustInvariantStep_def (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (Ω : Matrix ιx ιx ℝ) :
    IsRobustInvariantStep A B D u Ω =
      (∀ x ∈ Matrix.quadraticEllipsoid 0 Ω, ∀ w ∈ unitBallSupport ιw,
        A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin w ∈
          Matrix.quadraticEllipsoid 0 Ω) := rfl
/-- Characterization of `IsRobustInvariantStep`. -/
@[simp, grind =] lemma isRobustInvariantStep_iff {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} {Ω : Matrix ιx ιx ℝ} :
    IsRobustInvariantStep A B D u Ω ↔
      ∀ x ∈ Matrix.quadraticEllipsoid 0 Ω, ∀ w ∈ unitBallSupport ιw,
        A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin w ∈
          Matrix.quadraticEllipsoid 0 Ω := Iff.rfl

/-- Bridge equating `IsRobustInvariantStep` with `Dynamics.IsRobustPositiveInvariantSet`. -/
theorem isRobustInvariantStep_iff_isRobustPositiveInvariantSet {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu}
    {Ω : Matrix ιx ιx ℝ} {𝒮 : Set (EuclideanSpace ℝ ιx)}
    (hsub : Matrix.quadraticEllipsoid 0 Ω ⊆ 𝒮) :
    IsRobustInvariantStep A B D u Ω ↔ Dynamics.IsRobustPositiveInvariantSet
      (fun x w ↦ A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin w)
      𝒮 (unitBallSupport ιw) (Matrix.quadraticEllipsoid 0 Ω) := by
  rw [isRobustInvariantStep_iff, Dynamics.isRobustPositiveInvariantSet_iff, and_iff_right hsub]

/-- **Global quadratic CBF decay** at rate `β` under unit-ball disturbances. -/
def IsGlobalCBFDecay (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (Ω : Matrix ιx ιx ℝ) (β : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ ιx, ∀ w ∈ unitBallSupport ιw, quadCBF Ω
    (A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin w) - quadCBF Ω x ≥
      -β * quadCBF Ω x
/-- Definitional expansion of `IsGlobalCBFDecay`. -/
lemma isGlobalCBFDecay_def (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu) (Ω : Matrix ιx ιx ℝ) (β : ℝ) :
    IsGlobalCBFDecay A B D u Ω β = (∀ x : EuclideanSpace ℝ ιx, ∀ w ∈ unitBallSupport ιw, quadCBF Ω
      (A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin w) - quadCBF Ω x ≥
        -β * quadCBF Ω x) := rfl
/-- Characterization of `IsGlobalCBFDecay`. -/
@[simp, grind =] lemma isGlobalCBFDecay_iff {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu} {Ω : Matrix ιx ιx ℝ}
    {β : ℝ} :
    IsGlobalCBFDecay A B D u Ω β ↔ ∀ x : EuclideanSpace ℝ ιx, ∀ w ∈ unitBallSupport ιw, quadCBF Ω
      (A.toEuclideanLin x + B.toEuclideanLin (u x) + D.toEuclideanLin w) - quadCBF Ω x ≥
        -β * quadCBF Ω x := Iff.rfl

/-- Global CBF decay at rate `β ≤ 1` implies one-step robust forward invariance. -/
theorem isRobustInvariantStep_of_isGlobalCBFDecay {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu}
    {Ω : Matrix ιx ιx ℝ} {β : ℝ} (hβ₁ : β ≤ 1) (hdec : IsGlobalCBFDecay A B D u Ω β) :
    IsRobustInvariantStep A B D u Ω := by
  intro x hx w hw
  rw [← setOf_nonneg_quadCBF_eq_quadraticEllipsoid Ω, Set.mem_ofPred_eq] at hx ⊢
  nlinarith [hdec x w hw, mul_nonneg (sub_nonneg.mpr hβ₁) hx]
end InvarianceAndDecay

/-! ### 2. Jointly Convex Infinite-Horizon Co-Design SDP -/
section SDPDefinition

/-- Block linear matrix inequality certifying quadratic CBF invariance under unit-ball
disturbances for linear feedback `u(x) = Y Ω⁻¹ x`. -/
def infHorizonInvarianceLMI {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu] [DecidableEq ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (β lam : ℝ)
    (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) : Matrix ((ιx ⊕ ιw) ⊕ ιx) ((ιx ⊕ ιw) ⊕ ιx) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks ((-(1 - β) + lam) • Ω) 0 0 (-(lam • (1 : Matrix ιw ιw ℝ))))
    (Matrix.of (Sum.elim (fun i j ↦ (Ω * Aᵀ + Yᵀ * Bᵀ) i j) (fun i j ↦ Dᵀ i j)))
    (Matrix.of (fun i rc ↦ Sum.elim (fun j ↦ (A * Ω + B * Y) i j) (fun j ↦ D i j) rc)) (-Ω)
/-- Definitional expansion of `infHorizonInvarianceLMI`. -/
lemma infHorizonInvarianceLMI_def {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu] [DecidableEq ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (β lam : ℝ)
    (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) :
    infHorizonInvarianceLMI A B D β lam Ω Y = Matrix.fromBlocks
      (Matrix.fromBlocks ((-(1 - β) + lam) • Ω) 0 0 (-(lam • (1 : Matrix ιw ιw ℝ))))
      (Matrix.of (Sum.elim (fun i j ↦ (Ω * Aᵀ + Yᵀ * Bᵀ) i j) (fun i j ↦ Dᵀ i j)))
      (Matrix.of (fun i rc ↦ Sum.elim (fun j ↦ (A * Ω + B * Y) i j) (fun j ↦ D i j) rc)) (-Ω) :=
  rfl

section EntrySimp
variable {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu] [DecidableEq ιw]
  (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (β lam : ℝ)
  (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ)
@[simp] lemma infHorizonInvarianceLMI_inl_inl_inl_inl (i j : ιx) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inl (.inl i)) (.inl (.inl j)) =
      (-(1 - β) + lam) * Ω i j := rfl
@[simp] lemma infHorizonInvarianceLMI_inl_inl_inl_inr (i : ιx) (j : ιw) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inl (.inl i)) (.inl (.inr j)) = 0 := rfl
@[simp] lemma infHorizonInvarianceLMI_inl_inr_inl_inl (i : ιw) (j : ιx) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inl (.inr i)) (.inl (.inl j)) = 0 := rfl
@[simp] lemma infHorizonInvarianceLMI_inl_inr_inl_inr (i j : ιw) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inl (.inr i)) (.inl (.inr j)) =
      -(lam * (1 : Matrix ιw ιw ℝ) i j) := rfl
@[simp] lemma infHorizonInvarianceLMI_inl_inl_inr (i j : ιx) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inl (.inl i)) (.inr j) =
      (Ω * Aᵀ + Yᵀ * Bᵀ) i j := rfl
@[simp] lemma infHorizonInvarianceLMI_inl_inr_inr (i : ιw) (j : ιx) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inl (.inr i)) (.inr j) = Dᵀ i j := rfl
@[simp] lemma infHorizonInvarianceLMI_inr_inl_inl (i j : ιx) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inr i) (.inl (.inl j)) =
      (A * Ω + B * Y) i j := rfl
@[simp] lemma infHorizonInvarianceLMI_inr_inl_inr (i : ιx) (j : ιw) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inr i) (.inl (.inr j)) = D i j := rfl
@[simp] lemma infHorizonInvarianceLMI_inr_inr (i j : ιx) :
    infHorizonInvarianceLMI A B D β lam Ω Y (.inr i) (.inr j) = -Ω i j := rfl
end EntrySimp

/-- When `Ω` is symmetric, `infHorizonInvarianceLMI A B D β lam Ω Y` is symmetric. -/
theorem infHorizonInvarianceLMI_isSymm {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιw] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (β lam : ℝ) {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.IsSymm) (Y : Matrix ιu ιx ℝ) :
    (infHorizonInvarianceLMI A B D β lam Ω Y).IsSymm := by
  have htr : (A * Ω + B * Y)ᵀ = Ω * Aᵀ + Yᵀ * Bᵀ := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, hΩ.eq]
  ext ((i | i) | i) ((j | j) | j) <;> simp only [Matrix.transpose_apply,
    infHorizonInvarianceLMI_inl_inl_inl_inl, infHorizonInvarianceLMI_inl_inl_inl_inr,
    infHorizonInvarianceLMI_inl_inr_inl_inl, infHorizonInvarianceLMI_inl_inr_inl_inr,
    infHorizonInvarianceLMI_inl_inl_inr, infHorizonInvarianceLMI_inl_inr_inr,
    infHorizonInvarianceLMI_inr_inl_inl, infHorizonInvarianceLMI_inr_inl_inr,
    infHorizonInvarianceLMI_inr_inr]
  · rw [hΩ.apply j i]
  · rw [← htr, Matrix.transpose_apply]
  · simp [Matrix.one_apply, eq_comm]
  · rw [← htr, Matrix.transpose_apply]
  · rw [hΩ.apply j i]

section Feasible
variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιw]

/-- **Feasibility predicate** for the convex infinite-horizon co-design SDP in `(Ω, Y)`. -/
def IsInfHorizonFeasible {q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (R : Matrix ιx ιx ℝ) (a : Fin q → ιx → ℝ) (β lam : ℝ) (Ω : Matrix ιx ιx ℝ)
    (Y : Matrix ιu ιx ℝ) : Prop :=
  Ω.PosDef ∧ infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0 ∧
    0 ≤ Matrix.fromBlocks R 1 1 Ω ∧ ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1
/-- Definitional expansion of `IsInfHorizonFeasible`. -/
lemma isInfHorizonFeasible_def {q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (R : Matrix ιx ιx ℝ) (a : Fin q → ιx → ℝ) (β lam : ℝ)
    (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) :
    IsInfHorizonFeasible A B D R a β lam Ω Y = (Ω.PosDef ∧
      infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0 ∧ 0 ≤ Matrix.fromBlocks R 1 1 Ω ∧
        ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1) := rfl
/-- Characterization of `IsInfHorizonFeasible`. -/
@[simp, grind =] lemma isInfHorizonFeasible_iff {q : ℕ} {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ} {a : Fin q → ιx → ℝ}
    {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} :
    IsInfHorizonFeasible A B D R a β lam Ω Y ↔ Ω.PosDef ∧
      infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0 ∧ 0 ≤ Matrix.fromBlocks R 1 1 Ω ∧
        ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1 := Iff.rfl

/-- The feasible set of `IsInfHorizonFeasible A B D R a β lam` is convex in `(Ω, Y)`. -/
theorem convex_setOf_isInfHorizonFeasible {q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (R : Matrix ιx ιx ℝ) (a : Fin q → ιx → ℝ) (β lam : ℝ) :
    Convex ℝ {p : Matrix ιx ιx ℝ × Matrix ιu ιx ℝ |
      IsInfHorizonFeasible A B D R a β lam p.1 p.2} := by
  rintro ⟨Ω₁, Y₁⟩ h₁ ⟨Ω₂, Y₂⟩ h₂ a₀ b₀ ha₀ hb₀ hab
  change IsInfHorizonFeasible A B D R a β lam (a₀ • Ω₁ + b₀ • Ω₂) (a₀ • Y₁ + b₀ • Y₂)
  obtain rfl : a₀ = 1 - b₀ := by linarith
  refine ⟨TauCeti.convex_setOfPred_posDef h₁.1 h₂.1 ha₀ hb₀ hab, ?_, ?_, ?_⟩
  · rw [show infHorizonInvarianceLMI A B D β lam ((1 - b₀) • Ω₁ + b₀ • Ω₂)
        ((1 - b₀) • Y₁ + b₀ • Y₂) = (1 - b₀) • infHorizonInvarianceLMI A B D β lam Ω₁ Y₁ +
          b₀ • infHorizonInvarianceLMI A B D β lam Ω₂ Y₂ by
      ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_smul]; all_goals ring]
    exact Matrix.one_sub_smul_add_smul_le_zero h₁.2.1 h₂.2.1 ⟨hb₀, by linarith⟩
  · rw [show Matrix.fromBlocks R 1 1 ((1 - b₀) • Ω₁ + b₀ • Ω₂) =
        (1 - b₀) • Matrix.fromBlocks R 1 1 Ω₁ + b₀ • Matrix.fromBlocks R 1 1 Ω₂ by
      ext (i | i) (j | j) <;>
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; all_goals ring,
      Matrix.nonneg_iff_posSemidef]
    exact (h₁.2.2.1.posSemidef.smul ha₀).add (h₂.2.2.1.posSemidef.smul hb₀)
  · intro j; simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]; nlinarith [h₁.2.2.2 j, h₂.2.2.2 j]
end Feasible
end SDPDefinition

/-! ### 3. Geometric Soundness Lemmas (Invariance LMI, Initial Set, Safe Set) -/
section GeometricLemmas

private lemma quadForm_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (u : m → ℝ) (v : n → ℝ) :
    (u ⊕ᵥ v) ⬝ᵥ Matrix.fromBlocks A B C D *ᵥ (u ⊕ᵥ v) =
      u ⬝ᵥ (A *ᵥ u + B *ᵥ v) + v ⬝ᵥ (C *ᵥ u + D *ᵥ v) := by
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

section InvarianceLMIProof
variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιw]
  [DecidableEq ιw]

private lemma quadForm_infHorizonInvarianceLMI_eval (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (β lam : ℝ) {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) (Y : Matrix ιu ιx ℝ)
    (x : ιx → ℝ) (w : ιw → ℝ) :
    let x' : ιx → ℝ := (A + B * (Y * Ω⁻¹)) *ᵥ x + D *ᵥ w
    let y : (ιx ⊕ ιw) ⊕ ιx → ℝ := ((Ω⁻¹ *ᵥ x) ⊕ᵥ w) ⊕ᵥ (Ω⁻¹ *ᵥ x')
    y ⬝ᵥ infHorizonInvarianceLMI A B D β lam Ω Y *ᵥ y =
      x' ⬝ᵥ Ω⁻¹ *ᵥ x' - (1 - β) * (x ⬝ᵥ Ω⁻¹ *ᵥ x) - lam * (w ⬝ᵥ w - x ⬝ᵥ Ω⁻¹ *ᵥ x) := by
  intro x' y; let _ : Invertible Ω := hΩ.isUnit.invertible
  have hΩz : ∀ z : ιx → ℝ, Ω *ᵥ (Ω⁻¹ *ᵥ z) = z := fun z ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hsym : ∀ z : ιx → ℝ, (Ω⁻¹ *ᵥ z) ⬝ᵥ z = z ⬝ᵥ Ω⁻¹ *ᵥ z := fun z ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ.inv.isHermitian.isSymm.eq,
      dotProduct_comm]
  let BL : Matrix ιx (ιx ⊕ ιw) ℝ :=
    Matrix.of fun i rc ↦ Sum.elim (fun j ↦ (A * Ω + B * Y) i j) (fun j ↦ D i j) rc
  have hTR : Matrix.of (Sum.elim (fun i j ↦ (Ω * Aᵀ + Yᵀ * Bᵀ) i j) (fun i j ↦ Dᵀ i j)) =
      BLᵀ := by
    have htr1 : Ω * Aᵀ + Yᵀ * Bᵀ = (A * Ω + B * Y)ᵀ := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, hΩ.isHermitian.isSymm.eq]
    ext (i | i) j <;> simp only [BL, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.transpose_apply]
    rw [htr1, Matrix.transpose_apply]
  have hbot : BL *ᵥ ((Ω⁻¹ *ᵥ x) ⊕ᵥ w) = x' := by
    rw [show BL *ᵥ ((Ω⁻¹ *ᵥ x) ⊕ᵥ w) = (A * Ω + B * Y) *ᵥ (Ω⁻¹ *ᵥ x) + D *ᵥ w by
      ext i; simp only [BL, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr]; rfl]
    dsimp [x']; rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc A Ω Ω⁻¹,
      Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mulVec_mulVec,
      Matrix.mul_assoc B Y Ω⁻¹, Matrix.add_mulVec]
  rw [infHorizonInvarianceLMI_def, quadForm_fromBlocks, dotProduct_add, quadForm_fromBlocks,
    hTR, Matrix.dotProduct_mulVec _ BLᵀ, Matrix.vecMul_transpose, hbot, dotProduct_add]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, zero_add, Matrix.smul_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_neg,
    smul_eq_mul, hΩz, hsym]
  ring

/-- Congruence reduction of the invariance LMI: `V(x') - (1 - β) V(x) ≤ lam (wᵀ w - V(x))`. -/
theorem quadForm_inv_step_sub_le_of_infHorizonInvarianceLMI [DecidableEq ιu] {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ} (hLMI : infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0)
    (x : EuclideanSpace ℝ ιx) (w : EuclideanSpace ℝ ιw) :
    let x' := A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) + D.toEuclideanLin w
    x'.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x'.ofLp - (1 - β) * (x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp) ≤
      lam * (w.ofLp ⬝ᵥ w.ofLp - x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp) := by
  intro x'
  have hx' : x'.ofLp = (A + B * (Y * Ω⁻¹)) *ᵥ x.ofLp + D *ᵥ w.ofLp := by
    dsimp [x']; simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have h0 := Matrix.dotProduct_mulVec_nonpos_of_le_zero hLMI
    (((Ω⁻¹ *ᵥ x.ofLp) ⊕ᵥ w.ofLp) ⊕ᵥ (Ω⁻¹ *ᵥ ((A + B * (Y * Ω⁻¹)) *ᵥ x.ofLp + D *ᵥ w.ofLp)))
  rw [quadForm_infHorizonInvarianceLMI_eval A B D β lam hΩ Y x.ofLp w.ofLp, ← hx'] at h0; linarith

/-- Convex bound from the invariance LMI: `V(x') ≤ lam wᵀ w + (1 - lam) V(x)`. -/
theorem quadForm_inv_step_le_of_infHorizonInvarianceLMI [DecidableEq ιu] {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ} (hLMI : infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0)
    (hβ : 0 ≤ β) (x : EuclideanSpace ℝ ιx) (w : EuclideanSpace ℝ ιw) :
    let x' := A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) + D.toEuclideanLin w
    x'.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x'.ofLp ≤
      lam * (w.ofLp ⬝ᵥ w.ofLp) + (1 - lam) * (x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp) := by
  have hVx : 0 ≤ x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp := by
    simpa only [star_trivial] using hΩ.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  nlinarith [quadForm_inv_step_sub_le_of_infHorizonInvarianceLMI hΩ hLMI x w]

/-- **Invariance LMI soundness**: `Ω.PosDef`, `0 ≤ β`, `0 ≤ lam ≤ 1`, and
`infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0` imply `IsRobustInvariantStep`. -/
theorem isRobustInvariantStep_of_infHorizonInvarianceLMI [DecidableEq ιu] {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ} (hLMI : infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0)
    (hβ : 0 ≤ β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    IsRobustInvariantStep A B D (linearFeedback Ω Y) Ω := by
  intro x hx w hw
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero] at hx ⊢
  rw [mem_unitBallSupport_iff] at hw
  nlinarith [quadForm_inv_step_le_of_infHorizonInvarianceLMI hΩ hLMI hβ x w]

/-- Outside `Matrix.quadraticEllipsoid 0 Ω`, `infHorizonInvarianceLMI ≤ 0` with `0 ≤ β`,
`0 ≤ lam` implies `quadCBF Ω x' - quadCBF Ω x ≥ -β * quadCBF Ω x`. -/
theorem quadCBF_step_ge_of_infHorizonInvarianceLMI_of_not_mem [DecidableEq ιu]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {β lam : ℝ}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ}
    (hLMI : infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0) (hβ : 0 ≤ β) (hlam₀ : 0 ≤ lam)
    {x : EuclideanSpace ℝ ιx} (hx : x ∉ Matrix.quadraticEllipsoid 0 Ω)
    {w : EuclideanSpace ℝ ιw} (hw : w ∈ unitBallSupport ιw) :
    quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) +
        D.toEuclideanLin w) - quadCBF Ω x ≥ -β * quadCBF Ω x := by
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero, not_le] at hx
  rw [mem_unitBallSupport_iff] at hw
  have hsub := quadForm_inv_step_sub_le_of_infHorizonInvarianceLMI hΩ hLMI x w
  simp only [quadCBF_def]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hlam₀ (by linarith :
    w.ofLp ⬝ᵥ w.ofLp - x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp ≤ 0)]

/-- With `0 ≤ lam ≤ β`, `infHorizonInvarianceLMI ≤ 0` and `Ω.PosDef` give `IsGlobalCBFDecay`. -/
theorem isGlobalCBFDecay_of_infHorizonInvarianceLMI [DecidableEq ιu] {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ} (hLMI : infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0)
    (hlam₀ : 0 ≤ lam) (hlamβ : lam ≤ β) :
    IsGlobalCBFDecay A B D (linearFeedback Ω Y) Ω β := by
  intro x w hw; rw [mem_unitBallSupport_iff] at hw
  have hVx : 0 ≤ x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp := by
    simpa only [star_trivial] using hΩ.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  nlinarith [quadForm_inv_step_sub_le_of_infHorizonInvarianceLMI hΩ hLMI x w,
    mul_nonneg hlam₀ hVx, mul_le_of_le_one_right hlam₀ hw, quadCBF_def Ω x, quadCBF_def Ω
      (A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) + D.toEuclideanLin w)]

/-- Sharpness witness: `infHorizonInvarianceLMI ≤ 0` with `0 < β < lam < 1` does not imply
`IsGlobalCBFDecay` on the interior of the invariant set. -/
theorem exists_infHorizonInvarianceLMI_not_isGlobalCBFDecay :
    ∃ (A B D : Matrix (Fin 1) (Fin 1) ℝ) (β lam : ℝ) (Ω Y : Matrix (Fin 1) (Fin 1) ℝ),
      0 < β ∧ β < lam ∧ lam < 1 ∧ Ω.PosDef ∧
        infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0 ∧
        ¬ IsGlobalCBFDecay A B D (linearFeedback Ω Y) Ω β := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  refine ⟨0, (0 : Matrix (Fin 1) (Fin 1) ℝ), D, 1 / 5, 1 / 2, 1, 0,
    by norm_num, by norm_num, by norm_num, Matrix.PosDef.one, ?_, fun hdec ↦ ?_⟩
  · rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨infHorizonInvarianceLMI_isSymm 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) D (1 / 5) (1 / 2)
      isHermitian_one.isSymm 0, fun v ↦ ?_⟩
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, D]
    nlinarith [sq_nonneg (v (.inl (.inl 0))),
      sq_nonneg (v (.inl (.inr 0)) - v (.inr 0)), sq_nonneg (v (.inr 0))]
  · have hI1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    have h1 := hdec 0 (WithLp.toLp 2 (fun _ ↦ 1))
      (by rw [mem_unitBallSupport_iff]; simp [dotProduct])
    simp [quadCBF_def, hI1, dotProduct, Matrix.mulVec, D] at h1; linarith
end InvarianceLMIProof

section InitAndSafeSet
variable {ιx : Type*} [Fintype ιx] [DecidableEq ιx]

omit [DecidableEq ιx] in
private lemma le_of_dotProduct_mulVec_le_one {A B : Matrix ιx ιx ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) : (∀ x : ιx → ℝ, x ⬝ᵥ A *ᵥ x ≤ 1 → x ⬝ᵥ B *ᵥ x ≤ 1) ↔ B ≤ A := by
  refine ⟨fun himp ↦ Matrix.le_iff.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hA.isHermitian.sub (Matrix.isHermitian_iff_isSymm.mpr hB), fun x ↦ ?_⟩),
    fun hle x hx ↦ ?_⟩
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    by_cases hx : x = 0; · subst hx; simp
    have hAx : 0 < x ⬝ᵥ A *ᵥ x := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
    let r : ℝ := Real.sqrt (x ⬝ᵥ A *ᵥ x)
    have hsc : ∀ M : Matrix ιx ιx ℝ, (r⁻¹ • x) ⬝ᵥ M *ᵥ (r⁻¹ • x) = r⁻¹ ^ 2 * (x ⬝ᵥ M *ᵥ x) :=
      fun M ↦ by
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    have hB1 := himp (r⁻¹ • x) (by
      rw [hsc A, inv_pow, Real.sq_sqrt hAx.le, inv_mul_cancel₀ hAx.ne'])
    rw [hsc B, inv_pow, Real.sq_sqrt hAx.le] at hB1
    exact (div_le_one hAx).mp (by simpa [div_eq_inv_mul] using hB1)
  · have hdiff : 0 ≤ x ⬝ᵥ (A - B) *ᵥ x := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff; linarith

private lemma fromBlocks_nonneg_iff_schur₂₂ {A B C : Matrix ιx ιx ℝ} (hB : B.IsSymm)
    (hC : C.PosDef) : 0 ≤ Matrix.fromBlocks A B B C ↔ B * C⁻¹ * B ≤ A := by
  rw [← neg_nonpos, show -Matrix.fromBlocks A B B C = Matrix.fromBlocks (-A) (-B) (-B)ᵀ (-C) by
      rw [Matrix.fromBlocks_neg, Matrix.transpose_neg, hB.eq],
    Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-A) (-B) hC, Matrix.transpose_neg, hB.eq]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [Matrix.le_iff, Matrix.le_iff, zero_sub, neg_add, neg_neg, ← sub_eq_add_neg]

/-- `0 ≤ Matrix.fromBlocks R 1 1 Ω` implies `ellipsoidalInitSet R 0 ⊆ quadraticEllipsoid 0 Ω`
directly without a separate `R.PosDef` hypothesis. -/
theorem ellipsoidalInitSet_zero_subset_quadraticEllipsoid_of_fromBlocks_nonneg
    {R Ω : Matrix ιx ιx ℝ} (h : 0 ≤ Matrix.fromBlocks R 1 1 Ω) :
    ellipsoidalInitSet R 0 ⊆ Matrix.quadraticEllipsoid 0 Ω := by
  have hΩ : Ω.PosDef := by
    have hpsd := Matrix.LE.le.posSemidef h
    have hΩpsd : Ω.PosSemidef := hpsd.submatrix Sum.inr
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hΩpsd.isHermitian, fun x hx ↦ lt_of_le_of_ne
      (by simpa only [star_trivial] using hΩpsd.dotProduct_mulVec_nonneg x) fun h0 ↦ ?_⟩
    have hΩx : Ω *ᵥ x = 0 :=
      hΩpsd.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using h0.symm)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (x k))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    let t : ℝ := -((x ⬝ᵥ R *ᵥ x + 1) / (2 * (x ⬝ᵥ x)))
    have hq := hpsd.dotProduct_mulVec_nonneg (x ⊕ᵥ (t • x))
    rw [star_trivial, quadForm_fromBlocks] at hq
    simp only [Matrix.mulVec_smul, hΩx, smul_zero, add_zero, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_eq_mul] at hq
    have hval : x ⬝ᵥ R *ᵥ x + t * (x ⬝ᵥ x) + t * (x ⬝ᵥ x) = -1 := by
      dsimp [t]; field_simp [hxx.ne']; ring
    linarith
  rw [fromBlocks_nonneg_iff_schur₂₂ isHermitian_one.isSymm hΩ, Matrix.mul_one,
    Matrix.one_mul] at h
  intro x hx; rw [mem_ellipsoidalInitSet_iff, sub_nonneg] at hx
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero]
  have hdiff : 0 ≤ x.ofLp ⬝ᵥ (R - Ω⁻¹) *ᵥ x.ofLp := by
    simpa only [star_trivial] using (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff; linarith

/-- Equivalence between `ellipsoidalInitSet R 0 ⊆ Matrix.quadraticEllipsoid 0 Ω` and
`0 ≤ Matrix.fromBlocks R 1 1 Ω` when `R.PosDef` and `Ω.PosDef`. -/
theorem ellipsoidalInitSet_zero_subset_quadraticEllipsoid_iff {R Ω : Matrix ιx ιx ℝ}
    (hR : R.PosDef) (hΩ : Ω.PosDef) :
    ellipsoidalInitSet R 0 ⊆ Matrix.quadraticEllipsoid 0 Ω ↔ 0 ≤ Matrix.fromBlocks R 1 1 Ω := by
  refine ⟨fun hsub ↦ ?_, ellipsoidalInitSet_zero_subset_quadraticEllipsoid_of_fromBlocks_nonneg⟩
  rw [fromBlocks_nonneg_iff_schur₂₂ isHermitian_one.isSymm hΩ, Matrix.mul_one, Matrix.one_mul]
  exact (le_of_dotProduct_mulVec_le_one hR hΩ.inv.isHermitian.isSymm).mp fun x hx ↦ by
    have hq := hsub (by rw [mem_ellipsoidalInitSet_iff]; simpa using sub_nonneg.mpr hx)
    rwa [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero] at hq

private lemma add_mulVec_inv_mul_quad_nonneg {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    [Invertible Ω] (x v : ιx → ℝ) : 0 ≤ x ⬝ᵥ Ω⁻¹ *ᵥ x + 2 * (v ⬝ᵥ x) + v ⬝ᵥ Ω *ᵥ v := by
  have hnn : 0 ≤ (x + Ω *ᵥ v) ⬝ᵥ Ω⁻¹ *ᵥ (x + Ω *ᵥ v) := by
    simpa only [star_trivial] using hΩ.inv.posSemidef.dotProduct_mulVec_nonneg (x + Ω *ᵥ v)
  have hcross : x ⬝ᵥ Ω⁻¹ *ᵥ (Ω *ᵥ v) = v ⬝ᵥ x := by
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec, dotProduct_comm]
  have hsym : (Ω *ᵥ v) ⬝ᵥ Ω⁻¹ *ᵥ x = v ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ.inv.isHermitian.isSymm.eq,
      dotProduct_comm, hcross]
  have hquad : (Ω *ᵥ v) ⬝ᵥ Ω⁻¹ *ᵥ (Ω *ᵥ v) = v ⬝ᵥ Ω *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec, dotProduct_comm]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hnn; linarith

private lemma quadraticEllipsoid_subset_halfspace_iff {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    (v : ιx → ℝ) :
    (∀ x ∈ Matrix.quadraticEllipsoid 0 Ω, 0 ≤ v ⬝ᵥ x.ofLp + 1) ↔ v ⬝ᵥ Ω *ᵥ v ≤ 1 := by
  let _ : Invertible Ω := hΩ.isUnit.invertible
  refine ⟨fun hsub ↦ ?_, fun hv x hx ↦ ?_⟩
  · by_cases hv : v ⬝ᵥ Ω *ᵥ v = 0; · linarith
    have hvpos : 0 < v ⬝ᵥ Ω *ᵥ v := lt_of_le_of_ne
      (by simpa only [star_trivial] using hΩ.posSemidef.dotProduct_mulVec_nonneg v) (Ne.symm hv)
    let r : ℝ := Real.sqrt (v ⬝ᵥ Ω *ᵥ v); have hr : 0 < r := Real.sqrt_pos.mpr hvpos
    have hr2 : r ^ 2 = v ⬝ᵥ Ω *ᵥ v := Real.sq_sqrt hvpos.le
    have hx₀ : WithLp.toLp 2 (-(r⁻¹ • (Ω *ᵥ v))) ∈ Matrix.quadraticEllipsoid 0 Ω := by
      rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero]
      simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, Matrix.mulVec_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, Matrix.mulVec_mulVec,
        Matrix.inv_mul_of_invertible, Matrix.one_mulVec, mul_neg, neg_neg]
      rw [dotProduct_comm (Ω *ᵥ v) v, ← mul_assoc, ← sq, inv_pow, ← hr2,
        inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
    have hmem := hsub _ hx₀; simp only [dotProduct_neg, dotProduct_smul, smul_eq_mul] at hmem
    have hdiv : r⁻¹ * (v ⬝ᵥ Ω *ᵥ v) = r := by rw [← hr2]; field_simp [hr.ne']
    nlinarith
  · rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero] at hx
    linarith [add_mulVec_inv_mul_quad_nonneg hΩ x.ofLp v]

/-- **Polytopic safe-set containment**: for `Ω.PosDef`, `Matrix.quadraticEllipsoid 0 Ω ⊆
polytopicSafeSet a` if and only if `a j ⬝ᵥ Ω *ᵥ a j ≤ 1` for every `j`. -/
theorem quadraticEllipsoid_subset_polytopicSafeSet_iff {q : ℕ} {Ω : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) (a : Fin q → ιx → ℝ) :
    Matrix.quadraticEllipsoid 0 Ω ⊆ polytopicSafeSet a ↔ ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1 :=
  ⟨fun h j ↦ (quadraticEllipsoid_subset_halfspace_iff hΩ (a j)).mp fun _ hx ↦ h hx j,
    fun h _ hx j ↦ (quadraticEllipsoid_subset_halfspace_iff hΩ (a j)).mpr (h j) _ hx⟩

omit [Fintype ιx] [DecidableEq ιx] in
private lemma homogQuadMatrix_neg_coeffs (Q : Matrix ιx ιx ℝ) (b : ιx → ℝ) (c : ℝ) :
    Matrix.homogQuadMatrix (-Q) (-b) (-c) = -Matrix.homogQuadMatrix Q b c := by
  ext (i | _) (j | _) <;> simp

/-- Equivalence between the homogenized S-lemma LMI and `v ⬝ᵥ Ω *ᵥ v ≤ 1` for `Ω.PosDef`. -/
theorem exists_sLemma_lmi_iff_dotProduct_le_one {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    (v : ιx → ℝ) :
    (∃ lam : ℝ, 1 / 2 ≤ lam ∧ 0 ≤ Matrix.homogQuadMatrix Ω⁻¹ (lam • v) (2 * lam - 1)) ↔
      v ⬝ᵥ Ω *ᵥ v ≤ 1 := by
  let _ : Invertible Ω := hΩ.isUnit.invertible
  refine ⟨fun ⟨lam, hlam, hLMI⟩ ↦ ?_, fun hv ↦ ⟨1, by norm_num, ?_⟩⟩
  · have h0 : Matrix.homogQuadMatrix (-Ω⁻¹) (-(lam • v)) (-(2 * lam - 1)) ≤ 0 := by
      rw [homogQuadMatrix_neg_coeffs, Matrix.le_iff, zero_sub, neg_neg,
        ← Matrix.nonneg_iff_posSemidef]; exact hLMI
    have hq := (Matrix.homogQuadMatrix_le_zero_iff.mp h0).2 (-(lam • (Ω *ᵥ v)))
    simp only [Matrix.inhomogQuad_apply, Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, neg_dotProduct, Matrix.mulVec_mulVec,
      Matrix.neg_mul, Matrix.inv_mul_of_invertible, Matrix.neg_mulVec, Matrix.one_mulVec,
      neg_neg] at hq
    rw [dotProduct_comm (Ω *ᵥ v) v] at hq
    nlinarith [sq_nonneg (lam - 1), sq_pos_of_pos (by linarith : 0 < lam)]
  · have h0 : Matrix.homogQuadMatrix (-Ω⁻¹) (-((1 : ℝ) • v)) (-(2 * (1 : ℝ) - 1)) ≤ 0 := by
      rw [Matrix.homogQuadMatrix_le_zero_iff]
      refine ⟨hΩ.inv.isHermitian.isSymm.neg, fun x ↦ ?_⟩
      simp only [Matrix.inhomogQuad_apply, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct,
        one_smul]; linarith [add_mulVec_inv_mul_quad_nonneg hΩ x v]
    rwa [homogQuadMatrix_neg_coeffs, Matrix.le_iff, zero_sub, neg_neg,
      ← Matrix.nonneg_iff_posSemidef] at h0

/-- **S-lemma characterization of polytopic safe-set containment**: for `Ω.PosDef`,
`Matrix.quadraticEllipsoid 0 Ω ⊆ polytopicSafeSet a` iff every constraint admits a multiplier
`lam ≥ 1 / 2`. -/
theorem quadraticEllipsoid_subset_polytopicSafeSet_iff_exists_sLemma {q : ℕ} {Ω : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) (a : Fin q → ιx → ℝ) :
    Matrix.quadraticEllipsoid 0 Ω ⊆ polytopicSafeSet a ↔
      ∀ j : Fin q, ∃ lam : ℝ, 1 / 2 ≤ lam ∧
        ∀ x : ιx → ℝ, 0 ≤ 2 * lam * (a j ⬝ᵥ x + 1) - (1 - x ⬝ᵥ Ω⁻¹ *ᵥ x) := by
  rw [quadraticEllipsoid_subset_polytopicSafeSet_iff hΩ a]
  refine forall_congr' fun j ↦ ?_; rw [← exists_sLemma_lmi_iff_dotProduct_le_one hΩ (a j)]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  rw [← neg_nonpos, ← homogQuadMatrix_neg_coeffs, Matrix.homogQuadMatrix_le_zero_iff,
    and_iff_right hΩ.inv.isHermitian.isSymm.neg]
  refine forall_congr' fun x ↦ ?_
  simp only [Matrix.inhomogQuad_apply, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct,
    smul_dotProduct, smul_eq_mul]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
end InitAndSafeSet

end GeometricLemmas

/-! ### 4. Ellipsoidal Volume–Determinant Equivalence and Ellipsoidal Safe-Set LMI -/
section VolumeAndEllipsoidSafeSet
variable {ιx : Type*} [Fintype ιx] [DecidableEq ιx]

/-- **Ellipsoidal volume formula**: for `Ω.PosDef`, `volume (Matrix.quadraticEllipsoid 0 Ω)`
equals `ENNReal.ofReal (Real.sqrt Ω.det)` times the unit Euclidean ball volume. -/
theorem volume_quadraticEllipsoid_eq {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) :
    volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ιx) Ω) =
      ENNReal.ofReal (Real.sqrt Ω.det) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ ιx) 1) := by
  let E : Matrix ιx ιx ℝ := CFC.sqrt Ω
  rw [Matrix.quadraticEllipsoid_eq_factorizedEllipsoid 0 hΩ
    (Matrix.PosSemidef.sqrt_mul_transpose_sqrt hΩ.posSemidef).symm,
    Matrix.factorizedEllipsoid_def]
  have himg : (fun u : EuclideanSpace ℝ ιx ↦ 0 + E.toEuclideanLin u) ''
      Metric.closedBall (0 : EuclideanSpace ℝ ιx) 1 =
        E.toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ ιx) 1 := by simp [zero_add]
  have hdet : LinearMap.det E.toEuclideanLin = Real.sqrt Ω.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
      Matrix.PosSemidef.det_sqrt hΩ.posSemidef]; simp
  rw [himg, MeasureTheory.Measure.addHaar_image_linearMap, hdet,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Volume comparison of zero-centered quadratic ellipsoids reduces to determinant comparison. -/
theorem volume_quadraticEllipsoid_le_iff {Ω₁ Ω₂ : Matrix ιx ιx ℝ} (hΩ₁ : Ω₁.PosDef)
    (hΩ₂ : Ω₂.PosDef) :
    volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ιx) Ω₁) ≤
        volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ιx) Ω₂) ↔ Ω₁.det ≤ Ω₂.det := by
  have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ ιx) 1) :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hntop : volume (Metric.closedBall (0 : EuclideanSpace ℝ ιx) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ιx) 1).measure_lt_top.ne
  rw [volume_quadraticEllipsoid_eq hΩ₁, volume_quadraticEllipsoid_eq hΩ₂,
    ENNReal.mul_le_mul_iff_left hpos.ne' hntop,
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _), Real.sqrt_le_sqrt_iff hΩ₂.det_pos.le]

/-- Volume comparison of zero-centered quadratic ellipsoids reduces to `log det` comparison. -/
theorem volume_quadraticEllipsoid_le_iff_log_det {Ω₁ Ω₂ : Matrix ιx ιx ℝ} (hΩ₁ : Ω₁.PosDef)
    (hΩ₂ : Ω₂.PosDef) :
    volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ιx) Ω₁) ≤
        volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ιx) Ω₂) ↔
      Real.log Ω₁.det ≤ Real.log Ω₂.det := by
  rw [volume_quadraticEllipsoid_le_iff hΩ₁ hΩ₂, Real.log_le_log_iff hΩ₁.det_pos hΩ₂.det_pos]

/-- **Ellipsoidal safe-set containment equivalence**: for `Ω.PosDef` and `S.PosDef`,
`Matrix.quadraticEllipsoid 0 Ω ⊆ ellipsoidalInitSet S 0` iff `0 ≤ Matrix.fromBlocks Ω Ω Ω S⁻¹`. -/
theorem quadraticEllipsoid_subset_ellipsoidalInitSet_zero_iff {Ω S : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) (hS : S.PosDef) :
    Matrix.quadraticEllipsoid 0 Ω ⊆ ellipsoidalInitSet S 0 ↔ 0 ≤ Matrix.fromBlocks Ω Ω Ω S⁻¹ := by
  let _ : Invertible Ω := hΩ.isUnit.invertible; let _ : Invertible S := hS.isUnit.invertible
  have hsub : Matrix.quadraticEllipsoid 0 Ω ⊆ ellipsoidalInitSet S 0 ↔ S ≤ Ω⁻¹ := by
    rw [← le_of_dotProduct_mulVec_le_one hΩ.inv hS.isHermitian.isSymm]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · simpa [mem_ellipsoidalInitSet_iff, sub_nonneg] using
        h (by rwa [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero])
    · rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero] at hx
      rw [mem_ellipsoidalInitSet_iff, sub_nonneg]; exact h x.ofLp hx
  have hcong : S ≤ Ω⁻¹ ↔ Ω * S * Ω ≤ Ω := by
    rw [Matrix.le_iff, Matrix.le_iff]; refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have hc := hle.conjTranspose_mul_mul_same Ω
      rwa [show Ωᴴ * (Ω⁻¹ - S) * Ω = Ω - Ω * S * Ω by
        rw [hΩ.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_inv_of_invertible,
          Matrix.one_mul]] at hc
    · have hc := hle.conjTranspose_mul_mul_same Ω⁻¹
      rwa [show Ω⁻¹ᴴ * (Ω - Ω * S * Ω) * Ω⁻¹ = Ω⁻¹ - S by
        rw [hΩ.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.inv_mul_of_invertible,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
          Matrix.mul_one, ← Matrix.mul_assoc Ω⁻¹ Ω S, Matrix.inv_mul_of_invertible,
          Matrix.one_mul]] at hc
  rw [fromBlocks_nonneg_iff_schur₂₂ hΩ.isHermitian.isSymm hS.inv, Matrix.inv_inv_of_invertible]
  exact hsub.trans hcong
end VolumeAndEllipsoidSafeSet

/-! ### 5. Main Co-Design Theorems and Parameter-Feasibility Remarks -/
section MainTheorems
variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιw]

/-- **Deterministic infinite-horizon co-design theorem**: any feasible `(Ω, Y)` of
`IsInfHorizonFeasible` with `0 ≤ β`, `0 ≤ lam ≤ 1` yields a robust positive invariant ellipsoid
satisfying `ℐ ⊆ ℬ ⊆ 𝒮` and worst-case infinite-horizon safety. -/
theorem convex_design_infHorizon_robust [DecidableEq ιu] [Fintype ιw] {q : ℕ}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    (hβ : 0 ≤ β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hFeas : IsInfHorizonFeasible A B D R a β lam Ω Y) :
    IsRobustInvariantStep A B D (linearFeedback Ω Y) Ω ∧
      Dynamics.IsRobustPositiveInvariantSet (fun x w ↦
        A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) + D.toEuclideanLin w)
        (polytopicSafeSet a) (unitBallSupport ιw) (Matrix.quadraticEllipsoid 0 Ω) ∧
      (ellipsoidalInitSet R 0 ⊆ Matrix.quadraticEllipsoid 0 Ω ∧
        Matrix.quadraticEllipsoid 0 Ω ⊆ polytopicSafeSet a) ∧
      IsRobustInfHorizonSafe A B D (linearFeedback Ω Y)
        (ellipsoidalInitSet R 0) (polytopicSafeSet a) (unitBallSupport ιw) := by
  have hstep := isRobustInvariantStep_of_infHorizonInvarianceLMI hFeas.1 hFeas.2.1 hβ hlam₀ hlam₁
  have hI := ellipsoidalInitSet_zero_subset_quadraticEllipsoid_of_fromBlocks_nonneg hFeas.2.2.1
  have hS := (quadraticEllipsoid_subset_polytopicSafeSet_iff hFeas.1 a).mpr hFeas.2.2.2
  have hinv := (isRobustInvariantStep_iff_isRobustPositiveInvariantSet hS).mp hstep
  exact ⟨hstep, hinv, ⟨hI, hS⟩,
    isRobustInfHorizonSafe_of_isRobustPositiveInvariantSet A B D (linearFeedback Ω Y) hinv hI⟩

/-- **Infinite-horizon co-design theorem**: under bounded-support almost-sure disturbances, any
feasible `(Ω, Y)` with `0 ≤ β`, `0 ≤ lam ≤ 1` certifies robust invariance, `ℐ ⊆ ℬ ⊆ 𝒮`, and
worst-case and almost-sure infinite-horizon safety. -/
theorem convex_design_infHorizon [DecidableEq ιu] [Fintype ιw] {q : ℕ} {Ωp : Type*}
    {mΩ : MeasurableSpace Ωp} {P : Measure Ωp} {w : ℕ → Ωp → EuclideanSpace ℝ ιw}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    (hβ : 0 ≤ β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hFeas : IsInfHorizonFeasible A B D R a β lam Ω Y)
    (hw : ∀ t, ∀ᵐ ω ∂P, w t ω ∈ unitBallSupport ιw) :
    IsRobustInvariantStep A B D (linearFeedback Ω Y) Ω ∧
      Dynamics.IsRobustPositiveInvariantSet (fun x d ↦
        A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) + D.toEuclideanLin d)
        (polytopicSafeSet a) (unitBallSupport ιw) (Matrix.quadraticEllipsoid 0 Ω) ∧
      (ellipsoidalInitSet R 0 ⊆ Matrix.quadraticEllipsoid 0 Ω ∧
        Matrix.quadraticEllipsoid 0 Ω ⊆ polytopicSafeSet a) ∧
      IsRobustInfHorizonSafe A B D (linearFeedback Ω Y)
        (ellipsoidalInitSet R 0) (polytopicSafeSet a) (unitBallSupport ιw) ∧
      IsInfHorizonSafe A B D (linearFeedback Ω Y)
        (ellipsoidalInitSet R 0) (polytopicSafeSet a) P w := by
  obtain ⟨hstep, hinv, hcont, hrob⟩ := convex_design_infHorizon_robust hβ hlam₀ hlam₁ hFeas
  exact ⟨hstep, hinv, hcont, hrob, hrob.isInfHorizonSafe hw⟩

/-- Under `IsDisturbanceLaw P w c` with `w 0 ∈ unitBallSupport ιw` a.s., any feasible `(Ω, Y)`
with `0 ≤ β`, `0 ≤ lam ≤ 1` certifies almost-sure infinite-horizon safety. -/
theorem convex_design_infHorizon_of_isDisturbanceLaw [DecidableEq ιu] [Fintype ιw] {q : ℕ}
    {Ωp : Type*} {mΩ : MeasurableSpace Ωp} {P : Measure Ωp} {w : ℕ → Ωp → EuclideanSpace ℝ ιw}
    {c : NNReal} (hlaw : IsDisturbanceLaw P w c) (h0 : ∀ᵐ ω ∂P, w 0 ω ∈ unitBallSupport ιw)
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    (hβ : 0 ≤ β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hFeas : IsInfHorizonFeasible A B D R a β lam Ω Y) :
    IsInfHorizonSafe A B D (linearFeedback Ω Y)
      (ellipsoidalInitSet R 0) (polytopicSafeSet a) P w := by
  have hmeas : MeasurableSet (unitBallSupport ιw) := measurableSet_closedBall
  have hall : ∀ t, ∀ᵐ ω ∂P, w t ω ∈ unitBallSupport ιw := fun t ↦ by
    rw [ae_iff] at h0 ⊢
    have hmap0 : P.map (w 0) (unitBallSupport ιw)ᶜ = 0 := by
      rwa [Measure.map_apply (hlaw.1 0) hmeas.compl]
    have hmapt : P.map (w t) (unitBallSupport ιw)ᶜ = 0 := by rwa [hlaw.2.2.1 t]
    rwa [Measure.map_apply (hlaw.1 t) hmeas.compl] at hmapt
  exact (convex_design_infHorizon hβ hlam₀ hlam₁ hFeas hall).2.2.2.2

/-- **Maximum-volume optimality**: any feasible `(Ω, Y)` maximizing `Real.log Ω.det` over
`IsInfHorizonFeasible` maximizes `volume (Matrix.quadraticEllipsoid 0 Ω)` over feasible
`(Ω', Y')`. -/
theorem convex_design_max_volume {q : ℕ} {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ} {a : Fin q → ιx → ℝ} {β lam : ℝ}
    {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} (hFeas : IsInfHorizonFeasible A B D R a β lam Ω Y)
    (hopt : ∀ Ω' Y', IsInfHorizonFeasible A B D R a β lam Ω' Y' →
      Real.log Ω'.det ≤ Real.log Ω.det) :
    ∀ Ω' Y', IsInfHorizonFeasible A B D R a β lam Ω' Y' →
      volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ιx) Ω') ≤
        volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ιx) Ω) :=
  fun _ _ hFeas' ↦
    (volume_quadraticEllipsoid_le_iff_log_det hFeas'.1 hFeas.1).mpr (hopt _ _ hFeas')

/-- When `ιx` is nonempty and `1 - β < lam`, the infinite-horizon co-design SDP is infeasible. -/
theorem isInfHorizonFeasible_false_of_one_sub_beta_lt_lam [Nonempty ιx] {q : ℕ}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    (hgt : 1 - β < lam) : ¬ IsInfHorizonFeasible A B D R a β lam Ω Y := by
  intro hFeas; let i₀ : ιx := Classical.arbitrary ιx
  have hpsd : (-infHorizonInvarianceLMI A B D β lam Ω Y).PosSemidef := by
    simpa [zero_sub] using Matrix.le_iff.mp hFeas.2.1
  have hdiag : (-(1 - β) + lam) * Ω i₀ i₀ ≤ 0 := by
    simpa only [Matrix.neg_apply, infHorizonInvarianceLMI_inl_inl_inl_inl, neg_nonneg] using
      hpsd.diag_nonneg (i := .inl (.inl i₀))
  linarith [mul_pos (by linarith : 0 < -(1 - β) + lam) (hFeas.1.diag_pos (i := i₀))]

/-- When `ιx` is nonempty, `0 < β`, and `1 ≤ lam`, the co-design SDP is infeasible. -/
theorem isInfHorizonFeasible_false_of_one_le_lam [Nonempty ιx] {q : ℕ}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    (hβ : 0 < β) (hlam : 1 ≤ lam) : ¬ IsInfHorizonFeasible A B D R a β lam Ω Y :=
  isInfHorizonFeasible_false_of_one_sub_beta_lt_lam (by linarith)

/-- When `ιw` is nonempty and `lam < 0`, the infinite-horizon co-design SDP is infeasible. -/
theorem isInfHorizonFeasible_false_of_lam_lt_zero [Nonempty ιw] {q : ℕ}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    (hlam : lam < 0) : ¬ IsInfHorizonFeasible A B D R a β lam Ω Y := by
  intro hFeas
  have hpsd : (-infHorizonInvarianceLMI A B D β lam Ω Y).PosSemidef := by
    simpa [zero_sub] using Matrix.le_iff.mp hFeas.2.1
  have hdiag := hpsd.diag_nonneg (i := .inl (.inr (Classical.arbitrary ιw)))
  simp only [Matrix.neg_apply, infHorizonInvarianceLMI_inl_inr_inl_inr, Matrix.one_apply_eq,
    mul_one, neg_neg] at hdiag; linarith

/-- When `lam = 0` and `D ≠ 0`, the infinite-horizon co-design SDP is infeasible. -/
theorem isInfHorizonFeasible_false_of_lam_eq_zero_of_D_ne_zero {q : ℕ}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    (hlam : lam = 0) (hD : D ≠ 0) : ¬ IsInfHorizonFeasible A B D R a β lam Ω Y := by
  intro hFeas; subst hlam
  obtain ⟨i, j, hij⟩ : ∃ (i : ιx) (j : ιw), D i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hD (Matrix.ext fun i j ↦ hall i j)
  let t : ℝ := (Ω i i + 1) / (2 * D i j)
  have hpsd : (-infHorizonInvarianceLMI A B D β 0 Ω Y).PosSemidef := by
    simpa [zero_sub] using Matrix.le_iff.mp hFeas.2.1
  let p : (ιx ⊕ ιw) ⊕ ιx := .inl (.inr j); let q' : (ιx ⊕ ιw) ⊕ ιx := .inr i
  have hnn := (hpsd.submatrix ![p, q']).dotProduct_mulVec_nonneg ![t, 1]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Matrix.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, p, q',
    infHorizonInvarianceLMI_inl_inr_inl_inr, infHorizonInvarianceLMI_inl_inr_inr,
    infHorizonInvarianceLMI_inr_inl_inr, infHorizonInvarianceLMI_inr_inr, Matrix.transpose_apply,
    zero_mul, neg_zero, zero_add, one_mul, mul_one] at hnn
  have hval : 2 * t * D i j - Ω i i = 1 := by dsimp [t]; field_simp [hij]; ring
  linarith

/-- Non-vacuity witness: a nontrivial controlled two-dimensional system with nonzero disturbance
admits a strictly feasible solution of `IsInfHorizonFeasible`. -/
theorem exists_isInfHorizonFeasible_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let a : Fin 4 → Fin 2 → ℝ :=
      ![Pi.single 0 1, Pi.single 0 (-1), Pi.single 1 1, Pi.single 1 (-1)]
    ∃ Ω Y : Matrix (Fin 2) (Fin 2) ℝ, IsInfHorizonFeasible A B D R a (1 / 2) (1 / 4) Ω Y := by
  intro A B D R a
  refine ⟨1, -(1 / 2 : ℝ) • 1, Matrix.PosDef.one, ?_, ?_, fun j ↦ ?_⟩
  · rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨infHorizonInvarianceLMI_isSymm A B D (1 / 2) (1 / 4) isHermitian_one.isSymm _,
      fun v ↦ ?_⟩
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, A, B, D]
    norm_num
    nlinarith [sq_nonneg (v (.inl (.inl 0))), sq_nonneg (v (.inl (.inl 1))),
      sq_nonneg (v (.inl (.inr 0)) - v (.inr 0)), sq_nonneg (v (.inl (.inr 1)) - v (.inr 1)),
      sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1))]
  · rw [fromBlocks_nonneg_iff_schur₂₂ isHermitian_one.isSymm Matrix.PosDef.one, Matrix.mul_one,
      Matrix.one_mul, Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.le_iff,
      show R - 1 = (3 : ℝ) • 1 by ext i j; simp [R]; ring]
    exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
  · fin_cases j <;> simp [a, dotProduct, Fin.sum_univ_two]
end MainTheorems
end Papers.arxiv_2505_08559
end
