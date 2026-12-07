module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sandeep Banik and Naira Hovakimyan, "Flip-Team: Cooperative Takeover Games with Stochastic Human
Override", arXiv:2608.16311 (v1), https://arxiv.org/abs/2608.16311. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_16311.GeneralPolicy
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Quadratic Flip-Team Systems: Matrix Recursions and Global Quadratic Bounds

Formalizes Section IV of Sandeep Banik and Naira
Hovakimyan, *Flip-Team: Cooperative Takeover Games with Stochastic Human Override*
(`arXiv:2608.16311v1`, `FT_LQ.tex`), including the discrete-time
linear-quadratic system specification, Assumption 2 linear
state-feedback control policies `u_k(x) = K_k x` and `w_k(x) = W_k x`, closed-loop matrices
`\tilde{B}_k` and `\tilde{C}_k`, bridge to `TakeoverGame`, pointwise LQ switching policies,
matrix value recursions, symmetry and positive-definiteness
preservation, and global quadratic upper bounds on both the paper value recursion and Bellman
optimal value recursion.

## Main declarations

- `Papers.arxiv_2608_16311.LQTakeoverSystem`,
  `Papers.arxiv_2608_16311.LQTakeoverSystem.HasUnitOverrideProb`,
  `Papers.arxiv_2608_16311.LQTakeoverSystem.HasPosDefCosts`,
  `Papers.arxiv_2608_16311.LQTakeoverSystem.HasSymmPosSemidefCosts`: finite-horizon linear
  system with quadratic state and takeover costs.
- `Papers.arxiv_2608_16311.LQLinearFeedback`: linear state-feedback gains `(K_k, W_k)`, inducing
  `closedLoopB`, `closedLoopC`, `controlH`, and `controlA`.
- `Papers.arxiv_2608_16311.LQTakeoverSystem.toTakeoverGame`: canonical embedding of an LQ
  system into `TakeoverGame L n m q`.
- `Papers.arxiv_2608_16311.lqMatrixPair`, `Papers.arxiv_2608_16311.lqMatrixH`,
  `Papers.arxiv_2608_16311.lqMatrixA`, `Papers.arxiv_2608_16311.lqMatrixDiff`: backward matrix
  value recursions with terminal
  boundary `G_{L+1}^α`.
- `Papers.arxiv_2608_16311.lqMatrix_isHermitian`, `Papers.arxiv_2608_16311.lqMatrix_posDef`:
  preservation of symmetry and positive definiteness along the backward LQ recursion.
- `Papers.arxiv_2608_16311.lqPaperPolicyH`, `Papers.arxiv_2608_16311.lqPaperPolicyA`,
  `Papers.arxiv_2608_16311.lqOptimalPolicyH`, `Papers.arxiv_2608_16311.lqOptimalPolicyA`:
  state-dependent LQ switching policies from Corollary 1 and their Bellman Pareto-dominant
  counterparts.
- `Papers.arxiv_2608_16311.optimalValueFrom_le_lqQuadForm`,
  `Papers.arxiv_2608_16311.expectedCost_optimalPolicy_le_lqQuadForm`,
  `Papers.arxiv_2608_16311.dotProduct_add_mulVec`,
  `Papers.arxiv_2608_16311.dotProduct_sub_mulVec`,
  `Papers.arxiv_2608_16311.dotProduct_smul_mulVec`: quadratic-form identities and global
  quadratic upper bounds `V_k^α(x) ≤ xᵀ P_k^α x` without definiteness assumptions on
  `\tilde{P}_{k+1}`.

## Source correspondence

- `FT_LQ.tex` (lines 1–130):
  - `\label{eq:H_control_dynamics}`, `\label{eq:cost_quad}`:
    `LQTakeoverSystem`.
  - `\label{ast:linear_control_space}`,
    `\label{eq:dynamics_HA_compact}`: `LQLinearFeedback`, `LQLinearFeedback.closedLoopB`,
    `LQLinearFeedback.closedLoopC`.
  - `\label{cor:NE_Val_FDC_H}`, `\label{eq:Val_quadcost_A}`: `lqMatrixPair`, `lqPaperPolicyH`,
    `lqPaperPolicyA`, `optimalValueFrom_le_lqQuadForm`, `expectedCost_optimalPolicy_le_lqQuadForm`.

## Formalization Notes

See `Papers/arxiv_2608_16311/LinearQuadraticExact.lean` and `README.md#formalization-notes`
(Item 2) for why equality `v_k^α(x) = xᵀ P_k^α x` requires matrix-definiteness conditions when
`n ≥ 2` and fails in general when `\tilde{P}_{k+1}` has mixed-sign quadratic forms across states.
-/

public section

namespace Papers.arxiv_2608_16311

open scoped Matrix

section LQSystemAndFeedback

/-- Finite-horizon linear-quadratic `Flip-Team` system parameters. Includes state dimension `n`,
human/autonomous input
dimensions `m, q`, system matrices `(E_k, B_k, C_k)`, override probabilities `p_k`, and quadratic
state/terminal/takeover cost matrices `(G_k^α, G_{L+1}^α, H_k, A_k)`. -/
@[ext]
structure LQTakeoverSystem (L n m q : ℕ) where
  /-- State transition matrix $E_k \in \mathbb{R}^{n \times n}$. -/
  matE : Fin L → Matrix (Fin n) (Fin n) ℝ
  /-- Human control matrix $B_k \in \mathbb{R}^{n \times m}$. -/
  matB : Fin L → Matrix (Fin n) (Fin m) ℝ
  /-- Autonomous control matrix $C_k \in \mathbb{R}^{n \times q}$. -/
  matC : Fin L → Matrix (Fin n) (Fin q) ℝ
  /-- Human override success probability $p_k$. -/
  overrideProb : Fin L → ℝ
  /-- Stage cost matrix $G_k^\alpha \in \mathbb{R}^{n \times n}$ for $\alpha \in \{H, A\}$. -/
  costG : Fin L → Authority → Matrix (Fin n) (Fin n) ℝ
  /-- Terminal cost matrix $G_{L+1}^\alpha \in \mathbb{R}^{n \times n}$. -/
  terminalCostG : Authority → Matrix (Fin n) (Fin n) ℝ
  /-- Human takeover cost matrix $H_k \in \mathbb{R}^{n \times n}$. -/
  costH : Fin L → Matrix (Fin n) (Fin n) ℝ
  /-- Autonomous takeover cost matrix $A_k \in \mathbb{R}^{n \times n}$. -/
  costA : Fin L → Matrix (Fin n) (Fin n) ℝ

namespace LQTakeoverSystem

/-- Condition that every override probability `S.overrideProb k` lies in `(0, 1)`. -/
@[expose] def HasUnitOverrideProb {L n m q : ℕ} (S : LQTakeoverSystem L n m q) : Prop :=
  ∀ k : Fin L, 0 < S.overrideProb k ∧ S.overrideProb k < 1

/-- Definitional equality for `LQTakeoverSystem.HasUnitOverrideProb`. -/
theorem hasUnitOverrideProb_def {L n m q : ℕ} (S : LQTakeoverSystem L n m q) :
    S.HasUnitOverrideProb = ∀ k : Fin L, 0 < S.overrideProb k ∧ S.overrideProb k < 1 := rfl

@[simp, grind =]
theorem hasUnitOverrideProb_iff {L n m q : ℕ} {S : LQTakeoverSystem L n m q} :
    S.HasUnitOverrideProb ↔ ∀ k : Fin L, 0 < S.overrideProb k ∧ S.overrideProb k < 1 :=
  Iff.rfl

/-- Condition that all quadratic cost matrices `(costG, terminalCostG, costH, costA)` are
symmetric positive definite (`Matrix.PosDef`), matching `\label{eq:cost_quad}`. -/
@[expose] def HasPosDefCosts {L n m q : ℕ} (S : LQTakeoverSystem L n m q) : Prop :=
  (∀ k α, (S.costG k α).PosDef) ∧ (∀ α, (S.terminalCostG α).PosDef) ∧
    (∀ k, (S.costH k).PosDef) ∧ (∀ k, (S.costA k).PosDef)

/-- Definitional equality for `LQTakeoverSystem.HasPosDefCosts`. -/
theorem hasPosDefCosts_def {L n m q : ℕ} (S : LQTakeoverSystem L n m q) :
    S.HasPosDefCosts =
      ((∀ k α, (S.costG k α).PosDef) ∧ (∀ α, (S.terminalCostG α).PosDef) ∧
        (∀ k, (S.costH k).PosDef) ∧ (∀ k, (S.costA k).PosDef)) := rfl

@[simp, grind =]
theorem hasPosDefCosts_iff {L n m q : ℕ} {S : LQTakeoverSystem L n m q} :
    S.HasPosDefCosts ↔
      (∀ k α, (S.costG k α).PosDef) ∧ (∀ α, (S.terminalCostG α).PosDef) ∧
        (∀ k, (S.costH k).PosDef) ∧ (∀ k, (S.costA k).PosDef) := Iff.rfl

/-- Weaker condition that all quadratic cost matrices are symmetric positive semidefinite
(`Matrix.PosSemidef`). -/
@[expose] def HasSymmPosSemidefCosts {L n m q : ℕ} (S : LQTakeoverSystem L n m q) : Prop :=
  (∀ k α, (S.costG k α).PosSemidef) ∧ (∀ α, (S.terminalCostG α).PosSemidef) ∧
    (∀ k, (S.costH k).PosSemidef) ∧ (∀ k, (S.costA k).PosSemidef)

/-- Definitional equality for `LQTakeoverSystem.HasSymmPosSemidefCosts`. -/
theorem hasSymmPosSemidefCosts_def {L n m q : ℕ} (S : LQTakeoverSystem L n m q) :
    S.HasSymmPosSemidefCosts =
      ((∀ k α, (S.costG k α).PosSemidef) ∧ (∀ α, (S.terminalCostG α).PosSemidef) ∧
        (∀ k, (S.costH k).PosSemidef) ∧ (∀ k, (S.costA k).PosSemidef)) := rfl

@[simp, grind =]
theorem hasSymmPosSemidefCosts_iff {L n m q : ℕ} {S : LQTakeoverSystem L n m q} :
    S.HasSymmPosSemidefCosts ↔
      (∀ k α, (S.costG k α).PosSemidef) ∧ (∀ α, (S.terminalCostG α).PosSemidef) ∧
        (∀ k, (S.costH k).PosSemidef) ∧ (∀ k, (S.costA k).PosSemidef) := Iff.rfl

/-- Positive-definite LQ cost matrices automatically satisfy `HasSymmPosSemidefCosts`. -/
theorem HasPosDefCosts.hasSymmPosSemidefCosts {L n m q : ℕ} {S : LQTakeoverSystem L n m q}
    (hpd : S.HasPosDefCosts) : S.HasSymmPosSemidefCosts :=
  ⟨fun k α ↦ (hpd.1 k α).posSemidef, fun α ↦ (hpd.2.1 α).posSemidef,
    fun k ↦ (hpd.2.2.1 k).posSemidef, fun k ↦ (hpd.2.2.2 k).posSemidef⟩

/-- Converts an `LQTakeoverSystem` into a general `TakeoverGame L n m q` with linear dynamics
`E_k x + B_k u`, `E_k x + C_k w` and quadratic costs `xᵀ M x`. -/
@[expose] def toTakeoverGame {L n m q : ℕ} (S : LQTakeoverSystem L n m q) :
    TakeoverGame L n m q where
  dynamicsH k x u := S.matE k *ᵥ x + S.matB k *ᵥ u
  dynamicsA k x w := S.matE k *ᵥ x + S.matC k *ᵥ w
  overrideProb := S.overrideProb
  stageCost k x α := x ⬝ᵥ S.costG k α *ᵥ x
  terminalCost x α := x ⬝ᵥ S.terminalCostG α *ᵥ x
  takeoverCostH k x := x ⬝ᵥ S.costH k *ᵥ x
  takeoverCostA k x := x ⬝ᵥ S.costA k *ᵥ x

@[simp] theorem toTakeoverGame_dynamicsH {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (k : Fin L) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    S.toTakeoverGame.dynamicsH k x u = S.matE k *ᵥ x + S.matB k *ᵥ u := rfl

@[simp] theorem toTakeoverGame_dynamicsA {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (k : Fin L) (x : Fin n → ℝ) (w : Fin q → ℝ) :
    S.toTakeoverGame.dynamicsA k x w = S.matE k *ᵥ x + S.matC k *ᵥ w := rfl

@[simp] theorem toTakeoverGame_overrideProb {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (k : Fin L) : S.toTakeoverGame.overrideProb k = S.overrideProb k := rfl

@[simp] theorem toTakeoverGame_stageCost {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (k : Fin L) (x : Fin n → ℝ) (α : Authority) :
    S.toTakeoverGame.stageCost k x α = x ⬝ᵥ S.costG k α *ᵥ x := rfl

@[simp] theorem toTakeoverGame_terminalCost {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (x : Fin n → ℝ) (α : Authority) :
    S.toTakeoverGame.terminalCost x α = x ⬝ᵥ S.terminalCostG α *ᵥ x := rfl

@[simp] theorem toTakeoverGame_takeoverCostH {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (k : Fin L) (x : Fin n → ℝ) :
    S.toTakeoverGame.takeoverCostH k x = x ⬝ᵥ S.costH k *ᵥ x := rfl

@[simp] theorem toTakeoverGame_takeoverCostA {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (k : Fin L) (x : Fin n → ℝ) :
    S.toTakeoverGame.takeoverCostA k x = x ⬝ᵥ S.costA k *ᵥ x := rfl

/-- Override-probability preservation under `toTakeoverGame`. -/
theorem toTakeoverGame_hasUnitOverrideProb {L n m q : ℕ} {S : LQTakeoverSystem L n m q}
    (hp : S.HasUnitOverrideProb) : S.toTakeoverGame.HasUnitOverrideProb := hp

/-- Positive-semidefinite quadratic cost matrices induce `TakeoverGame.HasNonnegCosts`
(`Assumption 1`). -/
theorem HasSymmPosSemidefCosts.toTakeoverGame_hasNonnegCosts {L n m q : ℕ}
    {S : LQTakeoverSystem L n m q} (hpsd : S.HasSymmPosSemidefCosts) :
    S.toTakeoverGame.HasNonnegCosts := by
  refine ⟨fun k x α ↦ ?_, fun x α ↦ ?_, fun k x ↦ ?_, fun k x ↦ ?_⟩
  · simpa using (hpsd.1 k α).dotProduct_mulVec_nonneg x
  · simpa using (hpsd.2.1 α).dotProduct_mulVec_nonneg x
  · simpa using (hpsd.2.2.1 k).dotProduct_mulVec_nonneg x
  · simpa using (hpsd.2.2.2 k).dotProduct_mulVec_nonneg x

/-- Positive-definite quadratic cost matrices induce `TakeoverGame.HasNonnegCosts`. -/
theorem HasPosDefCosts.toTakeoverGame_hasNonnegCosts {L n m q : ℕ}
    {S : LQTakeoverSystem L n m q} (hpd : S.HasPosDefCosts) :
    S.toTakeoverGame.HasNonnegCosts :=
  hpd.hasSymmPosSemidefCosts.toTakeoverGame_hasNonnegCosts

end LQTakeoverSystem

/-- Linear state-feedback control gains `(K_k, W_k)`. -/
@[ext]
structure LQLinearFeedback (L n m q : ℕ) where
  /-- Human feedback gain matrix $K_k \in \mathbb{R}^{m \times n}$. -/
  gainK : Fin L → Matrix (Fin m) (Fin n) ℝ
  /-- Autonomous feedback gain matrix $W_k \in \mathbb{R}^{q \times n}$. -/
  gainW : Fin L → Matrix (Fin q) (Fin n) ℝ

namespace LQLinearFeedback

/-- Linear human control policy $u_k(x) = K_k x$. -/
@[expose] def controlH {L n m q : ℕ} (F : LQLinearFeedback L n m q) :
    Fin L → (Fin n → ℝ) → Fin m → ℝ :=
  fun k x ↦ F.gainK k *ᵥ x

/-- Linear autonomous control policy $w_k(x) = W_k x$. -/
@[expose] def controlA {L n m q : ℕ} (F : LQLinearFeedback L n m q) :
    Fin L → (Fin n → ℝ) → Fin q → ℝ :=
  fun k x ↦ F.gainW k *ᵥ x

@[simp] theorem controlH_apply {L n m q : ℕ} (F : LQLinearFeedback L n m q)
    (k : Fin L) (x : Fin n → ℝ) : F.controlH k x = F.gainK k *ᵥ x := rfl

@[simp] theorem controlA_apply {L n m q : ℕ} (F : LQLinearFeedback L n m q)
    (k : Fin L) (x : Fin n → ℝ) : F.controlA k x = F.gainW k *ᵥ x := rfl

/-- Closed-loop human system matrix $\tilde{B}_k := E_k + B_k K_k$. -/
@[expose] def closedLoopB {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) : Matrix (Fin n) (Fin n) ℝ :=
  S.matE k + S.matB k * F.gainK k

/-- Closed-loop autonomous system matrix $\tilde{C}_k := E_k + C_k W_k$. -/
@[expose] def closedLoopC {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) : Matrix (Fin n) (Fin n) ℝ :=
  S.matE k + S.matC k * F.gainW k

/-- Definitional equality for `closedLoopB`. -/
theorem closedLoopB_def {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) :
    F.closedLoopB S k = S.matE k + S.matB k * F.gainK k := rfl

/-- Definitional equality for `closedLoopC`. -/
theorem closedLoopC_def {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) :
    F.closedLoopC S k = S.matE k + S.matC k * F.gainW k := rfl

/-- Closed-loop human state evolution equals $\tilde{B}_k x$. -/
theorem toTakeoverGame_dynamicsH_controlH {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    S.toTakeoverGame.dynamicsH k x (F.controlH k x) = F.closedLoopB S k *ᵥ x := by
  simp only [LQTakeoverSystem.toTakeoverGame_dynamicsH, controlH_apply, closedLoopB,
    Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Closed-loop autonomous state evolution equals $\tilde{C}_k x$. -/
theorem toTakeoverGame_dynamicsA_controlA {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    S.toTakeoverGame.dynamicsA k x (F.controlA k x) = F.closedLoopC S k *ᵥ x := by
  simp only [LQTakeoverSystem.toTakeoverGame_dynamicsA, controlA_apply, closedLoopC,
    Matrix.add_mulVec, Matrix.mulVec_mulVec]

end LQLinearFeedback

end LQSystemAndFeedback

section QuadraticMatrixHelpers

/-- Quadratic form pullback identity: `(M *ᵥ x) ⬝ᵥ P *ᵥ (M *ᵥ x) = x ⬝ᵥ (Mᵀ * P * M) *ᵥ x`. -/
theorem dotProduct_mulVec_pullback {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (M *ᵥ x) ⬝ᵥ P *ᵥ (M *ᵥ x) = x ⬝ᵥ (Mᵀ * P * M) *ᵥ x := by
  calc (M *ᵥ x) ⬝ᵥ P *ᵥ (M *ᵥ x)
      = (M *ᵥ x) ⬝ᵥ (P * M) *ᵥ x := by rw [← Matrix.mulVec_mulVec]
    _ = ((M *ᵥ x) ᵥ* (P * M)) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = ((x ᵥ* Mᵀ) ᵥ* (P * M)) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
    _ = (x ᵥ* (Mᵀ * (P * M))) ⬝ᵥ x := by rw [Matrix.vecMul_vecMul]
    _ = (x ᵥ* (Mᵀ * P * M)) ⬝ᵥ x := by rw [Matrix.mul_assoc]
    _ = x ⬝ᵥ (Mᵀ * P * M) *ᵥ x := (Matrix.dotProduct_mulVec _ _ _).symm

/-- Congruence pullback preserves symmetry (`IsHermitian`) over `ℝ`. -/
theorem isHermitian_transpose_mul_mul {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (M : Matrix (Fin n) (Fin n) ℝ) :
    (Mᵀ * P * M).IsHermitian := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
    congrArg (fun X ↦ Mᵀ * X * M) hP

/-- Congruence pullback preserves `PosSemidef` over `ℝ`. -/
theorem posSemidef_transpose_mul_mul {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (M : Matrix (Fin n) (Fin n) ℝ) :
    (Mᵀ * P * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.conjTranspose_mul_mul_same M

/-- Quadratic form of a linear combination of matrices. -/
theorem dotProduct_add_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (A + B) *ᵥ x = x ⬝ᵥ A *ᵥ x + x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.add_mulVec, dotProduct_add]

theorem dotProduct_sub_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (A - B) *ᵥ x = x ⬝ᵥ A *ᵥ x - x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.sub_mulVec, dotProduct_sub]

theorem dotProduct_smul_mulVec {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (c • A) *ᵥ x = c * (x ⬝ᵥ A *ᵥ x) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Characterization of Loewner positivity `(M - N).PosDef` via strict positivity of quadratic
forms on nonzero vectors (when `M, N` are symmetric). -/
theorem sub_posDef_iff_quadForm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    (M - N).PosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → x ⬝ᵥ N *ᵥ x < x ⬝ᵥ M *ᵥ x := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ x hx ↦ ?_, fun hlt ↦ ⟨hM.sub hN, fun x hx ↦ ?_⟩⟩
  · have := hpos hx
    simp only [star_trivial, dotProduct_sub_mulVec, sub_pos] at this
    exact this
  · simpa only [star_trivial, dotProduct_sub_mulVec, sub_pos] using hlt x hx

/-- Characterization of Loewner semidefiniteness `(M - N).PosSemidef` via non-negativity of
quadratic form differences (when `M, N` are symmetric). -/
theorem sub_posSemidef_iff_quadForm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    (M - N).PosSemidef ↔ ∀ x : Fin n → ℝ, x ⬝ᵥ N *ᵥ x ≤ x ⬝ᵥ M *ᵥ x := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hnn⟩ x ↦ ?_, fun hle ↦ ⟨hM.sub hN, fun x ↦ ?_⟩⟩
  · have := hnn x
    simp only [star_trivial, dotProduct_sub_mulVec, sub_nonneg] at this
    exact this
  · simpa only [star_trivial, dotProduct_sub_mulVec, sub_nonneg] using hle x

end QuadraticMatrixHelpers

section LQMatrixRecursion

/-- Backward matrix recursion `(P_k^H, P_k^A)` from Corollary 1, using classical
`PosDef`/`PosSemidef` matrix-order branches with
terminal boundary `P_{L+1}^α = G_{L+1}^α`. -/
noncomputable def lqMatrixPair {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) : (k : ℕ) → k ≤ L →
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ
  | k, hk => by
    classical
    exact if hEq : k = L then
      (S.terminalCostG .H, S.terminalCostG .A)
    else
      let hlt : k < L := lt_of_le_of_ne hk hEq
      let kFin : Fin L := ⟨k, hlt⟩
      let next := lqMatrixPair S F (k + 1) hlt
      let B := F.closedLoopB S kFin
      let C := F.closedLoopC S kFin
      let p := S.overrideProb kFin
      let H := S.costH kFin
      let A := S.costA kFin
      let nextH := Bᵀ * next.1 * B
      let nextA := Cᵀ * next.2 * C
      let Ptilde := nextA - nextH
      let PkH :=
        if (Ptilde + H + A).PosDef then
          S.costG kFin .H + nextH
        else
          S.costG kFin .H + nextA + H + A
      let PkA :=
        if (p⁻¹ • H - Ptilde).PosDef then
          S.costG kFin .A + nextA
        else if ((1 - p)⁻¹ • A - Ptilde).PosSemidef ∧ (Ptilde - p⁻¹ • H).PosSemidef then
          S.costG kFin .A + p • nextH + (1 - p) • nextA + H
        else
          S.costG kFin .A + nextH + A + H
      (PkH, PkA)
termination_by k _ => L - k

/-- Human-mode matrix value parameter $P_k^{\mathrm{H}}$ from `lqMatrixPair`. -/
noncomputable def lqMatrixH {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : ℕ) (hk : k ≤ L) : Matrix (Fin n) (Fin n) ℝ :=
  (lqMatrixPair S F k hk).1

/-- Autonomous-mode matrix value parameter $P_k^{\mathrm{A}}$ from `lqMatrixPair`. -/
noncomputable def lqMatrixA {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : ℕ) (hk : k ≤ L) : Matrix (Fin n) (Fin n) ℝ :=
  (lqMatrixPair S F k hk).2

/-- Closed-loop matrix cost-to-go difference
$\tilde{P}_{k+1} := \tilde{C}_k^\top P_{k+1}^{\mathrm{A}} \tilde{C}_k -
\tilde{B}_k^\top P_{k+1}^{\mathrm{H}} \tilde{B}_k$. -/
@[expose] noncomputable def lqMatrixDiff {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) : Matrix (Fin n) (Fin n) ℝ :=
  (F.closedLoopC S k)ᵀ * lqMatrixA S F (k.1 + 1) k.isLt * F.closedLoopC S k -
    (F.closedLoopB S k)ᵀ * lqMatrixH S F (k.1 + 1) k.isLt * F.closedLoopB S k

/-- Definitional equality for `lqMatrixDiff`. -/
theorem lqMatrixDiff_def {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) :
    lqMatrixDiff S F k =
      (F.closedLoopC S k)ᵀ * lqMatrixA S F (k.1 + 1) k.isLt * F.closedLoopC S k -
        (F.closedLoopB S k)ᵀ * lqMatrixH S F (k.1 + 1) k.isLt * F.closedLoopB S k := rfl

@[simp]
theorem lqMatrixH_self {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hk : L ≤ L) :
    lqMatrixH S F L hk = S.terminalCostG .H := by
  simp only [lqMatrixH]
  rw [lqMatrixPair]
  simp

@[simp]
theorem lqMatrixA_self {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hk : L ≤ L) :
    lqMatrixA S F L hk = S.terminalCostG .A := by
  simp only [lqMatrixA]
  rw [lqMatrixPair]
  simp

/-- Authority-indexed matrix parameter $P_k^\alpha$. -/
@[expose] noncomputable def lqMatrix {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : ℕ) (hk : k ≤ L) (α : Authority) :
    Matrix (Fin n) (Fin n) ℝ :=
  match α with
  | .H => lqMatrixH S F k hk
  | .A => lqMatrixA S F k hk

@[simp] theorem lqMatrix_H {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : ℕ) (hk : k ≤ L) :
    lqMatrix S F k hk .H = lqMatrixH S F k hk := rfl

@[simp] theorem lqMatrix_A {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : ℕ) (hk : k ≤ L) :
    lqMatrix S F k hk .A = lqMatrixA S F k hk := rfl

/-- Authority-indexed expansion of `lqMatrix`. -/
theorem lqMatrix_def {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : ℕ) (hk : k ≤ L) (α : Authority) :
    lqMatrix S F k hk α = match α with | .H => lqMatrixH S F k hk | .A => lqMatrixA S F k hk := rfl

@[simp]
theorem lqMatrix_self {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hk : L ≤ L) (α : Authority) :
    lqMatrix S F L hk α = S.terminalCostG α := by
  cases α <;> simp

/-- Backward expansion of `lqMatrixH` for `k < L`. -/
theorem lqMatrixH_lt {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) {k : ℕ} (hk : k ≤ L) (hlt : k < L) :
    let kFin : Fin L := ⟨k, hlt⟩
    let nextH :=
      (F.closedLoopB S kFin)ᵀ * lqMatrixH S F (k + 1) hlt * F.closedLoopB S kFin
    let nextA :=
      (F.closedLoopC S kFin)ᵀ * lqMatrixA S F (k + 1) hlt * F.closedLoopC S kFin
    let Ptilde := nextA - nextH
    lqMatrixH S F k hk =
      by
        classical
        exact if (Ptilde + S.costH kFin + S.costA kFin).PosDef then
          S.costG kFin .H + nextH
        else
          S.costG kFin .H + nextA + S.costH kFin + S.costA kFin := by
  classical
  simp only [lqMatrixH, lqMatrixA]
  rw [lqMatrixPair, dite_eq_right fun hEq ↦ absurd hEq hlt.ne]
  rfl

/-- Backward expansion of `lqMatrixA` for `k < L`. -/
theorem lqMatrixA_lt {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) {k : ℕ} (hk : k ≤ L) (hlt : k < L) :
    let kFin : Fin L := ⟨k, hlt⟩
    let nextH :=
      (F.closedLoopB S kFin)ᵀ * lqMatrixH S F (k + 1) hlt * F.closedLoopB S kFin
    let nextA :=
      (F.closedLoopC S kFin)ᵀ * lqMatrixA S F (k + 1) hlt * F.closedLoopC S kFin
    let Ptilde := nextA - nextH
    let p := S.overrideProb kFin
    lqMatrixA S F k hk =
      by
        classical
        exact if (p⁻¹ • S.costH kFin - Ptilde).PosDef then
          S.costG kFin .A + nextA
        else if ((1 - p)⁻¹ • S.costA kFin - Ptilde).PosSemidef ∧
            (Ptilde - p⁻¹ • S.costH kFin).PosSemidef then
          S.costG kFin .A + p • nextH + (1 - p) • nextA + S.costH kFin
        else
          S.costG kFin .A + nextH + S.costA kFin + S.costH kFin := by
  classical
  simp only [lqMatrixH, lqMatrixA]
  rw [lqMatrixPair, dite_eq_right fun hEq ↦ absurd hEq hlt.ne]
  rfl

/-- Both matrices `lqMatrixH` and `lqMatrixA` remain symmetric (`IsHermitian`) and positive
semidefinite whenever the system cost matrices are positive semidefinite and `p_k ∈ (0, 1)`. -/
theorem lqMatrix_posSemidef {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (k : ℕ) (hk : k ≤ L) (α : Authority) :
    (lqMatrix S F k hk α).PosSemidef := by
  induction hk using Nat.decreasingInduction generalizing α with
  | self =>
    rw [lqMatrix_self]
    exact hpsd.2.1 α
  | of_succ k hlt ih =>
    let kFin : Fin L := ⟨k, hlt⟩
    have hk' : k ≤ L := hlt.le
    have hprob := hp kFin
    have h1p : 0 < 1 - S.overrideProb kFin := sub_pos.mpr hprob.2
    have hnextH : ((F.closedLoopB S kFin)ᵀ * lqMatrixH S F (k + 1) hlt *
        F.closedLoopB S kFin).PosSemidef :=
      posSemidef_transpose_mul_mul (ih .H) (F.closedLoopB S kFin)
    have hnextA : ((F.closedLoopC S kFin)ᵀ * lqMatrixA S F (k + 1) hlt *
        F.closedLoopC S kFin).PosSemidef :=
      posSemidef_transpose_mul_mul (ih .A) (F.closedLoopC S kFin)
    cases α with
    | H =>
      rw [lqMatrix_H, lqMatrixH_lt S F hk' hlt]
      split_ifs
      · exact (hpsd.1 kFin .H).add hnextH
      · exact (((hpsd.1 kFin .H).add hnextA).add (hpsd.2.2.1 kFin)).add (hpsd.2.2.2 kFin)
    | A =>
      rw [lqMatrix_A, lqMatrixA_lt S F hk' hlt]
      split_ifs
      · exact (hpsd.1 kFin .A).add hnextA
      · exact (((hpsd.1 kFin .A).add (hnextH.smul hprob.1.le)).add
          (hnextA.smul h1p.le)).add (hpsd.2.2.1 kFin)
      · exact (((hpsd.1 kFin .A).add hnextH).add (hpsd.2.2.2 kFin)).add (hpsd.2.2.1 kFin)

/-- Symmetry (`IsHermitian`) of `lqMatrix S F k hk α`. -/
theorem lqMatrix_isHermitian {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (k : ℕ) (hk : k ≤ L) (α : Authority) :
    (lqMatrix S F k hk α).IsHermitian :=
  (lqMatrix_posSemidef S F hp hpsd k hk α).isHermitian

/-- Symmetry of `lqMatrixDiff S F k` under `HasUnitOverrideProb` and `HasSymmPosSemidefCosts`. -/
theorem lqMatrixDiff_isHermitian {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (k : Fin L) :
    (lqMatrixDiff S F k).IsHermitian := by
  rw [lqMatrixDiff]
  exact (isHermitian_transpose_mul_mul
    (lqMatrix_isHermitian S F hp hpsd (k.1 + 1) k.isLt .A) (F.closedLoopC S k)).sub
    (isHermitian_transpose_mul_mul
      (lqMatrix_isHermitian S F hp hpsd (k.1 + 1) k.isLt .H) (F.closedLoopB S k))

/-- Positive definiteness preservation along the backward LQ recursion under `HasPosDefCosts`. -/
theorem lqMatrix_posDef {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hp : S.HasUnitOverrideProb) (hpd : S.HasPosDefCosts)
    (k : ℕ) (hk : k ≤ L) (α : Authority) :
    (lqMatrix S F k hk α).PosDef := by
  have hpsd := hpd.hasSymmPosSemidefCosts
  induction hk using Nat.decreasingInduction generalizing α with
  | self =>
    rw [lqMatrix_self]
    exact hpd.2.1 α
  | of_succ k hlt ih =>
    let kFin : Fin L := ⟨k, hlt⟩
    have hk' : k ≤ L := hlt.le
    have hprob := hp kFin
    have h1p : 0 < 1 - S.overrideProb kFin := sub_pos.mpr hprob.2
    have hnextH : ((F.closedLoopB S kFin)ᵀ * lqMatrixH S F (k + 1) hlt *
        F.closedLoopB S kFin).PosSemidef :=
      posSemidef_transpose_mul_mul (ih .H).posSemidef (F.closedLoopB S kFin)
    have hnextA : ((F.closedLoopC S kFin)ᵀ * lqMatrixA S F (k + 1) hlt *
        F.closedLoopC S kFin).PosSemidef :=
      posSemidef_transpose_mul_mul (ih .A).posSemidef (F.closedLoopC S kFin)
    cases α with
    | H =>
      rw [lqMatrix_H, lqMatrixH_lt S F hk' hlt]
      split_ifs
      · exact (hpd.1 kFin .H).add_posSemidef hnextH
      · exact (((hpd.1 kFin .H).add_posSemidef hnextA).add_posSemidef
          (hpd.2.2.1 kFin).posSemidef).add_posSemidef (hpd.2.2.2 kFin).posSemidef
    | A =>
      rw [lqMatrix_A, lqMatrixA_lt S F hk' hlt]
      split_ifs
      · exact (hpd.1 kFin .A).add_posSemidef hnextA
      · exact (((hpd.1 kFin .A).add_posSemidef (hnextH.smul hprob.1.le)).add_posSemidef
          (hnextA.smul h1p.le)).add_posSemidef (hpd.2.2.1 kFin).posSemidef
      · exact (((hpd.1 kFin .A).add_posSemidef hnextH).add_posSemidef
          (hpd.2.2.2 kFin).posSemidef).add_posSemidef (hpd.2.2.1 kFin).posSemidef

end LQMatrixRecursion

section LQSwitchingPoliciesAndUpperBound

/-- Pointwise LQ human switching policy from Corollary 1 using quadratic forms of
`\tilde{P}_{k+1}`, `H_k`, and `A_k`. -/
noncomputable def lqPaperPolicyH {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) : SwitchingPolicy L n :=
  fun k x α ↦
    let Ptilde := lqMatrixDiff S F k
    let p := S.overrideProb k
    match α with
    | .H => if 0 < x ⬝ᵥ (Ptilde + S.costH k + S.costA k) *ᵥ x then false else true
    | .A => if x ⬝ᵥ Ptilde *ᵥ x < (x ⬝ᵥ S.costH k *ᵥ x) / p then false else true

/-- Pointwise LQ autonomous switching policy from Corollary 1. -/
noncomputable def lqPaperPolicyA {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) : SwitchingPolicy L n :=
  fun k x α ↦
    let Ptilde := lqMatrixDiff S F k
    let p := S.overrideProb k
    match α with
    | .H => if 0 < x ⬝ᵥ (Ptilde + S.costH k + S.costA k) *ᵥ x then false else true
    | .A =>
      if x ⬝ᵥ Ptilde *ᵥ x < (x ⬝ᵥ S.costH k *ᵥ x) / p then false
      else if x ⬝ᵥ Ptilde *ᵥ x ≤ (x ⬝ᵥ S.costA k *ᵥ x) / (1 - p) then false
      else true

/-- Repaired Bellman-optimal pointwise LQ human switching policy using the Pareto-dominant
threshold `min (xᵀ H_k x / p_k) (xᵀ (H_k + A_k) x)` in mode `A`. -/
noncomputable def lqOptimalPolicyH {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) : SwitchingPolicy L n :=
  fun k x α ↦
    let Ptilde := lqMatrixDiff S F k
    let h := x ⬝ᵥ S.costH k *ᵥ x
    let a := x ⬝ᵥ S.costA k *ᵥ x
    let p := S.overrideProb k
    match α with
    | .H => if 0 < x ⬝ᵥ (Ptilde + S.costH k + S.costA k) *ᵥ x then false else true
    | .A => if x ⬝ᵥ Ptilde *ᵥ x < min (h / p) (h + a) then false else true

/-- Repaired Bellman-optimal pointwise LQ autonomous switching policy. -/
noncomputable def lqOptimalPolicyA {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) : SwitchingPolicy L n :=
  fun k x α ↦
    let Ptilde := lqMatrixDiff S F k
    let h := x ⬝ᵥ S.costH k *ᵥ x
    let a := x ⬝ᵥ S.costA k *ᵥ x
    let p := S.overrideProb k
    match α with
    | .H => if 0 < x ⬝ᵥ (Ptilde + S.costH k + S.costA k) *ᵥ x then false else true
    | .A =>
      if x ⬝ᵥ Ptilde *ᵥ x < min (h / p) (h + a) then false
      else if x ⬝ᵥ Ptilde *ᵥ x ≤ a / (1 - p) then false
      else true

private lemma quadForm_pullback_diff {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (kFin : Fin L) (x : Fin n → ℝ) :
    x ⬝ᵥ lqMatrixDiff S F kFin *ᵥ x =
      (F.closedLoopC S kFin *ᵥ x) ⬝ᵥ lqMatrixA S F (kFin.1 + 1) kFin.isLt *ᵥ
          (F.closedLoopC S kFin *ᵥ x) -
        (F.closedLoopB S kFin *ᵥ x) ⬝ᵥ lqMatrixH S F (kFin.1 + 1) kFin.isLt *ᵥ
          (F.closedLoopB S kFin *ᵥ x) := by
  rw [lqMatrixDiff, dotProduct_sub_mulVec, dotProduct_mulVec_pullback, dotProduct_mulVec_pullback]

/-- Global quadratic upper bound for `optimalValueFrom`: at every step `k ≤ L`, state `x`, and
authority `α`, the Bellman optimal value is bounded above by `xᵀ P_k^α x` whenever `S` has
`p_k ∈ (0, 1)` and positive semidefinite cost matrices. -/
theorem optimalValueFrom_le_lqQuadForm {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) :
    optimalValueFrom S.toTakeoverGame F.controlH F.controlA k hk x α ≤
      x ⬝ᵥ lqMatrix S F k hk α *ᵥ x := by
  induction hk using Nat.decreasingInduction generalizing x α with
  | self =>
    rw [optimalValueFrom_self, lqMatrix_self, LQTakeoverSystem.toTakeoverGame_terminalCost]
  | of_succ k hlt ih =>
    let kFin : Fin L := ⟨k, hlt⟩
    have hk' : k ≤ L := hlt.le
    have hprob := hp kFin
    have h1p : 0 < 1 - S.overrideProb kFin := sub_pos.mpr hprob.2
    have hhc := hpsd.toTakeoverGame_hasNonnegCosts
    have ha : 0 ≤ x ⬝ᵥ S.costA kFin *ᵥ x := (hpsd.2.2.2 kFin).dotProduct_mulVec_nonneg x
    have hh : 0 ≤ x ⬝ᵥ S.costH kFin *ᵥ x := (hpsd.2.2.1 kFin).dotProduct_mulVec_nonneg x
    have ihH := ih (F.closedLoopB S kFin *ᵥ x) .H
    have ihA := ih (F.closedLoopC S kFin *ᵥ x) .A
    have hB_pull :
        ((F.closedLoopB S kFin *ᵥ x) ⬝ᵥ lqMatrixH S F (k + 1) hlt *ᵥ
          (F.closedLoopB S kFin *ᵥ x)) =
          x ⬝ᵥ ((F.closedLoopB S kFin)ᵀ * lqMatrixH S F (k + 1) hlt *
            F.closedLoopB S kFin) *ᵥ x :=
      dotProduct_mulVec_pullback _ _ _
    have hC_pull :
        ((F.closedLoopC S kFin *ᵥ x) ⬝ᵥ lqMatrixA S F (k + 1) hlt *ᵥ
          (F.closedLoopC S kFin *ᵥ x)) =
          x ⬝ᵥ ((F.closedLoopC S kFin)ᵀ * lqMatrixA S F (k + 1) hlt *
            F.closedLoopC S kFin) *ᵥ x :=
      dotProduct_mulVec_pullback _ _ _
    cases α with
    | H =>
      rw [optimalValueFrom_lt S.toTakeoverGame F.controlH F.controlA hk' hlt x .H,
        costToGoMatrix_H]
      simp only [LQTakeoverSystem.toTakeoverGame_stageCost,
        LQTakeoverSystem.toTakeoverGame_takeoverCostH,
        LQTakeoverSystem.toTakeoverGame_takeoverCostA,
        LQLinearFeedback.toTakeoverGame_dynamicsH_controlH,
        LQLinearFeedback.toTakeoverGame_dynamicsA_controlA]
      rw [matrixVal_costToGoMatrixH (by simpa [kFin] using hh) (by simpa [kFin] using ha),
        lqMatrix_H, lqMatrixH_lt S F hk' hlt]
      dsimp only [kFin] at *
      split_ifs with hpd
      · rw [dotProduct_add_mulVec, ← hB_pull]
        exact add_le_add le_rfl (le_trans (min_le_left _ _) (by simpa only [lqMatrix] using ihH))
      · rw [dotProduct_add_mulVec, dotProduct_add_mulVec, dotProduct_add_mulVec, ← hC_pull]
        have hmin : min
            (optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
              (F.closedLoopB S ⟨k, hlt⟩ *ᵥ x) .H)
            (optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
              (F.closedLoopC S ⟨k, hlt⟩ *ᵥ x) .A +
              x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x + x ⬝ᵥ S.costA ⟨k, hlt⟩ *ᵥ x) ≤
            optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
              (F.closedLoopC S ⟨k, hlt⟩ *ᵥ x) .A +
              x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x + x ⬝ᵥ S.costA ⟨k, hlt⟩ *ᵥ x :=
          min_le_right _ _
        simp only [lqMatrix] at ihA
        linarith
    | A =>
      rw [optimalValueFrom_lt S.toTakeoverGame F.controlH F.controlA hk' hlt x .A,
        costToGoMatrix_A]
      simp only [LQTakeoverSystem.toTakeoverGame_stageCost,
        LQTakeoverSystem.toTakeoverGame_takeoverCostH,
        LQTakeoverSystem.toTakeoverGame_takeoverCostA,
        LQTakeoverSystem.toTakeoverGame_overrideProb,
        LQLinearFeedback.toTakeoverGame_dynamicsH_controlH,
        LQLinearFeedback.toTakeoverGame_dynamicsA_controlA]
      rw [matrixVal_costToGoMatrixA (by simpa [kFin] using ha),
        lqMatrix_A, lqMatrixA_lt S F hk' hlt]
      dsimp only [kFin] at *
      split_ifs with h1 h2
      · rw [dotProduct_add_mulVec, ← hC_pull]
        exact add_le_add le_rfl (le_trans (min_le_left _ _) (by simpa only [lqMatrix] using ihA))
      · rw [dotProduct_add_mulVec, dotProduct_add_mulVec, dotProduct_add_mulVec,
          dotProduct_smul_mulVec, dotProduct_smul_mulVec, ← hB_pull, ← hC_pull]
        have hmin := le_trans (min_le_right
          (optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
            (F.closedLoopC S ⟨k, hlt⟩ *ᵥ x) .A)
          _) (min_le_left
            (S.overrideProb ⟨k, hlt⟩ *
              optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
                (F.closedLoopB S ⟨k, hlt⟩ *ᵥ x) .H +
              (1 - S.overrideProb ⟨k, hlt⟩) *
                optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
                  (F.closedLoopC S ⟨k, hlt⟩ *ᵥ x) .A +
              x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x)
            (optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
              (F.closedLoopB S ⟨k, hlt⟩ *ᵥ x) .H +
              x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x + x ⬝ᵥ S.costA ⟨k, hlt⟩ *ᵥ x))
        simp only [lqMatrix] at ihH ihA
        nlinarith [hprob.1.le, h1p.le]
      · rw [dotProduct_add_mulVec, dotProduct_add_mulVec, dotProduct_add_mulVec, ← hB_pull]
        have hmin := le_trans (min_le_right
          (optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
            (F.closedLoopC S ⟨k, hlt⟩ *ᵥ x) .A)
          _) (min_le_right
            (S.overrideProb ⟨k, hlt⟩ *
              optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
                (F.closedLoopB S ⟨k, hlt⟩ *ᵥ x) .H +
              (1 - S.overrideProb ⟨k, hlt⟩) *
                optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
                  (F.closedLoopC S ⟨k, hlt⟩ *ᵥ x) .A +
              x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x)
            (optimalValueFrom S.toTakeoverGame F.controlH F.controlA (k + 1) hlt
              (F.closedLoopB S ⟨k, hlt⟩ *ᵥ x) .H +
              x ⬝ᵥ S.costH ⟨k, hlt⟩ *ᵥ x + x ⬝ᵥ S.costA ⟨k, hlt⟩ *ᵥ x))
        simp only [lqMatrix] at ihH
        linarith

/-- The optimal switching policy `(optimalPolicyH, optimalPolicyA)` satisfies the global quadratic
upper bound `J ≤ x₁ᵀ P₀^{α₁} x₁` for every initial state `x₁` and authority `α₁`. -/
theorem expectedCost_optimalPolicy_le_lqQuadForm {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    expectedCost S.toTakeoverGame F.controlH F.controlA x₁ α₁
        (optimalPolicyH S.toTakeoverGame F.controlH F.controlA)
        (optimalPolicyA S.toTakeoverGame F.controlH F.controlA) ≤
      x₁ ⬝ᵥ lqMatrix S F 0 (Nat.zero_le L) α₁ *ᵥ x₁ := by
  rw [expectedCost_def,
    expectedCostFrom_optimalPolicy S.toTakeoverGame (S.toTakeoverGame_hasUnitOverrideProb hp)
      hpsd.toTakeoverGame_hasNonnegCosts F.controlH F.controlA 0 (Nat.zero_le L) x₁ α₁]
  exact optimalValueFrom_le_lqQuadForm S F hp hpsd 0 (Nat.zero_le L) x₁ α₁

/-- Under `lqMatrixDiff + costH + costA` positive definite vs indefinite, any state-independent
matrix recursion `lqMatrix` also upper-bounds `paperValueFrom` provided every positive-definiteness
branch condition holds (in fact `optimalValueFrom ≤ paperValueFrom` is false in the reverse
direction, while `paperValueFrom ≤ xᵀ P_k^α x` holds under positive-definiteness / matrix-order
conditions). We establish the exact equality conditions and counterexamples in
`LinearQuadraticExact.lean`. -/
theorem paperValueFrom_self_eq_lqQuadForm {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (hk : L ≤ L) (x : Fin n → ℝ) (α : Authority) :
    paperValueFrom S.toTakeoverGame F.controlH F.controlA L hk x α =
      x ⬝ᵥ lqMatrix S F L hk α *ᵥ x := by
  rw [paperValueFrom_self, lqMatrix_self, LQTakeoverSystem.toTakeoverGame_terminalCost]

@[simp]
theorem lqPaperPolicyH_H {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    lqPaperPolicyH S F k x .H =
      if 0 < x ⬝ᵥ (lqMatrixDiff S F k + S.costH k + S.costA k) *ᵥ x then false else true := by
  rw [lqPaperPolicyH]

@[simp]
theorem lqPaperPolicyA_H {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    lqPaperPolicyA S F k x .H =
      if 0 < x ⬝ᵥ (lqMatrixDiff S F k + S.costH k + S.costA k) *ᵥ x then false else true := by
  rw [lqPaperPolicyA]

@[simp]
theorem lqPaperPolicyH_A {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    lqPaperPolicyH S F k x .A =
      if x ⬝ᵥ lqMatrixDiff S F k *ᵥ x < (x ⬝ᵥ S.costH k *ᵥ x) / S.overrideProb k then false
      else true := by
  rw [lqPaperPolicyH]

@[simp]
theorem lqPaperPolicyA_A {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    lqPaperPolicyA S F k x .A =
      if x ⬝ᵥ lqMatrixDiff S F k *ᵥ x < (x ⬝ᵥ S.costH k *ᵥ x) / S.overrideProb k then false
      else if x ⬝ᵥ lqMatrixDiff S F k *ᵥ x ≤
          (x ⬝ᵥ S.costA k *ᵥ x) / (1 - S.overrideProb k) then false
      else true := by
  rw [lqPaperPolicyA]

@[simp]
theorem lqOptimalPolicyH_H {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    lqOptimalPolicyH S F k x .H =
      if 0 < x ⬝ᵥ (lqMatrixDiff S F k + S.costH k + S.costA k) *ᵥ x then false else true := by
  rw [lqOptimalPolicyH]

@[simp]
theorem lqOptimalPolicyA_H {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    lqOptimalPolicyA S F k x .H =
      if 0 < x ⬝ᵥ (lqMatrixDiff S F k + S.costH k + S.costA k) *ᵥ x then false else true := by
  rw [lqOptimalPolicyA]

@[simp]
theorem lqOptimalPolicyH_A {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    lqOptimalPolicyH S F k x .A =
      let h := x ⬝ᵥ S.costH k *ᵥ x
      let a := x ⬝ᵥ S.costA k *ᵥ x
      if x ⬝ᵥ lqMatrixDiff S F k *ᵥ x < min (h / S.overrideProb k) (h + a) then false
      else true := by
  rw [lqOptimalPolicyH]

@[simp]
theorem lqOptimalPolicyA_A {L n m q : ℕ} (S : LQTakeoverSystem L n m q)
    (F : LQLinearFeedback L n m q) (k : Fin L) (x : Fin n → ℝ) :
    lqOptimalPolicyA S F k x .A =
      let h := x ⬝ᵥ S.costH k *ᵥ x
      let a := x ⬝ᵥ S.costA k *ᵥ x
      if x ⬝ᵥ lqMatrixDiff S F k *ᵥ x < min (h / S.overrideProb k) (h + a) then false
      else if x ⬝ᵥ lqMatrixDiff S F k *ᵥ x ≤ a / (1 - S.overrideProb k) then false
      else true := by
  rw [lqOptimalPolicyA]

/-- Non-vacuity witness showing that `LQTakeoverSystem 2 2 1 1` with `HasUnitOverrideProb` and
`HasPosDefCosts` (and hence `HasSymmPosSemidefCosts`) is inhabited with positive definite
`lqMatrix` parameters. -/
theorem nonempty_lqTakeoverSystem_witness :
    ∃ (S : LQTakeoverSystem 2 2 1 1) (F : LQLinearFeedback 2 2 1 1),
      S.HasUnitOverrideProb ∧ S.HasPosDefCosts ∧
        (lqMatrix S F 0 (Nat.zero_le 2) .H).PosDef ∧
        (lqMatrix S F 0 (Nat.zero_le 2) .A).PosDef := by
  let S : LQTakeoverSystem 2 2 1 1 := {
    matE := fun _ ↦ 1
    matB := fun _ ↦ Matrix.of ![![0], ![1]]
    matC := fun _ ↦ Matrix.of ![![0], ![1]]
    overrideProb := fun _ ↦ 1 / 2
    costG := fun _ α ↦ match α with | .H => (2 : ℝ) • 1 | .A => 1
    terminalCostG := fun α ↦ match α with | .H => (2 : ℝ) • 1 | .A => 1
    costH := fun _ ↦ 1
    costA := fun _ ↦ 1
  }
  let F : LQLinearFeedback 2 2 1 1 := {
    gainK := fun _ ↦ 0
    gainW := fun _ ↦ 0
  }
  have hp : S.HasUnitOverrideProb := fun _ ↦ by norm_num
  have hpd : S.HasPosDefCosts := by
    refine ⟨fun _ α ↦ ?_, fun α ↦ ?_, fun _ ↦ Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one⟩
    · cases α <;> [exact Matrix.PosDef.one.smul (by norm_num); exact Matrix.PosDef.one]
    · cases α <;> [exact Matrix.PosDef.one.smul (by norm_num); exact Matrix.PosDef.one]
  exact ⟨S, F, hp, hpd, lqMatrix_posDef S F hp hpd 0 (Nat.zero_le 2) .H,
    lqMatrix_posDef S F hp hpd 0 (Nat.zero_le 2) .A⟩

end LQSwitchingPoliciesAndUpperBound

end Papers.arxiv_2608_16311

end
