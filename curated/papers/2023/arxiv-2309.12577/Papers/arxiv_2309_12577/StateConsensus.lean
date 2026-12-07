module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Zhang, Juanjuan Xu, Huanshui Zhang,
   Lihua Xie, "Distributed Optimal Control and Application to Consensus of Multi-Agent Systems",
   arXiv:2309.12577, https://arxiv.org/abs/2309.12577. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12577.CentralizedLQR

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order

/-!
# Distributed Observer-Based State-Feedback Consensus and Asymptotic Optimality

Formalizes Section 3.3 of `Optimal-Consensus0922.tex` (`arXiv:2309.12577v1`) under standard Lean
axioms: distributed observer-based state-feedback control, closed-loop observer error dynamics,
state regulation, multi-agent consensus, and infinite-horizon cost-difference asymptotic optimality.

## Main declarations
- `Papers.arxiv_2309_12577.distributedStateControl`, `distributedStateSys`,
  `distributedStateAgentTraj`, `distributedStateObsTraj`, `stateObsTilde`, `stackStateObsTilde`.
- `Papers.arxiv_2309_12577.omegaState`, `tildeAc`, `barAc`, `augStateVec`,
  `isSchurStable_barA_c_iff`, `theorem3_stateObserver_tendsto`,
  `theorem3_stateConsensus_of_isStabilizingDARE`, `theorem3_stateConsensus`,
  `theorem3_stateConsensus_completeLaplacian`, `theorem3_stateConsensus_posDef`.
- `Papers.arxiv_2309_12577.omegaState1`, `omegaState2`, `costDiffM1`, `costDiffM2`,
  `costDiffBlockState`, `stateStageCost_distributed_eq`, `theorem4_stateCostDifference`,
  `theorem4_stateCostDifference_completeLaplacian`.

## Source correspondence
- `Optimal-Consensus0922.tex` (`arXiv:2309.12577v1`) Section 3.3: Eqs. (39)–(40) (L1260–1316);
  Theorem 3 (L1342–1369, Eq. (42)); Theorem 4 (L1542–1602, Eqs. (43)–(44), Eq. (32)).

## Formalization Notes
- Eq. (40) (L1284) writes `\tilde{B}_N K_N \hat{X}_N(k)` in observer `i`;
  each remote term `\tilde{B}_j K_j` (`j ≠ i`) acts on `\hat{X}_i(k)` to remain distributed and
  match `\tilde{A}_c` in Theorem 3 (L1347–1354).
- Theorem 3 (L1359) omits uniqueness of the positive definite DARE solution `P` of Eq. (35) from
  Lemma 2 (L1252); for `Q_state ⪰ 0`, uniqueness of `P` (or `IsStabilizingDARE` / `Q_state.PosDef`)
  is needed for Schur stability.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2309_12577

private lemma sum_matrix_mulVec {ι α β : Type*} [Fintype α] (s : Finset ι)
    (M : ι → Matrix β α ℝ) (v : α → ℝ) : (∑ j ∈ s, M j *ᵥ v) = (∑ j ∈ s, M j) *ᵥ v := by
  ext b; simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (u v : ι → ℝ) : u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  rw [dotProduct_mulVec, ← hS.eq, vecMul_transpose, hS.eq, dotProduct_comm]

private lemma dotProduct_transpose_mul_mul_vec {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (G₁ : Matrix β α ℝ) (S : Matrix β β ℝ) (G₂ : Matrix β γ ℝ) (x : α → ℝ) (y : γ → ℝ) :
    x ⬝ᵥ ((G₁ᵀ * S * G₂) *ᵥ y) = (G₁ *ᵥ x) ⬝ᵥ (S *ᵥ (G₂ *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β] (u₁ v₁ : α → ℝ)
    (u₂ v₂ : β → ℝ) : Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### Distributed observer-based state-feedback controller and coupled dynamics -/

section DistributedStateControlLaw
variable {V n : Type*} {m : V → Type*} [Fintype V] [Fintype n]

/-- Distributed observer-based state-feedback law `u_i*(k) = K_i \hat{X}_i(k)`. -/
@[nolint defsWithUnderscore]
def distributedStateControl (K : Matrix (Σ i : V, m i) (V × n) ℝ) (XHat : V → V × n → ℝ)
    (i : V) : m i → ℝ := errFeedbackBlock K i *ᵥ XHat i
lemma distributedStateControl_def (K : Matrix (Σ i : V, m i) (V × n) ℝ) (XHat : V → V × n → ℝ)
    (i : V) : distributedStateControl K XHat i = errFeedbackBlock K i *ᵥ XHat i := by rfl
@[simp] lemma distributedStateControl_apply (K : Matrix (Σ i : V, m i) (V × n) ℝ)
    (XHat : V → V × n → ℝ) (i : V) (β : m i) :
    distributedStateControl K XHat i β = (errFeedbackBlock K i *ᵥ XHat i) β := by rfl

/-- Action of `tildeB` on stacked `distributedStateControl K XHat` across agents. -/
theorem tildeB_mulVec_stackInput_distributedStateControl [DecidableEq V] [∀ i, Fintype (m i)]
    (B : ∀ i : V, Matrix n (m i) ℝ) (K : Matrix (Σ i : V, m i) (V × n) ℝ) (XHat : V → V × n → ℝ) :
    tildeB B *ᵥ stackInput (distributedStateControl K XHat) =
      ∑ i : V, (tildeBAgent B i * errFeedbackBlock K i) *ᵥ XHat i := by
  rw [tildeB_mulVec_stackInput]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [distributedStateControl_def, Matrix.mulVec_mulVec]
end DistributedStateControlLaw

section DistributedStateTrajectories
variable {V n : Type*} {m q : V → Type*}
  [Fintype V] [DecidableEq V] [Fintype n] [∀ i, Fintype (m i)] [∀ i, Fintype (q i)]
  (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ) (K : Matrix (Σ i : V, m i) (V × n) ℝ)
  (C : ∀ i : V, Matrix (q i) (V × n) ℝ) (L : ∀ i : V, Matrix (V × n) (q i) ℝ)
  (x₀ : V → n → ℝ) (XHat₀ : V → V × n → ℝ)

/-- Coupled discrete-time evolution `(x(k), \hat{X}(k))` under measurements `Y_i(k) = C_i X(k)`. -/
@[nolint defsWithUnderscore]
def distributedStateSys : ℕ → (V → n → ℝ) × (V → V × n → ℝ)
  | 0 => (x₀, XHat₀)
  | k + 1 =>
    let s := distributedStateSys k; let u := distributedStateControl K s.2
    (fun i ↦ A *ᵥ s.1 i + B i *ᵥ u i,
     fun i ↦ tildeAState A *ᵥ s.2 i + tildeBAgent B i *ᵥ u i +
       (∑ j ∈ Finset.univ.erase i, (tildeBAgent B j * errFeedbackBlock K j) *ᵥ s.2 i) +
       L i *ᵥ (C i *ᵥ stackState s.1 - C i *ᵥ s.2 i))
@[simp] lemma distributedStateSys_zero :
    distributedStateSys A B K C L x₀ XHat₀ 0 = (x₀, XHat₀) := by rfl
@[simp] lemma distributedStateSys_succ (k : ℕ) : distributedStateSys A B K C L x₀ XHat₀ (k + 1) =
    let s := distributedStateSys A B K C L x₀ XHat₀ k
    (fun i ↦ A *ᵥ s.1 i + B i *ᵥ distributedStateControl K s.2 i,
     fun i ↦ tildeAState A *ᵥ s.2 i + tildeBAgent B i *ᵥ distributedStateControl K s.2 i +
       (∑ j ∈ Finset.univ.erase i, (tildeBAgent B j * errFeedbackBlock K j) *ᵥ s.2 i) +
       L i *ᵥ (C i *ᵥ stackState s.1 - C i *ᵥ s.2 i)) := by rfl

/-- Per-agent state trajectory `x(k)` under the distributed observer-based state controller. -/
@[nolint defsWithUnderscore]
def distributedStateAgentTraj (k : ℕ) : V → n → ℝ := (distributedStateSys A B K C L x₀ XHat₀ k).1
/-- Distributed observer state estimates `\hat{X}_i(k)` across agents `i : V`. -/
@[nolint defsWithUnderscore]
def distributedStateObsTraj (k : ℕ) : V → V × n → ℝ := (distributedStateSys A B K C L x₀ XHat₀ k).2
lemma distributedStateAgentTraj_def (k : ℕ) :
    distributedStateAgentTraj A B K C L x₀ XHat₀ k =
      (distributedStateSys A B K C L x₀ XHat₀ k).1 := by rfl
@[simp] lemma distributedStateAgentTraj_zero :
    distributedStateAgentTraj A B K C L x₀ XHat₀ 0 = x₀ := by rfl
@[simp] lemma distributedStateAgentTraj_succ (k : ℕ) (i : V) :
    distributedStateAgentTraj A B K C L x₀ XHat₀ (k + 1) i =
      A *ᵥ distributedStateAgentTraj A B K C L x₀ XHat₀ k i +
        B i *ᵥ distributedStateControl K (distributedStateObsTraj A B K C L x₀ XHat₀ k) i := by rfl
lemma distributedStateObsTraj_def (k : ℕ) :
    distributedStateObsTraj A B K C L x₀ XHat₀ k =
      (distributedStateSys A B K C L x₀ XHat₀ k).2 := by rfl
@[simp] lemma distributedStateObsTraj_zero :
    distributedStateObsTraj A B K C L x₀ XHat₀ 0 = XHat₀ := by rfl
@[simp] lemma distributedStateObsTraj_succ (k : ℕ) (i : V) :
    distributedStateObsTraj A B K C L x₀ XHat₀ (k + 1) i =
      tildeAState A *ᵥ distributedStateObsTraj A B K C L x₀ XHat₀ k i + tildeBAgent B i *ᵥ
        distributedStateControl K (distributedStateObsTraj A B K C L x₀ XHat₀ k) i +
        (∑ j ∈ Finset.univ.erase i, (tildeBAgent B j * errFeedbackBlock K j) *ᵥ
          distributedStateObsTraj A B K C L x₀ XHat₀ k i) +
        L i *ᵥ (C i *ᵥ stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k) -
          C i *ᵥ distributedStateObsTraj A B K C L x₀ XHat₀ k i) := by rfl

/-- `distributedStateAgentTraj` coincides with `agentTrajectory` under the distributed controls. -/
theorem distributedStateAgentTraj_eq_agentTrajectory (k : ℕ) :
    distributedStateAgentTraj A B K C L x₀ XHat₀ k = agentTrajectory A B x₀
      (fun j ↦ distributedStateControl K (distributedStateObsTraj A B K C L x₀ XHat₀ j)) k := by
  induction k with
  | zero => rfl
  | succ k ih => ext i α; rw [distributedStateAgentTraj_succ, agentTrajectory_succ, ih]

/-- Compact observer step `(\tilde{A} + \tilde{B} K) \hat{X}_i(k) + L_i C_i (X(k) - \hat{X}_i(k))`.
-/
theorem distributedStateObsTraj_succ_eq (k : ℕ) (i : V) :
    distributedStateObsTraj A B K C L x₀ XHat₀ (k + 1) i =
      (tildeAState A + tildeB B * K) *ᵥ distributedStateObsTraj A B K C L x₀ XHat₀ k i +
        L i *ᵥ (C i *ᵥ (stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k) -
          distributedStateObsTraj A B K C L x₀ XHat₀ k i)) := by
  let xhat := distributedStateObsTraj A B K C L x₀ XHat₀ k i
  rw [distributedStateObsTraj_succ, distributedStateControl_def, Matrix.mulVec_mulVec,
    add_assoc (tildeAState A *ᵥ xhat), Finset.add_sum_erase Finset.univ
      (fun j ↦ (tildeBAgent B j * errFeedbackBlock K j) *ᵥ xhat) (Finset.mem_univ i),
    sum_matrix_mulVec, ← tildeB_mul_eq_sum B K, ← Matrix.add_mulVec, ← Matrix.mulVec_sub]

/-- Per-agent state estimation error `\tilde{X}_i(k) = X(k) - \hat{X}_i(k)`. -/
@[nolint defsWithUnderscore]
def stateObsTilde (k : ℕ) (i : V) : V × n → ℝ :=
  stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k) -
    distributedStateObsTraj A B K C L x₀ XHat₀ k i
lemma stateObsTilde_def (k : ℕ) (i : V) : stateObsTilde A B K C L x₀ XHat₀ k i =
    stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k) -
      distributedStateObsTraj A B K C L x₀ XHat₀ k i := by rfl
@[simp] lemma stateObsTilde_apply (k : ℕ) (i j : V) (α : n) :
    stateObsTilde A B K C L x₀ XHat₀ k i (j, α) =
      distributedStateAgentTraj A B K C L x₀ XHat₀ k j α -
        distributedStateObsTraj A B K C L x₀ XHat₀ k i (j, α) := by rfl

/-- Stacked observer error vector `\tilde{X}(k)` indexed by `V × (V × n)`. -/
@[nolint defsWithUnderscore]
def stackStateObsTilde (k : ℕ) : V × (V × n) → ℝ :=
  stackState (stateObsTilde A B K C L x₀ XHat₀ k)
lemma stackStateObsTilde_def (k : ℕ) : stackStateObsTilde A B K C L x₀ XHat₀ k =
    stackState (stateObsTilde A B K C L x₀ XHat₀ k) := by rfl
@[simp] lemma stackStateObsTilde_apply (k : ℕ) (i : V) (p : V × n) :
    stackStateObsTilde A B K C L x₀ XHat₀ k (i, p) =
      stateObsTilde A B K C L x₀ XHat₀ k i p := by rfl
end DistributedStateTrajectories

/-! ### Observer error matrix and augmented closed-loop state-error system -/

section AugmentedMatrices
variable {V n : Type*} {m : V → Type*} [DecidableEq V] [∀ i, Fintype (m i)]

/-- State-to-observer-error coupling matrix `\Omega = [-\tilde{B}_1 K_1 ⋯ -\tilde{B}_N K_N]`. -/
@[nolint defsWithUnderscore]
def omegaState (B : ∀ i : V, Matrix n (m i) ℝ) (K : Matrix (Σ i : V, m i) (V × n) ℝ) :
    Matrix (V × n) (V × (V × n)) ℝ :=
  Matrix.of fun p c ↦ (-(tildeBAgent B c.1 * errFeedbackBlock K c.1)) p c.2
lemma omega_state_def (B : ∀ i : V, Matrix n (m i) ℝ) (K : Matrix (Σ i : V, m i) (V × n) ℝ) :
    omegaState B K =
      Matrix.of fun p c ↦ (-(tildeBAgent B c.1 * errFeedbackBlock K c.1)) p c.2 := by rfl
@[simp] lemma omega_state_apply (B : ∀ i : V, Matrix n (m i) ℝ)
    (K : Matrix (Σ i : V, m i) (V × n) ℝ) (p : V × n) (j : V) (p' : V × n) :
    omegaState B K p (j, p') = (-(tildeBAgent B j * errFeedbackBlock K j)) p p' := by rfl

/-- Action of `omegaState B K` on a stacked error vector `Z : V × (V × n) → ℝ`. -/
theorem omega_state_mulVec [Fintype V] [Fintype n] (B : ∀ i : V, Matrix n (m i) ℝ)
    (K : Matrix (Σ i : V, m i) (V × n) ℝ) (Z : V × (V × n) → ℝ) : omegaState B K *ᵥ Z =
      -∑ j : V, (tildeBAgent B j * errFeedbackBlock K j) *ᵥ fun p ↦ Z (j, p) := by
  ext p; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

variable {q : V → Type*} [Fintype V] [∀ i, Fintype (q i)]
  (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ) (K : Matrix (Σ i : V, m i) (V × n) ℝ)
  (C : ∀ i : V, Matrix (q i) (V × n) ℝ) (L : ∀ i : V, Matrix (V × n) (q i) ℝ)

/-- Block observer error matrix `\tilde{A}_c` with diagonal blocks
`W_i = \tilde{A} + \tilde{B} K - \tilde{B}_i K_i - L_i C_i` and off-diagonal `-\tilde{B}_j K_j`. -/
@[nolint defsWithUnderscore]
def tildeAc : Matrix (V × (V × n)) (V × (V × n)) ℝ :=
  Matrix.of fun (r c : V × (V × n)) ↦ if r.1 = c.1 then
    (tildeAState (V := V) A + tildeB B * K - tildeBAgent B r.1 * errFeedbackBlock K r.1 -
      L r.1 * C r.1) r.2 c.2 else (-(tildeBAgent B c.1 * errFeedbackBlock K c.1)) r.2 c.2
lemma tildeA_c_def : tildeAc A B K C L = Matrix.of fun (r c : V × (V × n)) ↦ if r.1 = c.1 then
    (tildeAState (V := V) A + tildeB B * K - tildeBAgent B r.1 * errFeedbackBlock K r.1 -
      L r.1 * C r.1) r.2 c.2 else (-(tildeBAgent B c.1 * errFeedbackBlock K c.1)) r.2 c.2 := by
  rfl
@[simp] lemma tildeA_c_apply (i j : V) (p p' : V × n) : tildeAc A B K C L (i, p) (j, p') =
    if i = j then (tildeAState (V := V) A + tildeB B * K -
      tildeBAgent B i * errFeedbackBlock K i - L i * C i) p p'
    else (-(tildeBAgent B j * errFeedbackBlock K j)) p p' := by rfl

/-- Augmented closed-loop matrix `fromBlocks (\tilde{A} + \tilde{B} K) \Omega 0 \tilde{A}_c`. -/
@[nolint defsWithUnderscore]
def barAc : Matrix ((V × n) ⊕ (V × (V × n))) ((V × n) ⊕ (V × (V × n))) ℝ :=
  Matrix.fromBlocks (tildeAState A + tildeB B * K) (omegaState B K) 0 (tildeAc A B K C L)
lemma barA_c_def : barAc A B K C L =
    Matrix.fromBlocks (tildeAState A + tildeB B * K) (omegaState B K) 0
      (tildeAc A B K C L) := by rfl
end AugmentedMatrices

section AugmentedStepAndPowers
variable {V n : Type*} {m q : V → Type*}
  [Fintype V] [DecidableEq V] [Fintype n] [∀ i, Fintype (m i)] [∀ i, Fintype (q i)]
  (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ) (K : Matrix (Σ i : V, m i) (V × n) ℝ)
  (C : ∀ i : V, Matrix (q i) (V × n) ℝ) (L : ∀ i : V, Matrix (V × n) (q i) ℝ)
  (x₀ : V → n → ℝ) (XHat₀ : V → V × n → ℝ)

/-- Augmented state-and-observer-error vector `Sum.elim X(k) \tilde{X}(k)`. -/
@[nolint defsWithUnderscore]
def augStateVec (k : ℕ) : (V × n) ⊕ (V × (V × n)) → ℝ :=
  Sum.elim (stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k))
    (stackStateObsTilde A B K C L x₀ XHat₀ k)
lemma augStateVec_def (k : ℕ) : augStateVec A B K C L x₀ XHat₀ k =
    Sum.elim (stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k))
      (stackStateObsTilde A B K C L x₀ XHat₀ k) := by rfl
@[simp] lemma augStateVec_inl (k : ℕ) (p : V × n) : augStateVec A B K C L x₀ XHat₀ k (Sum.inl p) =
    stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k) p := by rfl
@[simp] lemma augStateVec_inr (k : ℕ) (r : V × (V × n)) :
    augStateVec A B K C L x₀ XHat₀ k (Sum.inr r) =
      stackStateObsTilde A B K C L x₀ XHat₀ k r := by rfl

/-- Global stacked state step `X(k + 1) = (\tilde{A} + \tilde{B} K) X(k) + \Omega \tilde{X}(k)`. -/
theorem stackState_distributed_succ (k : ℕ) :
    stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ (k + 1)) =
      (tildeAState A + tildeB B * K) *ᵥ
          stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k) +
        omegaState B K *ᵥ stackStateObsTilde A B K C L x₀ XHat₀ k := by
  let xk := distributedStateAgentTraj A B K C L x₀ XHat₀ k
  let xhatk := distributedStateObsTraj A B K C L x₀ XHat₀ k
  let ek := stateObsTilde A B K C L x₀ XHat₀ k
  have hstep : stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ (k + 1)) =
      tildeAState A *ᵥ stackState xk +
        tildeB B *ᵥ stackInput (distributedStateControl K xhatk) := by
    rw [distributedStateAgentTraj_eq_agentTrajectory,
      stackState_agentTrajectory_eq_controlTrajectory, Matrix.controlTrajectory_succ,
      ← stackState_agentTrajectory_eq_controlTrajectory,
      ← distributedStateAgentTraj_eq_agentTrajectory]
  rw [hstep, tildeB_mulVec_stackInput_distributedStateControl, omega_state_mulVec,
    Matrix.add_mulVec]
  have hsum : (∑ j : V, (tildeBAgent B j * errFeedbackBlock K j) *ᵥ xhatk j) =
      (tildeB B * K) *ᵥ stackState xk -
        ∑ j : V, (tildeBAgent B j * errFeedbackBlock K j) *ᵥ ek j := by
    conv_lhs => arg 2; ext j; rw [show xhatk j = stackState xk - ek j by
      dsimp only [ek, xk, xhatk]; rw [stateObsTilde_def, sub_sub_cancel], Matrix.mulVec_sub]
    rw [Finset.sum_sub_distrib, sum_matrix_mulVec, ← tildeB_mul_eq_sum B K]
  simp only [stackStateObsTilde_apply, xk, ek] at hsum ⊢; rw [hsum]; abel

/-- Autonomous observer error recursion `\tilde{X}(k + 1) = \tilde{A}_c \tilde{X}(k)`. -/
theorem stackStateObsTilde_succ (k : ℕ) :
    stackStateObsTilde A B K C L x₀ XHat₀ (k + 1) =
      tildeAc A B K C L *ᵥ stackStateObsTilde A B K C L x₀ XHat₀ k := by
  ext ⟨i, p⟩; rw [stackStateObsTilde_apply]
  let Acl : Matrix (V × n) (V × n) ℝ := tildeAState (V := V) A + tildeB B * K
  let W₀ : Matrix (V × n) (V × n) ℝ := Acl - L i * C i
  let ek := stateObsTilde A B K C L x₀ XHat₀ k
  have hdiff : stateObsTilde A B K C L x₀ XHat₀ (k + 1) i =
      W₀ *ᵥ ek i + omegaState B K *ᵥ stackStateObsTilde A B K C L x₀ XHat₀ k := by
    rw [stateObsTilde_def, stackState_distributed_succ, distributedStateObsTraj_succ_eq,
      ← stateObsTilde_def, Matrix.mulVec_mulVec _ (L i) (C i)]
    have hM : Acl *ᵥ stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k) -
        Acl *ᵥ distributedStateObsTraj A B K C L x₀ XHat₀ k i = Acl *ᵥ ek i := by
      rw [← Matrix.mulVec_sub, ← stateObsTilde_def]
    dsimp [W₀, ek]; rw [Matrix.sub_mulVec, ← hM]; abel
  have hentry : ∀ j q', tildeAc A B K C L (i, p) (j, q') =
      (if i = j then W₀ p q' else 0) + omegaState B K p (j, q') := fun j q' ↦ by
    rw [tildeA_c_apply, omega_state_apply]; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, W₀, Acl, Matrix.sub_apply, Matrix.neg_apply]; ring
    · simp [hij]
  rw [congrFun hdiff p]; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    hentry, add_mul, Finset.sum_add_distrib]
  congr 1; symm; rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]; simp [ek]

/-- One-step augmented recursion `augStateVec (k + 1) = \bar{A}_c *ᵥ augStateVec k`. -/
theorem augStateVec_succ (k : ℕ) : augStateVec A B K C L x₀ XHat₀ (k + 1) =
    barAc A B K C L *ᵥ augStateVec A B K C L x₀ XHat₀ k := by
  simp [augStateVec_def, barA_c_def, Matrix.fromBlocks_mulVec, stackState_distributed_succ,
    stackStateObsTilde_succ]

/-- Matrix-power formula `\tilde{X}(k) = (\tilde{A}_c ^ k) *ᵥ \tilde{X}(0)`. -/
theorem stackStateObsTilde_eq_pow [DecidableEq n] (k : ℕ) :
    stackStateObsTilde A B K C L x₀ XHat₀ k =
      (tildeAc A B K C L ^ k) *ᵥ stackStateObsTilde A B K C L x₀ XHat₀ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [stackStateObsTilde_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Matrix-power formula `augStateVec k = (\bar{A}_c ^ k) *ᵥ augStateVec 0`. -/
theorem augStateVec_eq_pow [DecidableEq n] (k : ℕ) : augStateVec A B K C L x₀ XHat₀ k =
    (barAc A B K C L ^ k) *ᵥ augStateVec A B K C L x₀ XHat₀ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [augStateVec_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Block upper-triangular Schur stability equivalence for `\bar{A}_c`. -/
theorem isSchurStable_barA_c_iff [DecidableEq n] : (barAc A B K C L).IsSchurStable ↔
    (tildeAState A + tildeB B * K).IsSchurStable ∧ (tildeAc A B K C L).IsSchurStable := by
  rw [barA_c_def, Matrix.isSchurStable_fromBlocks_zero₂₁]
end AugmentedStepAndPowers

/-! ### Distributed state observer convergence and multi-agent consensus -/

section StateObserverConsensus
variable {V n : Type*} {m q : V → Type*}
  [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)] [∀ i, Fintype (q i)]
  {A : Matrix n n ℝ} {B : ∀ i : V, Matrix n (m i) ℝ}
  {C : ∀ i : V, Matrix (q i) (V × n) ℝ} {L : ∀ i : V, Matrix (V × n) (q i) ℝ}

/-- Schur stability of `\tilde{A}_c` implies `\hat{X}_i(k) - X(k) → 0` pointwise and in `ℓ²`. -/
theorem theorem3_stateObserver_tendsto {K : Matrix (Σ i : V, m i) (V × n) ℝ}
    (hAc : (tildeAc A B K C L).IsSchurStable) (x₀ : V → n → ℝ) (XHat₀ : V → V × n → ℝ) (i : V) :
    Tendsto (fun k ↦ distributedStateObsTraj A B K C L x₀ XHat₀ k i -
        stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖WithLp.toLp 2 (distributedStateObsTraj A B K C L x₀ XHat₀ k i -
        stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k))‖) atTop (𝓝 0) := by
  have hstack0 : Tendsto (stackStateObsTilde A B K C L x₀ XHat₀) atTop (𝓝 0) := by
    simpa only [← stackStateObsTilde_eq_pow] using
      tendsto_pow_mulVec_zero_of_isSchurStable hAc (stackStateObsTilde A B K C L x₀ XHat₀ 0)
  have hdiff : Tendsto (fun k ↦ distributedStateObsTraj A B K C L x₀ XHat₀ k i -
      stackState (distributedStateAgentTraj A B K C L x₀ XHat₀ k)) atTop (𝓝 0) := by
    have htilde : Tendsto (fun k ↦ stateObsTilde A B K C L x₀ XHat₀ k i) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun p ↦ by
        simpa only [stackStateObsTilde_apply, Pi.zero_apply] using tendsto_pi_nhds.mp hstack0 (i, p)
    simpa only [neg_zero, stateObsTilde_def, neg_sub] using htilde.neg
  exact ⟨hdiff, tendsto_zero_iff_norm_tendsto_zero.mp (((WithLp.linearEquiv 2 ℝ
    (V × n → ℝ)).toContinuousLinearEquiv.symm.continuous.tendsto 0).comp hdiff)⟩

variable [DecidableEq (Σ i, m i)] {R : ∀ i : V, Matrix (m i) (m i) ℝ}
  {P : Matrix (V × n) (V × n) ℝ}

/-- Under `Matrix.IsStabilizingDARE` and Schur-stable `\tilde{A}_c`, `\bar{A}_c` is Schur stable,
every agent state converges to zero, and the multi-agent system achieves consensus. -/
theorem theorem3_stateConsensus_of_isStabilizingDARE {Q_state : Matrix (V × n) (V × n) ℝ}
    (hstab : Matrix.IsStabilizingDARE (tildeAState A) (tildeB B) Q_state (rDiag R) P)
    (hAc : (tildeAc A B (centralizedStateGain A B R P) C L).IsSchurStable) :
    (barAc A B (centralizedStateGain A B R P) C L).IsSchurStable ∧
      (∀ x₀ XHat₀ i, Tendsto (fun k ↦ distributedStateAgentTraj A B
        (centralizedStateGain A B R P) C L x₀ XHat₀ k i) atTop (𝓝 0)) ∧
      ∀ x₀ XHat₀, AchievesConsensus
        (distributedStateAgentTraj A B (centralizedStateGain A B R P) C L x₀ XHat₀) := by
  let K := centralizedStateGain A B R P
  have hbar : (barAc A B K C L).IsSchurStable :=
    (isSchurStable_barA_c_iff A B K C L).mpr ⟨by
      dsimp only [K]; rw [centralizedStateGain_def, add_mul_dareFeedbackGain]
      exact (Matrix.isStabilizingDARE_iff.mp hstab).2.2, hAc⟩
  have hzero (x₀ : V → n → ℝ) (XHat₀ : V → V × n → ℝ) (i : V) :
      Tendsto (fun k ↦ distributedStateAgentTraj A B K C L x₀ XHat₀ k i) atTop (𝓝 0) := by
    have haug0 : Tendsto (augStateVec A B K C L x₀ XHat₀) atTop (𝓝 0) := by
      simpa only [← augStateVec_eq_pow] using tendsto_pow_mulVec_zero_of_isSchurStable hbar
        (augStateVec A B K C L x₀ XHat₀ 0)
    exact tendsto_pi_nhds.mpr fun α ↦ by
      simpa only [augStateVec_inl, stackState_apply, Pi.zero_apply] using
        tendsto_pi_nhds.mp haug0 (Sum.inl (i, α))
  exact ⟨hbar, hzero, fun x₀ XHat₀ ↦ achievesConsensus_of_tendsto_zero (hzero x₀ XHat₀)⟩

/-- Distributed state-feedback consensus under a unique positive definite DARE solution `P` with
`Q_state ⪰ 0`, `R_i ≻ 0`, and Schur-stable `\tilde{A}_c`. -/
theorem theorem3_stateConsensus {Q_state : Matrix (V × n) (V × n) ℝ} (hQs : Q_state.PosSemidef)
    (hR : ∀ i, (R i).PosDef) (hP : P.PosDef)
    (hdare : Matrix.riccatiStep (tildeAState A) (tildeB B) Q_state (rDiag R) P = P)
    (huniq : ∀ P', P'.PosDef →
      Matrix.riccatiStep (tildeAState A) (tildeB B) Q_state (rDiag R) P' = P' → P' = P)
    (hAc : (tildeAc A B (centralizedStateGain A B R P) C L).IsSchurStable) :
    (barAc A B (centralizedStateGain A B R P) C L).IsSchurStable ∧
      (∀ x₀ XHat₀ i, Tendsto (fun k ↦ distributedStateAgentTraj A B
        (centralizedStateGain A B R P) C L x₀ XHat₀ k i) atTop (𝓝 0)) ∧
      ∀ x₀ XHat₀, AchievesConsensus
        (distributedStateAgentTraj A B (centralizedStateGain A B R P) C L x₀ XHat₀) :=
  theorem3_stateConsensus_of_isStabilizingDARE
    (isStabilizingDARE_of_unique_posDef_dare hQs (posDef_R_diag hR) hP hdare huniq) hAc

/-- Distributed state-feedback consensus specialized to `completeLaplacianCost Q`. -/
theorem theorem3_stateConsensus_completeLaplacian {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (hR : ∀ i, (R i).PosDef) (hP : P.PosDef)
    (hdare : Matrix.riccatiStep (tildeAState A) (tildeB B)
      (completeLaplacianCost (V := V) Q) (rDiag R) P = P)
    (huniq : ∀ P', P'.PosDef → Matrix.riccatiStep (tildeAState A) (tildeB B)
      (completeLaplacianCost (V := V) Q) (rDiag R) P' = P' → P' = P)
    (hAc : (tildeAc A B (centralizedStateGain A B R P) C L).IsSchurStable) :
    (barAc A B (centralizedStateGain A B R P) C L).IsSchurStable ∧
      (∀ x₀ XHat₀ i, Tendsto (fun k ↦ distributedStateAgentTraj A B
        (centralizedStateGain A B R P) C L x₀ XHat₀ k i) atTop (𝓝 0)) ∧
      ∀ x₀ XHat₀, AchievesConsensus
        (distributedStateAgentTraj A B (centralizedStateGain A B R P) C L x₀ XHat₀) :=
  theorem3_stateConsensus (posSemidef_completeLaplacianCost hQ) hR hP hdare huniq hAc

/-- When `Q_state ≻ 0`, any positive definite DARE solution `P` (without uniqueness) and
Schur-stable `\tilde{A}_c` yield distributed state regulation and consensus. -/
theorem theorem3_stateConsensus_posDef {Q_state : Matrix (V × n) (V × n) ℝ} (hQs : Q_state.PosDef)
    (hR : ∀ i, (R i).PosDef) (hP : P.PosDef)
    (hdare : Matrix.riccatiStep (tildeAState A) (tildeB B) Q_state (rDiag R) P = P)
    (hAc : (tildeAc A B (centralizedStateGain A B R P) C L).IsSchurStable) :
    (barAc A B (centralizedStateGain A B R P) C L).IsSchurStable ∧
      (∀ x₀ XHat₀ i, Tendsto (fun k ↦ distributedStateAgentTraj A B
        (centralizedStateGain A B R P) C L x₀ XHat₀ k i) atTop (𝓝 0)) ∧
      ∀ x₀ XHat₀, AchievesConsensus
        (distributedStateAgentTraj A B (centralizedStateGain A B R P) C L x₀ XHat₀) :=
  theorem3_stateConsensus_of_isStabilizingDARE
    (isStabilizingDARE_of_posDef_of_posDef_Q hQs (posDef_R_diag hR) hP hdare) hAc
end StateObserverConsensus

/-! ### Cost-difference matrices, telescoping identity, and asymptotic optimality -/

section CostDiffMatrices
variable {V n : Type*} {m : V → Type*} [∀ i, Fintype (m i)]

/-- Horizontal Gram block matrix `[K_1ᵀ R_1 K_1 ⋯ K_Nᵀ R_N K_N]`. -/
@[nolint defsWithUnderscore]
def omegaState1 (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (K : Matrix (Σ i : V, m i) (V × n) ℝ) : Matrix (V × n) (V × (V × n)) ℝ :=
  Matrix.of fun p c ↦ ((errFeedbackBlock K c.1)ᵀ * R c.1 * errFeedbackBlock K c.1) p c.2
lemma omega_state1_def (R : ∀ i : V, Matrix (m i) (m i) ℝ) (K : Matrix (Σ i : V, m i) (V × n) ℝ) :
    omegaState1 R K = Matrix.of fun p c ↦
      ((errFeedbackBlock K c.1)ᵀ * R c.1 * errFeedbackBlock K c.1) p c.2 := by rfl
@[simp] lemma omega_state1_apply (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (K : Matrix (Σ i : V, m i) (V × n) ℝ) (p : V × n) (j : V) (p' : V × n) :
    omegaState1 R K p (j, p') =
      ((errFeedbackBlock K j)ᵀ * R j * errFeedbackBlock K j) p p' := by rfl

/-- Action of `omegaState1 R K` on a stacked vector `Z : V × (V × n) → ℝ`. -/
theorem omega_state1_mulVec [Fintype V] [Fintype n] (R : ∀ i : V, Matrix (m i) (m i) ℝ)
    (K : Matrix (Σ i : V, m i) (V × n) ℝ) (Z : V × (V × n) → ℝ) : omegaState1 R K *ᵥ Z =
      ∑ j : V, ((errFeedbackBlock K j)ᵀ * R j * errFeedbackBlock K j) *ᵥ fun p ↦ Z (j, p) := by
  ext p; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

variable [Fintype V] [DecidableEq V] [Fintype n]
  (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ) (R : ∀ i : V, Matrix (m i) (m i) ℝ)
  (K : Matrix (Σ i : V, m i) (V × n) ℝ) (P : Matrix (V × n) (V × n) ℝ)

/-- Quadratic coupling matrix `\Omegaᵀ P \Omega` on stacked observer errors. -/
@[nolint defsWithUnderscore]
def omegaState2 : Matrix (V × (V × n)) (V × (V × n)) ℝ := (omegaState B K)ᵀ * P * omegaState B K
lemma omega_state2_def : omegaState2 B K P = (omegaState B K)ᵀ * P * omegaState B K := by rfl

/-- Off-diagonal cost-difference block `M_1 = (\tilde{A} + \tilde{B} K)ᵀ P \Omega - \Omega_1`. -/
@[nolint defsWithUnderscore]
def costDiffM1 : Matrix (V × n) (V × (V × n)) ℝ :=
  (tildeAState A + tildeB B * K)ᵀ * P * omegaState B K - omegaState1 R K
lemma costDiffM_1_def : costDiffM1 A B R K P =
    (tildeAState A + tildeB B * K)ᵀ * P * omegaState B K - omegaState1 R K := by rfl

/-- Lower-right cost-difference block `M_2 = blockDiag_i(K_iᵀ R_i K_i) + \Omegaᵀ P \Omega`. -/
@[nolint defsWithUnderscore]
def costDiffM2 : Matrix (V × (V × n)) (V × (V × n)) ℝ :=
  (Matrix.blockDiagonal fun i : V ↦
    (errFeedbackBlock K i)ᵀ * R i * errFeedbackBlock K i).submatrix Prod.swap Prod.swap +
    omegaState2 B K P
lemma costDiffM_2_def : costDiffM2 B R K P =
    (Matrix.blockDiagonal fun i : V ↦
      (errFeedbackBlock K i)ᵀ * R i * errFeedbackBlock K i).submatrix Prod.swap Prod.swap +
      omegaState2 B K P := by rfl
@[simp] lemma costDiffM_2_apply (i j : V) (p p' : V × n) :
    costDiffM2 B R K P (i, p) (j, p') =
      (if i = j then ((errFeedbackBlock K i)ᵀ * R i * errFeedbackBlock K i) p p' else 0) +
        omegaState2 B K P (i, p) (j, p') := by simp [costDiffM_2_def, Matrix.blockDiagonal_apply]

/-- Symmetric block cost-perturbation matrix `fromBlocks 0 M_1 M_1ᵀ M_2`. -/
@[nolint defsWithUnderscore]
def costDiffBlockState : Matrix ((V × n) ⊕ (V × (V × n))) ((V × n) ⊕ (V × (V × n))) ℝ :=
  Matrix.fromBlocks 0 (costDiffM1 A B R K P) (costDiffM1 A B R K P)ᵀ (costDiffM2 B R K P)
lemma costDiffBlock_state_def : costDiffBlockState A B R K P =
    Matrix.fromBlocks 0 (costDiffM1 A B R K P) (costDiffM1 A B R K P)ᵀ
      (costDiffM2 B R K P) := by rfl
end CostDiffMatrices

section NormBounds
open scoped Matrix.Norms.Frobenius

private lemma abs_dotProduct_mulVec_le_frobenius {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ)
    (v : ι → ℝ) : |v ⬝ᵥ (D *ᵥ v)| ≤ ‖D‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hmul : ‖WithLp.toLp 2 (D *ᵥ v)‖ ≤ ‖D‖ * ‖WithLp.toLp 2 v‖ := by
    have hrep : D * Matrix.replicateCol Unit v = Matrix.replicateCol Unit (D *ᵥ v) := by
      ext i u; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [← Matrix.frobenius_norm_replicateCol (ι := Unit) (D *ᵥ v),
      ← Matrix.frobenius_norm_replicateCol (ι := Unit) v, ← hrep]
    exact Matrix.frobenius_norm_mul D (Matrix.replicateCol Unit v)
  rw [show v ⬝ᵥ (D *ᵥ v) = inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (D *ᵥ v)) by
    simp [PiLp.inner_apply, dotProduct, mul_comm]]
  calc |inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (D *ᵥ v))|
      ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (D *ᵥ v)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 v‖ * (‖D‖ * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
    _ = ‖D‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by ring

private lemma summable_and_tsum_pow_quad_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSchurStable) (D : Matrix ι ι ℝ) (z₀ : ι → ℝ) :
    ∃ C ≥ 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ s : ℕ,
      Summable (fun k : ℕ ↦ ((M ^ (s + k)) *ᵥ z₀) ⬝ᵥ (D *ᵥ ((M ^ (s + k)) *ᵥ z₀))) ∧
      (∑' k : ℕ, ((M ^ (s + k)) *ᵥ z₀) ⬝ᵥ (D *ᵥ ((M ^ (s + k)) *ᵥ z₀))) ≤ C * γ ^ (2 * s) := by
  obtain ⟨a, ha, γ, hγ, hpow⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hM
  have hγ2_lt : γ ^ 2 < 1 := pow_lt_one₀ hγ.1.le hγ.2 two_ne_zero
  let B₀ : ℝ := ‖D‖ * (a ^ 2 * ‖WithLp.toLp 2 z₀‖ ^ 2)
  refine ⟨B₀ / (1 - γ ^ 2), div_nonneg (by positivity) (sub_pos.mpr hγ2_lt).le, γ, hγ, fun s ↦ ?_⟩
  let g (k : ℕ) : ℝ := ((M ^ (s + k)) *ᵥ z₀) ⬝ᵥ (D *ᵥ ((M ^ (s + k)) *ᵥ z₀))
  have hterm (k : ℕ) : |g k| ≤ (B₀ * (γ ^ 2) ^ s) * (γ ^ 2) ^ k :=
    (abs_dotProduct_mulVec_le_frobenius D _).trans <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpow (s + k) z₀) 2)
        (norm_nonneg D)).trans_eq (by dsimp [B₀]; rw [pow_add γ s k]; ring)
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg γ) hγ2_lt).mul_left (B₀ * (γ ^ 2) ^ s)
  have hsum : Summable g := Summable.of_norm_bounded (f := g) hgeom.summable fun k ↦ by
    simpa only [Real.norm_eq_abs] using hterm k
  refine ⟨hsum, (hsum.tsum_le_tsum (fun k ↦ (le_abs_self _).trans (hterm k)) hgeom.summable).trans
    (by rw [hgeom.tsum_eq, ← pow_mul, div_eq_mul_inv]; ring_nf; rfl)⟩

private lemma hasSum_sub_succ_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun k : ℕ ↦ f k - f (k + 1)) (f 0) := by
  simpa [Finset.sum_range_one] using hf.hasSum.sub ((hasSum_nat_add_iff' 1).mpr hf.hasSum)
end NormBounds

section StateCostDifferenceTheorems
variable {V n : Type*} {m q : V → Type*}
  [Fintype V] [DecidableEq V] [Fintype n] [∀ i, Fintype (m i)]
  [DecidableEq (Σ i, m i)] [∀ i, Fintype (q i)]
  (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
  (C : ∀ i : V, Matrix (q i) (V × n) ℝ) (L : ∀ i : V, Matrix (V × n) (q i) ℝ)

/-- Exact one-step telescoping identity for the distributed observer-based state-feedback stage
cost under a DARE solution `P`. -/
theorem stateStageCost_distributed_eq
    {Q_state : Matrix (V × n) (V × n) ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {P : Matrix (V × n) (V × n) ℝ} (hQs : Q_state.PosSemidef) (hR : ∀ i, (R i).PosDef)
    (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep (tildeAState A) (tildeB B) Q_state (rDiag R) P = P)
    (x₀ : V → n → ℝ) (XHat₀ : V → V × n → ℝ) (k : ℕ) :
    let K := centralizedStateGain A B R P
    let x := distributedStateAgentTraj A B K C L x₀ XHat₀
    let XHat := distributedStateObsTraj A B K C L x₀ XHat₀
    stateStageCost Q_state R (x k) (distributedStateControl K (XHat k)) =
      (stackState (x k) ⬝ᵥ (P *ᵥ stackState (x k)) -
        stackState (x (k + 1)) ⬝ᵥ (P *ᵥ stackState (x (k + 1)))) +
        augStateVec A B K C L x₀ XHat₀ k ⬝ᵥ
          (costDiffBlockState A B R K P *ᵥ augStateVec A B K C L x₀ XHat₀ k) := by
  intro K x XHat
  let Xk := stackState (x k); let ek := stateObsTilde A B K C L x₀ XHat₀ k
  let Zk := stackStateObsTilde A B K C L x₀ XHat₀ k; let Ki := errFeedbackBlock K
  let Acl := tildeAState A + tildeB B * K; let Ω := omegaState B K
  have hstein : P - Aclᵀ * P * Acl = Q_state + Kᵀ * rDiag R * K := by
    have hs := Matrix.steinLinearMap_of_dare hQs (posDef_R_diag hR) hP hdare
    have hAcl : tildeAState A - tildeB B *
        Matrix.lqrGain (tildeAState A) (tildeB B) (rDiag R) P = Acl := by
      dsimp only [Acl, K]; rw [centralizedStateGain_def, add_mul_dareFeedbackGain]
    rw [Matrix.steinLinearMap_apply, hAcl] at hs; dsimp only [K]
    rw [centralizedStateGain_def, dareFeedbackGain_def, Matrix.transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]; exact hs
  have htelescope : Xk ⬝ᵥ (P *ᵥ Xk) - stackState (x (k + 1)) ⬝ᵥ (P *ᵥ stackState (x (k + 1))) =
      Xk ⬝ᵥ ((Q_state + Kᵀ * rDiag R * K) *ᵥ Xk) -
        2 * (Xk ⬝ᵥ ((Aclᵀ * P * Ω) *ᵥ Zk)) - Zk ⬝ᵥ (omegaState2 B K P *ᵥ Zk) := by
    rw [stackState_distributed_succ]
    change Xk ⬝ᵥ (P *ᵥ Xk) - (Acl *ᵥ Xk + Ω *ᵥ Zk) ⬝ᵥ (P *ᵥ (Acl *ᵥ Xk + Ω *ᵥ Zk)) = _
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_symm hP.isHermitian.isSymm (Ω *ᵥ Zk) (Acl *ᵥ Xk),
      ← dotProduct_transpose_mul_mul_vec Acl P Acl Xk Xk,
      ← dotProduct_transpose_mul_mul_vec Acl P Ω Xk Zk,
      ← dotProduct_transpose_mul_mul_vec Ω P Ω Zk Zk, ← omega_state2_def]
    have hX : Xk ⬝ᵥ (P *ᵥ Xk) - Xk ⬝ᵥ ((Aclᵀ * P * Acl) *ᵥ Xk) =
        Xk ⬝ᵥ ((Q_state + Kᵀ * rDiag R * K) *ᵥ Xk) := by
      rw [← dotProduct_sub, ← sub_mulVec, hstein]
    linarith
  have hpert : augStateVec A B K C L x₀ XHat₀ k ⬝ᵥ
      (costDiffBlockState A B R K P *ᵥ augStateVec A B K C L x₀ XHat₀ k) =
      2 * (Xk ⬝ᵥ ((Aclᵀ * P * Ω) *ᵥ Zk)) - 2 * (Xk ⬝ᵥ (omegaState1 R K *ᵥ Zk)) +
        (∑ i : V, ek i ⬝ᵥ (((Ki i)ᵀ * R i * Ki i) *ᵥ ek i)) + Zk ⬝ᵥ (omegaState2 B K P *ᵥ Zk) := by
    rw [augStateVec_def, costDiffBlock_state_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
      zero_add, sum_elim_dotProduct]
    change Xk ⬝ᵥ (costDiffM1 A B R K P *ᵥ Zk) +
      Zk ⬝ᵥ ((costDiffM1 A B R K P)ᵀ *ᵥ Xk + costDiffM2 B R K P *ᵥ Zk) = _
    rw [dotProduct_add, dotProduct_mulVec Zk, vecMul_transpose, dotProduct_comm _ Xk,
      costDiffM_1_def, sub_mulVec, dotProduct_sub]
    have hsub : Zk ⬝ᵥ (costDiffM2 B R K P *ᵥ Zk) - Zk ⬝ᵥ (omegaState2 B K P *ᵥ Zk) =
        ∑ i : V, ek i ⬝ᵥ (((Ki i)ᵀ * R i * Ki i) *ᵥ ek i) := by
      rw [← dotProduct_sub, ← sub_mulVec]
      change (∑ r : V × (V × n), Zk r *
        ∑ c : V × (V × n), (costDiffM2 B R K P r c - omegaState2 B K P r c) * Zk c) = _
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∑ p : V × n, Zk (i, p) * ∑ c : V × (V × n), _) = ∑ p : V × n, _ * ∑ q' : V × n, _
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fintype.sum_prod_type]; dsimp only [Zk, ek, Ki]; rw [stackStateObsTilde_apply]; congr 1
      rw [Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [costDiffM_2_apply, stackStateObsTilde_apply, ↓reduceIte, add_sub_cancel_right]
    change (Xk ⬝ᵥ ((Aclᵀ * P * Ω) *ᵥ Zk) - Xk ⬝ᵥ (omegaState1 R K *ᵥ Zk)) + _ = _; linarith
  have homega1 : Xk ⬝ᵥ (omegaState1 R K *ᵥ Zk) =
      ∑ i : V, (Ki i *ᵥ Xk) ⬝ᵥ (R i *ᵥ (Ki i *ᵥ ek i)) := by
    rw [omega_state1_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ dotProduct_transpose_mul_mul_vec (Ki i) (R i) (Ki i) _ _
  have hstage : stateStageCost Q_state R (x k) (distributedStateControl K (XHat k)) =
      Xk ⬝ᵥ ((Q_state + Kᵀ * rDiag R * K) *ᵥ Xk) - 2 * (Xk ⬝ᵥ (omegaState1 R K *ᵥ Zk)) +
        ∑ i : V, ek i ⬝ᵥ (((Ki i)ᵀ * R i * Ki i) *ᵥ ek i) := by
    rw [stateStageCost_def, add_mulVec, dotProduct_add, transpose_mul_R_diag_mul,
      ← sum_matrix_mulVec, dotProduct_sum, homega1]
    have hu_i (i : V) : distributedStateControl K (XHat k) i ⬝ᵥ
        (R i *ᵥ distributedStateControl K (XHat k) i) =
        Xk ⬝ᵥ (((Ki i)ᵀ * R i * Ki i) *ᵥ Xk) - 2 * ((Ki i *ᵥ Xk) ⬝ᵥ (R i *ᵥ (Ki i *ᵥ ek i))) +
          ek i ⬝ᵥ (((Ki i)ᵀ * R i * Ki i) *ᵥ ek i) := by
      rw [distributedStateControl_def, show XHat k i = Xk - ek i by
        dsimp only [Xk, ek, x, XHat]; rw [stateObsTilde_def, sub_sub_cancel]]
      change (Ki i *ᵥ (Xk - ek i)) ⬝ᵥ (R i *ᵥ (Ki i *ᵥ (Xk - ek i))) = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_mulVec_symm (hR i).isHermitian.isSymm (Ki i *ᵥ ek i) (Ki i *ᵥ Xk),
        dotProduct_transpose_mul_mul_vec (Ki i) (R i) (Ki i) Xk Xk,
        dotProduct_transpose_mul_mul_vec (Ki i) (R i) (Ki i)]; ring
    simp_rw [hu_i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change Xk ⬝ᵥ (Q_state *ᵥ Xk) + _ = _; dsimp only [Ki]; linarith
  linarith [htelescope, hpert, hstage]

variable [DecidableEq n]

/-- Infinite-horizon distributed state-feedback cost formula, cost-difference nonnegativity,
geometric `γ ^ (2 * s)` decay bound, and asymptotic optimality under `Matrix.IsStabilizingDARE`
and Schur-stable `\tilde{A}_c`. -/
theorem theorem4_stateCostDifference
    {Q_state : Matrix (V × n) (V × n) ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
    {P : Matrix (V × n) (V × n) ℝ} (hQs : Q_state.PosSemidef) (hR : ∀ i, (R i).PosDef)
    (hstab : Matrix.IsStabilizingDARE (tildeAState A) (tildeB B) Q_state (rDiag R) P)
    (hAc : (tildeAc A B (centralizedStateGain A B R P) C L).IsSchurStable)
    (x₀ : V → n → ℝ) (XHat₀ : V → V × n → ℝ) :
    let K := centralizedStateGain A B R P; let x := distributedStateAgentTraj A B K C L x₀ XHat₀
    let ustar (k : ℕ) := distributedStateControl K (distributedStateObsTraj A B K C L x₀ XHat₀ k)
    let z := augStateVec A B K C L x₀ XHat₀; let D := costDiffBlockState A B R K P
    (∀ s : ℕ,
      Summable (fun k ↦ stateStageCost Q_state R (x (s + k)) (ustar (s + k))) ∧
      Summable (fun k ↦ z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) ∧
      stateCost Q_state R x ustar s =
        stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) + ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
      stateCost Q_state R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) =
        ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
      0 ≤ stateCost Q_state R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s))) ∧
    (∃ C₀ ≥ 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ s : ℕ,
      stateCost Q_state R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) ≤
        C₀ * γ ^ (2 * s)) ∧
    Tendsto (fun s ↦ stateCost Q_state R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)))
      atTop (𝓝 0) ∧
    ∀ ε > 0, ∃ M : ℕ, ∀ s ≥ M,
      stateCost Q_state R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) < ε := by
  intro K x ustar z D
  obtain ⟨hP_psd, hdare, _⟩ := Matrix.isStabilizingDARE_iff.mp hstab
  have hbar : (barAc A B K C L).IsSchurStable :=
    (theorem3_stateConsensus_of_isStabilizingDARE hstab hAc).1
  obtain ⟨C₀, hC₀, γ, hγ, hD_geom⟩ := summable_and_tsum_pow_quad_le hbar D (z 0)
  let P_aug : Matrix ((V × n) ⊕ (V × (V × n))) ((V × n) ⊕ (V × (V × n))) ℝ :=
    Matrix.fromBlocks P 0 0 0
  obtain ⟨_, _, _, _, hP_geom⟩ := summable_and_tsum_pow_quad_le hbar P_aug (z 0)
  have hz_pow : ∀ t, z t = (barAc A B K C L ^ t) *ᵥ z 0 := augStateVec_eq_pow A B K C L x₀ XHat₀
  have hXP_eq (t : ℕ) : stackState (x t) ⬝ᵥ (P *ᵥ stackState (x t)) =
      ((barAc A B K C L ^ t) *ᵥ z 0) ⬝ᵥ (P_aug *ᵥ ((barAc A B K C L ^ t) *ᵥ z 0)) := by
    rw [← hz_pow t]; dsimp only [z, P_aug]
    rw [augStateVec_def, Matrix.fromBlocks_mulVec, sum_elim_dotProduct]; simp [x]
  have hX0 : Tendsto (fun t ↦ stackState (x t)) atTop (𝓝 0) := by
    have haug0 : Tendsto z atTop (𝓝 0) := by
      simpa only [← hz_pow] using tendsto_pow_mulVec_zero_of_isSchurStable hbar (z 0)
    exact tendsto_pi_nhds.mpr fun p ↦ by
      simpa only [z, x, augStateVec_inl, Pi.zero_apply] using tendsto_pi_nhds.mp haug0 (Sum.inl p)
  let ΔJ (s : ℕ) := stateCost Q_state R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s))
  have hsum_D (s : ℕ) : Summable (fun k ↦ z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) :=
    (hD_geom s).1.congr fun k ↦ by rw [← hz_pow (s + k)]
  have hstage_hs (s : ℕ) : HasSum (fun k ↦ stateStageCost Q_state R (x (s + k)) (ustar (s + k)))
      (stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) + ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) := by
    have htel := hasSum_sub_succ_of_summable <|
      (hP_geom s).1.congr fun k ↦ (hXP_eq (s + k)).symm
    simp only [Nat.add_zero] at htel
    exact (htel.add (hsum_D s).hasSum).congr_fun fun k ↦
      stateStageCost_distributed_eq A B C L hQs hR hP_psd hdare x₀ XHat₀ (s + k)
  have hcost_eq (s : ℕ) : stateCost Q_state R x ustar s =
      stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) + ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) := by
    rw [stateCost_def]; exact (hstage_hs s).tsum_eq
  have hnonneg (s : ℕ) : 0 ≤ ΔJ s := by
    let u_s (k : ℕ) := stackInput (ustar (s + k))
    let X_s := Matrix.controlTrajectory (tildeAState A) (tildeB B) (stackState (x s)) u_s
    have htraj_s (k : ℕ) : stackState (x (s + k)) = X_s k := by
      have hx_ag := distributedStateAgentTraj_eq_agentTrajectory A B K C L x₀ XHat₀
      dsimp only [x, X_s]; rw [hx_ag (s + k), hx_ag s,
        stackState_agentTrajectory_eq_controlTrajectory,
        stackState_agentTrajectory_eq_controlTrajectory, controlTrajectory_add]
    have hstage_lqr (k : ℕ) : stateStageCost Q_state R (x (s + k)) (ustar (s + k)) =
        X_s k ⬝ᵥ (Q_state *ᵥ X_s k) + u_s k ⬝ᵥ (rDiag R *ᵥ u_s k) := by
      rw [stateStageCost_eq_lqrStageCost, ← htraj_s k]
    have hle := Matrix.le_tsum_stageCost_of_isStabilizingDARE (posDef_R_diag hR) hstab
      (((tendsto_add_atTop_iff_nat s).mpr hX0).congr fun k ↦ by rw [add_comm k s, htraj_s k])
      ((hstage_hs s).summable.congr hstage_lqr)
    have hcost_lqr : stateCost Q_state R x ustar s =
        ∑' k, (X_s k ⬝ᵥ (Q_state *ᵥ X_s k) + u_s k ⬝ᵥ (rDiag R *ᵥ u_s k)) := by
      rw [stateCost_def]; exact tsum_congr hstage_lqr
    dsimp only [ΔJ]; linarith
  have hgeom_bound (s : ℕ) : ΔJ s ≤ C₀ * γ ^ (2 * s) := by
    rw [show ΔJ s = ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) by dsimp only [ΔJ]; linarith [hcost_eq s],
      tsum_congr fun k ↦ by rw [hz_pow (s + k)]]; exact (hD_geom s).2
  have htendsto : Tendsto ΔJ atTop (𝓝 0) := squeeze_zero hnonneg hgeom_bound <| by
    simpa only [← pow_mul, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg γ)
      (pow_lt_one₀ hγ.1.le hγ.2 two_ne_zero)).const_mul C₀
  refine ⟨fun s ↦ ⟨(hstage_hs s).summable, hsum_D s, hcost_eq s,
    by linarith [hcost_eq s], hnonneg s⟩, ⟨C₀, hC₀, γ, hγ, hgeom_bound⟩, htendsto, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htendsto ε hε
  exact ⟨M, fun s hs ↦ by
    have hd := hM s hs; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg s)] at hd⟩

/-- Specialization of the distributed state-feedback cost-difference and asymptotic optimality
theorem to `completeLaplacianCost Q` under a unique positive definite DARE solution `P`. -/
theorem theorem4_stateCostDifference_completeLaplacian
    {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ} {P : Matrix (V × n) (V × n) ℝ}
    (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef) (hP : P.PosDef)
    (hdare : Matrix.riccatiStep (tildeAState A) (tildeB B)
      (completeLaplacianCost (V := V) Q) (rDiag R) P = P)
    (huniq : ∀ P', P'.PosDef → Matrix.riccatiStep (tildeAState A) (tildeB B)
      (completeLaplacianCost (V := V) Q) (rDiag R) P' = P' → P' = P)
    (hAc : (tildeAc A B (centralizedStateGain A B R P) C L).IsSchurStable)
    (x₀ : V → n → ℝ) (XHat₀ : V → V × n → ℝ) :
    let Qc := completeLaplacianCost (V := V) Q; let K := centralizedStateGain A B R P
    let x := distributedStateAgentTraj A B K C L x₀ XHat₀
    let ustar (k : ℕ) := distributedStateControl K (distributedStateObsTraj A B K C L x₀ XHat₀ k)
    let z := augStateVec A B K C L x₀ XHat₀; let D := costDiffBlockState A B R K P
    (∀ s : ℕ,
      Summable (fun k ↦ stateStageCost Qc R (x (s + k)) (ustar (s + k))) ∧
      Summable (fun k ↦ z (s + k) ⬝ᵥ (D *ᵥ z (s + k))) ∧
      stateCost Qc R x ustar s =
        stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) + ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
      stateCost Qc R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) =
        ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
      0 ≤ stateCost Qc R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s))) ∧
    (∃ C₀ ≥ 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ s : ℕ,
      stateCost Qc R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) ≤
        C₀ * γ ^ (2 * s)) ∧
    Tendsto (fun s ↦ stateCost Qc R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)))
      atTop (𝓝 0) ∧
    ∀ ε > 0, ∃ M : ℕ, ∀ s ≥ M,
      stateCost Qc R x ustar s - stackState (x s) ⬝ᵥ (P *ᵥ stackState (x s)) < ε :=
  theorem4_stateCostDifference A B C L (posSemidef_completeLaplacianCost hQ) hR
    (isStabilizingDARE_of_unique_posDef_dare (posSemidef_completeLaplacianCost hQ)
      (posDef_R_diag hR) hP hdare huniq) hAc x₀ XHat₀
end StateCostDifferenceTheorems

end Papers.arxiv_2309_12577
