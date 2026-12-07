module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Shuyu Zhan, Melanie N.
   Zeilinger, Glen Chou, "VISION-SLS: Safe Perception-Based Control from Learned Visual
   Representations via System Level Synthesis", arXiv:2604.24894 (v1),
   https://arxiv.org/abs/2604.24894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24894.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Robust Constraint Satisfaction for Output-Feedback SLS

Formalizes the support function of the unit $\ell_\infty$ ball, linear robust polytopic
constraint tightening (`prop:linear_robust_constraint_satisfaction`), and causal inductive
nonlinear robust constraint satisfaction (`prop:robust_constraint_nonlinear`) for
`arXiv:2604.24894v1`.

## Main declarations

- `dotProduct_le_rowL1Norm_of_mem_unitLinfBall`, `abs_dotProduct_le_rowL1Norm_of_mem_unitLinfBall`,
  `exists_mem_unitLinfBall_dotProduct_eq_rowL1Norm`, `isLUB_support_unitLinfBall_rowL1Norm`,
  `support_unitLinfBall_eq_rowL1Norm`, `forall_unitLinfBall_dot_le_iff_rowL1Norm_le`,
  `forall_unitLinfBall_sum_dot_le_iff`: support-function characterization of the unit
  $\ell_\infty$ ball as the $\ell_1$ norm.
- `linear_robust_constraint_satisfaction_iff`,
  `linear_robust_constraint_satisfaction_closedLoop_iff`: exact equivalence between robust
  polytopic safety and the tightened $\ell_1$ inequalities (`eq:robust_constraint`).
- `IsNonlinearClosedLoopTrajectory`, `existsUnique_nonlinearClosedLoopTrajectory`,
  `robust_constraint_nonlinear`: existence and uniqueness of the causal closed-loop nonlinear
  rollout and inductive tube/safety certification (`eq:nonlin_constraint_tight`--
  `eq:nonlin_constraint_tight_tau`).
- `LiteralLinearizationRemainderBound`, `prop_robust_constraint_nonlinear_literal_lin_error_fails`:
  counterexample showing the literal deterministic remainder bound of `ass:lin_error` without
  process noise $E(x_k) w_k$ fails tube and constraint safety.

## Source correspondence

- `main_arxiv.tex`, Section IV
  (`prop:linear_robust_constraint_satisfaction`, `eq:robust_constraint`, L479--492), Section V
  (`ass:lin_error`, `prop:robust_constraint_nonlinear`, `eq:nonlin_constraint_tight`--
  `eq:nonlin_constraint_tight_tau`, L584--597, L666--693), and Appendices A & B
  (`appA_proof_SLC`, L1019--1030; `appendix:proof_robust_constraint_nonlinear`, L1273--1324).

## Formalization Notes

- Literal `ass:lin_error` (`eq:dyn_remainder_bound`, L589--594) omits $E(x_k) w_k$ while
  `prop:robust_constraint_nonlinear` sets $\Sigma_j = \sigma(\tau_j, z_j, v_j) I_{n_x}$ (L687).
  `prop_robust_constraint_nonlinear_literal_lin_error_fails` exhibits a counterexample;
  `robust_constraint_nonlinear` uses the repaired `LinearizationErrorBound` (matching Appendix B,
  L1279). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2604_24894

open Matrix BigOperators

public section

section SupportFunction

/-- Upper bound for the support function of `unitLinfBall α`: if $\|d\|_\infty \le 1$, then
$a^\top d \le \|a\|_1$. -/
theorem dotProduct_le_rowL1Norm_of_mem_unitLinfBall {α : Type*} [Fintype α]
    (a d : α → ℝ) (hd : d ∈ unitLinfBall α) :
    ∑ i, a i * d i ≤ rowL1Norm a := by
  rw [rowL1Norm_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    a i * d i ≤ |a i * d i| := le_abs_self _
    _ = |a i| * |d i| := abs_mul _ _
    _ ≤ |a i| * 1 := mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
    _ = |a i| := mul_one _

/-- Absolute-value bound on a linear functional over `unitLinfBall α`: if $\|d\|_\infty \le 1$,
then $|a^\top d| \le \|a\|_1$. -/
theorem abs_dotProduct_le_rowL1Norm_of_mem_unitLinfBall {α : Type*} [Fintype α]
    (a d : α → ℝ) (hd : d ∈ unitLinfBall α) :
    |∑ i, a i * d i| ≤ rowL1Norm a := by
  rw [rowL1Norm_def]
  calc
    |∑ i, a i * d i| ≤ ∑ i, |a i * d i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |a i| * |d i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i, |a i| * 1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
    _ = ∑ i, |a i| := by simp

/-- Attainability of the $\ell_1$ norm on `unitLinfBall α`: there exists $d \in \mathcal{B}^\alpha$
such that $a^\top d = \|a\|_1$. -/
theorem exists_mem_unitLinfBall_dotProduct_eq_rowL1Norm {α : Type*} [Fintype α]
    (a : α → ℝ) :
    ∃ d ∈ unitLinfBall α, ∑ i, a i * d i = rowL1Norm a := by
  classical
  refine ⟨fun i ↦ if 0 ≤ a i then 1 else -1, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> norm_num
  · rw [rowL1Norm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h
      rw [mul_neg_one, abs_of_neg h]

/-- `rowL1Norm a` is the least upper bound of $\{a^\top d \mid d \in \mathcal{B}^\alpha\}$. -/
theorem isLUB_support_unitLinfBall_rowL1Norm {α : Type*} [Fintype α] (a : α → ℝ) :
    IsLUB ((fun d ↦ ∑ i, a i * d i) '' unitLinfBall α) (rowL1Norm a) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact dotProduct_le_rowL1Norm_of_mem_unitLinfBall a d hd
  · intro r hr
    obtain ⟨d, hd, hEq⟩ := exists_mem_unitLinfBall_dotProduct_eq_rowL1Norm a
    rw [← hEq]
    exact hr ⟨d, hd, rfl⟩

/-- The support function of `unitLinfBall α` in direction $a$ equals `rowL1Norm a`. -/
theorem support_unitLinfBall_eq_rowL1Norm {α : Type*} [Fintype α] (a : α → ℝ) :
    sSup ((fun d ↦ ∑ i, a i * d i) '' unitLinfBall α) = rowL1Norm a :=
  (isLUB_support_unitLinfBall_rowL1Norm a).csSup_eq (by
    obtain ⟨d, hd, _⟩ := exists_mem_unitLinfBall_dotProduct_eq_rowL1Norm a
    exact ⟨_, d, hd, rfl⟩)

/-- Robust linear inequality characterization over `unitLinfBall α`. -/
theorem forall_unitLinfBall_dot_le_iff_rowL1Norm_le {α : Type*} [Fintype α]
    (a : α → ℝ) (r : ℝ) :
    (∀ d ∈ unitLinfBall α, ∑ i, a i * d i ≤ r) ↔ rowL1Norm a ≤ r := by
  constructor
  · intro h
    obtain ⟨d, hd, hEq⟩ := exists_mem_unitLinfBall_dotProduct_eq_rowL1Norm a
    rw [← hEq]; exact h d hd
  · intro h d hd
    exact (dotProduct_le_rowL1Norm_of_mem_unitLinfBall a d hd).trans h

/-- Robust linear inequality characterization over two independent finite families of vectors in
`unitLinfBall`. -/
theorem forall_unitLinfBall_sum_dot_le_iff {ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    (a₁ : ι₁ → α₁ → ℝ) (a₂ : ι₂ → α₂ → ℝ) (r : ℝ) :
    (∀ (d₁ : ι₁ → α₁ → ℝ) (d₂ : ι₂ → α₂ → ℝ),
      (∀ j, d₁ j ∈ unitLinfBall α₁) → (∀ j, d₂ j ∈ unitLinfBall α₂) →
      (∑ j, ∑ p, a₁ j p * d₁ j p) + (∑ j, ∑ q, a₂ j q * d₂ j q) ≤ r) ↔
    (∑ j, rowL1Norm (a₁ j)) + (∑ j, rowL1Norm (a₂ j)) ≤ r := by
  constructor
  · intro h
    classical
    choose d₁ hd₁ hEq₁ using fun j ↦ exists_mem_unitLinfBall_dotProduct_eq_rowL1Norm (a₁ j)
    choose d₂ hd₂ hEq₂ using fun j ↦ exists_mem_unitLinfBall_dotProduct_eq_rowL1Norm (a₂ j)
    rw [← Finset.sum_congr rfl fun j _ ↦ hEq₁ j, ← Finset.sum_congr rfl fun j _ ↦ hEq₂ j]
    exact h d₁ d₂ hd₁ hd₂
  · intro h d₁ d₂ hd₁ hd₂
    have h₁ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      dotProduct_le_rowL1Norm_of_mem_unitLinfBall (a₁ j) (d₁ j) (hd₁ j)
    have h₂ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      dotProduct_le_rowL1Norm_of_mem_unitLinfBall (a₂ j) (d₂ j) (hd₂ j)
    exact (add_le_add h₁ h₂).trans h

end SupportFunction

section PrivateBlockHelpers

private lemma sum_fin_eq_sum_le {M : Type*} [AddCommMonoid M]
    {m n : ℕ} (hmn : m ≤ n) (g : Fin n → M) (hg : ∀ j : Fin n, m ≤ j.1 → g j = 0) :
    ∑ j : Fin n, g j = ∑ j : Fin m, g ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ := by
  let e : Fin (m + (n - m)) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e g, Fin.sum_univ_add]
  have hzero : ∑ j : Fin (n - m), g (e (Fin.natAdd m j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hg _ (by change m ≤ m + j.1; omega)
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 1

private lemma vecGet_blkDiagOp_mulVec {m : ℕ} {α β : Type*} [Fintype β]
    (D : Fin m → Matrix α β ℝ) (v : Fin m × β → ℝ) (k : Fin m) :
    vecGet (blkDiagOp D *ᵥ v) k = D k *ᵥ vecGet v k := by
  rw [vecGet_mulVec]
  ext a
  simp only [blkGet_blkDiagOp, Finset.sum_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma procNoiseScaleOp_eq_blkDiag {T : ℕ} {nx nu ny : Type*}
    (sys : LTVSystemData T nx nu ny) :
    procNoiseScaleOp sys = blkDiagOp (fun r ↦ blkGet (procNoiseScaleOp sys) r r) := by
  refine blkMatrix_ext fun k j ↦ ?_
  have hk : blkGet (procNoiseScaleOp sys) k k =
      Fin.cases sys.Ξ (fun s ↦ sys.E s) k := by
    cases k using Fin.cases with
    | zero => exact blkGet_procNoiseScaleOp_zero sys
    | succ s => exact blkGet_procNoiseScaleOp_succ sys s
  rw [blkGet_blkDiagOp, hk]
  exact blkGet_blkDiagOp (fun s ↦ Fin.cases sys.Ξ (fun t ↦ sys.E t) s) k j

private lemma measNoiseScaleOp_eq_blkDiag {T : ℕ} {nx nu ny : Type*}
    (sys : LTVSystemData T nx nu ny) :
    measNoiseScaleOp sys = blkDiagOp sys.F := by
  refine blkMatrix_ext fun k j ↦ ?_
  rw [blkGet_blkDiagOp]
  exact blkGet_blkDiagOp sys.F k j

private lemma vecGet_mulVec_tri_blkDiag {m n : ℕ} {α β γ : Type*}
    [Fintype β] [Fintype γ]
    {M : Matrix (Fin m × α) (Fin n × β) ℝ} (D : Fin n → Matrix β γ ℝ) (v : Fin n × γ → ℝ)
    (k : Fin m) (hkn : k.1 + 1 ≤ n)
    (hZero : ∀ j : Fin n, k.1 + 1 ≤ j.1 → blkGet M k j = 0) :
    vecGet (M *ᵥ (blkDiagOp D *ᵥ v)) k =
      ∑ j : Fin (k.1 + 1),
        blkGet M k ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ *ᵥ
          (D ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ *ᵥ vecGet v ⟨j.1, lt_of_lt_of_le j.2 hkn⟩) := by
  rw [vecGet_mulVec, sum_fin_eq_sum_le hkn]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vecGet_blkDiagOp_mulVec]
  · intro j hj
    rw [hZero j hj, Matrix.zero_mulVec]

private lemma sum_mul_sum_apply {α ι : Type*} [Fintype α] [Fintype ι]
    (c : α → ℝ) (v : ι → α → ℝ) :
    ∑ a, c a * (∑ j, v j a) = ∑ j, ∑ a, c a * v j a := by
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]

private lemma dotProduct_add_mulVec_block {α₁ α₂ β γ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β] [Fintype γ]
    (c₁ : α₁ → ℝ) (c₂ : α₂ → ℝ)
    (M₁ : Matrix α₁ β ℝ) (M₂ : Matrix α₂ β ℝ) (E : Matrix β γ ℝ) (d : γ → ℝ) :
    (∑ a, c₁ a * (M₁ *ᵥ (E *ᵥ d)) a) + (∑ b, c₂ b * (M₂ *ᵥ (E *ᵥ d)) b) =
      ∑ q, ((c₁ ᵥ* M₁ + c₂ ᵥ* M₂) ᵥ* E) q * d q := by
  change (c₁ ⬝ᵥ (M₁ *ᵥ (E *ᵥ d))) + (c₂ ⬝ᵥ (M₂ *ᵥ (E *ᵥ d))) =
    ((c₁ ᵥ* M₁ + c₂ ᵥ* M₂) ᵥ* E) ⬝ᵥ d
  rw [Matrix.dotProduct_mulVec (v := c₁), Matrix.dotProduct_mulVec (v := c₂), ← add_dotProduct,
    Matrix.dotProduct_mulVec]

private lemma abs_sum_two_blk_le {ι α β₁ γ₁ β₂ γ₂ : Type*}
    [Fintype ι] [Fintype β₁] [Fintype γ₁] [Fintype β₂] [Fintype γ₂]
    (M₁ : ι → Matrix α β₁ ℝ) (E₁ : ι → Matrix β₁ γ₁ ℝ) (d₁ : ι → γ₁ → ℝ)
    (M₂ : ι → Matrix α β₂ ℝ) (E₂ : ι → Matrix β₂ γ₂ ℝ) (d₂ : ι → γ₂ → ℝ)
    (hd₁ : ∀ j, d₁ j ∈ unitLinfBall γ₁) (hd₂ : ∀ j, d₂ j ∈ unitLinfBall γ₂) (a : α) :
    |(∑ j, (M₁ j *ᵥ (E₁ j *ᵥ d₁ j)) a) + (∑ j, (M₂ j *ᵥ (E₂ j *ᵥ d₂ j)) a)| ≤
      ∑ j, (rowL1Norm ((M₁ j) a ᵥ* E₁ j) + rowL1Norm ((M₂ j) a ᵥ* E₂ j)) := by
  calc
    |(∑ j, (M₁ j *ᵥ (E₁ j *ᵥ d₁ j)) a) + (∑ j, (M₂ j *ᵥ (E₂ j *ᵥ d₂ j)) a)|
        ≤ |∑ j, (M₁ j *ᵥ (E₁ j *ᵥ d₁ j)) a| + |∑ j, (M₂ j *ᵥ (E₂ j *ᵥ d₂ j)) a| :=
        abs_add_le _ _
    _ ≤ (∑ j, |(M₁ j *ᵥ (E₁ j *ᵥ d₁ j)) a|) + (∑ j, |(M₂ j *ᵥ (E₂ j *ᵥ d₂ j)) a|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ j, rowL1Norm ((M₁ j) a ᵥ* E₁ j)) + (∑ j, rowL1Norm ((M₂ j) a ᵥ* E₂ j)) := by
        refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
        · rw [show (M₁ j *ᵥ (E₁ j *ᵥ d₁ j)) a = ∑ p, ((M₁ j) a ᵥ* E₁ j) p * d₁ j p from
            Matrix.dotProduct_mulVec ((M₁ j) a) (E₁ j) (d₁ j)]
          exact abs_dotProduct_le_rowL1Norm_of_mem_unitLinfBall _ _ (hd₁ j)
        · rw [show (M₂ j *ᵥ (E₂ j *ᵥ d₂ j)) a = ∑ q, ((M₂ j) a ᵥ* E₂ j) q * d₂ j q from
            Matrix.dotProduct_mulVec ((M₂ j) a) (E₂ j) (d₂ j)]
          exact abs_dotProduct_le_rowL1Norm_of_mem_unitLinfBall _ _ (hd₂ j)
    _ = _ := (Finset.sum_add_distrib).symm

private lemma dot_sum_two_blk_eq {ι α₁ α₂ β₁ γ₁ β₂ γ₂ : Type*}
    [Fintype ι] [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype γ₁] [Fintype β₂] [Fintype γ₂]
    (c₁ : α₁ → ℝ) (c₂ : α₂ → ℝ)
    (M₁ : ι → Matrix α₁ β₁ ℝ) (N₁ : ι → Matrix α₂ β₁ ℝ) (E₁ : ι → Matrix β₁ γ₁ ℝ)
    (d₁ : ι → γ₁ → ℝ)
    (M₂ : ι → Matrix α₁ β₂ ℝ) (N₂ : ι → Matrix α₂ β₂ ℝ) (E₂ : ι → Matrix β₂ γ₂ ℝ)
    (d₂ : ι → γ₂ → ℝ) :
    (∑ a, c₁ a * ((∑ j, M₁ j *ᵥ (E₁ j *ᵥ d₁ j)) + (∑ j, M₂ j *ᵥ (E₂ j *ᵥ d₂ j))) a) +
      (∑ b, c₂ b * ((∑ j, N₁ j *ᵥ (E₁ j *ᵥ d₁ j)) + (∑ j, N₂ j *ᵥ (E₂ j *ᵥ d₂ j))) b) =
      (∑ j, ∑ p, ((c₁ ᵥ* M₁ j + c₂ ᵥ* N₁ j) ᵥ* E₁ j) p * d₁ j p) +
      (∑ j, ∑ q, ((c₁ ᵥ* M₂ j + c₂ ᵥ* N₂ j) ᵥ* E₂ j) q * d₂ j q) := by
  simp only [Pi.add_apply, Finset.sum_apply, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_sum_apply, sum_mul_sum_apply, sum_mul_sum_apply, sum_mul_sum_apply]
  have h₁ : (∑ j, ∑ a, c₁ a * (M₁ j *ᵥ (E₁ j *ᵥ d₁ j)) a) +
      (∑ j, ∑ b, c₂ b * (N₁ j *ᵥ (E₁ j *ᵥ d₁ j)) b) =
      ∑ j, ∑ p, ((c₁ ᵥ* M₁ j + c₂ ᵥ* N₁ j) ᵥ* E₁ j) p * d₁ j p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ dotProduct_add_mulVec_block c₁ c₂ _ _ _ _
  have h₂ : (∑ j, ∑ a, c₁ a * (M₂ j *ᵥ (E₂ j *ᵥ d₂ j)) a) +
      (∑ j, ∑ b, c₂ b * (N₂ j *ᵥ (E₂ j *ᵥ d₂ j)) b) =
      ∑ j, ∑ q, ((c₁ ᵥ* M₂ j + c₂ ᵥ* N₂ j) ᵥ* E₂ j) q * d₂ j q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ dotProduct_add_mulVec_block c₁ c₂ _ _ _ _
  linarith

private lemma vecGet_stateShiftA_zero {T : ℕ} {nx nu ny : Type*} [Fintype nx]
    (sys : LTVSystemData T nx nu ny) (v : Fin (T + 1) × nx → ℝ) :
    vecGet (stateShiftA sys *ᵥ v) 0 = 0 := by
  rw [vecGet_mulVec]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [blkGet_stateShiftA]

private lemma vecGet_inputShiftOp_zero {T : ℕ} {nx nu ny : Type*} [Fintype nu]
    (sys : LTVSystemData T nx nu ny) (v : Fin T × nu → ℝ) :
    vecGet (inputShiftOp sys *ᵥ v) 0 = 0 := by
  rw [vecGet_mulVec]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [blkGet_inputShiftOp]

private lemma vecGet_obsShiftOp_apply {T : ℕ} {nx nu ny : Type*} [Fintype nx]
    (sys : LTVSystemData T nx nu ny) (v : Fin (T + 1) × nx → ℝ) (j : Fin T) :
    vecGet (obsShiftOp sys *ᵥ v) j = sys.C j *ᵥ vecGet v j.castSucc := by
  rw [vecGet_mulVec, Finset.sum_eq_single j.castSucc]
  · simp [blkGet_obsShiftOp]
  · intro r _ hrj
    have hne : j.1 ≠ r.1 := fun h ↦ hrj (Fin.ext h.symm)
    simp [blkGet_obsShiftOp, hne]
  · intro hmem; exact absurd (Finset.mem_univ j.castSucc) hmem

private lemma vecGet_stateShiftA_succ {T : ℕ} {nx nu ny : Type*} [Fintype nx]
    (sys : LTVSystemData T nx nu ny) (v : Fin (T + 1) × nx → ℝ) (p : Fin T) :
    vecGet (stateShiftA sys *ᵥ v) p.succ = sys.A p *ᵥ vecGet v p.castSucc := by
  rw [vecGet_mulVec, Finset.sum_eq_single p.castSucc]
  · simp [blkGet_stateShiftA]
  · intro r _ hrp
    have hne : p.1 ≠ r.1 := fun h ↦ hrp (Fin.ext h.symm)
    simp [blkGet_stateShiftA, hne]
  · intro hmem; exact absurd (Finset.mem_univ p.castSucc) hmem

private lemma vecGet_inputShiftOp_succ {T : ℕ} {nx nu ny : Type*} [Fintype nu]
    (sys : LTVSystemData T nx nu ny) (v : Fin T × nu → ℝ) (p : Fin T) :
    vecGet (inputShiftOp sys *ᵥ v) p.succ = sys.B p *ᵥ vecGet v p := by
  rw [vecGet_mulVec, Finset.sum_eq_single p]
  · simp [blkGet_inputShiftOp]
  · intro j _ hjp
    have hne : p.1 ≠ j.1 := fun h ↦ hjp (Fin.ext h.symm)
    simp [blkGet_inputShiftOp, hne]
  · intro hmem; exact absurd (Finset.mem_univ p) hmem

private lemma blkGet_Φxw_diag_one {T : ℕ} {nx nu ny : Type*}
    [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    {sys : LTVSystemData T nx nu ny} {Φ : SLSResponse T nx nu ny}
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ)
    (k : Fin (T + 1)) :
    blkGet Φ.Φxw k k = 1 := by
  rcases hCausal with ⟨hΦxw, hΦuw, _, _⟩
  rcases hSLP with ⟨hLeftW, _, _, _⟩
  have h1 := congrArg (fun M ↦ blkGet M k k) hLeftW
  simp only [blkGet_sub, blkGet_one, ↓reduceIte, blkGet_mul] at h1
  have hM : ∑ r : Fin (T + 1), blkGet (stateTransitionOp sys) k r * blkGet Φ.Φxw r k =
      blkGet Φ.Φxw k k := by
    rw [Finset.sum_eq_single k]
    · simp [blkGet_stateTransitionOp]
    · intro r _ hrk
      rcases lt_or_gt_of_ne hrk with hrklt | hrkgt
      · rw [hΦxw r k hrklt, Matrix.mul_zero]
      · rw [isBlockLowerTri_stateTransitionOp sys k r hrkgt, Matrix.zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hZB : ∑ r : Fin T, blkGet (inputShiftOp sys) k r * blkGet Φ.Φuw r k = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrk : k.1 ≤ r.1
    · rw [isStrictBlockLowerTri_inputShiftOp sys k r hrk, Matrix.zero_mul]
    · rw [hΦuw r k (by omega), Matrix.mul_zero]
  rw [hM, hZB, sub_zero] at h1
  exact h1

private lemma mulVec_eq_zero_of_blkLowerTri_diag_one {m : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    {M : Matrix (Fin m × α) (Fin m × α) ℝ}
    (hTri : IsBlockLowerTri M) (hDiag : ∀ k, blkGet M k k = 1)
    {x : Fin m × α → ℝ} (hx : M *ᵥ x = 0) : x = 0 := by
  have hvec : ∀ k : ℕ, (hk : k < m) → vecGet x ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let k0 : Fin m := ⟨k, hk⟩
      have h0 := congrArg (fun v ↦ vecGet v k0) hx
      rw [vecGet_zero, vecGet_mulVec] at h0
      have hsum : ∑ j : Fin m, blkGet M k0 j *ᵥ vecGet x j = vecGet x k0 := by
        rw [Finset.sum_eq_single k0]
        · rw [hDiag k0, Matrix.one_mulVec]
        · intro j _ hjk
          rcases Nat.lt_or_gt_of_ne (fun h ↦ hjk (Fin.ext h)) with hlt | hgt
          · rw [ih j.1 hlt j.2, Matrix.mulVec_zero]
          · rw [hTri k0 j hgt, Matrix.zero_mulVec]
        · intro hmem; exact absurd (Finset.mem_univ k0) hmem
      rw [hsum] at h0
      exact h0
  exact blkVec_ext fun k ↦ hvec k.1 k.2

private lemma isUnit_of_blkLowerTri_diag_one {m : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    {M : Matrix (Fin m × α) (Fin m × α) ℝ}
    (hTri : IsBlockLowerTri M) (hDiag : ∀ k, blkGet M k k = 1) :
    IsUnit M := by
  have hinj : Function.Injective (Matrix.mulVecLin M) := fun u v huv ↦ sub_eq_zero.mp (by
    refine mulVec_eq_zero_of_blkLowerTri_diag_one hTri hDiag ?_
    change Matrix.mulVecLin M (u - v) = 0
    rw [map_sub, huv, sub_self])
  have hsurj : Function.Surjective (Matrix.mulVecLin M) :=
    LinearMap.injective_iff_surjective.mp hinj
  let N : Matrix (Fin m × α) (Fin m × α) ℝ :=
    Matrix.of fun i j ↦ Classical.choose (hsurj (Pi.single j 1)) i
  have hMN : M * N = 1 := by
    ext i j
    have hcol : M *ᵥ (fun r ↦ N r j) = Pi.single j (1 : ℝ) :=
      Classical.choose_spec (hsurj (Pi.single j 1))
    change (M *ᵥ fun r ↦ N r j) i = (1 : Matrix (Fin m × α) (Fin m × α) ℝ) i j
    rw [hcol, Pi.single_apply, Matrix.one_apply, eq_comm]
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_exists_inv.mpr ⟨N.det, by
    rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩)

private lemma isBlockLowerTri_inv_of_blkLowerTri_diag_one {m : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    {M : Matrix (Fin m × α) (Fin m × α) ℝ}
    (hTri : IsBlockLowerTri M) (hDiag : ∀ k, blkGet M k k = 1) :
    IsBlockLowerTri M⁻¹ := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M
    ((Matrix.isUnit_iff_isUnit_det M).mp (isUnit_of_blkLowerTri_diag_one hTri hDiag))
  have hEntry : ∀ k : ℕ, (hk : k < m) → ∀ j : Fin m, k < j.1 → blkGet M⁻¹ ⟨k, hk⟩ j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk j hkj
      let k0 : Fin m := ⟨k, hk⟩
      have h1 := congrArg (fun A ↦ blkGet A k0 j) hmul
      rw [blkGet_mul, blkGet_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) (by
          change k ≠ j.1; omega))] at h1
      have hsum : ∑ r : Fin m, blkGet M k0 r * blkGet M⁻¹ r j = blkGet M⁻¹ k0 j := by
        rw [Finset.sum_eq_single k0]
        · rw [hDiag k0, Matrix.one_mul]
        · intro r _ hrk
          rcases Nat.lt_or_gt_of_ne (fun h ↦ hrk (Fin.ext h)) with hlt | hgt
          · rw [ih r.1 hlt r.2 j (Nat.lt_trans hlt hkj), Matrix.mul_zero]
          · rw [hTri k0 r hgt, Matrix.zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ k0) hmem
      rw [hsum] at h1
      exact h1
  exact fun k j hkj ↦ hEntry k.1 k.2 j hkj

private lemma isStrictBlockLowerTri_recoverControllerGain_aux
    {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    {sys : LTVSystemData T nx nu ny} {Φ : SLSResponse T nx nu ny}
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ) :
    IsStrictBlockLowerTri (recoverControllerGain Φ) := by
  have hDiag : ∀ k, blkGet Φ.Φxw k k = 1 := blkGet_Φxw_diag_one hCausal hSLP
  rcases hCausal with ⟨hΦxw, hΦuw, hΦxe, hΦue⟩
  rw [recoverControllerGain_def]
  have hInv := isBlockLowerTri_inv_of_blkLowerTri_diag_one hΦxw hDiag
  exact hΦue.sub ((hΦuw.mul hInv).mul_isStrictBlockLowerTri hΦxe)

private lemma slp_closedLoop_forward_aux
    {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    {sys : LTVSystemData T nx nu ny} {Φ : SLSResponse T nx nu ny}
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ)
    (wVec : Fin (T + 1) × nx → ℝ) (eVec : Fin T × ny → ℝ) :
    let Δx := Φ.Φxw *ᵥ wVec + Φ.Φxe *ᵥ eVec
    let Δu := Φ.Φuw *ᵥ wVec + Φ.Φue *ᵥ eVec
    let Δy := obsShiftOp sys *ᵥ Δx + eVec
    Δx = stateShiftA sys *ᵥ Δx + inputShiftOp sys *ᵥ Δu + wVec ∧
      Δu = recoverControllerGain Φ *ᵥ Δy := by
  have hDiag : ∀ k, blkGet Φ.Φxw k k = 1 := blkGet_Φxw_diag_one hCausal hSLP
  rcases hCausal with ⟨hΦxw, _, _, _⟩
  rcases hSLP with ⟨hLeftW, hLeftE, hRightW, hRightE⟩
  have hInvL : Φ.Φxw⁻¹ * Φ.Φxw = 1 := Matrix.nonsing_inv_mul Φ.Φxw
    ((Matrix.isUnit_iff_isUnit_det Φ.Φxw).mp (isUnit_of_blkLowerTri_diag_one hΦxw hDiag))
  have hKZC : recoverControllerGain Φ * obsShiftOp sys = Φ.Φuw * Φ.Φxw⁻¹ := by
    have hM1 : Φ.Φxw * stateTransitionOp sys = 1 + Φ.Φxe * obsShiftOp sys :=
      eq_add_of_sub_eq hRightW
    have hM2 : Φ.Φuw * stateTransitionOp sys = Φ.Φue * obsShiftOp sys :=
      sub_eq_zero.mp hRightE
    have hEq : Φ.Φuw * Φ.Φxw⁻¹ + Φ.Φuw * Φ.Φxw⁻¹ * Φ.Φxe * obsShiftOp sys =
        Φ.Φue * obsShiftOp sys := by
      calc
        Φ.Φuw * Φ.Φxw⁻¹ + Φ.Φuw * Φ.Φxw⁻¹ * Φ.Φxe * obsShiftOp sys
            = Φ.Φuw * Φ.Φxw⁻¹ * (1 + Φ.Φxe * obsShiftOp sys) := by
            simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
        _ = Φ.Φuw * Φ.Φxw⁻¹ * (Φ.Φxw * stateTransitionOp sys) := by rw [← hM1]
        _ = Φ.Φuw * (Φ.Φxw⁻¹ * Φ.Φxw) * stateTransitionOp sys := by
            simp only [Matrix.mul_assoc]
        _ = Φ.Φue * obsShiftOp sys := by rw [hInvL, Matrix.mul_one, hM2]
    rw [recoverControllerGain_def, Matrix.sub_mul]
    exact (eq_sub_of_add_eq hEq).symm
  dsimp only
  constructor
  · have hState : stateTransitionOp sys *ᵥ (Φ.Φxw *ᵥ wVec + Φ.Φxe *ᵥ eVec) -
        inputShiftOp sys *ᵥ (Φ.Φuw *ᵥ wVec + Φ.Φue *ᵥ eVec) = wVec := by
      calc
        stateTransitionOp sys *ᵥ (Φ.Φxw *ᵥ wVec + Φ.Φxe *ᵥ eVec) -
            inputShiftOp sys *ᵥ (Φ.Φuw *ᵥ wVec + Φ.Φue *ᵥ eVec)
            = (stateTransitionOp sys * Φ.Φxw - inputShiftOp sys * Φ.Φuw) *ᵥ wVec +
              (stateTransitionOp sys * Φ.Φxe - inputShiftOp sys * Φ.Φue) *ᵥ eVec := by
              simp only [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_mulVec]; abel
        _ = wVec := by rw [hLeftW, hLeftE, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    have hTrans : stateTransitionOp sys *ᵥ (Φ.Φxw *ᵥ wVec + Φ.Φxe *ᵥ eVec) =
        (Φ.Φxw *ᵥ wVec + Φ.Φxe *ᵥ eVec) -
          stateShiftA sys *ᵥ (Φ.Φxw *ᵥ wVec + Φ.Φxe *ᵥ eVec) := by
      change (1 - stateShiftA sys) *ᵥ _ = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hTrans] at hState
    exact (sub_eq_iff_eq_add'.mp (sub_eq_iff_eq_add.mp hState)).trans (by abel)
  · have hKΦxw : recoverControllerGain Φ * obsShiftOp sys * Φ.Φxw = Φ.Φuw := by
      rw [hKZC, Matrix.mul_assoc, hInvL, Matrix.mul_one]
    have hKΦxe : recoverControllerGain Φ * obsShiftOp sys * Φ.Φxe +
        recoverControllerGain Φ = Φ.Φue := by
      rw [hKZC, recoverControllerGain_def]; abel
    calc
      Φ.Φuw *ᵥ wVec + Φ.Φue *ᵥ eVec
          = (recoverControllerGain Φ * obsShiftOp sys * Φ.Φxw) *ᵥ wVec +
            (recoverControllerGain Φ * obsShiftOp sys * Φ.Φxe +
              recoverControllerGain Φ) *ᵥ eVec := by rw [hKΦxw, hKΦxe]
      _ = recoverControllerGain Φ *ᵥ
            (obsShiftOp sys *ᵥ (Φ.Φxw *ᵥ wVec + Φ.Φxe *ᵥ eVec) + eVec) := by
            simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            abel

private lemma slp_closedLoop_unique_aux
    {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    {sys : LTVSystemData T nx nu ny} {K : Matrix (Fin T × nu) (Fin T × ny) ℝ}
    (hK : IsStrictBlockLowerTri K)
    {wVec : Fin (T + 1) × nx → ℝ} {eVec : Fin T × ny → ℝ}
    {Δx₁ Δx₂ : Fin (T + 1) × nx → ℝ} {Δu₁ Δu₂ : Fin T × nu → ℝ}
    {Δy₁ Δy₂ : Fin T × ny → ℝ}
    (hx₁ : Δx₁ = stateShiftA sys *ᵥ Δx₁ + inputShiftOp sys *ᵥ Δu₁ + wVec)
    (hy₁ : Δy₁ = obsShiftOp sys *ᵥ Δx₁ + eVec) (hu₁ : Δu₁ = K *ᵥ Δy₁)
    (hx₂ : Δx₂ = stateShiftA sys *ᵥ Δx₂ + inputShiftOp sys *ᵥ Δu₂ + wVec)
    (hy₂ : Δy₂ = obsShiftOp sys *ᵥ Δx₂ + eVec) (hu₂ : Δu₂ = K *ᵥ Δy₂) :
    Δx₁ = Δx₂ ∧ Δu₁ = Δu₂ ∧ Δy₁ = Δy₂ := by
  have hxEq : ∀ m : ℕ, (hm : m < T + 1) → vecGet Δx₁ ⟨m, hm⟩ = vecGet Δx₂ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        change vecGet Δx₁ 0 = vecGet Δx₂ 0
        rw [hx₁, hx₂, vecGet_add, vecGet_add, vecGet_add, vecGet_add,
          vecGet_stateShiftA_zero, vecGet_inputShiftOp_zero,
          vecGet_stateShiftA_zero, vecGet_inputShiftOp_zero]
      | succ p =>
        have hpT : p < T := by omega
        let pT : Fin T := ⟨p, hpT⟩
        have hxp : vecGet Δx₁ pT.castSucc = vecGet Δx₂ pT.castSucc :=
          ih p (Nat.lt_succ_self p) (Nat.lt_trans hpT (Nat.lt_succ_self T))
        have huP : vecGet Δu₁ pT = vecGet Δu₂ pT := by
          rw [hu₁, hu₂, vecGet_mulVec, vecGet_mulVec]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjp : j.1 < p
          · have hxj : vecGet Δx₁ j.castSucc = vecGet Δx₂ j.castSucc :=
              ih j.1 (Nat.lt_trans hjp (Nat.lt_succ_self p)) j.castSucc.2
            rw [hy₁, hy₂, vecGet_add, vecGet_add, vecGet_obsShiftOp_apply,
              vecGet_obsShiftOp_apply, hxj]
          · rw [hK pT j (by change p ≤ j.1; omega), Matrix.zero_mulVec, Matrix.zero_mulVec]
        change vecGet Δx₁ pT.succ = vecGet Δx₂ pT.succ
        rw [hx₁, hx₂, vecGet_add, vecGet_add, vecGet_add, vecGet_add,
          vecGet_stateShiftA_succ, vecGet_inputShiftOp_succ,
          vecGet_stateShiftA_succ, vecGet_inputShiftOp_succ, hxp, huP]
  have hxAll : Δx₁ = Δx₂ := blkVec_ext fun k ↦ hxEq k.1 k.2
  have hyAll : Δy₁ = Δy₂ := by rw [hy₁, hy₂, hxAll]
  exact ⟨hxAll, by rw [hu₁, hu₂, hyAll], hyAll⟩

end PrivateBlockHelpers

section LinearRobustConstraints

private lemma linear_safeSet_margin_eq
    {T : ℕ} {nx nu ny nc : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    (sys : LTVSystemData T nx nu ny) (S : PolytopicSafeSet nx nu nc)
    (Φ : SLSResponse T nx nu ny) (hCausal : IsCausalSLSResponse Φ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ)
    (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ) (i : nc) (k : Fin T) :
    let Δx := Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)
    let Δu := Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)
    (∑ a, S.cx i a * (z k.castSucc + vecGet Δx k.castSucc) a) +
        (∑ a, S.cu i a * (v k + vecGet Δu k) a) + S.b i =
      (∑ j : Fin (k.1 + 1),
        ∑ p, ((S.cx i ᵥ* blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩ +
          S.cu i ᵥ* blkGet Φ.Φuw k ⟨j.1, by omega⟩) ᵥ*
            blkGet (procNoiseScaleOp sys) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩) p *
            vecGet w ⟨j.1, by omega⟩ p) +
      (∑ j : Fin (k.1 + 1),
        ∑ q, ((S.cx i ᵥ* blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩ +
          S.cu i ᵥ* blkGet Φ.Φue k ⟨j.1, by omega⟩) ᵥ* sys.F ⟨j.1, by omega⟩) q *
            vecGet e ⟨j.1, by omega⟩ q) +
      ((∑ a, S.cx i a * z k.castSucc a) + (∑ a, S.cu i a * v k a) + S.b i) := by
  rcases hCausal with ⟨hΦxw, hΦuw, hΦxe, hΦue⟩
  let Δx := Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)
  let Δu := Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)
  have hk1 : k.castSucc.1 + 1 ≤ T + 1 := Nat.succ_le_of_lt (Nat.lt_succ_of_lt k.2)
  have hkT : k.castSucc.1 + 1 ≤ T := k.2
  have hX : vecGet Δx k.castSucc =
      (∑ j : Fin (k.1 + 1), blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩ *ᵥ
        (blkGet (procNoiseScaleOp sys) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ *ᵥ
          vecGet w ⟨j.1, by omega⟩)) +
      (∑ j : Fin (k.1 + 1), blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩ *ᵥ
        (sys.F ⟨j.1, by omega⟩ *ᵥ vecGet e ⟨j.1, by omega⟩)) := by
    dsimp only [Δx]
    rw [vecGet_add, procNoiseScaleOp_eq_blkDiag sys, measNoiseScaleOp_eq_blkDiag sys,
      vecGet_mulVec_tri_blkDiag _ _ k.castSucc hk1 (fun j hj ↦ hΦxw k.castSucc j hj),
      vecGet_mulVec_tri_blkDiag _ _ k.castSucc hkT (fun j hj ↦ hΦxe k.castSucc j (by omega))]
    simp only [blkGet_blkDiagOp_self, Fin.val_castSucc]
  have hU : vecGet Δu k =
      (∑ j : Fin (k.1 + 1), blkGet Φ.Φuw k ⟨j.1, by omega⟩ *ᵥ
        (blkGet (procNoiseScaleOp sys) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ *ᵥ
          vecGet w ⟨j.1, by omega⟩)) +
      (∑ j : Fin (k.1 + 1), blkGet Φ.Φue k ⟨j.1, by omega⟩ *ᵥ
        (sys.F ⟨j.1, by omega⟩ *ᵥ vecGet e ⟨j.1, by omega⟩)) := by
    dsimp only [Δu]
    rw [vecGet_add, procNoiseScaleOp_eq_blkDiag sys, measNoiseScaleOp_eq_blkDiag sys,
      vecGet_mulVec_tri_blkDiag _ _ k (by omega) (fun j hj ↦ hΦuw k j hj),
      vecGet_mulVec_tri_blkDiag _ _ k (by omega) (fun j hj ↦ hΦue k j (by omega))]
    simp only [blkGet_blkDiagOp_self]
  change (∑ a, S.cx i a * (z k.castSucc + vecGet Δx k.castSucc) a) +
      (∑ a, S.cu i a * (v k + vecGet Δu k) a) + S.b i = _
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hX, hU]
  have hDot := dot_sum_two_blk_eq (S.cx i) (S.cu i)
    (fun j : Fin (k.1 + 1) ↦ blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩)
    (fun j : Fin (k.1 + 1) ↦ blkGet Φ.Φuw k ⟨j.1, by omega⟩)
    (fun j : Fin (k.1 + 1) ↦ blkGet (procNoiseScaleOp sys) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩)
    (fun j : Fin (k.1 + 1) ↦ vecGet w ⟨j.1, by omega⟩)
    (fun j : Fin (k.1 + 1) ↦ blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩)
    (fun j : Fin (k.1 + 1) ↦ blkGet Φ.Φue k ⟨j.1, by omega⟩)
    (fun j : Fin (k.1 + 1) ↦ sys.F ⟨j.1, by omega⟩)
    (fun j : Fin (k.1 + 1) ↦ vecGet e ⟨j.1, by omega⟩)
  linarith

/-- Linear robust constraint tightening (`prop:linear_robust_constraint_satisfaction`,
`eq:robust_constraint`, L479--492, L1019--1030): under causal output-feedback SLS response maps
$\mathbf{\Phi}$, the LTV closed-loop trajectory satisfies the polytopic constraints `S` robustly
for all admissible $\ell_\infty$-bounded disturbances iff `linearTightenedConstraintSatisfied`
holds. -/
theorem linear_robust_constraint_satisfaction_iff
    {T : ℕ} {nx nu ny nc : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    (sys : LTVSystemData T nx nu ny) (S : PolytopicSafeSet nx nu nc)
    (Φ : SLSResponse T nx nu ny) (hCausal : IsCausalSLSResponse Φ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) :
    (∀ (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ),
      (∀ j, vecGet w j ∈ unitLinfBall nx) → (∀ j, vecGet e j ∈ unitLinfBall ny) →
      ∀ k : Fin T,
        inSafeSet S
          (z k.castSucc + vecGet (Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) +
            Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)) k.castSucc)
          (v k + vecGet (Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) +
            Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)) k)) ↔
    linearTightenedConstraintSatisfied sys S Φ z v := by
  have hSwap :
      (∀ (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ),
        (∀ j, vecGet w j ∈ unitLinfBall nx) → (∀ j, vecGet e j ∈ unitLinfBall ny) →
        ∀ k : Fin T,
          inSafeSet S
            (z k.castSucc + vecGet (Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) +
              Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)) k.castSucc)
            (v k + vecGet (Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) +
              Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)) k)) ↔
      (∀ (i : nc) (k : Fin T) (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ),
        (∀ j, vecGet w j ∈ unitLinfBall nx) → (∀ j, vecGet e j ∈ unitLinfBall ny) →
        (∑ a, S.cx i a * (z k.castSucc + vecGet (Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) +
          Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)) k.castSucc) a) +
        (∑ a, S.cu i a * (v k + vecGet (Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) +
          Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)) k) a) + S.b i ≤ 0) := by
    simp only [inSafeSet_def]
    exact ⟨fun h i k w e hw he ↦ h w e hw he k i, fun h w e hw he k i ↦ h i k w e hw he⟩
  rw [hSwap]
  refine forall₂_congr fun i k ↦ ?_
  let a₁ : Fin (k.1 + 1) → nx → ℝ := fun j ↦
    ((S.cx i ᵥ* blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩ +
      S.cu i ᵥ* blkGet Φ.Φuw k ⟨j.1, by omega⟩) ᵥ*
      blkGet (procNoiseScaleOp sys) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩)
  let a₂ : Fin (k.1 + 1) → ny → ℝ := fun j ↦
    ((S.cx i ᵥ* blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩ +
      S.cu i ᵥ* blkGet Φ.Φue k ⟨j.1, by omega⟩) ᵥ* sys.F ⟨j.1, by omega⟩)
  let nom : ℝ := (∑ a, S.cx i a * z k.castSucc a) + (∑ a, S.cu i a * v k a) + S.b i
  have hEquiv :
      (∀ (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ),
        (∀ j, vecGet w j ∈ unitLinfBall nx) → (∀ j, vecGet e j ∈ unitLinfBall ny) →
        (∑ a, S.cx i a * (z k.castSucc + vecGet (Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) +
          Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)) k.castSucc) a) +
        (∑ a, S.cu i a * (v k + vecGet (Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) +
          Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)) k) a) + S.b i ≤ 0) ↔
      (∀ (d₁ : Fin (k.1 + 1) → nx → ℝ) (d₂ : Fin (k.1 + 1) → ny → ℝ),
        (∀ j, d₁ j ∈ unitLinfBall nx) → (∀ j, d₂ j ∈ unitLinfBall ny) →
        (∑ j, ∑ p, a₁ j p * d₁ j p) + (∑ j, ∑ q, a₂ j q * d₂ j q) ≤ -nom) := by
    constructor
    · intro h d₁ d₂ hd₁ hd₂
      let w := vecOf (fun j : Fin (T + 1) ↦ if hj : j.1 < k.1 + 1 then d₁ ⟨j.1, hj⟩ else 0)
      let e := vecOf (fun j : Fin T ↦ if hj : j.1 < k.1 + 1 then d₂ ⟨j.1, hj⟩ else 0)
      have hw : ∀ j, vecGet w j ∈ unitLinfBall nx := fun j ↦ by
        rw [vecGet_vecOf]
        split_ifs with hj
        · exact hd₁ _
        · intro _; simp
      have he : ∀ j, vecGet e j ∈ unitLinfBall ny := fun j ↦ by
        rw [vecGet_vecOf]
        split_ifs with hj
        · exact hd₂ _
        · intro _; simp
      have hEval := h w e hw he
      rw [linear_safeSet_margin_eq sys S Φ hCausal z v w e i k] at hEval
      have hDw : ∀ j : Fin (k.1 + 1),
          vecGet w ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.2 k.2)⟩ = d₁ j :=
        fun j ↦ by
          dsimp only [w]
          rw [vecGet_vecOf]
          split_ifs with hj
          · rfl
          · exact absurd j.2 hj
      have hDe : ∀ j : Fin (k.1 + 1),
          vecGet e ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ = d₂ j := fun j ↦ by
        dsimp only [e]
        rw [vecGet_vecOf]
        split_ifs with hj
        · rfl
        · exact absurd j.2 hj
      simp only [hDw, hDe] at hEval; linarith
    · intro h w e hw he
      rw [linear_safeSet_margin_eq sys S Φ hCausal z v w e i k]
      have hBound := h (fun j ↦ vecGet w ⟨j.1, by omega⟩) (fun j ↦ vecGet e ⟨j.1, by omega⟩)
        (fun j ↦ hw _) (fun j ↦ he _)
      linarith
  rw [hEquiv, forall_unitLinfBall_sum_dot_le_iff]
  dsimp only [nom, a₁, a₂]
  simp only [← Finset.sum_add_distrib]
  constructor <;> intro h <;> linarith

/-- Closed-loop LTV formulation of linear robust constraint tightening
(`prop:linear_robust_constraint_satisfaction`, `eq:robust_constraint`, L479--492): when `Φ` is
causal and satisfies `SatisfiesSLPConstraints sys Φ`, robust safety of every stacked LTV
trajectory under `Δu = recoverControllerGain Φ *ᵥ Δy` holds iff
`linearTightenedConstraintSatisfied sys S Φ z v` holds. -/
theorem linear_robust_constraint_satisfaction_closedLoop_iff
    {T : ℕ} {nx nu ny nc : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (sys : LTVSystemData T nx nu ny) (S : PolytopicSafeSet nx nu nc)
    (Φ : SLSResponse T nx nu ny)
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) :
    (∀ (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ)
      (Δx : Fin (T + 1) × nx → ℝ) (Δu : Fin T × nu → ℝ) (Δy : Fin T × ny → ℝ),
      (∀ j, vecGet w j ∈ unitLinfBall nx) → (∀ j, vecGet e j ∈ unitLinfBall ny) →
      IsStackedLTVTrajectory sys Δx Δu Δy w e →
      Δu = recoverControllerGain Φ *ᵥ Δy →
      ∀ k : Fin T, inSafeSet S (z k.castSucc + vecGet Δx k.castSucc) (v k + vecGet Δu k)) ↔
    linearTightenedConstraintSatisfied sys S Φ z v := by
  have hK := isStrictBlockLowerTri_recoverControllerGain_aux hCausal hSLP
  rw [← linear_robust_constraint_satisfaction_iff sys S Φ hCausal z v]
  constructor
  · intro h w e hw he k
    let Δx₀ := Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)
    let Δu₀ := Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)
    let Δy₀ := obsShiftOp sys *ᵥ Δx₀ + measNoiseScaleOp sys *ᵥ e
    obtain ⟨hx₀, hu₀⟩ := slp_closedLoop_forward_aux hCausal hSLP
      (procNoiseScaleOp sys *ᵥ w) (measNoiseScaleOp sys *ᵥ e)
    exact h w e Δx₀ Δu₀ Δy₀ hw he ⟨hx₀, rfl⟩ hu₀ k
  · intro h w e Δx Δu Δy hw he ⟨hx, hy⟩ hu k
    let Δx₀ := Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)
    let Δu₀ := Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)
    obtain ⟨hx₀, hu₀⟩ := slp_closedLoop_forward_aux hCausal hSLP
      (procNoiseScaleOp sys *ᵥ w) (measNoiseScaleOp sys *ᵥ e)
    obtain ⟨hEqX, hEqU, _⟩ := slp_closedLoop_unique_aux hK hx hy hu hx₀ rfl hu₀
    rw [hEqX, hEqU]
    exact h w e hw he k

end LinearRobustConstraints

section NonlinearRobustConstraints

/-- Closed-loop nonlinear trajectory `(x, u, y)` generated by the output-feedback SLS controller
`K = recoverControllerGain Φ` (`eq:system`, `eq:reduced_obs_map`, `eq:output_feedback`), where
`y k` denotes the delayed reduced measurement $y_{k+1}^r$. -/
def IsNonlinearClosedLoopTrajectory {T : ℕ} {nx nu ny : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (Φ : SLSResponse T nx nu ny)
    (Ξ : Matrix nx nx ℝ) (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ)
    (w0 : nx → ℝ) (w : Fin T → nx → ℝ) (e : Fin T → ny → ℝ)
    (x : Fin (T + 1) → nx → ℝ) (u : Fin T → nu → ℝ) (y : Fin T → ny → ℝ) : Prop :=
  x 0 = z 0 + Ξ *ᵥ w0 ∧
    (∀ k : Fin T, y k = nl.Cr *ᵥ x k.castSucc + nl.Fr (x k.castSucc) *ᵥ e k) ∧
    (∀ k : Fin T, u k = v k +
      vecGet (recoverControllerGain Φ *ᵥ vecOf (fun j ↦ y j - nl.Cr *ᵥ z j.castSucc)) k) ∧
    (∀ k : Fin T, x k.succ = nl.f (x k.castSucc) (u k) + nl.E (x k.castSucc) *ᵥ w k)

/-- Equivalence unfolding `IsNonlinearClosedLoopTrajectory`. -/
theorem isNonlinearClosedLoopTrajectory_iff {T : ℕ} {nx nu ny : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (Φ : SLSResponse T nx nu ny)
    (Ξ : Matrix nx nx ℝ) (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ)
    (w0 : nx → ℝ) (w : Fin T → nx → ℝ) (e : Fin T → ny → ℝ)
    (x : Fin (T + 1) → nx → ℝ) (u : Fin T → nu → ℝ) (y : Fin T → ny → ℝ) :
    IsNonlinearClosedLoopTrajectory nl Φ Ξ z v w0 w e x u y ↔
      (x 0 = z 0 + Ξ *ᵥ w0 ∧
        (∀ k : Fin T, y k = nl.Cr *ᵥ x k.castSucc + nl.Fr (x k.castSucc) *ᵥ e k) ∧
        (∀ k : Fin T, u k = v k +
          vecGet (recoverControllerGain Φ *ᵥ vecOf (fun j ↦ y j - nl.Cr *ᵥ z j.castSucc)) k) ∧
        (∀ k : Fin T, x k.succ = nl.f (x k.castSucc) (u k) + nl.E (x k.castSucc) *ᵥ w k)) := by
  exact Iff.rfl

/-- Existence and uniqueness of the causal closed-loop nonlinear trajectory `(x, u, y)` for any
causal SLS controller satisfying `SatisfiesSLPConstraints sys Φ`. -/
theorem existsUnique_nonlinearClosedLoopTrajectory
    {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (sys : LTVSystemData T nx nu ny)
    (Φ : SLSResponse T nx nu ny)
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ)
    (Ξ : Matrix nx nx ℝ) (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ)
    (w0 : nx → ℝ) (w : Fin T → nx → ℝ) (e : Fin T → ny → ℝ) :
    ∃! traj : (Fin (T + 1) → nx → ℝ) × (Fin T → nu → ℝ) × (Fin T → ny → ℝ),
      IsNonlinearClosedLoopTrajectory nl Φ Ξ z v w0 w e traj.1 traj.2.1 traj.2.2 := by
  have hK := isStrictBlockLowerTri_recoverControllerGain_aux hCausal hSLP
  let K := recoverControllerGain Φ
  let xNat : ℕ → (nx → ℝ) := WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
    match n with
    | 0 => z 0 + Ξ *ᵥ w0
    | m + 1 =>
      if hm : m < T then
        let xM := rec m (Nat.lt_succ_self m)
        let uM := v ⟨m, hm⟩ + ∑ j : Fin T,
          if hj : j.1 < m then
            blkGet K ⟨m, hm⟩ j *ᵥ
              (nl.Cr *ᵥ rec j.1 (Nat.lt_trans hj (Nat.lt_succ_self m)) +
                nl.Fr (rec j.1 (Nat.lt_trans hj (Nat.lt_succ_self m))) *ᵥ e j -
                nl.Cr *ᵥ z j.castSucc)
          else 0
        nl.f xM uM + nl.E xM *ᵥ w ⟨m, hm⟩
      else 0
  let x : Fin (T + 1) → nx → ℝ := fun k ↦ xNat k.1
  let y : Fin T → ny → ℝ := fun k ↦ nl.Cr *ᵥ x k.castSucc + nl.Fr (x k.castSucc) *ᵥ e k
  let u : Fin T → nu → ℝ := fun k ↦
    v k + vecGet (K *ᵥ vecOf (fun j ↦ y j - nl.Cr *ᵥ z j.castSucc)) k
  have hx0 : x 0 = z 0 + Ξ *ᵥ w0 := by
    change xNat 0 = z 0 + Ξ *ᵥ w0
    dsimp only [xNat]; rw [WellFounded.fix_eq]
  have hxSucc : ∀ k : Fin T, x k.succ = nl.f (x k.castSucc) (u k) + nl.E (x k.castSucc) *ᵥ w k := by
    intro k
    change xNat (k.1 + 1) = _
    dsimp only [xNat]; rw [WellFounded.fix_eq]; dsimp only
    simp only [k.2, ↓reduceDIte]
    have huEq : v ⟨k.1, k.2⟩ + (∑ j : Fin T,
        if hj : j.1 < k.1 then
          blkGet K ⟨k.1, k.2⟩ j *ᵥ
            (nl.Cr *ᵥ xNat j.1 + nl.Fr (xNat j.1) *ᵥ e j - nl.Cr *ᵥ z j.castSucc)
        else 0) = u k := by
      dsimp only [u]; rw [vecGet_mulVec]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < k.1
      · simp only [hj, ↓reduceDIte, vecGet_vecOf]; rfl
      · simp only [hj, ↓reduceDIte]
        rw [hK k j (by omega), Matrix.zero_mulVec]
    rw [huEq]; rfl
  refine ⟨(x, u, y), ⟨hx0, fun _ ↦ rfl, fun _ ↦ rfl, hxSucc⟩, ?_⟩
  rintro ⟨x', u', y'⟩ ⟨hx'0, hy', hu', hx'Succ⟩
  dsimp only at hx'0 hy' hu' hx'Succ
  have hxEq : ∀ n : ℕ, (hn : n < T + 1) → x' ⟨n, hn⟩ = x ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases n with
      | zero => change x' 0 = x 0; rw [hx'0, hx0]
      | succ p =>
        have hpT : p < T := by omega
        let pT : Fin T := ⟨p, hpT⟩
        have hxp : x' pT.castSucc = x pT.castSucc :=
          ih p (Nat.lt_succ_self p) (Nat.lt_trans hpT (Nat.lt_succ_self T))
        have huP : u' pT = u pT := by
          rw [hu' pT]
          dsimp only [u]
          rw [vecGet_mulVec, vecGet_mulVec]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.1 < p
          · have hxj : x' j.castSucc = x j.castSucc :=
              ih j.1 (Nat.lt_trans hj (Nat.lt_succ_self p)) j.castSucc.2
            rw [vecGet_vecOf, vecGet_vecOf, hy' j, hxj]
          · rw [hK pT j (by change p ≤ j.1; omega), Matrix.zero_mulVec, Matrix.zero_mulVec]
        change x' pT.succ = x pT.succ
        rw [hx'Succ pT, hxSucc pT, hxp, huP]
  have hxAll : x' = x := funext fun k ↦ hxEq k.1 k.2
  have hyAll : y' = y := funext fun k ↦ by rw [hy' k, hxAll]
  have huAll : u' = u := funext fun k ↦ by rw [hu' k, hyAll]
  simp only [Prod.mk.injEq]
  exact ⟨hxAll, huAll, hyAll⟩

private lemma exists_unitLinfBall_scale_eq_of_linfNormLe {α : Type*}
    [Fintype α] [DecidableEq α] (r : α → ℝ) (s : ℝ) (hr : linfNormLe r s) :
    ∃ wHat ∈ unitLinfBall α, (s • (1 : Matrix α α ℝ)) *ᵥ wHat = r := by
  by_cases hEmp : IsEmpty α
  · refine ⟨fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a, ?_⟩
    ext a; exact isEmptyElim a
  · rw [not_isEmpty_iff] at hEmp
    obtain ⟨a₀⟩ := hEmp
    have hsNonneg : 0 ≤ s := (abs_nonneg (r a₀)).trans (hr a₀)
    by_cases hs0 : s = 0
    · refine ⟨0, fun _ ↦ by simp, ?_⟩
      ext a
      have ha : r a = 0 := abs_nonpos_iff.mp ((hr a).trans_eq hs0)
      simp [hs0, ha]
    · refine ⟨fun a ↦ r a / s, ?_, ?_⟩
      · intro a
        rw [abs_div, abs_of_nonneg hsNonneg]
        exact (div_le_one (lt_of_le_of_ne hsNonneg (Ne.symm hs0))).mpr (hr a)
      · ext a
        simp [Matrix.smul_mulVec, Matrix.one_mulVec, mul_div_cancel₀ _ hs0]

private lemma nonlinear_causal_step_repr
    {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (sys : LTVSystemData T nx nu ny)
    (Φ : SLSResponse T nx nu ny)
    (Ξ : Matrix nx nx ℝ) (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ)
    (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ)
    (hC : ∀ k : Fin T, sys.C k = nl.Cr)
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ)
    (hNom : IsNominalTrajectory nl z v)
    (hLin : LinearizationErrorBound nl sys.A sys.B σ z v τ)
    (hPerc : PerceptionErrorBound nl Υ z τ)
    {w0 : nx → ℝ} {w : Fin T → nx → ℝ} {e : Fin T → ny → ℝ}
    (hw0 : w0 ∈ unitLinfBall nx) (hw : ∀ k : Fin T, w k ∈ unitLinfBall nx)
    (he : ∀ k : Fin T, e k ∈ unitLinfBall ny)
    {x : Fin (T + 1) → nx → ℝ} {u : Fin T → nu → ℝ} {y : Fin T → ny → ℝ}
    (hx0 : x 0 = z 0 + Ξ *ᵥ w0)
    (hyEq : ∀ k : Fin T, y k = nl.Cr *ᵥ x k.castSucc + nl.Fr (x k.castSucc) *ᵥ e k)
    (huEq : ∀ k : Fin T, u k = v k +
      vecGet (recoverControllerGain Φ *ᵥ vecOf (fun j ↦ y j - nl.Cr *ᵥ z j.castSucc)) k)
    (hxSucc : ∀ k : Fin T, x k.succ = nl.f (x k.castSucc) (u k) + nl.E (x k.castSucc) *ᵥ w k)
    (k : ℕ) (hk : k < T)
    (ih : ∀ m < k, ∀ hm : m < T,
      linfNormLe (x ⟨m, Nat.lt_succ_of_lt hm⟩ - z ⟨m, Nat.lt_succ_of_lt hm⟩) (τ ⟨m, hm⟩) ∧
      linfNormLe (u ⟨m, hm⟩ - v ⟨m, hm⟩) (τ ⟨m, hm⟩)) :
    let kT : Fin T := ⟨k, hk⟩
    let sigmaBlk : Fin (T + 1) → Matrix nx nx ℝ :=
      Fin.cases Ξ (fun m ↦ σ (τ m) (z m.castSucc) (v m) • 1)
    let upsBlk : Fin T → Matrix ny ny ℝ := fun m ↦ Υ (z m.castSucc) (τ m)
    ∃ (wHat : Fin (kT.1 + 1) → nx → ℝ) (eHat : Fin (kT.1 + 1) → ny → ℝ),
      (∀ j, wHat j ∈ unitLinfBall nx) ∧ (∀ j, eHat j ∈ unitLinfBall ny) ∧
      x kT.castSucc - z kT.castSucc =
        (∑ j : Fin (kT.1 + 1), blkGet Φ.Φxw kT.castSucc ⟨j.1, by omega⟩ *ᵥ
          (sigmaBlk ⟨j.1, by omega⟩ *ᵥ wHat j)) +
        (∑ j : Fin (kT.1 + 1), blkGet Φ.Φxe kT.castSucc ⟨j.1, by omega⟩ *ᵥ
          (upsBlk ⟨j.1, by omega⟩ *ᵥ eHat j)) ∧
      u kT - v kT =
        (∑ j : Fin (kT.1 + 1), blkGet Φ.Φuw kT ⟨j.1, by omega⟩ *ᵥ
          (sigmaBlk ⟨j.1, by omega⟩ *ᵥ wHat j)) +
        (∑ j : Fin (kT.1 + 1), blkGet Φ.Φue kT ⟨j.1, by omega⟩ *ᵥ
          (upsBlk ⟨j.1, by omega⟩ *ᵥ eHat j)) := by
  have hK := isStrictBlockLowerTri_recoverControllerGain_aux hCausal hSLP
  have hDynExist : ∀ j : Fin T, ∃ wHat ∈ unitLinfBall nx,
      j.1 < k →
      (σ (τ j) (z j.castSucc) (v j) • (1 : Matrix nx nx ℝ)) *ᵥ wHat =
        (x j.succ - z j.succ) - sys.A j *ᵥ (x j.castSucc - z j.castSucc) -
          sys.B j *ᵥ (u j - v j) := by
    intro j
    by_cases hjk : j.1 < k
    · obtain ⟨hDx, hDu⟩ := ih j.1 hjk j.2
      have hRem := hLin j (x j.castSucc - z j.castSucc) (u j - v j) (w j) hDx hDu (hw j)
      rw [add_sub_cancel, add_sub_cancel, ← hNom j] at hRem
      have hEqR : nl.f (x j.castSucc) (u j) - z j.succ -
          sys.A j *ᵥ (x j.castSucc - z j.castSucc) - sys.B j *ᵥ (u j - v j) +
          nl.E (x j.castSucc) *ᵥ w j =
          (x j.succ - z j.succ) - sys.A j *ᵥ (x j.castSucc - z j.castSucc) -
            sys.B j *ᵥ (u j - v j) := by rw [hxSucc j]; abel
      rw [hEqR] at hRem
      obtain ⟨wHat, hwHat, hScale⟩ := exists_unitLinfBall_scale_eq_of_linfNormLe _ _ hRem
      exact ⟨wHat, hwHat, fun _ ↦ hScale⟩
    · exact ⟨0, fun _ ↦ by simp, fun h ↦ absurd h hjk⟩
  have hPercExist : ∀ j : Fin T, ∃ eHat ∈ unitLinfBall ny,
      j.1 < k → nl.Fr (x j.castSucc) *ᵥ e j = Υ (z j.castSucc) (τ j) *ᵥ eHat := by
    intro j
    by_cases hjk : j.1 < k
    · obtain ⟨hDx, hDu⟩ := ih j.1 hjk j.2
      obtain ⟨eHat, heHat, hEq⟩ :=
        hPerc j (x j.castSucc - z j.castSucc) (u j - v j) (e j) hDx hDu (he j)
      rw [add_sub_cancel] at hEq
      exact ⟨eHat, heHat, fun _ ↦ hEq⟩
    · exact ⟨0, fun _ ↦ by simp, fun h ↦ absurd h hjk⟩
  classical
  choose wHat hwHatMem hwHatEq using hDynExist
  choose eHat heHatMem heHatEq using hPercExist
  let kT : Fin T := ⟨k, hk⟩
  let sigmaBlk : Fin (T + 1) → Matrix nx nx ℝ :=
    Fin.cases Ξ (fun m ↦ σ (τ m) (z m.castSucc) (v m) • 1)
  let upsBlk : Fin T → Matrix ny ny ℝ := fun m ↦ Υ (z m.castSucc) (τ m)
  let wSeq : Fin (T + 1) × nx → ℝ := vecOf (Fin.cases w0 wHat)
  let eSeq : Fin T × ny → ℝ := vecOf eHat
  let wVec : Fin (T + 1) × nx → ℝ := blkDiagOp sigmaBlk *ᵥ wSeq
  let eVec : Fin T × ny → ℝ := blkDiagOp upsBlk *ᵥ eSeq
  let Δx' := Φ.Φxw *ᵥ wVec + Φ.Φxe *ᵥ eVec
  let Δu' := Φ.Φuw *ᵥ wVec + Φ.Φue *ᵥ eVec
  let Δy' := obsShiftOp sys *ᵥ Δx' + eVec
  obtain ⟨hx'Dyn, hu'Eq⟩ := slp_closedLoop_forward_aux hCausal hSLP wVec eVec
  have hMatchX : ∀ m : ℕ, (hm : m ≤ k) →
      vecGet Δx' ⟨m, by omega⟩ = x ⟨m, by omega⟩ - z ⟨m, by omega⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro hm
      cases m with
      | zero =>
        change vecGet Δx' 0 = x 0 - z 0
        dsimp only [Δx']
        rw [hx'Dyn, vecGet_add, vecGet_add, vecGet_stateShiftA_zero, vecGet_inputShiftOp_zero,
          zero_add, zero_add]
        dsimp only [wVec]
        rw [vecGet_blkDiagOp_mulVec, hx0]
        change Ξ *ᵥ w0 = z 0 + Ξ *ᵥ w0 - z 0
        abel
      | succ p =>
        have hpT : p < T := by omega
        have hpk : p < k := by omega
        let pT : Fin T := ⟨p, hpT⟩
        have hxp : vecGet Δx' pT.castSucc = x pT.castSucc - z pT.castSucc :=
          ihm p (Nat.lt_succ_self p) (Nat.le_of_lt hpk)
        have huP : vecGet Δu' pT = u pT - v pT := by
          dsimp only [Δu']
          rw [hu'Eq, huEq pT, vecGet_mulVec, vecGet_mulVec, add_sub_cancel_left]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjp : j.1 < p
          · have hxj : vecGet Δx' j.castSucc = x j.castSucc - z j.castSucc :=
              ihm j.1 (Nat.lt_trans hjp (Nat.lt_succ_self p)) (by omega)
            dsimp only [Δy', eVec, eSeq]
            rw [vecGet_vecOf, vecGet_add, vecGet_obsShiftOp_apply, vecGet_blkDiagOp_mulVec,
              vecGet_vecOf, hxj, hC j, ← heHatEq j (by omega), hyEq j, Matrix.mulVec_sub]
            congr 1; abel
          · rw [hK pT j (by change p ≤ j.1; omega), Matrix.zero_mulVec, Matrix.zero_mulVec]
        have hwNext : vecGet wVec pT.succ =
            (σ (τ pT) (z pT.castSucc) (v pT) • (1 : Matrix nx nx ℝ)) *ᵥ wHat pT := by
          dsimp only [wVec, wSeq]
          rw [vecGet_blkDiagOp_mulVec, vecGet_vecOf]; simp [sigmaBlk]
        change vecGet Δx' pT.succ = x pT.succ - z pT.succ
        dsimp only [Δx']
        rw [hx'Dyn, vecGet_add, vecGet_add, vecGet_stateShiftA_succ, vecGet_inputShiftOp_succ,
          hxp, huP, hwNext, hwHatEq pT hpk]
        abel
  have hMatchXK : vecGet Δx' kT.castSucc = x kT.castSucc - z kT.castSucc := hMatchX k le_rfl
  have hMatchUK : vecGet Δu' kT = u kT - v kT := by
    dsimp only [Δu']
    rw [hu'Eq, huEq kT, vecGet_mulVec, vecGet_mulVec, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j.1 < k
    · have hxj : vecGet Δx' j.castSucc = x j.castSucc - z j.castSucc :=
        hMatchX j.1 (Nat.le_of_lt hjk)
      dsimp only [Δy', eVec, eSeq]
      rw [vecGet_vecOf, vecGet_add, vecGet_obsShiftOp_apply, vecGet_blkDiagOp_mulVec,
        vecGet_vecOf, hxj, hC j, ← heHatEq j hjk, hyEq j, Matrix.mulVec_sub]
      congr 1; abel
    · rw [hK kT j (by change k ≤ j.1; omega), Matrix.zero_mulVec, Matrix.zero_mulVec]
  rcases hCausal with ⟨hΦxw, hΦuw, hΦxe, hΦue⟩
  have hk1 : kT.castSucc.1 + 1 ≤ T + 1 := Nat.succ_le_of_lt (Nat.lt_succ_of_lt kT.2)
  have hkT : kT.castSucc.1 + 1 ≤ T := kT.2
  have hwMemAll : ∀ i : Fin (T + 1), Fin.cases w0 wHat i ∈ unitLinfBall nx :=
    Fin.cases hw0 hwHatMem
  refine ⟨fun j ↦ vecGet wSeq ⟨j.1, by omega⟩, fun j ↦ vecGet eSeq ⟨j.1, by omega⟩,
    fun j ↦ by dsimp only [wSeq]; rw [vecGet_vecOf]; exact hwMemAll _,
    fun j ↦ by dsimp only [eSeq]; rw [vecGet_vecOf]; exact heHatMem _, ?_, ?_⟩
  · rw [← hMatchXK]
    dsimp only [Δx', wVec, eVec]
    rw [vecGet_add,
      vecGet_mulVec_tri_blkDiag _ _ kT.castSucc hk1 (fun j hj ↦ hΦxw kT.castSucc j hj),
      vecGet_mulVec_tri_blkDiag _ _ kT.castSucc hkT (fun j hj ↦ hΦxe kT.castSucc j (by omega))]
    rfl
  · rw [← hMatchUK]
    dsimp only [Δu', wVec, eVec]
    rw [vecGet_add,
      vecGet_mulVec_tri_blkDiag _ _ kT (by omega) (fun j hj ↦ hΦuw kT j hj),
      vecGet_mulVec_tri_blkDiag _ _ kT (by omega) (fun j hj ↦ hΦue kT j (by omega))]

/-- Nonlinear robust constraint and tube satisfaction (`prop:robust_constraint_nonlinear`,
`eq:nonlin_constraint_tight`--`eq:nonlin_constraint_tight_tau`, L666--693, L1273--1324): under
calibrated noise, linearization and perception error overbounds, causal SLP feasibility, and the
nonlinear tightened tube/safety inequalities, any closed-loop nonlinear trajectory remains inside
the tube `τ` and satisfies the polytopic safe set `S` at every step $k = 0, \dots, T - 1$. -/
theorem robust_constraint_nonlinear
    {T : ℕ} {nx nu ny nc : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (sys : LTVSystemData T nx nu ny)
    (S : PolytopicSafeSet nx nu nc) (Φ : SLSResponse T nx nu ny)
    (Ξ : Matrix nx nx ℝ) (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ)
    (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ)
    (hC : ∀ k : Fin T, sys.C k = nl.Cr)
    (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ)
    (hNom : IsNominalTrajectory nl z v)
    (hLin : LinearizationErrorBound nl sys.A sys.B σ z v τ)
    (hPerc : PerceptionErrorBound nl Υ z τ)
    (hSafe : nonlinearTightenedSafeSatisfied S Φ Ξ σ Υ z v τ)
    (hTube : nonlinearTightenedTubeSatisfied Φ Ξ σ Υ z v τ)
    {w0 : nx → ℝ} {w : Fin T → nx → ℝ} {e : Fin T → ny → ℝ}
    (hNoise : CalibratedNoise T nx ny w0 w e)
    {x : Fin (T + 1) → nx → ℝ} {u : Fin T → nu → ℝ} {y : Fin T → ny → ℝ}
    (hTraj : IsNonlinearClosedLoopTrajectory nl Φ Ξ z v w0 w e x u y) :
    ∀ k : Fin T,
      linfNormLe (x k.castSucc - z k.castSucc) (τ k) ∧
      linfNormLe (u k - v k) (τ k) ∧
      inSafeSet S (x k.castSucc) (u k) := by
  rcases hNoise with ⟨hw0, hw, he⟩
  rcases hTraj with ⟨hx0, hyEq, huEq, hxSucc⟩
  have hStep : ∀ k : ℕ, (hk : k < T) →
      linfNormLe (x ⟨k, Nat.lt_succ_of_lt hk⟩ - z ⟨k, Nat.lt_succ_of_lt hk⟩) (τ ⟨k, hk⟩) ∧
      linfNormLe (u ⟨k, hk⟩ - v ⟨k, hk⟩) (τ ⟨k, hk⟩) ∧
      inSafeSet S (x ⟨k, Nat.lt_succ_of_lt hk⟩) (u ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let kT : Fin T := ⟨k, hk⟩
      let sigmaBlk : Fin (T + 1) → Matrix nx nx ℝ :=
        Fin.cases Ξ (fun m ↦ σ (τ m) (z m.castSucc) (v m) • 1)
      let upsBlk : Fin T → Matrix ny ny ℝ := fun m ↦ Υ (z m.castSucc) (τ m)
      obtain ⟨wHat, eHat, hwHat, heHat, hExpX, hExpU⟩ :=
        nonlinear_causal_step_repr nl sys Φ Ξ σ Υ z v τ hC hCausal hSLP hNom hLin hPerc
          hw0 hw he hx0 hyEq huEq hxSucc k hk (fun m hm hTm ↦ ⟨(ih m hm hTm).1, (ih m hm hTm).2.1⟩)
      have hSigmaEq : ∀ j : Fin (kT.1 + 1), sigmaBlk ⟨j.1, by omega⟩ =
          (if hj0 : j.1 = 0 then Ξ
            else σ (τ ⟨j.1 - 1, by omega⟩) (z ⟨j.1 - 1, by omega⟩)
              (v ⟨j.1 - 1, by omega⟩) • 1) := by
        intro j
        by_cases hj0 : j.1 = 0
        · have h0 : (⟨j.1, by omega⟩ : Fin (T + 1)) = 0 := Fin.ext hj0
          rw [h0]
          simp only [hj0, ↓reduceDIte]
          rfl
        · simp only [hj0, ↓reduceDIte]
          have hs : (⟨j.1, by omega⟩ : Fin (T + 1)) = Fin.succ ⟨j.1 - 1, by omega⟩ :=
            Fin.ext (by change j.1 = j.1 - 1 + 1; omega)
          rw [hs]; simp only [sigmaBlk, Fin.cases_succ]; rfl
      have hDx : linfNormLe (x kT.castSucc - z kT.castSucc) (τ kT) := by
        intro a₀
        rw [hExpX]
        simp only [Pi.add_apply, Finset.sum_apply, Fin.castSucc_mk]
        have hB := abs_sum_two_blk_le
          (fun j : Fin (kT.1 + 1) ↦ blkGet Φ.Φxw kT.castSucc ⟨j.1, by omega⟩)
          (fun j : Fin (kT.1 + 1) ↦ sigmaBlk ⟨j.1, by omega⟩) wHat
          (fun j : Fin (kT.1 + 1) ↦ blkGet Φ.Φxe kT.castSucc ⟨j.1, by omega⟩)
          (fun j : Fin (kT.1 + 1) ↦ Υ (z ⟨j.1, by omega⟩) (τ ⟨j.1, by omega⟩)) eHat hwHat heHat a₀
        have hTubeA := hTube (Sum.inl a₀) kT
        dsimp only [Sum.elim] at hTubeA
        simp only [← hSigmaEq] at hTubeA
        dsimp only [sigmaBlk] at hB hTubeA
        exact hB.trans hTubeA
      have hDu : linfNormLe (u kT - v kT) (τ kT) := by
        intro b₀
        rw [hExpU]
        simp only [Pi.add_apply, Finset.sum_apply, Fin.castSucc_mk]
        have hB := abs_sum_two_blk_le
          (fun j : Fin (kT.1 + 1) ↦ blkGet Φ.Φuw kT ⟨j.1, by omega⟩)
          (fun j : Fin (kT.1 + 1) ↦ sigmaBlk ⟨j.1, by omega⟩) wHat
          (fun j : Fin (kT.1 + 1) ↦ blkGet Φ.Φue kT ⟨j.1, by omega⟩)
          (fun j : Fin (kT.1 + 1) ↦ Υ (z ⟨j.1, by omega⟩) (τ ⟨j.1, by omega⟩)) eHat hwHat heHat b₀
        have hTubeB := hTube (Sum.inr b₀) kT
        dsimp only [Sum.elim] at hTubeB
        simp only [← hSigmaEq] at hTubeB
        dsimp only [sigmaBlk] at hB hTubeB
        exact hB.trans hTubeB
      have hSafeK : inSafeSet S (x kT.castSucc) (u kT) := by
        rw [inSafeSet_def]
        intro i
        rw [show x kT.castSucc = z kT.castSucc + (x kT.castSucc - z kT.castSucc) from
          (add_sub_cancel _ _).symm,
          show u kT = v kT + (u kT - v kT) from (add_sub_cancel _ _).symm]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have hDist := dot_sum_two_blk_eq (S.cx i) (S.cu i)
          (fun j : Fin (kT.1 + 1) ↦ blkGet Φ.Φxw kT.castSucc ⟨j.1, by omega⟩)
          (fun j : Fin (kT.1 + 1) ↦ blkGet Φ.Φuw kT ⟨j.1, by omega⟩)
          (fun j : Fin (kT.1 + 1) ↦ sigmaBlk ⟨j.1, by omega⟩) wHat
          (fun j : Fin (kT.1 + 1) ↦ blkGet Φ.Φxe kT.castSucc ⟨j.1, by omega⟩)
          (fun j : Fin (kT.1 + 1) ↦ blkGet Φ.Φue kT ⟨j.1, by omega⟩)
          (fun j : Fin (kT.1 + 1) ↦ upsBlk ⟨j.1, by omega⟩) eHat
        rw [← hExpX, ← hExpU] at hDist
        have hBound :
            (∑ a, S.cx i a * (x kT.castSucc - z kT.castSucc) a) +
              (∑ a, S.cu i a * (u kT - v kT) a) ≤
            ∑ j : Fin (kT.1 + 1),
              (rowL1Norm ((S.cx i ᵥ* blkGet Φ.Φxw kT.castSucc ⟨j.1, by omega⟩ +
                S.cu i ᵥ* blkGet Φ.Φuw kT ⟨j.1, by omega⟩) ᵥ* sigmaBlk ⟨j.1, by omega⟩) +
              rowL1Norm ((S.cx i ᵥ* blkGet Φ.Φxe kT.castSucc ⟨j.1, by omega⟩ +
                S.cu i ᵥ* blkGet Φ.Φue kT ⟨j.1, by omega⟩) ᵥ* upsBlk ⟨j.1, by omega⟩)) := by
          rw [hDist, Finset.sum_add_distrib]
          exact add_le_add
            (Finset.sum_le_sum fun j _ ↦ dotProduct_le_rowL1Norm_of_mem_unitLinfBall _ _ (hwHat j))
            (Finset.sum_le_sum fun j _ ↦ dotProduct_le_rowL1Norm_of_mem_unitLinfBall _ _ (heHat j))
        dsimp only [upsBlk] at hBound
        simp only [Fin.castSucc_mk] at hBound
        have hSafeI := hSafe i kT
        simp only [← hSigmaEq] at hSafeI
        linarith
      exact ⟨hDx, hDu, hSafeK⟩
  exact fun k ↦ hStep k.1 k.2

/-- Literal linearization remainder bound of Assumption 3 (`ass:lin_error`,
`eq:dyn_remainder_bound`, L584–597), which bounds only the deterministic remainder
$|f(z_k + \Delta x, v_k + \Delta u) - f(z_k, v_k) - A_k \Delta x - B_k \Delta u| \le
\sigma(\tau_k, z_k, v_k)$ without including the process disturbance term $E(x_k) w_k$. -/
def LiteralLinearizationRemainderBound {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu]
    (nl : NonlinearControlSystem nx nu ny)
    (A : Fin T → Matrix nx nx ℝ) (B : Fin T → Matrix nx nu ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ) : Prop :=
  ∀ (k : Fin T) (Δx : nx → ℝ) (Δu : nu → ℝ),
    linfNormLe Δx (τ k) → linfNormLe Δu (τ k) →
    linfNormLe
      (nl.f (z k.castSucc + Δx) (v k + Δu) - nl.f (z k.castSucc) (v k) -
        A k *ᵥ Δx - B k *ᵥ Δu)
      (σ (τ k) (z k.castSucc) (v k))

/-- Counterexample to the literal statement of Proposition 3 (`prop:robust_constraint_nonlinear`,
L666–693) under the literal deterministic remainder bound of Assumption 3 (`ass:lin_error`,
`eq:dyn_remainder_bound`, L584–597): there exist a well-posed `T = 2` nonlinear system `nl`
(with smooth linear dynamics $f(x,u) = x + u$, $E(x) = I$, $C^r = I$, $F^r(x) = \frac{1}{4} I$),
exact linearized LTV model `sys` ($A_k = B_k = C_k = E_k = I$, $\Xi = F_k = \frac{1}{4} I$, with
$\Xi \Xi^\top \succ 0$ and $F_k F_k^\top \succ 0$), polytopic safe set `S`, causal SLP-feasible
response `Φ`, positive tube radii `τ > 0`, and scalings `(σ, Υ)` satisfying all literal hypotheses
together with calibrated noise `(w0, w, e)` whose closed-loop trajectory `(x, u, y)` violates both
the tube `τ 1` and the safe set `S` at step `k = 1` (because $\Sigma_j = \sigma(\tau_j, z_j, v_j) I$
omits $E(x_k) w_k$). See `README.md#formalization-notes` and `LinearizationErrorBound`. -/
theorem prop_robust_constraint_nonlinear_literal_lin_error_fails :
    ∃ (nl : NonlinearControlSystem (Fin 2) (Fin 2) (Fin 2))
      (sys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2))
      (S : PolytopicSafeSet (Fin 2) (Fin 2) Unit)
      (Φ : SLSResponse 2 (Fin 2) (Fin 2) (Fin 2))
      (Ξ : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (Υ : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (z : Fin 3 → Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℝ) (τ : Fin 2 → ℝ)
      (w0 : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ) (e : Fin 2 → Fin 2 → ℝ)
      (x : Fin 3 → Fin 2 → ℝ) (u : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → Fin 2 → ℝ),
      ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nl.f p.1 p.2) ∧
      (∀ k : Fin 2, HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nl.f p.1 p.2)
        ((Matrix.toLin' (sys.A k)).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
          (Matrix.toLin' (sys.B k)).toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
        (z k.castSucc, v k)) ∧
      (∀ k : Fin 2, sys.C k = nl.Cr) ∧
      (∀ k : Fin 2, sys.E k = nl.E (z k.castSucc)) ∧
      (∀ k : Fin 2, sys.F k = Υ (z k.castSucc) (τ k)) ∧
      sys.Ξ = Ξ ∧ (sys.Ξ * sys.Ξᵀ).PosDef ∧
      (∀ k : Fin 2, (sys.F k * (sys.F k)ᵀ).PosDef) ∧
      (∀ k : Fin 2, 0 < τ k) ∧
      IsCausalSLSResponse Φ ∧ SatisfiesSLPConstraints sys Φ ∧
      IsNominalTrajectory nl z v ∧
      LiteralLinearizationRemainderBound nl sys.A sys.B σ z v τ ∧
      PerceptionErrorBound nl Υ z τ ∧
      nonlinearTightenedSafeSatisfied S Φ Ξ σ Υ z v τ ∧
      nonlinearTightenedTubeSatisfied Φ Ξ σ Υ z v τ ∧
      CalibratedNoise 2 (Fin 2) (Fin 2) w0 w e ∧
      IsNonlinearClosedLoopTrajectory nl Φ Ξ z v w0 w e x u y ∧
      ¬ linfNormLe (x (1 : Fin 2).castSucc - z (1 : Fin 2).castSucc) (τ 1) ∧
      ¬ inSafeSet S (x (1 : Fin 2).castSucc) (u 1) := by
  let Ξ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let nl : NonlinearControlSystem (Fin 2) (Fin 2) (Fin 2) :=
    { f := fun x u ↦ x + u
      E := fun _ ↦ 1
      Cr := 1
      Fr := fun _ ↦ Ξ }
  let sys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2) :=
    { A := fun _ ↦ 1
      B := fun _ ↦ 1
      C := fun _ ↦ 1
      Ξ := Ξ
      E := fun _ ↦ 1
      F := fun _ ↦ Ξ }
  let S : PolytopicSafeSet (Fin 2) (Fin 2) Unit :=
    { cx := fun _ i ↦ if i = 0 then 1 else 0
      cu := fun _ _ ↦ 0
      b := fun _ ↦ -(1 / 2) }
  let Φxw : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
    blkOf fun k j : Fin 3 ↦ if j.1 ≤ k.1 then 1 else 0
  let Φ : SLSResponse 2 (Fin 2) (Fin 2) (Fin 2) :=
    { Φxw := Φxw, Φxe := 0, Φuw := 0, Φue := 0 }
  let σ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ _ _ ↦ 0
  let Υ : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ Ξ
  let z : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 0
  let v : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let τ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let w0 : Fin 2 → ℝ := 0
  let w : Fin 2 → Fin 2 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
  let e : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let x : Fin 3 → Fin 2 → ℝ := fun k _ ↦ if k = 0 then 0 else 1
  let u : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let y : Fin 2 → Fin 2 → ℝ := fun k _ ↦ if k = 0 then 0 else 1
  have hSmooth : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nl.f p.1 p.2) :=
    contDiff_fst.add contDiff_snd
  have hJac : ∀ k : Fin 2, HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nl.f p.1 p.2)
      ((Matrix.toLin' (sys.A k)).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
        (Matrix.toLin' (sys.B k)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
      (z k.castSucc, v k) := fun k ↦ by
    have hL : (Matrix.toLin' (sys.A k)).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
        (Matrix.toLin' (sys.B k)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) =
        ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) +
          ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) := by
      ext q <;> simp [sys, Matrix.toLin'_one]
    rw [hL]
    exact hasFDerivAt_fst.add hasFDerivAt_snd
  have hΞ_pos : (Ξ * Ξᵀ).PosDef := by
    have hmul : Ξ * Ξᵀ = (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [Ξ]
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.mul_one]
      norm_num
    rw [hmul]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun q hq ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    · have hne : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hq (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      rcases hne with h0 | h1
      · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (q 1)]
      · nlinarith [mul_self_nonneg (q 0), mul_self_pos.mpr h1]
  have hCausal : IsCausalSLSResponse Φ := by
    refine ⟨fun k j hkj ↦ ?_, fun k j _ ↦ blkGet_zero k j,
      fun k j _ ↦ blkGet_zero k j, fun k j _ ↦ blkGet_zero k j⟩
    dsimp only [Φ, Φxw]
    rw [blkGet_blkOf, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hLeftInv : stateTransitionOp sys * Φxw = 1 := by
    refine blkMatrix_ext fun k j ↦ ?_
    rw [blkGet_mul, blkGet_one, Fin.sum_univ_three]
    dsimp only [Φxw]
    fin_cases k <;> fin_cases j <;>
      simp [blkGet_stateTransitionOp, blkGet_blkOf, sys, sub_self]
  have hRightInv : Φxw * stateTransitionOp sys = 1 := by
    refine blkMatrix_ext fun k j ↦ ?_
    rw [blkGet_mul, blkGet_one, Fin.sum_univ_three]
    dsimp only [Φxw]
    fin_cases k <;> fin_cases j <;>
      simp [blkGet_stateTransitionOp, blkGet_blkOf, sys, sub_self]
  have hSLP : SatisfiesSLPConstraints sys Φ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Φ]; rw [hLeftInv, Matrix.mul_zero, sub_zero]
    · dsimp only [Φ]; simp
    · dsimp only [Φ]; rw [hRightInv, Matrix.zero_mul, sub_zero]
    · dsimp only [Φ]; simp
  have hTube : nonlinearTightenedTubeSatisfied Φ Ξ σ Υ z v τ := by
    intro l k
    have hTerm : ∀ j : Fin (k.1 + 1),
        rowL1Norm ((Sum.elim (fun a₀ ↦ (blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩) a₀)
              (fun b₀ ↦ (blkGet Φ.Φuw k ⟨j.1, by omega⟩) b₀) l) ᵥ*
            (if hj0 : j.1 = 0 then Ξ
              else σ (τ ⟨j.1 - 1, by omega⟩) (z ⟨j.1 - 1, by omega⟩)
                (v ⟨j.1 - 1, by omega⟩) • 1)) +
        rowL1Norm ((Sum.elim (fun a₀ ↦ (blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩) a₀)
              (fun b₀ ↦ (blkGet Φ.Φue k ⟨j.1, by omega⟩) b₀) l) ᵥ*
            Υ (z ⟨j.1, by omega⟩) (τ ⟨j.1, by omega⟩)) ≤
        if j.1 = 0 then (1 / 4 : ℝ) else 0 := by
      intro j
      have he0 : rowL1Norm ((Sum.elim (fun a₀ ↦ (blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩) a₀)
              (fun b₀ ↦ (blkGet Φ.Φue k ⟨j.1, by omega⟩) b₀) l) ᵥ*
            Υ (z ⟨j.1, by omega⟩) (τ ⟨j.1, by omega⟩)) = 0 := by
        rcases l with a₀ | b₀ <;>
          simp [Φ, blkGet_zero, rowL1Norm_def, Matrix.vecMul, dotProduct]
      rw [he0, add_zero]
      by_cases hj0 : j.1 = 0
      · rw [dite_eq_left_iff.mpr (fun h ↦ absurd hj0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h)]
        rcases l with a₀ | b₀
        · dsimp only [Sum.elim, Φ, Φxw, Ξ]
          rw [blkGet_blkOf, ite_eq_left_iff.mpr (fun h ↦ absurd (by
            rw [Fin.val_castSucc]; omega : j.1 ≤ k.castSucc.1) h)]
          have hvec : (1 : Matrix (Fin 2) (Fin 2) ℝ) a₀ ᵥ* ((1 / 4 : ℝ) • 1) =
              fun b ↦ if a₀ = b then (1 / 4 : ℝ) else 0 := by
            ext b; fin_cases a₀ <;> fin_cases b <;>
              simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
          rw [hvec, rowL1Norm_def]
          fin_cases a₀ <;> simp [Fin.sum_univ_two]
        · simp [Φ, Ξ, blkGet_zero, rowL1Norm_def, Matrix.vecMul, dotProduct]
      · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
        simp only [σ, zero_smul, Matrix.vecMul_zero, rowL1Norm_def, Pi.zero_apply, abs_zero,
          Finset.sum_const_zero, le_refl]
    calc
      ∑ j : Fin (k.1 + 1), _ ≤ ∑ j : Fin (k.1 + 1), (if j.1 = 0 then (1 / 4 : ℝ) else 0) :=
        Finset.sum_le_sum fun j _ ↦ hTerm j
      _ ≤ τ k := by
        fin_cases k <;> (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, τ]; norm_num)
  have hSafe : nonlinearTightenedSafeSatisfied S Φ Ξ σ Υ z v τ := by
    intro () k
    have hTerm : ∀ j : Fin (k.1 + 1),
        rowL1Norm ((S.cx () ᵥ* blkGet Φ.Φxw k.castSucc ⟨j.1, by omega⟩ +
            S.cu () ᵥ* blkGet Φ.Φuw k ⟨j.1, by omega⟩) ᵥ*
          (if hj0 : j.1 = 0 then Ξ
            else σ (τ ⟨j.1 - 1, by omega⟩) (z ⟨j.1 - 1, by omega⟩)
              (v ⟨j.1 - 1, by omega⟩) • 1)) +
        rowL1Norm ((S.cx () ᵥ* blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩ +
            S.cu () ᵥ* blkGet Φ.Φue k ⟨j.1, by omega⟩) ᵥ*
          Υ (z ⟨j.1, by omega⟩) (τ ⟨j.1, by omega⟩)) ≤
        if j.1 = 0 then (1 / 4 : ℝ) else 0 := by
      intro j
      have he0 : rowL1Norm ((S.cx () ᵥ* blkGet Φ.Φxe k.castSucc ⟨j.1, by omega⟩ +
            S.cu () ᵥ* blkGet Φ.Φue k ⟨j.1, by omega⟩) ᵥ*
          Υ (z ⟨j.1, by omega⟩) (τ ⟨j.1, by omega⟩)) = 0 := by
        simp [Φ, rowL1Norm_def]
      rw [he0, add_zero]
      by_cases hj0 : j.1 = 0
      · rw [dite_eq_left_iff.mpr (fun h ↦ absurd hj0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h)]
        dsimp only [Φ, Φxw, S, Ξ]
        rw [blkGet_blkOf, ite_eq_left_iff.mpr (fun h ↦ absurd (by
          rw [Fin.val_castSucc]; omega : j.1 ≤ k.castSucc.1) h)]
        simp [rowL1Norm_def, Matrix.vecMul, dotProduct]
      · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
        simp only [σ, zero_smul, Matrix.vecMul_zero, rowL1Norm_def, Pi.zero_apply, abs_zero,
          Finset.sum_const_zero, le_refl]
    have hsum := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hTerm j).trans_eq
      (show (∑ j : Fin (k.1 + 1), if j.1 = 0 then (1 / 4 : ℝ) else 0) = 1 / 4 by
        fin_cases k <;> (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num))
    simp only [z, v, mul_zero, Finset.sum_const_zero, add_zero, S]
    linarith
  have hTraj : IsNonlinearClosedLoopTrajectory nl Φ Ξ z v w0 w e x u y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show w0 = 0 from rfl, Matrix.mulVec_zero]; ext i; simp [x, z]
    · intro k; ext i; fin_cases k <;> fin_cases i <;>
        simp [y, nl, x, e, Matrix.mulVec, dotProduct]
    · intro k; ext i
      have hK0 : recoverControllerGain Φ = 0 := by
        rw [recoverControllerGain_def]; dsimp only [Φ]; simp
      simp [u, v, hK0]
    · intro k; ext i; fin_cases k <;> fin_cases i <;> simp [x, nl, u, w]
  refine ⟨nl, sys, S, Φ, Ξ, σ, Υ, z, v, τ, w0, w, e, x, u, y,
    hSmooth, hJac, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, hΞ_pos, fun _ ↦ hΞ_pos,
    fun _ ↦ by dsimp [τ]; norm_num, hCausal, hSLP, fun _ ↦ funext fun _ ↦ by simp [nl, z, v],
    ?_, ?_, hSafe, hTube, ?_, hTraj, ?_, ?_⟩
  · intro k Δx Δu _ _ a
    simp [nl, sys, z, v, σ]
  · intro k Δx _ e' _ _ he'
    exact ⟨e', he', rfl⟩
  · refine ⟨fun _ ↦ by simp [w0], fun k a ↦ ?_, fun _ _ ↦ by simp [e]⟩
    fin_cases k <;> simp [w]
  · intro h
    have h0 := h 0
    simp [x, z, τ] at h0
    norm_num at h0
  · rw [inSafeSet_def]
    intro h
    have h0 := h ()
    simp [S, x, u] at h0
    norm_num at h0

end NonlinearRobustConstraints

end

end Papers.arxiv_2604_24894
