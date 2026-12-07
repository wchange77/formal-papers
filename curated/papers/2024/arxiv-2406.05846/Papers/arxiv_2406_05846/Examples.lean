module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling
   Liang, Heng Yang, "Fast and Certifiable Trajectory Optimization", arXiv:2406.05846,
   https://arxiv.org/abs/2406.05846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05846.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Polynomial Trajectory Optimization and Paper Examples

Formalizes the polynomial trajectory optimization reduction and running examples of Shucheng Kang,
Xiaoyang Xu, Jay Sarva, Ling Liang, and Heng Yang, *Fast and Certifiable Trajectory Optimization*
(`arXiv:2406.05846`):

1. **General Polynomial Trajectory Optimization** (`eq:intro:trajopt`,
   `sections/introduction.tex:8-22`, `sections/pop-sdp-conversion.tex:73`): `PolyTrajOpt`,
   interleaved packing `packTraj` / `unpackState` / `unpackCtrl`, trajectory cliques `trajCliques`
   satisfying `HasChainSparsity`, and `PolyTrajOpt.toChainSparsePOP`.
2. **Example 1: 1-D Nonlinear System** (`example:strom:popsdp:momentrelax-example`,
   `eq:strom:popsdp:momentrelax-example-trajopt`, `eq:toy-as-sparse-pop`,
   `sections/pop-sdp-conversion.tex:10-66` and Section 1.3): `toyCliques`, `toyTrajPOP`,
   feasibility/objective equivalence, non-vacuity witness `u_k = 0, x_k = 2(1 - dt)^k`, and
   Section 1.3 identities on `M_2`, `L_{2,1}`, dynamics equality, and `M_2 / M_3` consensus.
3. **Example 2: Riesz Functional** (`sections/pop-sdp-conversion.tex:92-131`): explicit
   verification of all 6 entries of `ℓ_φ((z_2 - z_3) · [z(I_1)]_2)` and all 16 entries of
   `ℓ_φ([z]_1 [z]_1ᵀ)` for `d = 3`, `I_1 = {2, 3}` (0-indexed `{1, 2}`).
-/

public section

namespace Papers.arxiv_2406_05846

open MvPolynomial Optimization.SumOfSquares PaperLib.Optimization.SparseMoments
open scoped Matrix BigOperators

/-! ### 1. General Polynomial Trajectory Optimization as a Chain-Sparse POP -/

/-- General polynomial trajectory optimization problem (`eq:intro:trajopt`) over `N` steps with
state dimension `d_x` and control dimension `d_u`. Dynamics, inequality constraints, and equality
constraints at step `k` are polynomials in `(x_k, u_k, x_{k+1})` (1-indexed
`(x_{k-1}, u_{k-1}, x_k)`). -/
structure PolyTrajOpt (d_x d_u N : ℕ) where
  /-- Initial state `x_init ∈ ℝ^{d_x}`. -/
  xInit : Fin d_x → ℝ
  /-- Instantaneous stage losses `l_k(x_k, u_k)` for `k = 0, …, N - 1`. -/
  instLoss : Fin N → MvPolynomial (Fin d_x ⊕ Fin d_u) ℝ
  /-- Terminal loss `l_N(x_N)`. -/
  termLoss : MvPolynomial (Fin d_x) ℝ
  /-- Number of dynamics equations `F_k(x_k, u_k, x_{k+1}) = 0` at step `k`. -/
  numDyn : Fin N → ℕ
  /-- Dynamics constraint polynomials `F_k(x_k, u_k, x_{k+1}) = 0`. -/
  dyn : ∀ k : Fin N, Fin (numDyn k) → MvPolynomial (Fin d_x ⊕ Fin d_u ⊕ Fin d_x) ℝ
  /-- Number of inequality constraints at step `k`. -/
  numIneq : Fin N → ℕ
  /-- Inequality constraint polynomials `g_{k,i}(x_k, u_k, x_{k+1}) ≥ 0`. -/
  ineqCon : ∀ k : Fin N, Fin (numIneq k) → MvPolynomial (Fin d_x ⊕ Fin d_u ⊕ Fin d_x) ℝ
  /-- Number of additional equality constraints at step `k`. -/
  numEq : Fin N → ℕ
  /-- Additional equality constraint polynomials `h_{k,j}(x_k, u_k, x_{k+1}) = 0`. -/
  eqCon : ∀ k : Fin N, Fin (numEq k) → MvPolynomial (Fin d_x ⊕ Fin d_u ⊕ Fin d_x) ℝ

/-- Local step vector `(x_k, u_k, x_{k+1})` as a map `Fin d_x ⊕ Fin d_u ⊕ Fin d_x → ℝ`. -/
def trajStepVec {d_x d_u N : ℕ} (x : Fin (N + 1) → Fin d_x → ℝ)
    (u : Fin N → Fin d_u → ℝ) (k : Fin N) : Fin d_x ⊕ Fin d_u ⊕ Fin d_x → ℝ :=
  Sum.elim (x k.castSucc) (Sum.elim (u k) (x k.succ))

/-- Definitional unfolding of `trajStepVec`. -/
theorem trajStepVec_def {d_x d_u N : ℕ} (x : Fin (N + 1) → Fin d_x → ℝ)
    (u : Fin N → Fin d_u → ℝ) (k : Fin N) :
    trajStepVec x u k = Sum.elim (x k.castSucc) (Sum.elim (u k) (x k.succ)) := by
  rfl

/-- Feasibility of a state-control trajectory `(x, u)` for `PolyTrajOpt` (`eq:intro:trajopt`). -/
def PolyTrajOpt.IsFeasible {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (x : Fin (N + 1) → Fin d_x → ℝ) (u : Fin N → Fin d_u → ℝ) : Prop :=
  x 0 = T.xInit ∧
    (∀ (k : Fin N) (j : Fin (T.numDyn k)),
        MvPolynomial.eval (trajStepVec x u k) (T.dyn k j) = 0) ∧
    (∀ (k : Fin N) (i : Fin (T.numIneq k)),
        0 ≤ MvPolynomial.eval (trajStepVec x u k) (T.ineqCon k i)) ∧
    (∀ (k : Fin N) (j : Fin (T.numEq k)),
        MvPolynomial.eval (trajStepVec x u k) (T.eqCon k j) = 0)

@[simp]
theorem PolyTrajOpt.isFeasible_iff {d_x d_u N : ℕ} {T : PolyTrajOpt d_x d_u N}
    {x : Fin (N + 1) → Fin d_x → ℝ} {u : Fin N → Fin d_u → ℝ} :
    T.IsFeasible x u ↔
      x 0 = T.xInit ∧
        (∀ (k : Fin N) (j : Fin (T.numDyn k)),
            MvPolynomial.eval (trajStepVec x u k) (T.dyn k j) = 0) ∧
        (∀ (k : Fin N) (i : Fin (T.numIneq k)),
            0 ≤ MvPolynomial.eval (trajStepVec x u k) (T.ineqCon k i)) ∧
        (∀ (k : Fin N) (j : Fin (T.numEq k)),
            MvPolynomial.eval (trajStepVec x u k) (T.eqCon k j) = 0) := by
  rfl

/-- Objective value `l_N(x_N) + ∑_{k=0}^{N-1} l_k(x_k, u_k)` of a trajectory `(x, u)`
(`eq:intro:trajopt-generalform`). -/
noncomputable def PolyTrajOpt.objective {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (x : Fin (N + 1) → Fin d_x → ℝ) (u : Fin N → Fin d_u → ℝ) : ℝ :=
  MvPolynomial.eval (x (Fin.last N)) T.termLoss +
    ∑ k : Fin N, MvPolynomial.eval (Sum.elim (x k.castSucc) (u k)) (T.instLoss k)

/-- Definitional unfolding of `PolyTrajOpt.objective`. -/
theorem PolyTrajOpt.objective_def {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (x : Fin (N + 1) → Fin d_x → ℝ) (u : Fin N → Fin d_u → ℝ) :
    T.objective x u =
      MvPolynomial.eval (x (Fin.last N)) T.termLoss +
        ∑ k : Fin N, MvPolynomial.eval (Sum.elim (x k.castSucc) (u k)) (T.instLoss k) := by
  rfl

/-- Global coordinate index of state `(k, i)` in `z = [x_0; u_0; …; u_{N-1}; x_N]`. -/
def trajStateIdx (d_x d_u N : ℕ) (k : Fin (N + 1)) (i : Fin d_x) :
    Fin ((N + 1) * d_x + N * d_u) :=
  ⟨k.1 * (d_x + d_u) + i.1, by
    have hmul := Nat.mul_le_mul_right (d_x + d_u) (Nat.lt_succ_iff.1 k.2)
    nlinarith [i.2]⟩

/-- Global coordinate index of control `(k, j)` in `z = [x_0; u_0; …; u_{N-1}; x_N]`. -/
def trajCtrlIdx (d_x d_u N : ℕ) (k : Fin N) (j : Fin d_u) :
    Fin ((N + 1) * d_x + N * d_u) :=
  ⟨k.1 * (d_x + d_u) + d_x + j.1, by
    have hmul := Nat.mul_le_mul_right (d_x + d_u) k.2
    nlinarith [j.2]⟩

/-- Pack a state-control trajectory `(x, u)` into `z = [x_0; u_0; …; u_{N-1}; x_N]`. -/
def packTraj {d_x d_u N : ℕ} (x : Fin (N + 1) → Fin d_x → ℝ) (u : Fin N → Fin d_u → ℝ)
    (m : Fin ((N + 1) * d_x + N * d_u)) : ℝ :=
  if h0 : d_x + d_u = 0 then 0
  else if hr : m.1 % (d_x + d_u) < d_x then
    x ⟨m.1 / (d_x + d_u), Nat.div_lt_of_lt_mul (by nlinarith [m.2])⟩ ⟨m.1 % (d_x + d_u), hr⟩
  else
    u ⟨m.1 / (d_x + d_u), by
      by_contra hge; push Not at hge
      have hmul := Nat.mul_le_mul_right (d_x + d_u) hge
      have hdiv := Nat.div_add_mod m.1 (d_x + d_u)
      have hge2 : d_x ≤ m.1 % (d_x + d_u) := Nat.le_of_not_lt hr
      nlinarith [m.2]⟩
      ⟨m.1 % (d_x + d_u) - d_x, by have := Nat.mod_lt m.1 (Nat.pos_of_ne_zero h0); omega⟩

/-- Extract the state trajectory `{x_k}_{k=0}^N` from a packed global vector `z`. -/
def unpackState {d_x d_u N : ℕ} (z : Fin ((N + 1) * d_x + N * d_u) → ℝ)
    (k : Fin (N + 1)) (i : Fin d_x) : ℝ := z (trajStateIdx d_x d_u N k i)

/-- Extract the control trajectory `{u_k}_{k=0}^{N-1}` from a packed global vector `z`. -/
def unpackCtrl {d_x d_u N : ℕ} (z : Fin ((N + 1) * d_x + N * d_u) → ℝ)
    (k : Fin N) (j : Fin d_u) : ℝ := z (trajCtrlIdx d_x d_u N k j)

@[simp]
theorem packTraj_trajStateIdx {d_x d_u N : ℕ} (x : Fin (N + 1) → Fin d_x → ℝ)
    (u : Fin N → Fin d_u → ℝ) (k : Fin (N + 1)) (i : Fin d_x) :
    packTraj x u (trajStateIdx d_x d_u N k i) = x k i := by
  have hi2 := i.2; have hpos : 0 < d_x + d_u := by omega
  have hmod : (k.1 * (d_x + d_u) + i.1) % (d_x + d_u) = i.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (k.1 * (d_x + d_u) + i.1) / (d_x + d_u) = k.1 := by
    rw [mul_comm k.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
  dsimp only [packTraj, trajStateIdx]
  split_ifs with h0' hr
  · omega
  · congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  · exact absurd (by rw [hmod]; exact i.2) hr

@[simp]
theorem packTraj_trajCtrlIdx {d_x d_u N : ℕ} (x : Fin (N + 1) → Fin d_x → ℝ)
    (u : Fin N → Fin d_u → ℝ) (k : Fin N) (j : Fin d_u) :
    packTraj x u (trajCtrlIdx d_x d_u N k j) = u k j := by
  have hj2 := j.2; have hpos : 0 < d_x + d_u := by omega
  have hmod : (k.1 * (d_x + d_u) + d_x + j.1) % (d_x + d_u) = d_x + j.1 := by
    rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (k.1 * (d_x + d_u) + d_x + j.1) / (d_x + d_u) = k.1 := by
    rw [add_assoc, mul_comm k.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
  dsimp only [packTraj, trajCtrlIdx]
  split_ifs with h0' hr
  · omega
  · rw [hmod] at hr; omega
  · congr 1
    · exact Fin.ext hdiv
    · refine Fin.ext ?_; dsimp only; rw [hmod]; omega

@[simp]
theorem unpackState_packTraj {d_x d_u N : ℕ} (x : Fin (N + 1) → Fin d_x → ℝ)
    (u : Fin N → Fin d_u → ℝ) : unpackState (packTraj x u) = x := by
  ext k i; exact packTraj_trajStateIdx x u k i

@[simp]
theorem unpackCtrl_packTraj {d_x d_u N : ℕ} (x : Fin (N + 1) → Fin d_x → ℝ)
    (u : Fin N → Fin d_u → ℝ) : unpackCtrl (packTraj x u) = u := by
  ext k j; exact packTraj_trajCtrlIdx x u k j

@[simp]
theorem packTraj_unpack {d_x d_u N : ℕ} (z : Fin ((N + 1) * d_x + N * d_u) → ℝ) :
    packTraj (unpackState z) (unpackCtrl z) = z := by
  ext m
  have h0 : d_x + d_u ≠ 0 := by intro h; have hm := m.2; nlinarith
  dsimp only [packTraj]
  split_ifs with h0' hr
  · exact absurd h0' h0
  · dsimp only [unpackState, trajStateIdx]; congr 1; refine Fin.ext ?_
    change (m.1 / (d_x + d_u)) * (d_x + d_u) + m.1 % (d_x + d_u) = m.1
    rw [mul_comm]; exact Nat.div_add_mod m.1 (d_x + d_u)
  · dsimp only [unpackCtrl, trajCtrlIdx]; congr 1; refine Fin.ext ?_
    change (m.1 / (d_x + d_u)) * (d_x + d_u) + d_x + (m.1 % (d_x + d_u) - d_x) = m.1
    have hge : d_x ≤ m.1 % (d_x + d_u) := Nat.le_of_not_lt hr
    have hdm := Nat.div_add_mod m.1 (d_x + d_u)
    have hmul : (m.1 / (d_x + d_u)) * (d_x + d_u) = (d_x + d_u) * (m.1 / (d_x + d_u)) :=
      mul_comm _ _
    omega

/-- The `k`-th trajectory clique `I_k = {x_k, u_k, x_{k+1}}` (1-indexed `{x_{k-1}, u_{k-1}, x_k}`)
as a contiguous index interval in `Fin ((N + 1) * d_x + N * d_u)`. -/
def trajCliques (d_x d_u N : ℕ) (k : Fin N) : Finset (Fin ((N + 1) * d_x + N * d_u)) :=
  Finset.univ.filter fun m ↦ k.1 * (d_x + d_u) ≤ m.1 ∧ m.1 < (k.1 + 1) * (d_x + d_u) + d_x

/-- The trajectory cliques `trajCliques d_x d_u N` satisfy `HasChainSparsity` for every `N > 0`
(`sections/pop-sdp-conversion.tex:73`). -/
theorem hasChainSparsity_trajCliques {d_x d_u N : ℕ} (hN : 0 < N) :
    HasChainSparsity (trajCliques d_x d_u N) := by
  rw [hasChainSparsity_iff, isCliqueCover_iff, hasChainRunningIntersection_iff]
  refine ⟨?_, ?_⟩
  · ext m
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, trajCliques,
      Finset.mem_filter]
    have hpos : 0 < d_x + d_u := by by_contra h; have hm := m.2; nlinarith
    by_cases hq : m.1 / (d_x + d_u) < N
    · refine ⟨⟨m.1 / (d_x + d_u), hq⟩, ?_, ?_⟩
      · dsimp only; rw [mul_comm]; exact Nat.mul_div_le m.1 (d_x + d_u)
      · dsimp only; have := Nat.mod_lt m.1 hpos; have := Nat.div_add_mod m.1 (d_x + d_u); nlinarith
    · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
      · dsimp only
        have h1 := Nat.mul_le_mul_right (d_x + d_u) (show N - 1 ≤ m.1 / (d_x + d_u) by omega)
        have h2 : (m.1 / (d_x + d_u)) * (d_x + d_u) ≤ m.1 := by
          rw [mul_comm]; exact Nat.mul_div_le m.1 (d_x + d_u)
        omega
      · dsimp only; rw [Nat.sub_add_cancel hN]; nlinarith [m.2]
  · intro k hk; ext m
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_Iio, Finset.mem_filter,
      Finset.mem_univ, true_and, trajCliques]
    constructor
    · rintro ⟨⟨j, hj, _, hhi_j⟩, hlo_k, hhi_k⟩
      refine ⟨⟨?_, ?_⟩, hlo_k, hhi_k⟩
      · have hle := Nat.mul_le_mul_right (d_x + d_u) (Nat.sub_le k.1 1); omega
      · have hmul := Nat.mul_le_mul_right (d_x + d_u) (show j.1 + 1 ≤ k.1 - 1 + 1 by omega); omega
    · rintro ⟨⟨hlo, hhi⟩, hlo_k, hhi_k⟩
      exact ⟨⟨⟨k.1 - 1, by omega⟩, Fin.mk_lt_mk.2 (by omega), hlo, hhi⟩, hlo_k, hhi_k⟩

private def trajCliqueVarMap (d_x d_u N : ℕ) (k : Fin N) :
    Fin d_x ⊕ Fin d_u ⊕ Fin d_x → trajCliques d_x d_u N k
  | Sum.inl i => ⟨trajStateIdx d_x d_u N k.castSucc i, by
      simp only [trajCliques, Finset.mem_filter, Finset.mem_univ, true_and, trajStateIdx,
        Fin.val_castSucc]; exact ⟨by omega, by nlinarith [i.2]⟩⟩
  | Sum.inr (Sum.inl j) => ⟨trajCtrlIdx d_x d_u N k j, by
      simp only [trajCliques, Finset.mem_filter, Finset.mem_univ, true_and, trajCtrlIdx]
      exact ⟨by omega, by nlinarith [j.2]⟩⟩
  | Sum.inr (Sum.inr i) => ⟨trajStateIdx d_x d_u N k.succ i, by
      simp only [trajCliques, Finset.mem_filter, Finset.mem_univ, true_and, trajStateIdx,
        Fin.val_succ]; exact ⟨by nlinarith, by omega⟩⟩

private lemma eval_rename_trajCliqueVarMap {d_x d_u N : ℕ} (k : Fin N)
    (z : Fin ((N + 1) * d_x + N * d_u) → ℝ)
    (p : MvPolynomial (Fin d_x ⊕ Fin d_u ⊕ Fin d_x) ℝ) :
    MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
        (MvPolynomial.rename (trajCliqueVarMap d_x d_u N k) p) =
      MvPolynomial.eval (trajStepVec (unpackState z) (unpackCtrl z) k) p := by
  have hfun : globalProj (trajCliques d_x d_u N k) z ∘ trajCliqueVarMap d_x d_u N k =
      trajStepVec (unpackState z) (unpackCtrl z) k := by
    ext (i | j | i) <;>
      simp [globalProj_apply, trajCliqueVarMap, trajStepVec_def, unpackState, unpackCtrl]
  rw [MvPolynomial.eval_rename, hfun]

private lemma eval_rename_instLoss {d_x d_u N : ℕ} (k : Fin N)
    (z : Fin ((N + 1) * d_x + N * d_u) → ℝ) (p : MvPolynomial (Fin d_x ⊕ Fin d_u) ℝ) :
    MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
        (MvPolynomial.rename (trajCliqueVarMap d_x d_u N k ∘ Sum.map id Sum.inl) p) =
      MvPolynomial.eval (Sum.elim (unpackState z k.castSucc) (unpackCtrl z k)) p := by
  have hfun : globalProj (trajCliques d_x d_u N k) z ∘
      (trajCliqueVarMap d_x d_u N k ∘ Sum.map id Sum.inl) =
      Sum.elim (unpackState z k.castSucc) (unpackCtrl z k) := by
    ext (i | j) <;> simp [globalProj_apply, trajCliqueVarMap, unpackState, unpackCtrl]
  rw [MvPolynomial.eval_rename, hfun]

private lemma eval_rename_termLoss {d_x d_u N : ℕ} (k : Fin N)
    (z : Fin ((N + 1) * d_x + N * d_u) → ℝ) (p : MvPolynomial (Fin d_x) ℝ) :
    MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
        (MvPolynomial.rename (trajCliqueVarMap d_x d_u N k ∘ Sum.inr ∘ Sum.inr) p) =
      MvPolynomial.eval (unpackState z k.succ) p := by
  have hfun : globalProj (trajCliques d_x d_u N k) z ∘
      (trajCliqueVarMap d_x d_u N k ∘ Sum.inr ∘ Sum.inr) = unpackState z k.succ := by
    ext i; simp [globalProj_apply, trajCliqueVarMap, unpackState]
  rw [MvPolynomial.eval_rename, hfun]

private noncomputable def trajEqCon {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N) (k : Fin N)
    (j : Fin (T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0)) :
    MvPolynomial (trajCliques d_x d_u N k) ℝ :=
  if h1 : j.1 < T.numDyn k then
    MvPolynomial.rename (trajCliqueVarMap d_x d_u N k) (T.dyn k ⟨j.1, h1⟩)
  else if h2 : j.1 < T.numDyn k + T.numEq k then
    MvPolynomial.rename (trajCliqueVarMap d_x d_u N k) (T.eqCon k ⟨j.1 - T.numDyn k, by omega⟩)
  else
    let i : Fin d_x := ⟨j.1 - (T.numDyn k + T.numEq k), by
      have hj := j.2; split_ifs at hj with hk0 <;> omega⟩
    MvPolynomial.X (trajCliqueVarMap d_x d_u N k (Sum.inl i)) - MvPolynomial.C (T.xInit i)

/-- Convert a polynomial trajectory optimization problem `T : PolyTrajOpt d_x d_u N` (`N > 0`)
into a `ChainSparsePOP ((N + 1) * d_x + N * d_u) N` (`sections/pop-sdp-conversion.tex:73`). -/
noncomputable def PolyTrajOpt.toChainSparsePOP {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (hN : 0 < N) : ChainSparsePOP ((N + 1) * d_x + N * d_u) N where
  cliques := trajCliques d_x d_u N
  chain := hasChainSparsity_trajCliques hN
  obj k :=
    let inst := MvPolynomial.rename (trajCliqueVarMap d_x d_u N k ∘ Sum.map id Sum.inl)
      (T.instLoss k)
    if k.1 + 1 = N then
      inst + MvPolynomial.rename (trajCliqueVarMap d_x d_u N k ∘ Sum.inr ∘ Sum.inr) T.termLoss
    else inst
  numIneq := T.numIneq
  ineq k i := MvPolynomial.rename (trajCliqueVarMap d_x d_u N k) (T.ineqCon k i)
  numEq k := T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0
  eqCon k j := trajEqCon T k j

private lemma eval_trajEqCon_dyn {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (z : Fin ((N + 1) * d_x + N * d_u) → ℝ) (k : Fin N)
    (j : Fin (T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0)) (h1 : j.1 < T.numDyn k) :
    MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z) (trajEqCon T k j) =
      MvPolynomial.eval (trajStepVec (unpackState z) (unpackCtrl z) k) (T.dyn k ⟨j.1, h1⟩) := by
  simp only [trajEqCon, h1, ↓reduceDIte]
  exact eval_rename_trajCliqueVarMap k z (T.dyn k ⟨j.1, h1⟩)

private lemma eval_trajEqCon_eq {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (z : Fin ((N + 1) * d_x + N * d_u) → ℝ) (k : Fin N)
    (j : Fin (T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0)) (h1 : ¬ j.1 < T.numDyn k)
    (h2 : j.1 < T.numDyn k + T.numEq k) :
    MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z) (trajEqCon T k j) =
      MvPolynomial.eval (trajStepVec (unpackState z) (unpackCtrl z) k)
        (T.eqCon k ⟨j.1 - T.numDyn k, by omega⟩) := by
  simp only [trajEqCon, h1, h2, ↓reduceDIte]
  exact eval_rename_trajCliqueVarMap k z (T.eqCon k ⟨j.1 - T.numDyn k, by omega⟩)

private lemma eval_trajEqCon_init {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (z : Fin ((N + 1) * d_x + N * d_u) → ℝ) (k : Fin N)
    (j : Fin (T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0)) (h1 : ¬ j.1 < T.numDyn k)
    (h2 : ¬ j.1 < T.numDyn k + T.numEq k) (hi : j.1 - (T.numDyn k + T.numEq k) < d_x) :
    MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z) (trajEqCon T k j) =
      unpackState z k.castSucc ⟨j.1 - (T.numDyn k + T.numEq k), hi⟩ -
        T.xInit ⟨j.1 - (T.numDyn k + T.numEq k), hi⟩ := by
  simp only [trajEqCon, h1, h2, ↓reduceDIte, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    globalProj_apply]
  rfl

/-- Exact equivalence of feasible points between `T.toChainSparsePOP hN` and `T`. -/
theorem PolyTrajOpt.toChainSparsePOP_feasible_iff {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (hN : 0 < N) (z : Fin ((N + 1) * d_x + N * d_u) → ℝ) :
    (T.toChainSparsePOP hN).IsFeasible z ↔ T.IsFeasible (unpackState z) (unpackCtrl z) := by
  simp only [ChainSparsePOP.isFeasible_iff, PolyTrajOpt.isFeasible_iff]
  constructor
  · rintro ⟨hineq, heq⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      let k0 : Fin N := ⟨0, hN⟩
      let j0 : Fin (T.numDyn k0 + T.numEq k0 + if k0.1 = 0 then d_x else 0) :=
        ⟨T.numDyn k0 + T.numEq k0 + i.1, by simp [k0, i.2]⟩
      have h0 : MvPolynomial.eval (globalProj (trajCliques d_x d_u N k0) z)
          (trajEqCon T k0 j0) = 0 := heq k0 j0
      have hi : j0.1 - (T.numDyn k0 + T.numEq k0) < d_x := by dsimp [j0]; omega
      rw [eval_trajEqCon_init T z k0 j0 (by dsimp [j0]; omega)
        (by dsimp [j0]; omega) hi, sub_eq_zero,
        show k0.castSucc = (0 : Fin (N + 1)) from Fin.ext rfl,
        show (⟨j0.1 - (T.numDyn k0 + T.numEq k0), hi⟩ : Fin d_x) = i from
          Fin.ext (by dsimp [j0]; omega)] at h0
      exact h0
    · intro k j
      let j' : Fin (T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0) := ⟨j.1, by omega⟩
      have hj' : MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
          (trajEqCon T k j') = 0 := heq k j'
      rwa [eval_trajEqCon_dyn T z k j' j.2] at hj'
    · intro k i
      have hi : 0 ≤ MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
          (MvPolynomial.rename (trajCliqueVarMap d_x d_u N k) (T.ineqCon k i)) := hineq k i
      rwa [eval_rename_trajCliqueVarMap] at hi
    · intro k j
      let j' : Fin (T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0) :=
        ⟨T.numDyn k + j.1, by omega⟩
      have hj' : MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
          (trajEqCon T k j') = 0 := heq k j'
      rw [eval_trajEqCon_eq T z k j' (by dsimp [j']; omega) (by dsimp [j']; omega)] at hj'
      rwa [show (⟨j'.1 - T.numDyn k, by dsimp [j']; omega⟩ : Fin (T.numEq k)) = j from
        Fin.ext (by dsimp [j']; omega)] at hj'
  · rintro ⟨hinit, hdyn, hineq, heq⟩
    refine ⟨fun k i ↦ ?_, fun k j ↦ ?_⟩
    · change 0 ≤ MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
        (MvPolynomial.rename (trajCliqueVarMap d_x d_u N k) (T.ineqCon k ⟨i.1, i.2⟩))
      rw [eval_rename_trajCliqueVarMap]; exact hineq k ⟨i.1, i.2⟩
    · let j' : Fin (T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0) := ⟨j.1, j.2⟩
      change MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
        (trajEqCon T k j') = 0
      by_cases h1 : j'.1 < T.numDyn k
      · rw [eval_trajEqCon_dyn T z k j' h1]; exact hdyn k ⟨j'.1, h1⟩
      · by_cases h2 : j'.1 < T.numDyn k + T.numEq k
        · rw [eval_trajEqCon_eq T z k j' h1 h2]; exact heq k ⟨j'.1 - T.numDyn k, by omega⟩
        · have hk0 : k.1 = 0 := by
            by_contra hne
            have hj : j.1 < T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0 := j'.2
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hj
            have h2' : ¬ j.1 < T.numDyn k + T.numEq k := h2; omega
          have hi : j'.1 - (T.numDyn k + T.numEq k) < d_x := by
            have hj : j.1 < T.numDyn k + T.numEq k + if k.1 = 0 then d_x else 0 := j'.2
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h] at hj
            have h2' : ¬ j.1 < T.numDyn k + T.numEq k := h2
            dsimp only [j']; omega
          rw [eval_trajEqCon_init T z k j' h1 h2 hi, sub_eq_zero,
            show k.castSucc = (0 : Fin (N + 1)) from Fin.ext hk0]
          exact congr_fun hinit ⟨j'.1 - (T.numDyn k + T.numEq k), hi⟩

/-- Exact equivalence of objective values between `T.toChainSparsePOP hN` and `T`. -/
theorem PolyTrajOpt.toChainSparsePOP_objective_eq {d_x d_u N : ℕ} (T : PolyTrajOpt d_x d_u N)
    (hN : 0 < N) (z : Fin ((N + 1) * d_x + N * d_u) → ℝ) :
    (T.toChainSparsePOP hN).objective z = T.objective (unpackState z) (unpackCtrl z) := by
  rw [ChainSparsePOP.objective_def, PolyTrajOpt.objective_def]
  have hterm :
      ∑ k : Fin N, MvPolynomial.eval (globalProj ((T.toChainSparsePOP hN).cliques k) z)
          ((T.toChainSparsePOP hN).obj k) =
        ∑ k : Fin N,
          (MvPolynomial.eval (Sum.elim (unpackState z k.castSucc) (unpackCtrl z k))
              (T.instLoss k) +
            if k.1 + 1 = N then MvPolynomial.eval (unpackState z k.succ) T.termLoss else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change MvPolynomial.eval (globalProj (trajCliques d_x d_u N k) z)
        (if k.1 + 1 = N then
          MvPolynomial.rename (trajCliqueVarMap d_x d_u N k ∘ Sum.map id Sum.inl) (T.instLoss k) +
            MvPolynomial.rename (trajCliqueVarMap d_x d_u N k ∘ Sum.inr ∘ Sum.inr) T.termLoss
        else
          MvPolynomial.rename (trajCliqueVarMap d_x d_u N k ∘ Sum.map id Sum.inl) (T.instLoss k)) =
      _
    by_cases hlast : k.1 + 1 = N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h, ite_eq_left_iff.mpr fun h ↦ absurd hlast h,
        map_add, eval_rename_instLoss, eval_rename_termLoss]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast, ite_eq_right_iff.mpr fun h ↦ absurd h hlast,
        eval_rename_instLoss, add_zero]
  rw [hterm, Finset.sum_add_distrib, add_comm]; congr 1
  let kLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  rw [Finset.sum_eq_single kLast]
  · have hlast : kLast.1 + 1 = N := Nat.sub_add_cancel hN
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h,
      show kLast.succ = Fin.last N from Fin.ext hlast]
  · intro k _ hne
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [kLast]; omega)) hne
  · intro h; exact absurd (Finset.mem_univ kLast) h

/-- Trajectory-space version of `toChainSparsePOP_feasible_iff` on `packTraj x u`. -/
theorem PolyTrajOpt.toChainSparsePOP_feasible_packTraj_iff {d_x d_u N : ℕ}
    (T : PolyTrajOpt d_x d_u N) (hN : 0 < N)
    (x : Fin (N + 1) → Fin d_x → ℝ) (u : Fin N → Fin d_u → ℝ) :
    (T.toChainSparsePOP hN).IsFeasible (packTraj x u) ↔ T.IsFeasible x u := by
  rw [T.toChainSparsePOP_feasible_iff hN, unpackState_packTraj, unpackCtrl_packTraj]

/-- Trajectory-space version of `toChainSparsePOP_objective_eq` on `packTraj x u`. -/
theorem PolyTrajOpt.toChainSparsePOP_objective_packTraj_eq {d_x d_u N : ℕ}
    (T : PolyTrajOpt d_x d_u N) (hN : 0 < N)
    (x : Fin (N + 1) → Fin d_x → ℝ) (u : Fin N → Fin d_u → ℝ) :
    (T.toChainSparsePOP hN).objective (packTraj x u) = T.objective x u := by
  rw [T.toChainSparsePOP_objective_eq hN, unpackState_packTraj, unpackCtrl_packTraj]

/-! ### 2. Example 1: 1-D Nonlinear System (`example:strom:popsdp:momentrelax-example`) -/

/-- Cliques `I_k = {2k, 2k + 1, 2k + 2}` (1-indexed `{2k - 1, 2k, 2k + 1}`) for the 1-D
nonlinear trajectory optimization example (`eq:toy-as-sparse-pop`). -/
def toyCliques (N : ℕ) (k : Fin N) : Finset (Fin (2 * N + 1)) :=
  {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩, ⟨2 * k.1 + 2, by omega⟩}

/-- The cliques `toyCliques N` satisfy `HasChainSparsity` for every `N > 0`. -/
theorem hasChainSparsity_toyCliques {N : ℕ} (hN : 0 < N) : HasChainSparsity (toyCliques N) := by
  rw [hasChainSparsity_iff, isCliqueCover_iff, hasChainRunningIntersection_iff]
  refine ⟨?_, ?_⟩
  · ext m
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, toyCliques,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hlt : m.1 < 2 * N
    · refine ⟨⟨m.1 / 2, by omega⟩, ?_⟩
      by_cases heven : m.1 % 2 = 0
      · left; exact Fin.ext (by dsimp only; omega)
      · right; left; exact Fin.ext (by dsimp only; omega)
    · exact ⟨⟨N - 1, by omega⟩, Or.inr (Or.inr (Fin.ext (by dsimp only; omega)))⟩
  · intro k hk; ext m
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_Iio, toyCliques,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj, hmj⟩, hmk⟩
      refine ⟨?_, hmk⟩
      have hval : m.1 = 2 * k.1 := by
        rcases hmj with hmj | hmj | hmj <;> rcases hmk with hmk | hmk | hmk <;>
          have := congr_arg Fin.val hmj <;> have := congr_arg Fin.val hmk <;> dsimp at * <;> omega
      exact Or.inr (Or.inr (Fin.ext (by dsimp only; omega)))
    · rintro ⟨hm, hmk⟩
      exact ⟨⟨⟨k.1 - 1, by omega⟩, Fin.mk_lt_mk.2 (by omega), hm⟩, hmk⟩

private def toyXPrev {N : ℕ} (k : Fin N) : toyCliques N k :=
  ⟨⟨2 * k.1, by omega⟩, by simp [toyCliques]⟩

private def toyUCur {N : ℕ} (k : Fin N) : toyCliques N k :=
  ⟨⟨2 * k.1 + 1, by omega⟩, by simp [toyCliques]⟩

private def toyXNext {N : ℕ} (k : Fin N) : toyCliques N k :=
  ⟨⟨2 * k.1 + 2, by omega⟩, by simp [toyCliques]⟩

/-- Chain-sparse POP representation (`eq:toy-as-sparse-pop`) of Example 1
(`example:strom:popsdp:momentrelax-example`, `sections/pop-sdp-conversion.tex:56-66`). -/
noncomputable def toyTrajPOP (N : ℕ) (hN : 0 < N) (Pf dt : ℝ) : ChainSparsePOP (2 * N + 1) N where
  cliques := toyCliques N
  chain := hasChainSparsity_toyCliques hN
  obj k :=
    if k.1 + 1 = N then
      (MvPolynomial.X (toyUCur k)) ^ 2 + (MvPolynomial.X (toyXPrev k)) ^ 2 +
        MvPolynomial.C Pf * (MvPolynomial.X (toyXNext k)) ^ 2
    else (MvPolynomial.X (toyUCur k)) ^ 2 + (MvPolynomial.X (toyXPrev k)) ^ 2
  numIneq _ := 1
  ineq k _ := 1 - (MvPolynomial.X (toyUCur k)) ^ 2
  numEq k := if k.1 = 0 then 2 else 1
  eqCon k j :=
    if j.1 = 0 then
      MvPolynomial.X (toyXNext k) + MvPolynomial.C (dt - 1) * MvPolynomial.X (toyXPrev k) +
        MvPolynomial.C dt * MvPolynomial.X (toyUCur k) * MvPolynomial.X (toyXPrev k)
    else MvPolynomial.X (toyXPrev k) - MvPolynomial.C 2

private lemma eval_toyTrajPOP_ineq (N : ℕ) (hN : 0 < N) (Pf dt : ℝ) (z : Fin (2 * N + 1) → ℝ)
    (k : Fin N) (i : Fin ((toyTrajPOP N hN Pf dt).numIneq k)) :
    MvPolynomial.eval (globalProj ((toyTrajPOP N hN Pf dt).cliques k) z)
        ((toyTrajPOP N hN Pf dt).ineq k i) = 1 - (z ⟨2 * k.1 + 1, by omega⟩) ^ 2 := by
  change MvPolynomial.eval (globalProj (toyCliques N k) z)
      (1 - (MvPolynomial.X (toyUCur k)) ^ 2) = _
  simp [globalProj_apply, toyUCur]

private lemma eval_toyTrajPOP_eqCon_zero (N : ℕ) (hN : 0 < N) (Pf dt : ℝ)
    (z : Fin (2 * N + 1) → ℝ) (k : Fin N) (j : Fin ((toyTrajPOP N hN Pf dt).numEq k))
    (hj0 : j.1 = 0) :
    MvPolynomial.eval (globalProj ((toyTrajPOP N hN Pf dt).cliques k) z)
        ((toyTrajPOP N hN Pf dt).eqCon k j) =
      z ⟨2 * k.1 + 2, by omega⟩ + (dt - 1) * z ⟨2 * k.1, by omega⟩ +
        dt * z ⟨2 * k.1 + 1, by omega⟩ * z ⟨2 * k.1, by omega⟩ := by
  change MvPolynomial.eval (globalProj (toyCliques N k) z)
      (if j.1 = 0 then
        MvPolynomial.X (toyXNext k) + MvPolynomial.C (dt - 1) * MvPolynomial.X (toyXPrev k) +
          MvPolynomial.C dt * MvPolynomial.X (toyUCur k) * MvPolynomial.X (toyXPrev k)
      else MvPolynomial.X (toyXPrev k) - MvPolynomial.C 2) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
  simp [globalProj_apply, toyXNext, toyXPrev, toyUCur]

private lemma eval_toyTrajPOP_eqCon_ne_zero (N : ℕ) (hN : 0 < N) (Pf dt : ℝ)
    (z : Fin (2 * N + 1) → ℝ) (k : Fin N) (j : Fin ((toyTrajPOP N hN Pf dt).numEq k))
    (hj0 : j.1 ≠ 0) :
    MvPolynomial.eval (globalProj ((toyTrajPOP N hN Pf dt).cliques k) z)
        ((toyTrajPOP N hN Pf dt).eqCon k j) = z ⟨2 * k.1, by omega⟩ - 2 := by
  change MvPolynomial.eval (globalProj (toyCliques N k) z)
      (if j.1 = 0 then
        MvPolynomial.X (toyXNext k) + MvPolynomial.C (dt - 1) * MvPolynomial.X (toyXPrev k) +
          MvPolynomial.C dt * MvPolynomial.X (toyUCur k) * MvPolynomial.X (toyXPrev k)
      else MvPolynomial.X (toyXPrev k) - MvPolynomial.C 2) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
  simp [globalProj_apply, toyXPrev]

/-- Feasibility of `toyTrajPOP N hN Pf dt` matches (`eq:strom:popsdp:momentrelax-example-trajopt`)
verbatim. -/
theorem toyTrajPOP_feasible_iff (N : ℕ) (hN : 0 < N) (Pf dt : ℝ) (z : Fin (2 * N + 1) → ℝ) :
    (toyTrajPOP N hN Pf dt).IsFeasible z ↔
      z ⟨0, by omega⟩ = 2 ∧
        (∀ k : Fin N,
          z ⟨2 * k.1 + 2, by omega⟩ =
            z ⟨2 * k.1, by omega⟩ -
              dt * (1 + z ⟨2 * k.1 + 1, by omega⟩) * z ⟨2 * k.1, by omega⟩) ∧
        (∀ k : Fin N, 0 ≤ 1 - (z ⟨2 * k.1 + 1, by omega⟩) ^ 2) := by
  simp only [ChainSparsePOP.isFeasible_iff]
  constructor
  · rintro ⟨hineq, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · let k0 : Fin N := ⟨0, hN⟩
      let j1 : Fin ((toyTrajPOP N hN Pf dt).numEq k0) :=
        ⟨1, by change 1 < if (0 : ℕ) = 0 then 2 else 1; decide⟩
      have h0 := heq k0 j1
      rwa [eval_toyTrajPOP_eqCon_ne_zero N hN Pf dt z k0 j1 (by dsimp [j1]; decide),
        sub_eq_zero] at h0
    · intro k
      let j0 : Fin ((toyTrajPOP N hN Pf dt).numEq k) :=
        ⟨0, by change 0 < if k.1 = 0 then 2 else 1; split_ifs <;> omega⟩
      have hk := heq k j0
      rw [eval_toyTrajPOP_eqCon_zero N hN Pf dt z k j0 rfl] at hk; linarith
    · intro k
      let i0 : Fin ((toyTrajPOP N hN Pf dt).numIneq k) := ⟨0, by change 0 < 1; omega⟩
      have hk := hineq k i0; rwa [eval_toyTrajPOP_ineq] at hk
  · rintro ⟨hinit, hdyn, hineq⟩
    refine ⟨fun k i ↦ ?_, fun k j ↦ ?_⟩
    · rw [eval_toyTrajPOP_ineq]; exact hineq k
    · by_cases hj0 : j.1 = 0
      · rw [eval_toyTrajPOP_eqCon_zero N hN Pf dt z k j hj0]; have hk := hdyn k; linarith
      · rw [eval_toyTrajPOP_eqCon_ne_zero N hN Pf dt z k j hj0, sub_eq_zero]
        have hk0 : k.1 = 0 := by
          by_contra hne
          have hj : j.1 < if k.1 = 0 then 2 else 1 := j.2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hj; omega
        rw [show (⟨2 * k.1, by omega⟩ : Fin (2 * N + 1)) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp only; omega)]
        exact hinit

/-- Objective value of `toyTrajPOP N hN Pf dt` matches
(`eq:strom:popsdp:momentrelax-example-trajopt`) verbatim. -/
theorem toyTrajPOP_objective_eq (N : ℕ) (hN : 0 < N) (Pf dt : ℝ) (z : Fin (2 * N + 1) → ℝ) :
    (toyTrajPOP N hN Pf dt).objective z =
      Pf * (z ⟨2 * N, by omega⟩) ^ 2 +
        ∑ k : Fin N, ((z ⟨2 * k.1 + 1, by omega⟩) ^ 2 + (z ⟨2 * k.1, by omega⟩) ^ 2) := by
  rw [ChainSparsePOP.objective_def]
  have hsum :
      ∑ k : Fin N, MvPolynomial.eval (globalProj ((toyTrajPOP N hN Pf dt).cliques k) z)
          ((toyTrajPOP N hN Pf dt).obj k) =
        ∑ k : Fin N, (((z ⟨2 * k.1 + 1, by omega⟩) ^ 2 + (z ⟨2 * k.1, by omega⟩) ^ 2) +
          if k.1 + 1 = N then Pf * (z ⟨2 * k.1 + 2, by omega⟩) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change MvPolynomial.eval (globalProj (toyCliques N k) z)
        (if k.1 + 1 = N then
          (MvPolynomial.X (toyUCur k)) ^ 2 + (MvPolynomial.X (toyXPrev k)) ^ 2 +
            MvPolynomial.C Pf * (MvPolynomial.X (toyXNext k)) ^ 2
        else (MvPolynomial.X (toyUCur k)) ^ 2 + (MvPolynomial.X (toyXPrev k)) ^ 2) = _
    by_cases hlast : k.1 + 1 = N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h, ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
      simp [globalProj_apply, toyUCur, toyXPrev, toyXNext]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlast, add_zero]
      simp [globalProj_apply, toyUCur, toyXPrev]
  rw [hsum, Finset.sum_add_distrib, add_comm]; congr 1
  let kLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  rw [Finset.sum_eq_single kLast]
  · have hlast : kLast.1 + 1 = N := Nat.sub_add_cancel hN
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h,
      show (⟨2 * kLast.1 + 2, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N, by omega⟩ from
        Fin.ext (by dsimp [kLast]; omega)]
  · intro k _ hne
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [kLast]; omega)) hne
  · intro h; exact absurd (Finset.mem_univ kLast) h

/-- Non-vacuity of `toyTrajPOP N hN Pf dt`: for every `N ≥ 1`, `Pf : ℝ`, and `dt : ℝ`, the
zero-control trajectory `u_k = 0`, `x_k = 2 (1 - dt)^k` is feasible. -/
theorem toyTrajPOP_nonempty (N : ℕ) (hN : 0 < N) (Pf dt : ℝ) :
    ∃ z : Fin (2 * N + 1) → ℝ, (toyTrajPOP N hN Pf dt).IsFeasible z := by
  let z : Fin (2 * N + 1) → ℝ := fun m ↦ if m.1 % 2 = 0 then 2 * (1 - dt) ^ (m.1 / 2) else 0
  refine ⟨z, (toyTrajPOP_feasible_iff N hN Pf dt z).2 ⟨by simp [z], fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · have h1 : (2 * k.1) % 2 = 0 := by omega
    have h2 : (2 * k.1 + 2) % 2 = 0 := by omega
    have h3 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * k.1) / 2 = k.1 := by omega
    have hd2 : (2 * k.1 + 2) / 2 = k.1 + 1 := by omega
    simp only [z, h1, h2, h3, ↓reduceIte, hd0, hd2, pow_succ]; ring
  · have h3 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
    simp only [z, h3, ↓reduceIte]; norm_num

/-! ### 3. Section 1.3 Identities on `toyTrajPOP` (`N = 3, κ = 2`) -/

private noncomputable def toyIdxAux {d : ℕ} (k : Fin 3) (a b c : ℕ) (h : a + b + c ≤ d) :
    BoundedDegreeIndex (toyCliques 3 k) d :=
  ⟨Finsupp.single (toyXPrev k) a + Finsupp.single (toyUCur k) b + Finsupp.single (toyXNext k) c,
    by rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single,
      Finsupp.degree_single]; exact h⟩

private noncomputable def toyIdx {d : ℕ} (Pf dt : ℝ) (k : Fin 3) (a b c : ℕ) (h : a + b + c ≤ d) :
    BoundedDegreeIndex ((toyTrajPOP 3 (by decide) Pf dt).cliques k) d :=
  toyIdxAux k a b c h

private lemma cliqueMomentMatrix_toy_entry (Pf dt : ℝ) (φ : (Fin 7 →₀ ℕ) → ℝ) (k : Fin 3)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (h₁ : a₁ + b₁ + c₁ ≤ 2) (h₂ : a₂ + b₂ + c₂ ≤ 2) :
    (toyTrajPOP 3 (by decide) Pf dt).cliqueMomentMatrix 2 φ k
        (toyIdx Pf dt k a₁ b₁ c₁ h₁) (toyIdx Pf dt k a₂ b₂ c₂ h₂) =
      φ (Finsupp.single ⟨2 * k.1, by omega⟩ (a₁ + a₂) +
        Finsupp.single ⟨2 * k.1 + 1, by omega⟩ (b₁ + b₂) +
        Finsupp.single ⟨2 * k.1 + 2, by omega⟩ (c₁ + c₂)) := by
  rw [ChainSparsePOP.cliqueMomentMatrix_def]
  change momentMatrix 2 (cliqueRiesz (toyCliques 3 k) φ)
      (toyIdxAux k a₁ b₁ c₁ h₁) (toyIdxAux k a₂ b₂ c₂ h₂) = _
  rw [momentMatrix_apply, cliqueRiesz_apply, MvPolynomial.rename_monomial,
    MvPolynomial.rieszFunctional_monomial, one_mul]
  congr 1
  simp only [toyIdxAux, Finsupp.mapDomain_add, Finsupp.mapDomain_single, toyXPrev, toyUCur,
    toyXNext, Finsupp.single_add]; abel

/-- Ordered 10-element degree-`≤ 2` monomial basis `[z(I_k)]_2` for `toyTrajPOP` (`N = 3, κ = 2`),
matching `[1, x_{k-1}, u_{k-1}, x_k, x_{k-1}^2, x_{k-1}u_{k-1}, x_{k-1}x_k, u_{k-1}^2,
u_{k-1}x_k, x_k^2]` of (`eq:toy-M2`). -/
noncomputable def toyBasis2 (Pf dt : ℝ) (k : Fin 3) :
    Fin 10 → BoundedDegreeIndex ((toyTrajPOP 3 (by decide) Pf dt).cliques k) 2 :=
  ![toyIdx Pf dt k 0 0 0 (by decide), toyIdx Pf dt k 1 0 0 (by decide),
    toyIdx Pf dt k 0 1 0 (by decide), toyIdx Pf dt k 0 0 1 (by decide),
    toyIdx Pf dt k 2 0 0 (by decide), toyIdx Pf dt k 1 1 0 (by decide),
    toyIdx Pf dt k 1 0 1 (by decide), toyIdx Pf dt k 0 2 0 (by decide),
    toyIdx Pf dt k 0 1 1 (by decide), toyIdx Pf dt k 0 0 2 (by decide)]

/-- Ordered 4-element degree-`≤ 1` monomial basis `[z(I_k)]_1` for `toyTrajPOP` (`N = 3`),
matching `[1, x_{k-1}, u_{k-1}, x_k]`. -/
noncomputable def toyBasis1 (Pf dt : ℝ) (k : Fin 3) :
    Fin 4 → BoundedDegreeIndex ((toyTrajPOP 3 (by decide) Pf dt).cliques k) 1 :=
  ![toyIdx Pf dt k 0 0 0 (by decide), toyIdx Pf dt k 1 0 0 (by decide),
    toyIdx Pf dt k 0 1 0 (by decide), toyIdx Pf dt k 0 0 1 (by decide)]

/-- Canonical index of the unique inequality constraint `1 - u_{k-1}^2 ≥ 0` in `toyTrajPOP`. -/
def toyIneqIdx (Pf dt : ℝ) (k : Fin 3) : Fin ((toyTrajPOP 3 (by decide) Pf dt).numIneq k) :=
  ⟨0, by change 0 < 1; omega⟩

/-- Section 1.3 moment consistency (`eq:toy-M2`, `sections/pop-sdp-conversion.tex:256`):
in 1-based paper indexing, `M_2(2, 9) = M_2(3, 7) = M_2(4, 6)` (all equal to `ℓ_φ(x_1 u_1 x_2)`).
-/
theorem toy_M2_moment_consistency (Pf dt : ℝ) (φ : (Fin 7 →₀ ℕ) → ℝ) :
    let P := toyTrajPOP 3 (by decide) Pf dt
    let M₂ := P.cliqueMomentMatrix 2 φ ⟨1, by decide⟩
    let b := toyBasis2 Pf dt ⟨1, by decide⟩
    M₂ (b 1) (b 8) = M₂ (b 2) (b 6) ∧ M₂ (b 2) (b 6) = M₂ (b 3) (b 5) := by
  dsimp only [toyBasis2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by rw [cliqueMomentMatrix_toy_entry, cliqueMomentMatrix_toy_entry],
    by rw [cliqueMomentMatrix_toy_entry, cliqueMomentMatrix_toy_entry]⟩

/-- Section 1.3 localizing matrix identities (`sections/pop-sdp-conversion.tex:273`):
in 1-based paper indexing, `L_{2,1}(1, 1) = M_2(1, 1) - M_2(3, 3)` and
`L_{2,1}(1, 2) = M_2(1, 2) - M_2(3, 6)`. -/
theorem toy_L21_identities (Pf dt : ℝ) (φ : (Fin 7 →₀ ℕ) → ℝ) :
    let P := toyTrajPOP 3 (by decide) Pf dt
    let k₂ : Fin 3 := ⟨1, by decide⟩
    let M₂ := P.cliqueMomentMatrix 2 φ k₂
    let L₂₁ := localizingMatrix 1 (P.ineq k₂ (toyIneqIdx Pf dt k₂))
      (cliqueRiesz (P.cliques k₂) φ)
    let b₂ := toyBasis2 Pf dt k₂
    let b₁ := toyBasis1 Pf dt k₂
    L₂₁ (b₁ 0) (b₁ 0) = M₂ (b₂ 0) (b₂ 0) - M₂ (b₂ 2) (b₂ 2) ∧
      L₂₁ (b₁ 0) (b₁ 1) = M₂ (b₂ 0) (b₂ 1) - M₂ (b₂ 2) (b₂ 5) := by
  dsimp only [toyBasis2, toyBasis1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let k₂ : Fin 3 := ⟨1, by decide⟩
  have hsub :
      ∀ a b c (h : a + b + c ≤ 1),
        localizingMatrix 1 ((toyTrajPOP 3 (by decide) Pf dt).ineq k₂ (toyIneqIdx Pf dt k₂))
            (cliqueRiesz ((toyTrajPOP 3 (by decide) Pf dt).cliques k₂) φ)
            (toyIdx Pf dt k₂ 0 0 0 (by decide)) (toyIdx Pf dt k₂ a b c h) =
          φ (Finsupp.single 2 a + Finsupp.single 3 b + Finsupp.single 4 c) -
            φ (Finsupp.single 2 a + Finsupp.single 3 (b + 2) + Finsupp.single 4 c) := by
    intro a b c h
    change localizingMatrix 1 (1 - (MvPolynomial.X (toyUCur k₂)) ^ 2)
        (cliqueRiesz (toyCliques 3 k₂) φ)
        (toyIdxAux k₂ 0 0 0 (by decide)) (toyIdxAux k₂ a b c h) = _
    rw [localizingMatrix_apply, sub_mul, one_mul, map_sub, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, cliqueRiesz_apply, cliqueRiesz_apply,
      MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.rieszFunctional_monomial, MvPolynomial.rieszFunctional_monomial,
      one_mul, one_mul, one_mul]
    have h4 : (⟨2 * k₂.1 + 2, by omega⟩ : Fin 7) = 4 := Fin.ext rfl
    have h3 : (⟨2 * k₂.1 + 1, by omega⟩ : Fin 7) = 3 := Fin.ext rfl
    have h2 : (⟨2 * k₂.1, by omega⟩ : Fin 7) = 2 := Fin.ext rfl
    congr 1
    · congr 1
      simp only [toyIdxAux, Finsupp.mapDomain_add, Finsupp.mapDomain_single, toyXPrev, toyUCur,
        toyXNext, h2, h3, h4, Finsupp.single_zero, zero_add]
    · congr 1
      simp only [toyIdxAux, Finsupp.mapDomain_add, Finsupp.mapDomain_single, toyXPrev, toyUCur,
        toyXNext, h2, h3, h4, Finsupp.single_zero, zero_add, Finsupp.single_add]
      abel
  exact ⟨by rw [hsub, cliqueMomentMatrix_toy_entry, cliqueMomentMatrix_toy_entry]; simp,
    by rw [hsub, cliqueMomentMatrix_toy_entry, cliqueMomentMatrix_toy_entry]; simp⟩

/-- Section 1.3 dynamics equality constraint (`sections/pop-sdp-conversion.tex:294`):
for every sparse-moment feasible `φ`, the leading entry of the dynamics localizing vector of
`h_{2,1}` yields `M_2(1, 4) + (dt - 1) · M_2(1, 2) + dt · M_2(2, 3) = 0` (1-based). -/
theorem toy_dynamics_eq_constraint (Pf dt : ℝ) (φ : (Fin 7 →₀ ℕ) → ℝ)
    (hfeas : (toyTrajPOP 3 (by decide) Pf dt).IsSparseMomentFeasible 2 φ) :
    let P := toyTrajPOP 3 (by decide) Pf dt
    let M₂ := P.cliqueMomentMatrix 2 φ ⟨1, by decide⟩
    let b := toyBasis2 Pf dt ⟨1, by decide⟩
    M₂ (b 0) (b 3) + (dt - 1) * M₂ (b 0) (b 1) + dt * M₂ (b 1) (b 2) = 0 := by
  dsimp only [toyBasis2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let k₂ : Fin 3 := ⟨1, by decide⟩
  let j₀ : Fin ((toyTrajPOP 3 (by decide) Pf dt).numEq k₂) :=
    ⟨0, by change 0 < if (1 : ℕ) = 0 then 2 else 1; decide⟩
  have hvec := (ChainSparsePOP.isSparseMomentFeasible_iff.1 hfeas).2.2.2 k₂ j₀
  have h0 : (toyTrajPOP 3 (by decide) Pf dt).cliqueLocalizingVector 2 φ k₂ j₀ ⟨0, by simp⟩ = 0 := by
    rw [hvec]; rfl
  rw [ChainSparsePOP.cliqueLocalizingVector_def] at h0
  change localizingVector 2
      (MvPolynomial.X (toyXNext k₂) + MvPolynomial.C (dt - 1) * MvPolynomial.X (toyXPrev k₂) +
        MvPolynomial.C dt * MvPolynomial.X (toyUCur k₂) * MvPolynomial.X (toyXPrev k₂))
      (cliqueRiesz (toyCliques 3 k₂) φ) ⟨0, by simp⟩ = 0 at h0
  rw [localizingVector_apply, MvPolynomial.monomial_zero', MvPolynomial.C_1, mul_one, map_add,
    map_add, ← smul_eq_C_mul, map_smul, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul,
    smul_eq_mul] at h0
  have h1 : cliqueRiesz (toyCliques 3 k₂) φ (MvPolynomial.X (toyXNext k₂)) =
      (toyTrajPOP 3 (by decide) Pf dt).cliqueMomentMatrix 2 φ k₂
        (toyIdx Pf dt k₂ 0 0 0 (by decide)) (toyIdx Pf dt k₂ 0 0 1 (by decide)) := by
    rw [cliqueMomentMatrix_toy_entry, cliqueRiesz_apply, MvPolynomial.rename_X,
      MvPolynomial.X, MvPolynomial.rieszFunctional_monomial, one_mul]
    congr 1; simp [toyXNext]
  have h2 : cliqueRiesz (toyCliques 3 k₂) φ (MvPolynomial.X (toyXPrev k₂)) =
      (toyTrajPOP 3 (by decide) Pf dt).cliqueMomentMatrix 2 φ k₂
        (toyIdx Pf dt k₂ 0 0 0 (by decide)) (toyIdx Pf dt k₂ 1 0 0 (by decide)) := by
    rw [cliqueMomentMatrix_toy_entry, cliqueRiesz_apply, MvPolynomial.rename_X,
      MvPolynomial.X, MvPolynomial.rieszFunctional_monomial, one_mul]
    congr 1; simp [toyXPrev]
  have h3 : cliqueRiesz (toyCliques 3 k₂) φ
      (MvPolynomial.X (toyUCur k₂) * MvPolynomial.X (toyXPrev k₂)) =
      (toyTrajPOP 3 (by decide) Pf dt).cliqueMomentMatrix 2 φ k₂
        (toyIdx Pf dt k₂ 1 0 0 (by decide)) (toyIdx Pf dt k₂ 0 1 0 (by decide)) := by
    rw [cliqueMomentMatrix_toy_entry, cliqueRiesz_apply, map_mul, MvPolynomial.rename_X,
      MvPolynomial.rename_X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul, MvPolynomial.rieszFunctional_monomial, one_mul]
    congr 1; simp only [toyUCur, toyXPrev, Finsupp.single_zero, add_zero]; abel
  rwa [h1, h2, h3] at h0

/-- Section 1.3 `M_2 / M_3` consensus constraints (`sections/pop-sdp-conversion.tex:321-322`):
in 1-based paper indexing,
`M_2(1, 1) = M_3(1, 1)`, `M_2(1, 4) = M_3(1, 2)`, `M_2(4, 4) = M_3(2, 2)`,
`M_2(4, 10) = M_3(2, 5)`, and `M_2(10, 10) = M_3(5, 5)`. -/
theorem toy_M2_M3_consensus (Pf dt : ℝ) (φ : (Fin 7 →₀ ℕ) → ℝ) :
    let P := toyTrajPOP 3 (by decide) Pf dt
    let M₂ := P.cliqueMomentMatrix 2 φ ⟨1, by decide⟩
    let M₃ := P.cliqueMomentMatrix 2 φ ⟨2, by decide⟩
    let b₂ := toyBasis2 Pf dt ⟨1, by decide⟩
    let b₃ := toyBasis2 Pf dt ⟨2, by decide⟩
    M₂ (b₂ 0) (b₂ 0) = M₃ (b₃ 0) (b₃ 0) ∧
      M₂ (b₂ 0) (b₂ 3) = M₃ (b₃ 0) (b₃ 1) ∧
      M₂ (b₂ 3) (b₂ 3) = M₃ (b₃ 1) (b₃ 1) ∧
      M₂ (b₂ 3) (b₂ 9) = M₃ (b₃ 1) (b₃ 4) ∧
      M₂ (b₂ 9) (b₂ 9) = M₃ (b₃ 4) (b₃ 4) := by
  dsimp only [toyBasis2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [cliqueMomentMatrix_toy_entry, cliqueMomentMatrix_toy_entry]; simp

/-! ### 4. Example 2: Riesz Functional (`sections/pop-sdp-conversion.tex:92-131`) -/

/-- Index set `I_1 = {1, 2}` (1-indexed `{2, 3}`) inside `Fin 3` for Example 2. -/
def ex2Clique : Finset (Fin 3) := {1, 2}

/-- Variable `z_2` (0-indexed `1`) in `ex2Clique`. -/
def ex2Var1 : ex2Clique := ⟨1, by decide⟩

/-- Variable `z_3` (0-indexed `2`) in `ex2Clique`. -/
def ex2Var2 : ex2Clique := ⟨2, by decide⟩

/-- Helper constructing a `Fin 3 →₀ ℕ` multi-index `(a, b, c)`. -/
noncomputable def ex2Exp (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private noncomputable def ex2Idx2 (b c : ℕ) (h : b + c ≤ 2) : BoundedDegreeIndex ex2Clique 2 :=
  ⟨Finsupp.single ex2Var1 b + Finsupp.single ex2Var2 c, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; exact h⟩

/-- Ordered 6-element basis `[z(I_1)]_2 = [1; z_2; z_3; z_2^2; z_2 z_3; z_3^2]` for Example 2. -/
noncomputable def ex2Basis2 : Fin 6 → BoundedDegreeIndex ex2Clique 2 :=
  ![ex2Idx2 0 0 (by decide), ex2Idx2 1 0 (by decide), ex2Idx2 0 1 (by decide),
    ex2Idx2 2 0 (by decide), ex2Idx2 1 1 (by decide), ex2Idx2 0 2 (by decide)]

private noncomputable def ex2Idx1 (a b c : ℕ) (h : a + b + c ≤ 1) :
    BoundedDegreeIndex (Fin 3) 1 :=
  ⟨ex2Exp a b c, by
    dsimp only [ex2Exp]
    rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single]
    exact h⟩

/-- Ordered 4-element basis `[z]_1 = [1; z_1; z_2; z_3]` for Example 2. -/
noncomputable def ex2Basis1 : Fin 4 → BoundedDegreeIndex (Fin 3) 1 :=
  ![ex2Idx1 0 0 0 (by decide), ex2Idx1 1 0 0 (by decide),
    ex2Idx1 0 1 0 (by decide), ex2Idx1 0 0 1 (by decide)]

/-- Example 2, Part 1 (`sections/pop-sdp-conversion.tex:96-112`): verifies all 6 entries of
`ℓ_φ((z_2 - z_3) · [z(I_1)]_2)`. -/
theorem example2_riesz_vector (φ : (Fin 3 →₀ ℕ) → ℝ) :
    (fun i : Fin 6 ↦
      cliqueRiesz ex2Clique φ
        ((MvPolynomial.X ex2Var1 - MvPolynomial.X ex2Var2) *
          MvPolynomial.monomial (ex2Basis2 i).1 1)) =
      ![φ (ex2Exp 0 1 0) - φ (ex2Exp 0 0 1),
        φ (ex2Exp 0 2 0) - φ (ex2Exp 0 1 1),
        φ (ex2Exp 0 1 1) - φ (ex2Exp 0 0 2),
        φ (ex2Exp 0 3 0) - φ (ex2Exp 0 2 1),
        φ (ex2Exp 0 2 1) - φ (ex2Exp 0 1 2),
        φ (ex2Exp 0 1 2) - φ (ex2Exp 0 0 3)] := by
  have hformula : ∀ b c (h : b + c ≤ 2),
      cliqueRiesz ex2Clique φ
        ((MvPolynomial.X ex2Var1 - MvPolynomial.X ex2Var2) *
          MvPolynomial.monomial (ex2Idx2 b c h).1 1) =
        φ (ex2Exp 0 (b + 1) c) - φ (ex2Exp 0 b (c + 1)) := by
    intro b c h
    rw [sub_mul, map_sub, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, cliqueRiesz_apply, cliqueRiesz_apply,
      MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.rieszFunctional_monomial, MvPolynomial.rieszFunctional_monomial,
      one_mul, one_mul]
    congr 1 <;> congr 1 <;>
    · simp only [ex2Idx2, ex2Exp, ex2Var1, ex2Var2, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.single_zero, zero_add, Finsupp.single_add]
      abel
  ext i
  fin_cases i <;>
  · dsimp only [ex2Basis2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact hformula _ _ (by decide)

/-- Example 2, Part 2 (`sections/pop-sdp-conversion.tex:113-128`): verifies all 16 entries of
`ℓ_φ([z]_1 [z]_1ᵀ)`. -/
theorem example2_riesz_momentMatrix (φ : (Fin 3 →₀ ℕ) → ℝ) :
    Matrix.of (fun i j : Fin 4 ↦
      momentMatrix 1 (MvPolynomial.rieszFunctional φ) (ex2Basis1 i) (ex2Basis1 j)) =
      ![![φ (ex2Exp 0 0 0), φ (ex2Exp 1 0 0), φ (ex2Exp 0 1 0), φ (ex2Exp 0 0 1)],
        ![φ (ex2Exp 1 0 0), φ (ex2Exp 2 0 0), φ (ex2Exp 1 1 0), φ (ex2Exp 1 0 1)],
        ![φ (ex2Exp 0 1 0), φ (ex2Exp 1 1 0), φ (ex2Exp 0 2 0), φ (ex2Exp 0 1 1)],
        ![φ (ex2Exp 0 0 1), φ (ex2Exp 1 0 1), φ (ex2Exp 0 1 1), φ (ex2Exp 0 0 2)]] := by
  have hformula : ∀ a₁ b₁ c₁ a₂ b₂ c₂ (h₁ : a₁ + b₁ + c₁ ≤ 1) (h₂ : a₂ + b₂ + c₂ ≤ 1),
      momentMatrix 1 (MvPolynomial.rieszFunctional φ)
        (ex2Idx1 a₁ b₁ c₁ h₁) (ex2Idx1 a₂ b₂ c₂ h₂) =
        φ (ex2Exp (a₁ + a₂) (b₁ + b₂) (c₁ + c₂)) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂
    rw [momentMatrix_apply, MvPolynomial.rieszFunctional_monomial, one_mul]
    congr 1; simp only [ex2Idx1, ex2Exp, Finsupp.single_add]; abel
  ext i j
  fin_cases i <;> fin_cases j <;>
  · dsimp only [Matrix.of_apply, ex2Basis1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact hformula _ _ _ _ _ _ (by decide) (by decide)

end Papers.arxiv_2406_05846
