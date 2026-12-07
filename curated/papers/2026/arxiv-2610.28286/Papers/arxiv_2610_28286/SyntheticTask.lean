module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28286.Convergence
public import Papers.arxiv_2610_28286.HorizonCost
public import Papers.arxiv_2610_28286.BinaryCertificate
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synthetic 6×8 Path Binary Optimization Task

Formalizes `sec:main-synthetic`, `tab:synthetic-task`, and `app:synthetic-correction` of Ilin and
Richtárik, *"Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration"*
(`arXiv:2610.28286v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
6×8 path problem (`F* = 17/5`, `Δ₀ = ∑ a_{bj}`, `BinaryCoordModel`, `κ = 2`), affine score and
staleness, coordinate solver (`ρ_b = π_b / 8`, `ρ_min = 1/16`), diagonal dominance (`muDom`),
`8 × 2⁶` feature separability, bias invariance, stopping (`eq:synthetic-stop`), and instantiations
of `expected_gap_rate_exact`, `observable_joint_rate`, `expected_learn_cost_le`, and
`expected_gap_suffEpochs_le`.
-/

public section

namespace Papers.arxiv_2610_28286

open MeasureTheory

/-! ### 1. Fixed 6×8 Path Binary Task and Table 1 Specification -/

section TaskSpec

/-- Constant block dimension `d b = 8` (`tab:synthetic-task`). -/
abbrev synthDim : Fin 6 → ℕ := fun _ ↦ 8

/-- Full 48-bit state space `Fin 6 → Fin 8 → Bool` (`tab:synthetic-task`). -/
abbrev SynthState : Type := Fin 6 → Fin 8 → Bool

/-- Maximum block dimension `d_max = 8`. -/
theorem maxBlockDim_synthDim : maxBlockDim synthDim = 8 := by
  rw [maxBlockDim_def]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' synthDim (Finset.mem_univ (0 : Fin 6)))

/-- Total coordinate count `d_tot = 48`. -/
theorem totalBlockDim_synthDim : totalBlockDim synthDim = 48 := by rw [totalBlockDim_def]; decide

/-- Every block dimension is strictly positive (`8 > 0`). -/
theorem synthDim_pos (b : Fin 6) : 0 < synthDim b := by dsimp [synthDim]; decide

/-- True target `t` from Table `tab:synthetic-task`. -/
def synthTrueTarget : SynthState :=
  ![ ![true, false, true, false, false, false, false, false],
     ![false, true, false, false, false, false, false, true],
     ![false, false, true, false, false, false, true, false],
     ![true, false, false, false, false, false, true, false],
     ![true, true, false, true, true, false, false, true],
     ![true, true, true, true, true, true, false, true] ]

/-- Definitional expansion of `synthTrueTarget`. -/
theorem synthTrueTarget_def : synthTrueTarget =
    ![ ![true, false, true, false, false, false, false, false],
       ![false, true, false, false, false, false, false, true],
       ![false, false, true, false, false, false, true, false],
       ![true, false, false, false, false, false, true, false],
       ![true, true, false, true, true, false, false, true],
       ![true, true, true, true, true, true, false, true] ] := by rfl

/-- Private target `tilde_t` from Table `tab:synthetic-task`. -/
def synthPrivTarget : SynthState :=
  ![ ![false, true, false, true, true, true, true, true],
     ![false, true, false, false, false, false, false, true],
     ![true, true, false, true, true, true, false, true],
     ![true, false, false, false, false, false, true, false],
     ![false, false, true, false, false, true, true, false],
     ![true, true, true, true, true, true, false, true] ]

/-- Definitional expansion of `synthPrivTarget`. -/
theorem synthPrivTarget_def : synthPrivTarget =
    ![ ![false, true, false, true, true, true, true, true],
       ![false, true, false, false, false, false, false, true],
       ![true, true, false, true, true, true, false, true],
       ![true, false, false, false, false, false, true, false],
       ![false, false, true, false, false, true, true, false],
       ![true, true, true, true, true, true, false, true] ] := by rfl

/-- `synthPrivTarget` flips `synthTrueTarget` on blocks `{0, 2, 4}` (1-based `1, 3, 5`). -/
theorem synthPrivTarget_eq_flip_even (b : Fin 6) (j : Fin 8) : synthPrivTarget b j =
    if b.val % 2 = 0 then !(synthTrueTarget b j) else synthTrueTarget b j := by
  revert b j; decide

/-- Initial state `x⁰ = 1 - t` (`app:synthetic-correction`). -/
def synthInit : SynthState := fun b j ↦ !(synthTrueTarget b j)

/-- Definitional expansion of `synthInit`. -/
theorem synthInit_def : synthInit = fun b j ↦ !(synthTrueTarget b j) := by rfl

/-- Coordinatewise evaluation of `synthInit`. -/
@[simp] theorem synthInit_apply (b : Fin 6) (j : Fin 8) :
    synthInit b j = !(synthTrueTarget b j) := by rfl

/-- Block activity probabilities `π_b ∈ [0.5, 1.0]` (`tab:synthetic-task`). -/
noncomputable def synthActivity : Fin 6 → ℝ := ![1 / 2, 3 / 5, 7 / 10, 4 / 5, 9 / 10, 1]

/-- Definitional expansion of `synthActivity`. -/
theorem synthActivity_def : synthActivity = ![1 / 2, 3 / 5, 7 / 10, 4 / 5, 9 / 10, 1] := by rfl

/-- Every block activity probability is positive (`≥ 1 / 2`). -/
theorem synthActivity_pos (b : Fin 6) : 0 < synthActivity b := by
  rw [synthActivity_def]; fin_cases b <;> norm_num

/-- Every block activity probability is at most `1`. -/
theorem synthActivity_le_one (b : Fin 6) : synthActivity b ≤ 1 := by
  rw [synthActivity_def]; fin_cases b <;> norm_num

/-- Fixed path-coupling weight `w = 1 / 5` (`sec:main-synthetic`). -/
noncomputable def synthCouplingW : ℝ := 1 / 5

/-- Definitional expansion of `synthCouplingW`. -/
theorem synthCouplingW_def : synthCouplingW = 1 / 5 := by rfl

/-- Path degree `deg(b)` (`1` for endpoints, `2` for interior blocks). -/
def synthBlockDeg (b : Fin 6) : ℕ := if b = 0 ∨ b = 5 then 1 else 2

/-- Definitional expansion of `synthBlockDeg`. -/
theorem synthBlockDeg_def (b : Fin 6) : synthBlockDeg b = if b = 0 ∨ b = 5 then 1 else 2 := by rfl

/-- Every path degree is positive. -/
theorem synthBlockDeg_pos (b : Fin 6) : 0 < synthBlockDeg b := by
  rw [synthBlockDeg_def]; fin_cases b <;> decide

/-- Critical diagonal-dominance threshold `c_b = w * deg(b)`. -/
noncomputable def synthCritMargin (b : Fin 6) : ℝ := synthCouplingW * (synthBlockDeg b : ℝ)

/-- Definitional expansion of `synthCritMargin`. -/
theorem synthCritMargin_def (b : Fin 6) :
    synthCritMargin b = synthCouplingW * (synthBlockDeg b : ℝ) := by rfl

/-- On the fixed task, `c_b ≤ 2 / 5` for every block. -/
theorem synthCritMargin_le (b : Fin 6) : synthCritMargin b ≤ 2 / 5 := by
  rw [synthCritMargin_def, synthCouplingW_def, synthBlockDeg_def]; fin_cases b <;> norm_num

/-- Path coupling term `Ψ(x) = w ∑_{k=0}^{4} ∑_j |x_{k,j} - x_{k+1,j}|`. -/
def pathCoupling (w : ℝ) (x : SynthState) : ℝ :=
  w * ∑ k : Fin 5, ∑ j : Fin 8, |bitVal (x k.castSucc j) - bitVal (x k.succ j)|

/-- Definitional expansion of `pathCoupling`. -/
theorem pathCoupling_def (w : ℝ) (x : SynthState) : pathCoupling w x =
    w * ∑ k : Fin 5, ∑ j : Fin 8, |bitVal (x k.castSucc j) - bitVal (x k.succ j)| := by rfl

/-- Global objective `F(x)` (`eq:main-synthetic-objective`). -/
def synthGlobalLoss (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState) : ℝ :=
  (∑ b : Fin 6, ∑ j : Fin 8, a b j * |bitVal (x b j) - bitVal (t b j)|) + pathCoupling w x

/-- Definitional expansion of `synthGlobalLoss`. -/
theorem synthGlobalLoss_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState) :
    synthGlobalLoss a w t x = (∑ b : Fin 6, ∑ j : Fin 8,
      a b j * |bitVal (x b j) - bitVal (t b j)|) + pathCoupling w x := by rfl

/-- Private block objective `L_b(u) = ∑_j a_{bj} |u_j - tilde_t_{bj}|`. -/
def synthLocalLoss (a : Fin 6 → Fin 8 → ℝ) (tilde_t : SynthState) (b : Fin 6)
    (u : Fin 8 → Bool) : ℝ := ∑ j : Fin 8, a b j * |bitVal (u j) - bitVal (tilde_t b j)|

/-- Definitional expansion of `synthLocalLoss`. -/
theorem synthLocalLoss_def (a : Fin 6 → Fin 8 → ℝ) (tilde_t : SynthState) (b : Fin 6)
    (u : Fin 8 → Bool) : synthLocalLoss a tilde_t b u =
      ∑ j : Fin 8, a b j * |bitVal (u j) - bitVal (tilde_t b j)| := by rfl

private lemma abs_bitVal_sub_eq_ite (u v : Bool) :
    |bitVal u - bitVal v| = if u = v then 0 else 1 := by cases u <;> cases v <;> norm_num

private lemma abs_bitVal_sub_linear (u v : Bool) :
    |bitVal u - bitVal v| = bitVal v + (1 - 2 * bitVal v) * bitVal u := by
  cases u <;> cases v <;> norm_num

private lemma abs_bitVal_sub_diff (u v y : Bool) : |bitVal u - bitVal y| - |bitVal v - bitVal y| =
    (1 - 2 * bitVal y) * (bitVal u - bitVal v) := by cases u <;> cases v <;> cases y <;> norm_num

/-- At `w = 1 / 5` and `t = synthTrueTarget`, the 17 edge disagreements yield `F(t) = 17 / 5`. -/
theorem synthGlobalLoss_at_synthTrueTarget (a : Fin 6 → Fin 8 → ℝ) :
    synthGlobalLoss a (1 / 5) synthTrueTarget synthTrueTarget = 17 / 5 := by
  have hc : (∑ k : Fin 5, ∑ j : Fin 8, if synthTrueTarget k.castSucc j =
      synthTrueTarget k.succ j then (0 : ℕ) else 1) = 17 := by decide
  have hcR := congrArg ((↑) : ℕ → ℝ) hc; push_cast at hcR
  have hedges : (∑ k : Fin 5, ∑ j : Fin 8,
      |bitVal (synthTrueTarget k.castSucc j) - bitVal (synthTrueTarget k.succ j)|) = 17 := by
    simp_rw [abs_bitVal_sub_eq_ite]; simpa using hcR
  rw [synthGlobalLoss_def, pathCoupling_def, hedges]; simp; norm_num

/-- Flipping all bits preserves every edge disagreement, so `F(1 - t) - F(t) = ∑ a_{bj}`. -/
theorem synthGlobalLoss_at_flip (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t : SynthState) :
    synthGlobalLoss a w t (fun b j ↦ !(t b j)) - synthGlobalLoss a w t t =
      ∑ b : Fin 6, ∑ j : Fin 8, a b j := by
  rw [synthGlobalLoss_def, synthGlobalLoss_def, pathCoupling_def, pathCoupling_def]
  simp_rw [show ∀ u v : Bool, |bitVal (!u) - bitVal (!v)| = |bitVal u - bitVal v| from
      fun u v ↦ by cases u <;> cases v <;> norm_num,
    show ∀ u : Bool, |bitVal (!u) - bitVal u| = 1 from fun u ↦ by cases u <;> norm_num]
  simp

/-- On Table `tab:synthetic-task`, `F(x⁰) - F(t) = ∑ a_{bj}` (`app:synthetic-correction`). -/
theorem synthGlobalLoss_at_synthInit (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) :
    synthGlobalLoss a w synthTrueTarget synthInit -
      synthGlobalLoss a w synthTrueTarget synthTrueTarget = ∑ b : Fin 6, ∑ j : Fin 8, a b j := by
  simpa [synthInit_def] using synthGlobalLoss_at_flip a w synthTrueTarget

/-- Hidden unary correction `ϑ_{bj} = a_{bj}(1 - 2 t_{bj}) - a_{bj}(1 - 2 tilde_t_{bj})`. -/
def synthTheta (a : Fin 6 → Fin 8 → ℝ) (t tilde_t : SynthState) (b : Fin 6) (j : Fin 8) : ℝ :=
  a b j * (1 - 2 * bitVal (t b j)) - a b j * (1 - 2 * bitVal (tilde_t b j))

/-- Definitional expansion of `synthTheta`. -/
theorem synthTheta_def (a : Fin 6 → Fin 8 → ℝ) (t tilde_t : SynthState) (b : Fin 6) (j : Fin 8) :
    synthTheta a t tilde_t b j =
      a b j * (1 - 2 * bitVal (t b j)) - a b j * (1 - 2 * bitVal (tilde_t b j)) := by rfl

/-- Baseline constant offset `c₀ = ∑_{b,j} a_{bj}(t_{bj} - tilde_t_{bj})`. -/
def synthConstOffset (a : Fin 6 → Fin 8 → ℝ) (t tilde_t : SynthState) : ℝ :=
  ∑ b : Fin 6, ∑ j : Fin 8, a b j * (bitVal (t b j) - bitVal (tilde_t b j))

/-- Definitional expansion of `synthConstOffset`. -/
theorem synthConstOffset_def (a : Fin 6 → Fin 8 → ℝ) (t tilde_t : SynthState) :
    synthConstOffset a t tilde_t =
      ∑ b : Fin 6, ∑ j : Fin 8, a b j * (bitVal (t b j) - bitVal (tilde_t b j)) := by rfl

/-- Initial uncertainty bound `|ϑ_{bj}| ≤ 2 a_{bj}` for nonnegative weights `a`. -/
theorem abs_synthTheta_le (a : Fin 6 → Fin 8 → ℝ) (ha : ∀ b j, 0 ≤ a b j)
    (t tilde_t : SynthState) (b : Fin 6) (j : Fin 8) :
    |synthTheta a t tilde_t b j| ≤ 2 * a b j := by
  rw [synthTheta_def]; refine (abs_sub _ _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (ha b j)]
  cases t b j <;> cases tilde_t b j <;> norm_num <;> ring

/-- `synthGlobalLoss` satisfies `BinaryCoordModel` (`dev:eq:coordinate-model`). -/
theorem synth_binaryCoordModel (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t : SynthState) :
    BinaryCoordModel (d := synthDim) (synthGlobalLoss a w t) (synthLocalLoss a tilde_t)
      (pathCoupling w) (synthTheta a t tilde_t) (synthConstOffset a t tilde_t) := by
  rw [binaryCoordModel_iff]; intro x; rw [synthGlobalLoss_def, synthConstOffset_def]
  simp_rw [synthLocalLoss_def, synthTheta_def]
  rw [add_right_comm _ (pathCoupling w x), add_right_comm _ (pathCoupling w x)]; congr 1
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [abs_bitVal_sub_linear (x b j) (t b j), abs_bitVal_sub_linear (x b j) (tilde_t b j)]; ring

/-- Path factor scopes: six unary factors (`0..5`) and five adjacent-pair factors (`6..10`). -/
def synthFactorScope (k : Fin 11) : Set (Fin 6) :=
  if hk : k.val < 6 then {⟨k.val, hk⟩} else {⟨k.val - 6, by omega⟩, ⟨k.val - 5, by omega⟩}

/-- Definitional expansion of `synthFactorScope`. -/
theorem synthFactorScope_def (k : Fin 11) : synthFactorScope k = if hk : k.val < 6 then
    {⟨k.val, hk⟩} else {⟨k.val - 6, by omega⟩, ⟨k.val - 5, by omega⟩} := by rfl

/-- Path factor terms matching `synthFactorScope`. -/
def synthFactorTerm (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t : SynthState) (k : Fin 11)
    (x : SynthState) : ℝ :=
  if hk : k.val < 6 then
    ∑ j : Fin 8, a ⟨k.val, hk⟩ j * |bitVal (x ⟨k.val, hk⟩ j) - bitVal (t ⟨k.val, hk⟩ j)|
  else let e : Fin 5 := ⟨k.val - 6, by omega⟩
    w * ∑ j : Fin 8, |bitVal (x e.castSucc j) - bitVal (x e.succ j)|

/-- Definitional expansion of `synthFactorTerm`. -/
theorem synthFactorTerm_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t : SynthState) (k : Fin 11)
    (x : SynthState) : synthFactorTerm a w t k x = if hk : k.val < 6 then
      ∑ j : Fin 8, a ⟨k.val, hk⟩ j * |bitVal (x ⟨k.val, hk⟩ j) - bitVal (t ⟨k.val, hk⟩ j)|
    else let e : Fin 5 := ⟨k.val - 6, by omega⟩
      w * ∑ j : Fin 8, |bitVal (x e.castSucc j) - bitVal (x e.succ j)| := by rfl

private lemma synthFactorScope_natAdd (e : Fin 5) :
    synthFactorScope (Fin.natAdd 6 e) = {e.castSucc, e.succ} := by
  rw [synthFactorScope_def]; split_ifs with hk
  · simp at hk
  · rw [show (⟨(Fin.natAdd 6 e).val - 6, by simp; omega⟩ : Fin 6) = e.castSucc from
        Fin.ext (by simp),
      show (⟨(Fin.natAdd 6 e).val - 5, by simp; omega⟩ : Fin 6) = e.succ from
        Fin.ext (by simp; omega)]

/-- `synthGlobalLoss` decomposes into 11 path factors `(synthFactorScope, synthFactorTerm)`. -/
theorem synth_isFactorDecomp (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t : SynthState) :
    IsFactorDecomp (synthGlobalLoss a w t) synthFactorScope (synthFactorTerm a w t) := by
  rw [isFactorDecomp_iff]; refine ⟨fun x ↦ ?_, fun k x y hxy ↦ ?_⟩
  · rw [synthGlobalLoss_def, pathCoupling_def, Fin.sum_univ_add (a := 6) (b := 5)]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun b _ ↦ by
        rw [synthFactorTerm_def]; split_ifs with hk <;> [rfl; exact absurd (by simp) hk]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [synthFactorTerm_def]; split_ifs with hk
      · simp at hk
      · rw [show (⟨(Fin.natAdd 6 e).val - 6, by simp⟩ : Fin 5) = e from Fin.ext (by simp)]
  · rw [synthFactorTerm_def, synthFactorTerm_def]; split_ifs with hk
    · rw [hxy _ (by rw [synthFactorScope_def]; split_ifs; rfl)]
    · have hk1 := hxy ⟨k.val - 6, by omega⟩ (by rw [synthFactorScope_def]; split_ifs; left; rfl)
      have hk2 := hxy ⟨k.val - 5, by omega⟩ (by rw [synthFactorScope_def]; split_ifs; right; rfl)
      dsimp only
      rw [show (⟨k.val - 6, by omega⟩ : Fin 5).castSucc = ⟨k.val - 6, by omega⟩ from rfl,
        show (⟨k.val - 6, by omega⟩ : Fin 5).succ = ⟨k.val - 5, by omega⟩ from
          Fin.ext (by simp; omega), hk1, hk2]

/-- Two blocks are adjacent in `depGraph synthFactorScope` iff `|b - b'| = 1`. -/
theorem depGraph_synthFactorScope_adj (b b' : Fin 6) :
    (depGraph synthFactorScope).Adj b b' ↔ b.val + 1 = b'.val ∨ b'.val + 1 = b.val := by
  rw [depGraph_adj]; constructor
  · rintro ⟨hne, k, hk1, hk2⟩; rw [synthFactorScope_def] at hk1 hk2; split_ifs at hk1 hk2 with hk
    · rw [Set.mem_singleton_iff] at hk1 hk2; exact absurd (hk1.trans hk2.symm) hne
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk1 hk2
      rcases hk1 with rfl | rfl <;> rcases hk2 with h2 | h2 <;>
        (first | exact absurd h2.symm hne | (left; rw [h2]; simp; omega) |
          (right; rw [h2]; simp; omega))
  · intro hadj; refine ⟨by omega, ?_⟩; rcases hadj with h | h
    · let e : Fin 5 := ⟨b.val, by omega⟩
      exact ⟨Fin.natAdd 6 e, by rw [synthFactorScope_natAdd]; left; rfl, by
        rw [synthFactorScope_natAdd, show e.succ = b' from Fin.ext (by simp [e, h])]; right; rfl⟩
    · let e : Fin 5 := ⟨b'.val, by omega⟩
      exact ⟨Fin.natAdd 6 e, by rw [synthFactorScope_natAdd,
          show e.succ = b from Fin.ext (by simp [e, h])]; right; rfl,
        by rw [synthFactorScope_natAdd]; left; rfl⟩

/-- Proper 2-coloring `{0, 2, 4}` vs `{1, 3, 5}` of `depGraph synthFactorScope` (`κ = 2`). -/
def synthColoring : (depGraph synthFactorScope).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun b : Fin 6 ↦ ⟨b.val % 2, Nat.mod_lt b.val (by decide)⟩)
    fun hadj heq ↦ by
      rw [depGraph_synthFactorScope_adj] at hadj
      have hv := congrArg Fin.val heq; simp at hv; omega

/-- Explicit evaluation of `synthColoring`. -/
@[simp] theorem synthColoring_apply (b : Fin 6) :
    synthColoring b = ⟨b.val % 2, Nat.mod_lt b.val (by decide)⟩ := by rfl

/-- Color `0` consists precisely of blocks `{0, 2, 4}` (1-based `{1, 3, 5}`). -/
theorem synthColoring_eq_zero_iff (b : Fin 6) :
    synthColoring b = 0 ↔ b = 0 ∨ b = 2 ∨ b = 4 := by fin_cases b <;> decide

/-- Color `1` consists precisely of blocks `{1, 3, 5}` (1-based `{2, 4, 6}`). -/
theorem synthColoring_eq_one_iff (b : Fin 6) :
    synthColoring b = 1 ↔ b = 1 ∨ b = 3 ∨ b = 5 := by fin_cases b <;> decide

end TaskSpec

/-! ### 2. Exact Affine Conditional Score and Staleness Bound (`eq:synthetic-coefficient`) -/

section AffineScoreAndStaleness

/-- Sum of signed neighbor spin terms `∑_{r : |r - b| = 1} (1 - 2 x_{rj})`. -/
def synthNeighborCoeff (x : SynthState) (b : Fin 6) (j : Fin 8) : ℝ :=
  ∑ r : Fin 6, if r.val + 1 = b.val ∨ b.val + 1 = r.val then 1 - 2 * bitVal (x r j) else 0

/-- Definitional expansion of `synthNeighborCoeff`. -/
theorem synthNeighborCoeff_def (x : SynthState) (b : Fin 6) (j : Fin 8) :
    synthNeighborCoeff x b j = ∑ r : Fin 6,
      if r.val + 1 = b.val ∨ b.val + 1 = r.val then 1 - 2 * bitVal (x r j) else 0 := by rfl

/-- Exact conditional linear coefficient `A_{bj}(x)` (`eq:synthetic-coefficient`). -/
def synthCoeff (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState) (b : Fin 6) (j : Fin 8) : ℝ :=
  a b j * (1 - 2 * bitVal (t b j)) + w * synthNeighborCoeff x b j

/-- Definitional expansion of `synthCoeff`. -/
theorem synthCoeff_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState) (b : Fin 6)
    (j : Fin 8) : synthCoeff a w t x b j =
      a b j * (1 - 2 * bitVal (t b j)) + w * synthNeighborCoeff x b j := by rfl

/-- Exact anchored correction `h_{bj}(x) = A_{bj}(x) - a_{bj}(1 - 2 tilde_t_{bj})`. -/
def synthExactCorrCoeff (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t x : SynthState) (b : Fin 6)
    (j : Fin 8) : ℝ := synthCoeff a w t x b j - a b j * (1 - 2 * bitVal (tilde_t b j))

/-- Definitional expansion of `synthExactCorrCoeff`. -/
theorem synthExactCorrCoeff_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t x : SynthState)
    (b : Fin 6) (j : Fin 8) : synthExactCorrCoeff a w t tilde_t x b j =
      synthCoeff a w t x b j - a b j * (1 - 2 * bitVal (tilde_t b j)) := by rfl

/-- `synthExactCorrCoeff` decomposes into `synthTheta` plus the neighbor coupling term. -/
theorem synthExactCorrCoeff_eq_synthTheta_add (a : Fin 6 → Fin 8 → ℝ) (w : ℝ)
    (t tilde_t x : SynthState) (b : Fin 6) (j : Fin 8) : synthExactCorrCoeff a w t tilde_t x b j =
      synthTheta a t tilde_t b j + w * synthNeighborCoeff x b j := by
  rw [synthExactCorrCoeff_def, synthCoeff_def, synthTheta_def]; ring

private lemma synthNeighborCoeff_abs_le_deg (x : SynthState) (b : Fin 6) (j : Fin 8) :
    |synthNeighborCoeff x b j| ≤ (synthBlockDeg b : ℝ) := by
  rw [synthNeighborCoeff_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  have hdeg : (∑ r : Fin 6, if r.val + 1 = b.val ∨ b.val + 1 = r.val then (1 : ℕ) else 0) =
      synthBlockDeg b := by rw [synthBlockDeg_def]; revert b; decide
  simp_rw [show ∀ r : Fin 6, |if r.val + 1 = b.val ∨ b.val + 1 = r.val then
      1 - 2 * bitVal (x r j) else 0| = ((if r.val + 1 = b.val ∨ b.val + 1 = r.val then
      (1 : ℕ) else 0 : ℕ) : ℝ) from fun r ↦ by split_ifs <;> [cases x r j <;> norm_num; simp],
    ← Nat.cast_sum, hdeg]

private lemma edge_diff_eq (x : SynthState) (b : Fin 6) (u : Fin 8 → Bool) (j : Fin 8)
    (k : Fin 5) :
    |bitVal (blockUpdate x b u k.castSucc j) - bitVal (blockUpdate x b u k.succ j)| -
        |bitVal (x k.castSucc j) - bitVal (x k.succ j)| =
      (if k.castSucc = b then 1 - 2 * bitVal (x k.succ j) else if k.succ = b then
        1 - 2 * bitVal (x k.castSucc j) else 0) * (bitVal (u j) - bitVal (x b j)) := by
  by_cases h1 : k.castSucc = b
  · have h2 : k.succ ≠ b := fun h ↦ by have hv := congrArg Fin.val (h1.trans h.symm); simp at hv
    subst h1; simp [h2, abs_bitVal_sub_diff]
  · by_cases h2 : k.succ = b
    · subst h2; rw [blockUpdate_self, blockUpdate_of_ne x h1,
        abs_sub_comm (bitVal (x k.castSucc j)), abs_sub_comm (bitVal (x k.castSucc j)),
        abs_bitVal_sub_diff]; simp [h1]
    · simp [h1, h2]

private lemma pathCoupling_blockUpdate_sub (w : ℝ) (x : SynthState) (b : Fin 6)
    (u : Fin 8 → Bool) : pathCoupling w (blockUpdate x b u) - pathCoupling w x =
      ∑ j : Fin 8, (w * synthNeighborCoeff x b j) * (bitVal (u j) - bitVal (x b j)) := by
  rw [pathCoupling_def, pathCoupling_def, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [edge_diff_eq, ← Finset.sum_mul, mul_assoc]
  refine congrArg (w * ·) (congrArg (· * (bitVal (u j) - bitVal (x b j))) ?_)
  rw [synthNeighborCoeff_def]; fin_cases b <;> simp [Fin.sum_univ_five, Fin.sum_univ_six]

/-- Exact affine representation of `condChange` (`app:synthetic-correction`). -/
theorem synth_condChange_eq_affine (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState)
    (b : Fin 6) (u : Fin 8 → Bool) : condChange (synthGlobalLoss a w t) x b u =
      ∑ j : Fin 8, synthCoeff a w t x b j * (bitVal (u j) - bitVal (x b j)) := by
  rw [condChange_def, synthGlobalLoss_def, synthGlobalLoss_def]
  have hunary : (∑ b' : Fin 6, ∑ j : Fin 8, a b' j * |bitVal (blockUpdate x b u b' j) -
        bitVal (t b' j)|) - (∑ b' : Fin 6, ∑ j : Fin 8, a b' j * |bitVal (x b' j) -
        bitVal (t b' j)|) =
      ∑ j : Fin 8, a b j * (1 - 2 * bitVal (t b j)) * (bitVal (u j) - bitVal (x b j)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b (fun b' _ hb' ↦ by
        rw [sub_eq_zero]; exact Finset.sum_congr rfl fun j _ ↦ by rw [blockUpdate_of_ne x hb'])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [blockUpdate_self, ← mul_sub, abs_bitVal_sub_diff, mul_assoc]
  have hpc := pathCoupling_blockUpdate_sub w x b u
  simp_rw [synthCoeff_def, add_mul, Finset.sum_add_distrib]; linarith

/-- Exact affine representation of `exactCorrection` (`app:synthetic-correction`). -/
theorem synth_exactCorrection_eq_affine (a : Fin 6 → Fin 8 → ℝ) (w : ℝ)
    (t tilde_t x : SynthState) (b : Fin 6) (u : Fin 8 → Bool) :
    exactCorrection (synthGlobalLoss a w t) (synthLocalLoss a tilde_t) b u x =
      ∑ j : Fin 8, synthExactCorrCoeff a w t tilde_t x b j * (bitVal (u j) - bitVal (x b j)) := by
  rw [exactCorrection_def, synth_condChange_eq_affine, synthLocalLoss_def, synthLocalLoss_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [synthExactCorrCoeff_def, ← mul_sub, abs_bitVal_sub_diff]; ring

/-- Exact `ϑ = synthTheta a t tilde_t` recovers `exactCorrection`. -/
theorem synth_binaryLearnedCorrection_exact (a : Fin 6 → Fin 8 → ℝ) (w : ℝ)
    (t tilde_t x : SynthState) (b : Fin 6) (u : Fin 8 → Bool) :
    binaryLearnedCorrection (d := synthDim) (pathCoupling w) (synthTheta a t tilde_t) b u x =
      exactCorrection (synthGlobalLoss a w t) (synthLocalLoss a tilde_t) b u x := by
  rw [binaryLearnedCorrection_def]
  exact (exactCorrection_eq_of_binaryCoordModel (synth_binaryCoordModel a w t tilde_t) b u x).symm

/-- Stale correction evaluated at neighbor state `z` and reanchored at `x b`. -/
def synthStaleCorrection (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t z x : SynthState)
    (b : Fin 6) (u : Fin 8 → Bool) : ℝ :=
  ∑ j : Fin 8, synthExactCorrCoeff a w t tilde_t z b j * (bitVal (u j) - bitVal (x b j))

/-- Definitional expansion of `synthStaleCorrection`. -/
theorem synthStaleCorrection_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t z x : SynthState)
    (b : Fin 6) (u : Fin 8 → Bool) : synthStaleCorrection a w t tilde_t z x b u = ∑ j : Fin 8,
      synthExactCorrCoeff a w t tilde_t z b j * (bitVal (u j) - bitVal (x b j)) := by rfl

/-- Staleness error bound (`app:synthetic-assumptions`): `≤ 2w ∑_{r ~ b} ‖z_r - x_r‖₁`. -/
theorem synth_staleness_error_le (a : Fin 6 → Fin 8 → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (t tilde_t z x : SynthState) (b : Fin 6) (u : Fin 8 → Bool) :
    |synthStaleCorrection a w t tilde_t z x b u -
        exactCorrection (synthGlobalLoss a w t) (synthLocalLoss a tilde_t) b u x| ≤
      2 * w * ∑ r : Fin 6, if r.val + 1 = b.val ∨ b.val + 1 = r.val then
        ∑ j : Fin 8, |bitVal (z r j) - bitVal (x r j)| else 0 := by
  rw [synthStaleCorrection_def, synth_exactCorrection_eq_affine, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun j ↦ 2 * w *
      ∑ r : Fin 6, if r.val + 1 = b.val ∨ b.val + 1 = r.val then
        |bitVal (z r j) - bitVal (x r j)| else 0) fun j _ ↦ ?_).trans_eq ?_)
  · rw [← sub_mul, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_bitVal_sub_le_one _ _)).trans ?_
    rw [synthExactCorrCoeff_eq_synthTheta_add, synthExactCorrCoeff_eq_synthTheta_add,
      synthNeighborCoeff_def, synthNeighborCoeff_def, add_sub_add_left_eq_sub, ← mul_sub,
      abs_mul, abs_of_nonneg hw, ← Finset.sum_sub_distrib, mul_comm 2 w, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hw
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    split_ifs <;> [cases z r j <;> cases x r j <;> norm_num; simp]
  · rw [← Finset.mul_sum, Finset.sum_comm]
    exact congrArg (2 * w * ·) (Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp)

end AffineScoreAndStaleness

/-! ### 3. Coordinate Solver Contraction (`ρ_b = π_b / 8`, `eq:synthetic-q`) -/

section CoordSolver

/-- Affine block surrogate `∑ j A_j (u_j - x_{b,j})` (`app:synthetic-correction`). -/
def affineScore (A : Fin 8 → ℝ) (x_b u : Fin 8 → Bool) : ℝ :=
  ∑ j : Fin 8, A j * (bitVal (u j) - bitVal (x_b j))

/-- Definitional expansion of `affineScore`. -/
theorem affineScore_def (A : Fin 8 → ℝ) (x_b u : Fin 8 → Bool) :
    affineScore A x_b u = ∑ j : Fin 8, A j * (bitVal (u j) - bitVal (x_b j)) := by rfl

/-- Evaluating `affineScore` at `x_b` gives `0`. -/
@[simp] theorem affineScore_self (A : Fin 8 → ℝ) (x_b : Fin 8 → Bool) :
    affineScore A x_b x_b = 0 := by simp [affineScore_def]

/-- Minimum of `affineScore A x_b` over `Fin 8 → Bool`. -/
theorem affineMin_eq (A : Fin 8 → ℝ) (x_b : Fin 8 → Bool) :
    ⨅ v : Fin 8 → Bool, affineScore A x_b v =
      ∑ j : Fin 8, (min 0 (A j) - A j * bitVal (x_b j)) := by
  classical
  refine le_antisymm ((ciInf_le (Set.finite_range _).bddBelow fun j ↦
      if A j < 0 then true else false).trans_eq ?_) (le_ciInf fun v ↦ ?_)
  · rw [affineScore_def]; exact Finset.sum_congr rfl fun j _ ↦ (by
      split_ifs with hlt <;> simp [hlt, le_of_lt, not_lt.mp]; ring)
  · rw [affineScore_def]; exact Finset.sum_le_sum fun j _ ↦ by
      cases v j <;> simp only [bitVal_false, bitVal_true] <;>
        linarith [min_le_left (0 : ℝ) (A j), min_le_right (0 : ℝ) (A j)]

/-- Suboptimality gap `affineScore A x_b u - inf_v affineScore A x_b v`. -/
noncomputable def affineGap (A : Fin 8 → ℝ) (x_b u : Fin 8 → Bool) : ℝ :=
  affineScore A x_b u - ⨅ v : Fin 8 → Bool, affineScore A x_b v

/-- Definitional expansion of `affineGap`. -/
theorem affineGap_def (A : Fin 8 → ℝ) (x_b u : Fin 8 → Bool) :
    affineGap A x_b u = affineScore A x_b u - ⨅ v : Fin 8 → Bool, affineScore A x_b v := by rfl

/-- Coordinatewise decomposition of `affineGap`. -/
theorem affineGap_eq (A : Fin 8 → ℝ) (x_b u : Fin 8 → Bool) :
    affineGap A x_b u = ∑ j : Fin 8, (A j * bitVal (u j) - min 0 (A j)) := by
  rw [affineGap_def, affineScore_def, affineMin_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- One private greedy coordinate step: if `active`, set coordinate `j` to `A j < 0`. -/
noncomputable def coordFlipStep (A : Fin 8 → ℝ) (u : Fin 8 → Bool) (j : Fin 8)
    (active : Bool) : Fin 8 → Bool := fun j' ↦
  if active ∧ j' = j then @ite Bool (A j < 0) (Classical.propDecidable _) true false else u j'

/-- Definitional expansion of `coordFlipStep`. -/
theorem coordFlipStep_def (A : Fin 8 → ℝ) (u : Fin 8 → Bool) (j : Fin 8) (active : Bool) :
    coordFlipStep A u j active = fun j' ↦ if active ∧ j' = j then
      @ite Bool (A j < 0) (Classical.propDecidable _) true false else u j' := by rfl

/-- Inactive steps leave `u` unchanged. -/
@[simp] theorem coordFlipStep_false (A : Fin 8 → ℝ) (u : Fin 8 → Bool) (j : Fin 8) :
    coordFlipStep A u j false = u := by ext j'; simp [coordFlipStep_def]

/-- Active steps set coordinate `j` to its optimal greedy bit. -/
theorem coordFlipStep_true_self_mul (A : Fin 8 → ℝ) (u : Fin 8 → Bool) (j : Fin 8) :
    A j * bitVal (coordFlipStep A u j true j) = min 0 (A j) := by
  rw [coordFlipStep_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
  by_cases hlt : A j < 0 <;> simp [hlt, le_of_lt, not_lt.mp]

/-- Active steps preserve every coordinate `j' ≠ j`. -/
@[simp] theorem coordFlipStep_true_of_ne (A : Fin 8 → ℝ) (u : Fin 8 → Bool) {j j' : Fin 8}
    (hj : j' ≠ j) : coordFlipStep A u j true j' = u j' := by rw [coordFlipStep_def]; simp [hj]

private lemma affineGap_coordFlipStep_true (A : Fin 8 → ℝ) (x_b u : Fin 8 → Bool) (j : Fin 8) :
    affineGap A x_b (coordFlipStep A u j true) =
      affineGap A x_b u - (A j * bitVal (u j) - min 0 (A j)) := by
  have hs : (∑ j' ∈ Finset.univ.erase j, (A j' * bitVal (coordFlipStep A u j true j') -
      min 0 (A j'))) = ∑ j' ∈ Finset.univ.erase j, (A j' * bitVal (u j') - min 0 (A j')) :=
    Finset.sum_congr rfl fun j' hj' ↦ by
      rw [coordFlipStep_true_of_ne A u (Finset.ne_of_mem_erase hj')]
  rw [affineGap_eq, affineGap_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun j' ↦ A j' * bitVal (u j') - min 0 (A j'))
      (Finset.mem_univ j), coordFlipStep_true_self_mul, sub_self, zero_add, hs]; ring

/-- One-step `PMF (Fin 8 × Bool)` choosing `j` uniformly (`1 / 8`) and active with prob `π`. -/
noncomputable def coordStepPMF (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) : PMF (Fin 8 × Bool) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (if p.2 then π / 8 else (1 - π) / 8)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by split_ifs <;> linarith), show (∑ p :
      Fin 8 × Bool, if p.2 then π / 8 else (1 - π) / 8) = 1 from (by
        rw [Fintype.sum_prod_type]; simp; ring), ENNReal.ofReal_one])

/-- Probability value of `coordStepPMF`. -/
@[simp] theorem coordStepPMF_apply (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (p : Fin 8 × Bool) :
    coordStepPMF π hπ0 hπ1 p = ENNReal.ofReal (if p.2 then π / 8 else (1 - π) / 8) := by
  rw [coordStepPMF, PMF.ofFintype_apply]

/-- One-step Markov kernel on `Fin 8 → Bool` induced by `coordStepPMF` and `coordFlipStep`. -/
noncomputable def coordStepKernel (A : Fin 8 → ℝ) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (u : Fin 8 → Bool) : PMF (Fin 8 → Bool) :=
  (coordStepPMF π hπ0 hπ1).map fun p ↦ coordFlipStep A u p.1 p.2

/-- Definitional expansion of `coordStepKernel`. -/
theorem coordStepKernel_def (A : Fin 8 → ℝ) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (u : Fin 8 → Bool) : coordStepKernel A π hπ0 hπ1 u =
      (coordStepPMF π hπ0 hπ1).map fun p ↦ coordFlipStep A u p.1 p.2 := by rfl

/-- `H`-step Markov chain `PMF` of the randomized greedy coordinate solver starting at `u₀`. -/
noncomputable def coordChainPMF (A : Fin 8 → ℝ) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (u₀ : Fin 8 → Bool) : ℕ → PMF (Fin 8 → Bool)
  | 0 => PMF.pure u₀
  | H + 1 => (coordChainPMF A π hπ0 hπ1 u₀ H).bind (coordStepKernel A π hπ0 hπ1)

/-- Base step of `coordChainPMF`. -/
@[simp] theorem coordChainPMF_zero (A : Fin 8 → ℝ) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (u₀ : Fin 8 → Bool) : coordChainPMF A π hπ0 hπ1 u₀ 0 = PMF.pure u₀ := by simp [coordChainPMF]

/-- Inductive step of `coordChainPMF`. -/
theorem coordChainPMF_succ (A : Fin 8 → ℝ) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (u₀ : Fin 8 → Bool) (H : ℕ) : coordChainPMF A π hπ0 hπ1 u₀ (H + 1) =
      (coordChainPMF A π hπ0 hπ1 u₀ H).bind (coordStepKernel A π hπ0 hπ1) := by
  simp [coordChainPMF]

private lemma integral_pmf_map_eq_sum {α β : Type*} [Fintype α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (g : α → β) (f : β → ℝ) :
    ∫ b, f b ∂(p.map g).toMeasure = ∑ a : α, (p a).toReal * f (g a) := by
  have : Fintype β := Fintype.ofFinite β
  classical
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, show ∀ b : β, ((p.map g) b).toReal =
      ∑ a : α, if b = g a then (p a).toReal else 0 from fun b ↦ (by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> simp [PMF.apply_ne_top]]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp), Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [show (∑ b : β, (if b = g a then (p a).toReal else 0) * f b) = ∑ b : β, if b = g a then
      (p a).toReal * f b else 0 from Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp,
      Finset.sum_ite_eq']; simp

private lemma integral_pmf_bind_eq_sum {α β : Type*} [Fintype α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (k : α → PMF β) (f : β → ℝ) :
    ∫ b, f b ∂(p.bind k).toMeasure = ∑ a : α, (p a).toReal * ∫ b, f b ∂(k a).toMeasure := by
  have : Fintype β := Fintype.ofFinite β; rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, show ∀ b : β, ((p.bind k) b).toReal =
      ∑ a : α, (p a).toReal * (k a b).toReal from fun b ↦ (by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (k a) b)]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul), Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [PMF.integral_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_eq_mul]; ring

/-- One-step contraction of `affineGap` under `coordStepKernel` (`ρ = π / 8`). -/
theorem coordSolver_one_step_contraction (A : Fin 8 → ℝ) (x_b u₀ : Fin 8 → Bool) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ∫ u₁, affineGap A x_b u₁ ∂(coordStepKernel A π hπ0 hπ1 u₀).toMeasure =
      (1 - π / 8) * affineGap A x_b u₀ := by
  rw [coordStepKernel_def, integral_pmf_map_eq_sum, Fintype.sum_prod_type]
  rw [show (∑ j : Fin 8, ∑ b : Bool, (coordStepPMF π hπ0 hπ1 (j, b)).toReal *
        affineGap A x_b (coordFlipStep A u₀ j b)) = ∑ j : Fin 8, ((1 / 8 : ℝ) * affineGap A x_b u₀
        - (π / 8) * (A j * bitVal (u₀ j) - min 0 (A j))) from (Finset.sum_congr rfl fun j _ ↦ by
      rw [Fintype.sum_bool, coordStepPMF_apply, coordStepPMF_apply]
      simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ π / 8), ENNReal.toReal_ofReal
        (by linarith : 0 ≤ (1 - π) / 8), affineGap_coordFlipStep_true]; ring),
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← affineGap_eq A x_b u₀]
  simp; ring

/-- `H`-step contraction of `affineGap` under `coordChainPMF` (`eq:synthetic-q`). -/
theorem coordSolver_H_step_contraction_general (A : Fin 8 → ℝ) (x_b u₀ : Fin 8 → Bool) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (H : ℕ) :
    ∫ u, affineGap A x_b u ∂(coordChainPMF A π hπ0 hπ1 u₀ H).toMeasure =
      (1 - π / 8) ^ H * affineGap A x_b u₀ := by
  induction H with
  | zero =>
    rw [coordChainPMF_zero, PMF.integral_eq_sum]; simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  | succ H ih =>
    rw [coordChainPMF_succ, integral_pmf_bind_eq_sum]
    simp_rw [coordSolver_one_step_contraction A x_b _ π hπ0 hπ1]
    rw [show (1 - π / 8) ^ (H + 1) * affineGap A x_b u₀ =
      (1 - π / 8) * ((1 - π / 8) ^ H * affineGap A x_b u₀) from by ring, ← ih,
      PMF.integral_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_eq_mul]; ring

/-- Starting at `x_b`, `H` private steps contract `affineScore` by `(1 - π / 8)^H`. -/
theorem coordSolver_H_step_contraction (A : Fin 8 → ℝ) (x_b : Fin 8 → Bool) (π : ℝ) (hπ0 : 0 ≤ π)
    (hπ1 : π ≤ 1) (H : ℕ) :
    ∫ u, (affineScore A x_b u - ⨅ v : Fin 8 → Bool, affineScore A x_b v)
        ∂(coordChainPMF A π hπ0 hπ1 x_b H).toMeasure =
      (1 - π / 8) ^ H * (0 - ⨅ v : Fin 8 → Bool, affineScore A x_b v) := by
  simpa only [affineGap_def, affineScore_self] using
    coordSolver_H_step_contraction_general A x_b x_b π hπ0 hπ1 H

/-- Coordinate-solver contraction rate `ρ_b = π_b / 8` (`eq:synthetic-q`). -/
noncomputable def synthRho (b : Fin 6) : ℝ := synthActivity b / 8

/-- Definitional expansion of `synthRho`. -/
theorem synthRho_def (b : Fin 6) : synthRho b = synthActivity b / 8 := by rfl

/-- Every block rate satisfies `0 < ρ_b < 1`. -/
theorem synthRho_pos_lt_one (b : Fin 6) : 0 < synthRho b ∧ synthRho b < 1 := by
  rw [synthRho_def]
  exact ⟨by linarith [synthActivity_pos b], by linarith [synthActivity_le_one b]⟩

/-- Minimum coordinate contraction rate `ρ_min = 1 / 16` (`eq:synthetic-q`). -/
theorem synthRho_min : Finset.univ.inf' Finset.univ_nonempty synthRho = 1 / 16 :=
  le_antisymm ((Finset.inf'_le synthRho (Finset.mem_univ (0 : Fin 6))).trans_eq
      (by rw [synthRho_def, synthActivity_def]; norm_num))
    (Finset.le_inf' _ _ fun b _ ↦ by
      rw [synthRho_def, synthActivity_def]; fin_cases b <;> norm_num)

/-- Worst-block `H`-step contraction fraction `q(H) = 1 - (1 - 1 / 16)^H` (`eq:synthetic-q`). -/
theorem minLocalRate_synthRho (H : ℕ) : minLocalRate synthRho H = 1 - (1 - 1 / 16 : ℝ) ^ H := by
  rw [minLocalRate_def]
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 6))).trans_eq
      (by rw [localRate_def, synthRho_def, synthActivity_def]; norm_num))
    (Finset.le_inf' _ _ fun b _ ↦ ?_)
  rw [localRate_def, synthRho_def]
  have hle : 1 / 16 ≤ synthActivity b / 8 := by
    rw [← synthRho_def, ← synthRho_min]; exact Finset.inf'_le synthRho (Finset.mem_univ b)
  linarith [pow_le_pow_left₀ (by linarith [synthActivity_le_one b]) (by linarith :
    1 - synthActivity b / 8 ≤ 1 - 1 / 16) H]

/-- Learned linear score coefficient `Ahat_{bj}(x)` for `binaryLearnedCorrection`. -/
def synthLearnedCoeff (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (tilde_t : SynthState)
    (θhat : Fin 6 → Fin 8 → ℝ) (x : SynthState) (b : Fin 6) (j : Fin 8) : ℝ :=
  a b j * (1 - 2 * bitVal (tilde_t b j)) + θhat b j + w * synthNeighborCoeff x b j

/-- Definitional expansion of `synthLearnedCoeff`. -/
theorem synthLearnedCoeff_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (tilde_t : SynthState)
    (θhat : Fin 6 → Fin 8 → ℝ) (x : SynthState) (b : Fin 6) (j : Fin 8) :
    synthLearnedCoeff a w tilde_t θhat x b j =
      a b j * (1 - 2 * bitVal (tilde_t b j)) + θhat b j + w * synthNeighborCoeff x b j := by rfl

/-- When `θhat = synthTheta a t tilde_t`, `synthLearnedCoeff` equals `synthCoeff`. -/
theorem synthLearnedCoeff_exact (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t : SynthState)
    (x : SynthState) (b : Fin 6) (j : Fin 8) :
    synthLearnedCoeff a w tilde_t (synthTheta a t tilde_t) x b j = synthCoeff a w t x b j := by
  rw [synthLearnedCoeff_def, synthTheta_def, synthCoeff_def]; ring

/-- `surrogateChange` of `binaryLearnedCorrection` equals `affineScore` at `synthLearnedCoeff`. -/
theorem surrogateChange_binaryLearnedCorrection_eq (a : Fin 6 → Fin 8 → ℝ) (w : ℝ)
    (tilde_t : SynthState) (θhat : Fin 6 → Fin 8 → ℝ) (b : Fin 6) (u : Fin 8 → Bool)
    (x : SynthState) : surrogateChange (synthLocalLoss a tilde_t) (binaryLearnedCorrection
      (d := synthDim) (pathCoupling w) θhat) b u x =
      affineScore (synthLearnedCoeff a w tilde_t θhat x b) (x b) u := by
  rw [surrogateChange_def, synthLocalLoss_def, synthLocalLoss_def, binaryLearnedCorrection_def,
    pathCoupling_blockUpdate_sub, affineScore_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← mul_sub, abs_bitVal_sub_diff, synthLearnedCoeff_def]; ring

/-- `surrogateMin` of `binaryLearnedCorrection` equals the infimum of `affineScore`. -/
theorem surrogateMin_binaryLearnedCorrection_eq (a : Fin 6 → Fin 8 → ℝ) (w : ℝ)
    (tilde_t : SynthState) (θhat : Fin 6 → Fin 8 → ℝ) (b : Fin 6) (x : SynthState) :
    surrogateMin (synthLocalLoss a tilde_t) (binaryLearnedCorrection (d := synthDim)
      (pathCoupling w) θhat) b x =
      ⨅ u : Fin 8 → Bool, affineScore (synthLearnedCoeff a w tilde_t θhat x b) (x b) u := by
  rw [surrogateMin_def]
  exact iInf_congr fun u ↦ surrogateChange_binaryLearnedCorrection_eq a w tilde_t θhat b u x

/-- Conditional `coordChainPMF` law yields `CondLocalContraction` (`ass:local`) at `synthRho`. -/
theorem synth_condLocalContraction_of_law {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ] (a : Fin 6 → Fin 8 → ℝ)
    (w : ℝ) (tilde_t : SynthState) {x U_prop : Ω → SynthState} {θhat : Ω → Fin 6 → Fin 8 → ℝ}
    {H : ℕ} (hH : 0 < H) (hx : DiscreteMeasurable m x) (hUprop : DiscreteMeasurable mΩ U_prop)
    (hθ_sm : ∀ b j, StronglyMeasurable[m] (fun ω ↦ θhat ω b j))
    (hθ_int : ∀ b j, Integrable (fun ω ↦ θhat ω b j) ℙ) (hlaw : ∀ b (u : Fin 8 → Bool),
      ℙ[(fun ω' ↦ if U_prop ω' b = u then (1 : ℝ) else 0) | m] =ᵐ[ℙ]
        fun ω ↦ (coordChainPMF (synthLearnedCoeff a w tilde_t (θhat ω) (x ω) b) (synthActivity b)
          (synthActivity_pos b).le (synthActivity_le_one b) (x ω b) H u).toReal) :
    CondLocalContraction (m := m) ℙ (synthLocalLoss a tilde_t) x U_prop
      (fun ω ↦ binaryLearnedCorrection (d := synthDim) (pathCoupling w) (θhat ω))
      synthRho H := by
  rw [condLocalContraction_iff]; refine ⟨synthRho_pos_lt_one, hH, fun b ↦ ?_⟩
  let Rhat : Ω → ∀ b', (Fin 8 → Bool) → SynthState → ℝ :=
    fun ω ↦ binaryLearnedCorrection (d := synthDim) (pathCoupling w) (θhat ω)
  have hR_sm : ∀ b' u y, StronglyMeasurable[m] (fun ω ↦ Rhat ω b' u y) := fun b' u y ↦ by
    simp_rw [Rhat, binaryLearnedCorrection_def]; exact stronglyMeasurable_const.add
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hθ_sm b' j).mul stronglyMeasurable_const)
  have hR_int : ∀ b' u y, Integrable (fun ω ↦ Rhat ω b' u y) ℙ := fun b' u y ↦ by
    simp_rw [Rhat, binaryLearnedCorrection_def]; exact (integrable_const _).add
      (integrable_finsetSum Finset.univ fun j _ ↦ (hθ_int b' j).mul_const _)
  let L := synthLocalLoss a tilde_t
  let g := fun u ω ↦ surrogateChange L (Rhat ω) b u (x ω) - surrogateMin L (Rhat ω) b (x ω)
  let ind := fun u ω ↦ if U_prop ω b = u then (1 : ℝ) else 0
  have hU_dm := discreteMeasurable_comp le_rfl hUprop (fun y : SynthState ↦ y b)
  have hprod_int : ∀ u, Integrable (g u * ind u) ℙ := fun u ↦
    ((integrable_surrogateChange_eval hm L hx hR_int b u).sub
      (integrable_surrogateMin hm L hx hR_int b)).mul_bdd (c := (1 : ℝ))
      (hU_dm.stronglyMeasurable_comp (fun v ↦ if v = u then (1 : ℝ) else 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [ind]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hce_sum : ℙ[(fun ω ↦ g (U_prop ω b) ω) | m] =ᵐ[ℙ] ∑ u, ℙ[g u * ind u | m] :=
    (show (fun ω ↦ g (U_prop ω b) ω) = ∑ u, g u * ind u from funext fun ω ↦ by
      simp only [Finset.sum_apply, Pi.mul_apply, ind]
      exact ((Finset.sum_eq_single (U_prop ω b) (fun u _ hu ↦ by simp [hu.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [g])).symm) ▸
      condExp_finsetSum (fun u _ ↦ hprod_int u) m
  have hce_pull : ∀ᵐ ω ∂ℙ, ∀ u, ℙ[g u * ind u | m] ω = g u ω * ℙ[ind u | m] ω :=
    ae_all_iff.mpr fun u ↦ condExp_mul_of_stronglyMeasurable_left
      ((stronglyMeasurable_surrogateChange_eval L hx hR_sm b u).sub
        (stronglyMeasurable_surrogateMin L hx hR_sm b)) (hprod_int u)
      (hU_dm.integrable_comp le_rfl (fun v ↦ if v = u then (1 : ℝ) else 0))
  filter_upwards [hce_sum, hce_pull, ae_all_iff.mpr (hlaw b)] with ω hsumω hpullω hlawω
  simp only [Finset.sum_apply] at hsumω; dsimp only [g] at hsumω; rw [hsumω]
  have hrw : (∑ u : Fin 8 → Bool, ℙ[g u * ind u | m] ω) =
      ∫ u, (affineScore (synthLearnedCoeff a w tilde_t (θhat ω) (x ω) b) (x ω b) u - ⨅ v,
        affineScore (synthLearnedCoeff a w tilde_t (θhat ω) (x ω) b) (x ω b) v)
        ∂(coordChainPMF (synthLearnedCoeff a w tilde_t (θhat ω) (x ω) b) (synthActivity b)
          (synthActivity_pos b).le (synthActivity_le_one b) (x ω b) H).toMeasure := by
    rw [PMF.integral_eq_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hpullω u, hlawω u, mul_comm, smul_eq_mul]; dsimp only [g, Rhat, L]
    rw [surrogateChange_binaryLearnedCorrection_eq, surrogateMin_binaryLearnedCorrection_eq]
  rw [hrw, coordSolver_H_step_contraction, ← synthRho_def,
    ← surrogateMin_binaryLearnedCorrection_eq a w tilde_t (θhat ω) b (x ω)]

end CoordSolver

/-! ### 4. Diagonal Dominance, Feature Separability, Bias Threshold, and Stopping -/

section GeometryBiasAndStop

private lemma sum_w_deg_wrong_eq (w : ℝ) (x t : SynthState) :
    (∑ b : Fin 6, ∑ j : Fin 8, (w * (synthBlockDeg b : ℝ)) *
        |bitVal (x b j) - bitVal (t b j)|) = w * ∑ k : Fin 5, ∑ j : Fin 8,
      (|bitVal (x k.castSucc j) - bitVal (t k.castSucc j)| +
        |bitVal (x k.succ j) - bitVal (t k.succ j)|) := by
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.sum_univ_five, Fin.sum_univ_six, synthBlockDeg_def]; norm_num; ring

private lemma synthGlobalLoss_sub_eq (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState) :
    synthGlobalLoss a w t x - synthGlobalLoss a w t t =
      (∑ b : Fin 6, ∑ j : Fin 8, a b j * |bitVal (x b j) - bitVal (t b j)|) +
        w * ((∑ k : Fin 5, ∑ j : Fin 8, |bitVal (x k.castSucc j) - bitVal (x k.succ j)|) -
          ∑ k : Fin 5, ∑ j : Fin 8, |bitVal (t k.castSucc j) - bitVal (t k.succ j)|) := by
  rw [synthGlobalLoss_def, synthGlobalLoss_def, pathCoupling_def, pathCoupling_def]; simp; ring

private lemma abs_pathCoupling_sub_le (x t : SynthState) :
    |(∑ k : Fin 5, ∑ j : Fin 8, |bitVal (x k.castSucc j) - bitVal (x k.succ j)|) -
        (∑ k : Fin 5, ∑ j : Fin 8, |bitVal (t k.castSucc j) - bitVal (t k.succ j)|)| ≤
      ∑ k : Fin 5, ∑ j : Fin 8, (|bitVal (x k.castSucc j) - bitVal (t k.castSucc j)| +
        |bitVal (x k.succ j) - bitVal (t k.succ j)|) := by
  simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      cases x k.castSucc j <;> cases x k.succ j <;> cases t k.castSucc j <;>
        cases t k.succ j <;> norm_num))

/-- Lower bound `F(x) - F(t) ≥ ∑_{b,j} (a_{bj} - w deg(b)) |x_{bj} - t_{bj}|`. -/
theorem synthGlobalLoss_diff_ge (a : Fin 6 → Fin 8 → ℝ) {w : ℝ} (hw : 0 ≤ w) (t x : SynthState) :
    ∑ b : Fin 6, ∑ j : Fin 8, (a b j - w * (synthBlockDeg b : ℝ)) *
        |bitVal (x b j) - bitVal (t b j)| ≤
      synthGlobalLoss a w t x - synthGlobalLoss a w t t := by
  rw [synthGlobalLoss_sub_eq]; simp_rw [sub_mul, Finset.sum_sub_distrib, sum_w_deg_wrong_eq]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (abs_pathCoupling_sub_le x t)).1 hw]

/-- Upper bound `F(x) - F(t) ≤ ∑_{b,j} (a_{bj} + w deg(b)) |x_{bj} - t_{bj}|`. -/
theorem synthGlobalLoss_diff_le (a : Fin 6 → Fin 8 → ℝ) {w : ℝ} (hw : 0 ≤ w) (t x : SynthState) :
    synthGlobalLoss a w t x - synthGlobalLoss a w t t ≤ ∑ b : Fin 6, ∑ j : Fin 8,
      (a b j + w * (synthBlockDeg b : ℝ)) * |bitVal (x b j) - bitVal (t b j)| := by
  rw [synthGlobalLoss_sub_eq]; simp_rw [add_mul, Finset.sum_add_distrib, sum_w_deg_wrong_eq]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (abs_pathCoupling_sub_le x t)).2 hw]

/-- Under diagonal dominance `w deg(b) < a_{bj}`, `t` is the unique strict global minimizer. -/
theorem synthGlobalLoss_strict_min_at_target {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) {t x : SynthState} (hne : x ≠ t) :
    synthGlobalLoss a w t t < synthGlobalLoss a w t x := by
  obtain ⟨b₀, j₀, hbj⟩ : ∃ b j, x b j ≠ t b j := by
    by_contra h; push Not at h; exact hne (funext fun b ↦ funext fun j ↦ h b j)
  have hnn : ∀ b j, 0 ≤ (a b j - w * (synthBlockDeg b : ℝ)) * |bitVal (x b j) - bitVal (t b j)| :=
    fun b j ↦ mul_nonneg (sub_pos.mpr (hdom b j)).le (abs_nonneg _)
  have hpos : 0 < (a b₀ j₀ - w * (synthBlockDeg b₀ : ℝ)) *
      |bitVal (x b₀ j₀) - bitVal (t b₀ j₀)| := by
    rw [abs_bitVal_sub_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hbj, mul_one]
    exact sub_pos.mpr (hdom b₀ j₀)
  linarith [synthGlobalLoss_diff_ge a hw t x, Finset.sum_pos' (fun b _ ↦ Finset.sum_nonneg
    fun j _ ↦ hnn b j) ⟨b₀, Finset.mem_univ b₀,
    Finset.sum_pos' (fun j _ ↦ hnn b₀ j) ⟨j₀, Finset.mem_univ j₀, hpos⟩⟩]

/-- Under diagonal dominance, `globalMin (synthGlobalLoss a w t) = synthGlobalLoss a w t t`. -/
theorem globalMin_synthGlobalLoss_eq {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) (t : SynthState) :
    globalMin (synthGlobalLoss a w t) = synthGlobalLoss a w t t :=
  le_antisymm (globalMin_le _ t) (le_globalMin fun x ↦ by
    by_cases h : x = t <;> [rw [h]; exact (synthGlobalLoss_strict_min_at_target hw hdom h).le])

/-- Gap upper bound `Δ(x) ≤ ∑_{b,j} (a_{bj} + w deg(b)) |x_{bj} - t_{bj}|`. -/
theorem synth_gap_le {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) (t x : SynthState) :
    gap (synthGlobalLoss a w t) x ≤ ∑ b : Fin 6, ∑ j : Fin 8,
      (a b j + w * (synthBlockDeg b : ℝ)) * |bitVal (x b j) - bitVal (t b j)| := by
  rw [gap_def, globalMin_synthGlobalLoss_eq hw hdom t]; exact synthGlobalLoss_diff_le a hw t x

/-- Diagonal-dominance constant `μ_dom = min_{b,j} (a_{bj} - w deg(b)) / (a_{bj} + w deg(b))`. -/
noncomputable def muDom (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Fin 6 × Fin 8 ↦
    (a p.1 p.2 - w * (synthBlockDeg p.1 : ℝ)) / (a p.1 p.2 + w * (synthBlockDeg p.1 : ℝ))

/-- Definitional expansion of `muDom`. -/
theorem muDom_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) : muDom a w =
    Finset.univ.inf' Finset.univ_nonempty fun p : Fin 6 × Fin 8 ↦
      (a p.1 p.2 - w * (synthBlockDeg p.1 : ℝ)) / (a p.1 p.2 + w * (synthBlockDeg p.1 : ℝ)) := by
  rfl

/-- `0 < muDom a w` under diagonal dominance. -/
theorem muDom_pos {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) : 0 < muDom a w := by
  rw [muDom_def, Finset.lt_inf'_iff]; intro p _
  have hc := mul_nonneg hw (Nat.cast_nonneg (synthBlockDeg p.1))
  exact div_pos (sub_pos.mpr (hdom p.1 p.2)) (by linarith [hdom p.1 p.2])

/-- `muDom a w ≤ 1` under diagonal dominance. -/
theorem muDom_le_one {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) : muDom a w ≤ 1 := by
  rw [muDom_def]; refine (Finset.inf'_le _ (Finset.mem_univ ((0 : Fin 6), (0 : Fin 8)))).trans ?_
  have hc := mul_nonneg hw (Nat.cast_nonneg (synthBlockDeg 0))
  exact (div_le_one (by linarith [hdom 0 0])).mpr (by linarith)

/-- When `w = 1 / 5` and `1 ≤ a_{bj}`, `3 / 7 ≤ muDom a (1 / 5)`. -/
theorem three_sevenths_le_muDom_of_one_le {a : Fin 6 → Fin 8 → ℝ} (ha : ∀ b j, 1 ≤ a b j) :
    (3 / 7 : ℝ) ≤ muDom a (1 / 5) := by
  rw [muDom_def, Finset.le_inf'_iff]; rintro ⟨b, j⟩ _
  have hdeg : (synthBlockDeg b : ℝ) ≤ 2 := by rw [synthBlockDeg_def]; fin_cases b <;> norm_num
  have hdeg0 : (0 : ℝ) ≤ (synthBlockDeg b : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ (by linarith [ha b j])]; linarith [ha b j]

/-- Single-block lower bound `D_b(x) ≥ ∑_j (a_{bj} - w deg(b)) |x_{bj} - t_{bj}|`. -/
theorem synth_bestBlockDecrease_ge (a : Fin 6 → Fin 8 → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (t x : SynthState) (b : Fin 6) :
    ∑ j : Fin 8, (a b j - w * (synthBlockDeg b : ℝ)) * |bitVal (x b j) - bitVal (t b j)| ≤
      bestBlockDecrease (synthGlobalLoss a w t) x b := by
  have hle := neg_condChange_le_bestBlockDecrease (synthGlobalLoss a w t) x b (t b)
  rw [synth_condChange_eq_affine] at hle
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (by rwa [← Finset.sum_neg_distrib] at hle)
  rw [synthCoeff_def, add_mul, mul_assoc, show (1 - 2 * bitVal (t b j)) * (bitVal (t b j) -
      bitVal (x b j)) = -|bitVal (x b j) - bitVal (t b j)| from by
    cases t b j <;> cases x b j <;> norm_num]
  have hneigh : w * synthNeighborCoeff x b j * (bitVal (t b j) - bitVal (x b j)) ≤
      w * (synthBlockDeg b : ℝ) * |bitVal (x b j) - bitVal (t b j)| :=
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_sub_comm (bitVal (t b j))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (synthNeighborCoeff_abs_le_deg x b j) hw) (abs_nonneg _)
  linarith

/-- Summed lower bound `∑_b D_b(x) ≥ ∑_{b,j} (a_{bj} - w deg(b)) |x_{bj} - t_{bj}|`. -/
theorem synth_sum_bestBlockDecrease_ge (a : Fin 6 → Fin 8 → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (t x : SynthState) :
    ∑ b : Fin 6, ∑ j : Fin 8,
        (a b j - w * (synthBlockDeg b : ℝ)) * |bitVal (x b j) - bitVal (t b j)| ≤
      ∑ b : Fin 6, bestBlockDecrease (synthGlobalLoss a w t) x b :=
  Finset.sum_le_sum fun b _ ↦ synth_bestBlockDecrease_ge a hw t x b

/-- Global `BlockErrorBound (synthGlobalLoss a w t) (muDom a w) x` (`eq:synthetic-dominance`). -/
theorem synth_blockErrorBound_muDom {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) (t x : SynthState) :
    BlockErrorBound (synthGlobalLoss a w t) (muDom a w) x := by
  rw [blockErrorBound_iff]; refine ⟨muDom_pos hw hdom, muDom_le_one hw hdom, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (synth_gap_le hw hdom t x) (muDom_pos hw hdom).le
  rw [Finset.mul_sum] at hmul
  refine hmul.trans
    ((Finset.sum_le_sum fun b _ ↦ ?_).trans (synth_sum_bestBlockDecrease_ge a hw t x))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hc : 0 ≤ w * (synthBlockDeg b : ℝ) := mul_nonneg hw (Nat.cast_nonneg _)
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith [hdom b j])).mp
    (by rw [muDom_def]; exact Finset.inf'_le _ (Finset.mem_univ (b, j)))) (abs_nonneg _)

/-- Specialization of `synth_blockErrorBound_muDom` to `w = synthCouplingW`. -/
theorem synth_blockErrorBound_muDom_crit {a : Fin 6 → Fin 8 → ℝ}
    (hdom : ∀ b j, synthCritMargin b < a b j) (t x : SynthState) :
    BlockErrorBound (synthGlobalLoss a synthCouplingW t) (muDom a synthCouplingW) x :=
  synth_blockErrorBound_muDom (by rw [synthCouplingW_def]; norm_num)
    (fun b j ↦ by simpa only [synthCritMargin_def] using hdom b j) t x

/-- Single-bit-position 64-state feature loss (`8 × 2⁶` separation). -/
def featureLoss (a : Fin 6 → ℝ) (w : ℝ) (t col : Fin 6 → Bool) : ℝ :=
  (∑ b : Fin 6, a b * |bitVal (col b) - bitVal (t b)|) +
    w * ∑ k : Fin 5, |bitVal (col k.castSucc) - bitVal (col k.succ)|

/-- Definitional expansion of `featureLoss`. -/
theorem featureLoss_def (a : Fin 6 → ℝ) (w : ℝ) (t col : Fin 6 → Bool) :
    featureLoss a w t col = (∑ b : Fin 6, a b * |bitVal (col b) - bitVal (t b)|) +
      w * ∑ k : Fin 5, |bitVal (col k.castSucc) - bitVal (col k.succ)| := by rfl

/-- `synthGlobalLoss` separates additively across the 8 feature positions `j : Fin 8`. -/
theorem synthGlobalLoss_eq_sum_features (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState) :
    synthGlobalLoss a w t x =
      ∑ j : Fin 8, featureLoss (fun b ↦ a b j) w (fun b ↦ t b j) (fun b ↦ x b j) := by
  rw [synthGlobalLoss_def, pathCoupling_def]; simp_rw [featureLoss_def, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]; exact congrArg₂ (· + ·) Finset.sum_comm (congrArg _ Finset.sum_comm)

/-- The global minimum separates additively across the 8 feature positions. -/
theorem globalMin_synthGlobalLoss_eq_sum_features (a : Fin 6 → Fin 8 → ℝ) (w : ℝ)
    (t : SynthState) : globalMin (synthGlobalLoss a w t) =
      ∑ j : Fin 8, globalMin (featureLoss (fun b ↦ a b j) w (fun b ↦ t b j)) := by
  refine le_antisymm ?_ (le_globalMin fun x ↦ ?_)
  · have hex := fun j ↦ exists_eq_globalMin (featureLoss (fun b ↦ a b j) w (fun b ↦ t b j))
    refine (globalMin_le _ (fun b j ↦ (hex j).choose b)).trans_eq ?_
    rw [synthGlobalLoss_eq_sum_features]; exact Finset.sum_congr rfl fun j _ ↦ (hex j).choose_spec
  · rw [synthGlobalLoss_eq_sum_features]
    exact Finset.sum_le_sum fun j _ ↦ globalMin_le _ (fun b ↦ x b j)

/-- The gap `Δ(x)` separates additively across the 8 feature positions. -/
theorem gap_eq_sum_features (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState) :
    gap (synthGlobalLoss a w t) x =
      ∑ j : Fin 8, gap (featureLoss (fun b ↦ a b j) w (fun b ↦ t b j)) (fun b ↦ x b j) := by
  simp_rw [gap_def]
  rw [synthGlobalLoss_eq_sum_features, globalMin_synthGlobalLoss_eq_sum_features,
    ← Finset.sum_sub_distrib]

/-- Conditional block changes separate additively across the 8 feature positions. -/
theorem condChange_eq_sum_features (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState)
    (b : Fin 6) (u : Fin 8 → Bool) : condChange (synthGlobalLoss a w t) x b u = ∑ j : Fin 8,
      condChange (featureLoss (fun b' ↦ a b' j) w (fun b' ↦ t b' j)) (fun b' ↦ x b' j) b
        (u j) := by
  simp_rw [condChange_def]
  rw [synthGlobalLoss_eq_sum_features, synthGlobalLoss_eq_sum_features, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show (fun b' ↦ blockUpdate x b u b' j) = blockUpdate (fun b'' ↦ x b'' j) b (u j) from
      funext fun b' ↦ by by_cases h : b' = b <;> simp [h]]

/-- Best block decreases `D_b(x)` separate additively across the 8 feature positions. -/
theorem bestBlockDecrease_eq_sum_features (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t x : SynthState)
    (b : Fin 6) : bestBlockDecrease (synthGlobalLoss a w t) x b = ∑ j : Fin 8,
      bestBlockDecrease (featureLoss (fun b' ↦ a b' j) w (fun b' ↦ t b' j))
        (fun b' ↦ x b' j) b := by
  rw [bestBlockDecrease_def, neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
  refine le_antisymm ?_ (le_ciInf fun u ↦ ?_)
  · have hex := fun j ↦ exists_minimizer_condChange
      (featureLoss (fun b' ↦ a b' j) w (fun b' ↦ t b' j)) (fun b' ↦ x b' j) b
    refine (ciInf_le (Set.finite_range _).bddBelow (fun j ↦ (hex j).choose)).trans_eq ?_
    rw [condChange_eq_sum_features]; exact Finset.sum_congr rfl fun j _ ↦ (hex j).choose_spec
  · rw [condChange_eq_sum_features]; exact Finset.sum_le_sum fun j _ ↦ by
      linarith [neg_condChange_le_bestBlockDecrease
        (featureLoss (fun b' ↦ a b' j) w (fun b' ↦ t b' j)) (fun b' ↦ x b' j) b (u j)]

/-- Any `μ ∈ (0, 1]` valid on all 8 features gives `BlockErrorBound` on `SynthState`. -/
theorem feature_mu_valid_globally {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} {t : SynthState} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hfeat : ∀ j : Fin 8, ∀ col : Fin 6 → Bool,
      BlockErrorBound (featureLoss (fun b ↦ a b j) w (fun b ↦ t b j)) μ col)
    (x : SynthState) : BlockErrorBound (synthGlobalLoss a w t) μ x := by
  rw [blockErrorBound_iff]; refine ⟨hμ0, hμ1, ?_⟩; rw [gap_eq_sum_features, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ ↦
    ((blockErrorBound_iff _ _ _).mp (hfeat j (fun b ↦ x b j))).2.2).trans_eq ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ (bestBlockDecrease_eq_sum_features a w t x b).symm

/-- Every nonoptimal feature ratio is attained globally on `SynthState`. -/
theorem feature_worst_ratio_attained (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t : SynthState)
    (j₀ : Fin 8) (col₀ : Fin 6 → Bool)
    (hpos : 0 < gap (featureLoss (fun b ↦ a b j₀) w (fun b ↦ t b j₀)) col₀) :
    ∃ x : SynthState, 0 < gap (synthGlobalLoss a w t) x ∧
      (∑ b : Fin 6, bestBlockDecrease (synthGlobalLoss a w t) x b) /
          gap (synthGlobalLoss a w t) x =
        (∑ b : Fin 6, bestBlockDecrease (featureLoss (fun b' ↦ a b' j₀) w
          (fun b' ↦ t b' j₀)) col₀ b) /
          gap (featureLoss (fun b ↦ a b j₀) w (fun b ↦ t b j₀)) col₀ := by
  classical
  have hmin := fun j ↦ exists_eq_globalMin (featureLoss (fun b ↦ a b j) w (fun b ↦ t b j))
  let x : SynthState := fun b j ↦ if j = j₀ then col₀ b else (hmin j).choose b
  have hx_col : ∀ j, (fun b ↦ x b j) = if j = j₀ then col₀ else (hmin j).choose :=
    fun j ↦ funext fun b ↦ by dsimp only [x]; split_ifs <;> rfl
  have hgap0 : ∀ j ≠ j₀, gap (featureLoss (fun b ↦ a b j) w (fun b ↦ t b j))
      (fun b ↦ x b j) = 0 := fun j hj ↦ by
    rw [hx_col j, ite_eq_right_iff.mpr fun h ↦ absurd h hj, gap_eq_zero_iff]
    exact (hmin j).choose_spec
  have hgap_eq : gap (synthGlobalLoss a w t) x =
      gap (featureLoss (fun b ↦ a b j₀) w (fun b ↦ t b j₀)) col₀ := by
    rw [gap_eq_sum_features]; exact (Finset.sum_eq_single j₀ (fun j _ hj ↦ hgap0 j hj)
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans (by simp [hx_col])
  refine ⟨x, hgap_eq ▸ hpos, ?_⟩; rw [hgap_eq]; congr 1
  simp_rw [bestBlockDecrease_eq_sum_features]; rw [Finset.sum_comm]
  exact (Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun b _ ↦ le_antisymm
      ((bestBlockDecrease_le_gap _ _ _).trans_eq (hgap0 j hj)) (bestBlockDecrease_nonneg _ _ _))
    (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans
    (Finset.sum_congr rfl fun b _ ↦ by simp [hx_col])

/-- Lower bound `|A_{bj}(x)| ≥ a_{bj} - w deg(b)` (`app:synthetic-floor`). -/
theorem abs_synthCoeff_ge {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w) (t x : SynthState)
    {b : Fin 6} {j : Fin 8} (hdom : w * (synthBlockDeg b : ℝ) ≤ a b j) :
    a b j - w * (synthBlockDeg b : ℝ) ≤ |synthCoeff a w t x b j| := by
  rw [synthCoeff_def]
  have h1 : |a b j * (1 - 2 * bitVal (t b j))| = a b j := by
    rw [abs_mul, abs_of_nonneg ((mul_nonneg hw (Nat.cast_nonneg _)).trans hdom)]
    cases t b j <;> norm_num
  have htri := abs_sub_abs_le_abs_sub (a b j * (1 - 2 * bitVal (t b j)))
    (-(w * synthNeighborCoeff x b j))
  rw [abs_neg, sub_neg_eq_add, h1, abs_mul, abs_of_nonneg hw] at htri
  linarith [mul_le_mul_of_nonneg_left (synthNeighborCoeff_abs_le_deg x b j) hw]

/-- Bias sign-invariance (`app:synthetic-floor`): `|bias| < a - w deg(b)` preserves `A < 0`. -/
theorem synthCoeff_add_bias_lt_zero_iff {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (t x : SynthState) {b : Fin 6} {j : Fin 8} {bias : ℝ}
    (hbias : |bias| < a b j - w * (synthBlockDeg b : ℝ)) :
    (synthCoeff a w t x b j + bias < 0) ↔ (synthCoeff a w t x b j < 0) := by
  have hcoeff := hbias.trans_le (abs_synthCoeff_ge hw t x (by linarith [abs_nonneg bias]))
  rcases lt_or_ge (synthCoeff a w t x b j) 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hcoeff
    exact ⟨fun _ ↦ hneg, fun _ ↦ by linarith [(le_abs_self bias).trans_lt hcoeff]⟩
  · rw [abs_of_nonneg hnonneg] at hcoeff
    exact ⟨fun h ↦ absurd h (by linarith [(neg_le_abs bias).trans_lt hcoeff]),
      fun h ↦ absurd h (not_lt.mpr hnonneg)⟩

/-- Under `|bias_j| < a_{bj} - w deg(b)`, greedy steps are invariant (`app:synthetic-floor`). -/
theorem coordFlipStep_bias_invariant {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (t x : SynthState) (b : Fin 6) (bias : Fin 8 → ℝ)
    (hbias : ∀ j', |bias j'| < a b j' - w * (synthBlockDeg b : ℝ))
    (u : Fin 8 → Bool) (j : Fin 8) (active : Bool) :
    coordFlipStep (fun j' ↦ synthCoeff a w t x b j' + bias j') u j active =
      coordFlipStep (synthCoeff a w t x b) u j active := by
  ext j'; rw [coordFlipStep_def, coordFlipStep_def]
  simp_rw [synthCoeff_add_bias_lt_zero_iff hw t x (hbias j)]

/-- Biased correction `R_b(u; x) + ∑_j bias_{bj} (u_j - x_{bj})` (`app:synthetic-floor`). -/
noncomputable def synthBiasedCorrection (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t : SynthState)
    (bias : Fin 6 → Fin 8 → ℝ) (b : Fin 6) (u : Fin 8 → Bool) (x : SynthState) : ℝ :=
  exactCorrection (synthGlobalLoss a w t) (synthLocalLoss a tilde_t) b u x +
    ∑ j : Fin 8, bias b j * (bitVal (u j) - bitVal (x b j))

/-- Definitional expansion of `synthBiasedCorrection`. -/
theorem synthBiasedCorrection_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t : SynthState)
    (bias : Fin 6 → Fin 8 → ℝ) (b : Fin 6) (u : Fin 8 → Bool) (x : SynthState) :
    synthBiasedCorrection a w t tilde_t bias b u x =
      exactCorrection (synthGlobalLoss a w t) (synthLocalLoss a tilde_t) b u x +
        ∑ j : Fin 8, bias b j * (bitVal (u j) - bitVal (x b j)) := by rfl

/-- `synthBiasedCorrection` is anchored (`R̂_b(x_b; x) = 0`). -/
theorem isAnchored_synthBiasedCorrection (a : Fin 6 → Fin 8 → ℝ) (w : ℝ)
    (t tilde_t : SynthState) (bias : Fin 6 → Fin 8 → ℝ) :
    IsAnchored (synthBiasedCorrection a w t tilde_t bias) := by
  rw [isAnchored_iff]; intro b x; simp [synthBiasedCorrection_def]

/-- Uniform error bound `δ_b = 8 ν` for biased coefficients `|bias_{bj}| ≤ ν`. -/
theorem synthBiasedCorrection_error_le (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (t tilde_t : SynthState)
    (bias : Fin 6 → Fin 8 → ℝ) {ν : ℝ} (hbias : ∀ b j, |bias b j| ≤ ν) (b : Fin 6)
    (u : Fin 8 → Bool) (x : SynthState) :
    |synthBiasedCorrection a w t tilde_t bias b u x -
        exactCorrection (synthGlobalLoss a w t) (synthLocalLoss a tilde_t) b u x| ≤ 8 * ν := by
  rw [synthBiasedCorrection_def, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ν) fun j _ ↦ ?_
    ).trans_eq (by simp))
  rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_bitVal_sub_le_one _ _)).trans (hbias b j)

/-- Observable surrogate total best improvement `Dhat(x)` (`eq:synthetic-stop`). -/
def synthSurrogateBestDrop (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (tilde_t : SynthState)
    (θhat : Fin 6 → Fin 8 → ℝ) (x : SynthState) : ℝ :=
  ∑ b : Fin 6, ∑ j : Fin 8, (synthLearnedCoeff a w tilde_t θhat x b j * bitVal (x b j) -
    min 0 (synthLearnedCoeff a w tilde_t θhat x b j))

/-- Definitional expansion of `synthSurrogateBestDrop`. -/
theorem synthSurrogateBestDrop_def (a : Fin 6 → Fin 8 → ℝ) (w : ℝ) (tilde_t : SynthState)
    (θhat : Fin 6 → Fin 8 → ℝ) (x : SynthState) : synthSurrogateBestDrop a w tilde_t θhat x =
      ∑ b : Fin 6, ∑ j : Fin 8, (synthLearnedCoeff a w tilde_t θhat x b j * bitVal (x b j) -
        min 0 (synthLearnedCoeff a w tilde_t θhat x b j)) := by rfl

/-- Sum of negated surrogate minima equals `synthSurrogateBestDrop`. -/
theorem sum_neg_surrogateMin_eq_synthSurrogateBestDrop (a : Fin 6 → Fin 8 → ℝ) (w : ℝ)
    (tilde_t : SynthState) (θhat : Fin 6 → Fin 8 → ℝ) (x : SynthState) :
    ∑ b : Fin 6, (-surrogateMin (synthLocalLoss a tilde_t)
        (binaryLearnedCorrection (d := synthDim) (pathCoupling w) θhat) b x) =
      synthSurrogateBestDrop a w tilde_t θhat x := by
  rw [synthSurrogateBestDrop_def]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [surrogateMin_binaryLearnedCorrection_eq, affineMin_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Observable stopping certificate (`eq:synthetic-stop`): `Δ(x) ≤ (Dhat(x) + Γ) / muDom`. -/
theorem synth_observable_stop_cert {a : Fin 6 → Fin 8 → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) (t tilde_t : SynthState)
    {θhat M : Fin 6 → Fin 8 → ℝ} {U : Fin 6 → Finset (Fin 8)}
    (hknown : ∀ b j, j ∉ U b → θhat b j = synthTheta a t tilde_t b j)
    (hbound : ∀ b j, j ∈ U b → |θhat b j - synthTheta a t tilde_t b j| ≤ M b j) (x : SynthState) :
    gap (synthGlobalLoss a w t) x ≤
      (synthSurrogateBestDrop a w tilde_t θhat x + totalRadius (d := synthDim) M U) /
        muDom a w := by
  have hstop := gap_le_stop_inexact (synth_blockErrorBound_muDom hw hdom t x)
    (fun b ↦ surrogateMin (synthLocalLoss a tilde_t) (binaryLearnedCorrection (d := synthDim)
      (pathCoupling w) θhat) b x) (fun b ↦ blockRadius (M b) (U b)) (fun _ ↦ le_rfl) fun b u ↦
      binaryLearnedCorrection_error_le (synth_binaryCoordModel a w t tilde_t)
        (hknown b) (fun j hj ↦ hbound b j hj) x u
  rwa [Finset.sum_sub_distrib, ← totalRadius_def, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    sum_neg_surrogateMin_eq_synthSurrogateBestDrop, add_comm] at hstop

end GeometryBiasAndStop

/-! ### 5. Full Instantiations on the Synthetic 6×8 Task -/

section SyntheticInstantiations

/-- Explicit formula for `obsTau`: `min { μ_dom * (1 - (15 / 16)^H) / 2, p / 16 }`. -/
theorem synthObsTau_eq (a : Fin 6 → Fin 8 → ℝ) (w p : ℝ) (H : ℕ) :
    obsTau synthDim p (muDom a w) synthRho H 2 =
      min (muDom a w * (1 - (1 - 1 / 16 : ℝ) ^ H) / 2) (p / 16) := by
  rw [obsTau_def, descentRate_def, minLocalRate_synthRho, radiusRate_def, maxBlockDim_synthDim,
    div_div]; norm_num

/-- Exact specialization of `expected_gap_rate_exact` (`thm:rate`, `eq:synthetic-rate`). -/
theorem synth_exact_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] (ℋ : Filtration ℕ mΩ) (a : Fin 6 → Fin 8 → ℝ) (tilde_t : SynthState)
    (hdom : ∀ b j, synthCritMargin b < a b j) {x U_prop : ℕ → Ω → SynthState} {H K : ℕ}
    (hx0 : ∀ ω, x 0 ω = synthInit) (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k))
    (hxK : DiscreteMeasurable mΩ (x K)) (hUprop : ∀ k < K, DiscreteMeasurable mΩ (U_prop k))
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ k) ℙ (synthLocalLoss a tilde_t) (x k)
      (U_prop k) (fun _ ↦ binaryLearnedCorrection (d := synthDim) (pathCoupling synthCouplingW)
        (synthTheta a synthTrueTarget tilde_t)) synthRho H)
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge
      (synthGlobalLoss a synthCouplingW synthTrueTarget) synthColoring (x k ω) (U_prop k ω)) :
    ∫ ω, gap (synthGlobalLoss a synthCouplingW synthTrueTarget) (x K ω) ∂ℙ ≤
      (1 - muDom a synthCouplingW * (1 - (1 - 1 / 16 : ℝ) ^ H) / 2) ^ K *
        ∑ b : Fin 6, ∑ j : Fin 8, a b j := by
  let Rexact := binaryLearnedCorrection (d := synthDim) (pathCoupling synthCouplingW)
    (synthTheta a synthTrueTarget tilde_t)
  have hw0 : (0 : ℝ) ≤ synthCouplingW := by rw [synthCouplingW_def]; norm_num
  have hdom' : ∀ b j, synthCouplingW * (synthBlockDeg b : ℝ) < a b j := fun b j ↦ by
    simpa only [synthCritMargin_def] using hdom b j
  have hrate := expected_gap_rate_exact ℋ (synth_isFactorDecomp a synthCouplingW synthTrueTarget)
    synthColoring (Rhat := fun _ _ ↦ Rexact) synthInit hx0 hx hxK hUprop
    (fun _ _ _ _ _ ↦ ⟨stronglyMeasurable_const, integrable_const _⟩)
    (fun k hk ↦ twoPointAccuracy_of_uniform (ℋ.le k) (hx k hk) (hUprop k hk)
      (fun _ _ _ ↦ integrable_const _) (Filter.Eventually.of_forall fun ω b ↦
        (isAnchored_iff _).mp (isAnchored_binaryLearnedCorrection _ _) b (x k ω))
      (Filter.Eventually.of_forall fun ω b u ↦ by
        dsimp only [Rexact]; rw [synth_binaryLearnedCorrection_exact, sub_self, abs_zero]))
    hloc (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦
      synth_blockErrorBound_muDom hw0 hdom' synthTrueTarget _) hnext
  rw [gap_def, globalMin_synthGlobalLoss_eq hw0 hdom' synthTrueTarget,
    synthGlobalLoss_at_synthInit, descentRate_def, minLocalRate_synthRho] at hrate
  simpa only [Nat.cast_ofNat] using hrate

/-- Observable joint rate specialization of `observable_joint_rate` (`cor:observable`). -/
theorem synth_observable_joint_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω)
    (a : Fin 6 → Fin 8 → ℝ) {w p : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) (t tilde_t : SynthState)
    {x U_prop : ℕ → Ω → SynthState} {U U_cal : ℕ → Ω → Fin 6 → Finset (Fin 8)}
    {θhat_cal : ℕ → Ω → Fin 6 → Fin 8 → ℝ} {H K : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hℋ_le : ∀ k < K, ℋ k ≤ ℋ_cal k) (hℋ_cal : ∀ k < K, ℋ_cal k ≤ ℋ (k + 1))
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hUprop : ∀ k < K, DiscreteMeasurable mΩ (U_prop k)) (hU : ∀ k < K, DiscreteMeasurable (ℋ k)
      (U k)) (hUK : DiscreteMeasurable mΩ (U K)) (hUcal : ∀ k < K, DiscreteMeasurable (ℋ_cal k)
      (U_cal k)) (hθ_sm : ∀ k < K, ∀ b j, StronglyMeasurable[ℋ_cal k] (fun ω ↦ θhat_cal k ω b j))
    (hsub_cal : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U_cal k ω b ⊆ U k ω b)
    (hsub_next : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U (k + 1) ω b ⊆ U_cal k ω b)
    (hprobe : ∀ k < K, ∀ b, ∀ j : Fin 8, ∀ᵐ ω ∂ℙ, j ∈ U k ω b → p / ((U k ω b).card : ℝ) ≤
      ℙ[(fun ω' ↦ if j ∈ U k ω' b ∧ j ∉ U_cal k ω' b then (1 : ℝ) else 0) | ℋ k] ω)
    (hknown : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal k ω b →
      θhat_cal k ω b j = synthTheta a t tilde_t b j)
    (hbound : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal k ω b →
      |θhat_cal k ω b j - synthTheta a t tilde_t b j| ≤ 2 * a b j)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ (synthLocalLoss a tilde_t) (x k)
      (U_prop k) (fun ω ↦ binaryLearnedCorrection (d := synthDim) (pathCoupling w)
        (θhat_cal k ω)) synthRho H)
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge (synthGlobalLoss a w t)
      synthColoring (x k ω) (U_prop k ω)) :
    ∫ ω, obsPotential (d := synthDim) (synthGlobalLoss a w t) p synthRho (fun b j ↦ 2 * a b j)
        H 2 (x K ω) (U K ω) ∂ℙ ≤
      (1 - min (muDom a w * (1 - (1 - 1 / 16 : ℝ) ^ H) / 2) (p / 16)) ^ K *
        ∫ ω, obsPotential (d := synthDim) (synthGlobalLoss a w t) p synthRho
          (fun b j ↦ 2 * a b j) H 2 (x 0 ω) (U 0 ω) ∂ℙ := by
  have hM : ∀ b j, 0 ≤ 2 * a b j := fun b j ↦ by
    have hc := mul_nonneg hw (Nat.cast_nonneg (synthBlockDeg b)); linarith [hdom b j]
  have hrate := observable_joint_rate ℋ ℋ_cal synthDim_pos (synth_binaryCoordModel a w t tilde_t)
    (synth_isFactorDecomp a w t) synthColoring hp0 hp1 hM hℋ_le hℋ_cal hx hxK hUprop hU hUK
    hUcal hθ_sm hsub_cal hsub_next hprobe hknown hbound hloc
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ synth_blockErrorBound_muDom hw hdom t _) hnext
  rwa [synthObsTau_eq] at hrate

/-- Deterministic-start specialization (`x₀ = synthInit`, `U₀ = univ`, `t = synthTrueTarget`). -/
theorem synth_observable_joint_rate_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω)
    (a : Fin 6 → Fin 8 → ℝ) {w p : ℝ} (hw : 0 ≤ w)
    (hdom : ∀ b j, w * (synthBlockDeg b : ℝ) < a b j) (tilde_t : SynthState)
    {x U_prop : ℕ → Ω → SynthState} {U U_cal : ℕ → Ω → Fin 6 → Finset (Fin 8)}
    {θhat_cal : ℕ → Ω → Fin 6 → Fin 8 → ℝ} {H K : ℕ} (hx0 : ∀ ω, x 0 ω = synthInit)
    (hU0 : ∀ ω b, U 0 ω b = Finset.univ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hℋ_le : ∀ k < K, ℋ k ≤ ℋ_cal k) (hℋ_cal : ∀ k < K, ℋ_cal k ≤ ℋ (k + 1))
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hUprop : ∀ k < K, DiscreteMeasurable mΩ (U_prop k)) (hU : ∀ k < K, DiscreteMeasurable (ℋ k)
      (U k)) (hUK : DiscreteMeasurable mΩ (U K)) (hUcal : ∀ k < K, DiscreteMeasurable (ℋ_cal k)
      (U_cal k)) (hθ_sm : ∀ k < K, ∀ b j, StronglyMeasurable[ℋ_cal k] (fun ω ↦ θhat_cal k ω b j))
    (hsub_cal : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U_cal k ω b ⊆ U k ω b)
    (hsub_next : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b, U (k + 1) ω b ⊆ U_cal k ω b)
    (hprobe : ∀ k < K, ∀ b, ∀ j : Fin 8, ∀ᵐ ω ∂ℙ, j ∈ U k ω b → p / ((U k ω b).card : ℝ) ≤
      ℙ[(fun ω' ↦ if j ∈ U k ω' b ∧ j ∉ U_cal k ω' b then (1 : ℝ) else 0) | ℋ k] ω)
    (hknown : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∉ U_cal k ω b →
      θhat_cal k ω b j = synthTheta a synthTrueTarget tilde_t b j)
    (hbound : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b j, j ∈ U_cal k ω b →
      |θhat_cal k ω b j - synthTheta a synthTrueTarget tilde_t b j| ≤ 2 * a b j)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ (synthLocalLoss a tilde_t) (x k)
      (U_prop k) (fun ω ↦ binaryLearnedCorrection (d := synthDim) (pathCoupling w)
        (θhat_cal k ω)) synthRho H)
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge
      (synthGlobalLoss a w synthTrueTarget) synthColoring (x k ω) (U_prop k ω)) :
    ∫ ω, obsPotential (d := synthDim) (synthGlobalLoss a w synthTrueTarget) p synthRho
        (fun b j ↦ 2 * a b j) H 2 (x K ω) (U K ω) ∂ℙ ≤
      (1 - min (muDom a w * (1 - (1 - 1 / 16 : ℝ) ^ H) / 2) (p / 16)) ^ K *
        ((1 + 2 * obsOmega synthDim p synthRho H 2) * ∑ b : Fin 6, ∑ j : Fin 8, a b j) := by
  have hrate := synth_observable_joint_rate ℋ ℋ_cal a hw hdom synthTrueTarget tilde_t hp0 hp1
    hℋ_le hℋ_cal hx hxK hUprop hU hUK hUcal hθ_sm hsub_cal hsub_next hprobe hknown hbound hloc
    hnext
  have hint0 : ∫ ω, obsPotential (d := synthDim) (synthGlobalLoss a w synthTrueTarget) p synthRho
        (fun b j ↦ 2 * a b j) H 2 (x 0 ω) (U 0 ω) ∂ℙ =
      (1 + 2 * obsOmega synthDim p synthRho H 2) * ∑ b : Fin 6, ∑ j : Fin 8, a b j := by
    simp_rw [hx0, show ∀ ω, U 0 ω = fun _ ↦ Finset.univ from fun ω ↦ funext (hU0 ω),
      obsPotential_def, gap_def, globalMin_synthGlobalLoss_eq hw hdom synthTrueTarget,
      synthGlobalLoss_at_synthInit, totalRadius_def, blockRadius_def, ← Finset.mul_sum,
      integral_const, probReal_univ, one_smul]; ring
  rwa [hint0] at hrate

private lemma integrable_natCast_of_discrete_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ] {f : Ω → ℕ} (hf : DiscreteMeasurable mΩ f)
    (C : ℕ) (hle : ∀ ω, f ω ≤ C) : Integrable (fun ω ↦ (f ω : ℝ)) ℙ := by
  have hm : Measurable[mΩ] (fun ω ↦ (f ω : ℝ)) := fun s _ ↦ by
    rw [show (fun ω ↦ (f ω : ℝ)) ⁻¹' s = ⋃ n : {n : ℕ // (n : ℝ) ∈ s}, {ω | f ω = n.1} from
      Set.ext fun _ ↦ by simp]
    exact MeasurableSet.iUnion fun n ↦ (discreteMeasurable_iff mΩ f).mp hf n.1
  exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (C : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (hle ω))

/-- Calibration query and expected learning cost bound (`dev:eq:learncost`, `d_tot = 48`). -/
theorem synth_expected_learn_cost_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] (ℋ : Filtration ℕ mΩ) {U U_cal : ℕ → Ω → Fin 6 → Finset (Fin 8)}
    {totalCost : ℕ → Ω → ℝ} {p : ℝ} {H K : ℕ} (hp : 0 ≤ p)
    (hUk : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hUcal : ∀ k < K, DiscreteMeasurable mΩ (U_cal k))
    (hsub_cal : ∀ k < K, ∀ ω b, U_cal k ω b ⊆ U k ω b)
    (hsub_next : ∀ k < K, ∀ ω b, U (k + 1) ω b ⊆ U_cal k ω b)
    (hprob_ind : ∀ k < K, ∀ b, ℙ[(fun ω ↦
      if (U_cal k ω b).card < (U k ω b).card then (1 : ℝ) else 0) | ℋ k] ≤ᵐ[ℙ] fun _ ↦ p)
    (htot_int : Integrable (totalCost K) ℙ) (hcost : ∀ᵐ ω ∂ℙ, totalCost K ω ≤
      (K : ℝ) * (20 + (H : ℝ)) + (1 + 6 * (K : ℝ) + ∑ k ∈ Finset.range K,
        ((∑ b : Fin 6, if (U_cal k ω b).card < (U k ω b).card then 1 else 0 : ℕ) : ℝ))) :
    (∀ ω, ∑ k ∈ Finset.range K,
        (∑ b : Fin 6, if (U_cal k ω b).card < (U k ω b).card then 1 else 0) ≤ 48) ∧
      ∫ ω, totalCost K ω ∂ℙ ≤ (K : ℝ) * (20 + (H : ℝ)) +
        (1 + 6 * (K : ℝ) + min (48 : ℝ) (6 * p * (K : ℝ))) := by
  let q : ℕ → Ω → ℕ := fun k ω ↦ ∑ b : Fin 6, if (U_cal k ω b).card < (U k ω b).card then 1 else 0
  have hqb := calibration_queries_bound_of_indicator ℋ hp hUk hUcal hsub_cal hsub_next hprob_ind
  rw [totalBlockDim_synthDim] at hqb
  have hq_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, (q k ω : ℝ)) ℙ :=
    integrable_finsetSum _ fun k hk ↦ integrable_natCast_of_discrete_le
      (discreteMeasurable_comp le_rfl (discreteMeasurable_prod (hUk k (Finset.mem_range.mp hk))
        (hUcal k (Finset.mem_range.mp hk)))
        fun pair ↦ ∑ b : Fin 6, if (pair.2 b).card < (pair.1 b).card then 1 else 0) 6 fun ω ↦
      (Finset.sum_le_sum (g := fun _ : Fin 6 ↦ (1 : ℕ)) fun _ _ ↦ by
        split_ifs <;> decide).trans_eq (by simp)
  have hlearn := expected_learn_cost_le (d := synthDim) (C := 20) (c := 1) (p := p) (H := H)
    zero_le_one htot_int hq_int (hcost.mono fun ω hω ↦ hω.trans_eq (by simp [q]))
    (by rw [totalBlockDim_synthDim]; simpa [q] using hqb.2)
  rw [totalBlockDim_synthDim] at hlearn; norm_num at hlearn; exact ⟨hqb.1, hlearn⟩

/-- Sufficient epoch count guarantee (`dev:eq:time`) on the synthetic 6×8 task. -/
theorem synth_suffEpochs_bound (a : Fin 6 → Fin 8 → ℝ)
    (hdom : ∀ b j, synthCritMargin b < a b j) {H : ℕ} (hH : 0 < H) {ε : ℝ} (hε : 0 < ε)
    (hεΔ : ε < ∑ b : Fin 6, ∑ j : Fin 8, a b j) :
    (1 - muDom a synthCouplingW * (1 - (1 - 1 / 16 : ℝ) ^ H) / 2) ^ suffEpochs
        (muDom a synthCouplingW) (1 - (1 - 1 / 16 : ℝ) ^ H)
        (∑ b : Fin 6, ∑ j : Fin 8, a b j) ε 2 * (∑ b : Fin 6, ∑ j : Fin 8, a b j) ≤ ε := by
  have hw0 : (0 : ℝ) ≤ synthCouplingW := by rw [synthCouplingW_def]; norm_num
  have hdom' : ∀ b j, synthCouplingW * (synthBlockDeg b : ℝ) < a b j :=
    fun b j ↦ synthCritMargin_def b ▸ hdom b j
  simpa [minLocalRate_synthRho] using expected_gap_suffEpochs_le (muDom_pos hw0 hdom')
    (muDom_le_one hw0 hdom') (minLocalRate_pos synthRho_pos_lt_one hH)
    (minLocalRate_lt_one H fun b ↦ (synthRho_pos_lt_one b).2).le (by decide : (0 : ℕ) < 2)
    hε hεΔ

/-- Joint non-vacuity witness for `a_{bj} = 1`, `w = 1 / 5`: `muDom = 3 / 7`, `F^* = 17 / 5`,
`F(x⁰) = 257 / 5`, and `BlockErrorBound _ (3 / 7)` holds everywhere. -/
theorem synthTask_unitWeights_witness :
    let a : Fin 6 → Fin 8 → ℝ := fun _ _ ↦ 1
    (∀ b j, synthCritMargin b < a b j) ∧ muDom a synthCouplingW = 3 / 7 ∧
      synthGlobalLoss a synthCouplingW synthTrueTarget synthTrueTarget = 17 / 5 ∧
      synthGlobalLoss a synthCouplingW synthTrueTarget synthInit = 257 / 5 ∧
      ∀ x, BlockErrorBound (synthGlobalLoss a synthCouplingW synthTrueTarget) (3 / 7) x := by
  intro a
  have hcrit : ∀ b j, synthCritMargin b < a b j := fun b _ ↦ by
    have := synthCritMargin_le b; dsimp only [a]; linarith
  have hmu : muDom a synthCouplingW = 3 / 7 := le_antisymm
    (by rw [muDom_def]; exact (Finset.inf'_le _ (Finset.mem_univ ((1 : Fin 6), 0))).trans_eq
          (by rw [synthCouplingW_def, synthBlockDeg_def]; norm_num))
    (by rw [synthCouplingW_def]; exact three_sevenths_le_muDom_of_one_le fun _ _ ↦ le_rfl)
  have hopt : synthGlobalLoss a synthCouplingW synthTrueTarget synthTrueTarget = 17 / 5 := by
    rw [synthCouplingW_def]; exact synthGlobalLoss_at_synthTrueTarget a
  have hinit : synthGlobalLoss a synthCouplingW synthTrueTarget synthInit = 257 / 5 := by
    have hdiff := synthGlobalLoss_at_synthInit a synthCouplingW
    dsimp only [a] at hdiff ⊢; rw [hopt] at hdiff; simp at hdiff; linarith
  exact ⟨hcrit, hmu, hopt, hinit, fun x ↦ hmu ▸ synth_blockErrorBound_muDom_crit hcrit _ x⟩

end SyntheticInstantiations

end Papers.arxiv_2610_28286

end
