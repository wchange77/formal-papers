module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.OneMachineCubeRoot
public import Papers.arxiv_2203_14310.MultiMachineTwo
public import Papers.arxiv_2203_14310.MultiMachineGeneral
import Mathlib.Tactic.Linarith

/-!
# Combined Dynamic Interval Scheduling Theorem (Theorem 1, `theorem:combined`)

This module proves Theorem 1 (`theorem:combined`, `main.tex:227-231`) for ALL `m ≥ 1` machines by
dispatching `m = 1` (`theorem_n13`), `m = 2` (`theorem_n12_two`), and `m ≥ 3`
(`theorem_multi_machine`), yielding a uniform `O_m(max(n^{1/3}, n^{1 - 1/m}) * log³ n)` amortized
certificate.

## Main definitions

- `combinedDisBound`.

## Main results

- `theorem_combined`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section CombinedDisTheorem

variable {α : Type} [LinearOrder α]

/-- Uniform amortized bound `C * max(⌊n^{1/3}⌋ + 1, (⌊n^{1/m}⌋ + 1)^(m - 1)) * (log₂(n + 2) + 1)³`
matching Theorem 1 (`theorem:combined`, `main.tex:227-231`). -/
@[expose] def combinedDisBound (m C n : ℕ) : ℕ :=
  C * max (natNthRoot 3 n + 1) ((natNthRoot m n + 1) ^ (m - 1)) * (Nat.log 2 (n + 2) + 1) ^ 3

/-- **Theorem 1 (`theorem:combined`, `main.tex:227-231`)**: For every `m ≥ 1`, there exists an
executable `Cslib.DataStructure.StateTransitionImpl` of `m`-machine Dynamic Interval Scheduling
(`disSpec α m`) with an `Amortized` certificate achieving
`O_m(max(n^{1/3}, n^{1 - 1/m}) * (log₂(n + 2) + 1)³)` amortized cost per operation (and zero
initial potential on the empty set). -/
theorem theorem_combined (m : ℕ) (hm : 1 ≤ m) :
    ∃ (C : ℕ) (State : Type)
      (step : State → (o : DisOp α) → StepResult State ℕ o.Result)
      (init : State)
      (impl : StateTransitionImpl (disSpec α m) (Execution.ofStep step))
      (pot : Finset (Interval α) → State → ℕ),
      impl.rep ∅ init ∧ pot ∅ init = 0 ∧
      Amortized impl id pot (fun S _ => combinedDisBound m C S.card) := by
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨600000000, CubeRootDisState α, cubeRootDisStep, CubeRootDisState.empty,
      cubeRootDisImpl, cubeDisPotential, CubeRootDisState.rep_empty, ?_, ?_⟩
    · exact cubeDisPotential_empty
    · refine ⟨fun {S c o a c' trace} hr hv he => ?_⟩
      obtain ⟨s', hst, hrep', hle'⟩ := (theorem_n13 (α := α)).step hr hv he
      have hcr : natCubeRoot S.card = natNthRoot 3 S.card :=
        (natNthRoot_unique (m := 3) (by omega) (natCubeRoot_pow_le S.card)
          (lt_succ_natCubeRoot_pow S.card)).symm
      have hle : cubeDisCharge S o ≤ combinedDisBound 1 600000000 S.card := by
        rw [cubeDisCharge_eq]
        unfold combinedDisBound
        rw [hcr]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _))
      exact ⟨s', hst, hrep', le_trans hle' (Nat.add_le_add_right hle _)⟩
  · by_cases hm2 : m = 2
    · subst hm2
      refine ⟨35000000, TwoMachineDisState α, twoMachineDisStep, TwoMachineDisState.empty,
        twoMachineDisImpl, twoDisPotential, TwoMachineDisState.rep_empty, ?_, ?_⟩
      · exact twoDisPotential_empty
      · refine ⟨fun {S c o a c' trace} hr hv he => ?_⟩
        obtain ⟨s', hst, hrep', hle'⟩ := (theorem_n12_two (α := α)).step hr hv he
        have hsq : Nat.sqrt S.card = natNthRoot 2 S.card :=
          (natNthRoot_unique (m := 2) (by omega) (by rw [sq]; exact Nat.sqrt_le S.card)
            (by rw [sq]; exact Nat.lt_succ_sqrt S.card)).symm
        have hle : twoDisCharge S o ≤ combinedDisBound 2 35000000 S.card := by
          rw [twoDisCharge_eq]
          unfold combinedDisBound
          rw [hsq, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
          have hlog : (Nat.log 2 (S.card + 2) + 1) ^ 2 ≤ (Nat.log 2 (S.card + 2) + 1) ^ 3 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) hlog
        exact ⟨s', hst, hrep', le_trans hle' (Nat.add_le_add_right hle _)⟩
    · have hm3 : 3 ≤ m := by omega
      refine ⟨generalDisConst m, GeneralDisState α m, generalDisStep hm3, GeneralDisState.empty hm3,
        multiMachineDisImpl hm3, genDisPotential m, GeneralDisState.rep_empty hm3, ?_, ?_⟩
      · exact genDisPotential_empty hm3
      · refine ⟨fun {S c o a c' trace} hr hv he => ?_⟩
        obtain ⟨s', hst, hrep', hle'⟩ := (theorem_multi_machine (α := α) hm3).step hr hv he
        have hle : generalDisCharge m S o ≤ combinedDisBound m (generalDisConst m) S.card := by
          rw [generalDisCharge_eq]
          unfold combinedDisBound
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _))
        exact ⟨s', hst, hrep', le_trans hle' (Nat.add_le_add_right hle _)⟩

end CombinedDisTheorem

end Papers.arxiv_2203_14310
