module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús J. Domenech, Samir Genaim,
   "Termination Analysis of Programs with Multiphase Control-Flow", arXiv:2109.04630,
   https://arxiv.org/abs/2109.04630, DOI: https://doi.org/10.4204/EPTCS.344.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2109_04630.BoundedAndDepth
public import Papers.arxiv_2109_04630.EliminationAndBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Running Examples (Loops (1) and (2)) and Non-Degenerate Witnesses

This module formalizes the concrete SLC loop examples from Section 1 of Domenech and Genaim
(`arXiv:2109.04630`) together with unconditional non-degenerate witnesses for the general
theorems in `EliminationAndBounds` and `BoundedAndDepth`:

1. **Loop (1)** (`eq:intro:loop`, `main.tex:178-181, 346-347`):
   `while (x ≤ y) do x' = x + 1, y' ≤ y` admits the linear ranking function `ρ(x, y) = y - x`,
   terminates over both `ℚ` and `ℤ`, and satisfies an explicit linear iteration bound.
2. **Loop (2)** (`eq:intro:loop_xyz`, `main.tex:375-381, 400-402`):
   `while (x ≥ 0) do x' = x + y, y' = y + z, z' = z - 1` admits no LRF (over `ℚ` or `ℤ`) and no
   depth-2 MΦRF over `ℚ`. Over `ℤ`, the exact tuple `⟨z, y, x⟩` from the paper is a depth-3 MΦRF;
   over `ℚ`, `⟨z, y, x⟩` fails at `(0, 0, -1/2)` whereas the shifted tuple `⟨z + 1, y + 1, x⟩` is
   a depth-3 NRF and MΦRF, giving termination and a linear iteration bound.
3. **Non-degenerate witnesses**: explicit `n = 2` bounded terminating, bounded non-terminating,
   and elimination-fixed-point SLC loops exercising every main hypothesis without vacuity.

## Main definitions

* `Papers.arxiv_2109_04630.loop1`: Loop (1) (`eq:intro:loop`).
* `Papers.arxiv_2109_04630.loop2`: Loop (2) (`eq:intro:loop_xyz`).
* `Papers.arxiv_2109_04630.boundedTermLoop`, `Papers.arxiv_2109_04630.boundedFixLoop`,
  `Papers.arxiv_2109_04630.nonTermFixedLoop`: non-degenerate witness SLC loops.

## Main results

* `Papers.arxiv_2109_04630.loop1_isLRF`, `Papers.arxiv_2109_04630.loop1_terminating`,
  `Papers.arxiv_2109_04630.loop1_int_terminating`,
  `Papers.arxiv_2109_04630.loop1_iteration_bound`.
* `Papers.arxiv_2109_04630.loop2_no_isLRF`, `Papers.arxiv_2109_04630.loop2_int_no_isLRF`,
  `Papers.arxiv_2109_04630.loop2_no_mPhiRF_depth2`,
  `Papers.arxiv_2109_04630.loop2_int_isMPhiRF_zyx`,
  `Papers.arxiv_2109_04630.loop2_rat_zyx_not_isMPhiRF`,
  `Papers.arxiv_2109_04630.loop2_rat_isNRF`,
  `Papers.arxiv_2109_04630.loop2_terminating`,
  `Papers.arxiv_2109_04630.loop2_int_terminating`,
  `Papers.arxiv_2109_04630.loop2_linear_iteration_bound`.
-/

namespace Papers.arxiv_2109_04630

open scoped Matrix

public section

/-! ### Loop (1) (`eq:intro:loop`, `main.tex:178-181, 346-347`) -/

section Loop1

/-- Loop (1) (`eq:intro:loop`, `main.tex:178-181`):
`while (x ≤ y) do x' = x + 1, y' ≤ y` on variables `(x, y)` (`Fin 2 → ℚ`). -/
def loop1 : SLCLoop ℚ 4 2 where
  matX := ![
    ![1, -1],
    ![1, 0],
    ![-1, 0],
    ![0, -1]
  ]
  matX' := ![
    ![0, 0],
    ![-1, 0],
    ![1, 0],
    ![0, 1]
  ]
  rhs := ![0, -1, 1, 0]

/-- Explicit characterization of transitions of `loop1`. -/
theorem loop1_step_iff (s s' : Fin 2 → ℚ) :
    loop1.step s s' ↔ s 0 ≤ s 1 ∧ s' 0 = s 0 + 1 ∧ s' 1 ≤ s 1 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [loop1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hxy, hx', hy'⟩ i
    fin_cases i <;>
      simp [loop1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith

/-- Linear ranking function `ρ(x, y) = y - x` for Loop (1) (`main.tex:346-347`). -/
def loop1LRF : AffineFun ℚ 2 :=
  ⟨![-1, 1], 0⟩

/-- `ρ(x, y) = y - x` is an LRF for Loop (1) (`main.tex:346-347`). -/
theorem loop1_isLRF : IsLRF loop1.step loop1LRF := by
  rw [isLRF_iff]
  intro s s' h
  obtain ⟨hxy, hx', hy'⟩ := (loop1_step_iff s s').mp h
  have hs : loop1LRF.eval s = s 1 - s 0 := by
    rw [AffineFun.eval_eq_dotProduct_add]
    simp [loop1LRF, dotProduct, Fin.sum_univ_two]
    ring
  have hs' : loop1LRF.eval s' = s' 1 - s' 0 := by
    rw [AffineFun.eval_eq_dotProduct_add]
    simp [loop1LRF, dotProduct, Fin.sum_univ_two]
    ring
  rw [hs, hs']
  refine ⟨by linarith, by linarith⟩

/-- Loop (1) terminates over `ℚ` (`main.tex:346-347`). -/
theorem loop1_terminating : Relation.Terminating loop1.step :=
  terminating_of_isLRF loop1_isLRF

/-- Loop (1) terminates over `ℤ`. -/
theorem loop1_int_terminating : Relation.Terminating loop1.intStep := by
  refine terminating_int_of_isMPhiRF (R := loop1.intStep) (ρ := fun _ : Fin 1 ↦ loop1LRF) ?_
  intro u v huv
  have hstep := (SLCLoop.intStep_iff loop1 u v).mp huv
  have h1 := (isMPhiRF_one_iff_isLRF (R := loop1.step) loop1LRF).mpr loop1_isLRF
  obtain ⟨i, hi0, hdec, hneg⟩ := (isMPhiRF_iff.mp h1) _ _ hstep
  refine ⟨i, by rwa [AffineFun.evalInt_eq], fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simpa only [AffineFun.evalInt_eq] using hdec j hj
  · simpa only [AffineFun.evalInt_eq] using hneg j hj

/-- Explicit linear iteration bound for Loop (1): every nonempty run of length `k ≥ 1` starting
at `x₀` satisfies `k ≤ x₀ 1 - x₀ 0 + 1`. -/
theorem loop1_iteration_bound {x₀ : Fin 2 → ℚ} {k : ℕ} (hk : 1 ≤ k)
    {s : Fin (k + 1) → Fin 2 → ℚ} (hrun : IsRun loop1.step x₀ k s) :
    (k : ℚ) ≤ (x₀ 1 - x₀ 0) + 1 := by
  have hdec : ∀ j : ℕ, (hj : j ≤ k) →
      loop1LRF.eval (s ⟨j, Nat.lt_succ_of_le hj⟩) ≤ loop1LRF.eval (s 0) - (j : ℚ) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hj' : j < k := Nat.lt_of_succ_le hj
      have hstep := hrun.step ⟨j, hj'⟩
      have hdrop := ((isLRF_iff.mp loop1_isLRF) _ _ hstep).2
      have ihj := ih (le_of_lt hj')
      have hcast : (⟨j, hj'⟩ : Fin k).castSucc = ⟨j, Nat.lt_succ_of_le (le_of_lt hj')⟩ := rfl
      have hsucc : (⟨j, hj'⟩ : Fin k).succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ := rfl
      rw [hcast, hsucc] at hdrop
      push_cast
      linarith
  have hlast_step := hrun.step ⟨k - 1, by omega⟩
  have hlast_nn := ((isLRF_iff.mp loop1_isLRF) _ _ hlast_step).1
  have hprev := hdec (k - 1) (Nat.sub_le k 1)
  have hcast : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := rfl
  rw [hcast] at hlast_nn
  have hs0 : loop1LRF.eval (s 0) = x₀ 1 - x₀ 0 := by
    rw [hrun.start, AffineFun.eval_eq_dotProduct_add]
    simp [loop1LRF, dotProduct, Fin.sum_univ_two]
    ring
  have hk_cast : (k : ℚ) = ((k - 1 : ℕ) : ℚ) + 1 := by
    have : k = (k - 1) + 1 := by omega
    exact_mod_cast this
  rw [hs0] at hprev
  linarith

end Loop1

/-! ### Loop (2) (`eq:intro:loop_xyz`, `main.tex:375-381, 400-402`) -/

section Loop2

/-- Loop (2) (`eq:intro:loop_xyz`, `main.tex:375-381`):
`while (x ≥ 0) do x' = x + y, y' = y + z, z' = z - 1` on variables `(x, y, z)` (`Fin 3 → ℚ`). -/
def loop2 : SLCLoop ℚ 7 3 where
  matX := ![
    ![-1, 0, 0],
    ![1, 1, 0],
    ![-1, -1, 0],
    ![0, 1, 1],
    ![0, -1, -1],
    ![0, 0, 1],
    ![0, 0, -1]
  ]
  matX' := ![
    ![0, 0, 0],
    ![-1, 0, 0],
    ![1, 0, 0],
    ![0, -1, 0],
    ![0, 1, 0],
    ![0, 0, -1],
    ![0, 0, 1]
  ]
  rhs := ![0, 0, 0, 0, 0, 1, -1]

/-- Explicit characterization of transitions of `loop2`. -/
theorem loop2_step_iff (s s' : Fin 3 → ℚ) :
    loop2.step s s' ↔
      0 ≤ s 0 ∧ s' 0 = s 0 + s 1 ∧ s' 1 = s 1 + s 2 ∧ s' 2 = s 2 - 1 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    simp [loop2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hx', hy', hz'⟩ i
    fin_cases i <;>
      simp [loop2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Explicit characterization of integer transitions of `loop2`. -/
theorem loop2_intStep_iff (s s' : Fin 3 → ℤ) :
    loop2.intStep s s' ↔
      0 ≤ s 0 ∧ s' 0 = s 0 + s 1 ∧ s' 1 = s 1 + s 2 ∧ s' 2 = s 2 - 1 := by
  rw [SLCLoop.intStep_iff, loop2_step_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨by exact_mod_cast h0, ?_, ?_, ?_⟩
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact_mod_cast h3

/-- Loop (2) admits no linear ranking function over `ℚ` (`main.tex:380`). -/
theorem loop2_no_isLRF : ¬ ∃ ρ : AffineFun ℚ 3, IsLRF loop2.step ρ := by
  rintro ⟨ρ, hρ⟩
  rw [isLRF_iff] at hρ
  have hstep : ∀ y z : ℚ, loop2.step ![0, y, z] ![y, y + z, z - 1] := by
    intro y z
    rw [loop2_step_iff]
    simp
  have hnn : ∀ y z : ℚ, 0 ≤ ρ.coeff 1 * y + ρ.coeff 2 * z + ρ.const := by
    intro y z
    have h := (hρ _ _ (hstep y z)).1
    rw [AffineFun.eval_eq_dotProduct_add] at h
    simpa [dotProduct, Fin.sum_univ_three] using h
  have hc2 : ρ.coeff 2 = 0 := by
    by_contra hne
    have hbad := hnn 0 (-(ρ.const + 1) / ρ.coeff 2)
    have hmul : ρ.coeff 2 * (-(ρ.const + 1) / ρ.coeff 2) = -(ρ.const + 1) :=
      mul_div_cancel₀ _ hne
    linarith
  have h00 := (hρ _ _ (hstep 0 0)).2
  rw [AffineFun.eval_eq_dotProduct_add, AffineFun.eval_eq_dotProduct_add] at h00
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, mul_zero, zero_add, add_zero, hc2, zero_mul] at h00
  linarith

/-- Loop (2) admits no integer linear ranking function (`main.tex:380`). -/
theorem loop2_int_no_isLRF : ¬ ∃ ρ : AffineFun ℤ 3, IsLRF loop2.intStep ρ := by
  rintro ⟨ρ, hρ⟩
  rw [isLRF_iff] at hρ
  have hstep : ∀ y z : ℤ, loop2.intStep ![0, y, z] ![y, y + z, z - 1] := by
    intro y z
    rw [loop2_intStep_iff]
    simp
  have hnn : ∀ y z : ℤ, 0 ≤ ρ.coeff 1 * y + ρ.coeff 2 * z + ρ.const := by
    intro y z
    have h := (hρ _ _ (hstep y z)).1
    rw [AffineFun.eval_eq_dotProduct_add] at h
    simpa [dotProduct, Fin.sum_univ_three] using h
  have hc2 : ρ.coeff 2 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hbad := hnn 0 (max 0 ρ.const + 1)
      nlinarith [le_max_left 0 ρ.const, le_max_right 0 ρ.const]
    · have hbad := hnn 0 (-(max 0 ρ.const + 1))
      nlinarith [le_max_left 0 ρ.const, le_max_right 0 ρ.const]
  have h00 := (hρ _ _ (hstep 0 0)).2
  rw [AffineFun.eval_eq_dotProduct_add, AffineFun.eval_eq_dotProduct_add] at h00
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, mul_zero, zero_add, add_zero, hc2, zero_mul] at h00
  linarith

/-- Loop (2) admits no depth-2 MΦRF over `ℚ` (witnessed by a depth-2 displacement chain). -/
theorem loop2_no_mPhiRF_depth2 : ¬ ∃ ρ : Fin 2 → AffineFun ℚ 3, IsMPhiRF loop2.step ρ := by
  rw [exists_isMPhiRF_iff_not_dispWitness]
  push Not
  have hmem0 : loop2.toDisp.mem ![0, 0, 0] ![0, 0, -1] := by
    have h := (loop2.step_iff_toDisp_mem ![0, 0, 0] ![0, 0, -1]).mp
      ((loop2_step_iff _ _).mpr ⟨le_rfl, by norm_num, by norm_num, by norm_num⟩)
    have hsub : (![0, 0, -1] : Fin 3 → ℚ) - ![0, 0, 0] = ![0, 0, -1] := by
      ext i; fin_cases i <;> norm_num
    rwa [hsub] at h
  have hhom : ∀ u v : Fin 3 → ℚ,
      0 ≤ u 0 → v 0 = u 1 → v 1 = u 2 → v 2 = 0 → loop2.toDisp.homMem u v := by
    intro u v hu0 hv0 hv1 hv2
    rw [DispLoop.homMem_iff_forall_mem hmem0]
    intro t ht
    have hstep : loop2.step (![0, 0, 0] + t • u)
        ((![0, 0, 0] + t • u) + (![0, 0, -1] + t • v)) := by
      rw [loop2_step_iff]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hz0 : (![0, 0, 0] : Fin 3 → ℚ) 0 = 0 := rfl
      have hz1 : (![0, 0, 0] : Fin 3 → ℚ) 1 = 0 := rfl
      have hz2 : (![0, 0, 0] : Fin 3 → ℚ) 2 = 0 := rfl
      have hd0 : (![0, 0, -1] : Fin 3 → ℚ) 0 = 0 := rfl
      have hd1 : (![0, 0, -1] : Fin 3 → ℚ) 1 = 0 := rfl
      have hd2 : (![0, 0, -1] : Fin 3 → ℚ) 2 = -1 := rfl
      rw [hz0, hz1, hz2, hd0, hd1, hd2]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have h := (loop2.step_iff_toDisp_mem _ _).mp hstep
    simpa [add_sub_cancel_left] using h
  refine ⟨⟨![0, 0, 0], ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], isDispChain_iff.mpr ⟨?_, ?_⟩⟩⟩
  · simpa using hmem0
  · intro j
    fin_cases j
    · exact hhom ![0, 0, -1] ![0, -1, 0] (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hhom ![0, -1, 0] ![-1, 0, 0] (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact integer MΦRF tuple `⟨z, y, x⟩` stated for Loop (2) (`main.tex:380-381, 400-402`). -/
def loop2IntMPhiRF : Fin 3 → AffineFun ℤ 3 :=
  ![⟨![0, 0, 1], 0⟩, ⟨![0, 1, 0], 0⟩, ⟨![1, 0, 0], 0⟩]

/-- Over `ℤ`, the exact tuple `⟨z, y, x⟩` from the paper is a depth-3 MΦRF for Loop (2)
(`main.tex:380-381, 400-402`). -/
theorem loop2_int_isMPhiRF_zyx : IsMPhiRF loop2.intStep loop2IntMPhiRF := by
  rw [isMPhiRF_iff]
  intro s s' h
  obtain ⟨hx, hx', hy', hz'⟩ := (loop2_intStep_iff s s').mp h
  have h0 : (loop2IntMPhiRF 0).eval s = s 2 ∧ (loop2IntMPhiRF 0).eval s' = s' 2 := by
    simp [loop2IntMPhiRF, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
  have h1 : (loop2IntMPhiRF 1).eval s = s 1 ∧ (loop2IntMPhiRF 1).eval s' = s' 1 := by
    simp [loop2IntMPhiRF, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
  have h2 : (loop2IntMPhiRF 2).eval s = s 0 ∧ (loop2IntMPhiRF 2).eval s' = s' 0 := by
    simp [loop2IntMPhiRF, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
  by_cases hz : 0 ≤ s 2
  · refine ⟨0, by omega, fun j hj ↦ ?_, fun j hj ↦ (Fin.not_lt_zero j hj).elim⟩
    fin_cases j
    · change 1 ≤ (loop2IntMPhiRF 0).eval s - (loop2IntMPhiRF 0).eval s'; omega
    · exact (not_le_of_gt (show (0 : Fin 3) < 1 by decide) hj).elim
    · exact (not_le_of_gt (show (0 : Fin 3) < 2 by decide) hj).elim
  · by_cases hy : 0 ≤ s 1
    · refine ⟨1, by omega, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases j
        · change 1 ≤ (loop2IntMPhiRF 0).eval s - (loop2IntMPhiRF 0).eval s'; omega
        · change 1 ≤ (loop2IntMPhiRF 1).eval s - (loop2IntMPhiRF 1).eval s'; omega
        · exact (not_le_of_gt (show (1 : Fin 3) < 2 by decide) hj).elim
      · fin_cases j
        · change (loop2IntMPhiRF 0).eval s < 0; omega
        · exact (lt_irrefl _ hj).elim
        · exact (not_lt_of_ge (show (1 : Fin 3) ≤ 2 by decide) hj).elim
    · refine ⟨2, by omega, fun j _ ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases j
        · change 1 ≤ (loop2IntMPhiRF 0).eval s - (loop2IntMPhiRF 0).eval s'; omega
        · change 1 ≤ (loop2IntMPhiRF 1).eval s - (loop2IntMPhiRF 1).eval s'; omega
        · change 1 ≤ (loop2IntMPhiRF 2).eval s - (loop2IntMPhiRF 2).eval s'; omega
      · fin_cases j
        · change (loop2IntMPhiRF 0).eval s < 0; omega
        · change (loop2IntMPhiRF 1).eval s < 0; omega
        · exact (lt_irrefl _ hj).elim

/-- Rational version of the unshifted tuple `⟨z, y, x⟩`. -/
def loop2RatUnshifted : Fin 3 → AffineFun ℚ 3 :=
  ![⟨![0, 0, 1], 0⟩, ⟨![0, 1, 0], 0⟩, ⟨![1, 0, 0], 0⟩]

/-- Over `ℚ`, the unshifted tuple `⟨z, y, x⟩` is NOT an MΦRF for Loop (2), witnessed by the
transition `(0, 0, -1/2) → (0, -1/2, -3/2)` where `z < 0` yet `y - y' = 1/2 < 1`. -/
theorem loop2_rat_zyx_not_isMPhiRF : ¬ IsMPhiRF loop2.step loop2RatUnshifted := by
  intro h
  have hstep : loop2.step ![0, 0, -1 / 2] ![0, -1 / 2, -3 / 2] := by
    rw [loop2_step_iff]
    norm_num
  obtain ⟨i, hnn, hdec, _⟩ := (isMPhiRF_iff.mp h) _ _ hstep
  have hdec_i := hdec i le_rfl
  fin_cases i
  · simp [loop2RatUnshifted, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
      at hnn
    linarith
  · simp [loop2RatUnshifted, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
      at hdec_i
    linarith
  · simp [loop2RatUnshifted, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
      at hdec_i
    linarith

/-- Shifted rational depth-3 NRF / MΦRF `⟨z + 1, y + 1, x⟩` for Loop (2) over `ℚ`. -/
def loop2RatNRF : Fin 3 → AffineFun ℚ 3 :=
  ![⟨![0, 0, 1], 1⟩, ⟨![0, 1, 0], 1⟩, ⟨![1, 0, 0], 0⟩]

/-- `⟨z + 1, y + 1, x⟩` is a depth-3 nested ranking function for Loop (2) over `ℚ`. -/
theorem loop2_rat_isNRF : IsNRF loop2.step loop2RatNRF := by
  rw [isNRF_iff]
  intro s s' h
  obtain ⟨hx, hx', hy', hz'⟩ := (loop2_step_iff s s').mp h
  have h0 : (loop2RatNRF 0).eval s = s 2 + 1 ∧ (loop2RatNRF 0).eval s' = s' 2 + 1 := by
    simp [loop2RatNRF, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
  have h1 : (loop2RatNRF 1).eval s = s 1 + 1 ∧ (loop2RatNRF 1).eval s' = s' 1 + 1 := by
    simp [loop2RatNRF, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
  have h2 : (loop2RatNRF 2).eval s = s 0 ∧ (loop2RatNRF 2).eval s' = s' 0 := by
    simp [loop2RatNRF, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · change 1 ≤ (loop2RatNRF 0).eval s - (loop2RatNRF 0).eval s'
    linarith
  · intro i hi
    fin_cases i
    · exact (lt_irrefl 0 hi).elim
    · change 1 ≤ (loop2RatNRF 1).eval s - (loop2RatNRF 1).eval s' + (loop2RatNRF 0).eval s
      linarith
    · change 1 ≤ (loop2RatNRF 2).eval s - (loop2RatNRF 2).eval s' + (loop2RatNRF 1).eval s
      linarith
  · change 0 ≤ (loop2RatNRF 2).eval s
    linarith

/-- `⟨z + 1, y + 1, x⟩` is a depth-3 MΦRF for Loop (2) over `ℚ`. -/
theorem loop2_rat_isMPhiRF : IsMPhiRF loop2.step loop2RatNRF :=
  isNRF_imp_isMPhiRF loop2_rat_isNRF

/-- Loop (2) terminates over `ℚ` (`main.tex:380-381`). -/
theorem loop2_terminating : Relation.Terminating loop2.step :=
  terminating_of_isMPhiRF loop2_rat_isMPhiRF

/-- Loop (2) terminates over `ℤ` (`main.tex:380-381`). -/
theorem loop2_int_terminating : Relation.Terminating loop2.intStep := by
  refine terminating_int_of_isMPhiRF (R := loop2.intStep) (ρ := loop2RatNRF) ?_
  intro u v huv
  have hstep := (SLCLoop.intStep_iff loop2 u v).mp huv
  obtain ⟨i, hi0, hdec, hneg⟩ := (isMPhiRF_iff.mp loop2_rat_isMPhiRF) _ _ hstep
  refine ⟨i, by rwa [AffineFun.evalInt_eq], fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simpa only [AffineFun.evalInt_eq] using hdec j hj
  · simpa only [AffineFun.evalInt_eq] using hneg j hj

/-- Loop (2) satisfies an unconditional linear iteration bound over `ℚ` (`main.tex:458-459`). -/
theorem loop2_linear_iteration_bound :
    ∃ C B : ℚ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ x₀ k s, IsRun loop2.step x₀ k s → (k : ℚ) ≤ C * (∑ i : Fin 3, |x₀ i|) + B :=
  mPhiRF_linear_iteration_bound (L := loop2) ⟨loop2RatNRF, loop2_rat_isMPhiRF⟩

end Loop2

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

/-- Non-degenerate 2-variable bounded terminating rational SLC loop:
`1 ≤ x ≤ 10, 0 ≤ y ≤ 10, x' = x - 1, y' = y`. -/
def boundedTermLoop : SLCLoop ℚ 8 2 where
  matX := ![
    ![-1, 0],
    ![1, 0],
    ![0, -1],
    ![0, 1],
    ![1, 0],
    ![-1, 0],
    ![0, 1],
    ![0, -1]
  ]
  matX' := ![
    ![0, 0],
    ![0, 0],
    ![0, 0],
    ![0, 0],
    ![-1, 0],
    ![1, 0],
    ![0, -1],
    ![0, 1]
  ]
  rhs := ![-1, 10, 0, 10, 1, -1, 0, 0]

/-- Explicit characterization of transitions of `boundedTermLoop`. -/
theorem boundedTermLoop_step_iff (s s' : Fin 2 → ℚ) :
    boundedTermLoop.step s s' ↔
      1 ≤ s 0 ∧ s 0 ≤ 10 ∧ 0 ≤ s 1 ∧ s 1 ≤ 10 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [boundedTermLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i
    fin_cases i <;>
      simp [boundedTermLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith

/-- `boundedTermLoop` is bounded, nonempty, and admits the LRF `ρ(x, y) = x`. -/
theorem boundedTermLoop_witness :
    boundedTermLoop.IsBounded ∧
      boundedTermLoop.step ![5, 3] ![4, 3] ∧
      IsLRF boundedTermLoop.step ⟨![1, 0], 0⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SLCLoop.isBounded_iff]
    refine ⟨10, fun s s' h i ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (boundedTermLoop_step_iff s s').mp h
    fin_cases i
    · change |s 0| ≤ 10 ∧ |s' 0| ≤ 10
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · change |s 1| ≤ 10 ∧ |s' 1| ≤ 10
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [boundedTermLoop_step_iff]
    norm_num
  · rw [isLRF_iff]
    intro s s' h
    obtain ⟨h1, _, _, _, h5, _⟩ := (boundedTermLoop_step_iff s s').mp h
    simp only [AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    refine ⟨by linarith, by linarith⟩

/-- Non-degenerate 2-variable bounded non-terminating rational SLC loop:
`0 ≤ x ≤ 1, 0 ≤ y ≤ 1, x' = x, y' = y`, witnessing
`bounded_slc_not_terminating_iff_exists_fixpoint`. -/
def boundedFixLoop : SLCLoop ℚ 8 2 where
  matX := ![
    ![-1, 0],
    ![1, 0],
    ![0, -1],
    ![0, 1],
    ![1, 0],
    ![-1, 0],
    ![0, 1],
    ![0, -1]
  ]
  matX' := ![
    ![0, 0],
    ![0, 0],
    ![0, 0],
    ![0, 0],
    ![-1, 0],
    ![1, 0],
    ![0, -1],
    ![0, 1]
  ]
  rhs := ![0, 1, 0, 1, 0, 0, 0, 0]

/-- `boundedFixLoop` is bounded, has fixpoint `(1, 1)`, and does not terminate. -/
theorem boundedFixLoop_witness :
    boundedFixLoop.IsBounded ∧
      boundedFixLoop.step ![1, 1] ![1, 1] ∧
      ¬ Relation.Terminating boundedFixLoop.step := by
  have hstep_iff : ∀ s s' : Fin 2 → ℚ, boundedFixLoop.step s s' ↔
      0 ≤ s 0 ∧ s 0 ≤ 1 ∧ 0 ≤ s 1 ∧ s 1 ≤ 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 := by
    intro s s'
    rw [SLCLoop.step_iff]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
      simp [boundedFixLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        at h0 h1 h2 h3 h4 h5 h6 h7
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i
      fin_cases i <;>
        simp [boundedFixLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        linarith
  have hb : boundedFixLoop.IsBounded := by
    rw [SLCLoop.isBounded_iff]
    refine ⟨1, fun s s' h i ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (hstep_iff s s').mp h
    fin_cases i
    · change |s 0| ≤ 1 ∧ |s' 0| ≤ 1
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · change |s 1| ≤ 1 ∧ |s' 1| ≤ 1
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hfix : boundedFixLoop.step ![1, 1] ![1, 1] := (hstep_iff _ _).mpr (by norm_num)
  exact ⟨hb, hfix, (bounded_slc_not_terminating_iff_exists_fixpoint hb).mpr ⟨![1, 1], hfix⟩⟩

/-- Non-degenerate 2-variable non-terminating rational SLC loop `x ≥ 0, x' = x + 1, y' = y` whose
elimination sequence immediately stabilizes at a nonempty fixed point, witnessing
`not_terminating_of_elimIter_fixed`. -/
def nonTermFixedLoop : SLCLoop ℚ 5 2 where
  matX := ![
    ![-1, 0],
    ![1, 0],
    ![-1, 0],
    ![0, 1],
    ![0, -1]
  ]
  matX' := ![
    ![0, 0],
    ![-1, 0],
    ![1, 0],
    ![0, -1],
    ![0, 1]
  ]
  rhs := ![0, -1, 1, 0, 0]

/-- `nonTermFixedLoop` has a nonempty elimination fixed point at step 0 and does not terminate. -/
theorem nonTermFixedLoop_witness :
    elimIter 1 nonTermFixedLoop.polyhedron = elimIter 0 nonTermFixedLoop.polyhedron ∧
      (elimIter 0 nonTermFixedLoop.polyhedron).Nonempty ∧
      ¬ Relation.Terminating nonTermFixedLoop.step := by
  have hstep_iff : ∀ s s' : Fin 2 → ℚ, nonTermFixedLoop.step s s' ↔
      0 ≤ s 0 ∧ s' 0 = s 0 + 1 ∧ s' 1 = s 1 := by
    intro s s'
    rw [SLCLoop.step_iff]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      simp [nonTermFixedLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3 h4
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i <;>
        simp [nonTermFixedLoop, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        linarith
  have hfix : elimIter 1 nonTermFixedLoop.polyhedron = elimIter 0 nonTermFixedLoop.polyhedron := by
    rw [elimIter_succ, elimIter_zero]
    apply Set.Subset.antisymm
    · exact elimStep_subset nonTermFixedLoop.polyhedron
    · intro p hp
      rw [mem_elimStep_iff]
      refine ⟨hp, fun φ hφ ↦ ?_⟩
      have hmem : ∀ x y : ℚ, 0 ≤ x → 0 ≤ φ.coeff 0 * x + φ.coeff 1 * y + φ.const := by
        intro x y hx
        have hq : (![x, y], ![x + 1, y]) ∈ nonTermFixedLoop.polyhedron := by
          rw [SLCLoop.mem_polyhedron_iff, hstep_iff]
          simp [hx]
        have hnn := hφ _ hq
        rw [AffineFun.eval_eq_dotProduct_add] at hnn
        simpa [dotProduct, Fin.sum_univ_two] using hnn
      have hc0 : 0 ≤ φ.coeff 0 := by
        by_contra hneg
        push Not at hneg
        let x : ℚ := (max 0 φ.const + 1) / (-φ.coeff 0)
        have hx0 : 0 ≤ x := div_nonneg (by linarith [le_max_left 0 φ.const]) (by linarith)
        have hbad := hmem x 0 hx0
        have hmul : φ.coeff 0 * x = -(max 0 φ.const + 1) := by
          have : (-φ.coeff 0) * x = max 0 φ.const + 1 :=
            mul_div_cancel₀ _ (by linarith)
          linarith
        linarith [le_max_right 0 φ.const]
      obtain ⟨_, hp0, hp1⟩ := (hstep_iff p.1 p.2).mp ((SLCLoop.mem_polyhedron_iff _ _).mp hp)
      rw [AffineFun.eval_eq_dotProduct_add, AffineFun.eval_eq_dotProduct_add]
      simp only [dotProduct, Fin.sum_univ_two, hp0, hp1]
      linarith
  have hne : (elimIter 0 nonTermFixedLoop.polyhedron).Nonempty := by
    rw [elimIter_zero]
    refine ⟨(![0, 0], ![1, 0]), ?_⟩
    rw [SLCLoop.mem_polyhedron_iff, hstep_iff]
    norm_num
  exact ⟨hfix, hne, not_terminating_of_elimIter_fixed hne hfix⟩

end Witnesses

end

end Papers.arxiv_2109_04630
