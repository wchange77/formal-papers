module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Cao, Hongfei Zhu, Yuping Zhao, Dou
   Li, "Nonuniform Quantized Decoder for Polar Codes with Minimum Distortion Quantizer",
   arXiv:2011.07202 (v1), https://arxiv.org/abs/2011.07202v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07202.ChannelDensity
public import Papers.arxiv_2011_07202.PolarCodes
public import Papers.arxiv_2011_07202.QuantizerPartition

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Repaired Statements

This module formalizes compiling counterexamples on genuine carriers and sharp repaired
statements for four compiled-source discrepancies in `CL.tex`
(`arXiv:2011.07202v1`), proved under standard Lean axioms:

1. **Eq. (17) (`CL.tex`, line 205) and Algorithm 1 (`CL.tex`, lines 236, 248–249) Boundary Index**:
   Writing $c(a' \to a)$ instead of $c(a' + 1 \to a)$ in the Bellman recursion overlaps cluster
   $\{a', \dots, a\}$ with $\{1, \dots, a'\}$ at symbol $a'$ (0-indexed $a' - 1$), inflating the
   2-level dynamic-programming value from $1/6$ to $1/3$ on `![-1, 0, 1]` with uniform weights
   `![1/3, 1/3, 1/3]`. Also, Algorithm 1 `\Ensure` (line 236) writes $a^*_K = K$ instead of
   $a^*_K = M$ (line 253).
2. **Eq. (5) (`CL.tex`, lines 84–87) SC Hard-Decision Sign**:
   Outputting `0` when $\alpha < 0$ on non-frozen bits inverts the LLR convention of Eqs. (2) and
   (6), making the wrong decision `1` on a positive BPSK-AWGN LLR $\mathrm{LLR}(y) = 2 > 0$.
3. **Eq. (7) (`CL.tex`, line 107) AWGN LLR Formula**:
   Writing $\mathrm{LLR}(y) = \sigma^2 y$ instead of $(2/\sigma^2) y$ disagrees with the exact
   log-density ratio $\ln(p(y \mid s = +1)/p(y \mid s = -1))$ (e.g. $1 \neq 2$ at $\sigma = 1,
   y = 1$).
4. **Eq. (3) (`CL.tex`, line 77) Stage Subscript**:
   Writing $\alpha_{i, j + N/2^i}$ instead of $\alpha_{i - 1, j + N/2^i}$ inside the second
   $\mathrm{sign}$ factor references the stage-$i$ output rather than the stage-$(i - 1)$ input.

## Main declarations

* `erratumIntervalCell`, `intervalPartialDistortion`, `buggyBellmanStep`, `repairedBellmanStep`,
  `erratumL`, `erratumP`, `erratum_eq17_counterexample`, `erratum_eq17_repaired_two_stage`,
  `erratum_alg1_ensure_counterexample`.
* `buggySCHardDecision`, `erratum_eq5_counterexample`, `erratum_eq5_repaired_awgn`.
* `buggyAWGNLLR`, `erratum_eq7_counterexample`, `erratum_eq7_repaired`.
* `buggyPolarFWithStageOutput`, `erratum_eq3_subscript_counterexample`, `erratum_eq3_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2011_07202

/-! ### Erratum 1: Eq. (17) and Algorithm 1 Boundary Off-by-One -/

section Erratum1BellmanIndex

/-- Half-open 0-indexed source-symbol interval `{i : Fin M | lo ≤ i.val ∧ i.val < hi}`,
representing the 1-indexed cluster `{lo + 1, ..., hi}`. -/
def erratumIntervalCell (M : ℕ) (lo hi : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M ↦ lo ≤ i.val ∧ i.val < hi

/-- Definitional unfolding of `erratumIntervalCell`. -/
theorem erratumIntervalCell_def (M : ℕ) (lo hi : ℕ) :
    erratumIntervalCell M lo hi = Finset.univ.filter fun i : Fin M ↦ lo ≤ i.val ∧ i.val < hi := rfl

/-- Pointwise evaluation of `erratumIntervalCell`. -/
@[simp, grind =]
theorem erratumIntervalCell_apply (M : ℕ) (lo hi : ℕ) :
    erratumIntervalCell M lo hi = Finset.univ.filter fun i : Fin M ↦ lo ≤ i.val ∧ i.val < hi := rfl

/-- Minimum partial distortion `c(lo + 1 → hi)` of the contiguous cluster `{lo, ..., hi - 1}`
in 0-indexed coordinates at its optimal centroid `optReconstruction`. -/
noncomputable def intervalPartialDistortion {M : ℕ} (l p : Fin M → ℝ) (lo hi : ℕ) : ℝ :=
  cellDistortion l p (erratumIntervalCell M lo hi)
    (optReconstruction l p (erratumIntervalCell M lo hi))

/-- Definitional unfolding of `intervalPartialDistortion`. -/
theorem intervalPartialDistortion_def {M : ℕ} (l p : Fin M → ℝ) (lo hi : ℕ) :
    intervalPartialDistortion l p lo hi =
      cellDistortion l p (erratumIntervalCell M lo hi)
        (optReconstruction l p (erratumIntervalCell M lo hi)) :=
  rfl

/-- Pointwise evaluation of `intervalPartialDistortion`. -/
@[simp, grind =]
theorem intervalPartialDistortion_apply {M : ℕ} (l p : Fin M → ℝ) (lo hi : ℕ) :
    intervalPartialDistortion l p lo hi =
      cellDistortion l p (erratumIntervalCell M lo hi)
        (optReconstruction l p (erratumIntervalCell M lo hi)) :=
  rfl

/-- Bellman transition from `CL.tex` Eq. (17) (line 205) and Algorithm 1 (lines 248–249) using
`c(a' → a)`, which covers 0-indexed symbols `{a' - 1, ..., a - 1}` and double-counts `a' - 1`. -/
noncomputable def buggyBellmanStep {M : ℕ} (l p : Fin M → ℝ) (prevCost : ℕ → ℝ)
    (k a : ℕ) : ℝ :=
  if h : k ≤ a then
    (Finset.Icc (k - 1) (a - 1)).inf' ⟨k - 1, Finset.left_mem_Icc.mpr (by omega)⟩
      (fun a' ↦ prevCost a' + intervalPartialDistortion l p (a' - 1) a)
  else 0

/-- Definitional unfolding of `buggyBellmanStep`. -/
theorem buggyBellmanStep_def {M : ℕ} (l p : Fin M → ℝ) (prevCost : ℕ → ℝ) (k a : ℕ) :
    buggyBellmanStep l p prevCost k a =
      if h : k ≤ a then
        (Finset.Icc (k - 1) (a - 1)).inf' ⟨k - 1, Finset.left_mem_Icc.mpr (by omega)⟩
          (fun a' ↦ prevCost a' + intervalPartialDistortion l p (a' - 1) a)
      else 0 := rfl

/-- Pointwise evaluation of `buggyBellmanStep`. -/
@[simp, grind =]
theorem buggyBellmanStep_apply {M : ℕ} (l p : Fin M → ℝ) (prevCost : ℕ → ℝ) (k a : ℕ) :
    buggyBellmanStep l p prevCost k a =
      if h : k ≤ a then
        (Finset.Icc (k - 1) (a - 1)).inf' ⟨k - 1, Finset.left_mem_Icc.mpr (by omega)⟩
          (fun a' ↦ prevCost a' + intervalPartialDistortion l p (a' - 1) a)
      else 0 := rfl

/-- Repaired Bellman transition using `c(a' + 1 → a)`, which covers the disjoint 0-indexed
cluster `{a', ..., a - 1}` matching Eq. (16) (`CL.tex`, line 199). -/
noncomputable def repairedBellmanStep {M : ℕ} (l p : Fin M → ℝ) (prevCost : ℕ → ℝ)
    (k a : ℕ) : ℝ :=
  if h : k ≤ a then
    (Finset.Icc (k - 1) (a - 1)).inf' ⟨k - 1, Finset.left_mem_Icc.mpr (by omega)⟩
      (fun a' ↦ prevCost a' + intervalPartialDistortion l p a' a)
  else 0

/-- Definitional unfolding of `repairedBellmanStep`. -/
theorem repairedBellmanStep_def {M : ℕ} (l p : Fin M → ℝ) (prevCost : ℕ → ℝ) (k a : ℕ) :
    repairedBellmanStep l p prevCost k a =
      if h : k ≤ a then
        (Finset.Icc (k - 1) (a - 1)).inf' ⟨k - 1, Finset.left_mem_Icc.mpr (by omega)⟩
          (fun a' ↦ prevCost a' + intervalPartialDistortion l p a' a)
      else 0 := rfl

/-- Pointwise evaluation of `repairedBellmanStep`. -/
@[simp, grind =]
theorem repairedBellmanStep_apply {M : ℕ} (l p : Fin M → ℝ) (prevCost : ℕ → ℝ) (k a : ℕ) :
    repairedBellmanStep l p prevCost k a =
      if h : k ≤ a then
        (Finset.Icc (k - 1) (a - 1)).inf' ⟨k - 1, Finset.left_mem_Icc.mpr (by omega)⟩
          (fun a' ↦ prevCost a' + intervalPartialDistortion l p a' a)
      else 0 := rfl

/-- Strictly increasing 3-symbol LLR alphabet `![-1, 0, 1]` satisfying Eq. (15) of `CL.tex`. -/
noncomputable def erratumL : Fin 3 → ℝ := ![-1, 0, 1]

/-- Uniform probability distribution `![1 / 3, 1 / 3, 1 / 3]` on 3 symbols. -/
noncomputable def erratumP : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

/-- `erratumL` is strictly increasing. -/
theorem strictMono_erratumL : StrictMono erratumL := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [erratumL]

/-- `erratumP` is strictly positive and sums to `1`. -/
theorem erratumP_prob : (∀ i : Fin 3, 0 < erratumP i) ∧ ∑ i : Fin 3, erratumP i = 1 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [erratumP]
  · simp [Fin.sum_univ_three, erratumP]
    norm_num

private lemma erratumIntervalCell_three_zero_one : erratumIntervalCell 3 0 1 = {0} := by
  ext i; fin_cases i <;> simp [erratumIntervalCell_apply]

private lemma erratumIntervalCell_three_zero_two : erratumIntervalCell 3 0 2 = {0, 1} := by
  ext i; fin_cases i <;> simp [erratumIntervalCell_apply]

private lemma erratumIntervalCell_three_zero_three : erratumIntervalCell 3 0 3 = {0, 1, 2} := by
  ext i; fin_cases i <;> simp [erratumIntervalCell_apply]

private lemma erratumIntervalCell_three_one_three : erratumIntervalCell 3 1 3 = {1, 2} := by
  ext i; fin_cases i <;> simp [erratumIntervalCell_apply]

private lemma erratumIntervalCell_three_two_three : erratumIntervalCell 3 2 3 = {2} := by
  ext i; fin_cases i <;> simp [erratumIntervalCell_apply]

private lemma partialDist_erratum_0_1 : intervalPartialDistortion erratumL erratumP 0 1 = 0 := by
  rw [intervalPartialDistortion_apply, erratumIntervalCell_three_zero_one, optReconstruction_def,
    cellDistortion_def]
  norm_num [erratumL, erratumP]

private lemma partialDist_erratum_0_2 :
    intervalPartialDistortion erratumL erratumP 0 2 = 1 / 6 := by
  rw [intervalPartialDistortion_apply, erratumIntervalCell_three_zero_two, optReconstruction_def,
    cellDistortion_def]
  norm_num [erratumL, erratumP]

private lemma partialDist_erratum_0_3 :
    intervalPartialDistortion erratumL erratumP 0 3 = 2 / 3 := by
  rw [intervalPartialDistortion_apply, erratumIntervalCell_three_zero_three, optReconstruction_def,
    cellDistortion_def]
  norm_num [erratumL, erratumP]

private lemma partialDist_erratum_1_3 :
    intervalPartialDistortion erratumL erratumP 1 3 = 1 / 6 := by
  rw [intervalPartialDistortion_apply, erratumIntervalCell_three_one_three, optReconstruction_def,
    cellDistortion_def]
  norm_num [erratumL, erratumP]

private lemma partialDist_erratum_2_3 : intervalPartialDistortion erratumL erratumP 2 3 = 0 := by
  rw [intervalPartialDistortion_apply, erratumIntervalCell_three_two_three, optReconstruction_def,
    cellDistortion_def]
  norm_num [erratumL, erratumP]

private theorem isContiguousBoundaries_erratum : IsContiguousBoundaries 3 2 ![0, 2, 3] := by
  refine ⟨rfl, rfl, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

private theorem contiguousDistortion_erratum :
    contiguousDistortion erratumL erratumP ![0, 2, 3] = 1 / 6 := by
  have ha := isContiguousBoundaries_erratum
  have hopt : contiguousOptLevels erratumL erratumP ![0, 2, 3] = ![-1 / 2, 1] := by
    funext k
    fin_cases k <;> dsimp
    · have hcell : quantizerCell (contiguousAssign 3 2 ![0, 2, 3]) 0 = {0, 1} := by
        ext i
        rw [mem_quantizerCell_iff, contiguousAssign_eq_iff ha]
        fin_cases i <;> simp
      rw [contiguousOptLevels_def, hcell, optReconstruction_def]
      norm_num [erratumL, erratumP]
    · have hcell : quantizerCell (contiguousAssign 3 2 ![0, 2, 3]) 1 = {2} := by
        ext i
        rw [mem_quantizerCell_iff, contiguousAssign_eq_iff ha]
        fin_cases i <;> simp
      rw [contiguousOptLevels_def, hcell, optReconstruction_def]
      norm_num [erratumL, erratumP]
  rw [contiguousDistortion_eq, hopt, quantizerDistortion_eq_sum_univ, Fin.sum_univ_three]
  have h0 : contiguousAssign 3 2 ![0, 2, 3] 0 = 0 :=
    (contiguousAssign_eq_iff ha 0 0).mpr (by simp)
  have h1 : contiguousAssign 3 2 ![0, 2, 3] 1 = 0 :=
    (contiguousAssign_eq_iff ha 1 0).mpr (by simp)
  have h2 : contiguousAssign 3 2 ![0, 2, 3] 2 = 1 :=
    (contiguousAssign_eq_iff ha 2 1).mpr (by simp)
  rw [h0, h1, h2]
  norm_num [erratumL, erratumP]

private lemma inf'_Icc_one_two (f : ℕ → ℝ) (hne : (Finset.Icc (2 - 1) (3 - 1)).Nonempty) :
    (Finset.Icc (2 - 1) (3 - 1)).inf' hne f = min (f 1) (f 2) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le f (by decide)) (Finset.inf'_le f (by decide))
  · refine Finset.le_inf' hne f fun x hx ↦ ?_
    have hx' : x = 1 ∨ x = 2 := by
      rw [Finset.mem_Icc] at hx
      omega
    rcases hx' with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **Erratum 1 counterexample (`CL.tex`, Eq. (17) line 205 & Algorithm 1 lines 248–249)**:
On the 3-symbol distribution `erratumL = ![-1, 0, 1]`, `erratumP = ![1/3, 1/3, 1/3]` with `K = 2`,
the overlapping Bellman transition `buggyBellmanStep` evaluates to `1 / 3`, strictly exceeding
the optimal 2-level distortion `contiguousDistortion erratumL erratumP ![0, 2, 3] = 1 / 6` (which
`repairedBellmanStep` matches). -/
theorem erratum_eq17_counterexample :
    let prevCost : ℕ → ℝ := fun a' ↦ intervalPartialDistortion erratumL erratumP 0 a'
    contiguousDistortion erratumL erratumP ![0, 2, 3] = 1 / 6 ∧
      repairedBellmanStep erratumL erratumP prevCost 2 3 = 1 / 6 ∧
      buggyBellmanStep erratumL erratumP prevCost 2 3 = 1 / 3 ∧
      contiguousDistortion erratumL erratumP ![0, 2, 3] <
        buggyBellmanStep erratumL erratumP prevCost 2 3 := by
  dsimp only
  have hrep :
      repairedBellmanStep erratumL erratumP
          (fun a' ↦ intervalPartialDistortion erratumL erratumP 0 a') 2 3 = 1 / 6 := by
    rw [repairedBellmanStep_apply, dite_eq_left (by decide : 2 ≤ 3)]
    refine (inf'_Icc_one_two _ _).trans ?_
    rw [partialDist_erratum_0_1, partialDist_erratum_1_3,
      partialDist_erratum_0_2, partialDist_erratum_2_3]
    norm_num
  have hbug :
      buggyBellmanStep erratumL erratumP
          (fun a' ↦ intervalPartialDistortion erratumL erratumP 0 a') 2 3 = 1 / 3 := by
    rw [buggyBellmanStep_apply, dite_eq_left (by decide : 2 ≤ 3)]
    refine (inf'_Icc_one_two _ _).trans ?_
    rw [partialDist_erratum_0_1, partialDist_erratum_0_3,
      partialDist_erratum_0_2, partialDist_erratum_1_3]
    norm_num
  rw [contiguousDistortion_erratum, hrep, hbug]
  refine ⟨rfl, rfl, rfl, by norm_num⟩

/-- **Erratum 1 repaired two-stage Bellman bound**: Using disjoint clusters `c(a' + 1 → a)`,
`repairedBellmanStep` lower-bounds `contiguousDistortion l p a` for every contiguous 2-level
boundary sequence `a`. -/
theorem erratum_eq17_repaired_two_stage {M : ℕ} (l p : Fin M → ℝ) {a : Fin 3 → ℕ}
    (ha : IsContiguousBoundaries M 2 a) :
    repairedBellmanStep l p (fun a' ↦ intervalPartialDistortion l p 0 a') 2 M ≤
      contiguousDistortion l p a := by
  have ha0 : a 0 = 0 := ha.1
  have ha2 : a (Fin.last 2) = M := ha.2.1
  have hlt1 : 0 < a 1 := ha0 ▸ ha.2.2 (by decide : (0 : Fin 3) < 1)
  have hlt2 : a 1 < M := ha2 ▸ ha.2.2 (by decide : (1 : Fin 3) < Fin.last 2)
  have h2M : 2 ≤ M := by omega
  have hmem : a 1 ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcell0 : quantizerCell (contiguousAssign M 2 a) 0 = erratumIntervalCell M 0 (a 1) := by
    ext i
    rw [quantizerCell_contiguousAssign ha 0, erratumIntervalCell_apply, Finset.mem_filter,
      Finset.mem_filter]
    simp [ha0]
  have hcell1 : quantizerCell (contiguousAssign M 2 a) 1 = erratumIntervalCell M (a 1) M := by
    ext i
    have hlast : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [quantizerCell_contiguousAssign ha 1, erratumIntervalCell_apply, Finset.mem_filter,
      Finset.mem_filter, hlast, ha2]
    simp
  have hdist :
      contiguousDistortion l p a =
        intervalPartialDistortion l p 0 (a 1) + intervalPartialDistortion l p (a 1) M := by
    rw [contiguousDistortion_eq, quantizerDistortion_def, Fin.sum_univ_two,
      contiguousOptLevels_def, contiguousOptLevels_def, hcell0, hcell1,
      intervalPartialDistortion_apply, intervalPartialDistortion_apply]
  rw [hdist, repairedBellmanStep_apply, dite_eq_left h2M]
  exact Finset.inf'_le
    (fun a' ↦ intervalPartialDistortion l p 0 a' + intervalPartialDistortion l p a' M) hmem

/-- **Algorithm 1 `\Ensure` counterexample (`CL.tex`, line 236 vs. line 253)**: For `M = 3, K = 2`,
setting `a*_K = K = 2` violates `IsContiguousBoundaries 3 2` (leaving symbol `2` uncovered),
whereas `a*_K = M = 3` (line 253) satisfies `IsContiguousBoundaries 3 2`. -/
theorem erratum_alg1_ensure_counterexample :
    ¬ IsContiguousBoundaries 3 2 ![0, 1, 2] ∧ IsContiguousBoundaries 3 2 ![0, 2, 3] := by
  refine ⟨fun h ↦ ?_, isContiguousBoundaries_erratum⟩
  have hlast := h.2.1
  simp at hlast

end Erratum1BellmanIndex

/-! ### Erratum 2: Eq. (5) SC Hard-Decision Sign -/

section Erratum2SCHardDecision

/-- SC leaf decision rule from `CL.tex` Eq. (5) (lines 84–87), which outputs `0` when `α < 0` on
information bits (`isFrozen = false`), inverting the LLR sign convention of Eqs. (2) and (6). -/
noncomputable def buggySCHardDecision (isFrozen : Bool) (frozenBit : ZMod 2) (α : ℝ) : ZMod 2 :=
  if isFrozen then frozenBit else if α < 0 then 0 else 1

/-- Definitional unfolding of `buggySCHardDecision`. -/
theorem buggySCHardDecision_def :
    buggySCHardDecision = fun isFrozen frozenBit α ↦
      if isFrozen then frozenBit else if α < 0 then 0 else 1 := rfl

/-- Pointwise evaluation of `buggySCHardDecision`. -/
@[simp, grind =]
theorem buggySCHardDecision_apply (isFrozen : Bool) (frozenBit : ZMod 2) (α : ℝ) :
    buggySCHardDecision isFrozen frozenBit α =
      if isFrozen then frozenBit else if α < 0 then 0 else 1 := rfl

/-- **Erratum 2 counterexample (`CL.tex`, Eq. (5), lines 84–87)**: For an information bit
(`isFrozen = false`) and genuine BPSK-AWGN LLR `awgnLLR 1 1 = 2 > 0` (where BPSK `+1` / bit `0`
is strictly more likely than BPSK `-1` / bit `1` by `log_awgnDensity_ratio`),
`buggySCHardDecision false 0 (awgnLLR 1 1) = 1`, whereas `scHardDecision false 0 (awgnLLR 1 1) = 0`.
-/
theorem erratum_eq5_counterexample :
    awgnDensity 1 (-1) 1 < awgnDensity 1 1 1 ∧
      buggySCHardDecision false 0 (awgnLLR 1 1) = 1 ∧
      scHardDecision false 0 (awgnLLR 1 1) = 0 ∧
      buggySCHardDecision false 0 (awgnLLR 1 1) ≠ scHardDecision false 0 (awgnLLR 1 1) := by
  have hllr : awgnLLR 1 1 = 2 := by
    rw [awgnLLR_apply]
    norm_num
  have hlog : 0 < Real.log (awgnDensity 1 1 1 / awgnDensity 1 (-1) 1) := by
    rw [log_awgnDensity_ratio (by norm_num : (0 : ℝ) < 1), hllr]
    norm_num
  have hpos1 : 0 < awgnDensity 1 1 1 := awgnDensity_pos (by norm_num) 1 1
  have hposm1 : 0 < awgnDensity 1 (-1) 1 := awgnDensity_pos (by norm_num) (-1) 1
  have hgt1 : 1 < awgnDensity 1 1 1 / awgnDensity 1 (-1) 1 :=
    (Real.log_pos_iff (div_nonneg hpos1.le hposm1.le)).mp hlog
  have hdens : awgnDensity 1 (-1) 1 < awgnDensity 1 1 1 := (one_lt_div hposm1).mp hgt1
  have hbug : buggySCHardDecision false 0 (awgnLLR 1 1) = 1 := by
    rw [buggySCHardDecision_apply, hllr]
    simp only [Bool.false_eq_true, ↓reduceIte, not_lt.mpr (by norm_num : (0 : ℝ) ≤ 2)]
  have hfix : scHardDecision false 0 (awgnLLR 1 1) = 0 := by
    rw [scHardDecision_apply, hllr]
    simp only [Bool.false_eq_true, ↓reduceIte, not_lt.mpr (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hdens, hbug, hfix, ?_⟩
  rw [hbug, hfix]
  decide

/-- **Erratum 2 repaired ML hard decision**: Over a BPSK-AWGN channel (`σ > 0`), `scHardDecision`
on an information bit chooses `0` iff `awgnDensity σ (-1) y ≤ awgnDensity σ 1 y` (`0 ≤ y`). -/
theorem erratum_eq5_repaired_awgn {σ : ℝ} (hσ : 0 < σ) (frozenBit : ZMod 2) (y : ℝ) :
    scHardDecision false frozenBit (awgnLLR σ y) = 0 ↔
      awgnDensity σ (-1) y ≤ awgnDensity σ 1 y := by
  have hpos1 : 0 < awgnDensity σ 1 y := awgnDensity_pos hσ 1 y
  have hposm1 : 0 < awgnDensity σ (-1) y := awgnDensity_pos hσ (-1) y
  rw [scHardDecision_apply, ← log_awgnDensity_ratio hσ y]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hiff :
      (if Real.log (awgnDensity σ 1 y / awgnDensity σ (-1) y) < 0 then (1 : ZMod 2) else 0) = 0 ↔
        0 ≤ Real.log (awgnDensity σ 1 y / awgnDensity σ (-1) y) := by
    split_ifs with hlt
    · exact ⟨fun h ↦ absurd h (by decide), fun hle ↦ absurd hlt (not_lt.mpr hle)⟩
    · exact ⟨fun _ ↦ le_of_not_gt hlt, fun _ ↦ rfl⟩
  rw [hiff, Real.log_nonneg_iff (div_pos hpos1 hposm1), one_le_div hposm1]

end Erratum2SCHardDecision

/-! ### Erratum 3: Eq. (7) AWGN LLR Formula -/

section Erratum3AWGNLLR

/-- AWGN LLR formula written in `CL.tex` Eq. (7) (line 107), omitting the factor of `2` and
inverting `σ ^ 2`. -/
def buggyAWGNLLR (σ y : ℝ) : ℝ := σ ^ 2 * y

/-- Definitional unfolding of `buggyAWGNLLR`. -/
theorem buggyAWGNLLR_def : buggyAWGNLLR = fun σ y ↦ σ ^ 2 * y := rfl

/-- Pointwise evaluation of `buggyAWGNLLR`. -/
@[simp, grind =]
theorem buggyAWGNLLR_apply (σ y : ℝ) : buggyAWGNLLR σ y = σ ^ 2 * y := rfl

/-- **Erratum 3 counterexample (`CL.tex`, Eq. (7), line 107)**: At `σ = 1 > 0` and `y = 1`,
`buggyAWGNLLR 1 1 = 1`, whereas the exact log-density ratio equals `awgnLLR 1 1 = 2`. -/
theorem erratum_eq7_counterexample :
    buggyAWGNLLR 1 1 = 1 ∧
      Real.log (awgnDensity 1 1 1 / awgnDensity 1 (-1) 1) = 2 ∧
      buggyAWGNLLR 1 1 ≠ Real.log (awgnDensity 1 1 1 / awgnDensity 1 (-1) 1) := by
  have hbug : buggyAWGNLLR 1 1 = 1 := by
    rw [buggyAWGNLLR_apply]
    norm_num
  have hlog : Real.log (awgnDensity 1 1 1 / awgnDensity 1 (-1) 1) = 2 := by
    rw [log_awgnDensity_ratio (by norm_num : (0 : ℝ) < 1), awgnLLR_apply]
    norm_num
  refine ⟨hbug, hlog, ?_⟩
  rw [hbug, hlog]
  norm_num

/-- **Erratum 3 repaired AWGN LLR characterization**: For every `σ > 0` and `y : ℝ`, the exact
log-density ratio equals `awgnLLR σ y = (2 / σ ^ 2) * y`, and `buggyAWGNLLR σ y` coincides with it
if and only if `y = 0` or `σ ^ 4 = 2`. -/
theorem erratum_eq7_repaired {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Real.log (awgnDensity σ 1 y / awgnDensity σ (-1) y) = awgnLLR σ y ∧
      (buggyAWGNLLR σ y = Real.log (awgnDensity σ 1 y / awgnDensity σ (-1) y) ↔
        y = 0 ∨ σ ^ 4 = 2) := by
  have hlog := log_awgnDensity_ratio hσ y
  refine ⟨hlog, ?_⟩
  rw [hlog, buggyAWGNLLR_apply, awgnLLR_apply]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  constructor
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · right
      have hmul : σ ^ 2 = 2 / σ ^ 2 := mul_right_cancel₀ hy h
      calc
        σ ^ 4 = σ ^ 2 * σ ^ 2 := by ring
        _ = (2 / σ ^ 2) * σ ^ 2 := congrArg (· * σ ^ 2) hmul
        _ = 2 := div_mul_cancel₀ 2 hσ2
  · rintro (rfl | hσ4)
    · simp
    · have hmul : σ ^ 2 = 2 / σ ^ 2 := by
        rw [eq_div_iff hσ2]
        linarith [show σ ^ 2 * σ ^ 2 = σ ^ 4 by ring]
      exact congrArg (· * y) hmul

end Erratum3AWGNLLR

/-! ### Erratum 4: Eq. (3) Stage Subscript in Second `sign` Factor -/

section Erratum4StageSubscript

/-- Check-node formula from `CL.tex` Eq. (3) (line 77) when the second `sign` factor evaluates the
stage-`i` variable-node output `polarG a b u` instead of the stage-`(i - 1)` input `b`. -/
noncomputable def buggyPolarFWithStageOutput (a b : ℝ) (u : ZMod 2) : ℝ :=
  Real.sign a * Real.sign (polarG a b u) * min |a| |b|

/-- Definitional unfolding of `buggyPolarFWithStageOutput`. -/
theorem buggyPolarFWithStageOutput_def :
    buggyPolarFWithStageOutput = fun a b u ↦
      Real.sign a * Real.sign (polarG a b u) * min |a| |b| := rfl

/-- Pointwise evaluation of `buggyPolarFWithStageOutput`. -/
@[simp, grind =]
theorem buggyPolarFWithStageOutput_apply (a b : ℝ) (u : ZMod 2) :
    buggyPolarFWithStageOutput a b u =
      Real.sign a * Real.sign (polarG a b u) * min |a| |b| := rfl

/-- **Erratum 4 counterexample (`CL.tex`, Eq. (3), line 77)**:
1. Replacing `Real.sign b` by `Real.sign x` makes `x = Real.sign a * Real.sign x * min |a| |b|`
   fail at `a = -1`, `b = 1`, `x = 1` (yielding `-1 ≠ 1`), whereas `polarF (-1) 1 = -1`.
2. Evaluating the second `sign` factor at the stage-`i` output `polarG a b u` fails at
   `a = -2`, `b = 1`, `u = 0`, where `polarG (-2) 1 0 = -1` reverses the sign of `b = 1` and
   gives `buggyPolarFWithStageOutput (-2) 1 0 = 1 ≠ -1 = polarF (-2) 1`. -/
theorem erratum_eq3_subscript_counterexample :
    Real.sign (-1 : ℝ) * Real.sign (1 : ℝ) * min |(-1 : ℝ)| |(1 : ℝ)| ≠ (1 : ℝ) ∧
      polarF (-1) 1 = -1 ∧
      buggyPolarFWithStageOutput (-2) 1 0 = 1 ∧
      polarF (-2) 1 = -1 := by
  have h1 : Real.sign (-1 : ℝ) * Real.sign (1 : ℝ) * min |(-1 : ℝ)| |(1 : ℝ)| = -1 := by
    rw [Real.sign_of_neg (by norm_num), Real.sign_of_pos (by norm_num)]
    norm_num
  have h2 : polarF (-1) 1 = -1 := by
    rw [polarF_apply]
    exact h1
  have h3 : buggyPolarFWithStageOutput (-2) 1 0 = 1 := by
    rw [buggyPolarFWithStageOutput_apply, polarG_zero]
    rw [Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
      Real.sign_of_neg (by norm_num : (-2 : ℝ) + 1 < 0)]
    norm_num
  have h4 : polarF (-2) 1 = -1 := by
    rw [polarF_apply, Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 1)]
    norm_num
  refine ⟨?_, h2, h3, h4⟩
  rw [h1]
  norm_num

/-- **Erratum 4 repaired check-node identity**: Using both stage-`(i - 1)` inputs `a` and `b`,
`polarF a b` is symmetric (`polarF a b = polarF b a`) and satisfies `|polarF a b| = min |a| |b|`. -/
theorem erratum_eq3_repaired (a b : ℝ) :
    polarF a b = polarF b a ∧ |polarF a b| = min |a| |b| :=
  ⟨polarF_comm a b, abs_polarF_eq_min a b⟩

end Erratum4StageSubscript

end Papers.arxiv_2011_07202
