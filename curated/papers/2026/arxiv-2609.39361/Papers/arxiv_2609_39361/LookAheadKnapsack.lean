module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, Marian Gloser,
   Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen,
   "LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators",
   arXiv:2609.39361 (v1), https://arxiv.org/abs/2609.39361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39361.Defs
public import Papers.arxiv_2609_39361.UnitKnapsack
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Look-Ahead Mixed-Precision Knapsack Selection and Stage-1 Threat Scan

This module formalizes the look-ahead mixed-precision (LAMP) knapsack reduction, safety-margin
running-maximum guarantees, greedy knapsack optimality, and sequential stage-1 block threat scan
from Subsections 2.4 and 3.1 of Budzinskiy et al., *LampAttention: Look-Ahead Mixed-Precision
FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), under standard Lean axioms:

1. **Look-ahead precision distribution for online softmax (`lampMaskFromBinary`,
   `IsLampFeasible`, `IsLampFinalFeasible`, `safety_margin_guarantees_exact_max`,
   `isLampFeasible_of_firstBranch_iff`, `isLampFinalFeasible_iff_isLampFeasible_and_branch`,
   `erratum_lamp_unrestricted_equivalence_counterexample`,
   `isLampFeasible_iff_isLampFinalFeasible`)**: safety-margin guarantee ensuring
   `μ > max y_c yFl_c` and equivalence between the full-vector LAMP problem and the reduced
   uniform-profit 0-1 knapsack over newly added softmax probabilities, together with a
   counterexample when $\mathbf{h} = \mathbf{1}_{n+m}$ is already feasible.
2. **Greedy LAMP selector (`greedyLampSelector`, `greedyLampSelector_feasible`,
   `greedyLampSelector_optimal`, `greedyLampSelector_feasible_of_iff`,
   `greedyLampSelector_optimal_of_iff`)**: delegates to `greedyUnitZeroOneKnapsack` and proves
   feasibility and global cardinality/profit optimality.
3. **Block threat scores and sequential stage-1 safety-margin scan (`blockThreat`,
   `blockSafetyMarginHolds`, `stageOneScanStep`, `stageOneScan`, `stageOneScan_mono`,
   `stageOneScan_mem_iff`, `stageOneScan_dominates_nonRecomputed`,
   `stageOneScan_dominates_nonRecomputed_of_exact_max`)**: running-maximum monotonicity,
   recomputed sub-block membership characterization, and strict running-maximum dominance over
   every logit in non-recomputed sub-blocks.

## Main declarations

- `Papers.«arxiv-2609.39361».lampMaskFromBinary` (`_def`, `_of_pos`, `_of_neg`, `_castAdd`,
  `_natAdd`).
- `Papers.«arxiv-2609.39361».IsLampFeasible` (`_def`, `_iff`),
  `Papers.«arxiv-2609.39361».IsLampFinalFeasible` (`_def`, `_iff`).
- `Papers.«arxiv-2609.39361».safety_margin_guarantees_exact_max`,
  `Papers.«arxiv-2609.39361».isLampFeasible_of_firstBranch_iff`,
  `Papers.«arxiv-2609.39361».isLampFinalFeasible_iff_isLampFeasible_and_branch`,
  `Papers.«arxiv-2609.39361».erratum_lamp_unrestricted_equivalence_counterexample`,
  `Papers.«arxiv-2609.39361».isLampFeasible_iff_isLampFinalFeasible`.
- `Papers.«arxiv-2609.39361».greedyLampSelector` (`_def`, `_feasible`, `_optimal`,
  `_feasible_of_iff`, `_optimal_of_iff`).
- `Papers.«arxiv-2609.39361».blockThreat` (`_def`, `sub_le_blockThreat`, `_le_iff`),
  `Papers.«arxiv-2609.39361».blockSafetyMarginHolds` (`_def`, `_iff`).
- `Papers.«arxiv-2609.39361».stageOneScanStep` (`_of_pos`, `_of_neg`),
  `Papers.«arxiv-2609.39361».stageOneScan` (`_def`, `_mono`, `_mem_iff`,
  `_dominates_nonRecomputed`, `_dominates_nonRecomputed_of_exact_max`).

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Subsection 2.4 (Equations
  `\eqref{eq:lamp}` and `\eqref{eq:lamp_final}`) and Subsection 3.1 (Equation
  `\eqref{eq:safety_margin}`).

## Formalization notes

- **Branch restriction in the look-ahead knapsack equivalence (Subsection 2.4)**: Unless one
  restricts to the first branch of `\eqref{eq:h_via_g}`
  (`isLampFinalFeasible_iff_isLampFeasible_and_branch`) or assumes
  `τ < ∑ k : Fin (n + m), (1 - etaZ k) * etaZ k` (`isLampFeasible_iff_isLampFinalFeasible`),
  the unrestricted constraints `\eqref{eq:lamp}` and `\eqref{eq:lamp_final}` are not equivalent when
  the full-error vector $\mathbf{h} = \mathbf{1}_{n+m}$ already satisfies the $\tau$ budget
  (`erratum_lamp_unrestricted_equivalence_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

/-! ### Look-Ahead Precision Distribution for Online Softmax -/

section OnlineSoftmaxLamp

/-- Binary error-propagation mask on `Fin (n + m)` induced by the branch condition `firstBranch`
and binary new-block precision selector `g : Fin m → Bool`. When `firstBranch` holds, the first `n`
coordinates vanish and the last `m` coordinates take `1` where `g j = true` and `0` where
`g j = false`; otherwise every coordinate equals `1`. -/
def lampMaskFromBinary {n m : ℕ} (firstBranch : Prop) [Decidable firstBranch]
    (g : Fin m → Bool) : Fin (n + m) → ℝ :=
  if firstBranch then Fin.append (fun _ ↦ 0) (fun j ↦ if g j then 1 else 0) else fun _ ↦ 1

/-- Definitional expansion of `lampMaskFromBinary`. -/
theorem lampMaskFromBinary_def {n m : ℕ} (firstBranch : Prop) [Decidable firstBranch]
    (g : Fin m → Bool) :
    lampMaskFromBinary firstBranch g =
      if firstBranch then
        Fin.append (fun _ : Fin n ↦ (0 : ℝ)) (fun j ↦ if g j then 1 else 0)
      else fun _ ↦ 1 := rfl

/-- Expansion of `lampMaskFromBinary` when `firstBranch` holds. -/
theorem lampMaskFromBinary_of_pos {n m : ℕ} (firstBranch : Prop)
    [Decidable firstBranch] (h : firstBranch) (g : Fin m → Bool) :
    lampMaskFromBinary firstBranch g =
      Fin.append (fun _ : Fin n ↦ (0 : ℝ)) (fun j ↦ if g j then 1 else 0) := by
  rw [lampMaskFromBinary_def]
  split_ifs
  rfl

/-- Expansion of `lampMaskFromBinary` when `firstBranch` fails. -/
theorem lampMaskFromBinary_of_neg {n m : ℕ} (firstBranch : Prop)
    [Decidable firstBranch] (h : ¬ firstBranch) (g : Fin m → Bool) :
    lampMaskFromBinary firstBranch g = fun _ : Fin (n + m) ↦ (1 : ℝ) := by
  rw [lampMaskFromBinary_def]
  split_ifs
  rfl

/-- Value of `lampMaskFromBinary` on historical indices `Fin.castAdd m i` when `firstBranch`
holds. -/
@[simp, grind =] theorem lampMaskFromBinary_castAdd {n m : ℕ} (firstBranch : Prop)
    [Decidable firstBranch] (h : firstBranch) (g : Fin m → Bool) (i : Fin n) :
    lampMaskFromBinary firstBranch g (Fin.castAdd m i) = 0 := by
  rw [lampMaskFromBinary_of_pos firstBranch h g, Fin.append_left]

/-- Value of `lampMaskFromBinary` on new-block indices `Fin.natAdd n j` when `firstBranch`
holds. -/
@[simp, grind =] theorem lampMaskFromBinary_natAdd {n m : ℕ} (firstBranch : Prop)
    [Decidable firstBranch] (h : firstBranch) (g : Fin m → Bool) (j : Fin m) :
    lampMaskFromBinary firstBranch g (Fin.natAdd n j) = if g j then 1 else 0 := by
  rw [lampMaskFromBinary_of_pos firstBranch h g, Fin.append_right]

/-- Feasibility predicate for the full-vector look-ahead mixed-precision problem: the propagated
first-order error weight
`∑ k : Fin (n + m), lampMaskFromBinary firstBranch g k * (1 - etaZ k) * etaZ k` does not exceed
`τ`. -/
def IsLampFeasible {n m : ℕ} (etaZ : Fin (n + m) → ℝ) (τ : ℝ)
    (firstBranch : Prop) [Decidable firstBranch] (g : Fin m → Bool) : Prop :=
  (∑ k : Fin (n + m), lampMaskFromBinary firstBranch g k * (1 - etaZ k) * etaZ k) ≤ τ

/-- Definitional expansion of `IsLampFeasible`. -/
theorem isLampFeasible_def {n m : ℕ} (etaZ : Fin (n + m) → ℝ) (τ : ℝ)
    (firstBranch : Prop) [Decidable firstBranch] (g : Fin m → Bool) :
    IsLampFeasible etaZ τ firstBranch g =
      ((∑ k : Fin (n + m),
        lampMaskFromBinary firstBranch g k * (1 - etaZ k) * etaZ k) ≤ τ) := rfl

/-- Characterization of `IsLampFeasible`. -/
@[simp, grind =] theorem isLampFeasible_iff {n m : ℕ} (etaZ : Fin (n + m) → ℝ) (τ : ℝ)
    (firstBranch : Prop) [Decidable firstBranch] (g : Fin m → Bool) :
    IsLampFeasible etaZ τ firstBranch g ↔
      (∑ k : Fin (n + m),
        lampMaskFromBinary firstBranch g k * (1 - etaZ k) * etaZ k) ≤ τ := by rfl

/-- Feasibility predicate for the reduced look-ahead mixed-precision knapsack problem over newly
added probabilities `p : Fin m → ℝ`: whenever `recomputeMax` holds, index `c` is forced into high
precision (`g c = false`), and `∑ j : Fin m, (if g j then (1 : ℝ) else 0) * (1 - p j) * p j ≤ τ`.
-/
def IsLampFinalFeasible {m : ℕ} (p : Fin m → ℝ) (τ : ℝ)
    (recomputeMax : Prop) (c : Fin m) (g : Fin m → Bool) : Prop :=
  (recomputeMax → g c = false) ∧
    (∑ j : Fin m, (if g j then (1 : ℝ) else 0) * (1 - p j) * p j) ≤ τ

/-- Definitional expansion of `IsLampFinalFeasible`. -/
theorem isLampFinalFeasible_def {m : ℕ} (p : Fin m → ℝ) (τ : ℝ)
    (recomputeMax : Prop) (c : Fin m) (g : Fin m → Bool) :
    IsLampFinalFeasible p τ recomputeMax c g =
      ((recomputeMax → g c = false) ∧
        (∑ j : Fin m, (if g j then (1 : ℝ) else 0) * (1 - p j) * p j) ≤ τ) := rfl

/-- Characterization of `IsLampFinalFeasible`. -/
@[simp, grind =] theorem isLampFinalFeasible_iff {m : ℕ} (p : Fin m → ℝ) (τ : ℝ)
    (recomputeMax : Prop) (c : Fin m) (g : Fin m → Bool) :
    IsLampFinalFeasible p τ recomputeMax c g ↔
      (recomputeMax → g c = false) ∧
        (∑ j : Fin m, (if g j then (1 : ℝ) else 0) * (1 - p j) * p j) ≤ τ := by rfl

/-- Safety-margin guarantee for online softmax running maxima: if `0 ≤ δ`, the low-precision
logit error satisfies `|yFl_c - y_c| ≤ |μ| * δ`, and `μ > yFl_c + |μ| * δ`, then `μ` strictly
exceeds `max y_c yFl_c`. -/
theorem safety_margin_guarantees_exact_max {μ y_c yFl_c δ : ℝ} (hδ : 0 ≤ δ)
    (herr : |yFl_c - y_c| ≤ |μ| * δ) (hmargin : μ > yFl_c + |μ| * δ) :
    μ > max y_c yFl_c := by
  have hnonneg : 0 ≤ |μ| * δ := mul_nonneg (abs_nonneg μ) hδ
  have hyc : y_c < μ := by
    have hsub : y_c - yFl_c ≤ |μ| * δ := (abs_sub_le_iff.mp herr).2
    linarith
  have hyfl : yFl_c < μ := by linarith
  exact max_lt hyc hyfl

/-- When `firstBranch` holds, `IsLampFeasible` reduces to the new-block sum bound over
`Fin.natAdd n`. -/
theorem isLampFeasible_of_firstBranch_iff {n m : ℕ} (etaZ : Fin (n + m) → ℝ) (τ : ℝ)
    (firstBranch : Prop) [Decidable firstBranch] (hbranch : firstBranch) (g : Fin m → Bool) :
    IsLampFeasible etaZ τ firstBranch g ↔
      (∑ j : Fin m, (if g j then (1 : ℝ) else 0) *
        (1 - etaZ (Fin.natAdd n j)) * etaZ (Fin.natAdd n j)) ≤ τ := by
  rw [isLampFeasible_iff, Fin.sum_univ_add]
  have hzero :
      (∑ i : Fin n, lampMaskFromBinary firstBranch g (Fin.castAdd m i) *
        (1 - etaZ (Fin.castAdd m i)) * etaZ (Fin.castAdd m i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [lampMaskFromBinary_castAdd firstBranch hbranch g i, zero_mul, zero_mul]
  have htail :
      (∑ j : Fin m, lampMaskFromBinary firstBranch g (Fin.natAdd n j) *
        (1 - etaZ (Fin.natAdd n j)) * etaZ (Fin.natAdd n j)) =
        ∑ j : Fin m, (if g j then (1 : ℝ) else 0) *
          (1 - etaZ (Fin.natAdd n j)) * etaZ (Fin.natAdd n j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lampMaskFromBinary_natAdd firstBranch hbranch g j]
  rw [hzero, zero_add, htail]

/-- Equivalence between `IsLampFinalFeasible` and `IsLampFeasible` paired with the stage-one
recomputation constraint `recomputeMax → g c = false`. -/
theorem isLampFinalFeasible_iff_isLampFeasible_and_branch {n m : ℕ}
    (etaZ : Fin (n + m) → ℝ) (p : Fin m → ℝ) (hp : p = fun j ↦ etaZ (Fin.natAdd n j))
    (τ μ yFl_c δ : ℝ) (c : Fin m) (g : Fin m → Bool)
    (firstBranch recomputeMax : Prop) [Decidable firstBranch]
    (hfirst : firstBranch ↔ (μ > yFl_c + |μ| * δ ∨ g c = false))
    (hrecomp : recomputeMax ↔ (μ ≤ yFl_c + |μ| * δ)) :
    IsLampFinalFeasible p τ recomputeMax c g ↔
      IsLampFeasible etaZ τ firstBranch g ∧ (recomputeMax → g c = false) := by
  subst hp
  rw [isLampFinalFeasible_iff, hrecomp]
  constructor
  · rintro ⟨hgc, hsum⟩
    have hb : firstBranch := by
      rw [hfirst]
      rcases le_or_gt μ (yFl_c + |μ| * δ) with hle | hgt
      · exact Or.inr (hgc hle)
      · exact Or.inl hgt
    exact ⟨(isLampFeasible_of_firstBranch_iff etaZ τ firstBranch hb g).mpr hsum, hgc⟩
  · rintro ⟨hLamp, hgc⟩
    have hb : firstBranch := by
      rw [hfirst]
      rcases le_or_gt μ (yFl_c + |μ| * δ) with hle | hgt
      · exact Or.inr (hgc hle)
      · exact Or.inl hgt
    exact ⟨hgc, (isLampFeasible_of_firstBranch_iff etaZ τ firstBranch hb g).mp hLamp⟩

/-- Counterexample showing that without the guard
`τ < ∑ k : Fin (n + m), (1 - etaZ k) * etaZ k` (equivalently when $\mathbf{h} = \mathbf{1}_{n+m}$
is already feasible), the unrestricted equivalence between the full-vector constraint
`IsLampFeasible` and the stage-one-restricted constraint `IsLampFinalFeasible` fails even at
`τ = 1 / 2` on genuine softmax probabilities: for `n = 1, m = 1`,
`etaZ = softmaxVec ![Real.log 99, 0]`, `μ = 0 < yFl_c = 1`, and `g = ![true]`, `IsLampFeasible`
holds (`99 / 5000 ≤ 1 / 2`) while `IsLampFinalFeasible` fails because `recomputeMax` requires
`g 0 = false`. -/
theorem erratum_lamp_unrestricted_equivalence_counterexample :
    let logits : Fin (1 + 1) → ℝ := ![Real.log 99, 0]
    let etaZ : Fin (1 + 1) → ℝ := softmaxVec logits
    let p : Fin 1 → ℝ := fun j ↦ etaZ (Fin.natAdd 1 j)
    let τ : ℝ := 1 / 2
    let μ : ℝ := 0
    let yFl_c : ℝ := 1
    let δ : ℝ := 0
    let c : Fin 1 := 0
    let g : Fin 1 → Bool := fun _ ↦ true
    let firstBranch : Prop := μ > yFl_c + |μ| * δ ∨ g c = false
    let recomputeMax : Prop := μ ≤ yFl_c + |μ| * δ
    (0 ≤ τ ∧ τ < 1) ∧
    (0 ≤ δ) ∧
    (∀ k, 0 < etaZ k ∧ etaZ k < 1) ∧
    (∑ k : Fin (1 + 1), etaZ k = 1) ∧
    IsLampFeasible etaZ τ firstBranch g ∧
    ¬ IsLampFinalFeasible p τ recomputeMax c g := by
  intro logits etaZ p τ μ yFl_c δ c g firstBranch recomputeMax
  have hsum_exp : ∑ k : Fin (1 + 1), Real.exp (logits k) = 100 := by
    rw [Fin.sum_univ_two]
    dsimp [logits]
    rw [Real.exp_log (by norm_num), Real.exp_zero]
    norm_num
  have heta0 : etaZ 0 = 99 / 100 := by
    change softmaxVec logits 0 = 99 / 100
    rw [softmaxVec_apply, hsum_exp]
    dsimp [logits]
    rw [Real.exp_log (by norm_num)]
  have heta1 : etaZ 1 = 1 / 100 := by
    change softmaxVec logits 1 = 1 / 100
    rw [softmaxVec_apply, hsum_exp]
    dsimp [logits]
    rw [Real.exp_zero]
  refine ⟨by norm_num, le_rfl, fun k ↦ ?_, sum_softmaxVec_eq_one (by omega) logits, ?_, ?_⟩
  · fin_cases k
    · change 0 < etaZ 0 ∧ etaZ 0 < 1
      rw [heta0]; constructor <;> norm_num
    · change 0 < etaZ 1 ∧ etaZ 1 < 1
      rw [heta1]; constructor <;> norm_num
  · rw [isLampFeasible_iff]
    have hnot : ¬ firstBranch := by
      dsimp [firstBranch, μ, yFl_c, δ, g, c]
      norm_num
    rw [lampMaskFromBinary_of_neg firstBranch hnot g, Fin.sum_univ_two]
    dsimp only [τ]
    change 1 * (1 - etaZ 0) * etaZ 0 + 1 * (1 - etaZ 1) * etaZ 1 ≤ 1 / 2
    rw [heta0, heta1]
    norm_num
  · rw [isLampFinalFeasible_iff]
    rintro ⟨hreq, _⟩
    have hrec : recomputeMax := by dsimp [recomputeMax, μ, yFl_c, δ]; norm_num
    have hfalse := hreq hrec
    dsimp [g] at hfalse
    cases hfalse

/-- Sharp repaired equivalence between `IsLampFeasible` and `IsLampFinalFeasible`: when
`p = fun j ↦ etaZ (Fin.natAdd n j)` (`hp`), the total sensitivity exceeds `τ`
(`hτ : τ < ∑ k : Fin (n + m), (1 - etaZ k) * etaZ k`),
`firstBranch ↔ (μ > yFl_c + |μ| * δ ∨ g c = false)` (`hfirst`), and
`recomputeMax ↔ (μ ≤ yFl_c + |μ| * δ)` (`hrecomp`), `IsLampFeasible` and `IsLampFinalFeasible`
coincide. -/
theorem isLampFeasible_iff_isLampFinalFeasible {n m : ℕ} (etaZ : Fin (n + m) → ℝ)
    (p : Fin m → ℝ) (hp : p = fun j : Fin m ↦ etaZ (Fin.natAdd n j))
    {τ : ℝ} (hτ : τ < ∑ k : Fin (n + m), (1 - etaZ k) * etaZ k)
    (μ yFl_c δ : ℝ) (c : Fin m) (g : Fin m → Bool)
    (firstBranch recomputeMax : Prop) [Decidable firstBranch]
    (hfirst : firstBranch ↔ (μ > yFl_c + |μ| * δ ∨ g c = false))
    (hrecomp : recomputeMax ↔ (μ ≤ yFl_c + |μ| * δ)) :
    IsLampFeasible etaZ τ firstBranch g ↔ IsLampFinalFeasible p τ recomputeMax c g := by
  rw [isLampFinalFeasible_iff_isLampFeasible_and_branch etaZ p hp τ μ yFl_c δ c g
    firstBranch recomputeMax hfirst hrecomp]
  refine ⟨fun hLamp ↦ ⟨hLamp, fun hrec ↦ ?_⟩, fun h ↦ h.1⟩
  by_contra hgc_ne
  have hnot_first : ¬ firstBranch := by
    rw [hfirst]
    push Not
    exact ⟨hrecomp.mp hrec, hgc_ne⟩
  rw [isLampFeasible_iff, lampMaskFromBinary_of_neg firstBranch hnot_first g] at hLamp
  have hsum_eq :
      (∑ k : Fin (n + m),
        (fun _ : Fin (n + m) ↦ (1 : ℝ)) k * (1 - etaZ k) * etaZ k) =
        ∑ k : Fin (n + m), (1 - etaZ k) * etaZ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- Greedy selector for the reduced look-ahead mixed-precision knapsack problem: excludes `c` when
`recomputeMax = true` and delegates to `greedyUnitZeroOneKnapsack` with weights
`(1 - p j) * p j` and budget `τ`. -/
noncomputable def greedyLampSelector {m : ℕ} (p : Fin m → ℝ) (τ : ℝ)
    (recomputeMax : Bool) (c : Fin m) : Fin m → Bool :=
  greedyUnitZeroOneKnapsack (fun j ↦ (1 - p j) * p j) τ (if recomputeMax then {c} else ∅)

/-- Definitional expansion of `greedyLampSelector`. -/
theorem greedyLampSelector_def {m : ℕ} (p : Fin m → ℝ) (τ : ℝ)
    (recomputeMax : Bool) (c : Fin m) :
    greedyLampSelector p τ recomputeMax c =
      greedyUnitZeroOneKnapsack (fun j ↦ (1 - p j) * p j) τ
        (if recomputeMax then {c} else ∅) := rfl

private lemma isLampFinalFeasible_iff_knapsack {m : ℕ} (p : Fin m → ℝ) (τ : ℝ)
    (recomputeMax : Bool) (c : Fin m) (g : Fin m → Bool) :
    IsLampFinalFeasible p τ (recomputeMax = true) c g ↔
      IsUnitZeroOneKnapsackFeasible (fun j ↦ (1 - p j) * p j) τ
        (if recomputeMax then {c} else ∅) g := by
  rw [isLampFinalFeasible_iff, isUnitZeroOneKnapsackFeasible_iff]
  have hsum :
      (∑ j : Fin m, (if g j then (1 : ℝ) else 0) * (1 - p j) * p j) =
        ∑ j : Fin m, if g j then (1 - p j) * p j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases g j <;> simp
  rw [hsum]
  cases recomputeMax <;> simp

/-- Feasibility of `greedyLampSelector`: when `∀ j, 0 ≤ p j ∧ p j ≤ 1` and `0 ≤ τ`,
`greedyLampSelector p τ recomputeMax c` satisfies `IsLampFinalFeasible`. -/
theorem greedyLampSelector_feasible {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (recomputeMax : Bool) (c : Fin m) :
    IsLampFinalFeasible p τ (recomputeMax = true) c
      (greedyLampSelector p τ recomputeMax c) := by
  rw [isLampFinalFeasible_iff_knapsack, greedyLampSelector_def]
  have hw : ∀ j : Fin m, 0 ≤ (1 - p j) * p j := fun j ↦
    mul_nonneg (sub_nonneg.mpr (hp j).2) (hp j).1
  exact greedyUnitZeroOneKnapsack_feasible hw hτ _

/-- Global optimality of `greedyLampSelector`: when `∀ j, 0 ≤ p j ∧ p j ≤ 1` and `0 ≤ τ`,
`greedyLampSelector p τ recomputeMax c` maximizes `∑ j : Fin m, if g j then (1 : ℝ) else 0` over
all `IsLampFinalFeasible` selections `g`. -/
theorem greedyLampSelector_optimal {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (recomputeMax : Bool) (c : Fin m) {g : Fin m → Bool}
    (hg : IsLampFinalFeasible p τ (recomputeMax = true) c g) :
    (∑ j : Fin m, if g j then (1 : ℝ) else 0) ≤
      ∑ j : Fin m, if greedyLampSelector p τ recomputeMax c j then (1 : ℝ) else 0 := by
  have hw : ∀ j : Fin m, 0 ≤ (1 - p j) * p j := fun j ↦
    mul_nonneg (sub_nonneg.mpr (hp j).2) (hp j).1
  have hg_knap :
      IsUnitZeroOneKnapsackFeasible (fun j ↦ (1 - p j) * p j) τ
        (if recomputeMax then {c} else ∅) g :=
    (isLampFinalFeasible_iff_knapsack p τ recomputeMax c g).mp hg
  rw [greedyLampSelector_def]
  exact sum_le_greedyUnitZeroOneKnapsack hw hτ _ hg_knap

/-- Propositional-condition variant of `greedyLampSelector_feasible`. -/
theorem greedyLampSelector_feasible_of_iff {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (recomputeMaxProp : Prop) (recomputeMax : Bool)
    (hiff : recomputeMaxProp ↔ recomputeMax = true) (c : Fin m) :
    IsLampFinalFeasible p τ recomputeMaxProp c
      (greedyLampSelector p τ recomputeMax c) := by
  rw [isLampFinalFeasible_iff, hiff, ← isLampFinalFeasible_iff]
  exact greedyLampSelector_feasible hp hτ recomputeMax c

/-- Propositional-condition variant of `greedyLampSelector_optimal`. -/
theorem greedyLampSelector_optimal_of_iff {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (recomputeMaxProp : Prop) (recomputeMax : Bool)
    (hiff : recomputeMaxProp ↔ recomputeMax = true) (c : Fin m) {g : Fin m → Bool}
    (hg : IsLampFinalFeasible p τ recomputeMaxProp c g) :
    (∑ j : Fin m, if g j then (1 : ℝ) else 0) ≤
      ∑ j : Fin m, if greedyLampSelector p τ recomputeMax c j then (1 : ℝ) else 0 := by
  rw [isLampFinalFeasible_iff, hiff, ← isLampFinalFeasible_iff] at hg
  exact greedyLampSelector_optimal hp hτ recomputeMax c hg

end OnlineSoftmaxLamp

/-! ### Block Threat Scores and Sequential Stage-1 Filter -/

section BlockThreatScan

/-- Threat score `max_j (YFl θ (C θ j) j - μ j)` of sub-block `θ : Fin N_k` relative to the
running-maximum vector `μ : Fin b_q → ℝ` (`hbq : 0 < b_q`). -/
noncomputable def blockThreat {N_k b_k b_q : ℕ} (hbq : 0 < b_q)
    (YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (μ : Fin b_q → ℝ) (θ : Fin N_k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hbq⟩, Finset.mem_univ _⟩ (fun j ↦ YFl θ (C θ j) j - μ j)

/-- Definitional expansion of `blockThreat`. -/
theorem blockThreat_def {N_k b_k b_q : ℕ} (hbq : 0 < b_q)
    (YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (μ : Fin b_q → ℝ) (θ : Fin N_k) :
    blockThreat hbq YFl C μ θ =
      Finset.univ.sup' ⟨⟨0, hbq⟩, Finset.mem_univ _⟩
        (fun j ↦ YFl θ (C θ j) j - μ j) := rfl

/-- Each query's excess `YFl θ (C θ j) j - μ j` is bounded above by `blockThreat`. -/
theorem sub_le_blockThreat {N_k b_k b_q : ℕ} (hbq : 0 < b_q)
    (YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (μ : Fin b_q → ℝ) (θ : Fin N_k) (j : Fin b_q) :
    YFl θ (C θ j) j - μ j ≤ blockThreat hbq YFl C μ θ :=
  Finset.le_sup' (fun j ↦ YFl θ (C θ j) j - μ j) (Finset.mem_univ j)

/-- Upper-bound characterization of `blockThreat`. -/
@[simp, grind =] theorem blockThreat_le_iff {N_k b_k b_q : ℕ} (hbq : 0 < b_q)
    (YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (μ : Fin b_q → ℝ) (θ : Fin N_k) (t : ℝ) :
    blockThreat hbq YFl C μ θ ≤ t ↔
      ∀ j : Fin b_q, YFl θ (C θ j) j - μ j ≤ t :=
  ⟨fun h j ↦ le_trans (sub_le_blockThreat hbq YFl C μ θ j) h,
    fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩

/-- Query-wise safety-margin predicate for sub-block `θ` against running maxima `μHat`:
`μHat j > YFl θ (C θ j) j + |μHat j| * δ` for all `j : Fin b_q`. -/
def blockSafetyMarginHolds {N_k b_k b_q : ℕ} (YFl : Fin N_k → Fin b_k → Fin b_q → ℝ)
    (C : Fin N_k → Fin b_q → Fin b_k) (δ : ℝ) (μHat : Fin b_q → ℝ) (θ : Fin N_k) : Prop :=
  ∀ j : Fin b_q, μHat j > YFl θ (C θ j) j + |μHat j| * δ

/-- Definitional expansion of `blockSafetyMarginHolds`. -/
theorem blockSafetyMarginHolds_def {N_k b_k b_q : ℕ}
    (YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (μHat : Fin b_q → ℝ) (θ : Fin N_k) :
    blockSafetyMarginHolds YFl C δ μHat θ =
      (∀ j : Fin b_q, μHat j > YFl θ (C θ j) j + |μHat j| * δ) := rfl

/-- Characterization of `blockSafetyMarginHolds`. -/
@[simp, grind =] theorem blockSafetyMarginHolds_iff {N_k b_k b_q : ℕ}
    (YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (μHat : Fin b_q → ℝ) (θ : Fin N_k) :
    blockSafetyMarginHolds YFl C δ μHat θ ↔
      ∀ j : Fin b_q, μHat j > YFl θ (C θ j) j + |μHat j| * δ := by rfl

/-- Single sub-block step of the sequential stage-1 running-maximum scan: if
`blockSafetyMarginHolds YFl C δ st.1 θ` holds, the state `(st.1, st.2)` is kept; otherwise `st.1`
is updated coordinatewise with the column maxima of `YExact θ` (`hbk : 0 < b_k`) and `θ` is
inserted into `st.2`. -/
noncomputable def stageOneScanStep {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (st : (Fin b_q → ℝ) × Finset (Fin N_k)) (θ : Fin N_k) :
    (Fin b_q → ℝ) × Finset (Fin N_k) := by
  classical
  exact if blockSafetyMarginHolds YFl C δ st.1 θ then st
    else (fun j ↦ max (st.1 j)
      (Finset.univ.sup' ⟨⟨0, hbk⟩, Finset.mem_univ _⟩ (fun r ↦ YExact θ r j)),
      insert θ st.2)

/-- Evaluation of `stageOneScanStep` when `blockSafetyMarginHolds` holds. -/
theorem stageOneScanStep_of_pos {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (st : (Fin b_q → ℝ) × Finset (Fin N_k)) (θ : Fin N_k)
    (h : blockSafetyMarginHolds YFl C δ st.1 θ) :
    stageOneScanStep hbk YExact YFl C δ st θ = st := by
  classical
  dsimp [stageOneScanStep]
  split_ifs
  rfl

/-- Evaluation of `stageOneScanStep` when `blockSafetyMarginHolds` fails. -/
theorem stageOneScanStep_of_neg {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (st : (Fin b_q → ℝ) × Finset (Fin N_k)) (θ : Fin N_k)
    (h : ¬ blockSafetyMarginHolds YFl C δ st.1 θ) :
    stageOneScanStep hbk YExact YFl C δ st θ =
      (fun j ↦ max (st.1 j)
        (Finset.univ.sup' ⟨⟨0, hbk⟩, Finset.mem_univ _⟩ (fun r ↦ YExact θ r j)),
        insert θ st.2) := by
  classical
  dsimp [stageOneScanStep]
  split_ifs
  rfl

/-- Sequential stage-1 running-maximum scan over an ordered list `order : List (Fin N_k)` of
sub-blocks starting from `(μ, ∅)` (`hbk : 0 < b_k`). -/
noncomputable def stageOneScan {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (μ : Fin b_q → ℝ) (order : List (Fin N_k)) :
    (Fin b_q → ℝ) × Finset (Fin N_k) :=
  order.foldl (stageOneScanStep hbk YExact YFl C δ) (μ, ∅)

/-- Definitional expansion of `stageOneScan`. -/
theorem stageOneScan_def {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (μ : Fin b_q → ℝ) (order : List (Fin N_k)) :
    stageOneScan hbk YExact YFl C δ μ order =
      order.foldl (stageOneScanStep hbk YExact YFl C δ) (μ, ∅) := rfl

private lemma foldl_stageOneScanStep_fst_le {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) :
    ∀ (order : List (Fin N_k)) (st : (Fin b_q → ℝ) × Finset (Fin N_k)) (j : Fin b_q),
      st.1 j ≤ (order.foldl (stageOneScanStep hbk YExact YFl C δ) st).1 j
  | [], _, _ => le_rfl
  | θ :: rest, st, j => by
    have hstep : st.1 j ≤ (stageOneScanStep hbk YExact YFl C δ st θ).1 j := by
      by_cases h : blockSafetyMarginHolds YFl C δ st.1 θ
      · rw [stageOneScanStep_of_pos hbk YExact YFl C δ st θ h]
      · rw [stageOneScanStep_of_neg hbk YExact YFl C δ st θ h]
        exact le_max_left _ _
    exact le_trans hstep (foldl_stageOneScanStep_fst_le hbk YExact YFl C δ rest _ j)

/-- Monotonicity of the running maxima produced by `stageOneScan`: for every query `j : Fin b_q`,
`μ j ≤ (stageOneScan hbk YExact YFl C δ μ order).1 j`. -/
theorem stageOneScan_mono {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (μ : Fin b_q → ℝ) (order : List (Fin N_k)) (j : Fin b_q) :
    μ j ≤ (stageOneScan hbk YExact YFl C δ μ order).1 j :=
  foldl_stageOneScanStep_fst_le hbk YExact YFl C δ order (μ, ∅) j

private lemma foldl_stageOneScanStep_snd_mem_iff {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) :
    ∀ (order : List (Fin N_k)) (st : (Fin b_q → ℝ) × Finset (Fin N_k)) (θ : Fin N_k),
      θ ∈ (order.foldl (stageOneScanStep hbk YExact YFl C δ) st).2 ↔
        θ ∈ st.2 ∨ ∃ pre post : List (Fin N_k), order = pre ++ θ :: post ∧
          ¬ blockSafetyMarginHolds YFl C δ
            (pre.foldl (stageOneScanStep hbk YExact YFl C δ) st).1 θ
  | [], st, θ => by
    simp
  | a :: rest, st, θ => by
    let step := stageOneScanStep hbk YExact YFl C δ
    change θ ∈ (rest.foldl step (step st a)).2 ↔ _
    rw [foldl_stageOneScanStep_snd_mem_iff hbk YExact YFl C δ rest (step st a) θ]
    by_cases hhold : blockSafetyMarginHolds YFl C δ st.1 a
    · have hst : step st a = st := stageOneScanStep_of_pos hbk YExact YFl C δ st a hhold
      rw [hst]
      constructor
      · rintro (hmem | ⟨pre, post, rfl, hfail⟩)
        · exact Or.inl hmem
        · exact Or.inr ⟨a :: pre, post, rfl, by simpa [step, hst] using hfail⟩
      · rintro (hmem | ⟨pre, post, happ, hfail⟩)
        · exact Or.inl hmem
        · cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at happ
            obtain ⟨rfl, rfl⟩ := happ
            exact False.elim (hfail hhold)
          | cons b pre' =>
            simp only [List.cons_append, List.cons.injEq] at happ
            obtain ⟨rfl, rfl⟩ := happ
            exact Or.inr ⟨pre', post, rfl, by simpa [step, hst] using hfail⟩
    · have hst : step st a =
          (fun j ↦ max (st.1 j)
            (Finset.univ.sup' ⟨⟨0, hbk⟩, Finset.mem_univ _⟩ (fun r ↦ YExact a r j)),
            insert a st.2) :=
        stageOneScanStep_of_neg hbk YExact YFl C δ st a hhold
      have hsnd : θ ∈ (step st a).2 ↔ θ = a ∨ θ ∈ st.2 := by
        rw [hst]
        exact Finset.mem_insert
      rw [hsnd]
      constructor
      · rintro ((rfl | hmem) | ⟨pre, post, rfl, hfail⟩)
        · exact Or.inr ⟨[], rest, rfl, hhold⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨a :: pre, post, rfl, hfail⟩
      · rintro (hmem | ⟨pre, post, happ, hfail⟩)
        · exact Or.inl (Or.inr hmem)
        · cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at happ
            obtain ⟨rfl, rfl⟩ := happ
            exact Or.inl (Or.inl rfl)
          | cons b pre' =>
            simp only [List.cons_append, List.cons.injEq] at happ
            obtain ⟨rfl, rfl⟩ := happ
            exact Or.inr ⟨pre', post, rfl, hfail⟩

/-- Membership characterization for the recomputed sub-block set `(stageOneScan ...).2`: `θ` is
recomputed if and only if `order` splits as `pre ++ θ :: post` for some prefix `pre` after which
the safety-margin condition fails at `θ`. -/
theorem stageOneScan_mem_iff {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (μ : Fin b_q → ℝ) (order : List (Fin N_k)) (θ : Fin N_k) :
    θ ∈ (stageOneScan hbk YExact YFl C δ μ order).2 ↔
      ∃ pre post : List (Fin N_k), order = pre ++ θ :: post ∧
        ¬ blockSafetyMarginHolds YFl C δ
          (stageOneScan hbk YExact YFl C δ μ pre).1 θ := by
  rw [stageOneScan_def,
    foldl_stageOneScanStep_snd_mem_iff hbk YExact YFl C δ order (μ, ∅) θ]
  simp [stageOneScan_def]

private lemma takeWhile_ne_append_cons {α : Type*} [DecidableEq α] (θ : α) :
    ∀ (xs : List α), θ ∈ xs →
      ∃ post : List α, xs = xs.takeWhile (fun x ↦ decide (x ≠ θ)) ++ θ :: post
  | [], h => by simp at h
  | a :: as, h => by
    by_cases ha : a = θ
    · subst ha
      refine ⟨as, ?_⟩
      simp
    · rcases List.mem_cons.mp h with rfl | has
      · exact False.elim (ha rfl)
      · obtain ⟨post, hpost⟩ := takeWhile_ne_append_cons θ as has
        refine ⟨post, ?_⟩
        have htake :
            (a :: as).takeWhile (fun x ↦ decide (x ≠ θ)) =
              a :: as.takeWhile (fun x ↦ decide (x ≠ θ)) :=
          List.takeWhile_cons_of_pos (p := fun x ↦ decide (x ≠ θ)) (decide_eq_true ha)
        rw [htake, List.cons_append, ← hpost]

private lemma stageOneScan_safe_and_mono {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (μ : Fin b_q → ℝ) (order : List (Fin N_k)) (θ : Fin N_k) (j : Fin b_q)
    (hmem : θ ∈ order) (hnotmem : θ ∉ (stageOneScan hbk YExact YFl C δ μ order).2) :
    let pre := order.takeWhile (fun x ↦ decide (x ≠ θ))
    blockSafetyMarginHolds YFl C δ (stageOneScan hbk YExact YFl C δ μ pre).1 θ ∧
      (stageOneScan hbk YExact YFl C δ μ pre).1 j ≤
        (stageOneScan hbk YExact YFl C δ μ order).1 j := by
  intro pre
  obtain ⟨post, hsplit⟩ := takeWhile_ne_append_cons θ order hmem
  have hsafe :
      blockSafetyMarginHolds YFl C δ (stageOneScan hbk YExact YFl C δ μ pre).1 θ := by
    by_contra hfail
    exact hnotmem ((stageOneScan_mem_iff hbk YExact YFl C δ μ order θ).mpr
      ⟨pre, post, hsplit, hfail⟩)
  have hscan_eq :
      stageOneScan hbk YExact YFl C δ μ order =
        (θ :: post).foldl (stageOneScanStep hbk YExact YFl C δ)
          (stageOneScan hbk YExact YFl C δ μ pre) := by
    rw [stageOneScan_def, hsplit, List.foldl_append, ← stageOneScan_def]
  refine ⟨hsafe, ?_⟩
  rw [hscan_eq]
  exact foldl_stageOneScanStep_fst_le hbk YExact YFl C δ (θ :: post) _ j

/-- Running-maximum dominance over non-recomputed sub-blocks: if `θ ∈ order` (`hmem`), `θ` is
not in the recomputed set `(stageOneScan ...).2` (`hnotmem`), `C θ j` maximizes `YFl θ · j`
(`hmaxFl`), and `|YFl θ r j - YExact θ r j|` is bounded by `|μHat_step j| * δ` at the prefix
`order.takeWhile (fun x ↦ decide (x ≠ θ))` (`herr`), then `(stageOneScan ...).1 j` strictly
exceeds `YExact θ r j` for all `r : Fin b_k`. -/
theorem stageOneScan_dominates_nonRecomputed {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (μ : Fin b_q → ℝ) (order : List (Fin N_k)) (θ : Fin N_k) (j : Fin b_q)
    (hmem : θ ∈ order)
    (hnotmem : θ ∉ (stageOneScan hbk YExact YFl C δ μ order).2)
    (hmaxFl : ∀ r : Fin b_k, YFl θ r j ≤ YFl θ (C θ j) j)
    (herr : ∀ r : Fin b_k,
      |YFl θ r j - YExact θ r j| ≤
        |(stageOneScan hbk YExact YFl C δ μ
          (order.takeWhile (fun x ↦ decide (x ≠ θ)))).1 j| * δ) :
    ∀ r : Fin b_k, (stageOneScan hbk YExact YFl C δ μ order).1 j > YExact θ r j := by
  obtain ⟨hsafe, hmono⟩ :=
    stageOneScan_safe_and_mono hbk YExact YFl C δ μ order θ j hmem hnotmem
  have hmargin := hsafe j
  intro r
  have hsub :
      YExact θ r j - YFl θ r j ≤
        |(stageOneScan hbk YExact YFl C δ μ
          (order.takeWhile (fun x ↦ decide (x ≠ θ)))).1 j| * δ :=
    (abs_sub_le_iff.mp (herr r)).2
  have hr_le : YFl θ r j ≤ YFl θ (C θ j) j := hmaxFl r
  linarith

/-- Running-maximum dominance over non-recomputed sub-blocks when `C θ j` is also a maximizer of
`YExact θ · j` and the logit error at `(θ, C θ j, j)` is bounded by `|μHat_step j| * δ`. -/
theorem stageOneScan_dominates_nonRecomputed_of_exact_max {N_k b_k b_q : ℕ} (hbk : 0 < b_k)
    (YExact YFl : Fin N_k → Fin b_k → Fin b_q → ℝ) (C : Fin N_k → Fin b_q → Fin b_k)
    (δ : ℝ) (hδ : 0 ≤ δ) (μ : Fin b_q → ℝ) (order : List (Fin N_k)) (θ : Fin N_k)
    (j : Fin b_q) (hmem : θ ∈ order)
    (hnotmem : θ ∉ (stageOneScan hbk YExact YFl C δ μ order).2)
    (hmaxExact : ∀ r : Fin b_k, YExact θ r j ≤ YExact θ (C θ j) j)
    (herrC :
      |YFl θ (C θ j) j - YExact θ (C θ j) j| ≤
        |(stageOneScan hbk YExact YFl C δ μ
          (order.takeWhile (fun x ↦ decide (x ≠ θ)))).1 j| * δ) :
    ∀ r : Fin b_k, (stageOneScan hbk YExact YFl C δ μ order).1 j > YExact θ r j := by
  obtain ⟨hsafe, hmono⟩ :=
    stageOneScan_safe_and_mono hbk YExact YFl C δ μ order θ j hmem hnotmem
  have hgtC := safety_margin_guarantees_exact_max hδ herrC (hsafe j)
  intro r
  have hr_le : YExact θ r j ≤ max (YExact θ (C θ j) j) (YFl θ (C θ j) j) :=
    le_max_of_le_left (hmaxExact r)
  linarith

end BlockThreatScan

end Papers.arxiv_2609_39361
