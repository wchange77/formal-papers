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
public import Papers.arxiv_2610_28286.PairwiseConflicts
public import Papers.arxiv_2610_28286.CorrectionLearning
public import Papers.arxiv_2610_28286.BinaryCertificate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Joint Non-Vacuity Witnesses, and SQLite Surrogate

Formalizes the small worked examples (`sec:obstacle`, `sec:main-coloring`, `fig:protocol`),
joint hypothesis non-vacuity witnesses for `expected_gap_rate` (`thm:rate`),
`joint_potential_rate_det` (`dev:thm:joint`), and `observable_joint_rate_det` (`cor:observable`),
and the SQLite work surrogate (`sec:main-sqlite`, `appendices/sqlite-feedback.tex`) of Ilin and
Richtárik, *"Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration"*
(`arXiv:2610.28286v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `mismatchObj`, `exactCorrection_mismatch`, `surrogateChange_mismatch_true`: 1-block local/global
  mismatch example (`eq:obstacle`).
- `workedTaskF`, `workedTask_two_step_descent`, `workedTask_blockErrorBound_witness`: 2-block
  coupled task (`eq:worked-task`) and its block error bound (`μ = 3 / 4`).
- `threeBlockScopes`, `protocolObj`, `protocolObj_bestColorMerge`: 3-block path coloring example
  with gains `(4, 3, 2)` (`sec:main-coloring`, `fig:protocol`).
- `clashObj_conflict`, `trapObj_trap_properties`, `trapObj_invariance_under_merge`: colliding
  improvements and single-block trap (`sec:obstacle`).
- `workedTask_expected_gap_rate_witness`, `workedTask_joint_potential_rate_witness`,
  `obsTask_observable_joint_rate_witness`: non-vacuity witnesses for `thm:rate`, `dev:thm:joint`,
  and `cor:observable`.
- `sqliteSurrogate`, `depGraph_sqliteSurrogate_singleton`, `exactCorrection_sqliteSurrogate_zero`,
  `blockErrorBound_sqliteSurrogate_one`, `sqlite_dataset_constants`: SQLite surrogate properties
  (`sec:main-sqlite`, `appendices/sqlite-feedback.tex`).

## Source correspondence

- `sec:obstacle`, `sec:main-coloring`, `fig:protocol`, `appendices/development.tex` (lines 4–51)
- `sec:main-sqlite`, `appendices/sqlite-feedback.tex` (lines 1–107)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_28286

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma bool2_eq {y z : Fin 2 → Bool} (h0 : y 0 = z 0) (h1 : y 1 = z 1) : y = z :=
  funext fun b ↦ by fin_cases b <;> assumption

/-! ### 1. Worked Examples (`sec:obstacle`, `sec:main-coloring`, `fig:protocol`) -/

section WorkedExamples

/-- One-block global objective `F(u) = 1 - u` (`eq:obstacle`). -/
def mismatchObj (x : Unit → Bool) : ℝ := 1 - bitVal (x ())
/-- Definitional expansion of `mismatchObj`. -/
theorem mismatchObj_def (x : Unit → Bool) : mismatchObj x = 1 - bitVal (x ()) := by rfl
/-- One-block local objective `L(u) = u` preferring `false` (`eq:obstacle`). -/
def mismatchLocal (_ : Unit) (u : Bool) : ℝ := bitVal u
/-- Definitional expansion of `mismatchLocal`. -/
theorem mismatchLocal_def (b : Unit) (u : Bool) : mismatchLocal b u = bitVal u := by rfl
/-- Initial state `false` for the 1-block mismatch example (`eq:obstacle`). -/
def mismatchBase : Unit → Bool := fun _ ↦ false

/-- Minimizing the uncorrected local objective keeps `false` (`eq:obstacle`). -/
theorem mismatchLocal_prefers_false : mismatchLocal () false < mismatchLocal () true := by
  simp [mismatchLocal_def]

/-- At `false`, the exact anchored correction sends `true ↦ -2` and `false ↦ 0`. -/
theorem exactCorrection_mismatch :
    exactCorrection mismatchObj mismatchLocal () true mismatchBase = -2 ∧
      exactCorrection mismatchObj mismatchLocal () false mismatchBase = 0 := by
  simp [exactCorrection_def, condChange_def, mismatchObj_def, mismatchLocal_def, mismatchBase]
  norm_num

/-- The corrected local objective prefers `true` with score `-1 < 0`. -/
theorem surrogateChange_mismatch_true :
    surrogateChange mismatchLocal (exactCorrection mismatchObj mismatchLocal) () true
        mismatchBase = -1 ∧
      surrogateChange mismatchLocal (exactCorrection mismatchObj mismatchLocal) () false
        mismatchBase = 0 := by
  simp [surrogateChange_def, exactCorrection_mismatch.1, exactCorrection_mismatch.2,
    mismatchLocal_def, mismatchBase]; norm_num

/-- Global minimum of `mismatchObj` is `0` and initial gap at `false` is `1`. -/
theorem globalMin_and_gap_mismatchObj :
    globalMin mismatchObj = 0 ∧ gap mismatchObj mismatchBase = 1 := by
  have hmin : globalMin mismatchObj = 0 := by
    rw [globalMin_def]
    exact le_antisymm ((ciInf_le (Set.finite_range _).bddBelow (fun _ ↦ true)).trans_eq
      (by simp [mismatchObj_def])) (le_ciInf fun x ↦ by
        rw [mismatchObj_def]; linarith [bitVal_le_one (x ())])
  exact ⟨hmin, by rw [gap_def, hmin, mismatchObj_def]; simp [mismatchBase]⟩

/-- Two-block disagreement objective `F(x₀,x₁) = (1 - x₀) + (1 - x₁) + (1/4)(x₀ - x₁)^2`
(`eq:worked-task`). -/
noncomputable def workedTaskF (x : Fin 2 → Bool) : ℝ :=
  (1 - bitVal (x 0)) + (1 - bitVal (x 1)) + (1 / 4 : ℝ) * (bitVal (x 0) - bitVal (x 1)) ^ 2

/-- Definitional expansion of `workedTaskF`. -/
theorem workedTaskF_def (x : Fin 2 → Bool) :
    workedTaskF x = (1 - bitVal (x 0)) + (1 - bitVal (x 1)) +
      (1 / 4 : ℝ) * (bitVal (x 0) - bitVal (x 1)) ^ 2 := by rfl

/-- Local objective `L_b(u) = u` for the 2-block task (`eq:worked-task`). -/
def workedTaskL (_ : Fin 2) (u : Bool) : ℝ := bitVal u
/-- Definitional expansion of `workedTaskL`. -/
theorem workedTaskL_def (b : Fin 2) (u : Bool) : workedTaskL b u = bitVal u := by rfl
/-- Corner state `(false, false)` for the 2-block worked task. -/
def workedBase00 : Fin 2 → Bool := fun _ ↦ false
/-- Corner state `(true, false)` for the 2-block worked task. -/
def workedBase10 : Fin 2 → Bool := fun b ↦ decide (b = 0)
/-- Corner state `(false, true)` for the 2-block worked task. -/
def workedBase01 : Fin 2 → Bool := fun b ↦ decide (b = 1)
/-- Corner state `(true, true)` for the 2-block worked task. -/
def workedBase11 : Fin 2 → Bool := fun _ ↦ true

/-- Explicit objective values of `workedTaskF` at all four binary states (`eq:worked-task`). -/
theorem workedTaskF_values :
    workedTaskF workedBase00 = 2 ∧ workedTaskF workedBase10 = 5 / 4 ∧
      workedTaskF workedBase01 = 5 / 4 ∧ workedTaskF workedBase11 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [workedTaskF_def, workedBase00, workedBase10, workedBase01, workedBase11] <;> norm_num

/-- Block updates connecting `(false, false) → (true, false) → (true, true)`. -/
theorem workedTask_update_chain :
    blockUpdate workedBase00 0 true = workedBase10 ∧
      blockUpdate workedBase00 1 true = workedBase01 ∧
      blockUpdate workedBase10 1 true = workedBase11 ∧
      blockUpdate workedBase01 0 true = workedBase11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext b; fin_cases b <;> simp [workedBase00, workedBase10, workedBase01, workedBase11])

/-- Exact corrections, conditional changes, and two-step descent on `workedTaskF`
(`appendices/development.tex`, lines 18–40 & 222). -/
theorem workedTask_two_step_descent :
    exactCorrection workedTaskF workedTaskL 0 true workedBase00 = -7 / 4 ∧
      condChange workedTaskF workedBase00 0 true = -3 / 4 ∧
      surrogateChange workedTaskL (exactCorrection workedTaskF workedTaskL) 0 true
        workedBase00 = -3 / 4 ∧
      condChange workedTaskF workedBase10 1 true = -5 / 4 ∧
      exactCorrection workedTaskF workedTaskL 1 true workedBase10 = -9 / 4 ∧
      globalMin workedTaskF = 0 ∧ gap workedTaskF workedBase00 = 2 := by
  have hv := workedTaskF_values; have hu := workedTask_update_chain
  have hmin : globalMin workedTaskF = 0 := by
    rw [globalMin_def]
    exact le_antisymm ((ciInf_le (Set.finite_range _).bddBelow workedBase11).trans_eq hv.2.2.2)
      (le_ciInf fun x ↦ by
        rw [workedTaskF_def]; have := bitVal_le_one (x 0); have := bitVal_le_one (x 1)
        nlinarith [sq_nonneg (bitVal (x 0) - bitVal (x 1))])
  refine ⟨?_, ?_, ?_, ?_, ?_, hmin, by rw [gap_def, hmin, hv.1]; norm_num⟩
  · rw [exactCorrection_def, condChange_def, hu.1, hv.1, hv.2.1]
    simp [workedTaskL_def, workedBase00]; norm_num
  · rw [condChange_def, hu.1, hv.1, hv.2.1]; norm_num
  · rw [surrogateChange_def, exactCorrection_def, condChange_def, hu.1, hv.1, hv.2.1]
    simp [workedTaskL_def, workedBase00]; norm_num
  · rw [condChange_def, hu.2.2.1, hv.2.1, hv.2.2.2]; norm_num
  · rw [exactCorrection_def, condChange_def, hu.2.2.1, hv.2.1, hv.2.2.2]
    simp [workedTaskL_def, workedBase10]; norm_num

/-- Factor scopes `N 0 = {0, 1}`, `N 1 = {0, 2}` on 3 blocks (`sec:main-coloring`). -/
def threeBlockScopes : Fin 2 → Set (Fin 3) | 0 => {0, 1} | 1 => {0, 2}

/-- Adjacency characterization for the 3-block path dependency graph (`sec:main-coloring`). -/
theorem depGraph_threeBlockScopes_adj :
    (depGraph threeBlockScopes).Adj 0 1 ∧ (depGraph threeBlockScopes).Adj 0 2 ∧
      ¬ (depGraph threeBlockScopes).Adj 1 2 := by
  refine ⟨(depGraph_adj _ _ _).mpr ⟨by decide, 0, by simp [threeBlockScopes],
    by simp [threeBlockScopes]⟩, (depGraph_adj _ _ _).mpr ⟨by decide, 1,
    by simp [threeBlockScopes], by simp [threeBlockScopes]⟩, ?_⟩
  rw [depGraph_adj]; rintro ⟨_, a, ha1, ha2⟩; fin_cases a <;> simp [threeBlockScopes] at ha1 ha2

/-- Proper `2`-coloring `χ 0 = 1`, `χ 1 = 0`, `χ 2 = 0` for `depGraph threeBlockScopes`. -/
def threeBlockColoring : (depGraph threeBlockScopes).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun b ↦ match b with | 0 => 1 | 1 => 0 | 2 => 0) fun {u v} hadj ↦ by
    rw [depGraph_adj] at hadj; rcases hadj with ⟨hne, a, ha1, ha2⟩
    fin_cases a <;> fin_cases u <;> fin_cases v <;> simp [threeBlockScopes] at hne ha1 ha2 ⊢

/-- Constructed 3-block objective realizing the `fig:protocol` gains `(4, 3, 2)`. -/
def protocolObj (x : Fin 3 → Bool) : ℝ :=
  -4 * bitVal (x 0) - 3 * bitVal (x 1) - 2 * bitVal (x 2) +
    10 * bitVal (x 0) * bitVal (x 1) + 10 * bitVal (x 0) * bitVal (x 2)

/-- Pairwise factor terms for `protocolObj` on `threeBlockScopes`. -/
def protocolFactor : Fin 2 → (Fin 3 → Bool) → ℝ
  | 0, x => -2 * bitVal (x 0) - 3 * bitVal (x 1) + 10 * bitVal (x 0) * bitVal (x 1)
  | 1, x => -2 * bitVal (x 0) - 2 * bitVal (x 2) + 10 * bitVal (x 0) * bitVal (x 2)

/-- `protocolObj` admits the `threeBlockScopes` factor decomposition. -/
theorem isFactorDecomp_protocolObj :
    IsFactorDecomp protocolObj threeBlockScopes protocolFactor := by
  rw [isFactorDecomp_iff]; refine ⟨fun x ↦ ?_, fun a x y hxy ↦ ?_⟩
  · rw [Fin.sum_univ_two]; simp [protocolObj, protocolFactor]; ring
  · fin_cases a
    · simp [protocolFactor, hxy 0 (by simp [threeBlockScopes]),
        hxy 1 (by simp [threeBlockScopes])]
    · simp [protocolFactor, hxy 0 (by simp [threeBlockScopes]),
        hxy 2 (by simp [threeBlockScopes])]

/-- Color merge on `protocolObj` compares `3 + 2 = 5 > 4` and selects color `0`
(`fig:protocol`). -/
theorem protocolObj_bestColorMerge :
    colorGainSum protocolObj threeBlockColoring (fun _ ↦ false) (fun _ ↦ true) 0 = 5 ∧
      colorGainSum protocolObj threeBlockColoring (fun _ ↦ false) (fun _ ↦ true) 1 = 4 ∧
      protocolObj (fun _ ↦ false) - protocolObj (bestColorMerge protocolObj threeBlockColoring
        (fun _ ↦ false) (fun _ ↦ true)) = 5 := by
  let x₀ : Fin 3 → Bool := fun _ ↦ false; let U : Fin 3 → Bool := fun _ ↦ true
  have hg : ∀ b : Fin 3, verifiedGain protocolObj x₀ b (U b) = ![4, 3, 2] b := fun b ↦ by
    have hup : blockUpdate x₀ b (U b) = fun c : Fin 3 ↦ decide (c = b) := by
      ext c; fin_cases c <;> fin_cases b <;> simp [x₀, U]
    fin_cases b <;> (rw [verifiedGain_def, condChange_def, hup]; simp [protocolObj, x₀])
  have hc : colorGainSum protocolObj threeBlockColoring x₀ U 0 = 5 ∧
      colorGainSum protocolObj threeBlockColoring x₀ U 1 = 4 := by
    have hcol : threeBlockColoring 0 = 1 ∧ threeBlockColoring 1 = 0 ∧
        threeBlockColoring 2 = 0 := ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [colorGainSum_def, Finset.sum_filter, Fin.sum_univ_three]
      simp [hcol.1, hcol.2.1, hcol.2.2, hg]; norm_num
    · rw [colorGainSum_def, Finset.sum_filter, Fin.sum_univ_three]
      simp [hcol.1, hcol.2.1, hcol.2.2, hg]
  have hbest : bestColorIdx protocolObj threeBlockColoring x₀ U = 0 := by
    have hle := le_colorGainSum_bestColorIdx protocolObj threeBlockColoring x₀ U 0
    rcases fin2_cases (bestColorIdx protocolObj threeBlockColoring x₀ U) with h | h
    · exact h
    · rw [h, hc.1, hc.2] at hle; norm_num at hle
  exact ⟨hc.1, hc.2, by rw [bestColorMerge_gain_eq isFactorDecomp_protocolObj, hbest, hc.1]⟩

/-- Clashing-changes objective `F(x₀,x₁) = (1 - x₀) + (1 - x₁) + 3 x₀ x₁` (`sec:obstacle`). -/
def clashObj (x : Fin 2 → Bool) : ℝ :=
  (1 - bitVal (x 0)) + (1 - bitVal (x 1)) + 3 * bitVal (x 0) * bitVal (x 1)

/-- Each block lowers `clashObj` from `2` to `1`, yet combining both raises it to `3` with
positive pairwise interaction `3 > 0` (`sec:obstacle`). -/
theorem clashObj_conflict :
    clashObj workedBase00 = 2 ∧ condChange clashObj workedBase00 0 true = -1 ∧
      condChange clashObj workedBase00 1 true = -1 ∧ clashObj workedBase11 = 3 ∧
      pairwiseInteraction clashObj workedBase00 workedBase11 0 1 = 3 ∧
      (conflictGraph clashObj workedBase00 workedBase11).Adj 0 1 := by
  have hu := workedTask_update_chain
  have hv : clashObj workedBase00 = 2 ∧ clashObj workedBase10 = 1 ∧
      clashObj workedBase01 = 1 ∧ clashObj workedBase11 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [clashObj, workedBase00]; norm_num
    · simp [clashObj, workedBase10]
    · simp [clashObj, workedBase01]
    · simp [clashObj, workedBase11]
  have hc0 : condChange clashObj workedBase00 0 true = -1 := by
    rw [condChange_def, hu.1, hv.2.1, hv.1]; norm_num
  have hc1 : condChange clashObj workedBase00 1 true = -1 := by
    rw [condChange_def, hu.2.1, hv.2.2.1, hv.1]; norm_num
  have hsub : subsetUpdate ({0, 1} : Set (Fin 2)) workedBase11 workedBase00 = workedBase11 := by
    ext b; fin_cases b <;> simp [workedBase11]
  have hxi : pairwiseInteraction clashObj workedBase00 workedBase11 0 1 = 3 := by
    rw [pairwiseInteraction_def, hsub, hv.2.2.2, hv.1]; simp [workedBase11, hc0, hc1]; norm_num
  exact ⟨hv.1, hc0, hc1, hv.2.2.2, hxi, (conflictGraph_adj _ _ _ _ _).mpr ⟨by decide,
    by simp [verifiedGain_pos_iff, workedBase11, hc0],
    by simp [verifiedGain_pos_iff, workedBase11, hc1], by linarith⟩⟩

/-- Single-block trap objective `F(0,0)=1, F(1,0)=F(0,1)=2, F(1,1)=0` (`sec:obstacle`). -/
def trapObj (x : Fin 2 → Bool) : ℝ :=
  if x 0 && x 1 then 0 else if x 0 || x 1 then 2 else 1

/-- Values, zero block decreases, failure of `BlockErrorBound`, and invariance under merges at
the trap `(false, false)` (`sec:obstacle`). -/
theorem trapObj_trap_properties :
    trapObj workedBase00 = 1 ∧ trapObj workedBase10 = 2 ∧
      trapObj workedBase01 = 2 ∧ trapObj workedBase11 = 0 ∧
      globalMin trapObj = 0 ∧ gap trapObj workedBase00 = 1 ∧
      (∀ b : Fin 2, bestBlockDecrease trapObj workedBase00 b = 0) ∧
      (¬ ∃ μ, BlockErrorBound trapObj μ workedBase00) := by
  have hu := workedTask_update_chain
  have ⟨h00, h10, h01, h11⟩ : trapObj workedBase00 = 1 ∧ trapObj workedBase10 = 2 ∧
      trapObj workedBase01 = 2 ∧ trapObj workedBase11 = 0 := by
    simp [trapObj, workedBase00, workedBase10, workedBase01, workedBase11]
  have hmin : globalMin trapObj = 0 := by
    rw [globalMin_def]
    exact le_antisymm ((ciInf_le (Set.finite_range _).bddBelow workedBase11).trans_eq h11)
      (le_ciInf fun x ↦ by dsimp only [trapObj]; split_ifs <;> norm_num)
  have hgap : gap trapObj workedBase00 = 1 := by rw [gap_def, h00, hmin]; norm_num
  have hD : ∀ b : Fin 2, bestBlockDecrease trapObj workedBase00 b = 0 := fun b ↦ by
    refine le_antisymm ?_ (bestBlockDecrease_nonneg trapObj workedBase00 b)
    rw [bestBlockDecrease_def, neg_nonpos]; refine le_ciInf fun u ↦ ?_; rw [condChange_def]
    rcases fin2_cases b with rfl | rfl <;> cases u
    · rw [show (false : Bool) = workedBase00 0 from rfl, blockUpdate_same_eq, sub_self]
    · rw [hu.1, h10, h00]; norm_num
    · rw [show (false : Bool) = workedBase00 1 from rfl, blockUpdate_same_eq, sub_self]
    · rw [hu.2.1, h01, h00]; norm_num
  exact ⟨h00, h10, h01, h11, hmin, hgap, hD, fun ⟨μ, hμ⟩ ↦ by
    rw [blockErrorBound_iff, hgap, mul_one, Fin.sum_univ_two, hD 0, hD 1, add_zero] at hμ
    linarith⟩

/-- Any exact-correction protocol proposing improving or unchanged candidates leaves the trap
`(false, false)` unchanged under best-color, best-combination, and greedy-combination merges. -/
theorem trapObj_invariance_under_merge {A : Type*} {N : A → Set (Fin 2)} {κ : ℕ}
    (L : ∀ _ : Fin 2, Bool → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (U : Fin 2 → Bool)
    (hprop : ∀ b, surrogateChange L (exactCorrection trapObj L) b (U b) workedBase00 < 0 ∨
      U b = workedBase00 b) :
    U = workedBase00 ∧ bestColorMerge trapObj χ workedBase00 U = workedBase00 ∧
      bestCombinationMerge trapObj workedBase00 U = workedBase00 ∧
      greedyCombinationMerge trapObj χ workedBase00 U = workedBase00 ∧
      gap trapObj (bestColorMerge trapObj χ workedBase00 U) = 1 ∧
      gap trapObj (bestCombinationMerge trapObj workedBase00 U) = 1 := by
  have hres := trap_invariance_under_merge trapObj L (exactCorrection trapObj L) χ workedBase00 U
    trapObj_trap_properties.2.2.2.2.2.2.1 (fun _ _ ↦ rfl) hprop
  refine ⟨hres.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, ?_, ?_⟩ <;>
    simp [hres.2.2.2.2.2.2, trapObj_trap_properties.2.2.2.2.2.1]

end WorkedExamples

/-! ### 2. Joint Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private noncomputable def uniformMeasure (α : Type*) [Fintype α] [Nonempty α]
    (m : MeasurableSpace α) : Measure[m] α :=
  @PMF.toMeasure α m (PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]))

private lemma isProb_uniformMeasure (α : Type*) [Fintype α] [Nonempty α]
    (m : MeasurableSpace α) : IsProbabilityMeasure (uniformMeasure α m) := by
  have : MeasurableSpace α := m; exact @PMF.toMeasure.isProbabilityMeasure α m _

private lemma discreteMeasurable_top {Ω Y : Type*} (f : Ω → Y) :
    DiscreteMeasurable (⊤ : MeasurableSpace Ω) f :=
  (discreteMeasurable_iff ⊤ f).mpr fun _ ↦ trivial

private lemma integral_uniform_card2 {α : Type*} [Fintype α] [Nonempty α]
    (hcard : Fintype.card α = 2) {a b : α} (hne : a ≠ b) (f : α → ℝ) :
    ∫ ω, f ω ∂(uniformMeasure α ⊤) = (f a + f b) / 2 := by
  classical
  have : IsProbabilityMeasure (uniformMeasure α ⊤) := isProb_uniformMeasure α ⊤
  have hfin : Integrable f (uniformMeasure α ⊤) :=
    (discreteMeasurable_top (id : α → α)).integrable_comp le_rfl f
  have hsing : ∀ x : α, (uniformMeasure α ⊤).real {x} = 1 / 2 := fun x ↦ by
    rw [Measure.real, uniformMeasure, @PMF.toMeasure_apply_singleton _ ⊤ _ _ (by trivial),
      PMF.ofFintype_apply, hcard]; norm_num
  have huniv : (Finset.univ : Finset α) = {a, b} :=
    (Finset.eq_univ_of_card {a, b} (by rw [Finset.card_pair hne, hcard])).symm
  rw [integral_fintype hfin, huniv, Finset.sum_pair hne, hsing a, hsing b, smul_eq_mul,
    smul_eq_mul]; ring

private noncomputable def twoStageFiltration (Ω : Type*) :
    Filtration ℕ (⊤ : MeasurableSpace Ω) where
  seq k := if k = 0 then ⊥ else ⊤
  mono' _ _ h := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' _ := le_top

private lemma lt_one_cases {P : ℕ → Prop} (h : P 0) : ∀ k < 1, P k := fun k hk ↦ by
  cases Nat.lt_one_iff.mp hk; exact h

private lemma condLocalContraction_exact_one_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} {B : Type*} {X : B → Type*} [∀ b, Finite (X b)]
    (ℋ_cal : ℕ → MeasurableSpace Ω) (L : ∀ b, X b → ℝ) (x U : ℕ → Ω → ∀ b, X b)
    (R0 : Ω → ∀ b, X b → (∀ b', X b') → ℝ) (Rhat : ℕ → Ω → ∀ b, X b → (∀ b', X b') → ℝ)
    (hR0 : Rhat 0 = R0) (hanch : ∀ ω, IsAnchored (R0 ω))
    (hmin : ∀ ω b, surrogateChange L (R0 ω) b (U 0 ω b) (x 0 ω) =
      surrogateMin L (R0 ω) b (x 0 ω)) :
    ∀ k < 1, CondLocalContraction (m := ℋ_cal k) ℙ L (x k) (U k) (Rhat k) (fun _ ↦ 1 / 2) 1 :=
  lt_one_cases (by
    rw [condLocalContraction_iff, hR0]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, Nat.zero_lt_one, fun b ↦ ?_⟩
    have hfun : (fun ω ↦ surrogateChange L (R0 ω) b (U 0 ω b) (x 0 ω) -
        surrogateMin L (R0 ω) b (x 0 ω)) = 0 := by ext ω; exact sub_eq_zero.mpr (hmin ω b)
    rw [hfun, condExp_zero]; filter_upwards with ω
    have hnp := surrogateMin_nonpos_of_anchored (L := L) (hanch ω) b (x 0 ω)
    simp only [Pi.zero_apply]; linarith)

/-- Single-factor decomposition of `workedTaskF` with complete dependency graph (`κ = 2`). -/
theorem isFactorDecomp_workedTask :
    IsFactorDecomp workedTaskF (fun _ : Unit ↦ Set.univ) (fun _ x ↦ workedTaskF x) :=
  isFactorDecomp_globalFactor workedTaskF

/-- Canonical `2`-coloring of `workedTaskF`'s dependency graph. -/
def workedTaskColoring : (depGraph (fun _ : Unit ↦ (Set.univ : Set (Fin 2)))).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk id fun h ↦ (depGraph_adj _ _ _).mp h |>.1

/-- `workedTaskF` satisfies `BlockErrorBound workedTaskF (3 / 4)` everywhere and witnesses
`blockErrorBound_exists_iff` (`prop:geometry`) on a coupled 2-block task. -/
theorem workedTask_blockErrorBound_witness :
    (∀ y, BlockErrorBound workedTaskF (3 / 4) y) ∧
      (∃ μ, ∀ y, BlockErrorBound workedTaskF μ y) := by
  have hv := workedTaskF_values; have hu := workedTask_update_chain
  have hD : ∀ {a c : Fin 2 → Bool} (b : Fin 2) (u : Bool), blockUpdate a b u = c →
      workedTaskF a - workedTaskF c ≤ bestBlockDecrease workedTaskF a b := fun {a c} b u hc ↦ by
    have h := neg_condChange_le_bestBlockDecrease workedTaskF a b u
    rwa [condChange_def, hc, neg_sub] at h
  have heb : ∀ y, BlockErrorBound workedTaskF (3 / 4) y := fun y ↦
    (blockErrorBound_iff _ _ _).mpr ⟨by norm_num, by norm_num, by
      rw [Fin.sum_univ_two, gap_def, workedTask_two_step_descent.2.2.2.2.2.1, sub_zero]
      cases hy0 : y 0 <;> cases hy1 : y 1
      · rw [bool2_eq hy0 hy1 (z := workedBase00)]
        linarith [hD 0 true hu.1, hD 1 true hu.2.1, hv.1, hv.2.1, hv.2.2.1]
      · rw [bool2_eq hy0 hy1 (z := workedBase01)]
        linarith [hD 0 true hu.2.2.2, bestBlockDecrease_nonneg workedTaskF workedBase01 1,
          hv.2.2.1, hv.2.2.2]
      · rw [bool2_eq hy0 hy1 (z := workedBase10)]
        linarith [bestBlockDecrease_nonneg workedTaskF workedBase10 0, hD 1 true hu.2.2.1,
          hv.2.1, hv.2.2.2]
      · rw [bool2_eq hy0 hy1 (z := workedBase11), hv.2.2.2, mul_zero]
        exact add_nonneg (bestBlockDecrease_nonneg _ _ _) (bestBlockDecrease_nonneg _ _ _)⟩
  exact ⟨heb, (blockErrorBound_exists_iff workedTaskF).mpr fun y hy ↦ by
    have h := (blockErrorBound_iff _ _ _).mp (heb y)
    simp_rw [hy, Finset.sum_const_zero] at h; nlinarith [gap_nonneg workedTaskF y]⟩

/-- Joint non-vacuity witness for `expected_gap_rate` (`thm:rate`) on `workedTaskF`:
`K = 1`, `κ = 2`, `μ = 3 / 4`, `ρ = 1 / 2`, `H = 1`, `δStar = δU = 1 / 4`, initial gap `2`. -/
theorem workedTask_expected_gap_rate_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : Measure Ω) (_ : IsProbabilityMeasure ℙ)
      (x : ℕ → Ω → Fin 2 → Bool),
      (∀ ω, x 0 ω = workedBase00) ∧ gap workedTaskF workedBase00 = 2 ∧
      ∫ ω, gap workedTaskF (x 1 ω) ∂ℙ ≤
        (1 - descentRate (3 / 4) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 2) ^ 1 *
          ∫ ω, gap workedTaskF (x 0 ω) ∂ℙ +
          (errorOffset (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 4) 1 2 /
            descentRate (3 / 4) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 2) *
            (1 - (1 - descentRate (3 / 4) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 2) ^ 1) := by
  let Ω := Bool; let mΩ : MeasurableSpace Ω := ⊤; let ℙ : Measure[mΩ] Ω := uniformMeasure Bool ⊤
  have hprob : IsProbabilityMeasure ℙ := isProb_uniformMeasure Bool ⊤
  let ℋ := twoStageFiltration Ω
  let U : ℕ → Ω → Fin 2 → Bool := fun _ ω ↦ if ω then workedBase11 else workedBase00
  let x : ℕ → Ω → Fin 2 → Bool
    | 0, _ => workedBase00
    | _ + 1, ω => bestColorMerge workedTaskF workedTaskColoring workedBase00 (U 0 ω)
  let Rhat : ℕ → Ω → ∀ b : Fin 2, Bool → (Fin 2 → Bool) → ℝ := fun _ _ b u y ↦
    exactCorrection workedTaskF workedTaskL b u y + if u = y b then 0 else (1 / 4 : ℝ)
  have hx : ∀ k < 1, DiscreteMeasurable (ℋ k) (x k) :=
    lt_one_cases (discreteMeasurable_const ⊥ workedBase00)
  have hRhat : ∀ k < 1, ∀ b u y,
      StronglyMeasurable[ℋ k] (fun ω ↦ Rhat k ω b u y) ∧ Integrable (fun ω ↦ Rhat k ω b u y) ℙ :=
    lt_one_cases fun _ _ _ ↦ ⟨stronglyMeasurable_const, integrable_const _⟩
  have hacc : ∀ k < 1, TwoPointAccuracy (m := ℋ k) ℙ workedTaskF workedTaskL (x k) (U k)
      (Rhat k) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 4) := lt_one_cases
    (twoPointAccuracy_of_uniform (ℋ.le 0) (hx 0 zero_lt_one) (discreteMeasurable_top _)
      (fun b u y ↦ (hRhat 0 zero_lt_one b u y).2) (Filter.Eventually.of_forall fun _ _ ↦ by
        simp [Rhat]) (Filter.Eventually.of_forall fun _ _ _ ↦ by
        simp only [Rhat, add_sub_cancel_left]; split_ifs <;> norm_num))
  have hloc : ∀ k < 1, CondLocalContraction (m := ℋ k) ℙ workedTaskL (x k) (U k) (Rhat k)
      (fun _ ↦ 1 / 2) 1 := lt_one_cases (by
    rw [condLocalContraction_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, Nat.zero_lt_one, fun b ↦ ?_⟩
    have hsur : ∀ u, surrogateChange workedTaskL (Rhat 0 false) b u workedBase00 =
        if u then -1 / 2 else 0 := fun u ↦ by
      rw [surrogateChange_def]; dsimp only [Rhat]; cases u
      · rw [show (false : Bool) = workedBase00 b from rfl, exactCorrection_self,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero, sub_self, add_zero]; rfl
      · have hv := workedTaskF_values; have hu := workedTask_update_chain
        rcases fin2_cases b with rfl | rfl <;>
          [rw [exactCorrection_def, condChange_def, hu.1, hv.1, hv.2.1];
           rw [exactCorrection_def, condChange_def, hu.2.1, hv.1, hv.2.2.1]] <;>
          (simp [workedTaskL_def, workedBase00]; norm_num)
    have hmin : ∀ ω, surrogateMin workedTaskL (Rhat 0 ω) b (x 0 ω) = -1 / 2 := fun ω ↦ by
      rw [show Rhat 0 ω = Rhat 0 false from rfl, show x 0 ω = workedBase00 from rfl,
        surrogateMin_def]
      exact le_antisymm ((ciInf_le (Set.finite_range _).bddBelow true).trans_eq (by simp [hsur]))
        (le_ciInf fun u ↦ by rw [hsur]; cases u <;> norm_num)
    have hce : ℙ[(fun ω ↦ surrogateChange workedTaskL (Rhat 0 ω) b (U 0 ω b) (x 0 ω) -
        surrogateMin workedTaskL (Rhat 0 ω) b (x 0 ω)) | ℋ 0] = fun _ ↦ (1 / 4 : ℝ) := by
      have hval : ∀ ω, surrogateChange workedTaskL (Rhat 0 ω) b (U 0 ω b) (x 0 ω) -
          surrogateMin workedTaskL (Rhat 0 ω) b (x 0 ω) = if ω then 0 else (1 / 2 : ℝ) :=
        fun ω ↦ by
          rw [hmin ω, show Rhat 0 ω = Rhat 0 false from rfl, show x 0 ω = workedBase00 from rfl]
          cases ω <;> simp [U, hsur, workedBase00, workedBase11]; norm_num
      rw [show ℋ 0 = ⊥ from rfl, condExp_bot]; ext ω; simp_rw [hval]
      rw [integral_uniform_card2 Fintype.card_bool Bool.false_ne_true]; norm_num
    rw [hce]; filter_upwards with ω; rw [hmin ω]; norm_num)
  exact ⟨Ω, mΩ, ℙ, hprob, x, fun _ ↦ rfl, workedTask_two_step_descent.2.2.2.2.2.2,
    expected_gap_rate ℋ isFactorDecomp_workedTask workedTaskColoring hx (discreteMeasurable_top _)
      (fun _ _ ↦ discreteMeasurable_top _) hRhat hacc hloc
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ workedTask_blockErrorBound_witness.1 _)
      (lt_one_cases (Filter.Eventually.of_forall fun _ ↦ rfl))⟩

/-- Known part `G(x) = x₀ + x₁ + (1/4)(x₀ - x₁)^2` of `workedTaskF` (`eq:worked-features`). -/
noncomputable def workedG (x : Fin 2 → Bool) : ℝ :=
  bitVal (x 0) + bitVal (x 1) + (1 / 4 : ℝ) * (bitVal (x 0) - bitVal (x 1)) ^ 2
/-- Feature map `φ(x) = (x₀, x₁)` in `EuclideanSpace ℝ (Fin 2)` (`eq:worked-features`). -/
noncomputable def workedPhi (x : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![bitVal (x 0), bitVal (x 1)]
/-- True unknown parameter vector `ϑ = (-2, -2)` (`eq:worked-features`). -/
noncomputable def workedTheta : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -2]

/-- Verification of `StaticResidual` (`dev:ass:features`) for `workedTaskF` with `Λ = 1`,
constant `c₀ = 2`. -/
theorem staticResidual_workedTask :
    StaticResidual workedTaskF workedG workedPhi workedTheta 2 (fun _ ↦ 1) := by
  rw [staticResidual_iff]; refine ⟨fun x ↦ ?_, fun b x u ↦ ?_⟩
  · have hin : ⟪workedTheta, workedPhi x⟫_ℝ = -2 * bitVal (x 0) - 2 * bitVal (x 1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp [workedTheta, workedPhi]; ring
    rw [workedTaskF_def, workedG, hin]; ring
  · rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h1 : ∀ a : Bool, ‖bitVal u - bitVal a‖ ^ 2 ≤ 1 := fun a ↦ by
      rw [Real.norm_eq_abs]; exact (sq_le_one_iff₀ (abs_nonneg _)).mpr (abs_bitVal_sub_le_one u a)
    rcases fin2_cases b with rfl | rfl
    · change ‖bitVal (blockUpdate x 0 u 0) - bitVal (x 0)‖ ^ 2 +
          ‖bitVal (blockUpdate x 0 u 1) - bitVal (x 1)‖ ^ 2 ≤ 1
      rw [blockUpdate_self, blockUpdate_of_ne x (by decide : (1 : Fin 2) ≠ 0), sub_self, norm_zero,
        zero_pow (by decide), add_zero]; exact h1 (x 0)
    · change ‖bitVal (blockUpdate x 1 u 0) - bitVal (x 0)‖ ^ 2 +
          ‖bitVal (blockUpdate x 1 u 1) - bitVal (x 1)‖ ^ 2 ≤ 1
      rw [blockUpdate_self, blockUpdate_of_ne x (by decide : (0 : Fin 2) ≠ 1), sub_self, norm_zero,
        zero_pow (by decide), zero_add]; exact h1 (x 1)

/-- Joint non-vacuity witness for `joint_potential_rate_det` (`dev:thm:joint`) on `workedTaskF`
with 2D `EuclideanSpace ℝ (Fin 2)` coordinate probes (`σ = 1 / 2`, `‖0 - ϑ‖ > 0`, `gap = 2`). -/
theorem workedTask_joint_potential_rate_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : Measure Ω) (_ : IsProbabilityMeasure ℙ)
      (x : ℕ → Ω → Fin 2 → Bool) (θhat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ ω, x 0 ω = workedBase00) ∧ (∀ ω, θhat 0 ω = 0) ∧
      0 < ‖(0 : EuclideanSpace ℝ (Fin 2)) - workedTheta‖ ∧
      gap workedTaskF workedBase00 = 2 ∧
      ∫ ω, jointPotential workedTaskF workedTheta (1 / 2)
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 2 (x 1 ω) (θhat 1 ω) ∂ℙ ≤
        (1 - jointTau (3 / 4) (1 / 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 2) ^ 1 *
          jointPotential workedTaskF workedTheta (1 / 2)
            (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 2 workedBase00 0 := by
  let Ω := Fin 2; let mΩ : MeasurableSpace Ω := ⊤
  let ℙ : Measure[mΩ] Ω := uniformMeasure (Fin 2) ⊤
  have hprob : IsProbabilityMeasure ℙ := isProb_uniformMeasure (Fin 2) ⊤
  let ℋ := twoStageFiltration Ω; let ℋ_cal : ℕ → MeasurableSpace Ω := fun _ ↦ ⊤
  let U : ℕ → Ω → Fin 2 → Bool := fun _ ω b ↦ decide (b = ω)
  let x : ℕ → Ω → Fin 2 → Bool
    | 0, _ => workedBase00
    | _ + 1, ω => bestColorMerge workedTaskF workedTaskColoring workedBase00 (U 0 ω)
  let a : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ featDiff workedPhi (U k ω) (x k ω)
  let θhat : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ Nat.rec 0 (fun j prev ↦
    kaczmarzUpdate prev (a j ω) (residualDiff workedTaskF workedG (U j ω) (x j ω))) k
  have ha0 : ∀ ω : Fin 2, a 0 ω = WithLp.toLp 2 (if ω = 0 then ![1, 0] else ![0, 1]) := fun ω ↦
    WithLp.ofLp_injective 2 (by fin_cases ω <;> (ext i; fin_cases i <;>
      simp [a, featDiff_def, workedPhi, U, x, workedBase00]))
  have hexc : ∀ k < 1, ExcitingCalibration (m := ℋ k) ℙ (a k) (1 / 2) := lt_one_cases (by
    rw [excitingCalibration_iff]; refine ⟨by norm_num, Filter.Eventually.of_forall fun ω ↦ ?_⟩
    have hmat : condProjMat (ℋ 0) ℙ (a 0) ω = (1 / 2 : ℝ) • 1 := by
      ext i j; rw [condProjMat_apply, show ℋ 0 = ⊥ from rfl, condExp_bot]
      dsimp only; rw [integral_uniform_card2 (Fintype.card_fin 2) (by decide : (0 : Fin 2) ≠ 1),
        projMat_apply, projMat_apply, ha0 0, ha0 1]
      fin_cases i <;> fin_cases j <;> simp [dotProduct]
    rw [hmat, sub_self]; exact Matrix.PosSemidef.zero)
  have hθ1 : ∀ ω : Fin 2,
      θhat 1 ω = WithLp.toLp 2 (if ω = 0 then ![-2, 0] else ![0, -2]) := fun ω ↦ by
    have hz : U 0 ω = if ω = 0 then workedBase10 else workedBase01 := by
      ext b; fin_cases ω <;> fin_cases b <;> decide
    have hy : residualDiff workedTaskF workedG (U 0 ω) (x 0 ω) = -2 := by
      rw [residualDiff_def, hz, show x 0 ω = workedBase00 from rfl]
      fin_cases ω <;>
        (simp [workedTaskF_values, workedG, workedBase10, workedBase01, workedBase00]; norm_num)
    have hstep : θhat 1 ω = kaczmarzUpdate 0 (a 0 ω) (-2) := by
      change kaczmarzUpdate 0 (a 0 ω) (residualDiff workedTaskF workedG (U 0 ω) (x 0 ω)) = _
      rw [hy]
    apply WithLp.ofLp_injective 2; rw [hstep, kaczmarzUpdate_eq_add, ha0 ω]
    have hn : ‖(WithLp.toLp 2 (if ω = 0 then ![1, 0] else ![0, 1]) :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      fin_cases ω <;> (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num)
    rw [hn]; fin_cases ω <;> (ext i; fin_cases i <;> simp)
  have hloc := condLocalContraction_exact_one_step (ℙ := ℙ) ℋ_cal workedTaskL x U
    (fun ω ↦ learnedCorrection workedG workedPhi (θhat 1 ω) workedTaskL)
    (fun k ω ↦ learnedCorrection workedG workedPhi (θhat (k + 1) ω) workedTaskL) rfl
    (fun ω ↦ isAnchored_learnedCorrection workedG workedPhi (θhat 1 ω) workedTaskL) fun ω b ↦ by
    have hsur : ∀ u, surrogateChange workedTaskL
        (learnedCorrection workedG workedPhi (θhat 1 ω) workedTaskL) b u workedBase00 =
        if u then (if ω = b then -3 / 4 else 5 / 4) else 0 := fun u ↦ by
      rw [surrogateChange_learnedCorrection]; cases u
      · rw [show (false : Bool) = workedBase00 b from rfl, blockUpdate_same_eq, sub_self,
          sub_self, inner_zero_right, add_zero]; rfl
      · rcases fin2_cases ω with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
          (simp [hθ1, workedG, workedPhi, workedBase00, EuclideanSpace.inner_eq_star_dotProduct]
           norm_num)
    rw [surrogateMin_def, show x 0 ω = workedBase00 from rfl]
    refine le_antisymm (le_ciInf fun u ↦ ?_) (ciInf_le (Set.finite_range _).bddBelow _)
    rw [hsur, hsur]; rcases fin2_cases ω with rfl | rfl <;>
      rcases fin2_cases b with rfl | rfl <;> cases u <;> simp [U] <;> norm_num
  have hnorm_pos : 0 < ‖(0 : EuclideanSpace ℝ (Fin 2)) - workedTheta‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [workedTheta] at h0
  exact ⟨Ω, mΩ, ℙ, hprob, x, θhat, fun _ ↦ rfl, fun _ ↦ rfl, hnorm_pos,
    workedTask_two_step_descent.2.2.2.2.2.2,
    joint_potential_rate_det (by norm_num : (0 : ℕ) < 2) ℋ ℋ_cal isFactorDecomp_workedTask
      workedTaskColoring staticResidual_workedTask workedBase00 0 (fun _ ↦ rfl) (fun _ ↦ rfl)
      (lt_one_cases ⟨bot_le, le_rfl⟩) (lt_one_cases (discreteMeasurable_const ⊥ workedBase00))
      (discreteMeasurable_top _) (fun _ _ ↦ discreteMeasurable_top _) (fun _ _ _ _ ↦ trivial)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
      (fun k _ ↦ (discreteMeasurable_top (id : Ω → Ω)).stronglyMeasurable_comp (θhat (k + 1)))
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl) hexc hloc
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ workedTask_blockErrorBound_witness.1 _)
      (lt_one_cases (Filter.Eventually.of_forall fun _ ↦ rfl))⟩

/-- Block dimensions `![1, 1]` for the binary-coordinate non-vacuity witness
(`cor:observable`). -/
abbrev obsDim : Fin 2 → ℕ := fun _ ↦ 1
/-- Explicit identification `obsDim = ![1, 1]`. -/
theorem obsDim_eq : obsDim = ![1, 1] := by ext b; fin_cases b <;> rfl
/-- Pack a `Fin 2 → Fin 1 → Bool` state into `Fin 2 → Bool`. -/
def obsPack (x : ∀ b : Fin 2, Fin (obsDim b) → Bool) : Fin 2 → Bool := fun b ↦ x b 0
/-- Unpack a `Fin 2 → Bool` state into `Fin 2 → Fin 1 → Bool`. -/
def obsUnpack (y : Fin 2 → Bool) : ∀ b : Fin 2, Fin (obsDim b) → Bool := fun b _ ↦ y b
private lemma obsPack_obsUnpack (y : Fin 2 → Bool) : obsPack (obsUnpack y) = y := rfl

/-- Two-block binary coordinate objective equivalent to `workedTaskF` (`cor:observable`). -/
noncomputable def obsTaskF (x : ∀ b : Fin 2, Fin (obsDim b) → Bool) : ℝ :=
  workedTaskF (obsPack x)
private lemma obsTaskF_def (x : ∀ b : Fin 2, Fin (obsDim b) → Bool) :
    obsTaskF x = workedTaskF (obsPack x) := rfl
/-- Local objective `L_b(u) = bitVal (u 0)` on `obsDim = ![1, 1]`. -/
def obsTaskL (b : Fin 2) (u : Fin (obsDim b) → Bool) : ℝ := bitVal (u 0)
/-- Nontrivial coupling term `Ψ(x) = (1/4) (x₀ - x₁)^2` on `obsDim = ![1, 1]`. -/
noncomputable def obsTaskPsi (x : ∀ b : Fin 2, Fin (obsDim b) → Bool) : ℝ :=
  (1 / 4 : ℝ) * (bitVal (obsPack x 0) - bitVal (obsPack x 1)) ^ 2
/-- Unknown coordinate coefficients `ϑ = -2` on `obsDim = ![1, 1]`. -/
def obsTaskTheta : ∀ b : Fin 2, Fin (obsDim b) → ℝ := fun _ _ ↦ -2

/-- Joint non-vacuity witness for `observable_joint_rate_det` (`cor:observable`) with
`d = ![1, 1]`, `p = 1`, nontrivial coupling `obsTaskPsi`, and shrinking `U`. -/
theorem obsTask_observable_joint_rate_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : Measure Ω) (_ : IsProbabilityMeasure ℙ)
      (x : ℕ → Ω → ∀ b : Fin 2, Fin (obsDim b) → Bool)
      (U : ℕ → Ω → ∀ b : Fin 2, Finset (Fin (obsDim b))),
      (∀ ω, x 0 ω = obsUnpack workedBase00) ∧ (∀ ω b, U 0 ω b = Finset.univ) ∧
      (∀ ω b, U 1 ω b = ∅) ∧ BinaryCoordModel obsTaskF obsTaskL obsTaskPsi obsTaskTheta 2 ∧
      0 < obsPotential obsTaskF 1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 1 2
        (obsUnpack workedBase00) (fun _ ↦ Finset.univ) ∧
      ∫ ω, obsPotential obsTaskF 1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 1 2 (x 1 ω) (U 1 ω) ∂ℙ ≤
        (1 - obsTau obsDim 1 (3 / 4) (fun _ ↦ 1 / 2) 1 2) ^ 1 *
          obsPotential obsTaskF 1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 1 2
            (obsUnpack workedBase00) (fun _ ↦ Finset.univ) := by
  have hd : ∀ b, 0 < obsDim b := fun _ ↦ Nat.zero_lt_one
  have hmodel : BinaryCoordModel obsTaskF obsTaskL obsTaskPsi obsTaskTheta 2 := by
    rw [binaryCoordModel_iff]; intro x
    rw [obsTaskF_def, workedTaskF_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [obsTaskL, obsTaskPsi, obsTaskTheta, obsPack, Fin.sum_univ_one]; ring
  let Ω := Bool; let mΩ : MeasurableSpace Ω := ⊤; let ℙ : Measure[mΩ] Ω := uniformMeasure Bool ⊤
  have hprob : IsProbabilityMeasure ℙ := isProb_uniformMeasure Bool ⊤
  let ℋ := twoStageFiltration Ω; let ℋ_cal : ℕ → MeasurableSpace Ω := fun _ ↦ ⊤
  let x₀ := obsUnpack workedBase00; let U₀ : ∀ b, Finset (Fin (obsDim b)) := fun _ ↦ Finset.univ
  let U_prop : ℕ → Ω → ∀ b, Fin (obsDim b) → Bool := fun _ _ ↦ obsUnpack workedBase11
  let U : ℕ → Ω → ∀ b, Finset (Fin (obsDim b)) | 0, _, _ => Finset.univ | _ + 1, _, _ => ∅
  let U_cal : ℕ → Ω → ∀ b, Finset (Fin (obsDim b)) := fun _ _ _ ↦ ∅
  let θhat_cal : ℕ → Ω → ∀ b, Fin (obsDim b) → ℝ := fun _ _ ↦ obsTaskTheta
  let x : ℕ → Ω → ∀ b, Fin (obsDim b) → Bool
    | 0, _ => x₀ | _ + 1, ω => bestColorMerge obsTaskF workedTaskColoring x₀ (U_prop 0 ω)
  have hup : ∀ b (u : Fin (obsDim b) → Bool),
      obsPack (blockUpdate x₀ b u) = blockUpdate workedBase00 b (u 0) := fun b u ↦ by
    ext c; by_cases h : c = b
    · subst h; rw [obsPack, blockUpdate_self, blockUpdate_self]
    · rw [obsPack, blockUpdate_of_ne x₀ h, blockUpdate_of_ne workedBase00 h]; rfl
  have hprobe : ∀ k < 1, ∀ b, ∀ j : Fin (obsDim b), ∀ᵐ ω ∂ℙ, j ∈ U k ω b →
      (1 : ℝ) / ((U k ω b).card : ℝ) ≤
        ℙ[(fun ω' ↦ if j ∈ U k ω' b ∧ j ∉ U_cal k ω' b then (1 : ℝ) else 0) | ℋ k] ω :=
    lt_one_cases fun b j ↦ Filter.Eventually.of_forall fun ω _ ↦ by
      have hcard : (U 0 ω b).card = 1 := by simp [U]
      have hfun : (fun ω' ↦ if j ∈ U 0 ω' b ∧ j ∉ U_cal 0 ω' b then (1 : ℝ) else 0) =
          fun _ ↦ 1 := by ext ω'; simp [U, U_cal, Subsingleton.elim j 0]
      rw [hfun, condExp_const (ℋ.le 0) (1 : ℝ), hcard]; norm_num
  have hloc := condLocalContraction_exact_one_step (ℙ := ℙ) ℋ_cal obsTaskL x U_prop
    (fun ω ↦ binaryLearnedCorrection obsTaskPsi (θhat_cal 0 ω))
    (fun k ω ↦ binaryLearnedCorrection obsTaskPsi (θhat_cal k ω)) rfl
    (fun ω ↦ isAnchored_binaryLearnedCorrection obsTaskPsi (θhat_cal 0 ω)) fun ω b ↦ by
    have hcorr : binaryLearnedCorrection obsTaskPsi obsTaskTheta =
        exactCorrection obsTaskF obsTaskL := by
      ext b' u' y'
      rw [binaryLearnedCorrection_def, exactCorrection_eq_of_binaryCoordModel hmodel]
    have hval : ∀ (b' : Fin 2) (u : Fin (obsDim b') → Bool),
        surrogateChange obsTaskL (exactCorrection obsTaskF obsTaskL) b' u x₀ =
          if u 0 then -3 / 4 else 0 := fun b' u ↦ by
      rw [surrogateChange_eq_condChange_add obsTaskF, condChange_def, obsTaskF_def, obsTaskF_def,
        obsPack_obsUnpack, hup]
      have hv := workedTaskF_values; have huc := workedTask_update_chain
      cases hu0 : u 0
      · have hzero : blockUpdate workedBase00 b' false = workedBase00 := by
          ext c; by_cases hc : c = b' <;> simp [hc, workedBase00]
        rw [hzero, sub_self]; simp
      · rcases fin2_cases b' with rfl | rfl <;>
          [rw [huc.1, hv.1, hv.2.1]; rw [huc.2.1, hv.1, hv.2.2.1]] <;> norm_num
    change surrogateChange obsTaskL (binaryLearnedCorrection obsTaskPsi obsTaskTheta) b
      (U_prop 0 false b) x₀ = surrogateMin obsTaskL
      (binaryLearnedCorrection obsTaskPsi obsTaskTheta) b x₀
    rw [hcorr, surrogateMin_def]
    refine le_antisymm (le_ciInf fun u ↦ ?_) (ciInf_le (Set.finite_range _).bddBelow _)
    rw [hval, hval, show U_prop 0 false b 0 = true from rfl]; cases u 0 <;> norm_num
  have heb : ∀ k < 1, ∀ᵐ ω ∂ℙ, BlockErrorBound obsTaskF (3 / 4) (x k ω) := lt_one_cases
    (Filter.Eventually.of_forall fun _ ↦ (blockErrorBound_iff _ _ _).mpr
      ⟨by norm_num, by norm_num, by
      have hmin_obs : globalMin obsTaskF = 0 := by
        rw [globalMin_def]
        exact le_antisymm
          ((ciInf_le (Set.finite_range _).bddBelow (obsUnpack workedBase11)).trans_eq
            (by rw [obsTaskF_def, obsPack_obsUnpack, workedTaskF_values.2.2.2]))
          (le_ciInf fun z ↦ by
            rw [obsTaskF_def, ← workedTask_two_step_descent.2.2.2.2.2.1]
            exact globalMin_le workedTaskF (obsPack z))
      have hD0 : ∀ b : Fin 2, 3 / 4 ≤ bestBlockDecrease obsTaskF x₀ b := fun b ↦ by
        have hle := neg_condChange_le_bestBlockDecrease obsTaskF x₀ b (U_prop 0 false b)
        rw [condChange_def, obsTaskF_def, obsTaskF_def, obsPack_obsUnpack, hup,
          show U_prop 0 false b 0 = true from rfl] at hle
        have hv := workedTaskF_values; have hu := workedTask_update_chain
        rcases fin2_cases b with rfl | rfl <;>
          [rw [hu.1, hv.1, hv.2.1] at hle; rw [hu.2.1, hv.1, hv.2.2.1] at hle] <;> linarith
      rw [gap_def, hmin_obs, obsTaskF_def, obsPack_obsUnpack, workedTaskF_values.1, sub_zero,
        Fin.sum_univ_two]; linarith [hD0 0, hD0 1]⟩)
  have hpot_pos : 0 < obsPotential obsTaskF 1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 2) 1 2 x₀ U₀ := by
    rw [obsPotential_def]
    have hω := obsOmega_pos hd (p := (1 : ℝ)) (by norm_num) (ρ := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1
      (κ := 2) (fun _ : Fin 2 ↦ ⟨by norm_num, by norm_num⟩) (by norm_num)
    have hrad : totalRadius (fun (_ : Fin 2) (_ : Fin _) ↦ (2 : ℝ)) U₀ = 4 := by
      rw [totalRadius_def, Fin.sum_univ_two]; simp [blockRadius_def, U₀]; norm_num
    rw [hrad]; linarith [gap_nonneg obsTaskF x₀]
  exact ⟨Ω, mΩ, ℙ, hprob, x, U, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hmodel, hpot_pos,
    observable_joint_rate_det (M := fun (_ : Fin 2) (_ : Fin _) ↦ (2 : ℝ)) ℋ ℋ_cal hd hmodel
      (isFactorDecomp_globalFactor obsTaskF) workedTaskColoring x₀ U₀ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (by norm_num) (by norm_num) (fun _ _ ↦ by norm_num) (lt_one_cases bot_le) (fun _ _ ↦ le_rfl)
      (lt_one_cases (discreteMeasurable_const ⊥ x₀)) (discreteMeasurable_top _)
      (fun _ _ ↦ discreteMeasurable_top _) (lt_one_cases (discreteMeasurable_const ⊥ U₀))
      (discreteMeasurable_top _) (fun _ _ ↦ discreteMeasurable_top _)
      (fun _ _ _ _ ↦ stronglyMeasurable_const)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ _ ↦ Finset.empty_subset _)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ _ ↦ Finset.Subset.rfl) hprobe
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim)
      hloc heb (lt_one_cases (Filter.Eventually.of_forall fun _ ↦ rfl))⟩

end NonVacuityWitnesses

/-! ### 3. SQLite Surrogate & Arithmetic (`sec:main-sqlite`, `appendices/sqlite-feedback.tex`) -/

section SQLiteSurrogate

/-- Separable 3-source SQLite work surrogate `J_q(a) = ∑_{s=0}^2 v_s(a_s)`
(`eq:sqlite-surrogate`). -/
def sqliteSurrogate (v : Fin 3 → Bool → ℝ) (a : Fin 3 → Bool) : ℝ := ∑ s : Fin 3, v s (a s)
/-- Definitional expansion of `sqliteSurrogate`. -/
theorem sqliteSurrogate_def (v : Fin 3 → Bool → ℝ) (a : Fin 3 → Bool) :
    sqliteSurrogate v a = ∑ s : Fin 3, v s (a s) := by rfl

/-- `sqliteSurrogate` admits a singleton factor decomposition with empty dependency graph `⊥`. -/
theorem isFactorDecomp_sqliteSurrogate (v : Fin 3 → Bool → ℝ) :
    IsFactorDecomp (sqliteSurrogate v) (fun s : Fin 3 ↦ ({s} : Set (Fin 3)))
      (fun s a ↦ v s (a s)) :=
  (isFactorDecomp_iff _ _ _).mpr ⟨fun _ ↦ rfl, fun s _ _ hxy ↦ congrArg (v s) (hxy s rfl)⟩

/-- The singleton-factor dependency graph of `sqliteSurrogate` is edgeless (`⊥`) and
`1`-colorable (`appendices/sqlite-feedback.tex`, line 26). -/
theorem depGraph_sqliteSurrogate_singleton :
    depGraph (fun s : Fin 3 ↦ ({s} : Set (Fin 3))) = ⊥ ∧
      (depGraph (fun s : Fin 3 ↦ ({s} : Set (Fin 3)))).Colorable 1 :=
  ⟨depGraph_singleton, depGraph_singleton_colorable⟩

/-- Because `sqliteSurrogate` is separable, its exact correction vanishes identically. -/
theorem exactCorrection_sqliteSurrogate_zero (v : Fin 3 → Bool → ℝ) (s : Fin 3) (u : Bool)
    (a : Fin 3 → Bool) : exactCorrection (sqliteSurrogate v) v s u a = 0 :=
  exactCorrection_eq_zero_of_separable (c₀ := 0) (fun _ ↦ by rw [sqliteSurrogate_def, add_zero])
    s u a

/-- Exact fan-out surrogate satisfies `BlockErrorBound` with constant `μ = 1`
(`appendices/sqlite-feedback.tex`, line 99). -/
theorem blockErrorBound_sqliteSurrogate_one (v : Fin 3 → Bool → ℝ) (a : Fin 3 → Bool) :
    BlockErrorBound (sqliteSurrogate v) 1 a := by
  rw [blockErrorBound_iff]; refine ⟨zero_lt_one, le_rfl, ?_⟩
  let uStar : Fin 3 → Bool := fun s ↦ if v s false ≤ v s true then false else true
  have huStar_le : ∀ s u, v s (uStar s) ≤ v s u := fun s u ↦ by
    dsimp only [uStar]; split_ifs with h <;> cases u <;> [exact le_rfl; exact h;
      exact le_of_not_ge h; exact le_rfl]
  have hmin : globalMin (sqliteSurrogate v) = sqliteSurrogate v uStar := by
    rw [globalMin_def]
    exact le_antisymm (ciInf_le (Set.finite_range _).bddBelow uStar)
      (le_ciInf fun y ↦ Finset.sum_le_sum fun s _ ↦ huStar_le s (y s))
  rw [one_mul, gap_def, hmin, sqliteSurrogate_def, sqliteSurrogate_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hle := neg_condChange_le_bestBlockDecrease (sqliteSurrogate v) a s (uStar s)
  have hdiff : condChange (sqliteSurrogate v) a s (uStar s) = v s (uStar s) - v s (a s) := by
    rw [condChange_def, sqliteSurrogate_def, sqliteSurrogate_def, ← Finset.sum_sub_distrib]
    exact (Finset.sum_eq_single s (fun s' _ hs' ↦ by rw [blockUpdate_of_ne a hs', sub_self])
      (fun hs ↦ (hs (Finset.mem_univ s)).elim)).trans (by rw [blockUpdate_self])
  linarith

/-- Exact SQLite benchmark dataset edge and mean fan-out constants
(`appendices/sqlite-feedback.tex`, lines 14–29). -/
theorem sqlite_dataset_constants :
    (2 * 2048 * 400 + 2 * 2048 : ℕ) = 1642496 ∧ (3 * 1642496 : ℕ) = 4927488 ∧
      (1642496 : ℝ) / 4096 = 401 ∧ ((2 * 400 + 2 * 1 : ℝ) / 2) = 401 := by norm_num

end SQLiteSurrogate

end Papers.arxiv_2610_28286

end
