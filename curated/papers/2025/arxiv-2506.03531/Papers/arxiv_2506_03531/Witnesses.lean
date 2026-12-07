module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Lorenz T. Biegler, Ignacio
   E. Grossmann, Carl D. Laird, Mateo Dulce Rubio, "Conformal Mixed-Integer Constraint Learning
   with Feasibility Guarantees", arXiv:2506.03531 (v1), https://arxiv.org/abs/2506.03531.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03531.Basic
public import Papers.arxiv_2506_03531.ConformalReformulations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witness and Errata Counterexamples (`arXiv:2506.03531v1`)

Concrete finite-probability constructions certifying joint non-vacuity of the main ground-truth
feasibility theorems and machine-checked counterexamples for the statement discrepancies documented
in `README.md#formalization-notes` for Ovalle, Biegler, Grossmann, Laird, and Dulce Rubio
(`arXiv:2506.03531v1`),
verified under standard Lean axioms.

## Main declarations (`Papers.arxiv_2506_03531.*`)

- `JointΩ`, `jointMeasure`, `joint_witness_thm_feas_c_micl`: 3-draw i.i.d. regression model on
  4 support points `{(0, 30), (0, 40), (1, 60), (1, 80)}` with `Yset = [50, ∞)` and `α = 1 / 2`,
  jointly inhabiting `IsConditionalExpectationMap`, `lemma_gtf_coverage`,
  `CondIndepFeasAndCoverage`, `thm_feas_c_micl_outcome`, and `thm_feas_c_micl_of_trueMapCoverage`
  with `P(F) = 3 / 8` and distinct Mondrian strata (`q⁻ = 5`, `q⁺ = 10`).
- `counterexample_classification_mip_empty_set`: empty conformal prediction set `C(x) = ∅ ⊆ KDes`
  on which `SatisfiesClassConformalBigM` is unsatisfiable for every binary assignment `w`.
- `CounterΩ`, `counterMeasure`, `counterexample_thm_feas_c_micl_noisy`: 13-element exchangeable
  permutation model on which `IsConditionalExpectationMap`, `lemma_gtf_coverage`, and
  `CondIndepFeasAndCoverageStrict` (for both outcome and true-map coverage, with strictly positive
  slice probabilities) hold simultaneously while
  `(P[|F]).real {h(X_{N+1}) ∈ Yset} = 1 / 3 < 4 / 11`.

## Source correspondence (`arXiv:2506.03531v1`)

- `preliminaries.tex:4`, `preliminaries.tex:73-79`,
  `methods.tex:36-55`, and
  `app_proofs.tex:38-67`: `joint_witness_thm_feas_c_micl`, `counterexample_thm_feas_c_micl_noisy`.
- `app_conformal_ref.tex:48-59`: `counterexample_classification_mip_empty_set`.

## Formalization Notes

Provides the machine-checked counterexamples `counterexample_thm_feas_c_micl_noisy` and
`counterexample_classification_mip_empty_set` referenced in `README.md#formalization-notes` Items 1
and 2.
-/

@[expose] public section

namespace Papers.arxiv_2506_03531

open MeasureTheory ProbabilityTheory Set Statistics Optimization
open scoped ENNReal ProbabilityTheory

/-! ### 1. Intended-Domain Joint Non-Vacuity Witness for `thm_feas_c_micl_*` -/

section NonVacuityWitness

/-- Sample space of 3 i.i.d. draws from 4 regression `(X, Y)` support points. -/
abbrev JointΩ := Fin 3 → Fin 4

/-- Uniform probability measure over `JointΩ`. -/
noncomputable def jointMeasure : Measure JointΩ :=
  ((64 : ENNReal)⁻¹) • Measure.count

/-- `jointMeasure` is a probability measure. -/
lemma isProbabilityMeasure_jointMeasure : IsProbabilityMeasure jointMeasure := by
  refine ⟨?_⟩
  rw [jointMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Four support points `(0, 30), (0, 40), (1, 60), (1, 80)` in `ℝ × ℝ`. -/
noncomputable def jointSamplePt : Fin 4 → ℝ × ℝ
  | 0 => (0, 30)
  | 1 => (0, 40)
  | 2 => (1, 60)
  | 3 => (1, 80)

/-- Observed feature sequence `(X_0, X_1, X_2)`. -/
noncomputable def jointXObs (j : Fin 3) (ω : JointΩ) : ℝ := (jointSamplePt (ω j)).1

/-- Observed outcome sequence `(Y_0, Y_1, Y_2)`. -/
noncomputable def jointYObs (j : Fin 3) (ω : JointΩ) : ℝ := (jointSamplePt (ω j)).2

/-- Learned regression predictor `hHat(x) = 35 + 35 x`. -/
noncomputable def jointHHat (x : ℝ) : ℝ := 35 + 35 * x

/-- True conditional expectation map `h(0) = 35, h(1) = 70`. -/
noncomputable def jointHTrue (x : ℝ) : ℝ := if x = 0 then 35 else 70

/-- Nonconformity residual score `|y - hHat(x)|`. -/
noncomputable def jointScore (x y : ℝ) : ℝ := |y - jointHHat x|

/-- Target feasible outcome region `[50, ∞)`. -/
def jointYset : Set ℝ := Set.Ici 50

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma measurable_joint_of_finite {β : Type*} [MeasurableSpace β] (f : JointΩ → β) :
    Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

private lemma jointMeasure_real_singleton (ω : JointΩ) :
    jointMeasure.real {ω} = (64 : ℝ)⁻¹ := by
  rw [Measure.real_def, jointMeasure, smul_apply, smul_eq_mul, Measure.count_singleton]
  norm_num

private lemma joint_exchangeable :
    ProbabilityTheory.IsExchangeable (fun ω j ↦ (jointXObs j ω, jointYObs j ω)) jointMeasure := by
  let _ := isProbabilityMeasure_jointMeasure
  intro σ
  let e : JointΩ ≃ JointΩ := Equiv.arrowCongr σ.symm (Equiv.refl (Fin 4))
  have he_fun : ((fun ω j ↦ ω (σ j)) : JointΩ → JointΩ) = e := rfl
  have he_map : jointMeasure.map (fun ω j ↦ ω (σ j)) = jointMeasure := by
    rw [he_fun]
    ext s hs
    have hpre_meas : MeasurableSet ((e : JointΩ → JointΩ) ⁻¹' s) :=
      (measurable_joint_of_finite (e : JointΩ → JointΩ)) hs
    rw [Measure.map_apply (measurable_joint_of_finite (e : JointΩ → JointΩ)) hs, jointMeasure,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.count_apply hpre_meas, Measure.count_apply hs,
      ← e.injective.encard_image, Set.image_preimage_eq s e.surjective]
  let Φ : JointΩ → (Fin 3 → ℝ × ℝ) := fun z j ↦ (jointXObs j z, jointYObs j z)
  have hL : (fun ω j ↦ (jointXObs (σ j) ω, jointYObs (σ j) ω)) = Φ ∘ (fun ω j ↦ ω (σ j)) := rfl
  have hR : (fun ω j ↦ (jointXObs j ω, jointYObs j ω)) = Φ := rfl
  rw [hL, hR, ← Measure.map_map (measurable_joint_of_finite Φ)
    (measurable_joint_of_finite (fun ω j ↦ ω (σ j))), he_map]

private lemma joint_sum_equiv (f : JointΩ → ℝ) :
    ∑ ω : JointΩ, f ω = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f ![a, b, c] := by
  let e : (Fin 4 × Fin 4 × Fin 4) ≃ JointΩ :=
    ⟨fun t ↦ ![t.1, t.2.1, t.2.2], fun ω ↦ (ω 0, ω 1, ω 2),
      fun ⟨_, _, _⟩ ↦ rfl, fun ω ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private lemma joint_setIntegral_eq (S : Set JointΩ) [DecidablePred (· ∈ S)] (f : JointΩ → ℝ) :
    ∫ ω in S, f ω ∂jointMeasure =
      ∑ ω : JointΩ, if ω ∈ S then (64 : ℝ)⁻¹ * f ω else 0 := by
  let _ := isProbabilityMeasure_jointMeasure
  rw [← integral_indicator S.toFinite.measurableSet, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, jointMeasure_real_singleton]
  by_cases hω : ω ∈ S
  · simp [Set.indicator_of_mem, hω]
  · simp [Set.indicator_of_notMem, hω]

private lemma joint_prob_eq_card_div (S : Set JointΩ) [DecidablePred (· ∈ S)] :
    jointMeasure S = ((Finset.univ.filter (· ∈ S)).card : ENNReal) / 64 := by
  have hST : S = ((Finset.univ.filter (· ∈ S) : Finset JointΩ) : Set JointΩ) := by
    ext ω; simp
  rw [jointMeasure, smul_apply, smul_eq_mul, Measure.count_apply S.toFinite.measurableSet]
  conv_lhs => rw [hST]
  rw [Set.encard_coe_eq_coe_finsetCard]
  simp only [ENat.toENNReal_coe, div_eq_mul_inv, mul_comm]

private lemma joint_vec_last_eval (a b c : Fin 4) :
    jointXObs (Fin.last 2) ![a, b, c] = (jointSamplePt c).1 ∧
      jointYObs (Fin.last 2) ![a, b, c] = (jointSamplePt c).2 :=
  ⟨rfl, rfl⟩

private lemma joint_condExp :
    IsConditionalExpectationMap jointMeasure (jointXObs (Fin.last 2)) (jointYObs (Fin.last 2))
      jointHTrue := by
  let _ := isProbabilityMeasure_jointMeasure
  classical
  have hmeas : Measurable jointHTrue :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  refine ⟨measurable_joint_of_finite _, hmeas, Integrable.of_finite, Integrable.of_finite,
    fun A _ ↦ ?_⟩
  rw [joint_setIntegral_eq, joint_setIntegral_eq, joint_sum_equiv, joint_sum_equiv]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Fin.sum_univ_four, Set.mem_preimage, (joint_vec_last_eval a b _).1,
    (joint_vec_last_eval a b _).2, jointSamplePt, jointHTrue]
  by_cases h0 : (0 : ℝ) ∈ A <;> by_cases h1 : (1 : ℝ) ∈ A <;>
    simp [h0, h1] <;> norm_num

private lemma joint_groupClassifier_neg_iff {y : ℝ} (hy : y < 50) (x : ℝ)
    (XCalib : Fin 2 → ℝ) (YCalib : Fin 2 → ℝ) :
    mondrianGroupIndices (gtfGroupClassifier jointYset) XCalib YCalib x y =
      Finset.univ.filter fun i : Fin 2 ↦ YCalib i < 50 := by
  ext i
  rw [mem_mondrianGroupIndices_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, gtfGroupClassifier_eq_iff]
  have hy_not : y ∉ jointYset := by
    simp only [jointYset, Set.mem_Ici, not_le]
    exact hy
  constructor
  · intro h
    have hi_not : YCalib i ∉ jointYset := fun hm ↦ hy_not (h.mp hm)
    simp only [jointYset, Set.mem_Ici, not_le] at hi_not
    exact hi_not
  · intro h
    have hi_not : YCalib i ∉ jointYset := by
      simp only [jointYset, Set.mem_Ici, not_le]
      exact h
    exact ⟨fun hm ↦ absurd hm hi_not, fun hm ↦ absurd hm hy_not⟩

private lemma joint_gtfMondrianSet_subset_iff (ω : JointΩ) :
    gtfMondrianSet Set.univ jointYset jointScore (fun i ↦ jointXObs i.castSucc ω)
        (fun i ↦ jointYObs i.castSucc ω) (1 / 2) (jointXObs (Fin.last 2) ω) ⊆ jointYset ↔
      (ω 0 ∈ ({0, 1} : Finset (Fin 4)) ∨ ω 1 ∈ ({0, 1} : Finset (Fin 4))) ∧
        ω 2 ∈ ({2, 3} : Finset (Fin 4)) := by
  let XCalib := fun i : Fin 2 ↦ jointXObs i.castSucc ω
  let YCalib := fun i : Fin 2 ↦ jointYObs i.castSucc ω
  let x := jointXObs (Fin.last 2) ω
  have hYlt (i : Fin 2) : YCalib i < 50 ↔ ω i.castSucc ∈ ({0, 1} : Finset (Fin 4)) := by
    rcases fin4_cases (ω i.castSucc) with h | h | h | h <;>
      simp [YCalib, jointYObs, h, jointSamplePt] <;> norm_num
  have hscore_neg {i : Fin 2} (hi : ω i.castSucc ∈ ({0, 1} : Finset (Fin 4))) :
      jointScore (XCalib i) (YCalib i) = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h <;>
      simp [XCalib, YCalib, jointXObs, jointYObs, jointScore, jointHHat, h, jointSamplePt] <;>
      norm_num
  constructor
  · intro hsub
    have hnonempty_neg : ω 0 ∈ ({0, 1} : Finset (Fin 4)) ∨ ω 1 ∈ ({0, 1} : Finset (Fin 4)) := by
      by_contra hnone
      push Not at hnone
      have hemp : mondrianGroupIndices (gtfGroupClassifier jointYset) XCalib YCalib x 0 = ∅ := by
        rw [joint_groupClassifier_neg_iff (by norm_num)]
        refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        fin_cases i
        · exact hnone.1 ((hYlt 0).mp hi.2)
        · exact hnone.2 ((hYlt 1).mp hi.2)
      have h0mem :
          (0 : ℝ) ∈ gtfMondrianSet Set.univ jointYset jointScore XCalib YCalib (1 / 2) x := by
        refine ⟨Set.mem_univ _, ?_⟩
        change ((jointScore x 0 : ℝ) : EReal) ≤
          finsetConformalQuantile (mondrianGroupIndices (gtfGroupClassifier jointYset)
            XCalib YCalib x 0) (fun i ↦ jointScore (XCalib i) (YCalib i)) (1 - 1 / 2)
        rw [hemp, finsetConformalQuantile_empty _ (by norm_num)]
        exact le_top
      have h0in := hsub h0mem
      simp [jointYset] at h0in
      norm_num at h0in
    refine ⟨hnonempty_neg, ?_⟩
    by_contra hx2
    have hω2 : ω 2 = 0 ∨ ω 2 = 1 := by
      rcases fin4_cases (ω 2) with h | h | h | h <;> simp_all
    have hx0 : x = 0 := by
      rcases hω2 with h | h <;> simp [x, jointXObs, Fin.last, h, jointSamplePt]
    let I := mondrianGroupIndices (gtfGroupClassifier jointYset) XCalib YCalib x 35
    have hIne : I.Nonempty := by
      rcases hnonempty_neg with h0 | h1
      · refine ⟨0, ?_⟩
        rw [show I = Finset.univ.filter fun i : Fin 2 ↦ YCalib i < 50 from
          joint_groupClassifier_neg_iff (by norm_num) x XCalib YCalib, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hYlt 0).mpr h0⟩
      · refine ⟨1, ?_⟩
        rw [show I = Finset.univ.filter fun i : Fin 2 ↦ YCalib i < 50 from
          joint_groupClassifier_neg_iff (by norm_num) x XCalib YCalib, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hYlt 1).mpr h1⟩
    have hq0 : ((0 : ℝ) : EReal) ≤
        finsetConformalQuantile I (fun i ↦ jointScore (XCalib i) (YCalib i)) (1 - 1 / 2) := by
      rw [coe_le_finsetConformalQuantile_iff I (fun i ↦ jointScore (XCalib i) (YCalib i))
        (by norm_num)]
      intro J _ hJ
      have hJpos : (0 : ℝ) < (J.card : ℝ) := lt_of_lt_of_le (by positivity) hJ
      obtain ⟨i, hiJ⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hJpos)
      exact ⟨i, hiJ, abs_nonneg _⟩
    have h35mem :
        (35 : ℝ) ∈ gtfMondrianSet Set.univ jointYset jointScore XCalib YCalib (1 / 2) x := by
      refine ⟨Set.mem_univ _, ?_⟩
      change ((jointScore x 35 : ℝ) : EReal) ≤
        finsetConformalQuantile I (fun i ↦ jointScore (XCalib i) (YCalib i)) (1 - 1 / 2)
      have hs0 : jointScore x 35 = 0 := by simp [jointScore, jointHHat, hx0]
      rwa [hs0]
    have h35in := hsub h35mem
    simp [jointYset] at h35in
    norm_num at h35in
  · rintro ⟨hnonempty_neg, hω2⟩ y hy
    by_contra hy_not
    have hylt : y < 50 := not_le.mp hy_not
    have hx1 : x = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hω2
      rcases hω2 with h | h <;> simp [x, jointXObs, Fin.last, h, jointSamplePt]
    let I := mondrianGroupIndices (gtfGroupClassifier jointYset) XCalib YCalib x y
    have hIne : I.Nonempty := by
      rcases hnonempty_neg with h0 | h1
      · refine ⟨0, ?_⟩
        rw [show I = Finset.univ.filter fun i : Fin 2 ↦ YCalib i < 50 from
          joint_groupClassifier_neg_iff hylt x XCalib YCalib, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hYlt 0).mpr h0⟩
      · refine ⟨1, ?_⟩
        rw [show I = Finset.univ.filter fun i : Fin 2 ↦ YCalib i < 50 from
          joint_groupClassifier_neg_iff hylt x XCalib YCalib, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hYlt 1).mpr h1⟩
    have hq_le : finsetConformalQuantile I
        (fun i ↦ jointScore (XCalib i) (YCalib i)) (1 - 1 / 2) ≤ ((5 : ℝ) : EReal) := by
      rw [finsetConformalQuantile_le_iff I (fun i ↦ jointScore (XCalib i) (YCalib i))
        (by norm_num) 5]
      have hall : I.filter (fun i ↦ jointScore (XCalib i) (YCalib i) ≤ 5) = I := by
        rw [Finset.filter_eq_self]
        intro i hi
        have hi01 : ω i.castSucc ∈ ({0, 1} : Finset (Fin 4)) := by
          have hmem : i ∈ Finset.univ.filter fun j : Fin 2 ↦ YCalib j < 50 :=
            (joint_groupClassifier_neg_iff hylt x XCalib YCalib) ▸ hi
          exact (hYlt i).mp (Finset.mem_filter.mp hmem).2
        rw [hscore_neg hi01]
      rw [hall]
      have hcard1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hIne.card_pos
      linarith
    have hscore_le : ((jointScore x y : ℝ) : EReal) ≤ ((5 : ℝ) : EReal) :=
      ((mem_gtfMondrianSet_iff.mp hy).2).trans hq_le
    have hscore_real : jointScore x y ≤ 5 := EReal.coe_le_coe_iff.mp hscore_le
    simp only [jointScore, jointHHat, hx1] at hscore_real
    linarith [abs_le.mp hscore_real]

private lemma joint_cov_on_B (ω : JointΩ)
    (hω2 : ω 2 ∈ ({2, 3} : Finset (Fin 4))) :
    jointYObs (Fin.last 2) ω ∈ gtfMondrianSet Set.univ jointYset jointScore
      (fun i ↦ jointXObs i.castSucc ω) (fun i ↦ jointYObs i.castSucc ω) (1 / 2)
      (jointXObs (Fin.last 2) ω) := by
  let XCalib := fun i : Fin 2 ↦ jointXObs i.castSucc ω
  let YCalib := fun i : Fin 2 ↦ jointYObs i.castSucc ω
  let x := jointXObs (Fin.last 2) ω
  let y := jointYObs (Fin.last 2) ω
  refine ⟨Set.mem_univ _, ?_⟩
  have hxy : jointScore x y = 10 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hω2
    rcases hω2 with h | h <;>
      simp [x, y, jointXObs, jointYObs, Fin.last, jointScore, jointHHat, h, jointSamplePt] <;>
      norm_num
  have hyin : y ∈ jointYset := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hω2
    rcases hω2 with h | h <;> simp [y, jointYObs, Fin.last, h, jointSamplePt, jointYset] <;>
      norm_num
  let I := mondrianGroupIndices (gtfGroupClassifier jointYset) XCalib YCalib x y
  by_cases hemp : I = ∅
  · change ((jointScore x y : ℝ) : EReal) ≤
      finsetConformalQuantile I (fun i ↦ jointScore (XCalib i) (YCalib i)) (1 - 1 / 2)
    rw [hemp, finsetConformalQuantile_empty _ (by norm_num)]
    exact le_top
  · change ((jointScore x y : ℝ) : EReal) ≤
      finsetConformalQuantile I (fun i ↦ jointScore (XCalib i) (YCalib i)) (1 - 1 / 2)
    rw [hxy, coe_le_finsetConformalQuantile_iff I (fun i ↦ jointScore (XCalib i) (YCalib i))
      (by norm_num)]
    intro J hJI hJcard
    have hJpos : (0 : ℝ) < (J.card : ℝ) := lt_of_lt_of_le (by positivity) hJcard
    obtain ⟨i, hiJ⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hJpos)
    have hiI : i ∈ I := hJI hiJ
    have hiY : YCalib i ∈ jointYset := by
      simp only [I, mem_mondrianGroupIndices_iff, gtfGroupClassifier_eq_iff] at hiI
      exact hiI.mpr hyin
    have hi23 : ω i.castSucc ∈ ({2, 3} : Finset (Fin 4)) := by
      rcases fin4_cases (ω i.castSucc) with h | h | h | h
      · simp [YCalib, jointYObs, h, jointSamplePt, jointYset] at hiY; norm_num at hiY
      · simp [YCalib, jointYObs, h, jointSamplePt, jointYset] at hiY; norm_num at hiY
      · simp [h]
      · simp [h]
    refine ⟨i, hiJ, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi23
    rcases hi23 with h | h <;>
      simp [XCalib, YCalib, jointXObs, jointYObs, jointScore, jointHHat, h, jointSamplePt] <;>
      norm_num

/-- **Intended-Domain Joint Non-Vacuity Witness** for `thm_feas_c_micl_outcome` and
`thm_feas_c_micl_of_trueMapCoverage`: all hypotheses and conclusions hold jointly on a
non-degenerate `n = 2` regression instance with `P(F) = 3 / 8 ∈ (0, 1)`, `P(B) = 1 / 2`,
`P(Bᶜ) = 1 / 2`, and distinct Mondrian strata (`q⁻ = 5`, `q⁺ = 10`). -/
theorem joint_witness_thm_feas_c_micl :
    let _ := isProbabilityMeasure_jointMeasure
    let YDom : Set ℝ := Set.univ
    let g : ℝ → Unit → Unit → ℝ := fun _ _ _ ↦ 0
    let F : Set JointΩ := {ω | (jointXObs (Fin.last 2) ω, ()) ∈
      cmiclFeasibleSet Set.univ jointYset g (fun x ↦ gtfMondrianSet YDom jointYset jointScore
        (fun i ↦ jointXObs i.castSucc ω) (fun i ↦ jointYObs i.castSucc ω) (1 / 2) x)}
    let B : Set JointΩ := {ω | jointYObs (Fin.last 2) ω ∈ jointYset}
    let Bh : Set JointΩ := {ω | jointHTrue (jointXObs (Fin.last 2) ω) ∈ jointYset}
    let Cov : Set JointΩ := {ω | jointYObs (Fin.last 2) ω ∈ gtfMondrianSet YDom jointYset
      jointScore (fun i ↦ jointXObs i.castSucc ω) (fun i ↦ jointYObs i.castSucc ω) (1 / 2)
      (jointXObs (Fin.last 2) ω)}
    IsConditionalExpectationMap jointMeasure (jointXObs (Fin.last 2)) (jointYObs (Fin.last 2))
        jointHTrue ∧
      jointMeasure F = 3 / 8 ∧
      jointMeasure B = 1 / 2 ∧
      jointMeasure (Bᶜ) = 1 / 2 ∧
      CondIndepFeasAndCoverage jointMeasure F Cov B ∧
      1 - (1 / 2 : ℝ) ≤ (jointMeasure[|F]).real B ∧
      1 - (1 / 2 : ℝ) ≤ (jointMeasure[|F]).real Bh := by
  let _ := isProbabilityMeasure_jointMeasure
  classical
  dsimp only
  let F : Set JointΩ := {ω | (jointXObs (Fin.last 2) ω, ()) ∈
    cmiclFeasibleSet Set.univ jointYset (fun _ _ (_ : Unit) ↦ (0 : ℝ)) (fun x ↦
      gtfMondrianSet Set.univ jointYset jointScore
        (fun i ↦ jointXObs i.castSucc ω) (fun i ↦ jointYObs i.castSucc ω) (1 / 2) x)}
  let B : Set JointΩ := {ω | jointYObs (Fin.last 2) ω ∈ jointYset}
  let Bh : Set JointΩ := {ω | jointHTrue (jointXObs (Fin.last 2) ω) ∈ jointYset}
  let Cov : Set JointΩ := {ω | jointYObs (Fin.last 2) ω ∈ gtfMondrianSet Set.univ jointYset
    jointScore (fun i ↦ jointXObs i.castSucc ω) (fun i ↦ jointYObs i.castSucc ω) (1 / 2)
    (jointXObs (Fin.last 2) ω)}
  have hF_eq : F = {ω : JointΩ |
      (ω 0 ∈ ({0, 1} : Finset (Fin 4)) ∨ ω 1 ∈ ({0, 1} : Finset (Fin 4))) ∧
        ω 2 ∈ ({2, 3} : Finset (Fin 4))} := by
    ext ω
    simp only [F, Set.mem_ofPred_eq, mem_cmiclFeasibleSet_iff, Set.mem_univ, true_and]
    exact ⟨fun ⟨_, hsub⟩ ↦ (joint_gtfMondrianSet_subset_iff ω).mp hsub,
      fun h ↦ ⟨fun _ ↦ le_rfl, (joint_gtfMondrianSet_subset_iff ω).mpr h⟩⟩
  have hB_eq : B = {ω : JointΩ | ω 2 ∈ ({2, 3} : Finset (Fin 4))} := by
    ext ω
    rcases fin4_cases (ω 2) with h | h | h | h <;>
      simp [B, jointYObs, Fin.last, jointYset, h, jointSamplePt] <;> norm_num
  have hBh_eq : Bh = B := by
    ext ω
    rcases fin4_cases (ω 2) with h | h | h | h <;>
      simp [Bh, hB_eq, jointXObs, Fin.last, jointHTrue, jointYset, h, jointSamplePt] <;> norm_num
  have hBc_eq : Bᶜ = {ω : JointΩ | ω 2 ∈ ({0, 1} : Finset (Fin 4))} := by
    ext ω
    rcases fin4_cases (ω 2) with h | h | h | h <;> simp [hB_eq, h]
  have hPF : jointMeasure F = 3 / 8 := by
    rw [hF_eq, joint_prob_eq_card_div]
    have hcard : (Finset.univ.filter fun ω : JointΩ ↦
        (ω 0 ∈ ({0, 1} : Finset (Fin 4)) ∨ ω 1 ∈ ({0, 1} : Finset (Fin 4))) ∧
          ω 2 ∈ ({2, 3} : Finset (Fin 4))).card = 24 := by
      decide
    have hcast : ((Finset.univ.filter (· ∈ {ω : JointΩ |
        (ω 0 ∈ ({0, 1} : Finset (Fin 4)) ∨ ω 1 ∈ ({0, 1} : Finset (Fin 4))) ∧
          ω 2 ∈ ({2, 3} : Finset (Fin 4))})).card : ENNReal) = 24 := by
      exact_mod_cast hcard
    rw [hcast, show (24 : ENNReal) = 3 * 8 by norm_num, show (64 : ENNReal) = 8 * 8 by norm_num,
      ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  have hPB : jointMeasure B = 1 / 2 := by
    rw [hB_eq, joint_prob_eq_card_div]
    have hcard : (Finset.univ.filter fun ω : JointΩ ↦
        ω 2 ∈ ({2, 3} : Finset (Fin 4))).card = 32 := by
      decide
    have hcast : ((Finset.univ.filter (· ∈ {ω : JointΩ |
        ω 2 ∈ ({2, 3} : Finset (Fin 4))})).card : ENNReal) = 32 := by
      exact_mod_cast hcard
    rw [hcast, show (32 : ENNReal) = 1 * 32 by norm_num, show (64 : ENNReal) = 2 * 32 by norm_num,
      ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  have hPBc : jointMeasure (Bᶜ) = 1 / 2 := by
    rw [hBc_eq, joint_prob_eq_card_div]
    have hcard : (Finset.univ.filter fun ω : JointΩ ↦
        ω 2 ∈ ({0, 1} : Finset (Fin 4))).card = 32 := by
      decide
    have hcast : ((Finset.univ.filter (· ∈ {ω : JointΩ |
        ω 2 ∈ ({0, 1} : Finset (Fin 4))})).card : ENNReal) = 32 := by
      exact_mod_cast hcard
    rw [hcast, show (32 : ENNReal) = 1 * 32 by norm_num, show (64 : ENNReal) = 2 * 32 by norm_num,
      ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  have hF_sub_B : F ⊆ B := by
    rw [hF_eq, hB_eq]
    exact fun _ h ↦ h.2
  have hB_sub_Cov : B ⊆ Cov := by
    rw [hB_eq]
    exact fun ω hω ↦ joint_cov_on_B ω hω
  have hFB_eq : F ∩ B = F := Set.inter_eq_left.mpr hF_sub_B
  have hFBc_eq : F ∩ Bᶜ = ∅ := Set.disjoint_iff_inter_eq_empty.mp
    (Set.disjoint_left.mpr fun _ hF hBc ↦ hBc (hF_sub_B hF))
  have hCI : CondIndepFeasAndCoverage jointMeasure F Cov B := by
    refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd (by rw [hFBc_eq, measure_empty]) h0⟩
    rw [hFB_eq, cond_apply F.toFinite.measurableSet, cond_apply B.toFinite.measurableSet,
      Set.inter_eq_left.mpr (hF_sub_B.trans hB_sub_Cov), Set.inter_eq_left.mpr hB_sub_Cov]
    have hF0 : jointMeasure F ≠ 0 := by rw [hPF]; norm_num
    have hB0 : jointMeasure B ≠ 0 := by rw [hPB]; norm_num
    rw [ENNReal.inv_mul_cancel hF0 (measure_ne_top _ _),
      ENNReal.inv_mul_cancel hB0 (measure_ne_top _ _)]
  have hscore_meas : Measurable (Function.uncurry jointScore) :=
    (continuous_abs.comp (continuous_snd.sub
      (continuous_const.add (continuous_const.mul continuous_fst)))).measurable
  have hOutPos : jointMeasure {ω | jointYObs (Fin.last 2) ω ∉ jointYset} ≠ 0 := by
    change jointMeasure (Bᶜ) ≠ 0
    rw [hPBc]; norm_num
  have hThm := thm_feas_c_micl_outcome jointMeasure Set.univ Set.univ jointYset
    (measurableSet_Ici : MeasurableSet jointYset) (fun _ _ (_ : Unit) ↦ (0 : ℝ)) hscore_meas
    jointXObs jointYObs (fun _ ↦ ()) (fun _ ↦ measurable_joint_of_finite _) joint_exchangeable
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (by rw [hPB]; norm_num) hOutPos
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    F.toFinite.measurableSet (by rw [hPF]; norm_num) hCI
  have hBh_thm : 1 - (1 / 2 : ℝ) ≤ (jointMeasure[|F]).real Bh := by
    rw [hBh_eq]
    exact hThm
  exact ⟨joint_condExp, hPF, hPB, hPBc, hCI, hThm, hBh_thm⟩

end NonVacuityWitness

/-! ### 2. Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Empty conformal prediction set counterexample for the 4-constraint classification Big-$M$ MIP:
when `-hHat x k > q` for every class `k`, `classificationConformalSetReal hHat q x = ∅` is a
subset of `KDes`, yet `SatisfiesClassConformalBigM` is unsatisfiable due to
`1 ≤ ∑ k ∈ KDes, w k`. -/
theorem counterexample_classification_mip_empty_set :
    let KDes : Finset Bool := {true}
    let KUnd : Finset Bool := {false}
    let hHat : Unit → Bool → ℝ := fun _ _ ↦ -1
    let q : ℝ := 0
    let M : ℝ := 4
    let eps : ℝ := 1 / 2
    Disjoint KDes KUnd ∧ KDes ∪ KUnd = Finset.univ ∧
      classificationConformalSetReal hHat q () ⊆ (KDes : Set Bool) ∧
      ∀ w : Bool → ℝ, ¬ SatisfiesClassConformalBigM hHat KDes KUnd q M eps () w := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro k hk
    rw [mem_classificationConformalSetReal_iff] at hk
    norm_num at hk
  · refine not_satisfiesClassConformalBigM_of_empty (by norm_num) ?_
    ext k
    simp only [mem_classificationConformalSetReal_iff, Set.mem_empty_iff_false, iff_false, not_le]
    norm_num

/-- Finite permutation space `Equiv.Perm (Fin 13)` modeling a 13-point exchangeable sample drawn
without replacement from the multiset in `counterBag`. -/
abbrev CounterΩ := Equiv.Perm (Fin 13)

/-- Discrete measurable space on the finite permutation space `CounterΩ`. -/
local instance instCounterΩMeas : MeasurableSpace CounterΩ := ⊤

/-- Uniform probability measure over `CounterΩ`. -/
noncomputable def counterMeasure : Measure CounterΩ :=
  ((Nat.factorial 13 : ENNReal)⁻¹) • Measure.count

/-- `counterMeasure` is a probability measure. -/
lemma isProbabilityMeasure_counterMeasure : IsProbabilityMeasure counterMeasure := by
  refine ⟨?_⟩
  rw [counterMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 13))
    (ENNReal.natCast_ne_top _)

/-- 13-point `(X, Y)` multiset for the noisy-label counterexample:
- `0 ↦ (0, 0)`, `1 ↦ (0, 4)`, `2 ↦ (2, 0)`,
- `3..7 ↦ (1, 2)` (5 points), `8..12 ↦ (1, 4)` (5 points). -/
noncomputable def counterBag : Fin 13 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (0, 4)
  | 2 => (2, 0)
  | 3 => (1, 2)
  | 4 => (1, 2)
  | 5 => (1, 2)
  | 6 => (1, 2)
  | 7 => (1, 2)
  | 8 => (1, 4)
  | 9 => (1, 4)
  | 10 => (1, 4)
  | 11 => (1, 4)
  | 12 => (1, 4)

/-- Feature sequence `X_0, ..., X_{12}` under uniform random permutation. -/
noncomputable def counterXObs (j : Fin 13) (σ : CounterΩ) : ℝ := (counterBag (σ j)).1

/-- Outcome sequence `Y_0, ..., Y_{12}` under uniform random permutation. -/
noncomputable def counterYObs (j : Fin 13) (σ : CounterΩ) : ℝ := (counterBag (σ j)).2

/-- Learned regression predictor `hHat(0) = 0`, `hHat(1) = 2`, `hHat(2) = 0`. -/
noncomputable def counterHHat (x : ℝ) : ℝ := if x = 1 then 2 else 0

/-- Exact conditional expectation `h(x) = E[Y | X = x]`: `h(0) = 2`, `h(1) = 3`, `h(2) = 0`. -/
noncomputable def counterHTrue (x : ℝ) : ℝ := if x = 0 then 2 else if x = 1 then 3 else 0

/-- Residual score `|y - hHat(x)|`. -/
noncomputable def counterScore (x y : ℝ) : ℝ := |y - counterHHat x|

/-- Target feasible outcome interval `[-1, 1]`. -/
def counterYset : Set ℝ := Set.Icc (-1) 1

private lemma fin13_cases (k : Fin 13) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by
  fin_cases k <;> simp

private lemma measurable_counter_of_finite {β : Type*} [MeasurableSpace β] (f : CounterΩ → β) :
    Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

private lemma counter_exchangeable :
    ProbabilityTheory.IsExchangeable (fun σ j ↦ (counterXObs j σ, counterYObs j σ))
      counterMeasure := by
  let _ := isProbabilityMeasure_counterMeasure
  intro τ
  let e : CounterΩ ≃ CounterΩ := Equiv.mulRight τ
  have he_map : counterMeasure.map (e : CounterΩ → CounterΩ) = counterMeasure := by
    ext s hs
    have hpre_meas : MeasurableSet ((e : CounterΩ → CounterΩ) ⁻¹' s) :=
      (measurable_counter_of_finite (e : CounterΩ → CounterΩ)) hs
    rw [Measure.map_apply (measurable_counter_of_finite (e : CounterΩ → CounterΩ)) hs,
      counterMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.count_apply hpre_meas, Measure.count_apply hs,
      ← e.injective.encard_image, Set.image_preimage_eq s e.surjective]
  let Φ : CounterΩ → (Fin 13 → ℝ × ℝ) := fun σ j ↦ counterBag (σ j)
  have hL : (fun σ j ↦ (counterXObs (τ j) σ, counterYObs (τ j) σ)) =
      Φ ∘ (e : CounterΩ → CounterΩ) := rfl
  have hR : (fun σ j ↦ (counterXObs j σ, counterYObs j σ)) = Φ := rfl
  rw [hL, hR, ← Measure.map_map (measurable_counter_of_finite Φ)
    (measurable_counter_of_finite (e : CounterΩ → CounterΩ)), he_map]

private lemma card_perm_last_eq (a b : Fin 13) :
    (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a).card =
      (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = b).card := by
  refine Finset.card_bij (fun σ _ ↦ Equiv.swap a b * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.coe_mul, Function.comp_apply, hσ, Equiv.swap_apply_left]
  · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨Equiv.swap a b * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hσ, Equiv.swap_apply_right]
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

private lemma card_perm_last_eq_factorial (a : Fin 13) :
    (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a).card = Nat.factorial 12 := by
  have hsum : (∑ b : Fin 13,
      (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = b).card) =
      (Finset.univ : Finset CounterΩ).card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun σ : CounterΩ ↦ σ (Fin.last 12))
      (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  have hconst : (∑ _ : Fin 13, (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a).card) =
      13 * (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a).card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfact13 : Nat.factorial 13 = 13 * Nat.factorial 12 := by
    rw [show (13 : ℕ) = 12 + 1 from rfl, Nat.factorial_succ]
  have hmul : 13 * (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a).card =
      13 * Nat.factorial 12 := by
    calc 13 * (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a).card
        = ∑ _ : Fin 13, (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a).card :=
          hconst.symm
      _ = ∑ b : Fin 13, (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = b).card :=
          Finset.sum_congr rfl fun b _ ↦ card_perm_last_eq a b
      _ = Nat.factorial 13 := hsum
      _ = 13 * Nat.factorial 12 := hfact13
  exact Nat.mul_left_cancel (by omega) hmul

private lemma counterMeasure_last_mem (S : Finset (Fin 13)) :
    counterMeasure {σ : CounterΩ | σ (Fin.last 12) ∈ S} = (S.card : ENNReal) / 13 := by
  have hfilter : (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) ∈ S) =
      S.biUnion fun a ↦ Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a := by
    ext σ; simp
  have hdisj : (S : Set (Fin 13)).PairwiseDisjoint
      (fun a ↦ Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) = a) :=
    fun a₁ _ a₂ _ hne ↦ Finset.disjoint_filter.mpr fun σ _ h1 h2 ↦ hne (h1 ▸ h2)
  have hcard : (Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) ∈ S).card =
      S.card * Nat.factorial 12 := by
    rw [hfilter, Finset.card_biUnion hdisj]
    simp only [card_perm_last_eq_factorial, Finset.sum_const, smul_eq_mul]
  let T : Finset CounterΩ := Finset.univ.filter fun σ : CounterΩ ↦ σ (Fin.last 12) ∈ S
  have hST : {σ : CounterΩ | σ (Fin.last 12) ∈ S} = (T : Set CounterΩ) := by
    ext σ; simp [T]
  rw [counterMeasure, smul_apply, smul_eq_mul,
    Measure.count_apply ({σ : CounterΩ | σ (Fin.last 12) ∈ S}).toFinite.measurableSet]
  conv_lhs => rw [hST]
  rw [Set.encard_coe_eq_coe_finsetCard]
  simp only [ENat.toENNReal_coe]
  have hTcard : (T.card : ENNReal) = (S.card : ENNReal) * (Nat.factorial 12 : ENNReal) := by
    exact_mod_cast hcard
  have hfact : (Nat.factorial 13 : ENNReal) = 13 * (Nat.factorial 12 : ENNReal) := by
    rw [show (13 : ℕ) = 12 + 1 from rfl, Nat.factorial_succ, Nat.cast_mul]
    norm_num
  rw [hTcard, hfact, mul_comm (S.card : ENNReal),
    @ENNReal.mul_inv 13 (Nat.factorial 12 : ENNReal) (Or.inl (by norm_num))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, ← mul_assoc (Nat.factorial 12 : ENNReal)⁻¹,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 12))
      (ENNReal.natCast_ne_top _),
    one_mul, div_eq_mul_inv, mul_comm]

private lemma counterMeasure_setIntegral_last (S : Set (Fin 13)) [DecidablePred (· ∈ S)]
    (f : Fin 13 → ℝ) :
    ∫ σ in {σ : CounterΩ | σ (Fin.last 12) ∈ S}, f (σ (Fin.last 12)) ∂counterMeasure =
      ∑ a : Fin 13, if a ∈ S then (13 : ℝ)⁻¹ * f a else 0 := by
  let _ := isProbabilityMeasure_counterMeasure
  rw [← integral_indicator ({σ : CounterΩ | σ (Fin.last 12) ∈ S}).toFinite.measurableSet,
    integral_fintype Integrable.of_finite]
  have hsingle (σ : CounterΩ) : counterMeasure.real {σ} = (Nat.factorial 13 : ℝ)⁻¹ := by
    rw [Measure.real_def, counterMeasure, smul_apply, smul_eq_mul, Measure.count_singleton]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_one]
  have hfilter : ∑ σ : CounterΩ, counterMeasure.real {σ} •
      ({σ' : CounterΩ | σ' (Fin.last 12) ∈ S}.indicator (fun σ' ↦ f (σ' (Fin.last 12))) σ) =
      ∑ σ : CounterΩ, if σ (Fin.last 12) ∈ S then
        (Nat.factorial 13 : ℝ)⁻¹ * f (σ (Fin.last 12)) else 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_eq_mul, hsingle σ]
    by_cases hσ : σ 12 ∈ S
    · simp [Set.indicator_of_mem, hσ]
    · simp [Set.indicator_of_notMem, hσ]
  rw [hfilter, ← Finset.sum_fiberwise Finset.univ (fun σ : CounterΩ ↦ σ (Fin.last 12))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfiber : ∑ σ ∈ Finset.univ.filter (fun σ : CounterΩ ↦ σ (Fin.last 12) = a),
      (if σ (Fin.last 12) ∈ S then (Nat.factorial 13 : ℝ)⁻¹ * f (σ (Fin.last 12)) else 0) =
      (Nat.factorial 12 : ℝ) *
        (if a ∈ S then (Nat.factorial 13 : ℝ)⁻¹ * f a else 0) := by
    rw [Finset.sum_congr rfl fun σ hσ ↦ by
      have ha : σ (Fin.last 12) = a := (Finset.mem_filter.mp hσ).2
      rw [ha]]
    simp only [Finset.sum_const, card_perm_last_eq_factorial, nsmul_eq_mul]
  rw [hfiber]
  by_cases ha : a ∈ S
  · have hfact : (Nat.factorial 13 : ℝ) = 13 * (Nat.factorial 12 : ℝ) := by
      rw [show (13 : ℕ) = 12 + 1 from rfl, Nat.factorial_succ, Nat.cast_mul]
      norm_num
    have h12 : (Nat.factorial 12 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 12)
    simp only [ha, ↓reduceIte, hfact, mul_inv]
    field_simp [h12]
  · simp [ha]

private lemma counter_condExp :
    IsConditionalExpectationMap counterMeasure (counterXObs (Fin.last 12))
      (counterYObs (Fin.last 12)) counterHTrue := by
  let _ := isProbabilityMeasure_counterMeasure
  classical
  have hmeas : Measurable counterHTrue :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
  refine ⟨measurable_counter_of_finite _, hmeas, Integrable.of_finite, Integrable.of_finite,
    fun A _ ↦ ?_⟩
  have hpre : (counterXObs (Fin.last 12)) ⁻¹' A =
      {σ : CounterΩ | σ (Fin.last 12) ∈ {a : Fin 13 | (counterBag a).1 ∈ A}} := rfl
  rw [hpre]
  change ∫ σ in {σ : CounterΩ | σ (Fin.last 12) ∈ {a : Fin 13 | (counterBag a).1 ∈ A}},
      counterHTrue (counterBag (σ (Fin.last 12))).1 ∂counterMeasure =
    ∫ σ in {σ : CounterΩ | σ (Fin.last 12) ∈ {a : Fin 13 | (counterBag a).1 ∈ A}},
      (counterBag (σ (Fin.last 12))).2 ∂counterMeasure
  rw [counterMeasure_setIntegral_last {a : Fin 13 | (counterBag a).1 ∈ A}
    (fun a ↦ counterHTrue (counterBag a).1)]
  rw [counterMeasure_setIntegral_last {a : Fin 13 | (counterBag a).1 ∈ A}
    (fun a ↦ (counterBag a).2)]
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    counterBag, counterHTrue]
  by_cases h0 : (0 : ℝ) ∈ A <;> by_cases h1 : (1 : ℝ) ∈ A <;> by_cases h2 : (2 : ℝ) ∈ A <;>
    simp [h0, h1, h2] <;> norm_num

private lemma counter_gtfMondrianSet_eq (σ : CounterΩ) (x : ℝ) :
    gtfMondrianSet Set.univ counterYset counterScore
      (fun i ↦ counterXObs i.castSucc σ) (fun i ↦ counterYObs i.castSucc σ) (7 / 11) x =
      {counterHHat x} := by
  let XCalib := fun i : Fin 12 ↦ counterXObs i.castSucc σ
  let YCalib := fun i : Fin 12 ↦ counterYObs i.castSucc σ
  have hpos_quant : ∀ y : ℝ,
      ((0 : ℝ) : EReal) ≤ paperMondrianQuantile counterScore (gtfGroupClassifier counterYset)
        XCalib YCalib (7 / 11) x y := by
    intro y
    let I := mondrianGroupIndices (gtfGroupClassifier counterYset) XCalib YCalib x y
    change ((0 : ℝ) : EReal) ≤ finsetConformalQuantile I
      (fun i ↦ counterScore (XCalib i) (YCalib i)) (1 - 7 / 11)
    by_cases hemp : I = ∅
    · rw [hemp, finsetConformalQuantile_empty _ (by norm_num)]
      exact le_top
    · rw [coe_le_finsetConformalQuantile_iff I (fun i ↦ counterScore (XCalib i) (YCalib i))
        (by norm_num)]
      intro J _ hJcard
      have hJpos : (0 : ℝ) < (J.card : ℝ) := lt_of_lt_of_le (by positivity) hJcard
      obtain ⟨i, hiJ⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hJpos)
      exact ⟨i, hiJ, abs_nonneg _⟩
  have hle_zero_quant : ∀ y : ℝ,
      paperMondrianQuantile counterScore (gtfGroupClassifier counterYset)
        XCalib YCalib (7 / 11) x y ≤ ((0 : ℝ) : EReal) := by
    intro y
    let I := mondrianGroupIndices (gtfGroupClassifier counterYset) XCalib YCalib x y
    change finsetConformalQuantile I
      (fun i ↦ counterScore (XCalib i) (YCalib i)) (1 - 7 / 11) ≤ ((0 : ℝ) : EReal)
    rw [finsetConformalQuantile_le_iff I (fun i ↦ counterScore (XCalib i) (YCalib i))
      (by norm_num) 0]
    have hscore_k (k : Fin 13) :
        counterScore (counterBag k).1 (counterBag k).2 = 0 ↔
          k ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 13)) := by
      fin_cases k <;> simp [counterBag, counterScore, counterHHat] <;> norm_num
    have hY_k (k : Fin 13) :
        (counterBag k).2 ∈ counterYset ↔ k ∈ ({0, 2} : Finset (Fin 13)) := by
      fin_cases k <;> simp [counterBag, counterYset]
    have hbij : ∀ a ∈ Finset.univ.erase (σ (Fin.last 12)),
        ∃! i : Fin 12, σ i.castSucc = a := fun a ha ↦ by
      refine ⟨(σ.symm a).castPred (fun hlast ↦ ?_), ?_, fun i₁ h₁ ↦ ?_⟩
      · have heq : a = σ (Fin.last 12) := by
          calc a = σ (σ.symm a) := (σ.apply_symm_apply a).symm
            _ = σ (Fin.last 12) := by rw [hlast]
        exact (Finset.mem_erase.mp ha).1 heq
      · simp
      · exact Fin.castSucc_injective 12 (σ.injective (h₁.trans (by simp)))
    by_cases hy : y ∈ counterYset
    · have hI_eq : I = Finset.univ.filter fun i : Fin 12 ↦
          σ i.castSucc ∈ ({0, 2} : Finset (Fin 13)) := by
        ext i
        simp only [I, mem_mondrianGroupIndices_iff, gtfGroupClassifier_eq_iff,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ (hY_k _).mp (h.mpr hy), fun h ↦ ⟨fun _ ↦ hy, fun _ ↦ (hY_k _).mpr h⟩⟩
      have hI_filter : I.filter (fun i ↦ counterScore (XCalib i) (YCalib i) ≤ 0) = I := by
        rw [Finset.filter_eq_self]
        intro i hi
        rw [hI_eq, Finset.mem_filter] at hi
        have hk0 : counterScore (counterBag (σ i.castSucc)).1 (counterBag (σ i.castSucc)).2 = 0 :=
          (hscore_k _).mpr (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            rcases hi.2 with h | h <;> simp [h])
        exact le_of_eq hk0
      have hcard1 : 1 ≤ I.card := by
        by_cases h0 : σ (Fin.last 12) = 0
        · have h2mem : (2 : Fin 13) ∈ Finset.univ.erase (σ (Fin.last 12)) :=
            Finset.mem_erase.mpr ⟨by rw [h0]; decide, Finset.mem_univ _⟩
          obtain ⟨i, hi, _⟩ := hbij 2 h2mem
          exact Finset.card_pos.mpr ⟨i, by rw [hI_eq]; simp [hi]⟩
        · have h0mem : (0 : Fin 13) ∈ Finset.univ.erase (σ (Fin.last 12)) :=
            Finset.mem_erase.mpr ⟨Ne.symm h0, Finset.mem_univ _⟩
          obtain ⟨i, hi, _⟩ := hbij 0 h0mem
          exact Finset.card_pos.mpr ⟨i, by rw [hI_eq]; simp [hi]⟩
      rw [hI_filter]
      have h1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hcard1
      linarith
    · have hI_eq : I = Finset.univ.filter fun i : Fin 12 ↦
          σ i.castSucc ∉ ({0, 2} : Finset (Fin 13)) := by
        ext i
        simp only [I, mem_mondrianGroupIndices_iff, gtfGroupClassifier_eq_iff,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h hm ↦ hy (h.mp ((hY_k _).mpr hm)),
          fun h ↦ ⟨fun hyi ↦ absurd ((hY_k _).mp hyi) h, fun hy0 ↦ absurd hy0 hy⟩⟩
      let S0 : Finset (Fin 13) := {3, 4, 5, 6, 7}
      let fImg : Fin 12 → Fin 13 := fun i ↦ σ i.castSucc
      have hf_inj : Function.Injective fImg :=
        fun i₁ i₂ h ↦ Fin.castSucc_injective 12 (σ.injective h)
      have hZ_sub : (S0.erase (σ (Fin.last 12))) ⊆
          (I.filter fun i ↦ counterScore (XCalib i) (YCalib i) ≤ 0).image fImg := by
        intro a ha
        have ha_mem : a ∈ Finset.univ.erase (σ (Fin.last 12)) :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_univ _⟩
        obtain ⟨i, hi, _⟩ := hbij a ha_mem
        have haS0 : a ∈ S0 := (Finset.mem_erase.mp ha).2
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨?_, ?_⟩, hi⟩
        · rw [hI_eq, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun ha02 ↦ ?_⟩
          rw [hi] at ha02
          fin_cases a <;> simp [S0] at haS0 ha02
        · have hk0 : counterScore (XCalib i) (YCalib i) = 0 := by
            change counterScore (counterBag (σ i.castSucc)).1 (counterBag (σ i.castSucc)).2 = 0
            rw [hi, hscore_k]
            fin_cases a <;> simp [S0] at haS0 ⊢
          exact le_of_eq hk0
      have hZ_card : (S0.erase (σ (Fin.last 12))).card ≤
          (I.filter fun i ↦ counterScore (XCalib i) (YCalib i) ≤ 0).card := by
        rw [← Finset.card_image_of_injective _ hf_inj]
        exact Finset.card_le_card hZ_sub
      have hI_img : I.image fImg ⊆ Finset.univ \ ({0, 2} : Finset (Fin 13)) := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        rw [hI_eq, Finset.mem_filter] at hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi.2⟩
      by_cases hlast02 : σ (Fin.last 12) ∈ ({0, 2} : Finset (Fin 13))
      · have hI_le11 : I.card ≤ 11 := by
          rw [← Finset.card_image_of_injective I hf_inj]
          exact (Finset.card_le_card hI_img).trans (by decide)
        have hS0_5 : (S0.erase (σ (Fin.last 12))).card = 5 := by
          have hnot : σ (Fin.last 12) ∉ S0 := by
            rcases fin13_cases (σ (Fin.last 12)) with
              h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp_all [S0]
          rw [Finset.erase_eq_of_notMem hnot]; decide
        have h11 : (I.card : ℝ) ≤ 11 := by exact_mod_cast hI_le11
        have h5 : (5 : ℝ) ≤
            ((I.filter fun i ↦ counterScore (XCalib i) (YCalib i) ≤ 0).card : ℝ) := by
          exact_mod_cast hS0_5 ▸ hZ_card
        linarith
      · have hI_sub2 : I.image fImg ⊆
            (Finset.univ \ ({0, 2} : Finset (Fin 13))).erase (σ (Fin.last 12)) := by
          intro a ha
          refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hI_img ha⟩
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
          exact Fin.castSucc_lt_last i |>.ne (σ.injective (hi.trans heq))
        have hI_le10 : I.card ≤ 10 := by
          rw [← Finset.card_image_of_injective I hf_inj]
          refine (Finset.card_le_card hI_sub2).trans ?_
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast02⟩)]
          decide
        have hS0_4 : 4 ≤ (S0.erase (σ (Fin.last 12))).card := by
          have h5 : S0.card = 5 := by decide
          have hle := Finset.pred_card_le_card_erase (s := S0) (a := σ (Fin.last 12))
          omega
        have h10 : (I.card : ℝ) ≤ 10 := by exact_mod_cast hI_le10
        have h4 : (4 : ℝ) ≤
            ((I.filter fun i ↦ counterScore (XCalib i) (YCalib i) ≤ 0).card : ℝ) := by
          exact_mod_cast hS0_4.trans hZ_card
        linarith
  ext y
  simp only [mem_gtfMondrianSet_iff, Set.mem_univ, true_and, Set.mem_singleton_iff]
  constructor
  · intro hy
    have hle : ((counterScore x y : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) :=
      hy.trans (hle_zero_quant y)
    have hreal : counterScore x y ≤ 0 := EReal.coe_le_coe_iff.mp hle
    have habs : |y - counterHHat x| = 0 := le_antisymm hreal (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · rintro rfl
    have hs0 : ((counterScore x (counterHHat x) : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
      simp [counterScore]
    rw [hs0]
    exact hpos_quant (counterHHat x)

/-- **Noisy-label counterexample** showing that `IsConditionalExpectationMap`, `lemma_gtf_coverage`,
and `CondIndepFeasAndCoverageStrict` (holding simultaneously for both outcome coverage
`CovY = {Y_{N+1} ∈ C(X_{N+1})}` and true-map coverage `CovH = {h(X_{N+1}) ∈ C(X_{N+1})}`, with
strictly positive slice probabilities) do not imply `(P[|F]).real {h(X_{N+1}) ∈ Yset} ≥ 1 - α`:
on the 13-point exchangeable permutation space `CounterΩ` with `α = 7 / 11`,
`(P[|F]).real {h(X_{N+1}) ∈ Yset} = 1 / 3 < 4 / 11 = 1 - α`. -/
theorem counterexample_thm_feas_c_micl_noisy :
    let _ := isProbabilityMeasure_counterMeasure
    let YDom : Set ℝ := Set.univ
    let g : ℝ → Unit → Unit → ℝ := fun _ _ _ ↦ 0
    let α : ℝ := 7 / 11
    let C : CounterΩ → ℝ → Set ℝ := fun σ x ↦
      gtfMondrianSet YDom counterYset counterScore
        (fun i ↦ counterXObs i.castSucc σ) (fun i ↦ counterYObs i.castSucc σ) α x
    let F : Set CounterΩ := {σ | (counterXObs (Fin.last 12) σ, ()) ∈
      cmiclFeasibleSet Set.univ counterYset g (C σ)}
    let CovY : Set CounterΩ := {σ | counterYObs (Fin.last 12) σ ∈ C σ (counterXObs (Fin.last 12) σ)}
    let CovH : Set CounterΩ :=
      {σ | counterHTrue (counterXObs (Fin.last 12) σ) ∈ C σ (counterXObs (Fin.last 12) σ)}
    let BY : Set CounterΩ := {σ | counterYObs (Fin.last 12) σ ∈ counterYset}
    let BH : Set CounterΩ := {σ | counterHTrue (counterXObs (Fin.last 12) σ) ∈ counterYset}
    IsConditionalExpectationMap counterMeasure (counterXObs (Fin.last 12))
        (counterYObs (Fin.last 12)) counterHTrue ∧
      ProbabilityTheory.IsExchangeable
        (fun σ j ↦ (counterXObs j σ, counterYObs j σ)) counterMeasure ∧
      (1 - α ≤ (counterMeasure[|BY]).real CovY ∧ 1 - α ≤ (counterMeasure[|BYᶜ]).real CovY) ∧
      counterMeasure (F ∩ BH) ≠ 0 ∧ counterMeasure (F ∩ BHᶜ) ≠ 0 ∧
      CondIndepFeasAndCoverageStrict counterMeasure F CovY BH ∧
      CondIndepFeasAndCoverageStrict counterMeasure F CovH BH ∧
      (counterMeasure[|F]).real BH < 1 - α := by
  let _ := isProbabilityMeasure_counterMeasure
  classical
  dsimp only
  let C : CounterΩ → ℝ → Set ℝ := fun σ x ↦
    gtfMondrianSet Set.univ counterYset counterScore
      (fun i ↦ counterXObs i.castSucc σ) (fun i ↦ counterYObs i.castSucc σ) (7 / 11) x
  let F : Set CounterΩ := {σ | (counterXObs (Fin.last 12) σ, ()) ∈
    cmiclFeasibleSet Set.univ counterYset (fun _ _ (_ : Unit) ↦ (0 : ℝ)) (C σ)}
  let CovY : Set CounterΩ := {σ | counterYObs (Fin.last 12) σ ∈ C σ (counterXObs (Fin.last 12) σ)}
  let CovH : Set CounterΩ :=
    {σ | counterHTrue (counterXObs (Fin.last 12) σ) ∈ C σ (counterXObs (Fin.last 12) σ)}
  let BY : Set CounterΩ := {σ | counterYObs (Fin.last 12) σ ∈ counterYset}
  let BH : Set CounterΩ := {σ | counterHTrue (counterXObs (Fin.last 12) σ) ∈ counterYset}
  have hC_eq (σ : CounterΩ) (x : ℝ) : C σ x = {counterHHat x} :=
    counter_gtfMondrianSet_eq σ x
  have hF_eq : F = {σ : CounterΩ | σ (Fin.last 12) ∈ ({0, 1, 2} : Finset (Fin 13))} := by
    ext σ
    rcases fin13_cases (σ 12) with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [F, hC_eq, counterXObs, counterBag, counterHHat, counterYset, Fin.last, h]
  have hBY_eq : BY = {σ : CounterΩ | σ (Fin.last 12) ∈ ({0, 2} : Finset (Fin 13))} := by
    ext σ
    rcases fin13_cases (σ 12) with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [BY, counterYObs, counterBag, counterYset, Fin.last, h]
  have hBH_eq : BH = {σ : CounterΩ | σ (Fin.last 12) ∈ ({2} : Finset (Fin 13))} := by
    ext σ
    rcases fin13_cases (σ 12) with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [BH, counterXObs, counterBag, counterHTrue, counterYset, Fin.last, h]
  have hCovY_eq :
      CovY = {σ : CounterΩ | σ (Fin.last 12) ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 13))} := by
    ext σ
    rcases fin13_cases (σ 12) with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [CovY, hC_eq, counterXObs, counterYObs, counterBag, counterHHat, Fin.last, h]
  have hCovH_eq : CovH = BH := by
    ext σ
    rcases fin13_cases (σ 12) with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [CovH, hBH_eq, hC_eq, counterXObs, counterBag, counterHTrue, counterHHat,
        Fin.last, h]
  have hBY_ne0 : counterMeasure BY ≠ 0 := by
    rw [hBY_eq, counterMeasure_last_mem]; norm_num
  have hBYc_ne0 : counterMeasure (BYᶜ) ≠ 0 := by
    have hcomp : BYᶜ = {σ : CounterΩ | σ (Fin.last 12) ∈
        (Finset.univ \ {0, 2} : Finset (Fin 13))} := by
      ext σ; rw [Set.mem_compl_iff, hBY_eq]; simp [Finset.mem_sdiff]
    have c : (Finset.univ \ ({0, 2} : Finset (Fin 13))).card = 11 := by decide
    rw [hcomp, counterMeasure_last_mem, c]; norm_num
  have hgtf : 1 - (7 / 11 : ℝ) ≤ (counterMeasure[|BY]).real CovY ∧
      1 - (7 / 11 : ℝ) ≤ (counterMeasure[|BYᶜ]).real CovY := by
    have hHHat_meas : Measurable counterHHat :=
      Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
    have hscore_meas : Measurable (Function.uncurry counterScore) :=
      (measurable_snd.sub (hHHat_meas.comp measurable_fst)).norm
    exact lemma_gtf_coverage counterMeasure Set.univ counterYset measurableSet_Icc hscore_meas
      counterXObs counterYObs (fun _ ↦ measurable_counter_of_finite _) counter_exchangeable
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hBY_ne0 hBYc_ne0
      (⟨by norm_num, by norm_num⟩ : (7 / 11 : ℝ) ∈ Ioo 0 1)
  have hFB_eq : F ∩ BH = {σ : CounterΩ | σ (Fin.last 12) ∈ ({2} : Finset (Fin 13))} := by
    ext σ; rw [Set.mem_inter_iff, hF_eq, hBH_eq]
    simp only [Fin.isValue, Fin.reduceLast, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro h; exact Or.inr (Or.inr h)
  have hFBc_eq : F ∩ BHᶜ = {σ : CounterΩ | σ (Fin.last 12) ∈ ({0, 1} : Finset (Fin 13))} := by
    ext σ
    rcases fin13_cases (σ 12) with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [hF_eq, hBH_eq, Fin.last, h]
  have hBHc_eq : BHᶜ =
      {σ : CounterΩ | σ (Fin.last 12) ∈ (Finset.univ \ {2} : Finset (Fin 13))} := by
    ext σ; rw [Set.mem_compl_iff, hBH_eq]; simp [Finset.mem_sdiff]
  have hPFB_ne0 : counterMeasure (F ∩ BH) ≠ 0 := by
    rw [hFB_eq, counterMeasure_last_mem]; norm_num
  have hPFBc_ne0 : counterMeasure (F ∩ BHᶜ) ≠ 0 := by
    rw [hFBc_eq, counterMeasure_last_mem]; norm_num
  have hCI_Y : CondIndepFeasAndCoverageStrict counterMeasure F CovY BH := by
    refine ⟨?_, ?_⟩
    · rw [cond_apply (F ∩ BH).toFinite.measurableSet, cond_apply BH.toFinite.measurableSet]
      have h1 : (F ∩ BH) ∩ CovY = {σ : CounterΩ | σ (Fin.last 12) ∈ ({2} : Finset (Fin 13))} := by
        ext σ; rw [Set.mem_inter_iff, hFB_eq, hCovY_eq]
        simp only [Fin.isValue, Fin.reduceLast, Finset.mem_singleton, Set.mem_ofPred_eq,
          Finset.mem_insert, and_iff_left_iff_imp]
        intro h; exact Or.inr (Or.inl h)
      have h2 : BH ∩ CovY = {σ : CounterΩ | σ (Fin.last 12) ∈ ({2} : Finset (Fin 13))} := by
        ext σ; rw [Set.mem_inter_iff, hBH_eq, hCovY_eq]
        simp only [Fin.isValue, Fin.reduceLast, Finset.mem_singleton, Set.mem_ofPred_eq,
          Finset.mem_insert, and_iff_left_iff_imp]
        intro h; exact Or.inr (Or.inl h)
      rw [h1, h2, hFB_eq, hBH_eq]
    · rw [cond_apply (F ∩ BHᶜ).toFinite.measurableSet, cond_apply BHᶜ.toFinite.measurableSet]
      have h1 : (F ∩ BHᶜ) ∩ CovY = {σ : CounterΩ | σ (Fin.last 12) ∈ ({0} : Finset (Fin 13))} := by
        ext σ
        rcases fin13_cases (σ 12) with
          h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp [hFBc_eq, hCovY_eq, Fin.last, h]
      have h2 : BHᶜ ∩ CovY =
          {σ : CounterΩ | σ (Fin.last 12) ∈ ({0, 3, 4, 5, 6, 7} : Finset (Fin 13))} := by
        ext σ
        rcases fin13_cases (σ 12) with
          h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp [hBHc_eq, hCovY_eq, Fin.last, h]
      rw [h1, h2, hFBc_eq, hBHc_eq, counterMeasure_last_mem, counterMeasure_last_mem,
        counterMeasure_last_mem, counterMeasure_last_mem]
      have c1 : ({0} : Finset (Fin 13)).card = 1 := by decide
      have c2 : ({0, 1} : Finset (Fin 13)).card = 2 := by decide
      have c3 : ({0, 3, 4, 5, 6, 7} : Finset (Fin 13)).card = 6 := by decide
      have c4 : (Finset.univ \ {2} : Finset (Fin 13)).card = 12 := by decide
      rw [c1, c2, c3, c4]
      norm_num [div_eq_mul_inv, ENNReal.mul_inv]
      have h13_ne0 : (13 : ENNReal) ≠ 0 := by norm_num
      have h13_top : (13 : ENNReal) ≠ ⊤ := by norm_num
      rw [mul_assoc (2⁻¹) (13 : ENNReal) (13⁻¹), ENNReal.mul_inv_cancel h13_ne0 h13_top, mul_one,
        mul_left_comm (12⁻¹ * 13) 6 (13⁻¹), mul_assoc (12⁻¹) 13 (13⁻¹),
        ENNReal.mul_inv_cancel h13_ne0 h13_top, mul_one,
        show (12 : ENNReal) = 2 * 6 from by norm_num,
        @ENNReal.mul_inv 2 6 (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_left_comm (6 : ENNReal) (2⁻¹) (6⁻¹),
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have hCI_H : CondIndepFeasAndCoverageStrict counterMeasure F CovH BH := by
    refine ⟨?_, ?_⟩
    · rw [cond_apply (F ∩ BH).toFinite.measurableSet, cond_apply BH.toFinite.measurableSet,
        hCovH_eq, Set.inter_assoc, Set.inter_self, hFB_eq, hBH_eq]
    · rw [cond_apply (F ∩ BHᶜ).toFinite.measurableSet, cond_apply BHᶜ.toFinite.measurableSet,
        hCovH_eq]
      have h1 : (F ∩ BHᶜ) ∩ BH = ∅ := by ext σ; simp
      have h2 : BHᶜ ∩ BH = ∅ := Set.compl_inter_self BH
      rw [h1, h2, measure_empty, mul_zero, mul_zero]
  have hFail : (counterMeasure[|F]).real BH < 1 - (7 / 11 : ℝ) := by
    rw [Measure.real_def, cond_apply F.toFinite.measurableSet,
      show F ∩ BH = {σ : CounterΩ | σ (Fin.last 12) ∈ ({2} : Finset (Fin 13))} from hFB_eq,
      hF_eq, counterMeasure_last_mem, counterMeasure_last_mem]
    have c1 : ({2} : Finset (Fin 13)).card = 1 := by decide
    have c2 : ({0, 1, 2} : Finset (Fin 13)).card = 3 := by decide
    rw [c1, c2]
    norm_num [div_eq_mul_inv, ENNReal.mul_inv]
  exact ⟨counter_condExp, counter_exchangeable, hgtf, hPFB_ne0, hPFBc_ne0, hCI_Y, hCI_H, hFail⟩

end ErrataCounterexamples

end Papers.arxiv_2506_03531
