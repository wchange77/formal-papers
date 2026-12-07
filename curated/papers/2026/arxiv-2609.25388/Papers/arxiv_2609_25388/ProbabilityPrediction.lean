module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelin Yang, Baihe Huang, Yilong Hou, Guido
   Imbens, Michael I. Jordan, "PICPIs: Prediction-Interval-Conditional Prediction Intervals",
   arXiv:2609.25388 (v2), https://arxiv.org/abs/2609.25388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_25388.Basic

/-!
# Interval Prediction for True Probabilities and Calibration Metrics

This module formalizes interval prediction for true probabilities (Section 4.1, Theorem 4.1,
Corollary 4.2, Appendix A) and the empirical evaluation calibration error metrics (Appendix C) of
`arXiv:2609.25388v2`:

- **Probability interval predictor (Section 4.1, Eq. (13))**: `lookupInterval`, `lookupLower`,
  `lookupUpper`, Euclidean expansion `expandInterval`, prediction interval `trueProbPredSet`
  ($C_{\mathrm{tp}}(x; \varepsilon)$), and the tower-property bridge
  `isRegressionPICPI_trueProb_of_isPICPI`.
- **Marginal coverage of the true probability (Theorem 4.1, Corollary 4.2)**:
  `marginal_coverage_true_prob` and `marginal_coverage_true_prob_of_condExp` (deriving
  integrability and `[0, 1]`-boundedness of the conditional probability from binary `Y`), plus
  in-bin variance and coverage corollaries under uniform approximation error
  (`condVariance_trueProb_le_of_uniform_approx`, `marginal_coverage_true_prob_of_uniform_approx`)
  and Lipschitz sensitivity (`condVariance_trueProb_le_of_lipschitz`,
  `marginal_coverage_true_prob_of_lipschitz`).
- **Evaluation metrics (Appendix C)**: `eceMid`, `ecePred`, `abs_eceMid_sub_ecePred_le`, and
  `empiricalClassCondError` for label-set evaluation.

## Main declarations

- `Papers.arxiv_2609_25388.trueProbPredSet`: expanded PICPI interval predictor for `p*(x)`.
- `Papers.arxiv_2609_25388.marginal_coverage_true_prob`,
  `Papers.arxiv_2609_25388.marginal_coverage_true_prob_of_condExp`: marginal miscoverage bounds.
- `Papers.arxiv_2609_25388.marginal_coverage_true_prob_of_uniform_approx`,
  `Papers.arxiv_2609_25388.marginal_coverage_true_prob_of_lipschitz`: smoothness corollaries.
- `Papers.arxiv_2609_25388.eceMid`, `Papers.arxiv_2609_25388.ecePred`,
  `Papers.arxiv_2609_25388.empiricalClassCondError`: Appendix evaluation metrics.

## Source correspondence

- `sections/5-conformal_prediction.tex` & `sections/proofs/proofs_5-conformal/proof_thm_tp.tex`:
  Eq. (13), Theorem 4.1, and Corollary 4.2.
- `sections/appendix/appendix_experiments_metrics.tex`: Appendix C (evaluation metrics).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

/-! ### Interval Prediction for Probabilities (`\label{sec:task_1}`) -/

section Task1

variable {Ω 𝒳 ι : Type*}

/-- Given an indexed family of intervals `{[a j, b j]}_{j : ι}` and a prediction `z : ℝ`, returns
an interval `(a j, b j)` containing `z` if one exists, and the full unit interval `(0, 1)`
otherwise. -/
def lookupInterval (a b : ι → ℝ) (z : ℝ) : ℝ × ℝ :=
  let _ := Classical.propDecidable (∃ j : ι, z ∈ Set.Icc (a j) (b j))
  if h : ∃ j : ι, z ∈ Set.Icc (a j) (b j) then
    (a (Classical.choose h), b (Classical.choose h))
  else (0, 1)

/-- The lower endpoint `l(z)` of the matched PICPI containing `z` (or `0` if none contains `z`). -/
def lookupLower (a b : ι → ℝ) (z : ℝ) : ℝ := (lookupInterval a b z).1

/-- The upper endpoint `u(z)` of the matched PICPI containing `z` (or `1` if none contains `z`). -/
def lookupUpper (a b : ι → ℝ) (z : ℝ) : ℝ := (lookupInterval a b z).2

lemma lookupInterval_eq_of_mem {a b : ι → ℝ}
    (h_disj : (Set.univ : Set ι).PairwiseDisjoint fun j : ι ↦ Set.Icc (a j) (b j))
    {j : ι} {z : ℝ} (hz : z ∈ Set.Icc (a j) (b j)) :
    lookupInterval a b z = (a j, b j) := by
  classical
  have hex : ∃ i : ι, z ∈ Set.Icc (a i) (b i) := ⟨j, hz⟩
  unfold lookupInterval
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have h_choose : z ∈ Set.Icc (a (Classical.choose hex)) (b (Classical.choose hex)) :=
    Classical.choose_spec hex
  have h_eq : Classical.choose hex = j := by
    by_contra hne
    exact Set.disjoint_left.mp (h_disj (Set.mem_univ _) (Set.mem_univ _) hne) h_choose hz
  rw [h_eq]

lemma lookupInterval_eq_default_of_forall_notMem {a b : ι → ℝ} {z : ℝ}
    (hz : ∀ j : ι, z ∉ Set.Icc (a j) (b j)) :
    lookupInterval a b z = (0, 1) := by
  classical
  have hne : ¬∃ j : ι, z ∈ Set.Icc (a j) (b j) := by push Not; exact hz
  unfold lookupInterval
  rw [dite_eq_right_of_eq_false (eq_false hne)]

/-- The Euclidean `ε`-expansion within `[0, 1]` of an interval `[l, u]`:
`E^ε([l, u]) = [max 0 (l - ε), min 1 (u + ε)] = [l - ε, u + ε] ∩ [0, 1]`. -/
def expandInterval (l u ε : ℝ) : Set ℝ :=
  Set.Icc (max 0 (l - ε)) (min 1 (u + ε))

lemma expandInterval_eq_inter (l u ε : ℝ) :
    expandInterval l u ε = Set.Icc (l - ε) (u + ε) ∩ Set.Icc 0 1 := by
  ext w; simp only [expandInterval, Set.mem_Icc, Set.mem_inter_iff, max_le_iff, le_min_iff]; tauto

lemma mem_expandInterval_of_abs_sub_le {l u ε w y : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc l u) (hdist : |w - y| ≤ ε) :
    w ∈ expandInterval l u ε := by
  rw [expandInterval_eq_inter]
  have h_abs := abs_le.mp hdist
  exact ⟨⟨by linarith [hy.1, h_abs.1], by linarith [hy.2, h_abs.2]⟩, hw⟩

/-- Equivalence with the Euclidean-distance expansion
`E^ε([l, u]) = {w ∈ [0, 1] : d(w, [l, u]) ≤ ε}` from `\label{sec:task_1}`
whenever `l ≤ u` and `0 ≤ ε`. -/
lemma mem_expandInterval_iff_exists_dist_le {l u ε w : ℝ} (hlu : l ≤ u) (hε : 0 ≤ ε) :
    w ∈ expandInterval l u ε ↔ w ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ y ∈ Set.Icc l u, |w - y| ≤ ε := by
  constructor
  · intro hw
    rw [expandInterval_eq_inter] at hw
    refine ⟨hw.2, max l (min u w), ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩, ?_⟩
    rw [abs_le]
    rcases le_total w l with hwl | hlw
    · have hmin : min u w = w := min_eq_right (hwl.trans hlu)
      have hmax : max l (min u w) = l := by rw [hmin, max_eq_left hwl]
      rw [hmax]; exact ⟨by linarith [hw.1.1], by linarith⟩
    · rcases le_total w u with hwu | huw
      · have hmax : max l (min u w) = w := by rw [min_eq_right hwu, max_eq_right hlw]
        rw [hmax]; exact ⟨by linarith, by linarith⟩
      · have hmax : max l (min u w) = u := by rw [min_eq_left huw, max_eq_right hlu]
        rw [hmax]; exact ⟨by linarith, by linarith [hw.1.2]⟩
  · rintro ⟨hw, y, hy, hdist⟩
    exact mem_expandInterval_of_abs_sub_le hw hy hdist

/-- Prediction interval for the true probability (`\label{eq:task-predicting_true_prob}`):
`C_tp(x; ε) = E^ε([l(p(x)), u(p(x))])`. -/
def trueProbPredSet (a b : ι → ℝ) (p : 𝒳 → ℝ) (x : 𝒳) (ε : ℝ) : Set ℝ :=
  expandInterval (lookupLower a b (p x)) (lookupUpper a b (p x)) ε

lemma trueProbPredSet_eq_of_mem {a b : ι → ℝ}
    (h_disj : (Set.univ : Set ι).PairwiseDisjoint fun j : ι ↦ Set.Icc (a j) (b j))
    {p : 𝒳 → ℝ} {x : 𝒳} {j : ι} (hx : p x ∈ Set.Icc (a j) (b j)) (ε : ℝ) :
    trueProbPredSet a b p x ε = expandInterval (a j) (b j) ε := by
  unfold trueProbPredSet lookupLower lookupUpper
  rw [lookupInterval_eq_of_mem h_disj hx]

lemma trueProbPredSet_eq_unitInterval_of_forall_notMem {a b : ι → ℝ}
    {p : 𝒳 → ℝ} {x : 𝒳} (hx : ∀ j : ι, p x ∉ Set.Icc (a j) (b j)) {ε : ℝ} (hε : 0 ≤ ε) :
    trueProbPredSet a b p x ε = Set.Icc 0 1 := by
  unfold trueProbPredSet lookupLower lookupUpper
  rw [lookupInterval_eq_default_of_forall_notMem hx]
  ext w; simp only [expandInterval, Set.mem_Icc, max_le_iff, le_min_iff]
  exact ⟨fun ⟨⟨h0, _⟩, ⟨h1, _⟩⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩⟩

variable [MeasurableSpace Ω] (μ : Measure Ω)

private lemma integrable_of_ae_binary [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY_meas : MeasurableSet {ω | Y ω = 1})
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) :
    Integrable Y μ := by
  have hY_eq_ind : Y =ᵐ[μ] ({ω | Y ω = 1} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hY_binary] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
  exact ((integrable_const (1 : ℝ)).indicator hY_meas).congr hY_eq_ind.symm

/-- Tower-property bridge (`\label{proof_thm:tp}`): if `Y` is `{0, 1}`-valued a.e.,
`p*(X) = 𝔼[Y | X]` almost everywhere (represented via the conditional expectation
`μ[Y | MeasurableSpace.comap X m𝒳] =ᵐ[μ] p_star ∘ X`), and `I` is a PICPI for `(p(X), Y)`, then
`I` is a regression PICPI for `(p(X), p*(X))`. -/
theorem isRegressionPICPI_trueProb_of_isPICPI [MeasurableSpace 𝒳] [IsFiniteMeasure μ]
    {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ} {I : Set ℝ}
    (hp : Measurable p) (hI : MeasurableSet I) (hX : Measurable X)
    (hY_meas : MeasurableSet {ω | Y ω = 1}) (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (h_tower : μ[Y | MeasurableSpace.comap X ‹_›] =ᵐ[μ] fun ω ↦ p_star (X ω))
    (h_picpi : IsPICPI μ p X Y I) :
    IsRegressionPICPI μ p X (fun ω ↦ p_star (X ω)) I := by
  intro hmass
  have hmX : MeasurableSpace.comap X ‹_› ≤ (‹MeasurableSpace Ω› : MeasurableSpace Ω) :=
    hX.comap_le
  have hY_int : Integrable Y μ := integrable_of_ae_binary μ hY_meas hY_binary
  have hA_comap : MeasurableSet[MeasurableSpace.comap X ‹_›] {ω | p (X ω) ∈ I} :=
    ⟨p ⁻¹' I, hp hI, rfl⟩
  have h_setInt : ∫ ω in {ω | p (X ω) ∈ I}, p_star (X ω) ∂μ =
      ∫ ω in {ω | p (X ω) ∈ I}, Y ω ∂μ :=
    (setIntegral_congr_ae (hmX _ hA_comap) (h_tower.symm.mono fun _ hω _ ↦ hω)).trans
      (setIntegral_condExp hmX hY_int hA_comap)
  have h_mul := predMass_mul_condOutcomeMean_eq_setIntegral μ p X (fun ω ↦ p_star (X ω)) I
  rw [h_setInt, ← predMass_mul_condOutcomeMean_eq_setIntegral μ p X Y I,
    condOutcomeMean_eq_condOutcomeProb μ hY_meas hY_binary] at h_mul
  rw [mul_left_cancel₀ hmass.ne' h_mul]
  exact h_picpi hmass

/-- Single-stratum Chebyshev bound in the proof of `\label{thm:tp}` (`\label{proof_thm:tp}`):
for a positive-mass PICPI `I_j = [a j, b j]`, the joint probability that `p(X) ∈ [a j, b j]` and
`p*(X) ∉ C_tp(X; ε)` is at most `ε⁻² * m_j * Var(p*(X) | p(X) ∈ [a j, b j])`. -/
lemma measureReal_mem_and_notMem_trueProbPredSet_le [IsFiniteMeasure μ]
    {a b : ι → ℝ}
    (h_disj : (Set.univ : Set ι).PairwiseDisjoint fun j : ι ↦ Set.Icc (a j) (b j))
    {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳} {j : ι}
    (hA : MeasurableSet {ω | p (X ω) ∈ Set.Icc (a j) (b j)})
    (hp_star_meas : AEMeasurable (fun ω ↦ p_star (X ω)) μ)
    (hp_star_Icc : ∀ᵐ ω ∂μ, p_star (X ω) ∈ Set.Icc (0 : ℝ) 1)
    (h_picpi : IsRegressionPICPI μ p X (fun ω ↦ p_star (X ω)) (Set.Icc (a j) (b j)))
    {ε : ℝ} (hε : 0 < ε) :
    μ.real ({ω | p (X ω) ∈ Set.Icc (a j) (b j)} ∩
      {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε}) ≤
      predMass μ p X (Set.Icc (a j) (b j)) *
        variance (fun ω ↦ p_star (X ω)) (μ[|{ω | p (X ω) ∈ Set.Icc (a j) (b j)}]) / ε ^ 2 := by
  set I_j := Set.Icc (a j) (b j)
  set A_j := {ω | p (X ω) ∈ I_j}
  by_cases hA0 : μ A_j = 0
  · have h_inter0 : μ (A_j ∩ {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε}) = 0 :=
      measure_mono_null Set.inter_subset_left hA0
    have hm0 : predMass μ p X I_j = 0 := by
      rw [predMass_def]
      simp [A_j, measureReal_def, hA0]
    simp [measureReal_def, h_inter0, hm0]
  · have hm_pos : 0 < predMass μ p X I_j := ENNReal.toReal_pos hA0 (measure_ne_top μ A_j)
    have hμ_mem : condOutcomeMean μ p X (fun ω ↦ p_star (X ω)) I_j ∈ I_j := h_picpi hm_pos
    set ν_j := μ[|A_j]
    have : IsProbabilityMeasure ν_j := ProbabilityTheory.cond_isProbabilityMeasure hA0
    have hp_meas_ν : AEMeasurable (fun ω ↦ p_star (X ω)) ν_j :=
      hp_star_meas.mono_ac ProbabilityTheory.cond_absolutelyContinuous
    have hp_Icc_ν : ∀ᵐ ω ∂ν_j, p_star (X ω) ∈ Set.Icc (0 : ℝ) 1 :=
      ProbabilityTheory.cond_absolutelyContinuous hp_star_Icc
    have h_memLp : MemLp (fun ω ↦ p_star (X ω)) 2 ν_j :=
      memLp_of_bounded hp_Icc_ν hp_meas_ν.aestronglyMeasurable 2
    have h_cheb := ProbabilityTheory.meas_ge_le_variance_div_sq h_memLp hε
    have h_ae_sub :
        (A_j ∩ {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε} : Set Ω) ≤ᵐ[ν_j]
          {ω | ε ≤ |p_star (X ω) - ∫ ω', p_star (X ω') ∂ν_j|} := by
      filter_upwards [hp_Icc_ν] with ω hω_Icc ⟨hωA, hω_notMem⟩
      simp only [Set.mem_ofPred_eq] at hω_notMem ⊢
      rw [trueProbPredSet_eq_of_mem h_disj hωA] at hω_notMem
      by_contra! hlt
      exact hω_notMem (mem_expandInterval_of_abs_sub_le hω_Icc hμ_mem hlt.le)
    have h_cond_le : ν_j.real (A_j ∩ {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε}) ≤
        variance (fun ω ↦ p_star (X ω)) ν_j / ε ^ 2 := by
      have h_le_ofReal := (measure_mono_ae h_ae_sub).trans h_cheb
      have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le_ofReal
      rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg ε))] at h_toReal
    have h_inter_eq : μ.real (A_j ∩ {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε}) =
        predMass μ p X I_j *
          ν_j.real (A_j ∩ {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε}) := by
      rw [predMass_def]
      simp only [measureReal_def, ν_j]
      rw [mul_comm, ← ENNReal.toReal_mul, ProbabilityTheory.cond_mul_eq_inter hA,
        ← Set.inter_assoc, Set.inter_self]
    rw [h_inter_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h_cond_le hm_pos.le

/-- Marginal coverage of the true probability (`\label{thm:tp}`, Appendix `\label{proof_thm:tp}`):
for a family of pairwise disjoint PICPIs `{[a j, b j]}_{j : ι}` with strata masses
`m_j = predMass μ p X (Set.Icc (a j) (b j))`, and any expansion radius `ε > 0`, the marginal
miscoverage probability of the true conditional probability `p*(X)` by `C_tp(X; ε)` is at most
`ε⁻² * ∑ j, m_j * Var(p*(X) | p(X) ∈ [a j, b j]) + (1 - ∑ j, m_j)`. -/
theorem marginal_coverage_true_prob [Fintype ι] [IsProbabilityMeasure μ] {a b : ι → ℝ}
    (h_disj : (Set.univ : Set ι).PairwiseDisjoint fun j : ι ↦ Set.Icc (a j) (b j))
    {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳}
    (hA : ∀ j : ι, MeasurableSet {ω | p (X ω) ∈ Set.Icc (a j) (b j)})
    (hp_star_meas : AEMeasurable (fun ω ↦ p_star (X ω)) μ)
    (hp_star_Icc : ∀ᵐ ω ∂μ, p_star (X ω) ∈ Set.Icc (0 : ℝ) 1)
    (h_picpi : ∀ j : ι, IsRegressionPICPI μ p X (fun ω ↦ p_star (X ω)) (Set.Icc (a j) (b j)))
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε} ≤
      ε⁻¹ ^ 2 * (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
        variance (fun ω ↦ p_star (X ω)) (μ[|{ω | p (X ω) ∈ Set.Icc (a j) (b j)}])) +
      (1 - ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j))) := by
  set A : ι → Set Ω := fun j ↦ {ω | p (X ω) ∈ Set.Icc (a j) (b j)}
  set A₀ : Set Ω := (⋃ j : ι, A j)ᶜ
  set E : Set Ω := {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε}
  have hA_disj : (Set.univ : Set ι).PairwiseDisjoint A := by
    intro i hi j hj hij; change Disjoint (A i) (A j); rw [Set.disjoint_left]
    exact fun _ hωi hωj ↦ Set.disjoint_left.mp (h_disj hi hj hij) hωi hωj
  have h_union_mass : μ.real (⋃ j : ι, A j) =
      ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) := by
    have h_eq : (⋃ j : ι, A j) = ⋃ j ∈ (Finset.univ : Finset ι), A j := by simp
    rw [h_eq, measureReal_biUnion_finset
      (fun i _ j _ hij ↦ hA_disj (Set.mem_univ i) (Set.mem_univ j) hij) (fun j _ ↦ hA j)]
    rfl
  have hA₀_mass : μ.real A₀ = 1 - ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) := by
    rw [← h_union_mass, measureReal_compl (MeasurableSet.iUnion hA), probReal_univ]
  have hE_sub : E ⊆ (⋃ j ∈ (Finset.univ : Finset ι), (A j ∩ E)) ∪ A₀ := by
    intro ω hωE
    by_cases hωU : ω ∈ ⋃ j : ι, A j
    · rcases Set.mem_iUnion.mp hωU with ⟨j, hωj⟩
      exact Or.inl (Set.mem_biUnion (Finset.mem_univ j) ⟨hωj, hωE⟩)
    · exact Or.inr hωU
  calc μ.real E
    _ ≤ μ.real ((⋃ j ∈ (Finset.univ : Finset ι), (A j ∩ E)) ∪ A₀) :=
      measureReal_mono hE_sub (measure_ne_top μ _)
    _ ≤ μ.real (⋃ j ∈ (Finset.univ : Finset ι), (A j ∩ E)) + μ.real A₀ :=
      measureReal_union_le _ _
    _ ≤ (∑ j : ι, μ.real (A j ∩ E)) + μ.real A₀ :=
      add_le_add_left (measureReal_biUnion_finset_le _ _) _
    _ ≤ (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
          variance (fun ω ↦ p_star (X ω)) (μ[|A j]) / ε ^ 2) + μ.real A₀ := by
      gcongr with j _
      exact measureReal_mem_and_notMem_trueProbPredSet_le μ h_disj (hA j)
        hp_star_meas hp_star_Icc (h_picpi j) hε
    _ = ε⁻¹ ^ 2 * (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
          variance (fun ω ↦ p_star (X ω)) (μ[|A j])) +
        (1 - ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j))) := by
      rw [hA₀_mass, inv_pow, ← Finset.sum_div, div_eq_inv_mul]

/-- Conditional-expectation form of `\label{thm:tp}`: combines `marginal_coverage_true_prob`
with `isRegressionPICPI_trueProb_of_isPICPI` when `p*(X) = 𝔼[Y | X]` and `{[a j, b j]}` are
binary PICPIs for `(p(X), Y)`, deriving measurability, integrability, and `[0, 1]`-boundedness of
`p*(X)` from the binary assumption on `Y`. -/
theorem marginal_coverage_true_prob_of_condExp [Fintype ι] [MeasurableSpace 𝒳]
    [IsProbabilityMeasure μ] {a b : ι → ℝ}
    (h_disj : (Set.univ : Set ι).PairwiseDisjoint fun j : ι ↦ Set.Icc (a j) (b j))
    {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    (hp : Measurable p) (hX : Measurable X)
    (hY_meas : MeasurableSet {ω | Y ω = 1}) (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (h_tower : μ[Y | MeasurableSpace.comap X ‹_›] =ᵐ[μ] fun ω ↦ p_star (X ω))
    (h_picpi : ∀ j : ι, IsPICPI μ p X Y (Set.Icc (a j) (b j))) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε} ≤
      ε⁻¹ ^ 2 * (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
        variance (fun ω ↦ p_star (X ω)) (μ[|{ω | p (X ω) ∈ Set.Icc (a j) (b j)}])) +
      (1 - ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j))) := by
  have hY_int : Integrable Y μ := integrable_of_ae_binary μ hY_meas hY_binary
  have hmX : MeasurableSpace.comap X ‹_› ≤ (‹MeasurableSpace Ω› : MeasurableSpace Ω) :=
    hX.comap_le
  have hp_star_meas : AEMeasurable (fun ω ↦ p_star (X ω)) μ :=
    ((stronglyMeasurable_condExp (m := MeasurableSpace.comap X ‹_›) (μ := μ)
      (f := Y)).mono hmX).aemeasurable.congr h_tower
  have h0_le : ∀ᵐ ω ∂μ, (0 : ℝ) ≤ Y ω :=
    hY_binary.mono fun _ hω ↦ by rcases hω with h | h <;> linarith
  have h_le1 : ∀ᵐ ω ∂μ, Y ω ≤ (1 : ℝ) :=
    hY_binary.mono fun _ hω ↦ by rcases hω with h | h <;> linarith
  have h_cond_nonneg : (0 : Ω → ℝ) ≤ᵐ[μ] μ[Y | MeasurableSpace.comap X ‹_›] :=
    MeasureTheory.condExp_nonneg h0_le
  have h_cond_le_one : μ[Y | MeasurableSpace.comap X ‹_›] ≤ᵐ[μ] (1 : Ω → ℝ) := by
    have h_mono := MeasureTheory.condExp_mono (m := MeasurableSpace.comap X ‹_›)
      hY_int (integrable_const (1 : ℝ)) h_le1
    have h_one : μ[fun _ : Ω ↦ (1 : ℝ) | MeasurableSpace.comap X ‹_›] =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      Filter.EventuallyEq.of_eq (MeasureTheory.condExp_const hmX (1 : ℝ))
    exact h_mono.trans h_one.le
  have hp_star_Icc : ∀ᵐ ω ∂μ, p_star (X ω) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [h_tower, h_cond_nonneg, h_cond_le_one] with ω hω h0 h1
    exact ⟨hω ▸ h0, hω ▸ h1⟩
  exact marginal_coverage_true_prob μ h_disj (fun _ ↦ (hp measurableSet_Icc).preimage hX)
    hp_star_meas hp_star_Icc
    (fun j ↦ isRegressionPICPI_trueProb_of_isPICPI μ hp measurableSet_Icc hX
      hY_meas hY_binary h_tower (h_picpi j)) hε

/-- In-bin variance bound under uniform approximation error (`\label{sec:task_1}`): if
`|p*(X) - p(X)| ≤ η` almost everywhere on `A_j = {ω | p(X ω) ∈ [a_j, b_j]}`, then
`Var(p*(X) | p(X) ∈ [a_j, b_j]) ≤ (b_j - a_j + 2 * η)^2 / 4`. -/
theorem condVariance_trueProb_le_of_uniform_approx [IsFiniteMeasure μ]
    {a_j b_j η : ℝ} {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳}
    (hA : MeasurableSet {ω | p (X ω) ∈ Set.Icc a_j b_j})
    (hp_star_meas : AEMeasurable (fun ω ↦ p_star (X ω)) μ)
    (h_approx : ∀ᵐ ω ∂μ, |p_star (X ω) - p (X ω)| ≤ η) :
    variance (fun ω ↦ p_star (X ω)) (μ[|{ω | p (X ω) ∈ Set.Icc a_j b_j}]) ≤
      (b_j - a_j + 2 * η) ^ 2 / 4 := by
  set A_j := {ω | p (X ω) ∈ Set.Icc a_j b_j}
  by_cases hA0 : μ A_j = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hA0, variance_zero_measure]; positivity
  · have : IsProbabilityMeasure (μ[|A_j]) := ProbabilityTheory.cond_isProbabilityMeasure hA0
    have h_meas_cond : AEMeasurable (fun ω ↦ p_star (X ω)) (μ[|A_j]) :=
      hp_star_meas.mono_ac ProbabilityTheory.cond_absolutelyContinuous
    have h_bdd : ∀ᵐ ω ∂(μ[|A_j]), p_star (X ω) ∈ Set.Icc (a_j - η) (b_j + η) := by
      filter_upwards [ProbabilityTheory.ae_cond_mem hA,
        ProbabilityTheory.cond_absolutelyContinuous h_approx] with ω hωA hω_err
      have h_abs := abs_le.mp hω_err
      exact ⟨by linarith [hωA.1, h_abs.1], by linarith [hωA.2, h_abs.2]⟩
    calc variance (fun ω ↦ p_star (X ω)) (μ[|A_j])
      _ ≤ (((b_j + η) - (a_j - η)) / 2) ^ 2 :=
        ProbabilityTheory.variance_le_sq_of_bounded h_bdd h_meas_cond
      _ = (b_j - a_j + 2 * η) ^ 2 / 4 := by ring

/-- Marginal coverage corollary under uniform approximation error (`\label{sec:task_1}`): if
`|p*(X) - p(X)| ≤ η` almost everywhere, then
`ℙ(p*(X) ∉ C_tp(X; ε)) ≤ (1 / (4 * ε^2)) * ∑ j, m_j * (b_j - a_j + 2 * η)^2 + (1 - ∑ j, m_j)`. -/
theorem marginal_coverage_true_prob_of_uniform_approx [Fintype ι] [IsProbabilityMeasure μ]
    {a b : ι → ℝ}
    (h_disj : (Set.univ : Set ι).PairwiseDisjoint fun j : ι ↦ Set.Icc (a j) (b j))
    {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳}
    (hA : ∀ j : ι, MeasurableSet {ω | p (X ω) ∈ Set.Icc (a j) (b j)})
    (hp_star_meas : AEMeasurable (fun ω ↦ p_star (X ω)) μ)
    (hp_star_Icc : ∀ᵐ ω ∂μ, p_star (X ω) ∈ Set.Icc (0 : ℝ) 1)
    (h_picpi : ∀ j : ι, IsRegressionPICPI μ p X (fun ω ↦ p_star (X ω)) (Set.Icc (a j) (b j)))
    {η ε : ℝ} (hε : 0 < ε) (h_approx : ∀ᵐ ω ∂μ, |p_star (X ω) - p (X ω)| ≤ η) :
    μ.real {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε} ≤
      1 / (4 * ε ^ 2) * (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
        (b j - a j + 2 * η) ^ 2) +
      (1 - ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j))) := by
  refine (marginal_coverage_true_prob μ h_disj hA hp_star_meas hp_star_Icc h_picpi hε).trans ?_
  have h_sum : ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
      variance (fun ω ↦ p_star (X ω)) (μ[|{ω | p (X ω) ∈ Set.Icc (a j) (b j)}]) ≤
      ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) * ((b j - a j + 2 * η) ^ 2 / 4) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (condVariance_trueProb_le_of_uniform_approx μ (hA j) hp_star_meas h_approx)
      (predMass_nonneg μ p X _)
  have h_inv : ε⁻¹ ^ 2 * (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
      ((b j - a j + 2 * η) ^ 2 / 4)) =
      1 / (4 * ε ^ 2) * (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
        (b j - a j + 2 * η) ^ 2) := by simp_rw [← mul_div_assoc, ← Finset.sum_div]; ring
  linarith [mul_le_mul_of_nonneg_left h_sum (sq_nonneg ε⁻¹)]

/-- In-bin variance bound under Lipschitz sensitivity (`\label{sec:task_1}`): if
`|p*(x) - p*(x')| ≤ L * |p(x) - p(x')|` for all `x, x' : 𝒳` with `L ≥ 0`, then
`Var(p*(X) | p(X) ∈ [a_j, b_j]) ≤ L^2 * (b_j - a_j)^2 / 4`. -/
theorem condVariance_trueProb_le_of_lipschitz [IsFiniteMeasure μ]
    {a_j b_j L : ℝ} (hL : 0 ≤ L) {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳}
    (hA : MeasurableSet {ω | p (X ω) ∈ Set.Icc a_j b_j})
    (hp_star_meas : AEMeasurable (fun ω ↦ p_star (X ω)) μ)
    (h_lip : ∀ x x' : 𝒳, |p_star x - p_star x'| ≤ L * |p x - p x'|) :
    variance (fun ω ↦ p_star (X ω)) (μ[|{ω | p (X ω) ∈ Set.Icc a_j b_j}]) ≤
      L ^ 2 * (b_j - a_j) ^ 2 / 4 := by
  set A_j := {ω | p (X ω) ∈ Set.Icc a_j b_j}
  by_cases hA0 : μ A_j = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hA0, variance_zero_measure]; positivity
  · have : IsProbabilityMeasure (μ[|A_j]) := ProbabilityTheory.cond_isProbabilityMeasure hA0
    rcases MeasureTheory.nonempty_of_measure_ne_zero hA0 with ⟨ω₀, hω₀⟩
    set S_j : Set ℝ := p_star '' {x : 𝒳 | p x ∈ Set.Icc a_j b_j}
    have hS_bdd : BddBelow S_j := by
      refine ⟨p_star (X ω₀) - L * (b_j - a_j), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h_dist : |p x - p (X ω₀)| ≤ b_j - a_j :=
        abs_le.mpr ⟨by linarith [hx.1, hω₀.2], by linarith [hx.2, hω₀.1]⟩
      have h1 := (h_lip x (X ω₀)).trans (mul_le_mul_of_nonneg_left h_dist hL)
      linarith [(abs_le.mp h1).1]
    set c_j := sInf S_j
    have h_meas_cond : AEMeasurable (fun ω ↦ p_star (X ω)) (μ[|A_j]) :=
      hp_star_meas.mono_ac ProbabilityTheory.cond_absolutelyContinuous
    have h_bdd : ∀ᵐ ω ∂(μ[|A_j]), p_star (X ω) ∈ Set.Icc c_j (c_j + L * (b_j - a_j)) := by
      filter_upwards [ProbabilityTheory.ae_cond_mem hA] with ω hωA
      refine ⟨csInf_le hS_bdd ⟨X ω, hωA, rfl⟩, ?_⟩
      have h_le_c : p_star (X ω) - L * (b_j - a_j) ≤ c_j := by
        refine le_csInf ⟨p_star (X ω₀), X ω₀, hω₀, rfl⟩ ?_
        rintro _ ⟨x', hx', rfl⟩
        have h_dist : |p (X ω) - p x'| ≤ b_j - a_j :=
          abs_le.mpr ⟨by linarith [hωA.1, hx'.2], by linarith [hωA.2, hx'.1]⟩
        have h1 := (h_lip (X ω) x').trans (mul_le_mul_of_nonneg_left h_dist hL)
        linarith [(abs_le.mp h1).2]
      linarith
    calc variance (fun ω ↦ p_star (X ω)) (μ[|A_j])
      _ ≤ ((c_j + L * (b_j - a_j) - c_j) / 2) ^ 2 :=
        ProbabilityTheory.variance_le_sq_of_bounded h_bdd h_meas_cond
      _ = L ^ 2 * (b_j - a_j) ^ 2 / 4 := by ring

/-- Marginal coverage corollary under Lipschitz sensitivity (`\label{sec:task_1}`): if
`|p*(x) - p*(x')| ≤ L * |p(x) - p(x')|` for all `x, x' : 𝒳` with `L ≥ 0`, then
`ℙ(p*(X) ∉ C_tp(X; ε)) ≤ (L^2 / (4 * ε^2)) * ∑ j, m_j * (b_j - a_j)^2 + (1 - ∑ j, m_j)`. -/
theorem marginal_coverage_true_prob_of_lipschitz [Fintype ι] [IsProbabilityMeasure μ]
    {a b : ι → ℝ}
    (h_disj : (Set.univ : Set ι).PairwiseDisjoint fun j : ι ↦ Set.Icc (a j) (b j))
    {p p_star : 𝒳 → ℝ} {X : Ω → 𝒳}
    (hA : ∀ j : ι, MeasurableSet {ω | p (X ω) ∈ Set.Icc (a j) (b j)})
    (hp_star_meas : AEMeasurable (fun ω ↦ p_star (X ω)) μ)
    (hp_star_Icc : ∀ᵐ ω ∂μ, p_star (X ω) ∈ Set.Icc (0 : ℝ) 1)
    (h_picpi : ∀ j : ι, IsRegressionPICPI μ p X (fun ω ↦ p_star (X ω)) (Set.Icc (a j) (b j)))
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (h_lip : ∀ x x' : 𝒳, |p_star x - p_star x'| ≤ L * |p x - p x'|) :
    μ.real {ω | p_star (X ω) ∉ trueProbPredSet a b p (X ω) ε} ≤
      L ^ 2 / (4 * ε ^ 2) * (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
        (b j - a j) ^ 2) +
      (1 - ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j))) := by
  refine (marginal_coverage_true_prob μ h_disj hA hp_star_meas hp_star_Icc h_picpi hε).trans ?_
  have h_sum : ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
      variance (fun ω ↦ p_star (X ω)) (μ[|{ω | p (X ω) ∈ Set.Icc (a j) (b j)}]) ≤
      ∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) * (b j - a j) ^ 2 * (L ^ 2 / 4) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h_var := condVariance_trueProb_le_of_lipschitz μ hL (hA j) hp_star_meas h_lip
    have hm_nn := predMass_nonneg μ p X (Set.Icc (a j) (b j))
    nlinarith
  rw [← Finset.sum_mul] at h_sum
  have h_inv : ε⁻¹ ^ 2 * ((∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
      (b j - a j) ^ 2) * (L ^ 2 / 4)) =
      L ^ 2 / (4 * ε ^ 2) * (∑ j : ι, predMass μ p X (Set.Icc (a j) (b j)) *
        (b j - a j) ^ 2) := by ring
  linarith [mul_le_mul_of_nonneg_left h_sum (sq_nonneg ε⁻¹)]

end Task1

/-! ### Expected Calibration Error and Class-Conditional Metrics (`\label{app:metrics}`) -/

section Metrics

variable {𝒳 G : Type*}

/-- The evaluation index subset `A_j = {i : Fin n | C_hat (x i) = I j}` of test points assigned to
reported interval `I j = (ℓ_j, u_j)` (`\label{app:metrics}`). -/
def assignedEvalIndices {n M : ℕ} (C_hat : 𝒳 → ℝ × ℝ) (x : Fin n → 𝒳)
    (I : Fin M → ℝ × ℝ) (j : Fin M) : Finset (Fin n) :=
  let _ := Classical.decPred fun i : Fin n ↦ C_hat (x i) = I j
  (Finset.univ : Finset (Fin n)).filter fun i ↦ C_hat (x i) = I j

/-- Expected Calibration Error relative to interval midpoints (`\label{app:metrics}`):
`ECE_mid = (1 / M) * ∑_{j=1}^M | (1 / |A_j|) * ∑_{i ∈ A_j} p*(X_i) - (ℓ_j + u_j) / 2 |`. -/
def eceMid {n M : ℕ} (p_star : 𝒳 → ℝ) (C_hat : 𝒳 → ℝ × ℝ) (x : Fin n → 𝒳)
    (I : Fin M → ℝ × ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M,
    let A_j := assignedEvalIndices C_hat x I j
    |(∑ i ∈ A_j, p_star (x i)) / (A_j.card : ℝ) - ((I j).1 + (I j).2) / 2|

/-- Expected Calibration Error relative to predictions (`\label{app:metrics}`):
`ECE_pred = (1 / M) * ∑_{j=1}^M | (1 / |A_j|) * ∑_{i ∈ A_j} p*(X_i) -
  (1 / |A_j|) * ∑_{i ∈ A_j} p(X_i) |`. -/
def ecePred {n M : ℕ} (p_star p : 𝒳 → ℝ) (C_hat : 𝒳 → ℝ × ℝ) (x : Fin n → 𝒳)
    (I : Fin M → ℝ × ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M,
    let A_j := assignedEvalIndices C_hat x I j
    |(∑ i ∈ A_j, p_star (x i)) / (A_j.card : ℝ) - (∑ i ∈ A_j, p (x i)) / (A_j.card : ℝ)|

@[simp]
lemma eceMid_nonneg {n M : ℕ} (p_star : 𝒳 → ℝ) (C_hat : 𝒳 → ℝ × ℝ) (x : Fin n → 𝒳)
    (I : Fin M → ℝ × ℝ) : 0 ≤ eceMid p_star C_hat x I :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp]
lemma ecePred_nonneg {n M : ℕ} (p_star p : 𝒳 → ℝ) (C_hat : 𝒳 → ℝ × ℝ) (x : Fin n → 𝒳)
    (I : Fin M → ℝ × ℝ) : 0 ≤ ecePred p_star p C_hat x I :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp]
lemma ecePred_self_eq_zero {n M : ℕ} (p : 𝒳 → ℝ) (C_hat : 𝒳 → ℝ × ℝ) (x : Fin n → 𝒳)
    (I : Fin M → ℝ × ℝ) : ecePred p p C_hat x I = 0 := by unfold ecePred; simp

/-- Triangle-inequality comparison between `eceMid` and `ecePred`: their difference is bounded by
the average distance between the within-bin prediction mean and the interval midpoint. -/
theorem abs_eceMid_sub_ecePred_le {n M : ℕ} (p_star p : 𝒳 → ℝ) (C_hat : 𝒳 → ℝ × ℝ)
    (x : Fin n → 𝒳) (I : Fin M → ℝ × ℝ) :
    |eceMid p_star C_hat x I - ecePred p_star p C_hat x I| ≤
      (1 / (M : ℝ)) * ∑ j : Fin M,
        let A_j := assignedEvalIndices C_hat x I j
        |(∑ i ∈ A_j, p (x i)) / (A_j.card : ℝ) - ((I j).1 + (I j).2) / 2| := by
  unfold eceMid ecePred
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (M : ℝ))]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  set A_j := assignedEvalIndices C_hat x I j
  set a := (∑ i ∈ A_j, p_star (x i)) / (A_j.card : ℝ)
  set b := ((I j).1 + (I j).2) / 2
  set c := (∑ i ∈ A_j, p (x i)) / (A_j.card : ℝ)
  have h1 : |a - b| - |a - c| ≤ |(a - b) - (a - c)| := abs_sub_abs_le_abs_sub (a - b) (a - c)
  have h2 : |a - c| - |a - b| ≤ |(a - c) - (a - b)| := abs_sub_abs_le_abs_sub (a - c) (a - b)
  have h_eq1 : (a - b) - (a - c) = c - b := by ring
  have h_eq2 : (a - c) - (a - b) = -(c - b) := by ring
  rw [h_eq1] at h1; rw [h_eq2, abs_neg] at h2
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Empirical weighted class-conditional miscoverage error (`\label{app:metrics}`) for a label-set
predictor `C : 𝒳 → Finset G` evaluated on points `x : Fin n → 𝒳` with class-conditional weights
`q_g : 𝒳 → ℝ`: `(∑ i, q_g(x_i) · 1(g ∉ C(x_i))) / (∑ i, q_g(x_i))`. -/
def empiricalClassCondError {n : ℕ} [DecidableEq G] (q_g : 𝒳 → ℝ) (C : 𝒳 → Finset G)
    (x : Fin n → 𝒳) (g : G) : ℝ :=
  (∑ i : Fin n, if g ∈ C (x i) then (0 : ℝ) else q_g (x i)) / (∑ i : Fin n, q_g (x i))

lemma empiricalClassCondError_def {n : ℕ} [DecidableEq G] (q_g : 𝒳 → ℝ) (C : 𝒳 → Finset G)
    (x : Fin n → 𝒳) (g : G) :
    empiricalClassCondError q_g C x g =
      (∑ i : Fin n, if g ∈ C (x i) then (0 : ℝ) else q_g (x i)) / (∑ i : Fin n, q_g (x i)) :=
  rfl

lemma empiricalClassCondError_nonneg {n : ℕ} [DecidableEq G] {q_g : 𝒳 → ℝ} {x : Fin n → 𝒳}
    (hq : ∀ i : Fin n, 0 ≤ q_g (x i)) (C : 𝒳 → Finset G) (g : G) :
    0 ≤ empiricalClassCondError q_g C x g := by
  rw [empiricalClassCondError_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ hq i)
  split_ifs
  · exact le_rfl
  · exact hq i

lemma empiricalClassCondError_le_one {n : ℕ} [DecidableEq G] {q_g : 𝒳 → ℝ} {x : Fin n → 𝒳}
    (hq : ∀ i : Fin n, 0 ≤ q_g (x i)) (C : 𝒳 → Finset G) (g : G) :
    empiricalClassCondError q_g C x g ≤ 1 := by
  rw [empiricalClassCondError_def]
  have hden : 0 ≤ ∑ i : Fin n, q_g (x i) := Finset.sum_nonneg fun i _ ↦ hq i
  have hnum_le : ∑ i : Fin n, (if g ∈ C (x i) then (0 : ℝ) else q_g (x i)) ≤
      ∑ i : Fin n, q_g (x i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact hq i
    · exact le_rfl
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr hnum_le

end Metrics

end Papers.arxiv_2609_25388
