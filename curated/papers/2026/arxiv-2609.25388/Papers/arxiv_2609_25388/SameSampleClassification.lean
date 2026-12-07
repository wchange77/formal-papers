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

public import Papers.arxiv_2609_25388.PopulationValidity
public import Papers.arxiv_2609_25388.Classification

/-!
# Same-Sample Feasible Multiclass Certificate and End-to-End Pipeline

This module formalizes the empirically feasible same-sample multiclass certificate and uniform
concentration theorem (Theorem 4.5, Appendix A) of `arXiv:2609.25388v2`:

- **Empirical confidence bounds (Section 4.2)**: `totalCandidates`, `empiricalMass`,
  `empiricalPrior`, `massRadius`, `priorRadius`, `lowerMassBound`, `lowerPriorBound`,
  `upperPriorBound`, `empiricalGammaUp`, `empiricalGammaLow`, and `empiricalGammaCert`
  ($\widehat{\Gamma}_g(S_g)$).
- **Certificate dominance and uniform concentration (Appendix A, proof of Theorem 4.5)**:
  `gammaCert_le_empiricalGammaCert`, `measureReal_exists_empiricalMass_sub_gt_le`, and
  `measureReal_exists_empiricalPrior_sub_gt_le`.
- **Same-sample validity (Theorem 4.5)**: `multiclass_same_sample_certificate_valid` (for general
  data-dependent disjoint interval sets `ℐ_hat : Ω → G → Finset (ℝ × ℝ)`), empirical optimal
  selection `empiricalCertifiedFeasibleSubsets` / `empiricalOptimalClassSubset` /
  `empiricalOptimalMulticlassPredSet` with feasibility corollary
  `multiclass_same_sample_optimal_coverage_valid`, and the end-to-end calibration-to-inference
  pipeline theorem `multiclass_same_sample_algorithm_valid` instantiated on
  `disjointCalibration l (calibrationPopulationBoundary ...)`.

## Main declarations

- `Papers.arxiv_2609_25388.empiricalGammaCert`: empirical two-sided miscoverage certificate.
- `Papers.arxiv_2609_25388.gammaCert_le_empiricalGammaCert`: dominance on the good event.
- `Papers.arxiv_2609_25388.empiricalOptimalClassSubset`,
  `Papers.arxiv_2609_25388.empiricalOptimalMulticlassPredSet`: empirical optimal subset rule.
- `Papers.arxiv_2609_25388.multiclass_same_sample_certificate_valid`,
  `Papers.arxiv_2609_25388.multiclass_same_sample_optimal_coverage_valid`,
  `Papers.arxiv_2609_25388.multiclass_same_sample_algorithm_valid`: same-sample guarantees.

## Source correspondence

- `sections/5-conformal_classification.tex` &
  `sections/proofs/proofs_5-conformal/proof_thm_mc_same_sample.tex`:
  Theorem 4.5 and its Appendix A proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

section SameSampleClassification

variable {Ω 𝒳 G : Type*}

/-- Total number of candidate intervals `N_cand = ∑_{g : G} |𝒜_g|` searched across all classes
(`\label{sec:task_2}`). -/
def totalCandidates [Fintype G] (𝒜 : G → Finset (ℝ × ℝ)) : ℕ :=
  ∑ g : G, (𝒜 g).card

lemma totalCandidates_def [Fintype G] (𝒜 : G → Finset (ℝ × ℝ)) :
    totalCandidates 𝒜 = ∑ g : G, (𝒜 g).card := rfl

/-- Empirical interval mass `m̂_g(I) = (1 / n) * ∑_{k=1}^n 1(p_g(x_k) ∈ I)` on a calibration
sample `x : Fin n → 𝒳` (`\label{sec:task_2}`). -/
def empiricalMass {n : ℕ} (p_g : 𝒳 → ℝ) (x : Fin n → 𝒳) (I : Set ℝ) : ℝ :=
  (empiricalCount p_g x I : ℝ) / (n : ℝ)

lemma empiricalMass_def {n : ℕ} (p_g : 𝒳 → ℝ) (x : Fin n → 𝒳) (I : Set ℝ) :
    empiricalMass p_g x I = (empiricalCount p_g x I : ℝ) / (n : ℝ) := rfl

/-- Empirical class prior `π̂_g = (1 / n) * ∑_{k=1}^n 1(y_k = g)` on a calibration sample
`y : Fin n → G` (`\label{sec:task_2}`). -/
def empiricalPrior {n : ℕ} (y : Fin n → G) (g : G) : ℝ :=
  let _ := Classical.decPred fun k : Fin n ↦ y k = g
  (((Finset.univ : Finset (Fin n)).filter fun k ↦ y k = g).card : ℝ) / (n : ℝ)

lemma empiricalPrior_def {n : ℕ} (y : Fin n → G) (g : G) :
    empiricalPrior y g =
      (let _ := Classical.decPred fun k : Fin n ↦ y k = g
      (((Finset.univ : Finset (Fin n)).filter fun k ↦ y k = g).card : ℝ) / (n : ℝ)) := rfl

/-- Uniform Hoeffding concentration radius `ε_m = √(log(2 * N_cand / δ_m) / (2 * n))` for
interval masses (`\label{sec:task_2}`). -/
def massRadius (N_cand n : ℕ) (δ_m : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 * (N_cand : ℝ) / δ_m) / (2 * (n : ℝ)))

/-- Uniform Hoeffding concentration radius `ε_π = √(log(2 * G / δ_π) / (2 * n))` for class
priors (`\label{sec:task_2}`). -/
def priorRadius (numClass n : ℕ) (δ_π : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 * (numClass : ℝ) / δ_π) / (2 * (n : ℝ)))

/-- Lower confidence bound `m_low = max(0, m̂ - ε_m)` on an interval mass
(`\label{sec:task_2}`). -/
def lowerMassBound (m_hat ε_m : ℝ) : ℝ :=
  max 0 (m_hat - ε_m)

/-- Lower confidence bound `π_low = max(0, π̂ - ε_π)` on a class prior
(`\label{sec:task_2}`). -/
def lowerPriorBound (π_hat ε_π : ℝ) : ℝ :=
  max 0 (π_hat - ε_π)

/-- Upper confidence bound `π_high = min(1, π̂ + ε_π)` on a class prior
(`\label{sec:task_2}`). -/
def upperPriorBound (π_hat ε_π : ℝ) : ℝ :=
  min 1 (π_hat + ε_π)

/-- Empirical upper-endpoint certificate `Γ̂_g^up(S_g)` when `π_low > 0`
(`\label{sec:task_2}`). -/
def empiricalGammaUp {ι₀ : Type*} [Fintype ι₀]
    (m_low b_hat : ι₀ → ℝ) (π_low : ℝ) (S : Finset ι₀) : ℝ :=
  let _ := Classical.decEq ι₀
  (1 - ∑ j ∈ S, m_low j - ∑ j ∈ Sᶜ, (1 - b_hat j) * m_low j) / π_low

/-- Empirical lower-endpoint certificate `Γ̂_g^low(S_g)` (`\label{sec:task_2}`). -/
def empiricalGammaLow {ι₀ : Type*}
    (m_low a_hat : ι₀ → ℝ) (π_high : ℝ) (S : Finset ι₀) : ℝ :=
  1 - (∑ j ∈ S, a_hat j * m_low j) / π_high

/-- Empirical two-sided miscoverage certificate `Γ̂_g(S_g)` (`\label{sec:task_2}`):
when `0 < π_low`, equals `min(Γ̂_g^up(S_g), Γ̂_g^low(S_g))`; when `π_low ≤ 0` (where
`Γ̂_g^up(S_g) = +∞`), equals `Γ̂_g^low(S_g)`. -/
def empiricalGammaCert {ι₀ : Type*} [Fintype ι₀]
    (m_low a_hat b_hat : ι₀ → ℝ) (π_low π_high : ℝ) (S : Finset ι₀) : ℝ :=
  if 0 < π_low then
    min (empiricalGammaUp m_low b_hat π_low S) (empiricalGammaLow m_low a_hat π_high S)
  else
    empiricalGammaLow m_low a_hat π_high S

/-- Finite collection of empirically certified feasible index subsets `{S : Γ̂(S) ≤ α}`
(`\label{sec:task_2}`). -/
def empiricalCertifiedFeasibleSubsets {ι₀ : Type*} [Fintype ι₀]
    (m_low a_hat b_hat : ι₀ → ℝ) (π_low π_high α : ℝ) : Finset (Finset ι₀) :=
  let _ := Classical.decPred fun S : Finset ι₀ ↦
    empiricalGammaCert m_low a_hat b_hat π_low π_high S ≤ α
  Finset.univ.filter fun S ↦ empiricalGammaCert m_low a_hat b_hat π_low π_high S ≤ α

lemma mem_empiricalCertifiedFeasibleSubsets_iff {ι₀ : Type*} [Fintype ι₀]
    {m_low a_hat b_hat : ι₀ → ℝ} {π_low π_high α : ℝ} {S : Finset ι₀} :
    S ∈ empiricalCertifiedFeasibleSubsets m_low a_hat b_hat π_low π_high α ↔
      empiricalGammaCert m_low a_hat b_hat π_low π_high S ≤ α := by
  classical simp [empiricalCertifiedFeasibleSubsets]

/-- Empirically feasible optimal subset `Ŝ_g*(α_g)` minimizing the empirical retained mass
`∑_{j ∈ S} m̂_{g, j}` subject to `Γ̂_g(S) ≤ α_g` (falling back to `Finset.univ` if infeasible). -/
def empiricalOptimalClassSubset {ι₀ : Type*} [Fintype ι₀]
    (m_hat m_low a_hat b_hat : ι₀ → ℝ) (π_low π_high α : ℝ) : Finset ι₀ :=
  let _ := Classical.decPred fun _ : Unit ↦
    (empiricalCertifiedFeasibleSubsets m_low a_hat b_hat π_low π_high α).Nonempty
  if h : (empiricalCertifiedFeasibleSubsets m_low a_hat b_hat π_low π_high α).Nonempty then
    Classical.choose
      ((empiricalCertifiedFeasibleSubsets m_low a_hat b_hat π_low π_high α).exists_minimalFor
        (fun S ↦ ∑ j ∈ S, m_hat j) h)
  else Finset.univ

lemma empiricalOptimalClassSubset_mem_and_min {ι₀ : Type*} [Fintype ι₀]
    {m_hat m_low a_hat b_hat : ι₀ → ℝ} {π_low π_high α : ℝ}
    (h : (empiricalCertifiedFeasibleSubsets m_low a_hat b_hat π_low π_high α).Nonempty) :
    empiricalGammaCert m_low a_hat b_hat π_low π_high
        (empiricalOptimalClassSubset m_hat m_low a_hat b_hat π_low π_high α) ≤ α ∧
      ∀ S : Finset ι₀, empiricalGammaCert m_low a_hat b_hat π_low π_high S ≤ α →
        ∑ j ∈ empiricalOptimalClassSubset m_hat m_low a_hat b_hat π_low π_high α, m_hat j ≤
          ∑ j ∈ S, m_hat j := by
  classical
  unfold empiricalOptimalClassSubset
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hspec := Classical.choose_spec
    ((empiricalCertifiedFeasibleSubsets m_low a_hat b_hat π_low π_high α).exists_minimalFor
      (fun S ↦ ∑ j ∈ S, m_hat j) h)
  refine ⟨mem_empiricalCertifiedFeasibleSubsets_iff.mp hspec.1, fun S hS ↦ ?_⟩
  by_contra! hlt
  exact not_le_of_gt hlt (hspec.2 (mem_empiricalCertifiedFeasibleSubsets_iff.mpr hS) hlt.le)

/-- Empirically feasible multiclass prediction set `Ĉ_mc*(x; α)` (`\label{sec:task_2}`):
collects all classes `g : G` whose prediction `p g x` falls in the union of intervals indexed by
`empiricalOptimalClassSubset`. -/
def empiricalOptimalMulticlassPredSet [Fintype G] (ℐ_hat : G → Finset (ℝ × ℝ))
    (p : G → 𝒳 → ℝ) (m_hat m_low : ∀ g : G, ↥(ℐ_hat g) → ℝ)
    (π_low π_high α : G → ℝ) (x : 𝒳) : Finset G :=
  multiclassPredSet (ι := fun g ↦ ↥(ℐ_hat g)) p (fun _ j ↦ j.1.1) (fun _ j ↦ j.1.2)
    (fun g ↦ empiricalOptimalClassSubset (m_hat g) (m_low g) (fun j ↦ j.1.1) (fun j ↦ j.1.2)
      (π_low g) (π_high g) (α g))
    x

/-- Certificate dominance on the concentration event (`\label{proof_thm:mc_same_sample}`):
whenever `0 ≤ m_low j ≤ m_pop j`, `∑ j, m_pop j ≤ 1`, `0 ≤ a_hat j`, `b_hat j ∈ [0, 1]`, and
`π_low ≤ π₀ ≤ π_high` with `0 < π₀`, the population certificate `gammaCert m_pop a_hat b_hat π₀ S`
is bounded above by `empiricalGammaCert m_low a_hat b_hat π_low π_high S`. -/
theorem gammaCert_le_empiricalGammaCert {ι₀ : Type*} [Fintype ι₀]
    {m_pop m_low a_hat b_hat : ι₀ → ℝ} {π₀ π_low π_high : ℝ} (S : Finset ι₀)
    (hm_nonneg : ∀ j : ι₀, 0 ≤ m_low j)
    (hm_le : ∀ j : ι₀, m_low j ≤ m_pop j)
    (hm_sum : ∑ j : ι₀, m_pop j ≤ 1)
    (ha : ∀ j : ι₀, 0 ≤ a_hat j)
    (hb : ∀ j : ι₀, b_hat j ∈ Set.Icc (0 : ℝ) 1)
    (hπ_pos : 0 < π₀) (hπ_low : π_low ≤ π₀) (hπ_high : π₀ ≤ π_high) :
    gammaCert m_pop a_hat b_hat π₀ S ≤
      empiricalGammaCert m_low a_hat b_hat π_low π_high S := by
  classical
  have h_low_le : gammaLow m_pop a_hat π₀ S ≤ empiricalGammaLow m_low a_hat π_high S := by
    rw [gammaLow_def]
    unfold empiricalGammaLow
    have h_sum_le : ∑ j ∈ S, a_hat j * m_low j ≤ ∑ j ∈ S, m_pop j * a_hat j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm (m_pop j)]
      exact mul_le_mul_of_nonneg_left (hm_le j) (ha j)
    have h_div : (∑ j ∈ S, a_hat j * m_low j) / π_high ≤
        (∑ j ∈ S, m_pop j * a_hat j) / π₀ :=
      div_le_div₀ (Finset.sum_nonneg fun j _ ↦
        mul_nonneg ((hm_nonneg j).trans (hm_le j)) (ha j)) h_sum_le hπ_pos hπ_high
    linarith
  unfold empiricalGammaCert
  split_ifs with hπ_low_pos
  · refine le_min ?_ ((min_le_right _ _).trans h_low_le)
    refine (min_le_left _ _).trans ?_
    rw [gammaUp_def, uncoveredMass_def]
    unfold empiricalGammaUp
    dsimp only
    have h_split : ∑ j : ι₀, m_pop j = (∑ j ∈ S, m_pop j) + ∑ j ∈ Sᶜ, m_pop j := by
      rw [Finset.sum_add_sum_compl]
    have h_id : 1 - ∑ j : ι₀, m_pop j + ∑ j ∈ Sᶜ, m_pop j * b_hat j =
        1 - ∑ j ∈ S, m_pop j - ∑ j ∈ Sᶜ, (1 - b_hat j) * m_pop j := by
      have h_compl : ∑ j ∈ Sᶜ, (1 - b_hat j) * m_pop j =
          (∑ j ∈ Sᶜ, m_pop j) - ∑ j ∈ Sᶜ, m_pop j * b_hat j := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_comm (b_hat _)]
      linarith
    have h_S_le : ∑ j ∈ S, m_low j ≤ ∑ j ∈ S, m_pop j :=
      Finset.sum_le_sum fun j _ ↦ hm_le j
    have h_Sc_le : ∑ j ∈ Sᶜ, (1 - b_hat j) * m_low j ≤ ∑ j ∈ Sᶜ, (1 - b_hat j) * m_pop j :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hm_le j) (sub_nonneg.mpr (hb j).2)
    have h_num_le : 1 - ∑ j : ι₀, m_pop j + ∑ j ∈ Sᶜ, m_pop j * b_hat j ≤
        1 - ∑ j ∈ S, m_low j - ∑ j ∈ Sᶜ, (1 - b_hat j) * m_low j := by
      linarith
    have h_compl_nn : 0 ≤ ∑ j ∈ Sᶜ, m_pop j * b_hat j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hm_nonneg j).trans (hm_le j)) (hb j).1
    have h_num_nn : 0 ≤ 1 - ∑ j ∈ S, m_low j - ∑ j ∈ Sᶜ, (1 - b_hat j) * m_low j := by
      linarith
    calc (1 - ∑ j : ι₀, m_pop j + ∑ j ∈ Sᶜ, m_pop j * b_hat j) / π₀
      _ ≤ (1 - ∑ j ∈ S, m_low j - ∑ j ∈ Sᶜ, (1 - b_hat j) * m_low j) / π₀ :=
        div_le_div_of_nonneg_right h_num_le hπ_pos.le
      _ ≤ (1 - ∑ j ∈ S, m_low j - ∑ j ∈ Sᶜ, (1 - b_hat j) * m_low j) / π_low :=
        div_le_div_of_nonneg_left h_num_nn hπ_low_pos hπ_low
  · exact (min_le_right _ _).trans h_low_le

variable [MeasurableSpace Ω] (μ : Measure Ω)

/-- Single-event two-sided Hoeffding inequality for empirical frequencies of i.i.d. indicators:
derived by specializing `measureReal_count_ge_and_abs_sub_condOutcomeMean_ge_le` to
`I = Set.univ`. -/
private lemma measureReal_abs_indicator_mean_sub_gt_le
    {n : ℕ} (hn : 0 < n) [IsProbabilityMeasure μ]
    {Y_ind : Ω → ℝ} {Y_sample_ind : Fin n → Ω → ℝ}
    (hY_meas : Measurable Y_ind) (h_sample_meas : ∀ k, Measurable (Y_sample_ind k))
    (h_indep : iIndepFun Y_sample_ind μ)
    (h_ident : ∀ k, IdentDistrib (Y_sample_ind k) Y_ind μ μ)
    (hY_Icc : ∀ᵐ ω ∂μ, Y_ind ω ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε < |(∑ k : Fin n, Y_sample_ind k ω) / (n : ℝ) - ∫ ω', Y_ind ω' ∂μ|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  let p0 : Unit → ℝ := fun _ ↦ 0
  let X0 : Ω → Unit := fun _ ↦ ()
  let X_s : Fin n → Ω → Unit := fun _ _ ↦ ()
  have h_count : ∀ ω : Ω, empiricalCount p0 (fun k ↦ X_s k ω) Set.univ = n :=
    fun _ ↦ by rw [empiricalCount_univ]
  have h_sum : ∀ ω : Ω,
      empiricalLabelSum p0 (fun k ↦ X_s k ω) (fun k ↦ Y_sample_ind k ω) Set.univ =
        ∑ k : Fin n, Y_sample_ind k ω := fun _ ↦ by rw [empiricalLabelSum_univ]
  have h_mean : ∀ ω : Ω,
      empiricalLabelMean p0 (fun k ↦ X_s k ω) (fun k ↦ Y_sample_ind k ω) Set.univ =
        (∑ k : Fin n, Y_sample_ind k ω) / (n : ℝ) :=
    fun ω ↦ by rw [empiricalLabelMean_def, h_sum ω, h_count ω]
  have h_condMean : condOutcomeMean μ p0 X0 Y_ind Set.univ = ∫ ω', Y_ind ω' ∂μ := by
    rw [condOutcomeMean_def]
    have h_univ : {ω : Ω | p0 (X0 ω) ∈ (Set.univ : Set ℝ)} = Set.univ := by ext; simp
    rw [h_univ, ProbabilityTheory.cond_univ]
  have h_indep_pair : iIndepFun (fun k ω ↦ (X_s k ω, Y_sample_ind k ω)) μ :=
    h_indep.comp (fun _ y ↦ ((), y)) (fun _ ↦ measurable_const.prodMk measurable_id)
  have h_ident_pair : ∀ k, IdentDistrib (fun ω ↦ (X_s k ω, Y_sample_ind k ω))
      (fun ω ↦ (X0 ω, Y_ind ω)) μ μ :=
    fun k ↦ (h_ident k).comp (measurable_const.prodMk measurable_id)
  have h_hoeff := measureReal_count_ge_and_abs_sub_condOutcomeMean_ge_le
    (μ := μ) (p := p0) (X := X0) (Y := Y_ind) (X_sample := X_s) (Y_sample := Y_sample_ind)
    (I := Set.univ) measurable_const MeasurableSet.univ
    (measurable_const.prodMk hY_meas) (fun k ↦ measurable_const.prodMk (h_sample_meas k))
    h_indep_pair h_ident_pair hY_Icc (Nat.cast_pos.mpr hn) hε
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans h_hoeff
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [h_count ω, h_mean ω, h_condMean]
  exact ⟨le_rfl, hω.le⟩

/-- Uniform concentration of empirical interval masses (`\label{proof_thm:mc_same_sample}`):
with probability at least `1 - δ_m`, every candidate interval `ab ∈ 𝒜 g` across all classes `g : G`
satisfies `|empiricalMass (p g) (X_sample · ω) [ab.1, ab.2] - predMass μ (p g) X [ab.1, ab.2]| ≤
massRadius (totalCandidates 𝒜) n δ_m`. -/
theorem measureReal_exists_empiricalMass_sub_gt_le [Fintype G] [MeasurableSpace 𝒳]
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {p : G → 𝒳 → ℝ} {X : Ω → 𝒳} {X_sample : Fin n → Ω → 𝒳}
    (hp : ∀ g : G, Measurable (p g)) (hX : Measurable X)
    (hX_sample : ∀ k : Fin n, Measurable (X_sample k))
    (h_indep : iIndepFun X_sample μ)
    (h_ident : ∀ k : Fin n, IdentDistrib (X_sample k) X μ μ)
    (𝒜 : G → Finset (ℝ × ℝ)) (hN_cand : 0 < totalCandidates 𝒜)
    {δ_m : ℝ} (hδ_pos : 0 < δ_m) (hδ_le : δ_m ≤ 2 * (totalCandidates 𝒜 : ℝ)) :
    μ.real {ω | ∃ g : G, ∃ ab ∈ 𝒜 g,
      massRadius (totalCandidates 𝒜) n δ_m <
        |empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) -
          predMass μ (p g) X (Set.Icc ab.1 ab.2)|} ≤ δ_m := by
  classical
  set N_cand := totalCandidates 𝒜
  set ε_m := massRadius N_cand n δ_m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < N_cand := Nat.cast_pos.mpr hN_cand
  have h_log_nn : 0 ≤ Real.log (2 * (N_cand : ℝ) / δ_m) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_le)
  have h_exp : 2 * Real.exp (-2 * (n : ℝ) * ε_m ^ 2) = δ_m / (N_cand : ℝ) := by
    dsimp [ε_m, massRadius]
    rw [Real.sq_sqrt (div_nonneg h_log_nn (by positivity))]
    have h_alg : -2 * (n : ℝ) * (Real.log (2 * (N_cand : ℝ) / δ_m) / (2 * (n : ℝ))) =
        -Real.log (2 * (N_cand : ℝ) / δ_m) := by field_simp [hn_pos.ne']
    rw [h_alg, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ_pos), inv_div]
    ring
  let Bad : G → ℝ × ℝ → Set Ω := fun g ab ↦
    {ω | ε_m < |empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) -
      predMass μ (p g) X (Set.Icc ab.1 ab.2)|}
  have h_single : ∀ (g : G) (ab : ℝ × ℝ), μ.real (Bad g ab) ≤ δ_m / (N_cand : ℝ) := by
    intro g ab
    set I := Set.Icc ab.1 ab.2
    let φ : 𝒳 → ℝ := fun x ↦ I.indicator (fun _ ↦ (1 : ℝ)) (p g x)
    have hφ_meas : Measurable φ := measurable_const.indicator ((hp g) measurableSet_Icc)
    have h_mean_eq : ∀ ω : Ω, (∑ k : Fin n, φ (X_sample k ω)) / (n : ℝ) =
        empiricalMass (p g) (fun k ↦ X_sample k ω) I :=
      fun _ ↦ by rw [empiricalMass_def, empiricalCount_eq_sum_indicator]
    have h_int_eq : ∫ ω', φ (X ω') ∂μ = predMass μ (p g) X I := by
      change ∫ ω', ({ω' | p g (X ω') ∈ I} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω' ∂μ =
        predMass μ (p g) X I
      exact integral_indicator_one (((hp g) measurableSet_Icc).preimage hX)
    have h_Icc : ∀ᵐ ω' ∂μ, φ (X ω') ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall fun ω' ↦ by by_cases h : p g (X ω') ∈ I <;> simp [φ, h]
    have h_bound := measureReal_abs_indicator_mean_sub_gt_le μ hn (ε := ε_m)
      (hφ_meas.comp hX) (fun k ↦ hφ_meas.comp (hX_sample k))
      (h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas))
      (fun k ↦ (h_ident k).comp hφ_meas) h_Icc (Real.sqrt_nonneg _)
    dsimp only [Function.comp] at h_bound
    simp_rw [h_mean_eq, h_int_eq] at h_bound
    exact h_bound.trans_eq h_exp
  have h_sub : {ω | ∃ g : G, ∃ ab ∈ 𝒜 g,
      ε_m < |empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) -
        predMass μ (p g) X (Set.Icc ab.1 ab.2)|} ⊆
      ⋃ g ∈ (Finset.univ : Finset G), ⋃ ab ∈ 𝒜 g, Bad g ab :=
    fun _ ⟨g, ab, hab, hω⟩ ↦ Set.mem_biUnion (Finset.mem_univ g) (Set.mem_biUnion hab hω)
  calc μ.real {ω | ∃ g : G, ∃ ab ∈ 𝒜 g,
        ε_m < |empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) -
          predMass μ (p g) X (Set.Icc ab.1 ab.2)|}
    _ ≤ μ.real (⋃ g ∈ (Finset.univ : Finset G), ⋃ ab ∈ 𝒜 g, Bad g ab) :=
      measureReal_mono h_sub (measure_ne_top μ _)
    _ ≤ ∑ g : G, μ.real (⋃ ab ∈ 𝒜 g, Bad g ab) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ g : G, ∑ ab ∈ 𝒜 g, μ.real (Bad g ab) :=
      Finset.sum_le_sum fun g _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ g : G, ∑ _ab ∈ 𝒜 g, (δ_m / (N_cand : ℝ)) :=
      Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun ab _ ↦ h_single g ab
    _ = (N_cand : ℝ) * (δ_m / (N_cand : ℝ)) := by simp [N_cand, totalCandidates, Finset.sum_mul]
    _ = δ_m := mul_div_cancel₀ _ hN_pos.ne'

/-- Uniform concentration of empirical class priors (`\label{proof_thm:mc_same_sample}`):
with probability at least `1 - δ_π`, every class `g : G` satisfies
`|empiricalPrior (Y_sample · ω) g - classPrior μ Y g| ≤ priorRadius (Fintype.card G) n δ_π`. -/
theorem measureReal_exists_empiricalPrior_sub_gt_le [Fintype G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {Y : Ω → G} {Y_sample : Fin n → Ω → G}
    (hY : Measurable Y) (hY_sample : ∀ k : Fin n, Measurable (Y_sample k))
    (h_indep : iIndepFun Y_sample μ)
    (h_ident : ∀ k : Fin n, IdentDistrib (Y_sample k) Y μ μ)
    {δ_π : ℝ} (hδ_pos : 0 < δ_π) (hδ_le : δ_π ≤ 2 * (Fintype.card G : ℝ)) :
    μ.real {ω | ∃ g : G,
      priorRadius (Fintype.card G) n δ_π <
        |empiricalPrior (fun k ↦ Y_sample k ω) g - classPrior μ Y g|} ≤ δ_π := by
  classical
  set ε_π := priorRadius (Fintype.card G) n δ_π
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have h_log_nn : 0 ≤ Real.log (2 * (Fintype.card G : ℝ) / δ_π) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_le)
  have h_exp : 2 * Real.exp (-2 * (n : ℝ) * ε_π ^ 2) = δ_π / (Fintype.card G : ℝ) := by
    dsimp [ε_π, priorRadius]
    rw [Real.sq_sqrt (div_nonneg h_log_nn (by positivity))]
    have h_alg : -2 * (n : ℝ) * (Real.log (2 * (Fintype.card G : ℝ) / δ_π) / (2 * (n : ℝ))) =
        -Real.log (2 * (Fintype.card G : ℝ) / δ_π) := by field_simp [hn_pos.ne']
    rw [h_alg, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ_pos), inv_div]
    ring
  let Bad : G → Set Ω := fun g ↦
    {ω | ε_π < |empiricalPrior (fun k ↦ Y_sample k ω) g - classPrior μ Y g|}
  have h_single : ∀ g : G, μ.real (Bad g) ≤ δ_π / (Fintype.card G : ℝ) := by
    intro g
    let ψ : G → ℝ := fun y ↦ ({g} : Set G).indicator (fun _ ↦ (1 : ℝ)) y
    have hψ_meas : Measurable ψ := measurable_const.indicator (measurableSet_singleton g)
    have h_mean_eq : ∀ ω : Ω, (∑ k : Fin n, ψ (Y_sample k ω)) / (n : ℝ) =
        empiricalPrior (fun k ↦ Y_sample k ω) g := by
      intro ω
      rw [empiricalPrior_def]
      dsimp only
      congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : Y_sample k ω = g <;> simp [ψ, hk]
    have h_int_eq : ∫ ω', ψ (Y ω') ∂μ = classPrior μ Y g := by
      change ∫ ω', ({ω' | Y ω' = g} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω' ∂μ =
        classPrior μ Y g
      exact integral_indicator_one ((measurableSet_singleton g).preimage hY)
    have h_Icc : ∀ᵐ ω' ∂μ, ψ (Y ω') ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall fun ω' ↦ by by_cases h : Y ω' = g <;> simp [ψ, h]
    have h_bound := measureReal_abs_indicator_mean_sub_gt_le μ hn (ε := ε_π)
      (hψ_meas.comp hY) (fun k ↦ hψ_meas.comp (hY_sample k))
      (h_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas))
      (fun k ↦ (h_ident k).comp hψ_meas) h_Icc (Real.sqrt_nonneg _)
    dsimp only [Function.comp] at h_bound
    simp_rw [h_mean_eq, h_int_eq] at h_bound
    exact h_bound.trans_eq h_exp
  have h_sub : {ω | ∃ g : G,
      ε_π < |empiricalPrior (fun k ↦ Y_sample k ω) g - classPrior μ Y g|} ⊆
      ⋃ g ∈ (Finset.univ : Finset G), Bad g :=
    fun _ ⟨g, hω⟩ ↦ Set.mem_biUnion (Finset.mem_univ g) hω
  calc μ.real {ω | ∃ g : G,
        ε_π < |empiricalPrior (fun k ↦ Y_sample k ω) g - classPrior μ Y g|}
    _ ≤ μ.real (⋃ g ∈ (Finset.univ : Finset G), Bad g) :=
      measureReal_mono h_sub (measure_ne_top μ _)
    _ ≤ ∑ g : G, μ.real (Bad g) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _g : G, (δ_π / (Fintype.card G : ℝ)) := Finset.sum_le_sum fun g _ ↦ h_single g
    _ = (Fintype.card G : ℝ) * (δ_π / (Fintype.card G : ℝ)) := by simp
    _ = δ_π := mul_div_cancel₀ _ hG_pos.ne'

/-- Fully feasible same-sample certificate (`\label{thm:mc_same_sample}`, Appendix
`\label{proof_thm:mc_same_sample}`): for any data-dependent disjoint interval collections
`ℐ_hat : Ω → G → Finset (ℝ × ℝ)` drawn from candidate families `𝒜 g` that are simultaneously
valid one-vs-rest PICPIs with probability at least `1 - δ_PI`, with probability at least
`1 - δ_PI - δ_m - δ_π`, the conditional miscoverage `ℙ(Y ∉ Ĉ_mc(X; S) | Y = g, D_cal = ω)` is
at most `Γ̂_g(S_g; ω)` simultaneously for every class `g : G` and every subset
`S_g ⊆ ℐ_hat ω g`. -/
theorem multiclass_same_sample_certificate_valid
    [Fintype G] [DecidableEq G] [Nonempty G]
    [MeasurableSpace 𝒳] [MeasurableSpace G] [MeasurableSingletonClass G]
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {p : G → 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → G}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → G}
    (hp : ∀ g : G, Measurable (p g)) (hX : Measurable X) (hY : Measurable Y)
    (hX_sample : ∀ k : Fin n, Measurable (X_sample k))
    (hY_sample : ∀ k : Fin n, Measurable (Y_sample k))
    (hX_indep : iIndepFun X_sample μ)
    (hX_ident : ∀ k : Fin n, IdentDistrib (X_sample k) X μ μ)
    (hY_indep : iIndepFun Y_sample μ)
    (hY_ident : ∀ k : Fin n, IdentDistrib (Y_sample k) Y μ μ)
    (hπ : ∀ g : G, 0 < classPrior μ Y g)
    (𝒜 : G → Finset (ℝ × ℝ)) (hN_cand : 0 < totalCandidates 𝒜)
    (h𝒜_Icc : ∀ g : G, ∀ ab ∈ 𝒜 g, 0 ≤ ab.1 ∧ ab.2 ∈ Set.Icc (0 : ℝ) 1)
    (ℐ_hat : Ω → G → Finset (ℝ × ℝ)) {δ_PI δ_m δ_π : ℝ}
    (hδ_m_pos : 0 < δ_m) (hδ_m_le : δ_m ≤ 2 * (totalCandidates 𝒜 : ℝ))
    (hδ_π_pos : 0 < δ_π) (hδ_π_le : δ_π ≤ 2 * (Fintype.card G : ℝ))
    (h_PI : 1 - δ_PI ≤ μ.real {ω |
      (∀ g : G, ℐ_hat ω g ⊆ 𝒜 g) ∧
      (∀ g : G, IsPairwiseDisjointIcc (ℐ_hat ω g)) ∧
      (∀ g : G, IsPICPISet μ (p g) X (fun ω' ↦ if Y ω' = g then (1 : ℝ) else 0) (ℐ_hat ω g))}) :
    1 - δ_PI - δ_m - δ_π ≤ μ.real {ω |
      ∀ (S : ∀ g : G, Finset ↥(ℐ_hat ω g)) (g : G),
        (μ[|{ω' | Y ω' = g}]).real
          {ω' | Y ω' ∉ multiclassPredSet (ι := fun g' ↦ ↥(ℐ_hat ω g'))
            p (fun _ j ↦ j.1.1) (fun _ j ↦ j.1.2) S (X ω')} ≤
          empiricalGammaCert
            (fun j : ↥(ℐ_hat ω g) ↦ lowerMassBound
              (empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc j.1.1 j.1.2))
              (massRadius (totalCandidates 𝒜) n δ_m))
            (fun j : ↥(ℐ_hat ω g) ↦ j.1.1) (fun j : ↥(ℐ_hat ω g) ↦ j.1.2)
            (lowerPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g)
              (priorRadius (Fintype.card G) n δ_π))
            (upperPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g)
              (priorRadius (Fintype.card G) n δ_π))
            (S g)} := by
  set ε_m := massRadius (totalCandidates 𝒜) n δ_m
  set ε_π := priorRadius (Fintype.card G) n δ_π
  set E_PI : Set Ω := {ω |
    (∀ g : G, ℐ_hat ω g ⊆ 𝒜 g) ∧
    (∀ g : G, IsPairwiseDisjointIcc (ℐ_hat ω g)) ∧
    (∀ g : G, IsPICPISet μ (p g) X (fun ω' ↦ if Y ω' = g then (1 : ℝ) else 0) (ℐ_hat ω g))}
  set B_m : Set Ω := {ω | ∃ g : G, ∃ ab ∈ 𝒜 g,
    ε_m < |empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) -
      predMass μ (p g) X (Set.Icc ab.1 ab.2)|}
  set B_π : Set Ω := {ω | ∃ g : G,
    ε_π < |empiricalPrior (fun k ↦ Y_sample k ω) g - classPrior μ Y g|}
  set G_good : Set Ω := {ω |
    ∀ (S : ∀ g : G, Finset ↥(ℐ_hat ω g)) (g : G),
      (μ[|{ω' | Y ω' = g}]).real
        {ω' | Y ω' ∉ multiclassPredSet (ι := fun g' ↦ ↥(ℐ_hat ω g'))
          p (fun _ j ↦ j.1.1) (fun _ j ↦ j.1.2) S (X ω')} ≤
        empiricalGammaCert
          (fun j : ↥(ℐ_hat ω g) ↦ lowerMassBound
            (empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc j.1.1 j.1.2)) ε_m)
          (fun j : ↥(ℐ_hat ω g) ↦ j.1.1) (fun j : ↥(ℐ_hat ω g) ↦ j.1.2)
          (lowerPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g) ε_π)
          (upperPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g) ε_π)
          (S g)}
  have h_sub : E_PI ⊆ G_good ∪ B_m ∪ B_π := by
    intro ω hω_PI
    by_cases hω_m : ω ∈ B_m
    · exact Or.inl (Or.inr hω_m)
    · by_cases hω_π : ω ∈ B_π
      · exact Or.inr hω_π
      · left; left; intro S g
        rcases hω_PI with ⟨h_mem_𝒜, h_disj, h_picpi⟩
        have h_disj_sub : (Set.univ : Set ↥(ℐ_hat ω g)).PairwiseDisjoint
            fun j : ↥(ℐ_hat ω g) ↦ Set.Icc j.1.1 j.1.2 := by
          intro i _ j _ hij
          exact (isPairwiseDisjointIcc_iff _).mp (h_disj g) i.2 j.2
            (fun heq ↦ hij (Subtype.ext heq))
        have hA_meas : ∀ j : ↥(ℐ_hat ω g),
            MeasurableSet {ω' | p g (X ω') ∈ Set.Icc j.1.1 j.1.2} :=
          fun j ↦ ((hp g) measurableSet_Icc).preimage hX
        have hY_g_meas : MeasurableSet {ω' | Y ω' = g} :=
          (measurableSet_singleton g).preimage hY
        have h_picpi_sub : ∀ j : ↥(ℐ_hat ω g),
            IsPICPI μ (p g) X (fun ω' ↦ if Y ω' = g then (1 : ℝ) else 0) (Set.Icc j.1.1 j.1.2) :=
          fun j ↦ (isPICPISet_iff _ _ _ _ _).mp (h_picpi g) j.1 j.2
        have h_pop := multiclass_cond_miscoverage_le_gamma μ
          (a := fun _ j ↦ j.1.1) (b := fun _ j ↦ j.1.2) S g
          h_disj_sub hA_meas hY_g_meas h_picpi_sub (hπ g)
        refine h_pop.trans (gammaCert_le_empiricalGammaCert (S g)
          (fun _ ↦ le_max_left 0 _) ?_ ?_
          (fun j ↦ (h𝒜_Icc g j.1 (h_mem_𝒜 g j.2)).1)
          (fun j ↦ (h𝒜_Icc g j.1 (h_mem_𝒜 g j.2)).2) (hπ g) ?_ ?_)
        · intro j
          simp only [B_m, Set.mem_ofPred_eq] at hω_m; push Not at hω_m
          have h_err := abs_le.mp (hω_m g j.1 (h_mem_𝒜 g j.2))
          exact max_le (predMass_nonneg μ (p g) X _) (by linarith [h_err.2])
        · have hA_disj : (Set.univ : Set ↥(ℐ_hat ω g)).PairwiseDisjoint
              (fun j : ↥(ℐ_hat ω g) ↦ {ω' | p g (X ω') ∈ Set.Icc j.1.1 j.1.2}) := by
            intro i hi j hj hij
            change Disjoint {ω' | p g (X ω') ∈ Set.Icc i.1.1 i.1.2}
              {ω' | p g (X ω') ∈ Set.Icc j.1.1 j.1.2}
            rw [Set.disjoint_left]
            exact fun _ hωi hωj ↦ Set.disjoint_left.mp (h_disj_sub hi hj hij) hωi hωj
          change ∑ j ∈ (Finset.univ : Finset ↥(ℐ_hat ω g)),
            μ.real {ω' | p g (X ω') ∈ Set.Icc j.1.1 j.1.2} ≤ 1
          rw [← measureReal_biUnion_finset
            (fun i _ j _ hij ↦ hA_disj (Set.mem_univ i) (Set.mem_univ j) hij)
            (fun j _ ↦ hA_meas j)]
          exact measureReal_le_one
        · simp only [B_π, Set.mem_ofPred_eq] at hω_π; push Not at hω_π
          have h_err := abs_le.mp (hω_π g)
          exact max_le (classPrior_nonneg μ Y g) (by linarith [h_err.2])
        · simp only [B_π, Set.mem_ofPred_eq] at hω_π; push Not at hω_π
          have h_err := abs_le.mp (hω_π g)
          exact le_min (measureReal_le_one : classPrior μ Y g ≤ 1) (by linarith [h_err.1])
  have h_Bm_le := measureReal_exists_empiricalMass_sub_gt_le μ hn hp hX hX_sample
    hX_indep hX_ident 𝒜 hN_cand hδ_m_pos hδ_m_le
  have h_Bπ_le := measureReal_exists_empiricalPrior_sub_gt_le μ hn hY hY_sample
    hY_indep hY_ident hδ_π_pos hδ_π_le
  have h_union : μ.real E_PI ≤ μ.real G_good + μ.real B_m + μ.real B_π :=
    (measureReal_mono h_sub (measure_ne_top μ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  linarith

/-- Empirical feasibility corollary (`\label{thm:mc_same_sample}`): under the hypotheses of
`multiclass_same_sample_certificate_valid`, with probability at least `1 - δ_PI - δ_m - δ_π`,
whenever `empiricalCertifiedFeasibleSubsets` is nonempty for every class `g`, the empirical optimal
label set `empiricalOptimalMulticlassPredSet` achieves class-conditional miscoverage at most `α g`
for every class `g : G`. -/
theorem multiclass_same_sample_optimal_coverage_valid
    [Fintype G] [DecidableEq G] [Nonempty G]
    [MeasurableSpace 𝒳] [MeasurableSpace G] [MeasurableSingletonClass G]
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {p : G → 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → G}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → G}
    (hp : ∀ g : G, Measurable (p g)) (hX : Measurable X) (hY : Measurable Y)
    (hX_sample : ∀ k : Fin n, Measurable (X_sample k))
    (hY_sample : ∀ k : Fin n, Measurable (Y_sample k))
    (hX_indep : iIndepFun X_sample μ)
    (hX_ident : ∀ k : Fin n, IdentDistrib (X_sample k) X μ μ)
    (hY_indep : iIndepFun Y_sample μ)
    (hY_ident : ∀ k : Fin n, IdentDistrib (Y_sample k) Y μ μ)
    (hπ : ∀ g : G, 0 < classPrior μ Y g)
    (𝒜 : G → Finset (ℝ × ℝ)) (hN_cand : 0 < totalCandidates 𝒜)
    (h𝒜_Icc : ∀ g : G, ∀ ab ∈ 𝒜 g, 0 ≤ ab.1 ∧ ab.2 ∈ Set.Icc (0 : ℝ) 1)
    (ℐ_hat : Ω → G → Finset (ℝ × ℝ)) {α : G → ℝ} {δ_PI δ_m δ_π : ℝ}
    (hδ_m_pos : 0 < δ_m) (hδ_m_le : δ_m ≤ 2 * (totalCandidates 𝒜 : ℝ))
    (hδ_π_pos : 0 < δ_π) (hδ_π_le : δ_π ≤ 2 * (Fintype.card G : ℝ))
    (h_PI : 1 - δ_PI ≤ μ.real {ω |
      (∀ g : G, ℐ_hat ω g ⊆ 𝒜 g) ∧
      (∀ g : G, IsPairwiseDisjointIcc (ℐ_hat ω g)) ∧
      (∀ g : G, IsPICPISet μ (p g) X (fun ω' ↦ if Y ω' = g then (1 : ℝ) else 0) (ℐ_hat ω g))}) :
    1 - δ_PI - δ_m - δ_π ≤ μ.real {ω |
      (∀ g : G,
        (empiricalCertifiedFeasibleSubsets
          (fun j : ↥(ℐ_hat ω g) ↦ lowerMassBound
            (empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc j.1.1 j.1.2))
            (massRadius (totalCandidates 𝒜) n δ_m))
          (fun j : ↥(ℐ_hat ω g) ↦ j.1.1) (fun j : ↥(ℐ_hat ω g) ↦ j.1.2)
          (lowerPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g)
            (priorRadius (Fintype.card G) n δ_π))
          (upperPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g)
            (priorRadius (Fintype.card G) n δ_π))
          (α g)).Nonempty) →
        ∀ g : G,
          (μ[|{ω' | Y ω' = g}]).real
            {ω' | Y ω' ∉ empiricalOptimalMulticlassPredSet (ℐ_hat ω) p
              (fun g' (j : ↥(ℐ_hat ω g')) ↦
                empiricalMass (p g') (fun k ↦ X_sample k ω) (Set.Icc j.1.1 j.1.2))
              (fun g' (j : ↥(ℐ_hat ω g')) ↦ lowerMassBound
                (empiricalMass (p g') (fun k ↦ X_sample k ω) (Set.Icc j.1.1 j.1.2))
                (massRadius (totalCandidates 𝒜) n δ_m))
              (fun g' ↦ lowerPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g')
                (priorRadius (Fintype.card G) n δ_π))
              (fun g' ↦ upperPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g')
                (priorRadius (Fintype.card G) n δ_π))
              α (X ω')} ≤ α g} := by
  refine (multiclass_same_sample_certificate_valid μ hn hp hX hY hX_sample hY_sample
    hX_indep hX_ident hY_indep hY_ident hπ 𝒜 hN_cand h𝒜_Icc ℐ_hat
    hδ_m_pos hδ_m_le hδ_π_pos hδ_π_le h_PI).trans ?_
  refine measureReal_mono (fun ω hω h_feas g ↦ ?_) (measure_ne_top μ _)
  let S_opt : ∀ g' : G, Finset ↥(ℐ_hat ω g') := fun g' ↦
    empiricalOptimalClassSubset
      (fun j : ↥(ℐ_hat ω g') ↦ empiricalMass (p g') (fun k ↦ X_sample k ω) (Set.Icc j.1.1 j.1.2))
      (fun j : ↥(ℐ_hat ω g') ↦ lowerMassBound
        (empiricalMass (p g') (fun k ↦ X_sample k ω) (Set.Icc j.1.1 j.1.2))
        (massRadius (totalCandidates 𝒜) n δ_m))
      (fun j : ↥(ℐ_hat ω g') ↦ j.1.1) (fun j : ↥(ℐ_hat ω g') ↦ j.1.2)
      (lowerPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g')
        (priorRadius (Fintype.card G) n δ_π))
      (upperPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g')
        (priorRadius (Fintype.card G) n δ_π))
      (α g')
  exact (hω S_opt g).trans (empiricalOptimalClassSubset_mem_and_min (h_feas g)).1

/-- End-to-end calibration-to-classification pipeline instantiation of `\label{thm:mc_same_sample}`:
running `disjointCalibration l (calibrationPopulationBoundary (K g) (δ_PI_g g) ...)` on each
one-vs-rest problem `1(Y = g)` over the same calibration sample yields simultaneous finite-sample
validity of the empirical certificate `Γ̂_g` with probability at least
`1 - (∑ g, δ_PI_g g) - δ_m - δ_π`. -/
theorem multiclass_same_sample_algorithm_valid
    [Fintype G] [DecidableEq G] [Nonempty G]
    [MeasurableSpace 𝒳] [MeasurableSpace G] [MeasurableSingletonClass G]
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {p : G → 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → G}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → G}
    (hp : ∀ g : G, Measurable (p g)) (hX : Measurable X) (hY : Measurable Y)
    (hX_sample : ∀ k : Fin n, Measurable (X_sample k))
    (hY_sample : ∀ k : Fin n, Measurable (Y_sample k))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k : Fin n, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (hπ : ∀ g : G, 0 < classPrior μ Y g)
    (K : G → ℕ) (hK : ∀ g : G, 1 ≤ K g) (l : ℝ)
    {δ_PI_g : G → ℝ} (hδ_PI_pos : ∀ g : G, 0 < δ_PI_g g) (hδ_PI_le : ∀ g : G, δ_PI_g g ≤ 1)
    {δ_m δ_π : ℝ}
    (hδ_m_pos : 0 < δ_m) (hδ_m_le : δ_m ≤ 2 * (totalCandidates (fun g ↦ gridCandidates (K g)) : ℝ))
    (hδ_π_pos : 0 < δ_π) (hδ_π_le : δ_π ≤ 2 * (Fintype.card G : ℝ)) :
    let 𝒜 := fun g : G ↦ gridCandidates (K g)
    let ℐ_hat : Ω → G → Finset (ℝ × ℝ) := fun ω g ↦
      disjointCalibration l (calibrationPopulationBoundary (K g) (δ_PI_g g) (p g)
        (fun k ↦ X_sample k ω) (fun k ↦ if Y_sample k ω = g then (1 : ℝ) else 0))
    1 - (∑ g : G, δ_PI_g g) - δ_m - δ_π ≤ μ.real {ω |
      ∀ (S : ∀ g : G, Finset ↥(ℐ_hat ω g)) (g : G),
        (μ[|{ω' | Y ω' = g}]).real
          {ω' | Y ω' ∉ multiclassPredSet (ι := fun g' ↦ ↥(ℐ_hat ω g'))
            p (fun _ j ↦ j.1.1) (fun _ j ↦ j.1.2) S (X ω')} ≤
          empiricalGammaCert
            (fun j : ↥(ℐ_hat ω g) ↦ lowerMassBound
              (empiricalMass (p g) (fun k ↦ X_sample k ω) (Set.Icc j.1.1 j.1.2))
              (massRadius (totalCandidates 𝒜) n δ_m))
            (fun j : ↥(ℐ_hat ω g) ↦ j.1.1) (fun j : ↥(ℐ_hat ω g) ↦ j.1.2)
            (lowerPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g)
              (priorRadius (Fintype.card G) n δ_π))
            (upperPriorBound (empiricalPrior (fun k ↦ Y_sample k ω) g)
              (priorRadius (Fintype.card G) n δ_π))
            (S g)} := by
  classical
  intro 𝒜 ℐ_hat
  have hX_indep : iIndepFun X_sample μ := h_indep.comp (fun _ xy ↦ xy.1) (fun _ ↦ measurable_fst)
  have hX_ident : ∀ k, IdentDistrib (X_sample k) X μ μ :=
    fun k ↦ (h_ident k).comp measurable_fst
  have hY_indep : iIndepFun Y_sample μ := h_indep.comp (fun _ xy ↦ xy.2) (fun _ ↦ measurable_snd)
  have hY_ident : ∀ k, IdentDistrib (Y_sample k) Y μ μ :=
    fun k ↦ (h_ident k).comp measurable_snd
  obtain ⟨g₀⟩ := ‹Nonempty G›
  have h01_mem : ((0 : ℝ), (1 : ℝ)) ∈ 𝒜 g₀ := by
    rw [mem_gridCandidates_iff]
    exact ⟨0, Nat.zero_le _, K g₀, le_rfl, hK g₀, by
      have hKg₀ : (0 : ℝ) < K g₀ := Nat.cast_pos.mpr (hK g₀)
      simp [hKg₀.ne']⟩
  have hN_cand : 0 < totalCandidates 𝒜 := by
    rw [totalCandidates_def]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨g₀, Finset.mem_univ g₀, Finset.card_pos.mpr ⟨_, h01_mem⟩⟩
  have h𝒜_Icc : ∀ g : G, ∀ ab ∈ 𝒜 g, 0 ≤ ab.1 ∧ ab.2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro g ab hab
    have h1 := fst_lt_snd_of_mem_gridCandidates (hK g) hab
    exact ⟨h1.1, h1.1.trans h1.2.1.le, h1.2.2⟩
  let Bad_g : G → Set Ω := fun g ↦
    {ω | ¬ IsPICPISet μ (p g) X (fun ω' ↦ if Y ω' = g then (1 : ℝ) else 0)
      (calibrationPopulationBoundary (K g) (δ_PI_g g) (p g)
        (fun k ↦ X_sample k ω) (fun k ↦ if Y_sample k ω = g then (1 : ℝ) else 0))}
  have h_bad_g : ∀ g : G, μ.real (Bad_g g) ≤ δ_PI_g g := by
    intro g
    let Y_g : Ω → ℝ := fun ω ↦ if Y ω = g then (1 : ℝ) else 0
    let Y_g_s : Fin n → Ω → ℝ := fun k ω ↦ if Y_sample k ω = g then (1 : ℝ) else 0
    have h_ind_meas : Measurable (fun y : G ↦ if y = g then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_singleton g) measurable_const measurable_const
    have hXY_g_meas : Measurable fun ω ↦ (X ω, Y_g ω) :=
      hX.prodMk (h_ind_meas.comp hY)
    have h_s_g_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_g_s k ω) :=
      fun k ↦ (hX_sample k).prodMk (h_ind_meas.comp (hY_sample k))
    have h_g_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_g_s k ω)) μ :=
      h_indep.comp (fun _ xy ↦ (xy.1, if xy.2 = g then (1 : ℝ) else 0))
        (fun _ ↦ measurable_fst.prodMk (h_ind_meas.comp measurable_snd))
    have h_g_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_g_s k ω))
        (fun ω ↦ (X ω, Y_g ω)) μ μ :=
      fun k ↦ (h_ident k).comp (measurable_fst.prodMk (h_ind_meas.comp measurable_snd))
    have h_g_bin : ∀ᵐ ω ∂μ, Y_g ω = 0 ∨ Y_g ω = 1 :=
      Filter.Eventually.of_forall fun ω ↦ by dsimp [Y_g]; split_ifs <;> simp
    have h_good_g := algorithm_population_boundary_valid (hp g) hXY_g_meas h_s_g_meas
      h_g_indep h_g_ident h_g_bin (hK g) (hδ_PI_pos g) (hδ_PI_le g)
    set G_g : Set Ω := {ω | IsPICPISet μ (p g) X Y_g
      (calibrationPopulationBoundary (K g) (δ_PI_g g) (p g)
        (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω))}
    have h_cnt_meas : ∀ ab : ℝ × ℝ,
        Measurable fun ω ↦ empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) := by
      intro ab
      have h_eq : (fun ω ↦ empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2)) =
          fun ω ↦ ∑ k : Fin n, if p g (X_sample k ω) ∈ Set.Icc ab.1 ab.2 then 1 else 0 := by
        ext ω; classical
        rw [empiricalCount_def, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
      rw [h_eq]
      exact Finset.measurable_sum _ fun k _ ↦
        Measurable.ite (measurableSet_Icc.preimage ((hp g).comp (hX_sample k)))
          measurable_const measurable_const
    have h_sum_meas : ∀ ab : ℝ × ℝ,
        Measurable fun ω ↦ empiricalLabelSum (p g) (fun k ↦ X_sample k ω)
          (fun k ↦ Y_g_s k ω) (Set.Icc ab.1 ab.2) := by
      intro ab
      have h_eq : (fun ω ↦ empiricalLabelSum (p g) (fun k ↦ X_sample k ω)
            (fun k ↦ Y_g_s k ω) (Set.Icc ab.1 ab.2)) =
          fun ω ↦ ∑ k : Fin n, if p g (X_sample k ω) ∈ Set.Icc ab.1 ab.2
            then Y_g_s k ω else 0 := by
        ext ω; classical
        rw [empiricalLabelSum_def, Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
      rw [h_eq]
      exact Finset.measurable_sum _ fun k _ ↦
        Measurable.ite (measurableSet_Icc.preimage ((hp g).comp (hX_sample k)))
          (h_ind_meas.comp (hY_sample k)) measurable_const
    have h_acc_meas : ∀ ab : ℝ × ℝ,
        MeasurableSet {ω | acceptsPopulationBoundary (K g) (δ_PI_g g) (p g)
          (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω) ab} := by
      intro ab
      have hN := h_cnt_meas ab
      have hS := h_sum_meas ab
      have hM : Measurable fun ω ↦ empiricalLabelMean (p g) (fun k ↦ X_sample k ω)
          (fun k ↦ Y_g_s k ω) (Set.Icc ab.1 ab.2) := hS.div (measurable_from_top.comp hN)
      have hL : Measurable fun ω ↦ ab.1 + (if ab.1 = 0 then (0 : ℝ) else
          hoeffdingMargin (K g) (δ_PI_g g)
            (empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2))) :=
        show Measurable ((fun m : ℕ ↦ ab.1 + if ab.1 = 0 then (0 : ℝ) else
          hoeffdingMargin (K g) (δ_PI_g g) m) ∘
            fun ω ↦ empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2)) from
          measurable_from_top.comp hN
      have hR : Measurable fun ω ↦ ab.2 - (if ab.2 = 1 then (0 : ℝ) else
          hoeffdingMargin (K g) (δ_PI_g g)
            (empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2))) :=
        show Measurable ((fun m : ℕ ↦ ab.2 - if ab.2 = 1 then (0 : ℝ) else
          hoeffdingMargin (K g) (δ_PI_g g) m) ∘
            fun ω ↦ empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2)) from
          measurable_from_top.comp hN
      have h_eq : {ω | acceptsPopulationBoundary (K g) (δ_PI_g g) (p g)
          (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω) ab} =
          ((fun ω ↦ empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2)) ⁻¹'
            Set.Ioi 0) ∩
          {ω | (ab.1 + if ab.1 = 0 then 0 else hoeffdingMargin (K g) (δ_PI_g g)
              (empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2))) ≤
            empiricalLabelMean (p g) (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω)
              (Set.Icc ab.1 ab.2)} ∩
          {ω | empiricalLabelMean (p g) (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω)
              (Set.Icc ab.1 ab.2) ≤
            ab.2 - if ab.2 = 1 then 0 else hoeffdingMargin (K g) (δ_PI_g g)
              (empiricalCount (p g) (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2))} := by
        ext ω
        simp only [acceptsPopulationBoundary_def, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_Ioi, Set.mem_Icc, Set.mem_ofPred_eq, and_assoc]
      rw [h_eq]
      exact (MeasurableSet.of_discrete.preimage hN |>.inter (measurableSet_le hL hM)).inter
        (measurableSet_le hM hR)
    have hG_eq : G_g = ⋂ ab ∈ gridCandidates (K g),
        {ω | acceptsPopulationBoundary (K g) (δ_PI_g g) (p g)
          (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω) ab →
          IsPICPI μ (p g) X Y_g (Set.Icc ab.1 ab.2)} := by
      ext ω
      simp only [G_g, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h ab hab hacc
        exact h ab ((mem_calibrationPopulationBoundary_iff _ _ _ _ _ _).mpr ⟨hab, hacc⟩)
      · intro h ab hab
        rcases (mem_calibrationPopulationBoundary_iff _ _ _ _ _ _).mp hab with ⟨hab_g, hacc⟩
        exact h ab hab_g hacc
    have hG_meas : MeasurableSet G_g := by
      rw [hG_eq]
      refine MeasurableSet.biInter (Finset.countable_toSet _) fun ab _ ↦ ?_
      by_cases hP : IsPICPI μ (p g) X Y_g (Set.Icc ab.1 ab.2)
      · have h_univ : {ω | acceptsPopulationBoundary (K g) (δ_PI_g g) (p g)
            (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω) ab →
            IsPICPI μ (p g) X Y_g (Set.Icc ab.1 ab.2)} = Set.univ := by
          ext ω; exact ⟨fun _ ↦ trivial, fun _ _ ↦ hP⟩
        rw [h_univ]; exact MeasurableSet.univ
      · have h_compl : {ω | acceptsPopulationBoundary (K g) (δ_PI_g g) (p g)
            (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω) ab →
            IsPICPI μ (p g) X Y_g (Set.Icc ab.1 ab.2)} =
            {ω | acceptsPopulationBoundary (K g) (δ_PI_g g) (p g)
              (fun k ↦ X_sample k ω) (fun k ↦ Y_g_s k ω) ab}ᶜ := by
          ext ω; exact ⟨fun h ha ↦ hP (h ha), fun h ha ↦ absurd ha h⟩
        rw [h_compl]; exact (h_acc_meas ab).compl
    have h_bad_eq : Bad_g g = G_gᶜ := rfl
    rw [h_bad_eq, measureReal_compl hG_meas, probReal_univ]
    linarith
  have h_PI : 1 - (∑ g : G, δ_PI_g g) ≤ μ.real {ω |
      (∀ g : G, ℐ_hat ω g ⊆ 𝒜 g) ∧
      (∀ g : G, IsPairwiseDisjointIcc (ℐ_hat ω g)) ∧
      (∀ g : G, IsPICPISet μ (p g) X (fun ω' ↦ if Y ω' = g then (1 : ℝ) else 0) (ℐ_hat ω g))} := by
    set E_good := {ω |
      (∀ g : G, ℐ_hat ω g ⊆ 𝒜 g) ∧
      (∀ g : G, IsPairwiseDisjointIcc (ℐ_hat ω g)) ∧
      (∀ g : G, IsPICPISet μ (p g) X (fun ω' ↦ if Y ω' = g then (1 : ℝ) else 0) (ℐ_hat ω g))}
    have h_univ : (Set.univ : Set Ω) ⊆ E_good ∪ ⋃ g ∈ (Finset.univ : Finset G), Bad_g g := by
      intro ω _
      by_cases h_all : ∀ g : G, IsPICPISet μ (p g) X (fun ω' ↦ if Y ω' = g then (1 : ℝ) else 0)
          (calibrationPopulationBoundary (K g) (δ_PI_g g) (p g)
            (fun k ↦ X_sample k ω) (fun k ↦ if Y_sample k ω = g then (1 : ℝ) else 0))
      · left
        refine ⟨fun g ↦ ?_, fun g ↦ disjointCalibration_pairwiseDisjoint _ _, fun g ↦ ?_⟩
        · refine (disjointCalibration_subset _ _).trans fun ab hab ↦ ?_
          exact (mem_calibrationPopulationBoundary_iff _ _ _ _ _ _).mp hab |>.1
        · exact disjointCalibration_isPICPISet μ (p g) X _ l (h_all g)
      · right
        push Not at h_all
        rcases h_all with ⟨g, hg⟩
        exact Set.mem_biUnion (Finset.mem_univ g) hg
    have h1 : 1 ≤ μ.real E_good + μ.real (⋃ g ∈ (Finset.univ : Finset G), Bad_g g) := by
      calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
        _ ≤ _ := measureReal_mono h_univ (measure_ne_top μ _)
        _ ≤ _ := measureReal_union_le _ _
    have h_bad_sum : μ.real (⋃ g ∈ (Finset.univ : Finset G), Bad_g g) ≤ ∑ g : G, δ_PI_g g :=
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g _ ↦ h_bad_g g)
    linarith
  exact multiclass_same_sample_certificate_valid μ hn hp hX hY hX_sample hY_sample
    hX_indep hX_ident hY_indep hY_ident hπ 𝒜 hN_cand h𝒜_Icc ℐ_hat
    hδ_m_pos hδ_m_le hδ_π_pos hδ_π_le h_PI

end SameSampleClassification

end Papers.arxiv_2609_25388
