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

public import Papers.arxiv_2609_25388.Basic

/-!
# Label Set Prediction, Coverage Certificates, and Population Optimality

This module formalizes multiclass label set prediction (Section 4.2), the exact two-sided
class-conditional miscoverage certificate (Theorem 4.3, Appendix A), and the population-optimal
size minimization algorithm (Algorithm 2, Theorem 4.4, Appendix A) of `arXiv:2609.25388v2`:

- **Multiclass prediction set (Section 4.2)**: `classAcceptanceRegion`, `multiclassPredSet`
  ($C_{\mathrm{mc}}(x; S)$), and `thresholdSelection` ($S_g(\tau)$).
- **Two-sided certificate (Theorem 4.3)**: `classPrior`, `uncoveredMass`, `gammaUp`,
  `gammaLow`, `gammaCert` ($\Gamma_g(S_g)$), the upper bound `multiclass_cond_miscoverage_le_gamma`,
  worst-case attainment over admissible conditional laws (`multiclass_gamma_le_of_admissible`,
  `multiclass_gamma_exact_worst_case`), and an explicit finite probability-space realization witness
  `multiclass_cond_miscoverage_attained`.
- **Population optimality (Algorithm 2, Theorem 4.4)**: `integral_card_multiclassPredSet_eq_sum`,
  keep/drop feasibility (`isKeepFeasible`, `isDropFeasible`, `gammaCert_le_iff_drop_or_keep`,
  `optimalKeepSubset`, `optimalDropSubset`, `optimalClassSubset_keep_or_drop`),
  `optimalClassSubset`, `optimalMulticlassPredSet`, `multiclass_optimal_cond_miscoverage_le`,
  `multiclass_optimal_expected_size_le`, `multiclass_optimal_expected_size_isLeast`, and an
  explicit infeasibility counterexample `certifiedFeasibleSubsets_empty_witness`.

## Main declarations

- `Papers.arxiv_2609_25388.multiclassPredSet`, `Papers.arxiv_2609_25388.gammaCert`:
  multiclass label prediction set and two-sided coverage certificate.
- `Papers.arxiv_2609_25388.multiclass_cond_miscoverage_le_gamma`,
  `Papers.arxiv_2609_25388.multiclass_gamma_exact_worst_case`,
  `Papers.arxiv_2609_25388.multiclass_cond_miscoverage_attained`: exact miscoverage bound and
  probability-space attainment.
- `Papers.arxiv_2609_25388.optimalMulticlassPredSet`,
  `Papers.arxiv_2609_25388.multiclass_optimal_cond_miscoverage_le`,
  `Papers.arxiv_2609_25388.multiclass_optimal_expected_size_le`,
  `Papers.arxiv_2609_25388.multiclass_optimal_expected_size_isLeast`: population size-optimality.

## Source correspondence

- `sections/5-conformal_classification.tex`,
  `sections/proofs/proofs_5-conformal/proof_thm_mc_error.tex`,
  and `sections/proofs/proofs_5-conformal/proof_thm_mc_optimality.tex`: Section 4.2, Algorithm 2,
  Theorem 4.3, and Theorem 4.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

section Classification

variable {Ω 𝒳 G : Type*} {ι : G → Type*}

/-- The classwise acceptance region `A_g(S_g) = ⋃_{j ∈ S_g} [a_{g, j}, b_{g, j}]`
(`\label{sec:task_2}`). -/
def classAcceptanceRegion (a b : ∀ g : G, ι g → ℝ) (g : G) (S_g : Finset (ι g)) : Set ℝ :=
  ⋃ j ∈ S_g, Set.Icc (a g j) (b g j)

@[simp]
lemma mem_classAcceptanceRegion_iff {a b : ∀ g : G, ι g → ℝ} {g : G} {S_g : Finset (ι g)}
    {z : ℝ} :
    z ∈ classAcceptanceRegion a b g S_g ↔ ∃ j ∈ S_g, z ∈ Set.Icc (a g j) (b g j) := by
  simp only [classAcceptanceRegion, Set.mem_iUnion, exists_prop]

/-- Multiclass prediction set (`\label{eq:mc_acceptance}`):
`C_mc(x; S) = {g ∈ G : p_g(x) ∈ A_g(S_g)}`. -/
def multiclassPredSet [Fintype G] (p : G → 𝒳 → ℝ) (a b : ∀ g : G, ι g → ℝ)
    (S : ∀ g : G, Finset (ι g)) (x : 𝒳) : Finset G :=
  let _ := Classical.decPred fun g : G ↦ p g x ∈ classAcceptanceRegion a b g (S g)
  Finset.univ.filter fun g ↦ p g x ∈ classAcceptanceRegion a b g (S g)

@[simp]
lemma mem_multiclassPredSet_iff [Fintype G] {p : G → 𝒳 → ℝ} {a b : ∀ g : G, ι g → ℝ}
    {S : ∀ g : G, Finset (ι g)} {x : 𝒳} {g : G} :
    g ∈ multiclassPredSet p a b S x ↔ ∃ j ∈ S g, p g x ∈ Set.Icc (a g j) (b g j) := by
  classical simp [multiclassPredSet]

/-- Upper-endpoint thresholding rule (`\label{eq:classification_thresholding_rule}`):
`S_g(τ) = {j ∈ ι g : b_{g, j} ≥ τ}`. -/
def thresholdSelection [∀ g, Fintype (ι g)] (b : ∀ g : G, ι g → ℝ) (τ : ℝ) (g : G) :
    Finset (ι g) :=
  let _ := Classical.decPred fun j : ι g ↦ τ ≤ b g j
  Finset.univ.filter fun j ↦ τ ≤ b g j

@[simp]
lemma mem_thresholdSelection_iff [∀ g, Fintype (ι g)] {b : ∀ g : G, ι g → ℝ} {τ : ℝ} {g : G}
    {j : ι g} : j ∈ thresholdSelection b τ g ↔ τ ≤ b g j := by
  classical simp [thresholdSelection]

/-- The population class prior `π_g = ℙ(Y = g)` (`\label{sec:task_2}`). -/
def classPrior [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → G) (g : G) : ℝ :=
  μ.real {ω | Y ω = g}

lemma classPrior_def [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → G) (g : G) :
    classPrior μ Y g = μ.real {ω | Y ω = g} := rfl

@[simp]
lemma classPrior_nonneg [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → G) (g : G) :
    0 ≤ classPrior μ Y g := measureReal_nonneg

/-- The uncovered prediction mass `t_g = 1 - ∑_{j : ι₀} m_j` (`\label{sec:task_2}`). -/
def uncoveredMass {ι₀ : Type*} [Fintype ι₀] (m : ι₀ → ℝ) : ℝ := 1 - ∑ j : ι₀, m j

lemma uncoveredMass_def {ι₀ : Type*} [Fintype ι₀] (m : ι₀ → ℝ) :
    uncoveredMass m = 1 - ∑ j : ι₀, m j := rfl

/-- Upper-endpoint miscoverage certificate `Γ_g^up(S_g)` (`\label{thm:mc_error}`):
`Γ_g^up(S_g) = (t_g + ∑_{j ∉ S_g} m_{g, j} * b_{g, j}) / π_g`. -/
def gammaUp {ι₀ : Type*} [Fintype ι₀] (m b : ι₀ → ℝ) (π₀ : ℝ) (S : Finset ι₀) : ℝ :=
  let _ := Classical.decEq ι₀
  (uncoveredMass m + ∑ j ∈ Sᶜ, m j * b j) / π₀

lemma gammaUp_def {ι₀ : Type*} [Fintype ι₀] (m b : ι₀ → ℝ) (π₀ : ℝ) (S : Finset ι₀) :
    gammaUp m b π₀ S =
      (let _ := Classical.decEq ι₀; (uncoveredMass m + ∑ j ∈ Sᶜ, m j * b j) / π₀) := rfl

/-- Lower-endpoint miscoverage certificate `Γ_g^low(S_g)` (`\label{thm:mc_error}`):
`Γ_g^low(S_g) = 1 - (∑_{j ∈ S_g} m_{g, j} * a_{g, j}) / π_g`. -/
def gammaLow {ι₀ : Type*} (m a : ι₀ → ℝ) (π₀ : ℝ) (S : Finset ι₀) : ℝ :=
  1 - (∑ j ∈ S, m j * a j) / π₀

lemma gammaLow_def {ι₀ : Type*} (m a : ι₀ → ℝ) (π₀ : ℝ) (S : Finset ι₀) :
    gammaLow m a π₀ S = 1 - (∑ j ∈ S, m j * a j) / π₀ := rfl

/-- Two-sided class-conditional miscoverage certificate `Γ_g(S_g)` (`\label{thm:mc_error}`):
`Γ_g(S_g) = min(Γ_g^up(S_g), Γ_g^low(S_g))`. -/
def gammaCert {ι₀ : Type*} [Fintype ι₀] (m a b : ι₀ → ℝ) (π₀ : ℝ) (S : Finset ι₀) : ℝ :=
  min (gammaUp m b π₀ S) (gammaLow m a π₀ S)

lemma gammaCert_def {ι₀ : Type*} [Fintype ι₀] (m a b : ι₀ → ℝ) (π₀ : ℝ) (S : Finset ι₀) :
    gammaCert m a b π₀ S = min (gammaUp m b π₀ S) (gammaLow m a π₀ S) := rfl

/-- When the intervals partition the prediction range (`∑ j, m j = 1`), `uncoveredMass m = 0` and
`gammaUp m b π₀ S = (∑ j ∈ Sᶜ, m j * b j) / π₀`. -/
lemma gammaUp_eq_of_sum_eq_one {ι₀ : Type*} [Fintype ι₀] {m b : ι₀ → ℝ}
    (hm : ∑ j : ι₀, m j = 1) (π₀ : ℝ) (S : Finset ι₀) :
    gammaUp m b π₀ S = (let _ := Classical.decEq ι₀; (∑ j ∈ Sᶜ, m j * b j) / π₀) := by
  classical simp [gammaUp, uncoveredMass, hm]

variable [MeasurableSpace Ω] (μ : Measure Ω)

/-- One-vs-rest PICPI joint probability bounds: if `[a_j, b_j]` is a PICPI for the binary indicator
`1(Y = g)` with respect to `p_g(X)`, then
`m_{g, j} * a_j ≤ ℙ(p_g(X) ∈ [a_j, b_j] ∧ Y = g) ≤ m_{g, j} * b_j`. -/
lemma predMass_mul_endpoints_le_inter_of_isPICPI [DecidableEq G] [IsFiniteMeasure μ]
    {p_g : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → G} {g : G} {a_j b_j : ℝ}
    (hA : MeasurableSet {ω | p_g (X ω) ∈ Set.Icc a_j b_j})
    (h_picpi : IsPICPI μ p_g X (fun ω ↦ if Y ω = g then (1 : ℝ) else 0) (Set.Icc a_j b_j)) :
    predMass μ p_g X (Set.Icc a_j b_j) * a_j ≤
        μ.real ({ω | p_g (X ω) ∈ Set.Icc a_j b_j} ∩ {ω | Y ω = g}) ∧
      μ.real ({ω | p_g (X ω) ∈ Set.Icc a_j b_j} ∩ {ω | Y ω = g}) ≤
        predMass μ p_g X (Set.Icc a_j b_j) * b_j := by
  set I_j := Set.Icc a_j b_j
  set A_j := {ω | p_g (X ω) ∈ I_j}
  have h_ind_eq : {ω | (if Y ω = g then (1 : ℝ) else 0) = 1} = {ω | Y ω = g} := by
    ext ω; by_cases h : Y ω = g <;> simp [h]
  by_cases hA0 : μ A_j = 0
  · have h_inter0 : μ (A_j ∩ {ω | Y ω = g}) = 0 := measure_mono_null Set.inter_subset_left hA0
    have hm0 : predMass μ p_g X I_j = 0 := by
      rw [predMass_def]
      simp [A_j, measureReal_def, hA0]
    simp [measureReal_def, h_inter0, hm0]
  · have hm_pos : 0 < predMass μ p_g X I_j := ENNReal.toReal_pos hA0 (measure_ne_top μ A_j)
    have h_mem := h_picpi hm_pos
    have h_inter := predMass_mul_condOutcomeProb_eq_inter μ
      (Y := fun ω ↦ if Y ω = g then (1 : ℝ) else 0) hA
    rw [h_ind_eq] at h_inter; rw [← h_inter]
    exact ⟨mul_le_mul_of_nonneg_left h_mem.1 hm_pos.le,
      mul_le_mul_of_nonneg_left h_mem.2 hm_pos.le⟩

/-- Class-conditional miscoverage upper bound (`\label{thm:mc_error}`): for any class `g : G` with
`π_g = classPrior μ Y g > 0`, any pairwise disjoint collection of one-vs-rest PICPIs
`{[a g j, b g j]}_{j : ι g}`, and any selected index subsets `S`,
`ℙ(Y ∉ C_mc(X; S) | Y = g) ≤ Γ_g(S_g)`. -/
theorem multiclass_cond_miscoverage_le_gamma [Fintype G] [DecidableEq G] [∀ g, Fintype (ι g)]
    [IsProbabilityMeasure μ] {p : G → 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → G}
    {a b : ∀ g : G, ι g → ℝ} (S : ∀ g : G, Finset (ι g)) (g : G)
    (h_disj : (Set.univ : Set (ι g)).PairwiseDisjoint fun j : ι g ↦ Set.Icc (a g j) (b g j))
    (hA : ∀ j : ι g, MeasurableSet {ω | p g (X ω) ∈ Set.Icc (a g j) (b g j)})
    (hY_g : MeasurableSet {ω | Y ω = g})
    (h_picpi : ∀ j : ι g,
      IsPICPI μ (p g) X (fun ω ↦ if Y ω = g then (1 : ℝ) else 0) (Set.Icc (a g j) (b g j)))
    (hπ : 0 < classPrior μ Y g) :
    (μ[|{ω | Y ω = g}]).real {ω | Y ω ∉ multiclassPredSet p a b S (X ω)} ≤
      gammaCert (fun j : ι g ↦ predMass μ (p g) X (Set.Icc (a g j) (b g j)))
        (a g) (b g) (classPrior μ Y g) (S g) := by
  classical
  set m : ι g → ℝ := fun j ↦ predMass μ (p g) X (Set.Icc (a g j) (b g j))
  set π₀ := classPrior μ Y g
  set A : ι g → Set Ω := fun j ↦ {ω | p g (X ω) ∈ Set.Icc (a g j) (b g j)}
  set A₀ : Set Ω := (⋃ j : ι g, A j)ᶜ
  set E_g : Set Ω := {ω | Y ω = g}
  set M_err : Set Ω := {ω | Y ω ∉ multiclassPredSet p a b S (X ω)}
  have hA_disj : (Set.univ : Set (ι g)).PairwiseDisjoint A := by
    intro i hi j hj hij; change Disjoint (A i) (A j); rw [Set.disjoint_left]
    exact fun _ hωi hωj ↦ Set.disjoint_left.mp (h_disj hi hj hij) hωi hωj
  have h_union_mass : μ.real (⋃ j : ι g, A j) = ∑ j : ι g, m j := by
    have h_eq : (⋃ j : ι g, A j) = ⋃ j ∈ (Finset.univ : Finset (ι g)), A j := by simp
    rw [h_eq, measureReal_biUnion_finset
      (fun i _ j _ hij ↦ hA_disj (Set.mem_univ i) (Set.mem_univ j) hij) (fun j _ ↦ hA j)]
    rfl
  have hA₀_mass : μ.real A₀ = uncoveredMass m := by
    unfold uncoveredMass
    rw [← h_union_mass, measureReal_compl (MeasurableSet.iUnion hA), probReal_univ]
  have h_cond_eq : (μ[|E_g]).real M_err = μ.real (E_g ∩ M_err) / π₀ := by
    simp only [measureReal_def, ProbabilityTheory.cond_apply hY_g, π₀, classPrior, E_g]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  have h_err_sub : E_g ∩ M_err ⊆ (A₀ ∩ E_g) ∪ ⋃ j ∈ (S g)ᶜ, (A j ∩ E_g) := by
    intro ω ⟨hωY, hωM⟩
    simp only [E_g, M_err, Set.mem_ofPred_eq] at hωY hωM
    rw [hωY, mem_multiclassPredSet_iff] at hωM; push Not at hωM
    by_cases hωU : ω ∈ ⋃ j : ι g, A j
    · rcases Set.mem_iUnion.mp hωU with ⟨j, hωj⟩
      refine Or.inr (Set.mem_biUnion ?_ ⟨hωj, hωY⟩)
      rw [Finset.mem_coe, Finset.mem_compl]
      exact fun hjS ↦ hωM j hjS hωj
    · exact Or.inl ⟨hωU, hωY⟩
  have h_up_num : μ.real (E_g ∩ M_err) ≤ uncoveredMass m + ∑ j ∈ (S g)ᶜ, m j * b g j := by
    calc μ.real (E_g ∩ M_err)
      _ ≤ μ.real ((A₀ ∩ E_g) ∪ ⋃ j ∈ (S g)ᶜ, (A j ∩ E_g)) :=
        measureReal_mono h_err_sub (measure_ne_top μ _)
      _ ≤ μ.real (A₀ ∩ E_g) + μ.real (⋃ j ∈ (S g)ᶜ, (A j ∩ E_g)) := measureReal_union_le _ _
      _ ≤ μ.real A₀ + ∑ j ∈ (S g)ᶜ, μ.real (A j ∩ E_g) :=
        add_le_add (measureReal_mono Set.inter_subset_left (measure_ne_top μ _))
          (measureReal_biUnion_finset_le _ _)
      _ ≤ uncoveredMass m + ∑ j ∈ (S g)ᶜ, m j * b g j := by
        rw [hA₀_mass]; gcongr with j _
        exact (predMass_mul_endpoints_le_inter_of_isPICPI μ (hA j) (h_picpi j)).2
  have h_part_Eg : (E_g ∩ M_err) ∪ (⋃ j ∈ S g, (A j ∩ E_g)) = E_g := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, E_g, M_err,
      Set.mem_ofPred_eq]
    refine ⟨by rintro (⟨hY, _⟩ | ⟨j, _, _, hY⟩) <;> exact hY, fun hY ↦ ?_⟩
    by_cases hM : Y ω ∈ multiclassPredSet p a b S (X ω)
    · rw [hY, mem_multiclassPredSet_iff] at hM
      rcases hM with ⟨j, hjS, hωj⟩; exact Or.inr ⟨j, hjS, hωj, hY⟩
    · exact Or.inl ⟨hY, hM⟩
  have h_disj_Eg : Disjoint (E_g ∩ M_err) (⋃ j ∈ S g, (A j ∩ E_g)) := by
    rw [Set.disjoint_left]; intro ω ⟨hωY, hωM⟩ hωU
    rcases Set.mem_iUnion₂.mp hωU with ⟨j, hjS, hωj, _⟩
    simp only [E_g, Set.mem_ofPred_eq] at hωY
    exact hωM (by rw [hωY, mem_multiclassPredSet_iff]; exact ⟨j, hjS, hωj⟩)
  have h_meas_keep : MeasurableSet (⋃ j ∈ S g, (A j ∩ E_g)) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦ (hA j).inter hY_g
  have h_keep_mass : μ.real (⋃ j ∈ S g, (A j ∩ E_g)) = ∑ j ∈ S g, μ.real (A j ∩ E_g) :=
    measureReal_biUnion_finset
      (fun i _ j _ hij ↦ (hA_disj (Set.mem_univ i) (Set.mem_univ j) hij).mono
        Set.inter_subset_left Set.inter_subset_left)
      (fun j _ ↦ (hA j).inter hY_g)
  have h_sum_Eg : μ.real (E_g ∩ M_err) + ∑ j ∈ S g, μ.real (A j ∩ E_g) = π₀ := by
    rw [← h_keep_mass,
      ← measureReal_union h_disj_Eg h_meas_keep (measure_ne_top μ _) (measure_ne_top μ _),
      h_part_Eg]; rfl
  have h_low_num : μ.real (E_g ∩ M_err) ≤ π₀ - ∑ j ∈ S g, m j * a g j := by
    have h_keep_ge : ∑ j ∈ S g, m j * a g j ≤ ∑ j ∈ S g, μ.real (A j ∩ E_g) :=
      Finset.sum_le_sum fun j _ ↦ (predMass_mul_endpoints_le_inter_of_isPICPI μ (hA j)
        (h_picpi j)).1
    linarith
  rw [h_cond_eq]
  refine le_min (div_le_div_of_nonneg_right h_up_num hπ.le) ?_
  unfold gammaLow
  calc μ.real (E_g ∩ M_err) / π₀
    _ ≤ (π₀ - ∑ j ∈ S g, m j * a g j) / π₀ := div_le_div_of_nonneg_right h_low_num hπ.le
    _ = 1 - (∑ j ∈ S g, m j * a g j) / π₀ := by rw [sub_div, div_self hπ.ne']

/-- Exactness upper bound over all admissible one-vs-rest conditional laws
(`\label{thm:mc_error}`): for any `μ₀ ∈ [0, 1]` and `μ_cond j ∈ [a j, b j]` satisfying
`uncoveredMass m * μ₀ + ∑ j, m j * μ_cond j = π₀`, the miscoverage ratio is at most
`gammaCert m a b π₀ S`. -/
theorem multiclass_gamma_le_of_admissible {ι₀ : Type*} [Fintype ι₀]
    {m a b : ι₀ → ℝ} {π₀ : ℝ} (S : Finset ι₀) {μ₀ : ℝ} {μ_cond : ι₀ → ℝ}
    (hm : ∀ j : ι₀, 0 ≤ m j) (ht : 0 ≤ uncoveredMass m) (hπ : 0 < π₀)
    (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ j : ι₀, μ_cond j ∈ Set.Icc (a j) (b j))
    (h_tot : uncoveredMass m * μ₀ + ∑ j : ι₀, m j * μ_cond j = π₀) :
    (let _ := Classical.decEq ι₀;
      (uncoveredMass m * μ₀ + ∑ j ∈ Sᶜ, m j * μ_cond j) / π₀) ≤
      gammaCert m a b π₀ S := by
  classical
  have h_split : ∑ j : ι₀, m j * μ_cond j =
      (∑ j ∈ S, m j * μ_cond j) + ∑ j ∈ Sᶜ, m j * μ_cond j := by rw [Finset.sum_add_sum_compl]
  refine le_min ?_ ?_
  · unfold gammaUp
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_of_le_one_right ht hμ₀.2)
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hμ j).2 (hm j))) hπ.le
  · unfold gammaLow
    have h_keep : ∑ j ∈ S, m j * a j ≤ ∑ j ∈ S, m j * μ_cond j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hμ j).1 (hm j)
    have h_num : uncoveredMass m * μ₀ + ∑ j ∈ Sᶜ, m j * μ_cond j ≤
        π₀ - ∑ j ∈ S, m j * a j := by linarith
    calc (uncoveredMass m * μ₀ + ∑ j ∈ Sᶜ, m j * μ_cond j) / π₀
      _ ≤ (π₀ - ∑ j ∈ S, m j * a j) / π₀ := div_le_div_of_nonneg_right h_num hπ.le
      _ = 1 - (∑ j ∈ S, m j * a j) / π₀ := by rw [sub_div, div_self hπ.ne']

/-- Worst-case attainment over admissible conditional laws (`\label{thm:mc_error}`, Appendix
`\label{proof_thm:mc_error}`): whenever `∑ j, m j * a j ≤ π₀ ≤ uncoveredMass m + ∑ j, m j * b j`,
there exist `μ₀ ∈ [0, 1]` and `μ_cond j ∈ [a j, b j]` satisfying
`uncoveredMass m * μ₀ + ∑ j, m j * μ_cond j = π₀` whose miscoverage ratio attains
`gammaCert m a b π₀ S`. -/
theorem multiclass_gamma_exact_worst_case {ι₀ : Type*} [Fintype ι₀]
    {m a b : ι₀ → ℝ} {π₀ : ℝ} (S : Finset ι₀)
    (hab : ∀ j : ι₀, a j ≤ b j) (hπ : 0 < π₀)
    (h_lower : ∑ j : ι₀, m j * a j ≤ π₀)
    (h_upper : π₀ ≤ uncoveredMass m + ∑ j : ι₀, m j * b j) :
    ∃ μ₀ ∈ Set.Icc (0 : ℝ) 1, ∃ μ_cond : ι₀ → ℝ,
      (∀ j : ι₀, μ_cond j ∈ Set.Icc (a j) (b j)) ∧
      uncoveredMass m * μ₀ + ∑ j : ι₀, m j * μ_cond j = π₀ ∧
      (let _ := Classical.decEq ι₀;
        (uncoveredMass m * μ₀ + ∑ j ∈ Sᶜ, m j * μ_cond j) / π₀) =
        gammaCert m a b π₀ S := by
  classical
  set t := uncoveredMass m
  set U := t + ∑ j ∈ Sᶜ, m j * b j
  set L := π₀ - ∑ j ∈ S, m j * a j
  have h_sum_a : ∑ j : ι₀, m j * a j = (∑ j ∈ S, m j * a j) + ∑ j ∈ Sᶜ, m j * a j := by
    rw [Finset.sum_add_sum_compl]
  have h_sum_b : ∑ j : ι₀, m j * b j = (∑ j ∈ S, m j * b j) + ∑ j ∈ Sᶜ, m j * b j := by
    rw [Finset.sum_add_sum_compl]
  by_cases hUL : U ≤ L
  · set A_S := ∑ j ∈ S, m j * a j
    set B_S := ∑ j ∈ S, m j * b j
    have hA_le : A_S ≤ π₀ - U := by linarith
    have hB_ge : π₀ - U ≤ B_S := by linarith
    set lam : ℝ := if B_S = A_S then 0 else (π₀ - U - A_S) / (B_S - A_S)
    have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [lam]; split_ifs with hBA
      · simp
      · have hBA_pos : 0 < B_S - A_S := sub_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm hBA))
        exact ⟨div_nonneg (by linarith) hBA_pos.le, (div_le_one hBA_pos).mpr (by linarith)⟩
    let μ_cond : ι₀ → ℝ := fun j ↦ if j ∈ S then (1 - lam) * a j + lam * b j else b j
    have h_sum_S : ∑ j ∈ S, m j * μ_cond j = π₀ - U := by
      have h_lin : ∑ j ∈ S, m j * μ_cond j = (1 - lam) * A_S + lam * B_S := by
        calc ∑ j ∈ S, m j * μ_cond j
          _ = ∑ j ∈ S, ((1 - lam) * (m j * a j) + lam * (m j * b j)) :=
            Finset.sum_congr rfl fun j hj ↦ by simp only [μ_cond, hj, ↓reduceIte]; ring
          _ = (1 - lam) * A_S + lam * B_S := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [h_lin]; dsimp [lam]; split_ifs with hBA
      · linarith
      · have hBA_ne : B_S - A_S ≠ 0 := sub_ne_zero.mpr hBA
        calc (1 - (π₀ - U - A_S) / (B_S - A_S)) * A_S + (π₀ - U - A_S) / (B_S - A_S) * B_S
          _ = A_S + (π₀ - U - A_S) / (B_S - A_S) * (B_S - A_S) := by ring
          _ = A_S + (π₀ - U - A_S) := by rw [div_mul_cancel₀ _ hBA_ne]
          _ = π₀ - U := by ring
    have h_sum_compl : ∑ j ∈ Sᶜ, m j * μ_cond j = ∑ j ∈ Sᶜ, m j * b j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [μ_cond, Finset.mem_compl.mp hj]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, μ_cond, fun j ↦ ?_, ?_, ?_⟩
    · dsimp [μ_cond]; split_ifs
      · exact ⟨by nlinarith [hab j, hlam_Icc.1, hlam_Icc.2],
          by nlinarith [hab j, hlam_Icc.1, hlam_Icc.2]⟩
      · exact ⟨hab j, le_rfl⟩
    · rw [← Finset.sum_add_sum_compl S (fun j ↦ m j * μ_cond j), h_sum_S, h_sum_compl]
      dsimp [U]; ring
    · dsimp only
      rw [h_sum_compl, mul_one]; unfold gammaCert gammaUp gammaLow
      refine (min_eq_left ?_).symm
      have hL_div : L / π₀ = 1 - A_S / π₀ := by dsimp [L, A_S]; rw [sub_div, div_self hπ.ne']
      rw [← hL_div]; exact div_le_div_of_nonneg_right hUL hπ.le
  · push Not at hUL
    set A_compl := ∑ j ∈ Sᶜ, m j * a j
    have hA_le_L : A_compl ≤ L := by linarith
    have hU_gt_A : A_compl < U := hA_le_L.trans_lt hUL
    set lam : ℝ := (L - A_compl) / (U - A_compl)
    have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    let μ_cond : ι₀ → ℝ := fun j ↦ if j ∈ S then a j else (1 - lam) * a j + lam * b j
    have h_sum_S : ∑ j ∈ S, m j * μ_cond j = ∑ j ∈ S, m j * a j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [μ_cond, hj]
    have h_compl_eq : t * lam + ∑ j ∈ Sᶜ, m j * μ_cond j = L := by
      have h_lin : t * lam + ∑ j ∈ Sᶜ, m j * μ_cond j = (1 - lam) * A_compl + lam * U := by
        calc t * lam + ∑ j ∈ Sᶜ, m j * μ_cond j
          _ = t * lam + ∑ j ∈ Sᶜ, ((1 - lam) * (m j * a j) + lam * (m j * b j)) := by
            congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [μ_cond, Finset.mem_compl.mp hj, ↓reduceIte]; ring
          _ = (1 - lam) * A_compl + lam * U := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            dsimp [A_compl, U]; ring
      rw [h_lin]
      have hUA_ne : U - A_compl ≠ 0 := (sub_pos.mpr hU_gt_A).ne'
      calc (1 - lam) * A_compl + lam * U
        _ = A_compl + (L - A_compl) / (U - A_compl) * (U - A_compl) := by dsimp [lam]; ring
        _ = A_compl + (L - A_compl) := by rw [div_mul_cancel₀ _ hUA_ne]
        _ = L := by ring
    refine ⟨lam, hlam_Icc, μ_cond, fun j ↦ ?_, ?_, ?_⟩
    · dsimp [μ_cond]; split_ifs
      · exact ⟨le_rfl, hab j⟩
      · exact ⟨by nlinarith [hab j, hlam_Icc.1, hlam_Icc.2],
          by nlinarith [hab j, hlam_Icc.1, hlam_Icc.2]⟩
    · rw [← Finset.sum_add_sum_compl S (fun j ↦ m j * μ_cond j), h_sum_S]; linarith [h_compl_eq]
    · dsimp only
      rw [h_compl_eq]; unfold gammaCert gammaUp gammaLow
      have hL_div : L / π₀ = 1 - (∑ j ∈ S, m j * a j) / π₀ := by
        dsimp [L]; rw [sub_div, div_self hπ.ne']
      rw [hL_div]; refine (min_eq_right ?_).symm
      rw [← hL_div]; exact div_le_div_of_nonneg_right hUL.le hπ.le

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace α]
    (t : Finset β) (f : β → Measure α) (s : Set α) :
    (∑ x ∈ t, f x) s = ∑ x ∈ t, f x s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measureReal_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (s : Set α) :
    let μ : Measure α := ∑ x : α, ENNReal.ofReal (w x) • Measure.dirac x
    μ.real s = ∑ x : α, s.indicator w x := by
  intro μ
  have hs : MeasurableSet s := (Set.toFinite s).measurableSet
  have h_apply : μ s = ∑ x : α, s.indicator (fun x ↦ ENNReal.ofReal (w x)) x := by
    dsimp only [μ]
    rw [finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hx : x ∈ s <;> simp [hx]
  rw [measureReal_def, h_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ s
    · simp [hx, ENNReal.toReal_ofReal (hw x)]
    · simp [hx]
  · intro x _
    by_cases hx : x ∈ s <;> simp [hx]

private lemma exists_mem_Icc_not_mem_iUnion {ι₀ : Type*} [Finite ι₀] {a b : ι₀ → ℝ}
    (h_disj : (Set.univ : Set ι₀).PairwiseDisjoint fun j : ι₀ ↦ Set.Icc (a j) (b j))
    (ha0 : ∀ j : ι₀, 0 ≤ a j) (hab : ∀ j : ι₀, a j ≤ b j) (hb1 : ∀ j : ι₀, b j ≤ 1)
    (h_ne : ∀ j : ι₀, Set.Icc (a j) (b j) ≠ Set.Icc (0 : ℝ) 1) :
    ∃ z₀ ∈ Set.Icc (0 : ℝ) 1, ∀ j : ι₀, z₀ ∉ Set.Icc (a j) (b j) := by
  classical
  have := Fintype.ofFinite ι₀
  by_cases hne : Nonempty ι₀
  · rcases hne with ⟨j₀⟩
    by_contra h_cov
    push Not at h_cov
    set U : Set ℝ := Set.Icc (a j₀) (b j₀)
    set V : Set ℝ := ⋃ j ∈ (Finset.univ.erase j₀), Set.Icc (a j) (b j)
    have hU_closed : IsClosed U := isClosed_Icc
    have hV_closed : IsClosed V :=
      (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦ isClosed_Icc
    have h_sub : Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      intro x hx
      rcases h_cov x hx with ⟨j, hj⟩
      by_cases hjj : j = j₀
      · subst hjj; exact Or.inl hj
      · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j⟩) hj)
    have hUV_disj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro x hxU hxV
      rcases Set.mem_iUnion₂.mp hxV with ⟨j, hj_er, hxj⟩
      exact Set.disjoint_left.mp
        (h_disj (Set.mem_univ j₀) (Set.mem_univ j) (Finset.ne_of_mem_erase hj_er).symm) hxU hxj
    have h_pre : Set.Icc (0 : ℝ) 1 ⊆ U ∨ Set.Icc (0 : ℝ) 1 ⊆ V :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc)
        U V hU_closed hV_closed h_sub
        (by rw [Set.disjoint_iff_inter_eq_empty.mp hUV_disj, Set.inter_empty])
    have ha_in_01 : a j₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0 j₀, (hab j₀).trans (hb1 j₀)⟩
    have ha_in_U : a j₀ ∈ U := ⟨le_rfl, hab j₀⟩
    rcases h_pre with h01_U | h01_V
    · exact h_ne j₀ (Set.Subset.antisymm (Set.Icc_subset_Icc (ha0 j₀) (hb1 j₀)) h01_U)
    · exact Set.disjoint_left.mp hUV_disj ha_in_U (h01_V ha_in_01)
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun j ↦ (hne ⟨j⟩).elim⟩

universe u

/-- Probability-space realization witness for exactness in `\label{thm:mc_error}`: given any
pairwise disjoint intervals `{[a j, b j]}_{j : ι₀}` inside `[0, 1]` with nonnegative masses
`∑ j, m j ≤ 1`, realizability of positive uncovered mass
(`0 < uncoveredMass m → ∀ j, Set.Icc (a j) (b j) ≠ Set.Icc 0 1`), and prior `π₀ > 0` satisfying
the admissibility bounds `∑ j, m j * a j ≤ π₀ ≤ uncoveredMass m + ∑ j, m j * b j`, there exists
an explicit probability space `(Option ι₀ × Bool, μ)` with a `[0, 1]`-valued probability predictor
`p : Bool → 𝒳 → ℝ` (`p true x + p false x = 1`) and PICPIs `{[a j, b j]}` whose true
class-conditional miscoverage probability equals `gammaCert m a b π₀ S`. -/
theorem multiclass_cond_miscoverage_attained {ι₀ : Type u} [Fintype ι₀]
    {m a b : ι₀ → ℝ} {π₀ : ℝ} (S : Finset ι₀)
    (h_disj : (Set.univ : Set ι₀).PairwiseDisjoint fun j : ι₀ ↦ Set.Icc (a j) (b j))
    (ha0 : ∀ j : ι₀, 0 ≤ a j) (hab : ∀ j : ι₀, a j ≤ b j) (hb1 : ∀ j : ι₀, b j ≤ 1)
    (hm : ∀ j : ι₀, 0 ≤ m j) (hm_sum : ∑ j : ι₀, m j ≤ 1) (hπ : 0 < π₀)
    (h_lower : ∑ j : ι₀, m j * a j ≤ π₀)
    (h_upper : π₀ ≤ uncoveredMass m + ∑ j : ι₀, m j * b j)
    (h_uncov : 0 < uncoveredMass m → ∀ j : ι₀, Set.Icc (a j) (b j) ≠ Set.Icc (0 : ℝ) 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (𝒳 : Type u) (p : Bool → 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → Bool),
      (∀ (g : Bool) (x : 𝒳), p g x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : 𝒳, p true x + p false x = 1) ∧
      (∀ j : ι₀, MeasurableSet {ω | p true (X ω) ∈ Set.Icc (a j) (b j)}) ∧
      MeasurableSet {ω | Y ω = true} ∧
      (∀ j : ι₀, predMass μ (p true) X (Set.Icc (a j) (b j)) = m j) ∧
      classPrior μ Y true = π₀ ∧
      (∀ j : ι₀, IsPICPI μ (p true) X (fun ω ↦ if Y ω = true then (1 : ℝ) else 0)
        (Set.Icc (a j) (b j))) ∧
      (μ[|{ω | Y ω = true}]).real {ω | true ∉ multiclassPredSet p (fun _ j ↦ a j)
        (fun _ j ↦ b j) (fun _ ↦ S) (X ω)} =
        gammaCert m a b π₀ S := by
  classical
  let : MeasurableSpace (Option ι₀ × Bool) := ⊤
  let : MeasurableSingletonClass (Option ι₀ × Bool) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ₀, hμ₀, μ_cond, hμ_cond, h_tot, h_att⟩ :=
    multiclass_gamma_exact_worst_case S hab hπ h_lower h_upper
  set t := uncoveredMass m
  have ht_nonneg : 0 ≤ t := by dsimp only [t]; rw [uncoveredMass_def]; linarith
  have hz₀_ex : ∃ z₀ ∈ Set.Icc (0 : ℝ) 1, 0 < t → ∀ j : ι₀, z₀ ∉ Set.Icc (a j) (b j) := by
    by_cases ht : 0 < t
    · obtain ⟨z₀, hz₀_Icc, hz₀_out⟩ :=
        exists_mem_Icc_not_mem_iUnion h_disj ha0 hab hb1 (h_uncov ht)
      exact ⟨z₀, hz₀_Icc, fun _ ↦ hz₀_out⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h ↦ absurd h ht⟩
  rcases hz₀_ex with ⟨z₀, hz₀_Icc, hz₀_out⟩
  let w : Option ι₀ × Bool → ℝ := fun ω ↦
    match ω with
    | (none, true) => t * μ₀
    | (none, false) => t * (1 - μ₀)
    | (some j, true) => m j * μ_cond j
    | (some j, false) => m j * (1 - μ_cond j)
  have hw_nonneg : ∀ ω, 0 ≤ w ω := by
    rintro (⟨_ | j, _ | _⟩)
    · exact mul_nonneg ht_nonneg (by linarith [hμ₀.2])
    · exact mul_nonneg ht_nonneg hμ₀.1
    · exact mul_nonneg (hm j) (by linarith [(hμ_cond j).2, hb1 j])
    · exact mul_nonneg (hm j) ((ha0 j).trans (hμ_cond j).1)
  have hw_sum_eq : ∑ ω : Option ι₀ × Bool, w ω = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Fintype.sum_bool, w]
    calc (t * μ₀ + t * (1 - μ₀)) + ∑ j : ι₀, (m j * μ_cond j + m j * (1 - μ_cond j))
      _ = t + ∑ j : ι₀, m j := by
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 1 := by dsimp only [t]; rw [uncoveredMass_def]; ring
  let μ : Measure (Option ι₀ × Bool) :=
    ∑ ω : Option ι₀ × Bool, ENNReal.ofReal (w ω) • Measure.dirac ω
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h_eq : μ Set.univ = ∑ ω : Option ι₀ × Bool, ENNReal.ofReal (w ω) := by
      dsimp only [μ]
      rw [finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
        Pi.one_apply, mul_one]
    rw [h_eq, ← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hw_nonneg ω), hw_sum_eq, ENNReal.ofReal_one]
  let p_true : Option ι₀ → ℝ := fun x ↦
    match x with
    | none => z₀
    | some j => (a j + b j) / 2
  let p : Bool → Option ι₀ → ℝ := fun g x ↦ if g then p_true x else 1 - p_true x
  have hp_Icc : ∀ (g : Bool) (x : Option ι₀), p g x ∈ Set.Icc (0 : ℝ) 1 := by
    intro g x
    have hpt : p_true x ∈ Set.Icc (0 : ℝ) 1 := by
      cases x with
      | none => exact hz₀_Icc
      | some j =>
        dsimp [p_true]
        exact ⟨by linarith [ha0 j, hab j], by linarith [hab j, hb1 j]⟩
    cases g <;> simp only [p, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc]
    · exact ⟨by linarith [hpt.2], by linarith [hpt.1]⟩
    · exact hpt
  have hp_sum_one : ∀ x : Option ι₀, p true x + p false x = 1 := by
    intro x; simp [p]
  let X : Option ι₀ × Bool → Option ι₀ := Prod.fst
  let Y : Option ι₀ × Bool → Bool := Prod.snd
  have hp_some_iff : ∀ (k j : ι₀) (y : Bool),
      p true (X (some k, y)) ∈ Set.Icc (a j) (b j) ↔ k = j := by
    intro k j y
    simp only [p, p_true, X, ↓reduceIte]
    constructor
    · intro hk
      by_contra hne
      have hmid_k : (a k + b k) / 2 ∈ Set.Icc (a k) (b k) :=
        ⟨by linarith [hab k], by linarith [hab k]⟩
      exact Set.disjoint_left.mp (h_disj (Set.mem_univ k) (Set.mem_univ j) hne) hmid_k hk
    · rintro rfl
      exact ⟨by linarith [hab k], by linarith [hab k]⟩
  have h_predMass : ∀ j : ι₀, predMass μ (p true) X (Set.Icc (a j) (b j)) = m j := by
    intro j
    rw [predMass_def, measureReal_sum_dirac w hw_nonneg, Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Fintype.sum_bool]
    have hnone : ({ω | p true (X ω) ∈ Set.Icc (a j) (b j)} : Set (Option ι₀ × Bool)).indicator w
          (none, true) +
        ({ω | p true (X ω) ∈ Set.Icc (a j) (b j)} : Set (Option ι₀ × Bool)).indicator w
          (none, false) = 0 := by
      rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
      · have hw1 : w (none, true) = 0 := by simp [w, ← ht0]
        have hw2 : w (none, false) = 0 := by simp [w, ← ht0]
        simp [Set.indicator_apply, hw1, hw2]
      · have h1 : (none, true) ∉ {ω : Option ι₀ × Bool | p true (X ω) ∈ Set.Icc (a j) (b j)} := by
          simpa [p, p_true, X] using hz₀_out ht_pos j
        have h2 : (none, false) ∉ {ω : Option ι₀ × Bool | p true (X ω) ∈ Set.Icc (a j) (b j)} := by
          simpa [p, p_true, X] using hz₀_out ht_pos j
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
    have hsome : ∀ k : ι₀,
        ({ω | p true (X ω) ∈ Set.Icc (a j) (b j)} : Set (Option ι₀ × Bool)).indicator w
            (some k, true) +
          ({ω | p true (X ω) ∈ Set.Icc (a j) (b j)} : Set (Option ι₀ × Bool)).indicator w
            (some k, false) =
          if k = j then m j else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        have h1 : (some k, true) ∈ {ω : Option ι₀ × Bool | p true (X ω) ∈ Set.Icc (a k) (b k)} :=
          (hp_some_iff k k true).mpr rfl
        have h2 : (some k, false) ∈
            {ω : Option ι₀ × Bool | p true (X ω) ∈ Set.Icc (a k) (b k)} :=
          (hp_some_iff k k false).mpr rfl
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        simp only [↓reduceIte, w]; ring
      · have h1 : (some k, true) ∉ {ω : Option ι₀ × Bool | p true (X ω) ∈ Set.Icc (a j) (b j)} :=
          fun h ↦ hkj ((hp_some_iff k j true).mp h)
        have h2 : (some k, false) ∉
            {ω : Option ι₀ × Bool | p true (X ω) ∈ Set.Icc (a j) (b j)} :=
          fun h ↦ hkj ((hp_some_iff k j false).mp h)
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
        simp only [hkj, ↓reduceIte]
    rw [hnone, zero_add]
    simp only [hsome, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h_prior : classPrior μ Y true = π₀ := by
    rw [classPrior_def, measureReal_sum_dirac w hw_nonneg,
      Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Fintype.sum_bool]
    have hnone : ({ω | Y ω = true} : Set (Option ι₀ × Bool)).indicator w (none, true) +
        ({ω | Y ω = true} : Set (Option ι₀ × Bool)).indicator w (none, false) = t * μ₀ := by
      rw [Set.indicator_of_mem (rfl : Y (none, true) = true),
        Set.indicator_of_notMem (Bool.false_ne_true : Y (none, false) ≠ true), add_zero]
    have hsome : ∀ k : ι₀,
        ({ω | Y ω = true} : Set (Option ι₀ × Bool)).indicator w (some k, true) +
          ({ω | Y ω = true} : Set (Option ι₀ × Bool)).indicator w (some k, false) =
          m k * μ_cond k := by
      intro k
      rw [Set.indicator_of_mem (rfl : Y (some k, true) = true),
        Set.indicator_of_notMem (Bool.false_ne_true : Y (some k, false) ≠ true), add_zero]
    rw [hnone]
    simp_rw [hsome]
    exact h_tot
  have h_inter_eq : ∀ j : ι₀,
      μ.real ({ω | p true (X ω) ∈ Set.Icc (a j) (b j)} ∩ {ω | Y ω = true}) =
        m j * μ_cond j := by
    intro j
    rw [measureReal_sum_dirac w hw_nonneg, Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Fintype.sum_bool]
    set E_j : Set (Option ι₀ × Bool) :=
      {ω | p true (X ω) ∈ Set.Icc (a j) (b j)} ∩ {ω | Y ω = true}
    have hnone : E_j.indicator w (none, true) + E_j.indicator w (none, false) = 0 := by
      have h2 : (none, false) ∉ E_j := fun h ↦ Bool.false_ne_true h.2
      rw [Set.indicator_of_notMem h2, add_zero]
      rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
      · have hw1 : w (none, true) = 0 := by simp [w, ← ht0]
        simp [Set.indicator_apply, hw1]
      · have h1 : (none, true) ∉ E_j := fun h ↦ by
          have : z₀ ∈ Set.Icc (a j) (b j) := by simpa [p, p_true, X] using h.1
          exact hz₀_out ht_pos j this
        rw [Set.indicator_of_notMem h1]
    have hsome : ∀ k : ι₀,
        E_j.indicator w (some k, true) + E_j.indicator w (some k, false) =
          if k = j then m j * μ_cond j else 0 := by
      intro k
      have h2 : (some k, false) ∉ E_j := fun h ↦ Bool.false_ne_true h.2
      rw [Set.indicator_of_notMem h2, add_zero]
      by_cases hkj : k = j
      · subst hkj
        have h1 : (some k, true) ∈ E_j := ⟨(hp_some_iff k k true).mpr rfl, rfl⟩
        rw [Set.indicator_of_mem h1]
        simp only [↓reduceIte, w]
      · have h1 : (some k, true) ∉ E_j :=
          fun h ↦ hkj ((hp_some_iff k j true).mp h.1)
        rw [Set.indicator_of_notMem h1]
        simp only [hkj, ↓reduceIte]
    rw [hnone, zero_add]
    simp only [hsome, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h_picpi : ∀ j : ι₀, IsPICPI μ (p true) X
      (fun ω ↦ if Y ω = true then (1 : ℝ) else 0) (Set.Icc (a j) (b j)) := by
    intro j hm_pos
    have h_ind_eq : {ω : Option ι₀ × Bool | (if Y ω = true then (1 : ℝ) else 0) = 1} =
        {ω | Y ω = true} := by
      ext ω; by_cases h : Y ω = true <;> simp [h]
    have h_mul := predMass_mul_condOutcomeProb_eq_inter μ
      (Y := fun ω ↦ if Y ω = true then (1 : ℝ) else 0)
      (p := p true) (X := X) (I := Set.Icc (a j) (b j)) trivial
    rw [h_ind_eq, h_inter_eq j, h_predMass j] at h_mul
    rw [h_predMass j] at hm_pos
    have h_cond_eq : condOutcomeProb μ (p true) X
        (fun ω ↦ if Y ω = true then (1 : ℝ) else 0) (Set.Icc (a j) (b j)) = μ_cond j :=
      mul_left_cancel₀ hm_pos.ne' h_mul
    rw [h_cond_eq]
    exact hμ_cond j
  have h_err_eq : (μ[|{ω | Y ω = true}]).real
      {ω | true ∉ multiclassPredSet p (fun _ j ↦ a j) (fun _ j ↦ b j) (fun _ ↦ S) (X ω)} =
      gammaCert m a b π₀ S := by
    have h_cond : (μ[|{ω | Y ω = true}]).real
        {ω | true ∉ multiclassPredSet p (fun _ j ↦ a j) (fun _ j ↦ b j) (fun _ ↦ S) (X ω)} =
        μ.real ({ω | Y ω = true} ∩
          {ω | true ∉ multiclassPredSet p (fun _ j ↦ a j) (fun _ j ↦ b j) (fun _ ↦ S) (X ω)}) /
          π₀ := by
      rw [measureReal_def,
        ProbabilityTheory.cond_apply (μ := μ) (s := {ω | Y ω = true}) trivial,
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
      congr 1
      have h_prior' : (μ {ω | Y ω = true}).toReal = π₀ := h_prior
      rw [h_prior']
    rw [h_cond, ← h_att]
    congr 1
    rw [measureReal_sum_dirac w hw_nonneg, Fintype.sum_prod_type, Fintype.sum_option]
    have h_miss_some : ∀ k : ι₀,
        (true ∉ multiclassPredSet p (fun _ j ↦ a j) (fun _ j ↦ b j)
          (fun _ ↦ S) (X (some k, true))) ↔ k ∈ Sᶜ := by
      intro k
      rw [Finset.mem_compl, mem_multiclassPredSet_iff]
      constructor
      · intro h hkS
        exact h ⟨k, hkS, (hp_some_iff k k true).mpr rfl⟩
      · rintro hkS ⟨j, hjS, hj_mem⟩
        have hkj : k = j := (hp_some_iff k j true).mp hj_mem
        exact hkS (hkj ▸ hjS)
    simp only [Fintype.sum_bool]
    set E_inter : Set (Option ι₀ × Bool) := {ω | Y ω = true} ∩
      {ω | true ∉ multiclassPredSet p (fun _ j ↦ a j) (fun _ j ↦ b j) (fun _ ↦ S) (X ω)}
    have hnone_eq : E_inter.indicator w (none, true) + E_inter.indicator w (none, false) =
        t * μ₀ := by
      have h2 : (none, false) ∉ E_inter := fun h ↦ Bool.false_ne_true h.1
      rw [Set.indicator_of_notMem h2, add_zero]
      rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
      · have hw1 : w (none, true) = 0 := by simp [w, ← ht0]
        simp [Set.indicator_apply, hw1, ← ht0]
      · have h_miss_none : true ∉ multiclassPredSet p (fun _ j ↦ a j) (fun _ j ↦ b j)
            (fun _ ↦ S) (X (none, true)) := by
          rw [mem_multiclassPredSet_iff]
          rintro ⟨j, _, hj⟩
          exact hz₀_out ht_pos j (by simpa [p, p_true, X] using hj)
        have h1 : (none, true) ∈ E_inter := ⟨rfl, h_miss_none⟩
        rw [Set.indicator_of_mem h1]
    have hsome_eq : ∀ k : ι₀,
        E_inter.indicator w (some k, true) + E_inter.indicator w (some k, false) =
          if k ∈ Sᶜ then m k * μ_cond k else 0 := by
      intro k
      have h2 : (some k, false) ∉ E_inter := fun h ↦ Bool.false_ne_true h.1
      rw [Set.indicator_of_notMem h2, add_zero]
      by_cases hk : k ∈ Sᶜ
      · have h1 : (some k, true) ∈ E_inter := ⟨rfl, (h_miss_some k).mpr hk⟩
        rw [Set.indicator_of_mem h1]
        simp only [hk, ↓reduceIte, w]
      · have h1 : (some k, true) ∉ E_inter := fun h ↦ hk ((h_miss_some k).mp h.2)
        rw [Set.indicator_of_notMem h1]
        simp only [hk, ↓reduceIte]
    rw [hnone_eq]
    simp_rw [hsome_eq]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Option ι₀ × Bool, inferInstance, μ, hμ_prob, Option ι₀, p, X, Y,
    hp_Icc, hp_sum_one, fun _ ↦ trivial, trivial, h_predMass, h_prior, h_picpi, h_err_eq⟩

/-! ### Algorithm and Population-Optimal Multiclass Label Set
    (`\label{alg:mc_population_optimal}`, `\label{thm:mc_optimality}`) -/

/-- Expected multiclass prediction set size identity (`\label{eq:mc_expected_size}`, Appendix
`\label{proof_thm:mc_optimality}`): when the classwise intervals `{[a g j, b g j]}_{j : ι g}` are
pairwise disjoint for each class `g`, the expected cardinality `𝔼[|C_mc(X; S)|]` equals
`∑_{g : G} ∑_{j ∈ S g} m_{g, j}`. -/
theorem integral_card_multiclassPredSet_eq_sum [Fintype G] [IsFiniteMeasure μ]
    {p : G → 𝒳 → ℝ} {X : Ω → 𝒳} {a b : ∀ g : G, ι g → ℝ} (S : ∀ g : G, Finset (ι g))
    (h_disj : ∀ g : G,
      (Set.univ : Set (ι g)).PairwiseDisjoint fun j : ι g ↦ Set.Icc (a g j) (b g j))
    (hA : ∀ (g : G) (j : ι g), MeasurableSet {ω | p g (X ω) ∈ Set.Icc (a g j) (b g j)}) :
    ∫ ω, ((multiclassPredSet p a b S (X ω)).card : ℝ) ∂μ =
      ∑ g : G, ∑ j ∈ S g, predMass μ (p g) X (Set.Icc (a g j) (b g j)) := by
  classical
  set A : ∀ g : G, ι g → Set Ω := fun g j ↦ {ω | p g (X ω) ∈ Set.Icc (a g j) (b g j)}
  have h_pt : ∀ ω : Ω, ((multiclassPredSet p a b S (X ω)).card : ℝ) =
      ∑ g : G, ∑ j ∈ S g, (A g j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    have h_card : ((multiclassPredSet p a b S (X ω)).card : ℝ) =
        ∑ _g ∈ multiclassPredSet p a b S (X ω), (1 : ℝ) := by simp
    rw [h_card]; unfold multiclassPredSet; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs with hg
    · rcases mem_classAcceptanceRegion_iff.mp hg with ⟨j₀, hj₀S, hωj₀⟩
      have hωA : ω ∈ A g j₀ := hωj₀
      symm; rw [Finset.sum_eq_single j₀]
      · exact Set.indicator_of_mem hωA _
      · intro j _ hne
        exact Set.indicator_of_notMem
          (fun hωj ↦ Set.disjoint_left.mp
            (h_disj g (Set.mem_univ j₀) (Set.mem_univ j) hne.symm) hωj₀ hωj)
          (fun _ ↦ (1 : ℝ))
      · exact fun hj₀_notMem ↦ (hj₀_notMem hj₀S).elim
    · symm; refine Finset.sum_eq_zero fun j hjS ↦ ?_
      exact Set.indicator_of_notMem
        (fun hωj ↦ hg (mem_classAcceptanceRegion_iff.mpr ⟨j, hjS, hωj⟩))
        (fun _ ↦ (1 : ℝ))
  simp_rw [h_pt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hA g j))]
    exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (hA g j)
  · exact fun g _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_const (1 : ℝ)).indicator (hA g j)

/-- Keep-side feasibility condition (`\label{eq:mc_keep_problem}`,
`\label{alg:mc_population_optimal}`): `(1 - α) * π₀ ≤ ∑_{j ∈ S} m_j * a_j`. -/
def isKeepFeasible {ι₀ : Type*} (m a : ι₀ → ℝ) (π₀ α : ℝ) (S : Finset ι₀) : Prop :=
  (1 - α) * π₀ ≤ ∑ j ∈ S, m j * a j

/-- Drop-side feasibility condition (`\label{eq:mc_drop_problem}`,
`\label{alg:mc_population_optimal}`): `t + ∑_{j ∉ S} m_j * b_j ≤ α * π₀`. -/
def isDropFeasible {ι₀ : Type*} [Fintype ι₀] (m b : ι₀ → ℝ) (π₀ α : ℝ) (S : Finset ι₀) : Prop :=
  let _ := Classical.decEq ι₀
  uncoveredMass m + ∑ j ∈ Sᶜ, m j * b j ≤ α * π₀

/-- Equivalence of two-sided certificate feasibility with the union of drop-side and keep-side
feasibility (`\label{sec:task_2}`): when `0 < π₀`, `Γ(S) ≤ α` if and only if `S` is drop-side
feasible or keep-side feasible. -/
theorem gammaCert_le_iff_drop_or_keep {ι₀ : Type*} [Fintype ι₀]
    {m a b : ι₀ → ℝ} {π₀ α : ℝ} (hπ : 0 < π₀) (S : Finset ι₀) :
    gammaCert m a b π₀ S ≤ α ↔ isDropFeasible m b π₀ α S ∨ isKeepFeasible m a π₀ α S := by
  classical
  unfold gammaCert gammaUp gammaLow isDropFeasible isKeepFeasible
  rw [min_le_iff, div_le_iff₀ hπ, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hπ]

/-- The finite collection of certified feasible index subsets `{S ⊆ ι₀ : Γ(S) ≤ α}`
(`\label{eq:mc_population_opt}`). -/
def certifiedFeasibleSubsets {ι₀ : Type*} [Fintype ι₀]
    (m a b : ι₀ → ℝ) (π₀ α : ℝ) : Finset (Finset ι₀) :=
  let _ := Classical.decPred fun S : Finset ι₀ ↦ gammaCert m a b π₀ S ≤ α
  Finset.univ.filter fun S ↦ gammaCert m a b π₀ S ≤ α

lemma mem_certifiedFeasibleSubsets_iff {ι₀ : Type*} [Fintype ι₀]
    {m a b : ι₀ → ℝ} {π₀ α : ℝ} {S : Finset ι₀} :
    S ∈ certifiedFeasibleSubsets m a b π₀ α ↔ gammaCert m a b π₀ S ≤ α := by
  classical simp [certifiedFeasibleSubsets]

/-- The finite collection of keep-side feasible subsets (`\label{eq:mc_keep_problem}`). -/
def keepFeasibleSubsets {ι₀ : Type*} [Fintype ι₀]
    (m a : ι₀ → ℝ) (π₀ α : ℝ) : Finset (Finset ι₀) :=
  let _ := Classical.decPred fun S : Finset ι₀ ↦ isKeepFeasible m a π₀ α S
  Finset.univ.filter fun S ↦ isKeepFeasible m a π₀ α S

/-- The finite collection of drop-side feasible subsets (`\label{eq:mc_drop_problem}`). -/
def dropFeasibleSubsets {ι₀ : Type*} [Fintype ι₀]
    (m b : ι₀ → ℝ) (π₀ α : ℝ) : Finset (Finset ι₀) :=
  let _ := Classical.decPred fun S : Finset ι₀ ↦ isDropFeasible m b π₀ α S
  Finset.univ.filter fun S ↦ isDropFeasible m b π₀ α S

lemma mem_keepFeasibleSubsets_iff {ι₀ : Type*} [Fintype ι₀]
    {m a : ι₀ → ℝ} {π₀ α : ℝ} {S : Finset ι₀} :
    S ∈ keepFeasibleSubsets m a π₀ α ↔ isKeepFeasible m a π₀ α S := by
  classical simp [keepFeasibleSubsets]

lemma mem_dropFeasibleSubsets_iff {ι₀ : Type*} [Fintype ι₀]
    {m b : ι₀ → ℝ} {π₀ α : ℝ} {S : Finset ι₀} :
    S ∈ dropFeasibleSubsets m b π₀ α ↔ isDropFeasible m b π₀ α S := by
  classical simp [dropFeasibleSubsets]

/-- Keep-side subproblem solution (`\label{eq:mc_keep_problem}`). -/
def optimalKeepSubset {ι₀ : Type*} [Fintype ι₀]
    (m a : ι₀ → ℝ) (π₀ α : ℝ) : Option (Finset ι₀) :=
  let _ := Classical.decPred fun _ : Unit ↦ (keepFeasibleSubsets m a π₀ α).Nonempty
  if h : (keepFeasibleSubsets m a π₀ α).Nonempty then
    some (Classical.choose
      ((keepFeasibleSubsets m a π₀ α).exists_minimalFor (fun S ↦ ∑ j ∈ S, m j) h))
  else none

/-- Drop-side subproblem solution (`\label{eq:mc_drop_problem}`). -/
def optimalDropSubset {ι₀ : Type*} [Fintype ι₀]
    (m b : ι₀ → ℝ) (π₀ α : ℝ) : Option (Finset ι₀) :=
  let _ := Classical.decPred fun _ : Unit ↦ (dropFeasibleSubsets m b π₀ α).Nonempty
  if h : (dropFeasibleSubsets m b π₀ α).Nonempty then
    some (Classical.choose
      ((dropFeasibleSubsets m b π₀ α).exists_minimalFor (fun S ↦ ∑ j ∈ S, m j) h))
  else none

/-- Population-optimal retained interval set (`\label{alg:mc_population_optimal}`,
`\label{eq:mc_population_opt}`): selects a feasible subset `S_g*(α_g)` minimizing the retained
interval mass `∑_{j ∈ S} m_j` (falling back to `Finset.univ` if infeasible). -/
def optimalClassSubset {ι₀ : Type*} [Fintype ι₀]
    (m a b : ι₀ → ℝ) (π₀ α : ℝ) : Finset ι₀ :=
  let _ := Classical.decPred fun _ : Unit ↦ (certifiedFeasibleSubsets m a b π₀ α).Nonempty
  if h : (certifiedFeasibleSubsets m a b π₀ α).Nonempty then
    Classical.choose
      ((certifiedFeasibleSubsets m a b π₀ α).exists_minimalFor (fun S ↦ ∑ j ∈ S, m j) h)
  else Finset.univ

lemma optimalClassSubset_mem_and_min {ι₀ : Type*} [Fintype ι₀] {m a b : ι₀ → ℝ} {π₀ α : ℝ}
    (h : (certifiedFeasibleSubsets m a b π₀ α).Nonempty) :
    gammaCert m a b π₀ (optimalClassSubset m a b π₀ α) ≤ α ∧
      ∀ S : Finset ι₀, gammaCert m a b π₀ S ≤ α →
        ∑ j ∈ optimalClassSubset m a b π₀ α, m j ≤ ∑ j ∈ S, m j := by
  classical
  unfold optimalClassSubset; rw [dite_eq_left_of_eq_true (eq_true h)]
  have hspec := Classical.choose_spec
    ((certifiedFeasibleSubsets m a b π₀ α).exists_minimalFor (fun S ↦ ∑ j ∈ S, m j) h)
  refine ⟨mem_certifiedFeasibleSubsets_iff.mp hspec.1, fun S hS ↦ ?_⟩
  by_contra! hlt
  exact not_le_of_gt hlt (hspec.2 (mem_certifiedFeasibleSubsets_iff.mpr hS) hlt.le)

/-- Algorithm decomposition (`\label{alg:mc_population_optimal}`): when `0 < π₀`, the optimal
objective value of `optimalClassSubset` equals the minimum of the keep-side optimum
(`optimalKeepSubset`) and the drop-side optimum (`optimalDropSubset`), where infeasible
subproblems contribute `+∞` (`none`). -/
theorem optimalClassSubset_keep_or_drop {ι₀ : Type*} [Fintype ι₀]
    {m a b : ι₀ → ℝ} {π₀ α : ℝ} (hπ : 0 < π₀)
    (h_feas : (certifiedFeasibleSubsets m a b π₀ α).Nonempty) :
    ∃ S_sel : Finset ι₀,
      (optimalKeepSubset m a π₀ α = some S_sel ∨ optimalDropSubset m b π₀ α = some S_sel) ∧
      gammaCert m a b π₀ S_sel ≤ α ∧
      ∑ j ∈ S_sel, m j = ∑ j ∈ optimalClassSubset m a b π₀ α, m j := by
  classical
  have h_opt := optimalClassSubset_mem_and_min h_feas
  set S_opt := optimalClassSubset m a b π₀ α
  rcases (gammaCert_le_iff_drop_or_keep hπ S_opt).mp h_opt.1 with hdrop | hkeep
  · have h_ne : (dropFeasibleSubsets m b π₀ α).Nonempty :=
      ⟨S_opt, mem_dropFeasibleSubsets_iff.mpr hdrop⟩
    have h_eq_some : ∃ S_d, optimalDropSubset m b π₀ α = some S_d ∧
        isDropFeasible m b π₀ α S_d ∧ ∑ j ∈ S_d, m j ≤ ∑ j ∈ S_opt, m j := by
      unfold optimalDropSubset
      rw [dite_eq_left_of_eq_true (eq_true h_ne)]
      have hspec := Classical.choose_spec
        ((dropFeasibleSubsets m b π₀ α).exists_minimalFor (fun S ↦ ∑ j ∈ S, m j) h_ne)
      refine ⟨_, rfl, mem_dropFeasibleSubsets_iff.mp hspec.1, ?_⟩
      by_contra! hlt
      exact not_le_of_gt hlt (hspec.2 (mem_dropFeasibleSubsets_iff.mpr hdrop) hlt.le)
    rcases h_eq_some with ⟨S_d, h_eq_d, h_drop_d, h_le_d⟩
    have h_cert_d : gammaCert m a b π₀ S_d ≤ α :=
      (gammaCert_le_iff_drop_or_keep hπ S_d).mpr (Or.inl h_drop_d)
    exact ⟨S_d, Or.inr h_eq_d, h_cert_d, le_antisymm h_le_d (h_opt.2 S_d h_cert_d)⟩
  · have h_ne : (keepFeasibleSubsets m a π₀ α).Nonempty :=
      ⟨S_opt, mem_keepFeasibleSubsets_iff.mpr hkeep⟩
    have h_eq_some : ∃ S_k, optimalKeepSubset m a π₀ α = some S_k ∧
        isKeepFeasible m a π₀ α S_k ∧ ∑ j ∈ S_k, m j ≤ ∑ j ∈ S_opt, m j := by
      unfold optimalKeepSubset
      rw [dite_eq_left_of_eq_true (eq_true h_ne)]
      have hspec := Classical.choose_spec
        ((keepFeasibleSubsets m a π₀ α).exists_minimalFor (fun S ↦ ∑ j ∈ S, m j) h_ne)
      refine ⟨_, rfl, mem_keepFeasibleSubsets_iff.mp hspec.1, ?_⟩
      by_contra! hlt
      exact not_le_of_gt hlt (hspec.2 (mem_keepFeasibleSubsets_iff.mpr hkeep) hlt.le)
    rcases h_eq_some with ⟨S_k, h_eq_k, h_keep_k, h_le_k⟩
    have h_cert_k : gammaCert m a b π₀ S_k ≤ α :=
      (gammaCert_le_iff_drop_or_keep hπ S_k).mpr (Or.inr h_keep_k)
    exact ⟨S_k, Or.inl h_eq_k, h_cert_k, le_antisymm h_le_k (h_opt.2 S_k h_cert_k)⟩

/-- Population-optimal multiclass prediction set `C_mc*(x; α)`
(`\label{alg:mc_population_optimal}`):
collects all classes `g : G` whose prediction `p g x` falls in the acceptance region of
`optimalClassSubset (m g) (a g) (b g) (π_fn g) (α g)`. -/
def optimalMulticlassPredSet [Fintype G] [∀ g, Fintype (ι g)]
    (p : G → 𝒳 → ℝ) (m a b : ∀ g : G, ι g → ℝ) (π_fn α : G → ℝ) (x : 𝒳) : Finset G :=
  multiclassPredSet p a b (fun g ↦ optimalClassSubset (m g) (a g) (b g) (π_fn g) (α g)) x

/-- Class-conditional coverage guarantee for `C_mc*(X; α)` (`\label{thm:mc_optimality}`, Appendix
`\label{proof_thm:mc_optimality}`): whenever the feasible set for class `g` is nonempty at target
level `α g`, `ℙ(Y ∉ C_mc*(X; α) | Y = g) ≤ α g`. -/
theorem multiclass_optimal_cond_miscoverage_le [Fintype G] [DecidableEq G] [∀ g, Fintype (ι g)]
    [IsProbabilityMeasure μ] {p : G → 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → G}
    {a b : ∀ g : G, ι g → ℝ} {α : G → ℝ} (g : G)
    (h_disj : (Set.univ : Set (ι g)).PairwiseDisjoint fun j : ι g ↦ Set.Icc (a g j) (b g j))
    (hA : ∀ j : ι g, MeasurableSet {ω | p g (X ω) ∈ Set.Icc (a g j) (b g j)})
    (hY_g : MeasurableSet {ω | Y ω = g})
    (h_picpi : ∀ j : ι g,
      IsPICPI μ (p g) X (fun ω ↦ if Y ω = g then (1 : ℝ) else 0) (Set.Icc (a g j) (b g j)))
    (hπ : 0 < classPrior μ Y g)
    (h_feas : (certifiedFeasibleSubsets
      (fun j : ι g ↦ predMass μ (p g) X (Set.Icc (a g j) (b g j)))
      (a g) (b g) (classPrior μ Y g) (α g)).Nonempty) :
    (μ[|{ω | Y ω = g}]).real
      {ω | Y ω ∉ optimalMulticlassPredSet p
        (fun g' j ↦ predMass μ (p g') X (Set.Icc (a g' j) (b g' j)))
        a b (classPrior μ Y) α (X ω)} ≤ α g :=
  (multiclass_cond_miscoverage_le_gamma μ
    (fun g' ↦ optimalClassSubset
      (fun j ↦ predMass μ (p g') X (Set.Icc (a g' j) (b g' j)))
      (a g') (b g') (classPrior μ Y g') (α g'))
    g h_disj hA hY_g h_picpi hπ).trans (optimalClassSubset_mem_and_min h_feas).1

/-- Expected label-set size optimality (`\label{thm:mc_optimality}`, Appendix
`\label{proof_thm:mc_optimality}`): `C_mc*(X; α)` minimizes the expected label-set size
`𝔼[|C_mc(X; S)|]` over all classwise interval selections `S` satisfying
`∀ g : G, Γ_g(S_g) ≤ α_g`. -/
theorem multiclass_optimal_expected_size_le [Fintype G] [∀ g, Fintype (ι g)]
    [IsFiniteMeasure μ] {p : G → 𝒳 → ℝ} {X : Ω → 𝒳}
    {a b : ∀ g : G, ι g → ℝ} {π_fn α : G → ℝ}
    (h_disj : ∀ g : G,
      (Set.univ : Set (ι g)).PairwiseDisjoint fun j : ι g ↦ Set.Icc (a g j) (b g j))
    (hA : ∀ (g : G) (j : ι g), MeasurableSet {ω | p g (X ω) ∈ Set.Icc (a g j) (b g j)})
    {S : ∀ g : G, Finset (ι g)}
    (hS : ∀ g : G,
      gammaCert (fun j : ι g ↦ predMass μ (p g) X (Set.Icc (a g j) (b g j)))
        (a g) (b g) (π_fn g) (S g) ≤ α g) :
    ∫ ω, ((optimalMulticlassPredSet p
        (fun g' j ↦ predMass μ (p g') X (Set.Icc (a g' j) (b g' j)))
        a b π_fn α (X ω)).card : ℝ) ∂μ ≤
      ∫ ω, ((multiclassPredSet p a b S (X ω)).card : ℝ) ∂μ := by
  unfold optimalMulticlassPredSet
  rw [integral_card_multiclassPredSet_eq_sum μ _ h_disj hA,
    integral_card_multiclassPredSet_eq_sum μ S h_disj hA]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  have hne : (certifiedFeasibleSubsets
      (fun j : ι g ↦ predMass μ (p g) X (Set.Icc (a g j) (b g j)))
      (a g) (b g) (π_fn g) (α g)).Nonempty :=
    ⟨S g, mem_certifiedFeasibleSubsets_iff.mpr (hS g)⟩
  exact (optimalClassSubset_mem_and_min hne).2 (S g) (hS g)

/-- Exact minimum (`IsLeast`) formulation of expected label-set size optimality
(`\label{thm:mc_optimality}`): when every class has a certified feasible subset, `𝔼[|C_mc*(X; α)|]`
is the least element of `{𝔼[|C_mc(X; S)|] : ∀ g, Γ_g(S_g) ≤ α_g}`. -/
theorem multiclass_optimal_expected_size_isLeast [Fintype G] [∀ g, Fintype (ι g)]
    [IsFiniteMeasure μ] {p : G → 𝒳 → ℝ} {X : Ω → 𝒳}
    {a b : ∀ g : G, ι g → ℝ} {π_fn α : G → ℝ}
    (h_disj : ∀ g : G,
      (Set.univ : Set (ι g)).PairwiseDisjoint fun j : ι g ↦ Set.Icc (a g j) (b g j))
    (hA : ∀ (g : G) (j : ι g), MeasurableSet {ω | p g (X ω) ∈ Set.Icc (a g j) (b g j)})
    (h_feas : ∀ g : G, (certifiedFeasibleSubsets
      (fun j : ι g ↦ predMass μ (p g) X (Set.Icc (a g j) (b g j)))
      (a g) (b g) (π_fn g) (α g)).Nonempty) :
    IsLeast
      {r : ℝ | ∃ S : ∀ g : G, Finset (ι g),
        (∀ g : G, gammaCert (fun j : ι g ↦ predMass μ (p g) X (Set.Icc (a g j) (b g j)))
          (a g) (b g) (π_fn g) (S g) ≤ α g) ∧
        r = ∫ ω, ((multiclassPredSet p a b S (X ω)).card : ℝ) ∂μ}
      (∫ ω, ((optimalMulticlassPredSet p
        (fun g' j ↦ predMass μ (p g') X (Set.Icc (a g' j) (b g' j)))
        a b π_fn α (X ω)).card : ℝ) ∂μ) := by
  refine ⟨⟨fun g ↦ optimalClassSubset
    (fun j ↦ predMass μ (p g) X (Set.Icc (a g j) (b g j))) (a g) (b g) (π_fn g) (α g),
    fun g ↦ (optimalClassSubset_mem_and_min (h_feas g)).1, rfl⟩, ?_⟩
  rintro r ⟨S, hS, rfl⟩
  exact multiclass_optimal_expected_size_le μ h_disj hA hS

/-- Non-triviality / infeasibility witness for `certifiedFeasibleSubsets`: when a class has prior
`π₀ = 1 / 2` and a single interval `[1 / 4, 3 / 4]` of mass `m = 1 / 2` (so uncovered mass is
`1 / 2`), the minimum certificate across all subsets `S ⊆ Fin 1` is `min(1, 3 / 4) = 3 / 4`,
so `certifiedFeasibleSubsets` is empty at target level `α = 1 / 2`. -/
theorem certifiedFeasibleSubsets_empty_witness :
    certifiedFeasibleSubsets (ι₀ := Fin 1)
      (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (3 / 4 : ℝ))
      (1 / 2 : ℝ) (1 / 2 : ℝ) = ∅ := by
  classical
  ext S
  simp only [mem_certifiedFeasibleSubsets_iff, Finset.notMem_empty, iff_false, not_le]
  have hS : S = ∅ ∨ S = Finset.univ := by
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext i; fin_cases i; simp [h0]
    · left; ext i; fin_cases i; simp [h0]
  rcases hS with rfl | rfl
  · norm_num [gammaCert, gammaUp, gammaLow, uncoveredMass]
  · have hcompl : (let _ := Classical.decEq (Fin 1); (Finset.univ : Finset (Fin 1))ᶜ) = ∅ := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_univ, not_true_eq_false, Finset.notMem_empty]
    unfold gammaCert gammaUp gammaLow uncoveredMass
    dsimp only
    rw [hcompl, Finset.sum_empty]
    norm_num

end Classification

end Papers.arxiv_2609_25388
