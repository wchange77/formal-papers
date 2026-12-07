module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2608_13825.Filtration
public import Papers.arxiv_2608_13825.Model

/-!
# Conditional Bayes Formulas on Observable Partitions

This module formalizes the conditional Bayes identities induced by a finite measurable primary
partition $\mathcal{P}_X$ and by the coarser observable partition $\mathcal{O}$ under standard
Lean axioms. It establishes elementary-cell restrictions, the finite-partition conditional Bayes
formula, observable-class cell-mixture representations, predictive and filtered conditional
decompositions with static Bayes posterior concentration, and class-dependent Radon–Nikodym
density representations across purely atomic, continuous, and mixed dominating measures.

## Main declarations

* `Papers.arxiv_2608_13825.cellPredMass`, `Papers.arxiv_2608_13825.cellCondMeasure`,
  `Papers.arxiv_2608_13825.cellCondMeasureOrDefault`,
  `Papers.arxiv_2608_13825.condExp_mul_indicator_cell_ae_eq`: predictive conditional cell mass
  $p_{t,i}^-$, normalized cell conditional probability measure $\pi_t^{A_i,-}$, zero-mass default
  extension, and conditional cell restriction identity.
* `Papers.arxiv_2608_13825.condExp_eq_sum_cellPredMass_mul_integral`,
  `Papers.arxiv_2608_13825.predictive_measureReal_eq_sum_cell_mixture`: conditional Bayes
  formula and mixture decomposition over the elementary partition $\mathcal{P}_X$.
* `Papers.arxiv_2608_13825.obsClassPredMass`, `Papers.arxiv_2608_13825.obsClassCondMeasure`,
  `Papers.arxiv_2608_13825.obsClassCondMeasureOrDefault`,
  `Papers.arxiv_2608_13825.obsClassCondMeasure_eq_sum_cell_mixture`,
  `Papers.arxiv_2608_13825.obsClassPredMass_eq_sum_cellPredMass`: observable-class predictive
  mass $p_{t,j}^{\mathcal{O},-}$, posterior $\pi_t^{O_j,-}$, and cell-mixture representation.
* `Papers.arxiv_2608_13825.condExp_eq_sum_obsClassPredMass_mul_integral`,
  `Papers.arxiv_2608_13825.filtered_condExp_eq_sum_indicator_mul_integral`,
  `Papers.arxiv_2608_13825.static_bayes_obsClass_measureReal_ae`,
  `Papers.arxiv_2608_13825.static_bayes_obsClass_ae`,
  `Papers.arxiv_2608_13825.filtered_measure_obsClass_eq_one_ae`: predictive and filtered
  conditional decompositions by observable classes, static Bayes formula, and posterior support.
* `Papers.arxiv_2608_13825.classCondDensity`, `Papers.arxiv_2608_13825.atomicDomMeasure`,
  `Papers.arxiv_2608_13825.continuousDomMeasure`, `Papers.arxiv_2608_13825.mixedDomMeasure`,
  `Papers.arxiv_2608_13825.predictive_condExp_eq_sum_classCondDensity`,
  `Papers.arxiv_2608_13825.filtered_condExp_eq_sum_classCondDensity`: classwise Radon–Nikodym
  densities, atomic/continuous/mixed dominating measures, and density-form Bayes decompositions.

## Source correspondence

* Section 3.1 (, Lemma 1 ,
  Remark 3 , `arXiv:2608.13825v1`): `cellPredMass`,
  `cellCondMeasure`, `cellCondMeasureOrDefault`, `condExp_mul_indicator_cell_ae_eq`.
* Section 3.2 (, Theorem 1
  ): `condExp_eq_sum_cellPredMass_mul_integral`,
  `ae_integral_eq_sum_cellPredMass_mul_integral`, `predictive_measureReal_eq_sum_cell_mixture`.
* Section 3.3 (, Proposition 1
  ): `obsClassPredMass`, `obsClassCondMeasure`,
  `obsClassCondMeasureOrDefault`, `obsClassCondMeasure_eq_sum_cell_mixture`,
  `obsClassPredMass_eq_sum_cellPredMass`.
* Section 3.4 (, Theorem 2
  , Corollary 1 ):
  `condExp_eq_sum_obsClassPredMass_mul_integral`,
  `filtered_condExp_eq_sum_indicator_mul_integral`, `static_bayes_obsClass_measureReal_ae`,
  `static_bayes_obsClass_ae`, `filtered_measure_obsClass_eq_one_ae`.
* Section 3.5 (, Proposition 2
  ): `classCondDensity`, `atomicDomMeasure`,
  `continuousDomMeasure`, `mixedDomMeasure`, `mixedDomMeasure_normalization`,
  `predictive_condExp_eq_sum_classCondDensity`, `filtered_condExp_eq_sum_classCondDensity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Elementary cell predictive mass and conditional restriction -/

section ElementaryPartition

variable {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- Predictive conditional probability mass $p_{t,i}^-(\omega) = \pi_t^-(A_i)(\omega)$ assigned
to the elementary partition cell $A_i$ by a random probability measure $\pi^-$. -/
noncomputable def cellPredMass (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω) : ℝ :=
  (π_minus ω : Measure 𝒳).real (Part.cell i)

@[simp, grind =]
theorem cellPredMass_apply (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω) :
    cellPredMass Part π_minus i ω = (π_minus ω : Measure 𝒳).real (Part.cell i) := rfl

theorem cellPredMass_nonneg (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω) :
    0 ≤ cellPredMass Part π_minus i ω :=
  measureReal_nonneg

theorem cellPredMass_le_one (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω) :
    cellPredMass Part π_minus i ω ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem cellPredMass_eq_zero_iff (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω) :
    cellPredMass Part π_minus i ω = 0 ↔ (π_minus ω : Measure 𝒳) (Part.cell i) = 0 := by
  simp [cellPredMass, Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top]

theorem cellPredMass_pos_iff (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω) :
    0 < cellPredMass Part π_minus i ω ↔ (π_minus ω : Measure 𝒳) (Part.cell i) ≠ 0 := by
  rw [(cellPredMass_nonneg Part π_minus i ω).lt_iff_ne', Ne, cellPredMass_eq_zero_iff]

theorem sum_cellPredMass_eq_one (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ω : Ω) :
    ∑ i : Fin m, cellPredMass Part π_minus i ω = 1 := by
  have hsum := Part.sum_measure_inter_cell (π_minus ω : Measure 𝒳) MeasurableSet.univ
  simp only [univ_inter, measure_univ] at hsum
  simp only [cellPredMass, Measure.real, ← ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _,
    hsum, ENNReal.toReal_one]

theorem measurable_cellPredMass {𝒢 : MeasurableSpace Ω} (Part : PrimaryPartition 𝒳 m)
    {π_minus : Ω → ProbabilityMeasure 𝒳} (hπ : Measurable[𝒢] π_minus) (i : Fin m) :
    Measurable[𝒢] (cellPredMass Part π_minus i) :=
  ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe (Part.measurableSet_cell i)).comp (measurable_subtype_coe.comp hπ))

theorem cellPredMass_ae_eq_condExp {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {h𝒢 : 𝒢 ≤ mΩ} {X_t : Ω → 𝒳} {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : PrimaryPartition 𝒳 m)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus) (i : Fin m) :
    cellPredMass Part π_minus i =ᵐ[P] P[((Part.cell i).indicator fun _ ↦ (1 : ℝ)) ∘ X_t | 𝒢] :=
  hπ_minus.measureReal_ae_eq_condExp (Part.measurableSet_cell i)

/-- Normalized conditional probability measure $\pi_t^{A_i,-}(\omega) \in \mathcal{P}(\mathcal{X})$
obtained by restricting $\pi_t^-(\omega)$ to the elementary cell $A_i$ when
$\pi_t^-(A_i)(\omega) \neq 0$. -/
noncomputable def cellCondMeasure (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω)
    (h : (π_minus ω : Measure 𝒳) (Part.cell i) ≠ 0) : ProbabilityMeasure 𝒳 :=
  condProbMeasure (π_minus ω) (Part.cell i) h

@[simp, grind =]
theorem cellCondMeasure_self (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω)
    (h : (π_minus ω : Measure 𝒳) (Part.cell i) ≠ 0) :
    (cellCondMeasure Part π_minus i ω h : Measure 𝒳) (Part.cell i) = 1 :=
  condProbMeasure_self (π_minus ω) (Part.cell i) h

theorem cellCondMeasure_real_apply (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω)
    (h : (π_minus ω : Measure 𝒳) (Part.cell i) ≠ 0) {C : Set 𝒳} (hC : MeasurableSet C) :
    (cellCondMeasure Part π_minus i ω h : Measure 𝒳).real C =
      (π_minus ω : Measure 𝒳).real (C ∩ Part.cell i) / cellPredMass Part π_minus i ω :=
  condProbMeasure_real_apply (π_minus ω) (Part.cell i) h hC

/-- Globally defined random conditional probability measure extending $\pi_t^{A_i,-}$ across
zero-mass branches by assigning a reference probability measure $\rho_i \in
\mathcal{P}(\mathcal{X})$ whenever $\pi_t^-(A_i)(\omega) = 0$. -/
noncomputable def cellCondMeasureOrDefault (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρ : Fin m → ProbabilityMeasure 𝒳)
    (i : Fin m) (ω : Ω) : ProbabilityMeasure 𝒳 := by
  classical
  exact if h : (π_minus ω : Measure 𝒳) (Part.cell i) = 0 then ρ i
    else cellCondMeasure Part π_minus i ω h

theorem cellCondMeasureOrDefault_of_ne_zero (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρ : Fin m → ProbabilityMeasure 𝒳)
    (i : Fin m) (ω : Ω) (h : (π_minus ω : Measure 𝒳) (Part.cell i) ≠ 0) :
    cellCondMeasureOrDefault Part π_minus ρ i ω = cellCondMeasure Part π_minus i ω h := by
  classical
  rw [cellCondMeasureOrDefault]
  split_ifs with h0
  · exact (h h0).elim
  · rfl

theorem cellCondMeasureOrDefault_of_eq_zero (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρ : Fin m → ProbabilityMeasure 𝒳)
    (i : Fin m) (ω : Ω) (h : (π_minus ω : Measure 𝒳) (Part.cell i) = 0) :
    cellCondMeasureOrDefault Part π_minus ρ i ω = ρ i := by
  classical
  rw [cellCondMeasureOrDefault]
  split_ifs
  rfl

theorem cellCondMeasureOrDefault_cell_eq_one (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) {ρ : Fin m → ProbabilityMeasure 𝒳} {i : Fin m}
    (hρ : (ρ i : Measure 𝒳) (Part.cell i) = 1) (ω : Ω) :
    (cellCondMeasureOrDefault Part π_minus ρ i ω : Measure 𝒳) (Part.cell i) = 1 := by
  by_cases h : (π_minus ω : Measure 𝒳) (Part.cell i) = 0
  · rw [cellCondMeasureOrDefault_of_eq_zero Part π_minus ρ i ω h, hρ]
  · rw [cellCondMeasureOrDefault_of_ne_zero Part π_minus ρ i ω h, cellCondMeasure_self]

theorem cellPredMass_mul_measureReal_cellCondMeasureOrDefault (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρ : Fin m → ProbabilityMeasure 𝒳)
    (i : Fin m) (ω : Ω) {C : Set 𝒳} (hC : MeasurableSet C) :
    cellPredMass Part π_minus i ω *
        (cellCondMeasureOrDefault Part π_minus ρ i ω : Measure 𝒳).real C =
      (π_minus ω : Measure 𝒳).real (C ∩ Part.cell i) := by
  by_cases h : (π_minus ω : Measure 𝒳) (Part.cell i) = 0
  · rw [(cellPredMass_eq_zero_iff Part π_minus i ω).mpr h, zero_mul]
    have hinter : (π_minus ω : Measure 𝒳) (C ∩ Part.cell i) = 0 :=
      measure_mono_null inter_subset_right h
    simp [Measure.real, hinter]
  · have hne : cellPredMass Part π_minus i ω ≠ 0 :=
      (cellPredMass_pos_iff Part π_minus i ω).mpr h |>.ne'
    rw [cellCondMeasureOrDefault_of_ne_zero Part π_minus ρ i ω h,
      cellCondMeasure_real_apply Part π_minus i ω h hC, mul_div_cancel₀ _ hne]

/-- Measure-level cell restriction identity: for any probability measure $\mu \in
\mathcal{P}(\mathcal{X})$ and integrable $\varphi : \mathcal{X} \to \mathbb{R}$, the set integral
over $A_i$ factors into $\mu(A_i)$ times the integral against $\mu^{A_i}$. -/
theorem setIntegral_cell_eq_measureReal_mul_condProbMeasure (Part : PrimaryPartition 𝒳 m)
    (μ : ProbabilityMeasure 𝒳) (i : Fin m) (h : (μ : Measure 𝒳) (Part.cell i) ≠ 0)
    {φ : 𝒳 → ℝ} (_hφ : Integrable φ (μ : Measure 𝒳)) :
    ∫ x in Part.cell i, φ x ∂(μ : Measure 𝒳) =
      (μ : Measure 𝒳).real (Part.cell i) *
        ∫ x in Part.cell i, φ x ∂(condProbMeasure μ (Part.cell i) h : Measure 𝒳) := by
  have hpos : (μ : Measure 𝒳).real (Part.cell i) ≠ 0 := by
    simp [Measure.real, ENNReal.toReal_eq_zero_iff, h, measure_ne_top]
  rw [setIntegral_condProbMeasure_self μ (Part.measurableSet_cell i) h φ,
    integral_condProbMeasure μ (Part.cell i) h φ, smul_eq_mul, mul_inv_cancel_left₀ hpos]

theorem setIntegral_cell_eq_cellPredMass_mul_cellCondMeasureOrDefault
    (Part : PrimaryPartition 𝒳 m) (π_minus : Ω → ProbabilityMeasure 𝒳)
    (ρ : Fin m → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω) (φ : 𝒳 → ℝ) :
    ∫ x in Part.cell i, φ x ∂(π_minus ω : Measure 𝒳) =
      cellPredMass Part π_minus i ω *
        ∫ x in Part.cell i, φ x ∂(cellCondMeasureOrDefault Part π_minus ρ i ω : Measure 𝒳) := by
  by_cases h : (π_minus ω : Measure 𝒳) (Part.cell i) = 0
  · rw [Measure.restrict_eq_zero.mpr h, integral_zero_measure,
      (cellPredMass_eq_zero_iff Part π_minus i ω).mpr h, zero_mul]
  · have hne : (π_minus ω : Measure 𝒳).real (Part.cell i) ≠ 0 :=
      (cellPredMass_pos_iff Part π_minus i ω).mpr h |>.ne'
    rw [cellCondMeasureOrDefault_of_ne_zero Part π_minus ρ i ω h, cellCondMeasure,
      setIntegral_condProbMeasure_self (π_minus ω) (Part.measurableSet_cell i) h φ,
      integral_condProbMeasure (π_minus ω) (Part.cell i) h φ, smul_eq_mul,
      cellPredMass_apply, mul_inv_cancel_left₀ hne]

theorem cellPredMass_mul_setIntegral_cellCondMeasureOrDefault_indep
    (Part : PrimaryPartition 𝒳 m) (π_minus : Ω → ProbabilityMeasure 𝒳)
    (ρ₁ ρ₂ : Fin m → ProbabilityMeasure 𝒳) (i : Fin m) (ω : Ω) (φ : 𝒳 → ℝ) :
    cellPredMass Part π_minus i ω *
        ∫ x in Part.cell i, φ x ∂(cellCondMeasureOrDefault Part π_minus ρ₁ i ω : Measure 𝒳) =
      cellPredMass Part π_minus i ω *
        ∫ x in Part.cell i, φ x ∂(cellCondMeasureOrDefault Part π_minus ρ₂ i ω : Measure 𝒳) := by
  rw [← setIntegral_cell_eq_cellPredMass_mul_cellCondMeasureOrDefault,
    ← setIntegral_cell_eq_cellPredMass_mul_cellCondMeasureOrDefault]

/-- Conditional restriction identity on an elementary partition cell:
$\mathbb{E}[\varphi(X_t)\mathbf{1}_{A_i}(X_t) \mid \mathcal{G}] =
p_{t,i}^- \int_{A_i} \varphi(x)\,\pi_t^{A_i,-}(dx)$ almost surely, vanishing on
$\{p_{t,i}^- = 0\}$ independently of the zero-mass default $\rho$. -/
theorem condExp_mul_indicator_cell_ae_eq {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : PrimaryPartition 𝒳 m) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρ : Fin m → ProbabilityMeasure 𝒳) (i : Fin m)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[(fun ω ↦ φ (X_t ω) * (Part.cell i).indicator (fun _ ↦ (1 : ℝ)) (X_t ω)) | 𝒢] =ᵐ[P]
      fun ω ↦ cellPredMass Part π_minus i ω *
        ∫ x in Part.cell i, φ x ∂(cellCondMeasureOrDefault Part π_minus ρ i ω : Measure 𝒳) := by
  have hfun : (fun ω ↦ φ (X_t ω) * (Part.cell i).indicator (fun _ ↦ (1 : ℝ)) (X_t ω)) =
      ((Part.cell i).indicator φ) ∘ X_t := by
    ext ω; by_cases hx : X_t ω ∈ Part.cell i <;> simp [hx]
  rw [hfun]
  refine (hπ_minus.condExp_ae_eq_integral hX_t (hφ_meas.indicator (Part.measurableSet_cell i))
    (hφ_int.indicator (hX_t (Part.measurableSet_cell i)))).mono fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, integral_indicator (Part.measurableSet_cell i),
    setIntegral_cell_eq_cellPredMass_mul_cellCondMeasureOrDefault]

theorem condExp_mul_indicator_cell_ae_on_pos_and_zero {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : PrimaryPartition 𝒳 m) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (i : Fin m) {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    ∀ᵐ ω ∂P,
      (∀ hpos : 0 < cellPredMass Part π_minus i ω,
        P[(fun ω' ↦ φ (X_t ω') * (Part.cell i).indicator (fun _ ↦ (1 : ℝ)) (X_t ω')) | 𝒢] ω =
          cellPredMass Part π_minus i ω * ∫ x in Part.cell i, φ x
            ∂(cellCondMeasure Part π_minus i ω
              ((cellPredMass_pos_iff Part π_minus i ω).mp hpos) : Measure 𝒳)) ∧
      (cellPredMass Part π_minus i ω = 0 →
        P[(fun ω' ↦ φ (X_t ω') * (Part.cell i).indicator (fun _ ↦ (1 : ℝ)) (X_t ω')) | 𝒢] ω =
          0) := by
  by_cases hΩ : IsEmpty Ω
  · exact ae_of_all P fun ω ↦ hΩ.elim ω
  · obtain ⟨ω₀⟩ := not_isEmpty_iff.mp hΩ
    let ρ : Fin m → ProbabilityMeasure 𝒳 := fun _ ↦ MeasureTheory.diracProba (X_t ω₀)
    refine (condExp_mul_indicator_cell_ae_eq hX_t Part hπ_minus ρ i hφ_meas hφ_int).mono
      fun ω hω ↦ ⟨fun hpos ↦ ?_, fun hzero ↦ ?_⟩
    · dsimp only at hω
      rw [hω, cellCondMeasureOrDefault_of_ne_zero Part π_minus ρ i ω
        ((cellPredMass_pos_iff Part π_minus i ω).mp hpos)]
    · dsimp only at hω; rw [hω, hzero, zero_mul]

/-! ### Conditional Bayes formula on the elementary partition -/

theorem integral_eq_sum_cellPredMass_mul_integral (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρ : Fin m → ProbabilityMeasure 𝒳) (ω : Ω)
    {φ : 𝒳 → ℝ} (hφ : Integrable φ (π_minus ω : Measure 𝒳)) :
    ∫ x, φ x ∂(π_minus ω : Measure 𝒳) =
      ∑ i : Fin m, cellPredMass Part π_minus i ω *
        ∫ x in Part.cell i, φ x ∂(cellCondMeasureOrDefault Part π_minus ρ i ω : Measure 𝒳) := by
  rw [← setIntegral_univ, ← Part.iUnion_eq_univ,
    integral_iUnion_fintype Part.measurableSet_cell Part.pairwiseDisjoint fun _ ↦ hφ.integrableOn]
  exact Finset.sum_congr rfl fun i _ ↦
    setIntegral_cell_eq_cellPredMass_mul_cellCondMeasureOrDefault Part π_minus ρ i ω φ

/-- Almost-sure pathwise finite-partition integral decomposition when $\varphi$ is integrable with
respect to $\pi_t^-(\omega)$ for $P$-almost every $\omega$. -/
theorem ae_integral_eq_sum_cellPredMass_mul_integral [MeasurableSpace Ω] {P : Measure Ω}
    (Part : PrimaryPartition 𝒳 m) (π_minus : Ω → ProbabilityMeasure 𝒳)
    (ρ : Fin m → ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ : ∀ᵐ ω ∂P, Integrable φ (π_minus ω : Measure 𝒳)) :
    (fun ω ↦ ∫ x, φ x ∂(π_minus ω : Measure 𝒳)) =ᵐ[P]
      fun ω ↦ ∑ i : Fin m, cellPredMass Part π_minus i ω *
        ∫ x in Part.cell i, φ x ∂(cellCondMeasureOrDefault Part π_minus ρ i ω : Measure 𝒳) :=
  hφ.mono fun ω hω ↦ integral_eq_sum_cellPredMass_mul_integral Part π_minus ρ ω hω

/-- Conditional Bayes formula on a finite measurable partition:
$\mathbb{E}[\varphi(X_t) \mid \mathcal{G}] = \sum_{i=1}^m p_{t,i}^- \int_{A_i} \varphi(x)\,
\pi_t^{A_i,-}(dx)$ almost surely. -/
theorem condExp_eq_sum_cellPredMass_mul_integral {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : PrimaryPartition 𝒳 m) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρ : Fin m → ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢] =ᵐ[P]
      fun ω ↦ ∑ i : Fin m, cellPredMass Part π_minus i ω *
        ∫ x in Part.cell i, φ x ∂(cellCondMeasureOrDefault Part π_minus ρ i ω : Measure 𝒳) := by
  have hdecomp : φ ∘ X_t = ∑ i ∈ Finset.univ, fun ω ↦
      φ (X_t ω) * (Part.cell i).indicator (fun _ ↦ (1 : ℝ)) (X_t ω) := by
    ext ω; simp only [Function.comp_apply, Finset.sum_apply]
    conv_lhs => rw [← Part.sum_indicator_cell φ (X_t ω)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : X_t ω ∈ Part.cell i <;> simp [hx]
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ω ↦ φ (X_t ω) * (Part.cell i).indicator (fun _ ↦ (1 : ℝ)) (X_t ω)) P := by
    intro i _
    have hfun : (fun ω ↦ φ (X_t ω) * (Part.cell i).indicator (fun _ ↦ (1 : ℝ)) (X_t ω)) =
        (X_t ⁻¹' Part.cell i).indicator (φ ∘ X_t) := by
      ext ω; by_cases hx : X_t ω ∈ Part.cell i <;> simp [hx]
    exact hfun ▸ hφ_int.indicator (hX_t (Part.measurableSet_cell i))
  rw [hdecomp]
  refine (condExp_finsetSum hint_i 𝒢).trans ?_
  exact (ae_all_iff.mpr fun i ↦
    condExp_mul_indicator_cell_ae_eq hX_t Part hπ_minus ρ i hφ_meas hφ_int).mono
      fun ω hω ↦ by simp [Finset.sum_apply, hω]

/-- Mixture representation of the predictive probability measure across the elementary partition:
$\pi_t^-(C) = \sum_{i=1}^m p_{t,i}^- \pi_t^{A_i,-}(C)$ for every Borel set $C$. -/
theorem predictive_measureReal_eq_sum_cell_mixture (Part : PrimaryPartition 𝒳 m)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρ : Fin m → ProbabilityMeasure 𝒳) (ω : Ω)
    {C : Set 𝒳} (hC : MeasurableSet C) :
    (π_minus ω : Measure 𝒳).real C =
      ∑ i : Fin m, cellPredMass Part π_minus i ω *
        (cellCondMeasureOrDefault Part π_minus ρ i ω : Measure 𝒳).real C := by
  have hsum := Part.sum_measure_inter_cell (π_minus ω : Measure 𝒳) hC
  have hreal : (π_minus ω : Measure 𝒳).real C =
      ∑ i : Fin m, (π_minus ω : Measure 𝒳).real (C ∩ Part.cell i) := by
    simp only [Measure.real, ← hsum, ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
  rw [hreal]
  exact Finset.sum_congr rfl fun i _ ↦
    (cellPredMass_mul_measureReal_cellCondMeasureOrDefault Part π_minus ρ i ω hC).symm

end ElementaryPartition

/-! ### Observable classes, residual class, and cell-mixture representation -/

section ObservableClasses

variable {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}

/-- Predictive conditional probability $p_{t,j}^{\mathcal{O},-}(\omega) = \pi_t^-(O_j)(\omega)$
assigned to the observable class $O_j$ (including the residual class $O_{r+1}$ at `Fin.last r`). -/
noncomputable def obsClassPredMass (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω) : ℝ :=
  (π_minus ω : Measure 𝒳).real (Part.obsClass j)

@[simp, grind =]
theorem obsClassPredMass_apply (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω) :
    obsClassPredMass Part π_minus j ω = (π_minus ω : Measure 𝒳).real (Part.obsClass j) := rfl

theorem obsClassPredMass_eq_cellPredMass (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω) :
    obsClassPredMass Part π_minus j ω =
      cellPredMass Part.toObservablePrimaryPartition π_minus j ω := rfl

theorem obsClassPredMass_nonneg (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω) :
    0 ≤ obsClassPredMass Part π_minus j ω :=
  measureReal_nonneg

theorem obsClassPredMass_eq_zero_iff (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω) :
    obsClassPredMass Part π_minus j ω = 0 ↔ (π_minus ω : Measure 𝒳) (Part.obsClass j) = 0 :=
  cellPredMass_eq_zero_iff Part.toObservablePrimaryPartition π_minus j ω

theorem obsClassPredMass_pos_iff (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω) :
    0 < obsClassPredMass Part π_minus j ω ↔ (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0 :=
  cellPredMass_pos_iff Part.toObservablePrimaryPartition π_minus j ω

theorem sum_obsClassPredMass_eq_one (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ω : Ω) :
    ∑ j : Fin (r + 1), obsClassPredMass Part π_minus j ω = 1 :=
  sum_cellPredMass_eq_one Part.toObservablePrimaryPartition π_minus ω

theorem obsClassPredMass_ae_eq_condExp {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {h𝒢 : 𝒢 ≤ mΩ} {X_t : Ω → 𝒳} {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus) (j : Fin (r + 1)) :
    obsClassPredMass Part π_minus j =ᵐ[P]
      P[{ω | Part.obsClassMap (X_t ω) = j}.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] := by
  have hind : {ω | Part.obsClassMap (X_t ω) = j}.indicator (fun _ ↦ (1 : ℝ)) =
      ((Part.obsClass j).indicator fun _ ↦ (1 : ℝ)) ∘ X_t := by
    ext ω; by_cases hx : X_t ω ∈ Part.obsClass j <;> simp [hx]
  exact hind ▸ hπ_minus.measureReal_ae_eq_condExp (Part.measurableSet_obsClass j)

/-- Normalized conditional probability measure $\pi_t^{O_j,-}(\omega) \in \mathcal{P}(\mathcal{X})$
obtained by restricting $\pi_t^-(\omega)$ to the observable class $O_j$ when
$\pi_t^-(O_j)(\omega) \neq 0$. -/
noncomputable def obsClassCondMeasure (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω)
    (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0) : ProbabilityMeasure 𝒳 :=
  condProbMeasure (π_minus ω) (Part.obsClass j) h

@[simp, grind =]
theorem obsClassCondMeasure_self (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω)
    (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0) :
    (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳) (Part.obsClass j) = 1 :=
  condProbMeasure_self (π_minus ω) (Part.obsClass j) h

theorem obsClassCondMeasure_real_apply (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω)
    (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0) {C : Set 𝒳} (hC : MeasurableSet C) :
    (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳).real C =
      (π_minus ω : Measure 𝒳).real (C ∩ Part.obsClass j) / obsClassPredMass Part π_minus j ω :=
  condProbMeasure_real_apply (π_minus ω) (Part.obsClass j) h hC

/-- Globally defined random conditional probability measure extending $\pi_t^{O_j,-}$ across
zero-mass branches via a reference family $\rho^{\mathcal{O}} : \mathrm{Fin}(r + 1) \to
\mathcal{P}(\mathcal{X})$. -/
noncomputable def obsClassCondMeasureOrDefault (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳)
    (j : Fin (r + 1)) (ω : Ω) : ProbabilityMeasure 𝒳 :=
  cellCondMeasureOrDefault Part.toObservablePrimaryPartition π_minus ρO j ω

theorem obsClassCondMeasureOrDefault_of_ne_zero (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳)
    (j : Fin (r + 1)) (ω : Ω) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0) :
    obsClassCondMeasureOrDefault Part π_minus ρO j ω = obsClassCondMeasure Part π_minus j ω h :=
  cellCondMeasureOrDefault_of_ne_zero Part.toObservablePrimaryPartition π_minus ρO j ω h

theorem obsClassCondMeasureOrDefault_of_eq_zero (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳)
    (j : Fin (r + 1)) (ω : Ω) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) = 0) :
    obsClassCondMeasureOrDefault Part π_minus ρO j ω = ρO j :=
  cellCondMeasureOrDefault_of_eq_zero Part.toObservablePrimaryPartition π_minus ρO j ω h

/-- Predictive observable-class mass equals the sum of predictive masses of its constituent
elementary cells: $p_{t,j}^{\mathcal{O},-} = \sum_{i \in J_j} p_{t,i}^-$. -/
theorem obsClassPredMass_eq_sum_cellPredMass (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω) :
    obsClassPredMass Part π_minus j ω =
      ∑ i ∈ Part.allClassIndices j, cellPredMass Part.toPrimaryPartition π_minus i ω := by
  have hmeas : (π_minus ω : Measure 𝒳) (Part.obsClass j) =
      ∑ i ∈ Part.allClassIndices j, (π_minus ω : Measure 𝒳) (Part.cell i) := by
    rw [Part.obsClass_eq_biUnion_allClassIndices]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Part.pairwiseDisjoint hne)
      fun i _ ↦ Part.measurableSet_cell i
  simp only [obsClassPredMass, cellPredMass, Measure.real, hmeas,
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]

/-- Observable-class posterior as a mixture of elementary-cell conditional laws:
$\pi_t^{O_j,-}(C) = \sum_{i \in J_j} \frac{p_{t,i}^-}{p_{t,j}^{\mathcal{O},-}} \pi_t^{A_i,-}(C)$
whenever $\pi_t^-(O_j) \neq 0$. -/
theorem obsClassCondMeasure_eq_sum_cell_mixture (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (ρ : Fin m → ProbabilityMeasure 𝒳)
    (j : Fin (r + 1)) (ω : Ω) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0)
    {C : Set 𝒳} (hC : MeasurableSet C) :
    (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳).real C =
      ∑ i ∈ Part.allClassIndices j,
        (cellPredMass Part.toPrimaryPartition π_minus i ω / obsClassPredMass Part π_minus j ω) *
          (cellCondMeasureOrDefault Part.toPrimaryPartition π_minus ρ i ω : Measure 𝒳).real C := by
  have hinter : (π_minus ω : Measure 𝒳) (C ∩ Part.obsClass j) =
      ∑ i ∈ Part.allClassIndices j, (π_minus ω : Measure 𝒳) (C ∩ Part.cell i) := by
    rw [Part.obsClass_eq_biUnion_allClassIndices, inter_iUnion₂]
    exact measure_biUnion_finset
      (fun _ _ _ _ hne ↦ (Part.pairwiseDisjoint hne).mono inter_subset_right inter_subset_right)
      fun i _ ↦ hC.inter (Part.measurableSet_cell i)
  have hreal : (π_minus ω : Measure 𝒳).real (C ∩ Part.obsClass j) =
      ∑ i ∈ Part.allClassIndices j, cellPredMass Part.toPrimaryPartition π_minus i ω *
        (cellCondMeasureOrDefault Part.toPrimaryPartition π_minus ρ i ω : Measure 𝒳).real C := by
    simp only [Measure.real, hinter, ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
    exact Finset.sum_congr rfl fun i _ ↦ (cellPredMass_mul_measureReal_cellCondMeasureOrDefault
      Part.toPrimaryPartition π_minus ρ i ω hC).symm
  rw [obsClassCondMeasure_real_apply Part π_minus j ω h hC, hreal, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ (div_mul_eq_mul_div _ _ _).symm

/-! ### Conditional decomposition by observable classes and filtered support -/

/-- Predictive conditional expectation decomposed over observable classes:
$\mathbb{E}[\varphi(X_t) \mid \mathcal{G}] = \sum_{j=1}^{r+1} p_{t,j}^{\mathcal{O},-}
\int_{O_j} \varphi(x)\,\pi_t^{O_j,-}(dx)$ almost surely. -/
theorem condExp_eq_sum_obsClassPredMass_mul_integral {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢] =ᵐ[P]
      fun ω ↦ ∑ j : Fin (r + 1), obsClassPredMass Part π_minus j ω *
        ∫ x in Part.obsClass j, φ x
          ∂(obsClassCondMeasureOrDefault Part π_minus ρO j ω : Measure 𝒳) :=
  condExp_eq_sum_cellPredMass_mul_integral hX_t Part.toObservablePrimaryPartition hπ_minus ρO
    hφ_meas hφ_int

theorem condExp_eq_sum_obsClassPredMass_mul_integral_of_residual_empty {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hres : Part.obsClass (Fin.last r) = ∅)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢] =ᵐ[P]
      fun ω ↦ ∑ j : Fin r, obsClassPredMass Part π_minus j.castSucc ω *
        ∫ x in Part.obsClass j.castSucc, φ x
          ∂(obsClassCondMeasureOrDefault Part π_minus ρO j.castSucc ω : Measure 𝒳) := by
  refine (condExp_eq_sum_obsClassPredMass_mul_integral hX_t Part hπ_minus ρO hφ_meas hφ_int).mono
    fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, Fin.sum_univ_castSucc]
  simp [obsClassPredMass, hres]

/-- Every zero-predictive-mass observation branch $\{Y_t = j,\, p_{t,j}^{\mathcal{O},-} = 0\}$
has $P$-measure zero. -/
theorem measure_obsClassMap_eq_and_obsClassPredMass_eq_zero {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (j : Fin (r + 1)) :
    P {ω | Part.obsClassMap (X_t ω) = j ∧ obsClassPredMass Part π_minus j ω = 0} = 0 := by
  let Z : Set Ω := {ω | obsClassPredMass Part π_minus j ω = 0}
  let E : Set Ω := {ω | Part.obsClassMap (X_t ω) = j}
  have hZ_𝒢 : MeasurableSet[𝒢] Z :=
    measurable_cellPredMass Part.toObservablePrimaryPartition hπ_minus.measurable j
      (measurableSet_singleton 0)
  have hE : MeasurableSet E := by
    rw [show E = X_t ⁻¹' Part.obsClass j by ext; simp [E]]
    exact hX_t (Part.measurableSet_obsClass j)
  have hreal : P.real (Z ∩ E) = 0 := by
    rw [← mul_one (P.real (Z ∩ E)), ← smul_eq_mul, ← setIntegral_const, ← setIntegral_indicator hE,
      ← setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator hE) hZ_𝒢,
      setIntegral_congr_ae (h𝒢 Z hZ_𝒢)
        ((obsClassPredMass_ae_eq_condExp Part hπ_minus j).symm.mono fun _ h _ ↦ h)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hω
  have h0 : P (Z ∩ E) = 0 := by
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hreal
  have hset : {ω | Part.obsClassMap (X_t ω) = j ∧ obsClassPredMass Part π_minus j ω = 0} =
      Z ∩ E := by ext ω; exact and_comm
  exact hset ▸ h0

theorem ae_obsClassPredMass_pos_at_obsClassMap {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus) :
    ∀ᵐ ω ∂P, 0 < obsClassPredMass Part π_minus (Part.obsClassMap (X_t ω)) ω := by
  have hnull : P (⋃ j : Fin (r + 1),
      {ω | Part.obsClassMap (X_t ω) = j ∧ obsClassPredMass Part π_minus j ω = 0}) = 0 :=
    measure_iUnion_null fun j ↦
      measure_obsClassMap_eq_and_obsClassPredMass_eq_zero hX_t Part hπ_minus j
  rw [ae_iff]
  refine measure_mono_null (fun ω hnot ↦ mem_iUnion.mpr ⟨Part.obsClassMap (X_t ω), ?_⟩) hnull
  exact ⟨rfl, le_antisymm (not_lt.mp hnot) (obsClassPredMass_nonneg Part π_minus _ ω)⟩

theorem measure_iUnion_reachable_obsClass_eq_one {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus) :
    P (⋃ j : Fin (r + 1),
      {ω | Part.obsClassMap (X_t ω) = j ∧ 0 < obsClassPredMass Part π_minus j ω}) = 1 := by
  have hm : MeasurableSet (⋃ j : Fin (r + 1),
      {ω | Part.obsClassMap (X_t ω) = j ∧ 0 < obsClassPredMass Part π_minus j ω}) :=
    MeasurableSet.iUnion fun j ↦
      ((Part.measurable_obsClassMap.comp hX_t) (measurableSet_singleton j)).inter
        (((measurable_cellPredMass Part.toObservablePrimaryPartition hπ_minus.measurable j).mono
          h𝒢 le_rfl) measurableSet_Ioi)
  rw [← prob_compl_eq_zero_iff hm]
  have hnull : P {ω | ¬ 0 < obsClassPredMass Part π_minus (Part.obsClassMap (X_t ω)) ω} = 0 :=
    ae_iff.mp (ae_obsClassPredMass_pos_at_obsClassMap hX_t Part hπ_minus)
  refine measure_mono_null (fun ω hω ↦ ?_) hnull
  intro hpos
  exact hω (mem_iUnion.mpr ⟨Part.obsClassMap (X_t ω), ⟨rfl, hpos⟩⟩)

@[instance_reducible]
private def sectionDecompMeasurableSpace {α : Type*} (𝒢 : MeasurableSpace Ω) (Y : Ω → α) :
    MeasurableSpace Ω where
  MeasurableSet' E := ∀ j : α, ∃ A : Set Ω, MeasurableSet[𝒢] A ∧ E ∩ Y ⁻¹' {j} = A ∩ Y ⁻¹' {j}
  measurableSet_empty _ := ⟨∅, @MeasurableSet.empty Ω 𝒢, rfl⟩
  measurableSet_compl E hE j := by
    obtain ⟨A, hA, hEA⟩ := hE j
    refine ⟨Aᶜ, hA.compl, Set.ext fun ω ↦ ?_⟩
    have hω := Set.ext_iff.mp hEA ω
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff] at hω ⊢
    tauto
  measurableSet_iUnion E hE j := by
    choose A hA hEA using fun n ↦ hE n j
    refine ⟨⋃ n, A n, @MeasurableSet.iUnion Ω ℕ 𝒢 _ A hA, ?_⟩
    rw [iUnion_inter, iUnion_congr hEA, ← iUnion_inter]

private theorem sup_comap_le_sectionDecompMeasurableSpace {α : Type*}
    (𝒢 : MeasurableSpace Ω) [mα : MeasurableSpace α] (Y : Ω → α) :
    𝒢 ⊔ mα.comap Y ≤ sectionDecompMeasurableSpace 𝒢 Y := by
  refine sup_le (fun B hB _ ↦ ⟨B, hB, rfl⟩) ?_
  rintro _ ⟨S, _, rfl⟩ j
  by_cases hj : j ∈ S
  · refine ⟨Set.univ, @MeasurableSet.univ Ω 𝒢, Set.ext fun ω ↦ ?_⟩
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_univ, true_and,
      and_iff_right_iff_imp]
    rintro rfl; exact hj
  · refine ⟨∅, @MeasurableSet.empty Ω 𝒢, Set.ext fun ω ↦ ?_⟩
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, false_and,
      iff_false, not_and]
    intro hωS hωj; exact hj (hωj ▸ hωS)

private theorem integrable_and_setIntegral_obs_quotient_nonneg {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (j : Fin (r + 1)) {u : Ω → ℝ} (hu_nn : ∀ ω, 0 ≤ u ω) (hu_m : Measurable[𝒢] u)
    (hu_int : Integrable (fun ω ↦ u ω * obsClassPredMass Part π_minus j ω) P) :
    let Yj : Set Ω := {ω | Part.obsClassMap (X_t ω) = j}
    Integrable (Yj.indicator u) P ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[𝒢] A →
        ∫ ω in A, Yj.indicator u ω ∂P =
          ∫ ω in A, u ω * obsClassPredMass Part π_minus j ω ∂P := by
  intro Yj
  have hYj : MeasurableSet Yj := by
    rw [show Yj = X_t ⁻¹' Part.obsClass j by ext; simp [Yj]]
    exact hX_t (Part.measurableSet_obsClass j)
  have hIntBdd : ∀ {f : Ω → ℝ} (c : ℝ), Measurable f → (∀ ω, 0 ≤ f ω ∧ f ω ≤ c) →
      Integrable f P := fun {f} c hf hb ↦
    Integrable.of_bound hf.aestronglyMeasurable c <| ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2
  let un : ℕ → Ω → ℝ := fun n ω ↦ min (u ω) n
  have hun_m : ∀ n, Measurable[𝒢] (un n) := fun n ↦ hu_m.min measurable_const
  have hun_bdd : ∀ n ω, 0 ≤ un n ω ∧ un n ω ≤ n := fun n ω ↦
    ⟨le_min (hu_nn ω) (Nat.cast_nonneg n), min_le_right _ _⟩
  have hun_eq : ∀ n ⦃A : Set Ω⦄, MeasurableSet[𝒢] A →
      ∫ ω in A, Yj.indicator (un n) ω ∂P =
        ∫ ω in A, un n ω * obsClassPredMass Part π_minus j ω ∂P := by
    intro n A hA
    have hmul : (fun ω ↦ un n ω * Yj.indicator (fun _ ↦ (1 : ℝ)) ω) = Yj.indicator (un n) := by
      ext ω; by_cases hω : ω ∈ Yj <;> simp [hω]
    have hpull := condExp_stronglyMeasurable_mul_of_bound h𝒢 (hun_m n).stronglyMeasurable
      ((integrable_const (1 : ℝ)).indicator hYj) n <| ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hun_bdd n ω).1]; exact (hun_bdd n ω).2
    have hprod_ae : P[Yj.indicator (un n) | 𝒢] =ᵐ[P]
        fun ω ↦ un n ω * obsClassPredMass Part π_minus j ω :=
      hmul ▸ hpull.trans ((obsClassPredMass_ae_eq_condExp Part hπ_minus j).symm.mono
        fun ω hω ↦ congrArg (un n ω * ·) hω)
    have hint_l : Integrable (Yj.indicator (un n)) P :=
      hIntBdd n (((hun_m n).mono h𝒢 le_rfl).indicator hYj) fun ω ↦ by
        by_cases hω : ω ∈ Yj <;> simp [hω, (hun_bdd n ω).1, (hun_bdd n ω).2]
    rw [← setIntegral_condExp h𝒢 hint_l hA]
    exact setIntegral_congr_ae (h𝒢 A hA) (hprod_ae.mono fun _ h _ ↦ h)
  have hsup : ∀ x : ℝ, 0 ≤ x → (⨆ n : ℕ, ENNReal.ofReal (min x n)) = ENNReal.ofReal x := by
    intro x _
    refine le_antisymm (iSup_le fun n : ℕ ↦ ENNReal.ofReal_le_ofReal (min_le_left x (n : ℝ))) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact le_iSup_of_le n (by rw [min_eq_left hn])
  have hlin_eq : ∀ ⦃A : Set Ω⦄, MeasurableSet[𝒢] A →
      ∫⁻ ω in A, ENNReal.ofReal (Yj.indicator u ω) ∂P =
        ∫⁻ ω in A, ENNReal.ofReal (u ω * obsClassPredMass Part π_minus j ω) ∂P := by
    intro A hA
    have hlhs : (fun ω ↦ ENNReal.ofReal (Yj.indicator u ω)) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (Yj.indicator (un n) ω) := by
      ext ω
      by_cases hω : ω ∈ Yj
      · rw [indicator_of_mem hω]
        simp_rw [indicator_of_mem hω, un]
        exact (hsup (u ω) (hu_nn ω)).symm
      · simp [hω]
    have hrhs : (fun ω ↦ ENNReal.ofReal (u ω * obsClassPredMass Part π_minus j ω)) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (un n ω * obsClassPredMass Part π_minus j ω) := by
      ext ω
      rw [ENNReal.ofReal_mul (hu_nn ω), ← hsup (u ω) (hu_nn ω), ENNReal.iSup_mul]
      exact iSup_congr fun n ↦ (ENNReal.ofReal_mul (hun_bdd n ω).1).symm
    have hm_d : Measurable (obsClassPredMass Part π_minus j) :=
      (measurable_cellPredMass Part.toObservablePrimaryPartition hπ_minus.measurable j).mono
        h𝒢 le_rfl
    have hm_r : ∀ n, Measurable fun ω ↦
        ENNReal.ofReal (un n ω * obsClassPredMass Part π_minus j ω) := fun n ↦
      (Measurable.mul ((hun_m n).mono h𝒢 le_rfl) hm_d).ennreal_ofReal
    rw [hlhs, hrhs,
      lintegral_iSup (fun n ↦ (((hun_m n).mono h𝒢 le_rfl).indicator hYj).ennreal_ofReal)
        (fun a b hab ω ↦ ENNReal.ofReal_le_ofReal <| by
          by_cases hω : ω ∈ Yj
          · rw [indicator_of_mem hω, indicator_of_mem hω]
            exact min_le_min_left _ (Nat.cast_le.mpr hab)
          · simp [hω]),
      lintegral_iSup hm_r
        (fun a b hab ω ↦ ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
          (min_le_min_left _ (Nat.cast_le.mpr hab)) (obsClassPredMass_nonneg Part π_minus j ω))]
    refine iSup_congr fun n ↦ ?_
    have hint_l : Integrable (Yj.indicator (un n)) P :=
      hIntBdd n (((hun_m n).mono h𝒢 le_rfl).indicator hYj) fun ω ↦ by
        by_cases hω : ω ∈ Yj <;> simp [hω, (hun_bdd n ω).1, (hun_bdd n ω).2]
    have hint_r : Integrable (fun ω ↦ un n ω * obsClassPredMass Part π_minus j ω) P :=
      hIntBdd n (Measurable.mul ((hun_m n).mono h𝒢 le_rfl) hm_d) fun ω ↦
        ⟨mul_nonneg (hun_bdd n ω).1 (obsClassPredMass_nonneg Part π_minus j ω),
          (mul_le_mul (hun_bdd n ω).2
            (cellPredMass_le_one Part.toObservablePrimaryPartition π_minus j ω)
            (obsClassPredMass_nonneg Part π_minus j ω) (Nat.cast_nonneg n)).trans_eq (mul_one _)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_l.integrableOn
        (ae_of_all _ fun ω ↦ indicator_nonneg (fun _ _ ↦ (hun_bdd n _).1) ω),
      ← ofReal_integral_eq_lintegral_ofReal hint_r.integrableOn
        (ae_of_all _ fun ω ↦ mul_nonneg (hun_bdd n ω).1 (obsClassPredMass_nonneg Part π_minus j ω)),
      hun_eq n hA]
  have hYj_nn : ∀ ω, 0 ≤ Yj.indicator u ω := fun ω ↦ indicator_nonneg (fun _ _ ↦ hu_nn _) ω
  have hint_u : Integrable (Yj.indicator u) P := by
    refine ⟨(((hu_m.mono h𝒢 le_rfl).indicator hYj)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all P hYj_nn), ← setLIntegral_univ,
      hlin_eq (@MeasurableSet.univ Ω 𝒢), setLIntegral_univ]
    exact hu_int.lintegral_lt_top
  refine ⟨hint_u, fun A hA ↦ ?_⟩
  have hnn_l : 0 ≤ ∫ ω in A, Yj.indicator u ω ∂P := setIntegral_nonneg (h𝒢 A hA) fun ω _ ↦ hYj_nn ω
  have hnn_r : 0 ≤ ∫ ω in A, u ω * obsClassPredMass Part π_minus j ω ∂P :=
    setIntegral_nonneg (h𝒢 A hA) fun ω _ ↦
      mul_nonneg (hu_nn ω) (obsClassPredMass_nonneg Part π_minus j ω)
  have heq : ENNReal.ofReal (∫ ω in A, Yj.indicator u ω ∂P) =
      ENNReal.ofReal (∫ ω in A, u ω * obsClassPredMass Part π_minus j ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint_u.integrableOn (ae_of_all _ hYj_nn)).trans
      ((hlin_eq hA).trans (ofReal_integral_eq_lintegral_ofReal hu_int.integrableOn
        (ae_of_all _ fun ω ↦
          mul_nonneg (hu_nn ω) (obsClassPredMass_nonneg Part π_minus j ω))).symm)
  rw [← ENNReal.toReal_ofReal hnn_l, heq, ENNReal.toReal_ofReal hnn_r]

/-- Filtered conditional expectation decomposed by observable classes:
$\mathbb{E}[\varphi(X_t) \mid \mathcal{G} \vee \sigma(Y_t)] = \sum_{j=1}^{r+1}
\mathbf{1}_{\{Y_t = j\}} \int_{O_j} \varphi(x)\,\pi_t^{O_j,-}(dx)$ almost surely. -/
theorem filtered_condExp_eq_sum_indicator_mul_integral {𝒢 𝒢_filt : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (h𝒢_filt : 𝒢_filt ≤ mΩ) {X_t : Ω → 𝒳} (hX_t : Measurable X_t)
    {π_minus : Ω → ProbabilityMeasure 𝒳} (Part : ObservablePartition 𝒳 m r)
    (h𝒢_filt_eq : 𝒢_filt = 𝒢 ⊔ MeasurableSpace.comap (Part.obsClassMap ∘ X_t) inferInstance)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢_filt] =ᵐ[P]
      fun ω ↦ ∑ j : Fin (r + 1),
        {ω' | Part.obsClassMap (X_t ω') = j}.indicator (fun _ ↦ (1 : ℝ)) ω *
          ∫ x in Part.obsClass j, φ x
            ∂(obsClassCondMeasureOrDefault Part π_minus ρO j ω : Measure 𝒳) := by
  subst h𝒢_filt_eq
  let Y : Ω → Fin (r + 1) := Part.obsClassMap ∘ X_t
  let Yj : Fin (r + 1) → Set Ω := fun j ↦ {ω | Y ω = j}
  let num : Fin (r + 1) → Ω → ℝ := fun j ↦ P[(Yj j).indicator (φ ∘ X_t) | 𝒢]
  let den : Fin (r + 1) → Ω → ℝ := fun j ↦ obsClassPredMass Part π_minus j
  let q : Fin (r + 1) → Ω → ℝ := fun j ω ↦ (den j ω)⁻¹ * num j ω
  have hYj_meas : ∀ j, MeasurableSet (Yj j) := fun j ↦ by
    rw [show Yj j = X_t ⁻¹' Part.obsClass j by ext; simp [Yj, Y]]
    exact hX_t (Part.measurableSet_obsClass j)
  have hYj_filt : ∀ j, MeasurableSet[𝒢 ⊔ MeasurableSpace.comap Y inferInstance] (Yj j) :=
    fun j ↦ (le_sup_right : MeasurableSpace.comap Y inferInstance ≤ 𝒢 ⊔ _) _
      ⟨{j}, measurableSet_singleton j, rfl⟩
  have hq_m : ∀ j, Measurable[𝒢] (q j) := fun j ↦
    (measurable_cellPredMass Part.toObservablePrimaryPartition hπ_minus.measurable j).inv.mul
      stronglyMeasurable_condExp.measurable
  have hnum_ae : ∀ j, num j =ᵐ[P] fun ω ↦ den j ω * ∫ x in Part.obsClass j, φ x
      ∂(obsClassCondMeasureOrDefault Part π_minus ρO j ω : Measure 𝒳) := by
    intro j
    have hind : (Yj j).indicator (φ ∘ X_t) = fun ω ↦
        φ (X_t ω) * (Part.obsClass j).indicator (fun _ ↦ (1 : ℝ)) (X_t ω) := by
      ext ω; by_cases hx : X_t ω ∈ Part.obsClass j <;> simp [Yj, Y, hx]
    dsimp only [num]; rw [hind]
    exact condExp_mul_indicator_cell_ae_eq hX_t Part.toObservablePrimaryPartition hπ_minus ρO j
      hφ_meas hφ_int
  have hprod_ae : ∀ j, (fun ω ↦ q j ω * den j ω) =ᵐ[P] num j := fun j ↦
    (hnum_ae j).mono fun ω hω ↦ by
      dsimp only at hω ⊢
      by_cases h0 : den j ω = 0
      · rw [hω, h0]; ring
      · dsimp only [q]; rw [mul_right_comm, inv_mul_cancel₀ h0, one_mul]
  have hj_term : ∀ j, Integrable ((Yj j).indicator (q j)) P ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[𝒢] A →
        ∫ ω in A, (Yj j).indicator (q j) ω ∂P = ∫ ω in A, (Yj j).indicator (φ ∘ X_t) ω ∂P := by
    intro j
    let qp : Ω → ℝ := fun ω ↦ max (q j ω) 0
    let qm : Ω → ℝ := fun ω ↦ max (-q j ω) 0
    have hqp_prod : (fun ω ↦ qp ω * den j ω) =ᵐ[P] fun ω ↦ max (num j ω) 0 :=
      (hprod_ae j).mono fun ω hω ↦ by
        dsimp only [qp, den] at hω ⊢
        rw [max_mul_of_nonneg _ _ (obsClassPredMass_nonneg Part π_minus j ω), zero_mul, hω]
    have hqm_prod : (fun ω ↦ qm ω * den j ω) =ᵐ[P] fun ω ↦ max (-num j ω) 0 :=
      (hprod_ae j).mono fun ω hω ↦ by
        dsimp only [qm, den] at hω ⊢
        rw [max_mul_of_nonneg _ _ (obsClassPredMass_nonneg Part π_minus j ω), zero_mul,
          neg_mul, hω]
    have hnum_p : Integrable (fun ω ↦ max (num j ω) 0) P := integrable_condExp.pos_part
    have hnum_m : Integrable (fun ω ↦ max (-num j ω) 0) P := integrable_condExp.neg.pos_part
    have hqp := integrable_and_setIntegral_obs_quotient_nonneg h𝒢 hX_t Part hπ_minus j
      (fun _ ↦ le_max_right _ _) ((hq_m j).max measurable_const) (hnum_p.congr hqp_prod.symm)
    have hqm := integrable_and_setIntegral_obs_quotient_nonneg h𝒢 hX_t Part hπ_minus j
      (fun _ ↦ le_max_right _ _) ((hq_m j).neg.max measurable_const) (hnum_m.congr hqm_prod.symm)
    have hq_sub : (Yj j).indicator (q j) = (Yj j).indicator qp - (Yj j).indicator qm := by
      ext ω; by_cases hω : ω ∈ Yj j
      · simp only [Pi.sub_apply, indicator_of_mem hω, qp, qm]
        exact (max_zero_sub_eq_self (q j ω)).symm
      · simp [hω]
    have hqp_int : Integrable ((Yj j).indicator qp) P := hqp.1
    have hqm_int : Integrable ((Yj j).indicator qm) P := hqm.1
    refine ⟨hq_sub ▸ hqp_int.sub hqm_int, fun A hA ↦ ?_⟩
    have hqp_eq : ∫ ω in A, (Yj j).indicator qp ω ∂P = ∫ ω in A, qp ω * den j ω ∂P := hqp.2 hA
    have hqm_eq : ∫ ω in A, (Yj j).indicator qm ω ∂P = ∫ ω in A, qm ω * den j ω ∂P := hqm.2 hA
    rw [hq_sub]
    simp only [Pi.sub_apply]
    rw [integral_sub hqp_int.integrableOn hqm_int.integrableOn, hqp_eq, hqm_eq,
      setIntegral_congr_ae (h𝒢 A hA) (hqp_prod.mono fun _ h _ ↦ h),
      setIntegral_congr_ae (h𝒢 A hA) (hqm_prod.mono fun _ h _ ↦ h),
      ← integral_sub hnum_p.integrableOn hnum_m.integrableOn]
    simp_rw [max_zero_sub_eq_self]
    exact setIntegral_condExp h𝒢 (hφ_int.indicator (hYj_meas j)) hA
  let g₀ : Ω → ℝ := fun ω ↦ ∑ j : Fin (r + 1), (Yj j).indicator (q j) ω
  have hg₀_sm : StronglyMeasurable[𝒢 ⊔ MeasurableSpace.comap Y inferInstance] g₀ :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      ((hq_m j).mono le_sup_left le_rfl).indicator (hYj_filt j)).stronglyMeasurable
  have hg₀_int : Integrable g₀ P := integrable_finsetSum Finset.univ fun j _ ↦ (hj_term j).1
  have hg₀_condExp : g₀ =ᵐ[P] P[φ ∘ X_t | 𝒢 ⊔ MeasurableSpace.comap Y inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢_filt hφ_int
      (fun _ _ _ ↦ hg₀_int.integrableOn) (fun E hE _ ↦ ?_) hg₀_sm.aestronglyMeasurable
    have hE_sec := sup_comap_le_sectionDecompMeasurableSpace 𝒢 Y E hE
    have hdecomp_rhs : E.indicator (φ ∘ X_t) =
        fun ω ↦ ∑ j ∈ Finset.univ, E.indicator ((Yj j).indicator (φ ∘ X_t)) ω := by
      ext ω; rw [Finset.sum_eq_single (Y ω)]
      · by_cases hω : ω ∈ E <;> simp [Yj, hω]
      · intro j _ hj
        have hnot : ω ∉ Yj j := fun h ↦ hj h.symm
        by_cases hω : ω ∈ E <;> simp [hω, indicator_of_notMem hnot]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hdecomp_lhs : E.indicator g₀ =
        fun ω ↦ ∑ j ∈ Finset.univ, E.indicator ((Yj j).indicator (q j)) ω := by
      ext ω; by_cases hω : ω ∈ E <;> simp [g₀, hω]
    rw [← integral_indicator (h𝒢_filt E hE), ← integral_indicator (h𝒢_filt E hE)]
    simp only [hdecomp_lhs, hdecomp_rhs]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hj_term j).1.indicator (h𝒢_filt E hE),
        integral_finsetSum Finset.univ fun j _ ↦
          (hφ_int.indicator (hYj_meas j)).indicator (h𝒢_filt E hE)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨A, hA, hEA⟩ := hE_sec j
    rw [indicator_indicator, indicator_indicator, show E ∩ Yj j = A ∩ Yj j from hEA,
      ← indicator_indicator, ← indicator_indicator,
      integral_indicator (h𝒢 A hA), integral_indicator (h𝒢 A hA)]
    exact (hj_term j).2 hA
  refine hg₀_condExp.symm.trans <| ((ae_obsClassPredMass_pos_at_obsClassMap hX_t Part
    hπ_minus).and (ae_all_iff.mpr hnum_ae)).mono fun ω ⟨hpos, hnum⟩ ↦ ?_
  dsimp only [g₀]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : Part.obsClassMap (X_t ω) = j
  · have hmem : ω ∈ Yj j := hj
    have hmem' : ω ∈ {ω' | Part.obsClassMap (X_t ω') = j} := hj
    have hden_ne : den j ω ≠ 0 := (hj ▸ hpos).ne'
    have hnj := hnum j; dsimp only at hnj
    rw [indicator_of_mem hmem, indicator_of_mem hmem', one_mul]
    dsimp only [q]
    rw [hnj]
    exact inv_mul_cancel_left₀ hden_ne _
  · have hnot : ω ∉ Yj j := hj
    have hnot' : ω ∉ {ω' | Part.obsClassMap (X_t ω') = j} := hj
    rw [indicator_of_notMem hnot, indicator_of_notMem hnot', zero_mul]

theorem filtered_condExp_eq_sum_indicator_mul_integral_of_residual_empty
    {𝒢 𝒢_filt : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (h𝒢_filt : 𝒢_filt ≤ mΩ) {X_t : Ω → 𝒳} (hX_t : Measurable X_t)
    {π_minus : Ω → ProbabilityMeasure 𝒳} (Part : ObservablePartition 𝒳 m r)
    (hres : Part.obsClass (Fin.last r) = ∅)
    (h𝒢_filt_eq : 𝒢_filt = 𝒢 ⊔ MeasurableSpace.comap (Part.obsClassMap ∘ X_t) inferInstance)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢_filt] =ᵐ[P]
      fun ω ↦ ∑ j : Fin r,
        {ω' | Part.obsClassMap (X_t ω') = j.castSucc}.indicator (fun _ ↦ (1 : ℝ)) ω *
          ∫ x in Part.obsClass j.castSucc, φ x
            ∂(obsClassCondMeasureOrDefault Part π_minus ρO j.castSucc ω : Measure 𝒳) := by
  refine (filtered_condExp_eq_sum_indicator_mul_integral h𝒢 h𝒢_filt hX_t Part h𝒢_filt_eq
    hπ_minus ρO hφ_meas hφ_int).mono fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, Fin.sum_univ_castSucc]
  have hnot : ω ∉ {ω' | Part.obsClassMap (X_t ω') = Fin.last r} := fun hlast ↦ by
    have hmem := Part.mem_obsClass_obsClassMap (X_t ω); rw [hlast, hres] at hmem; exact hmem
  rw [indicator_of_notMem hnot, zero_mul, add_zero]

/-- Setwise static Bayes formula on observable classes: on $\{Y_t = j,\, p_{t,j}^{\mathcal{O},-}
> 0\}$, $\pi_t(C) = \pi_t^{O_j,-}(C) = \pi_t^-(C \cap O_j) / \pi_t^-(O_j)$ holds $P$-almost surely
for each Borel set $C$. -/
theorem static_bayes_obsClass_measureReal_ae {𝒢 𝒢_filt : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (h𝒢_filt : 𝒢_filt ≤ mΩ) {X_t : Ω → 𝒳} (hX_t : Measurable X_t)
    {π_minus π_filt : Ω → ProbabilityMeasure 𝒳} (Part : ObservablePartition 𝒳 m r)
    (h𝒢_filt_eq : 𝒢_filt = 𝒢 ⊔ MeasurableSpace.comap (Part.obsClassMap ∘ X_t) inferInstance)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (hπ_filt : IsRegularCondProbVersion 𝒢_filt P h𝒢_filt X_t π_filt)
    {C : Set 𝒳} (hC : MeasurableSet C) :
    ∀ᵐ ω ∂P, ∀ (j : Fin (r + 1)) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0),
      Part.obsClassMap (X_t ω) = j →
        (π_filt ω : Measure 𝒳).real C =
          (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳).real C ∧
        (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳).real C =
          (π_minus ω : Measure 𝒳).real (C ∩ Part.obsClass j) /
            (π_minus ω : Measure 𝒳).real (Part.obsClass j) := by
  by_cases hΩ : IsEmpty Ω
  · exact ae_of_all P fun ω ↦ hΩ.elim ω
  · obtain ⟨ω₀⟩ := not_isEmpty_iff.mp hΩ
    let ρO : Fin (r + 1) → ProbabilityMeasure 𝒳 := fun _ ↦ MeasureTheory.diracProba (X_t ω₀)
    refine ((hπ_filt.measureReal_ae_eq_condExp hC).trans
      (filtered_condExp_eq_sum_indicator_mul_integral h𝒢 h𝒢_filt hX_t Part h𝒢_filt_eq hπ_minus ρO
        (measurable_const.indicator hC) ((integrable_const (1 : ℝ)).indicator (hX_t hC)))).mono
      fun ω hω j h hj ↦ ⟨?_, obsClassCondMeasure_real_apply Part π_minus j ω h hC⟩
    dsimp only at hω
    rw [hω, Finset.sum_eq_single j]
    · have hmem : ω ∈ {ω' | Part.obsClassMap (X_t ω') = j} := hj
      rw [indicator_of_mem hmem, one_mul,
        obsClassCondMeasureOrDefault_of_ne_zero Part π_minus ρO j ω h, setIntegral_indicator hC,
        setIntegral_const, smul_eq_mul, mul_one]
      have hself : (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳) (Part.obsClass j ∩ C) =
          (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳) C := by
        rw [obsClassCondMeasure, condProbMeasure_toMeasure_apply _ _ h
            ((Part.measurableSet_obsClass j).inter hC),
          condProbMeasure_toMeasure_apply _ _ h hC, inter_right_comm, inter_self, inter_comm]
      simp only [Measure.real, hself]
    · intro k _ hkj
      have hnot : ω ∉ {ω' | Part.obsClassMap (X_t ω') = k} := fun hk ↦ hkj (hk.symm.trans hj)
      exact mul_eq_zero_of_left (indicator_of_notMem hnot _) _
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim

/-- Uniform static Bayes formula in $\mathcal{P}(\mathcal{X})$ on standard Borel spaces: for
$P$-almost every $\omega$, on $\{Y_t(\omega) = j,\, \pi_t^-(O_j)(\omega) \neq 0\}$ the filtered
law $\pi_t(\omega)$ equals the normalized restriction $\pi_t^{O_j,-}(\omega)$. -/
theorem static_bayes_obsClass_ae {𝒢 𝒢_filt : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace 𝒳] {P : Measure Ω} [IsFiniteMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (h𝒢_filt : 𝒢_filt ≤ mΩ) {X_t : Ω → 𝒳} (hX_t : Measurable X_t)
    {π_minus π_filt : Ω → ProbabilityMeasure 𝒳} (Part : ObservablePartition 𝒳 m r)
    (h𝒢_filt_eq : 𝒢_filt = 𝒢 ⊔ MeasurableSpace.comap (Part.obsClassMap ∘ X_t) inferInstance)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (hπ_filt : IsRegularCondProbVersion 𝒢_filt P h𝒢_filt X_t π_filt) :
    ∀ᵐ ω ∂P, ∀ (j : Fin (r + 1)) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0),
      Part.obsClassMap (X_t ω) = j →
        π_filt ω = condProbMeasure (π_minus ω) (Part.obsClass j) h := by
  by_cases hΩ : IsEmpty Ω
  · exact ae_of_all P fun ω ↦ hΩ.elim ω
  · obtain ⟨ω₀⟩ := not_isEmpty_iff.mp hΩ
    let ρO : Fin (r + 1) → ProbabilityMeasure 𝒳 := fun _ ↦ MeasureTheory.diracProba (X_t ω₀)
    let π_post : Ω → ProbabilityMeasure 𝒳 :=
      fun ω ↦ obsClassCondMeasureOrDefault Part π_minus ρO (Part.obsClassMap (X_t ω)) ω
    have hπ_m : Measurable fun ω ↦ (π_minus ω : Measure 𝒳) :=
      measurable_subtype_coe.comp (hπ_minus.measurable.mono h𝒢 le_rfl)
    have hbranch_m : ∀ j : Fin (r + 1),
        Measurable fun ω ↦ (obsClassCondMeasureOrDefault Part π_minus ρO j ω : Measure 𝒳) := by
      intro j
      refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
      have hm_den := (Measure.measurable_coe (Part.measurableSet_obsClass j)).comp hπ_m
      have hm_num := (Measure.measurable_coe (hC.inter (Part.measurableSet_obsClass j))).comp hπ_m
      have hite : (fun ω ↦ (obsClassCondMeasureOrDefault Part π_minus ρO j ω : Measure 𝒳) C) =
          fun ω ↦ if (π_minus ω : Measure 𝒳) (Part.obsClass j) = 0 then (ρO j : Measure 𝒳) C
            else (π_minus ω : Measure 𝒳) (C ∩ Part.obsClass j) *
              ((π_minus ω : Measure 𝒳) (Part.obsClass j))⁻¹ := by
        ext ω; split_ifs with h0
        · rw [obsClassCondMeasureOrDefault_of_eq_zero Part π_minus ρO j ω h0]
        · rw [obsClassCondMeasureOrDefault_of_ne_zero Part π_minus ρO j ω h0,
            obsClassCondMeasure, condProbMeasure_toMeasure_apply _ _ h0 hC, div_eq_mul_inv]
      exact hite ▸ Measurable.ite (hm_den (measurableSet_singleton 0)) measurable_const
        (hm_num.mul hm_den.inv)
    have hpost_coe_m : Measurable fun ω ↦ (π_post ω : Measure 𝒳) := by
      refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
      have hsum : (fun ω ↦ (π_post ω : Measure 𝒳) C) = fun ω ↦ ∑ j ∈ Finset.univ,
          {ω' | Part.obsClassMap (X_t ω') = j}.indicator
            (fun ω' ↦ (obsClassCondMeasureOrDefault Part π_minus ρO j ω' : Measure 𝒳) C) ω := by
        ext ω; rw [Finset.sum_eq_single (Part.obsClassMap (X_t ω))]
        · have hmem : ω ∈ {ω' | Part.obsClassMap (X_t ω') = Part.obsClassMap (X_t ω)} := rfl
          rw [indicator_of_mem hmem]
        · intro k _ hk; exact indicator_of_notMem hk.symm _
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      exact hsum ▸ Finset.measurable_sum Finset.univ fun j _ ↦
        ((Measure.measurable_coe hC).comp (hbranch_m j)).indicator
          ((Part.measurable_obsClassMap.comp hX_t) (measurableSet_singleton j))
    let κ : Kernel Ω 𝒳 := ⟨fun ω ↦ (π_post ω : Measure 𝒳), hpost_coe_m⟩
    have : IsMarkovKernel κ := ⟨fun ω ↦ (π_post ω).prop⟩
    have hpost_m : Measurable π_post :=
      (funext fun ω ↦ ProbabilityMeasure.toMeasure_injective
        (Kernel.probabilityMeasure_toMeasure κ ω) :
        Kernel.probabilityMeasure κ = π_post) ▸ Kernel.measurable_probabilityMeasure κ
    have hae_eq : π_filt =ᵐ[P] π_post :=
      ae_eq_of_forall_measurableSet_measureReal_eq le_rfl
        (hπ_filt.measurable.mono h𝒢_filt le_rfl) hpost_m fun C hC ↦
          ((static_bayes_obsClass_measureReal_ae h𝒢 h𝒢_filt hX_t Part h𝒢_filt_eq hπ_minus hπ_filt
            hC).and (ae_obsClassPredMass_pos_at_obsClassMap hX_t Part hπ_minus)).mono
          fun ω ⟨hsb, hp⟩ ↦ by
            let j := Part.obsClassMap (X_t ω)
            have hne := (obsClassPredMass_pos_iff Part π_minus j ω).mp hp
            dsimp only [π_post]
            rw [(hsb j hne rfl).1, obsClassCondMeasureOrDefault_of_ne_zero Part π_minus ρO j ω hne]
    refine hae_eq.mono fun ω hω j h hj ↦ ?_
    rw [hω]; dsimp only [π_post]
    rw [hj, obsClassCondMeasureOrDefault_of_ne_zero Part π_minus ρO j ω h, obsClassCondMeasure]

/-- Support concentration of the filtered conditional distribution on the observed class:
$\pi_t(O_j) = 1$ almost surely on $\{Y_t = j,\, p_{t,j}^{\mathcal{O},-} > 0\}$. -/
theorem filtered_measure_obsClass_eq_one_on_reachable_ae {𝒢 𝒢_filt : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (h𝒢_filt : 𝒢_filt ≤ mΩ) {X_t : Ω → 𝒳} (hX_t : Measurable X_t)
    {π_minus π_filt : Ω → ProbabilityMeasure 𝒳} (Part : ObservablePartition 𝒳 m r)
    (h𝒢_filt_eq : 𝒢_filt = 𝒢 ⊔ MeasurableSpace.comap (Part.obsClassMap ∘ X_t) inferInstance)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (hπ_filt : IsRegularCondProbVersion 𝒢_filt P h𝒢_filt X_t π_filt) (j : Fin (r + 1)) :
    ∀ᵐ ω ∂P, Part.obsClassMap (X_t ω) = j → 0 < obsClassPredMass Part π_minus j ω →
      (π_filt ω : Measure 𝒳) (Part.obsClass j) = 1 := by
  refine (static_bayes_obsClass_measureReal_ae h𝒢 h𝒢_filt hX_t Part h𝒢_filt_eq hπ_minus hπ_filt
    (Part.measurableSet_obsClass j)).mono fun ω hω hj hpos ↦ ?_
  have hreal := (hω j ((obsClassPredMass_pos_iff Part π_minus j ω).mp hpos) hj).1
  simp only [Measure.real, obsClassCondMeasure_self, ENNReal.toReal_one] at hreal
  exact (ENNReal.toReal_eq_one_iff _).mp hreal

/-- Almost-sure concentration of the filtered conditional distribution on the realized observable
class $O_{Y_t(\omega)}$. -/
theorem filtered_measure_obsClass_eq_one_ae {𝒢 𝒢_filt : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (h𝒢_filt : 𝒢_filt ≤ mΩ) {X_t : Ω → 𝒳} (hX_t : Measurable X_t)
    {π_minus π_filt : Ω → ProbabilityMeasure 𝒳} (Part : ObservablePartition 𝒳 m r)
    (h𝒢_filt_eq : 𝒢_filt = 𝒢 ⊔ MeasurableSpace.comap (Part.obsClassMap ∘ X_t) inferInstance)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (hπ_filt : IsRegularCondProbVersion 𝒢_filt P h𝒢_filt X_t π_filt) :
    ∀ᵐ ω ∂P, (π_filt ω : Measure 𝒳) (Part.obsClass (Part.obsClassMap (X_t ω))) = 1 :=
  ((ae_all_iff.mpr fun j ↦ filtered_measure_obsClass_eq_one_on_reachable_ae h𝒢 h𝒢_filt hX_t Part
    h𝒢_filt_eq hπ_minus hπ_filt j).and (ae_obsClassPredMass_pos_at_obsClassMap hX_t Part
    hπ_minus)).mono fun ω ⟨h, hpos⟩ ↦ h (Part.obsClassMap (X_t ω)) rfl hpos

end ObservableClasses

/-! ### Standing-model specializations at stage $t + 1$ -/

section ModelSpecializations

variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
  (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (t : ℕ)

theorem BasicModelAssumptions.condExp_mul_indicator_cell_ae_eq
    (ρ : Fin m → ProbabilityMeasure 𝒳) (i : Fin m)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ M.X (t + 1)) M.P) :
    M.P[(fun ω ↦ φ (M.X (t + 1) ω) *
        (M.part.cell i).indicator (fun _ ↦ (1 : ℝ)) (M.X (t + 1) ω)) |
      ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      fun ω ↦ cellPredMass M.part.toPrimaryPartition (M.π_pred t) i ω *
        ∫ x in M.part.cell i, φ x
          ∂(cellCondMeasureOrDefault M.part.toPrimaryPartition (M.π_pred t) ρ i ω : Measure 𝒳) := by
  have := M.isProbabilityMeasure_P
  exact Papers.arxiv_2608_13825.condExp_mul_indicator_cell_ae_eq (M.measurable_X (t + 1))
    M.part.toPrimaryPartition (M.isRegular_π_pred t) ρ i hφ_meas hφ_int

theorem BasicModelAssumptions.condExp_eq_sum_cellPredMass_mul_integral
    (ρ : Fin m → ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ M.X (t + 1)) M.P) :
    M.P[φ ∘ M.X (t + 1) | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      fun ω ↦ ∑ i : Fin m, cellPredMass M.part.toPrimaryPartition (M.π_pred t) i ω *
        ∫ x in M.part.cell i, φ x
          ∂(cellCondMeasureOrDefault M.part.toPrimaryPartition (M.π_pred t) ρ i ω : Measure 𝒳) := by
  have := M.isProbabilityMeasure_P
  exact Papers.arxiv_2608_13825.condExp_eq_sum_cellPredMass_mul_integral
    (M.measurable_X (t + 1)) M.part.toPrimaryPartition (M.isRegular_π_pred t) ρ hφ_meas hφ_int

theorem BasicModelAssumptions.obsClassPredMass_ae_eq_condExp (j : Fin (r + 1)) :
    obsClassPredMass M.part (M.π_pred t) j =ᵐ[M.P]
      M.P[{ω | obsProcess M.part M.X (t + 1) ω = j}.indicator (fun _ ↦ (1 : ℝ)) |
        ctrlFiltration (obsProcess M.part M.X) M.U t] :=
  Papers.arxiv_2608_13825.obsClassPredMass_ae_eq_condExp M.part (M.isRegular_π_pred t) j

theorem BasicModelAssumptions.static_bayes_obsClass_ae :
    ∀ᵐ ω ∂M.P, ∀ (j : Fin (r + 1)) (h : (M.π_pred t ω : Measure 𝒳) (M.part.obsClass j) ≠ 0),
      obsProcess M.part M.X (t + 1) ω = j →
        M.π (t + 1) ω = condProbMeasure (M.π_pred t ω) (M.part.obsClass j) h := by
  have := M.isProbabilityMeasure_P
  have := M.standardBorel_𝒳
  exact Papers.arxiv_2608_13825.static_bayes_obsClass_ae (M.ctrlFiltration_le t)
    (M.ctrlFiltration_le (t + 1)) (M.measurable_X (t + 1)) M.part
    (ctrlFiltration_succ_of_measurable_U (M.admissible.nonanticipative t))
    (M.isRegular_π_pred t) (M.isRegular_π (t + 1))

theorem BasicModelAssumptions.filtered_condExp_eq_sum_indicator_mul_integral
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ M.X (t + 1)) M.P) :
    M.P[φ ∘ M.X (t + 1) | ctrlFiltration (obsProcess M.part M.X) M.U (t + 1)] =ᵐ[M.P]
      fun ω ↦ ∑ j : Fin (r + 1),
        {ω' | obsProcess M.part M.X (t + 1) ω' = j}.indicator (fun _ ↦ (1 : ℝ)) ω *
          ∫ x in M.part.obsClass j, φ x
            ∂(obsClassCondMeasureOrDefault M.part (M.π_pred t) ρO j ω : Measure 𝒳) := by
  have := M.isProbabilityMeasure_P
  exact Papers.arxiv_2608_13825.filtered_condExp_eq_sum_indicator_mul_integral
    (M.ctrlFiltration_le t) (M.ctrlFiltration_le (t + 1)) (M.measurable_X (t + 1)) M.part
    (ctrlFiltration_succ_of_measurable_U (M.admissible.nonanticipative t))
    (M.isRegular_π_pred t) ρO hφ_meas hφ_int

theorem BasicModelAssumptions.filtered_measure_obsClass_eq_one_ae :
    ∀ᵐ ω ∂M.P,
      (M.π (t + 1) ω : Measure 𝒳) (M.part.obsClass (obsProcess M.part M.X (t + 1) ω)) = 1 := by
  have := M.isProbabilityMeasure_P
  exact Papers.arxiv_2608_13825.filtered_measure_obsClass_eq_one_ae (M.ctrlFiltration_le t)
    (M.ctrlFiltration_le (t + 1)) (M.measurable_X (t + 1)) M.part
    (ctrlFiltration_succ_of_measurable_U (M.admissible.nonanticipative t))
    (M.isRegular_π_pred t) (M.isRegular_π (t + 1))

end ModelSpecializations

/-! ### Atomic, continuous, and mixed class laws and density decompositions -/

section ClassDensities

/-- Class-dependent Radon–Nikodym conditional density $z(x) = \frac{d\mu}{d\lambda}(x)$ of a
probability measure $\mu \in \mathcal{P}(\mathcal{X})$ with respect to a dominating measure
$\lambda$ on $\mathcal{X}$. -/
noncomputable def classCondDensity {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (dom : Measure 𝒳) (x : 𝒳) : ℝ :=
  ((μ : Measure 𝒳).rnDeriv dom x).toReal

@[simp, grind =]
theorem classCondDensity_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (dom : Measure 𝒳) (x : 𝒳) :
    classCondDensity μ dom x = ((μ : Measure 𝒳).rnDeriv dom x).toReal := rfl

theorem classCondDensity_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (dom : Measure 𝒳) (x : 𝒳) :
    0 ≤ classCondDensity μ dom x :=
  ENNReal.toReal_nonneg

theorem measurable_classCondDensity {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (dom : Measure 𝒳) :
    Measurable (classCondDensity μ dom) :=
  (Measure.measurable_rnDeriv (μ : Measure 𝒳) dom).ennreal_toReal

theorem setIntegral_classCondDensity_eq_one_of_measure_eq_one {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : ProbabilityMeasure 𝒳} {dom : Measure 𝒳} [SigmaFinite dom]
    {O : Set 𝒳} (hac : (μ : Measure 𝒳) ≪ dom) (hsupp : (μ : Measure 𝒳) O = 1) :
    ∫ x in O, classCondDensity μ dom x ∂dom = 1 := by
  simp only [classCondDensity_apply]
  rw [Measure.setIntegral_toReal_rnDeriv hac O, Measure.real, hsupp, ENNReal.toReal_one]

theorem setIntegral_classCondDensity_eq_one {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (j : Fin (r + 1))
    {μ : ProbabilityMeasure 𝒳} {dom : Measure 𝒳} [SigmaFinite dom]
    (hac : (μ : Measure 𝒳) ≪ dom) (hsupp : (μ : Measure 𝒳) (Part.obsClass j) = 1) :
    ∫ x in Part.obsClass j, classCondDensity μ dom x ∂dom = 1 :=
  setIntegral_classCondDensity_eq_one_of_measure_eq_one hac hsupp

theorem setIntegral_eq_setIntegral_mul_classCondDensity {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : ProbabilityMeasure 𝒳} {dom : Measure 𝒳} [SigmaFinite dom]
    (hac : (μ : Measure 𝒳) ≪ dom) (O : Set 𝒳) (φ : 𝒳 → ℝ) :
    ∫ x in O, φ x ∂(μ : Measure 𝒳) = ∫ x in O, φ x * classCondDensity μ dom x ∂dom := by
  simp only [classCondDensity_apply]
  calc ∫ x in O, φ x ∂(μ : Measure 𝒳)
      = ∫ x in O, ((μ : Measure 𝒳).rnDeriv dom x).toReal * φ x ∂dom :=
        (setIntegral_toReal_rnDeriv_mul' hac φ O).symm
    _ = ∫ x in O, φ x * ((μ : Measure 𝒳).rnDeriv dom x).toReal ∂dom := by
        congr 1; ext x; exact mul_comm _ _

/-- Purely atomic dominating measure $\lambda^{\mathrm{a}} = \sum_{k=1}^n \delta_{a_k}$ on
$\mathcal{X}$. -/
noncomputable def atomicDomMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (a : Fin n → 𝒳) : Measure 𝒳 :=
  ∑ k : Fin n, Measure.dirac (a k)

instance instIsFiniteMeasureAtomicDomMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (a : Fin n → 𝒳) : IsFiniteMeasure (atomicDomMeasure a) := by
  rw [atomicDomMeasure, ← Measure.sum_fintype]
  exact ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]; simp [tsum_fintype]⟩

theorem sum_classCondDensity_atomicDomMeasure_eq_one {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (a : Fin n → 𝒳) {O : Set 𝒳} (hO : MeasurableSet O) (haO : Set.range a ⊆ O)
    {μ : ProbabilityMeasure 𝒳} (hac : (μ : Measure 𝒳) ≪ atomicDomMeasure a)
    (hsupp : (μ : Measure 𝒳) O = 1) :
    ∑ k : Fin n, classCondDensity μ (atomicDomMeasure a) (a k) = 1 := by
  have hres : (atomicDomMeasure a).restrict O = atomicDomMeasure a := by
    ext s hs
    have hsO : MeasurableSet (s ∩ O) := hs.inter hO
    rw [Measure.restrict_apply hs, atomicDomMeasure, ← Measure.sum_fintype,
      Measure.sum_apply _ hsO, Measure.sum_apply _ hs]
    refine tsum_congr fun k ↦ ?_
    rw [Measure.dirac_apply' _ hsO, Measure.dirac_apply' _ hs]
    by_cases hks : a k ∈ s
    · have hk_inter : a k ∈ s ∩ O := ⟨hks, haO ⟨k, rfl⟩⟩
      rw [indicator_of_mem hk_inter, indicator_of_mem hks]
    · have hk_not : a k ∉ s ∩ O := fun h ↦ hks h.1
      rw [indicator_of_notMem hk_not, indicator_of_notMem hks]
  have hint := setIntegral_classCondDensity_eq_one_of_measure_eq_one hac hsupp
  change ∫ x, classCondDensity μ (atomicDomMeasure a) x ∂(atomicDomMeasure a).restrict O = 1
    at hint
  rw [hres, atomicDomMeasure, integral_finsetSum_measure (fun k _ ↦
    integrable_dirac' (measurable_classCondDensity _ _).stronglyMeasurable (by simp))] at hint
  exact (Finset.sum_congr rfl fun k _ ↦
    (integral_dirac' _ (a k) (measurable_classCondDensity _ _).stronglyMeasurable).symm).trans hint

/-- Any probability measure concentrating mass $1$ on a measurable singleton $\{a_0\}$ equals the
Dirac probability measure $\delta_{a_0}$. -/
theorem eq_diracProba_of_measure_singleton_eq_one {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {μ : ProbabilityMeasure 𝒳} {a₀ : 𝒳}
    (hsupp : (μ : Measure 𝒳) {a₀} = 1) :
    μ = MeasureTheory.diracProba a₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hae : ∀ᵐ x ∂(μ : Measure 𝒳), x ∈ ({a₀} : Finset 𝒳) := by
    rw [ae_iff]
    have hc : {x : 𝒳 | x ∉ ({a₀} : Finset 𝒳)} = ({a₀} : Set 𝒳)ᶜ := by ext x; simp
    rw [hc, prob_compl_eq_zero_iff (measurableSet_singleton a₀)]
    exact hsupp
  rw [Measure.ae_mem_finset_iff.mp hae, Finset.sum_singleton, hsupp, one_smul]; rfl

theorem obsClassCondMeasure_eq_diracProba_of_singleton {Ω 𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
    (π_minus : Ω → ProbabilityMeasure 𝒳) (j : Fin (r + 1)) (ω : Ω)
    (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0) {a₀ : 𝒳}
    (hsingle : Part.obsClass j = {a₀}) :
    obsClassCondMeasure Part π_minus j ω h = MeasureTheory.diracProba a₀ :=
  eq_diracProba_of_measure_singleton_eq_one (hsingle ▸ obsClassCondMeasure_self Part π_minus j ω h)

/-- Continuous dominating measure $\lambda^{\mathrm{c}} = \mathrm{vol}|_O$ obtained by restricting
the ambient volume measure on $\mathcal{X}$ to $O \subseteq \mathcal{X}$. -/
noncomputable def continuousDomMeasure {𝒳 : Type*} [MeasureSpace 𝒳] (O : Set 𝒳) : Measure 𝒳 :=
  volume.restrict O

@[simp]
theorem continuousDomMeasure_apply {𝒳 : Type*} [MeasureSpace 𝒳] (O : Set 𝒳)
    {C : Set 𝒳} (hC : MeasurableSet C) :
    continuousDomMeasure O C = volume (C ∩ O) :=
  Measure.restrict_apply hC

/-- Euclidean continuous dominating measure $\lambda^{\mathrm{c}} = \mathrm{Leb}_d|_O$ on
$\mathbb{R}^d$. -/
noncomputable abbrev euclideanContinuousDomMeasure (d : ℕ)
    (O : Set (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  continuousDomMeasure O

/-- Mixed dominating measure $\lambda^{\mathrm{m}} = \mu_{\mathrm{leb}}|_C + \sum_{a \in D}
w_a \delta_a$ combining a continuous restriction on $C$ with weighted atoms on $D$. -/
noncomputable def mixedDomMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ_leb : Measure 𝒳) (C D : Set 𝒳) (w : D → ℝ) : Measure 𝒳 :=
  μ_leb.restrict C + Measure.sum fun a : D ↦ ENNReal.ofReal (w a) • Measure.dirac a.1

theorem sigmaFinite_mixedDomMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (μ_leb : Measure 𝒳) [SigmaFinite μ_leb] (C : Set 𝒳) {D : Set 𝒳} (hD : D.Countable)
    (w : D → ℝ) : SigmaFinite (mixedDomMeasure μ_leb C D w) := by
  have : Countable D := hD.to_subtype
  have hD_meas : MeasurableSet D := hD.measurableSet
  let ν : Measure 𝒳 := Measure.sum fun a : D ↦ ENNReal.ofReal (w a) • Measure.dirac a.1
  have hν_sf : SigmaFinite ν := by
    refine Measure.sigmaFinite_of_countable (S := insert Dᶜ ((fun x : 𝒳 ↦ ({x} : Set 𝒳)) '' D))
      ((hD.image _).insert _) (fun s hs ↦ ?_) ?_
    · rcases mem_insert_iff.mp hs with rfl | ⟨x, hxD, rfl⟩
      · rw [Measure.sum_apply _ hD_meas.compl]
        have h0 : ∀ a : D, (ENNReal.ofReal (w a) • Measure.dirac a.1) Dᶜ = 0 := fun a ↦ by
          simp [smul_apply, Measure.dirac_apply' _ hD_meas.compl, a.2]
        simp [h0]
      · dsimp only
        rw [Measure.sum_apply _ (measurableSet_singleton x), tsum_eq_single (⟨x, hxD⟩ : D)]
        · simp [smul_apply, ENNReal.ofReal_lt_top]
        · intro b hb
          have hne : b.1 ≠ x := fun h ↦ hb (Subtype.ext h)
          simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x), hne]
    · ext x; simp only [mem_sUnion, mem_insert_iff, mem_image, mem_univ, iff_true]
      by_cases hx : x ∈ D
      · exact ⟨{x}, Or.inr ⟨x, hx, rfl⟩, rfl⟩
      · exact ⟨Dᶜ, Or.inl rfl, hx⟩
  rw [mixedDomMeasure]
  exact @MeasureTheory.Add.sigmaFinite 𝒳 _ (μ_leb.restrict C) ν inferInstance hν_sf

/-- Mixed class density normalization: when $O = C \cup D$ with disjoint measurable $C$ and
countable $D$ and $w_a > 0$, $\int_C z(x)\,\mu_{\mathrm{leb}}(dx) + \sum_{a \in D} w_a z(a) = 1$. -/
theorem mixedDomMeasure_normalization {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {μ_leb : Measure 𝒳} [SigmaFinite μ_leb]
    {C D : Set 𝒳} (hC : MeasurableSet C) (hD : D.Countable) (_hCD : Disjoint C D)
    {w : D → ℝ} (hw : ∀ a : D, 0 < w a) {μ : ProbabilityMeasure 𝒳}
    (hac : (μ : Measure 𝒳) ≪ mixedDomMeasure μ_leb C D w) (hsupp : (μ : Measure 𝒳) (C ∪ D) = 1) :
    ∫ x in C, classCondDensity μ (mixedDomMeasure μ_leb C D w) x ∂μ_leb +
      ∑' a : D, w a * classCondDensity μ (mixedDomMeasure μ_leb C D w) a.1 = 1 := by
  have : Countable D := hD.to_subtype
  have : SigmaFinite (mixedDomMeasure μ_leb C D w) := sigmaFinite_mixedDomMeasure μ_leb C hD w
  let z := classCondDensity μ (mixedDomMeasure μ_leb C D w)
  let ν : Measure 𝒳 := Measure.sum fun a : D ↦ ENNReal.ofReal (w a) • Measure.dirac a.1
  have hCD_meas : MeasurableSet (C ∪ D) := hC.union hD.measurableSet
  have hres : (mixedDomMeasure μ_leb C D w).restrict (C ∪ D) = mixedDomMeasure μ_leb C D w := by
    rw [mixedDomMeasure, Measure.restrict_add, Measure.restrict_restrict hCD_meas,
      inter_eq_right.mpr subset_union_left]
    congr 1; ext s hs
    rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter hCD_meas), Measure.sum_apply _ hs]
    refine tsum_congr fun a ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.inter hCD_meas)]
    by_cases has : a.1 ∈ s
    · have ha_inter : a.1 ∈ s ∩ (C ∪ D) := ⟨has, Or.inr a.2⟩
      rw [indicator_of_mem ha_inter, indicator_of_mem has]
    · have ha_not : a.1 ∉ s ∩ (C ∪ D) := fun h ↦ has h.1
      rw [indicator_of_notMem ha_not, indicator_of_notMem has]
  have hone := setIntegral_classCondDensity_eq_one_of_measure_eq_one hac hsupp
  have hint : Integrable z (μ_leb.restrict C + ν) := by
    change Integrable z (mixedDomMeasure μ_leb C D w)
    rw [← hres]
    exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top (μ : Measure 𝒳) (C ∪ D))
  change ∫ x, z x ∂(mixedDomMeasure μ_leb C D w).restrict (C ∪ D) = 1 at hone
  rw [hres] at hone
  change ∫ x, z x ∂(μ_leb.restrict C + ν) = 1 at hone
  rw [integral_add_measure hint.left_of_add_measure hint.right_of_add_measure,
    integral_sum_dirac fun _ ↦ ENNReal.ofReal_ne_top] at hone
  refine (congrArg (∫ x in C, z x ∂μ_leb + ·) (tsum_congr fun a ↦ ?_)).trans hone
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hw a).le]

theorem mul_classCondDensity_mixedDomMeasure_atom {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {μ_leb : Measure 𝒳} [SigmaFinite μ_leb]
    {C D : Set 𝒳} (hD : D.Countable) (hCD : Disjoint C D)
    {w : D → ℝ} (hw : ∀ a : D, 0 < w a) {μ : ProbabilityMeasure 𝒳}
    (hac : (μ : Measure 𝒳) ≪ mixedDomMeasure μ_leb C D w) (a : D) :
    w a * classCondDensity μ (mixedDomMeasure μ_leb C D w) a.1 =
      (μ : Measure 𝒳).real {a.1} := by
  have : SigmaFinite (mixedDomMeasure μ_leb C D w) := sigmaFinite_mixedDomMeasure μ_leb C hD w
  have ha_not_C : a.1 ∉ C := disjoint_right.mp hCD a.2
  have hint := setIntegral_eq_setIntegral_mul_classCondDensity hac {a.1} (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_one_eq_measureReal, one_mul] at hint
  have hres : (mixedDomMeasure μ_leb C D w).restrict {a.1} =
      ENNReal.ofReal (w a) • Measure.dirac a.1 := by
    ext s hs
    have hs1 : MeasurableSet (s ∩ {a.1}) := hs.inter (measurableSet_singleton a.1)
    rw [Measure.restrict_apply hs, mixedDomMeasure, add_apply, Measure.restrict_apply hs1,
      Measure.sum_apply _ hs1, tsum_eq_single a]
    · have hC0 : s ∩ {a.1} ∩ C = ∅ := by
        ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hxa⟩, hxC⟩; exact ha_not_C (hxa ▸ hxC)
      simp only [hC0, measure_empty, zero_add, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs1]
      by_cases has : a.1 ∈ s <;> simp [has]
    · intro b hb
      have hba : b.1 ≠ a.1 := fun h ↦ hb (Subtype.ext h)
      have hnot : b.1 ∉ s ∩ {a.1} := fun h ↦ hba h.2
      simp [smul_apply, Measure.dirac_apply' _ hs1, hnot]
  change (μ : Measure 𝒳).real {a.1} = ∫ x, classCondDensity μ (mixedDomMeasure μ_leb C D w) x
    ∂(mixedDomMeasure μ_leb C D w).restrict {a.1} at hint
  rw [hres, integral_smul_measure, integral_dirac' _ a.1
    (measurable_classCondDensity _ _).stronglyMeasurable,
    ENNReal.toReal_ofReal (hw a).le, smul_eq_mul] at hint
  exact hint.symm

/-- Density form of the predictive conditional decomposition across observable classes:
$\mathbb{E}[\varphi(X_t) \mid \mathcal{G}] = \sum_{j=1}^{r+1} p_{t,j}^{\mathcal{O},-}
\int_{O_j} \varphi(x) z_t^j(x)\,\lambda_j(dx)$ almost surely. -/
theorem predictive_condExp_eq_sum_classCondDensity {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] {m r : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳) (dom : Fin (r + 1) → Measure 𝒳)
    [∀ j, SigmaFinite (dom j)]
    (hac : ∀ᵐ ω ∂P, ∀ (j : Fin (r + 1)) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0),
      (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳) ≪ dom j)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢] =ᵐ[P]
      fun ω ↦ ∑ j : Fin (r + 1), obsClassPredMass Part π_minus j ω *
        ∫ x in Part.obsClass j,
          φ x * classCondDensity (obsClassCondMeasureOrDefault Part π_minus ρO j ω) (dom j) x
          ∂(dom j) := by
  refine ((condExp_eq_sum_obsClassPredMass_mul_integral hX_t Part hπ_minus ρO hφ_meas hφ_int).and
    hac).mono fun ω ⟨hω, hac_ω⟩ ↦ ?_
  dsimp only at hω ⊢
  rw [hω]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h0 : (π_minus ω : Measure 𝒳) (Part.obsClass j) = 0
  · rw [(obsClassPredMass_eq_zero_iff Part π_minus j ω).mpr h0, zero_mul, zero_mul]
  · rw [obsClassCondMeasureOrDefault_of_ne_zero Part π_minus ρO j ω h0,
      setIntegral_eq_setIntegral_mul_classCondDensity (hac_ω j h0)]

theorem predictive_condExp_eq_sum_classCondDensity_of_residual_empty {Ω 𝒳 : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] {m r : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ}
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hres : Part.obsClass (Fin.last r) = ∅)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳) (dom : Fin (r + 1) → Measure 𝒳)
    [∀ j, SigmaFinite (dom j)]
    (hac : ∀ᵐ ω ∂P, ∀ (j : Fin (r + 1)) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0),
      (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳) ≪ dom j)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢] =ᵐ[P]
      fun ω ↦ ∑ j : Fin r, obsClassPredMass Part π_minus j.castSucc ω *
        ∫ x in Part.obsClass j.castSucc, φ x *
          classCondDensity (obsClassCondMeasureOrDefault Part π_minus ρO j.castSucc ω)
            (dom j.castSucc) x ∂(dom j.castSucc) := by
  refine (predictive_condExp_eq_sum_classCondDensity hX_t Part hπ_minus ρO dom hac
    hφ_meas hφ_int).mono fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, Fin.sum_univ_castSucc]
  simp [obsClassPredMass, hres]

/-- Density form of the filtered conditional decomposition across observable classes:
$\mathbb{E}[\varphi(X_t) \mid \mathcal{G} \vee \sigma(Y_t)] = \sum_{j=1}^{r+1}
\mathbf{1}_{\{Y_t = j\}} \int_{O_j} \varphi(x) z_t^j(x)\,\lambda_j(dx)$ almost surely. -/
theorem filtered_condExp_eq_sum_classCondDensity {Ω 𝒳 : Type*}
    {𝒢 𝒢_filt : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] {m r : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) (h𝒢_filt : 𝒢_filt ≤ mΩ)
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r)
    (h𝒢_filt_eq : 𝒢_filt = 𝒢 ⊔ MeasurableSpace.comap (Part.obsClassMap ∘ X_t) inferInstance)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳) (dom : Fin (r + 1) → Measure 𝒳)
    [∀ j, SigmaFinite (dom j)]
    (hac : ∀ᵐ ω ∂P, ∀ (j : Fin (r + 1)) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0),
      (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳) ≪ dom j)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢_filt] =ᵐ[P]
      fun ω ↦ ∑ j : Fin (r + 1),
        {ω' | Part.obsClassMap (X_t ω') = j}.indicator (fun _ ↦ (1 : ℝ)) ω *
          ∫ x in Part.obsClass j,
            φ x * classCondDensity (obsClassCondMeasureOrDefault Part π_minus ρO j ω) (dom j) x
            ∂(dom j) := by
  refine (((filtered_condExp_eq_sum_indicator_mul_integral h𝒢 h𝒢_filt hX_t Part h𝒢_filt_eq
    hπ_minus ρO hφ_meas hφ_int).and hac).and
    (ae_obsClassPredMass_pos_at_obsClassMap hX_t Part hπ_minus)).mono
    fun ω ⟨⟨hω, hac_ω⟩, hpos_ω⟩ ↦ ?_
  dsimp only at hω ⊢
  rw [hω]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : Part.obsClassMap (X_t ω) = j
  · have hne : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0 :=
      (obsClassPredMass_pos_iff Part π_minus j ω).mp (hj ▸ hpos_ω)
    have hmem : ω ∈ {ω' | Part.obsClassMap (X_t ω') = j} := hj
    rw [indicator_of_mem hmem, one_mul, one_mul,
      obsClassCondMeasureOrDefault_of_ne_zero Part π_minus ρO j ω hne,
      setIntegral_eq_setIntegral_mul_classCondDensity (hac_ω j hne)]
  · have hnot : ω ∉ {ω' | Part.obsClassMap (X_t ω') = j} := hj
    rw [indicator_of_notMem hnot, zero_mul, zero_mul]

theorem filtered_condExp_eq_sum_classCondDensity_of_residual_empty {Ω 𝒳 : Type*}
    {𝒢 𝒢_filt : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] {m r : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) (h𝒢_filt : 𝒢_filt ≤ mΩ)
    {X_t : Ω → 𝒳} (hX_t : Measurable X_t) {π_minus : Ω → ProbabilityMeasure 𝒳}
    (Part : ObservablePartition 𝒳 m r) (hres : Part.obsClass (Fin.last r) = ∅)
    (h𝒢_filt_eq : 𝒢_filt = 𝒢 ⊔ MeasurableSpace.comap (Part.obsClassMap ∘ X_t) inferInstance)
    (hπ_minus : IsRegularCondProbVersion 𝒢 P h𝒢 X_t π_minus)
    (ρO : Fin (r + 1) → ProbabilityMeasure 𝒳) (dom : Fin (r + 1) → Measure 𝒳)
    [∀ j, SigmaFinite (dom j)]
    (hac : ∀ᵐ ω ∂P, ∀ (j : Fin (r + 1)) (h : (π_minus ω : Measure 𝒳) (Part.obsClass j) ≠ 0),
      (obsClassCondMeasure Part π_minus j ω h : Measure 𝒳) ≪ dom j)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ X_t) P) :
    P[φ ∘ X_t | 𝒢_filt] =ᵐ[P]
      fun ω ↦ ∑ j : Fin r,
        {ω' | Part.obsClassMap (X_t ω') = j.castSucc}.indicator (fun _ ↦ (1 : ℝ)) ω *
          ∫ x in Part.obsClass j.castSucc, φ x *
            classCondDensity (obsClassCondMeasureOrDefault Part π_minus ρO j.castSucc ω)
              (dom j.castSucc) x ∂(dom j.castSucc) := by
  refine (filtered_condExp_eq_sum_classCondDensity h𝒢 h𝒢_filt hX_t Part h𝒢_filt_eq
    hπ_minus ρO dom hac hφ_meas hφ_int).mono fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, Fin.sum_univ_castSucc]
  have hnot : ω ∉ {ω' | Part.obsClassMap (X_t ω') = Fin.last r} := fun hlast ↦ by
    have hmem := Part.mem_obsClass_obsClassMap (X_t ω); rw [hlast, hres] at hmem; exact hmem
  rw [indicator_of_notMem hnot, zero_mul, add_zero]

end ClassDensities

end Papers.arxiv_2608_13825
