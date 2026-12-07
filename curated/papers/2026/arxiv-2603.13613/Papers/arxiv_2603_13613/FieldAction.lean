module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos C. Rodriguez, "Robust Sequential
   Tracking via Bounded Information Geometry and Non-Parametric Field Actions", arXiv:2603.13613
   (v1), https://arxiv.org/abs/2603.13613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13613.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Non-Parametric Field Actions and Bounded Probability Droplets

Formalization of Sections 2 and 3 (Eqs. 1–6) from Carlos C. Rodriguez, "Robust Sequential
Tracking via Bounded Information Geometry and Non-Parametric Field Actions" (`arXiv:2603.13613v1`),
including infinite-dimensional non-normalizability via Riesz's lemma, Radon–Nikodym prior
normalization (`integral_toReal_rnDeriv_eq_one`), and global variational optimality of bounded
probability droplets, proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_13613

/-! ### Section 2: Unnormalizability of Ignorant Uniform Priors on Non-Compact Spaces -/

section NonCompactUniform

/-- No positive constant function is integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem not_integrable_const_pos_volume {c : ℝ} (hc : 0 < c) :
    ¬ Integrable (fun _ : ℝ ↦ c) volume := by
  rw [integrable_const_iff]
  rintro (rfl | hfin)
  · exact lt_irrefl 0 hc
  · exact absurd (@measure_lt_top ℝ _ volume hfin Set.univ) (by simp)

/-- No positive constant probability density exists for Lebesgue measure on $\mathbb{R}$. -/
theorem not_exists_const_prob_density_volume :
    ¬ ∃ c : ℝ, 0 < c ∧ Integrable (fun _ : ℝ ↦ c) volume ∧ ∫ _ : ℝ, c ∂volume = 1 := by
  rintro ⟨c, hc, hint, _⟩
  exact not_integrable_const_pos_volume hc hint

private lemma exists_unit_vector_dist_ge_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) (s : Set E) (hs : s.Finite) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ y ∈ s, (1 / 2 : ℝ) ≤ ‖x - y‖ := by
  set F : Submodule ℝ E := Submodule.span ℝ s
  have hfin : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ hs
  have hFc : IsClosed (F : Set E) := Submodule.isClosed_of_finiteDimensional F
  have hF : ∃ x : E, x ∉ F := by
    by_contra h; push Not at h
    have htop : F = ⊤ := top_unique fun x _ ↦ h x
    have hfin_top : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := htop ▸ hfin
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := E)))
  obtain ⟨x₀, _, hx₀_norm, hx₀_dist⟩ :=
    riesz_lemma_of_lt_one hFc hF (show (1 / 2 : ℝ) < 1 by norm_num)
  exact ⟨x₀, hx₀_norm, fun y hy ↦ hx₀_dist y (Submodule.subset_span hy)⟩

private noncomputable def rieszSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) : ℕ → E
  | n => Classical.choose (exists_unit_vector_dist_ge_half hinf
      (Set.range fun k : Fin n ↦ rieszSeq hinf k.1) (Set.finite_range _))

/-- By Riesz's lemma, every infinite-dimensional real normed space admits a sequence of unit
vectors with pairwise distances at least $1 / 2$. -/
theorem exists_unit_seq_norm_sub_ge_half_of_infiniteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ ∀ m n, m < n → (1 / 2 : ℝ) ≤ ‖u n - u m‖ := by
  refine ⟨rieszSeq hinf, fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · rw [rieszSeq]
    exact (Classical.choose_spec
      (exists_unit_vector_dist_ge_half hinf _ (Set.finite_range _))).1
  · rw [rieszSeq]
    exact (Classical.choose_spec
      (exists_unit_vector_dist_ge_half hinf _ (Set.finite_range _))).2 _ ⟨⟨m, hmn⟩, rfl⟩

/-- In an infinite-dimensional real normed space, any Borel translation-invariant measure giving
positive measure to the open ball of radius $1 / 4$ assigns infinite measure to the open ball of
radius $2$. -/
theorem not_exists_locallyFinite_addLeftInvariant_measure_of_infiniteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) (μ : Measure E) [μ.IsAddLeftInvariant]
    (hpos : 0 < μ (Metric.ball 0 (1 / 4))) :
    μ (Metric.ball 0 2) = ⊤ := by
  obtain ⟨u, hu_norm, hu_sep⟩ := exists_unit_seq_norm_sub_ge_half_of_infiniteDimensional hinf
  have hball_meas : ∀ n : ℕ, MeasurableSet (Metric.ball (u n) (1 / 4)) :=
    fun _ ↦ Metric.isOpen_ball.measurableSet
  have hball_sub : ∀ n : ℕ, Metric.ball (u n) (1 / 4) ⊆ Metric.ball (0 : E) 2 := fun n x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hx
    have htri : ‖x‖ ≤ ‖x - u n‖ + ‖u n‖ := by simpa using norm_add_le (x - u n) (u n)
    rw [hu_norm n] at htri; linarith
  have hball_disj : Pairwise fun m n : ℕ ↦
      Disjoint (Metric.ball (u m) (1 / 4)) (Metric.ball (u n) (1 / 4)) := fun m n hmn ↦
    Set.disjoint_left.2 fun x hxm hxn ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hxm hxn
      have hsep : (1 / 2 : ℝ) ≤ ‖u n - u m‖ := by
        rcases lt_or_gt_of_ne hmn with h | h
        · exact hu_sep m n h
        · rw [← norm_neg, neg_sub]; exact hu_sep n m h
      have htri : ‖u n - u m‖ ≤ ‖x - u m‖ + ‖x - u n‖ := by
        simpa [sub_sub_sub_cancel_left] using norm_sub_le (x - u m) (x - u n)
      linarith
  have hball_eq : ∀ n : ℕ, μ (Metric.ball (u n) (1 / 4)) = μ (Metric.ball 0 (1 / 4)) := fun n ↦ by
    have hpre : (fun x : E ↦ u n + x) ⁻¹' Metric.ball (u n) (1 / 4) = Metric.ball 0 (1 / 4) := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    have hmap := Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) (u n)
    have hmeas_add : Measurable (fun x : E ↦ u n + x) :=
      (continuous_const.add continuous_id).measurable
    calc μ (Metric.ball (u n) (1 / 4))
        = (Measure.map (u n + ·) μ) (Metric.ball (u n) (1 / 4)) := by rw [hmap]
      _ = μ ((u n + ·) ⁻¹' Metric.ball (u n) (1 / 4)) := Measure.map_apply hmeas_add (hball_meas n)
      _ = μ (Metric.ball 0 (1 / 4)) := by rw [hpre]
  have hsum_le : ∀ N : ℕ, (N : ℝ≥0∞) * μ (Metric.ball 0 (1 / 4)) ≤ μ (Metric.ball 0 2) := fun N ↦ by
    have hmeas_u := measure_biUnion_finset (μ := μ) (s := Finset.range N)
      (f := fun n ↦ Metric.ball (u n) (1 / 4))
      (fun m _ n _ hmn ↦ hball_disj hmn) (fun n _ ↦ hball_meas n)
    calc (N : ℝ≥0∞) * μ (Metric.ball 0 (1 / 4))
        = ∑ n ∈ Finset.range N, μ (Metric.ball (u n) (1 / 4)) := by simp_rw [hball_eq]; simp
      _ = μ (⋃ n ∈ Finset.range N, Metric.ball (u n) (1 / 4)) := hmeas_u.symm
      _ ≤ μ (Metric.ball 0 2) := measure_mono (Set.iUnion₂_subset fun n _ ↦ hball_sub n)
  by_contra hne
  have hlt : μ (Metric.ball 0 2) < ⊤ := lt_top_iff_ne_top.2 hne
  have hball_lt : μ (Metric.ball 0 (1 / 4)) < ⊤ := by simpa using (hsum_le 1).trans_lt hlt
  have hc_pos : (0 : ℝ) < (μ (Metric.ball 0 (1 / 4))).toReal :=
    ENNReal.toReal_pos hpos.ne' hball_lt.ne
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((μ (Metric.ball 0 2)).toReal / (μ (Metric.ball 0 (1 / 4))).toReal)
  have hle_real : (N : ℝ) * (μ (Metric.ball 0 (1 / 4))).toReal ≤ (μ (Metric.ball 0 2)).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.toReal_mono hlt.ne (hsum_le N)
  linarith [(div_lt_iff₀ hc_pos).1 hN]

end NonCompactUniform

/-! ### Section 3: Radon–Nikodym Second-Level Priors & $(1-\nu)$ Information Separation -/

section SecondLevelPrior

/-- For $P \ll P_0$ probability measures, $\int (dP / dP_0) \, dP_0 = 1$. -/
theorem integral_toReal_rnDeriv_eq_one {F : Type*} [MeasurableSpace F]
    (P P₀ : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] (hP : P ≪ P₀) :
    ∫ f, (P.rnDeriv P₀ f).toReal ∂P₀ = 1 := by
  rw [Measure.integral_toReal_rnDeriv hP, probReal_univ]

private lemma integrable_rpow_one_sub_of_integrable {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsFiniteMeasure P₀] {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {π : F → ℝ} (hπ : ∀ f, 0 ≤ π f) (hπ_int : Integrable π P₀) :
    Integrable (fun f ↦ π f ^ (1 - ν)) P₀ := by
  have h1ν : (1 - ν) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hν.2, sub_lt_self 1 hν.1⟩
  have hmeas : AEStronglyMeasurable (fun f ↦ π f ^ (1 - ν)) P₀ :=
    (hπ_int.aemeasurable.pow_const (1 - ν)).aestronglyMeasurable
  refine ((hπ_int.const_mul (1 - ν)).add (integrable_const ν)).mono' hmeas ?_
  filter_upwards with f
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hπ f) _)]
  have hy := rpow_mul_rpow_le_linear_comb h1ν (hπ f) zero_le_one
  simp only [Real.one_rpow, mul_one, sub_sub_cancel] at hy
  exact hy

/-- Equivalence between $(1-\nu)$ field-action entropy and
$-(1 - \nu) D^{(1-\nu)}(\pi \Vert 1; P_0)$ for $\nu \in (0, 1)$ and nonnegative $\pi$ with
$\int \pi \, dP_0 = 1$. -/
theorem integral_rpow_one_sub_sub_div_eq_neg_deltaDiv {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsProbabilityMeasure P₀] {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {π : F → ℝ} (hπ : ∀ f, 0 ≤ π f) (hπ_one : ∫ f, π f ∂P₀ = 1) :
    ∫ f, (π f ^ (1 - ν) - π f) / ν ∂P₀ =
      -(1 - ν) * deltaDivDensity (1 - ν) π (fun _ ↦ 1) P₀ := by
  have hπ_int : Integrable π P₀ := by
    by_contra hnot; rw [integral_undef hnot] at hπ_one; exact one_ne_zero hπ_one.symm
  have hpow_int := integrable_rpow_one_sub_of_integrable hν hπ hπ_int
  have hlhs : ∫ f, (π f ^ (1 - ν) - π f) / ν ∂P₀ = ((∫ f, π f ^ (1 - ν) ∂P₀) - 1) / ν := by
    rw [integral_div, integral_sub hpow_int hπ_int, hπ_one]
  have hrhs_val : ∫ f, ((1 - ν) * π f + (1 - (1 - ν)) * 1 -
      π f ^ (1 - ν) * 1 ^ (1 - (1 - ν))) ∂P₀ = 1 - ∫ f, π f ^ (1 - ν) ∂P₀ := by
    have hcongr : (fun f ↦ (1 - ν) * π f + (1 - (1 - ν)) * (1 : ℝ) -
        π f ^ (1 - ν) * (1 : ℝ) ^ (1 - (1 - ν))) =
        fun f ↦ (1 - ν) * π f + ν - π f ^ (1 - ν) := by
      ext f; simp only [Real.one_rpow, mul_one, sub_sub_cancel]
    have hlin : Integrable (fun f ↦ (1 - ν) * π f + ν) P₀ :=
      (hπ_int.const_mul (1 - ν)).add (integrable_const ν)
    rw [hcongr, integral_sub hlin hpow_int,
      integral_add (hπ_int.const_mul (1 - ν)) (integrable_const ν),
      integral_const_mul, hπ_one, integral_const, probReal_univ]
    ring
  rw [hlhs, deltaDivDensity_def, hrhs_val]
  field_simp [hν.1.ne', (sub_pos.2 hν.2).ne']
  ring

/-- Measure-level Radon–Nikodym specialization of
`integral_rpow_one_sub_sub_div_eq_neg_deltaDiv`. -/
theorem integral_rpow_one_sub_sub_div_rnDeriv_eq_neg_deltaDiv {F : Type*} [MeasurableSpace F]
    (P P₀ : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] (hP : P ≪ P₀)
    {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    let π : F → ℝ := fun f ↦ (P.rnDeriv P₀ f).toReal
    ∫ f, (π f ^ (1 - ν) - π f) / ν ∂P₀ = -(1 - ν) * deltaDiv (1 - ν) P P₀ := by
  dsimp only
  have h1ν : (1 - ν) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hν.2, sub_lt_self 1 hν.1⟩
  rw [integral_rpow_one_sub_sub_div_eq_neg_deltaDiv hν (fun _ ↦ ENNReal.toReal_nonneg)
    (integral_toReal_rnDeriv_eq_one P P₀ hP),
    deltaDiv_eq_deltaDivDensity h1ν hP Measure.AbsolutelyContinuous.rfl]
  congr 1; rw [deltaDivDensity_def, deltaDivDensity_def]; congr 1
  refine integral_congr_ae ?_; filter_upwards [P₀.rnDeriv_self] with f hf; simp [hf]

/-- Data-processing monotonicity of $\delta$-information separation under Markov kernels. -/
theorem deltaDiv_markov_data_processing {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    deltaDiv δ (⇑κ ∘ₘ P) (⇑κ ∘ₘ Q) ≤ deltaDiv δ P Q :=
  PaperLib.InformationTheory.deltaDiv_comp_right_le hδ P Q κ

/-- Invariance of $\delta$-information separation under mutually Markov-sufficient kernels. -/
theorem deltaDiv_markov_sufficiency {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {P' Q' : Measure Ω'}
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] {κ₁ : Kernel Ω Ω'}
    [IsMarkovKernel κ₁] {κ₂ : Kernel Ω' Ω} [IsMarkovKernel κ₂]
    (hP₁ : ⇑κ₁ ∘ₘ P = P') (hQ₁ : ⇑κ₁ ∘ₘ Q = Q')
    (hP₂ : ⇑κ₂ ∘ₘ P' = P) (hQ₂ : ⇑κ₂ ∘ₘ Q' = Q) :
    deltaDiv δ P' Q' = deltaDiv δ P Q :=
  PaperLib.InformationTheory.deltaDiv_eq_of_mutual_kernel hδ hP₁ hQ₁ hP₂ hQ₂

end SecondLevelPrior

/-! ### Section 3: Non-Parametric Field Action, Euler–Lagrange & Variational Optimality -/

section FieldActionOptimality

/-- Additive decomposition of `fieldAction` on a finite measure space. -/
theorem fieldAction_eq_sub_sub {F : Type*} [MeasurableSpace F] {P₀ : Measure F}
    [IsFiniteMeasure P₀] {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (αtilde lam : ℝ)
    {Iδ π : F → ℝ} (hπ : ∀ f, 0 ≤ π f) (hπ_int : Integrable π P₀)
    (hIδ_int : Integrable (fun f ↦ π f ^ (1 - ν) * Iδ f) P₀) :
    fieldAction ν αtilde lam Iδ π P₀ =
      (∫ f, (π f ^ (1 - ν) - π f) / ν ∂P₀) -
        αtilde * (∫ f, π f ^ (1 - ν) * Iδ f ∂P₀) - lam * (∫ f, π f ∂P₀) := by
  have hpow_int := integrable_rpow_one_sub_of_integrable hν hπ hπ_int
  have h1 : Integrable (fun f ↦ (π f ^ (1 - ν) - π f) / ν) P₀ :=
    (hpow_int.sub hπ_int).div_const ν
  have h2 : Integrable (fun f ↦ αtilde * π f ^ (1 - ν) * Iδ f) P₀ := by
    simpa [mul_assoc] using hIδ_int.const_mul αtilde
  have h12 : Integrable
      (fun f ↦ (π f ^ (1 - ν) - π f) / ν - αtilde * π f ^ (1 - ν) * Iδ f) P₀ := h1.sub h2
  rw [fieldAction_def, integral_sub h12 (hπ_int.const_mul lam), integral_sub h1 h2,
    integral_const_mul]
  congr 1; simp_rw [mul_assoc]; rw [integral_const_mul]

/-- Normalized decomposition of `fieldAction` in terms of `deltaDivDensity`. -/
theorem fieldAction_eq_neg_deltaDiv {F : Type*} [MeasurableSpace F] {P₀ : Measure F}
    [IsProbabilityMeasure P₀] {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (αtilde lam : ℝ)
    {Iδ π : F → ℝ} (hπ : ∀ f, 0 ≤ π f) (hπ_one : ∫ f, π f ∂P₀ = 1)
    (hIδ_int : Integrable (fun f ↦ π f ^ (1 - ν) * Iδ f) P₀) :
    fieldAction ν αtilde lam Iδ π P₀ =
      -(1 - ν) * deltaDivDensity (1 - ν) π (fun _ ↦ 1) P₀ -
        αtilde * (∫ f, π f ^ (1 - ν) * Iδ f ∂P₀) - lam := by
  have hπ_int : Integrable π P₀ := by
    by_contra hnot; rw [integral_undef hnot] at hπ_one; exact one_ne_zero hπ_one.symm
  rw [fieldAction_eq_sub_sub hν αtilde lam hπ hπ_int hIδ_int,
    integral_rpow_one_sub_sub_div_eq_neg_deltaDiv hν hπ hπ_one, hπ_one, mul_one]

/-- Pointwise first variation of the field-action integrand with respect to $p > 0$. -/
theorem hasDerivAt_fieldLagrangian (ν αtilde lam d : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ (x ^ (1 - ν) - x) / ν - αtilde * x ^ (1 - ν) * d - lam * x)
      (((1 - ν) / ν) * p ^ (-ν) - 1 / ν - αtilde * (1 - ν) * p ^ (-ν) * d - lam) p := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - ν)) ((1 - ν) * p ^ (-ν)) p := by
    have h := Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p := 1 - ν)
    rwa [show (1 - ν) - 1 = -ν by ring] at h
  have hid := hasDerivAt_id p
  have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ (1 - ν) - x) / ν) (((1 - ν) * p ^ (-ν) - 1) / ν) p :=
    (hpow.sub hid).div_const ν
  have h2 : HasDerivAt (fun x : ℝ ↦ αtilde * x ^ (1 - ν) * d)
      (αtilde * ((1 - ν) * p ^ (-ν)) * d) p := (hpow.const_mul αtilde).mul_const d
  have h3 : HasDerivAt (fun x : ℝ ↦ lam * x) (lam * 1) p := hid.const_mul lam
  convert (h1.sub h2).sub h3 using 1; ring

/-- Algebraic inversion of the Euler–Lagrange stationarity equation on the positive locus. -/
theorem fieldEulerLagrange_eq_zero_iff {ν α lam d p : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 0 < p) (hlam : 0 < 1 + ν * lam) (hd : 0 < 1 - ν * α * d) :
    let Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
    ((1 - ν) / ν) * p ^ (-ν) - 1 / ν - α * (1 - ν) * p ^ (-ν) * d - lam = 0 ↔
      p = Z⁻¹ * (1 - ν * α * d) ^ (1 / ν) := by
  dsimp only
  have hν₀ := hν.1; have h1ν := sub_pos.2 hν.2
  set Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
  have hZ_pos : 0 < Z := Real.rpow_pos_of_pos (div_pos hlam h1ν) _
  set rhs : ℝ := Z⁻¹ * (1 - ν * α * d) ^ (1 / ν)
  have hrhs_pos : 0 < rhs := mul_pos (inv_pos.2 hZ_pos) (Real.rpow_pos_of_pos hd _)
  have hrhs_pow : rhs ^ (-ν) = (1 + ν * lam) / ((1 - ν) * (1 - ν * α * d)) := by
    dsimp [rhs, Z]
    rw [Real.mul_rpow (inv_nonneg.2 hZ_pos.le) (Real.rpow_nonneg hd.le _),
      Real.inv_rpow hZ_pos.le, Real.rpow_neg hZ_pos.le, inv_inv,
      ← Real.rpow_mul (div_pos hlam h1ν).le, ← Real.rpow_mul hd.le,
      show (1 / ν) * ν = (1 : ℝ) by field_simp [hν₀.ne'],
      show (1 / ν) * (-ν) = (-1 : ℝ) by field_simp [hν₀.ne'],
      Real.rpow_one, Real.rpow_neg_one]
    field_simp [h1ν.ne', hd.ne']
  have hrew : ((1 - ν) / ν) * p ^ (-ν) - 1 / ν - α * (1 - ν) * p ^ (-ν) * d - lam =
      (((1 - ν) * (1 - ν * α * d)) * (p ^ (-ν) - rhs ^ (-ν))) / ν := by
    rw [hrhs_pow]; field_simp [hν₀.ne', h1ν.ne', hd.ne']; ring
  rw [hrew, div_eq_zero_iff, or_iff_left hν₀.ne', mul_eq_zero,
    or_iff_right (mul_ne_zero h1ν.ne' hd.ne'), sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hpow := congrArg (fun x : ℝ ↦ x ^ (-1 / ν)) h
  rwa [← Real.rpow_mul hp.le, ← Real.rpow_mul hrhs_pos.le,
    show (-ν) * (-1 / ν) = (1 : ℝ) by field_simp [hν₀.ne'],
    Real.rpow_one, Real.rpow_one] at hpow

/-- Nonnegativity of `dropletDensity` whenever $Z \ge 0$. -/
theorem dropletDensity_nonneg {F : Type*} (ν α : ℝ) {Z : ℝ} (hZ : 0 ≤ Z)
    (Iδ : F → ℝ) (f : F) :
    0 ≤ dropletDensity ν α Z Iδ f := by
  rw [dropletDensity_def]
  exact mul_nonneg (inv_nonneg.2 hZ) (Real.rpow_nonneg (le_max_left _ _) _)

private lemma dropletVal_rpow_one_sub_mul {ν Z u : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hZ : 0 < Z) (hu : 0 < u) :
    (Z⁻¹ * u ^ (1 / ν)) ^ (1 - ν) * u = Z ^ ν * (Z⁻¹ * u ^ (1 / ν)) := by
  rw [Real.mul_rpow (inv_nonneg.2 hZ.le) (Real.rpow_nonneg hu.le _),
    ← Real.rpow_mul hu.le, Real.inv_rpow hZ.le, ← Real.rpow_neg hZ.le,
    show -(1 - ν) = ν + (-1 : ℝ) by ring, Real.rpow_add hZ, Real.rpow_neg_one]
  calc Z ^ ν * Z⁻¹ * u ^ ((1 / ν) * (1 - ν)) * u
      = Z ^ ν * Z⁻¹ * (u ^ ((1 / ν) * (1 - ν)) * u ^ (1 : ℝ)) := by
          nth_rw 2 [← Real.rpow_one u]; ring
    _ = Z ^ ν * Z⁻¹ * u ^ ((1 / ν) * (1 - ν) + 1) := by rw [← Real.rpow_add hu]
    _ = Z ^ ν * (Z⁻¹ * u ^ (1 / ν)) := by
          rw [show (1 / ν) * (1 - ν) + 1 = 1 / ν by field_simp [hν.1.ne']; ring]; ring

private lemma fieldLagrangian_droplet_identity {ν α lam d : ℝ}
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (hlam : -1 / ν < lam) :
    let Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
    let p_star : ℝ := Z⁻¹ * (max 0 (1 - ν * α * d)) ^ (1 / ν)
    (p_star ^ (1 - ν) - p_star) / ν - α * p_star ^ (1 - ν) * d - lam * p_star =
      ((1 + ν * lam) / (1 - ν)) * p_star := by
  dsimp only
  have hν₀ := hν.1; have h1ν := sub_pos.2 hν.2
  have hlam' : 0 < 1 + ν * lam := by
    have hmul := mul_lt_mul_of_pos_left hlam hν₀
    rw [show ν * (-1 / ν) = -1 by field_simp [hν₀.ne']] at hmul; linarith
  set Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
  have hZ_pos : 0 < Z := Real.rpow_pos_of_pos (div_pos hlam' h1ν) _
  set p_star : ℝ := Z⁻¹ * (max 0 (1 - ν * α * d)) ^ (1 / ν)
  rcases le_or_gt (1 - ν * α * d) 0 with hd | hd
  · have hp0 : p_star = 0 := by
      rw [show p_star = Z⁻¹ * (max 0 (1 - ν * α * d)) ^ (1 / ν) from rfl,
        max_eq_left hd, Real.zero_rpow (one_div_ne_zero hν₀.ne'), mul_zero]
    simp [hp0, Real.zero_rpow h1ν.ne']
  · have hp_pos : 0 < p_star := by
      dsimp [p_star]; rw [max_eq_right hd.le]
      exact mul_pos (inv_pos.2 hZ_pos) (Real.rpow_pos_of_pos hd _)
    have hp_pow : p_star ^ (-ν) = (1 + ν * lam) / ((1 - ν) * (1 - ν * α * d)) := by
      dsimp [p_star, Z]
      rw [max_eq_right hd.le, Real.mul_rpow (inv_nonneg.2 hZ_pos.le) (Real.rpow_nonneg hd.le _),
        Real.inv_rpow hZ_pos.le, Real.rpow_neg hZ_pos.le, inv_inv,
        ← Real.rpow_mul (div_pos hlam' h1ν).le, ← Real.rpow_mul hd.le,
        show (1 / ν) * ν = (1 : ℝ) by field_simp [hν₀.ne'],
        show (1 / ν) * (-ν) = (-1 : ℝ) by field_simp [hν₀.ne'],
        Real.rpow_one, Real.rpow_neg_one]
      field_simp [h1ν.ne', hd.ne']
    have hsplit : p_star ^ (1 - ν) = p_star ^ (-ν) * p_star := by
      rw [show (1 - ν : ℝ) = -ν + 1 by ring, Real.rpow_add hp_pos, Real.rpow_one]
    rw [hsplit, hp_pow]; field_simp [hν₀.ne', h1ν.ne', hd.ne']; ring

private lemma fieldLagrangian_le_droplet {ν α lam d p : ℝ}
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (hlam : -1 / ν < lam) (hp : 0 ≤ p) :
    let Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
    let p_star : ℝ := Z⁻¹ * (max 0 (1 - ν * α * d)) ^ (1 / ν)
    let L : ℝ → ℝ := fun x ↦ (x ^ (1 - ν) - x) / ν - α * x ^ (1 - ν) * d - lam * x
    L p ≤ L p_star ∧ (L p = L p_star ↔ p = p_star) := by
  dsimp only
  have hν₀ := hν.1; have h1ν := sub_pos.2 hν.2
  have hlam' : 0 < 1 + ν * lam := by
    have hmul := mul_lt_mul_of_pos_left hlam hν₀
    rw [show ν * (-1 / ν) = -1 by field_simp [hν₀.ne']] at hmul; linarith
  set Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
  have hZ_pos : 0 < Z := Real.rpow_pos_of_pos (div_pos hlam' h1ν) _
  set p_star : ℝ := Z⁻¹ * (max 0 (1 - ν * α * d)) ^ (1 / ν)
  set L : ℝ → ℝ := fun x ↦ (x ^ (1 - ν) - x) / ν - α * x ^ (1 - ν) * d - lam * x
  have hL_rew : ∀ x : ℝ, L x = ((1 - ν * α * d) / ν) * x ^ (1 - ν) - ((1 + ν * lam) / ν) * x :=
    fun x ↦ by dsimp [L]; field_simp [hν₀.ne']; ring
  rcases le_or_gt (1 - ν * α * d) 0 with hd | hd
  · have hp0 : p_star = 0 := by
      rw [show p_star = Z⁻¹ * (max 0 (1 - ν * α * d)) ^ (1 / ν) from rfl,
        max_eq_left hd, Real.zero_rpow (one_div_ne_zero hν₀.ne'), mul_zero]
    have hLp0 : L p_star = 0 := by rw [hp0, hL_rew, Real.zero_rpow h1ν.ne']; ring
    have hA : (1 - ν * α * d) / ν ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd hν₀.le
    have hB : 0 < (1 + ν * lam) / ν := div_pos hlam' hν₀
    have hterm1 := mul_nonpos_of_nonpos_of_nonneg hA (Real.rpow_nonneg hp (1 - ν))
    have hterm2 := mul_nonneg hB.le hp
    have hle : L p ≤ L p_star := by rw [hLp0, hL_rew]; linarith
    refine ⟨hle, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
    change L p = L p_star at heq; rw [hLp0, hL_rew] at heq
    have hBp : ((1 + ν * lam) / ν) * p = 0 := by linarith
    exact hp0 ▸ (mul_eq_zero.1 hBp).resolve_left hB.ne'
  · have hp_pos : 0 < p_star := by
      dsimp [p_star]; rw [max_eq_right hd.le]
      exact mul_pos (inv_pos.2 hZ_pos) (Real.rpow_pos_of_pos hd _)
    set A : ℝ := (1 - ν * α * d) / ν; set B : ℝ := (1 + ν * lam) / ν
    have hA_pos : 0 < A := div_pos hd hν₀; have hB_pos : 0 < B := div_pos hlam' hν₀
    have hp_nu : p_star ^ ν = ((1 - ν) * A) / B := by
      dsimp [p_star, Z, A, B]
      rw [max_eq_right hd.le, Real.mul_rpow (inv_nonneg.2 hZ_pos.le) (Real.rpow_nonneg hd.le _),
        Real.inv_rpow hZ_pos.le, ← Real.rpow_mul (div_pos hlam' h1ν).le,
        ← Real.rpow_mul hd.le, show (1 / ν) * ν = (1 : ℝ) by field_simp [hν₀.ne'],
        Real.rpow_one, Real.rpow_one]
      field_simp [h1ν.ne', hlam'.ne']
    have hp_split : p_star = p_star ^ (1 - ν) * p_star ^ ν := by
      rw [← Real.rpow_add hp_pos, sub_add_cancel, Real.rpow_one]
    have hweight_pos : 0 < A * p_star ^ (1 - ν) :=
      mul_pos hA_pos (Real.rpow_pos_of_pos hp_pos _)
    have hB_eq : B * p_star = (1 - ν) * A * p_star ^ (1 - ν) := by
      calc B * p_star = B * (p_star ^ (1 - ν) * p_star ^ ν) := by rw [← hp_split]
        _ = (B * p_star ^ ν) * p_star ^ (1 - ν) := by ring
        _ = (1 - ν) * A * p_star ^ (1 - ν) := by rw [hp_nu]; field_simp [hB_pos.ne']
    have hid1 : ((1 - ν) * (p / p_star) + ν * 1) * (A * p_star ^ (1 - ν)) =
        B * p + (L p_star - L p) + L p := by
      rw [hL_rew p_star]
      have h1 : ((1 - ν) * (p / p_star)) * (A * p_star ^ (1 - ν)) = B * p := by
        calc ((1 - ν) * (p / p_star)) * (A * p_star ^ (1 - ν))
            = ((1 - ν) * A * p_star ^ (1 - ν)) * (p / p_star) := by ring
          _ = (B * p_star) * (p / p_star) := by rw [hB_eq]
          _ = B * p := by field_simp [hp_pos.ne']
      have h2 : (ν * 1) * (A * p_star ^ (1 - ν)) = A * p_star ^ (1 - ν) - B * p_star := by
        rw [hB_eq]; ring
      linear_combination h1 + h2
    have hid2 : ((p / p_star) ^ (1 - ν) * (1 : ℝ) ^ ν) * (A * p_star ^ (1 - ν)) =
        A * p ^ (1 - ν) := by
      rw [Real.one_rpow, mul_one, Real.div_rpow hp hp_pos.le]
      field_simp [(Real.rpow_pos_of_pos hp_pos _).ne']
    have ham := Real.geom_mean_le_arith_mean2_weighted h1ν.le hν₀.le
      (div_nonneg hp hp_pos.le) zero_le_one (sub_add_cancel 1 ν)
    have hmul_am := mul_le_mul_of_nonneg_right ham hweight_pos.le
    rw [hid2, hid1] at hmul_am
    have hle : L p ≤ L p_star := by rw [hL_rew p]; linarith
    refine ⟨hle, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
    change L p = L p_star at heq
    have ham_eq : (p / p_star) ^ (1 - ν) * (1 : ℝ) ^ ν = (1 - ν) * (p / p_star) + ν * 1 := by
      apply mul_right_cancel₀ hweight_pos.ne'
      rw [hid2, hid1, heq, sub_self, add_zero, ← heq, hL_rew p]; ring
    have hdiv_eq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h1ν hν₀
      (div_nonneg hp hp_pos.le) zero_le_one (sub_add_cancel 1 ν)).1 ham_eq
    exact (div_eq_one_iff_eq hp_pos.ne').1 hdiv_eq

private lemma integrable_dropletDensity_of_nonneg {F : Type*} [MeasurableSpace F]
    (P₀ : Measure F) [IsFiniteMeasure P₀] {ν α Z : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hZ : 0 < Z) {Iδ : F → ℝ}
    (hIδ_nn : ∀ f, 0 ≤ Iδ f) (hIδ_meas : Measurable Iδ) :
    Integrable (dropletDensity ν α Z Iδ) P₀ := by
  have hfn : dropletDensity ν α Z Iδ = fun f ↦ Z⁻¹ * (max 0 (1 - ν * α * Iδ f)) ^ (1 / ν) :=
    funext (dropletDensity_def ν α Z Iδ)
  have hmeas : AEStronglyMeasurable (dropletDensity ν α Z Iδ) P₀ := by
    rw [hfn]; exact Measurable.aestronglyMeasurable (by fun_prop)
  refine Integrable.of_bound hmeas Z⁻¹ (ae_of_all P₀ fun f ↦ ?_)
  rw [Real.norm_of_nonneg (dropletDensity_nonneg ν α hZ.le Iδ f), dropletDensity_def]
  have hle1 : max 0 (1 - ν * α * Iδ f) ≤ 1 :=
    max_le zero_le_one (by have := mul_nonneg (mul_nonneg hν.1.le hα) (hIδ_nn f); linarith)
  exact mul_le_of_le_one_right (inv_nonneg.2 hZ.le)
    (Real.rpow_le_one (le_max_left _ _) hle1 (one_div_nonneg.2 hν.1.le))

private lemma integrable_fieldLagrangian_droplet_of_nonneg {F : Type*} [MeasurableSpace F]
    (P₀ : Measure F) [IsFiniteMeasure P₀] {ν α lam : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hlam : -1 / ν < lam) {Iδ : F → ℝ}
    (hIδ_nn : ∀ f, 0 ≤ Iδ f) (hIδ_meas : Measurable Iδ) :
    let Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
    let π_star : F → ℝ := dropletDensity ν α Z Iδ
    Integrable (fun f ↦
      (π_star f ^ (1 - ν) - π_star f) / ν - α * π_star f ^ (1 - ν) * Iδ f - lam * π_star f) P₀ := by
  dsimp only
  have hlam' : 0 < 1 + ν * lam := by
    have hmul := mul_lt_mul_of_pos_left hlam hν.1
    rw [show ν * (-1 / ν) = -1 by field_simp [hν.1.ne']] at hmul; linarith
  have hZ_pos : 0 < ((1 + ν * lam) / (1 - ν)) ^ (1 / ν) :=
    Real.rpow_pos_of_pos (div_pos hlam' (sub_pos.2 hν.2)) _
  have hdrop := integrable_dropletDensity_of_nonneg P₀ hν hα hZ_pos hIδ_nn hIδ_meas
  have hcongr : (fun f ↦ (dropletDensity ν α (((1 + ν * lam) / (1 - ν)) ^ (1 / ν)) Iδ f ^ (1 - ν) -
      dropletDensity ν α (((1 + ν * lam) / (1 - ν)) ^ (1 / ν)) Iδ f) / ν -
      α * dropletDensity ν α (((1 + ν * lam) / (1 - ν)) ^ (1 / ν)) Iδ f ^ (1 - ν) * Iδ f -
      lam * dropletDensity ν α (((1 + ν * lam) / (1 - ν)) ^ (1 / ν)) Iδ f) =
      fun f ↦ ((1 + ν * lam) / (1 - ν)) *
        dropletDensity ν α (((1 + ν * lam) / (1 - ν)) ^ (1 / ν)) Iδ f := by
    ext f; rw [dropletDensity_def]; exact fieldLagrangian_droplet_identity hν hlam
  rw [hcongr]; exact hdrop.const_mul ((1 + ν * lam) / (1 - ν))

private lemma integrable_fieldLagrangian_of_parts {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsFiniteMeasure P₀] {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (α lam : ℝ)
    {Iδ π : F → ℝ} (hπ_nn : ∀ f, 0 ≤ π f) (hπ_int : Integrable π P₀)
    (hIδ_int : Integrable (fun f ↦ π f ^ (1 - ν) * Iδ f) P₀) :
    Integrable
      (fun f ↦ (π f ^ (1 - ν) - π f) / ν - α * π f ^ (1 - ν) * Iδ f - lam * π f) P₀ := by
  have hpow_int := integrable_rpow_one_sub_of_integrable hν hπ_nn hπ_int
  have h2 : Integrable (fun f ↦ α * π f ^ (1 - ν) * Iδ f) P₀ := by
    simpa [mul_assoc] using hIδ_int.const_mul α
  exact (((hpow_int.sub hπ_int).div_const ν).sub h2).sub (hπ_int.const_mul lam)

/-- **Global variational maximality of the bounded probability droplet**. -/
theorem fieldAction_le_dropletDensity {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsProbabilityMeasure P₀] {ν α lam : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hlam : -1 / ν < lam) {Iδ π : F → ℝ}
    (hIδ_nn : ∀ f, 0 ≤ Iδ f) (hIδ_meas : Measurable Iδ)
    (hπ_nn : ∀ f, 0 ≤ π f)
    (hπ_int : Integrable
      (fun f ↦ (π f ^ (1 - ν) - π f) / ν - α * π f ^ (1 - ν) * Iδ f - lam * π f) P₀) :
    let Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
    fieldAction ν α lam Iδ π P₀ ≤ fieldAction ν α lam Iδ (dropletDensity ν α Z Iδ) P₀ := by
  dsimp only
  have hact_drop := integrable_fieldLagrangian_droplet_of_nonneg P₀ hν hα hlam hIδ_nn hIδ_meas
  rw [fieldAction_def, fieldAction_def]
  refine integral_mono hπ_int hact_drop fun f ↦ ?_
  rw [dropletDensity_def]
  exact (fieldLagrangian_le_droplet (α := α) (d := Iδ f) hν hlam (hπ_nn f)).1

/-- Variant of `fieldAction_le_dropletDensity` with separate integrability hypotheses. -/
theorem fieldAction_le_dropletDensity_of_integrable {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsProbabilityMeasure P₀] {ν α lam : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hlam : -1 / ν < lam) {Iδ π : F → ℝ}
    (hIδ_nn : ∀ f, 0 ≤ Iδ f) (hIδ_meas : Measurable Iδ)
    (hπ_nn : ∀ f, 0 ≤ π f) (hπ_int : Integrable π P₀)
    (hIδ_int : Integrable (fun f ↦ π f ^ (1 - ν) * Iδ f) P₀) :
    let Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
    fieldAction ν α lam Iδ π P₀ ≤ fieldAction ν α lam Iδ (dropletDensity ν α Z Iδ) P₀ :=
  fieldAction_le_dropletDensity hν hα hlam hIδ_nn hIδ_meas hπ_nn
    (integrable_fieldLagrangian_of_parts hν α lam hπ_nn hπ_int hIδ_int)

/-- **Almost-everywhere uniqueness of the bounded probability droplet**. -/
theorem fieldAction_eq_dropletDensity_iff {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsProbabilityMeasure P₀] {ν α lam : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hlam : -1 / ν < lam) {Iδ π : F → ℝ}
    (hIδ_nn : ∀ f, 0 ≤ Iδ f) (hIδ_meas : Measurable Iδ)
    (hπ_nn : ∀ f, 0 ≤ π f)
    (hπ_int : Integrable
      (fun f ↦ (π f ^ (1 - ν) - π f) / ν - α * π f ^ (1 - ν) * Iδ f - lam * π f) P₀) :
    let Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
    fieldAction ν α lam Iδ π P₀ = fieldAction ν α lam Iδ (dropletDensity ν α Z Iδ) P₀ ↔
      π =ᵐ[P₀] dropletDensity ν α Z Iδ := by
  dsimp only
  set Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
  set π_star : F → ℝ := dropletDensity ν α Z Iδ
  refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · have hact_drop := integrable_fieldLagrangian_droplet_of_nonneg P₀ hν hα hlam hIδ_nn hIδ_meas
    set g_star : F → ℝ := fun f ↦
      (π_star f ^ (1 - ν) - π_star f) / ν - α * π_star f ^ (1 - ν) * Iδ f - lam * π_star f
    set g : F → ℝ := fun f ↦
      (π f ^ (1 - ν) - π f) / ν - α * π f ^ (1 - ν) * Iδ f - lam * π f
    have hdiff_nn : ∀ᵐ f ∂P₀, 0 ≤ g_star f - g f := ae_of_all P₀ fun f ↦ by
      have hle := (fieldLagrangian_le_droplet (α := α) (d := Iδ f) hν hlam (hπ_nn f)).1
      rw [← dropletDensity_def] at hle; exact sub_nonneg.2 hle
    have hdiff_zero : ∫ f, (g_star f - g f) ∂P₀ = 0 := by
      rw [integral_sub hact_drop hπ_int, ← fieldAction_def, ← fieldAction_def, heq, sub_self]
    have hae_zero :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hact_drop.sub hπ_int)).1 hdiff_zero
    filter_upwards [hae_zero] with f hf
    have hfg : g f = g_star f := (sub_eq_zero.1 hf).symm
    dsimp only [g, g_star, π_star] at hfg; rw [dropletDensity_def] at hfg
    have heq' := (fieldLagrangian_le_droplet (α := α) (d := Iδ f) hν hlam (hπ_nn f)).2.1 hfg
    rwa [← dropletDensity_def] at heq'
  · rw [fieldAction_def, fieldAction_def]
    refine integral_congr_ae (hae.mono fun f hf ↦ ?_); dsimp only; rw [hf]

/-- **Constrained minimum $(1-\nu)$ information separation** achieved by `dropletDensity`. -/
theorem deltaDivDensity_dropletDensity_le {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsProbabilityMeasure P₀] {ν α lam : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 ≤ α) (hlam : -1 / ν < lam) {Iδ π : F → ℝ}
    (hIδ_nn : ∀ f, 0 ≤ Iδ f) (hIδ_meas : Measurable Iδ)
    (hstar_one : ∫ f, dropletDensity ν α (((1 + ν * lam) / (1 - ν)) ^ (1 / ν)) Iδ f ∂P₀ = 1)
    (hπ_nn : ∀ f, 0 ≤ π f) (hπ_one : ∫ f, π f ∂P₀ = 1)
    (hIδ_int : Integrable (fun f ↦ π f ^ (1 - ν) * Iδ f) P₀)
    (hexp_le : ∫ f, π f ^ (1 - ν) * Iδ f ∂P₀ ≤
      ∫ f, dropletDensity ν α (((1 + ν * lam) / (1 - ν)) ^ (1 / ν)) Iδ f ^ (1 - ν) *
        Iδ f ∂P₀) :
    let Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
    let π_star : F → ℝ := dropletDensity ν α Z Iδ
    deltaDivDensity (1 - ν) π_star (fun _ ↦ 1) P₀ ≤
        deltaDivDensity (1 - ν) π (fun _ ↦ 1) P₀ ∧
      (0 < α →
        ∫ f, π f ^ (1 - ν) * Iδ f ∂P₀ = ∫ f, π_star f ^ (1 - ν) * Iδ f ∂P₀ →
        (deltaDivDensity (1 - ν) π_star (fun _ ↦ 1) P₀ =
          deltaDivDensity (1 - ν) π (fun _ ↦ 1) P₀ ↔ π =ᵐ[P₀] π_star)) := by
  dsimp only
  set Z : ℝ := ((1 + ν * lam) / (1 - ν)) ^ (1 / ν)
  set π_star : F → ℝ := dropletDensity ν α Z Iδ
  have h1ν : 0 < 1 - ν := sub_pos.2 hν.2
  have h1ν_mem : (1 - ν) ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1ν, sub_lt_self 1 hν.1⟩
  have hlam' : 0 < 1 + ν * lam := by
    have hmul := mul_lt_mul_of_pos_left hlam hν.1
    rw [show ν * (-1 / ν) = -1 by field_simp [hν.1.ne']] at hmul; linarith
  have hZ_pos : 0 < Z := Real.rpow_pos_of_pos (div_pos hlam' h1ν) _
  have hstar_nn := dropletDensity_nonneg ν α hZ_pos.le Iδ
  have hπ_int : Integrable π P₀ := by
    by_contra hnot; rw [integral_undef hnot] at hπ_one; exact one_ne_zero hπ_one.symm
  have hstar_int := integrable_dropletDensity_of_nonneg P₀ hν hα hZ_pos hIδ_nn hIδ_meas
  have hact_le := fieldAction_le_dropletDensity_of_integrable hν hα hlam hIδ_nn hIδ_meas
    hπ_nn hπ_int hIδ_int
  have hact_π := fieldAction_eq_neg_deltaDiv hν α lam hπ_nn hπ_one hIδ_int
  have hstar_Iδ_of_pos : 0 < α → Integrable (fun f ↦ π_star f ^ (1 - ν) * Iδ f) P₀ :=
    fun hα_pos ↦ by
    have hpow_int := integrable_rpow_one_sub_of_integrable hν hstar_nn hstar_int
    have hna : 0 < ν * α := mul_pos hν.1 hα_pos
    have hrew : (fun f ↦ π_star f ^ (1 - ν) * Iδ f) =
        fun f ↦ (ν * α)⁻¹ * π_star f ^ (1 - ν) - (Z ^ ν / (ν * α)) * π_star f := by
      ext f
      rcases le_or_gt (1 - ν * α * Iδ f) 0 with hd | hd
      · have hp0 : π_star f = 0 := by
          rw [show π_star f = dropletDensity ν α Z Iδ f from rfl, dropletDensity_def,
            max_eq_left hd, Real.zero_rpow (one_div_ne_zero hν.1.ne'), mul_zero]
        simp [hp0, Real.zero_rpow h1ν.ne']
      · set u : ℝ := 1 - ν * α * Iδ f
        have hp_eq : π_star f = Z⁻¹ * u ^ (1 / ν) := by
          rw [show π_star f = dropletDensity ν α Z Iδ f from rfl, dropletDensity_def,
            max_eq_right hd.le]
        have hp_pow_u : π_star f ^ (1 - ν) * u = Z ^ ν * π_star f := by
          rw [hp_eq]; exact dropletVal_rpow_one_sub_mul hν hZ_pos hd
        have hsep : Iδ f = (1 - u) / (ν * α) := by
          dsimp [u]; field_simp [hν.1.ne', hα_pos.ne']; ring
        rw [hsep]
        calc π_star f ^ (1 - ν) * ((1 - u) / (ν * α))
            = (ν * α)⁻¹ * (π_star f ^ (1 - ν) - π_star f ^ (1 - ν) * u) := by field_simp [hna.ne']
          _ = (ν * α)⁻¹ * (π_star f ^ (1 - ν) - Z ^ ν * π_star f) := by rw [hp_pow_u]
          _ = (ν * α)⁻¹ * π_star f ^ (1 - ν) - (Z ^ ν / (ν * α)) * π_star f := by
                field_simp [hna.ne']
    rw [hrew]; exact (hpow_int.const_mul (ν * α)⁻¹).sub (hstar_int.const_mul (Z ^ ν / (ν * α)))
  have hle : deltaDivDensity (1 - ν) π_star (fun _ ↦ 1) P₀ ≤
      deltaDivDensity (1 - ν) π (fun _ ↦ 1) P₀ := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hstar_eq_one : π_star = fun _ ↦ 1 := by
        have hconst : π_star = fun _ ↦ Z⁻¹ := by
          ext f; simp [π_star, dropletDensity_def, Real.one_rpow]
        have hZ1 : Z⁻¹ = 1 := by
          rw [hconst, integral_const, probReal_univ, one_smul] at hstar_one; exact hstar_one
        rw [hconst, hZ1]
      rw [hstar_eq_one, deltaDivDensity_self (1 - ν) (ae_of_all P₀ fun _ ↦ zero_le_one)]
      exact deltaDivDensity_nonneg h1ν_mem (ae_of_all P₀ hπ_nn) (ae_of_all P₀ fun _ ↦ zero_le_one)
    · have hact_star := fieldAction_eq_neg_deltaDiv hν α lam hstar_nn hstar_one
        (hstar_Iδ_of_pos hα_pos)
      have hmul_exp := mul_le_mul_of_nonneg_left hexp_le hα
      nlinarith
  refine ⟨hle, fun hα_pos hexp_eq ↦ ⟨fun hdiv_eq ↦ ?_, fun hae ↦ ?_⟩⟩
  · have hcomb_int := integrable_fieldLagrangian_of_parts hν α lam hπ_nn hπ_int hIδ_int
    have hact_eq : fieldAction ν α lam Iδ π P₀ = fieldAction ν α lam Iδ π_star P₀ := by
      rw [hact_π, fieldAction_eq_neg_deltaDiv hν α lam hstar_nn hstar_one (hstar_Iδ_of_pos hα_pos),
        hdiv_eq, hexp_eq]
    exact (fieldAction_eq_dropletDensity_iff hν hα hlam hIδ_nn hIδ_meas hπ_nn hcomb_int).1 hact_eq
  · rw [deltaDivDensity_def, deltaDivDensity_def]; congr 1
    refine integral_congr_ae (hae.mono fun f hf ↦ ?_); dsimp only; rw [hf]

/-- Tail collapse of `dropletDensity` whenever $1 - \nu \alpha I_\delta(f) \le 0$. -/
theorem dropletDensity_eq_zero_of_nonpos {F : Type*} {ν : ℝ} (hν : 0 < ν) (α Z : ℝ)
    (Iδ : F → ℝ) {f : F} (hf : 1 - ν * α * Iδ f ≤ 0) :
    dropletDensity ν α Z Iδ f = 0 := by
  rw [dropletDensity_def, max_eq_left hf, Real.zero_rpow (one_div_ne_zero hν.ne'), mul_zero]

/-- Tail collapse outside the energetic threshold $I_\delta(f) \ge 1 / (\nu \alpha)$. -/
theorem dropletDensity_eq_zero_of_le {F : Type*} {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (Z : ℝ) (Iδ : F → ℝ) {f : F} (hf : 1 / (ν * α) ≤ Iδ f) :
    dropletDensity ν α Z Iδ f = 0 := by
  have hna : 0 < ν * α := mul_pos hν hα
  have hle : 1 - ν * α * Iδ f ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hf hna.le
    rw [mul_one_div_cancel hna.ne'] at hmul; linarith
  exact dropletDensity_eq_zero_of_nonpos hν α Z Iδ hle

/-- Strict positivity of `dropletDensity` inside the droplet $I_\delta(f) < 1 / (\nu \alpha)$. -/
theorem dropletDensity_pos_of_lt {F : Type*} {ν α Z : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hZ : 0 < Z) (Iδ : F → ℝ) {f : F}
    (hf : Iδ f < 1 / (ν * α)) :
    0 < dropletDensity ν α Z Iδ f := by
  have hna : 0 < ν * α := mul_pos hν hα
  have hpos : 0 < 1 - ν * α * Iδ f := by
    have hmul := mul_lt_mul_of_pos_left hf hna
    rw [mul_one_div_cancel hna.ne'] at hmul; linarith
  rw [dropletDensity_def, max_eq_right hpos.le]
  exact mul_pos (inv_pos.2 hZ) (Real.rpow_pos_of_pos hpos _)

/-- Strict antitonicity of `dropletDensity` in $I_\delta$ inside the active droplet. -/
theorem dropletDensity_antitone_in_sep {F : Type*} {ν α Z : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hZ : 0 < Z) (Iδ : F → ℝ) {f₁ f₂ : F}
    (hf₁ : Iδ f₁ < 1 / (ν * α)) (hlt : Iδ f₁ < Iδ f₂) :
    dropletDensity ν α Z Iδ f₂ < dropletDensity ν α Z Iδ f₁ := by
  rcases le_or_gt (1 / (ν * α)) (Iδ f₂) with hf₂ | hf₂
  · rw [dropletDensity_eq_zero_of_le hν hα Z Iδ hf₂]
    exact dropletDensity_pos_of_lt hν hα hZ Iδ hf₁
  · have hna : 0 < ν * α := mul_pos hν hα
    have hpos₂ : 0 < 1 - ν * α * Iδ f₂ := by
      have hmul := mul_lt_mul_of_pos_left hf₂ hna
      rw [mul_one_div_cancel hna.ne'] at hmul; linarith
    have hlt' : 1 - ν * α * Iδ f₂ < 1 - ν * α * Iδ f₁ := by nlinarith
    rw [dropletDensity_def, dropletDensity_def, max_eq_right hpos₂.le,
      max_eq_right (hpos₂.trans hlt').le]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hpos₂.le hlt' (one_div_pos.2 hν))
      (inv_pos.2 hZ)

/-- Partition function normalization $Z \in (0, 1]$ for `dropletDensity`. -/
theorem exists_partition_normalized_droplet {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsProbabilityMeasure P₀] {ν α : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) {Iδ : F → ℝ} (hIδ_meas : Measurable Iδ) (hIδ_nn : ∀ f, 0 ≤ Iδ f)
    (hpos : 0 < P₀ {f | Iδ f < 1 / (ν * α)}) :
    let Z : ℝ := ∫ f, (max 0 (1 - ν * α * Iδ f)) ^ (1 / ν) ∂P₀
    0 < Z ∧ Z ≤ 1 ∧ ∫ f, dropletDensity ν α Z Iδ f ∂P₀ = 1 := by
  dsimp only
  set g : F → ℝ := fun f ↦ (max 0 (1 - ν * α * Iδ f)) ^ (1 / ν)
  set Z : ℝ := ∫ f, g f ∂P₀
  have hg_nn : ∀ f, 0 ≤ g f := fun f ↦ Real.rpow_nonneg (le_max_left _ _) _
  have hg_le1 : ∀ f, g f ≤ 1 := fun f ↦ by
    have hle : max 0 (1 - ν * α * Iδ f) ≤ 1 :=
      max_le zero_le_one (by have := mul_nonneg (mul_nonneg hν.1.le hα.le) (hIδ_nn f); linarith)
    exact Real.rpow_le_one (le_max_left _ _) hle (one_div_nonneg.2 hν.1.le)
  have hg_meas : AEStronglyMeasurable g P₀ :=
    Measurable.aestronglyMeasurable (by dsimp [g]; fun_prop)
  have hg_int : Integrable g P₀ := Integrable.of_bound hg_meas 1 (ae_of_all P₀ fun f ↦ by
    rw [Real.norm_of_nonneg (hg_nn f)]; exact hg_le1 f)
  have hZ_le : Z ≤ 1 := by
    simpa [Z] using integral_mono hg_int (integrable_const (1 : ℝ)) hg_le1
  have hsub : {f | Iδ f < 1 / (ν * α)} ⊆ Function.support g := fun f hf ↦ by
    have hpos_f := dropletDensity_pos_of_lt hν.1 hα zero_lt_one Iδ hf
    rw [dropletDensity_def, inv_one, one_mul] at hpos_f; exact ne_of_gt hpos_f
  have hZ_pos : 0 < Z :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all P₀ hg_nn) hg_int).2
      (hpos.trans_le (measure_mono hsub))
  have hint_one : ∫ f, dropletDensity ν α Z Iδ f ∂P₀ = 1 := by
    have hcongr : dropletDensity ν α Z Iδ = fun f ↦ Z⁻¹ * g f :=
      funext (dropletDensity_def ν α Z Iδ)
    rw [hcongr, integral_const_mul]; exact inv_mul_cancel₀ hZ_pos.ne'
  exact ⟨hZ_pos, hZ_le, hint_one⟩

/-- Existence of normalizing Lagrange multiplier $\lambda > -1/\nu$ and $Z \in (0, 1]$
maximizing `fieldAction ν α lam Iδ · P₀`. -/
theorem exists_lagrange_normalized_droplet {F : Type*} [MeasurableSpace F]
    {P₀ : Measure F} [IsProbabilityMeasure P₀] {ν α : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) {Iδ : F → ℝ} (hIδ_meas : Measurable Iδ) (hIδ_nn : ∀ f, 0 ≤ Iδ f)
    (hpos : 0 < P₀ {f | Iδ f < 1 / (ν * α)}) :
    ∃ lam Z : ℝ, -1 / ν < lam ∧ 0 < Z ∧ Z ≤ 1 ∧
      Z = ((1 + ν * lam) / (1 - ν)) ^ (1 / ν) ∧
      ∫ f, dropletDensity ν α Z Iδ f ∂P₀ = 1 ∧
      ∀ π : F → ℝ, (∀ f, 0 ≤ π f) →
        Integrable
          (fun f ↦ (π f ^ (1 - ν) - π f) / ν - α * π f ^ (1 - ν) * Iδ f - lam * π f) P₀ →
        fieldAction ν α lam Iδ π P₀ ≤ fieldAction ν α lam Iδ (dropletDensity ν α Z Iδ) P₀ := by
  obtain ⟨hZ_pos, hZ_le, hint_one⟩ :=
    exists_partition_normalized_droplet hν hα hIδ_meas hIδ_nn hpos
  set Z : ℝ := ∫ f, (max 0 (1 - ν * α * Iδ f)) ^ (1 / ν) ∂P₀
  set lam : ℝ := ((1 - ν) * Z ^ ν - 1) / ν
  have hν₀ := hν.1; have h1ν := sub_pos.2 hν.2
  have hlam : -1 / ν < lam := by
    have hprod := mul_pos h1ν (Real.rpow_pos_of_pos hZ_pos ν)
    dsimp [lam]; exact div_lt_div_of_pos_right (by linarith) hν₀
  have hZ_eq : Z = ((1 + ν * lam) / (1 - ν)) ^ (1 / ν) := by
    have hnum : 1 + ν * lam = (1 - ν) * Z ^ ν := by dsimp [lam]; field_simp [hν₀.ne']; ring
    rw [hnum, mul_div_cancel_left₀ _ h1ν.ne', ← Real.rpow_mul hZ_pos.le,
      show ν * (1 / ν) = (1 : ℝ) by field_simp [hν₀.ne'], Real.rpow_one]
  refine ⟨lam, Z, hlam, hZ_pos, hZ_le, hZ_eq, hint_one, fun π hπ_nn hπ_int ↦ ?_⟩
  have hmax := fieldAction_le_dropletDensity hν hα.le hlam hIδ_nn hIδ_meas hπ_nn hπ_int
  dsimp only at hmax; rwa [← hZ_eq] at hmax

end FieldActionOptimality

end Papers.arxiv_2603_13613
