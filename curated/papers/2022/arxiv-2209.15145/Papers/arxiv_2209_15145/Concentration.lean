module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Jung, Georgy Noarov, Ramya
   Ramalingam, Aaron Roth, "Batch Multivalid Conformal Prediction", arXiv:2209.15145 (v1),
   https://arxiv.org/abs/2209.15145. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15145.Defs
public import TauCeti.Probability.DeFinetti.Theorem
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Moments.SubGaussian

/-!
# Exchangeability Transfer and Concentration Inequalities

This module formalizes Appendix D.1 (De Finetti transfer from i.i.d. finite-sample bounds to
infinite exchangeable sequences) and the foundational concentration inequalities of Appendix D.2
(additive Chernoff / Hoeffding bounds, multiplicative Chernoff bounds, and unconditional rational
Bernstein empirical-measure bounds) from *Batch Multivalid Conformal Prediction*
(`arXiv:2209.15145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.exchangeable_prefix_prob_le_of_iid`,
  `Papers.arxiv_2209_15145.exchangeable_prefix_prob_ge_of_iid`,
  `Papers.arxiv_2209_15145.exchangeable_prefix_compl_prob_le_of_iid`: transfer of finite-sample
  tail and high-probability bounds from i.i.d. product laws to infinite exchangeable processes via
  De Finetti's representation theorem.
* `Papers.arxiv_2209_15145.additive_chernoff_bound_two`,
  `Papers.arxiv_2209_15145.additive_chernoff_bound`,
  `Papers.arxiv_2209_15145.empirical_mean_hoeffding_bound`,
  `Papers.arxiv_2209_15145.empirical_mean_hoeffding_unit_bound`,
  `Papers.arxiv_2209_15145.empirical_mean_hoeffding_compl_le`,
  `Papers.arxiv_2209_15145.empirical_mean_hoeffding_high_prob`: additive Chernoff and rescaled
  empirical-mean Hoeffding concentration on $[a, b]$.
* `Papers.arxiv_2209_15145.multiplicative_chernoff_unconditional`,
  `Papers.arxiv_2209_15145.multiplicative_chernoff_bound`,
  `Papers.arxiv_2209_15145.empirical_measure_bernstein_compl_le`,
  `Papers.arxiv_2209_15145.empirical_measure_bernstein_bound`,
  `Papers.arxiv_2209_15145.empirical_event_mult_chernoff_compl_le`: unconditional rational
  Bernstein and $\eta \le 1$ multiplicative Chernoff bounds for sums and empirical score measures.

## Source correspondence

* Remark D.1 (`rem:exchangeability`, `main.tex`, lines 1059--1063):
  `exchangeable_prefix_prob_le_of_iid`, `exchangeable_prefix_prob_ge_of_iid`,
  `exchangeable_prefix_compl_prob_le_of_iid`.
* Theorem D.1 (`thm:add-chernoff-bound`, `main.tex`, lines 1066--1072) and equation (4)
  (`main.tex`, line 1221): `additive_chernoff_bound_two`, `additive_chernoff_bound`,
  `empirical_mean_hoeffding_bound`, `empirical_mean_hoeffding_unit_bound`,
  `empirical_mean_hoeffding_compl_le`, `empirical_mean_hoeffding_high_prob`.
* Theorem D.2 (`thm:mult-chernoff-bound`, `main.tex`, lines 1074--1080):
  `multiplicative_chernoff_bound`, `multiplicative_chernoff_unconditional`,
  `empirical_measure_bernstein_compl_le`, `empirical_measure_bernstein_bound`,
  `empirical_event_mult_chernoff_compl_le`.

## Formalization Notes

* In Theorem D.2 (`thm:mult-chernoff-bound`, `main.tex`, lines 1074--1080), the two-sided
  $\exp(-\mu \eta^2 / 3)$ multiplicative Chernoff bound requires $\eta \le 1$; counterexamples for
  $\eta > 1$ are formalized in `Papers/arxiv_2209_15145/Errata.lean` and documented in
  `README.md#formalization-notes`. In parallel, `multiplicative_chernoff_unconditional` and
  `empirical_measure_bernstein_bound` establish the unconditional two-sided rational Bernstein form
  valid for every $\eta > 0$.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Internal probability helpers -/

section InternalHelpers

private theorem measureReal_mono_any {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω} (hAB : A ⊆ B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono hAB)

private theorem measureReal_le_add_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B C : Set Ω} (h : A ⊆ B ∪ C) :
    P.real A ≤ P.real B + P.real C := by
  have hle : P A ≤ P B + P C := (measure_mono h).trans (measure_union_le B C)
  rw [Measure.real, Measure.real, Measure.real,
    ← ENNReal.toReal_add (measure_ne_top P B) (measure_ne_top P C)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P B, measure_ne_top P C⟩) hle

private theorem probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set Ω} (hG : MeasurableSet G) :
    P.real Gᶜ = 1 - P.real G := by
  have hle : P G ≤ 1 := (measure_mono (Set.subset_univ G)).trans_eq measure_univ
  rw [Measure.real, Measure.real, measure_compl hG (measure_ne_top P G), measure_univ,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]

private theorem probReal_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G A : Set Ω}
    (hG : MeasurableSet G) (hGA : G ⊆ A) {δ : ℝ} (hδ : P.real Gᶜ ≤ δ) :
    1 - δ ≤ P.real A ∧ P.real Aᶜ ≤ δ := by
  have hcompl : P.real Aᶜ ≤ P.real Gᶜ :=
    measureReal_mono_any (Set.compl_subset_compl.mpr hGA)
  have hmono : P.real G ≤ P.real A := measureReal_mono_any hGA
  have hprob : P.real Gᶜ = 1 - P.real G := probReal_compl_eq hG
  exact ⟨by linarith, hcompl.trans hδ⟩

private theorem probReal_abs_sub_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : Measurable φ) {c t δ : ℝ}
    (hδ : P.real {ω | |φ ω - c| ≤ t}ᶜ ≤ δ) :
    1 - δ ≤ P.real {ω | |φ ω - c| ≤ t} :=
  (probReal_ge_one_sub_of_compl_le
    (measurableSet_le (continuous_abs.measurable.comp (hφ.sub measurable_const)) measurable_const)
    Set.Subset.rfl hδ).1

private theorem measurable_empiricalScoreMeasure_real {𝒳 : Type*} [MeasurableSpace 𝒳]
    {n : ℕ} [NeZero n] {E : Set (𝒳 × ℝ)} (hE : MeasurableSet E) :
    Measurable fun S : Fin n → 𝒳 × ℝ ↦ (empiricalScoreMeasure S).real E := by
  have heq : (fun S : Fin n → 𝒳 × ℝ ↦ (empiricalScoreMeasure S).real E) =
      fun S ↦ ((n : ℝ))⁻¹ * ∑ k : Fin n, E.indicator (1 : 𝒳 × ℝ → ℝ) (S k) := by
    ext S
    exact empiricalScoreMeasure_apply_real S hE
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_const.indicator hE).comp (measurable_pi_apply k))

end InternalHelpers

/-! ### Exchangeability to i.i.d. reduction via De Finetti -/

section ExchangeabilityTransfer

/-- Upper-tail De Finetti transfer: for an exchangeable sequence $Z$ valued in a standard Borel
space $\alpha$, if a measurable event $E \subseteq \alpha^n$ has probability at most $\delta$ under
every i.i.d. product law $\nu^{\otimes n}$, then the length-$n$ prefix of $Z$ lands in $E$ with
probability at most $\delta$. -/
theorem exchangeable_prefix_prob_le_of_iid {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} (hZ_meas : ∀ k, AEMeasurable (Z k) P)
    (hZ_exch : TauCeti.Probability.Exchangeable P Z) {n : ℕ}
    {E : Set (Fin n → α)} (hE : MeasurableSet E) {δ : ℝ}
    (hiid : ∀ (ν : Measure α) [IsProbabilityMeasure ν],
      (Measure.pi fun _ : Fin n ↦ ν).real E ≤ δ) :
    P.real {ω | (fun k : Fin n ↦ Z k ω) ∈ E} ≤ δ := by
  obtain ⟨ν, hν⟩ :=
    ((TauCeti.Probability.exchangeable_iff_mixedIID hZ_meas).mp hZ_exch).exists_mixingRepresentative
  have hP_ne : P Set.univ ≠ 0 := by simp
  obtain ⟨ω₀, -⟩ : (Set.univ : Set Ω).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hP_ne (by rw [hemp, measure_empty])
  have hδ0 : 0 ≤ δ :=
    measureReal_nonneg.trans (hiid (ν ω₀ : Measure α))
  let sel : Fin n → ℕ := fun i ↦ (i : ℕ)
  have hlaw : P {ω | (fun k : Fin n ↦ Z k ω) ∈ E} =
      ∫⁻ ω, (ProbabilityMeasure.pi fun _ : Fin n ↦ ν ω).toMeasure E ∂P := by
    have hpre : {ω | (fun k : Fin n ↦ Z k ω) ∈ E} = (fun ω k ↦ Z (sel k) ω) ⁻¹' E := rfl
    rw [hpre, ← TauCeti.Probability.blockLaw_apply_of_measurable P Z sel
      (fun i ↦ hZ_meas (sel i)) hE, hν.blockLaw_eq_mixture sel Fin.val_injective,
      TauCeti.MeasureTheory.bind_probabilityMeasure_pi_const_apply ν
        hν.measurable_mixingRepresentative.aemeasurable hE]
  have hpt : ∀ ω : Ω,
      (ProbabilityMeasure.pi fun _ : Fin n ↦ ν ω).toMeasure E ≤ ENNReal.ofReal δ := by
    intro ω
    rw [ProbabilityMeasure.toMeasure_pi]
    have hle := hiid (ν ω : Measure α)
    rwa [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ E) hδ0] at hle
  have hlint : P {ω | (fun k : Fin n ↦ Z k ω) ∈ E} ≤ ENNReal.ofReal δ := by
    rw [hlaw]
    calc
      ∫⁻ ω, (ProbabilityMeasure.pi fun _ : Fin n ↦ ν ω).toMeasure E ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal δ ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal δ := by simp
  rw [Measure.real]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hδ0).mp hlint

/-- High-probability De Finetti transfer: for an exchangeable sequence $Z$ valued in a standard
Borel space $\alpha$, if a measurable event $E \subseteq \alpha^n$ holds with probability at least
$1 - \delta$ under every i.i.d. product law $\nu^{\otimes n}$, then the length-$n$ prefix of $Z$
lands in $E$ with probability at least $1 - \delta$. -/
theorem exchangeable_prefix_prob_ge_of_iid {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} (hZ_meas : ∀ k, AEMeasurable (Z k) P)
    (hZ_exch : TauCeti.Probability.Exchangeable P Z) {n : ℕ}
    {E : Set (Fin n → α)} (hE : MeasurableSet E) {δ : ℝ}
    (hiid : ∀ (ν : Measure α) [IsProbabilityMeasure ν],
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ ν).real E) :
    1 - δ ≤ P.real {ω | (fun k : Fin n ↦ Z k ω) ∈ E} := by
  by_cases h1d : 1 - δ ≤ 0
  · exact h1d.trans measureReal_nonneg
  · push Not at h1d
    obtain ⟨ν, hν⟩ := ((TauCeti.Probability.exchangeable_iff_mixedIID hZ_meas).mp
      hZ_exch).exists_mixingRepresentative
    let sel : Fin n → ℕ := fun i ↦ (i : ℕ)
    have hlaw : P {ω | (fun k : Fin n ↦ Z k ω) ∈ E} =
        ∫⁻ ω, (ProbabilityMeasure.pi fun _ : Fin n ↦ ν ω).toMeasure E ∂P := by
      have hpre : {ω | (fun k : Fin n ↦ Z k ω) ∈ E} = (fun ω k ↦ Z (sel k) ω) ⁻¹' E := rfl
      rw [hpre, ← TauCeti.Probability.blockLaw_apply_of_measurable P Z sel
        (fun i ↦ hZ_meas (sel i)) hE, hν.blockLaw_eq_mixture sel Fin.val_injective,
        TauCeti.MeasureTheory.bind_probabilityMeasure_pi_const_apply ν
          hν.measurable_mixingRepresentative.aemeasurable hE]
    have hpt : ∀ ω : Ω,
        ENNReal.ofReal (1 - δ) ≤ (ProbabilityMeasure.pi fun _ : Fin n ↦ ν ω).toMeasure E := by
      intro ω
      rw [ProbabilityMeasure.toMeasure_pi, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ E)]
      exact hiid (ν ω : Measure α)
    have hlint : ENNReal.ofReal (1 - δ) ≤ P {ω | (fun k : Fin n ↦ Z k ω) ∈ E} := by
      rw [hlaw]
      calc
        ENNReal.ofReal (1 - δ) = ∫⁻ _ω, ENNReal.ofReal (1 - δ) ∂P := by simp
        _ ≤ ∫⁻ ω, (ProbabilityMeasure.pi fun _ : Fin n ↦ ν ω).toMeasure E ∂P :=
          lintegral_mono hpt
    rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)]
    exact hlint

/-- Complement failure-probability corollary of `exchangeable_prefix_prob_ge_of_iid`: if $E$ holds
with probability at least $1 - \delta$ under every i.i.d. product law $\nu^{\otimes n}$, then the
length-$n$ prefix of an exchangeable process $Z$ lands in $E^c$ with probability at most
$\delta$. -/
theorem exchangeable_prefix_compl_prob_le_of_iid {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} (hZ_meas : ∀ k, AEMeasurable (Z k) P)
    (hZ_exch : TauCeti.Probability.Exchangeable P Z) {n : ℕ}
    {E : Set (Fin n → α)} (hE : MeasurableSet E) {δ : ℝ}
    (hiid : ∀ (ν : Measure α) [IsProbabilityMeasure ν],
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ ν).real E) :
    P.real {ω | (fun k : Fin n ↦ Z k ω) ∈ Eᶜ} ≤ δ := by
  refine exchangeable_prefix_prob_le_of_iid hZ_meas hZ_exch hE.compl fun ν _ ↦ ?_
  rw [probReal_compl_eq hE]
  linarith [hiid ν]

end ExchangeabilityTransfer

/-! ### Additive Chernoff and Hoeffding Bounds -/

section AdditiveChernoff

/-- Sharpened two-sided Hoeffding bound: for independent almost-everywhere $[0, 1]$-valued random
variables $X_1, \dots, X_n$ ($n > 0$) and $\varepsilon > 0$,
$P(|\sum_i X_i - \sum_i \mathbb{E}[X_i]| \ge \varepsilon) \le 2 \exp(-2 \varepsilon^2 / n)$. -/
theorem additive_chernoff_bound_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |(∑ i : Fin n, X i ω) - ∑ i : Fin n, ∫ ω', X i ω' ∂P|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (n : ℝ)) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
  have hindepY : iIndepFun Y P :=
    hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂P) (fun _ ↦ measurable_id.sub_const _)
  have hindepNegY : iIndepFun (fun i ω ↦ -Y i ω) P :=
    hindepY.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hpar : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext
    simp
    norm_num
  have hsubY : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) P := by
    intro i _
    simpa only [Y, hpar] using hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)
  have hsubNegY : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω ↦ -Y i ω) (1 / 4 : ℝ≥0) P :=
    fun i hi ↦ (hsubY i hi).neg
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubY hε.le
  have hlo := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepNegY hsubNegY hε.le
  have hrate : -ε ^ 2 / (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : ℝ≥0))) =
      -2 * ε ^ 2 / (n : ℝ) := by
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    push_cast
    field_simp [hnr]
    ring
  rw [hrate] at hup hlo
  have hsub : {ω | ε ≤ |(∑ i : Fin n, X i ω) - ∑ i : Fin n, ∫ ω', X i ω' ∂P|} ⊆
      {ω | ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), Y i ω} ∪
        {ω | ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), -Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hsum : (∑ i : Fin n, X i ω) - ∑ i : Fin n, ∫ ω', X i ω' ∂P =
        ∑ i : Fin n, Y i ω := (Finset.sum_sub_distrib _ _).symm
    rw [hsum, le_abs] at hω
    rcases hω with hpos | hneg
    · exact Or.inl hpos
    · right
      rwa [Finset.sum_neg_distrib]
  calc
    P.real {ω | ε ≤ |(∑ i : Fin n, X i ω) - ∑ i : Fin n, ∫ ω', X i ω' ∂P|}
      ≤ P.real {ω | ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), Y i ω} +
          P.real {ω | ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), -Y i ω} :=
        measureReal_le_add_of_subset hsub
    _ ≤ Real.exp (-2 * ε ^ 2 / (n : ℝ)) + Real.exp (-2 * ε ^ 2 / (n : ℝ)) :=
        add_le_add hup hlo
    _ = 2 * Real.exp (-2 * ε ^ 2 / (n : ℝ)) := (two_mul _).symm

/-- Two-sided additive Chernoff bound for independent almost-everywhere $[0, 1]$-valued random
variables $X_1, \dots, X_n$ ($n > 0$) and $\varepsilon > 0$:
$P(|\sum_i X_i - \sum_i \mathbb{E}[X_i]| \ge \varepsilon) \le 2 \exp(-\varepsilon^2 / n)$. -/
theorem additive_chernoff_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |(∑ i : Fin n, X i ω) - ∑ i : Fin n, ∫ ω', X i ω' ∂P|} ≤
      2 * Real.exp (-ε ^ 2 / (n : ℝ)) := by
  refine (additive_chernoff_bound_two hn hindep hmeas hbound hε).trans ?_
  have hexp : -2 * ε ^ 2 / (n : ℝ) ≤ -ε ^ 2 / (n : ℝ) := by
    have hpos : 0 ≤ ε ^ 2 / (n : ℝ) := by positivity
    linarith [show -2 * ε ^ 2 / (n : ℝ) = -2 * (ε ^ 2 / (n : ℝ)) by ring,
      show -ε ^ 2 / (n : ℝ) = -(ε ^ 2 / (n : ℝ)) by ring]
  gcongr

/-- Rescaled empirical-mean Hoeffding bound on $[a, b]$: for i.i.d. samples $S \sim \mathcal{S}^n$
($n \ne 0$) and any measurable $h : \mathcal{X} \times \mathbb{R} \to \mathbb{R}$ taking values in
$[a, b]$ $\mathcal{S}$-almost everywhere ($a < b$, $t \ge 0$),
$\mathcal{S}^{\otimes n}(|\frac{1}{n}\sum_k h(S_k) - \mathbb{E}_{\mathcal{S}}[h]| \ge t) \le
2 \exp(-2 n t^2 / (b - a)^2)$. -/
theorem empirical_mean_hoeffding_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {h : 𝒳 × ℝ → ℝ} (hh_meas : Measurable h) {a b : ℝ} (hab : a < b)
    (hh_mem : ∀ᵐ p ∂𝒮, h p ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | t ≤ |((n : ℝ))⁻¹ * (∑ k : Fin n, h (S k)) - ∫ p, h p ∂𝒮|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  let Pn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ 𝒮
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [sq, mul_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · have hn_pos : 0 < n := NeZero.pos n
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    let g : 𝒳 × ℝ → ℝ := fun p ↦ (h p - a) / (b - a)
    have hg_meas : Measurable g := (hh_meas.sub_const a).div_const (b - a)
    let X : Fin n → (Fin n → 𝒳 × ℝ) → ℝ := fun k S ↦ g (S k)
    have hindep : iIndepFun X Pn := by
      simpa [X, Function.comp_def] using
        (iIndepFun_pi fun _ : Fin n ↦ aemeasurable_id).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hX_meas : ∀ k : Fin n, AEMeasurable (X k) Pn :=
      fun k ↦ (hg_meas.comp (measurable_pi_apply k)).aemeasurable
    have hX_bound : ∀ k : Fin n, ∀ᵐ S ∂Pn, X k S ∈ Set.Icc (0 : ℝ) 1 := by
      intro k
      have hk_ae : ∀ᵐ S ∂Pn, h (S k) ∈ Set.Icc a b :=
        (measurePreserving_eval (fun _ : Fin n ↦ 𝒮) k).quasiMeasurePreserving.ae hh_mem
      filter_upwards [hk_ae] with S hS
      refine ⟨div_nonneg (sub_nonneg.mpr hS.1) hba_pos.le, ?_⟩
      rw [div_le_one hba_pos]
      exact sub_le_sub_right hS.2 a
    have hint_h : Integrable h 𝒮 :=
      Integrable.of_mem_Icc a b hh_meas.aemeasurable hh_mem
    have hX_int : ∀ k : Fin n, ∫ S, X k S ∂Pn = (∫ p, h p ∂𝒮 - a) / (b - a) := by
      intro k
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ 𝒮) k
      calc
        ∫ S, g (S k) ∂Pn = ∫ p, g p ∂(Pn.map (Function.eval k)) :=
          (integral_map (measurable_pi_apply k).aemeasurable hg_meas.aestronglyMeasurable).symm
        _ = ∫ p, g p ∂𝒮 := by rw [hmp.map_eq]
        _ = (∫ p, h p ∂𝒮 - a) / (b - a) := by
          dsimp [g]
          rw [integral_div, integral_sub hint_h (integrable_const a), integral_const]
          simp
    set ε : ℝ := (n : ℝ) * t / (b - a)
    have hε_pos : 0 < ε := by positivity
    have hbound := additive_chernoff_bound_two hn_pos hindep hX_meas hX_bound hε_pos
    have hexp_eq : -2 * ε ^ 2 / (n : ℝ) = -2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2 := by
      dsimp [ε]
      field_simp [hnr_pos.ne', hba_pos.ne']
    rw [hexp_eq] at hbound
    refine (measureReal_mono_any ?_).trans hbound
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    have hsum_id : (∑ k : Fin n, X k S) - ∑ k : Fin n, ∫ S', X k S' ∂Pn =
        (n : ℝ) / (b - a) * (((n : ℝ))⁻¹ * (∑ k : Fin n, h (S k)) - ∫ p, h p ∂𝒮) := by
      simp_rw [hX_int, X, g]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnr_pos.ne', hba_pos.ne']
      ring
    rw [hsum_id, abs_mul, abs_of_pos (div_pos hnr_pos hba_pos)]
    dsimp [ε]
    have hmul := mul_le_mul_of_nonneg_left hS (div_pos hnr_pos hba_pos).le
    linarith [show (n : ℝ) / (b - a) * t = (n : ℝ) * t / (b - a) by ring]

/-- Unit-interval $[0, 1]$ specialization of `empirical_mean_hoeffding_bound` ($n \ne 0$,
$t \ge 0$). -/
theorem empirical_mean_hoeffding_unit_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {h : 𝒳 × ℝ → ℝ} (hh_meas : Measurable h)
    (hh_mem : ∀ᵐ p ∂𝒮, h p ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | t ≤ |((n : ℝ))⁻¹ * (∑ k : Fin n, h (S k)) - ∫ p, h p ∂𝒮|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  simpa using empirical_mean_hoeffding_bound 𝒮 hh_meas zero_lt_one hh_mem ht

/-- Failure-probability form of rescaled empirical-mean Hoeffding concentration on $[a, b]$ for all
$a \le b$ and $0 < \delta \le 2$. -/
theorem empirical_mean_hoeffding_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {h : 𝒳 × ℝ → ℝ} (hh_meas : Measurable h) {a b : ℝ} (hab : a ≤ b)
    (hh_mem : ∀ᵐ p ∂𝒮, h p ∈ Set.Icc a b) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |((n : ℝ))⁻¹ * (∑ k : Fin n, h (S k)) - ∫ p, h p ∂𝒮| ≤
        (b - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))}ᶜ ≤ δ := by
  let Pn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ 𝒮
  rcases hδ2.eq_or_lt with rfl | hδ2_lt
  · exact measureReal_le_one.trans (by norm_num)
  · rcases hab.eq_or_lt with rfl | hab_lt
    · have hae_eq : ∀ᵐ p ∂𝒮, h p = a :=
        hh_mem.mono fun _ hp ↦ le_antisymm hp.2 hp.1
      have hint : ∫ p, h p ∂𝒮 = a := by
        rw [integral_congr_ae hae_eq, integral_const]; simp
      have hall : ∀ᵐ S ∂Pn, ∀ k : Fin n, h (S k) = a :=
        ae_all_iff.mpr fun k ↦
          (measurePreserving_eval (fun _ : Fin n ↦ 𝒮) k).quasiMeasurePreserving.ae hae_eq
      have hnull : Pn {S | |((n : ℝ))⁻¹ * (∑ k : Fin n, h (S k)) - ∫ p, h p ∂𝒮| ≤
          (a - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))}ᶜ = 0 := by
        refine measure_mono_null (fun S hS ↦ ?_) (ae_iff.mp hall)
        intro hgood
        apply hS
        have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        simp only [Set.mem_ofPred_eq, hint, hgood, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, sub_self, zero_mul]
        rw [inv_mul_cancel_left₀ hnr, sub_self, abs_zero]
      rw [Measure.real, hnull, ENNReal.toReal_zero]
      exact hδ0.le
    · have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
      have h2d : 1 < 2 / δ := (one_lt_div hδ0).mpr hδ2_lt
      have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos h2d
      set t : ℝ := (b - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))
      have ht_nn : 0 ≤ t := by positivity
      have hsub : {S : Fin n → 𝒳 × ℝ |
          |((n : ℝ))⁻¹ * (∑ k : Fin n, h (S k)) - ∫ p, h p ∂𝒮| ≤ t}ᶜ ⊆
          {S | t ≤ |((n : ℝ))⁻¹ * (∑ k : Fin n, h (S k)) - ∫ p, h p ∂𝒮|} := by
        intro S hS
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS ⊢
        exact hS.le
      refine (measureReal_mono_any hsub).trans ?_
      refine (empirical_mean_hoeffding_bound 𝒮 hh_meas hab_lt hh_mem ht_nn).trans ?_
      have hexp : -2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2 = -Real.log (2 / δ) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hnr_pos.ne', hba_pos.ne']
      rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hδ0.ne']
      exact le_rfl

/-- High-probability $(1 - \delta)$ form of rescaled empirical-mean Hoeffding concentration on
$[a, b]$ for all $a \le b$ and $0 < \delta \le 2$. -/
theorem empirical_mean_hoeffding_high_prob {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {h : 𝒳 × ℝ → ℝ} (hh_meas : Measurable h) {a b : ℝ} (hab : a ≤ b)
    (hh_mem : ∀ᵐ p ∂𝒮, h p ∈ Set.Icc a b) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |((n : ℝ))⁻¹ * (∑ k : Fin n, h (S k)) - ∫ p, h p ∂𝒮| ≤
        (b - a) * √(Real.log (2 / δ) / (2 * (n : ℝ)))} :=
  probReal_abs_sub_le_of_compl_le
    (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun k _ ↦ hh_meas.comp (measurable_pi_apply k)))
    (empirical_mean_hoeffding_compl_le 𝒮 hh_meas hab hh_mem hδ0 hδ2)

end AdditiveChernoff

/-! ### Multiplicative Chernoff and Unconditional Bernstein Bounds -/

section MultiplicativeChernoff

/-- Unconditional two-sided rational multiplicative Chernoff / Bernstein bound: for independent
almost-everywhere $[0, 1]$-valued random variables $X_1, \dots, X_n$ and every $\eta > 0$ (without
requiring $\eta \le 1$),
$P(|\sum_i X_i - \mu| \ge \eta \mu) \le 2 \exp(-\mu \eta^2 / (2 + 2 \eta / 3))$ where
$\mu = \sum_i \mathbb{E}[X_i]$. -/
theorem multiplicative_chernoff_unconditional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    P.real {ω | η * (∑ i : Fin n, ∫ ω', X i ω' ∂P) ≤
        |(∑ i : Fin n, X i ω) - ∑ i : Fin n, ∫ ω', X i ω' ∂P|} ≤
      2 * Real.exp (-(∑ i : Fin n, ∫ ω', X i ω' ∂P) * η ^ 2 / (2 + 2 * η / 3)) := by
  set μsum : ℝ := ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω', X i ω' ∂P
  have hμ_nn : 0 ≤ μsum := Finset.sum_nonneg fun i _ ↦
    integral_nonneg_of_ae ((hbound i).mono fun _ hω ↦ hω.1)
  have hup := hindep.measureReal_sum_ge_one_add_mul_le_exp (s := Finset.univ)
    (fun i _ ↦ hmeas i) (fun i _ ↦ hbound i) hη.le
  have hlo := hindep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (fun i _ ↦ hmeas i) (fun i _ ↦ hbound i) hη.le
  have hup' : P.real {ω | (1 + η) * μsum ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω} ≤
      Real.exp (-μsum * η ^ 2 / (2 + 2 * η / 3)) := hup
  have hlo' : P.real {ω | ∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω ≤ (1 - η) * μsum} ≤
      Real.exp (-μsum * η ^ 2 / (2 + 2 * η / 3)) := by
    refine hlo.trans (Real.exp_le_exp.mpr ?_)
    have hdiv : μsum * η ^ 2 / (2 + 2 * η / 3) ≤ μsum * η ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith [show -μsum * η ^ 2 / 2 = -(μsum * η ^ 2 / 2) by ring,
      show -μsum * η ^ 2 / (2 + 2 * η / 3) = -(μsum * η ^ 2 / (2 + 2 * η / 3)) by ring]
  have hsub : {ω | η * μsum ≤ |(∑ i : Fin n, X i ω) - μsum|} ⊆
      {ω | (1 + η) * μsum ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω} ∪
        {ω | ∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω ≤ (1 - η) * μsum} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc
    P.real {ω | η * μsum ≤ |(∑ i : Fin n, X i ω) - μsum|}
      ≤ P.real {ω | (1 + η) * μsum ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω} +
          P.real {ω | ∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω ≤ (1 - η) * μsum} :=
        measureReal_le_add_of_subset hsub
    _ ≤ Real.exp (-μsum * η ^ 2 / (2 + 2 * η / 3)) +
          Real.exp (-μsum * η ^ 2 / (2 + 2 * η / 3)) :=
        add_le_add hup' hlo'
    _ = 2 * Real.exp (-μsum * η ^ 2 / (2 + 2 * η / 3)) := (two_mul _).symm

/-- Two-sided multiplicative Chernoff bound for independent almost-everywhere $[0, 1]$-valued
random variables $X_1, \dots, X_n$ and $0 < \eta \le 1$:
$P(|\sum_i X_i - \mu| \ge \eta \mu) \le 2 \exp(-\mu \eta^2 / 3)$ where
$\mu = \sum_i \mathbb{E}[X_i]$. -/
theorem multiplicative_chernoff_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    P.real {ω | η * (∑ i : Fin n, ∫ ω', X i ω' ∂P) ≤
        |(∑ i : Fin n, X i ω) - ∑ i : Fin n, ∫ ω', X i ω' ∂P|} ≤
      2 * Real.exp (-(∑ i : Fin n, ∫ ω', X i ω' ∂P) * η ^ 2 / 3) := by
  refine (multiplicative_chernoff_unconditional hindep hmeas hbound hη0).trans ?_
  set μsum : ℝ := ∑ i : Fin n, ∫ ω', X i ω' ∂P
  have hμ_nn : 0 ≤ μsum := Finset.sum_nonneg fun i _ ↦
    integral_nonneg_of_ae ((hbound i).mono fun _ hω ↦ hω.1)
  have hdiv : μsum * η ^ 2 / 3 ≤ μsum * η ^ 2 / (2 + 2 * η / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hexp : -μsum * η ^ 2 / (2 + 2 * η / 3) ≤ -μsum * η ^ 2 / 3 := by
    linarith [show -μsum * η ^ 2 / 3 = -(μsum * η ^ 2 / 3) by ring,
      show -μsum * η ^ 2 / (2 + 2 * η / 3) = -(μsum * η ^ 2 / (2 + 2 * η / 3)) by ring]
  gcongr

private theorem indicator_iIndep_and_sum_integral {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] (n : ℕ)
    {E : Set (𝒳 × ℝ)} (hE : MeasurableSet E) :
    let Pn := Measure.pi fun _ : Fin n ↦ 𝒮
    let X : Fin n → (Fin n → 𝒳 × ℝ) → ℝ := fun k S ↦ E.indicator (1 : 𝒳 × ℝ → ℝ) (S k)
    iIndepFun X Pn ∧ (∀ k, AEMeasurable (X k) Pn) ∧
      (∀ k, ∀ᵐ S ∂Pn, X k S ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ k : Fin n, ∫ S, X k S ∂Pn) = (n : ℝ) * 𝒮.real E := by
  let Pn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ 𝒮
  let X : Fin n → (Fin n → 𝒳 × ℝ) → ℝ := fun k S ↦ E.indicator (1 : 𝒳 × ℝ → ℝ) (S k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [X, Function.comp_def] using
      (iIndepFun_pi fun _ : Fin n ↦ aemeasurable_id).comp
        (fun _ ↦ E.indicator (1 : 𝒳 × ℝ → ℝ)) (fun _ ↦ measurable_const.indicator hE)
  · exact fun k ↦ ((measurable_const.indicator hE).comp (measurable_pi_apply k)).aemeasurable
  · intro k
    refine Filter.Eventually.of_forall fun S ↦ ?_
    by_cases hk : S k ∈ E <;> simp [hk]
  · have hcoord : ∀ k : Fin n,
        ∫ S, E.indicator (1 : 𝒳 × ℝ → ℝ) (S k) ∂Pn = 𝒮.real E := by
      intro k
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ 𝒮) k
      calc
        ∫ S, E.indicator (1 : 𝒳 × ℝ → ℝ) (S k) ∂Pn
          = ∫ p, E.indicator (1 : 𝒳 × ℝ → ℝ) p ∂(Pn.map (Function.eval k)) :=
            (integral_map (measurable_pi_apply k).aemeasurable
              (measurable_const.indicator hE).aestronglyMeasurable).symm
        _ = ∫ p, E.indicator (1 : 𝒳 × ℝ → ℝ) p ∂𝒮 := by rw [hmp.map_eq]
        _ = 𝒮.real E := integral_indicator_one hE
    change (∑ k : Fin n, ∫ S, E.indicator (1 : 𝒳 × ℝ → ℝ) (S k) ∂Pn) = (n : ℝ) * 𝒮.real E
    simp [hcoord]

/-- Failure-probability form of unconditional empirical event Bernstein concentration: for any
measurable event $E \subseteq \mathcal{X} \times \mathbb{R}$ (including $\mathcal{S}(E) = 0$) and
$0 < \delta \le 2$,
$\mathcal{S}^{\otimes n}(|\tilde{\mathcal{S}}_S(E) - \mathcal{S}(E)| >
\sqrt{2 \log(2 / \delta) \mathcal{S}(E) / n} + \frac{2 \log(2 / \delta)}{3 n}) \le \delta$. -/
theorem empirical_measure_bernstein_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {E : Set (𝒳 × ℝ)} (hE : MeasurableSet E) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤
        √(2 * Real.log (2 / δ) * 𝒮.real E / (n : ℝ)) +
          2 * Real.log (2 / δ) / (3 * (n : ℝ))}ᶜ ≤ δ := by
  let Pn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ 𝒮
  rcases hδ2.eq_or_lt with rfl | hδ2_lt
  · exact measureReal_le_one.trans (by norm_num)
  · have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have h2d : 1 < 2 / δ := (one_lt_div hδ0).mpr hδ2_lt
    set L : ℝ := Real.log (2 / δ)
    have hL_pos : 0 < L := Real.log_pos h2d
    set p : ℝ := 𝒮.real E
    have hp_nn : 0 ≤ p := measureReal_nonneg
    rcases hp_nn.eq_or_lt with hp0 | hp_pos
    · have hSE0 : 𝒮 E = 0 := by
        have h := (ENNReal.toReal_eq_zero_iff (𝒮 E)).mp hp0.symm
        exact h.resolve_right (measure_ne_top 𝒮 E)
      have hcoord0 : ∀ k : Fin n, Pn {S | S k ∈ E} = 0 := by
        intro k
        have hpre : {S : Fin n → 𝒳 × ℝ | S k ∈ E} = (fun S ↦ S k) ⁻¹' E := rfl
        rw [hpre,
          (measurePreserving_eval (fun _ : Fin n ↦ 𝒮) k).measure_preimage hE.nullMeasurableSet,
          hSE0]
      have hunion0 : Pn (⋃ k : Fin n, {S : Fin n → 𝒳 × ℝ | S k ∈ E}) = 0 :=
        measure_iUnion_null hcoord0
      have hnull : Pn {S | |(empiricalScoreMeasure S).real E - p| ≤
          √(2 * L * p / (n : ℝ)) + 2 * L / (3 * (n : ℝ))}ᶜ = 0 := by
        refine measure_mono_null (fun S hS ↦ ?_) hunion0
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
        apply hS
        simp only [Set.mem_ofPred_eq, empiricalScoreMeasure_apply_real S hE]
        have hsum0 : (∑ k : Fin n, E.indicator (1 : 𝒳 × ℝ → ℝ) (S k)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hnot k) _
        rw [hsum0, mul_zero, ← hp0, sub_zero, abs_zero]
        positivity
      rw [Measure.real, hnull, ENNReal.toReal_zero]
      exact hδ0.le
    · obtain ⟨hindep, hmeas, hbound, hsum_int⟩ := indicator_iIndep_and_sum_integral 𝒮 n hE
      let X : Fin n → (Fin n → 𝒳 × ℝ) → ℝ := fun k S ↦ E.indicator (1 : 𝒳 × ℝ → ℝ) (S k)
      set A : ℝ := √(2 * L * (n : ℝ) * p)
      have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
      have hA_sq : A ^ 2 = 2 * L * (n : ℝ) * p := Real.sq_sqrt (by positivity)
      set Δ : ℝ := A + 2 * L / 3
      have hΔ_pos : 0 < Δ := by positivity
      set η : ℝ := Δ / ((n : ℝ) * p)
      have hη_pos : 0 < η := by positivity
      have hbern := multiplicative_chernoff_unconditional hindep hmeas hbound hη_pos
      rw [hsum_int] at hbern
      have hΔ_div : Δ / (n : ℝ) = √(2 * L * p / (n : ℝ)) + 2 * L / (3 * (n : ℝ)) := by
        dsimp [Δ, A]
        rw [add_div, div_div]
        congr 1
        calc
          √(2 * L * (n : ℝ) * p) / (n : ℝ)
            = √(2 * L * (n : ℝ) * p) / √((n : ℝ) ^ 2) := by rw [Real.sqrt_sq hnr_pos.le]
          _ = √((2 * L * (n : ℝ) * p) / (n : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
          _ = √(2 * L * p / (n : ℝ)) := by
            congr 1
            field_simp [hnr_pos.ne']
      have hsub : {S | |(empiricalScoreMeasure S).real E - p| ≤
          √(2 * L * p / (n : ℝ)) + 2 * L / (3 * (n : ℝ))}ᶜ ⊆
          {S | η * ((n : ℝ) * p) ≤ |(∑ k : Fin n, X k S) - (n : ℝ) * p|} := by
        intro S hS
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hΔ_div] at hS ⊢
        have hdiff : (∑ k : Fin n, X k S) - (n : ℝ) * p =
            (n : ℝ) * ((empiricalScoreMeasure S).real E - p) := by
          rw [empiricalScoreMeasure_apply_real S hE]
          dsimp [X]
          field_simp [hnr_pos.ne']
        have hη_mul : η * ((n : ℝ) * p) = Δ := div_mul_cancel₀ Δ (by positivity)
        rw [hη_mul, hdiff, abs_mul, abs_of_pos hnr_pos]
        exact ((div_lt_iff₀' hnr_pos).mp hS).le
      refine (measureReal_mono_any hsub).trans (hbern.trans ?_)
      have hrate : L ≤ (n : ℝ) * p * η ^ 2 / (2 + 2 * η / 3) := by
        have hden_pos : 0 < 2 * (n : ℝ) * p + 2 * Δ / 3 := by positivity
        have heq : (n : ℝ) * p * η ^ 2 / (2 + 2 * η / 3) =
            Δ ^ 2 / (2 * (n : ℝ) * p + 2 * Δ / 3) := by
          dsimp [η]
          have hnp : (n : ℝ) * p ≠ 0 := by positivity
          have hd1 : (2 + 2 * (Δ / ((n : ℝ) * p)) / 3 : ℝ) ≠ 0 := by positivity
          field_simp [hnp, hd1, hden_pos.ne']
        rw [heq, le_div_iff₀ hden_pos]
        have hident : Δ ^ 2 - L * (2 * (n : ℝ) * p + 2 * Δ / 3) = 2 * A * L / 3 := by
          dsimp [Δ]
          linear_combination hA_sq
        nlinarith
      have hexp_le : 2 * Real.exp (-((n : ℝ) * p) * η ^ 2 / (2 + 2 * η / 3)) ≤
          2 * Real.exp (-L) := by
        gcongr
        linarith [show -((n : ℝ) * p) * η ^ 2 / (2 + 2 * η / 3) =
          -((n : ℝ) * p * η ^ 2 / (2 + 2 * η / 3)) by ring]
      refine hexp_le.trans ?_
      dsimp [L]
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hδ0.ne']
      exact le_rfl

/-- High-probability $(1 - \delta)$ form of unconditional empirical event Bernstein concentration
for any measurable event $E \subseteq \mathcal{X} \times \mathbb{R}$ and $0 < \delta \le 2$. -/
theorem empirical_measure_bernstein_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {E : Set (𝒳 × ℝ)} (hE : MeasurableSet E) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤
        √(2 * Real.log (2 / δ) * 𝒮.real E / (n : ℝ)) +
          2 * Real.log (2 / δ) / (3 * (n : ℝ))} :=
  probReal_abs_sub_le_of_compl_le (measurable_empiricalScoreMeasure_real hE)
    (empirical_measure_bernstein_compl_le 𝒮 hE hδ0 hδ2)

/-- Failure-probability multiplicative Chernoff bound for the empirical measure of a positive-mass
measurable event $E \subseteq \mathcal{X} \times \mathbb{R}$ when $0 < \delta \le 2$ and
$\sqrt{3 \log(2 / \delta) / (n \mathcal{S}(E))} \le 1$. -/
theorem empirical_event_mult_chernoff_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {E : Set (𝒳 × ℝ)} (hE : MeasurableSet E) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hp : 0 < 𝒮.real E) (hη1 : √(3 * Real.log (2 / δ) / ((n : ℝ) * 𝒮.real E)) ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤
        √(3 * Real.log (2 / δ) * 𝒮.real E / (n : ℝ))}ᶜ ≤ δ := by
  rcases hδ2.eq_or_lt with rfl | hδ2_lt
  · exact measureReal_le_one.trans (by norm_num)
  · have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have h2d : 1 < 2 / δ := (one_lt_div hδ0).mpr hδ2_lt
    set L : ℝ := Real.log (2 / δ)
    have hL_pos : 0 < L := Real.log_pos h2d
    set p : ℝ := 𝒮.real E
    set η : ℝ := √(3 * L / ((n : ℝ) * p))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨hindep, hmeas, hbound, hsum_int⟩ := indicator_iIndep_and_sum_integral 𝒮 n hE
    let X : Fin n → (Fin n → 𝒳 × ℝ) → ℝ := fun k S ↦ E.indicator (1 : 𝒳 × ℝ → ℝ) (S k)
    have hmult := multiplicative_chernoff_bound hindep hmeas hbound hη_pos hη1
    rw [hsum_int] at hmult
    have hthr : η * ((n : ℝ) * p) = (n : ℝ) * √(3 * L * p / (n : ℝ)) := by
      dsimp [η]
      have hlhs_nn : 0 ≤ √(3 * L / ((n : ℝ) * p)) * ((n : ℝ) * p) := by positivity
      have hrhs_nn : 0 ≤ (n : ℝ) * √(3 * L * p / (n : ℝ)) := by positivity
      rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
      congr 1
      simp only [mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hnr_pos.ne', hp.ne']
    have hsub : {S | |(empiricalScoreMeasure S).real E - p| ≤ √(3 * L * p / (n : ℝ))}ᶜ ⊆
        {S | η * ((n : ℝ) * p) ≤ |(∑ k : Fin n, X k S) - (n : ℝ) * p|} := by
      intro S hS
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS ⊢
      have hdiff : (∑ k : Fin n, X k S) - (n : ℝ) * p =
          (n : ℝ) * ((empiricalScoreMeasure S).real E - p) := by
        rw [empiricalScoreMeasure_apply_real S hE]
        dsimp [X]
        field_simp [hnr_pos.ne']
      rw [hthr, hdiff, abs_mul, abs_of_pos hnr_pos]
      exact mul_le_mul_of_nonneg_left hS.le hnr_pos.le
    refine (measureReal_mono_any hsub).trans (hmult.trans ?_)
    have hexp : -((n : ℝ) * p) * η ^ 2 / 3 = -L := by
      dsimp [η]
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hnr_pos.ne', hp.ne']
    rw [hexp]
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hδ0.ne']
    exact le_rfl

end MultiplicativeChernoff

end Papers.arxiv_2209_15145
