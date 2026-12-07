module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06409.HeavyWaterSubexponential

import Papers.arxiv_2506_06409.HeavyWaterDKWAnalysis

/-!
# HeavyWater Non-Asymptotic Finite-$k$ Detection Gap Bounds

This module formalizes the main finite-$k$ detection-gap lower bounds of Remark 1
(`thm:detection-lb`, `appendix.tex:919-953`) of Tsur, Long, Mayrink Verdun, Hsu, Chen, Permuter,
Vithana, and Calmon, *"HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy
Next-Token Predictions"*, `arXiv:2506.06409v1`, under standard Lean axioms.

Building on Massart's tight Dvoretzky–Kiefer–Wolfowitz inequality
(`ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_dkwRadius_le` with
`ProbabilityTheory.dkwRadius k δ_ks = √(log(2 / δ_ks) / (2 k))`), the deterministic KS bounds and
sub-exponential Bernstein/Chernoff bounds in `Papers.arxiv_2506_06409.HeavyWaterSubexponential`,
and the shifted-DKW analysis in `Papers.arxiv_2506_06409.HeavyWaterDKWAnalysis`, we prove:

1. `nonasymptotic_twoToken_detectionGap_bound_sharp`: sharp finite-$k$ two-token lower bound with
   probability at least $1 - \delta - \delta_{\mathrm{ks}}$, retaining the fractional $(r+1)$-th
   boundary quantile directly.
2. `nonasymptotic_twoToken_detectionGap_bound`: exact Remark 1 / `eq:detection-lb` lower bound
   $\frac{1}{k}\sum_{t=0}^{r-1} Q_\Delta(1 - t/k - \eta_k(\delta_{\mathrm{ks}})) -
   (2\varepsilon_k(\delta) + t_*(\delta') / k)$ with failure probability at most
   $\delta + \delta' + \delta_{\mathrm{ks}}$ for all $\delta, \delta' \in (0, 1)$ and
   $\delta_{\mathrm{ks}} \in (0, 1]$ satisfying $0 < 1 - \lambda - \eta_k(\delta_{\mathrm{ks}})$.
3. `nonasymptotic_worstCaseDetectionGap_bound`: worst-case finite-$k$ detection-gap lower bound
   over all $|\iota|(|\iota| - 1)$ ordered distinct token pairs.

## Source correspondence

- `appendix.tex` Section B.5, Remark 1 / Theorem `thm:detection-lb` (lines 919–953).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Set TauCeti

/-! ### Unconditional finite-$k$ detection-gap lower bounds with Massart's DKW radius -/

section NonAsymptoticBounds

/-- **Unconditional finite-$k$ two-token detection gap lower bound (sharp form)**:
under independent columns, pairwise independent equal-mean $(\nu, b)$-sub-exponential scores, and
common difference law `μΔ`, with Massart's tight DKW radius $\eta_k(\delta_{\mathrm{ks}}) =
\sqrt{\log(2/\delta_{\mathrm{ks}})/(2k)}$, with probability at least $1 - \delta -
\delta_{\mathrm{ks}}$ the two-token detection gap dominates the shifted quantile sum plus the
fractional boundary quantile minus $2 \varepsilon_k(\delta)$. -/
theorem nonasymptotic_twoToken_detectionGap_bound_sharp {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k]
    {μΔ : Measure ℝ} [IsProbabilityMeasure μΔ] {Z : Fin k → ι → Ω → ℝ}
    (i j : ι) (hij : i ≠ j) {lam ν b δ δ_ks : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hν : 0 < ν) (hb : 0 < b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδks0 : 0 < δ_ks) (hδks1 : δ_ks ≤ 1)
    (hpos : 0 < 1 - lam - dkwRadius k δ_ks)
    (hmeas_i : ∀ s, Measurable (Z s i)) (hmeas_j : ∀ s, Measurable (Z s j))
    (hcol : iIndepFun (fun s ω ↦ Z s i ω - Z s j ω) P)
    (hpair : ∀ s, IndepFun (Z s i) (Z s j) P)
    (hmean : ∀ s, P[Z s i] = P[Z s j])
    (hsub_i : ∀ s, HasCenteredSubexpMGF (Z s i) ν b P)
    (hsub_j : ∀ s, HasCenteredSubexpMGF (Z s j) ν b P)
    (hmap : ∀ s, P.map (fun ω ↦ Z s i ω - Z s j ω) = μΔ) :
    let η := dkwRadius k δ_ks
    let r := Nat.floor (lam * (k : ℝ))
    1 - δ - δ_ks ≤ P.real {ω |
      (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) +
        (lam - (r : ℝ) / (k : ℝ)) * μΔ.quantile (1 - lam - η) -
        2 * subexpMeanRadius ν b δ k ≤
      detectionGapAt (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)} := by
  intro η r
  let Δ : Fin k → Ω → ℝ := fun s ω ↦ Z s i ω - Z s j ω
  have hΔ_meas : ∀ s, Measurable (Δ s) := fun s ↦ (hmeas_i s).sub (hmeas_j s)
  let B₁ : Set Ω := {ω | η < kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Δ s ω) : Measure ℝ) μΔ}
  let B₂ : Set Ω := {ω | 2 * subexpMeanRadius ν b δ k <
    lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s ω)}
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_lt measurable_const
      ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype μΔ).comp
        (measurable_pi_iff.mpr hΔ_meas))
  have hB₂_meas : MeasurableSet B₂ :=
    measurableSet_lt measurable_const
      (measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun s _ ↦ hΔ_meas s)))
  have hB₁_le : P.real B₁ ≤ δ_ks := by
    have hdkw := measureReal_kolmogorovSmirnovDist_ge_dkwRadius_le hΔ_meas hcol hmap
      hδks0 (hδks1.trans one_le_two)
    rw [Fintype.card_fin] at hdkw
    exact (measureReal_mono (show B₁ ⊆ {ω | η ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Δ s ω) : Measure ℝ) μΔ}
      from fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans hdkw
  have hB₂_le : P.real B₂ ≤ δ :=
    (measureReal_mono (show B₂ ⊆ {ω | 2 * subexpMeanRadius ν b δ k ≤
        lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s ω)}
      from fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans
      (measureReal_mean_diff_ge_le hν hb hδ0 hδ1 h0 h1.le hmeas_i hmeas_j hcol hpair hmean
        hsub_i hsub_j)
  have hgood : (B₁ ∪ B₂)ᶜ ⊆ {ω |
      (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) +
        (lam - (r : ℝ) / (k : ℝ)) * μΔ.quantile (1 - lam - η) -
        2 * subexpMeanRadius ν b δ k ≤
      detectionGapAt (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)} := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    exact detectionGapAt_spike_ge_quantile_sum_of_ks_bound_sharp (fun x s ↦ Z s x ω) i j hij
      h0 h1 μΔ (not_lt.mp hω.1) hpos (not_lt.mp hω.2)
  have hcompl : P.real (B₁ ∪ B₂)ᶜ = 1 - P.real (B₁ ∪ B₂) :=
    probReal_compl_eq_one_sub (hB₁_meas.union hB₂_meas)
  have hbad : P.real (B₁ ∪ B₂) ≤ δ_ks + δ :=
    (measureReal_union_le B₁ B₂).trans (add_le_add hB₁_le hB₂_le)
  have hmono := measureReal_mono (μ := P) hgood
  linarith

/-- **Unconditional finite-$k$ two-token detection gap lower bound (`appendix.tex:940-949`,
Remark `thm:detection-lb`)**: reproduces the exact Remark 1 / `eq:detection-lb` lower bound
$\frac{1}{k}\sum_{t=0}^{r-1} Q_\Delta(1 - t/k - \eta_k(\delta_{\mathrm{ks}})) -
(2\varepsilon_k(\delta) + t_*(\delta') / k)$ with Massart's tight DKW radius
$\eta_k(\delta_{\mathrm{ks}}) = \sqrt{\log(2/\delta_{\mathrm{ks}})/(2k)}$ and failure
probability at most $\delta + \delta' + \delta_{\mathrm{ks}}$ for all
$\delta, \delta' \in (0, 1)$ and $\delta_{\mathrm{ks}} \in (0, 1]$ satisfying only the
quantile-domain guard $0 < 1 - \lambda - \eta_k(\delta_{\mathrm{ks}})$. -/
theorem nonasymptotic_twoToken_detectionGap_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k]
    {μΔ : Measure ℝ} [IsProbabilityMeasure μΔ] {Z : Fin k → ι → Ω → ℝ}
    (i j : ι) (hij : i ≠ j) {lam ν b δ δ' δ_ks : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hν : 0 < ν) (hb : 0 < b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1)
    (hδks0 : 0 < δ_ks) (hδks1 : δ_ks ≤ 1)
    (hpos : 0 < 1 - lam - dkwRadius k δ_ks)
    (hmeas_i : ∀ s, Measurable (Z s i)) (hmeas_j : ∀ s, Measurable (Z s j))
    (hcol : iIndepFun (fun s ω ↦ Z s i ω - Z s j ω) P)
    (hpair : ∀ s, IndepFun (Z s i) (Z s j) P)
    (hident : ∀ s, IdentDistrib (Z s i) (Z s j) P P)
    (hsub_i : ∀ s, HasCenteredSubexpMGF (Z s i) ν b P)
    (hmap : ∀ s, P.map (fun ω ↦ Z s i ω - Z s j ω) = μΔ) :
    let η := dkwRadius k δ_ks
    let r := Nat.floor (lam * (k : ℝ))
    1 - δ - δ' - δ_ks ≤ P.real {ω |
      (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) -
        (2 * subexpMeanRadius ν b δ k + subexpTailRadius ν b δ' / (k : ℝ)) ≤
      detectionGapAt (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)} := by
  intro η r
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  by_cases hsum1 : 1 ≤ δ + δ' + δ_ks
  · exact le_trans (by linarith) measureReal_nonneg
  push Not at hsum1
  have hmean : ∀ s, P[Z s i] = P[Z s j] := fun s ↦ (hident s).integral_eq
  have hsub_j : ∀ s, HasCenteredSubexpMGF (Z s j) ν b P :=
    fun s ↦ hasCenteredSubexpMGF_of_identDistrib (hident s) (hsub_i s)
  have hT_nn : 0 ≤ subexpTailRadius ν b δ' := subexpTailRadius_nonneg hν hδ'0 hδ'1.le
  have hL_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hE_nn : 0 ≤ 2 * subexpMeanRadius ν b δ k := by
    rw [subexpMeanRadius_def]; positivity
  by_cases hr0 : r = 0
  · have huniv : {ω | (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) -
        (2 * subexpMeanRadius ν b δ k + subexpTailRadius ν b δ' / (k : ℝ)) ≤
        detectionGapAt (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hsum0 : (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ absurd t.2 (by omega)
      rw [hsum0, mul_zero]
      have hTdiv : 0 ≤ subexpTailRadius ν b δ' / (k : ℝ) := div_nonneg hT_nn hkR.le
      linarith [detectionGapAt_nonneg (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)]
    rw [huniv, probReal_univ]; linarith
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hr_lt : r < k := floor_mul_lt (NeZero.pos k) h0.le h1
  have hk2 : 2 ≤ k := by omega
  let θ : ℝ := lam - (r : ℝ) / (k : ℝ)
  have hθ0 : 0 ≤ θ :=
    sub_nonneg.mpr ((div_le_iff₀ hkR).mpr (Nat.floor_le (mul_nonneg h0.le hkR.le)))
  by_cases hθ_eq : θ = 0
  · have hsharp := nonasymptotic_twoToken_detectionGap_bound_sharp i j hij h0 h1 hν hb hδ0 hδ1
      hδks0 hδks1 hpos hmeas_i hmeas_j hcol hpair hmean hsub_i hsub_j hmap
    have hsub : {ω | (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) +
          θ * μΔ.quantile (1 - lam - η) - 2 * subexpMeanRadius ν b δ k ≤
        detectionGapAt (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)} ⊆
        {ω | (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) -
          (2 * subexpMeanRadius ν b δ k + subexpTailRadius ν b δ' / (k : ℝ)) ≤
        detectionGapAt (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hθ_eq, zero_mul, add_zero] at hω
      have : 0 ≤ subexpTailRadius ν b δ' / (k : ℝ) := div_nonneg hT_nn hkR.le
      linarith
    linarith [measureReal_mono (μ := P) hsub]
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_eq)
  let Δ : Fin k → Ω → ℝ := fun s ω ↦ Z s i ω - Z s j ω
  have hΔ_meas : ∀ s, Measurable (Δ s) := fun s ↦ (hmeas_i s).sub (hmeas_j s)
  have hΔ_sym : ∀ s, IdentDistrib (Δ s) (fun ω ↦ -Δ s ω) P P :=
    fun s ↦ identDistrib_neg_diff (hmeas_i s) (hmeas_j s) (hpair s) (hident s)
  let s0 : Fin k := ⟨0, NeZero.pos k⟩
  have hcheb : ∀ {q : ℝ}, 0 < q → q < 1 → -ν / Real.sqrt q ≤ μΔ.quantile q := fun {q} hq0 hq1 ↦
    neg_div_sqrt_le_quantile hν hb hq0 hq1 (hΔ_meas s0) (hΔ_sym s0)
      (fun t ht ↦ mgf_sub_le_exp_sq_of_subexp (hmeas_i s0) (hmeas_j s0) (hpair s0) (hmean s0)
        (hsub_i s0) (hsub_j s0) ht)
      (hmap s0)
  have hsubtail : ∀ {q u : ℝ}, 0 < q → q < 1 → q < u → u < 1 →
      -subexpTailRadius ν b q ≤ μΔ.quantile u := fun {q u} hq0 hq1 hqu hu1 ↦
    neg_subexpTailRadius_le_quantile hν hb hq0 hq1 hqu hu1 (hmeas_i s0) (hmeas_j s0) (hpair s0)
      (hmean s0) (hsub_i s0) (hsub_j s0) (hmap s0)
  have hdkw_pos : ∀ {d : ℝ}, 0 < d → d < 1 → 0 < dkwRadius k d := fun {d} hd0 hd1 ↦ by
    rw [dkwRadius_def]; apply Real.sqrt_pos.mpr
    exact div_pos (Real.log_pos ((one_lt_div hd0).mpr (by linarith))) (by positivity)
  have hdkw_le : ∀ {d₁ d₂ : ℝ}, 0 < d₁ → d₁ ≤ d₂ → d₂ ≤ 1 →
      dkwRadius k d₂ ≤ dkwRadius k d₁ := fun {d₁ d₂} hd₁ h12 hd₂ ↦ by
    have := dkwRadius_sub_ge (k := k) hd₁ h12 hd₂
    have : 0 ≤ (d₂ - d₁) / (2.36 * Real.sqrt (k : ℝ)) := by positivity
    linarith
  by_cases hδ_half : δ < 1 / 2
  · -- Regime 1: DKW at δ₁ = δ_ks + δ' and sharp sub-exponential mean bound at δ.
    let δ₁ : ℝ := δ_ks + δ'
    have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
    have hδ₁_lt1 : δ₁ < 1 := by dsimp [δ₁]; linarith
    let η₁ : ℝ := dkwRadius k δ₁
    let ε₁ : ℝ := subexpSharpMeanRadius ν b δ k
    let B₁ : Set Ω := {ω | η₁ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Δ s ω) : Measure ℝ) μΔ}
    let B₂ : Set Ω := {ω | ε₁ < lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s ω)}
    have hB₁_meas : MeasurableSet B₁ :=
      measurableSet_lt measurable_const
        ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype μΔ).comp
          (measurable_pi_iff.mpr hΔ_meas))
    have hB₂_meas : MeasurableSet B₂ :=
      measurableSet_lt measurable_const
        (measurable_const.mul (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun s _ ↦ hΔ_meas s)))
    have hB₁_le : P.real B₁ ≤ δ₁ := by
      have hdkw := measureReal_kolmogorovSmirnovDist_ge_dkwRadius_le hΔ_meas hcol hmap
        hδ₁_pos (hδ₁_lt1.le.trans one_le_two)
      rw [Fintype.card_fin] at hdkw
      exact (measureReal_mono (show B₁ ⊆ {ω | η₁ ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Δ s ω) : Measure ℝ) μΔ}
        from fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans hdkw
    have hB₂_le : P.real B₂ ≤ δ :=
      (measureReal_mono (show B₂ ⊆ {ω | ε₁ ≤ lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s ω)}
        from fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans
        (measureReal_mean_diff_ge_sharp_le hν hb hδ0 hδ1 h0 h1.le hmeas_i hmeas_j hcol hpair
          hmean hsub_i hsub_j)
    have hgood : (B₁ ∪ B₂)ᶜ ⊆ {ω |
        (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) -
          (2 * subexpMeanRadius ν b δ k + subexpTailRadius ν b δ' / (k : ℝ)) ≤
        detectionGapAt (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)} := by
      intro ω hω
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
      exact shifted_ks_event_bound (fun x s ↦ Z s x ω) i j hij h0 h1 μΔ
        (hdkw_pos hδ₁_pos hδ₁_lt1) (hdkw_le hδks0 (by dsimp [δ₁]; linarith) hδ₁_lt1.le)
        hpos hE_nn (subexpSharpMeanRadius_le_two_mul_meanRadius hν hb hδ0 hδ1) hT_nn
        (not_lt.mp hω.1) (not_lt.mp hω.2) fun hshift ↦
          regime1_caseC_bound hk2 μΔ hν hb hδ0 hδ_half hδ'0 hδ'1 hδks0 hsum1 hpos hr_pos
            hθ_pos hcheb hsubtail hshift
    have hcompl : P.real (B₁ ∪ B₂)ᶜ = 1 - P.real (B₁ ∪ B₂) :=
      probReal_compl_eq_one_sub (hB₁_meas.union hB₂_meas)
    have hbad : P.real (B₁ ∪ B₂) ≤ δ₁ + δ :=
      (measureReal_union_le B₁ B₂).trans (add_le_add hB₁_le hB₂_le)
    have hmono := measureReal_mono (μ := P) hgood
    dsimp [δ₁] at hbad; linarith
  · -- Regime 2: δ ≥ 1/2; symmetry gives P(∑ Δ > 0) ≤ 1/2 and DKW at δ₁ = δ_ks + δ' + δ - 1/2.
    push Not at hδ_half
    let δ₁ : ℝ := δ_ks + δ' + δ - 1 / 2
    have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
    have hδ₁_lt1 : δ₁ < 1 := by dsimp [δ₁]; linarith
    let η₁ : ℝ := dkwRadius k δ₁
    let B₁ : Set Ω := {ω | η₁ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Δ s ω) : Measure ℝ) μΔ}
    let B₂ : Set Ω := {ω | 0 < lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s ω)}
    have hB₁_meas : MeasurableSet B₁ :=
      measurableSet_lt measurable_const
        ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype μΔ).comp
          (measurable_pi_iff.mpr hΔ_meas))
    have hB₂_meas : MeasurableSet B₂ :=
      measurableSet_lt measurable_const
        (measurable_const.mul (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun s _ ↦ hΔ_meas s)))
    have hB₁_le : P.real B₁ ≤ δ₁ := by
      have hdkw := measureReal_kolmogorovSmirnovDist_ge_dkwRadius_le hΔ_meas hcol hmap
        hδ₁_pos (hδ₁_lt1.le.trans one_le_two)
      rw [Fintype.card_fin] at hdkw
      exact (measureReal_mono (show B₁ ⊆ {ω | η₁ ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Δ s ω) : Measure ℝ) μΔ}
        from fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans hdkw
    have hB₂_le : P.real B₂ ≤ 1 / 2 := by
      have hsub : B₂ ⊆ {ω | 0 < ∑ s : Fin k, Δ s ω} := fun ω hω ↦ by
        simp only [B₂, Set.mem_ofPred_eq] at hω ⊢
        have : 0 < lam * (k : ℝ)⁻¹ := by positivity
        nlinarith [show lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s ω) =
          (lam * (k : ℝ)⁻¹) * ∑ s : Fin k, Δ s ω by ring]
      exact (measureReal_mono hsub).trans (measureReal_sum_diff_pos_le_half hΔ_meas hcol hΔ_sym)
    have hgood : (B₁ ∪ B₂)ᶜ ⊆ {ω |
        (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) -
          (2 * subexpMeanRadius ν b δ k + subexpTailRadius ν b δ' / (k : ℝ)) ≤
        detectionGapAt (fun x s ↦ Z s x ω) (spikeDist i j hij lam h0.le h1.le)} := by
      intro ω hω
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
      exact shifted_ks_event_bound (fun x s ↦ Z s x ω) i j hij h0 h1 μΔ
        (hdkw_pos hδ₁_pos hδ₁_lt1) (hdkw_le hδks0 (by dsimp [δ₁]; linarith) hδ₁_lt1.le)
        hpos hE_nn hE_nn hT_nn (not_lt.mp hω.1) (not_lt.mp hω.2) fun hshift ↦
          regime2_caseC_bound hk2 μΔ hν hb hδ_half hδ1 hδ'0 hδks0 hsum1 hpos hr_pos hθ_pos
            hcheb hshift
    have hcompl : P.real (B₁ ∪ B₂)ᶜ = 1 - P.real (B₁ ∪ B₂) :=
      probReal_compl_eq_one_sub (hB₁_meas.union hB₂_meas)
    have hbad : P.real (B₁ ∪ B₂) ≤ δ₁ + 1 / 2 :=
      (measureReal_union_le B₁ B₂).trans (add_le_add hB₁_le hB₂_le)
    have hmono := measureReal_mono (μ := P) hgood
    dsimp [δ₁] at hbad; linarith

/-- **Unconditional finite-$k$ worst-case detection gap lower bound** over a finite vocabulary
`ι` with $|\iota| \ge 2$ and $\lambda \in [1/2, 1)$: combines Claim 1
(`le_worstCaseDetectionGap_iff`) with Massart's tight DKW radius $\eta_k(\delta_{\mathrm{ks}})$
and a union bound across all $|\iota|(|\iota| - 1)$ ordered distinct token pairs. -/
theorem nonasymptotic_worstCaseDetectionGap_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nontrivial ι] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k]
    {μΔ : Measure ℝ} [IsProbabilityMeasure μΔ] {Z : Fin k → ι → Ω → ℝ}
    {lam ν b δ δ_ks : ℝ}
    (hlam : lam ∈ Set.Ico (1 / 2 : ℝ) 1) (hν : 0 < ν) (hb : 0 < b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδks0 : 0 < δ_ks) (hδks1 : δ_ks ≤ 1)
    (hpos : 0 < 1 - lam - dkwRadius k δ_ks)
    (hmeas : ∀ s i, Measurable (Z s i))
    (hcol : iIndepFun (fun s ω i ↦ Z s i ω) P)
    (hpair : ∀ s i j, i ≠ j → IndepFun (Z s i) (Z s j) P)
    (hmean : ∀ s i j, P[Z s i] = P[Z s j])
    (hsub : ∀ s i, HasCenteredSubexpMGF (Z s i) ν b P)
    (hmap : ∀ s i j, i ≠ j → P.map (fun ω ↦ Z s i ω - Z s j ω) = μΔ) :
    let η := dkwRadius k δ_ks
    let r := Nat.floor (lam * (k : ℝ))
    1 - ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) * (δ + δ_ks) ≤
      P.real {ω |
        (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) +
          (lam - (r : ℝ) / (k : ℝ)) * μΔ.quantile (1 - lam - η) -
          2 * subexpMeanRadius ν b δ k ≤
        worstCaseDetectionGap (fun i s ↦ Z s i ω) lam} := by
  classical
  intro η r
  have h0 : 0 < lam := by linarith [hlam.1]
  have h1 : lam < 1 := hlam.2
  let off : Finset (ι × ι) := Finset.offDiag (Finset.univ : Finset ι)
  let B : ι × ι → Set Ω := fun p ↦
    {ω | η < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Z s p.1 ω - Z s p.2 ω) :
        Measure ℝ) μΔ} ∪
    {ω | 2 * subexpMeanRadius ν b δ k <
      lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (Z s p.1 ω - Z s p.2 ω))}
  have hB_meas : ∀ p : ι × ι, MeasurableSet (B p) := fun p ↦
    (measurableSet_lt measurable_const
      ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype μΔ).comp
        (measurable_pi_iff.mpr fun s ↦ (hmeas s p.1).sub (hmeas s p.2)))).union
    (measurableSet_lt measurable_const
      (measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun s _ ↦ (hmeas s p.1).sub (hmeas s p.2)))))
  have hB_le : ∀ p ∈ off, P.real (B p) ≤ δ + δ_ks := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hΔ_meas : ∀ s, Measurable (fun ω ↦ Z s p.1 ω - Z s p.2 ω) :=
      fun s ↦ (hmeas s p.1).sub (hmeas s p.2)
    have hcol_p : iIndepFun (fun s ω ↦ Z s p.1 ω - Z s p.2 ω) P :=
      hcol.comp (fun _ v ↦ v p.1 - v p.2)
        (fun _ ↦ (measurable_pi_apply p.1).sub (measurable_pi_apply p.2))
    have h1_le : P.real {ω | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Z s p.1 ω - Z s p.2 ω) :
          Measure ℝ) μΔ} ≤ δ_ks := by
      have hdkw := measureReal_kolmogorovSmirnovDist_ge_dkwRadius_le hΔ_meas hcol_p
        (fun s ↦ hmap s p.1 p.2 hne) hδks0 (hδks1.trans one_le_two)
      rw [Fintype.card_fin] at hdkw
      exact (measureReal_mono (show {ω | η < kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Z s p.1 ω - Z s p.2 ω) :
            Measure ℝ) μΔ} ⊆ {ω | η ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ Z s p.1 ω - Z s p.2 ω) :
            Measure ℝ) μΔ}
        from fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans hdkw
    have h2_le : P.real {ω | 2 * subexpMeanRadius ν b δ k <
        lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (Z s p.1 ω - Z s p.2 ω))} ≤ δ :=
      (measureReal_mono (show {ω | 2 * subexpMeanRadius ν b δ k <
          lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (Z s p.1 ω - Z s p.2 ω))} ⊆
        {ω | 2 * subexpMeanRadius ν b δ k ≤
          lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (Z s p.1 ω - Z s p.2 ω))}
        from fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans
        (measureReal_mean_diff_ge_le hν hb hδ0 hδ1 h0 h1.le (fun s ↦ hmeas s p.1)
          (fun s ↦ hmeas s p.2) hcol_p (fun s ↦ hpair s p.1 p.2 hne)
          (fun s ↦ hmean s p.1 p.2) (fun s ↦ hsub s p.1) (fun s ↦ hsub s p.2))
    dsimp only [B]
    exact (measureReal_union_le _ _).trans (by linarith)
  have hgood : (⋃ p ∈ off, B p)ᶜ ⊆ {ω |
      (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) +
        (lam - (r : ℝ) / (k : ℝ)) * μΔ.quantile (1 - lam - η) -
        2 * subexpMeanRadius ν b δ k ≤
      worstCaseDetectionGap (fun i s ↦ Z s i ω) lam} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    rw [Set.mem_ofPred_eq, le_worstCaseDetectionGap_iff _ hlam.1 h1.le]
    intro i j hij
    have hnot := hω (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
    rw [Set.mem_union, not_or] at hnot
    exact detectionGapAt_spike_ge_quantile_sum_of_ks_bound_sharp (fun x s ↦ Z s x ω) i j hij
      h0 h1 μΔ (not_lt.mp hnot.1) hpos (not_lt.mp hnot.2)
  have hunion_meas : MeasurableSet (⋃ p ∈ off, B p) :=
    off.measurableSet_biUnion fun p _ ↦ hB_meas p
  have hoff_card : off.card = Fintype.card ι * (Fintype.card ι - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one, ← sq]
  have hbad : P.real (⋃ p ∈ off, B p) ≤
      ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) * (δ + δ_ks) := by
    calc P.real (⋃ p ∈ off, B p)
        ≤ ∑ p ∈ off, P.real (B p) := measureReal_biUnion_finset_le off B
      _ ≤ ∑ _p ∈ off, (δ + δ_ks) := Finset.sum_le_sum hB_le
      _ = ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) * (δ + δ_ks) := by
          rw [Finset.sum_const, nsmul_eq_mul, hoff_card]
  have hcompl : P.real (⋃ p ∈ off, B p)ᶜ = 1 - P.real (⋃ p ∈ off, B p) :=
    probReal_compl_eq_one_sub hunion_meas
  linarith [measureReal_mono (μ := P) hgood]

end NonAsymptoticBounds

end Papers.arxiv_2506_06409
