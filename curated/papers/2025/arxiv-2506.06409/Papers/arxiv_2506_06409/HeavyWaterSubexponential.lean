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

public import PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2506_06409.HeavyWater
public import TauCeti.Probability.Moments.SubExponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Integration

/-!
# HeavyWater Deterministic KS and Sub-Exponential Concentration Bounds

This module provides the deterministic order-statistic / Kolmogorov–Smirnov bounds,
sub-exponential Bernstein/Chernoff tail bounds, and symmetry / second-moment estimates
underlying Remark 1 (`thm:detection-lb`, `appendix.tex:919-953`) of Tsur et al.,
`arXiv:2506.06409v1`.

## Main declarations

- `one_sub_div_le_empiricalCdfOfFintype`, `quantile_le_orderStat_of_ks_le`,
  `quantile_one_sub_lam_le_orderStat_of_ks_le`: deterministic links between descending order
  statistics and population quantiles under a Kolmogorov–Smirnov bound.
- `detectionGapAt_spike_ge_quantile_sum_of_ks_bound`,
  `detectionGapAt_spike_ge_quantile_sum_of_ks_bound_sharp`: deterministic finite-$k$ event
  lower bounds on two-token detection gaps.
- `HasCenteredSubexpMGF`, `hasCenteredSubexpMGF_of_tauCeti`,
  `hasCenteredSubexpMGF_of_hasSubgaussianMGF`: centered $(\nu, b)$-sub-exponential MGF
  condition bridged to `TauCeti.Probability.HasSubexponentialMGF` and `HasSubgaussianMGF`.
- `subexpMeanRadius`, `subexpTailRadius`, `measureReal_avg_diff_ge_le`,
  `measureReal_mean_diff_ge_le`, `measureReal_neg_diff_ge_le`,
  `neg_subexpTailRadius_le_quantile`: exact sub-exponential radii $\varepsilon_k(\delta)$ and
  $t_*(\delta')$ from `appendix.tex:932-935` and their concentration / quantile bounds.

## Source correspondence

- `appendix.tex` Section B.5, Remark 1 / Theorem `thm:detection-lb` (lines 919–953).
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti

/-! ### Deterministic Kolmogorov–Smirnov and order-statistic bounds -/

section DeterministicBounds

/-- For a finite real sample `Δ : Fin k → ℝ` sorted in descending order by `σ`, the empirical CDF
at the $t$-th order statistic `Δ (σ t)` is at least $1 - t / k$ (even in the presence of ties). -/
theorem one_sub_div_le_empiricalCdfOfFintype {k : ℕ} [NeZero k] (Δ : Fin k → ℝ)
    (σ : Fin k ≃ Fin k) (hσ : Antitone (Δ ∘ σ)) (t : Fin k) :
    1 - (t.1 : ℝ) / (k : ℝ) ≤ empiricalCdfOfFintype Δ (Δ (σ t)) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [← empiricalCdfOfFintype_comp_equiv σ Δ, empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hge : ((Finset.univ.filter fun u : Fin k ↦ t.1 ≤ u.1).card : ℝ) ≤
      ∑ u : Fin k, (Set.Iic (Δ (σ t))).indicator (1 : ℝ → ℝ) ((Δ ∘ σ) u) := by
    calc ((Finset.univ.filter fun u : Fin k ↦ t.1 ≤ u.1).card : ℝ)
        = ∑ _u ∈ Finset.univ.filter (fun u : Fin k ↦ t.1 ≤ u.1), (1 : ℝ) := by simp
      _ = ∑ u ∈ Finset.univ.filter (fun u : Fin k ↦ t.1 ≤ u.1),
            (Set.Iic (Δ (σ t))).indicator (1 : ℝ → ℝ) ((Δ ∘ σ) u) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have htu : t ≤ u := Fin.le_def.mpr (Finset.mem_filter.mp hu).2
          have hle : (Δ ∘ σ) u ≤ Δ (σ t) := hσ htu
          rw [Set.indicator_of_mem (Set.mem_Iic.mpr hle), Pi.one_apply]
      _ ≤ ∑ u : Fin k, (Set.Iic (Δ (σ t))).indicator (1 : ℝ → ℝ) ((Δ ∘ σ) u) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hcard : (Finset.univ.filter fun u : Fin k ↦ t.1 ≤ u.1).card = k - t.1 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun u : Fin k ↦ u.1 < t.1)
    rw [Finset.card_univ, Fintype.card_fin, card_filter_fin_lt t.2.le] at hsplit
    have heq : (Finset.univ.filter fun u : Fin k ↦ ¬ u.1 < t.1) =
        Finset.univ.filter fun u : Fin k ↦ t.1 ≤ u.1 := by
      ext u; simp [not_lt]
    rw [heq] at hsplit
    omega
  rw [hcard, Nat.cast_sub t.2.le] at hge
  have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hkR.le)
  have hident : (k : ℝ)⁻¹ * ((k : ℝ) - (t.1 : ℝ)) = 1 - (t.1 : ℝ) / (k : ℝ) := by
    field_simp
  linarith

/-- Under a Kolmogorov–Smirnov bound $D_{\mathrm{KS}}(\hat{P}_\Delta, \mu_\Delta) \le \eta$,
every descending order statistic $\Delta_{\sigma(t)}$ dominates the shifted population quantile
$Q_{\mu_\Delta}(1 - t / k - \eta)$ whenever $1 - t / k - \eta > 0$. -/
theorem quantile_le_orderStat_of_ks_le {k : ℕ} [NeZero k] (Δ : Fin k → ℝ)
    (σ : Fin k ≃ Fin k) (hσ : Antitone (Δ ∘ σ)) (μΔ : Measure ℝ) {η : ℝ}
    (hks : kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype Δ : Measure ℝ) μΔ ≤ η)
    (t : Fin k) (hpos : 0 < 1 - (t.1 : ℝ) / (k : ℝ) - η) :
    μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η) ≤ Δ (σ t) := by
  have habs := (abs_cdf_sub_le_kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype Δ : Measure ℝ) μΔ (Δ (σ t))).trans hks
  have hemp : 1 - (t.1 : ℝ) / (k : ℝ) ≤
      cdf (TauCeti.Probability.empiricalMeasureOfFintype Δ : Measure ℝ) (Δ (σ t)) :=
    one_sub_div_le_empiricalCdfOfFintype Δ σ hσ t
  have hcdf : 1 - (t.1 : ℝ) / (k : ℝ) - η ≤ cdf μΔ (Δ (σ t)) := by
    linarith [(abs_le.mp habs).2]
  rw [Measure.quantile_def]
  exact csInf_le (Measure.bddBelow_setOf_le_cdf μΔ hpos) hcdf

/-- Under $D_{\mathrm{KS}}(\hat{P}_\Delta, \mu_\Delta) \le \eta$ and $0 < 1 - \lambda - \eta$,
the boundary order statistic $\Delta_{\sigma(\lfloor \lambda k \rfloor)}$ dominates
$Q_{\mu_\Delta}(1 - \lambda - \eta)$. -/
theorem quantile_one_sub_lam_le_orderStat_of_ks_le {k : ℕ} [NeZero k] (Δ : Fin k → ℝ)
    (σ : Fin k ≃ Fin k) (hσ : Antitone (Δ ∘ σ)) (μΔ : Measure ℝ)
    {lam η : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (hks : kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype Δ : Measure ℝ) μΔ ≤ η)
    (hpos : 0 < 1 - lam - η) :
    μΔ.quantile (1 - lam - η) ≤
      Δ (σ ⟨Nat.floor (lam * (k : ℝ)), floor_mul_lt (NeZero.pos k) h0 h1⟩) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let r := Nat.floor (lam * (k : ℝ))
  have hr : r < k := floor_mul_lt (NeZero.pos k) h0 h1
  have hr_le : (r : ℝ) / (k : ℝ) ≤ lam :=
    (div_le_iff₀ hkR).mpr (Nat.floor_le (mul_nonneg h0 hkR.le))
  have habs := (abs_cdf_sub_le_kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype Δ : Measure ℝ) μΔ (Δ (σ ⟨r, hr⟩))).trans hks
  have hemp : 1 - (r : ℝ) / (k : ℝ) ≤
      cdf (TauCeti.Probability.empiricalMeasureOfFintype Δ : Measure ℝ) (Δ (σ ⟨r, hr⟩)) :=
    one_sub_div_le_empiricalCdfOfFintype Δ σ hσ ⟨r, hr⟩
  have hcdf : 1 - lam - η ≤ cdf μΔ (Δ (σ ⟨r, hr⟩)) := by
    linarith [(abs_le.mp habs).2]
  rw [Measure.quantile_def]
  exact csInf_le (Measure.bddBelow_setOf_le_cdf μΔ hpos) hcdf

/-- Reindex a filtered sum over `t : Fin k` with `t.1 < r` (`r ≤ k`) as a sum over `Fin r`. -/
lemma sum_filter_fin_lt_eq_sum_fin {k r : ℕ} (hr : r ≤ k) (g : Fin k → ℝ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), g t =
      ∑ u : Fin r, g ⟨u.1, u.2.trans_le hr⟩ := by
  let emb : Fin r ↪ Fin k :=
    ⟨fun u ↦ ⟨u.1, u.2.trans_le hr⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hset : Finset.univ.filter (fun t : Fin k ↦ t.1 < r) = Finset.univ.map emb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
  rw [hset, Finset.sum_map]
  rfl

/-- **Deterministic finite-$k$ event lower bound (`appendix.tex:941-949`,
Remark `thm:detection-lb`)**:
on the event that $D_{\mathrm{KS}}(\hat{P}_\Delta, \mu_\Delta) \le \eta$,
$\lambda \bar{\Delta}_k \le \varepsilon$, and $\Delta_{\sigma(r)} \ge -t_*$, the two-token
detection gap is bounded below by the Riemann sum of shifted population quantiles minus
$\varepsilon + t_* / k$. -/
theorem detectionGapAt_spike_ge_quantile_sum_of_ks_bound {ι : Type*} [Fintype ι]
    {k : ℕ} [NeZero k] (f : ι → Fin k → ℝ) (i j : ι) (hij : i ≠ j)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (μΔ : Measure ℝ) {η ε tStar : ℝ} (htStar : 0 ≤ tStar)
    (σ : Fin k ≃ Fin k) (hσ : Antitone (fun t ↦ f i (σ t) - f j (σ t)))
    (hks : kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ f i s - f j s) : Measure ℝ)
      μΔ ≤ η)
    (hpos : ∀ t : Fin (Nat.floor (lam * (k : ℝ))), 0 < 1 - (t.1 : ℝ) / (k : ℝ) - η)
    (hmean : lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (f i s - f j s)) ≤ ε)
    (htail : -tStar ≤
      f i (σ ⟨Nat.floor (lam * (k : ℝ)), floor_mul_lt (NeZero.pos k) h0.le h1⟩) -
        f j (σ ⟨Nat.floor (lam * (k : ℝ)), floor_mul_lt (NeZero.pos k) h0.le h1⟩)) :
    (k : ℝ)⁻¹ * (∑ t : Fin (Nat.floor (lam * (k : ℝ))),
        μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) - (ε + tStar / (k : ℝ)) ≤
      detectionGapAt f (spikeDist i j hij lam h0.le h1.le) := by
  let Δ : Fin k → ℝ := fun s ↦ f i s - f j s
  let r := Nat.floor (lam * (k : ℝ))
  have hr : r < k := floor_mul_lt (NeZero.pos k) h0.le h1
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [detectionGapAt_spike_eq_sorted_sum f i j hij h0.le h1 σ hσ]
  change (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) -
      (ε + tStar / (k : ℝ)) ≤
    (k : ℝ)⁻¹ * (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), Δ (σ t)) +
      (lam - (r : ℝ) / (k : ℝ)) * Δ (σ ⟨r, hr⟩) - lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s)
  rw [sum_filter_fin_lt_eq_sum_fin hr.le (fun t ↦ Δ (σ t))]
  have hsum_le : ∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η) ≤
      ∑ t : Fin r, Δ (σ ⟨t.1, t.2.trans hr⟩) :=
    Finset.sum_le_sum fun t _ ↦
      quantile_le_orderStat_of_ks_le Δ σ hσ μΔ hks ⟨t.1, t.2.trans hr⟩ (hpos t)
  have hrem0 : 0 ≤ lam - (r : ℝ) / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hkR).mpr (Nat.floor_le (mul_nonneg h0.le hkR.le)))
  have hrem_le : lam - (r : ℝ) / (k : ℝ) ≤ (k : ℝ)⁻¹ := by
    rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hkR]
    linarith [Nat.lt_floor_add_one (lam * (k : ℝ))]
  have hbd_tail : -(tStar / (k : ℝ)) ≤ (lam - (r : ℝ) / (k : ℝ)) * Δ (σ ⟨r, hr⟩) := by
    have h1' : -(tStar / (k : ℝ)) ≤ (lam - (r : ℝ) / (k : ℝ)) * (-tStar) := by
      have := mul_le_mul_of_nonneg_right hrem_le htStar
      rw [inv_mul_eq_div] at this
      linarith
    exact h1'.trans (mul_le_mul_of_nonneg_left htail hrem0)
  have hsum_scaled := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hkR.le)
  linarith

/-- Sharper deterministic finite-$k$ event lower bound: bounds the fractional boundary term
directly by $(\lambda - r/k)\, Q_{\mu_\Delta}(1 - \lambda - \eta)$ using the same KS event,
without requiring an auxiliary lower-tail threshold $t_*$ or an explicit sorting permutation. -/
theorem detectionGapAt_spike_ge_quantile_sum_of_ks_bound_sharp {ι : Type*} [Fintype ι]
    {k : ℕ} [NeZero k] (f : ι → Fin k → ℝ) (i j : ι) (hij : i ≠ j)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (μΔ : Measure ℝ) {η ε : ℝ}
    (hks : kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ f i s - f j s) : Measure ℝ)
      μΔ ≤ η)
    (hpos : 0 < 1 - lam - η)
    (hmean : lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (f i s - f j s)) ≤ ε) :
    (k : ℝ)⁻¹ * (∑ t : Fin (Nat.floor (lam * (k : ℝ))),
        μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) +
      (lam - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ)) * μΔ.quantile (1 - lam - η) - ε ≤
      detectionGapAt f (spikeDist i j hij lam h0.le h1.le) := by
  let Δ : Fin k → ℝ := fun s ↦ f i s - f j s
  let σ : Fin k ≃ Fin k := Tuple.sortDesc Δ
  have hσ : Antitone (Δ ∘ σ) := Tuple.antitone_sortDesc Δ
  let r := Nat.floor (lam * (k : ℝ))
  have hr : r < k := floor_mul_lt (NeZero.pos k) h0.le h1
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [detectionGapAt_spike_eq_sorted_sum f i j hij h0.le h1 σ hσ]
  change (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η)) +
      (lam - (r : ℝ) / (k : ℝ)) * μΔ.quantile (1 - lam - η) - ε ≤
    (k : ℝ)⁻¹ * (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), Δ (σ t)) +
      (lam - (r : ℝ) / (k : ℝ)) * Δ (σ ⟨r, hr⟩) - lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s)
  rw [sum_filter_fin_lt_eq_sum_fin hr.le (fun t ↦ Δ (σ t))]
  have hrem0 : 0 ≤ lam - (r : ℝ) / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hkR).mpr (Nat.floor_le (mul_nonneg h0.le hkR.le)))
  have hsum_le : ∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η) ≤
      ∑ t : Fin r, Δ (σ ⟨t.1, t.2.trans hr⟩) := by
    refine Finset.sum_le_sum fun t _ ↦
      quantile_le_orderStat_of_ks_le Δ σ hσ μΔ hks ⟨t.1, t.2.trans hr⟩ ?_
    have ht_le : (t.1 : ℝ) / (k : ℝ) ≤ (r : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr t.2.le) hkR.le
    linarith
  have hbd_tail : (lam - (r : ℝ) / (k : ℝ)) * μΔ.quantile (1 - lam - η) ≤
      (lam - (r : ℝ) / (k : ℝ)) * Δ (σ ⟨r, hr⟩) :=
    mul_le_mul_of_nonneg_left
      (quantile_one_sub_lam_le_orderStat_of_ks_le Δ σ hσ μΔ h0.le h1 hks hpos) hrem0
  have hsum_scaled := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hkR.le)
  linarith

end DeterministicBounds

/-! ### Sub-exponential Bernstein / Chernoff concentration bounds -/

section SubExponentialBounds

/-- Centered $(\nu, b)$-sub-exponential moment-generating function condition
(`appendix.tex:930-935`): for all $|t| \le b^{-1}$, $\exp(t(X - \mathbb{E}[X]))$ is integrable
and $\mathbb{E}[\exp(t(X - \mathbb{E}[X]))] \le \exp(\nu^2 t^2 / 2)$. -/
def HasCenteredSubexpMGF {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (ν b : ℝ) (P : Measure Ω) :
    Prop :=
  ∀ t : ℝ, |t| ≤ b⁻¹ →
    Integrable (fun ω ↦ Real.exp (t * (X ω - P[X]))) P ∧
      mgf (fun ω ↦ X ω - P[X]) P t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2)

lemma hasCenteredSubexpMGF_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (ν b : ℝ)
    (P : Measure Ω) :
    HasCenteredSubexpMGF X ν b P ↔
      ∀ t : ℝ, |t| ≤ b⁻¹ →
        Integrable (fun ω ↦ Real.exp (t * (X ω - P[X]))) P ∧
          mgf (fun ω ↦ X ω - P[X]) P t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) := Iff.rfl

/-- Bridge from `TauCeti.Probability.HasSubexponentialMGF`: parameter $K$ corresponds to
$\nu = \sqrt{2} K$ and $b = K$. -/
theorem hasCenteredSubexpMGF_of_tauCeti {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ}
    (h : TauCeti.Probability.HasSubexponentialMGF X K P) :
    HasCenteredSubexpMGF X (Real.sqrt 2 * K) K P := fun t ht ↦ by
  refine ⟨h.integrable_exp_mul_centered t ht, (h.centered_mgf_le t ht).trans_eq ?_⟩
  congr 1
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  ring

/-- Bridge from `ProbabilityTheory.HasSubgaussianMGF`: any centered sub-Gaussian variable with
variance proxy $c$ satisfies `HasCenteredSubexpMGF` with $\nu = \sqrt{c}$ and any $b > 0$. -/
theorem hasCenteredSubexpMGF_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF (fun ω ↦ X ω - P[X]) c P) (b : ℝ) :
    HasCenteredSubexpMGF X (Real.sqrt (c : ℝ)) b P := fun t _ ↦ by
  refine ⟨h.integrable_exp_mul t, (h.mgf_le t).trans_eq ?_⟩
  rw [Real.sq_sqrt c.coe_nonneg]

/-- Sub-exponential mean-deviation radius $\varepsilon_k(\delta)$ from `appendix.tex:932-933`. -/
noncomputable def subexpMeanRadius (ν b δ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * ν ^ 2 * Real.log (1 / δ) / (k : ℝ)) + b * Real.log (1 / δ) / (k : ℝ)

lemma subexpMeanRadius_def (ν b δ : ℝ) (k : ℕ) :
    subexpMeanRadius ν b δ k =
      Real.sqrt (2 * ν ^ 2 * Real.log (1 / δ) / (k : ℝ)) + b * Real.log (1 / δ) / (k : ℝ) := rfl

/-- Sub-exponential single-variable lower-tail radius $t_*(\delta')$ from
`appendix.tex:934-935`. -/
noncomputable def subexpTailRadius (ν b δ : ℝ) : ℝ :=
  max (2 * ν * Real.sqrt (Real.log (1 / δ))) (2 * b * Real.log (1 / δ))

lemma subexpTailRadius_def (ν b δ : ℝ) :
    subexpTailRadius ν b δ =
      max (2 * ν * Real.sqrt (Real.log (1 / δ))) (2 * b * Real.log (1 / δ)) := rfl

lemma subexpTailRadius_nonneg {ν b δ : ℝ} (hν : 0 < ν) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ subexpTailRadius ν b δ := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  exact le_trans (by positivity) (le_max_left _ _)

private lemma measureReal_ge_le_of_mgf_le_exp_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {V b u : ℝ} (hV : 0 < V) (hb : 0 < b) (hu : 0 ≤ u)
    (hint : ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ → Integrable (fun ω ↦ Real.exp (t * Y ω)) P)
    (hmgf : ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ → mgf Y P t ≤ Real.exp (V * t ^ 2)) :
    P.real {ω | u ≤ Y ω} ≤ Real.exp (-min (u ^ 2 / (4 * V)) (u / (2 * b))) := by
  let t : ℝ := min (u / (2 * V)) b⁻¹
  have ht0 : 0 ≤ t := le_min (by positivity) (by positivity)
  have htb : t ≤ b⁻¹ := min_le_right _ _
  have hch : P.real {ω | u ≤ Y ω} ≤ Real.exp (-t * u + V * t ^ 2) := by
    calc P.real {ω | u ≤ Y ω}
        ≤ Real.exp (-t * u) * mgf Y P t := measure_ge_le_exp_mul_mgf u ht0 (hint t ht0 htb)
      _ ≤ Real.exp (-t * u) * Real.exp (V * t ^ 2) :=
          mul_le_mul_of_nonneg_left (hmgf t ht0 htb) (Real.exp_pos _).le
      _ = Real.exp (-t * u + V * t ^ 2) := (Real.exp_add _ _).symm
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  rcases le_total (u / (2 * V)) b⁻¹ with hle | hge
  · have ht_eq : t = u / (2 * V) := min_eq_left hle
    have hquad : -t * u + V * t ^ 2 = -(u ^ 2 / (4 * V)) := by
      rw [ht_eq]; field_simp; ring
    rw [hquad]
    exact neg_le_neg (min_le_left _ _)
  · have ht_eq : t = b⁻¹ := min_eq_right hge
    have hVle : V * b⁻¹ ≤ u / 2 := by
      have := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 * V)
      have hsimp : 2 * V * (u / (2 * V)) = u := by field_simp
      linarith
    have hquad : -t * u + V * t ^ 2 ≤ -(u / (2 * b)) := by
      rw [ht_eq]
      have hmul : V * b⁻¹ ^ 2 ≤ (u / 2) * b⁻¹ := by
        calc V * b⁻¹ ^ 2 = (V * b⁻¹) * b⁻¹ := by ring
          _ ≤ (u / 2) * b⁻¹ := mul_le_mul_of_nonneg_right hVle (by positivity)
      have hsimp : -b⁻¹ * u + u / 2 * b⁻¹ = -(u / (2 * b)) := by field_simp; ring
      linarith
    exact hquad.trans (neg_le_neg (min_le_right _ _))

/-- If independent measurable variables `f₁` and `f₂` have equal mean and centered
$(\nu, b)$-sub-exponential MGFs, their difference `f₁ - f₂` has exponential moments bounded by
$\exp(\nu^2 t^2)$ for all $|t| \le b^{-1}$. -/
theorem mgf_sub_le_exp_sq_of_subexp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : Ω → ℝ} {ν b : ℝ} (hm₁ : Measurable f₁) (hm₂ : Measurable f₂)
    (hindep : IndepFun f₁ f₂ P) (hmean : P[f₁] = P[f₂])
    (h₁ : HasCenteredSubexpMGF f₁ ν b P) (h₂ : HasCenteredSubexpMGF f₂ ν b P)
    {t : ℝ} (ht : |t| ≤ b⁻¹) :
    Integrable (fun ω ↦ Real.exp (t * (f₁ ω - f₂ ω))) P ∧
      mgf (fun ω ↦ f₁ ω - f₂ ω) P t ≤ Real.exp (ν ^ 2 * t ^ 2) := by
  let X₁ : Ω → ℝ := fun ω ↦ f₁ ω - P[f₁]
  let X₂ : Ω → ℝ := fun ω ↦ f₂ ω - P[f₂]
  have hsub_eq : (fun ω ↦ f₁ ω - f₂ ω) = X₁ + (-X₂) := by
    funext ω; simp only [Pi.add_apply, Pi.neg_apply, X₁, X₂, hmean]; ring
  have h1 := h₁ t ht
  have h2 := h₂ (-t) (by simpa [abs_neg] using ht)
  have hind_exp : IndepFun (fun ω ↦ Real.exp (t * X₁ ω)) (fun ω ↦ Real.exp ((-t) * X₂ ω)) P :=
    hindep.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.sub
        measurable_const))))
      ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.sub
        measurable_const))))
  have hint : Integrable (fun ω ↦ Real.exp (t * (f₁ ω - f₂ ω))) P := by
    have hmul : (fun ω ↦ Real.exp (t * (f₁ ω - f₂ ω))) =
        (fun ω ↦ Real.exp (t * X₁ ω)) * (fun ω ↦ Real.exp ((-t) * X₂ ω)) := by
      funext ω
      simp only [Pi.mul_apply, ← Real.exp_add, X₁, X₂, hmean]
      congr 1; ring
    rw [hmul]
    exact hind_exp.integrable_mul h1.1 h2.1
  have hindX : IndepFun X₁ (-X₂) P :=
    hindep.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const).neg
  have hmgf : mgf (fun ω ↦ f₁ ω - f₂ ω) P t ≤ Real.exp (ν ^ 2 * t ^ 2) := by
    rw [hsub_eq, hindX.mgf_add' (hm₁.sub measurable_const).aestronglyMeasurable
      (hm₂.sub measurable_const).neg.aestronglyMeasurable, mgf_neg]
    calc mgf X₁ P t * mgf X₂ P (-t)
        ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) * Real.exp (ν ^ 2 * (-t) ^ 2 / 2) :=
          mul_le_mul h1.2 h2.2 mgf_nonneg (Real.exp_pos _).le
      _ = Real.exp (ν ^ 2 * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  exact ⟨hint, hmgf⟩

/-- Exact sub-exponential upper tail bound for the empirical mean difference
$k^{-1} \sum_{s} (f_1(s) - f_2(s))$ (`appendix.tex:932-933`). -/
theorem measureReal_avg_diff_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} [NeZero k] {f₁ f₂ : Fin k → Ω → ℝ} {ν b δ : ℝ}
    (hν : 0 < ν) (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm₁ : ∀ s, Measurable (f₁ s)) (hm₂ : ∀ s, Measurable (f₂ s))
    (hcol : iIndepFun (fun s ω ↦ f₁ s ω - f₂ s ω) P)
    (hpair : ∀ s, IndepFun (f₁ s) (f₂ s) P)
    (hmean : ∀ s, P[f₁ s] = P[f₂ s])
    (h₁ : ∀ s, HasCenteredSubexpMGF (f₁ s) ν b P)
    (h₂ : ∀ s, HasCenteredSubexpMGF (f₂ s) ν b P) :
    P.real {ω | 2 * subexpMeanRadius ν b δ k ≤ (k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω)} ≤
      δ := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let L : ℝ := Real.log (1 / δ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let ε : ℝ := subexpMeanRadius ν b δ k
  have hε0 : 0 ≤ ε := add_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hset : {ω | 2 * ε ≤ (k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω)} =
      {ω | 2 * (k : ℝ) * ε ≤ ∑ s : Fin k, (f₁ s ω - f₂ s ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← div_eq_inv_mul, le_div_iff₀ hkR]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hsub : ∀ s : Fin k, ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * (f₁ s ω - f₂ s ω))) P ∧
        mgf (fun ω ↦ f₁ s ω - f₂ s ω) P t ≤ Real.exp (ν ^ 2 * t ^ 2) := fun s t ht0 htb ↦
    mgf_sub_le_exp_sq_of_subexp (hm₁ s) (hm₂ s) (hpair s) (hmean s) (h₁ s) (h₂ s)
      (by rwa [abs_of_nonneg ht0])
  have hsum_int : ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * ∑ s : Fin k, (f₁ s ω - f₂ s ω))) P := fun t ht0 htb ↦
    hcol.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ)
      (fun s _ ↦ ((hm₁ s).sub (hm₂ s)).aemeasurable)
      (fun s _ ↦ (hsub s t ht0 htb).1)
  have hsum_mgf : ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ →
      mgf (fun ω ↦ ∑ s : Fin k, (f₁ s ω - f₂ s ω)) P t ≤ Real.exp ((k : ℝ) * ν ^ 2 * t ^ 2) :=
    fun t ht0 htb ↦ by
      rw [hcol.mgf_sum_of_aemeasurable (s := Finset.univ)
        (fun s _ ↦ ((hm₁ s).sub (hm₂ s)).aemeasurable)]
      calc ∏ s : Fin k, mgf (fun ω ↦ f₁ s ω - f₂ s ω) P t
          ≤ ∏ _s : Fin k, Real.exp (ν ^ 2 * t ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun s _ ↦ (hsub s t ht0 htb).2
        _ = Real.exp ((k : ℝ) * ν ^ 2 * t ^ 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; ring
  have hch := measureReal_ge_le_of_mgf_le_exp_sq (V := (k : ℝ) * ν ^ 2) (b := b)
    (u := 2 * (k : ℝ) * ε) (by positivity) hb (by positivity) hsum_int hsum_mgf
  refine hch.trans ?_
  have h1 : L ≤ (2 * (k : ℝ) * ε) ^ 2 / (4 * ((k : ℝ) * ν ^ 2)) := by
    have hge : Real.sqrt (2 * ν ^ 2 * L / (k : ℝ)) ≤ ε := by
      dsimp only [ε, subexpMeanRadius, L]
      linarith [show (0 : ℝ) ≤ b * L / (k : ℝ) by positivity]
    have hsq : 2 * ν ^ 2 * L / (k : ℝ) ≤ ε ^ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * ν ^ 2 * L / (k : ℝ))]) hge
      rwa [Real.sq_sqrt (by positivity)] at this
    have hsimp : (2 * (k : ℝ) * ε) ^ 2 / (4 * ((k : ℝ) * ν ^ 2)) = (k : ℝ) * ε ^ 2 / ν ^ 2 := by
      field_simp; ring
    rw [hsimp, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsq hkR.le
    have hcancel : (k : ℝ) * (2 * ν ^ 2 * L / (k : ℝ)) = 2 * ν ^ 2 * L := by field_simp
    nlinarith [sq_pos_of_pos hν]
  have h2 : L ≤ 2 * (k : ℝ) * ε / (2 * b) := by
    have hge : b * L / (k : ℝ) ≤ ε := by
      dsimp only [ε, subexpMeanRadius, L]
      linarith [Real.sqrt_nonneg (2 * ν ^ 2 * L / (k : ℝ))]
    have hsimp : 2 * (k : ℝ) * ε / (2 * b) = (k : ℝ) * ε / b := by field_simp
    rw [hsimp, le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_left hge hkR.le
    have hcancel : (k : ℝ) * (b * L / (k : ℝ)) = b * L := by field_simp
    linarith
  have hexp_le : Real.exp (-min ((2 * (k : ℝ) * ε) ^ 2 / (4 * ((k : ℝ) * ν ^ 2)))
      (2 * (k : ℝ) * ε / (2 * b))) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_min h1 h2))
  refine hexp_le.trans_eq ?_
  rw [show -L = Real.log δ by simp [L, one_div, Real.log_inv], Real.exp_log hδ0]

/-- Exact sub-exponential upper tail bound for $\lambda \bar{\Delta}_k$ with
$\lambda \in (0, 1]$ (`appendix.tex:932-933`). -/
theorem measureReal_mean_diff_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} [NeZero k] {f₁ f₂ : Fin k → Ω → ℝ} {ν b δ lam : ℝ}
    (hν : 0 < ν) (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hm₁ : ∀ s, Measurable (f₁ s)) (hm₂ : ∀ s, Measurable (f₂ s))
    (hcol : iIndepFun (fun s ω ↦ f₁ s ω - f₂ s ω) P)
    (hpair : ∀ s, IndepFun (f₁ s) (f₂ s) P)
    (hmean : ∀ s, P[f₁ s] = P[f₂ s])
    (h₁ : ∀ s, HasCenteredSubexpMGF (f₁ s) ν b P)
    (h₂ : ∀ s, HasCenteredSubexpMGF (f₂ s) ν b P) :
    P.real {ω | 2 * subexpMeanRadius ν b δ k ≤
        lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω))} ≤ δ := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hL : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hε_pos : 0 < 2 * subexpMeanRadius ν b δ k := by
    dsimp only [subexpMeanRadius]
    have : 0 < b * Real.log (1 / δ) / (k : ℝ) := by positivity
    linarith [Real.sqrt_nonneg (2 * ν ^ 2 * Real.log (1 / δ) / (k : ℝ))]
  have hsub : {ω | 2 * subexpMeanRadius ν b δ k ≤
        lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω))} ⊆
      {ω | 2 * subexpMeanRadius ν b δ k ≤ (k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hm_pos : 0 < (k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω) := by nlinarith
    nlinarith
  exact (measureReal_mono hsub).trans
    (measureReal_avg_diff_ge_le hν hb hδ0 hδ1 hm₁ hm₂ hcol hpair hmean h₁ h₂)

/-- Exact single-sample sub-exponential lower tail bound at `subexpTailRadius ν b δ`
(`appendix.tex:934-935`). -/
theorem measureReal_neg_diff_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f₁ f₂ : Ω → ℝ} {ν b δ : ℝ}
    (hν : 0 < ν) (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm₁ : Measurable f₁) (hm₂ : Measurable f₂)
    (hpair : IndepFun f₁ f₂ P) (hmean : P[f₁] = P[f₂])
    (h₁ : HasCenteredSubexpMGF f₁ ν b P) (h₂ : HasCenteredSubexpMGF f₂ ν b P) :
    P.real {ω | subexpTailRadius ν b δ ≤ -(f₁ ω - f₂ ω)} ≤ δ := by
  let L : ℝ := Real.log (1 / δ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hneg : {ω | subexpTailRadius ν b δ ≤ -(f₁ ω - f₂ ω)} =
      {ω | subexpTailRadius ν b δ ≤ f₂ ω - f₁ ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hneg]
  have hsub : ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * (f₂ ω - f₁ ω))) P ∧
        mgf (fun ω ↦ f₂ ω - f₁ ω) P t ≤ Real.exp (ν ^ 2 * t ^ 2) := fun t ht0 htb ↦
    mgf_sub_le_exp_sq_of_subexp hm₂ hm₁ hpair.symm hmean.symm h₂ h₁ (by rwa [abs_of_nonneg ht0])
  have hch := measureReal_ge_le_of_mgf_le_exp_sq (V := ν ^ 2) (b := b)
    (u := subexpTailRadius ν b δ) (sq_pos_of_pos hν) hb
    (subexpTailRadius_nonneg hν hδ0 hδ1.le) (fun t ht0 htb ↦ (hsub t ht0 htb).1)
    (fun t ht0 htb ↦ (hsub t ht0 htb).2)
  refine hch.trans ?_
  have h1 : L ≤ subexpTailRadius ν b δ ^ 2 / (4 * ν ^ 2) := by
    have hge : 2 * ν * Real.sqrt L ≤ subexpTailRadius ν b δ := le_max_left _ _
    have hsq : (2 * ν * Real.sqrt L) ^ 2 ≤ subexpTailRadius ν b δ ^ 2 :=
      sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * ν * Real.sqrt L by positivity]) hge
    have hsq' : (2 * ν * Real.sqrt L) ^ 2 = 4 * ν ^ 2 * L := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hL.le]; ring
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : L ≤ subexpTailRadius ν b δ / (2 * b) := by
    have hge : 2 * b * L ≤ subexpTailRadius ν b δ := le_max_right _ _
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact (Real.exp_le_exp.mpr (neg_le_neg (le_min h1 h2))).trans_eq (by
    rw [show -L = Real.log δ by simp [L, one_div, Real.log_inv], Real.exp_log hδ0])

/-- If $\Delta = f_1 - f_2$ has law $\mu_\Delta$ and satisfies the sub-exponential hypotheses, then
$-t_*(\delta') \le Q_{\mu_\Delta}(u)$ for every level $u \in (\delta', 1)$. -/
theorem neg_subexpTailRadius_le_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μΔ : Measure ℝ} {f₁ f₂ : Ω → ℝ} {ν b δ' u : ℝ}
    (hν : 0 < ν) (hb : 0 < b) (hδ0 : 0 < δ') (hδ1 : δ' < 1) (hδu : δ' < u) (hu1 : u < 1)
    (hm₁ : Measurable f₁) (hm₂ : Measurable f₂)
    (hpair : IndepFun f₁ f₂ P) (hmean : P[f₁] = P[f₂])
    (h₁ : HasCenteredSubexpMGF f₁ ν b P) (h₂ : HasCenteredSubexpMGF f₂ ν b P)
    (hmap : P.map (fun ω ↦ f₁ ω - f₂ ω) = μΔ) :
    -subexpTailRadius ν b δ' ≤ μΔ.quantile u := by
  have hm_sub : Measurable (fun ω ↦ f₁ ω - f₂ ω) := hm₁.sub hm₂
  have : IsProbabilityMeasure μΔ :=
    hmap ▸ (Measure.isProbabilityMeasure_map_iff hm_sub.aemeasurable).mpr inferInstance
  have htail := measureReal_neg_diff_ge_le hν hb hδ0 hδ1 hm₁ hm₂ hpair hmean h₁ h₂
  have hcdf_eq : cdf μΔ (-subexpTailRadius ν b δ') =
      P.real {ω | subexpTailRadius ν b δ' ≤ -(f₁ ω - f₂ ω)} := by
    rw [cdf_eq_real, ← hmap, map_measureReal_apply hm_sub measurableSet_Iic]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hlt : cdf μΔ (-subexpTailRadius ν b δ') < u := by linarith
  by_contra hnot
  push Not at hnot
  have hle : u ≤ cdf μΔ (-subexpTailRadius ν b δ') :=
    (Measure.quantile_le_iff μΔ (hδ0.trans hδu) hu1).mp hnot.le
  linarith

end SubExponentialBounds

/-! ### Symmetry, second-moment Chebyshev, and sharp mean-tail estimates -/

section SymmetryAndMoments

/-- Monotonicity of `Measure.quantile` on `(0, 1)`. -/
lemma quantile_mono_Ioo (μ : Measure ℝ) {s t : ℝ} (hs0 : 0 < s) (ht1 : t < 1)
    (hst : s ≤ t) : μ.quantile s ≤ μ.quantile t := by
  have hs1 : s < 1 := hst.trans_lt ht1
  have ht0 : 0 < t := hs0.trans_le hst
  exact (Measure.quantile_le_iff μ hs0 hs1).mpr
    (hst.trans ((Measure.quantile_le_iff μ ht0 ht1).mp le_rfl))

/-- Transfer `HasCenteredSubexpMGF` across identically distributed random variables. -/
lemma hasCenteredSubexpMGF_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {ν b : ℝ} (hident : IdentDistrib X Y P P)
    (hX : HasCenteredSubexpMGF X ν b P) : HasCenteredSubexpMGF Y ν b P := fun t ht ↦ by
  have hmean : P[X] = P[Y] := hident.integral_eq
  have hcomp : IdentDistrib (fun ω ↦ Real.exp (t * (X ω - P[X])))
      (fun ω ↦ Real.exp (t * (Y ω - P[Y]))) P P := by
    rw [← hmean]
    exact hident.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.sub measurable_const)))
  obtain ⟨hintX, hmgfX⟩ := hX t ht
  refine ⟨hcomp.integrable_iff.mp hintX, ?_⟩
  have heq : mgf (fun ω ↦ X ω - P[X]) P t = mgf (fun ω ↦ Y ω - P[Y]) P t := by
    simpa only [mgf] using hcomp.integral_eq
  rwa [← heq]

/-- The difference `X - Y` of two independent identically distributed variables is symmetric. -/
lemma identDistrib_neg_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hpair : IndepFun X Y P) (hident : IdentDistrib X Y P P) :
    IdentDistrib (fun ω ↦ X ω - Y ω) (fun ω ↦ -(X ω - Y ω)) P P := by
  have hmap_prod : P.map (fun ω ↦ (X ω, Y ω)) = P.map (fun ω ↦ (Y ω, X ω)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hpair,
      (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).mp hpair.symm,
      hident.map_eq]
  have hsub_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  have hmap : P.map (fun ω ↦ X ω - Y ω) = P.map (fun ω ↦ -(X ω - Y ω)) := by
    have h1 : P.map (fun ω ↦ X ω - Y ω) = (P.map (fun ω ↦ (X ω, Y ω))).map (fun p ↦ p.1 - p.2) :=
      (Measure.map_map hsub_meas (hX.prodMk hY)).symm
    have h2 : P.map (fun ω ↦ -(X ω - Y ω)) =
        (P.map (fun ω ↦ (Y ω, X ω))).map (fun p ↦ p.1 - p.2) := by
      rw [Measure.map_map hsub_meas (hY.prodMk hX)]
      congr 1; funext ω; dsimp; ring
    rw [h1, h2, hmap_prod]
  exact ⟨(hX.sub hY).aemeasurable, (hX.sub hY).neg.aemeasurable, hmap⟩

/-- A sum of independent symmetric real random variables is positive with probability at most
$1/2$. -/
lemma measureReal_sum_diff_pos_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Δ : Fin k → Ω → ℝ}
    (hmeas : ∀ s, Measurable (Δ s)) (hcol : iIndepFun Δ P)
    (hsym : ∀ s, IdentDistrib (Δ s) (fun ω ↦ -Δ s ω) P P) :
    P.real {ω | 0 < ∑ s : Fin k, Δ s ω} ≤ 1 / 2 := by
  let Δneg : Fin k → Ω → ℝ := fun s ω ↦ -Δ s ω
  have hΔneg_meas : ∀ s, Measurable (Δneg s) := fun s ↦ (hmeas s).neg
  have hcol_neg : iIndepFun Δneg P := hcol.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hmap_vec : P.map (fun ω s ↦ Δ s ω) = P.map (fun ω s ↦ Δneg s ω) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun s ↦ (hmeas s).aemeasurable).mp hcol,
      (iIndepFun_iff_map_fun_eq_pi_map fun s ↦ (hΔneg_meas s).aemeasurable).mp hcol_neg]
    congr 1; funext s; exact (hsym s).map_eq
  let S : Ω → ℝ := fun ω ↦ ∑ s : Fin k, Δ s ω
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun s _ ↦ hmeas s
  have hsum_meas : Measurable (fun v : Fin k → ℝ ↦ ∑ s : Fin k, v s) :=
    Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s
  have hmap_S : P.map S = P.map (fun ω ↦ -S ω) := by
    have h1 : P.map S = (P.map (fun ω s ↦ Δ s ω)).map (fun v ↦ ∑ s : Fin k, v s) :=
      (Measure.map_map hsum_meas (measurable_pi_iff.mpr hmeas)).symm
    have h2 : P.map (fun ω ↦ -S ω) =
        (P.map (fun ω s ↦ Δneg s ω)).map (fun v ↦ ∑ s : Fin k, v s) := by
      rw [Measure.map_map hsum_meas (measurable_pi_iff.mpr hΔneg_meas)]
      congr 1; funext ω; dsimp [S, Δneg]; rw [Finset.sum_neg_distrib]
    rw [h1, h2, hmap_vec]
  have heq : P.real {ω | 0 < S ω} = P.real {ω | S ω < 0} := by
    have h1 := map_measureReal_apply (μ := P) hS_meas (s := Ioi (0 : ℝ)) measurableSet_Ioi
    have h2 := map_measureReal_apply (μ := P) hS_meas.neg (s := Ioi (0 : ℝ)) measurableSet_Ioi
    rw [hmap_S] at h1
    have hpre1 : S ⁻¹' Ioi 0 = {ω | 0 < S ω} := rfl
    have hpre2 : (fun ω ↦ -S ω) ⁻¹' Ioi 0 = {ω | S ω < 0} := by
      ext ω; simp [Set.mem_preimage, Set.mem_Ioi]
    rw [← hpre1, ← hpre2, ← h1]
    exact h2
  have hdisj : Disjoint {ω | 0 < S ω} {ω | S ω < 0} :=
    Set.disjoint_left.mpr fun ω (h1 : 0 < S ω) (h2 : S ω < 0) ↦ lt_asymm h1 h2
  have hunion : P.real {ω | 0 < S ω} + P.real {ω | S ω < 0} =
      P.real ({ω | 0 < S ω} ∪ {ω | S ω < 0}) :=
    (measureReal_union hdisj (measurableSet_lt hS_meas measurable_const)).symm
  have hle1 : P.real ({ω | 0 < S ω} ∪ {ω | S ω < 0}) ≤ 1 := by
    calc P.real ({ω | 0 < S ω} ∪ {ω | S ω < 0})
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  linarith

private lemma two_add_sq_le_exp_add_exp_neg (x : ℝ) :
    2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  suffices h : ∀ u : ℝ, 0 ≤ u → 2 + u ^ 2 ≤ Real.exp u + Real.exp (-u) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [neg_sq, add_comm] using h (-x) (neg_nonneg.mpr hx)
  intro u hu
  let g : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - 2 - t ^ 2
  let g' : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hexp_neg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    convert (hasDerivAt_neg t).exp using 1; ring
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1; ring
    convert ((h1.add (hexp_neg t)).sub_const 2).sub h3 using 1
  have hg' : ∀ t : ℝ, HasDerivAt g' (Real.exp t + Real.exp (-t) - 2) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    convert (h1.sub (hexp_neg t)).sub h3 using 1; ring
  have hg'_mono : MonotoneOn g' (Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by
        rw [(hg' t).deriv]
        have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
        have hmul : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        have hsq1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hsq2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith
  have hg_mono : MonotoneOn g (Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg t).deriv]
        have h0 : g' 0 = 0 := by simp [g']
        linarith [hg'_mono (left_mem_Icc.mpr hu) (Ioo_subset_Icc_self ht) ht.1.le]
  have h0 : g 0 = 0 := by dsimp [g]; norm_num
  have hge := hg_mono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  dsimp only [g] at hge h0
  linarith

private lemma second_moment_diff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {ν b : ℝ} (hb : 0 < b)
    (hY : Measurable Y)
    (hmgf : ∀ t : ℝ, |t| ≤ b⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
        mgf Y P t ≤ Real.exp (ν ^ 2 * t ^ 2)) :
    Integrable (fun ω ↦ Y ω ^ 2) P ∧ ∫ ω, Y ω ^ 2 ∂P ≤ 2 * ν ^ 2 := by
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  have hpos_int : Integrable (fun ω ↦ Real.exp (b⁻¹ * Y ω)) P :=
    (hmgf b⁻¹ (by rw [abs_of_pos hb_inv])).1
  have hneg_int : Integrable (fun ω ↦ Real.exp ((-b⁻¹) * Y ω)) P :=
    (hmgf (-b⁻¹) (by rw [abs_neg, abs_of_pos hb_inv])).1
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    have hdom : Integrable (fun ω ↦
        (b ^ 2) * (Real.exp (b⁻¹ * Y ω) + Real.exp ((-b⁻¹) * Y ω))) P :=
      (hpos_int.add hneg_int).const_mul (b ^ 2)
    refine hdom.mono' (hY.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hpt := two_add_sq_le_exp_add_exp_neg (b⁻¹ * Y ω)
    have hneg : -(b⁻¹ * Y ω) = (-b⁻¹) * Y ω := by ring
    rw [hneg] at hpt
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg b)
    have hsimp : b ^ 2 * (2 + (b⁻¹ * Y ω) ^ 2) = 2 * b ^ 2 + Y ω ^ 2 := by field_simp
    nlinarith [sq_nonneg b]
  refine ⟨hY2_int, ?_⟩
  have hbound : ∀ t : ℝ, 0 < t → t ≤ b⁻¹ →
      ∫ ω, Y ω ^ 2 ∂P ≤ 2 * ((Real.exp (ν ^ 2 * t ^ 2) - 1) / t ^ 2) := fun t ht0 htb ↦ by
    have h1 := hmgf t (by rwa [abs_of_pos ht0])
    have h2 := hmgf (-t) (by rwa [abs_neg, abs_of_pos ht0])
    have hpt : ∀ ω, 2 + t ^ 2 * Y ω ^ 2 ≤
        ((fun ω ↦ Real.exp (t * Y ω)) + (fun ω ↦ Real.exp ((-t) * Y ω))) ω := fun ω ↦ by
      have := two_add_sq_le_exp_add_exp_neg (t * Y ω)
      have hneg : -(t * Y ω) = (-t) * Y ω := by ring
      rw [hneg] at this; dsimp; nlinarith
    have hint_l : Integrable (fun ω ↦ 2 + t ^ 2 * Y ω ^ 2) P :=
      (integrable_const 2).add (hY2_int.const_mul (t ^ 2))
    have hmono := integral_mono hint_l (h1.1.add h2.1) hpt
    rw [integral_add (integrable_const 2) (hY2_int.const_mul (t ^ 2)), integral_const,
      probReal_univ, one_smul, integral_const_mul] at hmono
    have hrhs : ∫ ω, ((fun ω ↦ Real.exp (t * Y ω)) + (fun ω ↦ Real.exp ((-t) * Y ω))) ω ∂P =
        ∫ ω, Real.exp (t * Y ω) ∂P + ∫ ω, Real.exp ((-t) * Y ω) ∂P := integral_add h1.1 h2.1
    rw [hrhs] at hmono
    have h1' : ∫ ω, Real.exp (t * Y ω) ∂P ≤ Real.exp (ν ^ 2 * t ^ 2) := h1.2
    have h2' : ∫ ω, Real.exp ((-t) * Y ω) ∂P ≤ Real.exp (ν ^ 2 * t ^ 2) := by
      simpa only [mgf, neg_sq] using h2.2
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ht0)]
    linarith
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (ν ^ 2 * u)) (ν ^ 2) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (ν ^ 2)).exp using 1; simp
  have hlim : Tendsto (fun u : ℝ ↦ 2 * ((Real.exp (ν ^ 2 * u) - 1) / u))
      (𝓝[>] 0) (𝓝 (2 * ν ^ 2)) := by
    have hs := hd.tendsto_slope_zero_right
    have hs' : Tendsto (fun u : ℝ ↦ (Real.exp (ν ^ 2 * u) - 1) / u) (𝓝[>] 0) (𝓝 (ν ^ 2)) := by
      refine hs.congr fun u ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    exact hs'.const_mul 2
  have hsq_tend : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦ sq_pos_of_pos ht)
  have hlim_t : Tendsto (fun t : ℝ ↦ 2 * ((Real.exp (ν ^ 2 * t ^ 2) - 1) / t ^ 2))
      (𝓝[>] 0) (𝓝 (2 * ν ^ 2)) := hlim.comp hsq_tend
  refine ge_of_tendsto hlim_t ?_
  filter_upwards [Ioo_mem_nhdsGT hb_inv] with t ht
  exact hbound t ht.1 ht.2.le

/-- Symmetric Chebyshev lower quantile bound: for a symmetric variable `Y` whose MGF is bounded by
$\exp(\nu^2 t^2)$ on $[-b^{-1}, b^{-1}]$, we have $-\nu / \sqrt{q} \le Q_{\mu_\Delta}(q)$ for
all $q \in (0, 1)$. -/
lemma neg_div_sqrt_le_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μΔ : Measure ℝ} [IsProbabilityMeasure μΔ]
    {Y : Ω → ℝ} {ν b q : ℝ} (hν : 0 < ν) (hb : 0 < b) (hq0 : 0 < q) (hq1 : q < 1)
    (hY : Measurable Y) (hsym : IdentDistrib Y (fun ω ↦ -Y ω) P P)
    (hmgf : ∀ t : ℝ, |t| ≤ b⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
        mgf Y P t ≤ Real.exp (ν ^ 2 * t ^ 2))
    (hmap : P.map Y = μΔ) :
    -ν / Real.sqrt q ≤ μΔ.quantile q := by
  obtain ⟨hY2_int, hY2_le⟩ := second_moment_diff_le hb hY hmgf
  have htail : ∀ a : ℝ, 0 < a → cdf μΔ (-a) ≤ ν ^ 2 / a ^ 2 := fun a ha ↦ by
    have hcdf : cdf μΔ (-a) = P.real {ω | Y ω ≤ -a} := by
      rw [cdf_eq_real, ← hmap, map_measureReal_apply hY measurableSet_Iic]; rfl
    have hsym_eq : P.real {ω | Y ω ≤ -a} = P.real {ω | a ≤ Y ω} := by
      have h1 := map_measureReal_apply (μ := P) hY (s := Iic (-a)) measurableSet_Iic
      have h2 := map_measureReal_apply (μ := P) hY.neg (s := Iic (-a)) measurableSet_Iic
      rw [hsym.map_eq] at h1
      have hpre1 : Y ⁻¹' Iic (-a) = {ω | Y ω ≤ -a} := rfl
      have hpre2 : (fun ω ↦ -Y ω) ⁻¹' Iic (-a) = {ω | a ≤ Y ω} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [← hpre1, ← hpre2, ← h1]
      exact h2
    have hdisj : Disjoint {ω | Y ω ≤ -a} {ω | a ≤ Y ω} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2; linarith
    let A : Set Ω := {ω | a ≤ |Y ω|}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hY)
    have hsub : {ω | Y ω ≤ -a} ∪ {ω | a ≤ Y ω} ⊆ A := by
      rintro ω (h | h)
      · simp only [Set.mem_ofPred_eq, A] at h ⊢; linarith [neg_le_abs (Y ω)]
      · simp only [Set.mem_ofPred_eq, A] at h ⊢; exact h.trans (le_abs_self (Y ω))
    have hmarkov : a ^ 2 * P.real A ≤ ∫ ω, Y ω ^ 2 ∂P := by
      calc a ^ 2 * P.real A
          = ∫ _ω in A, a ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in A, Y ω ^ 2 ∂P :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) hY2_int.integrableOn
              hA_meas fun ω hω ↦ by
                rw [← sq_abs (Y ω)]
                exact pow_le_pow_left₀ ha.le hω 2
        _ ≤ ∫ ω, Y ω ^ 2 ∂P := setIntegral_le_integral hY2_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hunion : 2 * P.real {ω | Y ω ≤ -a} ≤ P.real A := by
      calc 2 * P.real {ω | Y ω ≤ -a}
          = P.real {ω | Y ω ≤ -a} + P.real {ω | a ≤ Y ω} := by linarith
        _ = P.real ({ω | Y ω ≤ -a} ∪ {ω | a ≤ Y ω}) :=
            (measureReal_union hdisj (measurableSet_le measurable_const hY)).symm
        _ ≤ P.real A := measureReal_mono hsub
    rw [hcdf, le_div_iff₀ (sq_pos_of_pos ha)]
    have hmul := mul_le_mul_of_nonneg_left hunion (sq_nonneg a)
    linarith
  by_contra hlt
  push Not at hlt
  let a : ℝ := -(μΔ.quantile q)
  have ha_gt : ν / Real.sqrt q < a := by
    rw [neg_div] at hlt; dsimp [a]; linarith
  have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
  have hcdf_le := htail a ha_pos
  have hsq_lt : ν ^ 2 / q < a ^ 2 := by
    have h1 := pow_lt_pow_left₀ ha_gt (by positivity) (by norm_num : 2 ≠ 0)
    rwa [div_pow, Real.sq_sqrt hq0.le] at h1
  have hcdf_lt : cdf μΔ (-a) < q := by
    refine hcdf_le.trans_lt ?_
    rw [div_lt_iff₀ (sq_pos_of_pos ha_pos)]
    have := mul_lt_mul_of_pos_left hsq_lt hq0
    have hsimp : q * (ν ^ 2 / q) = ν ^ 2 := by field_simp
    linarith
  have hge : q ≤ cdf μΔ (-a) := by
    have : μΔ.quantile q ≤ -a := by dsimp [a]; linarith
    exact (Measure.quantile_le_iff μΔ hq0 hq1).mp this
  linarith

/-- Sharp Bernstein mean-deviation radius for $\bar{\Delta}_k$:
$\max(2 \nu \sqrt{\log(1/\delta)/k},\; 2 b \log(1/\delta)/k)$. -/
noncomputable def subexpSharpMeanRadius (ν b δ : ℝ) (k : ℕ) : ℝ :=
  max (2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)))
    (2 * b * Real.log (1 / δ) / (k : ℝ))

lemma subexpSharpMeanRadius_def (ν b δ : ℝ) (k : ℕ) :
    subexpSharpMeanRadius ν b δ k =
      max (2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)))
        (2 * b * Real.log (1 / δ) / (k : ℝ)) := rfl

lemma subexpSharpMeanRadius_le_two_mul_meanRadius {ν b δ : ℝ} {k : ℕ}
    (hν : 0 < ν) (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) [NeZero k] :
    subexpSharpMeanRadius ν b δ k ≤ 2 * subexpMeanRadius ν b δ k := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hL : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hsq : Real.sqrt (2 * ν ^ 2 * Real.log (1 / δ) / (k : ℝ)) =
      Real.sqrt 2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)) := by
    have h1 : 2 * ν ^ 2 * Real.log (1 / δ) / (k : ℝ) =
        2 * ν ^ 2 * (Real.log (1 / δ) / (k : ℝ)) := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hν.le]
  have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [subexpSharpMeanRadius, subexpMeanRadius_def, hsq]
  refine max_le ?_ ?_
  · have : 0 ≤ b * Real.log (1 / δ) / (k : ℝ) := by positivity
    have : 2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)) ≤
        2 * (Real.sqrt 2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ))) := by
      have hfac : 0 ≤ ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)) := by positivity
      nlinarith
    linarith
  · have h1 : 0 ≤ Real.sqrt 2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)) := by positivity
    have h2 : 2 * (b * Real.log (1 / δ) / (k : ℝ)) = 2 * b * Real.log (1 / δ) / (k : ℝ) := by ring
    linarith

/-- Sharp sub-exponential upper tail bound for $\lambda \bar{\Delta}_k$ at
`subexpSharpMeanRadius ν b δ k`. -/
lemma measureReal_mean_diff_ge_sharp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} [NeZero k] {f₁ f₂ : Fin k → Ω → ℝ} {ν b δ lam : ℝ}
    (hν : 0 < ν) (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hm₁ : ∀ s, Measurable (f₁ s)) (hm₂ : ∀ s, Measurable (f₂ s))
    (hcol : iIndepFun (fun s ω ↦ f₁ s ω - f₂ s ω) P)
    (hpair : ∀ s, IndepFun (f₁ s) (f₂ s) P)
    (hmean : ∀ s, P[f₁ s] = P[f₂ s])
    (h₁ : ∀ s, HasCenteredSubexpMGF (f₁ s) ν b P)
    (h₂ : ∀ s, HasCenteredSubexpMGF (f₂ s) ν b P) :
    P.real {ω | subexpSharpMeanRadius ν b δ k ≤
        lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω))} ≤ δ := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let L : ℝ := Real.log (1 / δ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let u : ℝ := subexpSharpMeanRadius ν b δ k
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hsub : {ω | u ≤ lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω))} ⊆
      {ω | (k : ℝ) * u ≤ ∑ s : Fin k, (f₁ s ω - f₂ s ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have havg : u ≤ (k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω) := by
      have : 0 < (k : ℝ)⁻¹ * ∑ s : Fin k, (f₁ s ω - f₂ s ω) := by nlinarith
      nlinarith
    rw [← div_eq_inv_mul, le_div_iff₀ hkR] at havg
    linarith
  refine (measureReal_mono hsub).trans ?_
  have hsub_mgf : ∀ s : Fin k, ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * (f₁ s ω - f₂ s ω))) P ∧
        mgf (fun ω ↦ f₁ s ω - f₂ s ω) P t ≤ Real.exp (ν ^ 2 * t ^ 2) := fun s t ht0 htb ↦
    mgf_sub_le_exp_sq_of_subexp (hm₁ s) (hm₂ s) (hpair s) (hmean s) (h₁ s) (h₂ s)
      (by rwa [abs_of_nonneg ht0])
  have hsum_int : ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * ∑ s : Fin k, (f₁ s ω - f₂ s ω))) P := fun t ht0 htb ↦
    hcol.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ)
      (fun s _ ↦ ((hm₁ s).sub (hm₂ s)).aemeasurable)
      (fun s _ ↦ (hsub_mgf s t ht0 htb).1)
  have hsum_mgf : ∀ t : ℝ, 0 ≤ t → t ≤ b⁻¹ →
      mgf (fun ω ↦ ∑ s : Fin k, (f₁ s ω - f₂ s ω)) P t ≤ Real.exp ((k : ℝ) * ν ^ 2 * t ^ 2) :=
    fun t ht0 htb ↦ by
      rw [hcol.mgf_sum_of_aemeasurable (s := Finset.univ)
        (fun s _ ↦ ((hm₁ s).sub (hm₂ s)).aemeasurable)]
      calc ∏ s : Fin k, mgf (fun ω ↦ f₁ s ω - f₂ s ω) P t
          ≤ ∏ _s : Fin k, Real.exp (ν ^ 2 * t ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun s _ ↦ (hsub_mgf s t ht0 htb).2
        _ = Real.exp ((k : ℝ) * ν ^ 2 * t ^ 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; ring
  have hch := measureReal_ge_le_of_mgf_le_exp_sq (V := (k : ℝ) * ν ^ 2) (b := b)
    (u := (k : ℝ) * u) (by positivity) hb (by positivity) hsum_int hsum_mgf
  refine hch.trans ?_
  have h1 : L ≤ ((k : ℝ) * u) ^ 2 / (4 * ((k : ℝ) * ν ^ 2)) := by
    have hge : 2 * ν * Real.sqrt (L / (k : ℝ)) ≤ u := le_max_left _ _
    have hsq : (2 * ν * Real.sqrt (L / (k : ℝ))) ^ 2 ≤ u ^ 2 :=
      sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * ν * Real.sqrt (L / (k : ℝ)) by positivity]) hge
    have hsq' : (2 * ν * Real.sqrt (L / (k : ℝ))) ^ 2 = 4 * ν ^ 2 * L / (k : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (k : ℝ))
    have hcancel : (k : ℝ) ^ 2 * (4 * ν ^ 2 * L / (k : ℝ)) = 4 * (k : ℝ) * ν ^ 2 * L := by
      field_simp
    nlinarith
  have h2 : L ≤ (k : ℝ) * u / (2 * b) := by
    have hge : 2 * b * L / (k : ℝ) ≤ u := le_max_right _ _
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hge hkR.le
    have hcancel : (k : ℝ) * (2 * b * L / (k : ℝ)) = 2 * b * L := by field_simp
    linarith
  exact (Real.exp_le_exp.mpr (neg_le_neg (le_min h1 h2))).trans_eq (by
    rw [show -L = Real.log δ by simp [L, one_div, Real.log_inv], Real.exp_log hδ0])

end SymmetryAndMoments

end Papers.arxiv_2506_06409
