module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_09127.OrderQuantiles

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Asymptotics of Top-Score Averages and Quantile Tail Integrals

Almost sure, in-probability, and $L^1$ laws of large numbers for the average of the top
$B = \lfloor \alpha K \rfloor$ order statistics of i.i.d. atomless random variables, together with
law-intrinsic expectation limits over finite product measures for `arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.sum_Ici_add_sub_mul_le_topBSum`: deterministic finite-tuple lower
  bound on `topBSum B x` under two-level threshold counts.
- `Papers.arxiv_2602_09127.ae_tendsto_topBSum_div_floor`,
  `Papers.arxiv_2602_09127.tendstoInMeasure_topBSum_div_floor_of_integrable`,
  `Papers.arxiv_2602_09127.tendstoInMeasure_topBSum_div_floor`: almost sure and in-probability
  convergence of $\frac{1}{\lfloor \alpha K \rfloor} \sum_{i=1}^{\lfloor \alpha K \rfloor} G_{(i)}$
  to $m_G(\alpha)$.
- `Papers.arxiv_2602_09127.tendsto_l1_topBSum_div_floor_of_integrable`,
  `Papers.arxiv_2602_09127.tendsto_l1_topBSum_div_floor`,
  `Papers.arxiv_2602_09127.tendsto_integral_seq_topBSum_div_floor`,
  `Papers.arxiv_2602_09127.tendsto_integral_seq_topBSum_div_floor_of_memLp`: $L^1$ and
  expectation convergence of normalized top-score averages to $m_G(\alpha)$.
- `Papers.arxiv_2602_09127.integral_topBSum_eq_pi`,
  `Papers.arxiv_2602_09127.tendsto_integral_pi_topBSum_div_floor`,
  `Papers.arxiv_2602_09127.tendsto_integral_pi_topBSum_div_nat`: law-intrinsic finite-product
  expectation identity and asymptotic single-letter quantile integral limits.

## Source correspondence

- `sections/appendices.tex`: top-score averages `\label{lem:top-alpha}` (lines 212–302) and
  single-letter quantile convergence `\label{app:proof-single-letter}` (lines 653–683).
- `sections/tight_region.tex`: single-letter quantile integral `\label{eq:topB-quantile}` in
  `\label{cor:single-letter}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Function

section DeterministicBounds

/-- Deterministic two-threshold lower bound on `topBSum B x`: if at most $B$ entries of
$x : \mathrm{Fin}\,K \to \mathbb{R}$ are at least $t_\beta$ and at least $B$ entries are at least
$t_\gamma$, then every entry above $t_\beta$ belongs to `topBSet B x`, every remaining element of
`topBSet B x` is at least $t_\gamma$, and hence
$\sum_{i : x_i \ge t_\beta} x_i + (B - \#\{i : x_i \ge t_\beta\}) t_\gamma
\le \mathrm{topBSum}\,B\,x$. -/
theorem sum_Ici_add_sub_mul_le_topBSum {B K : ℕ} {t_γ t_β : ℝ} {x : Fin K → ℝ}
    (hβ : (Finset.univ.filter fun i : Fin K ↦ t_β ≤ x i).card ≤ B)
    (hγ : B ≤ (Finset.univ.filter fun i : Fin K ↦ t_γ ≤ x i).card) :
    (∑ i : Fin K, if t_β ≤ x i then x i else 0) +
        ((B : ℝ) - ((Finset.univ.filter fun i : Fin K ↦ t_β ≤ x i).card : ℝ)) * t_γ ≤
      topBSum B x := by
  set S_β := Finset.univ.filter fun i : Fin K ↦ t_β ≤ x i
  set S_γ := Finset.univ.filter fun i : Fin K ↦ t_γ ≤ x i
  set T := topBSet B x
  have hBK : B ≤ K := hγ.trans (S_γ.card_le_univ.trans_eq (Fintype.card_fin K))
  have hcard_T : T.card = B := card_topBSet hBK x
  have hle_out : ∀ i ∉ T, ∀ j ∈ T, x i ≤ x j := by
    intro i hiT j hjT
    have hi_ne : i ∉ T.erase j := fun h ↦ hiT (Finset.mem_of_mem_erase h)
    have hBpos : 0 < B := hcard_T ▸ Finset.card_pos.2 ⟨j, hjT⟩
    have hcard_swap : (insert i (T.erase j)).card = B := by
      rw [Finset.card_insert_of_notMem hi_ne, Finset.card_erase_of_mem hjT, hcard_T]
      omega
    have hsum_le := sum_le_topBSum_of_card_eq hcard_swap x
    rw [Finset.sum_insert hi_ne, ← sum_topBSet_eq_topBSum B x,
      ← Finset.add_sum_erase _ _ hjT] at hsum_le
    linarith
  have hsub_β : S_β ⊆ T := by
    intro i hi
    by_contra hiT
    have hi_ge : t_β ≤ x i := (Finset.mem_filter.1 hi).2
    have hins_sub : insert i T ⊆ S_β := fun j hj ↦ by
      rcases Finset.mem_insert.1 hj with rfl | hjT
      · exact hi
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi_ge.trans (hle_out i hiT j hjT)⟩
    have hcard_le := Finset.card_le_card hins_sub
    rw [Finset.card_insert_of_notMem hiT, hcard_T] at hcard_le
    omega
  have hT_ge_γ : ∀ j ∈ T, t_γ ≤ x j := by
    intro j hjT
    by_contra hjγ
    push Not at hjγ
    have hSγ_sub : S_γ ⊆ T.erase j := fun i hi ↦ by
      have hi_ge : t_γ ≤ x i := (Finset.mem_filter.1 hi).2
      refine Finset.mem_erase.2 ⟨fun heq ↦ by subst heq; linarith, ?_⟩
      by_contra hiT
      linarith [hle_out i hiT j hjT]
    have hBpos : 0 < B := hcard_T ▸ Finset.card_pos.2 ⟨j, hjT⟩
    have hcard_le := Finset.card_le_card hSγ_sub
    rw [Finset.card_erase_of_mem hjT, hcard_T] at hcard_le
    omega
  have hsum_T : topBSum B x = (∑ i ∈ S_β, x i) + ∑ i ∈ T \ S_β, x i := by
    rw [← sum_topBSet_eq_topBSum B x, ← Finset.sum_sdiff hsub_β, add_comm]
  have hcard_sdiff : ((T \ S_β).card : ℝ) = (B : ℝ) - (S_β.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub_β, hcard_T, Nat.cast_sub hβ]
  have hsdiff_ge : ((B : ℝ) - (S_β.card : ℝ)) * t_γ ≤ ∑ i ∈ T \ S_β, x i := by
    rw [← hcard_sdiff, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun j hj ↦ hT_ge_γ j (Finset.mem_sdiff.1 hj).1
  rw [← Finset.sum_filter]
  linarith

end DeterministicBounds

section SequenceAsymptotics

private lemma tendsto_floor_mul_div_nat {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun K : ℕ ↦ (⌊α * (K : ℝ)⌋₊ : ℝ) / (K : ℝ)) atTop (𝓝 α) :=
  (tendsto_nat_floor_mul_div_atTop hα).comp tendsto_natCast_atTop_atTop

private lemma tendsto_nat_div_floor_mul {α : ℝ} (hα : 0 < α) :
    Tendsto (fun K : ℕ ↦ (K : ℝ) / (⌊α * (K : ℝ)⌋₊ : ℝ)) atTop (𝓝 α⁻¹) := by
  simpa only [inv_div] using (tendsto_floor_mul_div_nat hα.le).inv₀ hα.ne'

private lemma eventually_one_le_floor_and_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ᶠ K : ℕ in atTop, 1 ≤ ⌊α * (K : ℝ)⌋₊ ∧ ⌊α * (K : ℝ)⌋₊ ≤ K := by
  filter_upwards [(tendsto_nat_floor_mul_atTop α hα.1).eventually (eventually_ge_atTop 1)]
    with K hK1
  exact ⟨hK1, Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg K) hα.2.le)⟩

private lemma ae_strong_law_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hint : Integrable (fun x ↦ φ x) (P.map (G 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, φ (G i ω)) atTop
      (𝓝 (∫ x, φ x ∂P.map (G 0))) := by
  have hint0 : Integrable (fun ω ↦ φ (G 0 ω)) P :=
    (integrable_map_measure hint.aestronglyMeasurable hmeas.aemeasurable).1 hint
  filter_upwards [strong_law_ae (fun n ω ↦ φ (G n ω)) hint0
    (fun i j hij ↦ (hindep hij).comp hφ hφ) (fun n ↦ (hident n).comp hφ)] with ω hω
  rw [integral_map hmeas.aemeasurable hint.aestronglyMeasurable]
  exact hω.congr fun K ↦ by rw [smul_eq_mul, Fin.sum_univ_eq_sum_range (fun n ↦ φ (G n ω)) K]

private lemma ae_eventually_topBSum_div_floor_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hint : Integrable (G 0) P)
    [NullSingletonClass (P.map (G 0))] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂P, ∀ u > tailMeanRV (G 0) P α, ∀ᶠ K : ℕ in atTop,
      (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω) < u := by
  let μ : Measure ℝ := P.map (G 0)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hint_id : Integrable id μ :=
    (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).2 hint
  let q_α : ℝ := upperQuantileLevel μ α
  have hφ_meas : Measurable (fun x : ℝ ↦ max (x - q_α) 0) :=
    (measurable_id.sub measurable_const).max measurable_const
  have hφ_int : Integrable (fun x : ℝ ↦ max (x - q_α) 0) μ :=
    (hint_id.sub (integrable_const q_α)).sup (integrable_const 0)
  have hlim_eq : q_α + α⁻¹ * (∫ x, max (x - q_α) 0 ∂μ) = tailMeanRV (G 0) P α := by
    have hRU := rockafellarUryasevObj_valueAtRisk hint_id ⟨sub_pos.2 hα.2, sub_lt_self 1 hα.1⟩
    rw [tailMeanRV_def, tailMean_eq_expectedShortfall hint_id hα, ← hRU,
      rockafellarUryasevObj_apply, valueAtRisk_apply, show (1 - (1 - α))⁻¹ = α⁻¹ by ring_nf]
    simp only [q_α, upperQuantileLevel_def]
  filter_upwards [ae_strong_law_comp hmeas hindep hident hφ_meas hφ_int] with ω hω u hu
  have hrhs : Tendsto
      (fun K : ℕ ↦ q_α + ((K : ℝ) / (⌊α * (K : ℝ)⌋₊ : ℝ)) *
        ((K : ℝ)⁻¹ * ∑ i : Fin K, max (G i ω - q_α) 0))
      atTop (𝓝 (tailMeanRV (G 0) P α)) :=
    hlim_eq ▸ tendsto_const_nhds.add ((tendsto_nat_div_floor_mul hα.1).mul hω)
  filter_upwards [eventually_one_le_floor_and_le hα, (tendsto_order.1 hrhs).2 u hu]
    with K ⟨hB1, hBK⟩ hKu
  have hBpos : (0 : ℝ) < (⌊α * (K : ℝ)⌋₊ : ℝ) := by exact_mod_cast hB1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hB1.trans hBK
  have hmul := mul_le_mul_of_nonneg_left
    (topBSum_le_add_sum_max_sub hBK (fun i : Fin K ↦ G i ω) q_α) (inv_nonneg.2 hBpos.le)
  have halg : (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ *
      ((⌊α * (K : ℝ)⌋₊ : ℝ) * q_α + ∑ i : Fin K, max (G i ω - q_α) 0) =
      q_α + ((K : ℝ) / (⌊α * (K : ℝ)⌋₊ : ℝ)) *
        ((K : ℝ)⁻¹ * ∑ i : Fin K, max (G i ω - q_α) 0) := by
    field_simp [hBpos.ne', hKpos.ne']
  exact (hmul.trans_eq halg).trans_lt hKu

private lemma tendsto_lower_bound_seq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint_id : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (t_γ : ℝ) :
    let β : ℕ → ℝ := fun m ↦ α * ((m + 1 : ℝ) / (m + 2 : ℝ))
    Tendsto (fun m : ℕ ↦ α⁻¹ * (∫ x in Set.Ici (upperQuantileLevel μ (β m)), x ∂μ) +
        (1 - β m / α) * t_γ)
      atTop (𝓝 (tailMean μ α)) := by
  intro β
  have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - (((m : ℝ) + 2)⁻¹ : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1
    refine h1.congr fun m ↦ ?_
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hm2]; ring
  have hβ_lim : Tendsto β atTop (𝓝 α) := by simpa [β] using tendsto_const_nhds.mul hratio
  have hβ_mem : ∀ m : ℕ, β m ∈ Set.Ioo 0 α := fun m ↦
    ⟨mul_pos hα.1 (div_pos (by positivity) (by positivity)),
      mul_lt_of_lt_one_right hα.1 ((div_lt_one (by positivity)).2 (by linarith))⟩
  let a₀ : ℝ := (1 - α) / 2
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; linarith [hα.2]
  have ha₀_le_one : a₀ ≤ 1 := by dsimp [a₀]; linarith [hα.1]
  have h1α_mem : 1 - α ∈ Set.Ioo a₀ 1 := ⟨by dsimp [a₀]; linarith [hα.2], by linarith [hα.1]⟩
  have hq_uIcc : IntegrableOn μ.quantile (Set.uIcc a₀ 1) := by
    rw [Set.uIcc_of_le ha₀_le_one, integrableOn_Icc_iff_integrableOn_Ioc,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((Measure.integrableOn_quantile_iff μ).2 hint_id).mono_set
      (Set.Ioo_subset_Ioo ha₀_pos.le le_rfl)
  have hprim_cont : ContinuousAt (fun u : ℝ ↦ ∫ v in u..1, μ.quantile v) (1 - α) := by
    have hcont_on := intervalIntegral.continuousOn_primitive_interval_left hq_uIcc
    rw [Set.uIcc_of_le ha₀_le_one] at hcont_on
    exact hcont_on.continuousAt (Icc_mem_nhds h1α_mem.1 h1α_mem.2)
  have hint_lim : Tendsto (fun m : ℕ ↦ ∫ x in Set.Ici (upperQuantileLevel μ (β m)), x ∂μ)
      atTop (𝓝 (∫ x in Set.Ici (upperQuantileLevel μ α), x ∂μ)) := by
    rw [setIntegral_Ici_quantile_eq_intervalIntegral hint_id hα]
    refine (hprim_cont.tendsto.comp (tendsto_const_nhds.sub hβ_lim)).congr' ?_
    filter_upwards with m
    exact (setIntegral_Ici_quantile_eq_intervalIntegral hint_id
      ⟨(hβ_mem m).1, (hβ_mem m).2.trans hα.2⟩).symm
  have hrem_lim : Tendsto (fun m : ℕ ↦ (1 - β m / α) * t_γ) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m : ℕ ↦ β m / α) atTop (𝓝 (α / α)) := hβ_lim.div_const α
    rw [div_self hα.1.ne'] at hdiv
    have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - β m / α) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hdiv
    simpa using hsub.mul_const t_γ
  have hmain := (hint_lim.const_mul α⁻¹).add hrem_lim
  rwa [add_zero, ← tailMean_def] at hmain

private lemma ae_eventually_topBSum_div_floor_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hint : Integrable (G 0) P)
    [NullSingletonClass (P.map (G 0))] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂P, ∀ l < tailMeanRV (G 0) P α, ∀ᶠ K : ℕ in atTop,
      l < (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω) := by
  let μ : Measure ℝ := P.map (G 0)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hint_id : Integrable id μ :=
    (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).2 hint
  let γ : ℝ := (α + 1) / 2
  have hγ_mem : γ ∈ Set.Ioo 0 1 := ⟨by dsimp [γ]; linarith [hα.1], by dsimp [γ]; linarith [hα.2]⟩
  have hα_lt_γ : α < γ := by dsimp [γ]; linarith [hα.2]
  let t_γ : ℝ := upperQuantileLevel μ γ
  let β : ℕ → ℝ := fun m ↦ α * ((m + 1 : ℝ) / (m + 2 : ℝ))
  have hβ_mem : ∀ m : ℕ, β m ∈ Set.Ioo 0 α := fun m ↦
    ⟨mul_pos hα.1 (div_pos (by positivity) (by positivity)),
      mul_lt_of_lt_one_right hα.1 ((div_lt_one (by positivity)).2 (by linarith))⟩
  let indFun (t x : ℝ) : ℝ := Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x
  let truncFun (t x : ℝ) : ℝ := Set.indicator (Set.Ici t) id x
  have hind_meas (t : ℝ) : Measurable (indFun t) := measurable_const.indicator measurableSet_Ici
  have htrunc_meas (t : ℝ) : Measurable (truncFun t) := measurable_id.indicator measurableSet_Ici
  have hind_int (t : ℝ) : Integrable (indFun t) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have htrunc_int (t : ℝ) : Integrable (truncFun t) μ := hint_id.indicator measurableSet_Ici
  have hslln_γ : ∀ᵐ ω ∂P,
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, indFun t_γ (G i ω)) atTop (𝓝 γ) := by
    have h := ae_strong_law_comp hmeas hindep hident (hind_meas t_γ) (hind_int t_γ)
    rwa [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_Ici_upperQuantileLevel μ hγ_mem] at h
  have hslln_β : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, indFun (upperQuantileLevel μ (β m)) (G i ω))
        atTop (𝓝 (β m)) ∧
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, truncFun (upperQuantileLevel μ (β m)) (G i ω))
        atTop (𝓝 (∫ x in Set.Ici (upperQuantileLevel μ (β m)), x ∂μ)) := by
    rw [ae_all_iff]
    intro m
    have hβm : β m ∈ Set.Ioo 0 1 := ⟨(hβ_mem m).1, (hβ_mem m).2.trans hα.2⟩
    have h1 := ae_strong_law_comp hmeas hindep hident
      (hind_meas (upperQuantileLevel μ (β m))) (hind_int (upperQuantileLevel μ (β m)))
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_Ici_upperQuantileLevel μ hβm] at h1
    have h2 := ae_strong_law_comp hmeas hindep hident
      (htrunc_meas (upperQuantileLevel μ (β m))) (htrunc_int (upperQuantileLevel μ (β m)))
    rw [show (∫ x, truncFun (upperQuantileLevel μ (β m)) x ∂μ) =
      ∫ x in Set.Ici (upperQuantileLevel μ (β m)), x ∂μ from
        integral_indicator (μ := μ) (f := id) measurableSet_Ici] at h2
    exact h1.and h2
  have hBK := tendsto_floor_mul_div_nat hα.1.le
  have hKB := tendsto_nat_div_floor_mul hα.1
  filter_upwards [hslln_γ, hslln_β] with ω hω_γ hω_β l hl
  rw [tailMeanRV_def] at hl
  obtain ⟨m, hm_gt⟩ := ((tendsto_order.1 (tendsto_lower_bound_seq μ hint_id hα t_γ)).1 l hl).exists
  rcases hω_β m with ⟨hω_cnt, hω_sum⟩
  set t_m := upperQuantileLevel μ (β m)
  have hev_cnt_β : ∀ᶠ K : ℕ in atTop,
      (K : ℝ)⁻¹ * (∑ i : Fin K, indFun t_m (G i ω)) < (⌊α * (K : ℝ)⌋₊ : ℝ) / (K : ℝ) := by
    filter_upwards [(tendsto_order.1 (hBK.sub hω_cnt)).1 0 (sub_pos.2 (hβ_mem m).2)] with K hK
    linarith
  have hev_cnt_γ : ∀ᶠ K : ℕ in atTop,
      (⌊α * (K : ℝ)⌋₊ : ℝ) / (K : ℝ) < (K : ℝ)⁻¹ * ∑ i : Fin K, indFun t_γ (G i ω) := by
    filter_upwards [(tendsto_order.1 (hω_γ.sub hBK)).1 0 (sub_pos.2 hα_lt_γ)] with K hK
    linarith
  have hlhs_lim : Tendsto
      (fun K : ℕ ↦ ((K : ℝ) / (⌊α * (K : ℝ)⌋₊ : ℝ)) *
          ((K : ℝ)⁻¹ * ∑ i : Fin K, truncFun t_m (G i ω)) +
        (1 - ((K : ℝ) / (⌊α * (K : ℝ)⌋₊ : ℝ)) *
          ((K : ℝ)⁻¹ * ∑ i : Fin K, indFun t_m (G i ω))) * t_γ)
      atTop (𝓝 (α⁻¹ * (∫ x in Set.Ici t_m, x ∂μ) + (1 - β m / α) * t_γ)) := by
    rw [show β m / α = α⁻¹ * β m by ring]
    exact (hKB.mul hω_sum).add ((tendsto_const_nhds.sub (hKB.mul hω_cnt)).mul_const t_γ)
  filter_upwards [eventually_one_le_floor_and_le hα, hev_cnt_β, hev_cnt_γ,
    (tendsto_order.1 hlhs_lim).1 l hm_gt] with K ⟨hB1, hBK_le⟩ hcnt_β hcnt_γ hKl
  have hBpos : (0 : ℝ) < (⌊α * (K : ℝ)⌋₊ : ℝ) := by exact_mod_cast hB1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hB1.trans hBK_le
  have hcard_eq (t : ℝ) :
      ((Finset.univ.filter fun i : Fin K ↦ t ≤ G i ω).card : ℝ) =
        ∑ i : Fin K, indFun t (G i ω) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : t ≤ G i ω <;> simp [indFun, hi]
  have hNβ_le : (Finset.univ.filter fun i : Fin K ↦ t_m ≤ G i ω).card ≤ ⌊α * (K : ℝ)⌋₊ := by
    have hmul := mul_lt_mul_of_pos_left hcnt_β hKpos
    rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul, mul_div_cancel₀ _ hKpos.ne',
      ← hcard_eq t_m] at hmul
    exact_mod_cast hmul.le
  have hNγ_ge : ⌊α * (K : ℝ)⌋₊ ≤ (Finset.univ.filter fun i : Fin K ↦ t_γ ≤ G i ω).card := by
    have hmul := mul_lt_mul_of_pos_left hcnt_γ hKpos
    rw [mul_div_cancel₀ _ hKpos.ne', ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul,
      ← hcard_eq t_γ] at hmul
    exact_mod_cast hmul.le
  have hdet := sum_Ici_add_sub_mul_le_topBSum (x := fun i : Fin K ↦ G i ω) hNβ_le hNγ_ge
  have htrunc_sum : (∑ i : Fin K, if t_m ≤ G i ω then G i ω else 0) =
      ∑ i : Fin K, truncFun t_m (G i ω) :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases hi : t_m ≤ G i ω <;> simp [truncFun, hi]
  rw [htrunc_sum, hcard_eq t_m] at hdet
  have hdet_div := mul_le_mul_of_nonneg_left hdet (inv_nonneg.2 hBpos.le)
  have hident_alg :
      (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ *
          ((∑ i : Fin K, truncFun t_m (G i ω)) +
            ((⌊α * (K : ℝ)⌋₊ : ℝ) - ∑ i : Fin K, indFun t_m (G i ω)) * t_γ) =
        ((K : ℝ) / (⌊α * (K : ℝ)⌋₊ : ℝ)) *
            ((K : ℝ)⁻¹ * ∑ i : Fin K, truncFun t_m (G i ω)) +
          (1 - ((K : ℝ) / (⌊α * (K : ℝ)⌋₊ : ℝ)) *
            ((K : ℝ)⁻¹ * ∑ i : Fin K, indFun t_m (G i ω))) * t_γ := by
    field_simp [hBpos.ne', hKpos.ne']
  exact hKl.trans_le (hident_alg ▸ hdet_div)

/-- Almost sure strong law for the top-$\lfloor \alpha K \rfloor$ sample average of an i.i.d.
integrable sequence with atomless marginal distribution (`lem:top-alpha`, a.s. form). -/
theorem ae_tendsto_topBSum_div_floor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hint : Integrable (G 0) P)
    (hcont : Continuous (cdf (P.map (G 0)))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun K : ℕ ↦ (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω))
      atTop (𝓝 (tailMeanRV (G 0) P α)) := by
  have hprob : IsProbabilityMeasure (P.map (G 0)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hnoAtoms : NullSingletonClass (P.map (G 0)) :=
    (continuous_cdf_iff_nullSingletonClass (P.map (G 0))).1 hcont
  filter_upwards [ae_eventually_topBSum_div_floor_gt hmeas hindep hident hint hα,
    ae_eventually_topBSum_div_floor_lt hmeas hindep hident hint hα] with ω hgt hlt
  exact tendsto_order.2 ⟨hgt, hlt⟩

private lemma aestronglyMeasurable_topBSum_div_floor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ℕ → Ω → ℝ}
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (α : ℝ) (K : ℕ) :
    AEStronglyMeasurable
      (fun ω ↦ (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω)) P := by
  have hvec : AEMeasurable (fun ω (i : Fin K) ↦ G i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hident i).aemeasurable_fst
  exact aestronglyMeasurable_const.mul
    ((measurable_topBSum ⌊α * (K : ℝ)⌋₊ K).comp_aemeasurable hvec).aestronglyMeasurable

/-- Convergence in probability of the top-$\lfloor \alpha K \rfloor$ sample average under first
moment (`lem:top-alpha`, part 1 under `Integrable`). -/
theorem tendstoInMeasure_topBSum_div_floor_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hint : Integrable (G 0) P)
    (hcont : Continuous (cdf (P.map (G 0)))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    TendstoInMeasure P
      (fun (K : ℕ) ω ↦
        (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω))
      atTop (fun _ ↦ tailMeanRV (G 0) P α) :=
  tendstoInMeasure_of_tendsto_ae (aestronglyMeasurable_topBSum_div_floor hident α)
    (ae_tendsto_topBSum_div_floor hmeas hindep hident hint hcont hα)

/-- Convergence in probability of the top-$\lfloor \alpha K \rfloor$ sample average under finite
second moment (`lem:top-alpha`, part 1). -/
theorem tendstoInMeasure_topBSum_div_floor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hL2 : MemLp (G 0) 2 P)
    (hcont : Continuous (cdf (P.map (G 0)))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    TendstoInMeasure P
      (fun (K : ℕ) ω ↦
        (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω))
      atTop (fun _ ↦ tailMeanRV (G 0) P α) :=
  tendstoInMeasure_topBSum_div_floor_of_integrable hmeas hindep hident
    (hL2.integrable one_le_two) hcont hα

private lemma integrable_topBSum_div_floor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℕ → Ω → ℝ} (hident : ∀ n, IdentDistrib (G n) (G 0) P P)
    (hint : Integrable (G 0) P) (α : ℝ) (K : ℕ) :
    Integrable
      (fun ω ↦ (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω)) P := by
  have hint_n : ∀ n : ℕ, Integrable (G n) P := fun n ↦ (hident n).integrable_iff.2 hint
  have hY : Integrable (fun ω ↦ (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * ∑ i : Fin K, |G i ω|) P :=
    (integrable_finsetSum (Finset.univ : Finset (Fin K)) fun i _ ↦ (hint_n i).abs).const_mul _
  refine hY.mono' (aestronglyMeasurable_topBSum_div_floor hident α K) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_topBSum_le_sum_abs _ _) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- $L^1$ convergence of the top-$\lfloor \alpha K \rfloor$ sample average to $m_G(\alpha)$ under
first moment (`lem:top-alpha`, part 2 under `Integrable`). -/
theorem tendsto_l1_topBSum_div_floor_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hint : Integrable (G 0) P)
    (hcont : Continuous (cdf (P.map (G 0)))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun K : ℕ ↦ ∫ ω,
        |(⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω) -
          tailMeanRV (G 0) P α| ∂P)
      atTop (𝓝 0) := by
  let μ : Measure ℝ := P.map (G 0)
  let m₀ : ℝ := tailMeanRV (G 0) P α
  let X (K : ℕ) (ω : Ω) : ℝ :=
    (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω)
  let Y (K : ℕ) (ω : Ω) : ℝ := (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * ∑ i : Fin K, |G i ω|
  let Y₀ : ℝ := α⁻¹ * ∫ x, |x| ∂μ
  have hint_n : ∀ n : ℕ, Integrable (G n) P := fun n ↦ (hident n).integrable_iff.2 hint
  have hY_int : ∀ K : ℕ, Integrable (Y K) P := fun K ↦
    (integrable_finsetSum (Finset.univ : Finset (Fin K)) fun i _ ↦ (hint_n i).abs).const_mul _
  have hX_le_Y (K : ℕ) (ω : Ω) : |X K ω| ≤ Y K ω := by
    dsimp [X, Y]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_topBSum_le_sum_abs _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hdiff_int (K : ℕ) : Integrable (fun ω ↦ |X K ω - m₀|) P :=
    ((integrable_topBSum_div_floor hident hint α K).sub (integrable_const m₀)).abs
  have habs_map : ∫ x, |x| ∂μ = ∫ ω, |G 0 ω| ∂P :=
    integral_map hmeas.aemeasurable continuous_abs.aestronglyMeasurable
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun K : ℕ ↦ Y K ω) atTop (𝓝 Y₀) := by
    have habs_int : Integrable (fun x : ℝ ↦ |x|) μ :=
      (integrable_map_measure continuous_abs.aestronglyMeasurable hmeas.aemeasurable).2 hint.abs
    filter_upwards [ae_strong_law_comp hmeas hindep hident continuous_abs.measurable habs_int]
      with ω hω
    refine ((tendsto_nat_div_floor_mul hα.1).mul hω).congr' ?_
    filter_upwards [eventually_one_le_floor_and_le hα] with K ⟨hB1, hBK⟩
    have hBpos : (0 : ℝ) < (⌊α * (K : ℝ)⌋₊ : ℝ) := by exact_mod_cast hB1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hB1.trans hBK
    dsimp [Y]; field_simp [hBpos.ne', hKpos.ne']
  have hY_int_lim : Tendsto (fun K : ℕ ↦ ∫ ω, Y K ω ∂P) atTop (𝓝 Y₀) := by
    refine ((tendsto_nat_div_floor_mul hα.1).mul_const (∫ x, |x| ∂μ)).congr' ?_
    filter_upwards [eventually_one_le_floor_and_le hα] with K _
    dsimp [Y]
    rw [integral_const_mul,
      integral_finsetSum (Finset.univ : Finset (Fin K)) fun i _ ↦ (hint_n i).abs]
    have hterm : ∀ i : Fin K, (∫ ω, |G i ω| ∂P) = ∫ x, |x| ∂μ := fun i ↦
      habs_map.trans ((hident i).comp continuous_abs.measurable).integral_eq.symm |>.symm
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  let c₀ : ℝ := |m₀| + 1
  have hZ_int (K : ℕ) : Integrable (fun ω ↦ Y K ω + c₀ - |X K ω - m₀|) P :=
    ((hY_int K).add (integrable_const c₀)).sub (hdiff_int K)
  have hZ_nn (K : ℕ) (ω : Ω) : 0 ≤ Y K ω + c₀ - |X K ω - m₀| := by
    have htri : |X K ω - m₀| ≤ |X K ω| + |m₀| := (abs_sub_le (X K ω) 0 m₀).trans_eq (by simp)
    dsimp [c₀]; linarith [hX_le_Y K ω]
  have hZ_ae : ∀ᵐ ω ∂P,
      Tendsto (fun K : ℕ ↦ Y K ω + c₀ - |X K ω - m₀|) atTop (𝓝 (Y₀ + c₀)) := by
    filter_upwards [hY_ae, ae_tendsto_topBSum_div_floor hmeas hindep hident hint hcont hα]
      with ω hYω hXω
    simpa [X, m₀] using (hYω.add_const c₀).sub (hXω.sub_const m₀).abs
  have hfatou : ENNReal.ofReal (Y₀ + c₀) ≤
      liminf (fun K : ℕ ↦ ENNReal.ofReal (∫ ω, (Y K ω + c₀ - |X K ω - m₀|) ∂P)) atTop := by
    have hae_lim : (fun _ : Ω ↦ ENNReal.ofReal (Y₀ + c₀)) =ᵐ[P]
        fun ω ↦ liminf (fun K : ℕ ↦ ENNReal.ofReal (Y K ω + c₀ - |X K ω - m₀|)) atTop := by
      filter_upwards [hZ_ae] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto (Y₀ + c₀)).comp hω).liminf_eq.symm
    have hconst_lint : ∫⁻ _ : Ω, ENNReal.ofReal (Y₀ + c₀) ∂P = ENNReal.ofReal (Y₀ + c₀) := by simp
    rw [← hconst_lint, lintegral_congr_ae hae_lim]
    exact (lintegral_liminf_le' fun K ↦ (hZ_int K).aemeasurable.ennreal_ofReal).trans_eq
      (liminf_congr (Eventually.of_forall fun K ↦
        (ofReal_integral_eq_lintegral_ofReal (hZ_int K) (ae_of_all P (hZ_nn K))).symm))
  have hint_Z_eq (K : ℕ) :
      ∫ ω, (Y K ω + c₀ - |X K ω - m₀|) ∂P =
        (∫ ω, Y K ω ∂P) + c₀ - ∫ ω, |X K ω - m₀| ∂P := by
    have h1 := integral_sub (μ := P) (f := fun ω ↦ Y K ω + c₀) (g := fun ω ↦ |X K ω - m₀|)
      ((hY_int K).add (integrable_const c₀)) (hdiff_int K)
    have h2 := integral_add (μ := P) (f := Y K) (g := fun _ ↦ c₀) (hY_int K) (integrable_const c₀)
    rw [show (∫ ω, (Y K ω + c₀ - |X K ω - m₀|) ∂P) =
        (∫ ω, (Y K ω + c₀) ∂P) - ∫ ω, |X K ω - m₀| ∂P from h1,
      show (∫ ω, (Y K ω + c₀) ∂P) = (∫ ω, Y K ω ∂P) + ∫ _ : Ω, c₀ ∂P from h2,
      integral_const, probReal_univ, one_smul]
  refine tendsto_order.2 ⟨fun l hl ↦ Eventually.of_forall fun K ↦
    hl.trans_le (integral_nonneg fun _ ↦ abs_nonneg _), fun ε hε ↦ ?_⟩
  by_contra hnot
  have hfreq : ∃ᶠ K : ℕ in atTop, ε ≤ ∫ ω, |X K ω - m₀| ∂P := by
    simpa [Filter.Frequently, not_lt] using hnot
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hY_ev := (tendsto_order.1 hY_int_lim).2 (Y₀ + δ) (by linarith)
  have hfreq_Z : ∃ᶠ K : ℕ in atTop,
      ENNReal.ofReal (∫ ω, (Y K ω + c₀ - |X K ω - m₀|) ∂P) ≤ ENNReal.ofReal (Y₀ + c₀ - δ) :=
    (hfreq.and_eventually hY_ev).mono fun K ⟨hKε, hKY⟩ ↦ by
      apply ENNReal.ofReal_le_ofReal; rw [hint_Z_eq K]; linarith
  have hliminf_le :
      liminf (fun K : ℕ ↦ ENNReal.ofReal (∫ ω, (Y K ω + c₀ - |X K ω - m₀|) ∂P)) atTop ≤
        ENNReal.ofReal (Y₀ + c₀ - δ) :=
    liminf_le_of_le (by isBoundedDefault) fun _ hb ↦
      let ⟨_, hK1, hK2⟩ := (hfreq_Z.and_eventually hb).exists
      hK2.trans hK1
  have hY0_nn : 0 ≤ Y₀ :=
    mul_nonneg (inv_nonneg.2 hα.1.le) (integral_nonneg fun _ ↦ abs_nonneg _)
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfatou.trans hliminf_le)
  rw [ENNReal.toReal_ofReal (by dsimp [c₀]; linarith [abs_nonneg m₀]),
    ENNReal.toReal_ofReal (by dsimp [c₀]; linarith [abs_nonneg m₀])] at h1
  linarith

/-- $L^1$ convergence of the top-$\lfloor \alpha K \rfloor$ sample average to $m_G(\alpha)$ under
finite second moment (`lem:top-alpha`, part 2). -/
theorem tendsto_l1_topBSum_div_floor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hL2 : MemLp (G 0) 2 P)
    (hcont : Continuous (cdf (P.map (G 0)))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun K : ℕ ↦ ∫ ω,
        |(⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω) -
          tailMeanRV (G 0) P α| ∂P)
      atTop (𝓝 0) :=
  tendsto_l1_topBSum_div_floor_of_integrable hmeas hindep hident
    (hL2.integrable one_le_two) hcont hα

/-- Expectation convergence of the top-$\lfloor \alpha K \rfloor$ sample average to $m_G(\alpha)$
(`lem:top-alpha`, expectation corollary). -/
theorem tendsto_integral_seq_topBSum_div_floor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hint : Integrable (G 0) P)
    (hcont : Continuous (cdf (P.map (G 0)))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun K : ℕ ↦ ∫ ω,
        (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω) ∂P)
      atTop (𝓝 (tailMeanRV (G 0) P α)) := by
  let m₀ : ℝ := tailMeanRV (G 0) P α
  let X (K : ℕ) (ω : Ω) : ℝ :=
    (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
    (tendsto_l1_topBSum_div_floor_of_integrable hmeas hindep hident hint hcont hα)
  have h1 := integral_sub (μ := P) (f := X K) (g := fun _ ↦ m₀)
    (integrable_topBSum_div_floor hident hint α K) (integrable_const m₀)
  have hsub : (∫ ω, X K ω ∂P) - m₀ = ∫ ω, (X K ω - m₀) ∂P := by
    rw [show (∫ ω, (X K ω - m₀) ∂P) = (∫ ω, X K ω ∂P) - ∫ _ : Ω, m₀ ∂P from h1,
      integral_const, probReal_univ, one_smul]
  rw [hsub]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ X K ω - m₀)

/-- Expectation convergence of the top-$\lfloor \alpha K \rfloor$ sample average to $m_G(\alpha)$
under finite second moment (`lem:top-alpha`). -/
theorem tendsto_integral_seq_topBSum_div_floor_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    (hmeas : Measurable (G 0)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on G))
    (hident : ∀ n, IdentDistrib (G n) (G 0) P P) (hL2 : MemLp (G 0) 2 P)
    (hcont : Continuous (cdf (P.map (G 0)))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun K : ℕ ↦ ∫ ω,
        (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ * topBSum ⌊α * (K : ℝ)⌋₊ (fun i : Fin K ↦ G i ω) ∂P)
      atTop (𝓝 (tailMeanRV (G 0) P α)) :=
  tendsto_integral_seq_topBSum_div_floor hmeas hindep hident (hL2.integrable one_le_two) hcont hα

end SequenceAsymptotics

section FiniteProductAsymptotics

/-- Law-invariance of expected top-$B$ sums: for any measurable space $\Omega$, measure $P$ on
$\Omega$, and independent coordinates $X_1, \dots, X_K$ with common marginal law $\mu$,
$\mathbb{E}[\mathrm{topBSum}\,B\,(X_1, \dots, X_K)]
= \int \mathrm{topBSum}\,B\,x \, d\mu^{\otimes K}(x)$. -/
theorem integral_topBSum_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (B : ℕ) {X : Fin K → Ω → ℝ} {μ : Measure ℝ}
    (hmeas : ∀ i : Fin K, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i : Fin K, P.map (X i) = μ) :
    (∫ ω, topBSum B (fun i ↦ X i ω) ∂P) =
      ∫ x : Fin K → ℝ, topBSum B x ∂Measure.pi (fun _ : Fin K ↦ μ) := by
  have hmap : P.map (fun ω (i : Fin K) ↦ X i ω) = Measure.pi (fun _ : Fin K ↦ μ) := by
    rw [hindep.map_fun_eq_pi_map (fun i ↦ (hmeas i).aemeasurable)]; simp_rw [hlaw]
  rw [← hmap, integral_map (measurable_pi_iff.2 hmeas).aemeasurable
    (measurable_topBSum B K).aestronglyMeasurable]

/-- Law-intrinsic expectation limit of the top-$\lfloor \alpha K \rfloor$ average on finite product
spaces $\mu^{\otimes K}$: as $K \to \infty$,
$\frac{1}{\lfloor \alpha K \rfloor} \int \mathrm{topBSum}\,\lfloor \alpha K \rfloor\,x \,
d\mu^{\otimes K}(x) \to m_G(\alpha)$. -/
theorem tendsto_integral_pi_topBSum_div_floor {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun K : ℕ ↦ (⌊α * (K : ℝ)⌋₊ : ℝ)⁻¹ *
        ∫ x : Fin K → ℝ, topBSum ⌊α * (K : ℝ)⌋₊ x ∂Measure.pi (fun _ : Fin K ↦ μ))
      atTop (𝓝 (tailMean μ α)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let G : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hmeas_G (n : ℕ) : Measurable (G n) := measurable_pi_apply n
  have hindep_full : iIndepFun G P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hmap_G (n : ℕ) : P.map (G n) = μ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) n
  have hident_G (n : ℕ) : IdentDistrib (G n) (G 0) P P :=
    ⟨(hmeas_G n).aemeasurable, (hmeas_G 0).aemeasurable, by rw [hmap_G n, hmap_G 0]⟩
  have hint_G0 : Integrable (G 0) P :=
    (integrable_map_measure (μ := P) aestronglyMeasurable_id (hmeas_G 0).aemeasurable).1
      (by rwa [hmap_G 0])
  have hcont : Continuous (cdf (P.map (G 0))) := by
    rw [hmap_G 0]; exact (continuous_cdf_iff_nullSingletonClass μ).2 inferInstance
  have hseq := tendsto_integral_seq_topBSum_div_floor (hmeas_G 0)
    (fun i j hij ↦ hindep_full.indepFun hij) hident_G hint_G0 hcont hα
  rw [tailMeanRV_def, hmap_G 0] at hseq
  refine hseq.congr fun K ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact integral_topBSum_eq_pi ⌊α * (K : ℝ)⌋₊ (fun i ↦ hmeas_G i)
    (hindep_full.precomp Fin.val_injective) (fun i ↦ hmap_G i)

/-- Asymptotic single-letter quantile integral limit (`eq:topB-quantile` in `cor:single-letter`):
as $K \to \infty$,
$\frac{1}{K} \int \mathrm{topBSum}\,\lfloor \alpha K \rfloor\,x \, d\mu^{\otimes K}(x)
\to \int_{1 - \alpha}^1 Q_\mu(u) \, du$. -/
theorem tendsto_integral_pi_topBSum_div_nat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun K : ℕ ↦ (K : ℝ)⁻¹ *
        ∫ x : Fin K → ℝ, topBSum ⌊α * (K : ℝ)⌋₊ x ∂Measure.pi (fun _ : Fin K ↦ μ))
      atTop (𝓝 (∫ u in (1 - α)..1, μ.quantile u)) := by
  have hlim_eq : α * tailMean μ α = ∫ u in (1 - α)..1, μ.quantile u := by
    rw [tailMean_def, mul_inv_cancel_left₀ hα.1.ne',
      setIntegral_Ici_quantile_eq_intervalIntegral hint hα]
  rw [← hlim_eq]
  refine ((tendsto_floor_mul_div_nat hα.1.le).mul
    (tendsto_integral_pi_topBSum_div_floor hint hα)).congr' ?_
  filter_upwards [eventually_one_le_floor_and_le hα] with K ⟨hB1, hBK_le⟩
  have hBpos : (0 : ℝ) < (⌊α * (K : ℝ)⌋₊ : ℝ) := by exact_mod_cast hB1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hB1.trans hBK_le
  field_simp [hBpos.ne', hKpos.ne']

end FiniteProductAsymptotics

end Papers.arxiv_2602_09127
