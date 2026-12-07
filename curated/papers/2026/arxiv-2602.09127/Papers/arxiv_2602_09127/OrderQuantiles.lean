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

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile

/-!
# Descending Order Statistics, Top-$B$ Selection, and Quantile Upper-Tail Means

Descending order statistics, canonical top-$B$ subset selection and measurability, finite subset
sum bounds, $(1 - \alpha)$-quantiles, upper-tail means $m_G(\alpha)$, leverage constants
$c_G(p, \alpha)$, Expected Shortfall / quantile-integral identities for atomless score laws, and
log-odds (`logit` / `Real.sigmoid`) inversion lemmas for `arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.descOrderStatistic`, `topBSum`, `topBSet`, `topBMask`: descending
  order statistics, top-$B$ sums, and canonical top-$B$ index sets / masks.
- `Papers.arxiv_2602_09127.sum_le_topBSum_of_card_eq`, `sum_le_topBSum_of_card_le_of_nonneg`,
  `topBSet_comp_strictMono`, `measurable_topBSet`, `measurable_topBMask`: deterministic optimality,
  strict-monotone invariance, and Borel measurability of top-$B$ selection.
- `Papers.arxiv_2602_09127.upperQuantileLevel`, `tailMean`, `tailMeanRV`, `leverageConst`,
  `logit`: $(1 - \alpha)$-quantile $q_\alpha$, upper-tail mean $m_G(\alpha)$, leverage constant
  $c_G(p, \alpha)$, and natural log-odds.
- `Papers.arxiv_2602_09127.tailMean_eq_expectedShortfall`,
  `setIntegral_Ici_quantile_eq_intervalIntegral`: equivalence between the upper-tail mean
  $m_G(\alpha)$ and $\frac{1}{\alpha} \int_{1-\alpha}^1 Q(u) \, du$ for atomless laws.

## Source correspondence

- `sections/theory.tex`: quantile $q_\alpha$, upper-tail mean `\label{eq:tail-mean}`, leverage
  constant `\label{eq:cG}`, haystack rewrite `\label{eq:haystack-rewrite}`.
- `sections/tight_region.tex`: order statistics in `\label{thm:optimal-hitrate}` and quantile
  tail integral in `\label{cor:single-letter}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_09127

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section DescendingOrderStatistics

/-- Descending order statistic $x_{(k)}$ ($0$-indexed from largest to smallest) of a tuple
$x : \mathrm{Fin}\,K \to \mathbb{R}$, defined via `TauCeti.orderStatistic k.rev x`. -/
noncomputable def descOrderStatistic {K : ℕ} (k : Fin K) (x : Fin K → ℝ) : ℝ :=
  TauCeti.orderStatistic k.rev x

lemma descOrderStatistic_def {K : ℕ} (k : Fin K) (x : Fin K → ℝ) :
    descOrderStatistic k x = TauCeti.orderStatistic k.rev x := by rfl

/-- Descending order statistics are antitone in the rank index $k$. -/
theorem descOrderStatistic_antitone {K : ℕ} (x : Fin K → ℝ) :
    Antitone (fun k : Fin K ↦ descOrderStatistic k x) := by
  intro i j hij
  simp only [descOrderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x (Fin.rev_anti hij)

/-- Each descending order statistic is a measurable function of the sample vector. -/
theorem measurable_descOrderStatistic {K : ℕ} (k : Fin K) :
    Measurable (descOrderStatistic k : (Fin K → ℝ) → ℝ) :=
  TauCeti.measurable_orderStatistic k.rev

/-- Descending order statistics commute with any monotone function
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem descOrderStatistic_comp_monotone {K : ℕ} {f : ℝ → ℝ} (hf : Monotone f) (k : Fin K)
    (x : Fin K → ℝ) :
    descOrderStatistic k (f ∘ x) = f (descOrderStatistic k x) := by
  rw [descOrderStatistic_def, descOrderStatistic_def]
  exact TauCeti.orderStatistic_comp_of_monotone f hf k.rev x

/-- Sum of any function $g$ over all descending order statistics equals the sum over all
coordinates. -/
theorem sum_descOrderStatistic {K : ℕ} (g : ℝ → ℝ) (x : Fin K → ℝ) :
    (∑ k : Fin K, g (descOrderStatistic k x)) = ∑ i : Fin K, g (x i) := by
  simp only [descOrderStatistic_def, TauCeti.orderStatistic_def]
  exact ((Tuple.sort x).symm.trans Fin.revPerm).symm.sum_comp fun i ↦ g (x i)

/-- Sum $\sum_{\ell=1}^{\min(B, K)} x_{(\ell)}$ of the top $B$ descending order statistics of
$x : \mathrm{Fin}\,K \to \mathbb{R}$. -/
noncomputable def topBSum (B : ℕ) {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, if (k : ℕ) < B then descOrderStatistic k x else 0

lemma topBSum_def (B : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    topBSum B x = ∑ k : Fin K, if (k : ℕ) < B then descOrderStatistic k x else 0 := by rfl

@[simp]
theorem topBSum_zero {K : ℕ} (x : Fin K → ℝ) : topBSum 0 x = 0 := by
  simp [topBSum_def]

/-- `topBSum B` is a measurable function of the sample vector
$x : \mathrm{Fin}\,K \to \mathbb{R}$. -/
theorem measurable_topBSum (B : ℕ) (K : ℕ) :
    Measurable (topBSum B : (Fin K → ℝ) → ℝ) := by
  unfold topBSum
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  by_cases hk : (k : ℕ) < B
  · simp only [hk, ↓reduceIte]
    exact measurable_descOrderStatistic k
  · simp only [hk, ↓reduceIte]
    exact measurable_const

/-- Canonical verified index set $\mathcal{B} \subseteq \mathrm{Fin}\,K$ of the top $\min(B, K)$
coordinates of $x : \mathrm{Fin}\,K \to \mathbb{R}$, breaking ties deterministically via
`Tuple.sort`. -/
noncomputable def topBSet (B : ℕ) {K : ℕ} (x : Fin K → ℝ) : Finset (Fin K) :=
  (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < B).map
    ⟨fun k : Fin K ↦ Tuple.sort x k.rev,
      (Tuple.sort x).injective.comp (Fin.rev_injective (n := K))⟩

lemma topBSet_def (B : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    topBSet B x =
      (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < B).map
        ⟨fun k : Fin K ↦ Tuple.sort x k.rev,
          (Tuple.sort x).injective.comp (Fin.rev_injective (n := K))⟩ := by rfl

/-- Boolean indicator mask of `topBSet B x`. -/
noncomputable def topBMask (B : ℕ) {K : ℕ} (x : Fin K → ℝ) : Fin K → Bool :=
  fun i ↦ decide (i ∈ topBSet B x)

@[simp]
theorem topBMask_apply (B : ℕ) {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    topBMask B x i = decide (i ∈ topBSet B x) := by rfl

/-- The cardinality of `topBSet B x` is $\min(B, K)$. -/
theorem card_topBSet_eq_min (B : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    (topBSet B x).card = min B K := by
  rw [topBSet_def, Finset.card_map]
  have hbij : (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < B).card =
      (Finset.range (min B K)).card := by
    refine Finset.card_bij (fun k _ ↦ (k : ℕ)) (fun k hk ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) ?_
    · rw [Finset.mem_filter] at hk
      exact Finset.mem_range.2 (lt_min hk.2 k.isLt)
    · intro n hn
      rw [Finset.mem_range, lt_min_iff] at hn
      exact ⟨⟨n, hn.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn.1⟩, rfl⟩
  simpa using hbij

/-- When $B \le K$, `topBSet B x` has exact cardinality $B$. -/
theorem card_topBSet {B K : ℕ} (hBK : B ≤ K) (x : Fin K → ℝ) :
    (topBSet B x).card = B := by
  rw [card_topBSet_eq_min, Nat.min_eq_left hBK]

/-- `topBSet B x` always contains at most $B$ indices. -/
theorem card_topBSet_le (B : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    (topBSet B x).card ≤ B := by
  rw [card_topBSet_eq_min]
  exact Nat.min_le_left B K

/-- The mask `topBMask B x` has at most $B$ `true` coordinates. -/
theorem sum_topBMask_le (B : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    (∑ i : Fin K, if topBMask B x i then (1 : ℕ) else 0) ≤ B := by
  have hcard : (∑ i : Fin K, if topBMask B x i then (1 : ℕ) else 0) =
      ∑ _i ∈ topBSet B x, (1 : ℕ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [topBMask_apply]
  rw [hcard, Finset.sum_const, smul_eq_mul, mul_one]
  exact card_topBSet_le B x

/-- Summing $g(x_i)$ over `topBSet B x` equals summing $g(x_{(k)})$ over the top $B$ ranks. -/
theorem sum_topBSet_apply (B : ℕ) {K : ℕ} (g : ℝ → ℝ) (x : Fin K → ℝ) :
    (∑ i ∈ topBSet B x, g (x i)) =
      ∑ k : Fin K, if (k : ℕ) < B then g (descOrderStatistic k x) else 0 := by
  rw [topBSet_def, Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [descOrderStatistic_def, TauCeti.orderStatistic_def]

/-- Summing $x_i$ over `topBSet B x` equals `topBSum B x`. -/
theorem sum_topBSet_eq_topBSum (B : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    (∑ i ∈ topBSet B x, x i) = topBSum B x := by
  simpa [topBSum_def] using sum_topBSet_apply B id x

/-- Post-composing a tuple with a strictly increasing function preserves `Tuple.sort` identically
(even in the presence of ties). -/
theorem tuple_sort_comp_strictMono {K : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ) (x : Fin K → ℝ) :
    Tuple.sort (φ ∘ x) = Tuple.sort x := by
  symm
  rw [Tuple.eq_sort_iff]
  refine ⟨hφ.monotone.comp (Tuple.monotone_sort x), fun i j hij heq ↦ ?_⟩
  exact Tuple.isStable_sort x hij (hφ.injective heq)

/-- Post-composing a tuple with a strictly increasing function preserves `topBSet` identically. -/
theorem topBSet_comp_strictMono {K : ℕ} (B : ℕ) {φ : ℝ → ℝ} (hφ : StrictMono φ) (x : Fin K → ℝ) :
    topBSet B (φ ∘ x) = topBSet B x := by
  simp [topBSet_def, tuple_sort_comp_strictMono hφ x]

/-- Post-composing a tuple with a strictly increasing function preserves `topBMask` identically. -/
theorem topBMask_comp_strictMono {K : ℕ} (B : ℕ) {φ : ℝ → ℝ} (hφ : StrictMono φ) (x : Fin K → ℝ) :
    topBMask B (φ ∘ x) = topBMask B x := by
  ext i
  simp [topBMask_apply, topBSet_comp_strictMono B hφ x]

private lemma measurableSet_tupleSort_eq {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    MeasurableSet {x : Fin K → ℝ | Tuple.sort x = σ} := by
  have heq : {x : Fin K → ℝ | Tuple.sort x = σ} =
      (⋂ (i : Fin K) (j : Fin K) (_ : i ≤ j),
        {x : Fin K → ℝ | x (σ i) ≤ x (σ j)}) ∩
      (⋂ (i : Fin K) (j : Fin K) (_ : i ≤ j) (_ : σ j < σ i),
        {x : Fin K → ℝ | x (σ i) ≠ x (σ j)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, ← eq_comm (a := σ),
      Tuple.eq_sort_iff]
    refine ⟨fun ⟨hmono, hstab⟩ ↦ ⟨fun i j hij ↦ hmono hij, fun i j hij hlt hxeq ↦ ?_⟩,
      fun ⟨hmono, hstrict⟩ ↦ ⟨fun i j hij ↦ hmono i j hij, fun i j hij hxeq ↦ ?_⟩⟩
    · exact not_le_of_gt hlt (hstab hij hxeq)
    · by_contra hlt
      exact hstrict i j hij (lt_of_not_ge hlt) hxeq
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact isClosed_le (continuous_apply (σ i)) (continuous_apply (σ j)) |>.measurableSet
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (isClosed_eq (continuous_apply (σ i)) (continuous_apply (σ j))).isOpen_compl.measurableSet

private lemma measurableSet_topBSet_singleton {K : ℕ} (B : ℕ) (s : Finset (Fin K)) :
    MeasurableSet (topBSet B ⁻¹' ({s} : Set (Finset (Fin K)))) := by
  have hunion : (topBSet B ⁻¹' ({s} : Set (Finset (Fin K)))) =
      ⋃ (σ : Equiv.Perm (Fin K))
        (_ : (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < B).map
          ⟨fun k : Fin K ↦ σ k.rev, σ.injective.comp (Fin.rev_injective (n := K))⟩ = s),
        {x : Fin K → ℝ | Tuple.sort x = σ} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      topBSet_def]
    exact ⟨fun h ↦ ⟨Tuple.sort x, h, rfl⟩, fun ⟨σ, hs, hx⟩ ↦ by subst hx; exact hs⟩
  rw [hunion]
  exact MeasurableSet.iUnion fun σ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_tupleSort_eq σ

/-- The canonical top-$B$ index set is Borel measurable in the score vector
$x : \mathrm{Fin}\,K \to \mathbb{R}$. -/
theorem measurable_topBSet (B K : ℕ) :
    Measurable (topBSet B : (Fin K → ℝ) → Finset (Fin K)) := by
  intro S _
  have hS : S = ⋃ s ∈ S, ({s} : Set (Finset (Fin K))) := by
    ext s
    simp
  rw [hS, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.toFinite S).countable
    fun s _ ↦ measurableSet_topBSet_singleton B s

/-- The canonical top-$B$ indicator mask is Borel measurable in
$x : \mathrm{Fin}\,K \to \mathbb{R}$. -/
theorem measurable_topBMask (B K : ℕ) :
    Measurable (topBMask B : (Fin K → ℝ) → Fin K → Bool) := by
  rw [measurable_pi_iff]
  intro i S _
  have hS : (fun x : Fin K → ℝ ↦ topBMask B x i) ⁻¹' S =
      topBSet B ⁻¹' {s : Finset (Fin K) | decide (i ∈ s) ∈ S} := by rfl
  rw [hS]
  exact measurable_topBSet B K (Set.toFinite _).measurableSet

/-- For any subset $s \subseteq \mathrm{Fin}\,K$ of exact cardinality $B$, $\sum_{i \in s} x_i$ is
at most the sum of the $B$ largest entries `topBSum B x` (regardless of signs). -/
theorem sum_le_topBSum_of_card_eq {B K : ℕ} {s : Finset (Fin K)} (hs : s.card = B)
    (x : Fin K → ℝ) :
    (∑ i ∈ s, x i) ≤ topBSum B x := by
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · rw [Finset.card_eq_zero.1 hs]
    simp
  have hBK : B ≤ K := by
    calc B = s.card := hs.symm
      _ ≤ Fintype.card (Fin K) := s.card_le_univ
      _ = K := Fintype.card_fin K
  let π : Fin K ≃ Fin K := Fin.revPerm.trans (Tuple.sort x)
  let t : Finset (Fin K) := s.map π.symm.toEmbedding
  let t₀ : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ (k : ℕ) < B
  have hsum_s : (∑ i ∈ s, x i) = ∑ k ∈ t, descOrderStatistic k x := by
    simp only [t, Finset.sum_map, Equiv.coe_toEmbedding]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [π, descOrderStatistic_def, TauCeti.orderStatistic_def]
  have hsum_t₀ : topBSum B x = ∑ k ∈ t₀, descOrderStatistic k x := by
    rw [topBSum_def, Finset.sum_filter]
  rw [hsum_s, hsum_t₀]
  have hcard_t : t.card = B := by simp [t, hs]
  have hcard_t₀ : t₀.card = B := by
    have h := card_topBSet hBK x
    rw [topBSet_def, Finset.card_map] at h
    exact h
  have hcard_sdiff : (t \ t₀).card = (t₀ \ t).card := by
    have h1 := Finset.card_sdiff_add_card_inter t t₀
    have h2 := Finset.card_sdiff_add_card_inter t₀ t
    rw [Finset.inter_comm] at h2
    omega
  have hpiv_lt : B - 1 < K := by omega
  let pivot : Fin K := ⟨B - 1, hpiv_lt⟩
  have hpivot_val : (pivot : ℕ) = B - 1 := rfl
  have hle_left : (∑ k ∈ t \ t₀, descOrderStatistic k x) ≤
      (t \ t₀).card • descOrderStatistic pivot x := by
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
    have hk_not : ¬ (k : ℕ) < B := by
      simpa [t₀] using (Finset.mem_sdiff.1 hk).2
    have hpivot : pivot ≤ k := by
      rw [Fin.le_iff_val_le_val, hpivot_val]
      omega
    exact descOrderStatistic_antitone x hpivot
  have hle_right : (t₀ \ t).card • descOrderStatistic pivot x ≤
      ∑ k ∈ t₀ \ t, descOrderStatistic k x := by
    refine Finset.card_nsmul_le_sum _ _ _ fun k hk ↦ ?_
    have hk_lt : (k : ℕ) < B := by
      simpa [t₀] using (Finset.mem_sdiff.1 hk).1
    have hpivot : k ≤ pivot := by
      rw [Fin.le_iff_val_le_val, hpivot_val]
      omega
    exact descOrderStatistic_antitone x hpivot
  have hsdiff_le : (∑ k ∈ t \ t₀, descOrderStatistic k x) ≤
      ∑ k ∈ t₀ \ t, descOrderStatistic k x := by
    calc (∑ k ∈ t \ t₀, descOrderStatistic k x)
        ≤ (t \ t₀).card • descOrderStatistic pivot x := hle_left
      _ = (t₀ \ t).card • descOrderStatistic pivot x := by rw [hcard_sdiff]
      _ ≤ ∑ k ∈ t₀ \ t, descOrderStatistic k x := hle_right
  have ht_decomp : (∑ k ∈ t, descOrderStatistic k x) =
      (∑ k ∈ t \ t₀, descOrderStatistic k x) + ∑ k ∈ t ∩ t₀, descOrderStatistic k x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t t₀), Finset.sdiff_union_inter]
  have ht₀_decomp : (∑ k ∈ t₀, descOrderStatistic k x) =
      (∑ k ∈ t₀ \ t, descOrderStatistic k x) + ∑ k ∈ t ∩ t₀, descOrderStatistic k x := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter t₀ t),
      Finset.sdiff_union_inter]
  linarith

/-- For nonnegative entries $x_i \ge 0$, any subset $s \subseteq \mathrm{Fin}\,K$ of size at most
$B$ has sum at most `topBSum B x`. -/
theorem sum_le_topBSum_of_card_le_of_nonneg {B K : ℕ} {s : Finset (Fin K)} (hs : s.card ≤ B)
    {x : Fin K → ℝ} (hx : ∀ i : Fin K, 0 ≤ x i) :
    (∑ i ∈ s, x i) ≤ topBSum B x := by
  by_cases hBK : B ≤ K
  · obtain ⟨s', hss', hcard'⟩ := Finset.exists_superset_card_eq hs (by simpa using hBK)
    calc (∑ i ∈ s, x i)
        ≤ ∑ i ∈ s', x i := Finset.sum_le_sum_of_subset_of_nonneg hss' fun i _ _ ↦ hx i
      _ ≤ topBSum B x := sum_le_topBSum_of_card_eq hcard' x
  · have htop : topBSum B x = ∑ i : Fin K, x i := by
      have hid := sum_descOrderStatistic (fun u ↦ u) x
      rw [topBSum_def, ← hid]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkB : (k : ℕ) < B := lt_of_lt_of_le k.isLt (not_le.1 hBK).le
      simp [hkB]
    rw [htop]
    exact Finset.sum_le_univ_sum_of_nonneg hx

/-- Rockafellar–Uryasev upper bound for finite top-$B$ sums: for any threshold $t \in \mathbb{R}$,
$\mathrm{topBSum}\,B\,x \le B t + \sum_{i=1}^K \max(x_i - t, 0)$ whenever $B \le K$. -/
theorem topBSum_le_add_sum_max_sub {B K : ℕ} (hBK : B ≤ K) (x : Fin K → ℝ) (t : ℝ) :
    topBSum B x ≤ (B : ℝ) * t + ∑ i : Fin K, max (x i - t) 0 := by
  rw [← sum_topBSet_eq_topBSum B x]
  have h1 : (∑ i ∈ topBSet B x, x i) ≤ ∑ i ∈ topBSet B x, (t + max (x i - t) 0) :=
    Finset.sum_le_sum fun i _ ↦ by linarith [le_max_left (x i - t) 0]
  have h2 : (∑ i ∈ topBSet B x, (t + max (x i - t) 0)) =
      (B : ℝ) * t + ∑ i ∈ topBSet B x, max (x i - t) 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, card_topBSet hBK x, nsmul_eq_mul]
  have h3 : (∑ i ∈ topBSet B x, max (x i - t) 0) ≤ ∑ i : Fin K, max (x i - t) 0 :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_max_right _ _
  linarith

/-- Absolute value bound $|\mathrm{topBSum}\,B\,x| \le \sum_{i=1}^K |x_i|$. -/
theorem abs_topBSum_le_sum_abs (B : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    |topBSum B x| ≤ ∑ i : Fin K, |x i| := by
  rw [← sum_topBSet_eq_topBSum B x]
  calc |∑ i ∈ topBSet B x, x i|
      ≤ ∑ i ∈ topBSet B x, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin K, |x i| := Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (x i)

/-- Sum of squares over the top $B$ entries is bounded by the full sum of squares. -/
theorem sum_topBSet_sq_le (B : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    (∑ i ∈ topBSet B x, x i ^ 2) ≤ ∑ i : Fin K, x i ^ 2 :=
  Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (x i)

end DescendingOrderStatistics

section QuantileAndTailMean

/-- The $(1 - \alpha)$-quantile
$q_\alpha := \inf \{q \in \mathbb{R} : \mu((-\infty, q]) \ge 1 - \alpha\}$ of a real probability
law $\mu$, coinciding with `Measure.quantile μ (1 - α)`. -/
noncomputable def upperQuantileLevel (μ : Measure ℝ) (α : ℝ) : ℝ :=
  μ.quantile (1 - α)

lemma upperQuantileLevel_def (μ : Measure ℝ) (α : ℝ) :
    upperQuantileLevel μ α = μ.quantile (1 - α) := by rfl

/-- Upper-tail mean $m_G(\alpha) := \frac{1}{\alpha} \int_{[q_\alpha, \infty)} g \, d\mu(g)$ of a
score law $\mu$ at verification fraction $\alpha$ (`eq:tail-mean`). -/
noncomputable def tailMean (μ : Measure ℝ) (α : ℝ) : ℝ :=
  α⁻¹ * ∫ g in Set.Ici (upperQuantileLevel μ α), g ∂μ

lemma tailMean_def (μ : Measure ℝ) (α : ℝ) :
    tailMean μ α = α⁻¹ * ∫ g in Set.Ici (upperQuantileLevel μ α), g ∂μ := by rfl

/-- Random-variable wrapper $m_G(\alpha)$ for the upper-tail mean of $G : \Omega \to \mathbb{R}$
under $P$. -/
noncomputable def tailMeanRV {Ω : Type*} [MeasurableSpace Ω] (G : Ω → ℝ) (P : Measure Ω)
    (α : ℝ) : ℝ :=
  tailMean (P.map G) α

lemma tailMeanRV_def {Ω : Type*} [MeasurableSpace Ω] (G : Ω → ℝ) (P : Measure Ω) (α : ℝ) :
    tailMeanRV G P α = tailMean (P.map G) α := by rfl

/-- Score-achievability leverage constant
$c_G(p, \alpha) := \sqrt{2 \ln 2 \, p (1 - p) \alpha} \, m_G(\alpha)$ (`eq:cG`). -/
noncomputable def leverageConst (μ : Measure ℝ) (p α : ℝ) : ℝ :=
  √(2 * Real.log 2 * p * (1 - p) * α) * tailMean μ α

lemma leverageConst_def (μ : Measure ℝ) (p α : ℝ) :
    leverageConst μ p α = √(2 * Real.log 2 * p * (1 - p) * α) * tailMean μ α := by rfl

/-- Haystack rewrite (`eq:haystack-rewrite`): when $\alpha = B / K$ with $K > 0$ and $B, J \ge 0$,
$c_G(p, \alpha) \sqrt{J K B} = \sqrt{2 \ln 2 \, p (1 - p)} \, m_G(\alpha) \sqrt{J} \, B$. -/
theorem leverageConst_mul_sqrt_eq (μ : Measure ℝ) {p J K B : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hK : 0 < K) (hB : 0 ≤ B) :
    leverageConst μ p (B / K) * √(J * K * B) =
      √(2 * Real.log 2 * p * (1 - p)) * tailMean μ (B / K) * √J * B := by
  have hln2 : 0 ≤ 2 * Real.log 2 * p * (1 - p) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have : 0 ≤ 1 - p := sub_nonneg.2 hp.2
    have : 0 ≤ p := hp.1
    positivity
  have hBK : 0 ≤ B / K := div_nonneg hB hK.le
  rw [leverageConst_def, Real.sqrt_mul hln2 (B / K),
    show J * K * B = J * (K * B) by ring, Real.sqrt_mul hJ (K * B)]
  have hprod : √(B / K) * √(K * B) = B := by
    rw [← Real.sqrt_mul hBK (K * B)]
    have hcancel : B / K * (K * B) = B ^ 2 := by field_simp
    rw [hcancel, Real.sqrt_sq hB]
  calc √(2 * Real.log 2 * p * (1 - p)) * √(B / K) * tailMean μ (B / K) * (√J * √(K * B))
      = √(2 * Real.log 2 * p * (1 - p)) * tailMean μ (B / K) * √J * (√(B / K) * √(K * B)) := by
        ring
    _ = √(2 * Real.log 2 * p * (1 - p)) * tailMean μ (B / K) * √J * B := by rw [hprod]

/-- A real probability measure $\mu$ has continuous CDF if and only if $\mu$ is atomless
(`NullSingletonClass μ`). -/
theorem continuous_cdf_iff_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (cdf μ) ↔ NullSingletonClass μ := by
  refine ⟨fun hcont ↦ ⟨fun x ↦ (μ.continuousAt_cdf_iff x).1 hcont.continuousAt⟩,
    fun hno ↦ @MeasureTheory.Measure.continuous_cdf_of_noAtoms μ _ hno⟩

/-- For an atomless probability measure $\mu$ and $\alpha \in (0, 1)$,
$\mu([q_\alpha, \infty)) = \mu((q_\alpha, \infty)) = \alpha$. -/
theorem measureReal_Ici_upperQuantileLevel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    μ.real (Set.Ici (upperQuantileLevel μ α)) = α := by
  have h1 : 0 < 1 - α := sub_pos.2 hα.2
  have h2 : 1 - α < 1 := sub_lt_self 1 hα.1
  have hcdf : cdf μ (μ.quantile (1 - α)) = 1 - α := μ.cdf_quantile_of_noAtoms h1 h2
  have hIoi : μ.real (Set.Ioi (μ.quantile (1 - α))) = α := by
    rw [μ.measureReal_Ioi_eq_one_sub_cdf, hcdf]
    ring
  rw [upperQuantileLevel_def, ← Set.Ioi_union_left,
    measureReal_union (by simp) (measurableSet_singleton _)]
  simpa [Measure.real, measure_singleton] using hIoi

/-- For an atomless integrable probability measure $\mu$ and $\alpha \in (0, 1)$, the upper-tail
mean $m_G(\alpha)$ coincides with Expected Shortfall `expectedShortfall μ (1 - α)`. -/
theorem tailMean_eq_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    tailMean μ α = expectedShortfall μ (1 - α) := by
  have hβ : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.2 hα.2, sub_lt_self 1 hα.1⟩
  rw [← rockafellarUryasevObj_valueAtRisk hint hβ, rockafellarUryasevObj_apply, valueAtRisk_apply]
  have hsub : (1 - (1 - α))⁻¹ = α⁻¹ := by ring_nf
  rw [hsub]
  set q := μ.quantile (1 - α)
  have hmax : (∫ x, max (x - q) 0 ∂μ) = ∫ x in Set.Ici q, (x - q) ∂μ := by
    have hfun : (fun x : ℝ ↦ max (x - q) 0) = Set.indicator (Set.Ici q) (fun x ↦ x - q) := by
      ext x
      by_cases hxq : q ≤ x
      · rw [Set.indicator_of_mem hxq, max_eq_left (sub_nonneg.2 hxq)]
      · rw [Set.indicator_of_notMem hxq, max_eq_right (sub_nonpos.2 (le_of_not_ge hxq))]
    rw [hfun, integral_indicator measurableSet_Ici]
  have hint_x : IntegrableOn (fun x : ℝ ↦ x) (Set.Ici q) μ := hint.integrableOn
  have hconst_on : IntegrableOn (fun _ : ℝ ↦ q) (Set.Ici q) μ := integrableOn_const
  rw [hmax, integral_sub hint_x hconst_on, setIntegral_const, smul_eq_mul]
  have hmeas : μ.real (Set.Ici q) = α := measureReal_Ici_upperQuantileLevel μ hα
  rw [hmeas, tailMean_def, upperQuantileLevel_def]
  have hα0 : α ≠ 0 := hα.1.ne'
  field_simp
  ring

/-- For an atomless integrable probability measure $\mu$ and $\alpha \in (0, 1)$,
$\int_{[q_\alpha, \infty)} x \, d\mu(x) = \int_{1 - \alpha}^1 Q_\mu(u) \, du$. -/
theorem setIntegral_Ici_quantile_eq_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∫ x in Set.Ici (upperQuantileLevel μ α), x ∂μ) = ∫ u in (1 - α)..1, μ.quantile u := by
  have hES := tailMean_eq_expectedShortfall hint hα
  rw [tailMean_def, expectedShortfall_apply, show (1 - (1 - α))⁻¹ = α⁻¹ by ring_nf] at hES
  have hα0 : α⁻¹ ≠ 0 := inv_ne_zero hα.1.ne'
  have heq : (∫ x in Set.Ici (upperQuantileLevel μ α), x ∂μ) =
      ∫ u in Set.Ioo (1 - α) 1, μ.quantile u := mul_left_cancel₀ hα0 hES
  rw [heq, intervalIntegral.integral_of_le (by linarith [hα.1] : 1 - α ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Natural log-odds $\mathrm{logit}(p) = \ln \frac{p}{1 - p}$. -/
noncomputable def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

lemma logit_def (p : ℝ) : logit p = Real.log (p / (1 - p)) := by rfl

/-- On $(0, 1)$, `Real.sigmoid` is a left inverse to `logit`. -/
theorem sigmoid_logit {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Real.sigmoid (logit p) = p := by
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.2 hp.2
  have hdiv : 0 < p / (1 - p) := div_pos hp0 hp1
  rw [Real.sigmoid_def, logit_def, Real.exp_neg, Real.exp_log hdiv]
  field_simp
  ring

/-- `logit` is a left inverse to `Real.sigmoid` on all of $\mathbb{R}$. -/
theorem logit_sigmoid (x : ℝ) :
    logit (Real.sigmoid x) = x := by
  rw [logit_def, Real.sigmoid_def]
  have h1 : (1 + Real.exp (-x))⁻¹ / (1 - (1 + Real.exp (-x))⁻¹) = Real.exp x := by
    rw [Real.exp_neg]
    have hexp : 0 < Real.exp x := Real.exp_pos x
    field_simp
    ring
  rw [h1, Real.log_exp]

end QuantileAndTailMean

end Papers.arxiv_2602_09127
