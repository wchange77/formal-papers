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

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2609_25388.LambdaRegularity

/-!
# Partition of Bounded Conditional Mean

This module formalizes the constructive directed bin-graph partition lemma (Lemma 3.4, Appendix A)
of `arXiv:2609.25388v2`:

- Discretizing `[0, 1]` into `K = max 1 ⌊1 / (4 ε)⌋` closed bins `[(i - 1) / K, i / K]`,
  every bin admits either a rightward directed edge (conditional mean above bin midpoint or adjacent
  mass ratio at most `3`) or a leftward directed edge.
- Grouping maximal bidirectional anchor intervals and truncating one-way chains at depth
  `⌈log(3 / δ)⌉` yields a family `ℐ ⊆ gridCandidates K` with `|ℐ| ≤ K`, pairwise disjoint open
  interiors, positive prediction masses, `ε`-interior conditional means (except at endpoints `0`
  and `1`), uncovered probability mass at most `δ`, and widths in `[4 ε, 56 ε log(3 / δ)]`.

## Main declarations

- `Papers.arxiv_2609_25388.exists_partition_bounded_cond_mean`: constructive partition theorem
  (Lemma 3.4).

## Source correspondence

- `sections/4-consistency.tex` and
  `sections/proofs/proofs_4-consistency/proof_lem_dist-regularity.tex`:
  - Lemma 3.4: `exists_partition_bounded_cond_mean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

/-! ### Partition of Bounded Conditional Mean (`\label{lem:dist-regularity}`) -/

section PartitionBoundedCondMean

private lemma sum_geom_one_third_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 3 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_geom_one_third_shift_le (M n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 3 : ℝ) ^ (M + 1 + j) ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M := by
  have h_eq : ∑ j ∈ Finset.range n, (1 / 3 : ℝ) ^ (M + 1 + j) =
      (1 / 3 : ℝ) ^ M * ∑ j ∈ Finset.range n, (1 / 3 : ℝ) ^ (j + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show M + 1 + j = M + (j + 1) by omega, pow_add]
  rw [h_eq, sum_geom_one_third_eq]
  have h_pow : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n := by positivity
  have h_powM : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ M := by positivity
  nlinarith

private lemma left_chain_decay {q : ℕ → ℝ} {u l : ℕ}
    (h_step : ∀ k, u ≤ k → k < l → 3 * q k ≤ q (k + 1)) :
    ∀ d ≤ l - u, q (l - d) ≤ (1 / 3 : ℝ) ^ d * q l := by
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd; have h_ih := ih (by omega)
    have h_mult := h_step (l - (d + 1)) (by omega) (by omega)
    rw [show l - (d + 1) + 1 = l - d by omega] at h_mult; rw [pow_succ]; linarith

private lemma right_chain_decay {q : ℕ → ℝ} {r v₀ : ℕ}
    (h_step : ∀ k, r ≤ k → k < v₀ → 3 * q (k + 1) ≤ q k) :
    ∀ d ≤ v₀ - r, q (r + d) ≤ (1 / 3 : ℝ) ^ d * q r := by
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd; have h_ih := ih (by omega)
    have h_mult := h_step (r + d) (by omega) (by omega)
    rw [show r + d + 1 = r + (d + 1) by omega] at h_mult; rw [pow_succ]; linarith

private lemma sum_Ico_left_chain_le {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) {u l M : ℕ} (hul : u ≤ l)
    (h_step : ∀ k, u ≤ k → k < l → 3 * q k ≤ q (k + 1)) :
    ∑ k ∈ Finset.Ico u (max u (l - M)), q k ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * q l := by
  by_cases hM : l - u ≤ M
  · rw [max_eq_left (by omega), Finset.Ico_self, Finset.sum_empty]
    have := hq l; positivity
  · push Not at hM; rw [max_eq_right (by omega)]
    set N := l - M - u
    have h_img : Finset.Ico u (l - M) = (Finset.range N).image (fun j ↦ l - (M + 1 + j)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨l - M - 1 - k, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
    have h_inj : Set.InjOn (fun j ↦ l - (M + 1 + j)) (Finset.range N) := by
      intro j₁ hj₁ j₂ hj₂ h_eq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at h_eq; omega
    rw [h_img, Finset.sum_image h_inj]
    calc ∑ j ∈ Finset.range N, q (l - (M + 1 + j))
      _ ≤ ∑ j ∈ Finset.range N, (1 / 3 : ℝ) ^ (M + 1 + j) * q l :=
        Finset.sum_le_sum fun j hj ↦
          left_chain_decay h_step (M + 1 + j) (by rw [Finset.mem_range] at hj; omega)
      _ = (∑ j ∈ Finset.range N, (1 / 3 : ℝ) ^ (M + 1 + j)) * q l := (Finset.sum_mul _ _ _).symm
      _ ≤ ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M) * q l :=
        mul_le_mul_of_nonneg_right (sum_geom_one_third_shift_le M N) (hq l)

private lemma sum_Ioc_right_chain_le {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) {r v₀ M : ℕ} (hrv : r ≤ v₀)
    (h_step : ∀ k, r ≤ k → k < v₀ → 3 * q (k + 1) ≤ q k) :
    ∑ k ∈ Finset.Ioc (min v₀ (r + M)) v₀, q k ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * q r := by
  by_cases hM : v₀ - r ≤ M
  · rw [min_eq_left (by omega), Finset.Ioc_self, Finset.sum_empty]
    have := hq r; positivity
  · push Not at hM; rw [min_eq_right (by omega)]
    set N := v₀ - (r + M)
    have h_img : Finset.Ioc (r + M) v₀ = (Finset.range N).image (fun j ↦ r + (M + 1 + j)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨k - (r + M + 1), by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
    have h_inj : Set.InjOn (fun j ↦ r + (M + 1 + j)) (Finset.range N) := by
      intro j₁ _ j₂ _ h_eq; dsimp only at h_eq; omega
    rw [h_img, Finset.sum_image h_inj]
    calc ∑ j ∈ Finset.range N, q (r + (M + 1 + j))
      _ ≤ ∑ j ∈ Finset.range N, (1 / 3 : ℝ) ^ (M + 1 + j) * q r :=
        Finset.sum_le_sum fun j hj ↦
          right_chain_decay h_step (M + 1 + j) (by rw [Finset.mem_range] at hj; omega)
      _ = (∑ j ∈ Finset.range N, (1 / 3 : ℝ) ^ (M + 1 + j)) * q r := (Finset.sum_mul _ _ _).symm
      _ ≤ ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M) * q r :=
        mul_le_mul_of_nonneg_right (sum_geom_one_third_shift_le M N) (hq r)

private lemma single_interval_slice_bound
    {R L : ℕ → Prop} {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) {u l r v₀ : ℕ} (M : ℕ)
    (hul : u ≤ l) (hlr : l < r) (hrv : r ≤ v₀) (hrl_len : r - l ≤ 2)
    (hR : ∀ k, u ≤ k → k ≤ l → R k) (h_stepL : ∀ k, u ≤ k → k < l → 3 * q k ≤ q (k + 1))
    (hL : ∀ k, r ≤ k → k ≤ v₀ → L k) (h_stepR : ∀ k, r ≤ k → k < v₀ → 3 * q (k + 1) ≤ q k) :
    let s := max u (l - M); let t := min v₀ (r + M)
    u ≤ s ∧ s < t ∧ t ≤ v₀ ∧ t - s + 1 ≤ 2 * M + 3 ∧ R s ∧ L t ∧
      ∑ k ∈ (Finset.Icc u v₀) \ (Finset.Icc s t), q k ≤
        (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * ∑ k ∈ Finset.Icc u v₀, q k := by
  intro s t
  have hus : u ≤ s := le_max_left u (l - M)
  have hsl : s ≤ l := max_le hul (Nat.sub_le l M)
  have hrt : r ≤ t := le_min hrv (Nat.le_add_right r M)
  have htv : t ≤ v₀ := min_le_left v₀ (r + M)
  have hst : s < t := lt_of_le_of_lt hsl (lt_of_lt_of_le hlr hrt)
  have hlen : t - s + 1 ≤ 2 * M + 3 := by
    have h1 : l - M ≤ s := le_max_right u (l - M)
    have h2 : t ≤ r + M := min_le_right v₀ (r + M)
    omega
  have h_sdiff : (Finset.Icc u v₀) \ (Finset.Icc s t) = Finset.Ico u s ∪ Finset.Ioc t v₀ := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have h_disj : Disjoint (Finset.Ico u s) (Finset.Ioc t v₀) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk₁ hk₂; omega
  have h_pair_sub : ({l, r} : Finset ℕ) ⊆ Finset.Icc u v₀ := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]; rcases hk with rfl | rfl <;> omega
  have h_pair_le : q l + q r ≤ ∑ k ∈ Finset.Icc u v₀, q k := by
    rw [← Finset.sum_pair (ne_of_lt hlr)]
    exact Finset.sum_le_sum_of_subset_of_nonneg h_pair_sub (fun k _ _ ↦ hq k)
  refine ⟨hus, hst, htv, hlen, hR s hus hsl, hL t hrt htv, ?_⟩
  rw [h_sdiff, Finset.sum_union h_disj]
  calc ∑ k ∈ Finset.Ico u s, q k + ∑ k ∈ Finset.Ioc t v₀, q k
    _ ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * q l + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * q r :=
      add_le_add (sum_Ico_left_chain_le hq hul h_stepL) (sum_Ioc_right_chain_le hq hrv h_stepR)
    _ = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * (q l + q r) := by ring
    _ ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * ∑ k ∈ Finset.Icc u v₀, q k :=
      mul_le_mul_of_nonneg_left h_pair_le (by positivity)

private lemma exists_slice_params
    {R L : ℕ → Prop} {q : ℕ → ℝ} (hRL : ∀ i, R i ∨ L i)
    (h_not_L : ∀ i, ¬ L i → 3 * q (i - 1) ≤ q i) (h_not_R : ∀ i, ¬ R i → 3 * q (i + 1) ≤ q i)
    {u v : ℕ} (huv : u < v) (hRu : R u) (hLv : L v) :
    ∃ l r v₀ : ℕ, u ≤ l ∧ l < r ∧ r ≤ v₀ ∧ v₀ ≤ v ∧ r - l ≤ 2 ∧
      (∀ k, u ≤ k → k ≤ l → R k) ∧ (∀ k, u ≤ k → k < l → 3 * q k ≤ q (k + 1)) ∧
      (∀ k, r ≤ k → k ≤ v₀ → L k) ∧ (∀ k, r ≤ k → k < v₀ → 3 * q (k + 1) ≤ q k) ∧
      (v₀ < v → v₀ + 1 < v ∧ R (v₀ + 1)) := by
  classical
  have h_exL : ∃ m, u < m ∧ m ≤ v ∧ L m := ⟨v, huv, le_rfl, hLv⟩
  set m := Nat.find h_exL
  have hm_spec : u < m ∧ m ≤ v ∧ L m := Nat.find_spec h_exL
  set l := m - 1
  have hm_eq : m = l + 1 := by omega
  have hul : u ≤ l := by omega
  have hLl1 : L (l + 1) := hm_eq ▸ hm_spec.2.2
  have h_notL_prefix : ∀ k, u < k → k ≤ l → ¬ L k :=
    fun k hku hkl hLk ↦ Nat.find_min h_exL (by omega) ⟨hku, by omega, hLk⟩
  have hR_prefix : ∀ k, u ≤ k → k ≤ l → R k := fun k hku hkl ↦ by
    rcases eq_or_lt_of_le hku with rfl | hlt
    · exact hRu
    · exact (hRL k).resolve_right (h_notL_prefix k hlt hkl)
  have h_stepL : ∀ k, u ≤ k → k < l → 3 * q k ≤ q (k + 1) :=
    fun k _ _ ↦ by simpa using h_not_L (k + 1) (h_notL_prefix (k + 1) (by omega) (by omega))
  by_cases h_b1 : l + 2 < v ∧ R (l + 2)
  · refine ⟨l, l + 1, l + 1, hul, by omega, le_rfl, by omega, by omega,
      hR_prefix, h_stepL, fun k h1 h2 ↦ (show k = l + 1 by omega) ▸ hLl1,
      fun _ h1 h2 ↦ by omega, fun _ ↦ h_b1⟩
  · by_cases h_b2 : l + 1 = v ∨ l + 2 = v
    · refine ⟨l, v, v, hul, by omega, le_rfl, le_rfl, by omega,
        hR_prefix, h_stepL, fun k h1 h2 ↦ (show k = v by omega) ▸ hLv,
        fun _ h1 h2 ↦ by omega, fun hlt ↦ by omega⟩
    · have hl2_lt : l + 2 < v := by omega
      have h_not_Rl2 : ¬ R (l + 2) := fun hR2 ↦ h_b1 ⟨hl2_lt, hR2⟩
      set r : ℕ := if R (l + 1) then l + 2 else l + 1
      have hlr : l < r := by dsimp [r]; split_ifs <;> omega
      have hrl_len : r - l ≤ 2 := by dsimp [r]; split_ifs <;> omega
      have hrv : r < v := by dsimp [r]; split_ifs <;> omega
      have h_not_Rr : ¬ R r := by
        dsimp [r]; split_ifs with hR1
        · exact h_not_Rl2
        · exact hR1
      by_cases h_exR : ∃ w, r < w ∧ w < v ∧ R w
      · set w := Nat.find h_exR
        have hw_spec : r < w ∧ w < v ∧ R w := Nat.find_spec h_exR
        set v₀ := w - 1
        have h_notR_chain : ∀ k, r ≤ k → k ≤ v₀ → ¬ R k := fun k hrk hkv₀ hRk ↦ by
          rcases eq_or_lt_of_le hrk with rfl | hlt
          · exact h_not_Rr hRk
          · exact Nat.find_min h_exR (by omega) ⟨hlt, by omega, hRk⟩
        refine ⟨l, r, v₀, hul, hlr, by omega, by omega, hrl_len, hR_prefix, h_stepL,
          fun k hrk hkv₀ ↦ (hRL k).resolve_left (h_notR_chain k hrk hkv₀),
          fun k hrk hkv₀ ↦ h_not_R k (h_notR_chain k hrk hkv₀.le),
          fun _ ↦ ⟨by omega, (show v₀ + 1 = w by omega) ▸ hw_spec.2.2⟩⟩
      · have h_notR_all : ∀ k, r ≤ k → k < v → ¬ R k := fun k hrk hkv hRk ↦ by
          rcases eq_or_lt_of_le hrk with rfl | hlt
          · exact h_not_Rr hRk
          · exact h_exR ⟨k, hlt, hkv, hRk⟩
        have hL_chain : ∀ k, r ≤ k → k ≤ v → L k := fun k hrk hkv ↦ by
          rcases eq_or_lt_of_le hkv with rfl | hlt
          · exact hLv
          · exact (hRL k).resolve_left (h_notR_all k hrk hlt)
        refine ⟨l, r, v, hul, hlr, hrv.le, le_rfl, hrl_len, hR_prefix, h_stepL, hL_chain,
          fun k hrk hkv ↦ h_not_R k (h_notR_all k hrk hkv), fun hlt ↦ by omega⟩

private lemma exists_index_partition
    {R L : ℕ → Prop} {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) (hRL : ∀ i, R i ∨ L i)
    (h_not_L : ∀ i, ¬ L i → 3 * q (i - 1) ≤ q i) (h_not_R : ∀ i, ¬ R i → 3 * q (i + 1) ≤ q i)
    (M : ℕ) :
    ∀ d u v : ℕ, v - u = d → u < v → R u → L v →
      ∃ P_idx : Finset (ℕ × ℕ),
        (∀ st ∈ P_idx, u ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ v ∧
          st.2 - st.1 + 1 ≤ 2 * M + 3 ∧ R st.1 ∧ L st.2) ∧
        ((P_idx : Set (ℕ × ℕ)).PairwiseDisjoint fun st ↦ Finset.Icc st.1 st.2) ∧
        (∑ k ∈ (Finset.Icc u v) \ (P_idx.biUnion fun st ↦ Finset.Icc st.1 st.2), q k ≤
          (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * ∑ k ∈ Finset.Icc u v, q k) := by
  classical
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u v hd huv hRu hLv
    obtain ⟨l, r, v₀, hul, hlr, hrv₀, hv₀v, hrl_len, hR_pre, h_stepL, hL_post, h_stepR, hR_next⟩ :=
      exists_slice_params hRL h_not_L h_not_R huv hRu hLv
    set s := max u (l - M); set t := min v₀ (r + M)
    obtain ⟨hus, hst, htv₀, hlen, hRs, hLt, h_slice_sum⟩ :=
      single_interval_slice_bound hq M hul hlr hrv₀ hrl_len hR_pre h_stepL hL_post h_stepR
    rcases eq_or_lt_of_le hv₀v with rfl | hv₀_lt
    · refine ⟨{(s, t)}, ?_, by simp, by simpa using h_slice_sum⟩
      intro st hst_mem; rw [Finset.mem_singleton] at hst_mem; subst hst_mem
      exact ⟨hus, hst, htv₀, hlen, hRs, hLt⟩
    · obtain ⟨hv₀1_lt, hRv₀1⟩ := hR_next hv₀_lt
      obtain ⟨P', hP'_props, hP'_disj, hP'_sum⟩ :=
        ih (v - (v₀ + 1)) (by omega) (v₀ + 1) v rfl hv₀1_lt hRv₀1 hLv
      refine ⟨insert (s, t) P', ?_, ?_, ?_⟩
      · intro st hst_mem
        rcases Finset.mem_insert.mp hst_mem with rfl | h_in
        · exact ⟨hus, hst, htv₀.trans hv₀_lt.le, hlen, hRs, hLt⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP'_props st h_in
          exact ⟨by omega, h2, h3, h4, h5, h6⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hP'_disj, fun st hst_in _ ↦ ?_⟩
        obtain ⟨h1, _, _, _, _, _⟩ := hP'_props st hst_in
        rw [Finset.disjoint_left]; intro k hk₁ hk₂; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · have h_sdiff_eq :
            (Finset.Icc u v) \ ((insert (s, t) P').biUnion fun st ↦ Finset.Icc st.1 st.2) =
              ((Finset.Icc u v₀) \ (Finset.Icc s t)) ∪
                ((Finset.Icc (v₀ + 1) v) \ (P'.biUnion fun st ↦ Finset.Icc st.1 st.2)) := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.biUnion_insert, Finset.mem_union,
            Finset.mem_biUnion, Prod.exists]
          constructor
          · rintro ⟨⟨hku, hkv⟩, h_not⟩
            rw [not_or] at h_not
            by_cases hkv₀ : k ≤ v₀
            · exact Or.inl ⟨⟨hku, hkv₀⟩, h_not.1⟩
            · exact Or.inr ⟨⟨by omega, hkv⟩,
                fun ⟨a, b, hab, hka, hkb⟩ ↦ h_not.2 ⟨a, b, hab, hka, hkb⟩⟩
          · rintro (⟨⟨hku, hkv₀⟩, h_not_st⟩ | ⟨⟨hkv₀1, hkv⟩, h_not_P'⟩)
            · refine ⟨⟨hku, by omega⟩, ?_⟩
              rintro (⟨hks, hkt⟩ | ⟨a, b, hab, hka, _hkb⟩)
              · exact h_not_st ⟨hks, hkt⟩
              · have := (hP'_props (a, b) hab).1; dsimp at this; omega
            · refine ⟨⟨by omega, hkv⟩, ?_⟩
              rintro (⟨_hks, hkt⟩ | ⟨a, b, hab, hka, hkb⟩)
              · omega
              · exact h_not_P' ⟨a, b, hab, hka, hkb⟩
        have h_disj_sdiff :
            Disjoint ((Finset.Icc u v₀) \ (Finset.Icc s t))
              ((Finset.Icc (v₀ + 1) v) \ (P'.biUnion fun st ↦ Finset.Icc st.1 st.2)) := by
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂; simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk₁ hk₂; omega
        have h_union_Icc : Finset.Icc u v₀ ∪ Finset.Icc (v₀ + 1) v = Finset.Icc u v := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have h_disj_Icc : Disjoint (Finset.Icc u v₀) (Finset.Icc (v₀ + 1) v) := by
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        rw [h_sdiff_eq, Finset.sum_union h_disj_sdiff, ← h_union_Icc,
          Finset.sum_union h_disj_Icc, mul_add]
        exact add_le_add h_slice_sum hP'_sum

variable {Ω : Type*} [MeasurableSpace Ω]

private def binSet (K i : ℕ) : Set ℝ :=
  Set.Icc (((i - 1 : ℕ) : ℝ) / (K : ℝ)) ((i : ℝ) / (K : ℝ))

private def binMass (μ : Measure Ω) (Z : Ω → ℝ) (K i : ℕ) : ℝ :=
  μ.real {ω | Z ω ∈ binSet K i}

private lemma binMass_nonneg (μ : Measure Ω) (Z : Ω → ℝ) (K i : ℕ) :
    0 ≤ binMass μ Z K i := measureReal_nonneg

private def edgeRight (μ : Measure Ω) (Z : Ω → ℝ) (K i : ℕ) : Prop :=
  i ≤ 1 ∨ (((i : ℝ) - 1 / 2) / (K : ℝ)) * binMass μ Z K i ≤
    ∫ ω in {ω | Z ω ∈ binSet K i}, Z ω ∂μ ∨ binMass μ Z K i ≤ 3 * binMass μ Z K (i + 1)

private def edgeLeft (μ : Measure Ω) (Z : Ω → ℝ) (K i : ℕ) : Prop :=
  K ≤ i ∨ ∫ ω in {ω | Z ω ∈ binSet K i}, Z ω ∂μ ≤
    (((i : ℝ) - 1 / 2) / (K : ℝ)) * binMass μ Z K i ∨ binMass μ Z K i ≤ 3 * binMass μ Z K (i - 1)

private lemma edgeRight_one (μ : Measure Ω) (Z : Ω → ℝ) (K : ℕ) :
    edgeRight μ Z K 1 := Or.inl le_rfl

private lemma edgeLeft_self (μ : Measure Ω) (Z : Ω → ℝ) (K : ℕ) :
    edgeLeft μ Z K K := Or.inl le_rfl

private lemma edgeRight_or_edgeLeft (μ : Measure Ω) (Z : Ω → ℝ) (K i : ℕ) :
    edgeRight μ Z K i ∨ edgeLeft μ Z K i := by
  rcases le_total ((((i : ℝ) - 1 / 2) / (K : ℝ)) * binMass μ Z K i)
      (∫ ω in {ω | Z ω ∈ binSet K i}, Z ω ∂μ) with hle | hge
  · exact Or.inl (Or.inr (Or.inl hle))
  · exact Or.inr (Or.inr (Or.inl hge))

private lemma not_edgeLeft_imp (μ : Measure Ω) (Z : Ω → ℝ) (K i : ℕ) (h : ¬ edgeLeft μ Z K i) :
    3 * binMass μ Z K (i - 1) ≤ binMass μ Z K i := by
  unfold edgeLeft at h; push Not at h; exact h.2.2.le

private lemma not_edgeRight_imp (μ : Measure Ω) (Z : Ω → ℝ) (K i : ℕ) (h : ¬ edgeRight μ Z K i) :
    3 * binMass μ Z K (i + 1) ≤ binMass μ Z K i := by
  unfold edgeRight at h; push Not at h; exact h.2.2.le

private lemma setIntegral_ge_of_forall_mem {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (hZ_int : Integrable Z μ) {A : Set ℝ} (hA : MeasurableSet A)
    (hZ_meas : Measurable Z) {c : ℝ} (hc : ∀ x ∈ A, c ≤ x) :
    c * μ.real {ω | Z ω ∈ A} ≤ ∫ ω in {ω | Z ω ∈ A}, Z ω ∂μ := by
  have h_const : c * μ.real {ω | Z ω ∈ A} = ∫ _ω in {ω | Z ω ∈ A}, c ∂μ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [h_const]
  exact setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hZ_int.integrableOn
    (hA.preimage hZ_meas) (fun ω hω ↦ hc (Z ω) hω)

private lemma setIntegral_le_of_forall_mem {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (hZ_int : Integrable Z μ) {A : Set ℝ} (hA : MeasurableSet A)
    (hZ_meas : Measurable Z) {c : ℝ} (hc : ∀ x ∈ A, x ≤ c) :
    ∫ ω in {ω | Z ω ∈ A}, Z ω ∂μ ≤ c * μ.real {ω | Z ω ∈ A} := by
  have h_const : c * μ.real {ω | Z ω ∈ A} = ∫ _ω in {ω | Z ω ∈ A}, c ∂μ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [h_const]
  exact setIntegral_mono_on hZ_int.integrableOn (integrableOn_const (measure_ne_top μ _))
    (hA.preimage hZ_meas) (fun ω hω ↦ hc (Z ω) hω)

private lemma setIntegral_and_measureReal_split_Icc_Ioc
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_int : Integrable Z μ) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (∫ ω in {ω | Z ω ∈ Set.Icc a b}, Z ω ∂μ =
      (∫ ω in {ω | Z ω ∈ Set.Icc a c}, Z ω ∂μ) + (∫ ω in {ω | Z ω ∈ Set.Ioc c b}, Z ω ∂μ)) ∧
    (μ.real {ω | Z ω ∈ Set.Icc a b} =
      μ.real {ω | Z ω ∈ Set.Icc a c} + μ.real {ω | Z ω ∈ Set.Ioc c b}) := by
  have h_union : {ω | Z ω ∈ Set.Icc a b} =
      {ω | Z ω ∈ Set.Icc a c} ∪ {ω | Z ω ∈ Set.Ioc c b} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
    refine ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt (Z ω) c).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩), ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); · exact ⟨h1, h2.trans hcb⟩
    · exact ⟨hac.trans h1.le, h2⟩
  have h_disj : Disjoint {ω | Z ω ∈ Set.Icc a c} {ω | Z ω ∈ Set.Ioc c b} := by
    rw [Set.disjoint_left]; intro ω h₁ h₂
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc] at h₁ h₂; linarith
  have h_meas2 : MeasurableSet {ω | Z ω ∈ Set.Ioc c b} := measurableSet_Ioc.preimage hZ_meas
  rw [h_union]
  exact ⟨setIntegral_union h_disj h_meas2 hZ_int.integrableOn hZ_int.integrableOn,
    measureReal_union h_disj h_meas2⟩

private lemma setIntegral_and_measureReal_split_Ico_Icc
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_int : Integrable Z μ) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (∫ ω in {ω | Z ω ∈ Set.Icc a b}, Z ω ∂μ =
      (∫ ω in {ω | Z ω ∈ Set.Ico a c}, Z ω ∂μ) + (∫ ω in {ω | Z ω ∈ Set.Icc c b}, Z ω ∂μ)) ∧
    (μ.real {ω | Z ω ∈ Set.Icc a b} =
      μ.real {ω | Z ω ∈ Set.Ico a c} + μ.real {ω | Z ω ∈ Set.Icc c b}) := by
  have h_union : {ω | Z ω ∈ Set.Icc a b} =
      {ω | Z ω ∈ Set.Ico a c} ∪ {ω | Z ω ∈ Set.Icc c b} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_Ico]
    refine ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge (Z ω) c).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩), ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); · exact ⟨h1, h2.le.trans hcb⟩
    · exact ⟨hac.trans h1, h2⟩
  have h_disj : Disjoint {ω | Z ω ∈ Set.Ico a c} {ω | Z ω ∈ Set.Icc c b} := by
    rw [Set.disjoint_left]; intro ω h₁ h₂
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc] at h₁ h₂; linarith
  have h_meas2 : MeasurableSet {ω | Z ω ∈ Set.Icc c b} := measurableSet_Icc.preimage hZ_meas
  rw [h_union]
  exact ⟨setIntegral_union h_disj h_meas2 hZ_int.integrableOn hZ_int.integrableOn,
    measureReal_union h_disj h_meas2⟩

private lemma condOutcomeMean_ge_of_edgeRight
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    {K s t : ℕ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hst : s < t)
    {ε : ℝ} (hε_pos : 0 < ε) (hεK : 4 * ε ≤ 1 / (K : ℝ)) (h_edge : edgeRight μ Z K s)
    (h_mass : 0 < predMass μ id Z (Set.Icc (((s - 1 : ℕ) : ℝ) / (K : ℝ)) ((t : ℝ) / (K : ℝ)))) :
    let a := ((s - 1 : ℕ) : ℝ) / (K : ℝ); let b := (t : ℝ) / (K : ℝ)
    a + (if a = 0 then 0 else ε) ≤ condOutcomeMean μ id Z Z (Set.Icc a b) := by
  intro a b
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  set I := Set.Icc a b
  rw [← mul_le_mul_iff_right₀ h_mass, predMass_mul_condOutcomeMean_eq_setIntegral]
  rw [predMass_def]; dsimp only [id_eq]
  set c := (s : ℝ) / (K : ℝ)
  have hac : a ≤ c := by
    dsimp [a, c]; rw [hs_sub]; exact div_le_div_of_nonneg_right (by linarith) hK_pos.le
  have hcb : c ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr hst.le) hK_pos.le
  rcases h_edge with hs1 | h_case2 | h_case3
  · have hs_eq : s = 1 := le_antisymm hs1 hs
    have ha0 : a = 0 := by simp [a, hs_eq]
    simp only [ha0, ↓reduceIte, add_zero, mul_zero]
    have h0 := setIntegral_ge_of_forall_mem hZ_int measurableSet_Icc hZ_meas
      (A := I) (c := 0) (fun x hx ↦ ha0 ▸ hx.1)
    linarith
  · obtain ⟨h_int_u, h_mass_u⟩ := setIntegral_and_measureReal_split_Icc_Ioc hZ_meas hZ_int hac hcb
    have h_right : (((s : ℝ) - 1 / 2) / (K : ℝ)) * μ.real {ω | Z ω ∈ Set.Ioc c b} ≤
        ∫ ω in {ω | Z ω ∈ Set.Ioc c b}, Z ω ∂μ :=
      setIntegral_ge_of_forall_mem hZ_int measurableSet_Ioc hZ_meas fun x hx ↦
        (div_le_div_of_nonneg_right (by linarith) hK_pos.le).trans hx.1.le
    have h_a_eps : a + (if a = 0 then 0 else ε) ≤ ((s : ℝ) - 1 / 2) / (K : ℝ) := by
      have : ((s : ℝ) - 1 / 2) / (K : ℝ) = a + (1 / 2) * (1 / (K : ℝ)) := by
        dsimp [a]; rw [hs_sub]; ring
      rw [this]; split_ifs <;> linarith
    rw [h_int_u]
    calc μ.real {ω | Z ω ∈ I} * (a + if a = 0 then 0 else ε)
      _ ≤ μ.real {ω | Z ω ∈ I} * (((s : ℝ) - 1 / 2) / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left h_a_eps measureReal_nonneg
      _ = (((s : ℝ) - 1 / 2) / (K : ℝ)) * binMass μ Z K s +
            (((s : ℝ) - 1 / 2) / (K : ℝ)) * μ.real {ω | Z ω ∈ Set.Ioc c b} := by
        rw [h_mass_u]; unfold binMass binSet; dsimp [a, c]; ring
      _ ≤ _ := add_le_add h_case2 h_right
  · obtain ⟨h_int_u, h_mass_u⟩ := setIntegral_and_measureReal_split_Ico_Icc hZ_meas hZ_int hac hcb
    have h_sub_left : {ω | Z ω ∈ Set.Ico a c} ⊆ {ω | Z ω ∈ binSet K s} := fun _ hω ↦ ⟨hω.1, hω.2.le⟩
    have h_sub_right : {ω | Z ω ∈ binSet K (s + 1)} ⊆ {ω | Z ω ∈ Set.Icc c b} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, binSet, add_tsub_cancel_right, Set.mem_Icc] at hω ⊢
      exact ⟨hω.1, hω.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hst) hK_pos.le)⟩
    have h_mass_cmp : μ.real {ω | Z ω ∈ Set.Ico a c} ≤ 3 * μ.real {ω | Z ω ∈ Set.Icc c b} :=
      (measureReal_mono h_sub_left (measure_ne_top μ _)).trans
        (h_case3.trans (mul_le_mul_of_nonneg_left
          (measureReal_mono h_sub_right (measure_ne_top μ _)) (by norm_num)))
    have h_left_int : a * μ.real {ω | Z ω ∈ Set.Ico a c} ≤ ∫ ω in {ω | Z ω ∈ Set.Ico a c}, Z ω ∂μ :=
      setIntegral_ge_of_forall_mem hZ_int measurableSet_Ico hZ_meas fun _ hx ↦ hx.1
    have h_right_int : (a + 1 / (K : ℝ)) * μ.real {ω | Z ω ∈ Set.Icc c b} ≤
        ∫ ω in {ω | Z ω ∈ Set.Icc c b}, Z ω ∂μ := by
      refine setIntegral_ge_of_forall_mem hZ_int measurableSet_Icc hZ_meas fun x hx ↦ ?_
      have hc_eq : a + 1 / (K : ℝ) = c := by dsimp [a, c]; rw [hs_sub]; ring
      exact hc_eq ▸ hx.1
    have h_a_eps : a + (if a = 0 then 0 else ε) ≤ a + (1 / 4) * (1 / (K : ℝ)) := by
      split_ifs <;> linarith
    have h_Kinv_nonneg : 0 ≤ 1 / (K : ℝ) := by positivity
    rw [h_int_u]
    calc μ.real {ω | Z ω ∈ I} * (a + if a = 0 then 0 else ε)
      _ ≤ μ.real {ω | Z ω ∈ I} * (a + (1 / 4) * (1 / (K : ℝ))) :=
        mul_le_mul_of_nonneg_left h_a_eps measureReal_nonneg
      _ ≤ a * μ.real {ω | Z ω ∈ Set.Ico a c} +
            (a + 1 / (K : ℝ)) * μ.real {ω | Z ω ∈ Set.Icc c b} := by rw [h_mass_u]; nlinarith
      _ ≤ _ := add_le_add h_left_int h_right_int

private lemma condOutcomeMean_le_of_edgeLeft
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    {K s t : ℕ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hst : s < t) (htK : t ≤ K)
    {ε : ℝ} (hε_pos : 0 < ε) (hεK : 4 * ε ≤ 1 / (K : ℝ)) (h_edge : edgeLeft μ Z K t)
    (h_mass : 0 < predMass μ id Z (Set.Icc (((s - 1 : ℕ) : ℝ) / (K : ℝ)) ((t : ℝ) / (K : ℝ)))) :
    let a := ((s - 1 : ℕ) : ℝ) / (K : ℝ); let b := (t : ℝ) / (K : ℝ)
    condOutcomeMean μ id Z Z (Set.Icc a b) ≤ b - (if b = 1 then 0 else ε) := by
  intro a b
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have ht1 : 1 ≤ t := hs.trans hst.le
  have ht_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
  set I := Set.Icc a b
  rw [← mul_le_mul_iff_right₀ h_mass, predMass_mul_condOutcomeMean_eq_setIntegral]
  rw [predMass_def]; dsimp only [id_eq]
  set c := ((t - 1 : ℕ) : ℝ) / (K : ℝ)
  have hac : a ≤ c := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hK_pos.le
  have hcb : c ≤ b := by
    dsimp [c, b]; rw [ht_sub]; exact div_le_div_of_nonneg_right (by linarith) hK_pos.le
  rcases h_edge with ht_ge | h_case2 | h_case3
  · have ht_eq : t = K := le_antisymm htK ht_ge
    have hb1 : b = 1 := by dsimp [b]; rw [ht_eq, div_self hK_pos.ne']
    simp only [hb1, ↓reduceIte, sub_zero, mul_one]
    have h1 := setIntegral_le_of_forall_mem hZ_int measurableSet_Icc hZ_meas
      (A := I) (c := 1) (fun x hx ↦ hb1 ▸ hx.2)
    linarith
  · obtain ⟨h_int_u, h_mass_u⟩ := setIntegral_and_measureReal_split_Ico_Icc hZ_meas hZ_int hac hcb
    have h_left : ∫ ω in {ω | Z ω ∈ Set.Ico a c}, Z ω ∂μ ≤
        (((t : ℝ) - 1 / 2) / (K : ℝ)) * μ.real {ω | Z ω ∈ Set.Ico a c} := by
      refine setIntegral_le_of_forall_mem hZ_int measurableSet_Ico hZ_meas fun x hx ↦ ?_
      have h1 : c ≤ ((t : ℝ) - 1 / 2) / (K : ℝ) := by
        dsimp [c]; rw [ht_sub]; exact div_le_div_of_nonneg_right (by linarith) hK_pos.le
      exact hx.2.le.trans h1
    have h_b_eps : ((t : ℝ) - 1 / 2) / (K : ℝ) ≤ b - (if b = 1 then 0 else ε) := by
      have : ((t : ℝ) - 1 / 2) / (K : ℝ) = b - (1 / 2) * (1 / (K : ℝ)) := by dsimp [b]; ring
      rw [this]; split_ifs <;> linarith
    rw [h_int_u]
    calc (∫ ω in {ω | Z ω ∈ Set.Ico a c}, Z ω ∂μ) + (∫ ω in {ω | Z ω ∈ Set.Icc c b}, Z ω ∂μ)
      _ ≤ (((t : ℝ) - 1 / 2) / (K : ℝ)) * μ.real {ω | Z ω ∈ Set.Ico a c} +
            (((t : ℝ) - 1 / 2) / (K : ℝ)) * binMass μ Z K t := add_le_add h_left h_case2
      _ = μ.real {ω | Z ω ∈ I} * (((t : ℝ) - 1 / 2) / (K : ℝ)) := by
        rw [h_mass_u]; unfold binMass binSet; dsimp [c, b]; ring
      _ ≤ μ.real {ω | Z ω ∈ I} * (b - if b = 1 then 0 else ε) :=
        mul_le_mul_of_nonneg_left h_b_eps measureReal_nonneg
  · obtain ⟨h_int_u, h_mass_u⟩ := setIntegral_and_measureReal_split_Icc_Ioc hZ_meas hZ_int hac hcb
    have h_sub_right : {ω | Z ω ∈ Set.Ioc c b} ⊆ {ω | Z ω ∈ binSet K t} :=
      fun _ hω ↦ ⟨hω.1.le, hω.2⟩
    have h_sub_left : {ω | Z ω ∈ binSet K (t - 1)} ⊆ {ω | Z ω ∈ Set.Icc a c} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, binSet, Set.mem_Icc] at hω ⊢
      exact ⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hK_pos.le).trans hω.1, hω.2⟩
    have h_mass_cmp : μ.real {ω | Z ω ∈ Set.Ioc c b} ≤ 3 * μ.real {ω | Z ω ∈ Set.Icc a c} :=
      (measureReal_mono h_sub_right (measure_ne_top μ _)).trans
        (h_case3.trans (mul_le_mul_of_nonneg_left
          (measureReal_mono h_sub_left (measure_ne_top μ _)) (by norm_num)))
    have h_left_int : ∫ ω in {ω | Z ω ∈ Set.Icc a c}, Z ω ∂μ ≤
        (b - 1 / (K : ℝ)) * μ.real {ω | Z ω ∈ Set.Icc a c} := by
      refine setIntegral_le_of_forall_mem hZ_int measurableSet_Icc hZ_meas fun x hx ↦ ?_
      have hc_eq : b - 1 / (K : ℝ) = c := by dsimp [b, c]; rw [ht_sub]; ring
      exact hc_eq ▸ hx.2
    have h_right_int :
        ∫ ω in {ω | Z ω ∈ Set.Ioc c b}, Z ω ∂μ ≤ b * μ.real {ω | Z ω ∈ Set.Ioc c b} :=
      setIntegral_le_of_forall_mem hZ_int measurableSet_Ioc hZ_meas fun _ hx ↦ hx.2
    have h_b_eps : b - (1 / 4) * (1 / (K : ℝ)) ≤ b - (if b = 1 then 0 else ε) := by
      split_ifs <;> linarith
    have h_Kinv_nonneg : 0 ≤ 1 / (K : ℝ) := by positivity
    rw [h_int_u]
    calc (∫ ω in {ω | Z ω ∈ Set.Icc a c}, Z ω ∂μ) + (∫ ω in {ω | Z ω ∈ Set.Ioc c b}, Z ω ∂μ)
      _ ≤ (b - 1 / (K : ℝ)) * μ.real {ω | Z ω ∈ Set.Icc a c} +
            b * μ.real {ω | Z ω ∈ Set.Ioc c b} := add_le_add h_left_int h_right_int
      _ ≤ μ.real {ω | Z ω ∈ I} * (b - (1 / 4) * (1 / (K : ℝ))) := by rw [h_mass_u]; nlinarith
      _ ≤ μ.real {ω | Z ω ∈ I} * (b - if b = 1 then 0 else ε) :=
        mul_le_mul_of_nonneg_left h_b_eps measureReal_nonneg

private lemma one_le_log_three_div {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    1 ≤ Real.log (3 / δ) := by
  have h_exp : Real.exp 1 ≤ 3 / δ :=
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans
      ((le_div_iff₀ hδ_pos).mpr (by linarith))
  have h_log := Real.log_le_log (Real.exp_pos 1) h_exp
  rwa [Real.log_exp] at h_log

private lemma one_third_pow_ceil_log_le {δ : ℝ} (hδ_pos : 0 < δ) :
    (1 / 3 : ℝ) ^ Nat.ceil (Real.log (3 / δ)) ≤ δ := by
  set M := Nat.ceil (Real.log (3 / δ))
  have h1 : 3 / δ ≤ (3 : ℝ) ^ M := by
    have h_exp_le : Real.exp (Real.log (3 / δ)) ≤ Real.exp (M : ℝ) :=
      Real.exp_le_exp.mpr (Nat.le_ceil _)
    have h_exp_M : Real.exp (M : ℝ) = (Real.exp 1) ^ M := by simp [← Real.exp_nat_mul]
    rw [Real.exp_log (by positivity), h_exp_M] at h_exp_le
    exact h_exp_le.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) M)
  rw [one_div, inv_pow]
  have h2 : ((3 : ℝ) ^ M)⁻¹ ≤ (3 / δ)⁻¹ := inv_anti₀ (by positivity) h1
  rw [inv_div] at h2; exact h2.trans (by linarith)

private lemma sum_binMass_le_two
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, binMass μ Z K k ≤ 2 := by
  classical
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let f : ℕ → ℝ × ℝ := fun k ↦ (((k - 1 : ℕ) : ℝ) / (K : ℝ), (k : ℝ) / (K : ℝ))
  have h_inj : Set.InjOn f (Finset.Icc 1 K) := fun k₁ _ k₂ _ heq ↦
    Nat.cast_injective ((div_left_inj₀ hK_pos.ne').mp (congrArg Prod.snd heq))
  set B_set := (Finset.Icc 1 K).image f
  have h_sum_eq : ∑ k ∈ Finset.Icc 1 K, binMass μ Z K k =
      ∑ ab ∈ B_set, μ.real {ω | Z ω ∈ Set.Icc ab.1 ab.2} := by rw [Finset.sum_image h_inj]; rfl
  rw [h_sum_eq]
  have h_lt : ∀ ab ∈ B_set, ab.1 < ab.2 := by
    intro ab hab; rcases Finset.mem_image.mp hab with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hK_pos
  have h_disj : (B_set : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2 := by
    intro ab₁ hab₁ ab₂ hab₂ hne
    rcases Finset.mem_image.mp hab₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hab₂ with ⟨k₂, hk₂, rfl⟩
    rw [Finset.mem_Icc] at hk₁ hk₂
    have hkne : k₁ ≠ k₂ := fun h ↦ hne (h ▸ rfl)
    change Disjoint (Set.Ioo (f k₁).1 (f k₁).2) (Set.Ioo (f k₂).1 (f k₂).2)
    rw [Set.disjoint_left]; intro x hx₁ hx₂; simp only [f, Set.mem_Ioo] at hx₁ hx₂
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have := div_le_div_of_nonneg_right (Nat.cast_le.mpr (show k₁ ≤ k₂ - 1 by omega)) hK_pos.le
      linarith
    · have := div_le_div_of_nonneg_right (Nat.cast_le.mpr (show k₂ ≤ k₁ - 1 by omega)) hK_pos.le
      linarith
  have h_le := sum_measureReal_Icc_le_two_mul_univ (μ := μ) hZ_meas B_set h_lt h_disj
  rwa [probReal_univ, mul_one] at h_le

/-- Partition of bounded conditional mean (`\label{lem:dist-regularity}`): for any random variable
`Z : Ω → ℝ` on a probability space `(Ω, μ)` with `Z ∈ [0, 1]` a.e. and parameters
`ε ∈ (0, 1 / 4]` and `δ > 0`, let `K = max 1 ⌊1 / (4 ε)⌋`. There exists a finite collection
`ℐ ⊆ gridCandidates K` (`|ℐ| ≤ K`) of intervals `[a, b]` with pairwise disjoint open interiors
`(a, b)`, positive masses `ℙ(Z ∈ [a, b]) > 0`, well-centered conditional means
`a + ε · 1(a ≠ 0) ≤ 𝔼[Z | Z ∈ [a, b]] ≤ b - ε · 1(b ≠ 1)`, uncovered mass at most `δ`, and
widths satisfying `4 ε ≤ b - a ≤ 56 ε log(3 / δ)`. -/
theorem exists_partition_bounded_cond_mean
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_Icc : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hδ_pos : 0 < δ) :
    let K := max 1 (Nat.floor (1 / (4 * ε)))
    ∃ ℐ ⊆ gridCandidates K,
      ℐ.card ≤ K ∧
      ((ℐ : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2) ∧
      (∀ ab ∈ ℐ, 0 < predMass μ id Z (Set.Icc ab.1 ab.2)) ∧
      (∀ ab ∈ ℐ,
        ab.1 + (if ab.1 = 0 then 0 else ε) ≤ condOutcomeMean μ id Z Z (Set.Icc ab.1 ab.2) ∧
          condOutcomeMean μ id Z Z (Set.Icc ab.1 ab.2) ≤ ab.2 - (if ab.2 = 1 then 0 else ε)) ∧
      (μ.real {ω | ∀ ab ∈ ℐ, Z ω ∉ Set.Icc ab.1 ab.2} ≤ δ) ∧
      (∀ ab ∈ ℐ, 4 * ε ≤ ab.2 - ab.1 ∧ ab.2 - ab.1 ≤ 56 * ε * Real.log (3 / δ)) := by
  classical
  intro K
  by_cases hδ_gt : 1 < δ
  · refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp, by simp, by simp, ?_, by simp⟩
    have h_univ : {ω : Ω | ∀ ab ∈ (∅ : Finset (ℝ × ℝ)), Z ω ∉ Set.Icc ab.1 ab.2} = Set.univ := by
      ext ω; simp
    rw [h_univ, probReal_univ]; linarith
  have hδ_le : δ ≤ 1 := not_lt.mp hδ_gt
  have h1_le_inv : (1 : ℝ) ≤ 1 / (4 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h1_le_floor : 1 ≤ Nat.floor (1 / (4 * ε)) := Nat.le_floor (by exact_mod_cast h1_le_inv)
  have hK_eq : K = Nat.floor (1 / (4 * ε)) := max_eq_right h1_le_floor
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hK_le : (K : ℝ) ≤ 1 / (4 * ε) := hK_eq ▸ Nat.floor_le (by positivity)
  have h4ε_le_Kinv : 4 * ε ≤ 1 / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ε)).mp hK_le; linarith
  have hKinv_le_8ε : 1 / (K : ℝ) ≤ 8 * ε := by
    have h_lt : 1 / (4 * ε) < (K : ℝ) + 1 := hK_eq ▸ Nat.lt_floor_add_one _
    have h1_le_K : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have h_lt2 : 1 / (4 * ε) ≤ 2 * (K : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at h_lt2; rw [div_le_iff₀ hK_pos]; linarith
  have h_log_ge1 : 1 ≤ Real.log (3 / δ) := one_le_log_three_div hδ_pos hδ_le
  have hZ_int : Integrable Z μ := Integrable.of_mem_Icc 0 1 hZ_meas.aemeasurable hZ_Icc
  have h_compl0 : μ {ω | Z ω ∉ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.mp hZ_Icc
  have h_mass_Icc01 : μ.real {ω | Z ω ∈ Set.Icc (0 : ℝ) 1} = 1 := by
    have h_univ : (Set.univ : Set Ω) =
        {ω | Z ω ∈ Set.Icc (0 : ℝ) 1} ∪ {ω | Z ω ∉ Set.Icc (0 : ℝ) 1} := by
      ext ω; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]; exact em _
    have h_disj : Disjoint {ω | Z ω ∈ Set.Icc (0 : ℝ) 1} {ω | Z ω ∉ Set.Icc (0 : ℝ) 1} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact h2 h1
    have h_meas : MeasurableSet {ω | Z ω ∉ Set.Icc (0 : ℝ) 1} :=
      (measurableSet_Icc.preimage hZ_meas).compl
    have h_u := probReal_univ (μ := μ)
    rw [h_univ, measureReal_union h_disj h_meas] at h_u
    simp only [measureReal_def, h_compl0, ENNReal.toReal_zero, add_zero] at h_u; exact h_u
  rcases eq_or_lt_of_le hK1 with hK_eq1 | hK_ge2
  · have hK_1 : K = 1 := hK_eq1.symm
    refine ⟨{(0, 1)}, ?_, by simp [hK_1], by simp, ?_, ?_, ?_, ?_⟩
    · intro ab hab; rw [Finset.mem_singleton] at hab; subst hab
      rw [hK_1, mem_gridCandidates_iff]; exact ⟨0, by omega, 1, by omega, by omega, by norm_num⟩
    · intro ab hab; rw [Finset.mem_singleton] at hab; subst hab
      rw [predMass_def]; dsimp only [id_eq]; linarith
    · intro ab hab; rw [Finset.mem_singleton] at hab; subst hab
      simp only [↓reduceIte, add_zero, sub_zero]
      have h_ne0 : μ {ω | id (Z ω) ∈ Set.Icc (0 : ℝ) 1} ≠ 0 := by
        intro h0; dsimp only [id_eq] at h0
        have : μ.real {ω | Z ω ∈ Set.Icc (0 : ℝ) 1} = 0 := by
          rw [measureReal_def, h0, ENNReal.toReal_zero]
        linarith
      have : IsProbabilityMeasure (μ[|{ω | id (Z ω) ∈ Set.Icc (0 : ℝ) 1}]) :=
        ProbabilityTheory.cond_isProbabilityMeasure h_ne0
      have h_ae : ∀ᵐ ω ∂(μ[|{ω | id (Z ω) ∈ Set.Icc (0 : ℝ) 1}]), Z ω ∈ Set.Icc (0 : ℝ) 1 :=
        ProbabilityTheory.cond_absolutelyContinuous hZ_Icc
      have h_int_cond : Integrable Z (μ[|{ω | id (Z ω) ∈ Set.Icc (0 : ℝ) 1}]) :=
        Integrable.of_mem_Icc 0 1
          (hZ_meas.aemeasurable.mono_ac ProbabilityTheory.cond_absolutelyContinuous) h_ae
      rw [condOutcomeMean_def]
      refine ⟨?_, ?_⟩
      · calc (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂(μ[|{ω | id (Z ω) ∈ Set.Icc (0 : ℝ) 1}]) := by simp
          _ ≤ ∫ ω, Z ω ∂(μ[|{ω | id (Z ω) ∈ Set.Icc (0 : ℝ) 1}]) :=
            integral_mono_ae (integrable_const 0) h_int_cond (h_ae.mono fun _ hω ↦ hω.1)
      · calc ∫ ω, Z ω ∂(μ[|{ω | id (Z ω) ∈ Set.Icc (0 : ℝ) 1}])
          _ ≤ ∫ _ω, (1 : ℝ) ∂(μ[|{ω | id (Z ω) ∈ Set.Icc (0 : ℝ) 1}]) :=
            integral_mono_ae h_int_cond (integrable_const 1) (h_ae.mono fun _ hω ↦ hω.2)
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    · have h_eq : {ω | ∀ ab ∈ ({(0, 1)} : Finset (ℝ × ℝ)), Z ω ∉ Set.Icc ab.1 ab.2} =
          {ω | Z ω ∉ Set.Icc (0 : ℝ) 1} := by ext ω; simp
      rw [h_eq, measureReal_def, h_compl0, ENNReal.toReal_zero]; exact hδ_pos.le
    · intro ab hab; rw [Finset.mem_singleton] at hab; subst hab; dsimp
      have h1 : (1 : ℝ) ≤ 8 * ε := by simpa [hK_1] using hKinv_le_8ε
      exact ⟨by linarith, by nlinarith⟩
  · set M := Nat.ceil (Real.log (3 / δ))
    obtain ⟨P_idx, hP_props, hP_disj, hP_sum⟩ :=
      exists_index_partition (R := edgeRight μ Z K) (L := edgeLeft μ Z K)
        (q := binMass μ Z K) (binMass_nonneg μ Z K) (edgeRight_or_edgeLeft μ Z K)
        (not_edgeLeft_imp μ Z K) (not_edgeRight_imp μ Z K) M (K - 1) 1 K rfl hK_ge2
        (edgeRight_one μ Z K) (edgeLeft_self μ Z K)
    let toIcc : ℕ × ℕ → ℝ × ℝ := fun st ↦
      (((st.1 - 1 : ℕ) : ℝ) / (K : ℝ), (st.2 : ℝ) / (K : ℝ))
    set P_pos := P_idx.filter fun st ↦ 0 < predMass μ id Z (Set.Icc (toIcc st).1 (toIcc st).2)
    set ℐ := P_pos.image toIcc
    have hP_pos_sub : P_pos ⊆ P_idx := Finset.filter_subset _ _
    have hℐ_sub_grid : ℐ ⊆ gridCandidates K := by
      intro ab hab; rcases Finset.mem_image.mp hab with ⟨st, hst, rfl⟩
      obtain ⟨h1, h2, h3, _, _, _⟩ := hP_props st (hP_pos_sub hst)
      rw [mem_gridCandidates_iff]; exact ⟨st.1 - 1, by omega, st.2, h3, by omega, rfl⟩
    have hP_card_le : P_idx.card ≤ K := by
      have h_sub_union : P_idx.biUnion (fun st ↦ Finset.Icc st.1 st.2) ⊆ Finset.Icc 1 K := by
        intro k hk; rcases Finset.mem_biUnion.mp hk with ⟨st, hst, hkst⟩
        obtain ⟨h1, _, h3, _, _, _⟩ := hP_props st hst; rw [Finset.mem_Icc] at hkst ⊢; omega
      calc P_idx.card = ∑ _st ∈ P_idx, 1 := by simp
        _ ≤ ∑ st ∈ P_idx, (Finset.Icc st.1 st.2).card := Finset.sum_le_sum fun st hst ↦ by
          have := (hP_props st hst).2.1; rw [Nat.card_Icc]; omega
        _ = (P_idx.biUnion fun st ↦ Finset.Icc st.1 st.2).card :=
          (Finset.card_biUnion hP_disj).symm
        _ ≤ (Finset.Icc 1 K).card := Finset.card_le_card h_sub_union
        _ = K := by simp
    have hℐ_card_le : ℐ.card ≤ K :=
      Finset.card_image_le.trans ((Finset.card_le_card hP_pos_sub).trans hP_card_le)
    have hℐ_disj : (ℐ : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Ioo ab.1 ab.2 := by
      intro ab₁ hab₁ ab₂ hab₂ hne
      rcases Finset.mem_image.mp hab₁ with ⟨st₁, hst₁, rfl⟩
      rcases Finset.mem_image.mp hab₂ with ⟨st₂, hst₂, rfl⟩
      have hst_ne : st₁ ≠ st₂ := fun h ↦ hne (h ▸ rfl)
      have h_disj_idx : Disjoint (Finset.Icc st₁.1 st₁.2) (Finset.Icc st₂.1 st₂.2) :=
        hP_disj (hP_pos_sub hst₁) (hP_pos_sub hst₂) hst_ne
      obtain ⟨h1_1, h1_2, _, _, _, _⟩ := hP_props st₁ (hP_pos_sub hst₁)
      obtain ⟨h2_1, h2_2, _, _, _, _⟩ := hP_props st₂ (hP_pos_sub hst₂)
      have h_order : st₁.2 < st₂.1 ∨ st₂.2 < st₁.1 := by
        by_contra h_not; push Not at h_not
        exact Finset.disjoint_left.mp h_disj_idx
          (Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le h1_2.le h_not.1⟩)
          (Finset.mem_Icc.mpr ⟨le_max_right _ _, max_le h_not.2 h2_2.le⟩)
      change Disjoint (Set.Ioo (toIcc st₁).1 (toIcc st₁).2) (Set.Ioo (toIcc st₂).1 (toIcc st₂).2)
      rw [Set.disjoint_left]; intro x hx₁ hx₂; simp only [toIcc, Set.mem_Ioo] at hx₁ hx₂
      rcases h_order with hlt | hgt
      · have := div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (show st₁.2 ≤ st₂.1 - 1 by omega)) hK_pos.le
        linarith
      · have := div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (show st₂.2 ≤ st₁.1 - 1 by omega)) hK_pos.le
        linarith
    have hℐ_pos : ∀ ab ∈ ℐ, 0 < predMass μ id Z (Set.Icc ab.1 ab.2) := by
      intro ab hab; rcases Finset.mem_image.mp hab with ⟨st, hst, rfl⟩
      exact (Finset.mem_filter.mp hst).2
    have hℐ_condMean : ∀ ab ∈ ℐ,
        ab.1 + (if ab.1 = 0 then 0 else ε) ≤ condOutcomeMean μ id Z Z (Set.Icc ab.1 ab.2) ∧
          condOutcomeMean μ id Z Z (Set.Icc ab.1 ab.2) ≤ ab.2 - (if ab.2 = 1 then 0 else ε) := by
      intro ab hab; rcases Finset.mem_image.mp hab with ⟨st, hst, rfl⟩
      have h_pos := (Finset.mem_filter.mp hst).2
      obtain ⟨h1, h2, h3, _, hR, hL⟩ := hP_props st (hP_pos_sub hst)
      exact ⟨condOutcomeMean_ge_of_edgeRight hZ_meas hZ_int hK1 h1 h2 hε_pos h4ε_le_Kinv hR h_pos,
        condOutcomeMean_le_of_edgeLeft hZ_meas hZ_int hK1 h1 h2 h3 hε_pos h4ε_le_Kinv hL h_pos⟩
    have hℐ_len : ∀ ab ∈ ℐ, 4 * ε ≤ ab.2 - ab.1 ∧ ab.2 - ab.1 ≤ 56 * ε * Real.log (3 / δ) := by
      intro ab hab; rcases Finset.mem_image.mp hab with ⟨st, hst, rfl⟩
      obtain ⟨h1, h2, _, hlen, _, _⟩ := hP_props st (hP_pos_sub hst)
      dsimp [toIcc]
      have h_sub_cast : ((st.1 - 1 : ℕ) : ℝ) = (st.1 : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
      have h_diff_eq : (st.2 : ℝ) / (K : ℝ) - ((st.1 - 1 : ℕ) : ℝ) / (K : ℝ) =
          ((st.2 - st.1 + 1 : ℕ) : ℝ) / (K : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub h2.le, Nat.cast_one, h_sub_cast]; ring
      rw [h_diff_eq]; constructor
      · have h_ge1 : (1 : ℝ) ≤ ((st.2 - st.1 + 1 : ℕ) : ℝ) :=
          by exact_mod_cast (show 1 ≤ st.2 - st.1 + 1 by omega)
        exact h4ε_le_Kinv.trans (div_le_div_of_nonneg_right h_ge1 hK_pos.le)
      · have h_le_M : ((st.2 - st.1 + 1 : ℕ) : ℝ) ≤ ((2 * M + 3 : ℕ) : ℝ) := Nat.cast_le.mpr hlen
        have hM_lt : (M : ℝ) < Real.log (3 / δ) + 1 := Nat.ceil_lt_add_one (by linarith)
        have h_2M3_le : ((2 * M + 3 : ℕ) : ℝ) ≤ 7 * Real.log (3 / δ) := by push_cast; linarith
        calc ((st.2 - st.1 + 1 : ℕ) : ℝ) / (K : ℝ)
          _ ≤ ((2 * M + 3 : ℕ) : ℝ) * (1 / (K : ℝ)) := by
            rw [← div_eq_mul_one_div]; exact div_le_div_of_nonneg_right h_le_M hK_pos.le
          _ ≤ (7 * Real.log (3 / δ)) * (8 * ε) :=
            mul_le_mul h_2M3_le hKinv_le_8ε (by positivity) (by positivity)
          _ = 56 * ε * Real.log (3 / δ) := by ring
    have hℐ_cov : μ.real {ω | ∀ ab ∈ ℐ, Z ω ∉ Set.Icc ab.1 ab.2} ≤ δ := by
      set U_idx := (Finset.Icc 1 K) \ (P_idx.biUnion fun st ↦ Finset.Icc st.1 st.2)
      set P_zero := P_idx \ P_pos
      have h_sub_cov :
          {ω | ∀ ab ∈ ℐ, Z ω ∉ Set.Icc ab.1 ab.2} ⊆
            {ω | Z ω ∉ Set.Icc (0 : ℝ) 1} ∪
              (⋃ st ∈ P_zero, {ω | Z ω ∈ Set.Icc (toIcc st).1 (toIcc st).2}) ∪
              (⋃ k ∈ U_idx, {ω | Z ω ∈ binSet K k}) := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω
        by_cases h01 : Z ω ∈ Set.Icc (0 : ℝ) 1
        · have h_in_bin : ∃ k ∈ Finset.Icc 1 K, Z ω ∈ binSet K k := by
            have hz_nonneg : 0 ≤ Z ω * (K : ℝ) := mul_nonneg h01.1 hK_pos.le
            by_cases hz0 : Z ω ≤ 1 / (K : ℝ)
            · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩, ?_⟩
              simp only [binSet, Nat.sub_self, Nat.cast_zero, zero_div, Nat.cast_one, Set.mem_Icc]
              exact ⟨h01.1, hz0⟩
            · push Not at hz0
              set k := min K (Nat.floor (Z ω * (K : ℝ)) + 1)
              refine ⟨k, Finset.mem_Icc.mpr ⟨le_min hK1 (by omega), min_le_left _ _⟩, ?_⟩
              simp only [binSet, Set.mem_Icc]
              rcases le_or_gt (Nat.floor (Z ω * (K : ℝ)) + 1) K with hle | hgt
              · have hk_eq : k = Nat.floor (Z ω * (K : ℝ)) + 1 := min_eq_right hle
                rw [hk_eq, add_tsub_cancel_right]
                exact ⟨(div_le_iff₀ hK_pos).mpr (Nat.floor_le hz_nonneg),
                  (le_div_iff₀ hK_pos).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩
              · have hk_eq : k = K := min_eq_left hgt.le
                have h_fl_ge : K ≤ Nat.floor (Z ω * (K : ℝ)) := by omega
                have h_z_ge : (K : ℝ) ≤ Z ω * (K : ℝ) :=
                  (Nat.cast_le.mpr h_fl_ge).trans (Nat.floor_le hz_nonneg)
                have h_z1 : Z ω = 1 := by
                  have hmul : (1 : ℝ) * (K : ℝ) ≤ Z ω * (K : ℝ) := by linarith
                  have hge1 : 1 ≤ Z ω := le_of_mul_le_mul_right hmul hK_pos
                  linarith [h01.2]
                rw [hk_eq, h_z1, div_self hK_pos.ne']
                exact ⟨(div_le_one hK_pos).mpr (Nat.cast_le.mpr (by omega)), le_rfl⟩
          rcases h_in_bin with ⟨k, hk_Icc, hk_bin⟩
          by_cases hk_cov : k ∈ P_idx.biUnion fun st ↦ Finset.Icc st.1 st.2
          · rcases Finset.mem_biUnion.mp hk_cov with ⟨st, hst_P, hkst⟩
            rw [Finset.mem_Icc] at hkst
            have h1 : 1 ≤ st.1 := (hP_props st hst_P).1
            have h_in_st : Z ω ∈ Set.Icc (toIcc st).1 (toIcc st).2 := by
              simp only [binSet, Set.mem_Icc] at hk_bin; simp only [toIcc, Set.mem_Icc]
              exact ⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hK_pos.le).trans
                hk_bin.1, hk_bin.2.trans
                (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkst.2) hK_pos.le)⟩
            by_cases hst_pos : st ∈ P_pos
            · exact False.elim (hω (toIcc st) (Finset.mem_image_of_mem toIcc hst_pos) h_in_st)
            · left; right; rw [Set.mem_iUnion₂]
              exact ⟨st, Finset.mem_sdiff.mpr ⟨hst_P, hst_pos⟩, h_in_st⟩
          · right; rw [Set.mem_iUnion₂]
            exact ⟨k, Finset.mem_sdiff.mpr ⟨hk_Icc, hk_cov⟩, hk_bin⟩
        · left; left; exact h01
      have h_null1 : μ.real {ω | Z ω ∉ Set.Icc (0 : ℝ) 1} = 0 := by
        rw [measureReal_def, h_compl0, ENNReal.toReal_zero]
      have h_zero2 : ∀ st ∈ P_zero,
          μ.real {ω | Z ω ∈ Set.Icc (toIcc st).1 (toIcc st).2} = 0 := by
        intro st hst
        simp only [P_zero, P_pos, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hst
        exact le_antisymm (hst.2 hst.1) measureReal_nonneg
      calc μ.real {ω | ∀ ab ∈ ℐ, Z ω ∉ Set.Icc ab.1 ab.2}
        _ ≤ μ.real ({ω | Z ω ∉ Set.Icc (0 : ℝ) 1} ∪
              (⋃ st ∈ P_zero, {ω | Z ω ∈ Set.Icc (toIcc st).1 (toIcc st).2}) ∪
              (⋃ k ∈ U_idx, {ω | Z ω ∈ binSet K k})) :=
          measureReal_mono h_sub_cov (measure_ne_top μ _)
        _ ≤ μ.real {ω | Z ω ∉ Set.Icc (0 : ℝ) 1} +
              μ.real (⋃ st ∈ P_zero, {ω | Z ω ∈ Set.Icc (toIcc st).1 (toIcc st).2}) +
              μ.real (⋃ k ∈ U_idx, {ω | Z ω ∈ binSet K k}) := by
          refine (measureReal_union_le _ _).trans ?_; gcongr; exact measureReal_union_le _ _
        _ ≤ 0 + ∑ st ∈ P_zero, μ.real {ω | Z ω ∈ Set.Icc (toIcc st).1 (toIcc st).2} +
              ∑ k ∈ U_idx, binMass μ Z K k := by
          rw [h_null1]; gcongr
          · exact measureReal_biUnion_finset_le _ _
          · exact measureReal_biUnion_finset_le _ _
        _ = ∑ k ∈ U_idx, binMass μ Z K k := by rw [Finset.sum_eq_zero h_zero2, add_zero, zero_add]
        _ ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * ∑ k ∈ Finset.Icc 1 K, binMass μ Z K k := hP_sum
        _ ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ M * 2 :=
          mul_le_mul_of_nonneg_left (sum_binMass_le_two hZ_meas hK1) (by positivity)
        _ = (1 / 3 : ℝ) ^ M := by ring
        _ ≤ δ := one_third_pow_ceil_log_le hδ_pos
    exact ⟨ℐ, hℐ_sub_grid, hℐ_card_le, hℐ_disj, hℐ_pos, hℐ_condMean, hℐ_cov, hℐ_len⟩

end PartitionBoundedCondMean

end Papers.arxiv_2609_25388
