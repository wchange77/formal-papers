module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmehdi Jafari Fesharaki, Mohammadamin
   Rami, Aslan Tchamkerten, "Effective Context in Transformers: An Analysis of Fragmentation and
   Tokenization", arXiv:2605.13485 (v1), https://arxiv.org/abs/2605.13485. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13485.Defs
public import Papers.arxiv_2605_13485.GreedyVocab

import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Countable

/-!
# Stationary Tokenized Process, Palm Expectations, and Tokenized Population Loss

Constructs the canonical two-sided stationary tokenized process `tokenizedLaw Y μ 𝒵` on
`ℤ → Token 𝒵` for any two-sided stationary source `{Y_i}` via finite-`N` periodic-wrap Palm
measures, ultrafilter limits on finite cylinders, and countable Kolmogorov extension
(`TauCeti.Measure.exists_isProjectiveLimit_of_countable`). Proves strict two-sided stationarity,
almost-sure greedy adjacency and worst-case source-span containment, the Palm expectation identity
relating token-level sums to source-level expectations, bounds `1 ≤ α_𝒵 ≤ maxTokenLen 𝒵`, and
defines tokenized population log-loss `L_Z^tok`, optimal loss `ℒ_Z^tok(w)`, expected token
length `α_𝒵`, and compression rate `R_𝒵`.

## Main declarations

- `Papers.arxiv_2605_13485.tokenizedLaw`,
  `Papers.arxiv_2605_13485.isProbabilityMeasure_tokenizedLaw`,
  `Papers.arxiv_2605_13485.isTwoSidedStationary_tokenizedCoord`.
- `Papers.arxiv_2605_13485.ae_isGreedyAdjacent_tokenizedLaw`,
  `Papers.arxiv_2605_13485.ae_isValidTokenWindow_tokenizedLaw`,
  `Papers.arxiv_2605_13485.ae_worstCaseSpan_le_sourceSpan_tokenizedLaw`.
- `Papers.arxiv_2605_13485.sourceContextAtToken`,
  `Papers.arxiv_2605_13485.palmExpectation_tokenizedLaw`,
  `Papers.arxiv_2605_13485.palmExpectation_tokenizedLaw_eq`.
- `Papers.arxiv_2605_13485.expectedTokenLen`,
  `Papers.arxiv_2605_13485.one_le_expectedTokenLen`,
  `Papers.arxiv_2605_13485.expectedTokenLen_le_maxTokenLen`,
  `Papers.arxiv_2605_13485.tokPopulationLossENNReal`,
  `Papers.arxiv_2605_13485.tokPopulationLossReal`,
  `Papers.arxiv_2605_13485.optimalTokLoss`,
  `Papers.arxiv_2605_13485.compressionRate`.

## Source correspondence

In `main.tex` (Section 4, lines 870–938 and 1053–1069):
- Stationary tokenized process `{Z_j}` and boundary footnote (`main.tex:871-873`):
  `tokenizedLaw`, `isProbabilityMeasure_tokenizedLaw`, `isTwoSidedStationary_tokenizedCoord`,
  `ae_isGreedyAdjacent_tokenizedLaw`, `ae_isValidTokenWindow_tokenizedLaw`,
  `ae_worstCaseSpan_le_sourceSpan_tokenizedLaw`, `sourceContextAtToken`,
  `palmExpectation_tokenizedLaw`.
- Tokenized population log-loss `L_Z^tok(q̃)` (`main.tex:873-889`):
  `tokPopulationLossENNReal`, `tokPopulationLossReal`.
- Optimal tokenized loss `\mathcal{L}_Z^{\mathrm{tok}}(w)` (`main.tex:891-897`):
  `optimalTokLoss`, `optimalTokLoss_eq_optimalSourceLoss_div`.
- Expected token length `α_𝒵` and compression rate `R_𝒵` (`main.tex:1053-1068`):
  `expectedTokenLen`, `one_le_expectedTokenLen`, `expectedTokenLen_le_maxTokenLen`,
  `compressionRate`.

## Formalization Notes

None in Section 4's tokenized process, loss, and rate definitions.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_13485

/-! ### 1. Periodic Wraps, Ultrafilter Cylinder Limits, and `tokenizedLaw` -/

section PalmConstruction

private lemma measurable_of_finite_msc {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (f : X → Y) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_real s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private def perWrap {α : Type*} (zs : List α) (hm : 0 < zs.length) (j : ℕ) : ℤ → α :=
  fun k ↦ zs[((k + (j : ℤ)) % (zs.length : ℤ)).toNat]'(by
    have hpos : (0 : ℤ) < zs.length := Nat.cast_pos.mpr hm
    have h1 := Int.emod_nonneg (k + j) hpos.ne'
    have h2 := Int.emod_lt_of_pos (k + j) hpos
    omega)

private lemma perWrap_zero {α : Type*} (zs : List α) (hm : 0 < zs.length) (j : ℕ)
    (hj : j < zs.length) : perWrap zs hm j 0 = zs[j] := by
  simp only [perWrap, zero_add]
  have heq : ((j : ℤ) % (zs.length : ℤ)).toNat = j := by
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg j) (Nat.cast_lt.mpr hj), Int.toNat_natCast]
  congr 1

private lemma perWrap_shiftInt_one {α : Type*} (zs : List α) (hm : 0 < zs.length) (j : ℕ) :
    shiftInt α 1 (perWrap zs hm j) = perWrap zs hm (j + 1) := by
  ext k
  simp only [shiftInt_apply, perWrap]
  have heq : k + 1 + (j : ℤ) = k + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  congr 2; rw [heq]

private lemma perWrap_len {α : Type*} (zs : List α) (hm : 0 < zs.length) :
    perWrap zs hm zs.length = perWrap zs hm 0 := by
  ext k
  simp only [perWrap, Nat.cast_zero, add_zero]
  congr 1
  simp only [Int.add_emod_right]

private lemma sum_range_perWrap_shift {α : Type*} (zs : List α) (hm : 0 < zs.length)
    (F : (ℤ → α) → ℝ) :
    ∑ j ∈ Finset.range zs.length, F (shiftInt α 1 (perWrap zs hm j)) =
      ∑ j ∈ Finset.range zs.length, F (perWrap zs hm j) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp_rw [perWrap_shiftInt_one]
  have hn' : n + 1 = zs.length := by omega
  rw [hn, Finset.sum_range_succ, hn', perWrap_len zs hm,
    ← Finset.sum_range_succ' (fun k ↦ F (perWrap zs hm k)) n]

private lemma perWrap_interior {α : Type*} (zs : List α) (hm : 0 < zs.length) {W j : ℕ}
    (hWj : W ≤ j) (hjm : j < zs.length) (i : Fin W) :
    perWrap zs hm j (-(W : ℤ) + i.1) = zs[j - W + i.1]'(by omega) := by
  simp only [perWrap]
  have hidx : (-(W : ℤ) + (i.1 : ℤ) + (j : ℤ)) = ((j - W + i.1 : ℕ) : ℤ) := by omega
  have hlt : ((j - W + i.1 : ℕ) : ℤ) < (zs.length : ℤ) := by omega
  have heq : ((-(W : ℤ) + (i.1 : ℤ) + (j : ℤ)) % (zs.length : ℤ)).toNat = j - W + i.1 := by
    rw [hidx, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt, Int.toNat_natCast]
  congr 1

private lemma sum_range_not_isGreedyAdjacent_le_one {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴)
    (zs : List (Token 𝒵)) (hm : 0 < zs.length)
    (hadj : ∀ i (hi : i + 1 < zs.length), IsGreedyAdjacent 𝒵 zs[i] zs[i + 1]) (j : ℤ) :
    ∑ k ∈ Finset.range zs.length,
      (by classical
        exact if IsGreedyAdjacent 𝒵 (perWrap zs hm k j) (perWrap zs hm k (j + 1))
          then (0 : ℝ) else (1 : ℝ)) ≤ (1 : ℝ) := by
  classical
  let idx : ℕ → ℕ := fun k ↦ ((j + (k : ℤ)) % (zs.length : ℤ)).toNat
  have hpos : (0 : ℤ) < zs.length := Nat.cast_pos.mpr hm
  have hidx_lt : ∀ k, idx k < zs.length := fun k ↦ by
    have h1 := Int.emod_nonneg (j + k) hpos.ne'
    have h2 := Int.emod_lt_of_pos (j + k) hpos
    dsimp [idx]; omega
  have hidx_succ : ∀ k, idx k + 1 < zs.length →
      ((j + 1 + (k : ℤ)) % (zs.length : ℤ)).toNat = idx k + 1 := fun k hk ↦ by
    have h1 := Int.emod_nonneg (j + k) hpos.ne'
    have h1lt : (1 : ℤ) < zs.length := by have := hidx_lt k; omega
    have hlt : (j + k) % zs.length + 1 < zs.length := by dsimp [idx] at hk; omega
    have heq : (j + 1 + k) % zs.length = (j + k) % zs.length + 1 := by
      rw [show j + 1 + (k : ℤ) = (j + k) + 1 by ring, Int.add_emod,
        Int.emod_eq_of_lt zero_le_one h1lt, Int.emod_eq_of_lt (by omega) hlt]
    rw [heq]; dsimp [idx]; omega
  let S : Finset ℕ := (Finset.range zs.length).filter fun k ↦ idx k = zs.length - 1
  have hS_le : S.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have h1 := Int.emod_nonneg (j + k₁) hpos.ne'
    have h2 := Int.emod_nonneg (j + k₂) hpos.ne'
    have heq_mod : (j + k₁) % zs.length = (j + k₂) % zs.length := by
      have := hk₁.2.trans hk₂.2.symm
      dsimp [idx] at this; omega
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (j + k₁) - (j + k₂) = (k₁ : ℤ) - k₂ by ring] at heq_mod
    rcases Int.dvd_of_emod_eq_zero heq_mod with ⟨q, hq⟩
    have hk1_lt : (k₁ : ℤ) < zs.length := by exact_mod_cast hk₁.1
    have hk2_lt : (k₂ : ℤ) < zs.length := by exact_mod_cast hk₂.1
    have hq0 : q = 0 := by nlinarith
    subst hq0
    simp only [mul_zero] at hq
    omega
  calc ∑ k ∈ Finset.range zs.length,
        (if IsGreedyAdjacent 𝒵 (perWrap zs hm k j) (perWrap zs hm k (j + 1))
          then (0 : ℝ) else 1)
      ≤ ∑ k ∈ Finset.range zs.length, (if k ∈ S then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        by_cases hlt : idx k + 1 < zs.length
        · have hsucc := hidx_succ k hlt
          have hpw0 : perWrap zs hm k j = zs[idx k]'(hidx_lt k) := rfl
          have hpw1 : perWrap zs hm k (j + 1) = zs[idx k + 1]'hlt := by
            simp only [perWrap]
            congr 1
          have hga : IsGreedyAdjacent 𝒵 (perWrap zs hm k j) (perWrap zs hm k (j + 1)) := by
            rw [hpw0, hpw1]; exact hadj (idx k) hlt
          by_cases hkS : k ∈ S <;> simp [hga, hkS]
        · have hmem : k ∈ S := Finset.mem_filter.mpr ⟨hk, by have := hidx_lt k; omega⟩
          by_cases hga : IsGreedyAdjacent 𝒵 (perWrap zs hm k j) (perWrap zs hm k (j + 1)) <;>
            simp [hmem, hga]
    _ = (S.card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    _ ≤ 1 := by exact_mod_cast hS_le

private def palmSeq {Ω 𝒴 : Type*} (Y : ℤ → Ω → 𝒴) (N : ℕ) (ω : Ω) : List 𝒴 :=
  List.ofFn fun i : Fin N ↦ Y (i.1 + 1) ω

private def palmTokens {Ω 𝒴 : Type*} (Y : ℤ → Ω → 𝒴) (𝒵 : GreedyVocab 𝒴) (N : ℕ)
    (ω : Ω) : List (Token 𝒵) :=
  greedyParse 𝒵 (palmSeq Y N ω)

private def palmLen {Ω 𝒴 : Type*} (Y : ℤ → Ω → 𝒴) (𝒵 : GreedyVocab 𝒴) (N : ℕ) (ω : Ω) : ℕ :=
  (palmTokens Y 𝒵 N ω).length

private lemma one_le_palmLen {Ω 𝒴 : Type*} (Y : ℤ → Ω → 𝒴) (𝒵 : GreedyVocab 𝒴) (N' : ℕ)
    (ω : Ω) : 1 ≤ palmLen Y 𝒵 (N' + 1) ω :=
  one_le_length_greedyParse 𝒵 (by simp [palmSeq])

private lemma pos_palmLen {Ω 𝒴 : Type*} (Y : ℤ → Ω → 𝒴) (𝒵 : GreedyVocab 𝒴) (N' : ℕ)
    (ω : Ω) : 0 < (palmTokens Y 𝒵 (N' + 1) ω).length :=
  one_le_length_greedyParse 𝒵 (by simp [palmSeq])

private lemma len_le_palmLen_mul_maxTokenLen {Ω 𝒴 : Type*} (Y : ℤ → Ω → 𝒴) (𝒵 : GreedyVocab 𝒴)
    (N' : ℕ) (ω : Ω) : N' + 1 ≤ palmLen Y 𝒵 (N' + 1) ω * maxTokenLen 𝒵 := by
  calc N' + 1 = (palmSeq Y (N' + 1) ω).length := by simp [palmSeq]
    _ ≤ palmLen Y 𝒵 (N' + 1) ω * maxTokenLen 𝒵 :=
        length_le_length_greedyParse_mul_maxTokenLen 𝒵 _

private lemma integrable_of_finWindow_bound {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℤ → Ω → 𝒴} (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ)
    (N : ℕ) (F : (Fin N → 𝒴) → ℝ) (C : ℝ) (hC : ∀ u, |F u| ≤ C) :
    Integrable (fun ω ↦ F fun i : Fin N ↦ Y (i.1 + 1) ω) μ := by
  have _ : Finite 𝒴 := finite_of_greedyVocab 𝒵
  have hF : Measurable F := measurable_of_finite_msc F
  have hu : AEMeasurable (fun ω (i : Fin N) ↦ Y (i.1 + 1) ω) μ :=
    AEMeasurable.of_eval fun i ↦ hY (i.1 + 1)
  refine Integrable.of_bound (hF.comp_aemeasurable hu).aestronglyMeasurable C ?_
  exact ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs] using hC _

private def palmSum {Ω 𝒴 : Type*} (Y : ℤ → Ω → 𝒴) (𝒵 : GreedyVocab 𝒴) (N' : ℕ)
    (Φ : (ℤ → Token 𝒵) → ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (palmLen Y 𝒵 (N' + 1) ω),
    Φ (perWrap (palmTokens Y 𝒵 (N' + 1) ω) (pos_palmLen Y 𝒵 N' ω) j)

private lemma integrable_palmSum {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsFiniteMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ)
    (Φ : (ℤ → Token 𝒵) → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ z, |Φ z| ≤ B) :
    Integrable (palmSum Y 𝒵 N' Φ) μ := by
  let F : (Fin (N' + 1) → 𝒴) → ℝ := fun u ↦
    let zs := greedyParse 𝒵 (List.ofFn u)
    ∑ j ∈ Finset.range zs.length,
      Φ (perWrap zs (one_le_length_greedyParse 𝒵 (by simp)) j)
  have heq : palmSum Y 𝒵 N' Φ = fun ω ↦ F fun i : Fin (N' + 1) ↦ Y (i.1 + 1) ω := rfl
  rw [heq]
  refine integrable_of_finWindow_bound 𝒵 hY (N' + 1) F (((N' : ℝ) + 1) * B) fun u ↦ ?_
  dsimp only [F]
  have hle := length_greedyParse_le 𝒵 (List.ofFn u)
  rw [List.length_ofFn] at hle
  calc |∑ j ∈ Finset.range (greedyParse 𝒵 (List.ofFn u)).length, _|
      ≤ ∑ j ∈ Finset.range (greedyParse 𝒵 (List.ofFn u)).length, |_| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (greedyParse 𝒵 (List.ofFn u)).length, B :=
        Finset.sum_le_sum fun j _ ↦ hB _
    _ = ((greedyParse 𝒵 (List.ofFn u)).length : ℝ) * B := by simp
    _ ≤ ((N' : ℝ) + 1) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hB0

private def palmDenom {Ω 𝒴 : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → 𝒴) (μ : Measure Ω)
    (𝒵 : GreedyVocab 𝒴) (N' : ℕ) : ℝ :=
  ∫ ω, palmSum Y 𝒵 N' (fun _ ↦ 1) ω ∂μ

private lemma palmDenom_eq_integral_len {Ω 𝒴 : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → 𝒴)
    (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (N' : ℕ) :
    palmDenom Y μ 𝒵 N' = ∫ ω, (palmLen Y 𝒵 (N' + 1) ω : ℝ) ∂μ := by
  simp [palmDenom, palmSum]

private lemma integrable_palmLen {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) :
    Integrable (fun ω ↦ (palmLen Y 𝒵 (N' + 1) ω : ℝ)) μ := by
  have heq : (fun ω ↦ (palmLen Y 𝒵 (N' + 1) ω : ℝ)) = palmSum Y 𝒵 N' (fun _ ↦ 1) := by
    ext ω; simp [palmSum]
  rw [heq]
  exact integrable_palmSum 𝒵 hY N' (fun _ ↦ 1) 1 zero_le_one fun _ ↦ by norm_num

private lemma one_le_palmDenom {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) :
    1 ≤ palmDenom Y μ 𝒵 N' := by
  rw [palmDenom_eq_integral_len, ← show ∫ _ : Ω, (1 : ℝ) ∂μ = 1 from by simp]
  exact integral_mono (integrable_const 1) (integrable_palmLen 𝒵 hY N')
    fun ω ↦ by exact_mod_cast one_le_palmLen Y 𝒵 N' ω

private lemma div_maxTokenLen_le_palmDenom {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) :
    ((N' : ℝ) + 1) / (maxTokenLen 𝒵 : ℝ) ≤ palmDenom Y μ 𝒵 N' := by
  have hmax : (0 : ℝ) < maxTokenLen 𝒵 := by exact_mod_cast one_le_maxTokenLen 𝒵
  rw [palmDenom_eq_integral_len, ← show ∫ _ : Ω, ((N' : ℝ) + 1) / maxTokenLen 𝒵 ∂μ =
      ((N' : ℝ) + 1) / maxTokenLen 𝒵 from by simp]
  refine integral_mono (integrable_const _) (integrable_palmLen 𝒵 hY N') fun ω ↦ ?_
  rw [div_le_iff₀ hmax]
  exact_mod_cast len_le_palmLen_mul_maxTokenLen Y 𝒵 N' ω

private def cylInd {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (I : Finset ℤ)
    (x : ↥I → Token 𝒵) (z : ℤ → Token 𝒵) : ℝ := by
  classical
  exact if I.restrict z = x then 1 else 0

private def palmCylProb {Ω 𝒴 : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → 𝒴) (μ : Measure Ω)
    (𝒵 : GreedyVocab 𝒴) (N' : ℕ) (I : Finset ℤ) (x : ↥I → Token 𝒵) : ℝ :=
  (∫ ω, palmSum Y 𝒵 N' (cylInd I x) ω ∂μ) / palmDenom Y μ 𝒵 N'

private lemma palmCylProb_integrable {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) (I : Finset ℤ)
    (x : ↥I → Token 𝒵) :
    Integrable (palmSum Y 𝒵 N' (cylInd I x)) μ :=
  integrable_palmSum 𝒵 hY N' _ 1 zero_le_one fun _ ↦ by
    dsimp [cylInd]; split_ifs <;> norm_num

private lemma palmCylProb_nonneg {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) (I : Finset ℤ)
    (x : ↥I → Token 𝒵) : 0 ≤ palmCylProb Y μ 𝒵 N' I x := by
  have hden : 0 < palmDenom Y μ 𝒵 N' := lt_of_lt_of_le zero_lt_one (one_le_palmDenom 𝒵 hY N')
  refine div_nonneg (integral_nonneg fun ω ↦ Finset.sum_nonneg fun j _ ↦ ?_) hden.le
  dsimp [cylInd]; split_ifs <;> norm_num

private lemma palmCylProb_le_one {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) (I : Finset ℤ)
    (x : ↥I → Token 𝒵) : palmCylProb Y μ 𝒵 N' I x ≤ 1 := by
  have hden : 0 < palmDenom Y μ 𝒵 N' := lt_of_lt_of_le zero_lt_one (one_le_palmDenom 𝒵 hY N')
  rw [palmCylProb, div_le_one hden, palmDenom_eq_integral_len]
  refine integral_mono (palmCylProb_integrable 𝒵 hY N' I x) (integrable_palmLen 𝒵 hY N')
    fun ω ↦ ?_
  calc palmSum Y 𝒵 N' (cylInd I x) ω
      ≤ ∑ _j ∈ Finset.range (palmLen Y 𝒵 (N' + 1) ω), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by dsimp [cylInd]; split_ifs <;> norm_num
    _ = (palmLen Y 𝒵 (N' + 1) ω : ℝ) := by simp

private lemma palmCylProb_mem_Icc {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) (I : Finset ℤ)
    (x : ↥I → Token 𝒵) : palmCylProb Y μ 𝒵 N' I x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨palmCylProb_nonneg 𝒵 hY N' I x, palmCylProb_le_one 𝒵 hY N' I x⟩

private lemma sum_palmCylProb {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) (I : Finset ℤ) :
    ∑ x : (↥I → Token 𝒵), palmCylProb Y μ 𝒵 N' I x = 1 := by
  classical
  have hden : 0 < palmDenom Y μ 𝒵 N' := lt_of_lt_of_le zero_lt_one (one_le_palmDenom 𝒵 hY N')
  simp_rw [palmCylProb]
  simp_rw [← Finset.sum_div]
  rw [← integral_finset_sum_real Finset.univ fun x _ ↦ palmCylProb_integrable 𝒵 hY N' I x]
  have hsum_ω : ∀ ω, (∑ x : (↥I → Token 𝒵), palmSum Y 𝒵 N' (cylInd I x) ω) =
      (palmLen Y 𝒵 (N' + 1) ω : ℝ) := fun ω ↦ by
    dsimp only [palmSum, cylInd]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  simp_rw [hsum_ω, ← palmDenom_eq_integral_len]
  exact div_self hden.ne'

private lemma sum_restrict_palmCylProb {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (N' : ℕ) {I J : Finset ℤ}
    (hJI : J ⊆ I) (y : ↥J → Token 𝒵)
    [DecidablePred fun x : ↥I → Token 𝒵 ↦ Finset.restrict₂ (π := fun _ ↦ Token 𝒵) hJI x = y] :
    ∑ x ∈ Finset.univ.filter (fun x : ↥I → Token 𝒵 ↦
        Finset.restrict₂ (π := fun _ ↦ Token 𝒵) hJI x = y),
      palmCylProb Y μ 𝒵 N' I x = palmCylProb Y μ 𝒵 N' J y := by
  classical
  simp_rw [palmCylProb]
  rw [← Finset.sum_div, ← integral_finset_sum_real _
    fun x _ ↦ palmCylProb_integrable 𝒵 hY N' I x]
  congr 1
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only [palmSum, cylInd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact if_congr Iff.rfl rfl rfl

private def palmUltrafilter : Ultrafilter ℕ :=
  Ultrafilter.of atTop

private lemma ulimIcc_exists (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Tendsto f (palmUltrafilter : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, hx, hle⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map f palmUltrafilter) (by
    rw [Ultrafilter.coe_map, Filter.map_le_iff_le_comap, Filter.comap_principal,
      Filter.le_principal_iff]
    exact Filter.Eventually.of_forall hf)
  rw [Ultrafilter.coe_map] at hle
  exact ⟨x, hx, hle⟩

private def ulimIcc (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  Classical.choose (ulimIcc_exists f hf)

private def limitCylProb {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (I : Finset ℤ)
    (x : ↥I → Token 𝒵) : ℝ :=
  ulimIcc (fun N' ↦ palmCylProb Y μ 𝒵 N' I x) (fun N' ↦ palmCylProb_mem_Icc 𝒵 hY N' I x)

private lemma limitCylProb_tendsto {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (I : Finset ℤ)
    (x : ↥I → Token 𝒵) :
    Tendsto (fun N' ↦ palmCylProb Y μ 𝒵 N' I x) (palmUltrafilter : Filter ℕ)
      (𝓝 (limitCylProb 𝒵 hY I x)) :=
  (Classical.choose_spec
    (ulimIcc_exists (fun N' ↦ palmCylProb Y μ 𝒵 N' I x)
      (fun N' ↦ palmCylProb_mem_Icc 𝒵 hY N' I x))).2

private lemma limitCylProb_nonneg {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (I : Finset ℤ)
    (x : ↥I → Token 𝒵) : 0 ≤ limitCylProb 𝒵 hY I x :=
  (Classical.choose_spec
    (ulimIcc_exists (fun N' ↦ palmCylProb Y μ 𝒵 N' I x)
      (fun N' ↦ palmCylProb_mem_Icc 𝒵 hY N' I x))).1.1

private lemma sum_limitCylProb {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (I : Finset ℤ) :
    ∑ x : (↥I → Token 𝒵), limitCylProb 𝒵 hY I x = 1 := by
  have ht1 := tendsto_finset_sum_real Finset.univ fun x (_ : x ∈ Finset.univ) ↦
    limitCylProb_tendsto 𝒵 hY I x
  have ht2 : Tendsto (fun N' ↦ ∑ x : (↥I → Token 𝒵), palmCylProb Y μ 𝒵 N' I x)
      (palmUltrafilter : Filter ℕ) (𝓝 1) := by
    simp_rw [sum_palmCylProb 𝒵 hY _ I]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht1 ht2

private lemma sum_restrict_limitCylProb {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) {I J : Finset ℤ}
    (hJI : J ⊆ I) (y : ↥J → Token 𝒵)
    [DecidablePred fun x : ↥I → Token 𝒵 ↦ Finset.restrict₂ (π := fun _ ↦ Token 𝒵) hJI x = y] :
    ∑ x ∈ Finset.univ.filter (fun x : ↥I → Token 𝒵 ↦
        Finset.restrict₂ (π := fun _ ↦ Token 𝒵) hJI x = y),
      limitCylProb 𝒵 hY I x = limitCylProb 𝒵 hY J y := by
  classical
  have ht1 := tendsto_finset_sum_real
    (Finset.univ.filter (fun x : ↥I → Token 𝒵 ↦
      Finset.restrict₂ (π := fun _ ↦ Token 𝒵) hJI x = y))
    fun x _ ↦ limitCylProb_tendsto 𝒵 hY I x
  have ht2 : Tendsto (fun N' ↦
      ∑ x ∈ Finset.univ.filter (fun x : ↥I → Token 𝒵 ↦
          Finset.restrict₂ (π := fun _ ↦ Token 𝒵) hJI x = y),
        palmCylProb Y μ 𝒵 N' I x)
      (palmUltrafilter : Filter ℕ) (𝓝 (limitCylProb 𝒵 hY J y)) := by
    have hfun : ∀ N' : ℕ, (∑ x ∈ Finset.univ.filter (fun x : ↥I → Token 𝒵 ↦
          Finset.restrict₂ (π := fun _ ↦ Token 𝒵) hJI x = y),
          palmCylProb Y μ 𝒵 N' I x) = palmCylProb Y μ 𝒵 N' J y := fun N' ↦ by
      convert sum_restrict_palmCylProb 𝒵 hY N' hJI y
    simp_rw [hfun]
    exact limitCylProb_tendsto 𝒵 hY J y
  exact tendsto_nhds_unique ht1 ht2

private def palmFinPMF {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (I : Finset ℤ) :
    PMF (↥I → Fin (Fintype.card (Token 𝒵))) :=
  let e := Fintype.equivFin (Token 𝒵)
  PMF.ofFintype
    (fun u ↦ ENNReal.ofReal (limitCylProb 𝒵 hY I fun i ↦ e.symm (u i)))
    (by
      let E : (↥I → Fin (Fintype.card (Token 𝒵))) ≃ (↥I → Token 𝒵) :=
        Equiv.piCongrRight fun _ ↦ e.symm
      rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ limitCylProb_nonneg 𝒵 hY I _,
        Fintype.sum_equiv E (fun u ↦ limitCylProb 𝒵 hY I fun i ↦ e.symm (u i))
          (limitCylProb 𝒵 hY I) (fun _ ↦ rfl),
        sum_limitCylProb 𝒵 hY I, ENNReal.ofReal_one])

private def palmFinMeasureFamily {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) (I : Finset ℤ) :
    Measure (↥I → Fin (Fintype.card (Token 𝒵))) :=
  (palmFinPMF 𝒵 hY I).toMeasure

private lemma isProjectiveMeasureFamily_palmFin {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (𝒵 : GreedyVocab 𝒴) (hY : ∀ i, AEMeasurable (Y i) μ) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ Fin (Fintype.card (Token 𝒵)))
      (palmFinMeasureFamily 𝒵 hY) := by
  classical
  let e := Fintype.equivFin (Token 𝒵)
  intro I J hJI
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply
    (Finset.measurable_restrict₂ (X := fun _ : ℤ ↦ Fin (Fintype.card (Token 𝒵))) hJI)
    (measurableSet_singleton y)]
  have hpre : Finset.restrict₂ (π := fun _ : ℤ ↦ Fin (Fintype.card (Token 𝒵))) hJI ⁻¹'
      ({y} : Set (↥J → Fin (Fintype.card (Token 𝒵)))) =
      ((Finset.univ.filter fun u : ↥I → Fin (Fintype.card (Token 𝒵)) ↦
        Finset.restrict₂ (π := fun _ : ℤ ↦ Fin (Fintype.card (Token 𝒵))) hJI u = y : Finset _) :
        Set _) := by ext u; simp
  rw [hpre, ← sum_measure_singleton]
  have hsing_I : ∀ u, palmFinMeasureFamily 𝒵 hY I {u} =
      ENNReal.ofReal (limitCylProb 𝒵 hY I fun i ↦ e.symm (u i)) := fun u ↦ by
    rw [palmFinMeasureFamily, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u),
      palmFinPMF, PMF.ofFintype_apply]
  have hsing_J : palmFinMeasureFamily 𝒵 hY J {y} =
      ENNReal.ofReal (limitCylProb 𝒵 hY J fun j ↦ e.symm (y j)) := by
    rw [palmFinMeasureFamily, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      palmFinPMF, PMF.ofFintype_apply]
  simp_rw [hsing_I]
  rw [hsing_J, ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ limitCylProb_nonneg 𝒵 hY I _]
  congr 1
  let E : (↥I → Fin (Fintype.card (Token 𝒵))) ≃ (↥I → Token 𝒵) :=
    Equiv.piCongrRight fun _ ↦ e.symm
  have hfilter : ∑ u ∈ Finset.univ.filter (fun u ↦
        Finset.restrict₂ (π := fun _ : ℤ ↦ Fin (Fintype.card (Token 𝒵))) hJI u = y),
      limitCylProb 𝒵 hY I (fun i ↦ e.symm (u i)) =
      ∑ x ∈ Finset.univ.filter (fun x : ↥I → Token 𝒵 ↦
        Finset.restrict₂ (π := fun _ : ℤ ↦ Token 𝒵) hJI x = fun j ↦ e.symm (y j)),
      limitCylProb 𝒵 hY I x := by
    refine Finset.sum_bijective E E.bijective (fun u ↦ ?_) (fun u _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu ↦ funext fun j ↦ congrArg e.symm (congrFun hu j),
      fun hx ↦ funext fun j ↦ e.symm.injective (congrFun hx j)⟩
  rw [hfilter]
  exact (sum_restrict_limitCylProb 𝒵 hY hJI _).symm

private def palmTokenEquivFin {𝒴 : Type*} (𝒵 : GreedyVocab 𝒴) :
    Token 𝒵 ≃ᵐ Fin (Fintype.card (Token 𝒵)) where
  toEquiv := Fintype.equivFin (Token 𝒵)
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private def palmTokenPiEquiv {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} :
    (ℤ → Fin (Fintype.card (Token 𝒵))) ≃ᵐ (ℤ → Token 𝒵) :=
  MeasurableEquiv.piCongrRight fun _ ↦ (palmTokenEquivFin 𝒵).symm

private def palmLimitLaw {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω}
    (hprob : IsProbabilityMeasure μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (𝒵 : GreedyVocab 𝒴) :
    {ν : Measure (ℤ → Token 𝒵) // IsProbabilityMeasure ν ∧
      ∀ (I : Finset ℤ) (x : ↥I → Token 𝒵),
        ν {z | I.restrict z = x} = ENNReal.ofReal (limitCylProb 𝒵 hY I x)} := by
  let _ : ∀ I : Finset ℤ, IsProbabilityMeasure (palmFinMeasureFamily 𝒵 hY I) := fun I ↦
    PMF.toMeasure.isProbabilityMeasure _
  have hproj := TauCeti.Measure.exists_isProjectiveLimit_of_countable
    (X := fun _ : ℤ ↦ Fin (Fintype.card (Token 𝒵)))
    (palmFinMeasureFamily 𝒵 hY) (isProjectiveMeasureFamily_palmFin 𝒵 hY)
  let ν₀ := Classical.choose hproj
  have hν₀ := Classical.choose_spec hproj
  have _ : IsProbabilityMeasure ν₀ := hν₀.1
  let ν : Measure (ℤ → Token 𝒵) := ν₀.map palmTokenPiEquiv
  refine ⟨ν, inferInstance, fun I x ↦ ?_⟩
  have hpre : {z : ℤ → Token 𝒵 | I.restrict z = x} =
      I.restrict ⁻¹' ({x} : Set (↥I → Token 𝒵)) := rfl
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton x),
    Measure.map_map (Finset.measurable_restrict I) palmTokenPiEquiv.measurable]
  let e := Fintype.equivFin (Token 𝒵)
  let u : ↥I → Fin (Fintype.card (Token 𝒵)) := fun i ↦ e (x i)
  let Φ : (↥I → Fin (Fintype.card (Token 𝒵))) ≃ᵐ (↥I → Token 𝒵) :=
    MeasurableEquiv.piCongrRight fun _ : I ↦ (palmTokenEquivFin 𝒵).symm
  have hcomp : I.restrict ∘ palmTokenPiEquiv = Φ ∘ I.restrict := by ext f i; rfl
  rw [hcomp, ← Measure.map_map Φ.measurable
      (Finset.measurable_restrict (X := fun _ : ℤ ↦ Fin (Fintype.card (Token 𝒵))) I),
    hν₀.2 I, Measure.map_apply Φ.measurable (measurableSet_singleton x)]
  have hpre_u : Φ ⁻¹' {x} = ({u} : Set (↥I → Fin (Fintype.card (Token 𝒵)))) := by
    ext v
    change (fun i ↦ e.symm (v i)) = x ↔ v = u
    simp only [funext_iff, u, Equiv.symm_apply_eq]
  rw [hpre_u, palmFinMeasureFamily,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u),
    palmFinPMF, PMF.ofFintype_apply]
  congr 2; ext i; simp [u, e]

/-- Canonical two-sided stationary tokenized process law on `ℤ → Token 𝒵` associated with
source process `{Y_i}` under `μ`, constructed as an ultrafilter Palm limit of finite-`N`
periodic-wrap greedy parses via countable Kolmogorov extension. -/
def tokenizedLaw {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) : Measure (ℤ → Token 𝒵) := by
  classical
  exact if h : IsProbabilityMeasure μ ∧ ∀ i, AEMeasurable (Y i) μ then
    (palmLimitLaw h.1 h.2 𝒵).1
  else
    Measure.dirac fun _ ↦ singletonToken 𝒵 (Classical.arbitrary 𝒴)

instance instIsProbabilityMeasureTokenizedLaw {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    IsProbabilityMeasure (tokenizedLaw Y μ 𝒵) := by
  classical
  rw [tokenizedLaw]
  split_ifs with h
  · exact (palmLimitLaw h.1 h.2 𝒵).2.1
  · infer_instance

/-- The canonical tokenized process law `tokenizedLaw Y μ 𝒵` is a probability measure. -/
theorem isProbabilityMeasure_tokenizedLaw {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    IsProbabilityMeasure (tokenizedLaw Y μ 𝒵) :=
  inferInstance

private lemma tokenizedLaw_cylinder_tendsto {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [hprob : IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (𝒵 : GreedyVocab 𝒴)
    (I : Finset ℤ) (x : ↥I → Token 𝒵) :
    Tendsto (fun N' ↦ palmCylProb Y μ 𝒵 N' I x) (palmUltrafilter : Filter ℕ)
      (𝓝 ((tokenizedLaw Y μ 𝒵).real {z | I.restrict z = x})) := by
  classical
  have hdef : tokenizedLaw Y μ 𝒵 = (palmLimitLaw hprob hY 𝒵).1 := by
    simp [tokenizedLaw, hprob, hY]
  rw [hdef, Measure.real_def, (palmLimitLaw hprob hY 𝒵).2.2 I x,
    ENNReal.toReal_ofReal (limitCylProb_nonneg 𝒵 hY I x)]
  exact limitCylProb_tendsto 𝒵 hY I x

private lemma tokenizedLaw_integral_cylinder {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [hprob : IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (𝒵 : GreedyVocab 𝒴)
    (I : Finset ℤ) (F : (↥I → Token 𝒵) → ℝ) :
    Tendsto (fun N' ↦
      (∫ ω, palmSum Y 𝒵 N' (fun z ↦ F (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N')
      (palmUltrafilter : Filter ℕ)
      (𝓝 (∫ z, F (I.restrict z) ∂(tokenizedLaw Y μ 𝒵))) := by
  classical
  set ν := tokenizedLaw Y μ 𝒵
  have hF_meas : Measurable F := measurable_of_finite_msc F
  have hint_z : ∫ z, F (I.restrict z) ∂ν =
      ∑ x : (↥I → Token 𝒵), ν.real {z | I.restrict z = x} * F x := by
    rw [← integral_map (Finset.measurable_restrict I).aemeasurable hF_meas.aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, Measure.real_def, Measure.map_apply (Finset.measurable_restrict I)
      (measurableSet_singleton x)]
    rfl
  rw [hint_z]
  have ht := tendsto_finset_sum_real Finset.univ fun x (_ : x ∈ Finset.univ) ↦
    (tokenizedLaw_cylinder_tendsto hY 𝒵 I x).mul (tendsto_const_nhds (x := F x))
  refine ht.congr fun N' ↦ ?_
  have hint_x : ∀ x : (↥I → Token 𝒵),
      Integrable (fun ω ↦ palmSum Y 𝒵 N' (cylInd I x) ω * F x) μ :=
    fun x ↦ (palmCylProb_integrable 𝒵 hY N' I x).mul_const (F x)
  simp_rw [palmCylProb, div_mul_eq_mul_div, ← Finset.sum_div, ← integral_mul_const]
  rw [← integral_finset_sum_real Finset.univ fun x _ ↦ hint_x x]
  congr 1
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only [palmSum, cylInd]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end PalmConstruction

/-! ### 2. Stationarity, Greedy Adjacency, and Palm Expectations -/

section StationaryAndPalm

/-- **Two-sided strict stationarity of `{Z_j}`.** Under `tokenizedLaw Y μ 𝒵`, the canonical
coordinate process `Z_j(z) = z j` is strictly stationary (`shiftInt` preserves `tokenizedLaw`). -/
theorem isTwoSidedStationary_tokenizedCoord {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    IsTwoSidedStationary (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) (tokenizedLaw Y μ 𝒵) := by
  classical
  rw [isTwoSidedStationary_iff]
  have hcoord : ∀ j : ℤ, AEMeasurable (fun z : ℤ → Token 𝒵 ↦ z j) (tokenizedLaw Y μ 𝒵) :=
    fun j ↦ (measurable_pi_apply j).aemeasurable
  have hpath : pathLawZ (tokenizedLaw Y μ 𝒵) (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) =
      tokenizedLaw Y μ 𝒵 := by
    rw [pathLawZ_def]; exact Measure.map_id
  refine ⟨hcoord, ?_⟩
  rw [hpath]
  refine ⟨measurable_shiftInt 1, ?_⟩
  by_cases h : IsProbabilityMeasure μ ∧ ∀ i, AEMeasurable (Y i) μ
  · obtain ⟨hprob, hY⟩ := h
    set ν := tokenizedLaw Y μ 𝒵
    let Q (I : Finset ℤ) : Measure (↥I → Token 𝒵) := ν.map I.restrict
    have hQ_fin : ∀ I, IsFiniteMeasure (Q I) := fun I ↦ by dsimp [Q]; infer_instance
    have h1 : IsProjectiveLimit ν Q := fun _ ↦ rfl
    have h2 : IsProjectiveLimit (ν.map (shiftInt (Token 𝒵) 1)) Q := fun I ↦ by
      refine Measure.ext_of_singleton fun x ↦ ?_
      rw [Measure.map_map (Finset.measurable_restrict I) (measurable_shiftInt 1),
        Measure.map_apply ((Finset.measurable_restrict I).comp (measurable_shiftInt 1))
          (measurableSet_singleton x)]
      dsimp [Q]
      rw [Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton x)]
      let I' : Finset ℤ := I.map (addRightEmbedding 1)
      let x' : ↥I' → Token 𝒵 := fun i ↦ x ⟨i.1 - 1, by
        obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp i.2
        have : i.1 = j + 1 := hij.symm
        simpa [this] using hj⟩
      have hpre : (I.restrict ∘ shiftInt (Token 𝒵) 1) ⁻¹' {x} = {z | I'.restrict z = x'} := by
        ext z
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, funext_iff, Finset.restrict_def, shiftInt_apply]
        constructor
        · intro hz i
          obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp i.2
          have hj1 : j + 1 = i.1 := hij
          simpa [x', ← hj1] using hz ⟨j, hj⟩
        · intro hz j
          have hj' : j.1 + 1 ∈ I' := Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩
          simpa [x'] using hz ⟨j.1 + 1, hj'⟩
      have hpre_I : I.restrict ⁻¹' ({x} : Set (↥I → Token 𝒵)) =
          {z : ℤ → Token 𝒵 | I.restrict z = x} := rfl
      rw [hpre, hpre_I]
      have hreal_eq : ν.real {z | I'.restrict z = x'} = ν.real {z | I.restrict z = x} := by
        have ht1 := tokenizedLaw_cylinder_tendsto hY 𝒵 I' x'
        have ht2 := tokenizedLaw_cylinder_tendsto hY 𝒵 I x
        have hfin_eq : ∀ N', palmCylProb Y μ 𝒵 N' I' x' = palmCylProb Y μ 𝒵 N' I x := fun N' ↦ by
          dsimp only [palmCylProb]
          congr 1
          refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
          let zs := palmTokens Y 𝒵 (N' + 1) ω
          have hm : 0 < zs.length := pos_palmLen Y 𝒵 N' ω
          let F : (ℤ → Token 𝒵) → ℝ := fun z ↦ if I.restrict z = x then 1 else 0
          have heq_shift : ∀ j,
              cylInd I' x' (perWrap zs hm j) =
                F (shiftInt (Token 𝒵) 1 (perWrap zs hm j)) := fun j ↦ by
            simp only [cylInd, F]
            congr 1; apply propext
            simp only [funext_iff, Finset.restrict_def, shiftInt_apply]
            constructor
            · intro h' i
              exact by simpa [x'] using h' ⟨i.1 + 1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
            · intro h' i
              obtain ⟨k, hk, hik⟩ := Finset.mem_map.mp i.2
              have hk1 : k + 1 = i.1 := hik
              simpa [x', ← hk1] using h' ⟨k, hk⟩
          have h_lhs : palmSum Y 𝒵 N' (cylInd I' x') ω =
              ∑ j ∈ Finset.range zs.length, cylInd I' x' (perWrap zs hm j) := rfl
          rw [h_lhs]
          simp_rw [heq_shift]
          exact sum_range_perWrap_shift zs hm F
        simp_rw [hfin_eq] at ht1
        exact tendsto_nhds_unique ht1 ht2
      rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top ν _)]
    exact IsProjectiveLimit.unique h2 h1
  · have hν : tokenizedLaw Y μ 𝒵 =
        Measure.dirac fun _ ↦ singletonToken 𝒵 (Classical.arbitrary 𝒴) := by
      simp [tokenizedLaw, h]
    rw [hν, Measure.map_dirac' (measurable_shiftInt 1)]
    congr 1
    ext k
    simp [shiftInt_apply]

/-- **Almost-sure greedy adjacency along the stationary tokenized process.** For every `j : ℤ`,
consecutive tokens `(Z_j, Z_{j+1})` satisfy `IsGreedyAdjacent 𝒵 (Z j) (Z (j + 1))` almost surely. -/
theorem ae_isGreedyAdjacent_tokenizedLaw {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (𝒵 : GreedyVocab 𝒴) :
    ∀ᵐ z ∂(tokenizedLaw Y μ 𝒵), ∀ j : ℤ, IsGreedyAdjacent 𝒵 (z j) (z (j + 1)) := by
  classical
  rw [ae_all_iff]
  intro j
  set ν := tokenizedLaw Y μ 𝒵
  let I : Finset ℤ := {j, j + 1}
  let bad : (↥I → Token 𝒵) → Prop := fun x ↦
    ¬ IsGreedyAdjacent 𝒵 (x ⟨j, by simp [I]⟩) (x ⟨j + 1, by simp [I]⟩)
  let F : (↥I → Token 𝒵) → ℝ := fun x ↦ if bad x then 1 else 0
  have hlim := tokenizedLaw_integral_cylinder hY 𝒵 I F
  have hint_eq : ∫ z, F (I.restrict z) ∂ν =
      ν.real {z : ℤ → Token 𝒵 | ¬ IsGreedyAdjacent 𝒵 (z j) (z (j + 1))} := by
    have hset : (fun z : ℤ → Token 𝒵 ↦ F (I.restrict z)) =
        ({z : ℤ → Token 𝒵 | ¬ IsGreedyAdjacent 𝒵 (z j) (z (j + 1))}).indicator 1 := by
      ext z
      dsimp only [F, bad, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq, Finset.restrict_def]
      split_ifs <;> rfl
    have hm : MeasurableSet {z : ℤ → Token 𝒵 | ¬ IsGreedyAdjacent 𝒵 (z j) (z (j + 1))} := by
      have hpre : {z : ℤ → Token 𝒵 | ¬ IsGreedyAdjacent 𝒵 (z j) (z (j + 1))} =
          I.restrict ⁻¹' {x : ↥I → Token 𝒵 | bad x} := by ext z; simp [bad]
      rw [hpre]
      exact (Set.toFinite _).measurableSet.preimage (Finset.measurable_restrict I)
    rw [hset, integral_indicator_one hm]
  rw [hint_eq] at hlim
  have hbound : ∀ N' : ℕ,
      (∫ ω, palmSum Y 𝒵 N' (fun z ↦ F (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N' ≤
        (maxTokenLen 𝒵 : ℝ) / ((N' : ℝ) + 1) := fun N' ↦ by
    have hden_pos : 0 < palmDenom Y μ 𝒵 N' :=
      lt_of_lt_of_le zero_lt_one (one_le_palmDenom 𝒵 hY N')
    have hint_F : Integrable (palmSum Y 𝒵 N' (fun z ↦ F (I.restrict z))) μ :=
      integrable_palmSum 𝒵 hY N' _ 1 zero_le_one fun _ ↦ by dsimp [F]; split_ifs <;> norm_num
    have hnum_le : (∫ ω, palmSum Y 𝒵 N' (fun z ↦ F (I.restrict z)) ω ∂μ) ≤ 1 := by
      rw [← show ∫ _ : Ω, (1 : ℝ) ∂μ = 1 from by simp]
      refine integral_mono hint_F (integrable_const 1) fun ω ↦ ?_
      have hle1 := sum_range_not_isGreedyAdjacent_le_one 𝒵 (palmTokens Y 𝒵 (N' + 1) ω)
        (pos_palmLen Y 𝒵 N' ω)
        (fun i hi ↦ isGreedyAdjacent_greedyParse 𝒵 _ i hi) j
      dsimp only [palmSum]
      refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) hle1
      by_cases hga : IsGreedyAdjacent 𝒵
          (perWrap (palmTokens Y 𝒵 (N' + 1) ω) (pos_palmLen Y 𝒵 N' ω) k j)
          (perWrap (palmTokens Y 𝒵 (N' + 1) ω) (pos_palmLen Y 𝒵 N' ω) k (j + 1))
      · simp [F, bad, Finset.restrict_def, hga]
      · simp [F, bad, Finset.restrict_def, hga]
    have hden_lb := div_maxTokenLen_le_palmDenom 𝒵 hY N'
    have hmax_pos : (0 : ℝ) < maxTokenLen 𝒵 := by exact_mod_cast one_le_maxTokenLen 𝒵
    have hN_pos : (0 : ℝ) < (N' : ℝ) + 1 := by positivity
    calc (∫ ω, palmSum Y 𝒵 N' (fun z ↦ F (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N'
        ≤ 1 / palmDenom Y μ 𝒵 N' := div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ 1 / (((N' : ℝ) + 1) / (maxTokenLen 𝒵 : ℝ)) :=
          one_div_le_one_div_of_le (div_pos hN_pos hmax_pos) hden_lb
      _ = (maxTokenLen 𝒵 : ℝ) / ((N' : ℝ) + 1) := by rw [one_div_div]
  have ht_zero : Tendsto (fun N' : ℕ ↦ (maxTokenLen 𝒵 : ℝ) / ((N' : ℝ) + 1))
      (palmUltrafilter : Filter ℕ) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mono_left
      (Ultrafilter.of_le atTop)
  have hreal0 : ν.real {z : ℤ → Token 𝒵 | ¬ IsGreedyAdjacent 𝒵 (z j) (z (j + 1))} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto hlim ht_zero (Filter.Eventually.of_forall hbound))
      measureReal_nonneg
  have hmeas0 : ν {z : ℤ → Token 𝒵 | ¬ IsGreedyAdjacent 𝒵 (z j) (z (j + 1))} = 0 := by
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top ν _)
  simpa [ae_iff] using hmeas0

/-- Every length-`w` past window of the stationary tokenized process is a valid greedy-adjacent
token window almost surely. -/
theorem ae_isValidTokenWindow_tokenizedLaw {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (𝒵 : GreedyVocab 𝒴) (i : ℤ) (w : ℕ) :
    ∀ᵐ z ∂(tokenizedLaw Y μ 𝒵),
      IsValidTokenWindow 𝒵 w (pastWindow (fun k z' ↦ z' k) i w z) := by
  filter_upwards [ae_isGreedyAdjacent_tokenizedLaw hY 𝒵] with z hz
  rw [isValidTokenWindow_iff]
  intro j hj
  have hidx : (i - (w : ℤ) + ((⟨j.1 + 1, hj⟩ : Fin w).1 : ℤ)) = (i - (w : ℤ) + j.1) + 1 := by
    push_cast; ring
  have hz1 := hz (i - w + j.1)
  simpa only [pastWindow_apply, hidx] using hz1

/-- Almost surely under `tokenizedLaw Y μ 𝒵`, every length-`w` token window spans at least
`worstCaseSpan 𝒵 w` source symbols. -/
theorem ae_worstCaseSpan_le_sourceSpan_tokenizedLaw {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (𝒵 : GreedyVocab 𝒴) (i : ℤ) (w : ℕ) :
    ∀ᵐ z ∂(tokenizedLaw Y μ 𝒵),
      worstCaseSpan 𝒵 w ≤
        sourceSpan (List.ofFn (pastWindow (fun k z' ↦ z' k) i w z)) := by
  filter_upwards [ae_isValidTokenWindow_tokenizedLaw hY 𝒵 i w] with z hz
  exact worstCaseSpan_le_sourceSpan hz

/-- The length-`(W + 1)` source history ending at the `r`-th symbol inside `z 0`, extracted from
the past token window `z (-W), ..., z (-1)` appended with `(decodeToken (z 0)).take (r + 1)`. -/
def sourceContextAtToken {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (z : ℤ → Token 𝒵) (W : ℕ)
    (r : Fin (decodeToken (z 0)).length) : Fin (W + 1) → 𝒴 :=
  let L := decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 W z)) ++
    (decodeToken (z 0)).take (r.1 + 1)
  fun j ↦ L[L.length - (W + 1) + j.1]'(by
    have h1 : W ≤ (decodeTokens (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 W z))).length := by
      rw [← sourceSpan_def]
      simpa using length_le_sourceSpan (List.ofFn (pastWindow (fun j z' ↦ z' j) 0 W z))
    have h2 : ((decodeToken (z 0)).take (r.1 + 1)).length = r.1 + 1 :=
      List.length_take_of_le r.isLt
    have h3 : W + 1 ≤ L.length := by dsimp [L]; rw [List.length_append, h2]; omega
    omega)

lemma sourceContextAtToken_apply {𝒴 : Type*} {𝒵 : GreedyVocab 𝒴} (z : ℤ → Token 𝒵) (W : ℕ)
    (r : Fin (decodeToken (z 0)).length) (j : Fin (W + 1)) :
    sourceContextAtToken z W r j =
      (decodeTokens (List.ofFn (pastWindow (fun k z' ↦ z' k) 0 W z)) ++
        (decodeToken (z 0)).take (r.1 + 1))[
          (decodeTokens (List.ofFn (pastWindow (fun k z' ↦ z' k) 0 W z)) ++
            (decodeToken (z 0)).take (r.1 + 1)).length - (W + 1) + j.1]'(by
        have h1 : W ≤ (decodeTokens
            (List.ofFn (pastWindow (fun k z' ↦ z' k) 0 W z))).length := by
          rw [← sourceSpan_def]
          simpa using length_le_sourceSpan (List.ofFn (pastWindow (fun k z' ↦ z' k) 0 W z))
        have h2 : ((decodeToken (z 0)).take (r.1 + 1)).length = r.1 + 1 :=
          List.length_take_of_le r.isLt
        rw [List.length_append, h2]; omega) := by rfl

private lemma sourceContextAtToken_perWrap_interior {Ω 𝒴 : Type*} {Y : ℤ → Ω → 𝒴}
    {𝒵 : GreedyVocab 𝒴} {N' : ℕ} (ω : Ω) {W j : ℕ} (hWj : W ≤ j)
    (hjm : j < (palmTokens Y 𝒵 (N' + 1) ω).length)
    (r : Fin (decodeToken (perWrap (palmTokens Y 𝒵 (N' + 1) ω)
      (pos_palmLen Y 𝒵 N' ω) j 0)).length) :
    sourceContextAtToken (perWrap (palmTokens Y 𝒵 (N' + 1) ω) (pos_palmLen Y 𝒵 N' ω) j)
      W r = fun k : Fin (W + 1) ↦
        Y (((tokOffset (palmTokens Y 𝒵 (N' + 1) ω) j + r.1 + 1 : ℕ) : ℤ) +
          ((k.1 : ℤ) - W)) ω := by
  let zs := palmTokens Y 𝒵 (N' + 1) ω
  have hjm' : j < zs.length := hjm
  have hm : 0 < zs.length := pos_palmLen Y 𝒵 N' ω
  let s := palmSeq Y (N' + 1) ω
  have hs_dec : decodeTokens zs = s := decodeTokens_greedyParse 𝒵 s
  have hpw0 : perWrap zs hm j 0 = zs[j]'hjm' := perWrap_zero zs hm j hjm'
  have hr_lt : r.1 < (decodeToken zs[j]).length := hpw0 ▸ r.isLt
  have hwin : List.ofFn (pastWindow (fun t z' ↦ z' t) 0 W (perWrap zs hm j)) =
      (zs.drop (j - W)).take W := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn, pastWindow_apply, zero_sub, List.getElem_take,
      List.getElem_drop]
    exact perWrap_interior zs hm hWj hjm' ⟨i, by simpa using hi1⟩
  let P := decodeTokens (zs.take (j - W))
  let L := decodeTokens (List.ofFn (pastWindow (fun t z' ↦ z' t) 0 W (perWrap zs hm j))) ++
    (decodeToken (perWrap zs hm j 0)).take (r.1 + 1)
  have hL_ge : W + 1 ≤ L.length := by
    have h1 : W ≤ (decodeTokens (List.ofFn (pastWindow (fun t z' ↦ z' t) 0 W
        (perWrap zs hm j)))).length := by
      have hlen := length_le_sourceSpan
        (List.ofFn (pastWindow (fun t z' ↦ z' t) 0 W (perWrap zs hm j)))
      rw [List.length_ofFn, sourceSpan_def] at hlen
      exact hlen
    have h2 : ((decodeToken (perWrap zs hm j 0)).take (r.1 + 1)).length = r.1 + 1 :=
      List.length_take_of_le r.isLt
    dsimp [L]; rw [List.length_append, h2]; omega
  have htake_split : zs.take (j - W) ++ (zs.drop (j - W)).take W = zs.take j := by
    have h := (List.take_append_drop (j - W) (zs.take j)).symm
    rw [List.take_take, List.drop_take] at h
    simpa [min_eq_left hWj, show j - (j - W) = W by omega] using h.symm
  have hdt : (decodeToken (perWrap zs hm j 0)).take (r.1 + 1) =
      (decodeToken zs[j]).take (r.1 + 1) :=
    congrArg (fun t ↦ (decodeToken t).take (r.1 + 1)) hpw0
  have hPL : P ++ L = s.take (tokOffset zs j + (r.1 + 1)) := by
    dsimp [P, L]
    rw [hwin, hdt, ← List.append_assoc, ← decodeTokens_append, htake_split,
      ← decodeTokens_take_tokOffset_add zs hjm' (Nat.succ_le_of_lt hr_lt), hs_dec]
  have htake_len : (s.take (tokOffset zs j + (r.1 + 1))).length = tokOffset zs j + (r.1 + 1) := by
    refine List.length_take_of_le ?_
    have h1 : tokOffset zs j + (r.1 + 1) ≤ tokOffset zs (j + 1) := by
      rw [tokOffset_succ zs hjm']; omega
    have h2 := h1.trans (tokOffset_le_sourceSpan zs (j + 1))
    rwa [sourceSpan_def, hs_dec] at h2
  have h_off : W ≤ tokOffset zs j := hWj.trans (le_tokOffset zs hjm'.le)
  have hPL_len : (P ++ L).length = tokOffset zs j + (r.1 + 1) := by rw [hPL, htake_len]
  have hPL_add : (P ++ L).length = P.length + L.length := List.length_append
  have h_slen : s.length = N' + 1 := by simp [s, palmSeq]
  have h_le : tokOffset zs j + (r.1 + 1) ≤ s.length := by rw [← hPL_len, hPL]; simp
  have htok_eq : tokOffset (palmTokens Y 𝒵 (N' + 1) ω) j = tokOffset zs j := rfl
  ext k
  change L[L.length - (W + 1) + k.1]'_ = _
  have hget_L : L[L.length - (W + 1) + k.1]'(by omega) =
      (P ++ L)[(P ++ L).length - (W + 1) + k.1]'(by omega) := by
    have hgp := List.getElem_append_right (as := P) (bs := L)
      (i := (P ++ L).length - (W + 1) + k.1) (by omega) (h₂ := by omega)
    refine (hgp.trans ?_).symm
    congr 1; omega
  rw [hget_L]
  have hget_take : (P ++ L)[(P ++ L).length - (W + 1) + k.1]'(by omega) =
      s[tokOffset zs j + r.1 - W + k.1]'(by omega) := by
    simp_rw [hPL, htake_len]
    rw [List.getElem_take]
    congr 1; omega
  rw [hget_take]
  simp only [s, palmSeq, List.getElem_ofFn]
  congr 1
  rw [htok_eq]
  omega

private lemma palmExpectation_finBound {Ω 𝒴 : Type*} {Y : ℤ → Ω → 𝒴}
    (𝒵 : GreedyVocab 𝒴) (W : ℕ) (g : (Fin (W + 1) → 𝒴) → ℝ) (M_g : ℝ)
    (hg : ∀ u, |g u| ≤ M_g) (N' : ℕ) (ω : Ω) :
    |palmSum Y 𝒵 N' (fun z ↦ ∑ r : Fin (decodeToken (z 0)).length,
        g (sourceContextAtToken z W r)) ω -
      ∑ p ∈ Finset.range (N' + 1),
        g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) + (p + 1 : ℤ)) ω)| ≤
      2 * (W : ℝ) * (maxTokenLen 𝒵 : ℝ) * M_g := by
  let zs := palmTokens Y 𝒵 (N' + 1) ω
  have hm := pos_palmLen Y 𝒵 N' ω
  have hspan : sourceSpan zs = N' + 1 := by
    rw [sourceSpan_def]
    dsimp only [zs, palmTokens]
    rw [decodeTokens_greedyParse]
    simp [palmSeq]
  have hM0 : 0 ≤ M_g := (abs_nonneg _).trans (hg (fun _ ↦ Y 0 ω))
  have hC_split : (∑ p ∈ Finset.range (N' + 1),
        g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) + (p + 1 : ℤ)) ω)) =
      ∑ j ∈ Finset.range zs.length,
        ∑ r : Fin (decodeToken (perWrap zs hm j 0)).length,
          g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) +
            (((tokOffset zs j + r.1 : ℕ) : ℤ) + 1)) ω) := by
    have h1 : (∑ p ∈ Finset.range (N' + 1),
        g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) + (p + 1 : ℤ)) ω)) =
        ∑ p : Fin (sourceSpan zs),
          g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) + (p.1 + 1 : ℤ)) ω) := by
      rw [← Fin.sum_univ_eq_sum_range (fun p ↦
        g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) + (p + 1 : ℤ)) ω)) (N' + 1)]
      exact Fin.sum_congr' (fun p ↦ g (fun k : Fin (W + 1) ↦
        Y (((k.1 : ℤ) - W) + (p + 1 : ℤ)) ω)) hspan.symm
    have h1' : (∑ j : Fin zs.length, ∑ r : Fin (decodeToken zs[j.1]).length,
          g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) +
            (((tokOffset zs j.1 + r.1 : ℕ) : ℤ) + 1)) ω)) =
        ∑ j : Fin zs.length, ∑ r : Fin (decodeToken (perWrap zs hm j.1 0)).length,
          g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) +
            (((tokOffset zs j.1 + r.1 : ℕ) : ℤ) + 1)) ω) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpw0 : perWrap zs hm j.1 0 = zs[j.1]'j.isLt := perWrap_zero zs hm j.1 j.isLt
      refine Finset.sum_equiv (finCongr (congrArg (fun t ↦ (decodeToken t).length) hpw0.symm))
        (fun _ ↦ by simp) fun r _ ↦ rfl
    rw [h1, ← sum_tokOffset_eq zs (fun p ↦ g (fun k : Fin (W + 1) ↦
      Y (((k.1 : ℤ) - W) + (p + 1 : ℤ)) ω)), h1',
      Fin.sum_univ_eq_sum_range (fun j ↦ ∑ r : Fin (decodeToken (perWrap zs hm j 0)).length,
        g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) +
          (((tokOffset zs j + r.1 : ℕ) : ℤ) + 1)) ω)) zs.length]
  have h_palm : palmSum Y 𝒵 N' (fun z ↦ ∑ r : Fin (decodeToken (z 0)).length,
        g (sourceContextAtToken z W r)) ω =
      ∑ j ∈ Finset.range zs.length,
        ∑ r : Fin (decodeToken (perWrap zs hm j 0)).length,
          g (sourceContextAtToken (perWrap zs hm j) W r) := rfl
  rw [hC_split, h_palm, ← Finset.sum_sub_distrib]
  have hzero : ∀ j ∈ Finset.range zs.length, W ≤ j →
      (∑ r : Fin (decodeToken (perWrap zs hm j 0)).length,
          g (sourceContextAtToken (perWrap zs hm j) W r)) -
        ∑ r : Fin (decodeToken (perWrap zs hm j 0)).length,
          g (fun k : Fin (W + 1) ↦ Y (((k.1 : ℤ) - W) +
            (((tokOffset zs j + r.1 : ℕ) : ℤ) + 1)) ω) = 0 := fun j hj hWj ↦ by
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sourceContextAtToken_perWrap_interior ω hWj (Finset.mem_range.mp hj) r]
    congr 1; ext k; congr 1
    change (((tokOffset zs j + r.1 + 1 : ℕ) : ℤ) + ((k.1 : ℤ) - W)) =
      ((k.1 : ℤ) - W) + (((tokOffset zs j + r.1 : ℕ) : ℤ) + 1)
    omega
  have hbd_tok : ∀ (t : Token 𝒵) (f : Fin (decodeToken t).length → Fin (W + 1) → 𝒴),
      |∑ r : Fin (decodeToken t).length, g (f r)| ≤ (maxTokenLen 𝒵 : ℝ) * M_g := fun t f ↦ by
    have hlen : ((decodeToken t).length : ℝ) ≤ maxTokenLen 𝒵 := by
      exact_mod_cast length_decodeToken_le_maxTokenLen t
    calc |∑ r, g (f r)| ≤ ∑ r, |g (f r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin (decodeToken t).length, M_g := Finset.sum_le_sum fun r _ ↦ hg _
      _ = ((decodeToken t).length : ℝ) * M_g := by simp
      _ ≤ (maxTokenLen 𝒵 : ℝ) * M_g := mul_le_mul_of_nonneg_right hlen hM0
  calc |∑ j ∈ Finset.range zs.length, _|
      = |∑ j ∈ (Finset.range zs.length).filter (fun j ↦ j < W), _| := by
        congr 1; symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
        have hj' : j ∈ Finset.range (palmTokens Y 𝒵 (N' + 1) ω).length := hj
        exact hzero j hj (by
          rw [Finset.mem_filter] at hnot
          exact Nat.le_of_not_lt fun hW ↦ hnot ⟨hj', hW⟩)
    _ ≤ ∑ j ∈ (Finset.range zs.length).filter (fun j ↦ j < W), |_| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ (Finset.range zs.length).filter (fun j ↦ j < W),
          2 * (maxTokenLen 𝒵 : ℝ) * M_g := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc |∑ r, g _ - ∑ r, g _| ≤ |∑ r, g _| + |∑ r, g _| := abs_sub _ _
          _ ≤ (maxTokenLen 𝒵 : ℝ) * M_g + (maxTokenLen 𝒵 : ℝ) * M_g :=
              add_le_add (hbd_tok _ _) (hbd_tok _ _)
          _ = 2 * (maxTokenLen 𝒵 : ℝ) * M_g := by ring
    _ ≤ (W : ℝ) * (2 * (maxTokenLen 𝒵 : ℝ) * M_g) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : ((Finset.range zs.length).filter (fun j ↦ j < W)).card ≤ W :=
          (Finset.card_le_card fun j hj ↦ Finset.mem_range.mpr
            (Finset.mem_filter.mp hj).2).trans_eq (Finset.card_range W)
        exact_mod_cast hcard
    _ = 2 * (W : ℝ) * (maxTokenLen 𝒵 : ℝ) * M_g := by ring

/-- **Palm expectation identity (`palmExpectation_tokenizedLaw`).**
Under the canonical stationary tokenized law `tokenizedLaw Y μ 𝒵`, summing any `(W + 1)`-symbol
observable `g` over the `|Γ_𝒵(Z_0)|` source positions inside `Z_0` and dividing by the expected
token length `𝔼[|Γ_𝒵(Z_0)|]` recovers the stationary source expectation `𝔼[g(Y_{-W}^0)]`. -/
theorem palmExpectation_tokenizedLaw {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) (W : ℕ)
    (g : (Fin (W + 1) → 𝒴) → ℝ) :
    (∫ z, (∑ r : Fin (decodeToken (z 0)).length, g (sourceContextAtToken z W r))
      ∂(tokenizedLaw Y μ 𝒵)) /
      (∫ z, ((decodeToken (z 0)).length : ℝ) ∂(tokenizedLaw Y μ 𝒵)) =
      ∫ ω, g (fun j : Fin (W + 1) ↦ Y ((j.1 : ℤ) - W) ω) ∂μ := by
  classical
  have _ : Finite 𝒴 := finite_of_greedyVocab 𝒵
  have _ : Fintype 𝒴 := Fintype.ofFinite 𝒴
  set ν := tokenizedLaw Y μ 𝒵
  let z₀ : Token 𝒵 := singletonToken 𝒵 (Classical.arbitrary 𝒴)
  let I : Finset ℤ := Finset.Icc (-(W : ℤ)) 0
  let pad : (↥I → Token 𝒵) → ℤ → Token 𝒵 :=
    fun x k ↦ if hk : k ∈ I then x ⟨k, hk⟩ else z₀
  let F_num : (↥I → Token 𝒵) → ℝ := fun x ↦
    ∑ r : Fin (decodeToken (pad x 0)).length, g (sourceContextAtToken (pad x) W r)
  let F_den : (↥I → Token 𝒵) → ℝ := fun x ↦ ((decodeToken (pad x 0)).length : ℝ)
  have hpad_num : ∀ z : ℤ → Token 𝒵,
      F_num (I.restrict z) =
        ∑ r : Fin (decodeToken (z 0)).length, g (sourceContextAtToken z W r) := fun z ↦ by
    have h0 : pad (I.restrict z) 0 = z 0 := by simp [pad, I]
    have hpw : pastWindow (fun j z' ↦ z' j) 0 W (pad (I.restrict z)) =
        pastWindow (fun j z' ↦ z' j) 0 W z := by
      ext j
      have hjI : (-(W : ℤ) + j.1) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [pastWindow_apply, pad, hjI]
    dsimp [F_num]
    refine Finset.sum_equiv (finCongr (congrArg (fun t ↦ (decodeToken t).length) h0))
      (fun _ ↦ by simp) fun r _ ↦ ?_
    congr 1; ext k
    simp [sourceContextAtToken, hpw, h0]
  have hpad_den : ∀ z : ℤ → Token 𝒵,
      F_den (I.restrict z) = ((decodeToken (z 0)).length : ℝ) := fun z ↦ by
    simp [F_den, pad, I]
  have hlim_num := tokenizedLaw_integral_cylinder hY.aemeasurable 𝒵 I F_num
  have hlim_den := tokenizedLaw_integral_cylinder hY.aemeasurable 𝒵 I F_den
  simp_rw [hpad_num] at hlim_num
  simp_rw [hpad_den] at hlim_den
  have hden_pos : 0 < ∫ z, ((decodeToken (z 0)).length : ℝ) ∂ν := by
    have hint : Integrable (fun z : ℤ → Token 𝒵 ↦ ((decodeToken (z 0)).length : ℝ)) ν :=
      Integrable.of_bound
        ((measurable_of_finite_msc (fun t : Token 𝒵 ↦ ((decodeToken t).length : ℝ))).comp
          (measurable_pi_apply 0)).aestronglyMeasurable
        (maxTokenLen 𝒵 : ℝ) (ae_of_all ν fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast length_decodeToken_le_maxTokenLen (z 0))
    refine lt_of_lt_of_le zero_lt_one ?_
    rw [← show ∫ _ : ℤ → Token 𝒵, (1 : ℝ) ∂ν = 1 from by simp]
    exact integral_mono (integrable_const 1) hint fun z ↦ by
      exact_mod_cast one_le_length_decodeToken (z 0)
  have hlim_ratio := hlim_num.div hlim_den hden_pos.ne'
  let M_g : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u : Fin (W + 1) → 𝒴 ↦ |g u|
  have hg_bound : ∀ u, |g u| ≤ M_g := fun u ↦
    Finset.le_sup' (f := fun u : Fin (W + 1) → 𝒴 ↦ |g u|) (Finset.mem_univ u)
  have hg_meas : Measurable g := measurable_of_finite_msc g
  let idx : Fin (W + 1) → ℤ := fun j ↦ (j.1 : ℤ) - W
  let E : ℝ := ∫ ω, g (fun j : Fin (W + 1) ↦ Y (idx j) ω) ∂μ
  have hM0 : 0 ≤ M_g := (abs_nonneg _).trans (hg_bound (fun _ ↦ Classical.arbitrary 𝒴))
  have hint_E_shift : ∀ p : ℕ,
      ∫ ω, g (fun j : Fin (W + 1) ↦ Y (idx j + (p + 1 : ℤ)) ω) ∂μ = E := fun p ↦
    ((hY.identDistrib_fin idx (p + 1)).comp hg_meas).integral_eq.symm
  have hrhs_atTop : Tendsto (fun N' : ℕ ↦
      ((∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_num (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N') /
      ((∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_den (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N'))
      atTop (𝓝 E) := by
    have hratio_eq : ∀ N' : ℕ,
        ((∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_num (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N') /
        ((∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_den (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N') =
        (∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_num (I.restrict z)) ω ∂μ) / ((N' : ℝ) + 1) := by
      intro N'
      have hden_val : (∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_den (I.restrict z)) ω ∂μ) =
          (N' : ℝ) + 1 := by
        have hω : ∀ ω, palmSum Y 𝒵 N' (fun z ↦ F_den (I.restrict z)) ω = (N' : ℝ) + 1 := by
          intro ω
          dsimp only [palmSum, palmLen]
          have hm := pos_palmLen Y 𝒵 N' ω
          have hsum : ∀ j ∈ Finset.range (palmTokens Y 𝒵 (N' + 1) ω).length,
              F_den (I.restrict (perWrap (palmTokens Y 𝒵 (N' + 1) ω) hm j)) =
                if h : j < (palmTokens Y 𝒵 (N' + 1) ω).length then
                  ((decodeToken (palmTokens Y 𝒵 (N' + 1) ω)[j]).length : ℝ) else 0 :=
            fun j hj ↦ by
              have hj' : j < (palmTokens Y 𝒵 (N' + 1) ω).length := Finset.mem_range.mp hj
              rw [hpad_den, perWrap_zero _ hm j hj']
              simp [hj']
          rw [Finset.sum_congr rfl hsum, ← Fin.sum_univ_eq_sum_range]
          have hfin : (∑ j : Fin (palmTokens Y 𝒵 (N' + 1) ω).length,
              if h : (j.1 : ℕ) < (palmTokens Y 𝒵 (N' + 1) ω).length then
                ((decodeToken (palmTokens Y 𝒵 (N' + 1) ω)[j.1]).length : ℝ) else 0) =
              ((∑ j : Fin (palmTokens Y 𝒵 (N' + 1) ω).length,
                (decodeToken (palmTokens Y 𝒵 (N' + 1) ω)[j.1]).length : ℕ) : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
          rw [hfin, ← sourceSpan_eq_sum, sourceSpan_def]
          dsimp only [palmTokens]
          rw [decodeTokens_greedyParse]
          simp [palmSeq]
        simp_rw [hω]; simp
      have hpalm_pos := (lt_of_lt_of_le zero_lt_one (one_le_palmDenom 𝒵 hY.aemeasurable N')).ne'
      rw [hden_val, div_div_div_cancel_right₀ hpalm_pos]
    simp_rw [hratio_eq]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_le : ∀ N' : ℕ,
        ‖(∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_num (I.restrict z)) ω ∂μ) / ((N' : ℝ) + 1) - E‖ ≤
          (2 * (W : ℝ) * (maxTokenLen 𝒵 : ℝ) * M_g) / ((N' : ℝ) + 1) := fun N' ↦ by
      have hN_pos : (0 : ℝ) < (N' : ℝ) + 1 := by positivity
      let A : Ω → ℝ := palmSum Y 𝒵 N' (fun z ↦ F_num (I.restrict z))
      let C : Ω → ℝ := fun ω ↦ ∑ p ∈ Finset.range (N' + 1),
        g (fun k : Fin (W + 1) ↦ Y (idx k + (p + 1 : ℤ)) ω)
      have hC_int : ∀ p : ℕ, Integrable (fun ω ↦
          g (fun k : Fin (W + 1) ↦ Y (idx k + (p + 1 : ℤ)) ω)) μ := fun p ↦
        Integrable.of_bound
          ((hg_meas.comp_aemeasurable
            (AEMeasurable.of_eval fun k ↦ hY.aemeasurable _)).aestronglyMeasurable)
          M_g (ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bound _)
      have hA_int : Integrable A μ :=
        integrable_palmSum 𝒵 hY.aemeasurable N' _ ((maxTokenLen 𝒵 : ℝ) * M_g)
          (mul_nonneg (Nat.cast_nonneg _) hM0) fun z ↦ by
            rw [hpad_num]
            have hlen : ((decodeToken (z 0)).length : ℝ) ≤ maxTokenLen 𝒵 := by
              exact_mod_cast length_decodeToken_le_maxTokenLen _
            calc |∑ r, g _| ≤ ∑ r : Fin (decodeToken (z 0)).length, |g _| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r : Fin (decodeToken (z 0)).length, M_g :=
                  Finset.sum_le_sum fun r _ ↦ hg_bound _
              _ = ((decodeToken (z 0)).length : ℝ) * M_g := by simp
              _ ≤ (maxTokenLen 𝒵 : ℝ) * M_g := mul_le_mul_of_nonneg_right hlen hM0
      have hC_eq : ∫ ω, C ω ∂μ = ((N' : ℝ) + 1) * E := by
        dsimp only [C]
        rw [integral_finset_sum_real _ fun p _ ↦ hC_int p]
        simp_rw [hint_E_shift]; simp
      have hpt : ∀ ω, |A ω - C ω| ≤ 2 * (W : ℝ) * (maxTokenLen 𝒵 : ℝ) * M_g := fun ω ↦ by
        have hb := palmExpectation_finBound (Y := Y) 𝒵 W g M_g hg_bound N' ω
        have hA_eq : A ω = palmSum Y 𝒵 N' (fun z ↦
            ∑ r : Fin (decodeToken (z 0)).length, g (sourceContextAtToken z W r)) ω := by
          dsimp only [A]
          simp_rw [hpad_num]
        dsimp only [C, idx]
        rw [hA_eq]
        exact hb
      have hE_eq : (∫ ω, A ω ∂μ) / ((N' : ℝ) + 1) - E =
          (∫ ω, (A ω - C ω) ∂μ) / ((N' : ℝ) + 1) := by
        rw [integral_sub hA_int (integrable_finset_sum_real _ fun p _ ↦ hC_int p),
          hC_eq, sub_div, mul_div_cancel_left₀ _ hN_pos.ne']
      rw [hE_eq, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      calc |∫ ω, (A ω - C ω) ∂μ| ≤ ∫ ω, |A ω - C ω| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, (2 * (W : ℝ) * (maxTokenLen 𝒵 : ℝ) * M_g) ∂μ :=
            integral_mono (hA_int.sub (integrable_finset_sum_real _ fun p _ ↦ hC_int p)).abs
              (integrable_const _) hpt
        _ = 2 * (W : ℝ) * (maxTokenLen 𝒵 : ℝ) * M_g := by simp
    have ht_zero : Tendsto (fun N' : ℕ ↦
        (2 * (W : ℝ) * (maxTokenLen 𝒵 : ℝ) * M_g) / ((N' : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_zero
      (fun _ ↦ norm_nonneg _) hdiff_le
  have hlim_ratio' : Tendsto (fun N' : ℕ ↦
      ((∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_num (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N') /
      ((∫ ω, palmSum Y 𝒵 N' (fun z ↦ F_den (I.restrict z)) ω ∂μ) / palmDenom Y μ 𝒵 N'))
      (palmUltrafilter : Filter ℕ)
      (𝓝 ((∫ z, (∑ r : Fin (decodeToken (z 0)).length, g (sourceContextAtToken z W r)) ∂ν) /
        (∫ z, ((decodeToken (z 0)).length : ℝ) ∂ν))) := by
    simp_rw [hpad_num, hpad_den]
    exact hlim_ratio
  exact tendsto_nhds_unique hlim_ratio' (hrhs_atTop.mono_left (Ultrafilter.of_le atTop))

end StationaryAndPalm

/-! ### 3. Tokenized Population Loss, Expected Token Length, and Compression Rate -/

section TokenizedLoss

/-- Expected source length `α_𝒵 := 𝔼[|Γ_𝒵(Z_0)|]` of an emitted token under `tokenizedLaw`. -/
def expectedTokenLen {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) : ℝ :=
  ∫ z, ((decodeToken (z 0)).length : ℝ) ∂(tokenizedLaw Y μ 𝒵)

/-- Definitional unfolding of `expectedTokenLen`. -/
lemma expectedTokenLen_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    expectedTokenLen Y μ 𝒵 =
      ∫ z, ((decodeToken (z 0)).length : ℝ) ∂(tokenizedLaw Y μ 𝒵) := by rfl

private lemma integrable_len_decodeToken {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    Integrable (fun z : ℤ → Token 𝒵 ↦ ((decodeToken (z 0)).length : ℝ))
      (tokenizedLaw Y μ 𝒵) := by
  have hm : Measurable (fun z : ℤ → Token 𝒵 ↦ ((decodeToken (z 0)).length : ℝ)) :=
    (measurable_of_finite_msc (fun t : Token 𝒵 ↦ ((decodeToken t).length : ℝ))).comp
      (measurable_pi_apply 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (maxTokenLen 𝒵 : ℝ) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast length_decodeToken_le_maxTokenLen (z 0)

/-- Lower bound `1 ≤ α_𝒵` on the expected token length. -/
theorem one_le_expectedTokenLen {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    1 ≤ expectedTokenLen Y μ 𝒵 := by
  have h1 : (1 : ℝ) = ∫ _ : ℤ → Token 𝒵, (1 : ℝ) ∂(tokenizedLaw Y μ 𝒵) := by simp
  rw [expectedTokenLen_def, h1]
  refine integral_mono (integrable_const 1) (integrable_len_decodeToken Y μ 𝒵) fun z ↦ ?_
  exact_mod_cast one_le_length_decodeToken (z 0)

/-- Upper bound `α_𝒵 ≤ maxTokenLen 𝒵` on the expected token length. -/
theorem expectedTokenLen_le_maxTokenLen {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    expectedTokenLen Y μ 𝒵 ≤ maxTokenLen 𝒵 := by
  have hmax : (maxTokenLen 𝒵 : ℝ) =
      ∫ _ : ℤ → Token 𝒵, (maxTokenLen 𝒵 : ℝ) ∂(tokenizedLaw Y μ 𝒵) := by simp
  rw [expectedTokenLen_def, hmax]
  refine integral_mono (integrable_len_decodeToken Y μ 𝒵) (integrable_const _) fun z ↦ ?_
  exact_mod_cast length_decodeToken_le_maxTokenLen (z 0)

lemma expectedTokenLen_pos {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    0 < expectedTokenLen Y μ 𝒵 :=
  lt_of_lt_of_le zero_lt_one (one_le_expectedTokenLen Y μ 𝒵)

/-- Palm expectation identity written in terms of `expectedTokenLen Y μ 𝒵`. -/
theorem palmExpectation_tokenizedLaw_eq {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedStationary Y μ) (𝒵 : GreedyVocab 𝒴) (W : ℕ)
    (g : (Fin (W + 1) → 𝒴) → ℝ) :
    (∫ z, (∑ r : Fin (decodeToken (z 0)).length, g (sourceContextAtToken z W r))
      ∂(tokenizedLaw Y μ 𝒵)) / expectedTokenLen Y μ 𝒵 =
      ∫ ω, g (fun j : Fin (W + 1) ↦ Y ((j.1 : ℤ) - W) ω) ∂μ :=
  palmExpectation_tokenizedLaw hY 𝒵 W g

/-- Extended tokenized population log-loss `L_Z^tok(q̃) ∈ [0, ∞]` in bits per source symbol. -/
def tokPopulationLossENNReal {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ)
    (q : ContextPredictor w (Token 𝒵)) : ℝ≥0∞ :=
  sourceLossENNReal (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) (tokenizedLaw Y μ 𝒵) w q /
    ENNReal.ofReal (expectedTokenLen Y μ 𝒵)

lemma tokPopulationLossENNReal_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ)
    (q : ContextPredictor w (Token 𝒵)) :
    tokPopulationLossENNReal Y μ 𝒵 w q =
      sourceLossENNReal (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) (tokenizedLaw Y μ 𝒵) w q /
        ENNReal.ofReal (expectedTokenLen Y μ 𝒵) := by rfl

/-- Real-valued tokenized population log-loss `L_Z^tok(q̃)` in bits per source symbol. -/
def tokPopulationLossReal {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ)
    (q : ContextPredictor w (Token 𝒵)) : ℝ :=
  (tokPopulationLossENNReal Y μ 𝒵 w q).toReal

lemma tokPopulationLossReal_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ)
    (q : ContextPredictor w (Token 𝒵)) :
    tokPopulationLossReal Y μ 𝒵 w q =
      (tokPopulationLossENNReal Y μ 𝒵 w q).toReal := by rfl

lemma tokPopulationLossReal_eq_div {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ)
    (q : ContextPredictor w (Token 𝒵)) :
    tokPopulationLossReal Y μ 𝒵 w q =
      sourceLossReal (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) (tokenizedLaw Y μ 𝒵) w q /
        expectedTokenLen Y μ 𝒵 := by
  rw [tokPopulationLossReal_def, tokPopulationLossENNReal_def, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (expectedTokenLen_pos Y μ 𝒵).le, sourceLossReal_def]

lemma tokPopulationLossENNReal_ne_top_of_pos {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ)
    {q : ContextPredictor w (Token 𝒵)} (hq : ∀ c z, q c z ≠ 0) :
    tokPopulationLossENNReal Y μ 𝒵 w q ≠ ∞ := by
  have hsrc := sourceLossENNReal_ne_top_of_pos
    (Y := fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) (μ := tokenizedLaw Y μ 𝒵) w hq
  have hpos : ENNReal.ofReal (expectedTokenLen Y μ 𝒵) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (expectedTokenLen_pos Y μ 𝒵)).ne'
  exact ENNReal.div_ne_top hsrc hpos

/-- Optimal `w`-context tokenized log-loss `ℒ_Z^tok(w) := inf_{q̃ ∈ 𝒬_w^𝒵} L_Z^tok(q̃)` in bits
per source symbol. -/
def optimalTokLoss {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ) : ℝ :=
  (⨅ q : ContextPredictor w (Token 𝒵), tokPopulationLossENNReal Y μ 𝒵 w q).toReal

lemma optimalTokLoss_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ) :
    optimalTokLoss Y μ 𝒵 w =
      (⨅ q : ContextPredictor w (Token 𝒵), tokPopulationLossENNReal Y μ 𝒵 w q).toReal := by
  rfl

/-- Characterization of `optimalTokLoss` via `optimalSourceLoss` on the tokenized coordinate
process divided by `expectedTokenLen`. -/
theorem optimalTokLoss_eq_optimalSourceLoss_div {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ) :
    optimalTokLoss Y μ 𝒵 w =
      optimalSourceLoss (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j) (tokenizedLaw Y μ 𝒵) w /
        expectedTokenLen Y μ 𝒵 := by
  set c : ℝ≥0∞ := ENNReal.ofReal (expectedTokenLen Y μ 𝒵)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (expectedTokenLen_pos Y μ 𝒵)).ne'
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hinf : (⨅ q : ContextPredictor w (Token 𝒵), tokPopulationLossENNReal Y μ 𝒵 w q) =
      (⨅ q : ContextPredictor w (Token 𝒵),
        sourceLossENNReal (fun (j : ℤ) (z : ℤ → Token 𝒵) ↦ z j)
          (tokenizedLaw Y μ 𝒵) w q) / c := by
    refine le_antisymm ?_ ?_
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop)]
      refine le_iInf fun q ↦ ?_
      rw [← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop)]
      exact iInf_le _ q
    · refine le_iInf fun q ↦ ?_
      rw [tokPopulationLossENNReal_def]
      exact ENNReal.div_le_div_right (iInf_le _ q) c
  rw [optimalTokLoss_def, hinf, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (expectedTokenLen_pos Y μ 𝒵).le, optimalSourceLoss_def]

theorem optimalTokLoss_le_tokPopulationLossReal {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ)
    {q : ContextPredictor w (Token 𝒵)}
    (hq : tokPopulationLossENNReal Y μ 𝒵 w q ≠ ∞) :
    optimalTokLoss Y μ 𝒵 w ≤ tokPopulationLossReal Y μ 𝒵 w q :=
  ENNReal.toReal_mono hq (iInf_le _ q)

theorem exists_optimal_tokPredictor {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (w : ℕ) :
    ∃ q : ContextPredictor w (Token 𝒵),
      tokPopulationLossENNReal Y μ 𝒵 w q = ENNReal.ofReal (optimalTokLoss Y μ 𝒵 w) := by
  have hmeas : ∀ i : ℤ, AEMeasurable (fun z : ℤ → Token 𝒵 ↦ z i) (tokenizedLaw Y μ 𝒵) :=
    fun i ↦ (measurable_pi_apply i).aemeasurable
  obtain ⟨q, hq⟩ := exists_optimal_sourcePredictor hmeas w
  refine ⟨q, ?_⟩
  rw [tokPopulationLossENNReal_def, hq, optimalTokLoss_eq_optimalSourceLoss_div,
    ENNReal.ofReal_div_of_pos (expectedTokenLen_pos Y μ 𝒵)]

/-- Tokenizer uniform-code compression rate `R_𝒵 := log₂ |𝒵| / (α_𝒵 * log₂ |𝒴|)` in units of
source-symbol bits. -/
def compressionRate {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴] [Fintype 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) : ℝ :=
  Real.logb 2 (Fintype.card (Token 𝒵)) /
    (expectedTokenLen Y μ 𝒵 * Real.logb 2 (Fintype.card 𝒴))

lemma compressionRate_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴] [Fintype 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    compressionRate Y μ 𝒵 = Real.logb 2 (Fintype.card (Token 𝒵)) /
      (expectedTokenLen Y μ 𝒵 * Real.logb 2 (Fintype.card 𝒴)) := by rfl

lemma compressionRate_nonneg {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴] [Fintype 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) :
    0 ≤ compressionRate Y μ 𝒵 := by
  have hcard_pos : (1 : ℝ) ≤ Fintype.card (Token 𝒵) := by
    exact_mod_cast Fintype.card_pos (α := Token 𝒵)
  have hY_pos : (1 : ℝ) ≤ Fintype.card 𝒴 := by exact_mod_cast Fintype.card_pos (α := 𝒴)
  have h1 : 0 ≤ Real.logb 2 (Fintype.card (Token 𝒵)) := Real.logb_nonneg (by norm_num) hcard_pos
  have h2 : 0 ≤ Real.logb 2 (Fintype.card 𝒴) := Real.logb_nonneg (by norm_num) hY_pos
  exact div_nonneg h1 (mul_nonneg (expectedTokenLen_pos Y μ 𝒵).le h2)

lemma compressionRate_mul_logb {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Nonempty 𝒴] [Fintype 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (𝒵 : GreedyVocab 𝒴) (hcard : 2 ≤ Fintype.card 𝒴) :
    compressionRate Y μ 𝒵 * Real.logb 2 (Fintype.card 𝒴) =
      Real.logb 2 (Fintype.card (Token 𝒵)) / expectedTokenLen Y μ 𝒵 := by
  have hlog_pos : 0 < Real.logb 2 (Fintype.card 𝒴) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card 𝒴))
  rw [compressionRate_def, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hlog_pos.ne']

end TokenizedLoss

end Papers.arxiv_2605_13485
