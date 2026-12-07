module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09291.WeightedPValues

/-!
# Finite-Sample Super-Uniformity (Lemma 2.2) and Selective FDR Helpers

Companion module to `Papers.arxiv_2307_09291.WeightedPValues` establishing:

1. **Finite-bag uniformity and super-uniformity (Lemma 2.2, Appendix B.1)**:
   Swap-representation lemmas (`oracleTieInclusiveConformalPVal_swap_eq`,
   `oracleRandWeightedConformalPVal_swap_eq`), deterministic finite-bag super-uniformity
   (`sum_weight_oracleTieInclusiveConformalPVal_le`), exact finite-bag uniformity for randomized
   oracle p-values integrated over `u ∈ [0, 1]`
   (`sum_weight_integral_oracleRandWeightedConformalPVal_eq`), exact marginal uniformity
   `measureReal_oracleRandWeightedConformalPVal_eq` and oracle tie-inclusive super-uniformity
   `measureReal_oracleTieInclusiveConformalPVal_le`, and the unconditional marginal
   super-uniformity bounds `ℙ(p_j ≤ t ∧ Y_test ≤ c_test) ≤ t` for arbitrary random thresholds
   (`measureReal_randWeightedConformalPVal_le_of_map`,
   `measureReal_randWeightedConformalPVal_randomThreshold_le`,
   `measureReal_tieInclusiveConformalPVal_le_of_map`,
   `measureReal_tieInclusiveConformalPVal_randomThreshold_le`, and deterministic-threshold
   corollaries `measureReal_randWeightedConformalPVal_le`,
   `measureReal_tieInclusiveConformalPVal_le`).
2. **Selective FDR and Appendix A.3 Theorem A.2 threshold helpers**:
   Selective false discovery proportion and rate (`selectiveFDP`, `selectiveFDR`,
   `weightedSelectiveFDP`), and antitone threshold integral inequalities
   (`setIntegral_antitone_threshold_inv_le`, `sum_integral_unweightedPVal_inv_antitone_le`).

## Main declarations

- `Papers.arxiv_2307_09291.oracleTieInclusiveConformalPVal_swap_eq`
- `Papers.arxiv_2307_09291.oracleRandWeightedConformalPVal_swap_eq`
- `Papers.arxiv_2307_09291.sum_weight_oracleTieInclusiveConformalPVal_le`
- `Papers.arxiv_2307_09291.sum_weight_integral_oracleRandWeightedConformalPVal_eq`
- `Papers.arxiv_2307_09291.measureReal_oracleRandWeightedConformalPVal_eq`
- `Papers.arxiv_2307_09291.measureReal_oracleTieInclusiveConformalPVal_le`
- `Papers.arxiv_2307_09291.measureReal_randWeightedConformalPVal_le_of_map`
- `Papers.arxiv_2307_09291.measureReal_randWeightedConformalPVal_randomThreshold_le`
- `Papers.arxiv_2307_09291.measureReal_tieInclusiveConformalPVal_le_of_map`
- `Papers.arxiv_2307_09291.measureReal_tieInclusiveConformalPVal_randomThreshold_le`
- `Papers.arxiv_2307_09291.measureReal_randWeightedConformalPVal_le`
- `Papers.arxiv_2307_09291.measureReal_tieInclusiveConformalPVal_le`
- `Papers.arxiv_2307_09291.selectiveFDP`, `Papers.arxiv_2307_09291.selectiveFDR`,
  `Papers.arxiv_2307_09291.weightedSelectiveFDP`
- `Papers.arxiv_2307_09291.setIntegral_antitone_threshold_inv_le`
- `Papers.arxiv_2307_09291.sum_integral_unweightedPVal_inv_antitone_le`

## Source correspondence

- Section 1, `\eqref{eq:fdr}` (`sec1_intro.tex:128`): `selectiveFDP`, `selectiveFDR`.
- Section 1, `\eqref{eq:general_pvalue}` (`sec1_intro.tex:160`) and Section 2.1, Lemma 2.2
  `\label{lem:general_pval}` (`sec2_pval.tex:51`, Appendix B.1 `\label{app:lem_general_pval}`
  `appendix.tex:160-197`): `sum_weight_oracleTieInclusiveConformalPVal_le`,
  `sum_weight_integral_oracleRandWeightedConformalPVal_eq`,
  `measureReal_oracleRandWeightedConformalPVal_eq`,
  `measureReal_oracleTieInclusiveConformalPVal_le`,
  `measureReal_randWeightedConformalPVal_le_of_map`,
  `measureReal_randWeightedConformalPVal_randomThreshold_le`,
  `measureReal_tieInclusiveConformalPVal_le_of_map`,
  `measureReal_tieInclusiveConformalPVal_randomThreshold_le`,
  `measureReal_randWeightedConformalPVal_le`, `measureReal_tieInclusiveConformalPVal_le`.
- Appendix A.3, Theorem A.2 `\label{thm:bh_weighted_fdr}` (`appendix.tex:78-92`, Appendix B.2
  `\label{app:thm_bh_wfdr}` `appendix.tex:199-347`): `weightedSelectiveFDP`,
  `setIntegral_antitone_threshold_inv_le`, `sum_integral_unweightedPVal_inv_antitone_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Finite-bag uniformity and super-uniformity (Lemma 2.2) -/

section Lemma22

variable {𝒳 𝒴 : Type*} {n : ℕ}

/-- Full-bag representation of `oracleTieInclusiveConformalPVal` after swapping index
`k : Fin (n + 1)` with `Fin.last n`. -/
theorem oracleTieInclusiveConformalPVal_swap_eq (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1)) :
    oracleTieInclusiveConformalPVal w V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) =
      (∑ i : Fin (n + 1), if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w (z i).1 else 0) /
        (∑ i : Fin (n + 1), w (z i).1) := by
  set z' := z ∘ Equiv.swap k (Fin.last n)
  have hz'_last : z' (Fin.last n) = z k := by simp [z']
  rw [oracleTieInclusiveConformalPVal_def, tieInclusiveConformalPVal_def,
    tieInclusivePValFromScores_def]
  have hden : (∑ i : Fin n, w (z' (Fin.castSucc i)).1) + w (z' (Fin.last n)).1 =
      ∑ i : Fin (n + 1), w (z i).1 := by
    rw [← Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ w (z' i).1)]
    exact Equiv.sum_comp (Equiv.swap k (Fin.last n)) (fun i ↦ w (z i).1)
  have hnum :
      (∑ i : Fin n, if V (z' (Fin.castSucc i)).1 (z' (Fin.castSucc i)).2 ≤
          V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' (Fin.castSucc i)).1 else 0) +
        w (z' (Fin.last n)).1 =
      ∑ i : Fin (n + 1), if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w (z i).1 else 0 := by
    have h_last_ite :
        w (z' (Fin.last n)).1 =
          if V (z' (Fin.last n)).1 (z' (Fin.last n)).2 ≤
            V (z' (Fin.last n)).1 (z' (Fin.last n)).2
          then w (z' (Fin.last n)).1 else 0 := by simp
    rw [h_last_ite, ← Fin.sum_univ_castSucc
      (fun i : Fin (n + 1) ↦ if V (z' i).1 (z' i).2 ≤
        V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' i).1 else 0)]
    simp only [hz'_last]
    exact Equiv.sum_comp (Equiv.swap k (Fin.last n))
      (fun i ↦ if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w (z i).1 else 0)
  rw [hnum, hden]

/-- Full-bag representation of `oracleRandWeightedConformalPVal` after swapping index
`k : Fin (n + 1)` with `Fin.last n`. -/
theorem oracleRandWeightedConformalPVal_swap_eq (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1)) (u : ℝ) :
    oracleRandWeightedConformalPVal w V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) u =
      ((∑ i : Fin (n + 1), if V (z i).1 (z i).2 < V (z k).1 (z k).2 then w (z i).1 else 0) +
        (∑ i : Fin (n + 1), if V (z i).1 (z i).2 = V (z k).1 (z k).2 then w (z i).1 else 0) * u) /
        (∑ i : Fin (n + 1), w (z i).1) := by
  set z' := z ∘ Equiv.swap k (Fin.last n)
  have hz'_last : z' (Fin.last n) = z k := by simp [z']
  rw [oracleRandWeightedConformalPVal_def, randWeightedConformalPVal_def,
    randWeightedPValFromScores_def]
  have hden : (∑ i : Fin n, w (z' (Fin.castSucc i)).1) + w (z' (Fin.last n)).1 =
      ∑ i : Fin (n + 1), w (z i).1 := by
    rw [← Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ w (z' i).1)]
    exact Equiv.sum_comp (Equiv.swap k (Fin.last n)) (fun i ↦ w (z i).1)
  have hlt :
      (∑ i : Fin n, if V (z' (Fin.castSucc i)).1 (z' (Fin.castSucc i)).2 <
          V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' (Fin.castSucc i)).1 else 0) =
      ∑ i : Fin (n + 1), if V (z i).1 (z i).2 < V (z k).1 (z k).2 then w (z i).1 else 0 := by
    calc
      (∑ i : Fin n, if V (z' (Fin.castSucc i)).1 (z' (Fin.castSucc i)).2 <
          V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' (Fin.castSucc i)).1 else 0)
        = (∑ i : Fin n, if V (z' (Fin.castSucc i)).1 (z' (Fin.castSucc i)).2 <
            V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' (Fin.castSucc i)).1 else 0) +
            (if V (z' (Fin.last n)).1 (z' (Fin.last n)).2 <
              V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' (Fin.last n)).1 else 0) := by
          simp
      _ = ∑ i : Fin (n + 1), if V (z' i).1 (z' i).2 <
            V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' i).1 else 0 := by
          rw [Fin.sum_univ_castSucc]
      _ = ∑ i : Fin (n + 1), if V (z i).1 (z i).2 < V (z k).1 (z k).2 then w (z i).1 else 0 := by
          simp only [hz'_last]
          exact Equiv.sum_comp (Equiv.swap k (Fin.last n))
            (fun i ↦ if V (z i).1 (z i).2 < V (z k).1 (z k).2 then w (z i).1 else 0)
  have heq :
      w (z' (Fin.last n)).1 +
        (∑ i : Fin n, if V (z' (Fin.castSucc i)).1 (z' (Fin.castSucc i)).2 =
            V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' (Fin.castSucc i)).1 else 0) =
      ∑ i : Fin (n + 1), if V (z i).1 (z i).2 = V (z k).1 (z k).2 then w (z i).1 else 0 := by
    rw [add_comm]
    have h_last : w (z' (Fin.last n)).1 =
        if V (z' (Fin.last n)).1 (z' (Fin.last n)).2 =
          V (z' (Fin.last n)).1 (z' (Fin.last n)).2
        then w (z' (Fin.last n)).1 else 0 := by simp
    rw [h_last, ← Fin.sum_univ_castSucc
      (fun i : Fin (n + 1) ↦ if V (z' i).1 (z' i).2 =
        V (z' (Fin.last n)).1 (z' (Fin.last n)).2 then w (z' i).1 else 0)]
    simp only [hz'_last]
    exact Equiv.sum_comp (Equiv.swap k (Fin.last n))
      (fun i ↦ if V (z i).1 (z i).2 = V (z k).1 (z k).2 then w (z i).1 else 0)
  rw [hlt, heq, hden]

/-- Deterministic finite-bag super-uniformity for the tie-inclusive oracle weighted conformal
p-value. -/
theorem sum_weight_oracleTieInclusiveConformalPVal_le
    {w : 𝒳 → ℝ} (V : 𝒳 → 𝒴 → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (hw : ∀ k, 0 < w (z k).1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k : Fin (n + 1),
      (w (z k).1 / ∑ i : Fin (n + 1), w (z i).1) *
        (if oracleTieInclusiveConformalPVal w V
          (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
          ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ t then (1 : ℝ) else 0) ≤ t := by
  classical
  simp_rw [oracleTieInclusiveConformalPVal_swap_eq]
  set W := ∑ i : Fin (n + 1), w (z i).1
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  set S := Finset.univ.filter fun k : Fin (n + 1) ↦
    (∑ i : Fin (n + 1), if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w (z i).1 else 0) / W ≤ t
  have h_sum_eq :
      (∑ k : Fin (n + 1),
        (w (z k).1 / W) *
          (if (∑ i : Fin (n + 1),
            if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w (z i).1 else 0) / W ≤ t
          then (1 : ℝ) else 0)) =
      (∑ k ∈ S, w (z k).1) / W := by
    have h_rewrite (k : Fin (n + 1)) :
        (w (z k).1 / W) *
          (if (∑ i : Fin (n + 1),
            if V (z i).1 (z i).2 ≤ V (z k).1 (z k).2 then w (z i).1 else 0) / W ≤ t
          then (1 : ℝ) else 0) =
        (if k ∈ S then w (z k).1 else 0) / W := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> ring
    simp_rw [h_rewrite, ← Finset.sum_div, Finset.sum_ite_mem, Finset.univ_inter]
  rw [h_sum_eq]
  by_cases hS : S.Nonempty
  · obtain ⟨k_max, hk_mem, hk_max⟩ := S.exists_max_image (fun k ↦ V (z k).1 (z k).2) hS
    have hk_le :
        (∑ i : Fin (n + 1),
          if V (z i).1 (z i).2 ≤ V (z k_max).1 (z k_max).2 then w (z i).1 else 0) / W ≤ t :=
      (Finset.mem_filter.mp hk_mem).2
    have h_sub :
        ∑ k ∈ S, w (z k).1 ≤
          ∑ i : Fin (n + 1),
            if V (z i).1 (z i).2 ≤ V (z k_max).1 (z k_max).2 then w (z i).1 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun i _ _ ↦ (hw i).le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_max k hk⟩
    exact (div_le_div_of_nonneg_right h_sub hW_pos.le).trans hk_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS, ht]

theorem setIntegral_Icc_zero_one_ite_le (c : ℝ) :
    ∫ u in Set.Icc (0 : ℝ) 1, (if u ≤ c then (1 : ℝ) else 0) = max 0 (min 1 c) := by
  have h_ind : (fun u : ℝ ↦ if u ≤ c then (1 : ℝ) else 0) =
      (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u; simp [Set.indicator]
  rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Iic, setIntegral_const,
    smul_eq_mul, mul_one]
  have h_inter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic c = Set.Icc (0 : ℝ) (min 1 c) := by
    ext u; simp [Set.mem_Icc, Set.mem_Iic, le_min_iff, and_assoc]
  rw [h_inter, Real.volume_real_Icc, sub_zero, max_comm]

private theorem mul_setIntegral_Icc_zero_one_affine_le (a : ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    b * (∫ u in Set.Icc (0 : ℝ) 1, (if a + b * u ≤ t then (1 : ℝ) else 0)) =
      max 0 (min b (t - a)) := by
  have h_iff (u : ℝ) : a + b * u ≤ t ↔ u ≤ (t - a) / b := by
    rw [le_div_iff₀ hb, mul_comm u b]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [h_iff, setIntegral_Icc_zero_one_ite_le]
  rw [mul_max_of_nonneg _ _ hb.le, mul_zero, mul_min_of_nonneg _ _ hb.le, mul_one,
    mul_div_cancel₀ _ hb.ne']

private theorem sum_finset_max_min_sub_eq :
    ∀ (n : ℕ) (S : Finset ℝ), #S = n →
      ∀ (B : ℝ → ℝ), (∀ x ∈ S, 0 ≤ B x) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ∑ y ∈ S, B y →
      ∑ x ∈ S, max 0 (min (B x) (t - ∑ y ∈ S with y < x, B y)) = t
  | 0, S, hS, B, _, t, ht₀, ht₁ => by
    rw [Finset.card_eq_zero] at hS; subst hS
    simp only [Finset.sum_empty] at ht₁ ⊢
    linarith
  | n + 1, S, hS, B, hB, t, ht₀, ht₁ => by
    classical
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne
    have hm_mem : m ∈ S := S.max'_mem hne
    set S' := S.erase m
    have hcard_S' : #S' = n := by rw [Finset.card_erase_of_mem hm_mem, hS]; simp
    have hA_eq (x : ℝ) (hx : x ∈ S') :
        (∑ y ∈ S with y < x, B y) = ∑ y ∈ S' with y < x, B y := by
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext y
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hyS, hyx⟩ ↦ ⟨⟨ne_of_lt (lt_of_lt_of_le hyx (S.le_max' x
        (Finset.mem_of_mem_erase hx))), hyS⟩, hyx⟩, fun ⟨⟨_, hyS⟩, hyx⟩ ↦ ⟨hyS, hyx⟩⟩
    have hA_m : (∑ y ∈ S with y < m, B y) = ∑ y ∈ S', B y := by
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext y
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hyS, hym⟩ ↦ ⟨hym.ne, hyS⟩,
        fun ⟨hyne, hyS⟩ ↦ ⟨hyS, lt_of_le_of_ne (S.le_max' y hyS) hyne⟩⟩
    have h_total : ∑ y ∈ S, B y = (∑ y ∈ S', B y) + B m := by
      rw [← Finset.insert_erase hm_mem, Finset.sum_insert (Finset.notMem_erase m S), add_comm]
    rw [← Finset.insert_erase hm_mem, Finset.sum_insert (Finset.notMem_erase m S)]
    have h_first :
        (∑ y ∈ insert m S' with y < m, B y) = ∑ y ∈ S', B y := by
      rw [Finset.insert_erase hm_mem]; exact hA_m
    have h_rest :
        (∑ x ∈ S', max 0 (min (B x) (t - ∑ y ∈ insert m S' with y < x, B y))) =
        ∑ x ∈ S', max 0 (min (B x) (t - ∑ y ∈ S' with y < x, B y)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.insert_erase hm_mem, hA_eq x hx]
    rw [h_first, h_rest]
    rcases le_or_gt t (∑ y ∈ S', B y) with htle | htgt
    · have hm_zero : max 0 (min (B m) (t - ∑ y ∈ S', B y)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr htle))
      rw [hm_zero, zero_add]
      exact sum_finset_max_min_sub_eq n S' hcard_S' B
        (fun x hx ↦ hB x (Finset.mem_of_mem_erase hx)) ht₀ htle
    · have hm_val : max 0 (min (B m) (t - ∑ y ∈ S', B y)) = t - ∑ y ∈ S', B y := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hS'_val :
          ∑ x ∈ S', max 0 (min (B x) (t - ∑ y ∈ S' with y < x, B y)) = ∑ x ∈ S', B x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hBx : 0 ≤ B x := hB x (Finset.mem_of_mem_erase hx)
        have h_sub_le : (∑ y ∈ S' with y < x, B y) + B x ≤ ∑ y ∈ S', B y := by
          have h_not_mem : x ∉ S'.filter (· < x) := by simp
          have h_sub := Finset.sum_le_sum_of_subset_of_nonneg
            (s := insert x (S'.filter (· < x))) (t := S') (fun y hy ↦ by
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hx
              · exact (Finset.mem_filter.mp hy').1)
            (fun y hy _ ↦ hB y (Finset.mem_of_mem_erase hy))
          rw [Finset.sum_insert h_not_mem] at h_sub
          linarith
        rw [min_eq_left (by linarith), max_eq_right hBx]
      rw [hm_val, hS'_val, sub_add_cancel]

/-- Exact finite-bag uniformity for the randomized oracle weighted conformal p-value
(Appendix B.1, `appendix.tex:194`). -/
theorem sum_weight_integral_oracleRandWeightedConformalPVal_eq
    {w : 𝒳 → ℝ} (V : 𝒳 → 𝒴 → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (hw : ∀ k, 0 < w (z k).1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k : Fin (n + 1),
      (w (z k).1 / ∑ i : Fin (n + 1), w (z i).1) *
        (∫ u in Set.Icc (0 : ℝ) 1,
          if oracleRandWeightedConformalPVal w V
            (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
            ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) u ≤ t then (1 : ℝ) else 0) = t := by
  classical
  simp_rw [oracleRandWeightedConformalPVal_swap_eq]
  set W := ∑ i : Fin (n + 1), w (z i).1
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  let v : Fin (n + 1) → ℝ := fun i ↦ V (z i).1 (z i).2
  let B : ℝ → ℝ := fun x ↦ (∑ i : Fin (n + 1), if v i = x then w (z i).1 else 0) / W
  let A : ℝ → ℝ := fun x ↦ (∑ i : Fin (n + 1), if v i < x then w (z i).1 else 0) / W
  let S : Finset ℝ := Finset.univ.image v
  have h_rewrite (k : Fin (n + 1)) :
      (fun u : ℝ ↦
        if ((∑ i : Fin (n + 1),
          if V (z i).1 (z i).2 < V (z k).1 (z k).2 then w (z i).1 else 0) +
          (∑ i : Fin (n + 1),
            if V (z i).1 (z i).2 = V (z k).1 (z k).2 then w (z i).1 else 0) * u) / W ≤ t
        then (1 : ℝ) else 0) =
      fun u : ℝ ↦ if A (v k) + B (v k) * u ≤ t then (1 : ℝ) else 0 := by
    ext u
    have h_eq :
        ((∑ i : Fin (n + 1),
          if V (z i).1 (z i).2 < V (z k).1 (z k).2 then w (z i).1 else 0) +
          (∑ i : Fin (n + 1),
            if V (z i).1 (z i).2 = V (z k).1 (z k).2 then w (z i).1 else 0) * u) / W =
        A (v k) + B (v k) * u := by
      simp only [A, B, v]; ring
    rw [h_eq]
  simp_rw [h_rewrite]
  have h_fiber :
      (∑ k : Fin (n + 1),
        (w (z k).1 / W) *
          (∫ u in Set.Icc (0 : ℝ) 1, if A (v k) + B (v k) * u ≤ t then (1 : ℝ) else 0)) =
      ∑ x ∈ S, B x *
        (∫ u in Set.Icc (0 : ℝ) 1, if A x + B x * u ≤ t then (1 : ℝ) else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := v) (fun k _ ↦ Finset.mem_image_of_mem v
      (Finset.mem_univ k))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h_const :
        (∑ k ∈ Finset.univ.filter (fun k ↦ v k = x),
          (w (z k).1 / W) *
            (∫ u in Set.Icc (0 : ℝ) 1, if A (v k) + B (v k) * u ≤ t then (1 : ℝ) else 0)) =
        (∑ k ∈ Finset.univ.filter (fun k ↦ v k = x), (w (z k).1 / W)) *
          (∫ u in Set.Icc (0 : ℝ) 1, if A x + B x * u ≤ t then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [h_const]
    congr 1
    simp only [B, ← Finset.sum_div, Finset.sum_filter]
  rw [h_fiber]
  have hB_pos (x : ℝ) (hx : x ∈ S) : 0 < B x := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    refine div_pos ?_ hW_pos
    refine lt_of_lt_of_le (hw k) ?_
    have h_le := Finset.single_le_sum
      (f := fun i : Fin (n + 1) ↦ if v i = v k then w (z i).1 else 0)
      (fun i _ ↦ by split_ifs; exacts [(hw i).le, le_rfl]) (Finset.mem_univ k)
    simpa using h_le
  have hA_sum (x : ℝ) : A x = ∑ y ∈ S with y < x, B y := by
    simp only [A, B, ← Finset.sum_div]
    congr 1
    have h_part :
        (∑ y ∈ S with y < x, ∑ i : Fin (n + 1), if v i = y then w (z i).1 else 0) =
        ∑ i : Fin (n + 1), ∑ y ∈ S with y < x, if v i = y then w (z i).1 else 0 :=
      Finset.sum_comm
    rw [h_part]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : v i < x
    · have hmem : v i ∈ S.filter (· < x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ i), hlt⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Finset.sum_eq_single (v i)
        (fun y _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy)
        (fun hnot ↦ absurd hmem hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have h_zero_term : ∀ y ∈ S.filter (· < x), (if v i = y then w (z i).1 else 0) = 0 := by
        intro y hy
        exact ite_eq_right_iff.mpr fun hvi ↦ by
          have hy_lt : y < x := (Finset.mem_filter.mp hy).2
          rw [← hvi] at hy_lt
          exact absurd hy_lt hlt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, Finset.sum_eq_zero h_zero_term]
  have hB_sum : ∑ y ∈ S, B y = 1 := by
    simp only [B, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have h_inner (i : Fin (n + 1)) :
        (∑ y ∈ S, if v i = y then w (z i).1 else 0) = w (z i).1 := by
      rw [Finset.sum_eq_single (v i)
        (fun y _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy)
        (fun hnot ↦ absurd (Finset.mem_image_of_mem v (Finset.mem_univ i)) hnot),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp_rw [h_inner]
    exact div_self hW_pos.ne'
  have h_int_eq :
      ∑ x ∈ S, B x * (∫ u in Set.Icc (0 : ℝ) 1, if A x + B x * u ≤ t then (1 : ℝ) else 0) =
      ∑ x ∈ S, max 0 (min (B x) (t - ∑ y ∈ S with y < x, B y)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mul_setIntegral_Icc_zero_one_affine_le (A x) (hB_pos x hx) t, hA_sum x]
  rw [h_int_eq]
  exact sum_finset_max_min_sub_eq (#S) S rfl B (fun x hx ↦ (hB_pos x hx).le)
    ht.1 (hB_sum.symm ▸ ht.2)

private theorem measurable_randWeightedConformalPVal [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {w : 𝒳 → ℝ} (hw : Measurable w) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦
      oracleRandWeightedConformalPVal w V p.1.1 p.1.2 p.2 := by
  simp only [oracleRandWeightedConformalPVal_def, randWeightedConformalPVal_def,
    randWeightedPValFromScores_def]
  have h_wcal (i : Fin n) :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦ w (p.1.1 i).1 :=
    hw.comp
      (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))
  have h_vcal (i : Fin n) :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦ V (p.1.1 i).1 (p.1.1 i).2 :=
    hV.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have h_wtest :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦ w p.1.2.1 :=
    hw.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have h_vtest :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦ V p.1.2.1 p.1.2.2 :=
    hV.comp (measurable_snd.comp measurable_fst)
  have h_lt :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦
        ∑ i : Fin n, if V (p.1.1 i).1 (p.1.1 i).2 < V p.1.2.1 p.1.2.2
          then w (p.1.1 i).1 else 0 :=
    Finset.measurable_fun_sum _ fun i _ ↦
      Measurable.ite (measurableSet_lt (h_vcal i) h_vtest) (h_wcal i) measurable_const
  have h_eq :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦
        ∑ i : Fin n, if V (p.1.1 i).1 (p.1.1 i).2 = V p.1.2.1 p.1.2.2
          then w (p.1.1 i).1 else 0 :=
    Finset.measurable_fun_sum _ fun i _ ↦
      Measurable.ite (measurableSet_eq_fun (h_vcal i) h_vtest) (h_wcal i) measurable_const
  have h_den :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦
        (∑ i : Fin n, w (p.1.1 i).1) + w p.1.2.1 :=
    (Finset.measurable_fun_sum _ fun i _ ↦ h_wcal i).add h_wtest
  exact (h_lt.add ((h_wtest.add h_eq).mul measurable_snd)).div h_den

private theorem measurable_tieInclusiveConformalPVal [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {w : 𝒳 → ℝ} (hw : Measurable w) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
      oracleTieInclusiveConformalPVal w V p.1 p.2 := by
  have h_eq : (fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
      oracleTieInclusiveConformalPVal w V p.1 p.2) =
      fun p ↦ oracleRandWeightedConformalPVal w V p.1 p.2 1 := by
    ext p
    exact (randWeightedPValFromScores_one_eq_tieInclusivePValFromScores _ _ _ _).symm
  rw [h_eq]
  exact (measurable_randWeightedConformalPVal hw hV).comp
    (measurable_id.prodMk measurable_const)

/-- Exact marginal uniformity of the oracle randomized weighted conformal p-value under covariate
shift (Appendix B.1, `appendix.tex:196`). -/
theorem measureReal_oracleRandWeightedConformalPVal_eq [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (((Measure.pi fun _ : Fin n ↦ P).prod Q).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).real
      {p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ |
        oracleRandWeightedConformalPVal w V p.1.1 p.1.2 p.2 ≤ t} = t := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  set μ_data := (Measure.pi fun _ : Fin n ↦ P).prod Q
  set μ_u := volume.restrict (Set.Icc (0 : ℝ) 1)
  have h_u_prob : IsProbabilityMeasure μ_u := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  let E : Set (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) :=
    {p | oracleRandWeightedConformalPVal w V p.1.1 p.1.2 p.2 ≤ t}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_randWeightedConformalPVal h.measurable_weight hV) measurable_const
  let Φ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ := fun z ↦
    ∫⁻ u, E.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (((fun i : Fin n ↦ z (Fin.castSucc i)), z (Fin.last n)), u) ∂μ_u
  have h_snoc_pair (p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) :
      ((fun i : Fin n ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.castSucc i)),
        (Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.last n)) = p := by
    ext i <;> simp
  have hΦ_meas : Measurable Φ := by
    have h_ind_meas : Measurable (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator hE_meas
    have h_map : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
        ((fun i : Fin n ↦ z (Fin.castSucc i)), z (Fin.last n)) :=
      (Measurable.of_eval fun i ↦ measurable_pi_apply _).prodMk
        (measurable_pi_apply (Fin.last n))
    exact (h_ind_meas.comp
      ((h_map.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have h_fubini :
      (μ_data.prod μ_u) E = ∫⁻ p, Φ (Fin.snoc p.1 p.2) ∂μ_data := by
    rw [← lintegral_indicator_one hE_meas]
    have h_ind_meas : Measurable (E.indicator (1 : (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) → ℝ≥0∞)) :=
      measurable_const.indicator hE_meas
    rw [lintegral_prod _ h_ind_meas.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    simp only [Φ, h_snoc_pair]
    rfl
  have h_pointwise (z : Fin (n + 1) → 𝒳 × 𝒴) :
      (∑ k : Fin (n + 1),
        (ENNReal.ofReal (w (z k).1) / ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)) *
          Φ (z ∘ Equiv.swap k (Fin.last n))) = ENNReal.ofReal t := by
    have hW_pos : 0 < ∑ i : Fin (n + 1), w (z i).1 :=
      Finset.sum_pos (fun i _ ↦ h.weight_pos _) Finset.univ_nonempty
    have hW_ofReal :
        ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1) =
          ENNReal.ofReal (∑ i : Fin (n + 1), w (z i).1) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h.weight_nonneg _).symm
    have hΦ_k (k : Fin (n + 1)) :
        Φ (z ∘ Equiv.swap k (Fin.last n)) =
          ENNReal.ofReal (∫ u in Set.Icc (0 : ℝ) 1,
            if oracleRandWeightedConformalPVal w V
              (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
              ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) u ≤ t then (1 : ℝ) else 0) := by
      let p_k : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) :=
        ((fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)),
          (z ∘ Equiv.swap k (Fin.last n)) (Fin.last n))
      let S_k : Set ℝ := {u | oracleRandWeightedConformalPVal w V p_k.1 p_k.2 u ≤ t}
      have hSk_eq : S_k = (fun u ↦ (p_k, u)) ⁻¹' E := rfl
      have hSk_meas : MeasurableSet S_k := by
        rw [hSk_eq]
        exact hE_meas.preimage (measurable_const.prodMk measurable_id)
      have h1 : Φ (z ∘ Equiv.swap k (Fin.last n)) = μ_u S_k := by
        change (∫⁻ u, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p_k, u) ∂μ_u) = μ_u S_k
        have h_ind_eq : (fun u ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p_k, u)) =
            S_k.indicator (1 : ℝ → ℝ≥0∞) := by
          ext u; simp [S_k, E, Set.indicator]
        rw [h_ind_eq, lintegral_indicator_one hSk_meas]
      have h2 :
          (∫ u in Set.Icc (0 : ℝ) 1,
            if oracleRandWeightedConformalPVal w V p_k.1 p_k.2 u ≤ t then (1 : ℝ) else 0) =
          (μ_u S_k).toReal := by
        have h_ind : (fun u : ℝ ↦ if u ∈ S_k then (1 : ℝ) else 0) =
            S_k.indicator (fun _ ↦ (1 : ℝ)) := by ext u; simp [Set.indicator]
        change ∫ u, (if u ∈ S_k then (1 : ℝ) else 0) ∂μ_u = (μ_u S_k).toReal
        rw [h_ind, integral_indicator hSk_meas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real]
      rw [h1, h2, ENNReal.ofReal_toReal (measure_ne_top μ_u S_k)]
    simp_rw [hΦ_k, hW_ofReal, ← ENNReal.ofReal_div_of_pos hW_pos]
    have h_int_nonneg (k : Fin (n + 1)) :
        0 ≤ ∫ u in Set.Icc (0 : ℝ) 1,
          if oracleRandWeightedConformalPVal w V
            (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
            ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) u ≤ t then (1 : ℝ) else 0 :=
      integral_nonneg fun u ↦ by split_ifs <;> norm_num
    have h_mul (k : Fin (n + 1)) :
        ENNReal.ofReal (w (z k).1 / ∑ i : Fin (n + 1), w (z i).1) *
          ENNReal.ofReal (∫ u in Set.Icc (0 : ℝ) 1,
            if oracleRandWeightedConformalPVal w V
              (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
              ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) u ≤ t then (1 : ℝ) else 0) =
        ENNReal.ofReal ((w (z k).1 / ∑ i : Fin (n + 1), w (z i).1) *
          (∫ u in Set.Icc (0 : ℝ) 1,
            if oracleRandWeightedConformalPVal w V
              (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
              ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) u ≤ t then (1 : ℝ) else 0)) :=
      (ENNReal.ofReal_mul (div_nonneg (h.weight_nonneg _) hW_pos.le)).symm
    simp_rw [h_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg
      (div_nonneg (h.weight_nonneg _) hW_pos.le) (h_int_nonneg k)),
      sum_weight_integral_oracleRandWeightedConformalPVal_eq V z (fun k ↦ h.weight_pos _) ht]
  rw [Measure.real, h_fubini, IsCovariateShift.lintegral_snoc_eq_weighted_sum_swap h hΦ_meas]
  simp_rw [h_pointwise, lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal ht.1]

/-- Exact marginal super-uniformity of the oracle tie-inclusive weighted conformal p-value
(Appendix B.1). -/
theorem measureReal_oracleTieInclusiveConformalPVal_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((Measure.pi fun _ : Fin n ↦ P).prod Q).real
      {p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) |
        oracleTieInclusiveConformalPVal w V p.1 p.2 ≤ t} ≤ t := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  set μ_data := (Measure.pi fun _ : Fin n ↦ P).prod Q
  let E : Set ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) :=
    {p | oracleTieInclusiveConformalPVal w V p.1 p.2 ≤ t}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_tieInclusiveConformalPVal h.measurable_weight hV_meas)
      measurable_const
  let Φ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ := fun z ↦
    if oracleTieInclusiveConformalPVal w V
      (fun i : Fin n ↦ z (Fin.castSucc i)) (z (Fin.last n)) ≤ t then 1 else 0
  have hΦ_meas : Measurable Φ := by
    have h_map : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
        ((fun i : Fin n ↦ z (Fin.castSucc i)), z (Fin.last n)) :=
      (Measurable.of_eval fun i ↦ measurable_pi_apply _).prodMk
        (measurable_pi_apply (Fin.last n))
    exact Measurable.ite
      (measurableSet_le ((measurable_tieInclusiveConformalPVal h.measurable_weight hV_meas).comp
        h_map) measurable_const) measurable_const measurable_const
  have h_eq_lintegral : μ_data E = ∫⁻ p, Φ (Fin.snoc p.1 p.2) ∂μ_data := by
    rw [← lintegral_indicator_one hE_meas]
    refine lintegral_congr fun p ↦ ?_
    simp [E, Φ, Set.indicator]
  have h_bound (z : Fin (n + 1) → 𝒳 × 𝒴) :
      (∑ k : Fin (n + 1),
        (ENNReal.ofReal (w (z k).1) / ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)) *
          Φ (z ∘ Equiv.swap k (Fin.last n))) ≤ ENNReal.ofReal t := by
    have hW_pos : 0 < ∑ i : Fin (n + 1), w (z i).1 :=
      Finset.sum_pos (fun i _ ↦ h.weight_pos _) Finset.univ_nonempty
    have hW_ofReal :
        ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1) =
          ENNReal.ofReal (∑ i : Fin (n + 1), w (z i).1) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h.weight_nonneg _).symm
    have h_term (k : Fin (n + 1)) :
        (ENNReal.ofReal (w (z k).1) / ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)) *
          Φ (z ∘ Equiv.swap k (Fin.last n)) =
        ENNReal.ofReal ((w (z k).1 / ∑ i : Fin (n + 1), w (z i).1) *
          (if oracleTieInclusiveConformalPVal w V
            (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
            ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ t then (1 : ℝ) else 0)) := by
      rw [hW_ofReal, ← ENNReal.ofReal_div_of_pos hW_pos]
      simp only [Φ]
      split_ifs <;> simp
    simp_rw [h_term]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg
      (div_nonneg (h.weight_nonneg _) hW_pos.le) (by split_ifs <;> norm_num))]
    exact ENNReal.ofReal_le_ofReal
      (sum_weight_oracleTieInclusiveConformalPVal_le V z (fun k ↦ h.weight_pos _) ht.1)
  have h_le : μ_data E ≤ ENNReal.ofReal t := by
    rw [h_eq_lintegral, IsCovariateShift.lintegral_snoc_eq_weighted_sum_swap h hΦ_meas]
    have h_mono :
        (∫⁻ p, (∑ k : Fin (n + 1),
          (ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) k).1) /
            ∑ i : Fin (n + 1),
              ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1)) *
            Φ ((Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n))) ∂μ_data) ≤
          ∫⁻ _, ENNReal.ofReal t ∂μ_data :=
      lintegral_mono fun p ↦ h_bound (Fin.snoc p.1 p.2)
    have h_const : (∫⁻ _, ENNReal.ofReal t ∂μ_data) = ENNReal.ofReal t := by
      rw [lintegral_const, measure_univ, mul_one]
    exact h_mono.trans_eq h_const
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le).trans_eq (ENNReal.toReal_ofReal ht.1)

/-- **Lemma 2.2** for the randomized weighted conformal p-value
with an arbitrary (possibly random and outcome-coupled) threshold `c_test : Ω → 𝒴` on any
probability space `(Ω, μ)` (`sec1_intro.tex:160`, `sec2_pval.tex:51-54`, `appendix.tex:163-197`). -/
theorem measureReal_randWeightedConformalPVal_le_of_map {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴] {μ : Measure Ω}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    (Z_cal : Ω → Fin n → 𝒳 × 𝒴) (Z_test : Ω → 𝒳 × 𝒴) (c_test : Ω → 𝒴) (U : Ω → ℝ)
    (hZ_meas : Measurable fun ω ↦ ((Z_cal ω, Z_test ω), U ω))
    (hmap : μ.map (fun ω ↦ ((Z_cal ω, Z_test ω), U ω)) =
      ((Measure.pi fun _ : Fin n ↦ P).prod Q).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | randWeightedConformalPVal w V (Z_cal ω) (Z_test ω).1 (c_test ω) (U ω) ≤ t ∧
        (Z_test ω).2 ≤ c_test ω} ≤ t := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  set f : Ω → ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ := fun ω ↦ ((Z_cal ω, Z_test ω), U ω)
  set ν := ((Measure.pi fun _ : Fin n ↦ P).prod Q).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  have h_ae : ∀ᵐ ω ∂μ, U ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have h_meas_compl :
        MeasurableSet {p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ | p.2 ∉ Set.Icc (0 : ℝ) 1} :=
      (measurableSet_Icc.preimage measurable_snd).compl
    have h_eq : {ω | ¬ U ω ∈ Set.Icc (0 : ℝ) 1} =
        f ⁻¹' {p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ | p.2 ∉ Set.Icc (0 : ℝ) 1} := rfl
    rw [h_eq, ← Measure.map_apply hZ_meas h_meas_compl, hmap]
    have h_ae_u : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), u ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    exact ae_iff.mp (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h_ae_u)
  let E : Set (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) :=
    {p | oracleRandWeightedConformalPVal w V p.1.1 p.1.2 p.2 ≤ t}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_randWeightedConformalPVal h.measurable_weight hV_meas)
      measurable_const
  have h_sub :
      {ω | randWeightedConformalPVal w V (Z_cal ω) (Z_test ω).1 (c_test ω) (U ω) ≤ t ∧
        (Z_test ω).2 ≤ c_test ω} ≤ᵐ[μ] f ⁻¹' E := by
    filter_upwards [h_ae] with ω hU ⟨hp_le, hy_le⟩
    exact (oracleRandWeightedConformalPVal_le_of_le h.weight_nonneg hV_mono
      (Z_cal ω) (Z_test ω) hy_le hU).trans hp_le
  have h_le : μ {ω | randWeightedConformalPVal w V (Z_cal ω) (Z_test ω).1 (c_test ω) (U ω) ≤ t ∧
      (Z_test ω).2 ≤ c_test ω} ≤ ν E := by
    calc μ {ω | randWeightedConformalPVal w V (Z_cal ω) (Z_test ω).1 (c_test ω) (U ω) ≤ t ∧
            (Z_test ω).2 ≤ c_test ω}
        ≤ μ (f ⁻¹' E) := measure_mono_ae h_sub
      _ = (μ.map f) E := (Measure.map_apply hZ_meas hE_meas).symm
      _ = ν E := by rw [hmap]
  exact (ENNReal.toReal_mono (measure_ne_top ν E) h_le).trans_eq
    (measureReal_oracleRandWeightedConformalPVal_eq h hV_meas ht)

/-- **Lemma 2.2** for the randomized weighted conformal p-value
under a joint test distribution `Q_XYC` on `(𝒳 × 𝒴) × 𝒴` with marginal `Q_XYC.map Prod.fst = Q`. -/
theorem measureReal_randWeightedConformalPVal_randomThreshold_le [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Preorder 𝒴] {P Q : Measure (𝒳 × 𝒴)} {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)}
    [IsProbabilityMeasure Q_XYC] {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hQ : Q_XYC.map Prod.fst = Q)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (((Measure.pi fun _ : Fin n ↦ P).prod Q_XYC).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).real
      {p : ((Fin n → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴)) × ℝ |
        randWeightedConformalPVal w V p.1.1 p.1.2.1.1 p.1.2.2 p.2 ≤ t ∧
          p.1.2.1.2 ≤ p.1.2.2} ≤ t := by
  have := h.isProbabilityMeasure_left
  have h_u_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have h_eq_fn :
      (fun p : ((Fin n → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴)) × ℝ ↦ ((p.1.1, p.1.2.1), p.2)) =
        Prod.map (Prod.map id Prod.fst) id := by
    ext p <;> rfl
  have h_meas :
      Measurable fun p : ((Fin n → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴)) × ℝ ↦ ((p.1.1, p.1.2.1), p.2) := by
    rw [h_eq_fn]
    exact (measurable_id.prodMap measurable_fst).prodMap measurable_id
  have h_map :
      (((Measure.pi fun _ : Fin n ↦ P).prod Q_XYC).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))).map
          (fun p : ((Fin n → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴)) × ℝ ↦ ((p.1.1, p.1.2.1), p.2)) =
        ((Measure.pi fun _ : Fin n ↦ P).prod Q).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [h_eq_fn, ← Measure.map_prod_map _ _ (measurable_id.prodMap measurable_fst) measurable_id,
      ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, Measure.map_id, hQ]
  exact measureReal_randWeightedConformalPVal_le_of_map
    (μ := ((Measure.pi fun _ : Fin n ↦ P).prod Q_XYC).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
    h hV_mono hV_meas (fun p ↦ p.1.1) (fun p ↦ p.1.2.1) (fun p ↦ p.1.2.2) (fun p ↦ p.2)
    h_meas h_map ht

/-- **Lemma 2.2** for the tie-inclusive weighted conformal p-value
with an arbitrary (possibly random and outcome-coupled) threshold `c_test : Ω → 𝒴` on any
probability space `(Ω, μ)` (`sec1_intro.tex:160`, `sec2_pval.tex:51-54`, `appendix.tex:163-197`). -/
theorem measureReal_tieInclusiveConformalPVal_le_of_map {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴] {μ : Measure Ω}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    (Z_cal : Ω → Fin n → 𝒳 × 𝒴) (Z_test : Ω → 𝒳 × 𝒴) (c_test : Ω → 𝒴)
    (hZ_meas : Measurable fun ω ↦ (Z_cal ω, Z_test ω))
    (hmap : μ.map (fun ω ↦ (Z_cal ω, Z_test ω)) = (Measure.pi fun _ : Fin n ↦ P).prod Q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω).1 (c_test ω) ≤ t ∧
        (Z_test ω).2 ≤ c_test ω} ≤ t := by
  have := h.isProbabilityMeasure_left
  have := h.isProbabilityMeasure_right
  set f : Ω → (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) := fun ω ↦ (Z_cal ω, Z_test ω)
  set ν := (Measure.pi fun _ : Fin n ↦ P).prod Q
  let E : Set ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) :=
    {p | oracleTieInclusiveConformalPVal w V p.1 p.2 ≤ t}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_tieInclusiveConformalPVal h.measurable_weight hV_meas)
      measurable_const
  have h_sub :
      {ω | tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω).1 (c_test ω) ≤ t ∧
        (Z_test ω).2 ≤ c_test ω} ⊆ f ⁻¹' E :=
    fun ω ⟨hp, hy⟩ ↦
      (oracleTieInclusiveConformalPVal_le_of_le h.weight_nonneg hV_mono
        (Z_cal ω) (Z_test ω) hy).trans hp
  have h_le : μ {ω | tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω).1 (c_test ω) ≤ t ∧
      (Z_test ω).2 ≤ c_test ω} ≤ ν E := by
    calc μ {ω | tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω).1 (c_test ω) ≤ t ∧
            (Z_test ω).2 ≤ c_test ω}
        ≤ μ (f ⁻¹' E) := measure_mono h_sub
      _ = (μ.map f) E := (Measure.map_apply hZ_meas hE_meas).symm
      _ = ν E := by rw [hmap]
  exact (ENNReal.toReal_mono (measure_ne_top ν E) h_le).trans
    (measureReal_oracleTieInclusiveConformalPVal_le h hV_meas ht)

/-- **Lemma 2.2** for the tie-inclusive weighted conformal p-value
under a joint test distribution `Q_XYC` on `(𝒳 × 𝒴) × 𝒴` with marginal `Q_XYC.map Prod.fst = Q`. -/
theorem measureReal_tieInclusiveConformalPVal_randomThreshold_le [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Preorder 𝒴] {P Q : Measure (𝒳 × 𝒴)} {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)}
    [IsProbabilityMeasure Q_XYC] {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    (hQ : Q_XYC.map Prod.fst = Q)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((Measure.pi fun _ : Fin n ↦ P).prod Q_XYC).real
      {p : (Fin n → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴) |
        tieInclusiveConformalPVal w V p.1 p.2.1.1 p.2.2 ≤ t ∧ p.2.1.2 ≤ p.2.2} ≤ t := by
  have := h.isProbabilityMeasure_left
  have h_eq_fn :
      (fun p : (Fin n → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴) ↦ (p.1, p.2.1)) = Prod.map id Prod.fst := by
    ext p <;> rfl
  have h_meas : Measurable fun p : (Fin n → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴) ↦ (p.1, p.2.1) := by
    rw [h_eq_fn]
    exact measurable_id.prodMap measurable_fst
  have h_map :
      ((Measure.pi fun _ : Fin n ↦ P).prod Q_XYC).map
          (fun p : (Fin n → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴) ↦ (p.1, p.2.1)) =
        (Measure.pi fun _ : Fin n ↦ P).prod Q := by
    rw [h_eq_fn, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, hQ]
  exact measureReal_tieInclusiveConformalPVal_le_of_map
    (μ := (Measure.pi fun _ : Fin n ↦ P).prod Q_XYC)
    h hV_mono hV_meas (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) h_meas h_map ht

/-- Deterministic-threshold specialization of **Lemma 2.2** for the
randomized weighted conformal p-value (`c : 𝒳 → 𝒴`). -/
theorem measureReal_randWeightedConformalPVal_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    (c : 𝒳 → 𝒴) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (((Measure.pi fun _ : Fin n ↦ P).prod Q).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).real
      {p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ |
        randWeightedConformalPVal w V p.1.1 p.1.2.1 (c p.1.2.1) p.2 ≤ t ∧
          p.1.2.2 ≤ c p.1.2.1} ≤ t := by
  have h_eq : (fun p : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦ ((p.1.1, p.1.2), p.2)) = id := by
    ext p <;> rfl
  exact measureReal_randWeightedConformalPVal_le_of_map
    (μ := ((Measure.pi fun _ : Fin n ↦ P).prod Q).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
    h hV_mono hV_meas (fun p ↦ p.1.1) (fun p ↦ p.1.2) (fun p ↦ c p.1.2.1) (fun p ↦ p.2)
    (h_eq ▸ measurable_id) (by rw [h_eq, Measure.map_id]) ht

/-- Deterministic-threshold specialization of **Lemma 2.2** for the
tie-inclusive weighted conformal p-value (`c : 𝒳 → 𝒴`). -/
theorem measureReal_tieInclusiveConformalPVal_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    (c : 𝒳 → 𝒴) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((Measure.pi fun _ : Fin n ↦ P).prod Q).real
      {p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) |
        tieInclusiveConformalPVal w V p.1 p.2.1 (c p.2.1) ≤ t ∧ p.2.2 ≤ c p.2.1} ≤ t := by
  have h_eq : (fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦ (p.1, p.2)) = id := by
    ext p <;> rfl
  exact measureReal_tieInclusiveConformalPVal_le_of_map
    (μ := (Measure.pi fun _ : Fin n ↦ P).prod Q)
    h hV_mono hV_meas (fun p ↦ p.1) (fun p ↦ p.2) (fun p ↦ c p.2.1)
    (h_eq ▸ measurable_id) (by rw [h_eq, Measure.map_id]) ht

end Lemma22

/-! ### Section 2: Selective FDR and Appendix A.3 Theorem A.2 -/

section SelectiveFDR

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- Selective false discovery proportion (`\eqref{eq:fdr}`, `sec1_intro.tex:128`). -/
noncomputable def selectiveFDP (R H0 : Finset (Fin m)) : ℝ :=
  (#(R ∩ H0) : ℝ) / max (#R : ℝ) 1

theorem selectiveFDP_def (R H0 : Finset (Fin m)) :
    selectiveFDP R H0 = (#(R ∩ H0) : ℝ) / max (#R : ℝ) 1 := rfl

@[simp]
theorem selectiveFDP_empty (H0 : Finset (Fin m)) :
    selectiveFDP ∅ H0 = 0 := by simp [selectiveFDP_def]

theorem selectiveFDP_nonneg (R H0 : Finset (Fin m)) : 0 ≤ selectiveFDP R H0 := by
  rw [selectiveFDP_def]; positivity

theorem selectiveFDP_le_one (R H0 : Finset (Fin m)) : selectiveFDP R H0 ≤ 1 := by
  rw [selectiveFDP_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans (le_max_left _ _)

/-- Selective false discovery rate (`\eqref{eq:fdr}`, `sec1_intro.tex:128`). -/
noncomputable def selectiveFDR (μ : Measure Ω) (R H0 : Ω → Finset (Fin m)) : ℝ :=
  ∫ ω, selectiveFDP (R ω) (H0 ω) ∂μ

theorem selectiveFDR_def (μ : Measure Ω) (R H0 : Ω → Finset (Fin m)) :
    selectiveFDR μ R H0 = ∫ ω, selectiveFDP (R ω) (H0 ω) ∂μ := rfl

/-- Inverse-weight selective false discovery proportion (Theorem A.2, `appendix.tex:89`). -/
noncomputable def weightedSelectiveFDP (w_test : Fin m → ℝ) (R H0 : Finset (Fin m)) : ℝ :=
  (∑ j ∈ R ∩ H0, (w_test j)⁻¹) / max (#R : ℝ) 1

theorem weightedSelectiveFDP_def (w_test : Fin m → ℝ) (R H0 : Finset (Fin m)) :
    weightedSelectiveFDP w_test R H0 = (∑ j ∈ R ∩ H0, (w_test j)⁻¹) / max (#R : ℝ) 1 := rfl

@[simp]
theorem weightedSelectiveFDP_const_one (R H0 : Finset (Fin m)) :
    weightedSelectiveFDP (fun _ ↦ 1) R H0 = selectiveFDP R H0 := by
  simp [weightedSelectiveFDP_def, selectiveFDP_def]

/-- Antitone threshold integral inequality on `[0, 1]`. -/
theorem setIntegral_antitone_threshold_inv_le {K : ℝ → ℕ}
    (hK_anti : AntitoneOn K (Set.Icc (0 : ℝ) 1))
    (hK_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 ≤ K u) {c : ℝ} (hc : 0 ≤ c) :
    ∫ u in Set.Icc (0 : ℝ) 1, (if u ≤ c * (K u : ℝ) then (K u : ℝ)⁻¹ else 0) ≤ c := by
  classical
  let P : Set ℕ := {k : ℕ | ∃ u ∈ Set.Icc (0 : ℝ) 1, k = K u ∧ u ≤ c * (K u : ℝ)}
  by_cases hP : P.Nonempty
  · obtain ⟨u₀, hu₀_mem, hk_eq, hu₀_le⟩ := Nat.sInf_mem hP
    set k_min := sInf P
    have hk_min_pos : (0 : ℝ) < (k_min : ℝ) :=
      Nat.cast_pos.mpr (hk_eq ▸ hK_pos u₀ hu₀_mem)
    have h_pt :
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (if u ≤ c * (K u : ℝ) then (K u : ℝ)⁻¹ else 0) ≤
            (if u ≤ c * (k_min : ℝ) then (k_min : ℝ)⁻¹ else 0) := by
      intro u hu
      split_ifs with h₁ h₂
      · exact inv_anti₀ hk_min_pos (Nat.cast_le.mpr (Nat.sInf_le ⟨u, hu, rfl, h₁⟩))
      · exfalso
        have hk_le : k_min ≤ K u := Nat.sInf_le ⟨u, hu, rfl, h₁⟩
        rcases eq_or_lt_of_le hk_le with h_eq | h_lt
        · exact h₂ (h_eq ▸ h₁)
        · have hu_lt : u < u₀ := by
            by_contra h_ge
            have := hK_anti hu₀_mem hu (not_lt.mp h_ge)
            omega
          exact h₂ (hu_lt.le.trans (hk_eq ▸ hu₀_le))
      · positivity
      · exact le_rfl
    have h_int_rhs : IntegrableOn
        (fun u : ℝ ↦ if u ≤ c * (k_min : ℝ) then (k_min : ℝ)⁻¹ else 0)
        (Set.Icc (0 : ℝ) 1) volume := by
      have h_ind : (fun u : ℝ ↦ if u ≤ c * (k_min : ℝ) then (k_min : ℝ)⁻¹ else 0) =
          (Set.Iic (c * (k_min : ℝ))).indicator (fun _ ↦ (k_min : ℝ)⁻¹) := by
        ext u; simp [Set.indicator]
      rw [h_ind]
      exact (integrableOn_const (by simp)).indicator measurableSet_Iic
    by_cases h_int_lhs : IntegrableOn
        (fun u : ℝ ↦ if u ≤ c * (K u : ℝ) then (K u : ℝ)⁻¹ else 0)
        (Set.Icc (0 : ℝ) 1) volume
    · refine (setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Icc h_pt).trans ?_
      have h_pull :
          (∫ u in Set.Icc (0 : ℝ) 1,
            if u ≤ c * (k_min : ℝ) then (k_min : ℝ)⁻¹ else 0) =
          (k_min : ℝ)⁻¹ * ∫ u in Set.Icc (0 : ℝ) 1,
            if u ≤ c * (k_min : ℝ) then (1 : ℝ) else 0 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
        split_ifs <;> ring
      rw [h_pull, setIntegral_Icc_zero_one_ite_le]
      have h_max : max 0 (min 1 (c * (k_min : ℝ))) ≤ c * (k_min : ℝ) :=
        max_le (by positivity) (min_le_right _ _)
      have h_mul := mul_le_mul_of_nonneg_left h_max (show (0 : ℝ) ≤ (k_min : ℝ)⁻¹ by positivity)
      have h_simp : (k_min : ℝ)⁻¹ * (c * (k_min : ℝ)) = c := by
        field_simp [hk_min_pos.ne']
      exact h_mul.trans_eq h_simp
    · rw [integral_undef h_int_lhs]; exact hc
  · rw [Set.not_nonempty_iff_eq_empty] at hP
    have h_zero : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (if u ≤ c * (K u : ℝ) then (K u : ℝ)⁻¹ else 0) = 0 := by
      intro u hu
      exact ite_eq_right_iff.mpr fun h_le ↦
        absurd (hP ▸ ⟨u, hu, rfl, h_le⟩) (Set.notMem_empty (K u))
    rw [setIntegral_congr_fun measurableSet_Icc h_zero, integral_zero]
    exact hc

/-- Finite-bag antitone threshold inequality for unweighted conformal p-values (core of
Appendix B.2, `appendix.tex:283-336`). -/
theorem sum_integral_unweightedPVal_inv_antitone_le {n : ℕ}
    (v : Fin (n + 1) → ℝ) {K : Fin (n + 1) → ℕ}
    (hK_pos : ∀ k, 1 ≤ K k)
    (hK_anti : ∀ k₁ k₂, v k₁ ≤ v k₂ → K k₂ ≤ K k₁)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ k : Fin (n + 1),
      (∫ u in Set.Icc (0 : ℝ) 1,
        if unweightedPValFromScores
          (fun i : Fin n ↦ v (Equiv.swap k (Fin.last n) (Fin.castSucc i))) (v k) u ≤
            c * (K k : ℝ)
        then (K k : ℝ)⁻¹ else 0) ≤
      c * ((n : ℝ) + 1) := by
  classical
  let p : Fin (n + 1) → ℝ → ℝ := fun k u ↦
    unweightedPValFromScores
      (fun i : Fin n ↦ v (Equiv.swap k (Fin.last n) (Fin.castSucc i))) (v k) u
  have hp_eq (k : Fin (n + 1)) (u : ℝ) :
      p k u =
        ((∑ i : Fin (n + 1), if v i < v k then (1 : ℝ) else 0) +
          (∑ i : Fin (n + 1), if v i = v k then (1 : ℝ) else 0) * u) /
          ((n : ℝ) + 1) := by
    let z : Fin (n + 1) → Unit × ℝ := fun i ↦ ((), v i)
    have h1 := oracleRandWeightedConformalPVal_swap_eq (fun _ : Unit ↦ (1 : ℝ))
      (fun _ y ↦ y) z k u
    simpa [p, z, oracleRandWeightedConformalPVal_def, randWeightedConformalPVal_def] using h1
  have hp_le_one (k : Fin (n + 1)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      p k u ≤ 1 := by
    simpa [p, ← randWeightedPValFromScores_const_one] using
      randWeightedPValFromScores_le_one (n := n) (fun _ ↦ zero_le_one)
        (fun i : Fin n ↦ v (Equiv.swap k (Fin.last n) (Fin.castSucc i)))
        zero_le_one (v k) hu.2
  have hp_lt_mono {k₁ k₂ : Fin (n + 1)} (hlt : v k₁ < v k₂)
      {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
      p k₁ u₁ ≤ p k₂ u₂ := by
    rw [hp_eq k₁ u₁, hp_eq k₂ u₂]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h_step1 :
        (∑ i : Fin (n + 1), if v i < v k₁ then (1 : ℝ) else 0) +
          (∑ i : Fin (n + 1), if v i = v k₁ then (1 : ℝ) else 0) * u₁ ≤
        ∑ i : Fin (n + 1), if v i < v k₂ then (1 : ℝ) else 0 := by
      have h_coeff : 0 ≤ ∑ i : Fin (n + 1), if v i = v k₁ then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
      have h_mul_le :
          (∑ i : Fin (n + 1), if v i = v k₁ then (1 : ℝ) else 0) * u₁ ≤
          (∑ i : Fin (n + 1), if v i = v k₁ then (1 : ℝ) else 0) * 1 :=
        mul_le_mul_of_nonneg_left hu₁.2 h_coeff
      have h_u1 :
          (∑ i : Fin (n + 1), if v i < v k₁ then (1 : ℝ) else 0) +
            (∑ i : Fin (n + 1), if v i = v k₁ then (1 : ℝ) else 0) * u₁ ≤
          (∑ i : Fin (n + 1), if v i < v k₁ then (1 : ℝ) else 0) +
            (∑ i : Fin (n + 1), if v i = v k₁ then (1 : ℝ) else 0) * 1 := by
        linarith
      refine h_u1.trans ?_
      rw [mul_one, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases lt_trichotomy (v i) (v k₁) with h₁ | h₁ | h₁
      · simp [h₁, h₁.ne, h₁.trans hlt]
      · simp [h₁, hlt]
      · simp [not_lt_of_gt h₁, ne_of_gt h₁]; split_ifs <;> norm_num
    have h_step2 :
        0 ≤ (∑ i : Fin (n + 1), if v i = v k₂ then (1 : ℝ) else 0) * u₂ :=
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num) hu₂.1
    linarith
  let P_set : Set ℕ :=
    {m : ℕ | ∃ k : Fin (n + 1), ∃ u ∈ Set.Icc (0 : ℝ) 1, m = K k ∧ p k u ≤ c * (K k : ℝ)}
  by_cases hP : P_set.Nonempty
  · obtain ⟨k₀, u₀, hu₀, hk_eq, hp₀_le⟩ := Nat.sInf_mem hP
    set k_min := sInf P_set
    have hk_min_pos : (0 : ℝ) < (k_min : ℝ) :=
      Nat.cast_pos.mpr (hk_eq ▸ hK_pos k₀)
    set t := min 1 (c * (k_min : ℝ))
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    have h_term_le (k : Fin (n + 1)) :
        (∫ u in Set.Icc (0 : ℝ) 1, if p k u ≤ c * (K k : ℝ) then (K k : ℝ)⁻¹ else 0) ≤
          (k_min : ℝ)⁻¹ * (∫ u in Set.Icc (0 : ℝ) 1, if p k u ≤ t then (1 : ℝ) else 0) := by
      rw [← integral_const_mul]
      have h_int_lhs : IntegrableOn
          (fun u : ℝ ↦ if p k u ≤ c * (K k : ℝ) then (K k : ℝ)⁻¹ else 0)
          (Set.Icc (0 : ℝ) 1) volume := by
        have h_meas : MeasurableSet {u : ℝ | p k u ≤ c * (K k : ℝ)} := by
          simp only [hp_eq]
          exact measurableSet_le
            (((measurable_const.add (measurable_const.mul measurable_id))).div_const _)
            measurable_const
        have h_ind : (fun u : ℝ ↦ if p k u ≤ c * (K k : ℝ) then (K k : ℝ)⁻¹ else 0) =
            {u : ℝ | p k u ≤ c * (K k : ℝ)}.indicator (fun _ ↦ (K k : ℝ)⁻¹) := by
          ext u; simp [Set.indicator]
        rw [h_ind]
        exact (integrableOn_const (by simp)).indicator h_meas
      have h_int_rhs : IntegrableOn
          (fun u : ℝ ↦ (k_min : ℝ)⁻¹ * if p k u ≤ t then (1 : ℝ) else 0)
          (Set.Icc (0 : ℝ) 1) volume := by
        have h_meas : MeasurableSet {u : ℝ | p k u ≤ t} := by
          simp only [hp_eq]
          exact measurableSet_le
            (((measurable_const.add (measurable_const.mul measurable_id))).div_const _)
            measurable_const
        have h_ind : (fun u : ℝ ↦ (k_min : ℝ)⁻¹ * if p k u ≤ t then (1 : ℝ) else 0) =
            {u : ℝ | p k u ≤ t}.indicator (fun _ ↦ (k_min : ℝ)⁻¹) := by
          ext u; simp [Set.indicator]
        rw [h_ind]
        exact (integrableOn_const (by simp)).indicator h_meas
      refine setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Icc fun u hu ↦ ?_
      split_ifs with h₁ h₂
      · rw [mul_one]
        exact inv_anti₀ hk_min_pos (Nat.cast_le.mpr (Nat.sInf_le ⟨k, u, hu, rfl, h₁⟩))
      · exfalso
        have hk_le : k_min ≤ K k := Nat.sInf_le ⟨k, u, hu, rfl, h₁⟩
        rcases eq_or_lt_of_le hk_le with h_eq | h_lt
        · exact h₂ (le_min (hp_le_one k hu) (h_eq ▸ h₁))
        · have hv_lt : v k < v k₀ := by
            by_contra h_ge
            have := hK_anti k₀ k (not_lt.mp h_ge)
            omega
          exact h₂ (le_min (hp_le_one k hu)
            ((hp_lt_mono hv_lt hu hu₀).trans (hk_eq ▸ hp₀_le)))
      · positivity
      · rw [mul_zero]
    refine (Finset.sum_le_sum fun k _ ↦ h_term_le k).trans ?_
    rw [← Finset.mul_sum]
    let z : Fin (n + 1) → Unit × ℝ := fun i ↦ ((), v i)
    have h_unif := sum_weight_integral_oracleRandWeightedConformalPVal_eq
      (w := fun _ : Unit ↦ (1 : ℝ)) (fun _ y ↦ y) z (fun _ ↦ zero_lt_one) ht_mem
    have h_unif' :
        (∑ k : Fin (n + 1), ∫ u in Set.Icc (0 : ℝ) 1, if p k u ≤ t then (1 : ℝ) else 0) =
          t * ((n : ℝ) + 1) := by
      have hW_eq : (∑ _i : Fin (n + 1), (1 : ℝ)) = (n : ℝ) + 1 := by simp
      have h_eq_k (k : Fin (n + 1)) :
          oracleRandWeightedConformalPVal (fun _ : Unit ↦ (1 : ℝ)) (fun _ y ↦ y)
            (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
            ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) = p k := by
        ext u
        simp [p, z, oracleRandWeightedConformalPVal_def, randWeightedConformalPVal_def]
      simp_rw [h_eq_k, hW_eq, one_div] at h_unif
      rw [← Finset.mul_sum] at h_unif
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (inv_mul_eq_iff_eq_mul₀ hn_pos.ne').mp h_unif |>.trans (mul_comm _ _)
    rw [h_unif']
    have ht_le : t ≤ c * (k_min : ℝ) := min_le_right _ _
    calc
      (k_min : ℝ)⁻¹ * (t * ((n : ℝ) + 1))
        ≤ (k_min : ℝ)⁻¹ * (c * (k_min : ℝ) * ((n : ℝ) + 1)) := by gcongr
      _ = c * ((n : ℝ) + 1) := by
        field_simp [hk_min_pos.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hP
    have h_zero (k : Fin (n + 1)) :
        (∫ u in Set.Icc (0 : ℝ) 1, if p k u ≤ c * (K k : ℝ) then (K k : ℝ)⁻¹ else 0) = 0 := by
      have h_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (if p k u ≤ c * (K k : ℝ) then (K k : ℝ)⁻¹ else 0) = 0 := by
        intro u hu
        exact ite_eq_right_iff.mpr fun hle ↦
          absurd (hP ▸ ⟨k, u, hu, rfl, hle⟩) (Set.notMem_empty (K k))
      rw [setIntegral_congr_fun measurableSet_Icc h_pt, integral_zero]
    have h_sum_zero :
        ∑ k : Fin (n + 1),
          (∫ u in Set.Icc (0 : ℝ) 1, if p k u ≤ c * (K k : ℝ) then (K k : ℝ)⁻¹ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ h_zero k
    rw [h_sum_zero]
    positivity

end SelectiveFDR

end Papers.arxiv_2307_09291
