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

public import Papers.arxiv_2307_09291.AsymptoticEquivBase

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Probability.StrongLaw

/-!
# Fixed-`m` Asymptotic Equivalence of WCS and Benjamini--Hochberg (Proposition 3.4(i))

Formalization of Section 3.3 Proposition 3.4(i) (`\label{prop:asymp_equiv}`,
`sec3_method.tex:234-245`) and its proof in Appendix C.3 (`appendix.tex:1320-1403`) of Jin and
Candès (`arXiv:2307.09291v1`), proved under standard Lean axioms:

1. **Deterministic finite-sample selection equivalence (`bh_eq_wcsAlg_of_score_sep`)**:
   whenever calibration scores have no ties with test threshold scores and each centered weighted
   calibration score sum at the Benjamini--Hochberg critical levels `q k / m` (`1 ≤ k ≤ m`) exceeds
   the weight bound `M` in absolute value, `bhRejectionSet` on the randomized weighted conformal
   p-values coincides identically with `wcsAlgFirstStepSet`, `wcsAlgDtmSet`, `wcsAlgHomoSet`, and
   `wcsAlgHeteSet`.
2. **Calibration concentration at nonzero BH levels**:
   combining the strong law of large numbers off critical quantiles with the Berry--Esseen normal
   approximation (`PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate`) when the target
   score CDF hits `q k / m`, `tendsto_measureReal_abs_weighted_score_sum_le` proves that the
   empirical score-separation event holds with probability tending to `1` as `n → ∞` without any
   plateau-free assumption on `cdf (Q.map (Function.uncurry V))`.
3. **Proposition 3.4(i) (`tendsto_prob_bh_eq_wcsAlgHomoSet_eq_firstStep`,
   `tendsto_prob_bh_eq_wcsAlgHeteSet_eq_firstStep`,
   `tendsto_prob_bh_eq_wcsAlgDtmSet_eq_firstStep`,
   `tendsto_prob_bh_eq_all_wcsAlg_fixed_m`)**:
   for any fixed `m`, `lim_{n → ∞} ℙ(ℛ_BH = ℛ = ℛ^{(1)}) = 1` for each
   `ℛ ∈ {ℛ_homo, ℛ_hete, ℛ_dtm}`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Statistics
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Deterministic finite-sample equivalence under empirical score separation -/

section DeterministicEquivalence

variable {𝒳 𝒴 : Type*}

private lemma weighted_ratio_le_iff_sum_lt_neg {n : ℕ} {w_cal v_cal : Fin (n + 1) → ℝ}
    (hw_cal : ∀ i, 0 < w_cal i) {M w₀ α v t : ℝ} (hw₀_nn : 0 ≤ w₀) (hw₀_le : w₀ ≤ M)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hsep : M < |∑ i : Fin (n + 1), w_cal i * ((if v_cal i < v then (1 : ℝ) else 0) - t)|) :
    ((∑ i : Fin (n + 1), if v_cal i < v then w_cal i else 0) + w₀ * α) /
        ((∑ i : Fin (n + 1), w_cal i) + w₀) ≤ t ↔
      (∑ i : Fin (n + 1), w_cal i * ((if v_cal i < v then (1 : ℝ) else 0) - t)) < -M := by
  have hW_pos : 0 < ∑ i : Fin (n + 1), w_cal i :=
    Finset.sum_pos (fun i _ ↦ hw_cal i) Finset.univ_nonempty
  have hden_pos : 0 < (∑ i : Fin (n + 1), w_cal i) + w₀ :=
    add_pos_of_pos_of_nonneg hW_pos hw₀_nn
  have hS_eq : (∑ i : Fin (n + 1), if v_cal i < v then w_cal i else 0) -
      t * (∑ i : Fin (n + 1), w_cal i) =
      ∑ i : Fin (n + 1), w_cal i * ((if v_cal i < v then (1 : ℝ) else 0) - t) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hta : |t - α| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hα.2], by linarith [ht.2, hα.1]⟩
  have hrhs_abs : |w₀ * (t - α)| ≤ M := by
    rw [abs_mul, abs_of_nonneg hw₀_nn]
    nlinarith
  obtain ⟨hrhs_lo, hrhs_hi⟩ := abs_le.mp hrhs_abs
  rw [div_le_iff₀ hden_pos]
  rcases lt_abs.mp hsep with hpos | hneg
  · constructor
    · intro hle
      linarith
    · intro hlt
      linarith
  · constructor
    · intro _
      linarith
    · intro _
      linarith

private lemma bhThreshold_mem_Icc_of_mem {m k : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hk : k ∈ Finset.Icc 1 m) :
    bhThreshold (Fin m) q k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bhThreshold_nonneg (Fin m) hq.1.le k,
    bhThreshold_le_one (Fin m) hq.2.le (by simpa using (Finset.mem_Icc.mp hk).2)⟩

/-- Deterministic finite-sample selection equivalence: when calibration scores do not tie with test
threshold scores and the centered weighted calibration sums at all BH grid levels `q k / m`
(`1 ≤ k ≤ m`) exceed `M` in absolute value, `bhRejectionSet` on the randomized weighted conformal
p-values coincides with `wcsAlgFirstStepSet` and all three second-step pruned WCS sets. -/
theorem bh_eq_wcsAlg_of_score_sep {n m : ℕ} {w : 𝒳 → ℝ} (hw_pos : ∀ x, 0 < w x)
    {M : ℝ} (hwM : ∀ x, w x ≤ M) (V : 𝒳 → 𝒴 → ℝ)
    (z_cal : Fin (n + 1) → 𝒳 × 𝒴) (x_test : Fin m → 𝒳) (c_test : Fin m → 𝒴)
    {u : Fin m → ℝ} (hu : ∀ l, u l ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h_notie : ∀ (l : Fin m) (i : Fin (n + 1)),
      V (z_cal i).1 (z_cal i).2 ≠ V (x_test l) (c_test l))
    (h_sep : ∀ (l : Fin m) (k : ℕ), k ∈ Finset.Icc 1 m →
      M < |∑ i : Fin (n + 1), w (z_cal i).1 *
        ((if V (z_cal i).1 (z_cal i).2 < V (x_test l) (c_test l) then (1 : ℝ) else 0) -
          bhThreshold (Fin m) q k)|) :
    let p_rand : Fin m → ℝ := fun l ↦
      randWeightedConformalPVal w V z_cal (x_test l) (c_test l) (u l)
    let R1 : Finset (Fin m) := wcsAlgFirstStepSet q w V z_cal x_test c_test
    bhRejectionSet q p_rand = R1 ∧
      wcsAlgDtmSet q w V z_cal x_test c_test = R1 ∧
      (∀ {ξ₀ : ℝ}, ξ₀ ≤ 1 → wcsAlgHomoSet q w V z_cal x_test c_test ξ₀ = R1) ∧
      (∀ {ξ : Fin m → ℝ}, (∀ j, ξ j ≤ 1) → wcsAlgHeteSet q w V z_cal x_test c_test ξ = R1) := by
  classical
  intro p_rand R1
  cases m with
  | zero =>
    refine ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  | succ m' =>
    let p_det : Fin (m' + 1) → ℝ := fun l ↦ weightedConformalPVal w V z_cal (x_test l) (c_test l)
    let S (l : Fin (m' + 1)) (k : ℕ) : ℝ :=
      ∑ i : Fin (n + 1), w (z_cal i).1 *
        ((if V (z_cal i).1 (z_cal i).2 < V (x_test l) (c_test l) then (1 : ℝ) else 0) -
          bhThreshold (Fin (m' + 1)) q k)
    have hp_rand_iff (l : Fin (m' + 1)) {k : ℕ} (hk : k ∈ Finset.Icc 1 (m' + 1)) :
        p_rand l ≤ bhThreshold (Fin (m' + 1)) q k ↔ S l k < -M := by
      dsimp only [p_rand]
      rw [randWeightedConformalPVal_def, randWeightedPValFromScores_def]
      have htie0 : (∑ i : Fin (n + 1),
          if V (z_cal i).1 (z_cal i).2 = V (x_test l) (c_test l) then w (z_cal i).1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (h_notie l i)
      rw [htie0, add_zero]
      exact weighted_ratio_le_iff_sum_lt_neg (fun i ↦ hw_pos (z_cal i).1)
        (hw_pos (x_test l)).le (hwM (x_test l)) (hu l) (bhThreshold_mem_Icc_of_mem hq hk)
        (h_sep l k hk)
    have hp_det_iff (l : Fin (m' + 1)) {k : ℕ} (hk : k ∈ Finset.Icc 1 (m' + 1)) :
        p_det l ≤ bhThreshold (Fin (m' + 1)) q k ↔ S l k < -M := by
      dsimp only [p_det]
      rw [weightedConformalPVal_def, weightedPValFromScores_def, ← mul_one (w (x_test l))]
      have hw_eq : w (x_test l) * 1 = w (x_test l) := mul_one _
      rw [show ((∑ i : Fin (n + 1), w (z_cal i).1) + w (x_test l) * 1) =
          (∑ i : Fin (n + 1), w (z_cal i).1) + w (x_test l) by rw [hw_eq]]
      exact weighted_ratio_le_iff_sum_lt_neg (fun i ↦ hw_pos (z_cal i).1)
        (hw_pos (x_test l)).le (hwM (x_test l)) ⟨zero_le_one, le_rfl⟩
        (bhThreshold_mem_Icc_of_mem hq hk) (h_sep l k hk)
    have hp_aux_iff (j l : Fin (m' + 1)) {k : ℕ} (hk : k ∈ Finset.Icc 1 (m' + 1)) :
        auxWeightedPVal w V z_cal (x_test j) (c_test j) (x_test l) (c_test l) ≤
          bhThreshold (Fin (m' + 1)) q k ↔ S l k < -M := by
      rw [auxWeightedPVal_def, auxWeightedPValFromScores_def]
      have hite_mul : (if V (x_test j) (c_test j) < V (x_test l) (c_test l)
            then w (x_test j) else 0) =
          w (x_test j) * (if V (x_test j) (c_test j) < V (x_test l) (c_test l)
            then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [hite_mul]
      exact weighted_ratio_le_iff_sum_lt_neg (fun i ↦ hw_pos (z_cal i).1)
        (hw_pos (x_test j)).le (hwM (x_test j))
        (by split_ifs <;> exact ⟨by norm_num, by norm_num⟩)
        (bhThreshold_mem_Icc_of_mem hq hk) (h_sep l k hk)
    have h_rand_det_iff (l : Fin (m' + 1)) {k : ℕ} (hk : k ∈ Finset.Icc 1 (m' + 1)) :
        p_rand l ≤ bhThreshold (Fin (m' + 1)) q k ↔ p_det l ≤ bhThreshold (Fin (m' + 1)) q k :=
      (hp_rand_iff l hk).trans (hp_det_iff l hk).symm
    have h_aux_det_iff (j l : Fin (m' + 1)) {k : ℕ} (hk : k ∈ Finset.Icc 1 (m' + 1)) :
        auxWeightedPVal w V z_cal (x_test j) (c_test j) (x_test l) (c_test l) ≤
          bhThreshold (Fin (m' + 1)) q k ↔ p_det l ≤ bhThreshold (Fin (m' + 1)) q k :=
      (hp_aux_iff j l hk).trans (hp_det_iff l hk).symm
    have h_count_eq : stepUpCount (bhThreshold (Fin (m' + 1)) q) p_rand =
        stepUpCount (bhThreshold (Fin (m' + 1)) q) p_det := by
      rw [stepUpCount_def, stepUpCount_def]
      refine Finset.sup_congr rfl fun k hk ↦ ?_
      have hk' : k ∈ Finset.Icc 1 (m' + 1) := by simpa using hk
      have hfilt : Finset.univ.filter (fun l ↦ p_rand l ≤ bhThreshold (Fin (m' + 1)) q k) =
          Finset.univ.filter (fun l ↦ p_det l ≤ bhThreshold (Fin (m' + 1)) q k) := by
        ext l; simp [h_rand_det_iff l hk']
      rw [hfilt]
    have h_bh_eq : bhRejectionSet q p_rand = bhRejectionSet q p_det := by
      rw [bhRejectionSet_def, bhRejectionSet_def, stepUpSet_def, stepUpSet_def, h_count_eq]
      split_ifs with hk0
      · rfl
      · have hk_mem : stepUpCount (bhThreshold (Fin (m' + 1)) q) p_det ∈
            Finset.Icc 1 (m' + 1) := by
          rw [Finset.mem_Icc]
          exact ⟨Nat.pos_of_ne_zero hk0,
            by simpa using stepUpCount_le_card (bhThreshold (Fin (m' + 1)) q) p_det⟩
        ext l
        simp [h_rand_det_iff l hk_mem]
    have h_loo_eq (j : Fin (m' + 1)) :
        wcsLOOCount q w V z_cal x_test c_test j =
          stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) p_det j := by
      rw [wcsLOOCount_eq_stepUpCount hq.1.le, stepUpCount_def, stepUpLeaveOneOutCount_def]
      refine Finset.sup_congr rfl fun k hk ↦ ?_
      have hk' : k ∈ Finset.Icc 1 (m' + 1) := by simpa using hk
      have hτ_nn : 0 ≤ bhThreshold (Fin (m' + 1)) q k :=
        bhThreshold_nonneg (Fin (m' + 1)) hq.1.le k
      have hfilt : (Finset.univ.filter fun l ↦
            auxWeightedPValVec w V z_cal x_test c_test j l ≤ bhThreshold (Fin (m' + 1)) q k) =
          insert j ((Finset.univ.erase j).filter fun l ↦
            p_det l ≤ bhThreshold (Fin (m' + 1)) q k) := by
        ext l
        by_cases hlj : l = j
        · subst hlj; simp [hτ_nn]
        · rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
          simp only [Finset.mem_univ, true_and, hlj, false_or, ne_eq, not_false_eq_true,
            auxWeightedPValVec_def, ↓reduceIte]
          exact h_aux_det_iff j l hk'
      rw [hfilt, Finset.card_insert_of_notMem (by simp), add_comm]
    have h_R1_eq_det : R1 = bhRejectionSet q p_det := by
      have hτ_mono : MonotoneOn (bhThreshold (Fin (m' + 1)) q)
          (Set.Icc 1 (Fintype.card (Fin (m' + 1)))) :=
        (monotone_bhThreshold (Fin (m' + 1)) hq.1.le).monotoneOn _
      ext j
      dsimp only [R1]
      rw [wcsAlgFirstStepSet_def, mem_wcsFirstStepSet_iff, wcsThreshold_eq_bhThreshold,
        h_loo_eq j, bhRejectionSet_def, mem_stepUpSet_iff_le_stepUpLeaveOneOutCount hτ_mono]
    have h_dtm_eq : wcsAlgDtmSet q w V z_cal x_test c_test = R1 := by
      refine Finset.Subset.antisymm (wcsAlgDtmSet_subset_wcsAlgFirstStepSet _ _ _ _ _ _) ?_
      intro j₀ hj₀
      have hτ_mono : MonotoneOn (bhThreshold (Fin (m' + 1)) q)
          (Set.Icc 1 (Fintype.card (Fin (m' + 1)))) :=
        (monotone_bhThreshold (Fin (m' + 1)) hq.1.le).monotoneOn _
      set r := #R1
      have hr_ge : 1 ≤ r := Finset.card_pos.mpr ⟨j₀, hj₀⟩
      have hr_le : r ≤ Fintype.card (Fin (m' + 1)) := Finset.card_le_univ R1
      have hloo_eq_r : ∀ j ∈ R1, wcsLOOCount q w V z_cal x_test c_test j = r := by
        intro j hj
        have hj_det : j ∈ stepUpSet (bhThreshold (Fin (m' + 1)) q) p_det := by
          rw [← bhRejectionSet_def, ← h_R1_eq_det]; exact hj
        have hcard_det : #(stepUpSet (bhThreshold (Fin (m' + 1)) q) p_det) = r := by
          rw [← bhRejectionSet_def, ← h_R1_eq_det]
        have hmem_iff := (mem_stepUpSet_and_card_eq_iff hτ_mono p_det hr_ge hr_le).mp
          ⟨hj_det, hcard_det⟩
        rw [h_loo_eq j, hmem_iff.2]
      have hr_le_dtm : r ≤ wcsDtmCount q p_det (wcsLOOCount q w V z_cal x_test c_test) := by
        rw [wcsDtmCount_def, wcsHomoCount_def, wcsHeteCount_def]
        refine le_stepUpCount_of_le_card_filter idThreshold _ hr_ge hr_le ?_
        refine Finset.card_le_card fun j hj ↦ ?_
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        rw [idThreshold_def, wcsEffectiveScore_le_natCast_iff _ _ _ _ _ hr_le]
        have hj_first : p_det j ≤ wcsThreshold q (wcsLOOCount q w V z_cal x_test c_test) j := by
          have hj' := hj
          dsimp only [R1] at hj'
          rwa [wcsAlgFirstStepSet_def, mem_wcsFirstStepSet_iff] at hj'
        exact ⟨hj_first, by rw [one_mul, hloo_eq_r j hj]⟩
      rw [wcsAlgDtmSet_def, mem_wcsDtmSet_iff]
      have hj₀_first : p_det j₀ ≤ wcsThreshold q (wcsLOOCount q w V z_cal x_test c_test) j₀ := by
        have hj₀' := hj₀
        dsimp only [R1] at hj₀'
        rwa [wcsAlgFirstStepSet_def, mem_wcsFirstStepSet_iff] at hj₀'
      exact ⟨lt_of_lt_of_le Nat.zero_lt_one (hr_ge.trans hr_le_dtm), hj₀_first,
        by rw [hloo_eq_r j₀ hj₀]; exact Nat.cast_le.mpr hr_le_dtm⟩
    refine ⟨h_bh_eq.trans h_R1_eq_det.symm, h_dtm_eq, fun {ξ₀} hξ₀ ↦ ?_, fun {ξ} hξ ↦ ?_⟩
    · exact Finset.Subset.antisymm (wcsAlgHomoSet_subset_wcsAlgFirstStepSet _ _ _ _ _ _ _)
        (h_dtm_eq ▸ wcsAlgDtmSet_subset_wcsAlgHomoSet _ _ _ _ _ _ hξ₀)
    · exact Finset.Subset.antisymm (wcsAlgHeteSet_subset_wcsAlgFirstStepSet _ _ _ _ _ _ _)
        (h_dtm_eq ▸ wcsAlgDtmSet_subset_wcsAlgHeteSet _ _ _ _ _ _ hξ)

end DeterministicEquivalence

/-! ### Section 2: Calibration score-sum concentration at nonzero BH levels -/

section CalibrationConcentration

variable {𝒳 𝒴 Ω_cal : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω_cal]

private lemma continuous_cdf_stdNormal : Continuous (cdf (gaussianReal 0 1)) := by
  have hno : NullSingletonClass (gaussianReal 0 1) := ⟨fun x ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (measurableSet_singleton x)]
    simp⟩
  exact Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)

private lemma tendsto_inv_sqrt_nat_mul_pos {σ2 : ℝ} (hσ2 : 0 < σ2) :
    Tendsto (fun n : ℕ ↦ (√(((n + 1 : ℕ) : ℝ) * σ2))⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (σ2 * ε ^ 2))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * σ2 := by positivity
  have hsq_pos : 0 < √(((n + 1 : ℕ) : ℝ) * σ2) := Real.sqrt_pos.mpr hn_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hsq_pos), inv_lt_iff_one_lt_mul₀ hsq_pos]
  have hN_le : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
  have h1_lt : 1 / ε ^ 2 < ((n + 1 : ℕ) : ℝ) * σ2 := by
    have hmul := mul_lt_mul_of_pos_right (hN.trans hN_le) hσ2
    have hdiv : 1 / (σ2 * ε ^ 2) * σ2 = 1 / ε ^ 2 := by
      field_simp [hσ2.ne', hε.ne']
    linarith
  have h_inv_lt : ε⁻¹ < √(((n + 1 : ℕ) : ℝ) * σ2) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    simpa [inv_pow, one_div] using h1_lt
  exact (mul_lt_mul_of_pos_left h_inv_lt hε).trans_eq' (mul_inv_cancel₀ hε.ne')

/-- Concentration of centered weighted calibration score sums away from bounded intervals `[-M, M]`
at any fixed score `v : ℝ` and threshold `t ∈ (0, 1)`, proved via the strong law when
`Q {V < v} ≠ t` and the Berry--Esseen rate when `Q {V < v} = t`. -/
theorem tendsto_measureReal_abs_weighted_score_sum_le
    {μ_cal : Measure Ω_cal} [IsProbabilityMeasure μ_cal]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : ℕ → Ω_cal → 𝒳 × 𝒴} (hZ_meas : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ_cal.map (Z_cal i) = P) (hZ_indep : iIndepFun Z_cal μ_cal)
    (v : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ μ_cal.real {ω |
        |∑ i : Fin (n + 1), w (Z_cal i ω).1 *
          ((if V (Z_cal i ω).1 (Z_cal i ω).2 < v then (1 : ℝ) else 0) - t)| ≤ M})
      atTop (𝓝 0) := by
  have hQ_prob : IsProbabilityMeasure Q := h.isProbabilityMeasure_right
  let A : Set (𝒳 × 𝒴) := {z | V z.1 z.2 < v}
  have hA_meas : MeasurableSet A := measurableSet_lt hV measurable_const
  let g : 𝒳 × 𝒴 → ℝ := fun z ↦ w z.1 * ((if V z.1 z.2 < v then (1 : ℝ) else 0) - t)
  have hg_meas : Measurable g :=
    (h.measurable_weight.comp measurable_fst).mul
      ((Measurable.ite hA_meas measurable_const measurable_const).sub measurable_const)
  have hg_bdd (z : 𝒳 × 𝒴) : |g z| ≤ M := by
    dsimp only [g]
    rw [abs_mul, abs_of_nonneg (h.weight_nonneg z.1)]
    have h1 : |(if V z.1 z.2 < v then (1 : ℝ) else 0) - t| ≤ 1 := by
      split_ifs <;> exact abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    nlinarith [hwM z.1, h.weight_nonneg z.1]
  let X : ℕ → Ω_cal → ℝ := fun j ω ↦ g (Z_cal j ω)
  have hX_meas (j : ℕ) : Measurable (X j) := hg_meas.comp (hZ_meas j)
  have hX_bdd (j : ℕ) (ω : Ω_cal) : |X j ω| ≤ M := hg_bdd (Z_cal j ω)
  have hX_int (j : ℕ) : Integrable (X j) μ_cal :=
    Integrable.of_bound (hX_meas j).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hX_bdd j ω)
  have hX_ident (j : ℕ) : IdentDistrib (X j) (X 0) μ_cal μ_cal :=
    ⟨(hX_meas j).aemeasurable, (hX_meas 0).aemeasurable, by
      change μ_cal.map (g ∘ Z_cal j) = μ_cal.map (g ∘ Z_cal 0)
      rw [← Measure.map_map hg_meas (hZ_meas j), ← Measure.map_map hg_meas (hZ_meas 0),
        hZ_map j, hZ_map 0]⟩
  have hX_indep : iIndepFun X μ_cal := hZ_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂μ_cal = Q.real A - t := by
    have hmap_int : ∫ ω, X j ω ∂μ_cal = ∫ z, g z ∂P := by
      dsimp only [X]
      rw [← integral_map (hZ_meas j).aemeasurable hg_meas.aestronglyMeasurable, hZ_map j]
    rw [hmap_int]
    have hQ_eq := (h.integral_eq fun z : 𝒳 × 𝒴 ↦
      (if V z.1 z.2 < v then (1 : ℝ) else 0) - t).symm
    dsimp only [g]
    rw [hQ_eq]
    have hite_ind : (fun z : 𝒳 × 𝒴 ↦ (if V z.1 z.2 < v then (1 : ℝ) else 0) - t) =
        fun z ↦ A.indicator (fun _ ↦ (1 : ℝ)) z - t := by
      ext z
      by_cases hz : z ∈ A
      · have hlt : V z.1 z.2 < v := hz
        simp [hz, hlt]
      · have hnlt : ¬ V z.1 z.2 < v := hz
        simp [hz, hnlt]
    rw [hite_ind, integral_sub ((integrable_const (1 : ℝ)).indicator hA_meas) (integrable_const t),
      integral_indicator_const _ hA_meas, integral_const, probReal_univ, smul_eq_mul, mul_one,
      one_smul]
  have h_fin_eq_range (n : ℕ) (ω : Ω_cal) :
      (∑ i : Fin (n + 1), w (Z_cal i ω).1 *
        ((if V (Z_cal i ω).1 (Z_cal i ω).2 < v then (1 : ℝ) else 0) - t)) =
      ∑ j ∈ Finset.range (n + 1), X j ω :=
    Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) (n + 1)
  simp_rw [h_fin_eq_range]
  by_cases hQt : Q.real A = t
  · have hmean0 (j : ℕ) : ∫ ω, X j ω ∂μ_cal = 0 := by rw [hX_mean j, hQt, sub_self]
    have hint3 (j : ℕ) : Integrable (fun ω ↦ |X j ω| ^ 3) μ_cal :=
      Integrable.of_bound ((continuous_abs.pow 3).measurable.comp (hX_meas j)).aestronglyMeasurable
        (M ^ 3) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd j ω) 3)
    have hint3_le (j : ℕ) : ∫ ω, |X j ω| ^ 3 ∂μ_cal ≤ M ^ 3 := by
      calc
        ∫ ω, |X j ω| ^ 3 ∂μ_cal ≤ ∫ _, M ^ 3 ∂μ_cal :=
          integral_mono (hint3 j) (integrable_const (M ^ 3)) fun ω ↦
            pow_le_pow_left₀ (abs_nonneg _) (hX_bdd j ω) 3
        _ = M ^ 3 := by simp
    set c : ℝ := 2 * t * (1 - t)
    have hc_pos : 0 < c := by
      have ht_pos : 0 < t := ht.1
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      dsimp only [c]
      positivity
    have h_abs_int : ∫ ω, |X 0 ω| ∂μ_cal = c := by
      have habs_g (z : 𝒳 × 𝒴) :
          |g z| = w z.1 * |(if V z.1 z.2 < v then (1 : ℝ) else 0) - t| := by
        dsimp only [g]
        rw [abs_mul, abs_of_nonneg (h.weight_nonneg z.1)]
      have hmap_abs : ∫ ω, |X 0 ω| ∂μ_cal = ∫ z, |g z| ∂P := by
        dsimp only [X]
        rw [← integral_map (hZ_meas 0).aemeasurable (f := fun z ↦ |g z|)
          (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable, hZ_map 0]
      rw [hmap_abs]
      simp_rw [habs_g]
      rw [← h.integral_eq]
      have h_decomp : (fun z : 𝒳 × 𝒴 ↦ |(if V z.1 z.2 < v then (1 : ℝ) else 0) - t|) =
          fun z ↦ A.indicator (fun _ ↦ 1 - t) z + Aᶜ.indicator (fun _ ↦ t) z := by
        ext z
        by_cases hz : z ∈ A
        · have hlt : V z.1 z.2 < v := hz
          have hnot : z ∉ Aᶜ := fun hc' ↦ hc' hz
          simp only [hlt, ↓reduceIte, indicator_of_mem hz, indicator_of_notMem hnot, add_zero]
          exact abs_of_pos (sub_pos.mpr ht.2)
        · have hnlt : ¬ V z.1 z.2 < v := hz
          have hmemc : z ∈ Aᶜ := hz
          simp only [hnlt, ↓reduceIte, zero_sub, indicator_of_notMem hz, indicator_of_mem hmemc,
            zero_add, abs_neg]
          exact abs_of_pos ht.1
      rw [h_decomp, integral_add ((integrable_const (1 - t)).indicator hA_meas)
          ((integrable_const t).indicator hA_meas.compl),
        integral_indicator_const _ hA_meas, integral_indicator_const _ hA_meas.compl,
        smul_eq_mul, smul_eq_mul]
      have hAc : Q.real Aᶜ = 1 - Q.real A := by
        have hu := measureReal_union (μ := Q) disjoint_compl_right hA_meas.compl
        rw [Set.union_compl_self, probReal_univ] at hu
        linarith
      rw [hAc, hQt]
      dsimp only [c]
      ring
    set σ2 : ℝ := ∫ ω, X 0 ω ^ 2 ∂μ_cal
    have hX_sq_int (j : ℕ) : Integrable (fun ω ↦ X j ω ^ 2) μ_cal :=
      Integrable.of_bound (((measurable_id.pow_const 2).comp (hX_meas j)).aestronglyMeasurable)
        (M ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd j ω) 2)
    have hσ2_pos : 0 < σ2 := by
      have h_nonneg : 0 ≤ ∫ ω, (|X 0 ω| - c) ^ 2 ∂μ_cal :=
        integral_nonneg fun ω ↦ sq_nonneg _
      have h_expand : (fun ω ↦ (|X 0 ω| - c) ^ 2) =
          fun ω ↦ (X 0 ω ^ 2 - 2 * c * |X 0 ω|) + c ^ 2 := by
        ext ω
        linarith [sq_abs (X 0 ω), sub_sq |X 0 ω| c]
      have habs_int : Integrable (fun ω ↦ |X 0 ω|) μ_cal := (hX_int 0).abs
      rw [h_expand, integral_add (f := fun ω ↦ X 0 ω ^ 2 - 2 * c * |X 0 ω|)
          (g := fun _ ↦ c ^ 2) ((hX_sq_int 0).sub (habs_int.const_mul (2 * c)))
          (integrable_const (c ^ 2)),
        integral_sub (f := fun ω ↦ X 0 ω ^ 2) (g := fun ω ↦ 2 * c * |X 0 ω|)
          (hX_sq_int 0) (habs_int.const_mul (2 * c)),
        integral_const_mul, integral_const, probReal_univ, one_smul, h_abs_int] at h_nonneg
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
      have hσ2_def : ∫ ω, X 0 ω ^ 2 ∂μ_cal = σ2 := rfl
      rw [hσ2_def] at h_nonneg
      nlinarith
    have hX_sq_eq (j : ℕ) : ∫ ω, X j ω ^ 2 ∂μ_cal = σ2 := by
      simpa only [Function.comp_apply] using
        ((hX_ident j).comp (u := fun y : ℝ ↦ y ^ 2) (measurable_id.pow_const 2)).integral_eq
    let B (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), ∫ ω, X j ω ^ 2 ∂μ_cal
    have hB_eq (n : ℕ) : B n = ((n + 1 : ℕ) : ℝ) * σ2 := by
      dsimp only [B]
      simp_rw [hX_sq_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hB_pos (n : ℕ) : 0 < B n := by rw [hB_eq n]; positivity
    let x₁ (n : ℕ) : ℝ := (√(B n))⁻¹ * M
    let x₂ (n : ℕ) : ℝ := (√(B n))⁻¹ * (-2 * M)
    let upper (n : ℕ) : ℝ :=
      (cdf (gaussianReal 0 1) (x₁ n) - cdf (gaussianReal 0 1) (x₂ n)) +
        54 * M ^ 3 / σ2 * (√(((n + 1 : ℕ) : ℝ) * σ2))⁻¹
    have h_inv_tendsto : Tendsto (fun n : ℕ ↦ (√(B n))⁻¹) atTop (𝓝 0) := by
      simp_rw [hB_eq]
      exact tendsto_inv_sqrt_nat_mul_pos hσ2_pos
    have hx₁_tendsto : Tendsto x₁ atTop (𝓝 0) := by
      simpa only [zero_mul] using h_inv_tendsto.mul_const M
    have hx₂_tendsto : Tendsto x₂ atTop (𝓝 0) := by
      simpa only [zero_mul] using h_inv_tendsto.mul_const (-2 * M)
    have h_upper_tendsto : Tendsto upper atTop (𝓝 0) := by
      have hcdf1 : Tendsto (fun n ↦ cdf (gaussianReal 0 1) (x₁ n)) atTop
          (𝓝 (cdf (gaussianReal 0 1) 0)) :=
        continuous_cdf_stdNormal.continuousAt.tendsto.comp hx₁_tendsto
      have hcdf2 : Tendsto (fun n ↦ cdf (gaussianReal 0 1) (x₂ n)) atTop
          (𝓝 (cdf (gaussianReal 0 1) 0)) :=
        continuous_cdf_stdNormal.continuousAt.tendsto.comp hx₂_tendsto
      have hdiff : Tendsto (fun n ↦ cdf (gaussianReal 0 1) (x₁ n) -
          cdf (gaussianReal 0 1) (x₂ n)) atTop (𝓝 0) := by
        simpa only [sub_self] using hcdf1.sub hcdf2
      have herr : Tendsto (fun n : ℕ ↦ 54 * M ^ 3 / σ2 *
          (√(((n + 1 : ℕ) : ℝ) * σ2))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_inv_sqrt_nat_mul_pos hσ2_pos).const_mul _
      simpa only [upper, add_zero] using hdiff.add herr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper_tendsto
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hsqrt_pos : 0 < √(B n) := Real.sqrt_pos.mpr (hB_pos n)
    let E₁ : Set Ω_cal := {ω | (√(B n))⁻¹ * (∑ j ∈ Finset.range (n + 1), X j ω) ≤ x₁ n}
    let E₂ : Set Ω_cal := {ω | (√(B n))⁻¹ * (∑ j ∈ Finset.range (n + 1), X j ω) ≤ x₂ n}
    have hS_meas : Measurable fun ω ↦ (√(B n))⁻¹ * ∑ j ∈ Finset.range (n + 1), X j ω :=
      measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ hX_meas j)
    have hE₁_meas : MeasurableSet E₁ := measurableSet_le hS_meas measurable_const
    have hE₂_meas : MeasurableSet E₂ := measurableSet_le hS_meas measurable_const
    have hE₂_sub_E₁ : E₂ ⊆ E₁ := fun ω hω ↦ hω.trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hsqrt_pos.le))
    have h_target_sub : {ω | |∑ j ∈ Finset.range (n + 1), X j ω| ≤ M} ⊆ E₁ \ E₂ := by
      intro ω hω
      have hω_abs : |∑ j ∈ Finset.range (n + 1), X j ω| ≤ M := hω
      obtain ⟨hlo, hhi⟩ := abs_le.mp hω_abs
      refine ⟨mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hsqrt_pos.le), fun hle2 ↦ ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hle2 hsqrt_pos.le
      dsimp only [x₂] at hmul
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul, one_mul] at hmul
      linarith
    have h_diff_real : μ_cal.real (E₁ \ E₂) = μ_cal.real E₁ - μ_cal.real E₂ := by
      have hunion : E₂ ∪ (E₁ \ E₂) = E₁ := Set.union_sdiff_cancel hE₂_sub_E₁
      have hdisj : Disjoint E₂ (E₁ \ E₂) := disjoint_sdiff_self_right
      have hadd := measureReal_union (μ := μ_cal) hdisj (hE₁_meas.diff hE₂_meas)
      rw [hunion] at hadd
      linarith
    have h_sSup_be := ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
      (P := μ_cal) (n := n + 1) (X := X) (fun j _ ↦ (hX_meas j).aemeasurable)
      (hX_indep.restrict (Finset.range (n + 1))) (fun j _ ↦ hint3 j) (fun j _ ↦ hmean0 j)
      (hB_pos n)
    have h_bdd_be : BddAbove (Set.range fun x : ℝ ↦
        |μ_cal.real {ω | (√(B n))⁻¹ * ∑ j ∈ Finset.range (n + 1), X j ω ≤ x} -
          cdf (gaussianReal 0 1) x|) := ⟨1, by
      rintro _ ⟨x, rfl⟩
      dsimp only
      have hm0 : 0 ≤ μ_cal.real {ω | (√(B n))⁻¹ * ∑ j ∈ Finset.range (n + 1), X j ω ≤ x} :=
        measureReal_nonneg
      have hm1 : μ_cal.real {ω | (√(B n))⁻¹ * ∑ j ∈ Finset.range (n + 1), X j ω ≤ x} ≤ 1 :=
        measureReal_le_one
      exact abs_le.mpr ⟨by linarith [cdf_le_one (gaussianReal 0 1) x],
        by linarith [cdf_nonneg (gaussianReal 0 1) x]⟩⟩
    have hbe1 : |μ_cal.real E₁ - cdf (gaussianReal 0 1) (x₁ n)| ≤
        27 * (∑ j ∈ Finset.range (n + 1), ∫ ω, |X j ω| ^ 3 ∂μ_cal) / (√(B n)) ^ 3 :=
      (le_csSup h_bdd_be ⟨x₁ n, rfl⟩).trans h_sSup_be
    have hbe2 : |μ_cal.real E₂ - cdf (gaussianReal 0 1) (x₂ n)| ≤
        27 * (∑ j ∈ Finset.range (n + 1), ∫ ω, |X j ω| ^ 3 ∂μ_cal) / (√(B n)) ^ 3 :=
      (le_csSup h_bdd_be ⟨x₂ n, rfl⟩).trans h_sSup_be
    have hcube_sum : (∑ j ∈ Finset.range (n + 1), ∫ ω, |X j ω| ^ 3 ∂μ_cal) ≤
        ((n + 1 : ℕ) : ℝ) * M ^ 3 := by
      calc
        (∑ j ∈ Finset.range (n + 1), ∫ ω, |X j ω| ^ 3 ∂μ_cal)
          ≤ ∑ _ ∈ Finset.range (n + 1), M ^ 3 := Finset.sum_le_sum fun j _ ↦ hint3_le j
        _ = ((n + 1 : ℕ) : ℝ) * M ^ 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have herr_bound : 2 * (27 * (∑ j ∈ Finset.range (n + 1), ∫ ω, |X j ω| ^ 3 ∂μ_cal) /
        (√(B n)) ^ 3) ≤ 54 * M ^ 3 / σ2 * (√(((n + 1 : ℕ) : ℝ) * σ2))⁻¹ := by
      have hpow3 : (√(B n)) ^ 3 = B n * √(B n) := by
        calc
          (√(B n)) ^ 3 = (√(B n)) ^ 2 * √(B n) := by ring
          _ = B n * √(B n) := by rw [Real.sq_sqrt (hB_pos n).le]
      have hle1 : 2 * (27 * (∑ j ∈ Finset.range (n + 1), ∫ ω, |X j ω| ^ 3 ∂μ_cal) / (√(B n)) ^ 3) ≤
          2 * (27 * (((n + 1 : ℕ) : ℝ) * M ^ 3) / (√(B n)) ^ 3) := by
        gcongr
      refine hle1.trans_eq ?_
      rw [hpow3, hB_eq n]
      have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsq_ne : √(((n + 1 : ℕ) : ℝ) * σ2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hn_ne, hσ2_pos.ne', hsq_ne]
      ring
    have hsub_le := (measureReal_mono h_target_sub).trans_eq h_diff_real
    dsimp only [upper]
    linarith [(abs_le.mp hbe1).2, (abs_le.mp hbe2).1]
  · set μ0 : ℝ := Q.real A - t
    have hμ0_ne : μ0 ≠ 0 := sub_ne_zero.mpr hQt
    have hμ0_pos : 0 < |μ0| := abs_pos.mpr hμ0_ne
    have hslln := strong_law_ae_real X (hX_int 0)
      (fun i j hij ↦ hX_indep.indepFun hij) hX_ident
    have hmean_eq : μ_cal[X 0] = μ0 := hX_mean 0
    rw [hmean_eq] at hslln
    let indFun (n : ℕ) : Ω_cal → ℝ :=
      {ω | |∑ j ∈ Finset.range (n + 1), X j ω| ≤ M}.indicator 1
    have hind_meas (n : ℕ) : Measurable (indFun n) := by
      refine measurable_const.indicator ?_
      exact measurableSet_le
        (continuous_abs.measurable.comp
          (Finset.measurable_fun_sum _ fun j _ ↦ hX_meas j)) measurable_const
    have hind_ae_zero : ∀ᵐ ω ∂μ_cal, Tendsto (fun n ↦ indFun n ω) atTop (𝓝 0) := by
      filter_upwards [hslln] with ω hω
      have h_shift := hω.comp (tendsto_add_atTop_nat 1)
      have hev1 := h_shift.eventually (Metric.ball_mem_nhds μ0 (half_pos hμ0_pos))
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / |μ0|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev1, Filter.eventually_ge_atTop N] with n hn_ball hn_ge
      dsimp only [Function.comp_apply] at hn_ball
      rw [Real.dist_eq] at hn_ball
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h_avg_gt : |μ0| / 2 < |(∑ j ∈ Finset.range (n + 1), X j ω) / ((n + 1 : ℕ) : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub μ0
          ((∑ j ∈ Finset.range (n + 1), X j ω) / ((n + 1 : ℕ) : ℝ))
        have hsymm : |μ0 - (∑ j ∈ Finset.range (n + 1), X j ω) / ((n + 1 : ℕ) : ℝ)| =
            |(∑ j ∈ Finset.range (n + 1), X j ω) / ((n + 1 : ℕ) : ℝ) - μ0| := abs_sub_comm _ _
        linarith
      have h_sum_gt : ((n + 1 : ℕ) : ℝ) * (|μ0| / 2) < |∑ j ∈ Finset.range (n + 1), X j ω| := by
        rw [abs_div, abs_of_pos hn_pos, lt_div_iff₀ hn_pos] at h_avg_gt
        linarith
      have hM_lt : M < ((n + 1 : ℕ) : ℝ) * (|μ0| / 2) := by
        have hN_lt : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn_ge
        have hmul := mul_lt_mul_of_pos_right (hN.trans hN_lt) (half_pos hμ0_pos)
        have hsimp : 2 * M / |μ0| * (|μ0| / 2) = M := by field_simp [hμ0_pos.ne']
        linarith
      have hnot : ω ∉ {ω' | |∑ j ∈ Finset.range (n + 1), X j ω'| ≤ M} :=
        not_le.mpr (hM_lt.trans h_sum_gt)
      exact (indicator_of_notMem hnot _).symm
    have h_int_tendsto : Tendsto (fun n ↦ ∫ ω, indFun n ω ∂μ_cal) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hind_meas n).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ ae_of_all _ fun ω ↦ by
          dsimp only [indFun]
          by_cases hω : ω ∈ {ω' | |∑ j ∈ Finset.range (n + 1), X j ω'| ≤ M}
          · simp [hω]
          · simp [hω])
        hind_ae_zero
    refine h_int_tendsto.congr fun n ↦ ?_
    exact integral_indicator_one (measurableSet_le
      (continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun j _ ↦ hX_meas j))
      measurable_const)

end CalibrationConcentration

/-! ### Section 3: Proposition 3.4(i) — Fixed-`m` Asymptotic Equivalence -/

section FixedMProposition34

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

private lemma iIndepFun_coord_of_map {μ : Measure Ω}
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_meas : ∀ i, Measurable (Z_cal i))
    (hZ_indep : iIndepFun Z_cal μ) :
    iIndepFun (fun (i : ℕ) (z : ℕ → 𝒳 × 𝒴) ↦ z i) (μ.map fun ω i ↦ Z_cal i ω) := by
  have hΦ_meas : Measurable fun ω : Ω ↦ fun i : ℕ ↦ Z_cal i ω :=
    measurable_pi_iff.mpr hZ_meas
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h_inter_meas : MeasurableSet (⋂ i ∈ S, (fun z : ℕ → 𝒳 × 𝒴 ↦ z i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦
      (hsets i hi).preimage (measurable_pi_apply i)
  rw [Measure.map_apply hΦ_meas h_inter_meas]
  have hpre : (fun ω : Ω ↦ fun i : ℕ ↦ Z_cal i ω) ⁻¹'
      (⋂ i ∈ S, (fun z : ℕ → 𝒳 × 𝒴 ↦ z i) ⁻¹' sets i) =
      ⋂ i ∈ S, Z_cal i ⁻¹' sets i := by
    ext ω; simp
  rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hZ_indep) S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.map_apply hΦ_meas ((hsets i hi).preimage (measurable_pi_apply i))]
  rfl

private lemma measure_exists_cal_tie_eq_zero {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (P.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_meas : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    {v_test : Ω → ℝ} (hv_meas : Measurable v_test)
    (hindep : IndepFun (fun ω i ↦ Z_cal i ω) v_test μ) :
    μ {ω | ∃ i : Fin (n + 1), V (Z_cal i ω).1 (Z_cal i ω).2 = v_test ω} = 0 := by
  have h_union : {ω | ∃ i : Fin (n + 1), V (Z_cal i ω).1 (Z_cal i ω).2 = v_test ω} =
      ⋃ i : Fin (n + 1), {ω | V (Z_cal i ω).1 (Z_cal i ω).2 = v_test ω} := by
    ext ω; simp
  rw [h_union]
  refine measure_iUnion_null_iff.mpr fun i ↦ ?_
  have hind_i : IndepFun (fun ω ↦ V (Z_cal i ω).1 (Z_cal i ω).2) v_test μ :=
    hindep.comp (hV.comp (measurable_pi_apply (i : ℕ))) measurable_id
  have hV_i_meas : Measurable fun ω ↦ V (Z_cal i ω).1 (Z_cal i ω).2 := hV.comp (hZ_meas i)
  have hmap_i : μ.map (fun ω ↦ V (Z_cal i ω).1 (Z_cal i ω).2) = P.map (Function.uncurry V) := by
    have hcomp : (fun ω ↦ V (Z_cal i ω).1 (Z_cal i ω).2) = Function.uncurry V ∘ Z_cal i := rfl
    rw [hcomp, ← Measure.map_map hV (hZ_meas i), hZ_map i]
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun
    measurable_fst measurable_snd
  have hmap_prod : μ.map (fun ω ↦ (V (Z_cal i ω).1 (Z_cal i ω).2, v_test ω)) =
      (P.map (Function.uncurry V)).prod (μ.map v_test) := by
    rw [← hmap_i]
    exact (indepFun_iff_map_prod_eq_prod_map_map hV_i_meas.aemeasurable hv_meas.aemeasurable).mp
      hind_i
  have hpre : {ω | V (Z_cal i ω).1 (Z_cal i ω).2 = v_test ω} =
      (fun ω ↦ (V (Z_cal i ω).1 (Z_cal i ω).2, v_test ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  have hprob_v : IsProbabilityMeasure (μ.map v_test) :=
    (Measure.isProbabilityMeasure_map_iff hv_meas.aemeasurable).mpr inferInstance
  have hprob_PV : IsProbabilityMeasure (P.map (Function.uncurry V)) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  rw [hpre, ← Measure.map_apply (hV_i_meas.prodMk hv_meas) hdiag_meas, hmap_prod,
    Measure.prod_apply_symm hdiag_meas]
  have hzero (v : ℝ) : (P.map (Function.uncurry V)) ((Prod.mk · v) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) =
      0 := by
    have hsing : ((Prod.mk · v) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {v} := by ext x; simp
    rw [hsing]
    exact measure_singleton v
  simp_rw [hzero, lintegral_zero]

private lemma tendsto_measureReal_cal_test_sep_fail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_meas : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P) (hZ_indep : iIndepFun Z_cal μ)
    {v_test : Ω → ℝ} (hv_meas : Measurable v_test)
    (hindep : IndepFun (fun ω i ↦ Z_cal i ω) v_test μ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ μ.real {ω |
        |∑ i : Fin (n + 1), w (Z_cal i ω).1 *
          ((if V (Z_cal i ω).1 (Z_cal i ω).2 < v_test ω then (1 : ℝ) else 0) - t)| ≤ M})
      atTop (𝓝 0) := by
  let Φ_cal : Ω → ℕ → 𝒳 × 𝒴 := fun ω i ↦ Z_cal i ω
  have hΦ_meas : Measurable Φ_cal := measurable_pi_iff.mpr hZ_meas
  let μ_cal : Measure (ℕ → 𝒳 × 𝒴) := μ.map Φ_cal
  let μ_v : Measure ℝ := μ.map v_test
  have hμ_cal_prob : IsProbabilityMeasure μ_cal :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  have hμ_v_prob : IsProbabilityMeasure μ_v :=
    (Measure.isProbabilityMeasure_map_iff hv_meas.aemeasurable).mpr inferInstance
  have hcoord_meas (i : ℕ) : Measurable fun z : ℕ → 𝒳 × 𝒴 ↦ z i := measurable_pi_apply i
  have hcoord_map (i : ℕ) : μ_cal.map (fun z : ℕ → 𝒳 × 𝒴 ↦ z i) = P := by
    dsimp only [μ_cal]
    rw [Measure.map_map (hcoord_meas i) hΦ_meas]
    exact hZ_map i
  have hcoord_indep : iIndepFun (fun (i : ℕ) (z : ℕ → 𝒳 × 𝒴) ↦ z i) μ_cal :=
    iIndepFun_coord_of_map hZ_meas hZ_indep
  let Bad (n : ℕ) : Set ((ℕ → 𝒳 × 𝒴) × ℝ) :=
    {p | |∑ i : Fin (n + 1), w (p.1 i).1 *
      ((if V (p.1 i).1 (p.1 i).2 < p.2 then (1 : ℝ) else 0) - t)| ≤ M}
  have hBad_meas (n : ℕ) : MeasurableSet (Bad n) := by
    refine measurableSet_le (continuous_abs.measurable.comp
      (Finset.measurable_fun_sum _ fun i _ ↦ ?_)) measurable_const
    have hw_i : Measurable fun p : (ℕ → 𝒳 × 𝒴) × ℝ ↦ w (p.1 i).1 :=
      h.measurable_weight.comp (measurable_fst.comp ((measurable_pi_apply (i : ℕ)).comp
        measurable_fst))
    have hV_i : Measurable fun p : (ℕ → 𝒳 × 𝒴) × ℝ ↦ V (p.1 i).1 (p.1 i).2 :=
      hV.comp ((measurable_pi_apply (i : ℕ)).comp measurable_fst)
    exact hw_i.mul ((Measurable.ite (measurableSet_lt hV_i measurable_snd)
      measurable_const measurable_const).sub measurable_const)
  let f (n : ℕ) (v : ℝ) : ℝ := μ_cal.real {z | (z, v) ∈ Bad n}
  have hf_meas (n : ℕ) : Measurable (f n) := by
    have h_ind_meas : Measurable ((Bad n).indicator (1 : (ℕ → 𝒳 × 𝒴) × ℝ → ℝ)) :=
      measurable_const.indicator (hBad_meas n)
    have h_eq : f n = fun v ↦ ∫ z, (Bad n).indicator (1 : (ℕ → 𝒳 × 𝒴) × ℝ → ℝ) (z, v) ∂μ_cal := by
      ext v
      dsimp only [f]
      have hslice : MeasurableSet {z : ℕ → 𝒳 × 𝒴 | (z, v) ∈ Bad n} :=
        (hBad_meas n).preimage (measurable_id.prodMk measurable_const)
      have hind_slice : (fun z ↦ (Bad n).indicator (1 : (ℕ → 𝒳 × 𝒴) × ℝ → ℝ) (z, v)) =
          {z | (z, v) ∈ Bad n}.indicator 1 := by
        ext z
        by_cases hz : (z, v) ∈ Bad n <;> simp [hz]
      rw [hind_slice, integral_indicator_one hslice]
    rw [h_eq]
    exact h_ind_meas.stronglyMeasurable.integral_prod_left'.measurable
  have hf_tendsto (v : ℝ) : Tendsto (fun n ↦ f n v) atTop (𝓝 0) :=
    tendsto_measureReal_abs_weighted_score_sum_le h hM hwM hV hcoord_meas hcoord_map
      hcoord_indep v ht
  have hint_tendsto : Tendsto (fun n ↦ ∫ v, f n v ∂μ_v) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hf_meas n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
      (ae_of_all _ hf_tendsto)
  refine hint_tendsto.congr fun n ↦ ?_
  have hmap_prod : μ.map (fun ω ↦ (Φ_cal ω, v_test ω)) = μ_cal.prod μ_v :=
    (indepFun_iff_map_prod_eq_prod_map_map hΦ_meas.aemeasurable hv_meas.aemeasurable).mp hindep
  have hind_int : Integrable ((Bad n).indicator (1 : (ℕ → 𝒳 × 𝒴) × ℝ → ℝ)) (μ_cal.prod μ_v) :=
    (integrable_const (1 : ℝ)).indicator (hBad_meas n)
  calc
    ∫ v, f n v ∂μ_v
      = ∫ v, ∫ z, (Bad n).indicator (1 : (ℕ → 𝒳 × 𝒴) × ℝ → ℝ) (z, v) ∂μ_cal ∂μ_v := by
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only [f]
        have hslice : MeasurableSet {z : ℕ → 𝒳 × 𝒴 | (z, v) ∈ Bad n} :=
          (hBad_meas n).preimage (measurable_id.prodMk measurable_const)
        have hind_slice : (fun z ↦ (Bad n).indicator (1 : (ℕ → 𝒳 × 𝒴) × ℝ → ℝ) (z, v)) =
            {z | (z, v) ∈ Bad n}.indicator 1 := by
          ext z; by_cases hz : (z, v) ∈ Bad n <;> simp [hz]
        rw [hind_slice, integral_indicator_one hslice]
    _ = ∫ p, (Bad n).indicator (1 : (ℕ → 𝒳 × 𝒴) × ℝ → ℝ) p ∂(μ_cal.prod μ_v) :=
        (integral_prod_symm _ hind_int).symm
    _ = (μ_cal.prod μ_v).real (Bad n) := integral_indicator_one (hBad_meas n)
    _ = μ.real {ω | (Φ_cal ω, v_test ω) ∈ Bad n} := by
        rw [← hmap_prod, map_measureReal_apply (hΦ_meas.prodMk hv_meas) (hBad_meas n)]
        rfl

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Proposition 3.4(i) (joint selection equivalence for fixed `m`)**
(`\label{prop:asymp_equiv}`, `sec3_method.tex:234-245`, `appendix.tex:1320-1403`):
under covariate shift `IsCovariateShift P Q w` with bounded weights `w ≤ M` and atomless
calibration score distribution `P.map (Function.uncurry V)`, for any fixed number of test
hypotheses `m` and level `q ∈ (0, 1)`, with probability tending to `1` as `n → ∞`, `bhRejectionSet`
on the randomized weighted conformal p-values simultaneously equals `wcsAlgFirstStepSet`,
`wcsAlgDtmSet`, `wcsAlgHomoSet`, and `wcsAlgHeteSet`. -/
theorem tendsto_prob_bh_eq_all_wcsAlg_fixed_m {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (P.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P) (hZ_indep : iIndepFun Z_cal μ)
    {X_test : Fin m → Ω → 𝒳} (hX_test : ∀ j, Measurable (X_test j))
    {c_test : Fin m → Ω → 𝒴} (hc_test : ∀ j, Measurable (c_test j))
    (hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ (X_test j ω, c_test j ω)) μ)
    {U : Fin m → Ω → ℝ} (hU : ∀ᵐ ω ∂μ, ∀ j : Fin m, U j ω ∈ Set.Icc (0 : ℝ) 1)
    {ξ₀ : Ω → ℝ} (hξ₀ : ∀ᵐ ω ∂μ, ξ₀ ω ∈ Set.Icc (0 : ℝ) 1)
    {ξ : Fin m → Ω → ℝ} (hξ : ∀ᵐ ω ∂μ, ∀ j : Fin m, ξ j ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ μ.real {ω |
        let zc : Fin (n + 1) → 𝒳 × 𝒴 := fun i ↦ Z_cal i ω
        let xt : Fin m → 𝒳 := fun j ↦ X_test j ω
        let ct : Fin m → 𝒴 := fun j ↦ c_test j ω
        let pr : Fin m → ℝ := fun j ↦ randWeightedConformalPVal w V zc (xt j) (ct j) (U j ω)
        let R1 := wcsAlgFirstStepSet q w V zc xt ct
        bhRejectionSet q pr = R1 ∧
          wcsAlgDtmSet q w V zc xt ct = R1 ∧
          wcsAlgHomoSet q w V zc xt ct (ξ₀ ω) = R1 ∧
          wcsAlgHeteSet q w V zc xt ct (fun j ↦ ξ j ω) = R1})
      atTop (𝓝 1) := by
  have hP_prob : IsProbabilityMeasure P := h.isProbabilityMeasure_left
  cases m with
  | zero =>
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have h_univ : {ω : Ω |
        let zc : Fin (n + 1) → 𝒳 × 𝒴 := fun i ↦ Z_cal i ω
        let xt : Fin 0 → 𝒳 := fun j ↦ X_test j ω
        let ct : Fin 0 → 𝒴 := fun j ↦ c_test j ω
        let pr : Fin 0 → ℝ := fun j ↦ randWeightedConformalPVal w V zc (xt j) (ct j) (U j ω)
        let R1 := wcsAlgFirstStepSet q w V zc xt ct
        bhRejectionSet q pr = R1 ∧
          wcsAlgDtmSet q w V zc xt ct = R1 ∧
          wcsAlgHomoSet q w V zc xt ct (ξ₀ ω) = R1 ∧
          wcsAlgHeteSet q w V zc xt ct (fun j ↦ ξ j ω) = R1} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
          Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [h_univ, probReal_univ]
  | succ m' =>
    let v_test (l : Fin (m' + 1)) (ω : Ω) : ℝ := V (X_test l ω) (c_test l ω)
    have hv_meas (l : Fin (m' + 1)) : Measurable (v_test l) :=
      hV.comp ((hX_test l).prodMk (hc_test l))
    have hindep_l (l : Fin (m' + 1)) : IndepFun (fun ω i ↦ Z_cal i ω) (v_test l) μ :=
      hindep_cal_test.comp measurable_id (hV.comp (measurable_pi_apply l))
    let Fail (l : Fin (m' + 1)) (k : ℕ) (n : ℕ) : Set Ω :=
      {ω | |∑ i : Fin (n + 1), w (Z_cal i ω).1 *
        ((if V (Z_cal i ω).1 (Z_cal i ω).2 < v_test l ω then (1 : ℝ) else 0) -
          bhThreshold (Fin (m' + 1)) q k)| ≤ M}
    have hFail_meas (l : Fin (m' + 1)) (k : ℕ) (n : ℕ) : MeasurableSet (Fail l k n) := by
      refine measurableSet_le (continuous_abs.measurable.comp
        (Finset.measurable_fun_sum _ fun i _ ↦ ?_)) measurable_const
      exact (h.measurable_weight.comp (measurable_fst.comp (hZ_cal i))).mul
        ((Measurable.ite (measurableSet_lt (hV.comp (hZ_cal i)) (hv_meas l))
          measurable_const measurable_const).sub measurable_const)
    have hFail_tendsto (l : Fin (m' + 1)) {k : ℕ} (hk : k ∈ Finset.Icc 1 (m' + 1)) :
        Tendsto (fun n ↦ μ.real (Fail l k n)) atTop (𝓝 0) := by
      have ht_mem : bhThreshold (Fin (m' + 1)) q k ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [bhThreshold_def, Fintype.card_fin]
        obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hm_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hk_le_m : (k : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast hkm
        refine ⟨div_pos (mul_pos hq.1 hk_pos) hm_pos, ?_⟩
        rw [div_lt_one hm_pos]
        nlinarith [hq.1, hq.2]
      exact tendsto_measureReal_cal_test_sep_fail h hM hwM hV hZ_cal hZ_map hZ_indep
        (hv_meas l) (hindep_l l) ht_mem
    let Tie (n : ℕ) : Set Ω :=
      ⋃ l : Fin (m' + 1), {ω | ∃ i : Fin (n + 1), V (Z_cal i ω).1 (Z_cal i ω).2 = v_test l ω}
    have hTie_null (n : ℕ) : μ (Tie n) = 0 :=
      measure_iUnion_null_iff.mpr fun l ↦
        measure_exists_cal_tie_eq_zero hV hZ_cal hZ_map (hv_meas l) (hindep_l l)
    let NullRand : Set Ω :=
      {ω | ¬ (∀ j, U j ω ∈ Set.Icc (0 : ℝ) 1)} ∪
      {ω | ξ₀ ω ∉ Set.Icc (0 : ℝ) 1} ∪
      {ω | ¬ (∀ j, ξ j ω ∈ Set.Icc (0 : ℝ) 1)}
    have hNullRand : μ NullRand = 0 := by
      have h1 : μ {ω | ¬ (∀ j, U j ω ∈ Set.Icc (0 : ℝ) 1)} = 0 := ae_iff.mp hU
      have h2 : μ {ω | ξ₀ ω ∉ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.mp hξ₀
      have h3 : μ {ω | ¬ (∀ j, ξ j ω ∈ Set.Icc (0 : ℝ) 1)} = 0 := ae_iff.mp hξ
      exact measure_union_null (measure_union_null h1 h2) h3
    let BadUnion (n : ℕ) : Set Ω :=
      ⋃ l : Fin (m' + 1), ⋃ k ∈ Finset.Icc 1 (m' + 1), Fail l k n
    have hBad_meas (n : ℕ) : MeasurableSet (BadUnion n) :=
      MeasurableSet.iUnion fun l ↦
        Finset.measurableSet_biUnion (Finset.Icc 1 (m' + 1)) fun k _ ↦ hFail_meas l k n
    have h_sum_tendsto : Tendsto (fun n : ℕ ↦
        ∑ l : Fin (m' + 1), ∑ k ∈ Finset.Icc 1 (m' + 1), μ.real (Fail l k n)) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun l _ ↦
        tendsto_finset_sum_zero (Finset.Icc 1 (m' + 1)) fun k hk ↦ hFail_tendsto l hk
    have h_lb_tendsto : Tendsto (fun n : ℕ ↦
        1 - ∑ l : Fin (m' + 1), ∑ k ∈ Finset.Icc 1 (m' + 1), μ.real (Fail l k n))
        atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h_sum_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_lb_tendsto tendsto_const_nhds
      (fun n ↦ ?_) (fun _ ↦ measureReal_le_one)
    have hBad_le : μ.real (BadUnion n) ≤
        ∑ l : Fin (m' + 1), ∑ k ∈ Finset.Icc 1 (m' + 1), μ.real (Fail l k n) := by
      have h1 : μ.real (BadUnion n) ≤
          ∑ l : Fin (m' + 1), μ.real (⋃ k ∈ Finset.Icc 1 (m' + 1), Fail l k n) := by
        simpa [BadUnion] using measureReal_iUnion_fintype_le (μ := μ)
          (fun l : Fin (m' + 1) ↦ ⋃ k ∈ Finset.Icc 1 (m' + 1), Fail l k n)
      exact h1.trans (Finset.sum_le_sum fun l _ ↦ measureReal_biUnion_finset_le _ _)
    have hcompl_real : μ.real (BadUnion n)ᶜ = 1 - μ.real (BadUnion n) := by
      have hu := measureReal_union (μ := μ)
        (disjoint_compl_left : Disjoint (BadUnion n)ᶜ (BadUnion n)) (hBad_meas n)
      rw [Set.compl_union_self, probReal_univ] at hu
      linarith
    have hdiff_eq : μ.real ((BadUnion n)ᶜ \ (Tie n ∪ NullRand)) = μ.real (BadUnion n)ᶜ := by
      rw [Measure.real, Measure.real,
        measure_sdiff_null (measure_union_null (hTie_null n) hNullRand)]
    have h_sub_target : (BadUnion n)ᶜ \ (Tie n ∪ NullRand) ⊆ {ω |
        let zc : Fin (n + 1) → 𝒳 × 𝒴 := fun i ↦ Z_cal i ω
        let xt : Fin (m' + 1) → 𝒳 := fun j ↦ X_test j ω
        let ct : Fin (m' + 1) → 𝒴 := fun j ↦ c_test j ω
        let pr : Fin (m' + 1) → ℝ := fun j ↦ randWeightedConformalPVal w V zc (xt j) (ct j) (U j ω)
        let R1 := wcsAlgFirstStepSet q w V zc xt ct
        bhRejectionSet q pr = R1 ∧
          wcsAlgDtmSet q w V zc xt ct = R1 ∧
          wcsAlgHomoSet q w V zc xt ct (ξ₀ ω) = R1 ∧
          wcsAlgHeteSet q w V zc xt ct (fun j ↦ ξ j ω) = R1} := by
      intro ω ⟨hno_bad, hno_null⟩
      have hno_tie : ∀ (l : Fin (m' + 1)) (i : Fin (n + 1)),
          V (Z_cal i ω).1 (Z_cal i ω).2 ≠ V (X_test l ω) (c_test l ω) := by
        intro l i heq
        exact hno_null (Or.inl (mem_iUnion.mpr ⟨l, i, heq⟩))
      have hUω : ∀ j, U j ω ∈ Set.Icc (0 : ℝ) 1 := by
        by_contra hc
        exact hno_null (Or.inr (Or.inl (Or.inl hc)))
      have hξ₀ω : ξ₀ ω ∈ Set.Icc (0 : ℝ) 1 := by
        by_contra hc
        exact hno_null (Or.inr (Or.inl (Or.inr hc)))
      have hξω : ∀ j, ξ j ω ∈ Set.Icc (0 : ℝ) 1 := by
        by_contra hc
        exact hno_null (Or.inr (Or.inr hc))
      have hsepω : ∀ (l : Fin (m' + 1)) (k : ℕ), k ∈ Finset.Icc 1 (m' + 1) →
          M < |∑ i : Fin (n + 1), w (Z_cal i ω).1 *
            ((if V (Z_cal i ω).1 (Z_cal i ω).2 < V (X_test l ω) (c_test l ω)
              then (1 : ℝ) else 0) - bhThreshold (Fin (m' + 1)) q k)| := by
        intro l k hk
        by_contra hle
        push Not at hle
        exact hno_bad (mem_iUnion.mpr ⟨l, mem_iUnion₂.mpr ⟨k, hk, hle⟩⟩)
      obtain ⟨h1, h2, h3, h4⟩ := bh_eq_wcsAlg_of_score_sep h.weight_pos hwM V
        (fun i ↦ Z_cal i ω) (fun j ↦ X_test j ω) (fun j ↦ c_test j ω) hUω hq hno_tie hsepω
      exact ⟨h1, h2, h3 hξ₀ω.2, h4 fun j ↦ (hξω j).2⟩
    have h_mono : μ.real ((BadUnion n)ᶜ \ (Tie n ∪ NullRand)) ≤ μ.real _ :=
      measureReal_mono h_sub_target
    linarith

/-- **Proposition 3.4(i) for homogeneous pruning `ℛ_homo`**
(`\label{prop:asymp_equiv}`, `sec3_method.tex:245`):
`lim_{n → ∞} ℙ(ℛ_BH = ℛ_homo ∧ ℛ_homo = ℛ^{(1)}) = 1` for fixed `m`. -/
theorem tendsto_prob_bh_eq_wcsAlgHomoSet_eq_firstStep {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (P.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P) (hZ_indep : iIndepFun Z_cal μ)
    {X_test : Fin m → Ω → 𝒳} (hX_test : ∀ j, Measurable (X_test j))
    {c_test : Fin m → Ω → 𝒴} (hc_test : ∀ j, Measurable (c_test j))
    (hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ (X_test j ω, c_test j ω)) μ)
    {U : Fin m → Ω → ℝ} (hU : ∀ᵐ ω ∂μ, ∀ j : Fin m, U j ω ∈ Set.Icc (0 : ℝ) 1)
    {ξ₀ : Ω → ℝ} (hξ₀ : ∀ᵐ ω ∂μ, ξ₀ ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ μ.real {ω |
        bhRejectionSet q (fun j : Fin m ↦
          randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (X_test j ω) (c_test j ω) (U j ω)) =
          wcsAlgHomoSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω) (ξ₀ ω) ∧
        wcsAlgHomoSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω) (ξ₀ ω) =
          wcsAlgFirstStepSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω)})
      atTop (𝓝 1) := by
  have hall := tendsto_prob_bh_eq_all_wcsAlg_fixed_m h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_test hc_test hindep_cal_test hU hξ₀
    (ξ := fun _ _ ↦ (1 : ℝ)) (ae_of_all _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hall tendsto_const_nhds
    (fun n ↦ measureReal_mono fun ω ⟨h1, _, h3, _⟩ ↦ ⟨h1.trans h3.symm, h3⟩)
    (fun _ ↦ measureReal_le_one)

/-- **Proposition 3.4(i) for heterogeneous pruning `ℛ_hete`**
(`\label{prop:asymp_equiv}`, `sec3_method.tex:245`):
`lim_{n → ∞} ℙ(ℛ_BH = ℛ_hete ∧ ℛ_hete = ℛ^{(1)}) = 1` for fixed `m`. -/
theorem tendsto_prob_bh_eq_wcsAlgHeteSet_eq_firstStep {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (P.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P) (hZ_indep : iIndepFun Z_cal μ)
    {X_test : Fin m → Ω → 𝒳} (hX_test : ∀ j, Measurable (X_test j))
    {c_test : Fin m → Ω → 𝒴} (hc_test : ∀ j, Measurable (c_test j))
    (hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ (X_test j ω, c_test j ω)) μ)
    {U : Fin m → Ω → ℝ} (hU : ∀ᵐ ω ∂μ, ∀ j : Fin m, U j ω ∈ Set.Icc (0 : ℝ) 1)
    {ξ : Fin m → Ω → ℝ} (hξ : ∀ᵐ ω ∂μ, ∀ j : Fin m, ξ j ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ μ.real {ω |
        bhRejectionSet q (fun j : Fin m ↦
          randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (X_test j ω) (c_test j ω) (U j ω)) =
          wcsAlgHeteSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω) (fun j ↦ ξ j ω) ∧
        wcsAlgHeteSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω) (fun j ↦ ξ j ω) =
          wcsAlgFirstStepSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω)})
      atTop (𝓝 1) := by
  have hall := tendsto_prob_bh_eq_all_wcsAlg_fixed_m h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_test hc_test hindep_cal_test hU
    (ξ₀ := fun _ ↦ (1 : ℝ)) (ae_of_all _ fun _ ↦ ⟨zero_le_one, le_rfl⟩) hξ hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hall tendsto_const_nhds
    (fun n ↦ measureReal_mono fun ω ⟨h1, _, _, h4⟩ ↦ ⟨h1.trans h4.symm, h4⟩)
    (fun _ ↦ measureReal_le_one)

/-- **Proposition 3.4(i) for deterministic pruning `ℛ_dtm`**
(`\label{prop:asymp_equiv}`, `sec3_method.tex:245`):
`lim_{n → ∞} ℙ(ℛ_BH = ℛ_dtm ∧ ℛ_dtm = ℛ^{(1)}) = 1` for fixed `m`. -/
theorem tendsto_prob_bh_eq_wcsAlgDtmSet_eq_firstStep {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (P.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P) (hZ_indep : iIndepFun Z_cal μ)
    {X_test : Fin m → Ω → 𝒳} (hX_test : ∀ j, Measurable (X_test j))
    {c_test : Fin m → Ω → 𝒴} (hc_test : ∀ j, Measurable (c_test j))
    (hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ (X_test j ω, c_test j ω)) μ)
    {U : Fin m → Ω → ℝ} (hU : ∀ᵐ ω ∂μ, ∀ j : Fin m, U j ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ μ.real {ω |
        bhRejectionSet q (fun j : Fin m ↦
          randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (X_test j ω) (c_test j ω) (U j ω)) =
          wcsAlgDtmSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω) ∧
        wcsAlgDtmSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω) =
          wcsAlgFirstStepSet q w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (fun j ↦ X_test j ω) (fun j ↦ c_test j ω)})
      atTop (𝓝 1) := by
  have hall := tendsto_prob_bh_eq_all_wcsAlg_fixed_m h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_test hc_test hindep_cal_test hU
    (ξ₀ := fun _ ↦ (1 : ℝ)) (ae_of_all _ fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (ξ := fun _ _ ↦ (1 : ℝ)) (ae_of_all _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hall tendsto_const_nhds
    (fun n ↦ measureReal_mono fun ω ⟨h1, h2, _, _⟩ ↦ ⟨h1.trans h2.symm, h2⟩)
    (fun _ ↦ measureReal_le_one)

end FixedMProposition34

end Papers.arxiv_2307_09291
