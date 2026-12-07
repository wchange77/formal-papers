module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Tyler Kann, Teodora Baluta,
   Matthieu R. Bloch, "Covert Multi-bit LLM Watermarking: An Information Theory and Coding
   Approach", arXiv:2605.16709 (v1), https://arxiv.org/abs/2605.16709. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16709.StrongSoftCovering

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Achievability Proof for Covert Multi-bit LLM Watermarking

Formalization of the achievability proof of Theorem 1 (`MainTheorem`) from `appendix.tex`
(Section A, lines 68–84) and `Twocolumn.tex` (lines 210–231): Markov derandomization of
`detWatermarkCode`, fixed-rate achievability, diagonalization to
`isAchievableRatePair_of_isCovertSingleLetter`, `singleLetterCapacity_le_covertWatermarkCapacity`,
and a concrete non-vacuity witness. All results in this module are proved under standard Lean
axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

/-! ### 1. Derandomization, diagonalization, and main achievability theorems (`appendix.tex:83`) -/

section MainAchievability

private lemma exists_good_detWatermarkCode_of_rate {U S X : Type*} [Fintype U] [Fintype S]
    [Fintype X] (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (pUGivenS : DiscreteChannel S U) (W_XUS : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W_XUS)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_lt : η < miUX (singleLetterJointPMF pS pUGivenS W_XUS) -
      miUS (singleLetterJointPMF pS pUGivenS W_XUS)) :
    let p := singleLetterJointPMF pS pUGivenS W_XUS
    let R_op := miUX p - miUS p
    let R_K := miUXGivenS p
    let ℓ : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * (R_op - η))
    let r : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) * (R_K + η))
    ∃ C : ∀ n, WatermarkBlockCode X S (Fin (Fintype.card U)) n (ℓ n) (r n),
      Tendsto (fun n ↦ (ℓ n : ℝ) / (n : ℝ)) atTop (nhds (R_op - η)) ∧
      Tendsto (fun n ↦ (r n : ℝ) / (n : ℝ)) atTop (nhds (R_K + η)) ∧
      Tendsto (fun n ↦ watermarkAvgError pS (C n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ watermarkMaxCovertTV pS pXGivenS (C n)) atTop (nhds 0) := by
  classical
  intro p R_op R_K ℓ r
  let pU := channelOutputPMF pS pUGivenS
  let W_SU := singleLetterCondS pS pUGivenS
  let W_XU := singleLetterCondX pS pUGivenS W_XUS
  let R₀ := miUS p + η / 2
  let γ := R_K + η / 2
  have hR₀_low : miUS p < R₀ := by dsimp [R₀]; linarith
  have hR₀_high : (R_op - η) + R₀ < miUX p := by dsimp [R_op, R₀]; linarith
  have hγ : miUXGivenS p < γ := by dsimp [R_K, γ]; linarith
  let J : ℕ → ℕ := fun n ↦ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₀))
  have : ∀ n, NeZero (J n) := fun n ↦ ⟨Nat.ne_of_gt (Nat.one_le_ceil_iff.mpr (by positivity))⟩
  have hJ_low : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R₀) ≤ (J n : ℝ) :=
    Eventually.of_forall fun n ↦ Nat.le_ceil _
  have hMJ : ∀ᶠ (n : ℕ) in atTop,
      ((Fintype.card (Fin (ℓ n) → Bool) : ℝ) * (J n : ℝ)) ≤
        2 * (2 : ℝ) ^ ((n : ℝ) * ((R_op - η) + R₀)) :=
    Eventually.of_forall fun n ↦ by
      have hℓ_le : (ℓ n : ℝ) ≤ (n : ℝ) * (R_op - η) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (by linarith))
      have hM : (Fintype.card (Fin (ℓ n) → Bool) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R_op - η)) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
          ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ_le
      have hR₀_nn : 0 ≤ R₀ := by dsimp [R₀]; linarith [miUS_nonneg p]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₀) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR₀_nn)
      have hJ_le : (J n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₀) :=
        (calc (J n : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R₀) + 1 := Nat.ceil_lt_add_one (by positivity)
          _ ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₀) := by linarith).le
      calc (Fintype.card (Fin (ℓ n) → Bool) : ℝ) * (J n : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) * (R_op - η)) * (2 * (2 : ℝ) ^ ((n : ℝ) * R₀)) :=
            mul_le_mul hM hJ_le (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (2 : ℝ) ^ ((n : ℝ) * ((R_op - η) + R₀)) := by
            rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
  obtain ⟨hε_pos, htilde_err⟩ := tilde_error_prob_tendsto_zero (fun n ↦ Fin (ℓ n) → Bool)
    (fun n ↦ Fin (r n) → Bool) pS pUGivenS W_XUS J hR₀_low hR₀_high hJ_low hMJ
  let ε := ((channelMutualInfo pU W_XU - ((R_op - η) + R₀)) /
    (2 * (pmfEntropyBase 2 pU + pmfEntropyBase 2 (channelOutputPMF pU W_XU) +
      pmfEntropyBase 2 (channelJointPMF pU W_XU) + 1)))
  have hr_ge : ∀ᶠ (n : ℕ) in atTop, (n : ℝ) * (γ + η / 2) ≤ (r n : ℝ) :=
    Eventually.of_forall fun n ↦ (by
      have heq : γ + η / 2 = R_K + η := by dsimp [γ]; ring
      rw [heq]; exact Nat.le_ceil _)
  have hℓ_le : ∀ᶠ (n : ℕ) in atTop, (ℓ n : ℝ) ≤ (n : ℝ) * (R_op - η) :=
    Eventually.of_forall fun n ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (by linarith))
  obtain ⟨δ, hδ_tendsto, hδ_nn, hcov_prob⟩ := prob_binAvgPMF_tvDist_gt_le_exp_exp pS pXGivenS
    pUGivenS W_XUS hcov hR₀_low hγ (half_pos hη_pos) J ℓ r hJ_low hr_ge hℓ_le
  let errExp : ℕ → ℝ := fun n ↦
    ∑' bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) →
        (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
      (PMF.pi (fun _ : Fin (ℓ n) → Bool ↦
        PMF.pi fun _ : Fin (r n) → Bool ↦ binPMF n (J := J n) pU W_SU) bs).toReal *
        watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε bs)
  let errThr : ℕ → ℝ := fun n ↦ 2 * errExp n + (n + 1 : ℝ)⁻¹
  have herrExp_tendsto : Tendsto errExp atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ tsum_nonneg fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (watermarkAvgError_nonneg _ _))
      (Eventually.of_forall fun n ↦ expected_watermarkAvgError_detWatermarkCode_le n (ℓ n) (r n)
        (J n) pS pU W_SU W_XU W_XUS ε) htilde_err
  have herrThr_tendsto : Tendsto errThr atTop (nhds 0) := by
    simpa [one_div] using
      (tendsto_const_nhds.mul herrExp_tendsto).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hmarkov : ∀ n, (∑' bs,
      if errThr n ≤ watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε bs)
      then (PMF.pi (fun _ : Fin (ℓ n) → Bool ↦
        PMF.pi fun _ : Fin (r n) → Bool ↦ binPMF n (J := J n) pU W_SU) bs).toReal
      else 0) < (1 / 2 : ℝ) := fun n ↦ by
    let _ : Fintype ((Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n))) := inferInstance
    rw [tsum_fintype]
    let μ := PMF.pi fun _ : Fin (ℓ n) → Bool ↦
      PMF.pi fun _ : Fin (r n) → Bool ↦ binPMF n (J := J n) pU W_SU
    have herr_nn : 0 ≤ errExp n := tsum_nonneg fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (watermarkAvgError_nonneg _ _)
    have hthr_pos : 0 < errThr n := by dsimp [errThr]; positivity
    have hle : (∑ bs, if errThr n ≤ watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε bs)
        then (μ bs).toReal else 0) * errThr n ≤ errExp n := by
      dsimp only [errExp]; rw [tsum_fintype, Finset.sum_mul]
      exact Finset.sum_le_sum fun bs _ ↦ by
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
        · rw [zero_mul]; exact mul_nonneg ENNReal.toReal_nonneg (watermarkAvgError_nonneg _ _)
    have hinv_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hlt : errExp n < (1 / 2 : ℝ) * errThr n := by dsimp [errThr]; linarith
    dsimp only [μ] at hle
    exact lt_of_mul_lt_mul_right (hle.trans_lt hlt) hthr_pos.le
  have hex_good : ∀ᶠ (n : ℕ) in atTop,
      ∃ bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) →
        (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
        watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε bs) ≤ errThr n ∧
        watermarkMaxCovertTV pS pXGivenS (detWatermarkCode pU W_XU W_XUS ε bs) ≤ δ n := by
    filter_upwards [hcov_prob] with n hcov_n
    let _ : Fintype ((Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n))) := inferInstance
    have hmarkov_n := hmarkov n
    rw [tsum_fintype] at hmarkov_n hcov_n
    let μ := PMF.pi fun _ : Fin (ℓ n) → Bool ↦
      PMF.pi fun _ : Fin (r n) → Bool ↦ binPMF n (J := J n) pU W_SU
    by_contra hnone; push Not at hnone
    have hsum1 : (1 : ℝ) = ∑ bs, (μ bs).toReal := μ.sum_toReal_eq_one.symm
    have hsplit : ∑ bs, (μ bs).toReal ≤
        (∑ bs, if errThr n ≤ watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε bs)
          then (μ bs).toReal else 0) +
        (∑ bs, ({bs | ∃ m, δ n ≤ pmfTVDist (binAvgPMF n (r n) pS W_XUS (bs m))
            (baseJointPMF pS pXGivenS n)}).indicator (fun bs ↦ (μ bs).toReal) bs) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun bs _ ↦ ?_
      by_cases h1 : errThr n ≤ watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε bs)
      · simp only [h1, ↓reduceIte]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)
      · have h2lt := hnone bs (lt_of_not_ge h1).le
        rw [watermarkMaxCovertTV_def] at h2lt
        obtain ⟨y, ⟨m, rfl⟩, hy⟩ := (lt_csSup_iff (Set.Finite.bddAbove (Set.finite_range _))
          (Set.range_nonempty _)).mp h2lt
        dsimp only at hy
        rw [watermarkCovertTV_def, inducedMsgJointPMF_detWatermarkCode] at hy
        simp only [h1, ↓reduceIte, zero_add]
        exact (Set.indicator_of_mem
          (show bs ∈ {bs | ∃ m, δ n ≤ pmfTVDist (binAvgPMF n (r n) pS W_XUS (bs m))
              (baseJointPMF pS pXGivenS n)} from ⟨m, hy.le⟩)
          (fun bs ↦ (μ bs).toReal)).symm.le
    linarith [hmarkov_n, hcov_n]
  obtain ⟨u₀, _⟩ := (pUGivenS pS.support_nonempty.some).support_nonempty
  let defaultCode : ∀ n, WatermarkBlockCode X S U n (ℓ n) (r n) := fun n ↦
    detWatermarkCode pU W_XU W_XUS ε (fun _ _ ↦ (fun _ _ ↦ u₀, fun _ ↦ (0 : Fin (J n))))
  let C_U : ∀ n, WatermarkBlockCode X S U n (ℓ n) (r n) := fun n ↦
    if h : ∃ bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) →
          (Fin (J n) → Fin n → U) × ((Fin n → S) → Fin (J n)),
        watermarkAvgError pS (detWatermarkCode pU W_XU W_XUS ε bs) ≤ errThr n ∧
        watermarkMaxCovertTV pS pXGivenS (detWatermarkCode pU W_XU W_XUS ε bs) ≤ δ n
    then detWatermarkCode pU W_XU W_XUS ε h.choose else defaultCode n
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  refine ⟨fun n ↦ reindexWatermarkCode eU (C_U n), ?_, ?_, ?_, ?_⟩
  · have hfloor : ∀ n : ℕ, 1 ≤ n →
        (R_op - η) - 1 / (n : ℝ) ≤ (ℓ n : ℝ) / n ∧ (ℓ n : ℝ) / n ≤ R_op - η := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 := Nat.lt_floor_add_one ((n : ℝ) * (R_op - η))
      have h2 : (ℓ n : ℝ) ≤ (n : ℝ) * (R_op - η) :=
        Nat.floor_le (mul_nonneg hn_pos.le (by linarith))
      constructor <;> [rw [le_div_iff₀ hn_pos]; rw [div_le_iff₀ hn_pos]] <;>
        nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := R_op - η)).sub tendsto_one_div_atTop_nhds_zero_nat)
      tendsto_const_nhds (eventually_atTop.mpr ⟨1, fun n hn ↦ (hfloor n hn).1⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hfloor n hn).2⟩)
  · have hceil : ∀ n : ℕ, 1 ≤ n →
        R_K + η ≤ (r n : ℝ) / n ∧ (r n : ℝ) / n ≤ (R_K + η) + 1 / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 : (n : ℝ) * (R_K + η) ≤ (r n : ℝ) := Nat.le_ceil _
      have h2 : (r n : ℝ) < (n : ℝ) * (R_K + η) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hn_pos.le (by linarith [miUXGivenS_nonneg p]))
      constructor <;> [rw [le_div_iff₀ hn_pos]; rw [div_le_iff₀ hn_pos]] <;>
        nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := R_K + η)).add tendsto_one_div_atTop_nhds_zero_nat)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hceil n hn).1⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hceil n hn).2⟩)
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ watermarkAvgError_nonneg _ _) ?_
      herrThr_tendsto
    filter_upwards [hex_good] with n hn
    rw [watermarkAvgError_reindexWatermarkCode]; dsimp only [C_U]; rw [dite_eq_left hn]
    exact hn.choose_spec.1
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ watermarkMaxCovertTV_nonneg _ _ _) ?_
      hδ_tendsto
    filter_upwards [hex_good] with n hn
    rw [watermarkMaxCovertTV_reindexWatermarkCode]; dsimp only [C_U]; rw [dite_eq_left hn]
    exact hn.choose_spec.2

/-- **Main Achievability Theorem (`appendix.tex:2-84`)**: every single-letter covert pair
`(pUGivenS, W)` with `0 ≤ I(U; X) - I(U; S)` makes `(I(U; X) - I(U; S), I(U; X | S))`
operationally achievable. -/
theorem isAchievableRatePair_of_isCovertSingleLetter {X S U : Type*} [Fintype X] [Fintype S]
    [Fintype U] (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W)
    (hpos : 0 ≤ miUX (singleLetterJointPMF pS pUGivenS W) -
      miUS (singleLetterJointPMF pS pUGivenS W)) :
    IsAchievableRatePair pS pXGivenS
      (miUX (singleLetterJointPMF pS pUGivenS W) - miUS (singleLetterJointPMF pS pUGivenS W))
      (miUXGivenS (singleLetterJointPMF pS pUGivenS W)) := by
  let p := singleLetterJointPMF pS pUGivenS W
  let R_op := miUX p - miUS p
  let R_K := miUXGivenS p
  have hRK_nn : 0 ≤ R_K := miUXGivenS_nonneg p
  rcases eq_or_lt_of_le hpos with hzero | hstrict
  · rw [← hzero]
    obtain ⟨_, _, U₀, ℓ₀, r₀, C₀, ⟨L, L_K, hL, hRL, hLK, hLKR⟩, herr, htv⟩ :=
      isAchievableRatePair_iff.mp (isAchievableRatePair_zero pS pXGivenS)
    exact isAchievableRatePair_iff.mpr ⟨le_rfl, hRK_nn, U₀, ℓ₀, r₀, C₀,
      ⟨L, L_K, hL, hRL, hLK, hLKR.trans hRK_nn⟩, herr, htv⟩
  · let η : ℕ → ℝ := fun t ↦ R_op / (2 * ((t : ℝ) + 1))
    have hη_pos : ∀ t, 0 < η t := fun t ↦ div_pos hstrict (by positivity)
    have hη_lt : ∀ t, η t < R_op := fun t ↦ by
      dsimp [η]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    have hseq : ∀ t : ℕ, ∃ (ℓt rt : ℕ → ℕ)
        (Ct : ∀ n, WatermarkBlockCode X S (Fin (Fintype.card U)) n (ℓt n) (rt n)),
        Tendsto (fun n ↦ (ℓt n : ℝ) / n) atTop (nhds (R_op - η t)) ∧
        Tendsto (fun n ↦ (rt n : ℝ) / n) atTop (nhds (R_K + η t)) ∧
        Tendsto (fun n ↦ watermarkAvgError pS (Ct n)) atTop (nhds 0) ∧
        Tendsto (fun n ↦ watermarkMaxCovertTV pS pXGivenS (Ct n)) atTop (nhds 0) := fun t ↦
      ⟨_, _, exists_good_detWatermarkCode_of_rate pS pXGivenS pUGivenS W hcov (hη_pos t) (hη_lt t)⟩
    choose ℓt rt Ct hℓt hrt herrt hcovt using hseq
    have hex_N : ∀ t : ℕ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
        |(ℓt t n : ℝ) / n - (R_op - η t)| ≤ η t ∧
        |(rt t n : ℝ) / n - (R_K + η t)| ≤ η t ∧
        watermarkAvgError pS (Ct t n) ≤ 1 / ((t : ℝ) + 1) ∧
        watermarkMaxCovertTV pS pXGivenS (Ct t n) ≤ 1 / ((t : ℝ) + 1) := fun t ↦ by
      have h1 := ((hℓt t).eventually (Metric.closedBall_mem_nhds _ (hη_pos t)))
      have h2 := ((hrt t).eventually (Metric.closedBall_mem_nhds _ (hη_pos t)))
      have h3 := ((herrt t).eventually (Metric.closedBall_mem_nhds _
        (show (0 : ℝ) < 1 / ((t : ℝ) + 1) by positivity)))
      have h4 := ((hcovt t).eventually (Metric.closedBall_mem_nhds _
        (show (0 : ℝ) < 1 / ((t : ℝ) + 1) by positivity)))
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
      refine ⟨max 1 N₀, le_max_left _ _, fun n hn ↦ ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := hN₀ n ((le_max_right 1 N₀).trans hn)
      simp only [Real.dist_eq, sub_zero] at a1 a2 a3 a4
      exact ⟨a1, a2, (abs_of_nonneg (watermarkAvgError_nonneg pS (Ct t n))) ▸ a3,
        (abs_of_nonneg (watermarkMaxCovertTV_nonneg pS pXGivenS (Ct t n))) ▸ a4⟩
    choose N₀ hN₀_pos hN₀ using hex_N
    let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun t prev ↦ max (prev + 1) (N₀ (t + 1)))
    have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun t ↦ by
      dsimp [N]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hN_ge : ∀ t, N₀ t ≤ N t := fun t ↦ by
      cases t with
      | zero => exact le_rfl
      | succ t => exact le_max_right _ _
    have hN_tendsto : Tendsto N atTop atTop := hN_strict.tendsto_atTop
    let idx : ℕ → ℕ := fun n ↦ sSup {t : ℕ | N t ≤ n}
    have hidx_bdd : ∀ n, BddAbove {t : ℕ | N t ≤ n} := fun n ↦
      ⟨n, fun t (ht : N t ≤ n) ↦ (hN_strict.id_le t).trans ht⟩
    have hidx_le : ∀ n ≥ N 0, N (idx n) ≤ n ∧ ∀ t, N t ≤ n → t ≤ idx n := fun n hn ↦ by
      have hne : ({t : ℕ | N t ≤ n}).Nonempty := ⟨0, hn⟩
      exact ⟨Nat.sSup_mem hne (hidx_bdd n), fun t ht ↦ le_csSup (hidx_bdd n) ht⟩
    have hidx_tendsto : Tendsto idx atTop atTop := by
      rw [tendsto_atTop_atTop]; intro T
      refine ⟨max (N 0) (N T), fun n hn ↦ (hidx_le n ((le_max_left _ _).trans hn)).2 T
        ((le_max_right _ _).trans hn)⟩
    have hbound_idx : ∀ n ≥ N 0, N₀ (idx n) ≤ n := fun n hn ↦
      (hN_ge (idx n)).trans (hidx_le n hn).1
    let ℓ : ℕ → ℕ := fun n ↦ ℓt (idx n) n
    let r : ℕ → ℕ := fun n ↦ rt (idx n) n
    let C : ∀ n, WatermarkBlockCode X S (Fin (Fintype.card U)) n (ℓ n) (r n) := fun n ↦
      Ct (idx n) n
    refine isAchievableRatePair_iff.mpr ⟨hstrict.le, hRK_nn,
      fun _ ↦ Fin (Fintype.card U), ℓ, r, C, ⟨R_op, R_K, ?_, le_rfl, ?_, le_rfl⟩, ?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := exists_nat_gt (R_op / ε)
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hidx_tendsto T
      refine ⟨max (N 0) M, fun n hn ↦ ?_⟩
      have hNn := hbound_idx n ((le_max_left _ _).trans hn)
      have hMn : T ≤ idx n := hM n ((le_max_right _ _).trans hn)
      have h1 := (hN₀ (idx n) n hNn).1
      rw [Real.dist_eq]
      have htri : |(ℓ n : ℝ) / n - R_op| ≤ 2 * η (idx n) := by
        calc |(ℓt (idx n) n : ℝ) / n - R_op|
            = |((ℓt (idx n) n : ℝ) / n - (R_op - η (idx n))) + (-η (idx n))| := by ring_nf
          _ ≤ |(ℓt (idx n) n : ℝ) / n - (R_op - η (idx n))| + |-η (idx n)| := abs_add_le _ _
          _ ≤ η (idx n) + η (idx n) := by
                rw [abs_neg, abs_of_pos (hη_pos _)]
                exact add_le_add h1 le_rfl
          _ = 2 * η (idx n) := by ring
      have hlt_ε : 2 * η (idx n) < ε := by
        dsimp [η]
        rw [show 2 * (R_op / (2 * ((idx n : ℝ) + 1))) = R_op / ((idx n : ℝ) + 1) by field_simp,
          div_lt_iff₀ (by positivity)]
        have hT' : R_op / ε < (idx n : ℝ) := lt_of_lt_of_le hT (Nat.cast_le.mpr hMn)
        nlinarith [(div_lt_iff₀ hε).mp hT']
      exact htri.trans_lt hlt_ε
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := exists_nat_gt (R_op / ε)
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hidx_tendsto T
      refine ⟨max (N 0) M, fun n hn ↦ ?_⟩
      have hNn := hbound_idx n ((le_max_left _ _).trans hn)
      have hMn : T ≤ idx n := hM n ((le_max_right _ _).trans hn)
      have h2 := (hN₀ (idx n) n hNn).2.1
      rw [Real.dist_eq]
      have htri : |(r n : ℝ) / n - R_K| ≤ 2 * η (idx n) := by
        calc |(rt (idx n) n : ℝ) / n - R_K|
            = |((rt (idx n) n : ℝ) / n - (R_K + η (idx n))) + η (idx n)| := by ring_nf
          _ ≤ |(rt (idx n) n : ℝ) / n - (R_K + η (idx n))| + |η (idx n)| := abs_add_le _ _
          _ ≤ η (idx n) + η (idx n) := by
                rw [abs_of_pos (hη_pos _)]
                exact add_le_add h2 le_rfl
          _ = 2 * η (idx n) := by ring
      have hlt_ε : 2 * η (idx n) < ε := by
        dsimp [η]
        rw [show 2 * (R_op / (2 * ((idx n : ℝ) + 1))) = R_op / ((idx n : ℝ) + 1) by field_simp,
          div_lt_iff₀ (by positivity)]
        have hT' : R_op / ε < (idx n : ℝ) := lt_of_lt_of_le hT (Nat.cast_le.mpr hMn)
        nlinarith [(div_lt_iff₀ hε).mp hT']
      exact htri.trans_lt hlt_ε
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := exists_nat_gt (1 / ε)
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hidx_tendsto T
      refine ⟨max (N 0) M, fun n hn ↦ ?_⟩
      have hNn := hbound_idx n ((le_max_left _ _).trans hn)
      have hMn : T ≤ idx n := hM n ((le_max_right _ _).trans hn)
      have h3 := (hN₀ (idx n) n hNn).2.2.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (watermarkAvgError_nonneg _ _)]
      have hT' : 1 / ε < (idx n : ℝ) := lt_of_lt_of_le hT (Nat.cast_le.mpr hMn)
      have hinv : 1 / ((idx n : ℝ) + 1) < ε :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hε).mp hT'])
      exact h3.trans_lt hinv
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := exists_nat_gt (1 / ε)
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hidx_tendsto T
      refine ⟨max (N 0) M, fun n hn ↦ ?_⟩
      have hNn := hbound_idx n ((le_max_left _ _).trans hn)
      have hMn : T ≤ idx n := hM n ((le_max_right _ _).trans hn)
      have h4 := (hN₀ (idx n) n hNn).2.2.2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (watermarkMaxCovertTV_nonneg _ _ _)]
      have hT' : 1 / ε < (idx n : ℝ) := lt_of_lt_of_le hT (Nat.cast_le.mpr hMn)
      have hinv : 1 / ((idx n : ℝ) + 1) < ε :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hε).mp hT'])
      exact h4.trans_lt hinv

private lemma toMeasure_pmfProd {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) : (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  rw [Measure.ext_iff_singleton]; rintro ⟨a, b⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma isAchievableRatePair_le_logb_card {X S : Type*} [Fintype X] [Fintype S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) {R R_K : ℝ}
    (hach : IsAchievableRatePair pS pXGivenS R R_K) :
    R ≤ Real.logb 2 (Fintype.card X) := by
  classical
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rcases isAchievableRatePair_iff.mp hach with ⟨_, _, U, ℓ, r, C, ⟨L, _, hL, hRL, _, _⟩, herr, _⟩
  have hX_pos : 1 ≤ Fintype.card X := by
    obtain ⟨s₀, _⟩ := pS.support_nonempty
    obtain ⟨x₀, _⟩ := (pXGivenS s₀).support_nonempty
    exact Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card X) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hX_pos)
  have hcode : ∀ n : ℕ, 1 ≤ n →
      (1 - watermarkAvgError pS (C n)) * ((ℓ n : ℝ) / n) ≤
        Real.logb 2 (Fintype.card X) + 1 / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hℓ0 : ℓ n = 0
    · simp only [hℓ0, Nat.cast_zero, zero_div, mul_zero]
      positivity
    · let Msg := Fin (ℓ n) → Bool
      let Key := Fin (r n) → Bool
      let Ω := Msg × Key × (Fin n → S) × (Fin n → X)
      let P : Measure Ω := (inducedCodeJointPMF pS (C n)).toMeasure
      let M_rv : Ω → Msg := fun z ↦ z.1
      let K_rv : Ω → Key := fun z ↦ z.2.1
      let XK_rv : Ω → (Fin n → X) × Key := fun z ↦ (z.2.2.2, z.2.1)
      let X_rv : Ω → (Fin n → X) := fun z ↦ z.2.2.2
      have hM_meas : Measurable M_rv := measurable_of_finite_singleton _
      have hK_meas : Measurable K_rv := measurable_of_finite_singleton _
      have hXK_meas : Measurable XK_rv := measurable_of_finite_singleton _
      have hX_meas : Measurable X_rv := measurable_of_finite_singleton _
      have hM_card : 2 ≤ Fintype.card Msg := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.le_self_pow hℓ0 2
      have hfano := condEntropyRVReal_sub_log_two_le_mul_error (U := M_rv) (V := XK_rv) (P := P)
        hM_card hM_meas.aemeasurable hXK_meas.aemeasurable
        (gHat := fun xk : (Fin n → X) × Key ↦ (C n).decoder xk.1 xk.2)
        (measurable_of_finite_singleton _)
      have herr_eq : P.real {z : Ω | (C n).decoder (XK_rv z).1 (XK_rv z).2 ≠ M_rv z} =
          watermarkAvgError pS (C n) := by
        simpa [P, XK_rv, M_rv] using (watermarkAvgError_eq_measureReal pS (C n)).symm
      rw [herr_eq] at hfano
      have hHM : shannonEntropyRVReal M_rv P = (ℓ n : ℝ) * Real.log 2 := by
        rw [shannonEntropyRVReal_def,
          show P.map M_rv = (PMF.uniformFintype Msg).toMeasure from by
            rw [← inducedCodeJointPMF_map_fst pS (C n),
              ← PMF.toMeasure_map M_rv (inducedCodeJointPMF pS (C n)) hM_meas],
          shannonEntropyReal_toMeasure,
          (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Msg)).mpr rfl,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_pow]
      have hHMK : condEntropyRVReal M_rv K_rv P = shannonEntropyRVReal M_rv P := by
        have hMK_eq : (inducedCodeJointPMF pS (C n)).map (fun z : Ω ↦ (z.1, z.2.1)) =
            (PMF.uniformFintype Msg).prod (PMF.uniformFintype Key) := by
          ext ⟨m, k⟩
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _) fun _ _ hm' ↦ by simp [hm'.symm]]
          rw [Fintype.sum_prod_type,
            Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun _ _ hk' ↦ by simp [hk'.symm]]
          dsimp only
          simp only [↓reduceIte, PMF.prod_apply]
          rw [Fintype.sum_prod_type]
          simp_rw [fun sSeq xSeq ↦ inducedCodeJointPMF_apply_eq_mul pS (C n) m k sSeq xSeq,
            mul_assoc, ← Finset.mul_sum]
          have hsum_sx : (∑ sSeq : Fin n → S, stateSeqPMF pS n sSeq *
              ∑ xSeq : Fin n → X, (C n).channel ((C n).encoder sSeq m k, sSeq) xSeq) = 1 := by
            simp_rw [show ∀ sSeq, (∑ xSeq, (C n).channel ((C n).encoder sSeq m k, sSeq) xSeq) = 1
              from fun sSeq ↦ by rw [← ((C n).channel _).tsum_coe, tsum_fintype], mul_one]
            rw [← (stateSeqPMF pS n).tsum_coe, tsum_fintype]
          rw [hsum_sx, mul_one, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [condEntropyRVReal_def,
          show P.map (fun z ↦ (M_rv z, K_rv z)) =
            ((PMF.uniformFintype Msg).prod (PMF.uniformFintype Key)).toMeasure from by
          rw [← hMK_eq, PMF.toMeasure_map _ _ (hM_meas.prodMk hK_meas)],
          toMeasure_pmfProd, condEntropyReal_prod, shannonEntropyRVReal_def,
          show P.map M_rv = (PMF.uniformFintype Msg).toMeasure from by
            rw [← inducedCodeJointPMF_map_fst pS (C n),
              ← PMF.toMeasure_map M_rv (inducedCodeJointPMF pS (C n)) hM_meas]]
      have hMI : condMutualInfoRVReal M_rv X_rv K_rv P =
          condEntropyRVReal M_rv K_rv P - condEntropyRVReal M_rv XK_rv P := by
        rw [condMutualInfoRVReal_eq_cond_sub hM_meas.aemeasurable hX_meas.aemeasurable
          hK_meas.aemeasurable]
      have hMI_le :
          condMutualInfoRVReal M_rv X_rv K_rv P ≤ (n : ℝ) * Real.log (Fintype.card X) := by
        rw [condMutualInfoRVReal_comm hM_meas.aemeasurable hX_meas.aemeasurable
            hK_meas.aemeasurable,
          condMutualInfoRVReal_eq_cond_sub hX_meas.aemeasurable hM_meas.aemeasurable
            hK_meas.aemeasurable]
        have hle_X : condEntropyRVReal X_rv K_rv P ≤ (n : ℝ) * Real.log (Fintype.card X) := by
          refine (condEntropyRVReal_le_shannonEntropyRVReal hX_meas.aemeasurable
            hK_meas.aemeasurable).trans ?_
          rw [shannonEntropyRVReal_def]
          refine (shannonEntropyReal_le_log_card _).trans_eq ?_
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
        have hnn := condEntropyRVReal_nonneg X_rv (fun z ↦ (M_rv z, K_rv z)) P
        linarith
      have hlog_card : Real.log ((Fintype.card Msg : ℝ) - 1) ≤ (ℓ n : ℝ) * Real.log 2 := by
        have hle : (Fintype.card Msg : ℝ) - 1 ≤ (2 : ℝ) ^ (ℓ n) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; linarith
        have hpos1 : (0 : ℝ) < (Fintype.card Msg : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (Fintype.card Msg : ℝ) := by exact_mod_cast hM_card
          linarith
        calc Real.log ((Fintype.card Msg : ℝ) - 1)
            ≤ Real.log ((2 : ℝ) ^ (ℓ n)) := Real.log_le_log hpos1 hle
          _ = (ℓ n : ℝ) * Real.log 2 := Real.log_pow 2 (ℓ n)
      have hcore : (1 - watermarkAvgError pS (C n)) * ((ℓ n : ℝ) * Real.log 2) ≤
          (n : ℝ) * Real.log (Fintype.card X) + Real.log 2 := by
        have h5 : watermarkAvgError pS (C n) * Real.log ((Fintype.card Msg : ℝ) - 1) ≤
            watermarkAvgError pS (C n) * ((ℓ n : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_card (watermarkAvgError_nonneg _ _)
        linarith
      have hdiv : (1 - watermarkAvgError pS (C n)) * (ℓ n : ℝ) ≤
          ((n : ℝ) * Real.log (Fintype.card X) + Real.log 2) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr (by linarith [hcore])
      rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hn_pos]
      have hrhs : (Real.log (Fintype.card X) / Real.log 2 + 1 / (n : ℝ)) * (n : ℝ) =
          ((n : ℝ) * Real.log (Fintype.card X) + Real.log 2) / Real.log 2 := by
        field_simp [hlog2.ne', hn_pos.ne']
      linarith [hdiv, hrhs]
  have hlim_lhs : Tendsto (fun n : ℕ ↦ (1 - watermarkAvgError pS (C n)) * ((ℓ n : ℝ) / n))
      atTop (nhds L) := by
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul hL
  have hlim_rhs : Tendsto (fun n : ℕ ↦ Real.logb 2 (Fintype.card X) + 1 / (n : ℝ))
      atTop (nhds (Real.logb 2 (Fintype.card X))) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := Real.logb 2 (Fintype.card X))).add
        tendsto_one_div_atTop_nhds_zero_nat
  exact hRL.trans (le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun n ↦
    if hn : 1 ≤ n then hcode n hn else by
      have : n = 0 := by omega
      subst this; simpa using hlog_nn)

/-- Achievability direction: `singleLetterCapacity ≤ covertWatermarkCapacity`. -/
theorem singleLetterCapacity_le_covertWatermarkCapacity {X S : Type*} [Fintype X] [Fintype S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) :
    singleLetterCapacity pS pXGivenS ≤ covertWatermarkCapacity pS pXGivenS := by
  have hbdd : BddAbove {R : ℝ | ∃ R_K : ℝ, IsAchievableRatePair pS pXGivenS R R_K} :=
    ⟨Real.logb 2 (Fintype.card X), fun _ ⟨_, h⟩ ↦ isAchievableRatePair_le_logb_card pS pXGivenS h⟩
  rw [singleLetterCapacity_def]
  refine csSup_le ⟨0, zero_mem_singleLetterFeasibleRates pS pXGivenS⟩ ?_
  rintro r hr; rw [mem_singleLetterFeasibleRates_iff] at hr
  rcases hr with ⟨U, _, pUGivenS, W, hcov, rfl⟩
  by_cases h0 : 0 ≤ miUX (singleLetterJointPMF pS pUGivenS W) -
      miUS (singleLetterJointPMF pS pUGivenS W)
  · rw [covertWatermarkCapacity_def]
    exact le_csSup hbdd ⟨miUXGivenS (singleLetterJointPMF pS pUGivenS W),
      isAchievableRatePair_of_isCovertSingleLetter pS pXGivenS pUGivenS W hcov h0⟩
  · exact (not_le.mp h0).le.trans (covertWatermarkCapacity_nonneg pS pXGivenS)

/-- Non-vacuity witness on `Bool`: uniform state `pS`, uniform noisy cover token law `pXGivenS`,
and binary auxiliary `U = Bool` satisfy `IsCovertSingleLetter` and achieve rate pair `(1, 1)`. -/
theorem exists_bool_achievable_watermark_rate :
    let pS : PMF Bool := PMF.uniformFintype Bool
    let pXGivenS : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
    let pUGivenS : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
    let W : DiscreteChannel (Bool × Bool) Bool := fun p ↦ PMF.pure p.1
    IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
      miUX (singleLetterJointPMF pS pUGivenS W) - miUS (singleLetterJointPMF pS pUGivenS W) = 1 ∧
      miUXGivenS (singleLetterJointPMF pS pUGivenS W) = 1 ∧
      IsAchievableRatePair pS pXGivenS 1 1 := by
  intro pS pXGivenS pUGivenS W
  have h22 : (2 : ℝ≥0∞) * (2⁻¹ * 2⁻¹) = 2⁻¹ := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h24 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W := by
    rw [isCovertSingleLetter_iff]; intro x s
    simp only [pS, pXGivenS, pUGivenS, W, PMF.uniformFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, PMF.pure_apply]
    rw [Finset.sum_eq_single x (fun u _ hu ↦ by simp [Ne.symm hu]) (by simp)]
    simp
  have hmargin : (singleLetterJointPMF pS pUGivenS W).map (fun z ↦ (z.1, z.2.2)) =
      (PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool) := by
    ext ⟨u, s⟩
    rw [map_fst_snd_snd_singleLetterJointPMF, PMF.map_apply, tsum_eq_single (s, u) (fun ⟨s', u'⟩
      hne ↦ by have : (u, s) ≠ (u', s') := fun h ↦ hne (by cases h; rfl); simp [this])]
    simp [channelJointPMF_apply, PMF.prod_apply, pS, pUGivenS, PMF.uniformFintype_apply]
  have hux : (singleLetterJointPMF pS pUGivenS W).map (fun z ↦ (z.1, z.2.1)) =
      (PMF.uniformFintype Bool).map fun b ↦ (b, b) := by
    ext ⟨u, x⟩
    rw [PMF.map_apply, tsum_prod', tsum_fintype, PMF.map_apply, tsum_fintype]
    simp_rw [tsum_prod', tsum_fintype, singleLetterJointPMF_apply]
    cases u <;> cases x <;>
      simp [pS, pUGivenS, W, PMF.uniformFintype_apply, PMF.pure_apply, h22]
  have hmiUS : miUS (singleLetterJointPMF pS pUGivenS W) = 0 := by
    rw [miUS_def, map_fst_singleLetterJointPMF, map_snd_snd_singleLetterJointPMF, hmargin]
    have hpU : channelOutputPMF pS pUGivenS = PMF.uniformFintype Bool := by
      ext u; cases u <;>
        simp [channelOutputPMF_apply_fintype, pS, pUGivenS, PMF.uniformFintype_apply, h22]
    have hprod_ent : pmfEntropyBase 2 ((PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool)) =
        pmfEntropyBase 2 (PMF.uniformFintype Bool) +
          pmfEntropyBase 2 (PMF.uniformFintype Bool) := by
      rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
        ← pmfShannonEntropyReal_def, show (PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool) =
          PMF.uniformFintype (Bool × Bool) from by
        ext ⟨a, b⟩; cases a <;> cases b <;>
          simp [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_bool, h24],
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Bool × Bool))).mpr rfl,
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
        Fintype.card_prod, Fintype.card_bool, Nat.cast_ofNat,
        show Real.log ((2 * 2 : ℕ) : ℝ) = Real.log 2 + Real.log 2 by
          rw [show ((2 * 2 : ℕ) : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]]
      ring
    rw [hpU, hprod_ent]; ring
  have hmiUX : miUX (singleLetterJointPMF pS pUGivenS W) = 1 := by
    have hpU : channelOutputPMF pS pUGivenS = PMF.uniformFintype Bool := by
      ext u; cases u <;>
        simp [channelOutputPMF_apply_fintype, pS, pUGivenS, PMF.uniformFintype_apply, h22]
    have hpX : (singleLetterJointPMF pS pUGivenS W).map (fun z ↦ z.2.1) =
        PMF.uniformFintype Bool := by
      rw [hcov.map_token]; ext x; cases x <;>
        simp [channelOutputPMF_apply_fintype, pS, pXGivenS, PMF.uniformFintype_apply, h22]
    have hinj : Function.Injective (fun b : Bool ↦ (b, b)) := fun _ _ h ↦ congrArg Prod.fst h
    have hent_ux : pmfEntropyBase 2 ((PMF.uniformFintype Bool).map fun b ↦ (b, b)) =
        pmfEntropyBase 2 (PMF.uniformFintype Bool) := by
      rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
        ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_of_injective _ hinj]
    have hent1 : pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
      rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
        Fintype.card_bool, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne']
    rw [miUX_def, map_fst_singleLetterJointPMF, hpU, hpX, hux, hent_ux, hent1]; ring
  have hfull_ent : pmfEntropyBase 2 (singleLetterJointPMF pS pUGivenS W) = 2 := by
    have heq : singleLetterJointPMF pS pUGivenS W =
        ((PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool)).map
          (fun p : Bool × Bool ↦ (p.1, p.1, p.2)) := by
      ext ⟨u, x, s⟩
      rw [singleLetterJointPMF_apply, PMF.map_apply, tsum_prod', tsum_fintype]
      by_cases hux_eq : u = x
      · subst hux_eq
        rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _) fun a _ ha ↦ by
          rw [tsum_fintype]; exact Finset.sum_eq_zero fun b _ ↦ by
            simp [show (u, u, s) ≠ (a, a, b) from fun h ↦ ha (congrArg Prod.fst h).symm]]
        rw [tsum_fintype, Finset.sum_eq_single_of_mem s (Finset.mem_univ _) fun b _ hb ↦ by
          simp [show (u, u, s) ≠ (u, u, b) from fun h ↦ hb (congrArg (fun z ↦ z.2.2) h).symm]]
        simp [pS, pUGivenS, W, PMF.prod_apply, PMF.uniformFintype_apply, PMF.pure_apply]
      · have h0 : ∀ a b : Bool, (u, x, s) ≠ (a, a, b) := fun a b h ↦ hux_eq (by cases h; rfl)
        simp [W, PMF.pure_apply, Ne.symm hux_eq, h0]
    have hinj : Function.Injective (fun p : Bool × Bool ↦ (p.1, p.1, p.2)) :=
      fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [heq, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_map_of_injective _ hinj,
      show (PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool) =
        PMF.uniformFintype (Bool × Bool) from by
        ext ⟨a, b⟩; cases a <;> cases b <;>
          simp [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_bool, h24],
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Bool × Bool))).mpr rfl,
      Fintype.card_prod, Fintype.card_bool, Nat.cast_ofNat,
      show Real.log ((2 * 2 : ℕ) : ℝ) = 2 * Real.log 2 by
        rw [show ((2 * 2 : ℕ) : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]; ring,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  have hmiUXGivenS : miUXGivenS (singleLetterJointPMF pS pUGivenS W) = 1 := by
    have h1 := miUXS_eq_miUS_add_miUXGivenS (singleLetterJointPMF pS pUGivenS W)
    have hpU : channelOutputPMF pS pUGivenS = PMF.uniformFintype Bool := by
      ext u; cases u <;>
        simp [channelOutputPMF_apply_fintype, pS, pUGivenS, PMF.uniformFintype_apply, h22]
    have hpXS : (singleLetterJointPMF pS pUGivenS W).map Prod.snd =
        (PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool) := by
      rw [show (Prod.snd : Bool × Bool × Bool → Bool × Bool) =
          Prod.swap ∘ (fun z ↦ (z.2.2, z.2.1)) from rfl, ← PMF.map_comp,
        isCovertSingleLetter_iff_map.mp hcov]
      ext ⟨x, s⟩
      rw [PMF.map_apply, tsum_eq_single (s, x) (fun ⟨s', x'⟩ hne ↦ by
        have : (x, s) ≠ (x', s') := fun h ↦ hne (by cases h; rfl); simp [this])]
      simp [channelJointPMF_apply, PMF.prod_apply, pS, pXGivenS, PMF.uniformFintype_apply]
    have hent1 : pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
      rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
        Fintype.card_bool, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne']
    have hent2 :
        pmfEntropyBase 2 ((PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool)) = 2 := by
      rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
        show (PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool) =
          PMF.uniformFintype (Bool × Bool) from by
          ext ⟨a, b⟩; cases a <;> cases b <;>
            simp [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_bool, h24],
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Bool × Bool))).mpr rfl,
        Fintype.card_prod, Fintype.card_bool, Nat.cast_ofNat,
        show Real.log ((2 * 2 : ℕ) : ℝ) = 2 * Real.log 2 by
          rw [show ((2 * 2 : ℕ) : ℝ) = 2 * 2 by norm_num,
            Real.log_mul (by norm_num) (by norm_num)]; ring,
        mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    have hmiUXS : miUXS (singleLetterJointPMF pS pUGivenS W) = 1 := by
      rw [miUXS_def, map_fst_singleLetterJointPMF, hpU, hpXS, hent1, hent2, hfull_ent]; ring
    linarith
  have hach := isAchievableRatePair_of_isCovertSingleLetter pS pXGivenS pUGivenS W hcov
    (by linarith)
  rw [hmiUX, hmiUS, sub_zero, hmiUXGivenS] at hach
  exact ⟨hcov, by linarith, hmiUXGivenS, hach⟩

end MainAchievability

end Papers.arxiv_2605_16709

end

end
