module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Vatedka, Venkat Chandar, Aslan
   Tchamkerten, "Local Decoding in Distributed Compression", arXiv:2204.07518 (v1),
   https://arxiv.org/abs/2204.07518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07518.MultiSourceLocalCoding

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2204.07518v1`)

Instantiates the main converse, achievability, non-confusable strong-locality, and multi-source
theorems of *Random Access in Distributed Source Coding* (`arXiv:2204.07518v1`) on concrete
non-degenerate sources (`zChannelExamplePMF`, `perfectBinaryChannelPMF`, and
`parityThreeSourcePMF`):
- `nonvacuity_thm_converse_zChannel`: instantiates Theorem 2 (`thm_converse_general_distributed`)
  on the asymmetric Z-channel source `zChannelExamplePMF` (which is $\mathcal{X}$-confusable
  without full support).
- `nonvacuity_thm_achievability_zChannel`: instantiates Theorem 4
  (`thm_achievability`) on `zChannelExamplePMF` at interior rate pair `(2, 2)`.
- `nonvacuity_thm_yconfusable_necessary_perfectBinaryChannel`: instantiates Theorem 3
  (`thm_yconfusable_necessary`) on the noiseless binary source `perfectBinaryChannelPMF`.
- `nonvacuity_thm_ext2_parityThreeSource`: instantiates Theorem 6
  (`thm_ext2_nonconfusable_multisource`) on the 3-source binary parity distribution
  `parityThreeSourcePMF` ($X_1 = X_2 \oplus X_3$), which is pairwise $\mathcal{X}_1$-confusable
  with every auxiliary source yet not jointly $\mathcal{X}_1$-confusable.
- `nonvacuity_thm_ext3_parityThreeSource`: instantiates Theorem 7
  (`thm_ext3_achievability_multisource`) on `parityThreeSourcePMF` at interior rate triple
  `fun _ ↦ 2`.
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

section NonVacuityWitnesses

private lemma negMulLog_le_one_sub {u : ℝ} (hu : 0 ≤ u) : Real.negMulLog u ≤ 1 - u := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)) hpos.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    rw [Real.negMulLog_def]; linarith

private lemma pmfEntropyBase_two_bool_lt_two (q : PMF Bool) : pmfEntropyBase 2 q < 2 := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hq1 : ∑ x : Bool, q x = 1 := by simpa using q.tsum_coe
  have hq_sum : ∑ x : Bool, (q x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top q _), hq1]; simp
  rw [pmfEntropyBase_def, Nat.cast_ofNat, div_lt_iff₀ hlog2_pos]
  have hsum := Finset.sum_le_sum fun (b : Bool) (_ : b ∈ Finset.univ) ↦
    negMulLog_le_one_sub (u := (q b).toReal) ENNReal.toReal_nonneg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat, hq_sum] at hsum
  linarith

private lemma entropyX_zChannelExamplePMF_eq_one : entropyX zChannelExamplePMF = 1 := by
  have hlog2_pos : 0 < Real.log (2 : ℕ) := by norm_num; exact Real.log_pos one_lt_two
  rw [entropyX_def, pmfEntropyBase_def, Nat.cast_ofNat]
  have hfalse : (marginalX zChannelExamplePMF false).toReal = 1 / 2 := by
    rw [marginalX_toReal_apply, Fintype.sum_bool]; simp
  have htrue : (marginalX zChannelExamplePMF true).toReal = 1 / 2 := by
    rw [marginalX_toReal_apply, Fintype.sum_bool]; simp; norm_num
  rw [Fintype.sum_bool, hfalse, htrue, Real.negMulLog_def]
  dsimp only
  rw [one_div, Real.log_inv]
  field_simp [hlog2_pos.ne']
  ring

private lemma zChannelExamplePMF_pos_marginals :
    (∀ x : Bool, 0 < marginalX zChannelExamplePMF x) ∧
      (∀ y : Bool, 0 < marginalY zChannelExamplePMF y) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · cases x
    · exact lt_of_lt_of_le (by simp) (le_marginalX zChannelExamplePMF false false)
    · exact lt_of_lt_of_le (by simp) (le_marginalX zChannelExamplePMF true true)
  · cases y
    · exact lt_of_lt_of_le (by simp) (le_marginalY zChannelExamplePMF false false)
    · exact lt_of_lt_of_le (by simp) (le_marginalY zChannelExamplePMF true true)

private lemma perfectBinaryChannelPMF_pos_marginals :
    (∀ x : Bool, 0 < marginalX perfectBinaryChannelPMF x) ∧
      (∀ y : Bool, 0 < marginalY perfectBinaryChannelPMF y) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · cases x
    · exact lt_of_lt_of_le (by simp) (le_marginalX perfectBinaryChannelPMF false false)
    · exact lt_of_lt_of_le (by simp) (le_marginalX perfectBinaryChannelPMF true true)
  · cases y
    · exact lt_of_lt_of_le (by simp) (le_marginalY perfectBinaryChannelPMF false false)
    · exact lt_of_lt_of_le (by simp) (le_marginalY perfectBinaryChannelPMF true true)

/-- **Non-vacuity witness for Theorem 2 (`thm_converse_general_distributed`)** on the asymmetric
Z-channel source `zChannelExamplePMF` (which has positive marginals and is
$\mathcal{X}$-confusable without full support) at the positive sub-entropy rate
$R_1 = 1/2 < 1 = H(X)$. -/
theorem nonvacuity_thm_converse_zChannel :
    (∀ x : Bool, 0 < marginalX zChannelExamplePMF x) ∧
    (∀ y : Bool, 0 < marginalY zChannelExamplePMF y) ∧
    (1 / 2 : ℝ) < entropyX zChannelExamplePMF ∧
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (n k₁ k₂ : ℕ), 1 ≤ n → (k₁ : ℝ) ≤ (n : ℝ) * (1 / 2) →
      ∀ C : LocalDistributedCode Bool Bool n k₁ k₂,
        δ₀ * (2 : ℝ) ^ (-c * (C.wcLocality : ℝ)) ≤ C.locErrorProb zChannelExamplePMF := by
  have hR₁ : (1 / 2 : ℝ) < entropyX zChannelExamplePMF := by
    rw [entropyX_zChannelExamplePMF_eq_one]; norm_num
  obtain ⟨δ₀, hδ₀, c, hc, hthm⟩ := thm_converse_general_distributed zChannelExamplePMF
    zChannelExamplePMF_isXConfusable_and_not_full_support.1 hR₁
  exact ⟨zChannelExamplePMF_pos_marginals.1, zChannelExamplePMF_pos_marginals.2, hR₁,
    δ₀, hδ₀, c, hc, hthm⟩

/-- **Non-vacuity witness for Theorem 4 (`thm_achievability`)** on
`zChannelExamplePMF` at interior rate pair `(2, 2)`. -/
theorem nonvacuity_thm_achievability_zChannel :
    ∃ (N₀ : ℕ) (c' : ℝ) (C₂ : ℕ) (ε₀ : ℝ) (b₀ : ℕ) (β γ₂ : ℝ),
      1 ≤ N₀ ∧ 0 < c' ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ 0 < β ∧ 0 < γ₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (k₁ k₂ : ℕ)
          (enc₁ : (Fin n → Bool) → (Fin k₁ → Bool))
          (enc₂ : (Fin n → Bool) → (Fin k₂ → Bool)),
          (k₁ : ℝ) ≤ (n : ℝ) * 2 ∧
          (k₂ : ℝ) ≤ (n : ℝ) * 2 ∧
          ∀ η : ℝ, (2 : ℝ) ^ (-(2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ))) ≤ η → η < 1 →
            let ℓ_d := targetDecodingLevel η
            1 ≤ ℓ_d ∧
            ∃ C : LocalDistributedCode Bool Bool n k₁ k₂,
              C.enc₁ = enc₁ ∧ C.enc₂ = enc₂ ∧
              (C.wcLocality : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
              C.locErrorProb zChannelExamplePMF ≤ η := by
  have hSW : InSlepianWolfInterior zChannelExamplePMF 2 2 :=
    inSlepianWolfInterior_of_gt_marginals
      (pmfEntropyBase_two_bool_lt_two (marginalX zChannelExamplePMF))
      (pmfEntropyBase_two_bool_lt_two (marginalY zChannelExamplePMF))
  obtain ⟨N₀, c', C₂, ε₀, b₀, β, γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hγ₂, hn⟩ :=
    thm_achievability zChannelExamplePMF hSW
  refine ⟨N₀, c', C₂, ε₀, b₀, β, γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hγ₂, ?_⟩
  intro n h_n
  obtain ⟨k₁, k₂, enc₁, enc₂, hk₁, hk₂, hη⟩ := hn n h_n
  refine ⟨k₁, k₂, enc₁, enc₂, hk₁, hk₂, fun η hη_lo hη_hi ↦ ?_⟩
  obtain ⟨hℓ_d, C, henc₁, henc₂, _, hpoly, _, herr⟩ := hη η hη_lo hη_hi
  exact ⟨hℓ_d, C, henc₁, henc₂, hpoly, herr⟩

/-- **Non-vacuity witness for Theorem 3 (`thm_yconfusable_necessary`)** on the noiseless binary
channel `perfectBinaryChannelPMF` (which has full positive marginals and is not
$\mathcal{X}$-confusable). -/
theorem nonvacuity_thm_yconfusable_necessary_perfectBinaryChannel :
    (∀ x : Bool, 0 < marginalX perfectBinaryChannelPMF x) ∧
    (∀ y : Bool, 0 < marginalY perfectBinaryChannelPMF y) ∧
    ∃ R₁ : ℝ, R₁ < entropyX perfectBinaryChannelPMF ∧
      IsAchievableWithStrongLocality perfectBinaryChannelPMF R₁
        (entropyY perfectBinaryChannelPMF) :=
  ⟨perfectBinaryChannelPMF_pos_marginals.1, perfectBinaryChannelPMF_pos_marginals.2,
    thm_yconfusable_necessary perfectBinaryChannelPMF perfectBinaryChannelPMF_pos_marginals.1
      perfectBinaryChannelPMF_not_isXConfusable⟩

/-- **Non-vacuity witness for Theorem 6 (`thm_ext2_nonconfusable_multisource`)** on the 3-source
binary parity distribution `parityThreeSourcePMF` ($X_1 = X_2 \oplus X_3$), which has positive
marginals on all 3 sources and is pairwise $\mathcal{X}_1$-confusable yet not jointly
$\mathcal{X}_1$-confusable. -/
theorem nonvacuity_thm_ext2_parityThreeSource :
    (∀ (j : Fin 3) (b : Bool), 0 < marginalSource parityThreeSourcePMF j b) ∧
    ∃ R₁ : ℝ, R₁ < sourceEntropy parityThreeSourcePMF 0 ∧
      IsMultiAchievableWithStrongLocality parityThreeSourcePMF
        (fun j : Fin 3 ↦ if j = 0 then R₁ else sourceEntropy parityThreeSourcePMF j) := by
  obtain ⟨R₁, hR₁, _, hach⟩ := thm_ext2_nonconfusable_multisource parityThreeSourcePMF
    (marginalSource_parityThreeSourcePMF_pos 0)
    parityThreeSourcePMF_pairwise_and_not_joint_confusable.2
  exact ⟨marginalSource_parityThreeSourcePMF_pos, R₁, hR₁, hach⟩

/-- **Non-vacuity witness for Theorem 7 (`thm_ext3_achievability_multisource`)** on the 3-source
binary parity distribution `parityThreeSourcePMF` at interior rate triple `fun _ ↦ 2`. -/
theorem nonvacuity_thm_ext3_parityThreeSource :
    (∀ (j : Fin 3) (b : Bool), 0 < marginalSource parityThreeSourcePMF j b) ∧
    ∃ (N₀ : ℕ) (c' : ℝ) (C₂ : ℕ) (ε₀ : ℝ) (b₀ : ℕ) (β Γ₂ : ℝ),
      1 ≤ N₀ ∧ 0 < c' ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ (4 : ℝ) ≤ β ∧ 0 < Γ₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (kBits : Fin 3 → ℕ)
          (enc : ∀ j : Fin 3, (Fin n → Bool) → (Fin (kBits j) → Bool)),
          (∀ j : Fin 3, (kBits j : ℝ) ≤ (n : ℝ) * 2) ∧
          ∀ η : ℝ, (2 : ℝ) ^ (-(2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ))) ≤ η → η < 1 →
            let ℓ_d := targetDecodingLevel η
            1 ≤ ℓ_d ∧
            ∃ C : LocalMultiSourceCode (fun _ : Fin 3 ↦ Bool) n kBits,
              C.enc = enc ∧
              (C.wcLocality : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
              C.locErrorProb parityThreeSourcePMF ≤ η := by
  have hSW : InMultiSlepianWolfInterior parityThreeSourcePMF (fun _ : Fin 3 ↦ (2 : ℝ)) :=
    inMultiSlepianWolfInterior_of_gt_marginals fun j ↦
      pmfEntropyBase_two_bool_lt_two (marginalSource parityThreeSourcePMF j)
  obtain ⟨N₀, c', C₂, ε₀, b₀, β, Γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hγ₂, hn⟩ :=
    thm_ext3_achievability_multisource parityThreeSourcePMF hSW
  refine ⟨marginalSource_parityThreeSourcePMF_pos, N₀, c', C₂, ε₀, b₀, β, Γ₂,
    hN₀, hc', hε₀, hε₀_le, hb₀, by norm_num at hβ; exact hβ, hγ₂, ?_⟩
  intro n h_n
  obtain ⟨kBits, enc, hk, hη⟩ := hn n h_n
  refine ⟨kBits, enc, hk, fun η hη_lo hη_hi ↦ ?_⟩
  obtain ⟨hℓ_d, C, henc, _, hpoly, _, herr⟩ := hη η hη_lo hη_hi
  exact ⟨hℓ_d, C, henc, hpoly, herr⟩

end NonVacuityWitnesses

end Papers.arxiv_2204_07518

end
