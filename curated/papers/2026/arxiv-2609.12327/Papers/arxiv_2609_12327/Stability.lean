module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Wan, "LoRA-RC: Reservoir Computing
   with Low-Rank Adaptation", arXiv:2609.12327 (v1), https://arxiv.org/abs/2609.12327. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12327.Algorithms

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Admissible-Set Invariance and Uniform Incremental ISS Analysis for LoRA-RC

Formalization of the per-step admissible-set invariance lemma,
uniform incremental input-to-state stability (`\delta`ISS) theorem, recurrent step-variation
bound, and prediction
sensitivity bound for Wenbin Wan, *LoRA-RC: Reservoir
Computing with Low-Rank Adaptation* (`arXiv:2609.12327v1`).

## Main declarations

- **Readout norm invariance (Section 3.2, line 300)**: `readoutUpdate_norm_le` and
  `onlineRun_Wout_norm_le`.
- **Admissible-set invariance**:
  `admissible_invariance` and `onlineRun_admissible_invariance`.
- **Per-step contraction & rate (Section 3.3)**: `loraRecurrent_spectralNorm_le_of_mem`,
  `loraRecurrent_spectralNorm_le`, `contractionRate`, `contractionRate_nonneg`,
  `contractionRate_lt_one`, and `one_sub_contractionRate_pos`.
- **Uniform `\delta`ISS & corollaries**: `reservoirStep_diff_le`,
  `reservoirTrajectory_diff_sum_le`, `uniform_diss`, `cor_rate`, `onlineRun_cor_rate`, and
  `cor_prediction_sensitivity`.
- **Intended-domain non-vacuity**: `nonvacuous_lorarc_witness`.

## Source correspondence

Corresponds to `z_main.tex` (`arXiv:2609.12327v1`), Section 3:
- Section 3.2 (line 300): `readoutUpdate_norm_le` and `onlineRun_Wout_norm_le`.
- Section 3.3, Lemma 1: `admissible_invariance` and
  `onlineRun_admissible_invariance`.
- Section 3.3, Theorem 1:
  `loraRecurrent_spectralNorm_le`, `contractionRate`, `contractionRate_lt_one`,
  `reservoirStep_diff_le`, `reservoirTrajectory_diff_sum_le`, and `uniform_diss`.
- Section 3.3, Corollary 1: `cor_rate` and `onlineRun_cor_rate`.
- Section 3.3, Corollary 2: `cor_prediction_sensitivity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_12327

open scoped Matrix

/-! ### 1. Readout Norm and Admissible-Set Invariance -/

section Invariance

/-- Every projected readout update step satisfies
`‖W^{out}_{k+1}‖ ≤ R̄` (Section 3.2, line 300). -/
theorem readoutUpdate_norm_le {q n : ℕ} {Rbar : ℝ} (hR : 0 < Rbar)
    (Wout : Matrix (Fin q) (Fin n) ℝ) (e : EuclideanSpace ℝ (Fin q))
    (rNext : EuclideanSpace ℝ (Fin n)) (ηR ε : ℝ) :
    spectralNorm (readoutProj q n hR (readoutPreProj Wout e rNext ηR ε)) ≤ Rbar :=
  (mem_spectralBall_iff).mp (readoutProj_mem q n hR (readoutPreProj Wout e rNext ηR ε))

/-- Under `onlineRun`, if `‖W^{out}_0‖ ≤ R̄`, then `‖W^{out}_k‖ ≤ R̄` for all `k ≥ 0`
(Section 3.2, line 300). -/
theorem onlineRun_Wout_norm_le {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    (α ηR ηM β ε lamM : ℝ) (σ σ' : ℝ → ℝ)
    (freeze : ℕ → Bool)
    (st₀ : OnlineState n q r) (hWout₀ : spectralNorm st₀.Wout ≤ Rbar)
    (s : ℕ → EuclideanSpace ℝ (Fin p))
    (yNext : ℕ → EuclideanSpace ℝ (Fin q)) (k : ℕ) :
    spectralNorm
      ((onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k).Wout) ≤ Rbar := by
  induction k with
  | zero =>
    rw [onlineRun_zero]
    exact hWout₀
  | succ k _ =>
    rw [onlineRun_succ]
    dsimp only
    cases freeze k
    · simp only [Bool.false_eq_true, ↓reduceIte, onlineStep_Wout]
      exact readoutUpdate_norm_le hR _ _ _ _ _
    · simp only [↓reduceIte, frozenOnlineStep_Wout]
      exact readoutUpdate_norm_le hR _ _ _ _ _

/-- **Lemma 1**: under Assumptions 3–5 (`IsAdmissibleInit` and
`IsValidCoreUpdate`) and `0 < β ≤ 1`, both the fast core `M̂_k` and the applied core `M_k` remain
in the admissible set `ℳ` for all `k ≥ 0`. -/
theorem admissible_invariance {r : ℕ} {κ₀ κ β : ℝ} (hκ : κ₀ < κ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hInit : IsAdmissibleInit (Mhat 0) (M 0) κ₀ κ)
    (hUpd : IsValidCoreUpdate β (admissibleProj r hκ) Mhat M) (k : ℕ) :
    Mhat k ∈ admissibleSet r κ₀ κ ∧ M k ∈ admissibleSet r κ₀ κ := by
  induction k with
  | zero =>
    exact hInit
  | succ k ih =>
    rcases hUpd k with ⟨hMhat_eq, hM_eq⟩ | ⟨Mtilde, hMhat_proj, hM_filt⟩
    · exact ⟨hMhat_eq ▸ ih.1, hM_eq ▸ ih.2⟩
    · have hMhat_mem : Mhat (k + 1) ∈ admissibleSet r κ₀ κ := by
        rw [hMhat_proj]
        exact admissibleProj_mem r hκ Mtilde
      have hM_mem : M (k + 1) ∈ admissibleSet r κ₀ κ := by
        rw [hM_filt, filterCoreStep_def]
        exact convex_admissibleSet r κ₀ κ ih.2 hMhat_mem (sub_nonneg.mpr hβ1) hβ0.le
          (sub_add_cancel 1 β)
      exact ⟨hMhat_mem, hM_mem⟩

/-- Specialization of Lemma 1 to `onlineRun`. -/
theorem onlineRun_admissible_invariance {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    {α ηR ηM β ε lamM : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (σ σ' : ℝ → ℝ) (freeze : ℕ → Bool)
    (st₀ : OnlineState n q r) (hInit : IsAdmissibleInit st₀.Mhat st₀.M κ₀ κ)
    (s : ℕ → EuclideanSpace ℝ (Fin p))
    (yNext : ℕ → EuclideanSpace ℝ (Fin q)) (k : ℕ) :
    (onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k).Mhat ∈
        admissibleSet r κ₀ κ ∧
      (onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k).M ∈
        admissibleSet r κ₀ κ := by
  have hInit' : IsAdmissibleInit
      ((onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext 0).Mhat)
      ((onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext 0).M) κ₀ κ := by
    rw [onlineRun_zero]
    exact hInit
  have hupd :=
    onlineRun_isValidCoreUpdate W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext
  dsimp only at hupd
  exact admissible_invariance hκ hβ0 hβ1
    (Mhat := fun k ↦
      (onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k).Mhat)
    (M := fun k ↦
      (onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k).M)
    hInit' hupd k

end Invariance

/-! ### 2. Per-Step Contraction Bound and Contraction Rate `a = (1 - α) + α κ < 1` -/

section ContractionBound

/-- Whenever `‖W₀‖ ≤ κ₀`, `U, V` have orthonormal columns, and `M ∈ ℳ`, the adapted recurrent
matrix `W = W₀ + U M Vᵀ` satisfies `‖W‖ ≤ κ` (`\label{thm:uniform_diss}` proof, lines 455–467). -/
theorem loraRecurrent_spectralNorm_le_of_mem {n r : ℕ} {κ₀ κ : ℝ}
    {W₀ : Matrix (Fin n) (Fin n) ℝ} {U V : Matrix (Fin n) (Fin r) ℝ}
    {M : Matrix (Fin r) (Fin r) ℝ}
    (hW₀ : IsBaseStable W₀ κ₀) (hUV : HasOrthonormalBases U V)
    (hM : M ∈ admissibleSet r κ₀ κ) :
    spectralNorm (loraRecurrent W₀ U V M) ≤ κ := by
  rw [mem_admissibleSet_iff, coreRadius_def] at hM
  calc spectralNorm (loraRecurrent W₀ U V M)
      = spectralNorm (W₀ + U * M * Vᵀ) := rfl
    _ ≤ spectralNorm W₀ + spectralNorm (U * M * Vᵀ) := spectralNorm_add_le _ _
    _ = spectralNorm W₀ + spectralNorm M := by
        rw [spectralNorm_mul_transpose_of_orthonormal hUV.1 hUV.2]
    _ ≤ κ₀ + (κ - κ₀) := add_le_add hW₀ hM
    _ = κ := by ring

/-- Under Assumptions 2–5 and `0 < β ≤ 1`, every applied recurrent matrix
`W_k = W₀ + U M_k Vᵀ` satisfies `‖W_k‖ ≤ κ` for all `k ≥ 0`. -/
theorem loraRecurrent_spectralNorm_le {n r : ℕ} {κ₀ κ β : ℝ} (hκ : κ₀ < κ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {W₀ : Matrix (Fin n) (Fin n) ℝ} {U V : Matrix (Fin n) (Fin r) ℝ}
    {Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hW₀ : IsBaseStable W₀ κ₀) (hInit : IsAdmissibleInit (Mhat 0) (M 0) κ₀ κ)
    (hUV : HasOrthonormalBases U V)
    (hUpd : IsValidCoreUpdate β (admissibleProj r hκ) Mhat M) (k : ℕ) :
    spectralNorm (loraRecurrent W₀ U V (M k)) ≤ κ :=
  loraRecurrent_spectralNorm_le_of_mem hW₀ hUV
    (admissible_invariance hκ hβ0 hβ1 hInit hUpd k).2

/-- Reservoir contraction factor `a = (1 - α) + α κ` (`\label{thm:uniform_diss}`, line 448). -/
def contractionRate (α κ : ℝ) : ℝ :=
  (1 - α) + α * κ

/-- Definitional expansion of `contractionRate`. -/
theorem contractionRate_def (α κ : ℝ) :
    contractionRate α κ = (1 - α) + α * κ :=
  rfl

/-- Nonnegativity of `contractionRate α κ` when `0 < α ≤ 1` and `0 ≤ κ`. -/
theorem contractionRate_nonneg {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ0 : 0 ≤ κ) :
    0 ≤ contractionRate α κ := by
  rw [contractionRate_def]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have h2 : 0 ≤ α * κ := mul_nonneg hα0.le hκ0
  linarith

/-- Strict contraction `a = (1 - α) + α κ < 1` when `0 < α` and `κ < 1`
(`\label{thm:uniform_diss}`, line 448). -/
theorem contractionRate_lt_one {α κ : ℝ} (hα0 : 0 < α) (hκ1 : κ < 1) :
    contractionRate α κ < 1 := by
  rw [contractionRate_def]
  have hpos : 0 < α * (1 - κ) := mul_pos hα0 (sub_pos.mpr hκ1)
  linarith

/-- Positivity of `1 - a` when `0 < α` and `κ < 1`. -/
theorem one_sub_contractionRate_pos {α κ : ℝ} (hα0 : 0 < α) (hκ1 : κ < 1) :
    0 < 1 - contractionRate α κ :=
  sub_pos.mpr (contractionRate_lt_one hα0 hκ1)

private theorem geom_sum_le_inv_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, a ^ (k - 1 - j) ≤ (1 - a)⁻¹ := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  induction k with
  | zero =>
    simp [inv_nonneg.mpr h1a.le]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.succ_sub_one, Nat.sub_self, pow_zero]
    have hshift : (∑ j ∈ Finset.range k, a ^ (k - j)) =
        a * ∑ j ∈ Finset.range k, a ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hshift]
    have hmul : a * ∑ j ∈ Finset.range k, a ^ (k - 1 - j) ≤ a * (1 - a)⁻¹ :=
      mul_le_mul_of_nonneg_left ih ha0
    have hid : a * (1 - a)⁻¹ + 1 = (1 - a)⁻¹ := by
      field_simp [h1a.ne']
      ring
    linarith

end ContractionBound

/-! ### 3. Uniform `\delta`ISS and Corollaries -/

section UniformDISS

/-- Single-step incremental contraction inequality (`\label{thm:uniform_diss}` proof,
lines 475–481): `‖r_{k+1} - r'_{k+1}‖ ≤ ((1 - α) + α κ) ‖r_k - r'_k‖ + α ‖W^{in}‖ ‖s_k - s'_k‖`. -/
theorem reservoirStep_diff_le {n p : ℕ} {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {σ : ℝ → ℝ} (hσ : IsComponentwiseLipschitzOne σ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : spectralNorm W ≤ κ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    (r r' : EuclideanSpace ℝ (Fin n)) (s s' : EuclideanSpace ℝ (Fin p)) :
    ‖reservoirStep α σ W Win r s - reservoirStep α σ W Win r' s'‖ ≤
      contractionRate α κ * ‖r - r'‖ + α * spectralNorm Win * ‖s - s'‖ := by
  let z := matVec W r + matVec Win s
  let z' := matVec W r' + matVec Win s'
  have hdiff : reservoirStep α σ W Win r s - reservoirStep α σ W Win r' s' =
      (1 - α) • (r - r') + α • (compWiseAct σ z - compWiseAct σ z') := by
    simp only [reservoirStep_def, z, z', smul_sub]
    abel
  have hz_diff : z - z' = matVec W (r - r') + matVec Win (s - s') := by
    simp only [z, z', matVec_sub]
    abel
  have hz_norm : ‖z - z'‖ ≤ κ * ‖r - r'‖ + spectralNorm Win * ‖s - s'‖ := by
    calc ‖z - z'‖
        = ‖matVec W (r - r') + matVec Win (s - s')‖ := by rw [hz_diff]
      _ ≤ ‖matVec W (r - r')‖ + ‖matVec Win (s - s')‖ := norm_add_le _ _
      _ ≤ spectralNorm W * ‖r - r'‖ + spectralNorm Win * ‖s - s'‖ :=
          add_le_add (norm_matVec_le W _) (norm_matVec_le Win _)
      _ ≤ κ * ‖r - r'‖ + spectralNorm Win * ‖s - s'‖ := by
          gcongr
  have hact : ‖compWiseAct σ z - compWiseAct σ z'‖ ≤ ‖z - z'‖ :=
    norm_compWiseAct_sub_le hσ z z'
  calc ‖reservoirStep α σ W Win r s - reservoirStep α σ W Win r' s'‖
      = ‖(1 - α) • (r - r') + α • (compWiseAct σ z - compWiseAct σ z')‖ := by rw [hdiff]
    _ ≤ ‖(1 - α) • (r - r')‖ + ‖α • (compWiseAct σ z - compWiseAct σ z')‖ :=
        norm_add_le _ _
    _ = |1 - α| * ‖r - r'‖ + |α| * ‖compWiseAct σ z - compWiseAct σ z'‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - α) * ‖r - r'‖ + α * ‖compWiseAct σ z - compWiseAct σ z'‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0.le]
    _ ≤ (1 - α) * ‖r - r'‖ + α * (κ * ‖r - r'‖ + spectralNorm Win * ‖s - s'‖) := by
        gcongr
        exact hact.trans hz_norm
    _ = contractionRate α κ * ‖r - r'‖ + α * spectralNorm Win * ‖s - s'‖ := by
        rw [contractionRate_def]
        ring

/-- Unrolled finite-sum trajectory deviation bound (`\label{thm:uniform_diss}` proof, line 485):
`‖r_k - r'_k‖ ≤ a^k ‖r_0 - r'_0‖ + α ‖W^{in}‖ ∑_{j=0}^{k-1} a^{k-1-j} ‖s_j - s'_j‖`. -/
theorem reservoirTrajectory_diff_sum_le {n p : ℕ} {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {σ : ℝ → ℝ} (hσ : IsComponentwiseLipschitzOne σ)
    {Wseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ j : ℕ, spectralNorm (Wseq j) ≤ κ)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    (r₀ r₀' : EuclideanSpace ℝ (Fin n)) (s s' : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    ‖reservoirTrajectory α σ Wseq Win r₀ s k -
        reservoirTrajectory α σ Wseq Win r₀' s' k‖ ≤
      contractionRate α κ ^ k * ‖r₀ - r₀'‖ +
        α * spectralNorm Win *
          ∑ j ∈ Finset.range k, contractionRate α κ ^ (k - 1 - j) * ‖s j - s' j‖ := by
  have hκ0 : 0 ≤ κ := le_trans (spectralNorm_nonneg (Wseq 0)) (hW 0)
  have ha0 : 0 ≤ contractionRate α κ := contractionRate_nonneg hα0 hα1 hκ0
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [reservoirTrajectory_succ, reservoirTrajectory_succ]
    have hstep := reservoirStep_diff_le hα0 hα1 hσ (hW k) Win
      (reservoirTrajectory α σ Wseq Win r₀ s k)
      (reservoirTrajectory α σ Wseq Win r₀' s' k) (s k) (s' k)
    have hshift : (∑ j ∈ Finset.range k, contractionRate α κ ^ (k - j) * ‖s j - s' j‖) =
        contractionRate α κ *
          ∑ j ∈ Finset.range k, contractionRate α κ ^ (k - 1 - j) * ‖s j - s' j‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
    calc ‖reservoirStep α σ (Wseq k) Win (reservoirTrajectory α σ Wseq Win r₀ s k) (s k) -
            reservoirStep α σ (Wseq k) Win (reservoirTrajectory α σ Wseq Win r₀' s' k) (s' k)‖
        ≤ contractionRate α κ *
            ‖reservoirTrajectory α σ Wseq Win r₀ s k -
              reservoirTrajectory α σ Wseq Win r₀' s' k‖ +
            α * spectralNorm Win * ‖s k - s' k‖ := hstep
      _ ≤ contractionRate α κ *
            (contractionRate α κ ^ k * ‖r₀ - r₀'‖ +
              α * spectralNorm Win *
                ∑ j ∈ Finset.range k, contractionRate α κ ^ (k - 1 - j) * ‖s j - s' j‖) +
            α * spectralNorm Win * ‖s k - s' k‖ := by
          gcongr
      _ = contractionRate α κ ^ (k + 1) * ‖r₀ - r₀'‖ +
            α * spectralNorm Win *
              ((∑ j ∈ Finset.range k, contractionRate α κ ^ (k - j) * ‖s j - s' j‖) +
                contractionRate α κ ^ 0 * ‖s k - s' k‖) := by
          rw [hshift, pow_succ', pow_zero, one_mul]
          ring
      _ = contractionRate α κ ^ (k + 1) * ‖r₀ - r₀'‖ +
            α * spectralNorm Win *
              ∑ j ∈ Finset.range (k + 1), contractionRate α κ ^ (k + 1 - 1 - j) * ‖s j - s' j‖ := by
          rw [Finset.sum_range_succ, Nat.succ_sub_one, Nat.sub_self]

/-- **Theorem 1**: under Assumptions 1–5
(`IsComponentwiseLipschitzOne`, `IsBaseStable`, `IsAdmissibleInit`, `HasOrthonormalBases`, and
`IsValidCoreUpdate`) with `0 < κ₀ < κ < 1`, `0 < α ≤ 1`, and `0 < β ≤ 1`, for any two reservoir
trajectories driven by the same adapted sequence `W_k = W₀ + U M_k Vᵀ` from arbitrary initial
states `r₀, r₀'` and bounded-difference inputs `s, s'`,
`‖r_k - r'_k‖ ≤ a^k ‖r_0 - r'_0‖ + (α ‖W^{in}‖ / (1 - a)) ‖s - s'‖_∞`,
where `a = (1 - α) + α κ < 1`. -/
theorem uniform_diss {n p r : ℕ} {κ₀ κ α β : ℝ}
    (hκ₀ : 0 < κ₀) (hκ : κ₀ < κ) (hκ1 : κ < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {σ : ℝ → ℝ} (hσ : IsComponentwiseLipschitzOne σ)
    {W₀ : Matrix (Fin n) (Fin n) ℝ} (hW₀ : IsBaseStable W₀ κ₀)
    {U V : Matrix (Fin n) (Fin r) ℝ} (hUV : HasOrthonormalBases U V)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hInit : IsAdmissibleInit (Mhat 0) (M 0) κ₀ κ)
    (hUpd : IsValidCoreUpdate β (admissibleProj r hκ) Mhat M)
    (r₀ r₀' : EuclideanSpace ℝ (Fin n))
    {s s' : ℕ → EuclideanSpace ℝ (Fin p)}
    (hbdd : BddAbove (Set.range fun j : ℕ ↦ ‖s j - s' j‖)) (k : ℕ) :
    let Wseq := fun j : ℕ ↦ loraRecurrent W₀ U V (M j)
    let a := contractionRate α κ
    ‖reservoirTrajectory α σ Wseq Win r₀ s k -
        reservoirTrajectory α σ Wseq Win r₀' s' k‖ ≤
      a ^ k * ‖r₀ - r₀'‖ +
        (α * spectralNorm Win / (1 - a)) * seqLinfNorm (fun j ↦ s j - s' j) := by
  dsimp only
  set Wseq := fun j : ℕ ↦ loraRecurrent W₀ U V (M j)
  set a := contractionRate α κ
  have hκ0 : 0 ≤ κ := (hκ₀.trans hκ).le
  have ha0 : 0 ≤ a := contractionRate_nonneg hα0 hα1 hκ0
  have ha1 : a < 1 := contractionRate_lt_one hα0 hκ1
  have hW : ∀ j : ℕ, spectralNorm (Wseq j) ≤ κ := fun j ↦
    loraRecurrent_spectralNorm_le hκ hβ0 hβ1 hW₀ hInit hUV hUpd j
  have hsum_traj := reservoirTrajectory_diff_sum_le hα0 hα1 hσ hW Win r₀ r₀' s s' k
  have hsum_bound :
      (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * ‖s j - s' j‖) ≤
        (1 - a)⁻¹ * seqLinfNorm (fun j ↦ s j - s' j) := by
    calc (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * ‖s j - s' j‖)
        ≤ ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * seqLinfNorm (fun j ↦ s j - s' j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (norm_apply_le_seqLinfNorm hbdd j) (pow_nonneg ha0 _)
      _ = (∑ j ∈ Finset.range k, a ^ (k - 1 - j)) * seqLinfNorm (fun j ↦ s j - s' j) := by
            rw [← Finset.sum_mul]
      _ ≤ (1 - a)⁻¹ * seqLinfNorm (fun j ↦ s j - s' j) :=
            mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub ha0 ha1 k)
              (seqLinfNorm_nonneg _)
  have hWin0 : 0 ≤ α * spectralNorm Win := mul_nonneg hα0.le (spectralNorm_nonneg Win)
  calc ‖reservoirTrajectory α σ Wseq Win r₀ s k -
          reservoirTrajectory α σ Wseq Win r₀' s' k‖
      ≤ a ^ k * ‖r₀ - r₀'‖ +
          α * spectralNorm Win * ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * ‖s j - s' j‖ := hsum_traj
    _ ≤ a ^ k * ‖r₀ - r₀'‖ +
          α * spectralNorm Win * ((1 - a)⁻¹ * seqLinfNorm (fun j ↦ s j - s' j)) := by
        gcongr
    _ = a ^ k * ‖r₀ - r₀'‖ +
          (α * spectralNorm Win / (1 - a)) * seqLinfNorm (fun j ↦ s j - s' j) := by
        rw [div_eq_mul_inv]
        ring

/-- **Corollary 1**: under Assumptions 3–5 (`IsAdmissibleInit`,
`HasOrthonormalBases`, and `IsValidCoreUpdate`) and `0 < β ≤ 1`, the step-to-step variation
of the applied recurrent matrix satisfies `‖W_{k+1} - W_k‖ ≤ 2 β ρ_M`. -/
theorem cor_rate {n r : ℕ} {κ₀ κ β : ℝ} (hκ : κ₀ < κ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (W₀ : Matrix (Fin n) (Fin n) ℝ)
    {U V : Matrix (Fin n) (Fin r) ℝ} (hUV : HasOrthonormalBases U V)
    {Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hInit : IsAdmissibleInit (Mhat 0) (M 0) κ₀ κ)
    (hUpd : IsValidCoreUpdate β (admissibleProj r hκ) Mhat M) (k : ℕ) :
    spectralNorm (loraRecurrent W₀ U V (M (k + 1)) - loraRecurrent W₀ U V (M k)) ≤
      2 * β * coreRadius κ₀ κ := by
  have hWdiff : loraRecurrent W₀ U V (M (k + 1)) - loraRecurrent W₀ U V (M k) =
      U * (M (k + 1) - M k) * Vᵀ := by
    simp only [loraRecurrent_def, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hWdiff, spectralNorm_mul_transpose_of_orthonormal hUV.1 hUV.2]
  have hρM : 0 < coreRadius κ₀ κ := coreRadius_pos hκ
  rcases hUpd k with ⟨_, hM_eq⟩ | ⟨_, _, hM_filt⟩
  · rw [hM_eq, sub_self, spectralNorm_zero]
    positivity
  · have hMdiff : M (k + 1) - M k = β • (Mhat (k + 1) - M k) := by
      rw [hM_filt, filterCoreStep_def]
      module
    have hMhat_norm : spectralNorm (Mhat (k + 1)) ≤ coreRadius κ₀ κ :=
      (mem_admissibleSet_iff).mp (admissible_invariance hκ hβ0 hβ1 hInit hUpd (k + 1)).1
    have hMk_norm : spectralNorm (M k) ≤ coreRadius κ₀ κ :=
      (mem_admissibleSet_iff).mp (admissible_invariance hκ hβ0 hβ1 hInit hUpd k).2
    have hsub_norm : spectralNorm (Mhat (k + 1) - M k) ≤ 2 * coreRadius κ₀ κ := by
      calc spectralNorm (Mhat (k + 1) - M k)
          = spectralNorm (Mhat (k + 1) + (-1 : ℝ) • M k) := by
              rw [sub_eq_add_neg, neg_one_smul]
        _ ≤ spectralNorm (Mhat (k + 1)) + spectralNorm ((-1 : ℝ) • M k) :=
            spectralNorm_add_le _ _
        _ = spectralNorm (Mhat (k + 1)) + spectralNorm (M k) := by
            rw [spectralNorm_smul]
            norm_num
        _ ≤ coreRadius κ₀ κ + coreRadius κ₀ κ := add_le_add hMhat_norm hMk_norm
        _ = 2 * coreRadius κ₀ κ := by ring
    rw [hMdiff, spectralNorm_smul, abs_of_nonneg hβ0.le]
    calc β * spectralNorm (Mhat (k + 1) - M k)
        ≤ β * (2 * coreRadius κ₀ κ) := mul_le_mul_of_nonneg_left hsub_norm hβ0.le
      _ = 2 * β * coreRadius κ₀ κ := by ring

/-- Specialization of Corollary 1 to `onlineRun`. -/
theorem onlineRun_cor_rate {n p q r : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) {U V : Matrix (Fin n) (Fin r) ℝ}
    (hUV : HasOrthonormalBases U V) (Win : Matrix (Fin n) (Fin p) ℝ)
    {κ₀ κ Rbar : ℝ} (hκ : κ₀ < κ) (hR : 0 < Rbar)
    {α ηR ηM β ε lamM : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (σ σ' : ℝ → ℝ) (freeze : ℕ → Bool)
    (st₀ : OnlineState n q r) (hInit : IsAdmissibleInit st₀.Mhat st₀.M κ₀ κ)
    (s : ℕ → EuclideanSpace ℝ (Fin p))
    (yNext : ℕ → EuclideanSpace ℝ (Fin q)) (k : ℕ) :
    spectralNorm
        (loraRecurrent W₀ U V
            ((onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext (k + 1)).M) -
          loraRecurrent W₀ U V
            ((onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k).M)) ≤
      2 * β * coreRadius κ₀ κ := by
  have hInit' : IsAdmissibleInit
      ((onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext 0).Mhat)
      ((onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext 0).M) κ₀ κ := by
    rw [onlineRun_zero]
    exact hInit
  have hupd :=
    onlineRun_isValidCoreUpdate W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext
  dsimp only at hupd
  exact cor_rate hκ hβ0 hβ1 W₀ hUV
    (Mhat := fun k ↦
      (onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k).Mhat)
    (M := fun k ↦
      (onlineRun W₀ U V Win hκ hR α ηR ηM β ε lamM σ σ' freeze st₀ s yNext k).M)
    hInit' hupd k

/-- **Corollary 2**: under the hypotheses of Theorem 1 and
uniform readout norm bound `‖W^{out}_k‖ ≤ R̄`, two trajectories driven by the same adapted
recurrent sequence `{W_k}` and shared readout sequence `{W^{out}_k}` satisfy
`‖ŷ_{k+1} - ŷ'_{k+1}‖ ≤ R̄ (a^{k+1} ‖r_0 - r'_0‖ + (α ‖W^{in}‖ / (1 - a)) ‖s - s'‖_∞)`. -/
theorem cor_prediction_sensitivity {n p q r : ℕ} {κ₀ κ α β Rbar : ℝ}
    (hκ₀ : 0 < κ₀) (hκ : κ₀ < κ) (hκ1 : κ < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {σ : ℝ → ℝ} (hσ : IsComponentwiseLipschitzOne σ)
    {W₀ : Matrix (Fin n) (Fin n) ℝ} (hW₀ : IsBaseStable W₀ κ₀)
    {U V : Matrix (Fin n) (Fin r) ℝ} (hUV : HasOrthonormalBases U V)
    (Win : Matrix (Fin n) (Fin p) ℝ)
    {Mhat M : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hInit : IsAdmissibleInit (Mhat 0) (M 0) κ₀ κ)
    (hUpd : IsValidCoreUpdate β (admissibleProj r hκ) Mhat M)
    {Wout : ℕ → Matrix (Fin q) (Fin n) ℝ} (hWout : ∀ k : ℕ, spectralNorm (Wout k) ≤ Rbar)
    (r₀ r₀' : EuclideanSpace ℝ (Fin n))
    {s s' : ℕ → EuclideanSpace ℝ (Fin p)}
    (hbdd : BddAbove (Set.range fun j : ℕ ↦ ‖s j - s' j‖)) (k : ℕ) :
    let Wseq := fun j : ℕ ↦ loraRecurrent W₀ U V (M j)
    let rTraj := reservoirTrajectory α σ Wseq Win r₀ s
    let rTraj' := reservoirTrajectory α σ Wseq Win r₀' s'
    let a := contractionRate α κ
    ‖readoutPredict (Wout k) (rTraj (k + 1)) -
        readoutPredict (Wout k) (rTraj' (k + 1))‖ ≤
      Rbar * (a ^ (k + 1) * ‖r₀ - r₀'‖ +
        (α * spectralNorm Win / (1 - a)) * seqLinfNorm (fun j ↦ s j - s' j)) := by
  dsimp only
  set Wseq := fun j : ℕ ↦ loraRecurrent W₀ U V (M j)
  set rTraj := reservoirTrajectory α σ Wseq Win r₀ s
  set rTraj' := reservoirTrajectory α σ Wseq Win r₀' s'
  have hpred : readoutPredict (Wout k) (rTraj (k + 1)) -
      readoutPredict (Wout k) (rTraj' (k + 1)) =
      matVec (Wout k) (rTraj (k + 1) - rTraj' (k + 1)) := by
    simp only [readoutPredict_def, matVec_sub]
  have hR0 : 0 ≤ Rbar := le_trans (spectralNorm_nonneg (Wout k)) (hWout k)
  have hdiss := uniform_diss hκ₀ hκ hκ1 hα0 hα1 hβ0 hβ1 hσ hW₀ hUV Win hInit hUpd r₀ r₀' hbdd
    (k + 1)
  calc ‖readoutPredict (Wout k) (rTraj (k + 1)) -
          readoutPredict (Wout k) (rTraj' (k + 1))‖
      = ‖matVec (Wout k) (rTraj (k + 1) - rTraj' (k + 1))‖ := by rw [hpred]
    _ ≤ spectralNorm (Wout k) * ‖rTraj (k + 1) - rTraj' (k + 1)‖ :=
        norm_matVec_le _ _
    _ ≤ Rbar * ‖rTraj (k + 1) - rTraj' (k + 1)‖ :=
        mul_le_mul_of_nonneg_right (hWout k) (norm_nonneg _)
    _ ≤ Rbar * (contractionRate α κ ^ (k + 1) * ‖r₀ - r₀'‖ +
          (α * spectralNorm Win / (1 - contractionRate α κ)) *
            seqLinfNorm (fun j ↦ s j - s' j)) :=
        mul_le_mul_of_nonneg_left hdiss hR0

end UniformDISS

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

/-- **Intended-domain joint non-vacuity check**: exhibits a concrete non-degenerate 3-neuron,
rank-2 LoRA-RC system with `Real.tanh` activation, nonzero base reservoir `W₀ = (3/5) I₃`,
orthonormal adaptation bases `U, V ∈ ℝ^{3 × 2}`, and active online updates (`onlineRun` with
`freeze = fun _ ↦ false`) satisfying every hypothesis of Theorem 1 (`uniform_diss`),
Corollary 1 (`cor_rate`), and Corollary 2 (`cor_prediction_sensitivity`) simultaneously. -/
theorem nonvacuous_lorarc_witness :
    let W₀ : Matrix (Fin 3) (Fin 3) ℝ := (3 / 5 : ℝ) • 1
    let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let Win : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let st₀ : OnlineState 3 2 2 :=
      { Wout := Uᵀ
        Mhat := 0
        M := 0
        rVec := 0 }
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let s' : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let yNext : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let hκ : (3 / 5 : ℝ) < 17 / 20 := by norm_num
    let hR : (0 : ℝ) < 2 := by norm_num
    let traj := onlineRun W₀ U U Win hκ hR
      (3 / 10) (1 / 500) (1 / 25) (1 / 20) (1 / 1000000) 60
      Real.tanh (fun t ↦ 1 - Real.tanh t ^ 2) (fun _ ↦ false) st₀ s yNext
    W₀ ≠ 0 ∧
      IsComponentwiseLipschitzOne Real.tanh ∧
      IsBaseStable W₀ (3 / 5) ∧
      IsAdmissibleInit (traj 0).Mhat (traj 0).M (3 / 5) (17 / 20) ∧
      HasOrthonormalBases U U ∧
      IsValidCoreUpdate (1 / 20) (admissibleProj 2 hκ)
        (fun k ↦ (traj k).Mhat) (fun k ↦ (traj k).M) ∧
      (∀ k : ℕ, spectralNorm (traj k).Wout ≤ 2) ∧
      BddAbove (Set.range fun j : ℕ ↦ ‖s j - s' j‖) := by
  dsimp only
  set W₀ : Matrix (Fin 3) (Fin 3) ℝ := (3 / 5 : ℝ) • 1
  set U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  set Win : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  set st₀ : OnlineState 3 2 2 := { Wout := Uᵀ, Mhat := 0, M := 0, rVec := 0 }
  set s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  set s' : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  set yNext : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  have hκ : (3 / 5 : ℝ) < 17 / 20 := by norm_num
  have hR : (0 : ℝ) < 2 := by norm_num
  have hW₀_ne : W₀ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [W₀, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    norm_num at h00
  have hW₀_norm : spectralNorm W₀ ≤ 3 / 5 := by
    rw [spectralNorm_smul, abs_of_nonneg (by norm_num)]
    open scoped Matrix.Norms.L2Operator in
    have h1 : spectralNorm (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hWout₀_norm : spectralNorm st₀.Wout ≤ 2 := by
    dsimp only [st₀]
    rw [spectralNorm_transpose]
    exact (spectralNorm_le_one_of_orthonormal hU_orth).trans (by norm_num)
  refine ⟨hW₀_ne, isComponentwiseLipschitzOne_tanh, hW₀_norm, ?_,
    ⟨hU_orth, hU_orth⟩, ?_, ?_, ?_⟩
  · rw [onlineRun_zero, isAdmissibleInit_def, mem_admissibleSet_iff, spectralNorm_zero]
    exact ⟨(coreRadius_pos hκ).le, (coreRadius_pos hκ).le⟩
  · have hupd := onlineRun_isValidCoreUpdate W₀ U U Win hκ hR
      (3 / 10) (1 / 500) (1 / 25) (1 / 20) (1 / 1000000) 60
      Real.tanh (fun t ↦ 1 - Real.tanh t ^ 2) (fun _ ↦ false) st₀ s yNext
    dsimp only at hupd
    exact hupd
  · exact fun k ↦ onlineRun_Wout_norm_le W₀ U U Win hκ hR
      (3 / 10) (1 / 500) (1 / 25) (1 / 20) (1 / 1000000) 60
      Real.tanh (fun t ↦ 1 - Real.tanh t ^ 2) (fun _ ↦ false) st₀ hWout₀_norm s yNext k
  · refine ⟨‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) - 0‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact le_rfl

end NonVacuity

end Papers.arxiv_2609_12327
