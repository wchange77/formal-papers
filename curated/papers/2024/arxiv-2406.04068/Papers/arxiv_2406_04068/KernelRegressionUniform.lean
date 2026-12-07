module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2406_04068.KernelBallTransfer
public import Papers.arxiv_2406_04068.KernelRegressionDenom

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Repaired Devroye Uniform Kernel Regression Convergence (`d ≥ 1` and `1D` Interval Transfer)

This module completes the formalization of the repaired uniform kernel regression theorem
(`theoremdevroye`) in Appendix C (`sec:calsharpproofs`) of Chidambaram and Ge (2024)
(`arXiv:2406.04068v1`), together with its 1D specialization on compact intervals `[a, b]`
(`a < b`):

1. `levelThresh`, `levelWeight`, and `stepLevelApprox`: geometric level-set decomposition `S_J` of
   a radial antitone kernel profile with `J`-independent weight sum `K*`.
2. `slabCenter`, `slabSet`, and `slabStepFn`: finite equal-width slab discretization `s_M` of
   bounded residuals `[-B, B]`.
3. `theoremdevroye_repaired`: almost sure uniform convergence on `(P.map Prod.fst).support` and
   `essSup` convergence of `kernelRegEstimator` under `IsRepairedKernel d K` (`1 ≤ d`) and
   `IsAhlforsRegularDist d P`, under standard Lean axioms.
4. `kernelRegDenom1D`, `kernelRegEstimator1D`, `IsPaperKernel1D`, `IsPaperDist1D`, and
   `theoremdevroye_interval_real`: 1D specialization on `ℝ × ℝ` over compact intervals
   `Set.Icc a b` (`a < b`), transferred via `euclidean1DEquiv` and
   `isAhlforsRegularDist_of_interval`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section GeometricLevelSets

/-- Geometric level threshold `K* * (1 - θ)^j` used in the level-set decomposition. -/
noncomputable def levelThresh (θ Kstar : ℝ) (j : ℕ) : ℝ := Kstar * (1 - θ) ^ j

lemma levelThresh_def (θ Kstar : ℝ) (j : ℕ) :
    levelThresh θ Kstar j = Kstar * (1 - θ) ^ j := rfl

/-- Weight attached to the `j`-th level indicator in the truncated `J`-step approximation. -/
noncomputable def levelWeight (θ Kstar : ℝ) (J j : ℕ) : ℝ :=
  if j < J then levelThresh θ Kstar j - levelThresh θ Kstar (j + 1)
  else levelThresh θ Kstar J

lemma levelWeight_def (θ Kstar : ℝ) (J j : ℕ) :
    levelWeight θ Kstar J j = if j < J then levelThresh θ Kstar j - levelThresh θ Kstar (j + 1)
      else levelThresh θ Kstar J := rfl

/-- Geometric level-set step approximation `S_J(v)` of `v ∈ [0, K*]`. -/
noncomputable def stepLevelApprox (θ Kstar : ℝ) (J : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1),
    levelWeight θ Kstar J j * (Set.Ici (levelThresh θ Kstar j)).indicator 1 v

lemma stepLevelApprox_def (θ Kstar : ℝ) (J : ℕ) (v : ℝ) :
    stepLevelApprox θ Kstar J v = ∑ j ∈ Finset.range (J + 1),
      levelWeight θ Kstar J j * (Set.Ici (levelThresh θ Kstar j)).indicator 1 v := rfl

private lemma levelThresh_nonneg {θ Kstar : ℝ} (hK : 0 ≤ Kstar) (hθ : θ ≤ 1) (j : ℕ) :
    0 ≤ levelThresh θ Kstar j := mul_nonneg hK (pow_nonneg (sub_nonneg.mpr hθ) j)

private lemma levelThresh_antitone {θ Kstar : ℝ} (hK : 0 ≤ Kstar) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) : levelThresh θ Kstar j₂ ≤ levelThresh θ Kstar j₁ :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr hθ1) (by linarith) hj) hK

private lemma levelWeight_nonneg {θ Kstar : ℝ} (hK : 0 ≤ Kstar) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (J j : ℕ) : 0 ≤ levelWeight θ Kstar J j := by
  rw [levelWeight_def]
  split_ifs with hj
  · exact sub_nonneg.mpr (levelThresh_antitone hK hθ0 hθ1 (Nat.le_succ j))
  · exact levelThresh_nonneg hK hθ1 J

private lemma sum_levelWeight_eq (θ Kstar : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), levelWeight θ Kstar J j = Kstar := by
  rw [Finset.sum_range_succ]
  have hhead : ∑ j ∈ Finset.range J, levelWeight θ Kstar J j =
      ∑ j ∈ Finset.range J, (levelThresh θ Kstar j - levelThresh θ Kstar (j + 1)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hlt : j < J := Finset.mem_range.mp hj
      rw [levelWeight_def]; simp only [hlt, ↓reduceIte]
  have hlast : levelWeight θ Kstar J J = levelThresh θ Kstar J := by
    rw [levelWeight_def]; simp only [lt_self_iff_false, ↓reduceIte]
  rw [hhead, hlast, Finset.sum_range_sub' (levelThresh θ Kstar) J, levelThresh_def, pow_zero,
    mul_one]
  ring

private lemma stepLevelApprox_nonneg {θ Kstar : ℝ} (hK : 0 ≤ Kstar) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (J : ℕ) (v : ℝ) : 0 ≤ stepLevelApprox θ Kstar J v :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (levelWeight_nonneg hK hθ0 hθ1 J j)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v)

private lemma stepLevelApprox_bounds {θ Kstar : ℝ} (hK : 0 < Kstar) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (J : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hvK : v ≤ Kstar) :
    stepLevelApprox θ Kstar J v ≤ v ∧
      v - stepLevelApprox θ Kstar J v ≤ (θ / (1 - θ)) * v + levelThresh θ Kstar J := by
  by_cases hv_ltJ : v < levelThresh θ Kstar J
  · have hzero : stepLevelApprox θ Kstar J v = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hnot : v ∉ Set.Ici (levelThresh θ Kstar j) := not_le.mpr <| hv_ltJ.trans_le
        (levelThresh_antitone hK.le hθ0.le hθ1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [hzero, sub_zero]
    exact ⟨hv0, hv_ltJ.le.trans
      (le_add_of_nonneg_left (mul_nonneg (div_nonneg hθ0.le (sub_pos.mpr hθ1).le) hv0))⟩
  · have hv_geJ : levelThresh θ Kstar J ≤ v := not_lt.mp hv_ltJ
    by_cases hv_top : Kstar ≤ v
    · have hv_eq : v = Kstar := le_antisymm hvK hv_top
      have htop : stepLevelApprox θ Kstar J v = Kstar := by
        rw [stepLevelApprox_def]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_levelWeight_eq θ Kstar J)
        have hmem : v ∈ Set.Ici (levelThresh θ Kstar j) := by
          rw [Set.mem_Ici, hv_eq]
          exact (levelThresh_antitone hK.le hθ0.le hθ1.le (Nat.zero_le j)).trans_eq
            (by simp [levelThresh_def])
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      rw [htop, hv_eq, sub_self]
      exact ⟨le_rfl, add_nonneg (mul_nonneg (div_nonneg hθ0.le (sub_pos.mpr hθ1).le) hK.le)
        (levelThresh_nonneg hK.le hθ1.le J)⟩
    · have hv_lt0 : v < levelThresh θ Kstar 0 := by simpa [levelThresh_def] using not_le.mp hv_top
      have hJ_pos : 0 < J := by
        by_contra hJ0; have heq0 : J = 0 := Nat.eq_zero_of_not_pos hJ0; subst heq0; linarith
      let S_v : Finset ℕ := (Finset.range J).filter (fun j ↦ levelThresh θ Kstar (j + 1) ≤ v)
      have hS_ne : S_v.Nonempty := ⟨J - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hJ_pos]⟩⟩
      let k : ℕ := S_v.min' hS_ne
      have hk_mem := Finset.min'_mem S_v hS_ne
      have hk_lt : k < J := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
      have hk_le : levelThresh θ Kstar (k + 1) ≤ v := (Finset.mem_filter.mp hk_mem).2
      have hk_gt : v < levelThresh θ Kstar k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rwa [hk0]
        · by_contra! hle
          have hmin : k ≤ k - 1 := Finset.min'_le S_v (k - 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hkpos]⟩)
          omega
      have hval : stepLevelApprox θ Kstar J v = levelThresh θ Kstar (k + 1) := by
        rw [stepLevelApprox_def, Finset.sum_range_succ,
          show Finset.range J = Finset.range ((k + 1) + (J - (k + 1))) by congr 1; omega,
          Finset.sum_range_add]
        have hhead : ∑ j ∈ Finset.range (k + 1),
            levelWeight θ Kstar J j * (Set.Ici (levelThresh θ Kstar j)).indicator 1 v = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hnot : v ∉ Set.Ici (levelThresh θ Kstar j) := not_le.mpr <| hk_gt.trans_le
              (levelThresh_antitone hK.le hθ0.le hθ1.le
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            rw [Set.indicator_of_notMem hnot, mul_zero]
        have htail : ∑ j ∈ Finset.range (J - (k + 1)), levelWeight θ Kstar J (k + 1 + j) *
              (Set.Ici (levelThresh θ Kstar (k + 1 + j))).indicator 1 v =
            levelThresh θ Kstar (k + 1) - levelThresh θ Kstar J := by
          have hcongr : ∑ j ∈ Finset.range (J - (k + 1)), levelWeight θ Kstar J (k + 1 + j) *
                (Set.Ici (levelThresh θ Kstar (k + 1 + j))).indicator 1 v =
              ∑ j ∈ Finset.range (J - (k + 1)),
                (levelThresh θ Kstar (k + 1 + j) - levelThresh θ Kstar (k + 1 + (j + 1))) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_lt : k + 1 + j < J := by have := Finset.mem_range.mp hj; omega
            have hmem : v ∈ Set.Ici (levelThresh θ Kstar (k + 1 + j)) :=
              (levelThresh_antitone hK.le hθ0.le hθ1.le (Nat.le_add_right _ _)).trans hk_le
            rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, levelWeight_def]
            simp only [hj_lt, ↓reduceIte]; rw [Nat.add_assoc (k + 1) j 1]
          rw [hcongr, Finset.sum_range_sub' (fun j ↦ levelThresh θ Kstar (k + 1 + j))
            (J - (k + 1)), Nat.add_sub_cancel' (by omega)]
        have hlast : levelWeight θ Kstar J J * (Set.Ici (levelThresh θ Kstar J)).indicator 1 v =
            levelThresh θ Kstar J := by
          rw [Set.indicator_of_mem (Set.mem_Ici.mpr hv_geJ), Pi.one_apply, mul_one,
            levelWeight_def]
          simp only [lt_self_iff_false, ↓reduceIte]
        rw [hhead, zero_add, htail, hlast]; ring
      have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
      have hdiff_eq : levelThresh θ Kstar k - levelThresh θ Kstar (k + 1) =
          (θ / (1 - θ)) * levelThresh θ Kstar (k + 1) := by
        rw [levelThresh_def, levelThresh_def, pow_succ]; field_simp [h1mθ.ne']; ring
      have hle_mul := mul_le_mul_of_nonneg_left hk_le (div_nonneg hθ0.le h1mθ.le)
      have hJ_nn := levelThresh_nonneg hK.le hθ1.le J
      exact ⟨hval ▸ hk_le, by rw [hval]; linarith⟩

end GeometricLevelSets

section SlabPartition

/-- Left endpoint of the `m`-th equal-width slab in `[-B, B]`. -/
noncomputable def slabLeft (B : ℝ) (M₀ : ℕ) (m : Fin M₀) : ℝ :=
  -B + (m : ℝ) * (2 * B / (M₀ : ℝ))

/-- Right endpoint of the `m`-th equal-width slab in `[-B, B]`. -/
noncomputable def slabRight (B : ℝ) (M₀ : ℕ) (m : Fin M₀) : ℝ :=
  -B + ((m : ℝ) + 1) * (2 * B / (M₀ : ℝ))

/-- Midpoint center `y_m` of the `m`-th equal-width slab in `[-B, B]`. -/
noncomputable def slabCenter (B : ℝ) (M₀ : ℕ) (m : Fin M₀) : ℝ :=
  -B + ((m : ℝ) + 1 / 2) * (2 * B / (M₀ : ℝ))

/-- Measurable interval `A_m` of the `M₀`-part partition of `[-B, B]`. -/
noncomputable def slabSet (B : ℝ) (M₀ : ℕ) (m : Fin M₀) : Set ℝ :=
  if m.val + 1 < M₀ then Set.Ico (slabLeft B M₀ m) (slabRight B M₀ m)
  else Set.Icc (slabLeft B M₀ m) B

/-- Step approximation `s_M(e) = ∑ m, y_m * 1_{A_m}(e)` on `[-B, B]`. -/
noncomputable def slabStepFn (B : ℝ) (M₀ : ℕ) (e : ℝ) : ℝ :=
  ∑ m : Fin M₀, slabCenter B M₀ m * (slabSet B M₀ m).indicator 1 e

lemma slabStepFn_def (B : ℝ) (M₀ : ℕ) (e : ℝ) :
    slabStepFn B M₀ e = ∑ m : Fin M₀, slabCenter B M₀ m * (slabSet B M₀ m).indicator 1 e := rfl

private lemma measurableSet_slabSet (B : ℝ) (M₀ : ℕ) (m : Fin M₀) :
    MeasurableSet (slabSet B M₀ m) := by
  rw [slabSet]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

private lemma abs_slabCenter_le {B : ℝ} (hB : 0 < B) {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (m : Fin M₀) :
    |slabCenter B M₀ m| ≤ B := by
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hmM : (m : ℝ) + 1 / 2 ≤ (M₀ : ℝ) := by
    have : (m.val : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast m.isLt
    linarith
  refine abs_le.mpr ⟨by rw [slabCenter]; linarith [mul_nonneg (by positivity :
    (0 : ℝ) ≤ (m : ℝ) + 1 / 2) (by positivity : 0 ≤ 2 * B / (M₀ : ℝ))], ?_⟩
  rw [slabCenter]
  calc -B + ((m : ℝ) + 1 / 2) * (2 * B / (M₀ : ℝ))
      ≤ -B + (M₀ : ℝ) * (2 * B / (M₀ : ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hmM (by positivity)) (-B)
    _ = B := by field_simp [hM_pos.ne']; ring

private lemma abs_sub_slabStepFn_le {B : ℝ} (hB : 0 < B) {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    {e : ℝ} (he : e ∈ Set.Icc (-B) B) : |e - slabStepFn B M₀ e| ≤ B / (M₀ : ℝ) := by
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  let Δ : ℝ := 2 * B / (M₀ : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hMΔ : (M₀ : ℝ) * Δ = 2 * B := by dsimp [Δ]; field_simp [hM_pos.ne']
  have hex : ∃ m₀ : Fin M₀, e ∈ slabSet B M₀ m₀ := by
    by_cases heB : e = B
    · refine ⟨⟨M₀ - 1, Nat.sub_lt hM₀ zero_lt_one⟩, ?_⟩
      rw [slabSet]; split_ifs with hlt
      · exfalso; dsimp at hlt; omega
      · refine ⟨?_, heB.le⟩
        rw [slabLeft]
        calc -B + ((M₀ - 1 : ℕ) : ℝ) * Δ ≤ -B + (M₀ : ℝ) * Δ := add_le_add_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M₀ 1) hΔ_pos.le) (-B)
          _ = e := by rw [hMΔ, heB]; ring
    · let q : ℝ := (e + B) / Δ
      have hq_nn : 0 ≤ q := div_nonneg (by linarith [he.1]) hΔ_pos.le
      have hq_lt : q < (M₀ : ℝ) := by
        rw [div_lt_iff₀ hΔ_pos, hMΔ]; linarith [lt_of_le_of_ne he.2 heB]
      let k : ℕ := Nat.floor q
      have hk_lt : k < M₀ := (Nat.floor_lt hq_nn).mpr hq_lt
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      have hleft : slabLeft B M₀ ⟨k, hk_lt⟩ ≤ e := by
        rw [slabLeft]; have := (le_div_iff₀ hΔ_pos).mp (Nat.floor_le hq_nn); linarith
      have hright : e < slabRight B M₀ ⟨k, hk_lt⟩ := by
        rw [slabRight]; have := (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one q); linarith
      rw [slabSet]; split_ifs <;> [exact ⟨hleft, hright⟩; exact ⟨hleft, he.2⟩]
  obtain ⟨m₀, hm₀⟩ := hex
  have hlt_disj : ∀ m₁ m₂ : Fin M₀, m₁.val < m₂.val →
      e ∈ slabSet B M₀ m₁ → e ∈ slabSet B M₀ m₂ → False := fun m₁ m₂ hlt hm₁ hm₂ ↦ by
    have hm₁_lt : m₁.val + 1 < M₀ := Nat.lt_of_le_of_lt hlt m₂.isLt
    rw [slabSet] at hm₁ hm₂; simp only [hm₁_lt, ↓reduceIte, Set.mem_Ico] at hm₁
    have hm₂_le : slabLeft B M₀ m₂ ≤ e := by split_ifs at hm₂ <;> exact hm₂.1
    have hmono : slabRight B M₀ m₁ ≤ slabLeft B M₀ m₂ := by
      rw [slabRight, slabLeft]
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : (m₁ : ℝ) + 1 ≤ m₂) hΔ_pos.le]
    linarith
  have hdisj : ∀ m : Fin M₀, m ≠ m₀ → e ∉ slabSet B M₀ m := fun m hmm₀ hm ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmm₀) with hlt | hgt
    · exact hlt_disj m m₀ hlt hm hm₀
    · exact hlt_disj m₀ m hgt hm₀ hm
  have hstep_eq : slabStepFn B M₀ e = slabCenter B M₀ m₀ := by
    rw [slabStepFn_def, Finset.sum_eq_single m₀]
    · rw [Set.indicator_of_mem hm₀, Pi.one_apply, mul_one]
    · intro m _ hmm₀; rw [Set.indicator_of_notMem (hdisj m hmm₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ m₀) hmem
  have hleft_le : slabLeft B M₀ m₀ ≤ e := by
    rw [slabSet] at hm₀; split_ifs at hm₀ <;> exact hm₀.1
  have hle_right : e ≤ slabRight B M₀ m₀ := by
    rw [slabSet] at hm₀
    split_ifs at hm₀ with hm₀_lt
    · exact hm₀.2.le
    · have hm₀_eq : (m₀ : ℝ) + 1 = (M₀ : ℝ) := by exact_mod_cast (by omega : m₀.val + 1 = M₀)
      have hright_eq : slabRight B M₀ m₀ = B := by
        rw [slabRight, hm₀_eq]; change -B + (M₀ : ℝ) * Δ = B; rw [hMΔ]; ring
      rw [hright_eq]; exact hm₀.2
  have hhalf : B / (M₀ : ℝ) = Δ / 2 := by dsimp [Δ]; ring
  rw [hstep_eq, slabCenter]; rw [slabLeft] at hleft_le; rw [slabRight] at hle_right
  change -B + (m₀ : ℝ) * Δ ≤ e at hleft_le
  change e ≤ -B + ((m₀ : ℝ) + 1) * Δ at hle_right
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SlabPartition

section UniformConvergenceD

private lemma prod_indicator_one {α β : Type*} (E : Set α) (A : Set β) (z : α × β) :
    (E ×ˢ A).indicator (1 : α × β → ℝ) z = E.indicator 1 z.1 * A.indicator 1 z.2 := by
  by_cases h1 : z.1 ∈ E <;> by_cases h2 : z.2 ∈ A <;> simp [Set.mem_prod, h1, h2]

private lemma integral_finset_sum_prod_ind {α β ι κ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure (α × β)) [IsProbabilityMeasure μ] (s : Finset ι)
    (t : Finset κ) (c : ι → ℝ) (d : κ → ℝ) (E : ι → Set α)
    (hE : ∀ j ∈ s, MeasurableSet (E j)) (A : κ → Set β) (hA : ∀ q ∈ t, MeasurableSet (A q)) :
    Integrable (fun z : α × β ↦
      (∑ j ∈ s, c j * (E j).indicator 1 z.1) * (∑ q ∈ t, d q * (A q).indicator 1 z.2)) μ ∧
    ∫ z : α × β,
      (∑ j ∈ s, c j * (E j).indicator 1 z.1) * (∑ q ∈ t, d q * (A q).indicator 1 z.2) ∂μ =
      ∑ j ∈ s, ∑ q ∈ t, (c j * d q) * μ.real (E j ×ˢ A q) := by
  have hint_cyl : ∀ j ∈ s, ∀ q ∈ t,
      Integrable (fun z : α × β ↦ (c j * d q) * ((E j ×ˢ A q).indicator 1 z)) μ :=
    fun j hj q hq ↦ ((integrable_const (1 : ℝ)).mono'
      (measurable_one.indicator ((hE j hj).prod (hA q hq))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by by_cases hz : z ∈ E j ×ˢ A q <;> simp [hz])).const_mul _
  have heq : (fun z : α × β ↦
      (∑ j ∈ s, c j * (E j).indicator 1 z.1) * (∑ q ∈ t, d q * (A q).indicator 1 z.2)) =
      fun z ↦ ∑ j ∈ s, ∑ q ∈ t, (c j * d q) * ((E j ×ˢ A q).indicator 1 z) := by
    ext z; simp_rw [Finset.sum_mul, Finset.mul_sum, prod_indicator_one]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [heq]
  have hint : Integrable (fun z : α × β ↦
      ∑ j ∈ s, ∑ q ∈ t, (c j * d q) * ((E j ×ˢ A q).indicator 1 z)) μ :=
    integrable_finsetSum s fun j hj ↦ integrable_finsetSum t fun q hq ↦ hint_cyl j hj q hq
  refine ⟨hint, ?_⟩
  rw [integral_finsetSum s fun j hj ↦ integrable_finsetSum t fun q hq ↦ hint_cyl j hj q hq]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum t fun q hq ↦ hint_cyl j hj q hq]
  exact Finset.sum_congr rfl fun q hq ↦ by
    rw [integral_const_mul, integral_indicator_one ((hE j hj).prod (hA q hq))]

private lemma sum_finset_prod_ind {α β ι κ : Type*} {n : ℕ} (hn : 1 ≤ n)
    (s : Finset ι) (t : Finset κ) (c : ι → ℝ) (d : κ → ℝ) (E : ι → Set α) (A : κ → Set β)
    (z : Fin n → α × β) :
    ∑ i : Fin n,
      (∑ j ∈ s, c j * (E j).indicator 1 (z i).1) * (∑ q ∈ t, d q * (A q).indicator 1 (z i).2) =
      (n : ℝ) * ∑ j ∈ s, ∑ q ∈ t,
        (c j * d q) * empiricalExpectation z ((E j ×ˢ A q).indicator 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ i : Fin n, (∑ j ∈ s, c j * (E j).indicator 1 (z i).1) *
        (∑ q ∈ t, d q * (A q).indicator 1 (z i).2)
      = ∑ i : Fin n, ∑ j ∈ s, ∑ q ∈ t, (c j * d q) * (E j ×ˢ A q).indicator 1 (z i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum, prod_indicator_one]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ j ∈ s, ∑ q ∈ t, (c j * d q) * ∑ i : Fin n, (E j ×ˢ A q).indicator 1 (z i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]
    _ = (n : ℝ) * ∑ j ∈ s, ∑ q ∈ t,
          (c j * d q) * empiricalExpectation z ((E j ×ˢ A q).indicator 1) := by
        simp_rw [empiricalExpectation_def, Fintype.card_fin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hn_pos.ne']

private lemma kstar_pos_of_isRepairedKernel {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRepairedKernel d K) :
    ∃ (L : ℝ → ℝ) (Kstar : ℝ), 0 < Kstar ∧ (∀ x, K x ∈ Set.Icc 0 Kstar) ∧
      (∀ x, K x = L ‖x‖) ∧ AntitoneOn L (Set.Ici 0) ∧
      Tendsto (fun u : ℝ ↦ u ^ d * L u) atTop (𝓝 0) ∧ ∃ ustar > 0, 0 < L ustar := by
  obtain ⟨L, Kstar, hrng, heq, hanti, htend, ustar, hustar, hL_ustar⟩ := hK
  let v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then ustar else 0)
  have hv : ‖v‖ = ustar := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖v i‖ ^ 2 = ustar ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [v, Real.norm_eq_abs]
      · intro i _ hi; simp [v, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum, Real.sqrt_sq hustar.le]
  exact ⟨L, Kstar, hL_ustar.trans_le (by simpa [heq, hv] using (hrng v).2), hrng, heq, hanti,
    htend, ustar, hustar, hL_ustar⟩

private lemma noise_num_bound {d n : ℕ} (hd : 1 ≤ d) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ → ℝ} {Kstar : ℝ} (hKstar : 0 < Kstar) (hrng : ∀ z, K z ∈ Set.Icc 0 Kstar)
    (hK_eq : ∀ z, K z = L ‖z‖) (hL_anti : AntitoneOn L (Set.Ici 0))
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (hcomp : IsCompact (P.map Prod.fst).support) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nn : ∀ y, 0 ≤ p y) (hp_meas : Measurable p)
    (hPX_eq : P.map Prod.fst = volume.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m) {M B : ℝ} (hB_pos : 0 < B)
    (hm_bdd : ∀ y ∈ (P.map Prod.fst).support, |m y| ≤ M)
    (hm_ce : P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] fun z ↦ m z.1)
    (hnoise : ∀ᵐ z ∂P, |z.2 - m z.1| ≤ B)
    {θ α c_den : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α)
    (hBθ_le : B * (θ / (1 - θ)) ≤ α / 16)
    {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (hη_M : B / (M₀ : ℝ) ≤ α / 16) (hc_den : 0 < c_den)
    {σn : ℝ} (hσn : 0 < σn) (hn1 : 1 ≤ n) (ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ)
    (hsupp_all : ∀ i : ℕ, (ω i).1 ∈ (P.map Prod.fst).support)
    (hnoise_ω : ∀ i : ℕ, |(ω i).2 - m (ω i).1| ≤ B)
    (hvc_un : errVCDiscrepancy P m Set.univ n ω < (c_den / (2 * Kstar)) * σn ^ d)
    (hvc_sn : ∀ q : Fin M₀, errVCDiscrepancy P m (slabSet B M₀ q) n ω <
      (α * c_den / (8 * Kstar * (M₀ : ℝ) * B)) * σn ^ d)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ (P.map Prod.fst).support)
    (hden_lb : c_den * (n : ℝ) * σn ^ d ≤ kernelRegDenom K σn (fun i : Fin n ↦ (ω i).1) x) :
    |∑ i : Fin n, K (σn⁻¹ • (x - (ω i).1)) * ((ω i).2 - m (ω i).1)| /
        kernelRegDenom K σn (fun i : Fin n ↦ (ω i).1) x ≤ α ∧
      0 < kernelRegDenom K σn (fun i : Fin n ↦ (ω i).1) x := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
  have hσd_pos : 0 < σn ^ d := pow_pos hσn d
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  let η_univ : ℝ := c_den / (2 * Kstar)
  let η_slab : ℝ := α * c_den / (8 * Kstar * (M₀ : ℝ) * B)
  let den : ℝ := kernelRegDenom K σn (fun i : Fin n ↦ (ω i).1) x
  have hden_pos : 0 < den := (mul_pos (mul_pos hc_den hn_pos) hσd_pos).trans_le hden_lb
  have ht_tend : Tendsto (fun j : ℕ ↦ levelThresh θ Kstar j) atTop (𝓝 0) := by
    simpa [levelThresh] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1mθ.le (by linarith)).const_mul Kstar
  obtain ⟨J, hJ_le⟩ := eventually_atTop.mp
    (ht_tend.eventually (gt_mem_nhds (by positivity : 0 < (α * c_den / (16 * B)) * σn ^ d)))
  have hJ_bound : levelThresh θ Kstar J ≤ (α * c_den / (16 * B)) * σn ^ d := (hJ_le J le_rfl).le
  let P_err : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := P.map (errMap m)
  have herr_meas : Measurable (errMap m) := measurable_errMap hm_meas
  have hP_err_prob : IsProbabilityMeasure P_err :=
    (Measure.isProbabilityMeasure_map_iff herr_meas.aemeasurable).mpr inferInstance
  have hP_err_bdd : ∀ᵐ z ∂P_err, |z.2| ≤ B :=
    (ae_map_iff herr_meas.aemeasurable
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)).mpr
      (by simpa using hnoise)
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ K (σn⁻¹ • (x - u))
  let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ {u | levelThresh θ Kstar j ≤ L ‖σn⁻¹ • (x - u)‖}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_superlevelSet_antitone_radial hL_anti hσn x (levelThresh θ Kstar j)
  have hE_shape : ∀ j, E j = ∅ ∨ E j = Set.univ ∨
      ∃ r : ℝ, E j = Metric.closedBall x r ∨ E j = Metric.ball x r := fun j ↦ by
    rcases superlevelSet_antitone_radial hL_anti hσn x (levelThresh θ Kstar j) with
        h0 | hu | ⟨R, _, hr⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr ⟨σn * R, hr⟩)
  let S_J : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    ∑ j ∈ Finset.range (J + 1), levelWeight θ Kstar J j * (E j).indicator 1 u
  have hS_J_eq : ∀ u, S_J u = stepLevelApprox θ Kstar J (v u) := fun u ↦ by
    rw [stepLevelApprox_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : v u ∈ Set.Ici (levelThresh θ Kstar j) ↔ u ∈ E j := by
      simp only [E, v, hK_eq, Set.mem_Ici, Set.mem_ofPred_eq]
    by_cases hu : u ∈ E j
    · rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu, Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h ↦ hu (hiff.mp h)), Set.indicator_of_notMem hu]
  let e_fn : Fin n → ℝ := fun i ↦ (ω i).2 - m (ω i).1
  let X_fn : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (ω i).1
  have hT1 : |∑ i : Fin n, (v (X_fn i) - S_J (X_fn i)) * e_fn i| ≤ (α / 8) * den := by
    have hterm : ∀ i : Fin n, |(v (X_fn i) - S_J (X_fn i)) * e_fn i| ≤
        ((θ / (1 - θ)) * v (X_fn i) + levelThresh θ Kstar J) * B := fun i ↦ by
      have hvb := stepLevelApprox_bounds hKstar hθ0 hθ1 J
        (hrng (σn⁻¹ • (x - X_fn i))).1 (hrng (σn⁻¹ • (x - X_fn i))).2
      rw [← hS_J_eq] at hvb
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hvb.1)]
      exact mul_le_mul hvb.2 (hnoise_ω i) (abs_nonneg _)
        (add_nonneg (mul_nonneg (div_nonneg hθ0.le h1mθ.le) (hrng (σn⁻¹ • (x - X_fn i))).1)
          (levelThresh_nonneg hKstar.le hθ1.le J))
    calc |∑ i : Fin n, (v (X_fn i) - S_J (X_fn i)) * e_fn i|
        ≤ ∑ i : Fin n, (((θ / (1 - θ)) * v (X_fn i) + levelThresh θ Kstar J) * B) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
      _ = B * (θ / (1 - θ)) * den + (n : ℝ) * (levelThresh θ Kstar J * B) := by
          simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [show ∑ i : Fin n, v (X_fn i) = den from rfl]; ring
      _ ≤ (α / 16) * den + (n : ℝ) * (((α * c_den / (16 * B)) * σn ^ d) * B) :=
          add_le_add (mul_le_mul_of_nonneg_right hBθ_le hden_pos.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ_bound hB_pos.le) hn_pos.le)
      _ = (α / 16) * den + (α / 16) * (c_den * (n : ℝ) * σn ^ d) := by
          field_simp [hB_pos.ne']
      _ ≤ (α / 8) * den := by
          linarith [mul_le_mul_of_nonneg_left hden_lb (by positivity : 0 ≤ α / 16)]
  have hT2 : |∑ i : Fin n, S_J (X_fn i) * (e_fn i - slabStepFn B M₀ (e_fn i))| ≤
      (α / 16) * den := by
    have hterm : ∀ i : Fin n,
        |S_J (X_fn i) * (e_fn i - slabStepFn B M₀ (e_fn i))| ≤ v (X_fn i) * (α / 16) := fun i ↦ by
      have hS_nn : 0 ≤ S_J (X_fn i) := by
        rw [hS_J_eq]; exact stepLevelApprox_nonneg hKstar.le hθ0.le hθ1.le J (v (X_fn i))
      have hvb := stepLevelApprox_bounds hKstar hθ0 hθ1 J
        (hrng (σn⁻¹ • (x - X_fn i))).1 (hrng (σn⁻¹ • (x - X_fn i))).2
      rw [← hS_J_eq] at hvb
      rw [abs_mul, abs_of_nonneg hS_nn]
      exact mul_le_mul hvb.1
        ((abs_sub_slabStepFn_le hB_pos hM₀ (abs_le.mp (hnoise_ω i))).trans hη_M)
        (abs_nonneg _) (hrng (σn⁻¹ • (x - X_fn i))).1
    calc |∑ i : Fin n, S_J (X_fn i) * (e_fn i - slabStepFn B M₀ (e_fn i))|
        ≤ ∑ i : Fin n, v (X_fn i) * (α / 16) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
      _ = (α / 16) * den := by
          rw [← Finset.sum_mul, show ∑ i : Fin n, v (X_fn i) = den from rfl, mul_comm]
  obtain ⟨hint_pop_prod, hpop_sum⟩ := integral_finset_sum_prod_ind P_err (Finset.range (J + 1))
    Finset.univ (levelWeight θ Kstar J) (slabCenter B M₀) E (fun j _ ↦ hE_meas j)
    (slabSet B M₀) (fun q _ ↦ measurableSet_slabSet B M₀ q)
  change Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
    S_J z.1 * slabStepFn B M₀ z.2) P_err at hint_pop_prod
  change ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 * slabStepFn B M₀ z.2 ∂P_err =
    ∑ j ∈ Finset.range (J + 1), ∑ q : Fin M₀,
      (levelWeight θ Kstar J j * slabCenter B M₀ q) *
        P_err.real (E j ×ˢ slabSet B M₀ q) at hpop_sum
  obtain ⟨hint_SJ, hSJ_sum⟩ := integral_finset_sum_prod_ind P_err (Finset.range (J + 1))
    ({()} : Finset Unit) (levelWeight θ Kstar J) (fun _ ↦ 1) E (fun j _ ↦ hE_meas j)
    (fun _ ↦ Set.univ) (fun _ _ ↦ MeasurableSet.univ)
  have h1_unit : ∀ y : ℝ, ∑ _q ∈ ({()} : Finset Unit), (1 : ℝ) * Set.univ.indicator 1 y = 1 :=
    fun _ ↦ by simp
  simp_rw [h1_unit, mul_one, Finset.sum_singleton] at hint_SJ hSJ_sum
  change Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ S_J z.1) P_err at hint_SJ
  change ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 ∂P_err =
    ∑ j ∈ Finset.range (J + 1), levelWeight θ Kstar J j * P_err.real (E j ×ˢ Set.univ) at hSJ_sum
  have hint_pop_z2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ S_J z.1 * z.2) P_err ∧
      ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 * z.2 ∂P_err = 0 := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ S_J z.1 * z.2) = fun z ↦
        ∑ j ∈ Finset.range (J + 1), levelWeight θ Kstar J j *
          ((E j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z.1 * z.2) := by
      ext z; simp_rw [S_J, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm : ∀ j ∈ Finset.range (J + 1), Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        levelWeight θ Kstar J j *
          ((E j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z.1 * z.2)) P_err ∧
        ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, levelWeight θ Kstar J j *
          ((E j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z.1 * z.2) ∂P_err = 0 :=
      fun j _ ↦ by
        obtain ⟨hi, hz⟩ :=
          integral_indicator_mul_snd_errMap_eq_zero P hm_meas hm_bdd hm_ce hnoise (hE_meas j)
        exact ⟨hi.const_mul _, by rw [integral_const_mul, hz, mul_zero]⟩
    rw [heq]
    exact ⟨integrable_finsetSum _ fun j hj ↦ (hterm j hj).1,
      by rw [integral_finsetSum _ fun j hj ↦ (hterm j hj).1]
         exact Finset.sum_eq_zero fun j hj ↦ (hterm j hj).2⟩
  let I_pop : ℝ := ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 * slabStepFn B M₀ z.2 ∂P_err
  have hSJ_emp := sum_finset_prod_ind hn1 (Finset.range (J + 1)) ({()} : Finset Unit)
    (levelWeight θ Kstar J) (fun _ ↦ 1) E (fun _ ↦ Set.univ) (fun i ↦ errMap m (ω i))
  simp_rw [h1_unit, mul_one, Finset.sum_singleton] at hSJ_emp
  have hSJ_int_bound : ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 ∂P_err ≤
      (n : ℝ)⁻¹ * (∑ i : Fin n, S_J (X_fn i)) + Kstar * (2 * η_univ * σn ^ d) := by
    rw [hSJ_sum]
    calc ∑ j ∈ Finset.range (J + 1), levelWeight θ Kstar J j * P_err.real (E j ×ˢ Set.univ)
        ≤ ∑ j ∈ Finset.range (J + 1), levelWeight θ Kstar J j *
            (empiricalExpectation (fun i : Fin n ↦ errMap m (ω i))
              ((E j ×ˢ Set.univ).indicator 1) + 2 * η_univ * σn ^ d) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
            have htr := uniform_ball_slab_transfer hd P hcomp hp_nn hp_meas hPX_eq hm_meas
              (mul_pos (by positivity : 0 < η_univ) hσd_pos) MeasurableSet.univ hn1 hsupp_all
              x hx (E j) (hE_shape j)
            linarith [(abs_sub_le_iff.mp htr).2, hvc_un])
            (levelWeight_nonneg hKstar.le hθ0.le hθ1.le J j)
      _ = (n : ℝ)⁻¹ * (∑ i : Fin n, S_J (X_fn i)) + Kstar * (2 * η_univ * σn ^ d) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_levelWeight_eq]
          congr 1
          rw [show (∑ i : Fin n, S_J (X_fn i)) = ∑ i : Fin n, ∑ j ∈ Finset.range (J + 1),
            levelWeight θ Kstar J j * (E j).indicator 1 (errMap m (ω i)).1 from rfl,
            hSJ_emp, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hT4 : (n : ℝ) * |I_pop| ≤ (α / 8) * den := by
    have hpop_eq : I_pop =
        ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 * (slabStepFn B M₀ z.2 - z.2) ∂P_err := by
      have hsub : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
            S_J z.1 * (slabStepFn B M₀ z.2 - z.2)) =
          fun z ↦ S_J z.1 * slabStepFn B M₀ z.2 - S_J z.1 * z.2 := by ext z; ring
      rw [hsub, integral_sub hint_pop_prod hint_pop_z2.1, hint_pop_z2.2, sub_zero]
    have hnorm_le :
        |I_pop| ≤ (B / (M₀ : ℝ)) * ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 ∂P_err := by
      rw [hpop_eq, ← Real.norm_eq_abs, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        ((hint_pop_prod.sub hint_pop_z2.1).congr (ae_of_all _ fun z ↦ by dsimp; ring)).norm
        (hint_SJ.const_mul (B / (M₀ : ℝ))) ?_)
      filter_upwards [hP_err_bdd] with z hz
      have hS_nn : 0 ≤ S_J z.1 := by
        rw [hS_J_eq]; exact stepLevelApprox_nonneg hKstar.le hθ0.le hθ1.le J (v z.1)
      have hdiff_le : |slabStepFn B M₀ z.2 - z.2| ≤ B / (M₀ : ℝ) := by
        rw [abs_sub_comm]; exact abs_sub_slabStepFn_le hB_pos hM₀ (abs_le.mp hz)
      change ‖S_J z.1 * (slabStepFn B M₀ z.2 - z.2)‖ ≤ (B / (M₀ : ℝ)) * S_J z.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hS_nn, mul_comm (B / (M₀ : ℝ))]
      exact mul_le_mul_of_nonneg_left hdiff_le hS_nn
    have hnSJ_le : ∑ i : Fin n, S_J (X_fn i) ≤ den := Finset.sum_le_sum fun i _ ↦ by
      rw [hS_J_eq]
      exact (stepLevelApprox_bounds hKstar hθ0 hθ1 J
        (hrng (σn⁻¹ • (x - X_fn i))).1 (hrng (σn⁻¹ • (x - X_fn i))).2).1
    have hmul_int : (n : ℝ) * ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 ∂P_err ≤ 2 * den := by
      calc (n : ℝ) * ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 ∂P_err
          ≤ (n : ℝ) *
              ((n : ℝ)⁻¹ * (∑ i : Fin n, S_J (X_fn i)) + Kstar * (2 * η_univ * σn ^ d)) :=
            mul_le_mul_of_nonneg_left hSJ_int_bound hn_pos.le
        _ = (∑ i : Fin n, S_J (X_fn i)) + (2 * Kstar * η_univ) * (n : ℝ) * σn ^ d := by
            rw [mul_add, ← mul_assoc (n : ℝ) (n : ℝ)⁻¹, mul_inv_cancel₀ hn_pos.ne', one_mul]; ring
        _ = (∑ i : Fin n, S_J (X_fn i)) + c_den * (n : ℝ) * σn ^ d := by
            congr 2; dsimp [η_univ]; field_simp [hKstar.ne']
        _ ≤ 2 * den := by linarith [hnSJ_le, hden_lb]
    calc (n : ℝ) * |I_pop|
        ≤ (B / (M₀ : ℝ)) * ((n : ℝ) * ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, S_J z.1 ∂P_err) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hnorm_le hn_pos.le
      _ ≤ (α / 16) * (2 * den) := mul_le_mul hη_M hmul_int
          (mul_nonneg hn_pos.le (integral_nonneg fun z ↦ by
            rw [hS_J_eq]; exact stepLevelApprox_nonneg hKstar.le hθ0.le hθ1.le J (v z.1)))
          (by positivity)
      _ = (α / 8) * den := by ring
  have hT3 : |∑ i : Fin n, S_J (X_fn i) * slabStepFn B M₀ (e_fn i) - (n : ℝ) * I_pop| ≤
      (α / 4) * den := by
    let disc : ℕ → Fin M₀ → ℝ := fun j q ↦
      empiricalExpectation (fun i : Fin n ↦ errMap m (ω i))
        ((E j ×ˢ slabSet B M₀ q).indicator 1) - P_err.real (E j ×ˢ slabSet B M₀ q)
    have hemp_sum := sum_finset_prod_ind hn1 (Finset.range (J + 1)) Finset.univ
      (levelWeight θ Kstar J) (slabCenter B M₀) E (slabSet B M₀) (fun i ↦ errMap m (ω i))
    have hexp_diff : ∑ i : Fin n, S_J (X_fn i) * slabStepFn B M₀ (e_fn i) - (n : ℝ) * I_pop =
        (n : ℝ) * ∑ j ∈ Finset.range (J + 1), ∑ q : Fin M₀,
          (levelWeight θ Kstar J j * slabCenter B M₀ q) * disc j q := by
      change ∑ i : Fin n,
          (∑ j ∈ Finset.range (J + 1),
            levelWeight θ Kstar J j * (E j).indicator 1 (errMap m (ω i)).1) *
          (∑ q : Fin M₀, slabCenter B M₀ q * (slabSet B M₀ q).indicator 1 (errMap m (ω i)).2) -
        (n : ℝ) * I_pop = _
      rw [hemp_sum]; dsimp [I_pop, disc]; rw [hpop_sum]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
    have hterm_le : ∀ j ∈ Finset.range (J + 1), ∀ q : Fin M₀,
        |(levelWeight θ Kstar J j * slabCenter B M₀ q) * disc j q| ≤
          levelWeight θ Kstar J j * B * (2 * η_slab * σn ^ d) := fun j _ q ↦ by
      have htr := uniform_ball_slab_transfer hd P hcomp hp_nn hp_meas hPX_eq hm_meas
        (mul_pos (by positivity : 0 < η_slab) hσd_pos) (measurableSet_slabSet B M₀ q) hn1
        hsupp_all x hx (E j) (hE_shape j)
      have hdisc_le : |disc j q| ≤ 2 * η_slab * σn ^ d := by
        dsimp [disc, P_err]
        change |empiricalExpectation (fun i : Fin n ↦ errMap m (ω i))
            ((E j ×ˢ slabSet B M₀ q).indicator 1) -
          (Measure.map (errMap m) P).real (E j ×ˢ slabSet B M₀ q)| ≤ 2 * η_slab * σn ^ d
        linarith [htr, hvc_sn q]
      rw [abs_mul, abs_mul, abs_of_nonneg (levelWeight_nonneg hKstar.le hθ0.le hθ1.le J j)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_slabCenter_le hB_pos hM₀ q)
        (levelWeight_nonneg hKstar.le hθ0.le hθ1.le J j)) hdisc_le (abs_nonneg _)
        (mul_nonneg (levelWeight_nonneg hKstar.le hθ0.le hθ1.le J j) hB_pos.le)
    rw [hexp_diff, abs_mul, abs_of_nonneg hn_pos.le]
    calc (n : ℝ) * |∑ j ∈ Finset.range (J + 1), ∑ q : Fin M₀,
            (levelWeight θ Kstar J j * slabCenter B M₀ q) * disc j q|
        ≤ (n : ℝ) * ∑ j ∈ Finset.range (J + 1), ∑ _q : Fin M₀,
            levelWeight θ Kstar J j * B * (2 * η_slab * σn ^ d) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j hj ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun q _ ↦ hterm_le j hj q))) hn_pos.le
      _ = (2 * Kstar * (M₀ : ℝ) * B * η_slab) * (n : ℝ) * σn ^ d := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hs : ∑ j ∈ Finset.range (J + 1),
              (M₀ : ℝ) * (levelWeight θ Kstar J j * B * (2 * η_slab * σn ^ d)) =
              (M₀ : ℝ) * (∑ j ∈ Finset.range (J + 1), levelWeight θ Kstar J j) *
                (B * (2 * η_slab * σn ^ d)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
          rw [hs, sum_levelWeight_eq]; ring
      _ = (α / 4) * (c_den * (n : ℝ) * σn ^ d) := by
          rw [show 2 * Kstar * (M₀ : ℝ) * B * η_slab = (α / 4) * c_den by
            dsimp [η_slab]; field_simp [hKstar.ne', hM₀_pos.ne', hB_pos.ne']; ring]
          ring
      _ ≤ (α / 4) * den := mul_le_mul_of_nonneg_left hden_lb (by positivity)
  have hsplit_eq : ∑ i : Fin n, v (X_fn i) * e_fn i =
      (∑ i : Fin n, (v (X_fn i) - S_J (X_fn i)) * e_fn i) +
      (∑ i : Fin n, S_J (X_fn i) * (e_fn i - slabStepFn B M₀ (e_fn i))) +
      (∑ i : Fin n, S_J (X_fn i) * slabStepFn B M₀ (e_fn i) - (n : ℝ) * I_pop) +
      (n : ℝ) * I_pop := by simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have hnum_le : |∑ i : Fin n, v (X_fn i) * e_fn i| ≤ α * den := by
    rw [hsplit_eq]
    have h1 := abs_add_le
      ((∑ i : Fin n, (v (X_fn i) - S_J (X_fn i)) * e_fn i) +
        (∑ i : Fin n, S_J (X_fn i) * (e_fn i - slabStepFn B M₀ (e_fn i))) +
        (∑ i : Fin n, S_J (X_fn i) * slabStepFn B M₀ (e_fn i) - (n : ℝ) * I_pop))
      ((n : ℝ) * I_pop)
    have h2 := abs_add_le
      ((∑ i : Fin n, (v (X_fn i) - S_J (X_fn i)) * e_fn i) +
        (∑ i : Fin n, S_J (X_fn i) * (e_fn i - slabStepFn B M₀ (e_fn i))))
      (∑ i : Fin n, S_J (X_fn i) * slabStepFn B M₀ (e_fn i) - (n : ℝ) * I_pop)
    have h3 := abs_add_le
      (∑ i : Fin n, (v (X_fn i) - S_J (X_fn i)) * e_fn i)
      (∑ i : Fin n, S_J (X_fn i) * (e_fn i - slabStepFn B M₀ (e_fn i)))
    rw [abs_mul, abs_of_nonneg hn_pos.le] at h1
    nlinarith [h1, h2, h3, hT1, hT2, hT3, hT4, hα, hden_pos]
  exact ⟨(div_le_iff₀ hden_pos).mpr hnum_le, hden_pos⟩

private lemma noise_ae_eventually_le {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRepairedKernel d K)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hP : IsAhlforsRegularDist d P) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n) atTop atTop)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {M B : ℝ} (hB_nn : 0 ≤ B) (hm_bdd : ∀ x ∈ (P.map Prod.fst).support, |m x| ≤ M)
    (hm_ce : P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] fun z ↦ m z.1)
    (hnoise : ∀ᵐ z ∂P, |z.2 - m z.1| ≤ B) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ (P.map Prod.fst).support,
        |∑ i : Fin n, K ((σ n)⁻¹ • (x - (ω i).1)) * ((ω i).2 - m (ω i).1)| /
            kernelRegDenom K (σ n) (fun i : Fin n ↦ (ω i).1) x ≤ α ∧
          0 < kernelRegDenom K (σ n) (fun i : Fin n ↦ (ω i).1) x := by
  obtain ⟨c_den, hc_den, hden_ae⟩ := eventually_denom_ge_of_ahlfors
    (IsRepairedKernel.toIsPaperKernel hd hK) hP hσ_pos hσ_tend hbw
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ P
  have hnoise_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, |(ω i).2 - m (ω i).1| ≤ B := by
    rw [ae_all_iff]; intro i
    have hmap : μ.map (fun ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ ↦ ω i) = P :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) i
    exact (Measure.tendsto_ae_map (measurable_pi_apply i).aemeasurable).eventually (hmap ▸ hnoise)
  by_cases hB0 : B = 0
  · filter_upwards [hden_ae, hnoise_all] with ω hden_ev hnoise_ω
    filter_upwards [hden_ev, eventually_ge_atTop 1] with n hden_n hn1 x hx
    have hsum0 : ∑ i : Fin n, K ((σ n)⁻¹ • (x - (ω i).1)) * ((ω i).2 - m (ω i).1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hle := hnoise_ω i; rw [hB0] at hle; rw [abs_nonpos_iff.mp hle, mul_zero]
    rw [hsum0, abs_zero, zero_div]
    exact ⟨hα.le, (mul_pos (mul_pos hc_den (by exact_mod_cast hn1))
      (pow_pos (hσ_pos n) d)).trans_le (hden_n x hx)⟩
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    obtain ⟨L, Kstar, hKstar, hrng, hK_eq, hL_anti, _, _, _, _⟩ :=
      kstar_pos_of_isRepairedKernel hd hK
    obtain ⟨⟨hcomp, p, _, _, _, _, _, _, _, hp_nn, hp_meas, hPX_eq, _⟩, _⟩ := hP
    let θ : ℝ := min (1 / 2) (α / (32 * B))
    have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hBθ_le : B * (θ / (1 - θ)) ≤ α / 16 := by
      have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
      have hdiv_le : θ / (1 - θ) ≤ 2 * θ := by rw [div_le_iff₀ (sub_pos.mpr hθ1)]; nlinarith
      calc B * (θ / (1 - θ)) ≤ B * (2 * θ) := mul_le_mul_of_nonneg_left hdiv_le hB_pos.le
        _ ≤ B * (2 * (α / (32 * B))) := by gcongr; exact min_le_right _ _
        _ = α / 16 := by field_simp [hB_pos.ne']; norm_num
    obtain ⟨N_M, hN_M⟩ := exists_nat_gt (16 * B / α)
    let M₀ : ℕ := N_M + 1
    have hM₀ : 1 ≤ M₀ := Nat.le_add_left 1 N_M
    have hη_M : B / (M₀ : ℝ) ≤ α / 16 := by
      have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
      have hgt : 16 * B / α < (M₀ : ℝ) := hN_M.trans (by exact_mod_cast Nat.lt_succ_self N_M)
      have h1 : 16 * B < (M₀ : ℝ) * α := (div_lt_iff₀ hα).mp hgt
      rw [div_le_div_iff₀ hM₀_pos (by norm_num : (0 : ℝ) < 16)]; linarith
    have hvc_univ := ae_tendsto_errVCDiscrepancy_div_sigma_pow P hm_meas MeasurableSet.univ
      hσ_pos hbw
    have hvc_slabs : ∀ᵐ ω ∂μ, ∀ q : Fin M₀,
        Tendsto (fun n : ℕ ↦ errVCDiscrepancy P m (slabSet B M₀ q) n ω / (σ n) ^ d)
          atTop (𝓝 0) := by
      rw [ae_all_iff]; intro q
      exact ae_tendsto_errVCDiscrepancy_div_sigma_pow P hm_meas (measurableSet_slabSet B M₀ q)
        hσ_pos hbw
    filter_upwards [hden_ae, ae_all_mem_support P, hnoise_all, hvc_univ, hvc_slabs] with
      ω hden_ev hsupp_all hnoise_ω hvc_u hvc_s
    have hvc_u_ev : ∀ᶠ n : ℕ in atTop,
        errVCDiscrepancy P m Set.univ n ω < (c_den / (2 * Kstar)) * (σ n) ^ d :=
      (hvc_u.eventually (gt_mem_nhds (by positivity : 0 < c_den / (2 * Kstar)))).mono
        fun n hn ↦ (div_lt_iff₀ (pow_pos (hσ_pos n) d)).mp hn
    have hvc_s_ev : ∀ᶠ n : ℕ in atTop, ∀ q : Fin M₀, errVCDiscrepancy P m (slabSet B M₀ q) n ω <
        (α * c_den / (8 * Kstar * (M₀ : ℝ) * B)) * (σ n) ^ d := by
      rw [eventually_all]; intro q
      exact ((hvc_s q).eventually
        (gt_mem_nhds (by positivity : 0 < α * c_den / (8 * Kstar * (M₀ : ℝ) * B)))).mono
        fun n hn ↦ (div_lt_iff₀ (pow_pos (hσ_pos n) d)).mp hn
    filter_upwards [hden_ev, hvc_u_ev, hvc_s_ev, eventually_ge_atTop 1] with
      n hden_n hvc_un hvc_sn hn1 x hx
    exact noise_num_bound hd hKstar hrng hK_eq hL_anti P hcomp hp_nn hp_meas hPX_eq hm_meas
      hB_pos hm_bdd hm_ce hnoise hθ0 hθ1 hα hBθ_le hM₀ hη_M hc_den (hσ_pos n) hn1 ω hsupp_all
      hnoise_ω hvc_un hvc_sn x hx (hden_n x hx)

private lemma tendsto_essSup_zero_of_unif {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [HereditarilyLindelofSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : ℕ → α → ℝ)
    (hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ μ.support, |f n x| ≤ ε) :
    Tendsto (fun n ↦ essSup (fun x ↦ |f n x|) μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hae : ∀ᵐ x ∂μ, |f n x| ≤ ε / 2 :=
    Filter.Eventually.mono Measure.support_mem_ae fun x hx ↦ hN n hn x hx
  have hcobdd : IsCoboundedUnder (· ≤ ·) (ae μ) (fun x ↦ |f n x|) :=
    isCoboundedUnder_le_of_le (ae μ) fun _ ↦ abs_nonneg _
  have h0_le : 0 ≤ essSup (fun x ↦ |f n x|) μ := by
    rw [← essSup_const' (μ := μ) (0 : ℝ)]
    exact essSup_mono_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (isCoboundedUnder_le_of_le (ae μ) fun _ ↦ le_rfl) ⟨ε / 2, hae⟩
  have hle : essSup (fun x ↦ |f n x|) μ ≤ ε / 2 := essSup_le_of_ae_le (ε / 2) hae hcobdd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]
  linarith

/-- **Repaired Devroye uniform convergence theorem** (`theoremdevroye`, `arXiv:2406.04068v1`,
Appendix C): under `IsRepairedKernel d K` (`u^d L(u) → 0`), `IsAhlforsRegularDist d P`, `1 ≤ d`,
`σ_n → 0`, and `n σ_n^{2d} / log n → ∞`, the Nadaraya–Watson estimator converges uniformly on
`supp(P_X)` and in `essSup` almost surely, under standard Lean axioms. -/
theorem theoremdevroye_repaired {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRepairedKernel d K)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hP : IsAhlforsRegularDist d P) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n) atTop atTop) :
    ∃ m : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable m ∧ ContinuousOn m (P.map Prod.fst).support ∧
      (P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] fun z ↦ m z.1) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P),
        (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ (P.map Prod.fst).support,
          |kernelRegEstimator K (σ n) (fun i : Fin n ↦ (ω i).1)
            (fun i : Fin n ↦ (ω i).2) x - m x| ≤ ε) ∧
        Tendsto (fun n : ℕ ↦
          essSup (fun x ↦ |kernelRegEstimator K (σ n) (fun i : Fin n ↦ (ω i).1)
            (fun i : Fin n ↦ (ω i).2) x - m x|) (P.map Prod.fst)) atTop (𝓝 0)) := by
  obtain ⟨m, hm_meas, hm_cont, hm_ce, hbias_ae⟩ :=
    bias_sup_tendsto_zero hd hK hP hσ_pos hσ_tend hbw
  have ⟨⟨hcomp, _, m₀, _, B, _, _, _, hB_nn, _, _, _, _, _, _, _, hm₀_ce, hnoise₀⟩, _⟩ := hP
  have hnoise : ∀ᵐ z ∂P, |z.2 - m z.1| ≤ B := by
    filter_upwards [hnoise₀, hm_ce.symm.trans hm₀_ce] with z hz hmz; simpa [hmz] using hz
  obtain ⟨M, hM_bdd⟩ := hcomp.exists_bound_of_continuousOn hm_cont
  have hM_abs : ∀ x ∈ (P.map Prod.fst).support, |m x| ≤ M := fun x hx ↦
    (Real.norm_eq_abs _).symm.trans_le (hM_bdd x hx)
  have hnoise_k : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ (P.map Prod.fst).support,
        |∑ i : Fin n, K ((σ n)⁻¹ • (x - (ω i).1)) * ((ω i).2 - m (ω i).1)| /
            kernelRegDenom K (σ n) (fun i : Fin n ↦ (ω i).1) x ≤ 1 / (2 * ((k : ℝ) + 1)) ∧
          0 < kernelRegDenom K (σ n) (fun i : Fin n ↦ (ω i).1) x := by
    rw [ae_all_iff]; intro k
    exact noise_ae_eventually_le hd hK hP hσ_pos hσ_tend hbw hm_meas hB_nn hM_abs hm_ce hnoise
      (by positivity : 0 < 1 / (2 * ((k : ℝ) + 1)))
  have hPX_prob : IsProbabilityMeasure (P.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  refine ⟨m, hm_meas, hm_cont, hm_ce, ?_⟩
  filter_upwards [hbias_ae, hnoise_k] with ω hbias_ω hnoise_ω
  have hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ (P.map Prod.fst).support,
      |kernelRegEstimator K (σ n) (fun i : Fin n ↦ (ω i).1)
        (fun i : Fin n ↦ (ω i).2) x - m x| ≤ ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ ε := by
      dsimp [δ]; rw [one_div, inv_le_comm₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) hε]; linarith
    filter_upwards [hbias_ω (δ / 2) (half_pos hδ_pos), hnoise_ω k] with n hb hn x hx
    obtain ⟨hnoise_le, hden_pos⟩ := hn x hx
    have hdiff_eq :
        kernelRegEstimator K (σ n) (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - m x =
          (kernelRegEstimator K (σ n) (fun i : Fin n ↦ (ω i).1)
            (fun i : Fin n ↦ m (ω i).1) x - m x) +
          (∑ i : Fin n, K ((σ n)⁻¹ • (x - (ω i).1)) * ((ω i).2 - m (ω i).1)) /
            kernelRegDenom K (σ n) (fun i : Fin n ↦ (ω i).1) x := by
      rw [kernelRegEstimator_def, kernelRegEstimator_def]; simp only [hden_pos.ne', ↓reduceIte]
      have hnum : ∑ i : Fin n, K ((σ n)⁻¹ • (x - (ω i).1)) * (ω i).2 =
          (∑ i : Fin n, K ((σ n)⁻¹ • (x - (ω i).1)) * m (ω i).1) +
            ∑ i : Fin n, K ((σ n)⁻¹ • (x - (ω i).1)) * ((ω i).2 - m (ω i).1) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hnum, add_div]; ring
    have htri : |kernelRegEstimator K (σ n) (fun i : Fin n ↦ (ω i).1)
          (fun i : Fin n ↦ (ω i).2) x - m x| ≤
        |kernelRegEstimator K (σ n) (fun i : Fin n ↦ (ω i).1)
          (fun i : Fin n ↦ m (ω i).1) x - m x| +
        |∑ i : Fin n, K ((σ n)⁻¹ • (x - (ω i).1)) * ((ω i).2 - m (ω i).1)| /
          kernelRegDenom K (σ n) (fun i : Fin n ↦ (ω i).1) x := by
      rw [hdiff_eq]
      exact (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hden_pos])
    have hhalf : 1 / (2 * ((k : ℝ) + 1)) = δ / 2 := by
      dsimp [δ]; rw [one_div, mul_inv, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv, ← one_div]
    linarith [hb x hx]
  exact ⟨hunif, tendsto_essSup_zero_of_unif (P.map Prod.fst) _ hunif⟩

end UniformConvergenceD

section Specialization1D

/-- 1D Nadaraya–Watson kernel denominator `∑ i, K ((x - X i) / σ)` on `ℝ`. -/
noncomputable def kernelRegDenom1D {n : ℕ} (K : ℝ → ℝ) (σ : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, K (σ⁻¹ * (x - X i))

lemma kernelRegDenom1D_def {n : ℕ} (K : ℝ → ℝ) (σ : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    kernelRegDenom1D K σ X x = ∑ i : Fin n, K (σ⁻¹ * (x - X i)) := rfl

/-- 1D Nadaraya–Watson kernel regression estimator (`\eqref{kernelreg}`) on `ℝ` (guarded to `0`
when the denominator vanishes). -/
noncomputable def kernelRegEstimator1D {n : ℕ} (K : ℝ → ℝ) (σ : ℝ) (X : Fin n → ℝ)
    (Y : Fin n → ℝ) (x : ℝ) : ℝ :=
  if kernelRegDenom1D K σ X x = 0 then 0
  else (∑ i : Fin n, K (σ⁻¹ * (x - X i)) * Y i) / kernelRegDenom1D K σ X x

lemma kernelRegEstimator1D_def {n : ℕ} (K : ℝ → ℝ) (σ : ℝ) (X : Fin n → ℝ)
    (Y : Fin n → ℝ) (x : ℝ) :
    kernelRegEstimator1D K σ X Y x = if kernelRegDenom1D K σ X x = 0 then 0
      else (∑ i : Fin n, K (σ⁻¹ * (x - X i)) * Y i) / kernelRegDenom1D K σ X x := rfl

lemma kernelRegDenom1D_eq_kernelRegDenom {n : ℕ} (K : ℝ → ℝ) (σ : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    kernelRegDenom1D K σ X x = kernelRegDenom (K ∘ euclidean1DEquiv) σ
      (fun i ↦ euclidean1DEquiv.symm (X i)) (euclidean1DEquiv.symm x) :=
  Finset.sum_congr rfl fun _ _ ↦ rfl

lemma kernelRegEstimator1D_eq_kernelRegEstimator {n : ℕ} (K : ℝ → ℝ) (σ : ℝ) (X : Fin n → ℝ)
    (Y : Fin n → ℝ) (x : ℝ) :
    kernelRegEstimator1D K σ X Y x = kernelRegEstimator (K ∘ euclidean1DEquiv) σ
      (fun i ↦ euclidean1DEquiv.symm (X i)) Y (euclidean1DEquiv.symm x) := by
  rw [kernelRegEstimator1D_def, kernelRegEstimator_def, kernelRegDenom1D_eq_kernelRegDenom]
  split_ifs <;> [rfl; congr 1]

lemma kernelRegEstimator1D_mem_Icc_of_zero_mem {n : ℕ} {K : ℝ → ℝ} (hK_nn : ∀ z, 0 ≤ K z)
    (σ : ℝ) (X : Fin n → ℝ) (Y : Fin n → ℝ) (x : ℝ) {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b)
    (hY : ∀ i, Y i ∈ Set.Icc a b) : kernelRegEstimator1D K σ X Y x ∈ Set.Icc a b := by
  rw [kernelRegEstimator1D_eq_kernelRegEstimator]
  exact kernelRegEstimator_mem_Icc_of_zero_mem (fun _ ↦ hK_nn _) σ _ Y _ h0 hY

/-- 1D analogue of `IsPaperKernel 1` (`kernelassumpt`) directly on `ℝ → ℝ`. -/
def IsPaperKernel1D (K : ℝ → ℝ) : Prop :=
  ∃ (L : ℝ → ℝ) (Kstar : ℝ), (∀ x, K x ∈ Set.Icc 0 Kstar) ∧ (∀ x, K x = L |x|) ∧
    AntitoneOn L (Set.Ici 0) ∧ Tendsto (fun u : ℝ ↦ u * L u) atTop (𝓝 0) ∧
    ∃ ustar > 0, 0 < L ustar

lemma isPaperKernel1D_def (K : ℝ → ℝ) :
    IsPaperKernel1D K = (∃ (L : ℝ → ℝ) (Kstar : ℝ), (∀ x, K x ∈ Set.Icc 0 Kstar) ∧
      (∀ x, K x = L |x|) ∧ AntitoneOn L (Set.Ici 0) ∧
      Tendsto (fun u : ℝ ↦ u * L u) atTop (𝓝 0) ∧ ∃ ustar > 0, 0 < L ustar) := rfl

@[simp]
lemma isPaperKernel1D_iff {K : ℝ → ℝ} :
    IsPaperKernel1D K ↔ ∃ (L : ℝ → ℝ) (Kstar : ℝ), (∀ x, K x ∈ Set.Icc 0 Kstar) ∧
      (∀ x, K x = L |x|) ∧ AntitoneOn L (Set.Ici 0) ∧
      Tendsto (fun u : ℝ ↦ u * L u) atTop (𝓝 0) ∧ ∃ ustar > 0, 0 < L ustar := Iff.rfl

lemma IsPaperKernel1D.toIsRepairedKernel_one {K : ℝ → ℝ} (hK : IsPaperKernel1D K) :
    IsRepairedKernel 1 (K ∘ euclidean1DEquiv) := by
  obtain ⟨L, Kstar, hrng, heq, hanti, htend, hustar⟩ := hK
  rw [isRepairedKernel_one_iff_isPaperKernel]
  refine ⟨L, Kstar, fun z ↦ hrng (euclidean1DEquiv z), fun z ↦ ?_, hanti, htend, hustar⟩
  have hnorm : ‖z‖ = |euclidean1DEquiv z| := by
    rw [← dist_zero_right z, ← euclidean1DEquiv.dist_eq z 0, Real.dist_eq,
      show euclidean1DEquiv 0 = 0 from rfl, sub_zero]
  rw [Function.comp_apply, heq, hnorm]

/-- 1D analogue of `IsPaperDist 1` (`distassumpt`) directly on `ℝ × ℝ`. -/
def IsPaperDist1D (P : Measure (ℝ × ℝ)) : Prop :=
  IsCompact (P.map Prod.fst).support ∧
  ∃ (p : ℝ → ℝ) (m : ℝ → ℝ) (M B c₀ : ℝ),
    0 < c₀ ∧ 0 ≤ M ∧ 0 ≤ B ∧ (∀ x, 0 ≤ p x) ∧ Measurable p ∧
    P.map Prod.fst = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
    (∀ x ∈ (P.map Prod.fst).support, c₀ ≤ p x) ∧
    Measurable m ∧ ContinuousOn m (P.map Prod.fst).support ∧
    (∀ x ∈ (P.map Prod.fst).support, |m x| ≤ M) ∧
    P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] (fun z ↦ m z.1) ∧
    ∀ᵐ z ∂P, |z.2 - m z.1| ≤ B

lemma isPaperDist1D_of_interval {P : Measure (ℝ × ℝ)}
    (hsupp : ∃ a b : ℝ, (P.map Prod.fst).support = Set.Icc a b)
    {p m : ℝ → ℝ} {B c₀ : ℝ} (hc₀ : 0 < c₀) (hB : 0 ≤ B) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_meas : Measurable p)
    (hPX_eq : P.map Prod.fst = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_lb : ∀ x ∈ (P.map Prod.fst).support, c₀ ≤ p x) (hm_meas : Measurable m)
    (hm_cont : ContinuousOn m (P.map Prod.fst).support)
    (hm_ce : P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] fun z ↦ m z.1)
    (hnoise : ∀ᵐ z ∂P, |z.2 - m z.1| ≤ B) : IsPaperDist1D P := by
  obtain ⟨a, b, hEq⟩ := hsupp
  have hcomp : IsCompact (P.map Prod.fst).support := hEq ▸ isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hm_cont
  exact ⟨hcomp, p, m, max M₀ 0, B, c₀, hc₀, le_max_right M₀ 0, hB, hp_nn, hp_meas, hPX_eq,
    hp_lb, hm_meas, hm_cont,
    fun x hx ↦ ((Real.norm_eq_abs _).symm.trans_le (hM₀ x hx)).trans (le_max_left M₀ 0),
    hm_ce, hnoise⟩

/-- Any two functions that are continuous on `supp(P_X)` and agree `P`-a.e. in `z.1` coincide
pointwise on `supp(P_X)`. -/
theorem eqOn_support_of_continuousOn_ae_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HereditarilyLindelofSpace E] (P : Measure (E × ℝ)) {m₁ m₂ : E → ℝ}
    (hm₁ : ContinuousOn m₁ (P.map Prod.fst).support)
    (hm₂ : ContinuousOn m₂ (P.map Prod.fst).support)
    (hae : (fun z : E × ℝ ↦ m₁ z.1) =ᵐ[P] fun z ↦ m₂ z.1) :
    Set.EqOn m₁ m₂ (P.map Prod.fst).support := by
  intro x hx
  by_contra hne
  have hnhds := (((hm₁ x hx).sub (hm₂ x hx)).abs).eventually
    (lt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hne)))
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hnhds
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := hnhds
  have hpos_U : 0 < (P.map Prod.fst) U := by
    rw [Measure.support_eq_forall_isOpen] at hx; exact hx U hxU hU_open
  have hS_null : P (Prod.fst ⁻¹' (P.map Prod.fst).supportᶜ) = 0 := by
    rw [← Measure.map_apply measurable_fst Measure.isClosed_support.measurableSet.compl]
    exact Measure.measure_compl_support (μ := P.map Prod.fst)
  have hU_null : P (Prod.fst ⁻¹' U) = 0 := by
    refine measure_mono_null (fun z hzU ↦ ?_) (measure_union_null hS_null (ae_iff.mp hae))
    by_cases hzS : z.1 ∈ (P.map Prod.fst).support
    · exact Or.inr fun heq ↦ by simpa [heq] using hU_sub z.1 hzU hzS
    · exact Or.inl hzS
  rw [Measure.map_apply measurable_fst hU_open.measurableSet, hU_null] at hpos_U
  exact lt_irrefl 0 hpos_U

private lemma condExp_fst_map_equiv {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (e : E₁ ≃ᵐ E₂) (P₁ : Measure (E₁ × ℝ)) [IsFiniteMeasure P₁] {m₁ : E₁ → ℝ}
    (hm₁ : Measurable m₁) (hm_int : Integrable (fun z ↦ m₁ z.1) P₁)
    (hsnd_int : Integrable Prod.snd P₁)
    (hce : P₁[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P₁] fun z ↦ m₁ z.1) :
    let φ : E₁ × ℝ → E₂ × ℝ := fun z ↦ (e z.1, z.2)
    (P₁.map φ)[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P₁.map φ]
      fun z ↦ m₁ (e.symm z.1) := by
  intro φ
  have hφ : Measurable φ := (e.measurable.comp measurable_fst).prodMk measurable_snd
  have hm₂ : Measurable (fun x : E₂ ↦ m₁ (e.symm x)) := hm₁.comp e.symm.measurable
  have hm₂_int : Integrable (fun z : E₂ × ℝ ↦ m₁ (e.symm z.1)) (P₁.map φ) :=
    (integrable_map_measure (hm₂.comp measurable_fst).aestronglyMeasurable
      hφ.aemeasurable).mpr (hm_int.congr (ae_of_all _ fun z ↦ by simp [φ]))
  have hsnd_int₂ : Integrable Prod.snd (P₁.map φ) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hφ.aemeasurable).mpr hsnd_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hsnd_int₂
    (fun s _ _ ↦ hm₂_int.integrableOn) (fun s hs _ ↦ ?_)
    (hm₂.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
  obtain ⟨B₂, hB₂, rfl⟩ := hs
  let B₁ : Set E₁ := e ⁻¹' B₂
  have hB₁ : MeasurableSet B₁ := e.measurable hB₂
  have hpre : φ ⁻¹' (Prod.fst ⁻¹' B₂) = Prod.fst ⁻¹' B₁ := rfl
  have hl := setIntegral_map (μ := P₁) (measurable_fst hB₂)
    (hm₂.comp measurable_fst).aestronglyMeasurable hφ.aemeasurable
  have hr := setIntegral_map (μ := P₁) (measurable_fst hB₂) measurable_snd.aestronglyMeasurable
    hφ.aemeasurable
  rw [hpre] at hl hr
  have hce_set := setIntegral_condExp measurable_fst.comap_le hsnd_int ⟨B₁, hB₁, rfl⟩
  have hcongr : ∫ z in Prod.fst ⁻¹' B₁,
        P₁[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] z ∂P₁ =
      ∫ z in Prod.fst ⁻¹' B₁, m₁ z.1 ∂P₁ :=
    setIntegral_congr_ae (measurable_fst hB₁) (hce.mono fun z hz _ ↦ hz)
  rw [show (fun x : E₂ × ℝ ↦ m₁ (e.symm x.1)) = (fun x ↦ m₁ (e.symm x)) ∘ Prod.fst from rfl,
    hl, hr]
  simpa [φ] using hcongr.symm.trans hce_set

/-- **1D interval specialization of `theoremdevroye_repaired`**: uniform and `essSup`
convergence of `kernelRegEstimator1D` on `Set.Icc a b` (`a < b`) under `IsPaperKernel1D` and
`IsPaperDist1D`, transferred via `euclidean1DEquiv` and `isAhlforsRegularDist_of_interval` under
standard Lean axioms. -/
theorem theoremdevroye_interval_real
    {K_1d : ℝ → ℝ} (hK : IsPaperKernel1D K_1d)
    {P_1d : Measure (ℝ × ℝ)} [IsProbabilityMeasure P_1d] (hP : IsPaperDist1D P_1d)
    {a b : ℝ} (hab : a < b) (hsupp : (P_1d.map Prod.fst).support = Set.Icc a b)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ 2 / Real.log n) atTop atTop) :
    ∃ m : ℝ → ℝ,
      Measurable m ∧ ContinuousOn m (Set.Icc a b) ∧
      (P_1d[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P_1d] fun z ↦ m z.1) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P_1d),
        (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc a b,
          |kernelRegEstimator1D K_1d (σ n) (fun i : Fin n ↦ (ω i).1)
            (fun i : Fin n ↦ (ω i).2) x - m x| ≤ ε) ∧
        Tendsto (fun n : ℕ ↦
          essSup (fun x ↦ |kernelRegEstimator1D K_1d (σ n) (fun i : Fin n ↦ (ω i).1)
            (fun i : Fin n ↦ (ω i).2) x - m x|) (P_1d.map Prod.fst)) atTop (𝓝 0)) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := euclidean1DEquiv.symm.toHomeomorph.toMeasurableEquiv
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) × ℝ := fun z ↦ (e z.1, z.2)
  have hφ_meas : Measurable φ := (e.measurable.comp measurable_fst).prodMk measurable_snd
  let P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := P_1d.map φ
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hPX_eq_map : P.map Prod.fst = (P_1d.map Prod.fst).map euclidean1DEquiv.symm := by
    rw [Measure.map_map measurable_fst hφ_meas,
      Measure.map_map euclidean1DEquiv.symm.continuous.measurable measurable_fst]; rfl
  have hsupp_euc : (P.map Prod.fst).support = euclidean1DEquiv ⁻¹' Set.Icc a b := by
    ext x
    rw [hPX_eq_map, Measure.support_eq_forall_isOpen, Set.mem_preimage, ← hsupp,
      Measure.support_eq_forall_isOpen]
    constructor
    · intro hx U hxU hU_open
      have hpre := euclidean1DEquiv.continuous.isOpen_preimage U hU_open
      have hpos := hx (euclidean1DEquiv ⁻¹' U) hxU hpre
      rwa [Measure.map_apply euclidean1DEquiv.symm.continuous.measurable hpre.measurableSet,
        show euclidean1DEquiv.symm ⁻¹' (euclidean1DEquiv ⁻¹' U) = U by ext t; simp] at hpos
    · intro hx V hxV hV_open
      have hx_pre : euclidean1DEquiv x ∈ euclidean1DEquiv.symm ⁻¹' V := by
        rw [Set.mem_preimage, euclidean1DEquiv.symm_apply_apply]; exact hxV
      have hpos := hx (euclidean1DEquiv.symm ⁻¹' V) hx_pre
        (euclidean1DEquiv.symm.continuous.isOpen_preimage V hV_open)
      rwa [Measure.map_apply euclidean1DEquiv.symm.continuous.measurable hV_open.measurableSet]
  obtain ⟨_, p₁, m₁, M, B, c₀, hc₀, hM_nn, hB_nn, hp_nn, hp_meas, hPX_eq1, hp_lb,
    hm_meas1, hm_cont1, hm_bdd1, hm_ce1, hnoise1⟩ := hP
  have hae_supp1 : ∀ᵐ z ∂P_1d, z.1 ∈ (P_1d.map Prod.fst).support := by
    rw [ae_iff]; change P_1d (Prod.fst ⁻¹' (P_1d.map Prod.fst).supportᶜ) = 0
    rw [← Measure.map_apply measurable_fst Measure.isClosed_support.measurableSet.compl,
      Measure.measure_compl_support (μ := P_1d.map Prod.fst)]
  have hm₁_int1 : Integrable (fun z ↦ m₁ z.1) P_1d :=
    (integrable_const M).mono' (hm_meas1.comp measurable_fst).aestronglyMeasurable
      (hae_supp1.mono fun z hz ↦ (Real.norm_eq_abs _).trans_le (hm_bdd1 z.1 hz))
  have hsnd_int1 : Integrable Prod.snd P_1d := by
    have hsub : Integrable (fun z ↦ z.2 - m₁ z.1) P_1d := (integrable_const B).mono'
      (measurable_snd.sub (hm_meas1.comp measurable_fst)).aestronglyMeasurable
      (hnoise1.mono fun z hz ↦ (Real.norm_eq_abs _).trans_le hz)
    rw [show (Prod.snd : ℝ × ℝ → ℝ) = fun z ↦ (z.2 - m₁ z.1) + m₁ z.1 by ext z; ring]
    exact hsub.add hm₁_int1
  have hP_paper : IsPaperDist 1 P := by
    refine ⟨hsupp_euc ▸ euclidean1DEquiv.toHomeomorph.isCompact_preimage.mpr isCompact_Icc,
      p₁ ∘ euclidean1DEquiv, m₁ ∘ euclidean1DEquiv, M, B, c₀, hc₀, hM_nn, hB_nn,
      fun x ↦ hp_nn (euclidean1DEquiv x), hp_meas.comp euclidean1DEquiv.continuous.measurable,
      ?_, fun x hx ↦ hp_lb _ (by rwa [hsupp_euc, Set.mem_preimage, ← hsupp] at hx),
      hm_meas1.comp euclidean1DEquiv.continuous.measurable,
      hm_cont1.comp euclidean1DEquiv.continuous.continuousOn
        (fun x hx ↦ by rwa [hsupp_euc, Set.mem_preimage, ← hsupp] at hx),
      fun x hx ↦ hm_bdd1 _ (by rwa [hsupp_euc, Set.mem_preimage, ← hsupp] at hx), ?_, ?_⟩
    · refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, hPX_eq_map,
        Measure.map_apply euclidean1DEquiv.symm.continuous.measurable hs, hPX_eq1,
        withDensity_apply _ (euclidean1DEquiv.symm.continuous.measurable hs),
        ← lintegral_indicator hs,
        ← lintegral_indicator (euclidean1DEquiv.symm.continuous.measurable hs),
        ← measurePreserving_euclidean1DEquiv_symm.lintegral_comp_emb
          euclidean1DEquiv.symm.toHomeomorph.measurableEmbedding]
      exact lintegral_congr fun t ↦ by by_cases ht : euclidean1DEquiv.symm t ∈ s <;> simp [ht]
    · exact condExp_fst_map_equiv e P_1d hm_meas1 hm₁_int1 hsnd_int1 hm_ce1
    · exact (ae_map_iff hφ_meas.aemeasurable (measurableSet_le (continuous_abs.measurable.comp
        (measurable_snd.sub ((hm_meas1.comp euclidean1DEquiv.continuous.measurable).comp
        measurable_fst))) measurable_const)).mpr (by simpa [φ, e] using hnoise1)
  obtain ⟨m_euc, hm_euc_meas, hm_euc_cont, hm_euc_ce, hae_euc⟩ := theoremdevroye_repaired le_rfl
    hK.toIsRepairedKernel_one (isAhlforsRegularDist_of_interval hP_paper hab hsupp_euc)
    hσ_pos hσ_tend (by simpa using hbw)
  let m : ℝ → ℝ := fun t ↦ m_euc (e t)
  have hm_meas : Measurable m := hm_euc_meas.comp e.measurable
  have hm_cont : ContinuousOn m (Set.Icc a b) :=
    hm_euc_cont.comp euclidean1DEquiv.symm.continuous.continuousOn fun t ht ↦ by
      dsimp [e]; rwa [hsupp_euc, Set.mem_preimage, euclidean1DEquiv.apply_symm_apply]
  have hm_ce : P_1d[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P_1d]
      fun z ↦ m z.1 := by
    obtain ⟨M_e, hM_e⟩ := (hsupp_euc ▸ euclidean1DEquiv.toHomeomorph.isCompact_preimage.mpr
      isCompact_Icc).exists_bound_of_continuousOn hm_euc_cont
    have hm_euc_int : Integrable (fun z ↦ m_euc z.1) P :=
      integrable_fst_m_of_bdd P hm_euc_meas fun x hx ↦
        (Real.norm_eq_abs _).symm.trans_le (hM_e x hx)
    have hsnd_int : Integrable Prod.snd P :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable hφ_meas.aemeasurable).mpr
        hsnd_int1
    have hback := condExp_fst_map_equiv e.symm P hm_euc_meas hm_euc_int hsnd_int hm_euc_ce
    have hP_map_back :
        P.map (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (e.symm z.1, z.2)) = P_1d := by
      dsimp [P]
      have hback_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (e.symm z.1, z.2)) :=
        (e.symm.measurable.comp measurable_fst).prodMk measurable_snd
      rw [Measure.map_map hback_meas hφ_meas]
      convert Measure.map_id; ext z <;> simp [φ]
    simpa [hP_map_back, m] using hback
  let Φ : (ℕ → ℝ × ℝ) → (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) := fun ω n ↦ φ (ω n)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun n ↦ hφ_meas.comp (measurable_pi_apply n)
  have hΦ_map : (Measure.infinitePi fun _ : ℕ ↦ P_1d).map Φ =
      Measure.infinitePi fun _ : ℕ ↦ P :=
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ P_1d) (fun _ ↦ hφ_meas)
  have hae_1d : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P_1d),
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc a b,
        |kernelRegEstimator1D K_1d (σ n) (fun i : Fin n ↦ (ω i).1)
          (fun i : Fin n ↦ (ω i).2) x - m x| ≤ ε) := by
    have h1 := (Measure.tendsto_ae_map hΦ_meas.aemeasurable).eventually (hΦ_map ▸ hae_euc)
    filter_upwards [h1] with ω hω ε hε
    filter_upwards [hω.1 ε hε] with n hn x hx
    have hx_euc : euclidean1DEquiv.symm x ∈ (P.map Prod.fst).support := by
      rwa [hsupp_euc, Set.mem_preimage, euclidean1DEquiv.apply_symm_apply]
    have hbound := hn (euclidean1DEquiv.symm x) hx_euc
    dsimp [Φ, φ, e] at hbound
    rwa [← kernelRegEstimator1D_eq_kernelRegEstimator K_1d (σ n)
      (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x] at hbound
  have hPX1d_prob : IsProbabilityMeasure (P_1d.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  refine ⟨m, hm_meas, hm_cont, hm_ce, ?_⟩
  filter_upwards [hae_1d] with ω hω
  exact ⟨hω, tendsto_essSup_zero_of_unif (P_1d.map Prod.fst) _
    fun ε hε ↦ (hω ε hε).mono fun _ hn x hx ↦ hn x (hsupp ▸ hx)⟩

end Specialization1D

end Papers.arxiv_2406_04068
