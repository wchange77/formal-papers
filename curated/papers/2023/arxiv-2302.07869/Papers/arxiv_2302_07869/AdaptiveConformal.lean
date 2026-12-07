module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Adaptive Conformal Inference, Local Coverage Error, and Active Expert Bounds

Formalizes the baseline Adaptive Conformal Inference (ACI) algorithm and its coverage and regret
guarantees (`prelim.tex`), the worst-case local coverage error metric `LCE_k` (`experiment.tex`),
and the active-expert cardinality and runtime bounds (`algorithm.tex`) from Bhatnagar, Wang,
Xiong, and Bai, *Improved Online Conformal Prediction via Strongly Adaptive Online Learning*
(`arXiv:2302.07869v1`):

1. **Empirical quantile (`eq:def_Q`) and ACI nested prediction sets (`eq:aci_ct`)**:
   `empiricalQuantile`, monotonicity `empiricalQuantile_mono` on `(0, 1]`, the boundary-guarded
   nested prediction set family `aciPredictionSets` (handling `s ≤ 0` as `∅` and `s ≥ 1` as
   `Set.univ` so nesting holds for all real iterates `ŝ_t`), and `aciPredictionSets_interior`.
2. **Adaptive Conformal Inference OGD (`eq:aci_ogd`, `eq:aci_coverage`, `eq:aci_regret`)**:
   `aciPred`, its miscoverage update `aciPred_succ_eq_add_miscoverage`, the average-subgradient
   identity `empiricalCoverageError_eq_abs_avg_grad`, iterate boundedness `aciPred_mem_Icc`,
   marginal coverage bound `aci_coverage_error` / `aci_coverage_error_of_mem_Icc`, and standard
   OGD regret bound `aci_regret_bound`.
3. **Worst-case local coverage error (`eq:sa_err`)**:
   `localCoverageError`, `localCoverageError_nonneg`, `le_localCoverageError`, and
   `localCoverageError_self_eq_empiricalCoverageError`.
4. **Active expert cardinality bound and off-by-one witness (`eq:lifetime`, `algorithm.tex:27`)**:
   `card_activeExperts_le` (`|Active(t)| ≤ g (⌊log₂ t⌋ + 1)`), cumulative runtime bound
   `sum_card_activeExperts_le`, and counterexample witness `errata_card_activeExperts_gt_mul_log`.

All proofs rely exclusively on standard Lean axioms.
-/

namespace Papers.arxiv_2302_07869

public section

open scoped BigOperators

/-! ### 1. Empirical Quantile (`eq:def_Q`) and ACI Nested Prediction Sets (`eq:aci_ct`) -/

/-- Empirical `q`-quantile `Q_q({S_τ}_{τ=1}^t) = inf {s ∈ ℝ : (1/t) ∑_{τ=1}^t 1{S_τ ≤ s} ≥ q}`
(`eq:def_Q`, `more_experiments.tex:48-50`). On `ℝ`, `sInf` totalizes empty sets (`q > 1`) and
unbounded-below sets (`q ≤ 0`) to `0`; `aciPredictionSets` explicitly maps `s ≤ 0` to `∅` and
`s ≥ 1` to `Set.univ` in accordance with the extended-real convention of Gibbs and Candès (2021)
(`eq:aci_ct`, `prelim.tex:45-48`). -/
noncomputable def empiricalQuantile (S : ℕ → ℝ) (t : ℕ) (q : ℝ) : ℝ :=
  sInf {s : ℝ | q ≤ (∑ τ ∈ Finset.Icc 1 t, if S τ ≤ s then (1 : ℝ) else 0) / (t : ℝ)}

/-- Unfolding equation for `empiricalQuantile` (`eq:def_Q`). -/
theorem empiricalQuantile_def (S : ℕ → ℝ) (t : ℕ) (q : ℝ) :
    empiricalQuantile S t q =
      sInf {s : ℝ | q ≤ (∑ τ ∈ Finset.Icc 1 t, if S τ ≤ s then (1 : ℝ) else 0) / (t : ℝ)} := by
  rw [empiricalQuantile]

/-- Monotonicity of the empirical quantile `Q_q({S_τ}_{τ=1}^t)` in the quantile level `q` on
`(0, 1]` for `t ≥ 1` (`eq:def_Q`, `more_experiments.tex:48-50`). -/
theorem empiricalQuantile_mono (S : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    empiricalQuantile S t q₁ ≤ empiricalQuantile S t q₂ := by
  rw [empiricalQuantile_def, empiricalQuantile_def]
  have hIcc : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  refine csInf_le_csInf ⟨(Finset.Icc 1 t).inf' hIcc S, fun s hs ↦ ?_⟩
    ⟨(Finset.Icc 1 t).sup' hIcc S, ?_⟩ fun _ hs ↦ hq₁₂.trans hs
  · by_contra hlt
    push Not at hlt
    have hsum : (∑ τ ∈ Finset.Icc 1 t, if S τ ≤ s then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun τ hτ ↦
        ite_eq_right_iff.mpr fun hle ↦ absurd (hlt.trans_le (Finset.inf'_le S hτ)) (not_lt.mpr hle)
    change q₁ ≤ (∑ τ ∈ Finset.Icc 1 t, if S τ ≤ s then (1 : ℝ) else 0) / (t : ℝ) at hs
    rw [hsum, zero_div] at hs
    linarith
  · have hcard : ((Finset.Icc 1 t).card : ℝ) = (t : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 t).card = t)
    have hsum : (∑ τ ∈ Finset.Icc 1 t,
        if S τ ≤ (Finset.Icc 1 t).sup' hIcc S then (1 : ℝ) else 0) = (t : ℝ) := by
      calc (∑ τ ∈ Finset.Icc 1 t, if S τ ≤ (Finset.Icc 1 t).sup' hIcc S then (1 : ℝ) else 0)
          = ∑ _τ ∈ Finset.Icc 1 t, (1 : ℝ) := Finset.sum_congr rfl fun τ hτ ↦
              ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.le_sup' S hτ) hnot
        _ = (t : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    change q₂ ≤ (∑ τ ∈ Finset.Icc 1 t,
      if S τ ≤ (Finset.Icc 1 t).sup' hIcc S then (1 : ℝ) else 0) / (t : ℝ)
    rw [hsum, div_self htpos.ne']
    exact hq₂

/-- ACI nested prediction sets (`eq:aci_ct`, `prelim.tex:45-48`) induced by score functions
`score` and observed data `(X, Y)`. Because OGD iterates `ŝ_t` on `ℝ` may leave `(0, 1)`, boundary
levels `s ≤ 0` map to `∅` and `s ≥ 1` map to `Set.univ` (matching the extended-real quantile
conventions `Q_q = -∞` for `q ≤ 0` and `Q_q = +∞` for `q ≥ 1`), with initial round `t ≤ 1`
returning `∅` for `s ≤ 0` and `Set.univ` for `s > 0`. -/
noncomputable def aciPredictionSets {𝒳 𝒴 : Type*} (score : ℕ → 𝒳 → 𝒴 → ℝ)
    (X : ℕ → 𝒳) (Y : ℕ → 𝒴) : NestedPredictionSets 𝒳 𝒴 where
  set t x s :=
    if t ≤ 1 then (if 0 < s then Set.univ else ∅)
    else if s ≤ 0 then ∅
    else if 1 ≤ s then Set.univ
    else {y | score t x y ≤ empiricalQuantile (fun τ ↦ score τ (X τ) (Y τ)) (t - 1) s}
  mono t x {s s'} hss' := by
    by_cases ht : t ≤ 1
    · simp only [ht, ↓reduceIte]
      by_cases hs : 0 < s
      · simp [hs, hs.trans_le hss']
      · simp [hs]
    · simp only [ht, ↓reduceIte]
      by_cases hs0 : s ≤ 0
      · simp [hs0]
      · have hs'0 : ¬ s' ≤ 0 := by linarith
        simp only [hs0, hs'0, ↓reduceIte]
        by_cases hs'1 : 1 ≤ s'
        · simp [hs'1]
        · have hs1 : ¬ 1 ≤ s := by linarith
          simp only [hs1, hs'1, ↓reduceIte]
          exact fun _ hy ↦ hy.trans
            (empiricalQuantile_mono _ (by omega) (not_le.mp hs0) hss' (not_le.mp hs'1).le)

/-- Unfolding equation for `aciPredictionSets` (`eq:aci_ct`). -/
theorem aciPredictionSets_def {𝒳 𝒴 : Type*} (score : ℕ → 𝒳 → 𝒴 → ℝ)
    (X : ℕ → 𝒳) (Y : ℕ → 𝒴) (t : ℕ) (x : 𝒳) (s : ℝ) :
    (aciPredictionSets score X Y).set t x s =
      if t ≤ 1 then (if 0 < s then Set.univ else ∅)
      else if s ≤ 0 then ∅
      else if 1 ≤ s then Set.univ
      else {y | score t x y ≤ empiricalQuantile (fun τ ↦ score τ (X τ) (Y τ)) (t - 1) s} := by
  rw [aciPredictionSets]

/-- On interior quantile levels `s ∈ (0, 1)` for `t ≥ 2`, `aciPredictionSets` equals the empirical
quantile sublevel set `{y | score t x y ≤ Q_s({score_τ(X_τ, Y_τ)}_{τ=1}^{t-1})}` verbatim
(`eq:aci_ct`, `prelim.tex:45-48`). -/
theorem aciPredictionSets_interior {𝒳 𝒴 : Type*} (score : ℕ → 𝒳 → 𝒴 → ℝ)
    (X : ℕ → 𝒳) (Y : ℕ → 𝒴) {t : ℕ} (ht : 2 ≤ t) (x : 𝒳) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (aciPredictionSets score X Y).set t x s =
      {y | score t x y ≤ empiricalQuantile (fun τ ↦ score τ (X τ) (Y τ)) (t - 1) s} := by
  rw [aciPredictionSets_def]
  simp [show ¬ t ≤ 1 by omega, not_le.mpr hs.1, not_le.mpr hs.2]

/-! ### 2. Adaptive Conformal Inference OGD (`eq:aci_ogd`, `eq:aci_coverage`, `eq:aci_regret`) -/

/-- Predicted radius sequence `ŝ_t` of Adaptive Conformal Inference (`eq:aci_ogd`,
`prelim.tex:38-40`) with 1-based indexing: `ŝ_1 = sInit` (`ŝ_0 = sInit` at dummy index `0`), and
`ŝ_{t+1} = ŝ_t - η * ∇ℓ^{(t)}(ŝ_t)` for `t ≥ 1`. -/
noncomputable def aciPred (α η sInit : ℝ) (S : ℕ → ℝ) : ℕ → ℝ
  | 0 => sInit
  | 1 => sInit
  | t + 2 =>
    let s := aciPred α η sInit S (t + 1)
    s - η * pinballGrad α (S (t + 1)) s

/-- Value of `aciPred` at dummy index `0`. -/
@[simp]
theorem aciPred_zero (α η sInit : ℝ) (S : ℕ → ℝ) :
    aciPred α η sInit S 0 = sInit := by
  rw [aciPred]

/-- Initial iterate `ŝ_1 = sInit` of `aciPred` (`prelim.tex:40`). -/
@[simp]
theorem aciPred_one (α η sInit : ℝ) (S : ℕ → ℝ) :
    aciPred α η sInit S 1 = sInit := by
  rw [aciPred]

/-- Unfolding equation for `aciPred` (`eq:aci_ogd`). -/
theorem aciPred_def (α η sInit : ℝ) (S : ℕ → ℝ) (t : ℕ) :
    aciPred α η sInit S t =
      if t ≤ 1 then sInit
      else aciPred α η sInit S (t - 1) -
        η * pinballGrad α (S (t - 1)) (aciPred α η sInit S (t - 1)) := by
  cases t with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ m => simp [aciPred, show ¬ m + 2 ≤ 1 by omega]

/-- One-step OGD subgradient update for `aciPred` (`eq:aci_ogd`, `prelim.tex:38-40`). -/
theorem aciPred_succ {α η sInit : ℝ} {S : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    aciPred α η sInit S (t + 1) =
      aciPred α η sInit S t - η * pinballGrad α (S t) (aciPred α η sInit S t) := by
  cases t with
  | zero => omega
  | succ k => rw [aciPred]

/-- Miscoverage form `ŝ_{t+1} = ŝ_t + η * (err_t - α)` of the ACI update (`eq:aci_ogd`,
`prelim.tex:38-40`). -/
theorem aciPred_succ_eq_add_miscoverage {α η sInit : ℝ} {S : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    aciPred α η sInit S (t + 1) =
      aciPred α η sInit S t + η * (miscoverage (S t) (aciPred α η sInit S t) - α) := by
  rw [aciPred_succ ht, pinballGrad_def]
  ring

/-- Empirical coverage error equals the absolute average pinball subgradient
`Err(T) = |(1 / T) ∑_{t=1}^T ∇ℓ^{(t)}(ŝ_t)|` for `T ≥ 1` (`prelim.tex:127`). -/
theorem empiricalCoverageError_eq_abs_avg_grad (α : ℝ) (S sHat : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    empiricalCoverageError α S sHat T =
      |(∑ t ∈ Finset.Icc 1 T, pinballGrad α (S t) (sHat t)) / (T : ℝ)| := by
  rw [empiricalCoverageError_def]
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 T).card = T)
  have hsum : (∑ t ∈ Finset.Icc 1 T, pinballGrad α (S t) (sHat t)) =
      (T : ℝ) * α - ∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (sHat t) := by
    calc (∑ t ∈ Finset.Icc 1 T, pinballGrad α (S t) (sHat t))
        = ∑ t ∈ Finset.Icc 1 T, (α - miscoverage (S t) (sHat t)) :=
          Finset.sum_congr rfl fun _ _ ↦ pinballGrad_def _ _ _
      _ = (T : ℝ) * α - ∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (sHat t) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsum, sub_div, mul_div_cancel_left₀ α hTpos.ne', abs_sub_comm]

/-- Boundedness of ACI iterates: whenever `S_t ∈ [0, D]` for `1 ≤ t < n` and
`sInit ∈ [-η α, D + η (1 - α)]`, the iterate `aciPred α η sInit S n` remains in
`[-η α, D + η (1 - α)]` (`prelim.tex:113-117`). -/
theorem aciPred_mem_Icc {α η sInit D : ℝ} {S : ℕ → ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hη : 0 < η) {n : ℕ} (hS : ∀ t, 1 ≤ t → t < n → S t ∈ Set.Icc 0 D)
    (hsInit : sInit ∈ Set.Icc (-η * α) (D + η * (1 - α))) :
    aciPred α η sInit S n ∈ Set.Icc (-η * α) (D + η * (1 - α)) := by
  induction n with
  | zero => simpa using hsInit
  | succ k ih =>
    cases k with
    | zero => simpa using hsInit
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hprev := ih fun t ht1 htm ↦ hS t ht1 (by omega)
      have hSm : S (m + 1) ∈ Set.Icc 0 D := hS (m + 1) hm1 (by omega)
      rw [aciPred_succ_eq_add_miscoverage hm1]
      set s := aciPred α η sInit S (m + 1)
      by_cases hlt : s < S (m + 1)
      · rw [miscoverage_of_lt hlt]
        exact ⟨by nlinarith [hprev.1], by nlinarith [hSm.2]⟩
      · rw [miscoverage_of_le (not_lt.mp hlt)]
        exact ⟨by nlinarith [hSm.1], by nlinarith [hprev.2]⟩

private theorem aciPred_telescope (α η sInit : ℝ) (S : ℕ → ℝ) (T : ℕ) :
    η * (∑ t ∈ Finset.Icc 1 T, (miscoverage (S t) (aciPred α η sInit S t) - α)) =
      aciPred α η sInit S (T + 1) - sInit := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    rw [Finset.sum_Icc_succ_top hk1, mul_add, ih, aciPred_succ_eq_add_miscoverage hk1]
    ring

/-- Marginal coverage guarantee for Adaptive Conformal Inference (`eq:aci_coverage`,
`prelim.tex:116`): when `S_t ∈ [0, D]` on `[1, T]` and `sInit ∈ [-η α, D + η (1 - α)]`,
`Err(T) ≤ (D + η) / (η T)`. -/
theorem aci_coverage_error {α η sInit D : ℝ} {S : ℕ → ℝ} {T : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : 0 < η) (hT : 1 ≤ T)
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hsInit : sInit ∈ Set.Icc (-η * α) (D + η * (1 - α))) :
    empiricalCoverageError α S (aciPred α η sInit S) T ≤ (D + η) / (η * (T : ℝ)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 T).card = T)
  have hsEnd : aciPred α η sInit S (T + 1) ∈ Set.Icc (-η * α) (D + η * (1 - α)) :=
    aciPred_mem_Icc hα0 hα1 hη (fun t ht1 htlt ↦ hS t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)) hsInit
  have hdiff : |aciPred α η sInit S (T + 1) - sInit| ≤ D + η :=
    abs_sub_le_iff.mpr ⟨by linarith [hsEnd.2, hsInit.1], by linarith [hsInit.2, hsEnd.1]⟩
  have hsum : (∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (aciPred α η sInit S t)) / (T : ℝ) - α =
      (aciPred α η sInit S (T + 1) - sInit) / (η * (T : ℝ)) := by
    have htel := aciPred_telescope α η sInit S T
    have havg : (∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (aciPred α η sInit S t)) - (T : ℝ) * α =
        ∑ t ∈ Finset.Icc 1 T, (miscoverage (S t) (aciPred α η sInit S t) - α) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [← havg] at htel
    field_simp [hη.ne', hTpos.ne']
    nlinarith
  rw [empiricalCoverageError_def, hsum, abs_div, abs_of_pos (mul_pos hη hTpos)]
  exact div_le_div_of_nonneg_right hdiff (mul_pos hη hTpos).le

/-- Marginal coverage guarantee `Err(T) ≤ (D + η) / (η T)` for `aciPred` when initialized in
`[0, D]` (`eq:aci_coverage`, `prelim.tex:116`). -/
theorem aci_coverage_error_of_mem_Icc {α η sInit D : ℝ} {S : ℕ → ℝ} {T : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : 0 < η) (hT : 1 ≤ T)
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hsInit : sInit ∈ Set.Icc 0 D) :
    empiricalCoverageError α S (aciPred α η sInit S) T ≤ (D + η) / (η * (T : ℝ)) :=
  aci_coverage_error hα0 hα1 hη hT hS ⟨by nlinarith [hsInit.1], by nlinarith [hsInit.2]⟩

private theorem pinballLoss_clamp_le {α S D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hS : S ∈ Set.Icc (0 : ℝ) D) (sStar : ℝ) :
    pinballLoss α S (min (max sStar 0) D) ≤ pinballLoss α S sStar := by
  have hD : 0 ≤ D := hS.1.trans hS.2
  by_cases hs0 : sStar < 0
  · rw [max_eq_right hs0.le, min_eq_left hD, pinballLoss_eq_max,
      pinballLoss_of_lt (hs0.trans_le hS.1)]
    exact max_le (by nlinarith) (by nlinarith [hS.1])
  · push Not at hs0
    by_cases hsD : sStar ≤ D
    · rw [max_eq_left hs0, min_eq_left hsD]
    · push Not at hsD
      rw [max_eq_left hs0, min_eq_right hsD.le, pinballLoss_of_le hS.2,
        pinballLoss_of_le (hS.2.trans hsD.le)]
      nlinarith

private theorem aciPred_sq_telescope (α η sInit u : ℝ) (S : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
        ((aciPred α η sInit S t - u) ^ 2 - (aciPred α η sInit S (t + 1) - u) ^ 2) =
      (sInit - u) ^ 2 - (aciPred α η sInit S (T + 1) - u) ^ 2 := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    ring

/-- Standard online gradient descent quantile-regret guarantee for ACI (`eq:aci_regret`,
`prelim.tex:118-123`): when `S_t ∈ [0, D]` on `[1, T]` and `sInit ∈ [0, D]`,
`Reg(T) ≤ D^2 / (2 η) + (η / 2) T`. -/
theorem aci_regret_bound {α η sInit D : ℝ} {S : ℕ → ℝ} {T : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hη : 0 < η)
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hsInit : sInit ∈ Set.Icc 0 D) :
    regret α S (aciPred α η sInit S) T ≤ D ^ 2 / (2 * η) + (η / 2) * (T : ℝ) := by
  rw [regret_def]
  refine ciSup_le fun sStar ↦ ?_
  let u := min (max sStar 0) D
  have hu : u ∈ Set.Icc (0 : ℝ) D := ⟨le_min (le_max_right sStar 0) hD, min_le_right _ _⟩
  have htop : 1 + T - 1 = T := by omega
  have hclamp : intervalRegret α S (aciPred α η sInit S) 1 T sStar ≤
      intervalRegret α S (aciPred α η sInit S) 1 T u := by
    rw [intervalRegret_def, intervalRegret_def, htop]
    exact Finset.sum_le_sum fun t ht ↦ by linarith [pinballLoss_clamp_le hα0 hα1 (hS t ht) sStar]
  refine hclamp.trans ?_
  rw [intervalRegret_def, htop]
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      pinballLoss α (S t) (aciPred α η sInit S t) - pinballLoss α (S t) u ≤
        ((aciPred α η sInit S t - u) ^ 2 - (aciPred α η sInit S (t + 1) - u) ^ 2) / (2 * η) +
          η / 2 := by
    intro t ht
    set s := aciPred α η sInit S t
    set g := pinballGrad α (S t) s
    have hconv := pinballLoss_sub_le_pinballGrad_mul α (S t) s u
    have hsq : aciPred α η sInit S (t + 1) - u = (s - u) - η * g := by
      rw [aciPred_succ (Finset.mem_Icc.mp ht).1]
      ring
    have hgbnd := abs_le.mp (abs_pinballGrad_le_one hα0 hα1 (S t) s)
    have hg1 : g ^ 2 ≤ 1 := by nlinarith
    have hid : g * (s - u) =
        ((s - u) ^ 2 - (aciPred α η sInit S (t + 1) - u) ^ 2) / (2 * η) + (η / 2) * g ^ 2 := by
      rw [hsq]
      field_simp [hη.ne']
      ring
    nlinarith
  have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 T).card = T)
  have hinitSq : (sInit - u) ^ 2 ≤ D ^ 2 := by
    have habs : |sInit - u| ≤ D :=
      abs_sub_le_iff.mpr ⟨by linarith [hsInit.2, hu.1], by linarith [hu.2, hsInit.1]⟩
    nlinarith [sq_abs (sInit - u), abs_nonneg (sInit - u)]
  calc ∑ t ∈ Finset.Icc 1 T,
        (pinballLoss α (S t) (aciPred α η sInit S t) - pinballLoss α (S t) u)
      ≤ ∑ t ∈ Finset.Icc 1 T,
          (((aciPred α η sInit S t - u) ^ 2 - (aciPred α η sInit S (t + 1) - u) ^ 2) / (2 * η) +
            η / 2) := Finset.sum_le_sum hstep
    _ = ((sInit - u) ^ 2 - (aciPred α η sInit S (T + 1) - u) ^ 2) / (2 * η) +
          (η / 2) * (T : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, hcard,
            aciPred_sq_telescope]
          ring
    _ ≤ D ^ 2 / (2 * η) + (η / 2) * (T : ℝ) := by
          have hdiv : ((sInit - u) ^ 2 - (aciPred α η sInit S (T + 1) - u) ^ 2) / (2 * η) ≤
              D ^ 2 / (2 * η) :=
            div_le_div_of_nonneg_right (by linarith [sq_nonneg (aciPred α η sInit S (T + 1) - u)])
              (by positivity)
          linarith

/-! ### 3. Worst-Case Local Coverage Error `LCE_k` (`eq:sa_err`) -/

/-- Worst-case local coverage error `LCE_k = max_{[τ, τ + k - 1] ⊆ [1, T]} |α - (1 / k)
∑_{t = τ}^{τ + k - 1} err_t|` (`eq:sa_err`, `experiment.tex:54`), returning `0` when no length-`k`
sub-interval `[τ, τ + k - 1] ⊆ [1, T]` exists (`k = 0` or `k > T`). -/
noncomputable def localCoverageError (α : ℝ) (S sHat : ℕ → ℝ) (T k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ T then
    (Finset.Icc 1 (T + 1 - k)).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      fun τ ↦ |α - (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1), miscoverage (S t) (sHat t)|
  else 0

/-- Unfolding equation for `localCoverageError` (`eq:sa_err`). -/
theorem localCoverageError_def (α : ℝ) (S sHat : ℕ → ℝ) (T k : ℕ) :
    localCoverageError α S sHat T k =
      if hk : 1 ≤ k ∧ k ≤ T then
        (Finset.Icc 1 (T + 1 - k)).sup'
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          fun τ ↦
            |α - (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1), miscoverage (S t) (sHat t)|
      else 0 := by
  rw [localCoverageError]

/-- Nonnegativity of `localCoverageError` (`eq:sa_err`). -/
theorem localCoverageError_nonneg (α : ℝ) (S sHat : ℕ → ℝ) (T k : ℕ) :
    0 ≤ localCoverageError α S sHat T k := by
  rw [localCoverageError_def]
  split_ifs with hk
  · exact (abs_nonneg _).trans (Finset.le_sup'
      (fun τ ↦ |α - (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1), miscoverage (S t) (sHat t)|)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  · exact le_rfl

/-- Every valid length-`k` sub-window `[τ, τ + k - 1] ⊆ [1, T]` has empirical coverage deviation
bounded by `localCoverageError α S sHat T k` (`eq:sa_err`, `experiment.tex:54`). -/
theorem le_localCoverageError (α : ℝ) (S sHat : ℕ → ℝ) {T k τ : ℕ}
    (hk : 1 ≤ k) (hτ : 1 ≤ τ) (hτk : τ + k - 1 ≤ T) :
    |α - (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1), miscoverage (S t) (sHat t)| ≤
      localCoverageError α S sHat T k := by
  rw [localCoverageError_def]
  split_ifs with hkT
  · exact Finset.le_sup'
      (fun j ↦ |α - (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc j (j + k - 1), miscoverage (S t) (sHat t)|)
      (Finset.mem_Icc.mpr ⟨hτ, by omega⟩)
  · exact absurd ⟨hk, by omega⟩ hkT

/-- At window length `k = T` (`T ≥ 1`), worst-case local coverage error `LCE_T` reduces to global
empirical coverage error `Err(T)` (`eq:sa_err`, `eq:aci_coverage`). -/
theorem localCoverageError_self_eq_empiricalCoverageError (α : ℝ) (S sHat : ℕ → ℝ)
    {T : ℕ} (hT : 1 ≤ T) :
    localCoverageError α S sHat T T = empiricalCoverageError α S sHat T := by
  rw [localCoverageError_def, empiricalCoverageError_def]
  split_ifs with hk
  · have htop : 1 + T - 1 = T := by omega
    have hsup : (Finset.Icc 1 (T + 1 - T)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun τ ↦
          |α - (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + T - 1), miscoverage (S t) (sHat t)|) =
        |α - (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 (1 + T - 1), miscoverage (S t) (sHat t)| := by
      refine le_antisymm (Finset.sup'_le _ _ fun τ hτ ↦ ?_)
        (Finset.le_sup'
          (fun τ ↦
            |α - (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + T - 1), miscoverage (S t) (sHat t)|)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      rw [show τ = 1 by rw [Finset.mem_Icc] at hτ; omega]
    rw [hsup, htop, one_div_mul_eq_div, abs_sub_comm]
  · exact absurd ⟨hT, le_rfl⟩ hk

/-! ### 4. Active Expert Cardinality Bound and Off-by-One Counterexample (`eq:lifetime`) -/

private theorem dyadicScale_eq_pow {i : ℕ} (hi : i ≠ 0) :
    dyadicScale i = 2 ^ i.factorization 2 := by
  change (if i = 0 then 0 else 2 ^ i.factorization 2) = 2 ^ i.factorization 2
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

private theorem lifetime_eq_mul (g i : ℕ) : lifetime g i = g * dyadicScale i :=
  rfl

private theorem card_activeExperts_fiber_le (g t n : ℕ) :
    ((activeExperts g t).filter fun i ↦ i.factorization 2 = n).card ≤ g := by
  let F := (activeExperts g t).filter fun i ↦ i.factorization 2 = n
  let B := Finset.Ico (t / 2 ^ n + 1 - g) (t / 2 ^ n + 1)
  have hmap : ∀ i ∈ F, i / 2 ^ n ∈ B := by
    intro i hi
    rw [Finset.mem_filter, mem_activeExperts_iff] at hi
    obtain ⟨⟨hi1, hit, hlt⟩, hfact⟩ := hi
    have hi0 : i ≠ 0 := by omega
    have hds : dyadicScale i = 2 ^ n := by rw [dyadicScale_eq_pow hi0, hfact]
    have hdvd : 2 ^ n ∣ i := hds ▸ dyadicScale_dvd i
    have hmul : (i / 2 ^ n) * 2 ^ n = i := Nat.div_mul_cancel hdvd
    have hlife : lifetime g i = g * 2 ^ n := by rw [lifetime_eq_mul, hds]
    have hup : i / 2 ^ n < t / 2 ^ n + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hit)
    have hlow : t / 2 ^ n + 1 - g ≤ i / 2 ^ n := by
      have htlt : t / 2 ^ n < i / 2 ^ n + g := by
        by_contra hnot
        push Not at hnot
        have hprod : (i / 2 ^ n + g) * 2 ^ n ≤ t :=
          (Nat.mul_le_mul_right _ hnot).trans (Nat.div_mul_le_self t (2 ^ n))
        rw [add_mul, hmul, ← hlife] at hprod
        omega
      generalize i / 2 ^ n = q, t / 2 ^ n = Q at htlt ⊢
      omega
    exact Finset.mem_Ico.mpr ⟨hlow, hup⟩
  have hinj : Set.InjOn (fun i ↦ i / 2 ^ n) F := by
    intro i hi j hj hij
    dsimp only at hij
    rw [Finset.coe_filter] at hi hj
    have hi0 : i ≠ 0 := by have := (mem_activeExperts_iff.mp hi.1).1; omega
    have hj0 : j ≠ 0 := by have := (mem_activeExperts_iff.mp hj.1).1; omega
    have hdvdi : 2 ^ n ∣ i := by
      have hd := dyadicScale_dvd i
      rwa [dyadicScale_eq_pow hi0, hi.2] at hd
    have hdvdj : 2 ^ n ∣ j := by
      have hd := dyadicScale_dvd j
      rwa [dyadicScale_eq_pow hj0, hj.2] at hd
    calc i = (i / 2 ^ n) * 2 ^ n := (Nat.div_mul_cancel hdvdi).symm
      _ = (j / 2 ^ n) * 2 ^ n := by rw [hij]
      _ = j := Nat.div_mul_cancel hdvdj
  calc F.card ≤ B.card := Finset.card_le_card_of_injOn (fun i ↦ i / 2 ^ n) hmap hinj
    _ = (t / 2 ^ n + 1) - (t / 2 ^ n + 1 - g) := Nat.card_Ico _ _
    _ ≤ g := by omega

/-- Sharp upper bound on the number of active experts at round `t` (`algorithm.tex:27`,
`eq:lifetime`): `(activeExperts g t).card ≤ g * (Nat.log 2 t + 1)` (correcting the `+ 1` off-by-one
in the prose remark `g ⌊log₂ t⌋` of `algorithm.tex:27`). -/
theorem card_activeExperts_le (g t : ℕ) :
    (activeExperts g t).card ≤ g * (Nat.log 2 t + 1) := by
  have hdecomp : activeExperts g t =
      (Finset.range (Nat.log 2 t + 1)).biUnion
        fun n ↦ (activeExperts g t).filter fun i ↦ i.factorization 2 = n := by
    ext i
    rw [Finset.mem_biUnion]
    refine ⟨fun hi ↦ ?_, fun ⟨_, _, hi⟩ ↦ (Finset.mem_filter.mp hi).1⟩
    obtain ⟨hi1, hit, _⟩ := mem_activeExperts_iff.mp hi
    have hpow : 2 ^ (i.factorization 2) ≤ t := by
      have hd : dyadicScale i ≤ t := (dyadicScale_le (by omega)).trans hit
      rwa [dyadicScale_eq_pow (by omega)] at hd
    have hlog : i.factorization 2 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide) hpow
    exact ⟨i.factorization 2, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  calc (activeExperts g t).card
      = ((Finset.range (Nat.log 2 t + 1)).biUnion
          fun n ↦ (activeExperts g t).filter fun i ↦ i.factorization 2 = n).card := by
          rw [← hdecomp]
    _ ≤ ∑ n ∈ Finset.range (Nat.log 2 t + 1),
          ((activeExperts g t).filter fun i ↦ i.factorization 2 = n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ Finset.range (Nat.log 2 t + 1), g :=
          Finset.sum_le_sum fun n _ ↦ card_activeExperts_fiber_le g t n
    _ = g * (Nat.log 2 t + 1) := by simp [Nat.mul_comm]

/-- Cumulative active-expert work across rounds `1 ≤ t ≤ T` (`algorithm.tex:27`, `eq:lifetime`),
establishing `O(g T log T)` total runtime for SAOCP (`alg:cbce`). -/
theorem sum_card_activeExperts_le (g T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (activeExperts g t).card ≤ g * T * (Nat.log 2 T + 1) := by
  calc ∑ t ∈ Finset.Icc 1 T, (activeExperts g t).card
      ≤ ∑ _t ∈ Finset.Icc 1 T, g * (Nat.log 2 T + 1) :=
        Finset.sum_le_sum fun t ht ↦
          (card_activeExperts_le g t).trans
            (Nat.mul_le_mul_left g
              (Nat.add_le_add_right (Nat.log_mono_right (Finset.mem_Icc.mp ht).2) 1))
    _ = (Finset.Icc 1 T).card * (g * (Nat.log 2 T + 1)) := by simp
    _ ≤ T * (g * (Nat.log 2 T + 1)) :=
        Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
    _ = g * T * (Nat.log 2 T + 1) := by ring

/-- Concrete counterexample showing that `(activeExperts g t).card` strictly exceeds `g * ⌊log₂ t⌋`
at `(g, t) = (1, 1)` (`1 > 0`) and `(g, t) = (1, 3)` (`2 > 1`), confirming that the `+ 1` term in
`card_activeExperts_le` (`g * (⌊log₂ t⌋ + 1)`) is sharp (`algorithm.tex:27`, `eq:lifetime`). -/
theorem errata_card_activeExperts_gt_mul_log :
    (activeExperts 1 1).card = 1 ∧
      1 * Nat.log 2 1 < (activeExperts 1 1).card ∧
      (activeExperts 1 3).card = 2 ∧
      1 * Nat.log 2 3 < (activeExperts 1 3).card := by
  have hd1 : dyadicScale 1 = 1 := by simpa using dyadicScale_odd_mul (k := 1) (n := 0) odd_one
  have hd2 : dyadicScale 2 = 2 := by simpa using dyadicScale_odd_mul (k := 1) (n := 1) odd_one
  have hd3 : dyadicScale 3 = 1 := by simpa using dyadicScale_odd_mul (k := 3) (n := 0) (by decide)
  have ha1 : activeExperts 1 1 = {1} := by
    ext i
    rw [mem_activeExperts_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hi1, hit, _⟩ ↦ by omega, ?_⟩
    rintro rfl
    rw [lifetime_eq_mul, hd1]
    decide
  have ha3 : activeExperts 1 3 = {2, 3} := by
    ext i
    rw [mem_activeExperts_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hi1, hit, hlt⟩ ↦ ?_, ?_⟩
    · interval_cases i
      · rw [lifetime_eq_mul, hd1] at hlt; omega
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · rw [lifetime_eq_mul, hd2]; decide
      · rw [lifetime_eq_mul, hd3]; decide
  have hlog1 : Nat.log 2 1 = 0 := by decide
  have hlog3 : Nat.log 2 3 = 1 := by decide
  rw [ha1, ha3, hlog1, hlog3]
  decide

end

end Papers.arxiv_2302_07869
