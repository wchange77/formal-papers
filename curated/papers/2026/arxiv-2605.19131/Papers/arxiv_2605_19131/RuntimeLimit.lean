module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19131.DominatingLimit

import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Runtime Asymptotic Distribution and Stochastic Boundedness

This module proves **Theorem 1.3** and **Corollary 1.4** from Section 1.1 of Julian Becker and
Konstantinos Panagiotou,
*Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`), together with
unconditional non-degenerate joint-hypothesis witnesses for `3`-majority (`m = 2`) and
`5`-majority (`m = 3`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19131.IsMajorityTypeWith.surjective_auxH`: surjectivity of `auxH`.
* `Papers.arxiv_2605_19131.runtimeApprox_eq_log_add_auxH`: algebraic identity equating
  `Z_n + log_m ln n + auxG(Z_n)` and `log_m ln n + auxH(log_γ (√n / |Z|))` for `Z ≠ 0`.
* `tendsto_sSup_runtime_tail_sub_auxG`: **Theorem 1.3** for all majority-type update functions
  (`m ≥ 2`).
* `stochasticallyBounded_consensusTime_sub`: **Corollary 1.4**, `R_n(X_0) = (1/2) log_γ n +
  log_m ln n + O_P(1)`.
* `Papers.arxiv_2605_19131.runtimeLimit_kMajUpdate_three_witness` and
  `runtimeLimit_kMajUpdate_five_witness`: unconditional joint-hypothesis witnesses for
  `3`-majority (`m = 2`) and `5`-majority (`m = 3`).

## Source correspondence

* Section 1.1 (`\label{thm: main result}`, `main.tex:272–303`).
* Section 2.1 & 2.3 (`main.tex:555–657`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

/-! ### Surjectivity of `auxH` and Algebraic Identity for `runtimeApprox` -/

private lemma int_le_ceil_iff {s : ℤ} {x : ℝ} : s ≤ ⌈x⌉ ↔ (s : ℝ) - 1 < x := by
  rw [← not_lt, Int.lt_iff_add_one_le,
    show ⌈x⌉ + 1 ≤ s ↔ ⌈x⌉ ≤ s - 1 by omega, Int.ceil_le, Int.cast_sub, Int.cast_one, not_le]

/-- Surjectivity of `auxH f m γ : ℝ → ℝ` for any majority-type update function. -/
theorem IsMajorityTypeWith.surjective_auxH {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) : Surjective (auxH f m γ) := fun y ↦ by
  let k₁ : ℤ := ⌊y - auxH f m γ 0⌋ - 1
  let k₂ : ℤ := ⌈y - auxH f m γ 0⌉ + 1
  have hk₁ : auxH f m γ (k₁ : ℝ) ≤ y := by
    have h0 := hf.auxH_add_int 0 k₁
    rw [zero_add] at h0; rw [h0]
    dsimp only [k₁]; push_cast
    linarith [Int.floor_le (y - auxH f m γ 0)]
  have hk₂ : y ≤ auxH f m γ (k₂ : ℝ) := by
    have h0 := hf.auxH_add_int 0 k₂
    rw [zero_add] at h0; rw [h0]
    dsimp only [k₂]; push_cast
    linarith [Int.le_ceil (y - auxH f m γ 0)]
  have hle : (k₁ : ℝ) ≤ (k₂ : ℝ) :=
    le_of_not_gt fun hgt ↦ not_lt_of_ge (hk₁.trans hk₂) (hf.strictMono_auxH hgt)
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc hle hf.continuous_auxH.continuousOn ⟨hk₁, hk₂⟩
  exact ⟨u, hu⟩

/-- Algebraic equivalence between `(1/2) log_γ (n / z^2) + log_m ln n + auxG(...)` and
`log_m ln n + auxH(log_γ (√n / |z|))` for `1 ≤ n` and `z ≠ 0`. -/
theorem runtimeApprox_eq_log_add_auxH (f : ℝ → ℝ) (m : ℕ) (γ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ≠ 0) :
    let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
    z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n =
      Real.logb (m : ℝ) (Real.log (n : ℝ)) +
        auxH f m γ (Real.logb γ (√(n : ℝ) / |z|)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_pos : 0 < √(n : ℝ) / |z| := div_pos (Real.sqrt_pos.mpr hnpos) (abs_pos.mpr hz)
  have hsq : (n : ℝ) / z ^ 2 = (√(n : ℝ) / |z|) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
      Real.sq_sqrt hnpos.le, sq_abs]
  have hzn : (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2) = Real.logb γ (√(n : ℝ) / |z|) := by
    rw [hsq, Real.logb, Real.logb, Real.log_rpow hq_pos]
    ring
  dsimp only
  rw [hzn, add_comm _ (Real.logb (m : ℝ) (Real.log (n : ℝ))), add_assoc,
    add_comm _ (auxG f m γ _), ← auxH_def]

/-! ### Uniform Anti-Concentration of `log_m ln n + auxH(log_γ (√n / |Z|))` -/

private lemma exists_uniform_runtime_band_small {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ {n : ℕ}, 1 ≤ n → ∀ s : ℤ,
      (gaussianReal d (asympVar γ)).real {z : ℝ |
        z ≠ 0 ∧
        let w := Real.logb (m : ℝ) (Real.log (n : ℝ)) +
          auxH f m γ (Real.logb γ (√(n : ℝ) / |z|))
        (s : ℝ) - δ ≤ w ∧ w ≤ (s : ℝ) + δ} ≤ ε := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  set ν := gaussianReal d (asympVar γ)
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ1
  let K_pdf : ℝ := (√(2 * Real.pi * (asympVar γ : ℝ)))⁻¹
  have hK_pos : 0 < K_pdf := by
    dsimp only [K_pdf]
    have hv_pos : (0 : ℝ) < (asympVar γ : ℝ) :=
      lt_of_le_of_ne (NNReal.coe_nonneg _) (by exact_mod_cast hv.symm)
    positivity
  -- Tail cutoff `R > 1` and origin cutoff `r₀ ∈ (0, 1)`:
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_measure_norm_gt_of_isTightMeasureSet
      (isTightMeasureSet_singleton (μ := ν))).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))))
  let R : ℝ := max R₀ 2
  have hR_gt1 : 1 < R := lt_of_lt_of_le one_lt_two (le_max_right R₀ 2)
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  have htail_R : ν.real {z : ℝ | R < |z|} ≤ ε / 4 := by
    have hlt := hR₀ R (le_max_left R₀ 2)
    rw [iSup_singleton] at hlt
    have hle : ν {z : ℝ | R < |z|} ≤ ENNReal.ofReal (ε / 4) := by
      simpa [Real.norm_eq_abs] using hlt.le
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let r₀ : ℝ := min (1 / 2) ((ε / 4) / (2 * K_pdf))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_lt1 : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have horig_r₀ : ν.real {z : ℝ | |z| < r₀} ≤ ε / 4 := by
    calc ν.real {z : ℝ | |z| < r₀}
        ≤ ν.real (Icc (-r₀) r₀) :=
          measureReal_mono fun z hz ↦ (abs_lt.mp hz).imp le_of_lt le_of_lt
      _ ≤ K_pdf * (r₀ - -r₀) := measureReal_Icc_gaussianReal_le d hv (by linarith)
      _ = 2 * K_pdf * r₀ := by ring
      _ ≤ 2 * K_pdf * ((ε / 4) / (2 * K_pdf)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
  -- Pick `η > 0` so `2 * K_pdf * R * (γ ^ η - γ ^ (-η)) ≤ ε / 2`:
  have hcont_η : Continuous (fun t : ℝ ↦ 2 * K_pdf * R * (γ ^ t - γ ^ (-t))) := by
    have heq : (fun t : ℝ ↦ 2 * K_pdf * R * (γ ^ t - γ ^ (-t))) =
        fun t ↦ 2 * K_pdf * R *
          (Real.exp (Real.log γ * t) - Real.exp (Real.log γ * (-t))) := by
      ext t; rw [Real.rpow_def_of_pos hγ_pos, Real.rpow_def_of_pos hγ_pos]
    rw [heq]
    fun_prop
  obtain ⟨r_η, hr_η_pos, hr_η⟩ := Metric.continuousAt_iff.mp hcont_η.continuousAt
    (ε / 2) (half_pos hε)
  let η : ℝ := r_η / 2
  have hη_pos : 0 < η := half_pos hr_η_pos
  have hη_small : 2 * K_pdf * R * (γ ^ η - γ ^ (-η)) ≤ ε / 2 := by
    have hd : dist η 0 < r_η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact half_lt_self hr_η_pos
    have hlt := hr_η hd
    rw [Real.rpow_zero, neg_zero, Real.rpow_zero, sub_self, mul_zero, Real.dist_eq, sub_zero]
      at hlt
    exact (le_abs_self _).trans hlt.le
  -- Compactness lower bound for `|auxH y₁ - auxH y₂|` on `I_y`:
  let I_y : Set ℝ := Icc (-Real.logb γ R) (1 - Real.logb γ r₀)
  let K_pair : Set (ℝ × ℝ) := (I_y ×ˢ I_y) ∩ {p : ℝ × ℝ | η ≤ |p.1 - p.2|}
  have hK_compact : IsCompact K_pair :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  have hexists_δ : ∃ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ y₁ ∈ I_y, ∀ y₂ ∈ I_y,
      |auxH f m γ y₁ - auxH f m γ y₂| ≤ 2 * δ → |y₁ - y₂| ≤ η := by
    rcases K_pair.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1 / 8, ⟨by norm_num, by norm_num⟩, fun y₁ hy₁ y₂ hy₂ _ ↦ ?_⟩
      by_contra! hgt
      have hmem : (y₁, y₂) ∈ K_pair := ⟨⟨hy₁, hy₂⟩, hgt.le⟩
      rw [hemp] at hmem
      exact hmem
    · have hcont_diff : ContinuousOn (fun p : ℝ × ℝ ↦
          |auxH f m γ p.1 - auxH f m γ p.2|) K_pair :=
        ((hf.continuous_auxH.comp continuous_fst).sub
          (hf.continuous_auxH.comp continuous_snd)).abs.continuousOn
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_compact.exists_isMinOn hne hcont_diff
      set m₀ : ℝ := |auxH f m γ p₀.1 - auxH f m γ p₀.2|
      have hm₀_pos : 0 < m₀ := by
        have hne_p : p₀.1 ≠ p₀.2 := fun heq ↦ by
          have hge : η ≤ |p₀.1 - p₀.2| := hp₀_mem.2
          rw [heq, sub_self, abs_zero] at hge
          linarith
        exact abs_pos.mpr (sub_ne_zero.mpr (hf.injective_auxH.ne hne_p))
      let δ : ℝ := min (1 / 8) (m₀ / 3)
      refine ⟨δ, ⟨lt_min (by norm_num) (by positivity),
          (min_le_left _ _).trans_lt (by norm_num)⟩,
        fun y₁ hy₁ y₂ hy₂ hle ↦ ?_⟩
      by_contra! hgt
      have hmin_le : m₀ ≤ |auxH f m γ y₁ - auxH f m γ y₂| :=
        isMinOn_iff.mp hp₀_min (y₁, y₂) ⟨⟨hy₁, hy₂⟩, hgt.le⟩
      have hδ_le : δ ≤ m₀ / 3 := min_le_right _ _
      linarith
  obtain ⟨δ, hδ_mem, hδ_sep⟩ := hexists_δ
  refine ⟨δ, hδ_mem, fun {n} hn s ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  let W_n : ℝ → ℝ := fun z ↦
    Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxH f m γ (Real.logb γ (√(n : ℝ) / |z|))
  let S_in : Set ℝ := {z : ℝ |
    r₀ ≤ |z| ∧ |z| ≤ R ∧ (s : ℝ) - δ ≤ W_n z ∧ W_n z ≤ (s : ℝ) + δ}
  have hSin_le : ν.real S_in ≤ ε / 2 := by
    rcases S_in.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
    · rw [hemp, measureReal_empty]; positivity
    · set u_n : ℝ := Real.logb γ √(n : ℝ)
      set φ_n : ℝ := Int.fract u_n
      set k_n : ℤ := ⌊u_n⌋
      have hφ_Icc : φ_n ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u_n, (Int.fract_lt_one u_n).le⟩
      have hW_split : ∀ {z : ℝ}, r₀ ≤ |z| → |z| ≤ R →
          W_n z = Real.logb (m : ℝ) (Real.log (n : ℝ)) + (k_n : ℝ) +
            auxH f m γ (φ_n - Real.logb γ |z|) ∧
          φ_n - Real.logb γ |z| ∈ I_y := fun {z} hlo hhi ↦ by
        have hz_pos : 0 < |z| := hr₀_pos.trans_le hlo
        have hlog_div : Real.logb γ (√(n : ℝ) / |z|) =
            (φ_n - Real.logb γ |z|) + (k_n : ℝ) := by
          rw [Real.logb_div hsq_pos.ne' hz_pos.ne']
          change u_n - Real.logb γ |z| = _
          dsimp only [φ_n, k_n, Int.fract]; ring
        have hlog_lo : Real.logb γ r₀ ≤ Real.logb γ |z| := Real.logb_le_logb_of_le hγ1 hr₀_pos hlo
        have hlog_hi : Real.logb γ |z| ≤ Real.logb γ R := Real.logb_le_logb_of_le hγ1 hz_pos hhi
        refine ⟨?_, ⟨by linarith [hφ_Icc.1], by linarith [hφ_Icc.2]⟩⟩
        dsimp only [W_n]
        rw [hlog_div, hf.auxH_add_int]
        ring
      obtain ⟨hW₀, hy₀_mem⟩ := hW_split hz₀.1 hz₀.2.1
      set a_lo : ℝ := |z₀| * γ ^ (-η)
      set b_hi : ℝ := |z₀| * γ ^ η
      have hz₀_pos : 0 < |z₀| := hr₀_pos.trans_le hz₀.1
      have ha_le_b : a_lo ≤ b_hi :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith))
          hz₀_pos.le
      have hsub_two : S_in ⊆ Icc a_lo b_hi ∪ Icc (-b_hi) (-a_lo) := fun z hz ↦ by
        obtain ⟨hWz, hyz_mem⟩ := hW_split hz.1 hz.2.1
        have hdiff_W : |W_n z - W_n z₀| ≤ 2 * δ :=
          abs_le.mpr ⟨by linarith [hz.2.2.1, hz₀.2.2.2], by linarith [hz.2.2.2, hz₀.2.2.1]⟩
        have hdiff_H : |auxH f m γ (φ_n - Real.logb γ |z|) -
            auxH f m γ (φ_n - Real.logb γ |z₀|)| ≤ 2 * δ := by
          have heq : W_n z - W_n z₀ = auxH f m γ (φ_n - Real.logb γ |z|) -
              auxH f m γ (φ_n - Real.logb γ |z₀|) := by rw [hWz, hW₀]; ring
          rwa [← heq]
        have hlog_close : |Real.logb γ |z| - Real.logb γ (|z₀|)| ≤ η := by
          have h1 := hδ_sep _ hyz_mem _ hy₀_mem hdiff_H
          rwa [show (φ_n - Real.logb γ |z|) - (φ_n - Real.logb γ |z₀|) =
            -(Real.logb γ |z| - Real.logb γ |z₀|) by ring, abs_neg] at h1
        have hz_pos : 0 < |z| := hr₀_pos.trans_le hz.1
        have habs_lo : a_lo ≤ |z| := by
          calc a_lo = γ ^ (Real.logb γ |z₀|) * γ ^ (-η) := by
                rw [Real.rpow_logb hγ_pos hγ1.ne' hz₀_pos]
            _ = γ ^ (Real.logb γ |z₀| + -η) := (Real.rpow_add hγ_pos _ _).symm
            _ ≤ γ ^ (Real.logb γ |z|) := Real.rpow_le_rpow_of_exponent_le hγ1.le
                (by linarith [(abs_le.mp hlog_close).1])
            _ = |z| := Real.rpow_logb hγ_pos hγ1.ne' hz_pos
        have habs_hi : |z| ≤ b_hi := by
          calc |z| = γ ^ (Real.logb γ |z|) := (Real.rpow_logb hγ_pos hγ1.ne' hz_pos).symm
            _ ≤ γ ^ (Real.logb γ |z₀| + η) := Real.rpow_le_rpow_of_exponent_le hγ1.le
                (by linarith [(abs_le.mp hlog_close).2])
            _ = γ ^ (Real.logb γ |z₀|) * γ ^ η := Real.rpow_add hγ_pos _ _
            _ = b_hi := by rw [Real.rpow_logb hγ_pos hγ1.ne' hz₀_pos]
        rcases le_total 0 z with h0 | h0
        · rw [abs_of_nonneg h0] at habs_lo habs_hi
          exact Or.inl ⟨habs_lo, habs_hi⟩
        · rw [abs_of_nonpos h0] at habs_lo habs_hi
          exact Or.inr ⟨by linarith, by linarith⟩
      calc ν.real S_in
          ≤ ν.real (Icc a_lo b_hi ∪ Icc (-b_hi) (-a_lo)) := measureReal_mono hsub_two
        _ ≤ ν.real (Icc a_lo b_hi) + ν.real (Icc (-b_hi) (-a_lo)) := measureReal_union_le _ _
        _ ≤ K_pdf * (b_hi - a_lo) + K_pdf * (-a_lo - -b_hi) :=
            add_le_add (measureReal_Icc_gaussianReal_le d hv ha_le_b)
              (measureReal_Icc_gaussianReal_le d hv (by linarith))
        _ = 2 * K_pdf * |z₀| * (γ ^ η - γ ^ (-η)) := by dsimp only [a_lo, b_hi]; ring
        _ ≤ 2 * K_pdf * R * (γ ^ η - γ ^ (-η)) := by
            have hdiff_nn : 0 ≤ γ ^ η - γ ^ (-η) :=
              sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hz₀.2.1 (by positivity)) hdiff_nn
        _ ≤ ε / 2 := hη_small
  calc ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) - δ ≤ W_n z ∧ W_n z ≤ (s : ℝ) + δ}
      ≤ ν.real ((S_in ∪ {z : ℝ | |z| < r₀}) ∪ {z : ℝ | R < |z|}) :=
        measureReal_mono fun z ⟨_, h1, h2⟩ ↦ by
          rcases lt_or_ge |z| r₀ with hlt | hge
          · exact Or.inl (Or.inr hlt)
          · rcases le_or_gt |z| R with hle | hgt
            · exact Or.inl (Or.inl ⟨hge, hle, h1, h2⟩)
            · exact Or.inr hgt
    _ ≤ ν.real S_in + ν.real {z : ℝ | |z| < r₀} + ν.real {z : ℝ | R < |z|} :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ ε := by linarith

/-! ### Proof of Theorem 1.3 -/

private lemma eventually_mem_Icc_of_isInitialConfig' {d : ℝ} {x₀ : ℕ → ℝ}
    (hx₀ : IsInitialConfig d x₀) :
    ∀ᶠ n : ℕ in atTop, x₀ n ∈ Icc (0 : ℝ) (n : ℝ) :=
  hx₀.eventually_one_le_and_mem_Icc.mono fun _ h ↦ h.2

/-- **Theorem 1.3 (`\label{thm: main result}`, `main.tex:272–288`)** (uniform runtime tail law
across all `m ≥ 2`): for `d ∈ ℝ`, majority-type `f` with parameters `(m, β, γ)`, and
`X_0 = n / 2 + d √n + o(√n)`,
`sup_{s ∈ ℤ} |P(R_n(X_0) ≥ s) - P(Z_n + log_m ln n + auxG(Z_n) ≥ s)| → 0` as `n → ∞`, where
`Z ~ N(d, 1 / (4(γ^2 - 1)))` and `Z_n = (1/2) log_γ (n / Z^2)`. -/
theorem tendsto_sSup_runtime_tail_sub_auxG {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun s : ℤ ↦
      |(P n).real {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
        (gaussianReal d (asympVar γ)).real {z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n}|))
      atTop (𝓝 0) := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  set ν := gaussianReal d (asympVar γ)
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ1
  let _ := nullSingletonClass_gaussianReal (μ := d) hv
  let _ := nullSingletonClass_map_abs_gaussianReal d hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε₀ : ℝ := ε / 12
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨δ, hδ_mem, hband_unif⟩ := exists_uniform_runtime_band_small hf d hε₀
  obtain ⟨c, hc_pos, q_end, hq_end, a₀, ha₀⟩ :=
    exists_consensusLaw_dominatingOpinion_and_runtime_sandwich hf hδ_mem.1
  obtain ⟨b₀, hb₀⟩ := ha₀ a₀ le_rfl
  obtain ⟨C₀, hC₀_ge1, hsand_C⟩ := hb₀ b₀ le_rfl
  -- Choose `k ≥ 1` (`C = γ^k`) so `ν_k` is close to `ν` in `|·|` upper tails and `r_k` is small:
  have hpow_atTop : Tendsto (fun k : ℕ ↦ γ ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hγ1
  have habs_conv : TendstoInDistribution (fun _ (z : ℝ) ↦ |z|) atTop (fun z : ℝ ↦ |z|)
      (fun k : ℕ ↦ gaussianReal (scaledCltMean γ d (γ ^ k)) (scaledCltVar γ (γ ^ k))) ν :=
    (tendsto_scaledCltGaussian_along_pow hγ1 d).continuous_comp continuous_abs
  have hpolya_abs_k := tendsto_sSup_abs_measureReal_ge_sub_of_tendstoInDistribution habs_conv
  have hrk_tend : Tendsto (fun k : ℕ ↦
      (γ ^ k) ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a₀ : ℝ) + (b₀ : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (γ ^ k) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hpow_atTop
    simpa [zero_mul] using (h0.mul_const c).mul_const (γ ^ (-(a₀ : ℝ) + (b₀ : ℝ)))
  have hexp_k : Tendsto (fun k : ℕ ↦ Real.exp (-(γ ^ k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hpow_atTop)
  let v_min : ℝ := 3 / (16 * (γ ^ 2 - 1))
  have hv_min_pos : 0 < v_min := div_pos (by norm_num) (mul_pos (by norm_num) (by nlinarith))
  let K_min : ℝ := 2 * (√(2 * Real.pi * v_min))⁻¹
  have hK_min_pos : 0 < K_min := by dsimp only [K_min]; positivity
  have hk_ev :=
    (eventually_ge_atTop (1 : ℕ)).and <|
      (hpow_atTop.eventually (eventually_ge_atTop (max C₀ (2 * γ)))).and <|
        (hexp_k.eventually (Iio_mem_nhds hε₀)).and <|
          ((Metric.tendsto_nhds.mp hpolya_abs_k) ε₀ hε₀).and <|
            (hrk_tend.eventually (Iio_mem_nhds (div_pos hε₀ hK_min_pos)))
  obtain ⟨k, hk1, hCk_ge, hexp_lt, hpolya_k_lt, hrk_lt⟩ := hk_ev.exists
  set C : ℝ := γ ^ k
  have hC_ge_C₀ : C₀ ≤ C := (le_max_left C₀ (2 * γ)).trans hCk_ge
  have hC_ge_2γ : 2 * γ ≤ C := (le_max_right C₀ (2 * γ)).trans hCk_ge
  have hC_ge_γ : γ ≤ C := by linarith
  have hC_ge1 : 1 ≤ C := hC₀_ge1.trans hC_ge_C₀
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  obtain ⟨N₀, hN₀_ge3, hsand⟩ := hsand_C C hC_ge_C₀
  have hfloor_k : ⌊Real.logb γ C⌋₊ = k := by
    dsimp only [C]
    rw [← Real.rpow_natCast, Real.logb_rpow hγ_pos hγ1.ne', Nat.floor_natCast]
  set r_k : ℝ := C ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a₀ : ℝ) + (b₀ : ℝ))
  have hrk_pos : 0 < r_k := by dsimp only [r_k]; positivity
  set ν_k := gaussianReal (scaledCltMean γ d C) (scaledCltVar γ C)
  have hv_k_ge : v_min ≤ (scaledCltVar γ C : ℝ) := by
    rw [scaledCltVar_def, hfloor_k, NNReal.coe_div, coe_cltVar_of_gt_one hγ1, NNReal.coe_mk]
    have hEq_C2 : γ ^ (2 * k) = C ^ 2 := by dsimp only [C]; ring
    rw [hEq_C2]
    have hC2_ge4 : 4 ≤ C ^ 2 := by nlinarith [hγ1, hC_ge_2γ]
    have hden_pos : 0 < 4 * (γ ^ 2 - 1) * C ^ 2 :=
      mul_pos (mul_pos (by norm_num) (by nlinarith)) (by linarith)
    dsimp only [v_min]
    rw [div_div, le_div_iff₀ hden_pos]
    have hsimp : 3 / (16 * (γ ^ 2 - 1)) * (4 * (γ ^ 2 - 1) * C ^ 2) = (3 / 4) * C ^ 2 := by
      field_simp [(by nlinarith : γ ^ 2 - 1 ≠ 0)]; ring
    linarith
  have hv_k_ne : scaledCltVar γ C ≠ 0 := by
    intro h0; rw [h0, NNReal.coe_zero] at hv_k_ge; linarith
  let _ := nullSingletonClass_gaussianReal (μ := scaledCltMean γ d C) hv_k_ne
  have hνk_rk_le : ν_k.real {z : ℝ | |z| < r_k} ≤ ε₀ := by
    calc ν_k.real {z : ℝ | |z| < r_k}
        ≤ ν_k.real (Icc (-r_k) r_k) :=
          measureReal_mono fun z hz ↦ (abs_lt.mp hz).imp le_of_lt le_of_lt
      _ ≤ (√(2 * Real.pi * (scaledCltVar γ C : ℝ)))⁻¹ * (r_k - -r_k) :=
          measureReal_Icc_gaussianReal_le _ hv_k_ne (by linarith)
      _ ≤ (√(2 * Real.pi * v_min))⁻¹ * (2 * r_k) := by
          rw [sub_neg_eq_add, ← two_mul]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv_k_ge (by positivity))))
            (by positivity)
      _ = K_min * r_k := by dsimp only [K_min]; ring
      _ ≤ K_min * (ε₀ / K_min) :=
          mul_le_mul_of_nonneg_left (mem_Iio.mp hrk_lt).le hK_min_pos.le
      _ = ε₀ := mul_div_cancel₀ _ hK_min_pos.ne'
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_measure_norm_gt_of_isTightMeasureSet
      (isTightMeasureSet_singleton (μ := ν_k))).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε₀)))
  let R_hi : ℝ := max R₀ (r_k + 1)
  have hνk_Rhi_le : ν_k.real {z : ℝ | R_hi + 1 ≤ |z|} ≤ ε₀ := by
    have hlt := hR₀ R_hi (le_max_left R₀ (r_k + 1))
    rw [iSup_singleton] at hlt
    have hle : ν_k {z : ℝ | R_hi < |z|} ≤ ENNReal.ofReal ε₀ := by
      simpa [Real.norm_eq_abs] using hlt.le
    calc ν_k.real {z : ℝ | R_hi + 1 ≤ |z|}
        ≤ ν_k.real {z : ℝ | R_hi < |z|} :=
          measureReal_mono fun z hz ↦ by rw [mem_ofPred_eq] at hz ⊢; linarith
      _ ≤ (ENNReal.ofReal ε₀).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = ε₀ := ENNReal.toReal_ofReal hε₀.le
  -- Uniform `|ν_k(|z| < T) - ν(|z| < T)| ≤ ε₀` across all `T : ℝ`:
  have hνk_lt_close : ∀ T : ℝ, |ν_k.real {z : ℝ | |z| < T} - ν.real {z : ℝ | |z| < T}| ≤ ε₀ := by
    intro T
    have hc1 : ν_k.real {z : ℝ | |z| < T} = 1 - ν_k.real {z : ℝ | T ≤ |z|} := by
      have hset : ({z : ℝ | T ≤ |z|} : Set ℝ)ᶜ = {z | |z| < T} := by ext z; simp
      rw [← hset]
      exact probReal_compl_eq_one_sub (measurableSet_Ici.preimage measurable_norm)
    have hc2 : ν.real {z : ℝ | |z| < T} = 1 - ν.real {z : ℝ | T ≤ |z|} := by
      have hset : ({z : ℝ | T ≤ |z|} : Set ℝ)ᶜ = {z | |z| < T} := by ext z; simp
      rw [← hset]
      exact probReal_compl_eq_one_sub (measurableSet_Ici.preimage measurable_norm)
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |ν_k.real {z | x ≤ |z|} - ν.real {z | x ≤ |z|}|) :=
      ⟨2, by rintro _ ⟨x, rfl⟩; exact (abs_sub _ _).trans (by
        have h1 : ν_k.real {z | x ≤ |z|} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have h2 : ν.real {z | x ≤ |z|} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]; linarith)⟩
    rw [Real.dist_eq, sub_zero] at hpolya_k_lt
    have hpt := (le_csSup hbdd ⟨T, rfl⟩).trans_lt ((le_abs_self _).trans_lt hpolya_k_lt)
    dsimp only at hpt
    rw [hc1, hc2, show (1 - ν_k.real {z | T ≤ |z|}) - (1 - ν.real {z | T ≤ |z|}) =
      -(ν_k.real {z | T ≤ |z|} - ν.real {z | T ≤ |z|}) by ring, abs_neg]
    exact hpt.le
  -- Choose `N` large enough for `(X n, P n)`:
  have hsq_small : ∀ᶠ n : ℕ in atTop,
      max 2 (γ ^ (a₀ + 1)) * ((R_hi + 1) * C * √(n : ℝ)) ≤ (n : ℝ) ∧
        (n : ℝ) / 2 + (R_hi + 1) * C * √(n : ℝ) < (n : ℝ) := by
    let M_c : ℝ := max (max 2 (γ ^ (a₀ + 1)) * ((R_hi + 1) * C)) (3 * (R_hi + 1) * C)
    have hRhi1_pos : 0 < R_hi + 1 := by
      dsimp only [R_hi]; linarith [le_max_right R₀ (r_k + 1), hrk_pos]
    have hMc_pos : 0 < M_c := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have ht0 : Tendsto (fun n : ℕ ↦ M_c * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul M_c
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      ht0.eventually (Iio_mem_nhds one_pos)] with n hn1 hlt
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hmul := mul_lt_mul_of_pos_right hlt hnpos
    have hrw : M_c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) = M_c * √(n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc M_c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)
          = M_c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = M_c * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hnpos]; norm_num
    rw [hrw, one_mul] at hmul
    have h1 : max 2 (γ ^ (a₀ + 1)) * ((R_hi + 1) * C * √(n : ℝ)) ≤ M_c * √(n : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_pos.le
    have h2 : 3 * (R_hi + 1) * C * √(n : ℝ) ≤ M_c * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hsq_pos.le
    have hpos_rhi : 0 < (R_hi + 1) * C * √(n : ℝ) := by
      have : 0 < R_hi + 1 := by linarith [le_max_right R₀ (r_k + 1)]
      positivity
    exact ⟨h1.trans hmul.le, by linarith⟩
  have hclt_maj := tendsto_sSup_majorityCount_sub_gaussian hf hC_ge_γ hx₀ hX
  filter_upwards [eventually_ge_atTop N₀, eventually_mem_Icc_of_isInitialConfig' hx₀, hsq_small,
    (Metric.tendsto_nhds.mp hq_end) ε₀ hε₀,
    (Metric.tendsto_nhds.mp hclt_maj) ε₀ hε₀]
    with n hnN₀ hx₀_Icc ⟨hmul_hi, hsum_lt_n⟩ hq_n hclt_n
  have hn3 : 3 ≤ n := hN₀_ge3.trans hnN₀
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hCsq_pos : 0 < C * √(n : ℝ) := mul_pos hC_pos hsq_pos
  rw [Real.dist_eq, sub_zero] at hq_n hclt_n
  have hq_le : q_end n ≤ ε₀ := (le_abs_self _).trans (mem_Iio.mp hq_n).le
  have hexp_le : Real.exp (-C) ≤ ε₀ := (mem_Iio.mp hexp_lt).le
  -- Pointwise upper-tail closeness of `majorityCount n (X n) k` to `n/2 + |Z_C| C √n`:
  have hmaj_ae : AEMeasurable (majorityCount n (X n) k) (P n) := by
    have hcomp : majorityCount n (X n) k =
        (fun x : ℝ ↦ max x ((n : ℝ) - x)) ∘ X n k := by ext ω; simp [majorityCount_apply]
    rw [hcomp]
    exact (continuous_id.max (continuous_const.sub continuous_id)).measurable.comp_aemeasurable
      ((hX n).aemeasurable_eval k)
  have hmaj_ge_close : ∀ x : ℝ,
      |(P n).real {ω | x ≤ majorityCount n (X n) k ω} -
        ν_k.real {z : ℝ | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)}| ≤ ε₀ := fun x ↦ by
    have hbdd : BddAbove (Set.range fun y : ℝ ↦
        |(P n).real {ω | y ≤ majorityCount n (X n) ⌊Real.logb γ C⌋₊ ω} -
          ν_k.real {z | y ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)}|) :=
      ⟨2, by rintro _ ⟨y, rfl⟩; exact (abs_sub _ _).trans (by
        have h1 : (P n).real {ω | y ≤ majorityCount n (X n) ⌊Real.logb γ C⌋₊ ω} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have h2 : ν_k.real {z | y ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]; linarith)⟩
    have hpt := (le_csSup hbdd ⟨x, rfl⟩).trans_lt ((le_abs_self _).trans_lt hclt_n)
    dsimp only at hpt
    rw [hfloor_k] at hpt
    exact hpt.le
  have hmaj_lt_close : ∀ T_z : ℝ,
      |(P n).real {ω | majorityCount n (X n) k ω < (n : ℝ) / 2 + T_z * C * √(n : ℝ)} -
        ν_k.real {z : ℝ | |z| < T_z}| ≤ ε₀ := fun T_z ↦ by
    set x := (n : ℝ) / 2 + T_z * C * √(n : ℝ)
    have hc1 : (P n).real {ω | majorityCount n (X n) k ω < x} =
        1 - (P n).real {ω | x ≤ majorityCount n (X n) k ω} := by
      have hs : ({ω : Ω n | x ≤ majorityCount n (X n) k ω} : Set (Ω n))ᶜ =
          {ω | majorityCount n (X n) k ω < x} := by ext ω; simp
      rw [← hs]
      exact probReal_compl_eq_one_sub₀ (hmaj_ae.nullMeasurable measurableSet_Ici)
    have hc2 : ν_k.real {z : ℝ | |z| < T_z} =
        1 - ν_k.real {z : ℝ | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)} := by
      have hs : ({z : ℝ | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)} : Set ℝ)ᶜ =
          {z | |z| < T_z} := by
        ext z; simp only [mem_compl_iff, mem_ofPred_eq, not_le, x]
        exact ⟨fun h ↦ lt_of_mul_lt_mul_right (by linarith) hCsq_pos.le,
          fun h ↦ by linarith [mul_lt_mul_of_pos_right h hCsq_pos]⟩
      rw [← hs]
      exact probReal_compl_eq_one_sub (measurableSet_Ici.preimage
        (measurable_const.add ((measurable_norm.mul_const _).mul_const _)))
    rw [hc1, hc2, show (1 - (P n).real {ω | x ≤ majorityCount n (X n) k ω}) -
        (1 - ν_k.real {z | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)}) =
      -((P n).real {ω | x ≤ majorityCount n (X n) k ω} -
        ν_k.real {z | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)}) by ring, abs_neg]
    exact hmaj_ge_close x
  -- Good `m₀`-fiber set `M_good` at round `k`:
  let M_good : Finset ℕ := (Finset.Iic n).filter fun m₀ ↦
    r_k * C * √(n : ℝ) ≤ (m₀ : ℝ) - (n : ℝ) / 2 ∧
      (m₀ : ℝ) - (n : ℝ) / 2 < (R_hi + 1) * C * √(n : ℝ)
  let E_good : Set (Ω n) := ⋃ m₀ ∈ M_good, {ω | majorityCount n (X n) k ω = (m₀ : ℝ)}
  have hm_null (m₀ : ℕ) :
      NullMeasurableSet {ω : Ω n | majorityCount n (X n) k ω = (m₀ : ℝ)} (P n) :=
    hmaj_ae.nullMeasurable (measurableSet_singleton _)
  have hE_good_null : NullMeasurableSet E_good (P n) :=
    M_good.nullMeasurableSet_biUnion fun m₀ _ ↦ hm_null m₀
  have hdisj_maj : Pairwise fun i j : ℕ ↦
      Disjoint ({ω : Ω n | majorityCount n (X n) k ω = (i : ℝ)})
        ({ω | majorityCount n (X n) k ω = (j : ℝ)}) :=
    fun i j hij ↦ Set.disjoint_left.2 fun ω h₁ h₂ ↦ hij (Nat.cast_injective (h₁.symm.trans h₂))
  have hae_E_good_compl : E_goodᶜ =ᵐ[P n]
      {ω | majorityCount n (X n) k ω < (n : ℝ) / 2 + r_k * C * √(n : ℝ)} ∪
        {ω | (n : ℝ) / 2 + (R_hi + 1) * C * √(n : ℝ) ≤ majorityCount n (X n) k ω} := by
    filter_upwards [(hX n).exists_nat_eq_ae hk1] with ω ⟨j, hj_le, hj_eq⟩
    set m_val : ℕ := max j (n - j)
    have hm_le : m_val ≤ n := max_le hj_le (Nat.sub_le n j)
    have hm_eq : majorityCount n (X n) k ω = (m_val : ℝ) := by
      rw [majorityCount_apply, hj_eq, ← Nat.cast_sub hj_le, ← Nat.cast_max]
    simp only [E_good, M_good, mem_compl_iff, mem_iUnion, Finset.mem_filter,
      Finset.mem_Iic, mem_ofPred_eq, mem_union, hm_eq]
    constructor
    · intro hnot
      by_cases h1 : (m_val : ℝ) < (n : ℝ) / 2 + r_k * C * √(n : ℝ)
      · exact Or.inl h1
      · refine Or.inr (le_of_not_gt fun h2 ↦ hnot ⟨m_val, ⟨hm_le, by linarith, by linarith⟩, rfl⟩)
    · rintro (h1 | h2) ⟨m₁, ⟨_, hlo, hhi⟩, heq⟩
      · rw [heq] at h1; linarith
      · rw [heq] at h2; linarith
  have hE_good_compl_le : (P n).real E_goodᶜ ≤ 4 * ε₀ := by
    rw [measureReal_congr hae_E_good_compl]
    have h1 := (abs_le.mp (hmaj_lt_close r_k)).2
    have h2 := (abs_le.mp (hmaj_ge_close ((n : ℝ) / 2 + (R_hi + 1) * C * √(n : ℝ)))).2
    have hs2 : ({z : ℝ | (n : ℝ) / 2 + (R_hi + 1) * C * √(n : ℝ) ≤
        (n : ℝ) / 2 + |z| * C * √(n : ℝ)} : Set ℝ) = {z | R_hi + 1 ≤ |z|} := by
      ext z; simp only [mem_ofPred_eq]
      exact ⟨fun h ↦ le_of_mul_le_mul_right (by linarith) hCsq_pos,
        fun h ↦ by linarith [mul_le_mul_of_nonneg_right h hCsq_pos.le]⟩
    rw [hs2] at h2
    linarith [measureReal_union_le (μ := P n)
      {ω : Ω n | majorityCount n (X n) k ω < (n : ℝ) / 2 + r_k * C * √(n : ℝ)}
      {ω | (n : ℝ) / 2 + (R_hi + 1) * C * √(n : ℝ) ≤ majorityCount n (X n) k ω},
      hνk_rk_le, hνk_Rhi_le]
  -- Now prove `|(P n).real {R_n ≥ s} - ν.real {z_n + ... ≥ s}| ≤ 10 * ε₀ < ε` for ALL `s : ℤ`:
  have hpointwise_s : ∀ s : ℤ,
      |(P n).real {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
        ν.real {z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n}| ≤
        10 * ε₀ := by
    intro s
    let W_n : ℝ → ℝ := fun z ↦
      Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxH f m γ (Real.logb γ (√(n : ℝ) / |z|))
    have hae_ν_target : ({z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n} : Set ℝ) =ᵐ[ν]
        {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} := by
      have hae0 : ∀ᵐ z ∂ν, z ≠ 0 := by
        rw [ae_iff]; simp only [Decidable.not_not]; exact measure_singleton 0
      filter_upwards [hae0] with z hz
      have hrw := runtimeApprox_eq_log_add_auxH f m γ hn1 hz
      dsimp only at hrw
      exact ⟨fun h ↦ ⟨hz, by dsimp only [W_n]; linarith [h]⟩,
        fun ⟨_, h⟩ ↦ by dsimp only [W_n] at h; linarith [h]⟩
    rw [measureReal_congr hae_ν_target]
    set S_R : Set (Ω n) := {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)}
    have hSR_null : NullMeasurableSet S_R (P n) :=
      ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
        ((hX n).aemeasurable_consensusTime)).nullMeasurable measurableSet_Ici
    -- Decompose `(P n).real (E_good ∩ S_R)` on `M_good`:
    have hE_inter_eq : (P n).real (E_good ∩ S_R) =
        ∑ m₀ ∈ M_good, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} *
          (consensusLaw f n (m₀ : ℝ)).real
            {w | (((s - (k : ℤ) : ℤ) : ℝ)) ≤ (canonicalRuntime n w : ℝ)} := by
      have hunion_eq : E_good ∩ S_R =
          ⋃ m₀ ∈ M_good, ({ω | majorityCount n (X n) k ω = (m₀ : ℝ)} ∩
            {ω | (k : ℝ) + ((s - (k : ℤ) : ℤ) : ℝ) ≤ (consensusTime n (X n) ω : ℝ)}) := by
        ext ω
        simp only [E_good, S_R, mem_inter_iff, mem_iUnion, mem_ofPred_eq, Int.cast_sub,
          Int.cast_natCast, add_sub_cancel]
        exact ⟨fun ⟨⟨m₀, hm₀, hEq⟩, hs⟩ ↦ ⟨m₀, hm₀, hEq, hs⟩,
          fun ⟨m₀, hm₀, hEq, hs⟩ ↦ ⟨⟨m₀, hm₀, hEq⟩, hs⟩⟩
      rw [hunion_eq, measureReal_biUnion_finset₀
        (fun _ _ _ _ hij ↦ ((hdisj_maj hij).mono inter_subset_left inter_subset_left).aedisjoint)
        (fun m₀ _ ↦ (hm_null m₀).inter (by
          convert hSR_null using 1; ext ω; simp [S_R, Int.cast_sub, Int.cast_natCast]))]
      refine Finset.sum_congr rfl fun m₀ hm₀ ↦ ?_
      obtain ⟨_, hlo_m, hhi_m⟩ := Finset.mem_filter.mp hm₀
      have hm₀_lt : m₀ < n := (Nat.cast_lt (α := ℝ)).mp (by linarith [hhi_m, hsum_lt_n])
      have hm₀_ge : (n : ℝ) / 2 ≤ (m₀ : ℝ) := by
        linarith [(mul_pos (mul_pos hrk_pos hC_pos) hsq_pos).trans_le hlo_m]
      exact (hX n).measureReal_majorityCount_eq_inter_consensusTime_ge
        hf.mapsTo hf.symm hf.apply_zero hf.apply_one hn1 hx₀_Icc hk1 hm₀_lt hm₀_ge
        (s - (k : ℤ))
    -- Threshold helper for `σ ∈ {δ, -δ}`:
    have hthresh_equiv : ∀ σ : ℝ, ∃ T_z : ℝ, 0 < T_z ∧
        (∀ b_v : ℝ, 0 < b_v →
          (s - (k : ℤ) ≤ ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) +
              auxH f m γ (Real.logb γ ((n : ℝ) / b_v)) - 1 + σ⌉ ↔
            b_v < T_z * C * √(n : ℝ))) ∧
        (∀ z : ℝ, z ≠ 0 →
          ((s : ℝ) - σ < W_n z ↔ |z| < T_z)) := fun σ ↦ by
      obtain ⟨u_s, hu_s⟩ := hf.surjective_auxH
        ((s : ℝ) - σ - Real.logb (m : ℝ) (Real.log (n : ℝ)))
      let T_z : ℝ := √(n : ℝ) / γ ^ u_s
      have hγu_pos : 0 < γ ^ u_s := Real.rpow_pos_of_pos hγ_pos u_s
      have hTz_pos : 0 < T_z := div_pos hsq_pos hγu_pos
      refine ⟨T_z, hTz_pos, fun b_v hbv_pos ↦ ?_, fun z hz ↦ ?_⟩
      · rw [int_le_ceil_iff, Int.cast_sub, Int.cast_natCast]
        have hC_log : Real.logb γ ((n : ℝ) / b_v) + (k : ℝ) =
            Real.logb γ (C * (n : ℝ) / b_v) := by
          have hk_log : (k : ℝ) = Real.logb γ C := by
            dsimp only [C]; rw [← Real.rpow_natCast, Real.logb_rpow hγ_pos hγ1.ne']
          rw [hk_log, ← Real.logb_mul (div_pos hnpos hbv_pos).ne' hC_pos.ne',
            div_mul_eq_mul_div, mul_comm (n : ℝ) C]
        have hH_shift : auxH f m γ (Real.logb γ ((n : ℝ) / b_v)) + (k : ℝ) =
            auxH f m γ (Real.logb γ (C * (n : ℝ) / b_v)) := by
          rw [← Int.cast_natCast k, ← hf.auxH_add_int, Int.cast_natCast, hC_log]
        have hlin_iff : (s : ℝ) - (k : ℝ) - 1 < Real.logb (m : ℝ) (Real.log (n : ℝ)) +
            auxH f m γ (Real.logb γ ((n : ℝ) / b_v)) - 1 + σ ↔
            auxH f m γ u_s < auxH f m γ (Real.logb γ (C * (n : ℝ) / b_v)) := by
          rw [hu_s, ← hH_shift]; constructor <;> (intro h; linarith)
        rw [hlin_iff, hf.strictMono_auxH.lt_iff_lt,
          Real.lt_logb_iff_rpow_lt hγ1 (div_pos (mul_pos hC_pos hnpos) hbv_pos),
          lt_div_iff₀ hbv_pos, mul_comm _ b_v, ← lt_div_iff₀ hγu_pos]
        have hTz_eq : C * (n : ℝ) / γ ^ u_s = T_z * C * √(n : ℝ) := by
          dsimp only [T_z]
          calc C * (n : ℝ) / γ ^ u_s = C * (√(n : ℝ) * √(n : ℝ)) / γ ^ u_s := by
                rw [Real.mul_self_sqrt hnpos.le]
            _ = (√(n : ℝ) / γ ^ u_s) * C * √(n : ℝ) := by ring
        rw [hTz_eq]
      · have hz_pos : 0 < |z| := abs_pos.mpr hz
        have hlin_iff : (s : ℝ) - σ < W_n z ↔
            auxH f m γ u_s < auxH f m γ (Real.logb γ (√(n : ℝ) / |z|)) := by
          dsimp only [W_n]; rw [hu_s]; constructor <;> (intro h; linarith)
        rw [hlin_iff, hf.strictMono_auxH.lt_iff_lt,
          Real.lt_logb_iff_rpow_lt hγ1 (div_pos hsq_pos hz_pos),
          lt_div_iff₀ hz_pos, mul_comm _ |z|, ← lt_div_iff₀ hγu_pos]
    -- Apply `hthresh_equiv` at `+δ` (upper bound) and `-δ` (lower bound):
    obtain ⟨Tz_up, hTz_up_pos, hb_up_iff, hz_up_iff⟩ := hthresh_equiv δ
    obtain ⟨Tz_lo, hTz_lo_pos, hb_lo_iff, hz_lo_iff⟩ := hthresh_equiv (-δ)
    -- Upper bound on `(P n).real S_R`:
    have hup_SR : (P n).real S_R ≤ ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} + 9 * ε₀ := by
      have hsplit : (P n).real S_R ≤ (P n).real (E_good ∩ S_R) + (P n).real E_goodᶜ := by
        calc (P n).real S_R ≤ (P n).real ((E_good ∩ S_R) ∪ E_goodᶜ) :=
              measureReal_mono fun ω hω ↦ by
                by_cases hE : ω ∈ E_good
                exacts [Or.inl ⟨hE, hω⟩, Or.inr hE]
          _ ≤ _ := measureReal_union_le _ _
      let M_up : Finset ℕ := M_good.filter fun m₀ ↦
        (m₀ : ℝ) - (n : ℝ) / 2 < Tz_up * C * √(n : ℝ)
      have hterm_up : ∀ m₀ ∈ M_good,
          (consensusLaw f n (m₀ : ℝ)).real
            {w | (((s - (k : ℤ) : ℤ) : ℝ)) ≤ (canonicalRuntime n w : ℝ)} ≤
            if m₀ ∈ M_up then 1 else q_end n + Real.exp (-C) := by
        intro m₀ hm₀
        split_ifs with hmem
        · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        · obtain ⟨hm₀_le, hlo_m, hhi_m⟩ := Finset.mem_filter.mp hm₀
          have hnot_lt : ¬ ((m₀ : ℝ) - (n : ℝ) / 2 < Tz_up * C * √(n : ℝ)) := fun hlt ↦
            hmem (Finset.mem_filter.mpr ⟨hm₀, hlt⟩)
          have hbv_pos : 0 < (m₀ : ℝ) - (n : ℝ) / 2 :=
            (mul_pos (mul_pos hrk_pos hC_pos) hsq_pos).trans_le hlo_m
          have hnot_ceil : ¬ (s - (k : ℤ) ≤ ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) +
              auxH f m γ (Real.logb γ ((n : ℝ) / ((m₀ : ℝ) - (n : ℝ) / 2))) - 1 + δ⌉) :=
            fun hc ↦ hnot_lt ((hb_up_iff _ hbv_pos).mp hc)
          have hmul_m : max 2 (γ ^ (a₀ + 1)) * ((m₀ : ℝ) - (n : ℝ) / 2) ≤ (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hhi_m.le (by positivity)).trans hmul_hi
          have hs_m := hsand hnN₀ (Nat.cast_le.mpr (Finset.mem_Iic.mp hm₀_le)) hlo_m hmul_m
          let G_m : Set (ℕ → ℝ) := {w |
            let b_val := (m₀ : ℝ) - (n : ℝ) / 2
            let μ_val := Real.logb (m : ℝ) (Real.log (n : ℝ)) +
              auxH f m γ (Real.logb γ ((n : ℝ) / b_val))
            dominatingOpinion n coordProcess w = some Opinion.X ∧
            ⌈μ_val - 1 - δ⌉ ≤ (canonicalRuntime n w : ℤ) ∧
            (canonicalRuntime n w : ℤ) ≤ ⌈μ_val - 1 + δ⌉}
          have hG_meas : MeasurableSet G_m :=
            ((measurableSet_singleton _).preimage
              (measurable_dominatingOpinion_coordProcess n)).inter
              ((measurableSet_Ici.preimage
                ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℤ)).comp
                  (measurable_canonicalRuntime n))).inter
                (measurableSet_Iic.preimage
                  ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℤ)).comp
                    (measurable_canonicalRuntime n))))
          have hsub_compl : ({w : ℕ → ℝ | (((s - (k : ℤ) : ℤ) : ℝ)) ≤
              (canonicalRuntime n w : ℝ)} : Set (ℕ → ℝ)) ⊆ G_mᶜ := fun w hw hg ↦ by
            have hw_int : s - (k : ℤ) ≤ (canonicalRuntime n w : ℤ) := by exact_mod_cast hw
            exact hnot_ceil (hw_int.trans hg.2.2)
          have hle_c := measureReal_mono (μ := consensusLaw f n (m₀ : ℝ)) hsub_compl
          rw [probReal_compl_eq_one_sub hG_meas] at hle_c
          linarith
      have hsum_up : (P n).real (E_good ∩ S_R) ≤
          (P n).real {ω | majorityCount n (X n) k ω < (n : ℝ) / 2 + Tz_up * C * √(n : ℝ)} +
            2 * ε₀ := by
        rw [hE_inter_eq]
        have h1 : ∑ m₀ ∈ M_good, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} *
              (consensusLaw f n (m₀ : ℝ)).real
                {w | (((s - (k : ℤ) : ℤ) : ℝ)) ≤ (canonicalRuntime n w : ℝ)} ≤
            ∑ m₀ ∈ M_up, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} + 2 * ε₀ := by
          calc ∑ m₀ ∈ M_good, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} *
                (consensusLaw f n (m₀ : ℝ)).real _
              ≤ ∑ m₀ ∈ M_good, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} *
                  (if m₀ ∈ M_up then 1 else q_end n + Real.exp (-C)) :=
                Finset.sum_le_sum fun m₀ hm₀ ↦
                  mul_le_mul_of_nonneg_left (hterm_up m₀ hm₀) measureReal_nonneg
            _ ≤ ∑ m₀ ∈ M_good, ((if m₀ ∈ M_up then
                  (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} else 0) +
                  max 0 (q_end n + Real.exp (-C)) *
                    (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)}) := by
                refine Finset.sum_le_sum fun m₀ _ ↦ ?_
                have hnn_m : 0 ≤ (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} :=
                  measureReal_nonneg
                have hmax_nn : 0 ≤ max 0 (q_end n + Real.exp (-C)) *
                    (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} :=
                  mul_nonneg (le_max_left _ _) hnn_m
                split_ifs with hmem
                · linarith
                · have hle_max : q_end n + Real.exp (-C) ≤ max 0 (q_end n + Real.exp (-C)) :=
                    le_max_right _ _
                  have hmul_le := mul_le_mul_of_nonneg_left hle_max hnn_m
                  linarith
            _ = ∑ m₀ ∈ M_up, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} +
                  max 0 (q_end n + Real.exp (-C)) *
                    ∑ m₀ ∈ M_good, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
                  Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.mul_sum]
            _ ≤ ∑ m₀ ∈ M_up, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} + 2 * ε₀ := by
                have hsum_good_le1 :
                    ∑ m₀ ∈ M_good, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} ≤ 1 := by
                  rw [← measureReal_biUnion_finset₀ (fun _ _ _ _ hij ↦ (hdisj_maj hij).aedisjoint)
                    (fun m₀ _ ↦ hm_null m₀)]
                  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
                have hmax_le : max 0 (q_end n + Real.exp (-C)) ≤ 2 * ε₀ :=
                  max_le (by positivity) (by linarith)
                have hprod_le : max 0 (q_end n + Real.exp (-C)) *
                    ∑ m₀ ∈ M_good, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} ≤
                    (2 * ε₀) * 1 :=
                  mul_le_mul hmax_le hsum_good_le1
                    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (by positivity)
                linarith
        have hM_up_le :
            ∑ m₀ ∈ M_up, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} ≤
              (P n).real {ω |
                majorityCount n (X n) k ω < (n : ℝ) / 2 + Tz_up * C * √(n : ℝ)} := by
          rw [← measureReal_biUnion_finset₀ (fun _ _ _ _ hij ↦ (hdisj_maj hij).aedisjoint)
            (fun m₀ _ ↦ hm_null m₀)]
          refine measureReal_mono fun ω hω ↦ ?_
          obtain ⟨m₀, hm₀_up, hEq⟩ := mem_iUnion₂.mp hω
          have hlt := (Finset.mem_filter.mp hm₀_up).2
          rw [mem_ofPred_eq, hEq]; linarith
        linarith
      have hν_up_step : ν.real {z : ℝ | |z| < Tz_up} ≤
          ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} + ε₀ := by
        have hae0 : ({z : ℝ | |z| < Tz_up} : Set ℝ) =ᵐ[ν]
            {z : ℝ | z ≠ 0 ∧ (s : ℝ) - δ < W_n z} := by
          have hn0 : ∀ᵐ z ∂ν, z ≠ 0 := by
            rw [ae_iff]; simp only [Decidable.not_not]; exact measure_singleton 0
          filter_upwards [hn0] with z hz
          exact ⟨fun h ↦ ⟨hz, (hz_up_iff z hz).mpr h⟩, fun ⟨_, h⟩ ↦ (hz_up_iff z hz).mp h⟩
        rw [measureReal_congr hae0]
        calc ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) - δ < W_n z}
            ≤ ν.real ({z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} ∪
                {z : ℝ | z ≠ 0 ∧ (s : ℝ) - δ ≤ W_n z ∧ W_n z ≤ (s : ℝ) + δ}) :=
              measureReal_mono fun z ⟨hz, hgt⟩ ↦ by
                rcases le_or_gt (s : ℝ) (W_n z) with hle | hlt
                · exact Or.inl ⟨hz, hle⟩
                · exact Or.inr ⟨hz, hgt.le, by linarith [hδ_mem.1]⟩
          _ ≤ ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} +
                ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) - δ ≤ W_n z ∧ W_n z ≤ (s : ℝ) + δ} :=
              measureReal_union_le _ _
          _ ≤ ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} + ε₀ :=
              add_le_add le_rfl (hband_unif hn1 s)
      linarith [hsplit, hsum_up, hE_good_compl_le, (abs_le.mp (hmaj_lt_close Tz_up)).2,
        (abs_le.mp (hνk_lt_close Tz_up)).2, hν_up_step]
    -- Lower bound on `(P n).real S_R`:
    have hlo_SR : ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} - 9 * ε₀ ≤ (P n).real S_R := by
      by_cases h2ε1 : 1 ≤ 2 * ε₀
      · have hle1 : ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have hnn : 0 ≤ (P n).real S_R := measureReal_nonneg
        linarith
      · push Not at h2ε1
        let M_lo : Finset ℕ := M_good.filter fun m₀ ↦
          (m₀ : ℝ) - (n : ℝ) / 2 < Tz_lo * C * √(n : ℝ)
        have hterm_lo : ∀ m₀ ∈ M_lo,
            1 - 2 * ε₀ ≤ (consensusLaw f n (m₀ : ℝ)).real
              {w | (((s - (k : ℤ) : ℤ) : ℝ)) ≤ (canonicalRuntime n w : ℝ)} := by
          intro m₀ hm₀
          obtain ⟨hm₀_good, hlt_lo⟩ := Finset.mem_filter.mp hm₀
          obtain ⟨hm₀_le, hlo_m, hhi_m⟩ := Finset.mem_filter.mp hm₀_good
          have hbv_pos : 0 < (m₀ : ℝ) - (n : ℝ) / 2 :=
            (mul_pos (mul_pos hrk_pos hC_pos) hsq_pos).trans_le hlo_m
          have hceil_ge : s - (k : ℤ) ≤ ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) +
              auxH f m γ (Real.logb γ ((n : ℝ) / ((m₀ : ℝ) - (n : ℝ) / 2))) - 1 - δ⌉ := by
            simpa [sub_eq_add_neg] using (hb_lo_iff _ hbv_pos).mpr hlt_lo
          have hmul_m : max 2 (γ ^ (a₀ + 1)) * ((m₀ : ℝ) - (n : ℝ) / 2) ≤ (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hhi_m.le (by positivity)).trans hmul_hi
          have hs_m := hsand hnN₀ (Nat.cast_le.mpr (Finset.mem_Iic.mp hm₀_le)) hlo_m hmul_m
          have hsub_ge : 1 - q_end n - Real.exp (-C) ≤
              (consensusLaw f n (m₀ : ℝ)).real
                {w | (((s - (k : ℤ) : ℤ) : ℝ)) ≤ (canonicalRuntime n w : ℝ)} :=
            hs_m.trans (measureReal_mono fun w hw ↦ by
              rw [mem_ofPred_eq]
              have hint : s - (k : ℤ) ≤ (canonicalRuntime n w : ℤ) := hceil_ge.trans hw.2.1
              exact_mod_cast hint)
          linarith [hq_le, hexp_le]
        have hsum_lo :
            (P n).real {ω | majorityCount n (X n) k ω < (n : ℝ) / 2 + Tz_lo * C * √(n : ℝ)} -
              6 * ε₀ ≤ (P n).real S_R := by
          have hE_le_SR : (P n).real (E_good ∩ S_R) ≤ (P n).real S_R :=
            measureReal_mono inter_subset_right
          have hsum_sub :
              (1 - 2 * ε₀) * ∑ m₀ ∈ M_lo, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} ≤
                (P n).real (E_good ∩ S_R) := by
            rw [hE_inter_eq]
            calc (1 - 2 * ε₀) *
                  ∑ m₀ ∈ M_lo, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)}
                = ∑ m₀ ∈ M_lo,
                    (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} * (1 - 2 * ε₀) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
              _ ≤ ∑ m₀ ∈ M_lo, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} *
                    (consensusLaw f n (m₀ : ℝ)).real _ :=
                  Finset.sum_le_sum fun m₀ hm₀ ↦
                    mul_le_mul_of_nonneg_left (hterm_lo m₀ hm₀) measureReal_nonneg
              _ ≤ ∑ m₀ ∈ M_good, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)} *
                    (consensusLaw f n (m₀ : ℝ)).real _ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
          set P_Mlo := ∑ m₀ ∈ M_lo, (P n).real {ω | majorityCount n (X n) k ω = (m₀ : ℝ)}
          have hPMlo_le1 : P_Mlo ≤ 1 := by
            dsimp only [P_Mlo]
            rw [← measureReal_biUnion_finset₀ (fun _ _ _ _ hij ↦ (hdisj_maj hij).aedisjoint)
              (fun m₀ _ ↦ hm_null m₀)]
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          have hprod_ge : P_Mlo - 2 * ε₀ ≤ (1 - 2 * ε₀) * P_Mlo := by
            have : (2 * ε₀) * P_Mlo ≤ (2 * ε₀) * 1 :=
              mul_le_mul_of_nonneg_left hPMlo_le1 (by positivity)
            linarith
          have hcov_lo :
              (P n).real {ω | majorityCount n (X n) k ω < (n : ℝ) / 2 + Tz_lo * C * √(n : ℝ)} ≤
                P_Mlo + (P n).real E_goodᶜ := by
            dsimp only [P_Mlo]
            rw [← measureReal_biUnion_finset₀ (fun _ _ _ _ hij ↦ (hdisj_maj hij).aedisjoint)
              (fun m₀ _ ↦ hm_null m₀)]
            calc (P n).real {ω | majorityCount n (X n) k ω < (n : ℝ) / 2 + Tz_lo * C * √(n : ℝ)}
                ≤ (P n).real ((⋃ m₀ ∈ M_lo, {ω | majorityCount n (X n) k ω = (m₀ : ℝ)}) ∪
                    E_goodᶜ) := measureReal_mono fun ω hω ↦ by
                  by_cases hE : ω ∈ E_good
                  · obtain ⟨m₀, hm₀_good, hEq⟩ := mem_iUnion₂.mp hE
                    refine Or.inl (mem_iUnion₂.mpr ⟨m₀, Finset.mem_filter.mpr ⟨hm₀_good, ?_⟩, hEq⟩)
                    rw [mem_ofPred_eq, hEq] at hω; linarith
                  · exact Or.inr hE
              _ ≤ _ := measureReal_union_le _ _
          linarith [hE_good_compl_le]
        have hν_lo_step : ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} - ε₀ ≤
            ν.real {z : ℝ | |z| < Tz_lo} := by
          have hae0 : ({z : ℝ | |z| < Tz_lo} : Set ℝ) =ᵐ[ν]
              {z : ℝ | z ≠ 0 ∧ (s : ℝ) + δ < W_n z} := by
            have hn0 : ∀ᵐ z ∂ν, z ≠ 0 := by
              rw [ae_iff]; simp only [Decidable.not_not]; exact measure_singleton 0
            filter_upwards [hn0] with z hz
            have hiff := hz_lo_iff z hz
            rw [sub_neg_eq_add] at hiff
            exact ⟨fun h ↦ ⟨hz, hiff.mpr h⟩, fun ⟨_, h⟩ ↦ hiff.mp h⟩
          rw [measureReal_congr hae0]
          have hcov_z : ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z} ≤
              ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) + δ < W_n z} +
                ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) - δ ≤ W_n z ∧ W_n z ≤ (s : ℝ) + δ} := by
            calc ν.real {z : ℝ | z ≠ 0 ∧ (s : ℝ) ≤ W_n z}
                ≤ ν.real ({z : ℝ | z ≠ 0 ∧ (s : ℝ) + δ < W_n z} ∪
                    {z : ℝ | z ≠ 0 ∧ (s : ℝ) - δ ≤ W_n z ∧ W_n z ≤ (s : ℝ) + δ}) :=
                  measureReal_mono fun z ⟨hz, hge⟩ ↦ by
                    rcases lt_or_ge ((s : ℝ) + δ) (W_n z) with hgt | hle
                    · exact Or.inl ⟨hz, hgt⟩
                    · exact Or.inr ⟨hz, by linarith [hδ_mem.1], hle⟩
              _ ≤ _ := measureReal_union_le _ _
          linarith [hband_unif hn1 s]
        linarith [hsum_lo, (abs_le.mp (hmaj_lt_close Tz_lo)).1,
          (abs_le.mp (hνk_lt_close Tz_lo)).1, hν_lo_step]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsup_nn : 0 ≤ sSup (Set.range fun s : ℤ ↦
      |(P n).real {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
        ν.real {z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n}|) := by
    have hbdd : BddAbove (Set.range fun s : ℤ ↦
        |(P n).real {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
          ν.real {z : ℝ |
            let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
            (s : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n}|) :=
      ⟨10 * ε₀, by rintro _ ⟨s, rfl⟩; exact hpointwise_s s⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hsup_le : sSup (Set.range fun s : ℤ ↦
      |(P n).real {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
        ν.real {z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n}|) ≤
        10 * ε₀ :=
    csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨s, rfl⟩; exact hpointwise_s s)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  dsimp only [ε₀] at hsup_le
  linarith

/-! ### Proof of Corollary 1.4 -/

/-- **Corollary 1.4 (`\label{cor: main 2}`, `main.tex:291–296`)** (stochastic boundedness of
runtime fluctuations): under the hypotheses of Theorem 1.3,
`R_n(X_0) = (1/2) log_γ n + log_m ln n + O_P(1)`. -/
theorem stochasticallyBounded_consensusTime_sub {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    StochasticallyBounded P
      (fun n ω ↦ (consensusTime n (X n) ω : ℝ) -
        ((1 / 2) * Real.logb γ (n : ℝ) + Real.logb (m : ℝ) (Real.log (n : ℝ))))
      (fun _ ↦ 1) := by
  rw [stochasticallyBounded_iff]
  intro ε hε
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  set ν := gaussianReal d (asympVar γ)
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ1
  let K_pdf : ℝ := (√(2 * Real.pi * (asympVar γ : ℝ)))⁻¹
  have hK_pos : 0 < K_pdf := by
    dsimp only [K_pdf]
    have hv_pos : (0 : ℝ) < (asympVar γ : ℝ) :=
      lt_of_le_of_ne (NNReal.coe_nonneg _) (by exact_mod_cast hv.symm)
    positivity
  obtain ⟨g_min, g_max, hg_bd, _⟩ := hf.auxG_bounded
  let G : ℝ := max |g_min| |g_max|
  have hG_abs : ∀ x : ℝ, |auxG f m γ x| ≤ G := fun x ↦
    abs_le.mpr ⟨by linarith [(hg_bd x).1, neg_abs_le g_min, le_max_left |g_min| |g_max|],
      by linarith [(hg_bd x).2, le_abs_self g_max, le_max_right |g_min| |g_max|]⟩
  obtain ⟨R_t, hR_t⟩ := eventually_atTop.mp
    ((tendsto_measure_norm_gt_of_isTightMeasureSet
      (isTightMeasureSet_singleton (μ := ν))).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))))
  let R₀ : ℝ := max R_t 2
  have hR₀_gt1 : 1 < R₀ := lt_of_lt_of_le one_lt_two (le_max_right R_t 2)
  have htail_R₀ : ν.real {z : ℝ | R₀ < |z|} ≤ ε / 4 := by
    have hlt := hR_t R₀ (le_max_left R_t 2)
    rw [iSup_singleton] at hlt
    have hle : ν {z : ℝ | R₀ < |z|} ≤ ENNReal.ofReal (ε / 4) := by
      simpa [Real.norm_eq_abs] using hlt.le
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let r₀ : ℝ := min (1 / 2) ((ε / 4) / (2 * K_pdf))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have horig_r₀ : ν.real {z : ℝ | |z| < r₀} ≤ ε / 4 := by
    calc ν.real {z : ℝ | |z| < r₀}
        ≤ ν.real (Icc (-r₀) r₀) :=
          measureReal_mono fun z hz ↦ (abs_lt.mp hz).imp le_of_lt le_of_lt
      _ ≤ K_pdf * (r₀ - -r₀) := measureReal_Icc_gaussianReal_le d hv (by linarith)
      _ = 2 * K_pdf * r₀ := by ring
      _ ≤ 2 * K_pdf * ((ε / 4) / (2 * K_pdf)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
  let B_fluct : ℝ := max |Real.logb γ r₀| |Real.logb γ R₀| + G + 3
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (1 : ℕ)).and <|
      ((Metric.tendsto_nhds.mp (tendsto_sSup_runtime_tail_sub_auxG hf d hx₀ hX))
        (ε / 4) (by positivity))
  refine ⟨B_fluct, N₀, fun n hnN₀ ↦ ?_⟩
  obtain ⟨hn1, hsup_n⟩ := hN₀ n hnN₀
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq, sub_zero] at hsup_n
  set μ_n : ℝ := (1 / 2) * Real.logb γ (n : ℝ) + Real.logb (m : ℝ) (Real.log (n : ℝ))
  set s_hi : ℤ := ⌈μ_n + B_fluct⌉
  set s_lo : ℤ := ⌊μ_n - B_fluct⌋ + 1
  have hpt_bound : ∀ s : ℤ,
      |(P n).real {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
        ν.real {z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n}| ≤
        ε / 4 := fun s ↦ by
    have hbdd : BddAbove (Set.range fun t : ℤ ↦
        |(P n).real {ω | (t : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
          ν.real {z : ℝ |
            let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
            (t : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n}|) :=
      ⟨2, by rintro _ ⟨t, rfl⟩; exact (abs_sub _ _).trans (by
        have h1 : (P n).real {ω | (t : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have h2 : ν.real {z : ℝ |
            let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
            (t : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]; linarith)⟩
    exact ((le_csSup hbdd ⟨s, rfl⟩).trans_lt ((le_abs_self _).trans_lt hsup_n)).le
  have hfluct_in : ∀ z : ℝ, r₀ ≤ |z| → |z| ≤ R₀ →
      let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
      |z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n - μ_n| ≤
        B_fluct - 3 := fun z hlo hhi ↦ by
    have hz_pos : 0 < |z| := hr₀_pos.trans_le hlo
    have hzn_eq : (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2) =
        (1 / 2) * Real.logb γ (n : ℝ) - Real.logb γ |z| := by
      have hz2_pos : 0 < z ^ 2 := by rw [← sq_abs]; positivity
      rw [Real.logb_div hnpos.ne' hz2_pos.ne', ← sq_abs, ← Real.rpow_natCast |z| 2, Nat.cast_ofNat,
        Real.logb, Real.logb, Real.logb, Real.log_rpow hz_pos]
      ring
    dsimp only [μ_n]
    have hlog_lo : Real.logb γ r₀ ≤ Real.logb γ |z| := Real.logb_le_logb_of_le hγ1 hr₀_pos hlo
    have hlog_hi : Real.logb γ |z| ≤ Real.logb γ R₀ := Real.logb_le_logb_of_le hγ1 hz_pos hhi
    have habs_log : |Real.logb γ (|z|)| ≤ max |Real.logb γ r₀| |Real.logb γ R₀| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.logb γ r₀),
          le_max_left |Real.logb γ r₀| |Real.logb γ R₀|],
        by linarith [le_abs_self (Real.logb γ R₀),
          le_max_right |Real.logb γ r₀| |Real.logb γ R₀|]⟩
    have hdiff_eq : (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2) +
        Real.logb (m : ℝ) (Real.log (n : ℝ)) +
        auxG f m γ ((1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)) -
        ((1 / 2) * Real.logb γ (n : ℝ) + Real.logb (m : ℝ) (Real.log (n : ℝ))) =
        -Real.logb γ |z| + auxG f m γ ((1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)) := by
      rw [hzn_eq]; ring
    rw [hdiff_eq]
    have hg := hG_abs ((1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2))
    dsimp only [B_fluct]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hP_split : (P n).real {ω | B_fluct * 1 ≤ |(consensusTime n (X n) ω : ℝ) - μ_n|} ≤
      (P n).real {ω | (s_hi : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} +
        (1 - (P n).real {ω | (s_lo : ℝ) ≤ (consensusTime n (X n) ω : ℝ)}) := by
    have hsub : {ω : Ω n | B_fluct * 1 ≤ |(consensusTime n (X n) ω : ℝ) - μ_n|} ⊆
        {ω | (s_hi : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} ∪
          ({ω | (s_lo : ℝ) ≤ (consensusTime n (X n) ω : ℝ)})ᶜ := fun ω hω ↦ by
      rw [mem_ofPred_eq, mul_one] at hω
      rcases le_abs.mp hω with hge | hle
      · refine Or.inl ?_
        have h1 : ⌈μ_n + B_fluct⌉ ≤ (consensusTime n (X n) ω : ℤ) :=
          Int.ceil_le.mpr (by rw [Int.cast_natCast]; linarith)
        exact_mod_cast h1
      · refine Or.inr fun hge_lo ↦ ?_
        have hint : s_lo ≤ (consensusTime n (X n) ω : ℤ) := by exact_mod_cast hge_lo
        have hfl_gt : μ_n - B_fluct < ((s_lo : ℤ) : ℝ) := by
          dsimp only [s_lo]; push_cast; linarith [Int.sub_one_lt_floor (μ_n - B_fluct)]
        have hle_cast : ((s_lo : ℤ) : ℝ) ≤ (consensusTime n (X n) ω : ℝ) := by exact_mod_cast hint
        linarith
    have hlo_null : NullMeasurableSet {ω : Ω n | (s_lo : ℝ) ≤ (consensusTime n (X n) ω : ℝ)}
        (P n) :=
      ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
        ((hX n).aemeasurable_consensusTime)).nullMeasurable measurableSet_Ici
    calc (P n).real {ω | B_fluct * 1 ≤ |(consensusTime n (X n) ω : ℝ) - μ_n|}
        ≤ (P n).real ({ω | (s_hi : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} ∪
            ({ω | (s_lo : ℝ) ≤ (consensusTime n (X n) ω : ℝ)})ᶜ) := measureReal_mono hsub
      _ ≤ (P n).real {ω | (s_hi : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} +
            (P n).real ({ω | (s_lo : ℝ) ≤ (consensusTime n (X n) ω : ℝ)})ᶜ :=
          measureReal_union_le _ _
      _ = _ := by rw [probReal_compl_eq_one_sub₀ hlo_null]
  have hν_tails_le :
      ν.real {z : ℝ |
        let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
        (s_hi : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n} +
      (1 - ν.real {z : ℝ |
        let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
        (s_lo : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n}) ≤
        ε / 2 := by
    let Z_rv : ℝ → ℝ := fun z ↦
      let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
      z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n
    have hZ_meas : Measurable Z_rv := by
      have hm_zn : Measurable (fun z : ℝ ↦ (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)) := by
        unfold Real.logb
        exact measurable_const.mul
          ((Real.measurable_log.comp
            (measurable_const.div (measurable_id.pow_const 2))).div_const _)
      exact (hm_zn.add measurable_const).add (hf.continuous_auxG.measurable.comp hm_zn)
    have hc_lo : 1 - ν.real {z | (s_lo : ℝ) ≤ Z_rv z} = ν.real ({z | (s_lo : ℝ) ≤ Z_rv z})ᶜ :=
      (probReal_compl_eq_one_sub (measurableSet_Ici.preimage hZ_meas)).symm
    have hdisj_hl : Disjoint {z : ℝ | (s_hi : ℝ) ≤ Z_rv z} ({z : ℝ | (s_lo : ℝ) ≤ Z_rv z})ᶜ :=
      Set.disjoint_left.2 fun z h1 h2 ↦ h2 (by
        have hlt_sl : (s_lo : ℝ) ≤ (s_hi : ℝ) := by
          have h1' : (s_lo : ℝ) ≤ μ_n - B_fluct + 1 := by
            dsimp only [s_lo]; push_cast; linarith [Int.floor_le (μ_n - B_fluct)]
          have h2' : μ_n + B_fluct ≤ (s_hi : ℝ) := Int.le_ceil _
          have hB_pos : 3 ≤ B_fluct := by
            dsimp only [B_fluct, G]
            linarith [abs_nonneg (Real.logb γ r₀),
              le_max_left |Real.logb γ r₀| |Real.logb γ R₀|,
              abs_nonneg g_min, le_max_left |g_min| |g_max|]
          linarith
        exact hlt_sl.trans h1)
    rw [hc_lo, ← measureReal_union hdisj_hl (measurableSet_Ici.preimage hZ_meas).compl]
    have hsub_out : {z : ℝ | (s_hi : ℝ) ≤ Z_rv z} ∪ ({z : ℝ | (s_lo : ℝ) ≤ Z_rv z})ᶜ ⊆
        {z : ℝ | |z| < r₀} ∪ {z : ℝ | R₀ < |z|} := fun z hz ↦ by
      by_contra hin
      rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_lt, not_lt] at hin
      obtain ⟨hge_r, hle_R⟩ := hin
      have hbd_z := hfluct_in z hge_r hle_R
      change |Z_rv z - μ_n| ≤ B_fluct - 3 at hbd_z
      rcases hz with hhi | hlo
      · rw [mem_ofPred_eq] at hhi
        have hshi_ge : μ_n + B_fluct ≤ (s_hi : ℝ) := Int.le_ceil _
        linarith [(abs_le.mp hbd_z).2]
      · rw [mem_compl_iff, mem_ofPred_eq, not_le] at hlo
        have hslo_le : (s_lo : ℝ) ≤ μ_n - B_fluct + 1 := by
          dsimp only [s_lo]; push_cast; linarith [Int.floor_le (μ_n - B_fluct)]
        linarith [(abs_le.mp hbd_z).1]
    calc ν.real ({z : ℝ | (s_hi : ℝ) ≤ Z_rv z} ∪ ({z : ℝ | (s_lo : ℝ) ≤ Z_rv z})ᶜ)
        ≤ ν.real ({z : ℝ | |z| < r₀} ∪ {z : ℝ | R₀ < |z|} ) := measureReal_mono hsub_out
      _ ≤ ν.real {z : ℝ | |z| < r₀} + ν.real {z : ℝ | R₀ < |z|} := measureReal_union_le _ _
      _ ≤ ε / 2 := by linarith
  linarith [hP_split, hν_tails_le, (abs_le.mp (hpt_bound s_hi)).2,
    (abs_le.mp (hpt_bound s_lo)).1]

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (`kMajUpdate 3` and `5`) -/

/-- Unconditional joint-hypothesis witness for `3`-majority (`kMajUpdate 3`, `m = 2`, `β = 3`,
`γ = 3 / 2`) starting at `x₀ n = n / 2` (`d = 0`), instantiating all hypotheses and conclusions of
Theorem 1.2 (`tendsto_measureReal_dominatingOpinion_X`), Theorem 1.3
(`tendsto_sSup_runtime_tail_sub_auxG`), and Corollary 1.4
(`stochasticallyBounded_consensusTime_sub`). -/
theorem runtimeLimit_kMajUpdate_three_witness :
    let x₀ : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
    let P : ℕ → Measure (ℕ → ℝ) := fun n ↦ consensusLaw (kMajUpdate 3) n (x₀ n)
    IsMajorityTypeWith (kMajUpdate 3) 2 3 (3 / 2) ∧
    IsInitialConfig 0 x₀ ∧
    (∀ n, IsConsensusProcess (kMajUpdate 3) n (x₀ n) coordProcess (P n)) ∧
    Tendsto (fun n : ℕ ↦ (P n).real {w | dominatingOpinion n coordProcess w = some Opinion.X})
      atTop (𝓝 ((gaussianReal 0 (asympVar (3 / 2))).real (Ici (0 : ℝ)))) ∧
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun s : ℤ ↦
      |(P n).real {w | (s : ℝ) ≤ (canonicalRuntime n w : ℝ)} -
        (gaussianReal 0 (asympVar (3 / 2))).real {z : ℝ |
          let z_n := (1 / 2) * Real.logb (3 / 2) ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb 2 (Real.log (n : ℝ)) +
            auxG (kMajUpdate 3) 2 (3 / 2) z_n}|))
      atTop (𝓝 0) ∧
    StochasticallyBounded P
      (fun n w ↦ (canonicalRuntime n w : ℝ) -
        ((1 / 2) * Real.logb (3 / 2) (n : ℝ) + Real.logb 2 (Real.log (n : ℝ))))
      (fun _ ↦ 1) := by
  intro x₀ P
  have hf3 : IsMajorityTypeWith (kMajUpdate 3) 2 3 (3 / 2) := isMajorityTypeWith_kMajUpdate_three
  have hx₀ : IsInitialConfig 0 x₀ := by
    rw [isInitialConfig_iff]
    have h0 : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + 0 * √(n : ℝ))) = fun _ ↦ 0 := by
      ext n; dsimp only [x₀]; ring
    rw [h0]
    exact Asymptotics.isLittleO_zero _ _
  have hX : ∀ n, IsConsensusProcess (kMajUpdate 3) n (x₀ n) coordProcess (P n) :=
    fun n ↦ isConsensusProcess_coordProcess (kMajUpdate 3) n (x₀ n)
  exact ⟨hf3, hx₀, hX,
    tendsto_measureReal_dominatingOpinion_X hf3 0 hx₀ hX,
    tendsto_sSup_runtime_tail_sub_auxG hf3 0 hx₀ hX,
    stochasticallyBounded_consensusTime_sub hf3 0 hx₀ hX⟩

/-- Unconditional joint-hypothesis witness for `5`-majority (`kMajUpdate 5`, `m = 3`, `β = 10`,
`γ = 15 / 8`) starting at `x₀ n = n / 2` (`d = 0`), instantiating all hypotheses and conclusions of
Theorem 1.2 (`tendsto_measureReal_dominatingOpinion_X`), Theorem 1.3
(`tendsto_sSup_runtime_tail_sub_auxG`), and Corollary 1.4
(`stochasticallyBounded_consensusTime_sub`). -/
theorem runtimeLimit_kMajUpdate_five_witness :
    let x₀ : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
    let P : ℕ → Measure (ℕ → ℝ) := fun n ↦ consensusLaw (kMajUpdate 5) n (x₀ n)
    IsMajorityTypeWith (kMajUpdate 5) 3 10 (15 / 8) ∧
    IsInitialConfig 0 x₀ ∧
    (∀ n, IsConsensusProcess (kMajUpdate 5) n (x₀ n) coordProcess (P n)) ∧
    Tendsto (fun n : ℕ ↦ (P n).real {w | dominatingOpinion n coordProcess w = some Opinion.X})
      atTop (𝓝 ((gaussianReal 0 (asympVar (15 / 8))).real (Ici (0 : ℝ)))) ∧
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun s : ℤ ↦
      |(P n).real {w | (s : ℝ) ≤ (canonicalRuntime n w : ℝ)} -
        (gaussianReal 0 (asympVar (15 / 8))).real {z : ℝ |
          let z_n := (1 / 2) * Real.logb (15 / 8) ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb 3 (Real.log (n : ℝ)) +
            auxG (kMajUpdate 5) 3 (15 / 8) z_n}|))
      atTop (𝓝 0) ∧
    StochasticallyBounded P
      (fun n w ↦ (canonicalRuntime n w : ℝ) -
        ((1 / 2) * Real.logb (15 / 8) (n : ℝ) + Real.logb 3 (Real.log (n : ℝ))))
      (fun _ ↦ 1) := by
  intro x₀ P
  have hk5 : kMajOrder 5 = 3 := by rw [kMajOrder_def]
  have hlead5 : kMajLeadCoeff 5 = 10 := by
    rw [kMajLeadCoeff_of_odd (k := 5) ⟨2, rfl⟩, show (5 : ℕ) / 2 = 2 by decide,
      show Nat.choose 5 2 = 10 by decide]
    norm_num
  have hslope5 : kMajSlope 5 = 15 / 8 := by
    rw [kMajSlope_def, show (5 : ℕ) - 1 = 4 by decide, show (5 : ℕ) / 2 = 2 by decide,
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hf5 : IsMajorityTypeWith (kMajUpdate 5) 3 10 (15 / 8) := by
    simpa [hk5, hlead5, hslope5] using isMajorityTypeWith_kMajUpdate (k := 5) (by decide)
  have hx₀ : IsInitialConfig 0 x₀ := by
    rw [isInitialConfig_iff]
    have h0 : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + 0 * √(n : ℝ))) = fun _ ↦ 0 := by
      ext n; dsimp only [x₀]; ring
    rw [h0]
    exact Asymptotics.isLittleO_zero _ _
  have hX : ∀ n, IsConsensusProcess (kMajUpdate 5) n (x₀ n) coordProcess (P n) :=
    fun n ↦ isConsensusProcess_coordProcess (kMajUpdate 5) n (x₀ n)
  exact ⟨hf5, hx₀, hX,
    tendsto_measureReal_dominatingOpinion_X hf5 0 hx₀ hX,
    tendsto_sSup_runtime_tail_sub_auxG hf5 0 hx₀ hX,
    stochasticallyBounded_consensusTime_sub hf5 0 hx₀ hX⟩

end Papers.arxiv_2605_19131
