module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Märtens, Uwe Naumann, "Scheduled
   Jacobian Chaining", arXiv:2505.06056 (v1), https://arxiv.org/abs/2505.06056v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06056.OptimalMakespan

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-Case Analysis, Diagonal Optimality, and Asymptotic Scaling Bounds

Section 3 (*Statistical Assessment*, Eqs. (3.1)–(3.2), Tables 1–3 diagonal optimality, p. 7
scaling) and Appendix A.1 (`\label{ssec:appendix_worstcase_analysis}`, Eqs. (A.1)–(A.5)) of
Simon Märtens and Uwe Naumann, *"Scheduled Jacobian Chaining"* (`arXiv:2505.06056v1`), inside
`namespace Papers.arxiv_2505_06056` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): `performanceRatio`, `actualPerformanceRatio`, `worstCaseBound`,
`worstCase_lower_bound_case_{le,gt}`, `worstCaseBound_lt_performanceRatio*`,
`worstCase_nonvacuity_witness`, `performanceRatio_*_eq_one_of_ge`, `dpSuboptimal_m2_*`,
`performanceRatio_dpSuboptimal_m2_tendsto_two_thirds`, `leftCombMulTree`,
`chainScaling_opt_ratio_tendsto_one_div`, and `composableChain_scaling_tendsto_one_div`.

## Source correspondence

* Section 3 Eq. (3.1) (`content/03_results.tex:9-11`): `performanceRatio`,
  `actualPerformanceRatio`, `performanceRatio_real_le_one`.
* Section 3 Eq. (3.2) (`content/03_results.tex:13-16`) & Appendix A.1 Eq. (A.5)
  (`content/99_appendix.tex:51-54`): `worstCaseBound`,
  `worstCaseBound_lt_performanceRatio`, `worstCaseBound_lt_performanceRatio_of_infty_lt_serial`.
* Appendix A.1 Cases (`content/99_appendix.tex:40-50`):
  `worstCase_lower_bound_case_le`, `worstCase_lower_bound_case_gt`.
* Section 3 Tables 1–3 & p. 7 (`content/03_results.tex:27-76`):
  `performanceRatio_real_eq_one_of_ge`, `performanceRatio_real_diagonal_eq_one`,
  `dpSuboptimal_m2_witness`, `performanceRatio_dpSuboptimal_m2_tendsto_two_thirds`,
  `chainScaling_opt_ratio_tendsto_one_div`, `composableChain_scaling_tendsto_one_div`.
-/

public section

namespace Papers.arxiv_2505_06056

open scoped BigOperators

/-! ### 1. Performance Ratio $\mathcal{C}^{(m)}$ and Worst-Case Bound $\mathcal{C}_{WC}^{(m)}$ -/

/-- The performance ratio $\mathcal{C}^{(m)} = \mathrm{fma}_{\mathrm{opt}}^{(m)} /
\mathrm{fma}_{\mathrm{DP}}^{(m)}$ (Section 3 Eq. (3.1) and Appendix A.1). -/
@[expose] noncomputable def performanceRatio (fma_opt fma_DP : ℝ) : ℝ :=
  fma_opt / fma_DP

theorem performanceRatio_def (fma_opt fma_DP : ℝ) :
    performanceRatio fma_opt fma_DP = fma_opt / fma_DP :=
  rfl

/-- Since $\mathrm{fma}_{\mathrm{opt}}^{(m)} \le \mathrm{fma}_{\mathrm{DP}}^{(m)}$ and
$\mathrm{fma}_{\mathrm{DP}}^{(m)} > 0$, we have $\mathcal{C}^{(m)} \le 1$ (Section 3 Eq. (3.1)). -/
theorem performanceRatio_le_one {fma_opt fma_DP : ℝ}
    (hDP : 0 < fma_DP) (hle : fma_opt ≤ fma_DP) :
    performanceRatio fma_opt fma_DP ≤ 1 :=
  div_le_one_of_le₀ hle (le_of_lt hDP)

/-- Positivity of `performanceRatio` when both numerator and denominator are positive. -/
theorem performanceRatio_pos {fma_opt fma_DP : ℝ}
    (hopt : 0 < fma_opt) (hDP : 0 < fma_DP) :
    0 < performanceRatio fma_opt fma_DP :=
  div_pos hopt hDP

@[simp, grind =]
theorem performanceRatio_self {fma_DP : ℝ} (hDP : fma_DP ≠ 0) :
    performanceRatio fma_DP fma_DP = 1 :=
  div_self hDP

theorem performanceRatio_mono_left {fma_opt₁ fma_opt₂ fma_DP : ℝ}
    (hDP : 0 ≤ fma_DP) (hle : fma_opt₁ ≤ fma_opt₂) :
    performanceRatio fma_opt₁ fma_DP ≤ performanceRatio fma_opt₂ fma_DP :=
  div_le_div_of_nonneg_right hle hDP

theorem performanceRatio_strictMono_left {fma_opt₁ fma_opt₂ fma_DP : ℝ}
    (hDP : 0 < fma_DP) (hlt : fma_opt₁ < fma_opt₂) :
    performanceRatio fma_opt₁ fma_DP < performanceRatio fma_opt₂ fma_DP :=
  div_lt_div_of_pos_right hlt hDP

theorem performanceRatio_anti_right {fma_opt fma_DP₁ fma_DP₂ : ℝ}
    (hopt : 0 ≤ fma_opt) (hDP₁ : 0 < fma_DP₁) (hle : fma_DP₁ ≤ fma_DP₂) :
    performanceRatio fma_opt fma_DP₂ ≤ performanceRatio fma_opt fma_DP₁ :=
  div_le_div_of_nonneg_left hopt hDP₁ hle

/-- The exact performance ratio $\mathcal{C}^{(m)} = \frac{\mathrm{fma}_{\mathrm{opt}}^{(m)}}
{\mathrm{fma}_{\mathrm{DP}}^{(m)}}$ evaluated on the real global optimal makespan `fmaOpt` and
the scheduled DP makespan `fmaScheduledLimitedMemory` (Section 3 Eq. (3.1)). -/
@[expose] noncomputable def actualPerformanceRatio (n m_dim E : ℕ → ℕ) (Mbar m j i : ℕ) : ℝ :=
  (fmaOpt n m_dim E Mbar m j i : ℝ) /
    (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ)

theorem actualPerformanceRatio_def (n m_dim E : ℕ → ℕ) (Mbar m j i : ℕ) :
    actualPerformanceRatio n m_dim E Mbar m j i =
      (fmaOpt n m_dim E Mbar m j i : ℝ) /
        (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) :=
  rfl

theorem actualPerformanceRatio_eq_performanceRatio (n m_dim E : ℕ → ℕ) (Mbar m j i : ℕ) :
    actualPerformanceRatio n m_dim E Mbar m j i =
      performanceRatio (fmaOpt n m_dim E Mbar m j i : ℝ)
        (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) :=
  rfl

/-- **Section 3 Eq. (3.1)**: For any subchain $i \le j$, any machine count $m \ge 1$, and
positive dimensions and edge counts on $[i, j]$, the DP performance ratio satisfies
$\mathcal{C}^{(m)} \le 1$. -/
theorem performanceRatio_real_le_one {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : 1 ≤ m)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    actualPerformanceRatio n m_dim E Mbar m j i ≤ 1 := by
  rw [actualPerformanceRatio_eq_performanceRatio]
  have hDP_pos : (0 : ℝ) < (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) := by
    exact_mod_cast fmaScheduledLimitedMemory_pos Mbar m hij hpos
  have hle : (fmaOpt n m_dim E Mbar m j i : ℝ) ≤
      (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) := by
    exact_mod_cast fmaOpt_le_fmaDP n m_dim E Mbar hij hm
  exact performanceRatio_le_one hDP_pos hle

/-- Positivity of $\mathcal{C}^{(m)}$ on real `fmaOpt` and `fmaScheduledLimitedMemory`. -/
theorem performanceRatio_real_pos {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : 1 ≤ m)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    0 < actualPerformanceRatio n m_dim E Mbar m j i := by
  rw [actualPerformanceRatio_eq_performanceRatio]
  have hopt_pos : (0 : ℝ) < (fmaOpt n m_dim E Mbar m j i : ℝ) := by
    exact_mod_cast fmaOpt_pos Mbar hij hm hpos
  have hDP_pos : (0 : ℝ) < (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) := by
    exact_mod_cast fmaScheduledLimitedMemory_pos Mbar m hij hpos
  exact performanceRatio_pos hopt_pos hDP_pos

/-- The theoretical worst-case lower bound $\mathcal{C}_{WC}^{(m)} = \frac{1}{\min(m, m^*)}$
(Section 3 Eq. (3.2) and Appendix A.1 Eq. (A.5)). -/
@[expose] noncomputable def worstCaseBound (m m_star : ℕ) : ℝ :=
  1 / (min m m_star : ℝ)

theorem worstCaseBound_def (m m_star : ℕ) :
    worstCaseBound m m_star = 1 / (min m m_star : ℝ) :=
  rfl

theorem worstCaseBound_comm (m m_star : ℕ) :
    worstCaseBound m m_star = worstCaseBound m_star m := by
  simp [worstCaseBound, min_comm]

theorem worstCaseBound_of_le {m m_star : ℕ} (h : m ≤ m_star) :
    worstCaseBound m m_star = 1 / (m : ℝ) := by
  unfold worstCaseBound
  rw [min_eq_left (Nat.cast_le.mpr h)]

theorem worstCaseBound_of_ge {m m_star : ℕ} (h : m_star ≤ m) :
    worstCaseBound m m_star = 1 / (m_star : ℝ) := by
  unfold worstCaseBound
  rw [min_eq_right (Nat.cast_le.mpr h)]

theorem worstCaseBound_of_gt {m m_star : ℕ} (h : m_star < m) :
    worstCaseBound m m_star = 1 / (m_star : ℝ) :=
  worstCaseBound_of_ge (le_of_lt h)

theorem worstCaseBound_pos {m m_star : ℕ} (hm : 0 < m) (hms : 0 < m_star) :
    0 < worstCaseBound m m_star := by
  unfold worstCaseBound
  rw [← Nat.cast_min]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (lt_min hm hms))

theorem worstCaseBound_lt_one {m m_star : ℕ} (hm : 1 < m) (hms : 1 < m_star) :
    worstCaseBound m m_star < 1 := by
  unfold worstCaseBound
  rw [← Nat.cast_min]
  have hmin : 1 < min m m_star := lt_min hm hms
  have hmin_real : (1 : ℝ) < ((min m m_star : ℕ) : ℝ) := by exact_mod_cast hmin
  exact (div_lt_one (by linarith)).mpr hmin_real

theorem one_div_le_worstCaseBound_of_le {m m_star q : ℕ}
    (hm : 0 < m) (hms : 0 < m_star) (hq : m_star ≤ q) :
    1 / (q : ℝ) ≤ worstCaseBound m m_star := by
  unfold worstCaseBound
  rw [← Nat.cast_min]
  have hmin_pos : (0 : ℝ) < ((min m m_star : ℕ) : ℝ) := by exact_mod_cast lt_min hm hms
  have hmin_le : ((min m m_star : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast le_trans (Nat.min_le_right m m_star) hq
  exact one_div_le_one_div_of_le hmin_pos hmin_le

/-- Since $m^* = \mathrm{usefulMachines} \le j - i + 1 = q$, we have
$\frac{1}{q} \le \mathcal{C}_{WC}^{(m)}$ for every $m \ge 1$ and $i \le j$. -/
theorem one_div_chainLength_le_worstCaseBound {n m_dim E : ℕ → ℕ} (Mbar : ℕ)
    {m j i : ℕ} (hm : 0 < m) (hij : i ≤ j) :
    1 / ((j - i + 1 : ℕ) : ℝ) ≤
      worstCaseBound m (usefulMachines n m_dim E Mbar j i) :=
  one_div_le_worstCaseBound_of_le hm (one_le_usefulMachines n m_dim E Mbar hij)
    (usefulMachines_le_chainLength n m_dim E Mbar hij)

/-! ### 2. Appendix A.1 Two-Case Derivation and Eq. (A.5) on Real `fmaOpt` & `fmaDP` -/

/-- **Appendix A.1 Worst-Case Derivation — Case $m \le m^*$** (`content/99_appendix.tex:41-44`):
$$\mathcal{C}^{(m)} = \frac{\mathrm{fma}_{\mathrm{opt}}^{(m)}}{\mathrm{fma}_{\mathrm{DP}}^{(m)}}
  \ge \frac{\mathrm{fma}_{\mathrm{opt}}^{(m)}}{\mathrm{fma}_{\mathrm{DP}}^{(1)}}
  > \frac{\frac{1}{m} \mathrm{fma}_{\mathrm{opt}}^{(1)}}{\mathrm{fma}_{\mathrm{DP}}^{(1)}}
  = \frac{1}{m} = \mathcal{C}_{WC}^{(m)},$$
proved directly against `fmaOpt`, `fmaScheduledLimitedMemory`, and `usefulMachines`. -/
theorem worstCase_lower_bound_case_le {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {m j i : ℕ}
    (hm : 1 < m) (hms : m ≤ usefulMachines n m_dim E Mbar j i) (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    (fmaOpt n m_dim E Mbar m j i : ℝ) /
        (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ≤
        actualPerformanceRatio n m_dim E Mbar m j i ∧
      ((1 / (m : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) <
        (fmaOpt n m_dim E Mbar m j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ∧
      ((1 / (m : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) = 1 / (m : ℝ) ∧
      1 / (m : ℝ) < actualPerformanceRatio n m_dim E Mbar m j i ∧
      worstCaseBound m (usefulMachines n m_dim E Mbar j i) <
        actualPerformanceRatio n m_dim E Mbar m j i := by
  have hm1 : 1 ≤ m := by omega
  have hDP_m_pos : (0 : ℝ) < (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) := by
    exact_mod_cast fmaScheduledLimitedMemory_pos Mbar m hij hpos
  have hDP_1_pos : (0 : ℝ) < (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := by
    exact_mod_cast fmaScheduledLimitedMemory_pos Mbar 1 hij hpos
  have hopt_m_nonneg : (0 : ℝ) ≤ (fmaOpt n m_dim E Mbar m j i : ℝ) := Nat.cast_nonneg _
  have hobs1 : (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) ≤
      (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := by
    exact_mod_cast obs1_dp_le_serial n m_dim E Mbar hm1 j i
  have hobs2 : (1 / (m : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ) <
      (fmaOpt n m_dim E Mbar m j i : ℝ) :=
    obs2_fmaOpt_gt_one_div Mbar hm hij hpos
  have hobs3 : (fmaOpt n m_dim E Mbar 1 j i : ℝ) =
      (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := by
    exact_mod_cast fmaOpt_one_eq_fmaDP_one n m_dim E Mbar hij
  have hstep1 :
      (fmaOpt n m_dim E Mbar m j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ≤
        actualPerformanceRatio n m_dim E Mbar m j i := by
    rw [actualPerformanceRatio_def]
    exact div_le_div_of_nonneg_left hopt_m_nonneg hDP_m_pos hobs1
  have hstep2 :
      ((1 / (m : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) <
        (fmaOpt n m_dim E Mbar m j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) :=
    div_lt_div_of_pos_right hobs2 hDP_1_pos
  have hstep3 :
      ((1 / (m : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) = 1 / (m : ℝ) := by
    rw [hobs3]
    exact mul_div_cancel_right₀ (1 / (m : ℝ)) (ne_of_gt hDP_1_pos)
  have hstep4 : 1 / (m : ℝ) < actualPerformanceRatio n m_dim E Mbar m j i := by
    calc
      1 / (m : ℝ) = ((1 / (m : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := hstep3.symm
      _ < (fmaOpt n m_dim E Mbar m j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := hstep2
      _ ≤ actualPerformanceRatio n m_dim E Mbar m j i := hstep1
  have hstep5 :
      worstCaseBound m (usefulMachines n m_dim E Mbar j i) <
        actualPerformanceRatio n m_dim E Mbar m j i := by
    rwa [worstCaseBound_of_le hms]
  exact ⟨hstep1, hstep2, hstep3, hstep4, hstep5⟩

/-- **Appendix A.1 Worst-Case Derivation — Case $m > m^*$** (`content/99_appendix.tex:46-49`):
$$\mathcal{C}^{(m)} = \frac{\mathrm{fma}_{\mathrm{opt}}^{(m)}}{\mathrm{fma}_{\mathrm{DP}}^{(m)}}
  \ge \frac{\mathrm{fma}_{\mathrm{opt}}^{(m)}}{\mathrm{fma}_{\mathrm{DP}}^{(1)}}
  \ge \frac{\mathrm{fma}_{\mathrm{opt}}^{(m^*)}}{\mathrm{fma}_{\mathrm{DP}}^{(1)}}
  > \frac{\frac{1}{m^*} \mathrm{fma}_{\mathrm{opt}}^{(1)}}{\mathrm{fma}_{\mathrm{DP}}^{(1)}}
  = \frac{1}{m^*} = \mathcal{C}_{WC}^{(m)},$$
proved directly against `fmaOpt`, `fmaScheduledLimitedMemory`, and `usefulMachines`. -/
theorem worstCase_lower_bound_case_gt {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {m j i : ℕ}
    (hms : 1 < usefulMachines n m_dim E Mbar j i)
    (hm : usefulMachines n m_dim E Mbar j i < m) (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    (fmaOpt n m_dim E Mbar m j i : ℝ) /
        (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ≤
        actualPerformanceRatio n m_dim E Mbar m j i ∧
      (fmaOpt n m_dim E Mbar (usefulMachines n m_dim E Mbar j i) j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ≤
        (fmaOpt n m_dim E Mbar m j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ∧
      ((1 / ((usefulMachines n m_dim E Mbar j i : ℕ) : ℝ)) *
          (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) <
        (fmaOpt n m_dim E Mbar (usefulMachines n m_dim E Mbar j i) j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ∧
      ((1 / ((usefulMachines n m_dim E Mbar j i : ℕ) : ℝ)) *
          (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) =
        1 / ((usefulMachines n m_dim E Mbar j i : ℕ) : ℝ) ∧
      1 / ((usefulMachines n m_dim E Mbar j i : ℕ) : ℝ) <
        actualPerformanceRatio n m_dim E Mbar m j i ∧
      worstCaseBound m (usefulMachines n m_dim E Mbar j i) <
        actualPerformanceRatio n m_dim E Mbar m j i := by
  set ms := usefulMachines n m_dim E Mbar j i
  have hm1 : 1 ≤ m := by omega
  have hDP_m_pos : (0 : ℝ) < (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) := by
    exact_mod_cast fmaScheduledLimitedMemory_pos Mbar m hij hpos
  have hDP_1_pos : (0 : ℝ) < (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := by
    exact_mod_cast fmaScheduledLimitedMemory_pos Mbar 1 hij hpos
  have hopt_m_nonneg : (0 : ℝ) ≤ (fmaOpt n m_dim E Mbar m j i : ℝ) := Nat.cast_nonneg _
  have hobs1 : (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) ≤
      (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := by
    exact_mod_cast obs1_dp_le_serial n m_dim E Mbar hm1 j i
  have hobs2 : (1 / (ms : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ) <
      (fmaOpt n m_dim E Mbar ms j i : ℝ) :=
    obs2_fmaOpt_gt_one_div Mbar hms hij hpos
  have hobs3 : (fmaOpt n m_dim E Mbar 1 j i : ℝ) =
      (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := by
    exact_mod_cast fmaOpt_one_eq_fmaDP_one n m_dim E Mbar hij
  have hobs4 : (fmaOpt n m_dim E Mbar ms j i : ℝ) ≤ (fmaOpt n m_dim E Mbar m j i : ℝ) := by
    exact_mod_cast obs4_fmaOpt_usefulMachines_le n m_dim E Mbar hij (le_of_lt hm)
  have hstep1 :
      (fmaOpt n m_dim E Mbar m j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ≤
        actualPerformanceRatio n m_dim E Mbar m j i := by
    rw [actualPerformanceRatio_def]
    exact div_le_div_of_nonneg_left hopt_m_nonneg hDP_m_pos hobs1
  have hstep2 :
      (fmaOpt n m_dim E Mbar ms j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) ≤
        (fmaOpt n m_dim E Mbar m j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) :=
    div_le_div_of_nonneg_right hobs4 (le_of_lt hDP_1_pos)
  have hstep3 :
      ((1 / (ms : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) <
        (fmaOpt n m_dim E Mbar ms j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) :=
    div_lt_div_of_pos_right hobs2 hDP_1_pos
  have hstep4 :
      ((1 / (ms : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) = 1 / (ms : ℝ) := by
    rw [hobs3]
    exact mul_div_cancel_right₀ (1 / (ms : ℝ)) (ne_of_gt hDP_1_pos)
  have hstep5 : 1 / (ms : ℝ) < actualPerformanceRatio n m_dim E Mbar m j i := by
    calc
      1 / (ms : ℝ) = ((1 / (ms : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ)) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := hstep4.symm
      _ < (fmaOpt n m_dim E Mbar ms j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := hstep3
      _ ≤ (fmaOpt n m_dim E Mbar m j i : ℝ) /
          (fmaScheduledLimitedMemory n m_dim E Mbar 1 j i : ℝ) := hstep2
      _ ≤ actualPerformanceRatio n m_dim E Mbar m j i := hstep1
  have hstep6 : worstCaseBound m ms < actualPerformanceRatio n m_dim E Mbar m j i := by
    rwa [worstCaseBound_of_gt hm]
  exact ⟨hstep1, hstep2, hstep3, hstep4, hstep5, hstep6⟩

/-- **Combined Worst-Case Lower Bound Theorem (Section 3 Eq. (3.2), Appendix A.1 Eq. (A.5))**:
For any subchain $i \le j$, any machine count $m > 1$, and positive dimensions and edge counts on
$[i, j]$ with $1 < m^* = \mathrm{usefulMachines}$,
$$\mathcal{C}_{WC}^{(m)} = \frac{1}{\min(m, m^*)} < \mathcal{C}^{(m)}.$$ -/
theorem worstCaseBound_lt_performanceRatio {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {m j i : ℕ}
    (hm : 1 < m) (hms : 1 < usefulMachines n m_dim E Mbar j i) (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    worstCaseBound m (usefulMachines n m_dim E Mbar j i) <
      actualPerformanceRatio n m_dim E Mbar m j i := by
  by_cases hle : m ≤ usefulMachines n m_dim E Mbar j i
  · exact (worstCase_lower_bound_case_le Mbar hm hle hij hpos).2.2.2.2
  · exact (worstCase_lower_bound_case_gt Mbar hms (not_le.mp hle) hij hpos).2.2.2.2.2

/-- **Chain-Length & Non-Trivial Parallelism Worst-Case Bound (Appendix A.1 Eqs. (A.4)–(A.5))**:
Whenever unlimited parallelism strictly improves on the sequential DP optimum
(`fmaInftyLimitedMemory < fmaLimitedMemory`), we automatically have $1 < m^* \le q$ and
$$\frac{1}{q} \le \mathcal{C}_{WC}^{(m)} < \mathcal{C}^{(m)} \le 1.$$ -/
theorem worstCaseBound_lt_performanceRatio_of_infty_lt_serial {n m_dim E : ℕ → ℕ} (Mbar : ℕ)
    {m j i : ℕ} (hm : 1 < m) (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν)
    (hlt : fmaInftyLimitedMemory n m_dim E Mbar j i < fmaLimitedMemory n m_dim E Mbar j i) :
    1 / ((j - i + 1 : ℕ) : ℝ) ≤ worstCaseBound m (usefulMachines n m_dim E Mbar j i) ∧
      worstCaseBound m (usefulMachines n m_dim E Mbar j i) <
        actualPerformanceRatio n m_dim E Mbar m j i ∧
      actualPerformanceRatio n m_dim E Mbar m j i ≤ 1 := by
  have hms : 1 < usefulMachines n m_dim E Mbar j i :=
    one_lt_usefulMachines_of_infty_lt_serial n m_dim E Mbar hij hlt
  exact ⟨one_div_chainLength_le_worstCaseBound Mbar (by omega) hij,
    worstCaseBound_lt_performanceRatio Mbar hm hms hij hpos,
    performanceRatio_real_le_one Mbar hij (by omega) hpos⟩

/-- **Joint Non-Vacuity Witness for Appendix A.1 Eq. (A.5)**:
On the 2-Jacobian chain `(n = 1, m_dim = 1, E = 10, Mbar = 100, i = 1, j = 2)`,
`fmaLimitedMemory = 20`, `fmaInftyLimitedMemory = 11`, `usefulMachines = 2`, and therefore all
hypotheses of `worstCaseBound_lt_performanceRatio` hold simultaneously for every $m > 1$. -/
theorem worstCase_nonvacuity_witness (m : ℕ) (hm : 1 < m) :
    let n : ℕ → ℕ := fun _ ↦ 1
    let m_dim : ℕ → ℕ := fun _ ↦ 1
    let E : ℕ → ℕ := fun _ ↦ 10
    fmaLimitedMemory n m_dim E 100 2 1 = 20 ∧
      fmaInftyLimitedMemory n m_dim E 100 2 1 = 11 ∧
      usefulMachines n m_dim E 100 2 1 = 2 ∧
      worstCaseBound m (usefulMachines n m_dim E 100 2 1) <
        actualPerformanceRatio n m_dim E 100 m 2 1 := by
  intro n m_dim E
  have hpos : ∀ ν ∈ Finset.Icc 1 2, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν := fun _ _ ↦ by
    dsimp [n, m_dim, E]; omega
  have h11 : fmaLimitedMemory n m_dim E 100 1 1 = 10 := by
    rw [fmaLimitedMemory_self]; dsimp [n, m_dim, E]; decide
  have h22 : fmaLimitedMemory n m_dim E 100 2 2 = 10 := by
    rw [fmaLimitedMemory_self]; dsimp [n, m_dim, E]; decide
  have he11 : subchainEdges E 1 1 = 10 := subchainEdges_self E 1
  have he22 : subchainEdges E (1 + 1) 2 = 10 := subchainEdges_self E 2
  have hserial : fmaLimitedMemory n m_dim E 100 2 1 = 20 := by
    rw [fmaLimitedMemory_of_gt n m_dim E 100 (by omega : 1 < 2)]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr (by omega : 1 < 2)) hIco fun k _ ↦ rfl,
      Finset.inf'_singleton]
    simp only [he11, he22, h11, h22, n, m_dim, E]
    decide
  have hinf11 : fmaInftyLimitedMemory n m_dim E 100 1 1 = 10 := by
    rw [fmaInftyLimitedMemory_self]; dsimp [n, m_dim, E]; decide
  have hinf22 : fmaInftyLimitedMemory n m_dim E 100 2 2 = 10 := by
    rw [fmaInftyLimitedMemory_self]; dsimp [n, m_dim, E]; decide
  have hinf : fmaInftyLimitedMemory n m_dim E 100 2 1 = 11 := by
    rw [fmaInftyLimitedMemory_of_gt n m_dim E 100 (by omega : 1 < 2)]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr (by omega : 1 < 2)) hIco fun k _ ↦ rfl,
      Finset.inf'_singleton]
    simp only [he11, he22, hinf11, hinf22, n, m_dim, E]
    decide
  have hlt : fmaInftyLimitedMemory n m_dim E 100 2 1 < fmaLimitedMemory n m_dim E 100 2 1 := by
    omega
  have hms_gt : 1 < usefulMachines n m_dim E 100 2 1 :=
    one_lt_usefulMachines_of_infty_lt_serial n m_dim E 100 (by omega) hlt
  have hms_le : usefulMachines n m_dim E 100 2 1 ≤ 2 := by
    simpa using usefulMachines_le_chainLength n m_dim E 100 (by omega : 1 ≤ 2)
  have hms_eq : usefulMachines n m_dim E 100 2 1 = 2 := by omega
  have hwc := worstCaseBound_lt_performanceRatio 100 hm hms_gt (by omega) hpos
  exact ⟨hserial, hinf, hms_eq, hwc⟩

/-! ### 3. Section 3 Diagonal Optimality ($m \ge q$, Tables 1–3) -/

/-- **Machine Saturation Optimality (Section 2.3 and Section 3 Tables 1–3)**:
When $m \ge j - i + 1 = q$, `fmaOpt` and `fmaScheduledLimitedMemory` coincide, so the real
performance ratio satisfies $\mathcal{C}^{(m)} = 1$. -/
theorem performanceRatio_real_eq_one_of_ge {n m_dim E : ℕ → ℕ} (Mbar : ℕ)
    {m j i : ℕ} (hij : i ≤ j) (hm : j - i + 1 ≤ m)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    actualPerformanceRatio n m_dim E Mbar m j i = 1 := by
  rw [actualPerformanceRatio_def, fmaOpt_eq_fmaDP_of_ge n m_dim E Mbar hij hm]
  have hne : (fmaScheduledLimitedMemory n m_dim E Mbar m j i : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast fmaScheduledLimitedMemory_pos Mbar m hij hpos)
  exact div_self hne

/-- **Diagonal Optimality Theorem ($m = q = j - i + 1$)** (Section 3, Tables 1–3):
When the machine count equals the Jacobian chain length $q = j - i + 1$, the scheduled DP solver
matches the global optimum with $\mathcal{C}^{(q)} = 1$. -/
theorem performanceRatio_real_diagonal_eq_one {n m_dim E : ℕ → ℕ} (Mbar : ℕ)
    {i j : ℕ} (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    actualPerformanceRatio n m_dim E Mbar (j - i + 1) j i = 1 :=
  performanceRatio_real_eq_one_of_ge Mbar hij le_rfl hpos

/-- Dense DP saturation counterpart (`fmaInftyDense` vs `fmaScheduledDense`) for
$m \ge j - i + 1$. -/
theorem performanceRatio_inftyDense_eq_one_of_ge {n m_dim E : ℕ → ℕ}
    {m i j : ℕ} (hij : i ≤ j) (hm : j - i + 1 ≤ m)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    performanceRatio (fmaInftyDense n m_dim E j i : ℝ)
      (fmaScheduledDense n m_dim E m j i : ℝ) = 1 := by
  rw [fmaScheduledDense_eq_fmaInftyDense_of_ge n m_dim E hm]
  have hne : (fmaInftyDense n m_dim E j i : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast fmaInftyDense_pos hij hpos)
  exact performanceRatio_self hne

/-- Matrix-free DP saturation counterpart (`fmaInftyMatrixFree` vs `fmaScheduledMatrixFree`)
for $m \ge j - i + 1$. -/
theorem performanceRatio_inftyMatrixFree_eq_one_of_ge {n m_dim E : ℕ → ℕ}
    {m i j : ℕ} (hij : i ≤ j) (hm : j - i + 1 ≤ m)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    performanceRatio (fmaInftyMatrixFree n m_dim E j i : ℝ)
      (fmaScheduledMatrixFree n m_dim E m j i : ℝ) = 1 := by
  rw [fmaScheduledMatrixFree_eq_fmaInftyMatrixFree_of_ge n m_dim E hm]
  have hne : (fmaInftyMatrixFree n m_dim E j i : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast fmaInftyMatrixFree_pos hij hpos)
  exact performanceRatio_self hne

/-! ### 4. Real DP Suboptimality ($m = 2$, $q = 3$) and Tight $1/m$ Asymptotic Scaling Families -/

/-- Edge-count sequence $[W, 2W, W]$ for the $m = 2$, $q = 3$ DP-suboptimality family. -/
@[expose] def dpSuboptimalEdge (W : ℕ) (k : ℕ) : ℕ :=
  if k = 2 then 2 * W else W

@[simp]
theorem dpSuboptimalEdge_one (W : ℕ) : dpSuboptimalEdge W 1 = W := rfl

@[simp]
theorem dpSuboptimalEdge_two (W : ℕ) : dpSuboptimalEdge W 2 = 2 * W := rfl

@[simp]
theorem dpSuboptimalEdge_three (W : ℕ) : dpSuboptimalEdge W 3 = W := rfl

/-- Explicit 3-Jacobian elimination tree `((accTan 3 * accTan 2) * accTan 1)` on `[1, 3]`,
which allows leaves `1` and `3` to execute together on machine `0` while leaf `2` executes on
machine `1`. -/
@[expose] def dpSuboptimalTree3 : ElimTree 1 3 :=
  .eliMul 1 (le_refl 1) (by decide)
    (.eliMul 2 (le_refl 2) (by decide) (.accTan 3) (.accTan 2))
    (.accTan 1)

theorem dpSuboptimalTree3_numSteps : dpSuboptimalTree3.numSteps = 5 := rfl

theorem dpSuboptimalTree3_isMemoryFeasible (W : ℕ) :
    dpSuboptimalTree3.IsMemoryFeasible (dpSuboptimalEdge W) (4 * W) := by
  simp [dpSuboptimalTree3, ElimTree.isMemoryFeasible_eliMul, ElimTree.isMemoryFeasible_accTan]

private lemma dpSuboptimalTree3_stepCost_val (W : ℕ) :
    ∀ {u : Fin dpSuboptimalTree3.numSteps},
      dpSuboptimalTree3.stepCost (fun _ ↦ 1) (fun _ ↦ 1) (dpSuboptimalEdge W) u =
        if u.1 = 0 then W else if u.1 = 1 then 2 * W else if u.1 = 2 then 1
        else if u.1 = 3 then W else 1 := by
  let n : ℕ → ℕ := fun _ ↦ 1
  let m_dim : ℕ → ℕ := fun _ ↦ 1
  let E := dpSuboptimalEdge W
  let L : ElimTree 2 3 := .eliMul 2 (le_refl 2) (by decide) (.accTan 3) (.accTan 2)
  have hL : L.numSteps = 3 := rfl
  have hT : (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L (.accTan 1)).numSteps = 5 := rfl
  have aux : ∀ v : Fin (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L (.accTan 1)).numSteps,
      (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L (.accTan 1)).stepCost n m_dim E v =
        if v.1 = 0 then W else if v.1 = 1 then 2 * W else if v.1 = 2 then 1
        else if v.1 = 3 then W else 1 := by
    intro v
    have hv5 : v.1 < 5 := hT ▸ v.2
    rcases v with ⟨val, hlt⟩
    interval_cases val
    · have h0 : (⟨0, hlt⟩ : Fin (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L
          (.accTan 1)).numSteps).1 < L.numSteps := by simp [hL]
      have h00 : (⟨0, h0⟩ : Fin L.numSteps).1 < 1 := by simp
      conv_lhs =>
        rw [ElimTree.stepCost_eliMul_left n m_dim E _ _ _ L (.accTan 1) h0,
          ElimTree.stepCost_eliMul_left n m_dim E _ _ _ (.accTan 3) (.accTan 2) h00,
          ElimTree.stepCost_accTan]
      simp [E, n]
    · have h1 : (⟨1, hlt⟩ : Fin (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L
          (.accTan 1)).numSteps).1 < L.numSteps := by simp [hL]
      have h10 : ¬ (⟨1, h1⟩ : Fin L.numSteps).1 < 1 := by simp
      have h11 : (⟨1, h1⟩ : Fin L.numSteps).1 < 1 + 1 := by simp
      conv_lhs =>
        rw [ElimTree.stepCost_eliMul_left n m_dim E _ _ _ L (.accTan 1) h1,
          ElimTree.stepCost_eliMul_right n m_dim E _ _ _ (.accTan 3) (.accTan 2) h10 h11,
          ElimTree.stepCost_accTan]
      simp [E, n]
    · have h2 : (⟨2, hlt⟩ : Fin (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L
          (.accTan 1)).numSteps).1 < L.numSteps := by simp [hL]
      have h2r : (⟨2, h2⟩ : Fin L.numSteps) = L.rootIdx := by
        ext; change 2 = L.rootIdx.1; rw [ElimTree.rootIdx_val, hL]
      conv_lhs =>
        rw [ElimTree.stepCost_eliMul_left n m_dim E _ _ _ L (.accTan 1) h2,
          h2r, ElimTree.stepCost_rootIdx, ElimTree.rootStepCost_eliMul]
      simp [m_dim, n]
    · have h30 : ¬ (⟨3, hlt⟩ : Fin (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L
          (.accTan 1)).numSteps).1 < L.numSteps := by simp [hL]
      have h31 : (⟨3, hlt⟩ : Fin (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L
          (.accTan 1)).numSteps).1 < L.numSteps + 1 := by simp [hL]
      conv_lhs =>
        rw [ElimTree.stepCost_eliMul_right n m_dim E _ _ _ L (.accTan 1) h30 h31,
          ElimTree.stepCost_accTan]
      simp [E, n]
    · have h4 : (⟨4, hlt⟩ : Fin (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L
          (.accTan 1)).numSteps) =
          (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L (.accTan 1)).rootIdx := by
        ext
        change 4 = (ElimTree.eliMul 1 (le_refl 1) (by decide : 1 < 3) L (.accTan 1)).rootIdx.1
        rw [ElimTree.rootIdx_val, hT]
      conv_lhs => rw [h4, ElimTree.stepCost_rootIdx, ElimTree.rootStepCost_eliMul]
      simp [m_dim, n]
  intro u
  exact aux u

private theorem dpSuboptimalTree3_dep_adj (u v : Fin dpSuboptimalTree3.numSteps)
    (h : dpSuboptimalTree3.depDigraph.Adj u v) :
    (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 1 ∧ v.1 = 2) ∨
      (u.1 = 2 ∧ v.1 = 4) ∨ (u.1 = 3 ∧ v.1 = 4) := by
  rw [ElimTree.depDigraph_adj_iff] at h
  rcases h with ⟨hu, rfl⟩
  have h5 : u.1 < 5 := u.2
  rcases u with ⟨uval, hu_lt⟩
  interval_cases uval
  · left; exact ⟨rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl⟩
  · right; right; left; exact ⟨rfl, rfl⟩
  · right; right; right; exact ⟨rfl, rfl⟩
  · exact absurd (by ext; rfl : (⟨4, hu_lt⟩ : Fin dpSuboptimalTree3.numSteps) =
      dpSuboptimalTree3.rootIdx) hu

private lemma disjoint_Ico_nat_le {a d b d₂ : ℕ} (h : a + d ≤ b) :
    Disjoint (Set.Ico (a : ℝ) ((a : ℝ) + (d : ℝ)))
      (Set.Ico (b : ℝ) ((b : ℝ) + (d₂ : ℝ))) := by
  refine Set.disjoint_left.mpr fun _ hx1 hx2 ↦ ?_
  have hle : (a : ℝ) + (d : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  linarith [hx1.2, hx2.1]

private lemma disjoint_Ico_nat_of_le_or {a d b d₂ : ℕ} (h : a + d ≤ b ∨ b + d₂ ≤ a) :
    Disjoint (Set.Ico (a : ℝ) ((a : ℝ) + (d : ℝ)))
      (Set.Ico (b : ℝ) ((b : ℝ) + (d₂ : ℝ))) :=
  h.elim disjoint_Ico_nat_le fun h' ↦ (disjoint_Ico_nat_le h').symm

private theorem dpSuboptimalTree3_cost_and_makespan (W : ℕ) :
    let n : ℕ → ℕ := fun _ ↦ 1
    let m_dim : ℕ → ℕ := fun _ ↦ 1
    let E := dpSuboptimalEdge W
    ∃ (S : Fin dpSuboptimalTree3.numSteps → ℕ)
      (mach : Fin dpSuboptimalTree3.numSteps → Fin 2),
      IsValidTreeSchedule dpSuboptimalTree3 n m_dim E S mach ∧
        treeScheduleMakespan dpSuboptimalTree3 n m_dim E S = 2 * W + 2 := by
  intro n m_dim E
  let S : Fin dpSuboptimalTree3.numSteps → ℕ := fun u ↦
    if u.1 = 0 then W else if u.1 = 1 then 0 else if u.1 = 2 then 2 * W
    else if u.1 = 3 then 0 else 2 * W + 1
  let mach : Fin dpSuboptimalTree3.numSteps → Fin 2 := fun u ↦ if u.1 = 1 then 1 else 0
  have hprec : Scheduling.RespectsPrecedence dpSuboptimalTree3.depDigraph
      (fun u ↦ (dpSuboptimalTree3.stepCost n m_dim E u : ℝ)) (fun u ↦ (S u : ℝ)) := by
    rw [Scheduling.respectsPrecedence_iff]
    intro u v huv
    rw [dpSuboptimalTree3_stepCost_val]
    rcases dpSuboptimalTree3_dep_adj u v huv with
      ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      simp [S, hu, hv] <;> norm_cast <;> omega
  have hsched : Scheduling.IsParallelSchedule
      (fun u ↦ (dpSuboptimalTree3.stepCost n m_dim E u : ℝ)) (fun u ↦ (S u : ℝ)) mach := by
    rw [Scheduling.isParallelSchedule_iff]
    refine ⟨fun _ ↦ Nat.cast_nonneg _, fun u v huv hmach ↦ ?_⟩
    have hS : (∀ h, S ⟨0, h⟩ = W) ∧ (∀ h, S ⟨2, h⟩ = 2 * W) ∧
        (∀ h, S ⟨3, h⟩ = 0) ∧ (∀ h, S ⟨4, h⟩ = 2 * W + 1) :=
          ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hC : (∀ h, dpSuboptimalTree3.stepCost n m_dim E ⟨0, h⟩ = W) ∧
        (∀ h, dpSuboptimalTree3.stepCost n m_dim E ⟨2, h⟩ = 1) ∧
        (∀ h, dpSuboptimalTree3.stepCost n m_dim E ⟨3, h⟩ = W) ∧
        (∀ h, dpSuboptimalTree3.stepCost n m_dim E ⟨4, h⟩ = 1) :=
      ⟨fun _ ↦ by rw [dpSuboptimalTree3_stepCost_val]; rfl,
        fun _ ↦ by rw [dpSuboptimalTree3_stepCost_val]; rfl,
       fun _ ↦ by rw [dpSuboptimalTree3_stepCost_val]; rfl,
         fun _ ↦ by rw [dpSuboptimalTree3_stepCost_val]; rfl⟩
    have hu5 : u.1 < 5 := u.2; have hv5 : v.1 < 5 := v.2
    rcases u with ⟨uval, hu_lt⟩; rcases v with ⟨vval, hv_lt⟩
    interval_cases uval <;> interval_cases vval
    all_goals try exact absurd (Fin.ext rfl) huv
    all_goals try (have hmv := congrArg Fin.val hmach; simp [mach] at hmv; done)
    all_goals
      refine disjoint_Ico_nat_of_le_or ?_
      simp only [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2]
      omega
  have hvalid : IsValidTreeSchedule dpSuboptimalTree3 n m_dim E S mach := by
    rw [isValidTreeSchedule_iff]
    exact ⟨hprec, hsched⟩
  have hmk : treeScheduleMakespan dpSuboptimalTree3 n m_dim E S = 2 * W + 2 := by
    rw [treeScheduleMakespan_def]
    apply le_antisymm
    · refine Finset.sup_le fun u _ ↦ ?_
      rw [dpSuboptimalTree3_stepCost_val]
      have hu5 : u.1 < 5 := u.2
      rcases u with ⟨uval, _⟩
      interval_cases uval <;> simp [S] <;> omega
    · refine le_trans ?_
        (Finset.le_sup (Finset.mem_univ (⟨4, by decide⟩ : Fin dpSuboptimalTree3.numSteps)))
      rw [dpSuboptimalTree3_stepCost_val]
      simp [S]
  exact ⟨S, mach, hvalid, hmk⟩

private theorem dpSuboptimal_fmaDP2_eq (W : ℕ) (hW : 1 ≤ W) :
    let n : ℕ → ℕ := fun _ ↦ 1
    let m_dim : ℕ → ℕ := fun _ ↦ 1
    let E := dpSuboptimalEdge W
    fmaScheduledLimitedMemory n m_dim E (4 * W) 2 3 1 = 3 * W + 1 := by
  intro n m_dim E
  have h11_1 : fmaScheduledLimitedMemory n m_dim E (4 * W) 1 1 1 = W := by
    rw [fmaScheduledLimitedMemory_self]; dsimp [n, m_dim, E]; split_ifs <;> simp
  have h22_1 : fmaScheduledLimitedMemory n m_dim E (4 * W) 1 2 2 = 2 * W := by
    rw [fmaScheduledLimitedMemory_self]; dsimp [n, m_dim, E]; split_ifs <;> simp
  have h33_1 : fmaScheduledLimitedMemory n m_dim E (4 * W) 1 3 3 = W := by
    rw [fmaScheduledLimitedMemory_self]; dsimp [n, m_dim, E]; split_ifs <;> simp
  have h11_2 : fmaScheduledLimitedMemory n m_dim E (4 * W) 2 1 1 = W := by
    rw [fmaScheduledLimitedMemory_self]; dsimp [n, m_dim, E]; split_ifs <;> simp
  have h22_2 : fmaScheduledLimitedMemory n m_dim E (4 * W) 2 2 2 = 2 * W := by
    rw [fmaScheduledLimitedMemory_self]; dsimp [n, m_dim, E]; split_ifs <;> simp
  have h33_2 : fmaScheduledLimitedMemory n m_dim E (4 * W) 2 3 3 = W := by
    rw [fmaScheduledLimitedMemory_self]; dsimp [n, m_dim, E]; split_ifs <;> simp
  have h11_e : subchainEdges E 1 1 = W := by rw [subchainEdges_self]; rfl
  have h22_e : subchainEdges E 2 2 = 2 * W := by rw [subchainEdges_self]; rfl
  have h33_e : subchainEdges E 3 3 = W := by rw [subchainEdges_self]; rfl
  have h12_e : subchainEdges E 1 2 = 3 * W := by
    rw [← subchainEdges_split E (le_refl 1) (by omega : 1 < 2), h11_e, h22_e]; omega
  have h23_e : subchainEdges E 2 3 = 3 * W := by
    rw [← subchainEdges_split E (le_refl 2) (by omega : 2 < 3), h22_e, h33_e]; omega
  have ht1 : ¬ (1 : ℕ) < 1 := by omega
  have ht2 : (1 : ℕ) < 2 := by omega
  have hIco12 : Finset.Ico 1 2 = {1} := by decide
  have hIco23 : Finset.Ico 2 3 = {2} := by decide
  have hs1 : W ≤ 4 * W := by omega
  have hs2 : 2 * W ≤ 4 * W := by omega
  have hs12 : 3 * W ≤ 4 * W := by omega
  have h21_1 : fmaScheduledLimitedMemory n m_dim E (4 * W) 1 2 1 = 3 * W := by
    rw [fmaScheduledLimitedMemory_of_gt n m_dim E (4 * W) 1 (by omega : 1 < 2),
      Finset.inf'_congr (Finset.nonempty_Ico.mpr ht2) hIco12 fun _ _ ↦ rfl, Finset.inf'_singleton]
    simp only [dite_eq_right ht1, h22_1, h11_1, h11_e, h22_e, ite_eq_left hs1, n, m_dim]
    omega
  have h32_1 : fmaScheduledLimitedMemory n m_dim E (4 * W) 1 3 2 = 3 * W := by
    rw [fmaScheduledLimitedMemory_of_gt n m_dim E (4 * W) 1 (by omega : 2 < 3),
      Finset.inf'_congr (Finset.nonempty_Ico.mpr (by omega : 2 < 3)) hIco23 fun _ _ ↦ rfl,
      Finset.inf'_singleton]
    simp only [dite_eq_right ht1, h33_1, h22_1, h22_e, h33_e, ite_eq_left hs2, n, m_dim]
    omega
  have h21_2 : fmaScheduledLimitedMemory n m_dim E (4 * W) 2 2 1 = 2 * W + 1 := by
    rw [fmaScheduledLimitedMemory_of_gt n m_dim E (4 * W) 2 (by omega : 1 < 2),
      Finset.inf'_congr (Finset.nonempty_Ico.mpr ht2) hIco12 fun _ _ ↦ rfl, Finset.inf'_singleton]
    have hsub : ((Finset.Ico 1 2).inf' (Finset.nonempty_Ico.mpr ht2) fun tstar ↦
        max (fmaScheduledLimitedMemory n m_dim E (4 * W) tstar 2 2)
          (fmaScheduledLimitedMemory n m_dim E (4 * W) (2 - tstar) 1 1)) = 2 * W := by
      rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr ht2) hIco12 fun _ _ ↦ rfl,
        Finset.inf'_singleton, h22_1, h11_1]
      omega
    simp only [dite_eq_left ht2, hsub, h22_2, h11_2, h11_e, h22_e, ite_eq_left hs1, n, m_dim]
    omega
  have h32_2 : fmaScheduledLimitedMemory n m_dim E (4 * W) 2 3 2 = 2 * W + 1 := by
    rw [fmaScheduledLimitedMemory_of_gt n m_dim E (4 * W) 2 (by omega : 2 < 3),
      Finset.inf'_congr (Finset.nonempty_Ico.mpr (by omega : 2 < 3)) hIco23 fun _ _ ↦ rfl,
      Finset.inf'_singleton]
    have hsub : ((Finset.Ico 1 2).inf' (Finset.nonempty_Ico.mpr ht2) fun tstar ↦
        max (fmaScheduledLimitedMemory n m_dim E (4 * W) tstar 3 3)
          (fmaScheduledLimitedMemory n m_dim E (4 * W) (2 - tstar) 2 2)) = 2 * W := by
      rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr ht2) hIco12 fun _ _ ↦ rfl,
        Finset.inf'_singleton, h33_1, h22_1]
      omega
    simp only [dite_eq_left ht2, hsub, h33_2, h22_2, h22_e, h33_e, ite_eq_left hs2, n, m_dim]
    omega
  rw [fmaScheduledLimitedMemory_of_gt n m_dim E (4 * W) 2 (by omega : 1 < 3)]
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr (by omega : 1 < 3)) hIco fun _ _ ↦ rfl,
    Finset.inf'_insert (Finset.singleton_nonempty 2), Finset.inf'_singleton]
  have hinf1 : ((Finset.Ico 1 2).inf' (Finset.nonempty_Ico.mpr ht2) fun tstar ↦
      max (fmaScheduledLimitedMemory n m_dim E (4 * W) tstar 3 2)
        (fmaScheduledLimitedMemory n m_dim E (4 * W) (2 - tstar) 1 1)) = 3 * W := by
    rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr ht2) hIco12 fun _ _ ↦ rfl,
      Finset.inf'_singleton, h32_1, h11_1]
    omega
  have hinf2 : ((Finset.Ico 1 2).inf' (Finset.nonempty_Ico.mpr ht2) fun tstar ↦
      max (fmaScheduledLimitedMemory n m_dim E (4 * W) tstar 3 3)
        (fmaScheduledLimitedMemory n m_dim E (4 * W) (2 - tstar) 2 1)) = 3 * W := by
    rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr ht2) hIco12 fun _ _ ↦ rfl,
      Finset.inf'_singleton, h33_1, h21_1]
    omega
  simp only [dite_eq_left ht2, hinf1, hinf2, h32_2, h11_2, h33_2, h21_2,
    h11_e, h23_e, h12_e, h33_e, ite_eq_left hs1, ite_eq_left hs12, n, m_dim]
  omega

/-- **Parameterized $m = 2$, $q = 3$ DP Suboptimality Bounds** (Section 3, Table 2):
For $W \ge 1$ on edge sequence $[W, 2W, W]$ and unit dimensions ($M \ge 4W$),
$\mathrm{fma}_{\mathrm{DP}}^{(2)} = 3W + 1$, $\mathrm{fma}_{\mathrm{opt}}^{(2)} \le 2W + 2$, and
$\mathcal{C}^{(2)} \le \frac{2W + 2}{3W + 1}$. -/
theorem dpSuboptimal_m2_bounds (W : ℕ) (hW : 1 ≤ W) :
    let n : ℕ → ℕ := fun _ ↦ 1
    let m_dim : ℕ → ℕ := fun _ ↦ 1
    let E := dpSuboptimalEdge W
    fmaScheduledLimitedMemory n m_dim E (4 * W) 2 3 1 = 3 * W + 1 ∧
      fmaOpt n m_dim E (4 * W) 2 3 1 ≤ 2 * W + 2 ∧
      actualPerformanceRatio n m_dim E (4 * W) 2 3 1 ≤
        (2 * (W : ℝ) + 2) / (3 * (W : ℝ) + 1) := by
  intro n m_dim E
  have hdp := dpSuboptimal_fmaDP2_eq W hW
  obtain ⟨S, mach, hvalid, hmk⟩ := dpSuboptimalTree3_cost_and_makespan W
  have hopt : fmaOpt n m_dim E (4 * W) 2 3 1 ≤ 2 * W + 2 := by
    rw [← hmk]
    exact fmaOpt_le_makespan n m_dim E (4 * W) dpSuboptimalTree3
      (dpSuboptimalTree3_isMemoryFeasible W) hvalid
  have hden_pos : (0 : ℝ) < 3 * (W : ℝ) + 1 := by positivity
  have hratio : actualPerformanceRatio n m_dim E (4 * W) 2 3 1 ≤
      (2 * (W : ℝ) + 2) / (3 * (W : ℝ) + 1) := by
    rw [actualPerformanceRatio_def, hdp]
    have hnum : (fmaOpt n m_dim E (4 * W) 2 3 1 : ℝ) ≤ 2 * (W : ℝ) + 2 := by exact_mod_cast hopt
    have hden_eq : ((3 * W + 1 : ℕ) : ℝ) = 3 * (W : ℝ) + 1 := by push_cast; ring
    rw [hden_eq]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
  exact ⟨hdp, hopt, hratio⟩

/-- **Concrete $m = 2$, $q = 3$ DP Suboptimality Witness** ($W = 100$):
$\mathrm{fma}_{\mathrm{DP}}^{(2)} = 301$, $\mathrm{fma}_{\mathrm{opt}}^{(2)} \le 202$, and
$\mathcal{C}^{(2)} < 7 / 10 < 1$. -/
theorem dpSuboptimal_m2_witness :
    let n : ℕ → ℕ := fun _ ↦ 1
    let m_dim : ℕ → ℕ := fun _ ↦ 1
    let E := dpSuboptimalEdge 100
    fmaScheduledLimitedMemory n m_dim E 400 2 3 1 = 301 ∧
      fmaOpt n m_dim E 400 2 3 1 ≤ 202 ∧
      actualPerformanceRatio n m_dim E 400 2 3 1 < (7 : ℝ) / 10 := by
  intro n m_dim E
  obtain ⟨hdp, hopt, hratio⟩ := dpSuboptimal_m2_bounds 100 (by omega)
  refine ⟨by simpa using hdp, by simpa using hopt, lt_of_le_of_lt hratio ?_⟩
  norm_num

/-- **Asymptotic $2/3$ Ratio for the $m = 2$, $q = 3$ DP-Suboptimal Family**:
For every $\varepsilon > 0$, there exists $W_0 \ge 2$ such that for all $W \ge W_0$,
$\frac{1}{2} < \mathcal{C}^{(2)} < \frac{2}{3} + \varepsilon$. -/
theorem performanceRatio_dpSuboptimal_m2_tendsto_two_thirds {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∀ W : ℕ, W₀ ≤ W →
      let n : ℕ → ℕ := fun _ ↦ 1
      let m_dim : ℕ → ℕ := fun _ ↦ 1
      let E := dpSuboptimalEdge W
      (1 : ℝ) / 2 < actualPerformanceRatio n m_dim E (4 * W) 2 3 1 ∧
        actualPerformanceRatio n m_dim E (4 * W) 2 3 1 < (2 : ℝ) / 3 + ε := by
  obtain ⟨W₀, hW₀⟩ := exists_nat_gt ((4 : ℝ) / (9 * ε))
  refine ⟨max 2 W₀, le_max_left _ _, fun W hW ↦ ?_⟩
  intro n m_dim E
  have hW2 : 2 ≤ W := le_trans (le_max_left _ _) hW
  have hW_pos : 1 ≤ W := by omega
  have hpos : ∀ ν ∈ Finset.Icc 1 3, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν := fun ν _ ↦ by
    dsimp [n, m_dim, E, dpSuboptimalEdge]
    split_ifs <;> omega
  have hlt_inf :
      fmaInftyLimitedMemory n m_dim E (4 * W) 3 1 < fmaLimitedMemory n m_dim E (4 * W) 3 1 := by
    have hinf_le : fmaInftyLimitedMemory n m_dim E (4 * W) 3 1 ≤ 3 * W + 1 := by
      rw [← fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m_dim E (4 * W)
        (by omega : 3 - 1 + 1 ≤ 2 + 1)]
      exact (fmaScheduledLimitedMemory_anti_threads n m_dim E (4 * W) (by omega)
        (by omega) 3 1).trans_eq (dpSuboptimal_fmaDP2_eq W hW_pos)
    have hser_ge : 4 * W ≤ fmaLimitedMemory n m_dim E (4 * W) 3 1 := by
      have h11_e : subchainEdges E 1 1 = W := by rw [subchainEdges_self]; rfl
      have h22_e : subchainEdges E 2 2 = 2 * W := by rw [subchainEdges_self]; rfl
      have h33_e : subchainEdges E 3 3 = W := by rw [subchainEdges_self]; rfl
      have h12_e : subchainEdges E 1 2 = 3 * W := by
        rw [← subchainEdges_split E (le_refl 1) (by omega : 1 < 2), h11_e, h22_e]; omega
      have h23_e : subchainEdges E 2 3 = 3 * W := by
        rw [← subchainEdges_split E (le_refl 2) (by omega : 2 < 3), h22_e, h33_e]; omega
      have h11 : fmaMatrixFree n m_dim E 1 1 = W := by
        rw [fmaMatrixFree_self]; dsimp [n, m_dim, E]; simp
      have h22 : fmaMatrixFree n m_dim E 2 2 = 2 * W := by
        rw [fmaMatrixFree_self]; dsimp [n, m_dim, E]; simp
      have h33 : fmaMatrixFree n m_dim E 3 3 = W := by
        rw [fmaMatrixFree_self]; dsimp [n, m_dim, E]; simp
      have h21 : fmaMatrixFree n m_dim E 2 1 = 3 * W := by
        rw [fmaMatrixFree_of_gt n m_dim E (by omega : 1 < 2)]
        have hIco : Finset.Ico 1 2 = {1} := by decide
        rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr (by omega : 1 < 2)) hIco fun k _ ↦ rfl,
          Finset.inf'_singleton, h22, h11, h11_e, h22_e]
        dsimp [n, m_dim]; omega
      have h32 : fmaMatrixFree n m_dim E 3 2 = 3 * W := by
        rw [fmaMatrixFree_of_gt n m_dim E (by omega : 2 < 3)]
        have hIco : Finset.Ico 2 3 = {2} := by decide
        rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr (by omega : 2 < 3)) hIco fun k _ ↦ rfl,
          Finset.inf'_singleton, h33, h22, h22_e, h33_e]
        dsimp [n, m_dim]; omega
      have h31 : fmaMatrixFree n m_dim E 3 1 = 4 * W := by
        rw [fmaMatrixFree_of_gt n m_dim E (by omega : 1 < 3)]
        have hIco : Finset.Ico 1 3 = {1, 2} := by decide
        rw [Finset.inf'_congr (Finset.nonempty_Ico.mpr (by omega : 1 < 3)) hIco fun k _ ↦ rfl,
          Finset.inf'_insert (Finset.singleton_nonempty 2), Finset.inf'_singleton,
          h32, h11, h33, h21, h12_e, h23_e, h11_e, h33_e]
        dsimp [n, m_dim]; omega
      exact h31 ▸ fmaMatrixFree_le_fmaLimitedMemory n m_dim E (4 * W) 3 1
    omega
  have hms_gt : 1 < usefulMachines n m_dim E (4 * W) 3 1 :=
    one_lt_usefulMachines_of_infty_lt_serial n m_dim E (4 * W) (by omega) hlt_inf
  have hms_le : usefulMachines n m_dim E (4 * W) 3 1 ≤ 3 := by
    simpa using usefulMachines_le_chainLength n m_dim E (4 * W) (by omega : 1 ≤ 3)
  have hwc := worstCaseBound_lt_performanceRatio (4 * W) (by omega : 1 < 2) hms_gt (by omega) hpos
  have hms_cases : 2 ≤ usefulMachines n m_dim E (4 * W) 3 1 := by omega
  have hhalf : (1 : ℝ) / 2 < actualPerformanceRatio n m_dim E (4 * W) 2 3 1 := by
    rwa [worstCaseBound_of_le hms_cases] at hwc
  obtain ⟨_, _, hratio⟩ := dpSuboptimal_m2_bounds W hW_pos
  have hW_real : (4 : ℝ) / (9 * ε) < (W : ℝ) :=
    lt_of_lt_of_le hW₀ (by exact_mod_cast le_trans (le_max_right 2 W₀) hW)
  have hbound : (2 * (W : ℝ) + 2) / (3 * (W : ℝ) + 1) < (2 : ℝ) / 3 + ε := by
    have hden_pos : (0 : ℝ) < 3 * (W : ℝ) + 1 := by positivity
    have hmul : (4 : ℝ) < (W : ℝ) * (9 * ε) := (div_lt_iff₀ (by positivity)).mp hW_real
    rw [div_lt_iff₀ hden_pos]
    have hW_nonneg : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
    nlinarith
  exact ⟨hhalf, lt_of_le_of_lt hratio hbound⟩

/-! ### 5. Composable Euclidean Chain and Tight $1/m$ Asymptotic Scaling Limit -/

/-- Left-comb binary multiplication elimination tree on `[1, k + 1]` combining elemental tangent
accumulations `(accTan (k + 1) * (... * accTan 1))`. -/
@[expose] def leftCombMulTree : (k : ℕ) → ElimTree 1 (k + 1)
  | 0 => .accTan 1
  | k + 1 => .eliMul (k + 1) (by omega) (by omega) (.accTan (k + 2)) (leftCombMulTree k)

theorem leftCombMulTree_zero : leftCombMulTree 0 = .accTan 1 := rfl

theorem leftCombMulTree_succ (k : ℕ) :
    leftCombMulTree (k + 1) =
      .eliMul (k + 1) (by omega) (by omega) (.accTan (k + 2)) (leftCombMulTree k) := rfl

@[simp]
theorem leftCombMulTree_numSteps (k : ℕ) : (leftCombMulTree k).numSteps = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [leftCombMulTree_succ, ElimTree.numSteps_eliMul, ElimTree.numSteps_accTan, ih]
    omega

theorem leftCombMulTree_isMemoryFeasible (E : ℕ → ℕ) (Mbar k : ℕ) :
    (leftCombMulTree k).IsMemoryFeasible E Mbar := by
  induction k with
  | zero => exact ElimTree.isMemoryFeasible_accTan E Mbar 1
  | succ k ih =>
    rw [leftCombMulTree_succ, ElimTree.isMemoryFeasible_eliMul]
    exact ⟨ElimTree.isMemoryFeasible_accTan E Mbar (k + 2), ih⟩

theorem leftCombMulTree_rootStepCost (n m_dim E : ℕ → ℕ) :
    ∀ k : ℕ, (leftCombMulTree (k + 1)).rootStepCost n m_dim E =
      m_dim (k + 2) * m_dim (k + 1) * n 1
  | _ => by rw [leftCombMulTree_succ, ElimTree.rootStepCost_eliMul]

theorem leftCombMulTree_seqCost (W : ℕ) :
    ∀ k : ℕ, (leftCombMulTree k).seqCost (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) =
      (k + 1) * W + k
  | 0 => by simp [leftCombMulTree_zero, ElimTree.seqCost_accTan]
  | k + 1 => by
    rw [leftCombMulTree_succ, ElimTree.seqCost_eliMul, ElimTree.seqCost_accTan,
      leftCombMulTree_seqCost W k]
    ring

private lemma rootIdx_eq_last {i j : ℕ} (T : ElimTree i j) {u : Fin T.numSteps}
    (hu : T.numSteps - 1 ≤ u.1) : u = T.rootIdx := by
  ext
  have h2 := u.2
  rw [ElimTree.rootIdx_val]
  omega

private theorem leftCombMulTree_exists_valid_schedule (W : ℕ) :
    ∀ k : ℕ, ∃ (S : Fin (leftCombMulTree k).numSteps → ℕ)
      (mach : Fin (leftCombMulTree k).numSteps → Fin (k + 1)),
      IsValidTreeSchedule (leftCombMulTree k) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) S mach ∧
        treeScheduleMakespan (leftCombMulTree k) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) S ≤
          W + k := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, ?_, ?_⟩
    · rw [isValidTreeSchedule_iff, Scheduling.respectsPrecedence_iff,
        Scheduling.isParallelSchedule_iff]
      refine ⟨fun u v huv ↦ ?_, fun _ ↦ Nat.cast_nonneg _, fun u v huv _ ↦ ?_⟩
      · have hlen : (leftCombMulTree 0).numSteps = 1 := rfl
        have hu0 := u.2; have hv0 := v.2
        have huv_eq : u = v := by ext; omega
        subst huv_eq
        exact absurd huv ((ElimTree.depDigraph_isStrictRootedInTree _).1 u)
      · exfalso
        have hlen : (leftCombMulTree 0).numSteps = 1 := rfl
        have hu0 := u.2; have hv0 := v.2
        exact huv (by ext; omega)
    · rw [treeScheduleMakespan_def]
      refine Finset.sup_le fun u _ ↦ ?_
      change 0 + (leftCombMulTree 0).stepCost (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) u ≤ W + 0
      have hcost : ∀ (T : ElimTree 1 1) (v : Fin T.numSteps), T = .accTan 1 →
          T.stepCost (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) v = W := by
        rintro T v rfl
        rw [ElimTree.stepCost_accTan]
        simp
      rw [hcost _ u leftCombMulTree_zero]
      omega
  | succ k ih =>
    obtain ⟨S₀, mach₀, hvalid₀, hmk₀⟩ := ih
    let n : ℕ → ℕ := fun _ ↦ 1
    let m_dim : ℕ → ℕ := fun _ ↦ 1
    let E : ℕ → ℕ := fun _ ↦ W
    let L : ElimTree (k + 2) (k + 2) := .accTan (k + 2)
    let T := ElimTree.eliMul (k + 1) (by omega : 1 ≤ k + 1) (by omega : k + 1 < k + 2) L
      (leftCombMulTree k)
    change ∃ (S : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin (k + 2)),
      IsValidTreeSchedule T n m_dim E S mach ∧ treeScheduleMakespan T n m_dim E S ≤ W + (k + 1)
    have hL_num : L.numSteps = 1 := ElimTree.numSteps_accTan (k + 2)
    have hR_pos : 0 < (leftCombMulTree k).numSteps := (leftCombMulTree k).numSteps_pos
    have hT_num : T.numSteps = 1 + (leftCombMulTree k).numSteps + 1 := by
      rw [ElimTree.numSteps_eliMul, hL_num]
    let S : Fin T.numSteps → ℕ := fun u ↦
      if hu0 : u.1 < 1 then 0
      else if huR : u.1 < 1 + (leftCombMulTree k).numSteps then S₀ ⟨u.1 - 1, by omega⟩
      else W + k
    let mach : Fin T.numSteps → Fin (k + 2) := fun u ↦
      if hu0 : u.1 < 1 then Fin.last (k + 1)
      else if huR : u.1 < 1 + (leftCombMulTree k).numSteps then
        (mach₀ ⟨u.1 - 1, by omega⟩).castSucc
      else 0
    have hS_lt1 : ∀ {u : Fin T.numSteps}, u.1 < 1 → S u = 0 := fun hu0 ↦ by
      dsimp only [S]; exact dite_eq_left hu0
    have hS_mid : ∀ {u : Fin T.numSteps} (hu0 : ¬ u.1 < 1)
        (huR : u.1 < 1 + (leftCombMulTree k).numSteps),
        S u = S₀ ⟨u.1 - 1, by omega⟩ := fun hu0 huR ↦ by
      dsimp only [S]; rw [dite_eq_right hu0, dite_eq_left huR]
    have hS_last : ∀ {u : Fin T.numSteps}, ¬ u.1 < 1 →
        ¬ u.1 < 1 + (leftCombMulTree k).numSteps → S u = W + k := fun hu0 huR ↦ by
      dsimp only [S]; rw [dite_eq_right hu0, dite_eq_right huR]
    have hm_lt1 : ∀ {u : Fin T.numSteps}, u.1 < 1 → mach u = Fin.last (k + 1) := fun hu0 ↦ by
      dsimp only [mach]; exact dite_eq_left hu0
    have hm_mid : ∀ {u : Fin T.numSteps} (hu0 : ¬ u.1 < 1)
        (huR : u.1 < 1 + (leftCombMulTree k).numSteps),
        mach u = (mach₀ ⟨u.1 - 1, by omega⟩).castSucc := fun hu0 huR ↦ by
      dsimp only [mach]; rw [dite_eq_right hu0, dite_eq_left huR]
    have hcost_lt1 : ∀ {u : Fin T.numSteps}, u.1 < 1 → T.stepCost n m_dim E u = W := by
      intro u hu0
      have h1 : u.1 < L.numSteps := by omega
      rw [ElimTree.stepCost_eliMul_left n m_dim E (k + 1) (by omega) (by omega) L
        (leftCombMulTree k) h1, ElimTree.stepCost_accTan]
      simp [E, n]
    have hcost_mid : ∀ {u : Fin T.numSteps}, ¬ u.1 < 1 →
        ∀ (huR : u.1 < 1 + (leftCombMulTree k).numSteps),
        T.stepCost n m_dim E u =
          (leftCombMulTree k).stepCost n m_dim E ⟨u.1 - 1, by omega⟩ := by
      intro u hu0 huR
      have h1 : ¬ u.1 < L.numSteps := by omega
      have h2 : u.1 < L.numSteps + (leftCombMulTree k).numSteps := by omega
      rw [ElimTree.stepCost_eliMul_right n m_dim E (k + 1) (by omega) (by omega) L
        (leftCombMulTree k) h1 h2]
      congr 1
    have hcost_last : ∀ {u : Fin T.numSteps}, ¬ u.1 < 1 →
        ¬ u.1 < 1 + (leftCombMulTree k).numSteps → T.stepCost n m_dim E u = 1 := by
      intro u hu0 huR
      have hu_lt := u.2
      have hroot : u = T.rootIdx := rootIdx_eq_last T (by omega)
      subst hroot
      rw [ElimTree.stepCost_rootIdx, ElimTree.rootStepCost_eliMul]
      simp [m_dim, n]
    have hS_root : S T.rootIdx = W + k := by
      have hL0 : ¬ T.rootIdx.1 < 1 := by rw [ElimTree.rootIdx_val]; omega
      have hR0 : ¬ T.rootIdx.1 < 1 + (leftCombMulTree k).numSteps := by
        rw [ElimTree.rootIdx_val]; omega
      exact hS_last hL0 hR0
    have hprec₀ := hvalid₀.respectsPrecedence
    have hsched₀ := hvalid₀.isParallelSchedule
    have hvalid : IsValidTreeSchedule T n m_dim E S mach := by
      rw [isValidTreeSchedule_iff, Scheduling.respectsPrecedence_iff,
        Scheduling.isParallelSchedule_iff]
      refine ⟨?_, fun _ ↦ Nat.cast_nonneg _, ?_⟩
      · intro u v huv
        rw [ElimTree.depDigraph_adj_iff] at huv
        rcases huv with ⟨hu_ne, rfl⟩
        by_cases hu0 : u.1 < 1
        · have hv : T.parentIdx u = T.rootIdx := by
            ext
            have h1 : u.1 < L.numSteps := by omega
            have hL_root : (⟨u.1, h1⟩ : Fin L.numSteps) = L.rootIdx := by
              ext; rw [ElimTree.rootIdx_val]; omega
            rw [ElimTree.parentIdx_eliMul_left_val (k + 1) (by omega) (by omega) L
                (leftCombMulTree k) u h1, ite_eq_left hL_root, ElimTree.rootIdx_val, hT_num]
            omega
          change (S u : ℝ) + (T.stepCost n m_dim E u : ℝ) ≤ (S (T.parentIdx u) : ℝ)
          rw [hv, hS_lt1 hu0, hS_root, hcost_lt1 hu0]
          norm_cast
          omega
        · by_cases huR : u.1 < 1 + (leftCombMulTree k).numSteps
          · let u' : Fin (leftCombMulTree k).numSteps := ⟨u.1 - 1, by omega⟩
            have h1 : ¬ u.1 < L.numSteps := by omega
            have h2 : u.1 < L.numSteps + (leftCombMulTree k).numSteps := by omega
            have hpar : T.parentIdx u =
                if u' = (leftCombMulTree k).rootIdx then T.rootIdx
                else ⟨1 + ((leftCombMulTree k).parentIdx u').1,
                  by have := ((leftCombMulTree k).parentIdx u').2; omega⟩ := by
              ext
              rw [ElimTree.parentIdx_eliMul_right_val (k + 1) (by omega) (by omega) L
                (leftCombMulTree k) u h1 h2]
              have hu'' : (⟨u.1 - L.numSteps, by omega⟩ : Fin (leftCombMulTree k).numSteps) =
                u' := by
                ext; simp [u', hL_num]
              rw [hu'']
              split_ifs <;> simp [hL_num, hT_num]
            change (S u : ℝ) + (T.stepCost n m_dim E u : ℝ) ≤ (S (T.parentIdx u) : ℝ)
            rw [hpar]
            by_cases hur : u' = (leftCombMulTree k).rootIdx
            · rw [ite_eq_left hur, hS_mid hu0 huR, hS_root, hcost_mid hu0 huR]
              exact_mod_cast le_trans
                (le_treeScheduleMakespan (leftCombMulTree k) n m_dim E S₀ u') hmk₀
            · rw [ite_eq_right hur]
              let v' := (leftCombMulTree k).parentIdx u'
              have hadj' : (leftCombMulTree k).depDigraph.Adj u' v' :=
                ((leftCombMulTree k).depDigraph_adj_iff u' v').mpr ⟨hur, rfl⟩
              have hv_prec : S₀ u' + (leftCombMulTree k).stepCost n m_dim E u' ≤ S₀ v' := by
                have hv_real : (S₀ u' : ℝ) +
                    ((leftCombMulTree k).stepCost n m_dim E u' : ℝ) ≤ (S₀ v' : ℝ) :=
                  hprec₀ hadj'
                exact_mod_cast hv_real
              have hv_not0 : ¬ (1 + v'.1) < 1 := by omega
              have hv_ltR : 1 + v'.1 < 1 + (leftCombMulTree k).numSteps := by
                have := v'.2; omega
              have hS_v : S ⟨1 + v'.1, by have := v'.2; omega⟩ = S₀ v' := by
                rw [hS_mid hv_not0 hv_ltR]
                congr 1
                ext
                simp
              rw [hS_mid hu0 huR, hS_v, hcost_mid hu0 huR]
              exact_mod_cast hv_prec
          · exfalso
            have hu_lt := u.2
            exact hu_ne (rootIdx_eq_last T (by omega))
      · intro u v huv hmach
        by_cases hu0 : u.1 < 1 <;> by_cases hv0 : v.1 < 1
        · exfalso; apply huv; ext; omega
        · by_cases hvR : v.1 < 1 + (leftCombMulTree k).numSteps
          · exfalso
            rw [hm_lt1 hu0, hm_mid hv0 hvR] at hmach
            exact Fin.castSucc_ne_last _ hmach.symm
          · rw [hS_lt1 hu0, hS_last hv0 hvR, hcost_lt1 hu0]
            exact disjoint_Ico_nat_le (by omega)
        · by_cases huR : u.1 < 1 + (leftCombMulTree k).numSteps
          · exfalso
            rw [hm_mid hu0 huR, hm_lt1 hv0] at hmach
            exact Fin.castSucc_ne_last _ hmach
          · rw [hS_last hu0 huR, hS_lt1 hv0, hcost_lt1 hv0]
            exact (disjoint_Ico_nat_le (by omega)).symm
        · by_cases huR : u.1 < 1 + (leftCombMulTree k).numSteps <;>
            by_cases hvR : v.1 < 1 + (leftCombMulTree k).numSteps
          · let u' : Fin (leftCombMulTree k).numSteps := ⟨u.1 - 1, by omega⟩
            let v' : Fin (leftCombMulTree k).numSteps := ⟨v.1 - 1, by omega⟩
            have huv' : u' ≠ v' := by
              intro h; apply huv; ext
              have := congrArg Fin.val h; dsimp [u', v'] at this; omega
            have hmach' : mach₀ u' = mach₀ v' := by
              rw [hm_mid hu0 huR, hm_mid hv0 hvR] at hmach
              exact Fin.castSucc_inj.mp hmach
            rw [hS_mid hu0 huR, hS_mid hv0 hvR, hcost_mid hu0 huR, hcost_mid hv0 hvR]
            exact (Scheduling.isParallelSchedule_iff.mp hsched₀).2 u' v' huv' hmach'
          · rw [hS_mid hu0 huR, hS_last hv0 hvR, hcost_mid hu0 huR]
            exact disjoint_Ico_nat_le
              (le_trans (le_treeScheduleMakespan (leftCombMulTree k) n m_dim E S₀ _) hmk₀)
          · rw [hS_last hu0 huR, hS_mid hv0 hvR, hcost_mid hv0 hvR]
            exact (disjoint_Ico_nat_le
              (le_trans (le_treeScheduleMakespan (leftCombMulTree k) n m_dim E S₀ _) hmk₀)).symm
          · exfalso; apply huv
            have hu_lt := u.2; have hv_lt := v.2
            exact (rootIdx_eq_last T (by omega)).trans (rootIdx_eq_last T (by omega)).symm
    have hmk : treeScheduleMakespan T n m_dim E S ≤ W + (k + 1) := by
      rw [treeScheduleMakespan_def]
      refine Finset.sup_le fun u _ ↦ ?_
      by_cases hu0 : u.1 < 1
      · rw [hS_lt1 hu0, hcost_lt1 hu0]; omega
      · by_cases huR : u.1 < 1 + (leftCombMulTree k).numSteps
        · rw [hS_mid hu0 huR, hcost_mid hu0 huR]
          exact le_trans (le_treeScheduleMakespan (leftCombMulTree k) n m_dim E S₀ _)
            (le_trans hmk₀ (by omega))
        · rw [hS_last hu0 huR, hcost_last hu0 huR]; omega
    exact ⟨S, mach, hvalid, hmk⟩

private theorem subchainEdges_const (W a b : ℕ) :
    subchainEdges (fun _ ↦ W) a b = (b + 1 - a) * W := by
  rw [subchainEdges_def, Finset.sum_const, Nat.card_Icc, smul_eq_mul]

private theorem fmaLimitedMemory_unit_chain_eq (W : ℕ) (hW : 1 ≤ W) :
    ∀ l i : ℕ, fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 (i + l) i =
      (l + 1) * W := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro i
    cases l with
    | zero =>
      rw [Nat.add_zero, fmaLimitedMemory_self]
      have h0W : 0 < W := by omega
      simp [h0W]
    | succ l =>
      have hlt : i < i + (l + 1) := by omega
      rw [fmaLimitedMemory_of_gt (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 hlt]
      have hmin_ge :
          (l + 2) * W ≤
            (Finset.Ico i (i + (l + 1))).inf' (Finset.nonempty_Ico.mpr hlt) fun k ↦
              lmStep 0 1 1 1 (subchainEdges (fun _ ↦ W) i k)
                (subchainEdges (fun _ ↦ W) (k + 1) (i + (l + 1)))
                (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 (i + (l + 1)) (k + 1))
                (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 k i) := by
        rw [Finset.le_inf'_iff]
        intro k hk
        rw [Finset.mem_Ico] at hk
        set l₁ := k - i
        set l₂ := i + (l + 1) - (k + 1)
        have hk_eq : k = i + l₁ := by omega
        have hij_eq : i + (l + 1) = (k + 1) + l₂ := by omega
        have hl1_lt : l₁ < l + 1 := by omega
        have hl2_lt : l₂ < l + 1 := by omega
        have ih1 := ih l₁ hl1_lt i
        have ih2 := ih l₂ hl2_lt (k + 1)
        rw [← hk_eq] at ih1
        rw [← hij_eq] at ih2
        have he1 : ¬ subchainEdges (fun _ ↦ W) i k ≤ 0 := by
          have hpos : 0 < subchainEdges (fun _ ↦ W) i k :=
            subchainEdges_pos hk.1 fun _ _ ↦ by omega
          omega
        have he2 : subchainEdges (fun _ ↦ W) (k + 1) (i + (l + 1)) = (l₂ + 1) * W := by
          rw [subchainEdges_const W (k + 1) (i + (l + 1))]
          have hcard : i + (l + 1) + 1 - (k + 1) = l₂ + 1 := by omega
          rw [hcard]
        rw [lmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h he1, ih1, ih2, he2]
        have hl_sum : l₁ + l₂ = l := by omega
        have hmul : (l₂ + 1) * W + (l₁ + 1) * W + 1 * 1 * 1 = (l + 2) * W + 1 := by
          calc
            (l₂ + 1) * W + (l₁ + 1) * W + 1 * 1 * 1 = ((l₁ + l₂) + 2) * W + 1 := by ring
            _ = (l + 2) * W + 1 := by rw [hl_sum]
        have htan : (l₁ + 1) * W + 1 * ((l₂ + 1) * W) = (l + 2) * W := by
          calc
            (l₁ + 1) * W + 1 * ((l₂ + 1) * W) = ((l₁ + l₂) + 2) * W := by ring
            _ = (l + 2) * W := by rw [hl_sum]
        omega
      have hmin_le :
          (Finset.Ico i (i + (l + 1))).inf' (Finset.nonempty_Ico.mpr hlt) (fun k ↦
              lmStep 0 1 1 1 (subchainEdges (fun _ ↦ W) i k)
                (subchainEdges (fun _ ↦ W) (k + 1) (i + (l + 1)))
                (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 (i + (l + 1)) (k + 1))
                (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 k i)) ≤
            (l + 2) * W := by
        have hi_mem : i ∈ Finset.Ico i (i + (l + 1)) := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
        refine le_trans (Finset.inf'_le _ hi_mem) ?_
        have ih1 := ih 0 (by omega) i
        have ih2 := ih l (by omega) (i + 1)
        rw [Nat.add_zero] at ih1
        have heq : i + 1 + l = i + (l + 1) := by omega
        rw [heq] at ih2
        have he1 : ¬ subchainEdges (fun _ ↦ W) i i ≤ 0 := by
          rw [subchainEdges_self]; omega
        have he2 : subchainEdges (fun _ ↦ W) (i + 1) (i + (l + 1)) = (l + 1) * W := by
          rw [subchainEdges_const W (i + 1) (i + (l + 1))]
          have hcard : i + (l + 1) + 1 - (i + 1) = l + 1 := by omega
          rw [hcard]
        rw [lmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h he1, ih1, ih2, he2]
        have htan : (0 + 1) * W + 1 * ((l + 1) * W) = (l + 2) * W := by ring
        omega
      have hstep :
          (Finset.Ico i (i + (l + 1))).inf' (Finset.nonempty_Ico.mpr hlt) (fun k ↦
              lmStep 0 1 1 1 (subchainEdges (fun _ ↦ W) i k)
                (subchainEdges (fun _ ↦ W) (k + 1) (i + (l + 1)))
                (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 (i + (l + 1)) (k + 1))
                (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 k i)) =
            (l + 2) * W := le_antisymm hmin_le hmin_ge
      have hfn :
          (fun k ↦
            let mulC :=
              fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 (i + (l + 1)) (k + 1) +
                fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 k i + 1 * 1 * 1
            let tanC :=
              fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 k i +
                1 * subchainEdges (fun _ ↦ W) (k + 1) (i + (l + 1))
            if subchainEdges (fun _ ↦ W) i k ≤ 0 then
              min mulC
                (min (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 (i + (l + 1))
                  (k + 1) + 1 * subchainEdges (fun _ ↦ W) i k) tanC)
            else min mulC tanC) =
          (fun k ↦
            lmStep 0 1 1 1 (subchainEdges (fun _ ↦ W) i k)
              (subchainEdges (fun _ ↦ W) (k + 1) (i + (l + 1)))
              (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 (i + (l + 1)) (k + 1))
              (fmaLimitedMemory (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ W) 0 k i)) := by
        funext k
        rw [lmStep_def]
      rw [hfn, hstep]

/-- **Observation 2 Scaling Tightness on a Real Jacobian Chain Family**:
On the length-$m$ unit-dimension chain (`n = 1, m_dim = 1, E = W, Mbar = 0`), the sequential DP
cost is $\mathrm{fma}_{\mathrm{DP}}^{(1)} = m W$ while the $m$-machine optimal makespan satisfies
$\mathrm{fma}_{\mathrm{opt}}^{(m)} \le W + (m - 1)$, so for every $\varepsilon > 0$ there exists
$W_0 \ge 1$ such that for all $W \ge W_0$,
$$\frac{1}{m} < \frac{\mathrm{fma}_{\mathrm{opt}}^{(m)}}{\mathrm{fma}_{\mathrm{DP}}^{(1)}}
  < \frac{1}{m} + \varepsilon.$$ -/
theorem chainScaling_opt_ratio_tendsto_one_div {m : ℕ} (hm : 1 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W : ℕ, W₀ ≤ W →
      let n : ℕ → ℕ := fun _ ↦ 1
      let m_dim : ℕ → ℕ := fun _ ↦ 1
      let E : ℕ → ℕ := fun _ ↦ W
      (1 : ℝ) / (m : ℝ) <
          (fmaOpt n m_dim E 0 m m 1 : ℝ) / (fmaLimitedMemory n m_dim E 0 m 1 : ℝ) ∧
        (fmaOpt n m_dim E 0 m m 1 : ℝ) / (fmaLimitedMemory n m_dim E 0 m 1 : ℝ) <
          (1 : ℝ) / (m : ℝ) + ε := by
  obtain ⟨W₀, hW₀⟩ := exists_nat_gt (((m : ℝ) - 1) / ((m : ℝ) * ε))
  refine ⟨max 1 W₀, le_max_left _ _, fun W hW ↦ ?_⟩
  intro n m_dim E
  have hW1 : 1 ≤ W := le_trans (le_max_left _ _) hW
  have hm_pos_nat : 1 ≤ m := by omega
  have hpos : ∀ ν ∈ Finset.Icc 1 m, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν := fun _ _ ↦ by
    dsimp [n, m_dim, E]; omega
  have hser : fmaLimitedMemory n m_dim E 0 m 1 = m * W := by
    have hm_eq : 1 + (m - 1) = m := by omega
    have hraw := fmaLimitedMemory_unit_chain_eq W hW1 (m - 1) 1
    rw [hm_eq] at hraw
    simpa [n, m_dim, E, Nat.sub_add_cancel hm_pos_nat] using hraw
  have hopt_gt : (1 : ℝ) / (m : ℝ) <
      (fmaOpt n m_dim E 0 m m 1 : ℝ) / (fmaLimitedMemory n m_dim E 0 m 1 : ℝ) := by
    have hobs2 := obs2_fmaOpt_gt_one_div 0 hm (by omega : 1 ≤ m) hpos
    rw [obs3_fmaOpt_one_eq n m_dim E 0 (by omega : 1 ≤ m)] at hobs2
    have hser_pos : (0 : ℝ) < (fmaLimitedMemory n m_dim E 0 m 1 : ℝ) := by
      exact_mod_cast fmaLimitedMemory_pos 0 (by omega : 1 ≤ m) hpos
    rw [lt_div_iff₀ hser_pos]
    linarith
  obtain ⟨S, mach, hvalid, hmk⟩ := leftCombMulTree_exists_valid_schedule W (m - 1)
  have hm_eq : m - 1 + 1 = m := by omega
  have hopt_le : fmaOpt n m_dim E 0 m m 1 ≤ W + (m - 1) := by
    have hfeas : (leftCombMulTree (m - 1)).IsMemoryFeasible E 0 :=
      leftCombMulTree_isMemoryFeasible E 0 (m - 1)
    have hle := fmaOpt_le_makespan n m_dim E 0 (leftCombMulTree (m - 1)) hfeas hvalid
    have hle' := le_trans hle hmk
    simpa [hm_eq] using hle'
  have hser_pos : (0 : ℝ) < (fmaLimitedMemory n m_dim E 0 m 1 : ℝ) := by
    exact_mod_cast fmaLimitedMemory_pos 0 (by omega : 1 ≤ m) hpos
  have hnum_le : (fmaOpt n m_dim E 0 m m 1 : ℝ) ≤ (W : ℝ) + ((m : ℝ) - 1) := by
    have hcast : ((W + (m - 1) : ℕ) : ℝ) = (W : ℝ) + ((m : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_sub hm_pos_nat, Nat.cast_one]
    exact hcast ▸ (by exact_mod_cast hopt_le)
  have hser_real : (fmaLimitedMemory n m_dim E 0 m 1 : ℝ) = (m : ℝ) * (W : ℝ) := by
    rw [hser, Nat.cast_mul]
  have hratio_le :
      (fmaOpt n m_dim E 0 m m 1 : ℝ) / (fmaLimitedMemory n m_dim E 0 m 1 : ℝ) ≤
        ((W : ℝ) + ((m : ℝ) - 1)) / ((m : ℝ) * (W : ℝ)) := by
    rw [← hser_real]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hser_pos)
  have hW_real : ((m : ℝ) - 1) / ((m : ℝ) * ε) < (W : ℝ) :=
    lt_of_lt_of_le hW₀ (by exact_mod_cast le_trans (le_max_right 1 W₀) hW)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hW_real_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hden_pos : (0 : ℝ) < (m : ℝ) * (W : ℝ) := mul_pos hm_real_pos hW_real_pos
  have hbound : ((W : ℝ) + ((m : ℝ) - 1)) / ((m : ℝ) * (W : ℝ)) < (1 : ℝ) / (m : ℝ) + ε := by
    have hmul : (m : ℝ) - 1 < (W : ℝ) * ((m : ℝ) * ε) :=
      (div_lt_iff₀ (mul_pos hm_real_pos hε)).mp hW_real
    rw [div_lt_iff₀ hden_pos]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_real_pos
    have hcancel : (1 : ℝ) / (m : ℝ) * ((m : ℝ) * (W : ℝ)) = (W : ℝ) := by
      rw [← mul_assoc, one_div_mul_cancel hm_ne, one_mul]
    nlinarith
  exact ⟨hopt_gt, lt_of_le_of_lt hratio_le hbound⟩

/-- **Composable Real-Chain Tightness of the $1/m$ Makespan-to-Sequential-Cost Ratio**
(Section 3, p. 7):
For every $m \ge 2$ and every $\varepsilon > 0$, there exist $W_0 \ge 1$ and composable smooth maps
$F_\nu : \mathbb{R}^{d_\nu} \to \mathbb{R}^{d_{\nu+1}}$ ($\nu = 1, \dots, m$) with an explicit
valid $m$-machine schedule `(S, mach)` on `leftCombMulTree (m - 1)` whose Jacobian product matches
`subchainMap F 1 m` and whose ratio satisfies
$$\frac{1}{m} < \frac{\mathrm{makespan}(S)}{\mathrm{seqCost}} < \frac{1}{m} + \varepsilon.$$ -/
theorem composableChain_scaling_tendsto_one_div {m : ℕ} (hm : 1 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W : ℕ, W₀ ≤ W →
      let F : ∀ _ : ℕ, EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
      let n : ℕ → ℕ := fun _ ↦ 1
      let m_dim : ℕ → ℕ := fun _ ↦ 1
      let E : ℕ → ℕ := fun _ ↦ W
      let T : ElimTree 1 ((m - 1) + 1) := leftCombMulTree (m - 1)
      ∃ (S : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin m),
        (∀ x₀ : EuclideanSpace ℝ (Fin 1),
          T.evalMatrix (fun ν ↦ jacobianMatrix (F ν) (primalTrajectory F x₀ ν)) =
            jacobianMatrix (subchainMap F 1 ((m - 1) + 1) (by omega))
              (primalTrajectory F x₀ 1)) ∧
        IsValidTreeSchedule T n m_dim E S mach ∧
        (1 : ℝ) / (m : ℝ) <
            (treeScheduleMakespan T n m_dim E S : ℝ) / (T.seqCost n m_dim E : ℝ) ∧
        (treeScheduleMakespan T n m_dim E S : ℝ) / (T.seqCost n m_dim E : ℝ) <
            (1 : ℝ) / (m : ℝ) + ε := by
  obtain ⟨W₀, hW₀⟩ := exists_nat_gt (((m : ℝ) - 1) / ((m : ℝ) * ε))
  refine ⟨max 1 W₀, le_max_left _ _, fun W hW ↦ ?_⟩
  intro F n m_dim E T
  have hm_pos_nat : 1 ≤ m := by omega
  have hm_eq : m - 1 + 1 = m := by omega
  obtain ⟨S₀, mach₀, hvalid₀, hmk₀⟩ := leftCombMulTree_exists_valid_schedule W (m - 1)
  let mach : Fin T.numSteps → Fin m := fun u ↦ (mach₀ u).cast hm_eq
  have hvalid : IsValidTreeSchedule T n m_dim E S₀ mach := by
    rw [isValidTreeSchedule_iff, Scheduling.isParallelSchedule_iff]
    refine ⟨hvalid₀.respectsPrecedence, fun _ ↦ Nat.cast_nonneg _, ?_⟩
    intro u v huv hmv
    apply (Scheduling.isParallelSchedule_iff.mp hvalid₀.isParallelSchedule).2 u v huv
    ext
    have hval := congrArg Fin.val hmv
    simpa [mach] using hval
  have hpos : ∀ ν ∈ Finset.Icc 1 (m - 1 + 1), 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν := fun _ _ ↦ by
    dsimp [n, m_dim, E]; omega
  have hobs2 := hvalid.one_div_mul_seqCost_lt_makespan hm hpos
  have hseq_eq : T.seqCost n m_dim E = m * W + (m - 1) := by
    simpa [T, hm_eq] using leftCombMulTree_seqCost W (m - 1)
  have hseq_pos : (0 : ℝ) < (T.seqCost n m_dim E : ℝ) := by
    exact_mod_cast T.seqCost_pos hpos
  have hlow : (1 : ℝ) / (m : ℝ) <
      (treeScheduleMakespan T n m_dim E S₀ : ℝ) / (T.seqCost n m_dim E : ℝ) := by
    rw [lt_div_iff₀ hseq_pos]
    exact hobs2
  have hW_real : ((m : ℝ) - 1) / ((m : ℝ) * ε) < (W : ℝ) :=
    lt_of_lt_of_le hW₀ (by exact_mod_cast le_trans (le_max_right 1 W₀) hW)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hW_real_nonneg : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (m : ℝ) * (W : ℝ) + ((m : ℝ) - 1) := by nlinarith
  have hnum_le : (treeScheduleMakespan T n m_dim E S₀ : ℝ) ≤ (W : ℝ) + ((m : ℝ) - 1) := by
    have hcast : ((W + (m - 1) : ℕ) : ℝ) = (W : ℝ) + ((m : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_sub hm_pos_nat, Nat.cast_one]
    exact hcast ▸ (by exact_mod_cast hmk₀)
  have hseq_real : (T.seqCost n m_dim E : ℝ) = (m : ℝ) * (W : ℝ) + ((m : ℝ) - 1) := by
    rw [hseq_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm_pos_nat, Nat.cast_one]
  have hratio_le :
      (treeScheduleMakespan T n m_dim E S₀ : ℝ) / (T.seqCost n m_dim E : ℝ) ≤
        ((W : ℝ) + ((m : ℝ) - 1)) / ((m : ℝ) * (W : ℝ) + ((m : ℝ) - 1)) := by
    rw [← hseq_real]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hseq_pos)
  have hbound :
      ((W : ℝ) + ((m : ℝ) - 1)) / ((m : ℝ) * (W : ℝ) + ((m : ℝ) - 1)) < (1 : ℝ) / (m : ℝ) + ε := by
    have hmul : (m : ℝ) - 1 < (W : ℝ) * ((m : ℝ) * ε) :=
      (div_lt_iff₀ (mul_pos hm_real_pos hε)).mp hW_real
    rw [div_lt_iff₀ hden_pos]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_real_pos
    have hcancel : (1 : ℝ) / (m : ℝ) * ((m : ℝ) * (W : ℝ)) = (W : ℝ) := by
      rw [← mul_assoc, one_div_mul_cancel hm_ne, one_mul]
    have htail : 0 < ((1 : ℝ) / (m : ℝ) + ε) * ((m : ℝ) - 1) :=
      mul_pos (by positivity) (by linarith)
    nlinarith
  have heval : ∀ x₀ : EuclideanSpace ℝ (Fin 1),
      T.evalMatrix (fun ν ↦ jacobianMatrix (F ν) (primalTrajectory F x₀ ν)) =
        jacobianMatrix (subchainMap F 1 ((m - 1) + 1) (by omega))
          (primalTrajectory F x₀ 1) := by
    intro x₀
    have hdiff : ∀ ν ∈ Finset.Icc 1 ((m - 1) + 1),
        DifferentiableAt ℝ (F ν) (primalTrajectory F x₀ ν) := fun _ _ ↦ differentiableAt_id
    rw [ElimTree.evalMatrix_eq_subchainMatrix,
      jacobianMatrix_subchainMap_primalTrajectory F x₀ (by omega : 1 ≤ (m - 1) + 1) hdiff]
  exact ⟨S₀, mach, heval, hvalid, hlow, lt_of_le_of_lt hratio_le hbound⟩

/-- Synthetic asymptotic performance ratio formula $\frac{W / m + r}{W + r}$ for a sequence with
parallelizable work $W$ across $m$ machines and root cost $r > 0$ (Section 3, p. 7). -/
@[expose] noncomputable def syntheticWorstCaseRatio (m : ℕ) (W r : ℝ) : ℝ :=
  (W / (m : ℝ) + r) / (W + r)

theorem syntheticWorstCaseRatio_def (m : ℕ) (W r : ℝ) :
    syntheticWorstCaseRatio m W r = (W / (m : ℝ) + r) / (W + r) := rfl

theorem syntheticWorstCaseRatio_eq_performanceRatio (m : ℕ) (W r : ℝ) :
    syntheticWorstCaseRatio m W r = performanceRatio (W / (m : ℝ) + r) (W + r) := rfl

theorem syntheticWorstCaseRatio_sub_one_div {m : ℕ} {W r : ℝ}
    (hm : m ≠ 0) (hWr : W + r ≠ 0) :
    syntheticWorstCaseRatio m W r - 1 / (m : ℝ) =
      ((m : ℝ) - 1) * r / ((m : ℝ) * (W + r)) := by
  rw [syntheticWorstCaseRatio_def]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  field_simp; ring

theorem one_div_lt_syntheticWorstCaseRatio {m : ℕ} {W r : ℝ}
    (hm : 1 < m) (hW : 0 ≤ W) (hr : 0 < r) :
    1 / (m : ℝ) < syntheticWorstCaseRatio m W r := by
  have hm_ne : m ≠ 0 := by omega
  have hWr_pos : 0 < W + r := by linarith
  have hsub := syntheticWorstCaseRatio_sub_one_div hm_ne (ne_of_gt hWr_pos)
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnum_pos : 0 < ((m : ℝ) - 1) * r := mul_pos (by linarith) hr
  have hden_pos : 0 < (m : ℝ) * (W + r) := mul_pos (by linarith) hWr_pos
  have hquot_pos : 0 < ((m : ℝ) - 1) * r / ((m : ℝ) * (W + r)) := div_pos hnum_pos hden_pos
  linarith

theorem syntheticWorstCaseRatio_le_one {m : ℕ} {W r : ℝ}
    (hm : 1 ≤ m) (hW : 0 ≤ W) (hr : 0 < r) :
    syntheticWorstCaseRatio m W r ≤ 1 := by
  rw [syntheticWorstCaseRatio_eq_performanceRatio]
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv : W / (m : ℝ) ≤ W := div_le_self hW hm_real
  exact performanceRatio_le_one (by linarith) (by linarith)

theorem syntheticWorstCaseRatio_tendsto_one_div_eps {m : ℕ} {r ε : ℝ}
    (hm : 1 < m) (hr : 0 < r) (hε : 0 < ε) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W →
      1 / (m : ℝ) < syntheticWorstCaseRatio m W r ∧
        syntheticWorstCaseRatio m W r - 1 / (m : ℝ) < ε := by
  have hm_ne : m ≠ 0 := by omega
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  refine ⟨max 1 (((m : ℝ) - 1) * r / ((m : ℝ) * ε)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun W hW ↦ ?_⟩
  have hW_pos : 0 < W := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hW
  refine ⟨one_div_lt_syntheticWorstCaseRatio hm (le_of_lt hW_pos) hr, ?_⟩
  have hWr_pos : 0 < W + r := by linarith
  rw [syntheticWorstCaseRatio_sub_one_div hm_ne (ne_of_gt hWr_pos)]
  have hW_bound : ((m : ℝ) - 1) * r / ((m : ℝ) * ε) ≤ W :=
    le_trans (le_max_right _ _) hW
  have hbound_lt : ((m : ℝ) - 1) * r / ((m : ℝ) * ε) < W + r :=
    lt_of_le_of_lt hW_bound (by linarith)
  have hmul : ((m : ℝ) - 1) * r < (W + r) * ((m : ℝ) * ε) :=
    (div_lt_iff₀ (mul_pos hm_pos hε)).mp hbound_lt
  rw [div_lt_iff₀ (mul_pos hm_pos hWr_pos)]
  linarith

end Papers.arxiv_2505_06056
