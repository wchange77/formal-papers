module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02206.Setup
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Upper Quantiles and Action-Wise Conditional Quantiles

This module formalizes the upper-quantile foundation in Section 3.2 (first half), Appendix B.3,
and Appendix B.4 of Zheng and Jin (2026), *"Prediction Sets for Counterfactual Decisions: Coverage,
Optimality, and Conformal Prediction"* (`arXiv:2607.02206v1`):

* Extended-real and real upper quantiles $Q^+_\alpha[Z]$ (`upperQuantileEReal`,
  `upperQuantileVal`), right-continuity on $[0, 1)$ (Property 1), boundedness,
  coverage/inversion bounds, and exact worst-case utility on threshold sets.
* Action-wise conditional upper quantiles $\gamma(x, t, a)$, optimal conditional quantiles
  $\theta(x, t)$, and optimal actions $a(x, t)$ (`gamma`, `theta`, `optAction`), with monotonicity,
  left-continuity on $(0, 1]$, and joint measurability on $\mathcal{X} \times [0, 1]$.

## Main declarations

* `Papers.arxiv_2607_02206.upperQuantileEReal`, `Papers.arxiv_2607_02206.upperQuantileVal`:
  extended-real and real upper quantiles (`tendsto_upperQuantileEReal_nhdsGT`,
  `upperQuantileVal_eq_measure_upperQuantile`, `quantile_le_upperQuantileVal`,
  `infUtility_setOf_ge_upperQuantileVal`).
* `Papers.arxiv_2607_02206.condUtilDist`, `Papers.arxiv_2607_02206.gamma`,
  `Papers.arxiv_2607_02206.theta`, `Papers.arxiv_2607_02206.optAction`: conditional utility
  law, action-wise quantile, optimal value, and measurable optimal action (`gamma_antitoneOn`,
  `continuousWithinAt_Iio_gamma`, `theta_antitoneOn`, `continuousWithinAt_Iio_theta`,
  `measurable_gamma_prod`, `measurable_theta_prod`, `measurable_optAction_prod`).

## Source correspondence

* `03_optimality.tex` & `06_appendix.tex`:
  - Eq. (3.1) (`03_optimality.tex:84-86`): `upperQuantileEReal`,
    `upperQuantileVal`, `quantile_le_upperQuantileVal`.
  - Property 1 (`06_appendix.tex:411-462`):
    `tendsto_upperQuantileEReal_nhdsGT`, `continuousWithinAt_Ioi_upperQuantileVal`.
  - Conditional quantities (`03_optimality.tex:90-92`): `gamma`, `theta`, `optAction`.
  - Threshold infimum identity (`06_appendix.tex:1038-1059`):
    `infUtility_setOf_ge_upperQuantileVal`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2607_02206

section UpperQuantile

/-- Extended-real upper quantile $q(\alpha) := \sup \{z \in \mathbb{R} \mid F_\mu(z) \le \alpha\}$
in `EReal` (Eq. (3.1), `03_optimality.tex:84`). -/
@[nolint defsWithUnderscore]
noncomputable def upperQuantileEReal (μ : Measure ℝ) (α : ℝ) : EReal :=
  sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | cdf μ z ≤ α})

/-- Definitional equality for `Papers.arxiv_2607_02206.upperQuantileEReal`. -/
theorem upperQuantileEReal_def (μ : Measure ℝ) (α : ℝ) :
    upperQuantileEReal μ α = sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | cdf μ z ≤ α}) := by
  rfl

/-- `upperQuantileEReal μ` is monotone nondecreasing in the level `α`. -/
theorem upperQuantileEReal_monotone (μ : Measure ℝ) : Monotone (upperQuantileEReal μ) := by
  intro α β hαβ
  rw [upperQuantileEReal_def, upperQuantileEReal_def]
  exact sSup_le_sSup (Set.image_mono fun _ hz ↦ le_trans hz hαβ)

/-- Property 1 (`06_appendix.tex:411-462`): for any measure `μ` on `ℝ`,
`upperQuantileEReal μ` is right-continuous at every `α : ℝ` (and in particular on `[0, 1)`). -/
theorem tendsto_upperQuantileEReal_nhdsGT (μ : Measure ℝ) (α : ℝ) :
    Tendsto (upperQuantileEReal μ) (𝓝[>] α) (𝓝 (upperQuantileEReal μ α)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ha.trans_le (upperQuantileEReal_monotone μ (le_of_lt hs))
  · obtain ⟨z, hz_lo, hz_hi⟩ := EReal.exists_between_coe_real hb
    have hcdf : α < cdf μ z := by
      by_contra hle
      have hmem : (z : EReal) ≤ upperQuantileEReal μ α := by
        rw [upperQuantileEReal_def]
        exact le_sSup ⟨z, not_lt.mp hle, rfl⟩
      exact not_lt_of_ge hmem hz_lo
    filter_upwards [Ioo_mem_nhdsGT hcdf] with s hs
    refine lt_of_le_of_lt ?_ hz_hi
    rw [upperQuantileEReal_def]
    refine sSup_le ?_
    rintro _ ⟨w, hw, rfl⟩
    refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hzw ↦ ?_)
    exact not_lt_of_ge ((monotone_cdf μ hzw.le).trans hw) hs.2

/-- Property 1 restated as `ContinuousWithinAt` on `Set.Ici α`. -/
theorem continuousWithinAt_Ici_upperQuantileEReal (μ : Measure ℝ) (α : ℝ) :
    ContinuousWithinAt (upperQuantileEReal μ) (Set.Ici α) α := by
  have hIci : Set.Ici α = insert α (Set.Ioi α) := by
    ext x
    simp [le_iff_eq_or_lt]
  rw [ContinuousWithinAt, hIci, nhdsWithin_insert]
  exact tendsto_sup.2 ⟨tendsto_pure_nhds _ _, tendsto_upperQuantileEReal_nhdsGT μ α⟩

/-- Real-valued upper quantile $Q^+_\alpha[\mu]$ with endpoint convention $Q^+_1[\mu] := u_{\max}$
(Eq. (3.1), `03_optimality.tex:84-86`). -/
@[nolint defsWithUnderscore]
noncomputable def upperQuantileVal (μ : Measure ℝ) (u_max α : ℝ) : ℝ := by
  classical
  exact if α < 1 then sSup {z : ℝ | cdf μ z ≤ α} else u_max

/-- Definitional equality for `Papers.arxiv_2607_02206.upperQuantileVal`. -/
theorem upperQuantileVal_def (μ : Measure ℝ) (u_max α : ℝ) :
    upperQuantileVal μ u_max α =
      (by classical exact if α < 1 then sSup {z : ℝ | cdf μ z ≤ α} else u_max) := by
  rfl

/-- At level `α = 1`, `upperQuantileVal` returns the upper utility bound `u_max`. -/
@[simp]
theorem upperQuantileVal_one (μ : Measure ℝ) (u_max : ℝ) :
    upperQuantileVal μ u_max 1 = u_max := by
  classical
  simp [upperQuantileVal_def]

/-- For `α < 1`, `upperQuantileVal` equals `sSup {z : ℝ | cdf μ z ≤ α}`. -/
theorem upperQuantileVal_of_lt_one (μ : Measure ℝ) (u_max : ℝ) {α : ℝ} (hα : α < 1) :
    upperQuantileVal μ u_max α = sSup {z : ℝ | cdf μ z ≤ α} := by
  classical
  simp [upperQuantileVal_def, hα]

/-- For `1 ≤ α`, `upperQuantileVal` returns `u_max`. -/
theorem upperQuantileVal_of_one_le (μ : Measure ℝ) (u_max : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    upperQuantileVal μ u_max α = u_max := by
  classical
  simp [upperQuantileVal_def, not_lt.mpr hα]

/-- On interior levels `0 < α < 1`, `upperQuantileVal` agrees with `TauCeti`'s
`MeasureTheory.Measure.upperQuantile`. -/
theorem upperQuantileVal_eq_measure_upperQuantile (μ : Measure ℝ) {u_max α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    upperQuantileVal μ u_max α = μ.upperQuantile α := by
  rw [upperQuantileVal_of_lt_one μ u_max h1, Measure.upperQuantile_def]
  have hS_ne : {z : ℝ | cdf μ z ≤ α}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds h0))
    exact ⟨M, (hM M le_rfl).le⟩
  have hT_ne : {x : ℝ | α < cdf μ x}.Nonempty := μ.nonempty_setOf_lt_cdf h1
  refine le_antisymm
    (csSup_le hS_ne fun z hz ↦ le_csInf hT_ne fun x hx ↦
      le_of_not_gt fun hxz ↦ not_le_of_gt hx ((monotone_cdf μ hxz.le).trans hz))
    (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨w, hw1, hw2⟩ := exists_between hlt
  rcases le_or_gt (cdf μ w) α with hw_le | hw_gt
  · obtain ⟨M, hM⟩ := hT_ne
    have hS_bdd : BddAbove {z : ℝ | cdf μ z ≤ α} := ⟨M, fun z hz ↦
      le_of_not_gt fun hMz ↦ not_le_of_gt hM ((monotone_cdf μ hMz.le).trans hz)⟩
    exact not_lt_of_ge (le_csSup hS_bdd hw_le) hw1
  · exact not_lt_of_ge (csInf_le (μ.bddBelow_setOf_lt_cdf h0) hw_gt) hw2

/-- On interior levels `0 < α < 1`, the standard lower quantile `μ.quantile α` does not exceed
`upperQuantileVal μ u_max α` (`03_optimality.tex:86`). -/
theorem quantile_le_upperQuantileVal (μ : Measure ℝ) {u_max α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    μ.quantile α ≤ upperQuantileVal μ u_max α := by
  rw [upperQuantileVal_eq_measure_upperQuantile μ h0 h1]
  exact μ.quantile_le_upperQuantile h0 h1

private lemma setOf_cdf_le_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max) (h0 : 0 ≤ α) :
    {z : ℝ | cdf μ z ≤ α}.Nonempty := by
  refine ⟨u_min - 1, ?_⟩
  change cdf μ (u_min - 1) ≤ α
  rw [Measure.cdf_eq_zero_of_ae_lt μ (hsupp.mono fun z hz ↦ by linarith [hz.1])]
  exact h0

private lemma u_max_mem_upperBounds_setOf_cdf_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max) (h1 : α < 1) :
    u_max ∈ upperBounds {z : ℝ | cdf μ z ≤ α} := fun z hz ↦ le_of_not_gt fun hzu ↦ by
  have hcdf : cdf μ u_max = 1 := Measure.cdf_eq_one_of_ae_le μ (hsupp.mono fun _ hw ↦ hw.2)
  exact not_le_of_gt h1 (hcdf ▸ (monotone_cdf μ hzu.le).trans hz)

private lemma setOf_cdf_le_bddAbove {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max) (h1 : α < 1) :
    BddAbove {z : ℝ | cdf μ z ≤ α} :=
  ⟨u_max, u_max_mem_upperBounds_setOf_cdf_le hsupp h1⟩

private lemma upperQuantileEReal_eq_coe_upperQuantileVal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    upperQuantileEReal μ α = (upperQuantileVal μ u_max α : EReal) := by
  have hne := setOf_cdf_le_nonempty hsupp hα.1
  have hbdd := setOf_cdf_le_bddAbove hsupp hα.2
  rw [upperQuantileEReal_def, upperQuantileVal_of_lt_one μ u_max hα.2]
  refine le_antisymm
    (sSup_le (Set.forall_mem_image.2 fun z hz ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd hz))) ?_
  by_contra hlt
  obtain ⟨r, hr_lo, hr_hi⟩ := EReal.exists_between_coe_real (not_le.mp hlt)
  obtain ⟨z, hz_mem, hrz⟩ := exists_lt_of_lt_csSup hne (EReal.coe_lt_coe_iff.mp hr_hi)
  have hz_le : (z : EReal) ≤ sSup ((fun w : ℝ ↦ (w : EReal)) '' {w : ℝ | cdf μ w ≤ α}) :=
    le_sSup ⟨z, hz_mem, rfl⟩
  exact not_lt_of_ge hz_le (lt_trans hr_lo (EReal.coe_lt_coe_iff.mpr hrz))

/-- If `μ` is supported in `[u_min, u_max]` almost surely, then `u_min ≤ upperQuantileVal μ u_max α`
for every `α ∈ [0, 1]`. -/
theorem u_min_le_upperQuantileVal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    u_min ≤ upperQuantileVal μ u_max α := by
  rcases eq_or_lt_of_le hα.2 with rfl | h1
  · rw [upperQuantileVal_one]
    obtain ⟨z, hz⟩ := hsupp.exists; exact hz.1.trans hz.2
  · rw [upperQuantileVal_of_lt_one μ u_max h1]
    have hbdd := setOf_cdf_le_bddAbove hsupp h1
    refine le_of_forall_lt fun x hx ↦ ?_
    let w := (x + u_min) / 2
    have hlt : ∀ᵐ z ∂μ, w < z := hsupp.mono fun z hz ↦ lt_of_lt_of_le (by dsimp [w]; linarith) hz.1
    have hw_mem : w ∈ {z : ℝ | cdf μ z ≤ α} := by
      change cdf μ w ≤ α; rw [Measure.cdf_eq_zero_of_ae_lt μ hlt]; exact hα.1
    exact lt_of_lt_of_le (by dsimp [w]; linarith) (le_csSup hbdd hw_mem)

/-- If `μ` is supported in `[u_min, u_max]` almost surely, then `upperQuantileVal μ u_max α ≤ u_max`
for every `α ∈ [0, 1]`. -/
theorem upperQuantileVal_le_u_max (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    upperQuantileVal μ u_max α ≤ u_max := by
  rcases eq_or_lt_of_le hα.2 with rfl | h1
  · rw [upperQuantileVal_one]
  · rw [upperQuantileVal_of_lt_one μ u_max h1]
    exact csSup_le (setOf_cdf_le_nonempty hsupp hα.1) (u_max_mem_upperBounds_setOf_cdf_le hsupp h1)

/-- For a probability measure supported in `[u_min, u_max]`, `upperQuantileVal μ u_max` is monotone
nondecreasing on `[0, 1]`. -/
theorem upperQuantileVal_monotoneOn (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u_min u_max : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max) :
    MonotoneOn (upperQuantileVal μ u_max) (Set.Icc (0 : ℝ) 1) := by
  intro α hα β hβ hαβ
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ1
  · rw [upperQuantileVal_one]; exact upperQuantileVal_le_u_max μ hsupp hα
  · rw [upperQuantileVal_of_lt_one μ u_max (lt_of_le_of_lt hαβ hβ1),
      upperQuantileVal_of_lt_one μ u_max hβ1]
    exact csSup_le_csSup (setOf_cdf_le_bddAbove hsupp hβ1)
      (setOf_cdf_le_nonempty hsupp hα.1) fun _ hz ↦ le_trans hz hαβ

/-- Right-continuity of `upperQuantileVal μ u_max` on `[0, 1)` (including `α = 0`) when `μ` is
supported in `[u_min, u_max]` almost surely. -/
theorem continuousWithinAt_Ioi_upperQuantileVal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousWithinAt (upperQuantileVal μ u_max) (Set.Ioi α) α := by
  rw [ContinuousWithinAt, ← EReal.tendsto_coe,
    ← upperQuantileEReal_eq_coe_upperQuantileVal hsupp hα]
  refine (tendsto_upperQuantileEReal_nhdsGT μ α).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hα.2] with s hs
  exact upperQuantileEReal_eq_coe_upperQuantileVal hsupp ⟨hα.1.trans hs.1.le, hs.2⟩

/-- Mass bound strictly below the upper quantile (`06_appendix.tex:500-508`): for `α ∈ [0, 1)` and
`μ` supported in `[u_min, u_max]`, `μ {z | z < upperQuantileVal μ u_max α} ≤ ENNReal.ofReal α`. -/
theorem measure_lt_upperQuantileVal_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    μ {z : ℝ | z < upperQuantileVal μ u_max α} ≤ ENNReal.ofReal α := by
  have hq : ∀ y < upperQuantileVal μ u_max α, cdf μ y ≤ α := fun y hy ↦ by
    rw [upperQuantileVal_of_lt_one μ u_max hα.2] at hy
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup (setOf_cdf_le_nonempty hsupp hα.1) hy
    exact (monotone_cdf μ hyz.le).trans hz
  have hreal : μ.real (Iio (upperQuantileVal μ u_max α)) ≤ α :=
    (Measure.measureReal_Iio_le_iff_forall_cdf_le μ).mpr hq
  change μ (Iio (upperQuantileVal μ u_max α)) ≤ ENNReal.ofReal α
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Upper-tail coverage lower bound (`06_appendix.tex:509-513`): for `α ∈ [0, 1)` and `μ`
supported in `[u_min, u_max]`,
`ENNReal.ofReal (1 - α) ≤ μ {z | upperQuantileVal μ u_max α ≤ z}`. -/
theorem le_measure_ge_upperQuantileVal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u_min u_max α : ℝ} (hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ENNReal.ofReal (1 - α) ≤ μ {z : ℝ | upperQuantileVal μ u_max α ≤ z} := by
  have hcompl : {z : ℝ | upperQuantileVal μ u_max α ≤ z} =
      (Iio (upperQuantileVal μ u_max α))ᶜ := by
    ext z; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iio, ENNReal.ofReal_sub 1 hα.1,
    ENNReal.ofReal_one]
  exact tsub_le_tsub_left (measure_lt_upperQuantileVal_le μ hsupp hα) 1

/-- Lower-tail inversion (`06_appendix.tex:479-490`): if `t ∈ [0, 1]`, `c ≤ u_max`, and
`ENNReal.ofReal t ≤ μ {z | c ≤ z}`, then `c ≤ upperQuantileVal μ u_max (1 - t)`. -/
theorem le_upperQuantileVal_of_measure_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u_max c t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hc : c ≤ u_max)
    (hcov : ENNReal.ofReal t ≤ μ {z : ℝ | c ≤ z}) :
    c ≤ upperQuantileVal μ u_max (1 - t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa only [sub_zero, upperQuantileVal_one] using hc
  · have h1 : 1 - t < 1 := by linarith
    rw [upperQuantileVal_of_lt_one μ u_max h1]
    obtain ⟨M, hM⟩ := μ.nonempty_setOf_lt_cdf h1
    have hbdd : BddAbove {z : ℝ | cdf μ z ≤ 1 - t} := ⟨M, fun z hz ↦
      le_of_not_gt fun hMz ↦ not_le_of_gt hM ((monotone_cdf μ hMz.le).trans hz)⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsub : Iic (c - ε) ⊆ (Ici c)ᶜ := fun z hz ↦ by
      simp only [mem_compl_iff, mem_Ici, not_le]; linarith [mem_Iic.mp hz]
    have hcompl_le : μ (Ici c)ᶜ ≤ ENNReal.ofReal (1 - t) := by
      rw [prob_compl_eq_one_sub measurableSet_Ici, ENNReal.ofReal_sub 1 ht0.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left hcov 1
    have hcdf : cdf μ (c - ε) ≤ 1 - t := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by linarith [ht.2]), ofReal_cdf]
      exact (measure_mono hsub).trans hcompl_le
    linarith [le_csSup hbdd hcdf]

/-- Exact worst-case utility on threshold sets (`06_appendix.tex:1038-1059`): for any probability
measure `P_Y : Measure 𝒴`, measurable `u a : 𝒴 → ℝ` bounded in `[u_min, u_max]`, and `t ∈ [0, 1]`,
`infUtility u u_max {y | upperQuantileVal (P_Y.map (u a)) u_max (1 - t) ≤ u a y} a` equals
`upperQuantileVal (P_Y.map (u a)) u_max (1 - t)`. -/
theorem infUtility_setOf_ge_upperQuantileVal {𝒜 𝒴 : Type*} [MeasurableSpace 𝒴]
    {P_Y : Measure 𝒴} [IsProbabilityMeasure P_Y] {u : 𝒜 → 𝒴 → ℝ} {a : 𝒜}
    (hu : Measurable (u a)) {u_min u_max t : ℝ} (hmin : ∀ y, u_min ≤ u a y)
    (hmax : ∀ y, u a y ≤ u_max) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    infUtility u u_max
      {y : 𝒴 | upperQuantileVal (P_Y.map (u a)) u_max (1 - t) ≤ u a y} a =
      upperQuantileVal (P_Y.map (u a)) u_max (1 - t) := by
  let μ : Measure ℝ := P_Y.map (u a)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc u_min u_max :=
    (ae_map_iff (p := fun z : ℝ ↦ z ∈ Set.Icc u_min u_max) hu.aemeasurable
      measurableSet_Icc).mpr (ae_of_all P_Y fun y ↦ ⟨hmin y, hmax y⟩)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [sub_zero, upperQuantileVal_one]
    by_cases hne : {y : 𝒴 | u_max ≤ u a y}.Nonempty
    · rw [infUtility_of_nonempty u u_max hne a]
      obtain ⟨y₀, hy₀⟩ := hne
      have hle1 : sInf ((fun y ↦ u a y) '' {y : 𝒴 | u_max ≤ u a y}) ≤ u a y₀ :=
        csInf_le ⟨u_min, Set.forall_mem_image.2 fun y _ ↦ hmin y⟩ ⟨y₀, hy₀, rfl⟩
      exact le_antisymm (hle1.trans (hmax y₀))
        (le_csInf ⟨u a y₀, y₀, hy₀, rfl⟩ (Set.forall_mem_image.2 fun _ hy ↦ hy))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, infUtility_empty]
  · have hα : 1 - t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
    let q := upperQuantileVal μ u_max (1 - t)
    have hcov : ENNReal.ofReal t ≤ P_Y {y : 𝒴 | q ≤ u a y} := by
      have hsub : 1 - (1 - t) = t := by ring
      have hpre : {y : 𝒴 | q ≤ u a y} = u a ⁻¹' Ici q := rfl
      rw [hpre, ← Measure.map_apply hu measurableSet_Ici, ← hsub]
      exact le_measure_ge_upperQuantileVal μ hsupp hα
    have hne : {y : 𝒴 | q ≤ u a y}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at hcov
      exact not_lt_of_ge hcov ht0
    have hm_ge : q ≤ infUtility u u_max {y : 𝒴 | q ≤ u a y} a := by
      rw [infUtility_of_nonempty u u_max hne a]
      exact le_csInf (hne.image (u a)) (Set.forall_mem_image.2 fun _ hy ↦ hy)
    refine le_antisymm ?_ hm_ge
    by_contra hlt
    let m := infUtility u u_max {y : 𝒴 | q ≤ u a y} a
    let ε := (m - q) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith [not_le.mp hlt]
    have hpre : u a ⁻¹' Iic (q + ε) = u a ⁻¹' Iio q := by
      ext y; simp only [mem_preimage, mem_Iic, mem_Iio]
      refine ⟨fun hy ↦ lt_of_not_ge fun hqy ↦ ?_, fun hy ↦ by linarith⟩
      have hmy : m ≤ u a y := by
        dsimp only [m]; rw [infUtility_of_nonempty u u_max hne a]
        exact csInf_le ⟨u_min, fun _ ⟨y', _, hy'⟩ ↦ hy' ▸ hmin y'⟩ ⟨y, hqy, rfl⟩
      dsimp [ε] at hy; linarith
    have hcdf_eq : cdf μ (q + ε) = μ.real (Iio q) := by
      rw [cdf_eq_real, measureReal_def, measureReal_def, Measure.map_apply hu measurableSet_Iic,
        Measure.map_apply hu measurableSet_Iio, hpre]
    have hle_Iio : μ.real (Iio q) ≤ 1 - t := by
      rw [← ENNReal.ofReal_le_ofReal_iff hα.1, ofReal_measureReal]
      exact measure_lt_upperQuantileVal_le μ hsupp hα
    have hq_ge : q + ε ≤ q := by
      change q + ε ≤ upperQuantileVal μ u_max (1 - t)
      rw [upperQuantileVal_of_lt_one μ u_max hα.2]
      exact le_csSup (setOf_cdf_le_bddAbove hsupp hα.2) (hcdf_eq.le.trans hle_Iio)
    linarith

end UpperQuantile

section ConditionalQuantiles

variable {𝒳 𝒜 𝒴 : Type*}

/-- Conditional distribution of action-specific utility $u(a, Y(a))$ given $X = x$ under
conditional distribution $\kappa(x)$ of $(Y(a))_{a \in \mathcal{A}}$. -/
@[nolint defsWithUnderscore]
noncomputable def condUtilDist [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (x : 𝒳) (a : 𝒜) : Measure ℝ :=
  (κ x).map fun y ↦ u a (y a)

/-- Definitional equality for `Papers.arxiv_2607_02206.condUtilDist`. -/
theorem condUtilDist_def [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (x : 𝒳) (a : 𝒜) :
    condUtilDist κ u x a = (κ x).map fun y ↦ u a (y a) := by
  rfl

/-- `condUtilDist κ u x a` is a probability measure whenever `κ x` is a probability measure and
`u a` is measurable. -/
theorem isProbabilityMeasure_condUtilDist [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {x : 𝒳} {a : 𝒜} [IsProbabilityMeasure (κ x)] (hu : Measurable (u a)) :
    IsProbabilityMeasure (condUtilDist κ u x a) := by
  rw [condUtilDist_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (hu.comp (measurable_pi_apply a)).aemeasurable).mpr inferInstance

/-- `condUtilDist κ u x a` is almost surely supported in `[u_min, u_max]` when `u a` is
bounded in `[u_min, u_max]`. -/
theorem ae_mem_Icc_condUtilDist [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {x : 𝒳} {a : 𝒜} (hu : Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ y, u_min ≤ u a y) (hmax : ∀ y, u a y ≤ u_max) :
    ∀ᵐ z ∂condUtilDist κ u x a, z ∈ Set.Icc u_min u_max := by
  rw [condUtilDist_def]
  exact (ae_map_iff (p := fun z : ℝ ↦ z ∈ Set.Icc u_min u_max)
    (hu.comp (measurable_pi_apply a)).aemeasurable measurableSet_Icc).mpr
    (ae_of_all (κ x) fun y ↦ ⟨hmin (y a), hmax (y a)⟩)

/-- Action-wise conditional upper quantile $\gamma(x, t, a) := Q^+_{1-t}[u(a, Y(a)) \mid X = x]$
(`03_optimality.tex:90`). -/
@[nolint defsWithUnderscore]
noncomputable def gamma [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (x : 𝒳) (t : ℝ) (a : 𝒜) : ℝ :=
  upperQuantileVal (condUtilDist κ u x a) u_max (1 - t)

/-- Definitional equality for `Papers.arxiv_2607_02206.gamma`. -/
theorem gamma_def [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (x : 𝒳) (t : ℝ) (a : 𝒜) :
    gamma κ u u_max x t a = upperQuantileVal (condUtilDist κ u x a) u_max (1 - t) := by
  rfl

/-- At `t = 0`, `gamma κ u u_max x 0 a = u_max`. -/
@[simp]
theorem gamma_zero [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (x : 𝒳) (a : 𝒜) :
    gamma κ u u_max x 0 a = u_max := by
  simp [gamma_def]

section GammaProperties

variable [MeasurableSpace 𝒴]

/-- Lower bound `u_min ≤ gamma κ u u_max x t a` for `t ∈ [0, 1]`. -/
theorem u_min_le_gamma (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {t : ℝ} (a : 𝒜) [IsProbabilityMeasure (κ x)] (hu : Measurable (u a))
    (hmin : ∀ y, u_min ≤ u a y) (hmax : ∀ y, u a y ≤ u_max) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    u_min ≤ gamma κ u u_max x t a := by
  have _ := isProbabilityMeasure_condUtilDist κ (x := x) hu
  rw [gamma_def]
  exact u_min_le_upperQuantileVal (condUtilDist κ u x a)
    (ae_mem_Icc_condUtilDist κ hu hmin hmax) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Upper bound `gamma κ u u_max x t a ≤ u_max` for `t ∈ [0, 1]`. -/
theorem gamma_le_u_max (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {t : ℝ} (a : 𝒜) [IsProbabilityMeasure (κ x)] (hu : Measurable (u a))
    (hmin : ∀ y, u_min ≤ u a y) (hmax : ∀ y, u a y ≤ u_max) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    gamma κ u u_max x t a ≤ u_max := by
  have _ := isProbabilityMeasure_condUtilDist κ (x := x) hu
  rw [gamma_def]
  exact upperQuantileVal_le_u_max (condUtilDist κ u x a)
    (ae_mem_Icc_condUtilDist κ hu hmin hmax) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- `t ↦ gamma κ u u_max x t a` is antitone (non-increasing) on `[0, 1]`. -/
theorem gamma_antitoneOn (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (x : 𝒳) (a : 𝒜) [IsProbabilityMeasure (κ x)] (hu : Measurable (u a))
    (hmin : ∀ y, u_min ≤ u a y) (hmax : ∀ y, u a y ≤ u_max) :
    AntitoneOn (fun t ↦ gamma κ u u_max x t a) (Set.Icc (0 : ℝ) 1) := by
  have _ := isProbabilityMeasure_condUtilDist κ (x := x) hu
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  dsimp only; rw [gamma_def, gamma_def]
  exact upperQuantileVal_monotoneOn (condUtilDist κ u x a)
    (ae_mem_Icc_condUtilDist κ hu hmin hmax)
    ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    (by linarith)

/-- `t ↦ gamma κ u u_max x t a` is left-continuous at every `t ∈ (0, 1]`. -/
theorem continuousWithinAt_Iio_gamma (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) (a : 𝒜) [IsProbabilityMeasure (κ x)] (hu : Measurable (u a))
    (hmin : ∀ y, u_min ≤ u a y) (hmax : ∀ y, u a y ≤ u_max)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt (fun s ↦ gamma κ u u_max x s a) (Set.Iio t) t := by
  have _ := isProbabilityMeasure_condUtilDist κ (x := x) hu
  have hcont := continuousWithinAt_Ioi_upperQuantileVal (condUtilDist κ u x a) (α := 1 - t)
    (ae_mem_Icc_condUtilDist κ hu hmin hmax) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have htend : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] t) (𝓝[>] (1 - t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.sub continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_lt_sub_left (mem_Iio.mp hs) 1⟩
  rw [ContinuousWithinAt]
  simp_rw [gamma_def]
  exact hcont.tendsto.comp htend

end GammaProperties

section ActionSpace

variable [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Optimal conditional quantile across actions
$\theta(x, t) := \max_{a \in \mathcal{A}} \gamma(x, t, a)$ (`03_optimality.tex:91`). -/
@[nolint defsWithUnderscore]
noncomputable def theta (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ gamma κ u u_max x t a

/-- Definitional equality for `Papers.arxiv_2607_02206.theta`. -/
theorem theta_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (t : ℝ) :
    theta κ u u_max x t = Finset.univ.sup' Finset.univ_nonempty fun a ↦ gamma κ u u_max x t a := by
  rfl

/-- At `t = 0`, `theta κ u u_max x 0 = u_max`. -/
@[simp]
theorem theta_zero (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (x : 𝒳) :
    theta κ u u_max x 0 = u_max := by
  simp [theta_def]

/-- Optimal action achieving $\theta(x, t)$ under canonical tie-breaking
$a(x, t) := \arg\max_{a \in \mathcal{A}} \gamma(x, t, a)$ (`03_optimality.tex:92`). -/
@[nolint defsWithUnderscore]
noncomputable def optAction (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (t : ℝ) : 𝒜 :=
  finiteArgmax fun a ↦ gamma κ u u_max x t a

/-- Definitional equality for `Papers.arxiv_2607_02206.optAction`. -/
theorem optAction_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (t : ℝ) :
    optAction κ u u_max x t = finiteArgmax fun a ↦ gamma κ u u_max x t a := by
  rfl

/-- `gamma κ u u_max x t a ≤ theta κ u u_max x t` for every action `a`. -/
theorem gamma_le_theta (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (t : ℝ) (a : 𝒜) :
    gamma κ u u_max x t a ≤ theta κ u u_max x t := by
  rw [theta_def]
  exact Finset.le_sup' (fun a' ↦ gamma κ u u_max x t a') (Finset.mem_univ a)

/-- `optAction κ u u_max x t` attains `theta κ u u_max x t`. -/
@[simp]
theorem gamma_optAction_eq_theta (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (t : ℝ) :
    gamma κ u u_max x t (optAction κ u u_max x t) = theta κ u u_max x t := by
  rw [optAction_def, theta_def]; exact apply_finiteArgmax_eq_sup' fun a ↦ gamma κ u u_max x t a

/-- Lower bound `u_min ≤ theta κ u u_max x t` for `t ∈ [0, 1]`. -/
theorem u_min_le_theta (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {t : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    u_min ≤ theta κ u u_max x t := by
  obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
  exact (u_min_le_gamma κ a₀ (hu a₀) (hmin a₀) (hmax a₀) ht).trans (gamma_le_theta κ u u_max x t a₀)

/-- Upper bound `theta κ u u_max x t ≤ u_max` for `t ∈ [0, 1]`. -/
theorem theta_le_u_max (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {t : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    theta κ u u_max x t ≤ u_max := by
  rw [theta_def, Finset.sup'_le_iff]
  exact fun a _ ↦ gamma_le_u_max κ a (hu a) (hmin a) (hmax a) ht

/-- `t ↦ theta κ u u_max x t` is antitone (non-increasing) on `[0, 1]`. -/
theorem theta_antitoneOn (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    AntitoneOn (theta κ u u_max x) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [theta_def, theta_def, Finset.sup'_le_iff]
  exact fun a _ ↦ (gamma_antitoneOn κ x a (hu a) (hmin a) (hmax a) ht₁ ht₂ ht₁₂).trans
    (gamma_le_theta κ u u_max x t₁ a)

/-- `t ↦ theta κ u u_max x t` is left-continuous at every `t ∈ (0, 1]`. -/
theorem continuousWithinAt_Iio_theta (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt (theta κ u u_max x) (Set.Iio t) t := by
  have hsup : ∀ (s : Finset 𝒜) (hs : s.Nonempty),
      ContinuousWithinAt (fun r ↦ s.sup' hs fun a ↦ gamma κ u u_max x r a) (Set.Iio t) t := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using continuousWithinAt_Iio_gamma κ x a (hu a) (hmin a) (hmax a) ht
    | @cons a s' _ hs' ih =>
      simp only [Finset.sup'_cons hs']
      exact (continuousWithinAt_Iio_gamma κ x a (hu a) (hmin a) (hmax a) ht).sup ih
  rw [show theta κ u u_max x = fun r ↦ Finset.univ.sup' Finset.univ_nonempty
    fun a ↦ gamma κ u u_max x r a from funext fun r ↦ theta_def κ u u_max x r]
  exact hsup Finset.univ Finset.univ_nonempty

end ActionSpace

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s' _ hs' ih =>
    simp only [Finset.sup'_cons hs']
    exact (hf a (Finset.mem_cons_self a s')).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

section Measurability

private lemma measurable_upperQuantileVal_zero {𝒳 : Type*} [MeasurableSpace 𝒳]
    (η : Kernel 𝒳 ℝ) [IsMarkovKernel η] (u_max : ℝ) :
    Measurable fun x ↦ upperQuantileVal (η x) u_max 0 := by
  refine measurable_of_Ioi fun y ↦ ?_
  let E : Set 𝒳 := ⋃ q : ℚ, {x : 𝒳 | η x (Iic (q : ℝ)) = 0}
  have hE : MeasurableSet E := MeasurableSet.iUnion fun q ↦
    (Kernel.measurable_coe η measurableSet_Iic) (measurableSet_singleton 0)
  have hS_bdd : ∀ x : 𝒳, BddAbove {z : ℝ | cdf (η x) z ≤ 0} := fun x ↦ by
    obtain ⟨M, hM⟩ := (η x).nonempty_setOf_lt_cdf zero_lt_one
    exact ⟨M, fun z hz ↦ le_of_not_gt fun hMz ↦
      not_le_of_gt hM ((monotone_cdf (η x) hMz.le).trans hz)⟩
  have hpre : (fun x ↦ upperQuantileVal (η x) u_max 0) ⁻¹' Ioi y =
      (E ∩ ⋃ q : ℚ, {x : 𝒳 | y < (q : ℝ) ∧ η x (Iic (q : ℝ)) = 0}) ∪
        (Eᶜ ∩ {x : 𝒳 | y < (0 : ℝ)}) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_union, mem_inter_iff, mem_iUnion, mem_compl_iff, E,
      mem_ofPred_eq, upperQuantileVal_of_lt_one (η x) u_max zero_lt_one]
    by_cases hx : ∃ q : ℚ, η x (Iic (q : ℝ)) = 0
    · have hne : {z : ℝ | cdf (η x) z ≤ 0}.Nonempty := by
        obtain ⟨q, hq⟩ := hx
        exact ⟨q, by change cdf (η x) q ≤ 0; rw [cdf_eq_real, measureReal_def, hq]; simp⟩
      simp only [hx, true_and, not_true_eq_false, false_and, or_false]
      refine ⟨fun hy ↦ ?_, fun ⟨q, hyq, hq0⟩ ↦ lt_of_lt_of_le hyq (le_csSup (hS_bdd x) ?_)⟩
      · obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup hne hy
        obtain ⟨q, hyq, hqz⟩ := exists_rat_btwn hyz
        refine ⟨q, hyq, ?_⟩
        have h0 : cdf (η x) q = 0 :=
          le_antisymm ((monotone_cdf (η x) hqz.le).trans hz) (cdf_nonneg (η x) q)
        rwa [cdf_eq_real, measureReal_eq_zero_iff] at h0
      · change cdf (η x) q ≤ 0; rw [cdf_eq_real, measureReal_def, hq0]; simp
    · have hemp : {z : ℝ | cdf (η x) z ≤ 0} = ∅ := eq_empty_of_forall_notMem fun z hz ↦ hx <| by
        obtain ⟨q, _, hqz⟩ := exists_rat_btwn (show z - 1 < z by linarith)
        have h0 : cdf (η x) q = 0 :=
          le_antisymm ((monotone_cdf (η x) hqz.le).trans hz) (cdf_nonneg (η x) q)
        rw [cdf_eq_real, measureReal_eq_zero_iff] at h0
        exact ⟨q, h0⟩
      simp [hx, hemp]
  rw [hpre]
  refine (hE.inter (MeasurableSet.iUnion fun q ↦ ?_)).union (hE.compl.inter ?_)
  · by_cases hyq : y < (q : ℝ)
    · simp only [hyq, true_and]
      exact (Kernel.measurable_coe η measurableSet_Iic) (measurableSet_singleton 0)
    · simp only [hyq, false_and, ofPred_false, MeasurableSet.empty]
  · by_cases hy0 : y < (0 : ℝ) <;>
      simp only [hy0, ofPred_true, ofPred_false, MeasurableSet.univ, MeasurableSet.empty]

private lemma measurable_upperQuantileVal {𝒳 : Type*} [MeasurableSpace 𝒳]
    (η : Kernel 𝒳 ℝ) [IsMarkovKernel η] (u_max α : ℝ) :
    Measurable fun x ↦ upperQuantileVal (η x) u_max α := by
  rcases lt_trichotomy α 0 with h0 | rfl | h0
  · have hconst : ∀ x, upperQuantileVal (η x) u_max α = 0 := fun x ↦ by
      rw [upperQuantileVal_of_lt_one (η x) u_max (lt_trans h0 zero_lt_one)]
      have hne : {z : ℝ | cdf (η x) z ≤ α} = ∅ :=
        eq_empty_of_forall_notMem fun z hz ↦ not_lt_of_ge ((cdf_nonneg (η x) z).trans hz) h0
      rw [hne, Real.sSup_empty]
    simp_rw [hconst]; exact measurable_const
  · exact measurable_upperQuantileVal_zero η u_max
  · rcases lt_or_ge α 1 with h1 | h1
    · have heq : (fun x ↦ upperQuantileVal (η x) u_max α) = fun x ↦ (η x).upperQuantile α :=
        funext fun x ↦ upperQuantileVal_eq_measure_upperQuantile (η x) h0 h1
      rw [heq]
      have hη : Measurable fun x ↦ (η x : Measure ℝ) :=
        Measure.measurable_of_measurable_coe _ fun _ hs ↦ Kernel.measurable_coe η hs
      exact (Measure.measurable_upperQuantile_cdf_family (fun x ↦ η x) hη
        fun _ ↦ inferInstance).comp
        (measurable_id.prodMk (measurable_const (a := (⟨α, h0, h1⟩ : Ioo (0 : ℝ) 1))))
    · simp_rw [fun x ↦ upperQuantileVal_of_one_le (η x) u_max h1]; exact measurable_const

private lemma measurable_upperQuantileVal_prod {𝒳 : Type*} [MeasurableSpace 𝒳]
    (η : Kernel 𝒳 ℝ) [IsMarkovKernel η] (u_max : ℝ) :
    Measurable fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦
      upperQuantileVal (η p.1) u_max (1 - (p.2 : ℝ)) := by
  classical
  let f : 𝒳 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦ upperQuantileVal (η p.1) u_max (1 - (p.2 : ℝ))
  let S₀ : Set (𝒳 × Set.Icc (0 : ℝ) 1) := {p | (p.2 : ℝ) = 0}
  let S₁ : Set (𝒳 × Set.Icc (0 : ℝ) 1) := {p | (p.2 : ℝ) = 1}
  let Sm : Set (𝒳 × Set.Icc (0 : ℝ) 1) := {p | (p.2 : ℝ) ∈ Ioo 0 1}
  have hcoe : Measurable fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ) :=
    measurable_subtype_coe.comp measurable_snd
  have hS₀ : MeasurableSet S₀ := hcoe (measurableSet_singleton 0)
  have hS₁ : MeasurableSet S₁ := hcoe (measurableSet_singleton 1)
  have hSm : MeasurableSet Sm := hcoe measurableSet_Ioo
  intro s hs
  have hsplit : f ⁻¹' s = (f ⁻¹' s ∩ S₀) ∪ (f ⁻¹' s ∩ S₁) ∪ (f ⁻¹' s ∩ Sm) := by
    ext p
    simp only [mem_union, mem_inter_iff, mem_preimage, S₀, S₁, Sm, mem_ofPred_eq, mem_Ioo]
    rcases eq_or_lt_of_le p.2.2.1 with hp0 | hp0
    · simp [hp0.symm]
    · rcases eq_or_lt_of_le p.2.2.2 with hp1 | hp1
      · simp [hp1]
      · simp [hp0, hp1, hp0.ne', hp1.ne]
  rw [hsplit]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · have h0 : f ⁻¹' s ∩ S₀ = if u_max ∈ s then S₀ else ∅ := by
      ext p
      by_cases hu : u_max ∈ s
      · simp only [hu, ↓reduceIte, mem_inter_iff, mem_preimage, S₀, mem_ofPred_eq,
          and_iff_right_iff_imp]
        intro hp
        simp [f, hp, hu]
      · simp only [hu, ↓reduceIte, mem_inter_iff, mem_preimage, S₀, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_and]
        intro hf hp
        simp only [f, hp, sub_zero, upperQuantileVal_one] at hf
        exact hu hf
    rw [h0]; split_ifs <;> [exact hS₀; exact MeasurableSet.empty]
  · have h1 : f ⁻¹' s ∩ S₁ =
        ((fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦ upperQuantileVal (η p.1) u_max 0) ⁻¹' s) ∩ S₁ := by
      ext p; simp only [mem_inter_iff, mem_preimage, S₁, mem_ofPred_eq, f]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by simpa [b] using a, b⟩, fun ⟨a, b⟩ ↦ ⟨by simpa [b] using a, b⟩⟩
    rw [h1]
    exact (((measurable_upperQuantileVal η u_max 0).comp measurable_fst) hs).inter hS₁
  · let φ : Sm → 𝒳 × Ioo (0 : ℝ) 1 := fun p ↦
      (p.1.1, ⟨1 - (p.1.2 : ℝ), sub_pos.mpr p.2.2, sub_lt_self 1 p.2.1⟩)
    have hφ : Measurable φ := (measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_const.sub (hcoe.comp measurable_subtype_coe)).subtype_mk)
    have hη : Measurable fun x ↦ (η x : Measure ℝ) :=
      Measure.measurable_of_measurable_coe _ fun _ hs ↦ Kernel.measurable_coe η hs
    have hfam := Measure.measurable_upperQuantile_cdf_family (fun x ↦ η x) hη fun _ ↦ inferInstance
    have hsub : Measurable fun p : Sm ↦ f p.1 := by
      have heq : (fun p : Sm ↦ f p.1) = (fun q ↦ (η q.1).upperQuantile q.2) ∘ φ :=
        funext fun p ↦ upperQuantileVal_eq_measure_upperQuantile (η p.1.1)
          (sub_pos.mpr p.2.2) (sub_lt_self 1 p.2.1)
      rw [heq]; exact hfam.comp hφ
    have himg : f ⁻¹' s ∩ Sm = Subtype.val '' ((fun p : Sm ↦ f p.1) ⁻¹' s) := by
      ext p; simp [and_comm]
    rw [himg]
    exact (MeasurableEmbedding.subtype_coe hSm).measurableSet_image.mpr (hsub hs)

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- For a Markov kernel `κ` and measurable utility `u`, `x ↦ gamma κ u u_max x t a` is
measurable. -/
theorem measurable_gamma (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) (u_max t : ℝ) (a : 𝒜) :
    Measurable fun x ↦ gamma κ u u_max x t a := by
  have hη : Measurable fun y : 𝒜 → 𝒴 ↦ u a (y a) := (hu a).comp (measurable_pi_apply a)
  have _ : IsMarkovKernel (κ.map fun y ↦ u a (y a)) := Kernel.IsMarkovKernel.map κ hη
  have heq : (fun x ↦ gamma κ u u_max x t a) =
      fun x ↦ upperQuantileVal (κ.map (fun y ↦ u a (y a)) x) u_max (1 - t) :=
    funext fun x ↦ by rw [gamma_def, condUtilDist_def, Kernel.map_apply κ hη x]
  rw [heq]; exact measurable_upperQuantileVal (κ.map fun y ↦ u a (y a)) u_max (1 - t)

/-- Joint measurability of `(x, t) ↦ gamma κ u u_max x t a` on `𝒳 × Set.Icc (0 : ℝ) 1`. -/
theorem measurable_gamma_prod (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) (u_max : ℝ) (a : 𝒜) :
    Measurable fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦ gamma κ u u_max p.1 (p.2 : ℝ) a := by
  have hη : Measurable fun y : 𝒜 → 𝒴 ↦ u a (y a) := (hu a).comp (measurable_pi_apply a)
  have _ : IsMarkovKernel (κ.map fun y ↦ u a (y a)) := Kernel.IsMarkovKernel.map κ hη
  have heq : (fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦ gamma κ u u_max p.1 (p.2 : ℝ) a) =
      fun p ↦ upperQuantileVal (κ.map (fun y ↦ u a (y a)) p.1) u_max (1 - (p.2 : ℝ)) :=
    funext fun p ↦ by rw [gamma_def, condUtilDist_def, Kernel.map_apply κ hη p.1]
  rw [heq]; exact measurable_upperQuantileVal_prod (κ.map fun y ↦ u a (y a)) u_max

/-- For a Markov kernel `κ` and measurable utility `u`, `x ↦ theta κ u u_max x t` is
measurable. -/
theorem measurable_theta [Fintype 𝒜] [Nonempty 𝒜] (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) (u_max t : ℝ) :
    Measurable fun x ↦ theta κ u u_max x t := by
  simp_rw [theta_def]
  exact measurable_finset_sup' Finset.univ Finset.univ_nonempty
    (fun a x ↦ gamma κ u u_max x t a) (fun a _ ↦ measurable_gamma κ hu u_max t a)

/-- Joint measurability of `(x, t) ↦ theta κ u u_max x t` on `𝒳 × Set.Icc (0 : ℝ) 1`. -/
theorem measurable_theta_prod [Fintype 𝒜] [Nonempty 𝒜] (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) (u_max : ℝ) :
    Measurable fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦ theta κ u u_max p.1 (p.2 : ℝ) := by
  have heq : (fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦ theta κ u u_max p.1 (p.2 : ℝ)) =
      fun p ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦ gamma κ u u_max p.1 (p.2 : ℝ) a :=
    funext fun p ↦ theta_def κ u u_max p.1 (p.2 : ℝ)
  rw [heq]
  exact measurable_finset_sup' Finset.univ Finset.univ_nonempty
    (fun a (p : 𝒳 × Set.Icc (0 : ℝ) 1) ↦ gamma κ u u_max p.1 (p.2 : ℝ) a)
    fun a _ ↦ measurable_gamma_prod κ hu u_max a

/-- For a Markov kernel `κ` and measurable utility `u`, `x ↦ optAction κ u u_max x t` is
measurable. -/
theorem measurable_optAction [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜]
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    (u_max t : ℝ) :
    Measurable fun x ↦ optAction κ u u_max x t := by
  have heq : (fun x ↦ optAction κ u u_max x t) =
      fun x ↦ finiteArgmax fun a ↦ gamma κ u u_max x t a :=
    funext fun x ↦ optAction_def κ u u_max x t
  rw [heq]; exact measurable_finiteArgmax fun a ↦ measurable_gamma κ hu u_max t a

/-- Joint measurability of `(x, t) ↦ optAction κ u u_max x t` on `𝒳 × Set.Icc (0 : ℝ) 1`. -/
theorem measurable_optAction_prod [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜]
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    (u_max : ℝ) :
    Measurable fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦ optAction κ u u_max p.1 (p.2 : ℝ) := by
  have heq : (fun p : 𝒳 × Set.Icc (0 : ℝ) 1 ↦ optAction κ u u_max p.1 (p.2 : ℝ)) =
      fun p ↦ finiteArgmax fun a ↦ gamma κ u u_max p.1 (p.2 : ℝ) a :=
    funext fun p ↦ optAction_def κ u u_max p.1 (p.2 : ℝ)
  rw [heq]
  exact measurable_finiteArgmax
    (f := fun (p : 𝒳 × Set.Icc (0 : ℝ) 1) a ↦ gamma κ u u_max p.1 (p.2 : ℝ) a)
    fun a ↦ measurable_gamma_prod κ hu u_max a

end Measurability

end ConditionalQuantiles

end Papers.arxiv_2607_02206
