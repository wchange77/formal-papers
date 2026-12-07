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

public import Papers.arxiv_2307_09291.AsymptoticEquivFixedM
public import Papers.arxiv_2307_09291.AsymptoticBHBase
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Asymptotic Equivalence of WCS and BH as `(m, n) → (∞, ∞)`

Formalization of Proposition 3.4(ii) (`\label{prop:asymp_equiv}`, `sec3_method.tex:246-253`,
`appendix.tex:1405-1625`) of Jin and Candès (`arXiv:2307.09291v1`) under standard Lean axioms,
without assuming global atomlessness (`NullSingletonClass`) of `asympNoTiePValLaw`:

1. **Tie-free asymptotic BH ratio and threshold (`asympNoTieBHRatio`, `asympNoTieBHThreshold`,
   `asympNoTiePValLaw_singleton_threshold_eq_zero`)**: the left-neighborhood strict-crossing
   condition automatically forces `Q_XC.real {p | F(V(p)) = t^*} = 0` and
   `t^* = q * G_∞(t^*) > 0`.
2. **Uniform threshold and leave-one-out count convergence (`tendsto_storeyBHThreshold_rand_ae`,
   `tendsto_sSup_storeyBHThreshold_aux_ae`, `tendsto_sSup_wcsLOOCount_div_ae`)**:
   `\eqref{eq:tau_unif}` and `\eqref{eq:conv_Rj}` along `atTop ×ˢ atTop`.
3. **Asymptotic equivalence of `ℛ^{(1)}`, `ℛ_BH`, and `ℛ_homo` (`\label{prop:asymp_equiv}`(ii))**:
   - `tendsto_card_symmDiff_firstStep_bh_div_firstStep_ae`:
     `|ℛ^{(1)} ∆ ℛ_BH| / |ℛ^{(1)}| → 0` a.s.
   - `tendsto_card_symmDiff_firstStep_bh_div_bh_ae`: `|ℛ^{(1)} ∆ ℛ_BH| / |ℛ_BH| → 0` a.s.
   - `tendstoInMeasure_card_symmDiff_firstStep_homo_div_firstStep`:
     `|ℛ^{(1)} ∆ ℛ_homo| / |ℛ^{(1)}| → 0` in probability.
   - `tendstoInMeasure_card_symmDiff_bh_homo_div_bh`:
     `|ℛ_BH ∆ ℛ_homo| / |ℛ_BH| → 0` in probability.
4. **Intended-domain joint witness (`asymp_equiv_witness`)**: explicit covariate-shifted
   `Bool × ℝ` model (`P ≠ Q`, `w b = if b then 3/2 else 1/2`, `Y ~ Unif[0, 1]`,
   `C ~ Unif[0, 1/2]`, `V _ y = y`, `q = 3/4`, `t^* = 3/4`) jointly instantiating every hypothesis
   of both Proposition 3.4(i) and Proposition 3.4(ii).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Statistics
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Tie-Free Asymptotic BH Ratio and Threshold -/

section TieFreeThreshold

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Tie-free asymptotic Benjamini--Hochberg ratio
`t / G_∞(t)` (`appendix.tex:1445`), with `0 / 0 = 0` and `t / 0 = ∞` for `t > 0`. -/
noncomputable def asympNoTieBHRatio (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  if t = 0 then 0 else ENNReal.ofReal t / ENNReal.ofReal (asympNoTiePValCDF Q Q_XC V t)

theorem asympNoTieBHRatio_def (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) :
    asympNoTieBHRatio Q Q_XC V t =
      if t = 0 then 0 else ENNReal.ofReal t / ENNReal.ofReal (asympNoTiePValCDF Q Q_XC V t) := by
  rfl

/-- Tie-free asymptotic Benjamini--Hochberg threshold
`t^* = sup {t ∈ [0, 1] : t / G_∞(t) ≤ q}` (`appendix.tex:1445`). -/
noncomputable def asympNoTieBHThreshold (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ)
    (q : ℝ) : ℝ :=
  sSup {t ∈ Set.Icc (0 : ℝ) 1 | asympNoTieBHRatio Q Q_XC V t ≤ ENNReal.ofReal q}

theorem asympNoTieBHThreshold_def (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (q : ℝ) :
    asympNoTieBHThreshold Q Q_XC V q =
      sSup {t ∈ Set.Icc (0 : ℝ) 1 | asympNoTieBHRatio Q Q_XC V t ≤ ENNReal.ofReal q} := by
  rfl

private lemma asympNoTiePValCDF_nonneg (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) :
    0 ≤ asympNoTiePValCDF Q Q_XC V t := by
  rw [asympNoTiePValCDF_def]; exact measureReal_nonneg

private lemma asympNoTiePValCDF_le_one (Q Q_XC : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q_XC]
    (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) :
    asympNoTiePValCDF Q Q_XC V t ≤ 1 := by
  rw [asympNoTiePValCDF_def]; exact measureReal_le_one

private lemma monotone_asympNoTiePValCDF (Q Q_XC : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q_XC]
    (V : 𝒳 → 𝒴 → ℝ) :
    Monotone (asympNoTiePValCDF Q Q_XC V) := by
  intro a b hab
  rw [asympNoTiePValCDF_def, asympNoTiePValCDF_def]
  exact measureReal_mono fun _ hp ↦ hp.trans hab

theorem asympNoTieBHRatio_le_iff (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ)
    {q : ℝ} (hq : 0 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    asympNoTieBHRatio Q Q_XC V t ≤ ENNReal.ofReal q ↔ t ≤ q * asympNoTiePValCDF Q Q_XC V t := by
  rw [asympNoTieBHRatio_def]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [↓reduceIte, zero_le, true_iff]
    exact mul_nonneg hq (asympNoTiePValCDF_nonneg Q Q_XC V 0)
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    by_cases hcdf0 : asympNoTiePValCDF Q Q_XC V t = 0
    · rw [hcdf0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr ht_pos).ne',
        mul_zero]
      exact ⟨fun htop ↦ absurd (top_unique htop) ENNReal.ofReal_ne_top,
        fun hle ↦ absurd hle ht_pos.not_ge⟩
    · have hcdf_pos : 0 < asympNoTiePValCDF Q Q_XC V t :=
        lt_of_le_of_ne (asympNoTiePValCDF_nonneg Q Q_XC V t) (Ne.symm hcdf0)
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hcdf_pos).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hq hcdf_pos.le)]

theorem asympNoTieBHRatio_lt_iff (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ)
    {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q ↔ t < q * asympNoTiePValCDF Q Q_XC V t := by
  rw [asympNoTieBHRatio_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne']
  by_cases hcdf0 : asympNoTiePValCDF Q Q_XC V t = 0
  · rw [hcdf0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr ht).ne', mul_zero]
    exact ⟨fun htop ↦ absurd htop not_top_lt, fun hlt ↦ absurd hlt ht.not_gt⟩
  · have hcdf_pos : 0 < asympNoTiePValCDF Q Q_XC V t :=
      lt_of_le_of_ne (asympNoTiePValCDF_nonneg Q Q_XC V t) (Ne.symm hcdf0)
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hcdf_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hq.le, ENNReal.ofReal_lt_ofReal_iff (mul_pos hq hcdf_pos)]

/-- Equivalent characterization
`asympNoTieBHThreshold Q Q_XC V q = sup {t ∈ [0, 1] : t ≤ q * G_∞(t)}` for `0 ≤ q`. -/
theorem asympNoTieBHThreshold_eq_sSup_le_mul (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ)
    {q : ℝ} (hq : 0 ≤ q) :
    asympNoTieBHThreshold Q Q_XC V q =
      sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * asympNoTiePValCDF Q Q_XC V t} := by
  rw [asympNoTieBHThreshold_def]
  congr 1; ext t
  exact and_congr_right fun ht ↦ asympNoTieBHRatio_le_iff Q Q_XC V hq ht.1

/-- Under the left-neighborhood strict-crossing condition at `t^* = asympNoTieBHThreshold`, the
asymptotic tie-free p-value law assigns zero probability to `{t^*}` and satisfies the fixed-point
identity `t^* = q * asympNoTiePValCDF Q Q_XC V t^*` with `0 < t^* < 1` (`appendix.tex:1476`). -/
theorem asympNoTiePValLaw_singleton_threshold_eq_zero
    (Q Q_XC : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q_XC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    let t_star := asympNoTieBHThreshold Q Q_XC V q
    Q_XC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) = t_star} = 0 ∧
      t_star = q * asympNoTiePValCDF Q Q_XC V t_star ∧
      0 < t_star ∧ t_star < 1 := by
  intro t_star
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * asympNoTiePValCDF Q Q_XC V t}
  have ht_eq : t_star = sSup S := asympNoTieBHThreshold_eq_sSup_le_mul Q Q_XC V hq.1.le
  obtain ⟨t', ht'_mem, ht'_lt⟩ := hex
  have ht'_S : t' ∈ S := ⟨⟨ht'_mem.1.le, ht'_mem.2⟩,
    ((asympNoTieBHRatio_lt_iff Q Q_XC V hq.1 ht'_mem.1).mp ht'_lt).le⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have ht_pos : 0 < t_star := ht'_mem.1.trans_le (ht_eq ▸ le_csSup hS_bdd ht'_S)
  have ht_le_q : t_star ≤ q := by
    rw [ht_eq]
    refine csSup_le ⟨t', ht'_S⟩ fun t ht ↦ ?_
    have h1 := asympNoTiePValCDF_le_one Q Q_XC V t
    nlinarith [ht.2, hq.1]
  have ht_lt1 : t_star < 1 := ht_le_q.trans_lt hq.2
  have h_le_lt : t_star ≤ q * Q_XC.real
      {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) < t_star} := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t, ht_Ioo, ht_lt⟩ := hleft (min ε (t_star / 2)) (lt_min hε (half_pos ht_pos))
    have ht_p : 0 < t := by linarith [ht_Ioo.1, min_le_right ε (t_star / 2)]
    have htm : t < q * asympNoTiePValCDF Q Q_XC V t :=
      (asympNoTieBHRatio_lt_iff Q Q_XC V hq.1 ht_p).mp ht_lt
    have h_mono : asympNoTiePValCDF Q Q_XC V t ≤ Q_XC.real
        {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) < t_star} := by
      rw [asympNoTiePValCDF_def]
      exact measureReal_mono fun _ hp ↦ lt_of_le_of_lt hp ht_Ioo.2
    have h1 : t_star - ε < t := lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) t_star) ht_Ioo.1
    nlinarith [hq.1]
  have h_ge_le : q * asympNoTiePValCDF Q Q_XC V t_star ≤ t_star := by
    by_contra hlt
    push Not at hlt
    set δ := min ((1 - t_star) / 2) ((q * asympNoTiePValCDF Q Q_XC V t_star - t_star) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    set s := t_star + δ
    have hs_S : s ∈ S := by
      have hs_le1 : s ≤ 1 := by
        linarith [min_le_left ((1 - t_star) / 2)
          ((q * asympNoTiePValCDF Q Q_XC V t_star - t_star) / 2)]
      refine ⟨⟨by linarith, hs_le1⟩, ?_⟩
      have h_mono : asympNoTiePValCDF Q Q_XC V t_star ≤ asympNoTiePValCDF Q Q_XC V s :=
        monotone_asympNoTiePValCDF Q Q_XC V (by linarith)
      have hs_lt : s < q * asympNoTiePValCDF Q Q_XC V t_star := by
        linarith [min_le_right ((1 - t_star) / 2)
          ((q * asympNoTiePValCDF Q Q_XC V t_star - t_star) / 2)]
      nlinarith [hq.1]
    have hs_le : s ≤ t_star := ht_eq ▸ le_csSup hS_bdd hs_S
    linarith
  have h_split : asympNoTiePValCDF Q Q_XC V t_star =
      Q_XC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) < t_star} +
      Q_XC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) = t_star} := by
    rw [asympNoTiePValCDF_def]
    have h_union : {p : 𝒳 × 𝒴 | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) ≤ t_star} =
        {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) < t_star} ∪
        {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) = t_star} := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; exact le_iff_lt_or_eq
    have h_disj : Disjoint
        {p : 𝒳 × 𝒴 | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) < t_star}
        {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) = t_star} :=
      Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ (ne_of_lt h1) h2
    have h_eq_meas : MeasurableSet
        {p : 𝒳 × 𝒴 | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) = t_star} :=
      measurableSet_eq_fun (measurable_cdf_comp_score Q hV) measurable_const
    rw [h_union, measureReal_union h_disj h_eq_meas]
  have h_atom_nn : 0 ≤ Q_XC.real
      {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) = t_star} := measureReal_nonneg
  have h_atom_zero : Q_XC.real
      {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) = t_star} = 0 := by
    nlinarith [hq.1]
  exact ⟨h_atom_zero, by nlinarith, ht_pos, ht_lt1⟩

end TieFreeThreshold

/-! ### Section 2: Continuity at `t^*` and Uniform Convergence (`\eqref{eq:tau_unif}`,
`\eqref{eq:conv_Rj}`) -/

section UniformThresholdAndCount

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

private lemma isProbabilityMeasure_of_map_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = ν) :
    IsProbabilityMeasure ν :=
  ⟨by rw [← hmap 0, Measure.map_apply (hX 0) MeasurableSet.univ]; simp⟩

private lemma continuousAt_cdf_of_atom_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : ν.real {t} = 0) : ContinuousAt (cdf ν) t := by
  have h0 : ν {t} = 0 := by
    have hr : (ν {t}).toReal = 0 := ht
    exact (ENNReal.toReal_eq_zero_iff (ν {t})).mp hr |>.resolve_right (measure_ne_top ν {t})
  exact (Measure.continuousAt_cdf_iff ν t).mpr h0

private lemma continuousAt_asympNoTiePValCDF_of_singleton_zero
    (Q Q_XC : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q_XC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {t : ℝ} (ht : Q_XC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) = t} = 0) :
    ContinuousAt (asympNoTiePValCDF Q Q_XC V) t := by
  have hν_prob := isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
  have hsing : (asympNoTiePValLaw Q Q_XC V).real {t} = 0 := by
    rw [asympNoTiePValLaw_def, map_measureReal_apply (measurable_cdf_comp_score Q hV)
      (measurableSet_singleton t)]
    exact ht
  have heq : asympNoTiePValCDF Q Q_XC V = cdf (asympNoTiePValLaw Q Q_XC V) :=
    funext (asympNoTiePValCDF_eq_cdf Q Q_XC hV)
  rw [heq]
  exact continuousAt_cdf_of_atom_zero (asympNoTiePValLaw Q Q_XC V) hsing

private lemma abs_empCDF_sub_le_one {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (t : ℝ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |((k : ℝ))⁻¹ * (∑ l : Fin k, if p l ≤ t then (1 : ℝ) else 0) - c| ≤ 1 := by
  have h0 : 0 ≤ ((k : ℝ))⁻¹ * ∑ l : Fin k, if p l ≤ t then (1 : ℝ) else 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have h1 : ((k : ℝ))⁻¹ * (∑ l : Fin k, if p l ≤ t then (1 : ℝ) else 0) ≤ 1 := by
    have hsum : (∑ l : Fin k, if p l ≤ t then (1 : ℝ) else 0) ≤ (k : ℝ) := by
      calc (∑ l : Fin k, if p l ≤ t then (1 : ℝ) else 0)
        _ ≤ ∑ _ : Fin k, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (k : ℝ) := by simp
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using hsum)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bddAbove_empCDF_diff {m : ℕ} (G : ℝ → ℝ) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1)
    (p : Fin (m + 1) → ℝ) :
    BddAbove (Set.range fun s : ℝ ↦
      |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p l ≤ s then (1 : ℝ) else 0) - G s|) :=
  ⟨1, by rintro _ ⟨s, rfl⟩; exact abs_empCDF_sub_le_one (Nat.succ_pos m) p s (hG0 s) (hG1 s)⟩

/-- Deterministic perturbation lemma for Storey's BH threshold (`\eqref{eq:tau_unif}`). -/
private lemma abs_storeyBHThreshold_sub_lt_of_perturbation {m : ℕ} (ν : Measure ℝ)
    {q t_star : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {ε ε₀ t₁ η_l t₂ γ_u δ_u : ℝ} (_hε : 0 < ε) (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ ≤ ε / 2)
    (ht₁_gt : t_star - ε₀ < t₁) (hη_l_pos : 0 < η_l) (ht₂_eq : t₂ = t₁ + η_l)
    (ht₁_nonneg : 0 ≤ t₁) (ht₂_le1 : t₂ ≤ 1)
    (hγ_u_pos : 0 < γ_u) (_hδ_u_pos : 0 < δ_u)
    (h_upper : ∀ t ∈ Set.Icc (t_star + ε₀) 1, q * cdf ν (t + δ_u) ≤ t - γ_u)
    (q_val p_inf : Fin (m + 1) → ℝ) {δ ks : ℝ}
    (hδ_lt : δ < min η_l δ_u)
    (hpert : ∀ l : Fin (m + 1), |q_val l - p_inf l| ≤ δ)
    (hks_lt : ks < min ((q * cdf ν t₁ - t₂) / (2 * q)) (γ_u / (2 * q)))
    (hks_bound : sSup (Set.range fun s : ℝ ↦
      |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_inf l ≤ s then (1 : ℝ) else 0) -
        cdf ν s|) ≤ ks) :
    |storeyBHThreshold q q_val - t_star| < ε := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hbdd_ks := bddAbove_empCDF_diff (cdf ν) (cdf_nonneg ν) (cdf_le_one ν) p_inf
  have h_emp_t₁ : cdf ν t₁ - ks ≤
      ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_inf l ≤ t₁ then (1 : ℝ) else 0) := by
    have hdiff : |((m + 1 : ℕ) : ℝ)⁻¹ *
        (∑ l : Fin (m + 1), if p_inf l ≤ t₁ then (1 : ℝ) else 0) - cdf ν t₁| ≤ ks :=
      (le_csSup hbdd_ks ⟨t₁, rfl⟩).trans hks_bound
    linarith [(abs_le.mp hdiff).1]
  have h_sum_t₂ : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_inf l ≤ t₁ then (1 : ℝ) else 0) ≤
      ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if q_val l ≤ t₂ then (1 : ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
    have hq_le : q_val l ≤ p_inf l + δ := by linarith [(abs_le.mp (hpert l)).2]
    have hδ_lt_η : δ < η_l := hδ_lt.trans_le (min_le_left _ _)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (by linarith)
    · exact zero_le_one
    · exact le_rfl
  have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, ht₂_le1⟩
  have h_t₂_cond : ((m + 1 : ℕ) : ℝ) * t₂ ≤
      q * ∑ l : Fin (m + 1), if q_val l ≤ t₂ then (1 : ℝ) else 0 := by
    have hks_nn : 0 ≤ ks := (abs_nonneg _).trans ((le_csSup hbdd_ks ⟨0, rfl⟩).trans hks_bound)
    have hks1 : ks < (q * cdf ν t₁ - t₂) / (2 * q) := hks_lt.trans_le (min_le_left _ _)
    have h_mul : q * (cdf ν t₁ - ks) > t₂ := by
      have h2q : q * ks < (q * cdf ν t₁ - t₂) / 2 := by
        rw [lt_div_iff₀ (by linarith [hq.1])] at hks1
        linarith
      have hqks_nn : 0 ≤ q * ks := mul_nonneg hq.1.le hks_nn
      linarith
    have h_avg : t₂ ≤ q * (((m + 1 : ℕ) : ℝ)⁻¹ *
        ∑ l : Fin (m + 1), if q_val l ≤ t₂ then (1 : ℝ) else 0) :=
      h_mul.le.trans (mul_le_mul_of_nonneg_left (h_emp_t₁.trans h_sum_t₂) hq.1.le)
    have h_mul_m := mul_le_mul_of_nonneg_left h_avg hm_pos.le
    calc ((m + 1 : ℕ) : ℝ) * t₂
      _ ≤ ((m + 1 : ℕ) : ℝ) * (q * (((m + 1 : ℕ) : ℝ)⁻¹ *
          ∑ l : Fin (m + 1), if q_val l ≤ t₂ then (1 : ℝ) else 0)) := h_mul_m
      _ = q * ∑ l : Fin (m + 1), if q_val l ≤ t₂ then (1 : ℝ) else 0 := by
          field_simp [hm_pos.ne']
  have h_tau_ge : t₂ ≤ storeyBHThreshold q q_val :=
    le_storeyBHThreshold_of_le q_val ht₂_mem h_t₂_cond
  have h_tau_gt : t_star - ε < storeyBHThreshold q q_val := by
    have ht₂_gt : t_star - ε < t₂ := by linarith
    exact lt_of_lt_of_le ht₂_gt h_tau_ge
  have h_tau_lt : storeyBHThreshold q q_val < t_star + ε := by
    have h_no_above : ∀ t ∈ Set.Icc (t_star + ε₀) 1,
        (q * ∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0) < ((m + 1 : ℕ) : ℝ) * t := by
      intro t ht
      have h_emp_t : ((m + 1 : ℕ) : ℝ)⁻¹ *
          (∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0) ≤
          ((m + 1 : ℕ) : ℝ)⁻¹ *
            (∑ l : Fin (m + 1), if p_inf l ≤ t + δ_u then (1 : ℝ) else 0) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
        have hp_le : p_inf l ≤ q_val l + δ := by linarith [(abs_le.mp (hpert l)).1]
        have hδ_lt_u : δ < δ_u := hδ_lt.trans_le (min_le_right _ _)
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; exact h2 (by linarith)
        · exact zero_le_one
        · exact le_rfl
      have h_ks_t : ((m + 1 : ℕ) : ℝ)⁻¹ *
          (∑ l : Fin (m + 1), if p_inf l ≤ t + δ_u then (1 : ℝ) else 0) ≤
          cdf ν (t + δ_u) + ks := by
        have hdiff : |((m + 1 : ℕ) : ℝ)⁻¹ *
            (∑ l : Fin (m + 1), if p_inf l ≤ t + δ_u then (1 : ℝ) else 0) -
            cdf ν (t + δ_u)| ≤ ks :=
          (le_csSup hbdd_ks ⟨t + δ_u, rfl⟩).trans hks_bound
        linarith [(abs_le.mp hdiff).2]
      have hks2 : ks < γ_u / (2 * q) := hks_lt.trans_le (min_le_right _ _)
      have hqks : q * ks < γ_u / 2 := by
        rw [lt_div_iff₀ (by linarith [hq.1])] at hks2
        linarith
      have h_strict_avg : q * (((m + 1 : ℕ) : ℝ)⁻¹ *
          ∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0) < t := by
        have h1 := mul_le_mul_of_nonneg_left (h_emp_t.trans h_ks_t) hq.1.le
        have h2 := h_upper t ht
        linarith
      have h_mul_m := mul_lt_mul_of_pos_left h_strict_avg hm_pos
      calc q * ∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0
        _ = ((m + 1 : ℕ) : ℝ) * (q * (((m + 1 : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0)) := by
            field_simp [hm_pos.ne']
        _ < ((m + 1 : ℕ) : ℝ) * t := h_mul_m
    have hτ_le_bound : storeyBHThreshold q q_val ≤ t_star + ε₀ := by
      rw [storeyBHThreshold_def]
      refine csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
        rw [mul_zero]
        exact mul_nonneg hq.1.le (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)⟩⟩ ?_
      intro t ht
      by_contra ht_gt
      push Not at ht_gt
      exact absurd (h_no_above t ⟨ht_gt.le, ht.1.2⟩) (not_lt.mpr ht.2)
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Compactness gap Lemma: for any `a ∈ (t^*, 1)` and probability measure `ν` with
`t^* = sup {t ∈ [0, 1] : t ≤ q * cdf ν t}`, there exist uniform `γ > 0` and `δ₀ > 0` such that
`q * cdf ν (t + δ₀) ≤ t - γ` for all `t ∈ [a, 1]`. -/
private lemma upper_gap_above_threshold (ν : Measure ℝ)
    {q t_star : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (ht_eq : t_star = sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * cdf ν t}) :
    ∀ a ∈ Set.Ioo t_star 1, ∃ γ > 0, ∃ δ₀ > 0,
      ∀ t ∈ Set.Icc a 1, q * cdf ν (t + δ₀) ≤ t - γ := by
  intro a ha
  have h_pt (s : ℝ) (hs : s ∈ Set.Icc a 1) :
      ∃ r > 0, ∃ γs > 0, ∀ t ∈ Set.Ioo (s - r) (s + r), q * cdf ν (t + r) ≤ t - γs := by
    have hs_gt : t_star < s := lt_of_lt_of_le ha.1 hs.1
    have hs_strict : q * cdf ν s < s := by
      by_contra hle
      push Not at hle
      have ht_nn : 0 ≤ t_star := ht_eq ▸ le_csSup ⟨1, fun _ h ↦ h.1.2⟩
        ⟨⟨le_rfl, zero_le_one⟩, mul_nonneg hq.1.le (cdf_nonneg ν 0)⟩
      have hs_mem : s ∈ {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * cdf ν t} :=
        ⟨⟨by linarith, hs.2⟩, hle⟩
      have hs_le : s ≤ t_star := ht_eq ▸ le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hs_mem
      linarith
    set gap := s - q * cdf ν s
    have hgap_pos : 0 < gap := sub_pos.mpr hs_strict
    have hrc : ContinuousWithinAt (cdf ν) (Set.Ici s) s := (cdf ν).right_continuous s
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hrc (gap / (4 * q)) (div_pos hgap_pos (by linarith [hq.1]))
    set r := min (r₁ / 3) (gap / 4)
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    refine ⟨r, hr_pos, gap / 4, by positivity, fun t ht ↦ ?_⟩
    have h_tr_le : t + r ≤ s + 2 * r := by linarith [ht.2]
    have h_s2r_mem : s + 2 * r ∈ Set.Ici s := Set.mem_Ici.mpr (by linarith)
    have h_s2r_dist : dist (s + 2 * r) s < r₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith [min_le_left (r₁ / 3) (gap / 4)]
    have hcdf_close := hr₁ h_s2r_mem h_s2r_dist
    rw [Real.dist_eq] at hcdf_close
    have hcdf_mono : cdf ν (t + r) ≤ cdf ν (s + 2 * r) := monotone_cdf ν h_tr_le
    have hcdf_ub : cdf ν (t + r) ≤ cdf ν s + gap / (4 * q) := by
      linarith [(abs_lt.mp hcdf_close).2]
    have hq_mul : q * cdf ν (t + r) ≤ q * cdf ν s + gap / 4 := by
      have hm := mul_le_mul_of_nonneg_left hcdf_ub hq.1.le
      have hcalc : q * (cdf ν s + gap / (4 * q)) = q * cdf ν s + gap / 4 := by
        field_simp [hq.1.ne']
      linarith
    have ht_lb : s - gap / 4 ≤ t := by linarith [ht.1, min_le_right (r₁ / 3) (gap / 4)]
    linarith
  choose r hr_pos γs hγs_pos hball using fun s : {x // x ∈ Set.Icc a 1} ↦ h_pt s.1 s.2
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : {x // x ∈ Set.Icc a 1} ↦ Set.Ioo (s.1 - r s) (s.1 + r s))
    (fun _ ↦ isOpen_Ioo)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
      simp only [mem_Ioo]; constructor <;> linarith [hr_pos ⟨x, hx⟩]⟩)
  have hF_ne : F.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have ha_mem : a ∈ Set.Icc a 1 := ⟨le_rfl, ha.2.le⟩
    have := hF_cov ha_mem
    simp [h0] at this
  set γ := F.inf' hF_ne γs
  set δ₀ := F.inf' hF_ne r
  have hγ_pos : 0 < γ := (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hγs_pos s
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hr_pos s
  refine ⟨γ, hγ_pos, δ₀, hδ₀_pos, fun t ht ↦ ?_⟩
  obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF_cov ht)
  have hδ_le : δ₀ ≤ r s := Finset.inf'_le r hsF
  have hγ_le : γ ≤ γs s := Finset.inf'_le γs hsF
  have hmono : cdf ν (t + δ₀) ≤ cdf ν (t + r s) := monotone_cdf ν (by linarith)
  have h1 := hball s t hts
  nlinarith [hq.1]

/-- **`\eqref{eq:tau_unif}` (BH threshold convergence, `appendix.tex:1452`)**:
under covariate shift, uniformly bounded weights `w ≤ M`, atomless score law
`Q.map (Function.uncurry V)`, and the threshold crossing hypotheses `hex` and `hleft`, the Storey
BH threshold of the randomized weighted conformal p-values converges almost surely to
`t^* = asympNoTieBHThreshold Q Q_XC V q` along `atTop ×ˢ atTop`, without assuming global
atomlessness of `asympNoTiePValLaw`. -/
theorem tendsto_storeyBHThreshold_rand_ae
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {X_testC : ℕ → Ω → 𝒳 × 𝒴} (hX_meas : ∀ l, Measurable (X_testC l))
    (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ)
    {U : ℕ → Ω → ℝ} (hU : ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ storeyBHThreshold q (fun j : Fin (mn.1 + 1) ↦
        randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (X_testC j ω).1 (X_testC j ω).2 (U j ω)))
      (atTop ×ˢ atTop) (𝓝 (asympNoTieBHThreshold Q Q_XC V q)) := by
  have hQ_prob : IsProbabilityMeasure Q := h.isProbabilityMeasure_right
  have hQXC_prob : IsProbabilityMeasure Q_XC := isProbabilityMeasure_of_map_zero hX_meas hX_map
  set ν := asympNoTiePValLaw Q Q_XC V
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
  set t_star := asympNoTieBHThreshold Q Q_XC V q
  obtain ⟨_, _, ht_pos, ht_lt1⟩ :=
    asympNoTiePValLaw_singleton_threshold_eq_zero Q Q_XC hV hq hex hleft
  have ht_eq : t_star = sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * cdf ν t} := by
    dsimp only [t_star, ν]
    rw [asympNoTieBHThreshold_eq_sSup_le_mul Q Q_XC V hq.1.le]
    congr 1; ext t; simp_rw [asympNoTiePValCDF_eq_cdf Q Q_XC hV]
  have h_upper_gap := upper_gap_above_threshold ν hq ht_eq
  filter_upwards [tendsto_sSup_empCDF_asympNoTie_ae Q hV hX_meas hX_map hX_indep,
    tendsto_sSup_randWeightedConformalPVal_indexed_ae h hZ_cal hZ_map hZ_indep hV hM hwM
      (fun j ω ↦ (X_testC j ω).1) (fun j ω ↦ (X_testC j ω).2) hU, hU] with ω hgc hpert_n hUω
  simp_rw [asympNoTiePValCDF_eq_cdf Q Q_XC hV] at hgc
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε₀ := min (ε / 2) (min (t_star / 2) ((1 - t_star) / 2))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (lt_min (half_pos ht_pos) (by linarith))
  have hε₀_lt1 : t_star + ε₀ < 1 := by
    have hle : ε₀ ≤ (1 - t_star) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨t₁, ht₁_Ioo, ht₁_lt⟩ := hleft ε₀ hε₀_pos
  have ht₁_pos : 0 < t₁ := by
    have hε₀_le : ε₀ ≤ t_star / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht₁_Ioo.1]
  have ht₁_mul : t₁ < q * cdf ν t₁ := by
    rw [← asympNoTiePValCDF_eq_cdf Q Q_XC hV t₁]
    exact (asympNoTieBHRatio_lt_iff Q Q_XC V hq.1 ht₁_pos).mp ht₁_lt
  set η_l := min ((t_star - t₁) / 2) ((q * cdf ν t₁ - t₁) / 2)
  have hη_l_pos : 0 < η_l := lt_min (by linarith [ht₁_Ioo.2]) (by linarith)
  set t₂ := t₁ + η_l
  have ht₂_le1 : t₂ ≤ 1 := by
    linarith [ht₁_Ioo.2, min_le_left ((t_star - t₁) / 2) ((q * cdf ν t₁ - t₁) / 2)]
  have ht₂_gap : 0 < q * cdf ν t₁ - t₂ := by
    linarith [min_le_right ((t_star - t₁) / 2) ((q * cdf ν t₁ - t₁) / 2)]
  obtain ⟨γ_u, hγ_u_pos, δ_u, hδ_u_pos, h_upper⟩ := h_upper_gap (t_star + ε₀)
    ⟨by linarith, hε₀_lt1⟩
  set δ_tol := min η_l δ_u
  set ks_tol := min ((q * cdf ν t₁ - t₂) / (2 * q)) (γ_u / (2 * q))
  have hδ_tol_pos : 0 < δ_tol := lt_min hη_l_pos hδ_u_pos
  have hks_tol_pos : 0 < ks_tol := lt_min (div_pos ht₂_gap (by linarith [hq.1]))
    (div_pos hγ_u_pos (by linarith [hq.1]))
  have hev_m := hgc.eventually (Metric.ball_mem_nhds 0 hks_tol_pos)
  have hev_n := hpert_n.eventually (Metric.ball_mem_nhds 0 hδ_tol_pos)
  rw [Filter.eventually_prod_iff]
  refine ⟨_, hev_m, _, hev_n, fun {m} hm {n} hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hm hn
  rw [Real.dist_eq]
  set δ_n := sSup (Set.range fun j : ℕ ↦
    |randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
        (X_testC j ω).1 (X_testC j ω).2 (U j ω) -
      cdf (Q.map (Function.uncurry V)) (V (X_testC j ω).1 (X_testC j ω).2)|)
  have hδ_bdd : BddAbove (Set.range fun j : ℕ ↦
      |randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
          (X_testC j ω).1 (X_testC j ω).2 (U j ω) -
        cdf (Q.map (Function.uncurry V)) (V (X_testC j ω).1 (X_testC j ω).2)|) :=
    ⟨2, by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [randWeightedConformalPVal_def]
      refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [cdf_nonneg (Q.map (Function.uncurry V))
        (V (X_testC j ω).1 (X_testC j ω).2), cdf_le_one (Q.map (Function.uncurry V))
        (V (X_testC j ω).1 (X_testC j ω).2),
        randWeightedPValFromScores_nonneg (fun i ↦ h.weight_nonneg (Z_cal i ω).1)
          (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) (h.weight_nonneg (X_testC j ω).1)
          (V (X_testC j ω).1 (X_testC j ω).2) (hUω j).1,
        randWeightedPValFromScores_le_one (fun i ↦ h.weight_nonneg (Z_cal i ω).1)
          (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) (h.weight_nonneg (X_testC j ω).1)
          (V (X_testC j ω).1 (X_testC j ω).2) (hUω j).2]⟩
  have hδ_n_nn : 0 ≤ δ_n := (abs_nonneg _).trans (le_csSup hδ_bdd ⟨0, rfl⟩)
  have hδ_n_lt : δ_n < δ_tol := by rwa [abs_of_nonneg hδ_n_nn] at hn
  set ks_m := sSup (Set.range fun s : ℝ ↦
    |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1),
      if cdf (Q.map (Function.uncurry V)) (V (X_testC l ω).1 (X_testC l ω).2) ≤ s
      then (1 : ℝ) else 0) - cdf ν s|)
  have hks_m_nn : 0 ≤ ks_m :=
    (abs_nonneg _).trans (le_csSup (bddAbove_empCDF_diff (cdf ν) (cdf_nonneg ν) (cdf_le_one ν) _)
      ⟨0, rfl⟩)
  have hks_m_lt : ks_m < ks_tol := by rwa [abs_of_nonneg hks_m_nn] at hm
  exact abs_storeyBHThreshold_sub_lt_of_perturbation ν hq hε hε₀_pos (min_le_left _ _)
    (by linarith [ht₁_Ioo.1]) hη_l_pos rfl ht₁_pos.le ht₂_le1 hγ_u_pos hδ_u_pos h_upper
    (fun j : Fin (m + 1) ↦ randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (X_testC j ω).1 (X_testC j ω).2 (U j ω))
    (fun j : Fin (m + 1) ↦ cdf (Q.map (Function.uncurry V)) (V (X_testC j ω).1 (X_testC j ω).2))
    hδ_n_lt (fun l ↦ le_csSup hδ_bdd ⟨(l : ℕ), rfl⟩) hks_m_lt le_rfl

/-- **`\eqref{eq:tau_unif}` (uniform auxiliary LOO BH threshold convergence,
`appendix.tex:1452`)**:
uniformly over `j : Fin (mn.1 + 1)`, `storeyBHThreshold q (auxWeightedPValVec ... j)` converges
almost surely to `t^* = asympNoTieBHThreshold Q Q_XC V q` along `atTop ×ˢ atTop`. -/
theorem tendsto_sSup_storeyBHThreshold_aux_ae
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {X_testC : ℕ → Ω → 𝒳 × 𝒴} (hX_meas : ∀ l, Measurable (X_testC l))
    (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ sSup (Set.range fun j : Fin (mn.1 + 1) ↦
        |storeyBHThreshold q (auxWeightedPValVec w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j) -
          asympNoTieBHThreshold Q Q_XC V q|))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hQ_prob : IsProbabilityMeasure Q := h.isProbabilityMeasure_right
  have hQXC_prob : IsProbabilityMeasure Q_XC := isProbabilityMeasure_of_map_zero hX_meas hX_map
  set ν := asympNoTiePValLaw Q Q_XC V
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
  set t_star := asympNoTieBHThreshold Q Q_XC V q
  obtain ⟨_, _, ht_pos, ht_lt1⟩ :=
    asympNoTiePValLaw_singleton_threshold_eq_zero Q Q_XC hV hq hex hleft
  have ht_eq : t_star = sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * cdf ν t} := by
    dsimp only [t_star, ν]
    rw [asympNoTieBHThreshold_eq_sSup_le_mul Q Q_XC V hq.1.le]
    congr 1; ext t; simp_rw [asympNoTiePValCDF_eq_cdf Q Q_XC hV]
  have h_upper_gap := upper_gap_above_threshold ν hq ht_eq
  filter_upwards [tendsto_sSup_empCDF_asympNoTie_ae Q hV hX_meas hX_map hX_indep,
    tendsto_sSup_auxWeightedPVal_indexed_ae h hZ_cal hZ_map hZ_indep hV hM hwM
      (fun j ω ↦ (X_testC j ω).1) (fun j ω ↦ (X_testC j ω).2)] with ω hgc hpert_n
  simp_rw [asympNoTiePValCDF_eq_cdf Q Q_XC hV] at hgc
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε₀ := min (ε / 4) (min (t_star / 2) ((1 - t_star) / 2))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (lt_min (half_pos ht_pos) (by linarith))
  have hε₀_lt1 : t_star + ε₀ < 1 := by
    have hle : ε₀ ≤ (1 - t_star) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨t₁, ht₁_Ioo, ht₁_lt⟩ := hleft ε₀ hε₀_pos
  have ht₁_pos : 0 < t₁ := by
    have hε₀_le : ε₀ ≤ t_star / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht₁_Ioo.1]
  have ht₁_mul : t₁ < q * cdf ν t₁ := by
    rw [← asympNoTiePValCDF_eq_cdf Q Q_XC hV t₁]
    exact (asympNoTieBHRatio_lt_iff Q Q_XC V hq.1 ht₁_pos).mp ht₁_lt
  set η_l := min ((t_star - t₁) / 2) ((q * cdf ν t₁ - t₁) / 2)
  have hη_l_pos : 0 < η_l := lt_min (by linarith [ht₁_Ioo.2]) (by linarith)
  set t₂ := t₁ + η_l
  have ht₂_le1 : t₂ ≤ 1 := by
    linarith [ht₁_Ioo.2, min_le_left ((t_star - t₁) / 2) ((q * cdf ν t₁ - t₁) / 2)]
  have ht₂_gap : 0 < q * cdf ν t₁ - t₂ := by
    linarith [min_le_right ((t_star - t₁) / 2) ((q * cdf ν t₁ - t₁) / 2)]
  obtain ⟨γ_u, hγ_u_pos, δ_u, hδ_u_pos, h_upper⟩ := h_upper_gap (t_star + ε₀)
    ⟨by linarith, hε₀_lt1⟩
  set δ_tol := min η_l δ_u
  set ks_tol := min ((q * cdf ν t₁ - t₂) / (4 * q)) (γ_u / (4 * q))
  have hδ_tol_pos : 0 < δ_tol := lt_min hη_l_pos hδ_u_pos
  have hks_tol_pos : 0 < ks_tol := lt_min (div_pos ht₂_gap (by linarith [hq.1]))
    (div_pos hγ_u_pos (by linarith [hq.1]))
  have hev_m1 := hgc.eventually (Metric.ball_mem_nhds 0 hks_tol_pos)
  have hev_m2 : ∀ᶠ m : ℕ in atTop, ((m + 1 : ℕ) : ℝ)⁻¹ < ks_tol :=
    (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1))).eventually (Iio_mem_nhds hks_tol_pos)
  have hev_n := hpert_n.eventually (Metric.ball_mem_nhds 0 hδ_tol_pos)
  rw [Filter.eventually_prod_iff]
  refine ⟨_, hev_m1.and hev_m2, _, hev_n, fun {m} ⟨hm1, hm2⟩ {n} hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hm1 hn
  set S_range := Set.range fun j : Fin (m + 1) ↦
    |storeyBHThreshold q (auxWeightedPValVec w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
        (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j) - t_star|
  have hS_bdd : BddAbove S_range := ⟨1, by
    rintro _ ⟨j, rfl⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [storeyBHThreshold_nonneg ⟨hq.1, hq.2.le⟩
        (auxWeightedPValVec w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
          (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j), ht_lt1]
    · linarith [storeyBHThreshold_le_one ⟨hq.1, hq.2.le⟩
        (auxWeightedPValVec w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
          (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j), ht_pos]⟩
  have h0_le : 0 ≤ sSup S_range := (abs_nonneg _).trans (le_csSup hS_bdd ⟨0, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]
  refine lt_of_le_of_lt (csSup_le (Set.range_nonempty _) ?_) (half_lt_self hε)
  rintro _ ⟨j, rfl⟩
  set δ_n := sSup (Set.range fun p : ℕ × ℕ ↦
    |auxWeightedPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
        (X_testC p.1 ω).1 (X_testC p.1 ω).2 (X_testC p.2 ω).1 (X_testC p.2 ω).2 -
      cdf (Q.map (Function.uncurry V)) (V (X_testC p.2 ω).1 (X_testC p.2 ω).2)|)
  have hδ_bdd : BddAbove (Set.range fun p : ℕ × ℕ ↦
      |auxWeightedPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
          (X_testC p.1 ω).1 (X_testC p.1 ω).2 (X_testC p.2 ω).1 (X_testC p.2 ω).2 -
        cdf (Q.map (Function.uncurry V)) (V (X_testC p.2 ω).1 (X_testC p.2 ω).2)|) :=
    ⟨1, by
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [auxWeightedPVal_def]
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [auxWeightedPValFromScores_nonneg (fun i ↦ h.weight_nonneg (Z_cal i ω).1)
          (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2)
          (h.weight_nonneg (X_testC p.1 ω).1)
          (V (X_testC p.1 ω).1 (X_testC p.1 ω).2) (V (X_testC p.2 ω).1 (X_testC p.2 ω).2),
          cdf_le_one (Q.map (Function.uncurry V)) (V (X_testC p.2 ω).1 (X_testC p.2 ω).2)]
      · linarith [auxWeightedPValFromScores_le_one (fun i ↦ h.weight_nonneg (Z_cal i ω).1)
          (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2)
          (h.weight_nonneg (X_testC p.1 ω).1)
          (V (X_testC p.1 ω).1 (X_testC p.1 ω).2) (V (X_testC p.2 ω).1 (X_testC p.2 ω).2),
          cdf_nonneg (Q.map (Function.uncurry V)) (V (X_testC p.2 ω).1 (X_testC p.2 ω).2)]⟩
  have hδ_n_nn : 0 ≤ δ_n := (abs_nonneg _).trans (le_csSup hδ_bdd ⟨(0, 0), rfl⟩)
  have hδ_n_lt : δ_n < δ_tol := by rwa [abs_of_nonneg hδ_n_nn] at hn
  set ks_m := sSup (Set.range fun s : ℝ ↦
    |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1),
      if cdf (Q.map (Function.uncurry V)) (V (X_testC l ω).1 (X_testC l ω).2) ≤ s
      then (1 : ℝ) else 0) - cdf ν s|)
  have hks_m_nn : 0 ≤ ks_m :=
    (abs_nonneg _).trans (le_csSup (bddAbove_empCDF_diff (cdf ν) (cdf_nonneg ν) (cdf_le_one ν) _)
      ⟨0, rfl⟩)
  have hks_m_lt : ks_m < ks_tol := by rwa [abs_of_nonneg hks_m_nn] at hm1
  let p_raw : Fin (m + 1) → ℝ := fun l ↦
    auxWeightedPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (X_testC j ω).1 (X_testC j ω).2 (X_testC l ω).1 (X_testC l ω).2
  let p_vec : Fin (m + 1) → ℝ :=
    auxWeightedPValVec w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j
  let p_inf : Fin (m + 1) → ℝ := fun l ↦
    cdf (Q.map (Function.uncurry V)) (V (X_testC l ω).1 (X_testC l ω).2)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h_vec_le : storeyBHThreshold q p_vec ≥ t₂ := by
    have h_raw_le : storeyBHThreshold q p_raw ≤ storeyBHThreshold q p_vec := by
      rw [storeyBHThreshold_def, storeyBHThreshold_def]
      refine csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
        rw [mul_zero]
        exact mul_nonneg hq.1.le (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)⟩⟩ ?_
      intro t ht
      refine le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩ ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l _ ↦ ?_) hq.1.le)⟩
      by_cases hlj : l = j
      · subst hlj
        have h0 : p_vec l = 0 := auxWeightedPValVec_self _ _ _ _ _ _
        have hp0 : 0 ≤ p_raw l := auxWeightedPValFromScores_nonneg
          (fun i ↦ h.weight_nonneg (Z_cal i ω).1) _ (h.weight_nonneg (X_testC l ω).1) _ _
        by_cases ht0 : p_raw l ≤ t
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h,
            ite_eq_left_iff.mpr fun h ↦ absurd (h0 ▸ hp0.trans ht0) h]
        · split_ifs <;> norm_num
      · have heq : p_vec l = p_raw l := by
          dsimp only [p_vec, p_raw]
          rw [auxWeightedPValVec_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlj]
        simp only [heq, le_rfl]
    have h_bdd_ks := bddAbove_empCDF_diff (cdf ν) (cdf_nonneg ν) (cdf_le_one ν) p_inf
    have h_emp_t₁ : cdf ν t₁ - ks_m ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_inf l ≤ t₁ then (1 : ℝ) else 0) := by
      have hdiff : |((m + 1 : ℕ) : ℝ)⁻¹ *
          (∑ l : Fin (m + 1), if p_inf l ≤ t₁ then (1 : ℝ) else 0) - cdf ν t₁| ≤ ks_m :=
        le_csSup h_bdd_ks ⟨t₁, rfl⟩
      linarith [(abs_le.mp hdiff).1]
    have h_sum_t₂ : ((m + 1 : ℕ) : ℝ)⁻¹ *
        (∑ l : Fin (m + 1), if p_inf l ≤ t₁ then (1 : ℝ) else 0) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_raw l ≤ t₂ then (1 : ℝ) else 0) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
      have hq_le : p_raw l ≤ p_inf l + δ_n := by
        have h_b := le_csSup hδ_bdd ⟨((j : ℕ), (l : ℕ)), rfl⟩
        linarith [(abs_le.mp h_b).2]
      have hδ_lt_η : δ_n < η_l := hδ_n_lt.trans_le (min_le_left _ _)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith)
      · exact zero_le_one
      · exact le_rfl
    have h_t₂_raw : t₂ ≤ storeyBHThreshold q p_raw := by
      refine le_storeyBHThreshold_of_le p_raw ⟨by linarith, ht₂_le1⟩ ?_
      have hks1 : ks_m < (q * cdf ν t₁ - t₂) / (2 * q) :=
        (hks_m_lt.trans_le (min_le_left _ _)).trans (by
          rw [div_lt_div_iff₀ (by linarith [hq.1]) (by linarith [hq.1])]
          nlinarith [hq.1, ht₂_gap])
      have h2q : q * ks_m < (q * cdf ν t₁ - t₂) / 2 := by
        rw [lt_div_iff₀ (by linarith [hq.1])] at hks1; linarith
      have h_avg : t₂ ≤ q * (((m + 1 : ℕ) : ℝ)⁻¹ *
          ∑ l : Fin (m + 1), if p_raw l ≤ t₂ then (1 : ℝ) else 0) :=
        (by linarith [ht₂_gap] : t₂ ≤ q * (cdf ν t₁ - ks_m)).trans
          (mul_le_mul_of_nonneg_left (h_emp_t₁.trans h_sum_t₂) hq.1.le)
      calc ((m + 1 : ℕ) : ℝ) * t₂
        _ ≤ ((m + 1 : ℕ) : ℝ) * (q * (((m + 1 : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (m + 1), if p_raw l ≤ t₂ then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left h_avg hm_pos.le
        _ = q * ∑ l : Fin (m + 1), if p_raw l ≤ t₂ then (1 : ℝ) else 0 := by
          field_simp [hm_pos.ne']
    exact h_t₂_raw.trans h_raw_le
  have h_vec_ub : storeyBHThreshold q p_vec ≤ t_star + ε₀ := by
    rw [storeyBHThreshold_def]
    refine csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
      rw [mul_zero]
      exact mul_nonneg hq.1.le (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)⟩⟩ ?_
    intro t ht
    by_contra ht_gt
    push Not at ht_gt
    have ht_mem : t ∈ Set.Icc (t_star + ε₀) 1 := ⟨ht_gt.le, ht.1.2⟩
    have h_sum_diff : (∑ l : Fin (m + 1), if p_vec l ≤ t then (1 : ℝ) else 0) ≤
        (∑ l : Fin (m + 1), if p_raw l ≤ t then (1 : ℝ) else 0) + 1 := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add Finset.univ
          (fun l : Fin (m + 1) ↦ if p_raw l ≤ t then (1 : ℝ) else 0) (Finset.mem_univ j)]
      have herase : (∑ l ∈ Finset.univ.erase j, if p_vec l ≤ t then (1 : ℝ) else 0) =
          ∑ l ∈ Finset.univ.erase j, if p_raw l ≤ t then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun l hl ↦ by
          have heq : p_vec l = p_raw l := by
            dsimp only [p_vec, p_raw]
            rw [auxWeightedPValVec_def,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hl).1]
          simp only [heq]
      rw [herase]
      have h_le1 : (if p_vec j ≤ t then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h_nn : (0 : ℝ) ≤ if p_raw j ≤ t then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    have h_emp_t : ((m + 1 : ℕ) : ℝ)⁻¹ *
        (∑ l : Fin (m + 1), if p_raw l ≤ t then (1 : ℝ) else 0) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_inf l ≤ t + δ_u then (1 : ℝ) else 0) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
      have hp_le : p_inf l ≤ p_raw l + δ_n := by
        have h_b := le_csSup hδ_bdd ⟨((j : ℕ), (l : ℕ)), rfl⟩
        linarith [(abs_le.mp h_b).1]
      have hδ_lt_u : δ_n < δ_u := hδ_n_lt.trans_le (min_le_right _ _)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith)
      · exact zero_le_one
      · exact le_rfl
    have h_ks_t : ((m + 1 : ℕ) : ℝ)⁻¹ *
        (∑ l : Fin (m + 1), if p_inf l ≤ t + δ_u then (1 : ℝ) else 0) ≤
        cdf ν (t + δ_u) + ks_m := by
      have hdiff : |((m + 1 : ℕ) : ℝ)⁻¹ *
          (∑ l : Fin (m + 1), if p_inf l ≤ t + δ_u then (1 : ℝ) else 0) -
          cdf ν (t + δ_u)| ≤ ks_m :=
        le_csSup (bddAbove_empCDF_diff (cdf ν) (cdf_nonneg ν) (cdf_le_one ν) p_inf)
          ⟨t + δ_u, rfl⟩
      linarith [(abs_le.mp hdiff).2]
    have h_ks_inv : ks_m + ((m + 1 : ℕ) : ℝ)⁻¹ < γ_u / (2 * q) := by
      have h1 : ks_m < γ_u / (4 * q) := hks_m_lt.trans_le (min_le_right _ _)
      have h2 : ((m + 1 : ℕ) : ℝ)⁻¹ < γ_u / (4 * q) := hm2.trans_le (min_le_right _ _)
      have : γ_u / (4 * q) + γ_u / (4 * q) = γ_u / (2 * q) := by field_simp [hq.1.ne']; ring
      linarith
    have hq_ks : q * (ks_m + ((m + 1 : ℕ) : ℝ)⁻¹) < γ_u / 2 := by
      rw [lt_div_iff₀ (by linarith [hq.1])] at h_ks_inv
      linarith
    have h_vec_avg : ((m + 1 : ℕ) : ℝ)⁻¹ *
        (∑ l : Fin (m + 1), if p_vec l ≤ t then (1 : ℝ) else 0) ≤
        cdf ν (t + δ_u) + ks_m + ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have h1 : ((m + 1 : ℕ) : ℝ)⁻¹ *
          (∑ l : Fin (m + 1), if p_vec l ≤ t then (1 : ℝ) else 0) ≤
          ((m + 1 : ℕ) : ℝ)⁻¹ *
            ((∑ l : Fin (m + 1), if p_raw l ≤ t then (1 : ℝ) else 0) + 1) :=
        mul_le_mul_of_nonneg_left h_sum_diff (by positivity)
      rw [mul_add, mul_one] at h1
      linarith
    have h_strict_avg : q * (((m + 1 : ℕ) : ℝ)⁻¹ *
        ∑ l : Fin (m + 1), if p_vec l ≤ t then (1 : ℝ) else 0) < t := by
      have h1 := mul_le_mul_of_nonneg_left h_vec_avg hq.1.le
      have h2 := h_upper t ht_mem
      linarith
    have h_mul_m := mul_lt_mul_of_pos_left h_strict_avg hm_pos
    have h_contr : (q * ∑ l : Fin (m + 1), if p_vec l ≤ t then (1 : ℝ) else 0) <
        ((m + 1 : ℕ) : ℝ) * t := by
      calc q * ∑ l : Fin (m + 1), if p_vec l ≤ t then (1 : ℝ) else 0
        _ = ((m + 1 : ℕ) : ℝ) * (q * (((m + 1 : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (m + 1), if p_vec l ≤ t then (1 : ℝ) else 0)) := by
            field_simp [hm_pos.ne']
        _ < ((m + 1 : ℕ) : ℝ) * t := h_mul_m
    linarith [ht.2]
  have h_tau_gt : t_star - ε / 2 < storeyBHThreshold q p_vec := by
    have ht₂_gt : t_star - ε₀ < t₂ := by linarith [ht₁_Ioo.1]
    have hε₀_le : ε₀ ≤ ε / 4 := min_le_left _ _
    linarith
  have h_tau_lt : storeyBHThreshold q p_vec ≤ t_star + ε / 2 := by
    have hε₀_le : ε₀ ≤ ε / 4 := min_le_left _ _
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
private lemma wcsLOOCount_mul_eq_storeyBHThreshold {n m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ)
    (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : Fin (m + 1) → 𝒳) (c_test : Fin (m + 1) → 𝒴)
    (j : Fin (m + 1)) :
    ((m + 1 : ℕ) : ℝ)⁻¹ * (wcsLOOCount q w V Z_cal X_test c_test j : ℝ) =
      q⁻¹ * storeyBHThreshold q (auxWeightedPValVec w V Z_cal X_test c_test j) ∧
    wcsThreshold q (wcsLOOCount q w V Z_cal X_test c_test) j =
      storeyBHThreshold q (auxWeightedPValVec w V Z_cal X_test c_test j) := by
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul := mul_storeyBHThreshold_eq_mul_card_bhRejectionSet (Nat.succ_pos m) ⟨hq.1, hq.2.le⟩
    (auxWeightedPValVec w V Z_cal X_test c_test j)
  rw [← wcsCalibBHSet_def, ← wcsLOOCount_def] at hmul
  constructor
  · field_simp [hm_ne, hq.1.ne']
    linarith
  · rw [wcsThreshold_def, Fintype.card_fin]
    field_simp [hm_ne]
    exact hmul.symm

/-- **`\eqref{eq:conv_Rj}` (uniform leave-one-out count & threshold convergence,
`appendix.tex:1456-1474`)**:
uniformly over `j : Fin (mn.1 + 1)`, `((mn.1 + 1 : ℕ) : ℝ)⁻¹ * wcsLOOCount q w V ... j` converges
a.s. to `asympNoTiePValCDF Q Q_XC V t^*` and `wcsThreshold q (wcsLOOCount ...) j` converges a.s.
to `t^* = asympNoTieBHThreshold Q Q_XC V q` along `atTop ×ˢ atTop`. -/
theorem tendsto_sSup_wcsLOOCount_div_ae
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {X_testC : ℕ → Ω → 𝒳 × 𝒴} (hX_meas : ∀ l, Measurable (X_testC l))
    (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ sSup (Set.range fun j : Fin (mn.1 + 1) ↦
        |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j : ℝ) -
          asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q)|))
      (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun mn : ℕ × ℕ ↦ sSup (Set.range fun j : Fin (mn.1 + 1) ↦
        |wcsThreshold q (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2)) j -
          asympNoTieBHThreshold Q Q_XC V q|))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hQXC_prob : IsProbabilityMeasure Q_XC := isProbabilityMeasure_of_map_zero hX_meas hX_map
  obtain ⟨_, hfp, ht_pos, ht_lt1⟩ :=
    asympNoTiePValLaw_singleton_threshold_eq_zero Q Q_XC hV hq hex hleft
  have hG_eq : asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q) =
      q⁻¹ * asympNoTieBHThreshold Q Q_XC V q := by
    field_simp [hq.1.ne']; linarith
  filter_upwards [tendsto_sSup_storeyBHThreshold_aux_ae h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_meas hX_map hX_indep hq hex hleft] with ω hω
  refine ⟨?_, ?_⟩
  · have hmul : Tendsto (fun mn : ℕ × ℕ ↦ q⁻¹ * sSup (Set.range fun j : Fin (mn.1 + 1) ↦
        |storeyBHThreshold q (auxWeightedPValVec w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j) -
          asympNoTieBHThreshold Q Q_XC V q|))
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa using hω.const_mul q⁻¹
    refine hmul.congr fun mn ↦ ?_
    have hbdd : BddAbove (Set.range fun j : Fin (mn.1 + 1) ↦
        |storeyBHThreshold q (auxWeightedPValVec w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j) -
          asympNoTieBHThreshold Q Q_XC V q|) := ⟨1, by
      rintro _ ⟨j, rfl⟩
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [storeyBHThreshold_nonneg ⟨hq.1, hq.2.le⟩
          (auxWeightedPValVec w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j), ht_lt1]
      · linarith [storeyBHThreshold_le_one ⟨hq.1, hq.2.le⟩
          (auxWeightedPValVec w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j), ht_pos]⟩
    have h_sup_mul : q⁻¹ * sSup (Set.range fun j : Fin (mn.1 + 1) ↦
          |storeyBHThreshold q (auxWeightedPValVec w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j) -
            asympNoTieBHThreshold Q Q_XC V q|) =
        sSup (Set.range fun j : Fin (mn.1 + 1) ↦
          |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j : ℝ) -
            asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q)|) := by
      have hbdd2 : BddAbove (Set.range fun j : Fin (mn.1 + 1) ↦
          |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j : ℝ) -
            asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q)|) := ⟨2, by
        rintro _ ⟨k, rfl⟩
        have hk_le : ((mn.1 + 1 : ℕ) : ℝ)⁻¹ *
            (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) k : ℝ) ≤ 1 := by
          have h1 : (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) k : ℝ) ≤
              ((mn.1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast wcsLOOCount_le_card q w V _ _ _ k
          rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ((mn.1 + 1 : ℕ) : ℝ))]
          linarith
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [asympNoTiePValCDF_le_one Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q),
            mul_nonneg (by positivity : (0 : ℝ) ≤ ((mn.1 + 1 : ℕ) : ℝ)⁻¹)
              (Nat.cast_nonneg (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
                (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) k))]
        · linarith [asympNoTiePValCDF_nonneg Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q)]⟩
      refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
      · rw [← le_div_iff₀' (inv_pos.mpr hq.1)]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨j, rfl⟩
        rw [le_div_iff₀' (inv_pos.mpr hq.1)]
        refine le_trans ?_ (le_csSup hbdd2 ⟨j, rfl⟩)
        dsimp only
        rw [(wcsLOOCount_mul_eq_storeyBHThreshold hq w V _ _ _ j).1, hG_eq, ← mul_sub,
          abs_mul, abs_of_pos (inv_pos.mpr hq.1)]
      · rintro _ ⟨j, rfl⟩
        dsimp only
        rw [(wcsLOOCount_mul_eq_storeyBHThreshold hq w V _ _ _ j).1, hG_eq, ← mul_sub,
          abs_mul, abs_of_pos (inv_pos.mpr hq.1)]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨j, rfl⟩) (inv_nonneg.mpr hq.1.le)
    exact h_sup_mul
  · refine hω.congr fun mn ↦ congrArg sSup <| Set.ext fun y ↦ ?_
    simp only [Set.mem_range]
    constructor <;> rintro ⟨j, rfl⟩ <;> exact ⟨j, by
      rw [(wcsLOOCount_mul_eq_storeyBHThreshold hq w V _ _ _ j).2]⟩

end UniformThresholdAndCount

end Papers.arxiv_2307_09291
