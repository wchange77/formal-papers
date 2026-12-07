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

public import Papers.arxiv_2307_09291.AlgorithmWCS
public import Papers.arxiv_2307_09291.WeightedBH
public import Papers.arxiv_2307_09291.WeightedULLN

import Mathlib.Probability.Independence.InfinitePi

/-!
# Asymptotic Equivalence Base: Tie-Free Limit Law, Lemma C.4, and Plateau Counterexample

Foundational results for Proposition 3.4 and Appendix C.3 Lemma C.4 of Jin and Candès
(`arXiv:2307.09291v1`), formalized under standard Lean
axioms:

1. **Atomlessness equivalence under covariate shift**: `nullSingletonClass_map_of_isCovariateShift`
   shows `NullSingletonClass (P.map (Function.uncurry V))` is equivalent to
   `NullSingletonClass (Q.map (Function.uncurry V))` under `IsCovariateShift P Q w`.
2. **Tie-free limit p-value law and CDF**: `asympNoTiePValLaw` and `asympNoTiePValCDF`, together
   with `nullSingletonClass_asympNoTiePValLaw_of_strictMono`, `strictMono_cdf_of_measure_Ioo_pos`,
   and the unconditional Glivenko--Cantelli convergence `tendsto_sSup_empCDF_asympNoTie_ae`.
3. **Appendix C.3 Lemma C.4 and plateau counterexample**:
   uniform empirical CDF convergence (`tendsto_sSup_weightedConformalPVal_empCDF_ae`,
   `tendsto_sSup_randWeightedConformalPVal_empCDF_ae`, `tendsto_sSup_auxWeightedPVal_empCDF_ae`,
   `tendsto_sSup_auxWeightedPValVec_empCDF_ae`) under
   `[NullSingletonClass (asympNoTiePValLaw ...)]`, paired with `tau_conv2_plateau_counterexample`
   showing that atomlessness of the score laws alone is insufficient when `cdf (Q.map (uncurry V))`
   has a flat plateau.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Statistics
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Atomlessness equivalence and tie-free limit p-value law -/

section AtomlessAndLimitLaw

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Under `IsCovariateShift P Q w`, `P` and `Q` have identical null measurable sets because
`0 < w x` everywhere. -/
theorem IsCovariateShift.measure_eq_zero_iff {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {s : Set (𝒳 × 𝒴)} (hs : MeasurableSet s) :
    Q s = 0 ↔ P s = 0 := by
  have hw_meas : Measurable fun z : 𝒳 × 𝒴 ↦ ENNReal.ofReal (w z.1) :=
    (h.measurable_weight.comp measurable_fst).ennreal_ofReal
  rw [h.eq_withDensity, withDensity_apply _ hs, lintegral_eq_zero_iff hw_meas]
  rw [Filter.EventuallyEq, ae_iff]
  have h_univ : {z : 𝒳 × 𝒴 | ¬ENNReal.ofReal (w z.1) = (0 : 𝒳 × 𝒴 → ℝ≥0∞) z} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ ne_of_gt (ENNReal.ofReal_pos.mpr (h.weight_pos z.1))
  rw [h_univ, Measure.restrict_apply_univ]

/-- Under `IsCovariateShift P Q w` and measurable `V`, `P.map (Function.uncurry V)` has no atoms
if and only if `Q.map (Function.uncurry V)` has no atoms. -/
theorem nullSingletonClass_map_of_isCovariateShift {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    NullSingletonClass (P.map (Function.uncurry V)) ↔
      NullSingletonClass (Q.map (Function.uncurry V)) := by
  constructor <;> intro hnull <;> refine ⟨fun v ↦ ?_⟩
  · rw [Measure.map_apply hV (measurableSet_singleton v),
      (h.measure_eq_zero_iff (hV (measurableSet_singleton v))).mpr]
    rw [← Measure.map_apply hV (measurableSet_singleton v)]
    exact measure_singleton v
  · rw [Measure.map_apply hV (measurableSet_singleton v),
      ← h.measure_eq_zero_iff (hV (measurableSet_singleton v))]
    rw [← Measure.map_apply hV (measurableSet_singleton v)]
    exact measure_singleton v

/-- Population law of the asymptotic tie-free weighted conformal p-value
`p_j^∞ = F(V(X_{n+j}, c_{n+j}))` under `(X_{n+j}, c_{n+j}) ~ Q_XC` (`appendix.tex:1303`). -/
noncomputable def asympNoTiePValLaw (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) : Measure ℝ :=
  Q_XC.map fun p ↦ cdf (Q.map (Function.uncurry V)) (V p.1 p.2)

/-- Definitional equality for `asympNoTiePValLaw`. -/
theorem asympNoTiePValLaw_def (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) :
    asympNoTiePValLaw Q Q_XC V =
      Q_XC.map fun p ↦ cdf (Q.map (Function.uncurry V)) (V p.1 p.2) := by
  rfl

/-- Population cumulative distribution function `G_∞(t) = ℙ(F(V(X_{n+j}, c_{n+j})) ≤ t)` of the
asymptotic tie-free p-value (`appendix.tex:1416, 1470`). -/
noncomputable def asympNoTiePValCDF (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) : ℝ :=
  Q_XC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) ≤ t}

/-- Definitional equality for `asympNoTiePValCDF`. -/
theorem asympNoTiePValCDF_def (Q Q_XC : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) :
    asympNoTiePValCDF Q Q_XC V t =
      Q_XC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) ≤ t} := by
  rfl

/-- Measurability of the composite asymptotic p-value map `p ↦ cdf (Q.map (uncurry V)) (V p.1 p.2)`.
-/
theorem measurable_cdf_comp_score (Q : Measure (𝒳 × 𝒴)) {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : 𝒳 × 𝒴 ↦ cdf (Q.map (Function.uncurry V)) (V p.1 p.2) :=
  (monotone_cdf _).measurable.comp hV

/-- When `Q_XC` is a probability measure and `V` is measurable, `asympNoTiePValLaw Q Q_XC V` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_asympNoTiePValLaw (Q Q_XC : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure Q_XC] {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    IsProbabilityMeasure (asympNoTiePValLaw Q Q_XC V) := by
  rw [asympNoTiePValLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_cdf_comp_score Q hV) MeasurableSet.univ]; simp⟩

/-- `asympNoTiePValCDF` agrees with `cdf (asympNoTiePValLaw Q Q_XC V)` when `Q_XC` is a probability
measure and `V` is measurable. -/
theorem asympNoTiePValCDF_eq_cdf (Q Q_XC : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q_XC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) (t : ℝ) :
    asympNoTiePValCDF Q Q_XC V t = cdf (asympNoTiePValLaw Q Q_XC V) t := by
  have := isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
  rw [asympNoTiePValCDF_def, cdf_eq_real, asympNoTiePValLaw_def,
    map_measureReal_apply (measurable_cdf_comp_score Q hV) measurableSet_Iic]
  rfl

/-- Sufficient condition for atomlessness of `asympNoTiePValLaw Q Q_XC V`: if `Q_XC.map (uncurry V)`
has no atoms and `cdf (Q.map (uncurry V))` is strictly increasing, then `asympNoTiePValLaw Q Q_XC V`
has no atoms. -/
theorem nullSingletonClass_asympNoTiePValLaw_of_strictMono (Q Q_XC : Measure (𝒳 × 𝒴))
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q_XC.map (Function.uncurry V))]
    (hmono : StrictMono (cdf (Q.map (Function.uncurry V)))) :
    NullSingletonClass (asympNoTiePValLaw Q Q_XC V) := by
  refine ⟨fun y ↦ ?_⟩
  rw [asympNoTiePValLaw_def, Measure.map_apply (measurable_cdf_comp_score Q hV)
    (measurableSet_singleton y)]
  by_cases hy : ∃ v : ℝ, cdf (Q.map (Function.uncurry V)) v = y
  · obtain ⟨v, rfl⟩ := hy
    have hpre : ((fun p : 𝒳 × 𝒴 ↦ cdf (Q.map (Function.uncurry V)) (V p.1 p.2)) ⁻¹'
        {cdf (Q.map (Function.uncurry V)) v}) = Function.uncurry V ⁻¹' {v} := by
      ext ⟨x, y'⟩; simp [hmono.injective.eq_iff]
    rw [hpre, ← Measure.map_apply hV (measurableSet_singleton v)]
    exact measure_singleton v
  · push Not at hy
    have hpre : ((fun p : 𝒳 × 𝒴 ↦ cdf (Q.map (Function.uncurry V)) (V p.1 p.2)) ⁻¹' {y}) = ∅ := by
      ext p; simp [hy]
    simp [hpre]

/-- Every probability measure on `ℝ` charging every nonempty open interval has strictly increasing
cumulative distribution function. -/
theorem strictMono_cdf_of_measure_Ioo_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hpos : ∀ a b : ℝ, a < b → 0 < ν (Set.Ioo a b)) :
    StrictMono (cdf ν) := by
  intro a b hab
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt ν]
  exact (hpos a b hab).trans_le (measure_mono Set.Ioo_subset_Ioc_self)

end AtomlessAndLimitLaw

/-! ### Section 2: Appendix C.3 Lemma C.4 and Plateau Counterexample -/

section PValBounds

variable {𝒳 𝒴 : Type*}

private lemma weightedConformalPVal_mem_Icc {n : ℕ} {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    (V : 𝒳 → 𝒴 → ℝ) (Zc : Fin (n + 1) → 𝒳 × 𝒴) (x : 𝒳) (c : 𝒴) :
    weightedConformalPVal w V Zc x c ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [weightedConformalPVal_def, weightedPValFromScores_def]
    exact div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ by
      split_ifs; exacts [hw (Zc i).1, le_rfl]) (hw x))
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ hw (Zc i).1) (hw x))
  · rw [weightedConformalPVal_def]
    exact (weightedPValFromScores_le_tieInclusivePValFromScores (fun i ↦ hw (Zc i).1) _
      (hw x) _).trans (tieInclusivePValFromScores_le_one (fun i ↦ hw (Zc i).1) _ (hw x) _)

private lemma randWeightedConformalPVal_mem_Icc {n : ℕ} {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    (V : 𝒳 → 𝒴 → ℝ) (Zc : Fin (n + 1) → 𝒳 × 𝒴) (x : 𝒳) (c : 𝒴) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    randWeightedConformalPVal w V Zc x c u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨randWeightedPValFromScores_nonneg (fun i ↦ hw (Zc i).1) _ (hw x) _ hu.1,
    randWeightedPValFromScores_le_one (fun i ↦ hw (Zc i).1) _ (hw x) _ hu.2⟩

private lemma auxWeightedPVal_mem_Icc {n : ℕ} {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x)
    (V : 𝒳 → 𝒴 → ℝ) (Zc : Fin (n + 1) → 𝒳 × 𝒴) (xj : 𝒳) (cj : 𝒴) (xl : 𝒳) (cl : 𝒴) :
    auxWeightedPVal w V Zc xj cj xl cl ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨auxWeightedPValFromScores_nonneg (fun i ↦ hw (Zc i).1) _ (hw xj) _ _,
    auxWeightedPValFromScores_le_one (fun i ↦ hw (Zc i).1) _ (hw xj) _ _⟩

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

end PValBounds

section LemmaC4

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

/-- Indexed-family uniform almost-sure convergence of `randWeightedConformalPVal` to
`cdf (Q.map (Function.uncurry V)) (V ...)` when `Q.map (Function.uncurry V)` has no atoms. -/
theorem tendsto_sSup_randWeightedConformalPVal_indexed_ae {ι : Type*} [Nonempty ι]
    {μ : Measure Ω} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {Z : ℕ → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hmap : ∀ i, μ.map (Z i) = P) (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))] {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    (X_test : ι → Ω → 𝒳) (c_test : ι → Ω → 𝒴) {U : ι → Ω → ℝ}
    (hU : ∀ᵐ ω ∂μ, ∀ j : ι, U j ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun j : ι ↦
        |randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z i ω)
            (X_test j ω) (c_test j ω) (U j ω) -
          cdf (Q.map (Function.uncurry V)) (V (X_test j ω) (c_test j ω))|)) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure_right
  filter_upwards [tendsto_sSup_randWeightedPValFromScores_ae h hZ hmap hindep hV hM, hU] with
    ω hω hUω
  let D (n : ℕ) : Set ℝ := {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
    d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z i ω).1)
      (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) w₀ v u - limitWeightedPValCDF Q V v u|}
  have hbdd (n : ℕ) : BddAbove (D n) := ⟨2, by
    rintro _ ⟨v, u, hu, w₀, hw₀, rfl⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [randWeightedPValFromScores_nonneg (fun i : Fin (n + 1) ↦ h.weight_nonneg (Z i ω).1)
        (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) hw₀.1 v hu.1,
        limitWeightedPValCDF_le_one Q V hV v hu.2]
    · linarith [randWeightedPValFromScores_le_one (fun i : Fin (n + 1) ↦ h.weight_nonneg (Z i ω).1)
        (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) hw₀.1 v hu.2,
        limitWeightedPValCDF_nonneg Q V v hu.1]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun n ↦ ?_) (fun n ↦ ?_)
  · exact (abs_nonneg _).trans (le_csSup ⟨1, by
      rintro _ ⟨j, rfl⟩
      exact abs_sub_le_one_of_mem_Icc
        (randWeightedConformalPVal_mem_Icc h.weight_nonneg V _ _ _ (hUω j))
        ⟨cdf_nonneg _ _, cdf_le_one _ _⟩⟩
      ⟨Classical.arbitrary ι, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    refine le_csSup (hbdd n) ⟨V (X_test j ω) (c_test j ω), U j ω, hUω j, w (X_test j ω),
      ⟨h.weight_nonneg _, hwM _⟩, ?_⟩
    dsimp only
    rw [limitWeightedPValCDF_eq_cdf_of_nullSingleton Q V hV, randWeightedConformalPVal_def]

/-- Glivenko--Cantelli uniform almost-sure convergence for the asymptotic tie-free p-values
`p_l^∞ = cdf (Q.map (uncurry V)) (V (X_testC l ω).1 (X_testC l ω).2)` (valid without any
atomlessness assumption on `asympNoTiePValLaw`). -/
theorem tendsto_sSup_empCDF_asympNoTie_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Q : Measure (𝒳 × 𝒴)) {Q_XC : Measure (𝒳 × 𝒴)} {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) {X_testC : ℕ → Ω → 𝒳 × 𝒴}
    (hX_meas : ∀ l, Measurable (X_testC l)) (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ sSup (Set.range fun t : ℝ ↦
        |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1),
          if cdf (Q.map (Function.uncurry V)) (V (X_testC l ω).1 (X_testC l ω).2) ≤ t
          then (1 : ℝ) else 0) - asympNoTiePValCDF Q Q_XC V t|)) atTop (𝓝 0) := by
  have hQ_XC_prob : IsProbabilityMeasure Q_XC :=
    ⟨by rw [← hX_map 0, Measure.map_apply (hX_meas 0) MeasurableSet.univ]; simp⟩
  let g : 𝒳 × 𝒴 → ℝ := fun p ↦ cdf (Q.map (Function.uncurry V)) (V p.1 p.2)
  have hg : Measurable g := measurable_cdf_comp_score Q hV
  have hν_prob : IsProbabilityMeasure (asympNoTiePValLaw Q Q_XC V) :=
    isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
  have hgc := ProbabilityTheory.tendsto_sSup_abs_empiricalCdf_sub_cdf_ae (Q := asympNoTiePValLaw Q
      Q_XC V) (X := fun l ω ↦ g (X_testC l ω)) (fun l ↦ hg.comp (hX_meas l))
    (fun l ↦ by
      change μ.map (g ∘ X_testC l) = asympNoTiePValLaw Q Q_XC V
      rw [← Measure.map_map hg (hX_meas l), hX_map l, asympNoTiePValLaw_def])
    (fun l r hlr ↦ (hX_indep hlr).comp hg hg)
  refine hgc.mono fun ω hω ↦ hω.congr fun m ↦ congrArg (sSup ∘ Set.range) <| funext fun t ↦ ?_
  rw [empiricalCdf_apply, ← asympNoTiePValCDF_eq_cdf Q Q_XC hV t,
    Fin.sum_univ_eq_sum_range (fun l ↦ if g (X_testC l ω) ≤ t then (1 : ℝ) else 0) (m + 1)]
  congr 2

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

private lemma abs_empCDF_perturbation_le {m : ℕ} (ν : Measure ℝ)
    (q_val p_val : Fin (m + 1) → ℝ) {η : ℝ} (hη : ∀ l, |q_val l - p_val l| ≤ η) (t : ℝ) :
    |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0) - cdf ν t| ≤
      sSup (Set.range fun s : ℝ ↦
        |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_val l ≤ s then (1 : ℝ) else 0) -
          cdf ν s|) +
        max (cdf ν (t + η) - cdf ν t) (cdf ν t - cdf ν (t - η)) := by
  let K := sSup (Set.range fun s : ℝ ↦
    |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_val l ≤ s then (1 : ℝ) else 0) - cdf ν s|)
  have hbdd : BddAbove (Set.range fun s : ℝ ↦
      |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_val l ≤ s then (1 : ℝ) else 0) - cdf ν s|) :=
    ⟨1, by
      rintro _ ⟨s, rfl⟩
      dsimp only
      exact abs_empCDF_sub_le_one (Nat.succ_pos m) p_val s (cdf_nonneg ν s) (cdf_le_one ν s)⟩
  have h_up : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0) ≤
      cdf ν (t + η) + K := by
    have hle : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin (m + 1), if p_val l ≤ t + η then (1 : ℝ) else 0 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith [(abs_le.mp (hη l)).1])
      · exact zero_le_one
      · exact le_rfl
    have hK : |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_val l ≤ t + η then (1 : ℝ) else 0) -
        cdf ν (t + η)| ≤ K := le_csSup hbdd ⟨t + η, rfl⟩
    linarith [(abs_le.mp hK).2]
  have h_low : cdf ν (t - η) - K ≤
      ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0) := by
    have hle : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_val l ≤ t - η then (1 : ℝ) else 0) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin (m + 1), if q_val l ≤ t then (1 : ℝ) else 0 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith [(abs_le.mp (hη l)).2])
      · exact zero_le_one
      · exact le_rfl
    have hK : |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_val l ≤ t - η then (1 : ℝ) else 0) -
        cdf ν (t - η)| ≤ K := le_csSup hbdd ⟨t - η, rfl⟩
    linarith [(abs_le.mp hK).1]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hmax : cdf ν t - cdf ν (t - η) ≤ max (cdf ν (t + η) - cdf ν t) (cdf ν t - cdf ν (t - η)) :=
      le_max_right _ _
    linarith
  · have hmax : cdf ν (t + η) - cdf ν t ≤ max (cdf ν (t + η) - cdf ν t) (cdf ν t - cdf ν (t - η)) :=
      le_max_left _ _
    linarith

private lemma tendsto_sSup_empCDF_perturbed_prod (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p_inf : ℕ → ℝ)
    (hgc : Tendsto (fun m : ℕ ↦ sSup (Set.range fun s : ℝ ↦
        |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_inf l ≤ s then (1 : ℝ) else 0) - cdf ν s|))
      atTop (𝓝 0))
    {D : ℕ × ℕ → Set ℝ} (hne : ∀ mn, ∃ d ∈ D mn, 0 ≤ d) (hbdd : ∀ mn d, d ∈ D mn → d ≤ 1)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hpert : ∀ (mn : ℕ × ℕ) (d : ℝ), d ∈ D mn → ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ q_val : Fin (mn.1 + 1) → ℝ,
        (∀ l : Fin (mn.1 + 1), |q_val l - p_inf l| ≤ δ mn.2) ∧
        d = |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1), if q_val l ≤ t then (1 : ℝ) else 0) -
          cdf ν t|) :
    Tendsto (fun mn : ℕ × ℕ ↦ sSup (D mn)) (atTop ×ˢ atTop) (𝓝 0) := by
  have hcont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  have huc : UniformContinuousOn (cdf ν) (Set.Icc (-1 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
  let η : ℝ := min (1 / 2) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (half_pos hη₀_pos)
  have hη_lt_η₀ : η < η₀ := (min_le_right _ _).trans_lt (half_lt_self hη₀_pos)
  have hη_le_one : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hK_ev : ∀ᶠ m : ℕ in atTop,
      sSup (Set.range fun s : ℝ ↦
        |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (m + 1), if p_inf l ≤ s then (1 : ℝ) else 0) -
          cdf ν s|) < ε / 3 :=
    hgc.eventually (gt_mem_nhds (by positivity))
  have hδ_ev : ∀ᶠ n : ℕ in atTop, δ n < η :=
    hδ.eventually (gt_mem_nhds hη_pos)
  refine (hK_ev.prod_mk hδ_ev).mono fun mn ⟨hm, hn⟩ ↦ ?_
  have h0 : 0 ≤ sSup (D mn) := by
    obtain ⟨d, hd, hd0⟩ := hne mn
    exact hd0.trans (le_csSup ⟨1, hbdd mn⟩ hd)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine lt_of_le_of_lt (csSup_le (let ⟨d, hd, _⟩ := hne mn; ⟨d, hd⟩) fun d hd ↦ ?_)
    (by linarith : ε / 3 + ε / 3 < ε)
  obtain ⟨t, ht, q_val, hq, rfl⟩ := hpert mn d hd
  have h_le := abs_empCDF_perturbation_le ν q_val (fun l : Fin (mn.1 + 1) ↦ p_inf l)
    (fun l ↦ (hq l).trans hn.le) t
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht_add_mem : t + η ∈ Set.Icc (-1 : ℝ) 2 :=
    ⟨by linarith [ht.1, hη_pos], by linarith [ht.2, hη_le_one]⟩
  have ht_sub_mem : t - η ∈ Set.Icc (-1 : ℝ) 2 :=
    ⟨by linarith [ht.1, hη_le_one], by linarith [ht.2, hη_pos]⟩
  have h_mod1 : cdf ν (t + η) - cdf ν t ≤ ε / 3 := by
    have hd1 := hη₀ (t + η) ht_add_mem t ht_mem (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]; exact hη_lt_η₀)
    rw [Real.dist_eq] at hd1; exact (le_abs_self _).trans hd1.le
  have h_mod2 : cdf ν t - cdf ν (t - η) ≤ ε / 3 := by
    have hd2 := hη₀ t ht_mem (t - η) ht_sub_mem (by
      rw [Real.dist_eq, sub_sub_cancel, abs_of_pos hη_pos]; exact hη_lt_η₀)
    rw [Real.dist_eq] at hd2; exact (le_abs_self _).trans hd2.le
  exact h_le.trans (add_le_add hm.le (max_le h_mod1 h_mod2))

private lemma isProbabilityMeasure_of_map_zero {α : Type*} [MeasurableSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure α} {X : ℕ → Ω → α} (hX_meas : ∀ l, Measurable (X l))
    (hX_map : ∀ l, μ.map (X l) = ν) : IsProbabilityMeasure ν :=
  ⟨by rw [← hX_map 0, Measure.map_apply (hX_meas 0) MeasurableSet.univ]; simp⟩

/-- **Appendix C.3 Lemma C.4 (`\label{lem:tau_conv2}`, deterministic weighted p-values)**:
under `IsCovariateShift P Q w`, bounded weights `w ≤ M`, atomless `Q.map (uncurry V)`, and atomless
`asympNoTiePValLaw Q Q_XC V`, the empirical CDF of `weightedConformalPVal` converges uniformly on
`[0, 1]` to `asympNoTiePValCDF Q Q_XC V` almost surely as `(m, n) → ∞`. -/
theorem tendsto_sSup_weightedConformalPVal_empCDF_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M)
    (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    [NullSingletonClass (asympNoTiePValLaw Q Q_XC V)]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_meas : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {X_testC : ℕ → Ω → 𝒳 × 𝒴} (hX_meas : ∀ l, Measurable (X_testC l))
    (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
        |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1),
          if weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (X_testC l ω).1 (X_testC l ω).2 ≤ t then (1 : ℝ) else 0) -
          asympNoTiePValCDF Q Q_XC V t|)) (atTop ×ˢ atTop) (𝓝 0) := by
  have hQ_XC : IsProbabilityMeasure Q_XC := isProbabilityMeasure_of_map_zero hX_meas hX_map
  have hν_prob : IsProbabilityMeasure (asympNoTiePValLaw Q Q_XC V) :=
    isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
  filter_upwards [tendsto_sSup_empCDF_asympNoTie_ae Q hV hX_meas hX_map hX_indep,
    tendsto_sSup_weightedConformalPVal_indexed_ae h hZ_meas hZ_map hZ_indep hV hM hwM
      (fun l ω ↦ (X_testC l ω).1) (fun l ω ↦ (X_testC l ω).2)] with ω hgc hδ
  simp_rw [asympNoTiePValCDF_eq_cdf Q Q_XC hV] at hgc ⊢
  refine tendsto_sSup_empCDF_perturbed_prod (asympNoTiePValLaw Q Q_XC V)
    (fun r ↦ cdf (Q.map (Function.uncurry V)) (V (X_testC r ω).1 (X_testC r ω).2)) hgc
    (fun mn ↦ ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, abs_nonneg _⟩)
    (by rintro mn _ ⟨t, _, rfl⟩
        exact abs_empCDF_sub_le_one (Nat.succ_pos mn.1) _ t
          (cdf_nonneg (asympNoTiePValLaw Q Q_XC V) t) (cdf_le_one (asympNoTiePValLaw Q Q_XC V) t))
    hδ ?_
  rintro mn _ ⟨t, ht, rfl⟩
  have hbdd_δ : BddAbove (Set.range fun r : ℕ ↦
      |weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
        (X_testC r ω).1 (X_testC r ω).2 -
        cdf (Q.map (Function.uncurry V)) (V (X_testC r ω).1 (X_testC r ω).2)|) := ⟨1, by
    rintro _ ⟨r, rfl⟩
    exact abs_sub_le_one_of_mem_Icc (weightedConformalPVal_mem_Icc h.weight_nonneg V _ _ _)
      ⟨cdf_nonneg _ _, cdf_le_one _ _⟩⟩
  exact ⟨t, ht, fun l ↦ weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
    (X_testC l ω).1 (X_testC l ω).2, fun l ↦ le_csSup hbdd_δ ⟨l, rfl⟩, rfl⟩

/-- **Appendix C.3 Lemma C.4 (`\label{lem:tau_conv2}`, randomized weighted p-values)**:
uniform empirical CDF convergence on `[0, 1]` for `randWeightedConformalPVal` almost surely as
`(m, n) → ∞` when `asympNoTiePValLaw Q Q_XC V` is atomless. -/
theorem tendsto_sSup_randWeightedConformalPVal_empCDF_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M)
    (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    [NullSingletonClass (asympNoTiePValLaw Q Q_XC V)]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_meas : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {X_testC : ℕ → Ω → 𝒳 × 𝒴} (hX_meas : ∀ l, Measurable (X_testC l))
    (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ)
    {U : ℕ → Ω → ℝ} (hU : ∀ᵐ ω ∂μ, ∀ l : ℕ, U l ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
        |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1),
          if randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (X_testC l ω).1 (X_testC l ω).2 (U l ω) ≤ t then (1 : ℝ) else 0) -
          asympNoTiePValCDF Q Q_XC V t|)) (atTop ×ˢ atTop) (𝓝 0) := by
  have hQ_XC : IsProbabilityMeasure Q_XC := isProbabilityMeasure_of_map_zero hX_meas hX_map
  have hν_prob : IsProbabilityMeasure (asympNoTiePValLaw Q Q_XC V) :=
    isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
  filter_upwards [tendsto_sSup_empCDF_asympNoTie_ae Q hV hX_meas hX_map hX_indep,
    tendsto_sSup_randWeightedConformalPVal_indexed_ae h hZ_meas hZ_map hZ_indep hV hM hwM
      (fun l ω ↦ (X_testC l ω).1) (fun l ω ↦ (X_testC l ω).2) hU, hU] with ω hgc hδ hUω
  simp_rw [asympNoTiePValCDF_eq_cdf Q Q_XC hV] at hgc ⊢
  refine tendsto_sSup_empCDF_perturbed_prod (asympNoTiePValLaw Q Q_XC V)
    (fun r ↦ cdf (Q.map (Function.uncurry V)) (V (X_testC r ω).1 (X_testC r ω).2)) hgc
    (fun mn ↦ ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, abs_nonneg _⟩)
    (by rintro mn _ ⟨t, _, rfl⟩
        exact abs_empCDF_sub_le_one (Nat.succ_pos mn.1) _ t
          (cdf_nonneg (asympNoTiePValLaw Q Q_XC V) t) (cdf_le_one (asympNoTiePValLaw Q Q_XC V) t))
    hδ ?_
  rintro mn _ ⟨t, ht, rfl⟩
  have hbdd_δ : BddAbove (Set.range fun r : ℕ ↦
      |randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
        (X_testC r ω).1 (X_testC r ω).2 (U r ω) -
        cdf (Q.map (Function.uncurry V)) (V (X_testC r ω).1 (X_testC r ω).2)|) := ⟨1, by
    rintro _ ⟨r, rfl⟩
    exact abs_sub_le_one_of_mem_Icc
      (randWeightedConformalPVal_mem_Icc h.weight_nonneg V _ _ _ (hUω r))
      ⟨cdf_nonneg _ _, cdf_le_one _ _⟩⟩
  exact ⟨t, ht, fun l ↦ randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
    (X_testC l ω).1 (X_testC l ω).2 (U l ω), fun l ↦ le_csSup hbdd_δ ⟨l, rfl⟩, rfl⟩

/-- **Appendix C.3 Lemma C.4 (`\label{lem:tau_conv2}`, auxiliary weighted p-values)**:
uniform empirical CDF convergence on `[0, 1]` and across `j : Fin (m + 1)` for `auxWeightedPVal`
almost surely as `(m, n) → ∞` when `asympNoTiePValLaw Q Q_XC V` is atomless. -/
theorem tendsto_sSup_auxWeightedPVal_empCDF_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M)
    (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    [NullSingletonClass (asympNoTiePValLaw Q Q_XC V)]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_meas : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {X_testC : ℕ → Ω → 𝒳 × 𝒴} (hX_meas : ∀ l, Measurable (X_testC l))
    (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ sSup {d : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ j : Fin (mn.1 + 1), d = |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1),
          if auxWeightedPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (X_testC j ω).1 (X_testC j ω).2 (X_testC l ω).1 (X_testC l ω).2 ≤ t
          then (1 : ℝ) else 0) - asympNoTiePValCDF Q Q_XC V t|}) (atTop ×ˢ atTop) (𝓝 0) := by
  have hQ_XC : IsProbabilityMeasure Q_XC := isProbabilityMeasure_of_map_zero hX_meas hX_map
  have hν_prob : IsProbabilityMeasure (asympNoTiePValLaw Q Q_XC V) :=
    isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
  filter_upwards [tendsto_sSup_empCDF_asympNoTie_ae Q hV hX_meas hX_map hX_indep,
    tendsto_sSup_auxWeightedPVal_indexed_ae h hZ_meas hZ_map hZ_indep hV hM hwM
      (fun l ω ↦ (X_testC l ω).1) (fun l ω ↦ (X_testC l ω).2)] with ω hgc hδ
  simp_rw [asympNoTiePValCDF_eq_cdf Q Q_XC hV] at hgc ⊢
  refine tendsto_sSup_empCDF_perturbed_prod (asympNoTiePValLaw Q Q_XC V)
    (fun r ↦ cdf (Q.map (Function.uncurry V)) (V (X_testC r ω).1 (X_testC r ω).2)) hgc
    (fun mn ↦ ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, 0, rfl⟩, abs_nonneg _⟩)
    (by rintro mn _ ⟨t, _, j, rfl⟩
        exact abs_empCDF_sub_le_one (Nat.succ_pos mn.1) _ t
          (cdf_nonneg (asympNoTiePValLaw Q Q_XC V) t) (cdf_le_one (asympNoTiePValLaw Q Q_XC V) t))
    hδ ?_
  rintro mn _ ⟨t, ht, j, rfl⟩
  have hbdd_δ : BddAbove (Set.range fun p : ℕ × ℕ ↦
      |auxWeightedPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
        (X_testC p.1 ω).1 (X_testC p.1 ω).2 (X_testC p.2 ω).1 (X_testC p.2 ω).2 -
        cdf (Q.map (Function.uncurry V)) (V (X_testC p.2 ω).1 (X_testC p.2 ω).2)|) := ⟨1, by
    rintro _ ⟨p, rfl⟩
    exact abs_sub_le_one_of_mem_Icc (auxWeightedPVal_mem_Icc h.weight_nonneg V _ _ _ _ _)
      ⟨cdf_nonneg _ _, cdf_le_one _ _⟩⟩
  exact ⟨t, ht, fun l ↦ auxWeightedPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
    (X_testC j ω).1 (X_testC j ω).2 (X_testC l ω).1 (X_testC l ω).2,
    fun l ↦ le_csSup hbdd_δ ⟨(j, l), rfl⟩, rfl⟩

/-- **Appendix C.3 Lemma C.4 (`\label{lem:tau_conv2}`, leave-one-out vector `auxWeightedPValVec`)**:
uniform empirical CDF convergence on `[0, 1]` and across `j : Fin (m + 1)` for
`auxWeightedPValVec` (with `0` at index `j`) almost surely as `(m, n) → ∞`. -/
theorem tendsto_sSup_auxWeightedPValVec_empCDF_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M)
    (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    [NullSingletonClass (asympNoTiePValLaw Q Q_XC V)]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_meas : ∀ i, Measurable (Z_cal i))
    (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {X_testC : ℕ → Ω → 𝒳 × 𝒴} (hX_meas : ∀ l, Measurable (X_testC l))
    (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ sSup {d : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ j : Fin (mn.1 + 1), d = |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1),
          if auxWeightedPValVec w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j l ≤ t
          then (1 : ℝ) else 0) - asympNoTiePValCDF Q Q_XC V t|}) (atTop ×ˢ atTop) (𝓝 0) := by
  have hQ_XC : IsProbabilityMeasure Q_XC := isProbabilityMeasure_of_map_zero hX_meas hX_map
  filter_upwards [tendsto_sSup_auxWeightedPVal_empCDF_ae h hM hwM hV hZ_meas hZ_map hZ_indep
    hX_meas hX_map hX_indep] with ω hω
  have h_inv : Tendsto (fun mn : ℕ × ℕ ↦ ((mn.1 + 1 : ℕ) : ℝ)⁻¹) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1))).comp tendsto_fst
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hω.add h_inv) (fun mn ↦ ?_) (fun mn ↦ ?_)
  · exact (abs_nonneg _).trans (le_csSup ⟨1, by
      rintro _ ⟨t, _, j, rfl⟩
      exact abs_empCDF_sub_le_one (Nat.succ_pos mn.1) _ t measureReal_nonneg measureReal_le_one⟩
      ⟨0, ⟨le_rfl, zero_le_one⟩, 0, rfl⟩)
  · refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, 0, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, j, rfl⟩
    let S_vec := ∑ l : Fin (mn.1 + 1),
      if auxWeightedPValVec w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
        (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j l ≤ t then (1 : ℝ) else 0
    let S_raw := ∑ l : Fin (mn.1 + 1),
      if auxWeightedPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
        (X_testC j ω).1 (X_testC j ω).2 (X_testC l ω).1 (X_testC l ω).2 ≤ t then (1 : ℝ) else 0
    have hdiff : |S_vec - S_raw| ≤ 1 := by
      dsimp only [S_vec, S_raw]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add Finset.univ (fun l : Fin (mn.1 + 1) ↦ if auxWeightedPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2
          (X_testC l ω).1 (X_testC l ω).2 ≤ t then (1 : ℝ) else 0) (Finset.mem_univ j)]
      have herase : (∑ l ∈ Finset.univ.erase j, if auxWeightedPValVec w V
            (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (fun r ↦ (X_testC r ω).1)
            (fun r ↦ (X_testC r ω).2) j l ≤ t then (1 : ℝ) else 0) =
          ∑ l ∈ Finset.univ.erase j, if auxWeightedPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (X_testC j ω).1 (X_testC j ω).2 (X_testC l ω).1 (X_testC l ω).2 ≤ t
          then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [auxWeightedPValVec_def, ite_eq_right_iff.mpr fun hlj ↦
            absurd hlj (Finset.mem_erase.mp hl).1]
      rw [herase, add_sub_add_left_eq_sub]
      split_ifs <;> norm_num
    have h_avg_diff : |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * S_vec - ((mn.1 + 1 : ℕ) : ℝ)⁻¹ * S_raw| ≤
        ((mn.1 + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((mn.1 + 1 : ℕ) : ℝ)⁻¹)]
      exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (mul_one _)
    have h_raw_le : |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * S_raw - asympNoTiePValCDF Q Q_XC V t| ≤
        sSup {d : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin (mn.1 + 1),
          d = |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1),
            if auxWeightedPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (X_testC k ω).1 (X_testC k ω).2 (X_testC l ω).1 (X_testC l ω).2 ≤ s
            then (1 : ℝ) else 0) - asympNoTiePValCDF Q Q_XC V s|} :=
      le_csSup ⟨1, by
        rintro _ ⟨s, _, k, rfl⟩
        exact abs_empCDF_sub_le_one (Nat.succ_pos mn.1) _ s measureReal_nonneg measureReal_le_one⟩
        ⟨t, ht, j, rfl⟩
    exact ((abs_sub_le _ (((mn.1 + 1 : ℕ) : ℝ)⁻¹ * S_raw) _).trans
      (add_le_add h_avg_diff h_raw_le)).trans_eq (add_comm _ _)

end LemmaC4

section PlateauCounterexample

private lemma continuousWithinAt_Ici_ite_le (a t : ℝ) :
    ContinuousWithinAt (fun s : ℝ ↦ if a ≤ s then (1 : ℝ) else 0) (Set.Ici t) t := by
  by_cases hat : a ≤ t
  · have h0 : (if a ≤ t then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hat h
    exact (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hat.trans hs) h) h0
  · have hlt : t < a := lt_of_not_ge hat
    have h0 : (if a ≤ t then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hat
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ h0
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h.trans_lt hs) (lt_irrefl a)

private lemma sSup_Icc_empCDF_eq_iSup_rat {k : ℕ} (hk : 0 < k) (p_val : Fin k → ℝ)
    {G : ℝ → ℝ} (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1)
    (hG_rc : ∀ t, ContinuousWithinAt G (Set.Ici t) t) :
    sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
        |((k : ℝ))⁻¹ * (∑ l : Fin k, if p_val l ≤ t then (1 : ℝ) else 0) - G t|) =
      ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1},
        |((k : ℝ))⁻¹ * (∑ l : Fin k, if p_val l ≤ (q : ℝ) then (1 : ℝ) else 0) - G (q : ℝ)| := by
  let g : ℝ → ℝ := fun t ↦
    |((k : ℝ))⁻¹ * (∑ l : Fin k, if p_val l ≤ t then (1 : ℝ) else 0) - G t|
  have hg_bdd (t : ℝ) : g t ≤ 1 := abs_empCDF_sub_le_one hk p_val t (hG0 t) (hG1 t)
  have hg_rc (t : ℝ) : ContinuousWithinAt g (Set.Ici t) t := by
    have hsum0 : ContinuousWithinAt
        (∑ l : Fin k, fun s : ℝ ↦ if p_val l ≤ s then (1 : ℝ) else 0) (Set.Ici t) t :=
      Finset.sum_induction (fun l : Fin k ↦ fun s : ℝ ↦ if p_val l ≤ s then (1 : ℝ) else 0)
        (fun f : ℝ → ℝ ↦ ContinuousWithinAt f (Set.Ici t) t)
        (fun _ _ ha hb ↦ ha.add hb) continuousWithinAt_const
        (fun l _ ↦ continuousWithinAt_Ici_ite_le (p_val l) t)
    have hsum : ContinuousWithinAt
        (fun s : ℝ ↦ ∑ l : Fin k, if p_val l ≤ s then (1 : ℝ) else 0) (Set.Ici t) t :=
      hsum0.congr
        (fun s _ ↦ (Finset.sum_apply s Finset.univ
          fun l ↦ fun u : ℝ ↦ if p_val l ≤ u then (1 : ℝ) else 0).symm)
        (Finset.sum_apply t Finset.univ
          fun l ↦ fun u : ℝ ↦ if p_val l ≤ u then (1 : ℝ) else 0).symm
    exact ((continuousWithinAt_const.mul hsum).sub (hG_rc t)).abs
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1} := ⟨⟨0, by norm_num⟩⟩
  have hbdd_q : BddAbove (Set.range fun q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1} ↦ g (q : ℝ)) :=
    ⟨1, by rintro _ ⟨q, rfl⟩; exact hg_bdd (q : ℝ)⟩
  have hbdd_Icc : BddAbove ((Set.Icc (0 : ℝ) 1).image g) :=
    ⟨1, by rintro _ ⟨t, _, rfl⟩; exact hg_bdd t⟩
  refine le_antisymm (csSup_le ⟨g 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_)
    (ciSup_le fun q ↦ le_csSup hbdd_Icc ⟨(q : ℝ), q.2, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  by_cases ht1 : t = 1
  · subst ht1
    exact (le_ciSup hbdd_q ⟨1, by norm_num⟩).trans_eq' (by dsimp [g]; norm_num)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg_rc t) ε hε
    have ht_lt : t < min 1 (t + δ) := lt_min (lt_of_le_of_ne ht.2 ht1) (by linarith)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn ht_lt
    have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht.1.trans hq_gt.le, (hq_lt.trans_le (min_le_left _ _)).le⟩
    have hdist : dist (q : ℝ) t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
      linarith [hq_lt.trans_le (min_le_right 1 (t + δ))]
    have hclose := hδ hq_gt.le hdist
    rw [Real.dist_eq] at hclose
    have h_le_sup : g (q : ℝ) ≤ ⨆ q' : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}, g (q' : ℝ) :=
      le_ciSup hbdd_q ⟨q, hq_mem⟩
    linarith [(abs_le.mp hclose.le).1]

private lemma nullSingletonClass_smul_restrict_volume (c : ℝ≥0∞) (A : Set ℝ) :
    NullSingletonClass (c • volume.restrict A) :=
  ⟨fun v ↦ by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton v)]
    have h0 : volume ({v} ∩ A) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton v)
    simp [h0]⟩

/-- **Plateau counterexample for Appendix C.3 Lemma C.4**:
without `[NullSingletonClass (asympNoTiePValLaw Q Q_XC V)]`, atomlessness of `P.map (uncurry V)`,
`Q.map (uncurry V)`, and `Q_XC.map (uncurry V)` alone does not prevent `F(v) = cdf (Q.map ...)`
from collapsing an entire test score interval onto an atom `{1/2}` of `asympNoTiePValLaw`, causing
the uniform empirical CDF error in Lemma C.4 to have expectation `≥ 1/2` for all `(m, n)` and
refuting almost-sure convergence to `0` along `atTop ×ˢ atTop`. -/
theorem tau_conv2_plateau_counterexample :
    let μ_B : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let S_Y : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2
    let μ_Y : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict S_Y
    let P : Measure (Bool × ℝ) := μ_B.prod μ_Y
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q : Measure (Bool × ℝ) := P.withDensity (fun z ↦ ENNReal.ofReal (w z.1))
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let μ_C : Measure ℝ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    let Q_XC : Measure (Bool × ℝ) := (Q.map Prod.fst).prod μ_C
    let μ : Measure ((ℕ → Bool × ℝ) × (ℕ → Bool × ℝ)) :=
      (Measure.infinitePi fun _ : ℕ ↦ P).prod (Measure.infinitePi fun _ : ℕ ↦ Q_XC)
    let supErr : ℕ × ℕ → (ℕ → Bool × ℝ) × (ℕ → Bool × ℝ) → ℝ := fun mn ω ↦
      sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
        |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1),
          if weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ ω.1 i)
              (ω.2 l).1 (ω.2 l).2 ≤ t then (1 : ℝ) else 0) -
          asympNoTiePValCDF Q Q_XC V t|)
    P ≠ Q ∧
      IsCovariateShift P Q w ∧
      (∀ x, w x ≤ 3 / 2) ∧
      IsMonotoneScore V ∧
      NullSingletonClass (P.map (Function.uncurry V)) ∧
      NullSingletonClass (Q.map (Function.uncurry V)) ∧
      NullSingletonClass (Q_XC.map (Function.uncurry V)) ∧
      asympNoTiePValCDF Q Q_XC V (1 / 2) = 1 ∧
      (∀ mn : ℕ × ℕ, (1 / 2 : ℝ) ≤ ∫ ω, supErr mn ω ∂μ) ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun mn ↦ supErr mn ω) (atTop ×ˢ atTop) (𝓝 0)) := by
  intro μ_B S_Y μ_Y P w Q V μ_C Q_XC μ supErr
  let ν_B : Measure Bool :=
    (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false
  have hμB_prob : IsProbabilityMeasure μ_B := ⟨by
    simp only [μ_B, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hνB_prob : IsProbabilityMeasure ν_B := ⟨by
    simp only [ν_B, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  have hSY_meas : MeasurableSet S_Y := measurableSet_Icc.union measurableSet_Icc
  have hvol_SY : volume S_Y = 2 := by
    have hdisj : Disjoint (Set.Icc (-2 : ℝ) (-1)) (Set.Icc (1 : ℝ) 2) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
    have h1 : (-1 - -2 : ℝ) = 1 := by norm_num
    have h2 : (2 - 1 : ℝ) = 1 := by norm_num
    rw [h1, h2, ← ENNReal.ofReal_add zero_le_one zero_le_one]
    norm_num
  have hμY_prob : IsProbabilityMeasure μ_Y := ⟨by
    simp only [μ_Y, smul_apply, Measure.restrict_apply_univ, hvol_SY, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have hμC_prob : IsProbabilityMeasure μ_C := ⟨by
    simp only [μ_C, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hQ_eq : Q = ν_B.prod μ_Y := (Measure.prod_eq fun s t hs ht ↦ by
    dsimp only [Q, P]
    have hw_aem : AEMeasurable (fun a : Bool × ℝ ↦ ENNReal.ofReal (w a.1))
        ((μ_B.restrict s).prod (μ_Y.restrict t)) :=
      (((Measurable.of_discrete (f := w)).comp measurable_fst).ennreal_ofReal).aemeasurable
    rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict, lintegral_prod _ hw_aem]
    simp only [lintegral_const, Measure.restrict_apply_univ, μ_B, ν_B,
      Measure.restrict_add, Measure.restrict_smul, lintegral_add_measure, lintegral_smul_measure,
      add_apply, smul_apply, smul_eq_mul]
    have h32 : ENNReal.ofReal (w true) = 3 / 2 := by
      dsimp [w]; rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
    have h12 : ENNReal.ofReal (w false) = 2⁻¹ := by
      dsimp [w]; rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
    have hm1 : (2 : ℝ≥0∞)⁻¹ * (3 / 2) = 3 / 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm,
        ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    have hm2 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
    classical
    simp only [setLIntegral_dirac]
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;>
      simp [h1, h2, Measure.dirac_apply' _ hs, h32, h12, ← mul_assoc, hm1, hm2]; ring).symm
  have hQ_prob : IsProbabilityMeasure Q := hQ_eq ▸ inferInstance
  have hQ_fst_prob : IsProbabilityMeasure (Q.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQXC_prob : IsProbabilityMeasure Q_XC := inferInstance
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hcov : IsCovariateShift P Q w :=
    ⟨inferInstance, hQ_prob, Measurable.of_discrete, fun b ↦ by cases b <;> norm_num [w], rfl⟩
  have hP_ne_Q : P ≠ Q := fun hPQ ↦ by
    have hval := congrArg (fun m : Measure (Bool × ℝ) ↦ (m ({true} ×ˢ Set.univ)).toReal) hPQ
    rw [hQ_eq] at hval
    have h_not_mem : false ∉ ({true} : Set Bool) := by simp
    simp only [P, Measure.prod_prod, measure_univ, mul_one, μ_B, ν_B, add_apply, smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton true),
      Set.indicator_of_mem (Set.mem_singleton true), Set.indicator_of_notMem h_not_mem,
      smul_eq_mul] at hval
    norm_num at hval
  have hV_unc : Function.uncurry V = Prod.snd := rfl
  have hV_meas : Measurable (Function.uncurry V) := measurable_snd
  have hP_map : P.map (Function.uncurry V) = μ_Y := by
    rw [hV_unc]; dsimp only [P]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hQ_map : Q.map (Function.uncurry V) = μ_Y := by
    rw [hV_unc, hQ_eq, Measure.map_snd_prod, measure_univ, one_smul]
  have hQXC_map : Q_XC.map (Function.uncurry V) = μ_C := by
    rw [hV_unc]; dsimp only [Q_XC]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hnull_P : NullSingletonClass (P.map (Function.uncurry V)) :=
    hP_map ▸ nullSingletonClass_smul_restrict_volume (1 / 2) S_Y
  have hnull_Q : NullSingletonClass (Q.map (Function.uncurry V)) :=
    hQ_map ▸ nullSingletonClass_smul_restrict_volume (1 / 2) S_Y
  have hnull_QXC : NullSingletonClass (Q_XC.map (Function.uncurry V)) := by
    rw [hQXC_map, ← one_smul ℝ≥0∞ μ_C]
    exact nullSingletonClass_smul_restrict_volume 1 _
  have hG_half : asympNoTiePValCDF Q Q_XC V (1 / 2) = 1 := by
    rw [asympNoTiePValCDF_def]
    refine le_antisymm measureReal_le_one ?_
    have hsub : Set.univ ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆
        {p : Bool × ℝ | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) ≤ 1 / 2} := by
      rintro ⟨b, y⟩ ⟨_, hy⟩
      change cdf (Q.map (Function.uncurry V)) (V b y) ≤ 1 / 2
      simp only [hQ_map, V, cdf_eq_real, Measure.real]
      have hinter : Set.Iic y ∩ S_Y = Set.Icc (-2 : ℝ) (-1) := by
        ext x
        simp only [S_Y, Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Icc]
        exact ⟨fun ⟨hx, h⟩ ↦ h.elim id fun h' ↦ absurd hx (by linarith [hy.2, h'.1]),
          fun ⟨h1, h2⟩ ↦ ⟨by linarith [hy.1], Or.inl ⟨h1, h2⟩⟩⟩
      simp only [μ_Y, smul_apply, Measure.restrict_apply measurableSet_Iic, hinter,
        Real.volume_Icc, smul_eq_mul]
      norm_num
    have hprod_one : Q_XC.real (Set.univ ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
      simp only [Q_XC, Measure.real, Measure.prod_prod, measure_univ, one_mul, μ_C,
        Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
      norm_num
    exact hprod_one.symm.trans_le (measureReal_mono hsub)
  have hsup_meas (mn : ℕ × ℕ) : Measurable (supErr mn) := by
    have hν_prob : IsProbabilityMeasure (asympNoTiePValLaw Q Q_XC V) :=
      isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV_meas
    have hG_rc (t : ℝ) : ContinuousWithinAt (asympNoTiePValCDF Q Q_XC V) (Set.Ici t) t := by
      have heq_cdf : asympNoTiePValCDF Q Q_XC V = cdf (asympNoTiePValLaw Q Q_XC V) :=
        funext (asympNoTiePValCDF_eq_cdf Q Q_XC hV_meas)
      rw [heq_cdf]
      exact (cdf (asympNoTiePValLaw Q Q_XC V)).right_continuous t
    have heq : supErr mn = fun ω ↦ ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1},
        |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1),
          if weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ ω.1 i)
              (ω.2 l).1 (ω.2 l).2 ≤ (q : ℝ) then (1 : ℝ) else 0) -
          asympNoTiePValCDF Q Q_XC V (q : ℝ)| := funext fun ω ↦
      sSup_Icc_empCDF_eq_iSup_rat (Nat.succ_pos mn.1) _
        (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one) hG_rc
    rw [heq]
    refine Measurable.iSup fun q ↦ continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun l _ ↦ ?_)).sub measurable_const)
    have hp_meas : Measurable fun ω : (ℕ → Bool × ℝ) × (ℕ → Bool × ℝ) ↦
        weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ ω.1 i) (ω.2 l).1 (ω.2 l).2 :=
      measurable_weightedConformalPVal Measurable.of_discrete hV_meas
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (i : ℕ)).comp measurable_fst)
        (measurable_fst.comp ((measurable_pi_apply (l : ℕ)).comp measurable_snd))
        (measurable_snd.comp ((measurable_pi_apply (l : ℕ)).comp measurable_snd))
    exact Measurable.ite (measurableSet_le hp_meas measurable_const)
      measurable_const measurable_const
  have hsup_bdd (mn : ℕ × ℕ) (ω : (ℕ → Bool × ℝ) × (ℕ → Bool × ℝ)) :
      supErr mn ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(abs_nonneg _).trans (le_csSup ⟨1, ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩),
      csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_⟩
    · rintro _ ⟨t, _, rfl⟩
      exact abs_empCDF_sub_le_one (Nat.succ_pos mn.1) _ t measureReal_nonneg measureReal_le_one
    · rintro _ ⟨t, _, rfl⟩
      exact abs_empCDF_sub_le_one (Nat.succ_pos mn.1) _ t measureReal_nonneg measureReal_le_one
  have hsup_int (mn : ℕ × ℕ) : Integrable (supErr mn) μ :=
    (Integrable.of_bound (hsup_meas mn).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsup_bdd mn ω).1]; exact (hsup_bdd mn ω).2))
  have hint_ge (mn : ℕ × ℕ) : (1 / 2 : ℝ) ≤ ∫ ω, supErr mn ω ∂μ := by
    let μP := Measure.infinitePi fun _ : ℕ ↦ P
    let μX := Measure.infinitePi fun _ : ℕ ↦ Q_XC
    let Φ : (ℕ → Bool × ℝ) → (ℕ → Bool × ℝ) := fun z i ↦ Prod.map id Neg.neg (z i)
    have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦
      (measurable_id.prodMap measurable_neg).comp (measurable_pi_apply i)
    have hμY_neg : μ_Y.map Neg.neg = μ_Y := by
      have hSY_neg : Neg.neg ⁻¹' S_Y = S_Y := by
        ext x; simp only [S_Y, Set.mem_preimage, Set.mem_union, Set.mem_Icc]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩),
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩)⟩
      ext t ht
      rw [Measure.map_apply measurable_neg ht]
      simp only [μ_Y, smul_apply, Measure.restrict_apply ht,
        Measure.restrict_apply (measurable_neg ht)]
      have hpre : Neg.neg ⁻¹' t ∩ S_Y = Neg.neg ⁻¹' (t ∩ S_Y) := by
        rw [Set.preimage_inter, hSY_neg]
      rw [hpre, ← Measure.map_apply measurable_neg (ht.inter hSY_meas), Measure.map_neg_eq_self]
    have hP_neg : P.map (Prod.map id Neg.neg) = P := by
      dsimp only [P]
      rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id, hμY_neg]
    have hμP_neg : μP.map Φ = μP := by
      dsimp only [μP, Φ]
      rw [Measure.infinitePi_map_pi _ fun _ ↦ measurable_id.prodMap measurable_neg]
      simp_rw [hP_neg]
    let S_all : Set (ℕ → Bool × ℝ) := {z | ∀ i : Fin (mn.2 + 1), (z i).2 ∈ S_Y}
    have hS_all_meas : MeasurableSet S_all := by
      have heq : S_all = ⋂ i : Fin (mn.2 + 1), (fun z : ℕ → Bool × ℝ ↦ (z i).2) ⁻¹' S_Y := by
        ext z; simp [S_all]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        hSY_meas.preimage (measurable_snd.comp (measurable_pi_apply (i : ℕ)))
    have hS_all_compl : μP S_allᶜ = 0 := by
      have hcompl : S_allᶜ = ⋃ i : Fin (mn.2 + 1), {z : ℕ → Bool × ℝ | (z i).2 ∉ S_Y} := by
        ext z; simp [S_all]
      rw [hcompl]
      refine measure_iUnion_null_iff.mpr fun i ↦ ?_
      have hmap_i : μP.map (fun z : ℕ → Bool × ℝ ↦ z i) = P :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P) (i : ℕ)
      have hpre : {z : ℕ → Bool × ℝ | (z i).2 ∉ S_Y} =
          (fun z : ℕ → Bool × ℝ ↦ z i) ⁻¹' (Set.univ ×ˢ S_Yᶜ) := by ext z; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply (i : ℕ))
        (MeasurableSet.univ.prod hSY_meas.compl), hmap_i]
      simp [P, Measure.prod_prod, μ_Y, Measure.restrict_apply hSY_meas.compl]
    let E_cal : Set (ℕ → Bool × ℝ) :=
      {z | z ∈ S_all ∧ (1 / 2 : ℝ) * (∑ i : Fin (mn.2 + 1), w (z i).1) ≤
        ∑ i : Fin (mn.2 + 1), if (z i).2 < 0 then w (z i).1 else 0}
    have hE_cal_meas : MeasurableSet E_cal := by
      have hf1 : Measurable fun z : ℕ → Bool × ℝ ↦
          (1 / 2 : ℝ) * ∑ i : Fin (mn.2 + 1), w (z i).1 :=
        measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
          (Measurable.of_discrete (f := w)).comp
            (measurable_fst.comp (measurable_pi_apply (i : ℕ))))
      have hf2 : Measurable fun z : ℕ → Bool × ℝ ↦
          ∑ i : Fin (mn.2 + 1), if (z i).2 < 0 then w (z i).1 else 0 :=
        Finset.measurable_fun_sum Finset.univ fun i _ ↦ Measurable.ite
          (measurableSet_lt (measurable_snd.comp (measurable_pi_apply (i : ℕ))) measurable_const)
          ((Measurable.of_discrete (f := w)).comp
            (measurable_fst.comp (measurable_pi_apply (i : ℕ))))
          measurable_const
      exact hS_all_meas.inter (measurableSet_le hf1 hf2)
    have hS_sub : S_all ⊆ E_cal ∪ Φ ⁻¹' E_cal := by
      intro z hz
      have hΦS : Φ z ∈ S_all := fun i ↦ by
        rcases hz i with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by dsimp [Φ]; linarith, by dsimp [Φ]; linarith⟩
        · exact Or.inl ⟨by dsimp [Φ]; linarith, by dsimp [Φ]; linarith⟩
      have hsum_add : (∑ i : Fin (mn.2 + 1), if (z i).2 < 0 then w (z i).1 else 0) +
          (∑ i : Fin (mn.2 + 1), if (Φ z i).2 < 0 then w (Φ z i).1 else 0) =
          ∑ i : Fin (mn.2 + 1), w (z i).1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Φ, Prod.map_apply, id_eq]
        rcases hz i with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hn1 : (z i).2 < 0 := by linarith
          have hn2 : ¬ -(z i).2 < 0 := by linarith
          simp [hn1, hn2]
        · have hn1 : ¬ (z i).2 < 0 := by linarith
          have hn2 : -(z i).2 < 0 := by linarith
          simp [hn1, hn2]
      by_cases hle : (1 / 2 : ℝ) * (∑ i : Fin (mn.2 + 1), w (z i).1) ≤
          ∑ i : Fin (mn.2 + 1), if (z i).2 < 0 then w (z i).1 else 0
      · exact Or.inl ⟨hz, hle⟩
      · refine Or.inr ⟨hΦS, ?_⟩
        have hw_eq : (∑ i : Fin (mn.2 + 1), w (Φ z i).1) = ∑ i : Fin (mn.2 + 1), w (z i).1 := rfl
        rw [hw_eq]; linarith
    have hE_cal_half : (1 / 2 : ℝ) ≤ μP.real E_cal := by
      have hS_real : μP.real S_all = 1 := by
        have hu := measureReal_union (μ := μP) disjoint_compl_right hS_all_meas.compl
        rw [Set.union_compl_self, probReal_univ] at hu
        have hc0 : μP.real S_allᶜ = 0 := by simp [Measure.real, hS_all_compl]
        linarith
      have hpre_eq : μP.real (Φ ⁻¹' E_cal) = μP.real E_cal := by
        rw [← map_measureReal_apply hΦ_meas hE_cal_meas, hμP_neg]
      have hunion_le : μP.real S_all ≤ μP.real E_cal + μP.real (Φ ⁻¹' E_cal) :=
        (measureReal_mono hS_sub).trans (measureReal_union_le E_cal (Φ ⁻¹' E_cal))
      linarith
    let C_all : Set (ℕ → Bool × ℝ) :=
      {x | ∀ l : Fin (mn.1 + 1), (x l).2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    have hC_all_meas : MeasurableSet C_all := by
      have heq : C_all =
          ⋂ l : Fin (mn.1 + 1),
            (fun x : ℕ → Bool × ℝ ↦ (x l).2) ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        ext x; simp [C_all]
      rw [heq]
      exact MeasurableSet.iInter fun l ↦
        measurableSet_Icc.preimage (measurable_snd.comp (measurable_pi_apply (l : ℕ)))
    have hC_all_compl : μX C_allᶜ = 0 := by
      have hcompl : C_allᶜ =
          ⋃ l : Fin (mn.1 + 1), {x : ℕ → Bool × ℝ | (x l).2 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
        ext x; simp [C_all]
      rw [hcompl]
      refine measure_iUnion_null_iff.mpr fun l ↦ ?_
      have hmap_l : μX.map (fun x : ℕ → Bool × ℝ ↦ x l) = Q_XC :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Q_XC) (l : ℕ)
      have hpre : {x : ℕ → Bool × ℝ | (x l).2 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)} =
          (fun x : ℕ → Bool × ℝ ↦ x l) ⁻¹' (Set.univ ×ˢ (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ) := by
        ext x; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply (l : ℕ))
        (MeasurableSet.univ.prod measurableSet_Icc.compl), hmap_l]
      simp [Q_XC, Measure.prod_prod, μ_C, Measure.restrict_apply measurableSet_Icc.compl]
    have hC_real : μX.real C_all = 1 := by
      have hu := measureReal_union (μ := μX) disjoint_compl_right hC_all_meas.compl
      rw [Set.union_compl_self, probReal_univ] at hu
      have hc0 : μX.real C_allᶜ = 0 := by simp [Measure.real, hC_all_compl]
      linarith
    let E : Set ((ℕ → Bool × ℝ) × (ℕ → Bool × ℝ)) := E_cal ×ˢ C_all
    have hE_meas : MeasurableSet E := hE_cal_meas.prod hC_all_meas
    have hE_one : ∀ ω ∈ E, (1 : ℝ) ≤ supErr mn ω := by
      rintro ⟨z, x⟩ ⟨⟨hzS, hzW⟩, hxC⟩
      have hp_gt (l : Fin (mn.1 + 1)) :
          1 / 2 < weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ z i) (x l).1 (x l).2 := by
        rw [weightedConformalPVal_def, weightedPValFromScores_def]
        have hwx_pos : 0 < w (x l).1 := hcov.weight_pos (x l).1
        have hW_pos : 0 < (∑ i : Fin (mn.2 + 1), w (z i).1) + w (x l).1 :=
          add_pos (Finset.sum_pos (fun i _ ↦ hcov.weight_pos (z i).1) Finset.univ_nonempty) hwx_pos
        rw [lt_div_iff₀ hW_pos]
        have hsum_ge : (∑ i : Fin (mn.2 + 1), if (z i).2 < 0 then w (z i).1 else 0) ≤
            ∑ i : Fin (mn.2 + 1),
              if V (z i).1 (z i).2 < V (x l).1 (x l).2 then w (z i).1 else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp only [V]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso
            rcases hzS i with ⟨_, hi2⟩ | ⟨hi1, _⟩
            · exact h2 (by linarith [(hxC l).1])
            · linarith
          · exact hcov.weight_nonneg (z i).1
          · exact le_rfl
        linarith
      have hsum0 : (∑ l : Fin (mn.1 + 1),
          if weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ z i) (x l).1 (x l).2 ≤ 1 / 2
          then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦
          ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (hp_gt l))
      have hmem : |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ l : Fin (mn.1 + 1),
          if weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ z i) (x l).1 (x l).2 ≤ 1 / 2
          then (1 : ℝ) else 0) - asympNoTiePValCDF Q Q_XC V (1 / 2)| ≤ supErr mn (z, x) :=
        le_csSup ⟨1, by
          rintro _ ⟨t, _, rfl⟩
          exact abs_empCDF_sub_le_one (Nat.succ_pos mn.1) _ t measureReal_nonneg measureReal_le_one⟩
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      rw [hsum0, mul_zero, hG_half] at hmem
      simpa using hmem
    have hE_prob : (1 / 2 : ℝ) ≤ μ.real E := by
      have hprod : μ.real E = μP.real E_cal * μX.real C_all := by
        dsimp only [μ, μP, μX, E]
        simp [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      rw [hprod, hC_real, mul_one]
      exact hE_cal_half
    calc (1 / 2 : ℝ) ≤ μ.real E := hE_prob
      _ = ∫ _ in E, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ ω in E, supErr mn ω ∂μ :=
        setIntegral_mono_on (integrableOn_const (by finiteness)) (hsup_int mn).integrableOn
          hE_meas hE_one
      _ ≤ ∫ ω, supErr mn ω ∂μ :=
        setIntegral_le_integral (hsup_int mn) (ae_of_all _ fun ω ↦ (hsup_bdd mn ω).1)
  refine ⟨hP_ne_Q, hcov, fun b ↦ by cases b <;> norm_num [w], fun _ _ _ h ↦ h,
    hnull_P, hnull_Q, hnull_QXC, hG_half, hint_ge, fun h_ae ↦ ?_⟩
  have hdiag : Tendsto (fun n : ℕ ↦ (n, n)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_id
  have h_ae_n : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ supErr (n, n) ω) atTop (𝓝 0) :=
    h_ae.mono fun ω hω ↦ hω.comp hdiag
  have hint_zero : Tendsto (fun n : ℕ ↦ ∫ ω, supErr (n, n) ω ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hsup_meas (n, n)).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsup_bdd (n, n) ω).1]; exact (hsup_bdd (n, n) ω).2)
      h_ae_n
  have hle0 : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto hint_zero (Filter.Eventually.of_forall fun n ↦ hint_ge (n, n))
  linarith

end PlateauCounterexample

end Papers.arxiv_2307_09291

