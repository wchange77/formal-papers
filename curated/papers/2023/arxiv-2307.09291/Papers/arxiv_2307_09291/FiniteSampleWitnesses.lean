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

public import Papers.arxiv_2307_09291.FiniteSampleFDR

/-!
# Counterexample for Strict-Inequality Theorem 3.1 and Non-Vacuity Witness

This module commits:

1. **Erratum 1 (`appendix.tex:1104`, strict-`<` Theorem 3.1 under score ties)**:
   `wcsAlg_strict_tie_counterexample` exhibits a covariate-shifted `Bool × ℝ` probability model
   (`n = 1`, `m = 1`, `q = 3 / 4`, `P ≠ Q`, `V(x, y) = y`, `c_test ≡ 0`) satisfying every standing
   and local hypothesis of Theorem 3.1 where all three strict-inequality Algorithm 1 selectors
   (`wcsAlgDtmSet`, `wcsAlgHomoSet`, `wcsAlgHeteSet`) violate FDR control (`FDR = 1 > 3 / 4`),
   whereas `wcsAlgTieDtmSet` satisfies `FDR = 0 ≤ 3 / 4`.
2. **Non-vacuity witness**: `wcsAlgTie_witness_fin2` constructs an explicit `[Nontrivial]` `Fin 2`
   jointly consistent model (`P ≠ Q` on `Bool × ℝ`, `Y ~ Unif[0, 1]`, `n = 1`, `m = 2`) where both
   `wcsAlgTieDtmSet_fdr_le` and `wcsAlgDtmSet_fdr_le_of_atomless` apply.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

section CounterexampleAndWitness

private noncomputable def tieBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private theorem isProbabilityMeasure_tieBoolMeasure :
    IsProbabilityMeasure tieBoolMeasure := by
  constructor
  simp only [tieBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

private theorem iIndepFun_const_test_of_prod_pi {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c₀ : 𝒴) (j : Fin m) :
    iIndepFun (fun (k : Fin n ⊕ Fin m)
        (ω : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) ↦
      Sum.elim (fun i ↦ ω.1 i)
        (fun l ↦ if l = j then ω.2 j else ((ω.2 l).1, c₀)) k)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q)) := by
  let φ : Fin n ⊕ Fin m → 𝒳 × 𝒴 → 𝒳 × 𝒴 := fun k z ↦ match k with
    | Sum.inl _ => z
    | Sum.inr l => if l = j then z else (z.1, c₀)
  have hφ (k : Fin n ⊕ Fin m) : Measurable (φ k) := by
    cases k with
    | inl _ => exact measurable_id
    | inr l =>
      by_cases hlj : l = j
      · simp only [φ, hlj, ↓reduceIte]; exact measurable_id
      · simp only [φ, hlj, ↓reduceIte]; exact measurable_fst.prodMk measurable_const
  have hcomp := (iIndepFun_sum_prod_pi (P := P) (Q := Q) (n := n) (m := m)).comp φ hφ
  convert hcomp using 2 with k
  cases k with
  | inl i => rfl
  | inr l => funext ω; by_cases hlj : l = j <;> simp [φ, hlj]

/-- **Erratum 1 (`appendix.tex:1104`, strict-`<` Theorem 3.1 under score ties)**: with `n = 1`,
`m = 1`, `q = 3 / 4`, distinct covariate-shifted measures `P ≠ Q` on `Bool × ℝ`, monotone score
`V(x, y) = y`, and constant threshold `c_test ≡ 0` (`Y = 0` a.s. so ties occur with probability
`1`), every hypothesis of Theorem 3.1 holds while all three strict-`<` Algorithm 1 selectors
(`wcsAlgDtmSet`, `wcsAlgHomoSet`, `wcsAlgHeteSet`) incur `FDR = 1 > 3 / 4`, whereas
`wcsAlgTieDtmSet` has `FDR = 0 ≤ 3 / 4`. -/
theorem wcsAlg_strict_tie_counterexample :
    let P : Measure (Bool × ℝ) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false).map
        fun b : Bool ↦ (b, (0 : ℝ))
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q : Measure (Bool × ℝ) := P.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let μ : Measure ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) :=
      (Measure.pi fun _ : Fin 1 ↦ P).prod (Measure.pi fun _ : Fin 1 ↦ Q)
    let Z_cal : ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) → Fin 1 → Bool × ℝ := Prod.fst
    let Z_test : ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) → Fin 1 → Bool × ℝ := Prod.snd
    let c_test : ((Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) → Fin 1 → ℝ := fun _ _ ↦ 0
    IsCovariateShift P Q w ∧ P ≠ Q ∧ IsMonotoneScore V ∧
      Measurable (Function.uncurry V) ∧
      (∀ i : Fin 1, μ.map (fun ω ↦ Z_cal ω i) = P) ∧
      (∀ j : Fin 1, μ.map (fun ω ↦ Z_test ω j) = Q) ∧
      (∀ j : Fin 1, iIndepFun (fun (k : Fin 1 ⊕ Fin 1) ω ↦
        Sum.elim (fun i ↦ Z_cal ω i)
          (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) ∧
      ((3 / 4 : ℝ) < ∫ ω, wcsEmpiricalFDP
          (wcsAlgDtmSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
          (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ ∧
        (∀ ξ₀ ∈ Set.Icc (0 : ℝ) 1, (3 / 4 : ℝ) < ∫ ω, wcsEmpiricalFDP
          (wcsAlgHomoSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ₀)
          (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ) ∧
        (∀ ξ : Fin 1 → ℝ, (∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) → (3 / 4 : ℝ) < ∫ ω, wcsEmpiricalFDP
          (wcsAlgHeteSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ)
          (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ)) ∧
      (∫ ω, wcsEmpiricalFDP
        (wcsAlgTieDtmSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
        (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ = 0) := by
  intro P w Q V μ Z_cal Z_test c_test
  have hμb : IsProbabilityMeasure tieBoolMeasure := isProbabilityMeasure_tieBoolMeasure
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_discrete (f := fun b : Bool ↦ (b, (0 : ℝ)))).aemeasurable).mpr hμb
  have hw_meas : Measurable w := Measurable.of_discrete
  have hw_pos : ∀ x, 0 < w x := by intro x; cases x <;> norm_num [w]
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    dsimp only [Q]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hf : Measurable fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1) :=
      (hw_meas.comp measurable_fst).ennreal_ofReal
    dsimp only [P]
    rw [lintegral_map hf Measurable.of_discrete]
    simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, w, ite_true, Bool.false_eq_true, ite_false]
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h12, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h_cov : IsCovariateShift P Q w := ⟨hP_prob, hQ_prob, hw_meas, hw_pos, rfl⟩
  have hP_ne_Q : P ≠ Q := by
    intro h_eq
    have h1 := congrArg (fun ν : Measure (Bool × ℝ) ↦ ν {(true, (0 : ℝ))}) h_eq
    have hp : P {(true, (0 : ℝ))} = 1 / 2 := by
      dsimp only [P]
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have h_pre : (fun b : Bool ↦ (b, (0 : ℝ))) ⁻¹' {(true, (0 : ℝ))} = {true} := by
        ext b; cases b <;> simp
      rw [h_pre]; simp
    have hq_val : Q {(true, (0 : ℝ))} = 3 / 4 := by
      dsimp only [Q]
      rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
      simp only [w, ite_true, hp]
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      rw [h12, h34, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [hp, hq_val] at h1
    have h_diff := congrArg ENNReal.toReal h1
    norm_num [ENNReal.toReal_div] at h_diff
  have hV_mono : IsMonotoneScore V := fun _ _ _ hy ↦ hy
  have hV_meas : Measurable (Function.uncurry V) := measurable_snd
  have hZcal_law (i : Fin 1) : μ.map (fun ω ↦ Z_cal ω i) = P := by
    have hcomp : (fun ω : (Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ) ↦ Z_cal ω i) =
        (fun f : Fin 1 → Bool × ℝ ↦ f i) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 1 ↦ P) i).map_eq]
  have hZtest_law (j : Fin 1) : μ.map (fun ω ↦ Z_test ω j) = Q := by
    have hcomp : (fun ω : (Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ) ↦ Z_test ω j) =
        (fun f : Fin 1 → Bool × ℝ ↦ f j) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 1 ↦ Q) j).map_eq]
  have h_indep (j : Fin 1) : iIndepFun (fun (k : Fin 1 ⊕ Fin 1) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ :=
    iIndepFun_const_test_of_prod_pi (0 : ℝ) j
  have hs_P : P {z : Bool × ℝ | z.2 = 0}ᶜ = 0 := by
    dsimp only [P]
    rw [Measure.map_apply Measurable.of_discrete
      (measurableSet_eq_fun measurable_snd measurable_const).compl]
    have hpre : (fun b : Bool ↦ (b, (0 : ℝ))) ⁻¹' {z : Bool × ℝ | z.2 = 0}ᶜ = ∅ := by
      ext b; simp
    rw [hpre, measure_empty]
  have hs_Q : Q {z : Bool × ℝ | z.2 = 0}ᶜ = 0 := by
    dsimp only [Q]
    rw [withDensity_apply _ (measurableSet_eq_fun measurable_snd measurable_const).compl]
    exact setLIntegral_measure_zero _ _ hs_P
  have hae_zero_ω : ∀ᵐ ω ∂μ, (ω.1 0).2 = 0 ∧ (ω.2 0).2 = 0 := by
    have h1 : ∀ᵐ ω ∂μ, (ω.1 0).2 = 0 := by
      refine ae_iff.mpr ?_
      have hm1 : Measurable fun ω : (Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ) ↦ Z_cal ω 0 :=
        (measurable_pi_apply 0).comp measurable_fst
      have h_eq : {ω : (Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ) | ¬(ω.1 0).2 = 0} =
          (fun ω ↦ Z_cal ω 0) ⁻¹' {z : Bool × ℝ | z.2 = 0}ᶜ := rfl
      rw [h_eq, ← Measure.map_apply hm1
        (measurableSet_eq_fun measurable_snd measurable_const).compl, hZcal_law 0]
      exact hs_P
    have h2 : ∀ᵐ ω ∂μ, (ω.2 0).2 = 0 := by
      refine ae_iff.mpr ?_
      have hm2 : Measurable fun ω : (Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ) ↦ Z_test ω 0 :=
        (measurable_pi_apply 0).comp measurable_snd
      have h_eq : {ω : (Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ) | ¬(ω.2 0).2 = 0} =
          (fun ω ↦ Z_test ω 0) ⁻¹' {z : Bool × ℝ | z.2 = 0}ᶜ := rfl
      rw [h_eq, ← Measure.map_apply hm2
        (measurableSet_eq_fun measurable_snd measurable_const).compl, hZtest_law 0]
      exact hs_Q
    exact h1.and h2
  have h_pval_le (ω : (Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ))
      (hω : (ω.1 0).2 = 0 ∧ (ω.2 0).2 = 0) :
      weightedConformalPVal w V (Z_cal ω) (Z_test ω 0).1 (c_test ω 0) ≤ 3 / 4 := by
    rw [weightedConformalPVal_def, weightedPValFromScores_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [V, Z_cal, Z_test, c_test, hω.1, lt_self_iff_false, ↓reduceIte, zero_add]
    cases (ω.1 0).1 <;> cases (ω.2 0).1 <;> norm_num [w]
  have h_loo_one (ω : (Fin 1 → Bool × ℝ) × (Fin 1 → Bool × ℝ)) :
      wcsLOOCount (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) 0 = 1 :=
    le_antisymm ((wcsLOOCount_le_card _ _ _ _ _ _ _).trans_eq rfl)
      (one_le_wcsLOOCount (by norm_num) _ _ _ _ _ _)
  have h_hete_ae (ξ : Fin 1 → ℝ) (hξ : ∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) :
      (fun ω ↦ wcsEmpiricalFDP
        (wcsAlgHeteSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ)
        (fun j ↦ (Z_test ω j).2 ≤ c_test ω j)) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae_zero_ω] with ω hω
    have hmem : 0 ∈ wcsAlgHeteSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ := by
      rw [wcsAlgHeteSet_def, mem_wcsHeteSet_iff]
      have hcnt_pos : 1 ≤ wcsHeteCount (3 / 4)
          (fun j ↦ weightedConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j))
          (wcsLOOCount (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) ξ := by
        rw [wcsHeteCount_eq_sup]
        refine le_trans ?_ (Finset.le_sup (Finset.mem_Icc.mpr ⟨le_rfl, by simp⟩))
        have h_all :
            Finset.univ ⊆ @Finset.filter (Fin 1)
              (fun j ↦ weightedConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j) ≤
                wcsThreshold (3 / 4) (wcsLOOCount (3 / 4) w V (Z_cal ω)
                  (fun l ↦ (Z_test ω l).1) (c_test ω)) j ∧
                ξ j * (wcsLOOCount (3 / 4) w V (Z_cal ω)
                  (fun l ↦ (Z_test ω l).1) (c_test ω) j : ℝ) ≤ (1 : ℝ))
              (Classical.decPred _) Finset.univ := by
          intro j _
          rw [Subsingleton.elim j 0]
          refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ 0, ?_, ?_⟩
          · rw [wcsThreshold_def, h_loo_one ω, Fintype.card_fin]
            simpa using h_pval_le ω hω
          · rw [h_loo_one ω]; simpa using (hξ 0).2
        have h_card := Finset.card_le_card h_all
        simp only [Finset.card_univ, Fintype.card_fin] at h_card
        split_ifs with hc
        · exact le_rfl
        · exact absurd (by convert h_card; simp) hc
      have hcnt_le : wcsHeteCount (3 / 4)
          (fun j ↦ weightedConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j))
          (wcsLOOCount (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) ξ ≤ 1 :=
        (wcsHeteCount_le_card _ _ _ _).trans_eq (Fintype.card_fin 1)
      have hcnt_eq : wcsHeteCount (3 / 4)
          (fun j ↦ weightedConformalPVal w V (Z_cal ω) (Z_test ω j).1 (c_test ω j))
          (wcsLOOCount (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω)) ξ = 1 :=
        le_antisymm hcnt_le hcnt_pos
      refine ⟨hcnt_pos, ?_, ?_⟩
      · rw [wcsThreshold_def, h_loo_one ω, Fintype.card_fin]
        simpa using h_pval_le ω hω
      · rw [h_loo_one ω, hcnt_eq]; simpa using (hξ 0).2
    have hR : wcsAlgHeteSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ =
        {0} := by
      ext j; rw [Subsingleton.elim j 0]; simp [hmem]
    rw [wcsEmpiricalFDP_def, hR]
    have hfilt : @Finset.filter (Fin 1) (fun j ↦ (Z_test ω j).2 ≤ c_test ω j)
        (Classical.decPred _) ({0} : Finset (Fin 1)) = {0} := by
      ext j; rw [Subsingleton.elim j 0]
      rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _]
      simp [Z_test, c_test, hω.2]
    rw [hfilt]
    norm_num
  have h_tie_ae :
      (fun ω ↦ wcsEmpiricalFDP
        (wcsAlgTieDtmSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
        (fun j ↦ (Z_test ω j).2 ≤ c_test ω j)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae_zero_ω] with ω hω
    have h_pval_one :
        tieInclusiveConformalPVal w V (Z_cal ω) (Z_test ω 0).1 (c_test ω 0) = 1 := by
      rw [tieInclusiveConformalPVal_def, tieInclusivePValFromScores_def,
        Fin.sum_univ_one, Fin.sum_univ_one]
      have hW : 0 < w (Z_cal ω 0).1 + w (Z_test ω 0).1 :=
        add_pos (hw_pos _) (hw_pos _)
      simp only [V, Z_cal, Z_test, c_test, hω.1, le_refl, ↓reduceIte]
      exact div_self hW.ne'
    have hnot : 0 ∉ wcsAlgTieDtmSet (3 / 4) w V (Z_cal ω)
        (fun l ↦ (Z_test ω l).1) (c_test ω) := by
      intro hmem
      rw [wcsAlgTieDtmSet_def, mem_wcsDtmSet_iff] at hmem
      have hp_le := hmem.2.1
      rw [h_pval_one, wcsThreshold_def, h_loo_one ω, Fintype.card_fin] at hp_le
      norm_num at hp_le
    have hR : wcsAlgTieDtmSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) = ∅ := by
      ext j; rw [Subsingleton.elim j 0]; simp [hnot]
    rw [wcsEmpiricalFDP_def, hR]
    simp
  have h_int_hete (ξ : Fin 1 → ℝ) (hξ : ∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1) :
      (3 / 4 : ℝ) < ∫ ω, wcsEmpiricalFDP
        (wcsAlgHeteSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ)
        (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ := by
    rw [integral_congr_ae (h_hete_ae ξ hξ), integral_const, probReal_univ, smul_eq_mul, mul_one]
    norm_num
  have h_int_homo (ξ₀ : ℝ) (hξ₀ : ξ₀ ∈ Set.Icc (0 : ℝ) 1) :
      (3 / 4 : ℝ) < ∫ ω, wcsEmpiricalFDP
        (wcsAlgHomoSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω) ξ₀)
        (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ := by
    simpa [wcsAlgHomoSet_def, wcsHomoSet_def, ← wcsAlgHeteSet_def] using
      h_int_hete (fun _ ↦ ξ₀) (fun _ ↦ hξ₀)
  have h_int_dtm :
      (3 / 4 : ℝ) < ∫ ω, wcsEmpiricalFDP
        (wcsAlgDtmSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
        (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ := by
    simpa [wcsAlgDtmSet_def, wcsDtmSet_def, ← wcsAlgHomoSet_def] using
      h_int_homo 1 ⟨zero_le_one, le_rfl⟩
  have h_int_tie :
      ∫ ω, wcsEmpiricalFDP
        (wcsAlgTieDtmSet (3 / 4) w V (Z_cal ω) (fun l ↦ (Z_test ω l).1) (c_test ω))
        (fun j ↦ (Z_test ω j).2 ≤ c_test ω j) ∂μ = 0 := by
    rw [integral_congr_ae h_tie_ae, integral_zero]
  exact ⟨h_cov, hP_ne_Q, hV_mono, hV_meas, hZcal_law, hZtest_law, h_indep,
    ⟨h_int_dtm, h_int_homo, h_int_hete⟩, h_int_tie⟩

/-- Concrete `[Nontrivial]` `Fin 2` non-vacuity witness for `wcsAlgTieDtmSet_fdr_le`,
`wcsAlgTieHomoSet_fdr_le`, `wcsAlgTieHeteSet_fdr_le`, and `wcsAlgDtmSet_fdr_le_of_atomless` with
genuine covariate shift `P ≠ Q` on `Bool × ℝ`. -/
theorem wcsAlgTie_witness_fin2 :
    let P_base : Measure (Bool × ℝ) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q_base : Measure (Bool × ℝ) := P_base.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let μ : Measure ((Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ)) :=
      (Measure.pi fun _ : Fin 1 ↦ P_base).prod (Measure.pi fun _ : Fin 2 ↦ Q_base)
    IsCovariateShift P_base Q_base w ∧ P_base ≠ Q_base ∧
      Nontrivial (Fin 2) ∧
      (∫ ω, wcsEmpiricalFDP
        (wcsAlgTieDtmSet (1 / 2) w V ω.1 (fun l ↦ (ω.2 l).1) (fun _ ↦ (1 / 2 : ℝ)))
        (fun j ↦ (ω.2 j).2 ≤ (1 / 2 : ℝ)) ∂μ ≤ 1 / 2) ∧
      (∫ ω, wcsEmpiricalFDP
        (wcsAlgDtmSet (1 / 2) w V ω.1 (fun l ↦ (ω.2 l).1) (fun _ ↦ (1 / 2 : ℝ)))
        (fun j ↦ (ω.2 j).2 ≤ (1 / 2 : ℝ)) ∂μ ≤ 1 / 2) := by
  intro P_base w Q_base V μ
  have hμb : IsProbabilityMeasure tieBoolMeasure := isProbabilityMeasure_tieBoolMeasure
  have h_unif : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P_base :=
    Measure.prod.instIsProbabilityMeasure tieBoolMeasure _
  have hw_meas : Measurable w := Measurable.of_discrete
  have hw_pos : ∀ x, 0 < w x := fun x ↦ by cases x <;> norm_num [w]
  have hQ_prob : IsProbabilityMeasure Q_base := by
    constructor
    dsimp only [Q_base, P_base]
    have hf_meas : Measurable fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1) :=
      (hw_meas.comp measurable_fst).ennreal_ofReal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod (fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1)) hf_meas.aemeasurable]
    simp_rw [lintegral_const, measure_univ, mul_one]
    simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, w, ite_true, Bool.false_eq_true, ite_false]
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h12, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h_cov : IsCovariateShift P_base Q_base w := ⟨hP_prob, hQ_prob, hw_meas, hw_pos, rfl⟩
  have hP_ne_Q : P_base ≠ Q_base := by
    intro h_eq
    have h1 := congrArg (fun ν : Measure (Bool × ℝ) ↦ ν ({true} ×ˢ Set.univ)) h_eq
    have hp : P_base ({true} ×ˢ Set.univ) = 1 / 2 := by
      rw [Measure.prod_prod, measure_univ, mul_one]
      simp
    have hq_val : Q_base ({true} ×ˢ Set.univ) = 3 / 4 := by
      dsimp only [Q_base]
      rw [withDensity_apply _ ((measurableSet_singleton true).prod MeasurableSet.univ)]
      have h_congr :
          (∫⁻ z in {true} ×ˢ Set.univ, ENNReal.ofReal (w z.1) ∂P_base) =
            ∫⁻ _ in {true} ×ˢ Set.univ, ENNReal.ofReal (3 / 2 : ℝ) ∂P_base :=
        setLIntegral_congr_fun ((measurableSet_singleton true).prod MeasurableSet.univ)
          fun z hz ↦ by
            have hz1 : z.1 = true := Set.mem_singleton_iff.mp (Set.mem_prod.mp hz).1
            simp [w, hz1]
      rw [h_congr, setLIntegral_const, hp]
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      rw [h12, ← ENNReal.ofReal_mul (by norm_num), h34]; norm_num
    rw [hp, hq_val] at h1
    have h_diff := congrArg ENNReal.toReal h1
    norm_num [ENNReal.toReal_div] at h_diff
  have hP_atomless (v : ℝ) : P_base {z : Bool × ℝ | V z.1 z.2 = v} = 0 := by
    have heq : {z : Bool × ℝ | V z.1 z.2 = v} = Set.univ ×ˢ {v} := by
      ext z; simp [V]
    rw [heq, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton v),
      measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
  have hZcal_law (i : Fin 1) : μ.map (fun ω ↦ ω.1 i) = P_base := by
    have hcomp : (fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦ ω.1 i) =
        (fun f : Fin 1 → Bool × ℝ ↦ f i) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 1 ↦ P_base) i).map_eq]
  have hZtest_law (j : Fin 2) : μ.map (fun ω ↦ ω.2 j) = Q_base := by
    have hcomp : (fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦ ω.2 j) =
        (fun f : Fin 2 → Bool × ℝ ↦ f j) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 2 ↦ Q_base) j).map_eq]
  have h_indep (j : Fin 2) : iIndepFun (fun (k : Fin 1 ⊕ Fin 2) ω ↦
      Sum.elim (fun i ↦ ω.1 i)
        (fun l ↦ if l = j then ω.2 j else ((ω.2 l).1, (1 / 2 : ℝ))) k) μ :=
    iIndepFun_const_test_of_prod_pi (1 / 2 : ℝ) j
  have h1 := wcsAlgTieDtmSet_fdr_le h_cov (fun _ _ _ hy ↦ hy) measurable_snd
    (by norm_num : (0 : ℝ) ≤ 1 / 2) measurable_fst measurable_snd measurable_const
    measurableSet_le' hZcal_law hZtest_law h_indep
  have h2 := wcsAlgDtmSet_fdr_le_of_atomless h_cov (fun _ _ _ hy ↦ hy) measurable_snd
    hP_atomless (by norm_num : (0 : ℝ) ≤ 1 / 2) measurable_fst measurable_snd measurable_const
    measurableSet_le' hZcal_law hZtest_law h_indep
  exact ⟨h_cov, hP_ne_Q, inferInstance, h1, h2⟩

end CounterexampleAndWitness

end Papers.arxiv_2307_09291
