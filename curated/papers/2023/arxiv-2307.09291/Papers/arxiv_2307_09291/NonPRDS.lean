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

public import Papers.arxiv_2307_09291.Pruning
public import Papers.arxiv_2307_09291.NonPRDSIntegrals
public import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Non-PRDS Counterexample for Weighted Conformal P-Values (Proposition 2.4)

Formalization of Section 2.2 Proposition 2.4 and Appendix B.3 of Jin and Candès
(`arXiv:2307.09291v1`), under standard Lean axioms,
building on `NonPRDSBase` and `NonPRDSIntegrals`:

1. **Symmetric total bivariate probability (`\eqref{eq:prob2}`, `\eqref{eq:prob3}`)**:
   Combining `nonPRDS_prob_one_tenth_three_fifths_lt_cal` (`47/4800`) and
   `nonPRDS_prob_one_tenth_three_fifths_between_cal` (`361/72000`) via `(W₁, W₂)` calibration
   symmetry yields `nonPRDS_prob_one_tenth_three_fifths`:
   `ℙ(p_{j₁} ≤ 1/10, p_{j₂} ≥ 3/5) = 533 / 18000`.
2. **Failure of PRDS**:
   - Event-level tail PRDS impossibility: `nonPRDS_not_isTailPRDS_singleton` and
     `nonPRDS_not_isTailPRDS`.
   - Regular conditional kernel PRDS impossibility: `nonPRDS_not_prdsKernel` and
     `nonPRDS_condDistrib_not_prdsKernel` (`ProbabilityTheory.condDistrib`).
   - Existential Proposition 2.4: `prop_counter_PRDS`.

## Main declarations

- `Papers.arxiv_2307_09291.nonPRDS_prob_one_tenth_three_fifths`
- `Papers.arxiv_2307_09291.nonPRDS_not_isTailPRDS_singleton`,
  `Papers.arxiv_2307_09291.nonPRDS_not_isTailPRDS`
- `Papers.arxiv_2307_09291.nonPRDS_not_prdsKernel`,
  `Papers.arxiv_2307_09291.nonPRDS_condDistrib_not_prdsKernel`,
  `Papers.arxiv_2307_09291.prop_counter_PRDS`

## Source correspondence

- Section 2.2, Proposition 2.4 (`\label{prop:counter_PRDS}`, `sec2_pval.tex:96-103`) and
  Appendix B.3 (`\label{app:subsec_prds}`, `appendix.tex:350-512`).

## Formalization Notes

See `Papers.arxiv-2307.09291.NonPRDSIntegrals` for the minor intermediate display typos in
Appendix B.3 (`appendix.tex:423,438,442,460,485,498`); the main claim (Proposition 2.4) and
final numerical probabilities (`547/72000`, `47/4800`, `361/72000`, `533/18000`,
`533/7200 < 547/7200`) are exact.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

/-! ### Section 3: Total probability `ℙ(p_{j₁} ≤ 1/10, p_{j₂} ≥ 3/5) = 533 / 18000` -/

section BivariateSymmetry

private def nonPRDSCalSwap (m : ℕ)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) :
    (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) :=
  (ω.1 ∘ Equiv.swap (0 : Fin 2) 1, ω.2)

private lemma measurePreserving_nonPRDSCalSwap (m : ℕ) :
    MeasurePreserving (nonPRDSCalSwap m) (nonPRDSMeasure m) (nonPRDSMeasure m) := by
  have hpi := measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ nonPRDSP) (Equiv.swap (0 : Fin 2) 1)
  have hcomp : MeasurePreserving
      (Prod.map (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ × ℝ) (Equiv.swap (0 : Fin 2) 1))
        (id : (Fin m → ℝ × ℝ) × (Fin m → ℝ) → _))
      (nonPRDSMeasure m) (nonPRDSMeasure m) :=
    hpi.prod (MeasurePreserving.id _)
  have hm : Measurable (nonPRDSCalSwap m) :=
    (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (Equiv.swap (0 : Fin 2) 1 i)).comp measurable_fst).prodMk
      measurable_snd
  refine hcomp.congr hm (ae_of_all _ fun ω ↦ ?_)
  refine Prod.ext ?_ rfl
  funext i
  simp [nonPRDSCalSwap, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

private lemma nonPRDSPVal_calSwap (m : ℕ)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) (j : Fin m) :
    nonPRDSPVal m (nonPRDSCalSwap m ω) j = nonPRDSPVal m ω j := by
  rw [nonPRDSPVal_eq_coordPVal, nonPRDSPVal_eq_coordPVal]
  exact nonPRDSCoordPVal_swap _ _ _ _

private lemma ae_mem_good_nonPRDS (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂) :
    ∀ᵐ ω ∂(nonPRDSMeasure m),
      (ω.1 0).1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) ∧
      (ω.1 1).1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) ∧
      (ω.2.1 j₂).1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) ∧
      ω.2.2 j₂ ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ω.1 0).1 ≠ (ω.1 1).1 ∧
      (ω.2.1 j₂).1 ≠ (ω.1 0).1 ∧
      (ω.2.1 j₂).1 ≠ (ω.1 1).1 := by
  have hmp := measurePreserving_nonPRDSPairProj m hjne
  have hgood6 :
      ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ∂nonPRDSProd6,
        p.1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) ∧
        p.2.1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) ∧
        p.2.2.2.1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) ∧
        p.2.2.2.2.2 ∈ Set.Ioc (0 : ℝ) 1 ∧
        p.1 ≠ p.2.1 ∧ p.2.2.2.1 ≠ p.1 ∧ p.2.2.2.1 ≠ p.2.1 := by
    have hp1 : ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ∂nonPRDSProd6,
        p.1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) :=
      Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
    have hp2 : ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ∂nonPRDSProd6,
        p.2.1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hq_mem : ∀ᵐ x ∂nonPRDSBaseXQ, x ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) := by
      have hae := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (1 / 2 : ℝ)) (b := 3 / 2)
      exact (withDensity_absolutelyContinuous nonPRDSBaseX _).ae_le hae
    have hp3 : ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ∂nonPRDSProd6,
        p.2.2.2.1 ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) :=
      (Measure.quasiMeasurePreserving_fst.comp (Measure.quasiMeasurePreserving_snd.comp
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd))).ae hq_mem
    have hp4 : ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ∂nonPRDSProd6,
        p.2.2.2.2.2 ∈ Set.Ioc (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd.comp (Measure.quasiMeasurePreserving_snd.comp
        (Measure.quasiMeasurePreserving_snd.comp (Measure.quasiMeasurePreserving_snd.comp
          Measure.quasiMeasurePreserving_snd)))).ae
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hsing_x (a : ℝ) : nonPRDSBaseX {a} = 0 := by
      rw [nonPRDSBaseX_eq_volume_restrict, Measure.restrict_apply (MeasurableSet.singleton a)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton a)
    have hsing_xq (a : ℝ) : nonPRDSBaseXQ {a} = 0 := by
      rw [nonPRDSBaseXQ_def, withDensity_apply _ (MeasurableSet.singleton a)]
      exact setLIntegral_measure_zero {a} _ (hsing_x a)
    have hne12 : ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ∂nonPRDSProd6, p.1 ≠ p.2.1 := by
      have hsub : {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | ¬ p.1 ≠ p.2.1} =
          {p | p.1 = p.2.1} := by ext p; simp
      rw [ae_iff, hsub]
      have hmeas : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 = p.2.1} :=
        measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
      rw [nonPRDSProd6_def, Measure.prod_apply hmeas]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w₁ ↦ ?_)
      dsimp only
      have hmeas2 : MeasurableSet (Prod.mk w₁ ⁻¹' {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 = p.2.1}) :=
        hmeas.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.prod_apply hmeas2]
      have hsub2 (w₂ : ℝ) : Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹'
          {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 = p.2.1}) = if w₁ = w₂ then Set.univ else ∅ := by
        ext q; split_ifs with h <;> simp [h]
      have hae2 : ∀ᵐ w₂ ∂nonPRDSBaseX, w₁ ≠ w₂ := by
        rw [ae_iff]
        have heq : {w₂ : ℝ | ¬ w₁ ≠ w₂} = {w₁} := by ext w₂; simp [eq_comm]
        rw [heq]; exact hsing_x w₁
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hae2] with w₂ hw2
      rw [hsub2 w₂, ite_eq_right hw2, measure_empty]
      rfl
    have hne41 : ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ∂nonPRDSProd6, p.2.2.2.1 ≠ p.1 := by
      have hmeas : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.1 = p.1} :=
        measurableSet_eq_fun
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
          measurable_fst
      rw [ae_iff, show {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | ¬ p.2.2.2.1 ≠ p.1} =
          {p | p.2.2.2.1 = p.1} from by ext p; simp]
      rw [nonPRDSProd6_def, Measure.prod_apply hmeas]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w₁ ↦ ?_)
      dsimp only
      rw [Measure.prod_apply (hmeas.preimage measurable_prodMk_left)]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w₂ ↦ ?_)
      dsimp only
      rw [Measure.prod_apply ((hmeas.preimage measurable_prodMk_left).preimage
        measurable_prodMk_left)]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t₁ ↦ ?_)
      dsimp only
      have hpre : Prod.mk t₁ ⁻¹' (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹'
          {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.1 = p.1})) = {w₁} ×ˢ Set.univ := by
        ext q; simp
      rw [hpre, Measure.prod_prod, hsing_xq w₁, zero_mul]
      rfl
    have hne42 : ∀ᵐ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ∂nonPRDSProd6, p.2.2.2.1 ≠ p.2.1 := by
      have hmeas : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.1 = p.2.1} :=
        measurableSet_eq_fun
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
          (measurable_fst.comp measurable_snd)
      rw [ae_iff, show {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | ¬ p.2.2.2.1 ≠ p.2.1} =
          {p | p.2.2.2.1 = p.2.1} from by ext p; simp]
      rw [nonPRDSProd6_def, Measure.prod_apply hmeas]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w₁ ↦ ?_)
      dsimp only
      rw [Measure.prod_apply (hmeas.preimage measurable_prodMk_left)]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w₂ ↦ ?_)
      dsimp only
      rw [Measure.prod_apply ((hmeas.preimage measurable_prodMk_left).preimage
        measurable_prodMk_left)]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t₁ ↦ ?_)
      dsimp only
      have hpre : Prod.mk t₁ ⁻¹' (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹'
          {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.1 = p.2.1})) = {w₂} ×ˢ Set.univ := by
        ext q; simp
      rw [hpre, Measure.prod_prod, hsing_xq w₂, zero_mul]
      rfl
    filter_upwards [hp1, hp2, hp3, hp4, hne12, hne41, hne42] with p h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact hmp.quasiMeasurePreserving.ae hgood6

/-- Appendix B.3: `ℙ(p_{j₁} ≤ 1/10, p_{j₂} ≥ 3/5) = 533 / 18000` for any `j₁ ≠ j₂`. -/
theorem nonPRDS_prob_one_tenth_three_fifths (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂) :
    (nonPRDSMeasure m).real
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂} = 533 / 18000 := by
  let E : Set _ := {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂}
  let E₁ : Set _ := {ω | (ω.2.1 j₂).1 < (ω.1 0).1 ∧ (ω.1 0).1 < (ω.1 1).1 ∧ ω ∈ E}
  let E₂ : Set _ := {ω | (ω.2.1 j₂).1 < (ω.1 1).1 ∧ (ω.1 1).1 < (ω.1 0).1 ∧ ω ∈ E}
  let E₃ : Set _ := {ω | (ω.1 0).1 < (ω.2.1 j₂).1 ∧ (ω.2.1 j₂).1 < (ω.1 1).1 ∧ ω ∈ E}
  let E₄ : Set _ := {ω | (ω.1 1).1 < (ω.2.1 j₂).1 ∧ (ω.2.1 j₂).1 < (ω.1 0).1 ∧ ω ∈ E}
  have hpreE₂ : E₂ = nonPRDSCalSwap m ⁻¹' E₁ := by
    ext ω
    simp only [Set.mem_preimage, E₁, E₂, E, Set.mem_ofPred_eq, nonPRDSPVal_calSwap]
    dsimp only [nonPRDSCalSwap, Function.comp_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hpreE₄ : E₄ = nonPRDSCalSwap m ⁻¹' E₃ := by
    ext ω
    simp only [Set.mem_preimage, E₃, E₄, E, Set.mem_ofPred_eq, nonPRDSPVal_calSwap]
    dsimp only [nonPRDSCalSwap, Function.comp_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hmE₁ : MeasurableSet E₁ := by
    have h0 : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦
        (ω.1 0).1 := by fun_prop
    have h1 : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦
        (ω.1 1).1 := by fun_prop
    have ht : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦
        (ω.2.1 j₂).1 := by fun_prop
    have hE : MeasurableSet E := (measurableSet_le (measurable_nonPRDSPVal_coord m j₁)
      measurable_const).inter
      (measurableSet_le measurable_const (measurable_nonPRDSPVal_coord m j₂))
    exact (measurableSet_lt ht h0).inter ((measurableSet_lt h0 h1).inter hE)
  have hmE₂ : MeasurableSet E₂ :=
    hpreE₂ ▸ hmE₁.preimage (measurePreserving_nonPRDSCalSwap m).measurable
  have hmE₃ : MeasurableSet E₃ := by
    have h0 : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦
        (ω.1 0).1 := by fun_prop
    have h1 : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦
        (ω.1 1).1 := by fun_prop
    have ht : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦
        (ω.2.1 j₂).1 := by fun_prop
    have hE : MeasurableSet E := (measurableSet_le (measurable_nonPRDSPVal_coord m j₁)
      measurable_const).inter
      (measurableSet_le measurable_const (measurable_nonPRDSPVal_coord m j₂))
    exact (measurableSet_lt h0 ht).inter ((measurableSet_lt ht h1).inter hE)
  have hmE₄ : MeasurableSet E₄ :=
    hpreE₄ ▸ hmE₃.preimage (measurePreserving_nonPRDSCalSwap m).measurable
  have hvalE₁ : (nonPRDSMeasure m).real E₁ = 47 / 4800 :=
    nonPRDS_prob_one_tenth_three_fifths_lt_cal m hjne
  have hvalE₂ : (nonPRDSMeasure m).real E₂ = 47 / 4800 := by
    rw [hpreE₂, (measurePreserving_nonPRDSCalSwap m).measureReal_preimage hmE₁.nullMeasurableSet]
    exact hvalE₁
  have hvalE₃ : (nonPRDSMeasure m).real E₃ = 361 / 72000 :=
    nonPRDS_prob_one_tenth_three_fifths_between_cal m hjne
  have hvalE₄ : (nonPRDSMeasure m).real E₄ = 361 / 72000 := by
    rw [hpreE₄, (measurePreserving_nonPRDSCalSwap m).measureReal_preimage hmE₃.nullMeasurableSet]
    exact hvalE₃
  have hdis12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2.1 h2.2.1
  have hdis13 : Disjoint E₁ E₃ := Set.disjoint_left.mpr fun _ h1 h3 ↦ lt_asymm h1.1 h3.1
  have hdis14 : Disjoint E₁ E₄ :=
    Set.disjoint_left.mpr fun _ h1 h4 ↦ lt_asymm (h1.1.trans h1.2.1) h4.1
  have hdis23 : Disjoint E₂ E₃ :=
    Set.disjoint_left.mpr fun _ h2 h3 ↦ lt_asymm (h2.1.trans h2.2.1) h3.1
  have hdis24 : Disjoint E₂ E₄ := Set.disjoint_left.mpr fun _ h2 h4 ↦ lt_asymm h2.1 h4.1
  have hdis34 : Disjoint E₃ E₄ :=
    Set.disjoint_left.mpr fun _ h3 h4 ↦ lt_asymm (h3.1.trans h3.2.1) (h4.1.trans h4.2.1)
  have hae_eq : E =ᵐ[nonPRDSMeasure m] (E₁ ∪ E₂ ∪ E₃ ∪ E₄ : Set _) := by
    filter_upwards [ae_mem_good_nonPRDS m hjne] with ω ⟨hw1, hw2, ht2, hu2, h12, ht1, ht2'⟩
    refine ⟨fun hE ↦ ?_, fun hU ↦ ?_⟩
    · have hnot_both : ¬ ((ω.1 0).1 < (ω.2.1 j₂).1 ∧ (ω.1 1).1 < (ω.2.1 j₂).1) := by
        rintro ⟨ha, hb⟩
        have hp2 := hE.2
        rw [nonPRDSPVal_eq_coordPVal, nonPRDSCoordPVal_def] at hp2
        have hww1 : nonPRDSWeight (ω.1 0).1 = (ω.1 0).1 := by
          rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw1.1.le, hw1.2⟩ h]
        have hww2 : nonPRDSWeight (ω.1 1).1 = (ω.1 1).1 := by
          rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw2.1.le, hw2.2⟩ h]
        have hwt : nonPRDSWeight (ω.2.1 j₂).1 = (ω.2.1 j₂).1 := by
          rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht2.1.le, ht2.2⟩ h]
        have hna : ¬ (ω.2.1 j₂).1 < (ω.1 0).1 := not_lt.mpr ha.le
        have hnb : ¬ (ω.2.1 j₂).1 < (ω.1 1).1 := not_lt.mpr hb.le
        simp only [hna, hnb, ht1, ht2', ↓reduceIte, hww1, hww2, hwt, zero_add, add_zero] at hp2
        have hden : 0 < (ω.1 0).1 + (ω.1 1).1 + (ω.2.1 j₂).1 := by
          linarith [hw1.1, hw2.1, ht2.1]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hden] at hp2
        have htu : (ω.2.1 j₂).1 * ω.2.2 j₂ ≤ (ω.2.1 j₂).1 * 1 :=
          mul_le_mul_of_nonneg_left hu2.2 (by linarith [ht2.1])
        linarith [hw1.1, hw2.1, ht2.2]
      rcases lt_or_gt_of_ne h12 with h1_2 | h2_1
      · rcases lt_or_gt_of_ne ht1 with ht_1 | h1_t
        · exact Or.inl (Or.inl (Or.inl ⟨ht_1, h1_2, hE⟩))
        · rcases lt_or_gt_of_ne ht2' with ht_2 | h2_t
          · exact Or.inl (Or.inr ⟨h1_t, ht_2, hE⟩)
          · exact absurd ⟨h1_t, h2_t⟩ hnot_both
      · rcases lt_or_gt_of_ne ht2' with ht_2 | h2_t
        · exact Or.inl (Or.inl (Or.inr ⟨ht_2, h2_1, hE⟩))
        · rcases lt_or_gt_of_ne ht1 with ht_1 | h1_t
          · exact Or.inr ⟨h2_t, ht_1, hE⟩
          · exact absurd ⟨h1_t, h2_t⟩ hnot_both
    · rcases hU with ((h1 | h2) | h3) | h4
      · exact h1.2.2
      · exact h2.2.2
      · exact h3.2.2
      · exact h4.2.2
  have hdis123 : Disjoint (E₁ ∪ E₂) E₃ := hdis13.union_left hdis23
  have hdis1234 : Disjoint ((E₁ ∪ E₂) ∪ E₃) E₄ :=
    (hdis14.union_left hdis24).union_left hdis34
  rw [measureReal_congr hae_eq, measureReal_union hdis1234 hmE₄, measureReal_union hdis123 hmE₃,
    measureReal_union hdis12 hmE₂, hvalE₁, hvalE₂, hvalE₃, hvalE₄]
  norm_num

end BivariateSymmetry

/-! ### Section 4: Failure of PRDS and Proposition 2.4 -/

section PRDSFailure

private lemma nonPRDS_prob_Ico (m : ℕ) (j : Fin m) :
    (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j ∈ Set.Ico (3 / 5 : ℝ) (9 / 10)} = 3 / 10 := by
  have hm1 : MeasurableSet {ω | (3 / 5 : ℝ) ≤ nonPRDSPVal m ω j} :=
    measurableSet_le measurable_const (measurable_nonPRDSPVal_coord m j)
  have hm2 : MeasurableSet {ω | (9 / 10 : ℝ) ≤ nonPRDSPVal m ω j} :=
    measurableSet_le measurable_const (measurable_nonPRDSPVal_coord m j)
  have hsub : {ω | (9 / 10 : ℝ) ≤ nonPRDSPVal m ω j} ⊆
      {ω | (3 / 5 : ℝ) ≤ nonPRDSPVal m ω j} :=
    fun _ h ↦ (by norm_num : (3 / 5 : ℝ) ≤ 9 / 10).trans h
  have hdiff : {ω | nonPRDSPVal m ω j ∈ Set.Ico (3 / 5 : ℝ) (9 / 10)} =
      {ω | (3 / 5 : ℝ) ≤ nonPRDSPVal m ω j} \ {ω | (9 / 10 : ℝ) ≤ nonPRDSPVal m ω j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, mem_sdiff, not_le]
  rw [hdiff, measureReal_sdiff hsub hm2 (measure_ne_top _ _),
    nonPRDS_prob_ge m j ⟨by norm_num, by norm_num⟩,
    nonPRDS_prob_ge m j ⟨by norm_num, by norm_num⟩]
  norm_num

private lemma nonPRDS_prob_le_Ico (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂) :
    (nonPRDSMeasure m).real
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧
        nonPRDSPVal m ω j₂ ∈ Set.Ico (3 / 5 : ℝ) (9 / 10)} = 1585 / 72000 := by
  have hm2 : MeasurableSet
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 9 / 10 ≤ nonPRDSPVal m ω j₂} :=
    (measurableSet_le (measurable_nonPRDSPVal_coord m j₁) measurable_const).inter
      (measurableSet_le measurable_const (measurable_nonPRDSPVal_coord m j₂))
  have hsub : {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 9 / 10 ≤ nonPRDSPVal m ω j₂} ⊆
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂} :=
    fun _ h ↦ ⟨h.1, (by norm_num : (3 / 5 : ℝ) ≤ 9 / 10).trans h.2⟩
  have hdiff :
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ nonPRDSPVal m ω j₂ ∈ Set.Ico (3 / 5 : ℝ) (9 / 10)} =
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂} \
        {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 9 / 10 ≤ nonPRDSPVal m ω j₂} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, mem_sdiff, not_and, not_le]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun _ ↦ h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3 h1⟩⟩
  rw [hdiff, measureReal_sdiff hsub hm2 (measure_ne_top _ _),
    nonPRDS_prob_one_tenth_three_fifths m hjne,
    nonPRDS_prob_one_tenth_nine_tenths m hjne]
  norm_num

private lemma nonPRDS_prob_gt_inter (m : ℕ) (j₁ j₂ : Fin m) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B ∧ 1 / 10 < nonPRDSPVal m ω j₁} =
      (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B} -
        (nonPRDSMeasure m).real
          {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ nonPRDSPVal m ω j₂ ∈ B} := by
  have hmB : MeasurableSet {ω | nonPRDSPVal m ω j₂ ∈ B} :=
    hB.preimage (measurable_nonPRDSPVal_coord m j₂)
  have hm1 : MeasurableSet
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ nonPRDSPVal m ω j₂ ∈ B} :=
    (measurableSet_le (measurable_nonPRDSPVal_coord m j₁) measurable_const).inter hmB
  have hsub : {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ nonPRDSPVal m ω j₂ ∈ B} ⊆
      {ω | nonPRDSPVal m ω j₂ ∈ B} := fun _ h ↦ h.2
  have hdiff : {ω | nonPRDSPVal m ω j₂ ∈ B ∧ 1 / 10 < nonPRDSPVal m ω j₁} =
      {ω | nonPRDSPVal m ω j₂ ∈ B} \
        {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ nonPRDSPVal m ω j₂ ∈ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_sdiff]
    exact ⟨fun ⟨h2, h1⟩ ↦ ⟨h2, fun ⟨hle, _⟩ ↦ (h1.trans_le hle).false⟩,
      fun ⟨h2, hn⟩ ↦ ⟨h2, lt_of_not_ge fun hle ↦ hn ⟨hle, h2⟩⟩⟩
  rw [hdiff, measureReal_sdiff hsub hm1 (measure_ne_top _ _)]

/-- Event-level tail PRDS failure for `{j₂}` in the `n = 2` counterexample whenever `j₁ ≠ j₂`. -/
theorem nonPRDS_not_isTailPRDS_singleton (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂) :
    ¬ IsTailPRDS (nonPRDSMeasure m) (nonPRDSPVal m) ({j₂} : Set (Fin m)) := by
  intro hPRDS
  let L : Set (Fin m → ℝ) := {v | v j₁ ≤ 1 / 10}
  have hL_meas : MeasurableSet L := measurableSet_le (measurable_pi_apply j₁) measurable_const
  have hL_low : IsLowerSet L := fun _ _ hle ha ↦ (hle j₁).trans ha
  have hlow := hPRDS.lowerSet_upperTail (measurable_nonPRDSPVal m)
    (measurable_nonPRDSPVal_coord m) (Set.mem_singleton j₂) hL_meas hL_low
    (by norm_num : (3 / 5 : ℝ) ≤ 9 / 10)
  have hnum2 : (nonPRDSMeasure m).real
      ({ω | nonPRDSPVal m ω ∈ L} ∩ {ω | 9 / 10 ≤ nonPRDSPVal m ω j₂}) = 547 / 72000 := by
    rw [show ({ω | nonPRDSPVal m ω ∈ L} ∩ {ω | (9 / 10 : ℝ) ≤ nonPRDSPVal m ω j₂}) =
        {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 9 / 10 ≤ nonPRDSPVal m ω j₂} from by
      ext ω; simp [L]]
    exact nonPRDS_prob_one_tenth_nine_tenths m hjne
  have hnum1 : (nonPRDSMeasure m).real
      ({ω | nonPRDSPVal m ω ∈ L} ∩ {ω | 3 / 5 ≤ nonPRDSPVal m ω j₂}) = 533 / 18000 := by
    rw [show ({ω | nonPRDSPVal m ω ∈ L} ∩ {ω | (3 / 5 : ℝ) ≤ nonPRDSPVal m ω j₂}) =
        {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂} from by
      ext ω; simp [L]]
    exact nonPRDS_prob_one_tenth_three_fifths m hjne
  rw [hnum2, hnum1, nonPRDS_prob_ge m j₂ ⟨by norm_num, by norm_num⟩,
    nonPRDS_prob_ge m j₂ ⟨by norm_num, by norm_num⟩] at hlow
  norm_num at hlow

/-- Full-subset event-level tail PRDS failure for any `I` containing `j₂` with `j₁ ≠ j₂`. -/
theorem nonPRDS_not_isTailPRDS (m : ℕ) {I : Set (Fin m)} {j₁ j₂ : Fin m}
    (hj₂ : j₂ ∈ I) (hjne : j₁ ≠ j₂) :
    ¬ IsTailPRDS (nonPRDSMeasure m) (nonPRDSPVal m) I := by
  intro hPRDS
  exact nonPRDS_not_isTailPRDS_singleton m hjne
    (fun i hi D hD hUp t₁ t₂ ht ↦ hPRDS i (by rw [Set.mem_singleton_iff.mp hi]; exact hj₂)
      D hD hUp ht)

/-- Kernel-level PRDS failure: no regular conditional distribution kernel `κ` of `nonPRDSPVal m`
given `nonPRDSPVal m · j₂` satisfies `IsPRDSKernel κ I S` whenever `j₂ ∈ I`, `j₁ ≠ j₂`, and
`nonPRDSPVal m ω j₂ ∈ S j₂` almost surely. -/
theorem nonPRDS_not_prdsKernel (m : ℕ) {I : Set (Fin m)} {j₁ j₂ : Fin m}
    (hj₂ : j₂ ∈ I) (hjne : j₁ ≠ j₂) (κ : Fin m → ℝ → Measure (Fin m → ℝ))
    (S : Fin m → Set ℝ)
    (hae : ∀ᵐ ω ∂nonPRDSMeasure m, nonPRDSPVal m ω j₂ ∈ S j₂)
    (hfin : ∀ x ∈ S j₂, IsFiniteMeasure (κ j₂ x))
    (hdisint : ∀ D : Set (Fin m → ℝ), MeasurableSet D → ∀ B : Set ℝ, MeasurableSet B →
      (∫⁻ ω in {ω | nonPRDSPVal m ω j₂ ∈ B},
        κ j₂ (nonPRDSPVal m ω j₂) D ∂nonPRDSMeasure m) =
      nonPRDSMeasure m {ω | nonPRDSPVal m ω j₂ ∈ B ∧ nonPRDSPVal m ω ∈ D}) :
    ¬ IsPRDSKernel κ I S := by
  intro hPRDS
  let D : Set (Fin m → ℝ) := {v | 1 / 10 < v j₁}
  have hD_meas : MeasurableSet D := measurableSet_lt measurable_const (measurable_pi_apply j₁)
  have hD_up : IsUpperSet D := fun _ _ hle ha ↦ lt_of_lt_of_le ha (hle j₁)
  have hmono : MonotoneOn (fun x ↦ (κ j₂ x).real D) (S j₂) :=
    hPRDS j₂ hj₂ D hD_meas hD_up
  let B₁ : Set ℝ := Set.Ico (3 / 5 : ℝ) (9 / 10)
  let B₂ : Set ℝ := Set.Ici (9 / 10 : ℝ)
  have hB₁_meas : MeasurableSet B₁ := measurableSet_Ico
  have hB₂_meas : MeasurableSet B₂ := measurableSet_Ici
  have hμB₁ : (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B₁} = 3 / 10 :=
    nonPRDS_prob_Ico m j₂
  have hμB₂ : (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B₂} = 1 / 10 := by
    rw [show {ω | nonPRDSPVal m ω j₂ ∈ B₂} = {ω | (9 / 10 : ℝ) ≤ nonPRDSPVal m ω j₂} from rfl,
      nonPRDS_prob_ge m j₂ ⟨by norm_num, by norm_num⟩]
    norm_num
  have hDB₁ : (nonPRDSMeasure m).real
      {ω | nonPRDSPVal m ω j₂ ∈ B₁ ∧ nonPRDSPVal m ω ∈ D} = 20015 / 72000 := by
    have heq : {ω | nonPRDSPVal m ω j₂ ∈ B₁ ∧ nonPRDSPVal m ω ∈ D} =
        {ω | nonPRDSPVal m ω j₂ ∈ B₁ ∧ 1 / 10 < nonPRDSPVal m ω j₁} := rfl
    rw [heq, nonPRDS_prob_gt_inter m j₁ j₂ hB₁_meas, hμB₁, nonPRDS_prob_le_Ico m hjne]
    norm_num
  have hDB₂ : (nonPRDSMeasure m).real
      {ω | nonPRDSPVal m ω j₂ ∈ B₂ ∧ nonPRDSPVal m ω ∈ D} = 6653 / 72000 := by
    have heq : {ω | nonPRDSPVal m ω j₂ ∈ B₂ ∧ nonPRDSPVal m ω ∈ D} =
        {ω | nonPRDSPVal m ω j₂ ∈ B₂ ∧ 1 / 10 < nonPRDSPVal m ω j₁} := rfl
    rw [heq, nonPRDS_prob_gt_inter m j₁ j₂ hB₂_meas, hμB₂]
    have h910 : (nonPRDSMeasure m).real
        {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ nonPRDSPVal m ω j₂ ∈ B₂} = 547 / 72000 := by
      rw [show {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ nonPRDSPVal m ω j₂ ∈ B₂} =
          {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ (9 / 10 : ℝ) ≤ nonPRDSPVal m ω j₂} from rfl]
      exact nonPRDS_prob_one_tenth_nine_tenths m hjne
    rw [h910]
    norm_num
  have hneS₁ : (S j₂ ∩ B₁).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hnull : (nonPRDSMeasure m) {ω | nonPRDSPVal m ω j₂ ∈ B₁} = 0 := by
      refine measure_mono_null (s := {ω | nonPRDSPVal m ω j₂ ∈ B₁})
        (t := {ω | nonPRDSPVal m ω j₂ ∉ S j₂}) ?_ (ae_iff.mp hae)
      intro ω hB₁ hS
      exact Set.notMem_empty (nonPRDSPVal m ω j₂) (hem ▸ ⟨hS, hB₁⟩)
    have hzero : (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B₁} = 0 := by
      simp [Measure.real, hnull]
    linarith
  have hneS₂ : (S j₂ ∩ B₂).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hnull : (nonPRDSMeasure m) {ω | nonPRDSPVal m ω j₂ ∈ B₂} = 0 := by
      refine measure_mono_null (s := {ω | nonPRDSPVal m ω j₂ ∈ B₂})
        (t := {ω | nonPRDSPVal m ω j₂ ∉ S j₂}) ?_ (ae_iff.mp hae)
      intro ω hB₂ hS
      exact Set.notMem_empty (nonPRDSPVal m ω j₂) (hem ▸ ⟨hS, hB₂⟩)
    have hzero : (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B₂} = 0 := by
      simp [Measure.real, hnull]
    linarith
  obtain ⟨x₁₀, hx₁₀S, hx₁₀B⟩ := hneS₁
  obtain ⟨x₂₀, hx₂₀S, hx₂₀B⟩ := hneS₂
  let T₁ : Set ℝ := {r | ∃ x₁ ∈ S j₂ ∩ B₁, r = (κ j₂ x₁).real D}
  have hT₁_ne : T₁.Nonempty := ⟨(κ j₂ x₁₀).real D, x₁₀, ⟨hx₁₀S, hx₁₀B⟩, rfl⟩
  have hT₁_bdd : BddAbove T₁ := by
    refine ⟨(κ j₂ x₂₀).real D, ?_⟩
    rintro r ⟨x₁, ⟨hx₁S, hx₁B⟩, rfl⟩
    exact hmono hx₁S hx₂₀S (hx₁B.2.le.trans hx₂₀B)
  let c : ℝ := sSup T₁
  have hc_nonneg : 0 ≤ c :=
    measureReal_nonneg.trans (le_csSup hT₁_bdd ⟨x₁₀, ⟨hx₁₀S, hx₁₀B⟩, rfl⟩)
  have h_upper_int :
      nonPRDSMeasure m {ω | nonPRDSPVal m ω j₂ ∈ B₁ ∧ nonPRDSPVal m ω ∈ D} ≤
        ENNReal.ofReal c * nonPRDSMeasure m {ω | nonPRDSPVal m ω j₂ ∈ B₁} := by
    rw [← hdisint D hD_meas B₁ hB₁_meas]
    have hB₁_pre : MeasurableSet {ω | nonPRDSPVal m ω j₂ ∈ B₁} :=
      hB₁_meas.preimage (measurable_nonPRDSPVal_coord m j₂)
    have hae_B₁ : ∀ᵐ ω ∂((nonPRDSMeasure m).restrict {ω | nonPRDSPVal m ω j₂ ∈ B₁}),
        κ j₂ (nonPRDSPVal m ω j₂) D ≤ ENNReal.ofReal c := by
      filter_upwards [ae_restrict_mem hB₁_pre, ae_restrict_of_ae hae] with ω hB hS
      have hle : (κ j₂ (nonPRDSPVal m ω j₂)).real D ≤ c :=
        le_csSup hT₁_bdd ⟨nonPRDSPVal m ω j₂, ⟨hS, hB⟩, rfl⟩
      rw [← ENNReal.ofReal_toReal (ne_of_lt (@measure_lt_top _ _ _ (hfin _ hS) D))]
      exact ENNReal.ofReal_le_ofReal hle
    calc (∫⁻ ω in {ω | nonPRDSPVal m ω j₂ ∈ B₁},
            κ j₂ (nonPRDSPVal m ω j₂) D ∂nonPRDSMeasure m)
        ≤ ∫⁻ _ in {ω | nonPRDSPVal m ω j₂ ∈ B₁}, ENNReal.ofReal c ∂nonPRDSMeasure m :=
          lintegral_mono_ae hae_B₁
      _ = ENNReal.ofReal c * nonPRDSMeasure m {ω | nonPRDSPVal m ω j₂ ∈ B₁} := by
          rw [setLIntegral_const]
  have h_lower_int :
      ENNReal.ofReal c * nonPRDSMeasure m {ω | nonPRDSPVal m ω j₂ ∈ B₂} ≤
        nonPRDSMeasure m {ω | nonPRDSPVal m ω j₂ ∈ B₂ ∧ nonPRDSPVal m ω ∈ D} := by
    rw [← hdisint D hD_meas B₂ hB₂_meas]
    have hB₂_pre : MeasurableSet {ω | nonPRDSPVal m ω j₂ ∈ B₂} :=
      hB₂_meas.preimage (measurable_nonPRDSPVal_coord m j₂)
    have hae_B₂ : ∀ᵐ ω ∂((nonPRDSMeasure m).restrict {ω | nonPRDSPVal m ω j₂ ∈ B₂}),
        ENNReal.ofReal c ≤ κ j₂ (nonPRDSPVal m ω j₂) D := by
      filter_upwards [ae_restrict_mem hB₂_pre, ae_restrict_of_ae hae] with ω hB hS
      have hle : c ≤ (κ j₂ (nonPRDSPVal m ω j₂)).real D := by
        refine csSup_le hT₁_ne ?_
        rintro r ⟨x₁, ⟨hx₁S, hx₁B⟩, rfl⟩
        exact hmono hx₁S hS (hx₁B.2.le.trans hB)
      rw [← ENNReal.ofReal_toReal (ne_of_lt (@measure_lt_top _ _ _ (hfin _ hS) D))]
      exact ENNReal.ofReal_le_ofReal hle
    calc ENNReal.ofReal c * nonPRDSMeasure m {ω | nonPRDSPVal m ω j₂ ∈ B₂}
        = ∫⁻ _ in {ω | nonPRDSPVal m ω j₂ ∈ B₂}, ENNReal.ofReal c ∂nonPRDSMeasure m := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in {ω | nonPRDSPVal m ω j₂ ∈ B₂},
            κ j₂ (nonPRDSPVal m ω j₂) D ∂nonPRDSMeasure m :=
          lintegral_mono_ae hae_B₂
  have h_upper_real :
      (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B₁ ∧ nonPRDSPVal m ω ∈ D} ≤
        c * (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B₁} := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h_upper_int
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg] using h1
  have h_lower_real :
      c * (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B₂} ≤
        (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j₂ ∈ B₂ ∧ nonPRDSPVal m ω ∈ D} := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) h_lower_int
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg] using h1
  rw [hDB₁, hμB₁] at h_upper_real
  rw [hDB₂, hμB₂] at h_lower_real
  linarith

/-- Regular conditional distribution (`ProbabilityTheory.condDistrib`) of `nonPRDSPVal m` fails
kernel-level PRDS (`IsPRDSKernel`) on any `I` containing `j₂` when `j₁ ≠ j₂` and
`nonPRDSPVal m ω j₂ ∈ S j₂` almost surely. -/
theorem nonPRDS_condDistrib_not_prdsKernel (m : ℕ) {I : Set (Fin m)} {j₁ j₂ : Fin m}
    (hj₂ : j₂ ∈ I) (hjne : j₁ ≠ j₂) (S : Fin m → Set ℝ)
    (hae : ∀ᵐ ω ∂nonPRDSMeasure m, nonPRDSPVal m ω j₂ ∈ S j₂) :
    ¬ IsPRDSKernel
      (fun i ↦ ProbabilityTheory.condDistrib (nonPRDSPVal m)
        (fun ω ↦ nonPRDSPVal m ω i) (nonPRDSMeasure m))
      I S := by
  refine nonPRDS_not_prdsKernel m hj₂ hjne _ S hae (fun _ _ ↦ inferInstance) ?_
  intro D hD B hB
  simpa only [Set.preimage, Set.mem_ofPred_eq, Set.inter_def] using
    ProbabilityTheory.setLIntegral_preimage_condDistrib
      (measurable_nonPRDSPVal_coord m j₂) (measurable_nonPRDSPVal m).aemeasurable hD hB

/-- Proposition 2.4 (`\label{prop:counter_PRDS}`, `sec2_pval.tex:96-103`): there exist a
calibration sample size `n > 0`, distinct covariate-shifted distributions `P ≠ Q` satisfying
`IsCovariateShift P Q w`, and a monotone score `V` such that for every `m ≥ 2`, the weighted
conformal p-values fail both event-level tail PRDS (`IsTailPRDS`) and regular conditional kernel
PRDS (`IsPRDSKernel` on `ProbabilityTheory.condDistrib`). -/
theorem prop_counter_PRDS :
    ∃ (n : ℕ) (P Q : Measure (ℝ × ℝ)) (w : ℝ → ℝ) (V : ℝ → ℝ → ℝ),
      0 < n ∧ P ≠ Q ∧ IsCovariateShift P Q w ∧ IsMonotoneScore V ∧
        ∀ m : ℕ, 2 ≤ m → ∀ [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
          let p : ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) → Fin m → ℝ :=
            fun ω j ↦ randWeightedConformalPVal w V ω.1 (ω.2.1 j).1 0 (ω.2.2 j)
          (¬ IsTailPRDS
              ((Measure.pi fun _ ↦ P).prod
                ((Measure.pi fun _ ↦ Q).prod
                  (Measure.pi fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)))
              p Set.univ) ∧
            ¬ IsPRDSKernel
              (fun i ↦ ProbabilityTheory.condDistrib p (fun ω ↦ p ω i)
                ((Measure.pi fun _ ↦ P).prod
                  ((Measure.pi fun _ ↦ Q).prod
                    (Measure.pi fun _ ↦ TauCeti.Probability.uniformMeasure 0 1))))
              Set.univ (fun _ ↦ Set.univ) := by
  have hP_ne_Q : nonPRDSP ≠ nonPRDSQ := by
    intro h_eq
    have h_meas : (nonPRDSP.map Prod.fst) (Set.Ioc (1 / 2 : ℝ) 1) =
        (nonPRDSQ.map Prod.fst) (Set.Ioc (1 / 2 : ℝ) 1) := by rw [h_eq]
    rw [nonPRDSP_def, Measure.map_fst_prod, measure_univ, one_smul, map_fst_nonPRDSQ] at h_meas
    have h_lhs : (nonPRDSBaseX (Set.Ioc (1 / 2 : ℝ) 1)).toReal = 1 / 2 := by
      rw [nonPRDSBaseX_eq_volume_restrict]
      have hinter : Set.Ioc (1 / 2 : ℝ) 1 ∩ Set.Ioc (1 / 2 : ℝ) (3 / 2) =
          Set.Ioc (1 / 2 : ℝ) 1 := Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (by norm_num))
      rw [Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have h_rhs : (nonPRDSBaseXQ (Set.Ioc (1 / 2 : ℝ) 1)).toReal = 3 / 8 := by
      rw [nonPRDSBaseXQ_def, withDensity_apply _ measurableSet_Ioc]
      have h_eq_id : (∫⁻ x in Set.Ioc (1 / 2 : ℝ) 1,
          ENNReal.ofReal (nonPRDSWeight x) ∂nonPRDSBaseX) =
          ∫⁻ x in Set.Ioc (1 / 2 : ℝ) 1, ENNReal.ofReal x ∂nonPRDSBaseX := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        have hx' : x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨hx.1.le, hx.2.trans (by norm_num)⟩
        rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hx' h]
      rw [h_eq_id, nonPRDSBaseX_eq_volume_restrict, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (by norm_num))]
      have h_int : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioc (1 / 2 : ℝ) 1) volume :=
        (continuousOn_id.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have h_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioc (1 / 2 : ℝ) 1)), 0 ≤ x :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by linarith [hx.1]
      rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn,
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      have h_val : ∫ x in (1 / 2 : ℝ)..1, x = 3 / 8 := by
        rw [integral_id]; norm_num
      rw [h_val, ENNReal.toReal_ofReal (by norm_num)]
    have h_real := congrArg ENNReal.toReal h_meas
    rw [h_lhs, h_rhs] at h_real
    norm_num at h_real
  refine ⟨2, nonPRDSP, nonPRDSQ, nonPRDSWeight, nonPRDSScore, by norm_num, hP_ne_Q,
    nonPRDS_isCovariateShift, nonPRDS_isMonotoneScore, fun m hm _ _ ↦ ?_⟩
  let j₁ : Fin m := ⟨0, by omega⟩
  let j₂ : Fin m := ⟨1, by omega⟩
  have hjne : j₁ ≠ j₂ := by simp [j₁, j₂]
  refine ⟨nonPRDS_not_isTailPRDS m (Set.mem_univ j₂) hjne, ?_⟩
  exact nonPRDS_condDistrib_not_prdsKernel m (Set.mem_univ j₂) hjne (fun _ ↦ Set.univ)
    (ae_of_all _ fun _ ↦ Set.mem_univ _)

end PRDSFailure

end Papers.arxiv_2307_09291
