module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.PropagationOfChaos

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Probability.Independence.Basic

/-!
# Canonical Wiener-Space Non-Vacuity Witness for Theorem 2

This module constructs a non-degenerate canonical Wiener-space witness
(`exists_propagation_of_chaos_wiener_witness`) on the product of the canonical glued Wiener space
`Ω_Z = ℕ → C(unitInterval, ℝ)` and the Rademacher particle space `Ω_V = Fin 2 → Bool`, showing
that all hypotheses of `theorem_propagation_of_chaos` hold jointly with positive stopping time
`compactBallStopTime 1 2 X Xbar = 1 > 0`.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### Intended-Domain Non-Vacuity Witness on Canonical Wiener Space -/

section WienerWitness

private def prodFiltration {Ω_Z Ω_V : Type*} [mZ : MeasurableSpace Ω_Z] [mV : MeasurableSpace Ω_V]
    (ℱ_Z : Filtration ℝ≥0 mZ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω_Z × Ω_V)) where
  seq t := (ℱ_Z t).comap Prod.fst ⊔ mV.comap Prod.snd
  mono' _ _ hst := sup_le_sup_right (MeasurableSpace.comap_mono (ℱ_Z.mono hst)) _
  le' t := sup_le (MeasurableSpace.comap_mono (ℱ_Z.le t) |>.trans le_sup_left) le_sup_right

private lemma isFilteredPreBrownianReal_prod_fst {Ω_Z Ω_V : Type*}
    [mZ : MeasurableSpace Ω_Z] [mV : MeasurableSpace Ω_V]
    {P_Z : Measure Ω_Z} {P_V : Measure Ω_V}
    [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_V]
    {ℱ_Z : Filtration ℝ≥0 mZ} {W_Z : ℝ≥0 → Ω_Z → ℝ}
    (hW_Z : IsFilteredPreBrownianReal ℱ_Z W_Z P_Z) :
    IsFilteredPreBrownianReal (prodFiltration (Ω_V := Ω_V) ℱ_Z)
      (fun t ω ↦ W_Z t ω.1) (P_Z.prod P_V) := by
  have hadp : Adapted (prodFiltration (Ω_V := Ω_V) ℱ_Z) (fun t ω ↦ W_Z t ω.1) := fun t ↦
    ((hW_Z.adapted t).comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl
  have h0 : ∀ᵐ ω ∂(P_Z.prod P_V), W_Z 0 ω.1 = 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := P_Z) (ν := P_V)).ae hW_Z.eval_zero_ae_eq_zero
  have hlaw : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      HasLaw (fun ω : Ω_Z × Ω_V ↦ W_Z t ω.1 - W_Z s ω.1)
        (gaussianReal 0 (t - s)) (P_Z.prod P_V) := fun s t hst ↦ by
    have h1 := hW_Z.toIsPreBrownianReal.hasLaw_sub_of_le hst
    have hm_sub : Measurable (W_Z t - W_Z s) :=
      ((hW_Z.adapted t).mono (ℱ_Z.le t) le_rfl).sub ((hW_Z.adapted s).mono (ℱ_Z.le s) le_rfl)
    refine ⟨(hm_sub.comp measurable_fst).aemeasurable, ?_⟩
    rw [show (fun ω : Ω_Z × Ω_V ↦ W_Z t ω.1 - W_Z s ω.1) = (W_Z t - W_Z s) ∘ Prod.fst from rfl,
      ← Measure.map_map hm_sub measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    exact h1.map_eq
  have hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω : Ω_Z × Ω_V ↦ W_Z t ω.1 - W_Z s ω.1) inferInstance)
        (prodFiltration (Ω_V := Ω_V) ℱ_Z s) (P_Z.prod P_V) := by
    intro s t hst
    have h1 : Indep (MeasurableSpace.comap (W_Z t - W_Z s) inferInstance) (ℱ_Z s) P_Z :=
      hW_Z.indep_sub hst
    have hm_sub : Measurable (fun ω : Ω_Z × Ω_V ↦ W_Z t ω.1 - W_Z s ω.1) :=
      (((hW_Z.adapted t).mono (ℱ_Z.le t) le_rfl).sub
        ((hW_Z.adapted s).mono (ℱ_Z.le s) le_rfl)).comp measurable_fst
    let m₁ : MeasurableSpace (Ω_Z × Ω_V) :=
      MeasurableSpace.comap (fun ω : Ω_Z × Ω_V ↦ W_Z t ω.1 - W_Z s ω.1) inferInstance
    let C₁ : Set (Set (Ω_Z × Ω_V)) := {A | MeasurableSet[m₁] A}
    let C₂ : Set (Set (Ω_Z × Ω_V)) :=
      Set.image2 (· ×ˢ ·) {B | MeasurableSet[ℱ_Z s] B} {C | MeasurableSet[mV] C}
    have hpi₁ : IsPiSystem C₁ := fun _ hA _ hB _ ↦ @MeasurableSet.inter _ m₁ _ _ hA hB
    have hpi₂ : IsPiSystem C₂ := by
      rintro _ ⟨B₁, hB₁, D₁, hD₁, rfl⟩ _ ⟨B₂, hB₂, D₂, hD₂, rfl⟩ _
      exact ⟨B₁ ∩ B₂, @MeasurableSet.inter _ (ℱ_Z s) _ _ hB₁ hB₂,
        D₁ ∩ D₂, hD₁.inter hD₂, Set.prod_inter_prod.symm⟩
    have hgen₁ : m₁ = MeasurableSpace.generateFrom C₁ :=
      (@MeasurableSpace.generateFrom_measurableSet (Ω_Z × Ω_V) m₁).symm
    have hgen₂ : prodFiltration (Ω_V := Ω_V) ℱ_Z s = MeasurableSpace.generateFrom C₂ := by
      change @Prod.instMeasurableSpace Ω_Z Ω_V (ℱ_Z s) mV = _
      exact (@generateFrom_prod Ω_Z Ω_V (ℱ_Z s) mV).symm
    refine IndepSets.indep hm_sub.comap_le ((prodFiltration (Ω_V := Ω_V) ℱ_Z).le s)
      hpi₁ hpi₂ hgen₁ hgen₂ (IndepSets_iff _ _ _ |>.mpr ?_)
    rintro _ _ ⟨U, hU, rfl⟩ ⟨B, hB, C, hC, rfl⟩
    have hpre : (fun ω : Ω_Z × Ω_V ↦ W_Z t ω.1 - W_Z s ω.1) ⁻¹' U =
        ((W_Z t - W_Z s) ⁻¹' U) ×ˢ Set.univ := by ext ⟨z, v⟩; simp
    rw [hpre, Set.prod_inter_prod, Set.univ_inter, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one,
      (Indep_iff _ _ _).mp h1 ((W_Z t - W_Z s) ⁻¹' U) B ⟨U, hU, rfl⟩ hB]
    ring
  exact hadp.isFilteredPreBrownianReal h0 hlaw hindep

private lemma empGainInf_eq_zero_of_h_zero {ε : ℝ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh0 : ∀ m : Fin N, h (X m) = 0) (i : Fin N) :
    empGainInf ε X h i = 0 := by
  have hch : centeredHVec ε X h = 0 := by
    ext m; simp [centeredHVec_apply, empMeanPi_apply, hh0]
  rw [empGainInf_apply, empGainOfR_apply]
  simp [gainWeight_apply, rInf_apply, phiInf_apply, hch, hh0]

private lemma itoIntegralVec_zero_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    itoIntegralVec (m := d) hW 0 ≡ᵐ[P] 0 := by
  refine (ae_all_iff.mpr fun j : Fin d ↦ hW.itoIntegral_zero_indist hWc).mono fun ω hω t ↦ ?_
  ext j
  rw [itoIntegralVec_apply_coord]
  exact hω j t

/-- **Non-degenerate canonical Wiener witness for Theorem 2**: on the product of the canonical
glued Wiener space `Ω_Z = ℕ → C(unitInterval, ℝ)` and the Rademacher particle space
`Ω_V = Fin 2 → Bool` with `N = 2`, `d = 1`, `ε = 1`, `R = 2`, `c₀ = 1`, `T = 1`, non-constant
bounded Lipschitz observation `h x = max 0 (min 1 (‖x‖ - 3))`, nonzero fixed-point potential
`φ = h`, and i.i.d. Rademacher initial particles supported on `{-e₀, e₀} ⊆ B(0, 2)`, all hypotheses
of `theorem_propagation_of_chaos` hold jointly with `compactBallStopTime 1 2 X Xbar = 1 > 0`. -/
theorem exists_propagation_of_chaos_wiener_witness :
    ∃ (Ω_Z Ω_V : Type) (mZ : MeasurableSpace Ω_Z) (mV : MeasurableSpace Ω_V)
      (P_Z : @Measure Ω_Z mZ) (P_V : @Measure Ω_V mV)
      (_ : @IsProbabilityMeasure Ω_Z mZ P_Z) (_ : @IsProbabilityMeasure Ω_V mV P_V)
      (ℱ : Filtration ℝ≥0 (@Prod.instMeasurableSpace Ω_Z Ω_V mZ mV))
      (W : ℝ≥0 → Ω_Z × Ω_V → ℝ) (hW : IsFilteredPreBrownianReal ℱ W (P_Z.prod P_V))
      (h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (μ : ℝ≥0 → Ω_Z → Measure (EuclideanSpace ℝ (Fin 1)))
      (_ : ∀ s ω_Z, IsProbabilityMeasure (μ s ω_Z))
      (φ : ℝ≥0 → Ω_Z → EuclideanSpace ℝ (Fin 1) → ℝ)
      (X₀ X Xbar : Fin 2 → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin 1)),
      Nontrivial (Ω_Z × Ω_V) ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      (∃ x y, h x ≠ h y) ∧
      (∃ ω₀ : Ω_Z, ∃ x, φ 0 ω₀ x ≠ 0) ∧
      (∀ ω, compactBallStopTime 1 2 X Xbar ω = (1 : WithTop ℝ≥0)) ∧
      SolvesExactFiniteNFPF hW 1 0 h 0 0 (fun i ↦ X₀ i 0) X ∧
      SolvesCoupledMeanFieldFPF hW 1 0 h μ φ 0 0 (fun i ↦ X₀ i 0) Xbar ∧
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ ω_Z,
        (1 : ℝ) ≤ (μ s ω_Z (Metric.closedBall 0 2)).toReal) ∧
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ ω_Z,
        iIndepFun (fun m ω_V ↦ Xbar m s (ω_Z, ω_V)) P_V) ∧
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ ω_Z m,
        P_V.map (fun ω_V ↦ Xbar m s (ω_Z, ω_V)) = μ s ω_Z) ∧
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ ω_Z,
        Measurable (φ s ω_Z) ∧ (∀ x, |φ s ω_Z x| ≤ 1) ∧
          IsMeanFieldFixedPointMeas 1 (μ s ω_Z) h (φ s ω_Z)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, Measurable (fun ω_Z ↦ ∫ y, h y ∂(μ s ω_Z))) ∧
      (∫ ω, sSup ((fun s : ℝ≥0 ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2,
          ‖stoppedProcess (fun r ω' ↦ Xbar i r ω' - X i r ω')
            (compactBallStopTime 1 2 X Xbar) s ω‖ ^ 2) '' Set.Icc 0 1)
        ∂(P_Z.prod P_V) ≤ pocBoundConst 1 2 1 1 0 1 1 1 / 2) := by
  let Ω_Z := ℕ → C(unitInterval, ℝ)
  let Ω_V := Fin 2 → Bool
  let hm (t : ℝ≥0) := (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ_Z := Filtration.natural gluedWienerProcess hm
  have hW_Z : IsFilteredPreBrownianReal ℱ_Z gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  let ℱ := prodFiltration (Ω_V := Ω_V) ℱ_Z
  let μBool : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμBool_prob : IsProbabilityMeasure μBool := by
    refine ⟨?_⟩
    simp only [μBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let P_V : Measure Ω_V := Measure.pi (fun _ : Fin 2 ↦ μBool)
  have hPV_prob : IsProbabilityMeasure P_V := inferInstance
  let W : ℝ≥0 → Ω_Z × Ω_V → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
  have hW : IsFilteredPreBrownianReal ℱ W (stdWienerInfinitePi.prod P_V) :=
    isFilteredPreBrownianReal_prod_fst hW_Z
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max 0 (min 1 (‖x‖ - 3))
  have hh_lip : ∀ x y, |h x - h y| ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [one_mul]; dsimp only [h]
    have h1 : |max (0 : ℝ) (min 1 (‖x‖ - 3)) - max 0 (min 1 (‖y‖ - 3))| ≤
        |min 1 (‖x‖ - 3) - min 1 (‖y‖ - 3)| := by
      rw [max_comm 0 _, max_comm 0 _]; exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
    have h2 : |min (1 : ℝ) (‖x‖ - 3) - min 1 (‖y‖ - 3)| ≤ |(‖x‖ - 3) - (‖y‖ - 3)| := by
      have hmin : ∀ a b : ℝ, min 1 a - min 1 b ≤ |a - b| := fun a b ↦ by
        rcases le_total 1 b with hb | hb
        · rw [min_eq_left hb]; linarith [min_le_left (1 : ℝ) a, abs_nonneg (a - b)]
        · rw [min_eq_right hb]; linarith [min_le_right (1 : ℝ) a, le_abs_self (a - b)]
      exact abs_le.mpr ⟨by linarith [hmin (‖y‖ - 3) (‖x‖ - 3), abs_sub_comm (‖x‖ - 3) (‖y‖ - 3)],
        hmin (‖x‖ - 3) (‖y‖ - 3)⟩
    have h3 : |(‖x‖ - 3) - (‖y‖ - 3)| = |‖x‖ - ‖y‖| := by ring_nf
    exact h1.trans (h2.trans (h3 ▸ abs_norm_sub_norm_le x y))
  have hh_bdd : ∀ x, |h x| ≤ 1 := fun x ↦ by
    dsimp only [h]; rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hh_meas : Measurable h :=
    (continuous_const.max (continuous_const.min (continuous_norm.sub continuous_const))).measurable
  have hh_e₀ : h e₀ = 0 := by dsimp only [h]; rw [he₀_norm]; norm_num
  have hh_neg_e₀ : h (-e₀) = 0 := by dsimp only [h]; rw [norm_neg, he₀_norm]; norm_num
  have hh_nonconst : ∃ x y, h x ≠ h y := ⟨0, (4 : ℝ) • e₀, by
    dsimp only [h]
    rw [norm_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), he₀_norm]
    norm_num⟩
  let val : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ if b then e₀ else -e₀
  have hval_norm : ∀ b, ‖val b‖ = 1 := fun b ↦ by cases b <;> simp [val, he₀_norm]
  have hval_h : ∀ b, h (val b) = 0 := fun b ↦ by cases b <;> simp [val, hh_e₀, hh_neg_e₀]
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hμ₀_eq_map : μBool.map val = μ₀ := by
    have hvm : Measurable val := measurable_of_finite val
    rw [show μBool = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
        from rfl, Measure.map_add _ _ hvm, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hvm, Measure.map_dirac' hvm]
    · rfl
    · exact hvm.aemeasurable
    · exact hvm.aemeasurable
  let μ : ℝ≥0 → Ω_Z → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ _ ↦ μ₀
  let φ : ℝ≥0 → Ω_Z → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ h
  let X₀ : Fin 2 → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin 1) := fun i _ ω ↦ val (ω.2 i)
  have hX₀_sa : ∀ i, StronglyAdapted ℱ (X₀ i) := fun i t ↦ by
    have hm_snd : Measurable[ℱ t] (Prod.snd : Ω_Z × Ω_V → Ω_V) :=
      (comap_measurable (f := (Prod.snd : Ω_Z × Ω_V → Ω_V))).mono le_sup_right le_rfl
    exact ((measurable_of_finite val).comp ((measurable_pi_apply i).comp hm_snd)).stronglyMeasurable
  have hμ₀_int_zero : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : EuclideanSpace ℝ (Fin 1) → E), f e₀ = 0 → f (-e₀) = 0 → ∫ y, f y ∂μ₀ = 0 := by
    intro E _ _ _ f hf1 hf2
    have hsm1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    have hsm2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    dsimp only [μ₀]
    rw [integral_add_measure hsm1 hsm2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, hf1, hf2, smul_zero, add_zero]
  have hfp : IsMeanFieldFixedPointMeas 1 μ₀ h h := by
    rw [isMeanFieldFixedPointMeas_iff]; intro x
    have h1 : diffMapOpMeas 1 μ₀ h x = 0 := by
      rw [diffMapOpMeas_apply]
      exact hμ₀_int_zero (fun y ↦ transDensityMeas 1 μ₀ x y * h y)
        (by rw [hh_e₀, mul_zero]) (by rw [hh_neg_e₀, mul_zero])
    have h2 : ∫ y, h y * piEpsMeas 1 μ₀ y ∂μ₀ = 0 :=
      hμ₀_int_zero (fun y ↦ h y * piEpsMeas 1 μ₀ y)
        (by rw [hh_e₀, zero_mul]) (by rw [hh_neg_e₀, zero_mul])
    rw [h1, h2]; ring
  have hmfGain_zero : ∀ x, meanFieldGainMeas 1 μ₀ h h x = 0 := fun x ↦ by
    rw [meanFieldGainMeas_apply]
    have h1 : ∫ y, (meanFieldR 1 h h y * transDensityMeas 1 μ₀ x y) • y ∂μ₀ = 0 :=
      hμ₀_int_zero _ (by rw [meanFieldR_apply, hh_e₀]; simp)
        (by rw [meanFieldR_apply, hh_neg_e₀]; simp)
    have h2 : ∫ y, meanFieldR 1 h h y * transDensityMeas 1 μ₀ x y ∂μ₀ = 0 :=
      hμ₀_int_zero _ (by rw [meanFieldR_apply, hh_e₀]; ring)
        (by rw [meanFieldR_apply, hh_neg_e₀]; ring)
    rw [h1, h2, zero_smul, sub_self, smul_zero]
  have hKemp_zero : ∀ i t ω, empGainInf 1 (fun m ↦ X₀ m t ω) h i = 0 := fun i t ω ↦
    empGainInf_eq_zero_of_h_zero (fun m ↦ hval_h (ω.2 m)) i
  have hWc : ∀ᵐ ω ∂(stdWienerInfinitePi.prod P_V), Continuous (fun t ↦ W t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω.1
  have hIto0 := itoIntegralVec_zero_indist (d := 1) hW hWc
  have hSolX : SolvesExactFiniteNFPF hW 1 0 h 0 0 (fun i ↦ X₀ i 0) X₀ := by
    rw [solvesExactFiniteNFPF_iff]
    refine ⟨hX₀_sa, fun _ _ ↦ continuous_const, fun i ↦ ?_, fun i ↦ .of_forall fun ω t ↦ ?_,
      fun i ↦ hIto0.mono fun ω hω t ↦ ?_⟩
    · rw [show (fun t ω ↦ empGainInf 1 (fun m ↦ X₀ m t ω) h i) = 0 from
        funext fun t ↦ funext fun ω ↦ hKemp_zero i t ω]
      exact BrownianIntegrableVec.zero
    · simp only [Pi.zero_apply, hKemp_zero, smul_zero, add_zero]; exact intervalIntegrable_const
    · have h0 : itoIntegralVec hW (fun s ω' ↦ empGainInf 1 (fun m ↦ X₀ m s ω') h i) t ω = 0 := by
        rw [show (fun s ω' ↦ empGainInf 1 (fun m ↦ X₀ m s ω') h i) = 0 from
          funext fun s ↦ funext fun ω' ↦ hKemp_zero i s ω']
        exact hω t
      rw [h0]
      simp only [Pi.zero_apply, hKemp_zero, smul_zero, add_zero, intervalIntegral.integral_zero]
      rfl
  have hSolXb : SolvesCoupledMeanFieldFPF hW 1 0 h μ φ 0 0 (fun i ↦ X₀ i 0) X₀ := by
    rw [solvesCoupledMeanFieldFPF_iff]
    refine ⟨hX₀_sa, fun _ _ ↦ continuous_const, fun i ↦ ?_, fun i ↦ .of_forall fun ω t ↦ ?_,
      fun i ↦ hIto0.mono fun ω hω t ↦ ?_⟩
    · rw [show (fun t ω ↦ meanFieldGainMeas 1 (μ t ω.1) h (φ t ω.1) (X₀ i t ω)) = 0 from
        funext fun t ↦ funext fun ω ↦ hmfGain_zero (X₀ i t ω)]
      exact BrownianIntegrableVec.zero
    · dsimp only [μ, φ]; simp only [Pi.zero_apply, hmfGain_zero, smul_zero, add_zero]
      exact intervalIntegrable_const
    · have h0 : itoIntegralVec hW
          (fun s ω' ↦ meanFieldGainMeas 1 (μ s ω'.1) h (φ s ω'.1) (X₀ i s ω')) t ω = 0 := by
        rw [show (fun s ω' ↦ meanFieldGainMeas 1 (μ s ω'.1) h (φ s ω'.1) (X₀ i s ω')) = 0 from
          funext fun s ↦ funext fun ω' ↦ hmfGain_zero (X₀ i s ω')]
        exact hω t
      rw [h0]; dsimp only [μ, φ]
      simp only [Pi.zero_apply, hmfGain_zero, smul_zero, add_zero, intervalIntegral.integral_zero]
      rfl
  have hstop_eq : ∀ ω, compactBallStopTime 1 2 X₀ X₀ ω = (1 : WithTop ℝ≥0) := fun ω ↦ by
    rw [compactBallStopTime_apply, ballExitTime_apply]
    have hempty : {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = t ∧
        ∃ i : Fin 2, (2 : ℝ) ≤ ‖X₀ i s ω‖ ∨ (2 : ℝ) ≤ ‖X₀ i s ω‖} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro s - i (h1 | h1) <;>
        exact absurd (h1.trans_eq (hval_norm (ω.2 i))) (by norm_num)
    rw [hempty, sInf_empty, min_top_right]; rfl
  have hc₀_hyp : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ ω_Z : Ω_Z,
      (1 : ℝ) ≤ (μ s ω_Z (Metric.closedBall 0 2)).toReal := fun _ _ _ ↦ by
    have he1 : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right, he₀_norm]
    have he2 : -e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right, he₀_norm]
    have hmeas_one : μ₀ (Metric.closedBall 0 2) = 1 := by
      simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply_of_mem he1, Measure.dirac_apply_of_mem he2, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1
    simp [μ, hmeas_one]
  have hindep_hyp : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ ω_Z : Ω_Z,
      iIndepFun (fun m ω_V ↦ X₀ m s (ω_Z, ω_V)) P_V := fun _ _ _ ↦
    iIndepFun_pi (fun _ ↦ (measurable_of_finite val).aemeasurable)
  have hlaw_hyp : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ (ω_Z : Ω_Z) (m : Fin 2),
      P_V.map (fun ω_V ↦ X₀ m s (ω_Z, ω_V)) = μ s ω_Z := fun _ _ _ m ↦ by
    have hproj : P_V.map (fun ω_V : Ω_V ↦ ω_V m) = μBool :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μBool) m).map_eq
    change P_V.map (val ∘ fun ω_V : Ω_V ↦ ω_V m) = μ₀
    rw [← Measure.map_map (measurable_of_finite val) (measurable_pi_apply m), hproj, hμ₀_eq_map]
  have hφ_hyp : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ∀ ω_Z : Ω_Z,
      Measurable (φ s ω_Z) ∧ (∀ x, |φ s ω_Z x| ≤ 1) ∧
        IsMeanFieldFixedPointMeas 1 (μ s ω_Z) h (φ s ω_Z) :=
    fun _ _ _ ↦ ⟨hh_meas, hh_bdd, hfp⟩
  have hmean_hyp : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
      Measurable (fun ω_Z : Ω_Z ↦ ∫ y, h y ∂(μ s ω_Z)) :=
    fun _ _ ↦ by change Measurable (fun _ : Ω_Z ↦ ∫ y, h y ∂μ₀); exact measurable_const
  have hnt : Nontrivial (Ω_Z × Ω_V) :=
    ⟨(0, fun _ ↦ false), (0, fun _ ↦ true), fun h ↦ by
      have := congrArg (fun p : Ω_Z × Ω_V ↦ p.2 0) h; simp at this⟩
  have hφ_nz : ∃ ω₀ : Ω_Z, ∃ x, φ 0 ω₀ x ≠ 0 := ⟨0, (4 : ℝ) • e₀, by
    dsimp only [φ, h]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), he₀_norm]; norm_num⟩
  have hbound := theorem_propagation_of_chaos (N := 2) (d := 1) (T := 1) hW hWc
    zero_lt_one (by norm_num : (0 : ℝ) ≤ 2) zero_lt_one le_rfl zero_le_one zero_le_one zero_le_one
    (fun _ _ ↦ by simp) hh_lip hh_bdd hSolX hSolXb hc₀_hyp hindep_hyp hlaw_hyp hφ_hyp hmean_hyp
  exact ⟨Ω_Z, Ω_V, inferInstance, inferInstance, stdWienerInfinitePi, P_V, inferInstance,
    hPV_prob, ℱ, W, hW, h, μ, fun _ _ ↦ hμ₀_prob, φ, X₀, X₀, X₀, hnt,
    fun ω ↦ continuous_gluedWienerProcess ω.1, hh_nonconst, hφ_nz, hstop_eq, hSolX, hSolXb,
    hc₀_hyp, hindep_hyp, hlaw_hyp, hφ_hyp, hmean_hyp, by simpa using hbound⟩

end WienerWitness

end
end
end Papers.arxiv_2109_02761
