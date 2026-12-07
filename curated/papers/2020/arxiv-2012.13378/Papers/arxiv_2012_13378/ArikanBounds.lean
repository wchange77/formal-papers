module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2012_13378.SingleStepPolarization

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arıkan Bhattacharyya Relations for Single-Step Channel Polarization

Formalization of Arıkan's single-step Bhattacharyya identity $Z(W^1) = Z(W)^2$ and bounds
$Z(W)\sqrt{2 - Z(W)^2} \le Z(W^0) \le 2 Z(W) - Z(W)^2$ over arbitrary measurable output alphabets
`[MeasurableSpace Y]` from Section II-A (`\eqref{eq:minusB}`, `\eqref{eq:plusB}`) of Hashemi,
Mondelli, Fazeli, Vardy, Cioffi, and Goldsmith, *Parallelism versus Latency in Simplified
Successive-Cancellation Decoding of Polar Codes* (`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.bhattacharyyaParam_polarChannelPlus`: $Z(W^1) = Z(W)^2$.
- `Papers.arxiv_2012_13378.bhattacharyyaParam_polarChannelMinus_le`:
  $Z(W^0) \le 2 Z(W) - Z(W)^2$.
- `Papers.arxiv_2012_13378.le_bhattacharyyaParam_polarChannelMinus`:
  $Z(W)\sqrt{2 - Z(W)^2} \le Z(W^0)$.

## Source correspondence

In `main.tex`:
- `\eqref{eq:minusB}` and `\eqref{eq:plusB}`: `le_bhattacharyyaParam_polarChannelMinus`,
  `bhattacharyyaParam_polarChannelMinus_le`, `bhattacharyyaParam_polarChannelPlus`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13378

open scoped BigOperators ENNReal NNReal
open Finset Set InformationTheory MeasureTheory ProbabilityTheory

section ArikanBounds

variable {Y : Type*} [MeasurableSpace Y]

private lemma prod_withDensity_rnDeriv (W : Kernel Bool Y) [IsMarkovKernel W] (a b : Bool) :
    let σ := W false + W true
    (σ.prod σ).withDensity (fun z : Y × Y ↦ (W a).rnDeriv σ z.1 * (W b).rnDeriv σ z.2) =
      (W a).prod (W b) := by
  intro σ
  set fₐ := (W a).rnDeriv σ
  set f_b := (W b).rnDeriv σ
  have ha_ac : W a ≪ σ := by
    cases a
    · exact (base_rnDeriv_ae W).1.1
    · exact (base_rnDeriv_ae W).1.2
  have hb_ac : W b ≪ σ := by
    cases b
    · exact (base_rnDeriv_ae W).1.1
    · exact (base_rnDeriv_ae W).1.2
  have hfₐ : Measurable fₐ := Measure.measurable_rnDeriv _ _
  have hf_b : Measurable f_b := Measure.measurable_rnDeriv _ _
  have hm : Measurable fun z : Y × Y ↦ fₐ z.1 * f_b z.2 :=
    (hfₐ.comp measurable_fst).mul (hf_b.comp measurable_snd)
  refine Measure.ext fun S hS ↦ ?_
  rw [withDensity_apply' _ S, ← lintegral_indicator hS,
    MeasureTheory.lintegral_prod _ (hm.indicator hS).aemeasurable]
  have hinner : ∀ y₁ : Y,
      (∫⁻ y₂, S.indicator (fun z : Y × Y ↦ fₐ z.1 * f_b z.2) (y₁, y₂) ∂σ) =
        fₐ y₁ * W b (Prod.mk y₁ ⁻¹' S) := fun y₁ ↦ by
    have hpre : MeasurableSet (Prod.mk y₁ ⁻¹' S) := hS.preimage measurable_prodMk_left
    have hfun : (fun y₂ : Y ↦ S.indicator (fun z : Y × Y ↦ fₐ z.1 * f_b z.2) (y₁, y₂)) =
        fun y₂ ↦ fₐ y₁ * (Prod.mk y₁ ⁻¹' S).indicator f_b y₂ := by
      ext y₂; by_cases h : (y₁, y₂) ∈ S <;> simp [Set.indicator, h]
    simp_rw [hfun]
    rw [lintegral_const_mul _ (hf_b.indicator hpre), lintegral_indicator hpre,
      ← withDensity_apply' f_b (Prod.mk y₁ ⁻¹' S),
      Measure.withDensity_rnDeriv_eq (W b) σ hb_ac]
  simp_rw [hinner]
  have hmeas_w : Measurable fun y₁ : Y ↦ W b (Prod.mk y₁ ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  rw [Measure.prod_apply hS, ← Measure.withDensity_rnDeriv_eq (W a) σ ha_ac,
    lintegral_withDensity_eq_lintegral_mul σ hfₐ hmeas_w]
  rfl

private lemma ae_prod_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z : α × α ∂(μ.prod μ), P z.1 ∧ P z.2 := by
  set N : Set α := {x | ¬ P x}
  have hN : μ N = 0 := ae_iff.mp hP
  have hnull : (μ.prod μ) (N ×ˢ Set.univ ∪ Set.univ ×ˢ N) = 0 := by
    refine le_antisymm ?_ bot_le
    calc (μ.prod μ) (N ×ˢ Set.univ ∪ Set.univ ×ˢ N)
        ≤ (μ.prod μ) (N ×ˢ Set.univ) + (μ.prod μ) (Set.univ ×ˢ N) := measure_union_le _ _
      _ = μ N * μ Set.univ + μ Set.univ * μ N := by rw [Measure.prod_prod, Measure.prod_prod]
      _ = 0 := by rw [hN, zero_mul, mul_zero, add_zero]
  rw [ae_iff]
  refine measure_mono_null (fun ⟨x₁, x₂⟩ hx ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, not_and] at hx
  by_cases h1 : P x₁
  · right; exact ⟨Set.mem_univ _, hx h1⟩
  · left; exact ⟨h1, Set.mem_univ _⟩

private lemma ae_bool_prod_of_ae {α : Type*} [MeasurableSpace α] (μ₀ : Measure Bool)
    {μ : Measure α} [IsFiniteMeasure μ]
    {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p : Bool × (α × α) ∂(μ₀.prod (μ.prod μ)), P p.2.1 ∧ P p.2.2 := by
  set N : Set α := {x | ¬ P x}
  have hN : μ N = 0 := ae_iff.mp hP
  have hprod_null : (μ.prod μ) (N ×ˢ Set.univ ∪ Set.univ ×ˢ N) = 0 := by
    refine le_antisymm ?_ bot_le
    calc (μ.prod μ) (N ×ˢ Set.univ ∪ Set.univ ×ˢ N)
        ≤ (μ.prod μ) (N ×ˢ Set.univ) + (μ.prod μ) (Set.univ ×ˢ N) := measure_union_le _ _
      _ = μ N * μ Set.univ + μ Set.univ * μ N := by rw [Measure.prod_prod, Measure.prod_prod]
      _ = 0 := by rw [hN, zero_mul, mul_zero, add_zero]
  have hfull_null : (μ₀.prod (μ.prod μ)) (Set.univ ×ˢ (N ×ˢ Set.univ ∪ Set.univ ×ˢ N)) = 0 := by
    rw [Measure.prod_prod, hprod_null, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun ⟨b, x₁, x₂⟩ hx ↦ ?_) hfull_null
  refine ⟨Set.mem_univ b, ?_⟩
  simp only [Set.mem_ofPred_eq, not_and] at hx
  by_cases h1 : P x₁
  · right; exact ⟨Set.mem_univ _, hx h1⟩
  · left; exact ⟨h1, Set.mem_univ _⟩

end ArikanBounds

private def plusOutEquiv (Y : Type*) [MeasurableSpace Y] : (Bool × (Y × Y)) ≃ᵐ (Y × Y × Bool) where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun z := (z.2.2, (z.1, z.2.1))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst)
  measurable_invFun := measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst)

section ArikanBounds

variable {Y : Type*} [MeasurableSpace Y]

private def tagOut (Y : Type*) (b : Bool) : Y × Y → Y × Y × Bool := fun z ↦ (z.1, z.2, b)

private lemma measurable_tagOut (b : Bool) : Measurable (tagOut Y b) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

private def polarChannelPlusAux (W : Kernel Bool Y) : Kernel Bool (Bool × (Y × Y)) where
  toFun x₂ :=
    (2⁻¹ : ℝ≥0∞) • (Measure.dirac false).prod ((W (xor false x₂)).prod (W x₂)) +
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac true).prod ((W (xor true x₂)).prod (W x₂))
  measurable' := Measurable.of_discrete

private instance instIsMarkovKernelPolarChannelPlusAux (W : Kernel Bool Y) [IsMarkovKernel W] :
    IsMarkovKernel (polarChannelPlusAux W) where
  isProbabilityMeasure x₂ := ⟨by
    dsimp [polarChannelPlusAux]
    have hprod : ∀ b : Bool,
        ((Measure.dirac b).prod ((W (xor b x₂)).prod (W x₂))) Set.univ = 1 := fun b ↦ by
      rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
      simp only [measure_univ, mul_one]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hprod false, hprod true,
      mul_one, ENNReal.inv_two_add_inv_two]⟩

private lemma polarChannelPlusAux_map_eq (W : Kernel Bool Y) [IsMarkovKernel W] (x₂ : Bool) :
    (polarChannelPlusAux W x₂).map (plusOutEquiv Y) = polarChannelPlus W x₂ := by
  refine Measure.ext fun S hS ↦ ?_
  have htag0 : (fun z : Y × Y ↦ (z.1, z.2, false)) = tagOut Y false := rfl
  have htag1 : (fun z : Y × Y ↦ (z.1, z.2, true)) = tagOut Y true := rfl
  rw [Measure.map_apply (plusOutEquiv Y).measurable hS, polarChannelPlus_apply, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, htag0, htag1,
    Measure.map_apply (measurable_tagOut false) hS,
    Measure.map_apply (measurable_tagOut true) hS]
  dsimp [polarChannelPlusAux]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.prod_apply (hS.preimage (plusOutEquiv Y).measurable),
    Measure.prod_apply (hS.preimage (plusOutEquiv Y).measurable),
    lintegral_dirac, lintegral_dirac]
  have hpre : ∀ b : Bool,
      Prod.mk b ⁻¹' (⇑(plusOutEquiv Y) ⁻¹' S) = tagOut Y b ⁻¹' S := fun b ↦ by
    ext ⟨y₁, y₂⟩; rfl
  rw [hpre false, hpre true]

private lemma polarChannelPlusAux_withDensity (W : Kernel Bool Y) [IsMarkovKernel W] (x₂ : Bool) :
    let σ := W false + W true
    let ξ₁ := (Measure.dirac false + Measure.dirac true).prod (σ.prod σ)
    let f₀ := (W false).rnDeriv σ
    let f₁ := (W true).rnDeriv σ
    let f : Bool → Y → ℝ≥0∞ := fun b ↦ if b then f₁ else f₀
    polarChannelPlusAux W x₂ =
      ξ₁.withDensity fun p ↦ (2⁻¹ : ℝ≥0∞) * f (xor p.1 x₂) p.2.1 * f x₂ p.2.2 := by
  intro σ ξ₁ f₀ f₁ f
  set g : Bool × (Y × Y) → ℝ≥0∞ := fun p ↦ (2⁻¹ : ℝ≥0∞) * f (xor p.1 x₂) p.2.1 * f x₂ p.2.2
  have hf_meas : ∀ b : Bool, Measurable (f b) := fun b ↦ by
    cases b <;> exact Measure.measurable_rnDeriv _ _
  have hg : Measurable g := by
    have hite : (fun p : Bool × (Y × Y) ↦ f (xor p.1 x₂) p.2.1) =
        fun p ↦ if p.1 = true then f (xor true x₂) p.2.1 else f (xor false x₂) p.2.1 := by
      ext ⟨b, y₁, y₂⟩; cases b <;> simp
    have hm1 : Measurable (fun p : Bool × (Y × Y) ↦ f (xor p.1 x₂) p.2.1) := by
      rw [hite]
      exact Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
        ((hf_meas _).comp measurable_snd.fst) ((hf_meas _).comp measurable_snd.fst)
    exact (measurable_const.mul hm1).mul ((hf_meas x₂).comp measurable_snd.snd)
  refine Measure.ext fun S hS ↦ ?_
  rw [withDensity_apply' g S, ← lintegral_indicator hS]
  have hind : S.indicator g =
      fun p ↦ (2⁻¹ : ℝ≥0∞) * ((Prod.mk p.1 ⁻¹' S).indicator
        (fun z ↦ f (xor p.1 x₂) z.1 * f x₂ z.2) p.2) := by
    ext ⟨x₁, y₁, y₂⟩
    by_cases hp : (x₁, y₁, y₂) ∈ S <;> simp [Set.indicator, g, hp, mul_assoc]
  have hmeas_ind : Measurable fun p : Bool × (Y × Y) ↦
      (2⁻¹ : ℝ≥0∞) * ((Prod.mk p.1 ⁻¹' S).indicator
        (fun z ↦ f (xor p.1 x₂) z.1 * f x₂ z.2) p.2) := by
    rw [← hind]; exact hg.indicator hS
  rw [hind, MeasureTheory.lintegral_prod _ hmeas_ind.aemeasurable, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac]
  dsimp [polarChannelPlusAux]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.prod_apply hS, Measure.prod_apply hS, lintegral_dirac, lintegral_dirac]
  have hslice : ∀ b : Bool,
      (∫⁻ z, (2⁻¹ : ℝ≥0∞) *
          (Prod.mk b ⁻¹' S).indicator (fun z ↦ f (xor b x₂) z.1 * f x₂ z.2) z ∂(σ.prod σ)) =
        (2⁻¹ : ℝ≥0∞) * ((W (xor b x₂)).prod (W x₂)) (Prod.mk b ⁻¹' S) := fun b ↦ by
    have hmb : MeasurableSet (Prod.mk b ⁻¹' S) := hS.preimage measurable_prodMk_left
    have hprod_eq := prod_withDensity_rnDeriv W (xor b x₂) x₂
    have hfn : (fun z : Y × Y ↦ f (xor b x₂) z.1 * f x₂ z.2) =
        fun z ↦ (W (xor b x₂)).rnDeriv σ z.1 * (W x₂).rnDeriv σ z.2 := by
      ext z; cases b <;> cases x₂ <;> rfl
    have hmeas_b : Measurable fun z : Y × Y ↦
        (Prod.mk b ⁻¹' S).indicator (fun z ↦ f (xor b x₂) z.1 * f x₂ z.2) z :=
      (((hf_meas _).comp measurable_fst).mul ((hf_meas _).comp measurable_snd)).indicator hmb
    rw [lintegral_const_mul _ hmeas_b,
      lintegral_indicator hmb, setLIntegral_congr_fun hmb (fun z _ ↦ congrFun hfn z),
      ← withDensity_apply' _ (Prod.mk b ⁻¹' S), hprod_eq]
  rw [hslice false, hslice true]

/-- **Bhattacharyya identity for the better synthetic channel $W^1$ (`\eqref{eq:plusB}`)**:
$Z(W^1) = Z(W)^2$. -/
theorem bhattacharyyaParam_polarChannelPlus (W : Kernel Bool Y) [IsMarkovKernel W] :
    bhattacharyyaParam (polarChannelPlus W) = bhattacharyyaParam W ^ 2 := by
  have heq : bhattacharyyaParam (polarChannelPlus W) =
      bhattacharyyaParam (polarChannelPlusAux W) :=
    (bhattacharyyaParam_eq_of_map_equiv (plusOutEquiv Y)
      (polarChannelPlusAux_map_eq W)).symm
  rw [heq, bhattacharyyaParam_def]
  set σ := W false + W true
  set μ₀ : Measure Bool := Measure.dirac false + Measure.dirac true
  set ξ₁ := μ₀.prod (σ.prod σ)
  set f₀ := (W false).rnDeriv σ
  set f₁ := (W true).rnDeriv σ
  let f : Bool → Y → ℝ≥0∞ := fun b ↦ if b then f₁ else f₀
  let g₀ : Bool × (Y × Y) → ℝ≥0∞ := fun p ↦ (2⁻¹ : ℝ≥0∞) * f (xor p.1 false) p.2.1 * f false p.2.2
  let g₁ : Bool × (Y × Y) → ℝ≥0∞ := fun p ↦ (2⁻¹ : ℝ≥0∞) * f (xor p.1 true) p.2.1 * f true p.2.2
  have hf_meas : ∀ b : Bool, Measurable (f b) := fun b ↦ by
    cases b <;> exact Measure.measurable_rnDeriv _ _
  have hmg : ∀ x₂ : Bool,
      Measurable fun p : Bool × (Y × Y) ↦ (2⁻¹ : ℝ≥0∞) * f (xor p.1 x₂) p.2.1 * f x₂ p.2.2 :=
    fun x₂ ↦ by
      have hite : (fun p : Bool × (Y × Y) ↦ f (xor p.1 x₂) p.2.1) =
          fun p ↦ if p.1 = true then f (xor true x₂) p.2.1 else f (xor false x₂) p.2.1 := by
        ext ⟨b, y₁, y₂⟩; cases b <;> simp
      have hm1 : Measurable (fun p : Bool × (Y × Y) ↦ f (xor p.1 x₂) p.2.1) := by
        rw [hite]
        exact Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
          ((hf_meas _).comp measurable_snd.fst) ((hf_meas _).comp measurable_snd.fst)
      exact (measurable_const.mul hm1).mul ((hf_meas x₂).comp measurable_snd.snd)
  rw [polarChannelPlusAux_withDensity W false, polarChannelPlusAux_withDensity W true]
  have : IsFiniteMeasure (ξ₁.withDensity g₀) := by
    rw [← polarChannelPlusAux_withDensity W false]; infer_instance
  have : IsFiniteMeasure (ξ₁.withDensity g₁) := by
    rw [← polarChannelPlusAux_withDensity W true]; infer_instance
  rw [hellingerAffinity_withDensity ξ₁ (hmg false) (hmg true)]
  set p₀ : Y → ℝ := fun y ↦ (f₀ y).toReal
  set p₁ : Y → ℝ := fun y ↦ (f₁ y).toReal
  set q : Y → ℝ := fun y ↦ Real.sqrt (p₀ y * p₁ y)
  have hZ_eq : bhattacharyyaParam W = ∫ y, q y ∂σ :=
    bhattacharyyaParam_eq_integral_of_ac W (base_rnDeriv_ae W).1.1 (base_rnDeriv_ae W).1.2
  have hae_fin : ∀ᵐ y ∂σ, f₀ y < ∞ ∧ f₁ y < ∞ := by
    filter_upwards [(base_rnDeriv_ae W).2.1] with y hy; exact ⟨hy.2.2.2.1, hy.2.2.2.2⟩
  have hae_ξ₁ : ∀ᵐ p : Bool × (Y × Y) ∂ξ₁,
      (f₀ p.2.1 < ∞ ∧ f₁ p.2.1 < ∞) ∧ (f₀ p.2.2 < ∞ ∧ f₁ p.2.2 < ∞) :=
    ae_bool_prod_of_ae μ₀ hae_fin
  have hcongr : (fun p : Bool × (Y × Y) ↦ Real.sqrt ((g₀ p).toReal * (g₁ p).toReal)) =ᵐ[ξ₁]
      fun p ↦ (1 / 2 : ℝ) * (q p.2.1 * q p.2.2) := by
    filter_upwards [hae_ξ₁] with ⟨x₁, y₁, y₂⟩ ⟨⟨hf01, hf11⟩, ⟨hf02, hf12⟩⟩
    have h2 : ((2⁻¹ : ℝ≥0∞)).toReal = 1 / 2 := by simp
    have hmul : (g₀ (x₁, y₁, y₂)).toReal * (g₁ (x₁, y₁, y₂)).toReal =
        (1 / 2 : ℝ) ^ 2 * ((p₀ y₁ * p₁ y₁) * (p₀ y₂ * p₁ y₂)) := by
      cases x₁ <;> dsimp [g₀, g₁, f, p₀, p₁] <;>
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, h2] <;>
        ring
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  have hmul_one : (fun p : Bool × (Y × Y) ↦ (1 / 2 : ℝ) * (q p.2.1 * q p.2.2)) =
      fun p ↦ (fun _ : Bool ↦ (1 : ℝ)) p.1 * ((1 / 2 : ℝ) * (q p.2.1 * q p.2.2)) := by
    ext; ring
  rw [integral_congr_ae hcongr, hmul_one,
    integral_prod_mul (fun _x : Bool ↦ (1 : ℝ)) (fun z : Y × Y ↦ (1 / 2 : ℝ) * (q z.1 * q z.2))]
  have hμ₀ : ∫ _x : Bool, (1 : ℝ) ∂μ₀ = 2 := by
    rw [integral_const]
    have huni : μ₀.real Set.univ = 2 := by
      dsimp [μ₀]
      rw [measureReal_def, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Measure.dirac_apply' _ MeasurableSet.univ]
      norm_num
    rw [huni, smul_eq_mul, mul_one]
  rw [hμ₀, integral_const_mul, integral_prod_mul q q, ← hZ_eq]
  ring

private lemma polarChannelMinus_withDensity (W : Kernel Bool Y) [IsMarkovKernel W] (x₁ : Bool) :
    let σ := W false + W true
    let f₀ := (W false).rnDeriv σ
    let f₁ := (W true).rnDeriv σ
    let f : Bool → Y → ℝ≥0∞ := fun b ↦ if b then f₁ else f₀
    polarChannelMinus W x₁ =
      (σ.prod σ).withDensity fun z : Y × Y ↦
        (2⁻¹ : ℝ≥0∞) * (f (xor x₁ false) z.1 * f₀ z.2 + f (xor x₁ true) z.1 * f₁ z.2) := by
  intro σ f₀ f₁ f
  have hf_meas : ∀ b : Bool, Measurable (f b) := fun b ↦ by
    cases b <;> exact Measure.measurable_rnDeriv _ _
  have hg_meas : Measurable fun z : Y × Y ↦
      (2⁻¹ : ℝ≥0∞) * (f (xor x₁ false) z.1 * f₀ z.2 + f (xor x₁ true) z.1 * f₁ z.2) :=
    measurable_const.mul
      (((hf_meas _).comp measurable_fst).mul ((hf_meas false).comp measurable_snd) |>.add
        (((hf_meas _).comp measurable_fst).mul ((hf_meas true).comp measurable_snd)))
  refine Measure.ext fun S hS ↦ ?_
  rw [polarChannelMinus_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply' _ S, ← lintegral_indicator hS]
  have hind : S.indicator (fun z : Y × Y ↦
        (2⁻¹ : ℝ≥0∞) * (f (xor x₁ false) z.1 * f₀ z.2 + f (xor x₁ true) z.1 * f₁ z.2)) =
      fun z ↦ (2⁻¹ : ℝ≥0∞) * (S.indicator (fun z ↦ f (xor x₁ false) z.1 * f₀ z.2) z) +
        (2⁻¹ : ℝ≥0∞) * (S.indicator (fun z ↦ f (xor x₁ true) z.1 * f₁ z.2) z) := by
    ext z
    by_cases hz : z ∈ S <;> simp [Set.indicator, hz, mul_add]
  have hm0 : Measurable (fun z : Y × Y ↦ f (xor x₁ false) z.1 * f₀ z.2) :=
    ((hf_meas _).comp measurable_fst).mul ((hf_meas false).comp measurable_snd)
  have hm1 : Measurable (fun z : Y × Y ↦ f (xor x₁ true) z.1 * f₁ z.2) :=
    ((hf_meas _).comp measurable_fst).mul ((hf_meas true).comp measurable_snd)
  have hm0_ind : Measurable fun z : Y × Y ↦
      S.indicator (fun z ↦ f (xor x₁ false) z.1 * f₀ z.2) z := hm0.indicator hS
  have hm1_ind : Measurable fun z : Y × Y ↦
      S.indicator (fun z ↦ f (xor x₁ true) z.1 * f₁ z.2) z := hm1.indicator hS
  have hm_left : Measurable fun z : Y × Y ↦
      (2⁻¹ : ℝ≥0∞) * S.indicator (fun z ↦ f (xor x₁ false) z.1 * f₀ z.2) z :=
    measurable_const.mul hm0_ind
  rw [hind]
  dsimp only
  rw [lintegral_add_left hm_left, lintegral_const_mul _ hm0_ind, lintegral_const_mul _ hm1_ind]
  have hterm : ∀ b : Bool,
      (∫⁻ z, S.indicator (fun z : Y × Y ↦ f (xor x₁ b) z.1 * f b z.2) z ∂(σ.prod σ)) =
        ((W (xor x₁ b)).prod (W b)) S := fun b ↦ by
    have hprod_eq := prod_withDensity_rnDeriv W (xor x₁ b) b
    have hfn : (fun z : Y × Y ↦ f (xor x₁ b) z.1 * f b z.2) =
        fun z ↦ (W (xor x₁ b)).rnDeriv σ z.1 * (W b).rnDeriv σ z.2 := by
      ext z; cases b <;> cases xor x₁ false <;> cases xor x₁ true <;> rfl
    rw [lintegral_indicator hS, setLIntegral_congr_fun hS (fun z _ ↦ congrFun hfn z),
      ← withDensity_apply' _ S, hprod_eq]
  change _ = (2⁻¹ : ℝ≥0∞) *
      (∫⁻ z, S.indicator (fun z : Y × Y ↦ f (xor x₁ false) z.1 * f false z.2) z ∂(σ.prod σ)) +
    (2⁻¹ : ℝ≥0∞) *
      (∫⁻ z, S.indicator (fun z : Y × Y ↦ f (xor x₁ true) z.1 * f true z.2) z ∂(σ.prod σ))
  rw [hterm false, hterm true]

private noncomputable def polarMinusIntegrand (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2)

private lemma polarMinusIntegrand_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    polarMinusIntegrand x y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
  have h1 : 0 ≤ (1 - x ^ 2) * (1 - y ^ 2) :=
    mul_nonneg (sub_nonneg.mpr (by nlinarith [hx.1, hx.2]))
      (sub_nonneg.mpr (by nlinarith [hy.1, hy.2]))
  linarith

private lemma polarMinusIntegrand_le_add_sub_mul {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    polarMinusIntegrand x y ≤ x + y - x * y := by
  refine Real.sqrt_le_iff.mpr ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], ?_⟩
  have h1 : 0 ≤ 2 * x * y * (1 - x) * (1 - y) := by
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx.1) hy.1) hx1) hy1
  linarith [show (x + y - x * y) ^ 2 - (x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2) =
    2 * x * y * (1 - x) * (1 - y) by ring]

private lemma div_sqrt_le_sqrt_quad {a b z t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpos : 0 < a + b * z ^ 2) :
    (a + b * z * t) / Real.sqrt (a + b * z ^ 2) ≤ Real.sqrt (a + b * t ^ 2) := by
  by_cases hnum : a + b * z * t ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg hnum (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _)
  · push Not at hnum
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos), ← Real.sqrt_mul (by nlinarith [sq_nonneg t])]
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : 0 ≤ a * b * (z - t) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith [show (a + b * t ^ 2) * (a + b * z ^ 2) - (a + b * z * t) ^ 2 =
      a * b * (z - t) ^ 2 by ring]

private lemma bhattacharyyaParam_polarChannelMinus_eq (W : Kernel Bool Y) [IsMarkovKernel W] :
    let σ := W false + W true
    let μ := (2⁻¹ : ℝ≥0∞) • σ
    let u : Y → ℝ := fun y ↦ min 1 (max 0 (2 * Real.sqrt
      (((W false).rnDeriv σ y).toReal * ((W true).rnDeriv σ y).toReal)))
    IsProbabilityMeasure μ ∧ Measurable u ∧
      (∀ y : Y, u y ∈ Set.Icc (0 : ℝ) 1) ∧
      bhattacharyyaParam W = ∫ y, u y ∂μ ∧
      bhattacharyyaParam (polarChannelMinus W) =
        ∫ z : Y × Y, polarMinusIntegrand (u z.1) (u z.2) ∂(μ.prod μ) := by
  intro σ μ u
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp [μ, σ]
    rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  set f₀ := (W false).rnDeriv σ
  set f₁ := (W true).rnDeriv σ
  set p₀ : Y → ℝ := fun y ↦ (f₀ y).toReal
  set p₁ : Y → ℝ := fun y ↦ (f₁ y).toReal
  have hf₀m : Measurable f₀ := Measure.measurable_rnDeriv _ _
  have hf₁m : Measurable f₁ := Measure.measurable_rnDeriv _ _
  have hu_meas : Measurable u :=
    measurable_const.min (measurable_const.max
      (measurable_const.mul ((hf₀m.ennreal_toReal.mul hf₁m.ennreal_toReal).sqrt)))
  have hu_Icc : ∀ y : Y, u y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hu_ae : u =ᵐ[σ] fun y ↦ 2 * Real.sqrt (p₀ y * p₁ y) := by
    filter_upwards [(base_rnDeriv_ae W).2.2] with y hy
    have hnn : 0 ≤ 2 * Real.sqrt (p₀ y * p₁ y) := by positivity
    have hle1 : 2 * Real.sqrt (p₀ y * p₁ y) ≤ 1 := by
      have h4 : 4 * (p₀ y * p₁ y) ≤ 1 := by nlinarith [sq_nonneg (p₀ y - p₁ y), hy.2.2]
      calc 2 * Real.sqrt (p₀ y * p₁ y) = Real.sqrt (2 ^ 2 * (p₀ y * p₁ y)) := by
            rw [Real.sqrt_mul (by positivity) (p₀ y * p₁ y), Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    dsimp [u]; rw [max_eq_right hnn, min_eq_right hle1]
  have hZ_eq : bhattacharyyaParam W = ∫ y, u y ∂μ := by
    have h0 := bhattacharyyaParam_eq_integral_of_ac W (base_rnDeriv_ae W).1.1
      (base_rnDeriv_ae W).1.2
    rw [h0, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
      integral_congr_ae hu_ae]
    have hq_int : Integrable (fun y ↦ Real.sqrt (p₀ y * p₁ y)) σ := by
      refine Integrable.of_mem_Icc 0 1
        ((hf₀m.ennreal_toReal.mul hf₁m.ennreal_toReal).sqrt.aemeasurable) ?_
      filter_upwards [(base_rnDeriv_ae W).2.2] with y hy
      exact ⟨Real.sqrt_nonneg _,
        Real.sqrt_le_one.mpr (by nlinarith [hy.1.1, hy.1.2, hy.2.1.1, hy.2.1.2])⟩
    rw [integral_const_mul]; ring
  let h₀ : Y × Y → ℝ≥0∞ := fun z ↦ (2⁻¹ : ℝ≥0∞) * (f₀ z.1 * f₀ z.2 + f₁ z.1 * f₁ z.2)
  let h₁ : Y × Y → ℝ≥0∞ := fun z ↦ (2⁻¹ : ℝ≥0∞) * (f₁ z.1 * f₀ z.2 + f₀ z.1 * f₁ z.2)
  have hm0 : Measurable h₀ := measurable_const.mul
    (((hf₀m.comp measurable_fst).mul (hf₀m.comp measurable_snd)).add
      ((hf₁m.comp measurable_fst).mul (hf₁m.comp measurable_snd)))
  have hm1 : Measurable h₁ := measurable_const.mul
    (((hf₁m.comp measurable_fst).mul (hf₀m.comp measurable_snd)).add
      ((hf₀m.comp measurable_fst).mul (hf₁m.comp measurable_snd)))
  have hw0 : polarChannelMinus W false = (σ.prod σ).withDensity h₀ := by
    simpa [h₀, f₀, f₁] using polarChannelMinus_withDensity W false
  have hw1 : polarChannelMinus W true = (σ.prod σ).withDensity h₁ := by
    simpa [h₁, f₀, f₁] using polarChannelMinus_withDensity W true
  have : IsFiniteMeasure ((σ.prod σ).withDensity h₀) := by rw [← hw0]; infer_instance
  have : IsFiniteMeasure ((σ.prod σ).withDensity h₁) := by rw [← hw1]; infer_instance
  have hB : bhattacharyyaParam (polarChannelMinus W) =
      ∫ z : Y × Y, Real.sqrt ((h₀ z).toReal * (h₁ z).toReal) ∂(σ.prod σ) := by
    rw [bhattacharyyaParam_def, hw0, hw1, hellingerAffinity_withDensity (σ.prod σ) hm0 hm1]
  have hgood_ae : ∀ᵐ y ∂σ, f₀ y < ∞ ∧ f₁ y < ∞ ∧ p₀ y + p₁ y = 1 ∧
      u y = 2 * Real.sqrt (p₀ y * p₁ y) := by
    filter_upwards [(base_rnDeriv_ae W).2.1, (base_rnDeriv_ae W).2.2, hu_ae] with y h1 h2 h3
    exact ⟨h1.2.2.2.1, h1.2.2.2.2, h2.2.2, h3⟩
  have hae_prod : ∀ᵐ z : Y × Y ∂(σ.prod σ),
      (f₀ z.1 < ∞ ∧ f₁ z.1 < ∞ ∧ p₀ z.1 + p₁ z.1 = 1 ∧ u z.1 = 2 * Real.sqrt (p₀ z.1 * p₁ z.1)) ∧
      (f₀ z.2 < ∞ ∧ f₁ z.2 < ∞ ∧ p₀ z.2 + p₁ z.2 = 1 ∧ u z.2 = 2 * Real.sqrt (p₀ z.2 * p₁ z.2)) :=
    ae_prod_of_ae hgood_ae
  have hcongr_prod : (fun z : Y × Y ↦ Real.sqrt ((h₀ z).toReal * (h₁ z).toReal)) =ᵐ[σ.prod σ]
      fun z ↦ (1 / 4 : ℝ) * polarMinusIntegrand (u z.1) (u z.2) := by
    filter_upwards [hae_prod] with ⟨y₁, y₂⟩
      ⟨⟨hf01, hf11, hsum1, hu1⟩, ⟨hf02, hf12, hsum2, hu2⟩⟩
    have h2 : ((2⁻¹ : ℝ≥0∞)).toReal = 1 / 2 := by simp
    have hh0 : (h₀ (y₁, y₂)).toReal = (1 / 2 : ℝ) * (p₀ y₁ * p₀ y₂ + p₁ y₁ * p₁ y₂) := by
      dsimp [h₀, p₀, p₁]
      rw [ENNReal.toReal_mul, h2, ENNReal.toReal_add (ENNReal.mul_ne_top hf01.ne hf02.ne)
        (ENNReal.mul_ne_top hf11.ne hf12.ne), ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hh1 : (h₁ (y₁, y₂)).toReal = (1 / 2 : ℝ) * (p₁ y₁ * p₀ y₂ + p₀ y₁ * p₁ y₂) := by
      dsimp [h₁, p₀, p₁]
      rw [ENNReal.toReal_mul, h2, ENNReal.toReal_add (ENNReal.mul_ne_top hf11.ne hf02.ne)
        (ENNReal.mul_ne_top hf01.ne hf12.ne), ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hu1_sq : u y₁ ^ 2 = 4 * (p₀ y₁ * p₁ y₁) := by
      rw [hu1, mul_pow, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      dsimp [p₀, p₁]; ring
    have hu2_sq : u y₂ ^ 2 = 4 * (p₀ y₂ * p₁ y₂) := by
      rw [hu2, mul_pow, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      dsimp [p₀, p₁]; ring
    have hsq1 : p₀ y₁ ^ 2 + p₁ y₁ ^ 2 = 1 - 2 * (p₀ y₁ * p₁ y₁) := by
      linarith [sq_nonneg (p₀ y₁ + p₁ y₁), show (p₀ y₁ + p₁ y₁) ^ 2 = 1 by rw [hsum1]; norm_num]
    have hsq2 : p₀ y₂ ^ 2 + p₁ y₂ ^ 2 = 1 - 2 * (p₀ y₂ * p₁ y₂) := by
      linarith [sq_nonneg (p₀ y₂ + p₁ y₂), show (p₀ y₂ + p₁ y₂) ^ 2 = 1 by rw [hsum2]; norm_num]
    have hprod_id : (h₀ (y₁, y₂)).toReal * (h₁ (y₁, y₂)).toReal =
        (1 / 4 : ℝ) ^ 2 * (u y₁ ^ 2 + u y₂ ^ 2 - u y₁ ^ 2 * u y₂ ^ 2) := by
      rw [hh0, hh1, hu1_sq, hu2_sq]
      have hpoly : (p₀ y₁ * p₀ y₂ + p₁ y₁ * p₁ y₂) * (p₁ y₁ * p₀ y₂ + p₀ y₁ * p₁ y₂) =
          (p₀ y₁ * p₁ y₁) * (p₀ y₂ ^ 2 + p₁ y₂ ^ 2) +
            (p₀ y₂ * p₁ y₂) * (p₀ y₁ ^ 2 + p₁ y₁ ^ 2) := by
        ring
      rw [mul_mul_mul_comm, hpoly, hsq1, hsq2]
      ring
    rw [hprod_id, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rfl
  have hint_polar :
      Integrable (fun z : Y × Y ↦ polarMinusIntegrand (u z.1) (u z.2)) (σ.prod σ) := by
    refine Integrable.of_mem_Icc 0 1 ?_ ?_
    · exact (((hu_meas.comp measurable_fst).pow_const 2 |>.add
        ((hu_meas.comp measurable_snd).pow_const 2)).sub
        (((hu_meas.comp measurable_fst).pow_const 2).mul
          ((hu_meas.comp measurable_snd).pow_const 2))).sqrt.aemeasurable
    · exact ae_of_all _ fun z ↦ polarMinusIntegrand_mem_Icc (hu_Icc z.1) (hu_Icc z.2)
  have hint_polar_μ :
      Integrable (fun z : Y × Y ↦ polarMinusIntegrand (u z.1) (u z.2)) (μ.prod μ) := by
    refine Integrable.of_mem_Icc 0 1 ?_ ?_
    · exact (((hu_meas.comp measurable_fst).pow_const 2 |>.add
        ((hu_meas.comp measurable_snd).pow_const 2)).sub
        (((hu_meas.comp measurable_fst).pow_const 2).mul
          ((hu_meas.comp measurable_snd).pow_const 2))).sqrt.aemeasurable
    · exact ae_of_all _ fun z ↦ polarMinusIntegrand_mem_Icc (hu_Icc z.1) (hu_Icc z.2)
  have hB_eq : ∫ z : Y × Y, (1 / 4 : ℝ) * polarMinusIntegrand (u z.1) (u z.2) ∂(σ.prod σ) =
      ∫ z : Y × Y, polarMinusIntegrand (u z.1) (u z.2) ∂(μ.prod μ) := by
    rw [integral_const_mul, integral_prod _ hint_polar, integral_prod _ hint_polar_μ]
    have hinner : ∀ y₁ : Y,
        (1 / 2 : ℝ) * ∫ y₂, polarMinusIntegrand (u y₁) (u y₂) ∂σ =
          ∫ y₂, polarMinusIntegrand (u y₁) (u y₂) ∂μ := fun y₁ ↦ by
      dsimp [μ]; rw [integral_smul_measure, smul_eq_mul]; simp
    have houter : (1 / 2 : ℝ) * ∫ y₁, (∫ y₂, polarMinusIntegrand (u y₁) (u y₂) ∂μ) ∂σ =
        ∫ y₁, (∫ y₂, polarMinusIntegrand (u y₁) (u y₂) ∂μ) ∂μ := by
      dsimp [μ]; rw [integral_smul_measure, smul_eq_mul]; simp
    calc (1 / 4 : ℝ) * ∫ y₁, (∫ y₂, polarMinusIntegrand (u y₁) (u y₂) ∂σ) ∂σ
        = (1 / 2 : ℝ) *
            ∫ y₁, ((1 / 2 : ℝ) * ∫ y₂, polarMinusIntegrand (u y₁) (u y₂) ∂σ) ∂σ := by
            rw [← integral_const_mul, ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun y₁ ↦ by ring)
      _ = (1 / 2 : ℝ) * ∫ y₁, (∫ y₂, polarMinusIntegrand (u y₁) (u y₂) ∂μ) ∂σ := by
            congr 1; exact integral_congr_ae (ae_of_all _ hinner)
      _ = ∫ y₁, (∫ y₂, polarMinusIntegrand (u y₁) (u y₂) ∂μ) ∂μ := houter
  refine ⟨hμ_prob, hu_meas, hu_Icc, hZ_eq, ?_⟩
  rw [hB, integral_congr_ae hcongr_prod, hB_eq]

/-- **Arıkan Bhattacharyya upper bound for $W^0$ (`\eqref{eq:minusB}`)**:
$Z(W^0) \le 2 Z(W) - Z(W)^2$. -/
theorem bhattacharyyaParam_polarChannelMinus_le (W : Kernel Bool Y) [IsMarkovKernel W] :
    bhattacharyyaParam (polarChannelMinus W) ≤
      2 * bhattacharyyaParam W - bhattacharyyaParam W ^ 2 := by
  obtain ⟨hμ_prob, hu_meas, hu_Icc, hZ_eq, hB_eq⟩ := bhattacharyyaParam_polarChannelMinus_eq W
  set μ := (2⁻¹ : ℝ≥0∞) • (W false + W true)
  set u : Y → ℝ := fun y ↦ min 1 (max 0 (2 * Real.sqrt
    (((W false).rnDeriv (W false + W true) y).toReal *
      ((W true).rnDeriv (W false + W true) y).toReal)))
  have hu_int : Integrable u μ :=
    Integrable.of_mem_Icc 0 1 hu_meas.aemeasurable (ae_of_all _ hu_Icc)
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hint_lhs : Integrable (fun z : Y × Y ↦ polarMinusIntegrand (u z.1) (u z.2)) (μ.prod μ) :=
    Integrable.of_mem_Icc 0 1
      (((hu_meas.comp measurable_fst).pow_const 2 |>.add
        ((hu_meas.comp measurable_snd).pow_const 2)).sub
        (((hu_meas.comp measurable_fst).pow_const 2).mul
          ((hu_meas.comp measurable_snd).pow_const 2))).sqrt.aemeasurable
      (ae_of_all _ fun z ↦ polarMinusIntegrand_mem_Icc (hu_Icc z.1) (hu_Icc z.2))
  have hint_add : Integrable (fun z : Y × Y ↦ u z.1 + u z.2) (μ.prod μ) :=
    (hu_int.comp_fst μ).add (hu_int.comp_snd μ)
  have hint_rhs : Integrable (fun z : Y × Y ↦ u z.1 + u z.2 - u z.1 * u z.2) (μ.prod μ) :=
    hint_add.sub (hu_int.mul_prod hu_int)
  have hmono : ∫ z : Y × Y, polarMinusIntegrand (u z.1) (u z.2) ∂(μ.prod μ) ≤
      ∫ z : Y × Y, (u z.1 + u z.2 - u z.1 * u z.2) ∂(μ.prod μ) :=
    integral_mono_ae hint_lhs hint_rhs
      (ae_of_all _ fun z ↦ polarMinusIntegrand_le_add_sub_mul (hu_Icc z.1) (hu_Icc z.2))
  have hrhs_eq : ∫ z : Y × Y, (u z.1 + u z.2 - u z.1 * u z.2) ∂(μ.prod μ) =
      2 * bhattacharyyaParam W - bhattacharyyaParam W ^ 2 := by
    have hsub := integral_sub hint_add (hu_int.mul_prod hu_int)
    have hadd := integral_add (hu_int.comp_fst μ) (hu_int.comp_snd μ)
    have h1 : ∫ z : Y × Y, u z.1 ∂(μ.prod μ) = bhattacharyyaParam W := by
      calc ∫ z : Y × Y, u z.1 ∂(μ.prod μ)
          = ∫ z : Y × Y, u z.1 * (1 : ℝ) ∂(μ.prod μ) := by simp_rw [mul_one]
        _ = (∫ x, u x ∂μ) * ∫ _y : Y, (1 : ℝ) ∂μ := integral_prod_mul u (fun _ ↦ (1 : ℝ))
        _ = bhattacharyyaParam W := by
            rw [← hZ_eq, integral_const, hμ_univ, smul_eq_mul, mul_one, mul_one]
    have h2 : ∫ z : Y × Y, u z.2 ∂(μ.prod μ) = bhattacharyyaParam W := by
      calc ∫ z : Y × Y, u z.2 ∂(μ.prod μ)
          = ∫ z : Y × Y, (1 : ℝ) * u z.2 ∂(μ.prod μ) := by simp_rw [one_mul]
        _ = (∫ _x : Y, (1 : ℝ) ∂μ) * ∫ y, u y ∂μ := integral_prod_mul (fun _ ↦ (1 : ℝ)) u
        _ = bhattacharyyaParam W := by
            rw [← hZ_eq, integral_const, hμ_univ, smul_eq_mul, mul_one, one_mul]
    have hmul : ∫ z : Y × Y, u z.1 * u z.2 ∂(μ.prod μ) = bhattacharyyaParam W ^ 2 := by
      rw [integral_prod_mul u u, ← hZ_eq, sq]
    rw [hsub, hadd, h1, h2, hmul]; ring
  exact (hB_eq ▸ hmono).trans_eq hrhs_eq

/-- **Arıkan Bhattacharyya lower bound for $W^0$ (`\eqref{eq:minusB}`)**:
$Z(W)\sqrt{2 - Z(W)^2} \le Z(W^0)$. -/
theorem le_bhattacharyyaParam_polarChannelMinus (W : Kernel Bool Y) [IsMarkovKernel W] :
    bhattacharyyaParam W * Real.sqrt (2 - bhattacharyyaParam W ^ 2) ≤
      bhattacharyyaParam (polarChannelMinus W) := by
  set z := bhattacharyyaParam W
  have hz0 : 0 ≤ z := bhattacharyyaParam_nonneg W
  have hz1 : z ≤ 1 := bhattacharyyaParam_le_one W
  rcases eq_or_lt_of_le hz0 with hz_zero | hz_pos
  · rw [← hz_zero, zero_mul]; exact bhattacharyyaParam_nonneg _
  · obtain ⟨hμ_prob, hu_meas, hu_Icc, hZ_eq, hB_eq⟩ := bhattacharyyaParam_polarChannelMinus_eq W
    set μ := (2⁻¹ : ℝ≥0∞) • (W false + W true)
    set u : Y → ℝ := fun y ↦ min 1 (max 0 (2 * Real.sqrt
      (((W false).rnDeriv (W false + W true) y).toReal *
        ((W true).rnDeriv (W false + W true) y).toReal)))
    have hu_int : Integrable u μ :=
      Integrable.of_mem_Icc 0 1 hu_meas.aemeasurable (ae_of_all _ hu_Icc)
    have hμ_univ : μ.real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hint_lhs : Integrable (fun p : Y × Y ↦ polarMinusIntegrand (u p.1) (u p.2)) (μ.prod μ) :=
      Integrable.of_mem_Icc 0 1
        (((hu_meas.comp measurable_fst).pow_const 2 |>.add
          ((hu_meas.comp measurable_snd).pow_const 2)).sub
          (((hu_meas.comp measurable_fst).pow_const 2).mul
            ((hu_meas.comp measurable_snd).pow_const 2))).sqrt.aemeasurable
        (ae_of_all _ fun p ↦ polarMinusIntegrand_mem_Icc (hu_Icc p.1) (hu_Icc p.2))
    have hstep1 : ∀ y₂ : Y,
        polarMinusIntegrand z (u y₂) ≤ ∫ y₁, polarMinusIntegrand (u y₁) (u y₂) ∂μ := by
      intro y₂
      set a := u y₂ ^ 2
      set b := 1 - u y₂ ^ 2
      have hy₂ := hu_Icc y₂
      have ha0 : 0 ≤ a := sq_nonneg _
      have hb0 : 0 ≤ b := sub_nonneg.mpr (by nlinarith [hy₂.1, hy₂.2])
      have hpos : 0 < a + b * z ^ 2 := by
        have h1mz : 0 ≤ 1 - z ^ 2 := sub_nonneg.mpr (by nlinarith [hz0, hz1])
        have hid : a + b * z ^ 2 = z ^ 2 + u y₂ ^ 2 * (1 - z ^ 2) := by dsimp [a, b]; ring
        linarith [hid, sq_pos_of_pos hz_pos, mul_nonneg (sq_nonneg (u y₂)) h1mz]
      set D := Real.sqrt (a + b * z ^ 2)
      have hpt : ∀ y₁ : Y, (a + b * z * u y₁) / D ≤ polarMinusIntegrand (u y₁) (u y₂) := by
        intro y₁
        have hcs := div_sqrt_le_sqrt_quad ha0 hb0 hpos (t := u y₁)
        refine hcs.trans_eq ?_
        dsimp [polarMinusIntegrand, a, b]; congr 1; ring
      have hint_aff : Integrable (fun y₁ : Y ↦ (a + b * z * u y₁) / D) μ :=
        ((integrable_const a).add (hu_int.const_mul (b * z))).div_const D
      have hint_f : Integrable (fun y₁ : Y ↦ polarMinusIntegrand (u y₁) (u y₂)) μ :=
        Integrable.of_mem_Icc 0 1
          (((hu_meas.pow_const 2 |>.add measurable_const).sub
            ((hu_meas.pow_const 2).mul measurable_const)).sqrt.aemeasurable)
          (ae_of_all _ fun y₁ ↦ polarMinusIntegrand_mem_Icc (hu_Icc y₁) hy₂)
      have hmono := integral_mono_ae hint_aff hint_f (ae_of_all _ hpt)
      have haff_eq : ∫ y₁, (a + b * z * u y₁) / D ∂μ = polarMinusIntegrand z (u y₂) := by
        rw [integral_div, integral_add (integrable_const a) (hu_int.const_mul (b * z)),
          integral_const, hμ_univ, smul_eq_mul, one_mul, integral_const_mul, ← hZ_eq]
        change (a + b * z * z) / D = Real.sqrt (z ^ 2 + u y₂ ^ 2 - z ^ 2 * u y₂ ^ 2)
        have hnum : a + b * z * z = a + b * z ^ 2 := by ring
        have harg : z ^ 2 + u y₂ ^ 2 - z ^ 2 * u y₂ ^ 2 = a + b * z ^ 2 := by dsimp [a, b]; ring
        rw [hnum, harg]
        exact Real.div_sqrt
      exact haff_eq ▸ hmono
    have hstep2 : z * Real.sqrt (2 - z ^ 2) ≤ ∫ y₂, polarMinusIntegrand z (u y₂) ∂μ := by
      set a' := z ^ 2
      set b' := 1 - z ^ 2
      have ha'0 : 0 ≤ a' := sq_nonneg _
      have hb'0 : 0 ≤ b' := sub_nonneg.mpr (by nlinarith [hz0, hz1])
      have hpos' : 0 < a' + b' * z ^ 2 := by
        have hid : a' + b' * z ^ 2 = z ^ 2 + z ^ 2 * (1 - z ^ 2) := by dsimp [a', b']; ring
        linarith [hid, sq_pos_of_pos hz_pos, mul_nonneg (sq_nonneg z) hb'0]
      set D' := Real.sqrt (a' + b' * z ^ 2)
      have hpt' : ∀ y₂ : Y, (a' + b' * z * u y₂) / D' ≤ polarMinusIntegrand z (u y₂) := by
        intro y₂
        have hcs := div_sqrt_le_sqrt_quad ha'0 hb'0 hpos' (t := u y₂)
        refine hcs.trans_eq ?_
        dsimp [polarMinusIntegrand, a', b']; congr 1; ring
      have hint_aff' : Integrable (fun y₂ : Y ↦ (a' + b' * z * u y₂) / D') μ :=
        ((integrable_const a').add (hu_int.const_mul (b' * z))).div_const D'
      have hint_g : Integrable (fun y₂ : Y ↦ polarMinusIntegrand z (u y₂)) μ :=
        Integrable.of_mem_Icc 0 1
          (((measurable_const.add (hu_meas.pow_const 2)).sub
            (measurable_const.mul (hu_meas.pow_const 2))).sqrt.aemeasurable)
          (ae_of_all _ fun y₂ ↦ polarMinusIntegrand_mem_Icc ⟨hz0, hz1⟩ (hu_Icc y₂))
      have hmono' := integral_mono_ae hint_aff' hint_g (ae_of_all _ hpt')
      have haff'_eq : ∫ y₂, (a' + b' * z * u y₂) / D' ∂μ = z * Real.sqrt (2 - z ^ 2) := by
        rw [integral_div, integral_add (integrable_const a') (hu_int.const_mul (b' * z)),
          integral_const, hμ_univ, smul_eq_mul, one_mul, integral_const_mul, ← hZ_eq]
        have hnum : a' + b' * z * z = a' + b' * z ^ 2 := by ring
        rw [hnum]
        change (a' + b' * z ^ 2) / Real.sqrt (a' + b' * z ^ 2) = z * Real.sqrt (2 - z ^ 2)
        rw [Real.div_sqrt]
        have hid : a' + b' * z ^ 2 = z ^ 2 * (2 - z ^ 2) := by dsimp [a', b']; ring
        rw [hid, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz0]
      exact haff'_eq ▸ hmono'
    have hint_g : Integrable (fun y₂ : Y ↦ polarMinusIntegrand z (u y₂)) μ :=
      Integrable.of_mem_Icc 0 1
        (((measurable_const.add (hu_meas.pow_const 2)).sub
          (measurable_const.mul (hu_meas.pow_const 2))).sqrt.aemeasurable)
        (ae_of_all _ fun y₂ ↦ polarMinusIntegrand_mem_Icc ⟨hz0, hz1⟩ (hu_Icc y₂))
    have hint_outer : Integrable (fun y₂ : Y ↦ ∫ y₁, polarMinusIntegrand (u y₁) (u y₂) ∂μ) μ :=
      hint_lhs.integral_prod_right
    have hcomb := integral_mono_ae hint_g hint_outer (ae_of_all _ hstep1)
    rw [hB_eq, integral_prod_symm _ hint_lhs]
    exact hstep2.trans hcomb

end ArikanBounds

end Papers.arxiv_2012_13378

end
