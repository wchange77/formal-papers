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

public import Papers.arxiv_2012_13378.ChannelPolarization

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Single-Step Channel Polarization and Capacity Conservation

Formalization of the single-step polar transforms $W^0$ (`polarChannelMinus`) and $W^1$
(`polarChannelPlus`), BMS preservation, and symmetric capacity conservation
$I(W^0) + I(W^1) = 2 I(W)$ over arbitrary measurable output alphabets `[MeasurableSpace Y]` from
Section II-A (`\eqref{eq:mapch}`) of Hashemi, Mondelli, Fazeli, Vardy, Cioffi, and Goldsmith,
*Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes*
(`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.polarChannelMinus`, `Papers.arxiv_2012_13378.polarChannelPlus`:
  single-step polarized Markov kernels $W^0 : \mathrm{Kernel}\,\mathrm{Bool}\,(Y \times Y)$ and
  $W^1 : \mathrm{Kernel}\,\mathrm{Bool}\,(Y \times Y \times \mathrm{Bool})$.
- `Papers.arxiv_2012_13378.IsBMSChannel.polarChannelMinus`,
  `Papers.arxiv_2012_13378.IsBMSChannel.polarChannelPlus`: BMS preservation under polarization.
- `Papers.arxiv_2012_13378.symmetricCapacity_polarChannelMinus_add_plus`: single-step capacity
  conservation $I(W^0) + I(W^1) = 2 I(W)$.

## Source correspondence

In `main.tex`:
- `\eqref{eq:mapch}`: `polarChannelMinus`, `polarChannelPlus`, `IsBMSChannel.polarChannelMinus`,
  `IsBMSChannel.polarChannelPlus`, `symmetricCapacity_polarChannelMinus_add_plus`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13378

open scoped BigOperators ENNReal NNReal
open Finset Set InformationTheory MeasureTheory ProbabilityTheory

section SingleStep

variable {Y : Type*} [MeasurableSpace Y]

/-- The single-step worse ("minus") polarized synthetic channel
$W^0(\cdot \mid x_1) = \frac{1}{2} \sum_{x_2 \in \mathrm{Bool}} W(\cdot \mid x_1 \oplus x_2) \otimes
W(\cdot \mid x_2)$ as a kernel `Kernel Bool (Y × Y)`. -/
def polarChannelMinus (W : Kernel Bool Y) : Kernel Bool (Y × Y) where
  toFun x₁ :=
    (2⁻¹ : ℝ≥0∞) • (W (xor x₁ false)).prod (W false) +
      (2⁻¹ : ℝ≥0∞) • (W (xor x₁ true)).prod (W true)
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `polarChannelMinus`. -/
theorem polarChannelMinus_def (W : Kernel Bool Y) :
    polarChannelMinus W = ⟨fun x₁ ↦
      (2⁻¹ : ℝ≥0∞) • (W (xor x₁ false)).prod (W false) +
        (2⁻¹ : ℝ≥0∞) • (W (xor x₁ true)).prod (W true), Measurable.of_discrete⟩ := by rfl

/-- Pointwise evaluation of `polarChannelMinus W` at input bit `x₁ : Bool`. -/
@[simp, grind =]
theorem polarChannelMinus_apply (W : Kernel Bool Y) (x₁ : Bool) :
    polarChannelMinus W x₁ =
      (2⁻¹ : ℝ≥0∞) • (W (xor x₁ false)).prod (W false) +
        (2⁻¹ : ℝ≥0∞) • (W (xor x₁ true)).prod (W true) := by rfl

/-- `polarChannelMinus W` is a Markov kernel whenever `W` is a Markov kernel. -/
scoped instance instIsMarkovKernelPolarChannelMinus (W : Kernel Bool Y) [IsMarkovKernel W] :
    IsMarkovKernel (polarChannelMinus W) where
  isProbabilityMeasure x₁ := ⟨by
    rw [polarChannelMinus_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [measure_univ, mul_one, ENNReal.inv_two_add_inv_two]⟩

private def tagOutMeas (Y : Type*) (b : Bool) : Y × Y → Y × Y × Bool :=
  fun z ↦ (z.1, z.2, b)

private lemma measurable_tagOutMeas (b : Bool) : Measurable (tagOutMeas Y b) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

/-- The single-step better ("plus") polarized synthetic channel
$W^1(\cdot \mid x_2) = \frac{1}{2} \sum_{x_1 \in \mathrm{Bool}}
(W(\cdot \mid x_1 \oplus x_2) \otimes W(\cdot \mid x_2)) \otimes \delta_{x_1}$ as a kernel
`Kernel Bool (Y × Y × Bool)`. -/
def polarChannelPlus (W : Kernel Bool Y) : Kernel Bool (Y × Y × Bool) where
  toFun x₂ :=
    (2⁻¹ : ℝ≥0∞) • (((W (xor false x₂)).prod (W x₂)).map fun z : Y × Y ↦ (z.1, z.2, false)) +
      (2⁻¹ : ℝ≥0∞) • (((W (xor true x₂)).prod (W x₂)).map fun z : Y × Y ↦ (z.1, z.2, true))
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `polarChannelPlus`. -/
theorem polarChannelPlus_def (W : Kernel Bool Y) :
    polarChannelPlus W = ⟨fun x₂ ↦
      (2⁻¹ : ℝ≥0∞) • (((W (xor false x₂)).prod (W x₂)).map fun z : Y × Y ↦ (z.1, z.2, false)) +
        (2⁻¹ : ℝ≥0∞) • (((W (xor true x₂)).prod (W x₂)).map fun z : Y × Y ↦ (z.1, z.2, true)),
      Measurable.of_discrete⟩ := by rfl

/-- Pointwise evaluation of `polarChannelPlus W` at input bit `x₂ : Bool`. -/
@[simp, grind =]
theorem polarChannelPlus_apply (W : Kernel Bool Y) (x₂ : Bool) :
    polarChannelPlus W x₂ =
      (2⁻¹ : ℝ≥0∞) • (((W (xor false x₂)).prod (W x₂)).map fun z ↦ (z.1, z.2, false)) +
        (2⁻¹ : ℝ≥0∞) • (((W (xor true x₂)).prod (W x₂)).map fun z ↦ (z.1, z.2, true)) := by rfl

/-- `polarChannelPlus W` is a Markov kernel whenever `W` is a Markov kernel. -/
scoped instance instIsMarkovKernelPolarChannelPlus (W : Kernel Bool Y) [IsMarkovKernel W] :
    IsMarkovKernel (polarChannelPlus W) where
  isProbabilityMeasure x₂ := ⟨by
    rw [polarChannelPlus_apply]
    change ((2⁻¹ : ℝ≥0∞) • (((W (xor false x₂)).prod (W x₂)).map (tagOutMeas Y false)) +
      (2⁻¹ : ℝ≥0∞) • (((W (xor true x₂)).prod (W x₂)).map (tagOutMeas Y true))) univ = 1
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (measurable_tagOutMeas false) MeasurableSet.univ,
      Measure.map_apply (measurable_tagOutMeas true) MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ, mul_one, ENNReal.inv_two_add_inv_two]⟩

/-- If `W` is a BMS channel, then `polarChannelMinus W` ($W^0$) is also a BMS channel. -/
theorem IsBMSChannel.polarChannelMinus {W : Kernel Bool Y} [IsMarkovKernel W]
    (hW : IsBMSChannel W) : IsBMSChannel (polarChannelMinus W) := by
  rw [isBMSChannel_iff] at hW ⊢
  rcases hW with ⟨π, hinv, hπ⟩
  let π' : (Y × Y) ≃ᵐ (Y × Y) := MeasurableEquiv.prodCongr π (MeasurableEquiv.refl Y)
  refine ⟨π', fun ⟨y₁, y₂⟩ ↦ Prod.ext (hinv y₁) rfl, ?_⟩
  rw [polarChannelMinus_apply, polarChannelMinus_apply,
    Measure.map_add _ _ π'.measurable,
    Measure.map_smul _ π'.measurable.aemeasurable,
    Measure.map_smul _ π'.measurable.aemeasurable]
  have h1 : ((W (xor false false)).prod (W false)).map π' =
      (W (xor true false)).prod (W false) := by
    change ((W false).prod (W false)).map (Prod.map π id) = (W true).prod (W false)
    rw [← Measure.map_prod_map (W false) (W false) π.measurable measurable_id, Measure.map_id,
      ← hπ]
  have h2 : ((W (xor false true)).prod (W true)).map π' =
      (W (xor true true)).prod (W true) := by
    change ((W true).prod (W true)).map (Prod.map π id) = (W false).prod (W true)
    rw [← Measure.map_prod_map (W true) (W true) π.measurable measurable_id, Measure.map_id,
      show W true = W (!false) from rfl, bms_apply_not hinv hπ false,
      Measure.map_map π.measurable π.measurable, hinv.comp_self, Measure.map_id]
  rw [h1, h2]

/-- If `W` is a BMS channel, then `polarChannelPlus W` ($W^1$) is also a BMS channel. -/
theorem IsBMSChannel.polarChannelPlus {W : Kernel Bool Y} [IsMarkovKernel W]
    (hW : IsBMSChannel W) : IsBMSChannel (polarChannelPlus W) := by
  rw [isBMSChannel_iff] at hW ⊢
  rcases hW with ⟨π, hinv, hπ⟩
  let π' : (Y × Y × Bool) ≃ᵐ (Y × Y × Bool) :=
    MeasurableEquiv.prodCongr π (MeasurableEquiv.prodCongr π (MeasurableEquiv.refl Bool))
  refine ⟨π', fun ⟨y₁, y₂, x₁⟩ ↦ Prod.ext (hinv y₁) (Prod.ext (hinv y₂) rfl), ?_⟩
  rw [polarChannelPlus_apply, polarChannelPlus_apply,
    Measure.map_add _ _ π'.measurable,
    Measure.map_smul _ π'.measurable.aemeasurable,
    Measure.map_smul _ π'.measurable.aemeasurable]
  have hstep : ∀ b : Bool,
      ((((W (xor b false)).prod (W false)).map (tagOutMeas Y b)).map π') =
        ((W (xor b true)).prod (W true)).map (tagOutMeas Y b) := fun b ↦ by
    rw [Measure.map_map π'.measurable (measurable_tagOutMeas b)]
    have hcomp : (⇑π' ∘ tagOutMeas Y b) = tagOutMeas Y b ∘ Prod.map π π := rfl
    rw [hcomp, ← Measure.map_map (measurable_tagOutMeas b) (π.measurable.prodMap π.measurable),
      ← Measure.map_prod_map _ _ π.measurable π.measurable,
      show xor b true = !(xor b false) by cases b <;> rfl,
      bms_apply_not hinv hπ (xor b false), hπ]
  change (2⁻¹ : ℝ≥0∞) • ((((W (xor false true)).prod (W true)).map (tagOutMeas Y false))) +
      (2⁻¹ : ℝ≥0∞) • ((((W (xor true true)).prod (W true)).map (tagOutMeas Y true))) =
    (2⁻¹ : ℝ≥0∞) • ((((W (xor false false)).prod (W false)).map (tagOutMeas Y false)).map π') +
      (2⁻¹ : ℝ≥0∞) • ((((W (xor true false)).prod (W false)).map (tagOutMeas Y true)).map π')
  rw [hstep false, hstep true]

/-! ### Capacity conservation: $I(W^0) + I(W^1) = 2 I(W)$ -/

end SingleStep

private def plusOutMeasEquiv (Y : Type*) [MeasurableSpace Y] :
    (Bool × (Y × Y)) ≃ᵐ (Y × Y × Bool) where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun z := (z.2.2, (z.1, z.2.1))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst)
  measurable_invFun := measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst)

private def plusProdEquiv (Y : Type*) [MeasurableSpace Y] :
    (Bool × (Y × Y × Bool)) ≃ᵐ ((Bool × (Y × Y)) × Bool) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Bool) (plusOutMeasEquiv Y).symm).trans
    MeasurableEquiv.prodComm

private def polarJoinEquiv (Y : Type*) [MeasurableSpace Y] :
    ((Bool × (Y × Y)) × Bool) ≃ᵐ ((Bool × Y) × (Bool × Y)) where
  toFun q := ((xor q.1.1 q.2, q.1.2.1), (q.2, q.1.2.2))
  invFun r := ((xor r.1.1 r.2.1, (r.1.2, r.2.2)), r.2.1)
  left_inv q := by
    rcases q with ⟨⟨x₁, y₁, y₂⟩, x₂⟩
    cases x₁ <;> cases x₂ <;> rfl
  right_inv r := by
    rcases r with ⟨⟨a, y₁⟩, ⟨b, y₂⟩⟩
    cases a <;> cases b <;> rfl
  measurable_toFun :=
    (((Measurable.of_discrete (f := fun p : Bool × Bool ↦ xor p.1 p.2)).comp
      (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd.fst).prodMk
      (measurable_snd.prodMk measurable_fst.snd.snd)
  measurable_invFun :=
    (((Measurable.of_discrete (f := fun p : Bool × Bool ↦ xor p.1 p.2)).comp
      (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk measurable_snd.fst

section SingleStep

variable {Y : Type*} [MeasurableSpace Y]

private lemma two_mul_eq_four_inv :
    (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) = (4⁻¹ : ℝ≥0∞) := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
  norm_num

private lemma inv_two_mul_inv_two_add (a b : ℝ≥0∞) :
    (2⁻¹ : ℝ≥0∞) * a * (2⁻¹ : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) * b * (2⁻¹ : ℝ≥0∞) =
      (4⁻¹ : ℝ≥0∞) * (a + b) := by
  rw [mul_right_comm _ a _, mul_right_comm _ b _, two_mul_eq_four_inv, ← mul_add]

private lemma inv_two_sum_mul_inv_two (a b c d : ℝ≥0∞) :
    ((2⁻¹ : ℝ≥0∞) * a + (2⁻¹ : ℝ≥0∞) * b) * (2⁻¹ : ℝ≥0∞) +
      ((2⁻¹ : ℝ≥0∞) * c + (2⁻¹ : ℝ≥0∞) * d) * (2⁻¹ : ℝ≥0∞) =
        (4⁻¹ : ℝ≥0∞) * (a + b + (c + d)) := by
  rw [← mul_add (2⁻¹ : ℝ≥0∞) a b, ← mul_add (2⁻¹ : ℝ≥0∞) c d]
  exact inv_two_mul_inv_two_add (a + b) (c + d)

private lemma compProd_uniform_prod_uniform_apply (W : Kernel Bool Y) [IsMarkovKernel W]
    {S : Set ((Bool × Y) × (Bool × Y))} (hS : MeasurableSet S) :
    ((uniformBoolMeasure ⊗ₘ W).prod (uniformBoolMeasure ⊗ₘ W)) S =
      (4⁻¹ : ℝ≥0∞) * ∑ a : Bool, ∑ b : Bool,
        ((W a).prod (W b)) {z : Y × Y | ((a, z.1), (b, z.2)) ∈ S} := by
  rw [Measure.prod_apply hS]
  have hT : ∀ b : Bool, MeasurableSet ((fun r : (Bool × Y) × Y ↦ (r.1, (b, r.2))) ⁻¹' S) :=
    fun b ↦ hS.preimage (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hrow_meas_b : ∀ b : Bool,
      Measurable fun p : Bool × Y ↦ W b {y₂ : Y | (p, (b, y₂)) ∈ S} :=
    fun b ↦ measurable_measure_prodMk_left (hT b)
  have hrow_meas : Measurable fun p : Bool × Y ↦
      (2⁻¹ : ℝ≥0∞) * ∑ b : Bool, W b {y₂ : Y | (p, (b, y₂)) ∈ S} := by
    simp only [Fintype.sum_bool]
    exact measurable_const.mul ((hrow_meas_b true).add (hrow_meas_b false))
  have hrow : ∀ p : Bool × Y,
      (uniformBoolMeasure ⊗ₘ W) (Prod.mk p ⁻¹' S) =
        (2⁻¹ : ℝ≥0∞) * ∑ b : Bool, W b {y₂ : Y | (p, (b, y₂)) ∈ S} := fun p ↦ by
    rw [Measure.compProd_apply (hS.preimage measurable_prodMk_left), lintegral_fintype,
      Fintype.sum_bool, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    simp only [mul_comm _ (2⁻¹ : ℝ≥0∞), ← mul_add, Fintype.sum_bool]
    rfl
  simp_rw [hrow]
  rw [Measure.lintegral_compProd hrow_meas, lintegral_fintype, Fintype.sum_bool,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  have hinner : ∀ a : Bool,
      (∫⁻ y₁, (2⁻¹ : ℝ≥0∞) * ∑ b : Bool, W b {y₂ : Y | ((a, y₁), (b, y₂)) ∈ S} ∂(W a)) =
        (2⁻¹ : ℝ≥0∞) * ∑ b : Bool,
          ((W a).prod (W b)) {z : Y × Y | ((a, z.1), (b, z.2)) ∈ S} := fun a ↦ by
    have hU : ∀ b : Bool, MeasurableSet {z : Y × Y | ((a, z.1), (b, z.2)) ∈ S} := fun b ↦
      hS.preimage ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    have hmeas : ∀ b : Bool,
        Measurable fun y₁ ↦ W b {y₂ : Y | ((a, y₁), (b, y₂)) ∈ S} := fun b ↦
      measurable_measure_prodMk_left (hU b)
    rw [lintegral_const_mul _
      (by simp only [Fintype.sum_bool]; exact (hmeas true).add (hmeas false))]
    congr 1
    simp_rw [Fintype.sum_bool]
    rw [lintegral_add_left (hmeas true)]
    congr 1 <;>
    · rw [Measure.prod_apply (hU _)]
      rfl
  rw [hinner true, hinner false]
  simp only [Fintype.sum_bool]
  exact inv_two_mul_inv_two_add _ _

/-- **Single-step symmetric capacity conservation**: $I(W^0) + I(W^1) = 2 I(W)$ for every
binary-input Markov kernel `W : Kernel Bool Y` over an arbitrary measurable space `Y`. -/
theorem symmetricCapacity_polarChannelMinus_add_plus (W : Kernel Bool Y) [IsMarkovKernel W] :
    symmetricCapacity (polarChannelMinus W) + symmetricCapacity (polarChannelPlus W) =
      2 * symmetricCapacity W := by
  set u := uniformBoolMeasure
  set ν := W ∘ₘ u
  set ρ : Measure ((Bool × (Y × Y)) × Bool) := (u ⊗ₘ polarChannelPlus W).map (plusProdEquiv Y)
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (plusProdEquiv Y).measurable.aemeasurable).mpr
      inferInstance
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hprod_prob : IsProbabilityMeasure (u.prod (ν.prod ν)) := inferInstance
  have hmi_plus : mutualInfo ρ = mutualInfo (u ⊗ₘ polarChannelPlus W) := by
    have hcomp : ρ =
        ((u ⊗ₘ polarChannelPlus W).map
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Bool)
            (plusOutMeasEquiv Y).symm)).map Prod.swap := by
      dsimp [ρ, plusProdEquiv]
      rw [Measure.map_map measurable_swap
        ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl Bool)
          (plusOutMeasEquiv Y).symm).measurable)]
      rfl
    rw [hcomp, mutualInfo_swap, mutualInfo_def, mutualInfo_def]
    set e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl Bool) (plusOutMeasEquiv Y).symm
    have hfst : ((u ⊗ₘ polarChannelPlus W).map e).fst = (u ⊗ₘ polarChannelPlus W).fst := by
      change ((u ⊗ₘ polarChannelPlus W).map e).map Prod.fst = _
      rw [Measure.map_map measurable_fst e.measurable]
      rfl
    have hsnd : ((u ⊗ₘ polarChannelPlus W).map e).snd =
        ((u ⊗ₘ polarChannelPlus W).snd).map (plusOutMeasEquiv Y).symm := by
      change ((u ⊗ₘ polarChannelPlus W).map e).map Prod.snd = _
      rw [Measure.map_map measurable_snd e.measurable]
      exact (Measure.map_map (plusOutMeasEquiv Y).symm.measurable measurable_snd).symm
    have hprod : ((u ⊗ₘ polarChannelPlus W).fst).prod
        (((u ⊗ₘ polarChannelPlus W).snd).map (plusOutMeasEquiv Y).symm) =
        (((u ⊗ₘ polarChannelPlus W).fst).prod ((u ⊗ₘ polarChannelPlus W).snd)).map e := by
      change (u ⊗ₘ polarChannelPlus W).fst.prod _ =
        ((u ⊗ₘ polarChannelPlus W).fst.prod (u ⊗ₘ polarChannelPlus W).snd).map
          (Prod.map id (plusOutMeasEquiv Y).symm)
      rw [← Measure.map_prod_map _ _ measurable_id (plusOutMeasEquiv Y).symm.measurable,
        Measure.map_id]
    rw [hfst, hsnd, hprod, klDiv_map_equiv]
  have hρ_fst : ρ.fst = u ⊗ₘ polarChannelMinus W := by
    classical
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.fst_apply (hs.prod ht), ← Set.prod_univ]
    rw [Measure.map_apply (plusProdEquiv Y).measurable ((hs.prod ht).prod MeasurableSet.univ),
      Measure.compProd_apply (((hs.prod ht).prod MeasurableSet.univ).preimage
        (plusProdEquiv Y).measurable),
      Measure.compProd_apply (hs.prod ht)]
    have hmset : MeasurableSet {z : Y × Y × Bool | z.2.2 ∈ s ∧ (z.1, z.2.1) ∈ t} :=
      (hs.preimage measurable_snd.snd).inter
        (ht.preimage (measurable_fst.prodMk measurable_snd.fst))
    have hmeas_l : ∀ x₂ : Bool,
        polarChannelPlus W x₂ {z : Y × Y × Bool | z.2.2 ∈ s ∧ (z.1, z.2.1) ∈ t} =
          (2⁻¹ : ℝ≥0∞) * (if false ∈ s then ((W (xor false x₂)).prod (W x₂)) t else 0) +
            (2⁻¹ : ℝ≥0∞) * (if true ∈ s then ((W (xor true x₂)).prod (W x₂)) t else 0) :=
      fun x₂ ↦ by
        rw [polarChannelPlus_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        change (2⁻¹ : ℝ≥0∞) * (((W (xor false x₂)).prod (W x₂)).map (tagOutMeas Y false))
              {z : Y × Y × Bool | z.2.2 ∈ s ∧ (z.1, z.2.1) ∈ t} +
            (2⁻¹ : ℝ≥0∞) * (((W (xor true x₂)).prod (W x₂)).map (tagOutMeas Y true))
              {z : Y × Y × Bool | z.2.2 ∈ s ∧ (z.1, z.2.1) ∈ t} = _
        rw [Measure.map_apply (measurable_tagOutMeas false) hmset,
          Measure.map_apply (measurable_tagOutMeas true) hmset]
        have hp0 : tagOutMeas Y false ⁻¹' {z : Y × Y × Bool | z.2.2 ∈ s ∧ (z.1, z.2.1) ∈ t} =
            if false ∈ s then t else ∅ := by
          ext ⟨y₁, y₂⟩; by_cases h : false ∈ s <;> simp [tagOutMeas, h]
        have hp1 : tagOutMeas Y true ⁻¹' {z : Y × Y × Bool | z.2.2 ∈ s ∧ (z.1, z.2.1) ∈ t} =
            if true ∈ s then t else ∅ := by
          ext ⟨y₁, y₂⟩; by_cases h : true ∈ s <;> simp [tagOutMeas, h]
        rw [hp0, hp1]
        split_ifs <;> simp
    have hlhs_eq : (∫⁻ x₂, polarChannelPlus W x₂
          (Prod.mk x₂ ⁻¹' (⇑(plusProdEquiv Y) ⁻¹' ((s ×ˢ t) ×ˢ Set.univ))) ∂u) =
        ∫⁻ x₂, ((2⁻¹ : ℝ≥0∞) * (if false ∈ s then ((W (xor false x₂)).prod (W x₂)) t else 0) +
          (2⁻¹ : ℝ≥0∞) * (if true ∈ s then ((W (xor true x₂)).prod (W x₂)) t else 0)) ∂u := by
      refine lintegral_congr_ae (ae_of_all _ fun x₂ ↦ ?_)
      have hset : Prod.mk x₂ ⁻¹' (⇑(plusProdEquiv Y) ⁻¹' ((s ×ˢ t) ×ˢ Set.univ)) =
          {z : Y × Y × Bool | z.2.2 ∈ s ∧ (z.1, z.2.1) ∈ t} := by
        ext ⟨y₁, y₂, x₁⟩
        change (x₁ ∈ s ∧ (y₁, y₂) ∈ t) ∧ x₂ ∈ Set.univ ↔ x₁ ∈ s ∧ (y₁, y₂) ∈ t
        simp
      dsimp only
      rw [hset]
      exact hmeas_l x₂
    rw [hlhs_eq, lintegral_fintype, Fintype.sum_bool, lintegral_fintype, Fintype.sum_bool,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    have hrhs_set : ∀ x₁ : Bool, Prod.mk x₁ ⁻¹' (s ×ˢ t) = if x₁ ∈ s then t else ∅ := fun x₁ ↦ by
      ext z; by_cases hx : x₁ ∈ s <;> simp [hx]
    rw [hrhs_set true, hrhs_set false, polarChannelMinus_apply, polarChannelMinus_apply]
    simp only [add_apply, smul_apply, smul_eq_mul, Bool.false_xor, Bool.true_xor]
    split_ifs <;> simp <;> ring
  have hρ_snd : ρ.snd = u := by
    change ρ.map Prod.snd = u
    rw [show ρ = (u ⊗ₘ polarChannelPlus W).map (plusProdEquiv Y) from rfl,
      Measure.map_map measurable_snd (plusProdEquiv Y).measurable]
    change (u ⊗ₘ polarChannelPlus W).map Prod.fst = u
    exact Measure.fst_compProd u (polarChannelPlus W)
  have hminus_snd : (u ⊗ₘ polarChannelMinus W).snd = ν.prod ν := by
    rw [Measure.snd_compProd]
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [bind_bool_eq, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      Measure.prod_prod, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      polarChannelMinus_apply, polarChannelMinus_apply]
    have hνs : ∀ r : Set Y, ν r = (2⁻¹ : ℝ≥0∞) * W false r + (2⁻¹ : ℝ≥0∞) * W true r := fun r ↦ by
      dsimp [ν]; rw [bind_bool_eq, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
      simp [add_apply, smul_apply, smul_eq_mul]
    rw [hνs s, hνs t]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_prod, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true]
    ring
  have hρ_map : ρ.map (polarJoinEquiv Y) = (u ⊗ₘ W).prod (u ⊗ₘ W) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (polarJoinEquiv Y).measurable hS,
      show ρ = (u ⊗ₘ polarChannelPlus W).map (plusProdEquiv Y) from rfl,
      Measure.map_apply (plusProdEquiv Y).measurable
        (hS.preimage (polarJoinEquiv Y).measurable),
      Measure.compProd_apply ((hS.preimage (polarJoinEquiv Y).measurable).preimage
        (plusProdEquiv Y).measurable),
      compProd_uniform_prod_uniform_apply W hS, lintegral_fintype, Fintype.sum_bool,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    have hterm : ∀ x₂ : Bool,
        polarChannelPlus W x₂
          (Prod.mk x₂ ⁻¹' (⇑(plusProdEquiv Y) ⁻¹' (⇑(polarJoinEquiv Y) ⁻¹' S))) =
          (2⁻¹ : ℝ≥0∞) * ((W (xor false x₂)).prod (W x₂))
              {z : Y × Y | ((xor false x₂, z.1), (x₂, z.2)) ∈ S} +
            (2⁻¹ : ℝ≥0∞) * ((W (xor true x₂)).prod (W x₂))
              {z : Y × Y | ((xor true x₂, z.1), (x₂, z.2)) ∈ S} := fun x₂ ↦ by
      rw [polarChannelPlus_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.map_apply (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) _,
        Measure.map_apply (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) _]
      · congr 2
      · exact ((hS.preimage (polarJoinEquiv Y).measurable).preimage
          (plusProdEquiv Y).measurable).preimage measurable_prodMk_left
      · exact ((hS.preimage (polarJoinEquiv Y).measurable).preimage
          (plusProdEquiv Y).measurable).preimage measurable_prodMk_left
    rw [hterm true, hterm false]
    simp only [Fintype.sum_bool, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false]
    refine (inv_two_sum_mul_inv_two _ _ _ _).trans ?_
    congr 1; ac_rfl
  have href_map : ((u.prod (ν.prod ν)).prod u).map (polarJoinEquiv Y) =
      (u.prod ν).prod (u.prod ν) := by
    refine Measure.ext fun S hS ↦ ?_
    classical
    have hinner : ∀ x₁ : Bool, ∀ y₁ y₂ : Y,
        u {x₂ : Bool | (((xor x₁ x₂, y₁), (x₂, y₂)) ∈ S)} =
          (2⁻¹ : ℝ≥0∞) * (if ((xor x₁ true, y₁), (true, y₂)) ∈ S then 1 else 0) +
            (2⁻¹ : ℝ≥0∞) * (if ((xor x₁ false, y₁), (false, y₂)) ∈ S then 1 else 0) := by
      intro x₁ y₁ y₂
      have hset : {x₂ : Bool | ((xor x₁ x₂, y₁), (x₂, y₂)) ∈ S} =
          (if ((xor x₁ true, y₁), (true, y₂)) ∈ S then {true} else ∅) ∪
            (if ((xor x₁ false, y₁), (false, y₂)) ∈ S then {false} else ∅) := by
        ext x₂; cases x₂ <;> simp
      rw [hset]
      split_ifs
      · rw [measure_union (by simp) (measurableSet_singleton _), uniformBoolMeasure_singleton,
          uniformBoolMeasure_singleton, mul_one]
      · simp [u, uniformBoolMeasure_singleton]
      · simp [u, uniformBoolMeasure_singleton]
      · simp
    have hrhs : ((u.prod ν).prod (u.prod ν)) S =
        (4⁻¹ : ℝ≥0∞) * ∑ a : Bool, ∑ b : Bool,
          (ν.prod ν) {z : Y × Y | ((a, z.1), (b, z.2)) ∈ S} := by
      have hk := compProd_uniform_prod_uniform_apply (Kernel.const Bool ν) hS
      have hconst : u ⊗ₘ Kernel.const Bool ν = u.prod ν := Measure.compProd_const
      simpa [hconst] using hk
    rw [Measure.map_apply (polarJoinEquiv Y).measurable hS,
      Measure.prod_apply (hS.preimage (polarJoinEquiv Y).measurable),
      hrhs,
      MeasureTheory.lintegral_prod _
        (measurable_measure_prodMk_left
          (hS.preimage (polarJoinEquiv Y).measurable)).aemeasurable,
      lintegral_fintype, Fintype.sum_bool,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    have hrow : ∀ x₁ : Bool,
        (∫⁻ z : Y × Y, u (Prod.mk (x₁, z) ⁻¹' (⇑(polarJoinEquiv Y) ⁻¹' S)) ∂(ν.prod ν)) =
          (2⁻¹ : ℝ≥0∞) * (ν.prod ν) {z : Y × Y | ((xor x₁ true, z.1), (true, z.2)) ∈ S} +
            (2⁻¹ : ℝ≥0∞) * (ν.prod ν) {z : Y × Y | ((xor x₁ false, z.1), (false, z.2)) ∈ S} :=
      fun x₁ ↦ by
        have hp : ∀ z : Y × Y,
            u (Prod.mk (x₁, z) ⁻¹' (⇑(polarJoinEquiv Y) ⁻¹' S)) =
              (2⁻¹ : ℝ≥0∞) * ({z : Y × Y | ((xor x₁ true, z.1), (true, z.2)) ∈ S}.indicator 1 z) +
                (2⁻¹ : ℝ≥0∞) *
                  ({z : Y × Y | ((xor x₁ false, z.1), (false, z.2)) ∈ S}.indicator 1 z) :=
          fun z ↦ by
            have hpre : Prod.mk (x₁, z) ⁻¹' (⇑(polarJoinEquiv Y) ⁻¹' S) =
                {x₂ : Bool | ((xor x₁ x₂, z.1), (x₂, z.2)) ∈ S} := rfl
            rw [hpre]
            simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using
              hinner x₁ z.1 z.2
        simp_rw [hp]
        have hmT : MeasurableSet {z : Y × Y | ((xor x₁ true, z.1), (true, z.2)) ∈ S} :=
          hS.preimage ((measurable_const.prodMk measurable_fst).prodMk
            (measurable_const.prodMk measurable_snd))
        have hmF : MeasurableSet {z : Y × Y | ((xor x₁ false, z.1), (false, z.2)) ∈ S} :=
          hS.preimage ((measurable_const.prodMk measurable_fst).prodMk
            (measurable_const.prodMk measurable_snd))
        have hm_left : Measurable (fun z : Y × Y ↦ (2⁻¹ : ℝ≥0∞) *
            ({z : Y × Y | ((xor x₁ true, z.1), (true, z.2)) ∈ S}.indicator 1 z)) :=
          measurable_const.mul (measurable_one.indicator hmT)
        rw [lintegral_add_left hm_left,
          lintegral_const_mul _ (measurable_one.indicator hmT),
          lintegral_const_mul _ (measurable_one.indicator hmF),
          lintegral_indicator hmT, lintegral_indicator hmF]
        simp_rw [Pi.one_apply]
        rw [setLIntegral_one, setLIntegral_one]
    rw [hrow true, hrow false]
    simp only [Fintype.sum_bool, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false]
    refine (inv_two_sum_mul_inv_two _ _ _ _).trans ?_
    congr 1; ac_rfl
  have hchain := klDiv_prod_snd_eq_mutualInfo_add ρ (u.prod (ν.prod ν))
  have hm0_eq : klDiv ρ.fst (u.prod (ν.prod ν)) = mutualInfo (u ⊗ₘ polarChannelMinus W) := by
    rw [hρ_fst, mutualInfo_def, Measure.fst_compProd, hminus_snd]
  have hdiv_eq : klDiv ρ ((u.prod (ν.prod ν)).prod u) = 2 * mutualInfo (u ⊗ₘ W) := by
    rw [← klDiv_map_equiv (polarJoinEquiv Y), hρ_map, href_map, TauCeti.klDiv_prod_prod]
    have hmi_w : klDiv (u ⊗ₘ W) (u.prod ν) = mutualInfo (u ⊗ₘ W) := by
      rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd]
    rw [hmi_w, two_mul]
  rw [hm0_eq, hmi_plus, hρ_snd, add_comm] at hchain
  have h_enn : mutualInfo (u ⊗ₘ polarChannelMinus W) + mutualInfo (u ⊗ₘ polarChannelPlus W) =
      2 * mutualInfo (u ⊗ₘ W) := by
    rw [← hchain, hdiv_eq]
  have h_le_smul : u ⊗ₘ W ≤ ((2 : ℝ≥0) : ℝ≥0∞) • (u.prod ν) := by
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.compProd_apply hS,
      Measure.prod_apply hS, ← lintegral_const_mul _ (measurable_measure_prodMk_left hS)]
    refine lintegral_mono_ae (ae_of_all _ fun b ↦ ?_)
    have hν_eq : ν = (2⁻¹ : ℝ≥0∞) • W false + (2⁻¹ : ℝ≥0∞) • W true := by
      dsimp [ν]
      rw [bind_bool_eq, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    have hle_b : W b (Prod.mk b ⁻¹' S) ≤ (2 : ℝ≥0∞) * ν (Prod.mk b ⁻¹' S) := by
      rw [hν_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_add,
        ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul, one_mul]
      cases b
      · exact le_self_add
      · exact le_add_self
    simpa using hle_b
  have hfin_W : mutualInfo (u ⊗ₘ W) ≠ ∞ := by
    have hmi_def : mutualInfo (u ⊗ₘ W) = klDiv (u ⊗ₘ W) (u.prod ν) := by
      rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd]
    have hle := hmi_def ▸ klDiv_le_ofReal_log_of_le_smul (by norm_num : (1 : ℝ≥0) ≤ 2) h_le_smul
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have htop_rhs : 2 * mutualInfo (u ⊗ₘ W) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hfin_W
  have hfin_minus : mutualInfo (u ⊗ₘ polarChannelMinus W) ≠ ∞ :=
    ne_top_of_le_ne_top htop_rhs (h_enn ▸ le_self_add)
  have hfin_plus : mutualInfo (u ⊗ₘ polarChannelPlus W) ≠ ∞ :=
    ne_top_of_le_ne_top htop_rhs (h_enn ▸ le_add_self)
  have htoReal : (mutualInfo (u ⊗ₘ polarChannelMinus W)).toReal +
      (mutualInfo (u ⊗ₘ polarChannelPlus W)).toReal = 2 * (mutualInfo (u ⊗ₘ W)).toReal := by
    rw [← ENNReal.toReal_add hfin_minus hfin_plus, h_enn, ENNReal.toReal_mul]
    norm_num
  rw [symmetricCapacity_def, symmetricCapacity_def, symmetricCapacity_def, ← add_div, htoReal]
  ring

end SingleStep

end Papers.arxiv_2012_13378

end
