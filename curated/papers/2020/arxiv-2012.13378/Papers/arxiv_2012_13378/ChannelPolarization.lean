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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.Hellinger

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# BMS Channels, Symmetric Capacity, and Information Capacity

Formalization of binary memoryless symmetric (BMS) channels, Bhattacharyya parameters,
symmetric capacity, output-isomorphism invariance, and Shannon information capacity equality on
BMS channels over arbitrary measurable output alphabets `[MeasurableSpace Y]` via
`ProbabilityTheory.Kernel Bool Y` from Section II-A of Hashemi, Mondelli, Fazeli, Vardy, Cioffi,
and Goldsmith, *Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar
Codes* (`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.bhattacharyyaParam`, `Papers.arxiv_2012_13378.IsBMSChannel`,
  `Papers.arxiv_2012_13378.symmetricCapacity`, `Papers.arxiv_2012_13378.channelInfoCapacity`,
  `Papers.arxiv_2012_13378.IsBMSChannel.symmetricCapacity_eq_channelInfoCapacity`,
  `Papers.arxiv_2012_13378.symmetricCapacity_le_one`,
  `Papers.arxiv_2012_13378.symmetricCapacity_le_channelInfoCapacity`.
- `Papers.arxiv_2012_13378.bhattacharyyaParam_eq_of_map_equiv`,
  `Papers.arxiv_2012_13378.symmetricCapacity_eq_of_map_equiv`.

## Source correspondence

In `main.tex`:
- Section II-A (`main.tex:145`): `bhattacharyyaParam`, `IsBMSChannel`, `symmetricCapacity`,
  `channelInfoCapacity`, `IsBMSChannel.symmetricCapacity_eq_channelInfoCapacity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13378

open scoped BigOperators ENNReal NNReal
open Finset Set InformationTheory MeasureTheory ProbabilityTheory

/-! ### Measure-theoretic and elementary real helpers -/

section Helpers

private def boolNotMeasEquiv : Bool ≃ᵐ Bool where
  toEquiv := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- Absolute continuity `μ ≪ ν` from a constant-scaled measure dominance `μ ≤ c • ν`. -/
theorem ac_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (c : ℝ≥0∞)
    (hle : μ ≤ c • ν) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s _hs hν ↦ ?_
  have h1 := hle s
  rw [smul_apply, smul_eq_mul, hν, mul_zero] at h1
  exact le_antisymm h1 (by positivity)

/-- Invariance of Kullback–Leibler divergence `klDiv` under a measurable isomorphism. -/
theorem klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hback := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at hback

/-- Integral of the real-valued Radon–Nikodym derivative `((μ.rnDeriv ν ·).toReal)` under
`μ ≪ ν` equals `(μ univ).toReal`. -/
theorem integral_rnDeriv_toReal {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) :
    ∫ x, ((μ.rnDeriv ν x).toReal) ∂ν = (μ univ).toReal := by
  have hlt : ∀ᵐ x ∂ν, μ.rnDeriv ν x < ∞ := Measure.rnDeriv_lt_top μ ν
  rw [integral_toReal (Measure.measurable_rnDeriv μ ν).aemeasurable hlt,
    Measure.lintegral_rnDeriv h]

/-- Algebraic identity relating `klFun (2 * a) + klFun (2 * b)` to `negMulLog` for `a + b = 1`.
-/
theorem klFun_two_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    klFun (2 * a) + klFun (2 * b) =
      2 * Real.log 2 - 2 * (Real.negMulLog a + Real.negMulLog b) := by
  simp only [klFun_apply, Real.negMulLog]
  have ha' : a * Real.log (2 * a) = a * Real.log 2 + a * Real.log a := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rw [Real.log_mul two_pos.ne' ha_pos.ne']; ring
  have hb' : b * Real.log (2 * b) = b * Real.log 2 + b * Real.log b := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · rw [Real.log_mul two_pos.ne' hb_pos.ne']; ring
  calc
    2 * a * Real.log (2 * a) + 1 - 2 * a + (2 * b * Real.log (2 * b) + 1 - 2 * b)
        = 2 * (a * Real.log (2 * a) + b * Real.log (2 * b)) + 2 - 2 * (a + b) := by ring
    _ = 2 * ((a + b) * Real.log 2 + (a * Real.log a + b * Real.log b)) + 2 - 2 * (a + b) := by
        rw [ha', hb']; ring
    _ = 2 * Real.log 2 - 2 * (-a * Real.log a + -b * Real.log b) := by
        rw [hab]; ring

private lemma negMulLog_add_negMulLog_le_log_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    Real.negMulLog a + Real.negMulLog b ≤ Real.log 2 := by
  have h1 : 0 ≤ klFun (2 * a) := klFun_nonneg (by positivity)
  have h2 : 0 ≤ klFun (2 * b) := klFun_nonneg (by positivity)
  linarith [klFun_two_add ha hb hab]

/-- Interval bound `0 ≤ klFun r ≤ c * Real.log c + 1` for `r ∈ [0, c]` with `c ≥ 1`. -/
theorem klFun_bound_on_Icc {c r : ℝ} (hc : 1 ≤ c) (hr0 : 0 ≤ r) (hrc : r ≤ c) :
    0 ≤ klFun r ∧ klFun r ≤ c * Real.log c + 1 := by
  refine ⟨klFun_nonneg hr0, ?_⟩
  rw [klFun_apply]
  have hrlog : r * Real.log r ≤ c * Real.log c := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp only [zero_mul]; exact mul_nonneg (by positivity) (Real.log_nonneg hc)
    · calc r * Real.log r ≤ r * Real.log c :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hr_pos hrc) hr0
        _ ≤ c * Real.log c := mul_le_mul_of_nonneg_right hrc (Real.log_nonneg hc)
  linarith

/-- Upper bound `klDiv μ ν ≤ ENNReal.ofReal (Real.log c)` for probability measures satisfying
`μ ≤ c • ν` with `1 ≤ c`. -/
theorem klDiv_le_ofReal_log_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0} (hc1 : 1 ≤ c) (hle : μ ≤ (c : ℝ≥0∞) • ν) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log c) := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc1).ne'
  have h_ac : μ ≪ ν := ac_of_le_smul (c : ℝ≥0∞) hle
  have h_ae_le : ∀ᵐ x ∂ν, ((μ.rnDeriv ν x).toReal) ∈ Set.Icc (0 : ℝ) c := by
    have h1 : (c⁻¹ • μ) ≤ ν := by
      intro s
      have hle_s := hle s
      rw [smul_apply, smul_eq_mul] at hle_s
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hc0]
      calc (c : ℝ≥0∞)⁻¹ * μ s ≤ (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * ν s) :=
            mul_le_mul_of_nonneg_left hle_s (by positivity)
        _ = ν s := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc0)
              ENNReal.coe_ne_top, one_mul]
    have h_rn := Measure.rnDeriv_le_one_of_le h1
    have h_sm := Measure.rnDeriv_smul_left μ ν c⁻¹
    filter_upwards [h_rn, h_sm, Measure.rnDeriv_lt_top μ ν] with x hx1 hxsm _hlt
    have hx_le : μ.rnDeriv ν x ≤ (c : ℝ≥0∞) := by
      have h2 : (c : ℝ≥0∞)⁻¹ * μ.rnDeriv ν x ≤ 1 := by
        rw [hxsm, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hc0] at hx1
        exact hx1
      calc μ.rnDeriv ν x = (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * μ.rnDeriv ν x) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc0)
              ENNReal.coe_ne_top, one_mul]
        _ ≤ (c : ℝ≥0∞) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (c : ℝ≥0∞) := mul_one _
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hx_le
  have hf_meas : Measurable fun x ↦ klFun ((μ.rnDeriv ν x).toReal) :=
    measurable_klFun.comp (Measurable.ennreal_toReal (Measure.measurable_rnDeriv μ ν))
  have hf_int : Integrable (fun x ↦ klFun ((μ.rnDeriv ν x).toReal)) ν := by
    refine Integrable.of_mem_Icc 0 ((c : ℝ) * Real.log c + 1) hf_meas.aemeasurable ?_
    filter_upwards [h_ae_le] with x hx
    exact klFun_bound_on_Icc (by exact_mod_cast hc1) hx.1 hx.2
  rw [klDiv_eq_lintegral_klFun_of_ac h_ac, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hg_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log c + 1 -
      (μ.rnDeriv ν x).toReal) ν :=
    ((hr_int.mul_const (Real.log c)).add (integrable_const 1)).sub hr_int
  have hmono : ∀ᵐ x ∂ν, klFun ((μ.rnDeriv ν x).toReal) ≤
      (μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal := by
    filter_upwards [h_ae_le] with x ⟨hx0, hxc⟩
    rw [klFun_apply]
    rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
    · rw [← hx_eq]; simp
    · have hlog : Real.log ((μ.rnDeriv ν x).toReal) ≤ Real.log c :=
        Real.log_le_log hx_pos hxc
      nlinarith
  have hlin : ∫ x, ((μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal) ∂ν =
      Real.log c := by
    have hsub_eq : ∫ x, ((μ.rnDeriv ν x).toReal * Real.log c + 1 -
        (μ.rnDeriv ν x).toReal) ∂ν =
        (∫ x, ((μ.rnDeriv ν x).toReal * Real.log c + 1) ∂ν) -
          ∫ x, (μ.rnDeriv ν x).toReal ∂ν :=
      integral_sub ((hr_int.mul_const (Real.log c)).add (integrable_const 1)) hr_int
    have hadd_eq : ∫ x, ((μ.rnDeriv ν x).toReal * Real.log c + 1) ∂ν =
        (∫ x, (μ.rnDeriv ν x).toReal * Real.log c ∂ν) + ∫ _x : α, (1 : ℝ) ∂ν :=
      integral_add (hr_int.mul_const (Real.log c)) (integrable_const (1 : ℝ))
    have h1 : ∫ _x : α, (1 : ℝ) ∂ν = 1 := by simp [integral_const]
    have hrn : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
      rw [integral_rnDeriv_toReal h_ac, measure_univ, ENNReal.toReal_one]
    rw [hsub_eq, hadd_eq, integral_mul_const, h1, hrn]
    ring
  exact (integral_mono_ae hf_int hg_int hmono).trans_eq hlin

/-- Integral evaluation of `hellingerAffinity` between two finite `withDensity` measures sharing
a common $\sigma$-finite base measure `ξ`. -/
theorem hellingerAffinity_withDensity {α : Type*} [MeasurableSpace α]
    (ξ : Measure α) [SigmaFinite ξ] {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (ξ.withDensity f)] [IsFiniteMeasure (ξ.withDensity g)] :
    hellingerAffinity (ξ.withDensity f) (ξ.withDensity g) =
      ∫ x, Real.sqrt ((f x).toReal * (g x).toReal) ∂ξ := by
  rw [hellingerAffinity_eq_integral_of_ac (withDensity_absolutelyContinuous ξ f)
    (withDensity_absolutelyContinuous ξ g)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ξ hf, Measure.rnDeriv_withDensity ξ hg] with x h1 h2
  rw [h1, h2]

end Helpers

/-! ### Binary memoryless symmetric channels and Bhattacharyya parameter -/

section BMSChannel

variable {Y : Type*} [MeasurableSpace Y]

/-- The **Bhattacharyya parameter** $Z(W) = \int \sqrt{\frac{\mathrm{d}W_0}{\mathrm{d}\xi}
\frac{\mathrm{d}W_1}{\mathrm{d}\xi}} \,\mathrm{d}\xi$ (`hellingerAffinity (W false) (W true)`)
of a binary-input channel `W : Kernel Bool Y` on an arbitrary measurable output alphabet `Y`. -/
def bhattacharyyaParam (W : Kernel Bool Y) : ℝ :=
  hellingerAffinity (W false) (W true)
/-- Definitional unfolding of `bhattacharyyaParam` in terms of `hellingerAffinity`. -/
theorem bhattacharyyaParam_def (W : Kernel Bool Y) :
    bhattacharyyaParam W = hellingerAffinity (W false) (W true) := by rfl
/-- Integral representation of `bhattacharyyaParam W` with respect to any common dominating
$\sigma$-finite reference measure `ξ`. -/
theorem bhattacharyyaParam_eq_integral_of_ac (W : Kernel Bool Y) [IsMarkovKernel W]
    {ξ : Measure Y} [SigmaFinite ξ] (h0 : W false ≪ ξ) (h1 : W true ≪ ξ) :
    bhattacharyyaParam W =
      ∫ y, Real.sqrt (((W false).rnDeriv ξ y).toReal * ((W true).rnDeriv ξ y).toReal) ∂ξ :=
  hellingerAffinity_eq_integral_of_ac h0 h1
/-- The Bhattacharyya parameter `bhattacharyyaParam W` is nonnegative. -/
theorem bhattacharyyaParam_nonneg (W : Kernel Bool Y) : 0 ≤ bhattacharyyaParam W :=
  hellingerAffinity_nonneg (W false) (W true)
/-- The Bhattacharyya parameter `bhattacharyyaParam W` of a Markov channel is at most `1`. -/
theorem bhattacharyyaParam_le_one (W : Kernel Bool Y) [IsMarkovKernel W] :
    bhattacharyyaParam W ≤ 1 :=
  hellingerAffinity_le_one (W false) (W true)

/-- A binary-input channel `W : Kernel Bool Y` is **binary memoryless symmetric (BMS)** if there
exists an involutive measurable automorphism `π : Y ≃ᵐ Y` of the output space such that
`W true = (W false).map π`. -/
def IsBMSChannel (W : Kernel Bool Y) : Prop :=
  ∃ π : Y ≃ᵐ Y, Function.Involutive π ∧ W true = (W false).map π
/-- Definitional unfolding of `IsBMSChannel`. -/
theorem isBMSChannel_def (W : Kernel Bool Y) :
    IsBMSChannel W = (∃ π : Y ≃ᵐ Y, Function.Involutive π ∧ W true = (W false).map π) := by
  rfl
@[simp, grind =]
theorem isBMSChannel_iff (W : Kernel Bool Y) :
    IsBMSChannel W ↔ ∃ π : Y ≃ᵐ Y, Function.Involutive π ∧ W true = (W false).map π := by
  rfl

/-- Applying an involutive BMS output symmetry `π` flips the binary channel input:
`W (!b) = (W b).map π`. -/
theorem bms_apply_not {W : Kernel Bool Y} {π : Y ≃ᵐ Y}
    (hinv : Function.Involutive π) (hW : W true = (W false).map π) (b : Bool) :
    W (!b) = (W b).map π := by
  cases b
  · exact hW
  · rw [hW, Measure.map_map π.measurable π.measurable, hinv.comp_self, Measure.map_id]; rfl

/-- Absolute continuity and `σ`-almost-everywhere Radon–Nikodym bounds of `W false` and
`W true` relative to the symmetric base measure `σ := W false + W true`. -/
theorem base_rnDeriv_ae (W : Kernel Bool Y) [IsMarkovKernel W] :
    let σ := W false + W true
    let f₀ := (W false).rnDeriv σ
    let f₁ := (W true).rnDeriv σ
    (W false ≪ σ ∧ W true ≪ σ) ∧
      (∀ᵐ y ∂σ, f₀ y ≤ 1 ∧ f₁ y ≤ 1 ∧ f₀ y + f₁ y = 1 ∧ f₀ y < ∞ ∧ f₁ y < ∞) ∧
      (∀ᵐ y ∂σ, (f₀ y).toReal ∈ Set.Icc (0 : ℝ) 1 ∧ (f₁ y).toReal ∈ Set.Icc (0 : ℝ) 1 ∧
        (f₀ y).toReal + (f₁ y).toReal = 1) := by
  intro σ f₀ f₁
  have h0_le : W false ≤ σ := Measure.le_add_right le_rfl
  have h1_le : W true ≤ σ := Measure.le_add_left le_rfl
  have h0_ac : W false ≪ σ := Measure.absolutelyContinuous_of_le h0_le
  have h1_ac : W true ≪ σ := Measure.absolutelyContinuous_of_le h1_le
  have hle0 := Measure.rnDeriv_le_one_of_le h0_le
  have hle1 := Measure.rnDeriv_le_one_of_le h1_le
  have hsum : σ.rnDeriv σ =ᵐ[σ] f₀ + f₁ := by
    dsimp only [σ, f₀, f₁]; exact Measure.rnDeriv_add (W false) (W true) σ
  have hself : σ.rnDeriv σ =ᵐ[σ] 1 := Measure.rnDeriv_self σ
  refine ⟨⟨h0_ac, h1_ac⟩, ?_, ?_⟩
  · filter_upwards [hle0, hle1, hsum, hself, Measure.rnDeriv_lt_top (W false) σ,
      Measure.rnDeriv_lt_top (W true) σ] with y hy0 hy1 hs h1 hlt0 hlt1
    exact ⟨hy0, hy1, hs.symm.trans h1, hlt0, hlt1⟩
  · filter_upwards [hle0, hle1, hsum, hself, Measure.rnDeriv_lt_top (W false) σ,
      Measure.rnDeriv_lt_top (W true) σ] with y hy0 hy1 hs h1 hlt0 hlt1
    have h0r : (f₀ y).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy0
    have h1r : (f₁ y).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy1
    have hsr : (f₀ y).toReal + (f₁ y).toReal = 1 := by
      rw [← ENNReal.toReal_add hlt0.ne hlt1.ne]
      have heq : f₀ y + f₁ y = 1 := hs.symm.trans h1
      rw [heq, ENNReal.toReal_one]
    exact ⟨⟨ENNReal.toReal_nonneg, h0r⟩, ⟨ENNReal.toReal_nonneg, h1r⟩, hsr⟩

end BMSChannel

/-! ### Output-equivalence invariance of $Z(W)$ and $I(W)$ -/

section OutputEquiv

/-- Measurable output-isomorphism invariance of `bhattacharyyaParam`. -/
theorem bhattacharyyaParam_eq_of_map_equiv {Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {W₁ : Kernel Bool Y₁} {W₂ : Kernel Bool Y₂}
    [IsMarkovKernel W₁] [IsMarkovKernel W₂] (e : Y₁ ≃ᵐ Y₂)
    (he : ∀ x : Bool, (W₁ x).map e = W₂ x) :
    bhattacharyyaParam W₁ = bhattacharyyaParam W₂ := by
  set σ₁ : Measure Y₁ := W₁ false + W₁ true
  set σ₂ : Measure Y₂ := W₂ false + W₂ true
  have hσ_map : σ₁.map e = σ₂ := by
    dsimp [σ₁, σ₂]; rw [Measure.map_add _ _ e.measurable, he false, he true]
  have h01 : W₁ false ≪ σ₁ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have h11 : W₁ true ≪ σ₁ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set f₀ := (W₁ false).rnDeriv σ₁
  set f₁ := (W₁ true).rnDeriv σ₁
  have hw_map : ∀ b : Bool, (σ₁.withDensity ((W₁ b).rnDeriv σ₁)).map e =
      σ₂.withDensity (fun z ↦ (W₁ b).rnDeriv σ₁ (e.symm z)) := fun b ↦ by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable hs, withDensity_apply' _ (e ⁻¹' s),
      withDensity_apply' _ s, ← hσ_map]
    change ∫⁻ x in e ⁻¹' s, (W₁ b).rnDeriv σ₁ x ∂σ₁ =
      ∫⁻ y in s, ((W₁ b).rnDeriv σ₁ ∘ e.symm) y ∂(σ₁.map e)
    rw [setLIntegral_map hs ((Measure.measurable_rnDeriv _ _).comp e.symm.measurable) e.measurable]
    refine setLIntegral_congr_fun (e.measurable hs) fun y _ ↦ ?_
    simp
  have h02 : W₂ false = σ₂.withDensity (fun z ↦ f₀ (e.symm z)) := by
    rw [← he false, ← Measure.withDensity_rnDeriv_eq (W₁ false) σ₁ h01, hw_map false]
  have h12 : W₂ true = σ₂.withDensity (fun z ↦ f₁ (e.symm z)) := by
    rw [← he true, ← Measure.withDensity_rnDeriv_eq (W₁ true) σ₁ h11, hw_map true]
  have : IsFiniteMeasure (σ₂.withDensity (fun z ↦ f₀ (e.symm z))) := by
    rw [← h02]; infer_instance
  have : IsFiniteMeasure (σ₂.withDensity (fun z ↦ f₁ (e.symm z))) := by
    rw [← h12]; infer_instance
  have hB1 : bhattacharyyaParam W₁ =
      ∫ y, Real.sqrt ((f₀ y).toReal * (f₁ y).toReal) ∂σ₁ :=
    bhattacharyyaParam_eq_integral_of_ac W₁ h01 h11
  have hB2 : bhattacharyyaParam W₂ =
      ∫ z, Real.sqrt ((f₀ (e.symm z)).toReal * (f₁ (e.symm z)).toReal) ∂σ₂ := by
    rw [bhattacharyyaParam_def, h02, h12]
    exact hellingerAffinity_withDensity σ₂ ((Measure.measurable_rnDeriv _ _).comp e.symm.measurable)
      ((Measure.measurable_rnDeriv _ _).comp e.symm.measurable)
  rw [hB1, hB2, ← hσ_map, integral_map e.measurable.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); simp
  · exact (((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp e.symm.measurable).mul
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp
        e.symm.measurable)).sqrt.aestronglyMeasurable

private lemma mutualInfo_compProd_eq_of_map_equiv {Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] (μ : Measure Bool) [IsProbabilityMeasure μ]
    {W₁ : Kernel Bool Y₁} {W₂ : Kernel Bool Y₂} [IsMarkovKernel W₁] [IsMarkovKernel W₂]
    (e : Y₁ ≃ᵐ Y₂) (he : ∀ x : Bool, (W₁ x).map e = W₂ x) :
    mutualInfo (μ ⊗ₘ W₁) = mutualInfo (μ ⊗ₘ W₂) := by
  classical
  set φ : (Bool × Y₁) ≃ᵐ (Bool × Y₂) := MeasurableEquiv.prodCongr (MeasurableEquiv.refl Bool) e
  have hφ_apply : ∀ (a : Bool) (b : Y₁), φ (a, b) = (a, e b) := fun _ _ ↦ rfl
  have hcomp_map : (μ ⊗ₘ W₁).map φ = μ ⊗ₘ W₂ := by
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.map_apply φ.measurable (hs.prod ht), Measure.compProd_apply (hs.prod ht),
      Measure.compProd_apply (φ.measurable (hs.prod ht))]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hpre : Prod.mk x ⁻¹' (⇑φ ⁻¹' (s ×ˢ t)) = if x ∈ s then (e ⁻¹' t) else ∅ := by
      ext y; by_cases hx : x ∈ s <;> simp [hφ_apply, hx]
    have hpre2 : Prod.mk x ⁻¹' (s ×ˢ t) = if x ∈ s then t else ∅ := by
      ext y; by_cases hx : x ∈ s <;> simp [hx]
    rw [hpre, hpre2]
    by_cases hx : x ∈ s
    · simp [hx, ← Measure.map_apply e.measurable ht, he x]
    · simp [hx]
  have hsnd_map : (W₁ ∘ₘ μ).map e = W₂ ∘ₘ μ := by
    refine Measure.ext fun t ht ↦ ?_
    rw [Measure.map_apply e.measurable ht, Measure.bind_apply (e.measurable ht) W₁.aemeasurable,
      Measure.bind_apply ht W₂.aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← he x, Measure.map_apply e.measurable ht]
  have hprod_map : (μ.prod (W₁ ∘ₘ μ)).map φ = μ.prod (W₂ ∘ₘ μ) := by
    change (μ.prod (W₁ ∘ₘ μ)).map (Prod.map id e) = μ.prod (W₂ ∘ₘ μ)
    rw [← Measure.map_prod_map μ (W₁ ∘ₘ μ) measurable_id e.measurable, Measure.map_id, hsnd_map]
  rw [mutualInfo_def, mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
    Measure.fst_compProd, Measure.snd_compProd, ← klDiv_map_equiv φ, hcomp_map, hprod_map]

end OutputEquiv

/-! ### Symmetric capacity, Shannon capacity, and reliability-capacity bounds -/

section SymmetricCapacity

variable {Y : Type*} [MeasurableSpace Y]

/-- The **symmetric capacity** $I(W) = I(\mathrm{Unif}(\mathrm{Bool}), W) / \log 2 \in [0, 1]$ of a
binary-input channel `W : Kernel Bool Y` under the uniform input distribution `uniformBoolMeasure`.
-/
def symmetricCapacity (W : Kernel Bool Y) : ℝ :=
  (mutualInfo (uniformBoolMeasure ⊗ₘ W)).toReal / Real.log 2
/-- Definitional unfolding of `symmetricCapacity`. -/
theorem symmetricCapacity_def (W : Kernel Bool Y) :
    symmetricCapacity W = (mutualInfo (uniformBoolMeasure ⊗ₘ W)).toReal / Real.log 2 := by rfl
/-- The symmetric capacity `symmetricCapacity W` is nonnegative. -/
theorem symmetricCapacity_nonneg (W : Kernel Bool Y) : 0 ≤ symmetricCapacity W :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

/-- Measurable output-isomorphism invariance of `symmetricCapacity`. -/
theorem symmetricCapacity_eq_of_map_equiv {Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {W₁ : Kernel Bool Y₁} {W₂ : Kernel Bool Y₂}
    [IsMarkovKernel W₁] [IsMarkovKernel W₂] (e : Y₁ ≃ᵐ Y₂)
    (he : ∀ x : Bool, (W₁ x).map e = W₂ x) :
    symmetricCapacity W₁ = symmetricCapacity W₂ := by
  rw [symmetricCapacity_def, symmetricCapacity_def,
    mutualInfo_compProd_eq_of_map_equiv uniformBoolMeasure e he]

/-- The **Shannon information capacity** $C(W) = \sup_{\mu} I(\mu, W) / \log 2$ of a binary-input
channel `W : Kernel Bool Y` over all input probability measures `μ : Measure Bool`. -/
def channelInfoCapacity (W : Kernel Bool Y) : ℝ :=
  sSup {r : ℝ | ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧
    r = (mutualInfo (μ ⊗ₘ W)).toReal / Real.log 2}
/-- Definitional unfolding of `channelInfoCapacity`. -/
theorem channelInfoCapacity_def (W : Kernel Bool Y) :
    channelInfoCapacity W = sSup {r : ℝ | ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧
      r = (mutualInfo (μ ⊗ₘ W)).toReal / Real.log 2} := by rfl

/-- Expansion of the pushforward output marginal `W ∘ₘ μ` on `Bool`. -/
theorem bind_bool_eq (μ : Measure Bool) (W : Kernel Bool Y) :
    W ∘ₘ μ = μ {false} • W false + μ {true} • W true := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs W.aemeasurable, lintegral_fintype, Fintype.sum_bool]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma mutualInfo_compProd_le_ofReal_log_two (μ : Measure Bool) [IsProbabilityMeasure μ]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    mutualInfo (μ ⊗ₘ W) ≤ ENNReal.ofReal (Real.log 2) := by
  have hsum_one : μ {false} + μ {true} = 1 := by
    have hu : ({false, true} : Set Bool) = Set.univ := by ext x; cases x <;> simp
    rw [← measure_union (by simp) (measurableSet_singleton true),
      show ({false} : Set Bool) ∪ {true} = Set.univ from hu, measure_univ]
  have hle_top : ∀ b : Bool, μ {b} ≤ 1 := fun b ↦
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hle_ne_top : ∀ b : Bool, μ {b} ≠ ∞ := fun b ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle_top b)
  set ν := W ∘ₘ μ
  have h_eq : mutualInfo (μ ⊗ₘ W) = ∫⁻ x, klDiv (W x) ν ∂μ := by
    rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
      ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    simp only [Kernel.const_apply]
    rfl
  rw [h_eq, lintegral_fintype, Fintype.sum_bool]
  have hterm : ∀ b : Bool, klDiv (W b) ν * μ {b} ≤
      ENNReal.ofReal (Real.negMulLog (μ {b}).toReal) := fun b ↦ by
    rcases eq_or_ne (μ {b}) 0 with hb0 | hb_ne0
    · simp [hb0]
    · set c : ℝ≥0 := ((μ {b}).toNNReal)⁻¹
      have hb_ge : (1 : ℝ≥0) ≤ c := by
        dsimp [c]
        rw [one_le_inv₀ (ENNReal.toNNReal_pos hb_ne0 (hle_ne_top b))]
        exact ENNReal.toNNReal_mono ENNReal.one_ne_top (hle_top b)
      have hle_ν : W b ≤ (c : ℝ≥0∞) • ν := by
        intro s
        have hνs : μ {b} * W b s ≤ ν s := by
          dsimp [ν]; rw [bind_bool_eq]; cases b
          · simp only [add_apply, smul_apply, smul_eq_mul]; exact le_self_add
          · simp only [add_apply, smul_apply, smul_eq_mul]; exact le_add_self
        have hc_eq : (c : ℝ≥0∞) = (μ {b})⁻¹ := by
          dsimp [c]
          rw [ENNReal.coe_inv (ENNReal.toNNReal_pos hb_ne0 (hle_ne_top b)).ne',
            ENNReal.coe_toNNReal (hle_ne_top b)]
        rw [smul_apply, smul_eq_mul, hc_eq]
        calc W b s = (μ {b})⁻¹ * (μ {b} * W b s) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hb_ne0 (hle_ne_top b), one_mul]
          _ ≤ (μ {b})⁻¹ * ν s := mul_le_mul_of_nonneg_left hνs (by positivity)
      have hkl := klDiv_le_ofReal_log_of_le_smul hb_ge hle_ν
      have hcoe : (c : ℝ) = ((μ {b}).toReal)⁻¹ := rfl
      have hmul := mul_le_mul_of_nonneg_right hkl (zero_le (a := μ {b}))
      refine hmul.trans_eq ?_
      rw [hcoe, Real.log_inv]
      conv_lhs => rhs; rw [← ENNReal.ofReal_toReal (hle_ne_top b)]
      rw [mul_comm, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1; rw [Real.negMulLog]; ring
  refine (add_le_add (hterm true) (hterm false)).trans ?_
  have hp0 : 0 ≤ (μ {false}).toReal := ENNReal.toReal_nonneg
  have hp1 : 0 ≤ (μ {true}).toReal := ENNReal.toReal_nonneg
  have hps : (μ {false}).toReal + (μ {true}).toReal = 1 := by
    rw [← ENNReal.toReal_add (hle_ne_top false) (hle_ne_top true), hsum_one, ENNReal.toReal_one]
  rw [add_comm (ENNReal.ofReal (Real.negMulLog (μ {true}).toReal)),
    ← ENNReal.ofReal_add (Real.negMulLog_nonneg hp0 (by linarith))
      (Real.negMulLog_nonneg hp1 (by linarith))]
  exact ENNReal.ofReal_le_ofReal (negMulLog_add_negMulLog_le_log_two hp0 hp1 hps)

private lemma symmetricCapacity_le_one_aux (μ : Measure Bool) [IsProbabilityMeasure μ]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    (mutualInfo (μ ⊗ₘ W)).toReal / Real.log 2 ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_one hlog2]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (mutualInfo_compProd_le_ofReal_log_two μ W)).trans_eq (ENNReal.toReal_ofReal hlog2.le)

/-- The symmetric capacity `symmetricCapacity W` of a Markov channel is at most `1`. -/
theorem symmetricCapacity_le_one (W : Kernel Bool Y) [IsMarkovKernel W] :
    symmetricCapacity W ≤ 1 :=
  symmetricCapacity_le_one_aux uniformBoolMeasure W

/-- `symmetricCapacity W` is at most `channelInfoCapacity W`. -/
theorem symmetricCapacity_le_channelInfoCapacity (W : Kernel Bool Y) [IsMarkovKernel W] :
    symmetricCapacity W ≤ channelInfoCapacity W := by
  rw [symmetricCapacity_def, channelInfoCapacity_def]
  refine le_csSup ?_ ⟨uniformBoolMeasure, inferInstance, rfl⟩
  exact ⟨1, by rintro r ⟨μ, hμ, rfl⟩; exact symmetricCapacity_le_one_aux μ W⟩

/-- For any BMS channel `W`, `symmetricCapacity W` coincides with `channelInfoCapacity W`. -/
theorem IsBMSChannel.symmetricCapacity_eq_channelInfoCapacity {W : Kernel Bool Y}
    [IsMarkovKernel W] (hW : IsBMSChannel W) :
    symmetricCapacity W = channelInfoCapacity W := by
  refine le_antisymm (symmetricCapacity_le_channelInfoCapacity W) ?_
  rw [channelInfoCapacity_def]
  refine csSup_le ⟨symmetricCapacity W, uniformBoolMeasure, inferInstance, rfl⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  rcases hW with ⟨π, hinv, hπ⟩
  let μ' : Measure Bool := μ.map Bool.not
  have hμ'_prob : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable Bool.not).aemeasurable).mpr hμ
  have hmix : (2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • μ' = uniformBoolMeasure := by
    rw [Measure.ext_iff_singleton]
    intro b
    have hb_eq : (Bool.not ⁻¹' ({b} : Set Bool)) = {!b} := by
      ext x; cases x <;> cases b <;> simp
    have hsum1 : μ {b} + μ {!b} = 1 := by
      have hu : ({b, !b} : Set Bool) = Set.univ := by ext x; cases x <;> cases b <;> simp
      have hdisj : Disjoint ({b} : Set Bool) {!b} := by cases b <;> simp
      rw [← measure_union hdisj (measurableSet_singleton _),
        show ({b} : Set Bool) ∪ {!b} = Set.univ from hu, measure_univ]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (measurable_of_countable Bool.not) (measurableSet_singleton b),
      hb_eq, ← mul_add, hsum1, mul_one, uniformBoolMeasure_singleton]
  have hmi_eq : mutualInfo (μ' ⊗ₘ W) = mutualInfo (μ ⊗ₘ W) := by
    set φ : (Bool × Y) ≃ᵐ (Bool × Y) := MeasurableEquiv.prodCongr boolNotMeasEquiv π
    have hφ_apply : ∀ (a : Bool) (b : Y), φ (a, b) = (!a, π b) := fun _ _ ↦ rfl
    have hcomp_map : (μ ⊗ₘ W).map φ = μ' ⊗ₘ W := by
      refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
      rw [Measure.map_apply φ.measurable (hs.prod ht),
        Measure.compProd_apply (φ.measurable (hs.prod ht)),
        Measure.compProd_apply (hs.prod ht)]
      dsimp only [μ']
      rw [lintegral_map (measurable_of_countable (α := Bool) _)
        (measurable_of_countable (α := Bool) _)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      classical
      dsimp only
      have h1 : Prod.mk x ⁻¹' (⇑φ ⁻¹' (s ×ˢ t)) = if (!x) ∈ s then (π ⁻¹' t) else ∅ := by
        ext y; by_cases hx : (!x) ∈ s <;> simp [hφ_apply, hx]
      have h2 : Prod.mk (!x) ⁻¹' (s ×ˢ t) = if (!x) ∈ s then t else ∅ := by
        ext y; by_cases hx : (!x) ∈ s <;> simp [hx]
      rw [h1, h2]
      by_cases hx : (!x) ∈ s
      · simp [hx, ← Measure.map_apply π.measurable ht, bms_apply_not hinv hπ x]
      · simp [hx]
    have hsnd_map : (W ∘ₘ μ).map π = W ∘ₘ μ' := by
      refine Measure.ext fun t ht ↦ ?_
      rw [Measure.map_apply π.measurable ht, Measure.bind_apply (π.measurable ht) W.aemeasurable,
        Measure.bind_apply ht W.aemeasurable]
      dsimp only [μ']
      rw [lintegral_map (measurable_of_countable (α := Bool) _)
        (measurable_of_countable (α := Bool) _)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [bms_apply_not hinv hπ x, Measure.map_apply π.measurable ht]
    have hprod_map : (μ.prod (W ∘ₘ μ)).map φ = μ'.prod (W ∘ₘ μ') := by
      have hμ_map : μ.map boolNotMeasEquiv = μ' := rfl
      change (μ.prod (W ∘ₘ μ)).map (Prod.map boolNotMeasEquiv π) = μ'.prod (W ∘ₘ μ')
      rw [← Measure.map_prod_map μ (W ∘ₘ μ) boolNotMeasEquiv.measurable π.measurable,
        hsnd_map, hμ_map]
    symm
    rw [mutualInfo_def, mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
      Measure.fst_compProd, Measure.snd_compProd, ← klDiv_map_equiv φ, hcomp_map, hprod_map]
  set νu := W ∘ₘ uniformBoolMeasure
  have h1 : mutualInfo (μ ⊗ₘ W) ≤ ∫⁻ x, klDiv (W x) νu ∂μ := by
    calc mutualInfo (μ ⊗ₘ W)
        ≤ klDiv (μ ⊗ₘ W) ((μ ⊗ₘ W).fst.prod νu) := mutualInfo_le_klDiv_fst_prod (μ ⊗ₘ W) νu
      _ = ∫⁻ x, klDiv (W x) νu ∂μ := by
          rw [Measure.fst_compProd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
          simp only [Kernel.const_apply]
  have h2 : mutualInfo (μ' ⊗ₘ W) ≤ ∫⁻ x, klDiv (W x) νu ∂μ' := by
    calc mutualInfo (μ' ⊗ₘ W)
        ≤ klDiv (μ' ⊗ₘ W) ((μ' ⊗ₘ W).fst.prod νu) := mutualInfo_le_klDiv_fst_prod (μ' ⊗ₘ W) νu
      _ = ∫⁻ x, klDiv (W x) νu ∂μ' := by
          rw [Measure.fst_compProd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
          simp only [Kernel.const_apply]
  have hconc : mutualInfo (μ ⊗ₘ W) ≤ mutualInfo (uniformBoolMeasure ⊗ₘ W) := by
    have hsum_le : (2⁻¹ : ℝ≥0∞) * mutualInfo (μ ⊗ₘ W) + (2⁻¹ : ℝ≥0∞) * mutualInfo (μ' ⊗ₘ W) ≤
        (2⁻¹ : ℝ≥0∞) * (∫⁻ x, klDiv (W x) νu ∂μ) +
          (2⁻¹ : ℝ≥0∞) * (∫⁻ x, klDiv (W x) νu ∂μ') :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hlhs : (2⁻¹ : ℝ≥0∞) * mutualInfo (μ ⊗ₘ W) + (2⁻¹ : ℝ≥0∞) * mutualInfo (μ' ⊗ₘ W) =
        mutualInfo (μ ⊗ₘ W) := by
      rw [hmi_eq, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    have hrhs : (2⁻¹ : ℝ≥0∞) * (∫⁻ x, klDiv (W x) νu ∂μ) +
        (2⁻¹ : ℝ≥0∞) * (∫⁻ x, klDiv (W x) νu ∂μ') =
        mutualInfo (uniformBoolMeasure ⊗ₘ W) := by
      calc (2⁻¹ : ℝ≥0∞) * (∫⁻ x, klDiv (W x) νu ∂μ) +
            (2⁻¹ : ℝ≥0∞) * (∫⁻ x, klDiv (W x) νu ∂μ')
          = (∫⁻ x, klDiv (W x) νu ∂((2⁻¹ : ℝ≥0∞) • μ)) +
              (∫⁻ x, klDiv (W x) νu ∂((2⁻¹ : ℝ≥0∞) • μ')) := by
              rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
        _ = ∫⁻ x, klDiv (W x) νu ∂uniformBoolMeasure := by
            rw [← lintegral_add_measure, hmix]
        _ = klDiv (uniformBoolMeasure ⊗ₘ W) (uniformBoolMeasure ⊗ₘ Kernel.const Bool νu) := by
            rw [TauCeti.klDiv_compProd_right]
            simp only [Kernel.const_apply]
        _ = klDiv (uniformBoolMeasure ⊗ₘ W) (uniformBoolMeasure.prod νu) := by
            rw [Measure.compProd_const]
        _ = klDiv (uniformBoolMeasure ⊗ₘ W)
              ((uniformBoolMeasure ⊗ₘ W).fst.prod (uniformBoolMeasure ⊗ₘ W).snd) := by
            rw [Measure.fst_compProd uniformBoolMeasure W,
              Measure.snd_compProd uniformBoolMeasure W]
        _ = mutualInfo (uniformBoolMeasure ⊗ₘ W) := (mutualInfo_def _).symm
    exact hlhs ▸ hrhs ▸ hsum_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [symmetricCapacity_def]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (mutualInfo_compProd_le_ofReal_log_two uniformBoolMeasure W)) hconc) hlog2.le

/-- Expansion of the uniform output marginal `W ∘ₘ uniformBoolMeasure` as
`(W false + W true).withDensity (fun _ ↦ 2⁻¹)`. -/
theorem uniform_bind_eq (W : Kernel Bool Y) :
    W ∘ₘ uniformBoolMeasure = (W false + W true).withDensity (fun _ ↦ 2⁻¹) := by
  rw [bind_bool_eq, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    withDensity_const, smul_add]

end SymmetricCapacity

end Papers.arxiv_2012_13378

end
