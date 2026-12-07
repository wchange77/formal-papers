module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Wang, Chengchang Liu, John C. S. Lui,
   "On the Convergence of Stochastic Low-Rank Adaptation", arXiv:2607.21975 (v1),
   https://arxiv.org/abs/2607.21975v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_21975.FactorGeometry
public import Papers.arxiv_2607_21975.StochasticProduct

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Plain LoRA-SGD Divergence Under Heavy-Tailed Finite-Variance Noise

Formalization of the plain stochastic gradient descent iteration for Low-Rank Adaptation (LoRA) and
its failure to converge in expectation under smoothness, lower boundedness, and bounded oracle
variance alone, from Ru Wang, Chengchang Liu, and John C. S. Lui, *On the Convergence of
Stochastic Low-Rank Adaptation* (`arXiv:2607.21975v1`), proved under standard Lean axioms.

## Main declarations

* `plainLoraSgdIterate`: plain LoRA-SGD update sequence
  `V_{t+1} = V_t - η_t G(V_t; ξ_t)` for an arbitrary adapted stepsize rule
  `η : (t : ℕ) → (Fin t → Ξ) → ℝ`.
* `hardDensity`, `hardMeasure`, `instIsProbabilityMeasureHardMeasure`: the symmetric heavy-tailed
  probability distribution `p(z) = 3 / (2 (1 + |z|)^4)` on `ℝ`.
* `integral_id_hardMeasure`, `integral_sq_hardMeasure`,
  `lintegral_rpow_abs_tail_hardMeasure_eq_top`: zero mean, unit variance, and infinite tail
  `q`-th moments (`q ≥ 3`) of `hardMeasure`.
* `hardLoss`, `hardGradF`, `hardGradStoch`, `hardV0`, `hasLipschitzGrad_hardLoss`,
  `hardLoss_nonneg`, `integral_hardGradStoch_eq`, `integral_norm_hardGradStoch_sub_sq_le`:
  the scalar `1 × 1` rank-`1` quadratic instance and verification of smoothness (`ρ = 1`),
  nonnegativity (`f_⋆ = 0`), unbiasedness, and unit-variance (`σ = 1`) assumptions.
* `plain_lora_sgd_hard_instance_diverges`: for every measurable positive adapted stepsize rule and
  every step `t ≥ 1`, both `𝔼[J(V_t)] = +∞` and `𝔼‖∇ J(V_t)‖ = +∞`.

## Source correspondence

From `main.tex` (`arXiv:2607.21975v1`):

* Section `\label{sec:stochastic}`, Equation `\label{eq:plain-lora-sgd}`:
  `plainLoraSgdIterate`, `plainLoraSgdIterate_zero`, `plainLoraSgdIterate_succ`.
* Section `\label{sec:stochastic}`, Proposition `\label{prop:plain-lora-sgd-hard-instance}`,
  Equation `\label{eq:plain-sgd-hard-conclusion}`, and Appendix `\label{app:stochastic}`,
  Equation `\label{eq:plain-sgd-scalar-recurrence}`:
  `hardDensity`, `hardMeasure`, `instIsProbabilityMeasureHardMeasure`, `integral_id_hardMeasure`,
  `integral_sq_hardMeasure`, `lintegral_rpow_abs_tail_hardMeasure_eq_top`, `hardLoss`, `hardGradF`,
  `hardGradStoch`, `hardV0`, `hasLipschitzGrad_hardLoss`, `hardLoss_nonneg`,
  `integral_hardGradStoch_eq`, `integral_norm_hardGradStoch_sub_sq_le`,
  `plain_lora_sgd_hard_instance_diverges`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_21975

/-! ### Plain LoRA-SGD Iteration -/

section PlainLoRASGD

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Plain LoRA-SGD iterate sequence `V_{t+1} = V_t - η_t G(V_t; ξ_t)` with an adapted stepsize
rule `η : (t : ℕ) → (Fin t → Ξ) → ℝ` depending only on the past samples
`(ω 0, …, ω (t - 1))`. -/
def plainLoraSgdIterate (η : (t : ℕ) → (Fin t → Ξ) → ℝ)
    (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) : ℕ → (ℕ → Ξ) → Matrix (m ⊕ n) r ℝ
  | 0, _ => V₀
  | t + 1, ω =>
      plainLoraSgdIterate η gradStoch V₀ t ω -
        η t (pastSamples t ω) •
          factorStochGrad gradStoch (plainLoraSgdIterate η gradStoch V₀ t ω) (ω t)

/-- Initial iterate of plain LoRA-SGD (`V_0`). -/
@[simp]
theorem plainLoraSgdIterate_zero (η : (t : ℕ) → (Fin t → Ξ) → ℝ)
    (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (ω : ℕ → Ξ) :
    plainLoraSgdIterate η gradStoch V₀ 0 ω = V₀ :=
  rfl

/-- One-step recursion for plain LoRA-SGD (`V_{t+1}`). -/
@[simp]
theorem plainLoraSgdIterate_succ (η : (t : ℕ) → (Fin t → Ξ) → ℝ)
    (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (t : ℕ) (ω : ℕ → Ξ) :
    plainLoraSgdIterate η gradStoch V₀ (t + 1) ω =
      plainLoraSgdIterate η gradStoch V₀ t ω -
        η t (pastSamples t ω) •
          factorStochGrad gradStoch (plainLoraSgdIterate η gradStoch V₀ t ω) (ω t) :=
  rfl

end PlainLoRASGD

/-! ### Heavy-Tailed Symmetric Noise Distribution -/

section HardDistribution

/-- Symmetric heavy-tailed probability density `p(z) = 3 / (2 (1 + |z|) ^ 4)` on `ℝ`. -/
def hardDensity (z : ℝ) : ℝ :=
  3 / (2 * (1 + |z|) ^ 4)

/-- Defining formula for `hardDensity`. -/
theorem hardDensity_def (z : ℝ) :
    hardDensity z = 3 / (2 * (1 + |z|) ^ 4) :=
  rfl

/-- Strict positivity of `hardDensity` everywhere on `ℝ`. -/
theorem hardDensity_pos (z : ℝ) : 0 < hardDensity z := by
  rw [hardDensity_def]
  have h1 : 0 < 1 + |z| := by linarith [abs_nonneg z]
  positivity

/-- Nonnegativity of `hardDensity` everywhere on `ℝ`. -/
theorem hardDensity_nonneg (z : ℝ) : 0 ≤ hardDensity z :=
  (hardDensity_pos z).le

/-- Even symmetry `p(-z) = p(z)` of `hardDensity`. -/
@[simp]
theorem hardDensity_neg (z : ℝ) : hardDensity (-z) = hardDensity z := by
  simp [hardDensity_def]

/-- Continuity of `hardDensity` on `ℝ`. -/
theorem continuous_hardDensity : Continuous hardDensity := by
  unfold hardDensity
  refine continuous_const.div ?_ fun z ↦ ?_
  · fun_prop
  · have h1 : 0 < 1 + |z| := by linarith [abs_nonneg z]
    positivity

/-- Borel measurability of `hardDensity` on `ℝ`. -/
@[fun_prop]
theorem measurable_hardDensity : Measurable hardDensity :=
  continuous_hardDensity.measurable

/-- Probability measure on `ℝ` with Lebesgue density `hardDensity`. -/
def hardMeasure : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (hardDensity z))

/-- Defining formula for `hardMeasure`. -/
theorem hardMeasure_def :
    hardMeasure = volume.withDensity (fun z ↦ ENNReal.ofReal (hardDensity z)) :=
  rfl

private theorem aemeasurable_ofReal_hardDensity :
    AEMeasurable (fun z ↦ ENNReal.ofReal (hardDensity z)) volume :=
  (ENNReal.measurable_ofReal.comp measurable_hardDensity).aemeasurable

private theorem integral_withDensity_hardMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ z, g z ∂hardMeasure = ∫ z, hardDensity z • g z ∂volume := by
  let fNN : ℝ → ℝ≥0 := fun z ↦ Real.toNNReal (hardDensity z)
  have hfNN : Measurable fNN := measurable_hardDensity.real_toNNReal
  have heq : hardMeasure = volume.withDensity (fun z ↦ (fNN z : ℝ≥0∞)) := rfl
  rw [heq, integral_withDensity_eq_integral_smul hfNN g]
  congr 1 with z
  simp [fNN, NNReal.smul_def, Real.coe_toNNReal _ (hardDensity_nonneg z)]

private theorem integrableOn_Iio_neg_iff (g : ℝ → ℝ) :
    IntegrableOn g (Iio 0) ↔ IntegrableOn (fun z ↦ g (-z)) (Ioi 0) := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' (Iio 0) = Ioi 0 := by
    ext z
    simp
  have hiff := hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
    (s := Iio 0) (f := g)
  rw [hpre] at hiff
  exact hiff.symm

private theorem integral_Iio_eq_integral_Ioi_neg (g : ℝ → ℝ) :
    ∫ z in Iio (0 : ℝ), g z = ∫ z in Ioi (0 : ℝ), g (-z) := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' (Iio 0) = Ioi 0 := by
    ext z
    simp
  have heq := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iio 0)
  rw [hpre] at heq
  exact heq.symm

private theorem integrable_of_integrableOn_Ioi_of_neg {g : ℝ → ℝ}
    (hneg : (∀ z, g (-z) = g z) ∨ (∀ z, g (-z) = -g z)) (hIoi : IntegrableOn g (Ioi 0)) :
    Integrable g volume := by
  have hIio : IntegrableOn g (Iio 0) := by
    rw [integrableOn_Iio_neg_iff]
    rcases hneg with he | ho
    · exact hIoi.congr_fun (fun z _ ↦ (he z).symm) measurableSet_Ioi
    · exact hIoi.neg.congr_fun (fun z _ ↦ by simp [ho z]) measurableSet_Ioi
  have hunion : IntegrableOn g (Iio 0 ∪ Ioi 0) := hIio.union hIoi
  have hae : Iio (0 : ℝ) ∪ Ioi 0 =ᵐ[volume] univ := by
    rw [Iio_union_Ioi]
    exact ae_eq_univ.2 (by simp [measure_singleton])
  rwa [← integrableOn_univ, ← integrableOn_congr_set_ae hae]

private theorem integral_eq_add_Iio_Ioi {g : ℝ → ℝ} (hint : Integrable g volume) :
    ∫ z, g z = (∫ z in Iio (0 : ℝ), g z) + ∫ z in Ioi (0 : ℝ), g z := by
  have hae : Iio (0 : ℝ) ∪ Ioi 0 =ᵐ[volume] univ := by
    rw [Iio_union_Ioi]
    exact ae_eq_univ.2 (by simp [measure_singleton])
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]

private theorem hasDerivAt_inv_one_add_pow (k : ℕ) (hk : 1 ≤ k) {z : ℝ} (hz : -1 < z) :
    HasDerivAt (fun x : ℝ ↦ ((1 + x) ^ k)⁻¹) (-(k : ℝ) / (1 + z) ^ (k + 1)) z := by
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ k) ((k : ℝ) * (1 + z) ^ (k - 1)) z := by
    induction k, hk using Nat.le_induction with
    | base =>
        simpa using (hasDerivAt_id z).const_add 1
    | succ m hm ih =>
        have hmul : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ m * (1 + x))
            ((m : ℝ) * (1 + z) ^ (m - 1) * (1 + z) + (1 + z) ^ m * 1) z :=
          ih.mul ((hasDerivAt_id z).const_add 1)
        have hfun : (fun x : ℝ ↦ (1 + x) ^ m * (1 + x)) = fun x ↦ (1 + x) ^ (m + 1) := by
          ext x
          rw [pow_succ]
        rw [hfun] at hmul
        refine hmul.congr_deriv ?_
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
        simp only [Nat.add_sub_cancel]
        push_cast
        rw [pow_succ]
        ring
  have hne : (1 + z) ^ k ≠ 0 := pow_ne_zero k (by linarith)
  have hinv := hpow.inv hne
  refine hinv.congr_deriv ?_
  have hbase : 1 + z ≠ 0 := by linarith
  calc
    -((k : ℝ) * (1 + z) ^ (k - 1)) / ((1 + z) ^ k) ^ 2
      = -((k : ℝ) * (1 + z) ^ (k - 1)) / ((1 + z) ^ (k + 1) * (1 + z) ^ (k - 1)) := by
          congr 1
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
    _ = -(k : ℝ) / (1 + z) ^ (k + 1) := by
          rw [neg_div, neg_div]
          congr 1
          exact mul_div_mul_right _ _ (pow_ne_zero _ hbase)

private theorem tendsto_inv_one_add_pow_atTop (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun z : ℝ ↦ ((1 + z) ^ k)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ 1 + z) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have h2 : Tendsto (fun z : ℝ ↦ (1 + z) ^ k) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp h1
  exact tendsto_inv_atTop_zero.comp h2

private theorem integrableOn_hardDensity_Ioi : IntegrableOn hardDensity (Ioi 0) := by
  let F : ℝ → ℝ := fun z ↦ -(1 / 2 : ℝ) * ((1 + z) ^ 3)⁻¹
  refine integrableOn_Ioi_deriv_of_nonneg' (g := F) (l := 0) (fun z hz ↦ ?_)
    (fun z _ ↦ hardDensity_nonneg z) ?_
  · have hz0 : 0 ≤ z := mem_Ici.mp hz
    have hpos : -1 < z := by linarith
    have hd := (hasDerivAt_inv_one_add_pow 3 (by omega) hpos).const_mul (-(1 / 2 : ℝ))
    refine hd.congr_deriv ?_
    rw [hardDensity_def, abs_of_nonneg hz0]
    have hne : (1 + z) ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
    field_simp
    ring
  · simpa [F] using (tendsto_inv_one_add_pow_atTop 3 (by omega)).const_mul (-(1 / 2 : ℝ))

private theorem integral_hardDensity_Ioi : ∫ z in Ioi (0 : ℝ), hardDensity z = 1 / 2 := by
  let F : ℝ → ℝ := fun z ↦ -(1 / 2 : ℝ) * ((1 + z) ^ 3)⁻¹
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg' (g := F) (g' := hardDensity) (l := 0)
    (fun z hz ↦ by
      have hz0 : 0 ≤ z := mem_Ici.mp hz
      have hpos : -1 < z := by linarith
      have hd := (hasDerivAt_inv_one_add_pow 3 (by omega) hpos).const_mul (-(1 / 2 : ℝ))
      refine hd.congr_deriv ?_
      rw [hardDensity_def, abs_of_nonneg hz0]
      have hne : (1 + z) ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
      field_simp
      ring)
    (fun z _ ↦ hardDensity_nonneg z)
    (by simpa [F] using (tendsto_inv_one_add_pow_atTop 3 (by omega)).const_mul (-(1 / 2 : ℝ)))
  rw [heq]
  norm_num [F]

private theorem integrable_hardDensity : Integrable hardDensity volume :=
  integrable_of_integrableOn_Ioi_of_neg (Or.inl hardDensity_neg)
    integrableOn_hardDensity_Ioi

private theorem integral_hardDensity_eq_one : ∫ z, hardDensity z = 1 := by
  rw [integral_eq_add_Iio_Ioi integrable_hardDensity, integral_Iio_eq_integral_Ioi_neg]
  simp only [hardDensity_neg, integral_hardDensity_Ioi]
  norm_num

/-- Total Lebesgue integral of `hardDensity` equals `1`. -/
theorem lintegral_hardDensity_eq_one :
    ∫⁻ z, ENNReal.ofReal (hardDensity z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_hardDensity
      (ae_of_all _ hardDensity_nonneg),
    integral_hardDensity_eq_one, ENNReal.ofReal_one]

/-- `hardMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureHardMeasure : IsProbabilityMeasure hardMeasure where
  measure_univ := by
    rw [hardMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_hardDensity_eq_one]

/-- The heavy-tailed noise distribution `hardMeasure` has zero mean (`𝔼[ξ] = 0`). -/
theorem integral_id_hardMeasure : ∫ z, z ∂hardMeasure = 0 := by
  rw [integral_withDensity_hardMeasure]
  let g : ℝ → ℝ := fun z ↦ hardDensity z * z
  have hIoi : IntegrableOn g (Ioi 0) := by
    let F : ℝ → ℝ := fun z ↦ -(3 / 4 : ℝ) * ((1 + z) ^ 2)⁻¹ + (1 / 2 : ℝ) * ((1 + z) ^ 3)⁻¹
    refine integrableOn_Ioi_deriv_of_nonneg' (g := F) (l := 0) (fun z hz ↦ ?_)
      (fun z hz ↦ mul_nonneg (hardDensity_nonneg z) (mem_Ioi.mp hz).le) ?_
    · have hz0 : 0 ≤ z := mem_Ici.mp hz
      have hpos : -1 < z := by linarith
      have hd1 := (hasDerivAt_inv_one_add_pow 2 (by omega) hpos).const_mul (-(3 / 4 : ℝ))
      have hd2 := (hasDerivAt_inv_one_add_pow 3 (by omega) hpos).const_mul (1 / 2 : ℝ)
      refine (hd1.add hd2).congr_deriv ?_
      dsimp only [g]
      rw [hardDensity_def, abs_of_nonneg hz0]
      have hne : 1 + z ≠ 0 := by linarith
      field_simp
      ring
    · have ht1 := (tendsto_inv_one_add_pow_atTop 2 (by omega)).const_mul (-(3 / 4 : ℝ))
      have ht2 := (tendsto_inv_one_add_pow_atTop 3 (by omega)).const_mul (1 / 2 : ℝ)
      simpa [F] using ht1.add ht2
  have hodd : ∀ z, g (-z) = -g z := fun z ↦ by
    dsimp only [g]
    rw [hardDensity_neg]
    ring
  have hint : Integrable g volume :=
    integrable_of_integrableOn_Ioi_of_neg (Or.inr hodd) hIoi
  have heq : (fun z ↦ hardDensity z • z) = g := by
    ext z
    simp [g]
  rw [heq, integral_eq_add_Iio_Ioi hint, integral_Iio_eq_integral_Ioi_neg]
  simp_rw [hodd]
  rw [integral_neg]
  ring

/-- The heavy-tailed noise distribution `hardMeasure` has unit variance (`𝔼[ξ^2] = 1`). -/
theorem integral_sq_hardMeasure : ∫ z, z ^ 2 ∂hardMeasure = 1 := by
  rw [integral_withDensity_hardMeasure]
  let g : ℝ → ℝ := fun z ↦ hardDensity z * z ^ 2
  let F : ℝ → ℝ := fun z ↦
    -(3 / 2 : ℝ) * ((1 + z) ^ 1)⁻¹ + (3 / 2 : ℝ) * ((1 + z) ^ 2)⁻¹ -
      (1 / 2 : ℝ) * ((1 + z) ^ 3)⁻¹
  have hderiv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt F (g z) z := by
    intro z hz
    have hz0 : 0 ≤ z := mem_Ici.mp hz
    have hpos : -1 < z := by linarith
    have hd1 := (hasDerivAt_inv_one_add_pow 1 (by omega) hpos).const_mul (-(3 / 2 : ℝ))
    have hd2 := (hasDerivAt_inv_one_add_pow 2 (by omega) hpos).const_mul (3 / 2 : ℝ)
    have hd3 := (hasDerivAt_inv_one_add_pow 3 (by omega) hpos).const_mul (1 / 2 : ℝ)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    dsimp only [g]
    rw [hardDensity_def, abs_of_nonneg hz0]
    have hne : 1 + z ≠ 0 := by linarith
    field_simp
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht1 := (tendsto_inv_one_add_pow_atTop 1 (by omega)).const_mul (-(3 / 2 : ℝ))
    have ht2 := (tendsto_inv_one_add_pow_atTop 2 (by omega)).const_mul (3 / 2 : ℝ)
    have ht3 := (tendsto_inv_one_add_pow_atTop 3 (by omega)).const_mul (1 / 2 : ℝ)
    simpa [F] using (ht1.add ht2).sub ht3
  have hIoi_int : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun z _ ↦ mul_nonneg (hardDensity_nonneg z) (sq_nonneg z)) htend
  have hIoi_val : ∫ z in Ioi (0 : ℝ), g z = 1 / 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun z _ ↦ mul_nonneg (hardDensity_nonneg z) (sq_nonneg z)) htend]
    norm_num [F]
  have heven : ∀ z, g (-z) = g z := fun z ↦ by
    dsimp only [g]
    rw [hardDensity_neg, neg_sq]
  have hint : Integrable g volume :=
    integrable_of_integrableOn_Ioi_of_neg (Or.inl heven) hIoi_int
  have heq : (fun z ↦ hardDensity z • z ^ 2) = g := by
    ext z
    simp [g]
  rw [heq, integral_eq_add_Iio_Ioi hint, integral_Iio_eq_integral_Ioi_neg]
  simp_rw [heven, hIoi_val]
  norm_num

/-- Every bounded-complement tail `{z : ℝ | R ≤ |z|}` of `hardMeasure` has infinite `q`-th absolute
moment for all `3 ≤ q`. -/
theorem lintegral_rpow_abs_tail_hardMeasure_eq_top {q : ℝ} (hq : 3 ≤ q) (R : ℝ) :
    ∫⁻ z in {z : ℝ | R ≤ |z|}, ENNReal.ofReal (|z| ^ q) ∂hardMeasure = ⊤ := by
  let M : ℝ := max 1 R
  have hM1 : 1 ≤ M := le_max_left 1 R
  have hMR : R ≤ M := le_max_right 1 R
  have hsub : Ioi M ⊆ {z : ℝ | R ≤ |z|} := by
    intro z hz
    have hz1 : 1 < z := lt_of_le_of_lt hM1 (mem_Ioi.mp hz)
    have hzR : R ≤ z := le_trans hMR (mem_Ioi.mp hz).le
    rw [mem_ofPred_eq, abs_of_pos (by linarith)]
    exact hzR
  have hmono1 :
      ∫⁻ z in Ioi M, ENNReal.ofReal (|z| ^ q) ∂hardMeasure ≤
        ∫⁻ z in {z : ℝ | R ≤ |z|}, ENNReal.ofReal (|z| ^ q) ∂hardMeasure :=
    lintegral_mono_set hsub
  suffices hIoiM : ∫⁻ z in Ioi M, ENNReal.ofReal (|z| ^ q) ∂hardMeasure = ⊤ by
    rw [hIoiM] at hmono1
    exact top_unique hmono1
  have h1 : (fun z : ℝ ↦ ENNReal.ofReal (|z| ^ q)) = ENNReal.ofReal ∘ fun z ↦ ‖z‖ ^ q := by
    ext z
    simp [Real.norm_eq_abs]
  have h2 : (fun z : ℝ ↦ ENNReal.ofReal (hardDensity z)) = ENNReal.ofReal ∘ hardDensity := rfl
  rw [hardMeasure_def, restrict_withDensity measurableSet_Ioi, h1, h2,
    lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi M))
      (ENNReal.measurable_ofReal.comp measurable_hardDensity)
      (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const q))]
  let I : ℕ → Set ℝ := fun k ↦ Ioc ((2 : ℝ) ^ (k + 1) * M) ((2 : ℝ) ^ (k + 2) * M)
  have hI_meas : ∀ k, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioc
  have hI_sub : ∀ k, I k ⊆ Ioi M := by
    intro k z hz
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hMpos : 0 < M := by linarith
    have hlt : M < (2 : ℝ) ^ (k + 1) * M := by nlinarith
    exact mem_Ioi.mpr (lt_trans hlt (mem_Ioc.mp hz).1)
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro a b hab
    wlog hlt : a < b generalizing a b with H
    · exact (H hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
    refine disjoint_left.mpr fun z hza hzb ↦ ?_
    have hle : a + 2 ≤ b + 1 := by omega
    have hpow : (2 : ℝ) ^ (a + 2) ≤ (2 : ℝ) ^ (b + 1) :=
      pow_le_pow_right₀ (by norm_num) hle
    have hMpos : 0 < M := by linarith
    have hbd : (2 : ℝ) ^ (a + 2) * M ≤ (2 : ℝ) ^ (b + 1) * M :=
      mul_le_mul_of_nonneg_right hpow hMpos.le
    linarith [(mem_Ioc.mp hza).2, (mem_Ioc.mp hzb).1]
  have hblock : ∀ k : ℕ,
      ENNReal.ofReal (3 / 64 : ℝ) ≤
        ∫⁻ z in I k,
          ((fun x ↦ ENNReal.ofReal (hardDensity x)) *
            fun x ↦ ENNReal.ofReal (|x| ^ q)) z ∂volume := by
    intro k
    have hconst :
        ∫⁻ _ in I k, ENNReal.ofReal (3 / (64 * (2 : ℝ) ^ (k + 1) * M)) ∂volume ≤
          ∫⁻ z in I k,
            ((fun x ↦ ENNReal.ofReal (hardDensity x)) *
              fun x ↦ ENNReal.ofReal (|x| ^ q)) z ∂volume := by
      refine setLIntegral_mono' (hI_meas k) fun z hz ↦ ?_
      rcases mem_Ioc.mp hz with ⟨hz_lo, hz_hi⟩
      have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hMpos : 0 < M := by linarith
      have hz1 : 1 ≤ z := by nlinarith
      have hzpos : 0 < z := by linarith
      have habs_z : |z| = z := abs_of_pos hzpos
      have hrpow : z ^ 3 ≤ |z| ^ q := by
        rw [habs_z, ← Real.rpow_natCast z 3]
        exact Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num; exact hq)
      have h1z : (1 + z) ^ 4 ≤ 16 * z ^ 4 := by
        have : 1 + z ≤ 2 * z := by linarith
        calc
          (1 + z) ^ 4 ≤ (2 * z) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
          _ = 16 * z ^ 4 := by ring
      have hdens_ge : 3 / (32 * z ^ 4) ≤ hardDensity z := by
        rw [hardDensity_def]
        have hden1 : 0 < 32 * z ^ 4 := by positivity
        have hden2 : 0 < 2 * (1 + |z|) ^ 4 := by positivity
        rw [div_le_div_iff₀ hden1 hden2, habs_z]
        nlinarith
      have hprod_ge : 3 / (64 * (2 : ℝ) ^ (k + 1) * M) ≤ hardDensity z * |z| ^ q := by
        have h1 : 3 / (32 * z) ≤ hardDensity z * |z| ^ q := by
          calc
            3 / (32 * z) = (3 / (32 * z ^ 4)) * z ^ 3 := by
              have hzne : z ≠ 0 := hzpos.ne'
              field_simp
            _ ≤ hardDensity z * |z| ^ q :=
              mul_le_mul hdens_ge hrpow (by positivity) (hardDensity_nonneg z)
        have h2 : 3 / (64 * (2 : ℝ) ^ (k + 1) * M) ≤ 3 / (32 * z) := by
          have hz_le : z ≤ 2 * ((2 : ℝ) ^ (k + 1) * M) := by
            calc
              z ≤ (2 : ℝ) ^ (k + 2) * M := hz_hi
              _ = 2 * ((2 : ℝ) ^ (k + 1) * M) := by ring
          have hden_pos : 0 < 32 * z := by positivity
          have hden_le : 32 * z ≤ 64 * (2 : ℝ) ^ (k + 1) * M := by linarith
          exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
        exact h2.trans h1
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hardDensity_nonneg z)]
      exact ENNReal.ofReal_le_ofReal hprod_ge
    rw [setLIntegral_const, Real.volume_Ioc] at hconst
    have hdiff :
        (2 : ℝ) ^ (k + 2) * M - (2 : ℝ) ^ (k + 1) * M = (2 : ℝ) ^ (k + 1) * M := by ring
    rw [hdiff, ← ENNReal.ofReal_mul (by positivity)] at hconst
    have hprod_eq :
        3 / (64 * (2 : ℝ) ^ (k + 1) * M) * ((2 : ℝ) ^ (k + 1) * M) = 3 / 64 := by
      have hne : (2 : ℝ) ^ (k + 1) * M ≠ 0 := by positivity
      field_simp
    rwa [hprod_eq] at hconst
  have hsum_le :
      (∑' k : ℕ, ENNReal.ofReal (3 / 64 : ℝ)) ≤
        ∫⁻ z in Ioi M,
          ((fun x ↦ ENNReal.ofReal (hardDensity x)) *
            fun x ↦ ENNReal.ofReal (|x| ^ q)) z ∂volume := by
    have hunion :
        ∫⁻ z in ⋃ k : ℕ, I k,
          ((fun x ↦ ENNReal.ofReal (hardDensity x)) *
            fun x ↦ ENNReal.ofReal (|x| ^ q)) z ∂volume =
        ∑' k : ℕ,
          ∫⁻ z in I k,
            ((fun x ↦ ENNReal.ofReal (hardDensity x)) *
              fun x ↦ ENNReal.ofReal (|x| ^ q)) z ∂volume :=
      lintegral_iUnion hI_meas hI_disj _
    have hle_union :
        ∫⁻ z in ⋃ k : ℕ, I k,
          ((fun x ↦ ENNReal.ofReal (hardDensity x)) *
            fun x ↦ ENNReal.ofReal (|x| ^ q)) z ∂volume ≤
        ∫⁻ z in Ioi M,
          ((fun x ↦ ENNReal.ofReal (hardDensity x)) *
            fun x ↦ ENNReal.ofReal (|x| ^ q)) z ∂volume :=
      lintegral_mono_set (iUnion_subset hI_sub)
    exact (tsum_le_tsum hblock).trans (hunion ▸ hle_union)
  have htsum_top : (∑' _ : ℕ, ENNReal.ofReal (3 / 64 : ℝ)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)
  rw [htsum_top] at hsum_le
  exact top_unique hsum_le

end HardDistribution

/-! ### Scalar 1×1 Rank-1 Hard Instance and Assumptions 1–3 -/

section HardInstance

/-- Scalar `1 × 1` quadratic objective `f(W) = (1 / 2) W_{0,0}^2`. -/
def hardLoss (W : Matrix (Fin 1) (Fin 1) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (W 0 0) ^ 2

/-- Defining formula for `hardLoss`. -/
theorem hardLoss_def (W : Matrix (Fin 1) (Fin 1) ℝ) :
    hardLoss W = (1 / 2 : ℝ) * (W 0 0) ^ 2 :=
  rfl

/-- Exact gradient `∇ f(W) = W` of `hardLoss`. -/
def hardGradF (W : Matrix (Fin 1) (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  W

/-- Defining formula for `hardGradF`. -/
theorem hardGradF_def (W : Matrix (Fin 1) (Fin 1) ℝ) :
    hardGradF W = W :=
  rfl

/-- Stochastic gradient oracle `∇ F(W; z) = W + z 1_{1×1}` on `Matrix (Fin 1) (Fin 1) ℝ`. -/
def hardGradStoch (W : Matrix (Fin 1) (Fin 1) ℝ) (z : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  W + z • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Defining formula for `hardGradStoch`. -/
theorem hardGradStoch_def (W : Matrix (Fin 1) (Fin 1) ℝ) (z : ℝ) :
    hardGradStoch W z = W + z • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  rfl

/-- Unit initialization `V_0 = [1; 1]` in `Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ`. -/
def hardV0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
  Matrix.fromRows 1 1

/-- Defining formula for `hardV0`. -/
theorem hardV0_def :
    hardV0 = Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  rfl

private theorem norm_fin1_matrix_sq (W : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖W‖ ^ 2 = (W 0 0) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

private theorem norm_fin1_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  have hsq : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_fin1_matrix_sq]
    simp
  nlinarith [norm_nonneg (1 : Matrix (Fin 1) (Fin 1) ℝ)]

/-- `hardLoss` has `1`-Lipschitz gradient `hardGradF` with respect to the Frobenius norm. -/
theorem hasLipschitzGrad_hardLoss :
    TauCeti.HasLipschitzGrad 1 hardLoss hardGradF := by
  have heq : hardLoss = fun W : Matrix (Fin 1) (Fin 1) ℝ ↦ ‖W‖ ^ 2 / 2 := by
    ext W
    rw [hardLoss_def, norm_fin1_matrix_sq]
    ring
  rw [heq]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

/-- `hardLoss` is globally bounded below by `0`. -/
theorem hardLoss_nonneg (W : Matrix (Fin 1) (Fin 1) ℝ) :
    0 ≤ hardLoss W := by
  rw [hardLoss_def]
  positivity

/-- Unbiasedness `𝔼_{ξ ~ hardMeasure}[∇ F(W; ξ)] = ∇ f(W)` of `hardGradStoch`. -/
theorem integral_hardGradStoch_eq (W : Matrix (Fin 1) (Fin 1) ℝ) :
    ∫ z, hardGradStoch W z ∂hardMeasure = hardGradF W := by
  have hint : Integrable (fun z : ℝ ↦ z • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hardMeasure := by
    have hz_int : Integrable (fun z : ℝ ↦ z) hardMeasure := by
      refine integrable_of_integrable_norm_sq hardMeasure measurable_id.aestronglyMeasurable ?_
      have hsq : Integrable (fun z : ℝ ↦ z ^ 2) hardMeasure := by
        by_contra hnot
        have h0 := integral_undef hnot
        rw [integral_sq_hardMeasure] at h0
        norm_num at h0
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    exact hz_int.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  simp_rw [hardGradStoch_def]
  rw [integral_add (integrable_const W) hint, integral_const, integral_smul_const,
    integral_id_hardMeasure, probReal_univ, one_smul, zero_smul, add_zero, hardGradF_def]

/-- Bounded variance `𝔼_{ξ ~ hardMeasure}‖∇ F(W; ξ) - ∇ f(W)‖^2 ≤ 1^2` of `hardGradStoch`. -/
theorem integral_norm_hardGradStoch_sub_sq_le (W : Matrix (Fin 1) (Fin 1) ℝ) :
    ∫ z, ‖hardGradStoch W z - hardGradF W‖ ^ 2 ∂hardMeasure ≤ 1 ^ 2 := by
  have heq : (fun z : ℝ ↦ ‖hardGradStoch W z - hardGradF W‖ ^ 2) = fun z : ℝ ↦ z ^ 2 := by
    ext z
    rw [hardGradStoch_def, hardGradF_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      norm_fin1_one, mul_one, sq_abs]
  rw [heq, integral_sq_hardMeasure]
  norm_num

end HardInstance

/-! ### Scalar Recurrence and Divergence of Plain LoRA-SGD (`prop:plain-lora-sgd-hard-instance`) -/

section Divergence

private def scalarHardIterate (η : (t : ℕ) → (Fin t → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | t + 1, ω =>
      let x := scalarHardIterate η t ω
      x * (1 - η t (pastSamples t ω) * (x ^ 2 + ω t))

private def scalarHardPrefix (η : (t : ℕ) → (Fin t → ℝ) → ℝ) : (t : ℕ) → (Fin t → ℝ) → ℝ
  | 0, _ => 1
  | t + 1, p =>
      let pPrev : Fin t → ℝ := fun s ↦ p s.castSucc
      let x := scalarHardPrefix η t pPrev
      x * (1 - η t pPrev * (x ^ 2 + p (Fin.last t)))

private def scalarHardStep (η : (t : ℕ) → (Fin t → ℝ) → ℝ) (t : ℕ)
    (p : Fin t → ℝ) (ξ : ℝ) : ℝ :=
  let x := scalarHardPrefix η t p
  x * (1 - η t p * (x ^ 2 + ξ))

private theorem scalarHardIterate_eq_prefix (η : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (t : ℕ) (ω : ℕ → ℝ) :
    scalarHardIterate η t ω = scalarHardPrefix η t (pastSamples t ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hprev : (fun s : Fin t ↦ pastSamples (t + 1) ω s.castSucc) = pastSamples t ω := by
        ext s
        rfl
      simp only [scalarHardIterate, scalarHardPrefix, hprev, ih]
      rfl

private theorem scalarHardIterate_succ_eq_step (η : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (t : ℕ) (ω : ℕ → ℝ) :
    scalarHardIterate η (t + 1) ω = scalarHardStep η t (pastSamples t ω) (ω t) := by
  simp only [scalarHardIterate, scalarHardStep, scalarHardIterate_eq_prefix]

private def diagScalarStack (x : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
  Matrix.fromRows (x • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (x • (1 : Matrix (Fin 1) (Fin 1) ℝ))

private theorem topFactor_diagScalarStack (x : ℝ) :
    topFactor (diagScalarStack x) = x • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i k
  rfl

private theorem bottomFactor_diagScalarStack (x : ℝ) :
    bottomFactor (diagScalarStack x) = x • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext k j
  fin_cases k
  fin_cases j
  rfl

private theorem loraProduct_diagScalarStack (x : ℝ) :
    loraProduct (diagScalarStack x) = x ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [loraProduct_def, topFactor_diagScalarStack, bottomFactor_diagScalarStack, sq]

private theorem factorStochGrad_hard_diagScalarStack (x ξ : ℝ) :
    factorStochGrad hardGradStoch (diagScalarStack x) ξ =
      diagScalarStack (x * (x ^ 2 + ξ)) := by
  rw [factorStochGrad_def, loraProduct_diagScalarStack, topFactor_diagScalarStack,
    bottomFactor_diagScalarStack, hardGradStoch_def]
  ext (i | j) k
  · fin_cases i; fin_cases k
    simp [diagScalarStack]
    ring
  · fin_cases j; fin_cases k
    simp [diagScalarStack]
    ring

private theorem plainLoraSgdIterate_hard_eq (η : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (t : ℕ) (ω : ℕ → ℝ) :
    plainLoraSgdIterate η hardGradStoch hardV0 t ω =
      diagScalarStack (scalarHardIterate η t ω) := by
  induction t with
  | zero =>
      ext (i | j) k <;> simp [hardV0_def, diagScalarStack, scalarHardIterate]
  | succ t ih =>
      rw [plainLoraSgdIterate_succ, ih, factorStochGrad_hard_diagScalarStack]
      ext (i | j) k
      · fin_cases i; fin_cases k
        simp [diagScalarStack, scalarHardIterate]
        ring
      · fin_cases j; fin_cases k
        simp [diagScalarStack, scalarHardIterate]
        ring

private theorem loraObj_hardLoss_diagScalarStack (x : ℝ) :
    loraObj hardLoss (diagScalarStack x) = (1 / 2 : ℝ) * |x| ^ (4 : ℝ) := by
  rw [loraObj_def, hardLoss_def, loraProduct_diagScalarStack]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have habs : |x| ^ (4 : ℝ) = x ^ 4 := by
    have h4 : |x| ^ (4 : ℝ) = |x| ^ (4 : ℕ) := Real.rpow_natCast |x| 4
    rw [h4, show |x| ^ (4 : ℕ) = (|x| ^ 2) ^ 2 by ring, sq_abs]
    ring
  rw [habs]
  ring

private theorem norm_loraGrad_hardGradF_diagScalarStack (x : ℝ) :
    ‖loraGrad hardGradF (diagScalarStack x)‖ = Real.sqrt 2 * |x| ^ (3 : ℝ) := by
  have hsq : ‖loraGrad hardGradF (diagScalarStack x)‖ ^ 2 = (Real.sqrt 2 * |x| ^ 3) ^ 2 := by
    rw [norm_loraGrad_sq_eq]
    simp only [hardGradF_def, loraProduct_diagScalarStack, topFactor_diagScalarStack,
      bottomFactor_diagScalarStack, norm_fin1_matrix_sq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      (x ^ 2 * x) ^ 2 + (x ^ 2 * x) ^ 2
        = 2 * (x ^ 2) ^ 3 := by ring
      _ = Real.sqrt 2 ^ 2 * (|x| ^ 2) ^ 3 := by rw [h2, sq_abs]
      _ = (Real.sqrt 2 * |x| ^ 3) ^ 2 := by ring
  have hnonneg : 0 ≤ Real.sqrt 2 * |x| ^ 3 := by positivity
  have habs3 : |x| ^ (3 : ℝ) = |x| ^ 3 := Real.rpow_natCast |x| 3
  rw [habs3]
  nlinarith [norm_nonneg (loraGrad hardGradF (diagScalarStack x))]

private theorem measurable_scalarHardPrefix {η : (t : ℕ) → (Fin t → ℝ) → ℝ}
    (hη_meas : ∀ t, Measurable (η t)) (t : ℕ) :
    Measurable (scalarHardPrefix η t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      have hcast : Measurable (fun p : Fin (t + 1) → ℝ ↦ fun s : Fin t ↦ p s.castSucc) :=
        measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.castSucc
      have hx : Measurable (fun p : Fin (t + 1) → ℝ ↦
          scalarHardPrefix η t (fun s : Fin t ↦ p s.castSucc)) := ih.comp hcast
      have heta : Measurable (fun p : Fin (t + 1) → ℝ ↦
          η t (fun s : Fin t ↦ p s.castSucc)) := (hη_meas t).comp hcast
      have hlast : Measurable (fun p : Fin (t + 1) → ℝ ↦ p (Fin.last t)) :=
        measurable_pi_apply (Fin.last t)
      simp only [scalarHardPrefix]
      exact hx.mul (measurable_const.sub (heta.mul ((hx.pow_const 2).add hlast)))

private theorem measurable_scalarHardStep {η : (t : ℕ) → (Fin t → ℝ) → ℝ}
    (hη_meas : ∀ t, Measurable (η t)) (t : ℕ) :
    Measurable (Function.uncurry (scalarHardStep η t)) := by
  have hx : Measurable (fun q : (Fin t → ℝ) × ℝ ↦ scalarHardPrefix η t q.1) :=
    (measurable_scalarHardPrefix hη_meas t).comp measurable_fst
  have heta : Measurable (fun q : (Fin t → ℝ) × ℝ ↦ η t q.1) :=
    (hη_meas t).comp measurable_fst
  unfold scalarHardStep Function.uncurry
  exact hx.mul (measurable_const.sub (heta.mul ((hx.pow_const 2).add measurable_snd)))

private theorem hardMeasure_singleton_eq_zero (ξ₀ : ℝ) :
    hardMeasure {ξ₀} = 0 := by
  rw [hardMeasure_def, withDensity_apply _ (measurableSet_singleton ξ₀),
    Measure.restrict_singleton]
  simp

private theorem ae_scalarHardPrefix_ne_zero {η : (t : ℕ) → (Fin t → ℝ) → ℝ}
    (hη_meas : ∀ t, Measurable (η t)) (hη_pos : ∀ t h, 0 < η t h) (t : ℕ) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin t ↦ hardMeasure), scalarHardPrefix η t p ≠ 0 := by
  induction t with
  | zero =>
      exact ae_of_all _ fun _ ↦ one_ne_zero
  | succ t ih =>
      let μt := Measure.pi (fun _ : Fin t ↦ hardMeasure)
      let toProd : (Fin (t + 1) → ℝ) ≃ᵐ (Fin t → ℝ) × ℝ :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ ℝ) (Fin.last t)).trans
          MeasurableEquiv.prodComm
      have hmp : MeasurePreserving toProd
          (Measure.pi (fun _ : Fin (t + 1) ↦ hardMeasure)) (μt.prod hardMeasure) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ hardMeasure)
          (Fin.last t)).trans Measure.measurePreserving_swap
      have hset : MeasurableSet {q : (Fin t → ℝ) × ℝ | scalarHardStep η t q.1 q.2 ≠ 0} :=
        (measurable_scalarHardStep hη_meas t) (isOpen_ne.measurableSet)
      have hae_prod : ∀ᵐ q ∂(μt.prod hardMeasure), scalarHardStep η t q.1 q.2 ≠ 0 := by
        rw [Measure.ae_prod_iff_ae_ae hset]
        filter_upwards [ih] with p hp
        have hsing :
            {ξ : ℝ | ¬ scalarHardStep η t p ξ ≠ 0} ⊆
              {(η t p)⁻¹ - (scalarHardPrefix η t p) ^ 2} := by
          intro ξ hξ
          simp only [ne_eq, Classical.not_not, scalarHardStep, mul_eq_zero, hp, false_or,
            sub_eq_zero, mem_ofPred_eq] at hξ
          have heta_ne : η t p ≠ 0 := (hη_pos t p).ne'
          have h1 : (scalarHardPrefix η t p) ^ 2 + ξ = (η t p)⁻¹ := by
            calc
              (scalarHardPrefix η t p) ^ 2 + ξ
                = (η t p)⁻¹ * (η t p * ((scalarHardPrefix η t p) ^ 2 + ξ)) := by
                    rw [← mul_assoc, inv_mul_cancel₀ heta_ne, one_mul]
              _ = (η t p)⁻¹ * 1 := by rw [← hξ]
              _ = (η t p)⁻¹ := mul_one _
          rw [mem_singleton_iff]
          linarith
        rw [ae_iff]
        exact measure_mono_null hsing (hardMeasure_singleton_eq_zero _)
      have hcomp : scalarHardPrefix η (t + 1) =
          (fun q : (Fin t → ℝ) × ℝ ↦ scalarHardStep η t q.1 q.2) ∘ toProd := by
        ext p
        simp [scalarHardPrefix, scalarHardStep, toProd]
        rfl
      rw [hcomp]
      exact hmp.quasiMeasurePreserving.ae hae_prod

private theorem cond_lintegral_rpow_abs_scalarHardStep_eq_top
    {η : (t : ℕ) → (Fin t → ℝ) → ℝ} (hη_pos : ∀ t h, 0 < η t h)
    {t : ℕ} {p : Fin t → ℝ} (hp : scalarHardPrefix η t p ≠ 0)
    {q : ℝ} (hq : 3 ≤ q) :
    ∫⁻ ξ, ENNReal.ofReal (|scalarHardStep η t p ξ| ^ q) ∂hardMeasure = ⊤ := by
  let x := scalarHardPrefix η t p
  let ηv := η t p
  let c := x * (1 - ηv * x ^ 2)
  let d := -(ηv * x)
  have hd_ne : d ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (hη_pos t p).ne' hp)
  have hd_pos : 0 < |d| := abs_pos.mpr hd_ne
  let R := 2 * |c| / |d|
  have hlower :
      ENNReal.ofReal ((|d| / 2) ^ q) *
        ∫⁻ ξ in {ξ : ℝ | R ≤ |ξ|}, ENNReal.ofReal (|ξ| ^ q) ∂hardMeasure ≤
      ∫⁻ ξ, ENNReal.ofReal (|scalarHardStep η t p ξ| ^ q) ∂hardMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (setLIntegral_le_lintegral {ξ : ℝ | R ≤ |ξ|} _)
    refine setLIntegral_mono' (measurableSet_le measurable_const measurable_norm) (fun ξ hR_le ↦ ?_)
    rw [mem_ofPred_eq] at hR_le
    have hc_le : |c| ≤ |d| / 2 * |ξ| := by
      have hmul : 2 * |c| ≤ |ξ| * |d| := (div_le_iff₀ hd_pos).mp hR_le
      rw [mul_comm] at hmul
      linarith
    have hstep_eq : scalarHardStep η t p ξ = c + d * ξ := by
      dsimp only [scalarHardStep, c, d, x, ηv]
      ring
    have habs_ge : |d| / 2 * |ξ| ≤ |scalarHardStep η t p ξ| := by
      have hrev : |d| * |ξ| - |c| ≤ |c + d * ξ| := by
        have htri := abs_sub_abs_le_abs_sub (d * ξ) (-c)
        have habs_mul : |d * ξ| = |d| * |ξ| := abs_mul d ξ
        have habs_c : |-c| = |c| := abs_neg c
        rw [habs_mul, habs_c, sub_neg_eq_add, add_comm] at htri
        exact htri
      rw [hstep_eq]
      linarith
    have hq_pos : 0 ≤ q := by linarith
    have hrpow_ge : (|d| / 2) ^ q * |ξ| ^ q ≤ |scalarHardStep η t p ξ| ^ q := by
      rw [← Real.mul_rpow (by positivity) (abs_nonneg ξ)]
      exact Real.rpow_le_rpow (by positivity) habs_ge hq_pos
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hrpow_ge
  have hcoeff_ne : ENNReal.ofReal ((|d| / 2) ^ q) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos (by positivity) q
  rw [lintegral_rpow_abs_tail_hardMeasure_eq_top hq R, ENNReal.mul_top hcoeff_ne] at hlower
  exact top_unique hlower

private theorem lintegral_rpow_abs_scalarHardIterate_eq_top
    {η : (t : ℕ) → (Fin t → ℝ) → ℝ}
    (hη_meas : ∀ t, Measurable (η t)) (hη_pos : ∀ t h, 0 < η t h)
    {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq : 3 ≤ q) :
    ∫⁻ ω, ENNReal.ofReal (|scalarHardIterate η t ω| ^ q) ∂iidProductMeasure hardMeasure = ⊤ := by
  cases t with
  | zero => omega
  | succ s =>
      let Φ : (Fin s → ℝ) → ℝ → ℝ≥0∞ := fun p ξ ↦ ENNReal.ofReal (|scalarHardStep η s p ξ| ^ q)
      have hΦ_meas : Measurable (Function.uncurry Φ) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_norm.comp (measurable_scalarHardStep hη_meas s)).pow_const q)
      have htop : ∀ᵐ p ∂Measure.pi (fun _ : Fin s ↦ hardMeasure), ∫⁻ ξ, Φ p ξ ∂hardMeasure = ⊤ := by
        filter_upwards [ae_scalarHardPrefix_ne_zero hη_meas hη_pos s] with p hp
        exact cond_lintegral_rpow_abs_scalarHardStep_eq_top hη_pos hp hq
      have heq : (fun ω : ℕ → ℝ ↦ ENNReal.ofReal (|scalarHardIterate η (s + 1) ω| ^ q)) =
          fun ω ↦ Φ (pastSamples s ω) (ω s) := by
        ext ω
        simp [Φ, scalarHardIterate_succ_eq_step]
      rw [heq]
      exact lintegral_eq_top_of_ae_lintegral_step_eq_top hardMeasure s hΦ_meas htop

/-- **Failure of plain LoRA-SGD under finite variance (`Proposition 4.1`)**: on the scalar
`1 × 1` rank-`1` quadratic instance `(hardLoss, hardGradStoch, hardV0)` under `hardMeasure`,
for every measurable positive adapted stepsize rule `η` and every iteration `t ≥ 1`, both the
expected objective `𝔼[J(V_t)]` and the expected gradient norm `𝔼‖∇ J(V_t)‖` diverge to `+∞`. -/
theorem plain_lora_sgd_hard_instance_diverges
    {η : (t : ℕ) → (Fin t → ℝ) → ℝ}
    (hη_meas : ∀ t, Measurable (η t))
    (hη_pos : ∀ t h, 0 < η t h)
    {t : ℕ} (ht : 1 ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (loraObj hardLoss (plainLoraSgdIterate η hardGradStoch hardV0 t ω))
      ∂iidProductMeasure hardMeasure = ⊤) ∧
    (∫⁻ ω, ENNReal.ofReal ‖loraGrad hardGradF (plainLoraSgdIterate η hardGradStoch hardV0 t ω)‖
      ∂iidProductMeasure hardMeasure = ⊤) := by
  refine ⟨?_, ?_⟩
  · have heq :
        (fun ω : ℕ → ℝ ↦
          ENNReal.ofReal (loraObj hardLoss (plainLoraSgdIterate η hardGradStoch hardV0 t ω))) =
        fun ω ↦
          ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (|scalarHardIterate η t ω| ^ (4 : ℝ)) := by
      ext ω
      rw [plainLoraSgdIterate_hard_eq, loraObj_hardLoss_diagScalarStack,
        ENNReal.ofReal_mul (by norm_num)]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rpow_abs_scalarHardIterate_eq_top hη_meas hη_pos ht (by norm_num),
      ENNReal.mul_top (by positivity)]
  · have heq :
        (fun ω : ℕ → ℝ ↦
          ENNReal.ofReal ‖loraGrad hardGradF (plainLoraSgdIterate η hardGradStoch hardV0 t ω)‖) =
        fun ω ↦
          ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (|scalarHardIterate η t ω| ^ (3 : ℝ)) := by
      ext ω
      rw [plainLoraSgdIterate_hard_eq, norm_loraGrad_hardGradF_diagScalarStack,
        ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rpow_abs_scalarHardIterate_eq_top hη_meas hη_pos ht (by norm_num),
      ENNReal.mul_top (by positivity)]

end Divergence

end Papers.arxiv_2607_21975
