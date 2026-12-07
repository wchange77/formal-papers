module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Xi Chen, Shirin Jalali,
   "Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework",
   arXiv:2506.12693 (v1), https://arxiv.org/abs/2506.12693v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2506_12693.Defs
public import TauCeti.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import TauCeti.Probability.Distributions.Poisson.Transforms

/-!
# Poisson Kullback–Leibler Divergence and Quadratic Taylor Bounds

This module formalizes Lemma 1 in Appendix A.1 and the Poisson Kullback–Leibler divergence
identities of Appendix A.4 of Ali Zafari, Xi Chen, and Shirin Jalali,
*Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms:

1. **Scalar and vector Poisson Kullback–Leibler divergence** (`poissonKL`, `poissonVecKL`), exact
   agreement with `InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂)`
   (`toReal_klDiv_poissonMeasure`, `klDiv_poissonMeasure_eq_ofReal`) and with the product-measure
   divergence `InformationTheory.klDiv (Measure.pi ...) (Measure.pi ...)`
   (`klDiv_pi_poissonMeasure_eq_ofReal`, `toReal_klDiv_pi_poissonMeasure`,
   `toReal_klDiv_pi_poissonMeasure_eq_poissonVecKL`), and the Poisson maximum likelihood basic
   identity (`poissonVecKL_add_sum_sub_mul_log`, `poissonVecKL_le_of_poissonMLLoss_le`).
2. **Two-sided quadratic bounds on scalar and vector Poisson KL divergence**
   (`lemma1_poissonKL_bounds`, `lemma1_klDiv_poissonMeasure_bounds`,
   `poissonKL_ge_div_two_mul_sq`, `poissonKL_le_div_two_mul_sq`,
   `lemma1_poissonVecKL_lower_bound`, `lemma1_poissonVecKL_upper_bound`,
   `sharp_poissonVecKL_lower_bound`, `sharp_poissonVecKL_upper_bound`).

## Main declarations

* `Papers.arxiv_2506_12693.poissonKL`, `Papers.arxiv_2506_12693.poissonVecKL`: scalar and
  vector Poisson Kullback–Leibler divergence formulas.
* `Papers.arxiv_2506_12693.toReal_klDiv_poissonMeasure`,
  `Papers.arxiv_2506_12693.klDiv_poissonMeasure_eq_ofReal`,
  `Papers.arxiv_2506_12693.klDiv_pi_poissonMeasure_eq_ofReal`,
  `Papers.arxiv_2506_12693.toReal_klDiv_pi_poissonMeasure`,
  `Papers.arxiv_2506_12693.toReal_klDiv_pi_poissonMeasure_eq_poissonVecKL`: identification of
  `poissonKL` and `poissonVecKL` with `InformationTheory.klDiv` on scalar and product Poisson
  measures.
* `Papers.arxiv_2506_12693.poissonVecKL_add_sum_sub_mul_log`,
  `Papers.arxiv_2506_12693.poissonVecKL_add_sum_le_of_poissonMLLoss_le`,
  `Papers.arxiv_2506_12693.poissonVecKL_le_of_poissonMLLoss_le`: Poisson ML basic identity and
  inequality.
* `Papers.arxiv_2506_12693.lemma1_poissonKL_bounds`,
  `Papers.arxiv_2506_12693.lemma1_klDiv_poissonMeasure_bounds`,
  `Papers.arxiv_2506_12693.poissonKL_ge_div_two_mul_sq`,
  `Papers.arxiv_2506_12693.poissonKL_le_div_two_mul_sq`: two-sided quadratic Taylor bounds on
  scalar Poisson KL divergence.
* `Papers.arxiv_2506_12693.lemma1_poissonVecKL_lower_bound`,
  `Papers.arxiv_2506_12693.lemma1_poissonVecKL_upper_bound`,
  `Papers.arxiv_2506_12693.sharp_poissonVecKL_lower_bound`,
  `Papers.arxiv_2506_12693.sharp_poissonVecKL_upper_bound`: quadratic Euclidean norm bounds on
  vector Poisson KL divergence over open boxes $(x_{\min}, x_{\max})^n$.

## Source correspondence

* Appendix A.1, Lemma 1 (`lemma:1`, `eq:lemma-eq1`, `eq:lemma-eq2`, `eq:lemma-eq3`, `main.tex`
  lines 843–848 and 865–885):
  `poissonKL`, `poissonKL_eq_sub_sub_mul_log_one_add`, `toReal_klDiv_poissonMeasure`,
  `lemma1_poissonKL_bounds`, `lemma1_klDiv_poissonMeasure_bounds`,
  `poissonKL_ge_div_two_mul_sq`, `poissonKL_le_div_two_mul_sq`.
* Appendix A.4 (`eq:Poiss-proof-step1`, `eq:KL-Poiss`, `eq:Poiss-proof-step2`,
  `eq:Poiss-proof-step3`, `main.tex` lines 1244–1277):
  `poissonVecKL`, `klDiv_pi_poissonMeasure_eq_ofReal`, `toReal_klDiv_pi_poissonMeasure`,
  `toReal_klDiv_pi_poissonMeasure_eq_poissonVecKL`, `poissonVecKL_eq_sum`,
  `poissonVecKL_add_sum_sub_mul_log`, `poissonVecKL_le_of_poissonMLLoss_le`,
  `lemma1_poissonVecKL_lower_bound`, `lemma1_poissonVecKL_upper_bound`,
  `sharp_poissonVecKL_lower_bound`, `sharp_poissonVecKL_upper_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat InnerProductSpace

noncomputable section

/-! ### 1. Scalar and vector Poisson Kullback–Leibler divergence -/

/-- Closed-form Kullback–Leibler divergence
$D_{\mathrm{KL}}(\mathrm{Poiss}(\alpha_1) \,\|\, \mathrm{Poiss}(\alpha_2)) =
\alpha_2 - \alpha_1 + \alpha_1 \log(\alpha_1 / \alpha_2)$
between two scalar Poisson distributions with rates $\alpha_1, \alpha_2 > 0$. -/
def poissonKL (α₁ α₂ : ℝ) : ℝ :=
  α₂ - α₁ + α₁ * Real.log (α₁ / α₂)

/-- Definitional expansion of `poissonKL`. -/
theorem poissonKL_def (α₁ α₂ : ℝ) :
    poissonKL α₁ α₂ = α₂ - α₁ + α₁ * Real.log (α₁ / α₂) :=
  rfl

/-- The Poisson KL divergence from a rate to itself vanishes. -/
@[simp, grind =]
theorem poissonKL_self (α : ℝ) : poissonKL α α = 0 := by
  by_cases h : α = 0 <;> simp [poissonKL, h]

/-- For positive rates $\alpha_1, \alpha_2 > 0$,
$\mathrm{poissonKL}(\alpha_1, \alpha_2) =
\alpha_2 - \alpha_1 - \alpha_1 \log(\alpha_2 / \alpha_1)$. -/
theorem poissonKL_eq_sub_sub_mul_log_div {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    poissonKL α₁ α₂ = α₂ - α₁ - α₁ * Real.log (α₂ / α₁) := by
  unfold poissonKL
  rw [Real.log_div h₁.ne' h₂.ne', Real.log_div h₂.ne' h₁.ne']
  ring

/-- Shifted-ratio representation of scalar Poisson KL divergence: for positive rates
$\alpha_1, \alpha_2 > 0$,
$\mathrm{poissonKL}(\alpha_1, \alpha_2) =
\alpha_2 - \alpha_1 - \alpha_1 \log\!\left(1 + \frac{\alpha_2 - \alpha_1}{\alpha_1}\right)$. -/
theorem poissonKL_eq_sub_sub_mul_log_one_add {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    poissonKL α₁ α₂ = α₂ - α₁ - α₁ * Real.log (1 + (α₂ - α₁) / α₁) := by
  rw [poissonKL_eq_sub_sub_mul_log_div h₁ h₂]
  have hdiv : 1 + (α₂ - α₁) / α₁ = α₂ / α₁ := by
    field_simp [h₁.ne']
    ring
  rw [hdiv]

/-- For positive reference rate $r_2 > 0$, any Poisson measure $\mathrm{Poiss}(r_1)$ is absolutely
continuous with respect to $\mathrm{Poiss}(r_2)$. -/
theorem absolutelyContinuous_poissonMeasure (r₁ : ℝ≥0) {r₂ : ℝ≥0} (hr₂ : 0 < r₂) :
    poissonMeasure r₁ ≪ poissonMeasure r₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have h_empty : s = ∅ := by
    ext k
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hks
    have hk0 : poissonMeasure r₂ {k} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hks) hs
    exact (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff r₂ k).mpr (Or.inl hr₂.ne') hk0
  simp [h_empty]

/-- Pointwise evaluation of the log-likelihood ratio between two Poisson measures with positive
rates $r_1, r_2 > 0$:
$\mathrm{llr}(\mathrm{Poiss}(r_1), \mathrm{Poiss}(r_2))(k) =
(r_2 - r_1) + k \log(r_1 / r_2)$. -/
theorem llr_poissonMeasure_apply {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (k : ℕ) :
    llr (poissonMeasure r₁) (poissonMeasure r₂) k =
      ((r₂ : ℝ) - (r₁ : ℝ)) + (k : ℝ) * Real.log ((r₁ : ℝ) / (r₂ : ℝ)) := by
  have hr₁' : (0 : ℝ) < (r₁ : ℝ) := NNReal.coe_pos.mpr hr₁
  have hr₂' : (0 : ℝ) < (r₂ : ℝ) := NNReal.coe_pos.mpr hr₂
  have hne : poissonMeasure r₂ {k} ≠ 0 :=
    (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff r₂ k).mpr (Or.inl hr₂.ne')
  have htop : poissonMeasure r₂ {k} ≠ ∞ := measure_ne_top _ _
  rw [Measure.llr_eq_log_real_div_real_singleton _ _ k hne htop,
    poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  have hfact : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hratio :
      (Real.exp (-(r₁ : ℝ)) * (r₁ : ℝ) ^ k / (k ! : ℝ)) /
        (Real.exp (-(r₂ : ℝ)) * (r₂ : ℝ) ^ k / (k ! : ℝ)) =
        Real.exp ((r₂ : ℝ) - (r₁ : ℝ)) * ((r₁ : ℝ) / (r₂ : ℝ)) ^ k := by
    rw [div_div_div_cancel_right₀ hfact.ne', Real.exp_neg, Real.exp_neg, Real.exp_sub, div_pow]
    field_simp [(Real.exp_pos _).ne', (pow_pos hr₂' k).ne']
  rw [hratio, Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hr₁' hr₂') k).ne',
    Real.log_exp, Real.log_pow]

/-- The log-likelihood ratio between two Poisson measures with positive rates $r_1, r_2 > 0$ is
integrable with respect to $\mathrm{Poiss}(r_1)$. -/
theorem integrable_llr_poissonMeasure {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Integrable (llr (poissonMeasure r₁) (poissonMeasure r₂)) (poissonMeasure r₁) := by
  have hfun : llr (poissonMeasure r₁) (poissonMeasure r₂) =
      fun k : ℕ ↦ ((r₂ : ℝ) - (r₁ : ℝ)) + (k : ℝ) * Real.log ((r₁ : ℝ) / (r₂ : ℝ)) := by
    funext k
    exact llr_poissonMeasure_apply hr₁ hr₂ k
  rw [hfun]
  have hint_id : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r₁) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r₁ zero_le_one
  exact (integrable_const ((r₂ : ℝ) - (r₁ : ℝ))).add
    (hint_id.mul_const (Real.log ((r₁ : ℝ) / (r₂ : ℝ))))

/-- The integral of the log-likelihood ratio of two Poisson measures with positive rates
$r_1, r_2 > 0$ against $\mathrm{Poiss}(r_1)$ equals `poissonKL r₁ r₂`. -/
theorem integral_llr_poissonMeasure {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∫ k, llr (poissonMeasure r₁) (poissonMeasure r₂) k ∂(poissonMeasure r₁) =
      poissonKL (r₁ : ℝ) (r₂ : ℝ) := by
  have hfun : (fun k : ℕ ↦ llr (poissonMeasure r₁) (poissonMeasure r₂) k) =
      fun k : ℕ ↦ ((r₂ : ℝ) - (r₁ : ℝ)) + (k : ℝ) * Real.log ((r₁ : ℝ) / (r₂ : ℝ)) := by
    funext k
    exact llr_poissonMeasure_apply hr₁ hr₂ k
  have hint_id : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r₁) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r₁ zero_le_one
  have hint_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log ((r₁ : ℝ) / (r₂ : ℝ)))
      (poissonMeasure r₁) :=
    hint_id.mul_const (Real.log ((r₁ : ℝ) / (r₂ : ℝ)))
  rw [hfun, integral_add (integrable_const _) hint_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_mul_const,
    TauCeti.Probability.integral_natCast_poissonMeasure]
  rfl

/-- For positive Poisson rates $r_1, r_2 > 0$, the real value of the measure-theoretic
Kullback–Leibler divergence `InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂)`
equals the closed-form formula `poissonKL r₁ r₂`. -/
theorem toReal_klDiv_poissonMeasure {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂)).toReal =
      poissonKL (r₁ : ℝ) (r₂ : ℝ) := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq (absolutelyContinuous_poissonMeasure r₁ hr₂)
    (by simp), integral_llr_poissonMeasure hr₁ hr₂]

/-- For positive Poisson rates $r_1, r_2 > 0$, the measure-theoretic Kullback–Leibler divergence
`InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂)` equals
`ENNReal.ofReal (poissonKL r₁ r₂)`. -/
theorem klDiv_poissonMeasure_eq_ofReal {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂) =
      ENNReal.ofReal (poissonKL (r₁ : ℝ) (r₂ : ℝ)) := by
  rw [InformationTheory.klDiv_of_ac_of_integrable (absolutelyContinuous_poissonMeasure r₁ hr₂)
    (integrable_llr_poissonMeasure hr₁ hr₂)]
  simp [Measure.real, integral_llr_poissonMeasure hr₁ hr₂]

/-- Non-negativity of `poissonKL` for positive rates $\alpha_1, \alpha_2 > 0$. -/
theorem poissonKL_nonneg {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    0 ≤ poissonKL α₁ α₂ := by
  let r₁ : ℝ≥0 := ⟨α₁, h₁.le⟩
  let r₂ : ℝ≥0 := ⟨α₂, h₂.le⟩
  have hr₁ : 0 < r₁ := h₁
  have hr₂ : 0 < r₂ := h₂
  have h := toReal_klDiv_poissonMeasure hr₁ hr₂
  change (InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂)).toReal =
    poissonKL α₁ α₂ at h
  rw [← h]
  exact ENNReal.toReal_nonneg

section VectorKL

variable {n : ℕ}

/-- Vector Poisson Kullback–Leibler divergence
$D_{\mathrm{KL}}(\mathrm{Poiss}(\alpha x) \,\|\, \mathrm{Poiss}(\alpha c)) =
\sum_{i=1}^n D_{\mathrm{KL}}(\mathrm{Poiss}(\alpha x_i) \,\|\, \mathrm{Poiss}(\alpha c_i))$
between independent Poisson count models with mean vectors $\alpha x$ and $\alpha c$. -/
def poissonVecKL (α : ℝ) (x c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, poissonKL (α * x i) (α * c i)

/-- Definitional expansion of `poissonVecKL`. -/
theorem poissonVecKL_def (α : ℝ) (x c : EuclideanSpace ℝ (Fin n)) :
    poissonVecKL α x c = ∑ i : Fin n, poissonKL (α * x i) (α * c i) :=
  rfl

/-- The vector Poisson KL divergence from a signal to itself vanishes. -/
@[simp, grind =]
theorem poissonVecKL_self (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    poissonVecKL α x x = 0 := by
  simp [poissonVecKL]

/-- Coordinatewise sum expansion of vector Poisson KL divergence for $\alpha > 0$:
$\mathrm{poissonVecKL}(\alpha, x, c) =
\sum_{i=1}^n \left(\alpha(c_i - x_i) + \alpha x_i \log\frac{x_i}{c_i}\right)$. -/
theorem poissonVecKL_eq_sum {α : ℝ} (hα : 0 < α)
    (x c : EuclideanSpace ℝ (Fin n)) :
    poissonVecKL α x c =
      ∑ i : Fin n, (α * (c i - x i) + α * x i * Real.log (x i / c i)) := by
  unfold poissonVecKL poissonKL
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_mul_left (x i) (c i) hα.ne']
  ring

/-- Non-negativity of the vector Poisson KL divergence for $\alpha > 0$ and positive coordinates. -/
theorem poissonVecKL_nonneg {α : ℝ} (hα : 0 < α)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 < x i) (hc : ∀ i : Fin n, 0 < c i) :
    0 ≤ poissonVecKL α x c :=
  Finset.sum_nonneg fun i _ ↦ poissonKL_nonneg (mul_pos hα (hx i)) (mul_pos hα (hc i))

/-- Product-measure Kullback–Leibler divergence between independent Poisson distributions with
strictly positive coordinate rates $r_1, r_2 : \mathrm{Fin}\, n \to \mathbb{R}_{\ge 0}$ equals
`ENNReal.ofReal` of the coordinatewise sum of scalar Poisson KL divergences. -/
theorem klDiv_pi_poissonMeasure_eq_ofReal {r₁ r₂ : Fin n → ℝ≥0}
    (hr₁ : ∀ i : Fin n, 0 < r₁ i) (hr₂ : ∀ i : Fin n, 0 < r₂ i) :
    InformationTheory.klDiv (Measure.pi fun i : Fin n ↦ poissonMeasure (r₁ i))
      (Measure.pi fun i : Fin n ↦ poissonMeasure (r₂ i)) =
      ENNReal.ofReal (∑ i : Fin n, poissonKL (r₁ i) (r₂ i)) := by
  rw [InformationTheory.klDiv_pi_eq_sum]
  calc
    ∑ i : Fin n, InformationTheory.klDiv (poissonMeasure (r₁ i)) (poissonMeasure (r₂ i))
      = ∑ i : Fin n, ENNReal.ofReal (poissonKL (r₁ i) (r₂ i)) :=
          Finset.sum_congr rfl fun i _ ↦ klDiv_poissonMeasure_eq_ofReal (hr₁ i) (hr₂ i)
    _ = ENNReal.ofReal (∑ i : Fin n, poissonKL (r₁ i) (r₂ i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            poissonKL_nonneg (NNReal.coe_pos.mpr (hr₁ i)) (NNReal.coe_pos.mpr (hr₂ i))).symm

/-- Real value of the product-measure Kullback–Leibler divergence between independent Poisson
distributions with strictly positive coordinate rates $r_1, r_2$. -/
theorem toReal_klDiv_pi_poissonMeasure {r₁ r₂ : Fin n → ℝ≥0}
    (hr₁ : ∀ i : Fin n, 0 < r₁ i) (hr₂ : ∀ i : Fin n, 0 < r₂ i) :
    (InformationTheory.klDiv (Measure.pi fun i : Fin n ↦ poissonMeasure (r₁ i))
      (Measure.pi fun i : Fin n ↦ poissonMeasure (r₂ i))).toReal =
      ∑ i : Fin n, poissonKL (r₁ i) (r₂ i) := by
  rw [klDiv_pi_poissonMeasure_eq_ofReal hr₁ hr₂, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _ ↦
    poissonKL_nonneg (NNReal.coe_pos.mpr (hr₁ i)) (NNReal.coe_pos.mpr (hr₂ i))

/-- Identification of `poissonVecKL α x c` with the real value of the measure-theoretic
Kullback–Leibler divergence `InformationTheory.klDiv` between the $n$-dimensional product Poisson
distributions $\bigotimes_{i=1}^n \mathrm{Poiss}(\alpha x_i)$ and
$\bigotimes_{i=1}^n \mathrm{Poiss}(\alpha c_i)$ (`eq:KL-Poiss`, Appendix A.4). -/
theorem toReal_klDiv_pi_poissonMeasure_eq_poissonVecKL {α : ℝ} (hα : 0 < α)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 < x i) (hc : ∀ i : Fin n, 0 < c i) :
    (InformationTheory.klDiv
      (Measure.pi fun i : Fin n ↦ poissonMeasure ⟨α * x i, (mul_pos hα (hx i)).le⟩)
      (Measure.pi fun i : Fin n ↦ poissonMeasure ⟨α * c i, (mul_pos hα (hc i)).le⟩)).toReal =
      poissonVecKL α x c :=
  toReal_klDiv_pi_poissonMeasure
    (r₁ := fun i ↦ ⟨α * x i, (mul_pos hα (hx i)).le⟩)
    (r₂ := fun i ↦ ⟨α * c i, (mul_pos hα (hc i)).le⟩)
    (fun i ↦ mul_pos hα (hx i)) (fun i ↦ mul_pos hα (hc i))

/-- Algebraic decomposition linking the vector Poisson KL divergence `poissonVecKL` and the
Poisson maximum likelihood loss `poissonMLLoss`:
$\mathrm{poissonVecKL}(\alpha, x, c) + \sum_{i=1}^n (\alpha x_i - y_i) \log c_i =
\mathrm{poissonMLLoss}(\alpha, c, y) + \sum_{i=1}^n (-\alpha x_i + \alpha x_i \log x_i)$. -/
theorem poissonVecKL_add_sum_sub_mul_log {α : ℝ} (hα : 0 < α)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 < x i) (hc : ∀ i : Fin n, 0 < c i)
    (y : EuclideanSpace ℝ (Fin n)) :
    poissonVecKL α x c + ∑ i : Fin n, (α * x i - y i) * Real.log (c i) =
      poissonMLLoss α c y + ∑ i : Fin n, (-α * x i + α * x i * Real.log (x i)) := by
  rw [poissonVecKL_eq_sum hα x c, poissonMLLoss_def, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (hx i).ne' (hc i).ne']
  ring

/-- If $\hat{x}$ achieves no larger Poisson ML loss than $\tilde{x}$ on observation $y$, then
$\mathrm{poissonVecKL}(\alpha, x, \hat{x}) + \sum_{i=1}^n (\alpha x_i - y_i) \log \hat{x}_i \le
\mathrm{poissonVecKL}(\alpha, x, \tilde{x}) + \sum_{i=1}^n (\alpha x_i - y_i) \log \tilde{x}_i$. -/
theorem poissonVecKL_add_sum_le_of_poissonMLLoss_le {α : ℝ} (hα : 0 < α)
    {x xhat xtilde : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 < x i) (hxhat : ∀ i : Fin n, 0 < xhat i)
    (hxtilde : ∀ i : Fin n, 0 < xtilde i)
    {y : EuclideanSpace ℝ (Fin n)}
    (hloss : poissonMLLoss α xhat y ≤ poissonMLLoss α xtilde y) :
    poissonVecKL α x xhat + ∑ i : Fin n, (α * x i - y i) * Real.log (xhat i) ≤
      poissonVecKL α x xtilde + ∑ i : Fin n, (α * x i - y i) * Real.log (xtilde i) := by
  rw [poissonVecKL_add_sum_sub_mul_log hα hx hxhat y,
    poissonVecKL_add_sum_sub_mul_log hα hx hxtilde y]
  linarith

/-- Basic Poisson ML inequality rearranged for the KL divergence on the left-hand side: if
`poissonMLLoss α xhat y ≤ poissonMLLoss α xtilde y`, then
$\mathrm{poissonVecKL}(\alpha, x, \hat{x}) \le \mathrm{poissonVecKL}(\alpha, x, \tilde{x}) +
\sum_{i=1}^n (y_i - \alpha x_i) \log \hat{x}_i -
\sum_{i=1}^n (y_i - \alpha x_i) \log \tilde{x}_i$. -/
theorem poissonVecKL_le_of_poissonMLLoss_le {α : ℝ} (hα : 0 < α)
    {x xhat xtilde : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 < x i) (hxhat : ∀ i : Fin n, 0 < xhat i)
    (hxtilde : ∀ i : Fin n, 0 < xtilde i)
    {y : EuclideanSpace ℝ (Fin n)}
    (hloss : poissonMLLoss α xhat y ≤ poissonMLLoss α xtilde y) :
    poissonVecKL α x xhat ≤
      poissonVecKL α x xtilde +
        ∑ i : Fin n, (y i - α * x i) * Real.log (xhat i) -
        ∑ i : Fin n, (y i - α * x i) * Real.log (xtilde i) := by
  have h := poissonVecKL_add_sum_le_of_poissonMLLoss_le hα hx hxhat hxtilde hloss
  have hneg : ∀ c : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, (α * x i - y i) * Real.log (c i) =
        -∑ i : Fin n, (y i - α * x i) * Real.log (c i) := by
    intro c
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hneg xhat, hneg xtilde] at h
  linarith

end VectorKL

/-! ### 2. Two-sided quadratic bounds on Poisson KL divergence -/

section QuadraticBounds

private theorem hasDerivAt_poissonKL_sub_mul_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ poissonKL a t - c * (t - a) ^ 2)
      ((b - a) * (1 / b - 2 * c)) b := by
  have h_eq : ∀ᶠ t in nhds b,
      poissonKL a t - c * (t - a) ^ 2 =
        t - a + a * Real.log a - a * Real.log t - c * (t - a) ^ 2 := by
    filter_upwards [lt_mem_nhds hb] with t ht
    unfold poissonKL
    rw [Real.log_div ha.ne' ht.ne']
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hd_t : HasDerivAt (fun t : ℝ ↦ t - a + a * Real.log a) 1 b := by
    simpa using (hasDerivAt_id' b).sub_const a |>.add_const (a * Real.log a)
  have hd_log : HasDerivAt (fun t : ℝ ↦ a * Real.log t) (a * b⁻¹) b :=
    (Real.hasDerivAt_log hb.ne').const_mul a
  have hd_sq : HasDerivAt (fun t : ℝ ↦ c * (t - a) ^ 2) (c * (2 * (b - a))) b := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (b - a) ^ 1 * 1) b :=
      ((hasDerivAt_id' b).sub_const a).pow 2
    simpa [pow_one] using h1.const_mul c
  convert (hd_t.sub hd_log).sub hd_sq using 1
  field_simp [hb.ne']

private theorem continuousOn_poissonKL_sub_mul_sq {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (c : ℝ) :
    ContinuousOn (fun t : ℝ ↦ poissonKL a t - c * (t - a) ^ 2) (Set.Icc u v) := by
  unfold poissonKL
  refine ContinuousOn.sub (ContinuousOn.add (continuousOn_id.sub continuousOn_const) ?_) ?_
  · refine continuousOn_const.mul (ContinuousOn.log (continuousOn_const.div continuousOn_id ?_) ?_)
    · intro t ht; exact (hu.trans_le ht.1).ne'
    · intro t ht; exact (div_pos ha (hu.trans_le ht.1)).ne'
  · fun_prop

/-- Master quadratic lower bound on `poissonKL`: for $0 < \alpha_1 \le \alpha_M$ and
$0 < \alpha_2 \le \alpha_M$,
$\frac{(\alpha_2 - \alpha_1)^2}{2 \alpha_M} \le \mathrm{poissonKL}(\alpha_1, \alpha_2)$. -/
theorem div_two_mul_le_poissonKL {α₁ α₂ α_M : ℝ}
    (h₁_pos : 0 < α₁) (h₂_pos : 0 < α₂) (h₁_le : α₁ ≤ α_M) (h₂_le : α₂ ≤ α_M) :
    (α₂ - α₁) ^ 2 / (2 * α_M) ≤ poissonKL α₁ α₂ := by
  have hM_pos : 0 < α_M := h₁_pos.trans_le h₁_le
  let c : ℝ := 1 / (2 * α_M)
  let g : ℝ → ℝ := fun t ↦ poissonKL α₁ t - c * (t - α₁) ^ 2
  suffices h : 0 ≤ g α₂ by
    dsimp [g, c] at h
    have hmul : 1 / (2 * α_M) * (α₂ - α₁) ^ 2 = (α₂ - α₁) ^ 2 / (2 * α_M) :=
      one_div_mul_eq_div (2 * α_M) ((α₂ - α₁) ^ 2)
    linarith
  have hg₀ : g α₁ = 0 := by simp [g]
  rw [← hg₀]
  rcases le_total α₁ α₂ with hle | hle
  · have hmono : MonotoneOn g (Set.Icc α₁ α₂) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ (t - α₁) * (1 / t - 2 * c))
        (convex_Icc α₁ α₂) (continuousOn_poissonKL_sub_mul_sq h₁_pos h₁_pos c) ?_ ?_
      · intro t ht
        exact (hasDerivAt_poissonKL_sub_mul_sq h₁_pos
          (h₁_pos.trans_le (interior_subset ht).1) c).hasDerivWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc α₁ α₂ := interior_subset ht
        have ht_pos : 0 < t := h₁_pos.trans_le ht_mem.1
        have ht_le : t ≤ α_M := ht_mem.2.trans h₂_le
        have h2 : 0 ≤ 1 / t - 2 * c := by
          have : 2 * c = 1 / α_M := by dsimp [c]; field_simp [hM_pos.ne']
          rw [this, sub_nonneg]
          exact one_div_le_one_div_of_le ht_pos ht_le
        exact mul_nonneg (sub_nonneg.mpr ht_mem.1) h2
    exact hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  · have hanti : AntitoneOn g (Set.Icc α₂ α₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ (t - α₁) * (1 / t - 2 * c))
        (convex_Icc α₂ α₁) (continuousOn_poissonKL_sub_mul_sq h₁_pos h₂_pos c) ?_ ?_
      · intro t ht
        exact (hasDerivAt_poissonKL_sub_mul_sq h₁_pos
          (h₂_pos.trans_le (interior_subset ht).1) c).hasDerivWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc α₂ α₁ := interior_subset ht
        have ht_pos : 0 < t := h₂_pos.trans_le ht_mem.1
        have ht_le : t ≤ α_M := ht_mem.2.trans h₁_le
        have h2 : 0 ≤ 1 / t - 2 * c := by
          have : 2 * c = 1 / α_M := by dsimp [c]; field_simp [hM_pos.ne']
          rw [this, sub_nonneg]
          exact one_div_le_one_div_of_le ht_pos ht_le
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht_mem.2) h2
    exact hanti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle

/-- Master quadratic upper bound on `poissonKL`: for $0 < \alpha_m \le \alpha_1, \alpha_2$,
$\mathrm{poissonKL}(\alpha_1, \alpha_2) \le \frac{(\alpha_2 - \alpha_1)^2}{2 \alpha_m}$. -/
theorem poissonKL_le_div_two_mul {α_m α₁ α₂ : ℝ}
    (hm_pos : 0 < α_m) (h₁_ge : α_m ≤ α₁) (h₂_ge : α_m ≤ α₂) :
    poissonKL α₁ α₂ ≤ (α₂ - α₁) ^ 2 / (2 * α_m) := by
  have h₁_pos : 0 < α₁ := hm_pos.trans_le h₁_ge
  have h₂_pos : 0 < α₂ := hm_pos.trans_le h₂_ge
  let c : ℝ := 1 / (2 * α_m)
  let g : ℝ → ℝ := fun t ↦ poissonKL α₁ t - c * (t - α₁) ^ 2
  suffices h : g α₂ ≤ 0 by
    dsimp [g, c] at h
    have hmul : 1 / (2 * α_m) * (α₂ - α₁) ^ 2 = (α₂ - α₁) ^ 2 / (2 * α_m) :=
      one_div_mul_eq_div (2 * α_m) ((α₂ - α₁) ^ 2)
    linarith
  have hg₀ : g α₁ = 0 := by simp [g]
  rw [← hg₀]
  rcases le_total α₁ α₂ with hle | hle
  · have hanti : AntitoneOn g (Set.Icc α₁ α₂) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ (t - α₁) * (1 / t - 2 * c))
        (convex_Icc α₁ α₂) (continuousOn_poissonKL_sub_mul_sq h₁_pos h₁_pos c) ?_ ?_
      · intro t ht
        exact (hasDerivAt_poissonKL_sub_mul_sq h₁_pos
          (h₁_pos.trans_le (interior_subset ht).1) c).hasDerivWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc α₁ α₂ := interior_subset ht
        have ht_ge : α_m ≤ t := h₁_ge.trans ht_mem.1
        have h2 : 1 / t - 2 * c ≤ 0 := by
          have : 2 * c = 1 / α_m := by dsimp [c]; field_simp [hm_pos.ne']
          rw [this, sub_nonpos]
          exact one_div_le_one_div_of_le hm_pos ht_ge
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_mem.1) h2
    exact hanti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  · have hmono : MonotoneOn g (Set.Icc α₂ α₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ (t - α₁) * (1 / t - 2 * c))
        (convex_Icc α₂ α₁) (continuousOn_poissonKL_sub_mul_sq h₁_pos h₂_pos c) ?_ ?_
      · intro t ht
        exact (hasDerivAt_poissonKL_sub_mul_sq h₁_pos
          (h₂_pos.trans_le (interior_subset ht).1) c).hasDerivWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc α₂ α₁ := interior_subset ht
        have ht_ge : α_m ≤ t := h₂_ge.trans ht_mem.1
        have h2 : 1 / t - 2 * c ≤ 0 := by
          have : 2 * c = 1 / α_m := by dsimp [c]; field_simp [hm_pos.ne']
          rw [this, sub_nonpos]
          exact one_div_le_one_div_of_le hm_pos ht_ge
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht_mem.2) h2
    exact hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle

/-- Sharp quadratic Taylor lower bound on `poissonKL`: for
$0 < \alpha_1 \le \alpha_M$ and $0 < \alpha_2 \le \alpha_M$,
$\frac{\alpha_1}{2 \alpha_M^2} (\alpha_2 - \alpha_1)^2 \le
\mathrm{poissonKL}(\alpha_1, \alpha_2)$. -/
theorem poissonKL_ge_div_two_mul_sq {α₁ α₂ α_M : ℝ}
    (h₁_pos : 0 < α₁) (h₂_pos : 0 < α₂) (h₁_le : α₁ ≤ α_M) (h₂_le : α₂ ≤ α_M) :
    (α₁ / (2 * α_M ^ 2)) * (α₂ - α₁) ^ 2 ≤ poissonKL α₁ α₂ := by
  have hM_pos : 0 < α_M := h₁_pos.trans_le h₁_le
  refine le_trans ?_ (div_two_mul_le_poissonKL h₁_pos h₂_pos h₁_le h₂_le)
  have hcoeff : α₁ / (2 * α_M ^ 2) ≤ 1 / (2 * α_M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc
    (α₁ / (2 * α_M ^ 2)) * (α₂ - α₁) ^ 2
      ≤ (1 / (2 * α_M)) * (α₂ - α₁) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ = (α₂ - α₁) ^ 2 / (2 * α_M) := by ring

/-- Sharp quadratic Taylor upper bound on `poissonKL`: for
$0 < \alpha_m \le \alpha_1$ and $\alpha_m \le \alpha_2$,
$\mathrm{poissonKL}(\alpha_1, \alpha_2) \le
\frac{\alpha_1}{2 \alpha_m^2} (\alpha_2 - \alpha_1)^2$. -/
theorem poissonKL_le_div_two_mul_sq {α_m α₁ α₂ : ℝ}
    (hm_pos : 0 < α_m) (h₁_ge : α_m ≤ α₁) (h₂_ge : α_m ≤ α₂) :
    poissonKL α₁ α₂ ≤ (α₁ / (2 * α_m ^ 2)) * (α₂ - α₁) ^ 2 := by
  refine (poissonKL_le_div_two_mul hm_pos h₁_ge h₂_ge).trans ?_
  have hcoeff : 1 / (2 * α_m) ≤ α₁ / (2 * α_m ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc
    (α₂ - α₁) ^ 2 / (2 * α_m)
      = (1 / (2 * α_m)) * (α₂ - α₁) ^ 2 := by ring
    _ ≤ (α₁ / (2 * α_m ^ 2)) * (α₂ - α₁) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- Uniform sharp quadratic lower bound on `poissonKL`: for
$0 < \alpha_m \le \alpha_1, \alpha_2 \le \alpha_M$,
$\frac{\alpha_m}{2 \alpha_M^2} (\alpha_2 - \alpha_1)^2 \le
\mathrm{poissonKL}(\alpha_1, \alpha_2)$. -/
theorem mul_sq_div_two_mul_sq_le_poissonKL {α_m α₁ α₂ α_M : ℝ}
    (hm_pos : 0 < α_m) (h₁_ge : α_m ≤ α₁) (h₁_le : α₁ ≤ α_M)
    (h₂_ge : α_m ≤ α₂) (h₂_le : α₂ ≤ α_M) :
    (α_m / (2 * α_M ^ 2)) * (α₂ - α₁) ^ 2 ≤ poissonKL α₁ α₂ := by
  have h₁_pos : 0 < α₁ := hm_pos.trans_le h₁_ge
  have h₂_pos : 0 < α₂ := hm_pos.trans_le h₂_ge
  have hM_pos : 0 < α_M := h₁_pos.trans_le h₁_le
  refine le_trans ?_ (poissonKL_ge_div_two_mul_sq h₁_pos h₂_pos h₁_le h₂_le)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_right h₁_ge (by positivity)

/-- Uniform sharp quadratic upper bound on `poissonKL`: for
$0 < \alpha_m \le \alpha_1, \alpha_2 \le \alpha_M$,
$\mathrm{poissonKL}(\alpha_1, \alpha_2) \le
\frac{\alpha_M}{2 \alpha_m^2} (\alpha_2 - \alpha_1)^2$. -/
theorem poissonKL_le_mul_sq_div_two_mul_sq {α_m α₁ α₂ α_M : ℝ}
    (hm_pos : 0 < α_m) (h₁_ge : α_m ≤ α₁) (h₁_le : α₁ ≤ α_M)
    (h₂_ge : α_m ≤ α₂) :
    poissonKL α₁ α₂ ≤ (α_M / (2 * α_m ^ 2)) * (α₂ - α₁) ^ 2 := by
  refine (poissonKL_le_div_two_mul_sq hm_pos h₁_ge h₂_ge).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_right h₁_le (by positivity)

/-- Two-sided quadratic bounds on scalar Poisson KL divergence: if
$0 < \alpha_m \le \alpha_1, \alpha_2 \le \alpha_M$, then
$\left(\frac{\alpha_m}{\alpha_M}\right)^2 \frac{(\alpha_2 - \alpha_1)^2}{2 \alpha_1} \le
\mathrm{poissonKL}(\alpha_1, \alpha_2) \le
\left(\frac{\alpha_M}{\alpha_m}\right)^2 \frac{(\alpha_2 - \alpha_1)^2}{2 \alpha_1}$. -/
theorem lemma1_poissonKL_bounds {α_m α₁ α₂ α_M : ℝ}
    (hm_pos : 0 < α_m) (h₁_ge : α_m ≤ α₁) (h₁_le : α₁ ≤ α_M)
    (h₂_ge : α_m ≤ α₂) (h₂_le : α₂ ≤ α_M) :
    (α_m / α_M) ^ 2 * ((α₂ - α₁) ^ 2 / (2 * α₁)) ≤ poissonKL α₁ α₂ ∧
      poissonKL α₁ α₂ ≤ (α_M / α_m) ^ 2 * ((α₂ - α₁) ^ 2 / (2 * α₁)) := by
  have h₁_pos : 0 < α₁ := hm_pos.trans_le h₁_ge
  have h₂_pos : 0 < α₂ := hm_pos.trans_le h₂_ge
  have hM_pos : 0 < α_M := h₁_pos.trans_le h₁_le
  constructor
  · refine le_trans ?_ (poissonKL_ge_div_two_mul_sq h₁_pos h₂_pos h₁_le h₂_le)
    have hcoeff : (α_m / α_M) ^ 2 / (2 * α₁) ≤ α₁ / (2 * α_M ^ 2) := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : α_m ^ 2 ≤ α₁ ^ 2 := by nlinarith
      nlinarith [sq_nonneg α_M]
    calc
      (α_m / α_M) ^ 2 * ((α₂ - α₁) ^ 2 / (2 * α₁))
        = ((α_m / α_M) ^ 2 / (2 * α₁)) * (α₂ - α₁) ^ 2 := by ring
      _ ≤ (α₁ / (2 * α_M ^ 2)) * (α₂ - α₁) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  · refine (poissonKL_le_div_two_mul_sq hm_pos h₁_ge h₂_ge).trans ?_
    have hcoeff : α₁ / (2 * α_m ^ 2) ≤ (α_M / α_m) ^ 2 / (2 * α₁) := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : α₁ ^ 2 ≤ α_M ^ 2 := by nlinarith
      nlinarith [sq_nonneg α_m]
    calc
      (α₁ / (2 * α_m ^ 2)) * (α₂ - α₁) ^ 2
        ≤ ((α_M / α_m) ^ 2 / (2 * α₁)) * (α₂ - α₁) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = (α_M / α_m) ^ 2 * ((α₂ - α₁) ^ 2 / (2 * α₁)) := by ring

/-- Two-sided quadratic bounds stated directly for the measure-theoretic Kullback–Leibler
divergence `InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂)`. -/
theorem lemma1_klDiv_poissonMeasure_bounds {α_m α_M : ℝ} {r₁ r₂ : ℝ≥0}
    (hm_pos : 0 < α_m) (h₁_ge : α_m ≤ (r₁ : ℝ)) (h₁_le : (r₁ : ℝ) ≤ α_M)
    (h₂_ge : α_m ≤ (r₂ : ℝ)) (h₂_le : (r₂ : ℝ) ≤ α_M) :
    (α_m / α_M) ^ 2 * (((r₂ : ℝ) - (r₁ : ℝ)) ^ 2 / (2 * (r₁ : ℝ))) ≤
        (InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂)).toReal ∧
      (InformationTheory.klDiv (poissonMeasure r₁) (poissonMeasure r₂)).toReal ≤
        (α_M / α_m) ^ 2 * (((r₂ : ℝ) - (r₁ : ℝ)) ^ 2 / (2 * (r₁ : ℝ))) := by
  have hr₁ : 0 < r₁ := NNReal.coe_pos.mp (hm_pos.trans_le h₁_ge)
  have hr₂ : 0 < r₂ := NNReal.coe_pos.mp (hm_pos.trans_le h₂_ge)
  rw [toReal_klDiv_poissonMeasure hr₁ hr₂]
  exact lemma1_poissonKL_bounds hm_pos h₁_ge h₁_le h₂_ge h₂_le

variable {n : ℕ}

private theorem poissonVecKL_ge_of_coord_lower {α x_min x_max K : ℝ}
    (hα : 0 < α)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c)
    (hcoord : ∀ a b : ℝ,
      x_min < a → a < x_max → α * x_min ≤ α * a → α * a ≤ α * x_max →
      α * x_min ≤ α * b → α * b ≤ α * x_max →
      K * (a - b) ^ 2 ≤ poissonKL (α * a) (α * b)) :
    K * ‖x - c‖ ^ 2 ≤ poissonVecKL α x c := by
  rw [norm_sub_sq_eq_sum, Finset.mul_sum, poissonVecKL_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hxi₁, hxi₂⟩ := Set.mem_Ioo.mp (hx i)
  obtain ⟨hci₁, hci₂⟩ := Set.mem_Ioo.mp (hc i)
  exact hcoord (x i) (c i) hxi₁ hxi₂
    (mul_le_mul_of_nonneg_left hxi₁.le hα.le)
    (mul_le_mul_of_nonneg_left hxi₂.le hα.le)
    (mul_le_mul_of_nonneg_left hci₁.le hα.le)
    (mul_le_mul_of_nonneg_left hci₂.le hα.le)

private theorem poissonVecKL_le_of_coord_upper {α x_min x_max K : ℝ}
    (hα : 0 < α)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c)
    (hcoord : ∀ a b : ℝ,
      x_min < a → a < x_max → α * x_min ≤ α * a → α * a ≤ α * x_max →
      α * x_min ≤ α * b → α * b ≤ α * x_max →
      poissonKL (α * a) (α * b) ≤ K * (a - b) ^ 2) :
    poissonVecKL α x c ≤ K * ‖x - c‖ ^ 2 := by
  rw [norm_sub_sq_eq_sum, Finset.mul_sum, poissonVecKL_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hxi₁, hxi₂⟩ := Set.mem_Ioo.mp (hx i)
  obtain ⟨hci₁, hci₂⟩ := Set.mem_Ioo.mp (hc i)
  exact hcoord (x i) (c i) hxi₁ hxi₂
    (mul_le_mul_of_nonneg_left hxi₁.le hα.le)
    (mul_le_mul_of_nonneg_left hxi₂.le hα.le)
    (mul_le_mul_of_nonneg_left hci₁.le hα.le)
    (mul_le_mul_of_nonneg_left hci₂.le hα.le)

/-- Vector Poisson KL lower bound over an open box: for $\alpha > 0$, $0 < x_{\min}$, and
$x, c \in (x_{\min}, x_{\max})^n$,
$\frac{x_{\min}^2}{2 x_{\max}^3} \alpha \|x - c\|_2^2 \le
\mathrm{poissonVecKL}(\alpha, x, c)$. -/
theorem lemma1_poissonVecKL_lower_bound {α x_min x_max : ℝ}
    (hα : 0 < α) (hxmin : 0 < x_min)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) :
    ((x_min ^ 2 / (2 * x_max ^ 3)) * α) * ‖x - c‖ ^ 2 ≤ poissonVecKL α x c := by
  refine poissonVecKL_ge_of_coord_lower hα hx hc fun a b ha₁ ha₂ h₁_ge h₁_le h₂_ge h₂_le ↦ ?_
  have ha_pos : 0 < a := hxmin.trans ha₁
  have hxmax : 0 < x_max := ha_pos.trans ha₂
  have hlem := (lemma1_poissonKL_bounds (mul_pos hα hxmin) h₁_ge h₁_le h₂_ge h₂_le).1
  refine le_trans ?_ hlem
  rw [mul_div_mul_left x_min x_max hα.ne',
    show (α * b - α * a) ^ 2 = α ^ 2 * (a - b) ^ 2 by ring]
  have hdenom : (x_min / x_max) ^ 2 * (α ^ 2 * (a - b) ^ 2 / (2 * (α * x_max))) ≤
      (x_min / x_max) ^ 2 * (α ^ 2 * (a - b) ^ 2 / (2 * (α * a))) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine le_trans (le_of_eq ?_) hdenom
  field_simp [hα.ne', hxmax.ne']

/-- Vector Poisson KL upper bound over an open box: for $\alpha > 0$, $0 < x_{\min}$, and
$x, c \in (x_{\min}, x_{\max})^n$,
$\mathrm{poissonVecKL}(\alpha, x, c) \le
\frac{x_{\max}^2}{2 x_{\min}^3} \alpha \|x - c\|_2^2$. -/
theorem lemma1_poissonVecKL_upper_bound {α x_min x_max : ℝ}
    (hα : 0 < α) (hxmin : 0 < x_min)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) :
    poissonVecKL α x c ≤ ((x_max ^ 2 / (2 * x_min ^ 3)) * α) * ‖x - c‖ ^ 2 := by
  refine poissonVecKL_le_of_coord_upper hα hx hc fun a b ha₁ _ h₁_ge h₁_le h₂_ge h₂_le ↦ ?_
  have ha_pos : 0 < a := hxmin.trans ha₁
  have hlem := (lemma1_poissonKL_bounds (mul_pos hα hxmin) h₁_ge h₁_le h₂_ge h₂_le).2
  refine hlem.trans ?_
  rw [mul_div_mul_left x_max x_min hα.ne',
    show (α * b - α * a) ^ 2 = α ^ 2 * (a - b) ^ 2 by ring]
  have hdenom : (x_max / x_min) ^ 2 * (α ^ 2 * (a - b) ^ 2 / (2 * (α * a))) ≤
      (x_max / x_min) ^ 2 * (α ^ 2 * (a - b) ^ 2 / (2 * (α * x_min))) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine hdenom.trans (le_of_eq ?_)
  field_simp [hα.ne', hxmin.ne']

/-- Sharp quadratic vector lower bound on `poissonVecKL`: for $\alpha > 0$, $0 < x_{\min}$, and
$x, c \in (x_{\min}, x_{\max})^n$,
$\frac{x_{\min}}{2 x_{\max}^2} \alpha \|x - c\|_2^2 \le
\mathrm{poissonVecKL}(\alpha, x, c)$. -/
theorem sharp_poissonVecKL_lower_bound {α x_min x_max : ℝ}
    (hα : 0 < α) (hxmin : 0 < x_min)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) :
    ((x_min / (2 * x_max ^ 2)) * α) * ‖x - c‖ ^ 2 ≤ poissonVecKL α x c := by
  refine poissonVecKL_ge_of_coord_lower hα hx hc fun a b ha₁ ha₂ h₁_ge h₁_le h₂_ge h₂_le ↦ ?_
  have hxmax : 0 < x_max := hxmin.trans (ha₁.trans ha₂)
  have hlem := mul_sq_div_two_mul_sq_le_poissonKL (mul_pos hα hxmin) h₁_ge h₁_le h₂_ge h₂_le
  refine le_trans (le_of_eq ?_) hlem
  field_simp [hα.ne', hxmax.ne']
  ring

/-- Sharp quadratic vector upper bound on `poissonVecKL`: for $\alpha > 0$, $0 < x_{\min}$, and
$x, c \in (x_{\min}, x_{\max})^n$,
$\mathrm{poissonVecKL}(\alpha, x, c) \le
\frac{x_{\max}}{2 x_{\min}^2} \alpha \|x - c\|_2^2$. -/
theorem sharp_poissonVecKL_upper_bound {α x_min x_max : ℝ}
    (hα : 0 < α) (hxmin : 0 < x_min)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) :
    poissonVecKL α x c ≤ ((x_max / (2 * x_min ^ 2)) * α) * ‖x - c‖ ^ 2 := by
  refine poissonVecKL_le_of_coord_upper hα hx hc fun a b _ _ h₁_ge h₁_le h₂_ge _ ↦ ?_
  have hlem := poissonKL_le_mul_sq_div_two_mul_sq (mul_pos hα hxmin) h₁_ge h₁_le h₂_ge
  refine hlem.trans (le_of_eq ?_)
  field_simp [hα.ne', hxmin.ne']
  ring

end QuadraticBounds

end

end Papers.arxiv_2506_12693

end
