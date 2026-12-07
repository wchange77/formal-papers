module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Cao, Hongfei Zhu, Yuping Zhao, Dou
   Li, "Nonuniform Quantized Decoder for Polar Codes with Minimum Distortion Quantizer",
   arXiv:2011.07202 (v1), https://arxiv.org/abs/2011.07202v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# BPSK-AWGN Channel LLR Distribution and Quantized Density Evolution

Formalizes Section III (System Model and AWGN LLR distribution) and Section IV-A (Quantized
Density Evolution) of `CL.tex` (`arXiv:2011.07202v1`).

## Main declarations

* `minSumF`, `minSumG`, `bpskSymbol`: self-contained min-sum operations and BPSK mapping.
* `awgnDensity`, `awgnLLR`, `awgnDensity_pos`, `log_awgnDensity_ratio`, `awgnOutputMeasure`,
  `map_awgnLLR_awgnOutputMeasure`, `awgnLLRMixture`, `isProbabilityMeasure_awgnLLRMixture`:
  AWGN transition density, exact LLR $(2/\sigma^2)y$, Gaussian pushforwards, and bimodal mixture.
* `uniformGridMap`, `uniformGridRep`, `discretizeMeasure`, `isProbDist_discretizeMeasure`,
  `discretizePMF`, `concatQuantizer`, `range_concatQuantizer_subset`: uniform pre-quantizer,
  `IsProbDist` discretization, and $K$-level concatenated quantizer.
* `uniformZMod2`, `deStepF`, `deStepG`, `qdeStepF`, `qdeStepG`, `toReal_deStepF_apply`,
  `toReal_deStepG_apply`, `toReal_qdeStepF_apply`, `unquantizedSupportF`, `unquantizedSupportG`,
  `card_le_unquantizedSupportF`, `max_card_le_unquantizedSupportG`, `support_qdeStepF_subset`,
  `ncard_support_qdeStepF_le`, `support_qdeStepG_subset`, `ncard_support_qdeStepG_le`:
  quantized density evolution, exact finite-sum laws, support growth, and compression bounds.
* `symTwoPointPMF`, `deStepF_symTwoPointPMF`, `toReal_deStepG_symTwoPointPMF_two`,
  `toReal_deStepG_symTwoPointPMF_zero`, `toReal_deStepG_symTwoPointPMF_neg_two`,
  `support_deStepG_symTwoPointPMF`: symmetric two-point LLR witness.

## Source correspondence

Corresponds to `CL.tex` (`arXiv:2011.07202v1`):
* Section II-B, Eqs. (3)–(4): `minSumF`, `minSumG`.
* Section III, Eq. (7): `bpskSymbol`, `awgnDensity`, `awgnLLR`,
  `log_awgnDensity_ratio`, `awgnOutputMeasure`, `map_awgnLLR_awgnOutputMeasure`, `awgnLLRMixture`,
  `uniformGridMap`, `discretizeMeasure`, `concatQuantizer`.
* Section IV-A, Eqs. (8)–(11): `deStepF`, `deStepG`, `qdeStepF`, `qdeStepG`,
  `toReal_deStepF_apply`, `toReal_deStepG_apply`, support growth and compression bounds.

## Formalization Notes

Section III, Eq. (7) of `CL.tex` (`arXiv:2011.07202v1`) writes $\mathrm{LLR}(y) = \sigma^2 y$
instead of $(2/\sigma^2)y$ (the next paragraph gives the correct means $\pm 2/\sigma^2$ and
variance $4/\sigma^2$). Section IV-A also indexes inputs with Stage $i$ instead of $i - 1$ and
omits the bounding-element hypothesis needed for cardinality monotonicity under `minSumF`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2011_07202

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ u : ZMod 2, f u = f 0 + f 1 := Fin.sum_univ_two f

/-! ### Min-Sum Node Operations and BPSK Modulation -/

section MinSumAndBPSK

/-- Min-sum check-node operation $f(a, b) = \mathrm{sign}(a)\,\mathrm{sign}(b)\,\min(|a|, |b|)$. -/
noncomputable def minSumF (a b : ℝ) : ℝ := Real.sign a * Real.sign b * min |a| |b|
lemma minSumF_def : minSumF = fun a b ↦ Real.sign a * Real.sign b * min |a| |b| := rfl
@[simp, grind =] lemma minSumF_apply (a b : ℝ) :
    minSumF a b = Real.sign a * Real.sign b * min |a| |b| := rfl

private lemma sign_mul_abs (a : ℝ) : Real.sign a * |a| = a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, abs_of_neg ha]; ring
  · simp
  · rw [Real.sign_of_pos ha, abs_of_pos ha, one_mul]

/-- When $|a| \le |b|$, `minSumF a b` reduces to $\mathrm{sign}(b) \cdot a$. -/
lemma minSumF_eq_sign_mul {a b : ℝ} (hab : |a| ≤ |b|) : minSumF a b = Real.sign b * a := by
  rw [minSumF_apply, min_eq_left hab]
  calc
    Real.sign a * Real.sign b * |a| = Real.sign b * (Real.sign a * |a|) := by ring
    _ = Real.sign b * a := by rw [sign_mul_abs]

/-- BPSK modulation map sending bit $0 \in \mathbb{Z}/2\mathbb{Z}$ to $+1$ and $1$ to $-1$. -/
def bpskSymbol (x : ZMod 2) : ℝ := if x = 0 then 1 else -1
lemma bpskSymbol_def : bpskSymbol = fun x ↦ if x = 0 then (1 : ℝ) else -1 := rfl
@[simp, grind =] lemma bpskSymbol_apply (x : ZMod 2) :
    bpskSymbol x = if x = 0 then 1 else -1 := rfl
lemma bpskSymbol_zero : bpskSymbol 0 = 1 := by simp
lemma bpskSymbol_one : bpskSymbol 1 = -1 := by simp

/-- Min-sum variable-node operation $g(a, b, u) = (-1)^u a + b$ for
$u \in \mathbb{Z}/2\mathbb{Z}$. -/
def minSumG (a b : ℝ) (u : ZMod 2) : ℝ := (if u = 0 then (1 : ℝ) else -1) * a + b
lemma minSumG_def : minSumG = fun a b u ↦ (if u = 0 then (1 : ℝ) else -1) * a + b := rfl
@[simp, grind =] lemma minSumG_apply (a b : ℝ) (u : ZMod 2) :
    minSumG a b u = (if u = 0 then (1 : ℝ) else -1) * a + b := rfl

/-- For fixed $k$ and $u$, $n \mapsto g(n, k, u)$ is injective. -/
lemma minSumG_injective_left (k : ℝ) (u : ZMod 2) :
    Function.Injective (fun n ↦ minSumG n k u) := by
  intro n₁ n₂ h; simp only [minSumG_apply, add_left_inj] at h; split_ifs at h <;> linarith

/-- For fixed $n$ and $u$, $k \mapsto g(n, k, u)$ is injective. -/
lemma minSumG_injective_right (n : ℝ) (u : ZMod 2) :
    Function.Injective (fun k ↦ minSumG n k u) := by
  intro k₁ k₂ h; simpa only [minSumG_apply, add_right_inj] using h

end MinSumAndBPSK

/-! ### AWGN Transition Density, Exact LLR, and Gaussian Pushforward -/

section AWGNChannel

/-- Transition density of the real AWGN channel with standard deviation $\sigma$ and symbol $s$. -/
noncomputable def awgnDensity (σ s y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - s) ^ 2 / (2 * σ ^ 2))
lemma awgnDensity_def : awgnDensity = fun σ s y ↦
    (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - s) ^ 2 / (2 * σ ^ 2)) := rfl
@[simp, grind =] lemma awgnDensity_apply (σ s y : ℝ) : awgnDensity σ s y =
    (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - s) ^ 2 / (2 * σ ^ 2)) := rfl

/-- For $\sigma > 0$, the AWGN transition density is everywhere strictly positive. -/
lemma awgnDensity_pos {σ : ℝ} (hσ : 0 < σ) (s y : ℝ) : 0 < awgnDensity σ s y := by
  rw [awgnDensity_apply]; positivity

/-- For $\sigma > 0$, `awgnDensity σ s` agrees with `ProbabilityTheory.gaussianPDFReal`. -/
lemma awgnDensity_eq_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) (s y : ℝ) :
    awgnDensity σ s y = gaussianPDFReal s (NNReal.mk (σ ^ 2) (sq_nonneg σ)) y := by
  rw [awgnDensity_apply, gaussianPDFReal]
  have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  simp only [NNReal.coe_mk, hsqrt]

/-- Exact channel LLR converter $y \mapsto (2 / \sigma^2) y$ for BPSK over AWGN($\sigma^2$). -/
noncomputable def awgnLLR (σ y : ℝ) : ℝ := (2 / σ ^ 2) * y
lemma awgnLLR_def : awgnLLR = fun σ y ↦ (2 / σ ^ 2) * y := rfl
@[simp, grind =] lemma awgnLLR_apply (σ y : ℝ) : awgnLLR σ y = (2 / σ ^ 2) * y := rfl

/-- For $\sigma > 0$, $\ln(p(y \mid s = +1) / p(y \mid s = -1))$ equals $(2 / \sigma^2) y$. -/
theorem log_awgnDensity_ratio {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Real.log (awgnDensity σ 1 y / awgnDensity σ (-1) y) = awgnLLR σ y := by
  have hnorm : (Real.sqrt (2 * Real.pi) * σ)⁻¹ ≠ 0 := by positivity
  have hσne : σ ≠ 0 := hσ.ne'
  have hratio : awgnDensity σ 1 y / awgnDensity σ (-1) y = Real.exp (awgnLLR σ y) := by
    rw [awgnDensity_apply, awgnDensity_apply, mul_div_mul_left _ _ hnorm, ← Real.exp_sub,
      awgnLLR_apply]
    congr 1; field_simp; ring
  rw [hratio, Real.log_exp]

/-- Conditional AWGN output law given BPSK input $x \in \mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def awgnOutputMeasure (σ : ℝ) (x : ZMod 2) : Measure ℝ :=
  gaussianReal (bpskSymbol x) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
lemma awgnOutputMeasure_def : awgnOutputMeasure = fun σ x ↦
    gaussianReal (bpskSymbol x) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := rfl
@[simp, grind =] lemma awgnOutputMeasure_apply (σ : ℝ) (x : ZMod 2) : awgnOutputMeasure σ x =
    gaussianReal (bpskSymbol x) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := rfl

lemma isProbabilityMeasure_awgnOutputMeasure (σ : ℝ) (x : ZMod 2) :
    IsProbabilityMeasure (awgnOutputMeasure σ x) := by rw [awgnOutputMeasure_apply]; infer_instance

/-- For $\sigma > 0$, pushing forward `awgnOutputMeasure σ x` by `awgnLLR σ` yields
$\mathcal{N}(\pm 2 / \sigma^2, 4 / \sigma^2)$. -/
theorem map_awgnLLR_awgnOutputMeasure {σ : ℝ} (hσ : 0 < σ) (x : ZMod 2) :
    (awgnOutputMeasure σ x).map (awgnLLR σ) =
      gaussianReal (bpskSymbol x * (2 / σ ^ 2)) (NNReal.mk (4 / σ ^ 2) (by positivity)) := by
  rw [awgnOutputMeasure_apply]
  have hfun : (awgnLLR σ : ℝ → ℝ) = fun y ↦ (0 : ℝ) + (2 / σ ^ 2) * y := by
    ext y; simp [awgnLLR_apply]
  rw [hfun, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  have hmean : 0 + (2 / σ ^ 2) * bpskSymbol x = bpskSymbol x * (2 / σ ^ 2) := by ring
  have hvar : NNReal.mk ((2 / σ ^ 2) ^ 2) (sq_nonneg _) * NNReal.mk (σ ^ 2) (sq_nonneg σ) =
      NNReal.mk (4 / σ ^ 2) (by positivity) := by
    apply NNReal.coe_injective; have hσne : σ ≠ 0 := hσ.ne'
    simp only [NNReal.coe_mul, NNReal.coe_mk]; field_simp; ring
  rw [hmean, hvar]

/-- Unconditioned bimodal Gaussian mixture law of the AWGN LLR under equiprobable BPSK. -/
noncomputable def awgnLLRMixture (σ : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • gaussianReal (2 / σ ^ 2) (NNReal.mk (4 / σ ^ 2) (by positivity)) +
    (1 / 2 : ℝ≥0∞) • gaussianReal (-(2 / σ ^ 2)) (NNReal.mk (4 / σ ^ 2) (by positivity))
lemma awgnLLRMixture_def : awgnLLRMixture = fun σ ↦
    (1 / 2 : ℝ≥0∞) • gaussianReal (2 / σ ^ 2) (NNReal.mk (4 / σ ^ 2) (by positivity)) +
      (1 / 2 : ℝ≥0∞) • gaussianReal (-(2 / σ ^ 2)) (NNReal.mk (4 / σ ^ 2) (by positivity)) := rfl
@[simp, grind =] lemma awgnLLRMixture_apply (σ : ℝ) : awgnLLRMixture σ =
    (1 / 2 : ℝ≥0∞) • gaussianReal (2 / σ ^ 2) (NNReal.mk (4 / σ ^ 2) (by positivity)) +
      (1 / 2 : ℝ≥0∞) • gaussianReal (-(2 / σ ^ 2)) (NNReal.mk (4 / σ ^ 2) (by positivity)) := rfl

/-- The unconditioned bimodal Gaussian LLR mixture is a probability measure. -/
theorem isProbabilityMeasure_awgnLLRMixture (σ : ℝ) : IsProbabilityMeasure (awgnLLRMixture σ) := by
  refine ⟨?_⟩
  rw [awgnLLRMixture_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- For $\sigma > 0$, `awgnLLRMixture σ` is the equiprobable average of conditional LLR laws. -/
theorem awgnLLRMixture_eq_average {σ : ℝ} (hσ : 0 < σ) : awgnLLRMixture σ =
    ∑ x : ZMod 2, (1 / 2 : ℝ≥0∞) • ((awgnOutputMeasure σ x).map (awgnLLR σ)) := by
  rw [sum_zmod_two, awgnLLRMixture_apply, map_awgnLLR_awgnOutputMeasure hσ 0,
    map_awgnLLR_awgnOutputMeasure hσ 1, bpskSymbol_zero, bpskSymbol_one, one_mul, neg_one_mul]

end AWGNChannel

/-! ### Uniform Pre-Quantizer and Concatenated Quantizer -/

section PreQuantizer

/-- Uniform $M_0$-level pre-quantizer partitioning $[-B, B]$ into $M_0$ intervals. -/
noncomputable def uniformGridMap (B : ℝ) (M₀ : ℕ) (hM₀ : 0 < M₀) (y : ℝ) : Fin M₀ :=
  ⟨min ⌊((y + B) / (2 * B)) * (M₀ : ℝ)⌋₊ (M₀ - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM₀ Nat.one_pos)⟩
lemma uniformGridMap_def (B : ℝ) (M₀ : ℕ) (hM₀ : 0 < M₀) :
    uniformGridMap B M₀ hM₀ = fun y ↦ ⟨min ⌊((y + B) / (2 * B)) * (M₀ : ℝ)⌋₊ (M₀ - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM₀ Nat.one_pos)⟩ := rfl
@[simp, grind =] lemma uniformGridMap_apply (B : ℝ) (M₀ : ℕ) (hM₀ : 0 < M₀) (y : ℝ) :
    uniformGridMap B M₀ hM₀ y = ⟨min ⌊((y + B) / (2 * B)) * (M₀ : ℝ)⌋₊ (M₀ - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM₀ Nat.one_pos)⟩ := rfl

/-- The uniform pre-quantizer `uniformGridMap B M₀ hM₀` is Borel measurable. -/
lemma measurable_uniformGridMap (B : ℝ) (M₀ : ℕ) (hM₀ : 0 < M₀) :
    Measurable (uniformGridMap B M₀ hM₀) := by
  let g : ℕ → Fin M₀ := fun n ↦
    ⟨min n (M₀ - 1), Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM₀ Nat.one_pos)⟩
  exact (measurable_from_top (f := g)).comp (Nat.measurable_floor.comp (by fun_prop))

/-- For $B > 0$, `uniformGridMap B M₀ hM₀ y` assigns bin $i$ whenever $y$ lies in the $i$-th
half-open bin $[-B + i \cdot \frac{2B}{M_0}, -B + (i + 1) \cdot \frac{2B}{M_0})$. -/
lemma uniformGridMap_eq_of_mem_bin {B : ℝ} (hB : 0 < B) (M₀ : ℕ) (hM₀ : 0 < M₀) (i : Fin M₀)
    {y : ℝ} (hy₁ : -B + (i : ℝ) * (2 * B / M₀) ≤ y)
    (hy₂ : y < -B + ((i : ℝ) + 1) * (2 * B / M₀)) :
    uniformGridMap B M₀ hM₀ y = i := by
  have hMpos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hB2 : 0 < 2 * B := by positivity
  have hlo : (i : ℝ) ≤ ((y + B) / (2 * B)) * (M₀ : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hB2]
    have hmul : (i : ℝ) * (2 * B / M₀) * M₀ = (i : ℝ) * (2 * B) := by field_simp [hMpos.ne']
    linarith [mul_le_mul_of_nonneg_right hy₁ hMpos.le]
  have hhi : ((y + B) / (2 * B)) * (M₀ : ℝ) < (i : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hB2]
    have hmul : ((i : ℝ) + 1) * (2 * B / M₀) * M₀ = ((i : ℝ) + 1) * (2 * B) := by
      field_simp [hMpos.ne']
    linarith [mul_lt_mul_of_pos_right hy₂ hMpos]
  have hfl : ⌊((y + B) / (2 * B)) * (M₀ : ℝ)⌋₊ = i.val := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i.val) hlo)]; exact ⟨hlo, hhi⟩
  apply Fin.ext; change min ⌊((y + B) / (2 * B)) * (M₀ : ℝ)⌋₊ (M₀ - 1) = i.val
  rw [hfl, min_eq_left (Nat.le_sub_one_of_lt i.isLt)]

/-- Bin midpoint representative values for the uniform pre-quantizer on $[-B, B]$. -/
noncomputable def uniformGridRep (B : ℝ) (M₀ : ℕ) (i : Fin M₀) : ℝ :=
  -B + ((i.val : ℝ) + 1 / 2) * (2 * B / M₀)
lemma uniformGridRep_def (B : ℝ) (M₀ : ℕ) :
    uniformGridRep B M₀ = fun i : Fin M₀ ↦ -B + ((i.val : ℝ) + 1 / 2) * (2 * B / M₀) := rfl
@[simp, grind =] lemma uniformGridRep_apply (B : ℝ) (M₀ : ℕ) (i : Fin M₀) :
    uniformGridRep B M₀ i = -B + ((i.val : ℝ) + 1 / 2) * (2 * B / M₀) := rfl

/-- Discretized probability vector on `Fin M₀` induced by pushing forward $\mu$ along $q_0$. -/
noncomputable def discretizeMeasure {M₀ : ℕ} (μ : Measure ℝ) (q₀ : ℝ → Fin M₀) : Fin M₀ → ℝ :=
  fun i ↦ μ.real (q₀ ⁻¹' {i})
lemma discretizeMeasure_def {M₀ : ℕ} (μ : Measure ℝ) (q₀ : ℝ → Fin M₀) :
    discretizeMeasure μ q₀ = fun i ↦ μ.real (q₀ ⁻¹' {i}) := rfl
@[simp, grind =] lemma discretizeMeasure_apply {M₀ : ℕ} (μ : Measure ℝ) (q₀ : ℝ → Fin M₀)
    (i : Fin M₀) : discretizeMeasure μ q₀ i = μ.real (q₀ ⁻¹' {i}) := rfl

/-- Discretizing any probability measure on $\mathbb{R}$ along a measurable quantizer
$q_0 : \mathbb{R} \to \mathrm{Fin}\,M_0$ yields a `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_discretizeMeasure {M₀ : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q₀ : ℝ → Fin M₀) (hq₀ : Measurable q₀) : IsProbDist (discretizeMeasure μ q₀) := by
  rw [isProbDist_iff]; refine ⟨fun i ↦ measureReal_nonneg, ?_⟩
  have hsum : (∑ i : Fin M₀, μ.real (q₀ ⁻¹' {i})) =
      μ.real (q₀ ⁻¹' (Finset.univ : Finset (Fin M₀))) :=
    sum_measureReal_preimage_singleton Finset.univ
      (fun i _ ↦ hq₀ (MeasurableSet.singleton i)) (fun _ _ ↦ measure_ne_top μ _)
  simpa only [discretizeMeasure_apply, Finset.coe_univ, Set.preimage_univ,
    Measure.real, measure_univ, ENNReal.toReal_one] using hsum

/-- Probability mass function on `Fin M₀` induced by a measurable pre-quantizer. -/
noncomputable def discretizePMF {M₀ : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q₀ : ℝ → Fin M₀) (hq₀ : Measurable q₀) : PMF (Fin M₀) :=
  (isProbDist_discretizeMeasure μ q₀ hq₀).toPMF
lemma discretizePMF_def {M₀ : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q₀ : ℝ → Fin M₀) (hq₀ : Measurable q₀) :
    discretizePMF μ q₀ hq₀ = (isProbDist_discretizeMeasure μ q₀ hq₀).toPMF := rfl
@[simp, grind =] lemma discretizePMF_apply {M₀ : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q₀ : ℝ → Fin M₀) (hq₀ : Measurable q₀) (i : Fin M₀) :
    discretizePMF μ q₀ hq₀ i = ENNReal.ofReal (discretizeMeasure μ q₀ i) := rfl

/-- Concatenated LLR quantizer $y \mapsto t(q_1(q_0(y)))$. -/
def concatQuantizer {M₀ K : ℕ} (q₀ : ℝ → Fin M₀) (q₁ : Fin M₀ → Fin K)
    (t : Fin K → ℝ) (y : ℝ) : ℝ := t (q₁ (q₀ y))
lemma concatQuantizer_def {M₀ K : ℕ} (q₀ : ℝ → Fin M₀) (q₁ : Fin M₀ → Fin K) (t : Fin K → ℝ) :
    concatQuantizer q₀ q₁ t = fun y ↦ t (q₁ (q₀ y)) := rfl
@[simp, grind =] lemma concatQuantizer_apply {M₀ K : ℕ} (q₀ : ℝ → Fin M₀) (q₁ : Fin M₀ → Fin K)
    (t : Fin K → ℝ) (y : ℝ) : concatQuantizer q₀ q₁ t y = t (q₁ (q₀ y)) := rfl

/-- The range of a concatenated quantizer is contained in $\mathrm{Set.range}\,t$ (at most $K$
values). -/
theorem range_concatQuantizer_subset {M₀ K : ℕ} (q₀ : ℝ → Fin M₀) (q₁ : Fin M₀ → Fin K)
    (t : Fin K → ℝ) : Set.range (concatQuantizer q₀ q₁ t) ⊆ Set.range t := by
  rintro _ ⟨y, rfl⟩; exact ⟨q₁ (q₀ y), rfl⟩

/-- Any concatenated quantizer with measurable pre-quantizer $q_0$ is Borel measurable. -/
lemma measurable_concatQuantizer {M₀ K : ℕ} {q₀ : ℝ → Fin M₀} (hq₀ : Measurable q₀)
    (q₁ : Fin M₀ → Fin K) (t : Fin K → ℝ) : Measurable (concatQuantizer q₀ q₁ t) :=
  Measurable.comp measurable_from_top (Measurable.comp measurable_from_top hq₀)

end PreQuantizer

/-! ### Quantized Density Evolution and Support Bounds -/

section DensityEvolution

private lemma half_add_half_ennreal : ∑ _ : ZMod 2, (2⁻¹ : ℝ≥0∞) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Equiprobable binary probability mass function on $\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def uniformZMod2 : PMF (ZMod 2) :=
  PMF.ofFintype (fun _ : ZMod 2 ↦ (2⁻¹ : ℝ≥0∞)) (by exact half_add_half_ennreal)
lemma uniformZMod2_def : uniformZMod2 =
    PMF.ofFintype (fun _ : ZMod 2 ↦ (2⁻¹ : ℝ≥0∞)) (by exact half_add_half_ennreal) := rfl
@[simp, grind =] lemma uniformZMod2_apply (u : ZMod 2) : uniformZMod2 u = 2⁻¹ := rfl

lemma toReal_uniformZMod2_apply (u : ZMod 2) : (uniformZMod2 u).toReal = 1 / 2 := by
  rw [uniformZMod2_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

lemma support_uniformZMod2 : uniformZMod2.support = Set.univ := by
  ext u; simp [PMF.mem_support_iff]

/-- Unquantized density evolution step for the check-node min-sum function `minSumF`. -/
noncomputable def deStepF (μ₁ μ₂ : PMF ℝ) : PMF ℝ :=
  μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (minSumF n k)
lemma deStepF_def (μ₁ μ₂ : PMF ℝ) :
    deStepF μ₁ μ₂ = μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (minSumF n k) := rfl
lemma deStepF_apply (μ₁ μ₂ : PMF ℝ) (e : ℝ) :
    deStepF μ₁ μ₂ e = (μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (minSumF n k)) e := rfl

/-- Unquantized density evolution step for `minSumG` given bit distribution `pu`. -/
noncomputable def deStepG (μ₁ μ₂ : PMF ℝ) (pu : PMF (ZMod 2)) : PMF ℝ :=
  pu.bind fun u ↦ μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (minSumG n k u)
lemma deStepG_def (μ₁ μ₂ : PMF ℝ) (pu : PMF (ZMod 2)) : deStepG μ₁ μ₂ pu =
    pu.bind fun u ↦ μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (minSumG n k u) := rfl
lemma deStepG_apply (μ₁ μ₂ : PMF ℝ) (pu : PMF (ZMod 2)) (e : ℝ) : deStepG μ₁ μ₂ pu e =
    (pu.bind fun u ↦ μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (minSumG n k u)) e := rfl

/-- Quantized density evolution step for the check-node update compressed by quantizer `Qf`. -/
noncomputable def qdeStepF (Qf : ℝ → ℝ) (μ₁ μ₂ : PMF ℝ) : PMF ℝ := (deStepF μ₁ μ₂).map Qf
lemma qdeStepF_def (Qf : ℝ → ℝ) (μ₁ μ₂ : PMF ℝ) :
    qdeStepF Qf μ₁ μ₂ = (deStepF μ₁ μ₂).map Qf := rfl
lemma qdeStepF_apply (Qf : ℝ → ℝ) (μ₁ μ₂ : PMF ℝ) (e : ℝ) :
    qdeStepF Qf μ₁ μ₂ e = ((deStepF μ₁ μ₂).map Qf) e := rfl

/-- Quantized density evolution step for the variable-node update compressed by quantizer `Qg`. -/
noncomputable def qdeStepG (Qg : ℝ → ℝ) (μ₁ μ₂ : PMF ℝ) (pu : PMF (ZMod 2)) : PMF ℝ :=
  (deStepG μ₁ μ₂ pu).map Qg
lemma qdeStepG_def (Qg : ℝ → ℝ) (μ₁ μ₂ : PMF ℝ) (pu : PMF (ZMod 2)) :
    qdeStepG Qg μ₁ μ₂ pu = (deStepG μ₁ μ₂ pu).map Qg := rfl
lemma qdeStepG_apply (Qg : ℝ → ℝ) (μ₁ μ₂ : PMF ℝ) (pu : PMF (ZMod 2)) (e : ℝ) :
    qdeStepG Qg μ₁ μ₂ pu e = ((deStepG μ₁ μ₂ pu).map Qg) e := rfl

private lemma bind₂_pure_apply {μ₁ μ₂ : PMF ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : μ₁.support ⊆ (S₁ : Set ℝ)) (h₂ : μ₂.support ⊆ (S₂ : Set ℝ))
    (op : ℝ → ℝ → ℝ) (e : ℝ) :
    (μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (op n k)) e =
      ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ op p.1 p.2 = e), μ₁ p.1 * μ₂ p.2 := by
  classical
  have houter : (∑' n : ℝ, μ₁ n * ∑' k : ℝ, μ₂ k * PMF.pure (op n k) e) =
      ∑ n ∈ S₁, μ₁ n * ∑' k : ℝ, μ₂ k * PMF.pure (op n k) e :=
    tsum_eq_sum fun n hn ↦ by simp [(μ₁.apply_eq_zero_iff n).2 fun hm ↦ hn (h₁ hm)]
  have hinner (n : ℝ) : (∑' k : ℝ, μ₂ k * PMF.pure (op n k) e) =
      ∑ k ∈ S₂, if op n k = e then μ₂ k else 0 := by
    rw [tsum_eq_sum (s := S₂) fun k hk ↦ by
      simp [(μ₂.apply_eq_zero_iff k).2 fun hm ↦ hk (h₂ hm)]]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [PMF.pure_apply, eq_comm (a := e)]; split_ifs <;> simp
  calc
    (μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (op n k)) e
        = ∑' n : ℝ, μ₁ n * ∑' k : ℝ, μ₂ k * PMF.pure (op n k) e := by simp only [PMF.bind_apply]
    _ = ∑ n ∈ S₁, μ₁ n * ∑ k ∈ S₂, if op n k = e then μ₂ k else 0 := by
          rw [houter]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hinner n]
    _ = ∑ n ∈ S₁, ∑ k ∈ S₂, if op n k = e then μ₁ n * μ₂ k else 0 :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    _ = ∑ p ∈ S₁ ×ˢ S₂, if op p.1 p.2 = e then μ₁ p.1 * μ₂ p.2 else 0 :=
          (Finset.sum_product' S₁ S₂ _).symm
    _ = ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ op p.1 p.2 = e), μ₁ p.1 * μ₂ p.2 := by
          rw [Finset.sum_filter]

/-- Exact finite-sum formula for `deStepF` when $\mu_1, \mu_2$ are supported on $S_1, S_2$. -/
theorem toReal_deStepF_apply {μ₁ μ₂ : PMF ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : μ₁.support ⊆ (S₁ : Set ℝ)) (h₂ : μ₂.support ⊆ (S₂ : Set ℝ)) (e : ℝ) :
    (deStepF μ₁ μ₂ e).toReal = ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ minSumF p.1 p.2 = e),
      (μ₁ p.1).toReal * (μ₂ p.2).toReal := by
  rw [deStepF_def, bind₂_pure_apply h₁ h₂ minSumF e,
    ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top (μ₁.apply_ne_top _) (μ₂.apply_ne_top _)]
  exact Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_mul

/-- General finite-sum formula for `deStepG` with bit distribution `pu : PMF (ZMod 2)`. -/
theorem toReal_deStepG_apply_of_pmf {μ₁ μ₂ : PMF ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : μ₁.support ⊆ (S₁ : Set ℝ)) (h₂ : μ₂.support ⊆ (S₂ : Set ℝ))
    (pu : PMF (ZMod 2)) (e : ℝ) :
    (deStepG μ₁ μ₂ pu e).toReal =
      ∑ u : ZMod 2, ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ minSumG p.1 p.2 u = e),
        (pu u).toReal * (μ₁ p.1).toReal * (μ₂ p.2).toReal := by
  have hval : deStepG μ₁ μ₂ pu e = ∑ u : ZMod 2, pu u *
      ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ minSumG p.1 p.2 u = e), μ₁ p.1 * μ₂ p.2 := by
    rw [deStepG_def, PMF.bind_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [bind₂_pure_apply h₁ h₂ (fun n k ↦ minSumG n k u) e]
  rw [hval, ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top (pu.apply_ne_top _)
    (ENNReal.sum_lt_top.mpr
      fun p _ ↦ ENNReal.mul_lt_top (μ₁.apply_lt_top _) (μ₂.apply_lt_top _)).ne]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top (pu.apply_ne_top _)
    (ENNReal.mul_ne_top (μ₁.apply_ne_top _) (μ₂.apply_ne_top _))]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc]

/-- Exact finite-sum formula for `deStepG` under equiprobable partial-sum bits `uniformZMod2`. -/
theorem toReal_deStepG_apply {μ₁ μ₂ : PMF ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : μ₁.support ⊆ (S₁ : Set ℝ)) (h₂ : μ₂.support ⊆ (S₂ : Set ℝ)) (e : ℝ) :
    (deStepG μ₁ μ₂ uniformZMod2 e).toReal =
      ∑ u : ZMod 2, ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ minSumG p.1 p.2 u = e),
        (1 / 2 : ℝ) * (μ₁ p.1).toReal * (μ₂ p.2).toReal := by
  rw [toReal_deStepG_apply_of_pmf h₁ h₂ uniformZMod2 e]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ by
    rw [toReal_uniformZMod2_apply]

/-- Exact finite-sum formula for quantized check-node density evolution `qdeStepF`. -/
theorem toReal_qdeStepF_apply (Qf : ℝ → ℝ) {μ₁ μ₂ : PMF ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : μ₁.support ⊆ (S₁ : Set ℝ)) (h₂ : μ₂.support ⊆ (S₂ : Set ℝ)) (e : ℝ) :
    (qdeStepF Qf μ₁ μ₂ e).toReal =
      ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ Qf (minSumF p.1 p.2) = e),
        (μ₁ p.1).toReal * (μ₂ p.2).toReal := by
  have hcomp :
      qdeStepF Qf μ₁ μ₂ = μ₁.bind fun n ↦ μ₂.bind fun k ↦ PMF.pure (Qf (minSumF n k)) := by
    rw [qdeStepF_def, deStepF_def, PMF.map_bind]
    exact congrArg (PMF.bind μ₁) (funext fun n ↦ by
      rw [PMF.map_bind]; exact congrArg (PMF.bind μ₂) (funext fun k ↦ PMF.pure_map Qf _))
  rw [hcomp, bind₂_pure_apply h₁ h₂ (fun n k ↦ Qf (minSumF n k)) e,
    ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top (μ₁.apply_ne_top _) (μ₂.apply_ne_top _)]
  exact Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_mul

/-- Exact finite-sum formula for quantized variable-node density evolution `qdeStepG`
under equiprobable partial-sum bits `uniformZMod2`. -/
theorem toReal_qdeStepG_apply (Qg : ℝ → ℝ) {μ₁ μ₂ : PMF ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : μ₁.support ⊆ (S₁ : Set ℝ)) (h₂ : μ₂.support ⊆ (S₂ : Set ℝ)) (e : ℝ) :
    (qdeStepG Qg μ₁ μ₂ uniformZMod2 e).toReal =
      ∑ u : ZMod 2, ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ Qg (minSumG p.1 p.2 u) = e),
        (1 / 2 : ℝ) * (μ₁ p.1).toReal * (μ₂ p.2).toReal := by
  have hcomp : qdeStepG Qg μ₁ μ₂ uniformZMod2 =
      uniformZMod2.bind fun u ↦ μ₁.bind fun n ↦ μ₂.bind fun k ↦
        PMF.pure (Qg (minSumG n k u)) := by
    rw [qdeStepG_def, deStepG_def, PMF.map_bind]
    exact congrArg (PMF.bind uniformZMod2) (funext fun u ↦ by
      rw [PMF.map_bind]; exact congrArg (PMF.bind μ₁) (funext fun n ↦ by
        rw [PMF.map_bind]; exact congrArg (PMF.bind μ₂) (funext fun k ↦ PMF.pure_map Qg _)))
  have hval : qdeStepG Qg μ₁ μ₂ uniformZMod2 e = ∑ u : ZMod 2, uniformZMod2 u *
      ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p ↦ Qg (minSumG p.1 p.2 u) = e), μ₁ p.1 * μ₂ p.2 := by
    rw [hcomp, PMF.bind_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [bind₂_pure_apply h₁ h₂ (fun n k ↦ Qg (minSumG n k u)) e]
  rw [hval, ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top (uniformZMod2.apply_ne_top _)
    (ENNReal.sum_lt_top.mpr
      fun p _ ↦ ENNReal.mul_lt_top (μ₁.apply_lt_top _) (μ₂.apply_lt_top _)).ne]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top (uniformZMod2.apply_ne_top _)
    (ENNReal.mul_ne_top (μ₁.apply_ne_top _) (μ₂.apply_ne_top _))]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc, toReal_uniformZMod2_apply]

/-- Image finset of outputs of `minSumF` on $S_1 \times S_2$. -/
noncomputable def unquantizedSupportF (S₁ S₂ : Finset ℝ) : Finset ℝ :=
  (S₁ ×ˢ S₂).image fun p ↦ minSumF p.1 p.2

@[simp, grind =] lemma mem_unquantizedSupportF_iff (S₁ S₂ : Finset ℝ) (e : ℝ) :
    e ∈ unquantizedSupportF S₁ S₂ ↔ ∃ n ∈ S₁, ∃ k ∈ S₂, minSumF n k = e := by
  simp [unquantizedSupportF, and_assoc]

/-- Image finset of outputs of `minSumG` on $(\mathbb{Z}/2\mathbb{Z}) \times S_1 \times S_2$. -/
noncomputable def unquantizedSupportG (S₁ S₂ : Finset ℝ) : Finset ℝ :=
  (Finset.univ ×ˢ (S₁ ×ˢ S₂)).image fun q ↦ minSumG q.2.1 q.2.2 q.1

@[simp, grind =] lemma mem_unquantizedSupportG_iff (S₁ S₂ : Finset ℝ) (e : ℝ) :
    e ∈ unquantizedSupportG S₁ S₂ ↔ ∃ u : ZMod 2, ∃ n ∈ S₁, ∃ k ∈ S₂, minSumG n k u = e := by
  simp [unquantizedSupportG, and_assoc]

/-- Exact support identity for `deStepF` when $\mu_1, \mu_2$ have finite supports $S_1, S_2$. -/
lemma support_deStepF_eq {μ₁ μ₂ : PMF ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : μ₁.support = (S₁ : Set ℝ)) (h₂ : μ₂.support = (S₂ : Set ℝ)) :
    (deStepF μ₁ μ₂).support = (unquantizedSupportF S₁ S₂ : Set ℝ) := by
  ext e; simp only [deStepF_def, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, Finset.mem_coe, mem_unquantizedSupportF_iff, h₁, h₂,
    eq_comm (a := e)]

/-- Exact support identity for `deStepG` with `uniformZMod2` on finite supports $S_1, S_2$. -/
lemma support_deStepG_eq {μ₁ μ₂ : PMF ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : μ₁.support = (S₁ : Set ℝ)) (h₂ : μ₂.support = (S₂ : Set ℝ)) :
    (deStepG μ₁ μ₂ uniformZMod2).support = (unquantizedSupportG S₁ S₂ : Set ℝ) := by
  ext e; simp only [deStepG_def, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, Finset.mem_coe, mem_unquantizedSupportG_iff,
    support_uniformZMod2, Set.mem_univ, true_and, h₁, h₂, eq_comm (a := e)]

/-- Unquantized check-node growth lower bound: if $S_2$ contains $k \neq 0$ bounding all $|n|$
for $n \in S_1$, then $|S_1| \le |\mathrm{unquantizedSupportF}(S_1, S_2)|$. -/
theorem card_le_unquantizedSupportF {S₁ S₂ : Finset ℝ}
    (hk : ∃ k ∈ S₂, k ≠ 0 ∧ ∀ n ∈ S₁, |n| ≤ |k|) :
    S₁.card ≤ (unquantizedSupportF S₁ S₂).card := by
  rcases hk with ⟨k, hkS₂, hk0, hle⟩
  have hsign : Real.sign k ≠ 0 := by simpa using hk0
  have hinj : Set.InjOn (fun n ↦ minSumF n k) S₁ := by
    intro n₁ hn₁ n₂ hn₂ heq; dsimp only at heq
    rw [minSumF_eq_sign_mul (hle n₁ hn₁), minSumF_eq_sign_mul (hle n₂ hn₂)] at heq
    exact mul_left_cancel₀ hsign heq
  calc
    S₁.card = (S₁.image fun n ↦ minSumF n k).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (unquantizedSupportF S₁ S₂).card := Finset.card_le_card fun e he ↦ by
      rcases Finset.mem_image.1 he with ⟨n, hn, rfl⟩
      exact (mem_unquantizedSupportF_iff S₁ S₂ _).2 ⟨n, hn, k, hkS₂, rfl⟩

/-- Unquantized variable-node growth lower bound: for nonempty $S_1, S_2$,
$\max(|S_1|, |S_2|) \le |\mathrm{unquantizedSupportG}(S_1, S_2)|$. -/
theorem max_card_le_unquantizedSupportG {S₁ S₂ : Finset ℝ}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    max S₁.card S₂.card ≤ (unquantizedSupportG S₁ S₂).card := by
  rcases h₁ with ⟨n₀, hn₀⟩; rcases h₂ with ⟨k₀, hk₀⟩
  refine max_le ?_ ?_
  · calc
      S₁.card = (S₁.image fun n ↦ minSumG n k₀ 0).card :=
        (Finset.card_image_of_injective S₁ (minSumG_injective_left k₀ 0)).symm
      _ ≤ (unquantizedSupportG S₁ S₂).card := Finset.card_le_card fun e he ↦ by
        rcases Finset.mem_image.1 he with ⟨n, hn, rfl⟩
        exact (mem_unquantizedSupportG_iff S₁ S₂ _).2 ⟨0, n, hn, k₀, hk₀, rfl⟩
  · calc
      S₂.card = (S₂.image fun k ↦ minSumG n₀ k 0).card :=
        (Finset.card_image_of_injective S₂ (minSumG_injective_right n₀ 0)).symm
      _ ≤ (unquantizedSupportG S₁ S₂).card := Finset.card_le_card fun e he ↦ by
        rcases Finset.mem_image.1 he with ⟨k, hk, rfl⟩
        exact (mem_unquantizedSupportG_iff S₁ S₂ _).2 ⟨0, n₀, hn₀, k, hk, rfl⟩

private lemma support_map_subset_image {K : ℕ} {Q : ℝ → ℝ} {t : Fin K → ℝ}
    (ht : Set.range Q ⊆ Set.range t) (ν : PMF ℝ) :
    (ν.map Q).support ⊆ (Finset.univ.image t : Set ℝ) := by
  intro e he; rw [PMF.support_map] at he; rcases he with ⟨y, _, rfl⟩
  rcases ht ⟨y, rfl⟩ with ⟨i, hi⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)

private lemma ncard_support_map_le {K : ℕ} {Q : ℝ → ℝ} {t : Fin K → ℝ}
    (ht : Set.range Q ⊆ Set.range t) (ν : PMF ℝ) : (ν.map Q).support.ncard ≤ K := by
  calc
    (ν.map Q).support.ncard ≤ (Finset.univ.image t : Set ℝ).ncard :=
      Set.ncard_le_ncard (support_map_subset_image ht ν) (Finset.finite_toSet _)
    _ = (Finset.univ.image t).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
    _ = K := Finset.card_fin K

/-- Quantized check-node compression: `qdeStepF Qf μ₁ μ₂` is supported on `Finset.univ.image t`
whenever `Set.range Qf ⊆ Set.range t`. -/
theorem support_qdeStepF_subset {K : ℕ} {Qf : ℝ → ℝ} {t : Fin K → ℝ}
    (ht : Set.range Qf ⊆ Set.range t) (μ₁ μ₂ : PMF ℝ) :
    (qdeStepF Qf μ₁ μ₂).support ⊆ (Finset.univ.image t : Set ℝ) :=
  support_map_subset_image ht (deStepF μ₁ μ₂)

/-- Support cardinality bound $\le K$ for `qdeStepF` compressed into a $K$-level alphabet. -/
theorem ncard_support_qdeStepF_le {K : ℕ} {Qf : ℝ → ℝ} {t : Fin K → ℝ}
    (ht : Set.range Qf ⊆ Set.range t) (μ₁ μ₂ : PMF ℝ) :
    (qdeStepF Qf μ₁ μ₂).support.ncard ≤ K := ncard_support_map_le ht (deStepF μ₁ μ₂)

/-- Quantized variable-node compression: `qdeStepG Qg μ₁ μ₂ pu` is supported on
`Finset.univ.image t` whenever `Set.range Qg ⊆ Set.range t`. -/
theorem support_qdeStepG_subset {K : ℕ} {Qg : ℝ → ℝ} {t : Fin K → ℝ}
    (ht : Set.range Qg ⊆ Set.range t) (μ₁ μ₂ : PMF ℝ) (pu : PMF (ZMod 2)) :
    (qdeStepG Qg μ₁ μ₂ pu).support ⊆ (Finset.univ.image t : Set ℝ) :=
  support_map_subset_image ht (deStepG μ₁ μ₂ pu)

/-- Support cardinality bound $\le K$ for `qdeStepG` compressed into a $K$-level alphabet. -/
theorem ncard_support_qdeStepG_le {K : ℕ} {Qg : ℝ → ℝ} {t : Fin K → ℝ}
    (ht : Set.range Qg ⊆ Set.range t) (μ₁ μ₂ : PMF ℝ) (pu : PMF (ZMod 2)) :
    (qdeStepG Qg μ₁ μ₂ pu).support.ncard ≤ K := ncard_support_map_le ht (deStepG μ₁ μ₂ pu)

end DensityEvolution

/-! ### Symmetric Two-Point LLR Witness -/

section Witnesses

private lemma symTwoPoint_sum :
    ∑ x ∈ ({1, -1} : Finset ℝ), (if x = 1 ∨ x = -1 then (2⁻¹ : ℝ≥0∞) else 0) = 1 := by
  rw [Finset.sum_pair (by norm_num)]; simp [ENNReal.inv_two_add_inv_two]

private lemma symTwoPoint_zero :
    ∀ x ∉ ({1, -1} : Finset ℝ), (if x = 1 ∨ x = -1 then (2⁻¹ : ℝ≥0∞) else 0) = 0 := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [hx]

/-- Symmetric two-point LLR distribution supported on $\{-1, 1\}$ with mass $1 / 2$ each. -/
noncomputable def symTwoPointPMF : PMF ℝ :=
  PMF.ofFinset (fun x : ℝ ↦ if x = 1 ∨ x = -1 then (2⁻¹ : ℝ≥0∞) else 0) ({1, -1} : Finset ℝ)
    (by exact symTwoPoint_sum) (by exact symTwoPoint_zero)
lemma symTwoPointPMF_def : symTwoPointPMF = PMF.ofFinset
    (fun x : ℝ ↦ if x = 1 ∨ x = -1 then (2⁻¹ : ℝ≥0∞) else 0) ({1, -1} : Finset ℝ)
    (by exact symTwoPoint_sum) (by exact symTwoPoint_zero) := rfl
@[simp, grind =] lemma symTwoPointPMF_apply (x : ℝ) :
    symTwoPointPMF x = if x = 1 ∨ x = -1 then (2⁻¹ : ℝ≥0∞) else 0 := rfl

lemma support_symTwoPointPMF : symTwoPointPMF.support = (({1, -1} : Finset ℝ) : Set ℝ) := by
  ext x; simp only [PMF.mem_support_iff, symTwoPointPMF_apply, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton]; split_ifs with hx <;> simp [hx]

/-- Under `deStepF`, two independent copies of `symTwoPointPMF` reproduce `symTwoPointPMF`. -/
theorem deStepF_symTwoPointPMF : deStepF symTwoPointPMF symTwoPointPMF = symTwoPointPMF := by
  ext e
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    toReal_deStepF_apply support_symTwoPointPMF.subset support_symTwoPointPMF.subset e,
    Finset.sum_filter, Finset.sum_product]
  have h1 : (1 : ℝ) ≠ -1 := by norm_num
  simp only [Finset.sum_pair h1, symTwoPointPMF_apply, ↓reduceIte, or_true, true_or,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, minSumF_apply, Real.sign_one,
    Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0), abs_one, abs_neg, min_self]
  rcases eq_or_ne e 1 with rfl | he1
  · norm_num
  · rcases eq_or_ne e (-1) with rfl | heneg1
    · norm_num
    · simp [he1, heneg1, he1.symm, heneg1.symm]

private lemma toReal_deStepG_symTwoPointPMF_eq (e : ℝ) :
    (deStepG symTwoPointPMF symTwoPointPMF uniformZMod2 e).toReal =
      ((if (2 : ℝ) = e then (1 / 8 : ℝ) else 0) + (if (0 : ℝ) = e then 1 / 8 else 0) +
        ((if (0 : ℝ) = e then 1 / 8 else 0) + (if (-2 : ℝ) = e then 1 / 8 else 0))) +
      ((if (0 : ℝ) = e then 1 / 8 else 0) + (if (-2 : ℝ) = e then 1 / 8 else 0) +
        ((if (2 : ℝ) = e then 1 / 8 else 0) + (if (0 : ℝ) = e then 1 / 8 else 0))) := by
  rw [toReal_deStepG_apply support_symTwoPointPMF.subset support_symTwoPointPMF.subset e,
    sum_zmod_two, Finset.sum_filter, Finset.sum_product]
  have h1 : (1 : ℝ) ≠ -1 := by norm_num
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_pair h1, Finset.sum_pair h1,
    Finset.sum_pair h1, Finset.sum_pair h1, Finset.sum_pair h1, Finset.sum_pair h1]
  simp only [symTwoPointPMF_apply, ↓reduceIte, or_true, true_or, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, minSumG_apply, one_ne_zero]
  norm_num

/-- Under `deStepG` with equiprobable bits, `symTwoPointPMF` assigns mass $1 / 4$ to $+2$. -/
theorem toReal_deStepG_symTwoPointPMF_two :
    (deStepG symTwoPointPMF symTwoPointPMF uniformZMod2 2).toReal = 1 / 4 := by
  rw [toReal_deStepG_symTwoPointPMF_eq]; norm_num

/-- Under `deStepG` with equiprobable bits, `symTwoPointPMF` assigns mass $1 / 2$ to $0$. -/
theorem toReal_deStepG_symTwoPointPMF_zero :
    (deStepG symTwoPointPMF symTwoPointPMF uniformZMod2 0).toReal = 1 / 2 := by
  rw [toReal_deStepG_symTwoPointPMF_eq]; norm_num

/-- Under `deStepG` with equiprobable bits, `symTwoPointPMF` assigns mass $1 / 4$ to $-2$. -/
theorem toReal_deStepG_symTwoPointPMF_neg_two :
    (deStepG symTwoPointPMF symTwoPointPMF uniformZMod2 (-2)).toReal = 1 / 4 := by
  rw [toReal_deStepG_symTwoPointPMF_eq]; norm_num

/-- The unquantized variable-node density evolution of `symTwoPointPMF` strictly grows the
support from $\{1, -1\}$ (size $2$) to $\{-2, 0, 2\}$ (size $3$). -/
theorem support_deStepG_symTwoPointPMF :
    (deStepG symTwoPointPMF symTwoPointPMF uniformZMod2).support =
      (({-2, 0, 2} : Finset ℝ) : Set ℝ) := by
  rw [support_deStepG_eq support_symTwoPointPMF support_symTwoPointPMF]
  ext e; simp only [Finset.mem_coe, mem_unquantizedSupportG_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨u, n, hn, k, hk, rfl⟩
    have hu : u = 0 ∨ u = 1 := by
      fin_cases u <;> (dsimp only; first | exact Or.inl rfl | exact Or.inr rfl)
    rcases hu with rfl | rfl <;> rcases hn with rfl | rfl <;> rcases hk with rfl | rfl <;>
      simp [minSumG_apply] <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, -1, by simp, -1, by simp, by simp; norm_num⟩
    · exact ⟨0, 1, by simp, -1, by simp, by simp⟩
    · exact ⟨0, 1, by simp, 1, by simp, by simp; norm_num⟩

end Witnesses

end Papers.arxiv_2011_07202
