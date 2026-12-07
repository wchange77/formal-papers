module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Niu, Yan Li, "Polar Coded Diversity on
   Block Fading Channels via Polar Spectrum", arXiv:2003.13320 (v1),
   https://arxiv.org/abs/2003.13320, DOI: https://doi.org/10.1109/TSP.2021.3094652. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Rayleigh
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2003_13320.PolarCodes

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Block Rayleigh Fading Channel Signal Model and Pairwise Error Probability

This module formalizes Section III.A and Theorem 1 (Section III.B) of Kai Niu and Yan Li, "Polar
Coded Diversity on Block Fading Channels via Polar Spectrum" (`arXiv:2003.13320v1`), under standard
Lean axioms.

## Main declarations

* **BPSK modulation, mapper, AWGN, and Rayleigh fading**: `bpskSymbol`, `blockMapper`,
  `interleavedWord`, `awgnNoiseMeasure`, `condReceivedMeasure`, `condChannelDensity`,
  `unitRayleighScale`, `unitRayleighMeasure`, and `rayleighBlockMeasure`, with density identity
  `condReceivedMeasure_eq_withDensity` and product Laplace transform
  `integral_prod_exp_rayleighBlockMeasure`.
* **Pairwise error probability and Theorem 1**: `pairwiseErrorSet`, `condPEP`, `avgPEP`,
  exact Gaussian tail identity `condPEP_eq_gaussianQ` (using `ProbabilityTheory.gaussianQ`),
  Chernoff bound `condPEP_le_prod_exp`, counterexample
  `condPEP_ne_prod_gaussianQ_counterexample` to Eq. (11) line 213, and Theorem 1
  (`avgPEP_le_prod_inv`, `avgPEP_zero_le_prod_inv`).

## Source correspondence

* `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`):
  * Section III.A (Eqs. (5), (6), and (9)): `bpskSymbol`, `blockMapper`, `awgnNoiseMeasure`,
    `condReceivedMeasure`, `condChannelDensity`, `unitRayleighMeasure`, `rayleighBlockMeasure`.
  * Section III.B (Theorem 1, Eqs. (10), (11), and (13)): `condPEP`, `avgPEP`,
    `condPEP_eq_gaussianQ`, `condPEP_ne_prod_gaussianQ_counterexample`, `condPEP_le_prod_exp`,
    `avgPEP_le_prod_inv`, `avgPEP_zero_le_prod_inv`.

## Formalization notes

* In the second equality of Eq. (11) (line 213), the conditional PEP on a block fading channel is
  written as a product $\prod_{l=1}^L Q(\cdots)$ of per-block Gaussian tails; the exact
  conditional PEP is a single $Q$-function of the root-sum-of-squares argument
  (`condPEP_eq_gaussianQ`), and `condPEP_ne_prod_gaussianQ_counterexample` exhibits a concrete
  $L = 2$ counterexample to the product formula. The subsequent Chernoff inequality (line 214)
  and Theorem 1 (Eq. (10)) hold unconditionally.
-/

public section

namespace Papers.arxiv_2003_13320

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal

/-! ### 1. BPSK Modulation, Interleaving, AWGN, and Rayleigh Block Fading -/

/-- BPSK modulation mapping `0 ↦ √Es` and `1 ↦ -√Es` (matching $s = \sqrt{E_s}(1 - 2x)$). -/
noncomputable def bpskSymbol (Es : ℝ) (b : ZMod 2) : ℝ := if b = 0 then √Es else -√Es

/-- Definitional formula for `bpskSymbol`. -/
theorem bpskSymbol_def (Es : ℝ) (b : ZMod 2) :
    bpskSymbol Es b = if b = 0 then √Es else -√Es := by rfl

@[simp, grind =]
theorem bpskSymbol_zero (Es : ℝ) : bpskSymbol Es 0 = √Es := by simp [bpskSymbol_def]

@[simp, grind =]
theorem bpskSymbol_one (Es : ℝ) : bpskSymbol Es 1 = -√Es := by simp [bpskSymbol_def]

/-- Squared amplitude of a BPSK symbol is `Es` when `0 ≤ Es`. -/
@[simp]
theorem bpskSymbol_sq {Es : ℝ} (hEs : 0 ≤ Es) (b : ZMod 2) : (bpskSymbol Es b) ^ 2 = Es := by
  rw [bpskSymbol_def]; split_ifs <;> [exact Real.sq_sqrt hEs; (rw [neg_sq]; exact Real.sq_sqrt hEs)]

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [left; right] <;> rfl

/-- Squared Euclidean distance between two BPSK symbols: `4 * Es` if `a ≠ b`, else `0`. -/
theorem bpskSymbol_sub_sq {Es : ℝ} (hEs : 0 ≤ Es) (a b : ZMod 2) :
    (bpskSymbol Es a - bpskSymbol Es b) ^ 2 = if a ≠ b then 4 * Es else 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · rw [bpskSymbol_zero, bpskSymbol_one, ite_eq_left (by decide)]
    calc (√Es - -√Es) ^ 2 = 4 * (√Es) ^ 2 := by ring
      _ = 4 * Es := by rw [Real.sq_sqrt hEs]
  · rw [bpskSymbol_one, bpskSymbol_zero, ite_eq_left (by decide)]
    calc (-√Es - √Es) ^ 2 = 4 * (√Es) ^ 2 := by ring
      _ = 4 * Es := by rw [Real.sq_sqrt hEs]
  · simp

/-- Block-wise Euclidean distance equals `4 * Es` times the block Hamming distance. -/
theorem sum_bpskSymbol_sub_sq_eq {L M N : ℕ} (hN : L * M = N) {Es : ℝ} (hEs : 0 ≤ Es)
    (x y : Fin N → ZMod 2) (l : Fin L) :
    ∑ k : Fin M, (bpskSymbol Es (blockSlice hN x l k) - bpskSymbol Es (blockSlice hN y l k)) ^ 2 =
      4 * Es * (blockHammingDistVec hN x y l : ℝ) := by
  simp_rw [bpskSymbol_sub_sq hEs]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    blockHammingDistVec_apply, hammingDist, mul_comm]

/-- Memoryless block mapper $\psi_L : \mathcal{X}^N \to (\mathbb{R}^M)^L$ (line 184). -/
noncomputable def blockMapper {L M N : ℕ} (hN : L * M = N) (Es : ℝ) (x : Fin N → ZMod 2) :
    Fin L → Fin M → ℝ :=
  fun l k ↦ bpskSymbol Es (blockSlice hN x l k)

/-- Definitional formula for `blockMapper`. -/
theorem blockMapper_def {L M N : ℕ} (hN : L * M = N) (Es : ℝ) (x : Fin N → ZMod 2) :
    blockMapper hN Es x = fun l k ↦ bpskSymbol Es (blockSlice hN x l k) := by rfl

@[simp, grind =]
theorem blockMapper_apply {L M N : ℕ} (hN : L * M = N) (Es : ℝ) (x : Fin N → ZMod 2)
    (l : Fin L) (k : Fin M) : blockMapper hN Es x l k = bpskSymbol Es (blockSlice hN x l k) := by
  rfl

/-- Coordinate-interleaved binary word `x ∘ perm` for `perm : Equiv.Perm (Fin N)`. -/
def interleavedWord {N : ℕ} (perm : Equiv.Perm (Fin N)) (x : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  fun r ↦ x (perm r)

/-- Definitional formula for `interleavedWord`. -/
theorem interleavedWord_def {N : ℕ} (perm : Equiv.Perm (Fin N)) (x : Fin N → ZMod 2) :
    interleavedWord perm x = fun r ↦ x (perm r) := by rfl

@[simp, grind =]
theorem interleavedWord_apply {N : ℕ} (perm : Equiv.Perm (Fin N)) (x : Fin N → ZMod 2)
    (r : Fin N) : interleavedWord perm x r = x (perm r) := by rfl

@[simp]
theorem interleavedWord_refl {N : ℕ} (x : Fin N → ZMod 2) :
    interleavedWord (Equiv.refl (Fin N)) x = x := by
  ext r; rw [interleavedWord_apply, Equiv.refl_apply]

@[simp]
theorem interleavedWord_zero {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    interleavedWord perm (0 : Fin N → ZMod 2) = 0 := by
  ext r; rw [interleavedWord_apply]; rfl

/-- Real AWGN noise measure on `Fin L × Fin M → ℝ` with per-symbol variance `N0 / 2`. -/
noncomputable def awgnNoiseMeasure (L M : ℕ) (N0 : ℝ) : Measure (Fin L × Fin M → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 (Real.toNNReal (N0 / 2))

/-- Definitional formula for `awgnNoiseMeasure`. -/
theorem awgnNoiseMeasure_def (L M : ℕ) (N0 : ℝ) :
    awgnNoiseMeasure L M N0 = Measure.pi fun _ ↦ gaussianReal 0 (Real.toNNReal (N0 / 2)) := by rfl

instance instIsProbabilityMeasureAwgnNoiseMeasure (L M : ℕ) (N0 : ℝ) :
    IsProbabilityMeasure (awgnNoiseMeasure L M N0) := by rw [awgnNoiseMeasure_def]; infer_instance

/-- Conditional received-vector law given CSI `α` and transmitted codeword `x` (Eq. (5)). -/
noncomputable def condReceivedMeasure {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) : Measure (Fin L × Fin M → ℝ) :=
  (awgnNoiseMeasure L M N0).map fun n p ↦
    α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)) + n p

/-- Definitional formula for `condReceivedMeasure`. -/
theorem condReceivedMeasure_def {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) :
    condReceivedMeasure hN Es N0 α x = (awgnNoiseMeasure L M N0).map fun n p ↦
      α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)) + n p := by rfl

/-- Measurability of the affine channel shift `n ↦ α * s + n`. -/
theorem measurable_shift_noise {L M N : ℕ} (hN : L * M = N) (Es : ℝ)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) :
    Measurable fun n : Fin L × Fin M → ℝ ↦
      fun p ↦ α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)) + n p :=
  Measurable.of_eval fun p ↦ measurable_const.add (measurable_pi_apply p)

instance instIsProbabilityMeasureCondReceivedMeasure {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) :
    IsProbabilityMeasure (condReceivedMeasure hN Es N0 α x) := by
  rw [condReceivedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_shift_noise hN Es α x).aemeasurable).mpr
    inferInstance

/-- `condReceivedMeasure` equals the product of independent Gaussian laws with mean
`α_l * s_{l, m}` and variance `N0 / 2`. -/
theorem condReceivedMeasure_eq_pi {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) :
    condReceivedMeasure hN Es N0 α x = Measure.pi fun p : Fin L × Fin M ↦
      gaussianReal (α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)))
        (Real.toNNReal (N0 / 2)) := by
  rw [condReceivedMeasure_def, awgnNoiseMeasure_def,
    Measure.pi_map_pi (μ := fun _ : Fin L × Fin M ↦ gaussianReal 0 (Real.toNNReal (N0 / 2)))
      (f := fun p : Fin L × Fin M ↦ fun t : ℝ ↦
        α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)) + t)
      (fun _ ↦ (measurable_const.add measurable_id).aemeasurable)]
  congr 1; funext p; rw [gaussianReal_map_const_add, zero_add]

/-- Conditional channel transition density $W_N(\mathbf{y} \mid \mathbf{x}, \bm{\alpha})$
(Eq. (9)). -/
noncomputable def condChannelDensity {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) (y : Fin L × Fin M → ℝ) : ℝ :=
  (Real.pi * N0) ^ (-(N : ℝ) / 2) * ∏ l : Fin L, ∏ m : Fin M,
    Real.exp (-(y (l, m) - α l * bpskSymbol Es (blockSlice hN x l m)) ^ 2 / N0)

/-- Definitional formula for `condChannelDensity`. -/
theorem condChannelDensity_def {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) (y : Fin L × Fin M → ℝ) :
    condChannelDensity hN Es N0 α x y = (Real.pi * N0) ^ (-(N : ℝ) / 2) *
      ∏ l : Fin L, ∏ m : Fin M,
        Real.exp (-(y (l, m) - α l * bpskSymbol Es (blockSlice hN x l m)) ^ 2 / N0) := by rfl

/-- `condChannelDensity` is strictly positive whenever `0 < N0`. -/
theorem condChannelDensity_pos {L M N : ℕ} (hN : L * M = N) (Es : ℝ) {N0 : ℝ} (hN0 : 0 < N0)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) (y : Fin L × Fin M → ℝ) :
    0 < condChannelDensity hN Es N0 α x y := by
  rw [condChannelDensity_def]
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hN0) _)
    (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

/-- `condChannelDensity` equals the coordinatewise product of 1D Gaussian PDFs when `0 < N0`. -/
theorem condChannelDensity_eq_prod_gaussianPDFReal {L M N : ℕ} (hN : L * M = N) (Es : ℝ)
    {N0 : ℝ} (hN0 : 0 < N0) (α : Fin L → ℝ) (x : Fin N → ZMod 2) (y : Fin L × Fin M → ℝ) :
    condChannelDensity hN Es N0 α x y = ∏ p : Fin L × Fin M,
      gaussianPDFReal (α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)))
        (Real.toNNReal (N0 / 2)) (y p) := by
  have hv : (Real.toNNReal (N0 / 2) : ℝ) = N0 / 2 := Real.coe_toNNReal (N0 / 2) (by linarith)
  have h1d (p : Fin L × Fin M) :
      gaussianPDFReal (α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)))
        (Real.toNNReal (N0 / 2)) (y p) = (Real.pi * N0) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(y p - α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p))) ^ 2 / N0) := by
    rw [gaussianPDFReal_def, hv, show 2 * Real.pi * (N0 / 2) = Real.pi * N0 by ring,
      show 2 * (N0 / 2) = N0 by ring]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_pos Real.pi_pos hN0).le]; ring_nf
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, hN, ← Real.rpow_natCast,
    ← Real.rpow_mul (mul_pos Real.pi_pos hN0).le, Fintype.prod_prod_type, condChannelDensity_def]
  congr 1
  · ring_nf
  · exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      simp [blockSlice_apply]

/-- For `0 < N0`, `condReceivedMeasure` has Lebesgue density `condChannelDensity`. -/
theorem condReceivedMeasure_eq_withDensity {L M N : ℕ} (hN : L * M = N) (Es : ℝ)
    {N0 : ℝ} (hN0 : 0 < N0) (α : Fin L → ℝ) (x : Fin N → ZMod 2) :
    condReceivedMeasure hN Es N0 α x = (volume : Measure (Fin L × Fin M → ℝ)).withDensity
      (fun y ↦ ENNReal.ofReal (condChannelDensity hN Es N0 α x y)) := by
  have hvne : Real.toNNReal (N0 / 2) ≠ 0 := fun h ↦ by
    have := Real.toNNReal_eq_zero.mp h; linarith
  rw [condReceivedMeasure_eq_pi]
  have hpi : (Measure.pi fun p : Fin L × Fin M ↦
      gaussianReal (α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p))) (Real.toNNReal (N0 / 2))) =
      Measure.pi fun p : Fin L × Fin M ↦ (volume : Measure ℝ).withDensity
        (gaussianPDF (α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)))
          (Real.toNNReal (N0 / 2))) := by
    congr 1; funext p; exact gaussianReal_of_var_ne_zero _ hvne
  rw [hpi]
  have _ (p : Fin L × Fin M) : SigmaFinite ((volume : Measure ℝ).withDensity
      (gaussianPDF (α p.1 * bpskSymbol Es (x (blockCoordEquiv hN p)))
        (Real.toNNReal (N0 / 2)))) := by
    rw [← gaussianReal_of_var_ne_zero _ hvne]; infer_instance
  rw [TauCeti.pi_withDensity (fun _ : Fin L × Fin M ↦ (volume : Measure ℝ))
    (fun p ↦ measurable_gaussianPDF _ _), ← volume_pi]
  congr 1; funext y
  rw [condChannelDensity_eq_prod_gaussianPDFReal hN Es hN0 α x y,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _]
  rfl

/-- Measurability of `condChannelDensity` in `(α, y)`. -/
theorem measurable_condChannelDensity {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (x : Fin N → ZMod 2) :
    Measurable fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
      condChannelDensity hN Es N0 p.1 x p.2 := by
  simp_rw [condChannelDensity_def]
  refine measurable_const.mul (Finset.measurable_prod _ fun l _ ↦
    Finset.measurable_prod _ fun m _ ↦ ?_)
  have h1 : Measurable fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
      p.2 (l, m) - p.1 l * bpskSymbol Es (blockSlice hN x l m) :=
    ((measurable_pi_apply (l, m)).comp measurable_snd).sub
      (((measurable_pi_apply l).comp measurable_fst).mul measurable_const)
  exact Real.measurable_exp.comp (((h1.pow_const 2).neg).div_const N0)

/-- Direct measurability of `condChannelDensity` in `y` for fixed CSI `α`. -/
theorem measurable_condChannelDensity_y {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (α : Fin L → ℝ) (x : Fin N → ZMod 2) :
    Measurable fun y : Fin L × Fin M → ℝ ↦ condChannelDensity hN Es N0 α x y := by
  simp_rw [condChannelDensity_def]
  refine measurable_const.mul (Finset.measurable_prod _ fun l _ ↦
    Finset.measurable_prod _ fun m _ ↦ ?_)
  have h1 : Measurable fun y : Fin L × Fin M → ℝ ↦
      y (l, m) - α l * bpskSymbol Es (blockSlice hN x l m) :=
    (measurable_pi_apply (l, m)).sub measurable_const
  exact Real.measurable_exp.comp (((h1.pow_const 2).neg).div_const N0)

/-- Direct measurability of `condChannelDensity` composed with the all-zero channel shift. -/
theorem measurable_condChannelDensity_shift {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (x : Fin N → ZMod 2) :
    Measurable fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
      condChannelDensity hN Es N0 p.1 x
        (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) := by
  simp_rw [condChannelDensity_def]
  refine measurable_const.mul (Finset.measurable_prod _ fun l _ ↦
    Finset.measurable_prod _ fun m _ ↦ ?_)
  have h1 : Measurable fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
      (p.1 l * bpskSymbol Es (0 : ZMod 2) + p.2 (l, m)) -
        p.1 l * bpskSymbol Es (blockSlice hN x l m) :=
    ((((measurable_pi_apply l).comp measurable_fst).mul measurable_const).add
      ((measurable_pi_apply (l, m)).comp measurable_snd)).sub
        (((measurable_pi_apply l).comp measurable_fst).mul measurable_const)
  exact Real.measurable_exp.comp (((h1.pow_const 2).neg).div_const N0)

/-- Normalized Rayleigh scale $\sigma = 1 / \sqrt{2}$ giving $\mathbb{E}[\alpha^2] = 1$
(Eq. (6)). -/
noncomputable def unitRayleighScale : ℝ := 1 / √2

/-- Definitional formula for `unitRayleighScale`. -/
theorem unitRayleighScale_def : unitRayleighScale = 1 / √2 := by rfl

theorem unitRayleighScale_pos : 0 < unitRayleighScale := by rw [unitRayleighScale_def]; positivity

/-- Unit-power Rayleigh fading measure (`σ = 1 / √2`, `E[α^2] = 1`). -/
noncomputable def unitRayleighMeasure : Measure ℝ := rayleighMeasure unitRayleighScale

/-- Definitional formula for `unitRayleighMeasure`. -/
theorem unitRayleighMeasure_def :
    unitRayleighMeasure = rayleighMeasure unitRayleighScale := by rfl

instance instIsProbabilityMeasureUnitRayleighMeasure :
    IsProbabilityMeasure unitRayleighMeasure := by
  rw [unitRayleighMeasure_def]; exact isProbabilityMeasure_rayleighMeasure unitRayleighScale_pos

/-- Unit-power Rayleigh PDF formula `f(α) = 2 α exp(-α^2)` for `0 < α` (Eq. (6)). -/
theorem rayleighPDFReal_unitRayleighScale {α : ℝ} (hα : 0 < α) :
    rayleighPDFReal unitRayleighScale α = 2 * α * Real.exp (-α ^ 2) := by
  rw [rayleighPDFReal_of_pos unitRayleighScale_pos hα, unitRayleighScale_def]
  have hsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by norm_num
  rw [hsq]; ring_nf

/-- Second moment of the unit-power Rayleigh envelope: $\mathbb{E}[\alpha^2] = 1$. -/
theorem integral_sq_unitRayleighMeasure : ∫ α, α ^ 2 ∂unitRayleighMeasure = 1 := by
  rw [unitRayleighMeasure_def, integral_sq_rayleighMeasure unitRayleighScale_pos,
    unitRayleighScale_def]
  norm_num

/-- Squaring a unit-power Rayleigh variable gives the unit-rate exponential distribution. -/
theorem unitRayleighMeasure_map_sq :
    unitRayleighMeasure.map (fun α : ℝ ↦ α ^ 2) = expMeasure 1 := by
  rw [unitRayleighMeasure_def, rayleighMeasure_map_sq unitRayleighScale_pos,
    unitRayleighScale_def]
  congr 1; norm_num

/-- Product Rayleigh fading measure over `L` independent fading blocks. -/
noncomputable def rayleighBlockMeasure (L : ℕ) : Measure (Fin L → ℝ) :=
  Measure.pi fun _ ↦ unitRayleighMeasure

/-- Definitional formula for `rayleighBlockMeasure`. -/
theorem rayleighBlockMeasure_def (L : ℕ) :
    rayleighBlockMeasure L = Measure.pi fun _ ↦ unitRayleighMeasure := by rfl

instance instIsProbabilityMeasureRayleighBlockMeasure (L : ℕ) :
    IsProbabilityMeasure (rayleighBlockMeasure L) := by
  rw [rayleighBlockMeasure_def]; infer_instance

/-- Laplace transform of $\alpha^2$ under `unitRayleighMeasure`:
$\mathbb{E}[\exp(-c \alpha^2)] = 1 / (1 + c)$ for $c \ge 0$. -/
theorem integral_exp_neg_mul_sq_unitRayleighMeasure {c : ℝ} (hc : 0 ≤ c) :
    ∫ α, Real.exp (-c * α ^ 2) ∂unitRayleighMeasure = 1 / (1 + c) := by
  have hmap : ∫ x, Real.exp (-c * x) ∂(unitRayleighMeasure.map fun α : ℝ ↦ α ^ 2) =
      ∫ α, Real.exp (-c * α ^ 2) ∂unitRayleighMeasure :=
    integral_map (measurable_id.pow_const 2).aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [← hmap, unitRayleighMeasure_map_sq]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -c) zero_lt_one (by linarith)
  simp only [mgf, id_eq] at hmgf; rw [hmgf]; ring

/-- Product Laplace transform over `L` independent Rayleigh fading blocks (Eq. (13)). -/
theorem integral_prod_exp_rayleighBlockMeasure {L : ℕ} (c : Fin L → ℝ) (hc : ∀ l, 0 ≤ c l) :
    ∫ α, (∏ l : Fin L, Real.exp (-c l * (α l) ^ 2)) ∂rayleighBlockMeasure L =
      ∏ l : Fin L, (1 / (1 + c l)) := by
  rw [rayleighBlockMeasure_def,
    integral_fintype_prod_eq_prod (fun (l : Fin L) (t : ℝ) ↦ Real.exp (-c l * t ^ 2))]
  exact Finset.prod_congr rfl fun l _ ↦ integral_exp_neg_mul_sq_unitRayleighMeasure (hc l)

/-! ### 2. Pairwise Error Probability, Gaussian Q-Function, and Theorem 1 -/

/-- Pairwise ML error event given CSI `α` when `c0` is transmitted and compared against `c1`
(Section III.B, line 207). -/
def pairwiseErrorSet {L M N : ℕ} (hN : L * M = N) (Es : ℝ) (α : Fin L → ℝ)
    (c0 c1 : Fin N → ZMod 2) : Set (Fin L × Fin M → ℝ) :=
  { y | ∑ l : Fin L, ∑ m : Fin M, (y (l, m) - α l * bpskSymbol Es (blockSlice hN c1 l m)) ^ 2 <
      ∑ l : Fin L, ∑ m : Fin M, (y (l, m) - α l * bpskSymbol Es (blockSlice hN c0 l m)) ^ 2 }

/-- Definitional formula for `pairwiseErrorSet`. -/
theorem pairwiseErrorSet_def {L M N : ℕ} (hN : L * M = N) (Es : ℝ) (α : Fin L → ℝ)
    (c0 c1 : Fin N → ZMod 2) :
    pairwiseErrorSet hN Es α c0 c1 =
      { y | ∑ l : Fin L, ∑ m : Fin M,
            (y (l, m) - α l * bpskSymbol Es (blockSlice hN c1 l m)) ^ 2 <
          ∑ l : Fin L, ∑ m : Fin M,
            (y (l, m) - α l * bpskSymbol Es (blockSlice hN c0 l m)) ^ 2 } := by rfl

@[simp, grind =]
theorem mem_pairwiseErrorSet_iff {L M N : ℕ} (hN : L * M = N) (Es : ℝ) (α : Fin L → ℝ)
    (c0 c1 : Fin N → ZMod 2) (y : Fin L × Fin M → ℝ) :
    y ∈ pairwiseErrorSet hN Es α c0 c1 ↔
      ∑ l : Fin L, ∑ m : Fin M, (y (l, m) - α l * bpskSymbol Es (blockSlice hN c1 l m)) ^ 2 <
        ∑ l : Fin L, ∑ m : Fin M,
          (y (l, m) - α l * bpskSymbol Es (blockSlice hN c0 l m)) ^ 2 := by rfl

/-- Conditional pairwise error probability $P(\mathbf{c}^{(0)} \to \mathbf{c}^{(1)} \mid
\bm{\alpha})$ (Eq. (11)). -/
noncomputable def condPEP {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ) (α : Fin L → ℝ)
    (c0 c1 : Fin N → ZMod 2) : ℝ :=
  (condReceivedMeasure hN Es N0 α c0).real (pairwiseErrorSet hN Es α c0 c1)

/-- Definitional formula for `condPEP`. -/
theorem condPEP_def {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ) (α : Fin L → ℝ)
    (c0 c1 : Fin N → ZMod 2) :
    condPEP hN Es N0 α c0 c1 =
      (condReceivedMeasure hN Es N0 α c0).real (pairwiseErrorSet hN Es α c0 c1) := by rfl

/-- Average pairwise error probability $P(\mathbf{c}^{(0)} \to \mathbf{c}^{(1)})$ on the
$L$-block Rayleigh fading channel (Theorem 1, Eq. (10)). -/
noncomputable def avgPEP {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (c0 c1 : Fin N → ZMod 2) : ℝ :=
  ∫ α, condPEP hN Es N0 α c0 c1 ∂rayleighBlockMeasure L

/-- Definitional formula for `avgPEP`. -/
theorem avgPEP_def {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ) (c0 c1 : Fin N → ZMod 2) :
    avgPEP hN Es N0 c0 c1 = ∫ α, condPEP hN Es N0 α c0 c1 ∂rayleighBlockMeasure L := by rfl

/-- Preimage of `pairwiseErrorSet` under the AWGN noise shift. -/
theorem pairwiseErrorSet_preimage_eq {L M N : ℕ} (hN : L * M = N) (Es : ℝ)
    (α : Fin L → ℝ) (c0 c1 : Fin N → ZMod 2) :
    (fun n : Fin L × Fin M → ℝ ↦
      fun p ↦ α p.1 * bpskSymbol Es (c0 (blockCoordEquiv hN p)) + n p) ⁻¹'
        pairwiseErrorSet hN Es α c0 c1 =
      { n : Fin L × Fin M → ℝ |
        (1 / 2 : ℝ) * ∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
            bpskSymbol Es (c0 (blockCoordEquiv hN p)))) ^ 2 <
          ∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
            bpskSymbol Es (c0 (blockCoordEquiv hN p)))) * n p } := by
  ext n
  simp only [Set.mem_preimage, mem_pairwiseErrorSet_iff, Set.mem_ofPred_eq,
    blockSlice_apply, ← Fintype.sum_prod_type']
  have hsum : (∑ p : Fin L × Fin M, (α p.1 * bpskSymbol Es (c0 (blockCoordEquiv hN p)) + n p -
        α p.1 * bpskSymbol Es (c1 (blockCoordEquiv hN p))) ^ 2) -
      (∑ p : Fin L × Fin M, (α p.1 * bpskSymbol Es (c0 (blockCoordEquiv hN p)) + n p -
        α p.1 * bpskSymbol Es (c0 (blockCoordEquiv hN p))) ^ 2) =
      (∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
        bpskSymbol Es (c0 (blockCoordEquiv hN p)))) ^ 2) -
      2 * ∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
        bpskSymbol Es (c0 (blockCoordEquiv hN p)))) * n p := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor <;> intro h <;> linarith

/-- Total squared weighted BPSK Euclidean difference across `L` fading blocks. -/
theorem sum_weighted_bpsk_diff_sq {L M N : ℕ} (hN : L * M = N) {Es : ℝ} (hEs : 0 ≤ Es)
    (α : Fin L → ℝ) (c0 c1 : Fin N → ZMod 2) :
    ∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
        bpskSymbol Es (c0 (blockCoordEquiv hN p)))) ^ 2 =
      4 * Es * ∑ l : Fin L, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hrow (l : Fin L) :
      ∑ m : Fin M, (α l * (bpskSymbol Es (c1 (blockCoordEquiv hN (l, m))) -
          bpskSymbol Es (c0 (blockCoordEquiv hN (l, m))))) ^ 2 =
      4 * Es * ((α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ)) := by
    have hf (m : Fin M) : (α l * (bpskSymbol Es (c1 (blockCoordEquiv hN (l, m))) -
          bpskSymbol Es (c0 (blockCoordEquiv hN (l, m))))) ^ 2 =
        (α l) ^ 2 * (bpskSymbol Es (blockSlice hN c0 l m) -
          bpskSymbol Es (blockSlice hN c1 l m)) ^ 2 := by simp only [blockSlice_apply]; ring
    simp_rw [hf]; rw [← Finset.mul_sum, sum_bpskSymbol_sub_sq_eq hN hEs c0 c1 l]; ring
  simp_rw [hrow, ← Finset.mul_sum]

/-- Measurability of `pairwiseErrorSet`. -/
theorem measurableSet_pairwiseErrorSet {L M N : ℕ} (hN : L * M = N) (Es : ℝ)
    (α : Fin L → ℝ) (c0 c1 : Fin N → ZMod 2) :
    MeasurableSet (pairwiseErrorSet hN Es α c0 c1) := by
  rw [pairwiseErrorSet_def]
  have hm (c : Fin N → ZMod 2) : Measurable fun y : Fin L × Fin M → ℝ ↦
      ∑ l : Fin L, ∑ m : Fin M, (y (l, m) - α l * bpskSymbol Es (blockSlice hN c l m)) ^ 2 :=
    Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun m _ ↦
      ((measurable_pi_apply (l, m)).sub measurable_const).pow_const 2
  exact measurableSet_lt (hm c1) (hm c0)

private lemma condPEP_eq_awgn_tail {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (α : Fin L → ℝ) (c0 c1 : Fin N → ZMod 2) :
    condPEP hN Es N0 α c0 c1 = (awgnNoiseMeasure L M N0).real
      { n : Fin L × Fin M → ℝ |
        (1 / 2 : ℝ) * ∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
            bpskSymbol Es (c0 (blockCoordEquiv hN p)))) ^ 2 <
          ∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
            bpskSymbol Es (c0 (blockCoordEquiv hN p)))) * n p } := by
  rw [condPEP_def, condReceivedMeasure_def, Measure.real,
    Measure.map_apply (measurable_shift_noise hN Es α c0)
      (measurableSet_pairwiseErrorSet hN Es α c0 c1),
    pairwiseErrorSet_preimage_eq]
  rfl

private lemma hasLaw_linearForm_awgn {L M : ℕ} {N0 : ℝ} (hN0 : 0 < N0)
    (a : Fin L × Fin M → ℝ) :
    HasLaw (fun n : Fin L × Fin M → ℝ ↦ ∑ p, a p * n p)
      (gaussianReal 0 (NNReal.mk ((N0 / 2) * ∑ p, (a p) ^ 2)
        (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))))
      (awgnNoiseMeasure L M N0) := by
  have hindep : iIndepFun (fun (p : Fin L × Fin M) (n : Fin L × Fin M → ℝ) ↦ a p * n p)
      (awgnNoiseMeasure L M N0) := by
    rw [awgnNoiseMeasure_def]
    exact iIndepFun_pi fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
  have hlaw (p : Fin L × Fin M) :
      HasLaw (fun n : Fin L × Fin M → ℝ ↦ a p * n p)
        (gaussianReal 0 (NNReal.mk ((a p) ^ 2) (sq_nonneg _) * Real.toNNReal (N0 / 2)))
        (awgnNoiseMeasure L M N0) := by
    have heval : HasLaw (fun n : Fin L × Fin M → ℝ ↦ n p)
        (gaussianReal 0 (Real.toNNReal (N0 / 2))) (awgnNoiseMeasure L M N0) := by
      refine ⟨(measurable_pi_apply p).aemeasurable, ?_⟩
      rw [awgnNoiseMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin L × Fin M ↦
        gaussianReal 0 (Real.toNNReal (N0 / 2))) p).map_eq
    simpa [mul_zero] using gaussianReal_const_mul heval (a p)
  have hsum := hindep.hasLaw_sum_gaussianReal hlaw
  have hvar : (∑ p : Fin L × Fin M,
      NNReal.mk ((a p) ^ 2) (sq_nonneg _) * Real.toNNReal (N0 / 2)) =
      NNReal.mk ((N0 / 2) * ∑ p : Fin L × Fin M, (a p) ^ 2)
        (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) := by
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk,
      Real.coe_toNNReal (N0 / 2) (by linarith), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simpa [hvar] using hsum

/-- Exact Gaussian $Q$-function formula for the conditional pairwise error probability:
$P(\mathbf{c}^{(0)} \to \mathbf{c}^{(1)} \mid \bm{\alpha}) =
Q\bigl(\sqrt{2 (E_s / N_0) \sum_{l=1}^L \alpha_l^2 d_l}\bigr)$ whenever the squared distance
is positive (correcting Eq. (11), line 213). -/
theorem condPEP_eq_gaussianQ {L M N : ℕ} (hN : L * M = N) {Es N0 : ℝ}
    (hEs : 0 < Es) (hN0 : 0 < N0) (α : Fin L → ℝ) (c0 c1 : Fin N → ZMod 2)
    (hpos : 0 < ∑ l : Fin L, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ)) :
    condPEP hN Es N0 α c0 c1 = gaussianQ (Real.sqrt (2 * (Es / N0) *
      ∑ l : Fin L, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ))) := by
  let a : Fin L × Fin M → ℝ := fun p ↦ α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
    bpskSymbol Es (c0 (blockCoordEquiv hN p)))
  set S : ℝ := ∑ p : Fin L × Fin M, (a p) ^ 2
  have hS : S = 4 * Es * ∑ l : Fin L, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ) :=
    sum_weighted_bpsk_diff_sq hN hEs.le α c0 c1
  have hSpos : 0 < S := by rw [hS]; positivity
  let v : ℝ≥0 := NNReal.mk ((N0 / 2) * S) (by positivity)
  have hvne : v ≠ 0 := fun h ↦ by
    have : (N0 / 2) * S = 0 := congrArg NNReal.toReal h; nlinarith
  have hlaw : HasLaw (fun n : Fin L × Fin M → ℝ ↦ ∑ p, a p * n p)
      (gaussianReal 0 v) (awgnNoiseMeasure L M N0) := hasLaw_linearForm_awgn hN0 a
  rw [condPEP_eq_awgn_tail,
    hlaw.measureReal_eq (p := fun z ↦ (1 / 2 : ℝ) * S < z) measurableSet_Ioi,
    gaussianQ_eq_measureReal_Ioi]
  change (gaussianReal 0 v).real (Set.Ioi ((1 / 2 : ℝ) * S)) = _
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hvne,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
  congr 1
  simp only [v, NNReal.coe_mk, NNReal.coe_one, Real.sqrt_one, div_one, zero_sub]
  rw [neg_div, neg_inj, div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne',
    ← Real.sqrt_mul (by positivity)]
  have hrad : (2 * (Es / N0) *
      ∑ l : Fin L, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ)) * ((N0 / 2) * S) =
      ((1 / 2 : ℝ) * S) ^ 2 := by rw [hS]; field_simp [hN0.ne']; ring
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- Counterexample to the second equality of Eq. (11) (line 213):
for `L = 2, M = 1, N = 2`, `Es = 1, N0 = 1`, `α = ![1, 1]`, `c0 = 0`, `c1 = ![1, 0]`,
the conditional PEP `Q(√2)` strictly exceeds the paper's per-block product `Q(√2) * Q(0)`. -/
theorem condPEP_ne_prod_gaussianQ_counterexample :
    let hN : 2 * 1 = 2 := rfl
    let α : Fin 2 → ℝ := ![1, 1]
    let c0 : Fin 2 → ZMod 2 := 0
    let c1 : Fin 2 → ZMod 2 := ![1, 0]
    condPEP hN 1 1 α c0 c1 ≠ ∏ l : Fin 2, gaussianQ (Real.sqrt (2 * (1 / 1) *
      ((α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ)))) := by
  intro hN α c0 c1
  have hcoord0 : blockCoordEquiv hN (0, 0) = 0 := by
    rw [blockCoordEquiv_def]; apply Fin.ext; simp [finProdFinEquiv]
  have hcoord1 : blockCoordEquiv hN (1, 0) = 1 := by
    rw [blockCoordEquiv_def]; apply Fin.ext; simp [finProdFinEquiv]
  have hd0 : blockHammingDistVec hN c0 c1 0 = 1 := by
    rw [blockHammingDistVec_apply, hammingDist, Finset.card_eq_one]
    refine ⟨0, ?_⟩; ext k; fin_cases k; simp [c0, c1, blockSlice_apply, hcoord0]
  have hd1 : blockHammingDistVec hN c0 c1 1 = 0 := by
    rw [blockHammingDistVec_apply, hammingDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _; fin_cases k; simp [c0, c1, blockSlice_apply, hcoord1]
  have hsum : ∑ l : Fin 2, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ) = 1 := by
    rw [Fin.sum_univ_two, hd0, hd1]; simp [α]
  have hpos : 0 < ∑ l : Fin 2, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ) := by
    rw [hsum]; exact zero_lt_one
  rw [condPEP_eq_gaussianQ hN zero_lt_one zero_lt_one α c0 c1 hpos, hsum, Fin.prod_univ_two,
    hd0, hd1]
  simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, Nat.cast_one, Nat.cast_zero,
    div_one, mul_one, mul_zero, Real.sqrt_zero, gaussianQ_zero]
  have hq : 0 < gaussianQ (√2) := gaussianQ_pos (√2)
  linarith

/-- Chernoff upper bound on conditional PEP (Eq. (11), third line, line 214):
$P(\mathbf{c}^{(0)} \to \mathbf{c}^{(1)} \mid \bm{\alpha}) \le
\prod_{l=1}^L \exp(-\alpha_l^2 d_l E_s / N_0)$. -/
theorem condPEP_le_prod_exp {L M N : ℕ} (hN : L * M = N) {Es N0 : ℝ}
    (hEs : 0 ≤ Es) (hN0 : 0 < N0) (α : Fin L → ℝ) (c0 c1 : Fin N → ZMod 2) :
    condPEP hN Es N0 α c0 c1 ≤
      ∏ l : Fin L, Real.exp (-(α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ) * (Es / N0)) := by
  by_cases hsum : 0 < ∑ l : Fin L, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ)
  · by_cases hEs0 : Es = 0
    · subst hEs0; rw [condPEP_eq_awgn_tail]
      have hzero (p : Fin L × Fin M) : α p.1 * (bpskSymbol 0 (c1 (blockCoordEquiv hN p)) -
            bpskSymbol 0 (c0 (blockCoordEquiv hN p))) = 0 := by
        rcases zmod2_eq_zero_or_one (c1 (blockCoordEquiv hN p)) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (c0 (blockCoordEquiv hN p)) with h2 | h2 <;> simp [h1, h2]
      simp [hzero]
    · rw [condPEP_eq_gaussianQ hN (lt_of_le_of_ne hEs (Ne.symm hEs0)) hN0 α c0 c1 hsum]
      refine (gaussianQ_le_half_mul_exp_neg_sq_div_two (Real.sqrt_nonneg _)).trans ?_
      refine (mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)).trans (le_of_eq ?_)
      rw [Real.sq_sqrt (by positivity), ← Real.exp_sum]; congr 1; rw [← Finset.sum_mul]
      have hneg : ∑ l : Fin L, -(α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ) =
          -(∑ l : Fin L, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ)) := by
        simp [Finset.sum_neg_distrib]
      rw [hneg]; ring
  · have hzero_sum : ∑ l : Fin L, (α l) ^ 2 * (blockHammingDistVec hN c0 c1 l : ℝ) = 0 :=
      le_antisymm (not_lt.mp hsum)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have ha_sq : ∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
          bpskSymbol Es (c0 (blockCoordEquiv hN p)))) ^ 2 = 0 := by
      rw [sum_weighted_bpsk_diff_sq hN hEs α c0 c1, hzero_sum, mul_zero]
    have ha_zero (p : Fin L × Fin M) : α p.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN p)) -
          bpskSymbol Es (c0 (blockCoordEquiv hN p))) = 0 :=
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha_sq p
        (Finset.mem_univ p))
    rw [condPEP_eq_awgn_tail]
    simp only [ha_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, zero_mul, lt_self_iff_false, Set.ofPred_false,
      measureReal_empty]
    exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Integrability of `condPEP` with respect to `rayleighBlockMeasure L`. -/
theorem integrable_condPEP {L M N : ℕ} (hN : L * M = N) (Es N0 : ℝ)
    (c0 c1 : Fin N → ZMod 2) :
    Integrable (fun α : Fin L → ℝ ↦ condPEP hN Es N0 α c0 c1) (rayleighBlockMeasure L) := by
  let S : Set ((Fin L → ℝ) × (Fin L × Fin M → ℝ)) :=
    { p | (1 / 2 : ℝ) * ∑ q : Fin L × Fin M, (p.1 q.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN q))
            - bpskSymbol Es (c0 (blockCoordEquiv hN q)))) ^ 2 <
          ∑ q : Fin L × Fin M, (p.1 q.1 * (bpskSymbol Es (c1 (blockCoordEquiv hN q)) -
            bpskSymbol Es (c0 (blockCoordEquiv hN q)))) * p.2 q }
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_const.mul (Finset.measurable_sum _ fun q _ ↦
      (((measurable_pi_apply q.1).comp measurable_fst).mul measurable_const).pow_const 2))
    (Finset.measurable_sum _ fun q _ ↦ ((((measurable_pi_apply q.1).comp measurable_fst).mul
      measurable_const).mul ((measurable_pi_apply q).comp measurable_snd)))
  have hm : Measurable fun α : Fin L → ℝ ↦ condPEP hN Es N0 α c0 c1 := by
    have hfun : (fun α : Fin L → ℝ ↦ condPEP hN Es N0 α c0 c1) =
        fun α ↦ (awgnNoiseMeasure L M N0 (Prod.mk α ⁻¹' S)).toReal := by
      funext α; rw [condPEP_eq_awgn_tail, Measure.real]; rfl
    rw [hfun]
    exact ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (ν := awgnNoiseMeasure L M N0) hS)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ ↦ ?_)
  rw [condPEP_def, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

/-- **Theorem 1** (Eqs. (10) and (13)):
on the $L$-block Rayleigh fading channel, the average pairwise error probability between any
two codewords `c0` and `c1` satisfies
$P(\mathbf{c}^{(0)} \to \mathbf{c}^{(1)}) \le \prod_{l=1}^L (1 + d_l E_s / N_0)^{-1}$. -/
theorem avgPEP_le_prod_inv {L M N : ℕ} (hN : L * M = N) {Es N0 : ℝ}
    (hEs : 0 ≤ Es) (hN0 : 0 < N0) (c0 c1 : Fin N → ZMod 2) :
    avgPEP hN Es N0 c0 c1 ≤
      ∏ l : Fin L, (1 / (1 + (blockHammingDistVec hN c0 c1 l : ℝ) * (Es / N0))) := by
  let c : Fin L → ℝ := fun l ↦ (blockHammingDistVec hN c0 c1 l : ℝ) * (Es / N0)
  have hc : ∀ l, 0 ≤ c l := fun l ↦ mul_nonneg (Nat.cast_nonneg _) (div_nonneg hEs hN0.le)
  have hint_rhs : Integrable (fun α : Fin L → ℝ ↦ ∏ l : Fin L, Real.exp (-c l * (α l) ^ 2))
      (rayleighBlockMeasure L) := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun α ↦ ?_)
    · exact (Finset.measurable_prod _ fun l _ ↦ Real.measurable_exp.comp
        (measurable_const.mul ((measurable_pi_apply l).pow_const 2))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun l _ ↦
        Real.exp_le_one_iff.mpr (by nlinarith [hc l, sq_nonneg (α l)])
  rw [avgPEP_def, ← integral_prod_exp_rayleighBlockMeasure c hc]
  refine integral_mono (integrable_condPEP hN Es N0 c0 c1) hint_rhs fun α ↦ ?_
  refine (condPEP_le_prod_exp hN hEs hN0 α c0 c1).trans (le_of_eq ?_)
  exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; simp only [c]; ring

/-- All-zero transmitted codeword specialization of Theorem 1 (Eq. (10)). -/
theorem avgPEP_zero_le_prod_inv {L M N : ℕ} (hN : L * M = N) {Es N0 : ℝ}
    (hEs : 0 ≤ Es) (hN0 : 0 < N0) (c1 : Fin N → ZMod 2) :
    avgPEP hN Es N0 0 c1 ≤
      ∏ l : Fin L, (1 / (1 + (blockWeightVec hN c1 l : ℝ) * (Es / N0))) := by
  have h := avgPEP_le_prod_inv hN hEs hN0 0 c1
  rwa [blockHammingDistVec_zero_left] at h

end Papers.arxiv_2003_13320
