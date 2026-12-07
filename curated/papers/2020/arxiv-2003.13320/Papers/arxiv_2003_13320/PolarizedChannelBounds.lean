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

public import Papers.arxiv_2003_13320.BlockFadingChannel

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Polarized Channel Bhattacharyya Bounds and Split Polar Spectrum Union Bounds

This module formalizes Eq. (4) and Corollary 1 (Sections II.C & III.B) of Kai Niu and Yan Li,
"Polar Coded Diversity on Block Fading Channels via Polar Spectrum" (`arXiv:2003.13320v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_13320.polarizedLikelihood`,
  `Papers.arxiv_2003_13320.polarizedBitErrorSet`,
  `Papers.arxiv_2003_13320.condPolarizedErrorProb`,
  `Papers.arxiv_2003_13320.interleavedPolarizedErrorProb`,
  `Papers.arxiv_2003_13320.polarizedChannelErrorProb`: polarized channel likelihoods and
  Rayleigh-averaged error probabilities under arbitrary coordinate permutations.
* `Papers.arxiv_2003_13320.interleavedPolarizedErrorProb_le_sum_prod_inv`: Rayleigh-averaged
  Bhattacharyya union bound under arbitrary coordinate interleaving.
* `Papers.arxiv_2003_13320.polarizedChannelErrorProb_le_splitPolarSpectrum`: Corollary 1
  (Eq. (14)), split-polar-spectrum upper bound.
* `Papers.arxiv_2003_13320.maxLogPolarizedErrorProb_le_sum` and
  `Papers.arxiv_2003_13320.polarizedChannelErrorProb_oneBlock_le_sum`: Eq. (4),
  single-block polar-spectrum union bound.

## Source correspondence

* `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`):
  * Section II.C (Eq. (4), line 148): `maxLogPolarizedErrorProb`,
    `maxLogPolarizedErrorProb_le_sum`, `polarizedChannelErrorProb_oneBlock_le_sum`.
  * Section III.A (line 196): `polarizedLikelihood`.
  * Section III.B (Corollary 1, Eq. (14)):
    `polarizedChannelErrorProb`, `polarizedChannelErrorProb_le_splitPolarSpectrum`.
-/

public section

namespace Papers.arxiv_2003_13320

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal

/-- Polarized synthetic channel likelihood $W_N^{(i)}(\mathbf{y}, u_1^{i-1} \mid b, \bm{\alpha})$
under coordinate permutation `perm` (Section II.B & III.A, line 196). -/
noncomputable def polarizedLikelihood {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ)
    (j : Fin (2 ^ n)) (uPrefix : Fin (2 ^ n) → ZMod 2) (b : ZMod 2) : ℝ :=
  (2 : ℝ) ^ (-((2 ^ n - 1 : ℕ) : ℝ)) *
    ∑ w : { w : Fin (2 ^ n) → ZMod 2 //
        (∀ r : Fin (2 ^ n), r.1 < j.1 → w r = uPrefix r) ∧ w j = b },
      condChannelDensity hN Es N0 α (interleavedWord perm (w.1 ᵥ* polarMatrix n)) y

/-- Definitional formula for `polarizedLikelihood`. -/
theorem polarizedLikelihood_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ)
    (j : Fin (2 ^ n)) (uPrefix : Fin (2 ^ n) → ZMod 2) (b : ZMod 2) :
    polarizedLikelihood hN perm Es N0 α y j uPrefix b =
      (2 : ℝ) ^ (-((2 ^ n - 1 : ℕ) : ℝ)) *
        ∑ w : { w : Fin (2 ^ n) → ZMod 2 //
            (∀ r : Fin (2 ^ n), r.1 < j.1 → w r = uPrefix r) ∧ w j = b },
          condChannelDensity hN Es N0 α (interleavedWord perm (w.1 ᵥ* polarMatrix n)) y := by rfl

/-- ML decision error event on the `j`-th polarized channel under transmitted all-zero word. -/
def polarizedBitErrorSet {n L M : ℕ} (hN : L * M = 2 ^ n) (perm : Equiv.Perm (Fin (2 ^ n)))
    (Es N0 : ℝ) (α : Fin L → ℝ) (j : Fin (2 ^ n)) : Set (Fin L × Fin M → ℝ) :=
  { y | polarizedLikelihood hN perm Es N0 α y j 0 0 ≤
    polarizedLikelihood hN perm Es N0 α y j 0 1 }

/-- Definitional formula for `polarizedBitErrorSet`. -/
theorem polarizedBitErrorSet_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (j : Fin (2 ^ n)) :
    polarizedBitErrorSet hN perm Es N0 α j = { y | polarizedLikelihood hN perm Es N0 α y j 0 0 ≤
      polarizedLikelihood hN perm Es N0 α y j 0 1 } := by rfl

@[simp, grind =]
theorem mem_polarizedBitErrorSet_iff {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (j : Fin (2 ^ n))
    (y : Fin L × Fin M → ℝ) :
    y ∈ polarizedBitErrorSet hN perm Es N0 α j ↔
      polarizedLikelihood hN perm Es N0 α y j 0 0 ≤
        polarizedLikelihood hN perm Es N0 α y j 0 1 := by rfl

/-- Conditional bit-error probability on the `j`-th polarized channel under `perm`. -/
noncomputable def condPolarizedErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (j : Fin (2 ^ n)) : ℝ :=
  (condReceivedMeasure hN Es N0 α 0).real (polarizedBitErrorSet hN perm Es N0 α j)

/-- Definitional formula for `condPolarizedErrorProb`. -/
theorem condPolarizedErrorProb_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (j : Fin (2 ^ n)) :
    condPolarizedErrorProb hN perm Es N0 α j =
      (condReceivedMeasure hN Es N0 α 0).real (polarizedBitErrorSet hN perm Es N0 α j) := by rfl

/-- Rayleigh-averaged polarized channel error probability under coordinate permutation `perm`. -/
noncomputable def interleavedPolarizedErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (j : Fin (2 ^ n)) : ℝ :=
  ∫ α, condPolarizedErrorProb hN perm Es N0 α j ∂rayleighBlockMeasure L

/-- Definitional formula for `interleavedPolarizedErrorProb`. -/
theorem interleavedPolarizedErrorProb_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    interleavedPolarizedErrorProb hN perm Es N0 j =
      ∫ α, condPolarizedErrorProb hN perm Es N0 α j ∂rayleighBlockMeasure L := by rfl

/-- Error probability $P(W_N^{(i)})$ of the `j`-th polarized channel under block mapping. -/
noncomputable def polarizedChannelErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (Es N0 : ℝ) (j : Fin (2 ^ n)) : ℝ :=
  interleavedPolarizedErrorProb hN (Equiv.refl (Fin (2 ^ n))) Es N0 j

/-- Definitional formula for `polarizedChannelErrorProb`. -/
theorem polarizedChannelErrorProb_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    polarizedChannelErrorProb hN Es N0 j =
      interleavedPolarizedErrorProb hN (Equiv.refl (Fin (2 ^ n))) Es N0 j := by rfl

/-- Joint measurability of `polarizedLikelihood` in `(α, y)` for fixed prefix `uPrefix`. -/
theorem measurable_polarizedLikelihood_joint {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (j : Fin (2 ^ n))
    (uPrefix : Fin (2 ^ n) → ZMod 2) (b : ZMod 2) :
    Measurable fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
      polarizedLikelihood hN perm Es N0 p.1 p.2 j uPrefix b := by
  simp_rw [polarizedLikelihood_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
    measurable_condChannelDensity hN Es N0 _)

/-- Direct measurability of `polarizedLikelihood` in `y` for fixed CSI `α`. -/
theorem measurable_polarizedLikelihood_y {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (j : Fin (2 ^ n))
    (uPrefix : Fin (2 ^ n) → ZMod 2) (b : ZMod 2) :
    Measurable fun y : Fin L × Fin M → ℝ ↦
      polarizedLikelihood hN perm Es N0 α y j uPrefix b := by
  simp_rw [polarizedLikelihood_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
    measurable_condChannelDensity_y hN Es N0 α _)

/-- Direct measurability of `polarizedLikelihood` composed with the all-zero channel shift. -/
theorem measurable_polarizedLikelihood_shift {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (j : Fin (2 ^ n))
    (uPrefix : Fin (2 ^ n) → ZMod 2) (b : ZMod 2) :
    Measurable fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
      polarizedLikelihood hN perm Es N0 p.1
        (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) j uPrefix b := by
  simp_rw [polarizedLikelihood_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
    measurable_condChannelDensity_shift hN Es N0 _)

private lemma measurableSet_polarizedBitErrorSet {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (j : Fin (2 ^ n)) :
    MeasurableSet (polarizedBitErrorSet hN perm Es N0 α j) :=
  measurableSet_le (measurable_polarizedLikelihood_y hN perm Es N0 α j 0 0)
    (measurable_polarizedLikelihood_y hN perm Es N0 α j 0 1)

/-- Integrability of `condPolarizedErrorProb` under `rayleighBlockMeasure L`. -/
theorem integrable_condPolarizedErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    Integrable (fun α : Fin L → ℝ ↦ condPolarizedErrorProb hN perm Es N0 α j)
      (rayleighBlockMeasure L) := by
  let S : Set ((Fin L → ℝ) × (Fin L × Fin M → ℝ)) :=
    { p | polarizedLikelihood hN perm Es N0 p.1
            (fun q ↦ p.1 q.1 * bpskSymbol Es 0 + p.2 q) j 0 0 ≤
          polarizedLikelihood hN perm Es N0 p.1
            (fun q ↦ p.1 q.1 * bpskSymbol Es 0 + p.2 q) j 0 1 }
  have hS : MeasurableSet S := measurableSet_le
    (measurable_polarizedLikelihood_shift hN perm Es N0 j 0 0)
    (measurable_polarizedLikelihood_shift hN perm Es N0 j 0 1)
  have hm : Measurable fun α : Fin L → ℝ ↦ condPolarizedErrorProb hN perm Es N0 α j := by
    have hEq : (fun α : Fin L → ℝ ↦ condPolarizedErrorProb hN perm Es N0 α j) =
        fun α ↦ (awgnNoiseMeasure L M N0 (Prod.mk α ⁻¹' S)).toReal := by
      funext α
      rw [condPolarizedErrorProb_def, condReceivedMeasure_def, Measure.real,
        Measure.map_apply (measurable_shift_noise hN Es α 0)
          (measurableSet_polarizedBitErrorSet hN perm Es N0 α j)]
      rfl
    rw [hEq]
    exact ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (ν := awgnNoiseMeasure L M N0) hS)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ ↦ ?_)
  rw [condPolarizedErrorProb_def, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private lemma bhattacharyya_gaussian_1d (m0 m1 : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y : ℝ, Real.sqrt (gaussianPDFReal m0 v y * gaussianPDFReal m1 v y) =
      Real.exp (-(m0 - m1) ^ 2 / (8 * (v : ℝ))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let m : ℝ := (m0 + m1) / 2
  have hpoint (y : ℝ) : Real.sqrt (gaussianPDFReal m0 v y * gaussianPDFReal m1 v y) =
      Real.exp (-(m0 - m1) ^ 2 / (8 * (v : ℝ))) * gaussianPDFReal m v y := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def]
    have hcoeff_nn : 0 ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    have halg : -((y - m0) ^ 2) / (2 * (v : ℝ)) + -((y - m1) ^ 2) / (2 * (v : ℝ)) =
        (-(m0 - m1) ^ 2 / (8 * (v : ℝ)) + -(y - m) ^ 2 / (2 * (v : ℝ))) +
        (-(m0 - m1) ^ 2 / (8 * (v : ℝ)) + -(y - m) ^ 2 / (2 * (v : ℝ))) := by
      simp only [m]; field_simp [hvpos.ne']; ring
    have hexp_eq :
        ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(y - m0) ^ 2 / (2 * (v : ℝ)))) *
          ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(y - m1) ^ 2 / (2 * (v : ℝ)))) =
        ((√(2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(m0 - m1) ^ 2 / (8 * (v : ℝ)) + -(y - m) ^ 2 / (2 * (v : ℝ)))) ^ 2 := by
      calc _ = ((√(2 * Real.pi * (v : ℝ)))⁻¹) ^ 2 *
              Real.exp (-(y - m0) ^ 2 / (2 * (v : ℝ)) + -(y - m1) ^ 2 / (2 * (v : ℝ))) := by
            rw [Real.exp_add]; ring
        _ = ((√(2 * Real.pi * (v : ℝ)))⁻¹) ^ 2 *
              (Real.exp (-(m0 - m1) ^ 2 / (8 * (v : ℝ)) + -(y - m) ^ 2 / (2 * (v : ℝ)))) ^ 2 := by
            rw [halg, Real.exp_add, ← sq]
        _ = _ := by ring
    rw [hexp_eq, Real.sqrt_sq (mul_nonneg hcoeff_nn (Real.exp_pos _).le), Real.exp_add]; ring
  simp_rw [hpoint]; rw [integral_const_mul, integral_gaussianPDFReal_eq_one m hv, mul_one]

private lemma bhattacharyya_channel_integral {L M N : ℕ} (hN : L * M = N)
    {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0) (α : Fin L → ℝ) (c : Fin N → ZMod 2) :
    ∫⁻ y : Fin L × Fin M → ℝ,
        ENNReal.ofReal (Real.sqrt (condChannelDensity hN Es N0 α 0 y *
          condChannelDensity hN Es N0 α c y)) =
      ENNReal.ofReal
        (∏ l : Fin L, Real.exp (-(α l) ^ 2 * (blockWeightVec hN c l : ℝ) * (Es / N0))) := by
  have hv : (Real.toNNReal (N0 / 2) : ℝ) = N0 / 2 := Real.coe_toNNReal (N0 / 2) (by linarith)
  have hvne : Real.toNNReal (N0 / 2) ≠ 0 := fun h ↦ by
    have := Real.toNNReal_eq_zero.mp h; linarith
  let m0 (p : Fin L × Fin M) : ℝ := α p.1 * bpskSymbol Es 0
  let mc (p : Fin L × Fin M) : ℝ := α p.1 * bpskSymbol Es (c (blockCoordEquiv hN p))
  let v0 : ℝ≥0 := Real.toNNReal (N0 / 2)
  let f : Fin L × Fin M → ℝ → ℝ≥0∞ := fun p t ↦
    ENNReal.ofReal (Real.sqrt (gaussianPDFReal (m0 p) v0 t * gaussianPDFReal (mc p) v0 t))
  have hpoint (y : Fin L × Fin M → ℝ) :
      ENNReal.ofReal (Real.sqrt (condChannelDensity hN Es N0 α 0 y *
        condChannelDensity hN Es N0 α c y)) = ∏ p : Fin L × Fin M, f p (y p) := by
    rw [condChannelDensity_eq_prod_gaussianPDFReal hN Es hN0 α 0 y,
      condChannelDensity_eq_prod_gaussianPDFReal hN Es hN0 α c y, ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ fun _ _ ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _)
        (gaussianPDFReal_nonneg _ _ _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
    rfl
  simp_rw [hpoint]
  rw [volume_pi, TauCeti.lintegral_fintype_prod_eq_prod
    (fun _ : Fin L × Fin M ↦ (volume : Measure ℝ))
    (f := f) (fun p ↦ ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      ((measurable_gaussianPDFReal _ _).mul (measurable_gaussianPDFReal _ _))))]
  have h1d (p : Fin L × Fin M) :
      ∫⁻ t : ℝ, f p t = ENNReal.ofReal (Real.exp (-(m0 p - mc p) ^ 2 / (4 * N0))) := by
    have hint : Integrable (fun t : ℝ ↦
        Real.sqrt (gaussianPDFReal (m0 p) v0 t * gaussianPDFReal (mc p) v0 t)) := by
      refine ((integrable_gaussianPDFReal (m0 p) v0).add
        (integrable_gaussianPDFReal (mc p) v0)).mono'
        (Real.continuous_sqrt.measurable.comp ((measurable_gaussianPDFReal _ _).mul
          (measurable_gaussianPDFReal _ _))).aestronglyMeasurable (.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
      have ha := gaussianPDFReal_nonneg (m0 p) v0 t
      have hb := gaussianPDFReal_nonneg (mc p) v0 t
      rw [Real.sqrt_mul ha]
      nlinarith [sq_nonneg (Real.sqrt (gaussianPDFReal (m0 p) v0 t) -
        Real.sqrt (gaussianPDFReal (mc p) v0 t)), Real.sq_sqrt ha, Real.sq_sqrt hb]
    change ∫⁻ t : ℝ, ENNReal.ofReal _ = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Real.sqrt_nonneg _),
      bhattacharyya_gaussian_1d (m0 p) (mc p) hvne, hv]
    congr 2; ring
  simp_rw [h1d]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  congr 1; rw [← Real.exp_sum, ← Real.exp_sum]; congr 1
  have hsum : ∑ p : Fin L × Fin M, -(m0 p - mc p) ^ 2 / (4 * N0) =
      -(∑ p : Fin L × Fin M, (α p.1 * (bpskSymbol Es (c (blockCoordEquiv hN p)) -
        bpskSymbol Es ((0 : Fin N → ZMod 2) (blockCoordEquiv hN p)))) ^ 2) / (4 * N0) := by
    rw [neg_div, ← Finset.sum_div, ← neg_div, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [m0, mc, Pi.zero_apply]; ring
  rw [hsum, sum_weighted_bpsk_diff_sq hN hEs α 0 c, blockHammingDistVec_zero_left,
    ← Finset.sum_mul]
  have hneg : ∑ l : Fin L, -(α l) ^ 2 * (blockWeightVec hN c l : ℝ) =
      -(∑ l : Fin L, (α l) ^ 2 * (blockWeightVec hN c l : ℝ)) := by
    simp [Finset.sum_neg_distrib]
  rw [hneg]; field_simp [hN0.ne']

/-- Bhattacharyya union bound on conditional polarized channel error probability for any
coordinate permutation `perm`. -/
theorem condPolarizedErrorProb_le_sum_exp {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0)
    (α : Fin L → ℝ) (j : Fin (2 ^ n)) :
    condPolarizedErrorProb hN perm Es N0 α j ≤
      ∑ c ∈ (Set.toFinite (polarCosetSubcode n j)).toFinset, ∏ l : Fin L,
        Real.exp (-(α l) ^ 2 * (blockWeightVec hN (interleavedWord perm c) l : ℝ) * (Es / N0)) := by
  let D : Finset (Fin (2 ^ n) → ZMod 2) := (Set.toFinite (polarCosetSubcode n j)).toFinset
  have hsum_eq (y : Fin L × Fin M → ℝ) :
      ∑ w : { w : Fin (2 ^ n) → ZMod 2 //
          (∀ r : Fin (2 ^ n), r.1 < j.1 → w r = (0 : Fin (2 ^ n) → ZMod 2) r) ∧ w j = 1 },
        condChannelDensity hN Es N0 α (interleavedWord perm (w.1 ᵥ* polarMatrix n)) y =
      ∑ c ∈ D, condChannelDensity hN Es N0 α (interleavedWord perm c) y := by
    refine Finset.sum_bij (fun w _ ↦ w.1 ᵥ* polarMatrix n) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro w _
      rw [Set.Finite.mem_toFinset, mem_polarCosetSubcode_iff_exists_vecMul]
      exact ⟨w.1, w.2.1, w.2.2, rfl⟩
    · intro w1 _ w2 _ h
      exact Subtype.ext (by
        have h' := congrArg (· ᵥ* polarMatrix n) h
        simpa [vecMul_polarMatrix_polarMatrix] using h')
    · intro c hc
      rw [Set.Finite.mem_toFinset, mem_polarCosetSubcode_iff_exists_vecMul] at hc
      obtain ⟨w, hw1, hw2, rfl⟩ := hc
      exact ⟨⟨w, hw1, hw2⟩, Finset.mem_univ _, rfl⟩
  have hpoint (y : Fin L × Fin M → ℝ) :
      (polarizedBitErrorSet hN perm Es N0 α j).indicator
        (fun y ↦ ENNReal.ofReal (condChannelDensity hN Es N0 α 0 y)) y ≤
      ∑ c ∈ D, ENNReal.ofReal (Real.sqrt (condChannelDensity hN Es N0 α 0 y *
        condChannelDensity hN Es N0 α (interleavedWord perm c) y)) := by
    by_cases hy : y ∈ polarizedBitErrorSet hN perm Es N0 α j
    · rw [Set.indicator_of_mem hy]
      have hpos0 := condChannelDensity_pos hN Es hN0 α 0 y
      have hle_sum : condChannelDensity hN Es N0 α 0 y ≤
          ∑ c ∈ D, condChannelDensity hN Es N0 α (interleavedWord perm c) y := by
        rw [mem_polarizedBitErrorSet_iff, polarizedLikelihood_def, polarizedLikelihood_def] at hy
        have hle' := le_of_mul_le_mul_left hy (by positivity : (0 : ℝ) < _)
        rw [hsum_eq y] at hle'
        let w0 : { w : Fin (2 ^ n) → ZMod 2 //
            (∀ r : Fin (2 ^ n), r.1 < j.1 → w r = (0 : Fin (2 ^ n) → ZMod 2) r) ∧ w j = 0 } :=
          ⟨0, fun _ _ ↦ rfl, rfl⟩
        have hle0 := Finset.single_le_sum (s := Finset.univ)
          (f := fun w : { w : Fin (2 ^ n) → ZMod 2 //
              (∀ r : Fin (2 ^ n), r.1 < j.1 → w r = (0 : Fin (2 ^ n) → ZMod 2) r) ∧ w j = 0 } ↦
            condChannelDensity hN Es N0 α (interleavedWord perm (w.1 ᵥ* polarMatrix n)) y)
          (fun _ _ ↦ (condChannelDensity_pos hN Es hN0 α _ y).le) (Finset.mem_univ w0)
        exact (by simpa [w0] using hle0 : condChannelDensity hN Es N0 α 0 y ≤ _).trans hle'
      have hsqrt_sub : ∀ (s : Finset (Fin (2 ^ n) → ZMod 2)) (f : (Fin (2 ^ n) → ZMod 2) → ℝ),
          (∀ c ∈ s, 0 ≤ f c) → Real.sqrt (∑ c ∈ s, f c) ≤ ∑ c ∈ s, Real.sqrt (f c) := by
        intro s f hf; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have ha0 := hf a (Finset.mem_insert_self a s)
          have hs0 := Finset.sum_nonneg fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
          have hadd : Real.sqrt (f a + ∑ c ∈ s, f c) ≤
              Real.sqrt (f a) + Real.sqrt (∑ c ∈ s, f c) := by
            rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
            refine Real.sqrt_le_sqrt ?_
            nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hs0,
              Real.sqrt_nonneg (f a), Real.sqrt_nonneg (∑ c ∈ s, f c)]
          exact hadd.trans (add_le_add_right (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)) _)
      have hreal : condChannelDensity hN Es N0 α 0 y ≤
          ∑ c ∈ D, Real.sqrt (condChannelDensity hN Es N0 α 0 y *
            condChannelDensity hN Es N0 α (interleavedWord perm c) y) := by
        calc condChannelDensity hN Es N0 α 0 y
            = Real.sqrt (condChannelDensity hN Es N0 α 0 y *
                condChannelDensity hN Es N0 α 0 y) := (Real.sqrt_mul_self hpos0.le).symm
          _ ≤ Real.sqrt (condChannelDensity hN Es N0 α 0 y *
                ∑ c ∈ D, condChannelDensity hN Es N0 α (interleavedWord perm c) y) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle_sum hpos0.le)
          _ ≤ _ := by
              rw [Finset.mul_sum]
              exact hsqrt_sub D _ fun _ _ ↦
                mul_nonneg hpos0.le (condChannelDensity_pos hN Es hN0 α _ y).le
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [Set.indicator_of_notMem hy]; exact zero_le
  have hmeas := measurableSet_polarizedBitErrorSet hN perm Es N0 α j
  have hle_enn : condReceivedMeasure hN Es N0 α 0 (polarizedBitErrorSet hN perm Es N0 α j) ≤
      ENNReal.ofReal (∑ c ∈ D, ∏ l : Fin L,
        Real.exp (-(α l) ^ 2 * (blockWeightVec hN (interleavedWord perm c) l : ℝ) *
          (Es / N0))) := by
    rw [condReceivedMeasure_eq_withDensity hN Es hN0 α 0, withDensity_apply _ hmeas,
      ← lintegral_indicator hmeas]
    calc ∫⁻ y, (polarizedBitErrorSet hN perm Es N0 α j).indicator
            (fun y ↦ ENNReal.ofReal (condChannelDensity hN Es N0 α 0 y)) y
        ≤ ∫⁻ y, ∑ c ∈ D, ENNReal.ofReal (Real.sqrt (condChannelDensity hN Es N0 α 0 y *
            condChannelDensity hN Es N0 α (interleavedWord perm c) y)) := lintegral_mono hpoint
      _ = ∑ c ∈ D, ∫⁻ y, ENNReal.ofReal (Real.sqrt (condChannelDensity hN Es N0 α 0 y *
            condChannelDensity hN Es N0 α (interleavedWord perm c) y)) :=
          lintegral_finsetSum D fun c _ ↦ ENNReal.measurable_ofReal.comp
            (Real.continuous_sqrt.measurable.comp
              ((measurable_condChannelDensity_y hN Es N0 α 0).mul
                (measurable_condChannelDensity_y hN Es N0 α (interleavedWord perm c))))
      _ = ∑ c ∈ D, ENNReal.ofReal (∏ l : Fin L,
            Real.exp (-(α l) ^ 2 * (blockWeightVec hN (interleavedWord perm c) l : ℝ) *
              (Es / N0))) :=
          Finset.sum_congr rfl fun c _ ↦
            bhattacharyya_channel_integral hN hEs hN0 α (interleavedWord perm c)
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).symm
  rw [condPolarizedErrorProb_def, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hle_enn

/-- Rayleigh-averaged Bhattacharyya union bound for arbitrary coordinate permutation `perm`. -/
theorem interleavedPolarizedErrorProb_le_sum_prod_inv {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0)
    (j : Fin (2 ^ n)) :
    interleavedPolarizedErrorProb hN perm Es N0 j ≤
      ∑ c ∈ (Set.toFinite (polarCosetSubcode n j)).toFinset, ∏ l : Fin L,
        (1 / ((blockWeightVec hN (interleavedWord perm c) l : ℝ) * (Es / N0) + 1)) := by
  let D := (Set.toFinite (polarCosetSubcode n j)).toFinset
  have hint (c : Fin (2 ^ n) → ZMod 2) :
      Integrable (fun α : Fin L → ℝ ↦ ∏ l : Fin L,
        Real.exp (-(α l) ^ 2 * (blockWeightVec hN (interleavedWord perm c) l : ℝ) * (Es / N0)))
        (rayleighBlockMeasure L) := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun α ↦ ?_)
    · exact (Finset.measurable_prod _ fun l _ ↦ Real.measurable_exp.comp
        ((((measurable_pi_apply l).pow_const 2).neg.mul measurable_const).mul
          measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun l _ ↦
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ (α l) ^ 2 * (blockWeightVec hN (interleavedWord perm c) l : ℝ) :=
            mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
          have h2 : 0 ≤ Es / N0 := div_nonneg hEs hN0.le
          nlinarith)
  rw [interleavedPolarizedErrorProb_def]
  calc ∫ α, condPolarizedErrorProb hN perm Es N0 α j ∂rayleighBlockMeasure L
      ≤ ∫ α, (∑ c ∈ D, ∏ l : Fin L,
          Real.exp (-(α l) ^ 2 * (blockWeightVec hN (interleavedWord perm c) l : ℝ) * (Es / N0)))
          ∂rayleighBlockMeasure L :=
        integral_mono (integrable_condPolarizedErrorProb hN perm Es N0 j)
          (integrable_finsetSum D fun c _ ↦ hint c)
          (fun α ↦ condPolarizedErrorProb_le_sum_exp hN perm hEs hN0 α j)
    _ = ∑ c ∈ D, ∫ α, (∏ l : Fin L,
          Real.exp (-(α l) ^ 2 * (blockWeightVec hN (interleavedWord perm c) l : ℝ) * (Es / N0)))
          ∂rayleighBlockMeasure L := integral_finsetSum D fun c _ ↦ hint c
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        let coeff : Fin L → ℝ := fun l ↦
          (blockWeightVec hN (interleavedWord perm c) l : ℝ) * (Es / N0)
        have hrew : (fun α : Fin L → ℝ ↦ ∏ l : Fin L,
            Real.exp (-(α l) ^ 2 * (blockWeightVec hN (interleavedWord perm c) l : ℝ) *
              (Es / N0))) = fun α ↦ ∏ l : Fin L, Real.exp (-coeff l * (α l) ^ 2) := by
          funext α; exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; simp only [coeff]; ring
        rw [hrew, integral_prod_exp_rayleighBlockMeasure coeff fun l ↦
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg hEs hN0.le)]
        exact Finset.prod_congr rfl fun _ _ ↦ by simp only [coeff, add_comm]

/-- **Corollary 1** (Eq. (14)):
under block mapping on the $L$-block Rayleigh fading channel, the error probability
$P(W_N^{(i)})$ of the `j`-th polarized channel is bounded by the split-polar-spectrum sum
$\sum_{d = d_{\min}^{(i)}}^{N} \sum_{\sum_l d_l = d} A_N^{(i)}(\mathbf{d})
\prod_{l=1}^L (d_l E_s / N_0 + 1)^{-1}$. -/
theorem polarizedChannelErrorProb_le_splitPolarSpectrum {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0) (j : Fin (2 ^ n)) :
    polarizedChannelErrorProb hN Es N0 j ≤
      ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
            (fun w ↦ ∑ l : Fin L, w l = d),
          (splitPolarSpectrum n L M hN j w : ℝ) *
            ∏ l : Fin L, (1 / ((w l : ℝ) * (Es / N0) + 1)) := by
  rw [polarizedChannelErrorProb_def]
  refine (interleavedPolarizedErrorProb_le_sum_prod_inv hN (Equiv.refl _) hEs hN0 j).trans
    (le_of_eq ?_)
  simp only [interleavedWord_refl]
  let D := (Set.toFinite (polarCosetSubcode n j)).toFinset
  let f : (Fin L → ℕ) → ℝ := fun w ↦ ∏ l : Fin L, (1 / ((w l : ℝ) * (Es / N0) + 1))
  let W : Finset (Fin L → ℕ) :=
    (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
      (fun w ↦ polarSubcodeMinWeight n j ≤ ∑ l : Fin L, w l ∧ ∑ l : Fin L, w l ≤ 2 ^ n)
  have hmaps : ∀ c ∈ D, blockWeightVec hN c ∈ W := fun c hc ↦ by
    rw [Set.Finite.mem_toFinset] at hc
    simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun l ↦ blockWeightVec_le hN c l, ?_, ?_⟩
    · rw [sum_blockWeightVec]; exact polarSubcodeMinWeight_le_of_mem hc
    · rw [sum_blockWeightVec]; simpa using hammingNorm_le_card_fintype (x := c)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∑ w ∈ W, ∑ c ∈ D.filter (fun c ↦ blockWeightVec hN c = w),
      f (blockWeightVec hN c) = ∑ w ∈ W, (splitPolarSpectrum n L M hN j w : ℝ) * f w :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
        Finset.sum_const, nsmul_eq_mul, splitPolarSpectrum_def,
        multiBlockWeightDistribution_eq_card_filter]
  rw [hfib, ← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin L → ℕ ↦ ∑ l : Fin L, w l)
    (t := Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n))
    (fun w hw ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hw).2)]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext w; simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
  exact ⟨fun ⟨⟨hw1, _⟩, hw2⟩ ↦ ⟨hw1, hw2⟩, fun ⟨hw1, hw2⟩ ↦ ⟨⟨hw1, hw2 ▸ hd.1, hw2 ▸ hd.2⟩, hw2⟩⟩

/-- **Eq. (4)** (line 148) for `polarizedChannelErrorProb` at `L = 1`:
$P(W_N^{(i)}) \le \sum_{d=1}^N A_N^{(i)}(d) (1 + d E_s / N_0)^{-1}$. -/
theorem polarizedChannelErrorProb_oneBlock_le_sum {n : ℕ} {Es N0 : ℝ} (hEs : 0 ≤ Es)
    (hN0 : 0 < N0) (j : Fin (2 ^ n)) :
    polarizedChannelErrorProb (one_mul (2 ^ n)) Es N0 j ≤
      ∑ d ∈ Finset.Icc 1 (2 ^ n),
        (polarSpectrum n j d : ℝ) * (1 / (1 + (d : ℝ) * (Es / N0))) := by
  have hcor := polarizedChannelErrorProb_le_splitPolarSpectrum (one_mul (2 ^ n)) hEs hN0 j
  have hsub : Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n) ⊆ Finset.Icc 1 (2 ^ n) := by
    intro d hd; rw [Finset.mem_Icc] at hd ⊢
    exact ⟨Nat.succ_le_of_lt (lt_of_lt_of_le (polarSubcodeMinWeight_pos n j) hd.1), hd.2⟩
  calc polarizedChannelErrorProb (one_mul (2 ^ n)) Es N0 j
      ≤ ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
          ∑ w ∈ (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range (2 ^ n + 1)).filter
              (fun w ↦ ∑ l : Fin 1, w l = d),
            (splitPolarSpectrum n 1 (2 ^ n) (one_mul (2 ^ n)) j w : ℝ) *
              ∏ l : Fin 1, (1 / ((w l : ℝ) * (Es / N0) + 1)) := hcor
    _ = ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
          (polarSpectrum n j d : ℝ) * (1 / (1 + (d : ℝ) * (Es / N0))) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd
        have huniq : (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range (2 ^ n + 1)).filter
            (fun w ↦ ∑ l : Fin 1, w l = d) = {fun _ ↦ d} := by
          ext w
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, hsum⟩; ext l; fin_cases l; exact hsum
          · rintro rfl; exact ⟨fun _ ↦ Nat.lt_succ_of_le hd.2, rfl⟩
        rw [huniq, Finset.sum_singleton, Fin.prod_univ_one, add_comm ((d : ℝ) * (Es / N0)) 1]
        congr 1
        rw [← sum_splitPolarSpectrum_eq_polarSpectrum n 1 (2 ^ n) (one_mul (2 ^ n)) j d, huniq,
          Finset.sum_singleton]
    _ = ∑ d ∈ Finset.Icc 1 (2 ^ n),
          (polarSpectrum n j d : ℝ) * (1 / (1 + (d : ℝ) * (Es / N0))) := by
        refine Finset.sum_subset hsub fun d hd hnot ↦ ?_
        rw [Finset.mem_Icc] at hd hnot
        have hlt : d < polarSubcodeMinWeight n j := by omega
        rw [polarSpectrum_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]

/-- Max-log (union of pairwise ML comparisons over `polarCosetSubcode n j`) error probability on a
single-block (`L = 1`) Rayleigh fading channel, matching Eq. (4). -/
noncomputable def maxLogPolarizedErrorProb {n : ℕ} (Es N0 : ℝ) (j : Fin (2 ^ n)) : ℝ :=
  ∫ α, (condReceivedMeasure (one_mul (2 ^ n)) Es N0 α 0).real
      (⋃ c ∈ (Set.toFinite (polarCosetSubcode n j)).toFinset,
        pairwiseErrorSet (one_mul (2 ^ n)) Es α 0 c)
    ∂rayleighBlockMeasure 1

/-- Definitional formula for `maxLogPolarizedErrorProb`. -/
theorem maxLogPolarizedErrorProb_def {n : ℕ} (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    maxLogPolarizedErrorProb Es N0 j =
      ∫ α, (condReceivedMeasure (one_mul (2 ^ n)) Es N0 α 0).real
          (⋃ c ∈ (Set.toFinite (polarCosetSubcode n j)).toFinset,
            pairwiseErrorSet (one_mul (2 ^ n)) Es α 0 c)
        ∂rayleighBlockMeasure 1 := by rfl

/-- **Eq. (4)** (line 148): union bound on the max-log polarized channel
error probability in terms of `polarSpectrum n j d` and per-weight Rayleigh PEP
`(1 + d * Es / N0)⁻¹`. -/
theorem maxLogPolarizedErrorProb_le_sum {n : ℕ} {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0)
    (j : Fin (2 ^ n)) :
    maxLogPolarizedErrorProb Es N0 j ≤
      ∑ d ∈ Finset.Icc 1 (2 ^ n),
        (polarSpectrum n j d : ℝ) * (1 / (1 + (d : ℝ) * (Es / N0))) := by
  let D := (Set.toFinite (polarCosetSubcode n j)).toFinset
  have hint_lhs : Integrable (fun α : Fin 1 → ℝ ↦
      (condReceivedMeasure (one_mul (2 ^ n)) Es N0 α 0).real
        (⋃ c ∈ D, pairwiseErrorSet (one_mul (2 ^ n)) Es α 0 c)) (rayleighBlockMeasure 1) := by
    let S : Set ((Fin 1 → ℝ) × (Fin 1 × Fin (2 ^ n) → ℝ)) :=
      ⋃ c ∈ D, { p | (1 / 2 : ℝ) * ∑ q : Fin 1 × Fin (2 ^ n),
            (p.1 q.1 * (bpskSymbol Es (c (blockCoordEquiv (one_mul (2 ^ n)) q)) -
              bpskSymbol Es 0)) ^ 2 <
          ∑ q : Fin 1 × Fin (2 ^ n),
            (p.1 q.1 * (bpskSymbol Es (c (blockCoordEquiv (one_mul (2 ^ n)) q)) -
              bpskSymbol Es 0)) * p.2 q }
    have hS : MeasurableSet S := Finset.measurableSet_biUnion D fun c _ ↦ measurableSet_lt
      (measurable_const.mul (Finset.measurable_sum _ fun q _ ↦
        (((measurable_pi_apply q.1).comp measurable_fst).mul measurable_const).pow_const 2))
      (Finset.measurable_sum _ fun q _ ↦ ((((measurable_pi_apply q.1).comp measurable_fst).mul
        measurable_const).mul ((measurable_pi_apply q).comp measurable_snd)))
    have hm : Measurable fun α : Fin 1 → ℝ ↦
        (condReceivedMeasure (one_mul (2 ^ n)) Es N0 α 0).real
          (⋃ c ∈ D, pairwiseErrorSet (one_mul (2 ^ n)) Es α 0 c) := by
      have hEq : (fun α : Fin 1 → ℝ ↦
          (condReceivedMeasure (one_mul (2 ^ n)) Es N0 α 0).real
            (⋃ c ∈ D, pairwiseErrorSet (one_mul (2 ^ n)) Es α 0 c)) =
          fun α ↦ (awgnNoiseMeasure 1 (2 ^ n) N0 (Prod.mk α ⁻¹' S)).toReal := by
        funext α
        rw [condReceivedMeasure_def, Measure.real,
          Measure.map_apply (measurable_shift_noise (one_mul (2 ^ n)) Es α 0)
            (Finset.measurableSet_biUnion D fun c _ ↦
              measurableSet_pairwiseErrorSet (one_mul (2 ^ n)) Es α 0 c)]
        congr 2; rw [Set.preimage_iUnion₂]
        ext nv; simp only [S, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
        refine exists_congr fun c ↦ exists_congr fun _ ↦ ?_
        have hpre := Set.ext_iff.mp (pairwiseErrorSet_preimage_eq (one_mul (2 ^ n)) Es α 0 c) nv
        simpa using hpre
      rw [hEq]
      exact ENNReal.measurable_toReal.comp
        (measurable_measure_prodMk_left (ν := awgnNoiseMeasure 1 (2 ^ n) N0) hS)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [maxLogPolarizedErrorProb_def]
  calc ∫ α, (condReceivedMeasure (one_mul (2 ^ n)) Es N0 α 0).real
          (⋃ c ∈ D, pairwiseErrorSet (one_mul (2 ^ n)) Es α 0 c) ∂rayleighBlockMeasure 1
      ≤ ∫ α, (∑ c ∈ D, condPEP (one_mul (2 ^ n)) Es N0 α 0 c) ∂rayleighBlockMeasure 1 :=
        integral_mono hint_lhs
          (integrable_finsetSum D fun c _ ↦ integrable_condPEP (one_mul (2 ^ n)) Es N0 0 c)
          (fun α ↦ by
            simp_rw [condPEP_def]
            exact measureReal_biUnion_finset_le D _)
    _ = ∑ c ∈ D, avgPEP (one_mul (2 ^ n)) Es N0 0 c := by
        rw [integral_finsetSum D fun c _ ↦ integrable_condPEP (one_mul (2 ^ n)) Es N0 0 c]
        simp_rw [avgPEP_def]
    _ ≤ ∑ c ∈ D, (1 / (1 + (hammingNorm c : ℝ) * (Es / N0))) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have h1 := avgPEP_zero_le_prod_inv (one_mul (2 ^ n)) hEs hN0 c
        rw [Fin.prod_univ_one] at h1
        have hw : blockWeightVec (one_mul (2 ^ n)) c 0 = hammingNorm c := by
          have := sum_blockWeightVec (one_mul (2 ^ n)) c
          simpa [Fin.sum_univ_one] using this
        rwa [hw] at h1
    _ = _ := by
        have hmaps : ∀ c ∈ D, hammingNorm c ∈ Finset.Icc 1 (2 ^ n) := fun c hc ↦ by
          rw [Set.Finite.mem_toFinset] at hc
          exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_lt_of_le
            (polarSubcodeMinWeight_pos n j) (polarSubcodeMinWeight_le_of_mem hc)),
            by simpa using hammingNorm_le_card_fintype (x := c)⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
          Finset.sum_const, nsmul_eq_mul, polarSpectrum_def,
          Set.weightDistribution_eq_card_filter (Set.toFinite _)]

end Papers.arxiv_2003_13320
