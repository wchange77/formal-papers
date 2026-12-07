module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Xiao, Ashish Khisti, "Maximal
   Information Leakage based Privacy Preserving Data Disclosure Mechanisms", arXiv:1904.01147
   (v1), https://arxiv.org/abs/1904.01147v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.Bayesian.NaiveBayes
public import Papers.arxiv_1904_01147.BinaryGaussianSetup

import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Data-Driven Bayes Reformulations, Expected $L^2$ Distortion, and $2k$-Bit Leakage Example

This module formalizes three components from Tianrui Xiao and Ashish Khisti,
*Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms*
(`arXiv:1904.01147v1`):

1. **The $2k$-bit binary information leakage example** (`Sections/Intro.tex:36-56`, $k \ge 2$):
   exact Sibson maximal information leakage $I_\infty(C; Z_1) = \log(2^{2k-1} + 1)$ and
   $I_\infty(C; Z_2) = (k + 1)\log 2$ with $I_\infty(C; Z_2) < I_\infty(C; Z_1)$, exact Shannon
   mutual information $I(C; Z_1) = (k + \tfrac{1}{2})\log 2$ and $I(C; Z_2) = (k + 1)\log 2$,
   and exact optimal MAP guessing accuracies $\tfrac{1}{2} + 2^{-2k}$ versus $2^{-(k-1)}$.
2. **Expected $L^2$ distortion of affine and noisy affine mechanisms**
   (`Sections/DataDrivenv1.1.tex:21-30`): exact formulas
   $\mathbb{E}[(Z - X)^2] = \tilde{p}\beta_0^2 + (1 - \tilde{p})\beta_1^2$ and
   $\mathbb{E}[(Z - X)^2] = \tilde{p}\beta_0^2 + (1 - \tilde{p})\beta_1^2 + \gamma^2$, together
   with a counterexample disproving the weight-swapped expressions in the source text.
3. **General finite-input Bayes-rule reformulations** (`Sections/DataDrivenv1.1.tex:106-135`):
   exact posterior reformulations of `InformationTheory.sibsonDensityIntegrand`,
   `InformationTheory.sibsonDensityPartition`, `InformationTheory.sibsonMutualInfo`, and
   `InformationTheory.channelMutualInfo` for finite-input dominated Markov channels on canonical
   `ProbabilityTheory.bayesMarginalDensity` and `ProbabilityTheory.bayesPosterior`, plus a joint
   non-vacuity witness on the binary Gaussian channel.

## Main declarations

* `Papers.arxiv_1904_01147.binaryLeakagePrior`, `Papers.arxiv_1904_01147.leakageMapZ₁`,
  `Papers.arxiv_1904_01147.leakageMapZ₂`: uniform $2k$-bit prior (via `PMF.uniformFintype`) and
  binary leakage maps.
* `Papers.arxiv_1904_01147.sibsonMutualInfo_top_leakageZ₁`,
  `Papers.arxiv_1904_01147.sibsonMutualInfo_top_leakageZ₂`,
  `Papers.arxiv_1904_01147.sibsonMutualInfo_top_leakageZ₂_lt_leakageZ₁`,
  `Papers.arxiv_1904_01147.channelMutualInfo_leakageZ₁`,
  `Papers.arxiv_1904_01147.channelMutualInfo_leakageZ₂`: exact $I_\infty$ and $I$ evaluations.
* `Papers.arxiv_1904_01147.deterministicGuessAccuracy`,
  `Papers.arxiv_1904_01147.iSup_deterministicGuessAccuracy_leakageZ₁`,
  `Papers.arxiv_1904_01147.iSup_deterministicGuessAccuracy_leakageZ₂`,
  `Papers.arxiv_1904_01147.iSup_deterministicGuessAccuracy_leakageZ₂_lt_leakageZ₁`,
  `Papers.arxiv_1904_01147.intro_map_accuracy_Z₁_strictly_gt_half`: exact MAP guessing accuracies.
* `Papers.arxiv_1904_01147.expectedSqDistortion_affineTransform`,
  `Papers.arxiv_1904_01147.expectedSqDistortion_noisyAffineTransform`,
  `Papers.arxiv_1904_01147.erratum_expectedSqDistortion_weight_swap_counterexample`: expected
  $L^2$ distortion theorems and weight-swap disproof.
* `Papers.arxiv_1904_01147.comp_eq_withDensity_bayesMarginalDensity`,
  `Papers.arxiv_1904_01147.sibsonDensityIntegrand_eq_bayes_ratio`,
  `Papers.arxiv_1904_01147.sibsonMutualInfo_ofReal_eq_bayes`,
  `Papers.arxiv_1904_01147.channelMutualInfo_eq_ofReal_integral_bayesPosterior`: finite-input
  Bayes-rule identities on `ProbabilityTheory.bayesMarginalDensity` and
  `ProbabilityTheory.bayesPosterior`.
* `Papers.arxiv_1904_01147.dataDriven_binaryGaussian_bayes_witness`: joint non-vacuity witness on
  the binary Gaussian channel.

## Source correspondence

* `Sections/Intro.tex:36-56`: `binaryLeakagePrior`, `leakageMapZ₁`, `leakageMapZ₁_even`,
  `leakageMapZ₂`, `leakageMapZ₂_val_eq_land`, `sibsonMutualInfo_top_leakageZ₁`,
  `sibsonMutualInfo_top_leakageZ₂`, `sibsonMutualInfo_top_leakageZ₂_lt_leakageZ₁`,
  `channelMutualInfo_leakageZ₁`, `channelMutualInfo_leakageZ₂`, `deterministicGuessAccuracy`,
  `iSup_deterministicGuessAccuracy_leakageZ₁`, `iSup_deterministicGuessAccuracy_leakageZ₂`.
* `Sections/DataDrivenv1.1.tex:21-30`: `expectedSqDistortion_affineTransform`,
  `expectedSqDistortion_noisyAffineTransform`,
  `erratum_expectedSqDistortion_weight_swap_counterexample`.
* `Sections/DataDrivenv1.1.tex:106-135`: `comp_eq_withDensity_bayesMarginalDensity`,
  `sibsonDensityIntegrand_eq_bayes_ratio`,
  `sibsonDensityIntegrand_eq_bayes_rpow_sub`, `sibsonMutualInfo_ofReal_eq_bayes`,
  `sibsonMutualInfo_ofReal_eq_bayes_rpow_sub`, `sum_density_log_ratio_eq_bayesPosterior`,
  `channelMutualInfo_eq_lintegral_bayesPosterior`,
  `channelMutualInfo_eq_ofReal_integral_bayesPosterior`.

## Formalization Notes

* `Sections/Intro.tex:50` reports the MAP adversary guessing accuracy for $Z_1$ as $1/2$; the
  exact MAP accuracy is $1/2 + 2^{-2k} > 1/2$ because observing $Z_1 = 1$ allows the MAP rule to
  guess one odd value correctly (`intro_map_accuracy_Z₁_strictly_gt_half`). At $k = 2$, the exact
  accuracy $9/16$ strictly exceeds $2^{-(k-1)} = 1/2$ for $Z_2$, whereas $1/2$ does not.
* `Sections/DataDrivenv1.1.tex:14, 18, 24, 29, 166, 169` write
  $(1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2$ (and $+\gamma^2$) for the expected squared
  distortion under $P(C = 0) = \tilde{p}$ and $P(C = 1) = 1 - \tilde{p}$; the true expectation is
  $\tilde{p}\beta_0^2 + (1 - \tilde{p})\beta_1^2$ (and $+\gamma^2$), disproved at
  $\tilde{p} = 1/4, \beta_0 = 1, \beta_1 = 0$ by
  `erratum_expectedSqDistortion_weight_swap_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1904_01147

/-! ### $2k$-Bit Binary Leakage Example -/

section BinaryLeakageExample

/-- Uniform prior measure over $2^{2k}$ values on `Fin (2 ^ (2 * k))`, defined via
`PMF.uniformFintype`. -/
noncomputable def binaryLeakagePrior (k : ℕ) : Measure (Fin (2 ^ (2 * k))) :=
  (PMF.uniformFintype (Fin (2 ^ (2 * k)))).toMeasure

/-- Definitional unfolding of `binaryLeakagePrior`. -/
theorem binaryLeakagePrior_def (k : ℕ) :
    binaryLeakagePrior k = (PMF.uniformFintype (Fin (2 ^ (2 * k)))).toMeasure := (rfl)

/-- Explicit `IsProbabilityMeasure` instance for `binaryLeakagePrior`. -/
instance instIsProbabilityMeasureBinaryLeakagePrior (k : ℕ) :
    IsProbabilityMeasure (binaryLeakagePrior k) := by
  unfold binaryLeakagePrior; infer_instance

/-- Singleton mass under `binaryLeakagePrior`. -/
@[simp]
theorem binaryLeakagePrior_singleton (k : ℕ) (c : Fin (2 ^ (2 * k))) :
    binaryLeakagePrior k {c} = ((2 ^ (2 * k) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [binaryLeakagePrior_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
    PMF.uniformFintype_apply, Fintype.card_fin]

/-- Non-vanishing of singleton masses under `binaryLeakagePrior`. -/
theorem binaryLeakagePrior_singleton_ne_zero (k : ℕ) (c : Fin (2 ^ (2 * k))) :
    binaryLeakagePrior k {c} ≠ 0 := by
  rw [binaryLeakagePrior_singleton, ENNReal.inv_ne_zero]
  exact ENNReal.natCast_ne_top _

/-- Real-valued measure of a finite subset under `binaryLeakagePrior`. -/
theorem binaryLeakagePrior_real_finset (k : ℕ) (s : Finset (Fin (2 ^ (2 * k)))) :
    (binaryLeakagePrior k).real (s : Set (Fin (2 ^ (2 * k)))) =
      (s.card : ℝ) / ((2 ^ (2 * k) : ℕ) : ℝ) := by
  rw [Measure.real_def, ← sum_measure_singleton]
  simp only [binaryLeakagePrior_singleton, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

/-- First $2k$-bit leakage map $Z_1(c) = c$ for even $c$ and $1$ for odd $c$. -/
def leakageMapZ₁ (k : ℕ) (c : Fin (2 ^ (2 * k))) : Fin (2 ^ (2 * k)) :=
  if c.val % 2 = 0 then c else ⟨1 % 2 ^ (2 * k), Nat.mod_lt 1 (pow_pos two_pos _)⟩

/-- Definitional unfolding of `leakageMapZ₁`. -/
theorem leakageMapZ₁_def (k : ℕ) (c : Fin (2 ^ (2 * k))) :
    leakageMapZ₁ k c =
      if c.val % 2 = 0 then c else ⟨1 % 2 ^ (2 * k), Nat.mod_lt 1 (pow_pos two_pos _)⟩ := (rfl)

/-- Evaluation of `leakageMapZ₁` on even inputs. -/
theorem leakageMapZ₁_even {k : ℕ} {c : Fin (2 ^ (2 * k))} (hc : c.val % 2 = 0) :
    leakageMapZ₁ k c = c := by simp [leakageMapZ₁_def, hc]

/-- Evaluation of `leakageMapZ₁` on odd inputs when $1 \le k$. -/
theorem leakageMapZ₁_odd {k : ℕ} (hk : 1 ≤ k) {c : Fin (2 ^ (2 * k))} (hc : c.val % 2 ≠ 0) :
    leakageMapZ₁ k c = ⟨1, one_lt_pow₀ one_lt_two (by omega)⟩ := by
  have hlt : 1 < 2 ^ (2 * k) := one_lt_pow₀ one_lt_two (by omega)
  simp [leakageMapZ₁_def, hc, Nat.mod_eq_of_lt hlt]

/-- Second $2k$-bit leakage map $Z_2(c) = c \bmod 2^{k+1}$ keeping the last $k + 1$ bits. -/
def leakageMapZ₂ (k : ℕ) (c : Fin (2 ^ (2 * k))) : Fin (2 ^ (k + 1)) :=
  ⟨c.val % 2 ^ (k + 1), Nat.mod_lt c.val (pow_pos two_pos _)⟩

/-- Definitional unfolding of `leakageMapZ₂`. -/
theorem leakageMapZ₂_def (k : ℕ) (c : Fin (2 ^ (2 * k))) :
    leakageMapZ₂ k c = ⟨c.val % 2 ^ (k + 1), Nat.mod_lt c.val (pow_pos two_pos _)⟩ := (rfl)

/-- Underlying natural number value of `leakageMapZ₂`. -/
@[simp]
theorem leakageMapZ₂_val (k : ℕ) (c : Fin (2 ^ (2 * k))) :
    (leakageMapZ₂ k c).val = c.val % 2 ^ (k + 1) := (rfl)

/-- Equivalence of `leakageMapZ₂` with bitwise AND against the $(k+1)$-bit mask
$2^{k+1} - 1$. -/
theorem leakageMapZ₂_val_eq_land (k : ℕ) (c : Fin (2 ^ (2 * k))) :
    (leakageMapZ₂ k c).val = c.val &&& (2 ^ (k + 1) - 1) := by
  rw [leakageMapZ₂_val, Nat.and_two_pow_sub_one_eq_mod]

private lemma two_pow_eq_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']

private lemma two_pow_two_mul_split {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) = 2 ^ (k - 1) * 2 ^ (k + 1) := by
  rw [← pow_add]; congr 1; omega

private lemma card_even_fin_two_pow {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun c : Fin (2 ^ m) ↦ c.val % 2 = 0).card = 2 ^ (m - 1) := by
  have hm_eq := two_pow_eq_two_mul hm
  symm
  rw [← Fintype.card_fin (2 ^ (m - 1)), ← Finset.card_univ]
  refine Finset.card_bij
      (fun (i : Fin (2 ^ (m - 1))) _ ↦ (⟨2 * i.val, by omega⟩ : Fin (2 ^ m))) ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro i₁ _ i₂ _ h; ext; have hv := congrArg Fin.val h; dsimp at hv; omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨⟨c.val / 2, by have := c.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp; omega

private lemma card_odd_fin_two_pow {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun c : Fin (2 ^ m) ↦ c.val % 2 ≠ 0).card = 2 ^ (m - 1) := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ m)))) (p := fun c ↦ c.val % 2 = 0)
  rw [Finset.card_univ, Fintype.card_fin, card_even_fin_two_pow hm] at hpart
  conv_rhs at hpart => rw [two_pow_eq_two_mul hm, two_mul]
  exact Nat.add_left_cancel hpart

private lemma mem_range_leakageMapZ₁_iff {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 ^ (2 * k))) :
    (∃ c, leakageMapZ₁ k c = z) ↔ z.val % 2 = 0 ∨ z.val = 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    by_cases hc : c.val % 2 = 0
    · left; rw [leakageMapZ₁_even hc]; exact hc
    · right; rw [leakageMapZ₁_odd hk hc]
  · rintro (hz | hz)
    · exact ⟨z, leakageMapZ₁_even hz⟩
    · refine ⟨z, ?_⟩; rw [leakageMapZ₁_odd hk (by omega)]; ext; exact hz.symm

private lemma card_image_leakageMapZ₁ {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.image (leakageMapZ₁ k)).card = 2 ^ (2 * k - 1) + 1 := by
  have himg : Finset.univ.image (leakageMapZ₁ k) =
      (Finset.univ.filter fun z : Fin (2 ^ (2 * k)) ↦ z.val % 2 = 0) ∪
        {⟨1, one_lt_pow₀ one_lt_two (by omega)⟩} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Finset.mem_singleton]
    simpa [Fin.ext_iff] using mem_range_leakageMapZ₁_iff hk z
  have hdisj : Disjoint (Finset.univ.filter fun z : Fin (2 ^ (2 * k)) ↦ z.val % 2 = 0)
      {⟨1, one_lt_pow₀ one_lt_two (by omega)⟩} := by
    rw [Finset.disjoint_singleton_right]; simp
  rw [himg, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    card_even_fin_two_pow (by omega)]

private lemma card_fiber_leakageMapZ₁_even {k : ℕ} (hk : 1 ≤ k)
    {z : Fin (2 ^ (2 * k))} (hz : z.val % 2 = 0) :
    (Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ leakageMapZ₁ k c = z).card = 1 := by
  have hflt : (Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ leakageMapZ₁ k c = z) = {z} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      by_cases hce : c.val % 2 = 0
      · rwa [leakageMapZ₁_even hce] at hc
      · rw [leakageMapZ₁_odd hk hce] at hc
        exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
    · rintro rfl; exact leakageMapZ₁_even hz
  rw [hflt, Finset.card_singleton]

private lemma card_fiber_leakageMapZ₁_odd {k : ℕ} (hk : 1 ≤ k)
    {c : Fin (2 ^ (2 * k))} (hc : c.val % 2 ≠ 0) :
    (Finset.univ.filter fun x : Fin (2 ^ (2 * k)) ↦
      leakageMapZ₁ k x = leakageMapZ₁ k c).card = 2 ^ (2 * k - 1) := by
  have hflt : (Finset.univ.filter fun x : Fin (2 ^ (2 * k)) ↦
        leakageMapZ₁ k x = leakageMapZ₁ k c) =
      Finset.univ.filter fun x : Fin (2 ^ (2 * k)) ↦ x.val % 2 ≠ 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [leakageMapZ₁_odd hk hc]
    constructor
    · intro hx
      by_cases hxe : x.val % 2 = 0
      · rw [leakageMapZ₁_even hxe] at hx; have hv := congrArg Fin.val hx; dsimp at hv; omega
      · exact hxe
    · exact leakageMapZ₁_odd hk
  rw [hflt, card_odd_fin_two_pow (by omega)]

private lemma card_fiber_leakageMapZ₂ {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 ^ (k + 1))) :
    (Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ leakageMapZ₂ k c = z).card =
      2 ^ (k - 1) := by
  have hpow := two_pow_two_mul_split hk
  symm
  rw [← Fintype.card_fin (2 ^ (k - 1)), ← Finset.card_univ]
  refine Finset.card_bij
      (fun (q : Fin (2 ^ (k - 1))) _ ↦
        (⟨q.val * 2 ^ (k + 1) + z.val, by
          have hq : q.val + 1 ≤ 2 ^ (k - 1) := q.isLt
          have hz : z.val < 2 ^ (k + 1) := z.isLt
          calc q.val * 2 ^ (k + 1) + z.val
              < q.val * 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_lt_add_left hz _
            _ = (q.val + 1) * 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ (k - 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hq
            _ = 2 ^ (2 * k) := hpow.symm⟩ : Fin (2 ^ (2 * k)))) ?_ ?_ ?_
  · intro q _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext; simp [leakageMapZ₂, Nat.mod_eq_of_lt z.isLt]
  · intro q₁ _ q₂ _ h
    ext; have hv := congrArg Fin.val h; dsimp at hv
    exact Nat.eq_of_mul_eq_mul_right (pow_pos two_pos _) (Nat.add_right_cancel hv)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hz : c.val % 2 ^ (k + 1) = z.val := by
      simpa [leakageMapZ₂_val] using congrArg Fin.val hc
    have hq : c.val / 2 ^ (k + 1) < 2 ^ (k - 1) := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos two_pos _)]; simpa [hpow] using c.isLt
    refine ⟨⟨c.val / 2 ^ (k + 1), hq⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp; rw [← hz, mul_comm, Nat.div_add_mod]

private lemma leakageMapZ₂_surjective {k : ℕ} (hk : 1 ≤ k) :
    Function.Surjective (leakageMapZ₂ k) := by
  intro z
  have hpos : 0 < (Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ leakageMapZ₂ k c = z).card := by
    rw [card_fiber_leakageMapZ₂ hk]; exact pow_pos two_pos _
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
  exact ⟨c, (Finset.mem_filter.1 hc).2⟩

private lemma sibsonMutualInfo_top_deterministic {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ x : X, μ {x} ≠ 0) (f : X → Y) (hf : Measurable f) :
    sibsonMutualInfo ⊤ μ (ProbabilityTheory.Kernel.deterministic f hf) =
      ENNReal.ofReal (Real.log ((Finset.univ.image f).card : ℝ)) := by
  cases nonempty_fintype Y
  rw [sibsonMutualInfo_top_eq_log_sum_sup]
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact absurd (by simp [Set.univ_eq_empty_iff.2 h] : μ Set.univ = 0) (by simp)
  have hterm : ∀ y : Y,
      (⨆ x : X, if μ {x} = 0 then (0 : ℝ) else
        (ProbabilityTheory.Kernel.deterministic f hf x {y}).toReal) =
      if y ∈ Finset.univ.image f then 1 else 0 := fun y ↦ by
    have hbdd : BddAbove (Set.range fun x : X ↦
        if μ {x} = 0 then (0 : ℝ) else
          (ProbabilityTheory.Kernel.deterministic f hf x {y}).toReal) :=
      Set.Finite.bddAbove (Set.finite_range _)
    by_cases hy : y ∈ Finset.univ.image f
    · simp only [hy, ↓reduceIte]
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.1 hy
      refine le_antisymm (ciSup_le fun x ↦ ?_) (le_ciSup_of_le hbdd x₀ ?_)
      · simp only [hμ x, ↓reduceIte, ProbabilityTheory.Kernel.deterministic_apply,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        by_cases hfx : f x = f x₀ <;> simp [hfx]
      · simp [hμ x₀, ProbabilityTheory.Kernel.deterministic_apply,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
    · simp only [hy, ↓reduceIte]
      refine le_antisymm (ciSup_le fun x ↦ ?_) (le_ciSup_of_le hbdd hne.some ?_)
      · have hneq : f x ≠ y := fun hfx ↦ hy (Finset.mem_image.2 ⟨x, Finset.mem_univ x, hfx⟩)
        simp [hμ x, ProbabilityTheory.Kernel.deterministic_apply,
          Measure.dirac_apply' _ (measurableSet_singleton _), hneq]
      · have hneq : f hne.some ≠ y :=
          fun hfx ↦ hy (Finset.mem_image.2 ⟨hne.some, Finset.mem_univ _, hfx⟩)
        simp [hμ hne.some, ProbabilityTheory.Kernel.deterministic_apply,
          Measure.dirac_apply' _ (measurableSet_singleton _), hneq]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Exact maximal information leakage ($I_\infty$) of the first $2k$-bit mapping $Z_1$:
$I_\infty(C; Z_1) = \log(2^{2k - 1} + 1)$. -/
theorem sibsonMutualInfo_top_leakageZ₁ {k : ℕ} (hk : 1 ≤ k) :
    sibsonMutualInfo ⊤ (binaryLeakagePrior k)
        (ProbabilityTheory.Kernel.deterministic (leakageMapZ₁ k) (measurable_of_finite _)) =
      ENNReal.ofReal (Real.log ((2 : ℝ) ^ (2 * k - 1) + 1)) := by
  rw [sibsonMutualInfo_top_deterministic (binaryLeakagePrior k)
      (binaryLeakagePrior_singleton_ne_zero k) (leakageMapZ₁ k) (measurable_of_finite _),
    card_image_leakageMapZ₁ hk]
  push_cast; rfl

/-- Exact maximal information leakage ($I_\infty$) of the second $2k$-bit mapping $Z_2$:
$I_\infty(C; Z_2) = (k + 1)\log 2$. -/
theorem sibsonMutualInfo_top_leakageZ₂ {k : ℕ} (hk : 1 ≤ k) :
    sibsonMutualInfo ⊤ (binaryLeakagePrior k)
        (ProbabilityTheory.Kernel.deterministic (leakageMapZ₂ k) (measurable_of_finite _)) =
      ENNReal.ofReal (((k : ℝ) + 1) * Real.log 2) := by
  rw [sibsonMutualInfo_top_deterministic (binaryLeakagePrior k)
      (binaryLeakagePrior_singleton_ne_zero k) (leakageMapZ₂ k) (measurable_of_finite _)]
  have hcard : (Finset.univ.image (leakageMapZ₂ k)).card = 2 ^ (k + 1) := by
    rw [Finset.image_univ_of_surjective (leakageMapZ₂_surjective hk), Finset.card_univ,
      Fintype.card_fin]
  rw [hcard]; push_cast; rw [Real.log_pow]; push_cast; rfl

/-- Strict separation of maximal information leakages for $k \ge 2$:
$I_\infty(C; Z_2) < I_\infty(C; Z_1)$. -/
theorem sibsonMutualInfo_top_leakageZ₂_lt_leakageZ₁ {k : ℕ} (hk : 2 ≤ k) :
    sibsonMutualInfo ⊤ (binaryLeakagePrior k)
        (ProbabilityTheory.Kernel.deterministic (leakageMapZ₂ k) (measurable_of_finite _)) <
      sibsonMutualInfo ⊤ (binaryLeakagePrior k)
        (ProbabilityTheory.Kernel.deterministic (leakageMapZ₁ k) (measurable_of_finite _)) := by
  rw [sibsonMutualInfo_top_leakageZ₂ (by omega), sibsonMutualInfo_top_leakageZ₁ (by omega)]
  have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : k + 1 ≤ 2 * k - 1)
  have hlt_arg : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ (2 * k - 1) + 1 := by linarith
  have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : 1 ≤ k + 1)
  have hlog_lt : Real.log ((2 : ℝ) ^ (k + 1)) < Real.log ((2 : ℝ) ^ (2 * k - 1) + 1) :=
    Real.log_lt_log (by positivity) hlt_arg
  have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (2 * k - 1) + 1) :=
    (Real.log_pos (by linarith)).trans hlog_lt
  rw [show ((k : ℝ) + 1) * Real.log 2 = Real.log ((2 : ℝ) ^ (k + 1)) by
    rw [Real.log_pow]; push_cast; ring]
  exact (ENNReal.ofReal_lt_ofReal_iff hlog_pos).2 hlog_lt

private lemma klDiv_dirac_of_singleton_ne_zero {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {y : Y} (hy0 : ν {y} ≠ 0) :
    klDiv (Measure.dirac y) ν = ENNReal.ofReal (-Real.log (ν.real {y})) := by
  classical
  cases nonempty_fintype Y
  let f : Y → ℝ≥0∞ := fun z ↦ if z = y then (ν {y})⁻¹ else 0
  have hwd : Measure.dirac y = ν.withDensity f := by
    ext s hs
    rw [withDensity_apply f hs, ← lintegral_indicator hs, lintegral_fintype,
      Measure.dirac_apply' _ hs]
    by_cases hys : y ∈ s
    · rw [Finset.sum_eq_single y]
      · simp [f, hys, ENNReal.inv_mul_cancel hy0 (measure_ne_top ν {y})]
      · intro w _ hw; simp [f, hw]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · rw [Set.indicator_of_notMem hys, Finset.sum_eq_zero]
      intro w _; by_cases hwy : w = y <;> simp [f, hwy, hys]
  have hac : Measure.dirac y ≪ ν := hwd ▸ withDensity_absolutelyContinuous ν f
  have hrn_ae : (Measure.dirac y).rnDeriv ν =ᵐ[ν] f :=
    hwd ▸ Measure.rnDeriv_withDensity ν (measurable_of_finite f)
  have hrn_y : (Measure.dirac y).rnDeriv ν y = (ν {y})⁻¹ := by
    have hnot : ¬ (Measure.dirac y).rnDeriv ν y ≠ f y := fun hne ↦
      hy0 (measure_mono_null (Set.singleton_subset_iff.2 hne) (ae_iff.1 hrn_ae))
    push Not at hnot; simpa [f] using hnot
  rw [klDiv_of_ac_of_integrable hac (integrable_dirac eNorm_lt_top), integral_dirac]
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  dsimp [llr]
  rw [hrn_y, ENNReal.toReal_inv, Real.log_inv]

private lemma channelMutualInfo_deterministic {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : ∀ x : X, μ {x} ≠ 0)
    (f : X → Y) (hf : Measurable f) :
    channelMutualInfo μ (ProbabilityTheory.Kernel.deterministic f hf) =
      ∑ x : X, μ {x} * ENNReal.ofReal (-Real.log ((μ.map f).real {f x})) := by
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm, Measure.deterministic_comp_eq_map hf,
    ProbabilityTheory.Kernel.deterministic_apply]
  have hmap_ne : (μ.map f) {f x} ≠ 0 := by
    rw [Measure.map_apply hf (measurableSet_singleton (f x))]
    exact fun h0 ↦ hμ x (nonpos_iff_eq_zero.1
      ((measure_mono (Set.singleton_subset_iff.2 rfl)).trans_eq h0))
  rw [klDiv_dirac_of_singleton_ne_zero (μ.map f) hmap_ne]

private lemma map_binaryLeakagePrior_singleton_real (k : ℕ) {Y : Type*}
    [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : Fin (2 ^ (2 * k)) → Y) (hf : Measurable f) (y : Y) :
    ((binaryLeakagePrior k).map f).real {y} =
      ((Finset.univ.filter fun x : Fin (2 ^ (2 * k)) ↦ f x = y).card : ℝ) /
        ((2 ^ (2 * k) : ℕ) : ℝ) := by
  rw [Measure.real_def, Measure.map_apply hf (measurableSet_singleton y)]
  have hpre : f ⁻¹' {y} =
      ((Finset.univ.filter fun x : Fin (2 ^ (2 * k)) ↦ f x = y) : Set (Fin (2 ^ (2 * k)))) := by
    ext x; simp
  rw [hpre, ← Measure.real_def, binaryLeakagePrior_real_finset]

private lemma ennreal_half_pow_mul {k : ℕ} (hk : 1 ≤ k) :
    ((2 ^ (2 * k - 1) : ℕ) : ℝ≥0∞) * (2 ^ (2 * k) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  have hpow : (2 : ℝ≥0∞) ^ (2 * k) = 2 * (2 : ℝ≥0∞) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  rw [Nat.cast_pow, Nat.cast_ofNat, hpow,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl ENNReal.ofNat_ne_top),
    mul_left_comm, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    mul_one, one_div, ENNReal.ofReal_inv_of_pos two_pos]
  simp

/-- Exact Shannon mutual information (in nats) of the first $2k$-bit mapping $Z_1$:
$I(C; Z_1) = (k + \tfrac{1}{2})\log 2$. -/
theorem channelMutualInfo_leakageZ₁ {k : ℕ} (hk : 1 ≤ k) :
    channelMutualInfo (binaryLeakagePrior k)
        (ProbabilityTheory.Kernel.deterministic (leakageMapZ₁ k) (measurable_of_finite _)) =
      ENNReal.ofReal (((k : ℝ) + 1 / 2) * Real.log 2) := by
  rw [channelMutualInfo_deterministic (binaryLeakagePrior k)
      (binaryLeakagePrior_singleton_ne_zero k) (leakageMapZ₁ k) (measurable_of_finite _),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 ^ (2 * k))))
      (fun c ↦ c.val % 2 = 0)]
  have heven : ∑ x ∈ Finset.univ.filter (fun c : Fin (2 ^ (2 * k)) ↦ c.val % 2 = 0),
      binaryLeakagePrior k {x} * ENNReal.ofReal (-Real.log
        (((binaryLeakagePrior k).map (leakageMapZ₁ k)).real {leakageMapZ₁ k x})) =
      ENNReal.ofReal ((k : ℝ) * Real.log 2) := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun c : Fin (2 ^ (2 * k)) ↦ c.val % 2 = 0),
        binaryLeakagePrior k {x} * ENNReal.ofReal (-Real.log
          (((binaryLeakagePrior k).map (leakageMapZ₁ k)).real {leakageMapZ₁ k x})) =
        (2 ^ (2 * k) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * (k : ℝ) * Real.log 2) := fun x hx ↦ by
      have hxe : x.val % 2 = 0 := (Finset.mem_filter.1 hx).2
      rw [binaryLeakagePrior_singleton, leakageMapZ₁_even hxe,
        map_binaryLeakagePrior_singleton_real k (leakageMapZ₁ k) (measurable_of_finite _),
        card_fiber_leakageMapZ₁_even hk hxe, Nat.cast_one, one_div, Real.log_inv, neg_neg]
      push_cast; rw [Real.log_pow]; push_cast; ring_nf
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_even_fin_two_pow (by omega),
      nsmul_eq_mul, ← mul_assoc, ennreal_half_pow_mul hk, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hodd : ∑ x ∈ Finset.univ.filter (fun c : Fin (2 ^ (2 * k)) ↦ ¬ c.val % 2 = 0),
      binaryLeakagePrior k {x} * ENNReal.ofReal (-Real.log
        (((binaryLeakagePrior k).map (leakageMapZ₁ k)).real {leakageMapZ₁ k x})) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 2) := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun c : Fin (2 ^ (2 * k)) ↦ ¬ c.val % 2 = 0),
        binaryLeakagePrior k {x} * ENNReal.ofReal (-Real.log
          (((binaryLeakagePrior k).map (leakageMapZ₁ k)).real {leakageMapZ₁ k x})) =
        (2 ^ (2 * k) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.log 2) := fun x hx ↦ by
      have hxo : x.val % 2 ≠ 0 := (Finset.mem_filter.1 hx).2
      rw [binaryLeakagePrior_singleton,
        map_binaryLeakagePrior_singleton_real k (leakageMapZ₁ k) (measurable_of_finite _),
        card_fiber_leakageMapZ₁_odd hk hxo]
      have hratio : ((2 ^ (2 * k - 1) : ℕ) : ℝ) / ((2 ^ (2 * k) : ℕ) : ℝ) = 1 / 2 := by
        rw [two_pow_eq_two_mul (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat]
        have hpos : ((2 ^ (2 * k - 1) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (pow_ne_zero _ two_ne_zero)
        field_simp
      rw [hratio, one_div, Real.log_inv, neg_neg]; push_cast; rfl
    have hcard_odd :
        (Finset.univ.filter (fun c : Fin (2 ^ (2 * k)) ↦ ¬ c.val % 2 = 0)).card =
          2 ^ (2 * k - 1) := by
      simpa only [ne_eq] using card_odd_fin_two_pow (m := 2 * k) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_odd, nsmul_eq_mul, ← mul_assoc,
      ennreal_half_pow_mul hk, ← ENNReal.ofReal_mul (by norm_num)]
  rw [heven, hodd, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Exact Shannon mutual information (in nats) of the second $2k$-bit mapping $Z_2$:
$I(C; Z_2) = (k + 1)\log 2$. -/
theorem channelMutualInfo_leakageZ₂ {k : ℕ} (hk : 1 ≤ k) :
    channelMutualInfo (binaryLeakagePrior k)
        (ProbabilityTheory.Kernel.deterministic (leakageMapZ₂ k) (measurable_of_finite _)) =
      ENNReal.ofReal (((k : ℝ) + 1) * Real.log 2) := by
  rw [channelMutualInfo_deterministic (binaryLeakagePrior k)
      (binaryLeakagePrior_singleton_ne_zero k) (leakageMapZ₂ k) (measurable_of_finite _)]
  have hterm : ∀ x : Fin (2 ^ (2 * k)),
      binaryLeakagePrior k {x} * ENNReal.ofReal (-Real.log
        (((binaryLeakagePrior k).map (leakageMapZ₂ k)).real {leakageMapZ₂ k x})) =
      (2 ^ (2 * k) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (((k : ℝ) + 1) * Real.log 2) := fun x ↦ by
    rw [binaryLeakagePrior_singleton,
      map_binaryLeakagePrior_singleton_real k (leakageMapZ₂ k) (measurable_of_finite _),
      card_fiber_leakageMapZ₂ hk]
    have hratio : ((2 ^ (k - 1) : ℕ) : ℝ) / ((2 ^ (2 * k) : ℕ) : ℝ) =
        ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
      rw [two_pow_two_mul_split hk, Nat.cast_mul]
      have hpos : ((2 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ two_ne_zero)
      field_simp
    rw [hratio, Real.log_inv, neg_neg]; push_cast; rw [Real.log_pow]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun x _ ↦ hterm x), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hinv : ((2 ^ (2 * k) : ℕ) : ℝ≥0∞) * (2 ^ (2 * k) : ℝ≥0∞)⁻¹ = 1 := by
    push_cast
    exact ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  rw [hinv, one_mul]

/-- Correct-guess probability $\Pr(g(f(C)) = C)$ of a deterministic classifier $g : Y \to X$
observing $Y = f(C)$ under prior $\mu$. -/
noncomputable def deterministicGuessAccuracy {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → Y) (g : Y → X) : ℝ :=
  μ.real {c : X | g (f c) = c}

/-- Definitional unfolding of `deterministicGuessAccuracy`. -/
theorem deterministicGuessAccuracy_def {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → Y) (g : Y → X) :
    deterministicGuessAccuracy μ f g = μ.real {c : X | g (f c) = c} :=
  (rfl)

/-- Every classifier observing $Z_1(C)$ has accuracy at most $1/2 + 2^{-2k}$. -/
theorem deterministicGuessAccuracy_leakageZ₁_le {k : ℕ} (hk : 1 ≤ k)
    (g : Fin (2 ^ (2 * k)) → Fin (2 ^ (2 * k))) :
    deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₁ k) g ≤
      1 / 2 + 1 / (2 : ℝ) ^ (2 * k) := by
  classical
  rw [deterministicGuessAccuracy_def]
  let hit : Finset (Fin (2 ^ (2 * k))) :=
    Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ g (leakageMapZ₁ k c) = c
  have hset : {c : Fin (2 ^ (2 * k)) | g (leakageMapZ₁ k c) = c} = (hit : Set _) := by
    ext c; simp [hit]
  let z₁ : Fin (2 ^ (2 * k)) := ⟨1, one_lt_pow₀ one_lt_two (by omega)⟩
  have hsub : hit ⊆ (Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ c.val % 2 = 0) ∪
      {g z₁} := by
    intro c hc
    have hgc : g (leakageMapZ₁ k c) = c := (Finset.mem_filter.1 hc).2
    by_cases hce : c.val % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ c, hce⟩)
    · refine Finset.mem_union_right _ (Finset.mem_singleton.2 ?_)
      rw [← hgc, leakageMapZ₁_odd hk hce]
  have hcard : hit.card ≤ 2 ^ (2 * k - 1) + 1 := by
    calc hit.card
        ≤ ((Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ c.val % 2 = 0) ∪ {g z₁}).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ c.val % 2 = 0).card + 1 :=
          Finset.card_union_le _ _
      _ = 2 ^ (2 * k - 1) + 1 := by rw [card_even_fin_two_pow (by omega)]
  have hpow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast two_pow_eq_two_mul (by omega : 1 ≤ 2 * k)
  rw [hset, binaryLeakagePrior_real_finset]
  calc (hit.card : ℝ) / ((2 ^ (2 * k) : ℕ) : ℝ)
      ≤ ((2 : ℝ) ^ (2 * k - 1) + 1) / (2 : ℝ) ^ (2 * k) := by
        have hcr : (hit.card : ℝ) ≤ (2 : ℝ) ^ (2 * k - 1) + 1 := by exact_mod_cast hcard
        push_cast; gcongr
    _ = 1 / 2 + 1 / (2 : ℝ) ^ (2 * k) := by
        rw [add_div, hpow]
        have hpos : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
        congr 1; field_simp

/-- The identity classifier `id` achieves exact guessing accuracy $1/2 + 2^{-2k}$ on $Z_1$. -/
theorem deterministicGuessAccuracy_leakageZ₁_id {k : ℕ} (hk : 1 ≤ k) :
    deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₁ k) id =
      1 / 2 + 1 / (2 : ℝ) ^ (2 * k) := by
  classical
  rw [deterministicGuessAccuracy_def]
  let hit : Finset (Fin (2 ^ (2 * k))) :=
    Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ leakageMapZ₁ k c = c
  have hset : {c : Fin (2 ^ (2 * k)) | id (leakageMapZ₁ k c) = c} = (hit : Set _) := by
    ext c; simp [hit]
  let z₁ : Fin (2 ^ (2 * k)) := ⟨1, one_lt_pow₀ one_lt_two (by omega)⟩
  have hhit_eq : hit =
      (Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ c.val % 2 = 0) ∪ {z₁} := by
    ext c
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro h
      by_cases hce : c.val % 2 = 0
      · exact Or.inl hce
      · right; rw [leakageMapZ₁_odd hk hce] at h; exact h.symm
    · rintro (hce | rfl)
      · exact leakageMapZ₁_even hce
      · exact leakageMapZ₁_odd hk (by simp [z₁])
  have hdisj : Disjoint (Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ c.val % 2 = 0) {z₁} := by
    rw [Finset.disjoint_singleton_right]; simp [z₁]
  have hcard : hit.card = 2 ^ (2 * k - 1) + 1 := by
    rw [hhit_eq, Finset.card_union_of_disjoint hdisj, card_even_fin_two_pow (by omega),
      Finset.card_singleton]
  have hpow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast two_pow_eq_two_mul (by omega : 1 ≤ 2 * k)
  rw [hset, binaryLeakagePrior_real_finset, hcard]
  push_cast
  rw [add_div, hpow]
  have hpos : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
  congr 1; field_simp

/-- Exact optimal MAP guessing accuracy for $Z_1$: $\tfrac{1}{2} + 2^{-2k}$. -/
theorem iSup_deterministicGuessAccuracy_leakageZ₁ {k : ℕ} (hk : 1 ≤ k) :
    (⨆ g : Fin (2 ^ (2 * k)) → Fin (2 ^ (2 * k)),
        deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₁ k) g) =
      1 / 2 + 1 / (2 : ℝ) ^ (2 * k) := by
  refine le_antisymm (ciSup_le (deterministicGuessAccuracy_leakageZ₁_le hk)) ?_
  have hbdd : BddAbove (Set.range fun g ↦
      deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₁ k) g) :=
    ⟨1 / 2 + 1 / (2 : ℝ) ^ (2 * k), by
      rintro _ ⟨g, rfl⟩; exact deterministicGuessAccuracy_leakageZ₁_le hk g⟩
  exact (deterministicGuessAccuracy_leakageZ₁_id hk).ge.trans (le_ciSup hbdd id)

/-- Every classifier observing $Z_2(C)$ has accuracy at most $2^{-(k-1)}$. -/
theorem deterministicGuessAccuracy_leakageZ₂_le {k : ℕ} (hk : 1 ≤ k)
    (g : Fin (2 ^ (k + 1)) → Fin (2 ^ (2 * k))) :
    deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₂ k) g ≤
      1 / (2 : ℝ) ^ (k - 1) := by
  classical
  rw [deterministicGuessAccuracy_def]
  let hit : Finset (Fin (2 ^ (2 * k))) :=
    Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ g (leakageMapZ₂ k c) = c
  have hset : {c : Fin (2 ^ (2 * k)) | g (leakageMapZ₂ k c) = c} = (hit : Set _) := by
    ext c; simp [hit]
  have hsub : hit ⊆ Finset.univ.image g := fun c hc ↦
    Finset.mem_image.2 ⟨leakageMapZ₂ k c, Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩
  have hcard : hit.card ≤ 2 ^ (k + 1) :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Fintype.card_fin _).le)
  have hpow : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast two_pow_two_mul_split hk
  rw [hset, binaryLeakagePrior_real_finset]
  calc (hit.card : ℝ) / ((2 ^ (2 * k) : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * k) := by
        have hcr : (hit.card : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hcard
        push_cast; gcongr
    _ = 1 / (2 : ℝ) ^ (k - 1) := by
        rw [hpow]; have h1 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        field_simp

/-- Canonical optimal MAP classifier for $Z_2$, embedding each $(k + 1)$-bit suffix into
`Fin (2 ^ (2 * k))`. -/
def mapClassifierZ₂ (k : ℕ) (hk : 1 ≤ k) (z : Fin (2 ^ (k + 1))) : Fin (2 ^ (2 * k)) :=
  ⟨z.val, lt_of_lt_of_le z.isLt (Nat.pow_le_pow_right two_pos (by omega))⟩

/-- `mapClassifierZ₂` achieves exact optimal accuracy $2^{-(k-1)}$ on $Z_2$. -/
theorem deterministicGuessAccuracy_leakageZ₂_eq {k : ℕ} (hk : 1 ≤ k) :
    deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₂ k)
        (mapClassifierZ₂ k hk) =
      1 / (2 : ℝ) ^ (k - 1) := by
  classical
  rw [deterministicGuessAccuracy_def]
  let hit : Finset (Fin (2 ^ (2 * k))) :=
    Finset.univ.filter fun c : Fin (2 ^ (2 * k)) ↦ mapClassifierZ₂ k hk (leakageMapZ₂ k c) = c
  have hset : {c : Fin (2 ^ (2 * k)) | mapClassifierZ₂ k hk (leakageMapZ₂ k c) = c} =
      (hit : Set _) := by
    ext c; simp [hit]
  have hhit_eq : hit = Finset.univ.image (mapClassifierZ₂ k hk) := by
    ext c
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun h ↦ ⟨leakageMapZ₂ k c, h⟩, ?_⟩
    rintro ⟨z, rfl⟩
    ext; dsimp [mapClassifierZ₂, leakageMapZ₂]; exact Nat.mod_eq_of_lt z.isLt
  have hinj : Function.Injective (mapClassifierZ₂ k hk) := fun z₁ z₂ h ↦
    Fin.ext (by simpa [mapClassifierZ₂] using congrArg Fin.val h)
  have hcard : hit.card = 2 ^ (k + 1) := by
    rw [hhit_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hpow : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast two_pow_two_mul_split hk
  rw [hset, binaryLeakagePrior_real_finset, hcard]
  push_cast; rw [hpow]
  have h1 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  field_simp

/-- Exact optimal MAP guessing accuracy for $Z_2$: $2^{-(k-1)}$. -/
theorem iSup_deterministicGuessAccuracy_leakageZ₂ {k : ℕ} (hk : 1 ≤ k) :
    (⨆ g : Fin (2 ^ (k + 1)) → Fin (2 ^ (2 * k)),
        deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₂ k) g) =
      1 / (2 : ℝ) ^ (k - 1) := by
  refine le_antisymm (ciSup_le (deterministicGuessAccuracy_leakageZ₂_le hk)) ?_
  have hbdd : BddAbove (Set.range fun g ↦
      deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₂ k) g) :=
    ⟨1 / (2 : ℝ) ^ (k - 1), by
      rintro _ ⟨g, rfl⟩; exact deterministicGuessAccuracy_leakageZ₂_le hk g⟩
  exact (deterministicGuessAccuracy_leakageZ₂_eq hk).ge.trans
    (le_ciSup hbdd (mapClassifierZ₂ k hk))

/-- For all $k \ge 2$, the optimal MAP guessing accuracy for $Z_2$ is strictly smaller than that
for $Z_1$. -/
theorem iSup_deterministicGuessAccuracy_leakageZ₂_lt_leakageZ₁ {k : ℕ} (hk : 2 ≤ k) :
    (⨆ g : Fin (2 ^ (k + 1)) → Fin (2 ^ (2 * k)),
        deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₂ k) g) <
      ⨆ g : Fin (2 ^ (2 * k)) → Fin (2 ^ (2 * k)),
        deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₁ k) g := by
  rw [iSup_deterministicGuessAccuracy_leakageZ₂ (by omega),
    iSup_deterministicGuessAccuracy_leakageZ₁ (by omega)]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : 1 ≤ k - 1)
  have hle_half : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 := by
    rw [one_div, one_div]; exact inv_anti₀ two_pos hpow
  have hpos : 0 < 1 / (2 : ℝ) ^ (2 * k) := by positivity
  linarith

/-- For all $k \ge 1$, the optimal MAP guessing accuracy for $Z_1$ strictly exceeds $1/2$ by the
$+2^{-2k}$ contribution from guessing one odd value upon observing $Z_1 = 1$. -/
theorem intro_map_accuracy_Z₁_strictly_gt_half {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) <
      ⨆ g : Fin (2 ^ (2 * k)) → Fin (2 ^ (2 * k)),
        deterministicGuessAccuracy (binaryLeakagePrior k) (leakageMapZ₁ k) g := by
  rw [iSup_deterministicGuessAccuracy_leakageZ₁ hk]
  have hpos : 0 < 1 / (2 : ℝ) ^ (2 * k) := by positivity
  linarith

end BinaryLeakageExample

/-! ### Expected $L^2$ Distortion of Affine Mechanisms -/

section ExpectedL2Distortion

private lemma affineTransform_sub (β₀ β₁ : ℝ) (c : Fin 2) (x : ℝ) :
    affineTransform β₀ β₁ c x - x = if c = 0 then β₀ else -β₁ := by
  fin_cases c <;> simp

private lemma integral_sq_standard_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hvar := ProbabilityTheory.variance_eq_sub hmem
  rw [ProbabilityTheory.variance_fun_id_gaussianReal,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  simpa using hvar.symm

/-- Exact expected squared $L^2$ distortion of the deterministic affine transformation
$Z = X + (1 - C)\beta_0 - C\beta_1$ under `binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel`:
$\mathbb{E}[(Z - X)^2] = p\beta_0^2 + (1 - p)\beta_1^2$. -/
theorem expectedSqDistortion_affineTransform (p μ₀ μ₁ σ β₀ β₁ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω : Fin 2 × ℝ, (affineTransform β₀ β₁ ω.1 ω.2 - ω.2) ^ 2
        ∂(binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀ μ₁ σ) =
      p * β₀ ^ 2 + (1 - p) * β₁ ^ 2 := by
  let g : Fin 2 → ℝ := fun c ↦ if c = 0 then β₀ ^ 2 else β₁ ^ 2
  have hfun : (fun ω : Fin 2 × ℝ ↦ (affineTransform β₀ β₁ ω.1 ω.2 - ω.2) ^ 2) =
      fun ω ↦ g ω.1 := by
    ext ⟨c, x⟩; rw [affineTransform_sub]; fin_cases c <;> simp [g]
  rw [hfun, ← integral_map measurable_fst.aemeasurable
    (measurable_of_finite g).aestronglyMeasurable]
  have hfst : (binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀ μ₁ σ).map Prod.fst =
      binaryClassMeasure p hp0 hp1 := by
    rw [← Measure.fst, Measure.fst_compProd]
  rw [hfst, integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
  simp only [smul_eq_mul, Measure.real_def, binaryClassMeasure_singleton,
    ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one, g]
  rw [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]
  simp

/-- Exact expected squared $L^2$ distortion of the noisy affine transformation
$Z = X + (1 - C)\beta_0 - C\beta_1 + \gamma N$ ($N \sim \mathcal{N}(0, 1)$ independent of
$(C, X)$): $\mathbb{E}[(Z - X)^2] = p\beta_0^2 + (1 - p)\beta_1^2 + \gamma^2$. -/
theorem expectedSqDistortion_noisyAffineTransform (p μ₀ μ₁ σ β₀ β₁ γ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ t : (Fin 2 × ℝ) × ℝ,
        ((affineTransform β₀ β₁ t.1.1 t.1.2 + γ * t.2) - t.1.2) ^ 2
        ∂((binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀ μ₁ σ).prod
          (ProbabilityTheory.gaussianReal 0 1)) =
      p * β₀ ^ 2 + (1 - p) * β₁ ^ 2 + γ ^ 2 := by
  let ρ : Measure (Fin 2 × ℝ) :=
    binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀ μ₁ σ
  let ν : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let s₀ : Fin 2 → ℝ := fun c ↦ if c = 0 then β₀ else -β₁
  let h : Fin 2 × ℝ → ℝ := fun ω ↦ s₀ ω.1
  have hmeas : Measurable h := (measurable_of_finite s₀).comp measurable_fst
  have hbdd : ∀ ω : Fin 2 × ℝ, ‖h ω‖ ≤ max |β₀| |β₁| := fun ⟨c, _⟩ ↦ by
    fin_cases c <;> simp [h, s₀]
  have hint_h : Integrable h ρ :=
    Integrable.of_bound hmeas.aestronglyMeasurable (max |β₀| |β₁|)
      (Filter.Eventually.of_forall hbdd)
  have hint_hsq : Integrable (fun ω ↦ h ω ^ 2) ρ :=
    Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (max (β₀ ^ 2) (β₁ ^ 2))
      (Filter.Eventually.of_forall fun ⟨c, _⟩ ↦ by
        fin_cases c <;> simp [h, s₀, Real.norm_eq_abs])
  let f₁ : (Fin 2 × ℝ) × ℝ → ℝ := fun t ↦ h t.1 ^ 2 * 1
  let f₂ : (Fin 2 × ℝ) × ℝ → ℝ := fun t ↦ (2 * γ * h t.1) * t.2
  let f₃ : (Fin 2 × ℝ) × ℝ → ℝ := fun t ↦ γ ^ 2 * t.2 ^ 2
  have h1_int : Integrable f₁ (ρ.prod ν) := hint_hsq.mul_prod (integrable_const (1 : ℝ))
  have h2_int : Integrable f₂ (ρ.prod ν) := (hint_h.const_mul (2 * γ)).mul_prod
    ((ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two)
  have h3_int : Integrable f₃ (ρ.prod ν) := (integrable_const (γ ^ 2)).mul_prod
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hexpand : ∀ t : (Fin 2 × ℝ) × ℝ,
      ((affineTransform β₀ β₁ t.1.1 t.1.2 + γ * t.2) - t.1.2) ^ 2 =
        (f₁ t + f₂ t) + f₃ t := fun t ↦ by
    have hsub : affineTransform β₀ β₁ t.1.1 t.1.2 - t.1.2 = h t.1 :=
      affineTransform_sub β₀ β₁ t.1.1 t.1.2
    dsimp only [f₁, f₂, f₃]
    calc ((affineTransform β₀ β₁ t.1.1 t.1.2 + γ * t.2) - t.1.2) ^ 2
        = ((affineTransform β₀ β₁ t.1.1 t.1.2 - t.1.2) + γ * t.2) ^ 2 := by ring
      _ = (h t.1 + γ * t.2) ^ 2 := by rw [hsub]
      _ = (h t.1 ^ 2 * 1 + (2 * γ * h t.1) * t.2) + γ ^ 2 * t.2 ^ 2 := by ring
  simp_rw [hexpand]
  have h12_int : Integrable (fun t ↦ f₁ t + f₂ t) (ρ.prod ν) := h1_int.add h2_int
  rw [integral_add h12_int h3_int, integral_add h1_int h2_int]
  dsimp only [f₁, f₂, f₃]
  rw [integral_prod_mul (fun ω ↦ h ω ^ 2) (fun _ ↦ (1 : ℝ)),
    integral_prod_mul (fun ω ↦ 2 * γ * h ω) (fun n : ℝ ↦ n),
    integral_prod_mul (fun _ ↦ (γ ^ 2 : ℝ)) (fun n : ℝ ↦ n ^ 2)]
  have hI1 : ∫ ω : Fin 2 × ℝ, h ω ^ 2 ∂ρ = p * β₀ ^ 2 + (1 - p) * β₁ ^ 2 := by
    have hsq : (fun ω : Fin 2 × ℝ ↦ h ω ^ 2) =
        fun ω ↦ (affineTransform β₀ β₁ ω.1 ω.2 - ω.2) ^ 2 := by
      ext ω; rw [affineTransform_sub]
    rw [hsq]
    exact expectedSqDistortion_affineTransform p μ₀ μ₁ σ β₀ β₁ hp0 hp1
  rw [hI1]
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    mul_one, one_mul]
  rw [show (∫ n : ℝ, n ∂ν) = 0 from ProbabilityTheory.integral_id_gaussianReal, mul_zero,
    add_zero, integral_sq_standard_gaussianReal, mul_one]

/-- Disproof of the weight-swapped expected $L^2$ distortion expressions: at the admissible
binary Gaussian witness $\tilde{p} = 1/4, \mu_0 = -3, \mu_1 = 3, \sigma = 1, \beta_0 = 1,
\beta_1 = 0, \gamma = 0$, the true expectation is $1/4$ while
$(1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2 = 3/4$. -/
theorem erratum_expectedSqDistortion_weight_swap_counterexample :
    let p : ℝ := 1 / 4
    let hp0 : 0 ≤ p := (by norm_num)
    let hp1 : p ≤ 1 := (by norm_num)
    let μ₀ : ℝ := -3; let μ₁ : ℝ := 3; let σ : ℝ := 1
    let β₀ : ℝ := 1; let β₁ : ℝ := 0; let γ : ℝ := 0
    (0 < p ∧ p < 1 ∧ μ₀ ≤ μ₁ ∧ 0 < σ) ∧
      (∫ ω : Fin 2 × ℝ, (affineTransform β₀ β₁ ω.1 ω.2 - ω.2) ^ 2
          ∂(binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀ μ₁ σ) = 1 / 4) ∧
      ((1 - p) * β₀ ^ 2 + p * β₁ ^ 2 = 3 / 4) ∧
      (∫ ω : Fin 2 × ℝ, (affineTransform β₀ β₁ ω.1 ω.2 - ω.2) ^ 2
          ∂(binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀ μ₁ σ) ≠
        (1 - p) * β₀ ^ 2 + p * β₁ ^ 2) ∧
      (∫ t : (Fin 2 × ℝ) × ℝ, ((affineTransform β₀ β₁ t.1.1 t.1.2 + γ * t.2) - t.1.2) ^ 2
          ∂((binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀ μ₁ σ).prod
            (ProbabilityTheory.gaussianReal 0 1)) ≠
        (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 + γ ^ 2) := by
  intro p hp0 hp1 μ₀ μ₁ σ β₀ β₁ γ
  rw [expectedSqDistortion_affineTransform, expectedSqDistortion_noisyAffineTransform]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end ExpectedL2Distortion

/-! ### Finite-Input Bayes-Rule Reformulations -/

section BayesPositivity

variable {C Z : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- Strict positivity of `ProbabilityTheory.bayesMarginalDensity` for any probability prior and
strictly positive conditional densities. -/
theorem bayesMarginalDensity_pos (μ : Measure C) [IsProbabilityMeasure μ]
    {p : C → Z → ℝ} (hp : ∀ c z, 0 < p c z) (z : Z) :
    0 < bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z := by
  have hex : ∃ c₀ : C, μ {c₀} ≠ 0 := by
    by_contra! h0
    have huniv : μ Set.univ = 0 := by
      rw [← Finset.coe_univ, ← sum_measure_singleton]; exact Finset.sum_eq_zero fun c _ ↦ h0 c
    exact absurd huniv (by simp)
  obtain ⟨c₀, hc₀⟩ := hex
  have hterm0 : 0 < bayesDiscriminant (fun c ↦ (μ {c}).toReal) p c₀ z := by
    rw [bayesDiscriminant_apply]
    exact mul_pos (ENNReal.toReal_pos hc₀ (measure_ne_top μ {c₀})) (hp c₀ z)
  have hle : bayesDiscriminant (fun c ↦ (μ {c}).toReal) p c₀ z ≤
      bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z := by
    rw [bayesMarginalDensity_apply]
    exact Finset.single_le_sum (f := fun c ↦ bayesDiscriminant (fun c' ↦ (μ {c'}).toReal) p c z)
      (fun c _ ↦ by
        rw [bayesDiscriminant_apply]; exact mul_nonneg ENNReal.toReal_nonneg (hp c z).le)
      (Finset.mem_univ c₀)
  exact hterm0.trans_le hle

/-- Bayes-rule product identity: $P(C = c \mid Z = z)\, p_Z(z) = \mu(\{c\})\, p(c, z)$. -/
theorem bayesPosterior_mul_bayesMarginalDensity (μ : Measure C) [IsProbabilityMeasure μ]
    {p : C → Z → ℝ} (hp : ∀ c z, 0 < p c z) (c : C) (z : Z) :
    bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
        bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z = (μ {c}).toReal * p c z := by
  rw [bayesPosterior_apply, bayesDiscriminant_apply,
    div_mul_cancel₀ _ (bayesMarginalDensity_pos μ hp z).ne']

/-- Strict positivity of `ProbabilityTheory.bayesPosterior` when $\mu(\{c\}) \neq 0$ and all
conditional densities are positive. -/
theorem bayesPosterior_pos (μ : Measure C) [IsProbabilityMeasure μ]
    {p : C → Z → ℝ} (hp : ∀ c' z, 0 < p c' z) {c : C} (hc : μ {c} ≠ 0) (z : Z) :
    0 < bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z := by
  rw [bayesPosterior_apply, bayesDiscriminant_apply]
  exact div_pos (mul_pos (ENNReal.toReal_pos hc (measure_ne_top μ {c})) (hp c z))
    (bayesMarginalDensity_pos μ hp z)

/-- For any probability prior and strictly positive conditional densities,
`ProbabilityTheory.bayesPosterior` sums to $1$ over the finite input alphabet $C$. -/
theorem sum_bayesPosterior (μ : Measure C) [IsProbabilityMeasure μ]
    {p : C → Z → ℝ} (hp : ∀ c z, 0 < p c z) (z : Z) :
    ∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z = 1 :=
  ProbabilityTheory.sum_bayesPosterior_eq_one (bayesMarginalDensity_pos μ hp z).ne'

private lemma bayes_sibson_real_nonneg {α : ℝ} (μ : Measure C) [IsProbabilityMeasure μ]
    (hμ : ∀ c : C, μ {c} ≠ 0) {p : C → Z → ℝ} (hp : ∀ c z, 0 < p c z) (z : Z) :
    0 ≤ bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
      (∑ c : C, (μ {c}).toReal *
        (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α) ^ α⁻¹ :=
  mul_nonneg (bayesMarginalDensity_pos μ hp z).le
    (Real.rpow_nonneg (Finset.sum_nonneg fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg
        (div_nonneg (bayesPosterior_pos μ hp (hμ c) z).le ENNReal.toReal_nonneg) α)) α⁻¹)

private lemma bayes_ratio_pow_eq_rpow_sub {α : ℝ} (μ : Measure C) [IsProbabilityMeasure μ]
    (hμ : ∀ c : C, μ {c} ≠ 0) {p : C → Z → ℝ} (hp : ∀ c z, 0 < p c z) (c : C) (z : Z) :
    (μ {c}).toReal * (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α =
      bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z ^ α * (μ {c}).toReal ^ (1 - α) := by
  have hμc : 0 < (μ {c}).toReal := ENNReal.toReal_pos (hμ c) (measure_ne_top μ {c})
  have hq := bayesPosterior_pos μ hp (hμ c) z
  rw [Real.div_rpow hq.le hμc.le, div_eq_mul_inv, ← Real.rpow_neg hμc.le]
  have hadd : (μ {c}).toReal *
      (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z ^ α * (μ {c}).toReal ^ (-α)) =
      bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z ^ α *
        ((μ {c}).toReal ^ (1 : ℝ) * (μ {c}).toReal ^ (-α)) := by rw [Real.rpow_one]; ring
  rw [hadd, ← Real.rpow_add hμc, sub_eq_add_neg]

/-- Pointwise Bayes-rule identity for the mutual information integrand:
$\sum_c \mu(\{c\}) p(c, z) \log(p(c, z) / p_Z(z)) =
  p_Z(z) \sum_c P(C=c \mid Z=z) \log(P(C=c \mid Z=z) / \mu(\{c\}))$. -/
theorem sum_density_log_ratio_eq_bayesPosterior (μ : Measure C) [IsProbabilityMeasure μ]
    (hμ : ∀ c : C, μ {c} ≠ 0) {p : C → Z → ℝ} (hp : ∀ c z, 0 < p c z) (z : Z) :
    ∑ c : C, (μ {c}).toReal * p c z *
        Real.log (p c z / bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z) =
      bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
        ∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
          Real.log (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hm_ne := (bayesMarginalDensity_pos μ hp z).ne'
  have hμc_ne := (ENNReal.toReal_pos (hμ c) (measure_ne_top μ {c})).ne'
  have hratio : bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal =
      p c z / bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z := by
    rw [bayesPosterior_apply, bayesDiscriminant_apply]; field_simp
  have hprod : bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z *
      bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z = (μ {c}).toReal * p c z := by
    rw [mul_comm, bayesPosterior_mul_bayesMarginalDensity μ hp c z]
  rw [hratio, ← mul_assoc, hprod]

private lemma sum_klFun_density_eq_bayesPosterior (μ : Measure C) [IsProbabilityMeasure μ]
    (hμ : ∀ c : C, μ {c} ≠ 0) {p : C → Z → ℝ} (hp : ∀ c z, 0 < p c z) (z : Z) :
    ∑ c : C, (μ {c}).toReal *
        (bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z *
          klFun (p c z / bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z)) =
      bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
        ∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
          Real.log (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) := by
  have hm_ne : bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z ≠ 0 :=
    (bayesMarginalDensity_pos μ hp z).ne'
  have hterm : ∀ c : C,
      (μ {c}).toReal * (bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z *
          klFun (p c z / bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z)) =
        (μ {c}).toReal * p c z *
            Real.log (p c z / bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z) +
          (μ {c}).toReal * bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z -
          (μ {c}).toReal * p c z := fun c ↦ by rw [klFun_apply]; field_simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_μ : ∑ c : C, (μ {c}).toReal = 1 := by
    have hs : (∑ c : C, μ {c}) = 1 := by rw [sum_measure_singleton]; simp
    rw [← ENNReal.toReal_sum (fun c _ ↦ measure_ne_top μ {c}), hs, ENNReal.toReal_one]
  have hsum_p : ∑ c : C, (μ {c}).toReal * p c z =
      bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z := by
    simp_rw [bayesMarginalDensity_apply, bayesDiscriminant_apply]
  rw [hsum_μ, one_mul, hsum_p, add_sub_cancel_right]
  exact sum_density_log_ratio_eq_bayesPosterior μ hμ hp z

/-- Pointwise nonnegativity of the Bayes-posterior KL mutual-information integrand. -/
theorem bayesPosterior_kl_integrand_nonneg (μ : Measure C) [IsProbabilityMeasure μ]
    (hμ : ∀ c : C, μ {c} ≠ 0) {p : C → Z → ℝ} (hp : ∀ c z, 0 < p c z) (z : Z) :
    0 ≤ bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
      ∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
        Real.log (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) := by
  rw [← sum_klFun_density_eq_bayesPosterior μ hμ hp z]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (bayesMarginalDensity_pos μ hp z).le
      (klFun_nonneg (div_nonneg (hp c z).le (bayesMarginalDensity_pos μ hp z).le)))

/-- Bayes-rule Sibson integrand identity in likelihood-ratio expectation form:
$(\sum_c \mu(\{c\})\, p(c, z)^\alpha)^{1/\alpha} =
  p_Z(z) (\sum_c \mu(\{c\})\, (P(C=c \mid Z=z) / \mu(\{c\}))^\alpha)^{1/\alpha}$. -/
theorem sibsonDensityIntegrand_eq_bayes_ratio {α : ℝ} (hα : 0 < α) (μ : Measure C)
    [IsProbabilityMeasure μ] (hμ : ∀ c : C, μ {c} ≠ 0) {p : C → Z → ℝ}
    (hp : ∀ c z, 0 < p c z) (z : Z) :
    sibsonDensityIntegrand α μ (fun c z ↦ ENNReal.ofReal (p c z)) z =
      ENNReal.ofReal (bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
        (∑ c : C, (μ {c}).toReal *
          (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α) ^ α⁻¹) := by
  rw [sibsonDensityIntegrand_def]
  have hm_pos := bayesMarginalDensity_pos μ hp z
  have hterm : ∀ c : C,
      μ {c} * (ENNReal.ofReal (p c z)) ^ α = ENNReal.ofReal ((μ {c}).toReal * p c z ^ α) :=
    fun c ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (hp c z).le hα.le,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ {c})]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg
      (fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hp c z).le α)),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun c _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hp c z).le α)) (inv_nonneg.2 hα.le)]
  congr 1
  have halg : ∀ c : C, (μ {c}).toReal * p c z ^ α =
      bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z ^ α *
        ((μ {c}).toReal *
          (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α) := fun c ↦ by
    have hμc := ENNReal.toReal_pos (hμ c) (measure_ne_top μ {c})
    have hq := bayesPosterior_pos μ hp (hμ c) z
    have hp_eq : p c z = bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z *
        (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) := by
      rw [bayesPosterior_apply, bayesDiscriminant_apply]
      have hm_ne := hm_pos.ne'; have hμc_ne := hμc.ne'; field_simp
    rw [hp_eq, Real.mul_rpow hm_pos.le (div_nonneg hq.le hμc.le)]; ring
  simp_rw [halg, ← Finset.mul_sum]
  have hS_nn : 0 ≤ ∑ c : C, (μ {c}).toReal *
      (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg
      (div_nonneg (bayesPosterior_pos μ hp (hμ c) z).le ENNReal.toReal_nonneg) α)
  rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le α) hS_nn, Real.rpow_rpow_inv hm_pos.le hα.ne']

/-- Intermediate Bayes-rule Sibson integrand identity with $(1 - \alpha)$ prior exponent:
$(\sum_c \mu(\{c\})\, p(c, z)^\alpha)^{1/\alpha} =
  p_Z(z) (\sum_c P(C=c \mid Z=z)^\alpha \mu(\{c\})^{1 - \alpha})^{1/\alpha}$. -/
theorem sibsonDensityIntegrand_eq_bayes_rpow_sub {α : ℝ} (hα : 0 < α) (μ : Measure C)
    [IsProbabilityMeasure μ] (hμ : ∀ c : C, μ {c} ≠ 0) {p : C → Z → ℝ}
    (hp : ∀ c z, 0 < p c z) (z : Z) :
    sibsonDensityIntegrand α μ (fun c z ↦ ENNReal.ofReal (p c z)) z =
      ENNReal.ofReal (bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
        (∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z ^ α *
          (μ {c}).toReal ^ (1 - α)) ^ α⁻¹) := by
  rw [sibsonDensityIntegrand_eq_bayes_ratio hα μ hμ hp z]
  congr 3
  exact Finset.sum_congr rfl fun c _ ↦ bayes_ratio_pow_eq_rpow_sub μ hμ hp c z

end BayesPositivity

section BayesMeasurability

variable {C Z : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSpace Z]

/-- Measurability of `ProbabilityTheory.bayesMarginalDensity` when each conditional density `p c`
is measurable. -/
theorem measurable_bayesMarginalDensity (μ : Measure C) {p : C → Z → ℝ}
    (hp : ∀ c, Measurable (p c)) :
    Measurable (bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p) := by
  have hfn : bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p =
      fun z ↦ ∑ c : C, (μ {c}).toReal * p c z := by
    ext z; simp only [bayesMarginalDensity_apply, bayesDiscriminant_apply]
  rw [hfn]; exact Finset.measurable_sum Finset.univ fun c _ ↦ (hp c).const_mul _

/-- Measurability of `ProbabilityTheory.bayesPosterior` for class `c` when all conditional
densities `p c'` are measurable. -/
theorem measurable_bayesPosterior (μ : Measure C) {p : C → Z → ℝ}
    (hp : ∀ c', Measurable (p c')) (c : C) :
    Measurable (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c) := by
  have hfn : bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c =
      fun z ↦ ((μ {c}).toReal * p c z) / bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z := by
    ext z; simp only [bayesPosterior_apply, bayesDiscriminant_apply]
  rw [hfn]; exact ((hp c).const_mul _).div (measurable_bayesMarginalDensity μ hp)

private lemma measurable_bayes_sibson_real {α : ℝ} (μ : Measure C) {p : C → Z → ℝ}
    (hp_meas : ∀ c, Measurable (p c)) :
    Measurable fun z : Z ↦ bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
      (∑ c : C, (μ {c}).toReal *
        (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α) ^ α⁻¹ := by
  refine (measurable_bayesMarginalDensity μ hp_meas).mul ?_
  refine (Finset.measurable_sum Finset.univ fun c _ ↦ ?_).pow_const α⁻¹
  exact (((measurable_bayesPosterior μ hp_meas c).div_const _).pow_const α).const_mul _

private lemma measurable_bayesPosterior_kl_integrand (μ : Measure C) {p : C → Z → ℝ}
    (hp_meas : ∀ c, Measurable (p c)) :
    Measurable fun z : Z ↦ bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
      ∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
        Real.log (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) := by
  refine (measurable_bayesMarginalDensity μ hp_meas).mul
    (Finset.measurable_sum Finset.univ fun c _ ↦ (measurable_bayesPosterior μ hp_meas c).mul
      (Real.measurable_log.comp ((measurable_bayesPosterior μ hp_meas c).div_const _)))

end BayesMeasurability

section BayesRuleReformulations

variable {C Z : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace Z]

/-- Marginal output law $\kappa \circ_m \mu$ has $\nu$-density
`ProbabilityTheory.bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p`. -/
theorem comp_eq_withDensity_bayesMarginalDensity (μ : Measure C) [IsProbabilityMeasure μ]
    (ν : Measure Z) (κ : ProbabilityTheory.Kernel C Z) {p : C → Z → ℝ}
    (hp_meas : ∀ c, Measurable (p c)) (hp_nonneg : ∀ c z, 0 ≤ p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) :
    κ ∘ₘ μ = ν.withDensity
      (fun z ↦ ENNReal.ofReal (bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z)) := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_fintype, withDensity_apply _ hs]
  have hpE : ∀ c : C, Measurable (fun z ↦ ENNReal.ofReal (p c z)) := fun c ↦
    ENNReal.measurable_ofReal.comp (hp_meas c)
  have hterm : ∀ c : C, κ c s * μ {c} = ∫⁻ z in s, μ {c} * ENNReal.ofReal (p c z) ∂ν := fun c ↦ by
    rw [mul_comm, hκ c, withDensity_apply _ hs, ← lintegral_const_mul _ (hpE c)]
  simp_rw [hterm, ← lintegral_finsetSum _ fun c _ ↦ (hpE c).const_mul _]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  have hreal : ∀ c : C, μ {c} * ENNReal.ofReal (p c z) =
      ENNReal.ofReal ((μ {c}).toReal * p c z) := fun c ↦ by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ {c})]
  simp_rw [hreal,
    ← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg (hp_nonneg c z)),
    bayesMarginalDensity_apply, bayesDiscriminant_apply]

/-- Bayes-rule reformulation of `sibsonDensityPartition` on `ℝ≥0∞`. -/
theorem sibsonDensityPartition_eq_bayes {α : ℝ} (hα : 0 < α) (μ : Measure C)
    [IsProbabilityMeasure μ] (hμ : ∀ c : C, μ {c} ≠ 0) (ν : Measure Z) {p : C → Z → ℝ}
    (hp : ∀ c z, 0 < p c z) :
    sibsonDensityPartition α μ (fun c z ↦ ENNReal.ofReal (p c z)) ν =
      ∫⁻ z, ENNReal.ofReal (bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
        (∑ c : C, (μ {c}).toReal *
          (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α) ^ α⁻¹) ∂ν := by
  rw [sibsonDensityPartition_def]
  exact lintegral_congr fun z ↦ sibsonDensityIntegrand_eq_bayes_ratio hα μ hμ hp z

/-- Integrability of the Bayes-posterior Sibson integrand under `ν`. -/
theorem integrable_sibsonDensityIntegrand_bayes {α : ℝ} (hα : 0 < α) (μ : Measure C)
    [IsProbabilityMeasure μ] (hμ : ∀ c : C, μ {c} ≠ 0) (ν : Measure Z)
    (κ : ProbabilityTheory.Kernel C Z) [ProbabilityTheory.IsMarkovKernel κ] {p : C → Z → ℝ}
    (hp_meas : ∀ c, Measurable (p c)) (hp_pos : ∀ c z, 0 < p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) :
    Integrable (fun z : Z ↦ bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
      (∑ c : C, (μ {c}).toReal *
        (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α) ^ α⁻¹) ν := by
  have hmeas := measurable_bayes_sibson_real (α := α) μ hp_meas
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (f := ae ν) (bayes_sibson_real_nonneg (α := α) μ hμ hp_pos)),
    ← sibsonDensityPartition_eq_bayes hα μ hμ ν hp_pos]
  exact sibsonDensityPartition_ne_top hα μ ν κ (fun c z ↦ ENNReal.ofReal (p c z))
    (fun c ↦ ENNReal.measurable_ofReal.comp (hp_meas c)) hκ

/-- Bayes-rule integral formula for `sibsonMutualInfo (ENNReal.ofReal α)` in likelihood-ratio
posterior expectation form:
$I_\alpha(C; Z) = \frac{\alpha}{\alpha - 1}\log \int_Z p_Z(z)
(\sum_c \mu(\{c\})(P(C=c \mid Z=z)/\mu(\{c\}))^\alpha)^{1/\alpha} \, d\nu(z)$. -/
theorem sibsonMutualInfo_ofReal_eq_bayes {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (μ : Measure C)
    [IsProbabilityMeasure μ] (hμ : ∀ c : C, μ {c} ≠ 0) (ν : Measure Z) [SigmaFinite ν]
    (κ : ProbabilityTheory.Kernel C Z) [ProbabilityTheory.IsMarkovKernel κ] {p : C → Z → ℝ}
    (hp_meas : ∀ c, Measurable (p c)) (hp_pos : ∀ c z, 0 < p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) :
    sibsonMutualInfo (ENNReal.ofReal α) μ κ =
      ENNReal.ofReal (α / (α - 1) * Real.log
        (∫ z, bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
          (∑ c : C, (μ {c}).toReal *
            (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ α) ^ α⁻¹ ∂ν)) := by
  rw [sibsonMutualInfo_ofReal_eq_of_withDensity μ ν κ (fun c z ↦ ENNReal.ofReal (p c z))
      (fun c ↦ ENNReal.measurable_ofReal.comp (hp_meas c)) hκ hα₀ hα₁]
  have hmeas := measurable_bayes_sibson_real (α := α) μ hp_meas
  rw [sibsonDensityPartition_eq_bayes hα₀ μ hμ ν hp_pos,
    ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (f := ae ν) (bayes_sibson_real_nonneg (α := α) μ hμ hp_pos))
      hmeas.aestronglyMeasurable]

/-- Bayes-rule integral formula for `sibsonMutualInfo (ENNReal.ofReal α)` with $(1 - \alpha)$
prior exponent. -/
theorem sibsonMutualInfo_ofReal_eq_bayes_rpow_sub {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (μ : Measure C) [IsProbabilityMeasure μ] (hμ : ∀ c : C, μ {c} ≠ 0) (ν : Measure Z)
    [SigmaFinite ν] (κ : ProbabilityTheory.Kernel C Z) [ProbabilityTheory.IsMarkovKernel κ]
    {p : C → Z → ℝ} (hp_meas : ∀ c, Measurable (p c)) (hp_pos : ∀ c z, 0 < p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) :
    sibsonMutualInfo (ENNReal.ofReal α) μ κ =
      ENNReal.ofReal (α / (α - 1) * Real.log
        (∫ z, bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
          (∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z ^ α *
            (μ {c}).toReal ^ (1 - α)) ^ α⁻¹ ∂ν)) := by
  rw [sibsonMutualInfo_ofReal_eq_bayes hα₀ hα₁ μ hμ ν κ hp_meas hp_pos hκ]
  refine congrArg ENNReal.ofReal (congrArg (fun x ↦ α / (α - 1) * Real.log x)
    (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)))
  dsimp only; congr 2
  exact Finset.sum_congr rfl fun c _ ↦ bayes_ratio_pow_eq_rpow_sub μ hμ hp_pos c z

private lemma klDiv_channel_component_eq_lintegral (μ : Measure C) [IsProbabilityMeasure μ]
    (ν : Measure Z) (κ : ProbabilityTheory.Kernel C Z) [ProbabilityTheory.IsMarkovKernel κ]
    {p : C → Z → ℝ} (hp_meas : ∀ c, Measurable (p c)) (hp_pos : ∀ c z, 0 < p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) (c : C) :
    klDiv (κ c) (κ ∘ₘ μ) =
      ∫⁻ z, ENNReal.ofReal (bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z *
        klFun (p c z / bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p z)) ∂ν := by
  have hcomp_prob : IsProbabilityMeasure (κ ∘ₘ μ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]; simp⟩
  let m : Z → ℝ := bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p
  let mE : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (m z)
  have hm_meas : Measurable m := measurable_bayesMarginalDensity μ hp_meas
  have hmE_meas : Measurable mE := ENNReal.measurable_ofReal.comp hm_meas
  let q : Z → ℝ := fun z ↦ p c z / m z
  let qE : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (q z)
  have hq_meas : Measurable q := (hp_meas c).div hm_meas
  have hqE_meas : Measurable qE := ENNReal.measurable_ofReal.comp hq_meas
  have hcomp_wd : κ ∘ₘ μ = ν.withDensity mE :=
    comp_eq_withDensity_bayesMarginalDensity μ ν κ hp_meas (fun c' z ↦ (hp_pos c' z).le) hκ
  have hκ_wd : κ c = (κ ∘ₘ μ).withDensity qE := by
    rw [hκ c, hcomp_wd, ← withDensity_mul ν hmE_meas hqE_meas]
    congr 1; ext z; simp only [Pi.mul_apply, mE, qE, q, m]
    rw [← ENNReal.ofReal_mul (bayesMarginalDensity_pos μ hp_pos z).le,
      mul_div_cancel₀ _ (bayesMarginalDensity_pos μ hp_pos z).ne']
  have hac : κ c ≪ κ ∘ₘ μ := hκ_wd ▸ withDensity_absolutelyContinuous _ _
  have hrn : (κ c).rnDeriv (κ ∘ₘ μ) =ᵐ[κ ∘ₘ μ] qE :=
    hκ_wd ▸ Measure.rnDeriv_withDensity (κ ∘ₘ μ) hqE_meas
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hcongr : (∫⁻ z, ENNReal.ofReal (klFun ((κ c).rnDeriv (κ ∘ₘ μ) z).toReal) ∂(κ ∘ₘ μ)) =
      ∫⁻ z, ENNReal.ofReal (klFun (q z)) ∂(κ ∘ₘ μ) := by
    refine lintegral_congr_ae (hrn.mono fun z hz ↦ ?_)
    dsimp only; rw [hz]
    simp only [qE, q, m, ENNReal.toReal_ofReal
      (div_pos (hp_pos c z) (bayesMarginalDensity_pos μ hp_pos z)).le]
  have hklE_meas : Measurable (fun z ↦ ENNReal.ofReal (klFun (q z))) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp hq_meas)
  rw [hcongr, hcomp_wd, lintegral_withDensity_eq_lintegral_mul ν hmE_meas hklE_meas]
  refine lintegral_congr fun z ↦ ?_
  dsimp only [Pi.mul_apply, mE, m, q]
  rw [← ENNReal.ofReal_mul (bayesMarginalDensity_pos μ hp_pos z).le]

/-- Bayes-rule Lebesgue integral formula for `channelMutualInfo`:
$I(C; Z) = \int_Z p_Z(z) \sum_c P(C=c \mid Z=z)
\log\frac{P(C=c \mid Z=z)}{\mu(\{c\})} \, d\nu(z)$. -/
theorem channelMutualInfo_eq_lintegral_bayesPosterior (μ : Measure C) [IsProbabilityMeasure μ]
    (hμ : ∀ c : C, μ {c} ≠ 0) (ν : Measure Z) (κ : ProbabilityTheory.Kernel C Z)
    [ProbabilityTheory.IsMarkovKernel κ] {p : C → Z → ℝ}
    (hp_meas : ∀ c, Measurable (p c)) (hp_pos : ∀ c z, 0 < p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) :
    channelMutualInfo μ κ =
      ∫⁻ z, ENNReal.ofReal (bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
        ∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
          Real.log (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal)) ∂ν := by
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype]
  let m : Z → ℝ := bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p
  have hm_meas : Measurable m := measurable_bayesMarginalDensity μ hp_meas
  let g : C → Z → ℝ≥0∞ := fun c z ↦ ENNReal.ofReal ((μ {c}).toReal * (m z * klFun (p c z / m z)))
  have hg_meas : ∀ c, Measurable (g c) := fun c ↦ ENNReal.measurable_ofReal.comp
    ((hm_meas.mul (measurable_klFun.comp ((hp_meas c).div hm_meas))).const_mul _)
  have hterm : ∀ c : C, klDiv (κ c) (κ ∘ₘ μ) * μ {c} = ∫⁻ z, g c z ∂ν := fun c ↦ by
    rw [klDiv_channel_component_eq_lintegral μ ν κ hp_meas hp_pos hκ c, mul_comm,
      ← lintegral_const_mul' _ _ (measure_ne_top μ {c})]
    refine lintegral_congr fun z ↦ ?_
    dsimp only [g, m]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ {c})]
  simp_rw [hterm, ← lintegral_finsetSum _ fun c _ ↦ hg_meas c]
  refine lintegral_congr fun z ↦ ?_
  dsimp only [g, m]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (bayesMarginalDensity_pos μ hp_pos z).le
        (klFun_nonneg (div_nonneg (hp_pos c z).le (bayesMarginalDensity_pos μ hp_pos z).le)))),
    sum_klFun_density_eq_bayesPosterior μ hμ hp_pos z]

end BayesRuleReformulations

section BayesIntegrability

variable {C Z : Type*} [MeasurableSpace C] [MeasurableSingletonClass C] [MeasurableSpace Z]

private lemma klDiv_channel_component_le [Finite C] (μ : Measure C) [IsProbabilityMeasure μ]
    (ν : Measure Z) (κ : ProbabilityTheory.Kernel C Z) [ProbabilityTheory.IsMarkovKernel κ]
    {p : C → Z → ℝ} (hp_meas : ∀ c, Measurable (p c)) (hp_pos : ∀ c z, 0 < p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) {c : C} (hc : μ {c} ≠ 0) :
    klDiv (κ c) (κ ∘ₘ μ) ≤ ENNReal.ofReal (-Real.log (μ {c}).toReal) + 1 := by
  cases nonempty_fintype C
  rw [klDiv_channel_component_eq_lintegral μ ν κ hp_meas hp_pos hκ c]
  have hμc : 0 < (μ {c}).toReal := ENNReal.toReal_pos hc (measure_ne_top μ {c})
  have hμc_le1 : (μ {c}).toReal ≤ 1 := by
    rw [← show μ.real Set.univ = 1 from by simp [Measure.real_def], Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  have hlog_nn : 0 ≤ -Real.log (μ {c}).toReal := neg_nonneg.2 (Real.log_nonpos hμc.le hμc_le1)
  let m : Z → ℝ := bayesMarginalDensity (fun c' ↦ (μ {c'}).toReal) p
  let pE : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (p c z)
  let mE : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (m z)
  have hpE_meas : Measurable pE := ENNReal.measurable_ofReal.comp (hp_meas c)
  have hpt : ∀ z : Z, ENNReal.ofReal (m z * klFun (p c z / m z)) ≤
      pE z * ENNReal.ofReal (-Real.log (μ {c}).toReal) + mE z := fun z ↦ by
    have hm_pos : 0 < m z := bayesMarginalDensity_pos μ hp_pos z
    have hr_pos : 0 < p c z / m z := div_pos (hp_pos c z) hm_pos
    have hm_ge : (μ {c}).toReal * p c z ≤ m z := by
      dsimp only [m]
      rw [bayesMarginalDensity_apply,
        ← bayesDiscriminant_apply (fun c' ↦ (μ {c'}).toReal) p c z]
      exact Finset.single_le_sum
        (f := fun c' ↦ bayesDiscriminant (fun c'' ↦ (μ {c''}).toReal) p c' z)
        (fun c' _ ↦ by
          rw [bayesDiscriminant_apply]; exact mul_nonneg ENNReal.toReal_nonneg (hp_pos c' z).le)
        (Finset.mem_univ c)
    have hr_le : p c z / m z ≤ ((μ {c}).toReal)⁻¹ :=
      (div_le_iff₀ hm_pos).2 (by rw [inv_mul_eq_div, le_div_iff₀ hμc]; linarith)
    have hkl_le : klFun (p c z / m z) ≤ (p c z / m z) * (-Real.log (μ {c}).toReal) + 1 := by
      rw [klFun_apply]
      by_cases hr1 : p c z / m z ≤ 1
      · have h1 := mul_nonpos_of_nonneg_of_nonpos hr_pos.le (Real.log_nonpos hr_pos.le hr1)
        have h2 := mul_nonneg hr_pos.le hlog_nn
        linarith
      · push Not at hr1
        have hlog_le : Real.log (p c z / m z) ≤ -Real.log (μ {c}).toReal := by
          rw [← Real.log_inv]; exact Real.log_le_log hr_pos hr_le
        nlinarith
    rw [← ENNReal.ofReal_mul (hp_pos c z).le,
      ← ENNReal.ofReal_add (mul_nonneg (hp_pos c z).le hlog_nn) hm_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc m z * klFun (p c z / m z)
        ≤ m z * ((p c z / m z) * (-Real.log (μ {c}).toReal) + 1) :=
          mul_le_mul_of_nonneg_left hkl_le hm_pos.le
      _ = p c z * (-Real.log (μ {c}).toReal) + m z := by field_simp
  calc ∫⁻ z, ENNReal.ofReal (m z * klFun (p c z / m z)) ∂ν
      ≤ ∫⁻ z, (pE z * ENNReal.ofReal (-Real.log (μ {c}).toReal) + mE z) ∂ν := lintegral_mono hpt
    _ = (∫⁻ z, pE z * ENNReal.ofReal (-Real.log (μ {c}).toReal) ∂ν) + (∫⁻ z, mE z ∂ν) :=
        lintegral_add_left (hpE_meas.mul_const _) _
    _ = ENNReal.ofReal (-Real.log (μ {c}).toReal) + 1 := by
        rw [lintegral_mul_const _ hpE_meas, ← setLIntegral_univ (f := pE),
          ← withDensity_apply _ MeasurableSet.univ, ← show κ c = ν.withDensity pE from hκ c,
          measure_univ, one_mul, ← setLIntegral_univ (f := mE),
          ← withDensity_apply _ MeasurableSet.univ,
          ← show κ ∘ₘ μ = ν.withDensity mE from comp_eq_withDensity_bayesMarginalDensity μ ν κ
            hp_meas (fun c' z ↦ (hp_pos c' z).le) hκ]
        have hprob : (κ ∘ₘ μ) Set.univ = 1 := by
          rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]; simp
        rw [hprob]

/-- Integrability of the Bayes-posterior mutual information integrand under `ν`. -/
theorem integrable_bayesPosterior_kl_integrand [Fintype C] (μ : Measure C)
    [IsProbabilityMeasure μ] (hμ : ∀ c : C, μ {c} ≠ 0) (ν : Measure Z)
    (κ : ProbabilityTheory.Kernel C Z) [ProbabilityTheory.IsMarkovKernel κ] {p : C → Z → ℝ}
    (hp_meas : ∀ c, Measurable (p c)) (hp_pos : ∀ c z, 0 < p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) :
    Integrable (fun z : Z ↦ bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
      ∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
        Real.log (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal)) ν := by
  have hmeas := measurable_bayesPosterior_kl_integrand μ hp_meas
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (f := ae ν) (bayesPosterior_kl_integrand_nonneg μ hμ hp_pos)),
    ← channelMutualInfo_eq_lintegral_bayesPosterior μ hμ ν κ hp_meas hp_pos hκ]
  have hfin_rhs : (∑ c : C, ENNReal.ofReal (-Real.log (μ {c}).toReal)) +
      (Fintype.card C : ℝ≥0∞) ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top, ENNReal.natCast_ne_top _⟩
  refine ne_top_of_le_ne_top hfin_rhs ?_
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype]
  calc ∑ c : C, klDiv (κ c) (κ ∘ₘ μ) * μ {c}
      ≤ ∑ c : C, (ENNReal.ofReal (-Real.log (μ {c}).toReal) + 1) * 1 :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul'
          (klDiv_channel_component_le μ ν κ hp_meas hp_pos hκ (hμ c)) prob_le_one
    _ = (∑ c : C, ENNReal.ofReal (-Real.log (μ {c}).toReal)) + (Fintype.card C : ℝ≥0∞) := by
        simp [Finset.sum_add_distrib]

/-- Bayes-rule Bochner integral formula for `channelMutualInfo`:
$I(C; Z) = \mathrm{ofReal}\!\left(\int_Z p_Z(z)
\sum_c P(C=c \mid Z=z) \log\frac{P(C=c \mid Z=z)}{\mu(\{c\})} \, d\nu(z)\right)$. -/
theorem channelMutualInfo_eq_ofReal_integral_bayesPosterior [Fintype C] (μ : Measure C)
    [IsProbabilityMeasure μ] (hμ : ∀ c : C, μ {c} ≠ 0) (ν : Measure Z)
    (κ : ProbabilityTheory.Kernel C Z) [ProbabilityTheory.IsMarkovKernel κ] {p : C → Z → ℝ}
    (hp_meas : ∀ c, Measurable (p c)) (hp_pos : ∀ c z, 0 < p c z)
    (hκ : ∀ c, κ c = ν.withDensity (fun z ↦ ENNReal.ofReal (p c z))) :
    channelMutualInfo μ κ =
      ENNReal.ofReal (∫ z, bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
        ∑ c : C, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
          Real.log (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ∂ν) := by
  have hint := integrable_bayesPosterior_kl_integrand μ hμ ν κ hp_meas hp_pos hκ
  rw [channelMutualInfo_eq_lintegral_bayesPosterior μ hμ ν κ hp_meas hp_pos hκ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (f := ae ν) (bayesPosterior_kl_integrand_nonneg μ hμ hp_pos))]

end BayesIntegrability

/-! ### Joint Non-Vacuity Witness on the Binary Gaussian Channel -/

section NonVacuityWitness

/-- Joint non-vacuity witness instantiating the finite-input Bayes-rule reformulations on the
synthetic binary Gaussian channel ($\tilde{p} = 1/2, \mu_0 = -3, \mu_1 = 3, \sigma = 1$,
$\alpha = 20$) relative to Lebesgue measure. -/
theorem dataDriven_binaryGaussian_bayes_witness :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let μ := binaryClassMeasure (1 / 2) hp0 hp1
    let κ := gaussianBinaryKernel (-3) 3 1
    let p : Fin 2 → ℝ → ℝ := fun c z ↦
      ProbabilityTheory.gaussianPDFReal (if c = 0 then (-3 : ℝ) else 3) (gaussianVar 1) z
    (∀ c : Fin 2, μ {c} ≠ 0) ∧
      (∀ c : Fin 2, Measurable (p c)) ∧
      (∀ c z, 0 < p c z) ∧
      (∀ c : Fin 2, κ c = volume.withDensity (fun z ↦ ENNReal.ofReal (p c z))) ∧
      (sibsonMutualInfo (ENNReal.ofReal 20) μ κ =
        ENNReal.ofReal ((20 : ℝ) / (20 - 1) * Real.log
          (∫ z, bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
            (∑ c : Fin 2, (μ {c}).toReal *
              (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z / (μ {c}).toReal) ^ (20 : ℝ)) ^
              (20 : ℝ)⁻¹ ∂volume))) ∧
      (channelMutualInfo μ κ =
        ENNReal.ofReal (∫ z, bayesMarginalDensity (fun c ↦ (μ {c}).toReal) p z *
          ∑ c : Fin 2, bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z *
            Real.log (bayesPosterior (fun c' ↦ (μ {c'}).toReal) p c z /
              (μ {c}).toReal) ∂volume)) := by
  intro hp0 hp1 μ κ p
  have hμ_ne : ∀ c : Fin 2, μ {c} ≠ 0 :=
    binaryClassMeasure_singleton_ne_zero (by norm_num) (by norm_num)
  have hp_meas : ∀ c : Fin 2, Measurable (p c) := fun c ↦
    ProbabilityTheory.measurable_gaussianPDFReal _ _
  have hv_ne : gaussianVar 1 ≠ 0 := gaussianVar_ne_zero one_ne_zero
  have hp_pos : ∀ c z, 0 < p c z := fun c z ↦
    ProbabilityTheory.gaussianPDFReal_pos _ (gaussianVar 1) z hv_ne
  have hκ_wd : ∀ c : Fin 2, κ c = volume.withDensity (fun z ↦ ENNReal.ofReal (p c z)) :=
    fun c ↦ by
      rw [gaussianBinaryKernel_eq_withDensity one_ne_zero]
      congr 1; ext z; simp [gaussianBinaryPDF_apply, ProbabilityTheory.gaussianPDF_def, p]
  exact ⟨hμ_ne, hp_meas, hp_pos, hκ_wd,
    sibsonMutualInfo_ofReal_eq_bayes (by norm_num) (by norm_num) μ hμ_ne volume κ
      hp_meas hp_pos hκ_wd,
    channelMutualInfo_eq_ofReal_integral_bayesPosterior μ hμ_ne volume κ
      hp_meas hp_pos hκ_wd⟩

end NonVacuityWitness

end Papers.arxiv_1904_01147
