module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linara Adilova, Henning Petzka, Asja
   Fischer, Bernhard C. Geiger, "Geometric and Information Compression of Representations in
   Deep Learning", arXiv:2606.21593 (v1), https://arxiv.org/abs/2606.21593. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21593.Defs
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Neural Collapse Clustering, Bounded Regularizer, and 2D Gaussian Toy Model

Formalization of the Neural Collapse (NC1) clustering statistic, bounded `tanh` regularizer,
two-dimensional Gaussian toy encoder mutual information and variance formulas, and min-max
normalized rank / Pearson correlation properties from Linara Adilova, Henning Petzka, Asja
Fischer, and Bernhard C. Geiger, *Geometric and Information Compression of Representations in
Deep Learning* (`arXiv:2606.21593v1`), proved using standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main results

- `Papers.arxiv_2606_21593.classVariance_nonneg`,
  `Papers.arxiv_2606_21593.classVariance_eq_zero_iff`,
  `Papers.arxiv_2606_21593.ncStatistic_nonneg`,
  `Papers.arxiv_2606_21593.ncStatistic_eq_zero_of_collapsed`,
  `Papers.arxiv_2606_21593.ncStatistic_eq_zero_iff`,
  `Papers.arxiv_2606_21593.ncStatistic_translation_invariant`,
  `Papers.arxiv_2606_21593.ncStatistic_scale_invariant`:
  non-negativity, zero-collapse characterization, translation invariance, and nonzero-scale
  invariance of the NC1 clustering statistic (`methodology.tex`, eq. `\eqref{eq:NC}`).
- `Papers.arxiv_2606_21593.abs_geometricRegularizer_le`,
  `Papers.arxiv_2606_21593.abs_geometricRegularizer_lt`,
  `Papers.arxiv_2606_21593.geometricRegularizer_strictMono`:
  boundedness and monotonicity of the geometric regularizer $\lambda \tanh(\alpha\,\mathrm{NC})$
  (`methodology.tex`, Section `sec:methodology:regul`).
- `Papers.arxiv_2606_21593.gaussianToyEncoderLaw`,
  `Papers.arxiv_2606_21593.mutualInfo_gaussianToyModel`,
  `Papers.arxiv_2606_21593.condMutualInfoRV_gaussianToyModel`,
  `Papers.arxiv_2606_21593.gaussianToyTotalVariance`:
  exact measure-theoretic mutual information $I(U; Z) = I(X; Z \mid Y) =
  \log(1 + \sigma_z^2 / \sigma_n^2)$ and total within-class variance $2(\sigma_z^2 + \sigma_n^2)$
  for the two-dimensional Gaussian toy encoder (`appendix.tex`,
  Section `sec:app:numerical_example`, eq. (11)).
- `Papers.arxiv_2606_21593.gaussianToyCondMI_pos`,
  `Papers.arxiv_2606_21593.gaussianToyCondMI_strictMono_left`,
  `Papers.arxiv_2606_21593.gaussianToyCondMI_strictAnti_right`,
  `Papers.arxiv_2606_21593.tendsto_gaussianToyCondMI_atTop_right`,
  `Papers.arxiv_2606_21593.tendsto_gaussianToyCondMI_zero_left`:
  monotonicity and asymptotic limits of $I(X; Z \mid Y)$ in $(\sigma_z^2, \sigma_n^2)$.
- `Papers.arxiv_2606_21593.minMaxNormalizedRank_mem_Icc`,
  `Papers.arxiv_2606_21593.samplePearsonCorr_mem_Icc`,
  `Papers.arxiv_2606_21593.samplePearsonCorr_self`,
  `Papers.arxiv_2606_21593.samplePearsonCorr_neg_right`:
  range, self-correlation, and sign-flip properties of min-max normalized ranks and sample
  Pearson correlation (`appendix.tex`, Section `sec:correlation_computation`).

## Source correspondence

- `methodology.tex` (Section `sec:methodology:NC`, eq. `\eqref{eq:NC}`, Section
  `sec:methodology:regul`): NC1 clustering statistic and bounded `tanh` regularizer.
- `appendix.tex` (Section `sec:correlation_computation`, Section `sec:app:numerical_example`,
  eq. (11)): min-max normalized ranks, Pearson correlation, and 2D Gaussian toy encoder model.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2606_21593

section NeuralCollapseProperties

/-- Within-class variance is non-negative. -/
theorem classVariance_nonneg {d K : ℕ} (z : Fin K → EuclideanSpace ℝ (Fin d)) :
    0 ≤ classVariance K z := by
  rw [classVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg _)

/-- For a non-empty class ($K > 0$), within-class variance vanishes if and only if every
representation vector equals the class centroid $\mu_i$. -/
theorem classVariance_eq_zero_iff {d K : ℕ} (hK : 0 < K)
    (z : Fin K → EuclideanSpace ℝ (Fin d)) :
    classVariance K z = 0 ↔ ∀ ℓ : Fin K, z ℓ = classMean K z := by
  rw [classVariance_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hinv_ne : ((K : ℝ)⁻¹) ≠ 0 := inv_ne_zero hK_pos.ne'
  rw [mul_eq_zero, or_iff_right hinv_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ sq_nonneg _)]
  refine forall_congr' fun ℓ ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact eq_comm

/-- The NC1 clustering statistic is non-negative whenever $c \ge 2$. -/
theorem ncStatistic_nonneg {c d : ℕ} (hc : 2 ≤ c) (K : Fin c → ℕ)
    (z : ∀ i : Fin c, Fin (K i) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ncStatistic K z := by
  rw [ncStatistic_def]
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg c) hc1.le)) ?_
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact div_nonneg (add_nonneg (classVariance_nonneg _) (classVariance_nonneg _)) (sq_nonneg _)

/-- When every class exhibits exact within-class collapse ($\mathrm{Var}_i = 0$ for all $i$),
the NC1 clustering statistic equals zero. -/
theorem ncStatistic_eq_zero_of_collapsed {c d : ℕ} (K : Fin c → ℕ)
    (z : ∀ i : Fin c, Fin (K i) → EuclideanSpace ℝ (Fin d))
    (hVar : ∀ i : Fin c, classVariance (K i) (z i) = 0) :
    ncStatistic K z = 0 := by
  rw [ncStatistic_def]
  have hsum : ∑ i : Fin c, ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ i < j),
      (classVariance (K i) (z i) + classVariance (K j) (z j)) /
        ‖classMean (K i) (z i) - classMean (K j) (z j)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hVar i, hVar j]
  rw [hsum, mul_zero]

/-- **NC1 zero-collapse characterization** (`methodology.tex`, eq. `\eqref{eq:NC}`):
for $c \ge 2$ non-empty classes with pairwise distinct class centroids $\mu_i \ne \mu_j$,
$\mathrm{NC} = 0$ if and only if every class collapses to its centroid ($z_{i,\ell} = \mu_i$ for
all $i, \ell$). -/
theorem ncStatistic_eq_zero_iff {c d : ℕ} (hc : 2 ≤ c) (K : Fin c → ℕ)
    (hK : ∀ i : Fin c, 0 < K i)
    (z : ∀ i : Fin c, Fin (K i) → EuclideanSpace ℝ (Fin d))
    (hDistinct : ∀ i j : Fin c, i ≠ j →
      classMean (K i) (z i) ≠ classMean (K j) (z j)) :
    ncStatistic K z = 0 ↔ ∀ (i : Fin c) (ℓ : Fin (K i)), z i ℓ = classMean (K i) (z i) := by
  constructor
  · intro hNC
    rw [ncStatistic_def] at hNC
    have hc_pos : (0 : ℝ) < (c : ℝ) := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    have hcoeff_ne : (((c : ℝ) * ((c : ℝ) - 1))⁻¹) ≠ 0 :=
      inv_ne_zero (mul_pos hc_pos hc1_pos).ne'
    rw [mul_eq_zero, or_iff_right hcoeff_ne] at hNC
    have hterm_nn : ∀ i : Fin c, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ i < j),
        (classVariance (K i) (z i) + classVariance (K j) (z j)) /
          ‖classMean (K i) (z i) - classMean (K j) (z j)‖ ^ 2 := fun i ↦
      Finset.sum_nonneg fun j _ ↦
        div_nonneg (add_nonneg (classVariance_nonneg _) (classVariance_nonneg _)) (sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nn i)] at hNC
    have hpair : ∀ i j : Fin c, i < j →
        classVariance (K i) (z i) = 0 ∧ classVariance (K j) (z j) = 0 := by
      intro i j hij
      have hi := hNC i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦
        div_nonneg (add_nonneg (classVariance_nonneg _) (classVariance_nonneg _))
          (sq_nonneg _))] at hi
      have hij_mem : j ∈ Finset.univ.filter (fun j' : Fin c ↦ i < j') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
      have hdiv := hi j hij_mem
      have hdenom_pos : 0 < ‖classMean (K i) (z i) - classMean (K j) (z j)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hDistinct i j hij.ne)))
      rw [div_eq_zero_iff, or_iff_left hdenom_pos.ne',
        add_eq_zero_iff_of_nonneg (classVariance_nonneg _) (classVariance_nonneg _)] at hdiv
      exact hdiv
    intro i
    rw [← classVariance_eq_zero_iff (hK i) (z i)]
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · have hi' : i = ⟨0, lt_of_lt_of_le (by omega) hc⟩ := Fin.ext hi0
      have hj : (⟨0, lt_of_lt_of_le (by omega) hc⟩ : Fin c) <
          ⟨1, lt_of_lt_of_le (by omega) hc⟩ := by
        simp [Fin.lt_def]
      rw [hi']
      exact (hpair _ _ hj).1
    · have hj : (⟨0, lt_of_lt_of_le (by omega) hc⟩ : Fin c) < i := by
        simp [Fin.lt_def]
        omega
      exact (hpair _ _ hj).2
  · intro hz
    refine ncStatistic_eq_zero_of_collapsed K z fun i ↦ ?_
    exact (classVariance_eq_zero_iff (hK i) (z i)).mpr (hz i)

private lemma classMean_add_const {d K : ℕ} (hK : 0 < K)
    (z : Fin K → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    classMean K (fun ℓ ↦ z ℓ + a) = classMean K z + a := by
  rw [classMean_def, classMean_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_add, ← Nat.cast_smul_eq_nsmul ℝ K a,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_smul]

private lemma classVariance_add_const {d K : ℕ} (hK : 0 < K)
    (z : Fin K → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    classVariance K (fun ℓ ↦ z ℓ + a) = classVariance K z := by
  rw [classVariance_def, classVariance_def, classMean_add_const hK]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [add_sub_add_right_eq_sub]

/-- **Translation invariance of the NC1 statistic**: shifting all latent representations by a
constant vector $a \in \mathbb{R}^d$ leaves $\mathrm{NC}$ unchanged. -/
theorem ncStatistic_translation_invariant {c d : ℕ} (K : Fin c → ℕ)
    (hK : ∀ i : Fin c, 0 < K i)
    (z : ∀ i : Fin c, Fin (K i) → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) :
    ncStatistic K (fun i ℓ ↦ z i ℓ + a) = ncStatistic K z := by
  rw [ncStatistic_def, ncStatistic_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [classVariance_add_const (hK i), classVariance_add_const (hK j),
    classMean_add_const (hK i), classMean_add_const (hK j), add_sub_add_right_eq_sub]

private lemma classMean_smul {d K : ℕ}
    (z : Fin K → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    classMean K (fun ℓ ↦ t • z ℓ) = t • classMean K z := by
  rw [classMean_def, classMean_def, ← Finset.smul_sum, smul_comm]

private lemma classVariance_smul {d K : ℕ}
    (z : Fin K → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    classVariance K (fun ℓ ↦ t • z ℓ) = t ^ 2 * classVariance K z := by
  rw [classVariance_def, classVariance_def, classMean_smul]
  have hterm : ∀ ℓ : Fin K, ‖t • classMean K z - t • z ℓ‖ ^ 2 =
      t ^ 2 * ‖classMean K z - z ℓ‖ ^ 2 := fun ℓ ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- **Scale invariance of the NC1 statistic**: rescaling all latent representations by any
nonzero scalar $t \ne 0$ leaves $\mathrm{NC}$ unchanged. -/
theorem ncStatistic_scale_invariant {c d : ℕ} (K : Fin c → ℕ)
    (z : ∀ i : Fin c, Fin (K i) → EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ≠ 0) :
    ncStatistic K (fun i ℓ ↦ t • z i ℓ) = ncStatistic K z := by
  rw [ncStatistic_def, ncStatistic_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [classVariance_smul, classVariance_smul, classMean_smul, classMean_smul,
    ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [← mul_add, mul_div_mul_left _ _ ht2]

end NeuralCollapseProperties

section GeometricRegularizerProperties

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hsq : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by
    have hid := Real.cosh_sq_sub_sinh_sq x
    linarith
  have hcosh_nn : 0 ≤ Real.cosh x := (Real.cosh_pos x).le
  nlinarith [sq_abs (Real.sinh x), abs_nonneg (Real.sinh x)]

/-- **Boundedness of the geometric regularizer** (`methodology.tex`, Section
`sec:methodology:regul`): $|\lambda \tanh(\alpha\,\mathrm{NC})| \le |\lambda|$. -/
theorem abs_geometricRegularizer_le (lam alpha nc : ℝ) :
    |geometricRegularizer lam alpha nc| ≤ |lam| := by
  rw [geometricRegularizer_def, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg lam) (abs_tanh_lt_one _).le

/-- **Strict boundedness of the geometric regularizer**: for $\lambda \ne 0$,
$|\lambda \tanh(\alpha\,\mathrm{NC})| < |\lambda|$. -/
theorem abs_geometricRegularizer_lt {lam : ℝ} (hlam : lam ≠ 0) (alpha nc : ℝ) :
    |geometricRegularizer lam alpha nc| < |lam| := by
  rw [geometricRegularizer_def, abs_mul]
  exact mul_lt_of_lt_one_right (abs_pos.mpr hlam) (abs_tanh_lt_one _)

private lemma strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos (fun x ↦ ?_)
  have hderiv : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
    have hnum : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
    have hden : HasDerivAt Real.cosh (Real.sinh x) x := Real.hasDerivAt_cosh x
    have hq := hnum.div hden (Real.cosh_pos x).ne'
    have heq : (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh :=
      funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm
    rw [heq] at hq
    convert hq using 1
    have hid := Real.cosh_sq_sub_sinh_sq x
    field_simp [(Real.cosh_pos x).ne']
    linarith
  rw [hderiv.deriv]
  positivity

/-- **Strict monotonicity of the geometric regularizer** (`methodology.tex`, Section
`sec:methodology:regul`): for $\lambda > 0$ and $\alpha > 0$,
$\lambda \tanh(\alpha\,\mathrm{NC})$ is strictly increasing in $\mathrm{NC}$. -/
theorem geometricRegularizer_strictMono {lam alpha : ℝ} (hlam : 0 < lam) (halpha : 0 < alpha) :
    StrictMono (geometricRegularizer lam alpha) := by
  intro x y hxy
  rw [geometricRegularizer_def, geometricRegularizer_def]
  exact mul_lt_mul_of_pos_left (strictMono_tanh (mul_lt_mul_of_pos_left hxy halpha)) hlam

end GeometricRegularizerProperties

section GaussianToyModel

/-- Two-dimensional Gaussian conditional encoder law $\mu(X) \mid (Y = y) \sim
\mathcal{N}(\mu_y, \sigma_z^2 I_2)$ on $\mathbb{R}^2$ (`appendix.tex`,
Section `sec:app:numerical_example`). -/
noncomputable def gaussianToyEncoderLaw (μY : Fin 2 → ℝ) (σZSq : ℝ≥0) :
    Measure (Fin 2 → ℝ) :=
  Measure.pi fun i : Fin 2 ↦ gaussianReal (μY i) σZSq

theorem gaussianToyEncoderLaw_def (μY : Fin 2 → ℝ) (σZSq : ℝ≥0) :
    gaussianToyEncoderLaw μY σZSq =
      Measure.pi fun i : Fin 2 ↦ gaussianReal (μY i) σZSq := by
  rfl

instance instIsProbabilityMeasure_gaussianToyEncoderLaw (μY : Fin 2 → ℝ) (σZSq : ℝ≥0) :
    IsProbabilityMeasure (gaussianToyEncoderLaw μY σZSq) := by
  rw [gaussianToyEncoderLaw_def]
  infer_instance

private lemma awgnKernel_comp_gaussianToyEncoderLaw
    (μY : Fin 2 → ℝ) (σZSq σNSq : ℝ≥0) :
    awgnKernel (Fin 2) σNSq ∘ₘ gaussianToyEncoderLaw μY σZSq =
      gaussianToyEncoderLaw μY (σZSq + σNSq) := by
  rw [gaussianToyEncoderLaw_def, gaussianToyEncoderLaw_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  change (Measure.pi fun i : Fin 2 ↦ gaussianReal (μY i) σZSq).bind
      (awgnKernel (Fin 2) σNSq) (Set.univ.pi s) =
    ∏ i : Fin 2, gaussianReal (μY i) (σZSq + σNSq) (s i)
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs)
    (awgnKernel (Fin 2) σNSq).aemeasurable]
  let f₀ : ℝ → ℝ≥0∞ := fun u₀ ↦ gaussianReal u₀ σNSq (s 0)
  let f₁ : ℝ → ℝ≥0∞ := fun u₁ ↦ gaussianReal u₁ σNSq (s 1)
  have hpi_prod : (fun x : Fin 2 → ℝ ↦ awgnKernel (Fin 2) σNSq x (Set.univ.pi s)) =
      fun x : Fin 2 → ℝ ↦ f₀ (x 0) * f₁ (x 1) := by
    ext x
    change (Measure.pi fun i : Fin 2 ↦ gaussianReal (x i) σNSq) (Set.univ.pi s) =
      f₀ (x 0) * f₁ (x 1)
    rw [Measure.pi_pi, Fin.prod_univ_two]
  have hf₀ : Measurable f₀ :=
    (Measure.measurable_coe (hs 0)).comp
      (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
  have hf₁ : Measurable f₁ :=
    (Measure.measurable_coe (hs 1)).comp
      (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e (Measure.pi fun i : Fin 2 ↦ gaussianReal (μY i) σZSq)
      ((gaussianReal (μY 0) σZSq).prod (gaussianReal (μY 1) σZSq)) :=
    measurePreserving_piFinTwo fun i ↦ gaussianReal (μY i) σZSq
  have hsplit : (∫⁻ x : Fin 2 → ℝ, f₀ (x 0) * f₁ (x 1)
      ∂(Measure.pi fun i : Fin 2 ↦ gaussianReal (μY i) σZSq)) =
      (∫⁻ u₀ : ℝ, f₀ u₀ ∂gaussianReal (μY 0) σZSq) *
        (∫⁻ u₁ : ℝ, f₁ u₁ ∂gaussianReal (μY 1) σZSq) := by
    have hcomp := he.lintegral_comp (f := fun p : ℝ × ℝ ↦ f₀ p.1 * f₁ p.2)
      (hf₀.comp measurable_fst |>.mul (hf₁.comp measurable_snd))
    have h1' : (∫⁻ b : ℝ × ℝ, f₀ b.1 * f₁ b.2
          ∂((gaussianReal (μY 0) σZSq).prod (gaussianReal (μY 1) σZSq))) =
        ∫⁻ x : Fin 2 → ℝ, f₀ (x 0) * f₁ (x 1)
          ∂(Measure.pi fun i : Fin 2 ↦ gaussianReal (μY i) σZSq) := by
      simpa [e] using hcomp.symm
    have h2 : (∫⁻ p : ℝ × ℝ, f₀ p.1 * f₁ p.2
        ∂((gaussianReal (μY 0) σZSq).prod (gaussianReal (μY 1) σZSq))) =
        ∫⁻ u₀ : ℝ, ∫⁻ u₁ : ℝ, f₀ u₀ * f₁ u₁ ∂gaussianReal (μY 1) σZSq
          ∂gaussianReal (μY 0) σZSq :=
      lintegral_prod (fun p : ℝ × ℝ ↦ f₀ p.1 * f₁ p.2)
        (hf₀.comp measurable_fst |>.mul (hf₁.comp measurable_snd)).aemeasurable
    rw [← h1', h2]
    have h3 : (fun u₀ : ℝ ↦ ∫⁻ u₁ : ℝ, f₀ u₀ * f₁ u₁ ∂gaussianReal (μY 1) σZSq) =
        fun u₀ : ℝ ↦ f₀ u₀ * ∫⁻ u₁ : ℝ, f₁ u₁ ∂gaussianReal (μY 1) σZSq := by
      ext u₀
      exact lintegral_const_mul (f₀ u₀) hf₁
    rw [h3]
    exact lintegral_mul_const _ hf₀
  rw [hpi_prod, hsplit]
  dsimp [f₀, f₁]
  have hconv : ∀ i : Fin 2, (∫⁻ u : ℝ, gaussianReal u σNSq (s i) ∂gaussianReal (μY i) σZSq) =
      gaussianReal (μY i) (σZSq + σNSq) (s i) := fun i ↦ by
    have hconv_law : ((gaussianReal 0 σZSq).prod (gaussianReal 0 σNSq)).map
        (fun p : ℝ × ℝ ↦ (μY i + p.1) + p.2) = gaussianReal (μY i) (σZSq + σNSq) := by
      have h1 : ((gaussianReal 0 σZSq).prod (gaussianReal 0 σNSq)).map
          (fun p : ℝ × ℝ ↦ p.1 + p.2) =
          gaussianReal 0 (σZSq + σNSq) := by
        have hg := @gaussianReal_conv_gaussianReal 0 0 σZSq σNSq
        rw [zero_add] at hg
        exact hg
      have h2 : (gaussianReal 0 (σZSq + σNSq)).map (fun z : ℝ ↦ μY i + z) =
          gaussianReal (μY i) (σZSq + σNSq) := by
        rw [gaussianReal_map_const_add, zero_add]
      have hcomp_eq : (fun p : ℝ × ℝ ↦ (μY i + p.1) + p.2) =
          (fun z : ℝ ↦ μY i + z) ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
        ext ⟨a, b⟩; simp [add_assoc]
      rw [hcomp_eq, ← Measure.map_map (measurable_const_add (μY i)) measurable_add, h1, h2]
    have hm_sum : Measurable fun p : ℝ × ℝ ↦ (μY i + p.1) + p.2 := by fun_prop
    rw [← hconv_law, Measure.map_apply hm_sum (hs i),
      ← lintegral_indicator_one (hm_sum (hs i)),
      lintegral_prod _ (measurable_one.indicator (hm_sum (hs i))).aemeasurable]
    have hshift : (gaussianReal 0 σZSq).map (fun x ↦ μY i + x) = gaussianReal (μY i) σZSq := by
      rw [gaussianReal_map_const_add, zero_add]
    have hmeas_ind : Measurable fun x : ℝ ↦
        ∫⁻ y : ℝ, ((fun p : ℝ × ℝ ↦ (μY i + p.1) + p.2) ⁻¹' s i).indicator 1 (x, y)
          ∂gaussianReal 0 σNSq :=
      Measurable.lintegral_prod_right' (measurable_one.indicator (hm_sum (hs i)))
    have hsub : (fun x : ℝ ↦ ∫⁻ y : ℝ,
          ((fun p : ℝ × ℝ ↦ (μY i + p.1) + p.2) ⁻¹' s i).indicator 1 (x, y)
            ∂gaussianReal 0 σNSq) =
        fun x : ℝ ↦ gaussianReal (μY i + x) σNSq (s i) := by
      ext x
      have hshiftN : (gaussianReal 0 σNSq).map (fun y ↦ (μY i + x) + y) =
          gaussianReal (μY i + x) σNSq := by
        rw [gaussianReal_map_const_add, zero_add]
      rw [← hshiftN, Measure.map_apply (measurable_const_add (μY i + x)) (hs i),
        ← lintegral_indicator_one ((measurable_const_add (μY i + x)) (hs i))]
      rfl
    have hrew : (∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ((fun p : ℝ × ℝ ↦ (μY i + p.1) + p.2) ⁻¹' s i).indicator 1 (x, y)
            ∂gaussianReal 0 σNSq ∂gaussianReal 0 σZSq) =
        ∫⁻ x : ℝ, gaussianReal (μY i + x) σNSq (s i) ∂gaussianReal 0 σZSq := by
      congr 1
    rw [hrew, ← hshift, lintegral_map _ (measurable_const_add (μY i))]
    exact (Measure.measurable_coe (hs i)).comp
      (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
  rw [Fin.prod_univ_two]
  exact congrArg₂ (· * ·) (hconv 0) (hconv 1)

private lemma integral_eval_sub_sq_gaussianToyEncoderLaw
    (μY : Fin 2 → ℝ) (σZSq : ℝ≥0) (i : Fin 2) :
    MemLp (fun u : Fin 2 → ℝ ↦ u i) 2 (gaussianToyEncoderLaw μY σZSq) ∧
    ∫ u : Fin 2 → ℝ, (u i - μY i) ^ 2 ∂(gaussianToyEncoderLaw μY σZSq) = (σZSq : ℝ) := by
  rw [gaussianToyEncoderLaw_def]
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun j : Fin 2 ↦ gaussianReal (μY j) σZSq) (gaussianReal (μY i) σZSq) :=
    measurePreserving_eval (fun j : Fin 2 ↦ gaussianReal (μY j) σZSq) i
  have hmem : MemLp (fun u : Fin 2 → ℝ ↦ u i) 2
      (Measure.pi fun j : Fin 2 ↦ gaussianReal (μY j) σZSq) := by
    have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal (μY i) σZSq) := memLp_id_gaussianReal 2
    exact h2.comp_measurePreserving hmp
  refine ⟨hmem, ?_⟩
  have hint : ∫ u : Fin 2 → ℝ, (u i - μY i) ^ 2
      ∂(Measure.pi fun j : Fin 2 ↦ gaussianReal (μY j) σZSq) =
      ∫ x : ℝ, (x - μY i) ^ 2 ∂gaussianReal (μY i) σZSq := by
    have hmap : (Measure.pi fun j : Fin 2 ↦ gaussianReal (μY j) σZSq).map (Function.eval i) =
        gaussianReal (μY i) σZSq := hmp.map_eq
    have hae : AEStronglyMeasurable (fun x : ℝ ↦ (x - μY i) ^ 2)
        ((Measure.pi fun j : Fin 2 ↦ gaussianReal (μY j) σZSq).map (Function.eval i)) := by
      rw [hmap]
      exact ((memLp_id_gaussianReal 2).sub (memLp_const (μY i))).integrable_sq.aestronglyMeasurable
    have hint_map : (∫ x : ℝ, (x - μY i) ^ 2
        ∂((Measure.pi fun j : Fin 2 ↦ gaussianReal (μY j) σZSq).map (Function.eval i))) =
        ∫ u : Fin 2 → ℝ, (u i - μY i) ^ 2
          ∂(Measure.pi fun j : Fin 2 ↦ gaussianReal (μY j) σZSq) :=
      integral_map (measurable_pi_apply i).aemeasurable hae
    exact hint_map.symm.trans (by rw [hmap])
  rw [hint, integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) (μY i),
    variance_id_gaussianReal, integral_id_gaussianReal]
  ring

/-- **Exact mutual information in the 2D Gaussian toy model** (`appendix.tex`,
Section `sec:app:numerical_example`, eq. (11)):
when $U \sim \mathcal{N}(\mu_y, \sigma_z^2 I_2)$ on $\mathbb{R}^2$ and
$Z \mid U \sim \mathcal{N}(U, \sigma_n^2 I_2)$ (`awgnKernel (Fin 2) σNSq`),
$$I(U; Z) = \log\!\left(1 + \frac{\sigma_z^2}{\sigma_n^2}\right).$$
Notice that the factor $\frac{d}{2} = \frac{2}{2} = 1$ in two dimensions cancels the $1/2$,
matching eq. (11) without any factor of $1/2$! -/
theorem mutualInfo_gaussianToyModel (μY : Fin 2 → ℝ) {σZSq σNSq : ℝ≥0}
    (hZ : σZSq ≠ 0) (hN : σNSq ≠ 0) :
    mutualInfo ((gaussianToyEncoderLaw μY σZSq) ⊗ₘ awgnKernel (Fin 2) σNSq) =
      ENNReal.ofReal (gaussianToyCondMI σZSq σNSq) := by
  let P_U : Measure (Fin 2 → ℝ) := gaussianToyEncoderLaw μY σZSq
  let κ : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ) := awgnKernel (Fin 2) σNSq
  let w : ℝ≥0 := σZSq + σNSq
  have hw : w ≠ 0 := add_ne_zero.mpr (Or.inl hZ)
  let ν : Measure (Fin 2 → ℝ) := gaussianToyEncoderLaw μY w
  have hZ_pos : (0 : ℝ) < (σZSq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hZ)
  have hN_pos : (0 : ℝ) < (σNSq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast add_pos hZ_pos hN_pos
  have hcomp : κ ∘ₘ P_U = ν := awgnKernel_comp_gaussianToyEncoderLaw μY σZSq σNSq
  have hgolden := channelMutualInfo_add_klDiv_comp P_U κ ν
  rw [channelMutualInfo_def, hcomp, klDiv_self, add_zero] at hgolden
  rw [hgolden]
  have hpoint : ∀ u : Fin 2 → ℝ,
      klDiv (κ u) ν =
        ENNReal.ofReal (∑ i : Fin 2,
          2⁻¹ * (Real.log ((w : ℝ) / (σNSq : ℝ)) +
            ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ) - 1)) := fun u ↦ by
    change klDiv (Measure.pi fun i : Fin 2 ↦ gaussianReal (u i) σNSq)
        (Measure.pi fun i : Fin 2 ↦ gaussianReal (μY i) w) = _
    rw [klDiv_pi_gaussianReal u μY (fun _ ↦ hN) (fun _ ↦ hw), Finset.mul_sum]
  simp_rw [hpoint]
  have hint_i : ∀ i : Fin 2,
      Integrable (fun u : Fin 2 → ℝ ↦
        2⁻¹ * (Real.log ((w : ℝ) / (σNSq : ℝ)) +
          ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ) - 1)) P_U := fun i ↦ by
    have hmem := (integral_eval_sub_sq_gaussianToyEncoderLaw μY σZSq i).1
    have hsq : Integrable (fun u : Fin 2 → ℝ ↦ (u i - μY i) ^ 2) P_U :=
      (hmem.sub (memLp_const (μY i))).integrable_sq
    have h1 : Integrable (fun u : Fin 2 → ℝ ↦ ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ)) P_U :=
      ((integrable_const (σNSq : ℝ)).add hsq).div_const (w : ℝ)
    exact ((integrable_const _).add h1 |>.sub (integrable_const _)).const_mul 2⁻¹
  have hint_sum : Integrable (fun u : Fin 2 → ℝ ↦ ∑ i : Fin 2,
      2⁻¹ * (Real.log ((w : ℝ) / (σNSq : ℝ)) +
        ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ) - 1)) P_U := by
    simp_rw [Fin.sum_univ_two]
    exact (hint_i 0).add (hint_i 1)
  have hnonneg : ∀ u : Fin 2 → ℝ,
      0 ≤ ∑ i : Fin 2, 2⁻¹ * (Real.log ((w : ℝ) / (σNSq : ℝ)) +
        ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ) - 1) := fun u ↦ by
    have hkl := toReal_klDiv_pi_gaussianReal u μY (fun _ ↦ hN) (fun _ ↦ hw)
    have hkl_nn : 0 ≤ (klDiv (Measure.pi fun i ↦ gaussianReal (u i) σNSq)
        (Measure.pi fun i ↦ gaussianReal (μY i) w)).toReal := ENNReal.toReal_nonneg
    rw [hkl, Finset.mul_sum] at hkl_nn
    exact hkl_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ hnonneg)]
  congr 1
  simp_rw [Fin.sum_univ_two]
  rw [integral_add (hint_i 0) (hint_i 1)]
  have hterm : ∀ i : Fin 2,
      ∫ u : Fin 2 → ℝ, 2⁻¹ * (Real.log ((w : ℝ) / (σNSq : ℝ)) +
        ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ) - 1) ∂P_U =
        2⁻¹ * gaussianToyCondMI σZSq σNSq := fun i ↦ by
    obtain ⟨hmem, hvar⟩ := integral_eval_sub_sq_gaussianToyEncoderLaw μY σZSq i
    have hsq : Integrable (fun u : Fin 2 → ℝ ↦ (u i - μY i) ^ 2) P_U :=
      (hmem.sub (memLp_const (μY i))).integrable_sq
    have h1 : Integrable (fun u : Fin 2 → ℝ ↦ ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ)) P_U :=
      ((integrable_const (σNSq : ℝ)).add hsq).div_const (w : ℝ)
    have hsub : ∫ u : Fin 2 → ℝ, (Real.log ((w : ℝ) / (σNSq : ℝ)) +
        ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ) - 1) ∂P_U =
        (∫ u : Fin 2 → ℝ, (Real.log ((w : ℝ) / (σNSq : ℝ)) +
          ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ)) ∂P_U) - ∫ _, (1 : ℝ) ∂P_U :=
      integral_sub ((integrable_const _).add h1) (integrable_const _)
    have hadd : ∫ u : Fin 2 → ℝ, (Real.log ((w : ℝ) / (σNSq : ℝ)) +
        ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ)) ∂P_U =
        (∫ _, Real.log ((w : ℝ) / (σNSq : ℝ)) ∂P_U) +
          ∫ u : Fin 2 → ℝ, ((σNSq : ℝ) + (u i - μY i) ^ 2) / (w : ℝ) ∂P_U :=
      integral_add (integrable_const _) h1
    rw [integral_const_mul, hsub, hadd, integral_div,
      integral_add (integrable_const _) hsq,
      integral_const, integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
      one_smul, one_smul, hvar]
    have hw_val : (w : ℝ) = (σZSq : ℝ) + (σNSq : ℝ) := rfl
    have hquot : ((σNSq : ℝ) + (σZSq : ℝ)) / (w : ℝ) = 1 := by
      rw [hw_val, add_comm]
      exact div_self hw_pos.ne'
    have hdiv : (w : ℝ) / (σNSq : ℝ) = 1 + (σZSq : ℝ) / (σNSq : ℝ) := by
      rw [hw_val, add_div, div_self hN_pos.ne']
      ring
    rw [hquot, hdiv, gaussianToyCondMI_def]
    ring
  rw [hterm 0, hterm 1]
  ring

/-- **Exact conditional mutual information in the 2D Gaussian toy model** (`appendix.tex`,
Section `sec:app:numerical_example`, eq. (11)):
for any prior $P_Y$ on class labels $Y$ and per-class encoder law
$U \mid (Y = y) \sim \mathcal{N}(\mu_y, \sigma_z^2 I_2)$ followed by additive Gaussian noise
$Z \mid U \sim \mathcal{N}(U, \sigma_n^2 I_2)$,
$$I(U; Z \mid Y) = \log\!\left(1 + \frac{\sigma_z^2}{\sigma_n^2}\right).$$ -/
theorem condMutualInfoRV_gaussianToyModel {β Ω : Type*}
    [MeasurableSpace β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {U Z : Ω → (Fin 2 → ℝ)}
    (hY : AEMeasurable Y P) (hUZ : AEMeasurable (fun ω ↦ (U ω, Z ω)) P)
    (μY : β → (Fin 2 → ℝ)) {σZSq σNSq : ℝ≥0} (hZ : σZSq ≠ 0) (hN : σNSq ≠ 0)
    (hFibers : ∀ᵐ y ∂(P.map Y),
      (P.map fun ω ↦ (Y ω, (U ω, Z ω))).condKernel y =
        (gaussianToyEncoderLaw (μY y) σZSq) ⊗ₘ awgnKernel (Fin 2) σNSq) :
    condMutualInfoRV U Z Y P = ENNReal.ofReal (gaussianToyCondMI σZSq σNSq) := by
  rw [condMutualInfoRV_def]
  have hfst : (P.map fun ω ↦ (Y ω, (U ω, Z ω))).fst = P.map Y :=
    Measure.fst_map_prodMk₀ hY hUZ
  change ∫⁻ y, mutualInfo ((P.map fun ω ↦ (Y ω, (U ω, Z ω))).condKernel y)
    ∂(P.map fun ω ↦ (Y ω, (U ω, Z ω))).fst = ENNReal.ofReal (gaussianToyCondMI σZSq σNSq)
  rw [hfst]
  have hae : (fun y ↦ mutualInfo ((P.map fun ω ↦ (Y ω, (U ω, Z ω))).condKernel y)) =ᵐ[P.map Y]
      fun _ ↦ ENNReal.ofReal (gaussianToyCondMI σZSq σNSq) := by
    filter_upwards [hFibers] with y hy
    rw [hy, mutualInfo_gaussianToyModel (μY y) hZ hN]
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- **Bijection invariance of conditional mutual information (`appendix.tex:471`)**:
for any measurable bijection (deterministic encoder map) $\mu : \alpha \simeq_m \gamma$,
$I(X; Z \mid Y) = I(\mu(X); Z \mid Y)$. -/
theorem condMutualInfoRV_comp_measurableEquiv_left {α β γ δ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : α ≃ᵐ γ) {X : Ω → α} {Y : Ω → β} {Z : Ω → δ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV (e ∘ X) Z Y P = condMutualInfoRV X Z Y P := by
  classical
  have hle₁ : condMutualInfoRV (e ∘ X) Z Y P ≤ condMutualInfoRV X Z Y P :=
    condMutualInfoRV_comp_left_le hX hZ hY
      (f := fun p : α × β ↦ e p.1) (e.measurable.comp measurable_fst)
  have hle₂ : condMutualInfoRV X Z Y P ≤ condMutualInfoRV (e ∘ X) Z Y P := by
    have hcomp := condMutualInfoRV_comp_left_le
      (e.measurable.aemeasurable.comp_aemeasurable hX) hZ hY
      (f := fun p : γ × β ↦ e.symm p.1) (e.symm.measurable.comp measurable_fst)
    have hid : (fun ω ↦ e.symm ((e ∘ X) ω)) = X := by
      ext ω; exact e.symm_apply_apply (X ω)
    simpa [hid] using hcomp
  exact le_antisymm hle₁ hle₂

/-- **Expected within-class total squared distance in the 2D Gaussian toy model** (`appendix.tex`,
Section `sec:app:numerical_example`):
for a class centroid $\mu_y \in \mathbb{R}^2$ and latent representation
$Z = U + \varepsilon$ with $U \sim \mathcal{N}(\mu_y, \sigma_z^2 I_2)$ and independent noise
$\varepsilon \sim \mathcal{N}(0, \sigma_n^2 I_2)$ (so $Z \sim \mathcal{N}(\mu_y, (\sigma_z^2 +
\sigma_n^2) I_2)$),
$$\mathbb{E}\!\left[\sum_{i=1}^2 (Z_i - \mu_{y,i})^2\right] = 2(\sigma_z^2 + \sigma_n^2).$$ -/
theorem gaussianToyTotalVariance (μY : Fin 2 → ℝ) (σZSq σNSq : ℝ≥0) :
    ∫ z : Fin 2 → ℝ, (∑ i : Fin 2, (z i - μY i) ^ 2)
        ∂(gaussianToyEncoderLaw μY (σZSq + σNSq)) =
      2 * ((σZSq : ℝ) + (σNSq : ℝ)) := by
  have hint : ∀ i : Fin 2,
      Integrable (fun z : Fin 2 → ℝ ↦ (z i - μY i) ^ 2)
        (gaussianToyEncoderLaw μY (σZSq + σNSq)) := fun i ↦
    ((integral_eval_sub_sq_gaussianToyEncoderLaw μY (σZSq + σNSq) i).1.sub
      (memLp_const (μY i))).integrable_sq
  simp_rw [Fin.sum_univ_two]
  rw [integral_add (hint 0) (hint 1),
    (integral_eval_sub_sq_gaussianToyEncoderLaw μY (σZSq + σNSq) 0).2,
    (integral_eval_sub_sq_gaussianToyEncoderLaw μY (σZSq + σNSq) 1).2]
  push_cast
  ring

/-- For $\sigma_z^2 > 0$ and $\sigma_n^2 > 0$, $I(X; Z \mid Y) > 0$ in the 2D Gaussian toy model. -/
theorem gaussianToyCondMI_pos {σZSq σNSq : ℝ} (hZ : 0 < σZSq) (hN : 0 < σNSq) :
    0 < gaussianToyCondMI σZSq σNSq := by
  rw [gaussianToyCondMI_def]
  exact Real.log_pos (by linarith [div_pos hZ hN])

/-- For fixed noise variance $\sigma_n^2 > 0$, $I(X; Z \mid Y)$ is strictly increasing in
$\sigma_z^2$. -/
theorem gaussianToyCondMI_strictMono_left {σNSq : ℝ} (hN : 0 < σNSq) :
    StrictMonoOn (fun σZSq ↦ gaussianToyCondMI σZSq σNSq) (Set.Ici 0) := by
  intro x hx y _hxy hlt
  simp only [gaussianToyCondMI_def]
  have hx0 : (0 : ℝ) ≤ x := hx
  have hpos : 0 < 1 + x / σNSq := by
    have : 0 ≤ x / σNSq := div_nonneg hx0 hN.le
    linarith
  exact Real.log_lt_log hpos (by linarith [div_lt_div_of_pos_right hlt hN])

/-- For fixed deterministic spread $\sigma_z^2 > 0$, $I(X; Z \mid Y)$ is strictly decreasing in
the noise variance $\sigma_n^2 > 0$. -/
theorem gaussianToyCondMI_strictAnti_right {σZSq : ℝ} (hZ : 0 < σZSq) :
    StrictAntiOn (fun σNSq ↦ gaussianToyCondMI σZSq σNSq) (Set.Ioi 0) := by
  intro x hx y hy hlt
  simp only [gaussianToyCondMI_def]
  have hx_pos : (0 : ℝ) < x := hx
  have hpos : 0 < 1 + σZSq / y := by
    have : 0 < σZSq / y := div_pos hZ hy
    linarith
  exact Real.log_lt_log hpos (by linarith [div_lt_div_of_pos_left hZ hx_pos hlt])

/-- As the injected noise variance $\sigma_n^2 \to \infty$ (for fixed $\sigma_z^2$),
$I(X; Z \mid Y) \to 0$ (`appendix.tex`, Section `sec:app:numerical_example`). -/
theorem tendsto_gaussianToyCondMI_atTop_right (σZSq : ℝ) :
    Tendsto (fun σNSq : ℝ ↦ gaussianToyCondMI σZSq σNSq) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun σNSq : ℝ ↦ 1 + σZSq / σNSq) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hlog : Tendsto (fun σNSq : ℝ ↦ Real.log (1 + σZSq / σNSq)) atTop (𝓝 (Real.log (1 + 0))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hdiv
  simpa [gaussianToyCondMI_def] using hlog

/-- As the deterministic encoder spread $\sigma_z^2 \to 0^+$ (for fixed $\sigma_n^2 > 0$),
$I(X; Z \mid Y) \to 0$ (`appendix.tex`, Section `sec:app:numerical_example`). -/
theorem tendsto_gaussianToyCondMI_zero_left (σNSq : ℝ) :
    Tendsto (fun σZSq : ℝ ↦ gaussianToyCondMI σZSq σNSq) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun σZSq : ℝ ↦ 1 + σZSq / σNSq) (𝓝[>] 0) (𝓝 (1 + 0 / σNSq)) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const σNSq)
  have hlog : Tendsto (fun σZSq : ℝ ↦ Real.log (1 + σZSq / σNSq))
      (𝓝[>] 0) (𝓝 (Real.log (1 + 0 / σNSq))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hdiv
  simpa [gaussianToyCondMI_def] using hlog

end GaussianToyModel

section RankAndCorrelation

/-- **Range of min-max normalized ranks** (`appendix.tex`, Section `sec:correlation_computation`):
$\tilde{r}_i \in [0, 1]$ for all $i$. -/
theorem minMaxNormalizedRank_mem_Icc {N : ℕ} (r : Fin N → ℝ) (i : Fin N) :
    minMaxNormalizedRank r i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minMaxNormalizedRank_def]
  split_ifs with hN
  · dsimp only
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    set rMin := Finset.univ.inf' hne r
    set rMax := Finset.univ.sup' hne r
    split_ifs with hconst
    · simp
    · have hmin_le : rMin ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
      have hle_max : r i ≤ rMax := Finset.le_sup' r (Finset.mem_univ i)
      have hdiff_pos : 0 < rMax - rMin :=
        lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hconst))
      exact ⟨div_nonneg (sub_nonneg.mpr hmin_le) hdiff_pos.le,
        (div_le_one hdiff_pos).mpr (by linarith)⟩
  · simp

/-- **Range of sample Pearson correlation** (`appendix.tex`, Section `sec:correlation_computation`):
$r(u, v) \in [-1, 1]$ for any vectors $u, v : \mathrm{Fin}\, M \to \mathbb{R}$. -/
theorem samplePearsonCorr_mem_Icc {M : ℕ} (u v : Fin M → ℝ) :
    samplePearsonCorr u v ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (ProbabilityTheory.abs_empiricalCorrelation_le_one u v)

/-- **Self-correlation equals 1**: for any non-constant vector $u$ ($u_i \ne u_j$),
$\mathrm{corr}(u, u) = 1$. -/
theorem samplePearsonCorr_self {M : ℕ} (u : Fin M → ℝ) (hne : ∃ i j : Fin M, u i ≠ u j) :
    samplePearsonCorr u u = 1 :=
  ProbabilityTheory.empiricalCorrelation_self
    ((ProbabilityTheory.sampleVariance_pos_iff u).mpr hne)

/-- **Sign reversal under negation**: $\mathrm{corr}(u, -v) = -\mathrm{corr}(u, v)$. -/
theorem samplePearsonCorr_neg_right {M : ℕ} (u v : Fin M → ℝ) :
    samplePearsonCorr u (-v) = -samplePearsonCorr u v :=
  ProbabilityTheory.empiricalCorrelation_neg_right u v

end RankAndCorrelation

section Witnesses

/-- Non-degenerate joint-hypothesis witness for NC1 clustering (`c = 2`, `d = 2`, distinct
class centroids, nonzero within-class variance) and the 2D Gaussian toy model. -/
theorem exists_nc_and_gaussian_toy_witness :
    ∃ (K : Fin 2 → ℕ) (z : ∀ i : Fin 2, Fin (K i) → EuclideanSpace ℝ (Fin 2))
      (σZSq σNSq : ℝ≥0),
      (∀ i, 0 < K i) ∧
      classMean (K 0) (z 0) ≠ classMean (K 1) (z 1) ∧
      0 < ncStatistic K z ∧
      σZSq ≠ 0 ∧ σNSq ≠ 0 ∧
      0 < gaussianToyCondMI σZSq σNSq := by
  let K : Fin 2 → ℕ := fun _ ↦ 2
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let f0 : EuclideanSpace ℝ (Fin 2) := !₂[10, 0]
  let f1 : EuclideanSpace ℝ (Fin 2) := !₂[12, 0]
  let z : ∀ i : Fin 2, Fin (K i) → EuclideanSpace ℝ (Fin 2) :=
    ![![e0, e1], ![f0, f1]]
  refine ⟨K, z, 1, 1, fun _ ↦ by norm_num, ?_, ?_, one_ne_zero, one_ne_zero, ?_⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [K, z, classMean_def, e0, e1, f0, f1] at h0
    norm_num at h0
  · rw [ncStatistic_def]
    have hfilter : (Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j)) = {1} := by
      ext j; fin_cases j <;> simp
    have hfilter1 : (Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j)) = ∅ := by
      ext j; fin_cases j <;> simp
    rw [Fin.sum_univ_two, hfilter, hfilter1]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hvar0 : 0 < classVariance (K 0) (z 0) := by
      by_contra hle
      push Not at hle
      have h0 : classVariance (K 0) (z 0) = 0 :=
        le_antisymm hle (classVariance_nonneg _)
      rw [classVariance_eq_zero_iff (by norm_num) (z 0)] at h0
      have heq : z 0 0 = z 0 1 := (h0 0).trans (h0 1).symm
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp [z, e0, e1] at hcoord
    have hdist : 0 < ‖classMean (K 0) (z 0) - classMean (K 1) (z 1)‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_))
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp [K, z, classMean_def, e0, e1, f0, f1] at h0
      norm_num at h0
    have hvar1 : 0 ≤ classVariance (K 1) (z 1) := classVariance_nonneg _
    have hcoeff : (0 : ℝ) < (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1))⁻¹ := by norm_num
    exact mul_pos hcoeff (div_pos (by linarith) hdist)
  · exact gaussianToyCondMI_pos zero_lt_one zero_lt_one

end Witnesses

end Papers.arxiv_2606_21593
