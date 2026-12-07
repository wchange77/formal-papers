module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier de Juan, Santiago Mazuelas, "On the
   Optimality of the Median-of-Means Estimator under Adversarial Contamination",
   arXiv:2510.07867 (v1), https://arxiv.org/abs/2510.07867, DOI:
   https://doi.org/10.52202/085713-1138. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07867.Defs
public import Papers.arxiv_2510_07867.HeavyTails
public import Papers.arxiv_2510_07867.LowerBoundsCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Counterexamples to Unguarded Source Formulations (Errata E1–E5)

This module constructs genuine-carrier counterexamples on canonical `Measure ℝ` spaces
(`gaussianReal`, `Measure.dirac`, discrete three-point laws, and `UniformAttackSpace`)
demonstrating the mathematical necessity of corrections E1–E5 documented in
`README.md#formalization-notes` for Xabier de Juan and Santiago Mazuelas, *"On the Optimality
of the Median-of-Means Estimator under Adversarial Contamination"* (`arXiv:2510.07867v1`, NeurIPS
2025); Erratum E6 appears in `Papers/arxiv-2510.07867/CounterexamplesDensity.lean`.

## Main declarations

- `Papers.«arxiv-2510.07867».IsLiteralDef21Contaminated`,
  `Papers.«arxiv-2510.07867».counterexample_def21_r_le_allows_all_corrupted`,
  `Papers.«arxiv-2510.07867».counterexample_def21_r_zero_allows_all_corrupted`,
  `Papers.«arxiv-2510.07867».counterexample_def21_set_inclusion`: Erratum E1 (`paper.tex:94-99`).
- `Papers.«arxiv-2510.07867».counterexample_thm31_literal_alpha_m_of_not_dvd`: Erratum E2
  (`paper.tex:177-184`).
- `Papers.«arxiv-2510.07867».counterexample_lemma_A2_missing_sign_cond`: Erratum E3
  (`apendice.tex:243`).
- `Papers.«arxiv-2510.07867».counterexample_lemma_B1_missing_two_alpha_n_lt_k`,
  `Papers.«arxiv-2510.07867».counterexample_lemma_B1_not_dvd_threshold`: Erratum E4
  (`apendice.tex:340-408`).
- `Papers.«arxiv-2510.07867».counterexample_thm34_p_dependent_alpha_max`: Erratum E5
  (`paper.tex:339-347`).
-/

public section

namespace Papers.arxiv_2510_07867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Shared Product-Space, Block-Family, Exponential, and Atomic-Mixture Helpers -/

private lemma iIndepFun_pi_eval {n : ℕ} (p : Measure ℝ) [IsProbabilityMeasure p] :
    iIndepFun (fun (j : Fin n) (ω : Fin n → ℝ) ↦ ω j) (Measure.pi fun _ : Fin n ↦ p) :=
  iIndepFun_pi fun _ ↦ aemeasurable_id

private lemma hasLaw_pi_eval {n : ℕ} (p : Measure ℝ) [IsProbabilityMeasure p] (j : Fin n) :
    HasLaw (fun ω : Fin n → ℝ ↦ ω j) p (Measure.pi fun _ : Fin n ↦ p) :=
  (measurePreserving_eval (fun _ : Fin n ↦ p) j).hasLaw

private lemma isDisjointBlockFamily_singletons (n : ℕ) [NeZero n] :
    IsDisjointBlockFamily (fun i : Fin n ↦ ({i} : Finset (Fin n))) where
  pairwise_disjoint _ _ hne := Finset.disjoint_singleton.mpr hne
  card_eq _ := by simp [Nat.div_self (NeZero.pos n)]

private lemma isDisjointBlockFamily_singletons_prefix {k n : ℕ} (hkn : k ≤ n) (hm : n / k = 1) :
    IsDisjointBlockFamily (fun i : Fin k ↦ ({⟨i.1, i.2.trans_le hkn⟩} : Finset (Fin n))) where
  pairwise_disjoint _ _ hne := Finset.disjoint_singleton.mpr fun h ↦ hne (Fin.ext (Fin.mk.inj h))
  card_eq _ := by simp [hm]

private lemma isDisjointBlockFamily_chunks {k n : ℕ} :
    let m := n / k
    IsDisjointBlockFamily (fun i : Fin k ↦ Finset.univ.image fun l : Fin m ↦
      ⟨i.1 * m + l.1, (by nlinarith [i.2, l.2] : i.1 * m + l.1 < k * m).trans_le
        (Nat.mul_div_le n k)⟩) := by
  refine ⟨fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_, fun i ↦ ?_⟩
  · rcases Finset.mem_image.mp hj₁ with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨l₂, _, h⟩; have := Fin.mk.inj h
    exact hne (Fin.ext (le_antisymm (by nlinarith [l₁.2, l₂.2]) (by nlinarith [l₁.2, l₂.2])))
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
      Finset.card_univ, Fintype.card_fin]

private lemma blockSampleMean_singleton {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    blockSampleMean ({j} : Finset (Fin n)) x = x j := by
  rw [blockSampleMean_def, Finset.card_singleton, Finset.sum_singleton]; norm_num

private lemma orderStatistic_const {k : ℕ} (r : Fin k) (c : ℝ) :
    TauCeti.orderStatistic r (fun _ : Fin k ↦ c) = c := by rw [TauCeti.orderStatistic_def]

private lemma exp_neg_le_inv_add_one {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (x + 1) := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])

private lemma two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
  rwa [← Real.exp_nat_mul, mul_one] at h

private lemma card_fin_lt {n s : ℕ} (hs : s ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < s).card = s := by
  simpa using Finset.card_bij (fun j _ ↦ j.1)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)

private lemma isAlphaContaminated_prefix {n s : ℕ} {α : ℝ} (hs : s ≤ n) (hsα : (s : ℝ) ≤ α * n)
    (p : Measure ℝ) [IsProbabilityMeasure p] (c : ℝ) :
    IsAlphaContaminated p α (fun j ω ↦ ω j) (fun j ω ↦ if j.1 < s then c else ω j)
      (Measure.pi fun _ : Fin n ↦ p) := by
  refine ⟨iIndepFun_pi_eval p, hasLaw_pi_eval p, fun j ↦ ?_, fun ω ↦ ?_⟩
  · by_cases hj : j.1 < s <;> simp [hj, measurable_const, measurable_pi_apply]
  · rw [isSampleAlphaContaminated_iff_card_ne_le]
    refine (Nat.cast_le.mpr ((Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hnot; simp [hnot] at hj).trans_eq (card_fin_lt hs))).trans hsα

private lemma smul_dirac_integrable (w x : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal w • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma dirac_two_point_integral {w₁ w₂ x₁ x₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂(ENNReal.ofReal w₁ • Measure.dirac x₁ + ENNReal.ofReal w₂ • Measure.dirac x₂) =
      w₁ * f x₁ + w₂ * f x₂ := by
  rw [integral_add_measure (smul_dirac_integrable w₁ x₁ f) (smul_dirac_integrable w₂ x₂ f),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

private noncomputable def symThreePoint (w a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - w) • Measure.dirac 0 +
    ENNReal.ofReal (w / 2) • Measure.dirac (-a) + ENNReal.ofReal (w / 2) • Measure.dirac a

private lemma symThreePoint_props {w a s : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (ha : 0 < a)
    (hvar : w * a ^ 2 = 1) (hs : 2 ≤ s) :
    IsProbabilityMeasure (symThreePoint w a) ∧ MemFiniteMomentClass s (symThreePoint w a) ∧
      distMean (symThreePoint w a) = 0 ∧ distStdDev (symThreePoint w a) = 1 ∧
      (symThreePoint w a).real ({a} : Set ℝ) = w / 2 ∧
      (symThreePoint w a).real ({0} : Set ℝ)ᶜ = w := by
  classical
  have hw1' : 0 ≤ 1 - w := sub_nonneg.mpr hw1; have hw2' : 0 ≤ w / 2 := (half_pos hw0).le
  have hprob : IsProbabilityMeasure (symThreePoint w a) := ⟨by
    simp only [symThreePoint, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hw1' hw2', ← ENNReal.ofReal_add (add_nonneg hw1' hw2') hw2',
      show (1 - w) + w / 2 + w / 2 = 1 by ring, ENNReal.ofReal_one]⟩
  have hint (f : ℝ → ℝ) : Integrable f (symThreePoint w a) ∧
      ∫ x : ℝ, f x ∂symThreePoint w a = (1 - w) * f 0 + (w / 2) * f (-a) + (w / 2) * f a := by
    have hi01 :=
      (smul_dirac_integrable (1 - w) 0 f).add_measure (smul_dirac_integrable (w / 2) (-a) f)
    refine ⟨hi01.add_measure (smul_dirac_integrable (w / 2) a f), ?_⟩
    rw [symThreePoint, integral_add_measure hi01 (smul_dirac_integrable (w / 2) a f),
      dirac_two_point_integral hw1' hw2', integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal hw2']
  have hmems : MemFiniteMomentClass s (symThreePoint w a) := ⟨hprob, by linarith, (hint _).1⟩
  have hmean : distMean (symThreePoint w a) = 0 := by rw [distMean_def, (hint fun x ↦ x).2]; ring
  have hstd : distStdDev (symThreePoint w a) = 1 := by
    rw [distStdDev_def, variance_eq_integral (hmems.memLp_two_of_two_le hs).aemeasurable]
    change Real.sqrt (∫ x : ℝ, (x - ∫ y : ℝ, y ∂symThreePoint w a) ^ 2 ∂symThreePoint w a) = 1
    rw [← distMean_def, hmean, (hint _).2]; simp only [sub_zero]
    rw [show (1 - w) * 0 ^ 2 + w / 2 * (-a) ^ 2 + w / 2 * a ^ 2 = w * a ^ 2 by ring, hvar,
      Real.sqrt_one]
  have hreal {t : Set ℝ} (ht : MeasurableSet t) : (symThreePoint w a).real t =
      (if (0 : ℝ) ∈ t then 1 - w else 0) + (if -a ∈ t then w / 2 else 0) +
        (if a ∈ t then w / 2 else 0) := by
    have hnt (u x : ℝ) : (ENNReal.ofReal u • Measure.dirac x) t ≠ ⊤ := by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [symThreePoint, measureReal_def, add_apply, add_apply,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hnt _ _, hnt _ _⟩) (hnt _ _),
      ENNReal.toReal_add (hnt _ _) (hnt _ _)]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero, apply_ite ENNReal.toReal, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal hw1', ENNReal.toReal_ofReal hw2']
  refine ⟨hprob, hmems, hmean, hstd, ?_, ?_⟩
  · rw [hreal (measurableSet_singleton a)]; simp [ha.ne, show -a ≠ a by linarith]
  · rw [hreal (measurableSet_singleton 0).compl]; simp [ha.ne', neg_ne_zero.mpr ha.ne']

/-! ### Erratum E1: Literal Definition 2.1 (`paper.tex:94-99`) -/

/-- Literal formalization of Definition 2.1 (`\label{eq:contaminacion}`, `paper.tex:94-99`):
`r ≤ (1 - α) * n` together with set inclusion `{X_{i_1}, ..., X_{i_r}} ⊆ {X_1^*, ..., X_n^*}`
rather than coordinatewise equality `X j ω = Xstar j ω` on at least `(1 - α) * n` indices. -/
def IsLiteralDef21Contaminated {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (p : Measure ℝ) (α : ℝ) (Xstar X : Fin n → Ω → ℝ) (P : Measure Ω) : Prop :=
  iIndepFun Xstar P ∧ (∀ j : Fin n, HasLaw (Xstar j) p P) ∧ (∀ j : Fin n, Measurable (X j)) ∧
    ∀ ω : Ω, ∃ r : ℕ, (r : ℝ) ≤ (1 - α) * (n : ℝ) ∧
      ∃ idx : Fin r → Fin n, StrictMono idx ∧ ∀ l : Fin r, ∃ j : Fin n, X (idx l) ω = Xstar j ω

/-- Definitional unfolding lemma for `IsLiteralDef21Contaminated`. -/
lemma isLiteralDef21Contaminated_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (p : Measure ℝ) (α : ℝ) (Xstar X : Fin n → Ω → ℝ) (P : Measure Ω) :
    IsLiteralDef21Contaminated p α Xstar X P =
      (iIndepFun Xstar P ∧ (∀ j : Fin n, HasLaw (Xstar j) p P) ∧ (∀ j : Fin n, Measurable (X j)) ∧
        ∀ ω : Ω, ∃ r : ℕ, (r : ℝ) ≤ (1 - α) * (n : ℝ) ∧
          ∃ idx : Fin r → Fin n, StrictMono idx ∧
            ∀ l : Fin r, ∃ j : Fin n, X (idx l) ω = Xstar j ω) := by rfl

/-- Erratum E1 (`r = 1 ≤ (1 - α) n`): on `p = gaussianReal 0 1`, `α = 1 / 4`, `n = k = 4`,
setting `X 0 ω = Xstar 0 ω` and `X j ω = 10^6` for `j ≠ 0` satisfies
`IsLiteralDef21Contaminated`, yet `medianOfMeans blocks (X · ω) > 10^5` everywhere. -/
theorem counterexample_def21_r_le_allows_all_corrupted :
    let p : Measure ℝ := gaussianReal 0 1; let α : ℝ := 1 / 4; let n : ℕ := 4; let k : ℕ := 4
    let blocks : Fin k → Finset (Fin n) := fun i ↦ {i}
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ p
    let Xstar : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ ω j
    let X : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ if j = 0 then ω 0 else (10 ^ 6 : ℝ)
    IsProbabilityMeasure P ∧ IsDisjointBlockFamily blocks ∧
      (2 : ℝ) * α * (n : ℝ) < (k : ℝ) ∧ k ≤ n ∧ IsLiteralDef21Contaminated p α Xstar X P ∧
      (∀ ω : Fin n → ℝ, (10 ^ 5 : ℝ) < medianOfMeans blocks (X · ω)) ∧
      P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ (10 ^ 5 : ℝ)} = 0 := by
  intro p α n k blocks P Xstar X
  have hprobP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hmom_gt (ω : Fin n → ℝ) : (10 ^ 5 : ℝ) < medianOfMeans blocks (X · ω) := by
    rw [medianOfMeans_def]; by_contra hle; push Not at hle
    rw [TauCeti.orderStatistic_le_iff, val_momMedianIndex] at hle
    have hsub : (Finset.univ.filter fun i : Fin k ↦
        blockSampleMean (blocks i) (X · ω) ≤ (10 ^ 5 : ℝ)) ⊆ ({0} : Finset (Fin k)) := by
      intro i hi; by_contra hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blocks, blockSampleMean_singleton,
        X, Finset.mem_singleton.not.mp hne, ↓reduceIte] at hi
      norm_num at hi
    have hcard := hle.trans_le ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0))
    dsimp [k] at hcard; omega
  have hemp :
      {ω : Fin n → ℝ | |medianOfMeans blocks (X · ω) - distMean p| ≤ (10 ^ 5 : ℝ)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      show distMean p = 0 by simp [p, distMean_def], sub_zero]
    exact (hmom_gt ω).trans_le (le_abs_self _)
  exact ⟨hprobP, isDisjointBlockFamily_singletons 4, by norm_num [α, n, k], by norm_num [k, n],
    ⟨iIndepFun_pi_eval p, hasLaw_pi_eval p, fun j ↦ by
      by_cases hj : j = 0 <;> simp [X, hj, measurable_pi_apply, measurable_const],
      fun _ ↦ ⟨1, by norm_num [α, n], fun _ ↦ 0, fun _ _ h ↦ by omega, fun _ ↦ ⟨0, rfl⟩⟩⟩,
    hmom_gt, by simp [hemp]⟩

/-- Erratum E1 (`r = 0 ≤ (1 - α) n`): with `r = 0`, setting every coordinate `X j ω = 10^6`
satisfies `IsLiteralDef21Contaminated` while `medianOfMeans blocks (X · ω) = 10^6` everywhere. -/
theorem counterexample_def21_r_zero_allows_all_corrupted :
    let p : Measure ℝ := gaussianReal 0 1; let α : ℝ := 1 / 4; let n : ℕ := 4; let k : ℕ := 4
    let blocks : Fin k → Finset (Fin n) := fun i ↦ {i}
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ p
    let Xstar : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ ω j
    let X : Fin n → (Fin n → ℝ) → ℝ := fun _ _ ↦ (10 ^ 6 : ℝ)
    IsProbabilityMeasure P ∧ IsDisjointBlockFamily blocks ∧
      IsLiteralDef21Contaminated p α Xstar X P ∧
      P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ (10 ^ 5 : ℝ)} = 0 := by
  intro p α n k blocks P Xstar X
  have hprobP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hemp :
      {ω : Fin n → ℝ | |medianOfMeans blocks (X · ω) - distMean p| ≤ (10 ^ 5 : ℝ)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      show distMean p = 0 by simp [p, distMean_def], sub_zero]
    rw [medianOfMeans_def, show (fun i : Fin k ↦ blockSampleMean (blocks i) (X · ω)) =
      fun _ ↦ (10 ^ 6 : ℝ) by ext i; simp [blocks, blockSampleMean_singleton, X],
      orderStatistic_const]
    exact (by norm_num : (10 ^ 5 : ℝ) < 10 ^ 6).trans_le (le_abs_self _)
  exact ⟨hprobP, isDisjointBlockFamily_singletons 4,
    ⟨iIndepFun_pi_eval p, hasLaw_pi_eval p, fun _ ↦ measurable_const, fun _ ↦
      ⟨0, by norm_num [α, n], Fin.elim0, fun a ↦ Fin.elim0 a, fun l ↦ Fin.elim0 l⟩⟩,
    by simp [hemp]⟩

private lemma gaussianReal_zero_one_real_Icc_le_half_width {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) ≤ (b - a) / 2 := by
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hab
    Set.Ioo_subset_Icc_self Set.Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hderiv (x : ℝ) := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1) hlt (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hderiv x)
    have hpdf : gaussianPDFReal 0 1 ξ ≤ 1 / 2 := by
      have hd := congrFun (gaussianPDFReal_def 0 1) ξ
      simp only [NNReal.coe_one, mul_one, sub_zero] at hd
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num)
          ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three]))
      rw [hd]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
        (by positivity)).trans (by linarith)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hsl; nlinarith [sub_pos.mpr hlt]

/-- Erratum E1 (set-inclusion flaw): even after repairing `r ≤ (1 - α) * n` to
`(1 - α) * n ≤ r` (`r = n = 10000`), set inclusion `{X_{i_1}, ..., X_{i_r}} ⊆ {X_1^*, ..., X_n^*}`
allows `X j ω = Xstar 0 ω`, collapsing `medianOfMeans` to `Xstar 0 ~ N(0, 1)` and violating
Theorem 3.1's `1 - δ = 0.99` concentration bound at `α = δ = 1 / 100`. -/
theorem counterexample_def21_set_inclusion :
    let p : Measure ℝ := gaussianReal 0 1; let α : ℝ := 1 / 100; let n : ℕ := 10000
    let k : ℕ := 10000; let δ : ℝ := 1 / 100; let blocks : Fin k → Finset (Fin n) := fun i ↦ {i}
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ p
    let Xstar : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ ω j
    let X : Fin n → (Fin n → ℝ) → ℝ := fun _ ω ↦ ω 0
    IsProbabilityMeasure P ∧ IsDisjointBlockFamily blocks ∧
      (2 : ℝ) * α * (n : ℝ) < (k : ℝ) ∧ k ≤ n ∧
      2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) < δ ∧ δ ≤ 1 ∧
      IsLiteralDef21Contaminated p α Xstar X P ∧
      (∀ ω : Fin n → ℝ, ∃ r : ℕ, (1 - α) * (n : ℝ) ≤ (r : ℝ) ∧
        ∃ idx : Fin r → Fin n, StrictMono idx ∧
          ∀ l : Fin r, ∃ j : Fin n, X (idx l) ω = Xstar j ω) ∧
      (∀ ω : Fin n → ℝ, medianOfMeans blocks (X · ω) = Xstar 0 ω) ∧
      P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ (1 / 10 : ℝ)} ≤ 1 / 10 ∧
      ¬ (1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ (1 / 10 : ℝ)}) := by
  intro p α n k δ blocks P Xstar X
  have hprobP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hexp_lt : 2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) < δ := by
    rw [show -2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2 = -(4802 : ℝ) by norm_num [α, n, k]]
    dsimp [δ]; linarith [exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 4802)]
  have hmom_eq (ω : Fin n → ℝ) : medianOfMeans blocks (X · ω) = Xstar 0 ω := by
    rw [medianOfMeans_def, show (fun i : Fin k ↦ blockSampleMean (blocks i) (X · ω)) =
      fun _ ↦ Xstar 0 ω by ext i; simp [blocks, blockSampleMean_singleton, X, Xstar],
      orderStatistic_const]
  have hprob_le :
      P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ (1 / 10 : ℝ)} ≤ 1 / 10 := by
    have hset : {ω : Fin n → ℝ | |medianOfMeans blocks (X · ω) - distMean p| ≤ (1 / 10 : ℝ)} =
        (fun ω : Fin n → ℝ ↦ ω 0) ⁻¹' Set.Icc (-1 / 10 : ℝ) (1 / 10) := by
      ext ω; simp only [Set.mem_ofPred_eq, hmom_eq ω,
        show distMean p = 0 by simp [p, distMean_def], sub_zero, Set.mem_preimage, Set.mem_Icc,
        abs_le, Xstar]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset, measureReal_def, (measurePreserving_eval (fun _ : Fin n ↦ p) 0).measure_preimage
      measurableSet_Icc.nullMeasurableSet, ← measureReal_def]
    exact (gaussianReal_zero_one_real_Icc_le_half_width (by norm_num)).trans (by norm_num)
  exact ⟨hprobP, isDisjointBlockFamily_singletons 10000, by norm_num [α, n, k],
    by norm_num [k, n], hexp_lt, by norm_num [δ],
    ⟨iIndepFun_pi_eval p, hasLaw_pi_eval p, fun _ ↦ measurable_pi_apply 0, fun _ ↦
      ⟨9900, by norm_num [α, n], Fin.castLE (by omega), fun _ _ h ↦ h, fun _ ↦ ⟨0, rfl⟩⟩⟩,
    fun _ ↦ ⟨10000, by norm_num [α, n], id, fun _ _ h ↦ h, fun _ ↦ ⟨0, rfl⟩⟩,
    hmom_eq, hprob_le, by dsimp [δ]; linarith⟩

/-! ### Erratum E2: Theorem 3.1 Literal `α * m` vs `α * n / k` When `k ∤ n` -/

/-- Erratum E2 (`paper.tex:177-184`, Theorem 3.1): when `k ∤ n`, replacing `α * n / k` by
`α * (n / k : ℕ)` in Theorem 3.1 fails. With `n = 199`, `k = 100` (`m = 1`), `α = 49 / 199`,
`δ = 1 / 5`, `p = (9/10) δ_{-1} + (1/10) δ_9`, and blocks `0..48` shifted to `1000`, the literal
quantile bound is `1`, whereas `P(|MoM - μ_p| ≤ 1) ≤ 6 * (9/10)^50 < 4/5 = 1 - δ`. -/
theorem counterexample_thm31_literal_alpha_m_of_not_dvd :
    let n : ℕ := 199; let k : ℕ := 100; let α : ℝ := 49 / 199; let δ : ℝ := 1 / 5
    let p : Measure ℝ := ENNReal.ofReal (9 / 10) • Measure.dirac (-1) +
      ENNReal.ofReal (1 / 10) • Measure.dirac 9
    let blocks : Fin k → Finset (Fin n) := fun i ↦ {⟨i.1, by omega⟩}
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ p
    let Xstar : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ ω j
    let X : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ if j.1 < 49 then (1000 : ℝ) else ω j
    let q_hi : ℝ := 1 / 2 + Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * ((n / k : ℕ) : ℝ)
    let q_lo : ℝ := 1 / 2 - Real.sqrt (Real.log (2 / δ) / (2 * k)) - α * ((n / k : ℕ) : ℝ)
    IsProbabilityMeasure p ∧ Integrable (id : ℝ → ℝ) p ∧ distMean p = 0 ∧
      IsProbabilityMeasure P ∧ IsDisjointBlockFamily blocks ∧ ¬ (k ∣ n) ∧
      (2 : ℝ) * α * (n : ℝ) < (k : ℝ) ∧ k ≤ n ∧
      2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * ((n / k : ℕ) : ℝ)) ^ 2) < δ ∧ δ ≤ 1 ∧
      IsAlphaContaminated p α Xstar X P ∧
      max (centeredMeanQuantile p (n / k) q_hi) (-centeredMeanQuantile p (n / k) q_lo) = 1 ∧
      P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ 1} ≤ 6 * (9 / 10 : ℝ) ^ 50 ∧
      ¬ (1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
        max (centeredMeanQuantile p (n / k) q_hi) (-centeredMeanQuantile p (n / k) q_lo)}) := by
  intro n k α δ p blocks P Xstar X q_hi q_lo
  classical
  have hprob_p : IsProbabilityMeasure p := ⟨by
    simp only [p, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, ENNReal.ofReal_one]⟩
  have hmean_p : distMean p = 0 := by
    rw [distMean_def, dirac_two_point_integral (by norm_num) (by norm_num)]; norm_num
  have hprobP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hsqrt_lt : Real.sqrt (Real.log (2 / δ) / (2 * k)) < 13 / 100 := by
    have hlog10 : Real.log (2 / δ) < 3 := by
      rw [show 2 / δ = (10 : ℝ) by norm_num [δ], Real.log_lt_iff_lt_exp (by norm_num)]
      have hp : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith only [hp]
    rw [Real.sqrt_lt' (by norm_num)]
    have : Real.log (2 / δ) / (2 * (k : ℝ)) < 3 / 200 := by norm_num [k]; linarith only [hlog10]
    linarith only [this, show (3 / 200 : ℝ) < (13 / 100) ^ 2 by norm_num]
  have hm1_nat : n / k = 1 := by norm_num [n, k]
  have hcdf_p (x : ℝ) : cdf p x = if x < -1 then 0 else if x < 9 then 9 / 10 else 1 := by
    rw [cdf_eq_real, measureReal_def]; dsimp [p]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h1 : (-1 : ℝ) ≤ x <;> by_cases h9 : (9 : ℝ) ≤ x <;>
      simp [h1, h9, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 10)] <;>
      split_ifs <;> linarith
  have hquant_eq (q : ℝ) (hq : q ∈ Set.Ioc (0 : ℝ) (9 / 10)) :
      centeredMeanQuantile p (n / k) q = -1 := by
    rw [centeredMeanQuantile_eq_sInf, centeredMeanCdf_def, hm1_nat, centeredMeanLaw_def, hmean_p,
      show centeredBlockAvg 1 0 = fun y : Fin 1 → ℝ ↦ y 0 by ext y; simp [centeredBlockAvg_def],
      (measurePreserving_eval (fun _ : Fin 1 ↦ p) 0).map_eq]
    have hset : {x : ℝ | q ≤ cdf p x} = Set.Ici (-1 : ℝ) := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_Ici, hcdf_p x]; split_ifs with h1 h9
      · exact iff_of_false (not_le.mpr hq.1) (not_le.mpr h1)
      · exact iff_of_true hq.2 (not_lt.mp h1)
      · exact iff_of_true (by linarith [hq.2]) (by linarith [not_lt.mp h9])
    rw [hset, csInf_Ici]
  have hrhs_eq :
      max (centeredMeanQuantile p (n / k) q_hi) (-centeredMeanQuantile p (n / k) q_lo) = 1 := by
    have hαm : α * ((n / k : ℕ) : ℝ) < 1 / 4 := by rw [hm1_nat]; norm_num [α]
    have hnn1 : 0 ≤ Real.sqrt (Real.log (2 / δ) / (2 * (k : ℝ))) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ α * ((n / k : ℕ) : ℝ) := by positivity
    rw [hquant_eq q_hi ⟨by dsimp [q_hi]; linarith, by dsimp [q_hi]; linarith⟩,
      hquant_eq q_lo ⟨by dsimp [q_lo]; linarith, by dsimp [q_lo]; linarith⟩]; norm_num
  have hprob_le :
      P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ 1} ≤ 6 * (9 / 10 : ℝ) ^ 50 := by
    let I : Fin 51 → Fin n := fun t ↦ ⟨49 + t.1, by omega⟩
    let Ik : Fin 51 → Fin k := fun t ↦ ⟨49 + t.1, by omega⟩
    have hI : Function.Injective I := fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
    have hIk : Function.Injective Ik := fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
    let p₀ : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
    let ind : Fin 51 → (Fin n → ℝ) → ℕ := fun t ω ↦ if ω (I t) ≤ 1 then 1 else 0
    have hind_law (t : Fin 51) : HasLaw (ind t) Ber((1 : ℕ), 0, p₀) P := by
      have h1 := hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := p)
        (s := Set.Iic (1 : ℝ)) measurableSet_Iic.nullMeasurableSet
      rw [show (⟨p.real (Set.Iic (1 : ℝ)), by simp⟩ : unitInterval) = p₀ from
        Subtype.ext (by dsimp; rw [← cdf_eq_real, hcdf_p 1]; norm_num)] at h1
      refine (h1.comp (hasLaw_pi_eval p (I t))).congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp [Function.comp_def, ind]; by_cases h : ω (I t) ≤ 1 <;> simp [Set.indicator, h]
    have hsum_law : HasLaw (fun ω : Fin n → ℝ ↦ ∑ t : Fin 51, ind t ω) Bin(51, p₀) P := by
      have h := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
        (X := ind)
        (((iIndepFun_pi_eval p).precomp hI).comp
          (fun _ x ↦ if x ≤ (1 : ℝ) then (1 : ℕ) else 0)
          (fun _ ↦ Measurable.ite measurableSet_Iic measurable_const measurable_const))
        hind_law
      rwa [Fintype.card_fin] at h
    have hsub_ev : {ω : Fin n → ℝ | |medianOfMeans blocks (X · ω) - distMean p| ≤ 1} ⊆
        (fun ω : Fin n → ℝ ↦ ∑ t : Fin 51, ind t ω) ⁻¹' ({50, 51} : Set ℕ) := by
      intro ω hω; simp only [Set.mem_ofPred_eq, hmean_p, sub_zero, abs_le] at hω
      have hmom_le := hω.2
      rw [medianOfMeans_def, TauCeti.orderStatistic_le_iff, val_momMedianIndex] at hmom_le
      have hmap_sub : (Finset.univ.filter fun i : Fin k ↦
          blockSampleMean (blocks i) (X · ω) ≤ 1) ⊆
          (Finset.univ.filter fun t : Fin 51 ↦ ω (I t) ≤ 1).map ⟨Ik, hIk⟩ := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, blocks,
          blockSampleMean_singleton, X] at hi
        by_cases h49 : i.1 < 49
        · simp only [h49, ↓reduceIte] at hi; norm_num at hi
        · simp only [h49, ↓reduceIte] at hi
          refine Finset.mem_map.mpr ⟨⟨i.1 - 49, by omega⟩, ?_, Fin.ext (by dsimp [Ik]; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [show I ⟨i.1 - 49, by omega⟩ = ⟨i.1, by omega⟩ from Fin.ext (by dsimp [I]; omega)]
      have hcard_ge : 50 ≤ (Finset.univ.filter fun t : Fin 51 ↦ ω (I t) ≤ 1).card :=
        (by simpa [k] using hmom_le : 49 < _).trans_le
          ((Finset.card_le_card hmap_sub).trans_eq (Finset.card_map _))
      have hcard_le : (Finset.univ.filter fun t : Fin 51 ↦ ω (I t) ≤ 1).card ≤ 51 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 51)
      have hsum_eq : ∑ t : Fin 51, ind t ω =
          (Finset.univ.filter fun t : Fin 51 ↦ ω (I t) ≤ 1).card := by rw [Finset.card_filter]
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, hsum_eq]; omega
    have hm_sum : Measurable (fun ω : Fin n → ℝ ↦ ∑ t : Fin 51, ind t ω) :=
      Finset.measurable_sum Finset.univ fun t _ ↦ Measurable.ite
        (measurableSet_le (measurable_pi_apply (I t)) measurable_const)
        measurable_const measurable_const
    refine (measureReal_mono hsub_ev).trans ?_
    rw [← map_measureReal_apply hm_sum MeasurableSet.of_discrete, hsum_law.map_eq,
      show ({50, 51} : Set ℕ) = ({50} : Set ℕ) ∪ {51} from rfl,
      measureReal_union (Set.disjoint_singleton.mpr (by omega)) MeasurableSet.of_discrete,
      binomial_real_singleton, binomial_real_singleton]
    dsimp [p₀]; norm_num
  have hexp_lt : 2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * ((n / k : ℕ) : ℝ)) ^ 2) < δ := by
    have harg : -2 * (k : ℝ) * (1 / 2 - α * ((n / k : ℕ) : ℝ)) ^ 2 ≤ -12 := by
      rw [hm1_nat, Nat.cast_one]; norm_num [k, α]
    have hinv := (Real.exp_le_exp.mpr harg).trans (exp_neg_le_inv_add_one (by norm_num))
    dsimp [δ]; linarith only [hinv]
  refine ⟨hprob_p, (smul_dirac_integrable _ _ id).add_measure (smul_dirac_integrable _ _ id),
    hmean_p, hprobP, isDisjointBlockFamily_singletons_prefix (by decide) (by decide), by decide,
    by norm_num [α, n, k], by norm_num [k, n], hexp_lt, by norm_num [δ],
    isAlphaContaminated_prefix (by omega) (by norm_num [α, n]) p 1000, hrhs_eq, hprob_le, ?_⟩
  rw [hrhs_eq]; exact not_le.mpr (hprob_le.trans_lt (by norm_num [δ]))

/-! ### Erratum E3: Lemma A.2 Missing Sign Condition (`apendice.tex:243`) -/

private lemma normalApproxGap_le_one (p : Measure ℝ) (m : ℕ) :
    normalApproxGap p m ≤ 1 := by
  rw [normalApproxGap_le_iff]; intro t; rw [centeredMeanCdf_def, stdNormalCdf_def, abs_le]
  constructor <;> linarith [cdf_nonneg (centeredMeanLaw p m) (distStdDev p * t / Real.sqrt m),
    cdf_le_one (centeredMeanLaw p m) (distStdDev p * t / Real.sqrt m),
    cdf_nonneg (gaussianReal 0 1) t, cdf_le_one (gaussianReal 0 1) t]

private lemma pi_hoeffding_eq_prob_le {n N : ℕ} (hN : 1 ≤ N) {p : Measure ℝ}
    [IsProbabilityMeasure p] {I : Fin N → Fin n} (hI : Function.Injective I)
    {a ε : ℝ} (hε0 : 0 < ε) (hpa : p.real ({a} : Set ℝ) = ε) :
    (Measure.pi fun _ : Fin n ↦ p).real {ω : Fin n → ℝ | (N : ℝ) * ε / 2 ≤
      (N : ℝ) * ε - ((Finset.univ.filter fun l : Fin N ↦ ω (I l) = a).card : ℝ)} ≤
      Real.exp (-((N : ℝ) * ε ^ 2 / 2)) := by
  let P := Measure.pi fun _ : Fin n ↦ p; let g : ℝ → ℝ := fun x ↦ ε - if x = a then 1 else 0
  have hg_meas : Measurable g := measurable_const.sub (Measurable.ite
    (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const)
  let W : Fin N → (Fin n → ℝ) → ℝ := fun l ω ↦ g (ω (I l))
  have hsub_W (l : Fin N) (_ : l ∈ (Finset.univ : Finset (Fin N))) :
      HasSubgaussianMGF (W l) (1 / 4 : ℝ≥0) P := by
    have hmean_g : P[g ∘ (fun ω : Fin n → ℝ ↦ ω (I l))] = 0 := by
      rw [(hasLaw_pi_eval p (I l)).integral_comp hg_meas.aestronglyMeasurable,
        show g = fun x : ℝ ↦ ε - ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x by
          ext x; by_cases hx : x = a <;> simp [g, Set.indicator, hx],
        integral_sub (integrable_const ε) ((integrable_const (1 : ℝ)).indicator
          (measurableSet_singleton a)), integral_const, probReal_univ, one_smul,
        integral_indicator (measurableSet_singleton a), setIntegral_const, smul_eq_mul, mul_one,
        hpa, sub_self]
    have hsub := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := g ∘ (fun ω : Fin n → ℝ ↦ ω (I l)))
      (a := ε - 1) (b := ε) (hg_meas.comp (measurable_pi_apply (I l))).aemeasurable
      (Eventually.of_forall fun ω ↦ by dsimp [g]; split_ifs <;> constructor <;> linarith)
    rw [show ((‖ε - (ε - 1)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) from Subtype.ext (by norm_num),
      hmean_g] at hsub; simp only [sub_zero] at hsub; exact hsub
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (((iIndepFun_pi_eval p).precomp hI).comp (fun _ ↦ g) (fun _ ↦ hg_meas)) hsub_W
    (ε := (N : ℝ) * ε / 2) (by positivity)
  have hsum_eq (ω : Fin n → ℝ) : ∑ l : Fin N, W l ω =
      (N : ℝ) * ε - ((Finset.univ.filter fun l : Fin N ↦ ω (I l) = a).card : ℝ) := by
    simp only [W, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.card_filter, Nat.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> norm_num
  simp_rw [← hsum_eq]; refine hhoeff.trans_eq ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  congr 1; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  field_simp [hNpos.ne']; ring

/-- Erratum E3 (`apendice.tex:243`, Lemma A.2): without `α * n / k + g(m) < 1 / 3`, the literal
condition `δ > 2 * exp (-2 * k * (1/3 - α m - g(m))^2)` allows `α m + g(m) > 1 / 3`, under which
NO universal constant `C > 0` can satisfy the conclusion of Lemma A.2. -/
theorem counterexample_lemma_A2_missing_sign_cond :
    ∀ C : ℝ, 0 < C →
      ∃ (n k : ℕ) (_ : NeZero k) (α δ : ℝ) (p : Measure ℝ)
        (blocks : Fin k → Finset (Fin n)) (Ω : Type) (_ : MeasurableSpace Ω)
        (P : Measure Ω) (Xstar X : Fin n → Ω → ℝ),
        IsProbabilityMeasure p ∧ MemFiniteMomentClass 2 p ∧
        distMean p = 0 ∧ distStdDev p = 1 ∧
        IsProbabilityMeasure P ∧ IsDisjointBlockFamily blocks ∧
        (2 : ℝ) * α * (n : ℝ) < (k : ℝ) ∧ k ≤ n ∧
        2 * Real.exp (-2 * (k : ℝ) * (1 / 3 - α * ((n / k : ℕ) : ℝ) -
          normalApproxGap p (n / k)) ^ 2) < δ ∧ δ ≤ 1 ∧
        IsAlphaContaminated p α Xstar X P ∧
        ¬ (1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
          C * distStdDev p * (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) +
            α * Real.sqrt ((n / k : ℕ) : ℝ) +
            normalApproxGap p (n / k) / Real.sqrt ((n / k : ℕ) : ℝ))}) := by
  intro C hC
  let ε : ℝ := 1 / (16 * (C + 1) ^ 2); have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  let a : ℝ := 2 * Real.sqrt 2 * (C + 1); have ha_pos : 0 < a := by dsimp [a]; positivity
  have h2εa2 : (2 * ε) * a ^ 2 = 1 := by
    dsimp [ε, a]; field_simp [(by positivity : (C + 1) ≠ 0)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let p : Measure ℝ := symThreePoint (2 * ε) a
  obtain ⟨hprob_p, hmem2, hmean_p, hstd_p, hpa_raw, _⟩ :=
    symThreePoint_props (by positivity) (by linarith) ha_pos h2εa2 le_rfl
  have hpa : p.real ({a} : Set ℝ) = ε := by simpa [p] using hpa_raw.trans (by ring)
  let α : ℝ := 1 / 2 - ε / 8; let δ : ℝ := 1 / 10
  obtain ⟨n, hn_ge_real⟩ : ∃ n : ℕ, 20 / ε ^ 2 ≤ (n : ℝ) := ⟨⌈20 / ε ^ 2⌉₊, Nat.le_ceil _⟩
  have hnε2 : 20 ≤ (n : ℝ) * ε ^ 2 := (div_le_iff₀ (pow_pos hε_pos 2)).mp hn_ge_real
  have hnε : 320 ≤ (n : ℝ) * ε := by
    have h1 := mul_le_mul_of_nonneg_left hε_le (by positivity : 0 ≤ (n : ℝ) * ε)
    linarith only [hnε2, h1, show (n : ℝ) * ε ^ 2 = ((n : ℝ) * ε) * ε by ring]
  have hn_ge_320 : 320 ≤ n := by
    have h1 := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg n)
    exact_mod_cast (by linarith only [hnε, h1] : (320 : ℝ) ≤ (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have : NeZero n := ⟨by omega⟩; let s : ℕ := ⌊α * (n : ℝ)⌋₊
  have hs_le_αn : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by dsimp [α]; nlinarith)
  have hs_lt_half : (s : ℝ) ≤ (n : ℝ) / 2 - 40 := by
    have : α * (n : ℝ) = (n : ℝ) / 2 - (n : ℝ) * ε / 8 := by dsimp [α]; ring
    linarith only [hs_le_αn, this, hnε]
  have hs_le_n : s ≤ n := by exact_mod_cast (by linarith only [hs_lt_half, hn_pos] : (s : ℝ) ≤ n)
  have h2s_le_n : 2 * s + 80 ≤ n := by
    exact_mod_cast (by linarith only [hs_lt_half] : 2 * (s : ℝ) + 80 ≤ (n : ℝ))
  let N : ℕ := n - s
  have hN_ge_half : (n : ℝ) / 2 ≤ (N : ℝ) := by
    rw [show (N : ℝ) = (n : ℝ) - (s : ℝ) from Nat.cast_sub hs_le_n]; linarith only [hs_lt_half]
  have hN_pos : 1 ≤ N := by dsimp [N]; omega
  let blocks : Fin n → Finset (Fin n) := fun i ↦ {i}
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ p
  let Xstar : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ ω j
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ if j.1 < s then a + 1 else ω j
  have hprobP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have h2αn : (2 : ℝ) * α * (n : ℝ) < (n : ℝ) := by
    have : 2 * α * (n : ℝ) = (n : ℝ) - (n : ℝ) * ε / 4 := by dsimp [α]; ring
    linarith only [this, hnε]
  have hm1 : n / n = 1 := Nat.div_self (by omega)
  have hexp_lt : 2 * Real.exp (-2 * (n : ℝ) * (1 / 3 - α * ((n / n : ℕ) : ℝ) -
      normalApproxGap p (n / n)) ^ 2) < δ := by
    rw [hm1, Nat.cast_one, mul_one]
    have hdiff_le : 1 / 3 - α - normalApproxGap p 1 ≤ -(1 / 8 : ℝ) := by
      dsimp [α]; linarith only [hε_le, normalApproxGap_nonneg p 1]
    have hsq_ge : (1 / 64 : ℝ) ≤ (1 / 3 - α - normalApproxGap p 1) ^ 2 := by
      nlinarith only [hdiff_le]
    have harg_ge : -2 * (n : ℝ) * (1 / 3 - α - normalApproxGap p 1) ^ 2 ≤ -10 := by
      have hn320 : (320 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_320
      nlinarith only [hn320, hsq_ge]
    have hexp10 : (1024 : ℝ) ≤ Real.exp 10 := by
      have h := two_pow_le_exp 10; norm_num at h ⊢; exact h
    have hinv : Real.exp (-2 * (n : ℝ) * (1 / 3 - α - normalApproxGap p 1) ^ 2) ≤ 1 / 1024 :=
      (Real.exp_le_exp.mpr harg_ge).trans (by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp10)
    dsimp [δ]; linarith only [hinv]
  let rhs : ℝ := C * distStdDev p * (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) +
    α * Real.sqrt ((n / n : ℕ) : ℝ) + normalApproxGap p (n / n) / Real.sqrt ((n / n : ℕ) : ℝ))
  have hrhs_lt_a : rhs < a := by
    have hlog20 : Real.log (2 / δ) < 5 := by
      rw [show 2 / δ = (20 : ℝ) by norm_num [δ], Real.log_lt_iff_lt_exp (by norm_num)]
      have h := two_pow_le_exp 5; norm_num at h ⊢; linarith only [h]
    have hsqrt_log : Real.sqrt (Real.log (2 / δ) / (n : ℝ)) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ hn_pos).mpr
        (by linarith only [hlog20, show (320 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_ge_320]))
    have hrhs_le : rhs ≤ 2 * C := by
      dsimp [rhs]; rw [hstd_p, hm1, Nat.cast_one, Real.sqrt_one, mul_one, div_one, mul_one]
      have hα_lt : α < 1 / 2 := by dsimp [α]; linarith only [hε_pos]
      nlinarith only [hC, hsqrt_log, hα_lt, normalApproxGap_le_one p 1]
    have h1lt : (1 : ℝ) < Real.sqrt 2 :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by norm_num))
    have : 2 * C < a := by dsimp [a]; nlinarith only [hC, h1lt]
    linarith only [hrhs_le, this]
  let I : Fin N → Fin n := fun l ↦ ⟨s + l.1, by omega⟩
  have hI_inj : Function.Injective I := fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  have hhoeff_bound : P.real {ω : Fin n → ℝ | (N : ℝ) * ε / 2 ≤
      (N : ℝ) * ε - ((Finset.univ.filter fun l : Fin N ↦ ω (I l) = a).card : ℝ)} < 1 / 20 := by
    refine (pi_hoeffding_eq_prob_le hN_pos hI_inj hε_pos hpa).trans_lt ?_
    have hexp5 : (32 : ℝ) ≤ Real.exp 5 := by
      have h := two_pow_le_exp 5; norm_num at h ⊢; exact h
    have hinv : Real.exp (-5) ≤ 1 / 32 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp5
    have hNε2 : 10 ≤ (N : ℝ) * ε ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hN_ge_half (sq_nonneg ε); linarith only [h1, hnε2]
    exact ((Real.exp_le_exp.mpr (by linarith only [hNε2] : -((N : ℝ) * ε ^ 2 / 2) ≤ -5)).trans
      hinv).trans_lt (by norm_num)
  have hsub_bad : {ω : Fin n → ℝ | |medianOfMeans blocks (X · ω) - distMean p| ≤ rhs} ⊆
      {ω : Fin n → ℝ | (N : ℝ) * ε / 2 ≤
        (N : ℝ) * ε - ((Finset.univ.filter fun l : Fin N ↦ ω (I l) = a).card : ℝ)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hmom_lt_a : medianOfMeans blocks (X · ω) < a := by
      rw [hmean_p, sub_zero] at hω; exact ((le_abs_self _).trans hω).trans_lt hrhs_lt_a
    rw [medianOfMeans_def, TauCeti.orderStatistic_lt_iff, val_momMedianIndex] at hmom_lt_a
    have hmap_sub : (Finset.univ.filter fun i : Fin n ↦ blockSampleMean (blocks i) (X · ω) < a) ⊆
        (Finset.univ.filter fun l : Fin N ↦ ¬ ω (I l) = a).map ⟨I, hI_inj⟩ := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, blocks,
        blockSampleMean_singleton, X] at hi
      by_cases his : i.1 < s
      · simp only [his, ↓reduceIte] at hi; linarith only [hi]
      · simp only [his, ↓reduceIte] at hi
        refine Finset.mem_map.mpr ⟨⟨i.1 - s, by omega⟩, ?_, Fin.ext (by dsimp [I]; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show I ⟨i.1 - s, by omega⟩ = i from Fin.ext (by dsimp [I]; omega)]; exact ne_of_lt hi
    have hcard_lt : (n - 1) / 2 < (Finset.univ.filter fun l : Fin N ↦ ¬ ω (I l) = a).card :=
      hmom_lt_a.trans_le ((Finset.card_le_card hmap_sub).trans_eq (Finset.card_map _))
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (fun l : Fin N ↦ ω (I l) = a)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    have hcR : ((Finset.univ.filter fun l : Fin N ↦ ω (I l) = a).card : ℝ) ≤
        (N : ℝ) - (((n - 1) / 2 + 1 : ℕ) : ℝ) := by
      have h1 : ((Finset.univ.filter fun l : Fin N ↦ ω (I l) = a).card : ℝ) ≤
          ((N - ((n - 1) / 2 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rwa [Nat.cast_sub (by dsimp [N]; omega)] at h1
    have hs_gt : (1 / 2 - ε / 8) * (n : ℝ) - 1 < (s : ℝ) := by
      have hαn_eq : α * (n : ℝ) = (1 / 2 - ε / 8) * (n : ℝ) := rfl
      linarith only [Nat.lt_floor_add_one (α * (n : ℝ)), hαn_eq]
    have hmed_ge : (n : ℝ) / 2 ≤ (((n - 1) / 2 + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * (((n - 1) / 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 2 * ((n - 1) / 2 + 1) by omega)
      linarith only [this]
    have hN_eq : (N : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_n
    have h2 := mul_le_mul_of_nonneg_right hN_ge_half (by positivity : 0 ≤ ε / 2)
    linarith
  have hprob_bad := (measureReal_mono hsub_bad).trans_lt hhoeff_bound
  refine ⟨n, n, inferInstance, α, δ, p, blocks, Fin n → ℝ, inferInstance, P, Xstar, X,
    hprob_p, hmem2, hmean_p, hstd_p, hprobP, isDisjointBlockFamily_singletons n, h2αn, le_rfl,
    hexp_lt, by norm_num [δ], isAlphaContaminated_prefix hs_le_n hs_le_αn p (a + 1), ?_⟩
  change ¬ (1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ rhs})
  exact not_le.mpr (lt_trans hprob_bad (by norm_num [δ]))

/-! ### Erratum E4: Lemma B.1 Missing `2 α n < k` and `k ∤ n` Factor (`apendice.tex:340-408`) -/

/-- Erratum E4a (`apendice.tex:340-408`, Lemma B.1): without `2 α n < k`, even when `k ∣ n` and
`s = α * n ∈ ℕ`, taking `k = 2`, `α = 1 / 2`, `n = 2 * ⌈2 * C₁⌉₊` gives `⌈k / 2⌉ = 1 < 2 ≤
α * n / C₁`, so `{ω | α n / C₁ < lowCleanBlockHitCount blocks ω.1 ω.2.1} = ∅` for every
`C₁ > 3`. -/
theorem counterexample_lemma_B1_missing_two_alpha_n_lt_k {C₁ : ℝ} (hC₁ : 3 < C₁)
    (p : Measure ℝ) [IsProbabilityMeasure p] :
    ∃ (n k s : ℕ) (_ : NeZero k) (α : ℝ) (blocks : Fin k → Finset (Fin n)),
      1 ≤ n ∧ k ≤ n ∧ k ∣ n ∧ (s : ℝ) = α * (n : ℝ) ∧ 1 / (n : ℝ) ≤ α ∧
      ¬ (2 * α * (n : ℝ) < (k : ℝ)) ∧ IsDisjointBlockFamily blocks ∧
      IsProbabilityMeasure (uniformAttackMeasure p n s) ∧
      (∀ ω : UniformAttackSpace n s,
        ¬ (α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ))) ∧
      (uniformAttackMeasure p n s).real
        {ω | α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)} = 0 := by
  obtain ⟨s, hs_ge_real⟩ : ∃ s : ℕ, 2 * C₁ ≤ (s : ℝ) := ⟨⌈2 * C₁⌉₊, Nat.le_ceil _⟩
  have hs_ge : 7 ≤ s := by exact_mod_cast (by linarith : (6 : ℝ) < (s : ℝ))
  let k : ℕ := 2; let n : ℕ := 2 * s; let α : ℝ := 1 / 2
  let blocks : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.image fun l : Fin (n / k) ↦
    ⟨i.1 * (n / k) + l.1, by have hkm := Nat.mul_div_le n k; nlinarith [i.2, l.2]⟩
  have hs_eq : (s : ℝ) = α * (n : ℝ) := by dsimp [α, n]; push_cast; ring
  have hge2 : 2 ≤ α * (n : ℝ) / C₁ := by rw [← hs_eq, le_div_iff₀ (by linarith)]; linarith
  have hnot_lt (ω : UniformAttackSpace n s) :
      ¬ (α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)) := fun hlt ↦ by
    have hcard_le : lowCleanBlockHitCount blocks ω.1 ω.2.1 ≤ 1 := by
      rw [lowCleanBlockHitCount_def]
      exact (Finset.card_filter_le _ _).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin]; dsimp [k])
    have : (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ) ≤ 1 := by exact_mod_cast hcard_le
    linarith
  have hn2 : 1 / (n : ℝ) ≤ α := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by dsimp [n]; omega)
    rw [one_div_le (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have h2αn : ¬ (2 * α * (n : ℝ) < (k : ℝ)) := by
    rw [mul_assoc, ← hs_eq]; exact_mod_cast (by dsimp [k]; omega : ¬ 2 * s < k)
  refine ⟨n, k, s, ⟨by decide⟩, α, blocks, by dsimp [n]; omega, by dsimp [n, k]; omega,
    ⟨s, rfl⟩, hs_eq, hn2, h2αn, isDisjointBlockFamily_chunks,
    isProbabilityMeasure_uniformAttackMeasure p (by dsimp [n]; omega), hnot_lt, ?_⟩
  rw [show {ω : UniformAttackSpace n s | α * (n : ℝ) / C₁ <
    (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)} = ∅ by ext ω; simp [hnot_lt ω],
    measureReal_empty]

private lemma choose_n_sub_one_mul {n s : ℕ} (hn : 1 ≤ n) :
    ((n - 1).choose s : ℝ) * (n : ℝ) = ((n - s : ℕ) : ℝ) * (n.choose s : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (n - 1) s; have h2 := Nat.choose_succ_right_eq n s
  rw [Nat.sub_add_cancel hn] at h1
  exact_mod_cast (by nlinarith : (n - 1).choose s * n = (n - s) * n.choose s)

private lemma choose_n_sub_two_mul {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n - 1) :
    ((n - 2).choose s : ℝ) * (n.choose s : ℝ) ≤ (((n - 1).choose s : ℝ)) ^ 2 := by
  have h1 := choose_n_sub_one_mul (s := s) (by omega : 1 ≤ n)
  have h2 := choose_n_sub_one_mul (n := n - 1) (s := s) (by omega : 1 ≤ n - 1)
  rw [show n - 1 - 1 = n - 2 by omega] at h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hcross : ((n - 1 - s : ℕ) : ℝ) * (n : ℝ) ≤ ((n - s : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    nlinarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s]
  refine le_of_mul_le_mul_right ?_ (mul_pos hn_pos hn1_pos)
  calc ((n - 2).choose s : ℝ) * (n.choose s : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
      = (((n - 2).choose s : ℝ) * ((n - 1 : ℕ) : ℝ)) * ((n.choose s : ℝ) * (n : ℝ)) := by ring
    _ = (((n - 1 - s : ℕ) : ℝ) * (n : ℝ)) * ((n - 1).choose s : ℝ) * (n.choose s : ℝ) := by
          rw [h2]; ring
    _ ≤ (((n - s : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) * ((n - 1).choose s : ℝ) * (n.choose s : ℝ) := by
          gcongr
    _ = (((n - 1).choose s : ℝ)) ^ 2 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
          rw [show ((n - s : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 1).choose s : ℝ) *
            (n.choose s : ℝ) = (((n - s : ℕ) : ℝ) * (n.choose s : ℝ)) *
              ((n - 1).choose s : ℝ) * ((n - 1 : ℕ) : ℝ) by ring, ← h1]; ring

private lemma lowCleanBlockHitCount_eq_filter_of_inj {n s : ℕ} (hs1 : 1 ≤ s)
    (blocks : Fin (2 * s + 1) → Finset (Fin n)) (hblocks : IsDisjointBlockFamily blocks)
    (hm_eq : n / (2 * s + 1) = 1) (x : Fin n → ℝ)
    (hy_inj : Function.Injective (fun i : Fin (2 * s + 1) ↦ blockSampleMean (blocks i) x)) :
    let k := 2 * s + 1
    let y : Fin k → ℝ := fun i ↦ blockSampleMean (blocks i) x
    let L : Finset (Fin k) :=
      (Finset.univ.filter fun t : Fin k ↦ t.1 < s + 1).image (Tuple.sort y)
    L.card = s + 1 ∧ ∀ S : Finset (Fin n), S.card = s →
      lowCleanBlockHitCount blocks x S = (L.filter fun i ↦ (blocks i ∩ S).Nonempty).card := by
  classical
  intro k y L; have _ : NeZero k := ⟨by omega⟩; let π := Tuple.sort y
  let Lr (r₀ : ℕ) : Finset (Fin k) := (Finset.univ.filter fun t : Fin k ↦ t.1 < r₀).image π
  have hyπ : StrictMono (y ∘ π) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy_inj.comp π.injective)
  have hprefix (r₀ : ℕ) (hr1 : 1 ≤ r₀) (hrk : r₀ ≤ k) : (Lr r₀).card = r₀ ∧
      (Finset.univ.filter fun i : Fin k ↦ y i ≤ y (π ⟨r₀ - 1, by omega⟩)) = Lr r₀ := by
    refine ⟨(Finset.card_image_of_injective _ π.injective).trans (card_fin_lt hrk), ?_⟩
    ext i; simp only [Lr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hi ↦ ⟨π.symm i, ?_, π.apply_symm_apply i⟩, fun ⟨t, ht, hti⟩ ↦ ?_⟩
    · by_contra hge; push Not at hge
      have hlt_y := hyπ (show (⟨r₀ - 1, by omega⟩ : Fin k) < π.symm i by simp [Fin.lt_def]; omega)
      dsimp [Function.comp_def] at hlt_y; rw [π.apply_symm_apply] at hlt_y; linarith
    · rw [← hti]; exact Tuple.monotone_sort y (Fin.le_def.mpr (by dsimp; omega))
  have hcontra (r₀ r_hit : ℕ) (hr1 : 1 ≤ r₀) (hrk : r₀ ≤ k) (hr₀_eq : r₀ = (k - 1) / 2 + r_hit)
      (T L' : Finset (Fin k)) (hT_card : T.card = s) (hdisj : Disjoint T L')
      (hL'_sub : L' ⊆ Lr r₀) (hL'_card : s + 1 ≤ L'.card)
      (hhit : r_hit ≤ lowCleanBlockHitCount blocks x (T.biUnion blocks)) : False := by
    obtain ⟨hLr_card, hLr_filt⟩ := hprefix r₀ hr1 hrk
    let Ur : ℝ := y (π ⟨r₀ - 1, by omega⟩); let shift : ℝ := 1 + |Ur|; let S := T.biUnion blocks
    have hS_card : S.card = s := by
      dsimp [S]; rw [Finset.card_biUnion fun a _ b _ h ↦ hblocks.pairwise_disjoint h]
      simp [hblocks.card_eq, hm_eq, hT_card]
    let ω : UniformAttackSpace n s := (x, ⟨S, hS_card⟩)
    have hU_lt : ((n / k : ℕ) : ℝ) * Ur < shift := by
      rw [hm_eq, Nat.cast_one, one_mul]; linarith [le_abs_self Ur]
    have hclean_le : (Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) x ≤ Ur).card ≤
        (k - 1) / 2 + r_hit := by
      change (Finset.univ.filter fun i : Fin k ↦ y i ≤ Ur).card ≤ _; rw [hLr_filt, hLr_card, hr₀_eq]
    have hmom_gt := lt_medianOfMeans_attackShiftSample_of_hit_and_clean_le (ω := ω) hblocks
      (by dsimp [shift]; positivity) hU_lt hhit hclean_le
    have hmom_le : medianOfMeans blocks (attackShiftSample shift ω) ≤ Ur := by
      rw [medianOfMeans_def, TauCeti.orderStatistic_le_iff, val_momMedianIndex]
      have hsub : L' ⊆ Finset.univ.filter fun i : Fin k ↦
          blockSampleMean (blocks i) (attackShiftSample shift ω) ≤ Ur := fun i hiL' ↦ by
        have hdisj_iS : Disjoint (blocks i) S := (Finset.disjoint_biUnion_right (blocks i) T
          blocks).2 fun i' hi' ↦ hblocks.pairwise_disjoint fun h ↦
            Finset.disjoint_right.mp hdisj hiL' (h ▸ hi')
        have hmean_eq : blockSampleMean (blocks i) (attackShiftSample shift ω) = y i := by
          change blockSampleMean (blocks i) (attackShiftSample shift ω) =
            blockSampleMean (blocks i) x
          rw [blockSampleMean_def, blockSampleMean_def]; congr 1
          exact Finset.sum_congr rfl fun j hj ↦ by
            simp [attackShiftSample_def, ω, Finset.disjoint_left.mp hdisj_iS hj]
        have hiLr : i ∈ Finset.univ.filter fun i : Fin k ↦ y i ≤ Ur := by
          rw [hLr_filt]; exact hL'_sub hiL'
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hmean_eq.symm ▸ (Finset.mem_filter.mp hiLr).2⟩
      have : (k - 1) / 2 = s := by dsimp [k]; omega
      exact (by omega : (k - 1) / 2 < L'.card).trans_le (Finset.card_le_card hsub)
    linarith
  have hL_eq : L = Lr (s + 1) := rfl
  have hL_card : L.card = s + 1 := (hprefix (s + 1) (by omega) (by dsimp [k]; omega)).1
  have hmem_L (r : Fin ((k + 1) / 2)) : lowCleanBlockIndex blocks x r ∈ L := by
    by_contra hnot; let T : Finset (Fin k) := Finset.univ \ L
    have hT_card : T.card = s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hL_card]; dsimp [k]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by rw [hblocks.card_eq (lowCleanBlockIndex blocks x r), hm_eq]; omega)
    have hhit : 1 ≤ lowCleanBlockHitCount blocks x (T.biUnion blocks) := by
      rw [lowCleanBlockHitCount_def]
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨j, Finset.mem_inter.mpr ⟨hj, Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, hj⟩⟩⟩⟩⟩
    exact hcontra (s + 1) 1 (by omega) (by dsimp [k]; omega) (by dsimp [k]; omega)
      T L hT_card disjoint_sdiff_self_left hL_eq.le hL_card.ge hhit
  have hinj : Function.Injective (lowCleanBlockIndex blocks x) := fun r₁ r₂ h_eq ↦ by
    by_contra hne
    have hL₂_card : (Lr (s + 2)).card = s + 2 :=
      (hprefix (s + 2) (by omega) (by dsimp [k]; omega)).1
    have hL_sub_L₂ : L ⊆ Lr (s + 2) := Finset.image_subset_image fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.trans (by omega)⟩
    let i₀ := lowCleanBlockIndex blocks x r₁
    have hi₀_L₂ : i₀ ∈ Lr (s + 2) := hL_sub_L₂ (hmem_L r₁)
    let T := insert i₀ (Finset.univ \ Lr (s + 2))
    have hT_card : T.card = s := by
      rw [Finset.card_insert_of_notMem (by simp [hi₀_L₂]),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hL₂_card]; dsimp [k]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by rw [hblocks.card_eq (lowCleanBlockIndex blocks x r₁), hm_eq]; omega)
    have hhit : 2 ≤ lowCleanBlockHitCount blocks x (T.biUnion blocks) := by
      rw [lowCleanBlockHitCount_def]
      refine (Finset.card_pair hne).symm.le.trans (Finset.card_le_card fun r hr ↦ ?_)
      have hne₁ : (blocks (lowCleanBlockIndex blocks x r₁) ∩ T.biUnion blocks).Nonempty :=
        ⟨j, Finset.mem_inter.mpr ⟨hj, Finset.mem_biUnion.mpr
          ⟨i₀, Finset.mem_insert_self _ _, hj⟩⟩⟩
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne₁⟩
      · rw [Finset.mem_singleton.mp hr2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← h_eq]⟩
    exact hcontra (s + 2) 2 (by omega) (by dsimp [k]; omega) (by dsimp [k]; omega)
      T ((Lr (s + 2)).erase i₀) hT_card (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,
        disjoint_sdiff_self_left.mono_right (Finset.erase_subset _ _)⟩)
      (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hi₀_L₂, hL₂_card]; omega) hhit
  have him_eq : Finset.univ.image (lowCleanBlockIndex blocks x) = L := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun r _ ↦ hmem_L r) ?_
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hL_card]
    have : (k + 1) / 2 = s + 1 := by dsimp [k]; omega
    omega
  refine ⟨hL_card, fun S _ ↦ ?_⟩; rw [lowCleanBlockHitCount_def, ← him_eq]
  exact Finset.card_bij (fun r _ ↦ lowCleanBlockIndex blocks x r)
    (fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (Finset.mem_filter.mp hr).2⟩) (fun _ _ _ _ h ↦ hinj h)
    (fun i hi ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).1 with ⟨r, _, rfl⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)

private lemma uniformOn_subset_singleton_hit_prob_le {n k s : ℕ} (hs11 : 11 ≤ s)
    (hn_eq : n = 4 * s + 1) (blocks : Fin k → Finset (Fin n))
    (hB_disj : Pairwise (Disjoint on blocks)) (hB_card : ∀ i : Fin k, (blocks i).card = 1)
    {L : Finset (Fin k)} (hL_card : L.card = s + 1) :
    (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})).real
      {S | (s : ℝ) / (31 / 10 : ℝ) <
        ((L.filter fun i : Fin k ↦ (blocks i ∩ S.1).Nonempty).card : ℝ)} ≤
      24025 / (49 * (s : ℝ)) := by
  classical
  have hs_le_n : s ≤ n := by omega
  have _ := nonempty_subtype_card_of_le hs_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  let N : ℝ := Fintype.card {S : Finset (Fin n) // S.card = s}
  have hN_eq : N = (n.choose s : ℝ) := by
    dsimp [N]; exact_mod_cast card_subtype_card_eq_choose n s
  have hN_pos : 0 < N := by rw [hN_eq]; exact_mod_cast Nat.choose_pos hs_le_n
  let Y : Fin k → {S : Finset (Fin n) // S.card = s} → ℝ :=
    fun i S ↦ if (blocks i ∩ S.1).Nonempty then 1 else 0
  let f : {S : Finset (Fin n) // S.card = s} → ℝ := fun S ↦ ∑ i ∈ L, Y i S
  let u : ℝ := ((n - 1).choose s : ℝ) / N
  have hu_eq : u = ((n - s : ℕ) : ℝ) / (n : ℝ) := by
    dsimp [u]; rw [hN_eq]
    have h1 := choose_n_sub_one_mul (s := s) (by omega : 1 ≤ n)
    have hc_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le_n
    rw [div_eq_div_iff hc_pos.ne' hn_pos.ne']; linarith only [h1]
  have h1u_eq : 1 - u = (s : ℝ) / (n : ℝ) := by
    rw [hu_eq, Nat.cast_sub hs_le_n]; field_simp [hn_pos.ne']; ring
  have hY_compl (i : Fin k) (S : {S : Finset (Fin n) // S.card = s}) :
      1 - Y i S = if Disjoint (blocks i) S.1 then 1 else 0 := by
    dsimp [Y]; by_cases h : Disjoint (blocks i) S.1
    · simp [h, show ¬ (blocks i ∩ S.1).Nonempty from
        fun h1 ↦ Finset.not_disjoint_iff_nonempty_inter.mpr h1 h]
    · simp [h, Finset.not_disjoint_iff_nonempty_inter.mp h]
  have hEY (i : Fin k) : N⁻¹ * (∑ S, Y i S) = 1 - u := by
    have hsum_c : ∑ S, (1 - Y i S) = ((n - 1).choose s : ℝ) := by
      simp_rw [hY_compl i, Finset.sum_boole]
      have hcard := card_subtype_disjoint_eq_choose (s := s) (blocks i)
      rw [hB_card i] at hcard; exact_mod_cast hcard
    have hsplit : ∑ S, (1 - Y i S) = N - ∑ S, Y i S := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp [u]; field_simp [hN_pos.ne']; linarith only [hsum_c, hsplit]
  have hEY_pair (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) : N⁻¹ * (∑ S, Y i₁ S * Y i₂ S) ≤ (1 - u) ^ 2 := by
    have hcard12 : (blocks i₁ ∪ blocks i₂).card = 2 := by
      rw [Finset.card_union_of_disjoint (hB_disj hne), hB_card i₁, hB_card i₂]
    have hsum_cc : ∑ S, (1 - Y i₁ S) * (1 - Y i₂ S) = ((n - 2).choose s : ℝ) := by
      have hprod_c (S) : (1 - Y i₁ S) * (1 - Y i₂ S) =
          if Disjoint (blocks i₁ ∪ blocks i₂) S.1 then 1 else 0 := by
        rw [hY_compl i₁ S, hY_compl i₂ S]; simp only [Finset.disjoint_union_left]
        by_cases h1 : Disjoint (blocks i₁) S.1 <;> by_cases h2 : Disjoint (blocks i₂) S.1 <;>
          simp [h1, h2]
      simp_rw [hprod_c, Finset.sum_boole]
      have hcard := card_subtype_disjoint_eq_choose (s := s) (blocks i₁ ∪ blocks i₂)
      rw [hcard12] at hcard; exact_mod_cast hcard
    have hcc_le : N⁻¹ * (∑ S, (1 - Y i₁ S) * (1 - Y i₂ S)) ≤ u ^ 2 := by
      rw [hsum_cc]; dsimp [u]
      rw [inv_mul_eq_div, div_pow, div_le_div_iff₀ hN_pos (sq_pos_of_pos hN_pos)]
      have hch := choose_n_sub_two_mul (n := n) (s := s) (by omega) (by omega)
      calc ((n - 2).choose s : ℝ) * N ^ 2
          = N * (((n - 2).choose s : ℝ) * (n.choose s : ℝ)) := by rw [hN_eq]; ring
        _ ≤ N * (((n - 1).choose s : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hch hN_pos.le
        _ = ((n - 1).choose s : ℝ) ^ 2 * N := by ring
    have hexp : N⁻¹ * (∑ S, (1 - Y i₁ S) * (1 - Y i₂ S)) =
        1 - (N⁻¹ * ∑ S, Y i₁ S) - (N⁻¹ * ∑ S, Y i₂ S) + N⁻¹ * (∑ S, Y i₁ S * Y i₂ S) := by
      simp_rw [show ∀ S, (1 - Y i₁ S) * (1 - Y i₂ S) = 1 - Y i₁ S - Y i₂ S + Y i₁ S * Y i₂ S
        from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hN_pos.ne']; ring
    rw [hexp, hEY i₁, hEY i₂] at hcc_le; linarith only [hcc_le]
  set μZ := N⁻¹ * ∑ S, f S
  have hμZ_eq : μZ = ((s + 1 : ℕ) : ℝ) * (1 - u) := by
    dsimp [μZ, f]; rw [Finset.sum_comm, Finset.mul_sum]; simp_rw [hEY]
    rw [Finset.sum_const, hL_card, nsmul_eq_mul]
  have hμZ_val : μZ = ((s : ℝ) + 1) * (s : ℝ) / (n : ℝ) := by
    rw [hμZ_eq, h1u_eq]; push_cast; ring
  have hEZ2 : N⁻¹ * (∑ S, (f S) ^ 2) ≤ μZ + μZ ^ 2 := by
    have hY_sq (i S) : (Y i S) ^ 2 = Y i S := by dsimp [Y]; split_ifs <;> norm_num
    have hsq_sum (S) : (f S) ^ 2 =
        (∑ i ∈ L, (Y i S) ^ 2) + ∑ i ∈ L, ∑ j ∈ L.erase i, Y i S * Y j S := by
      dsimp [f]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.add_sum_erase L (fun j ↦ Y i S * Y j S) hi, sq]
    simp_rw [hsq_sum, hY_sq, Finset.sum_add_distrib, mul_add]
    rw [show N⁻¹ * ∑ x, ∑ i ∈ L, Y i x = μZ from rfl]; refine add_le_add_right ?_ μZ
    have hswap : N⁻¹ * ∑ S, ∑ i ∈ L, ∑ j ∈ L.erase i, Y i S * Y j S =
        ∑ i ∈ L, ∑ j ∈ L.erase i, N⁻¹ * ∑ S, Y i S * Y j S := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    calc ∑ i ∈ L, ∑ j ∈ L.erase i, N⁻¹ * ∑ S, Y i S * Y j S
        ≤ ∑ i ∈ L, ∑ _j ∈ L.erase i, (1 - u) ^ 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j hj ↦ hEY_pair i j (Finset.ne_of_mem_erase hj).symm
      _ ≤ ∑ _i ∈ L, ∑ _j ∈ L, (1 - u) ^ 2 := Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = μZ ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, hL_card, hμZ_eq]; push_cast; ring
  have hvar_eq : N⁻¹ * ∑ S, (f S - μZ) ^ 2 = N⁻¹ * ∑ S, (f S) ^ 2 - μZ ^ 2 := by
    have hsum_sq : ∑ S, (f S - μZ) ^ 2 = (∑ S, (f S) ^ 2) - 2 * μZ * (∑ S, f S) + N * μZ ^ 2 := by
      simp_rw [show ∀ S, (f S - μZ) ^ 2 = (f S) ^ 2 - 2 * μZ * f S + μZ ^ 2 from
        fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    rw [hsum_sq, mul_add, mul_sub,
      show N⁻¹ * (2 * μZ * ∑ S, f S) = 2 * μZ ^ 2 by dsimp [μZ]; ring,
      show N⁻¹ * (N * μZ ^ 2) = μZ ^ 2 by field_simp [hN_pos.ne']]; ring
  have hn_cast : (n : ℝ) = 4 * (s : ℝ) + 1 := by rw [hn_eq]; push_cast; ring
  have hvar_le : N⁻¹ * ∑ S, (f S - μZ) ^ 2 ≤ (s : ℝ) := by
    have hμZ_le : μZ ≤ (s : ℝ) := by
      rw [hμZ_val, div_le_iff₀ hn_pos, hn_cast]
      nlinarith only [show (11 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs11]
    linarith only [hvar_eq, hEZ2, hμZ_le]
  let lam : ℝ := (s : ℝ) / (31 / 10 : ℝ)
  have hgap_ge : 7 * (s : ℝ) / 155 ≤ lam - μZ := by
    rw [hμZ_val]; dsimp [lam]
    rw [le_sub_iff_add_le, div_add_div _ _ (by norm_num) hn_pos.ne',
      div_le_div_iff₀ (by positivity) (by norm_num), hn_cast]
    nlinarith only [show (11 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs11]
  have hgap_pos : 0 < 7 * (s : ℝ) / 155 := by positivity
  let A : Finset {S : Finset (Fin n) // S.card = s} := Finset.univ.filter fun S ↦ lam < f S
  have hmarkov : (A.card : ℝ) * (7 * (s : ℝ) / 155) ^ 2 ≤ ∑ S, (f S - μZ) ^ 2 :=
    calc (A.card : ℝ) * (7 * (s : ℝ) / 155) ^ 2
        = ∑ _S ∈ A, (7 * (s : ℝ) / 155) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ A, (f S - μZ) ^ 2 := Finset.sum_le_sum fun S hS ↦
            pow_le_pow_left₀ hgap_pos.le (by linarith [(Finset.mem_filter.mp hS).2]) 2
      _ ≤ ∑ S, (f S - μZ) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hprob_A : (A.card : ℝ) / N ≤ 24025 / (49 * (s : ℝ)) := by
    have h1 : (A.card : ℝ) / N * (7 * (s : ℝ) / 155) ^ 2 ≤ (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hN_pos.le)
      rw [← mul_assoc, inv_mul_eq_div] at hmul; exact hmul.trans hvar_le
    exact ((le_div_iff₀ (sq_pos_of_pos hgap_pos)).mpr h1).trans_eq
      (by field_simp [hsR_pos.ne']; ring)
  have hset_eq : {S : {S : Finset (Fin n) // S.card = s} |
      (s : ℝ) / (31 / 10 : ℝ) < ((L.filter fun i : Fin k ↦ (blocks i ∩ S.1).Nonempty).card : ℝ)} =
      (A : Set _) := by
    ext S; have hfS : f S = ((L.filter fun i : Fin k ↦ (blocks i ∩ S.1).Nonempty).card : ℝ) := by
      dsimp [f, Y]; rw [Finset.card_filter]; push_cast; rfl
    simp [A, lam, hfS]
  rw [hset_eq, Finset.uniformOn_univ_real_finset]; exact hprob_A

/-- Erratum E4b (`apendice.tex:340-408`, Lemma B.1): when `k ∤ n`, the uniform-`s` outlier
attack fails at `C₁ = 3.1` (`3 < 3.1`). For any atomless probability measure `p` and `ε > 0`,
taking `s` large, `k = 2 * s + 1`, `n = 4 * s + 1`, and `α = s / n` gives
`(uniformAttackMeasure p n s).real {ω | α n / 3.1 < Z_α} < ε` for every disjoint equal-size
block family `blocks`. -/
theorem counterexample_lemma_B1_not_dvd_threshold (p : Measure ℝ) [IsProbabilityMeasure p]
    [NullSingletonClass p] {ε : ℝ} (hε : 0 < ε) :
    ∃ (s n k : ℕ) (_ : NeZero k) (α : ℝ),
      1 ≤ n ∧ k ≤ n ∧ ¬ (k ∣ n) ∧ (s : ℝ) = α * (n : ℝ) ∧
      1 / (n : ℝ) ≤ α ∧ 2 * α * (n : ℝ) < (k : ℝ) ∧
      (∃ blocks : Fin k → Finset (Fin n), IsDisjointBlockFamily blocks) ∧
      ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
        (uniformAttackMeasure p n s).real
          {ω | α * (n : ℝ) / (31 / 10 : ℝ) <
            (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)} < ε := by
  classical
  obtain ⟨s, hs_bd⟩ : ∃ s : ℕ, max 11 (24025 / (49 * ε) + 1) ≤ (s : ℝ) :=
    ⟨⌈max 11 (24025 / (49 * ε) + 1)⌉₊, Nat.le_ceil _⟩
  have hs11 : 11 ≤ s := by
    exact_mod_cast (le_trans (le_max_left 11 (24025 / (49 * ε) + 1)) hs_bd)
  have hs_eps : 24025 / (49 * ε) < (s : ℝ) := by
    linarith [le_max_right 11 (24025 / (49 * ε) + 1)]
  let k : ℕ := 2 * s + 1; let n : ℕ := 4 * s + 1; let α : ℝ := (s : ℝ) / (n : ℝ)
  have hm_eq : n / k = 1 := Nat.div_eq_of_lt_le (by dsimp [n, k]; omega) (by dsimp [n, k]; omega)
  have hnot_dvd : ¬ (k ∣ n) := fun ⟨q, hq⟩ ↦ by
    dsimp [n, k] at hq; rcases le_or_gt q 1 with hq1 | hq2 <;> nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_eq : (s : ℝ) = α * (n : ℝ) := by dsimp [α]; field_simp [hn_pos.ne']
  have h1n_le_α : 1 / (n : ℝ) ≤ α :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ s)) hn_pos.le
  have h2αn : 2 * α * (n : ℝ) < (k : ℝ) := by
    rw [show 2 * α * (n : ℝ) = 2 * (α * (n : ℝ)) by ring, ← hs_eq]
    exact_mod_cast (by dsimp [k]; omega : 2 * s < k)
  have hs_le_n : s ≤ n := by dsimp [n]; omega
  let bd : ℝ := 24025 / (49 * (s : ℝ))
  have hbd_lt : bd < ε := by
    dsimp [bd]; rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : 0 < 49 * ε)).mp hs_eps]
  have hblk_ex : ∃ blocks : Fin k → Finset (Fin n), IsDisjointBlockFamily blocks :=
    ⟨fun i ↦ {⟨i.1, i.2.trans_le (by dsimp [n, k]; omega)⟩},
      isDisjointBlockFamily_singletons_prefix (by dsimp [n, k]; omega) hm_eq⟩
  refine ⟨s, n, k, ⟨by omega⟩, α, by omega, by omega, hnot_dvd, hs_eq, h1n_le_α, h2αn,
    hblk_ex, fun {blocks} hblocks ↦ ?_⟩
  have hpi_null : (Measure.pi fun _ : Fin n ↦ p) {x : Fin n → ℝ |
      ¬ Function.Injective fun i : Fin k ↦ blockSampleMean (blocks i) x} = 0 := by
    have heq_null {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) : (Measure.pi fun _ : Fin n ↦ p)
        {x : Fin n → ℝ | blockSampleMean (blocks i₁) x = blockSampleMean (blocks i₂) x} = 0 := by
      obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp ((hblocks.card_eq i₁).trans hm_eq)
      obtain ⟨j₂, hj₂⟩ := Finset.card_eq_one.mp ((hblocks.card_eq i₂).trans hm_eq)
      have hj_ne : j₁ ≠ j₂ := fun h ↦ Finset.disjoint_left.mp (hblocks.pairwise_disjoint hne)
        (hj₁ ▸ Finset.mem_singleton_self j₁) (h ▸ hj₂ ▸ Finset.mem_singleton_self j₂)
      have hsub : {x : Fin n → ℝ | blockSampleMean (blocks i₁) x = blockSampleMean (blocks i₂) x} =
          (fun x : Fin n → ℝ ↦ (x j₁, x j₂)) ⁻¹' {z : ℝ × ℝ | z.1 = z.2} := by
        ext x; simp [hj₁, hj₂, blockSampleMean_singleton]
      have hmap : (Measure.pi fun _ : Fin n ↦ p).map (fun x : Fin n → ℝ ↦ (x j₁, x j₂)) =
          p.prod p := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j₁).aemeasurable
          (measurable_pi_apply j₂).aemeasurable).mp ((iIndepFun_pi_eval p).indepFun hj_ne),
          (hasLaw_pi_eval p j₁).map_eq, (hasLaw_pi_eval p j₂).map_eq]
      have hdiag : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [hsub, ← Measure.map_apply (by fun_prop) hdiag, hmap, Measure.prod_apply hdiag]
      have h0 (a : ℝ) : p (Prod.mk a ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0 := by
        rw [show (Prod.mk a ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = ({a} : Set ℝ) by ext b; simp [eq_comm],
          measure_singleton]
      simp_rw [h0]; simp
    have hsub : {x : Fin n → ℝ |
        ¬ Function.Injective fun i : Fin k ↦ blockSampleMean (blocks i) x} ⊆
        ⋃ p' ∈ Finset.univ.filter (fun p' : Fin k × Fin k ↦ p'.1 ≠ p'.2),
          {x : Fin n → ℝ |
            blockSampleMean (blocks p'.1) x = blockSampleMean (blocks p'.2) x} := by
      intro x hx; simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
      rcases hx with ⟨i₁, i₂, heq, hne⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hne⟩) heq
    exact measure_mono_null hsub (le_antisymm ((measure_biUnion_finset_le _ _).trans_eq
      (Finset.sum_eq_zero fun p' hp' ↦ heq_null (Finset.mem_filter.mp hp').2)) bot_le)
  have _ := isProbabilityMeasure_uniformOn_subtype_card hs_le_n
  have _ := isProbabilityMeasure_uniformAttackMeasure p hs_le_n
  let E : Set (UniformAttackSpace n s) :=
    {ω | α * (n : ℝ) / (31 / 10 : ℝ) < (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_lowCleanBlockHitCount blocks))
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ p),
      (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})) (Prod.mk x ⁻¹' E) ≤
        ENNReal.ofReal bd := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hpi_null)
    intro hx_inj
    obtain ⟨hL_card, hhit_eq⟩ :=
      lowCleanBlockHitCount_eq_filter_of_inj (by omega) blocks hblocks hm_eq x hx_inj
    have hslice := uniformOn_subset_singleton_hit_prob_le hs11 rfl blocks
      hblocks.pairwise_disjoint (fun i ↦ (hblocks.card_eq i).trans hm_eq) hL_card
    have hpre_eq : Prod.mk x ⁻¹' E = {S : {S : Finset (Fin n) // S.card = s} |
        (s : ℝ) / (31 / 10 : ℝ) < (((Finset.univ.filter fun t : Fin k ↦ t.1 < s + 1).image
          (Tuple.sort fun i ↦ blockSampleMean (blocks i) x) |>.filter
            fun i ↦ (blocks i ∩ S.1).Nonempty).card : ℝ)} := by
      ext S; simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, ← hs_eq, hhit_eq S.1 S.2]
      convert Iff.rfl
    have h1 := ENNReal.ofReal_le_ofReal hslice
    rw [← hpre_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1; exact hx h1
  have hle_bd : uniformAttackMeasure p n s E ≤ ENNReal.ofReal bd := by
    rw [uniformAttackMeasure_def, Measure.prod_apply hE]
    exact (lintegral_mono_ae hae).trans (by simp)
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_bd).trans
    (ENNReal.toReal_ofReal (by dsimp [bd]; positivity)).le).trans_lt hbd_lt

/-! ### Erratum E5: Theorem 3.4 Unnormalized Skewness / `p`-Dependent `α_max` -/

/-- Erratum E5 (`paper.tex:339-347`, Theorem 3.4): without a standardized third-moment bound
`absCentralMoment p 3 ≤ K * distStdDev p ^ 3`, NO choice of `(p₀, C, α_max)` can hold
uniformly over all `p ∈ MemFiniteMomentClass 3`. For every `γ ∈ (2, 5 / 2]` and any proposed
`(p₀, C, α_max)`, taking `δ = 1`, `n` sufficiently large, `k = heavyTailBlockCount n α δ γ`, and
the symmetric 3-point distribution `p_q = (1 - q) δ_0 + (q / 2) δ_{-1/√q} + (q / 2) δ_{1/√q}` with
small `q` forces `MoM = 0` with probability `≥ 1 - p₀ / 2` under EVERY `α`-contaminated attack. -/
theorem counterexample_thm34_p_dependent_alpha_max {γ : ℝ} (hγ2 : 2 < γ) (hγ5 : γ ≤ 5 / 2)
    {p₀ C α_max : ℝ} (hp₀ : 0 < p₀) (hC : 0 < C) (hα_max : 0 < α_max) :
    ∃ (n k : ℕ) (_ : NeZero k) (α δ : ℝ) (blocks : Fin k → Finset (Fin n)) (p : Measure ℝ),
      1 ≤ n ∧ k ≤ n ∧ 1 / (n : ℝ) ≤ α ∧ α < α_max ∧
      2 * Real.exp (-(1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ)) ≤ δ ∧ δ ≤ 1 ∧
      k = heavyTailBlockCount n α δ γ ∧ IsDisjointBlockFamily blocks ∧
      MemFiniteMomentClass 3 p ∧ distMean p = 0 ∧ distStdDev p = 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {Xstar X : Fin n → Ω → ℝ}, IsAlphaContaminated p α Xstar X P →
        P.real {ω | C * distStdDev p * Real.sqrt α ≤
          |medianOfMeans blocks (X · ω) - distMean p|} < p₀ := by
  let α : ℝ := min (α_max / 2) (1 / 10); let u : ℝ := 1 / 2 - 1 / γ; let δ : ℝ := 1
  have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
  have hα_lt_max : α < α_max := (min_le_left _ _).trans_lt (by linarith)
  have hα_le_10 : α ≤ 1 / 10 := min_le_right _ _
  have hu_pos : 0 < u := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hγ2)
  obtain ⟨n, hn_ge⟩ : ∃ n : ℕ, max (1 / α) (1 / (u ^ 2 * γ * α)) + 10 ≤ (n : ℝ) :=
    ⟨⌈max (1 / α) (1 / (u ^ 2 * γ * α)) + 10⌉₊, Nat.le_ceil _⟩
  have hn_ge10 : 10 ≤ n := by
    have h0 : 0 < max (1 / α) (1 / (u ^ 2 * γ * α)) :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    exact_mod_cast (by linarith : (10 : ℝ) ≤ (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n_le_α : 1 / (n : ℝ) ≤ α := by
    have : 1 / α ≤ (n : ℝ) := by linarith [le_max_left (1 / α) (1 / (u ^ 2 * γ * α))]
    exact (div_le_iff₀ hn_pos).mpr ((div_le_iff₀ hα_pos).mp this |>.trans_eq (by ring))
  have hγαn_ge : 1 ≤ u ^ 2 * γ * α * (n : ℝ) := by
    have h1 : 1 / (u ^ 2 * γ * α) ≤ (n : ℝ) := by
      linarith [le_max_right (1 / α) (1 / (u ^ 2 * γ * α))]
    exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (by ring)
  have hδ_lo : 2 * Real.exp (-u ^ 2 * γ * α * (n : ℝ)) ≤ δ := by
    have h := (Real.exp_le_exp.mpr (by linarith : -u ^ 2 * γ * α * (n : ℝ) ≤ -1)).trans
      (exp_neg_le_inv_add_one zero_le_one)
    dsimp [δ]; linarith only [h]
  let k : ℕ := heavyTailBlockCount n α δ γ
  have hk_eq_ceil : k = ⌈γ * α * (n : ℝ)⌉₊ := by
    dsimp [k]; rw [heavyTailBlockCount_def, max_eq_right_iff]
    exact Nat.ceil_mono ((div_le_iff₀ (pow_pos hu_pos 2)).mpr (by
      rw [show 2 / δ = 2 by norm_num [δ]]
      linarith [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2) |>.mpr
        (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1), hγαn_ge]))
  have hk1 : 1 ≤ k := heavyTailBlockCount_pos n α (by norm_num [δ]) (by norm_num [δ]) hγ2
  have : NeZero k := ⟨Nat.ne_of_gt hk1⟩
  have hkn : k ≤ n := by
    rw [hk_eq_ceil, Nat.ceil_le]
    have hγα_le : γ * α ≤ 1 / 4 := by nlinarith
    have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge10
    nlinarith
  have h2αn : 2 * α * (n : ℝ) < (k : ℝ) := by
    have hle : γ * α * (n : ℝ) ≤ (k : ℝ) := by rw [hk_eq_ceil]; exact Nat.le_ceil _
    nlinarith [mul_pos hα_pos hn_pos]
  let blocks : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.image fun l : Fin (n / k) ↦
    ⟨i.1 * (n / k) + l.1, by have hkm := Nat.mul_div_le n k; nlinarith [i.2, l.2]⟩
  let q : ℝ := min (p₀ / (2 * (n : ℝ))) (1 / 2)
  have hq_pos : 0 < q := lt_min (by positivity) (by norm_num)
  have hq_le : q ≤ 1 / 2 := min_le_right _ _; let a : ℝ := 1 / Real.sqrt q
  have hqa2 : q * a ^ 2 = 1 := by
    dsimp [a]; rw [one_div, inv_pow, Real.sq_sqrt hq_pos.le, mul_inv_cancel₀ hq_pos.ne']
  let p : Measure ℝ := symThreePoint q a
  obtain ⟨_, hmem3, hmean_p, hstd_p, _, hp_ne0⟩ := symThreePoint_props (s := 3)
    hq_pos (hq_le.trans (by norm_num)) (by dsimp [a]; positivity) hqa2 (by norm_num)
  change distMean p = 0 at hmean_p; change distStdDev p = 1 at hstd_p
  change p.real ({0} : Set ℝ)ᶜ = q at hp_ne0
  refine ⟨n, k, inferInstance, α, δ, blocks, p, by omega, hkn, h1n_le_α, hα_lt_max,
    hδ_lo, by norm_num [δ], rfl, isDisjointBlockFamily_chunks, hmem3, hmean_p, hstd_p, ?_⟩
  intro Ω _ P _ Xstar X hcont; classical
  have hblocks : IsDisjointBlockFamily blocks := isDisjointBlockFamily_chunks
  let E₀ : Set Ω := {ω : Ω | ∀ j : Fin n, Xstar j ω = 0}
  have hE₀c_prob : P.real E₀ᶜ ≤ p₀ / 2 := by
    have hE₀c_sub : E₀ᶜ ⊆ ⋃ j : Fin n, {ω : Ω | Xstar j ω ≠ 0} := fun ω hω ↦ by
      simp only [E₀, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      exact Set.mem_iUnion.mpr hω
    have hterm (j : Fin n) : P.real {ω : Ω | Xstar j ω ≠ 0} = q := by
      change P.real (Xstar j ⁻¹' ({0} : Set ℝ)ᶜ) = q
      rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hcont.hasLaw_clean j).aemeasurable
        (measurableSet_singleton 0).compl, (hcont.hasLaw_clean j).map_eq, ← measureReal_def,
        hp_ne0]
    have hle_sum := (measureReal_mono hE₀c_sub).trans
      (measureReal_iUnion_fintype_le (μ := P) fun j : Fin n ↦ {ω : Ω | Xstar j ω ≠ 0})
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_sum
    exact hle_sum.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne']))
  have hbad_sub : {ω : Ω | C * distStdDev p * Real.sqrt α ≤
      |medianOfMeans blocks (X · ω) - distMean p|} ⊆ E₀ᶜ := by
    intro ω hω; by_contra hωE₀
    simp only [E₀, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hωE₀
    have hcard_ne : ((Finset.univ.filter fun j : Fin n ↦ X j ω ≠ 0).card : ℝ) ≤ α * (n : ℝ) := by
      convert isSampleAlphaContaminated_iff_card_ne_le.mp (hcont.contaminated_bound ω) using 3
      ext j; simp [hωE₀ j]
    have hbad_j : (Finset.univ.filter fun j : Fin n ↦ X j ω ≠ 0).card ≤ (k - 1) / 2 := by
      have : (2 : ℕ) * (Finset.univ.filter fun j : Fin n ↦ X j ω ≠ 0).card < k := by
        exact_mod_cast (by linarith :
          (2 : ℝ) * ((Finset.univ.filter fun j : Fin n ↦ X j ω ≠ 0).card : ℝ) < (k : ℝ))
      omega
    let J := Finset.univ.filter fun j : Fin n ↦ X j ω ≠ 0
    let Bzero := Finset.univ.filter fun i : Fin k ↦ ∀ j ∈ blocks i, X j ω = 0
    have hBnz_le : (Finset.univ \ Bzero).card ≤ J.card := by
      have hmap : ∀ i ∈ Finset.univ \ Bzero, ∃ j ∈ J, j ∈ blocks i := fun i hi ↦ by
        simp only [Bzero, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          not_forall] at hi
        rcases hi with ⟨j, hjB, hj0⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩, hjB⟩
      let f (i : Fin k) : Fin n :=
        if hi : i ∈ Finset.univ \ Bzero then (hmap i hi).choose else ⟨0, by omega⟩
      have hf (i : Fin k) (hi : i ∈ Finset.univ \ Bzero) : f i ∈ J ∧ f i ∈ blocks i := by
        dsimp [f]; rw [dite_eq_left hi]; exact (hmap i hi).choose_spec
      refine Finset.card_le_card_of_injOn f (fun i hi ↦ (hf i hi).1) fun i₁ h₁ i₂ h₂ heq ↦ ?_
      by_contra hne
      exact Finset.disjoint_left.mp (hblocks.pairwise_disjoint hne) (hf i₁ h₁).2
        (heq ▸ (hf i₂ h₂).2)
    have hBnz_bd : (Finset.univ \ Bzero).card ≤ (k - 1) / 2 :=
      hBnz_le.trans (by simpa [J] using hbad_j)
    have hBzero_ge : (k - 1) / 2 < Bzero.card := by
      have hsub := Finset.card_le_univ Bzero
      have hsdiff : (Finset.univ \ Bzero).card = k - Bzero.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      simp only [Fintype.card_fin] at hsub; omega
    have hmean_zero (i : Fin k) (hi : i ∈ Bzero) : blockSampleMean (blocks i) (X · ω) = 0 := by
      rw [blockSampleMean_def, Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.mp hi).2 j hj,
        mul_zero]
    have hmom_le0 : medianOfMeans blocks (X · ω) ≤ 0 := by
      rw [medianOfMeans_def, TauCeti.orderStatistic_le_iff, val_momMedianIndex]
      exact hBzero_ge.trans_le (Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmean_zero i hi).le⟩)
    have hmom_ge0 : 0 ≤ medianOfMeans blocks (X · ω) := by
      rw [medianOfMeans_def]; by_contra hlt; push Not at hlt
      rw [TauCeti.orderStatistic_lt_iff, val_momMedianIndex] at hlt
      have hsub : (Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) (X · ω) < 0) ⊆
          Finset.univ \ Bzero := fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiB ↦
        (lt_irrefl (0 : ℝ)) ((hmean_zero i hiB) ▸ (Finset.mem_filter.mp hi).2)⟩
      have hle_nz := (Finset.card_le_card hsub).trans hBnz_bd; omega
    simp only [Set.mem_ofPred_eq, le_antisymm hmom_le0 hmom_ge0, hmean_p, hstd_p, sub_zero,
      abs_zero, mul_one] at hω
    linarith [mul_pos hC (Real.sqrt_pos.mpr hα_pos)]
  exact ((measureReal_mono hbad_sub).trans hE₀c_prob).trans_lt (by linarith)


end Papers.arxiv_2510_07867
