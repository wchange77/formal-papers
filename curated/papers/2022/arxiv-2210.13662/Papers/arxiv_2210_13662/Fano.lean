module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan Guo, Alexandre Sablayrolles, Maziar
   Sanjabi, "Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A
   Lesson From Fano", arXiv:2210.13662 (v2), https://arxiv.org/abs/2210.13662. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13662.DataReconstruction

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fano's Inequality, MAP Optimality, and Algorithm 1 Advantage Bounds

This module formalizes finite-output MAP estimator optimality (Sections 3, 6.1, 6.2, and
Appendices A.2–A.3), Section 4 (`Algorithm 1` , using parameter
$\mu$), and Section 5.1 (uniform-prior monotonicity in $M$, logarithmic scaling, and comparison
with Salamatian et al., 2020) of Chuan Guo, Alexandre Sablayrolles, and Maziar Sanjabi,
*"Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A Lesson From
Fano"* (`arXiv:2210.13662v2`), under standard Lean axioms. Sason–Verdú generalized Fano bounds
(Appendix A.1 and Algorithm 2) are formalized in `Papers.arxiv_2210_13662.GeneralizedFano`, and
generalized randomized response and Fano tightness (Section 5.2 and Appendix A.2) are formalized in
`Papers.arxiv_2210_13662.RandomizedResponse`.

## Main declarations

- **Finite-alphabet joint probability expansions and MAP estimator optimality**:
  - `attackSuccessProb_eq_sum`, `attackErrorProb_eq_sum`: sum expansions of adversary success and
    error probabilities on finite input and output spaces.
  - `mapEstimator`, `mapEstimator_def`, `le_mapEstimator_joint`,
    `attackSuccessProb_le_mapEstimator`, `baselineSuccessProb_le_attackSuccessProb_mapEstimator`,
    `attackAdvantage_mapEstimator_nonneg`:
    maximum a posteriori (MAP) estimator on finite output spaces and its Bayes optimality among all
    deterministic estimators.
- **Fano's inequality in the data reconstruction game (Section 4 & Algorithm 1)**:
  - `condEntropy_le_binEntropy_add_error_mul_log`, `shannonEntropy_sub_mutualInfoReal_le_fano`,
    `shannonEntropy_sub_mutualInfoReal_le_fano_rand`: Fano's inequality for discrete and general
    (including continuous) mechanism output spaces and for both deterministic and randomized
    adversaries.
  - `fanoFunc`, `fanoEpsFunc`, `fanoEpsFunc_eq_fanoFunc`, `fanoFunc_eq_explicit`,
    `fanoEpsFunc_eq_explicit`, `fanoFunc_attackErrorProb_nonpos`,
    `fanoEpsFunc_attackErrorProb_nonpos`, `fanoEpsFunc_randAttackErrorProb_nonpos`: Fano
    constraint functions $f(t)$ and $f_\mu(t)$ (formalized with parameter `ε`).
  - `hasDerivAt_fanoEpsFunc`, `deriv_fanoEpsFunc`, `deriv_fanoEpsFunc_nonneg_iff`,
    `deriv_fanoEpsFunc_nonpos_iff`, `continuous_fanoEpsFunc`, `strictAntiOn_fanoEpsFunc`,
    `strictMonoOn_fanoEpsFunc`, `fanoEpsFunc_zero`, `fanoEpsFunc_zero_pos_iff`,
    `fanoEpsFunc_one_sub_inv`, `fanoEpsFunc_one_sub_inv_nonpos`: calculus, monotonicity, and
    endpoint properties of $f_\mu(t)$.
  - `fanoMinError`, `fanoMinError_mem_Icc`, `fanoEpsFunc_fanoMinError_nonpos`,
    `fanoMinError_eq_zero_of_le`, `fanoEpsFunc_fanoMinError_eq_zero`,
    `fanoMinError_eq_of_fanoEpsFunc_eq_zero`, `fanoMinError_pos`,
    `fanoMinError_le_of_fanoEpsFunc_nonpos`, `fanoEpsFunc_le_zero_iff_fanoMinError_le`,
    `zero_lt_fanoEpsFunc_iff_lt_fanoMinError`, `fanoMinError_eq_sInf_Icc_zero_one`,
    `fanoMinError_le_attackErrorProb`, `fanoMinError_le_randAttackErrorProb`, `fanoBisect`,
    `fanoBisect_zero`, `fanoBisect_succ`, `fanoBisect_invariant`,
    `abs_fanoBisect_mid_sub_fanoMinError_le`, `condFanoMinError`,
    `condFanoMinError_eq_sInf_Icc_zero_one`, `fanoMinError_le_condFanoMinError`,
    `condFanoMinError_le_attackErrorProb`, `attackAdvantage_le_condFanoAdvantage`: minimum feasible
    error probabilities $t^*$ for $f$ and $f_\mu$, explicit Algorithm 1 binary search invariant and
    midpoint convergence on $[0, 1 - 1/M]$, Eq. 5 conditional Fano advantage bound, and the sharp
    ordering $t^*_\mu \le t^*$.
  - `fanoAdvantageBound`, `fanoAdvantageBound_of_le`, `fanoAdvantageBound_of_lt`,
    `fanoAdvantageBound_eq_advantageFromError`, `attackAdvantage_le_fanoAdvantageBound`,
    `randAttackAdvantage_le_fanoAdvantageBound`, `fanoAdvantageBound_nontrivial_witness`,
    `fanoMinError_anti_eps`, `fanoAdvantageBound_mono_eps`, `fanoAdvantageBound_uniform_anti_card`,
    `fanoAdvantageBound_uniform_le_closedForm`, `fanoAdvantageBound_uniform_lt_closedForm`,
    `uniform_log_scaling_attackErrorProb_ge`, `uniform_log_scaling_attackAdvantage_le`,
    `randAttackAdvantage_uniform_log_scaling_le`, `tendsto_fanoAdvantageBound_uniform_mul_log`:
    Algorithm 1 Fano advantage upper bound for deterministic and randomized adversaries,
    non-degenerate witness, monotonicity in $\mu$ and cardinality $M$, comparison with the
    Salamatian et al. (2020) closed-form bound, and uniform-prior $O(\log M)$ scaling.

## Source correspondence

- Sections 3, 6.1, 6.2 & Appendices A.2–A.3
  (`sections/data_reconstruction.tex`,
  `sections/experiment.tex:15-22,62`, `sections/appendix.tex:80,96-100`):
  - Finite-output MAP estimator optimality: `mapEstimator`, `mapEstimator_def`,
    `le_mapEstimator_joint`, `attackSuccessProb_le_mapEstimator`,
    `baselineSuccessProb_le_attackSuccessProb_mapEstimator`, `attackAdvantage_mapEstimator_nonneg`.
- Section 4 (`sections/fano.tex`):
  - Fano's inequality (, Eq. 3):
    `condEntropy_le_binEntropy_add_error_mul_log`, `shannonEntropy_sub_mutualInfoReal_le_fano`,
    `shannonEntropy_sub_mutualInfoReal_le_fano_rand`.
  - Fano functions and optimization (, Eq. 4;
    , Eq. 5; , Eq. 6 with parameter $\mu$):
    `fanoFunc`, `fanoEpsFunc`, `fanoFunc_eq_explicit`, `fanoEpsFunc_eq_explicit`,
    `fanoFunc_attackErrorProb_nonpos`, `fanoEpsFunc_attackErrorProb_nonpos`,
    `fanoEpsFunc_randAttackErrorProb_nonpos`, `fanoMinError`, `fanoMinError_eq_sInf_Icc_zero_one`,
    `condFanoMinError`, `condFanoMinError_eq_sInf_Icc_zero_one`,
    `fanoMinError_le_condFanoMinError`, `condFanoMinError_le_attackErrorProb`,
    `attackAdvantage_le_condFanoAdvantage`.
  - Derivative and monotonicity of $f_\mu(t)$ (Eq. 7, `sections/fano.tex:57-61`):
    `hasDerivAt_fanoEpsFunc`, `deriv_fanoEpsFunc`, `deriv_fanoEpsFunc_nonneg_iff`,
    `deriv_fanoEpsFunc_nonpos_iff`, `strictAntiOn_fanoEpsFunc`, `strictMonoOn_fanoEpsFunc`.
  - Algorithm 1 ( in `sections/fano.tex:63-78`):
    `fanoEpsFunc_zero`, `fanoEpsFunc_one_sub_inv`, `fanoEpsFunc_one_sub_inv_nonpos`,
    `fanoMinError_mem_Icc`, `fanoEpsFunc_fanoMinError_nonpos`, `fanoEpsFunc_fanoMinError_eq_zero`,
    `fanoMinError_le_of_fanoEpsFunc_nonpos`, `fanoEpsFunc_le_zero_iff_fanoMinError_le`,
    `zero_lt_fanoEpsFunc_iff_lt_fanoMinError`, `fanoMinError_le_attackErrorProb`,
    `fanoMinError_le_randAttackErrorProb`, `fanoBisect`, `fanoBisect_zero`, `fanoBisect_succ`,
    `fanoBisect_invariant`, `abs_fanoBisect_mid_sub_fanoMinError_le`, `fanoAdvantageBound`,
    `attackAdvantage_le_fanoAdvantageBound`, `randAttackAdvantage_le_fanoAdvantageBound`,
    `fanoAdvantageBound_nontrivial_witness`.
  - Salamatian et al. (2020) closed-form comparison (`sections/fano.tex:49`,
    `sections/experiment.tex:13,21`):
    `fanoAdvantageBound_uniform_le_closedForm`, `fanoAdvantageBound_uniform_lt_closedForm`.
- Section 5.1 (`sections/bounds.tex:27-32`):
  - Monotonicity and uniform-prior $\epsilon \approx c \log M$ scaling:
    `fanoMinError_anti_eps`, `fanoAdvantageBound_mono_eps`, `fanoAdvantageBound_uniform_anti_card`,
    `uniform_log_scaling_attackErrorProb_ge`, `uniform_log_scaling_attackAdvantage_le`,
    `randAttackAdvantage_uniform_log_scaling_le`, `tendsto_fanoAdvantageBound_uniform_mul_log`,
    `fanoAdvantageBound_uniform_fin4_lt_fin2_at_half_log`,
    `fanoAdvantageBound_uniform_fin2_ne_fin4_at_half_log`.

## Formalization notes

See `Papers/arxiv_2210_13662/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2210_13662/Errata.lean` for the counterexamples and sharp repairs concerning the
reversed inequality $t^* \le \min \{t \in [0, 1] : f_\mu(t) \le 0\}$ in Section 4
(`sections/fano.tex:56`, `arXiv:2210.13662v2`) and the reverse algebraic implication in Section 5.1
(`sections/bounds.tex:29-30`, `arXiv:2210.13662v2`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_13662

/-! ### Finite-Alphabet Joint Measure Helpers and MAP Estimator Optimality -/

section FiniteJointHelpers

variable {ι Y : Type*}
private lemma measureReal_eq_sum_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) :
    μ.real S = ∑ ω : Ω, S.indicator (fun a ↦ μ.real {a}) ω := by
  classical
  conv_lhs => rw [show S = ((Finset.univ.filter (· ∈ S) : Finset Ω) : Set Ω) by ext x; simp]
  rw [Measure.real, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx, Measure.real]
private lemma compProd_singleton [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure ι) [SFinite μ] (κ : Kernel ι Y) [IsSFiniteKernel κ] (x : ι) (y : Y) :
    (μ ⊗ₘ κ) {(x, y)} = μ {x} * κ x {y} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [mul_comm]
private lemma compProd_real_singleton [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (x : ι) (y : Y) :
    (p.toMeasure ⊗ₘ κ).real {(x, y)} = (p x).toReal * (κ x {y}).toReal := by
  rw [Measure.real, compProd_singleton, p.toMeasure_apply_singleton x (measurableSet_singleton x),
    ENNReal.toReal_mul]
private lemma snd_compProd_real_singleton [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (y : Y) :
    (p.toMeasure ⊗ₘ κ).snd.real {y} = ∑ x : ι, (p x).toReal * (κ x {y}).toReal := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
    show Prod.snd ⁻¹' ({y} : Set Y) =
      ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (ι × Y)) : Set (ι × Y)) by
      ext ⟨x', y'⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Measure.real, compProd_real_singleton]
/-- On finite input and output spaces, the adversary success probability expands as the sum over $y
\in Y$ of $\mathbf{p}_{\hat{g}(y)} \kappa(\hat{g}(y), \{y\})$. -/
theorem attackSuccessProb_eq_sum [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (gHat : Y → ι) :
    attackSuccessProb p κ gHat = ∑ y : Y, (p (gHat y)).toReal * (κ (gHat y) {y}).toReal := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [attackSuccessProb_def, measureReal_eq_sum_singleton, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (gHat y)]
  · simp [compProd_real_singleton]
  · intro x _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
  · intro h; exact absurd (Finset.mem_univ (gHat y)) h
/-- On finite input and output spaces, the adversary error probability expands as the sum over $y
\in Y$ and $x \ne \hat{g}(y)$ of $\mathbf{p}_x \kappa(x, \{y\})$. -/
theorem attackErrorProb_eq_sum [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (gHat : Y → ι) :
    attackErrorProb p κ gHat =
      ∑ y : Y, ∑ x ∈ Finset.univ.erase (gHat y), (p x).toReal * (κ x {y}).toReal := by
  classical
  rw [attackErrorProb_def, measureReal_eq_sum_singleton, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (gHat y))]
  have h0 : ({z : ι × Y | gHat z.2 ≠ z.1} : Set (ι × Y)).indicator
      (fun a ↦ (p.toMeasure ⊗ₘ κ).real {a}) (gHat y, y) = 0 := by simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hne : gHat y ≠ x := (Finset.ne_of_mem_erase hx).symm
  rw [Set.indicator_of_mem (by simp [hne]), compProd_real_singleton]

/-- **Maximum a posteriori (MAP) estimator** on finite candidate spaces: given prior $p$, kernel
$\kappa$, and observation $y$, selects a candidate $x \in \iota$ maximizing the joint probability
$\mathbf{p}_x\,\kappa(x, \{y\}) = \mathbb{P}(Y = y)\,\mathbb{P}(X = x \mid Y = y)$. -/
noncomputable def mapEstimator [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSpace Y]
    (p : PMF ι) (κ : Kernel ι Y) (y : Y) : ι :=
  (Finset.exists_max_image Finset.univ (fun x : ι ↦ (p x).toReal * (κ x {y}).toReal)
    Finset.univ_nonempty).choose
/-- Definitional unfolding of `mapEstimator`. -/
lemma mapEstimator_def [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSpace Y]
    (p : PMF ι) (κ : Kernel ι Y) (y : Y) :
    mapEstimator p κ y =
      (Finset.exists_max_image Finset.univ (fun x : ι ↦ (p x).toReal * (κ x {y}).toReal)
        Finset.univ_nonempty).choose := by rfl
/-- Pointwise joint-probability optimality of `mapEstimator`: for every $x \in \iota$ and $y \in Y$,
$\mathbf{p}_x\,\kappa(x, \{y\}) \le \mathbf{p}_{\hat{g}_{\mathrm{MAP}}(y)}\,
\kappa(\hat{g}_{\mathrm{MAP}}(y), \{y\})$. -/
theorem le_mapEstimator_joint [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSpace Y]
    (p : PMF ι) (κ : Kernel ι Y) (x : ι) (y : Y) :
    (p x).toReal * (κ x {y}).toReal ≤
      (p (mapEstimator p κ y)).toReal * (κ (mapEstimator p κ y) {y}).toReal := by
  rw [mapEstimator_def]
  exact (Finset.exists_max_image Finset.univ (fun z : ι ↦ (p z).toReal * (κ z {y}).toReal)
    Finset.univ_nonempty).choose_spec.2 x (Finset.mem_univ x)
/-- **Bayes optimality of the MAP estimator on finite output spaces**: no estimator $\hat{g} : Y \to
\iota$ achieves a higher reconstruction success probability than `mapEstimator p κ`. -/
theorem attackSuccessProb_le_mapEstimator
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (gHat : Y → ι) :
    attackSuccessProb p κ gHat ≤ attackSuccessProb p κ (mapEstimator p κ) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [attackSuccessProb_eq_sum, attackSuccessProb_eq_sum]
  exact Finset.sum_le_sum fun y _ ↦ le_mapEstimator_joint p κ (gHat y) y
/-- The MAP estimator always achieves at least the prior-only baseline success probability
$p^* = \max_m \mathbf{p}_m$. -/
theorem baselineSuccessProb_le_attackSuccessProb_mapEstimator
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    baselineSuccessProb p ≤ attackSuccessProb p κ (mapEstimator p κ) := by
  obtain ⟨m₀, hm₀⟩ := exists_eq_baselineSuccessProb p
  calc baselineSuccessProb p
      = (p m₀).toReal := hm₀.symm
    _ = attackSuccessProb p κ (fun _ ↦ m₀) := (attackSuccessProb_const p κ m₀).symm
    _ ≤ attackSuccessProb p κ (mapEstimator p κ) :=
        attackSuccessProb_le_mapEstimator p κ (fun _ ↦ m₀)
/-- Whenever $p^* < 1$, the MAP estimator achieves nonnegative reconstruction advantage
$0 \le \mathrm{Adv}(p, \kappa, \hat{g}_{\mathrm{MAP}})$. -/
theorem attackAdvantage_mapEstimator_nonneg
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p : PMF ι} (hp : baselineSuccessProb p < 1) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    0 ≤ attackAdvantage p κ (mapEstimator p κ) :=
  attackAdvantage_nonneg_of_baseline_le
    (baselineSuccessProb_le_attackSuccessProb_mapEstimator p κ) hp
end FiniteJointHelpers

/-! ### Section 4: Fano's Inequality and Algorithm 1 Advantage Bound -/

section FanoInequalityAndAlgorithm1

variable {ι Y : Type*}
/-- **Fano's inequality in the discrete data reconstruction game (Eq. 3)**: for a candidate space
$\iota$ with $|\iota| \ge 2$, a prior $p : \mathrm{PMF}\,\iota$, a finite-output Markov mechanism
kernel $\kappa : \iota \leadsto Y$, and a measurable estimator $\hat{g} : Y \to \iota$ with error
probability $t = \mathbb{P}(\hat{g}(h) \ne k)$, $H(X \mid Y) \le h_{\mathrm{bin}}(t) + t
\log(|\iota| - 1)$. -/
theorem condEntropy_le_binEntropy_add_error_mul_log
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {gHat : Y → ι} (hg : Measurable gHat) :
    InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ) ≤
      Real.binEntropy (attackErrorProb p κ gHat) +
        attackErrorProb p κ gHat * Real.log ((Fintype.card ι : ℝ) - 1) := by
  have h := InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log hcard
    (P := p.toMeasure ⊗ₘ κ) (U := Prod.fst) (V := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable hg
  simpa [InformationTheory.condEntropyRVReal_def, Measure.map_id, attackErrorProb_def] using h
/-- **Fano's mutual-information inequality on an arbitrary measurable output space**: for any
candidate space $\iota$ with $|\iota| \ge 2$, any prior $p : \mathrm{PMF}\,\iota$, any Markov
mechanism kernel $\kappa : \iota \leadsto Y$ into an arbitrary measurable space $Y$ (discrete or
continuous), and any measurable estimator $\hat{g} : Y \to \iota$, $H(p) - I(X; Y) \le
h_{\mathrm{bin}}(t) + t \log(|\iota| - 1)$, where $t = \mathbb{P}(\hat{g}(h) \ne k)$ is the
adversary's error probability. -/
theorem shannonEntropy_sub_mutualInfoReal_le_fano
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {gHat : Y → ι} (hg : Measurable gHat) :
    InformationTheory.pmfShannonEntropyReal p - mutualInfoReal p κ ≤
      Real.binEntropy (attackErrorProb p κ gHat) +
        attackErrorProb p κ gHat * Real.log ((Fintype.card ι : ℝ) - 1) := by
  let κHat : Kernel ι ι := Kernel.deterministic gHat hg ∘ₖ κ
  have hmi_le : mutualInfoReal p κHat ≤ mutualInfoReal p κ := by
    rw [mutualInfoReal_def, mutualInfoReal_def]
    exact ENNReal.toReal_mono (channelMutualInfo_pmf_ne_top p κ)
      (channelMutualInfo_comp_le p κ (Kernel.deterministic gHat hg))
  have herr_eq : attackErrorProb p κHat id = attackErrorProb p κ gHat :=
    (randAttackErrorProb_eq_attackErrorProb_id p κ
      (Kernel.deterministic gHat hg)).symm.trans (randAttackErrorProb_deterministic p κ hg)
  have hfano := condEntropy_le_binEntropy_add_error_mul_log hcard p κHat measurable_id
  rw [condEntropyReal_compProd_eq p κHat, herr_eq] at hfano; linarith
/-- **Fano's mutual-information inequality for randomized adversaries on an arbitrary measurable
output space**: for $|\iota| \ge 2$, any prior $p : \mathrm{PMF}\,\iota$, any Markov mechanism
kernel $\kappa : \iota \leadsto Y$, and any Markov decision kernel $\mathrm{adv} : Y \leadsto
\iota$, $H(p) - I(X; Y) \le h_{\mathrm{bin}}(t) + t \log(|\iota| - 1)$, where $t$ is the
randomized adversary's error probability `randAttackErrorProb p κ adv`. -/
theorem shannonEntropy_sub_mutualInfoReal_le_fano_rand
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    InformationTheory.pmfShannonEntropyReal p - mutualInfoReal p κ ≤
      Real.binEntropy (randAttackErrorProb p κ adv) +
        randAttackErrorProb p κ adv * Real.log ((Fintype.card ι : ℝ) - 1) := by
  have hmi_le : mutualInfoReal p (adv ∘ₖ κ) ≤ mutualInfoReal p κ := by
    rw [mutualInfoReal_def, mutualInfoReal_def]
    exact ENNReal.toReal_mono (channelMutualInfo_pmf_ne_top p κ) (channelMutualInfo_comp_le p κ adv)
  have hfano := shannonEntropy_sub_mutualInfoReal_le_fano hcard p (adv ∘ₖ κ) measurable_id
  rw [← randAttackErrorProb_eq_attackErrorProb_id] at hfano
  linarith
/-- **Fano constraint function (Eq. 4)** $f(t) = H_{\mathrm{cond}} - h_{\mathrm{bin}}(t) -
t \log(M - 1)$ associated with conditional entropy $H_{\mathrm{cond}} = H(X \mid Y)$ and $M$
candidate hypotheses. -/
noncomputable def fanoFunc (hCond : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  hCond - Real.binEntropy t - t * Real.log ((M : ℝ) - 1)
/-- Definitional unfolding of `fanoFunc`. -/
lemma fanoFunc_def (hCond : ℝ) (M : ℕ) (t : ℝ) :
    fanoFunc hCond M t = hCond - Real.binEntropy t - t * Real.log ((M : ℝ) - 1) := by rfl
/-- **$\mu$-MI-DP Fano constraint function (Eq. 6)** $f_\mu(t) = H_{\mathrm{prior}} - \mu -
h_{\mathrm{bin}}(t) - t \log(M - 1)$ (formalized with parameter `ε`) associated with prior entropy
$H_{\mathrm{prior}} = H(X)$, mutual information bound $I(X; Y) \le \epsilon$, and $M$ candidate
hypotheses. -/
noncomputable def fanoEpsFunc (hPrior ε : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  hPrior - ε - Real.binEntropy t - t * Real.log ((M : ℝ) - 1)
/-- Definitional unfolding of `fanoEpsFunc`. -/
lemma fanoEpsFunc_def (hPrior ε : ℝ) (M : ℕ) (t : ℝ) :
    fanoEpsFunc hPrior ε M t = hPrior - ε - Real.binEntropy t - t * Real.log ((M : ℝ) - 1) := by rfl
/-- Compatibility between `fanoEpsFunc` and `fanoFunc`: $f_\epsilon(t)$ is `fanoFunc` evaluated at
the conditional entropy lower bound $H_{\mathrm{prior}} - \epsilon$. -/
@[grind =] theorem fanoEpsFunc_eq_fanoFunc (hPrior ε : ℝ) (M : ℕ) (t : ℝ) :
    fanoEpsFunc hPrior ε M t = fanoFunc (hPrior - ε) M t := by rfl
/-- Explicit logarithmic expansion of `fanoFunc`: $f(t) = H_{\mathrm{cond}} + t \log t + (1 - t)
\log(1 - t) - t \log(M - 1)$. -/
theorem fanoFunc_eq_explicit (hCond : ℝ) (M : ℕ) (t : ℝ) : fanoFunc hCond M t =
      hCond + t * Real.log t + (1 - t) * Real.log (1 - t) - t * Real.log ((M : ℝ) - 1) := by
  rw [fanoFunc_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]; ring
/-- Explicit logarithmic expansion of `fanoEpsFunc`: $f_\epsilon(t) = H_{\mathrm{prior}} - \epsilon
+ t \log t + (1 - t) \log(1 - t) - t \log(M - 1)$. -/
theorem fanoEpsFunc_eq_explicit (hPrior ε : ℝ) (M : ℕ) (t : ℝ) : fanoEpsFunc hPrior ε M t =
      hPrior - ε + t * Real.log t + (1 - t) * Real.log (1 - t) - t * Real.log ((M : ℝ) - 1) := by
  rw [fanoEpsFunc_eq_fanoFunc, fanoFunc_eq_explicit]
/-- **Fano constraint $f(t) \le 0$ on the adversary's error probability**: on finite discrete input
and output spaces with $|\iota| \ge 2$, the error probability $t = \mathbb{P}(\hat{g}(h) \ne k)$ of
any measurable estimator $\hat{g}$ satisfies $f(t) \le 0$. -/
theorem fanoFunc_attackErrorProb_nonpos [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {gHat : Y → ι} (hg : Measurable gHat) :
    fanoFunc (InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ))
      (Fintype.card ι) (attackErrorProb p κ gHat) ≤ 0 := by
  rw [fanoFunc_def]; linarith [condEntropy_le_binEntropy_add_error_mul_log hcard p κ hg]
/-- **$\mu$-MI-DP Fano constraint $f_\mu(t) \le 0$ on the adversary's error probability**:
for any measurable output space $Y$, $|\iota| \ge 2$, any mechanism kernel $\kappa : \iota \leadsto
Y$ satisfying $\epsilon$-MI-DP with respect to $p$, and any measurable estimator $\hat{g} : Y \to
\iota$, the error probability $t = \mathbb{P}(\hat{g}(h) \ne k)$ satisfies $f_\epsilon(t) \le 0$. -/
theorem fanoEpsFunc_attackErrorProb_nonpos
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {ε : ℝ} (hMI : IsMutualInfoDP κ p ε) {gHat : Y → ι} (hg : Measurable gHat) :
    fanoEpsFunc (InformationTheory.pmfShannonEntropyReal p) ε
      (Fintype.card ι) (attackErrorProb p κ gHat) ≤ 0 := by
  rw [fanoEpsFunc_def]
  linarith [shannonEntropy_sub_mutualInfoReal_le_fano hcard p κ hg, hMI.mutualInfoReal_le]
/-- **$\mu$-MI-DP Fano constraint $f_\mu(t) \le 0$ for randomized adversaries**: for any
measurable output space $Y$, $|\iota| \ge 2$, any mechanism kernel $\kappa : \iota \leadsto Y$
satisfying $\epsilon$-MI-DP with respect to $p$, and any Markov decision kernel $\mathrm{adv} : Y
\leadsto \iota$, the randomized adversary error probability `randAttackErrorProb p κ adv` satisfies
$f_\epsilon(t) \le 0$. -/
theorem fanoEpsFunc_randAttackErrorProb_nonpos
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {ε : ℝ} (hMI : IsMutualInfoDP κ p ε) (adv : Kernel Y ι) [IsMarkovKernel adv] :
    fanoEpsFunc (InformationTheory.pmfShannonEntropyReal p) ε
      (Fintype.card ι) (randAttackErrorProb p κ adv) ≤ 0 := by
  rw [fanoEpsFunc_def]
  linarith [shannonEntropy_sub_mutualInfoReal_le_fano_rand hcard p κ adv, hMI.mutualInfoReal_le]
/-- Continuity of `fanoFunc hCond M`. -/
@[fun_prop] theorem continuous_fanoFunc (hCond : ℝ) (M : ℕ) : Continuous (fanoFunc hCond M) := by
  unfold fanoFunc; fun_prop
/-- Continuity of `fanoEpsFunc hPrior ε M`. -/
@[fun_prop]
theorem continuous_fanoEpsFunc (hPrior ε : ℝ) (M : ℕ) : Continuous (fanoEpsFunc hPrior ε M) := by
  unfold fanoEpsFunc; fun_prop
/-- **Derivative of $f_\mu(t)$ (Eq. 7, `sections/fano.tex:58`)**: for $t \notin \{0, 1\}$,
$f_\epsilon'(t) = \log t - \log(1 - t) - \log(M - 1)$. -/
theorem hasDerivAt_fanoEpsFunc (hPrior ε : ℝ) (M : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    HasDerivAt (fanoEpsFunc hPrior ε M)
      (Real.log t - Real.log (1 - t) - Real.log ((M : ℝ) - 1)) t := by
  unfold fanoEpsFunc
  have h1 : HasDerivAt (fun x : ℝ ↦ hPrior - ε - Real.binEntropy x)
      (-(Real.log (1 - t) - Real.log t)) t :=
    HasDerivAt.const_sub (hPrior - ε) (Real.hasDerivAt_binEntropy ht0 ht1)
  have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.log ((M : ℝ) - 1))
      (1 * Real.log ((M : ℝ) - 1)) t :=
    (hasDerivAt_id t).mul_const (Real.log ((M : ℝ) - 1))
  convert h1.sub h2 using 1; ring
/-- Pointwise `deriv` formula for `fanoEpsFunc` away from $0$ and $1$. -/
theorem deriv_fanoEpsFunc (hPrior ε : ℝ) (M : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    deriv (fanoEpsFunc hPrior ε M) t = Real.log t - Real.log (1 - t) - Real.log ((M : ℝ) - 1) :=
  (hasDerivAt_fanoEpsFunc hPrior ε M ht0 ht1).deriv
/-- **Sign characterization of $f_\epsilon'(t) \ge 0$**: for $M \ge 2$ and $t \in (0, 1)$, $\log t -
\log(1 - t) - \log(M - 1) \ge 0 \iff t \ge 1 - 1 / M$. -/
theorem deriv_fanoEpsFunc_nonneg_iff {M : ℕ} (hM : 2 ≤ M) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ Real.log t - Real.log (1 - t) - Real.log ((M : ℝ) - 1) ↔ 1 - (M : ℝ)⁻¹ ≤ t := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hM1 : 0 < (M : ℝ) - 1 := by linarith
  have hM0 : 0 < (M : ℝ) := by linarith
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  rw [sub_sub, sub_nonneg, ← Real.log_mul ht1.ne' hM1.ne',
    Real.log_le_log_iff (mul_pos ht1 hM1) ht.1,
    show 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / (M : ℝ) by field_simp, div_le_iff₀ hM0]
  constructor <;> intro h <;> nlinarith
/-- **Sign characterization of $f_\epsilon'(t) \le 0$**: for $M \ge 2$ and $t \in (0, 1)$, $\log t -
\log(1 - t) - \log(M - 1) \le 0 \iff t \le 1 - 1 / M$. -/
theorem deriv_fanoEpsFunc_nonpos_iff {M : ℕ} (hM : 2 ≤ M) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log t - Real.log (1 - t) - Real.log ((M : ℝ) - 1) ≤ 0 ↔ t ≤ 1 - (M : ℝ)⁻¹ := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hM1 : 0 < (M : ℝ) - 1 := by linarith
  have hM0 : 0 < (M : ℝ) := by linarith
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  rw [sub_sub, sub_nonpos, ← Real.log_mul ht1.ne' hM1.ne',
    Real.log_le_log_iff ht.1 (mul_pos ht1 hM1),
    show 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / (M : ℝ) by field_simp, le_div_iff₀ hM0]
  constructor <;> intro h <;> nlinarith
/-- For $M \ge 2$, `fanoEpsFunc hPrior ε M` is strictly decreasing on $[0, 1 - 1/M]$. -/
theorem strictAntiOn_fanoEpsFunc (hPrior ε : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    StrictAntiOn (fanoEpsFunc hPrior ε M) (Set.Icc 0 (1 - (M : ℝ)⁻¹)) := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hMinv_pos : 0 < (M : ℝ)⁻¹ := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 - (M : ℝ)⁻¹))
    (continuous_fanoEpsFunc hPrior ε M).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht1 : t < 1 := ht.2.trans (sub_lt_self 1 hMinv_pos)
  rw [deriv_fanoEpsFunc hPrior ε M ht.1.ne' ht1.ne]
  exact lt_of_not_ge fun hge ↦ ht.2.not_ge ((deriv_fanoEpsFunc_nonneg_iff hM ⟨ht.1, ht1⟩).1 hge)
/-- For $M \ge 2$, `fanoEpsFunc hPrior ε M` is strictly increasing on $[1 - 1/M, 1]$. -/
theorem strictMonoOn_fanoEpsFunc (hPrior ε : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    StrictMonoOn (fanoEpsFunc hPrior ε M) (Set.Icc (1 - (M : ℝ)⁻¹) 1) := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hMinv_lt : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine strictMonoOn_of_deriv_pos (convex_Icc (1 - (M : ℝ)⁻¹) 1)
    (continuous_fanoEpsFunc hPrior ε M).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht0 : 0 < t := (sub_pos.2 hMinv_lt).trans ht.1
  rw [deriv_fanoEpsFunc hPrior ε M ht0.ne' ht.2.ne]
  exact lt_of_not_ge fun hle ↦ ht.1.not_ge ((deriv_fanoEpsFunc_nonpos_iff hM ⟨ht0, ht.2⟩).1 hle)
/-- Evaluation of $f(t)$ at $t = 0$: $f(0) = H_{\mathrm{cond}}$. -/
@[simp, grind =] theorem fanoFunc_zero (hCond : ℝ) (M : ℕ) : fanoFunc hCond M 0 = hCond := by
  rw [fanoFunc_def, Real.binEntropy_zero, zero_mul, sub_zero, sub_zero]
/-- Evaluation of $f_\epsilon(t)$ at $t = 0$: $f_\epsilon(0) = H_{\mathrm{prior}} - \epsilon$. -/
@[simp, grind =]
theorem fanoEpsFunc_zero (hPrior ε : ℝ) (M : ℕ) : fanoEpsFunc hPrior ε M 0 = hPrior - ε := by
  rw [fanoEpsFunc_eq_fanoFunc, fanoFunc_zero]
/-- Positivity of $f_\epsilon(0)$ holds if and only if $\epsilon < H_{\mathrm{prior}}$. -/
theorem fanoEpsFunc_zero_pos_iff (hPrior ε : ℝ) (M : ℕ) :
    0 < fanoEpsFunc hPrior ε M 0 ↔ ε < hPrior := by rw [fanoEpsFunc_zero, sub_pos]
/-- Evaluation of $f_\epsilon(t)$ at $t = 1 - 1/M$ for $M \ge 2$: $f_\epsilon(1 - 1/M) =
H_{\mathrm{prior}} - \epsilon - \log M$. -/
theorem fanoEpsFunc_one_sub_inv (hPrior ε : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    fanoEpsFunc hPrior ε M (1 - (M : ℝ)⁻¹) = hPrior - ε - Real.log (M : ℝ) := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM; have hM_pos : 0 < (M : ℝ) := by linarith
  have hM1_pos : 0 < (M : ℝ) - 1 := by linarith
  have h1 : 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / (M : ℝ) := by field_simp
  have h2 : 1 - (1 - (M : ℝ)⁻¹) = (M : ℝ)⁻¹ := by ring
  rw [fanoEpsFunc_eq_explicit, h2, h1, Real.log_div hM1_pos.ne' hM_pos.ne', Real.log_inv]
  field_simp; ring
/-- For any prior $p : \mathrm{PMF}\,\iota$ with $|\iota| \ge 2$ and any $\epsilon \ge 0$,
$f_\epsilon(1 - 1/|\iota|) \le 0$. -/
theorem fanoEpsFunc_one_sub_inv_nonpos [Fintype ι] (hcard : 2 ≤ Fintype.card ι) (p : PMF ι)
    {ε : ℝ} (hε : 0 ≤ ε) :
    fanoEpsFunc (InformationTheory.pmfShannonEntropyReal p) ε (Fintype.card ι)
      (1 - (Fintype.card ι : ℝ)⁻¹) ≤ 0 := by
  rw [fanoEpsFunc_one_sub_inv _ _ hcard]
  linarith [InformationTheory.pmfShannonEntropyReal_le_log_card p]
/-- **Minimum feasible error probability** $t^* = \inf \{t \in [0, 1 - 1/M] \mid f_\epsilon(t) \le
0\}$ from Fano's inequality. -/
noncomputable def fanoMinError (hPrior ε : ℝ) (M : ℕ) : ℝ :=
  sInf {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | fanoEpsFunc hPrior ε M t ≤ 0}
/-- Definitional unfolding of `fanoMinError`. -/
lemma fanoMinError_def (hPrior ε : ℝ) (M : ℕ) : fanoMinError hPrior ε M =
      sInf {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | fanoEpsFunc hPrior ε M t ≤ 0} := by rfl
private lemma one_sub_inv_nonneg_of_two_le {M : ℕ} (hM : 2 ≤ M) : 0 ≤ 1 - (M : ℝ)⁻¹ := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith
private lemma one_sub_inv_mem_Ioo_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    1 - (M : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hMinv_pos : 0 < (M : ℝ)⁻¹ := by positivity
  have hMinv_lt : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact ⟨by linarith, by linarith⟩
private lemma fanoFeasibleSet_isClosed (hPrior ε : ℝ) (M : ℕ) :
    IsClosed {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | fanoEpsFunc hPrior ε M t ≤ 0} :=
  isClosed_Icc.inter (isClosed_le (continuous_fanoEpsFunc hPrior ε M) continuous_const)
private lemma fanoFeasibleSet_bddBelow (hPrior ε : ℝ) (M : ℕ) :
    BddBelow {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | fanoEpsFunc hPrior ε M t ≤ 0} :=
  ⟨0, fun _ ht ↦ ht.1.1⟩
private lemma one_sub_inv_mem_fanoFeasibleSet {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) :
    1 - (M : ℝ)⁻¹ ∈ {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | fanoEpsFunc hPrior ε M t ≤ 0} := by
  refine ⟨⟨one_sub_inv_nonneg_of_two_le hM, le_rfl⟩, ?_⟩
  rw [fanoEpsFunc_one_sub_inv hPrior ε hM]; linarith
private lemma fanoMinError_mem_feasibleSet {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) :
    fanoMinError hPrior ε M ∈
      {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | fanoEpsFunc hPrior ε M t ≤ 0} :=
  (fanoFeasibleSet_isClosed hPrior ε M).csInf_mem
    ⟨1 - (M : ℝ)⁻¹, one_sub_inv_mem_fanoFeasibleSet hM hbound⟩
    (fanoFeasibleSet_bddBelow hPrior ε M)
/-- For $M \ge 2$ and $H_{\mathrm{prior}} - \epsilon \le \log M$, the minimum feasible error
`fanoMinError hPrior ε M` lies in $[0, 1 - 1/M]$. -/
theorem fanoMinError_mem_Icc {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) :
    fanoMinError hPrior ε M ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) :=
  (fanoMinError_mem_feasibleSet hM hbound).1
/-- For $M \ge 2$ and $H_{\mathrm{prior}} - \epsilon \le \log M$, `fanoMinError hPrior ε M`
satisfies the Fano constraint $f_\epsilon(t^*) \le 0$. -/
theorem fanoEpsFunc_fanoMinError_nonpos {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) :
    fanoEpsFunc hPrior ε M (fanoMinError hPrior ε M) ≤ 0 :=
  (fanoMinError_mem_feasibleSet hM hbound).2
/-- When $H_{\mathrm{prior}} \le \epsilon$ and $M \ge 2$, the minimum feasible error is $t^* = 0$.
-/
theorem fanoMinError_eq_zero_of_le {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M) (hle : hPrior ≤ ε) :
    fanoMinError hPrior ε M = 0 := by
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hbound : hPrior - ε ≤ Real.log (M : ℝ) := by linarith
  refine le_antisymm ?_ (fanoMinError_mem_Icc hM hbound).1
  exact csInf_le (fanoFeasibleSet_bddBelow hPrior ε M)
    ⟨⟨le_rfl, one_sub_inv_nonneg_of_two_le hM⟩, by rw [fanoEpsFunc_zero]; linarith⟩
/-- **Exact root characterization $f_\epsilon(t^*) = 0$**: for $M \ge 2$ and $\epsilon \le
H_{\mathrm{prior}} \le \epsilon + \log M$, the minimum feasible error $t^*$ satisfies
$f_\epsilon(t^*) = 0$. -/
theorem fanoEpsFunc_fanoMinError_eq_zero {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hε : ε ≤ hPrior) (hbound : hPrior - ε ≤ Real.log (M : ℝ)) :
    fanoEpsFunc hPrior ε M (fanoMinError hPrior ε M) = 0 := by
  have hle := fanoEpsFunc_fanoMinError_nonpos hM hbound; have hmem := fanoMinError_mem_Icc hM hbound
  have h0 : 0 ≤ fanoEpsFunc hPrior ε M 0 := by rw [fanoEpsFunc_zero]; linarith
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc' hmem.1 (continuous_fanoEpsFunc hPrior ε M).continuousOn ⟨hle, h0⟩
  have hmin_le : fanoMinError hPrior ε M ≤ t := csInf_le (fanoFeasibleSet_bddBelow hPrior ε M)
      ⟨⟨ht_mem.1, ht_mem.2.trans hmem.2⟩, ht_eq.le⟩
  rwa [← le_antisymm ht_mem.2 hmin_le]
/-- Unique root characterization of `fanoMinError`: if $t \in [0, 1 - 1/M]$ satisfies $f_\epsilon(t)
= 0$ and $M \ge 2$, then `fanoMinError hPrior ε M = t`. -/
theorem fanoMinError_eq_of_fanoEpsFunc_eq_zero {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹)) (hf0 : fanoEpsFunc hPrior ε M t = 0) :
    fanoMinError hPrior ε M = t := by
  have hanti := (strictAntiOn_fanoEpsFunc hPrior ε hM).antitoneOn
  have hε : ε ≤ hPrior := by
    have := hanti ⟨le_rfl, one_sub_inv_nonneg_of_two_le hM⟩ ht ht.1
    rw [fanoEpsFunc_zero, hf0] at this; linarith
  have hbound : hPrior - ε ≤ Real.log (M : ℝ) := by
    have := hanti ht ⟨one_sub_inv_nonneg_of_two_le hM, le_rfl⟩ ht.2
    rw [hf0, fanoEpsFunc_one_sub_inv hPrior ε hM] at this; linarith
  exact (strictAntiOn_fanoEpsFunc hPrior ε hM).injOn
    (fanoMinError_mem_Icc hM hbound) ht
    ((fanoEpsFunc_fanoMinError_eq_zero hM hε hbound).trans hf0.symm)
/-- When $\epsilon < H_{\mathrm{prior}} \le \epsilon + \log M$ and $M \ge 2$, the minimum feasible
error $t^*$ is strictly positive ($t^* > 0$). -/
theorem fanoMinError_pos {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hε : ε < hPrior) (hbound : hPrior - ε ≤ Real.log (M : ℝ)) :
    0 < fanoMinError hPrior ε M := by
  refine lt_of_le_of_ne (fanoMinError_mem_Icc hM hbound).1 (Ne.symm fun h0 ↦ ?_)
  have hnonpos := fanoEpsFunc_fanoMinError_nonpos hM hbound
  rw [h0, fanoEpsFunc_zero] at hnonpos; linarith
/-- **Optimality of $t^*$ over the full probability interval $[0, 1]$**: for $M \ge 2$,
$H_{\mathrm{prior}} - \epsilon \le \log M$, and any $t \in [0, 1]$ satisfying $f_\epsilon(t) \le 0$,
one has `fanoMinError hPrior ε M ≤ t`. -/
theorem fanoMinError_le_of_fanoEpsFunc_nonpos {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : fanoEpsFunc hPrior ε M t ≤ 0) :
    fanoMinError hPrior ε M ≤ t := by
  rcases le_or_gt t (1 - (M : ℝ)⁻¹) with hle | hgt
  · exact csInf_le (fanoFeasibleSet_bddBelow hPrior ε M) ⟨⟨ht.1, hle⟩, hf⟩
  · exact (fanoMinError_mem_Icc hM hbound).2.trans hgt.le
/-- **Algorithm 1 bisection nonpositivity characterization**: for $M \ge 2$, $H_{\mathrm{prior}} -
\epsilon \le \log M$, and $t \in [0, 1 - 1/M]$, $f_\epsilon(t) \le 0$ if and only if
`fanoMinError hPrior ε M ≤ t`. -/
theorem fanoEpsFunc_le_zero_iff_fanoMinError_le {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹)) :
    fanoEpsFunc hPrior ε M t ≤ 0 ↔ fanoMinError hPrior ε M ≤ t :=
  ⟨fun hle ↦ csInf_le (fanoFeasibleSet_bddBelow hPrior ε M) ⟨ht, hle⟩, fun hmin ↦
    ((strictAntiOn_fanoEpsFunc hPrior ε hM).antitoneOn
      (fanoMinError_mem_Icc hM hbound) ht hmin).trans (fanoEpsFunc_fanoMinError_nonpos hM hbound)⟩
/-- **Algorithm 1 bisection positivity characterization**: for $M \ge 2$, $H_{\mathrm{prior}} -
\epsilon \le \log M$, and $t \in [0, 1 - 1/M]$, $0 < f_\epsilon(t)$ if and only if
`t < fanoMinError hPrior ε M`. -/
theorem zero_lt_fanoEpsFunc_iff_lt_fanoMinError {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹)) :
    0 < fanoEpsFunc hPrior ε M t ↔ t < fanoMinError hPrior ε M := by
  rw [← not_le, ← not_le, fanoEpsFunc_le_zero_iff_fanoMinError_le hM hbound ht]
/-- **Equivalence between searching on $[0, 1 - 1/M]$ and minimizing over $[0, 1]$**: for $M \ge 2$
and $H_{\mathrm{prior}} - \epsilon \le \log M$, $\inf \{t \in [0, 1 - 1/M] \mid f_\epsilon(t) \le
0\} = \inf \{t \in [0, 1] \mid f_\epsilon(t) \le 0\}$. -/
theorem fanoMinError_eq_sInf_Icc_zero_one {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) :
    fanoMinError hPrior ε M = sInf {t ∈ Set.Icc (0 : ℝ) 1 | fanoEpsFunc hPrior ε M t ≤ 0} := by
  have hM_pos : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  have hsub : 1 - (M : ℝ)⁻¹ ≤ 1 := by linarith
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨1 - (M : ℝ)⁻¹, ⟨one_sub_inv_nonneg_of_two_le hM, hsub⟩, ?_⟩
      fun t ht ↦ fanoMinError_le_of_fanoEpsFunc_nonpos hM hbound ht.1 ht.2
    rw [fanoEpsFunc_one_sub_inv hPrior ε hM]; linarith
  · exact csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩
      ⟨⟨(fanoMinError_mem_Icc hM hbound).1, (fanoMinError_mem_Icc hM hbound).2.trans hsub⟩,
        fanoEpsFunc_fanoMinError_nonpos hM hbound⟩
/-- **Lower bound on adversary error probability from $\epsilon$-MI-DP**: for any measurable output
space $Y$, $|\iota| \ge 2$, any $\epsilon$-MI-DP mechanism kernel $\kappa : \iota \leadsto Y$, and
any measurable estimator $\hat{g} : Y \to \iota$, `fanoMinError (pmfShannonEntropyReal p) ε
(Fintype.card ι) ≤ attackErrorProb p κ gHat`. -/
theorem fanoMinError_le_attackErrorProb
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {ε : ℝ} (hMI : IsMutualInfoDP κ p ε) {gHat : Y → ι} (hg : Measurable gHat) :
    fanoMinError (InformationTheory.pmfShannonEntropyReal p) ε (Fintype.card ι) ≤
      attackErrorProb p κ gHat := by
  have hbound : InformationTheory.pmfShannonEntropyReal p - ε ≤ Real.log (Fintype.card ι) := by
    linarith [InformationTheory.pmfShannonEntropyReal_le_log_card p, hMI.nonneg]
  exact fanoMinError_le_of_fanoEpsFunc_nonpos hcard hbound
    ⟨attackErrorProb_nonneg p κ gHat, attackErrorProb_le_one p κ gHat⟩
    (fanoEpsFunc_attackErrorProb_nonpos hcard p κ hMI hg)
/-- **Lower bound on randomized adversary error probability from $\epsilon$-MI-DP**: for any
measurable output space $Y$, $|\iota| \ge 2$, any $\epsilon$-MI-DP mechanism kernel $\kappa : \iota
\leadsto Y$, and any Markov decision kernel $\mathrm{adv} : Y \leadsto \iota$,
`fanoMinError (pmfShannonEntropyReal p) ε (Fintype.card ι) ≤ randAttackErrorProb p κ adv`. -/
theorem fanoMinError_le_randAttackErrorProb
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {ε : ℝ} (hMI : IsMutualInfoDP κ p ε) (adv : Kernel Y ι) [IsMarkovKernel adv] :
    fanoMinError (InformationTheory.pmfShannonEntropyReal p) ε (Fintype.card ι) ≤
      randAttackErrorProb p κ adv := by
  rw [randAttackErrorProb_eq_attackErrorProb_id]
  exact fanoMinError_le_attackErrorProb hcard p (adv ∘ₖ κ) (hMI.postProcess adv) measurable_id
/-- **Algorithm 1 binary search (, `sections/fano.tex:74`)**:
iterates $n$ steps of bisection on $[0, 1 - 1/M]$, halving the bracket around $t^*$ by testing
whether `fanoEpsFunc hPrior ε M m ≤ 0` at the midpoint $m = (a + b) / 2$. -/
noncomputable def fanoBisect (hPrior ε : ℝ) (M n : ℕ) : ℝ × ℝ :=
  Nat.rec (0, 1 - (M : ℝ)⁻¹)
    (fun _ ab ↦
      let m := (ab.1 + ab.2) / 2
      if fanoEpsFunc hPrior ε M m ≤ 0 then (ab.1, m) else (m, ab.2))
    n
/-- Definitional unfolding of `fanoBisect`. -/
lemma fanoBisect_def (hPrior ε : ℝ) (M n : ℕ) :
    fanoBisect hPrior ε M n =
      Nat.rec (0, 1 - (M : ℝ)⁻¹)
        (fun _ ab ↦
          let m := (ab.1 + ab.2) / 2
          if fanoEpsFunc hPrior ε M m ≤ 0 then (ab.1, m) else (m, ab.2))
        n := by rfl
/-- Initial interval of `fanoBisect` at $n = 0$ is $[0, 1 - 1/M]$. -/
@[simp, grind =]
lemma fanoBisect_zero (hPrior ε : ℝ) (M : ℕ) :
    fanoBisect hPrior ε M 0 = (0, 1 - (M : ℝ)⁻¹) := by rfl
/-- One-step recurrence of `fanoBisect`. -/
lemma fanoBisect_succ (hPrior ε : ℝ) (M n : ℕ) :
    fanoBisect hPrior ε M (n + 1) =
      let ab := fanoBisect hPrior ε M n
      let m := (ab.1 + ab.2) / 2
      if fanoEpsFunc hPrior ε M m ≤ 0 then (ab.1, m) else (m, ab.2) := by rfl
private lemma fanoBisect_invariant_aux {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) (n : ℕ) :
    0 ≤ (fanoBisect hPrior ε M n).1 ∧
      (fanoBisect hPrior ε M n).1 ≤ fanoMinError hPrior ε M ∧
      fanoMinError hPrior ε M ≤ (fanoBisect hPrior ε M n).2 ∧
      (fanoBisect hPrior ε M n).2 ≤ 1 - (M : ℝ)⁻¹ ∧
      (fanoBisect hPrior ε M n).2 - (fanoBisect hPrior ε M n).1 = (1 - (M : ℝ)⁻¹) / 2 ^ n := by
  induction n with
  | zero =>
    have hmem := fanoMinError_mem_Icc hM hbound
    rw [fanoBisect_zero]
    exact ⟨le_rfl, hmem.1, hmem.2, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨ha0, hat, htb, hb1, hlen⟩ := ih
    rw [fanoBisect_succ]
    dsimp only
    set a : ℝ := (fanoBisect hPrior ε M n).1
    set b : ℝ := (fanoBisect hPrior ε M n).2
    set m : ℝ := (a + b) / 2
    have hm_mem : m ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) :=
      ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    by_cases hf : fanoEpsFunc hPrior ε M m ≤ 0
    · rw [ite_eq_left hf]
      have htm : fanoMinError hPrior ε M ≤ m :=
        (fanoEpsFunc_le_zero_iff_fanoMinError_le hM hbound hm_mem).1 hf
      refine ⟨ha0, hat, htm, hm_mem.2, ?_⟩
      change m - a = (1 - (M : ℝ)⁻¹) / 2 ^ (n + 1)
      have hhalf : m - a = (b - a) / 2 := by dsimp [m]; ring
      rw [hhalf, hlen, pow_succ]; ring
    · rw [ite_eq_right hf]
      have hmt : m < fanoMinError hPrior ε M :=
        (zero_lt_fanoEpsFunc_iff_lt_fanoMinError hM hbound hm_mem).1 (lt_of_not_ge hf)
      refine ⟨hm_mem.1, hmt.le, htb, hb1, ?_⟩
      change b - m = (1 - (M : ℝ)⁻¹) / 2 ^ (n + 1)
      have hhalf : b - m = (b - a) / 2 := by dsimp [m]; ring
      rw [hhalf, hlen, pow_succ]; ring
/-- **Loop invariant of Algorithm 1 binary search**: for $M \ge 2$, $H_{\mathrm{prior}} - \epsilon
\le \log M$, and every step $n$, the interval `fanoBisect hPrior ε M n` encloses `fanoMinError` and
has width $(1 - 1/M) / 2^n$. -/
theorem fanoBisect_invariant {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) (n : ℕ) :
    (fanoBisect hPrior ε M n).1 ≤ fanoMinError hPrior ε M ∧
      fanoMinError hPrior ε M ≤ (fanoBisect hPrior ε M n).2 ∧
      (fanoBisect hPrior ε M n).2 - (fanoBisect hPrior ε M n).1 = (1 - (M : ℝ)⁻¹) / 2 ^ n :=
  let h := fanoBisect_invariant_aux hM hbound n
  ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
/-- **Exponential midpoint convergence of Algorithm 1 binary search**: after $n$ bisection steps,
the interval midpoint approximates `fanoMinError hPrior ε M` within $(1 - 1/M) / 2^{n + 1}$. -/
theorem abs_fanoBisect_mid_sub_fanoMinError_le {hPrior ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hPrior - ε ≤ Real.log (M : ℝ)) (n : ℕ) :
    |((fanoBisect hPrior ε M n).1 + (fanoBisect hPrior ε M n).2) / 2 -
        fanoMinError hPrior ε M| ≤
      (1 - (M : ℝ)⁻¹) / 2 ^ (n + 1) := by
  obtain ⟨hat, htb, hlen⟩ := fanoBisect_invariant hM hbound n
  rw [abs_le]
  have hhalf : ((fanoBisect hPrior ε M n).2 - (fanoBisect hPrior ε M n).1) / 2 =
      (1 - (M : ℝ)⁻¹) / 2 ^ (n + 1) := by
    rw [hlen, pow_succ]; ring
  constructor <;> linarith
/-- **Exact conditional-entropy minimum feasible error probability** $t^* = \min \{t \in [0, 1] :
f(t) \le 0\}$ from Eq. 5, defined as `fanoMinError hCond 0 M`. -/
noncomputable def condFanoMinError (hCond : ℝ) (M : ℕ) : ℝ :=
  fanoMinError hCond 0 M
/-- Definitional unfolding of `condFanoMinError`. -/
lemma condFanoMinError_def (hCond : ℝ) (M : ℕ) :
    condFanoMinError hCond M = fanoMinError hCond 0 M := by rfl
/-- **Characterization of `condFanoMinError` over $[0, 1]$ (Eq. 5)**: for $M \ge 2$ and
$H_{\mathrm{cond}} \le \log M$, `condFanoMinError hCond M = sInf {t ∈ Set.Icc 0 1 | fanoFunc hCond
M t ≤ 0}`. -/
theorem condFanoMinError_eq_sInf_Icc_zero_one {hCond : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hCond ≤ Real.log (M : ℝ)) :
    condFanoMinError hCond M = sInf {t ∈ Set.Icc (0 : ℝ) 1 | fanoFunc hCond M t ≤ 0} := by
  rw [condFanoMinError_def, fanoMinError_eq_sInf_Icc_zero_one hM (by linarith)]
  simp [fanoEpsFunc_eq_fanoFunc]
/-- **Sharp ordering between the $\mu$-MI-DP relaxation $t^*_\mu$ and the exact
conditional-entropy minimum error $t^*$**: for $M \ge 2$, $H_{\mathrm{cond}} \le \log M$, and
$H_{\mathrm{prior}} - \mu \le H_{\mathrm{cond}}$ (e.g. from $I(X; Y) \le \mu$),
`fanoMinError hPrior ε M ≤ condFanoMinError hCond M`. This is the sharp repair of the reversed
inequality in Section 4 (`sections/fano.tex:56`, `arXiv:2210.13662v2`). -/
theorem fanoMinError_le_condFanoMinError {hPrior ε hCond : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound : hCond ≤ Real.log (M : ℝ)) (hle : hPrior - ε ≤ hCond) :
    fanoMinError hPrior ε M ≤ condFanoMinError hCond M := by
  have hbound' : hCond - 0 ≤ Real.log (M : ℝ) := by linarith
  rw [condFanoMinError_def]
  refine csInf_le (fanoFeasibleSet_bddBelow hPrior ε M) ⟨fanoMinError_mem_Icc hM hbound', ?_⟩
  have h1 := fanoEpsFunc_fanoMinError_nonpos hM hbound'
  rw [fanoEpsFunc_def] at h1 ⊢; linarith
/-- **Lower bound on adversary error probability from conditional entropy $H(X \mid Y)$**: on
finite discrete input and output spaces with $|\iota| \ge 2$, `condFanoMinError (condEntropyReal
(p.toMeasure ⊗ₘ κ)) (Fintype.card ι) ≤ attackErrorProb p κ gHat`. -/
theorem condFanoMinError_le_attackErrorProb
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (gHat : Y → ι) :
    condFanoMinError (InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ)) (Fintype.card ι) ≤
      attackErrorProb p κ gHat := by
  have hbound : InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ) - 0 ≤
      Real.log (Fintype.card ι) := by
    rw [sub_zero, condEntropyReal_compProd_eq p κ]
    linarith [InformationTheory.pmfShannonEntropyReal_le_log_card p, mutualInfoReal_nonneg p κ]
  refine fanoMinError_le_of_fanoEpsFunc_nonpos hcard hbound
    ⟨attackErrorProb_nonneg p κ gHat, attackErrorProb_le_one p κ gHat⟩ ?_
  rw [fanoEpsFunc_eq_fanoFunc, sub_zero]
  exact fanoFunc_attackErrorProb_nonpos hcard p κ Measurable.of_discrete
/-- **Conditional-entropy Fano advantage upper bound (Eq. 5)**: on finite discrete input and output
spaces with $|\iota| \ge 2$ and $p^* < 1$, every estimator $\hat{g} : Y \to \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \hat{g}) \le (1 - t^* - p^*) / (1 - p^*)$, where $t^*$ is the minimum
feasible error `condFanoMinError (condEntropyReal (p.toMeasure ⊗ₘ κ)) (Fintype.card ι)`. -/
theorem attackAdvantage_le_condFanoAdvantage
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (κ : Kernel ι Y) [IsMarkovKernel κ] (gHat : Y → ι) :
    attackAdvantage p κ gHat ≤ advantageFromError (baselineSuccessProb p)
        (condFanoMinError (InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ))
          (Fintype.card ι)) := by
  rw [attackAdvantage_eq_advantageFromError p κ Measurable.of_discrete]
  exact advantageFromError_anti hp (condFanoMinError_le_attackErrorProb hcard p κ gHat)
/-- **Fano reconstruction advantage upper bound** mapping a prior distribution $p :
\mathrm{PMF}\,\iota$ and a mutual information upper bound $\epsilon$ to the upper bound on
reconstruction advantage returned by Algorithm 1: returns $1$ if $\epsilon \ge H(p)$, and
$(1 - t^* - p^*) / (1 - p^*)$ otherwise, where $t^* = \mathrm{fanoMinError}(H(p), \epsilon,
|\iota|)$ and $p^* = \max_m \mathbf{p}_m$. -/
noncomputable def fanoAdvantageBound [Fintype ι] [Nonempty ι] (p : PMF ι) (ε : ℝ) : ℝ :=
  if InformationTheory.pmfShannonEntropyReal p ≤ ε then 1
  else advantageFromError (baselineSuccessProb p)
    (fanoMinError (InformationTheory.pmfShannonEntropyReal p) ε (Fintype.card ι))
/-- Definitional unfolding of `fanoAdvantageBound`. -/
lemma fanoAdvantageBound_def [Fintype ι] [Nonempty ι] (p : PMF ι) (ε : ℝ) : fanoAdvantageBound p ε =
      if InformationTheory.pmfShannonEntropyReal p ≤ ε then 1
      else advantageFromError (baselineSuccessProb p)
        (fanoMinError (InformationTheory.pmfShannonEntropyReal p) ε (Fintype.card ι)) := by rfl
/-- When $\epsilon \ge H(p)$, `fanoAdvantageBound p ε` returns the vacuous bound $1$. -/
theorem fanoAdvantageBound_of_le [Fintype ι] [Nonempty ι] {p : PMF ι} {ε : ℝ}
    (h : InformationTheory.pmfShannonEntropyReal p ≤ ε) :
    fanoAdvantageBound p ε = 1 := by rw [fanoAdvantageBound_def, ite_eq_left h]
/-- When $\epsilon < H(p)$, `fanoAdvantageBound p ε` evaluates to $(1 - t^* - p^*) / (1 - p^*)$. -/
theorem fanoAdvantageBound_of_lt [Fintype ι] [Nonempty ι] {p : PMF ι} {ε : ℝ}
    (h : ε < InformationTheory.pmfShannonEntropyReal p) :
    fanoAdvantageBound p ε = advantageFromError (baselineSuccessProb p)
        (fanoMinError (InformationTheory.pmfShannonEntropyReal p) ε (Fintype.card ι)) := by
  rw [fanoAdvantageBound_def, ite_eq_right (not_le.2 h)]
/-- Unconditional representation of `fanoAdvantageBound p ε` as `advantageFromError
(baselineSuccessProb p) (fanoMinError (pmfShannonEntropyReal p) ε |\iota|)` whenever $|\iota| \ge
2$. -/
theorem fanoAdvantageBound_eq_advantageFromError [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (ε : ℝ) (hp : baselineSuccessProb p < 1) :
    fanoAdvantageBound p ε = advantageFromError (baselineSuccessProb p)
        (fanoMinError (InformationTheory.pmfShannonEntropyReal p) ε (Fintype.card ι)) := by
  rw [fanoAdvantageBound_def]
  split_ifs with hle
  · rw [fanoMinError_eq_zero_of_le hcard hle, advantageFromError_def, sub_zero,
      div_self (sub_pos.2 hp).ne']
  · rfl
/-- **Main Fano Reconstruction Advantage Upper Bound**: for any measurable output space $Y$
(discrete or continuous), any candidate space $\iota$ with $|\iota| \ge 2$, any prior $p :
\mathrm{PMF}\,\iota$ with $p^* < 1$, any Markov mechanism kernel $\kappa : \iota \leadsto Y$
satisfying $\epsilon$-MI-DP with respect to $p$, and any measurable adversary estimator $\hat{g} : Y
\to \iota$, $\mathrm{Adv}(p, \kappa, \hat{g}) \le \mathrm{fanoAdvantageBound}(p, \epsilon)$. -/
theorem attackAdvantage_le_fanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (κ : Kernel ι Y) [IsMarkovKernel κ] {ε : ℝ} (hMI : IsMutualInfoDP κ p ε)
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage p κ gHat ≤ fanoAdvantageBound p ε := by
  rw [fanoAdvantageBound_def]
  split_ifs with hle
  · exact attackAdvantage_le_one κ gHat hp
  · rw [attackAdvantage_eq_advantageFromError p κ hg]
    exact advantageFromError_anti hp (fanoMinError_le_attackErrorProb hcard p κ hMI hg)
/-- **Main Fano Reconstruction Advantage Upper Bound for randomized adversaries**: for any
measurable output space $Y$, $|\iota| \ge 2$, prior $p$ with $p^* < 1$, any $\epsilon$-MI-DP Markov
mechanism kernel $\kappa : \iota \leadsto Y$, and any Markov decision kernel
$\mathrm{adv} : Y \leadsto \iota$, $\mathrm{Adv}(p, \kappa, \mathrm{adv}) \le
\mathrm{fanoAdvantageBound}(p, \epsilon)$. -/
theorem randAttackAdvantage_le_fanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (κ : Kernel ι Y) [IsMarkovKernel κ] {ε : ℝ} (hMI : IsMutualInfoDP κ p ε)
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackAdvantage p κ adv ≤ fanoAdvantageBound p ε := by
  rw [randAttackAdvantage_eq_attackAdvantage_id]
  exact attackAdvantage_le_fanoAdvantageBound hcard hp (adv ∘ₖ κ) (hMI.postProcess adv)
    measurable_id
/-- **Non-degenerate joint-hypothesis witness for `attackAdvantage_le_fanoAdvantageBound`**: on
`Fin 3` with uniform prior $p = \mathrm{Unif}(\mathrm{Fin}\,3)$ ($p^* = 1/3 < 1$), the
deterministic partial-collapse mechanism mapping $0 \mapsto 0$ and $1, 2 \mapsto 1$, and exact
mutual information budget $\epsilon = \log 3 - \frac{2}{3}\log 2$, all hypotheses hold
simultaneously with $0 < \epsilon < H(p)$ and
$0 < \mathrm{Adv}(p, \kappa, \mathrm{id}) \le \mathrm{fanoAdvantageBound}(p, \epsilon) < 1$. -/
theorem fanoAdvantageBound_nontrivial_witness :
    let p : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let κ : Kernel (Fin 3) (Fin 3) :=
      Kernel.deterministic (fun x : Fin 3 ↦ if x = 0 then (0 : Fin 3) else 1)
        Measurable.of_discrete
    let ε : ℝ := Real.log 3 - (2 / 3 : ℝ) * Real.log 2
    2 ≤ Fintype.card (Fin 3) ∧
      baselineSuccessProb p < 1 ∧
      0 < ε ∧
      ε < InformationTheory.pmfShannonEntropyReal p ∧
      IsMutualInfoDP κ p ε ∧
      0 < attackAdvantage p κ id ∧
      attackAdvantage p κ id ≤ fanoAdvantageBound p ε ∧
      fanoAdvantageBound p ε < 1 := by
  intro p κ ε
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hbase : baselineSuccessProb p = (3 : ℝ)⁻¹ := by simp [p]
  have hp : baselineSuccessProb p < 1 := by rw [hbase]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε_pos : 0 < ε := by
    have hlt : Real.log ((2 : ℝ) ^ 2) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt; dsimp [ε]; linarith
  have hH : InformationTheory.pmfShannonEntropyReal p = Real.log 3 := by
    simpa [p] using (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p).2 rfl
  have hε_lt : ε < InformationTheory.pmfShannonEntropyReal p := by
    rw [hH]; dsimp [ε]; linarith [hlog2]
  have hκ : ∀ x y : Fin 3,
      (κ x {y}).toReal = if (if x = 0 then (0 : Fin 3) else 1) = y then 1 else 0 := fun x y ↦ by
    rw [show κ x = Measure.dirac (if x = 0 then (0 : Fin 3) else 1) from
        Kernel.deterministic_apply Measurable.of_discrete x,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases h : (if x = 0 then (0 : Fin 3) else 1) = y <;> simp [h]
  have hp_apply : ∀ x : Fin 3, (p x).toReal = 1 / 3 := fun x ↦ by
    simp [p, PMF.uniformFintype_apply]
  have hjoint : ∀ x y : Fin 3, (p.toMeasure ⊗ₘ κ).real {(x, y)} = (p x).toReal * (κ x {y}).toReal :=
    fun x y ↦ compProd_real_singleton p κ x y
  have hsnd : ∀ y : Fin 3,
      (p.toMeasure ⊗ₘ κ).snd.real {y} = ∑ x : Fin 3, (p x).toReal * (κ x {y}).toReal :=
    fun y ↦ snd_compProd_real_singleton p κ y
  have hmi_eq : mutualInfoReal p κ = ε := by
    rw [mutualInfoReal_eq_double_sum]
    simp_rw [hjoint, hsnd, hκ, hp_apply]
    simp only [Fin.sum_univ_three, Fin.isValue]
    norm_num
    rw [Real.log_div (by norm_num) (by norm_num)]
    dsimp [ε]; ring
  have hMI : IsMutualInfoDP κ p ε :=
    (isMutualInfoDP_iff_mutualInfoReal_le (channelMutualInfo_pmf_ne_top p κ) hε_pos.le).2 hmi_eq.le
  have hsucc : attackSuccessProb p κ id = 2 / 3 := by
    rw [attackSuccessProb_eq_sum]
    simp_rw [id_eq, hp_apply, hκ]
    simp only [Fin.sum_univ_three, Fin.isValue]
    norm_num
  have hadv_pos : 0 < attackAdvantage p κ id := by
    rw [attackAdvantage_def, hsucc, hbase]; norm_num
  have hadv_le : attackAdvantage p κ id ≤ fanoAdvantageBound p ε :=
    attackAdvantage_le_fanoAdvantageBound hcard hp κ hMI measurable_id
  have hfano_lt : fanoAdvantageBound p ε < 1 := by
    rw [fanoAdvantageBound_of_lt hε_lt, advantageFromError_def]
    have hbound : InformationTheory.pmfShannonEntropyReal p - ε ≤
        Real.log (Fintype.card (Fin 3)) := by
      linarith [InformationTheory.pmfShannonEntropyReal_le_log_card p]
    have ht_pos : 0 < fanoMinError (InformationTheory.pmfShannonEntropyReal p) ε
        (Fintype.card (Fin 3)) := fanoMinError_pos hcard hε_lt hbound
    rw [div_lt_one (sub_pos.2 hp)]
    linarith
  exact ⟨hcard, hp, hε_pos, hε_lt, hMI, hadv_pos, hadv_le, hfano_lt⟩
/-- **Antotonicity of $t^*$ in the mutual information budget $\epsilon$**: a larger privacy budget
$\epsilon_1 \le \epsilon_2$ yields a smaller or equal minimum error bound $t^*(\epsilon_2) \le
t^*(\epsilon_1)$. -/
theorem fanoMinError_anti_eps {hPrior ε₁ ε₂ : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hbound₁ : hPrior - ε₁ ≤ Real.log (M : ℝ)) (hε : ε₁ ≤ ε₂) :
    fanoMinError hPrior ε₂ M ≤ fanoMinError hPrior ε₁ M := by
  refine csInf_le (fanoFeasibleSet_bddBelow hPrior ε₂ M) ⟨fanoMinError_mem_Icc hM hbound₁, ?_⟩
  have h1 := fanoEpsFunc_fanoMinError_nonpos hM hbound₁
  rw [fanoEpsFunc_def] at h1 ⊢; linarith
/-- **Monotonicity of `fanoAdvantageBound` in the privacy budget $\epsilon$**: for $|\iota| \ge 2$,
$p^* < 1$, and $0 \le \epsilon_1 \le \epsilon_2$, `fanoAdvantageBound p ε₁ ≤ fanoAdvantageBound p
ε₂`. -/
theorem fanoAdvantageBound_mono_eps [Fintype ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι)
    {p : PMF ι} (hp : baselineSuccessProb p < 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    fanoAdvantageBound p ε₁ ≤ fanoAdvantageBound p ε₂ := by
  have hbound₁ : InformationTheory.pmfShannonEntropyReal p - ε₁ ≤ Real.log (Fintype.card ι) := by
    linarith [InformationTheory.pmfShannonEntropyReal_le_log_card p]
  rw [fanoAdvantageBound_eq_advantageFromError hcard p ε₁ hp,
    fanoAdvantageBound_eq_advantageFromError hcard p ε₂ hp]
  exact advantageFromError_anti hp (fanoMinError_anti_eps hcard hbound₁ hε)
private noncomputable def uniformFanoPhi (a x : ℝ) : ℝ :=
  (a + (1 - a) * x⁻¹) * Real.log (1 + (x - 1) * a) + (1 - a) * (1 - x⁻¹) * Real.log (1 - a)
private lemma pmfShannonEntropyReal_uniform_fin (M : ℕ) [NeZero M] :
    InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin M)) = Real.log (M : ℝ) := by
  simpa [Fintype.card_fin] using
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin M))).2 rfl
private lemma fanoEpsFunc_uniform_eq_phi_sub {a ε : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    fanoEpsFunc (Real.log (M : ℝ)) ε M ((1 - a) * (1 - (M : ℝ)⁻¹)) =
      uniformFanoPhi a (M : ℝ) - ε := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hM1_pos : 0 < (M : ℝ) - 1 := by linarith
  have ha1 : 0 < 1 - a := sub_pos.2 ha.2
  have hlin_pos : 0 < 1 + ((M : ℝ) - 1) * a := by nlinarith [ha.1]
  have hlog_t : Real.log ((1 - a) * (1 - (M : ℝ)⁻¹)) =
      Real.log (1 - a) + Real.log ((M : ℝ) - 1) - Real.log (M : ℝ) := by
    rw [show (1 - a) * (1 - (M : ℝ)⁻¹) = (1 - a) * ((M : ℝ) - 1) / (M : ℝ) by field_simp,
      Real.log_div (mul_pos ha1 hM1_pos).ne' hM_pos.ne', Real.log_mul ha1.ne' hM1_pos.ne']
  have hlog_1t : Real.log (1 - (1 - a) * (1 - (M : ℝ)⁻¹)) =
      Real.log (1 + ((M : ℝ) - 1) * a) - Real.log (M : ℝ) := by
    rw [show 1 - (1 - a) * (1 - (M : ℝ)⁻¹) = (1 + ((M : ℝ) - 1) * a) / (M : ℝ) by
        field_simp; ring, Real.log_div hlin_pos.ne' hM_pos.ne']
  rw [fanoEpsFunc_eq_explicit, uniformFanoPhi, hlog_t, hlog_1t]; field_simp; ring
private lemma hasDerivAt_uniformFanoPhi {a x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hx : 1 < x) :
    HasDerivAt (uniformFanoPhi a)
      (((1 - a) / x ^ 2) * (x * a / (1 - a) - Real.log ((1 + (x - 1) * a) / (1 - a)))) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx; have ha1 : 0 < 1 - a := sub_pos.2 ha.2
  have hlin : 0 < 1 + (x - 1) * a := by nlinarith [ha.1]
  have h1 := ((hasDerivAt_inv hx0.ne').const_mul (1 - a)).const_add a
  have h2 := ((((hasDerivAt_id x).sub_const 1).mul_const a).const_add 1).log hlin.ne'
  have h3 := (((hasDerivAt_inv hx0.ne').const_sub 1).const_mul (1 - a)).mul_const (Real.log (1 - a))
  refine ((h1.mul h2).add h3 : HasDerivAt (uniformFanoPhi a) _ x).congr_deriv ?_
  simp only [id_eq]; rw [Real.log_div hlin.ne' ha1.ne']
  have hterm : (a + (1 - a) * x⁻¹) * (1 * a / (1 + (x - 1) * a)) = a / x := by
    rw [show a + (1 - a) * x⁻¹ = (1 + (x - 1) * a) / x by field_simp; ring,
      div_mul_div_comm, one_mul, mul_comm x, mul_div_mul_left a x hlin.ne']
  rw [hterm]; field_simp; ring
private lemma monotoneOn_uniformFanoPhi {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (uniformFanoPhi a) (Set.Ici (2 : ℝ)) := by
  have hd : ∀ x ∈ Set.Ici (2 : ℝ), DifferentiableAt ℝ (uniformFanoPhi a) x := fun x hx ↦
    (hasDerivAt_uniformFanoPhi ha (lt_of_lt_of_le one_lt_two hx)).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableWithinAt) fun x hx ↦ ?_
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two (interior_subset hx)
  have ha1 : 0 < 1 - a := sub_pos.2 ha.2; have hlin : 0 < 1 + (x - 1) * a := by nlinarith [ha.1]
  rw [(hasDerivAt_uniformFanoPhi ha hx1).deriv]
  have hr : (1 + (x - 1) * a) / (1 - a) = 1 + x * a / (1 - a) := by field_simp; ring
  exact mul_nonneg (div_nonneg ha1.le (sq_nonneg x))
    (sub_nonneg.2 (by linarith [Real.log_le_sub_one_of_pos (div_pos hlin ha1), hr]))
/-- **Monotonicity of the uniform-prior Fano advantage bound in the candidate set size $M$**:
for $2 \le M_1 \le M_2$ and $\epsilon \ge 0$, increasing the number of uniformly distributed
candidates cannot increase `fanoAdvantageBound`:
`fanoAdvantageBound (PMF.uniformFintype (Fin M₂)) ε ≤
fanoAdvantageBound (PMF.uniformFintype (Fin M₁)) ε`. -/
theorem fanoAdvantageBound_uniform_anti_card {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hM₁ : 2 ≤ M₁) (hM : M₁ ≤ M₂) {ε : ℝ} (hε : 0 ≤ ε) :
    fanoAdvantageBound (PMF.uniformFintype (Fin M₂)) ε ≤
      fanoAdvantageBound (PMF.uniformFintype (Fin M₁)) ε := by
  have hM₂ : 2 ≤ M₂ := hM₁.trans hM
  have hM₁r : (2 : ℝ) ≤ M₁ := Nat.ofNat_le_cast.mpr hM₁
  have hM₂r : (2 : ℝ) ≤ M₂ := Nat.ofNat_le_cast.mpr hM₂
  have hMr : (M₁ : ℝ) ≤ M₂ := Nat.cast_le.mpr hM
  have hp₂ : baselineSuccessProb (PMF.uniformFintype (Fin M₂)) < 1 := by
    rw [baselineSuccessProb_uniformFintype, Fintype.card_fin]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  by_cases hle : Real.log (M₁ : ℝ) ≤ ε
  · rw [fanoAdvantageBound_of_le (p := PMF.uniformFintype (Fin M₁))
      (by rw [pmfShannonEntropyReal_uniform_fin]; exact hle), fanoAdvantageBound_def]
    split_ifs
    · exact le_rfl
    · have ht₂ : 0 ≤ fanoMinError (Real.log (M₂ : ℝ)) ε M₂ :=
        (fanoMinError_mem_Icc hM₂ (by linarith)).1
      rw [pmfShannonEntropyReal_uniform_fin, Fintype.card_fin, advantageFromError_def,
        div_le_one (sub_pos.2 hp₂)]; linarith
  · have hlt₁ : ε < Real.log (M₁ : ℝ) := lt_of_not_ge hle
    have hlt₂ : ε < Real.log (M₂ : ℝ) := hlt₁.trans_le (Real.log_le_log (by linarith) hMr)
    rw [fanoAdvantageBound_of_lt (by rw [pmfShannonEntropyReal_uniform_fin]; exact hlt₂),
      fanoAdvantageBound_of_lt (by rw [pmfShannonEntropyReal_uniform_fin]; exact hlt₁),
      pmfShannonEntropyReal_uniform_fin, pmfShannonEntropyReal_uniform_fin,
      baselineSuccessProb_uniformFintype, baselineSuccessProb_uniformFintype,
      Fintype.card_fin, Fintype.card_fin]
    rcases hε.eq_or_lt with rfl | hε_pos
    · have h0 : ∀ {M : ℕ}, 2 ≤ M → fanoMinError (Real.log (M : ℝ)) 0 M = 1 - (M : ℝ)⁻¹ :=
        fun hM' ↦ fanoMinError_eq_of_fanoEpsFunc_eq_zero hM'
          ⟨one_sub_inv_nonneg_of_two_le hM', le_rfl⟩ (by rw [fanoEpsFunc_one_sub_inv _ _ hM']; ring)
      rw [h0 hM₁, h0 hM₂, advantageFromError_def, advantageFromError_def]; simp
    · set t₁ := fanoMinError (Real.log (M₁ : ℝ)) ε M₁
      set t₂ := fanoMinError (Real.log (M₂ : ℝ)) ε M₂
      set a₁ := advantageFromError (M₁ : ℝ)⁻¹ t₁
      have hb₁ : Real.log (M₁ : ℝ) - ε ≤ Real.log (M₁ : ℝ) := by linarith
      have hb₂ : Real.log (M₂ : ℝ) - ε ≤ Real.log (M₂ : ℝ) := by linarith
      have ht₁_mem := fanoMinError_mem_Icc hM₁ hb₁; have ht₂_mem := fanoMinError_mem_Icc hM₂ hb₂
      have ht₁_pos : 0 < t₁ := fanoMinError_pos hM₁ hlt₁ hb₁
      have hf₁ : fanoEpsFunc (Real.log (M₁ : ℝ)) ε M₁ t₁ = 0 :=
        fanoEpsFunc_fanoMinError_eq_zero hM₁ hlt₁.le hb₁
      have hf₂ : fanoEpsFunc (Real.log (M₂ : ℝ)) ε M₂ t₂ = 0 :=
        fanoEpsFunc_fanoMinError_eq_zero hM₂ hlt₂.le hb₂
      have ht₁_lt : t₁ < 1 - (M₁ : ℝ)⁻¹ := lt_of_le_of_ne ht₁_mem.2 fun heq ↦ by
        rw [heq, fanoEpsFunc_one_sub_inv _ _ hM₁] at hf₁; linarith
      have hd₁ : 0 < 1 - (M₁ : ℝ)⁻¹ := (one_sub_inv_mem_Ioo_of_two_le hM₁).1
      have hd₂ : 0 < 1 - (M₂ : ℝ)⁻¹ := (one_sub_inv_mem_Ioo_of_two_le hM₂).1
      have ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp [a₁]; rw [advantageFromError_def]
        exact ⟨div_pos (by linarith) hd₁, (div_lt_one hd₁).2 (by linarith)⟩
      have ht₁_eq : t₁ = (1 - a₁) * (1 - (M₁ : ℝ)⁻¹) := by
        dsimp [a₁]; rw [advantageFromError_def, sub_mul, one_mul, div_mul_cancel₀ _ hd₁.ne']; ring
      have hphi₁ : uniformFanoPhi a₁ (M₁ : ℝ) = ε := by
        have h := fanoEpsFunc_uniform_eq_phi_sub (ε := ε) hM₁ ha₁
        rw [← ht₁_eq, hf₁] at h; linarith
      set t' := (1 - a₁) * (1 - (M₂ : ℝ)⁻¹)
      have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (1 - (M₂ : ℝ)⁻¹) :=
        ⟨mul_nonneg (sub_nonneg.2 ha₁.2.le) hd₂.le,
          mul_le_of_le_one_left hd₂.le (by linarith [ha₁.1])⟩
      have hf₂_t' : 0 ≤ fanoEpsFunc (Real.log (M₂ : ℝ)) ε M₂ t' := by
        rw [fanoEpsFunc_uniform_eq_phi_sub hM₂ ha₁, ← hphi₁]
        linarith [monotoneOn_uniformFanoPhi ha₁ hM₁r hM₂r hMr]
      have ht'_le_t₂ : t' ≤ t₂ := le_of_not_gt fun hgt ↦ by
        linarith [strictAntiOn_fanoEpsFunc (Real.log (M₂ : ℝ)) ε hM₂ ht₂_mem ht'_mem hgt]
      have ha₁_eq : advantageFromError (M₂ : ℝ)⁻¹ t' = a₁ := by
        dsimp [t']; rw [advantageFromError_def,
          show 1 - (1 - a₁) * (1 - (M₂ : ℝ)⁻¹) - (M₂ : ℝ)⁻¹ = a₁ * (1 - (M₂ : ℝ)⁻¹) by ring,
          mul_div_cancel_right₀ _ hd₂.ne']
      rw [← ha₁_eq]; exact advantageFromError_anti
        (by simpa [baselineSuccessProb_uniformFintype] using hp₂) ht'_le_t₂
/-- **Comparison with the Salamatian et al. (2020) closed-form Fano advantage bound**
(`sections/fano.tex:49` and `sections/experiment.tex:13,21`): under a uniform prior on $\iota$ with
$M = |\iota| \ge 3$ and any privacy budget $\epsilon \ge 0$, the numerical Algorithm 1 bound
`fanoAdvantageBound (PMF.uniformFintype ι) ε` is always at least as tight as the closed-form bound
$1 - \frac{M}{M - 1} \cdot \frac{\log M - \epsilon - \log 2}{\log(M - 1)}$. -/
theorem fanoAdvantageBound_uniform_le_closedForm [Fintype ι] [Nonempty ι]
    (hcard : 3 ≤ Fintype.card ι) {ε : ℝ} (hε : 0 ≤ ε) :
    fanoAdvantageBound (PMF.uniformFintype ι) ε ≤
      1 - ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        ((Real.log (Fintype.card ι) - ε - Real.log 2) /
          Real.log ((Fintype.card ι : ℝ) - 1)) := by
  have hM3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hM_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hM1_pos : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hlogM1 : 0 < Real.log ((Fintype.card ι : ℝ) - 1) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hunif : InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype ι) =
      Real.log (Fintype.card ι) :=
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ι)).2 rfl
  have hp : baselineSuccessProb (PMF.uniformFintype ι) < 1 := by
    rw [baselineSuccessProb_uniformFintype]; exact inv_lt_one_of_one_lt₀ (by linarith)
  by_cases hle : Real.log (Fintype.card ι) ≤ ε
  · rw [fanoAdvantageBound_of_le (by rw [hunif]; exact hle)]
    have hneg : ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        ((Real.log (Fintype.card ι) - ε - Real.log 2) /
          Real.log ((Fintype.card ι : ℝ) - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hM1_pos.le)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hlogM1.le)
    linarith
  · have hlt : ε < Real.log (Fintype.card ι) := lt_of_not_ge hle
    set t : ℝ := fanoMinError (Real.log (Fintype.card ι)) ε (Fintype.card ι)
    have hbound : Real.log (Fintype.card ι) - ε ≤ Real.log (Fintype.card ι) := by linarith
    have hf0 := fanoEpsFunc_fanoMinError_eq_zero (by omega) hlt.le hbound
    rw [fanoEpsFunc_def] at hf0
    have ht_ge : (Real.log (Fintype.card ι) - ε - Real.log 2) /
        Real.log ((Fintype.card ι : ℝ) - 1) ≤ t :=
      (div_le_iff₀ hlogM1).2 (by linarith [Real.binEntropy_le_log_two (p := t)])
    rw [fanoAdvantageBound_of_lt (by rw [hunif]; exact hlt), hunif]
    refine (advantageFromError_anti hp ht_ge).trans_eq ?_
    rw [advantageFromError_def, baselineSuccessProb_uniformFintype]
    have hM1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := hM1_pos.ne'
    field_simp; ring
/-- **Strict improvement of Algorithm 1 over the Salamatian et al. (2020) closed-form bound**
(`sections/fano.tex:49` and `sections/experiment.tex:21`): under a uniform prior on $\iota$ with
$M = |\iota| \ge 3$ and $\epsilon \ge 0$, whenever $0 < t^*$ and $t^* \ne 1/2$ for
$t^* = \mathrm{fanoMinError}(\log M, \epsilon, M)$, `fanoAdvantageBound` is strictly tighter than
the closed-form bound. -/
theorem fanoAdvantageBound_uniform_lt_closedForm [Fintype ι] [Nonempty ι]
    (hcard : 3 ≤ Fintype.card ι) {ε : ℝ} (hε : 0 ≤ ε)
    (ht_pos : 0 < fanoMinError (Real.log (Fintype.card ι)) ε (Fintype.card ι))
    (ht_ne : fanoMinError (Real.log (Fintype.card ι)) ε (Fintype.card ι) ≠ 1 / 2) :
    fanoAdvantageBound (PMF.uniformFintype ι) ε <
      1 - ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        ((Real.log (Fintype.card ι) - ε - Real.log 2) /
          Real.log ((Fintype.card ι : ℝ) - 1)) := by
  have hM3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hM_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hM1_pos : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hlogM1 : 0 < Real.log ((Fintype.card ι : ℝ) - 1) := Real.log_pos (by linarith)
  have hunif : InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype ι) =
      Real.log (Fintype.card ι) :=
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ι)).2 rfl
  have hp : baselineSuccessProb (PMF.uniformFintype ι) < 1 := by
    rw [baselineSuccessProb_uniformFintype]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hlt : ε < Real.log (Fintype.card ι) := by
    refine lt_of_not_ge fun hle ↦ ?_
    rw [fanoMinError_eq_zero_of_le (by omega) hle] at ht_pos
    exact lt_irrefl 0 ht_pos
  set t : ℝ := fanoMinError (Real.log (Fintype.card ι)) ε (Fintype.card ι)
  have hbound : Real.log (Fintype.card ι) - ε ≤ Real.log (Fintype.card ι) := by linarith
  have hf0 := fanoEpsFunc_fanoMinError_eq_zero (by omega) hlt.le hbound
  rw [fanoEpsFunc_def] at hf0
  have hbin_lt : Real.binEntropy t < Real.log 2 :=
    Real.binEntropy_lt_log_two.2 (by simpa [one_div] using ht_ne)
  have ht_gt : (Real.log (Fintype.card ι) - ε - Real.log 2) /
      Real.log ((Fintype.card ι : ℝ) - 1) < t :=
    (div_lt_iff₀ hlogM1).2 (by linarith)
  rw [fanoAdvantageBound_of_lt (by rw [hunif]; exact hlt), hunif]
  have hstrict : advantageFromError (baselineSuccessProb (PMF.uniformFintype ι)) t <
      advantageFromError (baselineSuccessProb (PMF.uniformFintype ι))
        ((Real.log (Fintype.card ι) - ε - Real.log 2) /
          Real.log ((Fintype.card ι : ℝ) - 1)) := by
    rw [advantageFromError_def, advantageFromError_def]
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.2 hp)
  refine hstrict.trans_eq ?_
  rw [advantageFromError_def, baselineSuccessProb_uniformFintype]
  have hM1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := hM1_pos.ne'
  field_simp; ring
/-- **Uniform-prior logarithmic privacy budget scaling ($O(\log M)$ protection)**: when the prior is
uniform on $\iota$ with $M = |\iota| \ge 3$ and the mechanism $\kappa : \iota \leadsto Y$ into an
arbitrary measurable space $Y$ satisfies $\epsilon$-MI-DP with $\epsilon = c \log M$, every
measurable adversary $\hat{g} : Y \to \iota$ has error probability at least $((1 - c) \log M -
\log 2) / \log(M - 1)$. -/
theorem uniform_log_scaling_attackErrorProb_ge
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 3 ≤ Fintype.card ι) (κ : Kernel ι Y) [IsMarkovKernel κ] {c : ℝ}
    (hMI : IsMutualInfoDP κ (PMF.uniformFintype ι) (c * Real.log (Fintype.card ι)))
    {gHat : Y → ι} (hg : Measurable gHat) :
    ((1 - c) * Real.log (Fintype.card ι) - Real.log 2) / Real.log ((Fintype.card ι : ℝ) - 1) ≤
        attackErrorProb (PMF.uniformFintype ι) κ gHat := by
  have hM3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hlogM1 : 0 < Real.log ((Fintype.card ι : ℝ) - 1) := Real.log_pos (by linarith)
  have hunif : InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype ι) =
      Real.log (Fintype.card ι) :=
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ι)).2 rfl
  have hfano := fanoEpsFunc_attackErrorProb_nonpos (by omega) (PMF.uniformFintype ι) κ hMI hg
  rw [fanoEpsFunc_def, hunif] at hfano; rw [div_le_iff₀ hlogM1]
  linarith [Real.binEntropy_le_log_two (p := attackErrorProb (PMF.uniformFintype ι) κ gHat)]
/-- **Uniform-prior logarithmic privacy budget scaling for reconstruction advantage**: under a
uniform prior on $\iota$ with $M = |\iota| \ge 3$ and $\epsilon = c \log M$, every measurable
adversary $\hat{g} : Y \to \iota$ has reconstruction advantage at most
$1 - \frac{M}{M - 1} \cdot \frac{(1 - c) \log M - \log 2}{\log(M - 1)}$. -/
theorem uniform_log_scaling_attackAdvantage_le
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 3 ≤ Fintype.card ι) (κ : Kernel ι Y) [IsMarkovKernel κ] {c : ℝ}
    (hMI : IsMutualInfoDP κ (PMF.uniformFintype ι) (c * Real.log (Fintype.card ι)))
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage (PMF.uniformFintype ι) κ gHat ≤
      1 - ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        (((1 - c) * Real.log (Fintype.card ι) - Real.log 2) /
          Real.log ((Fintype.card ι : ℝ) - 1)) := by
  have hM3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hp : baselineSuccessProb (PMF.uniformFintype ι) < 1 := by
    rw [baselineSuccessProb_uniformFintype]; exact inv_lt_one_of_one_lt₀ (by linarith)
  rw [attackAdvantage_eq_advantageFromError (PMF.uniformFintype ι) κ hg]
  refine (advantageFromError_anti hp
    (uniform_log_scaling_attackErrorProb_ge hcard κ hMI hg)).trans_eq ?_
  rw [advantageFromError_def, baselineSuccessProb_uniformFintype]
  have hM_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hM1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring
/-- **Randomized-adversary uniform-prior logarithmic privacy budget scaling for reconstruction
advantage**: under a uniform prior on $\iota$ with $M = |\iota| \ge 3$ and $\epsilon = c \log M$,
every Markov decision kernel $\mathrm{adv} : Y \leadsto \iota$ has reconstruction advantage at most
$1 - \frac{M}{M - 1} \cdot \frac{(1 - c) \log M - \log 2}{\log(M - 1)}$. -/
theorem randAttackAdvantage_uniform_log_scaling_le
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 3 ≤ Fintype.card ι) (κ : Kernel ι Y) [IsMarkovKernel κ] {c : ℝ}
    (hMI : IsMutualInfoDP κ (PMF.uniformFintype ι) (c * Real.log (Fintype.card ι)))
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackAdvantage (PMF.uniformFintype ι) κ adv ≤
      1 - ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        (((1 - c) * Real.log (Fintype.card ι) - Real.log 2) /
          Real.log ((Fintype.card ι : ℝ) - 1)) := by
  rw [randAttackAdvantage_eq_attackAdvantage_id]
  exact uniform_log_scaling_attackAdvantage_le hcard (adv ∘ₖ κ) (hMI.postProcess adv) measurable_id
/-- **Asymptotic convergence of the uniform-prior Fano advantage bound at $\epsilon = c \log M$**:
for any $c \in [0, 1]$, as $M = n + 2 \to \infty$,
`fanoAdvantageBound (PMF.uniformFintype (Fin (n + 2))) (c * Real.log (n + 2))` converges to $c$.
This is the sharp asymptotic formulation of the $O(\log M)$ scaling remark in Section 5.1
(`sections/bounds.tex:27-32`). -/
theorem tendsto_fanoAdvantageBound_uniform_mul_log {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ fanoAdvantageBound (PMF.uniformFintype (Fin (n + 2)))
        (c * Real.log (n + 2 : ℝ)))
      Filter.atTop (nhds c) := by
  rcases hc1.eq_or_lt with rfl | hc_lt
  · simp_rw [show ∀ n : ℕ, fanoAdvantageBound (PMF.uniformFintype (Fin (n + 2)))
        (1 * Real.log (n + 2 : ℝ)) = 1 from fun n ↦
      fanoAdvantageBound_of_le (by rw [pmfShannonEntropyReal_uniform_fin]; simp)]
    exact tendsto_const_nhds
  · set t : ℕ → ℝ := fun n ↦
      fanoMinError (Real.log (n + 2 : ℝ)) (c * Real.log (n + 2 : ℝ)) (n + 2)
    have hn1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hn2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv1 := tendsto_inv_atTop_zero.comp hn1
    have hinv2 := tendsto_inv_atTop_zero.comp hn2
    have hinv_log1 := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hn1)
    have hlog_ratio : Filter.Tendsto
        (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / Real.log ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have hlog_small : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + ((n : ℝ) + 1)⁻¹))
          Filter.atTop (nhds 0) := by
        simpa [Real.log_one, Function.comp_def] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp
            (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv1)
      have hadd1 : Filter.Tendsto
          (fun n : ℕ ↦ 1 + Real.log (1 + ((n : ℝ) + 1)⁻¹) / Real.log ((n : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_small.mul hinv_log1)
      refine hadd1.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlog1_ne : Real.log ((n : ℝ) + 1) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
      dsimp only; rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) by field_simp; ring,
        Real.log_mul hn1_pos.ne' (by positivity), add_div, div_self hlog1_ne]
    have hhi : Filter.Tendsto
        (fun n : ℕ ↦ (1 - c) * Real.log ((n : ℝ) + 2) / Real.log ((n : ℝ) + 1))
        Filter.atTop (nhds (1 - c)) := by
      simpa [mul_div_assoc] using (tendsto_const_nhds (x := 1 - c)).mul hlog_ratio
    have hlo : Filter.Tendsto
        (fun n : ℕ ↦ ((1 - c) * Real.log ((n : ℝ) + 2) - Real.log 2) / Real.log ((n : ℝ) + 1))
        Filter.atTop (nhds (1 - c)) := by
      have h := hhi.sub ((tendsto_const_nhds (x := Real.log 2)).mul hinv_log1)
      simp only [mul_zero, sub_zero] at h
      exact h.congr fun n ↦ by simp only [Function.comp_apply, div_eq_mul_inv]; ring
    have ht_bounds : ∀ n : ℕ, 1 ≤ n →
        ((1 - c) * Real.log ((n : ℝ) + 2) - Real.log 2) / Real.log ((n : ℝ) + 1) ≤ t n ∧
        t n ≤ (1 - c) * Real.log ((n : ℝ) + 2) / Real.log ((n : ℝ) + 1) := fun n hn ↦ by
      have hlogM : 0 < Real.log ((n : ℝ) + 2) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
      have hlog1 : 0 < Real.log ((n : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      have hb : Real.log ((n : ℝ) + 2) - c * Real.log ((n : ℝ) + 2) ≤
          Real.log ((n + 2 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_ofNat]; nlinarith
      have hmem := fanoMinError_mem_Icc (by omega : 2 ≤ n + 2) hb
      have hf0 := fanoEpsFunc_fanoMinError_eq_zero (by omega : 2 ≤ n + 2) (by nlinarith) hb
      rw [fanoEpsFunc_def, Nat.cast_add, Nat.cast_ofNat,
        show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring] at hf0
      have ht_le1 : t n ≤ 1 := by
        have : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
        dsimp [t]; linarith [hmem.2]
      exact ⟨(div_le_iff₀ hlog1).2 (by dsimp [t]; linarith [Real.binEntropy_le_log_two (p := t n)]),
        (le_div_iff₀ hlog1).2 (by dsimp [t]; linarith [Real.binEntropy_nonneg hmem.1 ht_le1])⟩
    have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds (1 - c)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ (ht_bounds n hn).1)
        ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ (ht_bounds n hn).2)
    have heq : ∀ n : ℕ, fanoAdvantageBound (PMF.uniformFintype (Fin (n + 2)))
        (c * Real.log (n + 2 : ℝ)) =
        (1 - t n - ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹) := fun n ↦ by
      have hlogM : 0 < Real.log ((n : ℝ) + 2) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
      have hH := pmfShannonEntropyReal_uniform_fin (n + 2)
      rw [Nat.cast_add, Nat.cast_ofNat] at hH
      rw [fanoAdvantageBound_of_lt (by rw [hH]; nlinarith), advantageFromError_def,
        baselineSuccessProb_uniformFintype, hH, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    simp_rw [heq]
    have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 - t n - ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds c) := by
      simpa [sub_sub_cancel] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto).sub hinv2
    have hden : Filter.Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv2
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv; exact hdiv

private lemma fanoEpsFunc_fin2_one_eighth_neg :
    fanoEpsFunc (Real.log 2) ((1 / 2 : ℝ) * Real.log 2) 2 (1 / 8) < 0 := by
  rw [fanoEpsFunc_eq_explicit]
  have hlog2_sub : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have h78 : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
  rw [hlog2_sub, Real.log_one, mul_zero, sub_zero, h78]
  have hlog_inv : Real.log ((1 / 8 : ℝ)) = -3 * Real.log 2 := by
    rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  have hlog_78 : Real.log ((7 / 8 : ℝ)) = Real.log 7 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    ring
  rw [hlog_inv, hlog_78]
  have hid :
      Real.log 2 - (1 / 2 : ℝ) * Real.log 2 + (1 / 8 : ℝ) * (-3 * Real.log 2) +
        (7 / 8 : ℝ) * (Real.log 7 - 3 * Real.log 2) =
        (1 / 8 : ℝ) * Real.log ((7 ^ 7 : ℝ) / (2 ^ 20 : ℝ)) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

private lemma fanoEpsFunc_fin4_three_sixteenths_pos :
    0 < fanoEpsFunc (Real.log 4) ((1 / 2 : ℝ) * Real.log 4) 4 (3 / 16) := by
  rw [fanoEpsFunc_eq_explicit]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    ring
  have hlog316 : Real.log ((3 / 16 : ℝ)) = Real.log 3 - 4 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    ring
  have hlog1316 : Real.log ((1 - 3 / 16 : ℝ)) = Real.log 13 - 4 * Real.log 2 := by
    rw [show (1 - 3 / 16 : ℝ) = 13 / 16 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    ring
  have hlog4_sub : Real.log (((4 : ℕ) : ℝ) - 1) = Real.log 3 := by norm_num
  rw [hlog4, hlog316, hlog1316, hlog4_sub]
  have hid :
      2 * Real.log 2 - (1 / 2 : ℝ) * (2 * Real.log 2) +
        (3 / 16 : ℝ) * (Real.log 3 - 4 * Real.log 2) +
        (1 - 3 / 16 : ℝ) * (Real.log 13 - 4 * Real.log 2) -
        (3 / 16 : ℝ) * Real.log 3 =
        (1 / 16 : ℝ) * Real.log ((13 ^ 13 : ℝ) / (2 ^ 48 : ℝ)) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    ring
  rw [hid]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- **Finite-$M$ separation in the uniform-prior $\epsilon \approx c \log M$ regime**
(Section 5.1, `sections/bounds.tex:32`, `arXiv:2210.13662v2`): whereas
`tendsto_fanoAdvantageBound_uniform_mul_log` proves $\lim_{M \to \infty}
\mathrm{fanoAdvantageBound}(\mathrm{Unif}(M), c \log M) = c$, for finite $M = 2, 4$ and
$c = 1/2$, `fanoAdvantageBound (PMF.uniformFintype (Fin 4)) ((1 / 2) * Real.log 4) < 3 / 4`
while `3 / 4 < fanoAdvantageBound (PMF.uniformFintype (Fin 2)) ((1 / 2) * Real.log 2)`, via
$2^{48} < 13^{13}$ and $7^7 < 2^{20}$. -/
theorem fanoAdvantageBound_uniform_fin4_lt_fin2_at_half_log :
    fanoAdvantageBound (PMF.uniformFintype (Fin 4)) ((1 / 2 : ℝ) * Real.log 4) < 3 / 4 ∧
      3 / 4 < fanoAdvantageBound (PMF.uniformFintype (Fin 2)) ((1 / 2 : ℝ) * Real.log 2) := by
  have hH4 :
      InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 4)) = Real.log 4 := by
    simpa using pmfShannonEntropyReal_uniform_fin 4
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlt4 :
      (1 / 2 : ℝ) * Real.log 4 <
        InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 4)) := by
    rw [hH4]
    linarith
  have hb4 : Real.log ((4 : ℕ) : ℝ) - (1 / 2 : ℝ) * Real.log 4 ≤ Real.log ((4 : ℕ) : ℝ) := by
    norm_num
    linarith
  have ht4_lt :
      (3 / 16 : ℝ) < fanoMinError (Real.log 4) ((1 / 2 : ℝ) * Real.log 4) 4 := by
    have h := (zero_lt_fanoEpsFunc_iff_lt_fanoMinError (M := 4) (by norm_num) hb4
      ⟨by norm_num, by norm_num⟩).1 fanoEpsFunc_fin4_three_sixteenths_pos
    simpa using h
  have hadv4 :
      fanoAdvantageBound (PMF.uniformFintype (Fin 4)) ((1 / 2 : ℝ) * Real.log 4) < 3 / 4 := by
    rw [fanoAdvantageBound_of_lt hlt4, advantageFromError_def, baselineSuccessProb_uniformFintype,
      hH4, Fintype.card_fin]
    norm_num at ht4_lt ⊢
    linarith
  have hH2 :
      InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) = Real.log 2 := by
    simpa using pmfShannonEntropyReal_uniform_fin 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt2 :
      (1 / 2 : ℝ) * Real.log 2 <
        InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 2)) := by
    rw [hH2]
    linarith
  have hb2 : Real.log ((2 : ℕ) : ℝ) - (1 / 2 : ℝ) * Real.log 2 ≤ Real.log ((2 : ℕ) : ℝ) := by
    norm_num
    linarith
  have ht2_le :
      fanoMinError (Real.log 2) ((1 / 2 : ℝ) * Real.log 2) 2 ≤ 1 / 8 := by
    have h := (fanoEpsFunc_le_zero_iff_fanoMinError_le (M := 2) le_rfl hb2
      ⟨by norm_num, by norm_num⟩).1 fanoEpsFunc_fin2_one_eighth_neg.le
    simpa using h
  have ht2_ne :
      fanoMinError (Real.log 2) ((1 / 2 : ℝ) * Real.log 2) 2 ≠ 1 / 8 := fun heq ↦ by
    have hf0 := fanoEpsFunc_fanoMinError_eq_zero (M := 2) le_rfl (by linarith) hb2
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, heq] at hf0
    linarith [fanoEpsFunc_fin2_one_eighth_neg]
  have ht2_lt :
      fanoMinError (Real.log 2) ((1 / 2 : ℝ) * Real.log 2) 2 < 1 / 8 :=
    lt_of_le_of_ne ht2_le ht2_ne
  have hadv2 :
      3 / 4 < fanoAdvantageBound (PMF.uniformFintype (Fin 2)) ((1 / 2 : ℝ) * Real.log 2) := by
    rw [fanoAdvantageBound_of_lt hlt2, advantageFromError_def, baselineSuccessProb_uniformFintype,
      hH2, Fintype.card_fin]
    norm_num at ht2_lt ⊢
    linarith
  exact ⟨hadv4, hadv2⟩

/-- **Strict finite-$M$ difference across $M = 2$ and $M = 4$ at $\epsilon = \frac{1}{2} \log M$**
(Section 5.1, `sections/bounds.tex:32`, `arXiv:2210.13662v2`). -/
theorem fanoAdvantageBound_uniform_fin2_ne_fin4_at_half_log :
    fanoAdvantageBound (PMF.uniformFintype (Fin 2)) ((1 / 2 : ℝ) * Real.log 2) ≠
      fanoAdvantageBound (PMF.uniformFintype (Fin 4)) ((1 / 2 : ℝ) * Real.log 4) := by
  linarith [fanoAdvantageBound_uniform_fin4_lt_fin2_at_half_log]
end FanoInequalityAndAlgorithm1

end Papers.arxiv_2210_13662

end
