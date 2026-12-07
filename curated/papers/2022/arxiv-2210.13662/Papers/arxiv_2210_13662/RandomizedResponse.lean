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

public import Papers.arxiv_2210_13662.Fano

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Generalized Randomized Response and Tightness of Fano's Inequality

This module formalizes Section 5.2 (generalized randomized response, Eqs. 8–9 in
`sections/bounds.tex:59-77`) and Appendix A.2 (, tightness of Fano's
inequality for randomized response, `sections/appendix.tex:69-87`, numbered Appendix A.3 in `v1`)
of Chuan Guo, Alexandre Sablayrolles, and Maziar Sanjabi, *"Analyzing Privacy Leakage in Machine
Learning via Multiple Hypothesis Testing: A Lesson From Fano"* (`arXiv:2210.13662v2`), under
standard Lean axioms.

In `arXiv:2210.13662v2`, the pure $\epsilon$-DP sentence (`sections/bounds.tex:69`) and the
Section 5.2 tightness remark (`sections/bounds.tex:78`) were commented out in the main text,
while Appendix A.2 (`sections/appendix.tex:69-87`, referenced from Section 6.1 at
`sections/experiment.tex:21`; Appendix A.3 in `v1`) remains active. We retain
`isPureDPKernel_randomizedResponseKernel` as an auxiliary characterization alongside the full
uniform-prior Fano tightness analysis and a non-degenerate witness on `Fin 3` with $q = 1 / 2$.

## Main declarations

- **Generalized randomized response mechanism (Section 5.2)**:
  - `randomizedResponseProb`, `randomizedResponseProb_def`, `randomizedResponseProb_self`,
    `randomizedResponseProb_of_ne`, `randomizedResponseProb_comm`,
    `randomizedResponseProb_nonneg`, `sum_randomizedResponseProb_eq_one`: transition probabilities
    of the $M$-ary generalized randomized response mechanism.
  - `randomizedResponsePMF`, `randomizedResponsePMF_apply`, `toReal_randomizedResponsePMF_apply`,
    `randomizedResponseKernel`, `randomizedResponseKernel_def`, `randomizedResponseKernel_apply`,
    `randomizedResponseKernel_apply_singleton`, `toReal_randomizedResponseKernel_singleton`,
    `isMarkovKernel_randomizedResponseKernel`: PMF and Markov kernel $\kappa_{\mathrm{RR}}$.
  - `isPureDPKernel_randomizedResponseKernel`: pure $\epsilon$-DP guarantee with
    $\epsilon = \log\bigl((1 - q + q / M) / (q / M)\bigr)$.
- **Posterior distribution, MAP optimality, and tightness of Fano's inequality (Section 5.2 &
  Appendix A.2)**:
  - `posterior_randomizedResponse_uniform`: Bayes posterior $\mathbb{P}(X = x \mid Y = y)$ under
    a uniform prior.
  - `attackSuccessProb_randomizedResponse_uniform`,
    `attackSuccessProb_randomizedResponse_uniform_le_id`,
    `attackErrorProb_randomizedResponse_uniform`, `attackAdvantage_randomizedResponse_uniform`:
    exact success probability, MAP optimality, error probability $q - q / M$, and advantage
    $1 - q$ of the identity estimator under a uniform prior.
  - `condEntropy_randomizedResponse_uniform_eq`,
    `condEntropy_randomizedResponse_uniform_eq_fano`,
    `fanoFunc_randomizedResponse_uniform_eq_zero`, `mutualInfoReal_randomizedResponse_uniform`,
    `fanoAdvantageBound_randomizedResponse_uniform`, `randomizedResponse_nontrivial_witness`:
    closed-form conditional entropy, exact equality in Fano's inequality, closed-form mutual
    information, exact attainment of the Fano advantage bound $1 - q$, and non-degenerate `Fin 3`
    witness at $q = 1 / 2$.

## Source correspondence

- Section 5.2 (, Eqs. 8–9 in
  `sections/bounds.tex:59-77`):
  - Generalized randomized response (, Eq. 8,
    `sections/bounds.tex:59-68`) and auxiliary pure $\epsilon$-DP bound (`sections/bounds.tex:69`,
    commented out in `v2`): `randomizedResponseProb`, `randomizedResponsePMF`,
    `randomizedResponseKernel`, `isMarkovKernel_randomizedResponseKernel`,
    `isPureDPKernel_randomizedResponseKernel`.
  - Exact mutual information (, Eq. 9,
    `sections/bounds.tex:70-77`): `mutualInfoReal_randomizedResponse_uniform`.
  - Tightness remark (`sections/bounds.tex:78`, commented out in `v2`; active in Appendix A.2 and
    referenced in Section 6.1 at `sections/experiment.tex:21`).
- Appendix A.2 ( in
  `sections/appendix.tex:69-87`; Appendix A.3 in `v1`):
  - Bayes posterior distribution (`sections/appendix.tex:72-79`):
    `posterior_randomizedResponse_uniform`.
  - MAP estimator and tightness of Fano's inequality (`sections/appendix.tex:80-87`):
    `attackSuccessProb_randomizedResponse_uniform`,
    `attackSuccessProb_randomizedResponse_uniform_le_id`,
    `attackErrorProb_randomizedResponse_uniform`, `attackAdvantage_randomizedResponse_uniform`,
    `condEntropy_randomizedResponse_uniform_eq`,
    `condEntropy_randomizedResponse_uniform_eq_fano`,
    `fanoFunc_randomizedResponse_uniform_eq_zero`,
    `fanoAdvantageBound_randomizedResponse_uniform`, `randomizedResponse_nontrivial_witness`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_13662

/-! ### Finite-Alphabet Joint Measure Helpers -/

section PrivateJointHelpers

variable {ι Y : Type*}

private lemma compProd_singleton_rr [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure ι) [SFinite μ] (κ : Kernel ι Y) [IsSFiniteKernel κ] (x : ι) (y : Y) :
    (μ ⊗ₘ κ) {(x, y)} = μ {x} * κ x {y} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [mul_comm]

private lemma compProd_real_singleton_rr [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (x : ι) (y : Y) :
    (p.toMeasure ⊗ₘ κ).real {(x, y)} = (p x).toReal * (κ x {y}).toReal := by
  rw [Measure.real, compProd_singleton_rr,
    p.toMeasure_apply_singleton x (measurableSet_singleton x), ENNReal.toReal_mul]

private lemma snd_compProd_real_singleton_rr [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (y : Y) :
    (p.toMeasure ⊗ₘ κ).snd.real {y} = ∑ x : ι, (p x).toReal * (κ x {y}).toReal := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), show Prod.snd ⁻¹' ({y} : Set Y) =
      ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (ι × Y)) : Set (ι × Y)) by
      ext ⟨x', y'⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Measure.real, compProd_real_singleton_rr]

end PrivateJointHelpers

/-! ### Section 5.2 & Appendix A.2: Generalized Randomized Response and Fano Tightness -/

section RandomizedResponseAndTightness

variable {ι : Type*} [DecidableEq ι]

/-- **Transition probability of the generalized randomized response mechanism** (Section 5.2,
Eq. 8, `sections/bounds.tex:59-68`) on an $M$-element candidate set: outputs the true value $x$
with probability $1 - q + q / M$ and each other value $y \ne x$ with probability $q / M$. -/
noncomputable def randomizedResponseProb (M : ℕ) (q : ℝ) (x y : ι) : ℝ :=
  if y = x then 1 - q + q / (M : ℝ) else q / (M : ℝ)
/-- Definitional unfolding of `randomizedResponseProb`. -/
lemma randomizedResponseProb_def (M : ℕ) (q : ℝ) (x y : ι) : randomizedResponseProb M q x y =
      if y = x then 1 - q + q / (M : ℝ) else q / (M : ℝ) := by rfl
/-- Diagonal evaluation of `randomizedResponseProb`: $\mathbb{P}(Y = x \mid X = x) = 1 - q + q/M$.
-/
@[simp, grind =] lemma randomizedResponseProb_self (M : ℕ) (q : ℝ) (x : ι) :
    randomizedResponseProb M q x x = 1 - q + q / (M : ℝ) := by simp [randomizedResponseProb]
/-- Off-diagonal evaluation of `randomizedResponseProb`: for $y \ne x$, $\mathbb{P}(Y = y \mid X =
x) = q / M$. -/
lemma randomizedResponseProb_of_ne (M : ℕ) (q : ℝ) {x y : ι} (h : y ≠ x) :
    randomizedResponseProb M q x y = q / (M : ℝ) := by simp [randomizedResponseProb, h]
/-- Symmetry of `randomizedResponseProb`: $\mathbb{P}(Y = y \mid X = x) = \mathbb{P}(Y = x \mid X =
y)$. -/
theorem randomizedResponseProb_comm (M : ℕ) (q : ℝ) (x y : ι) :
    randomizedResponseProb M q x y = randomizedResponseProb M q y x := by
  by_cases h : y = x
  · subst h; rfl
  · simp [randomizedResponseProb, h, Ne.symm h]
/-- Nonnegativity of `randomizedResponseProb M q x y` for $q \in [0, 1]$. -/
theorem randomizedResponseProb_nonneg (M : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : ι) :
    0 ≤ randomizedResponseProb M q x y := by
  rw [randomizedResponseProb_def]
  have hdiv : 0 ≤ q / (M : ℝ) := div_nonneg hq0 (Nat.cast_nonneg M)
  split_ifs <;> linarith

variable [Fintype ι] [Nonempty ι]

/-- The transition probabilities of `randomizedResponseProb (Fintype.card ι) q x` sum to $1$. -/
theorem sum_randomizedResponseProb_eq_one (q : ℝ) (x : ι) :
    ∑ y : ι, randomizedResponseProb (Fintype.card ι) q x y = 1 := by
  have hM_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), randomizedResponseProb_self]
  have herase : ∑ y ∈ Finset.univ.erase x, randomizedResponseProb (Fintype.card ι) q x y =
      ((Fintype.card ι : ℝ) - 1) * (q / (Fintype.card ι : ℝ)) := by
    rw [Finset.sum_congr rfl fun y hy ↦
        randomizedResponseProb_of_ne _ q (Finset.ne_of_mem_erase hy),
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [herase]; field_simp; ring
/-- **Probability mass function of the generalized randomized response mechanism** at input $x \in
\iota$ for $q \in [0, 1]$. -/
noncomputable def randomizedResponsePMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : ι) : PMF ι :=
  PMF.ofFintype
    (fun y ↦ ENNReal.ofReal (randomizedResponseProb (Fintype.card ι) q x y))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        randomizedResponseProb_nonneg (Fintype.card ι) hq0 hq1 x y,
        sum_randomizedResponseProb_eq_one, ENNReal.ofReal_one])
/-- Pointwise evaluation of `randomizedResponsePMF` in `ℝ≥0∞`. -/
@[grind =] lemma randomizedResponsePMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : ι) :
    randomizedResponsePMF q hq0 hq1 x y =
      ENNReal.ofReal (randomizedResponseProb (Fintype.card ι) q x y) := by rfl
/-- Real-valued pointwise evaluation of `randomizedResponsePMF`. -/
@[simp, grind =]
lemma toReal_randomizedResponsePMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : ι) :
    (randomizedResponsePMF q hq0 hq1 x y).toReal =
      randomizedResponseProb (Fintype.card ι) q x y := by
  rw [randomizedResponsePMF_apply,
    ENNReal.toReal_ofReal (randomizedResponseProb_nonneg (Fintype.card ι) hq0 hq1 x y)]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Generalized randomized response Markov kernel** $\kappa_{\mathrm{RR}} : \iota \leadsto \iota$
for noise parameter $q \in [0, 1]$. -/
noncomputable def randomizedResponseKernel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Kernel ι ι where
  toFun x := (randomizedResponsePMF q hq0 hq1 x).toMeasure
  measurable' := Measurable.of_discrete
/-- Definitional unfolding of `randomizedResponseKernel`. -/
lemma randomizedResponseKernel_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    randomizedResponseKernel (ι := ι) q hq0 hq1 =
      ⟨fun x ↦ (randomizedResponsePMF q hq0 hq1 x).toMeasure, Measurable.of_discrete⟩ := by rfl
/-- Pointwise evaluation of `randomizedResponseKernel` at input $x \in \iota$. -/
@[grind =] lemma randomizedResponseKernel_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : ι) :
    randomizedResponseKernel q hq0 hq1 x = (randomizedResponsePMF q hq0 hq1 x).toMeasure := by rfl
/-- Singleton evaluation of `randomizedResponseKernel` in `ℝ≥0∞`. -/
lemma randomizedResponseKernel_apply_singleton (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : ι) :
    randomizedResponseKernel q hq0 hq1 x {y} =
      ENNReal.ofReal (randomizedResponseProb (Fintype.card ι) q x y) := by
  rw [randomizedResponseKernel_apply,
    (randomizedResponsePMF q hq0 hq1 x).toMeasure_apply_singleton y (measurableSet_singleton y),
    randomizedResponsePMF_apply]
/-- Real-valued singleton evaluation of `randomizedResponseKernel`: $(\kappa_{\mathrm{RR}}(x,
\{y\}))_{\mathbb{R}} = \mathrm{randomizedResponseProb}(|\iota|, q, x, y)$. -/
@[simp, grind =]
lemma toReal_randomizedResponseKernel_singleton (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : ι) :
    (randomizedResponseKernel q hq0 hq1 x {y}).toReal =
      randomizedResponseProb (Fintype.card ι) q x y := by
  rw [randomizedResponseKernel_apply_singleton,
    ENNReal.toReal_ofReal (randomizedResponseProb_nonneg (Fintype.card ι) hq0 hq1 x y)]
/-- `randomizedResponseKernel q hq0 hq1` is a Markov kernel. -/
instance isMarkovKernel_randomizedResponseKernel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsMarkovKernel (randomizedResponseKernel (ι := ι) q hq0 hq1) :=
  ⟨fun x ↦ by rw [randomizedResponseKernel_apply]; infer_instance⟩
/-- **Pure $\epsilon$-differential privacy of generalized randomized response**
(`sections/bounds.tex:69`, commented out in `v2`): for $q \in (0, 1]$ and $M = |\iota|$, the
generalized randomized response mechanism satisfies pure $\epsilon$-DP with
$\epsilon = \log\bigl((1 - q + q / M) / (q / M)\bigr)$. -/
theorem isPureDPKernel_randomizedResponseKernel {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsPureDPKernel (randomizedResponseKernel (ι := ι) q hq0.le hq1)
      (Real.log ((1 - q + q / (Fintype.card ι : ℝ)) / (q / (Fintype.card ι : ℝ)))) := by
  set M : ℝ := (Fintype.card ι : ℝ); have hM_pos : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have hqM_pos : 0 < q / M := div_pos hq0 hM_pos
  have hdiag_ge : q / M ≤ 1 - q + q / M := by linarith
  have hratio_ge1 : 1 ≤ (1 - q + q / M) / (q / M) := (one_le_div hqM_pos).2 hdiag_ge
  have hratio_pos : 0 < (1 - q + q / M) / (q / M) := zero_lt_one.trans_le hratio_ge1
  set ε : ℝ := Real.log ((1 - q + q / M) / (q / M))
  have hε_nn : 0 ≤ ε := Real.log_nonneg hratio_ge1
  rw [isPureDPKernel_iff_measure_le _ hε_nn]
  intro k l O _
  classical
  have hO : O = ((Finset.univ.filter (· ∈ O) : Finset ι) : Set ι) := by ext y; simp
  rw [hO, ← sum_measure_singleton, ← sum_measure_singleton, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [randomizedResponseKernel_apply_singleton, randomizedResponseKernel_apply_singleton,
    ← ENNReal.ofReal_mul (Real.exp_nonneg ε), Real.exp_log hratio_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle_top : randomizedResponseProb (Fintype.card ι) q k y ≤ 1 - q + q / M := by
    rw [randomizedResponseProb_def]; split_ifs <;> linarith
  have hge_bot : q / M ≤ randomizedResponseProb (Fintype.card ι) q l y := by
    rw [randomizedResponseProb_def]; split_ifs <;> linarith
  calc randomizedResponseProb (Fintype.card ι) q k y
      ≤ 1 - q + q / M := hle_top
    _ = ((1 - q + q / M) / (q / M)) * (q / M) := (div_mul_cancel₀ _ hqM_pos.ne').symm
    _ ≤ ((1 - q + q / M) / (q / M)) * randomizedResponseProb (Fintype.card ι) q l y :=
        mul_le_mul_of_nonneg_left hge_bot hratio_pos.le
/-- **MAP adversary success probability against randomized response under a uniform prior**
(Appendix A.2, `sections/appendix.tex:80`): for $q \in [0, 1]$, the identity estimator
$\hat{g}(y) = y$ achieves success probability $1 - q + q / |\iota|$. -/
theorem attackSuccessProb_randomizedResponse_uniform {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    attackSuccessProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) id =
      1 - q + q / (Fintype.card ι : ℝ) := by
  have hM_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [attackSuccessProb_eq_sum]
  simp only [id_eq, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_randomizedResponseKernel_singleton, randomizedResponseProb_self, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
/-- **MAP optimality of the identity estimator $\hat{g}(y) = y$ against randomized response under a
uniform prior** (Appendix A.2, `sections/appendix.tex:80`): for any $q \in [0, 1]$ and any
estimator $\hat{g} : \iota \to \iota$,
`attackSuccessProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) gHat ≤
attackSuccessProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) id`. -/
theorem attackSuccessProb_randomizedResponse_uniform_le_id {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (gHat : ι → ι) :
    attackSuccessProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) gHat ≤
      attackSuccessProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) id := by
  rw [attackSuccessProb_eq_sum, attackSuccessProb_eq_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  simp only [id_eq, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_randomizedResponseKernel_singleton, randomizedResponseProb_self]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [randomizedResponseProb_def]; split_ifs <;> linarith
/-- **MAP adversary error probability against randomized response under a uniform prior**
(Appendix A.2, `sections/appendix.tex:80`): for $q \in [0, 1]$, the identity estimator
$\hat{g}(y) = y$ has error probability $t = q - q / |\iota|$. -/
theorem attackErrorProb_randomizedResponse_uniform {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    attackErrorProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) id =
      q - q / (Fintype.card ι : ℝ) := by
  rw [attackErrorProb_eq_one_sub_attackSuccessProb _ _ measurable_id,
    attackSuccessProb_randomizedResponse_uniform hq0 hq1]; ring
/-- **MAP adversary reconstruction advantage against randomized response under a uniform prior**
(Appendix A.2, `sections/appendix.tex:80`; Section 6.1, `sections/experiment.tex:19-21`): for
$|\iota| \ge 2$ and $q \in [0, 1]$, the identity estimator $\hat{g}(y) = y$ achieves exact
reconstruction advantage $\mathrm{Adv} = 1 - q$. -/
theorem attackAdvantage_randomizedResponse_uniform (hcard : 2 ≤ Fintype.card ι)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    attackAdvantage (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) id = 1 - q := by
  have hM_real : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard
  have hM_pos : 0 < (Fintype.card ι : ℝ) := by linarith
  have hM1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  rw [attackAdvantage_def, attackSuccessProb_randomizedResponse_uniform hq0 hq1,
    baselineSuccessProb_uniformFintype]
  field_simp; ring
private lemma snd_randomizedResponse_uniform {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : ι) :
    ((PMF.uniformFintype ι).toMeasure ⊗ₘ randomizedResponseKernel q hq0 hq1).snd.real {y} =
      (Fintype.card ι : ℝ)⁻¹ := by
  rw [snd_compProd_real_singleton_rr]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_randomizedResponseKernel_singleton]
  have hsymm : ∀ x : ι, randomizedResponseProb (Fintype.card ι) q x y =
        randomizedResponseProb (Fintype.card ι) q y x :=
    fun x ↦ randomizedResponseProb_comm (Fintype.card ι) q x y
  simp_rw [hsymm, ← Finset.mul_sum, sum_randomizedResponseProb_eq_one, mul_one]
/-- **Bayes posterior distribution of generalized randomized response under a uniform prior**
(Appendix A.2, `sections/appendix.tex:72-79`): for $q \in [0, 1]$ and any $x, y \in \iota$,
$\mathbb{P}(X = x \mid Y = y) = \mathbb{P}(X = x, Y = y) / \mathbb{P}(Y = y) = 1 - q + q / M$ if
$x = y$ and $q / M$ otherwise. -/
theorem posterior_randomizedResponse_uniform {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : ι) :
    ((PMF.uniformFintype ι).toMeasure ⊗ₘ randomizedResponseKernel q hq0 hq1).real {(x, y)} /
      ((PMF.uniformFintype ι).toMeasure ⊗ₘ randomizedResponseKernel q hq0 hq1).snd.real {y} =
      randomizedResponseProb (Fintype.card ι) q y x := by
  have hM_ne : ((Fintype.card ι : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [compProd_real_singleton_rr, snd_randomizedResponse_uniform hq0 hq1 y,
    PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_randomizedResponseKernel_singleton, mul_div_cancel_left₀ _ hM_ne,
    randomizedResponseProb_comm]
/-- **Closed-form conditional Shannon entropy $H(X \mid Y)$ of randomized response under a uniform
prior** (Appendix A.2, `sections/appendix.tex:80-86`): for $M = |\iota| \ge 2$ and $q \in [0, 1]$,
$H(X \mid Y) = h_{\mathrm{bin}}(q - q / M) + (q - q / M) \log(M - 1)$. -/
theorem condEntropy_randomizedResponse_uniform_eq (hcard : 2 ≤ Fintype.card ι)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.condEntropyReal
      ((PMF.uniformFintype ι).toMeasure ⊗ₘ randomizedResponseKernel q hq0 hq1) =
        Real.binEntropy (q - q / (Fintype.card ι : ℝ)) +
          (q - q / (Fintype.card ι : ℝ)) * Real.log ((Fintype.card ι : ℝ) - 1) := by
  set M : ℝ := (Fintype.card ι : ℝ); have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hcard
  have hM_pos : 0 < M := by linarith
  have hM1_pos : 0 < M - 1 := by linarith
  set ρ := (PMF.uniformFintype ι).toMeasure ⊗ₘ randomizedResponseKernel q hq0 hq1
  rw [InformationTheory.condEntropyReal_def]
  have hrow : ∀ y : ι, ∑ x : ι, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) =
        M⁻¹ * (Real.binEntropy (q - q / M) + (q - q / M) * Real.log (M - 1)) := fun y ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
    have hsing : ∀ x : ι, ρ.real {(x, y)} =
        M⁻¹ * randomizedResponseProb (Fintype.card ι) q x y := fun x ↦ by
      rw [compProd_real_singleton_rr, PMF.uniformFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, toReal_randomizedResponseKernel_singleton]
    have hsnd : ρ.snd.real {y} = M⁻¹ := snd_randomizedResponse_uniform hq0 hq1 y
    have hdiag : ρ.real {(y, y)} * Real.log (ρ.snd.real {y} / ρ.real {(y, y)}) =
        M⁻¹ * (-(1 - (q - q / M)) * Real.log (1 - (q - q / M))) := by
      rw [hsing y, hsnd, randomizedResponseProb_self,
        div_mul_cancel_left₀ (inv_ne_zero hM_pos.ne'), Real.log_inv,
        show 1 - q + q / M = 1 - (q - q / M) by ring]
      ring
    have hoff : ∑ x ∈ Finset.univ.erase y,
        ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) =
          M⁻¹ * (-(q - q / M) * Real.log (q - q / M) + (q - q / M) * Real.log (M - 1)) := by
      have hterm : ∀ x ∈ Finset.univ.erase y,
          ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) =
            M⁻¹ * ((q / M) * Real.log ((q / M)⁻¹)) := fun x hx ↦ by
        have hne : y ≠ x := (Finset.ne_of_mem_erase hx).symm
        rw [hsing x, hsnd, randomizedResponseProb_of_ne _ q hne,
          div_mul_cancel_left₀ (inv_ne_zero hM_pos.ne')]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
        Nat.cast_sub (by omega), Nat.cast_one]
      rcases hq0.eq_or_lt with rfl | hq_pos
      · simp
      · have hqM_pos : 0 < q / M := div_pos hq_pos hM_pos
        have hq_sub : q - q / M = (M - 1) * (q / M) := by field_simp
        rw [Real.log_inv, hq_sub, Real.log_mul hM1_pos.ne' hqM_pos.ne']; ring
    rw [hdiag, hoff, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]; ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; change M * (M⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
/-- **Tightness of Fano's inequality for randomized response under a uniform prior**
(Appendix A.2, `sections/appendix.tex:85-87`; Section 6.1, `sections/experiment.tex:21`): for
$|\iota| \ge 2$ and $q \in [0, 1]$, the MAP estimator $\hat{g} = \mathrm{id}$ attains exact equality
in Fano's inequality: $H(X \mid Y) = h_{\mathrm{bin}}(t) + t \log(|\iota| - 1)$, where $t =
\mathbb{P}(\hat{g}(Y) \ne X) = q - q / |\iota|$. -/
theorem condEntropy_randomizedResponse_uniform_eq_fano (hcard : 2 ≤ Fintype.card ι)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.condEntropyReal
      ((PMF.uniformFintype ι).toMeasure ⊗ₘ randomizedResponseKernel q hq0 hq1) = Real.binEntropy
          (attackErrorProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) id) +
        attackErrorProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) id *
          Real.log ((Fintype.card ι : ℝ) - 1) := by
  rw [condEntropy_randomizedResponse_uniform_eq hcard hq0 hq1,
    attackErrorProb_randomizedResponse_uniform hq0 hq1]
/-- Exact vanishing $f(t) = 0$ of the Fano constraint function for randomized response under a
uniform prior and MAP estimator $\hat{g} = \mathrm{id}$ (Appendix A.2,
`sections/appendix.tex:87`). -/
theorem fanoFunc_randomizedResponse_uniform_eq_zero (hcard : 2 ≤ Fintype.card ι)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    fanoFunc
      (InformationTheory.condEntropyReal
        ((PMF.uniformFintype ι).toMeasure ⊗ₘ randomizedResponseKernel q hq0 hq1))
      (Fintype.card ι)
      (attackErrorProb (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) id) = 0 := by
  rw [fanoFunc_def, condEntropy_randomizedResponse_uniform_eq_fano hcard hq0 hq1]; ring
/-- **Closed-form mutual information $I(X; Y)$ of randomized response under a uniform prior**
(Section 5.2, Eq. 9, `sections/bounds.tex:70-76`): for $M = |\iota| \ge 2$ and $q \in [0, 1]$,
$I(X; Y) = \log M - \bigl(h_{\mathrm{bin}}(q - q / M) + (q - q / M) \log(M - 1)\bigr)$. -/
theorem mutualInfoReal_randomizedResponse_uniform (hcard : 2 ≤ Fintype.card ι)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    mutualInfoReal (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1) =
      Real.log (Fintype.card ι) - (Real.binEntropy (q - q / (Fintype.card ι : ℝ)) +
          (q - q / (Fintype.card ι : ℝ)) * Real.log ((Fintype.card ι : ℝ) - 1)) := by
  rw [mutualInfoReal_eq_shannonEntropy_sub_condEntropy,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ι)).2 rfl,
    condEntropy_randomizedResponse_uniform_eq hcard hq0 hq1]
/-- **Exact attainment of the Fano advantage bound for randomized response under a uniform prior**
(Section 5.2, Section 6.1, and Appendix A.2, `sections/appendix.tex:69-87`,
`sections/experiment.tex:21`): evaluating `fanoAdvantageBound` at the exact mutual information
$\epsilon = I(X; Y)$ of randomized response under a uniform prior yields $1 - q$, matching the MAP
adversary's reconstruction advantage `attackAdvantage = 1 - q`. -/
theorem fanoAdvantageBound_randomizedResponse_uniform (hcard : 2 ≤ Fintype.card ι)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    fanoAdvantageBound (PMF.uniformFintype ι)
      (mutualInfoReal (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1)) = 1 - q := by
  set M : ℕ := Fintype.card ι; have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hcard
  have hp : baselineSuccessProb (PMF.uniformFintype ι) < 1 := by
    rw [baselineSuccessProb_uniformFintype]; exact inv_lt_one_of_one_lt₀ (by linarith)
  rw [fanoAdvantageBound_eq_advantageFromError hcard _ _ hp]
  have hunif : InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype ι) = Real.log (M : ℝ) :=
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ι)).2 rfl
  have hmin : fanoMinError (InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype ι))
      (mutualInfoReal (PMF.uniformFintype ι) (randomizedResponseKernel q hq0 hq1)) M =
        q - q / (M : ℝ) := by
    refine fanoMinError_eq_of_fanoEpsFunc_eq_zero hcard ⟨?_, ?_⟩ ?_
    · have : q / (M : ℝ) ≤ q := div_le_self hq0 (by linarith); linarith
    · have hsub_nn : 0 ≤ 1 - (M : ℝ)⁻¹ := by
        have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith
      have : q * (1 - (M : ℝ)⁻¹) ≤ 1 * (1 - (M : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hq1 hsub_nn
      linarith [show q - q / (M : ℝ) = q * (1 - (M : ℝ)⁻¹) by ring]
    · rw [fanoEpsFunc_def, hunif, mutualInfoReal_randomizedResponse_uniform hcard hq0 hq1]; ring
  rw [hmin, ← attackErrorProb_randomizedResponse_uniform hq0 hq1,
    ← attackAdvantage_eq_advantageFromError _ _ measurable_id,
    attackAdvantage_randomizedResponse_uniform hcard hq0 hq1]

end RandomizedResponseAndTightness

/-- **Non-degenerate joint-hypothesis witness for generalized randomized response and Fano
tightness**: on `Fin 3` with uniform prior $p = \mathrm{Unif}(\mathrm{Fin}\,3)$ ($p^* = 1/3 < 1$)
and randomized response noise parameter $q = 1/2$, the mechanism kernel $\kappa_{\mathrm{RR}}$
satisfies pure $\epsilon_{\mathrm{DP}}$-DP with $\epsilon_{\mathrm{DP}} = \log 4 > 0$,
$\epsilon_{\mathrm{MI}}$-MI-DP with exact mutual information $\epsilon_{\mathrm{MI}} =
\frac{1}{3} \log 2 \in (0, H(p))$, MAP optimality with exact reconstruction advantage
$\mathrm{Adv}(p, \kappa_{\mathrm{RR}}, \mathrm{id}) = 1/2$, and exact equality with the Fano
advantage bound $\mathrm{fanoAdvantageBound}(p, \epsilon_{\mathrm{MI}}) = 1/2 < 1$. -/
theorem randomizedResponse_nontrivial_witness :
    let p : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let q : ℝ := 1 / 2
    let κ : Kernel (Fin 3) (Fin 3) := randomizedResponseKernel q (by norm_num) (by norm_num)
    let εDP : ℝ := Real.log 4
    let εMI : ℝ := (1 / 3 : ℝ) * Real.log 2
    2 ≤ Fintype.card (Fin 3) ∧
      baselineSuccessProb p < 1 ∧
      0 < εDP ∧
      IsPureDPKernel κ εDP ∧
      0 < εMI ∧
      εMI < InformationTheory.pmfShannonEntropyReal p ∧
      IsMutualInfoDP κ p εMI ∧
      mutualInfoReal p κ = εMI ∧
      attackAdvantage p κ id = 1 / 2 ∧
      fanoAdvantageBound p εMI = 1 / 2 ∧
      attackAdvantage p κ id = fanoAdvantageBound p εMI ∧
      fanoAdvantageBound p εMI < 1 := by
  intro p q κ εDP εMI
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hq0 : (0 : ℝ) ≤ q := by norm_num [q]
  have hq0_pos : (0 : ℝ) < q := by norm_num [q]
  have hq1 : q ≤ 1 := by norm_num [q]
  have hbase : baselineSuccessProb p = (3 : ℝ)⁻¹ := by simp [p]
  have hp : baselineSuccessProb p < 1 := by rw [hbase]; norm_num
  have hεDP_pos : 0 < εDP := Real.log_pos (by norm_num)
  have hDP_raw := isPureDPKernel_randomizedResponseKernel (ι := Fin 3) hq0_pos hq1
  have hDP_arg :
      (1 - q + q / (Fintype.card (Fin 3) : ℝ)) / (q / (Fintype.card (Fin 3) : ℝ)) = 4 := by
    rw [Fintype.card_fin]
    norm_num [q]
  have hDP : IsPureDPKernel κ εDP := by
    dsimp only [κ, εDP]
    rw [hDP_arg] at hDP_raw
    exact hDP_raw
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hεMI_pos : 0 < εMI := mul_pos (by norm_num) hlog2
  have hH : InformationTheory.pmfShannonEntropyReal p = Real.log 3 := by
    simpa [p] using (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p).2 rfl
  have hεMI_lt : εMI < InformationTheory.pmfShannonEntropyReal p := by
    have hlog2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [hH]
    dsimp only [εMI]
    linarith
  have hmi_eq : mutualInfoReal p κ = εMI := by
    rw [mutualInfoReal_randomizedResponse_uniform hcard hq0 hq1, Fintype.card_fin, Nat.cast_ofNat]
    have hq_sub : q - q / (3 : ℝ) = 1 / 3 := by norm_num [q]
    have h3_sub : (3 : ℝ) - 1 = 2 := by norm_num
    rw [hq_sub, h3_sub, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]
    have h13 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
    have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
    have hlog23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [h13, hlog13, hlog23]
    dsimp only [εMI]
    ring
  have hMI : IsMutualInfoDP κ p εMI :=
    (isMutualInfoDP_iff_mutualInfoReal_le (channelMutualInfo_pmf_ne_top p κ) hεMI_pos.le).2
      hmi_eq.le
  have hadv_eq : attackAdvantage p κ id = 1 / 2 := by
    rw [attackAdvantage_randomizedResponse_uniform hcard hq0 hq1]
    norm_num [q]
  have hfano_eq : fanoAdvantageBound p εMI = 1 / 2 := by
    rw [← hmi_eq]
    calc fanoAdvantageBound p (mutualInfoReal p κ) = 1 - q :=
          fanoAdvantageBound_randomizedResponse_uniform hcard hq0 hq1
      _ = 1 / 2 := by norm_num [q]
  exact ⟨hcard, hp, hεDP_pos, hDP, hεMI_pos, hεMI_lt, hMI, hmi_eq,
    hadv_eq, hfano_eq, hadv_eq.trans hfano_eq.symm, by rw [hfano_eq]; norm_num⟩

end Papers.arxiv_2210_13662

end
