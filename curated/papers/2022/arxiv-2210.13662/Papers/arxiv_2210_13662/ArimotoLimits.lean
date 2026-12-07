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

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Arimoto–Rényi Posterior Form and Shannon Limits as $\alpha \to 1$

This module formalizes the Arimoto–Rényi conditional entropy posterior representation and the
$\alpha \to 1$ Shannon convergence results from Appendix A.1 of
Chuan Guo, Alexandre Sablayrolles, and Maziar Sanjabi, *"Analyzing Privacy Leakage in Machine
Learning via Multiple Hypothesis Testing: A Lesson From Fano"* (`arXiv:2210.13662v2`), under
standard Lean axioms.

## Main declarations

- `arimotoCondEntropy_eq_marginal_posterior`: marginal-posterior representation of
  Arimoto–Rényi conditional entropy (Appendix A.1, Eq. 15, ,
  `sections/appendix.tex:35`, with the outer sum over $y$ restored):
  $$H_\alpha(X \mid Y) = \frac{\alpha}{1-\alpha} \log \sum_{y \in Y} \mathbb{P}(Y = y)
  \Bigl(\sum_{x \in \iota} \mathbb{P}(X = x \mid Y = y)^\alpha\Bigr)^{1/\alpha}.$$
- `arimotoCondEntropy_eq_paper_eq18`: literal Appendix A.1 Eq. 15 (,
  `sections/appendix.tex:35`) exponential form (with the missing outer sum over $y$ restored):
  $$H_\alpha(X \mid Y) = \frac{\alpha}{1-\alpha} \log \sum_{y \in Y} \mathbb{P}(Y = y)
  \exp\Bigl(\frac{1-\alpha}{\alpha} H_\alpha(X \mid Y = y)\Bigr).$$
- `tendsto_renyiEntropyReal_nhdsWithin_one`, `tendsto_renyiEntropyReal_nhdsGT_one`,
  `continuousWithinAt_renyiEntropyReal_Ici_one`:
  convergence $H_\alpha(\mathbf{p}) \to H(\mathbf{p})$ as $\alpha \to 1$ ($\alpha \to 1^+$) and
  right-hand continuity on $[1, \infty)$ at $\alpha = 1$.
- `tendsto_arimotoCondEntropy_nhdsWithin_one`, `tendsto_arimotoCondEntropy_nhdsGT_one`,
  `continuousWithinAt_arimotoCondEntropy_Ici_one`:
  convergence $H_\alpha(X \mid Y) \to H(X \mid Y)$ as $\alpha \to 1$ ($\alpha \to 1^+$) and
  right-hand continuity on $[1, \infty)$ at $\alpha = 1$.
- `tendsto_arimotoMutualInfo_nhdsWithin_one`, `tendsto_arimotoMutualInfo_nhdsGT_one`,
  `continuousWithinAt_arimotoMutualInfo_Ici_one`:
  convergence $I_\alpha(X; Y) \to I(X; Y)$ as $\alpha \to 1$ ($\alpha \to 1^+$) and right-hand
  continuity on $[1, \infty)$ at $\alpha = 1$.

## Source correspondence

- Appendix A.1 (,
  `sections/appendix.tex`):
  - Rényi entropy limit $H_\alpha(X) \to H(X)$ as $\alpha \to 1$ and continuity at $\alpha = 1$:
    `tendsto_renyiEntropyReal_nhdsWithin_one`, `tendsto_renyiEntropyReal_nhdsGT_one`,
    `continuousWithinAt_renyiEntropyReal_Ici_one`.
  - Arimoto–Rényi conditional entropy posterior form (Eq. 15, ,
    `sections/appendix.tex:35`, repaired with outer $\sum_y$):
    `arimotoCondEntropy_eq_marginal_posterior`, `arimotoCondEntropy_eq_paper_eq18`.
  - Arimoto–Rényi conditional entropy limit $H_\alpha(X \mid Y) \to H(X \mid Y)$ as
    $\alpha \to 1$ and continuity at $\alpha = 1$:
    `tendsto_arimotoCondEntropy_nhdsWithin_one`, `tendsto_arimotoCondEntropy_nhdsGT_one`,
    `continuousWithinAt_arimotoCondEntropy_Ici_one`.
  - Arimoto mutual information limit $I_\alpha(X; Y) \to I(X; Y)$ as $\alpha \to 1$ and
    continuity at $\alpha = 1$: `tendsto_arimotoMutualInfo_nhdsWithin_one`,
    `tendsto_arimotoMutualInfo_nhdsGT_one`, `continuousWithinAt_arimotoMutualInfo_Ici_one`.
-/

namespace Papers.arxiv_2210_13662

open MeasureTheory ProbabilityTheory Filter

public section

variable {ι Y : Type*}

private lemma compProd_real_singleton [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (x : ι) (y : Y) :
    (p.toMeasure ⊗ₘ κ).real {(x, y)} = (p x).toReal * (κ x {y}).toReal := by
  have := Fintype.ofFinite ι
  rw [Measure.real, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [p.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]

private lemma compProd_snd_real_singleton [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (y : Y) :
    (p.toMeasure ⊗ₘ κ).snd.real {y} = ∑ x : ι, (p.toMeasure ⊗ₘ κ).real {(x, y)} := by
  set ρ := p.toMeasure ⊗ₘ κ
  have hpre : Prod.snd ⁻¹' ({y} : Set Y) = ⋃ x ∈ (Finset.univ : Finset ι), {(x, y)} := by
    ext ⟨x, z⟩; simp [eq_comm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι)
      (fun x : ι ↦ ({(x, y)} : Set (ι × Y))) := by
    intro a _ b _ hab
    simp [hab]
  have hmeas : ρ.snd {y} = ∑ x : ι, ρ {(x, y)} := by
    rw [Measure.snd_apply (measurableSet_singleton y), hpre,
      measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton (x, y))]
  rw [Measure.real, hmeas, ENNReal.toReal_sum fun x _ ↦ measure_ne_top ρ _]
  rfl

private lemma compProd_real_le_snd_real [MeasurableSpace ι]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (x : ι) (y : Y) :
    (p.toMeasure ⊗ₘ κ).real {(x, y)} ≤ (p.toMeasure ⊗ₘ κ).snd.real {y} := by
  rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton y)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (by simp))

private lemma sum_compProd_snd_real_eq_one [MeasurableSpace ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    ∑ y : Y, (p.toMeasure ⊗ₘ κ).snd.real {y} = 1 := by
  set ρ := p.toMeasure ⊗ₘ κ
  have h1 : ∑ y : Y, ρ.snd {y} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [show (∑ y : Y, ρ.snd.real {y}) = (∑ y : Y, ρ.snd {y}).toReal from
    (ENNReal.toReal_sum fun y _ ↦ measure_ne_top ρ.snd _).symm, h1, ENNReal.toReal_one]

/-- **Marginal-posterior form of Arimoto–Rényi conditional entropy** (Appendix A.1, Eq. 15,
, `sections/appendix.tex:35`, with the outer sum over $y$ restored):
for $\alpha > 0$ with $\alpha \ne 1$ and any finite discrete Markov kernel $\kappa$,
$$H_\alpha(X \mid Y) = \frac{\alpha}{1-\alpha} \log \sum_{y \in Y} \mathbb{P}(Y = y)
\Bigl(\sum_{x \in \iota} \mathbb{P}(X = x \mid Y = y)^\alpha\Bigr)^{1/\alpha}.$$ -/
theorem arimotoCondEntropy_eq_marginal_posterior
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    arimotoCondEntropy α p κ =
      (α / (1 - α)) * Real.log
        (∑ y : Y, (p.toMeasure ⊗ₘ κ).snd.real {y} *
          (∑ x : ι, ((p.toMeasure ⊗ₘ κ).real {(x, y)} /
            (p.toMeasure ⊗ₘ κ).snd.real {y}) ^ α) ^ α⁻¹) := by
  rw [arimotoCondEntropy_of_ne_one hα1]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set ρ := p.toMeasure ⊗ₘ κ
  have hinner : ∀ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α = (ρ.real {(x, y)}) ^ α :=
    fun x ↦ by rw [compProd_real_singleton p κ x y]
  simp_rw [hinner]
  rcases (measureReal_nonneg (μ := ρ.snd) (s := {y})).eq_or_lt with hy0 | hy
  · have hzero : ∀ x : ι, ρ.real {(x, y)} = 0 := fun x ↦
      le_antisymm ((compProd_real_le_snd_real p κ x y).trans_eq hy0.symm) measureReal_nonneg
    simp [← hy0, hzero, Real.zero_rpow hα.ne', Real.zero_rpow (inv_ne_zero hα.ne')]
  · have hdiv : ∀ x : ι, (ρ.real {(x, y)} / ρ.snd.real {y}) ^ α =
        (ρ.real {(x, y)}) ^ α / (ρ.snd.real {y}) ^ α :=
      fun x ↦ Real.div_rpow measureReal_nonneg hy.le α
    have hsum_nn : 0 ≤ ∑ x : ι, (ρ.real {(x, y)}) ^ α :=
      Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg measureReal_nonneg α
    simp_rw [hdiv, ← Finset.sum_div]
    rw [Real.div_rpow hsum_nn (Real.rpow_nonneg hy.le α),
      ← Real.rpow_mul hy.le, mul_inv_cancel₀ hα.ne', Real.rpow_one,
      mul_div_cancel₀ _ hy.ne']

/-- **Literal Appendix A.1 Eq. 15 (, `sections/appendix.tex:35`)
exponential form of Arimoto–Rényi conditional entropy** (with the missing outer sum over $y$
restored): for $\alpha > 0$ with $\alpha \ne 1$ and any finite discrete Markov kernel $\kappa$,
$$H_\alpha(X \mid Y) = \frac{\alpha}{1-\alpha} \log \sum_{y \in Y} \mathbb{P}(Y = y)
\exp\Bigl(\frac{1-\alpha}{\alpha} H_\alpha(X \mid Y = y)\Bigr),$$
where $H_\alpha(X \mid Y = y) = \frac{1}{1-\alpha}\log \sum_{x \in \iota}
\mathbb{P}(X = x \mid Y = y)^\alpha$ whenever $\mathbb{P}(Y = y) \ne 0$ (and $0$ otherwise). -/
theorem arimotoCondEntropy_eq_paper_eq18
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    arimotoCondEntropy α p κ =
      (α / (1 - α)) * Real.log
        (∑ y : Y, (p.toMeasure ⊗ₘ κ).snd.real {y} *
          Real.exp (((1 - α) / α) *
            (if (p.toMeasure ⊗ₘ κ).snd.real {y} = 0 then 0
            else (1 - α)⁻¹ * Real.log
              (∑ x : ι, ((p.toMeasure ⊗ₘ κ).real {(x, y)} /
                (p.toMeasure ⊗ₘ κ).snd.real {y}) ^ α)))) := by
  rw [arimotoCondEntropy_eq_marginal_posterior hα hα1 p κ]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set ρ := p.toMeasure ⊗ₘ κ
  rcases (measureReal_nonneg (μ := ρ.snd) (s := {y})).eq_or_lt with hy0 | hy
  · simp [← hy0]
  · have hsum_eq : ∑ x : ι, ρ.real {(x, y)} = ρ.snd.real {y} :=
      (compProd_snd_real_singleton p κ y).symm
    have hex : ∃ x : ι, 0 < ρ.real {(x, y)} := by
      by_contra hnone
      have hall : ∀ x : ι, ρ.real {(x, y)} = 0 := fun x ↦
        le_antisymm (not_lt.1 fun hx ↦ hnone ⟨x, hx⟩) measureReal_nonneg
      have hsum0 : ∑ x : ι, ρ.real {(x, y)} = 0 := Finset.sum_eq_zero fun x _ ↦ hall x
      linarith
    obtain ⟨x₀, hx₀⟩ := hex
    have hterm_pos : 0 < (ρ.real {(x₀, y)} / ρ.snd.real {y}) ^ α :=
      Real.rpow_pos_of_pos (div_pos hx₀ hy) α
    have hsum_pos : 0 < ∑ x : ι, (ρ.real {(x, y)} / ρ.snd.real {y}) ^ α :=
      hterm_pos.trans_le (Finset.single_le_sum
        (fun x _ ↦ Real.rpow_nonneg
          (div_nonneg (measureReal_nonneg (μ := ρ) (s := {(x, y)})) hy.le) α)
        (Finset.mem_univ x₀))
    have h1 : 1 - α ≠ 0 := sub_ne_zero.2 hα1.symm
    have hexp :
        ((1 - α) / α) *
            ((1 - α)⁻¹ * Real.log (∑ x : ι, (ρ.real {(x, y)} / ρ.snd.real {y}) ^ α)) =
          Real.log (∑ x : ι, (ρ.real {(x, y)} / ρ.snd.real {y}) ^ α) * α⁻¹ := by
      field_simp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy.ne'), hexp,
      ← Real.rpow_def_of_pos hsum_pos]

/-- **Shannon limit of Rényi entropy**: $H_\alpha(\mathbf{p}) \to H(\mathbf{p})$ as
$\alpha \to 1$ ($\alpha \ne 1$). -/
theorem tendsto_renyiEntropyReal_nhdsWithin_one [Fintype ι] (p : PMF ι) :
    Filter.Tendsto (fun α : ℝ ↦ renyiEntropyReal α p) (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (InformationTheory.pmfShannonEntropyReal p)) := by
  classical
  let S : Finset ι := Finset.univ.filter fun x ↦ 0 < (p x).toReal
  let g : ℝ → ℝ := fun α ↦ ∑ x ∈ S, (p x).toReal ^ α
  have hzero : ∀ x : ι, x ∉ S → (p x).toReal = 0 := fun x hx ↦ by
    have hle : (p x).toReal ≤ 0 := not_lt.1 (by simpa [S] using hx)
    exact le_antisymm hle ENNReal.toReal_nonneg
  have hg1 : g 1 = 1 := by
    calc g 1 = ∑ x ∈ S, (p x).toReal := by
          refine Finset.sum_congr rfl fun x _ ↦ Real.rpow_one _
      _ = ∑ x : ι, (p x).toReal :=
          Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hzero x hx
      _ = 1 := p.sum_toReal_eq_one
  have hderiv_g : HasDerivAt g (∑ x ∈ S, (p x).toReal * Real.log (p x).toReal) 1 := by
    have hterm : ∀ x ∈ S, HasDerivAt (fun α : ℝ ↦ (p x).toReal ^ α)
        ((p x).toReal * Real.log (p x).toReal) 1 := fun x hx ↦ by
      have hpos : 0 < (p x).toReal := (Finset.mem_filter.1 hx).2
      simpa using (hasDerivAt_const (1 : ℝ) (p x).toReal).rpow (hasDerivAt_id 1) hpos
    simpa [g] using HasDerivAt.fun_sum hterm
  have hderiv_val :
      (∑ x ∈ S, (p x).toReal * Real.log (p x).toReal) =
        -InformationTheory.pmfShannonEntropyReal p := by
    rw [InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    calc ∑ x ∈ S, (p x).toReal * Real.log (p x).toReal
        = ∑ x ∈ S, -Real.negMulLog (p x).toReal := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Real.negMulLog]; ring
      _ = ∑ x : ι, -Real.negMulLog (p x).toReal :=
          Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
            simp [hzero x hx, Real.negMulLog]
  have hderiv_log :
      HasDerivAt (fun α ↦ Real.log (g α)) (-InformationTheory.pmfShannonEntropyReal p) 1 := by
    simpa [hg1, hderiv_val] using hderiv_g.log (by rw [hg1]; exact one_ne_zero)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv_log).neg
  have hlim : Filter.Tendsto (fun α : ℝ ↦ -slope (fun t ↦ Real.log (g t)) 1 α)
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (InformationTheory.pmfShannonEntropyReal p)) := by
    simpa using hslope
  refine hlim.congr' ?_
  have hpos_mem : Set.Ioi (0 : ℝ) ∈ nhdsWithin 1 {(1 : ℝ)}ᶜ :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hne_mem : ({(1 : ℝ)}ᶜ : Set ℝ) ∈ nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ := self_mem_nhdsWithin
  filter_upwards [hpos_mem, hne_mem] with α hα hne
  have hgeq : g α = ∑ x : ι, (p x).toReal ^ α :=
    Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      rw [hzero x hx, Real.zero_rpow (Set.mem_Ioi.1 hα).ne']
  rw [renyiEntropyReal_of_ne_one (Set.mem_compl_singleton_iff.1 hne), ← hgeq, slope_def_field,
    hg1, Real.log_one, sub_zero]
  have hinv : -(α - 1)⁻¹ = (1 - α)⁻¹ := by
    rw [← inv_neg, neg_sub]
  rw [div_eq_inv_mul, ← neg_mul, hinv]

/-- **Right-hand Shannon limit of Rényi entropy**: $H_\alpha(\mathbf{p}) \to H(\mathbf{p})$ as
$\alpha \to 1^+$. -/
theorem tendsto_renyiEntropyReal_nhdsGT_one [Fintype ι] (p : PMF ι) :
    Filter.Tendsto (fun α : ℝ ↦ renyiEntropyReal α p) (nhdsWithin 1 (Set.Ioi (1 : ℝ)))
      (nhds (InformationTheory.pmfShannonEntropyReal p)) :=
  (tendsto_renyiEntropyReal_nhdsWithin_one p).mono_left
    (nhdsWithin_mono 1 fun _ hx ↦ ne_of_gt hx)

/-- **Right-hand continuity of Rényi entropy at $\alpha = 1$**:
$\alpha \mapsto H_\alpha(\mathbf{p})$ is continuous within $[1, \infty)$ at $\alpha = 1$,
matching the Shannon entropy value `renyiEntropyReal 1 p`. -/
theorem continuousWithinAt_renyiEntropyReal_Ici_one [Fintype ι] (p : PMF ι) :
    ContinuousWithinAt (fun α : ℝ ↦ renyiEntropyReal α p) (Set.Ici 1) 1 := by
  refine continuousWithinAt_Ioi_iff_Ici.1 ?_
  rw [ContinuousWithinAt, renyiEntropyReal_one]
  exact tendsto_renyiEntropyReal_nhdsGT_one p

/-- **Shannon limit of Arimoto–Rényi conditional entropy**: $H_\alpha(X \mid Y) \to H(X \mid Y)$
as $\alpha \to 1$ ($\alpha \ne 1$). -/
theorem tendsto_arimotoCondEntropy_nhdsWithin_one
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    Filter.Tendsto (fun α : ℝ ↦ arimotoCondEntropy α p κ) (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ))) := by
  classical
  set ρ := p.toMeasure ⊗ₘ κ
  let SY : Finset Y := Finset.univ.filter fun y ↦ 0 < ρ.snd.real {y}
  let SX : Y → Finset ι := fun y ↦ Finset.univ.filter fun x ↦ 0 < ρ.real {(x, y)}
  have hzero_y : ∀ y : Y, y ∉ SY → ρ.snd.real {y} = 0 := fun y hy ↦ by
    have hle : ρ.snd.real {y} ≤ 0 := not_lt.1 (by simpa [SY] using hy)
    exact le_antisymm hle measureReal_nonneg
  have hzero_xy : ∀ y : Y, ∀ x : ι, x ∉ SX y → ρ.real {(x, y)} = 0 := fun y x hx ↦ by
    have hle : ρ.real {(x, y)} ≤ 0 := not_lt.1 (by simpa [SX] using hx)
    exact le_antisymm hle measureReal_nonneg
  let u : Y → ℝ → ℝ := fun y α ↦ ∑ x ∈ SX y, (ρ.real {(x, y)}) ^ α
  let w : Y → ℝ → ℝ := fun y α ↦ (u y α) ^ α⁻¹
  let W : ℝ → ℝ := fun α ↦ ∑ y ∈ SY, w y α
  have hu1 : ∀ y : Y, u y 1 = ρ.snd.real {y} := fun y ↦ by
    calc u y 1 = ∑ x ∈ SX y, ρ.real {(x, y)} :=
          Finset.sum_congr rfl fun x _ ↦ Real.rpow_one _
      _ = ∑ x : ι, ρ.real {(x, y)} :=
          Finset.sum_subset (Finset.subset_univ (SX y)) fun x _ hx ↦ hzero_xy y x hx
      _ = ρ.snd.real {y} := (compProd_snd_real_singleton p κ y).symm
  have hW1 : W 1 = 1 := by
    calc W 1 = ∑ y ∈ SY, ρ.snd.real {y} := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [w, hu1 y]
      _ = ∑ y : Y, ρ.snd.real {y} :=
          Finset.sum_subset (Finset.subset_univ SY) fun y _ hy ↦ hzero_y y hy
      _ = 1 := sum_compProd_snd_real_eq_one p κ
  have hderiv_w : ∀ y ∈ SY, HasDerivAt (w y)
      (-(∑ x : ι, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))) 1 := by
    intro y hy
    have hy_pos : 0 < ρ.snd.real {y} := (Finset.mem_filter.1 hy).2
    have hderiv_u : HasDerivAt (u y)
        (∑ x ∈ SX y, ρ.real {(x, y)} * Real.log (ρ.real {(x, y)})) 1 := by
      have hterm : ∀ x ∈ SX y, HasDerivAt (fun α : ℝ ↦ (ρ.real {(x, y)}) ^ α)
          (ρ.real {(x, y)} * Real.log (ρ.real {(x, y)})) 1 := fun x hx ↦ by
        have hx_pos : 0 < ρ.real {(x, y)} := (Finset.mem_filter.1 hx).2
        simpa using (hasDerivAt_const (1 : ℝ) (ρ.real {(x, y)})).rpow (hasDerivAt_id 1) hx_pos
      simpa [u] using HasDerivAt.fun_sum hterm
    have hraw := hderiv_u.rpow (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0))
      (by rw [hu1 y]; exact hy_pos)
    have hval :
        (∑ x ∈ SX y, ρ.real {(x, y)} * Real.log (ρ.real {(x, y)})) * (1 : ℝ)⁻¹ *
            u y 1 ^ ((1 : ℝ)⁻¹ - 1) +
          -((1 : ℝ) ^ 2)⁻¹ * u y 1 ^ (1 : ℝ)⁻¹ * Real.log (u y 1) =
          -(∑ x : ι, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) := by
      have hsum_sx : ∑ x ∈ SX y, ρ.real {(x, y)} = ρ.snd.real {y} := by
        simpa [u] using hu1 y
      have hsimp :
          (∑ x ∈ SX y, ρ.real {(x, y)} * Real.log (ρ.real {(x, y)})) * (1 : ℝ)⁻¹ *
              u y 1 ^ ((1 : ℝ)⁻¹ - 1) +
            -((1 : ℝ) ^ 2)⁻¹ * u y 1 ^ (1 : ℝ)⁻¹ * Real.log (u y 1) =
            (∑ x ∈ SX y, ρ.real {(x, y)} * Real.log (ρ.real {(x, y)})) -
              (∑ x ∈ SX y, ρ.real {(x, y)}) * Real.log (ρ.snd.real {y}) := by
        rw [hu1 y, hsum_sx]
        simp [sub_eq_add_neg]
      rw [hsimp, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      calc ∑ x ∈ SX y,
            (ρ.real {(x, y)} * Real.log (ρ.real {(x, y)}) -
              ρ.real {(x, y)} * Real.log (ρ.snd.real {y}))
          = ∑ x ∈ SX y, -(ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hx_pos : 0 < ρ.real {(x, y)} := (Finset.mem_filter.1 hx).2
            rw [Real.log_div hy_pos.ne' hx_pos.ne']
            ring
        _ = ∑ x : ι, -(ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) :=
            Finset.sum_subset (Finset.subset_univ (SX y)) fun x _ hx ↦ by
              simp [hzero_xy y x hx]
    exact hval ▸ hraw
  have hderiv_W : HasDerivAt W (-InformationTheory.condEntropyReal ρ) 1 := by
    have hsum : HasDerivAt W
        (∑ y ∈ SY, -(∑ x : ι, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))) 1 :=
      by simpa [W] using HasDerivAt.fun_sum hderiv_w
    have hval :
        (∑ y ∈ SY, -(∑ x : ι, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))) =
          -InformationTheory.condEntropyReal ρ := by
      rw [InformationTheory.condEntropyReal_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_subset (Finset.subset_univ SY) fun y _ hy ↦ ?_
      have hy0 : ρ.snd.real {y} = 0 := hzero_y y hy
      have hxy0 : ∀ x : ι, ρ.real {(x, y)} = 0 := fun x ↦
        le_antisymm ((compProd_real_le_snd_real p κ x y).trans_eq hy0) measureReal_nonneg
      simp [hxy0]
    rwa [hval] at hsum
  have hderiv_log :
      HasDerivAt (fun α ↦ Real.log (W α)) (-InformationTheory.condEntropyReal ρ) 1 := by
    simpa [hW1] using hderiv_W.log (by rw [hW1]; exact one_ne_zero)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv_log
  have hneg_id : Filter.Tendsto (fun α : ℝ ↦ -α) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (-1)) :=
    (continuous_neg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hprod :
      Filter.Tendsto (fun α : ℝ ↦ (-α) * slope (fun t ↦ Real.log (W t)) 1 α)
        (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (InformationTheory.condEntropyReal ρ)) := by
    simpa using hneg_id.mul hslope
  refine hprod.congr' ?_
  have hpos_mem : Set.Ioi (0 : ℝ) ∈ nhdsWithin 1 {(1 : ℝ)}ᶜ :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hne_mem : ({(1 : ℝ)}ᶜ : Set ℝ) ∈ nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ := self_mem_nhdsWithin
  filter_upwards [hpos_mem, hne_mem] with α hα hne
  have hα_pos : 0 < α := Set.mem_Ioi.1 hα
  have hWeq : W α = ∑ y : Y, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹ := by
    calc W α = ∑ y ∈ SY, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp [w, u]
          congr 1
          calc ∑ x ∈ SX y, (ρ.real {(x, y)}) ^ α
              = ∑ x : ι, (ρ.real {(x, y)}) ^ α :=
                Finset.sum_subset (Finset.subset_univ (SX y)) fun x _ hx ↦ by
                  rw [hzero_xy y x hx, Real.zero_rpow hα_pos.ne']
            _ = ∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α :=
                Finset.sum_congr rfl fun x _ ↦ by rw [compProd_real_singleton p κ x y]
      _ = ∑ y : Y, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹ := by
          refine Finset.sum_subset (Finset.subset_univ SY) fun y _ hy ↦ ?_
          have hy0 : ρ.snd.real {y} = 0 := hzero_y y hy
          have hxy0 : ∀ x : ι, (p x).toReal * (κ x {y}).toReal = 0 := fun x ↦ by
            rw [← compProd_real_singleton p κ x y]
            exact le_antisymm ((compProd_real_le_snd_real p κ x y).trans_eq hy0) measureReal_nonneg
          simp [hxy0, Real.zero_rpow hα_pos.ne', Real.zero_rpow (inv_ne_zero hα_pos.ne')]
  rw [arimotoCondEntropy_of_ne_one (Set.mem_compl_singleton_iff.1 hne), ← hWeq, slope_def_field,
    hW1, Real.log_one, sub_zero]
  have hcoef : (-α) * (α - 1)⁻¹ = α / (1 - α) := by
    rw [div_eq_mul_inv, neg_mul, ← mul_neg, ← inv_neg, neg_sub]
  rw [div_eq_inv_mul, ← mul_assoc, hcoef]

/-- **Right-hand Shannon limit of Arimoto–Rényi conditional entropy**:
$H_\alpha(X \mid Y) \to H(X \mid Y)$ as $\alpha \to 1^+$. -/
theorem tendsto_arimotoCondEntropy_nhdsGT_one
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    Filter.Tendsto (fun α : ℝ ↦ arimotoCondEntropy α p κ) (nhdsWithin 1 (Set.Ioi (1 : ℝ)))
      (nhds (InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ))) :=
  (tendsto_arimotoCondEntropy_nhdsWithin_one p κ).mono_left
    (nhdsWithin_mono 1 fun _ hx ↦ ne_of_gt hx)

/-- **Right-hand continuity of Arimoto–Rényi conditional entropy at $\alpha = 1$**:
$\alpha \mapsto H_\alpha(X \mid Y)$ is continuous within $[1, \infty)$ at $\alpha = 1$,
matching the Shannon conditional entropy value `arimotoCondEntropy 1 p κ`. -/
theorem continuousWithinAt_arimotoCondEntropy_Ici_one
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    ContinuousWithinAt (fun α : ℝ ↦ arimotoCondEntropy α p κ) (Set.Ici 1) 1 := by
  refine continuousWithinAt_Ioi_iff_Ici.1 ?_
  rw [ContinuousWithinAt, arimotoCondEntropy_one]
  exact tendsto_arimotoCondEntropy_nhdsGT_one p κ

/-- **Shannon limit of Arimoto mutual information**: $I_\alpha(X; Y) \to I(X; Y)$ as
$\alpha \to 1$ ($\alpha \ne 1$). -/
theorem tendsto_arimotoMutualInfo_nhdsWithin_one
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    Filter.Tendsto (fun α : ℝ ↦ arimotoMutualInfo α p κ) (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (mutualInfoReal p κ)) := by
  simp_rw [arimotoMutualInfo_def]
  rw [mutualInfoReal_eq_shannonEntropy_sub_condEntropy p κ]
  exact (tendsto_renyiEntropyReal_nhdsWithin_one p).sub
    (tendsto_arimotoCondEntropy_nhdsWithin_one p κ)

/-- **Right-hand Shannon limit of Arimoto mutual information**: $I_\alpha(X; Y) \to I(X; Y)$ as
$\alpha \to 1^+$. -/
theorem tendsto_arimotoMutualInfo_nhdsGT_one
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    Filter.Tendsto (fun α : ℝ ↦ arimotoMutualInfo α p κ) (nhdsWithin 1 (Set.Ioi (1 : ℝ)))
      (nhds (mutualInfoReal p κ)) :=
  (tendsto_arimotoMutualInfo_nhdsWithin_one p κ).mono_left
    (nhdsWithin_mono 1 fun _ hx ↦ ne_of_gt hx)

/-- **Right-hand continuity of Arimoto mutual information at $\alpha = 1$**:
$\alpha \mapsto I_\alpha(X; Y)$ is continuous within $[1, \infty)$ at $\alpha = 1$,
matching the Shannon mutual information value `arimotoMutualInfo 1 p κ`. -/
theorem continuousWithinAt_arimotoMutualInfo_Ici_one
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    ContinuousWithinAt (fun α : ℝ ↦ arimotoMutualInfo α p κ) (Set.Ici 1) 1 := by
  refine continuousWithinAt_Ioi_iff_Ici.1 ?_
  rw [ContinuousWithinAt, arimotoMutualInfo_one]
  exact tendsto_arimotoMutualInfo_nhdsGT_one p κ

end

end Papers.arxiv_2210_13662
