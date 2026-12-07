module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2506_06409.DualConvergence
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Gumbel.Moments
public import TauCeti.Probability.Distributions.Gumbel.PDF

import TauCeti.Probability.Distributions.Logistic.Gumbel

/-!
# Gumbel-Max Watermarking as Optimal Transport (Theorem 3)

This module formalizes Theorem 3 (`thm:gumbel_as_ot`) of Tsur, Long, Mayrink Verdun, Hsu, Chen,
Permuter, Vithana, and Calmon, *"HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for
Low-Entropy Next-Token Predictions"*, `arXiv:2506.06409v1`.

When the score random variables $f(x, s)$ are sampled i.i.d. from $\mathrm{Gumbel}(0, 1)$, the
population dual objective reduces to a log-sum-exp variational problem whose unique normalized
minimizer is $\alpha^*_i = \log P_X(i_0) - \log P_X(i)$. Combining almost-sure dual convergence
(`DualConvergence`) with complementary slackness (`OptimalTransportDuality`) and the Gumbel-Max
trick establishes that, on a single full-measure event as $k \to \infty$:
1. every sequence of normalized empirical dual minimizers converges to $\alpha^*$,
2. the empirical argmax frequencies converge to $P_X(i)$, and
3. every sequence of primal-optimal OT couplings converges in total variation / $L^1$ to the
   deterministic Gumbel-Max argmax coupling.

## Main declarations

- `hasLaw_finset_sup'_sub_gumbel`, `hasLaw_max_sub_gumbel`, `integral_max_sub_gumbel`,
  `popDualObj_gumbel_eq`: exact Gumbel law and expectation of $\max_j (G_j - \alpha_j)$ and
  log-sum-exp formula for `popDualObj` under i.i.d. $\mathrm{Gumbel}(0, 1)$ scores.
- `gumbelOptPot`, `gumbel_unique_minimizer`: exact characterization and uniqueness of the
  normalized dual minimizer $\alpha^*_i = \log P_X(i_0) - \log P_X(i)$ via finite Gibbs–Shannon
  log-sum-exp duality (`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`).
- `gumbelMax_no_ties_ae`, `gumbelMax_prob_eq_softmax`, `gumbelMax_prob_optPot`: almost-sure
  uniqueness of the Gumbel-Max argmax and exact softmax probability identity (`gumbel-equiv`).
- `thm_gumbel_as_ot`, `gumbel_as_ot_coupling_tendsto_ae`: **Theorem 3** (`thm:gumbel_as_ot`),
  proving simultaneous almost-sure convergence of optimal dual potentials, empirical argmax
  frequencies, and primal-optimal OT couplings to the Gumbel-Max watermark rule.

## Source correspondence

- `neurips_2025.tex` Section 4 (`sec:beyond_binary`, lines 1249–1257): Theorem 3
  (`thm:gumbel_as_ot`).
- `appendix.tex` Section B.4 (`sec:appendix_proof_gumbel`, lines 404–446 and 617–712): review of
  Gumbel-Max sampling, optimality conditions, perturbation-gap stability (`eq:empirical_avg_conv`),
  and the Gumbel-Max equivalence (`gumbel-equiv`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open Filter MeasureTheory ProbabilityTheory Topology TauCeti
open scoped BigOperators ENNReal Function NNReal ProbabilityTheory

/-! ### Gumbel-Max law, expectation, and population dual objective -/

section GumbelMaxLaw

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma aemeasurable_finset_sup'_sub {G : ι → Ω → ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hG : ∀ j ∈ s, AEMeasurable (G j) P) (α : ι → ℝ) :
    AEMeasurable (fun ω ↦ s.sup' hs (fun j ↦ G j ω - α j)) P := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hfun :
        (fun ω ↦ ({a} : Finset ι).sup' (Finset.singleton_nonempty a) (fun j ↦ G j ω - α j)) =
          fun ω ↦ G a ω - α a := by
      funext ω
      exact Finset.sup'_singleton (f := fun j ↦ G j ω - α j)
    rw [hfun]
    exact (hG a (Finset.mem_singleton_self a)).sub_const (α a)
  | cons a t hat ht ih =>
    have hfun :
        (fun ω ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) (fun j ↦ G j ω - α j)) =
          fun ω ↦ (G a ω - α a) ⊔ t.sup' ht (fun j ↦ G j ω - α j) := by
      funext ω
      exact Finset.sup'_cons ht (fun j ↦ G j ω - α j)
    rw [hfun]
    exact ((hG a (Finset.mem_cons_self a t)).sub_const (α a)).sup
      (ih fun j hj ↦ hG j (Finset.mem_cons.mpr (.inr hj)))

/-- Exact Gumbel law of the shifted maximum $\max_{j \in s} (G_j - \alpha_j)$ for independent
$\mathrm{Gumbel}(0, 1)$ variables `G` over any nonempty finite set `s`: it follows
$\mathrm{Gumbel}(\mathrm{logSumExp}_s(-\alpha), 1)$. -/
theorem hasLaw_finset_sup'_sub_gumbel [IsProbabilityMeasure P] {G : ι → Ω → ℝ}
    (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P)
    {s : Finset ι} (hs : s.Nonempty) (α : ι → ℝ) :
    HasLaw (fun ω ↦ s.sup' hs (fun j ↦ G j ω - α j))
      (TauCeti.Probability.gumbelMeasure (s.logSumExp (-α)) 1) P := by
  have hM : AEMeasurable (fun ω ↦ s.sup' hs (fun j ↦ G j ω - α j)) P :=
    aemeasurable_finset_sup'_sub hs (fun j _ ↦ (hLaw j).aemeasurable) α
  refine ⟨hM, ?_⟩
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos (s.logSumExp (-α))
  let _ : IsProbabilityMeasure (P.map fun ω ↦ s.sup' hs (fun j ↦ G j ω - α j)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hM MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hM measurableSet_Iic,
    TauCeti.Probability.gumbelMeasure_Iic one_pos]
  have hpre :
      (fun ω ↦ s.sup' hs (fun j ↦ G j ω - α j)) ⁻¹' Set.Iic t =
        ⋂ j ∈ s, G j ⁻¹' Set.Iic (t + α j) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Finset.sup'_le_iff, Set.mem_iInter]
    refine forall₂_congr fun j _ ↦ ?_
    constructor <;> intro h <;> linarith
  rw [hpre, hIndep.measure_inter_preimage_eq_mul s (sets := fun j ↦ Set.Iic (t + α j))
    (fun _ _ ↦ measurableSet_Iic)]
  have hfactor : ∀ j ∈ s,
      P (G j ⁻¹' Set.Iic (t + α j)) =
        ENNReal.ofReal (Real.exp (-Real.exp (-(t + α j)))) := fun j _ ↦ by
    rw [← Measure.map_apply_of_aemeasurable (hLaw j).aemeasurable measurableSet_Iic,
      (hLaw j).map_eq, TauCeti.Probability.gumbelMeasure_Iic one_pos]
    simp
  rw [Finset.prod_congr rfl hfactor,
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.exp_nonneg _), ← Real.exp_sum]
  congr 2
  have hexp :
      ∑ j ∈ s, -Real.exp (-(t + α j)) = -Real.exp (-((t - s.logSumExp (-α)) / 1)) := by
    have hterm : ∀ j ∈ s, -Real.exp (-(t + α j)) = -(Real.exp (-t) * Real.exp (-α j)) :=
      fun j _ ↦ by
        rw [← Real.exp_add]
        congr 2
        ring
    have hsum_eq : ∑ j ∈ s, Real.exp (-α j) = Real.exp (s.logSumExp (-α)) := by
      simpa only [Pi.neg_apply] using (Finset.exp_logSumExp hs (-α)).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum,
      hsum_eq, ← Real.exp_add]
    congr 2
    ring
  exact hexp

/-- Exact Gumbel law of the global shifted maximum $\max_j (G_j - \alpha_j)$ over `Finset.univ`. -/
theorem hasLaw_max_sub_gumbel [Fintype ι] [Nonempty ι] [IsProbabilityMeasure P] {G : ι → Ω → ℝ}
    (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P) (α : ι → ℝ) :
    HasLaw (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ G j ω - α j))
      (TauCeti.Probability.gumbelMeasure (Finset.univ.logSumExp (-α)) 1) P :=
  hasLaw_finset_sup'_sub_gumbel hIndep hLaw Finset.univ_nonempty α

/-- Expectation of the shifted Gumbel maximum:
$\mathbb{E}[\max_j (G_j - \alpha_j)] = \log \sum_j e^{-\alpha_j} + \gamma$, where $\gamma$ is the
Euler–Mascheroni constant. -/
theorem integral_max_sub_gumbel [Fintype ι] [Nonempty ι] [IsProbabilityMeasure P] {G : ι → Ω → ℝ}
    (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P) (α : ι → ℝ) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ G j ω - α j) ∂P =
      Finset.univ.logSumExp (-α) + Real.eulerMascheroniConstant := by
  have hM := hasLaw_max_sub_gumbel hIndep hLaw α
  have hint :
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ G j ω - α j) ∂P =
        ∫ x : ℝ, x ∂(P.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ G j ω - α j)) :=
    (integral_map hM.aemeasurable aestronglyMeasurable_id).symm
  rw [hint, hM.map_eq, TauCeti.Probability.integral_id_gumbelMeasure one_pos, one_mul]

/-- Closed-form log-sum-exp evaluation of `popDualObj` for i.i.d. $\mathrm{Gumbel}(0, 1)$ scores:
$f(\alpha) = \sum_i P_X(i)\alpha_i + \log \sum_i e^{-\alpha_i} + \gamma$. -/
theorem popDualObj_gumbel_eq [Fintype ι] [Nonempty ι] [IsProbabilityMeasure P] (p : PMF ι)
    {G : ι → Ω → ℝ} (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P) (α : ι → ℝ) :
    popDualObj p G P α =
      ∑ i : ι, (p i).toReal * α i + Finset.univ.logSumExp (-α) + Real.eulerMascheroniConstant := by
  rw [popDualObj_def, integral_max_sub_gumbel hIndep hLaw α]
  ring

end GumbelMaxLaw

/-! ### Unique normalized dual minimizer via log-sum-exp duality -/

section UniqueMinimizer

/-- The normalized optimal Gumbel dual potential
$\alpha^*_i = \log P_X(i_0) - \log P_X(i) \in \mathrm{NormPot}(\iota, i_0)$
(`appendix.tex:438, 707`). -/
noncomputable def gumbelOptPot {ι : Type*} (p : PMF ι) (i₀ : ι) : NormPot ι i₀ :=
  ⟨fun i ↦ Real.log (p i₀).toReal - Real.log (p i).toReal, sub_self _⟩

lemma gumbelOptPot_apply {ι : Type*} (p : PMF ι) (i₀ i : ι) :
    (gumbelOptPot p i₀).1 i = Real.log (p i₀).toReal - Real.log (p i).toReal := rfl

variable {ι Ω : Type*} [Fintype ι]

/-- Softmax of the negative optimal potential `-gumbelOptPot p i₀` recovers the token distribution
`p`. -/
theorem softmax_neg_gumbelOptPot (p : PMF ι) (hp : ∀ i : ι, 0 < (p i).toReal) (i₀ i : ι) :
    Finset.univ.softmax (-(gumbelOptPot p i₀).1) i = (p i).toReal := by
  have hexp : ∀ j : ι, Real.exp ((-(gumbelOptPot p i₀).1) j) = (p j).toReal / (p i₀).toReal :=
    fun j ↦ by
      simp only [Pi.neg_apply, gumbelOptPot_apply, neg_sub]
      rw [Real.exp_sub, Real.exp_log (hp j), Real.exp_log (hp i₀)]
  rw [Finset.softmax_apply, hexp i, Finset.sum_congr rfl fun j _ ↦ hexp j, ← Finset.sum_div,
    p.sum_toReal_eq_one, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (hp i₀).ne']

variable [Nonempty ι]

/-- Lower bound and exact minimality characterization for the Gumbel population dual objective via
Gibbs–Shannon variational duality (`Finset.sum_mul_sub_sum_mul_log_le_logSumExp`). -/
theorem popDualObj_gumbel_ge [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : PMF ι) {G : ι → Ω → ℝ} (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P) (α : ι → ℝ) :
    -∑ i : ι, (p i).toReal * Real.log (p i).toReal + Real.eulerMascheroniConstant ≤
      popDualObj p G P α := by
  have hw : Finset.univ.IsSimplexWeightOn (fun i : ι ↦ (p i).toReal) :=
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩
  have hle := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hw (-α)
  have hneg : ∑ i : ι, (p i).toReal * (-α) i = -∑ i : ι, (p i).toReal * α i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.neg_apply]
  rw [hneg] at hle
  rw [popDualObj_gumbel_eq p hIndep hLaw α]
  linarith

/-- Equality characterization for `popDualObj` under i.i.d. $\mathrm{Gumbel}(0, 1)$ scores:
minimality holds iff `p` coincides with `Finset.univ.softmax (-α)`. -/
theorem popDualObj_gumbel_eq_min_iff [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : PMF ι) {G : ι → Ω → ℝ} (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P) (α : ι → ℝ) :
    popDualObj p G P α =
        -∑ i : ι, (p i).toReal * Real.log (p i).toReal + Real.eulerMascheroniConstant ↔
      ∀ i : ι, (p i).toReal = Finset.univ.softmax (-α) i := by
  have hw : Finset.univ.IsSimplexWeightOn (fun i : ι ↦ (p i).toReal) :=
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩
  have hiff := Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hw (-α)
  have hneg : ∑ i : ι, (p i).toReal * (-α) i = -∑ i : ι, (p i).toReal * α i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.neg_apply]
  rw [hneg] at hiff
  rw [popDualObj_gumbel_eq p hIndep hLaw α]
  have heq_iff :
      ∑ i : ι, (p i).toReal * α i + Finset.univ.logSumExp (-α) + Real.eulerMascheroniConstant =
          -∑ i : ι, (p i).toReal * Real.log (p i).toReal + Real.eulerMascheroniConstant ↔
        -∑ i : ι, (p i).toReal * α i - ∑ i : ι, (p i).toReal * Real.log (p i).toReal =
          Finset.univ.logSumExp (-α) := by
    constructor <;> intro h <;> linarith
  rw [heq_iff, hiff]
  simp

/-- **Unique normalized dual minimizer for Gumbel scores**: on `NormPot ι i₀`, `gumbelOptPot p i₀`
is the unique minimizer of `popDualObj p G P`. -/
theorem gumbel_unique_minimizer [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : PMF ι) (hp : ∀ i : ι, 0 < (p i).toReal) (i₀ : ι) {G : ι → Ω → ℝ}
    (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P) :
    IsMinOn (fun α : NormPot ι i₀ ↦ popDualObj p G P α.1) Set.univ (gumbelOptPot p i₀) ∧
      ∀ α : NormPot ι i₀,
        IsMinOn (fun β : NormPot ι i₀ ↦ popDualObj p G P β.1) Set.univ α →
        α = gumbelOptPot p i₀ := by
  have hopt_val :
      popDualObj p G P (gumbelOptPot p i₀).1 =
        -∑ i : ι, (p i).toReal * Real.log (p i).toReal + Real.eulerMascheroniConstant :=
    (popDualObj_gumbel_eq_min_iff p hIndep hLaw _).mpr fun i ↦
      (softmax_neg_gumbelOptPot p hp i₀ i).symm
  have hmin : IsMinOn (fun α : NormPot ι i₀ ↦ popDualObj p G P α.1) Set.univ (gumbelOptPot p i₀) :=
    isMinOn_iff.mpr fun β _ ↦ by
      rw [hopt_val]
      exact popDualObj_gumbel_ge p hIndep hLaw β.1
  refine ⟨hmin, fun α hα ↦ ?_⟩
  have hα_val :
      popDualObj p G P α.1 =
        -∑ i : ι, (p i).toReal * Real.log (p i).toReal + Real.eulerMascheroniConstant :=
    le_antisymm ((isMinOn_iff.mp hα (gumbelOptPot p i₀) (Set.mem_univ _)).trans_eq hopt_val)
      (popDualObj_gumbel_ge p hIndep hLaw α.1)
  have hsoft : ∀ i : ι, (p i).toReal = Finset.univ.softmax (-α.1) i :=
    (popDualObj_gumbel_eq_min_iff p hIndep hLaw α.1).mp hα_val
  have hlog : ∀ i : ι, Real.log (p i).toReal = -α.1 i - Finset.univ.logSumExp (-α.1) := fun i ↦ by
    rw [hsoft i, Finset.log_softmax Finset.univ_nonempty (-α.1) i, Pi.neg_apply]
  have hlog0 : Real.log (p i₀).toReal = -Finset.univ.logSumExp (-α.1) := by
    simpa [α.2] using hlog i₀
  ext i
  rw [gumbelOptPot_apply]
  linarith [hlog i, hlog0]

end UniqueMinimizer

/-! ### The Gumbel-Max trick and almost-sure absence of ties -/

section GumbelMaxTrick

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **No ties almost surely**: for distinct indices `i ≠ j`, independent $\mathrm{Gumbel}(0, 1)$
variables satisfy $G_i - \alpha_i = G_j - \alpha_j$ with probability zero. -/
theorem gumbelMax_no_ties_ae {G : ι → Ω → ℝ}
    (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P)
    (α : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    P {ω | G i ω - α i = G j ω - α j} = 0 := by
  have hdiff :
      HasLaw (fun ω ↦ G i ω - G j ω) (TauCeti.Probability.logisticMeasure (0 - 0) 1) P :=
    (hIndep.indepFun hij).hasLaw_sub_gumbelMeasure one_pos (hLaw i) (hLaw j)
  have hset :
      {ω | G i ω - α i = G j ω - α j} = (fun ω ↦ G i ω - G j ω) ⁻¹' {α i - α j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [hset, ← Measure.map_apply_of_aemeasurable hdiff.aemeasurable (measurableSet_singleton _),
    hdiff.map_eq, TauCeti.Probability.logisticMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton _)

/-- **The Gumbel-Max Trick** (`appendix.tex:416, 436, 709`): for independent $\mathrm{Gumbel}(0, 1)$
variables `G`, the probability that `i` is the strict maximizer of $j \mapsto G_j - \alpha_j$
equals the softmax probability $\exp(-\alpha_i) / \sum_j \exp(-\alpha_j)$. -/
theorem gumbelMax_prob_eq_softmax [Fintype ι] [Nonempty ι] [IsProbabilityMeasure P] {G : ι → Ω → ℝ}
    (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P)
    (α : ι → ℝ) (i : ι) :
    P.real {ω | ∀ j ≠ i, G j ω - α j < G i ω - α i} = Finset.univ.softmax (-α) i := by
  classical
  let s : Finset ι := Finset.univ.erase i
  by_cases hs : s.Nonempty
  · let M' : Ω → ℝ := fun ω ↦ s.sup' hs (fun j ↦ G j ω - α j)
    let X : Ω → ℝ := fun ω ↦ G i ω - α i
    have hM'_law : HasLaw M' (TauCeti.Probability.gumbelMeasure (s.logSumExp (-α)) 1) P :=
      hasLaw_finset_sup'_sub_gumbel hIndep hLaw hs α
    have hX_law : HasLaw X (TauCeti.Probability.gumbelMeasure (-α i) 1) P := by
      have haff := TauCeti.Probability.hasLaw_affine_gumbelMeasure one_pos (-α i) (hLaw i)
      have hfun : (fun ω ↦ -α i + 1 * G i ω) = X := by
        funext ω
        simp only [X]
        ring
      rw [hfun] at haff
      simpa using haff
    have hIndep_MX : IndepFun M' X P := by
      have hdisj : Disjoint s {i} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase i _)
      have hblock := hIndep.indepFun_finset₀ s {i} hdisj (fun j ↦ (hLaw j).aemeasurable)
      have hne_sub : (Finset.univ : Finset s).Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hs
        exact ⟨⟨j₀, hj₀⟩, Finset.mem_univ _⟩
      let f₁ : (s → ℝ) → ℝ := fun v ↦
        (Finset.univ : Finset s).sup' hne_sub (fun j ↦ v j - α j.1)
      let f₂ : (({i} : Finset ι) → ℝ) → ℝ := fun v ↦
        v ⟨i, Finset.mem_singleton_self i⟩ - α i
      have hf₁ : Measurable f₁ :=
        (continuous_finset_sup'_sub hne_sub (fun j : s ↦ α j.1)).measurable
      have hf₂ : Measurable f₂ := ((continuous_apply _).sub continuous_const).measurable
      have hcomp := hblock.comp hf₁ hf₂
      have hf₁_eq : f₁ ∘ (fun ω (j : s) ↦ G j ω) = M' := by
        funext ω
        apply le_antisymm
        · rw [Function.comp_apply, Finset.sup'_le_iff]
          intro j _
          exact Finset.le_sup' (f := fun k ↦ G k ω - α k) j.2
        · rw [Finset.sup'_le_iff]
          intro j hj
          exact Finset.le_sup' (f := fun k : s ↦ G k.1 ω - α k.1) (Finset.mem_univ ⟨j, hj⟩)
      have hf₂_eq : f₂ ∘ (fun ω (j : ({i} : Finset ι)) ↦ G j ω) = X := by
        funext ω
        rfl
      simpa only [hf₁_eq, hf₂_eq] using hcomp
    have hdiff_law :
        HasLaw (fun ω ↦ M' ω - X ω)
          (TauCeti.Probability.logisticMeasure (s.logSumExp (-α) - (-α i)) 1) P :=
      hIndep_MX.hasLaw_sub_gumbelMeasure one_pos hM'_law hX_law
    have hevent :
        {ω | ∀ j ≠ i, G j ω - α j < G i ω - α i} = (fun ω ↦ M' ω - X ω) ⁻¹' Set.Iio 0 := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, sub_lt_zero, M', X,
        Finset.sup'_lt_iff, s, Finset.mem_erase, Finset.mem_univ, and_true]
    have hzero :
        TauCeti.Probability.logisticMeasure (s.logSumExp (-α) - (-α i)) 1 {0} = 0 := by
      rw [TauCeti.Probability.logisticMeasure_eq_withDensity]
      exact withDensity_absolutelyContinuous volume _ (measure_singleton _)
    have hIic : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
      ext x
      simp [le_iff_lt_or_eq]
    have hmeas_eq :
        P {ω | ∀ j ≠ i, G j ω - α j < G i ω - α i} =
          ENNReal.ofReal (Real.sigmoid (-(s.logSumExp (-α) + α i))) := by
      rw [hevent, ← Measure.map_apply_of_aemeasurable hdiff_law.aemeasurable measurableSet_Iio,
        hdiff_law.map_eq]
      have hIio :
          TauCeti.Probability.logisticMeasure (s.logSumExp (-α) - (-α i)) 1 (Set.Iio 0) =
            TauCeti.Probability.logisticMeasure (s.logSumExp (-α) - (-α i)) 1 (Set.Iic 0) := by
        apply le_antisymm
        · exact measure_mono Set.Iio_subset_Iic_self
        · rw [hIic]
          exact (measure_union_le _ _).trans (by rw [hzero, add_zero])
      rw [hIio, TauCeti.Probability.logisticMeasure_Iic one_pos]
      congr 2
      ring
    rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal (Real.sigmoid_nonneg _), Real.sigmoid]
    have hsum_split :
        ∑ j : ι, Real.exp (-α j) = Real.exp (-α i) + ∑ j ∈ s, Real.exp (-α j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Real.exp (-α j)) (Finset.mem_univ i)]
    have hexp_pos : 0 < Real.exp (-α i) := Real.exp_pos _
    have hsum_pos : 0 < ∑ j : ι, Real.exp (-α j) :=
      Finset.sum_exp_pos Finset.univ_nonempty (-α)
    rw [Finset.softmax_apply, neg_neg, Real.exp_add, Finset.exp_logSumExp hs (-α)]
    simp only [Pi.neg_apply]
    rw [hsum_split]
    have hinv : Real.exp (α i) = (Real.exp (-α i))⁻¹ := by
      rw [← Real.exp_neg, neg_neg]
    rw [hinv]
    have hdenom : Real.exp (-α i) + ∑ j ∈ s, Real.exp (-α j) ≠ 0 := by
      rw [← hsum_split]
      exact hsum_pos.ne'
    field_simp [hexp_pos.ne', hdenom]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have huniv : (Finset.univ : Finset ι) = {i} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      by_contra hji
      have hj : j ∈ s := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [hs] at hj
      exact Finset.notMem_empty j hj
    have hev : {ω | ∀ j ≠ i, G j ω - α j < G i ω - α i} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j hji
      have : j ∈ (Finset.univ : Finset ι) := Finset.mem_univ j
      rw [huniv, Finset.mem_singleton] at this
      exact absurd this hji
    rw [hev, probReal_univ, huniv, Finset.softmax_singleton_self]

/-- **Gumbel-Max equivalence at the optimal dual potential** (`gumbel-equiv`, `appendix.tex:709`):
at $\alpha^* = \mathrm{gumbelOptPot}(p, i_0)$, the Gumbel-Max argmax reproduces the exact token
distribution $P_X(i)$. -/
theorem gumbelMax_prob_optPot [Finite ι] [Nonempty ι] [IsProbabilityMeasure P]
    (p : PMF ι) (hp : ∀ i : ι, 0 < (p i).toReal) (i₀ : ι) {G : ι → Ω → ℝ}
    (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P) (i : ι) :
    P.real {ω | ∀ j ≠ i, G j ω - (gumbelOptPot p i₀).1 j < G i ω - (gumbelOptPot p i₀).1 i} =
      (p i).toReal := by
  let _ := Fintype.ofFinite ι
  rw [gumbelMax_prob_eq_softmax hIndep hLaw (gumbelOptPot p i₀).1 i,
    softmax_neg_gumbelOptPot p hp i₀ i]

end GumbelMaxTrick

/-! ### Perturbation stability and Theorem 3 (`thm:gumbel_as_ot`) -/

section Theorem3

variable {ι : Type*}

/-- Set of score vectors `v : ι → ℝ` that have two distinct tokens within `ε` of a tie under
potential `α` (`appendix.tex:686-692`). -/
def nearTieSet (α : ι → ℝ) (ε : ℝ) : Set (ι → ℝ) :=
  {v : ι → ℝ | ∃ i j : ι, i ≠ j ∧ |(v i - α i) - (v j - α j)| ≤ ε}

lemma nearTieSet_def (α : ι → ℝ) (ε : ℝ) :
    nearTieSet α ε = {v : ι → ℝ | ∃ i j : ι, i ≠ j ∧ |(v i - α i) - (v j - α j)| ≤ ε} := rfl

/-- Deterministic argmax stability outside `nearTieSet`: if all pairwise gaps exceed `ε` at `αStar`
and `‖α' - αStar‖ < ε / 2`, then weak argmax at `α'` coincides with strict argmax at `αStar`. -/
lemma argmax_iff_strictArgmax_of_not_mem_nearTieSet [Fintype ι] {v αStar α' : ι → ℝ} {ε : ℝ}
    (hv : v ∉ nearTieSet αStar ε) (hdist : ‖α' - αStar‖ < ε / 2) (i : ι) :
    (∀ j : ι, v j - α' j ≤ v i - α' i) ↔ (∀ j ≠ i, v j - αStar j < v i - αStar i) := by
  have hcoord : ∀ j : ι, |α' j - αStar j| < ε / 2 := fun j ↦ by
    have h1 : |α' j - αStar j| ≤ ‖α' - αStar‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (α' - αStar) j
    exact h1.trans_lt hdist
  have hgap : ∀ a b : ι, a ≠ b → ε < |(v a - αStar a) - (v b - αStar b)| := by
    intro a b hab
    by_contra hle
    push Not at hle
    exact hv ⟨a, b, hab, hle⟩
  constructor
  · intro hmax j hji
    by_contra hle
    push Not at hle
    have habs : ε < (v j - αStar j) - (v i - αStar i) := by
      have h := hgap j i hji
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    have hi := (abs_lt.mp (hcoord i)).1
    have hj := (abs_lt.mp (hcoord j)).2
    have hcontra := hmax j
    linarith
  · intro hstrict j
    by_cases hji : j = i
    · subst hji
      exact le_rfl
    · have hlt := hstrict j hji
      have habs : ε < (v i - αStar i) - (v j - αStar j) := by
        have h := hgap i j (Ne.symm hji)
        rwa [abs_of_pos (sub_pos.mpr hlt)] at h
      have hi := (abs_lt.mp (hcoord i)).2
      have hj := (abs_lt.mp (hcoord j)).1
      linarith

/-- At any non-near-tie column `s`, complementary slackness forces an optimal coupling `A` to
assign its full column mass `(k + 1)⁻¹` exclusively to the unique strict Gumbel-Max winner. -/
private lemma coupling_col_eq_gumbelMax_of_not_mem_nearTieSet [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {k : ℕ} {p : PMF ι}
    {A : TransportMatrix p (PMF.uniformFintype (Fin (k + 1)))}
    {f : ι → Fin (k + 1) → ℝ} {αStar αk : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ‖αk - αStar‖ < ε / 2)
    (hcs : ∀ x s, A x s ≠ 0 → ∀ j, f j s - αk j ≤ f x s - αk x)
    {s : Fin (k + 1)} (hv : (fun i ↦ f i s) ∉ nearTieSet αStar ε) (x : ι) :
    A.toRealFun (x, s) =
      if (∀ j ≠ x, f j s - αStar j < f x s - αStar x) then ((k + 1 : ℝ)⁻¹) else 0 := by
  obtain ⟨iStar, -, hiStar⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : ι ↦ f j s - αStar j)
  have hiStar_strict : ∀ j ≠ iStar, f j s - αStar j < f iStar s - αStar iStar := by
    intro j hji
    have hle : f j s - αStar j ≤ f iStar s - αStar iStar := by
      rw [← hiStar]
      exact Finset.le_sup' (f := fun m : ι ↦ f m s - αStar m) (Finset.mem_univ j)
    have hgt : ε < |(f iStar s - αStar iStar) - (f j s - αStar j)| := by
      by_contra hnot
      push Not at hnot
      exact hv ⟨iStar, j, hji.symm, hnot⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgt
    linarith
  have hzero_ne : ∀ y ≠ iStar, A.toRealFun (y, s) = 0 := by
    intro y hy
    by_contra hne
    have hAy : A y s ≠ 0 := by
      intro h0
      exact hne (by simp [TransportMatrix.toRealFun_apply, h0])
    have hstrict_y : ∀ j ≠ y, f j s - αStar j < f y s - αStar y :=
      (argmax_iff_strictArgmax_of_not_mem_nearTieSet hv hdist y).mp (hcs y s hAy)
    have h1 := hiStar_strict y hy
    have h2 := hstrict_y iStar hy.symm
    linarith
  have hcol_sum : A.toRealFun (iStar, s) = ((k + 1 : ℝ)⁻¹) := by
    have hcol := A.sum_toRealFun_col s
    rw [Finset.sum_eq_single iStar (fun y _ hy ↦ hzero_ne y hy) (by simp),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_add, Nat.cast_one] at hcol
    exact hcol
  by_cases hx : x = iStar
  · subst hx
    rw [ite_eq_left hiStar_strict, hcol_sum]
  · have hnot_strict : ¬ (∀ j ≠ x, f j s - αStar j < f x s - αStar x) := fun h ↦ by
      have h1 := h iStar (Ne.symm hx)
      have h2 := hiStar_strict x hx
      linarith
    rw [ite_eq_right hnot_strict, hzero_ne x hx]

/-- Universal column-wise $L^1$ bound between any coupling column and the strict argmax indicator:
at most $2 / (k + 1)$. -/
private lemma sum_abs_coupling_sub_gumbelMax_col_le [Fintype ι] [DecidableEq ι] {k : ℕ}
    {p : PMF ι} (A : TransportMatrix p (PMF.uniformFintype (Fin (k + 1))))
    (f : ι → Fin (k + 1) → ℝ) (αStar : ι → ℝ) (s : Fin (k + 1)) :
    ∑ x : ι, |A.toRealFun (x, s) -
        if (∀ j ≠ x, f j s - αStar j < f x s - αStar x) then ((k + 1 : ℝ)⁻¹) else 0| ≤
      2 * ((k + 1 : ℝ)⁻¹) := by
  let ind : ι → ℝ := fun x ↦
    if (∀ j ≠ x, f j s - αStar j < f x s - αStar x) then ((k + 1 : ℝ)⁻¹) else 0
  have hind_nn : ∀ x : ι, 0 ≤ ind x := fun x ↦ by
    dsimp only [ind]
    split_ifs <;> positivity
  have hsum_ind : ∑ x : ι, ind x ≤ ((k + 1 : ℝ)⁻¹) := by
    by_cases hex : ∃ x₀ : ι, ∀ j ≠ x₀, f j s - αStar j < f x₀ s - αStar x₀
    · obtain ⟨x₀, hx₀⟩ := hex
      rw [Finset.sum_eq_single x₀]
      · dsimp only [ind]
        rw [ite_eq_left hx₀]
      · intro y _ hy
        have hnot : ¬ (∀ j ≠ y, f j s - αStar j < f y s - αStar y) := fun h ↦ by
          have h1 := h x₀ hy.symm
          have h2 := hx₀ y hy
          linarith
        dsimp only [ind]
        rw [ite_eq_right hnot]
      · simp
    · push Not at hex
      have hz : ∀ x : ι, ind x = 0 := fun x ↦ by
        obtain ⟨j, hne, hle⟩ := hex x
        have hnot : ¬ (∀ j ≠ x, f j s - αStar j < f x s - αStar x) := fun h ↦
          not_lt_of_ge hle (h j hne)
        dsimp only [ind]
        rw [ite_eq_right hnot]
      rw [Finset.sum_eq_zero fun x _ ↦ hz x]
      positivity
  have hcol : ∑ x : ι, A.toRealFun (x, s) = ((k + 1 : ℝ)⁻¹) := by
    rw [A.sum_toRealFun_col s, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
  calc
    ∑ x : ι, |A.toRealFun (x, s) - ind x|
      ≤ ∑ x : ι, (A.toRealFun (x, s) + ind x) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have h1 := abs_sub (A.toRealFun (x, s)) (ind x)
          rw [abs_of_nonneg (A.toRealFun_nonneg _), abs_of_nonneg (hind_nn x)] at h1
          exact h1
    _ = (∑ x : ι, A.toRealFun (x, s)) + ∑ x : ι, ind x := Finset.sum_add_distrib
    _ ≤ ((k + 1 : ℝ)⁻¹) + ((k + 1 : ℝ)⁻¹) := by linarith [hcol, hsum_ind]
    _ = 2 * ((k + 1 : ℝ)⁻¹) := by ring

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurableSet_nearTieSet [Finite ι] (α : ι → ℝ) (ε : ℝ) :
    MeasurableSet (nearTieSet α ε) := by
  classical
  let _ := Fintype.ofFinite ι
  have heq :
      nearTieSet α ε =
        ⋃ i : ι, ⋃ j ∈ (Finset.univ.erase i),
          {v : ι → ℝ | |(v i - α i) - (v j - α j)| ≤ ε} := by
    ext v
    simp [nearTieSet, ne_comm]
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ Finset.measurableSet_biUnion _ fun j _ ↦ ?_
  have hcont : Continuous fun v : ι → ℝ ↦ |(v i - α i) - (v j - α j)| :=
    (((continuous_apply i).sub continuous_const).sub
      ((continuous_apply j).sub continuous_const)).abs
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma measurableSet_strictArgmaxSet [Finite ι] (α : ι → ℝ) (i : ι) :
    MeasurableSet {v : ι → ℝ | ∀ j ≠ i, v j - α j < v i - α i} := by
  classical
  let _ := Fintype.ofFinite ι
  have heq :
      {v : ι → ℝ | ∀ j ≠ i, v j - α j < v i - α i} =
        ⋂ j ∈ (Finset.univ.erase i), {v : ι → ℝ | v j - α j < v i - α i} := by
    ext v
    simp
  rw [heq]
  refine Finset.measurableSet_biInter _ fun j _ ↦ ?_
  exact isOpen_lt ((continuous_apply j).sub continuous_const)
    ((continuous_apply i).sub continuous_const) |>.measurableSet

private lemma iIndepFun_col {P : Measure Ω} {Z : ℕ → ι → Ω → ℝ}
    (hIndep : iIndepFun (fun q : ℕ × ι ↦ Z q.1 q.2) P) (s : ℕ) :
    iIndepFun (Z s) P :=
  hIndep.precomp (g := fun i : ι ↦ (s, i)) fun _ _ h ↦ (Prod.mk.inj h).2

private lemma pairwise_indepFun_cols [Finite ι] {P : Measure Ω} {Z : ℕ → ι → Ω → ℝ}
    (hIndep : iIndepFun (fun q : ℕ × ι ↦ Z q.1 q.2) P)
    (hLaw : ∀ s i, HasLaw (Z s i) (TauCeti.Probability.gumbelMeasure 0 1) P) :
    Pairwise ((· ⟂ᵢ[P] ·) on fun s ω i ↦ Z s i ω) := by
  classical
  let _ := Fintype.ofFinite ι
  intro s₁ s₂ hs
  let S₁ : Finset (ℕ × ι) := Finset.univ.image (fun i : ι ↦ (s₁, i))
  let S₂ : Finset (ℕ × ι) := Finset.univ.image (fun i : ι ↦ (s₂, i))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨i₂, -, hq⟩ := Finset.mem_image.mp hq₂
    exact hs (Prod.mk.inj hq).1.symm
  have hblock := hIndep.indepFun_finset₀ S₁ S₂ hdisj (fun q ↦ (hLaw q.1 q.2).aemeasurable)
  let g₁ : (S₁ → ℝ) → (ι → ℝ) := fun v i ↦
    v ⟨(s₁, i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let g₂ : (S₂ → ℝ) → (ι → ℝ) := fun v i ↦
    v ⟨(s₂, i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hg₁ : Measurable g₁ := Measurable.of_eval fun i ↦ (continuous_apply _).measurable
  have hg₂ : Measurable g₂ := Measurable.of_eval fun i ↦ (continuous_apply _).measurable
  exact hblock.comp hg₁ hg₂

private lemma identDistrib_cols [Finite ι] {P : Measure Ω}
    {Z : ℕ → ι → Ω → ℝ} (hIndep : iIndepFun (fun q : ℕ × ι ↦ Z q.1 q.2) P)
    (hLaw : ∀ s i, HasLaw (Z s i) (TauCeti.Probability.gumbelMeasure 0 1) P) (s : ℕ) :
    IdentDistrib (fun ω i ↦ Z s i ω) (fun ω i ↦ Z 0 i ω) P P := by
  let _ := Fintype.ofFinite ι
  have hmeas_s : AEMeasurable (fun ω i ↦ Z s i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hLaw s i).aemeasurable
  have hmeas_0 : AEMeasurable (fun ω i ↦ Z 0 i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hLaw 0 i).aemeasurable
  refine ⟨hmeas_s, hmeas_0, ?_⟩
  rw [(iIndepFun_col hIndep s).map_fun_eq_pi_map (fun i ↦ (hLaw s i).aemeasurable),
    (iIndepFun_col hIndep 0).map_fun_eq_pi_map (fun i ↦ (hLaw 0 i).aemeasurable)]
  congr 1
  funext i
  rw [(hLaw s i).map_eq, (hLaw 0 i).map_eq]

private lemma integrable_gumbel_coord {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (TauCeti.Probability.gumbelMeasure 0 1) P) :
    Integrable X P := by
  have hid : Integrable (id : ℝ → ℝ) (TauCeti.Probability.gumbelMeasure 0 1) :=
    (memLp_one_iff_integrable).mp (TauCeti.Probability.memLp_id_gumbelMeasure 0 1 1)
  rw [← hX.map_eq] at hid
  exact (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp hid

private lemma tendsto_nearTieSet_prob_zero [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ι → Ω → ℝ} (hIndep : iIndepFun G P)
    (hLaw : ∀ i : ι, HasLaw (G i) (TauCeti.Probability.gumbelMeasure 0 1) P) (α : ι → ℝ) :
    Tendsto (fun m : ℕ ↦
      P.real {ω | (fun i ↦ G i ω) ∈ nearTieSet α (((m + 1 : ℕ) : ℝ)⁻¹)}) atTop (𝓝 0) := by
  classical
  let _ := Fintype.ofFinite ι
  have hGmeas : AEMeasurable (fun ω i ↦ G i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hLaw i).aemeasurable
  let μ : Measure (ι → ℝ) := P.map (fun ω i ↦ G i ω)
  let _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hGmeas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let S : ι → ι → ℕ → Set (ι → ℝ) := fun i j m ↦
    {v : ι → ℝ | |(v i - α i) - (v j - α j)| ≤ ((m + 1 : ℕ) : ℝ)⁻¹}
  have hS_meas : ∀ i j m, MeasurableSet (S i j m) := fun i j m ↦
    isClosed_le
      ((((continuous_apply i).sub continuous_const).sub
        ((continuous_apply j).sub continuous_const)).abs)
      continuous_const |>.measurableSet
  have hpair_lim : ∀ i : ι, ∀ j ∈ Finset.univ.erase i,
      Tendsto (fun m : ℕ ↦ (μ (S i j m)).toReal) atTop (𝓝 0) := by
    intro i j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hanti : Antitone (S i j) := by
      intro m n hmn v hv
      have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      exact hv.trans hinv
    have hlim_enn := MeasureTheory.tendsto_measure_iInter_atTop
      (fun m ↦ (hS_meas i j m).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    have hinter : (⋂ m : ℕ, S i j m) = {v : ι → ℝ | v i - α i = v j - α j} := by
      ext v
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
      constructor
      · intro h
        have hle0 : |(v i - α i) - (v j - α j)| ≤ 0 :=
          ge_of_tendsto'
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
            h
        have h0 : (v i - α i) - (v j - α j) = 0 := abs_nonpos_iff.mp hle0
        linarith
      · intro h m
        rw [h, sub_self, abs_zero]
        positivity
    have hzero_inter : μ (⋂ m : ℕ, S i j m) = 0 := by
      rw [hinter]
      have heq_meas : MeasurableSet {v : ι → ℝ | v i - α i = v j - α j} :=
        isClosed_eq ((continuous_apply i).sub continuous_const)
          ((continuous_apply j).sub continuous_const) |>.measurableSet
      rw [Measure.map_apply_of_aemeasurable hGmeas heq_meas]
      exact gumbelMax_no_ties_ae hIndep hLaw α hji.symm
    rw [hzero_inter] at hlim_enn
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enn
  have hsum_lim :
      Tendsto (fun m : ℕ ↦ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (μ (S i j m)).toReal)
        atTop (𝓝 0) := by
    have h1 : ∀ i : ι, Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.univ.erase i, (μ (S i j m)).toReal)
        atTop (𝓝 0) := fun i ↦ by
      simpa using tendsto_finsetSum (Finset.univ.erase i) (fun j hj ↦ hpair_lim i j hj)
    simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ h1 i)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum_lim
  have hmeas_eq :
      P.real {ω | (fun i ↦ G i ω) ∈ nearTieSet α (((m + 1 : ℕ) : ℝ)⁻¹)} =
        (μ (nearTieSet α (((m + 1 : ℕ) : ℝ)⁻¹))).toReal := by
    rw [measureReal_def]
    change (P ((fun ω i ↦ G i ω) ⁻¹' nearTieSet α (((m + 1 : ℕ) : ℝ)⁻¹))).toReal = _
    rw [← Measure.map_apply_of_aemeasurable hGmeas (measurableSet_nearTieSet α _)]
  rw [hmeas_eq]
  have hsub :
      nearTieSet α (((m + 1 : ℕ) : ℝ)⁻¹) ⊆ ⋃ i : ι, ⋃ j ∈ Finset.univ.erase i, S i j m := by
    intro v ⟨i, j, hij, hle⟩
    exact Set.mem_iUnion.mpr
      ⟨i, Set.mem_biUnion (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hle⟩
  have hle_enn :
      μ (nearTieSet α (((m + 1 : ℕ) : ℝ)⁻¹)) ≤
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, μ (S i j m) := by
    calc
      μ (nearTieSet α (((m + 1 : ℕ) : ℝ)⁻¹))
        ≤ μ (⋃ i ∈ (Finset.univ : Finset ι), ⋃ j ∈ Finset.univ.erase i, S i j m) := by
            refine measure_mono fun v hv ↦ ?_
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hv)
            exact Set.mem_biUnion (Finset.mem_univ i) hi
      _ ≤ ∑ i : ι, μ (⋃ j ∈ Finset.univ.erase i, S i j m) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, μ (S i j m) :=
            Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le _ _
  have hne_top :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, μ (S i j m)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top μ _
  calc
    (μ (nearTieSet α (((m + 1 : ℕ) : ℝ)⁻¹))).toReal
      ≤ (∑ i : ι, ∑ j ∈ Finset.univ.erase i, μ (S i j m)).toReal :=
          ENNReal.toReal_mono hne_top hle_enn
    _ = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (μ (S i j m)).toReal := by
          rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top μ _]
          exact Finset.sum_congr rfl fun i _ ↦
            ENNReal.toReal_sum fun j _ ↦ measure_ne_top μ _

private lemma ae_slln_indicator_set [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → ι → Ω → ℝ} (hIndep : iIndepFun (fun q : ℕ × ι ↦ Z q.1 q.2) P)
    (hLaw : ∀ s i, HasLaw (Z s i) (TauCeti.Probability.gumbelMeasure 0 1) P)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) *
        ∑ s : Fin (k + 1), Set.indicator S (1 : (ι → ℝ) → ℝ) (fun i ↦ Z s.1 i ω))
      atTop (𝓝 (P.real {ω | (fun i ↦ Z 0 i ω) ∈ S})) := by
  let ind : (ι → ℝ) → ℝ := Set.indicator S (1 : (ι → ℝ) → ℝ)
  have hind_meas : Measurable ind := measurable_const.indicator hS
  let Y : ℕ → Ω → ℝ := fun s ω ↦ ind (fun i ↦ Z s i ω)
  have hZ0_meas : AEMeasurable (fun ω i ↦ Z 0 i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hLaw 0 i).aemeasurable
  have hY0_int : Integrable (Y 0) P := by
    refine Integrable.of_bound (hind_meas.comp_aemeasurable hZ0_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    classical
    simp only [Y, ind, Set.indicator, Pi.one_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hY_indep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun s t hst ↦
    (pairwise_indepFun_cols hIndep hLaw hst).comp hind_meas hind_meas
  have hY_ident : ∀ s : ℕ, IdentDistrib (Y s) (Y 0) P P := fun s ↦
    (identDistrib_cols hIndep hLaw s).comp hind_meas
  have hY0_exp : ∫ ω, Y 0 ω ∂P = P.real {ω | (fun i ↦ Z 0 i ω) ∈ S} := by
    change ∫ ω, ind (fun i ↦ Z 0 i ω) ∂P = _
    rw [← integral_map hZ0_meas hind_meas.aestronglyMeasurable,
      integral_indicator_one hS, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hZ0_meas hS]
    rfl
  filter_upwards [ProbabilityTheory.strong_law_ae_real Y hY0_int hY_indep hY_ident] with ω hω
  rw [hY0_exp] at hω
  exact tendsto_fin_avg_of_strong_law hω

variable [Fintype ι] [Nonempty ι]

/-- **Theorem 3** (`thm:gumbel_as_ot`, `neurips_2025.tex:1249-1257`, `appendix.tex:404-712`):
when the score variables $Z_{s, i}$ are sampled i.i.d. from $\mathrm{Gumbel}(0, 1)$, on a single
full-measure event as $k \to \infty$:
1. every sequence of normalized empirical optimal dual potentials converges to
   $\alpha^* = \mathrm{gumbelOptPot}(p, i_0)$,
2. for every token $i$ and any sequence $\alpha_k \to \alpha^*$, the empirical argmax frequency
   converges to $P_X(i)$, and
3. every sequence of primal-optimal OT couplings converges in total variation / $L^1$ to the
   deterministic Gumbel-Max argmax rule. -/
theorem thm_gumbel_as_ot (p : PMF ι) (hp : ∀ i : ι, 0 < (p i).toReal) (i₀ : ι)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → ι → Ω → ℝ}
    (hIndep : iIndepFun (fun q : ℕ × ι ↦ Z q.1 q.2) P)
    (hLaw : ∀ s i, HasLaw (Z s i) (TauCeti.Probability.gumbelMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      (∀ α_k : ℕ → NormPot ι i₀,
        (∀ k : ℕ, IsMinOn (fun β : NormPot ι i₀ ↦ empiricalDualObj p (sampleScore Z k ω) β.1)
          Set.univ (α_k k)) →
        Tendsto α_k atTop (𝓝 (gumbelOptPot p i₀))) ∧
      (∀ i : ι, ∀ α_k : ℕ → NormPot ι i₀, Tendsto α_k atTop (𝓝 (gumbelOptPot p i₀)) →
        Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
          Set.indicator {v : ι → ℝ | ∀ j : ι, v j - (α_k k).1 j ≤ v i - (α_k k).1 i}
            (1 : (ι → ℝ) → ℝ) (fun j ↦ Z s.1 j ω))
          atTop (𝓝 (p i).toReal)) ∧
      (∀ A_k : ∀ k : ℕ, TransportMatrix p (PMF.uniformFintype (Fin (k + 1))),
        (∀ k : ℕ, ∀ B : TransportMatrix p (PMF.uniformFintype (Fin (k + 1))),
          scoreExp (sampleScore Z k ω) B ≤ scoreExp (sampleScore Z k ω) (A_k k)) →
        Tendsto (fun k : ℕ ↦ ∑ s : Fin (k + 1), ∑ x : ι,
          |(A_k k).toRealFun (x, s) -
            Set.indicator
              {v : ι → ℝ | ∀ j ≠ x, v j - (gumbelOptPot p i₀).1 j <
                v x - (gumbelOptPot p i₀).1 x}
              (fun _ ↦ ((k + 1 : ℝ)⁻¹)) (fun j ↦ Z s.1 j ω)|)
          atTop (𝓝 0)) := by
  classical
  let αStar : NormPot ι i₀ := gumbelOptPot p i₀
  have hInt : ∀ i : ι, Integrable (Z 0 i) P := fun i ↦ integrable_gumbel_coord (hLaw 0 i)
  have hColIndep := pairwise_indepFun_cols hIndep hLaw
  have hColIdent := identDistrib_cols hIndep hLaw
  have hUnique := (gumbel_unique_minimizer p hp i₀ (iIndepFun_col hIndep 0) (hLaw 0)).2
  have hEventPot := tendsto_minimizer_of_unique_ae p hp i₀ hInt hColIndep hColIdent hUnique
  have hEventTie : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
        Set.indicator (nearTieSet αStar.1 (((m + 1 : ℕ) : ℝ)⁻¹)) (1 : (ι → ℝ) → ℝ)
          (fun i ↦ Z s.1 i ω))
        atTop (𝓝 (P.real {ω' | (fun i ↦ Z 0 i ω') ∈ nearTieSet αStar.1 (((m + 1 : ℕ) : ℝ)⁻¹)})) :=
    ae_all_iff.mpr fun m ↦ ae_slln_indicator_set hIndep hLaw (measurableSet_nearTieSet αStar.1 _)
  have hEventArgmax : ∀ᵐ ω ∂P, ∀ i : ι,
      Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
        if (∀ j ≠ i, Z s.1 j ω - αStar.1 j < Z s.1 i ω - αStar.1 i) then (1 : ℝ) else 0)
        atTop (𝓝 (p i).toReal) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [ae_slln_indicator_set hIndep hLaw (measurableSet_strictArgmaxSet αStar.1 i)]
      with ω hω
    have hprob := gumbelMax_prob_optPot p hp i₀ (iIndepFun_col hIndep 0) (hLaw 0) i
    rw [hprob] at hω
    refine hω.congr fun k ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hst : ∀ j ≠ i, Z s.1 j ω - αStar.1 j < Z s.1 i ω - αStar.1 i
    · rw [Set.indicator_of_mem hst, Pi.one_apply, ite_eq_left hst]
    · rw [Set.indicator_of_notMem hst, ite_eq_right hst]
  have hTieLim := tendsto_nearTieSet_prob_zero (iIndepFun_col hIndep 0) (hLaw 0) αStar.1
  filter_upwards [hEventPot, hEventTie, hEventArgmax] with ω hPot hTie hArg
  refine ⟨hPot, ?_, ?_⟩
  · -- Part (b): empirical argmax convergence along any sequence `α_k → αStar`.
    intro i α_k hα_k
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hTieLim (η / 3) (by positivity)
    have hm_lt :
        P.real {ω' | (fun j ↦ Z 0 j ω') ∈ nearTieSet αStar.1 (((m + 1 : ℕ) : ℝ)⁻¹)} < η / 3 := by
      have := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
      exact this
    let ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hα_k (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hTie m) (η / 6) (by positivity)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hArg i) (η / 2) (by positivity)
    refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
    have hk₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk₂ : N₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hk₃ : N₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hdist_k : ‖(α_k k).1 - αStar.1‖ < ε / 2 := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using hN₁ k hk₁
    have hdiff_emp :
        |((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
              (if (∀ j : ι, Z s.1 j ω - (α_k k).1 j ≤ Z s.1 i ω - (α_k k).1 i)
                then (1 : ℝ) else 0) -
            ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
              (if (∀ j ≠ i, Z s.1 j ω - αStar.1 j < Z s.1 i ω - αStar.1 i)
                then (1 : ℝ) else 0)| ≤
          ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
            Set.indicator (nearTieSet αStar.1 ε) (1 : (ι → ℝ) → ℝ) (fun j ↦ Z s.1 j ω) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      by_cases htie : (fun j ↦ Z s.1 j ω) ∈ nearTieSet αStar.1 ε
      · rw [Set.indicator_of_mem htie, Pi.one_apply]
        split_ifs <;> norm_num
      · rw [Set.indicator_of_notMem htie]
        have hiff := argmax_iff_strictArgmax_of_not_mem_nearTieSet htie hdist_k i
        by_cases hst : ∀ j ≠ i, Z s.1 j ω - αStar.1 j < Z s.1 i ω - αStar.1 i
        · rw [ite_eq_left (hiff.mpr hst), ite_eq_left hst, sub_self, abs_zero]
        · rw [ite_eq_right (fun h ↦ hst (hiff.mp h)), ite_eq_right hst, sub_self, abs_zero]
    have htie_bound :
        ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
            Set.indicator (nearTieSet αStar.1 ε) (1 : (ι → ℝ) → ℝ) (fun j ↦ Z s.1 j ω) < η / 2 := by
      have h := hN₂ k hk₂
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2, hm_lt]
    have harg_bound :
        |((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
              (if (∀ j ≠ i, Z s.1 j ω - αStar.1 j < Z s.1 i ω - αStar.1 i)
                then (1 : ℝ) else 0) -
            (p i).toReal| < η / 2 := by
      simpa only [Real.dist_eq] using hN₃ k hk₃
    rw [Real.dist_eq]
    have htri := abs_sub_le
      (((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
        if (∀ j : ι, Z s.1 j ω - (α_k k).1 j ≤ Z s.1 i ω - (α_k k).1 i) then (1 : ℝ) else 0)
      (((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
        if (∀ j ≠ i, Z s.1 j ω - αStar.1 j < Z s.1 i ω - αStar.1 i) then (1 : ℝ) else 0)
      (p i).toReal
    linarith
  · -- Part (c): L¹ / TV convergence of any primal-optimal coupling to the Gumbel-Max rule.
    intro A_k hA_k
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hex_pot : ∀ k : ℕ, ∃ α : NormPot ι i₀,
        ∀ α' : ι → ℝ, empiricalDualObj p (sampleScore Z k ω) α.1 ≤
          empiricalDualObj p (sampleScore Z k ω) α' := fun k ↦ by
      obtain ⟨_, α, -, hαmin, -⟩ := exists_primal_dual_optimal p (sampleScore Z k ω)
      refine ⟨normalizePot i₀ α, fun α' ↦ ?_⟩
      rw [empiricalDualObj_normalizePot]
      exact hαmin α'
    choose α_k hα_k using hex_pot
    have hα_lim : Tendsto α_k atTop (𝓝 αStar) :=
      hPot α_k fun k β _ ↦ hα_k k β.1
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hTieLim (η / 4) (by positivity)
    have hm_lt :
        P.real {ω' | (fun j ↦ Z 0 j ω') ∈ nearTieSet αStar.1 (((m + 1 : ℕ) : ℝ)⁻¹)} < η / 4 := by
      have := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
      exact this
    let ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hα_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hTie m) (η / 4) (by positivity)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hk₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk₂ : N₂ ≤ k := le_trans (le_max_right _ _) hk
    have hdist_k : ‖(α_k k).1 - αStar.1‖ < ε / 2 := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using hN₁ k hk₁
    have hcs_k := argmax_support_of_optimal_primal_dual p (sampleScore Z k ω) (hA_k k) (hα_k k)
    have hcol_le :
        ∑ s : Fin (k + 1), ∑ x : ι,
          |(A_k k).toRealFun (x, s) -
            if (∀ j ≠ x, Z s.1 j ω - αStar.1 j < Z s.1 x ω - αStar.1 x)
            then ((k + 1 : ℝ)⁻¹) else 0| ≤
          2 * (((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
            Set.indicator (nearTieSet αStar.1 ε) (1 : (ι → ℝ) → ℝ) (fun j ↦ Z s.1 j ω)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      by_cases htie : (fun j ↦ Z s.1 j ω) ∈ nearTieSet αStar.1 ε
      · rw [Set.indicator_of_mem htie, Pi.one_apply, mul_one]
        exact sum_abs_coupling_sub_gumbelMax_col_le (A_k k) (sampleScore Z k ω) αStar.1 s
      · rw [Set.indicator_of_notMem htie, mul_zero, mul_zero]
        have hzero :
            ∀ x : ι,
              |(A_k k).toRealFun (x, s) -
                if (∀ j ≠ x, Z s.1 j ω - αStar.1 j < Z s.1 x ω - αStar.1 x)
                then ((k + 1 : ℝ)⁻¹) else 0| = 0 := fun x ↦ by
          have heq := coupling_col_eq_gumbelMax_of_not_mem_nearTieSet hε.le hdist_k hcs_k htie x
          change (A_k k).toRealFun (x, s) =
            if (∀ j ≠ x, Z s.1 j ω - αStar.1 j < Z s.1 x ω - αStar.1 x)
            then ((k + 1 : ℝ)⁻¹) else 0 at heq
          rw [heq, sub_self, abs_zero]
        rw [Finset.sum_eq_zero fun x _ ↦ hzero x]
    have hnn :
        0 ≤ ∑ s : Fin (k + 1), ∑ x : ι,
          |(A_k k).toRealFun (x, s) -
            if (∀ j ≠ x, Z s.1 j ω - αStar.1 j < Z s.1 x ω - αStar.1 x)
            then ((k + 1 : ℝ)⁻¹) else 0| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have htie_bound :
        ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1),
            Set.indicator (nearTieSet αStar.1 ε) (1 : (ι → ℝ) → ℝ) (fun j ↦ Z s.1 j ω) < η / 2 := by
      have h := hN₂ k hk₂
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2, hm_lt]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith

/-- **Optimal OT Coupling Convergence to Gumbel-Max** (`thm:gumbel_as_ot`,
`neurips_2025.tex:1249-1257`, `appendix.tex:404-712`): almost surely, every sequence of
primal-optimal OT couplings for i.i.d. $\mathrm{Gumbel}(0, 1)$ scores converges in $L^1$ / total
variation distance to the Gumbel-Max argmax rule. -/
theorem gumbel_as_ot_coupling_tendsto_ae (p : PMF ι)
    (hp : ∀ i : ι, 0 < (p i).toReal) (i₀ : ι)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → ι → Ω → ℝ}
    (hIndep : iIndepFun (fun q : ℕ × ι ↦ Z q.1 q.2) P)
    (hLaw : ∀ s i, HasLaw (Z s i) (TauCeti.Probability.gumbelMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ A_k : ∀ k : ℕ, TransportMatrix p (PMF.uniformFintype (Fin (k + 1))),
      (∀ k : ℕ, ∀ B : TransportMatrix p (PMF.uniformFintype (Fin (k + 1))),
        scoreExp (sampleScore Z k ω) B ≤ scoreExp (sampleScore Z k ω) (A_k k)) →
      Tendsto (fun k : ℕ ↦ ∑ s : Fin (k + 1), ∑ x : ι,
        |(A_k k).toRealFun (x, s) -
          Set.indicator
            {v : ι → ℝ | ∀ j ≠ x, v j - (gumbelOptPot p i₀).1 j <
              v x - (gumbelOptPot p i₀).1 x}
            (fun _ ↦ ((k + 1 : ℝ)⁻¹)) (fun j ↦ Z s.1 j ω)|)
        atTop (𝓝 0) := by
  filter_upwards [thm_gumbel_as_ot p hp i₀ hIndep hLaw] with ω ⟨_, _, hC⟩
  exact hC

end Theorem3

end Papers.arxiv_2506_06409
