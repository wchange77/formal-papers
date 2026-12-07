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

public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.RenyiDP
public import Papers.arxiv_2210_13662.DataReconstruction

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mutual Information, Adaptive Composition, DP Carrier Bridges, and RDP Baseline Bounds

This module formalizes the mutual information, Arimoto information, adaptive composition,
canonical differential privacy carrier bridges, $\alpha \to \infty$ RDP-to-DP convergence, and
Balle et al. (2022) RDP reconstruction baseline bounds from Sections 2, 4, 5.1, 6.1, and Appendix B
of Chuan Guo, Alexandre Sablayrolles, and Maziar Sanjabi, *"Analyzing Privacy Leakage in Machine
Learning via Multiple Hypothesis Testing: A Lesson From Fano"* (`arXiv:2210.13662v2`), under
standard Lean axioms.

## Main declarations

- **MI-DP delta-prior, parallel, and adaptive composition (Section 4)**:
  - `mutualInfoReal_pure`: delta-prior vanishing $I(X; Y) = 0$ for $p = \delta_{k^*}$.
  - `IsMutualInfoDP.prodMk`: independent parallel composition of $\epsilon_1$-MI-DP and
    $\epsilon_2$-MI-DP mechanisms into an $(\epsilon_1 + \epsilon_2)$-MI-DP product kernel.
  - `IsMutualInfoDP.pi`: $T$-fold finite product composition of $\epsilon_t$-MI-DP mechanisms into
    a $(\sum_{t \in T} \epsilon_t)$-MI-DP product kernel `Measure.pi`.
  - `IsMutualInfoDP.adaptiveCompose`: two-round adaptive sequential composition of
    $\epsilon_1$-MI-DP first-round mechanism $\kappa_1 : \iota \leadsto Y_1$ and
    conditionally $\epsilon_2$-MI-DP second-round mechanism
    $\kappa_2 : \iota \times Y_1 \leadsto Y_2$ into an $(\epsilon_1 + \epsilon_2)$-MI-DP
    transcript kernel `κ₁ ⊗ₖ κ₂`.
  - `adaptiveCompose_nontrivial_witness`: concrete non-degenerate two-round adaptive mechanism on
    `Bool` witnessing all hypotheses and the composed privacy bound of
    `IsMutualInfoDP.adaptiveCompose`.
- **Rényi DP mutual information and Arimoto/Sibson bounds (Section 5.1 & Appendix B)**:
  - `klDiv_comp_pmf_le_sum`, `IsRenyiDPKernel.isMutualInfoDP`,
    `IsRenyiDPKernel.mutualInfoReal_le`, `IsPureDPKernel.isMutualInfoDP`,
    `IsPureDPKernel.mutualInfoReal_le`: convexity bound
    $D_1((Y \mid X = x) \Vert Y) \le \sum_{x'} \mathbb{P}(X = x')\,D_1(\kappa(x) \Vert \kappa(x'))$
    and the $(1, \epsilon)$-RDP / $(\alpha, \epsilon)$-RDP mutual information bound
    $I(X; Y) \le \epsilon$.
  - `renyiDiv_compProd_right_le_of_forall_le`, `renyiDiv_compProd_prod_le_iSup`,
    `sibsonMutualInfo_le_iSup_renyiDiv`, `renyiDiv_comp_pmf_le_iSup`,
    `IsRenyiDPKernel.renyiDiv_comp_pmf_le`, `IsRenyiDPKernel.sibsonMutualInfo_escort_le`,
    `IsRenyiDPKernel.sibsonMutualInfo_escort_toReal_le`,
    `arimotoMutualInfo_le_max_renyiDiv_comp`, `IsRenyiDPKernel.arimotoMutualInfo_le`: general
    order-$\alpha$ quasi-convexity of Rényi divergence across categorical mixtures, general
    measurable-space Sibson/escort bounds $I_\alpha(p_\alpha, \kappa) \le \epsilon$ in `ℝ≥0∞` and
    `ℝ`, intermediate bound $I_\alpha(X; Y) \le \max_x D_\alpha((Y \mid X = x) \Vert Y)$, and
    Theorem 1 $I_\alpha(X; Y) \le \epsilon$ for all $(\alpha, \epsilon)$-RDP mechanisms with
    $\alpha \ge 1$.
- **Bridges from `PaperLib` DP carriers and $\alpha \to \infty$ pure-DP limit (Section 2)**:
  - `vecDatasetKernel`, `vecDatasetKernel_def`, `vecDatasetKernel_apply`,
    `isMarkovKernel_vecDatasetKernel`: fixed-length dataset-adjoining kernel
    $k \mapsto \mathcal{M}(\mathrm{snoc}(D, z_k))$.
  - `isRenyiDPKernel_vecDatasetKernel`, `isRenyiDPKernel_vecDatasetKernel_of_isMechanismRenyiDP`,
    `isRenyiDPKernel_iff_isMechanismRenyiDP`,
    `isPureDPKernel_vecDatasetKernel_of_isDifferentiallyPrivate`,
    `isPureDPKernel_iff_isRelationDP`: bridges from `PaperLib`
    `InformationTheory.AdjacentDatasets`, `InformationTheory.IsMechanismRenyiDP`,
    `InformationTheory.IsDifferentiallyPrivate`, and `InformationTheory.IsRelationDP` to
    `IsRenyiDPKernel` and `IsPureDPKernel`.
  - `isPureDPKernel_of_eventually_isRenyiDPKernel`, `isPureDPKernel_of_forall_isRenyiDPKernel`,
    `isPureDPKernel_iff_forall_isRenyiDPKernel`: coincidence of pure $\epsilon$-DP with the
    $\alpha \to \infty$ limit of $(\alpha, \epsilon)$-RDP.
- **RDP reconstruction baseline bound (Section 6.1)**:
  - `attackSuccessProb_eq_sum_fiber`, `attackSuccessProb_le_rdp_baseline`,
    `randAttackSuccessProb_le_rdp_baseline`, `attackAdvantage_le_rdp_baseline`,
    `randAttackAdvantage_le_rdp_baseline`, `attackSuccessProb_le_iInf_rdp_baseline`,
    `randAttackSuccessProb_le_iInf_rdp_baseline`, `attackAdvantage_le_iInf_rdp_baseline`,
    `randAttackAdvantage_le_iInf_rdp_baseline`: fiberwise decomposition of reconstruction success
    probability and the Balle et al. (2022) $(\alpha, \epsilon)$-RDP reconstruction baseline bound
    $\mathbb{P}(\hat{k} = k) \le (e^\epsilon / M)^{(\alpha - 1)/\alpha}$ for deterministic and
    randomized adversaries, its normalized advantage form, and its $\inf_{\alpha > 1}$ profile
    envelope.

## Source correspondence

- Section 2 (`sections/background.tex:8-18`):
  - Bridges from `PaperLib` DP and RDP carriers:
    `vecDatasetKernel`, `isRenyiDPKernel_vecDatasetKernel`,
    `isRenyiDPKernel_vecDatasetKernel_of_isMechanismRenyiDP`,
    `isRenyiDPKernel_iff_isMechanismRenyiDP`,
    `isPureDPKernel_vecDatasetKernel_of_isDifferentiallyPrivate`,
    `isPureDPKernel_iff_isRelationDP`.
  - Limit $\alpha \to \infty$ where $(\alpha, \epsilon)$-RDP coincides with $\epsilon$-DP
    (`sections/background.tex:18`): `isPureDPKernel_of_eventually_isRenyiDPKernel`,
    `isPureDPKernel_of_forall_isRenyiDPKernel`, `isPureDPKernel_iff_forall_isRenyiDPKernel`.
- Section 4 (`sections/fano.tex:45-49`):
  - MI-DP delta-prior vanishing, parallel composition, adaptive sequential composition, and
    non-degenerate adaptive composition witness: `mutualInfoReal_pure`, `IsMutualInfoDP.prodMk`,
    `IsMutualInfoDP.pi`, `IsMutualInfoDP.adaptiveCompose`, `adaptiveCompose_nontrivial_witness`.
- Section 5.1 (`sections/bounds.tex:6-14`) and Appendix B
  ( in `sections/appendix.tex:103-132`):
  - Theorem 1 for all $\alpha \ge 1$: `klDiv_comp_pmf_le_sum`,
    `IsRenyiDPKernel.isMutualInfoDP`, `IsRenyiDPKernel.mutualInfoReal_le`,
    `IsPureDPKernel.isMutualInfoDP`, `IsPureDPKernel.mutualInfoReal_le`,
    `renyiDiv_compProd_right_le_of_forall_le`, `renyiDiv_comp_pmf_le_iSup`,
    `IsRenyiDPKernel.renyiDiv_comp_pmf_le`, `IsRenyiDPKernel.sibsonMutualInfo_escort_le`,
    `IsRenyiDPKernel.sibsonMutualInfo_escort_toReal_le`,
    `arimotoMutualInfo_le_max_renyiDiv_comp`, `IsRenyiDPKernel.arimotoMutualInfo_le`.
- Section 6.1 ( in
  `sections/experiment.tex:13`):
  - Balle et al. (2022) RDP reconstruction baseline bound and $\inf_{\alpha > 1}$ envelope:
    `attackSuccessProb_eq_sum_fiber`, `attackSuccessProb_le_rdp_baseline`,
    `randAttackSuccessProb_le_rdp_baseline`, `attackAdvantage_le_rdp_baseline`,
    `randAttackAdvantage_le_rdp_baseline`, `attackSuccessProb_le_iInf_rdp_baseline`,
    `randAttackSuccessProb_le_iInf_rdp_baseline`, `attackAdvantage_le_iInf_rdp_baseline`,
    `randAttackAdvantage_le_iInf_rdp_baseline`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_13662

/-! ### Sections 4, 5.1 & Appendix B: MI-DP Composition and Rényi DP Information Bounds -/

section RenyiDPBounds

variable {ι Y : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]

omit [MeasurableSingletonClass ι] in
/-- **Delta-prior vanishing of mutual information**: when the prior $\mathbf{p}$ is a point mass at
$k^*$, any Markov kernel $\kappa : \iota \leadsto Y$ leaks zero mutual information,
$I(X; Y) = 0$. -/
@[simp, grind =]
theorem mutualInfoReal_pure (kStar : ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    mutualInfoReal (PMF.pure kStar) κ = 0 := by
  rw [mutualInfoReal_def, PMF.toMeasure_pure, InformationTheory.channelMutualInfo_dirac,
    ENNReal.toReal_zero]

omit [MeasurableSpace Y] in
/-- **Independent parallel composition of $\epsilon$-MI-DP**: if Markov kernels
$\kappa_1 : \iota \leadsto Y_1$ and $\kappa_2 : \iota \leadsto Y_2$ satisfy $\epsilon_1$-MI-DP and
$\epsilon_2$-MI-DP with respect to a prior $p : \mathrm{PMF}\,\iota$, then their conditionally
independent product kernel `κ₁.prod κ₂` satisfies $(\epsilon_1 + \epsilon_2)$-MI-DP with respect
to $p$. -/
theorem IsMutualInfoDP.prodMk [Finite ι] {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {κ₁ : Kernel ι Y₁} {κ₂ : Kernel ι Y₂} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {p : PMF ι} {ε₁ ε₂ : ℝ} (h₁ : IsMutualInfoDP κ₁ p ε₁) (h₂ : IsMutualInfoDP κ₂ p ε₂) :
    IsMutualInfoDP (κ₁.prod κ₂) p (ε₁ + ε₂) := by
  cases nonempty_fintype ι
  set ν₁ : Measure Y₁ := κ₁ ∘ₘ p.toMeasure
  set ν₂ : Measure Y₂ := κ₂ ∘ₘ p.toMeasure
  rw [isMutualInfoDP_def]
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, ?_⟩
  calc InformationTheory.channelMutualInfo p.toMeasure (κ₁.prod κ₂)
      ≤ ∫⁻ x, InformationTheory.klDiv ((κ₁.prod κ₂) x) (ν₁.prod ν₂) ∂p.toMeasure :=
        InformationTheory.channelMutualInfo_le_lintegral_klDiv p.toMeasure (κ₁.prod κ₂)
          (ν₁.prod ν₂)
    _ = ∑ x : ι, (InformationTheory.klDiv (κ₁ x) ν₁ + InformationTheory.klDiv (κ₂ x) ν₂) *
          p.toMeasure {x} := by
        rw [lintegral_fintype]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Kernel.prod_apply, TauCeti.klDiv_prod_prod]
    _ = (∫⁻ x, InformationTheory.klDiv (κ₁ x) ν₁ ∂p.toMeasure) +
          (∫⁻ x, InformationTheory.klDiv (κ₂ x) ν₂ ∂p.toMeasure) := by
        simp_rw [add_mul, Finset.sum_add_distrib, lintegral_fintype]
    _ = InformationTheory.channelMutualInfo p.toMeasure κ₁ +
          InformationTheory.channelMutualInfo p.toMeasure κ₂ := by
        rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv,
          InformationTheory.channelMutualInfo_eq_lintegral_klDiv]
    _ ≤ ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂ :=
        add_le_add h₁.channelMutualInfo_le h₂.channelMutualInfo_le
    _ = ENNReal.ofReal (ε₁ + ε₂) := (ENNReal.ofReal_add h₁.nonneg h₂.nonneg).symm

omit [MeasurableSpace Y] in
/-- **$T$-fold finite product composition of $\epsilon$-MI-DP**: for a finite index type $T$ and
conditionally independent Markov kernels $\kappa_t : \iota \leadsto Y_t$ satisfying
$\epsilon_t$-MI-DP with respect to $p : \mathrm{PMF}\,\iota$, the product kernel
$x \mapsto \bigotimes_{t \in T} \kappa_t(x)$ satisfies $(\sum_{t \in T} \epsilon_t)$-MI-DP with
respect to $p$. -/
theorem IsMutualInfoDP.pi {T : Type*} [Fintype T] [Finite ι] [DiscreteMeasurableSpace ι]
    {Y : T → Type*} [∀ t, MeasurableSpace (Y t)]
    (κ : ∀ t : T, Kernel ι (Y t)) [∀ t, IsMarkovKernel (κ t)]
    {p : PMF ι} {ε : T → ℝ} (h : ∀ t : T, IsMutualInfoDP (κ t) p (ε t)) :
    IsMutualInfoDP
      (⟨fun x ↦ Measure.pi fun t ↦ κ t x, Measurable.of_discrete⟩ :
        Kernel ι (∀ t : T, Y t))
      p (∑ t : T, ε t) := by
  classical
  cases nonempty_fintype ι
  let κPi : Kernel ι (∀ t : T, Y t) :=
    ⟨fun x ↦ Measure.pi fun t ↦ κ t x, Measurable.of_discrete⟩
  have hκPi : IsMarkovKernel κPi :=
    ⟨fun x ↦ show IsProbabilityMeasure (Measure.pi fun t ↦ κ t x) from inferInstance⟩
  let ν : ∀ t : T, Measure (Y t) := fun t ↦ κ t ∘ₘ p.toMeasure
  have hν : ∀ t : T, IsProbabilityMeasure (ν t) := fun t ↦ inferInstance
  rw [isMutualInfoDP_def]
  refine ⟨Finset.sum_nonneg fun t _ ↦ (h t).nonneg, ?_⟩
  calc InformationTheory.channelMutualInfo p.toMeasure κPi
      ≤ ∫⁻ x, InformationTheory.klDiv (κPi x) (Measure.pi ν) ∂p.toMeasure :=
        InformationTheory.channelMutualInfo_le_lintegral_klDiv p.toMeasure κPi (Measure.pi ν)
    _ = ∑ x : ι, (∑ t : T, InformationTheory.klDiv (κ t x) (ν t)) * p.toMeasure {x} := by
        rw [lintegral_fintype]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        exact InformationTheory.klDiv_pi_eq_sum (fun t ↦ κ t x) ν
    _ = ∑ t : T, ∫⁻ x, InformationTheory.klDiv (κ t x) (ν t) ∂p.toMeasure := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [lintegral_fintype]
    _ = ∑ t : T, InformationTheory.channelMutualInfo p.toMeasure (κ t) :=
        Finset.sum_congr rfl fun t _ ↦
          (InformationTheory.channelMutualInfo_eq_lintegral_klDiv p.toMeasure (κ t)).symm
    _ ≤ ∑ t : T, ENNReal.ofReal (ε t) :=
        Finset.sum_le_sum fun t _ ↦ (h t).channelMutualInfo_le
    _ = ENNReal.ofReal (∑ t : T, ε t) :=
        (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ (h t).nonneg).symm

omit [MeasurableSpace Y] in
/-- **Two-round adaptive sequential composition of $\epsilon$-MI-DP (Section 4)**: if a first-round
Markov kernel $\kappa_1 : \iota \leadsto Y_1$ satisfies $\epsilon_1$-MI-DP with respect to prior
$p : \mathrm{PMF}\,\iota$, and for every first-round transcript $y_1 \in Y_1$ with positive marginal
mass $\mathbb{P}(Y_1 = y_1) \ne 0$ the second-round section kernel
$x \mapsto \kappa_2(x, y_1)$ satisfies $\epsilon_2$-MI-DP with respect to every prior $q$ (in
particular, the posterior distribution $X \mid Y_1 = y_1$), then the adaptive transcript kernel
$\kappa_1 \otimes_k \kappa_2 : \iota \leadsto Y_1 \times Y_2$ satisfies
$(\epsilon_1 + \epsilon_2)$-MI-DP with respect to $p$. -/
theorem IsMutualInfoDP.adaptiveCompose [Finite ι] {Y₁ Y₂ : Type*}
    [Finite Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁] [MeasurableSpace Y₂]
    {κ₁ : Kernel ι Y₁} [IsMarkovKernel κ₁]
    {κ₂ : Kernel (ι × Y₁) Y₂} [IsMarkovKernel κ₂]
    {p : PMF ι} {ε₁ ε₂ : ℝ}
    (h₁ : IsMutualInfoDP κ₁ p ε₁)
    (h₂ : ∀ y₁ : Y₁, (κ₁ ∘ₘ p.toMeasure) {y₁} ≠ 0 →
      ∀ q : PMF ι, IsMutualInfoDP
        (κ₂.comap (fun x : ι ↦ (x, y₁)) measurable_prodMk_right) q ε₂) :
    IsMutualInfoDP (κ₁.compProd κ₂) p (ε₁ + ε₂) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype Y₁
  have : Nonempty ι := p.support_nonempty.nonempty
  set ν₁ : Measure Y₁ := κ₁ ∘ₘ p.toMeasure
  let post : Y₁ → PMF ι := fun y₁ ↦
    if hy : ν₁ {y₁} = 0 then p
    else
      PMF.ofFintype (fun x : ι ↦ p x * κ₁ x {y₁} / ν₁ {y₁}) (by
        have hsum : ∑ x : ι, p x * κ₁ x {y₁} = ν₁ {y₁} := by
          simp [ν₁, Measure.bind_apply (measurableSet_singleton y₁) κ₁.aemeasurable,
            lintegral_fintype, mul_comm]
        have hne_top : ν₁ {y₁} ≠ ∞ := measure_ne_top ν₁ {y₁}
        rw [← ENNReal.sum_div, hsum, ENNReal.div_self hy hne_top])
  let η : Kernel Y₁ Y₂ :=
    { toFun := fun y₁ ↦ (κ₂.sectL y₁) ∘ₘ (post y₁).toMeasure
      measurable' := Measurable.of_discrete }
  have hη : IsMarkovKernel η := ⟨fun y₁ ↦ by
    change IsProbabilityMeasure ((κ₂.sectL y₁) ∘ₘ (post y₁).toMeasure)
    infer_instance⟩
  have hε₂ : 0 ≤ ε₂ := by
    obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Y₁, ν₁ {y₁} ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h1 : (1 : ℝ≥0∞) = 0 := by
        calc (1 : ℝ≥0∞) = ν₁ Set.univ := measure_univ.symm
          _ = ν₁ (↑(Finset.univ : Finset Y₁)) := by rw [Finset.coe_univ]
          _ = ∑ y₁ : Y₁, ν₁ {y₁} :=
            (MeasureTheory.sum_measure_singleton (μ := ν₁) (s := (Finset.univ : Finset Y₁))).symm
          _ = 0 := Finset.sum_eq_zero fun y₁ _ ↦ hnone y₁
      exact one_ne_zero h1
    exact (h₂ y₁ hy₁ p).nonneg
  rw [isMutualInfoDP_def]
  refine ⟨add_nonneg h₁.nonneg hε₂, ?_⟩
  calc InformationTheory.channelMutualInfo p.toMeasure (κ₁.compProd κ₂)
      ≤ ∫⁻ x, InformationTheory.klDiv ((κ₁.compProd κ₂) x) (ν₁.compProd η) ∂p.toMeasure :=
        InformationTheory.channelMutualInfo_le_lintegral_klDiv p.toMeasure (κ₁.compProd κ₂)
          (ν₁.compProd η)
    _ = ∑ x : ι, (InformationTheory.klDiv (κ₁ x) ν₁ +
          ∑ y₁ : Y₁, κ₁ x {y₁} * InformationTheory.klDiv (κ₂ (x, y₁)) (η y₁)) *
          p.toMeasure {x} := by
        rw [lintegral_fintype]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Kernel.compProd_apply_eq_compProd_sectR, TauCeti.klDiv_compProd_eq_add_lintegral,
          lintegral_fintype]
        congr 2
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [Kernel.sectR_apply, mul_comm]
    _ = (∫⁻ x, InformationTheory.klDiv (κ₁ x) ν₁ ∂p.toMeasure) +
          ∑ y₁ : Y₁, ν₁ {y₁} *
            InformationTheory.channelMutualInfo (post y₁).toMeasure (κ₂.sectL y₁) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [lintegral_fintype]
        · simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
          rcases eq_or_ne (ν₁ {y₁}) 0 with hy0 | hy0
          · have hterm0 : ∀ x : ι,
                κ₁ x {y₁} * InformationTheory.klDiv (κ₂ (x, y₁)) (η y₁) *
                  p.toMeasure {x} = 0 := fun x ↦ by
              have hpx0 : p x * κ₁ x {y₁} = 0 := by
                have hsum : ∑ z : ι, p z * κ₁ z {y₁} = ν₁ {y₁} := by
                  simp [ν₁, Measure.bind_apply (measurableSet_singleton y₁) κ₁.aemeasurable,
                    lintegral_fintype, mul_comm]
                have hle : p x * κ₁ x {y₁} ≤ ν₁ {y₁} := hsum ▸
                  Finset.single_le_sum (f := fun z : ι ↦ p z * κ₁ z {y₁})
                    (fun _ _ ↦ zero_le) (Finset.mem_univ x)
                exact le_antisymm (hle.trans_eq hy0) zero_le
              rcases mul_eq_zero.1 hpx0 with hpx | hκx
              · simp [p.toMeasure_apply_singleton x (measurableSet_singleton x), hpx]
              · simp [hκx]
            rw [hy0, zero_mul, Finset.sum_eq_zero fun x _ ↦ hterm0 x]
          · rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv,
              lintegral_fintype, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hpost_eq : (post y₁).toMeasure {x} = p x * κ₁ x {y₁} / ν₁ {y₁} := by
              rw [(post y₁).toMeasure_apply_singleton x (measurableSet_singleton x)]
              dsimp [post]
              rw [dite_eq_right hy0]
              simp
            have hη_eq : (κ₂.sectL y₁) ∘ₘ (post y₁).toMeasure = η y₁ := rfl
            rw [hpost_eq, hη_eq, Kernel.sectL_apply,
              p.toMeasure_apply_singleton x (measurableSet_singleton x)]
            have hne_top : ν₁ {y₁} ≠ ∞ := measure_ne_top ν₁ {y₁}
            calc κ₁ x {y₁} * InformationTheory.klDiv (κ₂ (x, y₁)) (η y₁) * p x
                = (p x * κ₁ x {y₁}) * InformationTheory.klDiv (κ₂ (x, y₁)) (η y₁) := by ring
              _ = (ν₁ {y₁} * (p x * κ₁ x {y₁} / ν₁ {y₁})) *
                    InformationTheory.klDiv (κ₂ (x, y₁)) (η y₁) := by
                  rw [ENNReal.mul_div_cancel hy0 hne_top]
              _ = ν₁ {y₁} *
                    (InformationTheory.klDiv (κ₂ (x, y₁)) (η y₁) *
                      (p x * κ₁ x {y₁} / ν₁ {y₁})) := by ring
    _ ≤ ENNReal.ofReal ε₁ + ∑ y₁ : Y₁, ν₁ {y₁} * ENNReal.ofReal ε₂ := by
        refine add_le_add ?_ (Finset.sum_le_sum fun y₁ _ ↦ ?_)
        · rw [← InformationTheory.channelMutualInfo_eq_lintegral_klDiv]
          exact h₁.channelMutualInfo_le
        · rcases eq_or_ne (ν₁ {y₁}) 0 with hy0 | hy0
          · simp [hy0]
          · exact mul_le_mul_of_nonneg_left (h₂ y₁ hy0 (post y₁)).channelMutualInfo_le zero_le
    _ = ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂ := by
        congr 1
        rw [← Finset.sum_mul]
        have hsum1 : ∑ y₁ : Y₁, ν₁ {y₁} = 1 := by
          calc ∑ y₁ : Y₁, ν₁ {y₁}
              = ν₁ (↑(Finset.univ : Finset Y₁)) :=
                MeasureTheory.sum_measure_singleton (μ := ν₁) (s := (Finset.univ : Finset Y₁))
            _ = ν₁ Set.univ := by rw [Finset.coe_univ]
            _ = 1 := measure_univ
        rw [hsum1, one_mul]
    _ = ENNReal.ofReal (ε₁ + ε₂) := (ENNReal.ofReal_add h₁.nonneg hε₂).symm

/-- **Convexity bound for the Kullback–Leibler divergence against the output mixture**: for every
candidate index $x \in \iota$,
$D_1(\kappa(x) \Vert \kappa \circ_m P_p) \le \sum_{x' \in \iota} p(x')\,D_1(\kappa(x) \Vert
\kappa(x'))$. -/
theorem klDiv_comp_pmf_le_sum [Fintype ι] (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (x : ι) :
    InformationTheory.klDiv (κ x) (κ ∘ₘ p.toMeasure) ≤
      ∑ x' : ι, p x' * InformationTheory.klDiv (κ x) (κ x') := by
  have hsnd₁ : (p.toMeasure ⊗ₘ Kernel.const ι (κ x)).map Prod.snd = κ x := by
    rw [← Measure.snd, Measure.compProd_const, Measure.snd_prod]
  have hsnd₂ : (p.toMeasure ⊗ₘ κ).map Prod.snd = κ ∘ₘ p.toMeasure := by
    rw [← Measure.snd, Measure.snd_compProd]
  calc InformationTheory.klDiv (κ x) (κ ∘ₘ p.toMeasure)
      = InformationTheory.klDiv ((p.toMeasure ⊗ₘ Kernel.const ι (κ x)).map Prod.snd)
          ((p.toMeasure ⊗ₘ κ).map Prod.snd) := by rw [hsnd₁, hsnd₂]
    _ ≤ InformationTheory.klDiv (p.toMeasure ⊗ₘ Kernel.const ι (κ x)) (p.toMeasure ⊗ₘ κ) :=
        InformationTheory.klDiv_map_le _ _ measurable_snd
    _ = ∫⁻ x', InformationTheory.klDiv (Kernel.const ι (κ x) x') (κ x') ∂p.toMeasure :=
        TauCeti.klDiv_compProd_right
    _ = ∑ x' : ι, p x' * InformationTheory.klDiv (κ x) (κ x') := by
        rw [lintegral_fintype]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [Kernel.const_apply, p.toMeasure_apply_singleton x' (measurableSet_singleton x'),
          mul_comm]

/-- **Rényi DP implies Mutual Information DP**: if a Markov kernel $\kappa : \iota \leadsto Y$ is
$(\alpha, \epsilon)$-RDP for some $\alpha \ge 1$, then $\kappa$ satisfies $\epsilon$-MI-DP with
respect to every prior distribution $p : \mathrm{PMF}\,\iota$. -/
theorem IsRenyiDPKernel.isMutualInfoDP [Finite ι] {κ : Kernel ι Y} [IsMarkovKernel κ] {α ε : ℝ}
    (hα : 1 ≤ α) (hRDP : IsRenyiDPKernel κ α ε) (p : PMF ι) :
    IsMutualInfoDP κ p ε := by
  cases nonempty_fintype ι
  have h1 : ∀ x x' : ι, InformationTheory.klDiv (κ x) (κ x') ≤ ENNReal.ofReal ε :=
    ((isRenyiDPKernel_one_iff_klDiv κ ε).1 (hRDP.to_one hα)).2
  have hsum1 : ∑ x : ι, p x = 1 := by rw [← p.tsum_coe, tsum_fintype]
  rw [isMutualInfoDP_def, channelMutualInfo_eq_sum_klDiv]
  have hpoint : ∀ x : ι, InformationTheory.klDiv (κ x) (κ ∘ₘ p.toMeasure) ≤ ENNReal.ofReal ε :=
    fun x ↦ (klDiv_comp_pmf_le_sum p κ x).trans <| by
      calc ∑ x' : ι, p x' * InformationTheory.klDiv (κ x) (κ x')
          ≤ ∑ x' : ι, p x' * ENNReal.ofReal ε :=
            Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left (h1 x x') zero_le
        _ = (∑ x' : ι, p x') * ENNReal.ofReal ε := (Finset.sum_mul ..).symm
        _ = ENNReal.ofReal ε := by rw [hsum1, one_mul]
  refine ⟨hRDP.nonneg, ?_⟩
  calc ∑ x : ι, p x * InformationTheory.klDiv (κ x) (κ ∘ₘ p.toMeasure)
      ≤ ∑ x : ι, p x * ENNReal.ofReal ε :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpoint x) zero_le
    _ = (∑ x : ι, p x) * ENNReal.ofReal ε := (Finset.sum_mul ..).symm
    _ = ENNReal.ofReal ε := by rw [hsum1, one_mul]

/-- **Shannon mutual information bound for $(\alpha, \epsilon)$-RDP mechanisms**: if a Markov kernel
$\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP with $\alpha \ge 1$, then $I(X; Y) \le
\epsilon$ for every prior distribution $p : \mathrm{PMF}\,\iota$. -/
theorem IsRenyiDPKernel.mutualInfoReal_le [Finite ι] {κ : Kernel ι Y} [IsMarkovKernel κ] {α ε : ℝ}
    (hα : 1 ≤ α) (hRDP : IsRenyiDPKernel κ α ε) (p : PMF ι) :
    mutualInfoReal p κ ≤ ε :=
  (hRDP.isMutualInfoDP hα p).mutualInfoReal_le

/-- Pure $\epsilon$-differential privacy implies $\epsilon$-MI-DP for every prior distribution
$p : \mathrm{PMF}\,\iota$. -/
theorem IsPureDPKernel.isMutualInfoDP [Finite ι] {κ : Kernel ι Y} [IsMarkovKernel κ] {ε : ℝ}
    (hDP : IsPureDPKernel κ ε) (p : PMF ι) : IsMutualInfoDP κ p ε :=
  (hDP.isRenyiDPKernel zero_lt_one).isMutualInfoDP le_rfl p

/-- Pure $\epsilon$-differential privacy implies $I(X; Y) \le \epsilon$ for every prior
distribution $p : \mathrm{PMF}\,\iota$. -/
theorem IsPureDPKernel.mutualInfoReal_le [Finite ι] {κ : Kernel ι Y} [IsMarkovKernel κ] {ε : ℝ}
    (hDP : IsPureDPKernel κ ε) (p : PMF ι) : mutualInfoReal p κ ≤ ε :=
  (hDP.isMutualInfoDP p).mutualInfoReal_le

omit [MeasurableSingletonClass ι] in
/-- **Fiberwise quasi-convexity of Rényi divergence across semi-direct products**: for $\alpha \ge
1$, an input probability measure $\mu$ on $\iota$, and Markov kernels $\eta, \kappa : \iota \leadsto
Y$, if $D_\alpha(\eta(x) \Vert \kappa(x)) \le c$ for all $x \in \iota$, then
$D_\alpha(\mu \otimes_m \eta \Vert \mu \otimes_m \kappa) \le c$. -/
theorem renyiDiv_compProd_right_le_of_forall_le [Countable ι] (μ : Measure ι)
    [IsProbabilityMeasure μ] (η κ : Kernel ι Y) [IsMarkovKernel η] [IsMarkovKernel κ] {α : ℝ}
    (hα : 1 ≤ α) {c : ℝ≥0∞}
    (h : ∀ x : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (η x) (κ x) ≤ c) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ η) (μ ⊗ₘ κ) ≤ c := by
  by_cases hc : c = ∞
  · rw [hc]; exact le_top
  rcases hα.eq_or_lt with rfl | hα1
  · simp only [ENNReal.ofReal_one, InformationTheory.renyiDiv_one] at h ⊢
    rw [TauCeti.klDiv_compProd_right]
    calc ∫⁻ x, InformationTheory.klDiv (η x) (κ x) ∂μ
        ≤ ∫⁻ _, c ∂μ := lintegral_mono h
      _ = c := by rw [lintegral_const, measure_univ, mul_one]
  · have hα0 : 0 < α := zero_lt_one.trans hα1
    have hα_ne1 : α ≠ 1 := hα1.ne'
    let s : ℝ := α - 1
    have hsub : 0 < s := sub_pos.2 hα1
    have hac : ∀ x : ι, η x ≪ κ x := fun x ↦ by
      by_contra hnac
      have hH_top := InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα1 hnac
      have hR_top : InformationTheory.renyiDiv (ENNReal.ofReal α) (η x) (κ x) = ∞ := by
        rw [InformationTheory.renyiDiv_ofReal hα0 hα_ne1, hH_top, ENNReal.log_top,
          EReal.coe_mul_top_of_pos (inv_pos.2 hsub), EReal.toENNReal_top]
      exact hc (top_unique (hR_top ▸ h x))
    have hac_prod : μ ⊗ₘ η ≪ μ ⊗ₘ κ :=
      Measure.absolutelyContinuous_compProd_right_iff.2 (Filter.Eventually.of_forall hac)
    have hH_eq : InformationTheory.hellingerIntegral α (μ ⊗ₘ η) (μ ⊗ₘ κ) =
        ∫⁻ x, InformationTheory.hellingerIntegral α (η x) (κ x) ∂μ := by
      rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα1 hac_prod]
      have hcongr : ∫⁻ p, (μ ⊗ₘ η).rnDeriv (μ ⊗ₘ κ) p ^ α ∂(μ ⊗ₘ κ) =
          ∫⁻ p, (η.rnDeriv κ p.1 p.2) ^ α ∂(μ ⊗ₘ κ) :=
        lintegral_congr_ae ((rnDeriv_measure_compProd_right μ η κ).mono fun p hp ↦ by
          dsimp at hp ⊢; rw [hp])
      rw [hcongr, Measure.lintegral_compProd ((Kernel.measurable_rnDeriv η κ).pow_const α)]
      refine lintegral_congr fun x ↦ ?_
      rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα1 (hac x)]
      exact lintegral_congr_ae
        ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := η) (η := κ) (a := x)).mono fun y hy ↦ by
          dsimp; rw [hy])
    set M : ℝ≥0∞ := EReal.exp ((s : EReal) * (c : EReal))
    have hH_point : ∀ x : ι, InformationTheory.hellingerIntegral α (η x) (κ x) ≤ M := fun x ↦ by
      have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα0).ne'
      have h1 : ENNReal.ofReal α ≠ 1 := fun heq ↦
        hα_ne1 (by simpa [hα0.le] using congrArg ENNReal.toReal heq)
      have hexp := InformationTheory.exp_mul_renyiDiv (μ := η x) (ν := κ x) h0 h1
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hα0.le] at hexp
      rw [← hexp]
      exact EReal.exp_monotone (mul_le_mul_of_nonneg_left
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 (h x)) (EReal.coe_nonneg.2 hsub.le))
    have hH_le : InformationTheory.hellingerIntegral α (μ ⊗ₘ η) (μ ⊗ₘ κ) ≤ M := by
      rw [hH_eq]
      calc ∫⁻ x, InformationTheory.hellingerIntegral α (η x) (κ x) ∂μ
          ≤ ∫⁻ _, M ∂μ := lintegral_mono hH_point
        _ = M := by rw [lintegral_const, measure_univ, mul_one]
    rw [InformationTheory.renyiDiv_ofReal hα0 hα_ne1]
    change (((s⁻¹ : ℝ) : EReal) *
      ENNReal.log (InformationTheory.hellingerIntegral α (μ ⊗ₘ η) (μ ⊗ₘ κ))).toENNReal ≤ c
    have hlog := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hH_le)
      (EReal.coe_nonneg.2 (inv_nonneg.2 hsub.le))
    refine (EReal.toENNReal_le_toENNReal hlog).trans_eq ?_
    dsimp [M]
    rw [EReal.log_exp, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hsub.ne', EReal.coe_one,
      one_mul, EReal.toENNReal_coe]

omit [MeasurableSingletonClass ι] in
/-- For $\alpha \ge 1$, an input probability measure $\mu$ on $\iota$, a Markov kernel
$\kappa : \iota \leadsto Y$, and an output probability measure $Q$ on $Y$,
$D_\alpha(\mu \otimes_m \kappa \Vert \mu \times Q) \le \sup_{x \in \iota} D_\alpha(\kappa(x) \Vert
Q)$. -/
theorem renyiDiv_compProd_prod_le_iSup [Countable ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    (κ : Kernel ι Y) [IsMarkovKernel κ] (Q : Measure Y) [IsProbabilityMeasure Q]
    {α : ℝ} (hα : 1 ≤ α) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q) ≤
      ⨆ x : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) Q := by
  rw [← Measure.compProd_const]
  exact renyiDiv_compProd_right_le_of_forall_le μ κ (Kernel.const ι Q) hα fun x ↦ by
    rw [Kernel.const_apply]
    exact le_iSup (fun x' : ι ↦ InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x') Q) x

omit [MeasurableSingletonClass ι] in
/-- For $\alpha \ge 1$, an input probability measure $\mu$ on $\iota$, a Markov kernel
$\kappa : \iota \leadsto Y$, and any candidate output probability measure $Q$ on $Y$,
$I_\alpha(\mu, \kappa) \le \sup_{x \in \iota} D_\alpha(\kappa(x) \Vert Q)$. -/
theorem sibsonMutualInfo_le_iSup_renyiDiv [Countable ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    (κ : Kernel ι Y) [IsMarkovKernel κ] (Q : Measure Y) [IsProbabilityMeasure Q]
    {α : ℝ} (hα : 1 ≤ α) :
    InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) μ κ ≤
      ⨆ x : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) Q :=
  (InformationTheory.sibsonMutualInfo_le_of_isProbabilityMeasure (ENNReal.ofReal α) μ κ Q).trans
    (renyiDiv_compProd_prod_le_iSup μ κ Q hα)

omit [MeasurableSingletonClass ι] in
/-- **Quasi-convexity of Rényi divergence against the marginal output mixture**: for any
$\alpha \ge 1$, prior $p : \mathrm{PMF}\,\iota$, Markov kernel $\kappa : \iota \leadsto Y$, and
candidate index $x \in \iota$,
$D_\alpha(\kappa(x) \Vert \kappa \circ_m P_p) \le \sup_{x' \in \iota} D_\alpha(\kappa(x) \Vert
\kappa(x'))$. -/
theorem renyiDiv_comp_pmf_le_iSup [Countable ι] (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {α : ℝ} (hα : 1 ≤ α) (x : ι) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) (κ ∘ₘ p.toMeasure) ≤
      ⨆ x' : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) (κ x') := by
  have hsnd₁ : (p.toMeasure ⊗ₘ Kernel.const ι (κ x)).map Prod.snd = κ x := by
    rw [← Measure.snd, Measure.compProd_const, Measure.snd_prod]
  have hsnd₂ : (p.toMeasure ⊗ₘ κ).map Prod.snd = κ ∘ₘ p.toMeasure := by
    rw [← Measure.snd, Measure.snd_compProd]
  calc InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) (κ ∘ₘ p.toMeasure)
      = InformationTheory.renyiDiv (ENNReal.ofReal α)
          ((p.toMeasure ⊗ₘ Kernel.const ι (κ x)).map Prod.snd)
          ((p.toMeasure ⊗ₘ κ).map Prod.snd) := by rw [hsnd₁, hsnd₂]
    _ ≤ InformationTheory.renyiDiv (ENNReal.ofReal α)
          (p.toMeasure ⊗ₘ Kernel.const ι (κ x)) (p.toMeasure ⊗ₘ κ) :=
        InformationTheory.renyiDiv_map_le _ measurable_snd
    _ ≤ ⨆ x' : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) (κ x') :=
        renyiDiv_compProd_right_le_of_forall_le p.toMeasure (Kernel.const ι (κ x)) κ hα fun x' ↦ by
          rw [Kernel.const_apply]
          exact le_iSup (fun z : ι ↦ InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) (κ z)) x'

omit [MeasurableSingletonClass ι] in
/-- If a Markov kernel $\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP with $\alpha \ge 1$,
then for every prior $p : \mathrm{PMF}\,\iota$ and every candidate index $x \in \iota$,
$D_\alpha(\kappa(x) \Vert \kappa \circ_m P_p) \le \epsilon$. -/
theorem IsRenyiDPKernel.renyiDiv_comp_pmf_le [Countable ι] {κ : Kernel ι Y} [IsMarkovKernel κ]
    {α ε : ℝ} (hα : 1 ≤ α) (hRDP : IsRenyiDPKernel κ α ε) (p : PMF ι) (x : ι) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) (κ ∘ₘ p.toMeasure) ≤ ENNReal.ofReal ε :=
  (renyiDiv_comp_pmf_le_iSup p κ hα x).trans (iSup_le fun x' ↦ hRDP.renyiDiv_le x x')

omit [MeasurableSingletonClass ι] in
/-- **General measurable-space Sibson/Arimoto information bound for $(\alpha, \epsilon)$-RDP
mechanisms**: on an arbitrary measurable output space $Y$, if a Markov kernel
$\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP with $\alpha \ge 1$, then the Sibson
mutual information of order $\alpha$ evaluated at the $\alpha$-escort prior $p_\alpha$ satisfies
$I_\alpha(p_\alpha, \kappa) \le \epsilon$. -/
theorem IsRenyiDPKernel.sibsonMutualInfo_escort_le [Fintype ι] {κ : Kernel ι Y} [IsMarkovKernel κ]
    {α ε : ℝ} (hα : 1 ≤ α) (hRDP : IsRenyiDPKernel κ α ε) (p : PMF ι) :
    InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
      (escortPMF α (zero_lt_one.trans_le hα) p).toMeasure κ ≤ ENNReal.ofReal ε :=
  (sibsonMutualInfo_le_iSup_renyiDiv (escortPMF α (zero_lt_one.trans_le hα) p).toMeasure κ
    (κ ∘ₘ p.toMeasure) hα).trans (iSup_le fun x ↦ hRDP.renyiDiv_comp_pmf_le hα p x)

omit [MeasurableSingletonClass ι] in
/-- **Real-valued general measurable-space Sibson/Arimoto information bound for
$(\alpha, \epsilon)$-RDP mechanisms**: on an arbitrary measurable output space $Y$, if a Markov
kernel $\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP with $\alpha \ge 1$, then the
real-valued Sibson mutual information of order $\alpha$ evaluated at the $\alpha$-escort prior
$p_\alpha$ satisfies $(I_\alpha(p_\alpha, \kappa))_{\mathbb{R}} \le \epsilon$. -/
theorem IsRenyiDPKernel.sibsonMutualInfo_escort_toReal_le [Fintype ι] {κ : Kernel ι Y}
    [IsMarkovKernel κ] {α ε : ℝ} (hα : 1 ≤ α) (hRDP : IsRenyiDPKernel κ α ε) (p : PMF ι) :
    (InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
      (escortPMF α (zero_lt_one.trans_le hα) p).toMeasure κ).toReal ≤ ε := by
  rw [← ENNReal.toReal_ofReal hRDP.nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRDP.sibsonMutualInfo_escort_le hα p)

/-- **Maximum-divergence upper bound on Arimoto mutual information**: for $\alpha > 1$ on finite
discrete input and output spaces,
$\mathrm{ofReal}(I_\alpha(X; Y)) \le \sup_{x \in \iota} D_\alpha(\kappa(x) \Vert \kappa \circ_m
P_p)$. -/
theorem arimotoMutualInfo_le_max_renyiDiv_comp [Fintype ι] [Fintype Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα : 1 < α) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    ENNReal.ofReal (arimotoMutualInfo α p κ) ≤
      ⨆ x : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) (κ ∘ₘ p.toMeasure) := by
  rw [ofReal_arimotoMutualInfo_eq_sibsonMutualInfo (zero_lt_one.trans hα) p κ]
  exact sibsonMutualInfo_le_iSup_renyiDiv (escortPMF α (zero_lt_one.trans hα) p).toMeasure κ
    (κ ∘ₘ p.toMeasure) hα.le

/-- **Arimoto information bound for $(\alpha, \epsilon)$-Rényi differentially private mechanisms
(Theorem 1)**: for every $\alpha \ge 1$, if a Markov kernel $\kappa : \iota \leadsto Y$ on finite
discrete spaces is $(\alpha, \epsilon)$-RDP, then $I_\alpha(X; Y) \le \epsilon$ for every prior
distribution $p : \mathrm{PMF}\,\iota$. -/
theorem IsRenyiDPKernel.arimotoMutualInfo_le [Fintype ι] [Fintype Y] [MeasurableSingletonClass Y]
    {κ : Kernel ι Y} [IsMarkovKernel κ] {α ε : ℝ} (hα : 1 ≤ α)
    (hRDP : IsRenyiDPKernel κ α ε) (p : PMF ι) :
    arimotoMutualInfo α p κ ≤ ε := by
  rcases hα.eq_or_lt with rfl | hα1
  · rw [arimotoMutualInfo_one]
    exact hRDP.mutualInfoReal_le le_rfl p
  · refine (ENNReal.ofReal_le_ofReal_iff hRDP.nonneg).1 ?_
    exact (arimotoMutualInfo_le_max_renyiDiv_comp hα1 p κ).trans
      (iSup_le fun x ↦ hRDP.renyiDiv_comp_pmf_le hα p x)

end RenyiDPBounds

section AdaptiveWitness

private lemma bool_measure_le_of_singleton {c : ℝ≥0∞} {μ ν : Measure Bool}
    (h : ∀ y : Bool, μ {y} ≤ c * ν {y}) : μ ≤ c • ν := by
  classical
  rw [Measure.le_iff]
  intro O _
  rw [_root_.smul_apply, smul_eq_mul]
  by_cases ht : true ∈ O <;> by_cases hf : false ∈ O
  · have hO : O = {true} ∪ {false} := by ext b; cases b <;> simp [ht, hf]
    rw [hO, measure_union (by simp) (measurableSet_singleton false),
      measure_union (by simp) (measurableSet_singleton false), mul_add]
    exact add_le_add (h true) (h false)
  · have hO : O = {true} := by ext b; cases b <;> simp [ht, hf]
    rw [hO]; exact h true
  · have hO : O = {false} := by ext b; cases b <;> simp [ht, hf]
    rw [hO]; exact h false
  · have hO : O = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [hO]

/-- **Non-degenerate witness for adaptive sequential composition of MI-DP**: on `Bool` with
uniform prior $p$, the round-1 randomized-response kernel $\kappa_1$ and genuinely adaptive
round-2 kernel $\kappa_2(x, y_1)$ satisfy $\kappa_1(\mathrm{true}) \ne \kappa_1(\mathrm{false})$,
$\kappa_2(\mathrm{true}, \mathrm{true}) \ne \kappa_2(\mathrm{true}, \mathrm{false})$,
$\kappa_2(\mathrm{true}, y_1) \ne \kappa_2(\mathrm{false}, y_1)$ for all $y_1$, non-vanishing
first-round marginals, $\epsilon_1$-MI-DP, the conditional `h₂` hypothesis of
`IsMutualInfoDP.adaptiveCompose` for all priors $q$, and $(\epsilon_1 + \epsilon_2)$-MI-DP of
`κ₁.compProd κ₂` with $0 < \epsilon_1, \epsilon_2$ and $\epsilon_1 + \epsilon_2 < \log 2$. -/
theorem adaptiveCompose_nontrivial_witness :
    ∃ (p : PMF Bool) (κ₁ : Kernel Bool Bool) (κ₂ : Kernel (Bool × Bool) Bool) (ε₁ ε₂ : ℝ),
      IsMarkovKernel κ₁ ∧
      IsMarkovKernel κ₂ ∧
      0 < ε₁ ∧ 0 < ε₂ ∧ ε₁ + ε₂ < Real.log 2 ∧
      κ₁ true ≠ κ₁ false ∧
      κ₂ (true, true) ≠ κ₂ (true, false) ∧
      (∀ y₁ : Bool, κ₂ (true, y₁) ≠ κ₂ (false, y₁)) ∧
      (∀ y₁ : Bool, (κ₁ ∘ₘ p.toMeasure) {y₁} ≠ 0) ∧
      IsMutualInfoDP κ₁ p ε₁ ∧
      (∀ y₁ : Bool, (κ₁ ∘ₘ p.toMeasure) {y₁} ≠ 0 →
        ∀ q : PMF Bool, IsMutualInfoDP
          (κ₂.comap (fun x : Bool ↦ (x, y₁)) measurable_prodMk_right) q ε₂) ∧
      IsMutualInfoDP (κ₁.compProd κ₂) p (ε₁ + ε₂) := by
  let mix (b : Bool) : Measure Bool :=
    ENNReal.ofReal (5 / 9) • Measure.dirac b + ENNReal.ofReal (4 / 9) • Measure.dirac (!b)
  have hmix_prob : ∀ b : Bool, IsProbabilityMeasure (mix b) := fun b ↦ ⟨by
    simp only [mix, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hmix_true : ∀ b : Bool,
      mix b {true} = if b then ENNReal.ofReal (5 / 9) else ENNReal.ofReal (4 / 9) := fun b ↦ by
    cases b <;> simp [mix]
  have hmix_false : ∀ b : Bool,
      mix b {false} = if b then ENNReal.ofReal (4 / 9) else ENNReal.ofReal (5 / 9) := fun b ↦ by
    cases b <;> simp [mix]
  have hmix_pure : ∀ (f : Bool → Bool) (η : Kernel Bool Bool),
      (∀ k : Bool, η k = mix (f k)) →
      IsMarkovKernel η → IsPureDPKernel η (Real.log (5 / 4)) := by
    intro f η hη _
    have hε : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
    rw [isPureDPKernel_iff_measure_le η hε]
    intro k l O _
    have hpt : ∀ y : Bool,
        mix (f k) {y} ≤ ENNReal.ofReal (Real.exp (Real.log (5 / 4))) * mix (f l) {y} := by
      intro y
      rw [Real.exp_log (by norm_num)]
      cases y
      · rw [hmix_false, hmix_false]
        split_ifs <;> rw [← ENNReal.ofReal_mul (by norm_num)] <;>
          exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [hmix_true, hmix_true]
        split_ifs <;> rw [← ENNReal.ofReal_mul (by norm_num)] <;>
          exact ENNReal.ofReal_le_ofReal (by norm_num)
    rw [hη k, hη l]
    simpa [_root_.smul_apply, smul_eq_mul] using bool_measure_le_of_singleton hpt O
  let p : PMF Bool := PMF.uniformFintype Bool
  let κ₁ : Kernel Bool Bool := ⟨fun b ↦ mix b, Measurable.of_discrete⟩
  let κ₂ : Kernel (Bool × Bool) Bool :=
    ⟨fun xy ↦ mix (if xy.2 then xy.1 else !xy.1), Measurable.of_discrete⟩
  have hκ₁ : IsMarkovKernel κ₁ := ⟨fun b ↦ hmix_prob b⟩
  have hκ₂ : IsMarkovKernel κ₂ := ⟨fun xy ↦ hmix_prob _⟩
  have hε_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hsum_lt : Real.log (5 / 4) + Real.log (5 / 4) < Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmix_ne : mix true ≠ mix false := by
    intro heq
    have hval := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) heq
    simp [hmix_true] at hval
    norm_num at hval
  have hκ₁_ne : κ₁ true ≠ κ₁ false := hmix_ne
  have hκ₂_y : κ₂ (true, true) ≠ κ₂ (true, false) := hmix_ne
  have hκ₂_x : ∀ y₁ : Bool, κ₂ (true, y₁) ≠ κ₂ (false, y₁) := fun y₁ ↦ by
    cases y₁
    · exact hmix_ne.symm
    · exact hmix_ne
  have hm₁_pos : ∀ y₁ : Bool, (κ₁ ∘ₘ p.toMeasure) {y₁} ≠ 0 := fun y₁ h0 ↦ by
    have hle : p true * κ₁ true {y₁} ≤ (κ₁ ∘ₘ p.toMeasure) {y₁} :=
      smul_apply_le_comp_pmf p κ₁ true {y₁}
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    rcases hle with hp0 | hk0
    · have hp_ne : p true ≠ 0 := by simp [p, PMF.uniformFintype_apply]
      exact hp_ne hp0
    · change mix true {y₁} = 0 at hk0
      cases y₁ <;> simp [hmix_true, hmix_false] at hk0 <;> norm_num at hk0
  have h₁ : IsMutualInfoDP κ₁ p (Real.log (5 / 4)) :=
    (hmix_pure id κ₁ (fun _ ↦ rfl) hκ₁).isMutualInfoDP p
  have h₂ : ∀ y₁ : Bool, (κ₁ ∘ₘ p.toMeasure) {y₁} ≠ 0 →
      ∀ q : PMF Bool, IsMutualInfoDP
        (κ₂.comap (fun x : Bool ↦ (x, y₁)) measurable_prodMk_right) q (Real.log (5 / 4)) := by
    intro y₁ _ q
    exact (hmix_pure (fun x ↦ if y₁ then x else !x)
      (κ₂.comap (fun x : Bool ↦ (x, y₁)) measurable_prodMk_right)
      (fun x ↦ by simp [κ₂]) inferInstance).isMutualInfoDP q
  exact ⟨p, κ₁, κ₂, Real.log (5 / 4), Real.log (5 / 4), hκ₁, hκ₂, hε_pos, hε_pos, hsum_lt,
    hκ₁_ne, hκ₂_y, hκ₂_x, hm₁_pos, h₁, h₂, h₁.adaptiveCompose h₂⟩

end AdaptiveWitness

/-! ### Section 2: Bridges from `PaperLib` DP Carriers and $\alpha \to \infty$ Limit -/

section PaperLibDPBridges

variable {ι Z Y : Type*} {n : ℕ} [MeasurableSpace ι] [MeasurableSpace Y]

/-- **Fixed-length dataset-adjoining mechanism kernel**: associates each candidate index $k \in
\iota$ with $\mathcal{M}(\mathrm{snoc}(D, z_k))$, adjoining candidate private record $z_k$ to an
$n$-record public dataset $D : \mathrm{Fin}\,n \to Z$. -/
noncomputable def vecDatasetKernel [DiscreteMeasurableSpace ι] (D : Fin n → Z) (z : ι → Z)
    (M : (Fin (n + 1) → Z) → Measure Y) : Kernel ι Y where
  toFun k := M (Fin.snoc D (z k))
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `vecDatasetKernel`. -/
lemma vecDatasetKernel_def [DiscreteMeasurableSpace ι] (D : Fin n → Z) (z : ι → Z)
    (M : (Fin (n + 1) → Z) → Measure Y) :
    vecDatasetKernel D z M = ⟨fun k ↦ M (Fin.snoc D (z k)), Measurable.of_discrete⟩ := by rfl

/-- Pointwise evaluation of `vecDatasetKernel` at candidate index $k \in \iota$. -/
@[simp, grind =]
lemma vecDatasetKernel_apply [DiscreteMeasurableSpace ι] (D : Fin n → Z) (z : ι → Z)
    (M : (Fin (n + 1) → Z) → Measure Y) (k : ι) :
    vecDatasetKernel D z M k = M (Fin.snoc D (z k)) := by rfl

/-- `vecDatasetKernel D z M` is a Markov kernel whenever $\mathcal{M}$ outputs probability
measures. -/
instance isMarkovKernel_vecDatasetKernel [DiscreteMeasurableSpace ι] (D : Fin n → Z) (z : ι → Z)
    (M : (Fin (n + 1) → Z) → Measure Y) [∀ S, IsProbabilityMeasure (M S)] :
    IsMarkovKernel (vecDatasetKernel D z M) :=
  ⟨fun k ↦ by rw [vecDatasetKernel_apply]; infer_instance⟩

private lemma adjacentDatasets_snoc (D : Fin n → Z) (z₁ z₂ : Z) :
    InformationTheory.AdjacentDatasets (Fin.snoc D z₁) (Fin.snoc D z₂) := by
  rw [InformationTheory.adjacentDatasets_iff]
  refine ⟨Fin.last n, fun i hi ↦ ?_⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  · exact (hi rfl).elim

/-- **Bridge from fixed-length adjacent-dataset Rényi DP**: any $(\alpha, \epsilon)$-RDP mechanism
$\mathcal{M}$ on $(n + 1)$-record datasets with $\alpha > 0$ and $\epsilon \ge 0$ (with respect to
`InformationTheory.AdjacentDatasets` and `InformationTheory.renyiDiv`) induces an
$(\alpha, \epsilon)$-RDP kernel `vecDatasetKernel D z M`. -/
theorem isRenyiDPKernel_vecDatasetKernel [DiscreteMeasurableSpace ι]
    (D : Fin n → Z) (z : ι → Z) (M : (Fin (n + 1) → Z) → Measure Y) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε)
    (hM : ∀ ⦃S S' : Fin (n + 1) → Z⦄, InformationTheory.AdjacentDatasets S S' →
      InformationTheory.renyiDiv (ENNReal.ofReal α) (M S) (M S') ≤ ENNReal.ofReal ε) :
    IsRenyiDPKernel (vecDatasetKernel D z M) α ε := by
  rw [isRenyiDPKernel_def]
  refine ⟨hα, hε, fun k l ↦ ?_⟩
  rw [vecDatasetKernel_apply, vecDatasetKernel_apply]
  exact hM (adjacentDatasets_snoc D (z k) (z l))

/-- **Bridge from `InformationTheory.IsMechanismRenyiDP`**: any $(\alpha, \epsilon)$-RDP mechanism
$\mathcal{M}$ on $(n + 1)$-record datasets with $\alpha > 0$ and $\epsilon \ge 0$ under
`InformationTheory.AdjacentDatasets` induces an $(\alpha, \epsilon)$-RDP kernel
`vecDatasetKernel D z M`. -/
theorem isRenyiDPKernel_vecDatasetKernel_of_isMechanismRenyiDP [DiscreteMeasurableSpace ι]
    (D : Fin n → Z) (z : ι → Z) (M : (Fin (n + 1) → Z) → Measure Y) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε)
    (hM : InformationTheory.IsMechanismRenyiDP InformationTheory.AdjacentDatasets M α
      (ENNReal.ofReal ε)) :
    IsRenyiDPKernel (vecDatasetKernel D z M) α ε :=
  isRenyiDPKernel_vecDatasetKernel D z M hα hε (InformationTheory.isMechanismRenyiDP_iff.1 hM)

/-- **Bridge from `InformationTheory.IsDifferentiallyPrivate`**: any pure $(\epsilon, 0)$-DP
mechanism $\mathcal{M}$ on $(n + 1)$-record datasets with $\epsilon \ge 0$ induces a pure
$\epsilon$-DP kernel `vecDatasetKernel D z M`. -/
theorem isPureDPKernel_vecDatasetKernel_of_isDifferentiallyPrivate [DiscreteMeasurableSpace ι]
    (D : Fin n → Z) (z : ι → Z) (M : (Fin (n + 1) → Z) → Measure Y) {ε : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε 0) (hε : 0 ≤ ε) :
    IsPureDPKernel (vecDatasetKernel D z M) ε := by
  rw [isPureDPKernel_def]
  refine ⟨hε, fun k l ↦ ?_⟩
  rw [vecDatasetKernel_apply, vecDatasetKernel_apply]
  have hInd := (InformationTheory.isDifferentiallyPrivate_iff M ε 0).1 hM
    (Fin.snoc D (z k)) (Fin.snoc D (z l)) (adjacentDatasets_snoc D (z k) (z l))
  have : SigmaFinite (M (Fin.snoc D (z k))) := hInd.isFiniteMeasure_left.toSigmaFinite
  have : SigmaFinite (M (Fin.snoc D (z l))) := hInd.isFiniteMeasure_right.toSigmaFinite
  exact (InformationTheory.maxDiv_le_ofReal_iff hε).2 hInd.le_smul

/-- **Equivalence with canonical `InformationTheory.IsMechanismRenyiDP`**: for any kernel
$\kappa : \iota \leadsto Y$, $(\alpha, \epsilon)$-RDP of $\kappa$ coincides with $\alpha > 0$,
$\epsilon \ge 0$, and `InformationTheory.IsMechanismRenyiDP` under the complete relation on
$\iota$. -/
theorem isRenyiDPKernel_iff_isMechanismRenyiDP (κ : Kernel ι Y) (α ε : ℝ) :
    IsRenyiDPKernel κ α ε ↔
      0 < α ∧ 0 ≤ ε ∧
        InformationTheory.IsMechanismRenyiDP (fun _ _ : ι ↦ True) κ α (ENNReal.ofReal ε) := by
  rw [isRenyiDPKernel_def, InformationTheory.isMechanismRenyiDP_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h _ _ _ ↦ h _ _, fun h k l ↦ h trivial⟩

/-- **Equivalence with canonical `InformationTheory.IsRelationDP`**: for a Markov kernel
$\kappa : \iota \leadsto Y$, pure $\epsilon$-DP of $\kappa$ coincides with $\epsilon \ge 0$ and
relational $(\epsilon, 0)$-DP under the complete relation on $\iota$. -/
theorem isPureDPKernel_iff_isRelationDP (κ : Kernel ι Y) [IsMarkovKernel κ] (ε : ℝ) :
    IsPureDPKernel κ ε ↔
      0 ≤ ε ∧ InformationTheory.IsRelationDP (fun _ _ : ι ↦ True) κ ε 0 := by
  refine ⟨fun h ↦ ⟨h.nonneg, ?_⟩, fun ⟨hε, h⟩ ↦ ?_⟩
  · rw [InformationTheory.isRelationDP_iff]
    intro k l _
    rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    intro E hE
    rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
    have hle := (isPureDPKernel_iff_measure_le κ h.nonneg).1 h
    have hkl : (κ k).real E ≤ Real.exp ε * (κ l).real E := by
      have htop : ENNReal.ofReal (Real.exp ε) * κ l E ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)
      have hm := ENNReal.toReal_mono htop (hle k l E hE)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε),
        ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def] at hm
    have hlk : (κ l).real E ≤ Real.exp ε * (κ k).real E := by
      have htop : ENNReal.ofReal (Real.exp ε) * κ k E ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)
      have hm := ENNReal.toReal_mono htop (hle l k E hE)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε),
        ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def] at hm
    exact ⟨hkl, hlk⟩
  · rw [isPureDPKernel_iff_measure_le κ hε]
    intro k l O _
    have hsmul := (h k l trivial).le_smul O
    simpa [_root_.smul_apply, smul_eq_mul] using hsmul

/-- **$\alpha \to \infty$ limit of $(\alpha, \epsilon)$-RDP yields pure $\epsilon$-DP**
(`sections/background.tex:18`): if $\epsilon \ge 0$ and a Markov kernel $\kappa : \iota \leadsto Y$
is $(\alpha, \epsilon)$-RDP for all sufficiently large $\alpha$, then $\kappa$ satisfies pure
$\epsilon$-DP. -/
theorem isPureDPKernel_of_eventually_isRenyiDPKernel {κ : Kernel ι Y} [IsMarkovKernel κ]
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : Filter.Eventually (fun α : ℝ ↦ IsRenyiDPKernel κ α ε) Filter.atTop) :
    IsPureDPKernel κ ε := by
  rw [isPureDPKernel_def]
  refine ⟨hε, fun k l ↦ ?_⟩
  exact le_of_tendsto (InformationTheory.tendsto_renyiDiv_ofReal_atTop (μ := κ k) (ν := κ l))
    (h.mono fun α hα ↦ hα.renyiDiv_le k l)

/-- **$\alpha \to \infty$ coincidence of $(\alpha, \epsilon)$-RDP and pure $\epsilon$-DP**
(`sections/background.tex:18`): if $\epsilon \ge 0$ and a Markov kernel $\kappa : \iota \leadsto Y$
is $(\alpha, \epsilon)$-RDP for all $\alpha \ge 1$, then $\kappa$ satisfies pure $\epsilon$-DP. -/
theorem isPureDPKernel_of_forall_isRenyiDPKernel {κ : Kernel ι Y} [IsMarkovKernel κ]
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ α : ℝ, 1 ≤ α → IsRenyiDPKernel κ α ε) :
    IsPureDPKernel κ ε :=
  isPureDPKernel_of_eventually_isRenyiDPKernel hε (Filter.eventually_atTop.2 ⟨1, h⟩)

/-- **Equivalence between pure $\epsilon$-DP and unbounded-order $(\alpha, \epsilon)$-RDP**
(`sections/background.tex:18`): a Markov kernel $\kappa : \iota \leadsto Y$ is pure $\epsilon$-DP
if and only if $\epsilon \ge 0$ and $\kappa$ is $(\alpha, \epsilon)$-RDP for all $\alpha \ge 1$. -/
theorem isPureDPKernel_iff_forall_isRenyiDPKernel {κ : Kernel ι Y} [IsMarkovKernel κ] {ε : ℝ} :
    IsPureDPKernel κ ε ↔ 0 ≤ ε ∧ ∀ α : ℝ, 1 ≤ α → IsRenyiDPKernel κ α ε :=
  ⟨fun h ↦ ⟨h.nonneg, fun _ hα ↦ h.isRenyiDPKernel (zero_lt_one.trans_le hα)⟩,
    fun ⟨hε, h⟩ ↦ isPureDPKernel_of_forall_isRenyiDPKernel hε h⟩

end PaperLibDPBridges

/-! ### Section 6.1: Balle et al. (2022) RDP Reconstruction Baseline Bound -/

section RDPBaselineBound

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Y]

/-- Fiberwise expansion of the adversary's reconstruction success probability:
$\mathbb{P}(\hat{g}(h) = k) = \sum_{x \in \iota} \mathbf{p}_x\,\kappa(x)(\{y \in Y \mid
\hat{g}(y) = x\})$. -/
theorem attackSuccessProb_eq_sum_fiber (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackSuccessProb p κ gHat =
      ∑ x : ι, (p x).toReal * (κ x {y : Y | gHat y = x}).toReal := by
  have hE : MeasurableSet {z : ι × Y | gHat z.2 = z.1} := measurableSet_attackSuccessEvent hg
  rw [attackSuccessProb_def, Measure.real, Measure.compProd_apply hE, lintegral_fintype,
    ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [p.toMeasure_apply_singleton x (measurableSet_singleton x), ENNReal.toReal_mul, mul_comm]
  rfl

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma weighted_sum_rpow_le_of_pmf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (q : PMF ι)
    (u : ι → ℝ) (hu : ∀ x, 0 ≤ u x) :
    ∑ x : ι, (q x).toReal * u x ^ p ≤ (∑ x : ι, (q x).toReal * u x) ^ p := by
  set S : ℝ := ∑ x : ι, (q x).toReal * u x
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hu x)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hterm0 : ∀ x : ι, (q x).toReal * u x ^ p = 0 := fun x ↦ by
      have hx0 : (q x).toReal * u x = 0 := le_antisymm
        ((Finset.single_le_sum (fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hu z))
          (Finset.mem_univ x)).trans_eq hS0.symm) (mul_nonneg ENNReal.toReal_nonneg (hu x))
      rcases mul_eq_zero.1 hx0 with h0 | h0 <;> simp [h0, Real.zero_rpow hp0.ne']
    simp [← hS0, hterm0, Real.zero_rpow hp0.ne']
  · have hdiv_le : ∑ x : ι, (q x).toReal * (u x / S) ^ p ≤ 1 := by
      have hlin : ∀ x : ι, (q x).toReal * (p * (u x / S) + (1 - p)) =
          p * ((q x).toReal * u x) / S + (1 - p) * (q x).toReal := fun _ ↦ by ring
      calc ∑ x : ι, (q x).toReal * (u x / S) ^ p
          ≤ ∑ x : ι, (q x).toReal * (p * (u x / S) + (1 - p)) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
              have hgm := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_pos.2 hp1).le
                (div_nonneg (hu x) hS_pos.le) zero_le_one (add_sub_cancel p 1)
              simpa using hgm) ENNReal.toReal_nonneg
        _ = (p * ∑ x : ι, (q x).toReal * u x) / S + (1 - p) * ∑ x : ι, (q x).toReal := by
          simp_rw [hlin, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        _ = 1 := by
          change (p * S) / S + (1 - p) * ∑ x : ι, (q x).toReal = 1
          rw [mul_div_cancel_right₀ p hS_pos.ne', q.sum_toReal_eq_one]; ring
    have hSp : 0 < S ^ p := Real.rpow_pos_of_pos hS_pos p
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hSp.le
    rw [one_mul, Finset.sum_mul] at hmul
    refine (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)).trans hmul
    rw [Real.div_rpow (hu x) hS_pos.le, mul_assoc, div_mul_cancel₀ _ hSp.ne']

/-- **Balle et al. (2022) $(\alpha, \epsilon)$-RDP data reconstruction baseline bound**: under the
uniform prior on a finite nonempty candidate set $\iota$ of cardinality $M = |\iota|$, if a Markov
kernel $\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP with $\alpha > 1$, then every
measurable reconstruction estimator $\hat{g} : Y \to \iota$ satisfies
$\mathbb{P}(\hat{g}(h) = k) \le (e^\epsilon / M)^{(\alpha - 1)/\alpha}$. -/
theorem attackSuccessProb_le_rdp_baseline [Nonempty ι] {κ : Kernel ι Y} [IsMarkovKernel κ]
    {α ε : ℝ} (hα : 1 < α) (hRDP : IsRenyiDPKernel κ α ε)
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackSuccessProb (PMF.uniformFintype ι) κ gHat ≤
      (Real.exp ε / (Fintype.card ι : ℝ)) ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  set θ : ℝ := (α - 1) / α
  have hθ0 : 0 < θ := div_pos hsub hα0
  have hθ1 : θ < 1 := (div_lt_one hα0).2 (by linarith)
  set p : PMF ι := PMF.uniformFintype ι
  set Q : Measure Y := κ ∘ₘ p.toMeasure
  let E : ι → Set Y := fun x ↦ {y : Y | gHat y = x}
  have hE_meas : ∀ x : ι, MeasurableSet (E x) := fun x ↦ hg (measurableSet_singleton x)
  have hQ_sum : ∑ x : ι, (Q (E x)).toReal = 1 := by
    have hmap : ∀ x : ι, Q (E x) = (Q.map gHat) {x} := fun x ↦
      (Measure.map_apply hg (measurableSet_singleton x)).symm
    have h1 : ∑ x : ι, Q (E x) = 1 := by
      simp_rw [hmap]
      have : IsProbabilityMeasure (Q.map gHat) := ⟨by simp [Measure.map_apply hg .univ]⟩
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_sum fun x _ ↦ measure_ne_top Q (E x), h1, ENNReal.toReal_one]
  have hpoint : ∀ x : ι,
      (κ x (E x)).toReal ≤ (Q (E x)).toReal ^ θ * (Real.exp ε) ^ θ := fun x ↦ by
    have hdiv_le : InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) Q ≤ ENNReal.ofReal ε :=
      hRDP.renyiDiv_comp_pmf_le hα.le p x
    have hac : κ x ≪ Q := by
      by_contra hnac
      have hH_top := InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα hnac
      have hR_top : InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) Q = ∞ := by
        rw [InformationTheory.renyiDiv_ofReal hα0 hα.ne', hH_top, ENNReal.log_top,
          EReal.coe_mul_top_of_pos (inv_pos.2 hsub), EReal.toENNReal_top]
      exact ENNReal.ofReal_ne_top (top_unique (hR_top ▸ hdiv_le))
    have hH_le : InformationTheory.hellingerIntegral α (κ x) Q ≤
        ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
      have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα0).ne'
      have h1 : ENNReal.ofReal α ≠ 1 := fun heq ↦
        hα.ne' (by simpa [hα0.le] using congrArg ENNReal.toReal heq)
      have hexp := InformationTheory.exp_mul_renyiDiv (μ := κ x) (ν := Q) h0 h1
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hα0.le] at hexp
      rw [← hexp]
      calc EReal.exp (((α - 1 : ℝ) : EReal) *
            (InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) Q : EReal))
          ≤ EReal.exp (((α - 1 : ℝ) : EReal) * (ENNReal.ofReal ε : EReal)) :=
            EReal.exp_monotone (mul_le_mul_of_nonneg_left
              (EReal.coe_ennreal_le_coe_ennreal_iff.2 hdiv_le) (EReal.coe_nonneg.2 hsub.le))
        _ = ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hRDP.nonneg, ← EReal.coe_mul, EReal.exp_coe]
    have hconc := (InformationTheory.measure_rpow_le_measure_rpow_mul_hellingerIntegral hα hac
      (hE_meas x)).trans (mul_le_mul_of_nonneg_left hH_le zero_le)
    have hconc_real : (κ x (E x)).toReal ^ α ≤
        (Q (E x)).toReal ^ (α - 1) * Real.exp ((α - 1) * ε) := by
      have htop : Q (E x) ^ (α - 1) * ENNReal.ofReal (Real.exp ((α - 1) * ε)) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hsub.le (measure_ne_top Q (E x)))
          ENNReal.ofReal_ne_top
      have htr := ENNReal.toReal_mono htop hconc
      rwa [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg α) hconc_real
      (inv_nonneg.2 hα0.le)
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hα0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.exp_pos _).le,
      ← Real.rpow_mul ENNReal.toReal_nonneg, ← div_eq_mul_inv, ← Real.exp_mul] at hrpow
    refine hrpow.trans_eq ?_
    rw [← Real.exp_mul]
    dsimp [θ]
    congr 2
    ring
  rw [attackSuccessProb_eq_sum_fiber p κ hg]
  calc ∑ x : ι, (p x).toReal * (κ x (E x)).toReal
      ≤ ∑ x : ι, (p x).toReal * ((Q (E x)).toReal ^ θ * (Real.exp ε) ^ θ) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpoint x) ENNReal.toReal_nonneg
    _ = (∑ x : ι, (p x).toReal * (Q (E x)).toReal ^ θ) * (Real.exp ε) ^ θ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (∑ x : ι, (p x).toReal * (Q (E x)).toReal) ^ θ * (Real.exp ε) ^ θ :=
        mul_le_mul_of_nonneg_right
          (weighted_sum_rpow_le_of_pmf hθ0 hθ1 p (fun x ↦ (Q (E x)).toReal)
            (fun _ ↦ ENNReal.toReal_nonneg))
          (Real.rpow_nonneg (Real.exp_pos _).le θ)
    _ = (Real.exp ε / (Fintype.card ι : ℝ)) ^ θ := by
        have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
        have hp_unif : ∀ x : ι, (p x).toReal = (Fintype.card ι : ℝ)⁻¹ := fun x ↦ by
          dsimp [p]; rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hp_unif, ← Finset.mul_sum, hQ_sum, mul_one]
        rw [← Real.mul_rpow (inv_nonneg.2 hcard_pos.le) (Real.exp_pos _).le,
          inv_mul_eq_div]

/-- **Randomized-adversary Balle et al. (2022) $(\alpha, \epsilon)$-RDP reconstruction baseline
bound**: under the uniform prior on a finite nonempty candidate set $\iota$ of cardinality
$M = |\iota|$, if a Markov kernel $\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP with
$\alpha > 1$, then every Markov decision kernel $\mathrm{adv} : Y \leadsto \iota$ satisfies
$\mathbb{P}(\hat{k} = k) \le (e^\epsilon / M)^{(\alpha - 1)/\alpha}$. -/
theorem randAttackSuccessProb_le_rdp_baseline [Nonempty ι] {κ : Kernel ι Y} [IsMarkovKernel κ]
    {α ε : ℝ} (hα : 1 < α) (hRDP : IsRenyiDPKernel κ α ε)
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackSuccessProb (PMF.uniformFintype ι) κ adv ≤
      (Real.exp ε / (Fintype.card ι : ℝ)) ^ ((α - 1) / α) := by
  rw [randAttackSuccessProb_eq_attackSuccessProb_id]
  exact attackSuccessProb_le_rdp_baseline hα (hRDP.postProcess adv) measurable_id

/-- **Advantage form of the Balle et al. (2022) $(\alpha, \epsilon)$-RDP reconstruction baseline
bound**: for $M = |\iota| \ge 2$ under the uniform prior, if a Markov kernel
$\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP with $\alpha > 1$, then every measurable
reconstruction estimator $\hat{g} : Y \to \iota$ satisfies
$\mathrm{Adv} \le \mathrm{Adv}\bigl(M^{-1}, (e^\epsilon / M)^{(\alpha - 1)/\alpha}\bigr)$. -/
theorem attackAdvantage_le_rdp_baseline [Nonempty ι] (hM : 2 ≤ Fintype.card ι) {κ : Kernel ι Y}
    [IsMarkovKernel κ] {α ε : ℝ} (hα : 1 < α) (hRDP : IsRenyiDPKernel κ α ε)
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage (PMF.uniformFintype ι) κ gHat ≤
      advantageFromSuccess (Fintype.card ι : ℝ)⁻¹
        ((Real.exp ε / (Fintype.card ι : ℝ)) ^ ((α - 1) / α)) := by
  rw [attackAdvantage_def, ← advantageFromSuccess_def, baselineSuccessProb_uniformFintype]
  have hp : (Fintype.card ι : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < Fintype.card ι by omega))
  exact advantageFromSuccess_mono hp (attackSuccessProb_le_rdp_baseline hα hRDP hg)

/-- **Randomized-adversary advantage form of the Balle et al. (2022) $(\alpha, \epsilon)$-RDP
reconstruction baseline bound**: for $M = |\iota| \ge 2$ under the uniform prior, if a Markov kernel
$\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP with $\alpha > 1$, then every Markov
decision kernel $\mathrm{adv} : Y \leadsto \iota$ satisfies
$\mathrm{Adv} \le \mathrm{Adv}\bigl(M^{-1}, (e^\epsilon / M)^{(\alpha - 1)/\alpha}\bigr)$. -/
theorem randAttackAdvantage_le_rdp_baseline [Nonempty ι] (hM : 2 ≤ Fintype.card ι)
    {κ : Kernel ι Y} [IsMarkovKernel κ] {α ε : ℝ} (hα : 1 < α) (hRDP : IsRenyiDPKernel κ α ε)
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackAdvantage (PMF.uniformFintype ι) κ adv ≤
      advantageFromSuccess (Fintype.card ι : ℝ)⁻¹
        ((Real.exp ε / (Fintype.card ι : ℝ)) ^ ((α - 1) / α)) := by
  rw [randAttackAdvantage_eq_attackAdvantage_id]
  exact attackAdvantage_le_rdp_baseline hM hα (hRDP.postProcess adv) measurable_id

/-- **$\inf_{\alpha > 1}$ Balle et al. (2022) RDP reconstruction success baseline bound**: if a
Markov kernel $\kappa : \iota \leadsto Y$ satisfies $(\alpha, \epsilon(\alpha))$-RDP across all
$\alpha > 1$, then every measurable reconstruction estimator $\hat{g} : Y \to \iota$ satisfies
$\mathbb{P}(\hat{g}(h) = k) \le \inf_{\alpha > 1} (e^{\epsilon(\alpha)} /
M)^{(\alpha - 1)/\alpha}$. -/
theorem attackSuccessProb_le_iInf_rdp_baseline [Nonempty ι] {κ : Kernel ι Y} [IsMarkovKernel κ]
    (ε : ℝ → ℝ) (hRDP : ∀ α : ℝ, 1 < α → IsRenyiDPKernel κ α (ε α))
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackSuccessProb (PMF.uniformFintype ι) κ gHat ≤
      ⨅ α : {α : ℝ // 1 < α},
        (Real.exp (ε α.1) / (Fintype.card ι : ℝ)) ^ ((α.1 - 1) / α.1) := by
  have : Nonempty {α : ℝ // 1 < α} := ⟨⟨2, one_lt_two⟩⟩
  refine le_ciInf fun α ↦ ?_
  exact attackSuccessProb_le_rdp_baseline α.2 (hRDP α.1 α.2) hg

/-- **$\inf_{\alpha > 1}$ randomized-adversary Balle et al. (2022) RDP reconstruction success
baseline bound**: if a Markov kernel $\kappa : \iota \leadsto Y$ satisfies
$(\alpha, \epsilon(\alpha))$-RDP across all $\alpha > 1$, then every Markov decision kernel
$\mathrm{adv} : Y \leadsto \iota$ satisfies
$\mathbb{P}(\hat{k} = k) \le \inf_{\alpha > 1} (e^{\epsilon(\alpha)} /
M)^{(\alpha - 1)/\alpha}$. -/
theorem randAttackSuccessProb_le_iInf_rdp_baseline [Nonempty ι] {κ : Kernel ι Y} [IsMarkovKernel κ]
    (ε : ℝ → ℝ) (hRDP : ∀ α : ℝ, 1 < α → IsRenyiDPKernel κ α (ε α))
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackSuccessProb (PMF.uniformFintype ι) κ adv ≤
      ⨅ α : {α : ℝ // 1 < α},
        (Real.exp (ε α.1) / (Fintype.card ι : ℝ)) ^ ((α.1 - 1) / α.1) := by
  have : Nonempty {α : ℝ // 1 < α} := ⟨⟨2, one_lt_two⟩⟩
  refine le_ciInf fun α ↦ ?_
  exact randAttackSuccessProb_le_rdp_baseline α.2 (hRDP α.1 α.2) adv

/-- **$\inf_{\alpha > 1}$ Balle et al. (2022) RDP reconstruction advantage baseline bound (Section
6.1)**: for $M = |\iota| \ge 2$ under the uniform prior, if a Markov kernel
$\kappa : \iota \leadsto Y$ satisfies $(\alpha, \epsilon(\alpha))$-RDP across all $\alpha > 1$,
then every measurable reconstruction estimator $\hat{g} : Y \to \iota$ satisfies
$\mathrm{Adv} \le \inf_{\alpha > 1} \mathrm{Adv}\bigl(M^{-1}, (e^{\epsilon(\alpha)} /
M)^{(\alpha - 1)/\alpha}\bigr)$. -/
theorem attackAdvantage_le_iInf_rdp_baseline [Nonempty ι] (hM : 2 ≤ Fintype.card ι)
    {κ : Kernel ι Y} [IsMarkovKernel κ] (ε : ℝ → ℝ)
    (hRDP : ∀ α : ℝ, 1 < α → IsRenyiDPKernel κ α (ε α))
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage (PMF.uniformFintype ι) κ gHat ≤
      ⨅ α : {α : ℝ // 1 < α},
        advantageFromSuccess (Fintype.card ι : ℝ)⁻¹
          ((Real.exp (ε α.1) / (Fintype.card ι : ℝ)) ^ ((α.1 - 1) / α.1)) := by
  have : Nonempty {α : ℝ // 1 < α} := ⟨⟨2, one_lt_two⟩⟩
  refine le_ciInf fun α ↦ ?_
  exact attackAdvantage_le_rdp_baseline hM α.2 (hRDP α.1 α.2) hg

/-- **$\inf_{\alpha > 1}$ randomized-adversary Balle et al. (2022) RDP reconstruction advantage
baseline bound (Section 6.1)**: for $M = |\iota| \ge 2$ under the uniform prior, if a Markov kernel
$\kappa : \iota \leadsto Y$ satisfies $(\alpha, \epsilon(\alpha))$-RDP across all $\alpha > 1$,
then every Markov decision kernel $\mathrm{adv} : Y \leadsto \iota$ satisfies
$\mathrm{Adv} \le \inf_{\alpha > 1} \mathrm{Adv}\bigl(M^{-1}, (e^{\epsilon(\alpha)} /
M)^{(\alpha - 1)/\alpha}\bigr)$. -/
theorem randAttackAdvantage_le_iInf_rdp_baseline [Nonempty ι] (hM : 2 ≤ Fintype.card ι)
    {κ : Kernel ι Y} [IsMarkovKernel κ] (ε : ℝ → ℝ)
    (hRDP : ∀ α : ℝ, 1 < α → IsRenyiDPKernel κ α (ε α))
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackAdvantage (PMF.uniformFintype ι) κ adv ≤
      ⨅ α : {α : ℝ // 1 < α},
        advantageFromSuccess (Fintype.card ι : ℝ)⁻¹
          ((Real.exp (ε α.1) / (Fintype.card ι : ℝ)) ^ ((α.1 - 1) / α.1)) := by
  have : Nonempty {α : ℝ // 1 < α} := ⟨⟨2, one_lt_two⟩⟩
  refine le_ciInf fun α ↦ ?_
  exact randAttackAdvantage_le_rdp_baseline hM α.2 (hRDP α.1 α.2) adv

end RDPBaselineBound

end Papers.arxiv_2210_13662

end
