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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.Renyi.MutualInformation

import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Formalizing Data Reconstruction, Differential Privacy, and Arimoto Information

This module formalizes the mathematical foundations of discrete data reconstruction attacks and
differential privacy from Sections 2, 3, 4, 5.2, and Appendices A.1 and B of Chuan Guo, Alexandre
Sablayrolles, and Maziar Sanjabi, *"Analyzing Privacy Leakage in Machine Learning via Multiple
Hypothesis Testing: A Lesson From Fano"* (`arXiv:2210.13662v2`), under standard Lean axioms.

## Main declarations

- **Dataset-adjoining mechanism and differential privacy (Sections 2, 3, and 4)**:
  - `datasetKernel`, `datasetKernel_apply`, `isMarkovKernel_datasetKernel`, `attrRecord`,
    `isPureDPKernel_datasetKernel`, `isRenyiDPKernel_datasetKernel`: Markov kernel
    $k \mapsto \mathcal{M}(\mathcal{D} \cup \{\mathbf{z}_k\})$ associated with a public dataset
    $\mathcal{D}$ and candidate private records $\mathbf{z}_k = (\mathbf{x}, \mathbf{u}_k)$,
    together with bridges from single-record replacement DP/RDP.
  - `IsPureDPKernel`, `IsPureDPKernel.nonneg`, `IsPureDPKernel.maxDiv_le`,
    `isPureDPKernel_iff_measure_le`, `IsPureDPKernel.mono`, `isPureDPKernel_const`,
    `IsPureDPKernel.postProcess`: pure $\epsilon$-differential privacy ($\epsilon \ge 0$) via
    max-divergence $D_\infty(\kappa(k) \Vert \kappa(l)) \le \epsilon$.
  - `IsRenyiDPKernel`, `IsRenyiDPKernel.pos_order`, `IsRenyiDPKernel.nonneg`,
    `IsRenyiDPKernel.renyiDiv_le`, `isRenyiDPKernel_one_iff_klDiv`, `IsRenyiDPKernel.mono_right`,
    `IsRenyiDPKernel.mono_order`, `IsRenyiDPKernel.to_one`, `IsPureDPKernel.isRenyiDPKernel`,
    `IsRenyiDPKernel.postProcess`: $(\alpha, \epsilon)$-Rényi differential privacy ($\alpha > 0$,
    $\epsilon \ge 0$) via order-$\alpha$ Rényi divergence
    $D_\alpha(\kappa(k) \Vert \kappa(l)) \le \epsilon$.
  - `mutualInfoReal`, `mutualInfoReal_const`, `IsMutualInfoDP`, `IsMutualInfoDP.nonneg`,
    `IsMutualInfoDP.channelMutualInfo_le`, `IsMutualInfoDP.mutualInfoReal_le`,
    `isMutualInfoDP_iff_mutualInfoReal_le`, `IsMutualInfoDP.mono`, `channelMutualInfo_comp_le`,
    `IsMutualInfoDP.postProcess`: $\epsilon$-mutual information differential privacy
    ($\epsilon$-MI-DP, $\epsilon \ge 0$) with respect to a prior sampling distribution $\mathbf{p}$
    (introduced in `sections/fano.tex:45-56` in `v2`) and its post-processing monotonicity.
- **Shannon, KL mixture, Rényi, and Arimoto information measures (Section 5.2, Appendix A.1 & B)**:
  - `smul_apply_le_comp_pmf`, `klDiv_comp_pmf_le_neg_log`, `klDiv_comp_pmf_ne_top`,
    `channelMutualInfo_eq_sum_klDiv`, `channelMutualInfo_pmf_ne_top`,
    `mutualInfoReal_eq_sum_klDiv`: unconditional finiteness and exact Kullback–Leibler mixture
    representation $I(X; Y) = \sum_x \mathbf{p}_x\,D_1(\kappa(x) \Vert \kappa \circ_m P_p)$ on
    arbitrary measurable output spaces.
  - `mutualInfoReal_eq_shannonEntropy_sub_condEntropy`, `condEntropyReal_compProd_eq`,
    `mutualInfoReal_eq_double_sum`: finite-alphabet mutual information identities
    $I(X; Y) = H(X) - H(X \mid Y)$ and Eq. 9 / Eq. 18 double-sum form.
  - `renyiEntropyReal`, `renyiEntropyReal_one`, `renyiEntropyReal_of_ne_one`,
    `renyiEntropyReal_eq_toReal_pmfRenyiEntropy`, `renyiEntropyReal_nonneg`,
    `renyiEntropyReal_le_log_card`, `renyiEntropyReal_uniformFintype`: real-valued Rényi entropy
    $H_\alpha(\mathbf{p})$ for all $\alpha > 0$ (extending continuously to Shannon entropy
    $H(\mathbf{p})$ at $\alpha = 1$).
  - `escortNorm`, `escortNorm_pos`, `escortPMF`, `escortPMF_one`, `toReal_escortPMF_apply`: the
    $\alpha$-scaled escort distribution $X_\alpha$ with $\mathbb{P}(X_\alpha = x) =
    \mathbf{p}_x^\alpha / \sum_{x'} \mathbf{p}_{x'}^\alpha$.
  - `arimotoCondEntropy`, `arimotoCondEntropy_one`, `arimotoCondEntropy_of_ne_one`,
    `arimotoCondEntropy_nonneg`, `arimotoMutualInfo`, `arimotoMutualInfo_one`,
    `arimotoMutualInfo_eq_escort`, `arimotoMutualInfo_eq_sibsonPartition`,
    `ofReal_arimotoMutualInfo_eq_sibsonMutualInfo`, `arimotoMutualInfo_eq_toReal_sibsonMutualInfo`,
    `arimotoMutualInfo_nonneg`: Arimoto–Rényi conditional entropy $H_\alpha(X \mid Y)$ (Shannon
    conditional entropy $H(X \mid Y)$ at $\alpha = 1$), Arimoto mutual information
    $I_\alpha(X; Y) = H_\alpha(X) - H_\alpha(X \mid Y)$ (Shannon mutual information $I(X; Y)$ at
    $\alpha = 1$), its escort closed-form representation, and its exact bridge to Sibson mutual
    information $I_\alpha(X_\alpha, \kappa)$ for all $\alpha > 0$.
- **Data reconstruction game, advantage, and reconstruction robustness (Section 3 & Figure 1)**:
  - `baselineSuccessProb`, `le_baselineSuccessProb`, `exists_eq_baselineSuccessProb`,
    `baselineSuccessProb_pos`, `baselineSuccessProb_le_one`,
    `baselineSuccessProb_uniformFintype`, `priorGuessSuccess_le_baselineSuccessProb`:
    baseline prior-only success rate $p^* = \max_m \mathbf{p}_m$ and its Bayes optimality among
    observation-independent guessing strategies.
  - `attackSuccessProb`, `attackErrorProb`, `attackSuccessProb_add_attackErrorProb_eq_one`,
    `attackSuccessProb_const`, `randAttackSuccessProb`, `randAttackSuccessProb_def`,
    `randAttackErrorProb`, `randAttackErrorProb_def`, `randAttackSuccessProb_deterministic`,
    `randAttackAdvantage`, `randAttackAdvantage_deterministic`: deterministic and randomized
    adversary success, error, and advantage metrics.
  - `advantageFromSuccess`, `advantageFromError`, `attackAdvantage`,
    `attackAdvantage_eq_advantageFromError`, `advantageFromError_anti`,
    `advantageFromSuccess_mono`, `attackAdvantage_le_one`,
    `attackAdvantage_nonneg_of_baseline_le`, `attackAdvantage_const_argmax_eq_zero`,
    `attackAdvantage_const_le_zero`, `attackAdvantage_const_neg_of_lt_baseline`,
    `baselineSuccessProb_pure`, `attackSuccessProb_pure_le`: normalized reconstruction advantage
    $\mathrm{Adv} = (\mathbb{P}(\hat{k} = k) - p^*) / (1 - p^*)$, constant-guess properties,
    and delta-prior properties.
  - `IsReRo`, `zeroOneLoss`, `isReRo_zeroOneLoss_iff_attackSuccessProb_le`,
    `attackAdvantage_le_of_isReRo`, `randAttackAdvantage_le_of_isReRo`,
    `isReRo_zeroOneLoss_witness`: $(\eta, \gamma)$-Reconstruction Robustness (ReRo), its sharp
    repaired equivalence to bounded reconstruction success and advantage (deterministic and
    randomized) under $0$-$1$ error loss with $0 \le \eta < 1$, and a non-degenerate witness.

## Source correspondence

- Section 2 (`sections/background.tex`):
  - Pure $\epsilon$-DP (unnumbered display): `IsPureDPKernel`, `isPureDPKernel_def`,
    `IsPureDPKernel.nonneg`, `IsPureDPKernel.maxDiv_le`, `isPureDPKernel_datasetKernel`,
    `isPureDPKernel_iff_measure_le`, `IsPureDPKernel.mono`, `isPureDPKernel_const`,
    `IsPureDPKernel.postProcess`.
  - $(\alpha, \epsilon)$-Rényi DP (unnumbered display): `IsRenyiDPKernel`, `isRenyiDPKernel_def`,
    `IsRenyiDPKernel.pos_order`, `IsRenyiDPKernel.nonneg`, `IsRenyiDPKernel.renyiDiv_le`,
    `isRenyiDPKernel_datasetKernel`, `isRenyiDPKernel_one_iff_klDiv`, `IsRenyiDPKernel.mono_right`,
    `IsRenyiDPKernel.mono_order`, `IsRenyiDPKernel.to_one`, `IsPureDPKernel.isRenyiDPKernel`,
    `IsRenyiDPKernel.postProcess`.
- Section 3 (`sections/data_reconstruction.tex`) and Figure 1
  ( in `sections/intro.tex`):
  - Data reconstruction game ($\mathcal{D}_{\mathrm{train}} = \mathcal{D} \cup \{\mathbf{z}_k\}$)
    and baseline success probability $p^* = \max_m \mathbf{p}_m$: `datasetKernel`,
    `datasetKernel_apply`, `isMarkovKernel_datasetKernel`, `attrRecord`, `baselineSuccessProb`,
    `le_baselineSuccessProb`, `exists_eq_baselineSuccessProb`, `baselineSuccessProb_pos`,
    `baselineSuccessProb_le_one`, `baselineSuccessProb_uniformFintype`,
    `priorGuessSuccess_le_baselineSuccessProb`, `attackSuccessProb`, `attackErrorProb`,
    `attackSuccessProb_add_attackErrorProb_eq_one`, `attackSuccessProb_const`,
    `randAttackSuccessProb`, `randAttackSuccessProb_def`, `randAttackErrorProb`,
    `randAttackErrorProb_def`, `randAttackSuccessProb_deterministic`, `randAttackAdvantage`,
    `randAttackAdvantage_deterministic`.
  - Reconstruction advantage (, Eq. 1) and Interpretations 3–4 (delta-prior
    and constant sub-optimal guesses, `sections/data_reconstruction.tex:25-27`):
    `advantageFromSuccess`, `advantageFromError`, `attackAdvantage`,
    `advantageFromSuccess_one_sub`, `attackAdvantage_eq_advantageFromError`,
    `advantageFromError_anti`, `advantageFromSuccess_mono`, `attackAdvantage_le_one`,
    `attackAdvantage_nonneg_of_baseline_le`, `attackAdvantage_const_argmax_eq_zero`,
    `attackAdvantage_const_le_zero`, `attackAdvantage_const_neg_of_lt_baseline`,
    `baselineSuccessProb_pure`, `attackSuccessProb_pure_le`.
  - Reconstruction robustness (, Eq. 2): `IsReRo`, `zeroOneLoss`,
    `isReRo_zeroOneLoss_iff_attackSuccessProb_le`, `attackAdvantage_le_of_isReRo`,
    `randAttackAdvantage_le_of_isReRo`, `isReRo_zeroOneLoss_witness`.
- Section 4 (`sections/fano.tex:45-56`):
  - Mutual information privacy ($\epsilon$-MI-DP; Section 4, `sections/fano.tex:45-56`):
    `mutualInfoReal`, `mutualInfoReal_const`, `IsMutualInfoDP`, `isMutualInfoDP_def`,
    `IsMutualInfoDP.nonneg`, `IsMutualInfoDP.channelMutualInfo_le`,
    `IsMutualInfoDP.mutualInfoReal_le`, `isMutualInfoDP_iff_mutualInfoReal_le`,
    `IsMutualInfoDP.mono`, `channelMutualInfo_comp_le`, `IsMutualInfoDP.postProcess`.
- Section 5.2 (`sections/bounds.tex`), Appendix A.1
  ( in `sections/appendix.tex`), and
  Appendix B:
  - Shannon mutual information (, Eq. 13;
    , Eq. 9; , Eq. 18):
    `channelMutualInfo_eq_sum_klDiv`, `channelMutualInfo_pmf_ne_top`, `mutualInfoReal_eq_sum_klDiv`,
    `mutualInfoReal_eq_shannonEntropy_sub_condEntropy`, `condEntropyReal_compProd_eq`,
    `mutualInfoReal_eq_double_sum`.
  - Rényi entropy (, Eq. 14): `renyiEntropyReal`,
    `renyiEntropyReal_one`, `renyiEntropyReal_of_ne_one`,
    `renyiEntropyReal_eq_toReal_pmfRenyiEntropy`, `renyiEntropyReal_nonneg`,
    `renyiEntropyReal_le_log_card`, `renyiEntropyReal_uniformFintype`.
  - Arimoto–Rényi conditional entropy (, Eq. 15) and Arimoto
    information (, Eq. 16): `escortNorm`, `escortPMF`, `escortPMF_one`,
    `arimotoCondEntropy`, `arimotoCondEntropy_one`, `arimotoCondEntropy_of_ne_one`,
    `arimotoCondEntropy_nonneg`, `arimotoMutualInfo`, `arimotoMutualInfo_one`,
    `arimotoMutualInfo_eq_escort`, `arimotoMutualInfo_eq_sibsonPartition`,
    `ofReal_arimotoMutualInfo_eq_sibsonMutualInfo`, `arimotoMutualInfo_eq_toReal_sibsonMutualInfo`,
    `arimotoMutualInfo_nonneg`.

## Formalization notes

See `Papers/arxiv_2210_13662/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2210_13662/Errata.lean` for the counterexample and sharp repair of the
equality-indicator and $\eta \ge 0$ hypotheses in Section 3
(`sections/data_reconstruction.tex:35-37`, `arXiv:2210.13662v2`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_13662

/-! ### Sections 2–4: Dataset-Adjoining Mechanism, Pure DP, Rényi DP, and MI-DP -/

section PrivacyDefinitions

variable {ι Z Y W X_pub U_priv : Type*}

/-- Attribute-splitting private record constructor $\mathbf{z}_k = (\mathbf{x}, \mathbf{u}_k)$
pairing known attributes $\mathbf{x}$ with candidate secret attribute $\mathbf{u}_k$. -/
def attrRecord (x : X_pub) (u : ι → U_priv) (k : ι) : X_pub × U_priv := (x, u k)
/-- Pointwise evaluation of `attrRecord`. -/
@[simp, grind =]
lemma attrRecord_apply (x : X_pub) (u : ι → U_priv) (k : ι) : attrRecord x u k = (x, u k) := by rfl
/-- If the candidate secret attributes $k \mapsto \mathbf{u}_k$ are distinct, then the paired
records $k \mapsto (\mathbf{x}, \mathbf{u}_k)$ are distinct. -/
lemma attrRecord_injective (x : X_pub) {u : ι → U_priv} (hu : Function.Injective u) :
    Function.Injective (attrRecord x u) := fun _ _ h ↦ hu (Prod.mk.inj h).2

variable [MeasurableSpace ι] [MeasurableSpace Y] [MeasurableSpace W]

/-- The **dataset-adjoining private mechanism kernel** associating each candidate index
$k \in \iota$ with the output distribution $\mathcal{M}(\mathcal{D} \cup \{\mathbf{z}_k\})$ of a
randomized learning algorithm $\mathcal{M}$ trained on the public dataset $\mathcal{D}$ adjoined
with the candidate private record $\mathbf{z}_k$. -/
noncomputable def datasetKernel [DiscreteMeasurableSpace ι] (D : Set Z) (z : ι → Z)
    (M : Set Z → Measure Y) : Kernel ι Y where
  toFun k := M (D ∪ {z k})
  measurable' := by exact Measurable.of_discrete
/-- Definitional unfolding of `datasetKernel`. -/
lemma datasetKernel_def [DiscreteMeasurableSpace ι] (D : Set Z) (z : ι → Z)
    (M : Set Z → Measure Y) :
    datasetKernel D z M = ⟨fun k ↦ M (D ∪ {z k}), by exact Measurable.of_discrete⟩ := by rfl
/-- Pointwise evaluation of `datasetKernel` at candidate index $k$ yields
$\mathcal{M}(\mathcal{D} \cup \{\mathbf{z}_k\})$. -/
@[simp, grind =]
lemma datasetKernel_apply [DiscreteMeasurableSpace ι] (D : Set Z) (z : ι → Z)
    (M : Set Z → Measure Y) (k : ι) : datasetKernel D z M k = M (D ∪ {z k}) := by rfl
/-- When the randomized learning algorithm $\mathcal{M}$ outputs a probability distribution on $Y$
for every training dataset, `datasetKernel D z M` is a Markov kernel. -/
instance isMarkovKernel_datasetKernel [DiscreteMeasurableSpace ι] (D : Set Z) (z : ι → Z)
    (M : Set Z → Measure Y) [∀ S, IsProbabilityMeasure (M S)] :
    IsMarkovKernel (datasetKernel D z M) :=
  ⟨fun k ↦ by rw [datasetKernel_apply]; infer_instance⟩
/-- **Pure $\epsilon$-differential privacy** on a family of candidate private records: a mechanism
kernel $\kappa : \iota \leadsto Y$ satisfies pure $\epsilon$-DP if $\epsilon \ge 0$ and
$D_\infty(\kappa(k) \Vert \kappa(l)) \le \epsilon$ for all candidate indices $k, l \in \iota$. -/
def IsPureDPKernel (κ : Kernel ι Y) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ k l : ι, InformationTheory.maxDiv (κ k) (κ l) ≤ ENNReal.ofReal ε
/-- Definitional unfolding of `IsPureDPKernel`. -/
lemma isPureDPKernel_def (κ : Kernel ι Y) (ε : ℝ) :
    IsPureDPKernel κ ε ↔
      0 ≤ ε ∧ ∀ k l : ι, InformationTheory.maxDiv (κ k) (κ l) ≤ ENNReal.ofReal ε := Iff.rfl
/-- Pure $\epsilon$-differential privacy requires a nonnegative privacy budget $\epsilon \ge 0$. -/
theorem IsPureDPKernel.nonneg {κ : Kernel ι Y} {ε : ℝ} (h : IsPureDPKernel κ ε) : 0 ≤ ε := h.1
/-- Pairwise max-divergence bound $D_\infty(\kappa(k) \Vert \kappa(l)) \le \epsilon$ from pure
$\epsilon$-differential privacy. -/
theorem IsPureDPKernel.maxDiv_le {κ : Kernel ι Y} {ε : ℝ} (h : IsPureDPKernel κ ε) (k l : ι) :
    InformationTheory.maxDiv (κ k) (κ l) ≤ ENNReal.ofReal ε := h.2 k l
/-- **Event-probability characterization of pure $\epsilon$-differential privacy**: for $\epsilon
\ge 0$ and a Markov kernel $\kappa$, `IsPureDPKernel κ ε` holds if and only if
$\kappa(k)(O) \le e^\epsilon \kappa(l)(O)$ for all candidate indices $k, l \in \iota$ and all
measurable subsets $O \subseteq Y$ of the model space. -/
theorem isPureDPKernel_iff_measure_le (κ : Kernel ι Y) [IsMarkovKernel κ] {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureDPKernel κ ε ↔ ∀ k l : ι, ∀ O : Set Y, MeasurableSet O →
      κ k O ≤ ENNReal.ofReal (Real.exp ε) * κ l O := by
  simp_rw [isPureDPKernel_def, InformationTheory.maxDiv_le_ofReal_iff hε, Measure.le_iff,
    _root_.smul_apply, smul_eq_mul, and_iff_right hε]
/-- Monotonicity of pure $\epsilon$-DP in the privacy parameter $\epsilon$. -/
theorem IsPureDPKernel.mono {κ : Kernel ι Y} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : IsPureDPKernel κ ε₁) : IsPureDPKernel κ ε₂ :=
  ⟨h.nonneg.trans hε, fun k l ↦ (h.maxDiv_le k l).trans (ENNReal.ofReal_le_ofReal hε)⟩
/-- Any constant $\sigma$-finite kernel satisfies pure $\epsilon$-DP for every $\epsilon \ge 0$.
-/
theorem isPureDPKernel_const (ν : Measure Y) [SigmaFinite ν] {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureDPKernel (Kernel.const ι ν) ε := ⟨hε, fun _ _ ↦ by simp⟩
/-- **Pure $\epsilon$-DP of `datasetKernel`**: if $\epsilon \ge 0$ and a randomized learning
algorithm $\mathcal{M}$ satisfies $D_\infty(\mathcal{M}(\mathcal{D} \cup \{z_1\}) \Vert
\mathcal{M}(\mathcal{D} \cup \{z_2\})) \le \epsilon$ for all single-record replacements
$z_1, z_2 \in Z$, then `datasetKernel D z M` satisfies `IsPureDPKernel (datasetKernel D z M) ε`.
-/
theorem isPureDPKernel_datasetKernel [DiscreteMeasurableSpace ι] (D : Set Z) (z : ι → Z)
    (M : Set Z → Measure Y) {ε : ℝ} (hε : 0 ≤ ε)
    (hDP : ∀ z₁ z₂ : Z,
      InformationTheory.maxDiv (M (D ∪ {z₁})) (M (D ∪ {z₂})) ≤ ENNReal.ofReal ε) :
    IsPureDPKernel (datasetKernel D z M) ε :=
  ⟨hε, fun k l ↦ hDP (z k) (z l)⟩
/-- **$(\alpha, \epsilon)$-Rényi differential privacy (RDP)** on a family of candidate private
records: a mechanism kernel $\kappa : \iota \leadsto Y$ is $(\alpha, \epsilon)$-RDP if
$\alpha > 0$, $\epsilon \ge 0$, and $D_\alpha(\kappa(k) \Vert \kappa(l)) \le \epsilon$ for all
candidate indices $k, l \in \iota$. -/
def IsRenyiDPKernel (κ : Kernel ι Y) (α ε : ℝ) : Prop :=
  0 < α ∧ 0 ≤ ε ∧
    ∀ k l : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (κ k) (κ l) ≤ ENNReal.ofReal ε
/-- Definitional unfolding of `IsRenyiDPKernel`. -/
lemma isRenyiDPKernel_def (κ : Kernel ι Y) (α ε : ℝ) :
    IsRenyiDPKernel κ α ε ↔ 0 < α ∧ 0 ≤ ε ∧ ∀ k l : ι,
      InformationTheory.renyiDiv (ENNReal.ofReal α) (κ k) (κ l) ≤ ENNReal.ofReal ε := Iff.rfl
/-- $(\alpha, \epsilon)$-Rényi differential privacy requires a positive Rényi order $\alpha > 0$.
-/
theorem IsRenyiDPKernel.pos_order {κ : Kernel ι Y} {α ε : ℝ} (h : IsRenyiDPKernel κ α ε) :
    0 < α := h.1
/-- $(\alpha, \epsilon)$-Rényi differential privacy requires a nonnegative privacy budget
$\epsilon \ge 0$. -/
theorem IsRenyiDPKernel.nonneg {κ : Kernel ι Y} {α ε : ℝ} (h : IsRenyiDPKernel κ α ε) :
    0 ≤ ε := h.2.1
/-- Pairwise Rényi divergence bound $D_\alpha(\kappa(k) \Vert \kappa(l)) \le \epsilon$ from
$(\alpha, \epsilon)$-Rényi differential privacy. -/
theorem IsRenyiDPKernel.renyiDiv_le {κ : Kernel ι Y} {α ε : ℝ} (h : IsRenyiDPKernel κ α ε)
    (k l : ι) : InformationTheory.renyiDiv (ENNReal.ofReal α) (κ k) (κ l) ≤ ENNReal.ofReal ε :=
  h.2.2 k l
/-- **$(\alpha, \epsilon)$-RDP of `datasetKernel`**: if $\alpha > 0$, $\epsilon \ge 0$, and a
randomized learning algorithm $\mathcal{M}$ satisfies
$D_\alpha(\mathcal{M}(\mathcal{D} \cup \{z_1\}) \Vert \mathcal{M}(\mathcal{D} \cup \{z_2\})) \le
\epsilon$ for all single-record replacements $z_1, z_2 \in Z$, then `datasetKernel D z M`
satisfies `IsRenyiDPKernel (datasetKernel D z M) α ε`. -/
theorem isRenyiDPKernel_datasetKernel [DiscreteMeasurableSpace ι] (D : Set Z) (z : ι → Z)
    (M : Set Z → Measure Y) {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (hRDP : ∀ z₁ z₂ : Z, InformationTheory.renyiDiv (ENNReal.ofReal α)
      (M (D ∪ {z₁})) (M (D ∪ {z₂})) ≤ ENNReal.ofReal ε) :
    IsRenyiDPKernel (datasetKernel D z M) α ε :=
  ⟨hα, hε, fun k l ↦ hRDP (z k) (z l)⟩
/-- At order $\alpha = 1$, $(1, \epsilon)$-Rényi differential privacy coincides with
$\epsilon \ge 0$ and pairwise Kullback–Leibler divergence bounded by $\epsilon$. -/
theorem isRenyiDPKernel_one_iff_klDiv (κ : Kernel ι Y) (ε : ℝ) :
    IsRenyiDPKernel κ 1 ε ↔
      0 ≤ ε ∧ ∀ k l : ι, InformationTheory.klDiv (κ k) (κ l) ≤ ENNReal.ofReal ε := by
  simp [isRenyiDPKernel_def, zero_lt_one]
/-- Monotonicity of $(\alpha, \epsilon)$-Rényi differential privacy in the privacy budget
$\epsilon$. -/
theorem IsRenyiDPKernel.mono_right {κ : Kernel ι Y} {α ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : IsRenyiDPKernel κ α ε₁) : IsRenyiDPKernel κ α ε₂ :=
  ⟨h.pos_order, h.nonneg.trans hε, fun k l ↦
    (h.renyiDiv_le k l).trans (ENNReal.ofReal_le_ofReal hε)⟩
/-- **Order monotonicity of Rényi differential privacy**: if a Markov kernel $\kappa$ is
$(\alpha_2, \epsilon)$-RDP and $0 < \alpha_1 \le \alpha_2$, then $\kappa$ is
$(\alpha_1, \epsilon)$-RDP. -/
theorem IsRenyiDPKernel.mono_order {κ : Kernel ι Y} [IsMarkovKernel κ] {α₁ α₂ ε : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (h : IsRenyiDPKernel κ α₂ ε) :
    IsRenyiDPKernel κ α₁ ε :=
  ⟨hα₁, h.nonneg, fun k l ↦
    (InformationTheory.renyiDiv_mono
      ((ENNReal.ofReal_le_ofReal_iff (hα₁.le.trans hα)).2 hα)).trans (h.renyiDiv_le k l)⟩
/-- Any $(\alpha, \epsilon)$-RDP Markov kernel with $\alpha \ge 1$ is $(1, \epsilon)$-RDP. -/
theorem IsRenyiDPKernel.to_one {κ : Kernel ι Y} [IsMarkovKernel κ] {α ε : ℝ}
    (hα : 1 ≤ α) (h : IsRenyiDPKernel κ α ε) : IsRenyiDPKernel κ 1 ε :=
  h.mono_order zero_lt_one hα
/-- Pure $\epsilon$-differential privacy implies $(\alpha, \epsilon)$-Rényi differential privacy at
every positive real order $\alpha > 0$. -/
theorem IsPureDPKernel.isRenyiDPKernel {κ : Kernel ι Y} [IsMarkovKernel κ] {ε : ℝ}
    (h : IsPureDPKernel κ ε) {α : ℝ} (hα : 0 < α) : IsRenyiDPKernel κ α ε :=
  ⟨hα, h.nonneg, fun k l ↦ by
    calc InformationTheory.renyiDiv (ENNReal.ofReal α) (κ k) (κ l)
        ≤ InformationTheory.renyiDiv ∞ (κ k) (κ l) := InformationTheory.renyiDiv_mono le_top
      _ = InformationTheory.maxDiv (κ k) (κ l) := InformationTheory.renyiDiv_top _ _
      _ ≤ ENNReal.ofReal ε := h.maxDiv_le k l⟩
/-- **Post-processing invariance of $(\alpha, \epsilon)$-Rényi differential privacy**: composing an
$(\alpha, \epsilon)$-RDP Markov kernel $\kappa : \iota \leadsto Y$ with any post-processing Markov
kernel $\eta : Y \leadsto W$ preserves $(\alpha, \epsilon)$-RDP. -/
theorem IsRenyiDPKernel.postProcess {κ : Kernel ι Y} [IsMarkovKernel κ]
    (η : Kernel Y W) [IsMarkovKernel η] {α ε : ℝ} (h : IsRenyiDPKernel κ α ε) :
    IsRenyiDPKernel (η ∘ₖ κ) α ε :=
  ⟨h.pos_order, h.nonneg, fun k l ↦ by
    rw [Kernel.comp_apply, Kernel.comp_apply]
    exact (InformationTheory.renyiDiv_comp_right_le (ENNReal.ofReal α) η).trans
      (h.renyiDiv_le k l)⟩
/-- **Post-processing invariance of pure $\epsilon$-differential privacy**: composing an
$\epsilon$-DP Markov kernel $\kappa : \iota \leadsto Y$ with any post-processing Markov kernel
$\eta : Y \leadsto W$ preserves $\epsilon$-DP. -/
theorem IsPureDPKernel.postProcess {κ : Kernel ι Y} [IsMarkovKernel κ]
    (η : Kernel Y W) [IsMarkovKernel η] {ε : ℝ} (h : IsPureDPKernel κ ε) :
    IsPureDPKernel (η ∘ₖ κ) ε :=
  ⟨h.nonneg, fun k l ↦ by
    rw [Kernel.comp_apply, Kernel.comp_apply, ← InformationTheory.renyiDiv_top]
    exact (InformationTheory.renyiDiv_comp_right_le ∞ η).trans (by simpa using h.maxDiv_le k l)⟩
/-- Real-valued Shannon mutual information $I(X; Y) = (I(P_p, \kappa))_{\mathbb{R}}$ between a
categorical input distribution $p : \mathrm{PMF}\,\iota$ and the output of a mechanism kernel
$\kappa : \iota \leadsto Y$. -/
noncomputable def mutualInfoReal (p : PMF ι) (κ : Kernel ι Y) : ℝ :=
  (InformationTheory.channelMutualInfo p.toMeasure κ).toReal
/-- Definitional unfolding of `mutualInfoReal`. -/
lemma mutualInfoReal_def (p : PMF ι) (κ : Kernel ι Y) :
    mutualInfoReal p κ = (InformationTheory.channelMutualInfo p.toMeasure κ).toReal := by rfl
/-- Real-valued channel mutual information `mutualInfoReal p κ` is always nonnegative. -/
theorem mutualInfoReal_nonneg (p : PMF ι) (κ : Kernel ι Y) : 0 ≤ mutualInfoReal p κ :=
  ENNReal.toReal_nonneg
/-- **Independence vanishes mutual information**: if the mechanism output is independent of $X$
(a constant probability kernel `Kernel.const ι ν`), then $I(X; Y) = 0$. -/
@[simp]
theorem mutualInfoReal_const (p : PMF ι) (ν : Measure Y) [IsProbabilityMeasure ν] :
    mutualInfoReal p (Kernel.const ι ν) = 0 := by
  rw [mutualInfoReal_def, InformationTheory.channelMutualInfo_eq_klDiv_compProd_prod,
    ← Measure.snd_compProd, Measure.compProd_const, Measure.snd_prod,
    InformationTheory.klDiv_self, ENNReal.toReal_zero]
/-- **$\epsilon$-Mutual Information Differential Privacy ($\epsilon$-MI-DP)**: a mechanism kernel
$\kappa : \iota \leadsto Y$ satisfies $\epsilon$-MI-DP with respect to a prior sampling distribution
$p : \mathrm{PMF}\,\iota$ if $\epsilon \ge 0$ and the mutual information $I(X; Y) = I(P_p, \kappa)$
is at most $\epsilon$. -/
def IsMutualInfoDP (κ : Kernel ι Y) (p : PMF ι) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ InformationTheory.channelMutualInfo p.toMeasure κ ≤ ENNReal.ofReal ε
/-- Definitional unfolding of `IsMutualInfoDP`. -/
lemma isMutualInfoDP_def (κ : Kernel ι Y) (p : PMF ι) (ε : ℝ) :
    IsMutualInfoDP κ p ε ↔
      0 ≤ ε ∧ InformationTheory.channelMutualInfo p.toMeasure κ ≤ ENNReal.ofReal ε := Iff.rfl
/-- $\epsilon$-MI-DP requires a nonnegative privacy budget $\epsilon \ge 0$. -/
theorem IsMutualInfoDP.nonneg {κ : Kernel ι Y} {p : PMF ι} {ε : ℝ} (h : IsMutualInfoDP κ p ε) :
    0 ≤ ε := h.1
/-- Extended channel mutual information bound $I(P_p, \kappa) \le \epsilon$ from $\epsilon$-MI-DP.
-/
theorem IsMutualInfoDP.channelMutualInfo_le {κ : Kernel ι Y} {p : PMF ι} {ε : ℝ}
    (h : IsMutualInfoDP κ p ε) :
    InformationTheory.channelMutualInfo p.toMeasure κ ≤ ENNReal.ofReal ε := h.2
/-- If $\kappa$ satisfies $\epsilon$-MI-DP with respect to $p$, then the real-valued mutual
information `mutualInfoReal p κ` is at most $\epsilon$. -/
theorem IsMutualInfoDP.mutualInfoReal_le {κ : Kernel ι Y} {p : PMF ι} {ε : ℝ}
    (h : IsMutualInfoDP κ p ε) : mutualInfoReal p κ ≤ ε := by
  rw [mutualInfoReal_def, ← ENNReal.toReal_ofReal h.nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h.channelMutualInfo_le
/-- When the extended channel mutual information $I(P_p, \kappa)$ is finite and $\epsilon \ge 0$,
$\epsilon$-MI-DP is equivalent to `mutualInfoReal p κ ≤ ε`. -/
theorem isMutualInfoDP_iff_mutualInfoReal_le {κ : Kernel ι Y} {p : PMF ι} {ε : ℝ}
    (hfin : InformationTheory.channelMutualInfo p.toMeasure κ ≠ ∞) (hε : 0 ≤ ε) :
    IsMutualInfoDP κ p ε ↔ mutualInfoReal p κ ≤ ε := by
  rw [isMutualInfoDP_def, mutualInfoReal_def, ← ENNReal.le_ofReal_iff_toReal_le hfin hε,
    and_iff_right hε]
/-- Monotonicity of $\epsilon$-MI-DP in the privacy parameter $\epsilon$. -/
theorem IsMutualInfoDP.mono {κ : Kernel ι Y} {p : PMF ι} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (h : IsMutualInfoDP κ p ε₁) : IsMutualInfoDP κ p ε₂ :=
  ⟨h.nonneg.trans hε, h.channelMutualInfo_le.trans (ENNReal.ofReal_le_ofReal hε)⟩
/-- **Data processing inequality for Markov channel mutual information**: post-processing a Markov
kernel $\kappa : \iota \leadsto Y$ by a Markov kernel $\eta : Y \leadsto W$ cannot increase channel
mutual information $I(P_p, \eta \circ_k \kappa) \le I(P_p, \kappa)$. -/
theorem channelMutualInfo_comp_le (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (η : Kernel Y W) [IsMarkovKernel η] :
    InformationTheory.channelMutualInfo p.toMeasure (η ∘ₖ κ) ≤
      InformationTheory.channelMutualInfo p.toMeasure κ := by
  rw [InformationTheory.channelMutualInfo_eq_klDiv_compProd_prod,
    InformationTheory.channelMutualInfo_eq_klDiv_compProd_prod,
    ← Measure.parallelComp_comp_compProd, ← Measure.comp_assoc, Measure.prod_comp_right,
    ← InformationTheory.renyiDiv_one, ← InformationTheory.renyiDiv_one]
  exact InformationTheory.renyiDiv_comp_right_le 1 (Kernel.id ∥ₖ η)
/-- **Post-processing invariance of $\epsilon$-MI-DP**: if $\kappa : \iota \leadsto Y$ is
$\epsilon$-MI-DP with respect to $p$, then for any post-processing Markov kernel
$\eta : Y \leadsto W$, the composed mechanism $\eta \circ_k \kappa$ is $\epsilon$-MI-DP with respect
to $p$. -/
theorem IsMutualInfoDP.postProcess {κ : Kernel ι Y} [IsMarkovKernel κ]
    (η : Kernel Y W) [IsMarkovKernel η] {p : PMF ι} {ε : ℝ}
    (h : IsMutualInfoDP κ p ε) : IsMutualInfoDP (η ∘ₖ κ) p ε :=
  ⟨h.nonneg, (channelMutualInfo_comp_le p κ η).trans h.channelMutualInfo_le⟩

end PrivacyDefinitions

/-! ### Section 5.2, Appendix A.1 & B: Shannon, KL Mixture, Rényi, and Arimoto Measures -/

section InformationMeasures

variable {ι Y : Type*}

/-- Each mixture component $p(x) \cdot \kappa(x)$ is dominated by the marginal output distribution
$\kappa \circ_m P_p$. -/
theorem smul_apply_le_comp_pmf [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] (p : PMF ι) (κ : Kernel ι Y) (x : ι) :
    p x • κ x ≤ κ ∘ₘ p.toMeasure := by
  cases nonempty_fintype ι
  rw [Measure.le_iff]
  intro A hA
  rw [_root_.smul_apply, smul_eq_mul, Measure.bind_apply hA κ.aemeasurable, lintegral_fintype]
  refine (le_of_eq ?_).trans
    (Finset.single_le_sum (f := fun z : ι ↦ κ z A * p.toMeasure {z})
      (fun _ _ ↦ zero_le) (Finset.mem_univ x))
  rw [p.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]
/-- For every candidate index $x \in \iota$ with $p(x) \ne 0$ and any Markov kernel $\kappa$,
the Kullback–Leibler divergence from $\kappa(x)$ to the mixture output distribution
$\kappa \circ_m P_p$ is bounded above by $-\log p(x)$. -/
theorem klDiv_comp_pmf_le_neg_log [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    {x : ι} (hx : p x ≠ 0) :
    InformationTheory.klDiv (κ x) (κ ∘ₘ p.toMeasure) ≤
      ENNReal.ofReal (-Real.log (p x).toReal) := by
  let c : ℝ≥0 := (p x).toNNReal
  have hc : 0 < c := ENNReal.toNNReal_pos hx (p.apply_ne_top x)
  have hcoe : (c : ℝ≥0∞) = p x := ENNReal.coe_toNNReal (p.apply_ne_top x)
  have hc_real : (c : ℝ) = (p x).toReal := by rfl
  have hdom := InformationTheory.klDiv_le_of_smul_le_right (Q := κ x) hc
    (hcoe ▸ smul_apply_le_comp_pmf p κ x)
  simpa [hc_real] using hdom
/-- For every candidate index $x \in \iota$ in the support of $p$ and any Markov kernel $\kappa$,
the Kullback–Leibler divergence $D_1(\kappa(x) \Vert \kappa \circ_m P_p)$ is finite. -/
theorem klDiv_comp_pmf_ne_top [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] {x : ι}
    (hx : p x ≠ 0) : InformationTheory.klDiv (κ x) (κ ∘ₘ p.toMeasure) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_comp_pmf_le_neg_log p κ hx)
/-- **Kullback–Leibler mixture representation of channel mutual information** in `ℝ≥0∞`:
$I(P_p, \kappa) = \sum_{x \in \iota} p(x)\,D_1(\kappa(x) \Vert \kappa \circ_m P_p)$. -/
theorem channelMutualInfo_eq_sum_klDiv [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    InformationTheory.channelMutualInfo p.toMeasure κ =
      ∑ x : ι, p x * InformationTheory.klDiv (κ x) (κ ∘ₘ p.toMeasure) := by
  rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [p.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]
/-- On any measurable output space $Y$, the channel mutual information $I(P_p, \kappa)$ between a
finite categorical input distribution $p : \mathrm{PMF}\,\iota$ and a Markov kernel
$\kappa : \iota \leadsto Y$ is always finite. -/
theorem channelMutualInfo_pmf_ne_top [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    InformationTheory.channelMutualInfo p.toMeasure κ ≠ ∞ := by
  cases nonempty_fintype ι
  rw [channelMutualInfo_eq_sum_klDiv]
  refine (ENNReal.sum_lt_top.2 fun x _ ↦ ?_).ne
  rcases eq_or_ne (p x) 0 with hx | hx
  · simp [hx]
  · exact ENNReal.mul_lt_top (p.apply_lt_top x) (klDiv_comp_pmf_ne_top p κ hx).lt_top
/-- **Real-valued Kullback–Leibler mixture representation of mutual information**: for any finite
candidate space $\iota$, arbitrary measurable output space $Y$, prior $p : \mathrm{PMF}\,\iota$, and
Markov kernel $\kappa : \iota \leadsto Y$,
$I(X; Y) = \sum_{x \in \iota} \mathbf{p}_x\,D_1(\kappa(x) \Vert \kappa \circ_m P_p)$. -/
theorem mutualInfoReal_eq_sum_klDiv [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    mutualInfoReal p κ =
      ∑ x : ι, (p x).toReal *
        (InformationTheory.klDiv (κ x) (κ ∘ₘ p.toMeasure)).toReal := by
  rw [mutualInfoReal_def, channelMutualInfo_eq_sum_klDiv,
    ENNReal.toReal_sum fun x _ ↦ by
      rcases eq_or_ne (p x) 0 with hx | hx
      · simp [hx]
      · exact ENNReal.mul_ne_top (p.apply_ne_top x) (klDiv_comp_pmf_ne_top p κ hx)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul
/-- **Shannon entropy-reduction identity for mutual information**: on finite discrete input and
output spaces, $I(X; Y) = H(X) - H(X \mid Y)$. -/
theorem mutualInfoReal_eq_shannonEntropy_sub_condEntropy [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    mutualInfoReal p κ = InformationTheory.pmfShannonEntropyReal p -
      InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ) := by
  rw [mutualInfoReal_def, InformationTheory.channelMutualInfo_def,
    InformationTheory.toReal_mutualInfo_eq (p.toMeasure ⊗ₘ κ),
    InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal (p.toMeasure ⊗ₘ κ),
    Measure.fst_compProd, InformationTheory.shannonEntropyReal_toMeasure]; ring
/-- Conditional Shannon entropy $H(X \mid Y)$ of the joint law $P_p \otimes_m \kappa$ equals
$H(X) - I(X; Y)$. -/
theorem condEntropyReal_compProd_eq [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ) =
      InformationTheory.pmfShannonEntropyReal p - mutualInfoReal p κ := by
  linarith [mutualInfoReal_eq_shannonEntropy_sub_condEntropy p κ]
/-- **Double-sum mutual information identity (Eq. 9 / Eq. 18)**: on finite discrete input and
output spaces,
$I(X; Y) = \sum_{x \in \iota} \sum_{y \in Y} \mathbb{P}(X = x, Y = y)
\log \frac{\mathbb{P}(X = x, Y = y)}{\mathbb{P}(X = x)\,\mathbb{P}(Y = y)}$. -/
theorem mutualInfoReal_eq_double_sum [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    mutualInfoReal p κ =
      ∑ x : ι, ∑ y : Y,
        (p.toMeasure ⊗ₘ κ).real {(x, y)} *
          Real.log ((p.toMeasure ⊗ₘ κ).real {(x, y)} /
            ((p x).toReal * (p.toMeasure ⊗ₘ κ).snd.real {y})) := by
  set ρ := p.toMeasure ⊗ₘ κ
  have hjoint : ∀ x : ι, ∀ y : Y, ρ.real {(x, y)} = (p x).toReal * (κ x {y}).toReal := fun x y ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
      ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
      Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    simp [p.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]
  have hsum_y : ∀ x : ι, ∑ y : Y, ρ.real {(x, y)} = (p x).toReal := fun x ↦ by
    simp_rw [hjoint, ← Finset.mul_sum]
    have hκ : ∑ y : Y, (κ x {y}).toReal = 1 := by
      have h1 : ∑ y : Y, κ x {y} = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
      rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top (κ x) _, h1, ENNReal.toReal_one]
    rw [hκ, mul_one]
  rw [mutualInfoReal_eq_shannonEntropy_sub_condEntropy,
    InformationTheory.pmfShannonEntropyReal_def, InformationTheory.condEntropyReal_def,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpx_ent : Real.negMulLog (p x).toReal =
      ∑ y : Y, ρ.real {(x, y)} * (-Real.log (p x).toReal) := by
    rw [Real.negMulLog, ← Finset.sum_mul, hsum_y x]; ring
  rw [hpx_ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases (measureReal_nonneg (μ := ρ) (s := {(x, y)})).eq_or_lt with h0 | hpos
  · change ρ.real {(x, y)} * -Real.log (p x).toReal -
      ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) = _
    simp [← h0]
  · have hpx_pos : 0 < (p x).toReal := by
      rw [hjoint] at hpos
      exact pos_of_mul_pos_left hpos ENNReal.toReal_nonneg
    have hsnd_pos : 0 < ρ.snd.real {y} := by
      have hle : ρ.real {(x, y)} ≤ ρ.snd.real {y} := by
        rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton y)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (by simp))
      exact hpos.trans_le hle
    have hdiv1 : Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) =
        Real.log (ρ.snd.real {y}) - Real.log (ρ.real {(x, y)}) :=
      Real.log_div hsnd_pos.ne' hpos.ne'
    have hdiv2 : Real.log (ρ.real {(x, y)} / ((p x).toReal * ρ.snd.real {y})) =
        Real.log (ρ.real {(x, y)}) - (Real.log (p x).toReal + Real.log (ρ.snd.real {y})) := by
      rw [Real.log_div hpos.ne' (mul_pos hpx_pos hsnd_pos).ne',
        Real.log_mul hpx_pos.ne' hsnd_pos.ne']
    rw [hdiv1, hdiv2]; ring

section RenyiEntropyAndEscort

variable [Fintype ι]

/-- Real-valued discrete Rényi entropy of order $\alpha$, continuously extended at $\alpha = 1$ to
Shannon entropy $H(\mathbf{p})$:
$H_\alpha(\mathbf{p}) = \frac{1}{1-\alpha} \log \sum_{x \in \iota} \mathbf{p}_x^\alpha$ for
$\alpha \ne 1$, and $H_1(\mathbf{p}) = H(\mathbf{p})$. -/
noncomputable def renyiEntropyReal (α : ℝ) (p : PMF ι) : ℝ :=
  if α = 1 then InformationTheory.pmfShannonEntropyReal p
  else (1 - α)⁻¹ * Real.log (∑ x : ι, (p x).toReal ^ α)
/-- Definitional unfolding of `renyiEntropyReal`. -/
lemma renyiEntropyReal_def (α : ℝ) (p : PMF ι) :
    renyiEntropyReal α p =
      if α = 1 then InformationTheory.pmfShannonEntropyReal p
      else (1 - α)⁻¹ * Real.log (∑ x : ι, (p x).toReal ^ α) := by rfl
/-- At order $\alpha = 1$, `renyiEntropyReal 1 p` reduces to the Shannon entropy
`InformationTheory.pmfShannonEntropyReal p`. -/
@[simp, grind =]
theorem renyiEntropyReal_one (p : PMF ι) :
    renyiEntropyReal 1 p = InformationTheory.pmfShannonEntropyReal p := by
  simp [renyiEntropyReal_def]
/-- For $\alpha \ne 1$, `renyiEntropyReal α p` is given by $\frac{1}{1-\alpha} \log \sum_x
\mathbf{p}_x^\alpha$. -/
theorem renyiEntropyReal_of_ne_one {α : ℝ} (hα : α ≠ 1) (p : PMF ι) :
    renyiEntropyReal α p = (1 - α)⁻¹ * Real.log (∑ x : ι, (p x).toReal ^ α) := by
  simp [renyiEntropyReal_def, hα]
/-- Normalization constant $Z_\alpha(\mathbf{p}) = \sum_{x \in \iota} \mathbf{p}_x^\alpha$ of the
$\alpha$-scaled escort distribution $X_\alpha$. -/
noncomputable def escortNorm (α : ℝ) (p : PMF ι) : ℝ := ∑ x : ι, (p x).toReal ^ α
/-- Definitional unfolding of `escortNorm`. -/
lemma escortNorm_def (α : ℝ) (p : PMF ι) : escortNorm α p = ∑ x : ι, (p x).toReal ^ α := by rfl
/-- Strict positivity of the escort normalization constant $\sum_{x \in \iota} \mathbf{p}_x^\alpha$
for all $\alpha > 0$. -/
theorem escortNorm_pos {α : ℝ} (hα : 0 < α) (p : PMF ι) : 0 < escortNorm α p := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hpa : 0 < (p a).toReal := ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a)
  have hpow : 0 < (p a).toReal ^ α := by
    simpa [Real.zero_rpow hα.ne'] using Real.rpow_lt_rpow le_rfl hpa hα
  exact hpow.trans_le (Finset.single_le_sum
    (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α) (Finset.mem_univ a))
/-- Nonnegativity of real-valued Rényi entropy $H_\alpha(\mathbf{p}) \ge 0$ for all $\alpha > 0$.
-/
theorem renyiEntropyReal_nonneg {α : ℝ} (hα : 0 < α) (p : PMF ι) : 0 ≤ renyiEntropyReal α p := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [renyiEntropyReal_of_ne_one hlt.ne]
    have hge1 : 1 ≤ ∑ x : ι, (p x).toReal ^ α := by
      rw [← p.sum_toReal_eq_one]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rcases eq_or_ne (p x).toReal 0 with hpx | hpx
      · simp [hpx, Real.zero_rpow hα.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx))
          (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)) hlt.le
    exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hlt.le)) (Real.log_nonneg hge1)
  · rw [renyiEntropyReal_one]
    exact InformationTheory.pmfShannonEntropyReal_nonneg p
  · rw [renyiEntropyReal_of_ne_one hgt.ne']
    have hle1 : ∑ x : ι, (p x).toReal ^ α ≤ 1 := by
      rw [← p.sum_toReal_eq_one]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rcases eq_or_ne (p x).toReal 0 with hpx | hpx
      · simp [hpx, Real.zero_rpow hα.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx))
          (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)) hgt.le
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hgt.le))
      (Real.log_nonpos (escortNorm_pos hα p).le hle1)
/-- Bridge from `renyiEntropyReal` to `InformationTheory.pmfRenyiEntropy` in `ℝ≥0∞` for all
$\alpha > 0$. -/
theorem ofReal_renyiEntropyReal_eq_pmfRenyiEntropy {α : ℝ} (hα : 0 < α) (p : PMF ι) :
    ENNReal.ofReal (renyiEntropyReal α p) =
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) p := by
  by_cases hα1 : α = 1
  · subst hα1
    rw [renyiEntropyReal_one, ENNReal.ofReal_one, InformationTheory.pmfRenyiEntropy_one,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  · have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
      hα1 (by simpa [hα.le] using congrArg ENNReal.toReal h)
    rw [InformationTheory.pmfRenyiEntropy_fintype (ENNReal.ofReal_pos.2 hα).ne' h1
      ENNReal.ofReal_ne_top p, ENNReal.toReal_ofReal hα.le, renyiEntropyReal_of_ne_one hα1]
/-- For all $\alpha > 0$, `renyiEntropyReal α p` equals the real value of
`InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) p`. -/
theorem renyiEntropyReal_eq_toReal_pmfRenyiEntropy {α : ℝ} (hα : 0 < α) (p : PMF ι) :
    renyiEntropyReal α p =
      (InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) p).toReal := by
  rw [← ofReal_renyiEntropyReal_eq_pmfRenyiEntropy hα p,
    ENNReal.toReal_ofReal (renyiEntropyReal_nonneg hα p)]
/-- Finite-alphabet uniform upper bound $H_\alpha(\mathbf{p}) \le \log |\iota|$ for all $\alpha >
0$. -/
theorem renyiEntropyReal_le_log_card {α : ℝ} (hα : 0 < α) (p : PMF ι) :
    renyiEntropyReal α p ≤ Real.log (Fintype.card ι) := by
  have _ : Nonempty ι := p.support_nonempty.nonempty
  have hlog : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  refine (ENNReal.ofReal_le_ofReal_iff hlog).1 ?_
  rw [ofReal_renyiEntropyReal_eq_pmfRenyiEntropy hα p]
  exact InformationTheory.pmfRenyiEntropy_le_log_card (ENNReal.ofReal α) p
/-- For the uniform distribution on a finite nonempty type $\iota$, Rényi entropy of any order
$\alpha > 0$ equals $\log |\iota|$. -/
theorem renyiEntropyReal_uniformFintype [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    renyiEntropyReal α (PMF.uniformFintype ι) = Real.log (Fintype.card ι) := by
  have hlog : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  rw [renyiEntropyReal_eq_toReal_pmfRenyiEntropy hα,
    InformationTheory.pmfRenyiEntropy_of_apply_eq_inv_card (ENNReal.ofReal α)
      (fun x ↦ PMF.uniformFintype_apply x), ENNReal.toReal_ofReal hlog]
/-- Real-valued Rényi entropy of a Dirac point mass `PMF.pure a` vanishes for all $\alpha > 0$. -/
@[simp, grind =]
theorem renyiEntropyReal_pure {α : ℝ} (hα : 0 < α) (a : ι) :
    renyiEntropyReal α (PMF.pure a) = 0 := by
  by_cases hα1 : α = 1
  · subst hα1
    rw [renyiEntropyReal_one, InformationTheory.pmfShannonEntropyReal_pure]
  · rw [renyiEntropyReal_of_ne_one hα1, Finset.sum_eq_single a
      (fun x _ hxa ↦ by simp [PMF.pure_apply, hxa, Real.zero_rpow hα.ne'])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp [PMF.pure_apply]
/-- The **$\alpha$-scaled escort distribution** $X_\alpha$ of a probability mass function
$\mathbf{p}$ for $\alpha > 0$, defined by
$\mathbb{P}(X_\alpha = x) = \mathbf{p}_x^\alpha / \sum_{x' \in \iota} \mathbf{p}_{x'}^\alpha$. -/
noncomputable def escortPMF (α : ℝ) (hα : 0 < α) (p : PMF ι) : PMF ι :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal ((p x).toReal ^ α / escortNorm α p)) (by
    have hZ : 0 < escortNorm α p := escortNorm_pos hα p
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α) hZ.le,
      ← Finset.sum_div, ← escortNorm_def, div_self hZ.ne', ENNReal.ofReal_one])
/-- Pointwise evaluation of `escortPMF` in `ℝ≥0∞`. -/
@[grind =]
lemma escortPMF_apply (α : ℝ) (hα : 0 < α) (p : PMF ι) (x : ι) :
    escortPMF α hα p x = ENNReal.ofReal ((p x).toReal ^ α / escortNorm α p) := by rfl
/-- Real-valued pointwise evaluation of `escortPMF`:
$(X_\alpha(x))_{\mathbb{R}} = \mathbf{p}_x^\alpha / \sum_{x'} \mathbf{p}_{x'}^\alpha$. -/
@[simp, grind =]
lemma toReal_escortPMF_apply (α : ℝ) (hα : 0 < α) (p : PMF ι) (x : ι) :
    (escortPMF α hα p x).toReal = (p x).toReal ^ α / escortNorm α p := by
  rw [escortPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α) (escortNorm_pos hα p).le)]
/-- At order $\alpha = 1$, the escort distribution `escortPMF 1 zero_lt_one p` coincides with $p$.
-/
@[simp, grind =]
theorem escortPMF_one (p : PMF ι) : escortPMF 1 zero_lt_one p = p := by
  have hZ : escortNorm 1 p = 1 := by simp [escortNorm_def, p.sum_toReal_eq_one]
  ext x
  rw [escortPMF_apply, hZ, Real.rpow_one, div_one, ENNReal.ofReal_toReal (p.apply_ne_top x)]
private lemma rpow_sum_rpow_le_sum {α : ℝ} (hα : 1 ≤ α) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x : ι, f x ^ α) ^ α⁻¹ ≤ ∑ x : ι, f x := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  set S : ℝ := ∑ x : ι, f x
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ hf x
  have hsum_le : ∑ x : ι, f x ^ α ≤ S ^ α := by
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · have hf0 : ∀ x, f x = 0 := fun x ↦ le_antisymm
        ((Finset.single_le_sum (fun z _ ↦ hf z) (Finset.mem_univ x)).trans_eq hS0.symm) (hf x)
      simp [← hS0, hf0, Real.zero_rpow hα0.ne']
    · calc ∑ x : ι, f x ^ α
          ≤ ∑ x : ι, S ^ (α - 1) * f x := Finset.sum_le_sum fun x _ ↦ by
            rcases (hf x).eq_or_lt with hfx0 | hfx_pos
            · simp [← hfx0, Real.zero_rpow hα0.ne']
            · have hle : f x ≤ S := Finset.single_le_sum (fun z _ ↦ hf z) (Finset.mem_univ x)
              calc f x ^ α = f x ^ (α - 1) * f x := by
                    nth_rw 1 [show α = α - 1 + 1 by ring]; rw [Real.rpow_add hfx_pos, Real.rpow_one]
                _ ≤ S ^ (α - 1) * f x := mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hfx_pos.le hle (sub_nonneg.2 hα)) hfx_pos.le
        _ = S ^ (α - 1) * S := by rw [← Finset.mul_sum]
        _ = S ^ α := by nth_rw 2 [← Real.rpow_one S]; rw [← Real.rpow_add hS_pos, sub_add_cancel]
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hf x) α)
    hsum_le (inv_nonneg.2 hα0.le)).trans_eq
    (by rw [← Real.rpow_mul hS_nn, mul_inv_cancel₀ hα0.ne', Real.rpow_one])
private lemma sum_le_rpow_sum_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x : ι, f x ≤ (∑ x : ι, f x ^ α) ^ α⁻¹ := by
  have h := rpow_sum_rpow_le_sum ((one_le_inv₀ hα0).2 hα1) (fun x ↦ f x ^ α)
    (fun x ↦ Real.rpow_nonneg (hf x) α)
  have hpoint : ∀ x : ι, (f x ^ α) ^ α⁻¹ = f x := fun x ↦ by
    rw [← Real.rpow_mul (hf x), mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  simp_rw [inv_inv, hpoint] at h
  have hsum_nn : 0 ≤ ∑ x : ι, f x := Finset.sum_nonneg fun x _ ↦ hf x
  calc ∑ x : ι, f x = ((∑ x : ι, f x) ^ α) ^ α⁻¹ := by
        rw [← Real.rpow_mul hsum_nn, mul_inv_cancel₀ hα0.ne', Real.rpow_one]
    _ ≤ (∑ x : ι, f x ^ α) ^ α⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn α) h (inv_nonneg.2 hα0.le)
private lemma weighted_sum_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (q : PMF ι)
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

end RenyiEntropyAndEscort

section ArimotoMeasures

variable [Fintype ι] [MeasurableSpace ι] [Fintype Y] [MeasurableSpace Y]

/-- **Arimoto–Rényi conditional entropy** of order $\alpha$, continuously extended at $\alpha = 1$
to Shannon conditional entropy $H(X \mid Y)$:
$H_\alpha(X \mid Y) = \frac{\alpha}{1-\alpha} \log \sum_{y \in Y}
\bigl(\sum_{x \in \iota} (\mathbf{p}_x \kappa(x, \{y\}))^\alpha\bigr)^{1/\alpha}$ for
$\alpha \ne 1$, and $H_1(X \mid Y) = H_{\mathrm{cond}}(P_p \otimes_m \kappa)$. -/
noncomputable def arimotoCondEntropy (α : ℝ) (p : PMF ι) (κ : Kernel ι Y) : ℝ :=
  if α = 1 then InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ)
  else (α / (1 - α)) *
    Real.log (∑ y : Y, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹)
/-- Definitional unfolding of `arimotoCondEntropy`. -/
lemma arimotoCondEntropy_def (α : ℝ) (p : PMF ι) (κ : Kernel ι Y) :
    arimotoCondEntropy α p κ =
      if α = 1 then InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ)
      else (α / (1 - α)) *
        Real.log (∑ y : Y, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹) := by rfl
/-- At order $\alpha = 1$, `arimotoCondEntropy 1 p κ` equals the Shannon conditional entropy
`InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ)`. -/
@[simp, grind =]
theorem arimotoCondEntropy_one (p : PMF ι) (κ : Kernel ι Y) :
    arimotoCondEntropy 1 p κ = InformationTheory.condEntropyReal (p.toMeasure ⊗ₘ κ) := by
  simp [arimotoCondEntropy_def]
/-- For $\alpha \ne 1$, `arimotoCondEntropy α p κ` equals
$\frac{\alpha}{1-\alpha} \log \sum_y (\sum_x (\mathbf{p}_x \kappa(x, \{y\}))^\alpha)^{1/\alpha}$.
-/
theorem arimotoCondEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (p : PMF ι) (κ : Kernel ι Y) :
    arimotoCondEntropy α p κ = (α / (1 - α)) *
      Real.log (∑ y : Y, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹) := by
  simp [arimotoCondEntropy_def, hα]
/-- **Arimoto mutual information** of order $\alpha$:
$I_\alpha(X; Y) = H_\alpha(X) - H_\alpha(X \mid Y)$. -/
noncomputable def arimotoMutualInfo (α : ℝ) (p : PMF ι) (κ : Kernel ι Y) : ℝ :=
  renyiEntropyReal α p - arimotoCondEntropy α p κ
/-- Definitional unfolding of `arimotoMutualInfo`. -/
lemma arimotoMutualInfo_def (α : ℝ) (p : PMF ι) (κ : Kernel ι Y) :
    arimotoMutualInfo α p κ = renyiEntropyReal α p - arimotoCondEntropy α p κ := by rfl
/-- At order $\alpha = 1$, Arimoto mutual information `arimotoMutualInfo 1 p κ` coincides with
Shannon mutual information `mutualInfoReal p κ`. -/
@[simp, grind =]
theorem arimotoMutualInfo_one [MeasurableSingletonClass ι] [MeasurableSingletonClass Y]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    arimotoMutualInfo 1 p κ = mutualInfoReal p κ := by
  rw [arimotoMutualInfo_def, renyiEntropyReal_one, arimotoCondEntropy_one,
    mutualInfoReal_eq_shannonEntropy_sub_condEntropy]
private lemma arimotoPartition_eq_mul_sibsonPartition [MeasurableSingletonClass ι]
    {α : ℝ} (hα : 0 < α) (p : PMF ι) (κ : Kernel ι Y) :
    (∑ y : Y, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹) =
      escortNorm α p ^ α⁻¹ *
        InformationTheory.sibsonPartition α (escortPMF α hα p).toMeasure κ := by
  have hZ : 0 < escortNorm α p := escortNorm_pos hα p
  rw [InformationTheory.sibsonPartition_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsum_nn : 0 ≤ ∑ x : ι, ((escortPMF α hα p).toMeasure {x}).toReal * (κ x {y}).toReal ^ α :=
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
  rw [← Real.mul_rpow hZ.le hsum_nn, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [(escortPMF α hα p).toMeasure_apply_singleton x (measurableSet_singleton x),
    toReal_escortPMF_apply, Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← mul_assoc, mul_div_cancel₀ _ hZ.ne']

variable [MeasurableSingletonClass Y]

private lemma sum_joint_toReal_eq_one (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    ∑ y : Y, ∑ x : ι, (p x).toReal * (κ x {y}).toReal = 1 := by
  rw [Finset.sum_comm]
  have hκ : ∀ x : ι, ∑ y : Y, (κ x {y}).toReal = 1 := fun x ↦ by
    have h1 : ∑ y : Y, κ x {y} = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top (κ x) _, h1, ENNReal.toReal_one]
  simp_rw [← Finset.mul_sum, hκ, mul_one]; exact p.sum_toReal_eq_one

variable [MeasurableSingletonClass ι]

/-- Nonnegativity of Arimoto–Rényi conditional entropy $H_\alpha(X \mid Y) \ge 0$ for all
$\alpha > 0$ and any Markov kernel $\kappa$. -/
theorem arimotoCondEntropy_nonneg {α : ℝ} (hα : 0 < α) (p : PMF ι) (κ : Kernel ι Y)
    [IsMarkovKernel κ] : 0 ≤ arimotoCondEntropy α p κ := by
  set W : ℝ := ∑ y : Y, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹
  have hW_pos : 0 < W := by
    dsimp [W]; rw [arimotoPartition_eq_mul_sibsonPartition hα p κ]
    exact mul_pos (Real.rpow_pos_of_pos (escortNorm_pos hα p) α⁻¹)
      (InformationTheory.sibsonPartition_pos α (escortPMF α hα p).toMeasure κ)
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [arimotoCondEntropy_of_ne_one hlt.ne]
    have hge1 : 1 ≤ W := by
      rw [← sum_joint_toReal_eq_one p κ]
      exact Finset.sum_le_sum fun y _ ↦
        sum_le_rpow_sum_rpow hα hlt.le (fun x ↦ (p x).toReal * (κ x {y}).toReal)
          (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    exact mul_nonneg (div_nonneg hα.le (sub_nonneg.2 hlt.le)) (Real.log_nonneg hge1)
  · rw [arimotoCondEntropy_one]
    exact InformationTheory.condEntropyReal_nonneg (p.toMeasure ⊗ₘ κ)
  · rw [arimotoCondEntropy_of_ne_one hgt.ne']
    have hle1 : W ≤ 1 := by
      rw [← sum_joint_toReal_eq_one p κ]
      exact Finset.sum_le_sum fun y _ ↦
        rpow_sum_rpow_le_sum hgt.le (fun x ↦ (p x).toReal * (κ x {y}).toReal)
          (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.2 hgt.le))
      (Real.log_nonpos hW_pos.le hle1)
/-- **Bridge from Arimoto mutual information to the Sibson partition function** of the
$\alpha$-scaled escort distribution $X_\alpha$: for $\alpha > 0$ with $\alpha \ne 1$,
$I_\alpha(X; Y) = \frac{\alpha}{\alpha - 1} \log Z_\alpha(X_\alpha, \kappa)$. -/
theorem arimotoMutualInfo_eq_sibsonPartition {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (p : PMF ι)
    (κ : Kernel ι Y) [IsMarkovKernel κ] :
    arimotoMutualInfo α p κ = (α / (α - 1)) *
      Real.log (InformationTheory.sibsonPartition α (escortPMF α hα p).toMeasure κ) := by
  have hZ : 0 < escortNorm α p := escortNorm_pos hα p
  have hZa : 0 < escortNorm α p ^ α⁻¹ := Real.rpow_pos_of_pos hZ α⁻¹
  have hS : 0 < InformationTheory.sibsonPartition α (escortPMF α hα p).toMeasure κ :=
    InformationTheory.sibsonPartition_pos α (escortPMF α hα p).toMeasure κ
  rw [arimotoMutualInfo_def, renyiEntropyReal_of_ne_one hα1, ← escortNorm_def,
    arimotoCondEntropy_of_ne_one hα1, arimotoPartition_eq_mul_sibsonPartition hα p κ,
    Real.log_mul hZa.ne' hS.ne', Real.log_rpow hZ]
  have h1 : 1 - α ≠ 0 := sub_ne_zero.2 hα1.symm
  have h2 : α - 1 ≠ 0 := sub_ne_zero.2 hα1
  have h3 : α ≠ 0 := hα.ne'
  field_simp; ring
/-- **Closed-form escort representation of Arimoto mutual information**: for $\alpha > 0$ with
$\alpha \ne 1$,
$I_\alpha(X; Y) = \frac{\alpha}{\alpha - 1} \log \sum_{y \in Y}
\bigl(\sum_{x \in \iota} \mathbb{P}(X_\alpha = x)\,\kappa(x, \{y\})^\alpha\bigr)^{1/\alpha}$. -/
theorem arimotoMutualInfo_eq_escort {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (p : PMF ι)
    (κ : Kernel ι Y) [IsMarkovKernel κ] :
    arimotoMutualInfo α p κ = (α / (α - 1)) * Real.log
      (∑ y : Y, (∑ x : ι, (escortPMF α hα p x).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹) := by
  rw [arimotoMutualInfo_eq_sibsonPartition hα hα1 p κ, InformationTheory.sibsonPartition_def]
  simp_rw [(escortPMF α hα p).toMeasure_apply_singleton _ (measurableSet_singleton _)]
/-- Nonnegativity of Arimoto mutual information $I_\alpha(X; Y) \ge 0$ for all $\alpha > 0$ and any
Markov kernel $\kappa$. -/
theorem arimotoMutualInfo_nonneg {α : ℝ} (hα : 0 < α) (p : PMF ι)
    (κ : Kernel ι Y) [IsMarkovKernel κ] : 0 ≤ arimotoMutualInfo α p κ := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [arimotoMutualInfo_eq_sibsonPartition hα hlt.ne p κ]
    set q : PMF ι := escortPMF α hα p
    set Z : ℝ := InformationTheory.sibsonPartition α q.toMeasure κ
    have hZ_pos : 0 < Z := InformationTheory.sibsonPartition_pos α q.toMeasure κ
    have hq_toReal : ∀ x : ι, (q.toMeasure {x}).toReal = (q x).toReal := fun x ↦ by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    have hZ_le1 : Z ≤ 1 := by
      dsimp [Z]; rw [InformationTheory.sibsonPartition_def, ← sum_joint_toReal_eq_one q κ]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      simp_rw [hq_toReal]
      have hstep := weighted_sum_rpow_le hα hlt q (fun x ↦ (κ x {y}).toReal)
        (fun _ ↦ ENNReal.toReal_nonneg)
      have hsum_nn : 0 ≤ ∑ x : ι, (q x).toReal * (κ x {y}).toReal :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      exact (Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
        hstep (inv_nonneg.2 hα.le)).trans_eq
        (by rw [← Real.rpow_mul hsum_nn, mul_inv_cancel₀ hα.ne', Real.rpow_one])
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.2 hlt.le))
      (Real.log_nonpos hZ_pos.le hZ_le1)
  · rw [arimotoMutualInfo_one]
    exact mutualInfoReal_nonneg p κ
  · rw [arimotoMutualInfo_eq_sibsonPartition hα hgt.ne' p κ]
    set q : PMF ι := escortPMF α hα p
    set Z : ℝ := InformationTheory.sibsonPartition α q.toMeasure κ
    have hq_toReal : ∀ x : ι, (q.toMeasure {x}).toReal = (q x).toReal := fun x ↦ by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    have hZ_ge1 : 1 ≤ Z := by
      dsimp [Z]; rw [InformationTheory.sibsonPartition_def, ← sum_joint_toReal_eq_one q κ]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      simp_rw [hq_toReal]
      have hstep := weighted_sum_rpow_le (inv_pos.2 hα) (inv_lt_one_of_one_lt₀ hgt) q
        (fun x ↦ (κ x {y}).toReal ^ α) (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
      have hpoint : ∀ x : ι, ((κ x {y}).toReal ^ α) ^ α⁻¹ = (κ x {y}).toReal := fun x ↦ by
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hα.ne', Real.rpow_one]
      simpa [hpoint] using hstep
    exact mul_nonneg (div_nonneg hα.le (sub_nonneg.2 hgt.le)) (Real.log_nonneg hZ_ge1)
/-- **Exact bridge from Arimoto mutual information to `InformationTheory.sibsonMutualInfo`**: for
all $\alpha > 0$, Arimoto mutual information $I_\alpha(X; Y)$ equals the Sibson mutual information
$I_\alpha(P_{X_\alpha}, \kappa)$ evaluated at the $\alpha$-scaled escort input distribution
$X_\alpha$. -/
theorem ofReal_arimotoMutualInfo_eq_sibsonMutualInfo {α : ℝ} (hα : 0 < α)
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    ENNReal.ofReal (arimotoMutualInfo α p κ) =
      InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (escortPMF α hα p).toMeasure κ := by
  by_cases hα1 : α = 1
  · subst hα1
    rw [arimotoMutualInfo_one, mutualInfoReal_def,
      ENNReal.ofReal_toReal (channelMutualInfo_pmf_ne_top p κ), ENNReal.ofReal_one,
      escortPMF_one, InformationTheory.sibsonMutualInfo_one_eq_klDiv,
      InformationTheory.channelMutualInfo_eq_klDiv_compProd_prod]
  · rw [arimotoMutualInfo_eq_sibsonPartition hα hα1 p κ,
      InformationTheory.sibsonMutualInfo_ofReal_eq (escortPMF α hα p).toMeasure κ hα hα1]
/-- Real-valued bridge from Arimoto mutual information to `InformationTheory.sibsonMutualInfo`:
for all $\alpha > 0$, `arimotoMutualInfo α p κ` equals the real value of
`InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (escortPMF α hα p).toMeasure κ`. -/
theorem arimotoMutualInfo_eq_toReal_sibsonMutualInfo {α : ℝ} (hα : 0 < α)
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] :
    arimotoMutualInfo α p κ = (InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
      (escortPMF α hα p).toMeasure κ).toReal := by
  rw [← ofReal_arimotoMutualInfo_eq_sibsonMutualInfo hα p κ,
    ENNReal.toReal_ofReal (arimotoMutualInfo_nonneg hα p κ)]

end ArimotoMeasures

end InformationMeasures

/-! ### Section 3: Data Reconstruction Game, Advantage, and Reconstruction Robustness -/

section DataReconstructionGame

variable {ι Y Z : Type*}

section BaselineSuccess

variable [Fintype ι] [Nonempty ι]

/-- **Baseline success probability** $p^* := \max_{m \in \iota} \mathbf{p}_m$ of the Bayes-optimal
prior-only guessing strategy without observing the trained model $h$. -/
noncomputable def baselineSuccessProb (p : PMF ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun m ↦ (p m).toReal)
/-- Definitional unfolding of `baselineSuccessProb`. -/
lemma baselineSuccessProb_def (p : PMF ι) :
    baselineSuccessProb p = Finset.univ.sup' Finset.univ_nonempty (fun m ↦ (p m).toReal) := by rfl
/-- Every candidate index $m \in \iota$ has prior probability $\mathbf{p}_m \le p^*$. -/
theorem le_baselineSuccessProb (p : PMF ι) (m : ι) : (p m).toReal ≤ baselineSuccessProb p :=
  Finset.le_sup' (fun k ↦ (p k).toReal) (Finset.mem_univ m)
/-- There exists a mode $m_0 \in \iota$ attaining the baseline success probability
$\mathbf{p}_{m_0} = p^*$. -/
theorem exists_eq_baselineSuccessProb (p : PMF ι) :
    ∃ m₀ : ι, (p m₀).toReal = baselineSuccessProb p := by
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m : ι ↦ (p m).toReal)
  exact ⟨m₀, hm₀.symm⟩
/-- Strict positivity $p^* > 0$ of the baseline success probability. -/
theorem baselineSuccessProb_pos (p : PMF ι) : 0 < baselineSuccessProb p := by
  obtain ⟨m, hm⟩ := p.support_nonempty
  exact (ENNReal.toReal_pos ((p.mem_support_iff m).1 hm) (p.apply_ne_top m)).trans_le
    (le_baselineSuccessProb p m)
/-- Upper bound $p^* \le 1$ on the baseline success probability. -/
theorem baselineSuccessProb_le_one (p : PMF ι) : baselineSuccessProb p ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty (fun m ↦ (p m).toReal) fun m _ ↦
    ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one m)
/-- For the uniform prior distribution on $\iota$, the baseline success probability equals
$|\iota|^{-1}$. -/
@[simp, grind =]
theorem baselineSuccessProb_uniformFintype :
    baselineSuccessProb (PMF.uniformFintype ι) = (Fintype.card ι : ℝ)⁻¹ := by
  rw [baselineSuccessProb_def]
  refine le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ by
      simp [PMF.uniformFintype_apply, ENNReal.toReal_inv])
    (by
      obtain ⟨m₀⟩ := ‹Nonempty ι›
      have h := Finset.le_sup' (fun m : ι ↦ (PMF.uniformFintype ι m).toReal) (Finset.mem_univ m₀)
      rwa [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h)
/-- **Bayes optimality of $p^*$ for prior-only guessing**: for any prior $p$ and any
observation-independent randomized guessing distribution $q$ on $\iota$, the probability
$\sum_m \mathbf{p}_m \mathbf{q}_m$ of guessing $k$ without observing $h$ is at most $p^*$. -/
theorem priorGuessSuccess_le_baselineSuccessProb (p q : PMF ι) :
    ∑ m : ι, (p m).toReal * (q m).toReal ≤ baselineSuccessProb p := by
  calc ∑ m : ι, (p m).toReal * (q m).toReal
      ≤ ∑ m : ι, baselineSuccessProb p * (q m).toReal :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right (le_baselineSuccessProb p m) ENNReal.toReal_nonneg
    _ = baselineSuccessProb p * ∑ m : ι, (q m).toReal := (Finset.mul_sum ..).symm
    _ = baselineSuccessProb p := by rw [q.sum_toReal_eq_one, mul_one]
/-- **Delta-prior baseline success rate**: when the prior $\mathbf{p}$ is a point mass at $k^*$,
the baseline success probability is $p^* = 1$. -/
@[simp, grind =]
theorem baselineSuccessProb_pure (kStar : ι) : baselineSuccessProb (PMF.pure kStar) = 1 :=
  le_antisymm (baselineSuccessProb_le_one (PMF.pure kStar))
    (by simpa [PMF.pure_apply] using le_baselineSuccessProb (PMF.pure kStar) kStar)

end BaselineSuccess

section AttackProbabilities

variable [MeasurableSpace ι] [MeasurableSpace Y]

/-- **Adversary success probability** $\mathbb{P}(\hat{k}(h) = k)$ in the data reconstruction game
with prior $p : \mathrm{PMF}\,\iota$, mechanism kernel $\kappa : \iota \leadsto Y$, and
estimator $\hat{g} : Y \to \iota$. -/
noncomputable def attackSuccessProb (p : PMF ι) (κ : Kernel ι Y) (gHat : Y → ι) : ℝ :=
  (p.toMeasure ⊗ₘ κ).real {z : ι × Y | gHat z.2 = z.1}
/-- Definitional unfolding of `attackSuccessProb`. -/
lemma attackSuccessProb_def (p : PMF ι) (κ : Kernel ι Y) (gHat : Y → ι) :
    attackSuccessProb p κ gHat = (p.toMeasure ⊗ₘ κ).real {z : ι × Y | gHat z.2 = z.1} := by rfl
/-- **Adversary error probability** $t = \mathbb{P}(E = 1) = \mathbb{P}(\hat{k}(h) \ne k)$ in the
data reconstruction game. -/
noncomputable def attackErrorProb (p : PMF ι) (κ : Kernel ι Y) (gHat : Y → ι) : ℝ :=
  (p.toMeasure ⊗ₘ κ).real {z : ι × Y | gHat z.2 ≠ z.1}
/-- Definitional unfolding of `attackErrorProb`. -/
lemma attackErrorProb_def (p : PMF ι) (κ : Kernel ι Y) (gHat : Y → ι) :
    attackErrorProb p κ gHat = (p.toMeasure ⊗ₘ κ).real {z : ι × Y | gHat z.2 ≠ z.1} := by rfl
/-- Nonnegativity of the adversary success probability $\mathbb{P}(\hat{k} = k) \ge 0$. -/
theorem attackSuccessProb_nonneg (p : PMF ι) (κ : Kernel ι Y) (gHat : Y → ι) :
    0 ≤ attackSuccessProb p κ gHat := measureReal_nonneg
/-- Upper bound $\mathbb{P}(\hat{k} = k) \le 1$ on the adversary success probability. -/
theorem attackSuccessProb_le_one (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (gHat : Y → ι) : attackSuccessProb p κ gHat ≤ 1 := measureReal_le_one
/-- Nonnegativity of the adversary error probability $\mathbb{P}(\hat{k} \ne k) \ge 0$. -/
theorem attackErrorProb_nonneg (p : PMF ι) (κ : Kernel ι Y) (gHat : Y → ι) :
    0 ≤ attackErrorProb p κ gHat := measureReal_nonneg
/-- Upper bound $\mathbb{P}(\hat{k} \ne k) \le 1$ on the adversary error probability. -/
theorem attackErrorProb_le_one (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (gHat : Y → ι) : attackErrorProb p κ gHat ≤ 1 := measureReal_le_one
/-- Measurability of the reconstruction success event $\{z \in \iota \times Y \mid
\hat{g}(z_2) = z_1\}$ for any measurable estimator $\hat{g} : Y \to \iota$. -/
theorem measurableSet_attackSuccessEvent [Finite ι] [MeasurableSingletonClass ι]
    {gHat : Y → ι} (hg : Measurable gHat) : MeasurableSet {z : ι × Y | gHat z.2 = z.1} :=
  measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
/-- The adversary success probability and error probability sum to $1$:
$\mathbb{P}(\hat{k} = k) + \mathbb{P}(\hat{k} \ne k) = 1$. -/
theorem attackSuccessProb_add_attackErrorProb_eq_one [Finite ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] {gHat : Y → ι} (hg : Measurable gHat) :
    attackSuccessProb p κ gHat + attackErrorProb p κ gHat = 1 := by
  rw [attackSuccessProb_def, attackErrorProb_def,
    show {z : ι × Y | gHat z.2 ≠ z.1} = {z : ι × Y | gHat z.2 = z.1}ᶜ from rfl,
    measureReal_add_measureReal_compl (measurableSet_attackSuccessEvent hg), probReal_univ]
/-- The adversary success probability equals $1 - \mathbb{P}(\hat{k} \ne k)$. -/
theorem attackSuccessProb_eq_one_sub_attackErrorProb [Finite ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] {gHat : Y → ι} (hg : Measurable gHat) :
    attackSuccessProb p κ gHat = 1 - attackErrorProb p κ gHat := by
  linarith [attackSuccessProb_add_attackErrorProb_eq_one p κ hg]
/-- The adversary error probability equals $1 - \mathbb{P}(\hat{k} = k)$. -/
theorem attackErrorProb_eq_one_sub_attackSuccessProb [Finite ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] {gHat : Y → ι} (hg : Measurable gHat) :
    attackErrorProb p κ gHat = 1 - attackSuccessProb p κ gHat := by
  linarith [attackSuccessProb_add_attackErrorProb_eq_one p κ hg]
/-- A constant guessing strategy $\hat{g}(y) = m_0$ achieves success probability $\mathbf{p}_{m_0}$.
-/
@[simp]
theorem attackSuccessProb_const [MeasurableSingletonClass ι] (p : PMF ι) (κ : Kernel ι Y)
    [IsMarkovKernel κ] (m₀ : ι) : attackSuccessProb p κ (fun _ ↦ m₀) = (p m₀).toReal := by
  rw [attackSuccessProb_def,
    show {z : ι × Y | m₀ = z.1} = Prod.fst ⁻¹' ({m₀} : Set ι) by ext ⟨k, y⟩; simp [eq_comm],
    Measure.real, ← Measure.fst_apply (measurableSet_singleton m₀),
    Measure.fst_compProd, p.toMeasure_apply_singleton m₀ (measurableSet_singleton m₀)]
/-- **Randomized adversary success probability** $\mathbb{P}(\hat{k} = k)$ for a Markov decision
kernel $\mathrm{adv} : Y \leadsto \iota$. -/
noncomputable def randAttackSuccessProb (p : PMF ι) (κ : Kernel ι Y) (adv : Kernel Y ι) : ℝ :=
  (p.toMeasure ⊗ₘ (adv ∘ₖ κ)).real {w : ι × ι | w.2 = w.1}
/-- **Randomized adversary error probability** $\mathbb{P}(\hat{k} \ne k)$ for a Markov decision
kernel $\mathrm{adv} : Y \leadsto \iota$. -/
noncomputable def randAttackErrorProb (p : PMF ι) (κ : Kernel ι Y) (adv : Kernel Y ι) : ℝ :=
  (p.toMeasure ⊗ₘ (adv ∘ₖ κ)).real {w : ι × ι | w.2 ≠ w.1}
/-- Definitional unfolding of `randAttackSuccessProb`. -/
lemma randAttackSuccessProb_def (p : PMF ι) (κ : Kernel ι Y) (adv : Kernel Y ι) :
    randAttackSuccessProb p κ adv =
      (p.toMeasure ⊗ₘ (adv ∘ₖ κ)).real {w : ι × ι | w.2 = w.1} := by rfl
/-- Definitional unfolding of `randAttackErrorProb`. -/
lemma randAttackErrorProb_def (p : PMF ι) (κ : Kernel ι Y) (adv : Kernel Y ι) :
    randAttackErrorProb p κ adv =
      (p.toMeasure ⊗ₘ (adv ∘ₖ κ)).real {w : ι × ι | w.2 ≠ w.1} := by rfl
/-- A deterministic adversary kernel `Kernel.deterministic gHat hg` has the same success probability
as the estimator function `gHat`. -/
@[simp, grind =]
theorem randAttackSuccessProb_deterministic [Finite ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (κ : Kernel ι Y) [IsSFiniteKernel κ] {gHat : Y → ι} (hg : Measurable gHat) :
    randAttackSuccessProb p κ (Kernel.deterministic gHat hg) = attackSuccessProb p κ gHat := by
  have hdiag : MeasurableSet {w : ι × ι | w.2 = w.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst
  rw [randAttackSuccessProb, Kernel.deterministic_comp_eq_map, Measure.compProd_map hg,
    Measure.real, Measure.map_apply (measurable_id.prodMap hg) hdiag, attackSuccessProb_def,
    Measure.real]; rfl
/-- A deterministic adversary kernel `Kernel.deterministic gHat hg` has the same error probability
as the estimator function `gHat`. -/
@[simp, grind =]
theorem randAttackErrorProb_deterministic [Finite ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (κ : Kernel ι Y) [IsSFiniteKernel κ] {gHat : Y → ι} (hg : Measurable gHat) :
    randAttackErrorProb p κ (Kernel.deterministic gHat hg) = attackErrorProb p κ gHat := by
  have hdiag : MeasurableSet {w : ι × ι | w.2 ≠ w.1} :=
    (measurableSet_eq_fun measurable_snd measurable_fst).compl
  rw [randAttackErrorProb, Kernel.deterministic_comp_eq_map, Measure.compProd_map hg,
    Measure.real, Measure.map_apply (measurable_id.prodMap hg) hdiag, attackErrorProb_def,
    Measure.real]; rfl
/-- The randomized adversary success probability equals the identity-estimator success probability
against the post-processed kernel `adv ∘ₖ κ`. -/
@[grind =]
theorem randAttackSuccessProb_eq_attackSuccessProb_id (p : PMF ι) (κ : Kernel ι Y)
    (adv : Kernel Y ι) :
    randAttackSuccessProb p κ adv = attackSuccessProb p (adv ∘ₖ κ) id := by rfl
/-- The randomized adversary error probability equals the identity-estimator error probability
against the post-processed kernel `adv ∘ₖ κ`. -/
@[grind =]
theorem randAttackErrorProb_eq_attackErrorProb_id (p : PMF ι) (κ : Kernel ι Y)
    (adv : Kernel Y ι) :
    randAttackErrorProb p κ adv = attackErrorProb p (adv ∘ₖ κ) id := by rfl
/-- Randomized adversary success and error probabilities sum to $1$. -/
theorem randAttackSuccessProb_add_randAttackErrorProb_eq_one [Finite ι]
    [MeasurableSingletonClass ι] (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackSuccessProb p κ adv + randAttackErrorProb p κ adv = 1 :=
  attackSuccessProb_add_attackErrorProb_eq_one p (adv ∘ₖ κ) measurable_id

end AttackProbabilities

section AdvantageAndReRo

/-- **Normalized reconstruction advantage from success probability** $s$ relative to baseline
success rate $p^*$: $\mathrm{Adv}(p^*, s) = (s - p^*) / (1 - p^*)$. -/
noncomputable def advantageFromSuccess (pStar s : ℝ) : ℝ := (s - pStar) / (1 - pStar)
/-- Definitional unfolding of `advantageFromSuccess`. -/
lemma advantageFromSuccess_def (pStar s : ℝ) :
    advantageFromSuccess pStar s = (s - pStar) / (1 - pStar) := by rfl
/-- **Normalized reconstruction advantage from error probability** $t = 1 - s$ relative to baseline
success rate $p^*$: $\mathrm{Adv}_{\mathrm{err}}(p^*, t) = (1 - t - p^*) / (1 - p^*)$. -/
noncomputable def advantageFromError (pStar t : ℝ) : ℝ := (1 - t - pStar) / (1 - pStar)
/-- Definitional unfolding of `advantageFromError`. -/
lemma advantageFromError_def (pStar t : ℝ) :
    advantageFromError pStar t = (1 - t - pStar) / (1 - pStar) := by rfl
/-- Compatibility between `advantageFromSuccess` and `advantageFromError` at $s = 1 - t$. -/
@[simp, grind =]
theorem advantageFromSuccess_one_sub (pStar t : ℝ) :
    advantageFromSuccess pStar (1 - t) = advantageFromError pStar t := by rfl
/-- Monotonicity of `advantageFromSuccess pStar` when $p^* < 1$. -/
theorem advantageFromSuccess_mono {pStar s₁ s₂ : ℝ} (hp : pStar < 1) (hs : s₁ ≤ s₂) :
    advantageFromSuccess pStar s₁ ≤ advantageFromSuccess pStar s₂ :=
  div_le_div_of_nonneg_right (sub_le_sub_right hs pStar) (sub_pos.2 hp).le
/-- Antotonicity of `advantageFromError pStar` in the error probability $t$ when $p^* < 1$: a lower
bound $t_1 \le t_2$ on the adversary's error rate yields an upper bound on reconstruction
advantage. -/
theorem advantageFromError_anti {pStar t₁ t₂ : ℝ} (hp : pStar < 1) (ht : t₁ ≤ t₂) :
    advantageFromError pStar t₂ ≤ advantageFromError pStar t₁ :=
  div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hp).le

variable [MeasurableSpace ι] [MeasurableSpace Y]

/-- **Data reconstruction advantage** $\mathrm{Adv} = (\mathbb{P}(\hat{k} = k) - p^*) / (1 - p^*)$
of an estimator $\hat{g} : Y \to \iota$ against prior $p$ and mechanism kernel $\kappa$. -/
noncomputable def attackAdvantage [Fintype ι] [Nonempty ι] (p : PMF ι) (κ : Kernel ι Y)
    (gHat : Y → ι) : ℝ :=
  advantageFromSuccess (baselineSuccessProb p) (attackSuccessProb p κ gHat)
/-- Definitional unfolding of `attackAdvantage`. -/
lemma attackAdvantage_def [Fintype ι] [Nonempty ι] (p : PMF ι) (κ : Kernel ι Y) (gHat : Y → ι) :
    attackAdvantage p κ gHat =
      (attackSuccessProb p κ gHat - baselineSuccessProb p) / (1 - baselineSuccessProb p) := by rfl
/-- **Randomized adversary data reconstruction advantage**
$\mathrm{Adv} = (\mathbb{P}(\hat{k} = k) - p^*) / (1 - p^*)$ for a Markov decision kernel
$\mathrm{adv} : Y \leadsto \iota$. -/
noncomputable def randAttackAdvantage [Fintype ι] [Nonempty ι] (p : PMF ι) (κ : Kernel ι Y)
    (adv : Kernel Y ι) : ℝ :=
  advantageFromSuccess (baselineSuccessProb p) (randAttackSuccessProb p κ adv)
/-- Definitional unfolding of `randAttackAdvantage`. -/
lemma randAttackAdvantage_def [Fintype ι] [Nonempty ι] (p : PMF ι) (κ : Kernel ι Y)
    (adv : Kernel Y ι) :
    randAttackAdvantage p κ adv =
      (randAttackSuccessProb p κ adv - baselineSuccessProb p) /
        (1 - baselineSuccessProb p) := by rfl
/-- The randomized adversary advantage equals the identity-estimator advantage against `adv ∘ₖ κ`.
-/
@[grind =]
theorem randAttackAdvantage_eq_attackAdvantage_id [Fintype ι] [Nonempty ι] (p : PMF ι)
    (κ : Kernel ι Y) (adv : Kernel Y ι) :
    randAttackAdvantage p κ adv = attackAdvantage p (adv ∘ₖ κ) id := by rfl
/-- A deterministic adversary kernel `Kernel.deterministic gHat hg` has the same advantage as
`gHat`. -/
@[simp, grind =]
theorem randAttackAdvantage_deterministic [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (κ : Kernel ι Y) [IsSFiniteKernel κ] {gHat : Y → ι} (hg : Measurable gHat) :
    randAttackAdvantage p κ (Kernel.deterministic gHat hg) = attackAdvantage p κ gHat := by
  rw [randAttackAdvantage, randAttackSuccessProb_deterministic, attackAdvantage]
/-- Reformulation of `attackAdvantage` in terms of the adversary error probability
$t = \mathbb{P}(\hat{k} \ne k)$: $\mathrm{Adv} = (1 - t - p^*) / (1 - p^*)$. -/
theorem attackAdvantage_eq_advantageFromError [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage p κ gHat =
      advantageFromError (baselineSuccessProb p) (attackErrorProb p κ gHat) := by
  rw [attackAdvantage, attackSuccessProb_eq_one_sub_attackErrorProb p κ hg,
    advantageFromSuccess_one_sub]
/-- When $p^* < 1$, the data reconstruction advantage is at most $1$. -/
theorem attackAdvantage_le_one [Fintype ι] [Nonempty ι] {p : PMF ι} (κ : Kernel ι Y)
    [IsMarkovKernel κ] (gHat : Y → ι) (hp : baselineSuccessProb p < 1) :
    attackAdvantage p κ gHat ≤ 1 := by
  rw [attackAdvantage_def, div_le_one (sub_pos.2 hp)]
  linarith [attackSuccessProb_le_one p κ gHat]
/-- When the adversary achieves at least the baseline prior success rate $p^* \le
\mathbb{P}(\hat{k} = k)$ and $p^* < 1$, the reconstruction advantage is nonnegative
($\mathrm{Adv} \in [0, 1]$). -/
theorem attackAdvantage_nonneg_of_baseline_le [Fintype ι] [Nonempty ι] {p : PMF ι}
    {κ : Kernel ι Y} {gHat : Y → ι} (hle : baselineSuccessProb p ≤ attackSuccessProb p κ gHat)
    (hp : baselineSuccessProb p < 1) : 0 ≤ attackAdvantage p κ gHat :=
  div_nonneg (sub_nonneg.2 hle) (sub_pos.2 hp).le
/-- Guessing a prior-mode index $m_0 \in \arg\max_m \mathbf{p}_m$ without using the model $h$
achieves zero reconstruction advantage ($\mathrm{Adv} = 0$). -/
theorem attackAdvantage_const_argmax_eq_zero [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    {p : PMF ι} (κ : Kernel ι Y) [IsMarkovKernel κ] {m₀ : ι}
    (hm₀ : (p m₀).toReal = baselineSuccessProb p) : attackAdvantage p κ (fun _ ↦ m₀) = 0 := by
  rw [attackAdvantage_def, attackSuccessProb_const, hm₀, sub_self, zero_div]
/-- Guessing any fixed candidate index $m_0 \in \iota$ without observing the model $h$ cannot
achieve positive reconstruction advantage ($\mathrm{Adv} \le 0$) whenever $p^* < 1$. -/
theorem attackAdvantage_const_le_zero [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    {p : PMF ι} (hp : baselineSuccessProb p < 1) (κ : Kernel ι Y) [IsMarkovKernel κ] (m₀ : ι) :
    attackAdvantage p κ (fun _ ↦ m₀) ≤ 0 := by
  rw [attackAdvantage_def, attackSuccessProb_const]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_baselineSuccessProb p m₀))
    (sub_pos.2 hp).le
/-- Guessing a strictly sub-optimal candidate index $m_0 \in \iota$ with
$\mathbf{p}_{m_0} < p^*$ without observing the model $h$ yields strictly negative reconstruction
advantage ($\mathrm{Adv} < 0$) whenever $p^* < 1$. -/
theorem attackAdvantage_const_neg_of_lt_baseline [Fintype ι] [Nonempty ι]
    [MeasurableSingletonClass ι] {p : PMF ι} (hp : baselineSuccessProb p < 1) (κ : Kernel ι Y)
    [IsMarkovKernel κ] {m₀ : ι} (hm₀ : (p m₀).toReal < baselineSuccessProb p) :
    attackAdvantage p κ (fun _ ↦ m₀) < 0 := by
  rw [attackAdvantage_def, attackSuccessProb_const]
  exact div_neg_of_neg_of_pos (sub_neg.2 hm₀) (sub_pos.2 hp)
/-- **No-free-lunch delta-prior bound**: when the prior $\mathbf{p}$ is concentrated on a single
index $k^*$, no estimator observing the model $h$ can exceed the prior-only baseline success rate
$p^* = 1$. -/
theorem attackSuccessProb_pure_le [Fintype ι] [Nonempty ι] (kStar : ι) (κ : Kernel ι Y)
    [IsMarkovKernel κ] (gHat : Y → ι) :
    attackSuccessProb (PMF.pure kStar) κ gHat ≤ baselineSuccessProb (PMF.pure kStar) := by
  rw [baselineSuccessProb_pure]
  exact attackSuccessProb_le_one (PMF.pure kStar) κ gHat
/-- **$(\eta, \gamma)$-Reconstruction Robustness (ReRo)**: a mechanism kernel $\kappa$ is
$(\eta, \gamma)$-ReRo against a record estimator $\hat{g}_Z : Y \to Z$ under error function
$\ell : Z \to Z \to \mathbb{R}$ and prior $p$ if
$\mathbb{P}_{k \sim p,\, h \sim \kappa(k)}(\ell(\mathbf{z}_k, \hat{g}_Z(h)) \le \eta) \le
\gamma$. -/
def IsReRo (p : PMF ι) (κ : Kernel ι Y) (z : ι → Z) (gHatZ : Y → Z) (ℓ : Z → Z → ℝ)
    (η γ : ℝ) : Prop :=
  (p.toMeasure ⊗ₘ κ).real {ω : ι × Y | ℓ (z ω.1) (gHatZ ω.2) ≤ η} ≤ γ
/-- Definitional unfolding of `IsReRo`. -/
lemma isReRo_def (p : PMF ι) (κ : Kernel ι Y) (z : ι → Z) (gHatZ : Y → Z) (ℓ : Z → Z → ℝ)
    (η γ : ℝ) :
    IsReRo p κ z gHatZ ℓ η γ ↔
      (p.toMeasure ⊗ₘ κ).real {ω : ι × Y | ℓ (z ω.1) (gHatZ ω.2) ≤ η} ≤ γ := Iff.rfl
/-- Discrete $0$-$1$ reconstruction error function $\ell(z_1, z_2) = \mathds{1}(z_2 \ne z_1)$,
assigning error $0$ to exact reconstruction ($z_2 = z_1$) and error $1$ to any mismatch
($z_2 \ne z_1$). -/
noncomputable def zeroOneLoss [DecidableEq Z] (z₁ z₂ : Z) : ℝ := if z₂ ≠ z₁ then 1 else 0
/-- Definitional unfolding of `zeroOneLoss`. -/
lemma zeroOneLoss_def [DecidableEq Z] (z₁ z₂ : Z) :
    zeroOneLoss z₁ z₂ = if z₂ ≠ z₁ then 1 else 0 := by rfl
/-- The $0$-$1$ reconstruction error vanishes on identical records. -/
@[simp, grind =]
lemma zeroOneLoss_self [DecidableEq Z] (z : Z) : zeroOneLoss z z = 0 := by simp [zeroOneLoss]
/-- The $0$-$1$ reconstruction error equals $1$ on distinct records. -/
lemma zeroOneLoss_of_ne [DecidableEq Z] {z₁ z₂ : Z} (h : z₂ ≠ z₁) : zeroOneLoss z₁ z₂ = 1 := by
  simp [zeroOneLoss, h]
/-- **Equivalence between $(\eta, \gamma)$-ReRo under $0$-$1$ error loss and bounded reconstruction
success probability**: for distinct candidate private records $\mathbf{z} : \iota \to Z$ and any
threshold $\eta \in [0, 1)$, $(\eta, \gamma)$-ReRo against $\hat{\mathbf{z}} = \mathbf{z} \circ
\hat{g}$ holds if and only if $\mathbb{P}(\hat{g}(h) = k) \le \gamma$. -/
theorem isReRo_zeroOneLoss_iff_attackSuccessProb_le [DecidableEq Z] {p : PMF ι} {κ : Kernel ι Y}
    {z : ι → Z} (hz : Function.Injective z) (gHat : Y → ι) {η γ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    IsReRo p κ z (z ∘ gHat) zeroOneLoss η γ ↔ attackSuccessProb p κ gHat ≤ γ := by
  rw [isReRo_def, attackSuccessProb_def]
  have hset : {ω : ι × Y | zeroOneLoss (z ω.1) ((z ∘ gHat) ω.2) ≤ η} =
      {ω : ι × Y | gHat ω.2 = ω.1} := by
    ext ⟨k, y⟩
    change (if z (gHat y) ≠ z k then (1 : ℝ) else 0) ≤ η ↔ gHat y = k
    by_cases h : gHat y = k
    · simp [h, hη0]
    · rw [ite_eq_left (hz.ne h)]
      exact ⟨fun h1 ↦ (hη1.not_ge h1).elim, fun h2 ↦ (h h2).elim⟩
  rw [hset]
/-- **Reconstruction advantage bound from $(\eta, \gamma)$-ReRo**: if a mechanism $\kappa$ is
$(\eta, \gamma)$-ReRo under the $0$-$1$ error loss with $\eta \in [0, 1)$ and $p^* < 1$, then the
adversary's reconstruction advantage satisfies $\mathrm{Adv} \le (\gamma - p^*) / (1 - p^*)$. -/
theorem attackAdvantage_le_of_isReRo [Fintype ι] [Nonempty ι] [DecidableEq Z] {p : PMF ι}
    {κ : Kernel ι Y} {z : ι → Z} (hz : Function.Injective z) {gHat : Y → ι} {η γ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hp : baselineSuccessProb p < 1)
    (hReRo : IsReRo p κ z (z ∘ gHat) zeroOneLoss η γ) :
    attackAdvantage p κ gHat ≤ (γ - baselineSuccessProb p) / (1 - baselineSuccessProb p) :=
  advantageFromSuccess_mono hp
    ((isReRo_zeroOneLoss_iff_attackSuccessProb_le hz gHat hη0 hη1).1 hReRo)
/-- **Randomized-adversary reconstruction advantage bound from $(\eta, \gamma)$-ReRo**: if the
post-processed mechanism `adv ∘ₖ κ` is $(\eta, \gamma)$-ReRo under the $0$-$1$ error loss with
$\eta \in [0, 1)$ and $p^* < 1$, then the randomized adversary's reconstruction advantage satisfies
$\mathrm{Adv} \le (\gamma - p^*) / (1 - p^*)$. -/
theorem randAttackAdvantage_le_of_isReRo [Fintype ι] [Nonempty ι] [DecidableEq Z] {p : PMF ι}
    {κ : Kernel ι Y} {adv : Kernel Y ι} {z : ι → Z} (hz : Function.Injective z) {η γ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hp : baselineSuccessProb p < 1)
    (hReRo : IsReRo p (adv ∘ₖ κ) z (z ∘ id) zeroOneLoss η γ) :
    randAttackAdvantage p κ adv ≤ (γ - baselineSuccessProb p) / (1 - baselineSuccessProb p) := by
  rw [randAttackAdvantage_eq_attackAdvantage_id]
  exact attackAdvantage_le_of_isReRo hz hη0 hη1 hp hReRo

/-- **Non-degenerate witness for repaired $(\eta, \gamma)$-ReRo**: on `Fin 3` with the uniform
prior $\mathbf{p} = \mathrm{Unif}(\mathrm{Fin}\,3)$ ($p^* = 1/3 < 1$), the constant uniform
mechanism kernel, injective encoding $\mathbf{z} = \mathrm{id}$, constant MAP estimator
$\hat{g}(y) = 0$, threshold $\eta = 0 \in [0, 1)$, and non-trivial bound $\gamma = 1/3 < 1$, all
hypotheses of `attackAdvantage_le_of_isReRo` hold simultaneously. -/
theorem isReRo_zeroOneLoss_witness :
    let p : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let κ : Kernel (Fin 3) (Fin 3) := Kernel.const (Fin 3) p.toMeasure
    let gHat : Fin 3 → Fin 3 := fun _ ↦ 0
    2 ≤ Fintype.card (Fin 3) ∧
      Function.Injective (id : Fin 3 → Fin 3) ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
      baselineSuccessProb p < 1 ∧
      (1 / 3 : ℝ) < 1 ∧
      IsReRo p κ id (id ∘ gHat) zeroOneLoss 0 (1 / 3) := by
  intro p κ gHat
  have hp : baselineSuccessProb p = (3 : ℝ)⁻¹ := by simp [p]
  have hsucc : attackSuccessProb p κ gHat = 1 / 3 := by
    rw [attackSuccessProb_const]
    simp [p, PMF.uniformFintype_apply]
  refine ⟨by decide, Function.injective_id, le_rfl, zero_lt_one, by rw [hp]; norm_num, by norm_num,
    ?_⟩
  rw [isReRo_zeroOneLoss_iff_attackSuccessProb_le Function.injective_id gHat le_rfl zero_lt_one,
    hsucc]

end AdvantageAndReRo

end DataReconstructionGame

end Papers.arxiv_2210_13662

end
