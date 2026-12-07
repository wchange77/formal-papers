module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Osvaldo Simeone,
   "Risk-Averse Decision Making with Multi-Level Reliability Guarantees", arXiv:2609.11524 (v1),
   https://arxiv.org/abs/2609.11524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.AumannCompactness
public import Papers.arxiv_2609_11524.LocalCoverage

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FinCases

/-!
# Multi-Level Risk-Averse Decision Policy Optimization: Calibration Strong Duality

This file formalizes Section 3.4 (Theorem 1)
and Appendix B of `arXiv:2609.11524v1`:
1. The hypograph correspondence $\Gamma(x)$ (`hypographCorrespondence`), fiber compactness and
   null-Effros measurability (`isCompact_hypographCorrespondence`,
   `nullMeasurableSet_preimage_hypographCorrespondence`), `IsRegularDualInstance` (with
   constructors `of_upperSemicontinuousOn_utility` and `of_continuousOn_utility`), and compactness
   and convexity of $\mathcal{S} = \int \Gamma(x)\,dP_X(x)$
   (`isCompact_and_convex_aumannIntegral_hypographCorrespondence`).
2. Measurable input-wise argmax selection (`exists_measurable_jointArgmax`) and upper-bounding of
   the Aumann hypograph integral by the dual objective (`aumannIntegral_hypograph_le_dualObj`).
3. **Theorem 1** (`calibration_strong_duality` and `calibration_strong_duality_of_hypotheses`),
   establishing existence of optimal dual multipliers $\boldsymbol{\beta}^* \ge \mathbf{0}$, strong
   duality $\mathrm{reducedOpt} = \mathrm{dualOpt}$, complementary slackness, input-wise decoupled
   primal maximization (Eq. (10)), hypograph-integral equivalence
   (`reducedOpt_eq_sSup_aumannIntegral_hypographCorrespondence`), and unified primal
   $\mathrm{RA\text{-}DPO}$ certificate recovery (`calibration_radpo_certificate_recovery`,
   `calibration_radpo_strong_duality_univ`) proving `radpoOpt = borelRADPOOpt = dualOpt`.
4. A concrete genuinely stochastic witness (`exists_nondegenerate_regularDualInstance`,
   `nonvacuity_calibration_theorem`) on $([0, 1], \lambda)$ with a Bernoulli Markov kernel.

## Main declarations

* `Papers.arxiv_2609_11524.hypographCorrespondence`,
  `Papers.arxiv_2609_11524.isCompact_hypographCorrespondence`,
  `Papers.arxiv_2609_11524.nullMeasurableSet_preimage_hypographCorrespondence`.
* `Papers.arxiv_2609_11524.IsRegularDualInstance`,
  `Papers.arxiv_2609_11524.IsRegularDualInstance.of_upperSemicontinuousOn_utility`,
  `Papers.arxiv_2609_11524.IsRegularDualInstance.of_continuousOn_utility`,
  `Papers.arxiv_2609_11524.isCompact_and_convex_aumannIntegral_hypographCorrespondence`.
* `Papers.arxiv_2609_11524.exists_measurable_jointArgmax`,
  `Papers.arxiv_2609_11524.aumannIntegral_hypograph_le_dualObj`,
  `Papers.arxiv_2609_11524.calibration_strong_duality`,
  `Papers.arxiv_2609_11524.calibration_strong_duality_of_hypotheses`,
  `Papers.arxiv_2609_11524.reducedOpt_eq_sSup_aumannIntegral_hypographCorrespondence`,
  `Papers.arxiv_2609_11524.calibration_radpo_certificate_recovery`,
  `Papers.arxiv_2609_11524.calibration_radpo_strong_duality_univ`.
* `Papers.arxiv_2609_11524.exists_nondegenerate_regularDualInstance`,
  `Papers.arxiv_2609_11524.nonvacuity_calibration_theorem`.

## Source correspondence

* Section 3, Theorem 1 and Eq. (10):
  `calibration_strong_duality`, `calibration_strong_duality_of_hypotheses`,
  `exists_measurable_jointArgmax`.
* Appendix B: `hypographCorrespondence`, `IsRegularDualInstance`,
  `isCompact_and_convex_aumannIntegral_hypographCorrespondence`,
  `reducedOpt_eq_sSup_aumannIntegral_hypographCorrespondence`,
  `calibration_radpo_certificate_recovery`, `calibration_radpo_strong_duality_univ`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2609_11524

section HypographBasics

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The hypograph correspondence
$\Gamma(x) = \{(\mathbf{t}, r) \in (\mathrm{Fin}\,K \to \mathbb{R}) \times \mathbb{R} :
\exists a \in \mathcal{A},\; \mathbf{t} \in \mathcal{T} \land 0 \le r \le G(x, a, \mathbf{t})\}$
associated with the weighted conditional utility quantile objective $G$. -/
def hypographCorrespondence (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ) (Aset : Set A)
    {K : ℕ} (w : Fin K → ℝ) (x : X) : Set ((Fin K → ℝ) × ℝ) :=
  {p : (Fin K → ℝ) × ℝ | ∃ a ∈ Aset, p.1 ∈ orderedCoverageSet K ∧
    0 ≤ p.2 ∧ p.2 ≤ weightedQuantileObj κ u umax w x a p.1}

theorem hypographCorrespondence_def (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ) (Aset : Set A)
    {K : ℕ} (w : Fin K → ℝ) (x : X) :
    hypographCorrespondence κ u umax Aset w x =
      {p : (Fin K → ℝ) × ℝ | ∃ a ∈ Aset, p.1 ∈ orderedCoverageSet K ∧
        0 ≤ p.2 ∧ p.2 ≤ weightedQuantileObj κ u umax w x a p.1} := by rfl

@[simp, grind =]
theorem mem_hypographCorrespondence_iff {κ : Kernel X Y} {u : A → Y → ℝ} {umax : ℝ}
    {Aset : Set A} {K : ℕ} {w : Fin K → ℝ} {x : X} {p : (Fin K → ℝ) × ℝ} :
    p ∈ hypographCorrespondence κ u umax Aset w x ↔
      ∃ a ∈ Aset, p.1 ∈ orderedCoverageSet K ∧
        0 ≤ p.2 ∧ p.2 ≤ weightedQuantileObj κ u umax w x a p.1 := Iff.rfl

theorem zero_mem_hypographCorrespondence (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {Aset : Set A} (hA : Aset.Nonempty) {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (x : X) :
    ((0 : Fin K → ℝ), (0 : ℝ)) ∈ hypographCorrespondence κ u umax Aset w x := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact ⟨a₀, ha₀, zero_mem_orderedCoverageSet K, le_rfl,
    weightedQuantileObj_nonneg κ u umax hw x a₀ 0⟩

theorem hypographCorrespondence_nonempty (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    {Aset : Set A} (hA : Aset.Nonempty) {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (x : X) : (hypographCorrespondence κ u umax Aset w x).Nonempty :=
  ⟨(0, 0), zero_mem_hypographCorrespondence κ u umax hA hw x⟩

theorem norm_le_of_mem_hypographCorrespondence {κ : Kernel X Y} {u : A → Y → ℝ} {umax : ℝ}
    (humax : 0 ≤ umax) {Aset : Set A} {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w)
    {x : X} {p : (Fin K → ℝ) × ℝ} (hp : p ∈ hypographCorrespondence κ u umax Aset w x) :
    ‖p‖ ≤ 1 + umax := by
  rcases hp with ⟨a, _, ht, hr0, hr_le⟩
  have ht' := mem_orderedCoverageSet_iff.mp ht
  have hnorm_t : ‖p.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    rw [Real.norm_of_nonneg (ht'.1 k).1]; exact (ht'.1 k).2
  have hnorm_r : ‖p.2‖ ≤ umax := by
    rw [Real.norm_of_nonneg hr0]; exact hr_le.trans (weightedQuantileObj_le_umax κ u humax hw x a _)
  rw [Prod.norm_def]; exact max_le (by linarith) (by linarith)

end HypographBasics

section CalibrationTheorem

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]

private theorem integrable_prod_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → E × F} :
    Integrable f μ ↔ Integrable (fun x ↦ (f x).1) μ ∧ Integrable (fun x ↦ (f x).2) μ := by
  simp_rw [← memLp_one_iff_integrable, memLp_prod_iff]

private theorem fst_integral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure X} {f : X → E × F} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).1 = ∫ x, (f x).1 ∂μ :=
  ((ContinuousLinearMap.fst ℝ E F).integral_comp_comm hf).symm

private theorem snd_integral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure X} {f : X → E × F} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).2 = ∫ x, (f x).2 ∂μ :=
  ((ContinuousLinearMap.snd ℝ E F).integral_comp_comm hf).symm

/-- Regularity conditions for multi-level Lagrangian calibration strong duality: atomless
probability measure $P_X$, Markov kernel $\kappa$, nonempty compact action set
$\mathcal{A} \subseteq A$ in a Polish Borel space, bounded utility
$u : A \times Y \to [0, u_{\max}]$, outage level sequence $\boldsymbol{\alpha}$, simplex weights
$\mathbf{w}$, joint measurability of $G$, and $P_X$-almost-everywhere upper semicontinuity of
$G(x, \cdot)$ on $\mathcal{A} \times \mathcal{T}$. -/
structure IsRegularDualInstance (P_X : Measure X) (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ)
    (Aset : Set A) {K : ℕ} (α w : Fin K → ℝ) : Prop where
  /-- The marginal input distribution $P_X$ is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P_X
  /-- The marginal input distribution $P_X$ is atomless (non-atomic). -/
  isAtomless : IsAtomless P_X
  /-- The conditional state distribution $\kappa$ is a Markov kernel. -/
  isMarkovKernel : IsMarkovKernel κ
  /-- The action set $\mathcal{A}$ is nonempty. -/
  aSet_nonempty : Aset.Nonempty
  /-- The action set $\mathcal{A}$ is compact. -/
  aSet_compact : IsCompact Aset
  /-- The utility function $u$ takes values in $[0, u_{\max}]$. -/
  boundedUtility : IsBoundedUtility u umax
  /-- The utility upper bound $u_{\max}$ is nonnegative. -/
  umax_nonneg : 0 ≤ umax
  /-- The target outage levels satisfy $1 > \alpha_1 \ge \cdots \ge \alpha_K > 0$. -/
  outageLevelSeq : IsOutageLevelSeq α
  /-- The weights satisfy $w_k \ge 0$ and $\sum_{k=1}^K w_k = 1$. -/
  simplexWeight : IsSimplexWeight w
  /-- Joint measurability of $(x, a, \mathbf{t}) \mapsto \sum_{k=1}^K w_k Q_{t_k}(x; a)$. -/
  measurable_weightedQuantileObj :
    Measurable (fun q : X × (A × (Fin K → ℝ)) ↦ weightedQuantileObj κ u umax w q.1 q.2.1 q.2.2)
  /-- $P_X$-a.e. upper semicontinuity of $G(x, \cdot)$ on $\mathcal{A} \times \mathcal{T}$. -/
  usc_weightedQuantileObj :
    ∀ᵐ x ∂P_X, UpperSemicontinuousOn
      (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
      (Aset ×ˢ orderedCoverageSet K)

omit [BorelSpace A] in
/-- Automatic verification of `IsRegularDualInstance` from primitive assumptions on $u$: whenever
$u : A \times Y \to [0, u_{\max}]$ is jointly measurable and $a \mapsto u(a, y)$ is upper
semicontinuous on $\mathcal{A}$ for every $y \in Y$, both joint measurability and upper
semicontinuity of $G(x, a, \mathbf{t})$ hold at every input $x \in X$. -/
theorem IsRegularDualInstance.of_upperSemicontinuousOn_utility
    (P_X : Measure X) [IsProbabilityMeasure P_X] [IsAtomless P_X]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (hu_meas : Measurable (Function.uncurry u))
    {Aset : Set A} (hA_ne : Aset.Nonempty) (hA_comp : IsCompact Aset)
    (hu_usc : ∀ y : Y, UpperSemicontinuousOn (fun a : A ↦ u a y) Aset)
    {K : ℕ} {α w : Fin K → ℝ} (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    IsRegularDualInstance P_X κ u umax Aset α w :=
  ⟨inferInstance, inferInstance, inferInstance, hA_ne, hA_comp, hu, humax, hα, hw,
    Papers.arxiv_2609_11524.measurable_weightedQuantileObj κ hu humax hu_meas w,
    Filter.Eventually.of_forall fun x ↦ upperSemicontinuousOn_weightedQuantileObj κ hu humax
      (fun _ _ ↦ hu_meas.comp (measurable_const.prodMk measurable_id)) hu_usc hw.nonneg x⟩

omit [BorelSpace A] in
/-- Specialization of `IsRegularDualInstance.of_upperSemicontinuousOn_utility` when
$a \mapsto u(a, y)$ is continuous on $\mathcal{A}$ for every $y \in Y$. -/
theorem IsRegularDualInstance.of_continuousOn_utility
    (P_X : Measure X) [IsProbabilityMeasure P_X] [IsAtomless P_X]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    (hu_meas : Measurable (Function.uncurry u))
    {Aset : Set A} (hA_ne : Aset.Nonempty) (hA_comp : IsCompact Aset)
    (hu_cont : ∀ y : Y, ContinuousOn (fun a : A ↦ u a y) Aset)
    {K : ℕ} {α w : Fin K → ℝ} (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    IsRegularDualInstance P_X κ u umax Aset α w :=
  IsRegularDualInstance.of_upperSemicontinuousOn_utility P_X κ hu humax hu_meas hA_ne hA_comp
    (fun y ↦ (hu_cont y).upperSemicontinuousOn) hα hw

/-- For any upper semicontinuous function $f : Z \to \mathbb{R}$, the hypograph
$\{(z, r) \in Z \times \mathbb{R} : r \le f(z)\}$ is closed in $Z \times \mathbb{R}$. -/
private theorem isClosed_hypograph_of_upperSemicontinuous {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ} (hf : UpperSemicontinuous f) :
    IsClosed {q : Z × ℝ | q.2 ≤ f q.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨z₀, r₀⟩ hnot
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hnot
  obtain ⟨c, hfc, hcr⟩ := exists_between hnot
  refine ⟨{z : Z | f z < c} ×ˢ Set.Ioi c, ?_, (hf.isOpen_preimage c).prod isOpen_Ioi, ⟨hfc, hcr⟩⟩
  rintro ⟨z, r⟩ ⟨hz, hr⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  exact lt_trans hz hr

omit [MeasurableSpace X] [MeasurableSpace Y] [PolishSpace A] [MeasurableSpace A] [BorelSpace A] in
private theorem isCompact_hypograph_of_usc {Aset : Set A} (hA_comp : IsCompact Aset)
    {K : ℕ} {umax : ℝ} {g : A → (Fin K → ℝ) → ℝ}
    (hg_le : ∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K, g a t ≤ umax)
    (hg_usc : UpperSemicontinuousOn (fun p : A × (Fin K → ℝ) ↦ g p.1 p.2)
      (Aset ×ˢ orderedCoverageSet K)) :
    IsCompact {p : (Fin K → ℝ) × ℝ | ∃ a ∈ Aset, p.1 ∈ orderedCoverageSet K ∧
      0 ≤ p.2 ∧ p.2 ≤ g a p.1} := by
  let D : Set (A × (Fin K → ℝ)) := Aset ×ˢ orderedCoverageSet K
  have hD_comp : IsCompact D := hA_comp.prod (isCompact_orderedCoverageSet K)
  have : CompactSpace ↥D := isCompact_iff_compactSpace.mp hD_comp
  have hf_usc : UpperSemicontinuous (D.domRestrict (fun p : A × (Fin K → ℝ) ↦ g p.1 p.2)) :=
    upperSemicontinuousOn_iff_restrict.mpr hg_usc
  have hsub_comp :
      IsCompact ((Set.univ ×ˢ Set.Icc (0 : ℝ) umax) ∩
        {q : ↥D × ℝ | q.2 ≤ D.domRestrict (fun p : A × (Fin K → ℝ) ↦ g p.1 p.2) q.1}) :=
    (isCompact_univ.prod isCompact_Icc).inter_right
      (isClosed_hypograph_of_upperSemicontinuous hf_usc)
  have himg :
      (fun q : ↥D × ℝ ↦ (q.1.1.2, q.2)) ''
        ((Set.univ ×ˢ Set.Icc (0 : ℝ) umax) ∩
          {q : ↥D × ℝ | q.2 ≤ D.domRestrict (fun p : A × (Fin K → ℝ) ↦ g p.1 p.2) q.1}) =
        {p : (Fin K → ℝ) × ℝ | ∃ a ∈ Aset, p.1 ∈ orderedCoverageSet K ∧
          0 ≤ p.2 ∧ p.2 ≤ g a p.1} := by
    ext ⟨t, r⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, Set.mem_Icc, true_and,
      Set.mem_ofPred_eq, Set.domRestrict_apply, Prod.exists, Subtype.exists, Prod.mk.injEq, D]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, t', ⟨ha, ht'⟩, r', ⟨⟨hr'0, _⟩, hr'_le⟩, rfl, rfl⟩
      exact ⟨a, ha, ht', hr'0, hr'_le⟩
    · rintro ⟨a, ha, ht, hr0, hr_le⟩
      exact ⟨a, t, ⟨ha, ht⟩, r, ⟨⟨hr0, hr_le.trans (hg_le a ha t ht)⟩, hr_le⟩, rfl, rfl⟩
  rw [← himg]
  exact hsub_comp.image
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

omit [PolishSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- Every fiber $\Gamma(x)$ of the hypograph correspondence is compact whenever $\mathcal{A}$ is
compact and $(a, \mathbf{t}) \mapsto G(x, a, \mathbf{t})$ is upper semicontinuous on
$\mathcal{A} \times \mathcal{T}$. -/
theorem isCompact_hypographCorrespondence (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ}
    (humax : 0 ≤ umax) {Aset : Set A} (hA_comp : IsCompact Aset)
    {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w) (x : X)
    (hG_usc : UpperSemicontinuousOn
      (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
      (Aset ×ˢ orderedCoverageSet K)) :
    IsCompact (hypographCorrespondence κ u umax Aset w x) :=
  isCompact_hypograph_of_usc hA_comp
    (fun a _ t _ ↦ weightedQuantileObj_le_umax κ u humax hw x a t) hG_usc

private theorem nullMeasurableSet_preimage_hypograph_gen (P_X : Measure X) [SFinite P_X]
    {Aset : Set A} (hA_comp : IsCompact Aset) {K : ℕ}
    {G : X → A → (Fin K → ℝ) → ℝ}
    (hG_meas : Measurable (fun q : X × (A × (Fin K → ℝ)) ↦ G q.1 q.2.1 q.2.2))
    {B : Set ((Fin K → ℝ) × ℝ)} (hB : MeasurableSet B) :
    NullMeasurableSet
      (SetValuedMap.preimage
        (fun x : X ↦ {p : (Fin K → ℝ) × ℝ | ∃ a ∈ Aset, p.1 ∈ orderedCoverageSet K ∧
          0 ≤ p.2 ∧ p.2 ≤ G x a p.1}) B) P_X := by
  let H : Set (X × (((Fin K → ℝ) × ℝ) × A)) :=
    {q | q.2.2 ∈ Aset ∧ q.2.1.1 ∈ orderedCoverageSet K ∧
      0 ≤ q.2.1.2 ∧ q.2.1.2 ≤ G q.1 q.2.2 q.2.1.1}
  have h1 : MeasurableSet {q : X × (((Fin K → ℝ) × ℝ) × A) | q.2.2 ∈ Aset} :=
    (measurable_snd.comp measurable_snd) hA_comp.isClosed.measurableSet
  have h2 : MeasurableSet {q : X × (((Fin K → ℝ) × ℝ) × A) | q.2.1.1 ∈ orderedCoverageSet K} :=
    (measurable_fst.comp (measurable_fst.comp measurable_snd))
      (isClosed_orderedCoverageSet K).measurableSet
  have h3 : MeasurableSet {q : X × (((Fin K → ℝ) × ℝ) × A) | 0 ≤ q.2.1.2} :=
    measurableSet_le measurable_const (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hπ : Measurable (fun q : X × (((Fin K → ℝ) × ℝ) × A) ↦ (q.1, (q.2.2, q.2.1.1))) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have h4 : MeasurableSet {q : X × (((Fin K → ℝ) × ℝ) × A) | q.2.1.2 ≤ G q.1 q.2.2 q.2.1.1} :=
    measurableSet_le (measurable_snd.comp (measurable_fst.comp measurable_snd)) (hG_meas.comp hπ)
  have hcongr :
      (fun x : X ↦ {p : (Fin K → ℝ) × ℝ | ∃ a ∈ Aset, p.1 ∈ orderedCoverageSet K ∧
        0 ≤ p.2 ∧ p.2 ≤ G x a p.1}) =
      fun x : X ↦ {p : (Fin K → ℝ) × ℝ | ∃ a : A, (x, (p, a)) ∈ H} := by
    ext x p
    simp [H]
  rw [hcongr]
  exact nullMeasurableSet_preimage_of_measurableSet_prod P_X (h1.inter (h2.inter (h3.inter h4))) hB

/-- Every Borel lower-inverse preimage $\Gamma^{-1}(B)$ of the hypograph correspondence is
$P_X$-null measurable via the Measurable Projection Theorem. -/
theorem nullMeasurableSet_preimage_hypographCorrespondence (P_X : Measure X) [SFinite P_X]
    (κ : Kernel X Y) (u : A → Y → ℝ) (umax : ℝ) {Aset : Set A} (hA_comp : IsCompact Aset)
    {K : ℕ} (w : Fin K → ℝ)
    (hG_meas : Measurable (fun q : X × (A × (Fin K → ℝ)) ↦
      weightedQuantileObj κ u umax w q.1 q.2.1 q.2.2))
    {B : Set ((Fin K → ℝ) × ℝ)} (hB : MeasurableSet B) :
    NullMeasurableSet (SetValuedMap.preimage (hypographCorrespondence κ u umax Aset w) B) P_X :=
  nullMeasurableSet_preimage_hypograph_gen P_X hA_comp hG_meas hB

omit [PolishSpace A] [BorelSpace A] in
/-- Extract a measurable $P_X$-null set $N$ outside which $G(x, \cdot)$ is upper semicontinuous on
$\mathcal{A} \times \mathcal{T}$, so that zeroing out $G$ on $N$ yields a jointly measurable,
everywhere upper semicontinuous regularization. -/
private theorem exists_measurable_null_usc_regularization {P_X : Measure X} {κ : Kernel X Y}
    {u : A → Y → ℝ} {umax : ℝ} {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Aset α w) :
    ∃ (N : Set X) (G_reg : X → A → (Fin K → ℝ) → ℝ),
      MeasurableSet N ∧ P_X N = 0 ∧
      (∀ x ∉ N, UpperSemicontinuousOn
        (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
        (Aset ×ˢ orderedCoverageSet K)) ∧
      (∀ x ∉ N, ∀ a t, G_reg x a t = weightedQuantileObj κ u umax w x a t) ∧
      Measurable (fun q : X × (A × (Fin K → ℝ)) ↦ G_reg q.1 q.2.1 q.2.2) ∧
      (∀ x : X, UpperSemicontinuousOn (fun p : A × (Fin K → ℝ) ↦ G_reg x p.1 p.2)
        (Aset ×ˢ orderedCoverageSet K)) ∧
      (∀ x a t, 0 ≤ G_reg x a t ∧ G_reg x a t ≤ umax) := by
  classical
  let D : Set (A × (Fin K → ℝ)) := Aset ×ˢ orderedCoverageSet K
  let B : Set X := {x : X | ¬ UpperSemicontinuousOn
    (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2) D}
  have hB_null : P_X B = 0 := ae_iff.mp hreg.usc_weightedQuantileObj
  let N : Set X := toMeasurable P_X B
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable P_X B
  have hN_null : P_X N = 0 := by rw [measure_toMeasurable, hB_null]
  have hN_usc : ∀ x ∉ N, UpperSemicontinuousOn
      (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2) D :=
    fun x hxN ↦ by by_contra hnot; exact hxN (subset_toMeasurable P_X B hnot)
  let G_reg : X → A → (Fin K → ℝ) → ℝ :=
    fun x a t ↦ if x ∈ N then 0 else weightedQuantileObj κ u umax w x a t
  have hG_reg_meas : Measurable (fun q : X × (A × (Fin K → ℝ)) ↦ G_reg q.1 q.2.1 q.2.2) :=
    Measurable.ite (measurable_fst hN_meas) measurable_const hreg.measurable_weightedQuantileObj
  have hG_reg_usc : ∀ x : X,
      UpperSemicontinuousOn (fun p : A × (Fin K → ℝ) ↦ G_reg x p.1 p.2) D := fun x ↦ by
    by_cases hx : x ∈ N
    · have hconst : (fun p : A × (Fin K → ℝ) ↦ G_reg x p.1 p.2) = fun _ ↦ 0 := by
        ext p; simp [G_reg, hx]
      rw [hconst]; exact continuousOn_const.upperSemicontinuousOn
    · have heq : (fun p : A × (Fin K → ℝ) ↦ G_reg x p.1 p.2) =
          fun p ↦ weightedQuantileObj κ u umax w x p.1 p.2 := by ext p; simp [G_reg, hx]
      rw [heq]; exact hN_usc x hx
  have hG_reg_bdd : ∀ x a t, 0 ≤ G_reg x a t ∧ G_reg x a t ≤ umax := fun x a t ↦ by
    dsimp [G_reg]
    split_ifs
    · exact ⟨le_rfl, hreg.umax_nonneg⟩
    · exact ⟨weightedQuantileObj_nonneg κ u umax hreg.simplexWeight.nonneg x a t,
        weightedQuantileObj_le_umax κ u hreg.umax_nonneg hreg.simplexWeight x a t⟩
  exact ⟨N, G_reg, hN_meas, hN_null, hN_usc,
    fun x hxN a t ↦ by dsimp [G_reg]; rw [ite_eq_right hxN],
    hG_reg_meas, hG_reg_usc, hG_reg_bdd⟩

/-- Under `IsRegularDualInstance` (requiring upper semicontinuity only $P_X$-almost everywhere),
the Aumann integral $\mathcal{S} = \int \Gamma(x)\,dP_X(x) \subseteq
(\mathrm{Fin}\,K \to \mathbb{R}) \times \mathbb{R}$ of the hypograph correspondence is nonempty,
compact, and convex. -/
theorem isCompact_and_convex_aumannIntegral_hypographCorrespondence {P_X : Measure X}
    {κ : Kernel X Y} {u : A → Y → ℝ} {umax : ℝ} {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Aset α w) :
    (aumannIntegral P_X (hypographCorrespondence κ u umax Aset w)).Nonempty ∧
      IsCompact (aumannIntegral P_X (hypographCorrespondence κ u umax Aset w)) ∧
      Convex ℝ (aumannIntegral P_X (hypographCorrespondence κ u umax Aset w)) := by
  have : IsProbabilityMeasure P_X := hreg.isProbabilityMeasure
  have : IsAtomless P_X := hreg.isAtomless
  obtain ⟨N, G_reg, _, hN_null, _, hG_reg_eq, hG_reg_meas, hG_reg_usc, hG_reg_bdd⟩ :=
    exists_measurable_null_usc_regularization hreg
  let Γ_reg : X → Set ((Fin K → ℝ) × ℝ) := fun x ↦
    {p : (Fin K → ℝ) × ℝ | ∃ a ∈ Aset, p.1 ∈ orderedCoverageSet K ∧
      0 ≤ p.2 ∧ p.2 ≤ G_reg x a p.1}
  have hΓ_ne : ∀ x : X, (hypographCorrespondence κ u umax Aset w x).Nonempty :=
    fun x ↦ hypographCorrespondence_nonempty κ u umax hreg.aSet_nonempty hreg.simplexWeight.nonneg x
  have hΓ_reg_ne : ∀ x : X, (Γ_reg x).Nonempty := fun x ↦ by
    obtain ⟨a₀, ha₀⟩ := hreg.aSet_nonempty
    exact ⟨(0, 0), a₀, ha₀, zero_mem_orderedCoverageSet K, le_rfl, (hG_reg_bdd x a₀ 0).1⟩
  have hΓ_ae_eq : ∀ᵐ x ∂P_X, hypographCorrespondence κ u umax Aset w x = Γ_reg x := by
    have hnotN : ∀ᵐ x ∂P_X, x ∉ N := by rw [ae_iff]; simpa using hN_null
    filter_upwards [hnotN] with x hxN
    ext p
    simp [hypographCorrespondence, Γ_reg, hG_reg_eq x hxN]
  have haumann_eq : aumannIntegral P_X (hypographCorrespondence κ u umax Aset w) =
      aumannIntegral P_X Γ_reg :=
    aumannIntegral_congr_ae hΓ_ne hΓ_reg_ne hΓ_ae_eq
  rw [haumann_eq]
  have hcomp : ∀ x : X, IsCompact (Γ_reg x) := fun x ↦
    isCompact_hypograph_of_usc hreg.aSet_compact (fun a _ t _ ↦ (hG_reg_bdd x a t).2) (hG_reg_usc x)
  have hnull : ∀ U : Set ((Fin K → ℝ) × ℝ), IsOpen U →
      NullMeasurableSet (SetValuedMap.preimage Γ_reg U) P_X := fun _ hU ↦
    nullMeasurableSet_preimage_hypograph_gen P_X hreg.aSet_compact hG_reg_meas hU.measurableSet
  have hbound : ∃ g : X → ℝ, Integrable g P_X ∧ ∀ x : X, ∀ v ∈ Γ_reg x, ‖v‖ ≤ g x := by
    refine ⟨fun _ ↦ 1 + umax, integrable_const (1 + umax), fun x p hp ↦ ?_⟩
    rcases hp with ⟨a, _, ht, hr0, hr_le⟩
    have ht' := mem_orderedCoverageSet_iff.mp ht
    have hnorm_t : ‖p.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
      rw [Real.norm_of_nonneg (ht'.1 k).1]; exact (ht'.1 k).2
    have hnorm_r : ‖p.2‖ ≤ umax := by
      rw [Real.norm_of_nonneg hr0]; exact hr_le.trans (hG_reg_bdd x a p.1).2
    rw [Prod.norm_def]; dsimp only
    exact max_le (by linarith [hreg.umax_nonneg]) (by linarith)
  exact ⟨isAumannIntegrable_of_nullMeasurableSet_preimage hΓ_reg_ne (fun x ↦ (hcomp x).isClosed)
      hnull hbound,
    isCompact_and_convex_aumannIntegral_of_nullMeasurableSet_preimage P_X hcomp hnull hbound⟩

/-- Sum of an upper semicontinuous function on $s$ and a continuous function is upper
semicontinuous on $s$. -/
private theorem upperSemicontinuousOn_add_continuous {Z : Type*} [TopologicalSpace Z]
    {f g : Z → ℝ} {s : Set Z} (hf : UpperSemicontinuousOn f s) (hg : Continuous g) :
    UpperSemicontinuousOn (fun z ↦ f z + g z) s := by
  intro z₀ hz₀ c hc
  change f z₀ + g z₀ < c at hc
  obtain ⟨d, hfd, hdc⟩ := exists_between (lt_sub_iff_add_lt.mpr hc)
  have h1 : ∀ᶠ z in 𝓝[s] z₀, f z < d := hf z₀ hz₀ d hfd
  have h2 : ∀ᶠ z in 𝓝[s] z₀, g z < c - d :=
    hg.continuousWithinAt.eventually (isOpen_Iio.mem_nhds (lt_sub_comm.mp hdc))
  filter_upwards [h1, h2] with z hfz hgz
  linarith

omit [PolishSpace A] [MeasurableSpace A] [BorelSpace A] in
private theorem exists_pointwiseLagrangian_argmax_of_usc
    (κ : Kernel X Y) (u : A → Y → ℝ) {umax : ℝ} (humax : 0 ≤ umax)
    {Aset : Set A} (hA_ne : Aset.Nonempty) (hA_comp : IsCompact Aset)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) (β : Fin K → ℝ) {x : X}
    (husc : UpperSemicontinuousOn
      (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
      (Aset ×ˢ orderedCoverageSet K)) :
    ∃ p ∈ Aset ×ˢ orderedCoverageSet K,
      pointwiseLagrangian κ u umax w β x p.1 p.2 = pointwiseDualSup κ u umax Aset w β x := by
  let D : Set (A × (Fin K → ℝ)) := Aset ×ˢ orderedCoverageSet K
  have hD_ne : D.Nonempty := hA_ne.prod (orderedCoverageSet_nonempty K)
  have hD_comp : IsCompact D := hA_comp.prod (isCompact_orderedCoverageSet K)
  have hlin_cont : Continuous (fun p : A × (Fin K → ℝ) ↦ ∑ k : Fin K, β k * p.2 k) := by fun_prop
  have hfn : (fun p : A × (Fin K → ℝ) ↦ pointwiseLagrangian κ u umax w β x p.1 p.2) =
      fun p ↦ weightedQuantileObj κ u umax w x p.1 p.2 + ∑ k : Fin K, β k * p.2 k :=
    funext fun p ↦ pointwiseLagrangian_eq_weightedQuantileObj_add κ u umax w β x p.1 p.2
  have hL_usc : UpperSemicontinuousOn
      (fun p : A × (Fin K → ℝ) ↦ pointwiseLagrangian κ u umax w β x p.1 p.2) D := by
    rw [hfn]; exact upperSemicontinuousOn_add_continuous husc hlin_cont
  obtain ⟨p, hpD, hp_max⟩ := hL_usc.exists_isMaxOn hD_ne hD_comp
  refine ⟨p, hpD, le_antisymm (le_pointwiseDualSup κ u humax hw β x hpD.1 hpD.2) ?_⟩
  rw [pointwiseDualSup_def]
  refine csSup_le (hD_ne.image _) ?_
  rintro _ ⟨q, hqD, rfl⟩
  exact hp_max hqD

/-- **Measurable pointwise argmax selection for the decoupled Lagrangian**: Under
`IsRegularDualInstance`, for every multiplier vector $\boldsymbol{\beta} : \mathrm{Fin}\,K \to
\mathbb{R}$, there exist an a.e.-measurable pair $(a^*, \mathbf{t}^*)$ and a Borel-measurable pair
$(a^*_0, \mathbf{t}^*_0)$ with $(a^*, \mathbf{t}^*) =^{\text{a.e.}} (a^*_0, \mathbf{t}^*_0)$ such
that $(a^*_0, \mathbf{t}^*_0)$ solves the input-wise Lagrangian maximization $P_X$-almost
everywhere and $(a^*, \mathbf{t}^*)$ solves it at every $x \in \mathcal{X}$ where
$G(x, \cdot)$ is upper semicontinuous on $\mathcal{A} \times \mathcal{T}$ (hence $P_X$-a.e., and
everywhere when upper semicontinuity holds for all $x$). -/
theorem exists_measurable_jointArgmax {P_X : Measure X} {κ : Kernel X Y} {u : A → Y → ℝ}
    {umax : ℝ} {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Aset α w) (β : Fin K → ℝ) :
    ∃ (aStar aStar₀ : X → A) (tStar tStar₀ : Fin K → X → ℝ),
      AEMeasurable aStar P_X ∧ Measurable aStar₀ ∧ aStar =ᵐ[P_X] aStar₀ ∧
      (∀ k : Fin K, AEMeasurable (tStar k) P_X ∧ Measurable (tStar₀ k) ∧
        tStar k =ᵐ[P_X] tStar₀ k ∧ Integrable (tStar k) P_X) ∧
      (∀ x : X, aStar x ∈ Aset ∧ (fun k ↦ tStar k x) ∈ orderedCoverageSet K) ∧
      (∀ x : X, aStar₀ x ∈ Aset ∧ (fun k ↦ tStar₀ k x) ∈ orderedCoverageSet K) ∧
      (∀ᵐ x ∂P_X,
        (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
          pointwiseLagrangian κ u umax w β x a t ≤
            pointwiseLagrangian κ u umax w β x (aStar₀ x) (fun k ↦ tStar₀ k x)) ∧
        pointwiseLagrangian κ u umax w β x (aStar₀ x) (fun k ↦ tStar₀ k x) =
          pointwiseDualSup κ u umax Aset w β x) ∧
      (∀ x : X,
        UpperSemicontinuousOn
          (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
          (Aset ×ˢ orderedCoverageSet K) →
        (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
          pointwiseLagrangian κ u umax w β x a t ≤
            pointwiseLagrangian κ u umax w β x (aStar x) (fun k ↦ tStar k x)) ∧
        pointwiseLagrangian κ u umax w β x (aStar x) (fun k ↦ tStar k x) =
          pointwiseDualSup κ u umax Aset w β x) ∧
      Integrable (pointwiseDualSup κ u umax Aset w β) P_X ∧
      Integrable (fun x ↦ weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x)) P_X ∧
      ((fun k ↦ ∫ x, tStar k x ∂P_X), reducedObj P_X κ u umax w aStar tStar) ∈
        aumannIntegral P_X (hypographCorrespondence κ u umax Aset w) ∧
      dualObj P_X κ u umax Aset α w β =
        reducedObj P_X κ u umax w aStar tStar +
          ∑ k : Fin K, β k * ((∫ x, tStar k x ∂P_X) - (1 - α k)) := by
  classical
  have : IsProbabilityMeasure P_X := hreg.isProbabilityMeasure
  obtain ⟨N, G_reg, _, hN_null, _, hG_reg_eq, hG_reg_meas, hG_reg_usc, _⟩ :=
    exists_measurable_null_usc_regularization hreg
  let D : Set (A × (Fin K → ℝ)) := Aset ×ˢ orderedCoverageSet K
  have hD_ne : D.Nonempty := hreg.aSet_nonempty.prod (orderedCoverageSet_nonempty K)
  have hD_comp : IsCompact D := hreg.aSet_compact.prod (isCompact_orderedCoverageSet K)
  let L_reg : X → A × (Fin K → ℝ) → ℝ :=
    fun x p ↦ G_reg x p.1 p.2 + ∑ k : Fin K, β k * p.2 k
  have hlin_cont : Continuous (fun p : A × (Fin K → ℝ) ↦ ∑ k : Fin K, β k * p.2 k) := by fun_prop
  have hL_reg_meas : Measurable (Function.uncurry L_reg) :=
    hG_reg_meas.add (hlin_cont.measurable.comp measurable_snd)
  have hL_reg_usc : ∀ x : X, UpperSemicontinuousOn (L_reg x) D := fun x ↦
    upperSemicontinuousOn_add_continuous (hG_reg_usc x) hlin_cont
  obtain ⟨σ_reg, σ₀, _, hσ₀_meas, hσ_reg_D, hσ₀_D, _, hσ_reg_sup, hσ_reg_eq, _, _⟩ :=
    exists_measurable_argmax_of_upperSemicontinuousOn P_X hD_ne hD_comp hL_reg_meas hL_reg_usc
  let aStar₀ : X → A := fun x ↦ (σ₀ x).1
  let tStar₀ : Fin K → X → ℝ := fun k x ↦ (σ₀ x).2 k
  have haStar₀_meas : Measurable aStar₀ := measurable_fst.comp hσ₀_meas
  have htStar₀_meas : ∀ k : Fin K, Measurable (tStar₀ k) :=
    fun k ↦ ((measurable_pi_apply k).comp measurable_snd).comp hσ₀_meas
  have hnotN : ∀ᵐ x ∂P_X, x ∉ N := by rw [ae_iff]; simpa using hN_null
  have hσ₀_sup_ae : ∀ᵐ x ∂P_X,
      pointwiseLagrangian κ u umax w β x (aStar₀ x) (fun k ↦ tStar₀ k x) =
        pointwiseDualSup κ u umax Aset w β x := by
    filter_upwards [hnotN, hσ_reg_eq] with x hxN hσx
    have hL_eq : L_reg x = fun p ↦ pointwiseLagrangian κ u umax w β x p.1 p.2 := by
      ext p
      simp [L_reg, pointwiseLagrangian_eq_weightedQuantileObj_add, hG_reg_eq x hxN]
    have hsup_eq : sSup (L_reg x '' D) = pointwiseDualSup κ u umax Aset w β x := by
      rw [hL_eq, pointwiseDualSup_def]
    calc pointwiseLagrangian κ u umax w β x (aStar₀ x) (fun k ↦ tStar₀ k x)
        = L_reg x (σ₀ x) := by
          have heta : (aStar₀ x, fun k ↦ tStar₀ k x) = σ₀ x := rfl
          change pointwiseLagrangian κ u umax w β x (σ₀ x).1 (σ₀ x).2 = L_reg x (σ₀ x)
          rw [hL_eq]
      _ = L_reg x (σ_reg x) := by rw [hσx]
      _ = sSup (L_reg x '' D) := hσ_reg_sup x
      _ = pointwiseDualSup κ u umax Aset w β x := hsup_eq
  have hσ₀_ae_opt : ∀ᵐ x ∂P_X,
      (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
        pointwiseLagrangian κ u umax w β x a t ≤
          pointwiseLagrangian κ u umax w β x (aStar₀ x) (fun k ↦ tStar₀ k x)) ∧
      pointwiseLagrangian κ u umax w β x (aStar₀ x) (fun k ↦ tStar₀ k x) =
        pointwiseDualSup κ u umax Aset w β x := by
    filter_upwards [hσ₀_sup_ae] with x hx
    exact ⟨fun a ha t ht ↦
      (le_pointwiseDualSup κ u hreg.umax_nonneg hreg.simplexWeight.nonneg β x ha ht).trans_eq
        hx.symm, hx⟩
  let σ : X → A × (Fin K → ℝ) := fun x ↦
    if pointwiseLagrangian κ u umax w β x (aStar₀ x) (fun k ↦ tStar₀ k x) =
        pointwiseDualSup κ u umax Aset w β x then σ₀ x
    else if husc : UpperSemicontinuousOn
        (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2) D then
      (exists_pointwiseLagrangian_argmax_of_usc κ u hreg.umax_nonneg hreg.aSet_nonempty
        hreg.aSet_compact hreg.simplexWeight.nonneg β husc).choose
    else σ₀ x
  let aStar : X → A := fun x ↦ (σ x).1
  let tStar : Fin K → X → ℝ := fun k x ↦ (σ x).2 k
  have hσ_ae_eq : σ =ᵐ[P_X] σ₀ := by
    filter_upwards [hσ₀_sup_ae] with x hx
    dsimp only [σ]
    split_ifs
    rfl
  have haStar_eq : aStar =ᵐ[P_X] aStar₀ := hσ_ae_eq.mono fun _ h ↦ congrArg Prod.fst h
  have haStar_ae : AEMeasurable aStar P_X := haStar₀_meas.aemeasurable.congr haStar_eq.symm
  have hσ_D : ∀ x : X, aStar x ∈ Aset ∧ (fun k ↦ tStar k x) ∈ orderedCoverageSet K := fun x ↦ by
    change σ x ∈ D
    dsimp only [σ]
    split_ifs with h1 husc
    · exact hσ₀_D x
    · exact (exists_pointwiseLagrangian_argmax_of_usc κ u hreg.umax_nonneg hreg.aSet_nonempty
        hreg.aSet_compact hreg.simplexWeight.nonneg β husc).choose_spec.1
    · exact hσ₀_D x
  have hStar_usc_opt : ∀ x : X,
      UpperSemicontinuousOn
        (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2) D →
      (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
        pointwiseLagrangian κ u umax w β x a t ≤
          pointwiseLagrangian κ u umax w β x (aStar x) (fun k ↦ tStar k x)) ∧
      pointwiseLagrangian κ u umax w β x (aStar x) (fun k ↦ tStar k x) =
        pointwiseDualSup κ u umax Aset w β x := fun x husc ↦ by
    have hsup_x :
        pointwiseLagrangian κ u umax w β x (aStar x) (fun k ↦ tStar k x) =
          pointwiseDualSup κ u umax Aset w β x := by
      dsimp only [aStar, tStar, σ]
      split_ifs with h1
      · exact h1
      · exact (exists_pointwiseLagrangian_argmax_of_usc κ u hreg.umax_nonneg hreg.aSet_nonempty
          hreg.aSet_compact hreg.simplexWeight.nonneg β husc).choose_spec.2
    exact ⟨fun a ha t ht ↦
      (le_pointwiseDualSup κ u hreg.umax_nonneg hreg.simplexWeight.nonneg β x ha ht).trans_eq
        hsup_x.symm, hsup_x⟩
  have htStar_props : ∀ k : Fin K, AEMeasurable (tStar k) P_X ∧ Measurable (tStar₀ k) ∧
      tStar k =ᵐ[P_X] tStar₀ k ∧ Integrable (tStar k) P_X := fun k ↦ by
    have htk_eq : tStar k =ᵐ[P_X] tStar₀ k :=
      hσ_ae_eq.mono fun _ h ↦ congrFun (congrArg Prod.snd h) k
    have htk_ae : AEMeasurable (tStar k) P_X := (htStar₀_meas k).aemeasurable.congr htk_eq.symm
    have htk_int : Integrable (tStar k) P_X :=
      (integrable_const (1 : ℝ)).mono' htk_ae.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          have ht_ord := mem_orderedCoverageSet_iff.mp (hσ_D x).2
          rw [Real.norm_of_nonneg (ht_ord.1 k).1]
          exact (ht_ord.1 k).2)
    exact ⟨htk_ae, htStar₀_meas k, htk_eq, htk_int⟩
  have hG₀_meas : Measurable (fun x ↦
      weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x)) :=
    hreg.measurable_weightedQuantileObj.comp (measurable_id.prodMk hσ₀_meas)
  have hG_ae_eq : (fun x ↦ weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x)) =ᵐ[P_X]
      fun x ↦ weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x) := by
    filter_upwards [hσ_ae_eq] with x hx
    change weightedQuantileObj κ u umax w x (σ x).1 (σ x).2 =
      weightedQuantileObj κ u umax w x (σ₀ x).1 (σ₀ x).2
    rw [hx]
  have hG_ae : AEMeasurable (fun x ↦
      weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x)) P_X :=
    hG₀_meas.aemeasurable.congr hG_ae_eq.symm
  have hG_int : Integrable (fun x ↦
      weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x)) P_X :=
    (integrable_const umax).mono' hG_ae.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (weightedQuantileObj_nonneg κ u umax hreg.simplexWeight.nonneg x
          (aStar x) (fun k ↦ tStar k x))]
        exact weightedQuantileObj_le_umax κ u hreg.umax_nonneg hreg.simplexWeight x
          (aStar x) (fun k ↦ tStar k x))
  have hsum_int : Integrable (fun x ↦ ∑ k : Fin K, β k * tStar k x) P_X :=
    integrable_finsetSum Finset.univ fun k _ ↦ (htStar_props k).2.2.2.const_mul (β k)
  have hsup_ae_eq : pointwiseDualSup κ u umax Aset w β =ᵐ[P_X]
      fun x ↦ weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x) +
        ∑ k : Fin K, β k * tStar k x := by
    filter_upwards [hreg.usc_weightedQuantileObj] with x husc
    exact (hStar_usc_opt x husc).2.symm.trans
      (pointwiseLagrangian_eq_weightedQuantileObj_add κ u umax w β x (aStar x) (fun k ↦ tStar k x))
  have hsup_int : Integrable (pointwiseDualSup κ u umax Aset w β) P_X :=
    (hG_int.add hsum_int).congr hsup_ae_eq.symm
  have hred_eq : reducedObj P_X κ u umax w aStar tStar =
      ∫ x, weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x) ∂P_X := by
    rw [← rieszIntegralExt_weightedQuantileObj_eq_reducedObj P_X κ u hreg.umax_nonneg
      hreg.simplexWeight.nonneg aStar tStar, rieszIntegralExt_eq_integral hG_int]
  have haumann_mem :
      ((fun k ↦ ∫ x, tStar k x ∂P_X), reducedObj P_X κ u umax w aStar tStar) ∈
        aumannIntegral P_X (hypographCorrespondence κ u umax Aset w) := by
    rw [mem_aumannIntegral_iff]
    let f : X → (Fin K → ℝ) × ℝ :=
      fun x ↦ (fun k ↦ tStar k x, weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x))
    have hf_fst_int : Integrable (fun x ↦ (f x).1) P_X :=
      integrable_pi_iff.mpr fun k ↦ (htStar_props k).2.2.2
    have hf_int : Integrable f P_X := integrable_prod_iff.mpr ⟨hf_fst_int, hG_int⟩
    refine ⟨f, ⟨hf_int, fun x ↦ ⟨aStar x, (hσ_D x).1, (hσ_D x).2,
      weightedQuantileObj_nonneg κ u umax hreg.simplexWeight.nonneg x (aStar x)
        (fun k ↦ tStar k x), le_rfl⟩⟩, ?_⟩
    rw [Prod.ext_iff, fst_integral hf_int, snd_integral hf_int]
    exact ⟨funext fun k ↦ eval_integral (fun i ↦ (htStar_props i).2.2.2) k, hred_eq.symm⟩
  have hdual_eq : dualObj P_X κ u umax Aset α w β =
      reducedObj P_X κ u umax w aStar tStar +
        ∑ k : Fin K, β k * ((∫ x, tStar k x ∂P_X) - (1 - α k)) := by
    rw [dualObj_def, rieszIntegralExt_eq_integral hsup_int, integral_congr_ae hsup_ae_eq,
      integral_add hG_int hsum_int, ← hred_eq,
      integral_finsetSum Finset.univ fun k _ ↦ (htStar_props k).2.2.2.const_mul (β k)]
    have hlin : (∑ k : Fin K, ∫ x, β k * tStar k x ∂P_X) - ∑ k : Fin K, β k * (1 - α k) =
        ∑ k : Fin K, β k * ((∫ x, tStar k x ∂P_X) - (1 - α k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul (β k) (tStar k)]
      ring
    linarith
  exact ⟨aStar, aStar₀, tStar, tStar₀, haStar_ae, haStar₀_meas, haStar_eq, htStar_props,
    hσ_D, hσ₀_D, hσ₀_ae_opt, hStar_usc_opt, hsup_int, hG_int, haumann_mem, hdual_eq⟩

/-- Every point $(m, r)$ in the Aumann integral $\mathcal{S} = \int \Gamma(x)\,dP_X(x)$ satisfies
$r + \sum_{k=1}^K \beta_k (m_k - (1 - \alpha_k)) \le d(\boldsymbol{\beta})$ for any multiplier
vector $\boldsymbol{\beta} : \mathrm{Fin}\,K \to \mathbb{R}$. -/
theorem aumannIntegral_hypograph_le_dualObj {P_X : Measure X} {κ : Kernel X Y} {u : A → Y → ℝ}
    {umax : ℝ} {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Aset α w) (β : Fin K → ℝ)
    {p : (Fin K → ℝ) × ℝ}
    (hp : p ∈ aumannIntegral P_X (hypographCorrespondence κ u umax Aset w)) :
    p.2 + ∑ k : Fin K, β k * (p.1 k - (1 - α k)) ≤ dualObj P_X κ u umax Aset α w β := by
  have : IsProbabilityMeasure P_X := hreg.isProbabilityMeasure
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsup_int, _, _, _⟩ :=
    exists_measurable_jointArgmax hreg β
  rcases hp with ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
  have hf1_int : ∀ k : Fin K, Integrable (fun x ↦ (f x).1 k) P_X :=
    integrable_pi_iff.mp (integrable_prod_iff.mp hf_int).1
  have hf2_int : Integrable (fun x ↦ (f x).2) P_X := (integrable_prod_iff.mp hf_int).2
  have hsum_int : Integrable (fun x ↦ ∑ k : Fin K, β k * (f x).1 k) P_X :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hf1_int k).const_mul (β k)
  have hpt : ∀ x : X, (f x).2 + ∑ k : Fin K, β k * (f x).1 k ≤
      pointwiseDualSup κ u umax Aset w β x := fun x ↦ by
    rcases hf_mem x with ⟨a, ha, ht, _, hr_le⟩
    have h1 : (f x).2 + ∑ k : Fin K, β k * (f x).1 k ≤
        pointwiseLagrangian κ u umax w β x a (f x).1 := by
      rw [pointwiseLagrangian_eq_weightedQuantileObj_add]
      linarith
    exact le_trans h1 (le_pointwiseDualSup κ u hreg.umax_nonneg hreg.simplexWeight.nonneg β x ha ht)
  have hint_le : ∫ x, ((f x).2 + ∑ k : Fin K, β k * (f x).1 k) ∂P_X ≤
      ∫ x, pointwiseDualSup κ u umax Aset w β x ∂P_X :=
    integral_mono (hf2_int.add hsum_int) hsup_int hpt
  rw [integral_add hf2_int hsum_int,
    integral_finsetSum Finset.univ fun k _ ↦ (hf1_int k).const_mul (β k)] at hint_le
  have hfst : ∀ k : Fin K, (∫ x, f x ∂P_X).1 k = ∫ x, (f x).1 k ∂P_X := fun k ↦ by
    rw [fst_integral hf_int, eval_integral hf1_int k]
  rw [dualObj_def, rieszIntegralExt_eq_integral hsup_int, snd_integral hf_int]
  have hlin : ∑ k : Fin K, β k * ((∫ x, f x ∂P_X).1 k - (1 - α k)) =
      (∑ k : Fin K, ∫ x, β k * (f x).1 k ∂P_X) - ∑ k : Fin K, β k * (1 - α k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfst k, integral_const_mul (β k) (fun x ↦ (f x).1 k)]
    ring
  linarith

/-- Measurable upper-boundary recovery from any point $(m, r) \in \mathcal{S}$: there exist a
Borel-measurable action policy $a_0 : \mathcal{X} \to \mathcal{A}$ and a Borel-measurable
allocation family $t_0 : \mathrm{Fin}\,K \to \mathcal{X} \to \mathbb{R}$ valued in $\mathcal{T}$
such that $\int t_{0, k}\,dP_X = m_k$ and $r \le \mathrm{reducedObj}(a_0, t_0)$. -/
private theorem exists_borel_boundary_of_mem_aumannIntegral_hypograph {P_X : Measure X}
    {κ : Kernel X Y} {u : A → Y → ℝ} {umax : ℝ} {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Aset α w)
    {m : Fin K → ℝ} {r : ℝ}
    (hmem : (m, r) ∈ aumannIntegral P_X (hypographCorrespondence κ u umax Aset w)) :
    ∃ (a₀ : X → A) (t₀ : Fin K → X → ℝ),
      Measurable a₀ ∧ (∀ x : X, a₀ x ∈ Aset) ∧
      (∀ k : Fin K, Measurable (t₀ k)) ∧
      (∀ x : X, (fun k ↦ t₀ k x) ∈ orderedCoverageSet K) ∧
      (∀ k : Fin K, Integrable (t₀ k) P_X ∧ ∫ x, t₀ k x ∂P_X = m k) ∧
      Integrable (fun x ↦ weightedQuantileObj κ u umax w x (a₀ x) (fun k ↦ t₀ k x)) P_X ∧
      reducedObj P_X κ u umax w a₀ t₀ =
        ∫ x, weightedQuantileObj κ u umax w x (a₀ x) (fun k ↦ t₀ k x) ∂P_X ∧
      r ≤ reducedObj P_X κ u umax w a₀ t₀ := by
  classical
  have : IsProbabilityMeasure P_X := hreg.isProbabilityMeasure
  obtain ⟨N, G_reg, _, hN_null, _, hG_reg_eq, hG_reg_meas, hG_reg_usc, _⟩ :=
    exists_measurable_null_usc_regularization hreg
  have hnotN : ∀ᵐ x ∂P_X, x ∉ N := by rw [ae_iff]; simpa using hN_null
  rcases hmem with ⟨f, ⟨hf_int, hf_mem⟩, hf_eq⟩
  have hf1_int : ∀ k : Fin K, Integrable (fun x ↦ (f x).1 k) P_X :=
    integrable_pi_iff.mp (integrable_prod_iff.mp hf_int).1
  have hf2_int : Integrable (fun x ↦ (f x).2) P_X := (integrable_prod_iff.mp hf_int).2
  have hm_eq : ∀ k : Fin K, ∫ x, (f x).1 k ∂P_X = m k := fun k ↦ by
    have h1 := fst_integral hf_int; rw [hf_eq] at h1
    exact (eval_integral hf1_int k).symm.trans (congrFun h1.symm k)
  have hr_eq : ∫ x, (f x).2 ∂P_X = r := by
    have h2 := snd_integral hf_int; rw [hf_eq] at h2; exact h2.symm
  have hf1_ae : AEMeasurable (fun x ↦ (f x).1) P_X :=
    (integrable_prod_iff.mp hf_int).1.aemeasurable
  let tBase_raw : X → Fin K → ℝ := hf1_ae.mk (fun x ↦ (f x).1)
  let tBase : X → Fin K → ℝ :=
    fun x ↦ if tBase_raw x ∈ orderedCoverageSet K then tBase_raw x else 0
  have htBase_meas : Measurable tBase :=
    Measurable.ite (hf1_ae.measurable_mk (isClosed_orderedCoverageSet K).measurableSet)
      hf1_ae.measurable_mk measurable_const
  have htBase_mem : ∀ x : X, tBase x ∈ orderedCoverageSet K := fun x ↦ by
    dsimp only [tBase]; split_ifs with h
    · exact h
    · exact zero_mem_orderedCoverageSet K
  have htBase_ae : (fun x ↦ (f x).1) =ᵐ[P_X] tBase := by
    filter_upwards [hf1_ae.ae_eq_mk] with x hx
    change (f x).1 = tBase_raw x at hx
    have hmem_x : tBase_raw x ∈ orderedCoverageSet K := hx ▸ (hf_mem x).choose_spec.2.1
    dsimp only [tBase]; rw [hx, ite_eq_left hmem_x]
  let G_slice : X → A → ℝ := fun x a ↦ G_reg x a (tBase x)
  have hG_slice_meas : Measurable (Function.uncurry G_slice) :=
    hG_reg_meas.comp (measurable_fst.prodMk
      (measurable_snd.prodMk (htBase_meas.comp measurable_fst)))
  have hG_slice_usc : ∀ x : X, UpperSemicontinuousOn (G_slice x) Aset := fun x ↦
    (hG_reg_usc x).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ ha ↦ ⟨ha, htBase_mem x⟩
  obtain ⟨_, a₀, _, ha₀_meas, _, ha₀_A, ha_max, _, ha_eq, _, _⟩ :=
    exists_measurable_argmax_of_upperSemicontinuousOn P_X hreg.aSet_nonempty hreg.aSet_compact
      hG_slice_meas hG_slice_usc
  have hG_ae_le : ∀ᵐ x ∂P_X, (f x).2 ≤ weightedQuantileObj κ u umax w x (a₀ x) (tBase x) := by
    filter_upwards [htBase_ae, ha_eq, hnotN] with x htx hax hxN
    rcases hf_mem x with ⟨a, haA, _, _, hr_le⟩
    rw [htx] at hr_le
    have h1 : G_slice x a = weightedQuantileObj κ u umax w x a (tBase x) :=
      hG_reg_eq x hxN a (tBase x)
    have h2 : G_slice x (a₀ x) = weightedQuantileObj κ u umax w x (a₀ x) (tBase x) :=
      hG_reg_eq x hxN (a₀ x) (tBase x)
    have hmax_a : G_slice x a ≤ G_slice x (a₀ x) := hax ▸ ha_max x a haA
    linarith
  let t₀ : Fin K → X → ℝ := fun k x ↦ tBase x k
  have ht₀_meas : ∀ k : Fin K, Measurable (t₀ k) :=
    fun k ↦ (measurable_pi_apply k).comp htBase_meas
  have ht₀_int : ∀ k : Fin K, Integrable (t₀ k) P_X :=
    fun k ↦ (hf1_int k).congr (htBase_ae.mono fun _ h ↦ congrFun h k)
  have ht₀_int_eq : ∀ k : Fin K, ∫ x, t₀ k x ∂P_X = m k := fun k ↦ by
    rw [← hm_eq k]
    exact integral_congr_ae (htBase_ae.symm.mono fun _ h ↦ congrFun h k)
  have hG₀_meas : Measurable (fun x ↦ weightedQuantileObj κ u umax w x (a₀ x) (tBase x)) :=
    hreg.measurable_weightedQuantileObj.comp (measurable_id.prodMk (ha₀_meas.prodMk htBase_meas))
  have hG₀_int : Integrable (fun x ↦ weightedQuantileObj κ u umax w x (a₀ x) (tBase x)) P_X :=
    (integrable_const umax).mono' hG₀_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg
          (weightedQuantileObj_nonneg κ u umax hreg.simplexWeight.nonneg x (a₀ x) (tBase x))]
        exact weightedQuantileObj_le_umax κ u hreg.umax_nonneg hreg.simplexWeight x
          (a₀ x) (tBase x))
  have hred_eq : reducedObj P_X κ u umax w a₀ t₀ =
      ∫ x, weightedQuantileObj κ u umax w x (a₀ x) (tBase x) ∂P_X := by
    rw [← rieszIntegralExt_weightedQuantileObj_eq_reducedObj P_X κ u hreg.umax_nonneg
      hreg.simplexWeight.nonneg a₀ t₀, rieszIntegralExt_eq_integral hG₀_int]
  have hr_le_red : r ≤ reducedObj P_X κ u umax w a₀ t₀ := by
    rw [hred_eq, ← hr_eq]
    exact integral_mono_ae hf2_int hG₀_int hG_ae_le
  exact ⟨a₀, t₀, ha₀_meas, ha₀_A, ht₀_meas, htBase_mem, fun k ↦ ⟨ht₀_int k, ht₀_int_eq k⟩,
    hG₀_int, hred_eq, hr_le_red⟩

/-- If $a + b \varepsilon > 0$ for all $\varepsilon > 0$, then $a \ge 0$. -/
private theorem nonneg_of_forall_pos_add_mul_pos {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 < a + b * ε) : 0 ≤ a := by
  by_contra hlt; push Not at hlt
  let M : ℝ := |b| + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := (-a) / (2 * M)
  have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by linarith)
  have h1 := h ε hε
  have h2 : b * ε ≤ M * ε := by have : b ≤ |b| := le_abs_self b; dsimp [M]; nlinarith
  have h3 : M * ε = (-a) / 2 := by dsimp [ε]; field_simp [ne_of_gt hM]
  linarith

/-- Finite-dimensional convex separation with a Slater interior point. -/
private theorem exists_nonneg_multipliers_of_convex_slater {K : ℕ}
    {S : Set ((Fin K → ℝ) × ℝ)} (hS_conv : Convex ℝ S)
    {c mStar mSlater : Fin K → ℝ} {rStar rSlater : ℝ}
    (hStar_mem : (mStar, rStar) ∈ S)
    (hStar_feas : ∀ k : Fin K, c k ≤ mStar k)
    (hStar_max : ∀ p ∈ S, (∀ k : Fin K, c k ≤ p.1 k) → p.2 ≤ rStar)
    (hSlater_mem : (mSlater, rSlater) ∈ S)
    (hSlater_strict : ∀ k : Fin K, c k < mSlater k) :
    ∃ βStar : Fin K → ℝ,
      (∀ k : Fin K, 0 ≤ βStar k) ∧
      (∀ p ∈ S, p.2 + ∑ k : Fin K, βStar k * (p.1 k - c k) ≤ rStar) ∧
      (∀ k : Fin K, βStar k * (mStar k - c k) = 0) := by
  classical
  let U : Set ((Fin K → ℝ) × ℝ) := {p : (Fin K → ℝ) × ℝ | (∀ k : Fin K, c k < p.1 k) ∧ rStar < p.2}
  have hU_conv : Convex ℝ U := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hpos : 0 < a ∨ 0 < b := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · exact Or.inr (by linarith)
      · exact Or.inl ha_pos
    refine ⟨fun k ↦ ?_, ?_⟩
    · have h1 : a * c k + b * c k = c k := by linear_combination c k * hab
      rcases hpos with ha_pos | hb_pos
      · have hlt1 : a * c k < a * p₁.1 k := mul_lt_mul_of_pos_left (hp₁.1 k) ha_pos
        have hle2 : b * c k ≤ b * p₂.1 k := mul_le_mul_of_nonneg_left (le_of_lt (hp₂.1 k)) hb
        change c k < a * p₁.1 k + b * p₂.1 k; linarith
      · have hle1 : a * c k ≤ a * p₁.1 k := mul_le_mul_of_nonneg_left (le_of_lt (hp₁.1 k)) ha
        have hlt2 : b * c k < b * p₂.1 k := mul_lt_mul_of_pos_left (hp₂.1 k) hb_pos
        change c k < a * p₁.1 k + b * p₂.1 k; linarith
    · have h2 : a * rStar + b * rStar = rStar := by linear_combination rStar * hab
      rcases hpos with ha_pos | hb_pos
      · have hlt1 : a * rStar < a * p₁.2 := mul_lt_mul_of_pos_left hp₁.2 ha_pos
        have hle2 : b * rStar ≤ b * p₂.2 := mul_le_mul_of_nonneg_left (le_of_lt hp₂.2) hb
        change rStar < a * p₁.2 + b * p₂.2; linarith
      · have hle1 : a * rStar ≤ a * p₁.2 := mul_le_mul_of_nonneg_left (le_of_lt hp₁.2) ha
        have hlt2 : b * rStar < b * p₂.2 := mul_lt_mul_of_pos_left hp₂.2 hb_pos
        change rStar < a * p₁.2 + b * p₂.2; linarith
  have hU_open : IsOpen U := by
    have heq : U = (⋂ k : Fin K, {p : (Fin K → ℝ) × ℝ | c k < p.1 k}) ∩
        {p : (Fin K → ℝ) × ℝ | rStar < p.2} := by ext p; simp [U]
    rw [heq]
    exact (isOpen_iInter_of_finite fun k ↦
      isOpen_lt continuous_const (continuous_pi_iff.mp continuous_fst k)).inter
      (isOpen_lt continuous_const continuous_snd)
  have hdisj : Disjoint U S := Set.disjoint_left.mpr fun p hpU hpS ↦
    not_le_of_gt hpU.2 (hStar_max p hpS fun k ↦ le_of_lt (hpU.1 k))
  obtain ⟨f, γ, hfU, hfS⟩ := geometric_hahn_banach_open hU_conv hU_open hS_conv hdisj
  let l : ((Fin K → ℝ) × ℝ) →ₗ[ℝ] ℝ := (-f).toLinearMap
  let u0 : ℝ := -γ
  have hlS : ∀ p ∈ S, l p ≤ u0 := fun p hp ↦ neg_le_neg (hfS p hp)
  have hlU : ∀ p ∈ U, u0 < l p := fun p hp ↦ neg_lt_neg (hfU p hp)
  let lam : Fin K → ℝ := fun k ↦ l (Pi.single k 1, 0)
  let lam0 : ℝ := l (0, 1)
  have hl_decomp : ∀ (m : Fin K → ℝ) (r : ℝ),
      l (m, r) = ∑ k : Fin K, lam k * m k + lam0 * r := by
    intro m r
    let l₁ : (Fin K → ℝ) →ₗ[ℝ] ℝ := l.comp (LinearMap.inl ℝ (Fin K → ℝ) ℝ)
    have hsplit : (m, r) = (m, (0 : ℝ)) + r • ((0 : Fin K → ℝ), (1 : ℝ)) := by ext <;> simp
    have hm : m = ∑ k : Fin K, m k • Pi.single k (1 : ℝ) := by ext k; simp [Pi.single_apply]
    have h1 : l (m, 0) = l₁ m := rfl
    rw [hsplit, map_add, h1, LinearMap.map_smul, smul_eq_mul, mul_comm r lam0]
    congr 1
    conv_lhs => rw [hm]
    rw [map_sum l₁]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
    rfl
  have h_pos_ray : ∀ (δ : Fin K → ℝ) (δ0 : ℝ),
      (∀ k : Fin K, 0 < δ k) → 0 < δ0 → 0 < ∑ k : Fin K, lam k * δ k + lam0 * δ0 := by
    intro δ δ0 hδ hδ0
    have hpU : (mStar + δ, rStar + δ0) ∈ U := by
      refine ⟨fun k ↦ ?_, by linarith⟩
      change c k < mStar k + δ k
      linarith [hStar_feas k, hδ k]
    have h1 := hlS (mStar, rStar) hStar_mem
    have h2 := hlU (mStar + δ, rStar + δ0) hpU
    have h3 : l (mStar + δ, rStar + δ0) =
        l (mStar, rStar) + (∑ k : Fin K, lam k * δ k + lam0 * δ0) := by
      rw [← hl_decomp δ δ0, ← map_add]
      rfl
    linarith
  have hlam_nonneg : ∀ j : Fin K, 0 ≤ lam j := fun j ↦ by
    refine nonneg_of_forall_pos_add_mul_pos
      (b := ∑ k ∈ Finset.univ.erase j, lam k + lam0) fun ε hε ↦ ?_
    let δ : Fin K → ℝ := fun k ↦ if k = j then 1 else ε
    have hδ : ∀ k : Fin K, 0 < δ k := fun k ↦ by dsimp [δ]; split_ifs <;> positivity
    have hray := h_pos_ray δ ε hδ hε
    have hsum : ∑ k : Fin K, lam k * δ k = lam j + (∑ k ∈ Finset.univ.erase j, lam k) * ε := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ lam k * δ k) (Finset.mem_univ j),
        Finset.sum_mul]
      congr 1
      · simp [δ]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [δ, Finset.ne_of_mem_erase hk]
    linarith
  have hlam0_nonneg : 0 ≤ lam0 := by
    refine nonneg_of_forall_pos_add_mul_pos (b := ∑ k : Fin K, lam k) fun ε hε ↦ ?_
    have hray := h_pos_ray (fun _ ↦ ε) 1 (fun _ ↦ hε) zero_lt_one
    rw [← Finset.sum_mul, mul_one] at hray
    linarith
  have hu0_le : u0 ≤ l (c, rStar) := by
    rw [← sub_nonneg]
    refine nonneg_of_forall_pos_add_mul_pos (b := ∑ k : Fin K, lam k + lam0) fun ε hε ↦ ?_
    have hpU : (c + fun _ ↦ ε, rStar + ε) ∈ U := by
      refine ⟨fun k ↦ ?_, by linarith⟩
      change c k < c k + ε
      linarith
    have h2 := hlU (c + fun _ ↦ ε, rStar + ε) hpU
    have h3 : l (c + fun _ ↦ ε, rStar + ε) =
        l (c, rStar) + (∑ k : Fin K, lam k + lam0) * ε := by
      have hadd : (c + fun _ ↦ ε, rStar + ε) = (c, rStar) + (fun _ ↦ ε, ε) := rfl
      rw [hadd, map_add, hl_decomp (fun _ ↦ ε) ε, ← Finset.sum_mul, add_mul]
    linarith
  have hS_ineq : ∀ p ∈ S,
      lam0 * p.2 + ∑ k : Fin K, lam k * (p.1 k - c k) ≤ lam0 * rStar := fun p hp ↦ by
    have hle : l p ≤ l (c, rStar) := le_trans (hlS p hp) hu0_le
    rw [← Prod.eta p, hl_decomp p.1 p.2, hl_decomp c rStar] at hle
    have hsub : ∑ k : Fin K, lam k * (p.1 k - c k) =
        ∑ k : Fin K, lam k * p.1 k - ∑ k : Fin K, lam k * c k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ mul_sub (lam k) (p.1 k) (c k)
    linarith
  have hlam0_pos : 0 < lam0 := by
    rcases eq_or_lt_of_le hlam0_nonneg with h0 | hpos
    · exfalso
      have hsl := hS_ineq (mSlater, rSlater) hSlater_mem
      rw [← h0, zero_mul, zero_mul, zero_add] at hsl
      have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin K)),
          0 ≤ lam k * (mSlater k - c k) := fun k _ ↦
        mul_nonneg (hlam_nonneg k) (sub_nonneg.mpr (le_of_lt (hSlater_strict k)))
      have hall_zero : ∀ k : Fin K, lam k = 0 := fun k ↦
        (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
          (le_antisymm hsl (Finset.sum_nonneg hterm_nn)) k (Finset.mem_univ k))).resolve_right
          (ne_of_gt (sub_pos.mpr (hSlater_strict k)))
      have hray := h_pos_ray (fun _ ↦ 1) 1 (fun _ ↦ zero_lt_one) zero_lt_one
      simp [hall_zero, ← h0] at hray
    · exact hpos
  let βStar : Fin K → ℝ := fun k ↦ lam k / lam0
  have hβ_nonneg : ∀ k : Fin K, 0 ≤ βStar k :=
    fun k ↦ div_nonneg (hlam_nonneg k) (le_of_lt hlam0_pos)
  have hβ_ineq : ∀ p ∈ S, p.2 + ∑ k : Fin K, βStar k * (p.1 k - c k) ≤ rStar := fun p hp ↦ by
    have h1 := hS_ineq p hp
    have h2 : lam0 * (p.2 + ∑ k : Fin K, βStar k * (p.1 k - c k)) =
        lam0 * p.2 + ∑ k : Fin K, lam k * (p.1 k - c k) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [βStar]
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hlam0_pos)]
    nlinarith
  have hβ_cs : ∀ k : Fin K, βStar k * (mStar k - c k) = 0 := by
    have h1 := hβ_ineq (mStar, rStar) hStar_mem
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ βStar k * (mStar k - c k) := fun k _ ↦
      mul_nonneg (hβ_nonneg k) (sub_nonneg.mpr (hStar_feas k))
    have hsum_zero : ∑ k : Fin K, βStar k * (mStar k - c k) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hterm_nn)
    exact fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero k (Finset.mem_univ k)
  exact ⟨βStar, hβ_nonneg, hβ_ineq, hβ_cs⟩

/-- **Strong Duality, Existence of Optimal Dual Multipliers, Complementary Slackness, and
Decoupled Pointwise Calibration**: Under `IsRegularDualInstance` (requiring upper semicontinuity of
$G(x, \cdot)$ only for $P_X$-almost every $x$), there exist optimal dual multipliers
$\boldsymbol{\beta}^* \ge \mathbf{0}$, a Borel-measurable primal solution $(a^*_0, \mathbf{t}^*_0)$,
and an a.e.-equal primal solution $(a^*, \mathbf{t}^*)$ satisfying strong duality
$\mathrm{reducedObj}(a^*_0, \mathbf{t}^*_0) = \mathrm{borelReducedOpt} = \mathrm{reducedOpt} =
d(\boldsymbol{\beta}^*) = \mathrm{dualOpt}$, complementary slackness, and input-wise decoupled
Lagrangian maximization ($P_X$-almost everywhere for $(a^*_0, \mathbf{t}^*_0)$ and at every
upper-semicontinuous input $x$ for $(a^*, \mathbf{t}^*)$). -/
theorem calibration_strong_duality {P_X : Measure X} {κ : Kernel X Y} {u : A → Y → ℝ}
    {umax : ℝ} {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Aset α w) :
    ∃ (βStar : Fin K → ℝ) (aStar aStar₀ : X → A) (tStar tStar₀ : Fin K → X → ℝ),
      (∀ k : Fin K, 0 ≤ βStar k) ∧
      AEMeasurable aStar P_X ∧ Measurable aStar₀ ∧ aStar =ᵐ[P_X] aStar₀ ∧
      (∀ k : Fin K, AEMeasurable (tStar k) P_X ∧ Measurable (tStar₀ k) ∧
        tStar k =ᵐ[P_X] tStar₀ k) ∧
      (∀ x : X, aStar x ∈ Aset ∧ (fun k ↦ tStar k x) ∈ orderedCoverageSet K) ∧
      (∀ x : X, aStar₀ x ∈ Aset ∧ (fun k ↦ tStar₀ k x) ∈ orderedCoverageSet K) ∧
      IsReducedFeasible P_X α tStar ∧ IsReducedFeasible P_X α tStar₀ ∧
      (∀ k : Fin K, βStar k * ((∫ x, tStar k x ∂P_X) - (1 - α k)) = 0) ∧
      (∀ k : Fin K, βStar k * ((∫ x, tStar₀ k x ∂P_X) - (1 - α k)) = 0) ∧
      (∀ᵐ x ∂P_X,
        (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
          pointwiseLagrangian κ u umax w βStar x a t ≤
            pointwiseLagrangian κ u umax w βStar x (aStar₀ x) (fun k ↦ tStar₀ k x)) ∧
        pointwiseLagrangian κ u umax w βStar x (aStar₀ x) (fun k ↦ tStar₀ k x) =
          pointwiseDualSup κ u umax Aset w βStar x) ∧
      (∀ x : X,
        UpperSemicontinuousOn
          (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
          (Aset ×ˢ orderedCoverageSet K) →
        (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
          pointwiseLagrangian κ u umax w βStar x a t ≤
            pointwiseLagrangian κ u umax w βStar x (aStar x) (fun k ↦ tStar k x)) ∧
        pointwiseLagrangian κ u umax w βStar x (aStar x) (fun k ↦ tStar k x) =
          pointwiseDualSup κ u umax Aset w βStar x) ∧
      dualObj P_X κ u umax Aset α w βStar = dualOpt P_X κ u umax Aset α w ∧
      (∀ β : Fin K → ℝ, (∀ k : Fin K, 0 ≤ β k) →
        dualObj P_X κ u umax Aset α w βStar ≤ dualObj P_X κ u umax Aset α w β) ∧
      reducedObj P_X κ u umax w aStar₀ tStar₀ = borelReducedOpt P_X κ u umax Aset α w ∧
      borelReducedOpt P_X κ u umax Aset α w = reducedOpt P_X κ u umax Aset α w ∧
      reducedObj P_X κ u umax w aStar tStar = reducedOpt P_X κ u umax Aset α w ∧
      reducedOpt P_X κ u umax Aset α w = dualOpt P_X κ u umax Aset α w := by
  classical
  have : IsProbabilityMeasure P_X := hreg.isProbabilityMeasure
  let S : Set ((Fin K → ℝ) × ℝ) := aumannIntegral P_X (hypographCorrespondence κ u umax Aset w)
  obtain ⟨_, hS_comp, hS_conv⟩ := isCompact_and_convex_aumannIntegral_hypographCorrespondence hreg
  obtain ⟨ε, hε_pos, hε_lt⟩ := exists_slater_eps hreg.outageLevelSeq
  obtain ⟨a₀, ha₀⟩ := hreg.aSet_nonempty
  have hSlater_mem : (slaterAllocation α ε, (0 : ℝ)) ∈ S := by
    rw [mem_aumannIntegral_iff]
    refine ⟨fun _ ↦ (slaterAllocation α ε, 0), ⟨integrable_const _, fun x ↦ ⟨a₀, ha₀,
      slaterAllocation_mem_orderedCoverageSet hreg.outageLevelSeq hε_pos hε_lt, le_rfl,
      weightedQuantileObj_nonneg κ u umax hreg.simplexWeight.nonneg x a₀
        (slaterAllocation α ε)⟩⟩, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
  have hSlater_strict : ∀ k : Fin K, 1 - α k < slaterAllocation α ε k := fun k ↦ by
    rw [slaterAllocation_def]; linarith
  let S_feas : Set ((Fin K → ℝ) × ℝ) := S ∩ {p | ∀ k : Fin K, 1 - α k ≤ p.1 k}
  have hS_feas_ne : S_feas.Nonempty :=
    ⟨(slaterAllocation α ε, 0), hSlater_mem, fun k ↦ le_of_lt (hSlater_strict k)⟩
  have hS_feas_closed : IsClosed {p : (Fin K → ℝ) × ℝ | ∀ k : Fin K, 1 - α k ≤ p.1 k} := by
    have heq : {p : (Fin K → ℝ) × ℝ | ∀ k : Fin K, 1 - α k ≤ p.1 k} =
        ⋂ k : Fin K, {p : (Fin K → ℝ) × ℝ | 1 - α k ≤ p.1 k} := by ext p; simp
    rw [heq]
    exact isClosed_iInter fun k ↦
      isClosed_le continuous_const (continuous_pi_iff.mp continuous_fst k)
  obtain ⟨⟨mStar, rStar⟩, ⟨hStar_mem, hStar_feas⟩, hStar_max_on⟩ :=
    (hS_comp.inter_right hS_feas_closed).exists_isMaxOn hS_feas_ne continuous_snd.continuousOn
  have hStar_max : ∀ p ∈ S, (∀ k : Fin K, 1 - α k ≤ p.1 k) → p.2 ≤ rStar :=
    fun p hpS hp_feas ↦ isMaxOn_iff.mp hStar_max_on p ⟨hpS, hp_feas⟩
  obtain ⟨βStar, hβ_nonneg, hβ_ineq, hβ_cs⟩ :=
    exists_nonneg_multipliers_of_convex_slater hS_conv hStar_mem hStar_feas hStar_max
      hSlater_mem hSlater_strict
  obtain ⟨aSel, _, tSel, _, _, _, _, _, hSel_D, _, _, hSel_usc_opt, hsup_int, _, hSel_aumann,
      hdual_Sel⟩ := exists_measurable_jointArgmax hreg βStar
  have hd_eq_rStar : dualObj P_X κ u umax Aset α w βStar = rStar := by
    have h1 := hβ_ineq ((fun k ↦ ∫ x, tSel k x ∂P_X), reducedObj P_X κ u umax w aSel tSel)
      hSel_aumann
    have h2 := aumannIntegral_hypograph_le_dualObj hreg βStar hStar_mem
    have hcs_sum : ∑ k : Fin K, βStar k * (mStar k - (1 - α k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hβ_cs k
    linarith [hdual_Sel]
  obtain ⟨aStar₀, tStar₀, haStar₀_meas, haStar₀_A, htStar₀_meas, htStar₀_ord, htStar₀_int_eq,
      hG₀_int, hred₀_eq, hrStar_le_red₀⟩ :=
    exists_borel_boundary_of_mem_aumannIntegral_hypograph hreg hStar_mem
  have htStar₀_feas : IsReducedFeasible P_X α tStar₀ :=
    isReducedFeasible_iff.mpr ⟨htStar₀_ord,
      fun k ↦ ⟨(htStar₀_int_eq k).1, (htStar₀_int_eq k).2.symm ▸ hStar_feas k⟩⟩
  have hcs_tStar₀ : ∀ k : Fin K, βStar k * ((∫ x, tStar₀ k x ∂P_X) - (1 - α k)) = 0 := fun k ↦ by
    rw [(htStar₀_int_eq k).2]; exact hβ_cs k
  let L_base : X → ℝ :=
    fun x ↦ pointwiseLagrangian κ u umax w βStar x (aStar₀ x) (fun k ↦ tStar₀ k x)
  have hL_base_fn : L_base = fun x ↦
      weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x) +
        ∑ k : Fin K, βStar k * tStar₀ k x :=
    funext fun x ↦
      pointwiseLagrangian_eq_weightedQuantileObj_add κ u umax w βStar x (aStar₀ x)
        (fun k ↦ tStar₀ k x)
  have hsum₀_int : Integrable (fun x ↦ ∑ k : Fin K, βStar k * tStar₀ k x) P_X :=
    integrable_finsetSum Finset.univ fun k _ ↦ (htStar₀_int_eq k).1.const_mul (βStar k)
  have hL_base_int : Integrable L_base P_X := hL_base_fn ▸ (hG₀_int.add hsum₀_int)
  have hL_base_le : ∀ x : X, L_base x ≤ pointwiseDualSup κ u umax Aset w βStar x := fun x ↦
    le_pointwiseDualSup κ u hreg.umax_nonneg hreg.simplexWeight.nonneg βStar x
      (haStar₀_A x) (htStar₀_ord x)
  have hsum₀_eq : ∫ x, (∑ k : Fin K, βStar k * tStar₀ k x) ∂P_X =
      ∑ k : Fin K, βStar k * (1 - α k) := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (htStar₀_int_eq k).1.const_mul (βStar k)]
    have hcs_sum : ∑ k : Fin K, βStar k * (mStar k - (1 - α k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hβ_cs k
    have hlin : (∑ k : Fin K, ∫ x, βStar k * tStar₀ k x ∂P_X) -
        ∑ k : Fin K, βStar k * (1 - α k) =
          ∑ k : Fin K, βStar k * (mStar k - (1 - α k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul (βStar k) (tStar₀ k), (htStar₀_int_eq k).2]; ring
    linarith
  have hL_base_split : ∫ x, L_base x ∂P_X =
      ∫ x, weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x) ∂P_X +
        ∫ x, (∑ k : Fin K, βStar k * tStar₀ k x) ∂P_X :=
    hL_base_fn ▸ integral_add hG₀_int hsum₀_int
  have hdual_int_eq : dualObj P_X κ u umax Aset α w βStar =
      ∫ x, pointwiseDualSup κ u umax Aset w βStar x ∂P_X -
        ∑ k : Fin K, βStar k * (1 - α k) := by
    rw [dualObj_def, rieszIntegralExt_eq_integral hsup_int]
  have hL_base_int_eq :
      ∫ x, L_base x ∂P_X = ∫ x, pointwiseDualSup κ u umax Aset w βStar x ∂P_X := by
    refine le_antisymm (integral_mono hL_base_int hsup_int hL_base_le) ?_
    have h1 : rStar ≤ ∫ x, weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x) ∂P_X :=
      hred₀_eq ▸ hrStar_le_red₀
    linarith [hL_base_split, hdual_int_eq, hd_eq_rStar, hsum₀_eq]
  have hL_base_ae_eq : L_base =ᵐ[P_X] pointwiseDualSup κ u umax Aset w βStar :=
    (integral_eq_iff_of_ae_le hL_base_int hsup_int
      (Filter.Eventually.of_forall hL_base_le)).mp hL_base_int_eq
  have hStar₀_ae_opt : ∀ᵐ x ∂P_X,
      (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
        pointwiseLagrangian κ u umax w βStar x a t ≤
          pointwiseLagrangian κ u umax w βStar x (aStar₀ x) (fun k ↦ tStar₀ k x)) ∧
      pointwiseLagrangian κ u umax w βStar x (aStar₀ x) (fun k ↦ tStar₀ k x) =
        pointwiseDualSup κ u umax Aset w βStar x := by
    filter_upwards [hL_base_ae_eq] with x hx
    exact ⟨fun a ha t ht ↦
      (le_pointwiseDualSup κ u hreg.umax_nonneg hreg.simplexWeight.nonneg βStar x ha ht).trans_eq
        hx.symm, hx⟩
  let aStar : X → A :=
    fun x ↦ if L_base x = pointwiseDualSup κ u umax Aset w βStar x then aStar₀ x else aSel x
  let tStar : Fin K → X → ℝ :=
    fun k x ↦ if L_base x = pointwiseDualSup κ u umax Aset w βStar x then tStar₀ k x else tSel k x
  have haStar_ae_eq : aStar =ᵐ[P_X] aStar₀ := by
    filter_upwards [hL_base_ae_eq] with x hx; dsimp only [aStar]; rw [ite_eq_left hx]
  have htStar_ae_eq : ∀ k : Fin K, tStar k =ᵐ[P_X] tStar₀ k := fun k ↦ by
    filter_upwards [hL_base_ae_eq] with x hx; dsimp only [tStar]; rw [ite_eq_left hx]
  have haStar_ae : AEMeasurable aStar P_X := haStar₀_meas.aemeasurable.congr haStar_ae_eq.symm
  have htStar_ae : ∀ k : Fin K, AEMeasurable (tStar k) P_X :=
    fun k ↦ (htStar₀_meas k).aemeasurable.congr (htStar_ae_eq k).symm
  have haStar_mem : ∀ x : X, aStar x ∈ Aset ∧ (fun k ↦ tStar k x) ∈ orderedCoverageSet K :=
    fun x ↦ by
      dsimp only [aStar, tStar]
      split_ifs
      · exact ⟨haStar₀_A x, htStar₀_ord x⟩
      · exact hSel_D x
  have hStar_usc_opt : ∀ x : X,
      UpperSemicontinuousOn
        (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
        (Aset ×ˢ orderedCoverageSet K) →
      (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
        pointwiseLagrangian κ u umax w βStar x a t ≤
          pointwiseLagrangian κ u umax w βStar x (aStar x) (fun k ↦ tStar k x)) ∧
      pointwiseLagrangian κ u umax w βStar x (aStar x) (fun k ↦ tStar k x) =
        pointwiseDualSup κ u umax Aset w βStar x := fun x husc ↦ by
    dsimp only [aStar, tStar]
    split_ifs with h1
    · exact ⟨fun a ha t ht ↦
        (le_pointwiseDualSup κ u hreg.umax_nonneg hreg.simplexWeight.nonneg βStar x ha ht).trans_eq
          h1.symm, h1⟩
    · exact hSel_usc_opt x husc
  have htStar_int : ∀ k : Fin K, Integrable (tStar k) P_X :=
    fun k ↦ (htStar₀_int_eq k).1.congr (htStar_ae_eq k).symm
  have htStar_int_eq : ∀ k : Fin K, ∫ x, tStar k x ∂P_X = mStar k :=
    fun k ↦ (integral_congr_ae (htStar_ae_eq k)).trans (htStar₀_int_eq k).2
  have htStar_feas : IsReducedFeasible P_X α tStar :=
    isReducedFeasible_iff.mpr ⟨fun x ↦ (haStar_mem x).2,
      fun k ↦ ⟨htStar_int k, (htStar_int_eq k).symm ▸ hStar_feas k⟩⟩
  have hcs_tStar : ∀ k : Fin K, βStar k * ((∫ x, tStar k x ∂P_X) - (1 - α k)) = 0 := fun k ↦ by
    rw [htStar_int_eq k]; exact hβ_cs k
  have hGStar_ae_eq :
      (fun x ↦ weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x)) =ᵐ[P_X]
        fun x ↦ weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x) := by
    filter_upwards [hL_base_ae_eq] with x hx
    dsimp only [aStar, tStar]; simp [hx]
  have hGStar_int :
      Integrable (fun x ↦ weightedQuantileObj κ u umax w x (aStar x) (fun k ↦ tStar k x)) P_X :=
    hG₀_int.congr hGStar_ae_eq.symm
  have hred₀_eq_rStar : reducedObj P_X κ u umax w aStar₀ tStar₀ = rStar := by
    linarith [hred₀_eq, hL_base_split, hdual_int_eq, hL_base_int_eq, hsum₀_eq, hd_eq_rStar]
  have hred_Star_eq : reducedObj P_X κ u umax w aStar tStar = rStar := by
    rw [← rieszIntegralExt_weightedQuantileObj_eq_reducedObj P_X κ u hreg.umax_nonneg
      hreg.simplexWeight.nonneg aStar tStar, rieszIntegralExt_eq_integral hGStar_int,
      integral_congr_ae hGStar_ae_eq, ← hred₀_eq, hred₀_eq_rStar]
  let S_bor : Set ℝ := {v : ℝ | ∃ (a : X → A) (t : Fin K → X → ℝ),
    Measurable a ∧ (∀ x : X, a x ∈ Aset) ∧ (∀ k : Fin K, Measurable (t k)) ∧
      IsReducedFeasible P_X α t ∧ v = reducedObj P_X κ u umax w a t}
  have hS_bor_bdd : BddAbove S_bor := ⟨∑ k : Fin K, w k * umax, fun _ ⟨a, t, _, _, _, _, hv⟩ ↦
    hv ▸ reducedObj_le_sum_mul_umax P_X κ u hreg.umax_nonneg hreg.simplexWeight.nonneg a t⟩
  have hS_bor_ne : S_bor.Nonempty := ⟨rStar, aStar₀, tStar₀, haStar₀_meas, haStar₀_A, htStar₀_meas,
    htStar₀_feas, hred₀_eq_rStar.symm⟩
  have hrStar_le_bor : rStar ≤ borelReducedOpt P_X κ u umax Aset α w := by
    rw [borelReducedOpt_def]
    exact le_csSup hS_bor_bdd ⟨aStar₀, tStar₀, haStar₀_meas, haStar₀_A, htStar₀_meas, htStar₀_feas,
      hred₀_eq_rStar.symm⟩
  have hbor_le_red : borelReducedOpt P_X κ u umax Aset α w ≤ reducedOpt P_X κ u umax Aset α w := by
    rw [borelReducedOpt_def, reducedOpt_def]
    exact csSup_le_csSup
      (reducedFeasibleValSet_bddAbove P_X κ u hreg.umax_nonneg Aset α hreg.simplexWeight.nonneg)
      hS_bor_ne
      fun _ ⟨a, t, _, ha, _, ht, hv⟩ ↦ mem_reducedFeasibleValSet_iff.mpr ⟨a, t, ha, ht, hv⟩
  have hweak := reducedOpt_le_dualOpt P_X κ u hreg.umax_nonneg hreg.aSet_nonempty
    hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg
  have hdualOpt_le : dualOpt P_X κ u umax Aset α w ≤ rStar := by
    rw [← hd_eq_rStar]
    exact dualOpt_le_dualObj P_X κ u hreg.umax_nonneg hreg.aSet_nonempty
      hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg hβ_nonneg
  have hstrong : reducedOpt P_X κ u umax Aset α w = dualOpt P_X κ u umax Aset α w :=
    le_antisymm hweak (hdualOpt_le.trans (hrStar_le_bor.trans hbor_le_red))
  have hd_eq_dualOpt : dualObj P_X κ u umax Aset α w βStar = dualOpt P_X κ u umax Aset α w := by
    linarith
  have hbor_eq_red : borelReducedOpt P_X κ u umax Aset α w = reducedOpt P_X κ u umax Aset α w :=
    le_antisymm hbor_le_red (by linarith)
  have hred₀_eq_bor : reducedObj P_X κ u umax w aStar₀ tStar₀ =
      borelReducedOpt P_X κ u umax Aset α w := by linarith
  have hred_eq_redOpt : reducedObj P_X κ u umax w aStar tStar =
      reducedOpt P_X κ u umax Aset α w := by linarith
  refine ⟨βStar, aStar, aStar₀, tStar, tStar₀, hβ_nonneg, haStar_ae, haStar₀_meas, haStar_ae_eq,
    fun k ↦ ⟨htStar_ae k, htStar₀_meas k, htStar_ae_eq k⟩,
    haStar_mem, fun x ↦ ⟨haStar₀_A x, htStar₀_ord x⟩, htStar_feas, htStar₀_feas,
    hcs_tStar, hcs_tStar₀, hStar₀_ae_opt, hStar_usc_opt, hd_eq_dualOpt,
    fun β hβ ↦ hd_eq_dualOpt ▸ dualOpt_le_dualObj P_X κ u hreg.umax_nonneg hreg.aSet_nonempty
      hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg hβ,
    hred₀_eq_bor, hbor_eq_red, hred_eq_redOpt, hstrong⟩

/-- Binder-explicit strong duality and decoupled calibration theorem, unpacking all regularity
hypotheses directly as theorem binders without an intermediate assumption bundle. -/
theorem calibration_strong_duality_of_hypotheses
    (P_X : Measure X) [IsProbabilityMeasure P_X] [IsAtomless P_X]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {Aset : Set A} (hA_ne : Aset.Nonempty) (hA_comp : IsCompact Aset)
    {K : ℕ} {α w : Fin K → ℝ} (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w)
    (hG_meas : Measurable (fun q : X × (A × (Fin K → ℝ)) ↦
      weightedQuantileObj κ u umax w q.1 q.2.1 q.2.2))
    (hG_usc : ∀ᵐ x ∂P_X, UpperSemicontinuousOn
      (fun p : A × (Fin K → ℝ) ↦ weightedQuantileObj κ u umax w x p.1 p.2)
      (Aset ×ˢ orderedCoverageSet K)) :
    ∃ (βStar : Fin K → ℝ) (aStar₀ : X → A) (tStar₀ : Fin K → X → ℝ),
      (∀ k : Fin K, 0 ≤ βStar k) ∧
      Measurable aStar₀ ∧ (∀ k : Fin K, Measurable (tStar₀ k)) ∧
      (∀ x : X, aStar₀ x ∈ Aset) ∧ IsReducedFeasible P_X α tStar₀ ∧
      (∀ k : Fin K, βStar k * ((∫ x, tStar₀ k x ∂P_X) - (1 - α k)) = 0) ∧
      (∀ᵐ x ∂P_X,
        (∀ a ∈ Aset, ∀ t ∈ orderedCoverageSet K,
          pointwiseLagrangian κ u umax w βStar x a t ≤
            pointwiseLagrangian κ u umax w βStar x (aStar₀ x) (fun k ↦ tStar₀ k x)) ∧
        pointwiseLagrangian κ u umax w βStar x (aStar₀ x) (fun k ↦ tStar₀ k x) =
          pointwiseDualSup κ u umax Aset w βStar x) ∧
      dualObj P_X κ u umax Aset α w βStar = dualOpt P_X κ u umax Aset α w ∧
      reducedObj P_X κ u umax w aStar₀ tStar₀ = reducedOpt P_X κ u umax Aset α w ∧
      reducedOpt P_X κ u umax Aset α w = dualOpt P_X κ u umax Aset α w := by
  have hreg : IsRegularDualInstance P_X κ u umax Aset α w :=
    ⟨inferInstance, inferInstance, inferInstance, hA_ne, hA_comp, hu, humax, hα, hw,
      hG_meas, hG_usc⟩
  obtain ⟨βStar, _, aStar₀, _, tStar₀, hβ, _, ha₀_m, _, ht_m, _, hA₀, _, ht₀_feas, _, hcs₀,
      hopt_ae, _, hd_opt, _, hred₀_bor, hbor_red, _, hstrong⟩ :=
    calibration_strong_duality hreg
  exact ⟨βStar, aStar₀, tStar₀, hβ, ha₀_m, fun k ↦ (ht_m k).2.1, fun x ↦ (hA₀ x).1, ht₀_feas,
    hcs₀, hopt_ae, hd_opt, hred₀_bor.trans hbor_red, hstrong⟩

/-- **Hypograph-Integral Reformulation**: Under `IsRegularDualInstance`, `reducedOpt` equals the
supremum of $r$ over $(\mathbf{m}, r)$ in $\mathcal{S} = \int \Gamma(x)\,dP_X(x)$ subject to
$\mathbf{m} \ge \mathbf{1} - \boldsymbol{\alpha}$. -/
theorem reducedOpt_eq_sSup_aumannIntegral_hypographCorrespondence
    {P_X : Measure X} {κ : Kernel X Y} {u : A → Y → ℝ} {umax : ℝ}
    {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Aset α w) :
    reducedOpt P_X κ u umax Aset α w =
      sSup {r : ℝ | ∃ m : Fin K → ℝ,
        (m, r) ∈ aumannIntegral P_X (hypographCorrespondence κ u umax Aset w) ∧
        ∀ k : Fin K, 1 - α k ≤ m k} := by
  have : IsProbabilityMeasure P_X := hreg.isProbabilityMeasure
  let R : Set ℝ := {r : ℝ | ∃ m : Fin K → ℝ,
    (m, r) ∈ aumannIntegral P_X (hypographCorrespondence κ u umax Aset w) ∧
    ∀ k : Fin K, 1 - α k ≤ m k}
  have hle_red : ∀ r ∈ R, r ≤ reducedOpt P_X κ u umax Aset α w := by
    rintro r ⟨m, hm_mem, hm_feas⟩
    obtain ⟨a_b, t_b, _, ha_b, _, ht_b_ord, ht_b_int, _, _, hr_le⟩ :=
      exists_borel_boundary_of_mem_aumannIntegral_hypograph hreg hm_mem
    have ht_b_feas : IsReducedFeasible P_X α t_b := isReducedFeasible_iff.mpr
      ⟨ht_b_ord, fun k ↦ ⟨(ht_b_int k).1, (ht_b_int k).2.symm ▸ hm_feas k⟩⟩
    exact hr_le.trans (le_reducedOpt_of_isReducedFeasible hreg.umax_nonneg
      hreg.simplexWeight.nonneg ha_b ht_b_feas)
  have hR_bdd : BddAbove R := ⟨reducedOpt P_X κ u umax Aset α w, hle_red⟩
  obtain ⟨_, _, aStar₀, _, tStar₀, _, _, ha₀_m, _, ht_m, _, hA₀, _, ht₀_feas, _, _, _, _, _, _,
      hred₀_bor, hbor_red, _, _⟩ := calibration_strong_duality hreg
  have hG₀_m : Measurable (fun x ↦
      weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x)) :=
    hreg.measurable_weightedQuantileObj.comp
      (measurable_id.prodMk (ha₀_m.prodMk (measurable_pi_iff.mpr fun k ↦ (ht_m k).2.1)))
  have hG₀_int : Integrable (fun x ↦
      weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x)) P_X :=
    (integrable_const umax).mono' hG₀_m.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (weightedQuantileObj_nonneg κ u umax hreg.simplexWeight.nonneg x
        (aStar₀ x) (fun k ↦ tStar₀ k x))]
      exact weightedQuantileObj_le_umax κ u hreg.umax_nonneg hreg.simplexWeight x
        (aStar₀ x) (fun k ↦ tStar₀ k x))
  have hf_int : Integrable (fun x ↦ (fun k ↦ tStar₀ k x,
      weightedQuantileObj κ u umax w x (aStar₀ x) (fun k ↦ tStar₀ k x))) P_X :=
    integrable_prod_iff.mpr ⟨integrable_pi_iff.mpr fun k ↦ ht₀_feas.integrable k, hG₀_int⟩
  have hmem_R : reducedOpt P_X κ u umax Aset α w ∈ R := by
    rw [← hred₀_bor.trans hbor_red]
    refine ⟨fun k ↦ ∫ x, tStar₀ k x ∂P_X, ?_, fun k ↦ ht₀_feas.coverage k⟩
    rw [mem_aumannIntegral_iff]
    refine ⟨_, ⟨hf_int, fun x ↦ ⟨aStar₀ x, (hA₀ x).1, (hA₀ x).2,
      weightedQuantileObj_nonneg κ u umax hreg.simplexWeight.nonneg x (aStar₀ x)
        (fun k ↦ tStar₀ k x), le_rfl⟩⟩, ?_⟩
    rw [Prod.ext_iff, fst_integral hf_int, snd_integral hf_int]
    exact ⟨funext fun k ↦ eval_integral (fun i ↦ ht₀_feas.integrable i) k,
      (rieszIntegralExt_eq_integral hG₀_int).symm.trans
        (rieszIntegralExt_weightedQuantileObj_eq_reducedObj P_X κ u hreg.umax_nonneg
          hreg.simplexWeight.nonneg aStar₀ tStar₀)⟩
  exact le_antisymm (le_csSup hR_bdd hmem_R) (csSup_le ⟨_, hmem_R⟩ hle_red)

/-- **Primal Certificate Recovery and Unified Zero Duality Gap**: When $u : A \times Y \to
[0, u_{\max}]$ is jointly measurable, setting $\nu^*_{0, k}(x) = Q_{t^*_{0, k}(x)}(x; a^*_0(x))$ on
the optimal Borel local-coverage solution $(a^*_0, \mathbf{t}^*_0)$ recovers an optimal Borel
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ policy-certificate pair with unified optimum
`radpoOpt = borelRADPOOpt = reducedOpt = dualOpt`. -/
theorem calibration_radpo_certificate_recovery
    {P_X : Measure X} {κ : Kernel X Y} {u : A → Y → ℝ} {umax : ℝ}
    {Aset : Set A} {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Aset α w)
    (hu_meas : Measurable (Function.uncurry u)) :
    ∃ (βStar : Fin K → ℝ) (aStar₀ : X → A) (tStar₀ : Fin K → X → ℝ),
      ∃ ha₀ : ∀ x : X, aStar₀ x ∈ Aset,
      let νStar₀ : Fin K → X → ℝ := fun k x ↦ condUtilityQuantile κ u umax x (aStar₀ x) (tStar₀ k x)
      (∀ k : Fin K, 0 ≤ βStar k) ∧ IsReducedFeasible P_X α tStar₀ ∧
      IsBorelRADPOFeasible (P_X.compProd κ) u umax Aset α aStar₀ νStar₀ ∧
      IsRADPOOptimal (P_X.compProd κ) (fun (a : ↥Aset) y ↦ u a.1 y) umax α w
        (fun x ↦ ⟨aStar₀ x, ha₀ x⟩) νStar₀ ∧
      dualObj P_X κ u umax Aset α w βStar = dualOpt P_X κ u umax Aset α w ∧
      radpoObj P_X w νStar₀ = borelRADPOOpt (P_X.compProd κ) u umax Aset α w ∧
      radpoOpt (P_X.compProd κ) (fun (a : ↥Aset) y ↦ u a.1 y) umax α w =
        borelRADPOOpt (P_X.compProd κ) u umax Aset α w ∧
      borelRADPOOpt (P_X.compProd κ) u umax Aset α w = dualOpt P_X κ u umax Aset α w := by
  have : IsProbabilityMeasure P_X := hreg.isProbabilityMeasure
  have : IsMarkovKernel κ := hreg.isMarkovKernel
  obtain ⟨βStar, _, aStar₀, _, tStar₀, hβ, _, ha₀_m, _, ht_m, _, hA₀, _, ht₀_feas, _, _,
      _, _, hd_opt, _, hred₀_bor, hbor_red, _, hstrong⟩ := calibration_strong_duality hreg
  let νStar₀ : Fin K → X → ℝ := fun k x ↦ condUtilityQuantile κ u umax x (aStar₀ x) (tStar₀ k x)
  have hQ_m := measurable_condUtilityQuantile κ hreg.boundedUtility hreg.umax_nonneg hu_meas
  have hν_m : ∀ k : Fin K, Measurable (νStar₀ k) :=
    fun k ↦ hQ_m.comp (measurable_id.prodMk (ha₀_m.prodMk (ht_m k).2.1))
  have hua_m : ∀ x : X, Measurable (u (aStar₀ x)) :=
    fun x ↦ hu_meas.comp (measurable_const.prodMk measurable_id)
  have hS_m : ∀ k : Fin K, MeasurableSet {p : X × Y | νStar₀ k p.1 ≤ u (aStar₀ p.1) p.2} :=
    fun k ↦ measurableSet_le ((hν_m k).comp measurable_fst)
      (hu_meas.comp ((ha₀_m.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨hfeas, hobj⟩ := isRADPOFeasible_condUtilityQuantile P_X κ hreg.boundedUtility
    hreg.umax_nonneg w aStar₀ ht₀_feas hua_m hS_m
  have hbor_dpo := (borelRADPOOpt_eq_borelReducedOpt P_X κ hreg.boundedUtility hreg.umax_nonneg
    hu_meas hreg.aSet_nonempty hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg).1
  have hrad_le := radpoOpt_restrict_le_reducedOpt P_X κ hreg.boundedUtility hreg.umax_nonneg
    hreg.aSet_nonempty hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg
  have hbor_le_rad := borelRADPOOpt_le_radpoOpt_restrict (P_X.compProd κ) hreg.boundedUtility
    hreg.umax_nonneg hreg.aSet_nonempty hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg
  have hrad_eq_bor : radpoOpt (P_X.compProd κ) (fun (a : ↥Aset) y ↦ u a.1 y) umax α w =
      borelRADPOOpt (P_X.compProd κ) u umax Aset α w := by linarith
  have hfeas_sub : IsRADPOFeasible (P_X.compProd κ) (fun (a : ↥Aset) y ↦ u a.1 y) umax α
      (fun x ↦ ⟨aStar₀ x, (hA₀ x).1⟩) νStar₀ := by simpa [isRADPOFeasible_iff] using hfeas
  exact ⟨βStar, aStar₀, tStar₀, fun x ↦ (hA₀ x).1, hβ, ht₀_feas,
    isBorelRADPOFeasible_iff.mpr ⟨ha₀_m, fun x ↦ (hA₀ x).1, hν_m, hfeas⟩,
    isRADPOOptimal_iff.mpr ⟨hfeas_sub, by rw [Measure.fst_compProd]; linarith⟩,
    hd_opt, by linarith, hrad_eq_bor, by linarith⟩

/-- Full-action-space specialization (`Aset = Set.univ`): when `IsRegularDualInstance` holds on
`Set.univ`, `radpoOpt (P_X.compProd κ) u umax α w` coincides directly with `borelRADPOOpt` and
`dualOpt` on `Set.univ`, and `(aStar₀, νStar₀)` solves `IsRADPOOptimal`. -/
theorem calibration_radpo_strong_duality_univ [Nonempty A]
    {P_X : Measure X} {κ : Kernel X Y} {u : A → Y → ℝ} {umax : ℝ}
    {K : ℕ} {α w : Fin K → ℝ}
    (hreg : IsRegularDualInstance P_X κ u umax Set.univ α w)
    (hu_meas : Measurable (Function.uncurry u)) :
    ∃ (βStar : Fin K → ℝ) (aStar₀ : X → A) (tStar₀ : Fin K → X → ℝ),
      let νStar₀ : Fin K → X → ℝ := fun k x ↦ condUtilityQuantile κ u umax x (aStar₀ x) (tStar₀ k x)
      (∀ k : Fin K, 0 ≤ βStar k) ∧ IsReducedFeasible P_X α tStar₀ ∧
      IsBorelRADPOFeasible (P_X.compProd κ) u umax Set.univ α aStar₀ νStar₀ ∧
      IsRADPOOptimal (P_X.compProd κ) u umax α w aStar₀ νStar₀ ∧
      dualObj P_X κ u umax Set.univ α w βStar = dualOpt P_X κ u umax Set.univ α w ∧
      radpoOpt (P_X.compProd κ) u umax α w =
        borelRADPOOpt (P_X.compProd κ) u umax Set.univ α w ∧
      radpoOpt (P_X.compProd κ) u umax α w =
        dualOpt P_X κ u umax Set.univ α w := by
  have : IsProbabilityMeasure P_X := hreg.isProbabilityMeasure
  have : IsMarkovKernel κ := hreg.isMarkovKernel
  obtain ⟨βStar, aStar₀, tStar₀, _, hβ, ht₀_feas, hbor_feas, _, hd_opt, hobj_bor, _, hbor_dual⟩ :=
    calibration_radpo_certificate_recovery hreg hu_meas
  have hbor_le := borelRADPOOpt_le_radpoOpt_univ (P_X.compProd κ) hreg.boundedUtility
    hreg.umax_nonneg hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg
  have hrad_le := (radpoOpt_le_reducedOpt_univ P_X κ hreg.boundedUtility hreg.umax_nonneg
    hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg).trans
    (reducedOpt_le_dualOpt P_X κ u hreg.umax_nonneg Set.univ_nonempty
      hreg.outageLevelSeq.nonneg hreg.simplexWeight.nonneg)
  have hfeas := (isBorelRADPOFeasible_iff.mp hbor_feas).2.2.2
  exact ⟨βStar, aStar₀, tStar₀, hβ, ht₀_feas, hbor_feas,
    isRADPOOptimal_iff.mpr ⟨hfeas, by rw [Measure.fst_compProd]; linarith⟩,
    hd_opt, by linarith, by linarith⟩

end CalibrationTheorem

/-! ### Section 3.5: Concrete Non-Degenerate Stochastic Witness -/

private noncomputable def bernoulliUtility (a : ℝ) (y : Bool) : ℝ :=
  if y then max 0 (min 1 a) else (1 / 2) * max 0 (min 1 (1 - a))

private theorem isBoundedUtility_bernoulliUtility : IsBoundedUtility bernoulliUtility 1 := by
  rw [isBoundedUtility_iff]
  intro a y
  cases y <;> simp only [bernoulliUtility, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨mul_nonneg (by norm_num) (le_max_left 0 _),
      by linarith [max_le zero_le_one (min_le_left 1 (1 - a))]⟩
  · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 a)⟩

/-- Concrete intended-domain non-vacuity witness: on the atomless unit-interval probability space
$(\mathbb{R}, \lambda|_{[0, 1]})$ with a genuinely stochastic Bernoulli Markov kernel
$\kappa(x) = \mathrm{Ber}(\mathrm{true}, \mathrm{false}, 3/4)$, compact action set
$\mathcal{A} = [0, 1]$, $K = 2$ service levels $\boldsymbol{\alpha} = (1/5, 1/20)$, equal weights
$\mathbf{w} = (1/2, 1/2)$, and a bounded utility varying non-trivially in both action and state,
all hypotheses of `IsRegularDualInstance` hold simultaneously. -/
theorem exists_nondegenerate_regularDualInstance :
    ∃ (P_X : Measure ℝ) (κ : Kernel ℝ Bool) (u : ℝ → Bool → ℝ) (Aset : Set ℝ) (α w : Fin 2 → ℝ),
      IsRegularDualInstance P_X κ u 1 Aset α w ∧
      Aset = Set.Icc 0 1 ∧ α = ![1 / 5, 1 / 20] ∧ w = ![1 / 2, 1 / 2] ∧
      (0 < (κ 0).real {true} ∧ (κ 0).real {true} < 1) ∧
      (∃ a₁ ∈ Aset, ∃ a₂ ∈ Aset, u a₁ true ≠ u a₂ true) ∧
      (∃ a ∈ Aset, u a true ≠ u a false) := by
  let P_X : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP_prob : IsProbabilityMeasure P_X :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hP_atomless : IsAtomless P_X := IsAtomless.restrict measurableSet_Icc
  let p34 : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let κ : Kernel ℝ Bool := Kernel.const ℝ (bernoulliMeasure true false p34)
  let Aset : Set ℝ := Set.Icc (0 : ℝ) 1
  let α : Fin 2 → ℝ := ![1 / 5, 1 / 20]
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hα : IsOutageLevelSeq α := isOutageLevelSeq_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> simp [α] <;> norm_num,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢; norm_num⟩
  have hw : IsSimplexWeight w := isSimplexWeight_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> simp [w], by simp [w, Fin.sum_univ_two]; norm_num⟩
  have hu_meas : Measurable (Function.uncurry bernoulliUtility) :=
    Measurable.ite (measurable_snd (MeasurableSet.singleton true))
      (measurable_const.max (measurable_const.min measurable_fst))
      (measurable_const.mul
        (measurable_const.max (measurable_const.min (measurable_const.sub measurable_fst))))
  have hu_cont : ∀ y : Bool, ContinuousOn (fun a : ℝ ↦ bernoulliUtility a y) Aset := fun y ↦ by
    cases y <;>
      exact (by unfold bernoulliUtility; simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop :
        Continuous _).continuousOn
  have hreg := IsRegularDualInstance.of_continuousOn_utility P_X κ
    isBoundedUtility_bernoulliUtility zero_le_one hu_meas ⟨0, by simp⟩ isCompact_Icc hu_cont hα hw
  have hκ_prob : (κ 0).real {true} = 3 / 4 := by simp [κ, p34]
  exact ⟨P_X, κ, bernoulliUtility, Aset, α, w, hreg, rfl, rfl, rfl,
    ⟨by linarith, by linarith⟩, ⟨0, by simp [Aset], 1, by simp [Aset], by simp [bernoulliUtility]⟩,
    ⟨1, by simp [Aset], by simp [bernoulliUtility]⟩⟩

/-- Non-vacuity of `calibration_strong_duality` and `calibration_radpo_certificate_recovery` on a
genuinely stochastic atomless probability space. -/
theorem nonvacuity_calibration_theorem :
    ∃ (P_X : Measure ℝ) (κ : Kernel ℝ Bool) (u : ℝ → Bool → ℝ) (Aset : Set ℝ)
      (α w βStar : Fin 2 → ℝ) (aStar₀ : ℝ → ℝ) (tStar₀ : Fin 2 → ℝ → ℝ),
      IsRegularDualInstance P_X κ u 1 Aset α w ∧
      (∀ k : Fin 2, 0 ≤ βStar k) ∧ IsReducedFeasible P_X α tStar₀ ∧
      (∀ k : Fin 2, βStar k * ((∫ x, tStar₀ k x ∂P_X) - (1 - α k)) = 0) ∧
      reducedObj P_X κ u 1 w aStar₀ tStar₀ = reducedOpt P_X κ u 1 Aset α w ∧
      dualObj P_X κ u 1 Aset α w βStar = dualOpt P_X κ u 1 Aset α w ∧
      reducedOpt P_X κ u 1 Aset α w = dualOpt P_X κ u 1 Aset α w := by
  obtain ⟨P_X, κ, u, Aset, α, w, hreg, _⟩ := exists_nondegenerate_regularDualInstance
  obtain ⟨βStar, _, aStar₀, _, tStar₀, hβ, _, _, _, _, _, _, _, ht₀_feas, _, hcs₀, _, _, hd_opt,
      _, hred₀_bor, hbor_red, _, hstrong⟩ := calibration_strong_duality hreg
  exact ⟨P_X, κ, u, Aset, α, w, βStar, aStar₀, tStar₀, hreg, hβ, ht₀_feas, hcs₀,
    hred₀_bor.trans hbor_red, hd_opt, hstrong⟩

end Papers.arxiv_2609_11524
