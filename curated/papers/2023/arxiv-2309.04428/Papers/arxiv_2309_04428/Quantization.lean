module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajmadan Lakshmanan, Alois Pichler, "Soft
   Quantization using Entropic Regularization", arXiv:2309.04428,
   https://arxiv.org/abs/2309.04428. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2309_04428.Preliminaries
public import Papers.arxiv_2309_04428.SoftTessellation
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# Soft Quantization, Optimal Gibbs Plans, and Discrete Entropy Equivalence

This module formalizes Section 3 and the Section 4.1 optimal-weight bridge of Rajmadan Lakshmanan
and Alois Pichler, *Soft Quantization using Entropic Regularization* (`arXiv:2309.04428v1`).

## Main declarations

* `Papers.arxiv_2309_04428.IsFinSupportedProb`: probability measures supported on at most `m`
  points, together with finite-Dirac-sum characterizations.
* `Papers.arxiv_2309_04428.fixedMarginalQuantCost`,
  `Papers.arxiv_2309_04428.freeMarginalQuantCost`,
  `Papers.arxiv_2309_04428.softQuantValue`,
  `Papers.arxiv_2309_04428.classicalQuantValue`: entropic and classical quantization objectives
  and their identification with `TauCeti.wassersteinQuantizationError`.
* `Papers.arxiv_2309_04428.optimalGibbsKernel`, `Papers.arxiv_2309_04428.optimalGibbsPlan`,
  `Papers.arxiv_2309_04428.prop_Best_1`, `Papers.arxiv_2309_04428.rem_328`,
  `Papers.arxiv_2309_04428.lem_356`: explicit Gibbs kernel and bivariate minimizer for the
  free-second-marginal problem, marginal absolute continuity, and optimal density formula.
* `Papers.arxiv_2309_04428.prop_444`, `Papers.arxiv_2309_04428.prop_444_quantCost`,
  `Papers.arxiv_2309_04428.discreteCrossEntropy`,
  `Papers.arxiv_2309_04428.klDiv_eq_crossEntropy_sub_shannonEntropy`,
  `Papers.arxiv_2309_04428.crossEntropy_prod_coupling_eq`,
  `Papers.arxiv_2309_04428.discrete_entropic_eq_sub_shannonEntropy`,
  `Papers.arxiv_2309_04428.discrete_softQuant_eq_entropy_min`: marginal-improvement inequality
  and discrete Shannon-entropy formulation on finite spaces.
* `Papers.arxiv_2309_04428.smoothMinReal_finSumDirac`,
  `Papers.arxiv_2309_04428.softminDensity_finSumDirac`,
  `Papers.arxiv_2309_04428.optimalWeights`,
  `Papers.arxiv_2309_04428.optimalWeights_eq_integral`: finite-support specialization connecting
  the Gibbs plan to `weightedSmoothMin`, `weightedSoftmin`, and optimal support weights.
* `Papers.arxiv_2309_04428.infDist_rpow_eq_iInf_support`,
  `Papers.arxiv_2309_04428.unregularized_freeMarginal_eq_lintegral_infEDist`: unregularized
  (`λ = 0`) min-over-support representation via measurable approximate selectors.

## Source correspondence

* Section 3 (Eqs. (3.1)–(3.4)):
  `IsFinSupportedProb`, `fixedMarginalQuantCost`, `freeMarginalQuantCost`, `softQuantValue`,
  `classicalQuantValue`, `classicalQuantValue_eq_wassersteinQuantizationError_rpow`.
* Section 3.1 (Proposition 3.1, Eqs. (3.5)–(3.6), Remark 3.4, Lemma 3.5):
  `optimalGibbsKernel`, `optimalGibbsPlan`, `prop_Best_1`, `rem_328`, `lem_356`.
* Section 3.2 (Proposition 3.6): `klDiv_prod_eq_klDiv_snd_add_klDiv_prod_snd`,
  `prop_444`, `prop_444_quantCost`, `prop_444_optimalGibbsPlan`.
* Section 3.3 (Eqs. (3.13), (3.15), (3.16)):
  `discreteCrossEntropy`, `klDiv_eq_crossEntropy_sub_shannonEntropy`,
  `crossEntropy_prod_coupling_eq`, `discrete_entropic_eq_sub_shannonEntropy`,
  `discrete_softQuant_eq_entropy_min`.
* Section 4.1 (Eq. (4.1)): `smoothMinReal_finSumDirac`, `softminDensity_finSumDirac`,
  `optimalWeights`, `snd_optimalGibbsPlan_finSumDirac`, `optimalWeights_eq_integral`.
* Section 3.1, Remark 3.3 (Eq. (3.7)): `infDist_rpow_eq_iInf_support`,
  `unregularized_freeMarginal_eq_lintegral_infEDist`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_04428

/-! ### Section 3: Quantization spaces and objectives -/

section QuantizationSpacesAndObjectives

/-- Probability measure `Q` on `X` concentrated on a finite set of cardinality at most `m`. -/
def IsFinSupportedProb {X : Type*} [MeasurableSpace X] (m : ℕ) (Q : Measure X) : Prop :=
  IsProbabilityMeasure Q ∧ ∃ s : Finset X, s.card ≤ m ∧ Q (s : Set X)ᶜ = 0

/-- Definitional equality for `IsFinSupportedProb`. -/
theorem isFinSupportedProb_def {X : Type*} [MeasurableSpace X] (m : ℕ) (Q : Measure X) :
    IsFinSupportedProb m Q =
      (IsProbabilityMeasure Q ∧ ∃ s : Finset X, s.card ≤ m ∧ Q (s : Set X)ᶜ = 0) :=
  rfl

/-- Characterization of `IsFinSupportedProb`. -/
theorem isFinSupportedProb_iff {X : Type*} [MeasurableSpace X] (m : ℕ) (Q : Measure X) :
    IsFinSupportedProb m Q ↔
      IsProbabilityMeasure Q ∧ ∃ s : Finset X, s.card ≤ m ∧ Q (s : Set X)ᶜ = 0 :=
  Iff.rfl

/-- Every measure satisfying `IsFinSupportedProb m Q` is a probability measure. -/
theorem IsFinSupportedProb.isProbabilityMeasure {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Q : Measure X} (hQ : IsFinSupportedProb m Q) : IsProbabilityMeasure Q :=
  hQ.1

/-- No probability measure is supported on `0` points. -/
theorem isFinSupportedProb_zero {X : Type*} [MeasurableSpace X] (Q : Measure X) :
    ¬ IsFinSupportedProb 0 Q := by
  rintro ⟨hprob, s, hs0, hscompl⟩
  have hs_empty : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs0)
  subst hs_empty
  simp only [Finset.coe_empty, compl_empty, measure_univ] at hscompl
  exact one_ne_zero hscompl

/-- Monotonicity of `IsFinSupportedProb` in the support-size bound `m`. -/
theorem isFinSupportedProb_mono {X : Type*} [MeasurableSpace X] {m n : ℕ} (hmn : m ≤ n)
    {Q : Measure X} (hQ : IsFinSupportedProb m Q) : IsFinSupportedProb n Q :=
  ⟨hQ.1, let ⟨s, hscard, hs0⟩ := hQ.2; ⟨s, hscard.trans hmn, hs0⟩⟩

/-- Every Dirac measure satisfies `IsFinSupportedProb m` for `1 ≤ m`. -/
theorem isFinSupportedProb_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {m : ℕ} (hm : 1 ≤ m) (x : X) : IsFinSupportedProb m (Measure.dirac x) :=
  ⟨inferInstance, {x}, by simpa using hm, by simp⟩

/-- A convex combination of Dirac measures with nonnegative real weights summing to `1` is a
probability measure. -/
theorem isProbabilityMeasure_finSumDirac {X : Type*} [MeasurableSpace X] {m : ℕ}
    {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (y : Fin m → X) :
    IsProbabilityMeasure (∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (y j)) := by
  refine ⟨?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp0 j), hp1, ENNReal.ofReal_one]

/-- A finite convex combination of `m` Dirac measures satisfies `IsFinSupportedProb m`. -/
theorem isFinSupportedProb_finSumDirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (y : Fin m → X) :
    IsFinSupportedProb m (∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (y j)) := by
  classical
  refine ⟨isProbabilityMeasure_finSumDirac hp0 hp1 y, Finset.univ.image y, ?_, ?_⟩
  · exact Finset.card_image_le.trans_eq (Finset.card_fin m)
  · rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp

/-- Characterization of `IsFinSupportedProb m Q` as finite Dirac sums. -/
theorem isFinSupportedProb_iff_exists_finSumDirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : ℕ) (Q : Measure X) :
    IsFinSupportedProb m Q ↔
      ∃ (p : Fin m → ℝ) (y : Fin m → X),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
          Q = ∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (y j) := by
  classical
  constructor
  · rintro ⟨hprob, s, hscard, hs0⟩
    have hsne : s.Nonempty := by
      by_contra hsemp
      rw [Finset.not_nonempty_iff_eq_empty] at hsemp
      subst hsemp
      simp only [Finset.coe_empty, compl_empty, measure_univ] at hs0
      exact one_ne_zero hs0
    have hae : ∀ᵐ a ∂Q, a ∈ s := by
      filter_upwards [compl_mem_ae_iff.mpr hs0] with a ha; simpa using ha
    have hQeq : Q = ∑ x ∈ s, Q {x} • Measure.dirac x := Measure.ae_mem_finset_iff.mp hae
    have hsum1 : ∑ x ∈ s, Q {x} = 1 := by
      simpa using (congrArg (fun η : Measure X ↦ η Set.univ) hQeq).symm
    let e := s.equivFin
    let x₀ : X := (e.symm ⟨0, Finset.card_pos.mpr hsne⟩).1
    let y : Fin m → X := fun j ↦ if hj : (j : ℕ) < s.card then (e.symm ⟨j, hj⟩).1 else x₀
    let p : Fin m → ℝ := fun j ↦
      if hj : (j : ℕ) < s.card then (Q {(e.symm ⟨j, hj⟩).1}).toReal else 0
    have hp_lt0 : ∀ j : Fin m, ¬ (j : ℕ) < s.card → p j = 0 := fun j h ↦ by
      dsimp only [p]; exact dite_eq_right_iff.mpr (fun hj ↦ absurd hj h)
    refine ⟨p, y, fun j ↦ by dsimp only [p]; split_ifs <;> positivity, ?_, ?_⟩
    · have hp_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ (j : ℕ) < s.card), p j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hp_lt0 j (Finset.mem_filter.mp hj).2
      have hp_sum : ∑ j : Fin m, p j = ∑ x : s, (Q {x.1}).toReal := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ (j : ℕ) < s.card),
          hp_zero, add_zero]
        refine Finset.sum_bij (fun j hj ↦ e.symm ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj (e.symm.injective hEq)))
          (fun x _ ↦ ⟨⟨(e x : ℕ), (e x).isLt.trans_le hscard⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).isLt⟩, by simp⟩)
          (fun j hj ↦ by dsimp only [p]; rw [dite_eq_left (Finset.mem_filter.mp hj).2])
      rw [hp_sum, Finset.sum_coe_sort s fun x ↦ (Q {x}).toReal,
        ← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top Q {x}), hsum1, ENNReal.toReal_one]
    · have hm_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ (j : ℕ) < s.card),
          ENNReal.ofReal (p j) • Measure.dirac (y j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hp_lt0 j (Finset.mem_filter.mp hj).2]
      rw [hQeq, ← Finset.sum_coe_sort s fun x ↦ Q {x} • Measure.dirac x]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ (j : ℕ) < s.card),
        hm_zero, add_zero]
      refine Finset.sum_bij (fun j hj ↦ e.symm ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj (e.symm.injective hEq)))
        (fun x _ ↦ ⟨⟨(e x : ℕ), (e x).isLt.trans_le hscard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).isLt⟩, by simp⟩)
        (fun j hj ↦ by
          have hlt : (j : ℕ) < s.card := (Finset.mem_filter.mp hj).2
          dsimp only [p, y]
          rw [dite_eq_left hlt, dite_eq_left hlt, ENNReal.ofReal_toReal (measure_ne_top Q _)])
  · rintro ⟨p, y, hp0, hp1, rfl⟩
    exact isFinSupportedProb_finSumDirac hp0 hp1 y

/-- Fixed-marginal entropic quantization cost `\inf_{\pi : \pi_1 = P, \pi_2 = Q} E_\pi d^r +
\lambda D(\pi \parallel P \times Q)`. -/
noncomputable def fixedMarginalQuantCost {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) (lam r : ℝ) : ℝ≥0∞ :=
  TauCeti.entropicTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ r) lam.toNNReal P Q

/-- Definitional expansion of `fixedMarginalQuantCost`. -/
theorem fixedMarginalQuantCost_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) (lam r : ℝ) :
    fixedMarginalQuantCost P Q lam r =
      TauCeti.entropicTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ r) lam.toNNReal P Q :=
  rfl

/-- Explicit infimum form of `fixedMarginalQuantCost` for `0 ≤ lam`. -/
theorem fixedMarginalQuantCost_eq_iInf {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) :
    fixedMarginalQuantCost P Q lam r =
      ⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π P Q),
        ∫⁻ z, edist z.1 z.2 ^ r ∂π + ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) := by
  have hcoe : (lam.toNNReal : ℝ≥0∞) = ENNReal.ofReal lam := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal lam hlam]
  rw [fixedMarginalQuantCost_def, TauCeti.entropicTransportCost_def, hcoe]

/-- Any coupling of `P` and `Q` bounds `fixedMarginalQuantCost P Q lam r` from above. -/
theorem fixedMarginalQuantCost_le {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {P Q : Measure X} {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π P Q) (lam r : ℝ) :
    fixedMarginalQuantCost P Q lam r ≤
      ∫⁻ z, edist z.1 z.2 ^ r ∂π + ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) := by
  have hcoe : (lam.toNNReal : ℝ≥0∞) = ENNReal.ofReal lam := by
    by_cases h : 0 ≤ lam
    · rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal lam h]
    · have hlt : lam ≤ 0 := le_of_not_ge h
      rw [Real.toNNReal_of_nonpos hlt, ENNReal.coe_zero, ENNReal.ofReal_of_nonpos hlt]
  rw [fixedMarginalQuantCost_def, ← hcoe]
  exact TauCeti.entropicTransportCost_le hπ _ _

/-- At `lam = 0`, `fixedMarginalQuantCost` reduces to the unregularized transport cost. -/
@[simp]
theorem fixedMarginalQuantCost_zero {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) (r : ℝ) :
    fixedMarginalQuantCost P Q 0 r =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ r) P Q := by
  simp [fixedMarginalQuantCost_def]

/-- Free-second-marginal entropic quantization cost `\inf_{\pi : \pi_1 = P} E_\pi d^r +
\lambda D(\pi \parallel P \times Q)`. -/
noncomputable def freeMarginalQuantCost {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) (lam r : ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : π.fst = P),
    ∫⁻ z, edist z.1 z.2 ^ r ∂π + ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q)

/-- Definitional expansion of `freeMarginalQuantCost`. -/
theorem freeMarginalQuantCost_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) (lam r : ℝ) :
    freeMarginalQuantCost P Q lam r =
      ⨅ (π : Measure (X × X)) (_ : π.fst = P),
        ∫⁻ z, edist z.1 z.2 ^ r ∂π +
          ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) :=
  rfl

/-- Every plan `π` with first marginal `P` bounds `freeMarginalQuantCost P Q lam r` from above. -/
theorem freeMarginalQuantCost_le {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {P Q : Measure X} {π : Measure (X × X)} (hπ : π.fst = P) (lam r : ℝ) :
    freeMarginalQuantCost P Q lam r ≤
      ∫⁻ z, edist z.1 z.2 ^ r ∂π + ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) :=
  iInf₂_le π hπ

/-- Any uniform lower bound over plans with first marginal `P` bounds `freeMarginalQuantCost`. -/
theorem le_freeMarginalQuantCost {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {P Q : Measure X} {lam r : ℝ} {a : ℝ≥0∞}
    (h : ∀ π, π.fst = P →
      a ≤ ∫⁻ z, edist z.1 z.2 ^ r ∂π +
        ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q)) :
    a ≤ freeMarginalQuantCost P Q lam r :=
  le_iInf₂ h

/-- Relaxing the second-marginal constraint decreases the entropic quantization cost. -/
theorem freeMarginalQuantCost_le_fixedMarginalQuantCost {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (P Q : Measure X) (lam r : ℝ) :
    freeMarginalQuantCost P Q lam r ≤ fixedMarginalQuantCost P Q lam r := by
  by_cases hlam : 0 ≤ lam
  · rw [fixedMarginalQuantCost_eq_iInf P Q hlam r, freeMarginalQuantCost_def]
    exact le_iInf₂ fun π hπ ↦ iInf₂_le π hπ.fst_eq
  · have hlt : lam ≤ 0 := le_of_not_ge hlam
    rw [fixedMarginalQuantCost_def, Real.toNNReal_of_nonpos hlt,
      TauCeti.entropicTransportCost_zero, TauCeti.transportCost_def,
      freeMarginalQuantCost_def, ENNReal.ofReal_of_nonpos hlt]
    simp only [zero_mul, add_zero]
    exact le_iInf₂ fun π hπ ↦ iInf₂_le π hπ.fst_eq

/-- Entropic soft quantization value `\inf_{Q \in \mathcal{P}_m(X)} fixedMarginalQuantCost P Q lam
r`. -/
noncomputable def softQuantValue {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P : Measure X) (m : ℕ) (lam r : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure X) (_ : IsFinSupportedProb m Q), fixedMarginalQuantCost P Q lam r

/-- Definitional expansion of `softQuantValue`. -/
theorem softQuantValue_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P : Measure X) (m : ℕ) (lam r : ℝ) :
    softQuantValue P m lam r =
      ⨅ (Q : Measure X) (_ : IsFinSupportedProb m Q), fixedMarginalQuantCost P Q lam r :=
  rfl

/-- Every `m`-point probability measure `Q` bounds `softQuantValue P m lam r` from above. -/
theorem softQuantValue_le {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {P Q : Measure X} {m : ℕ} (hQ : IsFinSupportedProb m Q) (lam r : ℝ) :
    softQuantValue P m lam r ≤ fixedMarginalQuantCost P Q lam r :=
  iInf₂_le Q hQ

/-- Classical (unregularized) quantization value
`\inf_{Q \in \mathcal{P}_m(X)} transportCost (d^r) P Q`. -/
noncomputable def classicalQuantValue {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P : Measure X) (m : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure X) (_ : IsFinSupportedProb m Q),
    TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ r) P Q

/-- Definitional expansion of `classicalQuantValue`. -/
theorem classicalQuantValue_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P : Measure X) (m : ℕ) (r : ℝ) :
    classicalQuantValue P m r =
      ⨅ (Q : Measure X) (_ : IsFinSupportedProb m Q),
        TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ r) P Q :=
  rfl

/-- At `lam = 0`, `softQuantValue` coincides with `classicalQuantValue`. -/
@[simp]
theorem softQuantValue_zero {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P : Measure X) (m : ℕ) (r : ℝ) :
    softQuantValue P m 0 r = classicalQuantValue P m r := by
  simp [softQuantValue_def, classicalQuantValue_def]

/-- The classical quantization value is dominated by the soft quantization value. -/
theorem classicalQuantValue_le_softQuantValue {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (P : Measure X) (m : ℕ) (lam r : ℝ) :
    classicalQuantValue P m r ≤ softQuantValue P m lam r :=
  iInf₂_mono fun _ _ ↦ TauCeti.transportCost_le_entropicTransportCost

/-- For `1 ≤ r`, `classicalQuantValue P m r` equals the `r`-th power of
`TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) m P`. -/
theorem classicalQuantValue_eq_wassersteinQuantizationError_rpow {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P : Measure X) (m : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    classicalQuantValue P m r =
      TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) m P ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hp : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
  refine le_antisymm ?_ ?_
  · have hinv : classicalQuantValue P m r ^ r⁻¹ ≤
        TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) m P := by
      refine TauCeti.le_wassersteinQuantizationError fun Q hQ hsupp ↦ ?_
      have hle : classicalQuantValue P m r ≤
          TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q ^ r := by
        refine (iInf₂_le Q ⟨hQ, hsupp⟩).trans_eq ?_
        have htr := TauCeti.wassersteinEDist_rpow_eq_transportCost
          (X := X) measurable_edist hp0 hp P Q
        rw [htoReal] at htr
        exact htr.symm
      calc classicalQuantValue P m r ^ r⁻¹
          ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q ^ r) ^ r⁻¹ :=
            ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hr_pos.le)
        _ = TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one]
    calc classicalQuantValue P m r
        = (classicalQuantValue P m r ^ r⁻¹) ^ r := by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr_pos.ne', ENNReal.rpow_one]
      _ ≤ TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) m P ^ r :=
          ENNReal.rpow_le_rpow hinv hr_pos.le
  · refine le_iInf₂ fun Q ⟨hQ, hsupp⟩ ↦ ?_
    have hW := TauCeti.wassersteinQuantizationError_le (p := ENNReal.ofReal r) (μ := P)
      (N := m) hQ hsupp
    calc TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) m P ^ r
        ≤ TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q ^ r :=
          ENNReal.rpow_le_rpow hW hr_pos.le
      _ = TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ r) P Q := by
          simpa [htoReal] using
            TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp P Q

end QuantizationSpacesAndObjectives

/-! ### Section 3.1: Optimal Gibbs kernel, Proposition 3.1, Remark 3.2, and Lemma 3.5 -/

section OptimalGibbsKernelAndPlan

private lemma measurable_exp_neg_dist_rpow {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] (lam r : ℝ) :
    Measurable fun z : X × X ↦ Real.exp (-dist z.1 z.2 ^ r / lam) :=
  ((continuous_dist.measurable.pow_const r).neg.div_const lam).exp

private lemma measurable_softminDensity_prod {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (Q : Measure X) [SFinite Q] (lam r : ℝ) :
    Measurable fun z : X × X ↦ softminDensity Q lam (fun y ↦ dist z.1 y ^ r) z.2 := by
  have hnum : Measurable fun z : X × X ↦ Real.exp (-dist z.1 z.2 ^ r / lam) :=
    measurable_exp_neg_dist_rpow lam r
  have hden : Measurable fun ξ : X ↦ ∫ η, Real.exp (-dist ξ η ^ r / lam) ∂Q :=
    hnum.stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.div hnum (hden.comp measurable_fst)

private lemma integrable_exp_neg_dist_rpow {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (Q : Measure X) [IsFiniteMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) (r : ℝ) (ξ : X) :
    Integrable (fun y ↦ Real.exp (-dist ξ y ^ r / lam)) Q := by
  have hmeas : Measurable fun y ↦ Real.exp (-dist ξ y ^ r / lam) :=
    (((continuous_const.dist continuous_id).measurable.pow_const r).neg.div_const lam).exp
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all Q fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_div, Right.neg_nonpos_iff]
  exact div_nonneg (Real.rpow_nonneg dist_nonneg r) hlam.le

/-- The explicit optimal conditional Gibbs kernel `ξ ↦ Q.tilted (fun y ↦ -dist ξ y ^ r / lam)`.
-/
noncomputable def optimalGibbsKernel {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (Q : Measure X) [SFinite Q] (lam r : ℝ) : ProbabilityTheory.Kernel X X where
  toFun ξ := Q.tilted fun y ↦ -dist ξ y ^ r / lam
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [tilted_eq_withDensity_softminDensity, withDensity_apply _ hs]
    exact (measurable_softminDensity_prod Q lam r).ennreal_ofReal.lintegral_prod_right'

/-- Pointwise evaluation formula for `optimalGibbsKernel`. -/
theorem optimalGibbsKernel_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (Q : Measure X) [SFinite Q] (lam r : ℝ) (ξ : X) :
    optimalGibbsKernel Q lam r ξ = Q.tilted fun y ↦ -dist ξ y ^ r / lam :=
  rfl

/-- `optimalGibbsKernel` is always a finite kernel (uniformly bounded by `1`). -/
instance isFiniteKernel_optimalGibbsKernel {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (Q : Measure X) [SFinite Q] (lam r : ℝ) :
    ProbabilityTheory.IsFiniteKernel (optimalGibbsKernel Q lam r) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun ξ ↦ ?_⟩⟩
  rw [optimalGibbsKernel_apply]
  rcases eq_zero_or_isProbabilityMeasure (Q.tilted fun y ↦ -dist ξ y ^ r / lam) with h | h
  · simp [h]
  · simp

/-- For a probability measure `Q` and `0 < lam`, `optimalGibbsKernel Q lam r` is a Markov
kernel. -/
theorem isMarkovKernel_optimalGibbsKernel {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (Q : Measure X) [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    ProbabilityTheory.IsMarkovKernel (optimalGibbsKernel Q lam r) :=
  ⟨fun ξ ↦ isProbabilityMeasure_tilted (integrable_exp_neg_dist_rpow Q hlam r ξ)⟩

/-- Explicit joint Gibbs plan `optimalGibbsPlan P Q lam r` minimizing the free-second-marginal
entropic quantization problem. -/
noncomputable def optimalGibbsPlan {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) (lam r : ℝ) : Measure (X × X) :=
  (P.prod Q).withDensity fun z ↦ ENNReal.ofReal (softminDensity Q lam (fun y ↦ dist z.1 y ^ r) z.2)

/-- Definitional expansion of `optimalGibbsPlan`. -/
theorem optimalGibbsPlan_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) (lam r : ℝ) :
    optimalGibbsPlan P Q lam r =
      (P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (softminDensity Q lam (fun y ↦ dist z.1 y ^ r) z.2) :=
  rfl

/-- Disintegration equality `P ⊗ₘ optimalGibbsKernel Q lam r = optimalGibbsPlan P Q lam r`. -/
theorem optimalGibbsPlan_eq_compProd {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P Q : Measure X) [SFinite P] [SFinite Q] (lam r : ℝ) :
    P ⊗ₘ optimalGibbsKernel Q lam r = optimalGibbsPlan P Q lam r := by
  ext s hs
  rw [Measure.compProd_apply hs, optimalGibbsPlan_def, withDensity_apply _ hs,
    ← lintegral_indicator hs,
    lintegral_prod _ ((measurable_softminDensity_prod Q lam r).ennreal_ofReal.indicator
      hs).aemeasurable]
  refine lintegral_congr fun ξ ↦ ?_
  rw [optimalGibbsKernel_apply, tilted_eq_withDensity_softminDensity,
    withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

/-- The first marginal of `optimalGibbsPlan P Q lam r` is `P`. -/
theorem optimalGibbsPlan_fst {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P Q : Measure X) [SFinite P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    (optimalGibbsPlan P Q lam r).fst = P := by
  have : ProbabilityTheory.IsMarkovKernel (optimalGibbsKernel Q lam r) :=
    isMarkovKernel_optimalGibbsKernel Q hlam r
  rw [← optimalGibbsPlan_eq_compProd, Measure.fst_compProd]

/-- For probability measures `P, Q` with `0 < lam`, `optimalGibbsPlan P Q lam r` is a probability
measure. -/
theorem isProbabilityMeasure_optimalGibbsPlan {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    IsProbabilityMeasure (optimalGibbsPlan P Q lam r) := by
  have : ProbabilityTheory.IsMarkovKernel (optimalGibbsKernel Q lam r) :=
    isMarkovKernel_optimalGibbsKernel Q hlam r
  rw [← optimalGibbsPlan_eq_compProd]
  infer_instance

/-- `optimalGibbsPlan P Q lam r` is a finite measure whenever `P` is finite and `Q` is
`σ`-finite/s-finite. -/
instance isFiniteMeasure_optimalGibbsPlan {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P Q : Measure X) [IsFiniteMeasure P] [SFinite Q] (lam r : ℝ) :
    IsFiniteMeasure (optimalGibbsPlan P Q lam r) := by
  rw [← optimalGibbsPlan_eq_compProd]
  infer_instance

private lemma nonempty_of_prob {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [IsProbabilityMeasure Q] : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : Q Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty]
  rw [measure_univ] at h0
  exact one_ne_zero h0

/-- The conditional kernel of `optimalGibbsPlan P Q lam r` agrees `P`-almost everywhere with
`optimalGibbsKernel Q lam r`. -/
theorem condKernel_optimalGibbsPlan {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    (optimalGibbsPlan P Q lam r).condKernel =ᵐ[P] optimalGibbsKernel Q lam r := by
  have hfst : (optimalGibbsPlan P Q lam r).fst = P := optimalGibbsPlan_fst P Q hlam r
  have hdis : optimalGibbsPlan P Q lam r =
      (optimalGibbsPlan P Q lam r).fst ⊗ₘ optimalGibbsKernel Q lam r := by
    rw [hfst, optimalGibbsPlan_eq_compProd]
  have heq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (optimalGibbsKernel Q lam r) hdis
  rw [hfst] at heq
  filter_upwards [heq] with x hx
  exact hx.symm

private lemma ofReal_dist_rpow_eq {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    ENNReal.ofReal (dist x y ^ r) = edist x y ^ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr_pos.le]

/-- Gibbs variational identity for the free-marginal quantization objective: for any plan `π`
with first marginal `P`, the entropic quantization objective decomposes in `ℝ≥0∞` as the
smooth-minimum integral plus `lam * klDiv π (optimalGibbsPlan P Q lam r)`. -/
theorem freeMarginalObjective_eq_optimalGibbsPlan_klDiv_add {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r)
    {π : Measure (X × X)} (hπ : π.fst = P) :
    ENNReal.ofReal lam * InformationTheory.klDiv π (optimalGibbsPlan P Q lam r) +
        ∫⁻ ξ, ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r)) ∂P =
      ∫⁻ z, edist z.1 z.2 ^ r ∂π +
        ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) := by
  have : Nonempty X := nonempty_of_prob Q
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ, measure_univ]⟩
  have : IsMarkovKernel (optimalGibbsKernel Q lam r) :=
    isMarkovKernel_optimalGibbsKernel Q hlam r
  have h_dis : P ⊗ₘ π.condKernel = π := by
    conv_rhs => rw [← π.disintegrate π.condKernel]
    rw [hπ]
  have h_plan : P ⊗ₘ optimalGibbsKernel Q lam r = optimalGibbsPlan P Q lam r :=
    optimalGibbsPlan_eq_compProd P Q lam r
  have h_prod : P ⊗ₘ Kernel.const X Q = P.prod Q := Measure.compProd_const
  have h_point : ∀ ξ : X,
      ENNReal.ofReal lam *
          InformationTheory.klDiv (π.condKernel ξ) (optimalGibbsKernel Q lam r ξ) +
        ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r)) =
      ∫⁻ y, edist ξ y ^ r ∂(π.condKernel ξ) +
        ENNReal.ofReal lam * InformationTheory.klDiv (π.condKernel ξ) (Kernel.const X Q ξ) := by
    intro ξ
    have htilted := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log
      (μ := π.condKernel ξ) (ν := Q) (f := fun y ↦ dist ξ y ^ r / lam)
      (((continuous_const.dist continuous_id).measurable.pow_const r).div_const lam).aemeasurable
      (ae_of_all Q fun y ↦ div_nonneg (Real.rpow_nonneg dist_nonneg r) hlam.le)
    have hmul := congrArg (ENNReal.ofReal lam * ·) htilted
    simp only [mul_add] at hmul
    have hsmin_eq :
        ENNReal.ofReal lam *
            ENNReal.ofReal (-Real.log (∫ y, Real.exp (-(dist ξ y ^ r / lam)) ∂Q)) =
          ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r)) := by
      rw [← ENNReal.ofReal_mul hlam.le]
      congr 1; simp only [smoothMinReal_def, neg_div]; ring
    have hcost_eq :
        ENNReal.ofReal lam * ∫⁻ y, ENNReal.ofReal (dist ξ y ^ r / lam) ∂(π.condKernel ξ) =
          ∫⁻ y, edist ξ y ^ r ∂(π.condKernel ξ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.ofReal_mul hlam.le, mul_div_cancel₀ _ hlam.ne', ofReal_dist_rpow_eq hr]
    have hker_eq : (Q.tilted fun y ↦ -(dist ξ y ^ r / lam)) = optimalGibbsKernel Q lam r ξ := by
      rw [optimalGibbsKernel_apply]; congr 1; ext y; ring
    rw [hsmin_eq, hcost_eq, hker_eq] at hmul
    exact hmul
  have h_smin_meas :
      Measurable fun ξ ↦ ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r)) := by
    have hden : Measurable fun ξ ↦ ∫ y, Real.exp (-dist ξ y ^ r / lam) ∂Q :=
      (measurable_exp_neg_dist_rpow lam r).stronglyMeasurable.integral_prod_right'.measurable
    exact (hden.log.const_mul (-lam)).ennreal_ofReal
  have h_int : ∫⁻ ξ, (ENNReal.ofReal lam *
        InformationTheory.klDiv (π.condKernel ξ) (optimalGibbsKernel Q lam r ξ) +
      ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r))) ∂P =
      ∫⁻ ξ, (∫⁻ y, edist ξ y ^ r ∂(π.condKernel ξ) +
        ENNReal.ofReal lam *
          InformationTheory.klDiv (π.condKernel ξ) (Kernel.const X Q ξ)) ∂P :=
    lintegral_congr h_point
  rw [lintegral_add_right _ h_smin_meas,
    lintegral_add_right _
      ((Kernel.measurable_klDiv π.condKernel (Kernel.const X Q)).const_mul _),
    lintegral_const_mul _ (Kernel.measurable_klDiv π.condKernel (optimalGibbsKernel Q lam r)),
    lintegral_const_mul _ (Kernel.measurable_klDiv π.condKernel (Kernel.const X Q))] at h_int
  have hkl1 : ∫⁻ ξ, InformationTheory.klDiv (π.condKernel ξ) (optimalGibbsKernel Q lam r ξ) ∂P =
      InformationTheory.klDiv π (optimalGibbsPlan P Q lam r) := by
    rw [← TauCeti.klDiv_compProd_right, h_dis, h_plan]
  have hkl2 : ∫⁻ ξ, InformationTheory.klDiv (π.condKernel ξ) (Kernel.const X Q ξ) ∂P =
      InformationTheory.klDiv π (P.prod Q) := by
    rw [← TauCeti.klDiv_compProd_right, h_dis, h_prod]
  have hcost : ∫⁻ ξ, ∫⁻ y, edist ξ y ^ r ∂(π.condKernel ξ) ∂P = ∫⁻ z, edist z.1 z.2 ^ r ∂π := by
    rw [← Measure.lintegral_compProd (measurable_edist.pow_const r), h_dis]
  rwa [hkl1, hkl2, hcost] at h_int

/-- For probability measures `P, Q`, `0 < lam`, and `0 ≤ r`, the free-second-marginal entropic
quantization infimum equals the `P`-integral of `smoothMinReal` and is attained by
`optimalGibbsPlan P Q lam r`. -/
theorem prop_Best_1 {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    freeMarginalQuantCost P Q lam r =
        ∫⁻ ξ, ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r)) ∂P ∧
      (optimalGibbsPlan P Q lam r).fst = P ∧
      ∫⁻ z, edist z.1 z.2 ^ r ∂(optimalGibbsPlan P Q lam r) +
          ENNReal.ofReal lam *
            InformationTheory.klDiv (optimalGibbsPlan P Q lam r) (P.prod Q) =
        freeMarginalQuantCost P Q lam r := by
  have hfst : (optimalGibbsPlan P Q lam r).fst = P := optimalGibbsPlan_fst P Q hlam r
  have : IsProbabilityMeasure (optimalGibbsPlan P Q lam r) :=
    isProbabilityMeasure_optimalGibbsPlan P Q hlam r
  have h_att := freeMarginalObjective_eq_optimalGibbsPlan_klDiv_add P Q hlam hr hfst
  rw [InformationTheory.klDiv_self, mul_zero, zero_add] at h_att
  have h_val : freeMarginalQuantCost P Q lam r =
      ∫⁻ ξ, ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r)) ∂P := by
    refine le_antisymm ?_ (le_freeMarginalQuantCost fun π hπ ↦ ?_)
    · rw [h_att]; exact freeMarginalQuantCost_le hfst lam r
    · rw [← freeMarginalObjective_eq_optimalGibbsPlan_klDiv_add P Q hlam hr hπ]; exact le_add_self
  exact ⟨h_val, hfst, h_att.symm.trans h_val.symm⟩

/-- Uniqueness of the minimizer in `prop_Best_1` when `freeMarginalQuantCost P Q lam r ≠ ⊤`. -/
theorem eq_optimalGibbsPlan_of_freeMarginalQuantCost {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r)
    (hfin : freeMarginalQuantCost P Q lam r ≠ ⊤)
    {π : Measure (X × X)} (hπ : π.fst = P)
    (hopt : ∫⁻ z, edist z.1 z.2 ^ r ∂π +
        ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) =
      freeMarginalQuantCost P Q lam r) :
    π = optimalGibbsPlan P Q lam r := by
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ, measure_univ]⟩
  have : IsProbabilityMeasure (optimalGibbsPlan P Q lam r) :=
    isProbabilityMeasure_optimalGibbsPlan P Q hlam r
  have hval := (prop_Best_1 P Q hlam hr).1
  have hid := freeMarginalObjective_eq_optimalGibbsPlan_klDiv_add P Q hlam hr hπ
  rw [hopt, hval] at hid
  have hne : ∫⁻ ξ, ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r)) ∂P ≠ ⊤ :=
    hval ▸ hfin
  have hzero : ENNReal.ofReal lam *
      InformationTheory.klDiv π (optimalGibbsPlan P Q lam r) = 0 := by
    nth_rw 2 [← zero_add (∫⁻ ξ, ENNReal.ofReal (smoothMinReal Q lam (fun y ↦ dist ξ y ^ r)) ∂P)]
      at hid
    exact (ENNReal.add_left_inj hne).mp hid
  rcases mul_eq_zero.mp hzero with hlam0 | hkl0
  · exact absurd hlam0 (ENNReal.ofReal_pos.mpr hlam).ne'
  · exact InformationTheory.klDiv_eq_zero_iff.mp hkl0

/-- If `InformationTheory.klDiv π (P.prod Q) ≠ ⊤`, then `π.snd ≪ Q`. -/
theorem rem_328 {X : Type*} [MeasurableSpace X] (P Q : Measure X) [SFinite Q]
    {π : Measure (X × X)} (hkl : InformationTheory.klDiv π (P.prod Q) ≠ ⊤) :
    π.snd ≪ Q := by
  have hac : π ≪ P.prod Q := klDiv_absolutelyContinuous hkl
  have hsnd : π.snd ≪ (P.prod Q).snd := hac.map measurable_snd
  refine hsnd.trans (Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_)
  rw [Measure.snd_apply hs, show (Prod.snd ⁻¹' s : Set (X × X)) = Set.univ ×ˢ s from by ext; simp,
    Measure.prod_prod, hs0, mul_zero]

/-- The second marginal of `optimalGibbsPlan P Q lam r` has density
`η ↦ ENNReal.ofReal (∫ ξ, softminDensity Q lam (fun y ↦ dist ξ y ^ r) η ∂P)` with respect to `Q`.
-/
theorem snd_optimalGibbsPlan_eq_withDensity {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    (optimalGibbsPlan P Q lam r).snd =
      Q.withDensity fun η ↦ ENNReal.ofReal
        (∫ ξ, softminDensity Q lam (fun y ↦ dist ξ y ^ r) η ∂P) := by
  let f : X × X → ℝ := fun z ↦ softminDensity Q lam (fun y ↦ dist z.1 y ^ r) z.2
  have hf_meas : Measurable f := measurable_softminDensity_prod Q lam r
  have hf_nn : ∀ ξ η, 0 ≤ f (ξ, η) := fun ξ η ↦ by
    dsimp only [f, softminDensity_def]
    exact div_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  let g : X → ℝ≥0∞ := fun η ↦ ∫⁻ ξ, ENNReal.ofReal (f (ξ, η)) ∂P
  have hg_meas : Measurable g := hf_meas.ennreal_ofReal.lintegral_prod_left'
  have h_snd_eq : (optimalGibbsPlan P Q lam r).snd = Q.withDensity g := by
    ext B hB
    rw [Measure.snd_apply hB, optimalGibbsPlan_def, withDensity_apply _ (measurable_snd hB),
      withDensity_apply _ hB, ← lintegral_indicator (measurable_snd hB),
      ← lintegral_indicator hB,
      lintegral_prod_symm _ (hf_meas.ennreal_ofReal.indicator (measurable_snd hB)).aemeasurable]
    refine lintegral_congr fun η ↦ ?_
    by_cases hηB : η ∈ B <;> simp [hηB, g, f]
  have hg_int_one : ∫⁻ η, g η ∂Q = 1 := by
    have : IsProbabilityMeasure (optimalGibbsPlan P Q lam r) :=
      isProbabilityMeasure_optimalGibbsPlan P Q hlam r
    have h1 : (optimalGibbsPlan P Q lam r).snd Set.univ = 1 := by simp
    rwa [h_snd_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hg_ae : g =ᵐ[Q] fun η ↦ ENNReal.ofReal (∫ ξ, f (ξ, η) ∂P) := by
    filter_upwards [ae_lt_top hg_meas (hg_int_one ▸ ENNReal.one_ne_top)] with η hη
    have hint : Integrable (fun ξ ↦ f (ξ, η)) P :=
      (lintegral_ofReal_ne_top_iff_integrable
        (hf_meas.comp measurable_prodMk_right).aestronglyMeasurable
        (ae_of_all P fun ξ ↦ hf_nn ξ η)).mp hη.ne
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P fun ξ ↦ hf_nn ξ η)).symm
  exact h_snd_eq.trans (withDensity_congr_ae hg_ae)

/-- The second marginal of `optimalGibbsPlan P Q lam r` equals `Q.withDensity Z` and has
Radon–Nikodym derivative `Q`-almost everywhere equal to
`η ↦ ENNReal.ofReal (∫ ξ, softminDensity Q lam (fun y ↦ dist ξ y ^ r) η ∂P)`. -/
theorem lem_356 {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    (optimalGibbsPlan P Q lam r).snd =
        Q.withDensity (fun η ↦ ENNReal.ofReal
          (∫ ξ, softminDensity Q lam (fun y ↦ dist ξ y ^ r) η ∂P)) ∧
      (optimalGibbsPlan P Q lam r).snd.rnDeriv Q =ᵐ[Q]
        fun η ↦ ENNReal.ofReal (∫ ξ, softminDensity Q lam (fun y ↦ dist ξ y ^ r) η ∂P) := by
  have hwd := snd_optimalGibbsPlan_eq_withDensity P Q hlam r
  have hmeas : Measurable fun η ↦ ENNReal.ofReal
      (∫ ξ, softminDensity Q lam (fun y ↦ dist ξ y ^ r) η ∂P) :=
    ((measurable_softminDensity_prod Q lam r).stronglyMeasurable.integral_prod_left'.measurable
      ).ennreal_ofReal
  refine ⟨hwd, ?_⟩
  rw [hwd]
  exact Measure.rnDeriv_withDensity Q hmeas

end OptimalGibbsKernelAndPlan

/-! ### Section 3.2–3.3: Flexible marginals and discrete Shannon entropy -/

section FlexibleMarginalAndEntropy

private lemma withDensity_comp_snd_prod {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure Q] {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    (P.prod Q).withDensity (fun z : X × X ↦ g z.2) = P.prod (Q.withDensity g) := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, Measure.prod_apply hs]
  rw [lintegral_prod (fun z ↦ s.indicator (fun z ↦ g z.2) z)
    ((hg.comp measurable_snd).indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

/-- Pythagorean identity for product references: `klDiv π (P.prod Q) = klDiv π.snd Q +
klDiv π (P.prod π.snd)` in `ℝ≥0∞`. -/
theorem klDiv_prod_eq_klDiv_snd_add_klDiv_prod_snd {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (π : Measure (X × X)) [IsFiniteMeasure π] :
    InformationTheory.klDiv π (P.prod Q) =
      InformationTheory.klDiv π.snd Q + InformationTheory.klDiv π (P.prod π.snd) := by
  have hmap : (P.prod Q).map Prod.snd = Q := by change (P.prod Q).snd = Q; simp
  by_cases hac : π.snd ≪ Q
  · have hfit : (P.prod Q).fitLaw Prod.snd π.snd = P.prod π.snd := by
      rw [Measure.fitLaw_def, hmap,
        withDensity_comp_snd_prod P Q (Measure.measurable_rnDeriv π.snd Q),
        Measure.withDensity_rnDeriv_eq π.snd Q hac]
    have key := TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw (π := P.prod Q) (σ := π)
      measurable_snd rfl
    change InformationTheory.klDiv π (P.prod Q) =
      InformationTheory.klDiv π.snd ((P.prod Q).map Prod.snd) +
        InformationTheory.klDiv π ((P.prod Q).fitLaw Prod.snd π.snd) at key
    rwa [hmap, hfit] at key
  · have hnot : ¬ π ≪ P.prod Q := fun h ↦ hac (by
      have hm := h.map measurable_snd
      rwa [hmap] at hm)
    simp [InformationTheory.klDiv_of_not_ac hnot, InformationTheory.klDiv_of_not_ac hac]

/-- Replacing `Q` by the second marginal `π.snd` never increases the Kullback–Leibler divergence
`klDiv π (P.prod π.snd) ≤ klDiv π (P.prod Q)`. -/
theorem prop_444 {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (π : Measure (X × X)) [IsFiniteMeasure π] :
    InformationTheory.klDiv π (P.prod π.snd) ≤ InformationTheory.klDiv π (P.prod Q) := by
  rw [klDiv_prod_eq_klDiv_snd_add_klDiv_prod_snd P Q π]
  exact le_add_self

/-- Replacing `Q` by `π.snd` does not increase the fixed-marginal or free-marginal quantization
objective of any plan `π` with first marginal `P`. -/
theorem prop_444_quantCost {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {π : Measure (X × X)} (hπ : π.fst = P) (lam r : ℝ) :
    freeMarginalQuantCost P π.snd lam r ≤ fixedMarginalQuantCost P π.snd lam r ∧
      fixedMarginalQuantCost P π.snd lam r ≤
        ∫⁻ z, edist z.1 z.2 ^ r ∂π + ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) := by
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ, measure_univ]⟩
  refine ⟨freeMarginalQuantCost_le_fixedMarginalQuantCost P π.snd lam r, ?_⟩
  refine (fixedMarginalQuantCost_le ⟨hπ, rfl⟩ lam r).trans ?_
  gcongr
  exact prop_444 P Q π

/-- Substituting the second marginal of `optimalGibbsPlan P Q lam r` does not increase the
quantization value. -/
theorem prop_444_optimalGibbsPlan {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    fixedMarginalQuantCost P (optimalGibbsPlan P Q lam r).snd lam r ≤
      freeMarginalQuantCost P Q lam r := by
  obtain ⟨_, hfst, h_att⟩ := prop_Best_1 P Q hlam hr
  exact (prop_444_quantCost P Q hfst lam r).2.trans_eq h_att

/-- Discrete real-valued cross-entropy `H(P, Q) = -∑ x, P.real {x} * log (Q.real {x})` on a
finite space `X`. -/
noncomputable def discreteCrossEntropy {X : Type*} [Fintype X] [MeasurableSpace X]
    (P Q : Measure X) : ℝ :=
  -∑ x : X, P.real {x} * Real.log (Q.real {x})

/-- Definitional expansion of `discreteCrossEntropy`. -/
theorem discreteCrossEntropy_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (P Q : Measure X) :
    discreteCrossEntropy P Q = -∑ x : X, P.real {x} * Real.log (Q.real {x}) :=
  rfl

/-- At `Q = P`, `discreteCrossEntropy P P` equals `InformationTheory.shannonEntropyReal P`. -/
@[simp]
theorem discreteCrossEntropy_self {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure X) :
    discreteCrossEntropy P P = InformationTheory.shannonEntropyReal P := by
  rw [discreteCrossEntropy_def, InformationTheory.shannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Real.negMulLog]
  ring

private lemma pmf_support_subset_of_ac {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) :
    P.toPMF.support ⊆ Q.toPMF.support := by
  intro x hx
  rw [PMF.mem_support_iff, Measure.toPMF_apply] at hx ⊢
  intro hq
  exact hx (hPQ hq)

/-- Identification of `InformationTheory.pmfCrossEntropy P.toPMF Q.toPMF` with
`ENNReal.ofReal (discreteCrossEntropy P Q)` under `P ≪ Q`. -/
theorem pmfCrossEntropy_toPMF_eq_ofReal_discreteCrossEntropy {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    InformationTheory.pmfCrossEntropy P.toPMF Q.toPMF =
      ENNReal.ofReal (discreteCrossEntropy P Q) := by
  rw [InformationTheory.pmfCrossEntropy_fintype (pmf_support_subset_of_ac hPQ),
    discreteCrossEntropy_def, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Measure.toPMF_apply, Measure.real]
  ring

/-- Cross-entropy decomposition of `klDiv`: on a finite measurable singleton space, when `P ≪ Q`,
`(klDiv P Q).toReal = discreteCrossEntropy P Q - shannonEntropyReal P` and
`klDiv P Q = ENNReal.ofReal (discreteCrossEntropy P Q - shannonEntropyReal P)`. -/
theorem klDiv_eq_crossEntropy_sub_shannonEntropy {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    (InformationTheory.klDiv P Q).toReal =
        discreteCrossEntropy P Q - InformationTheory.shannonEntropyReal P ∧
      InformationTheory.klDiv P Q =
        ENNReal.ofReal (discreteCrossEntropy P Q - InformationTheory.shannonEntropyReal P) := by
  have hdec := InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv P.toPMF Q.toPMF
  rw [P.toPMF_toMeasure, Q.toPMF_toMeasure,
    pmfCrossEntropy_toPMF_eq_ofReal_discreteCrossEntropy P Q hPQ,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← InformationTheory.shannonEntropyReal_toMeasure, P.toPMF_toMeasure] at hdec
  have hfin : InformationTheory.klDiv P Q ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hPQ Integrable.of_finite
  have htoReal := congrArg ENNReal.toReal hdec
  have hnonneg : 0 ≤ discreteCrossEntropy P Q := by
    rw [discreteCrossEntropy_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rw [neg_mul_eq_mul_neg]
    by_cases hpx : P.real {x} = 0
    · simp [hpx]
    · have hqx : Q {x} ≠ 0 := fun h0 ↦ hpx (by simp [Measure.real, hPQ h0])
      have hqp : 0 < Q.real {x} := ENNReal.toReal_pos hqx (measure_ne_top Q {x})
      have hq1 : Q.real {x} ≤ 1 := by simp
      exact mul_nonneg measureReal_nonneg (neg_nonneg.mpr (Real.log_nonpos hqp.le hq1))
  rw [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,
    ENNReal.toReal_ofReal (InformationTheory.shannonEntropyReal_nonneg P)] at htoReal
  have hsub : (InformationTheory.klDiv P Q).toReal =
      discreteCrossEntropy P Q - InformationTheory.shannonEntropyReal P := by linarith
  exact ⟨hsub, by rw [← hsub, ENNReal.ofReal_toReal hfin]⟩

/-- On a finite measurable singleton space, every coupling `π` of `P` and `Q` is automatically
absolutely continuous with respect to `P.prod Q`. -/
theorem isCoupling_absolutelyContinuous_prod {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P Q : Measure X} {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π P Q) : π ≪ P.prod Q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  have hsub : s ⊆ ⋃ z ∈ s, ({z} : Set (X × X)) := fun z hz ↦ Set.mem_biUnion hz rfl
  refine measure_mono_null hsub (measure_biUnion_null_iff (Set.to_countable s) |>.mpr fun z hz ↦ ?_)
  have hprod0 : (P.prod Q) {z} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hz) hs0
  have hsing : ({z} : Set (X × X)) = {z.1} ×ˢ {z.2} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [hsing, Measure.prod_prod] at hprod0
  rcases mul_eq_zero.mp hprod0 with hP0 | hQ0
  · have h1 : π ({z.1} ×ˢ Set.univ) = 0 := by
      rw [show ({z.1} ×ˢ (Set.univ : Set X)) = Prod.fst ⁻¹' {z.1} from by ext; simp,
        ← Measure.fst_apply (measurableSet_singleton z.1), hπ.fst_eq, hP0]
    exact measure_mono_null
      (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; exact ⟨rfl, trivial⟩) h1
  · have h2 : π (Set.univ ×ˢ {z.2}) = 0 := by
      rw [show ((Set.univ : Set X) ×ˢ {z.2}) = Prod.snd ⁻¹' {z.2} from by ext; simp,
        ← Measure.snd_apply (measurableSet_singleton z.2), hπ.snd_eq, hQ0]
    exact measure_mono_null
      (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; exact ⟨trivial, rfl⟩) h2

/-- Cross-entropy invariance for couplings: on a finite measurable singleton space,
`discreteCrossEntropy π (P.prod Q) = shannonEntropyReal P + shannonEntropyReal Q` for every
coupling `π` of `P` and `Q`. -/
theorem crossEntropy_prod_coupling_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P Q : Measure X} [IsFiniteMeasure P]
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π P Q) :
    discreteCrossEntropy π (P.prod Q) =
      InformationTheory.shannonEntropyReal P + InformationTheory.shannonEntropyReal Q := by
  have : IsFiniteMeasure π := ⟨by rw [← Measure.fst_univ, hπ.fst_eq]; exact measure_lt_top P _⟩
  have hfst_sum : ∀ x : X, ∑ y : X, π.real {(x, y)} = P.real {x} := fun x ↦ by
    have hdisj : Pairwise (fun y₁ y₂ : X ↦ Disjoint ({(x, y₁)} : Set (X × X)) {(x, y₂)}) :=
      fun _ _ hy ↦ Set.disjoint_singleton.mpr (by simp [hy])
    have hunion : (⋃ y : X, ({(x, y)} : Set (X × X))) = Prod.fst ⁻¹' {x} := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hmeas : π (⋃ y : X, ({(x, y)} : Set (X × X))) = ∑ y : X, π {(x, y)} := by
      rw [measure_iUnion hdisj (fun y ↦ measurableSet_singleton (x, y)), tsum_fintype]
    rw [hunion, ← Measure.fst_apply (measurableSet_singleton x), hπ.fst_eq] at hmeas
    have h1 := (congrArg ENNReal.toReal hmeas).symm
    rw [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top π _)] at h1; exact h1
  have hsnd_sum : ∀ y : X, ∑ x : X, π.real {(x, y)} = Q.real {y} := fun y ↦ by
    have hdisj : Pairwise (fun x₁ x₂ : X ↦ Disjoint ({(x₁, y)} : Set (X × X)) {(x₂, y)}) :=
      fun _ _ hx ↦ Set.disjoint_singleton.mpr (by simp [hx])
    have hunion : (⋃ x : X, ({(x, y)} : Set (X × X))) = Prod.snd ⁻¹' {y} := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hmeas : π (⋃ x : X, ({(x, y)} : Set (X × X))) = ∑ x : X, π {(x, y)} := by
      rw [measure_iUnion hdisj (fun x ↦ measurableSet_singleton (x, y)), tsum_fintype]
    rw [hunion, ← Measure.snd_apply (measurableSet_singleton y), hπ.snd_eq] at hmeas
    have h1 := (congrArg ENNReal.toReal hmeas).symm
    rw [ENNReal.toReal_sum (fun x _ ↦ measure_ne_top π _)] at h1; exact h1
  have hterm : ∀ x y : X,
      π.real {(x, y)} * Real.log ((P.prod Q).real {(x, y)}) =
        π.real {(x, y)} * Real.log (P.real {x}) + π.real {(x, y)} * Real.log (Q.real {y}) := by
    intro x y
    have hsing : ({(x, y)} : Set (X × X)) = {x} ×ˢ {y} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
    have hprod_real : (P.prod Q).real {(x, y)} = P.real {x} * Q.real {y} := by
      rw [hsing, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
    rw [hprod_real]
    by_cases hP0 : P.real {x} = 0
    · have hπ0 : π.real {(x, y)} = 0 := by
        have hle := Finset.single_le_sum (f := fun y' : X ↦ π.real {(x, y')})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ y)
        rw [hfst_sum x, hP0] at hle; exact le_antisymm hle measureReal_nonneg
      simp [hπ0]
    · by_cases hQ0 : Q.real {y} = 0
      · have hπ0 : π.real {(x, y)} = 0 := by
          have hle := Finset.single_le_sum (f := fun x' : X ↦ π.real {(x', y)})
            (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ x)
          rw [hsnd_sum y, hQ0] at hle; exact le_antisymm hle measureReal_nonneg
        simp [hπ0]
      · rw [Real.log_mul hP0 hQ0]; ring
  rw [discreteCrossEntropy_def, Fintype.sum_prod_type]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hfst_sum, hsnd_sum]
  rw [InformationTheory.shannonEntropyReal_def, InformationTheory.shannonEntropyReal_def]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Discrete KL-entropy formula: for any coupling `π` of probability measures `P` and `Q` on a
finite measurable singleton space,
`(klDiv π (P.prod Q)).toReal = shannonEntropyReal P + shannonEntropyReal Q - shannonEntropyReal π`.
-/
theorem discrete_entropic_eq_sub_shannonEntropy {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π P Q) :
    (InformationTheory.klDiv π (P.prod Q)).toReal =
        InformationTheory.shannonEntropyReal P + InformationTheory.shannonEntropyReal Q -
          InformationTheory.shannonEntropyReal π ∧
      InformationTheory.klDiv π (P.prod Q) = ENNReal.ofReal
        (InformationTheory.shannonEntropyReal P + InformationTheory.shannonEntropyReal Q -
          InformationTheory.shannonEntropyReal π) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hdec := klDiv_eq_crossEntropy_sub_shannonEntropy π (P.prod Q)
    (isCoupling_absolutelyContinuous_prod hπ)
  rwa [crossEntropy_prod_coupling_eq hπ] at hdec

/-- Discrete entropy equivalence: on a finite metric space with measurable singletons, the
fixed-marginal entropic quantization objective equals `∫ d^r dπ - λ H(π) + λ (H(P) + H(Q))`, and
minimizing over couplings `IsCoupling π P Q` is equivalent up to the constant `λ (H(P) + H(Q))` to
minimizing `∫ d^r dπ - λ H(π)`. -/
theorem discrete_softQuant_eq_entropy_min {X : Type*} [Fintype X] [MetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) :
    (∀ {π : Measure (X × X)}, TauCeti.IsCoupling π P Q →
      ∫⁻ z, edist z.1 z.2 ^ r ∂π + ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) =
        ENNReal.ofReal (∫ z, dist z.1 z.2 ^ r ∂π - lam * InformationTheory.shannonEntropyReal π +
          lam * (InformationTheory.shannonEntropyReal P +
            InformationTheory.shannonEntropyReal Q))) ∧
    (fixedMarginalQuantCost P Q lam r).toReal =
      (⨅ π : {π : Measure (X × X) // TauCeti.IsCoupling π P Q},
        ∫ z, dist z.1 z.2 ^ r ∂π.1 - lam * InformationTheory.shannonEntropyReal π.1) +
        lam * (InformationTheory.shannonEntropyReal P +
          InformationTheory.shannonEntropyReal Q) := by
  have hpt : ∀ {π : Measure (X × X)}, TauCeti.IsCoupling π P Q →
      ∫⁻ z, edist z.1 z.2 ^ r ∂π + ENNReal.ofReal lam * InformationTheory.klDiv π (P.prod Q) =
        ENNReal.ofReal (∫ z, dist z.1 z.2 ^ r ∂π - lam * InformationTheory.shannonEntropyReal π +
          lam * (InformationTheory.shannonEntropyReal P +
            InformationTheory.shannonEntropyReal Q)) := by
    intro π hπ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hcost : ∫⁻ z, edist z.1 z.2 ^ r ∂π = ENNReal.ofReal (∫ z, dist z.1 z.2 ^ r ∂π) := by
      rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (ae_of_all π fun z ↦ Real.rpow_nonneg dist_nonneg r)]
      exact lintegral_congr fun z ↦ (ofReal_dist_rpow_eq hr z.1 z.2).symm
    have hkl := (discrete_entropic_eq_sub_shannonEntropy P Q hπ).2
    have hkl_nn : 0 ≤ InformationTheory.shannonEntropyReal P +
        InformationTheory.shannonEntropyReal Q - InformationTheory.shannonEntropyReal π := by
      have h1 := (discrete_entropic_eq_sub_shannonEntropy P Q hπ).1
      linarith [ENNReal.toReal_nonneg (a := InformationTheory.klDiv π (P.prod Q))]
    have hcost_nn : 0 ≤ ∫ z, dist z.1 z.2 ^ r ∂π :=
      integral_nonneg fun z ↦ Real.rpow_nonneg dist_nonneg r
    rw [hcost, hkl, ← ENNReal.ofReal_mul hlam,
      ← ENNReal.ofReal_add hcost_nn (mul_nonneg hlam hkl_nn)]
    congr 1; ring
  refine ⟨@hpt, ?_⟩
  let C : ℝ := lam *
    (InformationTheory.shannonEntropyReal P + InformationTheory.shannonEntropyReal Q)
  let f : {π : Measure (X × X) // TauCeti.IsCoupling π P Q} → ℝ := fun π ↦
    ∫ z, dist z.1 z.2 ^ r ∂π.1 - lam * InformationTheory.shannonEntropyReal π.1
  have hf_bdd : ∀ π : {π : Measure (X × X) // TauCeti.IsCoupling π P Q}, -C ≤ f π := fun π ↦ by
    have : IsProbabilityMeasure π.1 := π.2.isProbabilityMeasure
    have hcost_nn : 0 ≤ ∫ z, dist z.1 z.2 ^ r ∂π.1 :=
      integral_nonneg fun z ↦ Real.rpow_nonneg dist_nonneg r
    have hkl_nn : 0 ≤ InformationTheory.shannonEntropyReal P +
        InformationTheory.shannonEntropyReal Q - InformationTheory.shannonEntropyReal π.1 := by
      have h1 := (discrete_entropic_eq_sub_shannonEntropy P Q π.2).1
      linarith [ENNReal.toReal_nonneg (a := InformationTheory.klDiv π.1 (P.prod Q))]
    have hsum : 0 ≤ f π + C := by dsimp only [f, C]; nlinarith
    linarith
  have hf_eq : ∀ π : {π : Measure (X × X) // TauCeti.IsCoupling π P Q},
      ∫⁻ z, edist z.1 z.2 ^ r ∂π.1 +
        ENNReal.ofReal lam * InformationTheory.klDiv π.1 (P.prod Q) =
      ENNReal.ofReal (f π + C) := fun π ↦ hpt π.2
  have : Nonempty {π : Measure (X × X) // TauCeti.IsCoupling π P Q} :=
    ⟨⟨P.prod Q, TauCeti.isCoupling_prod P Q⟩⟩
  have hbdd_below : BddBelow (Set.range f) := ⟨-C, by rintro _ ⟨π, rfl⟩; exact hf_bdd π⟩
  have hfixed_fin : fixedMarginalQuantCost P Q lam r ≠ ⊤ :=
    ne_top_of_le_ne_top (b := ENNReal.ofReal (f ⟨P.prod Q, TauCeti.isCoupling_prod P Q⟩ + C))
      ENNReal.ofReal_ne_top
      ((fixedMarginalQuantCost_le (TauCeti.isCoupling_prod P Q) lam r).trans_eq
        (hf_eq ⟨P.prod Q, TauCeti.isCoupling_prod P Q⟩))
  refine le_antisymm ?_ ?_
  · have hsub : (fixedMarginalQuantCost P Q lam r).toReal - C ≤ ⨅ π, f π := by
      refine le_ciInf fun π ↦ ?_
      have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((fixedMarginalQuantCost_le π.2 lam r).trans_eq (hf_eq π))
      rw [ENNReal.toReal_ofReal (by linarith [hf_bdd π])] at hle'
      linarith
    linarith
  · have hsum_nn : 0 ≤ (⨅ π, f π) + C := by linarith [le_ciInf hf_bdd]
    rw [← ENNReal.toReal_ofReal hsum_nn]
    refine ENNReal.toReal_mono hfixed_fin ?_
    rw [fixedMarginalQuantCost_eq_iInf P Q hlam r]
    refine le_iInf₂ fun π hπ ↦ ?_
    rw [hf_eq ⟨π, hπ⟩]
    exact ENNReal.ofReal_le_ofReal (by linarith [ciInf_le hbdd_below ⟨π, hπ⟩])

end FlexibleMarginalAndEntropy

/-! ### Section 4.1: Optimal weights for finitely supported reference measures -/

section OptimalDiscreteWeights

private lemma integral_finSumDirac {X : Type*} [MeasurableSpace X] {m : ℕ}
    {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (y : Fin m → X) {f : X → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (y j)) =
      ∑ j : Fin m, p j * f (y j) := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable f (ENNReal.ofReal (p j) • Measure.dirac (y j)) := fun j _ ↦
    (integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hp0 j), smul_eq_mul, integral_dirac' f (y j) hf]

/-- Specialization of `smoothMinReal` to a finite Dirac sum matches `weightedSmoothMin`. -/
theorem smoothMinReal_finSumDirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (y : Fin m → X) (lam r : ℝ) (ξ : X) :
    smoothMinReal (∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (y j)) lam
        (fun η ↦ dist ξ η ^ r) =
      weightedSmoothMin p lam (fun j ↦ dist ξ (y j) ^ r) := by
  have hmeas : Measurable fun η : X ↦ Real.exp (-dist ξ η ^ r / lam) :=
    (((continuous_const.dist continuous_id).measurable.pow_const r).neg.div_const lam).exp
  rw [smoothMinReal_def, weightedSmoothMin_def, integral_finSumDirac hp0 y hmeas.stronglyMeasurable]

/-- Pointwise equality between `softminDensity` for a finite Dirac sum and `weightedSoftmin`. -/
theorem softminDensity_finSumDirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (y : Fin m → X) (lam r : ℝ) (ξ : X) (j : Fin m) :
    softminDensity (∑ k : Fin m, ENNReal.ofReal (p k) • Measure.dirac (y k)) lam
        (fun η ↦ dist ξ η ^ r) (y j) =
      weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j := by
  have hmeas : Measurable fun η : X ↦ Real.exp (-dist ξ η ^ r / lam) :=
    (((continuous_const.dist continuous_id).measurable.pow_const r).neg.div_const lam).exp
  rw [softminDensity_def, weightedSoftmin_apply,
    integral_finSumDirac hp0 y hmeas.stronglyMeasurable]

/-- Weighted equality `p j * softminDensity ... (y j) = p j * weightedSoftmin ... j`. -/
theorem mul_softminDensity_finSumDirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (y : Fin m → X) (lam r : ℝ) (ξ : X) (j : Fin m) :
    p j * softminDensity (∑ k : Fin m, ENNReal.ofReal (p k) • Measure.dirac (y k)) lam
        (fun η ↦ dist ξ η ^ r) (y j) =
      p j * weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j := by
  rw [softminDensity_finSumDirac hp0]

/-- Optimal conditional softmin weight expectations `q j = ∫ ξ, weightedSoftmin ... j ∂P`. -/
noncomputable def optimalWeights {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (P : Measure X) {m : ℕ} (p : Fin m → ℝ) (y : Fin m → X) (lam r : ℝ) (j : Fin m) : ℝ :=
  ∫ ξ, weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j ∂P

/-- Definitional expansion of `optimalWeights`. -/
theorem optimalWeights_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (P : Measure X) {m : ℕ} (p : Fin m → ℝ) (y : Fin m → X) (lam r : ℝ) (j : Fin m) :
    optimalWeights P p y lam r j =
      ∫ ξ, weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j ∂P :=
  rfl

/-- Nonnegativity of `optimalWeights` when `∀ j, 0 ≤ p j`. -/
theorem optimalWeights_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (P : Measure X) {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (y : Fin m → X) (lam r : ℝ) (j : Fin m) :
    0 ≤ optimalWeights P p y lam r j :=
  integral_nonneg fun _ ↦ weightedSoftmin_nonneg hp0 lam _ j

/-- For a probability measure `P` and simplex weights `p`, the updated weights
`p j * optimalWeights P p y lam r j` sum to `1`. -/
theorem sum_mul_optimalWeights_eq_one {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (y : Fin m → X) (lam r : ℝ) :
    ∑ j, p j * optimalWeights P p y lam r j = 1 := by
  have hp_pos : ∃ k, 0 < p k := by
    by_contra! hnone
    have h0 : ∑ j : Fin m, p j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (hp0 j)
    linarith
  have hS : ∀ ξ : X, 0 < ∑ k : Fin m, p k * Real.exp (-(dist ξ (y k) ^ r) / lam) := fun ξ ↦
    sum_mul_exp_pos hp0 hp_pos lam (fun k ↦ dist ξ (y k) ^ r)
  have hmeas_ws : ∀ j : Fin m,
      Measurable fun ξ : X ↦ weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j := fun j ↦ by
    have hnum : Measurable fun ξ : X ↦ Real.exp (-(dist ξ (y j) ^ r) / lam) :=
      (((continuous_id.dist continuous_const).measurable.pow_const r).neg.div_const lam).exp
    have hden : Measurable fun ξ : X ↦
        ∑ k : Fin m, p k * Real.exp (-(dist ξ (y k) ^ r) / lam) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((((continuous_id.dist continuous_const).measurable.pow_const r).neg.div_const
          lam).exp).const_mul (p k)
    exact Measurable.div hnum hden
  have hle1 : ∀ (ξ : X) (j : Fin m),
      p j * weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j ≤ 1 := fun ξ j ↦ by
    have hterm := Finset.single_le_sum
      (f := fun k : Fin m ↦ p k * weightedSoftmin p lam (fun k' ↦ dist ξ (y k') ^ r) k)
      (fun k _ ↦ mul_nonneg (hp0 k) (weightedSoftmin_nonneg hp0 lam _ k)) (Finset.mem_univ j)
    rwa [sum_mul_weightedSoftmin_eq_one (hS ξ)] at hterm
  have hmul_int : ∀ j : Fin m,
      Integrable (fun ξ : X ↦ p j * weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j) P :=
    fun j ↦ (integrable_const (1 : ℝ)).mono' ((hmeas_ws j).const_mul (p j)).aestronglyMeasurable
      (ae_of_all P fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hp0 j) (weightedSoftmin_nonneg hp0 lam _ j))]
        exact hle1 ξ j)
  have hterm_eq : ∀ j : Fin m,
      p j * optimalWeights P p y lam r j =
        ∫ ξ, p j * weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j ∂P := fun j ↦ by
    rcases (hp0 j).eq_or_lt with h0 | hjpos
    · simp [← h0]
    · have hint_ws :
          Integrable (fun ξ : X ↦ weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j) P :=
        (integrable_const (p j)⁻¹).mono' (hmeas_ws j).aestronglyMeasurable
          (ae_of_all P fun ξ ↦ by
            rw [Real.norm_of_nonneg (weightedSoftmin_nonneg hp0 lam _ j)]
            exact (le_inv_mul_iff₀ hjpos).mpr (hle1 ξ j) |>.trans_eq (mul_one _))
      exact (integral_const_mul (p j) _).symm
  simp_rw [hterm_eq, ← integral_finsetSum Finset.univ (fun j _ ↦ hmul_int j)]
  have hsum1 : (fun ξ : X ↦ ∑ j : Fin m, p j * weightedSoftmin p lam (fun k ↦ dist ξ (y k) ^ r) j) =
      fun _ ↦ (1 : ℝ) := funext fun ξ ↦ sum_mul_weightedSoftmin_eq_one (hS ξ)
  rw [hsum1, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Explicit finite-Dirac-sum representation of `(optimalGibbsPlan P Q lam r).snd` when `Q` is
finitely supported. -/
theorem snd_optimalGibbsPlan_finSumDirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P : Measure X) [IsProbabilityMeasure P]
    {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (y : Fin m → X) {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    let Q := ∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (y j)
    (optimalGibbsPlan P Q lam r).snd =
      ∑ j : Fin m, ENNReal.ofReal (p j * optimalWeights P p y lam r j) • Measure.dirac (y j) := by
  intro Q
  have : IsProbabilityMeasure Q := isProbabilityMeasure_finSumDirac hp0 hp1 y
  have hwd := snd_optimalGibbsPlan_eq_withDensity P Q hlam r
  let Z : X → ℝ := fun η ↦ ∫ ξ, softminDensity Q lam (fun y' ↦ dist ξ y' ^ r) η ∂P
  have hZ_meas : Measurable Z :=
    ((measurable_softminDensity_prod Q lam r).stronglyMeasurable.integral_prod_left').measurable
  have hZy : ∀ j : Fin m, Z (y j) = optimalWeights P p y lam r j := fun j ↦
    integral_congr_ae (ae_of_all P fun ξ ↦ softminDensity_finSumDirac hp0 y lam r ξ j)
  ext s hs
  rw [hwd, withDensity_apply _ hs, ← lintegral_indicator hs, FunLike.coe_sum, Finset.sum_apply]
  change (∫⁻ η, s.indicator (fun η ↦ ENNReal.ofReal (Z η)) η ∂Q) = _
  rw [show Q = ∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (y j) from rfl,
    lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (hZ_meas.ennreal_ofReal.indicator hs),
    smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]
  by_cases hy : y j ∈ s
  · simp [Set.indicator_of_mem hy, hZy j, ← ENNReal.ofReal_mul (hp0 j)]
  · simp [Set.indicator_of_notMem hy]

/-- For an injective support map `y : Fin m → X`, the marginal weights of
`(optimalGibbsPlan P Q lam r).snd` are `p j * optimalWeights P p y lam r j`, and the
Radon–Nikodym ratio `(snd).real {y j} / Q.real {y j}` recovers `optimalWeights P p y lam r j`
whenever `0 < p j`. -/
theorem optimalWeights_eq_integral {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P]
    {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {y : Fin m → X} (hy : Function.Injective y) {lam : ℝ} (hlam : 0 < lam) (r : ℝ)
    (j : Fin m) :
    let Q := ∑ k : Fin m, ENNReal.ofReal (p k) • Measure.dirac (y k)
    (optimalGibbsPlan P Q lam r).snd {y j} = ENNReal.ofReal (p j * optimalWeights P p y lam r j) ∧
      (optimalGibbsPlan P Q lam r).snd.real {y j} = p j * optimalWeights P p y lam r j ∧
      (0 < p j → (optimalGibbsPlan P Q lam r).snd.real {y j} / Q.real {y j} =
        optimalWeights P p y lam r j) := by
  intro Q
  have hsnd := snd_optimalGibbsPlan_finSumDirac P hp0 hp1 y hlam r
  have heval : ∀ (w : Fin m → ℝ),
      (∑ k : Fin m, ENNReal.ofReal (w k) • Measure.dirac (y k)) {y j} =
        ENNReal.ofReal (w j) := fun w ↦ by
    rw [FunLike.coe_sum, Finset.sum_apply,
      Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
    · simp
    · have hne : y k ≠ y j := fun hEq ↦ hkj (hy hEq)
      simp [hne]
  have hQ_mass : Q {y j} = ENNReal.ofReal (p j) := heval p
  have hsnd_mass : (optimalGibbsPlan P Q lam r).snd {y j} =
      ENNReal.ofReal (p j * optimalWeights P p y lam r j) := by
    rw [hsnd]; exact heval _
  have hmul_nn : 0 ≤ p j * optimalWeights P p y lam r j :=
    mul_nonneg (hp0 j) (optimalWeights_nonneg P hp0 y lam r j)
  have hsnd_real : (optimalGibbsPlan P Q lam r).snd.real {y j} =
      p j * optimalWeights P p y lam r j := by
    rw [Measure.real, hsnd_mass, ENNReal.toReal_ofReal hmul_nn]
  refine ⟨hsnd_mass, hsnd_real, fun hpj ↦ ?_⟩
  have hQ_real : Q.real {y j} = p j := by
    rw [Measure.real, hQ_mass, ENNReal.toReal_ofReal (hp0 j)]
  rw [hsnd_real, hQ_real, mul_div_cancel_left₀ _ hpj.ne']

end OptimalDiscreteWeights

/-! ### Remark 3.2: Unregularized (`λ = 0`) min-over-support representation -/

section UnregularizedSupportLimit

/-- Pointwise identity `Metric.infEDist ξ s ^ r = ⨅ η ∈ s, edist ξ η ^ r` for `0 ≤ r` and
nonempty `s`. -/
theorem infDist_rpow_eq_iInf_support {X : Type*} [PseudoMetricSpace X]
    (ξ : X) {s : Set X} (hs : s.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    Metric.infEDist ξ s ^ r = ⨅ η ∈ s, edist ξ η ^ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [ENNReal.rpow_zero]
    symm
    refine le_antisymm ?_ (le_iInf₂ fun _ _ ↦ le_rfl)
    obtain ⟨η₀, hη₀⟩ := hs
    exact iInf₂_le η₀ hη₀
  · refine le_antisymm (le_iInf₂ fun η hη ↦
        ENNReal.rpow_le_rpow (Metric.infEDist_le_edist_of_mem hη) hr_pos.le) ?_
    have hinv : (⨅ η ∈ s, edist ξ η ^ r) ^ r⁻¹ ≤ Metric.infEDist ξ s := by
      refine Metric.le_infEDist.mpr fun η hη ↦ ?_
      calc (⨅ η' ∈ s, edist ξ η' ^ r) ^ r⁻¹
          ≤ (edist ξ η ^ r) ^ r⁻¹ :=
            ENNReal.rpow_le_rpow (iInf₂_le η hη) (inv_nonneg.mpr hr_pos.le)
        _ = edist ξ η := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one]
    calc (⨅ η ∈ s, edist ξ η ^ r)
        = ((⨅ η ∈ s, edist ξ η ^ r) ^ r⁻¹) ^ r := by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr_pos.ne', ENNReal.rpow_one]
      _ ≤ Metric.infEDist ξ s ^ r := ENNReal.rpow_le_rpow hinv hr_pos.le

/-- When `s` is compact and nonempty, `Metric.infEDist ξ s ^ r` is attained as `edist ξ η ^ r`
for some `η ∈ s`. -/
theorem exists_mem_infEDist_rpow_eq {X : Type*} [PseudoMetricSpace X]
    (ξ : X) {s : Set X} (hs_comp : IsCompact s) (hs_ne : s.Nonempty) (r : ℝ) :
    ∃ η ∈ s, Metric.infEDist ξ s ^ r = edist ξ η ^ r := by
  obtain ⟨η, hη, heq⟩ := hs_comp.exists_infEDist_eq_edist hs_ne ξ
  exact ⟨η, hη, by rw [heq]⟩

/-- Explicit measurable `δ`-approximate nearest-support selector `T : X → X` landing in
`Q.support`. -/
theorem exists_measurable_approx_selector_support {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (Q : Measure X) (hQ : Q ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : X → X, Measurable T ∧ (∀ ξ, T ξ ∈ Q.support) ∧
      ∀ ξ, edist ξ (T ξ) ≤ Metric.infEDist ξ Q.support + ENNReal.ofReal δ := by
  classical
  have hsupp_ne : Q.support.Nonempty := Measure.nonempty_support hQ
  have : Nonempty Q.support := hsupp_ne.to_subtype
  let u : ℕ → Q.support := TopologicalSpace.denseSeq Q.support
  have hdense : DenseRange u := TopologicalSpace.denseRange_denseSeq Q.support
  have h_exists : ∀ ξ : X, ∃ k : ℕ, dist ξ (u k : X) < Metric.infDist ξ Q.support + δ := by
    intro ξ
    have hlt : Metric.infDist ξ Q.support < Metric.infDist ξ Q.support + δ / 2 := by linarith
    obtain ⟨y, hy_supp, hy_dist⟩ := (Metric.infDist_lt_iff hsupp_ne).mp hlt
    obtain ⟨k, hk⟩ := hdense.exists_mem_open Metric.isOpen_ball
      ⟨⟨y, hy_supp⟩, Metric.mem_ball_self (half_pos hδ)⟩
    rw [Metric.mem_ball, dist_comm] at hk
    have htri := dist_triangle ξ y (u k : X)
    change dist (y : X) (u k : X) < δ / 2 at hk
    exact ⟨k, by linarith⟩
  let idx : X → ℕ := fun ξ ↦ Nat.find (h_exists ξ)
  let T : X → X := fun ξ ↦ (u (idx ξ) : X)
  have hopen_pred : ∀ k : ℕ,
      IsOpen {ξ : X | dist ξ (u k : X) < Metric.infDist ξ Q.support + δ} := fun k ↦
    isOpen_lt (continuous_id.dist continuous_const)
      ((Metric.continuous_infDist_pt Q.support).add continuous_const)
  have hidx_meas : Measurable idx := measurable_find h_exists fun k ↦ (hopen_pred k).measurableSet
  have hT_meas : Measurable T := (measurable_from_nat (f := fun k ↦ (u k : X))).comp hidx_meas
  refine ⟨T, hT_meas, fun ξ ↦ (u (idx ξ)).2, fun ξ ↦ ?_⟩
  have hspec : dist ξ (T ξ) < Metric.infDist ξ Q.support + δ := Nat.find_spec (h_exists ξ)
  calc edist ξ (T ξ)
      = ENNReal.ofReal (dist ξ (T ξ)) := edist_dist ξ (T ξ)
    _ ≤ ENNReal.ofReal (Metric.infDist ξ Q.support + δ) := ENNReal.ofReal_le_ofReal hspec.le
    _ = ENNReal.ofReal (Metric.infDist ξ Q.support) + ENNReal.ofReal δ :=
        ENNReal.ofReal_add Metric.infDist_nonneg hδ.le
    _ = Metric.infEDist ξ Q.support + ENNReal.ofReal δ := by
        rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hsupp_ne)]

private lemma add_rpow_le_two_rpow_mul {a b : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ≥0∞) ^ r * (a ^ r + b ^ r) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ r
      ≤ (2 * max a b) ^ r := ENNReal.rpow_le_rpow h1 hr
    _ = 2 ^ r * (max a b) ^ r := ENNReal.mul_rpow_of_nonneg 2 (max a b) hr
    _ ≤ 2 ^ r * (a ^ r + b ^ r) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

/-- Unregularized support-minimum representation: minimizing `∫⁻ z, edist z.1 z.2 ^ r ∂π` over
plans `π` with `π.fst = P` and `π.snd.support ⊆ Q.support` equals
`∫⁻ ξ, Metric.infEDist ξ Q.support ^ r ∂P`. -/
theorem unregularized_freeMarginal_eq_lintegral_infEDist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r : ℝ} (hr : 0 ≤ r) :
    ⨅ (π : Measure (X × X)) (_ : π.fst = P) (_ : π.snd.support ⊆ Q.support),
        ∫⁻ z, edist z.1 z.2 ^ r ∂π =
      ∫⁻ ξ, Metric.infEDist ξ Q.support ^ r ∂P := by
  have hQ0 : Q ≠ 0 := IsProbabilityMeasure.ne_zero Q
  have hinf_meas : Measurable fun ξ : X ↦ Metric.infEDist ξ Q.support ^ r :=
    Metric.continuous_infEDist.measurable.pow_const r
  refine le_antisymm ?_ ?_
  · by_cases htop : ∫⁻ ξ, Metric.infEDist ξ Q.support ^ r ∂P = ⊤
    · rw [htop]; exact le_top
    have hseq_exists : ∀ n : ℕ, ∃ T : X → X, Measurable T ∧ (∀ ξ, T ξ ∈ Q.support) ∧
        ∀ ξ, edist ξ (T ξ) ≤ Metric.infEDist ξ Q.support + ENNReal.ofReal ((n : ℝ) + 1)⁻¹ :=
      fun n ↦ exists_measurable_approx_selector_support Q hQ0 (by positivity)
    choose T hT_meas hT_supp hT_dist using hseq_exists
    let F : ℕ → X → ℝ≥0∞ := fun n ξ ↦
      (Metric.infEDist ξ Q.support + ENNReal.ofReal ((n : ℝ) + 1)⁻¹) ^ r
    have hF_meas : ∀ n, Measurable (F n) := fun n ↦
      (Metric.continuous_infEDist.measurable.add measurable_const).pow_const r
    have hF_bound : ∀ n, F n ≤ᵐ[P] fun ξ ↦
        (2 : ℝ≥0∞) ^ r * (Metric.infEDist ξ Q.support ^ r + 1) := fun n ↦ by
      refine ae_of_all P fun ξ ↦ ?_
      have hinv_le : ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by linarith))
      calc F n ξ
          ≤ (Metric.infEDist ξ Q.support + 1) ^ r :=
            ENNReal.rpow_le_rpow (add_le_add le_rfl hinv_le) hr
        _ ≤ (2 : ℝ≥0∞) ^ r * (Metric.infEDist ξ Q.support ^ r + 1 ^ r) :=
            add_rpow_le_two_rpow_mul hr
        _ = (2 : ℝ≥0∞) ^ r * (Metric.infEDist ξ Q.support ^ r + 1) := by
            rw [ENNReal.one_rpow]
    have hbound_fin :
        ∫⁻ ξ, (2 : ℝ≥0∞) ^ r * (Metric.infEDist ξ Q.support ^ r + 1) ∂P ≠ ⊤ := by
      have h_add_meas : Measurable fun ξ : X ↦ Metric.infEDist ξ Q.support ^ r + 1 :=
        hinf_meas.add measurable_const
      have h_eq : ∫⁻ ξ, (2 : ℝ≥0∞) ^ r * (Metric.infEDist ξ Q.support ^ r + 1) ∂P =
          (2 : ℝ≥0∞) ^ r * (∫⁻ ξ, Metric.infEDist ξ Q.support ^ r ∂P + 1) := by
        rw [lintegral_const_mul ((2 : ℝ≥0∞) ^ r) h_add_meas,
          lintegral_add_right (fun ξ ↦ Metric.infEDist ξ Q.support ^ r) measurable_const,
          lintegral_const, measure_univ, mul_one]
      rw [h_eq]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr (by simp))
        (ENNReal.add_ne_top.mpr ⟨htop, ENNReal.one_ne_top⟩)
    have hF_lim : ∀ᵐ ξ ∂P, Tendsto (fun n ↦ F n ξ) atTop
        (𝓝 (Metric.infEDist ξ Q.support ^ r)) := by
      refine ae_of_all P fun ξ ↦ ?_
      have harg_lim : Tendsto (fun n : ℕ ↦
          Metric.infEDist ξ Q.support + ENNReal.ofReal ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 (Metric.infEDist ξ Q.support)) := by
        have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa [Function.comp_def, one_div, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [add_zero] using tendsto_const_nhds.add h0
      rcases hr.eq_or_lt with rfl | hr_pos
      · simp [F]
      · exact (ENNReal.continuous_rpow_const.tendsto _).comp harg_lim
    have hlim_int : Tendsto (fun n ↦ ∫⁻ ξ, F n ξ ∂P) atTop
        (𝓝 (∫⁻ ξ, Metric.infEDist ξ Q.support ^ r ∂P)) :=
      tendsto_lintegral_of_dominated_convergence _ hF_meas hF_bound hbound_fin hF_lim
    refine ge_of_tendsto hlim_int (Eventually.of_forall fun n ↦ ?_)
    let π := TauCeti.graphPlan (T n) P
    have hπ_fst : π.fst = P := TauCeti.fst_graphPlan (hT_meas n).aemeasurable
    have hπ_supp : π.snd.support ⊆ Q.support := by
      rw [TauCeti.snd_graphPlan (hT_meas n).aemeasurable]
      refine Measure.support_subset_of_isClosed Measure.isClosed_support ?_
      rw [mem_ae_iff,
        Measure.map_apply (hT_meas n) Measure.isClosed_support.isOpen_compl.measurableSet]
      have hpre : T n ⁻¹' Q.supportᶜ = ∅ := by ext ξ; simp [hT_supp n ξ]
      rw [hpre, measure_empty]
    calc ⨅ (π : Measure (X × X)) (_ : π.fst = P) (_ : π.snd.support ⊆ Q.support),
            ∫⁻ z, edist z.1 z.2 ^ r ∂π
        ≤ ∫⁻ z, edist z.1 z.2 ^ r ∂π := iInf₂_le π hπ_fst |>.trans (iInf_le _ hπ_supp)
      _ = ∫⁻ ξ, edist ξ (T n ξ) ^ r ∂P :=
          TauCeti.lintegral_graphPlan (hT_meas n).aemeasurable
            (measurable_edist.pow_const r).aemeasurable
      _ ≤ ∫⁻ ξ, F n ξ ∂P := lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow (hT_dist n ξ) hr
  · refine le_iInf₂ fun π hπ_fst ↦ le_iInf fun hπ_supp ↦ ?_
    have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ_fst, measure_univ]⟩
    have h_ae : ∀ᵐ z : X × X ∂π, Metric.infEDist z.1 Q.support ^ r ≤ edist z.1 z.2 ^ r := by
      have hnull : π (Prod.snd ⁻¹' Q.supportᶜ) = 0 := by
        rw [← Measure.snd_apply Measure.isClosed_support.isOpen_compl.measurableSet]
        have h2 : π.snd Q.supportᶜ ≤ π.snd π.snd.supportᶜ :=
          measure_mono (Set.compl_subset_compl.mpr hπ_supp)
        exact nonpos_iff_eq_zero.mp (h2.trans_eq Measure.measure_compl_support)
      have hae_mem : ∀ᵐ z : X × X ∂π, z.2 ∈ Q.support := by rw [ae_iff]; exact hnull
      filter_upwards [hae_mem] with z hz
      exact ENNReal.rpow_le_rpow (Metric.infEDist_le_edist_of_mem hz) hr
    have hmap : ∫⁻ ξ, Metric.infEDist ξ Q.support ^ r ∂P =
        ∫⁻ z, Metric.infEDist z.1 Q.support ^ r ∂π := by
      rw [← hπ_fst, Measure.fst, lintegral_map hinf_meas measurable_fst]
    rw [hmap]
    exact lintegral_mono_ae h_ae

end UnregularizedSupportLimit

end Papers.arxiv_2309_04428
