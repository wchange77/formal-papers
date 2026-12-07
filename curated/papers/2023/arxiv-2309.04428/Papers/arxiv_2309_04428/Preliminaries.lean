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

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Preliminaries: Divergences, Smooth Minimum, and Softmin

This module formalizes Section 2 of *Soft Quantization using Entropic Regularization*
(`arXiv:2309.04428v1`). It covers:

1. **Wasserstein distance and Kullback–Leibler divergence (§2.1)**: absolute continuity and
   support inclusion (`Q.support ⊆ P.support`) under finite `InformationTheory.klDiv`, inheritance
   of atomlessness (`NullSingletonClass`) and finite-support containment, the probability-measure
   closed-set intersection formula for `Measure.support`, and the bridge from
   `TauCeti.wassersteinEDist` to the primal infimum over `TauCeti.IsCoupling`.
2. **Smooth minimum and conditional smooth minimum (§2.2)**: `essInfEReal` (avoiding real `sSup ∅`
   defaults), `smoothMin` in `EReal`, `smoothMinReal` in `ℝ` (identified with
   `MeasureTheory.helmholtzFreeEnergy` and `-ProbabilityTheory.entropicRisk`), and the conditional
   smooth minima `condSmoothMin` and `condSmoothMinVar`.
3. **Bounds, zero-temperature limit, and structural laws**: the mean upper bound via Jensen's
   inequality, the `essInfEReal` lower bound, the `λ → 0⁺` limit via Chernoff/Markov bounds
   (covering both finite and `-∞` essential infima), translation equivariance, positive
   homogeneity, and the conditional nesting property.
4. **Softmin (Gibbs) density and directional derivatives**: `softminDensity`, its identification
   with `Measure.tilted` and `MeasureTheory.gibbsMeasure`, and directional derivatives of
   `smoothMinReal` with respect to the base measure (`HasDerivWithinAt` on `[0, ∞)`) and with
   respect to the random variable (`HasDerivAt` under dominated exponential bounds).

## Main declarations

* `Papers.arxiv_2309_04428.klDiv_absolutelyContinuous`,
  `Papers.arxiv_2309_04428.support_subset_of_klDiv_ne_top`,
  `Papers.arxiv_2309_04428.support_eq_sInter_prob`,
  `Papers.arxiv_2309_04428.noAtoms_of_klDiv_ne_top`,
  `Papers.arxiv_2309_04428.compl_finset_eq_zero_of_klDiv_ne_top`,
  `Papers.arxiv_2309_04428.support_subset_finset_of_klDiv_ne_top`,
  `Papers.arxiv_2309_04428.wassersteinEDist_rpow_eq_iInf_isCoupling`,
  `Papers.arxiv_2309_04428.wassersteinEDist_rpow_eq_iInf_isCoupling_dist`.
* `Papers.arxiv_2309_04428.essInfEReal`, `Papers.arxiv_2309_04428.smoothMin`,
  `Papers.arxiv_2309_04428.smoothMinReal`,
  `Papers.arxiv_2309_04428.condSmoothMin`, `Papers.arxiv_2309_04428.condSmoothMinVar`.
* `Papers.arxiv_2309_04428.smoothMinReal_le_integral`,
  `Papers.arxiv_2309_04428.smoothMin_le_integral`,
  `Papers.arxiv_2309_04428.essInfEReal_le_smoothMin`,
  `Papers.arxiv_2309_04428.tendsto_smoothMin_nhdsGT_zero`,
  `Papers.arxiv_2309_04428.tendsto_smoothMinReal_nhdsGT_zero`.
* `Papers.arxiv_2309_04428.smoothMinReal_add_const`,
  `Papers.arxiv_2309_04428.smoothMin_add_const`,
  `Papers.arxiv_2309_04428.smoothMinReal_smul`,
  `Papers.arxiv_2309_04428.smoothMin_smul`,
  `Papers.arxiv_2309_04428.smoothMinReal_condSmoothMin`,
  `Papers.arxiv_2309_04428.smoothMin_condSmoothMin`.
* `Papers.arxiv_2309_04428.softminDensity`,
  `Papers.arxiv_2309_04428.softminDensity_eq_exp_sub_smoothMinReal`,
  `Papers.arxiv_2309_04428.integral_softminDensity_eq_one`,
  `Papers.arxiv_2309_04428.tilted_eq_withDensity_softminDensity`,
  `Papers.arxiv_2309_04428.hasDerivWithinAt_smoothMinReal_measure`,
  `Papers.arxiv_2309_04428.hasDerivAt_smoothMinReal_rv`,
  `Papers.arxiv_2309_04428.hasDerivAt_smoothMinReal_rv_of_integrable_exp_pm`,
  `Papers.arxiv_2309_04428.hasDerivAt_smoothMinReal_rv_of_bounded`.

## Source correspondence

* Section 2.1 (Definitions 2.1 and 2.3, Eqs. (2.1)–(2.2)):
  `klDiv_absolutelyContinuous`, `support_subset_of_klDiv_ne_top`, `support_eq_sInter_prob`,
  `noAtoms_of_klDiv_ne_top`, `compl_finset_eq_zero_of_klDiv_ne_top`,
  `support_subset_finset_of_klDiv_ne_top`, `wassersteinEDist_rpow_eq_iInf_isCoupling`,
  `wassersteinEDist_rpow_eq_iInf_isCoupling_dist`.
* Section 2.2, Definition 2.4 (Eqs. (2.3)–(2.4)):
  `essInfEReal`, `smoothMin`, `smoothMinReal`, `condSmoothMin`, `condSmoothMinVar`,
  `smoothMinReal_eq_helmholtzFreeEnergy`, `smoothMinReal_eq_neg_entropicRisk`.
* Section 2.2, Lemma 2.5 (Eqs. (2.5)–(2.7)):
  `smoothMinReal_le_integral`, `smoothMin_le_integral`,
  `essInfEReal_sub_mul_log_le_smoothMin`, `essInfEReal_le_smoothMin`, `essInf_le_smoothMinReal`,
  `tendsto_smoothMin_nhdsGT_zero`, `tendsto_smoothMinReal_nhdsGT_zero`.
* Section 2.2, Remark 2.6 (Nesting property):
  `smoothMinReal_add_const`, `smoothMin_add_const`, `smoothMinReal_smul`, `smoothMin_smul`,
  `smoothMinReal_condSmoothMin`, `smoothMin_condSmoothMin`.
* Section 2.3 (Definition 2.7, Eqs. (2.8)–(2.9)):
  `softminDensity`, `softminDensity_eq_exp_sub_smoothMinReal`, `integral_softminDensity_eq_one`,
  `tilted_eq_withDensity_softminDensity`, `gibbsMeasure_eq_withDensity_softminDensity`,
  `hasDerivWithinAt_smoothMinReal_measure`, `hasDerivAt_smoothMinReal_rv`,
  `hasDerivAt_smoothMinReal_rv_of_integrable_exp_pm`,
  `hasDerivAt_smoothMinReal_rv_of_bounded`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_04428

section DistancesAndDivergences

/-- Finiteness of `InformationTheory.klDiv Q P` implies `Q ≪ P`. -/
theorem klDiv_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {Q P : Measure X} (h : InformationTheory.klDiv Q P ≠ ⊤) : Q ≪ P :=
  (InformationTheory.klDiv_ne_top_iff.mp h).1

/-- If `InformationTheory.klDiv Q P` is finite, then `Q.support ⊆ P.support`. -/
theorem support_subset_of_klDiv_ne_top {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {Q P : Measure X} (h : InformationTheory.klDiv Q P ≠ ⊤) : Q.support ⊆ P.support :=
  (klDiv_absolutelyContinuous h).support_mono

/-- For a probability measure `P`, `P.support` equals the intersection of all closed sets of
measure `1`. -/
theorem support_eq_sInter_prob {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] :
    P.support = ⋂₀ {A : Set X | IsClosed A ∧ P A = 1} := by
  rw [Measure.support_eq_sInter]
  congr 1
  ext A
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hA
  rw [measure_compl hA.measurableSet (measure_ne_top P A), measure_univ, tsub_eq_zero_iff_le]
  exact ⟨fun h ↦ le_antisymm (measure_mono (subset_univ A) |>.trans_eq measure_univ) h,
    fun h ↦ h.ge⟩

/-- If `InformationTheory.klDiv Q P` is finite and `P` has no atoms (`NullSingletonClass P`),
then `Q` also has no atoms. -/
theorem noAtoms_of_klDiv_ne_top {X : Type*} [MeasurableSpace X]
    {Q P : Measure X} (h : InformationTheory.klDiv Q P ≠ ⊤) (hP : NullSingletonClass P) :
    NullSingletonClass Q :=
  ⟨fun x ↦ (klDiv_absolutelyContinuous h) (hP.measure_singleton x)⟩

/-- If `InformationTheory.klDiv Q P` is finite and `P` is concentrated on a finite set `s`, then
the complement of `s` has zero `Q`-measure. -/
theorem compl_finset_eq_zero_of_klDiv_ne_top {X : Type*} [MeasurableSpace X]
    {Q P : Measure X} {s : Finset X} (h : InformationTheory.klDiv Q P ≠ ⊤)
    (hP : P (s : Set X)ᶜ = 0) : Q (s : Set X)ᶜ = 0 :=
  (klDiv_absolutelyContinuous h) hP

/-- On a `T1Space`, if `InformationTheory.klDiv Q P` is finite and `P` is concentrated on a
finite set `s`, then `Q.support ⊆ s`. -/
theorem support_subset_finset_of_klDiv_ne_top {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] {Q P : Measure X} {s : Finset X}
    (h : InformationTheory.klDiv Q P ≠ ⊤) (hP : P (s : Set X)ᶜ = 0) :
    Q.support ⊆ (s : Set X) :=
  Measure.support_subset_of_isClosed s.finite_toSet.isClosed
    (compl_finset_eq_zero_of_klDiv_ne_top h hP)

/-- Bridge connecting `TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q ^ r` (`1 ≤ r`) to the
Kantorovich infimum over couplings `TauCeti.IsCoupling π P Q` whenever `edist` is jointly
measurable on `X × X`. -/
theorem wassersteinEDist_rpow_eq_iInf_isCoupling_of_measurable {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {r : ℝ} (hr : 1 ≤ r) (P Q : Measure X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q ^ r =
      ⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π P Q), ∫⁻ z, edist z.1 z.2 ^ r ∂π := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hp : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
  conv_lhs => rhs; rw [← htoReal]
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost hd hp0 hp P Q, htoReal,
    TauCeti.transportCost_def]

/-- Bridge connecting `TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q ^ r` (`1 ≤ r`) to the
Kantorovich infimum over couplings `TauCeti.IsCoupling π P Q` on a second-countable metric
space with measurable open sets (such as any Polish space). -/
theorem wassersteinEDist_rpow_eq_iInf_isCoupling {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {r : ℝ} (hr : 1 ≤ r) (P Q : Measure X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q ^ r =
      ⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π P Q), ∫⁻ z, edist z.1 z.2 ^ r ∂π :=
  wassersteinEDist_rpow_eq_iInf_isCoupling_of_measurable measurable_edist hr P Q

/-- Real-distance form of `wassersteinEDist_rpow_eq_iInf_isCoupling` on a second-countable
metric space with measurable open sets. -/
theorem wassersteinEDist_rpow_eq_iInf_isCoupling_dist {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {r : ℝ} (hr : 1 ≤ r) (P Q : Measure X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r) P Q ^ r =
      ⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π P Q),
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ r) ∂π := by
  rw [wassersteinEDist_rpow_eq_iInf_isCoupling hr P Q]
  refine iInf_congr fun π ↦ iInf_congr fun _ ↦ lintegral_congr fun z ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (zero_le_one.trans hr)]

end DistancesAndDivergences

section SmoothMinDefinitions

/-- Extended-real essential infimum of a real-valued function `Y : X → ℝ` with respect to `Q`,
avoiding the real-valued `sSup ∅ = 0` convention when `Y` is not essentially bounded below or `Q`
is zero. -/
noncomputable def essInfEReal {X : Type*} [MeasurableSpace X]
    (Y : X → ℝ) (Q : Measure X) : EReal :=
  essInf (fun x ↦ (Y x : EReal)) Q

/-- Defining formula for `essInfEReal`. -/
theorem essInfEReal_def {X : Type*} [MeasurableSpace X] (Y : X → ℝ) (Q : Measure X) :
    essInfEReal Y Q = essInf (fun x ↦ (Y x : EReal)) Q := rfl

/-- For the zero measure, `essInfEReal` takes the value `⊤`. -/
@[simp, grind =]
theorem essInfEReal_zero {X : Type*} [MeasurableSpace X] (Y : X → ℝ) :
    essInfEReal Y (0 : Measure X) = ⊤ :=
  essInf_measure_zero

/-- For a nonzero measure, `essInfEReal` of a constant `c` equals `(c : EReal)`. -/
@[simp]
theorem essInfEReal_const {X : Type*} [MeasurableSpace X] (Q : Measure X) [NeZero Q] (c : ℝ) :
    essInfEReal (fun _ ↦ c) Q = (c : EReal) :=
  essInf_const' (c : EReal)

/-- `essInfEReal` depends on `Y` only up to `Q`-almost-everywhere equality. -/
theorem essInfEReal_congr_ae {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {Y₁ Y₂ : X → ℝ} (h : Y₁ =ᵐ[Q] Y₂) : essInfEReal Y₁ Q = essInfEReal Y₂ Q :=
  essInf_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- `essInfEReal Y Q` bounds `(Y x : EReal)` from below `Q`-almost everywhere. -/
theorem ae_essInfEReal_le {X : Type*} [MeasurableSpace X] (Y : X → ℝ) (Q : Measure X) :
    ∀ᵐ x ∂Q, essInfEReal Y Q ≤ (Y x : EReal) :=
  ae_essInf_le

/-- Any `EReal` lower bound holding `Q`-almost everywhere bounds `essInfEReal Y Q` from below. -/
theorem le_essInfEReal_of_ae_le {X : Type*} [MeasurableSpace X] {Y : X → ℝ} {Q : Measure X}
    {c : EReal} (h : ∀ᵐ x ∂Q, c ≤ (Y x : EReal)) : c ≤ essInfEReal Y Q :=
  le_essInf_of_ae_le c h

/-- Against a nonzero measure, `essInfEReal Y Q` is never `⊤`. -/
theorem essInfEReal_ne_top {X : Type*} [MeasurableSpace X] (Y : X → ℝ)
    (Q : Measure X) [NeZero Q] : essInfEReal Y Q ≠ ⊤ := by
  have hmono : Monotone (fun n : ℕ ↦ {x : X | Y x < (n : ℝ)}) := by
    intro m n hmn x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact lt_of_lt_of_le hx (Nat.cast_le.mpr hmn)
  have huniv : (⋃ n : ℕ, {x : X | Y x < (n : ℝ)}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_gt (Y x)
  have hlim := tendsto_measure_iUnion_atTop (μ := Q) hmono
  rw [huniv] at hlim
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < Q {x : X | Y x < (n : ℝ)} := by
    by_contra! hzero
    have hlim' : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 (Q Set.univ)) :=
      hlim.congr fun n ↦ nonpos_iff_eq_zero.mp (hzero n)
    exact NeZero.ne Q (Measure.measure_univ_eq_zero.mp
      (tendsto_nhds_unique hlim' tendsto_const_nhds))
  intro htop
  have hlt : ((n : ℝ) : EReal) < essInfEReal Y Q := htop ▸ EReal.coe_lt_top (n : ℝ)
  have hae : ∀ᵐ x ∂Q, ((n : ℝ) : EReal) < (Y x : EReal) := ae_lt_of_lt_essInf hlt
  have hle : Q {x : X | Y x < (n : ℝ)} = 0 :=
    measure_mono_null (fun x (hx : Y x < (n : ℝ)) ↦ not_lt_of_gt (EReal.coe_lt_coe_iff.mpr hx)) hae
  exact hn.ne' hle

/-- Translation equivariance of `essInfEReal`. -/
theorem essInfEReal_add_const {X : Type*} [MeasurableSpace X]
    (Y : X → ℝ) (Q : Measure X) (c : ℝ) :
    essInfEReal (fun x ↦ Y x + c) Q = essInfEReal Y Q + (c : EReal) := by
  refine le_antisymm ?_ ?_
  · have hle : ∀ᵐ x ∂Q, essInfEReal (fun x ↦ Y x + c) Q + ((-c : ℝ) : EReal) ≤ (Y x : EReal) := by
      filter_upwards [ae_essInfEReal_le (fun x ↦ Y x + c) Q] with x hx
      have h1 : essInfEReal (fun x ↦ Y x + c) Q + ((-c : ℝ) : EReal) ≤
          ((Y x + c : ℝ) : EReal) + ((-c : ℝ) : EReal) := add_le_add hx le_rfl
      simpa only [← EReal.coe_add, add_neg_cancel_right] using h1
    have h2 : essInfEReal (fun x ↦ Y x + c) Q + ((-c : ℝ) : EReal) + (c : EReal) ≤
        essInfEReal Y Q + (c : EReal) := add_le_add (le_essInfEReal_of_ae_le hle) le_rfl
    rwa [add_assoc (essInfEReal _ _), ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
      at h2
  · refine le_essInfEReal_of_ae_le ?_
    filter_upwards [ae_essInfEReal_le Y Q] with x hx
    simpa only [EReal.coe_add] using add_le_add hx (le_refl (c : EReal))

private lemma ereal_coe_mul_le_mul {γ : ℝ} (hγ : 0 < γ) {a b : EReal} (h : a ≤ b) :
    (γ : EReal) * a ≤ (γ : EReal) * b := by
  cases a with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hγ]
    exact bot_le
  | top =>
    cases b with
    | bot => exact absurd h (not_le_of_gt bot_lt_top)
    | coe r => exact absurd h (not_le_of_gt (EReal.coe_lt_top r))
    | top => exact le_rfl
  | coe r =>
    cases b with
    | bot => exact absurd h (not_le_of_gt (EReal.bot_lt_coe r))
    | top =>
      rw [EReal.coe_mul_top_of_pos hγ]
      exact le_top
    | coe s =>
      simp only [← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp h) hγ.le

private lemma ereal_coe_mul_assoc_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : EReal) :
    (a : EReal) * ((b : EReal) * x) = ((a * b : ℝ) : EReal) * x := by
  induction x with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hb, EReal.coe_mul_bot_of_pos ha,
      EReal.coe_mul_bot_of_pos (mul_pos ha hb)]
  | top =>
    rw [EReal.coe_mul_top_of_pos hb, EReal.coe_mul_top_of_pos ha,
      EReal.coe_mul_top_of_pos (mul_pos ha hb)]
  | coe r =>
    simp only [← EReal.coe_mul, mul_assoc]

/-- Positive homogeneity of `essInfEReal`. -/
theorem essInfEReal_const_mul {X : Type*} [MeasurableSpace X]
    {γ : ℝ} (hγ : 0 < γ) (Y : X → ℝ) (Q : Measure X) :
    essInfEReal (fun x ↦ γ * Y x) Q = (γ : EReal) * essInfEReal Y Q := by
  refine le_antisymm ?_ ?_
  · have hle : ∀ᵐ x ∂Q,
        ((γ⁻¹ : ℝ) : EReal) * essInfEReal (fun x ↦ γ * Y x) Q ≤ (Y x : EReal) := by
      filter_upwards [ae_essInfEReal_le (fun x ↦ γ * Y x) Q] with x hx
      have h1 := ereal_coe_mul_le_mul (inv_pos.mpr hγ) hx
      rw [← EReal.coe_mul, inv_mul_cancel_left₀ hγ.ne'] at h1
      exact h1
    have h2 := ereal_coe_mul_le_mul hγ (le_essInfEReal_of_ae_le hle)
    rwa [ereal_coe_mul_assoc_pos hγ (inv_pos.mpr hγ), mul_inv_cancel₀ hγ.ne', EReal.coe_one,
      one_mul] at h2
  · refine le_essInfEReal_of_ae_le ?_
    filter_upwards [ae_essInfEReal_le Y Q] with x hx
    simpa only [EReal.coe_mul] using ereal_coe_mul_le_mul hγ hx

/-- When `Q ≠ 0` and `Y` is essentially bounded below, `essInfEReal Y Q` coincides with the
coercion of the real essential infimum `essInf Y Q`. -/
theorem essInfEReal_eq_coe_essInf {X : Type*} [MeasurableSpace X] (Y : X → ℝ) (Q : Measure X)
    [NeZero Q] (hc : ∃ c : ℝ, (fun _ ↦ c) ≤ᵐ[Q] Y) :
    essInfEReal Y Q = ((essInf Y Q : ℝ) : EReal) := by
  obtain ⟨c, hc⟩ := hc
  have hc_le : (c : EReal) ≤ essInfEReal Y Q :=
    le_essInfEReal_of_ae_le (hc.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)
  have hne_bot : essInfEReal Y Q ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hc_le
  have hne_top : essInfEReal Y Q ≠ ⊤ := essInfEReal_ne_top Y Q
  set r : ℝ := (essInfEReal Y Q).toReal
  have hr : essInfEReal Y Q = (r : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  rw [hr]
  congr 1
  have hbdd : IsBoundedUnder (· ≥ ·) (ae Q) Y := ⟨c, hc⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) (ae Q) Y := by
    refine ⟨r, fun a ha ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have ha_le : (a : EReal) ≤ essInfEReal Y Q :=
      le_essInfEReal_of_ae_le (ha.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)
    rw [hr] at ha_le
    exact (EReal.coe_lt_coe_iff.mpr hlt).not_ge ha_le
  refine le_antisymm ?_ ?_
  · exact le_essInf_of_ae_le r ((ae_essInfEReal_le Y Q).mono fun x hx ↦
      EReal.coe_le_coe_iff.mp (hr ▸ hx))
  · exact EReal.coe_le_coe_iff.mp <| hr ▸ le_essInfEReal_of_ae_le
      ((ae_essInf_le (f := Y) (μ := Q)).mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)

/-- The **smooth minimum** of `Y : X → ℝ` with regularization parameter `lam` relative to measure
`Q`, valued in `EReal`: `essInfEReal Y Q` at `lam = 0`, `-lam * log (∫ exp (-Y / lam) ∂Q)` for
`lam > 0` when `Q ≠ 0` and `exp (-Y / lam)` is `Q`-integrable (`⊤` if `Q = 0`, `⊥` if not
integrable), and `⊥` for `lam < 0`. -/
noncomputable def smoothMin {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) : EReal :=
  by classical exact
    if lam = 0 then essInfEReal Y Q
    else if 0 < lam then
      if Q = 0 then ⊤
      else if Integrable (fun x ↦ Real.exp (-Y x / lam)) Q then
        ((-lam * Real.log (∫ x, Real.exp (-Y x / lam) ∂Q) : ℝ) : EReal)
      else ⊥
    else ⊥

/-- Real-valued **smooth minimum** `-lam * Real.log (∫ x, Real.exp (-Y x / lam) ∂Q)` used when
`0 < lam`, `Q ≠ 0`, and `x ↦ Real.exp (-Y x / lam)` is `Q`-integrable. -/
noncomputable def smoothMinReal {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) : ℝ :=
  -lam * Real.log (∫ x, Real.exp (-Y x / lam) ∂Q)

/-- Defining formula for `smoothMin`. -/
theorem smoothMin_def {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) :
    smoothMin Q lam Y =
      by classical exact
        if lam = 0 then essInfEReal Y Q
        else if 0 < lam then
          if Q = 0 then ⊤
          else if Integrable (fun x ↦ Real.exp (-Y x / lam)) Q then
            ((-lam * Real.log (∫ x, Real.exp (-Y x / lam) ∂Q) : ℝ) : EReal)
          else ⊥
        else ⊥ := rfl

/-- Defining formula for `smoothMinReal`. -/
theorem smoothMinReal_def {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) :
    smoothMinReal Q lam Y = -lam * Real.log (∫ x, Real.exp (-Y x / lam) ∂Q) := rfl

/-- At `lam = 0`, `smoothMin` reduces to `essInfEReal`. -/
@[simp, grind =]
theorem smoothMin_zero {X : Type*} [MeasurableSpace X] (Q : Measure X) (Y : X → ℝ) :
    smoothMin Q 0 Y = essInfEReal Y Q := by
  simp [smoothMin_def]

/-- For negative regularization parameters, `smoothMin` takes the value `⊥`. -/
theorem smoothMin_of_neg {X : Type*} [MeasurableSpace X] (Q : Measure X) {lam : ℝ}
    (hlam : lam < 0) (Y : X → ℝ) : smoothMin Q lam Y = ⊥ := by
  rw [smoothMin_def, ite_eq_right hlam.ne, ite_eq_right hlam.not_gt]

/-- Against the zero measure, `smoothMin` equals `⊤` for `0 < lam`. -/
@[simp, grind =]
theorem smoothMin_zero_measure {X : Type*} [MeasurableSpace X] {lam : ℝ}
    (hlam : 0 < lam) (Y : X → ℝ) : smoothMin (0 : Measure X) lam Y = ⊤ := by
  rw [smoothMin_def, ite_eq_right hlam.ne', ite_eq_left hlam, ite_eq_left rfl]

/-- For `Q ≠ 0`, `0 < lam`, and integrable `x ↦ Real.exp (-Y x / lam)`, `smoothMin` equals the
coercion of `-lam * Real.log (∫ x, Real.exp (-Y x / lam) ∂Q)`. -/
theorem smoothMin_of_pos_of_integrable {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [NeZero Q] {lam : ℝ} (hlam : 0 < lam) {Y : X → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q) :
    smoothMin Q lam Y = ((-lam * Real.log (∫ x, Real.exp (-Y x / lam) ∂Q) : ℝ) : EReal) := by
  classical
  rw [smoothMin_def, ite_eq_right hlam.ne', ite_eq_left hlam, ite_eq_right (NeZero.ne Q),
    ite_eq_left hInt]

/-- For `Q ≠ 0`, `0 < lam`, and integrable `x ↦ Real.exp (-Y x / lam)`, `smoothMin` equals the
coercion of `smoothMinReal`. -/
theorem smoothMin_eq_coe_smoothMinReal {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [NeZero Q] {lam : ℝ} (hlam : 0 < lam) {Y : X → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q) :
    smoothMin Q lam Y = (smoothMinReal Q lam Y : EReal) :=
  smoothMin_of_pos_of_integrable Q hlam hInt

/-- For `Q ≠ 0` and `0 < lam`, if `x ↦ Real.exp (-Y x / lam)` is not `Q`-integrable, then
`smoothMin` equals `⊥`. -/
theorem smoothMin_of_not_integrable {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [NeZero Q] {lam : ℝ} (hlam : 0 < lam) {Y : X → ℝ}
    (hInt : ¬ Integrable (fun x ↦ Real.exp (-Y x / lam)) Q) :
    smoothMin Q lam Y = ⊥ := by
  classical
  rw [smoothMin_def, ite_eq_right hlam.ne', ite_eq_left hlam, ite_eq_right (NeZero.ne Q),
    ite_eq_right hInt]

/-- `smoothMinReal` depends on `Y` only up to `Q`-almost-everywhere equality. -/
theorem smoothMinReal_congr_ae {X : Type*} [MeasurableSpace X] {Q : Measure X} {lam : ℝ}
    {Y₁ Y₂ : X → ℝ} (h : Y₁ =ᵐ[Q] Y₂) : smoothMinReal Q lam Y₁ = smoothMinReal Q lam Y₂ := by
  simp only [smoothMinReal_def]
  congr 2
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- `smoothMin` depends on `Y` only up to `Q`-almost-everywhere equality. -/
theorem smoothMin_congr_ae {X : Type*} [MeasurableSpace X] {Q : Measure X} {lam : ℝ}
    {Y₁ Y₂ : X → ℝ} (h : Y₁ =ᵐ[Q] Y₂) : smoothMin Q lam Y₁ = smoothMin Q lam Y₂ := by
  by_cases h0 : lam = 0
  · subst h0; simp [essInfEReal_congr_ae h]
  by_cases hpos : 0 < lam
  · by_cases hQ : Q = 0
    · subst hQ; simp [hpos]
    · have : NeZero Q := ⟨hQ⟩
      have hae : (fun x ↦ Real.exp (-Y₁ x / lam)) =ᵐ[Q] fun x ↦ Real.exp (-Y₂ x / lam) :=
        h.mono fun _ hx ↦ by dsimp only; rw [hx]
      by_cases hInt₁ : Integrable (fun x ↦ Real.exp (-Y₁ x / lam)) Q
      · have hInt₂ : Integrable (fun x ↦ Real.exp (-Y₂ x / lam)) Q :=
          (integrable_congr hae).mp hInt₁
        rw [smoothMin_eq_coe_smoothMinReal Q hpos hInt₁,
          smoothMin_eq_coe_smoothMinReal Q hpos hInt₂, smoothMinReal_congr_ae h]
      · have hInt₂ : ¬ Integrable (fun x ↦ Real.exp (-Y₂ x / lam)) Q :=
          fun h2 ↦ hInt₁ ((integrable_congr hae).mpr h2)
        rw [smoothMin_of_not_integrable Q hpos hInt₁, smoothMin_of_not_integrable Q hpos hInt₂]
  · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
    rw [smoothMin_of_neg Q hneg, smoothMin_of_neg Q hneg]

/-- `smoothMinReal Q lam Y` coincides with `MeasureTheory.helmholtzFreeEnergy Q lam⁻¹ Y`. -/
theorem smoothMinReal_eq_helmholtzFreeEnergy {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) :
    smoothMinReal Q lam Y = MeasureTheory.helmholtzFreeEnergy Q lam⁻¹ Y := by
  rw [smoothMinReal_def, MeasureTheory.helmholtzFreeEnergy_def, MeasureTheory.logPartition_def,
    MeasureTheory.gibbsPartition_def]
  have hint : (∫ x, Real.exp (-Y x / lam) ∂Q) = ∫ x, Real.exp (-(lam⁻¹ * Y x)) ∂Q :=
    integral_congr_ae (.of_forall fun x ↦ congrArg Real.exp (by simp only [div_eq_mul_inv]; ring))
  rw [hint, div_inv_eq_mul]
  ring

/-- `smoothMinReal Q lam Y` equals the negated entropic risk
`-ProbabilityTheory.entropicRisk Q lam⁻¹ (-Y)`. -/
theorem smoothMinReal_eq_neg_entropicRisk {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) :
    smoothMinReal Q lam Y = -ProbabilityTheory.entropicRisk Q lam⁻¹ (-Y) := by
  rw [smoothMinReal_def, ProbabilityTheory.entropicRisk_apply, inv_inv]
  have hint : (∫ x, Real.exp (-Y x / lam) ∂Q) = ∫ x, Real.exp (lam⁻¹ * (-Y) x) ∂Q :=
    integral_congr_ae (.of_forall fun x ↦
      congrArg Real.exp (by simp only [Pi.neg_apply, div_eq_mul_inv]; ring))
  rw [hint, neg_mul]

/-- The **conditional smooth minimum** with respect to a sub-`σ`-algebra `m₀` and constant
parameter `lam`. -/
noncomputable def condSmoothMin {X : Type*} {m : MeasurableSpace X}
    (Q : @Measure X m) (lam : ℝ) (m₀ : MeasurableSpace X) (Y : X → ℝ) (x : X) : ℝ :=
  -lam * Real.log (Q[fun y ↦ Real.exp (-Y y / lam) | m₀] x)

/-- Defining formula for `condSmoothMin`. -/
theorem condSmoothMin_def {X : Type*} {m : MeasurableSpace X}
    (Q : @Measure X m) (lam : ℝ) (m₀ : MeasurableSpace X) (Y : X → ℝ) (x : X) :
    condSmoothMin Q lam m₀ Y x = -lam * Real.log (Q[fun y ↦ Real.exp (-Y y / lam) | m₀] x) :=
  rfl

/-- `condSmoothMin Q lam m₀ Y` is strongly `m₀`-measurable. -/
theorem condSmoothMin_stronglyMeasurable {X : Type*} {m : MeasurableSpace X}
    (Q : @Measure X m) (lam : ℝ) (m₀ : MeasurableSpace X) (Y : X → ℝ) :
    StronglyMeasurable[m₀] (condSmoothMin Q lam m₀ Y) := by
  have h1 : @Measurable X ℝ m₀ _
      (fun x ↦ Real.log (Q[fun y ↦ Real.exp (-Y y / lam) | m₀] x)) :=
    Real.measurable_log.comp (stronglyMeasurable_condExp (m := m₀)).measurable
  exact h1.stronglyMeasurable.const_mul (-lam)

/-- `condSmoothMin` depends on `Y` only up to `Q`-almost-everywhere equality. -/
theorem condSmoothMin_congr_ae {X : Type*} {m : MeasurableSpace X}
    {Q : @Measure X m} {lam : ℝ} {m₀ : MeasurableSpace X} {Y₁ Y₂ : X → ℝ} (h : Y₁ =ᵐ[Q] Y₂) :
    condSmoothMin Q lam m₀ Y₁ =ᵐ[Q] condSmoothMin Q lam m₀ Y₂ := by
  have hc : Q[fun y ↦ Real.exp (-Y₁ y / lam) | m₀] =ᵐ[Q]
      Q[fun y ↦ Real.exp (-Y₂ y / lam) | m₀] :=
    condExp_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])
  filter_upwards [hc] with x hx
  simp only [condSmoothMin_def, hx]

/-- The **conditional smooth minimum** with respect to a sub-`σ`-algebra `m₀` and an
`m₀`-measurable parameter function `lam : X → ℝ`. -/
noncomputable def condSmoothMinVar {X : Type*} {m : MeasurableSpace X}
    (Q : @Measure X m) (lam : X → ℝ) (m₀ : MeasurableSpace X) (Y : X → ℝ) (x : X) : ℝ :=
  -lam x * Real.log (Q[fun y ↦ Real.exp (-Y y / lam y) | m₀] x)

/-- Defining formula for `condSmoothMinVar`. -/
theorem condSmoothMinVar_def {X : Type*} {m : MeasurableSpace X}
    (Q : @Measure X m) (lam : X → ℝ) (m₀ : MeasurableSpace X) (Y : X → ℝ) (x : X) :
    condSmoothMinVar Q lam m₀ Y x =
      -lam x * Real.log (Q[fun y ↦ Real.exp (-Y y / lam y) | m₀] x) :=
  rfl

/-- For a constant regularization parameter `lam₀`, `condSmoothMinVar` agrees with
`condSmoothMin`. -/
@[simp]
theorem condSmoothMinVar_const {X : Type*} {m : MeasurableSpace X}
    (Q : @Measure X m) (lam₀ : ℝ) (m₀ : MeasurableSpace X) (Y : X → ℝ) :
    condSmoothMinVar Q (fun _ ↦ lam₀) m₀ Y = condSmoothMin Q lam₀ m₀ Y :=
  rfl

/-- If `lam` is strongly `m₀`-measurable, then `condSmoothMinVar Q lam m₀ Y` is strongly
`m₀`-measurable. -/
theorem condSmoothMinVar_stronglyMeasurable {X : Type*} {m : MeasurableSpace X}
    (Q : @Measure X m) {lam : X → ℝ} {m₀ : MeasurableSpace X}
    (hlam : StronglyMeasurable[m₀] lam) (Y : X → ℝ) :
    StronglyMeasurable[m₀] (condSmoothMinVar Q lam m₀ Y) := by
  have h1 : @Measurable X ℝ m₀ _
      (fun x ↦ Real.log (Q[fun y ↦ Real.exp (-Y y / lam y) | m₀] x)) :=
    Real.measurable_log.comp (stronglyMeasurable_condExp (m := m₀)).measurable
  exact hlam.neg.mul h1.stronglyMeasurable

end SmoothMinDefinitions

section SmoothMinLemmaAndProperties

/-- **Jensen upper bound for `smoothMinReal`**: for a probability measure `Q`, `0 < lam`, and
integrable `Y` and `exp (-Y / lam)`, `smoothMinReal Q lam Y ≤ ∫ x, Y x ∂Q`. -/
theorem smoothMinReal_le_integral {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) {Y : X → ℝ}
    (hY : Integrable Y Q) (hExp : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q) :
    smoothMinReal Q lam Y ≤ ∫ x, Y x ∂Q := by
  have hInt : Integrable (fun x ↦ -Y x / lam) Q := hY.neg.div_const lam
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hInt hExp
  have hlog : ∫ x, -Y x / lam ∂Q ≤ Real.log (∫ x, Real.exp (-Y x / lam) ∂Q) := by
    calc ∫ x, -Y x / lam ∂Q
        = Real.log (Real.exp (∫ x, -Y x / lam ∂Q)) := (Real.log_exp _).symm
      _ ≤ Real.log (∫ x, Real.exp (-Y x / lam) ∂Q) := Real.log_le_log (Real.exp_pos _) hjensen
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hlam.le)
  rw [integral_div, integral_neg] at hmul
  have hcancel : -lam * (-(∫ x, Y x ∂Q) / lam) = ∫ x, Y x ∂Q := by
    field_simp [hlam.ne']
  rw [hcancel] at hmul
  exact hmul

/-- **Jensen upper bound for `smoothMin`**: for a probability measure `Q`, `0 < lam`, and
integrable `Y`, `smoothMin Q lam Y ≤ ((∫ x, Y x ∂Q : ℝ) : EReal)`. -/
theorem smoothMin_le_integral {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) {Y : X → ℝ}
    (hY : Integrable Y Q) :
    smoothMin Q lam Y ≤ ((∫ x, Y x ∂Q : ℝ) : EReal) := by
  by_cases hExp : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q
  · rw [smoothMin_eq_coe_smoothMinReal Q hlam hExp]
    exact EReal.coe_le_coe_iff.mpr (smoothMinReal_le_integral Q hlam hY hExp)
  · rw [smoothMin_of_not_integrable Q hlam hExp]
    exact bot_le

/-- Lower bound on `smoothMin` against an arbitrary nonzero finite measure `Q`, accounting for
the total-mass term `lam * Real.log (Q.real Set.univ)`. -/
theorem essInfEReal_sub_mul_log_le_smoothMin {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsFiniteMeasure Q] [NeZero Q] {lam : ℝ} (hlam : 0 < lam)
    {Y : X → ℝ} (hY : AEMeasurable Y Q) :
    essInfEReal Y Q - ((lam * Real.log (Q.real Set.univ) : ℝ) : EReal) ≤ smoothMin Q lam Y := by
  rcases eq_or_ne (essInfEReal Y Q) ⊥ with hbot | hne_bot
  · rw [hbot, EReal.bot_sub]
    exact bot_le
  have hne_top : essInfEReal Y Q ≠ ⊤ := essInfEReal_ne_top Y Q
  set m : ℝ := (essInfEReal Y Q).toReal
  have hm : essInfEReal Y Q = (m : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  have hae : ∀ᵐ x ∂Q, m ≤ Y x :=
    (ae_essInfEReal_le Y Q).mono fun _ hx ↦ EReal.coe_le_coe_iff.mp (hm ▸ hx)
  have hbound : ∀ᵐ x ∂Q, ‖Real.exp (-Y x / lam)‖ ≤ Real.exp (-m / lam) := by
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx) hlam.le)
  have hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q :=
    (integrable_const (Real.exp (-m / lam))).mono'
      (hY.neg.div_const lam).exp.aestronglyMeasurable hbound
  have hint_le : ∫ x, Real.exp (-Y x / lam) ∂Q ≤ Q.real Set.univ * Real.exp (-m / lam) := by
    have h1 := integral_mono_ae hInt (integrable_const (Real.exp (-m / lam)))
      (hae.mono fun _ hx ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx) hlam.le))
    simpa only [integral_const, smul_eq_mul] using h1
  have hQ_pos : 0 < Q.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne (Q Set.univ)) (measure_ne_top Q Set.univ)
  have hprod_pos : 0 < Q.real Set.univ * Real.exp (-m / lam) :=
    mul_pos hQ_pos (Real.exp_pos _)
  have hlog : Real.log (∫ x, Real.exp (-Y x / lam) ∂Q) ≤
      Real.log (Q.real Set.univ * Real.exp (-m / lam)) :=
    Real.log_le_log (integral_exp_pos hInt) hint_le
  rw [Real.log_mul hQ_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hlam.le)
  have hrhs : -lam * (Real.log (Q.real Set.univ) + -m / lam) =
      m - lam * Real.log (Q.real Set.univ) := by
    field_simp [hlam.ne']
    ring
  rw [hrhs] at hmul
  rw [hm, smoothMin_of_pos_of_integrable Q hlam hInt, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact hmul

/-- **Essential infimum lower bound**: for a probability measure `Q`, `0 ≤ lam`, and
`AEMeasurable Y Q`, `essInfEReal Y Q ≤ smoothMin Q lam Y`. -/
theorem essInfEReal_le_smoothMin {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 ≤ lam)
    {Y : X → ℝ} (hY : AEMeasurable Y Q) :
    essInfEReal Y Q ≤ smoothMin Q lam Y := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [smoothMin_zero]
  · have h := essInfEReal_sub_mul_log_le_smoothMin Q hpos hY
    simpa only [probReal_univ, Real.log_one, mul_zero, EReal.coe_zero, sub_zero] using h

/-- Real-valued **essential infimum lower bound** for a probability measure `Q` when `Y` is
essentially bounded below. -/
theorem essInf_le_smoothMinReal {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) {Y : X → ℝ}
    (hY : AEMeasurable Y Q) (hc : ∃ c : ℝ, (fun _ ↦ c) ≤ᵐ[Q] Y) :
    essInf Y Q ≤ smoothMinReal Q lam Y := by
  obtain ⟨c, hc⟩ := hc
  have h1 := essInfEReal_le_smoothMin Q hlam.le hY
  have hae_ess : essInfEReal Y Q = ((essInf Y Q : ℝ) : EReal) :=
    essInfEReal_eq_coe_essInf Y Q ⟨c, hc⟩
  have hae_bd : ∀ᵐ x ∂Q, ((essInf Y Q : ℝ) : EReal) ≤ (Y x : EReal) :=
    hae_ess ▸ ae_essInfEReal_le Y Q
  have hle : ∀ᵐ x ∂Q, ‖Real.exp (-Y x / lam)‖ ≤ Real.exp (-(essInf Y Q : ℝ) / lam) := by
    filter_upwards [hae_bd] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (EReal.coe_le_coe_iff.mp hx)) hlam.le)
  have hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q :=
    (integrable_const (Real.exp (-(essInf Y Q : ℝ) / lam))).mono'
      (hY.neg.div_const lam).exp.aestronglyMeasurable hle
  rw [hae_ess, smoothMin_eq_coe_smoothMinReal Q hlam hInt, EReal.coe_le_coe_iff] at h1
  exact h1

/-- Upper Chernoff/Markov bound for `smoothMin` from a threshold `a` strictly above
`essInfEReal Y Q`. -/
private lemma smoothMin_lt_of_essInfEReal_lt {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsFiniteMeasure Q] [NeZero Q] {Y : X → ℝ} (hY : AEMeasurable Y Q)
    {a b : ℝ} (ha : essInfEReal Y Q < (a : EReal)) (hab : a < b) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), smoothMin Q lam Y < (b : EReal) := by
  let Ym : X → ℝ := hY.mk Y
  have hYm_meas : Measurable Ym := hY.measurable_mk
  have hY_eq : Y =ᵐ[Q] Ym := hY.ae_eq_mk
  have ha' : essInfEReal Ym Q < (a : EReal) := essInfEReal_congr_ae hY_eq ▸ ha
  let S : Set X := {x : X | Ym x ≤ a}
  have hS_meas : MeasurableSet S := measurableSet_le hYm_meas measurable_const
  have hS_pos : 0 < Q S := by
    by_contra! hzero
    have h0 : Q S = 0 := nonpos_iff_eq_zero.mp hzero
    have hae : ∀ᵐ x ∂Q, (a : EReal) ≤ (Ym x : EReal) := by
      filter_upwards [compl_mem_ae_iff.mpr h0] with x hx
      exact EReal.coe_le_coe_iff.mpr (le_of_not_ge hx)
    exact ha'.not_ge (le_essInfEReal_of_ae_le hae)
  have hp_pos : 0 < Q.real S := ENNReal.toReal_pos hS_pos.ne' (measure_ne_top Q S)
  have htend : Tendsto (fun lam : ℝ ↦ a - lam * Real.log (Q.real S)) (𝓝[>] 0) (𝓝 a) := by
    have h0 : Tendsto (fun lam : ℝ ↦ lam * Real.log (Q.real S)) (𝓝[>] 0) (𝓝 0) := by
      have h0' := (by fun_prop : Continuous fun lam : ℝ ↦ lam * Real.log (Q.real S)).tendsto 0
      rw [zero_mul] at h0'
      exact h0'.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using! tendsto_const_nhds.sub h0
  have hevent : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      0 < lam ∧ a - lam * Real.log (Q.real S) < b :=
    (eventually_mem_nhdsWithin).and (htend.eventually (Iio_mem_nhds hab))
  filter_upwards [hevent] with lam ⟨hlam, hlt⟩
  rw [smoothMin_congr_ae hY_eq]
  by_cases hInt : Integrable (fun x ↦ Real.exp (-Ym x / lam)) Q
  · have h_chernoff : Q.real S * Real.exp (-a / lam) ≤ ∫ x, Real.exp (-Ym x / lam) ∂Q := by
      have hset : ∫ x in S, Real.exp (-a / lam) ∂Q ≤ ∫ x in S, Real.exp (-Ym x / lam) ∂Q := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top Q S))
          hInt.integrableOn hS_meas fun x hx ↦ ?_
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx) hlam.le)
      have hsub : ∫ x in S, Real.exp (-Ym x / lam) ∂Q ≤ ∫ x, Real.exp (-Ym x / lam) ∂Q :=
        setIntegral_le_integral hInt (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      have hconst : ∫ x in S, Real.exp (-a / lam) ∂Q = Q.real S * Real.exp (-a / lam) := by
        simp only [setIntegral_const, smul_eq_mul]
      exact hconst ▸ hset.trans hsub
    have hprod_pos : 0 < Q.real S * Real.exp (-a / lam) := mul_pos hp_pos (Real.exp_pos _)
    have hlog := Real.log_le_log hprod_pos h_chernoff
    rw [Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hlam.le)
    have hlhs : -lam * (Real.log (Q.real S) + -a / lam) = a - lam * Real.log (Q.real S) := by
      field_simp [hlam.ne']
      ring
    rw [hlhs] at hmul
    rw [smoothMin_of_pos_of_integrable Q hlam hInt]
    exact EReal.coe_lt_coe_iff.mpr (hmul.trans_lt hlt)
  · rw [smoothMin_of_not_integrable Q hlam hInt]
    exact EReal.bot_lt_coe b

/-- **Zero-temperature limit**: for any nonzero finite measure `Q` and `AEMeasurable Y Q`,
`smoothMin Q lam Y` converges in `EReal` to `essInfEReal Y Q` as `lam → 0⁺`. -/
theorem tendsto_smoothMin_nhdsGT_zero {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsFiniteMeasure Q] [NeZero Q] {Y : X → ℝ} (hY : AEMeasurable Y Q) :
    Tendsto (fun lam ↦ smoothMin Q lam Y) (𝓝[>] 0) (𝓝 (essInfEReal Y Q)) := by
  rcases eq_or_ne (essInfEReal Y Q) ⊥ with hbot | hne_bot
  · rw [hbot, EReal.tendsto_nhds_bot_iff_real]
    intro b
    exact smoothMin_lt_of_essInfEReal_lt Q hY (hbot ▸ EReal.bot_lt_coe (b - 1)) (sub_one_lt b)
  · have hne_top : essInfEReal Y Q ≠ ⊤ := essInfEReal_ne_top Y Q
    set m : ℝ := (essInfEReal Y Q).toReal
    have hm : essInfEReal Y Q = (m : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
    rw [hm]
    refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun b hb ↦ ?_⟩
    · cases c with
      | bot =>
        filter_upwards [eventually_mem_nhdsWithin] with lam (hlam : 0 < lam)
        have hlow := essInfEReal_sub_mul_log_le_smoothMin Q hlam hY
        rw [hm, ← EReal.coe_sub] at hlow
        exact (EReal.bot_lt_coe _).trans_le hlow
      | top => exact absurd hc not_top_lt
      | coe c₀ =>
        have hc₀ : c₀ < m := EReal.coe_lt_coe_iff.mp hc
        have htend : Tendsto (fun lam : ℝ ↦ m - lam * Real.log (Q.real Set.univ))
            (𝓝[>] 0) (𝓝 m) := by
          have h0 : Tendsto (fun lam : ℝ ↦ lam * Real.log (Q.real Set.univ)) (𝓝[>] 0) (𝓝 0) := by
            have h0' :=
              (by fun_prop : Continuous fun lam : ℝ ↦ lam * Real.log (Q.real Set.univ)).tendsto 0
            rw [zero_mul] at h0'
            exact h0'.mono_left nhdsWithin_le_nhds
          simpa only [sub_zero] using! tendsto_const_nhds.sub h0
        have hevent : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
            0 < lam ∧ c₀ < m - lam * Real.log (Q.real Set.univ) :=
          (eventually_mem_nhdsWithin).and (htend.eventually (Ioi_mem_nhds hc₀))
        filter_upwards [hevent] with lam ⟨hlam, hlt⟩
        have hlow := essInfEReal_sub_mul_log_le_smoothMin Q hlam hY
        rw [hm, ← EReal.coe_sub] at hlow
        exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le hlow
    · cases b with
      | bot => exact absurd hb not_lt_bot
      | top =>
        filter_upwards [eventually_mem_nhdsWithin] with lam (hlam : 0 < lam)
        by_cases hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q
        · rw [smoothMin_eq_coe_smoothMinReal Q hlam hInt]
          exact EReal.coe_lt_top _
        · rw [smoothMin_of_not_integrable Q hlam hInt]
          exact bot_lt_top
      | coe b₀ =>
        have hb₀ : m < b₀ := EReal.coe_lt_coe_iff.mp hb
        have hma : essInfEReal Y Q < (((m + b₀) / 2 : ℝ) : EReal) := by
          rw [hm, EReal.coe_lt_coe_iff]
          linarith
        have hab : (m + b₀) / 2 < b₀ := by linarith
        exact smoothMin_lt_of_essInfEReal_lt Q hY hma hab

/-- Real-valued **zero-temperature limit** when `Q` is a nonzero finite measure and `Y` is
`AEMeasurable` and essentially bounded below: `smoothMinReal Q lam Y → essInf Y Q` as
`lam → 0⁺`. -/
theorem tendsto_smoothMinReal_nhdsGT_zero {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsFiniteMeasure Q] [NeZero Q] {Y : X → ℝ} (hY : AEMeasurable Y Q)
    (hc : ∃ c : ℝ, (fun _ ↦ c) ≤ᵐ[Q] Y) :
    Tendsto (fun lam ↦ smoothMinReal Q lam Y) (𝓝[>] 0) (𝓝 (essInf Y Q)) := by
  obtain ⟨c, hc⟩ := hc
  have hlim := tendsto_smoothMin_nhdsGT_zero Q hY
  rw [essInfEReal_eq_coe_essInf Y Q ⟨c, hc⟩] at hlim
  have hcongr : (fun lam ↦ (smoothMinReal Q lam Y : EReal)) =ᶠ[𝓝[>] 0]
      (fun lam ↦ smoothMin Q lam Y) := by
    filter_upwards [eventually_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hbound : ∀ᵐ x ∂Q, ‖Real.exp (-Y x / lam)‖ ≤ Real.exp (-c / lam) := by
      filter_upwards [hc] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx) hlam.le)
    have hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q :=
      (integrable_const (Real.exp (-c / lam))).mono'
        (hY.neg.div_const lam).exp.aestronglyMeasurable hbound
    exact (smoothMin_eq_coe_smoothMinReal Q hlam hInt).symm
  exact EReal.tendsto_coe.mp (hlim.congr' hcongr.symm)

/-- Translation equivariance of `smoothMinReal`. -/
theorem smoothMinReal_add_const {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [NeZero Q] {lam : ℝ} (hlam : lam ≠ 0) {Y : X → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q) (c : ℝ) :
    smoothMinReal Q lam (fun x ↦ Y x + c) = smoothMinReal Q lam Y + c := by
  rw [smoothMinReal_eq_helmholtzFreeEnergy, smoothMinReal_eq_helmholtzFreeEnergy]
  have hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * Y x))) Q := by
    refine hInt.congr (.of_forall fun x ↦ congrArg Real.exp ?_)
    simp only [div_eq_mul_inv]
    ring
  exact MeasureTheory.helmholtzFreeEnergy_add_const (inv_ne_zero hlam) hZ c

/-- Translation equivariance of `smoothMin` (valid for all `Q`, `lam`, `Y`, and `c`). -/
theorem smoothMin_add_const {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) (c : ℝ) :
    smoothMin Q lam (fun x ↦ Y x + c) = smoothMin Q lam Y + (c : EReal) := by
  by_cases h0 : lam = 0
  · subst h0; simp [essInfEReal_add_const]
  by_cases hpos : 0 < lam
  · by_cases hQ : Q = 0
    · subst hQ; simp [hpos]
    · have : NeZero Q := ⟨hQ⟩
      have hfactor : (fun x ↦ Real.exp (-(Y x + c) / lam)) =
          fun x ↦ Real.exp (-c / lam) * Real.exp (-Y x / lam) := by
        ext x
        rw [← Real.exp_add]
        exact congrArg Real.exp (by simp only [div_eq_mul_inv]; ring)
      have hiff : Integrable (fun x ↦ Real.exp (-(Y x + c) / lam)) Q ↔
          Integrable (fun x ↦ Real.exp (-Y x / lam)) Q := by
        rw [hfactor]
        exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos _).ne') _
      by_cases hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q
      · rw [smoothMin_eq_coe_smoothMinReal Q hpos (hiff.mpr hInt),
          smoothMin_eq_coe_smoothMinReal Q hpos hInt, smoothMinReal_add_const Q h0 hInt c,
          EReal.coe_add]
      · rw [smoothMin_of_not_integrable Q hpos (mt hiff.mp hInt),
          smoothMin_of_not_integrable Q hpos hInt, EReal.bot_add ↑c]
  · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
    rw [smoothMin_of_neg Q hneg, smoothMin_of_neg Q hneg, EReal.bot_add ↑c]

/-- Positive homogeneity of `smoothMinReal` for nonzero scaling `γ`. -/
theorem smoothMinReal_smul {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (Y : X → ℝ) :
    smoothMinReal Q (γ * lam) (fun x ↦ γ * Y x) = γ * smoothMinReal Q lam Y := by
  simp only [smoothMinReal_def]
  have hint : (∫ x, Real.exp (-(γ * Y x) / (γ * lam)) ∂Q) =
      ∫ x, Real.exp (-Y x / lam) ∂Q :=
    integral_congr_ae (.of_forall fun x ↦ congrArg Real.exp (by field_simp [hγ]))
  rw [hint]
  ring

/-- Positive homogeneity of `smoothMin` for `0 < γ`. -/
theorem smoothMin_smul {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) (Y : X → ℝ) :
    smoothMin Q (γ * lam) (fun x ↦ γ * Y x) = (γ : EReal) * smoothMin Q lam Y := by
  by_cases h0 : lam = 0
  · subst h0
    simp only [mul_zero, smoothMin_zero]
    exact essInfEReal_const_mul hγ Y Q
  by_cases hpos : 0 < lam
  · have hpos' : 0 < γ * lam := mul_pos hγ hpos
    by_cases hQ : Q = 0
    · subst hQ
      rw [smoothMin_zero_measure hpos', smoothMin_zero_measure hpos,
        EReal.coe_mul_top_of_pos hγ]
    · have : NeZero Q := ⟨hQ⟩
      have heq : (fun x ↦ Real.exp (-(γ * Y x) / (γ * lam))) =
          fun x ↦ Real.exp (-Y x / lam) := by
        ext x
        exact congrArg Real.exp (by field_simp [hγ.ne'])
      by_cases hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q
      · have hInt' : Integrable (fun x ↦ Real.exp (-(γ * Y x) / (γ * lam))) Q := by
          rwa [heq]
        rw [smoothMin_eq_coe_smoothMinReal Q hpos' hInt',
          smoothMin_eq_coe_smoothMinReal Q hpos hInt, smoothMinReal_smul Q lam hγ.ne' Y,
          EReal.coe_mul]
      · have hInt' : ¬ Integrable (fun x ↦ Real.exp (-(γ * Y x) / (γ * lam))) Q := by
          rwa [heq]
        rw [smoothMin_of_not_integrable Q hpos' hInt', smoothMin_of_not_integrable Q hpos hInt,
          EReal.coe_mul_bot_of_pos hγ]
  · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
    have hneg' : γ * lam < 0 := mul_neg_of_pos_of_neg hγ hneg
    rw [smoothMin_of_neg Q hneg', smoothMin_of_neg Q hneg, EReal.coe_mul_bot_of_pos hγ]

/-- The conditional expectation of an integrable strictly positive function `Real.exp (-Y / lam)`
with respect to a sub-`σ`-algebra `m₀ ≤ m` is strictly positive `Q`-almost everywhere. -/
theorem ae_pos_condExp_exp {X : Type*} {m₀ m : MeasurableSpace X}
    {Q : @Measure X m} [IsFiniteMeasure Q] (hm : m₀ ≤ m) (lam : ℝ) {Y : X → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q) :
    ∀ᵐ x ∂Q, 0 < Q[fun y ↦ Real.exp (-Y y / lam) | m₀] x := by
  let f : X → ℝ := fun y ↦ Real.exp (-Y y / lam)
  let g : X → ℝ := Q[f | m₀]
  let s : Set X := {x : X | g x ≤ 0}
  have hs : MeasurableSet[m₀] s :=
    measurableSet_le (stronglyMeasurable_condExp (m := m₀)).measurable measurable_const
  have : IsFiniteMeasure (Q.trim hm) := isFiniteMeasure_trim hm
  have hint_eq : ∫ x in s, g x ∂Q = ∫ x in s, f x ∂Q := setIntegral_condExp hm hInt hs
  have hint_nonpos : ∫ x in s, g x ∂Q ≤ 0 :=
    setIntegral_nonpos (hm s hs) (fun _ hx ↦ hx)
  have hQ_zero : Q s = 0 := by
    by_contra hne
    have hpos_int : 0 < ∫ x in s, f x ∂Q := by
      have hsupp_eq : Function.support f = Set.univ :=
        Function.support_eq_iff.mpr ⟨fun x _ ↦ (Real.exp_pos _).ne',
          fun x hx ↦ absurd (Set.mem_univ x) hx⟩
      have hsupp : Q (Function.support f ∩ s) ≠ 0 := by
        simpa only [hsupp_eq, Set.univ_inter] using hne
      exact (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt.integrableOn).mpr
        (pos_iff_ne_zero.mpr hsupp)
    linarith
  filter_upwards [compl_mem_ae_iff.mpr hQ_zero] with x hx
  exact lt_of_not_ge hx

/-- **Nesting property** for `smoothMinReal`: for a finite measure `Q`,
sub-`σ`-algebra `m₀ ≤ m`, `0 < lam`, and integrable `exp (-Y / lam)`,
`smoothMinReal Q lam (condSmoothMin Q lam m₀ Y) = smoothMinReal Q lam Y`. -/
theorem smoothMinReal_condSmoothMin {X : Type*} {m₀ m : MeasurableSpace X}
    (Q : @Measure X m) [IsFiniteMeasure Q] (hm : m₀ ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {Y : X → ℝ} (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q) :
    smoothMinReal Q lam (condSmoothMin Q lam m₀ Y) = smoothMinReal Q lam Y := by
  have hpos := ae_pos_condExp_exp hm lam hInt
  have hae : (fun x ↦ Real.exp (-condSmoothMin Q lam m₀ Y x / lam)) =ᵐ[Q]
      Q[fun y ↦ Real.exp (-Y y / lam) | m₀] := by
    filter_upwards [hpos] with x hx
    rw [condSmoothMin_def]
    have harg : -(-lam * Real.log (Q[fun y ↦ Real.exp (-Y y / lam) | m₀] x)) / lam =
        Real.log (Q[fun y ↦ Real.exp (-Y y / lam) | m₀] x) := by
      field_simp [hlam.ne']
    rw [harg, Real.exp_log hx]
  have : IsFiniteMeasure (Q.trim hm) := isFiniteMeasure_trim hm
  rw [smoothMinReal_def, smoothMinReal_def, integral_congr_ae hae, integral_condExp hm]

/-- **Nesting property** for `smoothMin`: for a finite measure `Q`,
sub-`σ`-algebra `m₀ ≤ m`, `0 < lam`, and integrable `exp (-Y / lam)`,
`smoothMin Q lam (condSmoothMin Q lam m₀ Y) = smoothMin Q lam Y`. -/
theorem smoothMin_condSmoothMin {X : Type*} {m₀ m : MeasurableSpace X}
    (Q : @Measure X m) [IsFiniteMeasure Q] (hm : m₀ ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {Y : X → ℝ} (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q) :
    smoothMin Q lam (condSmoothMin Q lam m₀ Y) = smoothMin Q lam Y := by
  by_cases hQ : Q = 0
  · subst hQ; simp [hlam]
  · have : NeZero Q := ⟨hQ⟩
    have hpos := ae_pos_condExp_exp hm lam hInt
    have hae : (fun x ↦ Real.exp (-condSmoothMin Q lam m₀ Y x / lam)) =ᵐ[Q]
        Q[fun y ↦ Real.exp (-Y y / lam) | m₀] := by
      filter_upwards [hpos] with x hx
      rw [condSmoothMin_def]
      have harg : -(-lam * Real.log (Q[fun y ↦ Real.exp (-Y y / lam) | m₀] x)) / lam =
          Real.log (Q[fun y ↦ Real.exp (-Y y / lam) | m₀] x) := by
        field_simp [hlam.ne']
      rw [harg, Real.exp_log hx]
    have hInt_cond : Integrable (fun x ↦ Real.exp (-condSmoothMin Q lam m₀ Y x / lam)) Q :=
      (integrable_congr hae).mpr integrable_condExp
    rw [smoothMin_eq_coe_smoothMinReal Q hlam hInt_cond,
      smoothMin_eq_coe_smoothMinReal Q hlam hInt,
      smoothMinReal_condSmoothMin Q hm hlam hInt]

end SmoothMinLemmaAndProperties

section SoftminAndDerivatives

/-- The **softmin function** (Gibbs density) of `Y : X → ℝ` with parameter `lam` relative to
measure `Q`: `σ_λ(Y)(x) = exp(-Y(x)/λ) / ∫ exp(-Y(η)/λ) dQ(η)`. -/
noncomputable def softminDensity {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) (x : X) : ℝ :=
  Real.exp (-Y x / lam) / ∫ η, Real.exp (-Y η / lam) ∂Q

/-- Defining formula for `softminDensity`. -/
theorem softminDensity_def {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) (x : X) :
    softminDensity Q lam Y x = Real.exp (-Y x / lam) / ∫ η, Real.exp (-Y η / lam) ∂Q := rfl

/-- `softminDensity` is everywhere nonnegative. -/
theorem softminDensity_nonneg {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) (x : X) :
    0 ≤ softminDensity Q lam Y x :=
  div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Against a nonzero measure `Q` with integrable `exp (-Y / lam)`, `softminDensity` is everywhere
strictly positive. -/
theorem softminDensity_pos {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [NeZero Q] (lam : ℝ) {Y : X → ℝ}
    (hInt : Integrable (fun η ↦ Real.exp (-Y η / lam)) Q) (x : X) :
    0 < softminDensity Q lam Y x :=
  div_pos (Real.exp_pos _) (integral_exp_pos hInt)

/-- Integrability of `softminDensity Q lam Y` when `exp (-Y / lam)` is `Q`-integrable. -/
theorem integrable_softminDensity {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) {Y : X → ℝ}
    (hInt : Integrable (fun η ↦ Real.exp (-Y η / lam)) Q) :
    Integrable (softminDensity Q lam Y) Q :=
  hInt.div_const _

/-- Exponential form of `softminDensity`:
`softminDensity Q lam Y x = Real.exp (-(Y x - smoothMinReal Q lam Y) / lam)`. -/
theorem softminDensity_eq_exp_sub_smoothMinReal {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [NeZero Q] {lam : ℝ} (hlam : lam ≠ 0) {Y : X → ℝ}
    (hInt : Integrable (fun η ↦ Real.exp (-Y η / lam)) Q) (x : X) :
    softminDensity Q lam Y x = Real.exp (-(Y x - smoothMinReal Q lam Y) / lam) := by
  have hZ : 0 < ∫ η, Real.exp (-Y η / lam) ∂Q := integral_exp_pos hInt
  have harg : -(Y x - smoothMinReal Q lam Y) / lam =
      -Y x / lam - Real.log (∫ η, Real.exp (-Y η / lam) ∂Q) := by
    rw [smoothMinReal_def]
    field_simp [hlam]
    ring
  rw [softminDensity_def, harg, Real.exp_sub, Real.exp_log hZ]

/-- The `Q`-integral of `softminDensity Q lam Y` equals `1`. -/
theorem integral_softminDensity_eq_one {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [NeZero Q] (lam : ℝ) {Y : X → ℝ}
    (hInt : Integrable (fun η ↦ Real.exp (-Y η / lam)) Q) :
    ∫ x, softminDensity Q lam Y x ∂Q = 1 := by
  simp_rw [softminDensity_def, integral_div]
  exact div_self (integral_exp_pos hInt).ne'

/-- Translation invariance of `softminDensity` under additive constant shifts. -/
theorem softminDensity_add_const {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) (c : ℝ) (x : X) :
    softminDensity Q lam (fun y ↦ Y y + c) x = softminDensity Q lam Y x := by
  have hfactor : (fun y ↦ Real.exp (-(Y y + c) / lam)) =
      fun y ↦ Real.exp (-c / lam) * Real.exp (-Y y / lam) := by
    ext y
    rw [← Real.exp_add]
    exact congrArg Real.exp (by simp only [div_eq_mul_inv]; ring)
  simp only [softminDensity_def, hfactor, congrFun hfactor x, integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Scale invariance of `softminDensity` under nonzero rescaling of both `lam` and `Y`. -/
theorem softminDensity_smul {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (Y : X → ℝ) (x : X) :
    softminDensity Q (γ * lam) (fun y ↦ γ * Y y) x = softminDensity Q lam Y x := by
  have heq : (fun y ↦ Real.exp (-(γ * Y y) / (γ * lam))) =
      fun y ↦ Real.exp (-Y y / lam) := by
    ext y
    exact congrArg Real.exp (by field_simp [hγ])
  simp only [softminDensity_def, heq, congrFun heq x]

/-- Exponential tilting `Q.tilted (fun x ↦ -Y x / lam)` equals `Q.withDensity` with the
softmin density. -/
theorem tilted_eq_withDensity_softminDensity {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) :
    Q.tilted (fun x ↦ -Y x / lam) =
      Q.withDensity (fun x ↦ ENNReal.ofReal (softminDensity Q lam Y x)) :=
  rfl

/-- `MeasureTheory.gibbsMeasure Q lam⁻¹ Y` equals `Q.withDensity` with the softmin density. -/
theorem gibbsMeasure_eq_withDensity_softminDensity {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (lam : ℝ) (Y : X → ℝ) :
    MeasureTheory.gibbsMeasure Q lam⁻¹ Y =
      Q.withDensity (fun x ↦ ENNReal.ofReal (softminDensity Q lam Y x)) := by
  rw [MeasureTheory.gibbsMeasure_def, ← tilted_eq_withDensity_softminDensity]
  congr 1 with x
  ring

/-- **Directional derivative with respect to the measure**: for `Q ≠ 0`, `lam : ℝ`, and
`exp (-Y / lam)` integrable with respect to both `Q` and `R`, the right-hand derivative of
`t ↦ smoothMinReal (Q + ENNReal.ofReal t • R) lam Y` at `t = 0` on `[0, ∞)` is
`-lam * ∫ x, softminDensity Q lam Y x ∂R`. -/
theorem hasDerivWithinAt_smoothMinReal_measure {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [NeZero Q] (R : Measure X) (lam : ℝ) {Y : X → ℝ}
    (hQ : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q)
    (hR : Integrable (fun x ↦ Real.exp (-Y x / lam)) R) :
    HasDerivWithinAt (fun t : ℝ ↦ smoothMinReal (Q + ENNReal.ofReal t • R) lam Y)
      (-lam * ∫ x, softminDensity Q lam Y x ∂R) (Set.Ici 0) 0 := by
  let a : ℝ := ∫ x, Real.exp (-Y x / lam) ∂Q
  let b : ℝ := ∫ x, Real.exp (-Y x / lam) ∂R
  have ha_pos : 0 < a := integral_exp_pos hQ
  have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have hlog : HasDerivAt (fun t : ℝ ↦ -lam * Real.log (a + t * b))
      (-lam * (b / a)) 0 := by
    have h1 := (Real.hasDerivAt_log (by simpa only [zero_mul, add_zero] using ha_pos.ne')).comp
      0 hlin
    have h2 := h1.const_mul (-lam)
    simpa only [zero_mul, add_zero, div_eq_mul_inv, mul_comm b a⁻¹] using! h2
  have hcongr : Set.EqOn (fun t : ℝ ↦ smoothMinReal (Q + ENNReal.ofReal t • R) lam Y)
      (fun t : ℝ ↦ -lam * Real.log (a + t * b)) (Set.Ici 0) := by
    intro t (ht : 0 ≤ t)
    dsimp only
    have hRt : Integrable (fun x ↦ Real.exp (-Y x / lam)) (ENNReal.ofReal t • R) :=
      hR.smul_measure ENNReal.ofReal_ne_top
    rw [smoothMinReal_def, integral_add_measure hQ hRt, integral_smul_measure,
      ENNReal.toReal_ofReal ht, smul_eq_mul]
  have hrhs : -lam * (b / a) = -lam * ∫ x, softminDensity Q lam Y x ∂R := by
    congr 1
    simp only [a, b, softminDensity_def, integral_div]
  rw [← hrhs]
  simpa only using! hlog.hasDerivWithinAt.congr hcongr (hcongr (by simp))

/-- **Directional derivative with respect to the random variable**: under `0 < lam`, `Q ≠ 0`,
integrability of `exp (-Y / lam)`, and a `Q`-integrable uniform bound on the derivative
`|Z x| / lam * exp (-(Y x + t * Z x) / lam)` on an open interval `(-δ, δ)`,
`t ↦ smoothMinReal Q lam (fun x ↦ Y x + t * Z x)` is differentiable at `t = 0` with derivative
`∫ x, Z x * softminDensity Q lam Y x ∂Q`. -/
theorem hasDerivAt_smoothMinReal_rv {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [NeZero Q] {lam : ℝ} (hlam : 0 < lam) {Y Z : X → ℝ}
    (hY : AEMeasurable Y Q) (hZ : AEMeasurable Z Q)
    (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q)
    {δ : ℝ} (hδ : 0 < δ) {bound : X → ℝ} (hbound_int : Integrable bound Q)
    (hbound : ∀ᵐ x ∂Q, ∀ t ∈ Set.Ioo (-δ) δ,
      |Z x| / lam * Real.exp (-(Y x + t * Z x) / lam) ≤ bound x) :
    HasDerivAt (fun t : ℝ ↦ smoothMinReal Q lam (fun x ↦ Y x + t * Z x))
      (∫ x, Z x * softminDensity Q lam Y x ∂Q) 0 := by
  let F : ℝ → X → ℝ := fun t x ↦ Real.exp (-(Y x + t * Z x) / lam)
  let F' : ℝ → X → ℝ := fun t x ↦ -(Z x / lam) * Real.exp (-(Y x + t * Z x) / lam)
  have hs : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) Q :=
    .of_forall fun t ↦ ((hY.add (hZ.const_mul t)).neg.div_const lam).exp.aestronglyMeasurable
  have hF_int : Integrable (F 0) Q := by
    simpa only [F, zero_mul, add_zero] using hInt
  have hF'_meas : AEStronglyMeasurable (F' 0) Q :=
    (((hZ.div_const lam).neg).mul
      ((hY.add (hZ.const_mul (0 : ℝ))).neg.div_const lam).exp).aestronglyMeasurable
  have h_bound_norm : ∀ᵐ x ∂Q, ∀ t ∈ Set.Ioo (-δ) δ, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hbound] with x hx t ht
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos hlam,
      abs_of_pos (Real.exp_pos _)]
    exact hx t ht
  have h_diff : ∀ᵐ x ∂Q, ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    refine .of_forall fun x t _ ↦ ?_
    have harg : HasDerivAt (fun s : ℝ ↦ -(Y x + s * Z x) / lam) (-(Z x / lam)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Y x + s * Z x) (Z x) t := by
        simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (Z x)).const_add (Y x)
      simpa only [Pi.neg_apply, neg_div] using! h1.neg.div_const lam
    simpa only [F, F', mul_comm (Real.exp _)] using! (Real.hasDerivAt_exp _).comp t harg
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound_norm hbound_int h_diff
  have ha_pos : 0 < ∫ x, Real.exp (-Y x / lam) ∂Q := integral_exp_pos hInt
  have h0_eq : (∫ x, F 0 x ∂Q) = ∫ x, Real.exp (-Y x / lam) ∂Q := by
    simp only [F, zero_mul, add_zero]
  have hlog : HasDerivAt (fun t : ℝ ↦ -lam * Real.log (∫ x, F t x ∂Q))
      (-lam * ((∫ x, F' 0 x ∂Q) / ∫ x, Real.exp (-Y x / lam) ∂Q)) 0 := by
    have h1 := (Real.hasDerivAt_log (h0_eq ▸ ha_pos).ne').comp 0 hderiv_int
    have h2 := h1.const_mul (-lam)
    simpa only [h0_eq, div_eq_mul_inv, mul_comm (∫ x, F' 0 x ∂Q) _] using! h2
  have hrhs : -lam * ((∫ x, F' 0 x ∂Q) / ∫ x, Real.exp (-Y x / lam) ∂Q) =
      ∫ x, Z x * softminDensity Q lam Y x ∂Q := by
    have hF'0 : (fun x ↦ F' 0 x) =
        fun x ↦ (-lam⁻¹) * (Z x * Real.exp (-Y x / lam)) := by
      ext x
      simp only [F', zero_mul, add_zero]
      ring
    have hsoft : (fun x ↦ Z x * softminDensity Q lam Y x) =
        fun x ↦ (Z x * Real.exp (-Y x / lam)) / ∫ η, Real.exp (-Y η / lam) ∂Q := by
      ext x
      simp only [softminDensity_def]
      ring
    rw [hF'0, integral_const_mul, hsoft, integral_div]
    field_simp [hlam.ne']
  simpa only [smoothMinReal_def, F, hrhs] using! hlog

/-- Directional derivative with respect to the random variable when `exp (-(Y ± δ * Z) / lam)`
are `Q`-integrable for some `δ > 0`. -/
theorem hasDerivAt_smoothMinReal_rv_of_integrable_exp_pm {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [NeZero Q] {lam : ℝ} (hlam : 0 < lam) {Y Z : X → ℝ}
    (hY : AEMeasurable Y Q) (hZ : AEMeasurable Z Q)
    (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q)
    {δ : ℝ} (hδ : 0 < δ)
    (hpos : Integrable (fun x ↦ Real.exp (-(Y x + δ * Z x) / lam)) Q)
    (hneg : Integrable (fun x ↦ Real.exp (-(Y x - δ * Z x) / lam)) Q) :
    HasDerivAt (fun t : ℝ ↦ smoothMinReal Q lam (fun x ↦ Y x + t * Z x))
      (∫ x, Z x * softminDensity Q lam Y x ∂Q) 0 := by
  let bound : X → ℝ := fun x ↦
    (2 / δ) * (Real.exp (-(Y x - δ * Z x) / lam) + Real.exp (-(Y x + δ * Z x) / lam))
  have hbound_int : Integrable bound Q := (hneg.add hpos).const_mul (2 / δ)
  refine hasDerivAt_smoothMinReal_rv Q hlam hY hZ hInt (δ := δ / 2) (half_pos hδ) hbound_int
    (.of_forall fun x t ht ↦ ?_)
  have ht_abs : |t| ≤ δ / 2 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hu_le : δ / (2 * lam) * |Z x| ≤ Real.exp (δ / (2 * lam) * |Z x|) := by
    have h1 := Real.add_one_le_exp (δ / (2 * lam) * |Z x|)
    linarith
  have h1 : |Z x| / lam ≤ (2 / δ) * Real.exp (δ / (2 * lam) * |Z x|) := by
    have hmul := mul_le_mul_of_nonneg_left hu_le (div_nonneg zero_le_two hδ.le)
    have hEq : (2 / δ) * (δ / (2 * lam) * |Z x|) = |Z x| / lam := by
      field_simp [hδ.ne', hlam.ne']
    rwa [hEq] at hmul
  have h2 : Real.exp (-(Y x + t * Z x) / lam) ≤
      Real.exp ((-Y x + (δ / 2) * |Z x|) / lam) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hlam.le)
    have htz : -(t * Z x) ≤ (δ / 2) * |Z x| :=
      (neg_le_abs _).trans ((abs_mul t (Z x)).symm ▸
        mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _))
    linarith
  have h3 : Real.exp ((-Y x + δ * |Z x|) / lam) ≤
      Real.exp (-(Y x - δ * Z x) / lam) + Real.exp (-(Y x + δ * Z x) / lam) := by
    rcases le_total 0 (Z x) with hz | hz
    · rw [abs_of_nonneg hz]
      have heq : (-Y x + δ * Z x) / lam = -(Y x - δ * Z x) / lam := by ring
      rw [heq]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hz]
      have heq : (-Y x + δ * -Z x) / lam = -(Y x + δ * Z x) / lam := by ring
      rw [heq]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  calc |Z x| / lam * Real.exp (-(Y x + t * Z x) / lam)
      ≤ ((2 / δ) * Real.exp (δ / (2 * lam) * |Z x|)) *
          Real.exp ((-Y x + (δ / 2) * |Z x|) / lam) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (2 / δ) * Real.exp ((-Y x + δ * |Z x|) / lam) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ bound x := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Directional derivative with respect to the random variable for an almost-everywhere bounded
`AEMeasurable` perturbation `Z`. -/
theorem hasDerivAt_smoothMinReal_rv_of_bounded {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [NeZero Q] {lam : ℝ} (hlam : 0 < lam) {Y Z : X → ℝ}
    (hY : AEMeasurable Y Q) (hZ : AEMeasurable Z Q)
    (hInt : Integrable (fun x ↦ Real.exp (-Y x / lam)) Q)
    (hZ_bdd : ∃ M : ℝ, ∀ᵐ x ∂Q, |Z x| ≤ M) :
    HasDerivAt (fun t : ℝ ↦ smoothMinReal Q lam (fun x ↦ Y x + t * Z x))
      (∫ x, Z x * softminDensity Q lam Y x ∂Q) 0 := by
  obtain ⟨M, hM⟩ := hZ_bdd
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  let C : ℝ := (M' / lam) * Real.exp (M' / lam)
  refine hasDerivAt_smoothMinReal_rv Q hlam hY hZ hInt (δ := 1) one_pos (hInt.const_mul C) ?_
  filter_upwards [hM] with x hx t ht
  have hx' : |Z x| ≤ M' := hx.trans (le_max_left M 0)
  have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have h1 : |Z x| / lam ≤ M' / lam := div_le_div_of_nonneg_right hx' hlam.le
  have h2 : Real.exp (-(Y x + t * Z x) / lam) ≤
      Real.exp (M' / lam) * Real.exp (-Y x / lam) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htz : -(t * Z x) ≤ M' :=
      (neg_le_abs _).trans ((abs_mul t (Z x)).symm ▸
        (mul_le_mul ht' hx' (abs_nonneg _) zero_le_one).trans_eq (one_mul M'))
    have hdiv : -(Y x + t * Z x) / lam ≤ (M' - Y x) / lam :=
      div_le_div_of_nonneg_right (by linarith) hlam.le
    linarith [show (M' - Y x) / lam = M' / lam + -Y x / lam by ring]
  calc |Z x| / lam * Real.exp (-(Y x + t * Z x) / lam)
      ≤ (M' / lam) * (Real.exp (M' / lam) * Real.exp (-Y x / lam)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg hM'_nonneg hlam.le)
    _ = C * Real.exp (-Y x / lam) := by simp only [C, mul_assoc]

end SoftminAndDerivatives

end Papers.arxiv_2309_04428
