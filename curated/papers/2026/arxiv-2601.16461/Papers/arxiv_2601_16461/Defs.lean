module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Kumar Yadav, Dan Song, Yanina Shkel,
   Ayfer Özgür, "Log-Likelihood Loss for Semantic Compression", arXiv:2601.16461 (v1),
   https://arxiv.org/abs/2601.16461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Data.Matrix.Mul

import PaperLib.InformationTheory.RateDistortion.Duality
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Log-Likelihood Loss Rate-Distortion Theory

Foundational definitions and API lemmas for the rate-distortion framework under log-likelihood
loss (`arXiv:2601.16461v1`), including extended `[0, ∞]`-valued discrete rate-distortion
functions, log-likelihood distortion `d_{ℓℓ}(x, u) = -log P_{X|U}(x|u)`, backward Bayes
channels, Remark 1's cross-entropy / KL decomposition, extreme distortion thresholds
`D_min` and `D_max`, log-loss RDF, real-valued kernel RDF for continuous alphabets,
rate-distortion-perception functions, and completely positive matrices.

## Main declarations

- `Papers.arxiv_2601_16461.expectedExtDistortion`, `extRdFeasibleChannels`,
  `extRateDistortion`: discrete single-letter RDF with `[0, ∞]`-valued distortion in nats.
- `Papers.arxiv_2601_16461.logLikelihoodDistortion`, `rlldf`, `dMin`, `dMax`, `mlTieSet`,
  `mlTieFinset`, `backwardChannel`, `IsConsistentModel`, `logLossRDF`.
- `Papers.arxiv_2601_16461.expectedExtDistortion_logLikelihoodDistortion_eq_kl`: Remark 1
  decomposition `E[-log P_{X|U}(X|Y)] = H(X|Y) + E_Y[D_KL(W_{X|Y}(.|Y) || P_{X|U}(.|Y))]`.
- `Papers.arxiv_2601_16461.kernelRdFeasibleReal`, `kernelRateDistortionReal`:
  measure-theoretic kernel RDF for general alphabets and real-valued distortions.
- `Papers.arxiv_2601_16461.rdpFeasibleChannels`, `rdpFunction`, `perfectPerceptionRDF`,
  `IsCompletelyPositive`, `expEntryMatrix`.

## Source correspondence

From `main.tex` (`arXiv:2601.16461v1`):
- Definition 1 (`L448-454`): `extRateDistortion`, `kernelRateDistortionReal`.
- Definition 2 (`\label{def:srd}`, `L455-460`): `logLikelihoodDistortion`, `rlldf`.
- Remark 1 (`\label{eq:comp:srd}`, `L462-469`):
  `expectedExtDistortion_logLikelihoodDistortion_eq_crossEntropy`,
  `expectedExtDistortion_logLikelihoodDistortion_eq_kl`.
- Section 3 (`\label{thm:prop1}`, `L474-495`): `dMin`, `dMax`, `mlTieSet`, `IsConsistentModel`.
- Section 3.1 (`\label{eq:comp:llrd}`, `L501-506`): `logLossRDF`.
- Definition 3 (`\label{eq:rdp-perfect1}`, `L5269-5280`): `rdpFeasibleChannels`, `rdpFunction`.
- Definition 4 (`\label{def:cp}`, `L5282-5291`): `IsCompletelyPositive`.

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2601_16461

/-! ### Discrete extended-distortion rate-distortion function (Definition 1) -/

section DiscreteExtRDF

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Expected single-letter distortion for an extended nonnegative distortion
$d : \mathcal{X} \times \mathcal{Y} \to [0, \infty]$. -/
def expectedExtDistortion (p : PMF X) (W : DiscreteChannel X Y) (d : X → Y → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x : X, ∑ y : Y, p x * W x y * d x y

/-- Definitional unfolding of `expectedExtDistortion`. -/
lemma expectedExtDistortion_def (p : PMF X) (W : DiscreteChannel X Y) (d : X → Y → ℝ≥0∞) :
    expectedExtDistortion p W d = ∑ x : X, ∑ y : Y, p x * W x y * d x y := by rfl

lemma expectedExtDistortion_eq_sum_channelJointPMF (p : PMF X) (W : DiscreteChannel X Y)
    (d : X → Y → ℝ≥0∞) :
    expectedExtDistortion p W d = ∑ z : X × Y, channelJointPMF p W z * d z.1 z.2 := by
  rw [expectedExtDistortion_def, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [channelJointPMF_apply]

lemma expectedExtDistortion_le_of_le (p : PMF X) (W : DiscreteChannel X Y)
    {d₁ d₂ : X → Y → ℝ≥0∞} (hd : ∀ x y, d₁ x y ≤ d₂ x y) :
    expectedExtDistortion p W d₁ ≤ expectedExtDistortion p W d₂ := by
  rw [expectedExtDistortion_def, expectedExtDistortion_def]
  exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (hd x y) zero_le

lemma expectedExtDistortion_channelMix {a b : ℝ≥0} (hab : a + b = 1) (p : PMF X)
    (W₁ W₂ : DiscreteChannel X Y) (d : X → Y → ℝ≥0∞) :
    expectedExtDistortion p (channelMix hab W₁ W₂) d =
      (a : ℝ≥0∞) * expectedExtDistortion p W₁ d +
        (b : ℝ≥0∞) * expectedExtDistortion p W₂ d := by
  simp only [expectedExtDistortion_def, channelMix_apply, PMF.mix_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

@[simp]
lemma expectedExtDistortion_pure_channel (p : PMF X) (y₀ : Y) (d : X → Y → ℝ≥0∞) :
    expectedExtDistortion p (fun _ ↦ PMF.pure y₀) d = ∑ x : X, p x * d x y₀ := by
  classical
  rw [expectedExtDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y₀]
  · simp [PMF.pure_apply]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro hy₀; exact False.elim (hy₀ (Finset.mem_univ y₀))

lemma expectedExtDistortion_ofReal_eq (p : PMF X) (W : DiscreteChannel X Y)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    expectedExtDistortion p W (fun x y ↦ ENNReal.ofReal (d x y)) =
      ENNReal.ofReal (expectedDistortion p W d) := by
  rw [expectedExtDistortion_def, expectedDistortion_def, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (p.apply_ne_top x),
        ENNReal.ofReal_toReal ((W x).apply_ne_top y)]
    · intro y _
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd x y)
  · intro x _
    exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd x y)

/-- Set of distortion-`D`-feasible discrete test channels for an extended distortion `d`. -/
def extRdFeasibleChannels (p : PMF X) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    Set (DiscreteChannel X Y) :=
  {W | expectedExtDistortion p W d ≤ D}

lemma extRdFeasibleChannels_def (p : PMF X) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    extRdFeasibleChannels p d D = {W | expectedExtDistortion p W d ≤ D} := by rfl

@[simp]
lemma mem_extRdFeasibleChannels_iff {p : PMF X} {d : X → Y → ℝ≥0∞} {D : ℝ≥0∞}
    {W : DiscreteChannel X Y} :
    W ∈ extRdFeasibleChannels p d D ↔ expectedExtDistortion p W d ≤ D := by rfl

lemma extRdFeasibleChannels_mono (p : PMF X) (d : X → Y → ℝ≥0∞) {D₁ D₂ : ℝ≥0∞} (hD : D₁ ≤ D₂) :
    extRdFeasibleChannels p d D₁ ⊆ extRdFeasibleChannels p d D₂ :=
  fun _ hW ↦ hW.trans hD

lemma channelMix_mem_extRdFeasibleChannels {p : PMF X} {d : X → Y → ℝ≥0∞} {D₁ D₂ : ℝ≥0∞}
    {a b : ℝ≥0} (hab : a + b = 1) {W₁ W₂ : DiscreteChannel X Y}
    (hW₁ : W₁ ∈ extRdFeasibleChannels p d D₁) (hW₂ : W₂ ∈ extRdFeasibleChannels p d D₂) :
    channelMix hab W₁ W₂ ∈
      extRdFeasibleChannels p d ((a : ℝ≥0∞) * D₁ + (b : ℝ≥0∞) * D₂) := by
  rw [mem_extRdFeasibleChannels_iff, expectedExtDistortion_channelMix]
  exact add_le_add (mul_le_mul_of_nonneg_left hW₁ zero_le)
    (mul_le_mul_of_nonneg_left hW₂ zero_le)

lemma extRdFeasibleChannels_ofReal_eq (p : PMF X) {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {D : ℝ} (hD : 0 ≤ D) :
    extRdFeasibleChannels p (fun x y ↦ ENNReal.ofReal (d x y)) (ENNReal.ofReal D) =
      rdFeasibleChannels p d D := by
  ext W
  rw [mem_extRdFeasibleChannels_iff, mem_rdFeasibleChannels_iff,
    expectedExtDistortion_ofReal_eq p W hd, ENNReal.ofReal_le_ofReal_iff hD]

/-- Single-letter rate-distortion function in nats for an extended distortion `d`.
Returns `⊤` when no feasible channel exists. -/
def extRateDistortion (p : PMF X) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) : ℝ≥0∞ :=
  sInf ((fun W ↦ ENNReal.ofReal (channelMutualInfoNat p W)) '' extRdFeasibleChannels p d D)

lemma extRateDistortion_def (p : PMF X) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    extRateDistortion p d D =
      sInf ((fun W ↦ ENNReal.ofReal (channelMutualInfoNat p W)) ''
        extRdFeasibleChannels p d D) := by rfl

lemma extRateDistortion_le_of_mem {p : PMF X} {d : X → Y → ℝ≥0∞} {D : ℝ≥0∞}
    {W : DiscreteChannel X Y} (hW : W ∈ extRdFeasibleChannels p d D) :
    extRateDistortion p d D ≤ ENNReal.ofReal (channelMutualInfoNat p W) :=
  sInf_le ⟨W, hW, rfl⟩

lemma le_extRateDistortion {p : PMF X} {d : X → Y → ℝ≥0∞} {D r : ℝ≥0∞}
    (hr : ∀ W ∈ extRdFeasibleChannels p d D, r ≤ ENNReal.ofReal (channelMutualInfoNat p W)) :
    r ≤ extRateDistortion p d D :=
  le_sInf fun _ ⟨W, hW, h⟩ ↦ h ▸ hr W hW

lemma extRateDistortion_antitone (p : PMF X) (d : X → Y → ℝ≥0∞) :
    Antitone (extRateDistortion p d) :=
  fun _ _ hD ↦ sInf_le_sInf (Set.image_mono (extRdFeasibleChannels_mono p d hD))

lemma extRateDistortion_eq_top_of_empty {p : PMF X} {d : X → Y → ℝ≥0∞} {D : ℝ≥0∞}
    (h : extRdFeasibleChannels p d D = ∅) :
    extRateDistortion p d D = ⊤ := by
  rw [extRateDistortion_def, h, Set.image_empty, sInf_empty]

lemma extRateDistortion_ne_top_of_nonempty {p : PMF X} {d : X → Y → ℝ≥0∞} {D : ℝ≥0∞}
    (h : (extRdFeasibleChannels p d D).Nonempty) :
    extRateDistortion p d D ≠ ⊤ := by
  obtain ⟨W, hW⟩ := h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (extRateDistortion_le_of_mem hW)

lemma extRateDistortion_eq_ofReal_rateDistortion (p : PMF X) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {D : ℝ} (hD : 0 ≤ D)
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    extRateDistortion p (fun x y ↦ ENNReal.ofReal (d x y)) (ENNReal.ofReal D) =
      ENNReal.ofReal (rateDistortion p d D) := by
  rw [extRateDistortion_def, extRdFeasibleChannels_ofReal_eq p hd hD]
  apply le_antisymm
  · obtain ⟨W, hW, hmin⟩ := InformationTheory.rateDistortion_attained hfeas
    rw [← hmin]
    exact sInf_le ⟨W, hW, rfl⟩
  · refine le_sInf fun r ⟨W, hW, hr⟩ ↦ ?_
    subst hr
    exact ENNReal.ofReal_le_ofReal (rateDistortion_le_of_mem_rdFeasibleChannels hW)

lemma extRateDistortion_mix_le (p : PMF X) (d : X → Y → ℝ≥0∞) {D₁ D₂ : ℝ≥0∞}
    (hne₁ : (extRdFeasibleChannels p d D₁).Nonempty)
    (hne₂ : (extRdFeasibleChannels p d D₂).Nonempty)
    {a b : ℝ≥0} (hab : a + b = 1) :
    (extRateDistortion p d ((a : ℝ≥0∞) * D₁ + (b : ℝ≥0∞) * D₂)).toReal ≤
      (a : ℝ) * (extRateDistortion p d D₁).toReal +
        (b : ℝ) * (extRateDistortion p d D₂).toReal := by
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  set Dmix : ℝ≥0∞ := (a : ℝ≥0∞) * D₁ + (b : ℝ≥0∞) * D₂
  have hbase : ∀ W₁ ∈ extRdFeasibleChannels p d D₁, ∀ W₂ ∈ extRdFeasibleChannels p d D₂,
      (extRateDistortion p d Dmix).toReal ≤
        (a : ℝ) * channelMutualInfoNat p W₁ + (b : ℝ) * channelMutualInfoNat p W₂ := by
    intro W₁ hW₁ W₂ hW₂
    have hmem := channelMix_mem_extRdFeasibleChannels hab hW₁ hW₂
    have hbound : extRateDistortion p d Dmix ≤
        ENNReal.ofReal ((a : ℝ) * channelMutualInfoNat p W₁ +
          (b : ℝ) * channelMutualInfoNat p W₂) :=
      (extRateDistortion_le_of_mem hmem).trans
        (ENNReal.ofReal_le_ofReal (channelMutualInfoNat_channelMix_le hab p W₁ W₂))
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (mul_nonneg a.coe_nonneg (channelMutualInfoNat_nonneg p W₁))
        (mul_nonneg b.coe_nonneg (channelMutualInfoNat_nonneg p W₂))) hbound
  have hsInf_le : ∀ (D' : ℝ≥0∞), (extRdFeasibleChannels p d D').Nonempty → ∀ (c : ℝ),
      (∀ W ∈ extRdFeasibleChannels p d D', c ≤ channelMutualInfoNat p W) →
        c ≤ (extRateDistortion p d D').toReal := by
    intro D' hD' c hc
    by_cases hc0 : c ≤ 0
    · exact hc0.trans ENNReal.toReal_nonneg
    · rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (extRateDistortion_ne_top_of_nonempty hD')]
      exact le_extRateDistortion fun W hW ↦ ENNReal.ofReal_le_ofReal (hc W hW)
  by_cases ha0 : (a : ℝ) = 0
  · have hb1 : (b : ℝ) = 1 := by linarith
    have ha' : a = 0 := by exact_mod_cast ha0
    have hb' : b = 1 := by exact_mod_cast hb1
    have hD : Dmix = D₂ := by simp [Dmix, ha', hb']
    rw [ha0, hb1, zero_mul, zero_add, one_mul, hD]
  · by_cases hb0 : (b : ℝ) = 0
    · have ha1 : (a : ℝ) = 1 := by linarith
      have ha' : a = 1 := by exact_mod_cast ha1
      have hb' : b = 0 := by exact_mod_cast hb0
      have hD : Dmix = D₁ := by simp [Dmix, ha', hb']
      rw [ha1, hb0, zero_mul, add_zero, one_mul, hD]
    · have hapos : 0 < (a : ℝ) := lt_of_le_of_ne a.coe_nonneg (Ne.symm ha0)
      have hbpos : 0 < (b : ℝ) := lt_of_le_of_ne b.coe_nonneg (Ne.symm hb0)
      have hstep1 : ∀ W₁ ∈ extRdFeasibleChannels p d D₁,
          (extRateDistortion p d Dmix).toReal ≤
            (a : ℝ) * channelMutualInfoNat p W₁ + (b : ℝ) * (extRateDistortion p d D₂).toReal := by
        intro W₁ hW₁
        have hdiv : ((extRateDistortion p d Dmix).toReal - (a : ℝ) * channelMutualInfoNat p W₁) /
            (b : ℝ) ≤ (extRateDistortion p d D₂).toReal := by
          refine hsInf_le D₂ hne₂ _ fun W₂ hW₂ ↦ ?_
          rw [div_le_iff₀ hbpos]
          linarith [hbase W₁ hW₁ W₂ hW₂]
        rw [div_le_iff₀ hbpos] at hdiv
        linarith
      have hdiv2 :
          ((extRateDistortion p d Dmix).toReal - (b : ℝ) * (extRateDistortion p d D₂).toReal) /
            (a : ℝ) ≤ (extRateDistortion p d D₁).toReal := by
        refine hsInf_le D₁ hne₁ _ fun W₁ hW₁ ↦ ?_
        rw [div_le_iff₀ hapos]
        linarith [hstep1 W₁ hW₁]
      rw [div_le_iff₀ hapos] at hdiv2
      linarith

end DiscreteExtRDF

/-! ### Log-likelihood distortion and RLLDF (Definition 2 & Remark 1) -/

section RLLDFDefs

variable {X U Y : Type*}

/-- Log-likelihood distortion $d_{\ell\ell}(x, u) = -\log P_{X|U}(x \mid u) \in [0, \infty]$.
Returns `⊤` when `pXU u x = 0`. -/
def logLikelihoodDistortion (pXU : DiscreteChannel U X) (x : X) (u : U) : ℝ≥0∞ :=
  (-ENNReal.log (pXU u x)).toENNReal

lemma logLikelihoodDistortion_def (pXU : DiscreteChannel U X) (x : X) (u : U) :
    logLikelihoodDistortion pXU x u = (-ENNReal.log (pXU u x)).toENNReal := by rfl

@[simp]
lemma logLikelihoodDistortion_of_eq_zero {pXU : DiscreteChannel U X} {x : X} {u : U}
    (h : pXU u x = 0) :
    logLikelihoodDistortion pXU x u = ⊤ := by
  simp [logLikelihoodDistortion_def, h]

lemma logLikelihoodDistortion_of_ne_zero {pXU : DiscreteChannel U X} {x : X} {u : U}
    (h : pXU u x ≠ 0) :
    logLikelihoodDistortion pXU x u = ENNReal.ofReal (-Real.log (pXU u x).toReal) := by
  rw [logLikelihoodDistortion_def, ENNReal.log_pos_real h ((pXU u).apply_ne_top x),
    ← EReal.coe_neg, EReal.real_coe_toENNReal]

/-- Rate-distortion function under log-likelihood loss for $(X, P_{X|U})$ in nats. -/
def rlldf [Fintype X] [Fintype U] (p : PMF X) (pXU : DiscreteChannel U X) (D : ℝ≥0∞) : ℝ≥0∞ :=
  extRateDistortion p (logLikelihoodDistortion pXU) D

lemma rlldf_def [Fintype X] [Fintype U] (p : PMF X) (pXU : DiscreteChannel U X) (D : ℝ≥0∞) :
    rlldf p pXU D = extRateDistortion p (logLikelihoodDistortion pXU) D := by rfl

lemma rlldf_antitone [Fintype X] [Fintype U] (p : PMF X) (pXU : DiscreteChannel U X) :
    Antitone (rlldf p pXU) :=
  extRateDistortion_antitone p (logLikelihoodDistortion pXU)

lemma expectedExtDistortion_logLikelihoodDistortion_pure [Fintype X] [Fintype U]
    (p : PMF X) (pXU : DiscreteChannel U X) (u : U) :
    expectedExtDistortion p (fun _ ↦ PMF.pure u) (logLikelihoodDistortion pXU) =
      pmfCrossEntropy p (pXU u) := by
  rw [expectedExtDistortion_pure_channel, pmfCrossEntropy_def, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [logLikelihoodDistortion_def]

/-- Minimum achievable expected log-likelihood distortion:
$D_{\min} = \mathbb{E}_X[\min_u -\log P_{X|U}(X \mid u)]$. -/
def dMin [Fintype X] (p : PMF X) (pXU : DiscreteChannel U X) : ℝ≥0∞ :=
  ∑ x : X, p x * (⨅ u : U, logLikelihoodDistortion pXU x u)

lemma dMin_def [Fintype X] (p : PMF X) (pXU : DiscreteChannel U X) :
    dMin p pXU = ∑ x : X, p x * (⨅ u : U, logLikelihoodDistortion pXU x u) := by rfl

/-- Zero-rate threshold expected log-likelihood distortion:
$D_{\max} = \min_u \mathbb{E}_X[-\log P_{X|U}(X \mid u)]$. -/
def dMax [Fintype X] (p : PMF X) (pXU : DiscreteChannel U X) : ℝ≥0∞ :=
  ⨅ u : U, ∑ x : X, p x * logLikelihoodDistortion pXU x u

lemma dMax_def [Fintype X] (p : PMF X) (pXU : DiscreteChannel U X) :
    dMax p pXU = ⨅ u : U, ∑ x : X, p x * logLikelihoodDistortion pXU x u := by rfl

lemma dMax_eq_iInf_pmfCrossEntropy [Fintype X]
    (p : PMF X) (pXU : DiscreteChannel U X) :
    dMax p pXU = ⨅ u : U, pmfCrossEntropy p (pXU u) := by
  rw [dMax_def]
  congr 1 with u
  rw [pmfCrossEntropy_def, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [logLikelihoodDistortion_def]

lemma dMin_le_expectedExtDistortion [Fintype X] [Fintype U] (p : PMF X)
    (pXU : DiscreteChannel U X) (W : DiscreteChannel X U) :
    dMin p pXU ≤ expectedExtDistortion p W (logLikelihoodDistortion pXU) := by
  rw [dMin_def, expectedExtDistortion_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hsum : ∑ u : U, W x u = 1 := (tsum_fintype fun u ↦ W x u).symm.trans (W x).tsum_coe
  calc p x * ⨅ u : U, logLikelihoodDistortion pXU x u
      = p x * (∑ u : U, W x u) * ⨅ u : U, logLikelihoodDistortion pXU x u := by
        rw [hsum, mul_one]
    _ = ∑ u : U, p x * W x u * ⨅ u' : U, logLikelihoodDistortion pXU x u' := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ u : U, p x * W x u * logLikelihoodDistortion pXU x u :=
        Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (iInf_le (logLikelihoodDistortion pXU x) u) zero_le

lemma dMin_le_dMax [Fintype X] (p : PMF X) (pXU : DiscreteChannel U X) :
    dMin p pXU ≤ dMax p pXU := by
  rw [dMin_def, dMax_def]
  refine le_iInf fun u ↦ Finset.sum_le_sum fun x _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (iInf_le (logLikelihoodDistortion pXU x) u) zero_le

/-- Maximum-likelihood tie set $T(x) = \arg\max_{u \in \mathcal{U}} P_{X|U}(x \mid u)$. -/
def mlTieSet (pXU : DiscreteChannel U X) (x : X) : Set U :=
  {u : U | ∀ u' : U, pXU u' x ≤ pXU u x}

lemma mlTieSet_def (pXU : DiscreteChannel U X) (x : X) :
    mlTieSet pXU x = {u : U | ∀ u' : U, pXU u' x ≤ pXU u x} := by rfl

@[simp]
lemma mem_mlTieSet_iff {pXU : DiscreteChannel U X} {x : X} {u : U} :
    u ∈ mlTieSet pXU x ↔ ∀ u' : U, pXU u' x ≤ pXU u x := by rfl

/-- Finset version of the ML tie set $T(x)$. -/
def mlTieFinset [Fintype U] (pXU : DiscreteChannel U X) (x : X) : Finset U := by
  classical
  exact Finset.univ.filter (fun u ↦ ∀ u' : U, pXU u' x ≤ pXU u x)

@[simp]
lemma mem_mlTieFinset_iff [Fintype U] {pXU : DiscreteChannel U X} {x : X} {u : U} :
    u ∈ mlTieFinset pXU x ↔ ∀ u' : U, pXU u' x ≤ pXU u x := by
  classical
  simp [mlTieFinset]

lemma mlTieFinset_nonempty [Fintype U] [Nonempty U] (pXU : DiscreteChannel U X) (x : X) :
    (mlTieFinset pXU x).Nonempty := by
  classical
  obtain ⟨u₀, _, hu₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset U) (fun u ↦ pXU u x) Finset.univ_nonempty
  exact ⟨u₀, mem_mlTieFinset_iff.2 fun u' ↦ hu₀ u' (Finset.mem_univ u')⟩

lemma mem_mlTieSet_iff_logLikelihood_eq_iInf
    {pXU : DiscreteChannel U X} {x : X} {u : U} :
    u ∈ mlTieSet pXU x ↔
      logLikelihoodDistortion pXU x u = ⨅ u' : U, logLikelihoodDistortion pXU x u' := by
  have hanti : Antitone (fun q : ℝ≥0∞ ↦ (-ENNReal.log q).toENNReal) := by
    intro a b hab
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone hab))
  constructor
  · intro hu
    apply le_antisymm _ (iInf_le _ u)
    exact le_iInf fun u' ↦ hanti (hu u')
  · intro heq u'
    have hle : logLikelihoodDistortion pXU x u ≤ logLikelihoodDistortion pXU x u' :=
      heq ▸ iInf_le _ u'
    by_cases hu0 : pXU u x = 0
    · by_cases hu'0 : pXU u' x = 0
      · simp [hu0, hu'0]
      · exfalso
        rw [logLikelihoodDistortion_of_eq_zero hu0,
          logLikelihoodDistortion_of_ne_zero hu'0, top_le_iff] at hle
        exact ENNReal.ofReal_ne_top hle
    · by_cases hu'0 : pXU u' x = 0
      · simp [hu'0]
      · rw [logLikelihoodDistortion_of_ne_zero hu0, logLikelihoodDistortion_of_ne_zero hu'0,
          ENNReal.ofReal_le_ofReal_iff] at hle
        · have hlog : Real.log (pXU u' x).toReal ≤ Real.log (pXU u x).toReal := by linarith
          have htoReal : (pXU u' x).toReal ≤ (pXU u x).toReal :=
            (Real.log_le_log_iff (ENNReal.toReal_pos hu'0 ((pXU u').apply_ne_top x))
              (ENNReal.toReal_pos hu0 ((pXU u).apply_ne_top x))).1 hlog
          rwa [← ENNReal.toReal_le_toReal ((pXU u').apply_ne_top x) ((pXU u).apply_ne_top x)]
        · exact neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top ((pXU u').coe_le_one x)))

/-- Bayes posterior (backward) channel $W_{X|Y}(\cdot \mid y)$ for input `p : PMF X` and forward
channel `W : DiscreteChannel X Y`, defaulting to `p` on zero-probability outputs. -/
def backwardChannel [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) : DiscreteChannel Y X :=
  fun y ↦ by
    classical
    exact if hy : channelOutputPMF p W y = 0 then p else
      PMF.ofFintype (fun x ↦ p x * W x y / channelOutputPMF p W y) (by
        have hsum : ∑ x : X, p x * W x y = channelOutputPMF p W y := by
          rw [channelOutputPMF_apply_fintype]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, hsum, mul_comm,
          ENNReal.inv_mul_cancel hy ((channelOutputPMF p W).apply_ne_top y)])

lemma backwardChannel_apply_of_eq_zero [Fintype X] {p : PMF X} {W : DiscreteChannel X Y}
    {y : Y} (hy : channelOutputPMF p W y = 0) :
    backwardChannel p W y = p := by
  classical
  simp [backwardChannel, hy]

lemma backwardChannel_apply_of_ne_zero [Fintype X] {p : PMF X} {W : DiscreteChannel X Y}
    {y : Y} (hy : channelOutputPMF p W y ≠ 0) (x : X) :
    backwardChannel p W y x = p x * W x y / channelOutputPMF p W y := by
  classical
  simp [backwardChannel, hy]

lemma channelOutputPMF_mul_backwardChannel [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) (x : X) :
    channelOutputPMF p W y * backwardChannel p W y x = p x * W x y := by
  by_cases hy : channelOutputPMF p W y = 0
  · have hsum : ∑ x' : X, p x' * W x' y = 0 := by
      rwa [← channelOutputPMF_apply_fintype]
    have h0 := Finset.sum_eq_zero_iff.1 hsum x (Finset.mem_univ x)
    simp [hy, h0]
  · rw [backwardChannel_apply_of_ne_zero hy, mul_comm,
      ENNReal.div_mul_cancel hy ((channelOutputPMF p W).apply_ne_top y)]

lemma channelOutputPMF_backwardChannel [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) :
    channelOutputPMF (channelOutputPMF p W) (backwardChannel p W) = p := by
  ext x
  rw [channelOutputPMF_def, PMF.bind_apply]
  have htsum : (∑' y : Y, channelOutputPMF p W y * backwardChannel p W y x) =
      ∑' y : Y, p x * W x y :=
    tsum_congr fun y ↦ channelOutputPMF_mul_backwardChannel p W y x
  rw [htsum, ENNReal.tsum_mul_left, (W x).tsum_coe, mul_one]

lemma condEntropyReal_channelJointPMF_eq [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (condEntropyReal (channelJointPMF p W).toMeasure) =
      ∑ y : Y, channelOutputPMF p W y * pmfShannonEntropy (backwardChannel p W y) := by
  rw [condEntropyReal_def, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : channelOutputPMF p W y = 0
    · have hzero : ∀ x : X, (channelJointPMF p W).toMeasure.real {(x, y)} = 0 := fun x ↦ by
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          channelJointPMF_apply]
        have hpxw : p x * W x y = 0 := by
          simpa [hy] using (channelOutputPMF_mul_backwardChannel p W y x).symm
        simp [hpxw]
      simp [hy, hzero]
    · have hqy_toReal : 0 < (channelOutputPMF p W y).toReal :=
        ENNReal.toReal_pos hy ((channelOutputPMF p W).apply_ne_top y)
      rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
        ← ENNReal.ofReal_toReal ((channelOutputPMF p W).apply_ne_top y),
        ← ENNReal.ofReal_mul hqy_toReal.le]
      congr 1
      rw [pmfShannonEntropyReal_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsnd : (channelJointPMF p W).toMeasure.snd.real {y} =
          (channelOutputPMF p W y).toReal := by
        rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF,
          Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
      have hjoint : (channelJointPMF p W).toMeasure.real {(x, y)} =
          (p x).toReal * (W x y).toReal := by
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          channelJointPMF_apply, ENNReal.toReal_mul]
      have hback : (backwardChannel p W y x).toReal =
          ((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal := by
        rw [backwardChannel_apply_of_ne_zero hy, ENNReal.toReal_div, ENNReal.toReal_mul]
      rw [hsnd, hjoint, hback, Real.negMulLog]
      by_cases hxy : (p x).toReal * (W x y).toReal = 0
      · simp [hxy]
      · have hqne := hqy_toReal.ne'
        rw [Real.log_div hxy hqne, ← neg_sub, Real.log_div hqne hxy]
        field_simp
  · intro y _
    refine Finset.sum_nonneg fun x _ ↦ ?_
    have hle : (channelJointPMF p W).toMeasure.real {(x, y)} ≤
        (channelJointPMF p W).toMeasure.snd.real {y} := by
      simp only [Measure.real]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      rw [Measure.snd_apply (measurableSet_singleton y)]
      exact measure_mono fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; simp [hz]
    by_cases h0 : (channelJointPMF p W).toMeasure.real {(x, y)} = 0
    · simp [h0]
    · have hpos : 0 < (channelJointPMF p W).toMeasure.real {(x, y)} :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      exact mul_nonneg hpos.le (Real.log_nonneg ((one_le_div hpos).2 hle))

/-- Expected log-likelihood distortion equals the output-averaged cross-entropy
$\mathbb{E}_Y[\mathrm{CE}(W_{X|Y}(\cdot \mid Y) \Vert P_{X|U}(\cdot \mid Y))]$. -/
theorem expectedExtDistortion_logLikelihoodDistortion_eq_crossEntropy [Fintype X] [Fintype U]
    (p : PMF X) (pXU : DiscreteChannel U X) (W : DiscreteChannel X U) :
    expectedExtDistortion p W (logLikelihoodDistortion pXU) =
      ∑ u : U, channelOutputPMF p W u * pmfCrossEntropy (backwardChannel p W u) (pXU u) := by
  rw [expectedExtDistortion_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [pmfCrossEntropy_def, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, channelOutputPMF_mul_backwardChannel, logLikelihoodDistortion_def]

/-- Expected log-likelihood distortion decomposes as
$H(X \mid Y) + \mathbb{E}_Y[D_{\mathrm{KL}}(W_{X|Y}(\cdot \mid Y) \Vert P_{X|U}(\cdot \mid Y))]$
in `[0, ∞]`. -/
theorem expectedExtDistortion_logLikelihoodDistortion_eq_kl [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (p : PMF X) (pXU : DiscreteChannel U X) (W : DiscreteChannel X U) :
    expectedExtDistortion p W (logLikelihoodDistortion pXU) =
      ENNReal.ofReal (condEntropyReal (channelJointPMF p W).toMeasure) +
        ∑ u : U, channelOutputPMF p W u *
          klDiv (backwardChannel p W u).toMeasure (pXU u).toMeasure := by
  rw [expectedExtDistortion_logLikelihoodDistortion_eq_crossEntropy,
    condEntropyReal_channelJointPMF_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, mul_add]

/-- Marginal consistency of a joint latent model `(U, X) ~ P_U ⋉ P_{X|U}` with `X ~ P_X`. -/
def IsConsistentModel (p : PMF X) (pXU : DiscreteChannel U X) (pU : PMF U) : Prop :=
  channelOutputPMF pU pXU = p

lemma isConsistentModel_def (p : PMF X) (pXU : DiscreteChannel U X) (pU : PMF U) :
    IsConsistentModel p pXU pU = (channelOutputPMF pU pXU = p) := by rfl

@[simp]
lemma isConsistentModel_iff [Fintype U] {p : PMF X} {pXU : DiscreteChannel U X}
    {pU : PMF U} :
    IsConsistentModel p pXU pU ↔ ∀ x : X, ∑ u : U, pU u * pXU u x = p x := by
  rw [isConsistentModel_def, PMF.ext_iff]
  simp [channelOutputPMF_apply_fintype]

lemma condEntropyReal_consistent_model [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pU : PMF U) (pXU : DiscreteChannel U X) :
    condEntropyReal ((channelJointPMF pU pXU).map Prod.swap).toMeasure =
      ∑ u : U, (pU u).toReal * pmfShannonEntropyReal (pXU u) := by
  have h1 := shannonEntropyReal_eq_snd_add_condEntropyReal
    ((channelJointPMF pU pXU).map Prod.swap).toMeasure
  have hsnd : ((channelJointPMF pU pXU).map Prod.swap).toMeasure.snd = pU.toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, PMF.map_comp]
    congr 1
    rw [show Prod.snd ∘ Prod.swap = Prod.fst by ext; rfl, map_fst_channelJointPMF]
  have htot : shannonEntropyReal ((channelJointPMF pU pXU).map Prod.swap).toMeasure =
      pmfShannonEntropyReal (channelJointPMF pU pXU) := by
    rw [shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective]
  rw [hsnd, htot, shannonEntropyReal_toMeasure pU, pmfShannonEntropyReal_channelJointPMF] at h1
  linarith

/-- Log-loss rate-distortion function `R_ℓ(D)`, minimizing `I(X; Y)` over channels
`W : DiscreteChannel X X` satisfying `H(X | Y) ≤ D`. -/
def logLossRDF [Fintype X] [MeasurableSpace X] (p : PMF X) (D : ℝ≥0∞) : ℝ≥0∞ :=
  sInf ((fun W ↦ ENNReal.ofReal (channelMutualInfoNat p W)) ''
    {W : DiscreteChannel X X |
      ENNReal.ofReal (condEntropyReal (channelJointPMF p W).toMeasure) ≤ D})

lemma logLossRDF_def [Fintype X] [MeasurableSpace X] (p : PMF X) (D : ℝ≥0∞) :
    logLossRDF p D =
      sInf ((fun W ↦ ENNReal.ofReal (channelMutualInfoNat p W)) ''
        {W : DiscreteChannel X X |
          ENNReal.ofReal (condEntropyReal (channelJointPMF p W).toMeasure) ≤ D}) := by rfl

lemma logLossRDF_le_of_mem [Fintype X] [MeasurableSpace X]
    {p : PMF X} {D : ℝ≥0∞} {W : DiscreteChannel X X}
    (hW : ENNReal.ofReal (condEntropyReal (channelJointPMF p W).toMeasure) ≤ D) :
    logLossRDF p D ≤ ENNReal.ofReal (channelMutualInfoNat p W) :=
  sInf_le ⟨W, hW, rfl⟩

end RLLDFDefs

/-! ### General measure-theoretic / kernel RDF (Section 4 & Gaussian Example 2) -/

section KernelRDF

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Feasible Markov kernels for a real-valued distortion `d : X → Y → ℝ` and threshold `D`. -/
def kernelRdFeasibleReal (μ : Measure X) (d : X → Y → ℝ) (D : ℝ) : Set (Kernel X Y) :=
  {κ | IsMarkovKernel κ ∧ Integrable (fun z : X × Y ↦ d z.1 z.2) (μ ⊗ₘ κ) ∧
    ∫ z : X × Y, d z.1 z.2 ∂(μ ⊗ₘ κ) ≤ D}

lemma kernelRdFeasibleReal_def (μ : Measure X) (d : X → Y → ℝ) (D : ℝ) :
    kernelRdFeasibleReal μ d D =
      {κ | IsMarkovKernel κ ∧ Integrable (fun z : X × Y ↦ d z.1 z.2) (μ ⊗ₘ κ) ∧
        ∫ z : X × Y, d z.1 z.2 ∂(μ ⊗ₘ κ) ≤ D} := by rfl

@[simp]
lemma mem_kernelRdFeasibleReal_iff {μ : Measure X} {d : X → Y → ℝ} {D : ℝ} {κ : Kernel X Y} :
    κ ∈ kernelRdFeasibleReal μ d D ↔
      IsMarkovKernel κ ∧ Integrable (fun z : X × Y ↦ d z.1 z.2) (μ ⊗ₘ κ) ∧
        ∫ z : X × Y, d z.1 z.2 ∂(μ ⊗ₘ κ) ≤ D := by rfl

/-- General kernel rate-distortion function (in nats) for a real-valued distortion `d`. -/
def kernelRateDistortionReal (μ : Measure X) (d : X → Y → ℝ) (D : ℝ) : ℝ≥0∞ :=
  sInf ((fun κ ↦ InformationTheory.mutualInfo (μ ⊗ₘ κ)) '' kernelRdFeasibleReal μ d D)

lemma kernelRateDistortionReal_def (μ : Measure X) (d : X → Y → ℝ) (D : ℝ) :
    kernelRateDistortionReal μ d D =
      sInf ((fun κ ↦ InformationTheory.mutualInfo (μ ⊗ₘ κ)) ''
        kernelRdFeasibleReal μ d D) := by rfl

lemma kernelRateDistortionReal_le_of_mem {μ : Measure X} {d : X → Y → ℝ} {D : ℝ}
    {κ : Kernel X Y} (hκ : κ ∈ kernelRdFeasibleReal μ d D) :
    kernelRateDistortionReal μ d D ≤ InformationTheory.mutualInfo (μ ⊗ₘ κ) :=
  sInf_le ⟨κ, hκ, rfl⟩

lemma le_kernelRateDistortionReal {μ : Measure X} {d : X → Y → ℝ} {D : ℝ} {r : ℝ≥0∞}
    (hr : ∀ κ ∈ kernelRdFeasibleReal μ d D, r ≤ InformationTheory.mutualInfo (μ ⊗ₘ κ)) :
    r ≤ kernelRateDistortionReal μ d D :=
  le_sInf fun _ ⟨κ, hκ, h⟩ ↦ h ▸ hr κ hκ

lemma kernelRateDistortionReal_antitone (μ : Measure X) (d : X → Y → ℝ) :
    Antitone (kernelRateDistortionReal μ d) := by
  intro D₁ D₂ hD
  refine sInf_le_sInf (Set.image_mono fun κ hκ ↦ ?_)
  exact ⟨hκ.1, hκ.2.1, hκ.2.2.trans hD⟩

end KernelRDF

/-! ### Rate-distortion-perception and completely positive matrices (Section 5) -/

section PerceptionAndCP

variable {X : Type*}

/-- Feasible channels for the single-letter rate-distortion-perception problem. -/
def rdpFeasibleChannels [Fintype X] (p : PMF X) (d : X → X → ℝ≥0∞)
    (γ : PMF X → PMF X → ℝ≥0∞) (D Γ : ℝ≥0∞) : Set (DiscreteChannel X X) :=
  {W | expectedExtDistortion p W d ≤ D ∧ γ p (channelOutputPMF p W) ≤ Γ}

lemma rdpFeasibleChannels_def [Fintype X] (p : PMF X) (d : X → X → ℝ≥0∞)
    (γ : PMF X → PMF X → ℝ≥0∞) (D Γ : ℝ≥0∞) :
    rdpFeasibleChannels p d γ D Γ =
      {W | expectedExtDistortion p W d ≤ D ∧ γ p (channelOutputPMF p W) ≤ Γ} := by rfl

@[simp]
lemma mem_rdpFeasibleChannels_iff [Fintype X] {p : PMF X} {d : X → X → ℝ≥0∞}
    {γ : PMF X → PMF X → ℝ≥0∞} {D Γ : ℝ≥0∞} {W : DiscreteChannel X X} :
    W ∈ rdpFeasibleChannels p d γ D Γ ↔
      expectedExtDistortion p W d ≤ D ∧ γ p (channelOutputPMF p W) ≤ Γ := by rfl

lemma rdpFeasibleChannels_zero_eq [Fintype X] (p : PMF X) (d : X → X → ℝ≥0∞)
    {γ : PMF X → PMF X → ℝ≥0∞} (hγ : ∀ P Q, γ P Q = 0 ↔ P = Q) (D : ℝ≥0∞) :
    rdpFeasibleChannels p d γ D 0 =
      {W | expectedExtDistortion p W d ≤ D ∧ channelOutputPMF p W = p} := by
  ext W
  simp [hγ, eq_comm]

/-- Single-letter rate-distortion-perception function $R(D, \Gamma)$ in nats. -/
def rdpFunction [Fintype X] (p : PMF X) (d : X → X → ℝ≥0∞)
    (γ : PMF X → PMF X → ℝ≥0∞) (D Γ : ℝ≥0∞) : ℝ≥0∞ :=
  sInf ((fun W ↦ ENNReal.ofReal (channelMutualInfoNat p W)) ''
    rdpFeasibleChannels p d γ D Γ)

lemma rdpFunction_def [Fintype X] (p : PMF X) (d : X → X → ℝ≥0∞)
    (γ : PMF X → PMF X → ℝ≥0∞) (D Γ : ℝ≥0∞) :
    rdpFunction p d γ D Γ =
      sInf ((fun W ↦ ENNReal.ofReal (channelMutualInfoNat p W)) ''
        rdpFeasibleChannels p d γ D Γ) := by rfl

/-- Perfect-perception rate-distortion function $R(D, 0)$ independent of faithful $\gamma$. -/
def perfectPerceptionRDF [Fintype X] (p : PMF X) (d : X → X → ℝ≥0∞) (D : ℝ≥0∞) : ℝ≥0∞ :=
  sInf ((fun W ↦ ENNReal.ofReal (channelMutualInfoNat p W)) ''
    {W | expectedExtDistortion p W d ≤ D ∧ channelOutputPMF p W = p})

lemma perfectPerceptionRDF_def [Fintype X] (p : PMF X) (d : X → X → ℝ≥0∞) (D : ℝ≥0∞) :
    perfectPerceptionRDF p d D =
      sInf ((fun W ↦ ENNReal.ofReal (channelMutualInfoNat p W)) ''
        {W | expectedExtDistortion p W d ≤ D ∧ channelOutputPMF p W = p}) := by rfl

lemma rdpFunction_zero_eq_perfectPerceptionRDF [Fintype X] (p : PMF X)
    (d : X → X → ℝ≥0∞) {γ : PMF X → PMF X → ℝ≥0∞} (hγ : ∀ P Q, γ P Q = 0 ↔ P = Q)
    (D : ℝ≥0∞) :
    rdpFunction p d γ D 0 = perfectPerceptionRDF p d D := by
  rw [rdpFunction_def, rdpFeasibleChannels_zero_eq p d hγ D, perfectPerceptionRDF_def]

/-- A real square matrix `A : Matrix X X ℝ` is completely positive (CP) if there exist `r ≥ 1`
and an entrywise nonnegative `B : Matrix X (Fin r) ℝ` with `A = B * Bᵀ`. -/
def IsCompletelyPositive (A : Matrix X X ℝ) : Prop :=
  ∃ (r : ℕ), 1 ≤ r ∧ ∃ (B : Matrix X (Fin r) ℝ), (∀ x j, 0 ≤ B x j) ∧ A = B * Bᵀ

lemma isCompletelyPositive_def (A : Matrix X X ℝ) :
    IsCompletelyPositive A =
      (∃ (r : ℕ), 1 ≤ r ∧ ∃ (B : Matrix X (Fin r) ℝ),
        (∀ x j, 0 ≤ B x j) ∧ A = B * Bᵀ) := by rfl

/-- Element-wise exponential matrix $V(x, y) = \exp_H(-\lambda d(x, y))$ for an extended
nonnegative distortion `d : X → X → ℝ≥0∞`, interpreting $\exp(-\infty) = 0$. -/
def expEntryMatrix (d : X → X → ℝ≥0∞) (lam : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ if d x y = ⊤ then 0 else Real.exp (-lam * (d x y).toReal)

lemma expEntryMatrix_def (d : X → X → ℝ≥0∞) (lam : ℝ) :
    expEntryMatrix d lam =
      Matrix.of fun x y ↦ if d x y = ⊤ then 0 else Real.exp (-lam * (d x y).toReal) := by rfl

@[simp]
lemma expEntryMatrix_apply (d : X → X → ℝ≥0∞) (lam : ℝ) (x y : X) :
    expEntryMatrix d lam x y =
      if d x y = ⊤ then 0 else Real.exp (-lam * (d x y).toReal) := by rfl

lemma expEntryMatrix_nonneg (d : X → X → ℝ≥0∞) (lam : ℝ) (x y : X) :
    0 ≤ expEntryMatrix d lam x y := by
  rw [expEntryMatrix_apply]
  split_ifs <;> positivity

lemma expEntryMatrix_ofReal_eq {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) (lam : ℝ) (x y : X) :
    expEntryMatrix (fun a b ↦ ENNReal.ofReal (d a b)) lam x y = Real.exp (-lam * d x y) := by
  simp [expEntryMatrix_apply, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hd x y)]

end PerceptionAndCP

end Papers.arxiv_2601_16461
