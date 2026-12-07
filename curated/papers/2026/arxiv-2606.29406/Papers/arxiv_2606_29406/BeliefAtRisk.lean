module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Francis Dixon, "Adaptive AI
   Delegation under Uncertainty: A Bayesian Governance Policy for Sequential Decision
   Authority", arXiv:2606.29406 (v1), https://arxiv.org/abs/2606.29406. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2606_29406.Defs

/-!
# Belief-at-Risk Governance Diagnostics, Bounds, and Monotonicity

Formalization of Section 7 (`sections/07_bar.tex`) of Matthew Francis Dixon,
*"Adaptive AI Delegation under Uncertainty: A Bayesian Governance Policy for Sequential Decision
Authority"* (`arXiv:2606.29406v1`).

Belief-at-Risk (`BaR_t`) summarizes posterior uncertainty `H_t`, belief instability `D_t`, and
expected downside consequence `C_t` into a single governance risk diagnostic `H_t (1 + D_t) C_t`.

## Main declarations

- `Papers.arxiv_2606_29406.normalizedEntropy`,
  `Papers.arxiv_2606_29406.normalizedEntropy_eq_pmfShannonEntropyReal`,
  `Papers.arxiv_2606_29406.normalizedEntropy_mem_Icc`,
  `Papers.arxiv_2606_29406.normalizedEntropy_eq_zero_iff`,
  `Papers.arxiv_2606_29406.normalizedEntropy_eq_one_iff`: normalized posterior Shannon entropy,
  `[0, 1]` range bounds for `2 ≤ Fintype.card X`, concentration at `Pi.single i 1`, maximal
  dispersion at the uniform distribution, continuity, and Borel measurability.
- `Papers.arxiv_2606_29406.beliefInstability`,
  `Papers.arxiv_2606_29406.ofReal_beliefInstability_eq_klDiv`,
  `Papers.arxiv_2606_29406.beliefInstability_eq_zero_iff`,
  `Papers.arxiv_2606_29406.expectedConsequence`: discrete KL fragility diagnostic bridged to
  `InformationTheory.klDiv` on `PMF.toMeasure`, strict definiteness, and expected consequence.
- `Papers.arxiv_2606_29406.barFormula`, `Papers.arxiv_2606_29406.beliefAtRisk`,
  `Papers.arxiv_2606_29406.beliefAtRisk_nonneg`, `Papers.arxiv_2606_29406.beliefAtRisk_self`,
  `Papers.arxiv_2606_29406.beliefAtRisk_single`, `Papers.arxiv_2606_29406.barFormula_mono`,
  `Papers.arxiv_2606_29406.measurable_beliefAtRisk`: integrated Belief-at-Risk measure,
  nonnegativity, stationary and concentrated reductions, monotonicity, and joint measurability.

## Source correspondence

- `sections/07_bar.tex:6-13`: `normalizedEntropy`,
  `normalizedEntropy_eq_sum_negMulLog`, `normalizedEntropy_eq_pmfShannonEntropyReal`,
  `normalizedEntropy_nonneg`, `normalizedEntropy_le_one`, `normalizedEntropy_mem_Icc`,
  `normalizedEntropy_eq_zero_iff`, `normalizedEntropy_eq_one_iff`,
  `continuous_normalizedEntropy`, `measurable_normalizedEntropy`.
- `sections/07_bar.tex:15-18`: `beliefInstability`, `beliefInstability_self`,
  `beliefInstability_eq_sum`, `beliefInstability_nonneg`, `ofReal_beliefInstability_eq_klDiv`,
  `beliefInstability_eq_zero_iff`, `measurable_beliefInstability`, `expectedConsequence`,
  `expectedConsequence_nonneg`, `le_expectedConsequence`, `expectedConsequence_le`,
  `continuous_expectedConsequence`, `measurable_expectedConsequence`.
- `sections/07_bar.tex:19-29`: `barFormula`, `beliefAtRisk`,
  `beliefAtRisk_eq_barFormula`, `beliefAtRisk_nonneg`, `beliefAtRisk_le`, `beliefAtRisk_self`,
  `beliefAtRisk_single`, `barFormula_mono_H`, `barFormula_mono_D`, `barFormula_mono_C`,
  `barFormula_mono`, `barFormula_strictMono_H`, `barFormula_strictMono_D`,
  `barFormula_strictMono_C`, `beliefAtRisk_mono_loss`, `measurable_beliefAtRisk`,
  `exists_fin_two_strict_beliefAtRisk_perturbation`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29406

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

private lemma continuous_sum_univ {X α : Type*} [Fintype X] [TopologicalSpace α]
    {f : X → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun a ↦ ∑ i : X, f i a) := by
  classical
  refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun i s hi ih ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact (hf i).add ih

/-! ### Uncertainty Diagnostic: Normalized Posterior Entropy -/

section NormalizedEntropy

variable {X : Type*} [Fintype X]

private lemma log_card_pos (hK : 2 ≤ Fintype.card X) : 0 < Real.log (Fintype.card X) :=
  Real.log_pos (by exact_mod_cast hK)

/-- Posterior uncertainty diagnostic given by normalized Shannon entropy
`H_t = -(∑ i, b_t(i) log b_t(i)) / log K` (`\label{eq:entropy}`, `sections/07_bar.tex:8-13`). -/
def normalizedEntropy (b : X → ℝ) : ℝ :=
  -(∑ i : X, b i * Real.log (b i)) / Real.log (Fintype.card X)

lemma normalizedEntropy_def (b : X → ℝ) :
    normalizedEntropy b = -(∑ i : X, b i * Real.log (b i)) / Real.log (Fintype.card X) := by
  rfl

/-- Representation of `normalizedEntropy` in terms of `Real.negMulLog` (`x ↦ -x * log x`). -/
theorem normalizedEntropy_eq_sum_negMulLog (b : X → ℝ) :
    normalizedEntropy b = (∑ i : X, Real.negMulLog (b i)) / Real.log (Fintype.card X) := by
  rw [normalizedEntropy_def, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.negMulLog_eq_neg]

/-- For a discrete probability distribution `hb : IsProbDist b`, `normalizedEntropy b` equals
`InformationTheory.pmfShannonEntropyReal hb.toPMF` divided by `Real.log (Fintype.card X)`. -/
theorem normalizedEntropy_eq_pmfShannonEntropyReal {b : X → ℝ} (hb : IsProbDist b) :
    normalizedEntropy b =
      InformationTheory.pmfShannonEntropyReal hb.toPMF / Real.log (Fintype.card X) := by
  rw [normalizedEntropy_eq_sum_negMulLog, InformationTheory.pmfShannonEntropyReal_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hb.toReal_toPMF_apply]

/-- Normalized posterior entropy is nonnegative on `IsProbDist` whenever `2 ≤ Fintype.card X`. -/
theorem normalizedEntropy_nonneg (hK : 2 ≤ Fintype.card X) {b : X → ℝ} (hb : IsProbDist b) :
    0 ≤ normalizedEntropy b := by
  rw [normalizedEntropy_eq_pmfShannonEntropyReal hb]
  exact div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg hb.toPMF) (log_card_pos hK).le

/-- Normalized posterior entropy is at most `1` on `IsProbDist` whenever `2 ≤ Fintype.card X`. -/
theorem normalizedEntropy_le_one (hK : 2 ≤ Fintype.card X) {b : X → ℝ} (hb : IsProbDist b) :
    normalizedEntropy b ≤ 1 := by
  rw [normalizedEntropy_eq_pmfShannonEntropyReal hb, div_le_one (log_card_pos hK)]
  exact InformationTheory.pmfShannonEntropyReal_le_log_card hb.toPMF

/-- Normalized posterior entropy lies in `[0, 1]` on `IsProbDist` whenever `2 ≤ Fintype.card X`. -/
theorem normalizedEntropy_mem_Icc (hK : 2 ≤ Fintype.card X) {b : X → ℝ} (hb : IsProbDist b) :
    normalizedEntropy b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨normalizedEntropy_nonneg hK hb, normalizedEntropy_le_one hK hb⟩

/-- Concentration characterization (`sections/07_bar.tex:13`): for `2 ≤ Fintype.card X` and
`hb : IsProbDist b`, `normalizedEntropy b = 0` iff `b = Pi.single i 1` for some state `i`. -/
theorem normalizedEntropy_eq_zero_iff [DecidableEq X] (hK : 2 ≤ Fintype.card X) {b : X → ℝ}
    (hb : IsProbDist b) :
    normalizedEntropy b = 0 ↔ ∃ i : X, b = Pi.single i 1 := by
  rw [normalizedEntropy_eq_pmfShannonEntropyReal hb, div_eq_zero_iff,
    or_iff_left (log_card_pos hK).ne', InformationTheory.pmfShannonEntropyReal_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j ↦ ?_⟩
    rw [← hb.toReal_toPMF_apply j, hi, PMF.pure_apply]
    rcases eq_or_ne j i with rfl | hne <;> simp [*]
  · rintro ⟨i, rfl⟩
    refine ⟨i, PMF.ext fun j ↦ ?_⟩
    rw [hb.toPMF_apply, PMF.pure_apply]
    rcases eq_or_ne j i with rfl | hne <;> simp [*]

/-- Maximal-dispersion characterization (`sections/07_bar.tex:13`): for `2 ≤ Fintype.card X` and
`hb : IsProbDist b`, `normalizedEntropy b = 1` iff `b` is uniform across all latent regimes. -/
theorem normalizedEntropy_eq_one_iff (hK : 2 ≤ Fintype.card X) {b : X → ℝ} (hb : IsProbDist b) :
    normalizedEntropy b = 1 ↔ ∀ i : X, b i = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hb.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card X := by
    have : 0 < Fintype.card X := by omega
    exact_mod_cast this
  rw [normalizedEntropy_eq_pmfShannonEntropyReal hb, div_eq_one_iff_eq (log_card_pos hK).ne',
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ PMF.ext fun i ↦ ?_⟩
  · rw [← hb.toReal_toPMF_apply i, h, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  · rw [hb.toPMF_apply, h i, PMF.uniformFintype_apply, ENNReal.ofReal_inv_of_pos hcard_pos,
      ENNReal.ofReal_natCast]

/-- Continuity of `normalizedEntropy` on `X → ℝ`. -/
theorem continuous_normalizedEntropy : Continuous (normalizedEntropy (X := X)) := by
  rw [show (normalizedEntropy (X := X)) =
    fun b : X → ℝ ↦ (∑ i : X, Real.negMulLog (b i)) / Real.log (Fintype.card X) from
      funext normalizedEntropy_eq_sum_negMulLog]
  exact (continuous_sum_univ fun i ↦ Real.continuous_negMulLog.comp (continuous_apply i)).div_const
    _

/-- Borel measurability of `normalizedEntropy` on `X → ℝ`. -/
theorem measurable_normalizedEntropy : Measurable (normalizedEntropy (X := X)) := by
  rw [show (normalizedEntropy (X := X)) =
    fun b : X → ℝ ↦ (∑ i : X, Real.negMulLog (b i)) / Real.log (Fintype.card X) from
      funext normalizedEntropy_eq_sum_negMulLog]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    Real.continuous_negMulLog.measurable.comp (measurable_pi_apply i)).div_const _

end NormalizedEntropy

/-! ### Fragility Assessment: Belief Instability and Expected Consequence -/

section FragilityAndConsequence

variable {X : Type*} [Fintype X]

/-- Belief instability diagnostic `D_t = D_{KL}(b_t ‖ b_{t-1})` measuring abrupt shifts between
successive posterior beliefs (`sections/07_bar.tex:15-17`). -/
def beliefInstability (b bPrev : X → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv b bPrev

lemma beliefInstability_def (b bPrev : X → ℝ) :
    beliefInstability b bPrev = InformationTheory.discreteKLDiv b bPrev := by
  rfl

/-- Belief instability vanishes when the posterior belief is unchanged (`b = bPrev`). -/
@[simp]
theorem beliefInstability_self (b : X → ℝ) : beliefInstability b b = 0 := by
  simp [beliefInstability_def]

/-- Unfiltered finite-sum representation `D_t = ∑ i, b_t(i) log(b_t(i) / b_{t-1}(i))`. -/
theorem beliefInstability_eq_sum (b bPrev : X → ℝ) :
    beliefInstability b bPrev = ∑ i : X, b i * Real.log (b i / bPrev i) :=
  InformationTheory.discreteKLDiv_eq_sum b bPrev

/-- Gibbs' nonnegativity `0 ≤ D_{KL}(b ‖ bPrev)` on probability distributions under support
domination. -/
theorem beliefInstability_nonneg {b bPrev : X → ℝ} (hb : IsProbDist b)
    (hbPrev : IsProbDist bPrev) (hsupp : ∀ i, bPrev i = 0 → b i = 0) :
    0 ≤ beliefInstability b bPrev :=
  InformationTheory.discreteKLDiv_nonneg hb.nonneg hbPrev.nonneg hb.sum_eq_one
    hbPrev.sum_eq_one hsupp

/-- Measure-theoretic agreement: under support domination, `ENNReal.ofReal` of
`beliefInstability b bPrev` equals Mathlib's `InformationTheory.klDiv` between
`hb.toPMF.toMeasure` and `hbPrev.toPMF.toMeasure`. -/
theorem ofReal_beliefInstability_eq_klDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    {b bPrev : X → ℝ} (hb : IsProbDist b) (hbPrev : IsProbDist bPrev)
    (hsupp : ∀ i, bPrev i = 0 → b i = 0) :
    ENNReal.ofReal (beliefInstability b bPrev) =
      InformationTheory.klDiv hb.toPMF.toMeasure hbPrev.toPMF.toMeasure := by
  let p := hb.toPMF
  let q := hbPrev.toPMF
  have hsub : p.support ⊆ q.support := by
    intro i hi
    rw [PMF.mem_support_iff] at hi ⊢
    intro hqi
    apply hi
    have hbi0 : bPrev i = 0 := by
      have htr := hbPrev.toReal_toPMF_apply i
      rw [hqi, ENNReal.toReal_zero] at htr
      exact htr.symm
    rw [hb.toPMF_apply, hsupp i hbi0, ENNReal.ofReal_zero]
  have hcross_real :
      (∑ i : X, -(p i).toReal * Real.log (q i).toReal) =
        InformationTheory.pmfShannonEntropyReal p + beliefInstability b bPrev := by
    rw [InformationTheory.pmfShannonEntropyReal_def, beliefInstability_eq_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb.toReal_toPMF_apply, hbPrev.toReal_toPMF_apply, Real.negMulLog_def]
    by_cases hbi : b i = 0
    · simp [hbi]
    · rw [Real.log_div hbi (mt (hsupp i) hbi)]
      ring
  have hcross : InformationTheory.pmfCrossEntropy p q =
      InformationTheory.pmfShannonEntropy p + ENNReal.ofReal (beliefInstability b bPrev) := by
    rw [InformationTheory.pmfCrossEntropy_fintype hsub, hcross_real,
      ENNReal.ofReal_add (InformationTheory.pmfShannonEntropyReal_nonneg p)
        (beliefInstability_nonneg hb hbPrev hsupp),
      ← InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  have hdecomp := InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p q
  rw [hcross] at hdecomp
  have hfin : InformationTheory.pmfShannonEntropy p ≠ ∞ :=
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top
  exact (ENNReal.add_right_inj hfin).mp hdecomp

/-- Strict definiteness of belief instability: under support domination on `IsProbDist`,
`beliefInstability b bPrev = 0` holds if and only if `b = bPrev`. -/
theorem beliefInstability_eq_zero_iff {b bPrev : X → ℝ} (hb : IsProbDist b)
    (hbPrev : IsProbDist bPrev) (hsupp : ∀ i, bPrev i = 0 → b i = 0) :
    beliefInstability b bPrev = 0 ↔ b = bPrev := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ beliefInstability_self b⟩
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hkl : InformationTheory.klDiv hb.toPMF.toMeasure hbPrev.toPMF.toMeasure = 0 := by
    rw [← ofReal_beliefInstability_eq_klDiv hb hbPrev hsupp, h0, ENNReal.ofReal_zero]
  have hpmf : hb.toPMF = hbPrev.toPMF :=
    PMF.toMeasure_inj.mp (InformationTheory.klDiv_eq_zero_iff.mp hkl)
  ext i
  rw [← hb.toReal_toPMF_apply i, ← hbPrev.toReal_toPMF_apply i, hpmf]

/-- Joint Borel measurability of `(b, bPrev) ↦ beliefInstability b bPrev` on `(X → ℝ) × (X → ℝ)`. -/
theorem measurable_beliefInstability :
    Measurable (fun p : (X → ℝ) × (X → ℝ) ↦ beliefInstability p.1 p.2) := by
  rw [show (fun p : (X → ℝ) × (X → ℝ) ↦ beliefInstability p.1 p.2) =
    fun p : (X → ℝ) × (X → ℝ) ↦ ∑ i : X, p.1 i * Real.log (p.1 i / p.2 i) from
      funext fun p ↦ beliefInstability_eq_sum p.1 p.2]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hp1 : Measurable (fun p : (X → ℝ) × (X → ℝ) ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hp2 : Measurable (fun p : (X → ℝ) × (X → ℝ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hp1.mul (Real.measurable_log.comp (hp1.div hp2))

/-- Expected organizational downside consequence `C_t = ∑ i, b_t(i) L_i`
(`sections/07_bar.tex:17-18`). -/
def expectedConsequence (L b : X → ℝ) : ℝ :=
  ∑ i : X, b i * L i

lemma expectedConsequence_def (L b : X → ℝ) :
    expectedConsequence L b = ∑ i : X, b i * L i := by
  rfl

/-- At a concentrated posterior `Pi.single i 1`, expected consequence equals `L i`. -/
@[simp]
theorem expectedConsequence_pi_single [DecidableEq X] (L : X → ℝ) (i : X) :
    expectedConsequence L (Pi.single i 1) = L i := by
  rw [expectedConsequence_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Continuity of `b ↦ expectedConsequence L b` on `X → ℝ`. -/
theorem continuous_expectedConsequence (L : X → ℝ) : Continuous (expectedConsequence L) := by
  rw [show expectedConsequence L = fun b : X → ℝ ↦ ∑ i : X, b i * L i from rfl]
  exact continuous_sum_univ fun i ↦ (continuous_apply i).mul continuous_const

/-- Borel measurability of `b ↦ expectedConsequence L b` on `X → ℝ`. -/
theorem measurable_expectedConsequence (L : X → ℝ) : Measurable (expectedConsequence L) := by
  rw [show expectedConsequence L = fun b : X → ℝ ↦ ∑ i : X, b i * L i from rfl]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).mul measurable_const

/-- Expected consequence is nonnegative whenever state losses and belief weights are nonnegative. -/
theorem expectedConsequence_nonneg {L b : X → ℝ} (hL : ∀ i, 0 ≤ L i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ expectedConsequence L b :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (hL i)

/-- Lower bound: if `m ≤ L i` for every state `i` and `hb : IsProbDist b`, then
`m ≤ expectedConsequence L b`. -/
theorem le_expectedConsequence {L b : X → ℝ} {m : ℝ} (hm : ∀ i, m ≤ L i) (hb : IsProbDist b) :
    m ≤ expectedConsequence L b := by
  calc
    m = (∑ i : X, b i) * m := by rw [hb.sum_eq_one, one_mul]
    _ = ∑ i : X, b i * m := Finset.sum_mul Finset.univ b m
    _ ≤ ∑ i : X, b i * L i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i) (hb.nonneg i)

/-- Upper bound: if `L i ≤ M` for every state `i` and `hb : IsProbDist b`, then
`expectedConsequence L b ≤ M`. -/
theorem expectedConsequence_le {L b : X → ℝ} {M : ℝ} (hM : ∀ i, L i ≤ M) (hb : IsProbDist b) :
    expectedConsequence L b ≤ M := by
  calc
    expectedConsequence L b = ∑ i : X, b i * L i := rfl
    _ ≤ ∑ i : X, b i * M :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hM i) (hb.nonneg i)
    _ = (∑ i : X, b i) * M := (Finset.sum_mul Finset.univ b M).symm
    _ = M := by rw [hb.sum_eq_one, one_mul]

/-- Interval enclosure for `expectedConsequence` on `IsProbDist`. -/
theorem expectedConsequence_mem_Icc {L b : X → ℝ} {m M : ℝ}
    (hL : ∀ i, L i ∈ Set.Icc m M) (hb : IsProbDist b) :
    expectedConsequence L b ∈ Set.Icc m M :=
  ⟨le_expectedConsequence (fun i ↦ (hL i).1) hb, expectedConsequence_le (fun i ↦ (hL i).2) hb⟩

end FragilityAndConsequence

/-! ### Integrated Governance Measure: Belief-at-Risk (`BaR`) -/

section IntegratedBeliefAtRisk

/-- Componentwise Belief-at-Risk formula `(H, D, C) ↦ H * (1 + D) * C`. -/
def barFormula (H D C : ℝ) : ℝ :=
  H * (1 + D) * C

lemma barFormula_def (H D C : ℝ) : barFormula H D C = H * (1 + D) * C := by
  rfl

/-- Monotonicity of `barFormula` in uncertainty `H` when `0 ≤ D` and `0 ≤ C`. -/
theorem barFormula_mono_H {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) :
    Monotone (fun H ↦ barFormula H D C) := fun _ _ hH ↦
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (by linarith)) hC

/-- Monotonicity of `barFormula` in belief instability `D` when `0 ≤ H` and `0 ≤ C`. -/
theorem barFormula_mono_D {H C : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) :
    Monotone (fun D ↦ barFormula H D C) := fun _ _ hD ↦
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hH) hC

/-- Monotonicity of `barFormula` in expected consequence `C` when `0 ≤ H` and `0 ≤ D`. -/
theorem barFormula_mono_C {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) :
    Monotone (fun C ↦ barFormula H D C) := fun _ _ hC ↦
  mul_le_mul_of_nonneg_left hC (mul_nonneg hH (by linarith))

/-- Joint monotonicity of `barFormula` across `(H, D, C)` on the nonnegative orthant. -/
theorem barFormula_mono {H₁ H₂ D₁ D₂ C₁ C₂ : ℝ}
    (hH₀ : 0 ≤ H₁) (hD₀ : 0 ≤ D₁) (hC₀ : 0 ≤ C₁)
    (hH : H₁ ≤ H₂) (hD : D₁ ≤ D₂) (hC : C₁ ≤ C₂) :
    barFormula H₁ D₁ C₁ ≤ barFormula H₂ D₂ C₂ :=
  (barFormula_mono_H hD₀ hC₀ hH).trans
    ((barFormula_mono_D (hH₀.trans hH) hC₀ hD).trans
      (barFormula_mono_C (hH₀.trans hH) (hD₀.trans hD) hC))

/-- Strict monotonicity of `barFormula` in uncertainty `H` when `0 ≤ D` and `0 < C`. -/
theorem barFormula_strictMono_H {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C) :
    StrictMono (fun H ↦ barFormula H D C) := fun _ _ hH ↦
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hH (by linarith)) hC

/-- Strict monotonicity of `barFormula` in instability `D` when `0 < H` and `0 < C`. -/
theorem barFormula_strictMono_D {H C : ℝ} (hH : 0 < H) (hC : 0 < C) :
    StrictMono (fun D ↦ barFormula H D C) := fun _ _ hD ↦
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hH) hC

/-- Strict monotonicity of `barFormula` in consequence `C` when `0 < H` and `0 ≤ D`. -/
theorem barFormula_strictMono_C {H D : ℝ} (hH : 0 < H) (hD : 0 ≤ D) :
    StrictMono (fun C ↦ barFormula H D C) := fun _ _ hC ↦
  mul_lt_mul_of_pos_left hC (mul_pos hH (by linarith))

variable {X : Type*} [Fintype X]

/-- Integrated Belief-at-Risk governance diagnostic
`BaR_t = H_t * (1 + D_t) * C_t` (`\label{eq:bar}`, `sections/07_bar.tex:21-26`). -/
def beliefAtRisk (L b bPrev : X → ℝ) : ℝ :=
  normalizedEntropy b * (1 + beliefInstability b bPrev) * expectedConsequence L b

lemma beliefAtRisk_def (L b bPrev : X → ℝ) :
    beliefAtRisk L b bPrev =
      normalizedEntropy b * (1 + beliefInstability b bPrev) * expectedConsequence L b := by
  rfl

/-- `beliefAtRisk` evaluates `barFormula` on `(normalizedEntropy, beliefInstability,
expectedConsequence)`. -/
theorem beliefAtRisk_eq_barFormula (L b bPrev : X → ℝ) :
    beliefAtRisk L b bPrev =
      barFormula (normalizedEntropy b) (beliefInstability b bPrev) (expectedConsequence L b) := by
  rfl

/-- Nonnegativity of `beliefAtRisk` for `2 ≤ Fintype.card X`, valid probability distributions
`hb`, `hbPrev` satisfying support domination, and nonnegative state losses `L`. -/
theorem beliefAtRisk_nonneg (hK : 2 ≤ Fintype.card X) {L b bPrev : X → ℝ}
    (hb : IsProbDist b) (hbPrev : IsProbDist bPrev)
    (hsupp : ∀ i, bPrev i = 0 → b i = 0) (hL : ∀ i, 0 ≤ L i) :
    0 ≤ beliefAtRisk L b bPrev :=
  mul_nonneg
    (mul_nonneg (normalizedEntropy_nonneg hK hb)
      (by linarith [beliefInstability_nonneg hb hbPrev hsupp]))
    (expectedConsequence_nonneg hL hb.nonneg)

/-- Upper bound `beliefAtRisk L b bPrev ≤ (1 + beliefInstability b bPrev) * M` when state losses
are nonnegative and bounded above by `M`. -/
theorem beliefAtRisk_le (hK : 2 ≤ Fintype.card X) {L b bPrev : X → ℝ} {M : ℝ}
    (hb : IsProbDist b) (hbPrev : IsProbDist bPrev)
    (hsupp : ∀ i, bPrev i = 0 → b i = 0) (hL₀ : ∀ i, 0 ≤ L i) (hLM : ∀ i, L i ≤ M) :
    beliefAtRisk L b bPrev ≤ (1 + beliefInstability b bPrev) * M := by
  have htop := barFormula_mono (normalizedEntropy_nonneg hK hb)
    (beliefInstability_nonneg hb hbPrev hsupp) (expectedConsequence_nonneg hL₀ hb.nonneg)
    (normalizedEntropy_le_one hK hb) le_rfl (expectedConsequence_le hLM hb)
  simpa [beliefAtRisk_eq_barFormula, barFormula_def] using htop

/-- Stationary-belief reduction: when posterior beliefs do not shift (`b = bPrev`),
`beliefAtRisk` reduces to `normalizedEntropy b * expectedConsequence L b`. -/
@[simp]
theorem beliefAtRisk_self (L b : X → ℝ) :
    beliefAtRisk L b b = normalizedEntropy b * expectedConsequence L b := by
  simp [beliefAtRisk_def]

/-- Concentrated-belief vanishing: at a concentrated posterior `Pi.single i 1`, posterior entropy
vanishes and hence `beliefAtRisk L (Pi.single i 1) bPrev = 0`. -/
theorem beliefAtRisk_single [DecidableEq X] (hK : 2 ≤ Fintype.card X) (L : X → ℝ) (i : X)
    (bPrev : X → ℝ) :
    beliefAtRisk L (Pi.single i 1) bPrev = 0 := by
  have hH : normalizedEntropy (Pi.single i (1 : ℝ)) = 0 :=
    (normalizedEntropy_eq_zero_iff hK (isProbDist_pi_single i)).mpr ⟨i, rfl⟩
  rw [beliefAtRisk_def, hH, zero_mul, zero_mul]

/-- Pointwise higher state-contingent losses increase `beliefAtRisk`. -/
theorem beliefAtRisk_mono_loss (hK : 2 ≤ Fintype.card X) {L₁ L₂ b bPrev : X → ℝ}
    (hb : IsProbDist b) (hbPrev : IsProbDist bPrev)
    (hsupp : ∀ i, bPrev i = 0 → b i = 0) (hL : ∀ i, L₁ i ≤ L₂ i) :
    beliefAtRisk L₁ b bPrev ≤ beliefAtRisk L₂ b bPrev :=
  barFormula_mono_C (normalizedEntropy_nonneg hK hb) (beliefInstability_nonneg hb hbPrev hsupp)
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hL i) (hb.nonneg i))

/-- Joint Borel measurability of `(b, bPrev) ↦ beliefAtRisk L b bPrev` on `(X → ℝ) × (X → ℝ)`. -/
theorem measurable_beliefAtRisk (L : X → ℝ) :
    Measurable (fun p : (X → ℝ) × (X → ℝ) ↦ beliefAtRisk L p.1 p.2) :=
  ((measurable_normalizedEntropy.comp measurable_fst).mul
    (measurable_const.add measurable_beliefInstability)).mul
    ((measurable_expectedConsequence L).comp measurable_fst)

/-- Controlled-perturbation strictness witness on two latent regimes (`sections/07_bar.tex:4-5` and
`sections/07_bar.tex:28-29`): there exist a nonnegative loss profile `L : Fin 2 → ℝ` and genuine
probability distributions `bConc`, `bUnif`, `bPrev` (`IsProbDist`) such that `BaR` vanishes at the
concentrated belief `bConc`, is strictly positive at the diffuse stationary belief `(bUnif, bUnif)`,
and increases strictly under an abrupt belief shift `(bUnif, bPrev)`. -/
theorem exists_fin_two_strict_beliefAtRisk_perturbation :
    ∃ (L bConc bUnif bPrev : Fin 2 → ℝ),
      (∀ i, 0 ≤ L i) ∧
      IsProbDist bConc ∧ IsProbDist bUnif ∧ IsProbDist bPrev ∧
      beliefAtRisk L bConc bPrev = 0 ∧
      0 < beliefAtRisk L bUnif bUnif ∧
      beliefAtRisk L bUnif bUnif < beliefAtRisk L bUnif bPrev := by
  let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let bConc : Fin 2 → ℝ := Pi.single 0 1
  let bUnif : Fin 2 → ℝ := binaryPrior (1 / 2)
  let bPrev : Fin 2 → ℝ := binaryPrior (1 / 4)
  have hK : 2 ≤ Fintype.card (Fin 2) := by decide
  have hL : ∀ i, 0 ≤ L i := fun i ↦ by fin_cases i <;> norm_num [L]
  have hbConc : IsProbDist bConc := isProbDist_pi_single 0
  have hbUnif : IsProbDist bUnif := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hbPrev : IsProbDist bPrev := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hH_one : normalizedEntropy bUnif = 1 := by
    rw [normalizedEntropy_eq_one_iff hK hbUnif]
    intro i; fin_cases i <;> norm_num [bUnif]
  have hC_one : expectedConsequence L bUnif = 1 := by
    rw [expectedConsequence_def, Fin.sum_univ_two]; norm_num [bUnif, L]
  have hsupp : ∀ i, bPrev i = 0 → bUnif i = 0 := by
    intro i hi; exfalso; fin_cases i <;> norm_num [bPrev] at hi
  have hne : bUnif ≠ bPrev := by
    intro h; have h0 := congr_fun h 0; norm_num [bUnif, bPrev] at h0
  have hD_pos : 0 < beliefInstability bUnif bPrev :=
    lt_of_le_of_ne (beliefInstability_nonneg hbUnif hbPrev hsupp)
      (Ne.symm (mt (beliefInstability_eq_zero_iff hbUnif hbPrev hsupp).mp hne))
  refine ⟨L, bConc, bUnif, bPrev, hL, hbConc, hbUnif, hbPrev,
    beliefAtRisk_single hK L 0 bPrev, ?_, ?_⟩
  · rw [beliefAtRisk_self, hH_one, hC_one, mul_one]; exact zero_lt_one
  · rw [beliefAtRisk_eq_barFormula, beliefAtRisk_eq_barFormula, beliefInstability_self]
    exact barFormula_strictMono_D (by linarith) (by linarith) hD_pos

end IntegratedBeliefAtRisk

end Papers.arxiv_2606_29406

end
