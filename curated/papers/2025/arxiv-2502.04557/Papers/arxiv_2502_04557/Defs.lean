module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyu Zhong, Noel Teku, Ravi Tandon,
   "Speeding up Speculative Decoding via Sequential Approximate Verification", arXiv:2502.04557
   (v1), https://arxiv.org/abs/2502.04557v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SPRINTER and Speculative Decoding Core Definitions

Core probabilistic carriers and operational sampling definitions for Sequential Approximate
Verification (*SPRINTER*) and standard Speculative Decoding (*SD*) on arbitrary token vocabularies
`X` equipped with target and draft probability mass functions `p q : PMF X`.

## Main declarations

- `Papers.arxiv_2502_04557.IsAcceptableToken`, `acceptableSet`, `rejectedSet`,
  `IsRatioThresholdAcceptable`, `idealVerifier`: token acceptability criteria `q x ≤ p x` and
  generalized training-ratio threshold `q x ≤ λ p x`, together with the ideal binary verifier.
- `Papers.arxiv_2502_04557.residualPMF`: normalized positive-residual resampling distribution
  `norm(max(0, p(x) - q(x)))`.
- `Papers.arxiv_2502_04557.sprinterOutcomePMF`, `sprinterPMF`, `sprinterAcceptanceRate`:
  operational two-stage single-token *SPRINTER* sampling law (recording both draft-token acceptance
  and emitted token), its emitted-token marginal, and its draft-token acceptance probability.
- `Papers.arxiv_2502_04557.speculativeOutcomePMF`, `speculativePMF`, `speculativeAcceptanceRate`:
  standard Speculative Decoding specialization (`η_FP = 0`, `η_TP = 0`).
- `Papers.arxiv_2502_04557.unacceptableRunPMF`, `sprinterTokensPMF`, `expectedSprinterTokens`,
  `expectedDelayedTokens`, `sprinterStoppingTime`, `expectedSprinterStoppingTime`, `sdFlops`,
  `sprinterFlops`: sequential i.i.d. verifier run-length distribution over `r` acceptable draft
  tokens followed by unacceptable draft tokens, expected generated token count, pipelined stopping
  time, and per-round FLOPs cost models.

## Source correspondence

In `EsFoMo_version.tex` (`arXiv:2502.04557v1`):
- Section 2: `residualPMF`, `speculativeOutcomePMF`,
  `speculativePMF`, `speculativeAcceptanceRate`.
- Section 3 and
  Appendix A.5: `IsAcceptableToken`, `acceptableSet`, `rejectedSet`,
  `IsRatioThresholdAcceptable`, `idealVerifier`, `thresholdAccepts`, `sprinterOutcomePMF`,
  `sprinterPMF`, `sprinterAcceptanceRate`.
- Section 3.1 (`\label{sec:theory}`, Eqs. 355–356) and Appendix A.7:
  `unacceptableRunPMF`, `sprinterTokensPMF`, `expectedSprinterTokens`, `expectedDelayedTokens`,
  `sprinterStoppingTime`, `expectedSprinterStoppingTime`, `sdFlops`, `sprinterFlops`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04557

/-! ### Token acceptability, ratio thresholds, and verifier decisions -/

section Acceptability
variable {X : Type*}

/-- A token `x` is acceptable with respect to target distribution `p` and draft distribution `q`
when `q x ≤ p x` (equivalently `q(x) / p(x) ≤ 1` whenever `p(x) > 0`). -/
def IsAcceptableToken (p q : PMF X) (x : X) : Prop :=
  q x ≤ p x

lemma isAcceptableToken_def (p q : PMF X) (x : X) :
    IsAcceptableToken p q x = (q x ≤ p x) := by rfl

@[simp]
lemma isAcceptableToken_iff {p q : PMF X} {x : X} :
    IsAcceptableToken p q x ↔ q x ≤ p x := by rfl

lemma not_isAcceptableToken_iff {p q : PMF X} {x : X} :
    ¬ IsAcceptableToken p q x ↔ p x < q x := by
  rw [isAcceptableToken_iff, not_le]

lemma isAcceptableToken_iff_toReal {p q : PMF X} {x : X} :
    IsAcceptableToken p q x ↔ (q x).toReal ≤ (p x).toReal := by
  rw [isAcceptableToken_iff, ENNReal.toReal_le_toReal (q.apply_ne_top x) (p.apply_ne_top x)]

lemma not_isAcceptableToken_iff_toReal {p q : PMF X} {x : X} :
    ¬ IsAcceptableToken p q x ↔ (p x).toReal < (q x).toReal := by
  rw [isAcceptableToken_iff_toReal, not_le]

/-- When `p x ≠ 0`, `IsAcceptableToken p q x` is equivalent to `(q x).toReal / (p x).toReal ≤ 1`. -/
theorem isAcceptableToken_iff_div_le_one {p q : PMF X} {x : X} (hp : p x ≠ 0) :
    IsAcceptableToken p q x ↔ (q x).toReal / (p x).toReal ≤ 1 := by
  have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hp (p.apply_ne_top x)
  rw [isAcceptableToken_iff_toReal, div_le_one hp_pos]

lemma isAcceptableToken_self (p : PMF X) (x : X) : IsAcceptableToken p p x := by
  simp

/-- Set `x_acc = {x | q(x) ≤ p(x)}` of draft tokens that should be accepted. -/
def acceptableSet (p q : PMF X) : Set X :=
  {x | IsAcceptableToken p q x}

/-- Set `x_rej = {x | p(x) < q(x)}` of draft tokens that should be rejected. -/
def rejectedSet (p q : PMF X) : Set X :=
  {x | ¬ IsAcceptableToken p q x}

lemma acceptableSet_def (p q : PMF X) :
    acceptableSet p q = {x | IsAcceptableToken p q x} := by rfl

lemma rejectedSet_def (p q : PMF X) :
    rejectedSet p q = {x | ¬ IsAcceptableToken p q x} := by rfl

@[simp]
lemma mem_acceptableSet_iff {p q : PMF X} {x : X} :
    x ∈ acceptableSet p q ↔ q x ≤ p x := by
  simp [acceptableSet]

@[simp]
lemma mem_rejectedSet_iff {p q : PMF X} {x : X} :
    x ∈ rejectedSet p q ↔ p x < q x := by
  simp [rejectedSet]

@[simp]
lemma compl_acceptableSet (p q : PMF X) :
    (acceptableSet p q)ᶜ = rejectedSet p q := by rfl

@[simp]
lemma compl_rejectedSet (p q : PMF X) :
    (rejectedSet p q)ᶜ = acceptableSet p q := by
  rw [← compl_acceptableSet, compl_compl]

lemma disjoint_acceptableSet_rejectedSet (p q : PMF X) :
    Disjoint (acceptableSet p q) (rejectedSet p q) := by
  rw [← compl_acceptableSet]
  exact disjoint_compl_right

lemma acceptableSet_union_rejectedSet (p q : PMF X) :
    acceptableSet p q ∪ rejectedSet p q = Set.univ := by
  rw [← compl_acceptableSet]
  exact Set.union_compl_self (acceptableSet p q)

@[simp]
lemma rejectedSet_self (p : PMF X) : rejectedSet p p = ∅ := by
  ext x
  simp

/-- Generalized training-label acceptability `q(x) ≤ λ p(x)` with threshold hyperparameter `λ`. -/
def IsRatioThresholdAcceptable (p q : PMF X) (lam : ℝ) (x : X) : Prop :=
  (q x).toReal ≤ lam * (p x).toReal

lemma isRatioThresholdAcceptable_def (p q : PMF X) (lam : ℝ) (x : X) :
    IsRatioThresholdAcceptable p q lam x = ((q x).toReal ≤ lam * (p x).toReal) := by rfl

@[simp]
lemma isRatioThresholdAcceptable_iff {p q : PMF X} {lam : ℝ} {x : X} :
    IsRatioThresholdAcceptable p q lam x ↔ (q x).toReal ≤ lam * (p x).toReal := by rfl

lemma isRatioThresholdAcceptable_one_iff {p q : PMF X} {x : X} :
    IsRatioThresholdAcceptable p q 1 x ↔ IsAcceptableToken p q x := by
  rw [isRatioThresholdAcceptable_iff, one_mul, isAcceptableToken_iff_toReal]

/-- Increasing the training ratio threshold `λ` monotonically enlarges the acceptable token set. -/
theorem IsRatioThresholdAcceptable.mono {p q : PMF X} {lam₁ lam₂ : ℝ} {x : X}
    (hlam : lam₁ ≤ lam₂) (h : IsRatioThresholdAcceptable p q lam₁ x) :
    IsRatioThresholdAcceptable p q lam₂ x := by
  rw [isRatioThresholdAcceptable_iff] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hlam ENNReal.toReal_nonneg)

/-- Ideal binary verifier returning `1` when `q x ≤ p x` and `0` when `p x < q x`. -/
def idealVerifier (p q : PMF X) (x : X) : ℝ := by
  classical
  exact if IsAcceptableToken p q x then 1 else 0

lemma idealVerifier_def (p q : PMF X) (x : X) :
    idealVerifier p q x =
      @ite ℝ (IsAcceptableToken p q x) (Classical.propDecidable _) 1 0 := by rfl

@[simp]
lemma idealVerifier_of_acceptable {p q : PMF X} {x : X} (h : q x ≤ p x) :
    idealVerifier p q x = 1 := by
  simp_all [idealVerifier_def]

@[simp]
lemma idealVerifier_of_rejected {p q : PMF X} {x : X} (h : p x < q x) :
    idealVerifier p q x = 0 := by
  have hn : ¬ q x ≤ p x := not_le.mpr h
  simp_all [idealVerifier_def]

/-- Thresholded verifier decision `V(s) ≥ τ` used during sequential inference. -/
def thresholdAccepts {S : Type*} (V : S → ℝ) (tau : ℝ) (s : S) : Prop :=
  tau ≤ V s

@[simp]
lemma thresholdAccepts_iff {S : Type*} {V : S → ℝ} {tau : ℝ} {s : S} :
    thresholdAccepts V tau s ↔ tau ≤ V s := by rfl

/-- Lowering the inference threshold `τ` monotonically enlarges the verifier's acceptance region. -/
theorem thresholdAccepts_anti {S : Type*} {V : S → ℝ} {tau₁ tau₂ : ℝ} {s : S}
    (htau : tau₁ ≤ tau₂) (h : thresholdAccepts V tau₂ s) :
    thresholdAccepts V tau₁ s := by
  rw [thresholdAccepts_iff] at h ⊢
  exact htau.trans h

end Acceptability

/-! ### Normalized residual distribution `norm(max(0, p(x) - q(x)))` -/

section Residual
variable {X : Type*}

/-- The positive residual mass `∑' x, (p x - q x)` of two `PMF`s is always finite (`≠ ⊤`). -/
theorem tsum_sub_ne_top (p q : PMF X) :
    (∑' x : X, (p x - q x)) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
  calc
    ∑' x : X, (p x - q x) ≤ ∑' x : X, p x := tsum_le_tsum (fun _ ↦ tsub_le_self)
    _ = 1 := p.tsum_coe

private lemma eq_of_tsum_sub_eq_zero {p q : PMF X} (h : ∑' x : X, (p x - q x) = 0) :
    p = q := by
  have hle : ∀ x : X, p x ≤ q x := by
    intro x
    exact tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp h x)
  have hq_decomp : ∀ x : X, q x = p x + (q x - p x) := fun x ↦ (add_tsub_cancel_of_le (hle x)).symm
  have hsum_q : (1 : ℝ≥0∞) = 1 + ∑' x : X, (q x - p x) := by
    calc
      (1 : ℝ≥0∞) = ∑' x : X, q x := q.tsum_coe.symm
      _ = ∑' x : X, (p x + (q x - p x)) := tsum_congr hq_decomp
      _ = (∑' x : X, p x) + ∑' x : X, (q x - p x) := tsum_add
      _ = 1 + ∑' x : X, (q x - p x) := by rw [p.tsum_coe]
  have hzero_qp : ∑' x : X, (q x - p x) = 0 := by
    have h1 : (1 : ℝ≥0∞) + 0 = 1 + ∑' x : X, (q x - p x) := by simpa using hsum_q
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1 |>.symm
  ext x
  exact le_antisymm (hle x) (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hzero_qp x))

/-- For distinct `p ≠ q`, the positive residual mass `∑' x, (p x - q x)` is strictly positive. -/
theorem tsum_sub_ne_zero_of_ne {p q : PMF X} (hne : p ≠ q) :
    (∑' x : X, (p x - q x)) ≠ 0 :=
  fun h ↦ hne (eq_of_tsum_sub_eq_zero h)

/-- Real positive-part identity `(p x - q x).toReal = max 0 ((p x).toReal - (q x).toReal)`. -/
theorem toReal_sub_pmf_eq_max (p q : PMF X) (x : X) :
    (p x - q x).toReal = max 0 ((p x).toReal - (q x).toReal) := by
  by_cases hle : q x ≤ p x
  · have hreal : (q x).toReal ≤ (p x).toReal :=
      (ENNReal.toReal_le_toReal (q.apply_ne_top x) (p.apply_ne_top x)).mpr hle
    rw [ENNReal.toReal_sub_of_le hle (p.apply_ne_top x), max_eq_right (sub_nonneg.mpr hreal)]
  · have hlt : p x ≤ q x := le_of_not_ge hle
    have hreal : (p x).toReal ≤ (q x).toReal :=
      (ENNReal.toReal_le_toReal (p.apply_ne_top x) (q.apply_ne_top x)).mpr hlt
    rw [tsub_eq_zero_of_le hlt, ENNReal.toReal_zero, max_eq_left (sub_nonpos.mpr hreal)]

/-- Speculative decoding adjusted resampling distribution `p'(x) = norm(max(0, p(x) - q(x)))`
(defined as `PMF.normalize (fun x ↦ p x - q x)` when `p ≠ q`, and `p` when `p = q`, where no
draft token is ever rejected by the target model). -/
def residualPMF (p q : PMF X) : PMF X := by
  classical
  exact if h : p = q then p
    else PMF.normalize (fun x ↦ p x - q x) (tsum_sub_ne_zero_of_ne h) (tsum_sub_ne_top p q)

lemma residualPMF_def (p q : PMF X) :
    residualPMF p q =
      @dite (PMF X) (p = q) (Classical.propDecidable _)
        (fun _ ↦ p)
        (fun h ↦ PMF.normalize (fun x ↦ p x - q x)
          (tsum_sub_ne_zero_of_ne h) (tsum_sub_ne_top p q)) := by rfl

@[simp]
lemma residualPMF_self (p : PMF X) : residualPMF p p = p := by
  simp [residualPMF_def]

lemma residualPMF_apply_of_ne {p q : PMF X} (hne : p ≠ q) (x : X) :
    residualPMF p q x = (p x - q x) * (∑' y : X, (p y - q y))⁻¹ := by
  simp [residualPMF_def, hne]

lemma residualPMF_apply_eq_zero_of_rejected {p q : PMF X} (hne : p ≠ q) {x : X}
    (hx : x ∈ rejectedSet p q) :
    residualPMF p q x = 0 := by
  rw [residualPMF_apply_of_ne hne, tsub_eq_zero_of_le (mem_rejectedSet_iff.mp hx).le, zero_mul]

/-- Real evaluation of `residualPMF p q x` as `max(0, p(x) - q(x)) / ∑' y, max(0, p(y) - q(y))`
for `p ≠ q`. -/
theorem toReal_residualPMF_apply_of_ne {p q : PMF X} (hne : p ≠ q) (x : X) :
    (residualPMF p q x).toReal =
      max 0 ((p x).toReal - (q x).toReal) /
        ∑' y : X, max 0 ((p y).toReal - (q y).toReal) := by
  rw [residualPMF_apply_of_ne hne, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv,
    toReal_sub_pmf_eq_max]
  congr 2
  rw [ENNReal.tsum_toReal_eq (fun y ↦ ne_top_of_le_ne_top (p.apply_ne_top y) tsub_le_self)]
  exact tsum_congr (toReal_sub_pmf_eq_max p q)

end Residual

/-! ### Operational single-step SPRINTER and Speculative Decoding laws -/

section OperationalStep
variable {X : Type*}

/-- Canonical Bernoulli `PMF Bool` with `true` probability `p ∈ [0, 1]`, constructed via
`(ProbabilityTheory.bernoulliMeasure true false p).toPMF`. -/
def bernoulliBoolPMF (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : PMF Bool :=
  (bernoulliMeasure true false ⟨r, hr₀, hr₁⟩).toPMF

@[simp]
lemma bernoulliBoolPMF_true (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    bernoulliBoolPMF r hr₀ hr₁ true = ENNReal.ofReal r := by
  rw [bernoulliBoolPMF, Measure.toPMF_apply,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
  rw [ENNReal.ofReal_eq_coe_nnreal hr₀]
  rfl

@[simp]
lemma bernoulliBoolPMF_false (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    bernoulliBoolPMF r hr₀ hr₁ false = ENNReal.ofReal (1 - r) := by
  rw [bernoulliBoolPMF, Measure.toPMF_apply,
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
  have hsub : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
  rw [ENNReal.ofReal_eq_coe_nnreal hsub]
  rfl

/-- Target-model acceptance probability `min(1, p(x) / q(x))` in `[0, 1]` for a sampled draft
token `x`. -/
def targetAcceptProb (p q : PMF X) (x : X) : ℝ :=
  min 1 ((p x).toReal / (q x).toReal)

lemma targetAcceptProb_def (p q : PMF X) (x : X) :
    targetAcceptProb p q x = min 1 ((p x).toReal / (q x).toReal) := by rfl

lemma targetAcceptProb_nonneg (p q : PMF X) (x : X) :
    0 ≤ targetAcceptProb p q x :=
  le_min zero_le_one (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

lemma targetAcceptProb_le_one (p q : PMF X) (x : X) :
    targetAcceptProb p q x ≤ 1 :=
  min_le_left 1 _

lemma targetAcceptProb_of_acceptable {p q : PMF X} {x : X} (hx : x ∈ q.support)
    (hacc : IsAcceptableToken p q x) :
    targetAcceptProb p q x = 1 := by
  have hq_pos : 0 < (q x).toReal :=
    ENNReal.toReal_pos ((q.mem_support_iff x).mp hx) (q.apply_ne_top x)
  have hge : 1 ≤ (p x).toReal / (q x).toReal :=
    (one_le_div hq_pos).mpr (isAcceptableToken_iff_toReal.mp hacc)
  exact min_eq_left hge

lemma targetAcceptProb_of_rejected {p q : PMF X} {x : X}
    (hrej : ¬ IsAcceptableToken p q x) :
    targetAcceptProb p q x = (p x).toReal / (q x).toReal := by
  have hlt : (p x).toReal < (q x).toReal := not_isAcceptableToken_iff_toReal.mp hrej
  have hq_pos : 0 < (q x).toReal := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
  exact min_eq_right ((div_lt_one hq_pos).mpr hlt).le

/-- Verifier acceptance probability on draft token `x`: `η_TP` if `q x ≤ p x`, else `η_FP`. -/
def verifierAcceptProb (p q : PMF X) (etaFP etaTP : ℝ) (x : X) : ℝ := by
  classical
  exact if IsAcceptableToken p q x then etaTP else etaFP

lemma verifierAcceptProb_def (p q : PMF X) (etaFP etaTP : ℝ) (x : X) :
    verifierAcceptProb p q etaFP etaTP x =
      @ite ℝ (IsAcceptableToken p q x) (Classical.propDecidable _) etaTP etaFP := by rfl

@[simp]
lemma verifierAcceptProb_of_acceptable {p q : PMF X} {etaFP etaTP : ℝ} {x : X}
    (h : q x ≤ p x) :
    verifierAcceptProb p q etaFP etaTP x = etaTP := by
  simp_all [verifierAcceptProb_def]

@[simp]
lemma verifierAcceptProb_of_rejected {p q : PMF X} {etaFP etaTP : ℝ} {x : X}
    (h : p x < q x) :
    verifierAcceptProb p q etaFP etaTP x = etaFP := by
  have hn : ¬ q x ≤ p x := not_le.mpr h
  simp_all [verifierAcceptProb_def]

lemma verifierAcceptProb_nonneg (p q : PMF X) {etaFP etaTP : ℝ}
    (hFP₀ : 0 ≤ etaFP) (hTP₀ : 0 ≤ etaTP) (x : X) :
    0 ≤ verifierAcceptProb p q etaFP etaTP x := by
  by_cases h : q x ≤ p x
  · rwa [verifierAcceptProb_of_acceptable h]
  · rwa [verifierAcceptProb_of_rejected (not_le.mp h)]

lemma verifierAcceptProb_le_one (p q : PMF X) {etaFP etaTP : ℝ}
    (hFP₁ : etaFP ≤ 1) (hTP₁ : etaTP ≤ 1) (x : X) :
    verifierAcceptProb p q etaFP etaTP x ≤ 1 := by
  by_cases h : q x ≤ p x
  · rwa [verifierAcceptProb_of_acceptable h]
  · rwa [verifierAcceptProb_of_rejected (not_le.mp h)]

/-- Conditional *SPRINTER* transition given sampled draft token `x`:
1. The verifier accepts `x` directly with probability `η_TP` (if `q x ≤ p x`) or `η_FP`
   (if `p x < q x`), emitting `(true, x)`.
2. Otherwise the target model `M_p` checks `x`, accepting it with probability `min(1, p(x)/q(x))`
   to emit `(true, x)`, or rejecting it and resampling `t ~ residualPMF p q` to emit
   `(false, t)`. -/
def sprinterGivenDraftPMF (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    (x : X) : PMF (Bool × X) :=
  (bernoulliBoolPMF (verifierAcceptProb p q etaFP etaTP x)
      (verifierAcceptProb_nonneg p q hFP₀ hTP₀ x)
      (verifierAcceptProb_le_one p q hFP₁ hTP₁ x)).bind fun vAcc ↦
    if vAcc then
      PMF.pure (true, x)
    else
      (bernoulliBoolPMF (targetAcceptProb p q x)
          (targetAcceptProb_nonneg p q x) (targetAcceptProb_le_one p q x)).bind fun tAcc ↦
        if tAcc then
          PMF.pure (true, x)
        else
          (residualPMF p q).map (fun t ↦ (false, t))

lemma sprinterGivenDraftPMF_def (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    (x : X) :
    sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x =
      (bernoulliBoolPMF (verifierAcceptProb p q etaFP etaTP x)
          (verifierAcceptProb_nonneg p q hFP₀ hTP₀ x)
          (verifierAcceptProb_le_one p q hFP₁ hTP₁ x)).bind fun vAcc ↦
        if vAcc then
          PMF.pure (true, x)
        else
          (bernoulliBoolPMF (targetAcceptProb p q x)
              (targetAcceptProb_nonneg p q x) (targetAcceptProb_le_one p q x)).bind fun tAcc ↦
            if tAcc then
              PMF.pure (true, x)
            else
              (residualPMF p q).map (fun t ↦ (false, t)) := by rfl

/-- Operational two-stage single-token *SPRINTER* outcome distribution on `Bool × X`, sampling
`x ~ q` and running `sprinterGivenDraftPMF`. The boolean component is `true` iff the draft token `x`
is accepted (either directly by the verifier or after fallback verification by `M_p`), and the `X`
component is the emitted token. -/
def sprinterOutcomePMF (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    PMF (Bool × X) :=
  q.bind (sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁)

lemma sprinterOutcomePMF_def (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      q.bind (sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁) := by rfl

/-- Emitted-token distribution `p_SPRINTER` of *SPRINTER* (`Prod.snd` marginal of
`sprinterOutcomePMF`). -/
def sprinterPMF (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    PMF X :=
  (sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).map Prod.snd

lemma sprinterPMF_def (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      (sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).map Prod.snd := by rfl

/-- Draft-token acceptance rate `β_SPRINTER` of a single step of *SPRINTER* (`Prod.fst = true`
probability under `sprinterOutcomePMF`). -/
def sprinterAcceptanceRate (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) : ℝ :=
  (((sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).map Prod.fst) true).toReal

lemma sprinterAcceptanceRate_def (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      (((sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).map Prod.fst) true).toReal := by
  rfl

/-- Standard Speculative Decoding outcome law (target model verifies directly: `η_FP = 0`,
`η_TP = 0`). -/
def speculativeOutcomePMF (p q : PMF X) : PMF (Bool × X) :=
  sprinterOutcomePMF p q 0 0 le_rfl zero_le_one le_rfl zero_le_one

lemma speculativeOutcomePMF_def (p q : PMF X) :
    speculativeOutcomePMF p q =
      sprinterOutcomePMF p q 0 0 le_rfl zero_le_one le_rfl zero_le_one := by rfl

/-- Standard Speculative Decoding emitted-token distribution. -/
def speculativePMF (p q : PMF X) : PMF X :=
  sprinterPMF p q 0 0 le_rfl zero_le_one le_rfl zero_le_one

lemma speculativePMF_def (p q : PMF X) :
    speculativePMF p q =
      sprinterPMF p q 0 0 le_rfl zero_le_one le_rfl zero_le_one := by rfl

/-- Standard Speculative Decoding draft-token acceptance rate `β`. -/
def speculativeAcceptanceRate (p q : PMF X) : ℝ :=
  sprinterAcceptanceRate p q 0 0 le_rfl zero_le_one le_rfl zero_le_one

lemma speculativeAcceptanceRate_def (p q : PMF X) :
    speculativeAcceptanceRate p q =
      sprinterAcceptanceRate p q 0 0 le_rfl zero_le_one le_rfl zero_le_one := by rfl

end OperationalStep

/-! ### Sequential token-count run-length model, stopping time, and FLOPs cost -/

section SequentialRunLength

private lemma hasSum_unacceptableRun (etaFP : ℝ) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    HasSum (fun k : ℕ ↦ ENNReal.ofReal (etaFP ^ k * (1 - etaFP))) 1 := by
  set r : ℝ≥0∞ := ENNReal.ofReal etaFP
  have hr_lt : r < 1 := ENNReal.ofReal_lt_one.mpr hFP₁
  have h1r_ne_zero : 1 - r ≠ 0 := (tsub_pos_iff_lt.mpr hr_lt).ne'
  have h1r_ne_top : 1 - r ≠ ⊤ := ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  have hterm : ∀ k : ℕ, ENNReal.ofReal (etaFP ^ k * (1 - etaFP)) = r ^ k * (1 - r) := by
    intro k
    rw [ENNReal.ofReal_mul (pow_nonneg hFP₀ k), ENNReal.ofReal_pow hFP₀,
      ENNReal.ofReal_sub 1 hFP₀, ENNReal.ofReal_one]
  have htsum : (∑' k : ℕ, ENNReal.ofReal (etaFP ^ k * (1 - etaFP))) = 1 := by
    calc
      (∑' k : ℕ, ENNReal.ofReal (etaFP ^ k * (1 - etaFP)))
          = ∑' k : ℕ, r ^ k * (1 - r) := tsum_congr hterm
      _ = (∑' k : ℕ, r ^ k) * (1 - r) := ENNReal.tsum_mul_right
      _ = (1 - r)⁻¹ * (1 - r) := by rw [ENNReal.tsum_geometric]
      _ = 1 := ENNReal.inv_mul_cancel h1r_ne_zero h1r_ne_top
  exact htsum ▸ CompleteLattice.summable.hasSum

/-- Geometric run-length distribution of consecutive false-positive acceptances on an infinite
stream of unacceptable tokens (`η_FP ∈ [0, 1)`). -/
def unacceptableRunPMF (etaFP : ℝ) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (etaFP ^ k * (1 - etaFP)), hasSum_unacceptableRun etaFP hFP₀ hFP₁⟩

@[simp]
lemma unacceptableRunPMF_apply (etaFP : ℝ) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) (k : ℕ) :
    unacceptableRunPMF etaFP hFP₀ hFP₁ k = ENNReal.ofReal (etaFP ^ k * (1 - etaFP)) := by rfl

lemma toReal_unacceptableRunPMF_apply (etaFP : ℝ) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) (k : ℕ) :
    (unacceptableRunPMF etaFP hFP₀ hFP₁ k).toReal = etaFP ^ k * (1 - etaFP) :=
  ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hFP₀ k) (sub_nonneg.mpr hFP₁.le))

/-- One-step Bernoulli recursion satisfied by `unacceptableRunPMF`: accepting the current
unacceptable token with probability `η_FP` increments the run length by `1`, while rejecting with
probability `1 - η_FP` stops at `0`. -/
theorem unacceptableRunPMF_eq_bernoulli_bind (etaFP : ℝ) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    unacceptableRunPMF etaFP hFP₀ hFP₁ =
      (bernoulliBoolPMF etaFP hFP₀ hFP₁.le).bind fun b ↦
        if b then (unacceptableRunPMF etaFP hFP₀ hFP₁).map (· + 1) else PMF.pure 0 := by
  ext k
  rw [PMF.bind_apply, tsum_bool]
  cases k with
  | zero =>
    have hmap0 : ((unacceptableRunPMF etaFP hFP₀ hFP₁).map (· + 1)) 0 = 0 := by
      rw [PMF.map_apply]
      simp
    simp [hmap0]
  | succ n =>
    have hmap :
        ((unacceptableRunPMF etaFP hFP₀ hFP₁).map (· + 1)) (n + 1) =
          unacceptableRunPMF etaFP hFP₀ hFP₁ n := by
      rw [PMF.map_apply, tsum_eq_single n]
      · simp
      · intro m hm
        simp [hm.symm]
    simp [hmap, pow_succ', mul_assoc, ENNReal.ofReal_mul hFP₀]

/-- Operational sequential run-length distribution `N_SPRINTER` when the first `r` generated draft
tokens are acceptable (each accepted i.i.d. with probability `η_TP`) and all subsequent draft tokens
are unacceptable (each accepted i.i.d. with probability `η_FP`), defined recursively by sequential
Bernoulli verifier decisions. -/
def sprinterTokensPMF : (r : ℕ) → (etaTP etaFP : ℝ) →
    (hTP₀ : 0 ≤ etaTP) → (hTP₁ : etaTP ≤ 1) →
    (hFP₀ : 0 ≤ etaFP) → (hFP₁ : etaFP < 1) → PMF ℕ
  | 0, _, etaFP, _, _, hFP₀, hFP₁ => unacceptableRunPMF etaFP hFP₀ hFP₁
  | r + 1, etaTP, etaFP, hTP₀, hTP₁, hFP₀, hFP₁ =>
      (bernoulliBoolPMF etaTP hTP₀ hTP₁).bind fun b ↦
        if b then
          (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).map (· + 1)
        else
          PMF.pure 0

@[simp]
lemma sprinterTokensPMF_zero (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    sprinterTokensPMF 0 etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      unacceptableRunPMF etaFP hFP₀ hFP₁ := by rfl

lemma sprinterTokensPMF_succ (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    sprinterTokensPMF (r + 1) etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      (bernoulliBoolPMF etaTP hTP₀ hTP₁).bind fun b ↦
        if b then
          (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).map (· + 1)
        else
          PMF.pure 0 := by rfl

/-- Expected number of consecutive draft tokens `𝔼[N_SPRINTER]` accepted by the verifier prior to
the first rejection. -/
def expectedSprinterTokens (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal

lemma expectedSprinterTokens_def (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      ∑' k : ℕ, (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal := by rfl

/-- Expected number of unacceptable draft tokens `𝔼[max(0, N_SPRINTER - r)]` accepted past the
`r`-th token under delayed rejection. -/
def expectedDelayedTokens (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) : ℝ :=
  ∑' k : ℕ, ((k - r : ℕ) : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal

lemma expectedDelayedTokens_def (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedDelayedTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      ∑' k : ℕ, ((k - r : ℕ) : ℝ) *
        (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal := by rfl

/-- Stopping time `T_Stop(k) = t_d (k + 1)` incurred when `k` consecutive draft tokens are accepted
and the `(k + 1)`-st draft token is rejected (under pipelined verifier latency `t_v ≤ t_d`). -/
def sprinterStoppingTime (td : ℝ) (k : ℕ) : ℝ :=
  td * ((k : ℝ) + 1)

@[simp]
lemma sprinterStoppingTime_apply (td : ℝ) (k : ℕ) :
    sprinterStoppingTime td k = td * ((k : ℝ) + 1) := by rfl

/-- Expected stopping time `𝔼[T_Stop]` before the first verifier rejection. -/
def expectedSprinterStoppingTime (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) : ℝ :=
  ∑' k : ℕ, sprinterStoppingTime td k *
    (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal

lemma expectedSprinterStoppingTime_def (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterStoppingTime r td etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      ∑' k : ℕ, sprinterStoppingTime td k *
        (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal := by rfl

/-- Total FLOPs `SD-Flops(γ) = γ F_d + γ F_t` for one round of standard Speculative Decoding over
`γ` draft tokens with parallel target verification. -/
def sdFlops (gamma Fd Ft : ℝ) : ℝ :=
  gamma * Fd + gamma * Ft

@[simp]
lemma sdFlops_apply (gamma Fd Ft : ℝ) :
    sdFlops gamma Fd Ft = gamma * Fd + gamma * Ft := by rfl

/-- Total FLOPs `SPRINTER-Flops(γ) = γ F_d + γ F_v + F_t` for one round of *SPRINTER* over `γ`
sequentially verified draft tokens followed by a single target-model invocation. -/
def sprinterFlops (gamma Fd Ft Fv : ℝ) : ℝ :=
  gamma * Fd + gamma * Fv + Ft

@[simp]
lemma sprinterFlops_apply (gamma Fd Ft Fv : ℝ) :
    sprinterFlops gamma Fd Ft Fv = gamma * Fd + gamma * Fv + Ft := by rfl

end SequentialRunLength

end Papers.arxiv_2502_04557
