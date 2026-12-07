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

public import Papers.arxiv_2502_04557.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# SPRINTER Output Token Distribution and Draft Acceptance Rate

Single-step statistical analysis of Sequential Approximate Verification (*SPRINTER*) and standard
Speculative Decoding (*SD*) on arbitrary token vocabularies `X` with target and draft distributions
`p q : PMF X`, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_04557.tsum_sub_eq_tsum_sub`,
  `sprinterGivenDraftPMF_true_self_of_acceptable`, `sprinterGivenDraftPMF_false_of_acceptable`,
  `sprinterGivenDraftPMF_true_self_of_rejected`, `sprinterGivenDraftPMF_false_of_rejected`,
  `sprinterOutcomePMF_true_of_acceptable`, `sprinterOutcomePMF_true_of_rejected`,
  `sprinterOutcomePMF_false`: residual mass balance and branch probabilities.
- `Papers.arxiv_2502_04557.sprinterPMF_apply`, `toReal_sprinterPMF_apply`, `sprinterPMF_eq_mix`,
  `sprinterPMF_indep_etaTP`, `finTvDist_sprinterPMF`, `probTvDist_sprinterPMF`,
  `tvDist_sprinterPMF`, `sprinterPMF_zero_fp`, `speculativePMF_eq`: output law `(1 - η_FP) p +
  η_FP q`, `η_TP`-independence, total-variation scaling, and *SD* consistency.
- `Papers.arxiv_2502_04557.sprinterAcceptanceRate_eq_tsum_min`,
  `speculativeAcceptanceRate_eq_one_sub_finTvDist`,
  `speculativeAcceptanceRate_eq_one_sub_probTvDist`,
  `sprinterAcceptanceRate_eq_one_sub_finTvDist`, `sprinterAcceptanceRate_eq_one_sub_probTvDist`,
  `sprinterAcceptanceRate_zero_fp`, `speculativeAcceptanceRate_le_sprinterAcceptanceRate`,
  `speculativeAcceptanceRate_lt_sprinterAcceptanceRate`,
  `sprinterAcceptanceRate_sub_speculativeAcceptanceRate_eq_finTvDist`,
  `exists_fin_three_sprinter_tradeoff_witness`: acceptance rates, tradeoff, and `Fin 3` witness.

## Source correspondence

In `EsFoMo_version.tex` (`arXiv:2502.04557v1`):
- Section 2 (`\label{sec:prelims}`, lines 183–188): `speculativePMF_eq`.
- Section 3.1, Theorem 3.1 (`\label{the:SPRINTER}`, lines 280–287) and
  Remark (lines 291–293): `sprinterPMF_apply`, `toReal_sprinterPMF_apply`, `sprinterPMF_eq_mix`,
  `sprinterPMF_indep_etaTP`, `finTvDist_sprinterPMF`, `probTvDist_sprinterPMF`,
  `tvDist_sprinterPMF`, `sprinterPMF_zero_fp`.
- Appendix A.1 (`\label{sec:31proof}`, lines 745–810): `tsum_sub_eq_tsum_sub`,
  `sprinterGivenDraftPMF_*`, `sprinterOutcomePMF_*`, `sprinterPMF_apply_of_rejected`,
  `sprinterPMF_apply_of_acceptable`.
- Appendix A.4, Theorem A.4 (`\label{the: acceptance_rate}`, lines 962–994) and Remarks A.5–A.6
  (lines 995–1000): `sprinterAcceptanceRate_*`, `speculativeAcceptanceRate_*`,
  `min_draft_sprinter_eq`, `exists_fin_three_sprinter_tradeoff_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04557

/-! ### Conditional branch decomposition and residual mass balance (Appendix A.1) -/

section BranchDecomposition
variable {X : Type*}

/-- Every draft token in `rejectedSet p q` lies in the support of the draft distribution `q`. -/
theorem mem_support_of_mem_rejectedSet {p q : PMF X} {x : X} (hx : x ∈ rejectedSet p q) :
    x ∈ q.support :=
  (q.mem_support_iff x).mpr <| ne_of_gt <| lt_of_le_of_lt (zero_le : 0 ≤ p x) <|
    mem_rejectedSet_iff.mp hx

/-- Positive and negative residual masses between any two probability mass functions coincide:
`∑' x, (q x - p x) = ∑' x, (p x - q x)`. -/
theorem tsum_sub_eq_tsum_sub (p q : PMF X) :
    (∑' x : X, (q x - p x)) = ∑' x : X, (p x - q x) := by
  have hpoint : ∀ x : X, p x + (q x - p x) = q x + (p x - q x) := fun x ↦ by
    rcases le_total (p x) (q x) with hle | hge
    · rw [add_tsub_cancel_of_le hle, tsub_eq_zero_of_le hle, add_zero]
    · rw [tsub_eq_zero_of_le hge, add_zero, add_tsub_cancel_of_le hge]
  have hsum : (1 : ℝ≥0∞) + ∑' x : X, (q x - p x) = 1 + ∑' x : X, (p x - q x) := by
    calc
      (1 : ℝ≥0∞) + ∑' x : X, (q x - p x) = (∑' x : X, p x) + ∑' x : X, (q x - p x) := by
        rw [p.tsum_coe]
      _ = ∑' x : X, (q x + (p x - q x)) := tsum_add.symm.trans (tsum_congr hpoint)
      _ = 1 + ∑' x : X, (p x - q x) := tsum_add.trans (by rw [q.tsum_coe])
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hsum

private lemma map_snd_apply (m : PMF (Bool × X)) (y : X) :
    (m.map Prod.snd) y = m (true, y) + m (false, y) := by
  rw [PMF.map_apply, tsum_prod', tsum_bool, add_comm]
  congr 1 <;> refine (tsum_eq_single y fun x hx ↦ ?_).trans (by simp) <;> simp [hx.symm]

private lemma map_fst_true (m : PMF (Bool × X)) :
    (m.map Prod.fst) true = ∑' y : X, m (true, y) := by
  rw [PMF.map_apply, tsum_prod', tsum_bool]; simp

/-- Conditional on draft token `x`, *SPRINTER* never accepts a distinct token `y ≠ x`. -/
theorem sprinterGivenDraftPMF_true_of_ne (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x y : X} (hyx : y ≠ x) :
    sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x (true, y) = 0 := by
  rw [sprinterGivenDraftPMF_def, PMF.bind_apply, tsum_bool]; simp [PMF.bind_apply, hyx]

/-- Conditional probability that *SPRINTER* accepts the sampled draft token `x`. -/
theorem sprinterGivenDraftPMF_true_self (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (x : X) :
    sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x (true, x) =
      ENNReal.ofReal (verifierAcceptProb p q etaFP etaTP x) +
        ENNReal.ofReal (1 - verifierAcceptProb p q etaFP etaTP x) *
          ENNReal.ofReal (targetAcceptProb p q x) := by
  rw [sprinterGivenDraftPMF_def, PMF.bind_apply, tsum_bool]; simp [PMF.bind_apply, add_comm]

/-- Conditional probability that *SPRINTER* rejects draft token `x` and resamples `y`. -/
theorem sprinterGivenDraftPMF_false (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (x y : X) :
    sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x (false, y) =
      ENNReal.ofReal (1 - verifierAcceptProb p q etaFP etaTP x) *
        ENNReal.ofReal (1 - targetAcceptProb p q x) * residualPMF p q y := by
  rw [sprinterGivenDraftPMF_def, PMF.bind_apply, tsum_bool]
  suffices ((residualPMF p q).map (fun t ↦ (false, t))) (false, y) = residualPMF p q y by
    simp_all [PMF.bind_apply, mul_assoc]
  rw [PMF.map_apply]
  exact (tsum_eq_single y fun t ht ↦ by simp [ht.symm]).trans (by simp)

/-- For `x ∈ acceptableSet p q` with `x ∈ q.support`, both verifier acceptance (`η_TP`) and target
fallback (`1 - η_TP`) accept `x`, giving conditional probability `1`. -/
theorem sprinterGivenDraftPMF_true_self_of_acceptable {p q : PMF X} (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x : X} (hx : x ∈ acceptableSet p q) (hqx : x ∈ q.support) :
    sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x (true, x) = 1 := by
  have hle : q x ≤ p x := mem_acceptableSet_iff.mp hx
  rw [sprinterGivenDraftPMF_true_self, verifierAcceptProb_of_acceptable hle,
    targetAcceptProb_of_acceptable hqx (isAcceptableToken_iff.mpr hle), ENNReal.ofReal_one,
    mul_one, ← ENNReal.ofReal_add hTP₀ (sub_nonneg.mpr hTP₁), add_sub_cancel, ENNReal.ofReal_one]

/-- For `x ∈ acceptableSet p q` with `x ∈ q.support`, residual resampling `(false, y)` has
conditional probability `0`. -/
theorem sprinterGivenDraftPMF_false_of_acceptable {p q : PMF X} (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x : X} (hx : x ∈ acceptableSet p q) (hqx : x ∈ q.support) (y : X) :
    sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x (false, y) = 0 := by
  rw [sprinterGivenDraftPMF_false,
    targetAcceptProb_of_acceptable hqx (isAcceptableToken_iff.mpr (mem_acceptableSet_iff.mp hx)),
    sub_self, ENNReal.ofReal_zero, mul_zero, zero_mul]

/-- For `x ∈ rejectedSet p q`, conditional acceptance probability is
`η_FP + (1 - η_FP) (p(x) / q(x))`. -/
theorem sprinterGivenDraftPMF_true_self_of_rejected {p q : PMF X} (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x : X} (hx : x ∈ rejectedSet p q) :
    sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x (true, x) =
      ENNReal.ofReal etaFP +
        ENNReal.ofReal (1 - etaFP) * ENNReal.ofReal ((p x).toReal / (q x).toReal) := by
  have hlt : p x < q x := mem_rejectedSet_iff.mp hx
  rw [sprinterGivenDraftPMF_true_self, verifierAcceptProb_of_rejected hlt,
    targetAcceptProb_of_rejected (not_isAcceptableToken_iff.mpr hlt)]

/-- For `x ∈ rejectedSet p q`, conditional resampling probability at `(false, y)` is
`(1 - η_FP) (1 - p(x) / q(x)) residualPMF p q y`. -/
theorem sprinterGivenDraftPMF_false_of_rejected {p q : PMF X} (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x : X} (hx : x ∈ rejectedSet p q) (y : X) :
    sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x (false, y) =
      ENNReal.ofReal (1 - etaFP) * ENNReal.ofReal (1 - (p x).toReal / (q x).toReal) *
        residualPMF p q y := by
  have hlt : p x < q x := mem_rejectedSet_iff.mp hx
  rw [sprinterGivenDraftPMF_false, verifierAcceptProb_of_rejected hlt,
    targetAcceptProb_of_rejected (not_isAcceptableToken_iff.mpr hlt)]

private lemma draft_mul_div_of_lt {p q : PMF X} {x : X} (hlt : p x < q x) :
    q x * ENNReal.ofReal ((p x).toReal / (q x).toReal) = p x := by
  have hq_pos : 0 < (q x).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt (zero_le : 0 ≤ p x) hlt)) (q.apply_ne_top x)
  nth_rw 1 [← ENNReal.ofReal_toReal (q.apply_ne_top x)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hq_pos.ne',
    ENNReal.ofReal_toReal (p.apply_ne_top x)]

private lemma draft_mul_one_sub_div_of_lt {p q : PMF X} {x : X} (hlt : p x < q x) :
    q x * ENNReal.ofReal (1 - (p x).toReal / (q x).toReal) = q x - p x := by
  have hq_pos : 0 < (q x).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt (zero_le : 0 ≤ p x) hlt)) (q.apply_ne_top x)
  nth_rw 1 [← ENNReal.ofReal_toReal (q.apply_ne_top x)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_sub, mul_one, mul_div_cancel₀ _ hq_pos.ne',
    ← ENNReal.toReal_sub_of_le hlt.le (q.apply_ne_top x),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (q.apply_ne_top x) tsub_le_self)]

/-- Joint probability that *SPRINTER* accepts an acceptable draft token `x ∈ acceptableSet p q` is
`q x` (sum of `q(x) η_TP` and `q(x) (1 - η_TP)`). -/
theorem sprinterOutcomePMF_true_of_acceptable {p q : PMF X} (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x : X} (hx : x ∈ acceptableSet p q) :
    sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ (true, x) = q x := by
  rw [sprinterOutcomePMF_def, PMF.bind_apply, tsum_eq_single x]
  · by_cases hqx : q x = 0
    · simp [hqx]
    · rw [sprinterGivenDraftPMF_true_self_of_acceptable etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ hx
        ((q.mem_support_iff x).mpr hqx), mul_one]
  · exact fun z hz ↦ by
      rw [sprinterGivenDraftPMF_true_of_ne p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ hz.symm, mul_zero]

/-- Joint probability that *SPRINTER* accepts an unacceptable draft token `x ∈ rejectedSet p q` is
`(1 - η_FP) p(x) + η_FP q(x)`. -/
theorem sprinterOutcomePMF_true_of_rejected {p q : PMF X} (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x : X} (hx : x ∈ rejectedSet p q) :
    sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ (true, x) =
      ENNReal.ofReal (1 - etaFP) * p x + ENNReal.ofReal etaFP * q x := by
  have hlt : p x < q x := mem_rejectedSet_iff.mp hx
  rw [sprinterOutcomePMF_def, PMF.bind_apply, tsum_eq_single x]
  · rw [sprinterGivenDraftPMF_true_self_of_rejected etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ hx, mul_add]
    have h1 : q x * (ENNReal.ofReal (1 - etaFP) * ENNReal.ofReal ((p x).toReal / (q x).toReal)) =
        ENNReal.ofReal (1 - etaFP) * p x := by
      rw [← mul_assoc, mul_comm (q x), mul_assoc, draft_mul_div_of_lt hlt]
    rw [h1, mul_comm (q x) (ENNReal.ofReal etaFP), add_comm]
  · exact fun z hz ↦ by
      rw [sprinterGivenDraftPMF_true_of_ne p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ hz.symm, mul_zero]

/-- Joint probability that *SPRINTER* rejects its draft token and resamples `y` from
`residualPMF p q` equals `(1 - η_FP) (p y - q y)`. -/
theorem sprinterOutcomePMF_false (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (y : X) :
    sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ (false, y) =
      ENNReal.ofReal (1 - etaFP) * (p y - q y) := by
  have hterm : ∀ x : X,
      q x * sprinterGivenDraftPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x (false, y) =
        ENNReal.ofReal (1 - etaFP) * (q x - p x) * residualPMF p q y := fun x ↦ by
    by_cases hle : q x ≤ p x
    · rw [tsub_eq_zero_of_le hle, mul_zero, zero_mul]
      by_cases hqx : q x = 0
      · simp [hqx]
      · rw [sprinterGivenDraftPMF_false_of_acceptable etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁
          (mem_acceptableSet_iff.mpr hle) ((q.mem_support_iff x).mpr hqx) y, mul_zero]
    · have hlt : p x < q x := not_le.mp hle
      rw [sprinterGivenDraftPMF_false_of_rejected etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁
        (mem_rejectedSet_iff.mpr hlt) y, ← mul_assoc, ← mul_assoc,
        mul_comm (q x) (ENNReal.ofReal (1 - etaFP)), mul_assoc (ENNReal.ofReal (1 - etaFP)),
        draft_mul_one_sub_div_of_lt hlt]
  rw [sprinterOutcomePMF_def, PMF.bind_apply, tsum_congr hterm, ENNReal.tsum_mul_right,
    ENNReal.tsum_mul_left, tsum_sub_eq_tsum_sub]
  by_cases hne : p = q
  · subst hne; simp
  · rw [residualPMF_apply_of_ne hne y, mul_assoc]
    congr 1
    rw [← mul_assoc, mul_comm _ (p y - q y), mul_assoc,
      ENNReal.mul_inv_cancel (tsum_sub_ne_zero_of_ne hne) (tsum_sub_ne_top p q), mul_one]

/-- Emitted-token probability of an unacceptable token `x ∈ rejectedSet p q` under *SPRINTER*. -/
theorem sprinterPMF_apply_of_rejected {p q : PMF X} (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x : X} (hx : x ∈ rejectedSet p q) :
    sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x =
      ENNReal.ofReal (1 - etaFP) * p x + ENNReal.ofReal etaFP * q x := by
  rw [sprinterPMF_def, map_snd_apply, sprinterOutcomePMF_true_of_rejected etaFP etaTP hFP₀ hFP₁
    hTP₀ hTP₁ hx, sprinterOutcomePMF_false, tsub_eq_zero_of_le (mem_rejectedSet_iff.mp hx).le,
    mul_zero, add_zero]

/-- Emitted-token probability of an acceptable token `x ∈ acceptableSet p q` under *SPRINTER*,
combining direct draft acceptance `q x` with residual resampling `(1 - η_FP) (p x - q x)`. -/
theorem sprinterPMF_apply_of_acceptable {p q : PMF X} (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    {x : X} (hx : x ∈ acceptableSet p q) :
    sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x =
      ENNReal.ofReal (1 - etaFP) * p x + ENNReal.ofReal etaFP * q x := by
  have hle : q x ≤ p x := mem_acceptableSet_iff.mp hx
  have hpart : ENNReal.ofReal (1 - etaFP) + ENNReal.ofReal etaFP = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hFP₁) hFP₀, sub_add_cancel, ENNReal.ofReal_one]
  rw [sprinterPMF_def, map_snd_apply,
    sprinterOutcomePMF_true_of_acceptable etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ hx,
    sprinterOutcomePMF_false]
  nth_rw 1 [← one_mul (q x), ← hpart, add_mul]
  calc
    ENNReal.ofReal (1 - etaFP) * q x + ENNReal.ofReal etaFP * q x +
        ENNReal.ofReal (1 - etaFP) * (p x - q x)
      = (ENNReal.ofReal (1 - etaFP) * q x + ENNReal.ofReal (1 - etaFP) * (p x - q x)) +
          ENNReal.ofReal etaFP * q x := by ac_rfl
    _ = ENNReal.ofReal (1 - etaFP) * p x + ENNReal.ofReal etaFP * q x := by
          rw [← mul_add, add_tsub_cancel_of_le hle]

end BranchDecomposition

/-! ### Emitted-token distribution and total-variation distance (Theorem 3.1) -/

section OutputDistribution
variable {X : Type*}

/-- *SPRINTER* samples each token `x` with probability `(1 - η_FP) p(x) + η_FP q(x)`. -/
@[simp]
theorem sprinterPMF_apply (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (x : X) :
    sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x =
      ENNReal.ofReal (1 - etaFP) * p x + ENNReal.ofReal etaFP * q x := by
  by_cases hle : q x ≤ p x
  · exact sprinterPMF_apply_of_acceptable etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁
      (mem_acceptableSet_iff.mpr hle)
  · exact sprinterPMF_apply_of_rejected etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁
      (mem_rejectedSet_iff.mpr (not_le.mp hle))

/-- Real-valued form of the *SPRINTER* output probability `(1 - η_FP) p(x) + η_FP q(x)`. -/
theorem toReal_sprinterPMF_apply (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (x : X) :
    (sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x).toReal =
      (1 - etaFP) * (p x).toReal + etaFP * (q x).toReal := by
  rw [sprinterPMF_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hFP₁),
    ENNReal.toReal_ofReal hFP₀]

/-- The *SPRINTER* output distribution equals the canonical convex mixture `PMF.mix` of `p` and `q`
with weights `1 - η_FP` and `η_FP`. -/
theorem sprinterPMF_eq_mix (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      p.mix (a := ⟨1 - etaFP, sub_nonneg.mpr hFP₁⟩) (b := ⟨etaFP, hFP₀⟩)
        (Subtype.ext (sub_add_cancel 1 etaFP)) q := by
  refine DFunLike.ext _ _ fun x ↦
    (sprinterPMF_apply p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x).trans ?_
  rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hFP₁), ENNReal.ofReal_eq_coe_nnreal hFP₀]
  exact (PMF.mix_apply _ p q x).symm

/-- The emitted-token distribution `sprinterPMF` depends only on `η_FP` and is independent of
`η_TP`. -/
theorem sprinterPMF_indep_etaTP (p q : PMF X) (etaFP etaTP₁ etaTP₂ : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1)
    (hTP₁₀ : 0 ≤ etaTP₁) (hTP₁₁ : etaTP₁ ≤ 1) (hTP₂₀ : 0 ≤ etaTP₂) (hTP₂₁ : etaTP₂ ≤ 1) :
    sprinterPMF p q etaFP etaTP₁ hFP₀ hFP₁ hTP₁₀ hTP₁₁ =
      sprinterPMF p q etaFP etaTP₂ hFP₀ hFP₁ hTP₂₀ hTP₂₁ := by
  ext x; simp

private lemma abs_toReal_sub_sprinterPMF (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (x : X) :
    |(p x).toReal - (sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ x).toReal| =
      etaFP * |(p x).toReal - (q x).toReal| := by
  rw [toReal_sprinterPMF_apply]
  have hring : (p x).toReal - ((1 - etaFP) * (p x).toReal + etaFP * (q x).toReal) =
      etaFP * ((p x).toReal - (q x).toReal) := by ring
  rw [hring, abs_mul, abs_of_nonneg hFP₀]

/-- Finite-vocabulary total-variation identity `d_TV(p, p_SPRINTER) = η_FP d_TV(p, q)` on
`ProbabilityTheory.finTvDist`. -/
theorem finTvDist_sprinterPMF [Fintype X] (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    finTvDist p.toProbDist (sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).toProbDist =
      etaFP * finTvDist p.toProbDist q.toProbDist := by
  rw [finTvDist_apply, finTvDist_apply]
  simp_rw [PMF.toProbDist_apply, abs_toReal_sub_sprinterPMF, ← Finset.mul_sum]
  ring

private lemma toMeasure_real_singleton [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : PMF X) (x : X) : P.toMeasure.real {x} = (P x).toReal := by
  rw [Measure.real, P.toMeasure_apply_singleton x (measurableSet_singleton x)]

/-- Unnormalized measure total-variation identity
`tvDist p.toMeasure p_SPRINTER.toMeasure = η_FP * tvDist p.toMeasure q.toMeasure`. -/
theorem tvDist_sprinterPMF [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    MeasureTheory.tvDist p.toMeasure
        (sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).toMeasure =
      etaFP * MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, MeasureTheory.tvDist_eq_tsum_abs_singleton]
  simp_rw [toMeasure_real_singleton, abs_toReal_sub_sprinterPMF]
  exact tsum_mul_left

/-- Normalized probability total-variation identity `d_TV(p, p_SPRINTER) = η_FP d_TV(p, q)` on
`ProbabilityTheory.probTvDist`. -/
theorem probTvDist_sprinterPMF [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    probTvDist p.toMeasure (sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).toMeasure =
      etaFP * probTvDist p.toMeasure q.toMeasure := by
  rw [probTvDist_def, probTvDist_def, tvDist_sprinterPMF]; ring

/-- When `η_FP = 0`, `sprinterPMF` coincides with the target distribution `p` for any `η_TP`. -/
@[simp]
theorem sprinterPMF_zero_fp (p q : PMF X) (etaTP : ℝ) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterPMF p q 0 etaTP le_rfl zero_le_one hTP₀ hTP₁ = p := by
  ext x; simp

/-- Standard Speculative Decoding exactly preserves the target LLM token distribution `p`. -/
@[simp]
theorem speculativePMF_eq (p q : PMF X) : speculativePMF p q = p := by
  rw [speculativePMF_def]; exact sprinterPMF_zero_fp p q 0 le_rfl zero_le_one

end OutputDistribution

/-! ### Acceptance rate of Speculative Decoding and SPRINTER (Theorem A.4 & Remarks A.5–A.6) -/

section AcceptanceRate
variable {X : Type*}

private lemma toReal_sprinterOutcomePMF_true (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (x : X) :
    (sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ (true, x)).toReal =
      min (q x).toReal (etaFP * (q x).toReal + (1 - etaFP) * (p x).toReal) := by
  have hFP_sub : 0 ≤ 1 - etaFP := sub_nonneg.mpr hFP₁
  by_cases hle : q x ≤ p x
  · rw [sprinterOutcomePMF_true_of_acceptable etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁
      (mem_acceptableSet_iff.mpr hle)]
    have hreal := (ENNReal.toReal_le_toReal (q.apply_ne_top x) (p.apply_ne_top x)).mpr hle
    exact (min_eq_left (by nlinarith)).symm
  · have hlt : p x < q x := not_le.mp hle
    rw [sprinterOutcomePMF_true_of_rejected etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁
        (mem_rejectedSet_iff.mpr hlt),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top x))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hFP_sub,
      ENNReal.toReal_ofReal hFP₀]
    have hreal := (ENNReal.toReal_le_toReal (p.apply_ne_top x) (q.apply_ne_top x)).mpr hlt.le
    rw [min_eq_right (by nlinarith), add_comm]

/-- Series representation `β_SPRINTER = ∑' x, min(q(x), η_FP q(x) + (1 - η_FP) p(x))`. -/
theorem sprinterAcceptanceRate_eq_tsum_min (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      ∑' x : X, min (q x).toReal (etaFP * (q x).toReal + (1 - etaFP) * (p x).toReal) := by
  let m := sprinterOutcomePMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁
  rw [sprinterAcceptanceRate_def, map_fst_true,
    ENNReal.tsum_toReal_eq (fun x ↦ m.apply_ne_top (true, x))]
  exact tsum_congr (toReal_sprinterOutcomePMF_true p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁)

/-- Finite-vocabulary sum representation of the single-step *SPRINTER* draft acceptance rate. -/
theorem sprinterAcceptanceRate_eq_sum_min [Fintype X] (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      ∑ x : X, min (q x).toReal (etaFP * (q x).toReal + (1 - etaFP) * (p x).toReal) := by
  rw [sprinterAcceptanceRate_eq_tsum_min, tsum_fintype]

/-- Series representation `β = ∑' x, min(q(x), p(x))` of the *SD* acceptance rate. -/
theorem speculativeAcceptanceRate_eq_tsum_min (p q : PMF X) :
    speculativeAcceptanceRate p q = ∑' x : X, min (q x).toReal (p x).toReal := by
  rw [speculativeAcceptanceRate_def, sprinterAcceptanceRate_eq_tsum_min]; simp

/-- Finite-vocabulary sum representation of the Speculative Decoding acceptance rate. -/
theorem speculativeAcceptanceRate_eq_sum_min [Fintype X] (p q : PMF X) :
    speculativeAcceptanceRate p q = ∑ x : X, min (q x).toReal (p x).toReal := by
  rw [speculativeAcceptanceRate_eq_tsum_min, tsum_fintype]

/-- Pointwise decomposition `min(q(x), η_FP q(x) + (1 - η_FP) p(x)) =
(1 - η_FP) min(q(x), p(x)) + η_FP q(x)` for `η_FP ≤ 1`. -/
theorem min_draft_sprinter_eq (p q : PMF X) {etaFP : ℝ} (hFP₁ : etaFP ≤ 1) (x : X) :
    min (q x).toReal (etaFP * (q x).toReal + (1 - etaFP) * (p x).toReal) =
      (1 - etaFP) * min (q x).toReal (p x).toReal + etaFP * (q x).toReal := by
  have hFP_sub : 0 ≤ 1 - etaFP := sub_nonneg.mpr hFP₁
  rcases le_total (q x).toReal (p x).toReal with hle | hge
  · rw [min_eq_left hle, min_eq_left (by nlinarith)]; ring
  · rw [min_eq_right hge, min_eq_right (by nlinarith)]; ring

private lemma summable_toReal_pmf (P : PMF X) : Summable (fun x : X ↦ (P x).toReal) :=
  ENNReal.summable_toReal (by simp [P.tsum_coe])

private lemma tsum_toReal_pmf (P : PMF X) : (∑' x : X, (P x).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x ↦ P.apply_ne_top x), P.tsum_coe, ENNReal.toReal_one]

private lemma summable_min_toReal_pmf (p q : PMF X) :
    Summable (fun x : X ↦ min (q x).toReal (p x).toReal) :=
  Summable.of_nonneg_of_le (fun _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ ↦ min_le_left _ _) (summable_toReal_pmf q)

private lemma min_eq_half_add_sub_abs (a b : ℝ) :
    min a b = (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b - (1 / 2 : ℝ) * |b - a| := by
  rcases le_total a b with hle | hge
  · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  · rw [min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge)]; ring

/-- Convex-combination identity `β_SPRINTER = (1 - η_FP) β + η_FP` on any token space `X`. -/
theorem sprinterAcceptanceRate_eq_convex_speculative (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      (1 - etaFP) * speculativeAcceptanceRate p q + etaFP := by
  have hs_min := (summable_min_toReal_pmf p q).mul_left (1 - etaFP)
  have hs_q := (summable_toReal_pmf q).mul_left etaFP
  rw [sprinterAcceptanceRate_eq_tsum_min, tsum_congr (min_draft_sprinter_eq p q hFP₁),
    hs_min.tsum_add hs_q, tsum_mul_left, tsum_mul_left, ← speculativeAcceptanceRate_eq_tsum_min,
    tsum_toReal_pmf, mul_one]

/-- Standard Speculative Decoding acceptance rate `β = 1 - d_TV(p, q)` on finite vocabularies. -/
theorem speculativeAcceptanceRate_eq_one_sub_finTvDist [Fintype X] (p q : PMF X) :
    speculativeAcceptanceRate p q = 1 - finTvDist p.toProbDist q.toProbDist := by
  rw [speculativeAcceptanceRate_eq_sum_min, finTvDist_apply]
  have hsum : (∑ x : X, min (q x).toReal (p x).toReal) =
      (1 / 2 : ℝ) * (∑ x : X, q.toProbDist x) + (1 / 2 : ℝ) * (∑ x : X, p.toProbDist x) -
        (1 / 2 : ℝ) * ∑ x : X, |p.toProbDist x - q.toProbDist x| := by
    simp_rw [min_eq_half_add_sub_abs, ← PMF.toProbDist_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, q.isProbDist_toProbDist.sum_eq_one, p.isProbDist_toProbDist.sum_eq_one]; ring

/-- Standard Speculative Decoding acceptance rate `β = 1 - d_TV(p, q)` on countable
measurable-singleton vocabularies. -/
theorem speculativeAcceptanceRate_eq_one_sub_probTvDist
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] (p q : PMF X) :
    speculativeAcceptanceRate p q = 1 - probTvDist p.toMeasure q.toMeasure := by
  have hsq := (summable_toReal_pmf q).mul_left (1 / 2 : ℝ)
  have hsp := (summable_toReal_pmf p).mul_left (1 / 2 : ℝ)
  have hsabs := (((summable_toReal_pmf p).sub (summable_toReal_pmf q)).abs).mul_left (1 / 2 : ℝ)
  rw [speculativeAcceptanceRate_eq_tsum_min,
    tsum_congr (fun x ↦ min_eq_half_add_sub_abs (q x).toReal (p x).toReal),
    (hsq.add hsp).tsum_sub hsabs, hsq.tsum_add hsp, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_toReal_pmf q, tsum_toReal_pmf p, probTvDist_def,
    MeasureTheory.tvDist_eq_tsum_abs_singleton]
  simp_rw [toMeasure_real_singleton]; ring

/-- Single-step *SPRINTER* acceptance rate `β_SPRINTER = 1 - (1 - η_FP) d_TV(p, q)` on finite
vocabularies. -/
theorem sprinterAcceptanceRate_eq_one_sub_finTvDist [Fintype X] (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      1 - (1 - etaFP) * finTvDist p.toProbDist q.toProbDist := by
  rw [sprinterAcceptanceRate_eq_convex_speculative, speculativeAcceptanceRate_eq_one_sub_finTvDist]
  ring

/-- Single-step *SPRINTER* acceptance rate `β_SPRINTER = 1 - (1 - η_FP) d_TV(p, q)` on countable
measurable-singleton vocabularies. -/
theorem sprinterAcceptanceRate_eq_one_sub_probTvDist
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ =
      1 - (1 - etaFP) * probTvDist p.toMeasure q.toMeasure := by
  rw [sprinterAcceptanceRate_eq_convex_speculative,
    speculativeAcceptanceRate_eq_one_sub_probTvDist]
  ring

/-- When `η_FP = 0`, the *SPRINTER* acceptance rate equals that of Speculative Decoding. -/
@[simp]
theorem sprinterAcceptanceRate_zero_fp (p q : PMF X) (etaTP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q 0 etaTP le_rfl zero_le_one hTP₀ hTP₁ =
      speculativeAcceptanceRate p q := by
  rw [sprinterAcceptanceRate_eq_convex_speculative]; ring

/-- Standard Speculative Decoding acceptance rate is at most `1`. -/
theorem speculativeAcceptanceRate_le_one (p q : PMF X) :
    speculativeAcceptanceRate p q ≤ 1 := by
  rw [speculativeAcceptanceRate_eq_tsum_min, ← tsum_toReal_pmf q]
  exact (summable_min_toReal_pmf p q).tsum_le_tsum (fun _ ↦ min_le_left _ _)
    (summable_toReal_pmf q)

/-- For distinct `p ≠ q`, the Speculative Decoding acceptance rate is strictly less than `1`. -/
theorem speculativeAcceptanceRate_lt_one_of_ne {p q : PMF X} (hne : p ≠ q) :
    speculativeAcceptanceRate p q < 1 := by
  have hsub_ne : (∑' x : X, (q x - p x)) ≠ 0 := tsum_sub_ne_zero_of_ne hne.symm
  obtain ⟨x₀, hx₀⟩ : ∃ x : X, q x - p x ≠ 0 := by
    by_contra! hall; exact hsub_ne (by simp [hall])
  have hlt₀ : p x₀ < q x₀ := tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hx₀)
  have hreal_lt := (ENNReal.toReal_lt_toReal (p.apply_ne_top x₀) (q.apply_ne_top x₀)).mpr hlt₀
  rw [speculativeAcceptanceRate_eq_tsum_min, ← tsum_toReal_pmf q]
  exact Summable.tsum_lt_tsum (i := x₀) (fun _ ↦ min_le_left _ _)
    (by rw [min_eq_right hreal_lt.le]; exact hreal_lt)
    (summable_min_toReal_pmf p q) (summable_toReal_pmf q)

/-- *SPRINTER* achieves an acceptance rate at least that of *SD* (`β ≤ β_SPRINTER`). -/
theorem speculativeAcceptanceRate_le_sprinterAcceptanceRate (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    speculativeAcceptanceRate p q ≤
      sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ := by
  have hle1 := speculativeAcceptanceRate_le_one p q
  rw [sprinterAcceptanceRate_eq_convex_speculative]; nlinarith

/-- Whenever `0 < η_FP` and `p ≠ q`, *SPRINTER* has strictly higher acceptance rate than standard
Speculative Decoding (`β < β_SPRINTER`). -/
theorem speculativeAcceptanceRate_lt_sprinterAcceptanceRate {p q : PMF X} {etaFP : ℝ} (etaTP : ℝ)
    (hFP_pos : 0 < etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hne : p ≠ q) :
    speculativeAcceptanceRate p q <
      sprinterAcceptanceRate p q etaFP etaTP hFP_pos.le hFP₁ hTP₀ hTP₁ := by
  have hlt1 := speculativeAcceptanceRate_lt_one_of_ne hne
  rw [sprinterAcceptanceRate_eq_convex_speculative]; nlinarith

/-- Exact quality-vs-acceptance tradeoff on finite vocabularies:
`β_SPRINTER - β = d_TV(p, p_SPRINTER)`. -/
theorem sprinterAcceptanceRate_sub_speculativeAcceptanceRate_eq_finTvDist [Fintype X]
    (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ - speculativeAcceptanceRate p q =
      finTvDist p.toProbDist (sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).toProbDist := by
  rw [sprinterAcceptanceRate_eq_one_sub_finTvDist, speculativeAcceptanceRate_eq_one_sub_finTvDist,
    finTvDist_sprinterPMF]; ring

/-- Exact quality-vs-acceptance tradeoff on countable measurable-singleton vocabularies:
`β_SPRINTER - β = d_TV(p, p_SPRINTER)`. -/
theorem sprinterAcceptanceRate_sub_speculativeAcceptanceRate_eq_probTvDist
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) (etaFP etaTP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) :
    sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ - speculativeAcceptanceRate p q =
      probTvDist p.toMeasure (sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).toMeasure := by
  rw [sprinterAcceptanceRate_eq_one_sub_probTvDist,
    speculativeAcceptanceRate_eq_one_sub_probTvDist, probTvDist_sprinterPMF]; ring

/-! ### Concrete non-degenerate `Fin 3` quality-vs-acceptance witness -/

/-- Non-degenerate three-token witness `p, q : PMF (Fin 3)` with `p ≠ q`, nonempty acceptable and
rejected token sets, and interior verifier rates `0 < η_FP < 1`, `0 < η_TP < 1`. -/
theorem exists_fin_three_sprinter_tradeoff_witness :
    ∃ (p q : PMF (Fin 3)) (etaFP etaTP : ℝ)
      (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP ≤ 1) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1),
      p ≠ q ∧ (acceptableSet p q).Nonempty ∧ (rejectedSet p q).Nonempty ∧
      0 < etaFP ∧ etaFP < 1 ∧ 0 < etaTP ∧ etaTP < 1 ∧
      finTvDist p.toProbDist q.toProbDist = 1 / 4 ∧
      speculativeAcceptanceRate p q = 3 / 4 ∧
      sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ = 4 / 5 ∧
      finTvDist p.toProbDist (sprinterPMF p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁).toProbDist =
        1 / 20 ∧
      speculativeAcceptanceRate p q <
        sprinterAcceptanceRate p q etaFP etaTP hFP₀ hFP₁ hTP₀ hTP₁ := by
  let pVec : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let qVec : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hpDist : IsProbDist pVec := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [pVec], by simp [Fin.sum_univ_three, pVec]; norm_num⟩
  have hqDist : IsProbDist qVec := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [qVec], by simp [Fin.sum_univ_three, qVec]; norm_num⟩
  let p : PMF (Fin 3) := hpDist.toPMF
  let q : PMF (Fin 3) := hqDist.toPMF
  have hp0 : (p 0).toReal = 1 / 2 := by simp [p, pVec]
  have hq0 : (q 0).toReal = 1 / 4 := by simp [q, qVec]
  have hp1 : (p 1).toReal = 1 / 3 := by simp [p, pVec]
  have hq1 : (q 1).toReal = 1 / 2 := by simp [q, qVec]
  have hne : p ≠ q := fun heq ↦ by
    have h := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) heq; linarith
  have hacc : (acceptableSet p q).Nonempty := ⟨0, by
    rw [mem_acceptableSet_iff, ← isAcceptableToken_iff, isAcceptableToken_iff_toReal]; linarith⟩
  have hrej : (rejectedSet p q).Nonempty := ⟨1, by
    rw [mem_rejectedSet_iff, ← not_isAcceptableToken_iff, not_isAcceptableToken_iff_toReal]
    linarith⟩
  have htv : finTvDist p.toProbDist q.toProbDist = 1 / 4 := by
    rw [finTvDist_apply, hpDist.toProbDist_toPMF, hqDist.toProbDist_toPMF, Fin.sum_univ_three]
    simp [pVec, qVec]; norm_num
  refine ⟨p, q, 1 / 5, 4 / 5, by norm_num, by norm_num, by norm_num, by norm_num, hne, hacc, hrej,
    by norm_num, by norm_num, by norm_num, by norm_num, htv,
    by rw [speculativeAcceptanceRate_eq_one_sub_finTvDist, htv]; norm_num,
    by rw [sprinterAcceptanceRate_eq_one_sub_finTvDist, htv]; norm_num,
    by rw [finTvDist_sprinterPMF, htv]; norm_num,
    speculativeAcceptanceRate_lt_sprinterAcceptanceRate (4 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hne⟩

end AcceptanceRate

end Papers.arxiv_2502_04557
