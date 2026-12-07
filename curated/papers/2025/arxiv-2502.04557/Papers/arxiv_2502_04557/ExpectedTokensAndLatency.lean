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
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Expected Generated Tokens, Stopping Time, and Computational FLOPs Savings

Closed-form probability mass function, rejection-regime probabilities, expected generated token
count, delayed-rejection excess, pipelined expected stopping time, monotonicity, and per-round
FLOPs comparison for Sequential Approximate Verification (*SPRINTER*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_04557.sprinterTokensPMF_apply_of_lt`, `sprinterTokensPMF_apply_of_ge`,
  `toReal_sprinterTokensPMF`, `sum_toReal_sprinterTokensPMF_lt`,
  `tsum_toReal_sprinterTokensPMF_ge`, `tsum_toReal_sprinterTokensPMF_gt`: piecewise run-length
  distribution of `N_SPRINTER` and early/delayed rejection probabilities.
- `Papers.arxiv_2502_04557.summable_expectedSprinterTokens`, `sum_expectedSprinterTokens_lt`,
  `tsum_expectedSprinterTokens_ge`, `expectedSprinterTokens_eq_sum_add`,
  `expectedSprinterTokens_eq`, `expectedSprinterTokens_one_tp`,
  `tendsto_expectedSprinterTokens_nhdsWithin_one`: summability, prefix/tail terms, division-free
  formula on `η_TP ∈ [0, 1]`, rational formula on `[0, 1)`, and continuity as `η_TP → 1⁻`.
- `Papers.arxiv_2502_04557.summable_expectedDelayedTokens`, `expectedDelayedTokens_eq`,
  `expectedDelayedTokens_le_one_of_le_half`: delayed-rejection excess and `≤ 1` bound for
  `η_FP ≤ 1 / 2`.
- `Papers.arxiv_2502_04557.summable_expectedSprinterStoppingTime`,
  `sum_expectedSprinterStoppingTime_lt`, `tsum_expectedSprinterStoppingTime_ge`,
  `expectedSprinterStoppingTime_eq_td_mul`, `expectedSprinterStoppingTime_eq_sum_add`,
  `expectedSprinterStoppingTime_eq`, `expectedSprinterStoppingTime_mono_fp`,
  `expectedSprinterStoppingTime_mono_tp`, `expectedSprinterStoppingTime_gap_le_td`: expected
  stopping time, monotonicity in `η_FP` and `η_TP`, and `≤ t_d` false-positive gap bound.
- `Papers.arxiv_2502_04557.sdFlops_sub_sprinterFlops`, `sdFlops_sub_sprinterFlops_zero_verifier`,
  `sprinterFlops_lt_sdFlops`, `sprinter_intended_domain_witness`: per-round FLOPs savings and
  non-degenerate joint parameter witness.

## Source correspondence

In `EsFoMo_version.tex` (`arXiv:2502.04557v1`):
- Section 3.1(b) (lines 296–328), Figures 3–4, Theorem 3.3, and Appendix A.2.
- Section 3.1(c) (lines 330–359), Figure 5, Theorem 3.4, Appendix A.3, and
  Appendix A.7 (`\label{sec:flops_append}`, line 1163).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04557

/-! ### Internal series and Bernoulli transition helpers -/

private lemma bernoulli_bind_succ_zero (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (p : PMF ℕ) :
    ((bernoulliBoolPMF q hq₀ hq₁).bind fun b ↦
      if b then p.map (· + 1) else PMF.pure 0) 0 = ENNReal.ofReal (1 - q) := by
  have hmap0 : (p.map (· + 1)) 0 = 0 := by rw [PMF.map_apply]; simp
  rw [PMF.bind_apply, tsum_bool]; simp [hmap0]

private lemma bernoulli_bind_succ_succ (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (p : PMF ℕ) (n : ℕ) :
    ((bernoulliBoolPMF q hq₀ hq₁).bind fun b ↦
      if b then p.map (· + 1) else PMF.pure 0) (n + 1) = ENNReal.ofReal q * p n := by
  have hmap : (p.map (· + 1)) (n + 1) = p n := by
    rw [PMF.map_apply, tsum_eq_single n]
    · simp
    · intro m hm; simp [hm.symm]
  rw [PMF.bind_apply, tsum_bool]; simp [hmap]

private lemma sum_pow_mul_one_sub (x : ℝ) (r : ℕ) :
    ∑ i ∈ Finset.range r, x ^ i * (1 - x) = 1 - x ^ r := by
  induction r with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_pow_eq_div {x : ℝ} (hx : x ≠ 1) (r : ℕ) :
    ∑ i ∈ Finset.range r, x ^ i = (1 - x ^ r) / (1 - x) := by
  rw [eq_div_iff (sub_ne_zero.mpr hx.symm), Finset.sum_mul, sum_pow_mul_one_sub]

private lemma one_sub_mul_sum_coe_mul_pow (x : ℝ) (r : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range r, (k : ℝ) * x ^ k) =
      x * (∑ j ∈ Finset.range r, x ^ j) - (r : ℝ) * x ^ r := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one,
      pow_succ]
    ring

private lemma mul_sum_pow_add_one (x : ℝ) (r : ℕ) :
    x * (∑ j ∈ Finset.range r, x ^ j) + 1 = (∑ j ∈ Finset.range r, x ^ j) + x ^ r := by
  induction r with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, pow_succ]; linarith

private lemma hasSum_pow_mul_one_sub {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    HasSum (fun j : ℕ ↦ q ^ j * (1 - q)) 1 := by
  simpa [inv_mul_cancel₀ (sub_ne_zero.mpr hq₁.ne')] using
    (hasSum_geometric_of_lt_one hq₀ hq₁).mul_right (1 - q)

private lemma hasSum_coe_mul_pow_mul_one_sub {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * (q ^ j * (1 - q))) (q / (1 - q)) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq₀]
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne'
  have hval : q / (1 - q) ^ 2 * (1 - q) = q / (1 - q) := by field_simp
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (1 - q)
  rw [hval] at h
  exact h.congr_fun fun j ↦ (mul_assoc (j : ℝ) (q ^ j) (1 - q)).symm

private lemma hasSum_of_hasSum_add (f : ℕ → ℝ) {r : ℕ} {a : ℝ}
    (h : HasSum (fun j : ℕ ↦ f (r + j)) a) :
    HasSum f ((∑ k ∈ Finset.range r, f k) + a) := by
  rw [add_comm]
  exact (hasSum_nat_add_iff r).mp (h.congr_fun fun j ↦ congrArg f (add_comm j r))

/-! ### Sequential run-length distribution and early/delayed rejection probabilities -/

/-- Exact `ℝ≥0∞`-valued probability mass `η_TP ^ i * (1 - η_TP)` of stopping at `i < r` accepted
draft tokens (early rejection before exhausting the `r` acceptable draft tokens). -/
theorem sprinterTokensPMF_apply_of_lt (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1)
    {i : ℕ} (hi : i < r) :
    sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ i =
      ENNReal.ofReal (etaTP ^ i * (1 - etaTP)) := by
  induction r generalizing i with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rw [sprinterTokensPMF_succ]
    cases i with
    | zero => rw [bernoulli_bind_succ_zero]; simp
    | succ m =>
      rw [bernoulli_bind_succ_succ, ih (Nat.lt_of_succ_lt_succ hi), ← ENNReal.ofReal_mul hTP₀,
        pow_succ', mul_assoc]

/-- Real-valued probability `η_TP ^ i * (1 - η_TP)` of accepting `i < r` consecutive draft tokens
before the first verifier rejection. -/
theorem toReal_sprinterTokensPMF_of_lt (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1)
    {i : ℕ} (hi : i < r) :
    (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ i).toReal = etaTP ^ i * (1 - etaTP) := by
  rw [sprinterTokensPMF_apply_of_lt r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ hi,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hTP₀ i) (sub_nonneg.mpr hTP₁))]

/-- Exact `ℝ≥0∞`-valued probability mass `η_TP ^ r * η_FP ^ (i - r) * (1 - η_FP)` of accepting
`i ≥ r` consecutive draft tokens before the first verifier rejection. -/
theorem sprinterTokensPMF_apply_of_ge (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1)
    {i : ℕ} (hi : r ≤ i) :
    sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ i =
      ENNReal.ofReal (etaTP ^ r * etaFP ^ (i - r) * (1 - etaFP)) := by
  induction r generalizing i with
  | zero => rw [sprinterTokensPMF_zero, unacceptableRunPMF_apply]; simp
  | succ n ih =>
    cases i with
    | zero => exact absurd hi (Nat.not_succ_le_zero n)
    | succ m =>
      rw [sprinterTokensPMF_succ, bernoulli_bind_succ_succ, ih (Nat.le_of_succ_le_succ hi),
        ← ENNReal.ofReal_mul hTP₀, Nat.succ_sub_succ_eq_sub, pow_succ']
      congr 1; ring

/-- Real-valued probability `η_TP ^ r * η_FP ^ (i - r) * (1 - η_FP)` of accepting `i ≥ r`
consecutive draft tokens before the first verifier rejection. -/
theorem toReal_sprinterTokensPMF_of_ge (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1)
    {i : ℕ} (hi : r ≤ i) :
    (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ i).toReal =
      etaTP ^ r * etaFP ^ (i - r) * (1 - etaFP) := by
  rw [sprinterTokensPMF_apply_of_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ hi,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (pow_nonneg hTP₀ r) (pow_nonneg hFP₀ (i - r)))
      (sub_nonneg.mpr hFP₁.le))]

/-- Piecewise closed-form probability mass function of the sequential *SPRINTER* run length
`N_SPRINTER` over all `i : ℕ`. -/
theorem toReal_sprinterTokensPMF (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) (i : ℕ) :
    (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ i).toReal =
      if i < r then etaTP ^ i * (1 - etaTP)
      else etaTP ^ r * etaFP ^ (i - r) * (1 - etaFP) := by
  split_ifs with hi
  · exact toReal_sprinterTokensPMF_of_lt r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ hi
  · exact toReal_sprinterTokensPMF_of_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (le_of_not_gt hi)

/-- Total probability `1 - η_TP ^ r` of early rejection (`N_SPRINTER < r`), where the verifier
mistakenly rejects one of the first `r` acceptable draft tokens. -/
theorem sum_toReal_sprinterTokensPMF_lt (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    (∑ i ∈ Finset.range r,
      (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ i).toReal) = 1 - etaTP ^ r := by
  rw [Finset.sum_congr rfl fun i hi ↦
    toReal_sprinterTokensPMF_of_lt r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (Finset.mem_range.mp hi)]
  exact sum_pow_mul_one_sub etaTP r

private lemma hasSum_toReal_sprinterTokensPMF_ge (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    HasSum (fun j : ℕ ↦ (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (r + j)).toReal)
      (etaTP ^ r) := by
  have h := (hasSum_pow_mul_one_sub hFP₀ hFP₁).mul_left (etaTP ^ r)
  rw [mul_one] at h
  refine h.congr_fun fun j ↦ ?_
  rw [toReal_sprinterTokensPMF_of_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (Nat.le_add_right r j),
    Nat.add_sub_cancel_left]
  ring

/-- Total probability `η_TP ^ r` of accepting all `r` acceptable draft tokens (`N_SPRINTER ≥ r`). -/
theorem tsum_toReal_sprinterTokensPMF_ge (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    (∑' j : ℕ, (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (r + j)).toReal) =
      etaTP ^ r :=
  (hasSum_toReal_sprinterTokensPMF_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).tsum_eq

/-- Total probability `η_TP ^ r * η_FP` of strictly delayed rejection (`N_SPRINTER > r`), where the
verifier accepts all `r` acceptable draft tokens and at least one subsequent unacceptable token. -/
theorem tsum_toReal_sprinterTokensPMF_gt (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    (∑' j : ℕ, (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (r + 1 + j)).toReal) =
      etaTP ^ r * etaFP := by
  refine HasSum.tsum_eq ?_
  have h := (hasSum_pow_mul_one_sub hFP₀ hFP₁).mul_left (etaTP ^ r * etaFP)
  rw [mul_one] at h
  refine h.congr_fun fun j ↦ ?_
  have hge : r ≤ r + 1 + j := by omega
  have hsub : r + 1 + j - r = j + 1 := by omega
  rw [toReal_sprinterTokensPMF_of_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ hge, hsub, pow_succ]
  ring

/-! ### Expected generated tokens and delayed-rejection gap analysis -/

private lemma sum_expectedSprinterTokens_lt_eq_sum (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    (∑ k ∈ Finset.range r,
      (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal) =
      etaTP * (∑ j ∈ Finset.range r, etaTP ^ j) - (r : ℝ) * etaTP ^ r := by
  have hcongr : ∀ k ∈ Finset.range r,
      (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal =
        (1 - etaTP) * ((k : ℝ) * etaTP ^ k) := fun k hk ↦ by
    rw [toReal_sprinterTokensPMF_of_lt r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (Finset.mem_range.mp hk)]
    ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, one_sub_mul_sum_coe_mul_pow]

/-- Finite prefix contribution `∑_{k < r} k P(N_SPRINTER = k)` to the expected generated token
count for `η_TP < 1`. -/
theorem sum_expectedSprinterTokens_lt (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP < 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    (∑ k ∈ Finset.range r,
      (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ k).toReal) =
      (etaTP - etaTP ^ r) / (1 - etaTP) - ((r : ℝ) - 1) * etaTP ^ r := by
  have hsub : 1 - etaTP ≠ 0 := sub_ne_zero.mpr hTP₁.ne'
  rw [sum_expectedSprinterTokens_lt_eq_sum, sum_pow_eq_div hTP₁.ne]
  field_simp; ring

private lemma hasSum_expectedSprinterTokens_ge_aux (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    HasSum (fun j : ℕ ↦ ((r + j : ℕ) : ℝ) *
        (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (r + j)).toReal)
      ((r : ℝ) * etaTP ^ r + etaTP ^ r * etaFP / (1 - etaFP)) := by
  have h1 :=
    (hasSum_toReal_sprinterTokensPMF_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).mul_left (r : ℝ)
  have h2 := (hasSum_coe_mul_pow_mul_one_sub hFP₀ hFP₁).mul_left (etaTP ^ r)
  rw [mul_div_assoc'] at h2
  refine (h1.add h2).congr_fun fun j ↦ ?_
  rw [toReal_sprinterTokensPMF_of_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (Nat.le_add_right r j),
    Nat.add_sub_cancel_left, Nat.cast_add]
  ring

/-- Infinite tail contribution `∑_{j ≥ 0} (r + j) P(N_SPRINTER = r + j)` to the expected generated
token count, equal to `η_TP ^ r * (1 / (1 - η_FP) + (r - 1))`. -/
theorem tsum_expectedSprinterTokens_ge (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    (∑' j : ℕ, ((r + j : ℕ) : ℝ) *
      (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (r + j)).toReal) =
      etaTP ^ r * (1 / (1 - etaFP) + ((r : ℝ) - 1)) := by
  have hsub : 1 - etaFP ≠ 0 := sub_ne_zero.mpr hFP₁.ne'
  rw [(hasSum_expectedSprinterTokens_ge_aux r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).tsum_eq]
  field_simp; ring

private lemma hasSum_expectedSprinterTokens (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal)
      (etaTP * (∑ j ∈ Finset.range r, etaTP ^ j) + etaTP ^ r * etaFP / (1 - etaFP)) := by
  have h := hasSum_of_hasSum_add
    (fun k : ℕ ↦ (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal)
    (hasSum_expectedSprinterTokens_ge_aux r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁)
  rw [sum_expectedSprinterTokens_lt_eq_sum] at h
  convert h using 1; ring

/-- Summability of `(k : ℝ) * P(N_SPRINTER = k)` for all `r : ℕ`, `η_TP ∈ [0, 1]`, and
`η_FP ∈ [0, 1)`, guarding `expectedSprinterTokens`. -/
theorem summable_expectedSprinterTokens (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    Summable fun k : ℕ ↦
      (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal :=
  (hasSum_expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).summable

/-- Division-free expected generated token formula valid across the entire closed interval
`η_TP ∈ [0, 1]` (including `η_TP = 1`) and `η_FP ∈ [0, 1)`. -/
theorem expectedSprinterTokens_eq_sum_add (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      etaTP * (∑ j ∈ Finset.range r, etaTP ^ j) + etaTP ^ r * etaFP / (1 - etaFP) := by
  rw [expectedSprinterTokens_def]
  exact (hasSum_expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).tsum_eq

/-- Closed-form expected number of generated tokens
`𝔼[N_SPRINTER] = (η_TP - η_TP ^ r) / (1 - η_TP) + η_TP ^ r / (1 - η_FP)` for
`η_TP, η_FP ∈ [0, 1)`. -/
theorem expectedSprinterTokens_eq (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP < 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ =
      (etaTP - etaTP ^ r) / (1 - etaTP) + etaTP ^ r / (1 - etaFP) := by
  have hdecomp := (hasSum_of_hasSum_add
    (fun k : ℕ ↦ (k : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ k).toReal)
    (hasSum_expectedSprinterTokens_ge_aux r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁)).tsum_eq
  rw [expectedSprinterTokens_def, hdecomp,
    sum_expectedSprinterTokens_lt r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁,
    ← (hasSum_expectedSprinterTokens_ge_aux r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁).tsum_eq,
    tsum_expectedSprinterTokens_ge r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁]
  ring

/-- Boundary value `𝔼[N_SPRINTER] = r + η_FP / (1 - η_FP)` at true-positive rate `η_TP = 1`. -/
theorem expectedSprinterTokens_one_tp (r : ℕ) (etaFP : ℝ) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterTokens r 1 etaFP zero_le_one le_rfl hFP₀ hFP₁ =
      (r : ℝ) + etaFP / (1 - etaFP) := by
  rw [expectedSprinterTokens_eq_sum_add]; simp

/-- Left-limit continuity of `(η_TP - η_TP ^ r) / (1 - η_TP) + η_TP ^ r / (1 - η_FP)` as
`η_TP → 1⁻`, converging to the operational expectation `expectedSprinterTokens r 1 etaFP`. -/
theorem tendsto_expectedSprinterTokens_nhdsWithin_one (r : ℕ) (etaFP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    Filter.Tendsto
      (fun etaTP : ℝ ↦ (etaTP - etaTP ^ r) / (1 - etaTP) + etaTP ^ r / (1 - etaFP))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (expectedSprinterTokens r 1 etaFP zero_le_one le_rfl hFP₀ hFP₁)) := by
  let g : ℝ → ℝ :=
    fun etaTP ↦ etaTP * (∑ j ∈ Finset.range r, etaTP ^ j) + etaTP ^ r * etaFP / (1 - etaFP)
  have hg_cont : Continuous g := by fun_prop
  have hg_one : g 1 = expectedSprinterTokens r 1 etaFP zero_le_one le_rfl hFP₀ hFP₁ := by
    rw [expectedSprinterTokens_one_tp]; simp [g]
  refine (hg_one ▸ hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with etaTP hlt
  have hne1 : etaTP ≠ 1 := (Set.mem_Iio.mp hlt).ne
  have hsubTP : 1 - etaTP ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hsubFP : 1 - etaFP ≠ 0 := sub_ne_zero.mpr hFP₁.ne'
  simp only [g, sum_pow_eq_div hne1]; field_simp; ring

private lemma hasSum_expectedDelayedTokens (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    HasSum (fun k : ℕ ↦
        ((k - r : ℕ) : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal)
      (etaTP ^ r * etaFP / (1 - etaFP)) := by
  let f : ℕ → ℝ :=
    fun k ↦ ((k - r : ℕ) : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal
  have htail : HasSum (fun j : ℕ ↦ f (r + j)) (etaTP ^ r * etaFP / (1 - etaFP)) := by
    have h := (hasSum_coe_mul_pow_mul_one_sub hFP₀ hFP₁).mul_left (etaTP ^ r)
    rw [mul_div_assoc'] at h
    refine h.congr_fun fun j ↦ ?_
    dsimp [f]
    rw [toReal_sprinterTokensPMF_of_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (Nat.le_add_right r j),
      Nat.add_sub_cancel_left]
    ring
  have hinit : (∑ k ∈ Finset.range r, f k) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    dsimp [f]; rw [Nat.sub_eq_zero_of_le (Finset.mem_range.mp hk).le, Nat.cast_zero, zero_mul]
  have hall := hasSum_of_hasSum_add f htail
  rwa [hinit, zero_add] at hall

/-- Summability of `((k - r : ℕ) : ℝ) * P(N_SPRINTER = k)` guarding `expectedDelayedTokens`. -/
theorem summable_expectedDelayedTokens (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    Summable fun k : ℕ ↦
      ((k - r : ℕ) : ℝ) * (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal :=
  (hasSum_expectedDelayedTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).summable

/-- Exact expected number `η_TP ^ r * η_FP / (1 - η_FP)` of unacceptable tokens accepted past the
`r`-th token (`𝔼[max(0, N_SPRINTER - r)]`). -/
theorem expectedDelayedTokens_eq (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedDelayedTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      etaTP ^ r * etaFP / (1 - etaFP) := by
  rw [expectedDelayedTokens_def]
  exact (hasSum_expectedDelayedTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).tsum_eq

/-- Whenever `η_FP ≤ 1 / 2`, the expected number of unacceptable tokens accepted past `r` never
exceeds `1`, uniformly across all `r : ℕ` and `η_TP ∈ [0, 1]`. -/
theorem expectedDelayedTokens_le_one_of_le_half (r : ℕ) (etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP_half : etaFP ≤ 1 / 2) :
    expectedDelayedTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ (by linarith) ≤ 1 := by
  rw [expectedDelayedTokens_eq, mul_div_assoc]
  have hsub_pos : 0 < 1 - etaFP := by linarith
  have hratio : etaFP / (1 - etaFP) ≤ 1 := (div_le_one hsub_pos).mpr (by linarith)
  exact (mul_le_mul (pow_le_one₀ hTP₀ hTP₁) hratio (div_nonneg hFP₀ hsub_pos.le)
    zero_le_one).trans_eq (one_mul 1)

/-- At `r = 5`, `η_TP = 1`, and `η_FP = 0`, `expectedSprinterTokens` equals `5`. -/
theorem expectedSprinterTokens_five_one_zero :
    expectedSprinterTokens 5 1 0 zero_le_one le_rfl le_rfl zero_lt_one = 5 := by
  rw [expectedSprinterTokens_one_tp]; norm_num

/-- At `r = 5`, `η_TP = 1`, and `η_FP = 1 / 2`, `expectedSprinterTokens` equals `6`. -/
theorem expectedSprinterTokens_five_one_half :
    expectedSprinterTokens 5 1 (1 / 2) zero_le_one le_rfl (by norm_num) (by norm_num) = 6 := by
  rw [expectedSprinterTokens_one_tp]; norm_num

/-! ### Expected stopping time, monotonicity, and false-positive latency gap -/

/-- Finite early-stopping contribution `∑_{k < r} t_d (k + 1) P(N_SPRINTER = k)` to the expected
stopping time for `η_TP < 1`. -/
theorem sum_expectedSprinterStoppingTime_lt (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP < 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    (∑ k ∈ Finset.range r, sprinterStoppingTime td k *
      (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ k).toReal) =
      td * ((etaTP - etaTP ^ r) / (1 - etaTP) - (r : ℝ) * etaTP ^ r + 1) := by
  let p := sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁
  have hcongr : ∀ k ∈ Finset.range r, sprinterStoppingTime td k * (p k).toReal =
      td * ((k : ℝ) * (p k).toReal) + td * (p k).toReal := fun k _ ↦ by
    rw [sprinterStoppingTime_apply]; ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_expectedSprinterTokens_lt r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁,
    sum_toReal_sprinterTokensPMF_lt r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁]
  ring

private lemma hasSum_expectedSprinterStoppingTime_ge_aux (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    HasSum (fun j : ℕ ↦ sprinterStoppingTime td (r + j) *
        (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (r + j)).toReal)
      (etaTP ^ r / (1 - etaFP) * td + (r : ℝ) * td * etaTP ^ r) := by
  have h1 := (hasSum_expectedSprinterTokens_ge_aux r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).mul_left td
  have h2 := (hasSum_toReal_sprinterTokensPMF_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).mul_left td
  have hsum := h1.add h2
  have hval : td * ((r : ℝ) * etaTP ^ r + etaTP ^ r * etaFP / (1 - etaFP)) + td * etaTP ^ r =
      etaTP ^ r / (1 - etaFP) * td + (r : ℝ) * td * etaTP ^ r := by
    have hsub : 1 - etaFP ≠ 0 := sub_ne_zero.mpr hFP₁.ne'
    field_simp; ring
  rw [hval] at hsum
  exact hsum.congr_fun fun j ↦ by rw [sprinterStoppingTime_apply]; ring

/-- Infinite late-stopping contribution `∑_{j ≥ 0} t_d (r + j + 1) P(N_SPRINTER = r + j)` to the
expected stopping time, equal to `(η_TP ^ r / (1 - η_FP)) * t_d + r * t_d * η_TP ^ r`. -/
theorem tsum_expectedSprinterStoppingTime_ge (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    (∑' j : ℕ, sprinterStoppingTime td (r + j) *
      (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ (r + j)).toReal) =
      etaTP ^ r / (1 - etaFP) * td + (r : ℝ) * td * etaTP ^ r :=
  (hasSum_expectedSprinterStoppingTime_ge_aux r td etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).tsum_eq

private lemma hasSum_expectedSprinterStoppingTime_aux (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    HasSum (fun k : ℕ ↦ sprinterStoppingTime td k *
        (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal)
      (td * (expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ + 1)) := by
  let p := sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁
  have hp_hasSum : HasSum (fun k : ℕ ↦ (p k).toReal) 1 := by
    have hpmf := hasSum_of_hasSum_add (fun k : ℕ ↦ (p k).toReal)
      (hasSum_toReal_sprinterTokensPMF_ge r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁)
    rwa [sum_toReal_sprinterTokensPMF_lt, sub_add_cancel] at hpmf
  have htok : HasSum (fun k : ℕ ↦ (k : ℝ) * (p k).toReal)
      (expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁) := by
    rw [expectedSprinterTokens_eq_sum_add]
    exact hasSum_expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁
  refine ((htok.add hp_hasSum).mul_left td).congr_fun fun k ↦ ?_
  rw [sprinterStoppingTime_apply]; ring

/-- Summability of `sprinterStoppingTime td k * P(N_SPRINTER = k)` guarding
`expectedSprinterStoppingTime`. -/
theorem summable_expectedSprinterStoppingTime (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    Summable fun k : ℕ ↦ sprinterStoppingTime td k *
      (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ k).toReal :=
  (hasSum_expectedSprinterStoppingTime_aux r td etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).summable

/-- Linearity-of-expectation bridge `𝔼[T_Stop] = t_d (𝔼[N_SPRINTER] + 1)` valid for all
`η_TP ∈ [0, 1]` and `η_FP ∈ [0, 1)`. -/
theorem expectedSprinterStoppingTime_eq_td_mul (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterStoppingTime r td etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      td * (expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ + 1) := by
  rw [expectedSprinterStoppingTime_def]
  exact (hasSum_expectedSprinterStoppingTime_aux r td etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁).tsum_eq

/-- Division-free expected stopping time formula
`𝔼[T_Stop] = t_d * (∑_{j < r} η_TP ^ j) + η_TP ^ r * t_d / (1 - η_FP)` valid across `η_TP ∈ [0, 1]`
and `η_FP ∈ [0, 1)`. -/
theorem expectedSprinterStoppingTime_eq_sum_add (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterStoppingTime r td etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁ =
      td * (∑ j ∈ Finset.range r, etaTP ^ j) + etaTP ^ r * td / (1 - etaFP) := by
  have hsub : 1 - etaFP ≠ 0 := sub_ne_zero.mpr hFP₁.ne'
  have hpow := mul_sum_pow_add_one etaTP r
  rw [expectedSprinterStoppingTime_eq_td_mul, expectedSprinterTokens_eq_sum_add]
  have hlin : etaTP * (∑ j ∈ Finset.range r, etaTP ^ j) + etaTP ^ r * etaFP / (1 - etaFP) + 1 =
      (∑ j ∈ Finset.range r, etaTP ^ j) + etaTP ^ r + etaTP ^ r * etaFP / (1 - etaFP) := by
    linarith
  rw [hlin]; field_simp; ring

/-- Closed-form expected stopping time
`𝔼[T_Stop] = (1 - η_TP ^ r) * t_d / (1 - η_TP) + η_TP ^ r * t_d / (1 - η_FP)` for
`η_TP, η_FP ∈ [0, 1)`. -/
theorem expectedSprinterStoppingTime_eq (r : ℕ) (td etaTP etaFP : ℝ)
    (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP < 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterStoppingTime r td etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ =
      (1 - etaTP ^ r) * td / (1 - etaTP) + etaTP ^ r * td / (1 - etaFP) := by
  have hsubTP : 1 - etaTP ≠ 0 := sub_ne_zero.mpr hTP₁.ne'
  have hdecomp := (hasSum_of_hasSum_add
    (fun k : ℕ ↦ sprinterStoppingTime td k *
      (sprinterTokensPMF r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ k).toReal)
    (hasSum_expectedSprinterStoppingTime_ge_aux r td etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁)).tsum_eq
  rw [expectedSprinterStoppingTime_def, hdecomp,
    sum_expectedSprinterStoppingTime_lt r td etaTP etaFP hTP₀ hTP₁ hFP₀ hFP₁,
    ← (hasSum_expectedSprinterStoppingTime_ge_aux r td etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁).tsum_eq,
    tsum_expectedSprinterStoppingTime_ge r td etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁]
  field_simp; ring

/-- Boundary value `𝔼[T_Stop] = r * t_d + t_d / (1 - η_FP)` at `η_TP = 1`. -/
theorem expectedSprinterStoppingTime_one_tp (r : ℕ) (td etaFP : ℝ)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) :
    expectedSprinterStoppingTime r td 1 etaFP zero_le_one le_rfl hFP₀ hFP₁ =
      (r : ℝ) * td + td / (1 - etaFP) := by
  rw [expectedSprinterStoppingTime_eq_sum_add]; simp [mul_comm td (r : ℝ)]

/-- For `0 ≤ t_d`, the expected stopping time `𝔼[T_Stop]` is monotone nondecreasing in `η_FP` on
`[0, 1)`. -/
theorem expectedSprinterStoppingTime_mono_fp (r : ℕ) {td etaTP etaFP₁ etaFP₂ : ℝ}
    (htd : 0 ≤ td) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    (hFP₁₀ : 0 ≤ etaFP₁) (hFP₁₁ : etaFP₁ < 1)
    (hFP₂₀ : 0 ≤ etaFP₂) (hFP₂₁ : etaFP₂ < 1) (hFP : etaFP₁ ≤ etaFP₂) :
    expectedSprinterStoppingTime r td etaTP etaFP₁ hTP₀ hTP₁ hFP₁₀ hFP₁₁ ≤
      expectedSprinterStoppingTime r td etaTP etaFP₂ hTP₀ hTP₁ hFP₂₀ hFP₂₁ := by
  rw [expectedSprinterStoppingTime_eq_sum_add, expectedSprinterStoppingTime_eq_sum_add]
  exact add_le_add_right
    (div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hTP₀ r) htd) (sub_pos.mpr hFP₂₁)
      (sub_le_sub_left hFP 1)) _

/-- For `0 ≤ t_d`, the expected stopping time `𝔼[T_Stop]` is monotone nondecreasing in `η_TP` on
`[0, 1]`. -/
theorem expectedSprinterStoppingTime_mono_tp (r : ℕ) {td etaTP₁ etaTP₂ etaFP : ℝ}
    (htd : 0 ≤ td) (hTP₁₀ : 0 ≤ etaTP₁) (hTP₁₁ : etaTP₁ ≤ 1)
    (hTP₂₀ : 0 ≤ etaTP₂) (hTP₂₁ : etaTP₂ ≤ 1)
    (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1) (hTP : etaTP₁ ≤ etaTP₂) :
    expectedSprinterStoppingTime r td etaTP₁ etaFP hTP₁₀ hTP₁₁ hFP₀ hFP₁ ≤
      expectedSprinterStoppingTime r td etaTP₂ etaFP hTP₂₀ hTP₂₁ hFP₀ hFP₁ := by
  rw [expectedSprinterStoppingTime_eq_sum_add, expectedSprinterStoppingTime_eq_sum_add]
  have hterm1 : td * (∑ j ∈ Finset.range r, etaTP₁ ^ j) ≤ td * ∑ j ∈ Finset.range r, etaTP₂ ^ j :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hTP₁₀ hTP j) htd
  have hterm2 : etaTP₁ ^ r * td / (1 - etaFP) ≤ etaTP₂ ^ r * td / (1 - etaFP) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hTP₁₀ hTP r)
      (div_nonneg htd (sub_pos.mpr hFP₁).le)
  exact add_le_add hterm1 hterm2

/-- Whenever `0 ≤ t_d` and `η_FP ≤ 1 / 2`, the additional expected stopping time relative to a
zero-false-positive verifier (`η_FP = 0`) never exceeds `t_d`. -/
theorem expectedSprinterStoppingTime_gap_le_td (r : ℕ) (td etaTP etaFP : ℝ)
    (htd : 0 ≤ td) (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP ≤ 1)
    (hFP₀ : 0 ≤ etaFP) (hFP_half : etaFP ≤ 1 / 2) :
    expectedSprinterStoppingTime r td etaTP etaFP hTP₀ hTP₁ hFP₀ (by linarith) -
        expectedSprinterStoppingTime r td etaTP 0 hTP₀ hTP₁ le_rfl zero_lt_one ≤ td := by
  have hdiff : expectedSprinterStoppingTime r td etaTP etaFP hTP₀ hTP₁ hFP₀ (by linarith) -
      expectedSprinterStoppingTime r td etaTP 0 hTP₀ hTP₁ le_rfl zero_lt_one =
      td * expectedDelayedTokens r etaTP etaFP hTP₀ hTP₁ hFP₀ (by linarith) := by
    rw [expectedSprinterStoppingTime_eq_td_mul, expectedSprinterStoppingTime_eq_td_mul,
      expectedSprinterTokens_eq_sum_add, expectedSprinterTokens_eq_sum_add,
      expectedDelayedTokens_eq, mul_zero, zero_div, add_zero]; ring
  rw [hdiff]
  exact mul_le_of_le_one_right htd
    (expectedDelayedTokens_le_one_of_le_half r etaTP etaFP hTP₀ hTP₁ hFP₀ hFP_half)

/-- At `r = 5`, `t_d = 1 / 10`, `η_TP = 1`, and `η_FP = 0`, `expectedSprinterStoppingTime` equals
`3 / 5`. -/
theorem expectedSprinterStoppingTime_five_tenth_one_zero :
    expectedSprinterStoppingTime 5 (1 / 10) 1 0 zero_le_one le_rfl le_rfl zero_lt_one = 3 / 5 := by
  rw [expectedSprinterStoppingTime_one_tp]; norm_num

/-- At `r = 5`, `t_d = 1 / 10`, `η_TP = 1`, and `η_FP = 1 / 2`, `expectedSprinterStoppingTime`
equals `7 / 10`. -/
theorem expectedSprinterStoppingTime_five_tenth_one_half :
    expectedSprinterStoppingTime 5 (1 / 10) 1 (1 / 2)
      zero_le_one le_rfl (by norm_num) (by norm_num) = 7 / 10 := by
  rw [expectedSprinterStoppingTime_one_tp]; norm_num

/-! ### Computational FLOPs comparison and non-degenerate domain witness -/

/-- Exact per-round computational FLOPs difference
`SD-Flops(γ) - SPRINTER-Flops(γ) = (γ - 1) F_t - γ F_v` between parallel Speculative Decoding and
sequential *SPRINTER* verification over `γ` draft tokens. -/
theorem sdFlops_sub_sprinterFlops (gamma Fd Ft Fv : ℝ) :
    sdFlops gamma Fd Ft - sprinterFlops gamma Fd Ft Fv = (gamma - 1) * Ft - gamma * Fv := by
  rw [sdFlops_apply, sprinterFlops_apply]; ring

/-- When verifier FLOPs are negligible (`F_v = 0`), *SPRINTER* saves `(γ - 1) F_t` FLOPs per round
relative to standard Speculative Decoding. -/
theorem sdFlops_sub_sprinterFlops_zero_verifier (gamma Fd Ft : ℝ) :
    sdFlops gamma Fd Ft - sprinterFlops gamma Fd Ft 0 = (gamma - 1) * Ft := by
  rw [sdFlops_sub_sprinterFlops]; ring

/-- *SPRINTER* uses strictly fewer FLOPs than standard Speculative Decoding whenever total verifier
cost `γ F_v` is strictly less than saved target-model cost `(γ - 1) F_t`. -/
theorem sprinterFlops_lt_sdFlops (Fd : ℝ) {gamma Ft Fv : ℝ} (h : gamma * Fv < (gamma - 1) * Ft) :
    sprinterFlops gamma Fd Ft Fv < sdFlops gamma Fd Ft := by
  have hpos : 0 < sdFlops gamma Fd Ft - sprinterFlops gamma Fd Ft Fv := by
    rw [sdFlops_sub_sprinterFlops]; linarith
  linarith

/-- Non-degenerate interior parameter instantiation (`r = 5`, `η_TP = 4 / 5`, `η_FP = 1 / 5`,
`t_d = 1 / 10`, `γ = 5`, `F_d = 8`, `F_t = 64`, `F_v = 1`) jointly satisfying all standing
hypotheses in `(0, 1)` with bounded delayed-token excess, bounded stopping-time gap, and strict
FLOPs savings. -/
theorem sprinter_intended_domain_witness :
    ∃ (r : ℕ) (etaTP etaFP td gamma Fd Ft Fv : ℝ)
      (hTP₀ : 0 ≤ etaTP) (hTP₁ : etaTP < 1) (hFP₀ : 0 ≤ etaFP) (hFP₁ : etaFP < 1),
      0 < r ∧ 0 < etaTP ∧ 0 < etaFP ∧ etaFP ≤ 1 / 2 ∧ 0 < td ∧ 1 < gamma ∧ 0 < Fv ∧ Fv < Fd ∧
      Fd < Ft ∧ expectedSprinterTokens r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ =
        (etaTP - etaTP ^ r) / (1 - etaTP) + etaTP ^ r / (1 - etaFP) ∧
      expectedDelayedTokens r etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ ≤ 1 ∧
      expectedSprinterStoppingTime r td etaTP etaFP hTP₀ hTP₁.le hFP₀ hFP₁ -
        expectedSprinterStoppingTime r td etaTP 0 hTP₀ hTP₁.le le_rfl zero_lt_one ≤ td ∧
      sprinterFlops gamma Fd Ft Fv < sdFlops gamma Fd Ft :=
  ⟨5, 4 / 5, 1 / 5, 1 / 10, 5, 8, 64, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    expectedSprinterTokens_eq 5 (4 / 5) (1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    expectedDelayedTokens_le_one_of_le_half 5 (4 / 5) (1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    expectedSprinterStoppingTime_gap_le_td 5 (1 / 10) (4 / 5) (1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sprinterFlops_lt_sdFlops 8 (by norm_num)⟩

end Papers.arxiv_2502_04557
