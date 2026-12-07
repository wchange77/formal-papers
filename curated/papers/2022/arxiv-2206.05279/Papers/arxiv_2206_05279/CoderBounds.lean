module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Kang, Shanzhao Qiu, Shifeng Zhang,
Zhenguo Li, Shutao Xia, "PILC: Practical Image Lossless Compression with an End-to-end GPU
Oriented Neural Framework", arXiv:2206.05279 (v1), https://arxiv.org/abs/2206.05279.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_05279.CoderStream
public import Papers.arxiv_2206_05279.CrossEntropy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ANS-AI Rate and Memory Bounds (`arXiv:2206.05279v1`)

Formalization of Appendix A.1 (Lemma 1, Equations (14)–(16)) and Appendix A.2 (Lemma 2,
Corollary 2.1, Corollary 2.2) of Ning Kang, Shanzhao Qiu, Shifeng Zhang, Zhenguo Li, and
Shutao Xia, *PILC: Practical Image Lossless Compression with an End-to-end GPU Oriented Neural
Framework* (`arXiv:2206.05279v1`):

1. **Appendix A.1 — Bits-Per-Dimension (BPD) Overhead Bound (`Lemma 1`, Equations (14)–(16))**:
   Formalization of the Shannon BPD lower bound `ransEntropyBound` (, bridged
   both to `shannonEntropyBase2` and to `InformationTheory.pmfEntropyBase 2` on the canonical
   `PMF (Fin X)` carrier `quantizedPmfToPmf`), the expected ANS-AI bit rate `bpdAnsAi`
   (, bridged to the exact integer bit count `ansAiBitCount` pushed by
   Algorithm 3 via `bpdAnsAi_eq_expected_ansAiBitCount`), every step of the
   Riemann-sum-to-integral upper-bound chain (`bpdAnsAi_le_double_sum`,
   `bpdAnsAi_double_sum_eq`, `sum_logb_two_Ico_le_integral`,
   `integral_logb_two_two_pow_div_two_pow`, `bpdAnsAi_le_closed_form`), and the sharp worst-case
   overhead bound $\mathrm{BPD}(\text{ANS-AI}) - \mathrm{BPD}(\text{rANS}) \le 2 - \log_2 e$
   (`bpdAnsAi_sub_ransEntropyBound_le`, `bpdAnsAi_sub_uniquelyDecodable_code_le`, and
   `bpdAnsAi_sub_uniquelyDecodable_blockRate_le`).
2. **Appendix A.2 — Memory Consumption & 16-Bit Table Range Bounds (`Lemma 2`,
   `Corollary 2.1`, `Corollary 2.2`)**:
   Proof of the 16-bit unsigned integer range $0 < \delta < 2^{16}$ for $M \le 12$ and
   $P_x \in [1, 2^{M-1})$ (`ansAiDelta_pos_and_lt_two_pow_sixteen`), the 16-bit signed integer
   range $-2^{15} \le \delta < 2^{15}$ for $M \le 11$ and $P_x \in [1, 2^M)$
   (`ansAiDelta_mem_Ico_signed_sixteen`), hardware bit-width bounds for $\phi$, $B$, and $N$, and
   the table memory footprint formulas `ansAiEncodeTableBytes D X = 4 * D * X`,
   `ansAiDecodeTableBytes D M = D * 2 ^ (M + 2)`, and
   `ansAiAltDecodeTableBytes D M X = D * 2 ^ M + 4 * D * X`.

## Main declarations

- `Papers.arxiv_2206_05279.quantizedPmfToPmf`,
  `Papers.arxiv_2206_05279.ransEntropyBound`, `Papers.arxiv_2206_05279.ransEntropyBound_eq`,
  `Papers.arxiv_2206_05279.ransEntropyBound_eq_shannonEntropyBase2`,
  `Papers.arxiv_2206_05279.ransEntropyBound_eq_pmfEntropyBase`,
  `Papers.arxiv_2206_05279.bpdAnsAi`,
  `Papers.arxiv_2206_05279.bpdAnsAi_eq_expected_ansAiBitCount`,
  `Papers.arxiv_2206_05279.bpdAnsAi_le_integral_bound`,
  `Papers.arxiv_2206_05279.bpdAnsAi_le_closed_form`,
  `Papers.arxiv_2206_05279.bpdAnsAi_sub_ransEntropyBound_le`,
  `Papers.arxiv_2206_05279.bpdAnsAi_sub_uniquelyDecodable_code_le`,
  `Papers.arxiv_2206_05279.bpdAnsAi_sub_uniquelyDecodable_blockRate_le`.
- `Papers.arxiv_2206_05279.ansAiDelta_pos_and_lt_two_pow_sixteen`,
  `Papers.arxiv_2206_05279.ansAiDelta_mem_Ico_signed_sixteen`,
  `Papers.arxiv_2206_05279.ansAiDelta_signed_sixteen_sharp_at_twelve`,
  `Papers.arxiv_2206_05279.ansAiEncodeTableBytes`,
  `Papers.arxiv_2206_05279.ansAiDecodeTableBytes`,
  `Papers.arxiv_2206_05279.ansAiAltDecodeTableBytes`,
  `Papers.arxiv_2206_05279.ansAiPhi_lt_two_pow_succ`,
  `Papers.arxiv_2206_05279.ansAiPhi_lt_two_pow_sixteen`,
  `Papers.arxiv_2206_05279.ansAiDecodeSymbol_lt_two_pow_eight`,
  `Papers.arxiv_2206_05279.ansAiDecodeBitCount_lt_two_pow_eight`,
  `Papers.arxiv_2206_05279.ansAiDecodeBaseState_lt_two_pow_sixteen`,
  `Papers.arxiv_2206_05279.ansAi_memory_bounds_cor2_2`.

## Source correspondence

In `arxiv.tex`:
- Appendix A.1 (, , Equation (16), Lemma 1, lines
  1083–1116):
  `ransEntropyBound`, `ransEntropyBound_eq`, `ransEntropyBound_eq_shannonEntropyBase2`,
  `ransEntropyBound_eq_pmfEntropyBase`, `bpdAnsAi`, `floor_logb_two_div_eq_ansAiBitCount`,
  `bpdAnsAi_eq_expected_ansAiBitCount`, `bpdAnsAi_le_double_sum`, `bpdAnsAi_double_sum_eq`,
  `sum_logb_two_Ico_le_integral`, `integral_logb_two_two_pow_div_two_pow`,
  `bpdAnsAi_le_integral_bound`, `bpdAnsAi_le_closed_form`,
  `bpdAnsAi_sub_ransEntropyBound_le`, `bpdAnsAi_sub_uniquelyDecodable_code_le`,
  `bpdAnsAi_sub_uniquelyDecodable_blockRate_le`.
- Appendix A.2 (, , Corollary 2.2,
  lines 1120–1149) and Section 3.2 (lines 464, 481):
  `ansAiDelta_pos_and_lt_two_pow_sixteen`, `ansAiDeltaNat_pos_and_lt_two_pow_sixteen`,
  `ansAiDelta_mem_Ico_signed_sixteen`, `ansAiDelta_signed_sixteen_sharp_at_twelve`,
  `ansAiEncodeTableBytes`, `ansAiDecodeTableBytes`, `ansAiAltDecodeTableBytes`,
  `ansAiPhi_lt_two_pow_succ`, `ansAiPhi_lt_two_pow_sixteen`,
  `ansAiDecodeSymbol_lt_two_pow_eight`, `ansAiDecodeBitCount_lt_two_pow_eight`,
  `ansAiDecodeBaseState_lt_two_pow_sixteen`, `ansAi_memory_bounds_cor2_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05279

open scoped BigOperators ENNReal NNReal Interval
open Finset intervalIntegral MeasureTheory

/-! ### Appendix A.1: BPD Loss Bound for ANS-AI (Equations (14)–(16) and Lemma 1) -/

/-- Canonical `PMF (Fin X)` associated with a quantized probability mass function `P : Fin X → ℕ`
satisfying `∑ x, P x = 2 ^ M`, assigning probability `P x / 2 ^ M` to each symbol `x`. -/
noncomputable def quantizedPmfToPmf {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hsum : ∑ x : Fin X, P x = 2 ^ M) : PMF (Fin X) :=
  PMF.ofFintype (fun x : Fin X ↦ (((P x : ℝ≥0) / (2 : ℝ≥0) ^ M : ℝ≥0) : ℝ≥0∞)) (by
    have hsum_nn : ∑ x : Fin X, (P x : ℝ≥0) / (2 : ℝ≥0) ^ M = 1 := by
      rw [← Finset.sum_div]
      have hsum' : ∑ x : Fin X, (P x : ℝ≥0) = (2 : ℝ≥0) ^ M := by exact_mod_cast hsum
      rw [hsum', div_self (by positivity)]
    simpa using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hsum_nn)

/-- Real-valued probability evaluation of `quantizedPmfToPmf`. -/
@[simp, grind =]
lemma quantizedPmfToPmf_toReal {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hsum : ∑ x : Fin X, P x = 2 ^ M) (x : Fin X) :
    (quantizedPmfToPmf M P hsum x).toReal = (P x : ℝ) / (2 : ℝ) ^ M := by
  unfold quantizedPmfToPmf
  rw [PMF.ofFintype_apply, ENNReal.coe_toReal]
  norm_cast

/-- Shannon entropy lower bound for the expected bits-per-dimension of rANS on a quantized
distribution $p(x = i) = P_i / 2^M$ (, Equation (14), line 1094):
$$\frac{\sum_i P_i \log_2 (2^M / P_i)}{2^M}.$$ -/
noncomputable def ransEntropyBound {X : ℕ} (M : ℕ) (P : Fin X → ℕ) : ℝ :=
  (∑ i : Fin X, (P i : ℝ) * Real.logb 2 ((2 : ℝ) ^ M / (P i : ℝ))) / (2 : ℝ) ^ M

/-- Definitional unfolding of `ransEntropyBound`. -/
lemma ransEntropyBound_def {X : ℕ} (M : ℕ) (P : Fin X → ℕ) :
    ransEntropyBound M P =
      (∑ i : Fin X, (P i : ℝ) * Real.logb 2 ((2 : ℝ) ^ M / (P i : ℝ))) / (2 : ℝ) ^ M := by
  unfold ransEntropyBound
  rfl

/-- Exact equality between `ransEntropyBound M P` and `shannonEntropyBase2` applied to the
normalized quantized probability mass function $i \mapsto P_i / 2^M$. -/
theorem ransEntropyBound_eq_shannonEntropyBase2 {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) :
    ransEntropyBound M P =
      shannonEntropyBase2 (fun i : Fin X ↦ (P i : ℝ) / (2 : ℝ) ^ M) := by
  rw [ransEntropyBound_def, shannonEntropyBase2_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hPi : (0 : ℝ) < (P i : ℝ) := by exact_mod_cast hP i
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [Real.logb_div h2M.ne' hPi.ne', Real.logb_div hPi.ne' h2M.ne']
  ring

/-- Bridge between `ransEntropyBound M P` and `InformationTheory.pmfEntropyBase 2` on the
canonical probability mass function `quantizedPmfToPmf M P hsum`. -/
theorem ransEntropyBound_eq_pmfEntropyBase {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ x : Fin X, P x = 2 ^ M) :
    ransEntropyBound M P = InformationTheory.pmfEntropyBase 2 (quantizedPmfToPmf M P hsum) := by
  rw [ransEntropyBound_eq_shannonEntropyBase2 M P hP, ← pmfShannonEntropyBase2_eq_pmfEntropyBase,
    pmfShannonEntropyBase2_def]
  refine congrArg shannonEntropyBase2 (funext fun x ↦ ?_)
  rw [quantizedPmfToPmf_toReal]

/-- Equation (14) (, lines 1094–1095): when $P_i \ge 1$ for all $i$ and
$\sum_i P_i = 2^M$,
$$\frac{\sum_i P_i \log_2 (2^M / P_i)}{2^M} = M - \frac{\sum_i P_i \log_2 P_i}{2^M}.$$ -/
theorem ransEntropyBound_eq {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M) :
    ransEntropyBound M P =
      (M : ℝ) - (∑ i : Fin X, (P i : ℝ) * Real.logb 2 (P i : ℝ)) / (2 : ℝ) ^ M := by
  rw [ransEntropyBound_def]
  have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hsum_real : ∑ i : Fin X, (P i : ℝ) = (2 : ℝ) ^ M := by exact_mod_cast hsum
  have hlog2M : Real.logb 2 ((2 : ℝ) ^ M) = (M : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hterm : ∀ i : Fin X,
      (P i : ℝ) * Real.logb 2 ((2 : ℝ) ^ M / (P i : ℝ)) =
        (P i : ℝ) * (M : ℝ) - (P i : ℝ) * Real.logb 2 (P i : ℝ) := by
    intro i
    have hPi_ne : (P i : ℝ) ≠ 0 := by
      have := hP i
      positivity
    rw [Real.logb_div h2M_ne hPi_ne, hlog2M, mul_sub]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_real, sub_div,
    mul_div_cancel_left₀ (M : ℝ) h2M_ne]

/-- Expected bits-per-dimension pushed by ANS-AI encoding over uniform states
$j \in [2^M, 2^{M+1})$ and symbol probabilities $P_i / 2^M$ (, Equation (15),
line 1104):
$$\mathrm{BPD}(\text{ANS-AI}) = \sum_{j \in [2^M, 2^{M+1})}
  \frac{\sum_i P_i \lfloor \log_2 (j / P_i) \rfloor / 2^M}{2^M}.$$ -/
noncomputable def bpdAnsAi {X : ℕ} (M : ℕ) (P : Fin X → ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)),
    (∑ i : Fin X, (P i : ℝ) * (⌊Real.logb 2 ((j : ℝ) / (P i : ℝ))⌋ : ℝ) / (2 : ℝ) ^ M) /
      (2 : ℝ) ^ M

/-- Definitional unfolding of `bpdAnsAi`. -/
lemma bpdAnsAi_def {X : ℕ} (M : ℕ) (P : Fin X → ℕ) :
    bpdAnsAi M P =
      ∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)),
        (∑ i : Fin X, (P i : ℝ) * (⌊Real.logb 2 ((j : ℝ) / (P i : ℝ))⌋ : ℝ) / (2 : ℝ) ^ M) /
          (2 : ℝ) ^ M := by
  unfold bpdAnsAi
  rfl

/-- For every state $j \in [2^M, 2^{M+1})$ and symbol mass $1 \le P_i \le 2^M$, the floor term
$\lfloor \log_2 (j / P_i) \rfloor$ in Equation (15) equals the exact ANS-AI bit count
`ansAiBitCount M (P i) j` pushed by Algorithm 3. -/
theorem floor_logb_two_div_eq_ansAiBitCount {M Px j : ℕ}
    (hPx_pos : 1 ≤ Px) (hPx_le : Px ≤ 2 ^ M)
    (hj_lo : 2 ^ M ≤ j) (hj_hi : j < 2 ^ (M + 1)) :
    ⌊Real.logb 2 ((j : ℝ) / (Px : ℝ))⌋ = (ansAiBitCount M Px j : ℤ) := by
  set b := ansAiBitCount M Px j
  obtain ⟨hlo, hhi⟩ := ansAi_mul_two_pow_bitCount_bounds hPx_pos hPx_le hj_lo hj_hi
  have hPx_real_pos : (0 : ℝ) < (Px : ℝ) := by positivity
  have hdiv_lo : (2 : ℝ) ^ b ≤ (j : ℝ) / (Px : ℝ) := by
    rw [le_div_iff₀ hPx_real_pos, mul_comm]
    exact_mod_cast hlo
  have hdiv_hi : (j : ℝ) / (Px : ℝ) < (2 : ℝ) ^ (b + 1) := by
    rw [div_lt_iff₀ hPx_real_pos]
    have hhi_real : (j : ℝ) < ((Px : ℝ) * 2) * (2 : ℝ) ^ b := by exact_mod_cast hhi
    calc (j : ℝ) < ((Px : ℝ) * 2) * (2 : ℝ) ^ b := hhi_real
      _ = (2 : ℝ) ^ (b + 1) * (Px : ℝ) := by
        rw [pow_succ]
        ring
  have hdiv_pos : (0 : ℝ) < (j : ℝ) / (Px : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    linarith
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · calc (b : ℝ) = Real.logb 2 ((2 : ℝ) ^ b) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ ≤ Real.logb 2 ((j : ℝ) / (Px : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv_lo
  · calc Real.logb 2 ((j : ℝ) / (Px : ℝ))
        < Real.logb 2 ((2 : ℝ) ^ (b + 1)) := by
          apply Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)
          · exact Set.mem_Ioi.mpr hdiv_pos
          · exact Set.mem_Ioi.mpr (by positivity)
          · exact hdiv_hi
      _ = (b : ℝ) + 1 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
          push_cast
          rfl

/-- Exact operational identity showing that `bpdAnsAi M P` equals the expected bit count
`(ansAiEncodeStep M P i j).1 = ansAiBitCount M (P i) j` pushed by Algorithm 3 over states
$j \in [2^M, 2^{M+1})$ and symbol probabilities $P_i / 2^M$. -/
theorem bpdAnsAi_eq_expected_ansAiBitCount {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M) :
    bpdAnsAi M P =
      ∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)),
        (∑ i : Fin X, (P i : ℝ) * (ansAiBitCount M (P i) j : ℝ) / (2 : ℝ) ^ M) /
          (2 : ℝ) ^ M := by
  rw [bpdAnsAi_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : P i ≤ 2 ^ M := by
    calc P i ≤ ∑ x : Fin X, P x :=
          Finset.single_le_sum (fun x _ ↦ Nat.zero_le (P x)) (Finset.mem_univ i)
      _ = 2 ^ M := hsum
  rw [floor_logb_two_div_eq_ansAiBitCount (hP i) hle hj.1 hj.2, Int.cast_natCast]

/-- Equation (15), Step 1 (, line 1105): dropping the floor gives
$$\mathrm{BPD}(\text{ANS-AI}) \le
  \frac{\sum_{j \in [2^M, 2^{M+1})} \sum_i P_i \log_2 (j / P_i)}{2^{2M}}.$$ -/
theorem bpdAnsAi_le_double_sum {X : ℕ} (M : ℕ) (P : Fin X → ℕ) :
    bpdAnsAi M P ≤
      (∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)),
        ∑ i : Fin X, (P i : ℝ) * Real.logb 2 ((j : ℝ) / (P i : ℝ))) / (2 : ℝ) ^ (2 * M) := by
  have hpow : (2 : ℝ) ^ (2 * M) = (2 : ℝ) ^ M * (2 : ℝ) ^ M := by rw [two_mul, pow_add]
  rw [bpdAnsAi_def, hpow, ← div_div]
  simp_rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)

/-- Equation (15), Step 2 (, line 1106): when $P_i \ge 1$ and
$\sum_i P_i = 2^M$, expanding $\log_2 (j / P_i) = \log_2 j - \log_2 P_i$ yields
$$\frac{\sum_{j \in [2^M, 2^{M+1})} \sum_i P_i \log_2 (j / P_i)}{2^{2M}} =
  \frac{\sum_{j \in [2^M, 2^{M+1})} \log_2 j}{2^M} -
  \frac{\sum_i P_i \log_2 P_i}{2^M}.$$ -/
theorem bpdAnsAi_double_sum_eq {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M) :
    (∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)),
        ∑ i : Fin X, (P i : ℝ) * Real.logb 2 ((j : ℝ) / (P i : ℝ))) / (2 : ℝ) ^ (2 * M) =
      (∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)), Real.logb 2 (j : ℝ)) / (2 : ℝ) ^ M -
        (∑ i : Fin X, (P i : ℝ) * Real.logb 2 (P i : ℝ)) / (2 : ℝ) ^ M := by
  have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hsum_real : ∑ i : Fin X, (P i : ℝ) = (2 : ℝ) ^ M := by exact_mod_cast hsum
  have hinner : ∀ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)),
       ∑ i : Fin X, (P i : ℝ) * Real.logb 2 ((j : ℝ) / (P i : ℝ)) =
        (2 : ℝ) ^ M * Real.logb 2 (j : ℝ) -
          ∑ i : Fin X, (P i : ℝ) * Real.logb 2 (P i : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have : 0 < 2 ^ M := Nat.two_pow_pos M
      have : 0 < j := by omega
      positivity
    have hterm : ∀ i : Fin X,
        (P i : ℝ) * Real.logb 2 ((j : ℝ) / (P i : ℝ)) =
          (P i : ℝ) * Real.logb 2 (j : ℝ) - (P i : ℝ) * Real.logb 2 (P i : ℝ) := by
      intro i
      have hPi_ne : (P i : ℝ) ≠ 0 := by
        have := hP i
        positivity
      rw [Real.logb_div (ne_of_gt hj_pos) hPi_ne, mul_sub]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_real]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Ico]
  have hcard : ((2 ^ (M + 1) - 2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by
    have : 2 ^ (M + 1) - 2 ^ M = 2 ^ M := by
      rw [Nat.pow_succ]
      omega
    rw [this]
    push_cast
    rfl
  have hpow : (2 : ℝ) ^ (2 * M) = (2 : ℝ) ^ M * (2 : ℝ) ^ M := by rw [two_mul, pow_add]
  rw [nsmul_eq_mul, hcard, hpow]
  field_simp

/-- Equation (15), Step 3 (, line 1107): by monotonicity of $\log_2$ on
$[2^M, 2^{M+1}]$,
$$\sum_{j \in [2^M, 2^{M+1})} \log_2 j \le \int_{2^M}^{2^{M+1}} \log_2 x \, dx.$$ -/
theorem sum_logb_two_Ico_le_integral (M : ℕ) :
    ∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)), Real.logb 2 (j : ℝ) ≤
      ∫ x in (2 : ℝ) ^ M..(2 : ℝ) ^ (M + 1), Real.logb 2 x := by
  have hab : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ M)
  have hmono : MonotoneOn Real.log (Set.Icc ((2 ^ M : ℕ) : ℝ) ((2 ^ (M + 1) : ℕ) : ℝ)) := by
    apply Real.strictMonoOn_log.monotoneOn.mono
    intro x hx
    rw [Set.mem_Icc] at hx
    rw [Set.mem_Ioi]
    have : (0 : ℝ) < ((2 ^ M : ℕ) : ℝ) := by positivity
    linarith
  have hlog_le := hmono.sum_le_integral_Ico hab
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [← Finset.sum_div, intervalIntegral.integral_div]
  have hbounds : (∫ x in (2 : ℝ) ^ M..(2 : ℝ) ^ (M + 1), Real.log x) =
      ∫ x in ((2 ^ M : ℕ) : ℝ)..((2 ^ (M + 1) : ℕ) : ℝ), Real.log x := by
    push_cast
    rfl
  rw [hbounds]
  exact div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)

/-- Equation (15), Step 4 (, line 1108): exact evaluation of the integral
upper bound,
$$\frac{\int_{2^M}^{2^{M+1}} \log_2 x \, dx}{2^M} = M + 2 - \log_2 e.$$ -/
theorem integral_logb_two_two_pow_div_two_pow (M : ℕ) :
    (∫ x in (2 : ℝ) ^ M..(2 : ℝ) ^ (M + 1), Real.logb 2 x) / (2 : ℝ) ^ M =
      (M : ℝ) + 2 - Real.logb 2 (Real.exp 1) := by
  have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hlog2_ne : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  unfold Real.logb
  rw [intervalIntegral.integral_div, integral_log, Real.log_exp,
    Real.log_pow, Real.log_pow, pow_succ]
  push_cast
  field_simp
  ring

/-- Equation (15), integral inequality (, line 1107): when $P_i \ge 1$ and
$\sum_i P_i = 2^M$,
$$\mathrm{BPD}(\text{ANS-AI}) \le \frac{\int_{2^M}^{2^{M+1}} \log_2 x \, dx}{2^M} -
  \frac{\sum_i P_i \log_2 P_i}{2^M}.$$ -/
theorem bpdAnsAi_le_integral_bound {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M) :
    bpdAnsAi M P ≤
      (∫ x in (2 : ℝ) ^ M..(2 : ℝ) ^ (M + 1), Real.logb 2 x) / (2 : ℝ) ^ M -
        (∑ i : Fin X, (P i : ℝ) * Real.logb 2 (P i : ℝ)) / (2 : ℝ) ^ M := by
  have h1 := bpdAnsAi_le_double_sum M P
  rw [bpdAnsAi_double_sum_eq M P hP hsum] at h1
  have h2 : (∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)), Real.logb 2 (j : ℝ)) / (2 : ℝ) ^ M ≤
      (∫ x in (2 : ℝ) ^ M..(2 : ℝ) ^ (M + 1), Real.logb 2 x) / (2 : ℝ) ^ M :=
    div_le_div_of_nonneg_right (sum_logb_two_Ico_le_integral M) (by positivity)
  linarith

/-- Equation (15), closed-form upper bound (, line 1108): when $P_i \ge 1$
and $\sum_i P_i = 2^M$,
$$\mathrm{BPD}(\text{ANS-AI}) \le M + 2 - \log_2 e - \frac{\sum_i P_i \log_2 P_i}{2^M}.$$ -/
theorem bpdAnsAi_le_closed_form {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M) :
    bpdAnsAi M P ≤
      (M : ℝ) + 2 - Real.logb 2 (Real.exp 1) -
        (∑ i : Fin X, (P i : ℝ) * Real.logb 2 (P i : ℝ)) / (2 : ℝ) ^ M := by
  have h := bpdAnsAi_le_integral_bound M P hP hsum
  rwa [integral_logb_two_two_pow_div_two_pow M] at h

/-- Equation (16) and Lemma 1 against the Shannon lower bound `ransEntropyBound M P`
(Appendix A.1, lines 1083–1116): when $P_i \ge 1$ and $\sum_i P_i = 2^M$,
$$\mathrm{BPD}(\text{ANS-AI}) - \mathrm{ransEntropyBound}(M, P) \le 2 - \log_2 e.$$ -/
theorem bpdAnsAi_sub_ransEntropyBound_le {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M) :
    bpdAnsAi M P - ransEntropyBound M P ≤ 2 - Real.logb 2 (Real.exp 1) := by
  have h1 := bpdAnsAi_le_closed_form M P hP hsum
  have h2 := ransEntropyBound_eq M P hP hsum
  linarith

/-- Lemma 1 (Appendix A.1, lines 1083–1116) via Shannon's source coding theorem for uniquely
decodable binary codes (`IsUniquelyDecodableCode.pmfEntropyBase_le_expectedCodeLength`): for any
injective uniquely decodable binary code `c : Fin X → List Bool`,
$$\mathrm{BPD}(\text{ANS-AI}) - L(p, |c|) \le 2 - \log_2 e.$$ -/
theorem bpdAnsAi_sub_uniquelyDecodable_code_le {X : ℕ} (M : ℕ) (P : Fin X → ℕ)
    (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M)
    {c : Fin X → List Bool} (hc : InformationTheory.IsUniquelyDecodableCode c) :
    bpdAnsAi M P -
      InformationTheory.expectedCodeLength (quantizedPmfToPmf M P hsum) (fun x ↦ (c x).length) ≤
      2 - Real.logb 2 (Real.exp 1) := by
  have hsh := hc.pmfEntropyBase_le_expectedCodeLength (by decide : 2 ≤ Fintype.card Bool)
    (quantizedPmfToPmf M P hsum)
  rw [Fintype.card_bool, ← ransEntropyBound_eq_pmfEntropyBase M P hP hsum] at hsh
  linarith [bpdAnsAi_sub_ransEntropyBound_le M P hP hsum]

/-- Lemma 1 (Appendix A.1, lines 1083–1116) via Shannon's block source coding theorem
(`InformationTheory.IsUniquelyDecodableCode.pmfEntropyBase_le_blockRate`): for any block length
`n ≥ 1` and injective uniquely decodable binary block code `c : (Fin n → Fin X) → List Bool`,
$$\mathrm{BPD}(\text{ANS-AI}) - \frac{1}{n} L(p^{\otimes n}, |c|) \le 2 - \log_2 e.$$ -/
theorem bpdAnsAi_sub_uniquelyDecodable_blockRate_le {X n : ℕ} (hn : 1 ≤ n)
    (M : ℕ) (P : Fin X → ℕ) (hP : ∀ i : Fin X, 1 ≤ P i) (hsum : ∑ i : Fin X, P i = 2 ^ M)
    {c : (Fin n → Fin X) → List Bool} (hc : InformationTheory.IsUniquelyDecodableCode c) :
    bpdAnsAi M P -
      InformationTheory.expectedCodeLength
        (PMF.pi fun _ : Fin n ↦ quantizedPmfToPmf M P hsum) (fun w ↦ (c w).length) / n ≤
      2 - Real.logb 2 (Real.exp 1) := by
  have hsh := hc.pmfEntropyBase_le_blockRate hn (by decide : 2 ≤ Fintype.card Bool)
    (quantizedPmfToPmf M P hsum)
  rw [Fintype.card_bool, ← ransEntropyBound_eq_pmfEntropyBase M P hP hsum] at hsh
  linarith [bpdAnsAi_sub_ransEntropyBound_le M P hP hsum]

/-! ### Appendix A.2: Memory and 16-Bit Table Range Bounds (Lemma 2, Corollaries 2.1–2.2) -/

/-- Lemma 2 (, lines 1120–1140): when $M \le 12$,
$P_x \in [1, 2^{M-1})$, and $P_x \cdot 2^k \in [2^M, 2^{M+1})$, the exponent $k$ satisfies
$2 \le k \le M$ and the offset table entry $\delta = k \cdot 2^M - P_x \cdot 2^k$ satisfies
$0 < \delta < 2^{16}$ (so $\delta$ fits in an unsigned 16-bit integer). -/
theorem ansAiDelta_pos_and_lt_two_pow_sixteen {M k Px : ℕ}
    (hM : M ≤ 12) (hPx_pos : 1 ≤ Px) (hPx_hi : Px < 2 ^ (M - 1))
    (hk_lo : 2 ^ M ≤ Px * 2 ^ k) (hk_hi : Px * 2 ^ k < 2 ^ (M + 1)) :
    (2 ≤ k ∧ k ≤ M) ∧ 0 < ansAiDelta M k Px ∧ ansAiDelta M k Px < (2 ^ 16 : ℤ) := by
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have : M - 1 = 0 := by omega
    rw [this] at hPx_hi
    omega
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_le1 : k ≤ 1 := by omega
    have hpow : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hk_le1
    have hmul : Px * 2 ^ k < 2 ^ (M - 1) * 2 := by
      calc Px * 2 ^ k ≤ Px * 2 := Nat.mul_le_mul_left _ hpow
        _ < 2 ^ (M - 1) * 2 := Nat.mul_lt_mul_of_pos_right hPx_hi (by decide)
    have h2M : 2 ^ (M - 1) * 2 = 2 ^ M := by
      rw [← Nat.pow_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hkM : k ≤ M := by
    by_contra hgt
    have h1 : 2 ^ (M + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ k ≤ Px * 2 ^ k := Nat.le_mul_of_pos_left _ hPx_pos
    omega
  refine ⟨⟨hk2, hkM⟩, ?_, ?_⟩
  · rw [ansAiDelta_def]
    have h1 : (2 : ℤ) * (2 : ℤ) ^ M ≤ (k : ℤ) * (2 : ℤ) ^ M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) (by positivity)
    have h2 : (Px : ℤ) * (2 : ℤ) ^ k < (2 : ℤ) * (2 : ℤ) ^ M := by
      have : Px * 2 ^ k < 2 * 2 ^ M := by
        rw [Nat.mul_comm 2 (2 ^ M), ← Nat.pow_succ]
        exact hk_hi
      exact_mod_cast this
    linarith
  · rw [ansAiDelta_def]
    have h1 : (2 : ℤ) ^ M ≤ (Px : ℤ) * (2 : ℤ) ^ k := by exact_mod_cast hk_lo
    have h2 : ((k : ℤ) - 1) * (2 : ℤ) ^ M ≤ (11 : ℤ) * (2 : ℤ) ^ 12 := by
      have hk11 : k - 1 ≤ 11 := by omega
      have hpow : 2 ^ M ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hM
      have hnat : (k - 1) * 2 ^ M ≤ 11 * 2 ^ 12 := Nat.mul_le_mul hk11 hpow
      have hcast : (((k - 1) * 2 ^ M : ℕ) : ℤ) = ((k : ℤ) - 1) * (2 : ℤ) ^ M := by
        push_cast
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      linarith [show (((k - 1) * 2 ^ M : ℕ) : ℤ) ≤ (11 : ℤ) * (2 : ℤ) ^ 12 by
        exact_mod_cast hnat]
    linarith

/-- Specialization of Lemma 2 directly to `k = ansAiShiftExp M Px`. -/
theorem ansAiDelta_shiftExp_pos_and_lt_two_pow_sixteen {M Px : ℕ}
    (hM : M ≤ 12) (hPx_pos : 1 ≤ Px) (hPx_hi : Px < 2 ^ (M - 1)) :
    0 < ansAiDelta M (ansAiShiftExp M Px) Px ∧
      ansAiDelta M (ansAiShiftExp M Px) Px < (2 ^ 16 : ℤ) := by
  have hPx_le : Px ≤ 2 ^ M := by
    have : 2 ^ (M - 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.sub_le M 1)
    omega
  obtain ⟨hk_lo, hk_hi⟩ := ansAiShiftExp_spec hPx_pos hPx_le
  exact (ansAiDelta_pos_and_lt_two_pow_sixteen hM hPx_pos hPx_hi hk_lo hk_hi).2

/-- Natural-number version of Lemma 2: when $M \le 12$,
$P_x \in [1, 2^{M-1})$, and $P_x \cdot 2^k \in [2^M, 2^{M+1})$,
$0 < \mathrm{ansAiDeltaNat}\, M\, k\, P_x < 2^{16}$. -/
theorem ansAiDeltaNat_pos_and_lt_two_pow_sixteen {M k Px : ℕ}
    (hM : M ≤ 12) (hPx_pos : 1 ≤ Px) (hPx_hi : Px < 2 ^ (M - 1))
    (hk_lo : 2 ^ M ≤ Px * 2 ^ k) (hk_hi : Px * 2 ^ k < 2 ^ (M + 1)) :
    0 < ansAiDeltaNat M k Px ∧ ansAiDeltaNat M k Px < 2 ^ 16 := by
  obtain ⟨⟨hk2, _⟩, hpos, hlt⟩ :=
    ansAiDelta_pos_and_lt_two_pow_sixteen hM hPx_pos hPx_hi hk_lo hk_hi
  have hle : Px * 2 ^ k ≤ k * 2 ^ M := by
    have : 2 * 2 ^ M ≤ k * 2 ^ M := Nat.mul_le_mul_right _ hk2
    rw [Nat.pow_succ] at hk_hi
    omega
  have hcast : (ansAiDelta M k Px : ℤ) = ((ansAiDeltaNat M k Px : ℕ) : ℤ) := by
    rw [ansAiDelta_def, ansAiDeltaNat_def, Nat.cast_sub hle]
    push_cast
    rfl
  rw [hcast] at hpos hlt
  exact ⟨by exact_mod_cast hpos, by exact_mod_cast hlt⟩

/-- Corollary 2.1 (, lines 1142–1145): in general, when
$M \le 11$, $P_x \in [1, 2^M)$, and $P_x \cdot 2^k \in [2^M, 2^{M+1})$, the exponent $k$ satisfies
$1 \le k \le M$ and $\delta = k \cdot 2^M - P_x \cdot 2^k$ satisfies
$-2^{15} \le \delta < 2^{15}$ (so $\delta$ fits in a 16-bit signed integer). -/
theorem ansAiDelta_mem_Ico_signed_sixteen {M k Px : ℕ}
    (hM : M ≤ 11) (hPx_pos : 1 ≤ Px) (hPx_hi : Px < 2 ^ M)
    (hk_lo : 2 ^ M ≤ Px * 2 ^ k) (hk_hi : Px * 2 ^ k < 2 ^ (M + 1)) :
    (1 ≤ k ∧ k ≤ M) ∧ -(2 ^ 15 : ℤ) ≤ ansAiDelta M k Px ∧ ansAiDelta M k Px < (2 ^ 15 : ℤ) := by
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    simp at hk_lo
    omega
  have hkM : k ≤ M := by
    by_contra hgt
    have h1 : 2 ^ (M + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ k ≤ Px * 2 ^ k := Nat.le_mul_of_pos_left _ hPx_pos
    omega
  refine ⟨⟨hk1, hkM⟩, ?_, ?_⟩
  · rw [ansAiDelta_def]
    have h1 : (1 : ℤ) * (2 : ℤ) ^ M ≤ (k : ℤ) * (2 : ℤ) ^ M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) (by positivity)
    have h2 : (Px : ℤ) * (2 : ℤ) ^ k < (2 : ℤ) * (2 : ℤ) ^ M := by
      have : Px * 2 ^ k < 2 * 2 ^ M := by
        rw [Nat.mul_comm 2 (2 ^ M), ← Nat.pow_succ]
        exact hk_hi
      exact_mod_cast this
    have hpow : (2 : ℤ) ^ M ≤ (2 : ℤ) ^ 11 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hM
    linarith
  · rw [ansAiDelta_def]
    have h1 : (2 : ℤ) ^ M ≤ (Px : ℤ) * (2 : ℤ) ^ k := by exact_mod_cast hk_lo
    have h2 : ((k : ℤ) - 1) * (2 : ℤ) ^ M ≤ (10 : ℤ) * (2 : ℤ) ^ 11 := by
      have hk10 : k - 1 ≤ 10 := by omega
      have hpow : 2 ^ M ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hM
      have hnat : (k - 1) * 2 ^ M ≤ 10 * 2 ^ 11 := Nat.mul_le_mul hk10 hpow
      have hcast : (((k - 1) * 2 ^ M : ℕ) : ℤ) = ((k : ℤ) - 1) * (2 : ℤ) ^ M := by
        push_cast
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      linarith [show (((k - 1) * 2 ^ M : ℕ) : ℤ) ≤ (10 : ℤ) * (2 : ℤ) ^ 11 by
        exact_mod_cast hnat]
    linarith

/-- Specialization of Corollary 2.1 directly to `k = ansAiShiftExp M Px`. -/
theorem ansAiDelta_shiftExp_mem_Ico_signed_sixteen {M Px : ℕ}
    (hM : M ≤ 11) (hPx_pos : 1 ≤ Px) (hPx_hi : Px < 2 ^ M) :
    -(2 ^ 15 : ℤ) ≤ ansAiDelta M (ansAiShiftExp M Px) Px ∧
      ansAiDelta M (ansAiShiftExp M Px) Px < (2 ^ 15 : ℤ) := by
  obtain ⟨hk_lo, hk_hi⟩ := ansAiShiftExp_spec hPx_pos (le_of_lt hPx_hi)
  exact (ansAiDelta_mem_Ico_signed_sixteen hM hPx_pos hPx_hi hk_lo hk_hi).2

/-- Sharpness of Corollary 2.1: at $M = 12$ and $P_x = 1$,
$\delta = 11 \cdot 2^{12} = 45056 \ge 2^{15}$, overflowing the 16-bit signed integer range
$[-2^{15}, 2^{15})$. -/
theorem ansAiDelta_signed_sixteen_sharp_at_twelve :
    (2 ^ 15 : ℤ) ≤ ansAiDelta 12 (ansAiShiftExp 12 1) 1 := by
  rw [ansAiShiftExp_def, Nat.log_one_right, Nat.sub_zero, ansAiDelta_def]
  decide

/-- Total byte size of the ANS-AI encoding lookup tables $\delta$ and $\phi$, each of dimension
$D \times X$ with 2-byte (16-bit unsigned integer) entries (Section 3.2, line 464, and
Corollary 2.2, line 1148). -/
def ansAiEncodeTableBytes (D X : ℕ) : ℕ :=
  2 * D * X + 2 * D * X

/-- Definitional unfolding of `ansAiEncodeTableBytes`. -/
lemma ansAiEncodeTableBytes_def (D X : ℕ) :
    ansAiEncodeTableBytes D X = 2 * D * X + 2 * D * X := by
  unfold ansAiEncodeTableBytes
  rfl

/-- Corollary 2.2, encoding table memory bound (lines 464, 1148):
`ansAiEncodeTableBytes D X = 4 * D * X`. -/
@[simp, grind =]
theorem ansAiEncodeTableBytes_eq (D X : ℕ) :
    ansAiEncodeTableBytes D X = 4 * D * X := by
  rw [ansAiEncodeTableBytes_def]
  ring

/-- Total byte size of the ANS-AI decoding lookup tables $\Theta$ (1-byte `uint8`), $B$ (1-byte
`uint8`), and $N$ (2-byte `uint16`) across $D$ distributions and $2^M$ states $S \in [2^M, 2^{M+1})$
(Section 3.2, line 481, and Corollary 2.2, line 1148). -/
def ansAiDecodeTableBytes (D M : ℕ) : ℕ :=
  (1 + 1 + 2) * D * 2 ^ M

/-- Definitional unfolding of `ansAiDecodeTableBytes`. -/
lemma ansAiDecodeTableBytes_def (D M : ℕ) :
    ansAiDecodeTableBytes D M = (1 + 1 + 2) * D * 2 ^ M := by
  unfold ansAiDecodeTableBytes
  rfl

/-- Corollary 2.2, decoding table memory bound (lines 481, 1148):
`ansAiDecodeTableBytes D M = D * 2 ^ (M + 2)`. -/
@[simp, grind =]
theorem ansAiDecodeTableBytes_eq (D M : ℕ) :
    ansAiDecodeTableBytes D M = D * 2 ^ (M + 2) := by
  rw [ansAiDecodeTableBytes_def, Nat.pow_add]
  ring

/-- Alternative decoding table memory footprint when replacing $N$ and $B$ with $\phi$ and
$\delta$, storing $\Theta$ ($1 \times D \times 2^M$ bytes) alongside $\phi$ and $\delta$
($2 \times D \times X + 2 \times D \times X$ bytes; Section 3.2, line 481). -/
def ansAiAltDecodeTableBytes (D M X : ℕ) : ℕ :=
  1 * D * 2 ^ M + ansAiEncodeTableBytes D X

/-- Definitional unfolding of `ansAiAltDecodeTableBytes`. -/
lemma ansAiAltDecodeTableBytes_def (D M X : ℕ) :
    ansAiAltDecodeTableBytes D M X = 1 * D * 2 ^ M + ansAiEncodeTableBytes D X := by
  unfold ansAiAltDecodeTableBytes
  rfl

/-- Alternative decoding table memory identity $D \cdot 2^M + 4 \cdot D \cdot X$ bytes
(Section 3.2, line 481). -/
@[simp, grind =]
theorem ansAiAltDecodeTableBytes_eq (D M X : ℕ) :
    ansAiAltDecodeTableBytes D M X = D * 2 ^ M + 4 * D * X := by
  rw [ansAiAltDecodeTableBytes_def, ansAiEncodeTableBytes_eq]
  ring

/-- When $1 \le P_x$ and $C_x + P_x \le 2^M$, the merged post-addition table entry
$\phi[d, x] = 2^M - P_x + C_x$ satisfies $\phi[d, x] < 2^{M+1}$ (in fact
$\phi[d, x] \le 2^{M+1} - 2$). -/
theorem ansAiPhi_lt_two_pow_succ {M Px Cx : ℕ}
    (hPx : 1 ≤ Px) (hCx : Cx + Px ≤ 2 ^ M) :
    ansAiPhi M Px Cx < 2 ^ (M + 1) := by
  rw [ansAiPhi_def, Nat.pow_succ]
  omega

/-- When $M \le 12$, $1 \le P_x$, and $C_x + P_x \le 2^M$, the merged post-addition table entry
$\phi[d, x] = 2^M - P_x + C_x$ satisfies $\phi[d, x] < 2^{M+1} \le 2^{13} < 2^{16}$, so
$\phi[d, x]$ fits in an unsigned 16-bit integer (Section 3.2, line 464). -/
theorem ansAiPhi_lt_two_pow_sixteen {M Px Cx : ℕ}
    (hM : M ≤ 12) (hPx : 1 ≤ Px) (hCx : Cx + Px ≤ 2 ^ M) :
    ansAiPhi M Px Cx < 2 ^ 16 := by
  have hlt := ansAiPhi_lt_two_pow_succ hPx hCx
  have hpow : 2 ^ (M + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- When the alphabet size satisfies $X \le 2^8 = 256$ (pixel values in $[0, 255]$), every decoded
symbol table entry $\Theta[d, S']$ fits in an 8-bit unsigned integer (`uint8`, Section 3.2,
line 481). -/
theorem ansAiDecodeSymbol_lt_two_pow_eight {M X : ℕ} (hX : X ≤ 2 ^ 8) (P : Fin X → ℕ)
    (hsum : ∑ i : Fin X, P i = 2 ^ M) (S' : ℕ)
    (hS'_lo : 2 ^ M ≤ S') (hS'_hi : S' < 2 ^ (M + 1)) :
    (ansAiDecodeSymbol P hsum S' hS'_lo hS'_hi).val < 2 ^ 8 :=
  lt_of_lt_of_le (ansAiDecodeSymbol P hsum S' hS'_lo hS'_hi).isLt hX

/-- When $M \le 12$, the decoding bit count entry $B[d, S']$ satisfies $B[d, S'] \le M < 2^8$, so it
fits in an 8-bit unsigned integer (`uint8`, Section 3.2, line 481). -/
theorem ansAiDecodeBitCount_lt_two_pow_eight {M : ℕ} (hM : M ≤ 12) (Px Cx S' : ℕ) :
    ansAiDecodeBitCount M Px Cx S' < 2 ^ 8 := by
  rw [ansAiDecodeBitCount_def]
  omega

/-- When $M \le 12$, $1 \le P_x$, $C_x + P_x \le 2^M$, and
$S' \in [2^M + C_x, 2^M + C_x + P_x)$, the decoding base-state entry $N[d, S']$ lies in
$[2^M, 2^{M+1})$ and satisfies $N[d, S'] < 2^{16}$, so it fits in a 16-bit unsigned integer
(`uint16`, Section 3.2, line 481). -/
theorem ansAiDecodeBaseState_lt_two_pow_sixteen {M Px Cx S' : ℕ}
    (hM : M ≤ 12) (hPx : 1 ≤ Px) (hCx : Cx + Px ≤ 2 ^ M)
    (hS'_lo : 2 ^ M + Cx ≤ S') (hS'_hi : S' < 2 ^ M + Cx + Px) :
    2 ^ M ≤ ansAiDecodeBaseState M Px Cx S' ∧
      ansAiDecodeBaseState M Px Cx S' < 2 ^ (M + 1) ∧
      ansAiDecodeBaseState M Px Cx S' < 2 ^ 16 := by
  rw [ansAiDecodeBaseState_def, ansAiDecodeBitCount_def, ansAiPhi_def]
  set q := S' - (2 ^ M - Px + Cx)
  have hq_pos : 1 ≤ q := by omega
  have hq_lt_2M1 : q < 2 ^ (M + 1) := by
    rw [Nat.pow_succ]
    omega
  have hpow16 : 2 ^ (M + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hq_le : q ≤ 2 ^ M
  · have ⟨hlo, hhi⟩ := ansAiShiftExp_spec hq_pos hq_le
    rw [ansAiShiftExp_def] at hlo hhi
    exact ⟨hlo, hhi, by omega⟩
  · have hq_gt : 2 ^ M < q := Nat.lt_of_not_le hq_le
    have hlog : Nat.log 2 q = M :=
      (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨hq_gt.le, hq_lt_2M1⟩
    rw [hlog, Nat.sub_self, pow_zero, mul_one]
    exact ⟨hq_gt.le, hq_lt_2M1, by omega⟩

/-- **Corollary 2.2 (Appendix A.2, lines 1147–1149; Section 3.2, lines 464 & 481)**: when
$M \le 12$, $X \le 256$, and each of the $D$ quantized distributions satisfies
$P_{d,x} \in [1, 2^{M-1})$ and $\sum_x P_{d,x} = 2^M$, every encoding table entry
$(\delta[d, x], \phi[d, x])$ fits in `uint16 × uint16` (4 bytes total per `(d, x)`), every
decoding table entry $(\Theta[d, S'], B[d, S'], N[d, S'])$ fits in `uint8 × uint8 × uint16`
(4 bytes total per `(d, S')`), and the total table memory footprints are $4 \cdot D \cdot X$ bytes
for encoding and $D \cdot 2^{M+2}$ bytes for decoding. -/
theorem ansAi_memory_bounds_cor2_2 {D M X : ℕ} (hM : M ≤ 12) (hX : X ≤ 2 ^ 8)
    (P : Fin D → Fin X → ℕ)
    (hP_pos : ∀ d x, 1 ≤ P d x) (hP_hi : ∀ d x, P d x < 2 ^ (M - 1))
    (hsum : ∀ d, ∑ x : Fin X, P d x = 2 ^ M) :
    (∀ d x,
      0 < ansAiDelta M (ansAiShiftExp M (P d x)) (P d x) ∧
        ansAiDelta M (ansAiShiftExp M (P d x)) (P d x) < (2 ^ 16 : ℤ) ∧
        ansAiPhi M (P d x) (cdf (P d) x) < 2 ^ 16) ∧
    (∀ d S' (hS'_lo : 2 ^ M ≤ S') (hS'_hi : S' < 2 ^ (M + 1)),
      let x := ansAiDecodeSymbol (P d) (hsum d) S' hS'_lo hS'_hi
      x.val < 2 ^ 8 ∧
        ansAiDecodeBitCount M (P d x) (cdf (P d) x) S' < 2 ^ 8 ∧
        ansAiDecodeBaseState M (P d x) (cdf (P d) x) S' < 2 ^ 16) ∧
    ansAiEncodeTableBytes D X = 4 * D * X ∧
    ansAiDecodeTableBytes D M = D * 2 ^ (M + 2) := by
  refine ⟨?_, ?_, ansAiEncodeTableBytes_eq D X, ansAiDecodeTableBytes_eq D M⟩
  · intro d x
    obtain ⟨hpos, hlt⟩ := ansAiDelta_shiftExp_pos_and_lt_two_pow_sixteen hM (hP_pos d x) (hP_hi d x)
    exact ⟨hpos, hlt, ansAiPhi_lt_two_pow_sixteen hM (hP_pos d x) (cdf_add_le_two_pow (hsum d) x)⟩
  · intro d S' hS'_lo hS'_hi
    dsimp only
    set x := ansAiDecodeSymbol (P d) (hsum d) S' hS'_lo hS'_hi
    have hspec := ansAiDecodeSymbol_spec (P d) (hsum d) S' hS'_lo hS'_hi
    have hbase := ansAiDecodeBaseState_lt_two_pow_sixteen hM (hP_pos d x)
      (cdf_add_le_two_pow (hsum d) x) hspec.1 hspec.2
    exact ⟨ansAiDecodeSymbol_lt_two_pow_eight hX (P d) (hsum d) S' hS'_lo hS'_hi,
      ansAiDecodeBitCount_lt_two_pow_eight hM (P d x) (cdf (P d) x) S', hbase.2.2⟩

end Papers.arxiv_2206_05279
