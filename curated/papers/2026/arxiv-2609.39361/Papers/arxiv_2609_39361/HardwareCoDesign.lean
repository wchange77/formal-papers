module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, Marian Gloser,
   Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen,
   "LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators",
   arXiv:2609.39361 (v1), https://arxiv.org/abs/2609.39361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39361.LampAttentionAlg
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardware-Algorithm Co-Design Bounds and Intended-Domain Witness

This module formalizes the dedicated-accelerator co-design guarantees and non-degenerate
multi-tile intended-domain witness from Subsection 3.3 of Budzinskiy et al., *LampAttention:
Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), in
standard Lean axioms:

1. **RMSNorm $\ell_2$ norm and QK-Norm pre-softmax logit bounds (`norm_toLp_rmsNorm_le`,
   `abs_attentionScore_rmsNorm_le`, `qkNorm_preSoftmax_logit_bound`, `qkNorm_d128_formula`,
   `qkNorm_d128_e4m3_overflow_free`, `qkNorm_d128_attentionScore_lt_448`)**: proves that
   headwise QK-Norm with gain entries bounded by $\mathrm{maxGain}$ bounds pre-softmax logits by
   $\sqrt{d} \cdot \mathrm{maxGain}^2$, and that at $d = 128$, $\mathrm{maxGain} \le 6.29$
   guarantees $8\sqrt{2}\,\mathrm{maxGain}^2 < 448$ (preventing FP8 `e4m3` overflow).
2. **FP8 `e4m3` and `ue5m3` dynamic range and register layout capacity (`fp8_e4m3_max_eq`,
   `fp8_ue5m3_shifted_max_eq`, `ue5m3AdaptedExpValue`, `ue5m3AdaptedExpValue_bias31_one`,
   `ue5m3AdaptedExpValue_bias31_minNormal`, `ue5m3AdaptedExpValue_bias31_minSubnormal`,
   `compact_register_layout_capacity`)**: verifies the maximum `e4m3` magnitude $448$, the
   doubled `ue5m3` shifted-logit bound $896$, the bias-31 `ue5m3` exponential dynamic range
   $[2^{-33}, 1]$, and the compact register capacity bound $2(\lfloor N_k / 2 \rfloor + 1) \le
   N_k + 2$.
3. **Non-degenerate intended-domain witness (`intendedDomain_lampAttention_witness`)**: exhibits an
   explicit multi-tile instance with $d = 4$, $b_q = N_q = M_q = b_k = N_k = M_k = 2$ ($L = 8$),
   $\delta = 2^{-8}$, $\tau = 2^{-1}$, non-constant QK-normalized `Q, K` with
   $\mathrm{maxGain} = 2 \le 6.29$, and non-constant `V`.

## Main declarations

- `Papers.«arxiv-2609.39361».norm_toLp_rmsNorm_le`,
  `Papers.«arxiv-2609.39361».abs_attentionScore_rmsNorm_le`,
  `Papers.«arxiv-2609.39361».qkNorm_preSoftmax_logit_bound`,
  `Papers.«arxiv-2609.39361».qkNorm_d128_formula`,
  `Papers.«arxiv-2609.39361».qkNorm_d128_e4m3_overflow_free`,
  `Papers.«arxiv-2609.39361».qkNorm_d128_attentionScore_lt_448`.
- `Papers.«arxiv-2609.39361».fp8_e4m3_max_eq`,
  `Papers.«arxiv-2609.39361».fp8_ue5m3_shifted_max_eq`,
  `Papers.«arxiv-2609.39361».ue5m3AdaptedExpValue` (`_def`, `_bias31_one`, `_bias31_minNormal`,
  `_bias31_minSubnormal`),
  `Papers.«arxiv-2609.39361».compact_register_layout_capacity`.
- `Papers.«arxiv-2609.39361».intendedDomain_lampAttention_witness`.

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Subsection 3.3
  (*Hardware-algorithm co-design*).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

section HardwareCoDesign

/-- Euclidean `ℓ²` norm bound for `rmsNorm gain x`: when `0 < d`, `0 ≤ maxGain`, and
`∀ i, |gain i| ≤ maxGain`, we have `‖WithLp.toLp 2 (rmsNorm gain x)‖ ≤ Real.sqrt d * maxGain`. -/
theorem norm_toLp_rmsNorm_le {d : ℕ} (hd : 0 < d) (gain x : Fin d → ℝ) {maxGain : ℝ}
    (hmg : 0 ≤ maxGain) (hgain : ∀ i, |gain i| ≤ maxGain) :
    ‖WithLp.toLp 2 (rmsNorm gain x)‖ ≤ Real.sqrt d * maxGain := by
  rw [EuclideanSpace.norm_eq]
  have htarget_nonneg : 0 ≤ Real.sqrt d * maxGain := mul_nonneg (Real.sqrt_nonneg _) hmg
  rw [← Real.sqrt_sq htarget_nonneg]
  refine Real.sqrt_le_sqrt ?_
  set S₂ : ℝ := ∑ j : Fin d, x j ^ 2
  set r : ℝ := Real.sqrt (S₂ / d)
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr_sq : r ^ 2 = S₂ / d := Real.sq_sqrt (div_nonneg hS₂_nonneg hd_pos.le)
  have hterm : ∀ i : Fin d, ‖rmsNorm gain x i‖ ^ 2 ≤ maxGain ^ 2 * (x i ^ 2 / r ^ 2) := by
    intro i
    rw [Real.norm_eq_abs, sq_abs, rmsNorm_apply]
    have hgain_sq : gain i ^ 2 ≤ maxGain ^ 2 := by
      rw [← sq_abs (gain i)]
      exact sq_le_sq' (by linarith [abs_nonneg (gain i), hgain i]) (hgain i)
    have hdiv_nonneg : 0 ≤ x i ^ 2 / r ^ 2 := div_nonneg (sq_nonneg (x i)) (sq_nonneg r)
    calc
      (gain i * (x i / r)) ^ 2
        = gain i ^ 2 * (x i ^ 2 / r ^ 2) := by ring
      _ ≤ maxGain ^ 2 * (x i ^ 2 / r ^ 2) := mul_le_mul_of_nonneg_right hgain_sq hdiv_nonneg
  have hsum_le : ∑ i : Fin d, ‖rmsNorm gain x i‖ ^ 2 ≤ maxGain ^ 2 * (S₂ / r ^ 2) := by
    calc
      ∑ i : Fin d, ‖rmsNorm gain x i‖ ^ 2
        ≤ ∑ i : Fin d, maxGain ^ 2 * (x i ^ 2 / r ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = maxGain ^ 2 * ∑ i : Fin d, (x i ^ 2 / r ^ 2) := by rw [← Finset.mul_sum]
      _ = maxGain ^ 2 * (S₂ / r ^ 2) := by rw [← Finset.sum_div]
  have hratio_le : S₂ / r ^ 2 ≤ d := by
    rw [hr_sq]
    rcases eq_or_lt_of_le hS₂_nonneg with h0 | hpos
    · rw [← h0, zero_div]
      exact hd_pos.le
    · have hne : S₂ ≠ 0 := hpos.ne'
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hne]
  calc
    ∑ i : Fin d, ‖rmsNorm gain x i‖ ^ 2
      ≤ maxGain ^ 2 * (S₂ / r ^ 2) := hsum_le
    _ ≤ maxGain ^ 2 * d := mul_le_mul_of_nonneg_left hratio_le (sq_nonneg maxGain)
    _ = (Real.sqrt d * maxGain) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring

/-- Uniform attention-score bound under RMSNorm normalization: for `0 < d`, `0 ≤ maxGainQ`,
`0 ≤ maxGainK`, `∀ i, |gq i| ≤ maxGainQ`, and `∀ i, |gk i| ≤ maxGainK`, we have
`|NeuralNetwork.attentionScore d (rmsNorm gq q) (rmsNorm gk k)| ≤
  Real.sqrt d * maxGainQ * maxGainK`. -/
theorem abs_attentionScore_rmsNorm_le {d : ℕ} (hd : 0 < d) (gq gk q k : Fin d → ℝ)
    {maxGainQ maxGainK : ℝ} (hqg : 0 ≤ maxGainQ) (hkg : 0 ≤ maxGainK)
    (hgq : ∀ i, |gq i| ≤ maxGainQ) (hgk : ∀ i, |gk i| ≤ maxGainK) :
    |NeuralNetwork.attentionScore d (rmsNorm gq q) (rmsNorm gk k)| ≤
      Real.sqrt d * maxGainQ * maxGainK := by
  have hcs := NeuralNetwork.abs_attentionScore_le hd (rmsNorm gq q) (rmsNorm gk k)
  have hq := norm_toLp_rmsNorm_le hd gq q hqg hgq
  have hk := norm_toLp_rmsNorm_le hd gk k hkg hgk
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hprod : ‖WithLp.toLp 2 (rmsNorm gq q)‖ * ‖WithLp.toLp 2 (rmsNorm gk k)‖ ≤
      (Real.sqrt d * maxGainQ) * (Real.sqrt d * maxGainK) :=
    mul_le_mul hq hk (norm_nonneg _) (mul_nonneg hsqrt_pos.le hqg)
  have hdiv : ‖WithLp.toLp 2 (rmsNorm gq q)‖ * ‖WithLp.toLp 2 (rmsNorm gk k)‖ / Real.sqrt d ≤
      (Real.sqrt d * maxGainQ) * (Real.sqrt d * maxGainK) / Real.sqrt d :=
    div_le_div_of_nonneg_right hprod hsqrt_pos.le
  have heq : (Real.sqrt d * maxGainQ) * (Real.sqrt d * maxGainK) / Real.sqrt d =
      Real.sqrt d * maxGainQ * maxGainK := by
    have hne : Real.sqrt d ≠ 0 := hsqrt_pos.ne'
    field_simp
  linarith

/-- Pre-softmax QK-normalized attention score bound: for `0 < d` and `0 ≤ maxGain`, if
`∀ i, |gq i| ≤ maxGain` and `∀ i, |gk i| ≤ maxGain`, then
`|NeuralNetwork.attentionScore d (rmsNorm gq q) (rmsNorm gk k)| ≤ Real.sqrt d * maxGain ^ 2`. -/
theorem qkNorm_preSoftmax_logit_bound {d : ℕ} (hd : 0 < d)
    (gq gk q k : Fin d → ℝ) {maxGain : ℝ} (hmg : 0 ≤ maxGain)
    (hgq : ∀ i, |gq i| ≤ maxGain) (hgk : ∀ i, |gk i| ≤ maxGain) :
    |NeuralNetwork.attentionScore d (rmsNorm gq q) (rmsNorm gk k)| ≤
      Real.sqrt d * maxGain ^ 2 := by
  calc |NeuralNetwork.attentionScore d (rmsNorm gq q) (rmsNorm gk k)|
      ≤ Real.sqrt d * maxGain * maxGain :=
          abs_attentionScore_rmsNorm_le hd gq gk q k hmg hmg hgq hgk
    _ = Real.sqrt d * maxGain ^ 2 := by ring

/-- Algebraic simplification of `Real.sqrt 128 * maxGain ^ 2` to
`8 * Real.sqrt 2 * maxGain ^ 2`. -/
theorem qkNorm_d128_formula (maxGain : ℝ) :
    Real.sqrt 128 * maxGain ^ 2 = 8 * Real.sqrt 2 * maxGain ^ 2 := by
  rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Overflow-free FP8 `e4m3` logit bound for head dimension `d = 128`: whenever
`0 ≤ maxGain` and `maxGain ≤ 6.29`, we have `8 * Real.sqrt 2 * maxGain ^ 2 < 448`. -/
theorem qkNorm_d128_e4m3_overflow_free {maxGain : ℝ}
    (h0 : 0 ≤ maxGain) (hle : maxGain ≤ 6.29) :
    8 * Real.sqrt 2 * maxGain ^ 2 < 448 := by
  have hsqrt2 : Real.sqrt 2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : maxGain ^ 2 ≤ 6.29 ^ 2 := sq_le_sq' (by linarith) hle
  nlinarith [Real.sqrt_nonneg 2]

/-- For `d = 128` QK-normalized attention logits, when `0 ≤ maxGain ≤ 6.29` and
`∀ i, |gq i| ≤ maxGain`, `∀ i, |gk i| ≤ maxGain`, every pre-softmax logit has magnitude
strictly below the FP8 `e4m3` maximum `448`. -/
theorem qkNorm_d128_attentionScore_lt_448 (gq gk q k : Fin 128 → ℝ)
    {maxGain : ℝ} (h0 : 0 ≤ maxGain) (hle : maxGain ≤ 6.29)
    (hgq : ∀ i, |gq i| ≤ maxGain) (hgk : ∀ i, |gk i| ≤ maxGain) :
    |NeuralNetwork.attentionScore 128 (rmsNorm gq q) (rmsNorm gk k)| < 448 := by
  calc |NeuralNetwork.attentionScore 128 (rmsNorm gq q) (rmsNorm gk k)|
      ≤ Real.sqrt 128 * maxGain ^ 2 :=
          qkNorm_preSoftmax_logit_bound (by norm_num) gq gk q k h0 hgq hgk
    _ = 8 * Real.sqrt 2 * maxGain ^ 2 := qkNorm_d128_formula maxGain
    _ < 448 := qkNorm_d128_e4m3_overflow_free h0 hle

/-- Maximum finite representable magnitude `(1 + 6 / 8) * 2 ^ (15 - 7) = 448` of FP8 `e4m3`. -/
theorem fp8_e4m3_max_eq : (1 + 6 / 8 : ℝ) * (2 : ℝ) ^ (15 - 7 : ℤ) = 448 := by norm_num

/-- Doubled magnitude bound `2 * ((1 + 6 / 8) * 2 ^ (15 - 7)) = 896` for shifted logits in
unsigned `ue5m3` format. -/
theorem fp8_ue5m3_shifted_max_eq :
    2 * ((1 + 6 / 8 : ℝ) * (2 : ℝ) ^ (15 - 7 : ℤ)) = 896 := by norm_num

/-- Value represented by an unsigned `ue5m3` floating-point encoding `(exp, mant)` under
exponent bias `bias`: subnormal `(mant / 8) * 2 ^ (1 - bias)` when `exp = 0`, and normal
`(1 + mant / 8) * 2 ^ (exp - bias)` otherwise. -/
noncomputable def ue5m3AdaptedExpValue (bias exp mant : ℕ) : ℝ :=
  if exp = 0 then (mant : ℝ) / 8 * (2 : ℝ) ^ (1 - (bias : ℤ))
  else (1 + (mant : ℝ) / 8) * (2 : ℝ) ^ ((exp : ℤ) - (bias : ℤ))

/-- Definitional expansion of `ue5m3AdaptedExpValue`. -/
lemma ue5m3AdaptedExpValue_def (bias exp mant : ℕ) :
    ue5m3AdaptedExpValue bias exp mant =
      if exp = 0 then (mant : ℝ) / 8 * (2 : ℝ) ^ (1 - (bias : ℤ))
      else (1 + (mant : ℝ) / 8) * (2 : ℝ) ^ ((exp : ℤ) - (bias : ℤ)) := rfl

/-- Under exponent bias `31`, the bit pattern with `exp = 31` and `mant = 0` evaluates to `1`. -/
theorem ue5m3AdaptedExpValue_bias31_one : ue5m3AdaptedExpValue 31 31 0 = 1 := by
  rw [ue5m3AdaptedExpValue_def]; norm_num

/-- Under exponent bias `31`, the smallest normalized `ue5m3` value (`exp = 1`, `mant = 0`)
equals `2 ^ (-30 : ℤ)`. -/
theorem ue5m3AdaptedExpValue_bias31_minNormal :
    ue5m3AdaptedExpValue 31 1 0 = (2 : ℝ) ^ (-30 : ℤ) := by
  rw [ue5m3AdaptedExpValue_def]; norm_num

/-- Under exponent bias `31`, the smallest positive subnormal `ue5m3` value (`exp = 0`,
`mant = 1`) equals `2 ^ (-33 : ℤ)`. -/
theorem ue5m3AdaptedExpValue_bias31_minSubnormal :
    ue5m3AdaptedExpValue 31 0 1 = (2 : ℝ) ^ (-33 : ℤ) := by
  rw [ue5m3AdaptedExpValue_def]; norm_num

/-- Compact register layout capacity bound: `N_k / 2 + 1` 16-bit sub-blocks occupy
`2 * (N_k / 2 + 1) ≤ N_k + 2` 8-bit accumulator units, fitting inside `N_k` 8-bit sub-blocks
plus one 16-bit sub-block. -/
theorem compact_register_layout_capacity (N_k : ℕ) : 2 * (N_k / 2 + 1) ≤ N_k + 2 := by omega

/-- Concrete non-degenerate multi-tile intended-domain witness with `d = 4`,
`b_q = N_q = M_q = b_k = N_k = M_k = 2` (`L = 8`), `δ = 2 ^ (-8 : ℤ)`, `τ = 2 ^ (-1 : ℤ)`,
non-constant QK-normalized `Q, K` with `maxGain = 2 ≤ 6.29`, and non-constant `V`: all
dimension and parameter hypotheses hold, every pre-softmax logit has magnitude `< 448`, and
`lampAttentionEval` with `exactMixedPrecisionOps` equals
`NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask 8 8) Q K V`. -/
theorem intendedDomain_lampAttention_witness :
    let d : ℕ := 4; let b_q : ℕ := 2; let N_q : ℕ := 2; let M_q : ℕ := 2
    let b_k : ℕ := 2; let N_k : ℕ := 2; let M_k : ℕ := 2
    let δ : ℝ := (2 : ℝ) ^ (-8 : ℤ); let τ : ℝ := (2 : ℝ) ^ (-1 : ℤ); let maxGain : ℝ := 2
    let gq : Fin d → ℝ := fun a ↦ if a.val % 2 = 0 then 2 else 1
    let gk : Fin d → ℝ := fun a ↦ if a.val < 2 then 2 else -1
    let qRaw : Fin (b_q * N_q * M_q) → Fin d → ℝ :=
      fun i a ↦ if a.val = i.val % 4 then (i.val + 1 : ℝ) else 0
    let kRaw : Fin (b_k * N_k * M_k) → Fin d → ℝ :=
      fun j a ↦ if a.val = j.val % 4 then (j.val + 1 : ℝ) else 0
    let Q : Fin (b_q * N_q * M_q) → Fin d → ℝ := fun i ↦ rmsNorm gq (qRaw i)
    let K : Fin (b_k * N_k * M_k) → Fin d → ℝ := fun j ↦ rmsNorm gk (kRaw j)
    let V : Fin (b_k * N_k * M_k) → Fin d → ℝ := fun j a ↦ ((j.val + 1) * (a.val + 1) : ℝ)
    (0 < d ∧ 0 < b_q ∧ 0 < N_q ∧ 0 < M_q ∧ 0 < b_k ∧ 0 < N_k ∧ 0 < M_k) ∧
      (0 < δ ∧ 0 ≤ τ ∧ τ < 1 ∧ 0 ≤ maxGain ∧ maxGain ≤ 6.29) ∧
      (Q 0 ≠ Q 1 ∧ K 0 ≠ K 1 ∧ V 0 ≠ V 1) ∧
      (∀ i j, |NeuralNetwork.attentionScore d (Q i) (K j)| < 448) ∧
      lampAttentionEval (by norm_num : 0 < b_q) (by norm_num : 0 < b_k)
          (by norm_num : 0 < M_k) exactMixedPrecisionOps δ τ Q K V =
        NeuralNetwork.scaledDotProductAttention
          (NeuralNetwork.fullMask (b_q * N_q * M_q) (b_k * N_k * M_k)) Q K V := by
  dsimp only
  set gq : Fin 4 → ℝ := fun a ↦ if a.val % 2 = 0 then 2 else 1
  set gk : Fin 4 → ℝ := fun a ↦ if a.val < 2 then 2 else -1
  set qRaw : Fin 8 → Fin 4 → ℝ := fun i a ↦ if a.val = i.val % 4 then (i.val + 1 : ℝ) else 0
  set kRaw : Fin 8 → Fin 4 → ℝ := fun j a ↦ if a.val = j.val % 4 then (j.val + 1 : ℝ) else 0
  set Q : Fin 8 → Fin 4 → ℝ := fun i ↦ rmsNorm gq (qRaw i)
  set K : Fin 8 → Fin 4 → ℝ := fun j ↦ rmsNorm gk (kRaw j)
  set V : Fin 8 → Fin 4 → ℝ := fun j a ↦ ((j.val + 1) * (a.val + 1) : ℝ)
  have hgq : ∀ a : Fin 4, |gq a| ≤ (2 : ℝ) := by simp [Fin.forall_fin_succ, gq]
  have hgk : ∀ a : Fin 4, |gk a| ≤ (2 : ℝ) := by simp [Fin.forall_fin_succ, gk]
  have hQ_ne : Q 0 ≠ Q 1 := by
    intro h; have h0 := congrFun h 0
    simp only [Q, rmsNorm_apply, gq, qRaw, Fin.sum_univ_four] at h0; norm_num at h0
  have hK_ne : K 0 ≠ K 1 := by
    intro h; have h0 := congrFun h 0
    simp only [K, rmsNorm_apply, gk, kRaw, Fin.sum_univ_four] at h0; norm_num at h0
  have hV_ne : V 0 ≠ V 1 := by
    intro h; have h0 := congrFun h 0; simp only [V] at h0; norm_num at h0
  have hlogit : ∀ i j : Fin 8, |NeuralNetwork.attentionScore 4 (Q i) (K j)| < 448 := by
    intro i j
    have hle := qkNorm_preSoftmax_logit_bound (by norm_num : 0 < 4) gq gk (qRaw i) (kRaw j)
      (by norm_num : (0 : ℝ) ≤ 2) hgq hgk
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hle
    linarith
  refine ⟨by norm_num, by norm_num, ⟨hQ_ne, hK_ne, hV_ne⟩, hlogit, ?_⟩
  exact lampAttentionEval_exact_eq_scaledDotProductAttention
    (b_q := 2) (N_q := 2) (M_q := 2) (b_k := 2) (N_k := 2) (M_k := 2) (d := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exactMixedPrecisionOps rfl rfl rfl rfl ((2 : ℝ) ^ (-8 : ℤ)) ((2 : ℝ) ^ (-1 : ℤ)) Q K V

end HardwareCoDesign

end Papers.arxiv_2609_39361
