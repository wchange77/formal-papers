module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_03694.Basic
public import Papers.arxiv_2406_03694.NoisyCore

import PaperLib.Statistics.HighDimensional.BernoulliDesign
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2406_03694.Concentration
import Papers.arxiv_2406_03694.Estimates

/-!
# Noisy DIP-SCI Recovery Guarantees and Remainder Asymptotics

High-probability upper bounds on full-signal recovery error and frame-average recovery error,
together with explicit non-asymptotic and $O((\log_2 n)^{-1/8})$ / $o((\log_2 n)^{-1})$ remainder
estimates for noisy DIP-SCI recovery in `arXiv:2406.03694v1`.

## Main declarations

* `noisyNoiseLead`, `noisyCrossCoeff`, `noisyEpsSqrtSeq`, `noisyGammaSeq`, `noisyUpsilonSeq`:
  $p$-independent remainder sequences appearing in the noisy recovery bounds.
* `noisyUpperBound`, `noisyFrameAvgUpperBound`: explicit noisy recovery upper bounds as functions
  of the Bernoulli mask parameter $p$.
* `noisyUpsilonSeq_le`, `noisyUpsilonSeq_isBigO`, `noisyGammaSeq_le`, `noisyGammaSeq_isLittleO`,
  `noisyCrossCoeff_le`: non-asymptotic and asymptotic rates under
  $B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$.
* `noisy_recovery_bound`, `noisy_frame_average_recovery_bound`: high-probability reconstruction
  bounds for noisy DIP-SCI (Theorems 3.4 and 3.5).

## Source correspondence

Corresponds to `main.tex`:

* Section 3.2.2 (Theorem 3.4) and Section 6.4:
  `noisyNoiseLead`, `noisyCrossCoeff`, `noisyEpsSqrtSeq`, `noisyGammaSeq`, `noisyUpperBound`,
  `noisyGammaSeq_isLittleO`, `noisy_recovery_bound`.
* Section 3.2.2 (Theorem 3.5) and Section 6.5:
  `noisyUpsilonSeq`, `noisyFrameAvgUpperBound`, `noisyUpsilonSeq_isBigO`,
  `noisy_frame_average_recovery_bound`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2406_03694

/-! ### 1. Remainder Sequences and Explicit Noisy Upper Bounds -/

section NoisyRemainderSequences

/-- Coarse $p$-independent noise-error prefactor in full-signal noisy DIP-SCI recovery. -/
def noisyNoiseLead (σ_z : ℝ) (B q k n : ℕ) : ℝ :=
  σ_z * noisyEpsZ2 B q k n * √(2 * B) + √(2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * B)

lemma noisyNoiseLead_def (σ_z : ℝ) (B q k n : ℕ) :
    noisyNoiseLead σ_z B q k n =
      σ_z * noisyEpsZ2 B q k n * √(2 * B) + √(2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * B) := by
  rfl

/-- Normalized positive coefficient of $(\delta \sigma_z / (p(1-p)))^{1/2}$ in `noisyUpperBound`. -/
def noisyCrossCoeff (B k n : ℕ) : ℝ :=
  (noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n * √(8 * (B : ℝ))) ^ ((1 : ℝ) / 2)

lemma noisyCrossCoeff_def (B k n : ℕ) :
    noisyCrossCoeff B k n =
      (noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n * √(8 * (B : ℝ))) ^
        ((1 : ℝ) / 2) := by
  rfl

/-- Residual $p$-independent concentration/quantization coefficient multiplying
$(p(1-p))^{-1/2}$ in `noisyUpperBound`. -/
def noisyEpsSqrtSeq (ρ σ_z L : ℝ) (B k n : ℕ) : ℝ :=
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  √(noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L)

lemma noisyEpsSqrtSeq_def (ρ σ_z L : ℝ) (B k n : ℕ) :
    noisyEpsSqrtSeq ρ σ_z L B k n =
      let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
      √(noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) := by
  rfl

/-- Pure quantization tail $\gamma_n = L 2^{-\lceil \log_2 \log_2 n \rceil} \sqrt{k / (n B)} =
o((\log_2 n)^{-1})$ in noisy DIP-SCI recovery. -/
def noisyGammaSeq (L : ℝ) (B k n : ℕ) : ℝ :=
  L * (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ)) * √((k : ℝ) / ((n : ℝ) * B))

lemma noisyGammaSeq_def (L : ℝ) (B k n : ℕ) :
    noisyGammaSeq L B k n =
      L * (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ)) *
        √((k : ℝ) / ((n : ℝ) * B)) := by
  rfl

/-- Explicit full-signal noisy DIP-SCI upper bound as a function of $p \in (0, 1)$. -/
def noisyUpperBound (B n k : ℕ) (δ ρ σ_z L p : ℝ) : ℝ :=
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  δ * √(1 + (B : ℝ) * p / (1 - p)) +
    noisyNoiseLead σ_z B q k n / (p * (1 - p)) +
    noisyCrossCoeff B k n * √(δ * σ_z / (p * (1 - p))) +
    noisyEpsSqrtSeq ρ σ_z L B k n / √(p * (1 - p)) +
    noisyGammaSeq L B k n

lemma noisyUpperBound_def (B n k : ℕ) (δ ρ σ_z L p : ℝ) :
    noisyUpperBound B n k δ ρ σ_z L p =
      let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
      δ * √(1 + (B : ℝ) * p / (1 - p)) +
        noisyNoiseLead σ_z B q k n / (p * (1 - p)) +
        noisyCrossCoeff B k n * √(δ * σ_z / (p * (1 - p))) +
        noisyEpsSqrtSeq ρ σ_z L B k n / √(p * (1 - p)) +
        noisyGammaSeq L B k n := by
  rfl

/-- Explicit $p$-independent frame-average concentration/quantization remainder $\upsilon_n =
O((\log_2 n)^{-1/8})$ in frame-mean noisy recovery. -/
def noisyUpsilonSeq (ρ σ_z L : ℝ) (B k n : ℕ) : ℝ :=
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  √(noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) +
    (3 - √2) * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4)

lemma noisyUpsilonSeq_def (ρ σ_z L : ℝ) (B k n : ℕ) :
    noisyUpsilonSeq ρ σ_z L B k n =
      let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
      √(noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) +
        (3 - √2) * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
  rfl

/-- Explicit frame-average noisy DIP-SCI upper bound as a function of $p \in (0, 1]$. -/
def noisyFrameAvgUpperBound (B n k : ℕ) (δ ρ σ_z L p : ℝ) : ℝ :=
  δ * √(1 + 1 / (p * B)) +
    (1 / p) * √(2 * ρ * σ_z / B) *
      (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p) ^ ((1 : ℝ) / 4) +
    (1 / (p * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n +
    (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B))

lemma noisyFrameAvgUpperBound_def (B n k : ℕ) (δ ρ σ_z L p : ℝ) :
    noisyFrameAvgUpperBound B n k δ ρ σ_z L p =
      δ * √(1 + 1 / (p * B)) +
        (1 / p) * √(2 * ρ * σ_z / B) *
          (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p) ^ ((1 : ℝ) / 4) +
        (1 / (p * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n +
        (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) := by
  rfl

end NoisyRemainderSequences

/-! ### 2. Explicit Remainder Estimates and Asymptotics -/

section RemainderAsymptotics

private lemma logb_two_logb_two_ge_three_fifths {n : ℕ} (hn : 3 ≤ n) :
    (3 : ℝ) / 5 ≤ Real.logb 2 (Real.logb 2 n) := by
  have ⟨_, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hceil1 : (1 : ℝ) ≤ (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) := by
    exact_mod_cast Nat.one_le_ceil_iff.mpr hloglog_pos
  linarith [(div_le_iff₀ hloglog_pos).mp (ceil_logb_two_logb_two_div_le hn)]

private lemma frame_bound_mul_le {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    (B : ℝ) ^ 2 * ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) ≤ n := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hB_sq : (B : ℝ) ^ 2 ≤
      (n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) :=
    (pow_le_pow_left₀ hB_pos.le hB_le 2).trans_eq (Real.sq_sqrt (by positivity))
  exact (le_div_iff₀ (by positivity :
    0 < (k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))).mp hB_sq

private lemma eps_prod_le_log_inv {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))))
    {c : ℝ} (hc : 0 ≤ c) :
    c * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * (k : ℝ) * Real.log 2 / ((n : ℝ) * B) ≤
      (2 * c) / ((B : ℝ) ^ 3 * Real.logb 2 n) ∧
    c * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * (k : ℝ) * Real.log 2 / (2 * (n : ℝ)) ≤
      c * Real.logb 2 (Real.logb 2 n) * (k : ℝ) / (n : ℝ) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hq := ceil_logb_two_logb_two_mul_log_two_div_two_le hn
  have hmul_B := frame_bound_mul_le hB hn hk hB_le
  constructor
  · have hq2 : (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * Real.log 2 ≤
        2 * Real.logb 2 (Real.logb 2 n) := by linarith
    calc c * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * (k : ℝ) * Real.log 2 /
          ((n : ℝ) * B)
        = (c * ((Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * Real.log 2) * k) /
            ((n : ℝ) * B) := by ring
      _ ≤ (c * (2 * Real.logb 2 (Real.logb 2 n)) * k) / ((n : ℝ) * B) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 hc) hk_pos.le
      _ ≤ (2 * c) / ((B : ℝ) ^ 3 * Real.logb 2 n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (c * (2 * Real.logb 2 (Real.logb 2 n)) * k) * ((B : ℝ) ^ 3 * Real.logb 2 n)
              = (2 * c) * ((B : ℝ) ^ 2 * ((k : ℝ) * Real.logb 2 n *
                  Real.logb 2 (Real.logb 2 n))) * B := by ring
            _ ≤ (2 * c) * n * B := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul_B ?_)
                  hB_pos.le
                linarith
            _ = (2 * c) * ((n : ℝ) * B) := by ring
  · have hstep : c * ((Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * (Real.log 2 / 2)) * k / n ≤
        c * Real.logb 2 (Real.logb 2 n) * k / n := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hc) hk_pos.le) hn_pos.le
    refine le_trans (le_of_eq ?_) hstep
    ring

lemma noisyEps1_le {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyEps1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
      (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.logb 2 n := by linarith [(logb_two_logb_two_pos hn).1]
  have hmul_B := frame_bound_mul_le hB hn hk hB_le
  have hprod := (eps_prod_le_log_inv hB hn hk hB_le (c := 0.5) (by norm_num)).2
  rw [noisyEps1_def]
  have harg : (B : ℝ) ^ 2 * ((0.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k *
      Real.log 2 / (2 * n)) ≤ (Real.logb 2 n)⁻¹ := by
    calc (B : ℝ) ^ 2 * ((0.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k *
          Real.log 2 / (2 * n))
        ≤ (B : ℝ) ^ 2 * (0.5 * Real.logb 2 (Real.logb 2 n) * k / n) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = ((B : ℝ) ^ 2 * 0.5 * Real.logb 2 (Real.logb 2 n) * k) / n := by ring
      _ ≤ 1 / Real.logb 2 n := by
          rw [div_le_div_iff₀ hn_pos hlog_pos]
          nlinarith
      _ = (Real.logb 2 n)⁻¹ := one_div _
  calc (B : ℝ) * √((0.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k *
        Real.log 2 / (2 * n))
      = √((B : ℝ) ^ 2 * ((0.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k *
          Real.log 2 / (2 * n))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB_pos.le]
    _ ≤ √((Real.logb 2 n)⁻¹) := Real.sqrt_le_sqrt harg
    _ = (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow hlog_pos.le, ← Real.rpow_neg hlog_pos.le]
        ring_nf

lemma noisyEps2_le {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
      √(1.5 : ℝ) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.logb 2 n := by linarith [(logb_two_logb_two_pos hn).1]
  have hmul_B := frame_bound_mul_le hB hn hk hB_le
  have hprod := (eps_prod_le_log_inv hB hn hk hB_le (c := 1.5) (by norm_num)).2
  rw [noisyEps2_def]
  have harg : (B : ℝ) ^ 2 * ((1.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k *
      Real.log 2 / (2 * n)) ≤ 1.5 * (Real.logb 2 n)⁻¹ := by
    calc (B : ℝ) ^ 2 * ((1.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k *
          Real.log 2 / (2 * n))
        ≤ (B : ℝ) ^ 2 * (1.5 * Real.logb 2 (Real.logb 2 n) * k / n) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = ((B : ℝ) ^ 2 * 1.5 * Real.logb 2 (Real.logb 2 n) * k) / n := by ring
      _ ≤ 1.5 / Real.logb 2 n := by
          rw [div_le_div_iff₀ hn_pos hlog_pos]
          nlinarith
      _ = 1.5 * (Real.logb 2 n)⁻¹ := by ring
  calc (B : ℝ) * √((1.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k *
        Real.log 2 / (2 * n))
      = √((B : ℝ) ^ 2 * ((1.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k *
          Real.log 2 / (2 * n))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB_pos.le]
    _ ≤ √(1.5 * (Real.logb 2 n)⁻¹) := Real.sqrt_le_sqrt harg
    _ = √(1.5 : ℝ) * √((Real.logb 2 n)⁻¹) := Real.sqrt_mul (by norm_num) _
    _ = √(1.5 : ℝ) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
        congr 1
        rw [Real.sqrt_eq_rpow, Real.inv_rpow hlog_pos.le, ← Real.rpow_neg hlog_pos.le]
        ring_nf

lemma noisyEpsZ1_le {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
      1 / √((B : ℝ) ^ 3 * Real.logb 2 n) := by
  have hprod := (eps_prod_le_log_inv hB hn hk hB_le (c := 0.5) (by norm_num)).1
  rw [noisyEpsZ1_def]
  calc √((0.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k * Real.log 2 /
        ((n : ℝ) * B))
      ≤ √(1 / ((B : ℝ) ^ 3 * Real.logb 2 n)) := by
        refine Real.sqrt_le_sqrt ?_
        simpa [show (2 : ℝ) * (0.5 : ℝ) = 1 by norm_num] using hprod
    _ = 1 / √((B : ℝ) ^ 3 * Real.logb 2 n) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

lemma noisyEpsZ2_le {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
      √3 / √((B : ℝ) ^ 3 * Real.logb 2 n) := by
  have hprod := (eps_prod_le_log_inv hB hn hk hB_le (c := 1.5) (by norm_num)).1
  rw [noisyEpsZ2_def]
  calc √((1.5 : ℝ) * (Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ) * k * Real.log 2 /
        ((n : ℝ) * B))
      ≤ √(3 / ((B : ℝ) ^ 3 * Real.logb 2 n)) := by
        refine Real.sqrt_le_sqrt ?_
        simpa [show (2 : ℝ) * (1.5 : ℝ) = 3 by norm_num] using hprod
    _ = √3 / √((B : ℝ) ^ 3 * Real.logb 2 n) := Real.sqrt_div (by norm_num) _

lemma noisyNoiseLead_le {σ_z : ℝ} (hσ : 0 ≤ σ_z) {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n)
    (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyNoiseLead σ_z B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
      ((√6 + √6) * σ_z) / √(Real.logb 2 n) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hez2 := noisyEpsZ2_le hB hn hk hB_le
  have h1 : σ_z * noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n * √(2 * B) ≤
      (√6 * σ_z) / √(Real.logb 2 n) := by
    have hmul : σ_z * (√3 / √((B : ℝ) ^ 3 * Real.logb 2 n)) * √(2 * B) ≤
        (√6 * σ_z) / √(Real.logb 2 n) := by
      have hB3_eq : √((B : ℝ) ^ 3 * Real.logb 2 n) = (B : ℝ) * √(B : ℝ) * √(Real.logb 2 n) := by
        rw [show (B : ℝ) ^ 3 * Real.logb 2 n = (B : ℝ) ^ 2 * ((B : ℝ) * Real.logb 2 n) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB_pos.le,
          Real.sqrt_mul hB_pos.le, mul_assoc]
      have h2B : √(2 * (B : ℝ)) = √2 * √(B : ℝ) := Real.sqrt_mul (by norm_num) _
      have h6 : √2 * √3 = √6 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hinvB : (1 : ℝ) / B ≤ 1 := (div_le_one hB_pos).mpr hB1
      calc σ_z * (√3 / √((B : ℝ) ^ 3 * Real.logb 2 n)) * √(2 * B)
          = (1 / (B : ℝ)) * ((√2 * √3 * σ_z) / √(Real.logb 2 n)) := by
            rw [hB3_eq, h2B]
            have hsB : √(B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
            field_simp [hB_pos.ne', hsB]
        _ ≤ 1 * ((√6 * σ_z) / √(Real.logb 2 n)) := by
            rw [h6]
            exact mul_le_mul_of_nonneg_right hinvB (by positivity)
        _ = (√6 * σ_z) / √(Real.logb 2 n) := one_mul _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hez2 hσ)
      (Real.sqrt_nonneg _)).trans hmul
  have h2 : √(2 * σ_z ^ 2 * (noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ^ 2 *
      B) ≤ (√6 * σ_z) / √(Real.logb 2 n) := by
    have hrew : √(2 * σ_z ^ 2 * (noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ^ 2 *
        B) = σ_z * noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n * √(2 * B) := by
      rw [show 2 * σ_z ^ 2 * (noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ^ 2 *
          B = (σ_z * noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ^ 2 *
          (2 * B) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg hσ (noisyEpsZ2_nonneg _ _ _ _))]
    rw [hrew]; exact h1
  rw [noisyNoiseLead_def]
  exact (add_le_add h1 h2).trans_eq (by ring)

private lemma noisyEpsO_le {ρ σ_z : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) {B k n : ℕ} (hB : 1 ≤ B)
    (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyEpsO B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ρ σ_z ≤
      (ρ ^ 2 * (1 + √(1.5 : ℝ))) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2) +
        (2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
          (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have he1 := noisyEps1_le hB hn hk hB_le
  have he2 := noisyEps2_le hB hn hk hB_le
  have hez1 := noisyEpsZ1_le hB hn hk hB_le
  have hez2 := noisyEpsZ2_le hB hn hk hB_le
  have hB3_ge : Real.logb 2 n ≤ (B : ℝ) ^ 3 * Real.logb 2 n := by
    have hB3_1 : (1 : ℝ) ≤ (B : ℝ) ^ 3 := one_le_pow₀ hB1
    nlinarith
  have hinv_sqrt_log : 1 / √(Real.logb 2 n) = (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hlog_pos.le]; ring_nf
  have hEz1_log : noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
      (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
    calc noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n
        ≤ 1 / √((B : ℝ) ^ 3 * Real.logb 2 n) := hez1
      _ ≤ 1 / √(Real.logb 2 n) :=
          div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hlog_pos)
            (Real.sqrt_le_sqrt hB3_ge)
      _ = (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := hinv_sqrt_log
  have hEz2_log : noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
      √3 * (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
    calc noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n
        ≤ √3 / √((B : ℝ) ^ 3 * Real.logb 2 n) := hez2
      _ ≤ √3 / √(Real.logb 2 n) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (Real.sqrt_pos.mpr hlog_pos)
            (Real.sqrt_le_sqrt hB3_ge)
      _ = √3 * (1 / √(Real.logb 2 n)) := by ring
      _ = √3 * (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by rw [hinv_sqrt_log]
  have hsqrt_rpow : √((Real.logb 2 n) ^ (-(1 : ℝ) / 2)) = (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlog_pos.le]; ring_nf
  have hrpow_mul : (Real.logb 2 n) ^ (-(1 : ℝ) / 2) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) =
      (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
    rw [← Real.rpow_add hlog_pos]; ring_nf
  have hterm1 : noisyEps1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n +
      noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
      (1 + √(1.5 : ℝ)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2) := by
    linarith
  have hsqrt_e1 : √(noisyEps1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ≤
      (Real.logb 2 n) ^ (-(1 : ℝ) / 4) :=
    (Real.sqrt_le_sqrt he1).trans_eq hsqrt_rpow
  have hsqrt_e2 : √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ≤
      (1.5 : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
    calc √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n)
        ≤ √(√(1.5 : ℝ) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2)) := Real.sqrt_le_sqrt he2
      _ = √(√(1.5 : ℝ)) * √((Real.logb 2 n) ^ (-(1 : ℝ) / 2)) :=
          Real.sqrt_mul (Real.sqrt_nonneg _) _
      _ = (1.5 : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
          rw [hsqrt_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hprod1 : noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n *
      √(noisyEps1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ≤
      (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
    calc noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n *
          √(noisyEps1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n)
        ≤ (Real.logb 2 n) ^ (-(1 : ℝ) / 2) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) :=
          mul_le_mul hEz1_log hsqrt_e1 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := hrpow_mul
  have hprod2 : noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n *
      √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ≤
      (√3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4)) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
    calc noisyEpsZ2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n *
          √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n)
        ≤ (√3 * (Real.logb 2 n) ^ (-(1 : ℝ) / 2)) *
            ((1.5 : ℝ) ^ ((1 : ℝ) / 4) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4)) :=
          mul_le_mul hEz2_log hsqrt_e2 (Real.sqrt_nonneg _) (by positivity)
      _ = (√3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4)) * (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
          rw [mul_mul_mul_comm, hrpow_mul]
  rw [noisyEpsO_def]
  have hp1 := mul_le_mul_of_nonneg_left hterm1 (sq_nonneg ρ)
  have hp2 := mul_le_mul_of_nonneg_left (add_le_add hprod1 hprod2)
    (by positivity : 0 ≤ 2 * √2 * ρ * σ_z)
  linarith

private lemma two_rpow_neg_ceil_logb_le {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ)) ≤ 1 / Real.logb 2 n := by
  have hlog_pos : 0 < Real.logb 2 n := by linarith [(logb_two_logb_two_pos hn).1]
  calc (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ))
      ≤ (2 : ℝ) ^ (-Real.logb 2 (Real.logb 2 n)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Nat.le_ceil _))
    _ = ((2 : ℝ) ^ (Real.logb 2 (Real.logb 2 n)))⁻¹ := Real.rpow_neg (by norm_num) _
    _ = 1 / Real.logb 2 n := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hlog_pos, one_div]

private lemma noisyQuantRem_le {ρ σ_z L : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyQuantRem B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ρ σ_z L ≤
      2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L *
        (Real.logb 2 n) ^ (-(3 : ℝ) / 2) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hloglog_ge := logb_two_logb_two_ge_three_fifths hn
  have hmul_B := frame_bound_mul_le hB hn hk hB_le
  have hk_div_n : (k : ℝ) / n ≤ (5 / 3 : ℝ) / ((B : ℝ) ^ 2 * Real.logb 2 n) := by
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have h1 : (B : ℝ) ^ 2 * (k : ℝ) * Real.logb 2 n * (3 / 5 : ℝ) ≤
        (B : ℝ) ^ 2 * ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) := by
      have hnn : 0 ≤ (B : ℝ) ^ 2 * (k : ℝ) * Real.logb 2 n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hloglog_ge hnn]
    linarith
  have hBk_div_n : (B : ℝ) * √((k : ℝ) / n) ≤ √(5 / 3 : ℝ) / √(Real.logb 2 n) := by
    calc (B : ℝ) * √((k : ℝ) / n)
        = √((B : ℝ) ^ 2 * ((k : ℝ) / n)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB_pos.le]
      _ ≤ √((5 / 3 : ℝ) / Real.logb 2 n) := by
          refine Real.sqrt_le_sqrt ?_
          calc (B : ℝ) ^ 2 * ((k : ℝ) / n)
              ≤ (B : ℝ) ^ 2 * ((5 / 3 : ℝ) / ((B : ℝ) ^ 2 * Real.logb 2 n)) :=
                mul_le_mul_of_nonneg_left hk_div_n (sq_nonneg _)
            _ = (5 / 3 : ℝ) / Real.logb 2 n := by field_simp [hB_pos.ne']
      _ = √(5 / 3 : ℝ) / √(Real.logb 2 n) := Real.sqrt_div (by norm_num) _
  have hsqrt_k_div_n : √((k : ℝ) / n) ≤ √(5 / 3 : ℝ) / ((B : ℝ) * √(Real.logb 2 n)) := by
    have hmul := div_le_div_of_nonneg_right hBk_div_n hB_pos.le
    calc √((k : ℝ) / n)
        = ((B : ℝ) * √((k : ℝ) / n)) / B := by field_simp [hB_pos.ne']
      _ ≤ (√(5 / 3 : ℝ) / √(Real.logb 2 n)) / B := hmul
      _ = √(5 / 3 : ℝ) / ((B : ℝ) * √(Real.logb 2 n)) := by ring
  have he2_le : √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n) ≤
      (1.5 : ℝ) ^ ((1 : ℝ) / 4) := by
    have he2 := noisyEps2_le hB hn hk hB_le
    have hlog_inv : (Real.logb 2 n) ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc (Real.logb 2 n) ^ (-(1 : ℝ) / 2)
          ≤ (Real.logb 2 n) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog1.le (by norm_num)
        _ = 1 := Real.rpow_zero _
    calc √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n)
        ≤ √(√(1.5 : ℝ) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2)) := Real.sqrt_le_sqrt he2
      _ ≤ √(√(1.5 : ℝ) * 1) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_inv (Real.sqrt_nonneg _))
      _ = (1.5 : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [mul_one, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
          norm_num
  have h2q := two_rpow_neg_ceil_logb_le hn
  have h53_le : √(5 / 3 : ℝ) ≤ 2 := by
    have hsq : (√(5 / 3 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (5 / 3 : ℝ)]
  have hrpow_three_halves : (1 / Real.logb 2 n) * (1 / √(Real.logb 2 n)) =
      (Real.logb 2 n) ^ (-(3 : ℝ) / 2) := by
    rw [one_div, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg hlog_pos.le,
      ← Real.rpow_add hlog_pos]
    ring_nf
  have hrpow_r4 : (1.5 : ℝ) ^ ((1 : ℝ) / 4) = √(1.5 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [noisyQuantRem_def]
  have hpre : (2 * √3 * σ_z + 2 * √(B : ℝ) * ρ * (√(B : ℝ) +
      √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n))) *
      L * (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ)) * √((k : ℝ) / n) ≤
      (2 * √3 * σ_z / B + 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ))) * L *
        (1 / Real.logb 2 n) * (√(5 / 3 : ℝ) / √(Real.logb 2 n)) := by
    have hsum1 : (2 * √3 * σ_z + 2 * √(B : ℝ) * ρ * (√(B : ℝ) +
        √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n))) *
        √((k : ℝ) / n) ≤
        (2 * √3 * σ_z / B + 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ))) *
          (√(5 / 3 : ℝ) / √(Real.logb 2 n)) := by
      have hterm_z : 2 * √3 * σ_z * √((k : ℝ) / n) ≤
          (2 * √3 * σ_z / B) * (√(5 / 3 : ℝ) / √(Real.logb 2 n)) := by
        calc 2 * √3 * σ_z * √((k : ℝ) / n)
            ≤ 2 * √3 * σ_z * (√(5 / 3 : ℝ) / ((B : ℝ) * √(Real.logb 2 n))) :=
              mul_le_mul_of_nonneg_left hsqrt_k_div_n (by positivity)
          _ = (2 * √3 * σ_z / B) * (√(5 / 3 : ℝ) / √(Real.logb 2 n)) := by ring
      have hterm_r : 2 * √(B : ℝ) * ρ * (√(B : ℝ) +
          √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n)) * √((k : ℝ) / n) ≤
          2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ)) *
            (√(5 / 3 : ℝ) / √(Real.logb 2 n)) := by
        have hfac : 2 * √(B : ℝ) * ρ * (√(B : ℝ) +
            √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n)) ≤
            2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ)) * B := by
          have hsB : √(B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          calc 2 * √(B : ℝ) * ρ * (√(B : ℝ) +
                √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n))
              ≤ 2 * √(B : ℝ) * ρ * (√(B : ℝ) + (1.5 : ℝ) ^ ((1 : ℝ) / 4)) := by
                refine mul_le_mul_of_nonneg_left (add_le_add le_rfl he2_le) (by positivity)
            _ = 2 * ρ * (√(B : ℝ) ^ 2 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) * √(B : ℝ)) := by ring
            _ = 2 * ρ * ((B : ℝ) + (1.5 : ℝ) ^ ((1 : ℝ) / 4) * √(B : ℝ)) := by
                rw [Real.sq_sqrt hB_pos.le]
            _ = 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ)) * B := by
                have hsqB : √(B : ℝ) * √(B : ℝ) = B := Real.mul_self_sqrt hB_pos.le
                field_simp [hsB]
                calc ρ * √(B : ℝ) * ((B : ℝ) + (1.5 : ℝ) ^ ((1 : ℝ) / 4) * √(B : ℝ))
                    = ρ * (B : ℝ) * √(B : ℝ) +
                        ρ * (1.5 : ℝ) ^ ((1 : ℝ) / 4) * (√(B : ℝ) * √(B : ℝ)) := by ring
                  _ = ρ * (B : ℝ) * (√(B : ℝ) + (1.5 : ℝ) ^ ((1 : ℝ) / 4)) := by
                      rw [hsqB]; ring
        calc 2 * √(B : ℝ) * ρ * (√(B : ℝ) +
              √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n)) * √((k : ℝ) / n)
            ≤ (2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ)) * B) * √((k : ℝ) / n) :=
              mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)
          _ = 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ)) * (B * √((k : ℝ) / n)) := by
              ring
          _ ≤ 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ)) *
                (√(5 / 3 : ℝ) / √(Real.logb 2 n)) :=
              mul_le_mul_of_nonneg_left hBk_div_n (by positivity)
      linarith
    calc (2 * √3 * σ_z + 2 * √(B : ℝ) * ρ * (√(B : ℝ) +
          √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n))) *
          L * (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ)) * √((k : ℝ) / n)
        = L * (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ)) *
            ((2 * √3 * σ_z + 2 * √(B : ℝ) * ρ * (√(B : ℝ) +
              √(noisyEps2 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n))) *
              √((k : ℝ) / n)) := by ring
      _ ≤ L * (1 / Real.logb 2 n) *
            ((2 * √3 * σ_z / B + 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ))) *
              (√(5 / 3 : ℝ) / √(Real.logb 2 n))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2q hL) hsum1 (by positivity) (by positivity)
      _ = (2 * √3 * σ_z / B + 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ))) * L *
            (1 / Real.logb 2 n) * (√(5 / 3 : ℝ) / √(Real.logb 2 n)) := by ring
  have hsB1 : (1 : ℝ) ≤ √(B : ℝ) := by simpa using Real.sqrt_le_sqrt hB1
  have hcoeff : 2 * √3 * σ_z / B + 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ)) ≤
      2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2)) := by
    rw [← hrpow_r4]
    have h1 : 2 * √3 * σ_z / B ≤ 2 * √3 * σ_z :=
      div_le_self (by positivity) hB1
    have h2 : (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ) ≤ (1.5 : ℝ) ^ ((1 : ℝ) / 4) :=
      div_le_self (by positivity) hsB1
    nlinarith
  have htail : (1 / Real.logb 2 n) * (√(5 / 3 : ℝ) / √(Real.logb 2 n)) ≤
      2 * (Real.logb 2 n) ^ (-(3 : ℝ) / 2) := by
    calc (1 / Real.logb 2 n) * (√(5 / 3 : ℝ) / √(Real.logb 2 n))
        = √(5 / 3 : ℝ) * ((1 / Real.logb 2 n) * (1 / √(Real.logb 2 n))) := by ring
      _ ≤ 2 * ((1 / Real.logb 2 n) * (1 / √(Real.logb 2 n))) :=
          mul_le_mul_of_nonneg_right h53_le (by positivity)
      _ = 2 * (Real.logb 2 n) ^ (-(3 : ℝ) / 2) := by rw [hrpow_three_halves]
  have hcomb : (2 * √3 * σ_z / B + 2 * ρ * (1 + (1.5 : ℝ) ^ ((1 : ℝ) / 4) / √(B : ℝ))) * L *
      (1 / Real.logb 2 n) * (√(5 / 3 : ℝ) / √(Real.logb 2 n)) ≤
      (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L *
        (2 * (Real.logb 2 n) ^ (-(3 : ℝ) / 2)) := by
    have hm1 := mul_le_mul_of_nonneg_right hcoeff hL
    have hm2 := mul_le_mul hm1 htail (by positivity) (by positivity)
    linarith
  refine hpre.trans (hcomb.trans_eq ?_)
  ring

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Explicit $O((\log_2 n)^{-1/4})$ upper bound on `noisyEpsSqrtSeq` under
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$. -/
theorem noisyEpsSqrtSeq_le {ρ σ_z L : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyEpsSqrtSeq ρ σ_z L B k n ≤
      ρ * √(1 + √(1.5 : ℝ)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
        √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
          (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
        √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L) *
          (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
  have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have heo := noisyEpsO_le hρ hσ hB hn hk hB_le
  have hqr := noisyQuantRem_le hρ hσ hL hB hn hk hB_le
  rw [noisyEpsSqrtSeq_def]
  let a₁ := (ρ ^ 2 * (1 + √(1.5 : ℝ))) * (Real.logb 2 n) ^ (-(1 : ℝ) / 2)
  let a₂ := (2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
    (Real.logb 2 n) ^ (-(3 : ℝ) / 4)
  let a₃ := 2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L *
    (Real.logb 2 n) ^ (-(3 : ℝ) / 2)
  have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; positivity
  have ha₂ : 0 ≤ a₂ := by dsimp [a₂]; positivity
  have ha₃ : 0 ≤ a₃ := by dsimp [a₃]; positivity
  have hsum : noisyEpsO B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ρ σ_z +
      noisyQuantRem B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ρ σ_z L ≤ a₁ + a₂ + a₃ := by
    dsimp [a₁, a₂, a₃]; linarith
  calc √(noisyEpsO B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ρ σ_z +
        noisyQuantRem B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ρ σ_z L)
      ≤ √(a₁ + a₂ + a₃) := Real.sqrt_le_sqrt hsum
    _ ≤ √(a₁ + a₂) + √a₃ := sqrt_add_le (by positivity) ha₃
    _ ≤ √a₁ + √a₂ + √a₃ := add_le_add (sqrt_add_le ha₁ ha₂) le_rfl
    _ = ρ * √(1 + √(1.5 : ℝ)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
          √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
          √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
        have hs1 : √a₁ = ρ * √(1 + √(1.5 : ℝ)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
          dsimp [a₁]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ,
            Real.sqrt_eq_rpow ((Real.logb 2 n) ^ _), ← Real.rpow_mul hlog_pos.le]
          ring_nf
        have hs2 : √a₂ = √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 8) := by
          dsimp [a₂]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((Real.logb 2 n) ^ _),
            ← Real.rpow_mul hlog_pos.le]
          ring_nf
        have hs3 : √a₃ = √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
          dsimp [a₃]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((Real.logb 2 n) ^ _),
            ← Real.rpow_mul hlog_pos.le]
          ring_nf
        rw [hs1, hs2, hs3]

/-- Explicit $O((\log_2 n)^{-1/8})$ upper bound on `noisyUpsilonSeq` under
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$. -/
theorem noisyUpsilonSeq_le {ρ σ_z L : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyUpsilonSeq ρ σ_z L B k n ≤
      (ρ * √(1 + √(1.5 : ℝ)) + (3 - √2) * √(ρ * σ_z)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
        √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
          (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
        √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L) *
          (Real.logb 2 n) ^ (-(3 : ℝ) / 4) := by
  have heps := noisyEpsSqrtSeq_le hρ hσ hL hB hn hk hB_le
  rw [noisyUpsilonSeq_def]
  change noisyEpsSqrtSeq ρ σ_z L B k n +
      (3 - √2) * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) ≤ _
  linarith

private lemma three_sub_sqrt_two_pos : 0 < 3 - √(2 : ℝ) := by
  have hsqrt2_lt : √(2 : ℝ) < 2 := by
    have : (2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_lt_sqrt (by norm_num) this).trans_eq (Real.sqrt_sq (by norm_num))
  linarith

/-- Asymptotic $O((\log_2 n)^{-1/8})$ bound for `noisyUpsilonSeq` along any frame-count schedule
satisfying $1 \le B_n \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$. -/
theorem noisyUpsilonSeq_isBigO (ρ σ_z L : ℝ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    {k : ℕ} (hk : 1 ≤ k) (B : ℕ → ℕ)
    (hB : ∀ᶠ n in atTop,
      1 ≤ B n ∧
        (B n : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    (fun n : ℕ ↦ noisyUpsilonSeq ρ σ_z L (B n) k n) =O[atTop]
      (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ (-(1 : ℝ) / 8)) := by
  rw [isBigO_iff]
  let C : ℝ := (ρ * √(1 + √(1.5 : ℝ)) + (3 - √2) * √(ρ * σ_z)) +
    √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) +
    √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L)
  refine ⟨C, ?_⟩
  filter_upwards [hB, eventually_ge_atTop 3] with n ⟨hBn1, hBn_le⟩ hn3
  have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn3
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have h32 := three_sub_sqrt_two_pos
  have hnn : 0 ≤ noisyUpsilonSeq ρ σ_z L (B n) k n := by
    rw [noisyUpsilonSeq_def]
    exact add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg h32.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hlog_pos.le _))
  have hle := noisyUpsilonSeq_le hρ hσ hL hBn1 hn3 hk hBn_le
  have hr1 : (Real.logb 2 n) ^ (-(1 : ℝ) / 4) ≤ (Real.logb 2 n) ^ (-(1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hlog1.le (by norm_num)
  have hr2 : (Real.logb 2 n) ^ (-(3 : ℝ) / 8) ≤ (Real.logb 2 n) ^ (-(1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hlog1.le (by norm_num)
  have hr3 : (Real.logb 2 n) ^ (-(3 : ℝ) / 4) ≤ (Real.logb 2 n) ^ (-(1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hlog1.le (by norm_num)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _)]
  have hm1 := mul_le_mul_of_nonneg_left hr1
    (by positivity : 0 ≤ ρ * √(1 + √(1.5 : ℝ)) + (3 - √2) * √(ρ * σ_z))
  have hm2 := mul_le_mul_of_nonneg_left hr2
    (by positivity : 0 ≤ √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))))
  have hm3 := mul_le_mul_of_nonneg_left hr3
    (by positivity : 0 ≤ √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L))
  dsimp [C]
  linarith

private lemma tendsto_rpow_logb_two_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ α) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
    have hln : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) =
        fun n : ℕ ↦ (Real.log 2)⁻¹ * Real.log (n : ℝ) := by
      ext n; rw [Real.logb, div_eq_inv_mul]
    rw [hdiv]
    exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr (Real.log_pos (by norm_num))) hln
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp hlog |>.congr fun n ↦ by simp

/-- Explicit bound `noisyGammaSeq L B k n ≤ √(5 / 3) * L * (log₂ n)^(-3/2)` when
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$. -/
theorem noisyGammaSeq_le {L : ℝ} (hL : 0 ≤ L) {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyGammaSeq L B k n ≤ √(5 / 3 : ℝ) * L * (Real.logb 2 n) ^ (-(3 : ℝ) / 2) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog_pos : 0 < Real.logb 2 n := by linarith [(logb_two_logb_two_pos hn).1]
  have hloglog_ge := logb_two_logb_two_ge_three_fifths hn
  have hmul_B := frame_bound_mul_le hB hn hk hB_le
  have hk_div_nB : (k : ℝ) / ((n : ℝ) * B) ≤ (5 / 3 : ℝ) / Real.logb 2 n := by
    rw [div_le_div_iff₀ (by positivity) hlog_pos]
    have hb2 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB1
    have hstep1 : (k : ℝ) * Real.logb 2 n * (3 / 5 : ℝ) ≤
        (B : ℝ) ^ 2 * ((k : ℝ) * Real.logb 2 n * (3 / 5 : ℝ)) := by
      have hnn : 0 ≤ (k : ℝ) * Real.logb 2 n * (3 / 5 : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hb2 hnn]
    have hstep2 : (B : ℝ) ^ 2 * ((k : ℝ) * Real.logb 2 n * (3 / 5 : ℝ)) ≤
        (B : ℝ) ^ 2 * ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hloglog_ge (by positivity)) (sq_nonneg _)
    have hstep3 := mul_le_mul_of_nonneg_right ((hstep1.trans hstep2).trans hmul_B) hB_pos.le
    have hstep4 : (k : ℝ) * Real.logb 2 n * (3 / 5 : ℝ) ≤
        (k : ℝ) * Real.logb 2 n * (3 / 5 : ℝ) * B := by
      have hnn : 0 ≤ (k : ℝ) * Real.logb 2 n * (3 / 5 : ℝ) := by positivity
      simpa using mul_le_mul_of_nonneg_left hB1 hnn
    linarith
  have h2q := two_rpow_neg_ceil_logb_le hn
  rw [noisyGammaSeq_def]
  calc L * (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (Real.logb 2 n)) : ℝ)) * √((k : ℝ) / ((n : ℝ) * B))
      ≤ L * (1 / Real.logb 2 n) * √((5 / 3 : ℝ) / Real.logb 2 n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2q hL) (Real.sqrt_le_sqrt hk_div_nB)
          (Real.sqrt_nonneg _) (by positivity)
    _ = √(5 / 3 : ℝ) * L * ((1 / Real.logb 2 n) * (1 / √(Real.logb 2 n))) := by
        rw [Real.sqrt_div (by norm_num)]; ring
    _ = √(5 / 3 : ℝ) * L * (Real.logb 2 n) ^ (-(3 : ℝ) / 2) := by
        congr 1
        rw [one_div, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg hlog_pos.le,
          ← Real.rpow_add hlog_pos]
        ring_nf

/-- Asymptotic $o((\log_2 n)^{-1})$ decay of `noisyGammaSeq` along any frame-count schedule
satisfying $1 \le B_n \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$. -/
theorem noisyGammaSeq_isLittleO (L : ℝ) (hL : 0 ≤ L) {k : ℕ} (hk : 1 ≤ k) (B : ℕ → ℕ)
    (hB : ∀ᶠ n in atTop,
      1 ≤ B n ∧
        (B n : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    (fun n : ℕ ↦ noisyGammaSeq L (B n) k n) =o[atTop]
      (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ (-(1 : ℝ))) := by
  have hbig : (fun n : ℕ ↦ noisyGammaSeq L (B n) k n) =O[atTop]
      (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ (-(3 : ℝ) / 2)) := by
    rw [isBigO_iff]
    refine ⟨√(5 / 3 : ℝ) * L, ?_⟩
    filter_upwards [hB, eventually_ge_atTop 3] with n ⟨hBn1, hBn_le⟩ hn3
    have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn3
    have hlog_pos : 0 < Real.logb 2 n := by linarith
    have hnn : 0 ≤ noisyGammaSeq L (B n) k n := by rw [noisyGammaSeq_def]; positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _)]
    exact noisyGammaSeq_le hL hBn1 hn3 hk hBn_le
  have hlit : (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ (-(3 : ℝ) / 2)) =o[atTop]
      (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ (-(1 : ℝ))) := by
    rw [isLittleO_iff_tendsto']
    · refine (tendsto_rpow_logb_two_neg (by norm_num : (-(1 : ℝ) / 2) < 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn3
      have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn3
      have hlog_pos : 0 < Real.logb 2 n := by linarith
      rw [← Real.rpow_sub hlog_pos]
      ring_nf
    · filter_upwards [eventually_ge_atTop 3] with n hn3 h0
      have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn3
      have hlog_pos : 0 < Real.logb 2 n := by linarith
      exact absurd h0 (Real.rpow_pos_of_pos hlog_pos _).ne'
  exact hbig.trans_isLittleO hlit

/-- Upper bound `noisyCrossCoeff B k n ≤ (8 / log₂ n)^(1/4)` when
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$. -/
theorem noisyCrossCoeff_le {B k n : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)))) :
    noisyCrossCoeff B k n ≤ (8 / Real.logb 2 n) ^ ((1 : ℝ) / 4) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ⟨hlog1, _⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hez1 := noisyEpsZ1_le hB hn hk hB_le
  have hprod : noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n * √(8 * (B : ℝ)) ≤
      √(8 / Real.logb 2 n) := by
    have hB_le_B3 : 8 / ((B : ℝ) ^ 2 * Real.logb 2 n) ≤ 8 / Real.logb 2 n := by
      have hb2 : Real.logb 2 n ≤ (B : ℝ) ^ 2 * Real.logb 2 n := by
        have : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB1
        nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) hlog_pos hb2
    calc noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n * √(8 * (B : ℝ))
        ≤ (1 / √((B : ℝ) ^ 3 * Real.logb 2 n)) * √(8 * (B : ℝ)) :=
          mul_le_mul_of_nonneg_right hez1 (Real.sqrt_nonneg _)
      _ = √((8 * (B : ℝ)) / ((B : ℝ) ^ 3 * Real.logb 2 n)) := by
          rw [one_div_mul_eq_div, ← Real.sqrt_div (by positivity)]
      _ = √(8 / ((B : ℝ) ^ 2 * Real.logb 2 n)) := by
          congr 1; field_simp [hB_pos.ne']
      _ ≤ √(8 / Real.logb 2 n) := Real.sqrt_le_sqrt hB_le_B3
  rw [noisyCrossCoeff_def]
  calc (noisyEpsZ1 B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n * √(8 * (B : ℝ))) ^ ((1 : ℝ) / 2)
      ≤ (√(8 / Real.logb 2 n)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (mul_nonneg (noisyEpsZ1_nonneg _ _ _ _) (Real.sqrt_nonneg _))
          hprod (by norm_num)
    _ = (8 / Real.logb 2 n) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num

end RemainderAsymptotics

/-! ### 3. High-Probability Noisy Recovery Theorems -/

section NoisyRecoveryTheorems

/-- High-probability full-signal reconstruction error bound for noisy DIP-SCI recovery: under
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$, with probability strictly greater than
$1 - (2^{-0.5 k \log_2 \log_2 n + 3} + e^{-0.3 n})$, the normalized reconstruction error is
bounded by `noisyUpperBound`, whose $p$-independent coefficients satisfy explicit non-asymptotic
bounds matching the $(\log_2 n)^{-1/2}$, $(\log_2 n)^{-1/4}$, $(\log_2 n)^{-1/8}$, and
$o((\log_2 n)^{-1})$ scaling rates. -/
theorem noisy_recovery_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))))
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {D : Fin B → Fin n → Ω → ℝ} {Z : Fin n → Ω → ℝ}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (hZ_indep : iIndepFun Z μ)
    {σ_z : ℝ} (hσ : 0 ≤ σ_z)
    (hZ_law : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ)
    (hDZ_indep : IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ)
    {x : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {L ρ δ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hdip : ∃ θtilde ∈ EuclideanSpace.unitCube k, (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ)
    {xhat : Ω → EuclideanSpace ℝ (Fin B × Fin n)}
    (hxhat : ∀ ω, IsDipSciMinimizer
      (sciForward (fun i j ↦ D i j ω) x + WithLp.toLp 2 (fun j ↦ Z j ω))
      (fun i j ↦ D i j ω) g (xhat ω)) :
    noisyNoiseLead σ_z B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n ≤
        (2 * √6 * σ_z) / √(Real.logb 2 n) ∧
      noisyCrossCoeff B k n ≤ (8 / Real.logb 2 n) ^ ((1 : ℝ) / 4) ∧
      noisyEpsSqrtSeq ρ σ_z L B k n ≤
        ρ * √(1 + √(1.5 : ℝ)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
          √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
          √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 4) ∧
      noisyGammaSeq L B k n ≤ √(5 / 3 : ℝ) * L * (Real.logb 2 n) ^ (-(3 : ℝ) / 2) ∧
      1 - ((2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 3) +
          Real.exp (-0.3 * (n : ℝ))) <
        μ.real {ω | (1 / √((n : ℝ) * B)) * ‖x - xhat ω‖ ≤
          noisyUpperBound B n k δ ρ σ_z L (p : ℝ)} := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  have hn1 : 1 ≤ n := by omega
  obtain ⟨θtilde, hθtilde, hdip_le⟩ := hdip
  refine ⟨(noisyNoiseLead_le hσ hB hn hk hB_le).trans_eq (by ring),
    noisyCrossCoeff_le hB hn hk hB_le,
    noisyEpsSqrtSeq_le hρ hσ hL hB hn hk hB_le,
    noisyGammaSeq_le hL hB hn hk hB_le, ?_⟩
  obtain ⟨G, _hG_meas, hG_good, hG_prob⟩ := noisyGoodSample_prob_gt hB hn hk hρ hσ
    hD_indep hD_law hZ_indep hZ_law hDZ_indep hx_bdd hg_bdd hθtilde
  refine hG_prob.trans_le (measureReal_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq]
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  have hraw := noisy_delta_q_bound hB hn1 hp0 hp1 hρ hσ hL hθtilde (hG_good ω hω) (hxhat ω)
    hg_lip hx_bdd hg_bdd hdip_le
  have hp_sub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hp_prod : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 hp_sub
  have hmp_nn : 0 ≤ maskPoly B (p : ℝ) := maskPoly_nonneg hB hp0.le
  have hmp_le_B : maskPoly B (p : ℝ) ≤ B := maskPoly_le hB ⟨hp0.le, hp1.le⟩
  have hlead1 : σ_z * noisyEpsZ2 B q k n * √(2 * maskPoly B (p : ℝ)) /
        ((p : ℝ) * (1 - (p : ℝ))) ≤
      (σ_z * noisyEpsZ2 B q k n * √(2 * (B : ℝ))) / ((p : ℝ) * (1 - (p : ℝ))) := by
    refine div_le_div_of_nonneg_right ?_ hp_prod.le
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmp_le_B (by norm_num)))
      (mul_nonneg hσ (noisyEpsZ2_nonneg B q k n))
  let t₁ := 2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * maskPoly B (p : ℝ) /
    ((p : ℝ) * (1 - (p : ℝ))) ^ 2
  let t₂ := maskPoly B (p : ℝ) * δ ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))
  let t₃ := noisyEpsZ1 B q k n * √(8 * maskPoly B (p : ℝ)) * δ * σ_z /
    ((p : ℝ) * (1 - (p : ℝ)))
  let t₄ := (noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) /
    ((p : ℝ) * (1 - (p : ℝ)))
  have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have ht₂ : 0 ≤ t₂ := by dsimp [t₂]; positivity
  have ht₃ : 0 ≤ t₃ := by dsimp [t₃]; have := noisyEpsZ1_nonneg B q k n; positivity
  have ht₄ : 0 ≤ t₄ := by
    dsimp [t₄]
    have := noisyEpsO_nonneg B q k n hρ hσ; have := noisyQuantRem_nonneg B q k n hρ hσ hL
    positivity
  have hrad_eq : (1 / ((p : ℝ) * (1 - (p : ℝ)))) *
      (2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * maskPoly B (p : ℝ) /
          ((p : ℝ) * (1 - (p : ℝ))) +
        maskPoly B (p : ℝ) * δ ^ 2 +
        noisyEpsZ1 B q k n * √(8 * maskPoly B (p : ℝ)) * δ * σ_z +
        noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) =
      t₁ + t₂ + t₃ + t₄ := by
    dsimp [t₁, t₂, t₃, t₄]; field_simp [hp_prod.ne']; ring
  have hrad_sqrt : √(t₁ + t₂ + t₃ + t₄) ≤ √t₁ + √t₂ + √t₃ + √t₄ := by
    calc √(t₁ + t₂ + t₃ + t₄)
        ≤ √(t₁ + t₂ + t₃) + √t₄ := sqrt_add_le (by positivity) ht₄
      _ ≤ √(t₁ + t₂) + √t₃ + √t₄ := add_le_add (sqrt_add_le (by positivity) ht₃) le_rfl
      _ ≤ √t₁ + √t₂ + √t₃ + √t₄ :=
          add_le_add (add_le_add (sqrt_add_le ht₁ ht₂) le_rfl) le_rfl
  have hst1 : √t₁ ≤ √(2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * B) /
      ((p : ℝ) * (1 - (p : ℝ))) := by
    dsimp [t₁]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hp_prod.le]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hp_prod.le
    exact mul_le_mul_of_nonneg_left hmp_le_B (by positivity)
  have hst2 : √t₂ = δ * √(1 + (B : ℝ) * (p : ℝ) / (1 - (p : ℝ))) := by
    dsimp [t₂]
    have hdiv : maskPoly B (p : ℝ) * δ ^ 2 / ((p : ℝ) * (1 - (p : ℝ))) =
        δ ^ 2 * (maskPoly B (p : ℝ) / ((p : ℝ) * (1 - (p : ℝ)))) := by ring
    rw [hdiv, maskPoly_div_eq hp0.ne' hp1.ne, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]
  have hst3 : √t₃ ≤ noisyCrossCoeff B k n * √(δ * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) := by
    dsimp [t₃]
    have hle : noisyEpsZ1 B q k n * √(8 * maskPoly B (p : ℝ)) * δ * σ_z /
        ((p : ℝ) * (1 - (p : ℝ))) ≤
        (noisyEpsZ1 B q k n * √(8 * (B : ℝ))) * (δ * σ_z / ((p : ℝ) * (1 - (p : ℝ)))) := by
      have hm : √(8 * maskPoly B (p : ℝ)) ≤ √(8 * (B : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmp_le_B (by norm_num))
      have hm2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (noisyEpsZ1_nonneg B q k n)) hδ) hσ
      exact (div_le_div_of_nonneg_right hm2 hp_prod.le).trans_eq (by ring)
    refine (Real.sqrt_le_sqrt hle).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (noisyEpsZ1_nonneg B q k n) (Real.sqrt_nonneg _)),
      noisyCrossCoeff_def, Real.sqrt_eq_rpow (noisyEpsZ1 B q k n * _)]
  have hst4 : √t₄ = noisyEpsSqrtSeq ρ σ_z L B k n / √((p : ℝ) * (1 - (p : ℝ))) := by
    dsimp [t₄]
    have := noisyEpsO_nonneg B q k n hρ hσ; have := noisyQuantRem_nonneg B q k n hρ hσ hL
    rw [Real.sqrt_div (by positivity), noisyEpsSqrtSeq_def]
  rw [hrad_eq] at hraw
  rw [noisyUpperBound_def]
  dsimp only
  rw [noisyNoiseLead_def, noisyGammaSeq_def]
  have hadd_lead : σ_z * noisyEpsZ2 B q k n * √(2 * (B : ℝ)) / ((p : ℝ) * (1 - (p : ℝ))) +
      √(2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * B) / ((p : ℝ) * (1 - (p : ℝ))) =
      (σ_z * noisyEpsZ2 B q k n * √(2 * (B : ℝ)) +
        √(2 * σ_z ^ 2 * (noisyEpsZ2 B q k n) ^ 2 * B)) / ((p : ℝ) * (1 - (p : ℝ))) :=
    (add_div _ _ _).symm
  linarith

private lemma fourth_root_sum_mul_eight_quarter_le :
    (√(0.5 : ℝ) + √(1.5 : ℝ)) ^ ((1 : ℝ) / 2) * (16 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 := by
  have h1 : √(0.5 : ℝ) + √(1.5 : ℝ) ≤ 2 := by
    have hs1 : √(0.5 : ℝ) ≤ 3 / 4 := by
      have : (0.5 : ℝ) ≤ (3 / 4) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
    have hs2 : √(1.5 : ℝ) ≤ 5 / 4 := by
      have : (1.5 : ℝ) ≤ (5 / 4) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2_sqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 / 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (n := 2) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (√(0.5 : ℝ) + √(1.5 : ℝ)) ^ ((1 : ℝ) / 2) * (16 : ℝ) ^ ((1 : ℝ) / 4)
      ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * 2 := by
        rw [h16]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) (by norm_num)
    _ ≤ (3 / 2) * 2 := mul_le_mul_of_nonneg_right h2_sqrt (by norm_num)
    _ = 3 := by norm_num

/-- High-probability frame-average reconstruction error bound for noisy DIP-SCI recovery: under
$B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$ and $0 < p \le 1$, with probability strictly
greater than $1 - (2^{-0.5 k \log_2 \log_2 n + 3} + e^{-0.3 n})$, the frame-mean recovery error
$\frac{1}{\sqrt{n}}\|\bar{\mathbf{x}} - \hat{\bar{\mathbf{x}}}\|_2$ is bounded by
`noisyFrameAvgUpperBound`. -/
theorem noisy_frame_average_recovery_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hB_le : (B : ℝ) ≤ √((n : ℝ) / ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))))
    {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {D : Fin B → Fin n → Ω → ℝ} {Z : Fin n → Ω → ℝ}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (hZ_indep : iIndepFun Z μ)
    {σ_z : ℝ} (hσ : 0 ≤ σ_z)
    (hZ_law : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ)
    (hDZ_indep : IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ)
    {x : EuclideanSpace ℝ (Fin B × Fin n)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin n)}
    {L ρ δ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hx_bdd : ∀ i j, |x (i, j)| ≤ ρ / 2)
    (hg_bdd : ∀ θ ∈ EuclideanSpace.unitCube k, ∀ i j, |g θ (i, j)| ≤ ρ / 2)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (EuclideanSpace.unitCube k))
    (hdip : ∃ θtilde ∈ EuclideanSpace.unitCube k, (1 / √((n : ℝ) * B)) * ‖x - g θtilde‖ ≤ δ)
    {xhat : Ω → EuclideanSpace ℝ (Fin B × Fin n)}
    (hxhat : ∀ ω, IsDipSciMinimizer
      (sciForward (fun i j ↦ D i j ω) x + WithLp.toLp 2 (fun j ↦ Z j ω))
      (fun i j ↦ D i j ω) g (xhat ω)) :
    noisyUpsilonSeq ρ σ_z L B k n ≤
        (ρ * √(1 + √(1.5 : ℝ)) + (3 - √2) * √(ρ * σ_z)) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) +
          √(2 * √2 * ρ * σ_z * (1 + √3 * (1.5 : ℝ) ^ ((1 : ℝ) / 4))) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 8) +
          √(2 * (2 * √3 * σ_z + 2 * ρ * (1 + √(1.5 : ℝ) ^ ((1 : ℝ) / 2))) * L) *
            (Real.logb 2 n) ^ (-(3 : ℝ) / 4) ∧
      1 - ((2 : ℝ) ^ (-(0.5 : ℝ) * (k : ℝ) * Real.logb 2 (Real.logb 2 n) + 3) +
          Real.exp (-0.3 * (n : ℝ))) <
        μ.real {ω | (1 / √(n : ℝ)) * ‖frameAverage x - frameAverage (xhat ω)‖ ≤
          noisyFrameAvgUpperBound B n k δ ρ σ_z L (p : ℝ)} := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  have hn1 : 1 ≤ n := by omega
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  obtain ⟨θtilde, hθtilde, hdip_le⟩ := hdip
  refine ⟨noisyUpsilonSeq_le hρ hσ hL hB hn hk hB_le, ?_⟩
  obtain ⟨G, _hG_meas, hG_good, hG_prob⟩ := noisyGoodSample_prob_gt hB hn hk hρ hσ
    hD_indep hD_law hZ_indep hZ_law hDZ_indep hx_bdd hg_bdd hθtilde
  refine hG_prob.trans_le (measureReal_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, noisyFrameAvgUpperBound_def]
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  have hraw := noisy_frameAverage_bound_raw hB hn1 hp0 p.2.2 hρ hσ hL hθtilde (hG_good ω hω)
    (hxhat ω) hg_lip hx_bdd hg_bdd hdip_le
  have hmp_nn : 0 ≤ maskPoly B (p : ℝ) := maskPoly_nonneg hB hp0.le
  have hmp_le_B : maskPoly B (p : ℝ) ≤ B := maskPoly_le hB ⟨hp0.le, p.2.2⟩
  have hsplit_rad : √((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z *
        √(8 * maskPoly B (p : ℝ)) +
      noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) ≤
      √((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z * √(8 * maskPoly B (p : ℝ))) +
        √(noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L) := by
    have h1 : 0 ≤ (noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z *
        √(8 * maskPoly B (p : ℝ)) := by
      have := noisyEpsZ1_nonneg B q k n; have := noisyEpsZ2_nonneg B q k n
      positivity
    have h2 : 0 ≤ noisyEpsO B q k n ρ σ_z + noisyQuantRem B q k n ρ σ_z L :=
      add_nonneg (noisyEpsO_nonneg B q k n hρ hσ) (noisyQuantRem_nonneg B q k n hρ hσ hL)
    rw [add_assoc]
    exact sqrt_add_le h1 h2
  have hez_sum : noisyEpsZ1 B q k n + noisyEpsZ2 B q k n ≤
      (√(0.5 : ℝ) + √(1.5 : ℝ)) * √(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) := by
    have hq2 : (q : ℝ) * Real.log 2 ≤ 2 * Real.logb 2 (Real.logb 2 n) := by
      linarith [ceil_logb_two_logb_two_mul_log_two_div_two_le hn]
    have hfac : ∀ {c : ℝ}, 0 ≤ c →
        √(c * (q : ℝ) * k * Real.log 2 / ((n : ℝ) * B)) ≤
          √c * √(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) := fun {c} hc ↦ by
      have hle : c * (q : ℝ) * k * Real.log 2 / ((n : ℝ) * B) ≤
          c * (2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) := by
        rw [show c * (q : ℝ) * k * Real.log 2 / ((n : ℝ) * B) =
          c * (((q : ℝ) * Real.log 2) * k / ((n : ℝ) * B)) by ring,
          show c * (2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) =
          c * ((2 * Real.logb 2 (Real.logb 2 n)) * k / ((n : ℝ) * B)) by ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hq2 hk_pos.le) (by positivity)) hc
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul hc _)
    rw [noisyEpsZ1_def, noisyEpsZ2_def]
    linarith [hfac (by norm_num : (0 : ℝ) ≤ 0.5), hfac (by norm_num : (0 : ℝ) ≤ 1.5)]
  let A : ℝ := ((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B (p : ℝ)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hmid : (1 / ((p : ℝ) * √(B : ℝ))) *
      √((noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z * √(8 * maskPoly B (p : ℝ))) ≤
      (1 / ((p : ℝ) * √(B : ℝ))) * (3 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4)) := by
    have hmul_in : (noisyEpsZ1 B q k n + noisyEpsZ2 B q k n) * ρ * σ_z *
        √(8 * maskPoly B (p : ℝ)) ≤
        ((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * (ρ * σ_z) *
          √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) * maskPoly B (p : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hez_sum hρ) hσ) (Real.sqrt_nonneg (8 * maskPoly B (p : ℝ)))
      refine hm.trans_eq ?_
      have hprod_sqrt : √(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
          √(8 * maskPoly B (p : ℝ)) =
          √16 * √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
            maskPoly B (p : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      calc (√(0.5 : ℝ) + √(1.5 : ℝ)) *
            √(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) * ρ * σ_z *
            √(8 * maskPoly B (p : ℝ))
          = (√(0.5 : ℝ) + √(1.5 : ℝ)) * (ρ * σ_z) *
              (√(2 * (k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
                √(8 * maskPoly B (p : ℝ))) := by ring
        _ = ((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * (ρ * σ_z) *
              √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
                maskPoly B (p : ℝ)) := by rw [hprod_sqrt]; ring
    have hsqrt_in := Real.sqrt_le_sqrt hmul_in
    have hB_rpow : (1 / (B : ℝ)) ^ ((1 : ℝ) / 4) ≤ 1 := by
      have h1B : (1 : ℝ) / B ≤ 1 := (div_le_one hB_pos).mpr hB1
      exact (Real.rpow_le_rpow (by positivity) h1B (by norm_num)).trans_eq (Real.one_rpow _)
    have hrad_A : √(√(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
        maskPoly B (p : ℝ))) ≤ A ^ ((1 : ℝ) / 4) := by
      have heq_in : ((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
          maskPoly B (p : ℝ) = (1 / (B : ℝ)) * A := by dsimp [A]; ring
      rw [heq_in, Real.sqrt_eq_rpow (√_), Real.sqrt_eq_rpow ((1 / (B : ℝ)) * A),
        ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
        Real.mul_rpow (by positivity) hA_nn]
      exact (mul_le_mul_of_nonneg_right hB_rpow (Real.rpow_nonneg hA_nn _)).trans_eq (one_mul _)
    have hconst_le : √((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) ≤ 3 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (√0.5 + √1.5),
        Real.sqrt_eq_rpow (√16), Real.sqrt_eq_rpow 16, ← Real.rpow_mul (by norm_num),
        show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      exact fourth_root_sum_mul_eight_quarter_le
    have hsplit1 : √(((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * (ρ * σ_z) *
        √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) * maskPoly B (p : ℝ))) =
        √((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * √(ρ * σ_z) *
          √(√(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) *
            maskPoly B (p : ℝ))) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hprod_le : √(((√(0.5 : ℝ) + √(1.5 : ℝ)) * √16) * (ρ * σ_z) *
        √(((k : ℝ) * Real.logb 2 (Real.logb 2 n) / ((n : ℝ) * B)) * maskPoly B (p : ℝ))) ≤
        3 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) := by
      rw [hsplit1]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _)) hrad_A
        (Real.sqrt_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (hsqrt_in.trans hprod_le) (by positivity)
  have hA_rpow_le : A ^ ((1 : ℝ) / 4) ≤ (Real.logb 2 n) ^ (-(1 : ℝ) / 4) := by
    have hmul_B := frame_bound_mul_le hB hn hk hB_le
    have hB_le_B2 : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
    have hA_le_inv : A ≤ (Real.logb 2 n)⁻¹ := by
      dsimp [A]
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      have h1 : (k : ℝ) * Real.logb 2 (Real.logb 2 n) * maskPoly B (p : ℝ) * Real.logb 2 n ≤
          (B : ℝ) ^ 2 * ((k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n)) := by
        have hmp_B2 : maskPoly B (p : ℝ) ≤ (B : ℝ) ^ 2 := hmp_le_B.trans hB_le_B2
        have hnn : 0 ≤ (k : ℝ) * Real.logb 2 n * Real.logb 2 (Real.logb 2 n) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmp_B2 hnn]
      have h2 : (Real.logb 2 n)⁻¹ * n * Real.logb 2 n = n := by
        field_simp [hlog_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_right hA_nn hlog_pos.le]
    refine (Real.rpow_le_rpow hA_nn hA_le_inv (by norm_num)).trans_eq ?_
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hlog_pos.le]
    norm_num
  have hsplit_three : (1 / ((p : ℝ) * √(B : ℝ))) * (3 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4)) ≤
      (1 / (p : ℝ)) * √(2 * ρ * σ_z / B) * A ^ ((1 : ℝ) / 4) +
        (1 / ((p : ℝ) * √(B : ℝ))) *
          ((3 - √2) * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4)) := by
    have hlead_eq : (1 / ((p : ℝ) * √(B : ℝ))) * (√2 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4)) =
        (1 / (p : ℝ)) * √(2 * ρ * σ_z / B) * A ^ ((1 : ℝ) / 4) := by
      have hs2 : √2 * √(ρ * σ_z) = √(2 * ρ * σ_z) := by
        rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (1 / ((p : ℝ) * √(B : ℝ))) * (√2 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4)) =
        (1 / (p : ℝ)) * ((√2 * √(ρ * σ_z)) / √(B : ℝ)) * A ^ ((1 : ℝ) / 4) by ring,
        hs2, Real.sqrt_div (by positivity)]
    have hrem_le : (3 - √2) * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) ≤
        (3 - √2) * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hA_rpow_le
        (mul_nonneg three_sub_sqrt_two_pos.le (Real.sqrt_nonneg _))
    have hrem_scaled := mul_le_mul_of_nonneg_left hrem_le
      (by positivity : 0 ≤ 1 / ((p : ℝ) * √(B : ℝ)))
    have hdecomp : 3 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) =
        √2 * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) +
          (3 - √2) * √(ρ * σ_z) * A ^ ((1 : ℝ) / 4) := by ring
    rw [hdecomp, mul_add, hlead_eq]
    linarith
  have hquant_le : L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B)) ≤
      (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) := by
    have h2q := two_rpow_neg_ceil_logb_le hn
    calc L * (2 : ℝ) ^ (-(q : ℝ)) * √((k : ℝ) / ((n : ℝ) * B))
        ≤ L * (1 / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2q hL) (Real.sqrt_nonneg _)
      _ = (L / Real.logb 2 n) * √((k : ℝ) / ((n : ℝ) * B)) := by ring
  have hrad_mul := mul_le_mul_of_nonneg_left hsplit_rad
    (by positivity : 0 ≤ 1 / ((p : ℝ) * √(B : ℝ)))
  rw [mul_add] at hrad_mul
  rw [noisyUpsilonSeq_def]
  dsimp only
  rw [mul_add]
  dsimp [A] at hmid hsplit_three
  linarith

end NoisyRecoveryTheorems

end Papers.arxiv_2406_03694
