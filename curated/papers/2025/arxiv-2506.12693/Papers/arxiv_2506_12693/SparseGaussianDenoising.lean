module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Xi Chen, Shirin Jalali,
   "Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework",
   arXiv:2506.12693 (v1), https://arxiv.org/abs/2506.12693v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2506_12693.GaussianDenoising

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic

/-!
# Compression-Based AWGN Denoising of $k$-Sparse Signals

This module formalizes Corollary 1 and Appendix A.3 of Ali Zafari, Xi Chen, and Shirin Jalali,
*Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms:

1. **The $k$-sparse $\ell_\infty$-unit-ball signal class** (`kSparseUnitBox`) and rate-distortion
   parameters (`sparseAWGNConst`, `sparseAWGNRateOverhead`, `sparseAWGNResidual`,
   `sparseAWGNRate`).
2. **Explicit support-and-scalar quantization code** (`kSparseCompressionCode`) for $k$-sparse
   signals in $\mathbb{R}^n$ ($1 \le k \le n$) operating at distortion $\delta = 1/n$ and rate
   $R = k \log_2(n/k) + n \gamma_n$.
3. **High-probability root-MSE and per-symbol MSE bounds** (`sparse_awgn_error_bound`,
   `sparse_awgnDenoiser_error_bound`, `exists_kSparse_awgnDenoiser_error_bound`,
   `sparse_awgn_perSymbolMSE_bound`, `sparse_awgnDenoiser_perSymbolMSE_bound`,
   `sparse_awgnDenoiser_error_bound_productMeasure`) scaling at the minimax rate
   $\sigma_z^2 \frac{k}{n} \log(n / k)$.

## Main declarations

* `Papers.arxiv_2506_12693.kSparseUnitBox`, `Papers.arxiv_2506_12693.mem_kSparseUnitBox_iff`:
  the class $\mathcal{Q}_n = \{x \in \mathbb{R}^n : \|x\|_0 \le k,\; \|x\|_\infty \le 1\}$.
* `Papers.arxiv_2506_12693.sparseAWGNConst`, `Papers.arxiv_2506_12693.sparseAWGNRateOverhead`,
  `Papers.arxiv_2506_12693.sparseAWGNResidual`, `Papers.arxiv_2506_12693.sparseAWGNRate`:
  constants and rate expressions for $k$-sparse AWGN compression-based denoising.
* `Papers.arxiv_2506_12693.kSparseCompressionCode`: explicit lossy compression code for
  `kSparseUnitBox n k` operating at distortion $\delta = 1/n$ and rate `sparseAWGNRate n k`.
* `Papers.arxiv_2506_12693.sparse_awgn_error_bound`,
  `Papers.arxiv_2506_12693.sparse_awgnDenoiser_error_bound`,
  `Papers.arxiv_2506_12693.exists_kSparse_awgnDenoiser_error_bound`,
  `Papers.arxiv_2506_12693.sparse_awgn_perSymbolMSE_bound`,
  `Papers.arxiv_2506_12693.sparse_awgnDenoiser_perSymbolMSE_bound`,
  `Papers.arxiv_2506_12693.sparse_awgnDenoiser_error_bound_productMeasure`: high-probability
  $k$-sparse AWGN denoising error bounds and canonical product-space instantiation.

## Source correspondence

* Section 3, Corollary 1 (`cor:1`, `eq:cor1-result`, `main.tex` lines 301–315) and Appendix A.3
  (`main.tex` lines 1175–1231):
  `kSparseUnitBox`, `sparseAWGNConst`, `sparseAWGNRateOverhead`, `sparseAWGNResidual`,
  `sparseAWGNRate`, `kSparseCompressionCode`, `sparse_awgn_error_bound`,
  `sparse_awgnDenoiser_error_bound`, `exists_kSparse_awgnDenoiser_error_bound`,
  `sparse_awgn_perSymbolMSE_bound`, `sparse_awgnDenoiser_perSymbolMSE_bound`,
  `sparse_awgnDenoiser_error_bound_productMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace Nat NNReal ProbabilityTheory

noncomputable section

/-! ### 1. $k$-sparse signals in the $\ell_\infty$ unit ball and rate constants -/

/-- The class $\mathcal{Q}_n = \{x \in \mathbb{R}^n : \|x\|_0 \le k,\; \|x\|_\infty \le 1\}$
of $k$-sparse signals in the $\ell_\infty$ unit ball of $\mathbb{R}^n$. -/
def kSparseUnitBox (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card ≤ k ∧ ∀ i : Fin n, |x i| ≤ 1}

/-- Definitional expansion of `kSparseUnitBox`. -/
theorem kSparseUnitBox_def (n k : ℕ) :
    kSparseUnitBox n k =
      {x | (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card ≤ k ∧ ∀ i : Fin n, |x i| ≤ 1} :=
  rfl

/-- Membership characterization for `kSparseUnitBox`. -/
@[simp, grind =]
theorem mem_kSparseUnitBox_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ kSparseUnitBox n k ↔
      (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card ≤ k ∧ ∀ i : Fin n, |x i| ≤ 1 :=
  Iff.rfl

/-- Factor $C(\eta) = 2 (1 + 2\sqrt{\eta}) \sqrt{2 \ln 2}$ scaling the rate term in sparse AWGN
compression-based denoising. -/
def sparseAWGNConst (η : ℝ) : ℝ :=
  2 * (1 + 2 * Real.sqrt η) * Real.sqrt (2 * Real.log 2)

/-- Definitional expansion of `sparseAWGNConst`. -/
theorem sparseAWGNConst_def (η : ℝ) :
    sparseAWGNConst η = 2 * (1 + 2 * Real.sqrt η) * Real.sqrt (2 * Real.log 2) := rfl

/-- Support and scalar quantization bit overhead $c_k = \log_2 k + k (\log_2 e + 1)$. -/
def sparseAWGNRateOverhead (k : ℕ) : ℝ :=
  Real.logb 2 (k : ℝ) + (k : ℝ) * (Real.logb 2 (Real.exp 1) + 1)

/-- Definitional expansion of `sparseAWGNRateOverhead`. -/
theorem sparseAWGNRateOverhead_def (k : ℕ) :
    sparseAWGNRateOverhead k =
      Real.logb 2 (k : ℝ) + (k : ℝ) * (Real.logb 2 (Real.exp 1) + 1) := rfl

/-- Residual normalized rate term
$\gamma_n = \frac{k \log_2 k}{2n} + \frac{\log_2 k + k(\log_2 e + 1)}{n}$. -/
def sparseAWGNResidual (n k : ℕ) : ℝ :=
  ((k : ℝ) * Real.logb 2 (k : ℝ)) / (2 * (n : ℝ)) + sparseAWGNRateOverhead k / (n : ℝ)

/-- Definitional expansion of `sparseAWGNResidual`. -/
theorem sparseAWGNResidual_def (n k : ℕ) :
    sparseAWGNResidual n k =
      ((k : ℝ) * Real.logb 2 (k : ℝ)) / (2 * (n : ℝ)) + sparseAWGNRateOverhead k / (n : ℝ) := rfl

/-- Total compression rate $R = k \log_2(n/k) + n \gamma_n$ of the $k$-sparse lossy compression
code at distortion $\delta = 1/n$. -/
def sparseAWGNRate (n k : ℕ) : ℝ :=
  (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + (n : ℝ) * sparseAWGNResidual n k

/-- Definitional expansion of `sparseAWGNRate`. -/
theorem sparseAWGNRate_def (n k : ℕ) :
    sparseAWGNRate n k =
      (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + (n : ℝ) * sparseAWGNResidual n k := rfl

/-! ### 2. Explicit lossy compression code for `kSparseUnitBox` -/

/-- Positivity of `sparseAWGNRateOverhead k` for $k \ge 1$. -/
lemma sparseAWGNRateOverhead_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < sparseAWGNRateOverhead k := by
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) := Real.logb_nonneg one_lt_two hk_one
  have hloge_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]; exact div_pos zero_lt_one (Real.log_pos one_lt_two)
  unfold sparseAWGNRateOverhead; nlinarith

/-- Positivity of `sparseAWGNResidual n k` for $1 \le k \le n$. -/
lemma sparseAWGNResidual_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < sparseAWGNResidual n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn))
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) := Real.logb_nonneg one_lt_two hk_one
  have hover_pos : 0 < sparseAWGNRateOverhead k := sparseAWGNRateOverhead_pos hk
  unfold sparseAWGNResidual
  exact add_pos_of_nonneg_of_pos (by positivity) (div_pos hover_pos hn_pos)

/-- For $1 \le k \le n$, `sparseAWGNRate n k` is bounded below by $k \log_2(n/k)$. -/
lemma mul_logb_le_sparseAWGNRate {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ sparseAWGNRate n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn))
  have hres_pos : 0 < sparseAWGNResidual n k := sparseAWGNResidual_pos hk hkn
  unfold sparseAWGNRate; linarith [mul_pos hn_pos hres_pos]

/-- Positivity of `sparseAWGNRate n k` for $1 \le k \le n$. -/
lemma sparseAWGNRate_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < sparseAWGNRate n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkn_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hdiv_ge_one : 1 ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr hkn_real
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) := Real.logb_nonneg one_lt_two hdiv_ge_one
  have hres_pos : 0 < sparseAWGNResidual n k := sparseAWGNResidual_pos hk hkn
  unfold sparseAWGNRate
  exact add_pos_of_nonneg_of_pos (mul_nonneg hk_pos.le hlog_nn) (mul_pos hn_pos hres_pos)

private lemma two_rpow_sparseAWGNRate {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (2 : ℝ) ^ (sparseAWGNRate n k) =
      (k : ℝ) * (((n : ℝ) / (k : ℝ)) * Real.exp 1) ^ k * (2 * Real.sqrt (k : ℝ)) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hdiv_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hA_pos : 0 < (2 : ℝ) ^ (sparseAWGNRate n k) := Real.rpow_pos_of_pos zero_lt_two _
  have hB_pos :
      0 < (k : ℝ) * (((n : ℝ) / (k : ℝ)) * Real.exp 1) ^ k * (2 * Real.sqrt (k : ℝ)) ^ k := by
    positivity
  rw [← Real.exp_log hA_pos, ← Real.exp_log hB_pos]
  congr 1
  rw [Real.log_rpow zero_lt_two,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hk_pos.ne' (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_mul hdiv_pos.ne' (Real.exp_pos 1).ne',
    Real.log_mul two_ne_zero hsqrt_pos.ne',
    Real.log_exp, Real.log_sqrt hk_pos.le]
  unfold sparseAWGNRate sparseAWGNResidual sparseAWGNRateOverhead Real.logb
  rw [Real.log_exp]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hn_ne, hlog2_ne]; ring

private lemma choose_le_div_mul_exp_pow {n k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (((n : ℝ) / (k : ℝ)) * Real.exp 1) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hfact_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc_nat : k ! * Nat.choose n k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
  have hdesc : (k ! : ℝ) * (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hdesc_nat
  have hexp_fact : (k : ℝ) ^ k / (k ! : ℝ) ≤ (Real.exp 1) ^ k := by
    calc
      (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
      _ = Real.exp ((k : ℝ) * 1) := by rw [mul_one]
      _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
  have hpow_le : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k ! : ℝ) := by
    rwa [div_le_iff₀ hfact_pos] at hexp_fact
  have hmul : (k : ℝ) ^ k * (Nat.choose n k : ℝ) ≤ ((n : ℝ) * Real.exp 1) ^ k := by
    calc
      (k : ℝ) ^ k * (Nat.choose n k : ℝ)
        ≤ ((Real.exp 1) ^ k * (k ! : ℝ)) * (Nat.choose n k : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ = (Real.exp 1) ^ k * ((k ! : ℝ) * (Nat.choose n k : ℝ)) := by ring
      _ ≤ (Real.exp 1) ^ k * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hdesc (by positivity)
      _ = ((n : ℝ) * Real.exp 1) ^ k := by rw [mul_pow, mul_comm]
  rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (pow_pos hk_pos k)]; linarith

private lemma two_mul_ceil_sqrt_pow_le {k : ℕ} (hk : 1 ≤ k) :
    2 * ((Nat.ceil (Real.sqrt (k : ℝ)) : ℕ) : ℝ) ^ k ≤
      (k : ℝ) * (2 * Real.sqrt (k : ℝ)) ^ k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [Real.sqrt_one]
  · have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hsqrt_ge_one : 1 ≤ Real.sqrt (k : ℝ) := Real.one_le_sqrt.mpr hk1_real
    have hceil_le : ((Nat.ceil (Real.sqrt (k : ℝ)) : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have hlt := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (k : ℝ))).le
      linarith
    have hpow_le :
        ((Nat.ceil (Real.sqrt (k : ℝ)) : ℕ) : ℝ) ^ k ≤ (2 * Real.sqrt (k : ℝ)) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le k
    exact mul_le_mul hk2_real hpow_le (by positivity) (by positivity)

/-- Midpoint scalar quantization levels
$q_j = -1 + \frac{2j + 1}{m} \in [-1, 1]$ for $j \in \{0, \ldots, m - 1\}$. -/
def quantPoint (m : ℕ) (q : Fin m) : ℝ :=
  -1 + (2 * (q.1 : ℝ) + 1) / (m : ℝ)

/-- Uniform scalar quantizer index mapping $v \in [-1, 1]$ to the bin index
$\min(\lfloor (v + 1) m / 2 \rfloor, m - 1) \in \mathrm{Fin}\, m$. -/
def quantIndex (m : ℕ) (hm : 0 < m) (v : ℝ) : Fin m :=
  ⟨min (Nat.floor ((v + 1) * (m : ℝ) / 2)) (m - 1), by omega⟩

private lemma abs_sub_quantPoint_quantIndex_le {m : ℕ} (hm : 0 < m) {v : ℝ} (hv : |v| ≤ 1) :
    |v - quantPoint m (quantIndex m hm v)| ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨hv_lo, hv_hi⟩ := abs_le.mp hv
  let t : ℝ := (v + 1) * (m : ℝ) / 2
  have ht_nn : 0 ≤ t := by dsimp [t]; nlinarith
  have ht_le_m : t ≤ (m : ℝ) := by dsimp [t]; nlinarith
  let j : ℕ := min (Nat.floor t) (m - 1)
  have hj_bounds : (j : ℝ) ≤ t ∧ t ≤ (j : ℝ) + 1 := by
    by_cases hlt : Nat.floor t ≤ m - 1
    · have hj_eq : j = Nat.floor t := Nat.min_eq_left hlt
      rw [hj_eq]; exact ⟨Nat.floor_le ht_nn, (Nat.lt_floor_add_one t).le⟩
    · have hj_eq : j = m - 1 := Nat.min_eq_right (by omega)
      have hm_le_floor : m ≤ Nat.floor t := by omega
      have hm_le_t : (m : ℝ) ≤ t :=
        (by exact_mod_cast hm_le_floor : (m : ℝ) ≤ (Nat.floor t : ℝ)).trans (Nat.floor_le ht_nn)
      have hj_cast : ((j : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [hj_eq, Nat.cast_sub hm, Nat.cast_one]
      rw [hj_cast]; constructor <;> linarith
  have hdiff_eq :
      (v - quantPoint m (quantIndex m hm v)) * (m : ℝ) = 2 * t - (2 * (j : ℝ) + 1) := by
    unfold quantPoint quantIndex
    change (v - (-1 + (2 * (j : ℝ) + 1) / (m : ℝ))) * (m : ℝ) =
      2 * ((v + 1) * (m : ℝ) / 2) - (2 * (j : ℝ) + 1)
    field_simp [hm_pos.ne']; ring
  have habs_mul : |(v - quantPoint m (quantIndex m hm v)) * (m : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hj_bounds.1, hj_bounds.2, hdiff_eq]
  rw [abs_mul, abs_of_pos hm_pos] at habs_mul
  exact (le_div_iff₀ hm_pos).mpr habs_mul

/-- Finite type of $k$-element coordinate subsets of $\mathrm{Fin}\, n$. -/
abbrev SupportSet (n k : ℕ) : Type :=
  ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n)))

/-- Codeword index type for the explicit $k$-sparse lossy compression code: a pair consisting of a
$k$-element support $S \subseteq \mathrm{Fin}\, n$ together with a scalar quantization index in
$\mathrm{Fin}\lceil\sqrt{k}\rceil$ for each coordinate in $S$. -/
abbrev KSparseCodeIndex (n k : ℕ) : Type :=
  Σ S : SupportSet n k, (S.1 → Fin (Nat.ceil (Real.sqrt (k : ℝ))))

private lemma card_kSparseCodeIndex (n k : ℕ) :
    Fintype.card (KSparseCodeIndex n k) =
      Nat.choose n k * (Nat.ceil (Real.sqrt (k : ℝ))) ^ k := by
  classical
  rw [Fintype.card_sigma]
  have hfiber : ∀ S : SupportSet n k,
      Fintype.card (S.1 → Fin (Nat.ceil (Real.sqrt (k : ℝ)))) =
        (Nat.ceil (Real.sqrt (k : ℝ))) ^ k := fun S ↦ by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      (Finset.mem_powersetCard.mp S.2).2]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard]
  simp [Fintype.card_fin]

/-- Nonemptiness of `KSparseCodeIndex n k` for $1 \le k \le n$. -/
lemma nonempty_kSparseCodeIndex {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nonempty (KSparseCodeIndex n k) := by
  have hm : 0 < Nat.ceil (Real.sqrt (k : ℝ)) :=
    Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)))
  have hcard_pos : 0 < (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_pos hkn
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨⟨⟨S, hS⟩, fun _ ↦ ⟨0, hm⟩⟩⟩

/-- Chooses a $k$-element coordinate subset of $\mathrm{Fin}\, n$ containing the support of $x$
whenever $\|x\|_0 \le k$. -/
def chooseSupport {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : SupportSet n k := by
  classical
  by_cases hx : (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card ≤ k
  · have hex : ∃ S : Finset (Fin n),
        Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) ⊆ S ∧ S.card = k :=
      Finset.exists_superset_card_eq hx (by simpa [Fintype.card_fin] using hkn)
    exact ⟨Classical.choose hex,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Classical.choose_spec hex).2⟩⟩
  · exact (nonempty_kSparseCodeIndex hk hkn).some.1

private lemma filter_subset_chooseSupport {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card ≤ k) :
    Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) ⊆ (chooseSupport hk hkn x).1 := by
  classical
  unfold chooseSupport; split_ifs
  have hex : ∃ S : Finset (Fin n),
      Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) ⊆ S ∧ S.card = k :=
    Finset.exists_superset_card_eq hx (by simpa [Fintype.card_fin] using hkn)
  exact (Classical.choose_spec hex).1

/-- Encoder for `kSparseCompressionCode`: selects a size-$k$ support $S$ containing the support of
$x$ and quantizes each coordinate $x_i$ ($i \in S$) into $\mathrm{Fin}\lceil\sqrt{k}\rceil$. -/
def kSparseEncode {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : KSparseCodeIndex n k :=
  let hm : 0 < Nat.ceil (Real.sqrt (k : ℝ)) :=
    Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)))
  ⟨chooseSupport hk hkn x, fun i ↦ quantIndex (Nat.ceil (Real.sqrt (k : ℝ))) hm (x i.1)⟩

/-- Decoder for `kSparseCompressionCode`: reconstructs the quantized coordinate values on the
encoded support $S$ and sets all off-support coordinates to $0$. -/
def kSparseDecode (n k : ℕ) (idx : KSparseCodeIndex n k) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if h : i ∈ idx.1.1 then
      quantPoint (Nat.ceil (Real.sqrt (k : ℝ))) (idx.2 ⟨i, h⟩)
    else
      0

/-- Worst-case squared Euclidean distortion bound for `kSparseEncode` and `kSparseDecode` over
`kSparseUnitBox n k`. -/
lemma norm_sub_kSparseDecode_kSparseEncode_sq_le
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ kSparseUnitBox n k) :
    ‖x - kSparseDecode n k (kSparseEncode hk hkn x)‖ ^ 2 ≤ (n : ℝ) * (1 / (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  let m : ℕ := Nat.ceil (Real.sqrt (k : ℝ))
  have hm : 0 < m := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hk_pos)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_le_msq : (k : ℝ) ≤ (m : ℝ) ^ 2 := by
    calc
      (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 := (Real.sq_sqrt hk_pos.le).symm
      _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2
  have hinv_msq : (1 / (m : ℝ)) ^ 2 ≤ 1 / (k : ℝ) := by
    rw [one_div_pow, one_div_le_one_div (pow_pos hm_pos 2) hk_pos]; exact hk_le_msq
  let S : SupportSet n k := chooseSupport hk hkn x
  have hsupp : Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) ⊆ S.1 :=
    filter_subset_chooseSupport hk hkn hx.1
  have hterm_zero : ∀ i : Fin n, i ∉ S.1 →
      (x i - kSparseDecode n k (kSparseEncode hk hkn x) i) ^ 2 = 0 := by
    intro i hi
    have hxi : x i = 0 := by
      by_contra hne; exact hi (hsupp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    have hdec : kSparseDecode n k (kSparseEncode hk hkn x) i = 0 := by
      simp [kSparseDecode, kSparseEncode, S, hi]
    simp [hxi, hdec]
  have hterm_le : ∀ i ∈ S.1,
      (x i - kSparseDecode n k (kSparseEncode hk hkn x) i) ^ 2 ≤ 1 / (k : ℝ) := by
    intro i hi
    have hdec : kSparseDecode n k (kSparseEncode hk hkn x) i =
        quantPoint m (quantIndex m hm (x i)) := by simp [kSparseDecode, kSparseEncode, S, m, hi]
    rw [hdec, ← sq_abs]
    have habs := abs_sub_quantPoint_quantIndex_le hm (hx.2 i)
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hinv_msq
  rw [norm_sub_sq_eq_sum]
  calc
    ∑ i : Fin n, (x i - kSparseDecode n k (kSparseEncode hk hkn x) i) ^ 2
      = ∑ i ∈ S.1, (x i - kSparseDecode n k (kSparseEncode hk hkn x) i) ^ 2 :=
        (Finset.sum_subset (Finset.subset_univ S.1) fun i _ hi ↦ hterm_zero i hi).symm
    _ ≤ ∑ _i ∈ S.1, (1 / (k : ℝ)) := Finset.sum_le_sum hterm_le
    _ = (S.1.card : ℝ) * (1 / (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n : ℝ) * (1 / (n : ℝ)) := by
        rw [(Finset.mem_powersetCard.mp S.2).2, mul_one_div_cancel hk_pos.ne',
          mul_one_div_cancel hn_pos.ne']

/-- Twice the cardinality of `KSparseCodeIndex n k` is bounded by
$2^{\mathrm{sparseAWGNRate}\, n\, k}$. -/
lemma two_mul_card_kSparseCodeIndex_le_two_rpow_rate
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 * (Fintype.card (KSparseCodeIndex n k) : ℝ) ≤ (2 : ℝ) ^ (sparseAWGNRate n k) := by
  rw [card_kSparseCodeIndex, two_rpow_sparseAWGNRate hk hkn]
  push_cast
  calc
    2 * ((Nat.choose n k : ℝ) * ((Nat.ceil (Real.sqrt (k : ℝ)) : ℕ) : ℝ) ^ k)
      = (Nat.choose n k : ℝ) *
          (2 * ((Nat.ceil (Real.sqrt (k : ℝ)) : ℕ) : ℝ) ^ k) := by ring
    _ ≤ (((n : ℝ) / (k : ℝ)) * Real.exp 1) ^ k *
          ((k : ℝ) * (2 * Real.sqrt (k : ℝ)) ^ k) :=
        mul_le_mul (choose_le_div_mul_exp_pow hk) (two_mul_ceil_sqrt_pow_le hk)
          (by positivity) (by positivity)
    _ = (k : ℝ) * (((n : ℝ) / (k : ℝ)) * Real.exp 1) ^ k * (2 * Real.sqrt (k : ℝ)) ^ k := by ring

/-- Explicit lossy compression code for `kSparseUnitBox n k` ($1 \le k \le n$) operating at
per-symbol distortion $\delta = 1/n$ and rate `sparseAWGNRate n k`. -/
def kSparseCompressionCode {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    LossyCompressionCode n (kSparseUnitBox n k) where
  Index := KSparseCodeIndex n k
  fintypeIndex := inferInstance
  nonemptyIndex := nonempty_kSparseCodeIndex hk hkn
  encode := kSparseEncode hk hkn
  decode := kSparseDecode n k
  rate := sparseAWGNRate n k
  distortion := 1 / (n : ℝ)
  rate_nonneg := (sparseAWGNRate_pos hk hkn).le
  distortion_nonneg := by positivity
  card_le := by
    have hcard_pos : (0 : ℝ) ≤ (Fintype.card (KSparseCodeIndex n k) : ℝ) := Nat.cast_nonneg _
    linarith [two_mul_card_kSparseCodeIndex_le_two_rpow_rate hk hkn]
  mse_bound := fun _ hx ↦ norm_sub_kSparseDecode_kSparseEncode_sq_le hk hkn hx

@[simp]
theorem kSparseCompressionCode_rate {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (kSparseCompressionCode hk hkn).rate = sparseAWGNRate n k := rfl

@[simp]
theorem kSparseCompressionCode_distortion {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (kSparseCompressionCode hk hkn).distortion = 1 / (n : ℝ) := rfl

/-! ### 3. High-probability AWGN denoising bounds for $k$-sparse signals -/

private lemma awgnErrorBound_kSparseCompressionCode
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (σ_z η : ℝ) :
    awgnErrorBound n (kSparseCompressionCode hk hkn).distortion σ_z
        (kSparseCompressionCode hk hkn).rate η =
      σ_z * sparseAWGNConst η *
        Real.sqrt (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          sparseAWGNResidual n k) +
      1 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn))
  have hrate_div :
      (2 * Real.log 2) * sparseAWGNRate n k / (n : ℝ) =
        (2 * Real.log 2) *
          (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
            sparseAWGNResidual n k) := by
    unfold sparseAWGNRate; field_simp [hn_pos.ne']
  rw [awgnErrorBound_def, kSparseCompressionCode_distortion, kSparseCompressionCode_rate,
    Real.sqrt_div zero_le_one, Real.sqrt_one, hrate_div, Real.sqrt_mul (by positivity)]
  unfold sparseAWGNConst
  ring

/-- Non-asymptotic high-probability error bound for AWGN compression-based denoising of $k$-sparse
signals: for $1 \le k \le n$, $\eta \in (0, 1)$, and $\sigma_z \ge 0$, the lossy compression code
`kSparseCompressionCode hk hkn` ensures that for every $x \in \mathrm{kSparseUnitBox}\, n\, k$ and
independent coordinates $z_j \sim \mathcal{N}(0, \sigma_z^2)$, any compression-based AWGN denoiser
output $\hat{x}$ satisfies
\[
  \frac{1}{\sqrt{n}} \|x - \hat{x}(\omega)\|_2 \le
    \sigma_z C(\eta) \sqrt{\frac{k}{n} \log_2\left(\frac{n}{k}\right) + \gamma_n} +
      \frac{1}{\sqrt{n}}
\]
with probability strictly larger than $1 - \exp(-\eta k \log(n / k))$. -/
theorem sparse_awgn_error_bound
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ kSparseUnitBox n k)
    {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    {z : Fin n → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P)
    {xhat : Ω → EuclideanSpace ℝ (Fin n)}
    (hxhat : ∀ ω, IsAWGNDenoiser (kSparseCompressionCode hk hkn) (awgnObs x z ω) (xhat ω)) :
    1 - Real.exp (-η * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) <
      P.real {ω |
        (1 / Real.sqrt (n : ℝ)) * ‖x - xhat ω‖ ≤
          σ_z * sparseAWGNConst η *
            Real.sqrt (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
              sparseAWGNResidual n k) +
          1 / Real.sqrt (n : ℝ)} := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn)
  let C := kSparseCompressionCode hk hkn
  have hmaster :=
    measureReal_awgnErrorBound_ge_one_sub_card_mul hn hx C η hσ hindep hz hxhat
  rw [awgnErrorBound_kSparseCompressionCode hk hkn σ_z η] at hmaster
  have hη_pos : 0 < η := hη.1
  have hsqrt_η_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  have hrate_pos : 0 < C.rate := sparseAWGNRate_pos hk hkn
  have hexp_lt : -C.rate * (1 + 2 * Real.sqrt η) ^ 2 < -C.rate + -η * C.rate := by
    have hsq_eta : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη_pos.le
    have h1 : 1 + η < (1 + 2 * Real.sqrt η) ^ 2 := by nlinarith
    nlinarith
  have hrpow_lt :
      (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2) <
        (2 : ℝ) ^ (-C.rate) * (2 : ℝ) ^ (-η * C.rate) := by
    rw [← Real.rpow_add zero_lt_two]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
  have hcard_pos : (0 : ℝ) < 2 * (Fintype.card C.Index : ℝ) := by
    have : 0 < Fintype.card C.Index := Fintype.card_pos; positivity
  have hcard_mul_le :
      2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate) ≤ 1 := by
    calc
      2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate)
        ≤ (2 : ℝ) ^ C.rate * (2 : ℝ) ^ (-C.rate) :=
          mul_le_mul_of_nonneg_right
            (two_mul_card_kSparseCodeIndex_le_two_rpow_rate hk hkn) (by positivity)
      _ = 1 := by rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  have hfail_lt :
      2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2) <
        (2 : ℝ) ^ (-η * C.rate) := by
    calc
      2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2)
        < 2 * (Fintype.card C.Index : ℝ) * ((2 : ℝ) ^ (-C.rate) * (2 : ℝ) ^ (-η * C.rate)) :=
          mul_lt_mul_of_pos_left hrpow_lt hcard_pos
      _ = (2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate)) *
            (2 : ℝ) ^ (-η * C.rate) := by ring
      _ ≤ 1 * (2 : ℝ) ^ (-η * C.rate) :=
          mul_le_mul_of_nonneg_right hcard_mul_le (by positivity)
      _ = (2 : ℝ) ^ (-η * C.rate) := one_mul _
  have hrpow_le_exp :
      (2 : ℝ) ^ (-η * C.rate) ≤ Real.exp (-η * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
    have hrate_ge := mul_logb_le_sparseAWGNRate hk hkn
    have hexp_le : -η * C.rate ≤ -η * ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))) := by
      change -η * sparseAWGNRate n k ≤ _; nlinarith
    calc
      (2 : ℝ) ^ (-η * C.rate)
        ≤ (2 : ℝ) ^ (-η * ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = Real.exp (-η * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
          rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; unfold Real.logb
          have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
          field_simp [hlog2_ne]
  linarith

/-- Specialization of `sparse_awgn_error_bound` to the concrete nearest-codeword AWGN denoiser
`(kSparseCompressionCode hk hkn).awgnDenoiser`. -/
theorem sparse_awgnDenoiser_error_bound
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ kSparseUnitBox n k)
    {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    {z : Fin n → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P) :
    1 - Real.exp (-η * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) <
      P.real {ω |
        (1 / Real.sqrt (n : ℝ)) *
            ‖x - (kSparseCompressionCode hk hkn).awgnDenoiser (awgnObs x z ω)‖ ≤
          σ_z * sparseAWGNConst η *
            Real.sqrt (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
              sparseAWGNResidual n k) +
          1 / Real.sqrt (n : ℝ)} :=
  sparse_awgn_error_bound hk hkn hx hσ hη hindep hz fun ω ↦
    (kSparseCompressionCode hk hkn).isAWGNDenoiser_awgnDenoiser (awgnObs x z ω)

/-- Existential form of the $k$-sparse AWGN compression-based denoising bound: for $1 \le k \le n$,
$\sigma_z \ge 0$, and $\eta \in (0, 1)$, there exists a lossy compression code $C$ for
`kSparseUnitBox n k` whose AWGN compression-based ML denoiser achieves the high-probability
reconstruction bound uniformly over `kSparseUnitBox n k`. -/
theorem exists_kSparse_awgnDenoiser_error_bound
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : LossyCompressionCode n (kSparseUnitBox n k),
      ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ kSparseUnitBox n k →
        ∀ {z : Fin n → Ω → ℝ}, iIndepFun z P →
          (∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P) →
            1 - Real.exp (-η * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) <
              P.real {ω |
                (1 / Real.sqrt (n : ℝ)) * ‖x - C.awgnDenoiser (awgnObs x z ω)‖ ≤
                  σ_z * sparseAWGNConst η *
                    Real.sqrt (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
                      sparseAWGNResidual n k) +
                  1 / Real.sqrt (n : ℝ)} :=
  ⟨kSparseCompressionCode hk hkn, fun hx _ hindep hz ↦
    sparse_awgnDenoiser_error_bound hk hkn hx hσ hη hindep hz⟩

/-- Squared per-symbol MSE bound for AWGN compression-based denoising of $k$-sparse signals:
with probability strictly larger than $1 - \exp(-\eta k \log(n / k))$, the per-symbol mean squared
error satisfies
\[
  \frac{1}{n} \|x - \hat{x}(\omega)\|_2^2 \le
    2 \sigma_z^2 C(\eta)^2 \left(\frac{k}{n} \log_2\left(\frac{n}{k}\right) + \gamma_n\right) +
      \frac{2}{n}.
\] -/
theorem sparse_awgn_perSymbolMSE_bound
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ kSparseUnitBox n k)
    {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    {z : Fin n → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P)
    {xhat : Ω → EuclideanSpace ℝ (Fin n)}
    (hxhat : ∀ ω, IsAWGNDenoiser (kSparseCompressionCode hk hkn) (awgnObs x z ω) (xhat ω)) :
    1 - Real.exp (-η * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) <
      P.real {ω |
        perSymbolMSE n x (xhat ω) ≤
          2 * σ_z ^ 2 * (sparseAWGNConst η) ^ 2 *
            (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
              sparseAWGNResidual n k) +
          2 / (n : ℝ)} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrad_nn :
      0 ≤ ((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + sparseAWGNResidual n k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hkn_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hdiv_ge_one : 1 ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr hkn_real
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) :=
      Real.logb_nonneg one_lt_two hdiv_ge_one
    have hres_pos : 0 < sparseAWGNResidual n k := sparseAWGNResidual_pos hk hkn
    positivity
  have hcor := sparse_awgn_error_bound hk hkn hx hσ hη hindep hz hxhat
  refine hcor.trans_le (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let a : ℝ :=
    σ_z * sparseAWGNConst η *
      Real.sqrt (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        sparseAWGNResidual n k)
  let b : ℝ := 1 / Real.sqrt (n : ℝ)
  have h_lhs_nn : 0 ≤ (1 / Real.sqrt (n : ℝ)) * ‖x - xhat ω‖ := by positivity
  have h_sq_le : ((1 / Real.sqrt (n : ℝ)) * ‖x - xhat ω‖) ^ 2 ≤ (a + b) ^ 2 :=
    pow_le_pow_left₀ h_lhs_nn hω 2
  have h_two_sq : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h_lhs_eq : ((1 / Real.sqrt (n : ℝ)) * ‖x - xhat ω‖) ^ 2 = perSymbolMSE n x (xhat ω) := by
    rw [perSymbolMSE_def, mul_pow, one_div_pow, Real.sq_sqrt hn_pos.le]
  have h_rhs_eq :
      2 * a ^ 2 + 2 * b ^ 2 =
        2 * σ_z ^ 2 * (sparseAWGNConst η) ^ 2 *
          (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
            sparseAWGNResidual n k) +
        2 / (n : ℝ) := by
    dsimp [a, b]
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn, one_div_pow, Real.sq_sqrt hn_pos.le]
    ring
  linarith

/-- Specialization of `sparse_awgn_perSymbolMSE_bound` to the concrete nearest-codeword AWGN
denoiser `(kSparseCompressionCode hk hkn).awgnDenoiser`. -/
theorem sparse_awgnDenoiser_perSymbolMSE_bound
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ kSparseUnitBox n k)
    {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    {z : Fin n → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P) :
    1 - Real.exp (-η * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) <
      P.real {ω |
        perSymbolMSE n x ((kSparseCompressionCode hk hkn).awgnDenoiser (awgnObs x z ω)) ≤
          2 * σ_z ^ 2 * (sparseAWGNConst η) ^ 2 *
            (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
              sparseAWGNResidual n k) +
          2 / (n : ℝ)} :=
  sparse_awgn_perSymbolMSE_bound hk hkn hx hσ hη hindep hz fun ω ↦
    (kSparseCompressionCode hk hkn).isAWGNDenoiser_awgnDenoiser (awgnObs x z ω)

/-- Unconditional product-space instantiation of `sparse_awgnDenoiser_error_bound` on
$(\mathrm{Fin}\, n \to \mathbb{R}, \mathrm{awgnProductMeasure}\, n\, \sigma_z)$ with the explicit
$k$-sparse compression code `kSparseCompressionCode hk hkn`. -/
theorem sparse_awgnDenoiser_error_bound_productMeasure
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ kSparseUnitBox n k)
    {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - Real.exp (-η * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) <
      (awgnProductMeasure n σ_z).real {ω |
        (1 / Real.sqrt (n : ℝ)) *
          ‖x - (kSparseCompressionCode hk hkn).awgnDenoiser
            (awgnObs x (fun j ω ↦ ω j) ω)‖ ≤
          σ_z * sparseAWGNConst η *
            Real.sqrt (((k : ℝ) / (n : ℝ)) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
              sparseAWGNResidual n k) +
          1 / Real.sqrt (n : ℝ)} :=
  sparse_awgnDenoiser_error_bound hk hkn hx hσ hη
    (iIndepFun_eval_awgnProductMeasure n σ_z)
    (hasLaw_eval_awgnProductMeasure n σ_z)

end

end Papers.arxiv_2506_12693

end
