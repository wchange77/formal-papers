module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Guanghua Yang,
   Nikolaos I. Miridakis, Shaodan Ma, Theodoros A. Tsiftsis, "Outage Performance of Cross-Packet
   HARQ", arXiv:2209.12785 (v1), https://arxiv.org/abs/2209.12785. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recursive Asymptotic Outage Integral for Cross-Packet HARQ

This module formalizes the recursive high-SNR asymptotic integral and its closed-form
polynomial-logarithmic expansion for multi-round cross-packet hybrid automatic repeat request
(XP-HARQ) under standard Lean axioms.

## Main declarations

- `hbarAux`, `hbar`: the recursive auxiliary integral `ℏ_{K,k}(x)` over nested rate thresholds.
- `hbarCoeffAux`, `hbarCoeff`: the recursive polynomial-logarithmic coefficients `c_{k,i}`.
- `hbar_eq_poly_log`: closed-form representation of `hbar R k x` as `(-1)^(K - k + 1) * x` plus
  a polynomial in `Real.log x` of degree at most `K - k`.
- `continuousOn_hbar`: continuity of `hbar R k` on `(0, ∞)`.
- `hbar_pos`, `hbar_one_one_pos`: strict positivity of `hbar R k x` on `(0, 2 ^ R_k^Σ)` and at
  `(k, x) = (1, 1)` for positive incremental transmission rates.
- `hbar_two_one_one`: exact specialization of `hbar R 1 1` for `K = 2`.

## Source correspondence

Formalizes the recursive asymptotic outage integral, its closed-form polynomial-logarithmic
representation, and its inductive proof from Section III-B and Appendix B of `arXiv:2209.12785v1`
(`shi_WCL2022_0705.tex`), together with positivity and the `K = 2` specialization matching the
two-round high-SNR asymptotic outage expression.
-/

namespace Papers.arxiv_2209_12785

@[expose] public section

open MeasureTheory

/-- Prefix rate sum `∑ l < k, R l` over the first `k` HARQ rounds. -/
def prefixRate {K : ℕ} (R : Fin K → ℝ) (k : ℕ) : ℝ :=
  ∑ l : Fin K, if (l : ℕ) < k then R l else 0

/-- Unfolding lemma for `prefixRate`. -/
theorem prefixRate_def {K : ℕ} (R : Fin K → ℝ) (k : ℕ) :
    prefixRate R k = ∑ l : Fin K, if (l : ℕ) < k then R l else 0 := rfl

private theorem continuousOn_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem prefixRate_self {K : ℕ} (R : Fin K → ℝ) :
    prefixRate R K = ∑ l : Fin K, R l := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [l.isLt]

private theorem prefixRate_lt_succ {K : ℕ} {R : Fin K → ℝ} (hR : ∀ l, 0 < R l)
    {k : ℕ} (hk : k < K) : prefixRate R k < prefixRate R (k + 1) := by
  refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_succ_of_lt h1) h2
    · exact (hR l).le
    · exact le_rfl
  · simp [hR ⟨k, hk⟩]

private theorem prefixRate_pos {K : ℕ} {R : Fin K → ℝ} (hR : ∀ l, 0 < R l)
    {k : ℕ} (hk₀ : 0 < k) (hkK : k ≤ K) : 0 < prefixRate R k := by
  refine Finset.sum_pos' (fun l _ ↦ ?_) ⟨⟨0, hk₀.trans_le hkK⟩, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (hR l).le
    · exact le_rfl
  · simp [hk₀, hR ⟨0, hk₀.trans_le hkK⟩]

section RecursiveIntegral

/-- Auxiliary recursive integral indexed by remaining HARQ rounds `m = K - k`. -/
noncomputable def hbarAux {K : ℕ} (R : Fin K → ℝ) : ℕ → ℝ → ℝ
  | 0, x => (2 : ℝ) ^ (∑ l : Fin K, R l) - x
  | m + 1, x =>
    ∫ y in x..((2 : ℝ) ^ prefixRate R (K - (m + 1))), y⁻¹ * hbarAux R m y

/-- Recursive high-SNR asymptotic integral `ℏ_{K,k}(x)` for `K`-round XP-HARQ. -/
noncomputable def hbar {K : ℕ} (R : Fin K → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  hbarAux R (K - k) x

/-- Unfolding lemma for `hbar`. -/
theorem hbar_def {K : ℕ} (R : Fin K → ℝ) (k : ℕ) (x : ℝ) :
    hbar R k x = hbarAux R (K - k) x := rfl

/-- Base case `k = K` for the recursive asymptotic integral: `ℏ_{K,K}(x) = 2 ^ R_K^Σ - x`. -/
@[simp]
theorem hbar_self {K : ℕ} (R : Fin K → ℝ) (x : ℝ) :
    hbar R K x = (2 : ℝ) ^ (∑ l : Fin K, R l) - x := by
  simp [hbar, hbarAux]

/-- Recursive integral step relating `hbar R k x` to `hbar R (k + 1)` when `k < K`. -/
theorem hbar_eq_integral {K : ℕ} (R : Fin K → ℝ) {k : ℕ} (hk : k < K) (x : ℝ) :
    hbar R k x =
      ∫ y in x..((2 : ℝ) ^ (∑ l : Fin K, if (l : ℕ) < k then R l else 0)),
        y⁻¹ * hbar R (k + 1) y := by
  obtain ⟨m, hm⟩ : ∃ m, K - k = m + 1 := ⟨K - (k + 1), by omega⟩
  have hm' : K - (k + 1) = m := by omega
  have hkm : K - (m + 1) = k := by omega
  rw [hbar_def, hm, hbarAux, hkm]
  simp only [hbar_def, hm', prefixRate]

end RecursiveIntegral

section RecursiveCoefficients

/-- Auxiliary recursive polynomial-logarithmic coefficients indexed by `m = K - k`. -/
noncomputable def hbarCoeffAux {K : ℕ} (R : Fin K → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => (2 : ℝ) ^ (∑ l : Fin K, R l)
  | m + 1, 0 =>
    (∑ i ∈ Finset.range (m + 1),
      hbarCoeffAux R m i *
        (Real.log ((2 : ℝ) ^ prefixRate R (K - (m + 1)))) ^ (i + 1) / (i + 1 : ℝ)) +
      (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ prefixRate R (K - (m + 1))
  | m + 1, i + 1 => -hbarCoeffAux R m i / (i + 1 : ℝ)

/-- Polynomial-logarithmic coefficients `c_{k,i}` in the closed-form expansion of `hbar R k`. -/
noncomputable def hbarCoeff {K : ℕ} (R : Fin K → ℝ) (k i : ℕ) : ℝ :=
  hbarCoeffAux R (K - k) i

/-- Unfolding lemma for `hbarCoeff`. -/
theorem hbarCoeff_def {K : ℕ} (R : Fin K → ℝ) (k i : ℕ) :
    hbarCoeff R k i = hbarCoeffAux R (K - k) i := rfl

/-- Base coefficient `c_{K,0} = 2 ^ R_K^Σ` at the final HARQ round `k = K`. -/
@[simp]
theorem hbarCoeff_self {K : ℕ} (R : Fin K → ℝ) :
    hbarCoeff R K 0 = (2 : ℝ) ^ (∑ l : Fin K, R l) := by
  simp [hbarCoeff, hbarCoeffAux]

/-- Recursive formula for the constant-in-`log` coefficient `c_{k,0}` when `k < K`. -/
theorem hbarCoeff_zero_eq {K : ℕ} (R : Fin K → ℝ) {k : ℕ} (hk : k < K) :
    hbarCoeff R k 0 =
      (∑ i ∈ Finset.range (K - k),
        hbarCoeff R (k + 1) i *
          (Real.log ((2 : ℝ) ^ (∑ l : Fin K, if (l : ℕ) < k then R l else 0))) ^ (i + 1) /
            (i + 1 : ℝ)) +
        (-1 : ℝ) ^ (K - k) * (2 : ℝ) ^ (∑ l : Fin K, if (l : ℕ) < k then R l else 0) := by
  obtain ⟨m, hm⟩ : ∃ m, K - k = m + 1 := ⟨K - (k + 1), by omega⟩
  have hm' : K - (k + 1) = m := by omega
  have hkm : K - (m + 1) = k := by omega
  rw [hbarCoeff_def, hm, hbarCoeffAux, hkm]
  simp only [hbarCoeff_def, hm']
  rfl

/-- Recursive formula for higher-order logarithmic coefficients `c_{k, i + 1}` when `k < K`. -/
theorem hbarCoeff_succ_eq {K : ℕ} (R : Fin K → ℝ) {k : ℕ} (hk : k < K) (i : ℕ) :
    hbarCoeff R k (i + 1) = -hbarCoeff R (k + 1) i / (i + 1 : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, K - k = m + 1 := ⟨K - (k + 1), by omega⟩
  have hm' : K - (k + 1) = m := by omega
  rw [hbarCoeff_def, hm, hbarCoeffAux, hbarCoeff_def, hm']

end RecursiveCoefficients

section ClosedFormExpansion

private theorem hbar_eq_poly_log_aux {K : ℕ} (R : Fin K → ℝ) :
    ∀ m : ℕ, ∀ {k : ℕ}, k ≤ K → K - k = m → ∀ {x : ℝ}, 0 < x →
      hbar R k x =
        (-1 : ℝ) ^ (m + 1) * x +
          ∑ i ∈ Finset.range (m + 1), hbarCoeff R k i * (Real.log x) ^ i
  | 0, k, hk, hm, x, hx => by
    have hkK : k = K := by omega
    subst hkK
    simp [hbar, hbarAux, hbarCoeff, hbarCoeffAux]
    ring
  | m + 1, k, hk, hm, x, hx => by
    have hklt : k < K := by omega
    have hk1 : k + 1 ≤ K := by omega
    have hm1 : K - (k + 1) = m := by omega
    rw [hbar_eq_integral R hklt x]
    let b : ℝ := (2 : ℝ) ^ (∑ l : Fin K, if (l : ℕ) < k then R l else 0)
    have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
    have huIcc : ∀ y ∈ Set.uIcc x b, 0 < y := by
      intro y hy
      rcases Set.mem_uIcc.mp hy with ⟨hxy, _⟩ | ⟨hby, _⟩
      · exact lt_of_lt_of_le hx hxy
      · exact lt_of_lt_of_le hb hby
    let F : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ (m + 1) * y +
      ∑ j ∈ Finset.range (m + 1), hbarCoeff R (k + 1) j * ((Real.log y) ^ (j + 1) / (j + 1 : ℝ))
    let g : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ (m + 1) +
      ∑ j ∈ Finset.range (m + 1), hbarCoeff R (k + 1) j * ((Real.log y) ^ j * y⁻¹)
    have hcongr : Set.EqOn (fun y ↦ y⁻¹ * hbar R (k + 1) y) g (Set.uIcc x b) := by
      intro y hy
      have hy0 : 0 < y := huIcc y hy
      dsimp only [g]
      rw [hbar_eq_poly_log_aux R m hk1 hm1 hy0, mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_left_comm, inv_mul_cancel₀ hy0.ne', mul_one]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    have hderiv : ∀ y ∈ Set.uIcc x b, HasDerivAt F (g y) y := by
      intro y hy
      have hy0 : 0 < y := huIcc y hy
      have h1 : HasDerivAt (fun z : ℝ ↦ (-1 : ℝ) ^ (m + 1) * z) ((-1 : ℝ) ^ (m + 1)) y := by
        simpa using (hasDerivAt_id y).const_mul ((-1 : ℝ) ^ (m + 1))
      have h2 : HasDerivAt
          (fun z : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
            hbarCoeff R (k + 1) j * ((Real.log z) ^ (j + 1) / (j + 1 : ℝ)))
          (∑ j ∈ Finset.range (m + 1), hbarCoeff R (k + 1) j * ((Real.log y) ^ j * y⁻¹)) y := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hj : (j + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero j
        have hpow : HasDerivAt (fun z : ℝ ↦ (Real.log z) ^ (j + 1))
            (((j + 1 : ℕ) : ℝ) * (Real.log y) ^ j * y⁻¹) y :=
          (Real.hasDerivAt_log hy0.ne').pow (j + 1)
        have hdiv : HasDerivAt (fun z : ℝ ↦ (Real.log z) ^ (j + 1) / (j + 1 : ℝ))
            ((Real.log y) ^ j * y⁻¹) y := by
          convert hpow.div_const (j + 1 : ℝ) using 1
          push_cast
          field_simp
        exact hdiv.const_mul (hbarCoeff R (k + 1) j)
      exact h1.add h2
    have hint : IntervalIntegrable g volume x b := by
      have hcont : ContinuousOn g (Set.uIcc x b) := by
        refine continuousOn_const.add (continuousOn_sum fun j _ ↦ ?_)
        refine continuousOn_const.mul ?_
        have hlog : ContinuousOn Real.log (Set.uIcc x b) :=
          Real.continuousOn_log.mono fun y hy ↦ (huIcc y hy).ne'
        have hinv : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Set.uIcc x b) :=
          continuousOn_id.inv₀ fun y hy ↦ (huIcc y hy).ne'
        exact (hlog.pow j).mul hinv
      exact hcont.intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [hbarCoeff_zero_eq R hklt, hbarCoeff_succ_eq R hklt, hm, pow_zero, mul_one, b]
    have hsum_neg :
        (∑ j ∈ Finset.range (m + 1),
          (-hbarCoeff R (k + 1) j / (j + 1 : ℝ)) * (Real.log x) ^ (j + 1)) =
        -(∑ j ∈ Finset.range (m + 1),
          hbarCoeff R (k + 1) j * ((Real.log x) ^ (j + 1) / (j + 1 : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsum_b :
        (∑ j ∈ Finset.range (m + 1),
          hbarCoeff R (k + 1) j * ((Real.log b) ^ (j + 1) / (j + 1 : ℝ))) =
        ∑ i ∈ Finset.range (m + 1),
          hbarCoeff R (k + 1) i * (Real.log b) ^ (i + 1) / (i + 1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_neg, hsum_b]
    have hpow_neg : (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) := by
      rw [pow_succ]
      ring
    rw [hpow_neg]
    ring

/-- Closed-form polynomial-logarithmic expansion of the recursive asymptotic integral `hbar R k x`
for `k ≤ K` and `x > 0`. -/
theorem hbar_eq_poly_log {K : ℕ} (R : Fin K → ℝ) {k : ℕ} (hk : k ≤ K) {x : ℝ} (hx : 0 < x) :
    hbar R k x =
      (-1 : ℝ) ^ (K - k + 1) * x +
        ∑ i ∈ Finset.range (K - k + 1), hbarCoeff R k i * (Real.log x) ^ i :=
  hbar_eq_poly_log_aux R (K - k) hk rfl hx

end ClosedFormExpansion

section ContinuityAndPositivity

/-- The recursive asymptotic integral `hbar R k` is continuous on `(0, ∞)` for `k ≤ K`. -/
theorem continuousOn_hbar {K : ℕ} (R : Fin K → ℝ) {k : ℕ} (hk : k ≤ K) :
    ContinuousOn (hbar R k) (Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun x hx ↦ hbar_eq_poly_log R hk hx)
  refine (continuous_const.mul continuous_id).continuousOn.add ?_
  refine continuousOn_sum fun i _ ↦ continuousOn_const.mul ?_
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono fun x (hx : 0 < x) ↦ hx.ne'
  exact (hlog.pow i)

private theorem hbar_pos_aux {K : ℕ} {R : Fin K → ℝ} (hR : ∀ l, 0 < R l) :
    ∀ m : ℕ, ∀ {k : ℕ}, 0 < k → k ≤ K → K - k = m →
      ∀ {x : ℝ}, 0 < x → x < (2 : ℝ) ^ prefixRate R k → 0 < hbar R k x
  | 0, k, _, hkK, hm, x, hx₀, hxb => by
    have hk : k = K := by omega
    subst hk
    rw [hbar_self, prefixRate_self] at *
    exact sub_pos.mpr hxb
  | m + 1, k, hk₀, hkK, hm, x, hx₀, hxb => by
    have hk : k < K := by omega
    have hk1K : k + 1 ≤ K := by omega
    have hm1 : K - (k + 1) = m := by omega
    have hk1₀ : 0 < k + 1 := Nat.succ_pos k
    rw [hbar_eq_integral R hk x]
    let b : ℝ := (2 : ℝ) ^ prefixRate R k
    change 0 < ∫ y in x..b, y⁻¹ * hbar R (k + 1) y
    have hsub : ∀ y ∈ Set.Icc x b, 0 < y := fun y hy ↦ lt_of_lt_of_le hx₀ hy.1
    have hcont : ContinuousOn (fun y : ℝ ↦ y⁻¹ * hbar R (k + 1) y) (Set.Icc x b) := by
      have hinv : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Set.Icc x b) :=
        continuousOn_id.inv₀ fun y hy ↦ (hsub y hy).ne'
      exact hinv.mul ((continuousOn_hbar R hk1K).mono fun y hy ↦ hsub y hy)
    have hpos : ∀ y ∈ Set.Icc x b, 0 < y⁻¹ * hbar R (k + 1) y := by
      intro y hy
      have hy₀ : 0 < y := hsub y hy
      have hb_lt : b < (2 : ℝ) ^ prefixRate R (k + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (prefixRate_lt_succ hR hk)
      have hyb : y < (2 : ℝ) ^ prefixRate R (k + 1) := lt_of_le_of_lt hy.2 hb_lt
      exact mul_pos (inv_pos.mpr hy₀) (hbar_pos_aux hR m hk1₀ hk1K hm1 hy₀ hyb)
    exact intervalIntegral.integral_pos hxb hcont
      (fun y hy ↦ (hpos y (Set.Ioc_subset_Icc_self hy)).le)
      ⟨b, ⟨hxb.le, le_rfl⟩, hpos b ⟨hxb.le, le_rfl⟩⟩

/-- Strict positivity of the recursive asymptotic integral `hbar R k x` when all incremental rates
are positive, `0 < k ≤ K`, and `0 < x < 2 ^ R_k^Σ`. -/
theorem hbar_pos {K : ℕ} {R : Fin K → ℝ} (hR : ∀ l, 0 < R l) {k : ℕ} (hk₀ : 0 < k)
    (hkK : k ≤ K) {x : ℝ} (hx₀ : 0 < x)
    (hxb : x < (2 : ℝ) ^ (∑ l : Fin K, if (l : ℕ) < k then R l else 0)) :
    0 < hbar R k x :=
  hbar_pos_aux hR (K - k) hk₀ hkK rfl hx₀ hxb

/-- Strict positivity of `hbar R 1 1` for `K > 0` and positive incremental transmission rates. -/
theorem hbar_one_one_pos {K : ℕ} (hK : 0 < K) {R : Fin K → ℝ} (hR : ∀ l, 0 < R l) :
    0 < hbar R 1 1 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (∑ l : Fin K, if (l : ℕ) < 1 then R l else 0) := by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (prefixRate_pos hR Nat.one_pos hK)
  exact hbar_pos hR Nat.one_pos hK zero_lt_one h1

/-- Exact closed-form evaluation of `hbar R 1 1` for two-round XP-HARQ (`K = 2`). -/
theorem hbar_two_one_one (R : Fin 2 → ℝ) :
    hbar R 1 1 = (2 : ℝ) ^ (R 0 + R 1) * R 0 * Real.log 2 - ((2 : ℝ) ^ R 0 - 1) := by
  rw [hbar_eq_poly_log R (by omega) zero_lt_one]
  simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Real.log_one, pow_zero, pow_one, mul_one, mul_zero, add_zero]
  rw [hbarCoeff_zero_eq R (by omega)]
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_zero,
    pow_one]
  rw [hbarCoeff_self]
  have hsum : (∑ l : Fin 2, R l) = R 0 + R 1 := Fin.sum_univ_two R
  have hpre : (∑ l : Fin 2, if (l : ℕ) < 1 then R l else 0) = R 0 := by
    rw [Fin.sum_univ_two]
    simp
  rw [hsum, hpre, Real.log_rpow (by norm_num) (R 0)]
  ring

end ContinuityAndPositivity

end

end Papers.arxiv_2209_12785
