module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Martin Schirneck, "Efficient Fault-Tolerant Search by Fast Indexing of
   Subnetworks", arXiv:2412.17776, https://arxiv.org/abs/2412.17776. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17776.SamplingTree

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Split
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_17776.ReplacementPathCovering

/-!
# Binomial Left-Tail Lower Bound for Lemma 5 (`arXiv:2412.17776`, Section 4)

This module proves an unconditional finite-sample lower bound on the probability that a
binomial random variable `X ~ Bin(m, p)` does not exceed its expectation `m * p` for all
`m : ℕ` and `0 ≤ p ≤ 1 / 2`:

`P[Bin(m, p) ≤ m * p] ≥ 1 / 4`.

This rigorously establishes Clause `(ii)` of Lemma 5 (`lem:well-behaved`, `main.tex:828-829`,
`main.tex:846-853`) for all finite cardinalities `m = |E(P) ∩ A_x|` in the parameter regime
`p ≤ 1 / 2` (which holds whenever `f = o(log k)` and `k` is sufficiently large).

The proof is completely elementary and self-contained:
1. Antitonicity of the binomial CDF `p ↦ P[Bin(m, p) ≤ k]` reduces arbitrary `p ∈ [0, 1 / 2]`
   to either `p = 1 / 2` (handled by symmetry) or `q = j / m ≤ 1 / 2` with `k = j - 1`.
2. For `j = 1`, `P[Bin(m, 1 / m) ≤ 0] = (1 - 1 / m) ^ m ≥ 1 / 4`.
3. For `2 ≤ j ≤ m / 2`, exact telescoping sums give the left truncated moments
   `e₁ = V * p_j` and `e₂ = V * (S + q * p_j)` where `V = j * (1 - q)`, Cauchy–Schwarz yields
   `V * p_j ^ 2 ≤ S ^ 2 + q * p_j * S`, and Mathlib's `Stirling.stirlingSeq` bounds give
   `√(2 * V) * p_j ≥ 1 / 2`, which forces `S ≥ 1 / 4`.

## Main definitions

* `Papers.arxiv_2412_17776.binomPMF`, `binomCDF`: real-valued binomial point mass and CDF.

## Main results

* `Papers.arxiv_2412_17776.binomial_le_mean_ge_quarter`: `P[Bin(m, p) ≤ m * p] ≥ 1 / 4`
  for all `m : ℕ` and `0 ≤ p ≤ 1 / 2`.
* `Papers.arxiv_2412_17776.subsample_card_inter_le_ge_quarter`: application to
  `subsample p A` for Lemma 5 `(ii)`.
-/

public section

namespace Papers.arxiv_2412_17776

open scoped ENNReal unitInterval
open Cslib.Probability.PMF

/-- Binomial point mass `C(m, i) * p ^ i * (1 - p) ^ (m - i)`. -/
@[expose] def binomPMF (m : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)

/-- Binomial cumulative distribution function `∑_{i=0}^k binomPMF m p i`. -/
@[expose] def binomCDF (m k : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), binomPMF m p i

theorem binomPMF_nonneg (m i : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomPMF m p i := by
  unfold binomPMF
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private theorem mul_choose_eq_of_lt {m i : ℕ} (hi : i < m) :
    (m - i) * m.choose i = m * (m - 1).choose i := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hi)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ m - 1 by omega)
  have hfac_m : m * (m - 1).factorial = m.factorial := by
    cases m with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hfac_mi : (m - i) * (m - 1 - i).factorial = (m - i).factorial := by
    have hsub : m - i = (m - 1 - i) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
  have hpos : 0 < i.factorial * (m - 1 - i).factorial :=
    Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos _)
  have hmul : ((m - i) * m.choose i) * (i.factorial * (m - 1 - i).factorial) =
      (m * (m - 1).choose i) * (i.factorial * (m - 1 - i).factorial) := by
    calc ((m - i) * m.choose i) * (i.factorial * (m - 1 - i).factorial)
        = m.choose i * i.factorial * ((m - i) * (m - 1 - i).factorial) := by ring
      _ = m.choose i * i.factorial * (m - i).factorial := by rw [hfac_mi]
      _ = m.factorial := h1
      _ = m * (m - 1).factorial := hfac_m.symm
      _ = m * ((m - 1).choose i * i.factorial * (m - 1 - i).factorial) := by rw [h2]
      _ = (m * (m - 1).choose i) * (i.factorial * (m - 1 - i).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem succ_mul_choose_eq' {m i : ℕ} (hm : 1 ≤ m) :
    (i + 1) * m.choose (i + 1) = m * (m - 1).choose i := by
  by_cases hle : i + 1 ≤ m
  · have h1 := Nat.choose_mul_factorial_mul_factorial hle
    have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ m - 1 by omega)
    have hfac_m : m * (m - 1).factorial = m.factorial := by
      cases m with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hsub : m - (i + 1) = m - 1 - i := by omega
    have hpos : 0 < i.factorial * (m - 1 - i).factorial :=
      Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos _)
    have hmul : ((i + 1) * m.choose (i + 1)) * (i.factorial * (m - 1 - i).factorial) =
        (m * (m - 1).choose i) * (i.factorial * (m - 1 - i).factorial) := by
      calc ((i + 1) * m.choose (i + 1)) * (i.factorial * (m - 1 - i).factorial)
          = m.choose (i + 1) * ((i + 1) * i.factorial) * (m - (i + 1)).factorial := by
            rw [hsub]; ring
        _ = m.choose (i + 1) * (i + 1).factorial * (m - (i + 1)).factorial := by
            rw [Nat.factorial_succ]
        _ = m.factorial := h1
        _ = m * (m - 1).factorial := hfac_m.symm
        _ = m * ((m - 1).choose i * i.factorial * (m - 1 - i).factorial) := by rw [h2]
        _ = (m * (m - 1).choose i) * (i.factorial * (m - 1 - i).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      mul_zero, mul_zero]

/-- Exact derivative of the binomial CDF for `k < m`:
`d/dp P[Bin(m, p) ≤ k] = -m * C(m - 1, k) * p ^ k * (1 - p) ^ (m - 1 - k)`. -/
private theorem hasDerivAt_binomCDF {m k : ℕ} (hk : k < m) (p : ℝ) :
    HasDerivAt (binomCDF m k)
      (-(m : ℝ) * ((m - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (m - 1 - k)) p := by
  induction k with
  | zero =>
    have hfn : binomCDF m 0 = fun x : ℝ ↦ (1 - x) ^ m := by
      funext x
      simp [binomCDF, binomPMF]
    rw [hfn]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
      (hasDerivAt_id p).const_sub (1 : ℝ)
    have hpow := hsub.pow m
    convert hpow using 1
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, mul_one]
    ring
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hsplit : binomCDF m (k + 1) = fun x ↦ binomCDF m k x + binomPMF m x (k + 1) := by
      funext x
      simp [binomCDF, Finset.sum_range_succ]
    rw [hsplit]
    have hterm : HasDerivAt (fun x ↦ binomPMF m x (k + 1))
        ((m : ℝ) * ((m - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (m - 1 - k) -
          (m : ℝ) * ((m - 1).choose (k + 1) : ℝ) * p ^ (k + 1) *
            (1 - p) ^ (m - 1 - (k + 1))) p := by
      unfold binomPMF
      have hp1 : HasDerivAt (fun x : ℝ ↦ (m.choose (k + 1) : ℝ) * x ^ (k + 1))
          ((m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * p ^ k)) p := by
        simpa using (hasDerivAt_pow (k + 1) p).const_mul (m.choose (k + 1) : ℝ)
      have hp2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m - (k + 1)))
          (((m - (k + 1) : ℕ) : ℝ) * (1 - p) ^ (m - (k + 1) - 1) * (-1)) p := by
        have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
          (hasDerivAt_id p).const_sub (1 : ℝ)
        exact hsub.pow (m - (k + 1))
      have hmul := hp1.mul hp2
      convert hmul using 1
      have h1 : ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
          (m : ℝ) * ((m - 1).choose k : ℝ) := by
        exact_mod_cast succ_mul_choose_eq' (m := m) (i := k) (by omega)
      have h2 : ((m - (k + 1) : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
          (m : ℝ) * ((m - 1).choose (k + 1) : ℝ) := by
        exact_mod_cast mul_choose_eq_of_lt hk
      have hexp1 : m - (k + 1) = m - 1 - k := by omega
      have hexp2 : m - (k + 1) - 1 = m - 1 - (k + 1) := by omega
      rw [hexp2, hexp1]
      calc (m : ℝ) * ((m - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (m - 1 - k) -
              (m : ℝ) * ((m - 1).choose (k + 1) : ℝ) * p ^ (k + 1) *
                (1 - p) ^ (m - 1 - (k + 1))
          = (((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ)) * p ^ k * (1 - p) ^ (m - 1 - k) -
              (((m - (k + 1) : ℕ) : ℝ) * (m.choose (k + 1) : ℝ)) * p ^ (k + 1) *
                (1 - p) ^ (m - 1 - (k + 1)) := by rw [h1, h2]
        _ = (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * p ^ k) * (1 - p) ^ (m - 1 - k) +
              (m.choose (k + 1) : ℝ) * p ^ (k + 1) *
                (((m - 1 - k : ℕ) : ℝ) * (1 - p) ^ (m - 1 - (k + 1)) * (-1)) := by
              rw [← hexp1]; ring
    have hsum := (ih hk').add hterm
    convert hsum using 1
    ring

/-- The binomial CDF `p ↦ P[Bin(m, p) ≤ k]` is antitone on `[0, 1]` for `k < m`. -/
theorem binomCDF_antitoneOn {m k : ℕ} (hk : k < m) :
    AntitoneOn (binomCDF m k) (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
  · exact (fun x _ ↦ (hasDerivAt_binomCDF hk x).continuousAt.continuousWithinAt)
  · exact fun x _ ↦ (hasDerivAt_binomCDF hk x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hasDerivAt_binomCDF hk x).deriv]
    rw [interior_Icc] at hx
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have hpos : 0 ≤ (m : ℝ) * ((m - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (m - 1 - k) := by
      positivity
    linarith

/-- Symmetry at `p = 1 / 2`: whenever `m ≤ 2 * k + 1`, `P[Bin(m, 1 / 2) ≤ k] ≥ 1 / 2`. -/
theorem binomCDF_half_ge_half {m k : ℕ} (hkm : m ≤ 2 * k + 1) (hk : k ≤ m) :
    (1 / 2 : ℝ) ≤ binomCDF m k (1 / 2) := by
  have hsum_all : ∑ i ∈ Finset.range (m + 1), binomPMF m (1 / 2) i = 1 := by
    have hbin := add_pow (1 / 2 : ℝ) (1 - 1 / 2 : ℝ) m
    have h1 : (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) = 1 := by ring
    rw [h1, one_pow] at hbin
    calc ∑ i ∈ Finset.range (m + 1), binomPMF m (1 / 2) i
        = ∑ i ∈ Finset.range (m + 1),
            (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (m - i) * (m.choose i : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold binomPMF
          ring
      _ = 1 := hbin.symm
  have hsymm : ∀ i ∈ Finset.range (m + 1),
      binomPMF m (1 / 2) (m - i) = binomPMF m (1 / 2) i := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    unfold binomPMF
    rw [Nat.choose_symm him, Nat.sub_sub_self him]
    have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf, mul_assoc, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (m - i))]
  have hsplit : ∑ i ∈ Finset.range (m + 1), binomPMF m (1 / 2) i =
      binomCDF m k (1 / 2) +
        ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ k < i), binomPMF m (1 / 2) i := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun i ↦ i ≤ k)]
    congr 1
    · unfold binomCDF
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, not_le]
  have htail :
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ k < i), binomPMF m (1 / 2) i ≤
        binomCDF m k (1 / 2) := by
    have hsub :
        ((Finset.range (m + 1)).filter (fun i ↦ k < i)).image (fun i ↦ m - i) ⊆
          Finset.range (k + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    have hinj : Set.InjOn (fun i ↦ m - i)
        ↑((Finset.range (m + 1)).filter (fun i ↦ k < i)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    calc ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ k < i), binomPMF m (1 / 2) i
        = ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ k < i), binomPMF m (1 / 2) (m - i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (hsymm i (Finset.mem_filter.mp hi).1).symm
      _ = ∑ x ∈ ((Finset.range (m + 1)).filter (fun i ↦ k < i)).image (fun i ↦ m - i),
            binomPMF m (1 / 2) x := (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
      _ ≤ ∑ x ∈ Finset.range (k + 1), binomPMF m (1 / 2) x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i _ _ ↦ binomPMF_nonneg m i (by norm_num) (by norm_num))
  linarith

/-! ### Exact telescoping identities for the left truncated first and second moments -/

private theorem binom_telescope_step {m j : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i < m) :
    let q : ℝ := (j : ℝ) / (m : ℝ)
    let T : ℕ → ℝ := fun r ↦ (r : ℝ) * (1 - q) * binomPMF m q r
    T (i + 1) - T i = ((j : ℝ) - (i : ℝ)) * binomPMF m q i := by
  intro q T
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h1 : ((i + 1 : ℕ) : ℝ) * (m.choose (i + 1) : ℝ) =
      ((m - i : ℕ) : ℝ) * (m.choose i : ℝ) := by
    have ha := succ_mul_choose_eq' (m := m) (i := i) hm
    have hb := mul_choose_eq_of_lt hi
    exact_mod_cast ha.trans hb.symm
  have hT1 : T (i + 1) =
      ((m - i : ℕ) : ℝ) * (m.choose i : ℝ) * q ^ (i + 1) * (1 - q) ^ (m - i) := by
    dsimp only [T, binomPMF]
    have hexp : m - (i + 1) + 1 = m - i := by omega
    calc ((i + 1 : ℕ) : ℝ) * (1 - q) * ((m.choose (i + 1) : ℝ) * q ^ (i + 1) *
            (1 - q) ^ (m - (i + 1)))
        = (((i + 1 : ℕ) : ℝ) * (m.choose (i + 1) : ℝ)) * q ^ (i + 1) *
            ((1 - q) ^ (m - (i + 1)) * (1 - q)) := by ring
      _ = ((m - i : ℕ) : ℝ) * (m.choose i : ℝ) * q ^ (i + 1) * (1 - q) ^ (m - i) := by
          rw [h1, ← pow_succ, hexp]
  have hmi : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hi)
  have hmq : (m : ℝ) * q = (j : ℝ) := by
    dsimp only [q]
    field_simp
  rw [hT1, hmi]
  dsimp only [T, binomPMF]
  rw [pow_succ]
  calc ((m : ℝ) - (i : ℝ)) * (m.choose i : ℝ) * (q ^ i * q) * (1 - q) ^ (m - i) -
          (i : ℝ) * (1 - q) * ((m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i))
      = ((m : ℝ) * q - (i : ℝ)) * ((m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i)) := by ring
    _ = ((j : ℝ) - (i : ℝ)) * ((m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i)) := by rw [hmq]

/-- First left-truncated moment identity at `q = j / m`:
`∑_{i < j} (j - i) * p_i = j * (1 - q) * p_j`. -/
theorem binom_left_moment1 {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    let q : ℝ := (j : ℝ) / (m : ℝ)
    ∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) * binomPMF m q i =
      (j : ℝ) * (1 - q) * binomPMF m q j := by
  intro q
  let T : ℕ → ℝ := fun r ↦ (r : ℝ) * (1 - q) * binomPMF m q r
  have hsum :
      ∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) * binomPMF m q i =
        ∑ i ∈ Finset.range j, (T (i + 1) - T i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (binom_telescope_step (by omega) (lt_trans (Finset.mem_range.mp hi) hjm)).symm
  rw [hsum, Finset.sum_range_sub]
  simp [T]

/-- Second left-truncated moment identity at `q = j / m`:
`∑_{i < j} (j - i) ^ 2 * p_i = j * (1 - q) * (P[Bin(m, q) ≤ j - 1] + q * p_j)`. -/
theorem binom_left_moment2 {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    let q : ℝ := (j : ℝ) / (m : ℝ)
    ∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) ^ 2 * binomPMF m q i =
      (j : ℝ) * (1 - q) * (binomCDF m (j - 1) q + q * binomPMF m q j) := by
  intro q
  let T : ℕ → ℝ := fun r ↦ (r : ℝ) * (1 - q) * binomPMF m q r
  -- Abel summation: ∑_{i < j} (j - i) * (T (i + 1) - T i) = ∑_{i=1}^j T i
  have habel : ∀ N : ℕ, N ≤ j →
      ∑ i ∈ Finset.range N, ((j : ℝ) - (i : ℝ)) * (T (i + 1) - T i) =
        ((j : ℝ) - (N : ℝ)) * T N + ∑ i ∈ Finset.range N, T (i + 1) := by
    intro N hN
    induction N with
    | zero => simp [T]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
      push_cast
      ring
  have h1 :
      ∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) ^ 2 * binomPMF m q i =
        ∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) * (T (i + 1) - T i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hstep := binom_telescope_step (m := m) (j := j) (by omega)
      (lt_trans (Finset.mem_range.mp hi) hjm)
    calc ((j : ℝ) - (i : ℝ)) ^ 2 * binomPMF m q i
        = ((j : ℝ) - (i : ℝ)) * (((j : ℝ) - (i : ℝ)) * binomPMF m q i) := by ring
      _ = ((j : ℝ) - (i : ℝ)) * (T (i + 1) - T i) := by rw [← hstep]
  rw [h1, habel j le_rfl, sub_self, zero_mul, zero_add]
  have hshift :
      ∑ i ∈ Finset.range j, T (i + 1) = (∑ i ∈ Finset.range j, T i) + T j := by
    have hsub := Finset.sum_range_sub T j
    have hT0 : T 0 = 0 := by simp [T]
    rw [Finset.sum_sub_distrib, hT0, sub_zero] at hsub
    linarith
  rw [hshift]
  have hS : ∑ i ∈ Finset.range j, binomPMF m q i = binomCDF m (j - 1) q := by
    unfold binomCDF
    have : j - 1 + 1 = j := by omega
    rw [this]
  have he1 := binom_left_moment1 hj hjm
  have hsum_i :
      ∑ i ∈ Finset.range j, (i : ℝ) * binomPMF m q i =
        (j : ℝ) * binomCDF m (j - 1) q - (j : ℝ) * (1 - q) * binomPMF m q j := by
    have hsub :
        ∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) * binomPMF m q i =
          (j : ℝ) * (∑ i ∈ Finset.range j, binomPMF m q i) -
            ∑ i ∈ Finset.range j, (i : ℝ) * binomPMF m q i := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hS] at hsub
    linarith
  have hsum_T : ∑ i ∈ Finset.range j, T i =
      (1 - q) * ∑ i ∈ Finset.range j, (i : ℝ) * binomPMF m q i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [T]
    ring
  rw [hsum_T, hsum_i]
  dsimp only [T]
  ring

/-! ### Stirling lower bound on the central/modal binomial probability `p_j` -/

private theorem stirlingSeq_two : Stirling.stirlingSeq 2 = Real.exp 1 ^ 2 / 4 := by
  unfold Stirling.stirlingSeq
  have h2 : (2 : ℕ).factorial = 2 := by decide
  rw [h2]
  push_cast
  have hsqrt4 : Real.sqrt (2 * (2 : ℝ)) = 2 := by
    have : (2 * (2 : ℝ)) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4, div_pow]
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp
  ring

/-- For `2 ≤ j` and `2 * j ≤ m` with `q = j / m`, the modal binomial weight satisfies
`1 / 2 ≤ √(2 * j * (1 - q)) * binomPMF m q j`. -/
theorem binom_mode_stirling_lb {m j : ℕ} (hj : 2 ≤ j) (h2j : 2 * j ≤ m) :
    let q : ℝ := (j : ℝ) / (m : ℝ)
    (1 / 2 : ℝ) ≤ Real.sqrt (2 * ((j : ℝ) * (1 - q))) * binomPMF m q j := by
  intro q
  have hm : 4 ≤ m := by omega
  have hmj : 2 ≤ m - j := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - j)
  have hmj_cast : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
  have h1q : 1 - q = ((m - j : ℕ) : ℝ) / (m : ℝ) := by
    dsimp only [q]
    rw [hmj_cast]
    field_simp
  have hV_eq : 2 * ((j : ℝ) * (1 - q)) =
      2 * (j : ℝ) * ((m - j : ℕ) : ℝ) / (m : ℝ) := by
    rw [h1q]
    ring
  -- Express `n!` via `Stirling.stirlingSeq n`
  have hfac : ∀ n : ℕ, 1 ≤ n →
      (n.factorial : ℝ) = Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ n := by
    intro n hn
    unfold Stirling.stirlingSeq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 :=
      (pow_pos (div_pos hn_pos (Real.exp_pos 1)) n).ne'
    field_simp
  have hchoose : (m.choose j : ℝ) =
      (m.factorial : ℝ) / ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
    have hden : (j.factorial : ℝ) * ((m - j).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j)))
    rw [eq_div_iff hden]
    have hcast : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast hnat
    linarith [mul_assoc (m.choose j : ℝ) (j.factorial : ℝ) ((m - j).factorial : ℝ)]
  have hstirl_id :
      Real.sqrt (2 * ((j : ℝ) * (1 - q))) * binomPMF m q j =
        Stirling.stirlingSeq m /
          (Stirling.stirlingSeq j * Stirling.stirlingSeq (m - j)) := by
    unfold binomPMF
    rw [hchoose, h1q, hfac m (by omega), hfac j (by omega), hfac (m - j) (by omega)]
    have hq_def : q = (j : ℝ) / (m : ℝ) := rfl
    rw [hq_def]
    have hsqrt_rel :
        Real.sqrt (2 * ((j : ℝ) * (((m - j : ℕ) : ℝ) / (m : ℝ)))) *
            Real.sqrt (2 * (m : ℝ)) =
          Real.sqrt (2 * (j : ℝ)) * Real.sqrt (2 * ((m - j : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hpow_cancel :
        (((m : ℝ) / Real.exp 1) ^ m /
            (((j : ℝ) / Real.exp 1) ^ j * (((m - j : ℕ) : ℝ) / Real.exp 1) ^ (m - j))) *
          ((j : ℝ) / (m : ℝ)) ^ j * (((m - j : ℕ) : ℝ) / (m : ℝ)) ^ (m - j) = 1 := by
      simp only [div_pow]
      have hadd : j + (m - j) = m := by omega
      have hexp_mul : Real.exp 1 ^ j * Real.exp 1 ^ (m - j) = Real.exp 1 ^ m := by
        rw [← pow_add, hadd]
      have hm_mul : (m : ℝ) ^ j * (m : ℝ) ^ (m - j) = (m : ℝ) ^ m := by
        rw [← pow_add, hadd]
      have hj_ne : (j : ℝ) ^ j ≠ 0 := (pow_pos hj_pos j).ne'
      have hmj_ne : ((m - j : ℕ) : ℝ) ^ (m - j) ≠ 0 := (pow_pos hmj_pos (m - j)).ne'
      have hm_pow_ne : (m : ℝ) ^ m ≠ 0 := (pow_pos hm_pos m).ne'
      have he_pow_ne : Real.exp 1 ^ m ≠ 0 := (pow_pos (Real.exp_pos 1) m).ne'
      field_simp
      calc (m : ℝ) ^ m * Real.exp 1 ^ j * Real.exp 1 ^ (m - j)
          = (m : ℝ) ^ m * (Real.exp 1 ^ j * Real.exp 1 ^ (m - j)) := by ring
        _ = (m : ℝ) ^ m * Real.exp 1 ^ m := by rw [hexp_mul]
        _ = ((m : ℝ) ^ j * (m : ℝ) ^ (m - j)) * Real.exp 1 ^ m := by rw [hm_mul]
        _ = Real.exp 1 ^ m * (m : ℝ) ^ j * (m : ℝ) ^ (m - j) := by ring
    have hsj_ne : Stirling.stirlingSeq j ≠ 0 :=
      (by
        have := Stirling.stirlingSeq'_pos (j - 1)
        have hsucc : j - 1 + 1 = j := by omega
        rw [hsucc] at this
        exact this.ne')
    have hsmj_ne : Stirling.stirlingSeq (m - j) ≠ 0 :=
      (by
        have := Stirling.stirlingSeq'_pos (m - j - 1)
        have hsucc : m - j - 1 + 1 = m - j := by omega
        rw [hsucc] at this
        exact this.ne')
    have hsqj_ne : Real.sqrt (2 * (j : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqmj_ne : Real.sqrt (2 * ((m - j : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hpj_ne : ((j : ℝ) / Real.exp 1) ^ j ≠ 0 :=
      (pow_pos (div_pos hj_pos (Real.exp_pos 1)) j).ne'
    have hpmj_ne : (((m - j : ℕ) : ℝ) / Real.exp 1) ^ (m - j) ≠ 0 :=
      (pow_pos (div_pos hmj_pos (Real.exp_pos 1)) (m - j)).ne'
    calc Real.sqrt (2 * ((j : ℝ) * (((m - j : ℕ) : ℝ) / (m : ℝ)))) *
            ((Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m /
                (Stirling.stirlingSeq j * Real.sqrt (2 * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j *
                  (Stirling.stirlingSeq (m - j) * Real.sqrt (2 * ((m - j : ℕ) : ℝ)) *
                    (((m - j : ℕ) : ℝ) / Real.exp 1) ^ (m - j)))) *
              ((j : ℝ) / (m : ℝ)) ^ j * (((m - j : ℕ) : ℝ) / (m : ℝ)) ^ (m - j))
        = (Stirling.stirlingSeq m / (Stirling.stirlingSeq j * Stirling.stirlingSeq (m - j))) *
            ((Real.sqrt (2 * ((j : ℝ) * (((m - j : ℕ) : ℝ) / (m : ℝ)))) *
                Real.sqrt (2 * (m : ℝ))) /
              (Real.sqrt (2 * (j : ℝ)) * Real.sqrt (2 * ((m - j : ℕ) : ℝ)))) *
            ((((m : ℝ) / Real.exp 1) ^ m /
                (((j : ℝ) / Real.exp 1) ^ j * (((m - j : ℕ) : ℝ) / Real.exp 1) ^ (m - j))) *
              ((j : ℝ) / (m : ℝ)) ^ j * (((m - j : ℕ) : ℝ) / (m : ℝ)) ^ (m - j)) := by
          field_simp
      _ = Stirling.stirlingSeq m /
            (Stirling.stirlingSeq j * Stirling.stirlingSeq (m - j)) := by
          rw [hsqrt_rel, div_self (mul_ne_zero hsqj_ne hsqmj_ne), hpow_cancel, mul_one, mul_one]
  rw [hstirl_id]
  -- Lower bound numerator by √π and upper bound denominator factors by stirlingSeq 2 = e^2 / 4.
  have hnum : Real.sqrt Real.pi ≤ Stirling.stirlingSeq m :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hden_j : Stirling.stirlingSeq j ≤ Real.exp 1 ^ 2 / 4 := by
    rw [← stirlingSeq_two]
    have := Stirling.stirlingSeq'_antitone (show 1 ≤ j - 1 by omega)
    have hsucc : j - 1 + 1 = j := by omega
    simpa [Function.comp_apply, hsucc] using this
  have hden_mj : Stirling.stirlingSeq (m - j) ≤ Real.exp 1 ^ 2 / 4 := by
    rw [← stirlingSeq_two]
    have := Stirling.stirlingSeq'_antitone (show 1 ≤ m - j - 1 by omega)
    have hsucc : m - j - 1 + 1 = m - j := by omega
    simpa [Function.comp_apply, hsucc] using this
  have hsj_pos : 0 < Stirling.stirlingSeq j := by
    have := Stirling.stirlingSeq'_pos (j - 1)
    have hsucc : j - 1 + 1 = j := by omega
    rwa [hsucc] at this
  have hsmj_pos : 0 < Stirling.stirlingSeq (m - j) := by
    have := Stirling.stirlingSeq'_pos (m - j - 1)
    have hsucc : m - j - 1 + 1 = m - j := by omega
    rwa [hsucc] at this
  have hden_prod :
      Stirling.stirlingSeq j * Stirling.stirlingSeq (m - j) ≤
        (Real.exp 1 ^ 2 / 4) * (Real.exp 1 ^ 2 / 4) :=
    mul_le_mul hden_j hden_mj (le_of_lt hsmj_pos) (by positivity)
  -- Check (1 / 2) * (e^2 / 4)^2 ≤ √π via π > 3 and e < 2.72 (2.72^8 < 3072 = 1024 * 3).
  have hconst : (1 / 2 : ℝ) * ((Real.exp 1 ^ 2 / 4) * (Real.exp 1 ^ 2 / 4)) ≤
      Real.sqrt Real.pi := by
    have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he_nn : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [Real.le_sqrt (by positivity) (by linarith)]
    have he8 : Real.exp 1 ^ 8 < (2.72 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ he_lt he_nn (by norm_num)
    have hlhs : ((1 / 2 : ℝ) * (Real.exp 1 ^ 2 / 4 * (Real.exp 1 ^ 2 / 4))) ^ 2 =
        Real.exp 1 ^ 8 / 1024 := by ring
    rw [hlhs]
    have hnum_lt : (2.72 : ℝ) ^ 8 / 1024 < 3 := by norm_num
    linarith
  rw [le_div_iff₀ (mul_pos hsj_pos hsmj_pos)]
  exact le_trans (mul_le_mul_of_nonneg_left hden_prod (by norm_num)) (hconst.trans hnum)

/-- At `q = j / m` with `1 ≤ j` and `2 * j ≤ m`, `P[Bin(m, j / m) ≤ j - 1] ≥ 1 / 4`. -/
theorem binomCDF_rational_ge_quarter {m j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ m) :
    (1 / 4 : ℝ) ≤ binomCDF m (j - 1) ((j : ℝ) / (m : ℝ)) := by
  by_cases hj1 : j = 1
  · subst hj1
    unfold binomCDF binomPMF
    simp only [Nat.sub_self, Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, mul_one]
    exact one_sub_inv_pow_ge_quarter (by omega)
  · have hj2 : 2 ≤ j := by omega
    have hjm : j < m := by omega
    let q : ℝ := (j : ℝ) / (m : ℝ)
    let S : ℝ := binomCDF m (j - 1) q
    let pj : ℝ := binomPMF m q j
    let V : ℝ := (j : ℝ) * (1 - q)
    have hq0 : 0 ≤ q := by positivity
    have hq_half : q ≤ 1 / 2 := by
      dsimp only [q]
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < m))]
      have : (2 : ℝ) * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2j
      linarith
    have hq1 : q ≤ 1 := by linarith
    have hV_ge1 : 1 ≤ V := by
      dsimp only [V]
      have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      nlinarith
    have hV_pos : 0 < V := by linarith
    -- Cauchy–Schwarz: e₁ ^ 2 ≤ e₂ * S
    have hcs :
        (∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) * binomPMF m q i) ^ 2 ≤
          (∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) ^ 2 * binomPMF m q i) *
            (∑ i ∈ Finset.range j, binomPMF m q i) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range j)
        (fun i ↦ ((j : ℝ) - (i : ℝ)) * Real.sqrt (binomPMF m q i))
        (fun i ↦ Real.sqrt (binomPMF m q i))
      have h1 :
          ∑ i ∈ Finset.range j,
              (((j : ℝ) - (i : ℝ)) * Real.sqrt (binomPMF m q i)) * Real.sqrt (binomPMF m q i) =
            ∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) * binomPMF m q i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, Real.mul_self_sqrt (binomPMF_nonneg m i hq0 hq1)]
      have h2 :
          ∑ i ∈ Finset.range j, (((j : ℝ) - (i : ℝ)) * Real.sqrt (binomPMF m q i)) ^ 2 =
            ∑ i ∈ Finset.range j, ((j : ℝ) - (i : ℝ)) ^ 2 * binomPMF m q i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow, Real.sq_sqrt (binomPMF_nonneg m i hq0 hq1)]
      have h3 :
          ∑ i ∈ Finset.range j, (Real.sqrt (binomPMF m q i)) ^ 2 =
            ∑ i ∈ Finset.range j, binomPMF m q i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Real.sq_sqrt (binomPMF_nonneg m i hq0 hq1)
      simpa only [h1, h2, h3] using hsq
    have hS_eq : ∑ i ∈ Finset.range j, binomPMF m q i = S := by
      dsimp only [S, binomCDF]
      have : j - 1 + 1 = j := by omega
      rw [this]
    rw [binom_left_moment1 hj hjm, binom_left_moment2 hj hjm, hS_eq] at hcs
    have hquad : V * pj ^ 2 ≤ S ^ 2 + q * pj * S := by
      have h1 : V * (V * pj ^ 2) ≤ V * (S ^ 2 + q * pj * S) := by
        dsimp only [V, S, pj] at hcs ⊢
        linarith
      exact le_of_mul_le_mul_left h1 hV_pos
    -- Use Stirling lower bound u = √(2 * V) * pj ≥ 1 / 2
    let u : ℝ := Real.sqrt (2 * V) * pj
    have hu_ge : 1 / 2 ≤ u := binom_mode_stirling_lb hj2 h2j
    have hsq2V_pos : 0 < Real.sqrt (2 * V) := Real.sqrt_pos.mpr (by linarith)
    have hsq2V_ge : (4 / 3 : ℝ) ≤ Real.sqrt (2 * V) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hpj_nn : 0 ≤ pj := binomPMF_nonneg m j hq0 hq1
    have hu_sq : 16 * V * pj ^ 2 = 8 * u ^ 2 := by
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hqpj : 4 * q * pj ≤ (3 / 2 : ℝ) * u := by
      have h4q : 4 * q ≤ 2 := by linarith
      have h2_le : 2 ≤ (3 / 2 : ℝ) * Real.sqrt (2 * V) := by linarith
      have : 4 * q * pj ≤ (3 / 2 : ℝ) * Real.sqrt (2 * V) * pj :=
        mul_le_mul_of_nonneg_right (le_trans h4q h2_le) hpj_nn
      dsimp only [u]
      linarith
    have hpoly : 1 + 4 * q * pj ≤ 16 * V * pj ^ 2 := by
      have hpos : 0 ≤ (u - 1 / 2) * (8 * u + 5 / 2) + 1 / 4 := by nlinarith
      linarith
    have hS_nn : 0 ≤ S := by
      dsimp only [S, binomCDF]
      exact Finset.sum_nonneg fun i _ ↦ binomPMF_nonneg m i hq0 hq1
    by_contra hlt
    push Not at hlt
    have hsmall : S ^ 2 + q * pj * S < (1 / 4) ^ 2 + q * pj * (1 / 4) := by
      have hsq_lt : S ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith
      have hlin : q * pj * S ≤ q * pj * (1 / 4) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlt) (mul_nonneg hq0 hpj_nn)
      linarith
    linarith

/-- **Main Binomial Left-Tail Lower Bound**: for all `m : ℕ` and all `p ∈ [0, 1 / 2]`,
`P[Bin(m, p) ≤ m * p] ≥ 1 / 4`. -/
theorem binomial_le_mean_ge_quarter (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ ↦ (i : ℝ) ≤ (m : ℝ) * p),
        binomPMF m p i := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [binomPMF]
    norm_num
  · by_cases hm1 : m = 1
    · subst hm1
      have hsub : {0} ⊆ (Finset.range (1 + 1)).filter (fun i : ℕ ↦ (i : ℝ) ≤ (1 : ℕ) * p) := by
        intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        simp [hp0]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ ↦ binomPMF_nonneg 1 i hp0 (by linarith))
      have h0 : binomPMF 1 p 0 = 1 - p := by simp [binomPMF]
      simp only [Finset.sum_singleton, h0] at hle
      have h4 : (1 / 4 : ℝ) ≤ 1 - p := by linarith
      refine h4.trans ?_
      convert hle using 1
    · have hm2 : 2 ≤ m := by omega
      let k : ℕ := ⌊(m : ℝ) * p⌋₊
      have hmp_nn : 0 ≤ (m : ℝ) * p := by positivity
      have hk_le_mp : (k : ℝ) ≤ (m : ℝ) * p := Nat.floor_le hmp_nn
      have hmp_lt : (m : ℝ) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_lt_m : k < m := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hkr : (k : ℝ) < (m : ℝ) := by nlinarith
        exact_mod_cast hkr
      have hfilter_eq :
          (Finset.range (m + 1)).filter (fun i : ℕ ↦ (i : ℝ) ≤ (m : ℝ) * p) =
            Finset.range (k + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hi⟩
          have : i ≤ k := Nat.le_floor hi
          omega
        · intro hi
          have hik : i ≤ k := by omega
          refine ⟨by omega, ?_⟩
          exact le_trans (by exact_mod_cast hik) hk_le_mp
      rw [hfilter_eq]
      change (1 / 4 : ℝ) ≤ binomCDF m k p
      by_cases hbig : m ≤ 2 * k + 1
      · -- Raise p to 1 / 2 and use symmetry
        have hant := binomCDF_antitoneOn hk_lt_m ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp1
        have hhalf := binomCDF_half_ge_half hbig (le_of_lt hk_lt_m)
        linarith
      · -- Raise p to (k + 1) / m ≤ 1 / 2
        have h2j : 2 * (k + 1) ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hp_le_q : p ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]
          push_cast
          linarith
        have hq_le1 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]
          exact_mod_cast (by omega : k + 1 ≤ m)
        have hant := binomCDF_antitoneOn hk_lt_m
          ⟨hp0, by linarith⟩ ⟨by positivity, hq_le1⟩ hp_le_q
        have hrat := binomCDF_rational_ge_quarter (m := m) (j := k + 1) (by omega) h2j
        simpa [Nat.add_sub_cancel] using hrat.trans hant

/-! ### Bridge to `subsample p A` for Lemma 5 `(ii)` -/

/-- Exact distribution of the intersection cardinality `|S ∩ A'|` under `A' ← subsample p A`:
for every `i : ℕ`, `P[|S ∩ A'| = i] = binomPMF (S ∩ A).card p i`. -/
theorem subsample_card_inter_eq_binomPMF {U : Type*} [Fintype U] [DecidableEq U]
    (p : I) (A S : Finset U) (i : ℕ) :
    ((subsample p A).toOuterMeasure {A' | (S ∩ A').card = i}).toReal =
      binomPMF (S ∩ A).card (p : ℝ) i := by
  let M : Finset U := S ∩ A
  -- Push forward `subsample p A` through `A' ↦ S ∩ A'`.
  -- Every bit vector `b : U → Bool` produces `S ∩ {u | b u = true} = M.filter (b · = true)`
  -- on the support of `pi (fun u ↦ if u ∈ A then coin p else pure false)`.
  rw [subsample_toOuterMeasure]
  let q : U → PMF Bool := fun u ↦ if u ∈ A then coin p else PMF.pure false
  -- Restrict to `M = S ∩ A`: bits outside `M` do not affect `S ∩ A'` on the support of `q`.
  have hpre_eq :
      (pi q).toOuterMeasure
          ((fun b : U → Bool ↦ Finset.univ.filter fun u ↦ b u = true) ⁻¹'
            {A' | (S ∩ A').card = i}) =
        (pi q).toOuterMeasure {b : U → Bool | (M.filter fun u ↦ b u = true).card = i} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    congr 1
    funext b
    by_cases hb : b ∈ (pi q).support
    · rw [mem_support_pi_iff] at hb
      have hset :
          S ∩ (Finset.univ.filter fun u ↦ b u = true) = M.filter fun u ↦ b u = true := by
        ext u
        simp only [M, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huS, hbu⟩
          have huA : u ∈ A := by
            by_contra huA
            have hsu := hb u
            simp only [q, huA, ↓reduceIte, PMF.mem_support_pure_iff] at hsu
            rw [hsu] at hbu
            exact Bool.noConfusion hbu
          exact ⟨⟨huS, huA⟩, hbu⟩
        · rintro ⟨⟨huS, _⟩, hbu⟩
          exact ⟨huS, hbu⟩
      simp [Set.indicator, hset]
    · simp only [PMF.mem_support_iff, not_not] at hb
      simp [Set.indicator, hb]
  rw [hpre_eq]
  -- Map onto the `M`-coordinates via `pi_map_restrict`.
  let inM : U → Prop := fun u ↦ u ∈ M
  have hcard_inM : Fintype.card {u // inM u} = M.card := by
    simp [inM]
  have hmap := pi_map_restrict inM q
  have hqM : (fun u : {u // inM u} ↦ q u.1) = (fun _ : {u // inM u} ↦ coin p) := by
    funext u
    have huA : u.1 ∈ A := (Finset.mem_inter.mp u.2).2
    simp [q, huA]
  rw [hqM] at hmap
  have hrest :
      (pi q).toOuterMeasure {b : U → Bool | (M.filter fun u ↦ b u = true).card = i} =
        ((pi q).map fun a (u : {u // inM u}) ↦ a u.1).toOuterMeasure
          {b : {u // inM u} → Bool | (Finset.univ.filter fun u ↦ b u = true).card = i} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hcard :
        (M.filter fun u ↦ b u = true).card =
          (Finset.univ.filter fun u : {u // inM u} ↦ b u.1 = true).card := by
      apply Finset.card_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).1⟩)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hu).2
      · intro a _ b' _ h
        exact congrArg Subtype.val h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu⟩, rfl⟩
    rw [hcard]
  rw [hrest, hmap, toOuterMeasure_apply_toReal]
  -- Every `b : {u // inM u} → Bool` with `i` trues has probability `p ^ i * (1 - p) ^ (m - i)`.
  have hval :
      ∀ b : {u // inM u} → Bool,
        ((pi fun _ : {u // inM u} ↦ coin p) b).toReal =
          (p : ℝ) ^ (Finset.univ.filter fun u ↦ b u = true).card *
            (1 - (p : ℝ)) ^ (M.card - (Finset.univ.filter fun u ↦ b u = true).card) := by
    intro b
    rw [pi_apply, ENNReal.toReal_prod]
    simp_rw [coin_apply_toReal]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : {u // inM u} ↦ b u = true)]
    have h1 :
        ∏ u ∈ Finset.univ.filter (fun u : {u // inM u} ↦ b u = true),
            (if b u = true then (p : ℝ) else 1 - (p : ℝ)) =
          (p : ℝ) ^ (Finset.univ.filter fun u : {u // inM u} ↦ b u = true).card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp [hu]
    have h2 :
        ∏ u ∈ Finset.univ.filter (fun u : {u // inM u} ↦ ¬ b u = true),
            (if b u = true then (p : ℝ) else 1 - (p : ℝ)) =
          (1 - (p : ℝ)) ^
            (M.card - (Finset.univ.filter fun u : {u // inM u} ↦ b u = true).card) := by
      have hcard_compl :
          (Finset.univ.filter (fun u : {u // inM u} ↦ ¬ b u = true)).card =
            M.card - (Finset.univ.filter fun u : {u // inM u} ↦ b u = true).card := by
        have hdisj : Disjoint
            (Finset.univ.filter fun u : {u // inM u} ↦ b u = true)
            (Finset.univ.filter fun u : {u // inM u} ↦ ¬ b u = true) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
        have hsum :
            (Finset.univ.filter fun u : {u // inM u} ↦ b u = true).card +
              (Finset.univ.filter fun u : {u // inM u} ↦ ¬ b u = true).card =
                (Finset.univ : Finset {u // inM u}).card := by
          rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq]
        have huniv : (Finset.univ : Finset {u // inM u}).card = M.card := by
          rw [Finset.card_univ, hcard_inM]
        omega
      rw [← hcard_compl, ← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp [hu]
    rw [h1, h2]
  trans (∑ _b ∈ Finset.univ.filter (fun b : {u // inM u} → Bool ↦
      (Finset.univ.filter fun u ↦ b u = true).card = i),
    (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (M.card - i))
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : (Finset.univ.filter fun u : {u // inM u} ↦ b u = true).card = i
    · have hmem : b ∈ {b : {u // inM u} → Bool |
          (Finset.univ.filter fun u ↦ b u = true).card = i} := hb
      simp only [hmem, hb, ↓reduceIte]
      have hv := hval b
      rw [hb] at hv
      rw [← hv]
      congr 1
      exact congrArg
        (fun f : Fintype {u // inM u} ↦
          @pi {u // inM u} f (fun _ ↦ Bool) (fun _ ↦ inferInstance) (fun _ ↦ coin p) b)
        (Subsingleton.elim _ _)
    · have hnot : b ∉ {b : {u // inM u} → Bool |
          (Finset.univ.filter fun u ↦ b u = true).card = i} := hb
      simp only [hnot, hb, ↓reduceIte]
  rw [Finset.sum_const, nsmul_eq_mul]
  -- Count boolean functions on `{u // inM u}` with `i` trues: equals `M.card.choose i`.
  have hcount :
      (Finset.univ.filter (fun b : {u // inM u} → Bool ↦
          (Finset.univ.filter fun u ↦ b u = true).card = i)).card = M.card.choose i := by
    have hbij :
        (Finset.univ.filter (fun b : {u // inM u} → Bool ↦
            (Finset.univ.filter fun u ↦ b u = true).card = i)).card =
          (Finset.powersetCard i (Finset.univ : Finset {u // inM u})).card := by
      apply Finset.card_bij (fun b _ ↦ Finset.univ.filter fun u ↦ b u = true)
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb⟩
      · intro b₁ _ b₂ _ heq
        funext u
        have hiff : b₁ u = true ↔ b₂ u = true := by
          have := Finset.ext_iff.mp heq u
          simpa using this
        cases h1 : b₁ u <;> cases h2 : b₂ u <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun u ↦ decide (u ∈ s), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : Finset.univ.filter (fun u : {u // inM u} ↦ decide (u ∈ s) = true) = s := by
            ext u; simp
          rw [this, hs.2]
        · ext u; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, hcard_inM]
  rw [hcount]
  unfold binomPMF
  ring

/-- Lemma 5 `(ii)` bridge: if `|S ∩ A| ≤ B` and `p ≤ 1 / 2`, then after independent
Bernoulli(`p`) subsampling `A' ← subsample p A`, `P[|S ∩ A'| ≤ p * B] ≥ 1 / 4`. -/
theorem subsample_card_inter_le_ge_quarter {U : Type*} [Fintype U] [DecidableEq U]
    (p : I) (hp_half : (p : ℝ) ≤ 1 / 2) (A S : Finset U) {B : ℝ}
    (hB : ((S ∩ A).card : ℝ) ≤ B) :
    (1 / 4 : ℝ) ≤
      ((subsample p A).toOuterMeasure {A' | ((S ∩ A').card : ℝ) ≤ (p : ℝ) * B}).toReal := by
  let m : ℕ := (S ∩ A).card
  have hle_mean :
      {A' : Finset U | ((S ∩ A').card : ℝ) ≤ (m : ℝ) * (p : ℝ)} ⊆
        {A' : Finset U | ((S ∩ A').card : ℝ) ≤ (p : ℝ) * B} := by
    intro A' hA'
    have hmul : (m : ℝ) * (p : ℝ) ≤ (p : ℝ) * B := by
      rw [mul_comm (p : ℝ) B]
      exact mul_le_mul_of_nonneg_right hB p.2.1
    exact le_trans hA' hmul
  have hmono :
      ((subsample p A).toOuterMeasure
          {A' | ((S ∩ A').card : ℝ) ≤ (m : ℝ) * (p : ℝ)}).toReal ≤
        ((subsample p A).toOuterMeasure
          {A' | ((S ∩ A').card : ℝ) ≤ (p : ℝ) * B}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((subsample p A).toOuterMeasure.mono hle_mean)
  refine le_trans ?_ hmono
  -- Partition `{|S ∩ A'| ≤ m * p}` by exact cardinality `i ∈ (range (m + 1)).filter (i ≤ m * p)`.
  let idx : Finset ℕ := (Finset.range (m + 1)).filter (fun i : ℕ ↦ (i : ℝ) ≤ (m : ℝ) * (p : ℝ))
  have hunion :
      (subsample p A).toOuterMeasure {A' | ((S ∩ A').card : ℝ) ≤ (m : ℝ) * (p : ℝ)} ≥
        ∑ i ∈ idx, (subsample p A).toOuterMeasure {A' | (S ∩ A').card = i} := by
    have hsub :
        (⋃ i : idx, {A' : Finset U | (S ∩ A').card = i.1}) ⊆
          {A' | ((S ∩ A').card : ℝ) ≤ (m : ℝ) * (p : ℝ)} := by
      intro A' hA'
      rcases Set.mem_iUnion.mp hA' with ⟨i, hi⟩
      have hi' : (S ∩ A').card = i.1 := hi
      have hcond := (Finset.mem_filter.mp i.2).2
      change ((S ∩ A').card : ℝ) ≤ (m : ℝ) * (p : ℝ)
      rw [hi']
      exact hcond
    have hsum_union :
        (subsample p A).toOuterMeasure (⋃ i : idx, {A' | (S ∩ A').card = i.1}) =
          ∑ i ∈ idx, (subsample p A).toOuterMeasure {A' | (S ∩ A').card = i} := by
      classical
      simp only [PMF.toOuterMeasure_apply, tsum_fintype]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A' _
      by_cases hA' : (S ∩ A').card ∈ idx
      · have hmem : A' ∈ ⋃ i : idx, {A' : Finset U | (S ∩ A').card = i.1} :=
          Set.mem_iUnion.mpr ⟨⟨(S ∩ A').card, hA'⟩, rfl⟩
        rw [Set.indicator_of_mem hmem, Finset.sum_eq_single (S ∩ A').card]
        · rw [Set.indicator_of_mem rfl]
        · intro j _ hne
          rw [Set.indicator_of_notMem (fun h : (S ∩ A').card = j ↦ hne h.symm)]
        · intro hn; exact absurd hA' hn
      · have hnot : A' ∉ ⋃ i : idx, {A' : Finset U | (S ∩ A').card = i.1} := by
          intro h
          rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
          have hi' : (S ∩ A').card = i.1 := hi
          exact hA' (hi' ▸ i.2)
        rw [Set.indicator_of_notMem hnot, Finset.sum_eq_zero]
        intro j hj
        rw [Set.indicator_of_notMem (fun h : (S ∩ A').card = j ↦ hA' (by rwa [h]))]
    rw [← hsum_union]
    exact (subsample p A).toOuterMeasure.mono hsub
  have hge :
      ∑ i ∈ idx, ((subsample p A).toOuterMeasure {A' | (S ∩ A').card = i}).toReal ≤
        ((subsample p A).toOuterMeasure
          {A' | ((S ∩ A').card : ℝ) ≤ (m : ℝ) * (p : ℝ)}).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ toOuterMeasure_ne_top _ _)]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hunion
  refine le_trans ?_ hge
  simp_rw [subsample_card_inter_eq_binomPMF p A S]
  exact binomial_le_mean_ge_quarter m p.2.1 hp_half

end Papers.arxiv_2412_17776

end
