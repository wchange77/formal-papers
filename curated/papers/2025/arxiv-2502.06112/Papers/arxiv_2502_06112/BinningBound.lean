module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Loncaric, Niels Jeppesen, Ben
   Zinberg, "Pcodec: Better Compression for Numerical Sequences", arXiv:2502.06112 (v1),
   https://arxiv.org/abs/2502.06112v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.SourceCoding.IntervalBinning.Convergence
public import PaperLib.InformationTheory.SourceCoding.IntervalBinning.Defs
public import PaperLib.InformationTheory.SourceCoding.IntervalBinning.Monotonic
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2502_06112.IntMultDetection

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pcodec Binning Bit-Cost Convergence Bounds and Combined `IntMult` Bit Cost

Formalization of Pcodec's main theoretical compression bounds (Section 3.1 and Appendix A of
`arXiv:2502.06112v1`) together with the Appendix A erratum counterexample, the Appendix B
`\cite{gcd_probability}` asymptotic identity, and the combined `IntMult` relative bit-cost formula
(Section 2.1.1 and Appendix B):

1. **Constructive Monotonic Binning & Appendix A Erratum**
   (`binning_construction_paired`, `binning_construction_weight_le`,
   `lemma_binning_construction_erratum_counterexample`):
   Repaired versions of Lemma `lemma:binning_construction` together with a compiling
   counterexample (`T = 9`, `k = 8`, uniform distribution) showing that a partition of a
   monotonic PMF into at most `k` bins cannot always avoid nontrivial bins of weight strictly
   greater than `3 / (2 * (k - 1))`.
2. **Monotonic PMF Redundancy Bound** (`monotonic_binning_bound`,
   `monotonic_binning_bound_of_pos`):
   Lemma `lemma:monotonic`, proving `B.bitCostBase 2 p - pmfEntropyBase 2 p ≤
   (3 * log₂(T) / (k - 1)) * (T / (T - 1))` using at most `k` bins.
3. **Disjoint-Interval Mixture Convergence Theorem** (`mixture_binning_bound`,
   `piecewise_monotone_binning_bound`, `piecewise_monotone_binning_bound_of_le`,
   `mixture_binning_simplified_bound`, `mixture_binning_64bit_default_bound`,
   `bimodal_mixture_witness`):
   Theorem `thm:bound` (Theorem 1), proving that any mixture of `s` disjoint monotonic integer
   distributions on `{0, ..., T - 1}` admits a binning with at most `k > 2s` bins whose expected
   binned bit cost exceeds the base-2 Shannon entropy by at most
   `(3s * log₂(T) / (k - 2s)) * (T / (T - 1))` (and hence `< 0.76` bits per latent for `T = 2^64`,
   `k = 256`, `s = 1`), instantiated on an explicit bimodal `s = 2` witness on `Fin 8`.
4. **Appendix B GCD Probability Identity & Combined `IntMult` Bit-Cost Formula**
   (`gcdPairCount`, `divPairCount`, `tendsto_divPairCount_div_sq`, `tendsto_gcdPairCount_div_sq`,
   `tendsto_zeta_mul_gcdPairCount_div_sq`, `intMultTargetCollisionProb`,
   `intMultTargetCollisionProb_eq_pi_sq_div_six`, `existsUnique_intMult_residual_param`,
   `intMultRelativeBitCost`, `intMultRelativeBitCost_eq`):
   Proves `lim_{N → ∞} P(m ∣ a ∧ m ∣ b) = 1 / m^2 = ζ(2) * lim_{N → ∞} P(gcd(a, b) = m)`
   for uniform pairs `(a, b) ∈ {1, ..., N}^2`, connects the triple-GCD collision target
   `min (ζ(2) * c_m / c, 1)` (using `ζ(2) = π^2 / 6`), and links the relative bit cost
   `Ĥ[Q_m] - Ĥ_Classic + Ĥ[R_m]` to `repairedResidualPMF`.

## Main declarations

- `Papers.arxiv_2502_06112.binning_construction_paired`
- `Papers.arxiv_2502_06112.binning_construction_weight_le`
- `Papers.arxiv_2502_06112.lemma_binning_construction_erratum_counterexample`
- `Papers.arxiv_2502_06112.monotonic_binning_bound`
- `Papers.arxiv_2502_06112.monotonic_binning_bound_of_pos`
- `Papers.arxiv_2502_06112.mixture_binning_bound`
- `Papers.arxiv_2502_06112.piecewise_monotone_binning_bound`
- `Papers.arxiv_2502_06112.piecewise_monotone_binning_bound_of_le`
- `Papers.arxiv_2502_06112.mixture_binning_simplified_bound`
- `Papers.arxiv_2502_06112.mixture_binning_64bit_default_bound`
- `Papers.arxiv_2502_06112.bimodal_mixture_witness`
- `Papers.arxiv_2502_06112.gcdPairCount`
- `Papers.arxiv_2502_06112.divPairCount`
- `Papers.arxiv_2502_06112.tendsto_divPairCount_div_sq`
- `Papers.arxiv_2502_06112.tendsto_gcdPairCount_div_sq`
- `Papers.arxiv_2502_06112.tendsto_zeta_mul_gcdPairCount_div_sq`
- `Papers.arxiv_2502_06112.intMultTargetCollisionProb`
- `Papers.arxiv_2502_06112.intMultTargetCollisionProb_eq_pi_sq_div_six`
- `Papers.arxiv_2502_06112.existsUnique_intMult_residual_param`
- `Papers.arxiv_2502_06112.intMultRelativeBitCost`
- `Papers.arxiv_2502_06112.intMultRelativeBitCost_eq`

## Source correspondence

Formalizes Section 2.1.1 (display equation for `Ĥ_{IntMult(m)} - Ĥ_Classic`), Section 3.1
(`\label{sec:theoretical_results}`, and the 64-bit `k = 256` bound),
Appendix A (`\label{sec:theoretical_bound}`, Theorem 1, and `\label{sec:mixtures}`), and Appendix B
(`\label{sec:derive_int_mult_detection}` and `\cite{gcd_probability}`) of Martin Loncaric,
Niels Jeppesen, and Ben Zinberg, *Pcodec: Better Compression for Numerical Sequences*
(`arXiv:2502.06112v1`), under standard Lean axioms.

## Formalization Notes

In Appendix A of `arXiv:2502.06112v1`, the proof claims
that greedy binning at threshold `3 / (2 * (k - 1))` produces only nontrivial bins once heavy
singletons `P(x) > 3 / (2 * (k - 1))` are removed. In fact, medium-mass atoms in
`(3 / (4 * (k - 1)), 3 / (2 * (k - 1))]` can trigger singleton (trivial) bins, and no partition
of `Fin 9` into at most `8` bins under the uniform PMF can avoid a nontrivial bin of weight at
least `2 / 9 > 3 / (2 * (8 - 1))` (`lemma_binning_construction_erratum_counterexample`).
Pairing consecutive medium-mass atoms (`binning_construction_paired`) or raising the greedy
threshold to `2 / (k - 1)` (`binning_construction_weight_le`) restores the bound and preserves
the exact constant `3` in `monotonic_binning_bound` and `mixture_binning_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2502_06112

open InformationTheory PaperLib.InformationTheory

/-! ### Appendix A: Constructive Monotonic Binning and Sharpness Counterexample -/

/-- Repaired constructive binning for monotonic PMFs (Appendix A, Lemma
`\label{lemma:binning_construction}`): for any `2 ≤ k` and any nondecreasing or nonincreasing
`p : PMF (Fin T)`, there exists a contiguous interval partition `B` with `B.numBins ≤ k` such
that every bin is either trivial (`length = 1`), has weight at most `3 / (2 * (k - 1))`, or is a
`2`-element paired singleton whose point masses lie in `(3 / (4 * (k - 1)), 3 / (2 * (k - 1))]`.
-/
theorem binning_construction_paired {T k : ℕ} (hk : 2 ≤ k) (p : PMF (Fin T))
    (hmono : Monotone (fun x ↦ (p x).toReal) ∨ Antitone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      ∀ i : Fin B.numBins,
        B.IsTrivial i ∨
          B.weight p i ≤ 3 / (2 * ((k : ℝ) - 1)) ∨
          (B.length i = 2 ∧ ∀ x ∈ B.binSet i,
            3 / (4 * ((k : ℝ) - 1)) < (p x).toReal ∧ (p x).toReal ≤ 3 / (2 * ((k : ℝ) - 1))) :=
  exists_intervalPartition_paired hk p hmono

/-- Pure-threshold variant of `binning_construction_paired` (Appendix A): every nontrivial bin has
weight at most `2 / (k - 1)`. -/
theorem binning_construction_weight_le {T k : ℕ} (hk : 2 ≤ k) (p : PMF (Fin T))
    (hmono : Monotone (fun x ↦ (p x).toReal) ∨ Antitone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      ∀ i : Fin B.numBins, B.IsTrivial i ∨ B.weight p i ≤ 2 / ((k : ℝ) - 1) :=
  exists_intervalPartition_weight_le hk p hmono

/-- Counterexample to the literal statement of Lemma `\label{lemma:binning_construction}` in
Appendix A of `arXiv:2502.06112v1`: for `T = 9`, `k = 8`, and the uniform distribution on `Fin 9`
(which is both nondecreasing and nonincreasing), every partition into at most `8` bins contains a
nontrivial bin of weight at least `2 / 9 > 3 / (2 * (8 - 1))`. -/
theorem lemma_binning_construction_erratum_counterexample :
    ∃ p : PMF (Fin 9),
      Monotone (fun x ↦ (p x).toReal) ∧
      Antitone (fun x ↦ (p x).toReal) ∧
      (3 : ℝ) / (2 * ((8 : ℝ) - 1)) < 2 / 9 ∧
      ∀ B : IntervalPartition 9, B.numBins ≤ 8 →
        ∃ i : Fin B.numBins, ¬ B.IsTrivial i ∧ (2 : ℝ) / 9 ≤ B.weight p i :=
  exists_fin_nine_uniform_no_small_nontrivial_bin

/-! ### Appendix A: Binned Bit-Cost Convergence Bound for Monotonic PMFs -/

/-- Binned bit-cost convergence bound for monotonic PMFs (Appendix A, Lemma
`\label{lemma:monotonic}`): for `2 ≤ T`, `2 ≤ k`, and any nondecreasing or nonincreasing
`p : PMF (Fin T)`, there exists a contiguous interval partition `B` with `B.numBins ≤ k` such
that `B.bitCostBase 2 p - pmfEntropyBase 2 p ≤ (3 * log₂(T) / (k - 1)) * (T / (T - 1))`. -/
theorem monotonic_binning_bound {T k : ℕ} (hT : 2 ≤ T) (hk : 2 ≤ k) (p : PMF (Fin T))
    (hmono : Monotone (fun x ↦ (p x).toReal) ∨ Antitone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p - pmfEntropyBase 2 p ≤
        (3 * Real.logb 2 T / ((k : ℝ) - 1)) * ((T : ℝ) / ((T : ℝ) - 1)) :=
  exists_intervalPartition_monotonic_bound hT hk p hmono

/-- Extension of `monotonic_binning_bound` to all positive domain sizes `1 ≤ T` (at `T = 1`, the
discrete singleton partition achieves `0 = 0`). -/
theorem monotonic_binning_bound_of_pos {T k : ℕ} (hT : 1 ≤ T) (hk : 2 ≤ k) (p : PMF (Fin T))
    (hmono : Monotone (fun x ↦ (p x).toReal) ∨ Antitone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p - pmfEntropyBase 2 p ≤
        (3 * Real.logb 2 T / ((k : ℝ) - 1)) * ((T : ℝ) / ((T : ℝ) - 1)) :=
  exists_intervalPartition_monotonic_bound_of_pos hT hk p hmono

/-! ### Section 3.1 & Appendix A: Main Binned Bit-Cost Convergence Bound for Mixtures -/

/-- Main theoretical result of Pcodec (Section 3.1 Theorem `\label{thm:bound}` and Appendix A
Theorem 1): if `p : PMF (Fin T)` (`2 ≤ T`) is a mixture of `s` (`1 ≤ s`) disjoint integer
distributions each having a monotonic PMF, then for any `k > 2 * s`, there exists a contiguous
interval partition `B` with `B.numBins ≤ k` such that
`B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
  (3 * s * log₂(T) / (k - 2 * s)) * (T / (T - 1))`. -/
theorem mixture_binning_bound {T s k : ℕ} (hs : 1 ≤ s) (hT : 2 ≤ T) (hk : 2 * s < k)
    (p : PMF (Fin T)) (hp : DisjointIntervalMixture T s p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1)) :=
  exists_intervalPartition_disjointIntervalMixture_bound hs hT hk p hp

/-- Piecewise-monotonic formulation of `mixture_binning_bound` for any `s`-bin partition `Q` on
whose intervals `p` is monotonic. -/
theorem piecewise_monotone_binning_bound {T s k : ℕ} (hs : 1 ≤ s) (hT : 2 ≤ T) (hk : 2 * s < k)
    (Q : IntervalPartition T) (hQ : Q.numBins = s)
    (p : PMF (Fin T)) (hp : IsPiecewiseMonotone Q p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1)) :=
  exists_intervalPartition_piecewiseMonotone_bound hs hT hk Q hQ p hp

/-- Extension of `piecewise_monotone_binning_bound` to partitions `Q` with `Q.numBins ≤ s`. -/
theorem piecewise_monotone_binning_bound_of_le {T s k : ℕ} (hs : 1 ≤ s) (hT : 2 ≤ T)
    (hk : 2 * s < k) (Q : IntervalPartition T) (hQ : Q.numBins ≤ s)
    (p : PMF (Fin T)) (hp : IsPiecewiseMonotone Q p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1)) :=
  exists_intervalPartition_piecewiseMonotone_bound_of_le hs hT hk Q hQ p hp

/-- Simplified practical binned bit-cost bound for `s`-component disjoint-interval monotonic
mixtures (`1 ≤ s`, `2 ≤ T`, `2 * s < k`), using `T / (T - 1) ≤ 2` (Section 3.1). -/
theorem mixture_binning_simplified_bound {T s k : ℕ} (hs : 1 ≤ s) (hT : 2 ≤ T) (hk : 2 * s < k)
    (p : PMF (Fin T)) (hp : DisjointIntervalMixture T s p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        6 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ)) :=
  exists_intervalPartition_disjointIntervalMixture_simplified_bound hs hT hk p hp

/-- Concrete Section 3.1 benchmark guarantee: on a 64-bit integer domain (`T = 2^64`) with `s = 1`
monotonic component and Pcodec's default `k = 256` bins, binning wastes strictly fewer than
`0.76` bits (`76 / 100`) per latent on average. -/
theorem mixture_binning_64bit_default_bound (p : PMF (Fin (2 ^ 64)))
    (hp : DisjointIntervalMixture (2 ^ 64) 1 p) :
    ∃ B : IntervalPartition (2 ^ 64), B.numBins ≤ 256 ∧
      B.bitCostBase 2 p - pmfEntropyBase 2 p < 76 / 100 := by
  obtain ⟨B, hnum, hcost⟩ :=
    mixture_binning_bound (by decide : 1 ≤ 1) (by decide : 2 ≤ 2 ^ 64) (by decide : 2 * 1 < 256)
      p hp
  refine ⟨B, hnum, ?_⟩
  have hlog : Real.logb 2 ((2 ^ 64 : ℕ) : ℝ) = 64 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
    norm_num
  have hcast : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ 64 := by norm_num
  rw [hlog, hcast] at hcost
  norm_num at hcost
  linarith

/-- Non-degenerate bimodal witness (`s = 2`, `T = 8`) jointly satisfying
`DisjointIntervalMixture 8 2 p` and `mixture_binning_bound` for every `k > 4` while failing global
monotonicity and antitonicity. -/
theorem bimodal_mixture_witness :
    ∃ p : PMF (Fin 8),
      DisjointIntervalMixture 8 2 p ∧
      ¬ Monotone (fun x : Fin 8 ↦ (p x).toReal) ∧
      ¬ Antitone (fun x : Fin 8 ↦ (p x).toReal) ∧
      ∀ k : ℕ, 4 < k →
        ∃ B : IntervalPartition 8, B.numBins ≤ k ∧
          B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
            (3 * (2 : ℝ) * Real.logb 2 8 / ((k : ℝ) - 2 * (2 : ℝ))) *
              ((8 : ℝ) / ((8 : ℝ) - 1)) := by
  obtain ⟨Q, hQ, p, _, _, hpw, hnot_mono, hnot_anti, _⟩ :=
    exists_fin_eight_bimodal_piecewiseMonotone
  have hmix : DisjointIntervalMixture 8 2 p :=
    disjointIntervalMixture_of_isPiecewiseMonotone Q hQ p hpw
  refine ⟨p, hmix, hnot_mono, hnot_anti, fun k hk ↦ ?_⟩
  exact mixture_binning_bound (by decide : 1 ≤ 2) (by decide : 2 ≤ 8) hk p hmix

/-! ### Section 2.1.1 & Appendix B: GCD Asymptotic Identity and `IntMult` Bit-Cost Formula -/

/-- Number of pairs `(a, b) ∈ {1, ..., N}^2` with `gcd(a, b) = m`. -/
def gcdPairCount (m N : ℕ) : ℕ :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun ab ↦ Nat.gcd ab.1 ab.2 = m).card

/-- Definitional unfolding of `gcdPairCount`. -/
theorem gcdPairCount_def (m N : ℕ) :
    gcdPairCount m N =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun ab ↦ Nat.gcd ab.1 ab.2 = m).card := rfl

/-- Number of pairs `(a, b) ∈ {1, ..., N}^2` with `m ∣ a` and `m ∣ b`
(i.e. `0 ≡ a ≡ b (mod m)`). -/
def divPairCount (m N : ℕ) : ℕ :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun ab ↦ m ∣ ab.1 ∧ m ∣ ab.2).card

/-- Definitional unfolding of `divPairCount`. -/
theorem divPairCount_def (m N : ℕ) :
    divPairCount m N =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun ab ↦ m ∣ ab.1 ∧ m ∣ ab.2).card := rfl

/-- Exact count of pairs `(a, b) ∈ {1, ..., N}^2` divisible by `m` (`1 ≤ m`): `(N / m) ^ 2`. -/
theorem divPairCount_eq {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    divPairCount m N = (N / m) ^ 2 := by
  rw [divPairCount_def]
  have hcard :
      ((Finset.Icc 1 (N / m) ×ˢ Finset.Icc 1 (N / m))).card =
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun ab ↦ m ∣ ab.1 ∧ m ∣ ab.2).card := by
    refine Finset.card_nbij (fun p ↦ (m * p.1, m * p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, dvd_mul_right m p.1, dvd_mul_right m p.2⟩
      · nlinarith
      · exact (Nat.mul_le_mul_left m hp.1.2).trans (Nat.mul_div_le N m)
      · nlinarith
      · exact (Nat.mul_le_mul_left m hp.2.2).trans (Nat.mul_div_le N m)
    · intro p₁ _ p₂ _ heq
      have h1 : m * p₁.1 = m * p₂.1 := congrArg Prod.fst heq
      have h2 : m * p₁.2 = m * p₂.2 := congrArg Prod.snd heq
      exact Prod.ext (Nat.mul_left_cancel hm h1) (Nat.mul_left_cancel hm h2)
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_Icc] at hab
      rcases hab with ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, (Nat.le_div_iff_mul_le hm).mpr (by linarith)⟩,
        ⟨?_, (Nat.le_div_iff_mul_le hm).mpr (by linarith)⟩⟩
      · by_contra hx0
        have : x = 0 := by omega
        subst this
        omega
      · by_contra hy0
        have : y = 0 := by omega
        subst this
        omega
  rw [← hcard, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]

/-- Reduction of `gcdPairCount m N` (`1 ≤ m`) to coprime pairs on `{1, ..., N / m}^2`. -/
theorem gcdPairCount_eq_one {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    gcdPairCount m N = gcdPairCount 1 (N / m) := by
  rw [gcdPairCount_def, gcdPairCount_def]
  refine (Finset.card_nbij (fun p ↦ (m * p.1, m * p.2)) ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc] at hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · nlinarith
    · exact (Nat.mul_le_mul_left m hp.1.1.2).trans (Nat.mul_div_le N m)
    · nlinarith
    · exact (Nat.mul_le_mul_left m hp.1.2.2).trans (Nat.mul_div_le N m)
    · rw [Nat.gcd_mul_left, hp.2, mul_one]
  · intro p₁ _ p₂ _ heq
    have h1 : m * p₁.1 = m * p₂.1 := congrArg Prod.fst heq
    have h2 : m * p₁.2 = m * p₂.2 := congrArg Prod.snd heq
    exact Prod.ext (Nat.mul_left_cancel hm h1) (Nat.mul_left_cancel hm h2)
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc] at hab
    rcases hab with ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hgcd⟩
    have hda : m ∣ a := hgcd ▸ Nat.gcd_dvd_left a b
    have hdb : m ∣ b := hgcd ▸ Nat.gcd_dvd_right a b
    rcases hda with ⟨x, rfl⟩
    rcases hdb with ⟨y, rfl⟩
    refine ⟨(x, y), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨?_, (Nat.le_div_iff_mul_le hm).mpr (by linarith)⟩,
      ⟨?_, (Nat.le_div_iff_mul_le hm).mpr (by linarith)⟩⟩, ?_⟩
    · by_contra hx0
      have : x = 0 := by omega
      subst this
      omega
    · by_contra hy0
      have : y = 0 := by omega
      subst this
      omega
    · rw [Nat.gcd_mul_left] at hgcd
      exact Nat.mul_left_cancel hm (hgcd.trans (mul_one m).symm)

private lemma gcdPairCount_one_add_one {K : ℕ} (hK : 1 ≤ K) :
    gcdPairCount 1 K + 1 = 2 * Nat.totientPartialSum K := by
  rw [gcdPairCount_def, Nat.totientPartialSum_def]
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter fun ab ↦ Nat.gcd ab.1 ab.2 = 1
  let Sle : Finset (ℕ × ℕ) := S.filter fun ab ↦ ab.1 ≤ ab.2
  let Sgt : Finset (ℕ × ℕ) := S.filter fun ab ↦ ab.2 < ab.1
  let Sge : Finset (ℕ × ℕ) := S.filter fun ab ↦ ab.2 ≤ ab.1
  have hsplit : S.card = Sle.card + Sgt.card := by
    have hnot : S.filter (fun ab ↦ ¬ ab.1 ≤ ab.2) = Sgt := by
      ext ab
      simp only [Finset.mem_filter, not_le, Sgt]
    rw [← hnot]
    exact (Finset.card_filter_add_card_filter_not (s := S) (p := fun ab ↦ ab.1 ≤ ab.2)).symm
  have hswap : Sle.card = Sge.card := by
    refine Finset.card_nbij (fun ab ↦ (ab.2, ab.1)) ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, (Nat.gcd_comm ab.2 ab.1).trans hab.1.2⟩, hab.2⟩
    · intro a _ b _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hab
      refine ⟨(b, a), ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, (Nat.gcd_comm b a).trans hab.1.2⟩, hab.2⟩
  have hSge_eq : Sge = insert (1, 1) Sgt := by
    ext ⟨a, b⟩
    simp only [Sge, Sgt, S, Finset.mem_insert, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨ha1, haK⟩, ⟨hb1, hbK⟩⟩, hgcd⟩, hba⟩
      rcases eq_or_lt_of_le hba with heq | hlt
      · subst heq
        rw [Nat.gcd_self] at hgcd
        exact Or.inl ⟨hgcd, hgcd⟩
      · exact Or.inr ⟨⟨⟨⟨ha1, haK⟩, ⟨hb1, hbK⟩⟩, hgcd⟩, hlt⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨⟨⟨ha1, haK⟩, ⟨hb1, hbK⟩⟩, hgcd⟩, hlt⟩)
      · exact ⟨⟨⟨⟨le_rfl, hK⟩, ⟨le_rfl, hK⟩⟩, rfl⟩, le_rfl⟩
      · exact ⟨⟨⟨⟨ha1, haK⟩, ⟨hb1, hbK⟩⟩, hgcd⟩, hlt.le⟩
  have hnot_mem : (1, 1) ∉ Sgt := by
    simp [Sgt]
  have hSge_card : Sge.card = Sgt.card + 1 := by
    rw [hSge_eq, Finset.card_insert_of_notMem hnot_mem]
  have hfib : Sle.card = ∑ b ∈ Finset.Icc 1 K, b.totient := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ab : ℕ × ℕ ↦ ab.2) (t := Finset.Icc 1 K)
      (fun ab hab ↦ (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hab).1).1).2)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    rcases eq_or_lt_of_le hb.1 with rfl | hb2
    · have hset : Sle.filter (fun ab ↦ ab.2 = 1) = {(1, 1)} := by
        ext ⟨a, c⟩
        simp only [Sle, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨⟨ha1, _⟩, ⟨_, _⟩⟩, _⟩, hac⟩, rfl⟩
          exact ⟨by omega, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨⟨⟨⟨le_rfl, hK⟩, ⟨le_rfl, hK⟩⟩, rfl⟩, le_rfl⟩, rfl⟩
      rw [hset, Finset.card_singleton, Nat.totient_one]
    · rw [Nat.totient_eq_card_coprime]
      refine Finset.card_nbij (fun ab ↦ ab.1) ?_ ?_ ?_
      · intro ab hab
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
        rcases hab with ⟨⟨⟨⟨⟨ha1, _⟩, ⟨_, _⟩⟩, hgcd⟩, hab_le⟩, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have hne : ab.1 ≠ ab.2 := by
            intro heq
            rw [heq, Nat.gcd_self] at hgcd
            omega
          exact lt_of_le_of_ne hab_le hne
        · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
          exact hgcd
      · intro x hx y hy heq
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        exact Prod.ext heq (hx.2.trans hy.2.symm)
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
        refine ⟨(a, b), ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have hgcd : Nat.gcd a b = 1 := by
          rw [Nat.gcd_comm]
          exact Nat.coprime_iff_gcd_eq_one.mp ha.2
        have ha1 : 1 ≤ a := by
          by_contra ha0
          have : a = 0 := by omega
          subst this
          rw [Nat.gcd_zero_left] at hgcd
          omega
        exact ⟨⟨⟨⟨⟨ha1, by omega⟩, ⟨hb.1, hb.2⟩⟩, hgcd⟩, ha.1.le⟩, rfl⟩
  change S.card + 1 = 2 * ∑ b ∈ Finset.Icc 1 K, b.totient
  omega

private lemma tendsto_natDiv_div_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun N : ℕ ↦ ((N / m : ℕ) : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlower : Filter.Tendsto (fun N : ℕ ↦ 1 / (m : ℝ) - (N : ℝ)⁻¹) Filter.atTop
      (nhds (1 / (m : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat)
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlt : (N : ℝ) < ((N / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by
      exact_mod_cast Nat.lt_div_mul_add (a := N) (b := m) (by omega : 0 < m)
    have hlt' : (N : ℝ) < (((N / m : ℕ) : ℝ) + 1) * (m : ℝ) := by linarith
    have h1 : (N : ℝ) / (m : ℝ) - 1 < ((N / m : ℕ) : ℝ) := by
      have hdiv := (div_lt_iff₀ hm_pos).mpr hlt'
      linarith
    have hdiv := div_le_div_of_nonneg_right h1.le hN_pos.le
    have heq : ((N : ℝ) / (m : ℝ) - 1) / (N : ℝ) = 1 / (m : ℝ) - (N : ℝ)⁻¹ := by
      field_simp [hN_pos.ne', hm_pos.ne']
    linarith
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hle : ((N / m : ℕ) : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N m
    have h1 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hle
    have hdiv := div_le_div_of_nonneg_right h1 hN_pos.le
    have heq : (N : ℝ) / (m : ℝ) / (N : ℝ) = 1 / (m : ℝ) := by
      field_simp [hN_pos.ne', hm_pos.ne']
    linarith

private lemma tendsto_gcdPairCount_one_div_sq :
    Filter.Tendsto (fun K : ℕ ↦ (gcdPairCount 1 K : ℝ) / (K : ℝ) ^ 2) Filter.atTop
      (nhds (6 / Real.pi ^ 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := Nat.exists_abs_totientPartialSum_sub_le
  have hlog : Filter.Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / (K : ℝ)) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have herr : Filter.Tendsto
      (fun K : ℕ ↦ 2 * C * (Real.log (K : ℝ) / (K : ℝ)) + ((K : ℝ) ^ 2)⁻¹)
      Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := 2 * C)).mul hlog).add
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
    simpa [inv_pow] using h1
  rw [← sub_zero (6 / Real.pi ^ 2)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.sub herr) (by simpa using tendsto_const_nhds.add herr) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun K hK ↦ ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hcount : (gcdPairCount 1 K : ℝ) = 2 * (Nat.totientPartialSum K : ℝ) - 1 := by
      have hnat := gcdPairCount_one_add_one (by omega : 1 ≤ K)
      have hcast : ((gcdPairCount 1 K + 1 : ℕ) : ℝ) = ((2 * Nat.totientPartialSum K : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hcast
      linarith
    have hbound := abs_le.mp (hC K hK)
    have hsub : (gcdPairCount 1 K : ℝ) / (K : ℝ) ^ 2 - 6 / Real.pi ^ 2 =
        (2 * ((Nat.totientPartialSum K : ℝ) - 3 / Real.pi ^ 2 * (K : ℝ) ^ 2) - 1) /
          (K : ℝ) ^ 2 := by
      rw [hcount]
      field_simp [hK_pos.ne']
      ring
    have hnum : -(2 * C * (K : ℝ) * Real.log (K : ℝ) + 1) ≤
        2 * ((Nat.totientPartialSum K : ℝ) - 3 / Real.pi ^ 2 * (K : ℝ) ^ 2) - 1 := by
      linarith [hbound.1]
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (K : ℝ))
    have heq : -(2 * C * (K : ℝ) * Real.log (K : ℝ) + 1) / (K : ℝ) ^ 2 =
        -(2 * C * (Real.log (K : ℝ) / (K : ℝ)) + ((K : ℝ) ^ 2)⁻¹) := by
      field_simp [hK_pos.ne']
    linarith
  · refine Filter.eventually_atTop.mpr ⟨2, fun K hK ↦ ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hcount : (gcdPairCount 1 K : ℝ) = 2 * (Nat.totientPartialSum K : ℝ) - 1 := by
      have hnat := gcdPairCount_one_add_one (by omega : 1 ≤ K)
      have hcast : ((gcdPairCount 1 K + 1 : ℕ) : ℝ) = ((2 * Nat.totientPartialSum K : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hcast
      linarith
    have hbound := abs_le.mp (hC K hK)
    have hsub : (gcdPairCount 1 K : ℝ) / (K : ℝ) ^ 2 - 6 / Real.pi ^ 2 =
        (2 * ((Nat.totientPartialSum K : ℝ) - 3 / Real.pi ^ 2 * (K : ℝ) ^ 2) - 1) /
          (K : ℝ) ^ 2 := by
      rw [hcount]
      field_simp [hK_pos.ne']
      ring
    have hnum : 2 * ((Nat.totientPartialSum K : ℝ) - 3 / Real.pi ^ 2 * (K : ℝ) ^ 2) - 1 ≤
        2 * C * (K : ℝ) * Real.log (K : ℝ) + 1 := by
      linarith [hbound.2]
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (K : ℝ))
    have heq : (2 * C * (K : ℝ) * Real.log (K : ℝ) + 1) / (K : ℝ) ^ 2 =
        2 * C * (Real.log (K : ℝ) / (K : ℝ)) + ((K : ℝ) ^ 2)⁻¹ := by
      field_simp [hK_pos.ne']
    linarith

/-- Asymptotic probability `lim_{N → ∞} P(0 ≡ a ≡ b mod m) = 1 / m^2` for `(a, b)` drawn
uniformly from `{1, ..., N}^2` (`1 ≤ m`) (Appendix B). -/
theorem tendsto_divPairCount_div_sq {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun N : ℕ ↦ (divPairCount m N : ℝ) / (N : ℝ) ^ 2) Filter.atTop
      (nhds (1 / (m : ℝ) ^ 2)) := by
  have hsq : Filter.Tendsto (fun N : ℕ ↦ (((N / m : ℕ) : ℝ) / (N : ℝ)) ^ 2) Filter.atTop
      (nhds ((1 / (m : ℝ)) ^ 2)) := (tendsto_natDiv_div_atTop hm).pow 2
  have hlim : (1 / (m : ℝ)) ^ 2 = 1 / (m : ℝ) ^ 2 := by ring
  rw [hlim] at hsq
  refine hsq.congr' (Filter.eventually_atTop.mpr ⟨1, fun N _ ↦ ?_⟩)
  dsimp only
  rw [divPairCount_eq hm N, Nat.cast_pow, div_pow]

/-- Asymptotic probability `lim_{N → ∞} P(gcd(a, b) = m) = 6 / (π^2 * m^2)` for `(a, b)` drawn
uniformly from `{1, ..., N}^2` (`1 ≤ m`) (Appendix B, `\cite{gcd_probability}`). -/
theorem tendsto_gcdPairCount_div_sq {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun N : ℕ ↦ (gcdPairCount m N : ℝ) / (N : ℝ) ^ 2) Filter.atTop
      (nhds (6 / (Real.pi ^ 2 * (m : ℝ) ^ 2))) := by
  have hdiv_atTop : Filter.Tendsto (fun N : ℕ ↦ N / m) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨m * K, fun N hN ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hm).mpr (by linarith)
  have h1 : Filter.Tendsto (fun N : ℕ ↦ (gcdPairCount 1 (N / m) : ℝ) / ((N / m : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) :=
    tendsto_gcdPairCount_one_div_sq.comp hdiv_atTop
  have h2 : Filter.Tendsto (fun N : ℕ ↦ (((N / m : ℕ) : ℝ) / (N : ℝ)) ^ 2)
      Filter.atTop (nhds ((1 / (m : ℝ)) ^ 2)) :=
    (tendsto_natDiv_div_atTop hm).pow 2
  have hprod := h1.mul h2
  have hlim : (6 / Real.pi ^ 2) * (1 / (m : ℝ)) ^ 2 = 6 / (Real.pi ^ 2 * (m : ℝ) ^ 2) := by ring
  rw [hlim] at hprod
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨m, fun N hN ↦ ?_⟩)
  have hNm_pos : (0 : ℝ) < ((N / m : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos hN hm
  dsimp only
  rw [gcdPairCount_eq_one hm N]
  field_simp [hNm_pos.ne']

/-- Appendix B `\cite{gcd_probability}` identity: for uniform `(a, b) ∈ {1, ..., N}^2` and
`1 ≤ m`, `ζ(2) * P(gcd(a, b) = m)` converges to `1 / m^2 = lim_{N → ∞} P(0 ≡ a ≡ b mod m)`. -/
theorem tendsto_zeta_mul_gcdPairCount_div_sq {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun N : ℕ ↦ (riemannZeta 2).re * ((gcdPairCount m N : ℝ) / (N : ℝ) ^ 2))
      Filter.atTop (nhds (1 / (m : ℝ) ^ 2)) := by
  have hzeta : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    simp only [riemannZeta_two, Complex.div_ofNat_re]
    have hpi : ((Real.pi : ℂ) ^ 2).re = Real.pi ^ 2 := by norm_cast
    rw [hpi]
  have hmul := (tendsto_const_nhds (x := (riemannZeta 2).re)).mul (tendsto_gcdPairCount_div_sq hm)
  have hlim : (riemannZeta 2).re * (6 / (Real.pi ^ 2 * (m : ℝ) ^ 2)) = 1 / (m : ℝ) ^ 2 := by
    rw [hzeta]
    have hpi0 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hpi0]
  rwa [hlim] at hmul

/-- Target residual cubic collision probability `min (ζ(2) * c_m / c, 1)` from Section 2.1.1 and
Appendix B, written using `(riemannZeta 2).re`. -/
noncomputable def intMultTargetCollisionProb (c_m c : ℕ) : ℝ :=
  min ((riemannZeta 2).re * (c_m : ℝ) / (c : ℝ)) 1

/-- Definitional unfolding of `intMultTargetCollisionProb`. -/
theorem intMultTargetCollisionProb_def (c_m c : ℕ) :
    intMultTargetCollisionProb c_m c = min ((riemannZeta 2).re * (c_m : ℝ) / (c : ℝ)) 1 := rfl

/-- Explicit evaluation `intMultTargetCollisionProb c_m c = min (π^2 / 6 * c_m / c, 1)` via Euler's
identity `ζ(2) = π^2 / 6`. -/
theorem intMultTargetCollisionProb_eq_pi_sq_div_six (c_m c : ℕ) :
    intMultTargetCollisionProb c_m c = min (Real.pi ^ 2 / 6 * (c_m : ℝ) / (c : ℝ)) 1 := by
  simp only [intMultTargetCollisionProb_def, riemannZeta_two, Complex.div_ofNat_re]
  have hpi : ((Real.pi : ℂ) ^ 2).re = Real.pi ^ 2 := by
    norm_cast
  rw [hpi]

/-- When `2 ≤ m` and `1 / m^2 ≤ (riemannZeta 2).re * c_m / c`, the target collision probability
`intMultTargetCollisionProb c_m c` admits a unique parameter `p ∈ [1 / m, 1]` for the repaired
residual distribution `repairedResidualPMF`, which globally maximizes base-2 Shannon entropy at
that cubic collision level. -/
theorem existsUnique_intMult_residual_param {m c_m c : ℕ} (hm : 2 ≤ m)
    (hlow : 1 / (m : ℝ) ^ 2 ≤ (riemannZeta 2).re * (c_m : ℝ) / (c : ℝ)) :
    ∃! p, p ∈ Set.Icc (1 / (m : ℝ)) 1 ∧
      p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2 = intMultTargetCollisionProb c_m c :=
  existsUnique_repairedResidual_root hm (le_min hlow (by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    exact div_le_one_of_le₀ hm1 (by positivity))) (min_le_right _ _)

/-- Combined relative bit-cost estimate `Ĥ_{IntMult(m)} - Ĥ_Classic =
(Ĥ[Q_m] - Ĥ_Classic) + Ĥ[R_m]` from Section 2.1.1 evaluated at the repaired worst-case residual
distribution `repairedResidualPMF m hm p hp0 hp1`. -/
noncomputable def intMultRelativeBitCost (nInfreq m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  intMultQuotBitCostDiff nInfreq m +
    pmfEntropyBase 2 (repairedResidualPMF m hm p hp0 hp1)

/-- Definitional unfolding of `intMultRelativeBitCost`. -/
theorem intMultRelativeBitCost_def (nInfreq m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    intMultRelativeBitCost nInfreq m hm p hp0 hp1 =
      intMultQuotBitCostDiff nInfreq m +
        pmfEntropyBase 2 (repairedResidualPMF m hm p hp0 hp1) := rfl

/-- Closed-form expression for `intMultRelativeBitCost` in base-2 logarithms:
`-nInfreq * log₂(m) - p * log₂(p) - (1 - p) * log₂((1 - p) / (m - 1))`. -/
theorem intMultRelativeBitCost_eq (nInfreq m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    intMultRelativeBitCost nInfreq m hm p hp0 hp1 =
      -(nInfreq : ℝ) * Real.logb 2 m - p * Real.logb 2 p -
        (1 - p) * Real.logb 2 ((1 - p) / ((m : ℝ) - 1)) := by
  rw [intMultRelativeBitCost_def, intMultQuotBitCostDiff_def,
    pmfEntropyBase_repairedResidualPMF_eq_logb]
  ring

end Papers.arxiv_2502_06112
