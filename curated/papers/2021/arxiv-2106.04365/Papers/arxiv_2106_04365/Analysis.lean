module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabuzima Nayak, Ripon Patgiri, "RobustBF: A
   High Accuracy and Memory Efficient 2D Bloom Filter", arXiv:2106.04365,
   https://arxiv.org/abs/2106.04365. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_04365.Defs
public import Papers.arxiv_2106_04365.FilterOps
public import Papers.arxiv_2106_04365.PrimeDimensions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RobustBF: Probabilistic False-Positive Analysis and Optimal Parameter Derivations

Formalization of Section 4 (`main.tex:749-780`, Equations (7), (8), (10), and (11)) of
Sabuzima Nayak and Ripon Patgiri, *RobustBF: A High Accuracy and Memory Efficient 2D Bloom Filter*
(`arXiv:2106.04365`), together with exact finite-space probability proofs, a bridge to
`Cslib.DataStructure.ApproximateMembership.spec` for the 2D Bloom filter with pairwise coprime
dimensions, and formalization-note disproofs of the literal Eq. (8) exponent omission and the
bit-independence equality for `k ≥ 2`.

## Main definitions

* `Papers.arxiv_2106_04365.bloomFPPEvent`, `bloomFPP`: exact finite-space false-positive
  event and probability for `n` inserted items and `k` independent uniform hash probes in `Fin m`.
* `Papers.arxiv_2106_04365.twoDBloomTranscriptDist`: transcript distribution induced by
  sampling uniform random hash functions into `Fin (X * Y * β)`.
* `Papers.arxiv_2106_04365.approxFPPReal`, `optimalHashCount`, `optimalMemoryBits`:
  continuous Poisson FPP `(1 - exp(-(k*n/m)))^k`, optimal hash count `k = (m/n) * log 2`, and
  memory formula `m = -(n * log ε) / (log 2)^2` (`main.tex:769-778`).

## Main results

* `Papers.arxiv_2106_04365.prob_bit_unset_single`, `prob_bit_unset_after_probes`,
  `prob_bit_set_after_probes`: exact single-bit probability `1 - (1 - 1/m)^(n*k)` (Eq. (7),
  `main.tex:754-766`).
* `Papers.arxiv_2106_04365.bloomFPP_eq_avg_pow`, `bloomFPP_one`, `indepFPP_le_bloomFPP`,
  `bloomFPP_two_one_two_gt`, `bloomFPP_le_min_pow`: exact expectation formula, `k = 1` closed
  form, Jensen lower bound (with strict inequality witness `5/8 > 9/16` at `m = 2, n = 1, k = 2`),
  and combinatorial upper bound.
* `Papers.arxiv_2106_04365.twoDBloomFilter_falsePositive_prob_eq`,
  `twoDBloomFilter_satisfies_spec_one`, `twoDBloomFilter_satisfies_spec`: exact CRT reduction of
  2DBF query FPP to `bloomFPP` and full `Cslib.DataStructure.ApproximateMembership.spec` contract
  on insert/query operation sequences.
* `Papers.arxiv_2106_04365.approxFPP_le_indepFPP`, `tendsto_indepFPP_eq8_repaired`,
  `eq8_literal_lhs_gt_rhs`, `eq8_literal_limit_ne_rhs`: exponential bound, repaired Eq. (8)
  limit, and disproof of the literal Eq. (8) missing outer `^k` (`main.tex:768-770`).
* `Papers.arxiv_2106_04365.optimalHashCount_minimizes_approxFPP`, `eq10_approxFPP_at_optimal`,
  `eq11_log_iff`, `eq11_memory_iff`, `optimalHashCount_half_memory`: unique optimality of
  `k = (m/n) * log 2`, Equations (10)–(11) (`main.tex:771-780, 799`), and half-memory scaling.
* `Papers.arxiv_2106_04365.robustBF_intended_domain_witness`: unconditional non-degenerate
  joint-hypothesis witness on `X = 59, Y = 47, β = 61 ≤ 64`.
-/

public section

namespace Papers.arxiv_2106_04365

open Cslib.DataStructure
open Cslib.DataStructure.ApproximateMembership
open Cslib.Probability.PMF
open scoped ENNReal

/-! ## Helper Lemma for `PMF.map` Event Probabilities -/

private theorem toOuterMeasure_map_eq {α β : Type*} (p : PMF α) (f : α → β) (E : Set β) :
    (p.map f).toOuterMeasure E = p.toOuterMeasure (f ⁻¹' E) := by
  rw [PMF.map, PMF.toOuterMeasure_bind_apply, toOuterMeasure_eq_tsum_mul_indicator]
  refine tsum_congr (fun a ↦ ?_)
  simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply]
  rfl

/-! ## Section 4: Single-Bit Probabilities (Equation (7), `main.tex:754-766`) -/

/-- Exact probability that a single uniform hash probe in `Fin m` misses a fixed bit `b` is
`1 - 1 / m` (`main.tex:754`). -/
theorem prob_bit_unset_single (m : ℕ) [NeZero m] (b : Fin m) :
    ((uniformOfFintype (Fin m)).toOuterMeasure {x : Fin m | x ≠ b}).toReal =
      1 - 1 / (m : ℝ) := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hfilter :
      Finset.univ.filter (fun x : Fin m ↦ x ∈ ({y : Fin m | y ≠ b} : Set (Fin m))) =
        Finset.univ.erase b := by
    ext x
    simp [Finset.mem_erase]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  have hm : 1 ≤ m := NeZero.one_le
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Nat.cast_sub hm, Nat.cast_one]
  field_simp [hmR]

/-- Exact cardinality of functions `Fin t → Fin m` avoiding a fixed bit `b : Fin m`. -/
private theorem card_avoid_bit (m t : ℕ) (b : Fin m) :
    (Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ i : Fin t, f i ≠ b)).card = (m - 1) ^ t := by
  have hfilter :
      Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ i : Fin t, f i ≠ b) =
        Fintype.piFinset (fun _ : Fin t ↦ Finset.univ.erase b) := by
    ext f
    simp [Fintype.mem_piFinset, Finset.mem_erase]
  rw [hfilter, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]

/-- Exact probability that a fixed bit `b : Fin m` remains unset after `t` independent uniform
hash probes is `(1 - 1 / m)^t` (`main.tex:754`, taking `t = n * k`). -/
theorem prob_bit_unset_after_probes (m t : ℕ) [NeZero m] (b : Fin m) :
    ((uniformOfFintype (Fin t → Fin m)).toOuterMeasure
      {f : Fin t → Fin m | ∀ i : Fin t, f i ≠ b}).toReal = (1 - 1 / (m : ℝ)) ^ t := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  rw [card_avoid_bit m t b, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hm : 1 ≤ m := NeZero.one_le
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Nat.cast_pow, Nat.cast_pow, ← div_pow, Nat.cast_sub hm, Nat.cast_one]
  congr 1
  field_simp [hmR]

/-- **Equation (7) (`main.tex:764-766`)**: exact probability that a fixed bit `b : Fin m` is set
to `1` after `n` items are inserted using `k` independent uniform hash functions is
`1 - (1 - 1 / m)^(n * k)`. -/
theorem prob_bit_set_after_probes (m n k : ℕ) [NeZero m] (b : Fin m) :
    ((uniformOfFintype (Fin (n * k) → Fin m)).toOuterMeasure
      {f : Fin (n * k) → Fin m | ∃ i : Fin (n * k), f i = b}).toReal =
      1 - (1 - 1 / (m : ℝ)) ^ (n * k) := by
  have hcomp :
      ({f : Fin (n * k) → Fin m | ∃ i : Fin (n * k), f i = b})ᶜ =
        {f : Fin (n * k) → Fin m | ∀ i : Fin (n * k), f i ≠ b} := by
    ext f
    simp
  have hadd := toOuterMeasure_toReal_add_compl
    (uniformOfFintype (Fin (n * k) → Fin m))
    {f : Fin (n * k) → Fin m | ∃ i : Fin (n * k), f i = b}
  rw [hcomp, prob_bit_unset_after_probes m (n * k) b] at hadd
  linarith

/-! ## Exact Bloom Filter FPP, Jensen Inequality, and Combinatorial Bounds -/

/-- Event that all `k` query probes `p.2` hit bit positions covered by the `n * k` insertion
probes `p.1`. -/
def bloomFPPEvent (m n k : ℕ) : Set ((Fin (n * k) → Fin m) × (Fin k → Fin m)) :=
  {p | ∀ r : Fin k, ∃ t : Fin (n * k), p.1 t = p.2 r}

/-- Exact false-positive probability for an absent query under `n * k` uniform insertion probes
and `k` independent uniform query probes in `Fin m`. -/
noncomputable def bloomFPP (m n k : ℕ) [NeZero m] : ℝ :=
  ((uniformOfFintype ((Fin (n * k) → Fin m) × (Fin k → Fin m))).toOuterMeasure
    (bloomFPPEvent m n k)).toReal

/-- Exact expectation formula: `bloomFPP m n k = E[(|Im(f)| / m)^k]` averaged uniformly over all
`f : Fin (n * k) → Fin m`. -/
theorem bloomFPP_eq_avg_pow (m n k : ℕ) [NeZero m] :
    bloomFPP m n k =
      (∑ f : Fin (n * k) → Fin m, (((Finset.univ.image f).card : ℝ) / (m : ℝ)) ^ k) /
        (Fintype.card (Fin (n * k) → Fin m) : ℝ) := by
  classical
  unfold bloomFPP
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcard :
      (Finset.univ.filter (fun p : (Fin (n * k) → Fin m) × (Fin k → Fin m) ↦
        p ∈ bloomFPPEvent m n k)).card =
        ∑ f : Fin (n * k) → Fin m, (Finset.univ.image f).card ^ k := by
    let pairEmb : (f : Fin (n * k) → Fin m) →
        (Fin k → Fin m) ↪ ((Fin (n * k) → Fin m) × (Fin k → Fin m)) :=
      fun f ↦ ⟨fun g ↦ (f, g), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hsplit :
        Finset.univ.filter (fun p : (Fin (n * k) → Fin m) × (Fin k → Fin m) ↦
          p ∈ bloomFPPEvent m n k) =
          Finset.univ.biUnion (fun f : Fin (n * k) → Fin m ↦
            (Fintype.piFinset (fun _ : Fin k ↦ Finset.univ.image f)).map (pairEmb f)) := by
      ext ⟨f, g⟩
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, bloomFPPEvent, Set.mem_ofPred_eq,
        Finset.mem_biUnion, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_image]
      constructor
      · intro h
        exact ⟨f, g, h, rfl⟩
      · rintro ⟨f', g', hg', heq⟩
        have hfg : f' = f ∧ g' = g := Prod.mk.inj heq
        rcases hfg with ⟨rfl, rfl⟩
        exact hg'
    rw [hsplit, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun f _ ↦ ?_)
      rw [Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · intro f₁ _ f₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨f, g⟩ hf₁ hf₂
      simp only [Finset.mem_map] at hf₁ hf₂
      rcases hf₁ with ⟨_, _, h1⟩
      rcases hf₂ with ⟨_, _, h2⟩
      exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  rw [hcard, Fintype.card_prod, Nat.cast_mul, Nat.cast_sum]
  have hcard_g : (Fintype.card (Fin k → Fin m) : ℝ) = (m : ℝ) ^ k := by
    simp
  rw [hcard_g]
  have hsum :
      ∑ f : Fin (n * k) → Fin m, (((Finset.univ.image f).card : ℝ) / (m : ℝ)) ^ k =
        (∑ f : Fin (n * k) → Fin m, (((Finset.univ.image f).card ^ k : ℕ) : ℝ)) / (m : ℝ) ^ k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun f _ ↦ ?_)
    rw [div_pow, Nat.cast_pow]
  rw [hsum, div_div, mul_comm ((m : ℝ) ^ k)]

/-- Average fraction of set bits across `f : Fin (n * k) → Fin m` equals
`1 - (1 - 1 / m)^(n * k)` (linearity of expectation applied to Equation (7)). -/
theorem avg_set_bit_fraction_eq (m n k : ℕ) [NeZero m] :
    (∑ f : Fin (n * k) → Fin m, ((Finset.univ.image f).card : ℝ) / (m : ℝ)) /
        (Fintype.card (Fin (n * k) → Fin m) : ℝ) =
      1 - (1 - 1 / (m : ℝ)) ^ (n * k) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (n * k) → Fin m) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hswap :
      ∑ f : Fin (n * k) → Fin m, ((Finset.univ.image f).card : ℝ) =
        ∑ b : Fin m,
          ((Finset.univ.filter (fun f : Fin (n * k) → Fin m ↦ ∃ t, f t = b)).card : ℝ) := by
    have hnat :
        ∑ f : Fin (n * k) → Fin m, (Finset.univ.image f).card =
          ∑ b : Fin m,
            (Finset.univ.filter (fun f : Fin (n * k) → Fin m ↦ ∃ t, f t = b)).card := by
      calc
        ∑ f : Fin (n * k) → Fin m, (Finset.univ.image f).card
            = ∑ f : Fin (n * k) → Fin m,
                ∑ b : Fin m, if ∃ t : Fin (n * k), f t = b then 1 else 0 := by
              refine Finset.sum_congr rfl (fun f _ ↦ ?_)
              have himg :
                  Finset.univ.image f =
                    Finset.univ.filter (fun b : Fin m ↦ ∃ t : Fin (n * k), f t = b) := by
                ext b
                simp
              rw [himg, Finset.card_filter]
        _ = ∑ b : Fin m,
              ∑ f : Fin (n * k) → Fin m, if ∃ t : Fin (n * k), f t = b then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ b : Fin m,
              (Finset.univ.filter (fun f : Fin (n * k) → Fin m ↦ ∃ t, f t = b)).card := by
            refine Finset.sum_congr rfl (fun b _ ↦ ?_)
            rw [Finset.card_filter]
    exact_mod_cast hnat
  have hterm : ∀ b : Fin m,
      ((Finset.univ.filter (fun f : Fin (n * k) → Fin m ↦ ∃ t, f t = b)).card : ℝ) /
          (Fintype.card (Fin (n * k) → Fin m) : ℝ) =
        1 - (1 - 1 / (m : ℝ)) ^ (n * k) := by
    intro b
    have h := prob_bit_set_after_probes m n k b
    rw [toOuterMeasure_uniformOfFintype_toReal] at h
    exact h
  calc
    (∑ f : Fin (n * k) → Fin m, ((Finset.univ.image f).card : ℝ) / (m : ℝ)) /
        (Fintype.card (Fin (n * k) → Fin m) : ℝ)
        = (∑ f : Fin (n * k) → Fin m, ((Finset.univ.image f).card : ℝ)) /
            ((m : ℝ) * (Fintype.card (Fin (n * k) → Fin m) : ℝ)) := by
          rw [← Finset.sum_div, div_div]
    _ = (∑ b : Fin m,
          ((Finset.univ.filter (fun f : Fin (n * k) → Fin m ↦ ∃ t, f t = b)).card : ℝ) /
            (Fintype.card (Fin (n * k) → Fin m) : ℝ)) / (m : ℝ) := by
          rw [hswap, ← Finset.sum_div, div_div, mul_comm (m : ℝ)]
    _ = (∑ _b : Fin m, (1 - (1 - 1 / (m : ℝ)) ^ (n * k))) / (m : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl (fun b _ ↦ hterm b)
    _ = 1 - (1 - 1 / (m : ℝ)) ^ (n * k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hm_pos]

/-- Exact closed form for `k = 1`: `bloomFPP m n 1 = 1 - (1 - 1 / m)^n`. -/
theorem bloomFPP_one (m n : ℕ) [NeZero m] :
    bloomFPP m n 1 = 1 - (1 - 1 / (m : ℝ)) ^ n := by
  rw [bloomFPP_eq_avg_pow]
  simpa using avg_set_bit_fraction_eq m n 1

/-- **Jensen lower bound**: the true Bloom-filter false-positive probability is always at least
the standard bit-independence formula `(1 - (1 - 1 / m)^(n * k))^k`. -/
theorem indepFPP_le_bloomFPP (m n k : ℕ) [NeZero m] :
    (1 - (1 - 1 / (m : ℝ)) ^ (n * k)) ^ k ≤ bloomFPP m n k := by
  rw [bloomFPP_eq_avg_pow, ← avg_set_bit_fraction_eq m n k]
  set N : ℝ := (Fintype.card (Fin (n * k) → Fin m) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ k) := convexOn_pow k
  have hw0 : ∀ f ∈ (Finset.univ : Finset (Fin (n * k) → Fin m)), 0 ≤ N⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr (le_of_lt hN_pos)
  have hw1 : ∑ _f ∈ (Finset.univ : Finset (Fin (n * k) → Fin m)), N⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hN_pos)
  have hmem : ∀ f ∈ (Finset.univ : Finset (Fin (n * k) → Fin m)),
      ((Finset.univ.image f).card : ℝ) / (m : ℝ) ∈ Set.Ici (0 : ℝ) :=
    fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hjensen := hconv.map_sum_le hw0 hw1 hmem
  simp only [smul_eq_mul] at hjensen
  have hlhs :
      ∑ f : Fin (n * k) → Fin m, N⁻¹ * (((Finset.univ.image f).card : ℝ) / (m : ℝ)) =
        (∑ f : Fin (n * k) → Fin m, ((Finset.univ.image f).card : ℝ) / (m : ℝ)) / N := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  have hrhs :
      ∑ f : Fin (n * k) → Fin m, N⁻¹ * (((Finset.univ.image f).card : ℝ) / (m : ℝ)) ^ k =
        (∑ f : Fin (n * k) → Fin m, (((Finset.univ.image f).card : ℝ) / (m : ℝ)) ^ k) / N := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [hlhs, hrhs] at hjensen
  exact hjensen

/-- **Concrete strict inequality witness (Bose et al., 2008)**: at `m = 2, n = 1, k = 2`, the true
Bloom-filter FPP equals `5 / 8`, strictly exceeding the bit-independence formula `9 / 16`. -/
theorem bloomFPP_two_one_two_gt :
    bloomFPP 2 1 2 = 5 / 8 ∧
      (1 - (1 - 1 / (2 : ℝ)) ^ (1 * 2)) ^ 2 = 9 / 16 ∧
      (1 - (1 - 1 / (2 : ℝ)) ^ (1 * 2)) ^ 2 < bloomFPP 2 1 2 := by
  have hsum_nat :
      ∑ f : Fin (1 * 2) → Fin 2, (Finset.univ.image f).card ^ 2 = 10 := by
    decide
  have hval : bloomFPP 2 1 2 = 5 / 8 := by
    rw [bloomFPP_eq_avg_pow]
    have hcard : (Fintype.card (Fin (1 * 2) → Fin 2) : ℝ) = 4 := by
      norm_num [Fintype.card_fun]
    have hsumR :
        ∑ f : Fin (1 * 2) → Fin 2, (((Finset.univ.image f).card : ℝ) / (2 : ℝ)) ^ 2 =
          (∑ f : Fin (1 * 2) → Fin 2, ((Finset.univ.image f).card ^ 2 : ℕ) : ℝ) / 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun f _ ↦ ?_)
      rw [div_pow, Nat.cast_pow]
      norm_num
    rw [hcard]
    simp only [Nat.cast_ofNat]
    rw [hsumR, ← Nat.cast_sum, hsum_nat]
    norm_num
  have hindep : (1 - (1 - 1 / (2 : ℝ)) ^ (1 * 2)) ^ 2 = 9 / 16 := by norm_num
  exact ⟨hval, hindep, by linarith⟩

/-- Combinatorial upper bound on the exact Bloom-filter FPP:
`bloomFPP m n k ≤ (min m (n * k) / m)^k`. -/
theorem bloomFPP_le_min_pow (m n k : ℕ) [NeZero m] :
    bloomFPP m n k ≤ ((min m (n * k) : ℝ) / (m : ℝ)) ^ k := by
  rw [bloomFPP_eq_avg_pow]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin (n * k) → Fin m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hN_pos]
  calc
    ∑ f : Fin (n * k) → Fin m, (((Finset.univ.image f).card : ℝ) / (m : ℝ)) ^ k
        ≤ ∑ _f : Fin (n * k) → Fin m, ((min m (n * k) : ℝ) / (m : ℝ)) ^ k := by
          refine Finset.sum_le_sum (fun f _ ↦ ?_)
          have hcard_le : (Finset.univ.image f).card ≤ min m (n * k) := by
            refine le_min ?_ ?_
            · exact (Finset.card_le_univ _).trans (by simp)
            · exact Finset.card_image_le.trans (by simp)
          have hleR : ((Finset.univ.image f).card : ℝ) ≤ (min m (n * k) : ℝ) := by
            exact_mod_cast hcard_le
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hleR (le_of_lt hm_pos)) k
    _ = ((min m (n * k) : ℝ) / (m : ℝ)) ^ k * (Fintype.card (Fin (n * k) → Fin m) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- `bloomFPP m n k` is always nonnegative. -/
theorem bloomFPP_nonneg (m n k : ℕ) [NeZero m] : 0 ≤ bloomFPP m n k :=
  ENNReal.toReal_nonneg

/-- `bloomFPP m n k` is always at most `1`. -/
theorem bloomFPP_le_one (m n k : ℕ) [NeZero m] : bloomFPP m n k ≤ 1 := by
  unfold bloomFPP
  have hle :
      (uniformOfFintype ((Fin (n * k) → Fin m) × (Fin k → Fin m))).toOuterMeasure
        (bloomFPPEvent m n k) ≤ 1 := toOuterMeasure_le_one _ _
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-! ## `Cslib.DataStructure.ApproximateMembership.spec` for 2D Bloom Filter -/

/-- Transcript distribution of `TwoDBloomFilter` under uniform random hash functions into
`Fin (X * Y * β)`. -/
noncomputable def twoDBloomTranscriptDist {U X Y w k : ℕ} (β : ℕ)
    [NeZero X] [NeZero Y] [NeZero β] (ops : List (Op U)) : PMF (List (Label U)) :=
  (uniformOfFintype (Fin k → Fin U → Fin (X * Y * β))).map
    (fun h ↦ (TwoDBloomFilter.execOps (w := w) β
      (NeZero.pos X) (NeZero.pos Y) (NeZero.pos β) (fun r u ↦ (h r u).val) ops).2)

/-- **Exact CRT reduction of 2DBF query FPP**: when `(X, Y, β)` are pairwise coprime and `β ≤ w`,
the false-positive probability at any absent query step `idx` in an insert/query sequence equals
`bloomFPP (X * Y * β) (activeSetBefore ops idx).card k`. -/
theorem twoDBloomFilter_falsePositive_prob_eq {U X Y w β k : ℕ}
    [NeZero X] [NeZero Y] [NeZero β] (hβw : β ≤ w)
    (hXY : Nat.Coprime X Y) (hXβ : Nat.Coprime X β) (hYβ : Nat.Coprime Y β)
    {ops : List (Op U)} (hiq : TwoDBloomFilter.IsInsertQueryOnly ops)
    {idx : ℕ} {u : Fin U} (hq : ops[idx]? = some (.query u))
    (hu : u ∉ activeSetBefore ops idx) :
    ((twoDBloomTranscriptDist (w := w) (X := X) (Y := Y) (k := k) β ops).toOuterMeasure
      {tr | FalsePositiveAt tr idx u}).toReal =
      bloomFPP (X * Y * β) (activeSetBefore ops idx).card k := by
  classical
  set m := X * Y * β
  set S := activeSetBefore ops idx
  set s := S.card
  have hX := NeZero.pos X
  have hY := NeZero.pos Y
  have hβ := NeZero.pos β
  have hbij := (hashAddressMod_bijective_iff X Y β hX hY hβ).mpr ⟨hXY, hXβ, hYβ⟩
  unfold twoDBloomTranscriptDist
  rw [toOuterMeasure_map_eq]
  have hevent_eq :
      ((fun h : Fin k → Fin U → Fin m ↦
        (TwoDBloomFilter.execOps (w := w) β hX hY hβ (fun r v ↦ (h r v).val) ops).2) ⁻¹'
        {tr | FalsePositiveAt tr idx u}) =
        {h : Fin k → Fin U → Fin m | ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [TwoDBloomFilter.falsePositiveAt_execOps_iff hX hY hβ hβw _ hiq hq]
    constructor
    · intro hh r
      rcases hh r with ⟨x, hx, r', hr'⟩
      rw [← hashAddressMod_eq, ← hashAddressMod_eq] at hr'
      exact ⟨x, hx, r', hbij.1 hr'⟩
    · intro hh r
      rcases hh r with ⟨x, hx, r', hr'⟩
      exact ⟨x, hx, r', by rw [hr']⟩
  rw [hevent_eq]
  -- Build an embedding `(Fin (s * k) ⊕ Fin k) ↪ (Fin k × Fin U)` selecting the `s * k` active
  -- hashes and the `k` query hashes of `u ∉ S`.
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : (Fin (s * k) ⊕ Fin k) ↪ (Fin k × Fin U) :=
    ⟨fun z ↦ match z with
      | Sum.inl t =>
        let p := finProdFinEquiv.symm t
        (p.2, (eS p.1).val)
      | Sum.inr r => (r, u),
    by
      intro z₁ z₂ hz
      cases z₁ with
      | inl t₁ =>
        cases z₂ with
        | inl t₂ =>
          simp only [Prod.mk.injEq] at hz
          have h1 : (finProdFinEquiv.symm t₁).1 = (finProdFinEquiv.symm t₂).1 :=
            eS.injective (Subtype.ext hz.2)
          have hpair : finProdFinEquiv.symm t₁ = finProdFinEquiv.symm t₂ :=
            Prod.ext h1 hz.1
          exact congrArg Sum.inl (finProdFinEquiv.symm.injective hpair)
        | inr r₂ =>
          simp only [Prod.mk.injEq] at hz
          exact absurd (hz.2 ▸ (eS (finProdFinEquiv.symm t₁).1).2) hu
      | inr r₁ =>
        cases z₂ with
        | inl t₂ =>
          simp only [Prod.mk.injEq] at hz
          exact absurd (hz.2.symm ▸ (eS (finProdFinEquiv.symm t₂).1).2) hu
        | inr r₂ =>
          simp only [Prod.mk.injEq] at hz
          exact congrArg Sum.inr hz.1⟩
  let proj : (Fin k → Fin U → Fin m) → (Fin (s * k) → Fin m) × (Fin k → Fin m) :=
    fun h ↦ (fun t ↦ h (emb (Sum.inl t)).1 (emb (Sum.inl t)).2,
      fun r ↦ h (emb (Sum.inr r)).1 (emb (Sum.inr r)).2)
  have hproj_dist :
      (uniformOfFintype (Fin k → Fin U → Fin m)).map proj =
        uniformOfFintype ((Fin (s * k) → Fin m) × (Fin k → Fin m)) := by
    let eCur : (Fin k → Fin U → Fin m) ≃ ((Fin k × Fin U) → Fin m) :=
      (Equiv.curry (Fin k) (Fin U) (Fin m)).symm
    let eSum : ((Fin (s * k) ⊕ Fin k) → Fin m) ≃ ((Fin (s * k) → Fin m) × (Fin k → Fin m)) :=
      Equiv.sumArrowEquivProdArrow (Fin (s * k)) (Fin k) (Fin m)
    have hcomp : proj = fun h ↦ eSum (fun z ↦ eCur h (emb z)) := by
      funext h
      ext t <;> rfl
    rw [hcomp]
    have hstep1 :
        (uniformOfFintype (Fin k → Fin U → Fin m)).map eCur =
          uniformOfFintype ((Fin k × Fin U) → Fin m) := by
      change (uniformOfFintype _).bind (fun a ↦ PMF.pure (eCur a)) = _
      rw [uniformOfFintype_bind_bijective eCur.bijective (k := PMF.pure) (fun _ ↦ rfl)]
      simp [PMF.bind_pure]
    have hstep2 :
        (uniformOfFintype ((Fin k × Fin U) → Fin m)).map (fun f z ↦ f (emb z)) =
          uniformOfFintype ((Fin (s * k) ⊕ Fin k) → Fin m) :=
      uniformOfFintype_pi_map_comp_embedding emb
    have hstep3 :
        (uniformOfFintype ((Fin (s * k) ⊕ Fin k) → Fin m)).map eSum =
          uniformOfFintype ((Fin (s * k) → Fin m) × (Fin k → Fin m)) := by
      change (uniformOfFintype _).bind (fun a ↦ PMF.pure (eSum a)) = _
      rw [uniformOfFintype_bind_bijective eSum.bijective (k := PMF.pure) (fun _ ↦ rfl)]
      simp [PMF.bind_pure]
    calc
      (uniformOfFintype (Fin k → Fin U → Fin m)).map (fun h ↦ eSum (fun z ↦ eCur h (emb z)))
          = (((uniformOfFintype (Fin k → Fin U → Fin m)).map eCur).map
              (fun f z ↦ f (emb z))).map eSum := by
            simp [PMF.map_comp, Function.comp_def]
      _ = uniformOfFintype ((Fin (s * k) → Fin m) × (Fin k → Fin m)) := by
            rw [hstep1, hstep2, hstep3]
  have hpre :
      proj ⁻¹' bloomFPPEvent m s k =
        {h : Fin k → Fin U → Fin m | ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u} := by
    ext h
    simp only [Set.mem_preimage, bloomFPPEvent, Set.mem_ofPred_eq, proj, emb]
    constructor
    · intro hh r
      rcases hh r with ⟨t, ht⟩
      exact ⟨(eS (finProdFinEquiv.symm t).1).val, (eS (finProdFinEquiv.symm t).1).2,
        (finProdFinEquiv.symm t).2, ht⟩
    · intro hh r
      rcases hh r with ⟨x, hx, r', hr'⟩
      refine ⟨finProdFinEquiv (eS.symm ⟨x, hx⟩, r'), ?_⟩
      change h (finProdFinEquiv.symm (finProdFinEquiv (eS.symm ⟨x, hx⟩, r'))).2
        (eS (finProdFinEquiv.symm (finProdFinEquiv (eS.symm ⟨x, hx⟩, r'))).1).val = h r u
      rw [finProdFinEquiv.symm_apply_apply]
      simpa using hr'
  unfold bloomFPP
  rw [← hproj_dist, toOuterMeasure_map_eq, hpre]

/-- **Approximate-membership contract (`k = 1`, exact FPP)**: with pairwise coprime `(X, Y, β)`
and `β ≤ w`, the single-hash 2D Bloom filter satisfies
`Cslib.DataStructure.ApproximateMembership.spec U n (ENNReal.ofReal (1 - (1 - 1 / (X*Y*β))^n))`
on every valid insert/query operation sequence. -/
theorem twoDBloomFilter_satisfies_spec_one {U X Y w β n : ℕ}
    [NeZero X] [NeZero Y] [NeZero β] (hβw : β ≤ w)
    (hXY : Nat.Coprime X Y) (hXβ : Nat.Coprime X β) (hYβ : Nat.Coprime Y β)
    {ops : List (Op U)} (hv : ValidOpSeq n ops)
    (hiq : TwoDBloomFilter.IsInsertQueryOnly ops) :
    (spec U n (ENNReal.ofReal (1 - (1 - 1 / ((X * Y * β : ℕ) : ℝ)) ^ n))).Contract ops
      (twoDBloomTranscriptDist (w := w) (X := X) (Y := Y) (k := 1) β ops) := by
  constructor
  · intro tr htr
    simp only [twoDBloomTranscriptDist, PMF.mem_support_map_iff] at htr
    rcases htr with ⟨h, _, rfl⟩
    exact ⟨TwoDBloomFilter.transcriptMatches_execOps β _ _ _ _ ops,
      TwoDBloomFilter.noFalseNegatives_execOps_of_insertQueryOnly _ _ _ hβw _ hiq⟩
  · intro idx _hidx u hq hu
    set μ := twoDBloomTranscriptDist (w := w) (X := X) (Y := Y) (k := 1) β ops
    have hne_top : μ.toOuterMeasure {tr | FalsePositiveAt tr idx u} ≠ ⊤ :=
      toOuterMeasure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hne_top]
    apply ENNReal.ofReal_le_ofReal
    rw [twoDBloomFilter_falsePositive_prob_eq hβw hXY hXβ hYβ hiq hq hu, bloomFPP_one]
    have hcard : (activeSetBefore ops idx).card ≤ n := card_activeSetBefore_le hv idx
    have hm_pos : (0 : ℝ) < ((X * Y * β : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (NeZero.pos (X * Y * β))
    have h1_nonneg : 0 ≤ 1 - 1 / ((X * Y * β : ℕ) : ℝ) := by
      have : 1 / ((X * Y * β : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hm_pos]
        exact_mod_cast (NeZero.one_le (n := X * Y * β))
      linarith
    have h1_le : 1 - 1 / ((X * Y * β : ℕ) : ℝ) ≤ 1 := by
      have : (0 : ℝ) < 1 / ((X * Y * β : ℕ) : ℝ) := one_div_pos.mpr hm_pos
      linarith
    have hpow :
        (1 - 1 / ((X * Y * β : ℕ) : ℝ)) ^ n ≤
          (1 - 1 / ((X * Y * β : ℕ) : ℝ)) ^ (activeSetBefore ops idx).card :=
      pow_le_pow_of_le_one h1_nonneg h1_le hcard
    linarith

/-- **Approximate-membership contract (general `k`)**: with pairwise coprime `(X, Y, β)` and
`β ≤ w`, the `k`-hash 2D Bloom filter satisfies
`Cslib.DataStructure.ApproximateMembership.spec U n` with FPP bound
`((min (X * Y * β) (n * k)) / (X * Y * β))^k` on every valid insert/query sequence. -/
theorem twoDBloomFilter_satisfies_spec {U X Y w β n k : ℕ}
    [NeZero X] [NeZero Y] [NeZero β] (hβw : β ≤ w)
    (hXY : Nat.Coprime X Y) (hXβ : Nat.Coprime X β) (hYβ : Nat.Coprime Y β)
    {ops : List (Op U)} (hv : ValidOpSeq n ops)
    (hiq : TwoDBloomFilter.IsInsertQueryOnly ops) :
    (spec U n
      (ENNReal.ofReal
        (((min (X * Y * β) (n * k) : ℝ) / ((X * Y * β : ℕ) : ℝ)) ^ k))).Contract ops
      (twoDBloomTranscriptDist (w := w) (X := X) (Y := Y) (k := k) β ops) := by
  constructor
  · intro tr htr
    simp only [twoDBloomTranscriptDist, PMF.mem_support_map_iff] at htr
    rcases htr with ⟨h, _, rfl⟩
    exact ⟨TwoDBloomFilter.transcriptMatches_execOps β _ _ _ _ ops,
      TwoDBloomFilter.noFalseNegatives_execOps_of_insertQueryOnly _ _ _ hβw _ hiq⟩
  · intro idx _hidx u hq hu
    set μ := twoDBloomTranscriptDist (w := w) (X := X) (Y := Y) (k := k) β ops
    have hne_top : μ.toOuterMeasure {tr | FalsePositiveAt tr idx u} ≠ ⊤ :=
      toOuterMeasure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hne_top]
    apply ENNReal.ofReal_le_ofReal
    rw [twoDBloomFilter_falsePositive_prob_eq hβw hXY hXβ hYβ hiq hq hu]
    refine (bloomFPP_le_min_pow (X * Y * β) (activeSetBefore ops idx).card k).trans ?_
    have hcard : (activeSetBefore ops idx).card ≤ n := card_activeSetBefore_le hv idx
    have hm_pos : (0 : ℝ) < ((X * Y * β : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (NeZero.pos (X * Y * β))
    have hmin_le :
        (min ((X * Y * β : ℕ) : ℝ) (((activeSetBefore ops idx).card * k : ℕ) : ℝ)) ≤
          (min (X * Y * β : ℝ) (n * k : ℝ)) := by
      have hnat :
          min (X * Y * β) ((activeSetBefore ops idx).card * k) ≤ min (X * Y * β) (n * k) :=
        min_le_min_left _ (Nat.mul_le_mul_right k hcard)
      have hcast :
          ((min (X * Y * β) ((activeSetBefore ops idx).card * k) : ℕ) : ℝ) ≤
            ((min (X * Y * β) (n * k) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_min, Nat.cast_mul] using hcast
    have hbase_le :
        (min ((X * Y * β : ℕ) : ℝ) (((activeSetBefore ops idx).card * k : ℕ) : ℝ)) /
            ((X * Y * β : ℕ) : ℝ) ≤
          (min (X * Y * β : ℝ) (n * k : ℝ)) / ((X * Y * β : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hmin_le (le_of_lt hm_pos)
    have hpow := pow_le_pow_left₀ (by positivity) hbase_le k
    simpa only [Nat.cast_mul] using hpow

/-! ## Section 4: Exponential Approximation, Limit, and Eq. (8) Disproof (`main.tex:768-770`) -/

/-- Exact exponential upper bound `(1 - 1 / m)^(n * k) ≤ exp(-(k * n / m))` for `m ≥ 1`. -/
theorem one_sub_inv_pow_le_exp {m : ℕ} (hm : 0 < m) (n k : ℕ) :
    (1 - 1 / (m : ℝ)) ^ (n * k) ≤ Real.exp (-((k * n : ℝ) / (m : ℝ))) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (m : ℝ)))
    linarith
  have hnonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmR]
      exact_mod_cast hm
    linarith
  calc
    (1 - 1 / (m : ℝ)) ^ (n * k)
        ≤ (Real.exp (-(1 / (m : ℝ)))) ^ (n * k) := pow_le_pow_left₀ hnonneg h1 (n * k)
    _ = Real.exp ((n * k : ℕ) * (-(1 / (m : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-((k * n : ℝ) / (m : ℝ))) := by
          congr 1
          push_cast
          ring

/-- The Poisson approximation `(1 - exp(-(k * n / m)))^k` is a lower bound on the independence
FPP `(1 - (1 - 1 / m)^(n * k))^k` for all `m ≥ 1`. -/
theorem approxFPP_le_indepFPP {m : ℕ} (hm : 0 < m) (n k : ℕ) :
    (1 - Real.exp (-((k * n : ℝ) / (m : ℝ)))) ^ k ≤
      (1 - (1 - 1 / (m : ℝ)) ^ (n * k)) ^ k := by
  have hle := one_sub_inv_pow_le_exp hm n k
  have hnonneg : 0 ≤ 1 - Real.exp (-((k * n : ℝ) / (m : ℝ))) := by
    have harg : -((k * n : ℝ) / (m : ℝ)) ≤ 0 := by
      have : 0 ≤ (k * n : ℝ) / (m : ℝ) := by positivity
      linarith
    have : Real.exp (-((k * n : ℝ) / (m : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr harg
    linarith
  exact pow_le_pow_left₀ hnonneg (by linarith) k

/-- **Repaired Equation (8) asymptotic limit (`main.tex:768-770`)**: when the load ratio
`n m / m → ρ` as `m → ∞`, the repaired independence FPP `(1 - (1 - 1 / m)^(n m * k))^k`
converges to `(1 - exp(-(k * ρ)))^k`. -/
theorem tendsto_indepFPP_eq8_repaired (k : ℕ) {ρ : ℝ} {n : ℕ → ℕ}
    (hρ : Filter.Tendsto (fun m : ℕ ↦ (n m : ℝ) / (m : ℝ)) Filter.atTop (nhds ρ)) :
    Filter.Tendsto
      (fun m : ℕ ↦ (1 - (1 - 1 / (m : ℝ)) ^ (n m * k)) ^ k)
      Filter.atTop (nhds ((1 - Real.exp (-((k : ℝ) * ρ))) ^ k)) := by
  -- Step 1: `m * log (1 - 1 / m) → -1`.
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
    simpa using hsub.log (by norm_num : (1 - (0 : ℝ)) ≠ 0)
  have hslope :
      Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - x) / x) (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
    have h := hderiv.tendsto_slope_zero
    simpa [sub_zero, Real.log_one, div_eq_inv_mul] using h
  have hinv_tendsto : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))
      Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (one_div_pos.mpr hmR))
  have hmlog : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.log (1 - 1 / (m : ℝ)))
      Filter.atTop (nhds (-1)) := by
    have hcomp := hslope.comp hinv_tendsto
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [Function.comp_def]
    field_simp [hmR]
  -- Step 2: `(n m * k) * log (1 - 1 / m) → -(k * ρ)`.
  have hexp_arg :
      Filter.Tendsto (fun m : ℕ ↦ ((n m * k : ℕ) : ℝ) * Real.log (1 - 1 / (m : ℝ)))
        Filter.atTop (nhds (-((k : ℝ) * ρ))) := by
    have hprod := ((hρ.const_mul (k : ℝ)).mul hmlog)
    have htarget : (k : ℝ) * ρ * (-1) = -((k : ℝ) * ρ) := by ring
    rw [htarget] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hmR]
  -- Step 3: `(1 - 1 / m)^(n m * k) = exp ((n m * k) * log (1 - 1 / m))` for `m ≥ 2`.
  have hpow_tendsto :
      Filter.Tendsto (fun m : ℕ ↦ (1 - 1 / (m : ℝ)) ^ (n m * k))
        Filter.atTop (nhds (Real.exp (-((k : ℝ) * ρ)))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hexp_arg
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : 0 < 1 - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hmR
      linarith
    dsimp [Function.comp_def]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
  exact (tendsto_const_nhds.sub hpow_tendsto).pow k

/-- **Formalization Note Disproof (Literal Equation (8), `main.tex:768-770`)**:
Because the left-hand side of Equation (8) in `main.tex:769` omits the outer exponent `^k`,
for every `m ≥ 2`, `n ≥ 1`, and `k ≥ 2`, the literal left-hand expression
`1 - (1 - 1 / m)^(n * k)` strictly exceeds `(1 - exp(-(k * n / m)))^k`. -/
theorem eq8_literal_lhs_gt_rhs {m n k : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (1 - Real.exp (-((k * n : ℝ) / (m : ℝ)))) ^ k < 1 - (1 - 1 / (m : ℝ)) ^ (n * k) := by
  have hm_pos : 0 < m := by omega
  have hkn_pos : (0 : ℝ) < (k * n : ℝ) / (m : ℝ) := by positivity
  have hexp_pos : 0 < Real.exp (-((k * n : ℝ) / (m : ℝ))) := Real.exp_pos _
  have hexp_lt_one : Real.exp (-((k * n : ℝ) / (m : ℝ))) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  set p := 1 - Real.exp (-((k * n : ℝ) / (m : ℝ)))
  have hp_pos : 0 < p := by linarith
  have hp_lt_one : p < 1 := by linarith
  have hpow_lt : p ^ k < p := by
    have hk1 : 1 < k := by omega
    have h := pow_lt_pow_right_of_lt_one₀ hp_pos hp_lt_one hk1
    simpa using h
  have hle : p ≤ 1 - (1 - 1 / (m : ℝ)) ^ (n * k) := by
    linarith [one_sub_inv_pow_le_exp hm_pos n k]
  exact lt_of_lt_of_le hpow_lt hle

/-- **Formalization Note Disproof (Asymptotic disagreement of literal Equation (8))**:
Even in the `m → ∞` limit at load ratio `ρ > 0`, for every `k ≥ 2` the literal Equation (8)
left-hand limit `1 - exp(-(k * ρ))` strictly exceeds the right-hand limit
`(1 - exp(-(k * ρ)))^k`. -/
theorem eq8_literal_limit_ne_rhs {k : ℕ} {ρ : ℝ} (hk : 2 ≤ k) (hρ : 0 < ρ) :
    (1 - Real.exp (-((k : ℝ) * ρ))) ^ k < 1 - Real.exp (-((k : ℝ) * ρ)) := by
  have hkρ_pos : 0 < (k : ℝ) * ρ := by positivity
  have hexp_pos : 0 < Real.exp (-((k : ℝ) * ρ)) := Real.exp_pos _
  have hexp_lt_one : Real.exp (-((k : ℝ) * ρ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set p := 1 - Real.exp (-((k : ℝ) * ρ))
  have hp_pos : 0 < p := by linarith
  have hp_lt_one : p < 1 := by linarith
  have h := pow_lt_pow_right_of_lt_one₀ hp_pos hp_lt_one (by omega : 1 < k)
  simpa using h

/-! ## Section 4: Optimal Hash Count, Equation (10), and Equation (11) (`main.tex:771-780`) -/

/-- Continuous Poisson false-positive approximation `(1 - exp(-(k * n / m)))^k` (`main.tex:769`). -/
noncomputable def approxFPPReal (m n k : ℝ) : ℝ :=
  (1 - Real.exp (-(k * n / m))) ^ k

/-- Optimal number of hash functions `k = (m / n) * log 2` (`main.tex:771`). -/
noncomputable def optimalHashCount (m n : ℝ) : ℝ :=
  (m / n) * Real.log 2

/-- Optimal memory requirement in bits `m = -(n * log ε) / (log 2)^2` (`main.tex:777`). -/
noncomputable def optimalMemoryBits (n ε : ℝ) : ℝ :=
  -(n * Real.log ε) / (Real.log 2) ^ 2

/-- Core inequality behind Bloom-filter optimality: `log x * log (1 - x) < (log (1 / 2))^2`
for all `x ∈ (0, 1)` with `x ≠ 1 / 2`. -/
private theorem log_mul_log_one_sub_lt_half {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hne : x ≠ 1 / 2) :
    Real.log x * Real.log (1 - x) < (Real.log (1 / 2 : ℝ)) ^ 2 := by
  -- First prove the inequality on `(0, 1/2)`.
  have hleft : ∀ y : ℝ, 0 < y → y < 1 / 2 →
      Real.log y * Real.log (1 - y) < (Real.log (1 / 2 : ℝ)) ^ 2 := by
    intro y hy0 hy_half
    -- Auxiliary function `h(t) = (1 - t) log (1 - t) - t log t` on `[0, 1/2]`.
    let h : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) - t * Real.log t
    have hh_cont : ContinuousOn h (Set.Icc 0 (1 / 2)) := by
      have h1 : Continuous (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      exact (h1.sub Real.continuous_mul_log).continuousOn
    have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt h (-Real.log (1 - t) - Real.log t - 2) t := by
      intro t ⟨ht0, ht_half⟩
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have h1t_ne : 1 - t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s))
          ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
        exact hsub.mul (hsub.log h1t_ne)
      have hd2 : HasDerivAt (fun s : ℝ ↦ s * Real.log s)
          (1 * Real.log t + t * t⁻¹) t := by
        have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        exact hid.mul (Real.hasDerivAt_log ht_ne)
      have hd := hd1.sub hd2
      convert hd using 1
      field_simp [ht_ne, h1t_ne]
      ring
    have hh_deriv_anti : StrictAntiOn (deriv h) (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
      rw [interior_Icc]
      intro a ⟨ha0, ha_half⟩ b ⟨hb0, hb_half⟩ hab
      rw [(hh_deriv a ⟨ha0, ha_half⟩).deriv, (hh_deriv b ⟨hb0, hb_half⟩).deriv]
      have hprod_lt : a * (1 - a) < b * (1 - b) := by nlinarith
      have hprod_pos : 0 < a * (1 - a) := by nlinarith
      have hlog_lt : Real.log (a * (1 - a)) < Real.log (b * (1 - b)) :=
        Real.log_lt_log hprod_pos hprod_lt
      rw [Real.log_mul (ne_of_gt ha0) (by linarith),
        Real.log_mul (ne_of_gt hb0) (by linarith)] at hlog_lt
      linarith
    have hh_sconc : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) h :=
      hh_deriv_anti.strictConcaveOn_of_deriv (convex_Icc 0 (1 / 2)) hh_cont
    have hh_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < h t := by
      intro t ⟨ht0, ht_half⟩
      have h0 : h 0 = 0 := by simp [h]
      have hhalf : h (1 / 2) = 0 := by norm_num [h]
      have hcomb := hh_sconc.2 (Set.left_mem_Icc.mpr (by norm_num))
        (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num : (0 : ℝ) ≠ 1 / 2)
        (by linarith : 0 < 1 - 2 * t) (by linarith : 0 < 2 * t) (by ring : (1 - 2 * t) + 2 * t = 1)
      have harg : (1 - 2 * t) • (0 : ℝ) + (2 * t) • (1 / 2 : ℝ) = t := by
        simp only [smul_eq_mul]
        ring
      rw [harg, h0, hhalf] at hcomb
      simpa [smul_eq_mul] using hcomb
    -- Now `g(t) = log t * log (1 - t)` has strictly positive derivative on `(0, 1/2)`.
    let g : ℝ → ℝ := fun t ↦ Real.log t * Real.log (1 - t)
    have hg_cont : ContinuousOn g (Set.Ioc 0 (1 / 2)) := by
      intro t ⟨ht0, ht_half⟩
      have h1 : ContinuousAt (fun s : ℝ ↦ Real.log s) t :=
        Real.continuousAt_log (ne_of_gt ht0)
      have h2 : ContinuousAt (fun s : ℝ ↦ Real.log (1 - s)) t :=
        (Real.continuousAt_log (by linarith)).comp
          (continuous_const.sub continuous_id).continuousAt
      exact (h1.mul h2).continuousWithinAt
    have hg_deriv_pos : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)), 0 < deriv g t := by
      rw [interior_Ioc]
      intro t ⟨ht0, ht_half⟩
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have h1t_ne : 1 - t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log s) (1 / t) t := by
        simpa [one_div] using Real.hasDerivAt_log ht_ne
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
        exact hsub.log h1t_ne
      have hdg : HasDerivAt g (h t / (t * (1 - t))) t := by
        have hd := hd1.mul hd2
        convert hd using 1
        dsimp [h]
        field_simp [ht_ne, h1t_ne]
        ring
      rw [hdg.deriv]
      exact div_pos (hh_pos t ⟨ht0, ht_half⟩) (by nlinarith)
    have hg_mono : StrictMonoOn g (Set.Ioc (0 : ℝ) (1 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 2)) hg_cont hg_deriv_pos
    have hlt := hg_mono ⟨hy0, le_of_lt hy_half⟩ ⟨by norm_num, le_rfl⟩ hy_half
    have hhalf_eq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    dsimp only [g] at hlt
    rw [hhalf_eq, ← sq] at hlt
    exact hlt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hleft x hx0 hlt
  · have hsym := hleft (1 - x) (by linarith) (by linarith)
    simpa [mul_comm, sub_sub_cancel] using hsym

/-- **Unique optimality of `k = (m / n) * log 2` (`main.tex:771`)**: for `m > 0, n > 0, k > 0`,
`optimalHashCount m n` is the unique global minimizer of `approxFPPReal m n k`. -/
theorem optimalHashCount_minimizes_approxFPP {m n k : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    approxFPPReal m n (optimalHashCount m n) ≤ approxFPPReal m n k ∧
      (k ≠ optimalHashCount m n →
        approxFPPReal m n (optimalHashCount m n) < approxFPPReal m n k) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_opt_pos : 0 < optimalHashCount m n := by
    unfold optimalHashCount
    positivity
  have hstrict : ∀ k' : ℝ, 0 < k' → k' ≠ optimalHashCount m n →
      approxFPPReal m n (optimalHashCount m n) < approxFPPReal m n k' := by
    intro k' hk' hne
    set x := Real.exp (-(k' * n / m))
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < k' * n / m := by positivity
      linarith)
    have hx_ne : x ≠ 1 / 2 := by
      intro heq
      have hlog := congrArg Real.log heq
      rw [Real.log_exp, one_div, Real.log_inv] at hlog
      apply hne
      unfold optimalHashCount
      have hm_ne : m ≠ 0 := ne_of_gt hm
      have hn_ne : n ≠ 0 := ne_of_gt hn
      field_simp [hm_ne, hn_ne] at hlog ⊢
      linarith
    have hlogx : Real.log x = -(k' * n / m) := Real.log_exp _
    have hk'_eq : k' = -(m / n) * Real.log x := by
      rw [hlogx]
      have hm_ne : m ≠ 0 := ne_of_gt hm
      have hn_ne : n ≠ 0 := ne_of_gt hn
      field_simp [hm_ne, hn_ne]
    have hbase_k'_pos : 0 < 1 - x := by linarith
    have hf_k'_pos : 0 < approxFPPReal m n k' := Real.rpow_pos_of_pos hbase_k'_pos k'
    have hbase_opt : 1 - Real.exp (-(optimalHashCount m n * n / m)) = 1 / 2 := by
      unfold optimalHashCount
      have hm_ne : m ≠ 0 := ne_of_gt hm
      have hn_ne : n ≠ 0 := ne_of_gt hn
      have harg : -((m / n) * Real.log 2 * n / m) = -Real.log 2 := by
        field_simp [hm_ne, hn_ne]
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hf_opt_pos : 0 < approxFPPReal m n (optimalHashCount m n) := by
      unfold approxFPPReal
      rw [hbase_opt]
      exact Real.rpow_pos_of_pos (by norm_num) _
    rw [← Real.log_lt_log_iff hf_opt_pos hf_k'_pos]
    have hlog_opt :
        Real.log (approxFPPReal m n (optimalHashCount m n)) =
          -(m / n) * (Real.log (1 / 2 : ℝ)) ^ 2 := by
      unfold approxFPPReal
      rw [hbase_opt, Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2)]
      unfold optimalHashCount
      rw [one_div, Real.log_inv]
      ring
    have hlog_k' :
        Real.log (approxFPPReal m n k') = -(m / n) * (Real.log x * Real.log (1 - x)) := by
      unfold approxFPPReal
      rw [Real.log_rpow hbase_k'_pos, hk'_eq]
      ring
    rw [hlog_opt, hlog_k']
    have hineq := log_mul_log_one_sub_lt_half hx_pos hx_lt1 hx_ne
    have hmn_pos : 0 < m / n := div_pos hm hn
    nlinarith
  by_cases hEq : k = optimalHashCount m n
  · subst hEq
    exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
  · exact ⟨le_of_lt (hstrict k hk hEq), hstrict k hk⟩

/-- **Equation (10) (`main.tex:772-774`)**: substituting `k = (m / n) * log 2` into the Poisson
FPP yields `(1 / 2)^((m / n) * log 2) = exp(-(m / n) * (log 2)^2)`. -/
theorem eq10_approxFPP_at_optimal {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    approxFPPReal m n (optimalHashCount m n) = (1 / 2 : ℝ) ^ ((m / n) * Real.log 2) ∧
      approxFPPReal m n (optimalHashCount m n) = Real.exp (-(m / n) * (Real.log 2) ^ 2) := by
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have harg : -((m / n) * Real.log 2 * n / m) = -Real.log 2 := by
    field_simp [hm_ne, hn_ne]
  have h1 : approxFPPReal m n (optimalHashCount m n) = (1 / 2 : ℝ) ^ ((m / n) * Real.log 2) := by
    unfold approxFPPReal optimalHashCount
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h2 : (1 / 2 : ℝ) ^ ((m / n) * Real.log 2) = Real.exp (-(m / n) * (Real.log 2) ^ 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
    congr 1
    ring
  exact ⟨h1, h1.trans h2⟩

/-- **Equation (11), Part 1 (`main.tex:776-778`)**: taking logarithms of Equation (10) gives
`ε = approxFPPReal m n (optimalHashCount m n) ↔ log ε = -(m / n) * (log 2)^2`. -/
theorem eq11_log_iff {m n ε : ℝ} (hm : 0 < m) (hn : 0 < n) (hε : 0 < ε) :
    ε = approxFPPReal m n (optimalHashCount m n) ↔
      Real.log ε = -(m / n) * (Real.log 2) ^ 2 := by
  rw [(eq10_approxFPP_at_optimal hm hn).2]
  constructor
  · intro heq
    rw [heq, Real.log_exp]
  · intro hlog
    have hexp := congrArg Real.exp hlog
    rwa [Real.exp_log hε] at hexp

/-- **Equation (11), Part 2 (`main.tex:776-778`)**: solving for the memory bit budget `m` gives
`log ε = -(m / n) * (log 2)^2 ↔ m = -(n * log ε) / (log 2)^2`. -/
theorem eq11_memory_iff {m n ε : ℝ} (hn : 0 < n) :
    Real.log ε = -(m / n) * (Real.log 2) ^ 2 ↔ m = optimalMemoryBits n ε := by
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog2_sq_ne : (Real.log 2) ^ 2 ≠ 0 := pow_ne_zero 2 hlog2_ne
  have hn_ne : n ≠ 0 := ne_of_gt hn
  unfold optimalMemoryBits
  constructor
  · intro h
    field_simp [hn_ne, hlog2_sq_ne] at h ⊢
    linarith
  · intro h
    field_simp [hn_ne, hlog2_sq_ne] at h ⊢
    linarith

/-- Positivity of the optimal hash count `optimalHashCount m n` for `m > 0` and `n > 0`. -/
theorem optimalHashCount_pos {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    0 < optimalHashCount m n := by
  unfold optimalHashCount
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Positivity of the required memory `optimalMemoryBits n ε` for `n > 0` and `0 < ε < 1`. -/
theorem optimalMemoryBits_pos {n ε : ℝ} (hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < optimalMemoryBits n ε := by
  unfold optimalMemoryBits
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : 0 < -(n * Real.log ε) := by nlinarith
  exact div_pos hnum (pow_pos hlog2 2)

/-- Half-memory scaling (`main.tex:780, 799`): halving the memory budget `m` halves the optimal
hash count `k = (m / n) * log 2`. -/
theorem optimalHashCount_half_memory (m n : ℝ) :
    optimalHashCount (m / 2) n = optimalHashCount m n / 2 := by
  unfold optimalHashCount
  ring

/-! ## Unconditional Non-Degenerate Intended-Domain Joint-Hypothesis Witness -/

/-- **Intended-domain joint-hypothesis witness**: concrete non-degenerate 64-bit `robustBF`
configuration (`X = 59`, `Y = 47`, `β = 61 ≤ 64`, `U = 100`, capacity `n = 10`, `k = 3`)
simultaneously satisfying primality, pairwise distinctness/coprimality, CRT bijectivity onto
all `169,153` bit positions, valid insert/query workload admissibility, and the full
`Cslib.DataStructure.ApproximateMembership.spec` contract. -/
theorem robustBF_intended_domain_witness :
    let ops : List (Op 100) := [.insert 0, .insert 1, .query 0, .query 2]
    Nat.Prime 59 ∧ Nat.Prime 47 ∧ Nat.Prime 61 ∧
    (61 : ℕ) ≤ 64 ∧
    Function.Bijective
      (hashAddressMod 59 47 61 (by omega) (by omega) (by omega)) ∧
    ValidOpSeq 10 ops ∧
    TwoDBloomFilter.IsInsertQueryOnly ops ∧
    (spec 100 10
      (ENNReal.ofReal
        (((min (59 * 47 * 61) (10 * 3) : ℝ) / ((59 * 47 * 61 : ℕ) : ℝ)) ^ 3))).Contract ops
      (twoDBloomTranscriptDist (w := 64) (X := 59) (Y := 47) (k := 3) 61 ops) := by
  let ops : List (Op 100) := [.insert 0, .insert 1, .query 0, .query 2]
  have hp59 : Nat.Prime 59 := by decide
  have hp47 : Nat.Prime 47 := by decide
  have hp61 : Nat.Prime 61 := by decide
  have hbij : Function.Bijective (hashAddressMod 59 47 61 (by omega) (by omega) (by omega)) :=
    hashAddressMod_bijective_of_primes hp59 hp47 hp61 (by decide) (by decide) (by decide)
  have hv : ValidOpSeq 10 ops := by
    simp only [ops, ValidOpSeq, validOpSeqFrom_cons, ValidOp, stepSet_insert, stepSet_query,
      validOpSeqFrom_nil, Finset.notMem_empty, not_false_eq_true, Finset.card_empty, true_and,
      and_true]
    decide
  have hiq : TwoDBloomFilter.IsInsertQueryOnly ops := by
    simp only [ops, TwoDBloomFilter.isInsertQueryOnly_cons, TwoDBloomFilter.isInsertQueryOnly_nil,
      and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro u <;> simp
  have hspec := twoDBloomFilter_satisfies_spec (U := 100) (X := 59) (Y := 47) (w := 64)
    (β := 61) (n := 10) (k := 3) (by omega) (by decide) (by decide) (by decide) hv hiq
  exact ⟨hp59, hp47, hp61, by omega, hbij, hv, hiq, hspec⟩

end Papers.arxiv_2106_04365
