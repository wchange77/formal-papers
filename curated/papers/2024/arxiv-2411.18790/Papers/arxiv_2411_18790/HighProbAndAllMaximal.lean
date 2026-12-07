module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arora, David Eppstein, Randy Le
   Huynh, "Fast Schulze Voting Using Quickselect", arXiv:2411.18790,
   https://arxiv.org/abs/2411.18790, DOI: https://doi.org/10.7155/jgaa.v30i1.3030. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2411_18790.Quickselect
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Probability Analysis and Computing All Maximal Elements

This module formalizes Section 3.4 (`main.tex:257-280`, Theorem 2) and Section 3.5
(`sec:all-maximal`, `main.tex:282-309`, Algorithm 5 and Theorem 3 `thm:all-maximal`) of
Arora, Eppstein, and Le Huynh, *Fast Schulze Voting Using Quickselect* (`arXiv:2411.18790`).

## Main definitions

* `fairCoins`, `headCount`, `binomLtProb`: fair coin-flip process modeling halving iterations
  (`main.tex:259`).
* `allMaximalLoop`, `allMaximalSchulze`: Algorithm 5 (`main.tex:295-306`) computing all maximal
  elements of the Schulze order with coupled elementary step counts.

## Main results

* `prob_halving_ge_half`: every iteration of Algorithm 4 is a halving iteration with
  probability at least `1/2` (`main.tex:259`).
* `prob_loop_iters_gt_le_binomLtProb`: stochastic dominance bounding the probability that
  Algorithm 4 exceeds `T` iterations by the binomial tail `Pr[Bin(T, 1/2) < r]`.
* `quickselectSchulze_high_prob_iters`, `quickselectSchulze_high_prob_steps`: **Theorem 2**
  (`main.tex:261-263`) — for every `c > 0`, there exist `κ, K > 0` such that with probability
  at least `1 - 1 / m^c`, Algorithm 4 terminates in at most `κ log₂ m` iterations and
  `K m² log₂ m` elementary operations (proved via `CslibFrontier.Probability.Chernoff`).
* `allMaximalSchulze_correct`, `allMaximalSchulze_expected_steps_le`,
  `allMaximalSchulze_expected_steps_O`: **Theorem 3** (`thm:all-maximal`, `main.tex:287-290`) —
  Algorithm 5 finds the exact set of all maximal elements of the Schulze order in expected time
  `O(k m² log m)` where `k` is the number of maximal elements.
-/

public section

namespace Papers.arxiv_2411_18790

open scoped ENNReal

/-! ### Section 3.4: Halving iterations, binomial domination, and Theorem 2 (`main.tex:257-280`) -/

section HighProbability

private theorem pmf_toOuterMeasure_univ {α : Type*} (μ : PMF α) :
    μ.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [← pmf_toOuterMeasure_univ μ]
  exact μ.toOuterMeasure.mono (Set.subset_univ s)

/-- Fair Bernoulli(1/2) coin distribution on `Bool`. -/
noncomputable def fairCoin : PMF Bool :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.univ : Finset Bool) Finset.univ_nonempty

private theorem fairCoin_apply_toReal (b : Bool) : (fairCoin b).toReal = 1 / 2 := by
  unfold fairCoin
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  simp

/-- Distribution of `T` independent fair coin flips (`true` = head / halving iteration,
`false` = tail / non-halving iteration, `main.tex:259`). -/
noncomputable def fairCoins (T : ℕ) : PMF (Fin T → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin T => fairCoin)

/-- Number of heads (`true`) in a sequence of `T` coin flips. -/
def headCount {T : ℕ} (w : Fin T → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin T => w i = true).card

/-- Probability that `T` fair coin flips produce strictly fewer than `r` heads. -/
noncomputable def binomLtProb (T r : ℕ) : ℝ :=
  ((fairCoins T).toOuterMeasure {w | headCount w < r}).toReal

theorem binomLtProb_zero_right (T : ℕ) : binomLtProb T 0 = 0 := by
  unfold binomLtProb
  have h : {w : Fin T → Bool | headCount w < 0} = ∅ := by
    ext w
    simp
  rw [h]
  simp

theorem binomLtProb_zero_left_succ (r : ℕ) : binomLtProb 0 (r + 1) = 1 := by
  unfold binomLtProb
  have h : {w : Fin 0 → Bool | headCount w < r + 1} = Set.univ := by
    ext w
    simp [headCount]
  rw [h, pmf_toOuterMeasure_univ]
  simp

theorem binomLtProb_mono_right (T : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    binomLtProb T r₁ ≤ binomLtProb T r₂ := by
  unfold binomLtProb
  refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) ?_
  exact (fairCoins T).toOuterMeasure.mono fun w hw => lt_of_lt_of_le hw h

theorem binomLtProb_succ_succ (T r : ℕ) :
    binomLtProb (T + 1) (r + 1) =
      (1 / 2 : ℝ) * binomLtProb T r + (1 / 2 : ℝ) * binomLtProb T (r + 1) := by
  classical
  unfold binomLtProb
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  let eqv : (Bool × (Fin T → Bool)) ≃ (Fin (T + 1) → Bool) :=
    (Fin.consEquiv (fun _ : Fin (T + 1) => Bool))
  have hsum_eq :
      ∑ w : Fin (T + 1) → Bool,
        (fairCoins (T + 1) w).toReal * (if w ∈ {w | headCount w < r + 1} then (1 : ℝ) else 0) =
      ∑ p : Bool × (Fin T → Bool),
        (fairCoins (T + 1) (eqv p)).toReal *
          (if eqv p ∈ {w | headCount w < r + 1} then (1 : ℝ) else 0) :=
    (Equiv.sum_comp eqv _).symm
  rw [hsum_eq, Fintype.sum_prod_type]
  have hmass : ∀ (b : Bool) (v : Fin T → Bool),
      (fairCoins (T + 1) (eqv (b, v))).toReal = (1 / 2 : ℝ) * (fairCoins T v).toReal := by
    intro b v
    simp only [fairCoins, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ, eqv,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul, fairCoin_apply_toReal]
  have hhc : ∀ (b : Bool) (v : Fin T → Bool),
      headCount (eqv (b, v)) = (if b = true then 1 else 0) + headCount v := by
    intro b v
    unfold headCount
    have hfilt :
        (Finset.univ.filter fun i : Fin (T + 1) => eqv (b, v) i = true) =
          (if b = true then {0} else ∅) ∪
            (Finset.univ.filter fun i : Fin T => v i = true).map
              ⟨Fin.succ, Fin.succ_injective T⟩ := by
      ext i
      cases i using Fin.cases with
      | zero =>
        by_cases hb : b = true <;> simp [eqv, hb]
      | succ j =>
        by_cases hb : b = true <;> simp [eqv, hb]
    rw [hfilt, Finset.card_union_of_disjoint]
    · rw [Finset.card_map]
      by_cases hb : b = true <;> simp [hb]
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₂ with ⟨j, _, rfl⟩
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hx₁
        exact Fin.succ_ne_zero j hx₁
      · simp [hb] at hx₁
  rw [show (∑ b : Bool, ∑ v : Fin T → Bool,
      (fairCoins (T + 1) (eqv (b, v))).toReal *
        (if eqv (b, v) ∈ {w | headCount w < r + 1} then (1 : ℝ) else 0)) =
      (∑ v : Fin T → Bool, (1 / 2 : ℝ) * (fairCoins T v).toReal *
        (if headCount v < r then (1 : ℝ) else 0)) +
      (∑ v : Fin T → Bool, (1 / 2 : ℝ) * (fairCoins T v).toReal *
        (if headCount v < r + 1 then (1 : ℝ) else 0)) by
    rw [Fintype.sum_bool]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [hmass true v]
      simp only [Set.mem_ofPred_eq, hhc true v, ↓reduceIte]
      have hiff : 1 + headCount v < r + 1 ↔ headCount v < r := by omega
      simp [hiff]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [hmass false v]
      simp only [Set.mem_ofPred_eq, hhc false v, Bool.false_eq_true, ↓reduceIte, zero_add]]
  simp only [mul_assoc, ← Finset.mul_sum, Set.mem_ofPred_eq]

/-- Every iteration of Algorithm 4 on a subset `S` of size `s ≥ 2` is a halving iteration
(`2 * |S'| ≤ s`) with probability at least `1/2` (`main.tex:259`). -/
theorem prob_halving_ge_half {V : Type*} (ord : StrictPartialOrder V) (S : Finset V)
    (hS : S.Nonempty) (hs : 1 < S.card) :
    (1 / 2 : ℝ) ≤
      ((quickselectNextSet ord S hS).toOuterMeasure {S' | 2 * S'.card ≤ S.card}).toReal := by
  have hi1 : 1 ≤ S.card / 2 := by omega
  have his : S.card / 2 < S.card := by omega
  have hlem6 := quickselect_iter_size_prob ord S hS hi1 his
  have hsub :
      {S' : Finset V | S'.card ≤ S.card / 2} ⊆ {S' : Finset V | 2 * S'.card ≤ S.card} := by
    intro S' hS'
    change 2 * S'.card ≤ S.card
    change S'.card ≤ S.card / 2 at hS'
    omega
  have hmono :
      ((quickselectNextSet ord S hS).toOuterMeasure {S' | S'.card ≤ S.card / 2}).toReal ≤
        ((quickselectNextSet ord S hS).toOuterMeasure {S' | 2 * S'.card ≤ S.card}).toReal :=
    ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((quickselectNextSet ord S hS).toOuterMeasure.mono hsub)
  have hhalf : (1 / 2 : ℝ) ≤ ((S.card / 2 : ℕ) + 1 : ℝ) / (S.card : ℝ) := by
    have hs_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    rw [div_le_div_iff₀ (by norm_num) hs_pos]
    have hnat : S.card ≤ 2 * (S.card / 2 + 1) := by omega
    have hreal : (S.card : ℝ) ≤ ((2 * (S.card / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    linarith
  exact hhalf.trans (hlem6.trans hmono)

/-- **Stochastic dominance by fair coin flips** (`main.tex:259`): if `S` has size `< 2^(r + 1)`,
then the probability that `quickselectLoop G S hS` executes strictly more than `T` iterations
is at most `binomLtProb T r` (`Pr[Bin(T, 1/2) < r]`). -/
theorem prob_loop_iters_gt_le_binomLtProb {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) :
    ∀ (T r : ℕ) (S : Finset V) (hS : S.Nonempty), S.card < 2 ^ (r + 1) →
      ((quickselectLoop G S hS).toOuterMeasure {x | T < x.2.1}).toReal ≤ binomLtProb T r := by
  intro T
  induction T with
  | zero =>
    intro r S hS hcard
    cases r with
    | zero =>
      have hle1 : S.card ≤ 1 := by
        have : S.card < 2 := by simpa using hcard
        omega
      rw [binomLtProb_zero_right, quickselectLoop_eq_pure_of_card_le_one G hS hle1,
        PMF.toOuterMeasure_pure_apply]
      simp
    | succ r' =>
      rw [binomLtProb_zero_left_succ]
      exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  | succ T ih =>
    intro r S hS hcard
    cases r with
    | zero =>
      have hle1 : S.card ≤ 1 := by
        have : S.card < 2 := by simpa using hcard
        omega
      rw [binomLtProb_zero_right, quickselectLoop_eq_pure_of_card_le_one G hS hle1,
        PMF.toOuterMeasure_pure_apply]
      simp
    | succ r' =>
      by_cases hgt : 1 < S.card
      · classical
        rw [binomLtProb_succ_succ, quickselectLoop_eq_bind_of_one_lt_card G hS hgt]
        have hbind :
            (((Cslib.Probability.PMF.uniformOfFinset S hS).bind fun p =>
                if p ∈ S then
                  (quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
                    (nextCandidateSet_nonempty (schulzeOrder G) S p)).map fun x =>
                    (x.1, x.2.1 + 1, (schulzePivot G p S).steps + x.2.2)
                else PMF.pure (p, 0, 0)).toOuterMeasure {x | T + 1 < x.2.1}).toReal =
            (1 / (S.card : ℝ)) * ∑ p ∈ S,
              ((quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
                (nextCandidateSet_nonempty (schulzeOrder G) S p)).toOuterMeasure
                {x | T < x.2.1}).toReal := by
          rw [PMF.toOuterMeasure_bind_apply]
          have htsum :
              (∑' p, Cslib.Probability.PMF.uniformOfFinset S hS p *
                (if p ∈ S then
                  (quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
                    (nextCandidateSet_nonempty (schulzeOrder G) S p)).map fun x =>
                    (x.1, x.2.1 + 1, (schulzePivot G p S).steps + x.2.2)
                else PMF.pure (p, 0, 0)).toOuterMeasure {x | T + 1 < x.2.1}) =
              (S.card : ℝ≥0∞)⁻¹ * ∑ p ∈ S,
                (quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
                  (nextCandidateSet_nonempty (schulzeOrder G) S p)).toOuterMeasure
                  {x | T < x.2.1} := by
            rw [tsum_eq_sum (s := S) (fun p hp => by
              simp [Cslib.Probability.PMF.uniformOfFinset_apply, hp])]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            simp only [Cslib.Probability.PMF.uniformOfFinset_apply, hp, ↓reduceIte]
            congr 1
            rw [PMF.toOuterMeasure_map_apply]
            have hpre :
                (fun x : V × ℕ × ℕ => (x.1, x.2.1 + 1, (schulzePivot G p S).steps + x.2.2)) ⁻¹'
                  {x | T + 1 < x.2.1} = {x : V × ℕ × ℕ | T < x.2.1} := by
              ext x
              simp
            rw [hpre]
          rw [htsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
          congr 1
          rw [ENNReal.toReal_sum]
          intro p _
          exact pmf_toOuterMeasure_ne_top _ _
        rw [hbind]
        let halving : Finset V :=
          S.filter fun p => 2 * (nextCandidateSet (schulzeOrder G) S p).card ≤ S.card
        have hhalv_prob : (1 / 2 : ℝ) ≤ (halving.card : ℝ) / (S.card : ℝ) := by
          have hprob := prob_halving_ge_half (schulzeOrder G) S hS hgt
          have hmeas :
              (quickselectNextSet (schulzeOrder G) S hS).toOuterMeasure
                {S' | 2 * S'.card ≤ S.card} =
                (halving.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ := by
            rw [quickselectNextSet_eq_map, PMF.toOuterMeasure_map_apply]
            simpa [halving, Set.preimage] using
              Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset S hS
                {p | 2 * (nextCandidateSet (schulzeOrder G) S p).card ≤ S.card}
          rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_natCast, ← div_eq_mul_inv] at hprob
          exact hprob
        have hsum_le :
            ∑ p ∈ S, ((quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
                (nextCandidateSet_nonempty (schulzeOrder G) S p)).toOuterMeasure
                {x | T < x.2.1}).toReal ≤
              ∑ p ∈ S, if p ∈ halving then binomLtProb T r' else binomLtProb T (r' + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          split_ifs with hph
          · have h2 : 2 * (nextCandidateSet (schulzeOrder G) S p).card ≤ S.card :=
              (Finset.mem_filter.mp hph).2
            have hcard' : (nextCandidateSet (schulzeOrder G) S p).card < 2 ^ (r' + 1) := by
              have hpow : 2 ^ (r' + 1 + 1) = 2 * 2 ^ (r' + 1) := by ring
              omega
            exact ih r' _ _ hcard'
          · have hcard' : (nextCandidateSet (schulzeOrder G) S p).card < 2 ^ (r' + 1 + 1) :=
              (nextCandidateSet_card_lt (schulzeOrder G) hgt hp).trans hcard
            exact ih (r' + 1) _ _ hcard'
        have hsum_ite :
            (∑ p ∈ S, if p ∈ halving then binomLtProb T r' else binomLtProb T (r' + 1)) =
              (halving.card : ℝ) * binomLtProb T r' +
                ((S.card : ℝ) - (halving.card : ℝ)) * binomLtProb T (r' + 1) := by
          have hsub : halving ⊆ S := Finset.filter_subset _ S
          rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ∈ halving)]
          have h1 : S.filter (fun p => p ∈ halving) = halving := by
            ext p
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hp => hsub hp
          have h2 : (S.filter (fun p => p ∉ halving)).card = S.card - halving.card := by
            have := Finset.card_sdiff_add_card_eq_card hsub
            have hsdiff : S \ halving = S.filter (fun p => p ∉ halving) := by
              ext p
              simp [Finset.mem_sdiff]
            rw [← hsdiff]
            omega
          rw [h1]
          have hleft :
              (∑ p ∈ halving, if p ∈ halving then binomLtProb T r' else binomLtProb T (r' + 1)) =
                (halving.card : ℝ) * binomLtProb T r' := by
            have hcongr :
                (∑ p ∈ halving,
                  if p ∈ halving then binomLtProb T r' else binomLtProb T (r' + 1)) =
                ∑ _ ∈ halving, binomLtProb T r' :=
              Finset.sum_congr rfl fun p hp => by simp [hp]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          have hright :
              (∑ p ∈ S.filter (fun p => p ∉ halving),
                if p ∈ halving then binomLtProb T r' else binomLtProb T (r' + 1)) =
                ((S.card : ℝ) - (halving.card : ℝ)) * binomLtProb T (r' + 1) := by
            have hcongr :
                (∑ p ∈ S.filter (fun p => p ∉ halving),
                  if p ∈ halving then binomLtProb T r' else binomLtProb T (r' + 1)) =
                ∑ _ ∈ S.filter (fun p => p ∉ halving), binomLtProb T (r' + 1) :=
              Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, h2, Nat.cast_sub (Finset.card_le_card hsub)]
          rw [hleft, hright]
        have hs_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
        have hmono := binomLtProb_mono_right T (Nat.le_succ r')
        have hcomb :
            (1 / (S.card : ℝ)) *
              ((halving.card : ℝ) * binomLtProb T r' +
                ((S.card : ℝ) - (halving.card : ℝ)) * binomLtProb T (r' + 1)) ≤
              (1 / 2 : ℝ) * binomLtProb T r' + (1 / 2 : ℝ) * binomLtProb T (r' + 1) := by
          have hs_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hs_pos
          have hrewrite :
              (1 / (S.card : ℝ)) *
                ((halving.card : ℝ) * binomLtProb T r' +
                  ((S.card : ℝ) - (halving.card : ℝ)) * binomLtProb T (r' + 1)) =
                binomLtProb T (r' + 1) -
                  ((halving.card : ℝ) / (S.card : ℝ)) *
                    (binomLtProb T (r' + 1) - binomLtProb T r') := by
            field_simp [hs_ne]
            ring
          rw [hrewrite]
          nlinarith
        calc (1 / (S.card : ℝ)) * ∑ p ∈ S,
              ((quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
                (nextCandidateSet_nonempty (schulzeOrder G) S p)).toOuterMeasure
                {x | T < x.2.1}).toReal
            ≤ (1 / (S.card : ℝ)) *
                ∑ p ∈ S, if p ∈ halving then binomLtProb T r' else binomLtProb T (r' + 1) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (1 / (S.card : ℝ)) *
                ((halving.card : ℝ) * binomLtProb T r' +
                  ((S.card : ℝ) - (halving.card : ℝ)) * binomLtProb T (r' + 1)) := by
              rw [hsum_ite]
          _ ≤ (1 / 2 : ℝ) * binomLtProb T r' + (1 / 2 : ℝ) * binomLtProb T (r' + 1) := hcomb
      · have hle1 : S.card ≤ 1 := by omega
        rw [quickselectLoop_eq_pure_of_card_le_one G hS hle1, PMF.toOuterMeasure_pure_apply]
        have hnot : ¬ (T + 1 < 0) := by omega
        simp only [Set.mem_ofPred_eq, hnot, ↓reduceIte, ENNReal.toReal_zero]
        unfold binomLtProb
        exact ENNReal.toReal_nonneg

/-- Sharp Chernoff upper bound on `binomLtProb T r` (matching `main.tex:267`, proved via
`CslibFrontier.Probability.Chernoff.pi_sum_ge_one_add_mul_le_exp_log` and
`pi_sum_ge_one_add_mul_of_le_one`): whenever `2 * r ≤ T` and `0 < T`, with `μ = T / 2` and
`δ = 1 - 2 * r / T`,
`binomLtProb T r ≤ exp (μ * (δ - (1 + δ) * log (1 + δ)))` and
`binomLtProb T r ≤ exp (-(δ^2 * μ / 3))`. -/
theorem binomLtProb_le_chernoff {T r : ℕ} (hT : 0 < T) (hr : 2 * r ≤ T) :
    let μ : ℝ := (T : ℝ) / 2
    let δ : ℝ := 1 - 2 * (r : ℝ) / (T : ℝ)
    binomLtProb T r ≤ Real.exp (μ * (δ - (1 + δ) * Real.log (1 + δ))) ∧
    binomLtProb T r ≤ Real.exp (-(δ ^ 2 * μ / 3)) := by
  classical
  intro μ δ
  let score : ∀ _ : Fin T, Bool → ℝ := fun _ b => if b = false then 1 else 0
  have hscore : ∀ (i : Fin T) (b : Bool),
      b ∈ fairCoin.support → score i b ∈ Set.Icc 0 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean :
      ∑ i : Fin T, ∑ b : Bool, (fairCoin b).toReal * score i b = μ := by
    have h1 : ∀ i : Fin T,
        ∑ b : Bool, (fairCoin b).toReal * score i b = 1 / 2 := by
      intro i
      rw [Fintype.sum_bool]
      simp [score, fairCoin_apply_toReal]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
    ring
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ]
    rw [sub_nonneg, div_le_one hT_pos]
    exact_mod_cast hr
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    have : (0 : ℝ) ≤ 2 * (r : ℝ) / (T : ℝ) := by positivity
    linarith
  have hsum_tail : ∀ w : Fin T → Bool,
      ∑ i : Fin T, score i (w i) = (T : ℝ) - (headCount w : ℝ) := by
    intro w
    have h1 :
        ∑ i : Fin T, score i (w i) =
          ((Finset.univ.filter fun i : Fin T => w i = false).card : ℝ) := by
      simp [score]
    rw [h1]
    have hcomp :
        (Finset.univ.filter fun i : Fin T => w i = false).card + headCount w = T := by
      unfold headCount
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin T => w i = false)
          (Finset.univ.filter fun i : Fin T => w i = true) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'
        exact Bool.noConfusion h2'
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter fun i : Fin T => w i = false) ∪
            (Finset.univ.filter fun i : Fin T => w i = true) = Finset.univ := by
        ext i
        cases hwi : w i <;> simp [hwi]
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hcomp_r :
        ((Finset.univ.filter fun i : Fin T => w i = false).card : ℝ) + (headCount w : ℝ) =
          (T : ℝ) := by
      exact_mod_cast hcomp
    linarith
  have hsub : {w : Fin T → Bool | headCount w < r} ⊆
      {w : Fin T → Bool | (1 + δ) * μ ≤ ∑ i : Fin T, score i (w i)} := by
    intro w hw
    change (1 + δ) * μ ≤ ∑ i : Fin T, score i (w i)
    rw [hsum_tail w]
    have h1 : (1 + δ) * μ = (T : ℝ) - (r : ℝ) := by
      dsimp only [δ, μ]
      have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
      field_simp [hT_ne]
      ring
    rw [h1]
    have hwr : (headCount w : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_of_lt hw)
    linarith
  have hmono : binomLtProb T r ≤
      ((fairCoins T).toOuterMeasure
        {w : Fin T → Bool | (1 + δ) * μ ≤ ∑ i : Fin T, score i (w i)}).toReal :=
    ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) ((fairCoins T).toOuterMeasure.mono hsub)
  constructor
  · exact hmono.trans
      (Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log
        (fun _ : Fin T => fairCoin) score hscore hmean.le hδ0)
  · exact hmono.trans
      (Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
        (fun _ : Fin T => fairCoin) score hscore hmean.le hδ0 hδ1)

/-- **Theorem 2 (high-probability iteration bound)** (`main.tex:261-263`):
for every `c : ℝ` (in particular every `c > 0`), there exists `κ > 0` such that for every
finite nonempty weighted directed graph `G` on `m = Fintype.card V` vertices, Algorithm 4
terminates after at most `κ log₂ m` while-loop iterations with probability at least
`1 - 1 / m^c`. -/
theorem quickselectSchulze_high_prob_iters (c : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W] [Nonempty V]
        (G : WeightedDigraph V W),
        1 - 1 / ((Fintype.card V : ℝ) ^ c) ≤
          ((quickselectSchulze G).toOuterMeasure
            {run | (run.iters : ℝ) ≤ κ * Real.logb 2 (Fintype.card V)}).toReal := by
  let κ : ℝ := max 10 (12 * c)
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) (le_max_left 10 (12 * c))
  refine ⟨κ, hκ_pos, fun {V W} _ _ _ _ G => ?_⟩
  set m : ℕ := Fintype.card V
  have hm_pos : 0 < m := Fintype.card_pos
  by_cases hm1 : m = 1
  · have hle1 : (Finset.univ : Finset V).card ≤ 1 := by simp [m, hm1]
    have hmap_eq :
        (quickselectSchulze G).map QuickselectRun.iters = PMF.pure 0 := by
      rw [quickselectSchulze_map_iters,
        quickselectLoop_eq_pure_of_card_le_one G Finset.univ_nonempty hle1, PMF.pure_map]
    have hprob1 :
        ((quickselectSchulze G).toOuterMeasure
          {run | (run.iters : ℝ) ≤ κ * Real.logb 2 (m : ℝ)}).toReal = 1 := by
      have hmeas :
          (quickselectSchulze G).toOuterMeasure
            {run | (run.iters : ℝ) ≤ κ * Real.logb 2 (m : ℝ)} =
          ((quickselectSchulze G).map QuickselectRun.iters).toOuterMeasure
            {k : ℕ | (k : ℝ) ≤ κ * Real.logb 2 (m : ℝ)} := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      rw [hmeas, hmap_eq, PMF.toOuterMeasure_pure_apply]
      simp [hm1]
    rw [hprob1, hm1]
    simp
  · have hm2 : 2 ≤ m := by omega
    let r : ℕ := Nat.log 2 m
    let T : ℕ := Nat.floor (κ * Real.logb 2 (m : ℝ))
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_ge_one : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hm_pos)]
      simpa using (show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm2)
    have hr_le_logb : (r : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hm_pos)]
      have hpow : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hpow_r : ((2 ^ r : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpow
      simpa [Real.rpow_natCast] using hpow_r
    have hκ10 : (10 : ℝ) ≤ κ := le_max_left 10 (12 * c)
    have hκ12 : 12 * c ≤ κ := le_max_right 10 (12 * c)
    have hT_ge : (κ - 1) * Real.logb 2 (m : ℝ) ≤ (T : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (κ * Real.logb 2 (m : ℝ))
      nlinarith
    have hT_ge_9 : 9 * Real.logb 2 (m : ℝ) ≤ (T : ℝ) := by nlinarith
    have hT_pos : 0 < T := by
      have : (1 : ℝ) < (T : ℝ) := by nlinarith
      exact_mod_cast (show (0 : ℝ) < (T : ℝ) by linarith)
    have h2r_le_T : 2 * r ≤ T := by
      have : (2 * r : ℝ) ≤ (T : ℝ) := by linarith
      exact_mod_cast this
    let good : Set (QuickselectRun V) := {run | (run.iters : ℝ) ≤ κ * Real.logb 2 (m : ℝ)}
    have hcompl_sub : goodᶜ ⊆ {run | T < run.iters} := by
      intro run hrun
      change T < run.iters
      have hgt : κ * Real.logb 2 (m : ℝ) < (run.iters : ℝ) := by
        simpa [good] using hrun
      by_contra hle
      have hle' : (run.iters : ℝ) ≤ (T : ℝ) := by exact_mod_cast (not_lt.mp hle)
      have hT_le : (T : ℝ) ≤ κ * Real.logb 2 (m : ℝ) :=
        Nat.floor_le (by positivity)
      linarith
    have hfail_eq :
        ((quickselectSchulze G).toOuterMeasure {run | T < run.iters}).toReal =
          ((quickselectLoop G Finset.univ Finset.univ_nonempty).toOuterMeasure
            {x | T < x.2.1}).toReal := by
      have h1 :
          (quickselectSchulze G).toOuterMeasure {run | T < run.iters} =
          ((quickselectSchulze G).map QuickselectRun.iters).toOuterMeasure {k | T < k} := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      have h2 :
          (quickselectLoop G Finset.univ Finset.univ_nonempty).toOuterMeasure {x | T < x.2.1} =
          ((quickselectLoop G Finset.univ Finset.univ_nonempty).map fun r => r.2.1).toOuterMeasure
            {k | T < k} := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      rw [h1, h2, quickselectSchulze_map_iters]
    have hdom :
        ((quickselectLoop G Finset.univ Finset.univ_nonempty).toOuterMeasure
          {x | T < x.2.1}).toReal ≤ binomLtProb T r := by
      refine prob_loop_iters_gt_le_binomLtProb G T r Finset.univ Finset.univ_nonempty ?_
      rw [Finset.card_univ]
      exact Nat.lt_pow_succ_log_self (by norm_num) m
    have hcher := (binomLtProb_le_chernoff hT_pos h2r_le_T).2
    let μ : ℝ := (T : ℝ) / 2
    let δ : ℝ := 1 - 2 * (r : ℝ) / (T : ℝ)
    have hT_pos_r : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
    have hδ_ge : (7 / 9 : ℝ) ≤ δ := by
      dsimp only [δ]
      have h1 : 2 * (r : ℝ) / (T : ℝ) ≤ 2 / 9 := by
        rw [div_le_div_iff₀ hT_pos_r (by norm_num)]
        linarith
      linarith
    have hμ_ge : (9 / 20 : ℝ) * κ * Real.logb 2 (m : ℝ) ≤ μ := by
      dsimp only [μ]
      have h1 : (9 / 10 : ℝ) * κ ≤ κ - 1 := by linarith
      nlinarith
    have hlogb_ge_log : Real.log (m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [Real.logb]
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      exact le_div_iff₀ hlog2_pos |>.mpr (by nlinarith)
    have hexp_bound : Real.exp (-(δ ^ 2 * μ / 3)) ≤ 1 / ((m : ℝ) ^ c) := by
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hpow_eq : 1 / ((m : ℝ) ^ c) = Real.exp (-c * Real.log (m : ℝ)) := by
        rw [one_div, ← Real.rpow_neg hm_pos_r.le, Real.rpow_def_of_pos hm_pos_r]
        ring_nf
      rw [hpow_eq]
      apply Real.exp_le_exp.mpr
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      have h1 : (49 / 81 : ℝ) ≤ δ ^ 2 := by nlinarith
      have h2 : (49 / 81 : ℝ) * ((9 / 20 : ℝ) * κ * Real.log (m : ℝ)) ≤ δ ^ 2 * μ := by
        have hμ_ge' : (9 / 20 : ℝ) * κ * Real.log (m : ℝ) ≤ μ := by
          have : (9 / 20 : ℝ) * κ * Real.log (m : ℝ) ≤ (9 / 20 : ℝ) * κ * Real.logb 2 (m : ℝ) :=
            mul_le_mul_of_nonneg_left hlogb_ge_log (by positivity)
          linarith
        exact mul_le_mul h1 hμ_ge' (by positivity) (by positivity)
      nlinarith
    have hcompl_le : ((quickselectSchulze G).toOuterMeasure goodᶜ).toReal ≤ 1 / ((m : ℝ) ^ c) := by
      have h1 : ((quickselectSchulze G).toOuterMeasure goodᶜ).toReal ≤
          ((quickselectSchulze G).toOuterMeasure {run | T < run.iters}).toReal :=
        ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
          ((quickselectSchulze G).toOuterMeasure.mono hcompl_sub)
      exact h1.trans (hfail_eq.le.trans (hdom.trans (hcher.trans hexp_bound)))
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (quickselectSchulze G) good
    linarith

/-- **Theorem 2 (high-probability time bound)** (`main.tex:262-263`):
for every `c : ℝ` (in particular every `c > 0`), there exists `K > 0` such that for every
finite weighted directed graph `G` on `m ≥ 2` vertices, Algorithm 4 runs in at most
`K m² log₂ m` elementary operations with probability at least `1 - 1 / m^c`. -/
theorem quickselectSchulze_high_prob_steps (c : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W] [Nonempty V]
        (G : WeightedDigraph V W), 2 ≤ Fintype.card V →
        1 - 1 / ((Fintype.card V : ℝ) ^ c) ≤
          ((quickselectSchulze G).toOuterMeasure
            {run | (run.steps : ℝ) ≤
              K * (Fintype.card V : ℝ) ^ 2 * Real.logb 2 (Fintype.card V)}).toReal := by
  rcases quickselectSchulze_high_prob_iters c with ⟨κ, hκ_pos, hκ⟩
  refine ⟨7 * (κ + 1), by positivity, fun {V W} _ _ _ _ G hm2 => ?_⟩
  have hiter := hκ G
  have hlogb1 : (1 : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num)
      (by exact_mod_cast (show 0 < Fintype.card V by omega))]
    simpa using (show (2 : ℝ) ≤ (Fintype.card V : ℝ) by exact_mod_cast hm2)
  have hm_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm2
  have hsub :
      (quickselectSchulze G).support ∩
        {run | (run.iters : ℝ) ≤ κ * Real.logb 2 (Fintype.card V : ℝ)} ⊆
      {run | (run.steps : ℝ) ≤
        7 * (κ + 1) * (Fintype.card V : ℝ) ^ 2 * Real.logb 2 (Fintype.card V : ℝ)} := by
    rintro run ⟨hsupp, hit⟩
    change (run.iters : ℝ) ≤ κ * Real.logb 2 (Fintype.card V : ℝ) at hit
    change (run.steps : ℝ) ≤
      7 * (κ + 1) * (Fintype.card V : ℝ) ^ 2 * Real.logb 2 (Fintype.card V : ℝ)
    have hst : (run.steps : ℝ) ≤
        ((run.iters : ℝ) + 1) * (2 * (Fintype.card V : ℝ) ^ 2 + 5 * (Fintype.card V : ℝ)) := by
      have hnat := (quickselectSchulze_correct G hsupp).2.2.2.2
      have hreal : (run.steps : ℝ) ≤
          (((run.iters + 1) * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      exact hreal
    have hpoly : 2 * (Fintype.card V : ℝ) ^ 2 + 5 * (Fintype.card V : ℝ) ≤
        7 * (Fintype.card V : ℝ) ^ 2 := by nlinarith
    have hit1 : (run.iters : ℝ) + 1 ≤ (κ + 1) * Real.logb 2 (Fintype.card V : ℝ) := by nlinarith
    calc (run.steps : ℝ)
        ≤ ((run.iters : ℝ) + 1) * (2 * (Fintype.card V : ℝ) ^ 2 + 5 * (Fintype.card V : ℝ)) := hst
      _ ≤ ((κ + 1) * Real.logb 2 (Fintype.card V : ℝ)) * (7 * (Fintype.card V : ℝ) ^ 2) :=
          mul_le_mul hit1 hpoly (by positivity) (by positivity)
      _ = 7 * (κ + 1) * (Fintype.card V : ℝ) ^ 2 * Real.logb 2 (Fintype.card V : ℝ) := by ring
  have hmeas_inter :
      (quickselectSchulze G).toOuterMeasure
        ((quickselectSchulze G).support ∩
          {run | (run.iters : ℝ) ≤ κ * Real.logb 2 (Fintype.card V : ℝ)}) =
      (quickselectSchulze G).toOuterMeasure
        {run | (run.iters : ℝ) ≤ κ * Real.logb 2 (Fintype.card V : ℝ)} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun run => ?_
    by_cases hs : run ∈ (quickselectSchulze G).support
    · by_cases hi : (run.iters : ℝ) ≤ κ * Real.logb 2 (Fintype.card V : ℝ) <;>
        simp [hs, hi]
    · have h0 : quickselectSchulze G run = 0 :=
        not_ne_iff.mp ((PMF.mem_support_iff _ run).not.mp hs)
      by_cases hi : (run.iters : ℝ) ≤ κ * Real.logb 2 (Fintype.card V : ℝ) <;>
        simp [hs, hi, h0]
  have hmono :
      ((quickselectSchulze G).toOuterMeasure
        {run | (run.iters : ℝ) ≤ κ * Real.logb 2 (Fintype.card V : ℝ)}).toReal ≤
      ((quickselectSchulze G).toOuterMeasure
        {run | (run.steps : ℝ) ≤
          7 * (κ + 1) * (Fintype.card V : ℝ) ^ 2 * Real.logb 2 (Fintype.card V : ℝ)}).toReal := by
    rw [← hmeas_inter]
    exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((quickselectSchulze G).toOuterMeasure.mono hsub)
  exact hiter.trans hmono

end HighProbability

/-! ### Section 3.5: Algorithm 5 and Theorem 3 (`thm:all-maximal`, `main.tex:282-309`) -/

section AllMaximal

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]

/-- The finite set of all maximal elements of the Schulze order of `G`. -/
noncomputable def maximalElements (G : WeightedDigraph V W) : Finset V :=
  let := Classical.decPred fun x : V => (schulzeOrder G).IsMaximal x
  Finset.univ.filter fun x : V => (schulzeOrder G).IsMaximal x

theorem mem_maximalElements_iff (G : WeightedDigraph V W) (x : V) :
    x ∈ maximalElements G ↔ (schulzeOrder G).IsMaximal x := by
  classical
  unfold maximalElements
  simp

/-- Outer loop of **Algorithm 5** (`main.tex:295-306`): repeatedly run `quickselectLoop` on
the remaining candidate set `C` to find a maximal element `p`, pivot `C` on `p` via
Algorithm 3 (`schulzePivot`), and recurse on `C' = I \ {p}`, returning `(maximals, steps)`. -/
noncomputable def allMaximalLoop (G : WeightedDigraph V W) (C : Finset V) : PMF (Finset V × ℕ) :=
  if hC : C.Nonempty then
    (quickselectLoop G C hC).bind fun r =>
      if hp : r.1 ∈ C then
        let piv := schulzePivot G r.1 C
        let C' := piv.incomp.erase r.1
        have hlt : C'.card < C.card := by
          have hsub : C' ⊆ C := fun x hx =>
            ((mem_schulzePivot_incomp_iff G r.1 C x).mp (Finset.mem_of_mem_erase hx)).1
          exact Finset.card_lt_card ⟨hsub, fun h => (Finset.notMem_erase r.1 piv.incomp) (h hp)⟩
        (allMaximalLoop G C').map fun res => (insert r.1 res.1, r.2.2 + piv.steps + res.2)
      else
        PMF.pure (∅, 0)
  else
    PMF.pure (∅, 0)
termination_by C.card

/-- **Algorithm 5** (`main.tex:295-306`): find all maximal elements of the Schulze order of
`G`, returning `(maximalElementsFound, totalSteps)`. -/
noncomputable def allMaximalSchulze (G : WeightedDigraph V W) : PMF (Finset V × ℕ) :=
  allMaximalLoop G Finset.univ

/-- Helper for Algorithm 5: when `C` is an upper set and `p ∈ C` is maximal in `schulzeOrder G`,
`C' = (schulzePivot G p C).incomp.erase p` is again an upper set, `piv.greater = ∅`, and the
maximal elements of `G` inside `C'` are exactly `(C ∩ maximalElements G).erase p`. -/
private theorem allMaximal_step_inv (G : WeightedDigraph V W) {C : Finset V}
    (hup : IsUpperSet (schulzeOrder G) C) {p : V} (hpC : p ∈ C)
    (hpMax : (schulzeOrder G).IsMaximal p) :
    let piv := schulzePivot G p C
    let C' := piv.incomp.erase p
    piv.greater = ∅ ∧
    IsUpperSet (schulzeOrder G) C' ∧
    C' ∩ maximalElements G = (C ∩ maximalElements G).erase p := by
  intro piv C'
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact (StrictPartialOrder.isMaximal_iff _).mp hpMax x
      ((mem_schulzePivot_greater_iff G p C x).mp hx).2
  · rw [isUpperSet_iff]
    intro x y hx hxy
    rcases Finset.mem_erase.mp hx with ⟨hxp, hxI⟩
    rcases (mem_schulzePivot_incomp_iff G p C x).mp hxI with ⟨hxC, hxinc⟩
    have hyC : y ∈ C := (isUpperSet_iff _).mp hup hxC hxy
    have hyp : y ≠ p := by
      rintro rfl
      exact ((StrictPartialOrder.incomp_iff _).mp hxinc).1 hxy
    have hyinc : (schulzeOrder G).incomp y p := by
      rw [StrictPartialOrder.incomp_iff]
      refine ⟨fun hlt => ((StrictPartialOrder.incomp_iff _).mp hxinc).1
          ((schulzeOrder G).trans hxy hlt),
        fun hlt => (StrictPartialOrder.isMaximal_iff _).mp hpMax y hlt⟩
    exact Finset.mem_erase.mpr ⟨hyp, (mem_schulzePivot_incomp_iff G p C y).mpr ⟨hyC, hyinc⟩⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_erase, mem_maximalElements_iff,
      mem_schulzePivot_incomp_iff, C', piv]
    constructor
    · rintro ⟨⟨hxp, hxC, _⟩, hxmax⟩
      exact ⟨hxp, hxC, hxmax⟩
    · rintro ⟨hxp, hxC, hxmax⟩
      refine ⟨⟨hxp, hxC, ?_⟩, hxmax⟩
      rw [StrictPartialOrder.incomp_iff]
      exact ⟨(StrictPartialOrder.isMaximal_iff _).mp hxmax p,
        (StrictPartialOrder.isMaximal_iff _).mp hpMax x⟩

private theorem allMaximalLoop_support_spec (G : WeightedDigraph V W) :
    ∀ (n : ℕ) (C : Finset V), C.card = n → IsUpperSet (schulzeOrder G) C →
      ∀ res ∈ (allMaximalLoop G C).support,
        res.1 = C ∩ maximalElements G ∧
        res.2 ≤ C.card * (C.card + 1) * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hcard hup res hres
    rw [allMaximalLoop] at hres
    split_ifs at hres with hC
    · rw [PMF.mem_support_bind_iff] at hres
      rcases hres with ⟨r, hr_supp, hres_r⟩
      rcases quickselectLoop_isMaximal_of_isUpperSet G hC hup hr_supp with ⟨hrC, hrmax⟩
      have hspec := quickselectLoop_support_spec G C.card C hC rfl r hr_supp
      simp only [hrC, ↓reduceDIte, PMF.mem_support_map_iff] at hres_r
      rcases hres_r with ⟨res', hres', rfl⟩
      set piv := schulzePivot G r.1 C
      set C' := piv.incomp.erase r.1
      have hstep := allMaximal_step_inv G hup hrC hrmax
      have hC'_lt : C'.card < n := by
        rw [← hcard]
        have hsub : C' ⊆ C := fun x hx =>
          ((mem_schulzePivot_incomp_iff G r.1 C x).mp (Finset.mem_of_mem_erase hx)).1
        exact Finset.card_lt_card ⟨hsub, fun h => (Finset.notMem_erase r.1 piv.incomp) (h hrC)⟩
      rcases ih C'.card hC'_lt C' rfl hstep.2.1 res' hres' with ⟨hF', hst'⟩
      constructor
      · dsimp only
        rw [hF', hstep.2.2, Finset.insert_erase]
        exact Finset.mem_inter.mpr ⟨hrC, (mem_maximalElements_iff G r.1).mpr hrmax⟩
      · dsimp only
        set cost := 2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V
        have h1 : r.2.2 ≤ r.2.1 * cost := hspec.2.2.2
        have h2 : piv.steps ≤ cost := schulzePivot_steps_le G r.1 C
        have h3 : C'.card + 1 ≤ C.card := by omega
        have h4 : r.2.1 + 1 ≤ C.card := hspec.2.2.1
        have h5 : C'.card * (C'.card + 1) ≤ (C.card - 1) * C.card := by
          have : C'.card ≤ C.card - 1 := by omega
          exact Nat.mul_le_mul this h3
        calc r.2.2 + piv.steps + res'.2
            ≤ r.2.1 * cost + cost + C'.card * (C'.card + 1) * cost := by omega
          _ = (r.2.1 + 1 + C'.card * (C'.card + 1)) * cost := by ring
          _ ≤ (C.card + (C.card - 1) * C.card) * cost := Nat.mul_le_mul_right cost (by omega)
          _ ≤ (C.card * (C.card + 1)) * cost := by
              refine Nat.mul_le_mul_right cost ?_
              cases hCc : C.card with
              | zero => omega
              | succ t =>
                simp only [Nat.add_sub_cancel]
                nlinarith
    · rw [PMF.mem_support_pure_iff] at hres
      subst hres
      have hC_empty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      simp [hC_empty]

/-- **Theorem 3 (correctness)** (`thm:all-maximal`, `main.tex:287-309`): every outcome of
Algorithm 5 (`allMaximalSchulze G`) outputs the exact set `maximalElements G` of all maximal
elements of the Schulze order. -/
theorem allMaximalSchulze_correct (G : WeightedDigraph V W) {res : Finset V × ℕ}
    (hres : res ∈ (allMaximalSchulze G).support) :
    res.1 = maximalElements G := by
  have hspec := allMaximalLoop_support_spec G (Finset.univ : Finset V).card Finset.univ rfl
    (isUpperSet_univ (schulzeOrder G)) res hres
  simpa using hspec.1

private theorem allMaximalLoop_expected_steps_le (G : WeightedDigraph V W) :
    ∀ (n : ℕ) (C : Finset V), C.card = n → IsUpperSet (schulzeOrder G) C →
      expectedNat (allMaximalLoop G C) Prod.snd ≤
        ((C ∩ maximalElements G).card : ℝ) * (recR (Fintype.card V) + 1) *
          ((2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V : ℕ) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hcard hup
    rw [allMaximalLoop]
    split_ifs with hC
    · set cost : ℕ := 2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V
      set k : ℕ := (C ∩ maximalElements G).card
      have hk_pos : 1 ≤ k := by
        rcases hC with ⟨x, hxC⟩
        rcases (schulzeOrder G).exists_maximal_in_finset hxC with ⟨m, hmC, _, hmmax⟩
        have hmMax : (schulzeOrder G).IsMaximal m :=
          (StrictPartialOrder.isMaximal_iff _).mpr fun y hmy =>
            hmmax y ((isUpperSet_iff _).mp hup hmC hmy) hmy
        exact Finset.card_pos.mpr
          ⟨m, Finset.mem_inter.mpr ⟨hmC, (mem_maximalElements_iff G m).mpr hmMax⟩⟩
      have htsum_bind :
          expectedNat
            ((quickselectLoop G C hC).bind fun r =>
              if hp : r.1 ∈ C then
                let piv := schulzePivot G r.1 C
                let C' := piv.incomp.erase r.1
                (allMaximalLoop G C').map fun res => (insert r.1 res.1, r.2.2 + piv.steps + res.2)
              else PMF.pure (∅, 0)) Prod.snd ≤
            expectedNat (quickselectLoop G C hC) (fun r => r.2.2) + (cost : ℝ) +
              (((k - 1 : ℕ) : ℝ) * (recR (Fintype.card V) + 1) * (cost : ℝ)) := by
        let tailBound : ℝ := ((k - 1 : ℕ) : ℝ) * (recR (Fintype.card V) + 1) * (cost : ℝ)
        have htail_nn : 0 ≤ tailBound := by
          dsimp only [tailBound]
          have hrec_nn : 0 ≤ recR (Fintype.card V) := by
            have := recR_mono (Nat.zero_le (Fintype.card V))
            rwa [recR_zero] at this
          positivity
        have hstep_enn :
            ∀ r ∈ (quickselectLoop G C hC).support,
              (∑' res : Finset V × ℕ,
                (if hp : r.1 ∈ C then
                  let piv := schulzePivot G r.1 C
                  let C' := piv.incomp.erase r.1
                  (allMaximalLoop G C').map
                    (fun res => (insert r.1 res.1, r.2.2 + piv.steps + res.2))
                else PMF.pure (∅, 0)) res * (res.2 : ℝ≥0∞)) ≤
              ((r.2.2 + cost : ℕ) : ℝ≥0∞) + ENNReal.ofReal tailBound := by
          intro r hr
          rcases quickselectLoop_isMaximal_of_isUpperSet G hC hup hr with ⟨hrC, hrmax⟩
          simp only [hrC, ↓reduceDIte]
          rw [Cslib.Probability.PMF.tsum_map_mul]
          set piv := schulzePivot G r.1 C
          set C' := piv.incomp.erase r.1
          have hstep := allMaximal_step_inv G hup hrC hrmax
          have hC'_lt : C'.card < n := by
            rw [← hcard]
            have hsub : C' ⊆ C := fun x hx =>
              ((mem_schulzePivot_incomp_iff G r.1 C x).mp (Finset.mem_of_mem_erase hx)).1
            exact Finset.card_lt_card ⟨hsub, fun h => (Finset.notMem_erase r.1 piv.incomp) (h hrC)⟩
          have hrec_ih := ih C'.card hC'_lt C' rfl hstep.2.1
          have hk' : (C' ∩ maximalElements G).card = k - 1 := by
            rw [hstep.2.2, Finset.card_erase_of_mem]
            exact Finset.mem_inter.mpr ⟨hrC, (mem_maximalElements_iff G r.1).mpr hrmax⟩
          rw [hk', expectedNat_eq_toReal_tsum] at hrec_ih
          have hrec_ne_top :
              (∑' res : Finset V × ℕ, allMaximalLoop G C' res * (res.2 : ℝ≥0∞)) ≠ ⊤ := by
            have hbound : ∀ res ∈ (allMaximalLoop G C').support,
                res.2 ≤ C'.card * (C'.card + 1) * cost :=
              fun res hres => (allMaximalLoop_support_spec G C'.card C' rfl hstep.2.1 res hres).2
            have hle :
                (∑' res : Finset V × ℕ, allMaximalLoop G C' res * (res.2 : ℝ≥0∞)) ≤
                  ((C'.card * (C'.card + 1) * cost : ℕ) : ℝ≥0∞) := by
              calc (∑' res, allMaximalLoop G C' res * (res.2 : ℝ≥0∞))
                  ≤ ∑' res, allMaximalLoop G C' res *
                      ((C'.card * (C'.card + 1) * cost : ℕ) : ℝ≥0∞) := by
                    refine tsum_le_tsum fun res => ?_
                    by_cases h0 : allMaximalLoop G C' res = 0
                    · simp [h0]
                    · exact mul_le_mul_of_nonneg_left
                        (Nat.cast_le.mpr (hbound res ((PMF.mem_support_iff _ res).mpr h0))) zero_le
                _ = (∑' res, allMaximalLoop G C' res) *
                      ((C'.card * (C'.card + 1) * cost : ℕ) : ℝ≥0∞) := ENNReal.tsum_mul_right
                _ = ((C'.card * (C'.card + 1) * cost : ℕ) : ℝ≥0∞) := by
                    rw [(allMaximalLoop G C').tsum_coe, one_mul]
            exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
          have hrec_enn :
              (∑' res : Finset V × ℕ, allMaximalLoop G C' res * (res.2 : ℝ≥0∞)) ≤
                ENNReal.ofReal tailBound := by
            rw [← ENNReal.ofReal_toReal hrec_ne_top]
            exact ENNReal.ofReal_le_ofReal hrec_ih
          have hsplit :
              (∑' res : Finset V × ℕ,
                allMaximalLoop G C' res * ((r.2.2 + piv.steps + res.2 : ℕ) : ℝ≥0∞)) =
              ((r.2.2 + piv.steps : ℕ) : ℝ≥0∞) +
                ∑' res : Finset V × ℕ, allMaximalLoop G C' res * (res.2 : ℝ≥0∞) := by
            simp_rw [Nat.cast_add, mul_add]
            rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
              Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
              ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
              (allMaximalLoop G C').tsum_coe, one_mul, one_mul]
          rw [hsplit]
          have hpiv : piv.steps ≤ cost := schulzePivot_steps_le G r.1 C
          exact add_le_add (Nat.cast_le.mpr (by omega)) hrec_enn
        have htotal_enn :
            (∑' x : Finset V × ℕ,
              ((quickselectLoop G C hC).bind fun r =>
                if hp : r.1 ∈ C then
                  let piv := schulzePivot G r.1 C
                  let C' := piv.incomp.erase r.1
                  (allMaximalLoop G C').map fun res => (insert r.1 res.1, r.2.2 + piv.steps + res.2)
                else PMF.pure (∅, 0)) x * (x.2 : ℝ≥0∞)) ≤
            (∑' r, quickselectLoop G C hC r * (r.2.2 : ℝ≥0∞)) + (cost : ℝ≥0∞) +
              ENNReal.ofReal tailBound := by
          rw [Cslib.Probability.PMF.tsum_bind_mul]
          calc (∑' r, quickselectLoop G C hC r *
                ∑' res, (if hp : r.1 ∈ C then
                  let piv := schulzePivot G r.1 C
                  let C' := piv.incomp.erase r.1
                  (allMaximalLoop G C').map fun res => (insert r.1 res.1, r.2.2 + piv.steps + res.2)
                else PMF.pure (∅, 0)) res * (res.2 : ℝ≥0∞))
              ≤ ∑' r, quickselectLoop G C hC r *
                  (((r.2.2 + cost : ℕ) : ℝ≥0∞) + ENNReal.ofReal tailBound) := by
                refine tsum_le_tsum fun r => ?_
                by_cases h0 : quickselectLoop G C hC r = 0
                · simp [h0]
                · exact mul_le_mul_of_nonneg_left
                    (hstep_enn r ((PMF.mem_support_iff _ r).mpr h0)) zero_le
            _ = (∑' r, quickselectLoop G C hC r * (r.2.2 : ℝ≥0∞)) + (cost : ℝ≥0∞) +
                  ENNReal.ofReal tailBound := by
                simp_rw [Nat.cast_add, mul_add]
                rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
                  Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
                  ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
                  (quickselectLoop G C hC).tsum_coe, one_mul, one_mul]
        have hr22_ne_top :
            (∑' r, quickselectLoop G C hC r * (r.2.2 : ℝ≥0∞)) ≠ ⊤ := by
          have hbound : ∀ r ∈ (quickselectLoop G C hC).support, r.2.2 ≤ C.card * cost := by
            intro r hr
            have hs := quickselectLoop_support_spec G C.card C hC rfl r hr
            exact hs.2.2.2.trans (Nat.mul_le_mul_right cost hs.2.2.1.le)
          have hle :
              (∑' r, quickselectLoop G C hC r * (r.2.2 : ℝ≥0∞)) ≤
                ((C.card * cost : ℕ) : ℝ≥0∞) := by
            calc (∑' r, quickselectLoop G C hC r * (r.2.2 : ℝ≥0∞))
                ≤ ∑' r, quickselectLoop G C hC r * ((C.card * cost : ℕ) : ℝ≥0∞) := by
                  refine tsum_le_tsum fun r => ?_
                  by_cases h0 : quickselectLoop G C hC r = 0
                  · simp [h0]
                  · exact mul_le_mul_of_nonneg_left
                      (Nat.cast_le.mpr (hbound r ((PMF.mem_support_iff _ r).mpr h0))) zero_le
              _ = ((C.card * cost : ℕ) : ℝ≥0∞) := by
                  rw [ENNReal.tsum_mul_right, (quickselectLoop G C hC).tsum_coe, one_mul]
          exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
        have hrhs_ne_top :
            (∑' r, quickselectLoop G C hC r * (r.2.2 : ℝ≥0∞)) + (cost : ℝ≥0∞) +
              ENNReal.ofReal tailBound ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hr22_ne_top, ENNReal.natCast_ne_top _⟩,
            ENNReal.ofReal_ne_top⟩
        have hreal := ENNReal.toReal_mono hrhs_ne_top htotal_enn
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hr22_ne_top, ENNReal.natCast_ne_top _⟩)
            ENNReal.ofReal_ne_top,
          ENNReal.toReal_add hr22_ne_top (ENNReal.natCast_ne_top _),
          ENNReal.toReal_natCast, ENNReal.toReal_ofReal htail_nn] at hreal
        rw [expectedNat_eq_toReal_tsum, expectedNat_eq_toReal_tsum]
        exact hreal
      have hloop_steps :
          expectedNat (quickselectLoop G C hC) (fun r => r.2.2) ≤
            recR (Fintype.card V) * (cost : ℝ) := by
        have hB : ∀ r ∈ (quickselectLoop G C hC).support, r.2.1 * cost ≤ C.card * cost :=
          fun r hr => Nat.mul_le_mul_right cost
            (quickselectLoop_support_spec G C.card C hC rfl r hr).2.2.1.le
        have h1 := expectedNat_mono (quickselectLoop G C hC) (fun r => r.2.2)
          (fun r => r.2.1 * cost) hB
          (fun r hr => (quickselectLoop_support_spec G C.card C hC rfl r hr).2.2.2)
        rw [expectedNat_mul_const] at h1
        have h2 :
            expectedNat (quickselectLoop G C hC) (fun r => r.2.1) ≤ recR (Fintype.card V) := by
          rw [← expectedLoopIters_eq_expectedNat]
          exact (expectedLoopIters_le_recR G C.card C hC rfl).trans
            (recR_mono (Finset.card_le_univ C))
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
        ring
      calc expectedNat
            ((quickselectLoop G C hC).bind fun r =>
              if hp : r.1 ∈ C then
                let piv := schulzePivot G r.1 C
                let C' := piv.incomp.erase r.1
                (allMaximalLoop G C').map fun res => (insert r.1 res.1, r.2.2 + piv.steps + res.2)
              else PMF.pure (∅, 0)) Prod.snd
          ≤ expectedNat (quickselectLoop G C hC) (fun r => r.2.2) + (cost : ℝ) +
              ((k - 1 : ℕ) : ℝ) * (recR (Fintype.card V) + 1) * (cost : ℝ) := htsum_bind
        _ ≤ recR (Fintype.card V) * (cost : ℝ) + (cost : ℝ) +
              ((k - 1 : ℕ) : ℝ) * (recR (Fintype.card V) + 1) * (cost : ℝ) := by linarith
        _ = (((k - 1 : ℕ) : ℝ) + 1) * (recR (Fintype.card V) + 1) * (cost : ℝ) := by ring
        _ = (k : ℝ) * (recR (Fintype.card V) + 1) * (cost : ℝ) := by rw [hk_cast]
    · have hC_empty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      rw [expectedNat_pure]
      simp [hC_empty]

/-- **Theorem 3 (expected time bound)** (`thm:all-maximal`, `main.tex:287-290`):
Algorithm 5 (`allMaximalSchulze G`) computes all `k = (maximalElements G).card` maximal
elements of the Schulze order in expected time at most
`k * (R(m) + 1) * (2m^2 + 5m)`, and for all `m ≥ 2` at most `28 * k * m^2 * log m`
(`O(k m^2 log m)` uniformly in `k` and `m`). -/
theorem allMaximalSchulze_expected_steps_le (G : WeightedDigraph V W) :
    expectedNat (allMaximalSchulze G) Prod.snd ≤
      ((maximalElements G).card : ℝ) * (recR (Fintype.card V) + 1) *
        ((2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V : ℕ) : ℝ) := by
  have h := allMaximalLoop_expected_steps_le G (Finset.univ : Finset V).card Finset.univ rfl
    (isUpperSet_univ (schulzeOrder G))
  simpa [allMaximalSchulze] using h

/-- Uniform `O(k m² log m)` corollary of Theorem 3 (`thm:all-maximal`, `main.tex:287-290`):
for every weighted directed graph `G` on `m ≥ 2` vertices with `k` maximal Schulze elements,
the expected number of elementary operations of Algorithm 5 is at most `28 * k * m^2 * log m`. -/
theorem allMaximalSchulze_expected_steps_O (G : WeightedDigraph V W) (hm : 2 ≤ Fintype.card V) :
    expectedNat (allMaximalSchulze G) Prod.snd ≤
      28 * ((maximalElements G).card : ℝ) * (Fintype.card V : ℝ) ^ 2 *
        Real.log (Fintype.card V : ℝ) := by
  set m : ℕ := Fintype.card V
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := by
    have hlog_le : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm_r
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          norm_num
        have he1 : Real.exp 1 ≤ 4 := by
          have := Real.exp_one_lt_d9
          linarith
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hlog_exp := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at hlog_exp
    linarith
  have hrec : recR m + 1 ≤ 4 * Real.log (m : ℝ) := by
    rw [recR_eq_harmonic_sub_half hm]
    have hh : (harmonic m : ℝ) ≤ 1 + Real.log (m : ℝ) := harmonic_le_one_add_log m
    linarith
  have hpoly : ((2 * m ^ 2 + 5 * m : ℕ) : ℝ) ≤ 7 * (m : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hbase := allMaximalSchulze_expected_steps_le G
  have hprod : (recR m + 1) * ((2 * m ^ 2 + 5 * m : ℕ) : ℝ) ≤
      28 * (m : ℝ) ^ 2 * Real.log (m : ℝ) := by
    calc (recR m + 1) * ((2 * m ^ 2 + 5 * m : ℕ) : ℝ)
        ≤ (4 * Real.log (m : ℝ)) * (7 * (m : ℝ) ^ 2) :=
          mul_le_mul hrec hpoly (by positivity) (by positivity)
      _ = 28 * (m : ℝ) ^ 2 * Real.log (m : ℝ) := by ring
  calc expectedNat (allMaximalSchulze G) Prod.snd
      ≤ ((maximalElements G).card : ℝ) * (recR m + 1) * ((2 * m ^ 2 + 5 * m : ℕ) : ℝ) := hbase
    _ = ((maximalElements G).card : ℝ) * ((recR m + 1) * ((2 * m ^ 2 + 5 * m : ℕ) : ℝ)) := by
        ring
    _ ≤ ((maximalElements G).card : ℝ) * (28 * (m : ℝ) ^ 2 * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 28 * ((maximalElements G).card : ℝ) * (m : ℝ) ^ 2 * Real.log (m : ℝ) := by ring

end AllMaximal

end Papers.arxiv_2411_18790
