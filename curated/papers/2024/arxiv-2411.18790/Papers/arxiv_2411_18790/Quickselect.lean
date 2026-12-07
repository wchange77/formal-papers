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

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2411_18790.Subroutines
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quickselect for the Schulze Order: Correctness and Expected Time Analysis

This module formalizes Algorithm 1 (`alg:quickselect-top-heavy-partial`, `main.tex:71-80`),
Algorithm 4 (`alg:quickselect-schulze`, `main.tex:175-189`), Lemma 5 (`main.tex:193-195`),
Lemma 6 (`lem:iter-size`, `main.tex:211-215`), Corollary 1 (`cor:recurrence`,
`main.tex:221-228`), and Theorem 1 (`main.tex:238-240`) of Arora, Eppstein, and Le Huynh,
*Fast Schulze Voting Using Quickselect* (`arXiv:2411.18790`).

## Main definitions

* `quickselectTopHeavy`: Algorithm 1 (`alg:quickselect-top-heavy-partial`) for finding the top
  element of a top-heavy strict partial order.
* `quickselectLoop`, `quickselectSchulze`, `QuickselectRun`: Algorithm 4
  (`alg:quickselect-schulze`) returning `(winner, isUnique, iters, steps)` with exact coupled
  operation counts from `schulzePivot`.
* `expectedNat`, `expectedLoopIters`, `expectedSchulzeSteps`, `worstCaseIters`,
  `worstCaseTime`: exact `PMF`-based expectations and worst-case values $R(m)$ and $T(m)$ over
  all $m$-candidate weighted majority graphs.

## Main results

* `quickselectTopHeavy_correct`: correctness of Algorithm 1 on top-heavy strict partial orders.
* `quickselectSchulze_correct`: **Lemma 5** (`main.tex:193-195`) — Algorithm 4 always finds a
  maximal element of the Schulze order and correctly decides uniqueness / top-heaviness.
* `quickselect_iter_size_prob`: **Lemma 6** (`lem:iter-size`, `main.tex:211-215`) —
  $\Pr[|S'| \le i] \ge (i + 1) / s$ for $1 \le i < s$.
* `worstCaseIters_recurrence`: **Corollary 1** (`cor:recurrence`, `main.tex:221-228`) —
  exact recurrence $R(m) = 1 + \frac{1}{m} \sum_{i=1}^m R(i - 1)$ with $R(0) = R(1) = 0$.
* `worstCaseIters_asymptotic`, `worstCaseTime_isBigO`: **Theorem 1** (`main.tex:238-240`) —
  $R(m) = \ln m + O(1)$ and $T(m) = O(m^2 \log m)$.
-/

public section

namespace Papers.arxiv_2411_18790

open Filter Asymptotics Cslib.GameTheory.SocialChoice
open scoped ENNReal

/-! ### Expectation helper for bounded `ℕ`-valued observables on `PMF` -/

/-- Exact expectation of a `ℕ`-valued observable `f` under a `PMF`, computed via `ℝ≥0∞` sums
and converted to `ℝ`. -/
noncomputable def expectedNat {α : Type*} (μ : PMF α) (f : α → ℕ) : ℝ :=
  (∑' x, μ x * (f x : ℝ≥0∞)).toReal

theorem expectedNat_eq_toReal_tsum {α : Type*} (μ : PMF α) (f : α → ℕ) :
    expectedNat μ f = (∑' x, μ x * (f x : ℝ≥0∞)).toReal := by
  rfl

theorem expectedNat_nonneg {α : Type*} (μ : PMF α) (f : α → ℕ) : 0 ≤ expectedNat μ f :=
  ENNReal.toReal_nonneg

theorem expectedNat_pure {α : Type*} (a : α) (f : α → ℕ) :
    expectedNat (PMF.pure a) f = (f a : ℝ) := by
  classical
  unfold expectedNat
  rw [tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x hx
    simp [PMF.pure_apply, hx]

theorem expectedNat_le_of_support_le {α : Type*} (μ : PMF α) (f : α → ℕ) {B : ℕ}
    (hB : ∀ x ∈ μ.support, f x ≤ B) :
    expectedNat μ f ≤ (B : ℝ) := by
  have htsum : (∑' x, μ x * (f x : ℝ≥0∞)) ≤ (B : ℝ≥0∞) := by
    calc (∑' x, μ x * (f x : ℝ≥0∞))
        ≤ ∑' x, μ x * (B : ℝ≥0∞) := by
          refine tsum_le_tsum fun x => ?_
          by_cases hx : μ x = 0
          · simp [hx]
          · exact mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (hB x ((PMF.mem_support_iff μ x).mpr hx))) zero_le
      _ = (∑' x, μ x) * (B : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = 1 * (B : ℝ≥0∞) := by rw [μ.tsum_coe]
      _ = (B : ℝ≥0∞) := one_mul _
  unfold expectedNat
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top B) htsum

private theorem tsum_mul_nat_ne_top {α : Type*} (μ : PMF α) (f : α → ℕ) {B : ℕ}
    (hB : ∀ x ∈ μ.support, f x ≤ B) :
    (∑' x, μ x * (f x : ℝ≥0∞)) ≠ ⊤ := by
  have hle : (∑' x, μ x * (f x : ℝ≥0∞)) ≤ (B : ℝ≥0∞) := by
    calc (∑' x, μ x * (f x : ℝ≥0∞))
        ≤ ∑' x, μ x * (B : ℝ≥0∞) := by
          refine tsum_le_tsum fun x => ?_
          by_cases hx : μ x = 0
          · simp [hx]
          · exact mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (hB x ((PMF.mem_support_iff μ x).mpr hx))) zero_le
      _ = (∑' x, μ x) * (B : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = (B : ℝ≥0∞) := by rw [μ.tsum_coe, one_mul]
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top B) hle

theorem expectedNat_add_const {α : Type*} (μ : PMF α) (c : ℕ) (f : α → ℕ) {B : ℕ}
    (hB : ∀ x ∈ μ.support, f x ≤ B) :
    expectedNat μ (fun x => c + f x) = (c : ℝ) + expectedNat μ f := by
  unfold expectedNat
  have hsplit :
      (∑' x, μ x * ((c + f x : ℕ) : ℝ≥0∞)) =
        (c : ℝ≥0∞) + ∑' x, μ x * (f x : ℝ≥0∞) := by
    simp_rw [Nat.cast_add, mul_add]
    rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  rw [hsplit, ENNReal.toReal_add (ENNReal.natCast_ne_top c) (tsum_mul_nat_ne_top μ f hB)]
  simp

theorem expectedNat_map {α β : Type*} (μ : PMF α) (g : α → β) (f : β → ℕ) :
    expectedNat (μ.map g) f = expectedNat μ (fun a => f (g a)) := by
  unfold expectedNat
  rw [Cslib.Probability.PMF.tsum_map_mul]

theorem expectedNat_uniformOfFinset_bind {α β : Type*} (S : Finset α) (hS : S.Nonempty)
    (k : α → PMF β) (f : β → ℕ) {B : ℕ}
    (hB : ∀ a ∈ S, ∀ b ∈ (k a).support, f b ≤ B) :
    expectedNat ((Cslib.Probability.PMF.uniformOfFinset S hS).bind k) f =
      (1 / (S.card : ℝ)) * ∑ a ∈ S, expectedNat (k a) f := by
  classical
  unfold expectedNat
  rw [Cslib.Probability.PMF.tsum_bind_mul]
  have htsum_eq :
      (∑' a, Cslib.Probability.PMF.uniformOfFinset S hS a * ∑' b, k a b * (f b : ℝ≥0∞)) =
        (S.card : ℝ≥0∞)⁻¹ * ∑ a ∈ S, ∑' b, k a b * (f b : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := S) (fun a ha => by
      simp [Cslib.Probability.PMF.uniformOfFinset_apply, ha])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [Cslib.Probability.PMF.uniformOfFinset_apply, ha]
  rw [htsum_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  congr 1
  rw [ENNReal.toReal_sum]
  intro a ha
  exact tsum_mul_nat_ne_top (k a) f (hB a ha)

theorem expectedNat_mono {α : Type*} (μ : PMF α) (f g : α → ℕ) {B : ℕ}
    (hB : ∀ x ∈ μ.support, g x ≤ B) (hle : ∀ x ∈ μ.support, f x ≤ g x) :
    expectedNat μ f ≤ expectedNat μ g := by
  unfold expectedNat
  refine ENNReal.toReal_mono (tsum_mul_nat_ne_top μ g hB) ?_
  refine tsum_le_tsum fun x => ?_
  by_cases hx : μ x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hle x ((PMF.mem_support_iff μ x).mpr hx))) zero_le

theorem expectedNat_mul_const {α : Type*} (μ : PMF α) (c : ℕ) (f : α → ℕ) :
    expectedNat μ (fun x => f x * c) = expectedNat μ f * (c : ℝ) := by
  unfold expectedNat
  have h : (∑' x, μ x * ((f x * c : ℕ) : ℝ≥0∞)) =
      (∑' x, μ x * (f x : ℝ≥0∞)) * (c : ℝ≥0∞) := by
    simp_rw [Nat.cast_mul, ← mul_assoc]
    exact ENNReal.tsum_mul_right
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-! ### Algorithm 1: Quickselect on a top-heavy strict partial order (`main.tex:71-80`) -/

section TopHeavyQuickselect

variable {V : Type*}

/-- Subset of `S` strictly greater than pivot `p` under `ord`. -/
noncomputable def strictUpperIn (ord : StrictPartialOrder V) (S : Finset V) (p : V) : Finset V :=
  let := Classical.decPred fun x : V => ord.lt p x
  S.filter fun x => ord.lt p x

theorem mem_strictUpperIn_iff (ord : StrictPartialOrder V) (S : Finset V) (p x : V) :
    x ∈ strictUpperIn ord S p ↔ x ∈ S ∧ ord.lt p x := by
  classical
  unfold strictUpperIn
  simp

theorem strictUpperIn_subset (ord : StrictPartialOrder V) (S : Finset V) (p : V) :
    strictUpperIn ord S p ⊆ S := by
  intro x hx
  exact ((mem_strictUpperIn_iff ord S p x).mp hx).1

theorem not_mem_strictUpperIn_self (ord : StrictPartialOrder V) (S : Finset V) (p : V) :
    p ∉ strictUpperIn ord S p := by
  intro h
  exact ord.irrefl p ((mem_strictUpperIn_iff ord S p p).mp h).2

theorem strictUpperIn_card_lt (ord : StrictPartialOrder V) {S : Finset V} {p : V} (hp : p ∈ S) :
    (strictUpperIn ord S p).card < S.card :=
  Finset.card_lt_card
    ⟨strictUpperIn_subset ord S p, fun hsub => not_mem_strictUpperIn_self ord S p (hsub hp)⟩

/-- Next candidate set `S'` after pivoting on `p ∈ S` (`main.tex:184`): `H` if `H` is nonempty,
otherwise `{p}`. -/
noncomputable def nextCandidateSet (ord : StrictPartialOrder V) (S : Finset V) (p : V) :
    Finset V :=
  if (strictUpperIn ord S p).Nonempty then strictUpperIn ord S p else {p}

theorem nextCandidateSet_nonempty (ord : StrictPartialOrder V) (S : Finset V) (p : V) :
    (nextCandidateSet ord S p).Nonempty := by
  unfold nextCandidateSet
  split_ifs with hH
  · exact hH
  · exact Finset.singleton_nonempty p

theorem nextCandidateSet_subset (ord : StrictPartialOrder V) {S : Finset V} {p : V} (hp : p ∈ S) :
    nextCandidateSet ord S p ⊆ S := by
  unfold nextCandidateSet
  split_ifs with hH
  · exact strictUpperIn_subset ord S p
  · exact Finset.singleton_subset_iff.mpr hp

theorem nextCandidateSet_card_lt (ord : StrictPartialOrder V) {S : Finset V}
    (hcard : 1 < S.card) {p : V} (hp : p ∈ S) :
    (nextCandidateSet ord S p).card < S.card := by
  unfold nextCandidateSet
  split_ifs with hH
  · exact strictUpperIn_card_lt ord hp
  · simpa using hcard

/-- **Algorithm 1** (`alg:quickselect-top-heavy-partial`, `main.tex:71-80`): quickselect for
the unique top element of a top-heavy strict partial order, returning `(winner, rounds)`. -/
noncomputable def quickselectTopHeavy (ord : StrictPartialOrder V) (S : Finset V)
    (hS : S.Nonempty) : PMF (V × ℕ) :=
  let := Classical.decEq V
  (Cslib.Probability.PMF.uniformOfFinset S hS).bind fun p =>
    if hp : p ∈ S then
      let H := strictUpperIn ord S p
      if hH : H.Nonempty then
        (quickselectTopHeavy ord H hH).map fun r => (r.1, r.2 + 1)
      else
        PMF.pure (p, 1)
    else
      PMF.pure (p, 0)
termination_by S.card
decreasing_by
  exact strictUpperIn_card_lt ord hp

/-- Correctness of Algorithm 1 (`main.tex:78`): on any subset `S` containing the unique top
element `t` of a top-heavy strict partial order, whenever `H` is empty the incomparable set `I`
equals `{p}` and `p = t`, and every output of `quickselectTopHeavy` is `t`. -/
theorem quickselectTopHeavy_correct (ord : StrictPartialOrder V) {t : V} (ht : ord.IsTop t) :
    ∀ (n : ℕ) (S : Finset V) (hS : S.Nonempty), S.card = n → t ∈ S →
      ∀ r ∈ (quickselectTopHeavy ord S hS).support, r.1 = t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hcard htS r hr
    rw [quickselectTopHeavy] at hr
    rw [PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨p, hp_supp, hr_p⟩
    have hpS : p ∈ S := by
      have hne : Cslib.Probability.PMF.uniformOfFinset S hS p ≠ 0 :=
        (PMF.mem_support_iff _ p).mp hp_supp
      by_contra hnot
      exact hne (by simp [Cslib.Probability.PMF.uniformOfFinset_apply, hnot])
    simp only [hpS, ↓reduceDIte] at hr_p
    split_ifs at hr_p with hH
    · rw [PMF.mem_support_map_iff] at hr_p
      rcases hr_p with ⟨r', hr', rfl⟩
      have hpt : p ≠ t := by
        intro hpt_eq
        rcases hH with ⟨x, hx⟩
        have htx : ord.lt t x := by
          rw [← hpt_eq]
          exact ((mem_strictUpperIn_iff ord S p x).mp hx).2
        exact (StrictPartialOrder.isMaximal_iff ord).mp (ht.isMaximal ord) x htx
      have htH : t ∈ strictUpperIn ord S p :=
        (mem_strictUpperIn_iff ord S p t).mpr ⟨htS, (StrictPartialOrder.isTop_iff ord).mp ht p hpt⟩
      have hlt : (strictUpperIn ord S p).card < n := by
        rw [← hcard]
        exact strictUpperIn_card_lt ord hpS
      exact ih (strictUpperIn ord S p).card hlt (strictUpperIn ord S p) hH rfl htH r' hr'
    · rw [PMF.mem_support_pure_iff] at hr_p
      subst hr_p
      by_contra hpt
      have htH : t ∈ strictUpperIn ord S p :=
        (mem_strictUpperIn_iff ord S p t).mpr ⟨htS, (StrictPartialOrder.isTop_iff ord).mp ht p hpt⟩
      exact hH ⟨t, htH⟩

end TopHeavyQuickselect

/-! ### Algorithm 4: Quickselect for the Schulze order & Lemma 5 (`main.tex:175-201`) -/

section MainAlgorithm

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]

/-- Output of Algorithm 4 (`alg:quickselect-schulze`, `main.tex:175-189`): a maximal element
`winner`, Boolean flag `isUnique` testing top-heaviness, number of while-loop iterations
`iters`, and exact coupled elementary step count `steps`. -/
@[ext]
structure QuickselectRun (V : Type*) where
  /-- The returned maximal element `p` of the Schulze order. -/
  winner : V
  /-- `true` iff `p` is the unique maximal element (top-heavy order). -/
  isUnique : Bool
  /-- Number of iterations executed by the while loop of Algorithm 4. -/
  iters : ℕ
  /-- Total elementary operations across all calls to Algorithm 3 (`schulzePivot`). -/
  steps : ℕ

/-- The while loop of Algorithm 4 (`alg:quickselect-schulze`, `main.tex:180-185`) starting from
any nonempty subset `S`, returning `(p, iters, steps)`. Also reused by Algorithm 5
(`sec:all-maximal`, `main.tex:301`). -/
noncomputable def quickselectLoop (G : WeightedDigraph V W) (S : Finset V) (hS : S.Nonempty) :
    PMF (V × ℕ × ℕ) :=
  if hcard : 1 < S.card then
    (Cslib.Probability.PMF.uniformOfFinset S hS).bind fun p =>
      if hp : p ∈ S then
        let piv := schulzePivot G p S
        let S' := if piv.greater.Nonempty then piv.greater else {p}
        have hS' : S'.Nonempty := by
          dsimp only [S']
          split_ifs with hH
          · exact hH
          · exact Finset.singleton_nonempty p
        have hlt : S'.card < S.card := by
          dsimp only [S']
          split_ifs with hH
          · refine Finset.card_lt_card
              ⟨fun x hx => ((mem_schulzePivot_greater_iff G p S x).mp hx).1, fun hsub => ?_⟩
            have hpH := hsub hp
            exact (schulzeOrder G).irrefl p ((mem_schulzePivot_greater_iff G p S p).mp hpH).2
          · simpa using hcard
        (quickselectLoop G S' hS').map fun r => (r.1, r.2.1 + 1, piv.steps + r.2.2)
      else
        PMF.pure (p, 0, 0)
  else
    PMF.pure (Classical.choose hS, 0, 0)
termination_by S.card

/-- **Algorithm 4** (`alg:quickselect-schulze`, `main.tex:175-189`): run the randomized
quickselect while loop from `S = Finset.univ` to obtain a maximal element `p`, then call
Algorithm 3 (`schulzePivot`) once more on all candidates `Finset.univ` (as clarified in
`main.tex:191, 200`) to test whether `I` is a singleton. -/
noncomputable def quickselectSchulze (G : WeightedDigraph V W) [Nonempty V] :
    PMF (QuickselectRun V) :=
  (quickselectLoop G Finset.univ Finset.univ_nonempty).map fun r =>
    let check := schulzePivot G r.1 Finset.univ
    { winner := r.1
      isUnique := decide (check.incomp.card = 1)
      iters := r.2.1
      steps := r.2.2 + check.steps }

/-- The set `H` returned by `schulzePivot G p S` coincides with
`strictUpperIn (schulzeOrder G) S p`. -/
theorem schulzePivot_greater_eq_strictUpperIn (G : WeightedDigraph V W) (p : V) (S : Finset V) :
    (schulzePivot G p S).greater = strictUpperIn (schulzeOrder G) S p := by
  ext x
  rw [mem_schulzePivot_greater_iff, mem_strictUpperIn_iff]

/-- The next candidate set selected inside `quickselectLoop` coincides with
`nextCandidateSet (schulzeOrder G) S p`. -/
theorem quickselectLoop_nextSet_eq (G : WeightedDigraph V W) (p : V) (S : Finset V) :
    (if (schulzePivot G p S).greater.Nonempty then (schulzePivot G p S).greater else {p}) =
      nextCandidateSet (schulzeOrder G) S p := by
  rw [schulzePivot_greater_eq_strictUpperIn]
  rfl

/-- An upper set `S` in a strict partial order is closed upward: `x ∈ S` and `x < y` imply
`y ∈ S`. -/
def IsUpperSet (ord : StrictPartialOrder V) (S : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ S → ord.lt x y → y ∈ S

omit [Fintype V] [DecidableEq V] in
theorem isUpperSet_iff (ord : StrictPartialOrder V) {S : Finset V} :
    IsUpperSet ord S ↔ ∀ ⦃x y : V⦄, x ∈ S → ord.lt x y → y ∈ S := by
  rfl

theorem quickselectLoop_eq_pure_of_card_le_one (G : WeightedDigraph V W) {S : Finset V}
    (hS : S.Nonempty) (hcard : S.card ≤ 1) :
    quickselectLoop G S hS = PMF.pure (Classical.choose hS, 0, 0) := by
  have hnot : ¬ (1 < S.card) := by omega
  rw [quickselectLoop]
  simp only [hnot, ↓reduceDIte]

theorem quickselectLoop_eq_bind_of_one_lt_card (G : WeightedDigraph V W) {S : Finset V}
    (hS : S.Nonempty) (hcard : 1 < S.card) :
    quickselectLoop G S hS =
      (Cslib.Probability.PMF.uniformOfFinset S hS).bind fun p =>
        if p ∈ S then
          (quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
            (nextCandidateSet_nonempty (schulzeOrder G) S p)).map fun r =>
            (r.1, r.2.1 + 1, (schulzePivot G p S).steps + r.2.2)
        else
          PMF.pure (p, 0, 0) := by
  rw [quickselectLoop]
  simp only [hcard, ↓reduceDIte]
  congr 1
  funext p
  by_cases hp : p ∈ S
  · simp only [hp, ↓reduceDIte, ↓reduceIte]
    have hpmf :
        quickselectLoop G
          (if (schulzePivot G p S).greater.Nonempty then (schulzePivot G p S).greater else {p})
          (by
            split_ifs with hH
            · exact hH
            · exact Finset.singleton_nonempty p) =
        quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
          (nextCandidateSet_nonempty (schulzeOrder G) S p) := by
      congr 1
      exact quickselectLoop_nextSet_eq G p S
    rw [hpmf]
  · simp only [hp, ↓reduceDIte, ↓reduceIte]

theorem quickselectSchulze_map_iters (G : WeightedDigraph V W) [Nonempty V] :
    (quickselectSchulze G).map QuickselectRun.iters =
      (quickselectLoop G Finset.univ Finset.univ_nonempty).map fun r => r.2.1 := by
  unfold quickselectSchulze
  rw [PMF.map_comp]
  rfl

omit [DecidableEq V] in
theorem isUpperSet_univ (ord : StrictPartialOrder V) : IsUpperSet ord Finset.univ :=
  fun _ _ _ _ => Finset.mem_univ _

/-- Loop invariant and correctness of `quickselectLoop` on any nonempty subset `S`:
every outcome `(p, iters, steps)` in the support satisfies `p ∈ S`, `p` is maximal in `S`,
`iters < S.card`, and `steps ≤ iters * (2 * m^2 + 5 * m)`. -/
theorem quickselectLoop_support_spec (G : WeightedDigraph V W) :
    ∀ (n : ℕ) (S : Finset V) (hS : S.Nonempty), S.card = n →
      ∀ r ∈ (quickselectLoop G S hS).support,
        r.1 ∈ S ∧
        (∀ y ∈ S, ¬ (schulzeOrder G).lt r.1 y) ∧
        r.2.1 < S.card ∧
        r.2.2 ≤ r.2.1 * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hcard r hr
    rw [quickselectLoop] at hr
    split_ifs at hr with hgt
    · rw [PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨p, hp_supp, hr_p⟩
      have hpS : p ∈ S := by
        have hne : Cslib.Probability.PMF.uniformOfFinset S hS p ≠ 0 :=
          (PMF.mem_support_iff _ p).mp hp_supp
        by_contra hnot
        exact hne (by simp [Cslib.Probability.PMF.uniformOfFinset_apply, hnot])
      simp only [hpS, ↓reduceDIte] at hr_p
      rw [PMF.mem_support_map_iff] at hr_p
      rcases hr_p with ⟨r', hr', rfl⟩
      set S' :=
        if (schulzePivot G p S).greater.Nonempty then (schulzePivot G p S).greater else {p}
      have hS'_eq : S' = nextCandidateSet (schulzeOrder G) S p :=
        quickselectLoop_nextSet_eq G p S
      have hS'_lt : S'.card < n := by
        rw [← hcard, hS'_eq]
        exact nextCandidateSet_card_lt (schulzeOrder G) hgt hpS
      have hrec := ih S'.card hS'_lt S' (by
        rw [hS'_eq]
        exact nextCandidateSet_nonempty (schulzeOrder G) S p) rfl r' hr'
      rcases hrec with ⟨hr'S', hr'max, hr'iters, hr'steps⟩
      have hS'_sub : S' ⊆ S := by
        rw [hS'_eq]
        exact nextCandidateSet_subset (schulzeOrder G) hpS
      refine ⟨hS'_sub hr'S', ?_, by dsimp only; omega, ?_⟩
      · intro y hyS hlt
        by_cases hH : (schulzePivot G p S).greater.Nonempty
        · have hS'_H : S' = (schulzePivot G p S).greater := by simp [S', hH]
          have hr'H : r'.1 ∈ (schulzePivot G p S).greater := hS'_H ▸ hr'S'
          have hpr' : (schulzeOrder G).lt p r'.1 :=
            ((mem_schulzePivot_greater_iff G p S r'.1).mp hr'H).2
          have hpy : (schulzeOrder G).lt p y := (schulzeOrder G).trans hpr' hlt
          have hyS' : y ∈ S' := by
            rw [hS'_H, mem_schulzePivot_greater_iff]
            exact ⟨hyS, hpy⟩
          exact hr'max y hyS' hlt
        · have hS'_sing : S' = {p} := by simp [S', hH]
          have hr'_eq : r'.1 = p := Finset.mem_singleton.mp (hS'_sing ▸ hr'S')
          rw [hr'_eq] at hlt
          exact hH ⟨y, (mem_schulzePivot_greater_iff G p S y).mpr ⟨hyS, hlt⟩⟩
      · dsimp only
        have hpiv := schulzePivot_steps_le G p S
        calc (schulzePivot G p S).steps + r'.2.2
            ≤ (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) +
                r'.2.1 * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) := by omega
          _ = (r'.2.1 + 1) * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) := by ring
    · rw [PMF.mem_support_pure_iff] at hr
      subst hr
      have hcard1 : S.card = 1 := by
        have hpos : 0 < S.card := Finset.card_pos.mpr hS
        omega
      have hpS : Classical.choose hS ∈ S := Classical.choose_spec hS
      refine ⟨hpS, ?_, by dsimp only; omega, by simp⟩
      intro y hyS hlt
      rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
      have hp_eq : Classical.choose hS = a := Finset.mem_singleton.mp (ha ▸ hpS)
      have hy_eq : y = a := Finset.mem_singleton.mp (ha ▸ hyS)
      rw [hp_eq, hy_eq] at hlt
      exact (schulzeOrder G).irrefl a hlt

/-- If `S` is a nonempty upper set in `schulzeOrder G`, every vertex returned by
`quickselectLoop G S hS` is maximal in the entire Schulze order. -/
theorem quickselectLoop_isMaximal_of_isUpperSet (G : WeightedDigraph V W) {S : Finset V}
    (hS : S.Nonempty) (hup : IsUpperSet (schulzeOrder G) S)
    {r : V × ℕ × ℕ} (hr : r ∈ (quickselectLoop G S hS).support) :
    r.1 ∈ S ∧ (schulzeOrder G).IsMaximal r.1 := by
  rcases quickselectLoop_support_spec G S.card S hS rfl r hr with ⟨hrS, hrmax, _, _⟩
  refine ⟨hrS, (StrictPartialOrder.isMaximal_iff _).mpr fun y hlt => ?_⟩
  exact hrmax y (hup hrS hlt) hlt

/-- **Lemma 5** (`main.tex:193-195`): Algorithm 4 (`quickselectSchulze`) always finds a
maximal element of the Schulze order, finds `H = ∅` in Step 4, correctly decides whether it is
the unique maximal element (equivalently, whether the Schulze order is top-heavy), and has
coupled total step count bounded by `(iters + 1) * (2m^2 + 5m)`. -/
theorem quickselectSchulze_correct (G : WeightedDigraph V W) [Nonempty V]
    {run : QuickselectRun V} (hrun : run ∈ (quickselectSchulze G).support) :
    (schulzeOrder G).IsMaximal run.winner ∧
    (schulzePivot G run.winner Finset.univ).greater = ∅ ∧
    (run.isUnique = true ↔ (schulzeOrder G).IsTop run.winner) ∧
    (run.isUnique = true ↔ (schulzeOrder G).IsTopHeavy) ∧
    run.steps ≤ (run.iters + 1) * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) := by
  rw [quickselectSchulze, PMF.mem_support_map_iff] at hrun
  rcases hrun with ⟨r, hr, rfl⟩
  have hspec := quickselectLoop_support_spec G (Finset.univ : Finset V).card Finset.univ
    Finset.univ_nonempty rfl r hr
  have hmax : (schulzeOrder G).IsMaximal r.1 :=
    (StrictPartialOrder.isMaximal_iff _).mpr fun y hlt => hspec.2.1 y (Finset.mem_univ y) hlt
  have hH_empty : (schulzePivot G r.1 Finset.univ).greater = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    exact (StrictPartialOrder.isMaximal_iff _).mp hmax y
      ((mem_schulzePivot_greater_iff G r.1 Finset.univ y).mp hy).2
  have hr_mem_I : r.1 ∈ (schulzePivot G r.1 Finset.univ).incomp := by
    rw [mem_schulzePivot_incomp_iff]
    exact ⟨Finset.mem_univ r.1, StrictPartialOrder.incomp_refl _ r.1⟩
  have huniq_top : decide ((schulzePivot G r.1 Finset.univ).incomp.card = 1) = true ↔
      (schulzeOrder G).IsTop r.1 := by
    rw [decide_eq_true_eq, Finset.card_eq_one]
    constructor
    · rintro ⟨a, ha⟩
      have hra : r.1 = a := Finset.mem_singleton.mp (ha ▸ hr_mem_I)
      subst hra
      rw [StrictPartialOrder.isTop_iff]
      intro x hxr
      rcases (schulzeOrder G).lt_or_incomp_or_gt x r.1 with hlt | hinc | hgt
      · exact hlt
      · have hxI : x ∈ (schulzePivot G r.1 Finset.univ).incomp :=
          (mem_schulzePivot_incomp_iff G r.1 Finset.univ x).mpr ⟨Finset.mem_univ x, hinc⟩
        exact absurd (Finset.mem_singleton.mp (ha ▸ hxI)) hxr
      · exact absurd hgt ((StrictPartialOrder.isMaximal_iff _).mp hmax x)
    · intro htop
      refine ⟨r.1, ?_⟩
      ext x
      rw [mem_schulzePivot_incomp_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hinc⟩
        by_contra hxr
        exact ((StrictPartialOrder.incomp_iff _).mp hinc).1
          ((StrictPartialOrder.isTop_iff _).mp htop x hxr)
      · rintro rfl
        exact ⟨Finset.mem_univ r.1, StrictPartialOrder.incomp_refl _ r.1⟩
  have huniq_topHeavy : decide ((schulzePivot G r.1 Finset.univ).incomp.card = 1) = true ↔
      (schulzeOrder G).IsTopHeavy := by
    rw [huniq_top, StrictPartialOrder.isTopHeavy_iff_exists_isTop]
    refine ⟨fun h => ⟨r.1, h⟩, ?_⟩
    rintro ⟨t, ht⟩
    have hrt : r.1 = t := ((StrictPartialOrder.isTop_iff_unique_isMaximal _ t).mp ht).2 r.1 hmax
    rwa [hrt]
  have hsteps :
      r.2.2 + (schulzePivot G r.1 Finset.univ).steps ≤
        (r.2.1 + 1) * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) := by
    have h1 := hspec.2.2.2
    have h2 := schulzePivot_steps_le G r.1 Finset.univ
    calc r.2.2 + (schulzePivot G r.1 Finset.univ).steps
        ≤ r.2.1 * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) +
            (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) := by omega
      _ = (r.2.1 + 1) * (2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V) := by ring
  exact ⟨hmax, hH_empty, huniq_top, huniq_topHeavy, hsteps⟩

/-- Remark (`main.tex:191`): for any maximal element `p` of the Schulze order with incomparable
set `I = (schulzePivot G p Finset.univ).incomp`, the maximal elements of the whole Schulze order
coincide with the maximal elements of `I`, and when the order is not top-heavy there are at
least two maximal elements (`p` and any maximal element of `I.erase p`). -/
theorem maximal_eq_maximal_in_incomp (G : WeightedDigraph V W) {p : V}
    (hp : (schulzeOrder G).IsMaximal p) :
    let I := (schulzePivot G p Finset.univ).incomp
    (∀ x : V, (schulzeOrder G).IsMaximal x ↔ x ∈ I ∧ ∀ y ∈ I, ¬ (schulzeOrder G).lt x y) ∧
    (¬ (schulzeOrder G).IsTopHeavy →
      ∃ q ∈ I.erase p, q ≠ p ∧ (schulzeOrder G).IsMaximal q) := by
  intro I
  have hI_iff : ∀ x : V, x ∈ I ↔ (schulzeOrder G).incomp x p := fun x => by
    simp [I, mem_schulzePivot_incomp_iff]
  have hI_up : IsUpperSet (schulzeOrder G) I := by
    intro x y hx hxy
    rw [hI_iff, StrictPartialOrder.incomp_iff] at hx ⊢
    refine ⟨fun hyp => hx.1 ((schulzeOrder G).trans hxy hyp),
      fun hpy => (StrictPartialOrder.isMaximal_iff _).mp hp y hpy⟩
  constructor
  · intro x
    constructor
    · intro hxmax
      refine ⟨?_, fun y _ => (StrictPartialOrder.isMaximal_iff _).mp hxmax y⟩
      rw [hI_iff, StrictPartialOrder.incomp_iff]
      exact ⟨(StrictPartialOrder.isMaximal_iff _).mp hxmax p,
        (StrictPartialOrder.isMaximal_iff _).mp hp x⟩
    · rintro ⟨hxI, hxmaxI⟩
      rw [StrictPartialOrder.isMaximal_iff]
      intro y hxy
      exact hxmaxI y (hI_up hxI hxy) hxy
  · intro hnotTH
    have hex : ∃ x ∈ I.erase p, True := by
      by_contra hall
      push Not at hall
      apply hnotTH
      rw [StrictPartialOrder.isTopHeavy_iff_exists_isTop]
      refine ⟨p, (StrictPartialOrder.isTop_iff _).mpr fun x hxp => ?_⟩
      rcases (schulzeOrder G).lt_or_incomp_or_gt x p with hlt | hinc | hgt
      · exact hlt
      · exact False.elim (hall x (Finset.mem_erase.mpr ⟨hxp, (hI_iff x).mpr hinc⟩))
      · exact absurd hgt ((StrictPartialOrder.isMaximal_iff _).mp hp x)
    rcases hex with ⟨x, hx, _⟩
    rcases (schulzeOrder G).exists_maximal_in_finset hx with ⟨q, hq, _, hqmax⟩
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqI : q ∈ I := (Finset.mem_erase.mp hq).2
    refine ⟨q, hq, hqp, (StrictPartialOrder.isMaximal_iff _).mpr fun y hqy => ?_⟩
    have hyI : y ∈ I := hI_up hqI hqy
    have hyp : y ≠ p := by
      rintro rfl
      exact ((StrictPartialOrder.incomp_iff _).mp ((hI_iff q).mp hqI)).1 hqy
    exact hqmax y (Finset.mem_erase.mpr ⟨hyp, hyI⟩) hqy

end MainAlgorithm

/-! ### Lemma 6 (`lem:iter-size`), Corollary 1 (`cor:recurrence`), and Theorem 1 -/

section ExpectedTime

/-- One-iteration candidate-set distribution of Algorithm 4 on a strict partial order `ord`
and nonempty candidate subset `S`. -/
noncomputable def quickselectNextSet {V : Type*} (ord : StrictPartialOrder V)
    (S : Finset V) (hS : S.Nonempty) : PMF (Finset V) :=
  (Cslib.Probability.PMF.uniformOfFinset S hS).map (nextCandidateSet ord S)

theorem quickselectNextSet_eq_map {V : Type*} (ord : StrictPartialOrder V)
    (S : Finset V) (hS : S.Nonempty) :
    quickselectNextSet ord S hS =
      (Cslib.Probability.PMF.uniformOfFinset S hS).map (nextCandidateSet ord S) := by
  rfl

/-- **Lemma 6** (`lem:iter-size`, `main.tex:211-215`): if `S` has size `s` before an iteration
of the while loop and `S'` is the new set after the iteration, then for every `1 ≤ i < s`,
`Pr[|S'| ≤ i] ≥ (i + 1) / s`. -/
theorem quickselect_iter_size_prob {V : Type*} (ord : StrictPartialOrder V)
    (S : Finset V) (hS : S.Nonempty) {i : ℕ} (hi1 : 1 ≤ i) (his : i < S.card) :
    ((i : ℝ) + 1) / (S.card : ℝ) ≤
      ((quickselectNextSet ord S hS).toOuterMeasure {S' | S'.card ≤ i}).toReal := by
  classical
  rcases ord.exists_decreasing_linearExtension S with ⟨e, he⟩
  have hgood : ∀ j : Fin S.card, j.1 ≤ i → (nextCandidateSet ord S (e j).1).card ≤ i := by
    intro j hj
    unfold nextCandidateSet
    split_ifs with hH
    · let prev : Finset (Fin S.card) := Finset.univ.filter fun k : Fin S.card => k.1 < j.1
      have hsub : strictUpperIn ord S (e j).1 ⊆ prev.image (fun k => (e k).1) := by
        intro x hx
        rcases (mem_strictUpperIn_iff ord S (e j).1 x).mp hx with ⟨hxS, hlt⟩
        let k := e.symm ⟨x, hxS⟩
        have hek : (e k).1 = x := by simp [k]
        have hkj : k < j := he j k (by simpa [hek] using hlt)
        exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩, hek⟩
      have hprev_card : prev.card = j.1 := by
        have hbij : prev.card = (Finset.range j.1).card := by
          refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
          · intro k hk
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          · intro k₁ _ k₂ _ h
            exact Fin.ext h
          · intro m hm
            have hm' : m < j.1 := Finset.mem_range.mp hm
            exact ⟨⟨m, hm'.trans j.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      calc (strictUpperIn ord S (e j).1).card
          ≤ (prev.image (fun k => (e k).1)).card := Finset.card_le_card hsub
        _ ≤ prev.card := Finset.card_image_le
        _ = j.1 := hprev_card
        _ ≤ i := hj
    · simpa using hi1
  let goodPivots : Finset V := S.filter fun p => (nextCandidateSet ord S p).card ≤ i
  have hgood_card : i + 1 ≤ goodPivots.card := by
    let idxSet : Finset (Fin S.card) := Finset.univ.filter fun j : Fin S.card => j.1 ≤ i
    have hidx_card : idxSet.card = i + 1 := by
      have hbij : idxSet.card = (Finset.range (i + 1)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          have := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          have hm' : m < i + 1 := Finset.mem_range.mp hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m ≤ i by omega⟩
      rw [hbij, Finset.card_range]
    have himg_sub : idxSet.image (fun j => (e j).1) ⊆ goodPivots := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      exact Finset.mem_filter.mpr ⟨(e j).2, hgood j (Finset.mem_filter.mp hj).2⟩
    have hinj : Function.Injective (fun j : Fin S.card => (e j).1) :=
      Subtype.val_injective.comp e.injective
    calc i + 1 = idxSet.card := hidx_card.symm
      _ = (idxSet.image (fun j => (e j).1)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ goodPivots.card := Finset.card_le_card himg_sub
  have hmeas :
      (quickselectNextSet ord S hS).toOuterMeasure {S' | S'.card ≤ i} =
        (goodPivots.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ := by
    unfold quickselectNextSet
    rw [PMF.toOuterMeasure_map_apply]
    simpa [goodPivots, Set.preimage] using
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset S hS
        {p | (nextCandidateSet ord S p).card ≤ i}
  rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ← div_eq_mul_inv]
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hgood_r : (i : ℝ) + 1 ≤ (goodPivots.card : ℝ) := by exact_mod_cast hgood_card
  exact div_le_div_of_nonneg_right hgood_r hs_pos.le

/-- Recurrence solution `R(m)` from Corollary 1 (`cor:recurrence`, `main.tex:221-228`):
`recR 0 = 0`, `recR 1 = 0`, and `recR m = 1 + (1 / m) ∑_{i=1}^m recR (i - 1)` for `m ≥ 2`. -/
noncomputable def recR : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 => 1 + (1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin (m + 2), recR i.1

/-- Shifted harmonic recurrence `ρ(m)` from the proof of Theorem 1 (`main.tex:243-250`):
`recRho 0 = 0`, `recRho 1 = 1`, and `recRho m = 1 + (1 / m) ∑_{i=1}^m recRho (i - 1)` for
`m ≥ 2`. -/
noncomputable def recRho : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => 1 + (1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin (m + 2), recRho i.1

theorem recR_zero : recR 0 = 0 := by rw [recR]

theorem recR_one : recR 1 = 0 := by rw [recR]

theorem recR_succ_succ (m : ℕ) :
    recR (m + 2) = 1 + (1 / ((m + 2 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (m + 2), recR i := by
  rw [recR, Fin.sum_univ_eq_sum_range]

theorem recRho_succ_succ (m : ℕ) :
    recRho (m + 2) = 1 + (1 / ((m + 2 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (m + 2), recRho i := by
  rw [recRho, Fin.sum_univ_eq_sum_range]

theorem recR_two : recR 2 = 1 := by
  rw [recR_succ_succ 0]
  simp [Finset.sum_range_succ, recR_zero, recR_one]

theorem recR_eq_Icc {m : ℕ} (hm : 2 ≤ m) :
    recR m = 1 + (1 / (m : ℝ)) * ∑ i ∈ Finset.Icc 1 m, recR (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [recR_succ_succ]
  congr 2
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h; omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; simp

/-- Closed form of `recRho` (`main.tex:244-250`): `recRho m = harmonic m` for all `m`. -/
theorem recRho_eq_harmonic (m : ℕ) : recRho m = (harmonic m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [recRho, harmonic_zero]
    | 1 => simp [recRho, harmonic_succ, harmonic_zero]
    | k + 2 =>
      have hmul_prev : ∀ n : ℕ, 1 ≤ n →
          (n : ℝ) * (harmonic n : ℝ) = (n : ℝ) + ∑ i ∈ Finset.range n, (harmonic i : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ t iht =>
          cases t with
          | zero => simp [harmonic_succ, harmonic_zero]
          | succ s =>
            have hs : 1 ≤ s + 1 := by omega
            have hprev := iht hs
            rw [Finset.sum_range_succ, ← add_assoc,
              show ((s + 2 : ℕ) : ℝ) + ∑ i ∈ Finset.range (s + 1), (harmonic i : ℝ) =
                1 + (((s + 1 : ℕ) : ℝ) + ∑ i ∈ Finset.range (s + 1), (harmonic i : ℝ)) by
                push_cast; ring]
            rw [← hprev, harmonic_succ]
            push_cast
            have hne : ((s : ℝ) + 1 + 1) ≠ 0 := by positivity
            field_simp [hne]
            ring
      rw [recRho_succ_succ]
      have hsum : ∑ i ∈ Finset.range (k + 2), recRho i =
          ∑ i ∈ Finset.range (k + 2), (harmonic i : ℝ) :=
        Finset.sum_congr rfl fun i hi => ih i (Finset.mem_range.mp hi)
      rw [hsum]
      have hm := hmul_prev (k + 2) (by omega)
      have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      linarith

/-- Closed form of `recR`: for all `m ≥ 2`, `recR m = harmonic m - 1 / 2`. -/
theorem recR_eq_harmonic_sub_half {m : ℕ} (hm : 2 ≤ m) :
    recR m = (harmonic m : ℝ) - 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    rw [zero_add, recR_two, show (2 : ℕ) = 1 + 1 from rfl, harmonic_succ, harmonic_succ,
      harmonic_zero]
    push_cast
    norm_num
  | succ t iht =>
    have hprev_sum : ∑ i ∈ Finset.range (t + 2), recR i =
        ((t + 2 : ℕ) : ℝ) * (recR (t + 2) - 1) := by
      have hdef := recR_succ_succ t
      have hne : ((t + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne] at hdef
      linarith
    have hnext := recR_succ_succ (t + 1)
    rw [Finset.sum_range_succ, hprev_sum] at hnext
    have hstep : recR (t + 3) = recR (t + 2) + 1 / ((t + 3 : ℕ) : ℝ) := by
      have hne : ((t + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show t + 3 = t + 1 + 2 from by omega, hnext]
      field_simp [hne]
      push_cast
      ring
    have hharm : (harmonic (t + 3) : ℝ) = (harmonic (t + 2) : ℝ) + ((t + 3 : ℕ) : ℝ)⁻¹ := by
      rw [show t + 3 = (t + 2) + 1 from by omega, harmonic_succ]
      push_cast
      ring
    rw [show t + 1 + 2 = t + 3 from by omega, hstep, iht, hharm]
    ring

/-- `recR` is monotonically non-decreasing. -/
theorem recR_mono : Monotone recR := by
  intro a b hab
  have hharm_mono : ∀ {x y : ℕ}, x ≤ y → (harmonic x : ℝ) ≤ (harmonic y : ℝ) := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | @step z _ ih =>
      rw [harmonic_succ]
      push_cast
      linarith [show (0 : ℝ) ≤ ((z : ℝ) + 1)⁻¹ by positivity]
  by_cases ha2 : 2 ≤ a
  · have hb2 : 2 ≤ b := ha2.trans hab
    rw [recR_eq_harmonic_sub_half ha2, recR_eq_harmonic_sub_half hb2]
    linarith [hharm_mono hab]
  · have ha01 : a = 0 ∨ a = 1 := by omega
    have hrec_a : recR a = 0 := by
      rcases ha01 with rfl | rfl
      · exact recR_zero
      · exact recR_one
    rw [hrec_a]
    by_cases hb2 : 2 ≤ b
    · rw [recR_eq_harmonic_sub_half hb2]
      have h1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ, harmonic_zero]
      linarith [hharm_mono (show 1 ≤ b by omega)]
    · have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · rw [recR_zero]
      · rw [recR_one]

/-- Expected number of while-loop iterations of `quickselectLoop G S hS`. -/
noncomputable def expectedLoopIters {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) (S : Finset V) (hS : S.Nonempty) : ℝ :=
  expectedNat (quickselectLoop G S hS) (fun r => r.2.1)

theorem expectedLoopIters_eq_expectedNat {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) (S : Finset V) (hS : S.Nonempty) :
    expectedLoopIters G S hS = expectedNat (quickselectLoop G S hS) (fun r => r.2.1) := by
  rfl

/-- Expected total elementary operations of Algorithm 4 (`quickselectSchulze G`). -/
noncomputable def expectedSchulzeSteps {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) [Nonempty V] : ℝ :=
  expectedNat (quickselectSchulze G) QuickselectRun.steps

theorem expectedLoopIters_le_one {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) {S : Finset V} (hS : S.Nonempty) (hcard : S.card ≤ 1) :
    expectedLoopIters G S hS = 0 := by
  have hnot : ¬ (1 < S.card) := by omega
  unfold expectedLoopIters
  rw [quickselectLoop]
  simp only [hnot, ↓reduceDIte, expectedNat_pure, Nat.cast_zero]

theorem expectedLoopIters_step {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) {S : Finset V} (hS : S.Nonempty) (hcard : 1 < S.card) :
    expectedLoopIters G S hS =
      1 + (1 / (S.card : ℝ)) *
        ∑ p ∈ S, expectedLoopIters G (nextCandidateSet (schulzeOrder G) S p)
          (nextCandidateSet_nonempty (schulzeOrder G) S p) := by
  unfold expectedLoopIters
  rw [quickselectLoop]
  simp only [hcard, ↓reduceDIte]
  have hB : ∀ p ∈ S, ∀ r ∈ (if hp : p ∈ S then
      let piv := schulzePivot G p S
      let S' := if piv.greater.Nonempty then piv.greater else {p}
      (quickselectLoop G S' (by
        dsimp only [S']
        split_ifs with hH
        · exact hH
        · exact Finset.singleton_nonempty p)).map
        (fun x => (x.1, x.2.1 + 1, piv.steps + x.2.2))
      else PMF.pure (p, 0, 0)).support, r.2.1 ≤ S.card := by
    intro p hp r hr
    simp only [hp, ↓reduceDIte, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨x, hx, rfl⟩
    have hspec := quickselectLoop_support_spec G _ _ _ rfl x hx
    have hsub :
        (if (schulzePivot G p S).greater.Nonempty then (schulzePivot G p S).greater else {p}).card <
          S.card := by
      rw [quickselectLoop_nextSet_eq]
      exact nextCandidateSet_card_lt (schulzeOrder G) hcard hp
    dsimp only
    omega
  refine (expectedNat_uniformOfFinset_bind S hS _ (fun r : V × ℕ × ℕ => r.2.1) hB).trans ?_
  have hterm : ∀ p ∈ S,
      expectedNat (if hp : p ∈ S then
        let piv := schulzePivot G p S
        let S' := if piv.greater.Nonempty then piv.greater else {p}
        (quickselectLoop G S' (by
          dsimp only [S']
          split_ifs with hH
          · exact hH
          · exact Finset.singleton_nonempty p)).map
          (fun x => (x.1, x.2.1 + 1, piv.steps + x.2.2))
        else PMF.pure (p, 0, 0)) (fun r => r.2.1) =
        1 + expectedLoopIters G (nextCandidateSet (schulzeOrder G) S p)
          (nextCandidateSet_nonempty (schulzeOrder G) S p) := by
    intro p hp
    simp only [hp, ↓reduceDIte, expectedNat_map]
    have heqS' :
        (if (schulzePivot G p S).greater.Nonempty then (schulzePivot G p S).greater else {p}) =
          nextCandidateSet (schulzeOrder G) S p := quickselectLoop_nextSet_eq G p S
    have hpmf :
        quickselectLoop G
          (if (schulzePivot G p S).greater.Nonempty then (schulzePivot G p S).greater else {p})
          (by
            split_ifs with hH
            · exact hH
            · exact Finset.singleton_nonempty p) =
        quickselectLoop G (nextCandidateSet (schulzeOrder G) S p)
          (nextCandidateSet_nonempty (schulzeOrder G) S p) := by
      congr 1
    rw [hpmf]
    have hadd : (fun x : V × ℕ × ℕ => x.2.1 + 1) = (fun x : V × ℕ × ℕ => 1 + x.2.1) := by
      funext x; omega
    rw [hadd, expectedNat_add_const _ 1 (fun x => x.2.1)
      (B := (nextCandidateSet (schulzeOrder G) S p).card)
      (fun x hx => (quickselectLoop_support_spec G _ _ _ rfl x hx).2.2.1.le)]
    simp [expectedLoopIters]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_add]
  have hs_ne : (S.card : ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  field_simp [hs_ne]
  rfl

/-- Universal upper bound on expected iterations of `quickselectLoop G S hS` for ANY weighted
directed graph `G` and ANY nonempty candidate subset `S`: `expectedLoopIters G S hS ≤ recR |S|`. -/
theorem expectedLoopIters_le_recR {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) :
    ∀ (n : ℕ) (S : Finset V) (hS : S.Nonempty), S.card = n →
      expectedLoopIters G S hS ≤ recR n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hcard
    by_cases hgt : 1 < S.card
    · rw [expectedLoopIters_step G hS hgt]
      rcases (schulzeOrder G).exists_decreasing_linearExtension S with ⟨e, he⟩
      have hbound_p : ∀ j : Fin S.card,
          expectedLoopIters G (nextCandidateSet (schulzeOrder G) S (e j).1)
            (nextCandidateSet_nonempty (schulzeOrder G) S (e j).1) ≤ recR j.1 := by
        intro j
        have hlt : (nextCandidateSet (schulzeOrder G) S (e j).1).card < n := by
          rw [← hcard]
          exact nextCandidateSet_card_lt (schulzeOrder G) hgt (e j).2
        have hih := ih _ hlt (nextCandidateSet (schulzeOrder G) S (e j).1)
          (nextCandidateSet_nonempty (schulzeOrder G) S (e j).1) rfl
        refine hih.trans ?_
        by_cases hj0 : j.1 = 0
        · have hH_empty : strictUpperIn (schulzeOrder G) S (e j).1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rcases (mem_strictUpperIn_iff (schulzeOrder G) S (e j).1 x).mp hx with ⟨hxS, hlt_x⟩
            let k := e.symm ⟨x, hxS⟩
            have hkj : k < j := he j k (by simpa [k] using hlt_x)
            omega
          have hnext1 : (nextCandidateSet (schulzeOrder G) S (e j).1).card = 1 := by
            simp [nextCandidateSet, hH_empty]
          rw [hnext1, hj0, recR_one, recR_zero]
        · have hcard_le : (nextCandidateSet (schulzeOrder G) S (e j).1).card ≤ j.1 := by
            unfold nextCandidateSet
            split_ifs with hH
            · let prev : Finset (Fin S.card) :=
                Finset.univ.filter fun k : Fin S.card => k.1 < j.1
              have hsub : strictUpperIn (schulzeOrder G) S (e j).1 ⊆
                  prev.image (fun k => (e k).1) := by
                intro x hx
                rcases (mem_strictUpperIn_iff (schulzeOrder G) S (e j).1 x).mp hx with
                  ⟨hxS, hlt_x⟩
                let k := e.symm ⟨x, hxS⟩
                have hek : (e k).1 = x := by simp [k]
                have hkj : k < j := he j k (by simpa [hek] using hlt_x)
                exact Finset.mem_image.mpr
                  ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩, hek⟩
              have hprev_card : prev.card = j.1 := by
                have hbij : prev.card = (Finset.range j.1).card := by
                  refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
                  · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                  · intro k₁ _ k₂ _ h; exact Fin.ext h
                  · intro m hm
                    have hm' := Finset.mem_range.mp hm
                    exact ⟨⟨m, hm'.trans j.2⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
                rw [hbij, Finset.card_range]
              calc (strictUpperIn (schulzeOrder G) S (e j).1).card
                  ≤ (prev.image (fun k => (e k).1)).card := Finset.card_le_card hsub
                _ ≤ prev.card := Finset.card_image_le
                _ = j.1 := hprev_card
            · simp only [Finset.card_singleton]
              omega
          exact recR_mono hcard_le
      have hsum_eq :
          ∑ p ∈ S, expectedLoopIters G (nextCandidateSet (schulzeOrder G) S p)
            (nextCandidateSet_nonempty (schulzeOrder G) S p) =
          ∑ j : Fin S.card, expectedLoopIters G (nextCandidateSet (schulzeOrder G) S (e j).1)
            (nextCandidateSet_nonempty (schulzeOrder G) S (e j).1) := by
        refine (Finset.sum_bij (fun j _ => (e j).1) ?_ ?_ ?_ ?_).symm
        · intro j _; exact (e j).2
        · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
        · intro p hp; exact ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩
        · intro _ _; rfl
      have hsum_range : ∑ j : Fin S.card, recR j.1 = ∑ i ∈ Finset.range n, recR i := by
        subst hcard
        rw [Fin.sum_univ_eq_sum_range]
      have hsum_le :
          ∑ p ∈ S, expectedLoopIters G (nextCandidateSet (schulzeOrder G) S p)
            (nextCandidateSet_nonempty (schulzeOrder G) S p) ≤
          ∑ i ∈ Finset.range n, recR i := by
        rw [hsum_eq, ← hsum_range]
        exact Finset.sum_le_sum fun j _ => hbound_p j
      have hn2 : 2 ≤ n := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      rw [recR_succ_succ, hcard]
      have hpos : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hsum_le hpos]
    · have hle1 : S.card ≤ 1 := by omega
      rw [expectedLoopIters_le_one G hS hle1]
      have hrec0 : recR n = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl
        · exact recR_zero
        · exact recR_one
      rw [hrec0]

/-- Exact tightness on linear Schulze orders (`main.tex:235`): when the Schulze order is total
on `S`, `expectedLoopIters G S hS = recR |S|`. -/
theorem expectedLoopIters_eq_recR_of_total {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) :
    ∀ (n : ℕ) (S : Finset V) (hS : S.Nonempty), S.card = n →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (schulzeOrder G).lt x y ∨ (schulzeOrder G).lt y x) →
      expectedLoopIters G S hS = recR n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hcard htot
    by_cases hgt : 1 < S.card
    · rw [expectedLoopIters_step G hS hgt]
      rcases (schulzeOrder G).exists_decreasing_linearExtension S with ⟨e, he⟩
      have hlt_iff : ∀ j k : Fin S.card, (schulzeOrder G).lt (e j).1 (e k).1 ↔ k < j := by
        intro j k
        constructor
        · exact he j k
        · intro hkj
          have hne : (e j).1 ≠ (e k).1 := fun h => ne_of_gt hkj (e.injective (Subtype.ext h))
          rcases htot (e j).1 (e j).2 (e k).1 (e k).2 hne with h1 | h2
          · exact h1
          · exact absurd (he k j h2) (not_lt.mpr hkj.le)
      have hterm : ∀ j : Fin S.card,
          expectedLoopIters G (nextCandidateSet (schulzeOrder G) S (e j).1)
            (nextCandidateSet_nonempty (schulzeOrder G) S (e j).1) = recR j.1 := by
        intro j
        have hlt : (nextCandidateSet (schulzeOrder G) S (e j).1).card < n := by
          rw [← hcard]
          exact nextCandidateSet_card_lt (schulzeOrder G) hgt (e j).2
        have htot' : ∀ x ∈ nextCandidateSet (schulzeOrder G) S (e j).1,
            ∀ y ∈ nextCandidateSet (schulzeOrder G) S (e j).1, x ≠ y →
              (schulzeOrder G).lt x y ∨ (schulzeOrder G).lt y x := fun x hx y hy =>
          htot x (nextCandidateSet_subset (schulzeOrder G) (e j).2 hx)
            y (nextCandidateSet_subset (schulzeOrder G) (e j).2 hy)
        rw [ih _ hlt _ _ rfl htot']
        by_cases hj0 : j.1 = 0
        · have hH_empty : strictUpperIn (schulzeOrder G) S (e j).1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rcases (mem_strictUpperIn_iff (schulzeOrder G) S (e j).1 x).mp hx with ⟨hxS, hlt_x⟩
            let k := e.symm ⟨x, hxS⟩
            have hkj : k < j := he j k (by simpa [k] using hlt_x)
            omega
          have hnext1 : (nextCandidateSet (schulzeOrder G) S (e j).1).card = 1 := by
            simp [nextCandidateSet, hH_empty]
          rw [hnext1, hj0, recR_one, recR_zero]
        · have hj_pos : 0 < j.1 := by omega
          have hH_ne : (strictUpperIn (schulzeOrder G) S (e j).1).Nonempty := by
            let k₀ : Fin S.card := ⟨0, by omega⟩
            refine ⟨(e k₀).1, (mem_strictUpperIn_iff _ _ _ _).mpr ⟨(e k₀).2, ?_⟩⟩
            exact (hlt_iff j k₀).mpr hj_pos
          have hnext_eq : nextCandidateSet (schulzeOrder G) S (e j).1 =
              strictUpperIn (schulzeOrder G) S (e j).1 := by
            simp [nextCandidateSet, hH_ne]
          rw [hnext_eq]
          let prev : Finset (Fin S.card) := Finset.univ.filter fun k : Fin S.card => k.1 < j.1
          have hset_eq : strictUpperIn (schulzeOrder G) S (e j).1 =
              prev.image (fun k => (e k).1) := by
            ext x
            rw [mem_strictUpperIn_iff, Finset.mem_image]
            constructor
            · rintro ⟨hxS, hlt_x⟩
              let k := e.symm ⟨x, hxS⟩
              have hek : (e k).1 = x := by simp [k]
              exact ⟨k, Finset.mem_filter.mpr
                ⟨Finset.mem_univ k, he j k (by simpa [hek] using hlt_x)⟩, hek⟩
            · rintro ⟨k, hk, rfl⟩
              exact ⟨(e k).2, (hlt_iff j k).mpr (Finset.mem_filter.mp hk).2⟩
          have hinj : Function.Injective (fun k : Fin S.card => (e k).1) :=
            Subtype.val_injective.comp e.injective
          have hprev_card : prev.card = j.1 := by
            have hbij : prev.card = (Finset.range j.1).card := by
              refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
              · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro m hm
                have hm' := Finset.mem_range.mp hm
                exact ⟨⟨m, hm'.trans j.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
            rw [hbij, Finset.card_range]
          rw [hset_eq, Finset.card_image_of_injective _ hinj, hprev_card]
      have hsum_eq :
          ∑ p ∈ S, expectedLoopIters G (nextCandidateSet (schulzeOrder G) S p)
            (nextCandidateSet_nonempty (schulzeOrder G) S p) =
          ∑ j : Fin S.card, expectedLoopIters G (nextCandidateSet (schulzeOrder G) S (e j).1)
            (nextCandidateSet_nonempty (schulzeOrder G) S (e j).1) := by
        refine (Finset.sum_bij (fun j _ => (e j).1) ?_ ?_ ?_ ?_).symm
        · intro j _; exact (e j).2
        · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
        · intro p hp; exact ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩
        · intro _ _; rfl
      rw [hsum_eq, Finset.sum_congr rfl fun j _ => hterm j]
      have hn2 : 2 ≤ n := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      rw [recR_succ_succ, hcard, Fin.sum_univ_eq_sum_range]
    · have hle1 : S.card ≤ 1 := by omega
      rw [expectedLoopIters_le_one G hS hle1]
      have hrec0 : recR n = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl
        · exact recR_zero
        · exact recR_one
      rw [hrec0]

/-- Worst-case expected number of while-loop iterations `R(m)` of Algorithm 4 over all
`m`-candidate weighted majority graphs `G_{M,N,P}` (`main.tex:209`). -/
noncomputable def worstCaseIters : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
      sSup { e : ℝ | ∃ (K : ℕ) (P : StrictOrderProfile (Fin K) (Fin (m + 1))),
        e = expectedLoopIters (WeightedDigraph.majorityGraph P) Finset.univ Finset.univ_nonempty }

/-- Worst-case expected runtime (operation count) `T(m)` of Algorithm 4 over all `m`-candidate
weighted majority graphs `G_{M,N,P}` (`main.tex:209`). -/
noncomputable def worstCaseTime : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
      sSup { t : ℝ | ∃ (K : ℕ) (P : StrictOrderProfile (Fin K) (Fin (m + 1))),
        t = expectedSchulzeSteps (WeightedDigraph.majorityGraph P) }

/-- `worstCaseIters m` equals `recR m` for every `m : ℕ` (combining the universal upper bound
with the single-voter linear-order witness, `main.tex:231-235`). -/
theorem worstCaseIters_eq_recR (m : ℕ) : worstCaseIters m = recR m := by
  cases m with
  | zero => rw [worstCaseIters, recR_zero]
  | succ k =>
    unfold worstCaseIters
    let S_set : Set ℝ :=
      { e : ℝ | ∃ (K : ℕ) (P : StrictOrderProfile (Fin K) (Fin (k + 1))),
        e = expectedLoopIters (WeightedDigraph.majorityGraph P) Finset.univ Finset.univ_nonempty }
    have hmem : recR (k + 1) ∈ S_set := by
      obtain ⟨r⟩ := Ranking.nonempty (Fin (k + 1))
      let P : StrictOrderProfile (Fin 1) (Fin (k + 1)) :=
        profileToStrictOrder (fun _ : Fin 1 => r)
      refine ⟨1, P, ?_⟩
      have hG_eq : WeightedDigraph.majorityGraph P =
          WeightedDigraph.majorityGraph (profileToStrictOrder (fun _ : Unit => r)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · rw [WeightedDigraph.majorityGraph_weight_ne _ hab,
            WeightedDigraph.majorityGraph_weight_ne _ hab]
          congr 1
          classical
          have hvc : ∀ x y : Fin (k + 1),
              voteCount P x y =
                voteCount (profileToStrictOrder (fun _ : Unit => r)) x y := by
            intro x y
            rw [voteCount_profileToStrictOrder, voteCount_profileToStrictOrder]
            refine Finset.card_bij (fun _ _ => ()) ?_ ?_ ?_
            · intro v hv
              by_cases hp : r.Prefers x y <;> simp [hp] at hv ⊢
            · intro v₁ _ v₂ _ _; exact Subsingleton.elim v₁ v₂
            · intro u hu
              refine ⟨0, ?_, rfl⟩
              by_cases hp : r.Prefers x y <;> simp [hp] at hu ⊢
          rw [majorityWeight_eq_sub, majorityWeight_eq_sub, hvc a b, hvc b a]
      rw [hG_eq]
      symm
      refine expectedLoopIters_eq_recR_of_total _ (k + 1) Finset.univ Finset.univ_nonempty
        (by simp) ?_
      intro x _ y _ hxy
      rw [schulzeOrder_singleVoter_ranking r]
      simp only [StrictPartialOrder.ofRanking_lt]
      rcases r.total x y hxy with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    have hbdd : ∀ e ∈ S_set, e ≤ recR (k + 1) := by
      rintro e ⟨K, P, rfl⟩
      exact expectedLoopIters_le_recR _ (k + 1) Finset.univ Finset.univ_nonempty (by simp)
    exact le_antisymm (csSup_le ⟨recR (k + 1), hmem⟩ hbdd)
      (le_csSup ⟨recR (k + 1), hbdd⟩ hmem)

/-- **Corollary 1** (`cor:recurrence`, `main.tex:221-228`): `R(m)` satisfies the recurrence
`R(m) = 1 + (1 / m) ∑_{i=1}^m R(i - 1)` for `m ≥ 2` with base cases `R(0) = R(1) = 0`. -/
theorem worstCaseIters_recurrence :
    worstCaseIters 0 = 0 ∧
    worstCaseIters 1 = 0 ∧
    ∀ m : ℕ, 2 ≤ m →
      worstCaseIters m = 1 + (1 / (m : ℝ)) * ∑ i ∈ Finset.Icc 1 m, worstCaseIters (i - 1) := by
  refine ⟨by simp [worstCaseIters_eq_recR, recR_zero],
    by simp [worstCaseIters_eq_recR, recR_one], fun m hm => ?_⟩
  simp_rw [worstCaseIters_eq_recR]
  exact recR_eq_Icc hm

/-- Expected runtime of Algorithm 4 on any `m`-vertex graph is bounded in terms of expected
loop iterations by `(expectedLoopIters + 1) * (2m^2 + 5m)`. -/
theorem expectedSchulzeSteps_le {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]
    (G : WeightedDigraph V W) [Nonempty V] :
    expectedSchulzeSteps G ≤
      (expectedLoopIters G Finset.univ Finset.univ_nonempty + 1) *
        ((2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V : ℕ) : ℝ) := by
  let c : ℕ := 2 * (Fintype.card V) ^ 2 + 5 * Fintype.card V
  have hB_iters : ∀ r ∈ (quickselectSchulze G).support, r.iters ≤ Fintype.card V := by
    intro r hr
    rw [quickselectSchulze, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨x, hx, rfl⟩
    exact (quickselectLoop_support_spec G _ _ _ rfl x hx).2.2.1.le
  have hB_rhs : ∀ r ∈ (quickselectSchulze G).support,
      (r.iters + 1) * c ≤ (Fintype.card V + 1) * c := by
    intro r hr
    exact Nat.mul_le_mul_right c (Nat.add_le_add_right (hB_iters r hr) 1)
  have hle : expectedSchulzeSteps G ≤
      expectedNat (quickselectSchulze G) (fun r => (r.iters + 1) * c) :=
    expectedNat_mono (quickselectSchulze G) QuickselectRun.steps (fun r => (r.iters + 1) * c)
      hB_rhs (fun r hr => (quickselectSchulze_correct G hr).2.2.2.2)
  have heq : expectedNat (quickselectSchulze G) (fun r => (r.iters + 1) * c) =
      (expectedLoopIters G Finset.univ Finset.univ_nonempty + 1) * (c : ℝ) := by
    rw [expectedNat_mul_const]
    congr 1
    have hadd :
        (fun r : QuickselectRun V => r.iters + 1) = (fun r : QuickselectRun V => 1 + r.iters) := by
      funext r; omega
    rw [hadd, expectedNat_add_const _ 1 QuickselectRun.iters hB_iters]
    have hmap : expectedNat (quickselectSchulze G) QuickselectRun.iters =
        expectedLoopIters G Finset.univ Finset.univ_nonempty := by
      unfold quickselectSchulze expectedLoopIters
      rw [expectedNat_map]
    rw [hmap]
    ring
  exact hle.trans_eq heq

/-- **Theorem 1 (part 1)** (`main.tex:238-240`): `R(m) = ln m + O(1)` (in fact
`|R(m) - ln m| ≤ 1/2` for all `m ≥ 2`). -/
theorem worstCaseIters_asymptotic :
    (fun m : ℕ => worstCaseIters m - Real.log m) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 2, Filter.eventually_atTop.mpr ⟨2, fun m hm => ?_⟩⟩
  rw [worstCaseIters_eq_recR, recR_eq_harmonic_sub_half hm]
  simp only [Real.norm_eq_abs, abs_one, mul_one, abs_le]
  have hlow : Real.log m ≤ (harmonic m : ℝ) := by
    have h1 := log_add_one_le_harmonic m
    have h2 : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast Nat.le_succ m)
    exact h2.trans h1
  have hhigh : (harmonic m : ℝ) ≤ 1 + Real.log m := harmonic_le_one_add_log m
  constructor <;> linarith

/-- **Theorem 1 (part 2)** (`main.tex:238-240`): `T(m) = O(m^2 log m)`. -/
theorem worstCaseTime_isBigO :
    worstCaseTime =O[atTop] (fun m : ℕ => (m : ℝ) ^ 2 * Real.log m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨28, Filter.eventually_atTop.mpr ⟨2, fun m hm => ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    have hlog_le : Real.log 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log (by norm_num) h2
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
  have hm_r : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hT_nonneg : 0 ≤ worstCaseTime (k + 1) := by
    unfold worstCaseTime
    let S_set : Set ℝ :=
      { t : ℝ | ∃ (K : ℕ) (P : StrictOrderProfile (Fin K) (Fin (k + 1))),
        t = expectedSchulzeSteps (WeightedDigraph.majorityGraph P) }
    have h0_mem : ∃ t ∈ S_set, 0 ≤ t := by
      let P : StrictOrderProfile (Fin 0) (Fin (k + 1)) := fun v => Fin.elim0 v
      exact ⟨expectedSchulzeSteps (WeightedDigraph.majorityGraph P), ⟨0, P, rfl⟩,
        expectedNat_nonneg _ _⟩
    have hbdd : BddAbove S_set := by
      refine ⟨(recR (k + 1) + 1) * ((2 * (k + 1) ^ 2 + 5 * (k + 1) : ℕ) : ℝ), ?_⟩
      rintro t ⟨K, P, rfl⟩
      have h1 := expectedSchulzeSteps_le (WeightedDigraph.majorityGraph P)
      have h2 := expectedLoopIters_le_recR (WeightedDigraph.majorityGraph P) (k + 1)
        Finset.univ Finset.univ_nonempty (by simp)
      simp only [Fintype.card_fin] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rcases h0_mem with ⟨t₀, ht₀, ht₀_nn⟩
    exact ht₀_nn.trans (le_csSup hbdd ht₀)
  have hT_le : worstCaseTime (k + 1) ≤
      (recR (k + 1) + 1) * ((2 * (k + 1) ^ 2 + 5 * (k + 1) : ℕ) : ℝ) := by
    unfold worstCaseTime
    refine csSup_le ?_ ?_
    · let P : StrictOrderProfile (Fin 0) (Fin (k + 1)) := fun v => Fin.elim0 v
      exact ⟨expectedSchulzeSteps (WeightedDigraph.majorityGraph P), 0, P, rfl⟩
    · rintro t ⟨K, P, rfl⟩
      have h1 := expectedSchulzeSteps_le (WeightedDigraph.majorityGraph P)
      have h2 := expectedLoopIters_le_recR (WeightedDigraph.majorityGraph P) (k + 1)
        Finset.univ Finset.univ_nonempty (by simp)
      simp only [Fintype.card_fin] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hrec_le : recR (k + 1) + 1 ≤ 4 * Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [recR_eq_harmonic_sub_half hm]
    have hh : (harmonic (k + 1) : ℝ) ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (k + 1)
    linarith
  have hpoly_le : ((2 * (k + 1) ^ 2 + 5 * (k + 1) : ℕ) : ℝ) ≤ 7 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  rw [Real.norm_of_nonneg hT_nonneg, Real.norm_of_nonneg (by positivity)]
  calc worstCaseTime (k + 1)
      ≤ (recR (k + 1) + 1) * ((2 * (k + 1) ^ 2 + 5 * (k + 1) : ℕ) : ℝ) := hT_le
    _ ≤ (4 * Real.log ((k + 1 : ℕ) : ℝ)) * (7 * ((k + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul hrec_le hpoly_le (by positivity) (by positivity)
    _ = 28 * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.log ((k + 1 : ℕ) : ℝ)) := by ring

end ExpectedTime

end Papers.arxiv_2411_18790
