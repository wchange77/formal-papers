module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2605_19131.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Majority-Type Consensus Protocol Families

This module formalizes the concrete consensus protocol families and their majority-type parameter
characterizations from the Abstract, Section 1, and Section 3 of Julian
Becker and Konstantinos Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph*
(`arXiv:2605.19131v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19131.binomUpperTail`: upper binomial tail polynomial with its telescopic
  derivative, `[0, 1]` invariance, symmetry around `1 / 2`, and expansions at `0` and `1 / 2`.
* `Papers.arxiv_2605_19131.kMajUpdate`, `kMajOrder`, `kMajLeadCoeff`, `kMajSlope`,
  `isMajorityTypeWith_kMajUpdate`, and `tendsto_kMajSlope_div_sqrt`: the `k`-majority protocol
  (`k ≥ 3`), odd/even reduction `f_{k+1} = f_k`, majority-type proof, and Stirling asymptotic.
* `Papers.arxiv_2605_19131.randKMajUpdate` and `isMajorityTypeWith_randKMajUpdate`: randomized
  `k`-majority protocols driven by a bounded random sample size `K ≥ 3`.
* `Papers.arxiv_2605_19131.kNeighbRandUpdate` and `isMajorityTypeWith_kNeighbRandUpdate`:
  symmetric random-threshold `k`-neighbor protocols, sub-majority witness (`k = 5`, `Unif{2, 4}`),
  and counterexample (`k = 6`, `Unif{2, 5}`) when convexity and `γ > 1` are omitted.

## Source correspondence

* Abstract (lines 71–84) & Section 1 (lines 93–125): `kMajOrder`, `kMajLeadCoeff`, `kMajSlope`,
  `tendsto_kMajSlope_div_sqrt`.
* Section 3 (`\label{sec:examples}`, `main.tex:1581–1618`): `binomUpperTail`, `kMajUpdate`,
  `kMajUpdate_odd_eq_binomUpperTail`, `kMajUpdate_add_one_of_odd`, `kMajUpdate_even_eq_sum`,
  `isMajorityTypeWith_kMajUpdate`, `isMajorityTypeWith_kMajUpdate_odd`,
  `isMajorityTypeWith_kMajUpdate_three`.
* Section 3 (`\label{ex: f for random-k-maj}`, `main.tex:1589, 1661–1674`): `randKMajUpdate`,
  `isMajorityTypeWith_randKMajUpdate`, `isMajorityTypeWith_randKMajUpdate_rv`.
* Section 3 (`main.tex:1590–1591, 1676–1694`): `kNeighbRandUpdate`,
  `isMajorityTypeWith_kNeighbRandUpdate`, `isMajorityTypeWith_kNeighbRandUpdate_five_two_four`,
  `not_isMajorityType_kNeighbRandUpdate_six_two_five`.

## Formalization notes

* Even `k` (`k = 4`): `f_k = f_{k-1}` has leading coefficient `C(k, k/2) / 2` rather than
  `C(k, k/2)` (`not_isMajorityTypeWith_kMajUpdate_four_unhalved`).
* `rand-k-maj`: when `k₁` is odd and `P(K = k₁ + 1) > 0`, both `k₁` and `k₁ + 1` contribute to
  degree `⌈k₁/2⌉` (`not_isMajorityTypeWith_randKMajUpdate_three_four_naive`).
* `k-neighb-rand`: symmetry of `Q` on `{2, …, k - 1}` alone does not imply `γ > 1` or convexity on
  `[0, 1 / 2]` (`not_isMajorityType_kNeighbRandUpdate_six_two_five`); see
  `Papers/arxiv_2605_19131/README.md`.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Real Topology

/-! ### Analytic, Convexity, and PMF Helpers -/

private lemma isBigO_pow_of_factor {f P : ℝ → ℝ} {q : ℕ} (hP : Continuous P)
    (hf : ∀ x, f x = P x * x ^ q) : f =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ q) := by
  refine Asymptotics.IsBigO.of_bound (‖P 0‖ + 1) ?_
  filter_upwards [(hP.continuousAt.norm).eventually (gt_mem_nhds (lt_add_one ‖P 0‖))] with x hx
  rw [hf x, norm_mul]; exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)

private lemma isBigO_pow_of_isBigO_sub {g : ℝ → ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    {m q : ℕ} (hmq : m + 1 ≤ q) {c : ℝ}
    (hg : (fun x ↦ g x - c * x ^ q) =O[l] (fun x ↦ x ^ (q + 1))) :
    g =O[l] (fun x ↦ x ^ (m + 1)) := by
  have h1 : (fun x : ℝ ↦ x ^ (q + 1)) =O[l] (fun x : ℝ ↦ x ^ (m + 1)) :=
    (isBigO_pow_of_factor (P := fun x ↦ x ^ (q - m)) (by fun_prop) fun x ↦ by
      rw [← pow_add, show q - m + (m + 1) = q + 1 by omega]).mono hl
  have h0 : (fun x : ℝ ↦ c * x ^ q) =O[l] (fun x : ℝ ↦ x ^ (m + 1)) :=
    (isBigO_pow_of_factor (P := fun x ↦ c * x ^ (q - (m + 1))) (by fun_prop) fun x ↦ by
      rw [mul_assoc, ← pow_add, show q - (m + 1) + (m + 1) = q by omega]).mono hl
  simpa using (hg.trans h1).add h0

private lemma isBigO_sq_of_hasDerivAt {g g' : ℝ → ℝ} {x₀ : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : DifferentiableAt ℝ g' x₀) :
    (fun x : ℝ ↦ g (x₀ + x) - (g x₀ + g' x₀ * x)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ 2) := by
  have hx0 : x₀ + (0 : ℝ) = x₀ := add_zero x₀
  have hd : HasDerivAt (fun t : ℝ ↦ g' (x₀ + t)) (deriv g' x₀) 0 :=
    ((hx0.symm ▸ hg'.hasDerivAt).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add x₀)).congr_deriv (by simp [hx0])
  have hbig : (fun t : ℝ ↦ g' (x₀ + t) - g' x₀) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t) := by
    simpa [hx0] using hd.isBigO_sub
  obtain ⟨C, _, hC⟩ := hbig.exists_pos
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (Asymptotics.isBigOWith_iff.mp hC)
  let φ : ℝ → ℝ := fun t ↦ g (x₀ + t) - (g x₀ + g' x₀ * t)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφd : ∀ t, HasDerivAt φ (g' (x₀ + t) - g' x₀) t := fun t ↦
    (((hg (x₀ + t)).comp t ((hasDerivAt_id t).const_add x₀)).congr_deriv (mul_one _)).sub
      (by simpa using ((hasDerivAt_id t).const_mul (g' x₀)).const_add (g x₀))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with x hx
  have hxδ : |x| < δ := by simpa [Real.dist_eq] using hx
  change ‖φ x‖ ≤ C * ‖x ^ 2‖
  rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ g' (x₀ + t) - g' x₀) hxlt
      (fun t _ ↦ (hφd t).continuousAt.continuousWithinAt) (fun t _ ↦ hφd t)
    rw [hφ0, zero_sub, zero_sub, neg_div_neg_eq] at hslope
    have hφx : φ x = x * (g' (x₀ + ξ) - g' x₀) := by field_simp [hxlt.ne] at hslope; linarith
    have hξx : |ξ| ≤ |x| := by rw [abs_of_neg hξ.2, abs_of_neg hxlt]; linarith [hξ.1]
    have hbd : |g' (x₀ + ξ) - g' x₀| ≤ C * |ξ| := by
      simpa using hδ (by simp [Metric.mem_ball]; linarith)
    rw [hφx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq]
    calc |x| * |g' (x₀ + ξ) - g' x₀| ≤ |x| * (C * |x|) := by gcongr; exact hbd.trans (by gcongr)
      _ = C * x ^ 2 := by rw [← sq_abs]; ring
  · simp [hφ0]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ g' (x₀ + t) - g' x₀) hxgt
      (fun t _ ↦ (hφd t).continuousAt.continuousWithinAt) (fun t _ ↦ hφd t)
    rw [hφ0, sub_zero, sub_zero] at hslope
    have hφx : φ x = x * (g' (x₀ + ξ) - g' x₀) := by field_simp [hxgt.ne'] at hslope; linarith
    have hξx : |ξ| ≤ |x| := by rw [abs_of_pos hξ.1, abs_of_pos hxgt]; linarith [hξ.2]
    have hbd : |g' (x₀ + ξ) - g' x₀| ≤ C * |ξ| := by
      simpa using hδ (by simp [Metric.mem_ball]; linarith)
    rw [hφx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq]
    calc |x| * |g' (x₀ + ξ) - g' x₀| ≤ |x| * (C * |x|) := by gcongr; exact hbd.trans (by gcongr)
      _ = C * x ^ 2 := by rw [← sq_abs]; ring

private lemma isBigO_finset_sum {ι : Type*} (s : Finset ι) {l : Filter ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by ext x; simp [Finset.sum_apply]]
  exact Asymptotics.IsBigO.sum hf

private lemma leadCoeff_eq_of_isBigO_zero {f : ℝ → ℝ} {m : ℕ} {β₁ β₂ : ℝ}
    (h₁ : (fun x : ℝ ↦ f x - β₁ * x ^ m) =O[𝓝[Icc (0 : ℝ) 1] 0] (fun x : ℝ ↦ x ^ (m + 1)))
    (h₂ : (fun x : ℝ ↦ f x - β₂ * x ^ m) =O[𝓝[Icc (0 : ℝ) 1] 0] (fun x : ℝ ↦ x ^ (m + 1))) :
    β₁ = β₂ := by
  have hsub : (fun x : ℝ ↦ (β₂ - β₁) * x ^ m) =O[𝓝[Icc (0 : ℝ) 1] 0]
      (fun x : ℝ ↦ x ^ (m + 1)) := by simpa [sub_sub_sub_cancel_left, sub_mul] using h₁.sub h₂
  obtain ⟨C, hCpos, hC⟩ := hsub.exists_pos
  obtain ⟨U, hUopen, h0U, hU⟩ := mem_nhdsWithin.mp (Asymptotics.isBigOWith_iff.mp hC)
  obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  by_contra hne
  have hε : 0 < |β₂ - β₁| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let x : ℝ := min (1 / 2) (min (δ / 2) (|β₂ - β₁| / (2 * C)))
  have hxpos : 0 < x := by positivity
  have hxU : x ∈ U := hδU <| by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxpos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδpos)
  have hxbound : ‖(β₂ - β₁) * x ^ m‖ ≤ C * ‖x ^ (m + 1)‖ :=
    hU ⟨hxU, hxpos.le, le_trans (min_le_left _ _) (by norm_num)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hxpos m),
    abs_of_pos (pow_pos hxpos (m + 1)), pow_succ] at hxbound
  have hle : |β₂ - β₁| ≤ C * x := le_of_mul_le_mul_right (by linarith) (pow_pos hxpos m)
  have hCle : C * x ≤ |β₂ - β₁| / 2 := calc
    C * x ≤ C * (|β₂ - β₁| / (2 * C)) := by
      gcongr; exact le_trans (min_le_right _ _) (min_le_right _ _)
    _ = |β₂ - β₁| / 2 := by field_simp [hCpos.ne']
  linarith

private lemma convexOn_finset_sum {ι : Type*} (s : Finset ι) {D : Set ℝ} (hD : Convex ℝ D)
    {w : ι → ℝ} {f : ι → ℝ → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x ↦ ∑ i ∈ s, w i * f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hD
  | insert a s ha ih =>
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    convert ((hf a ha_mem).smul (hw a ha_mem)).add
      (ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))) using 1
    ext x; simp [Finset.sum_insert ha]

private lemma pmf_eq_zero_of_notMem {p : PMF ℕ} {s : Finset ℕ} (hp : p.support ⊆ ↑s)
    {k : ℕ} (hk : k ∉ s) : p k = 0 := by
  by_contra h; exact hk (Finset.mem_coe.mp (hp h))

private lemma sum_toReal_pmf_eq_one {p : PMF ℕ} {s : Finset ℕ} (hp : p.support ⊆ ↑s) :
    ∑ k ∈ s, (p k).toReal = 1 := by
  have h1 : ∑ k ∈ s, p k = 1 := by
    rw [← p.tsum_coe, tsum_eq_sum fun k hk ↦ pmf_eq_zero_of_notMem hp hk]
  rw [← ENNReal.toReal_sum fun k _ ↦ p.apply_ne_top k, h1, ENNReal.toReal_one]

/-! ### Upper Binomial Tail Polynomial -/

/-- Upper binomial tail polynomial
`P(Bin(k, x) ≥ q) = ∑_{q ≤ i ≤ k} C(k, i) x^i (1 - x)^{k - i}`. -/
def binomUpperTail (k q : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc q k, (k.choose i : ℝ) * x ^ i * (1 - x) ^ (k - i)

/-- Definitional unfolding of `binomUpperTail`. -/
theorem binomUpperTail_def (k q : ℕ) (x : ℝ) :
    binomUpperTail k q x =
      ∑ i ∈ Finset.Icc q k, (k.choose i : ℝ) * x ^ i * (1 - x) ^ (k - i) := by rfl

/-- At threshold `q = 0`, the upper binomial tail sums to `1` by the binomial theorem. -/
@[simp] theorem binomUpperTail_zero (k : ℕ) (x : ℝ) : binomUpperTail k 0 x = 1 := by
  rw [binomUpperTail, ← Nat.range_succ_eq_Icc_zero]
  have hpow := add_pow x (1 - x) k
  rw [add_sub_cancel, one_pow] at hpow
  simpa [mul_assoc, mul_left_comm, mul_comm] using hpow.symm

/-- When `q > k`, the upper binomial tail vanishes identically. -/
theorem binomUpperTail_eq_zero_of_gt {k q : ℕ} (hq : k < q) (x : ℝ) :
    binomUpperTail k q x = 0 := by
  rw [binomUpperTail, Finset.Icc_eq_empty_of_lt hq, Finset.sum_empty]

/-- Symmetry of the upper binomial tail under `x ↦ 1 - x`: for `q ≤ k + 1`,
`1 - binomUpperTail k q (1 - x) = binomUpperTail k (k + 1 - q) x`. -/
theorem one_sub_binomUpperTail_one_sub {k q : ℕ} (hq : q ≤ k + 1) (x : ℝ) :
    1 - binomUpperTail k q (1 - x) = binomUpperTail k (k + 1 - q) x := by
  nth_rw 1 [← binomUpperTail_zero k (1 - x)]
  rw [binomUpperTail, binomUpperTail, binomUpperTail]
  have hsplit : Finset.Icc 0 k = Finset.Ico 0 q ∪ Finset.Icc q k := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, zero_le, true_and]; omega
  have hdisj : Disjoint (Finset.Ico 0 q) (Finset.Icc q k) := by
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hi₁ hi₂; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_right]
  refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ _; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
  · intro j hj
    refine ⟨k - j, ?_, ?_⟩ <;> simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢ <;> omega
  · intro i hi; simp only [Finset.mem_Ico] at hi; have hik : i ≤ k := by omega
    rw [Nat.sub_sub_self hik, Nat.choose_symm hik, sub_sub_cancel]; ring

/-- The upper binomial tail maps `[0, 1]` into `[0, 1]`. -/
theorem binomUpperTail_mem_Icc (k q : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    binomUpperTail k q x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  refine ⟨by rw [binomUpperTail]; exact Finset.sum_nonneg fun i _ ↦ by positivity, ?_⟩
  rw [← binomUpperTail_zero k x, binomUpperTail, binomUpperTail]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ by positivity
  simp only [Finset.mem_Icc] at hi ⊢; exact ⟨Nat.zero_le i, hi.2⟩

/-- Smoothness (`C^∞`) of the polynomial `binomUpperTail k q`. -/
theorem contDiff_binomUpperTail (k q : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (binomUpperTail k q) := by
  unfold binomUpperTail
  exact ContDiff.sum fun i _ ↦
    (contDiff_const.mul (contDiff_id.pow i)).mul ((contDiff_const.sub contDiff_id).pow (k - i))

/-- Telescopic derivative identity for the upper binomial tail: for `1 ≤ q ≤ k`,
`d/dx binomUpperTail k q x = k * C(k - 1, q - 1) * x^{q - 1} * (1 - x)^{k - q}`. -/
theorem hasDerivAt_binomUpperTail {k q : ℕ} (hq₁ : 1 ≤ q) (hqk : q ≤ k) (x : ℝ) :
    HasDerivAt (binomUpperTail k q)
      ((k : ℝ) * ((k - 1).choose (q - 1) : ℝ) * x ^ (q - 1) * (1 - x) ^ (k - q)) x := by
  suffices ∀ m q : ℕ, 1 ≤ q → q ≤ k → k - q = m → HasDerivAt (binomUpperTail k q)
      ((k : ℝ) * ((k - 1).choose (q - 1) : ℝ) * x ^ (q - 1) * (1 - x) ^ (k - q)) x from
    this (k - q) q hq₁ hqk rfl
  intro m; induction m with
  | zero =>
    intro q _ hqk hkq; obtain rfl : q = k := by omega
    rw [show binomUpperTail q q = fun y : ℝ ↦ y ^ q by ext y; simp [binomUpperTail],
      Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    simpa using hasDerivAt_pow q x
  | succ m ih =>
    intro q hq₁ hqk hkq
    have hsplit : binomUpperTail k q = fun y : ℝ ↦
        (k.choose q : ℝ) * y ^ q * (1 - y) ^ (k - q) + binomUpperTail k (q + 1) y := by
      ext y; rw [binomUpperTail, binomUpperTail, ← Finset.insert_Icc_add_one_left_eq_Icc hqk,
        Finset.sum_insert (by simp)]
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ q) ((q : ℝ) * x ^ (q - 1)) x := by
      simpa using hasDerivAt_pow q x
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (k - q))
        (-((k - q : ℕ) : ℝ) * (1 - x) ^ (k - q - 1)) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((show HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ))).fun_pow (k - q)
    have hterm : HasDerivAt (fun y : ℝ ↦ (k.choose q : ℝ) * y ^ q * (1 - y) ^ (k - q))
        ((k.choose q : ℝ) * ((q : ℝ) * x ^ (q - 1) * (1 - x) ^ (k - q) +
          x ^ q * (-((k - q : ℕ) : ℝ) * (1 - x) ^ (k - q - 1)))) x := by
      simpa [mul_assoc] using (hd1.mul hd2).const_mul (k.choose q : ℝ)
    rw [hsplit]
    refine (hterm.add (ih (q + 1) (by omega) (by omega) (by omega))).congr_deriv ?_
    have hc1R : (k.choose q : ℝ) * (q : ℝ) = (k : ℝ) * ((k - 1).choose (q - 1) : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (k - 1) (q - 1)
      rw [show k - 1 + 1 = k by omega, show q - 1 + 1 = q by omega] at h; exact_mod_cast h.symm
    have hc2R : (k.choose q : ℝ) * ((k - q : ℕ) : ℝ) = (k : ℝ) * ((k - 1).choose q : ℝ) := by
      have h := Nat.choose_mul_succ_eq (k - 1) q; rw [show k - 1 + 1 = k by omega] at h
      exact_mod_cast (show k.choose q * (k - q) = k * (k - 1).choose q by linarith)
    rw [show k - (q + 1) = m by omega, show q + 1 - 1 = q by omega,
      show k - q - 1 = m by omega, ← hc2R, hkq, pow_succ (1 - x) m]
    linear_combination hc1R * x ^ (q - 1) * (1 - x) ^ m * (1 - x)

private lemma one_sub_pow_sub_one_eq (m : ℕ) (x : ℝ) :
    (1 - x) ^ m - 1 = (∑ j ∈ Finset.range m, -(1 - x) ^ j) * x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, pow_succ]; linear_combination ih

/-- Expansion of `binomUpperTail k q` near `x = 0`:
`binomUpperTail k q x = C(k, q) x^q + O(x^{q + 1})` as `x → 0`. -/
theorem isBigO_zero_binomUpperTail (k q : ℕ) :
    (fun x : ℝ ↦ binomUpperTail k q x - (k.choose q : ℝ) * x ^ q) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (q + 1)) := by
  rcases lt_or_ge k q with hkq | hqk
  · rw [show (fun x : ℝ ↦ binomUpperTail k q x - (k.choose q : ℝ) * x ^ q) = 0 by
      ext x; simp [binomUpperTail_eq_zero_of_gt hkq, Nat.choose_eq_zero_of_lt hkq]]
    exact Asymptotics.isBigO_zero _ _
  · refine isBigO_pow_of_factor (P := fun x ↦
        (k.choose q : ℝ) * (∑ j ∈ Finset.range (k - q), -(1 - x) ^ j) +
          ∑ i ∈ Finset.Icc (q + 1) k, (k.choose i : ℝ) * x ^ (i - (q + 1)) * (1 - x) ^ (k - i))
      (by fun_prop) fun x ↦ ?_
    rw [binomUpperTail, ← Finset.insert_Icc_add_one_left_eq_Icc hqk, Finset.sum_insert (by simp)]
    have hhead : (k.choose q : ℝ) * x ^ q * (1 - x) ^ (k - q) - (k.choose q : ℝ) * x ^ q =
        (k.choose q : ℝ) * (∑ j ∈ Finset.range (k - q), -(1 - x) ^ j) * x ^ (q + 1) := by
      rw [show (k.choose q : ℝ) * x ^ q * (1 - x) ^ (k - q) - (k.choose q : ℝ) * x ^ q =
        (k.choose q : ℝ) * x ^ q * ((1 - x) ^ (k - q) - 1) by ring,
        one_sub_pow_sub_one_eq, pow_succ]; ring
    have htail : ∑ i ∈ Finset.Icc (q + 1) k, (k.choose i : ℝ) * x ^ i * (1 - x) ^ (k - i) =
        (∑ i ∈ Finset.Icc (q + 1) k,
          (k.choose i : ℝ) * x ^ (i - (q + 1)) * (1 - x) ^ (k - i)) * x ^ (q + 1) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      rw [show x ^ i = x ^ (i - (q + 1)) * x ^ (q + 1) by
        rw [← pow_add, show i - (q + 1) + (q + 1) = i by omega]]; ring
    linarith

/-- First-order Taylor expansion of `binomUpperTail k q` around `x = 1 / 2` for `1 ≤ q ≤ k`. -/
theorem isBigO_half_binomUpperTail {k q : ℕ} (hq₁ : 1 ≤ q) (hqk : q ≤ k) :
    (fun x : ℝ ↦ binomUpperTail k q (1 / 2 + x) -
      (binomUpperTail k q (1 / 2) +
        (k : ℝ) * ((k - 1).choose (q - 1) : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) * x)) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ 2) := by
  let g' : ℝ → ℝ := fun y ↦
    (k : ℝ) * ((k - 1).choose (q - 1) : ℝ) * y ^ (q - 1) * (1 - y) ^ (k - q)
  have hval : g' (1 / 2) = (k : ℝ) * ((k - 1).choose (q - 1) : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by
    dsimp only [g']
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      mul_assoc ((k : ℝ) * _), ← pow_add, show q - 1 + (k - q) = k - 1 by omega,
      inv_pow, ← zpow_natCast, ← zpow_neg]; congr 2; omega
  rw [← hval]
  exact isBigO_sq_of_hasDerivAt (hasDerivAt_binomUpperTail hq₁ hqk) (by dsimp only [g']; fun_prop)

/-! ### Protocol 1: `k`-Majority (`k-maj`) -/

/-- Single-round update function `f_k` of the `k`-majority protocol: a vertex samples `k`
neighbors uniformly with replacement and adopts opinion `X` with probability `1` on a strict
majority and `1 / 2` on a tie. -/
noncomputable def kMajUpdate (k : ℕ) (x : ℝ) : ℝ :=
  if Odd k then
    ∑ i ∈ Finset.filter (fun i ↦ 2 * i < k) (Finset.range (k + 1)),
      (k.choose i : ℝ) * x ^ (k - i) * (1 - x) ^ i
  else
    (∑ i ∈ Finset.filter (fun i ↦ 2 * i < k) (Finset.range (k + 1)),
      (k.choose i : ℝ) * x ^ (k - i) * (1 - x) ^ i) +
      (k.choose (k / 2) : ℝ) * x ^ (k / 2) * (1 - x) ^ (k / 2) / 2

/-- Definitional unfolding of `kMajUpdate`. -/
theorem kMajUpdate_def (k : ℕ) (x : ℝ) :
    kMajUpdate k x =
      if Odd k then
        ∑ i ∈ Finset.filter (fun i ↦ 2 * i < k) (Finset.range (k + 1)),
          (k.choose i : ℝ) * x ^ (k - i) * (1 - x) ^ i
      else
        (∑ i ∈ Finset.filter (fun i ↦ 2 * i < k) (Finset.range (k + 1)),
          (k.choose i : ℝ) * x ^ (k - i) * (1 - x) ^ i) +
          (k.choose (k / 2) : ℝ) * x ^ (k / 2) * (1 - x) ^ (k / 2) / 2 := by rfl

private lemma contDiff_kMajUpdate (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (kMajUpdate k) := by
  unfold kMajUpdate; split_ifs
  · exact ContDiff.sum fun i _ ↦
      (contDiff_const.mul (contDiff_id.pow _)).mul ((contDiff_const.sub contDiff_id).pow _)
  · exact (ContDiff.sum fun i _ ↦
      (contDiff_const.mul (contDiff_id.pow _)).mul ((contDiff_const.sub contDiff_id).pow _)).add
      (((contDiff_const.mul (contDiff_id.pow _)).mul
        ((contDiff_const.sub contDiff_id).pow _)).div_const 2)

/-- For odd `k = 2 * r + 1`, `kMajUpdate (2 * r + 1)` coincides with the upper binomial tail
`binomUpperTail (2 * r + 1) (r + 1)`. -/
theorem kMajUpdate_odd_eq_binomUpperTail (r : ℕ) (x : ℝ) :
    kMajUpdate (2 * r + 1) x = binomUpperTail (2 * r + 1) (r + 1) x := by
  rw [kMajUpdate, ite_eq_left_iff.mpr (fun h ↦ (h ⟨r, rfl⟩).elim), binomUpperTail,
    show Finset.filter (fun i ↦ 2 * i < 2 * r + 1) (Finset.range (2 * r + 1 + 1)) =
      Finset.range (r + 1) by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  refine Finset.sum_bij (fun i _ ↦ 2 * r + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ _; simp only [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj
    refine ⟨2 * r + 1 - j, ?_, ?_⟩ <;>
      simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢ <;> omega
  · intro i hi; simp only [Finset.mem_range] at hi; have hik : i ≤ 2 * r + 1 := by omega
    rw [Nat.sub_sub_self hik, Nat.choose_symm hik]

/-- Adding one extra sample to an odd-`k` majority protocol with uniform tie-breaking leaves the
update polynomial unchanged: `kMajUpdate (k + 1) = kMajUpdate k` for odd `k`. -/
theorem kMajUpdate_add_one_of_odd {k : ℕ} (hk : Odd k) :
    kMajUpdate (k + 1) = kMajUpdate k := by
  obtain ⟨r, rfl⟩ := hk; ext x
  have hnotodd : ¬ Odd (2 * r + 1 + 1) := by rintro ⟨s, hs⟩; omega
  rw [kMajUpdate, ite_eq_right_iff.mpr (fun h ↦ (hnotodd h).elim),
    kMajUpdate, ite_eq_left_iff.mpr (fun h ↦ (h ⟨r, rfl⟩).elim),
    show Finset.filter (fun i ↦ 2 * i < 2 * r + 1) (Finset.range (2 * r + 1 + 1)) =
      Finset.range (r + 1) by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    show Finset.filter (fun i ↦ 2 * i < 2 * r + 1 + 1) (Finset.range (2 * r + 1 + 1 + 1)) =
      Finset.range (r + 1) by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    show (2 * r + 1 + 1) / 2 = r + 1 by omega]
  let S := ∑ i ∈ Finset.range (r + 1),
    ((2 * r + 1).choose i : ℝ) * x ^ (2 * r + 1 - i) * (1 - x) ^ i
  change (∑ i ∈ Finset.range (r + 1),
      ((2 * r + 2).choose i : ℝ) * x ^ (2 * r + 2 - i) * (1 - x) ^ i) +
      ((2 * r + 2).choose (r + 1) : ℝ) * x ^ (r + 1) * (1 - x) ^ (r + 1) / 2 = S
  have hSx : S * x = x ^ (2 * r + 2) + ∑ j ∈ Finset.range r,
      ((2 * r + 1).choose (j + 1) : ℝ) * x ^ (2 * r + 1 - j) * (1 - x) ^ (j + 1) := by
    dsimp only [S]; rw [Finset.sum_mul, Finset.sum_range_succ', add_comm]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one,
      ← pow_succ]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_; simp only [Finset.mem_range] at hj
    rw [mul_right_comm, mul_assoc _ (x ^ _), ← pow_succ,
      show 2 * r + 1 - (j + 1) + 1 = 2 * r + 1 - j by omega]
  have hS1x : S * (1 - x) = (∑ j ∈ Finset.range r,
      ((2 * r + 1).choose j : ℝ) * x ^ (2 * r + 1 - j) * (1 - x) ^ (j + 1)) +
      ((2 * r + 1).choose r : ℝ) * x ^ (r + 1) * (1 - x) ^ (r + 1) := by
    dsimp only [S]
    rw [Finset.sum_mul, Finset.sum_range_succ, show 2 * r + 1 - r = r + 1 by omega]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← pow_succ])
      (by rw [mul_assoc, ← pow_succ])
  have htarget : (∑ i ∈ Finset.range (r + 1),
        ((2 * r + 2).choose i : ℝ) * x ^ (2 * r + 2 - i) * (1 - x) ^ i) =
      x ^ (2 * r + 2) + (∑ j ∈ Finset.range r,
        ((2 * r + 1).choose (j + 1) : ℝ) * x ^ (2 * r + 1 - j) * (1 - x) ^ (j + 1)) +
      (∑ j ∈ Finset.range r,
        ((2 * r + 1).choose j : ℝ) * x ^ (2 * r + 1 - j) * (1 - x) ^ (j + 1)) := by
    rw [Finset.sum_range_succ', add_comm, add_assoc]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by rfl, Nat.choose_succ_succ', Nat.cast_add,
      Nat.succ_sub_succ]; ring
  have hmid : ((2 * r + 2).choose (r + 1) : ℝ) / 2 = ((2 * r + 1).choose r : ℝ) := by
    have hc : (2 * r + 2).choose (r + 1) = 2 * (2 * r + 1).choose r := by
      change (2 * r + 1 + 1).choose (r + 1) = 2 * (2 * r + 1).choose r
      rw [Nat.choose_succ_succ', Nat.choose_symm_half, ← two_mul]
    rw [hc, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [show S = S * x + S * (1 - x) by ring, hSx, hS1x, htarget]
  linear_combination (x ^ (r + 1) * (1 - x) ^ (r + 1)) * hmid

/-- Even-`k` reduction of `kMajUpdate` (`k ≥ 2` even): `f_k` reduces to the `(k - 1)`-majority
strict-majority sum `∑_{0 ≤ i < (k - 1) / 2} C(k - 1, i) x^{k - 1 - i} (1 - x)^i`. -/
theorem kMajUpdate_even_eq_sum {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (x : ℝ) :
    kMajUpdate k x =
      ∑ i ∈ Finset.filter (fun i ↦ 2 * i < k - 1) (Finset.range k),
        ((k - 1).choose i : ℝ) * x ^ (k - 1 - i) * (1 - x) ^ i := by
  obtain ⟨s, rfl⟩ := hk; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
  rw [show r + 1 + (r + 1) = (2 * r + 1) + 1 by omega,
    congrFun (kMajUpdate_add_one_of_odd ⟨r, rfl⟩) x, show (2 * r + 1) + 1 - 1 = 2 * r + 1 by omega,
    kMajUpdate, ite_eq_left_iff.mpr (fun h ↦ (h ⟨r, rfl⟩).elim)]

/-- Boundary-decay and smoothness order `m = ⌈k / 2⌉ = (k + 1) / 2` of `k`-majority. -/
def kMajOrder (k : ℕ) : ℕ := (k + 1) / 2

/-- Definitional unfolding of `kMajOrder`. -/
theorem kMajOrder_def (k : ℕ) : kMajOrder k = (k + 1) / 2 := by rfl

/-- `kMajOrder k` equals the ceiling `⌈(k : ℝ) / 2⌉₊` for every `k : ℕ`. -/
theorem kMajOrder_eq_ceil (k : ℕ) : kMajOrder k = ⌈(k : ℝ) / 2⌉₊ := by
  rw [kMajOrder]; symm
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases r with _ | r
    · simp
    · rw [show (r + 1 + (r + 1) + 1) / 2 = r + 1 by omega, Nat.ceil_eq_iff (by omega)]
      constructor <;> push_cast <;> linarith
  · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, Nat.ceil_eq_iff (by omega)]
    constructor <;> push_cast <;> linarith

/-- Leading monomial coefficient `β` of `kMajUpdate k` near `0`: `C(k, ⌊k/2⌋)` for odd `k` and
`C(k, k/2) / 2 = C(k - 1, k/2 - 1)` for even `k`. -/
noncomputable def kMajLeadCoeff (k : ℕ) : ℝ :=
  if Odd k then (k.choose (k / 2) : ℝ) else (k.choose (k / 2) : ℝ) / 2

/-- Definitional unfolding of `kMajLeadCoeff`. -/
theorem kMajLeadCoeff_def (k : ℕ) :
    kMajLeadCoeff k =
      if Odd k then (k.choose (k / 2) : ℝ) else (k.choose (k / 2) : ℝ) / 2 := by rfl

/-- For odd `k`, `kMajLeadCoeff k = C(k, k / 2)`. -/
@[simp] theorem kMajLeadCoeff_of_odd {k : ℕ} (hk : Odd k) :
    kMajLeadCoeff k = (k.choose (k / 2) : ℝ) := by
  rw [kMajLeadCoeff, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]

/-- For every `k ≥ 1`, `kMajLeadCoeff k = C(2 * kMajOrder k - 1, kMajOrder k - 1)`. -/
theorem kMajLeadCoeff_eq_choose_order {k : ℕ} (hk : 1 ≤ k) :
    kMajLeadCoeff k = ((2 * kMajOrder k - 1).choose (kMajOrder k - 1) : ℝ) := by
  rcases Nat.even_or_odd k with ⟨s, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
    have hnotodd : ¬ Odd (r + 1 + (r + 1)) := by rintro ⟨t, ht⟩; omega
    have hc : (r + 1 + (r + 1)).choose (r + 1) = 2 * (2 * r + 1).choose r := by
      rw [show r + 1 + (r + 1) = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ',
        Nat.choose_symm_half, ← two_mul]
    rw [kMajLeadCoeff, ite_eq_right_iff.mpr (fun h ↦ (hnotodd h).elim),
      show kMajOrder (r + 1 + (r + 1)) = r + 1 by rw [kMajOrder]; omega,
      show (r + 1 + (r + 1)) / 2 = r + 1 by omega, hc, show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
      Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]; ring
  · rw [kMajLeadCoeff_of_odd ⟨r, rfl⟩, show kMajOrder (2 * r + 1) = r + 1 by rw [kMajOrder]; omega,
      show (2 * r + 1) / 2 = r by omega, show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
      Nat.add_sub_cancel]

/-- Instability slope `γ_{k-maj} = C(k - 1, ⌊k / 2⌋) 2^{1 - k} k` of `kMajUpdate k` at `1 / 2`. -/
noncomputable def kMajSlope (k : ℕ) : ℝ :=
  ((k - 1).choose (k / 2) : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) * (k : ℝ)

/-- Definitional unfolding of `kMajSlope`. -/
theorem kMajSlope_def (k : ℕ) :
    kMajSlope k = ((k - 1).choose (k / 2) : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) * (k : ℝ) := by rfl

/-- Adding one extra sample to an odd `k` preserves the slope: `kMajSlope (k + 1) = kMajSlope k`. -/
theorem kMajSlope_add_one_of_odd {k : ℕ} (hk : Odd k) : kMajSlope (k + 1) = kMajSlope k := by
  obtain ⟨r, rfl⟩ := hk
  rw [kMajSlope, kMajSlope, show (2 * r + 1) / 2 = r by omega,
    show (2 * r + 1 + 1) / 2 = r + 1 by omega, show 2 * r + 1 - 1 = 2 * r by omega,
    show 2 * r + 1 + 1 - 1 = 2 * r + 1 by omega,
    show (1 - ((2 * r + 1 + 1 : ℕ) : ℤ)) = (1 - ((2 * r + 1 : ℕ) : ℤ)) - 1 by omega,
    zpow_sub₀ (by norm_num), zpow_one]
  have hcR : ((2 * r + 1).choose (r + 1) : ℝ) * ((2 * r + 1 + 1 : ℕ) : ℝ) =
      2 * (((2 * r).choose r : ℝ) * ((2 * r + 1 : ℕ) : ℝ)) := by
    have h := Nat.add_one_mul_choose_eq (2 * r) r
    exact_mod_cast (show (2 * r + 1).choose (r + 1) * (2 * r + 2) =
      2 * ((2 * r).choose r * (2 * r + 1)) by linarith)
  linear_combination ((2 : ℝ) ^ (1 - ((2 * r + 1 : ℕ) : ℤ)) / 2) * hcR

/-- For every `k ≥ 3`, `kMajSlope k ≥ 3 / 2`. -/
theorem three_halves_le_kMajSlope {k : ℕ} (hk : 3 ≤ k) : (3 / 2 : ℝ) ≤ kMajSlope k := by
  suffices ∀ r : ℕ, 1 ≤ r → (3 / 2 : ℝ) ≤ kMajSlope (2 * r + 1) by
    rcases Nat.even_or_odd k with ⟨s, rfl⟩ | ⟨r, rfl⟩
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ s by omega)
      rw [show r + 2 + (r + 2) = (2 * (r + 1) + 1) + 1 by omega,
        kMajSlope_add_one_of_odd ⟨r + 1, rfl⟩]; exact this (r + 1) (by omega)
    · exact this r (by omega)
  intro r hr; induction r, hr using Nat.le_induction with
  | base => rw [kMajSlope]; norm_num
  | succ r _ ih =>
    have hstep : (2 * (r : ℝ) + 2) * kMajSlope (2 * (r + 1) + 1) =
        (2 * (r : ℝ) + 3) * kMajSlope (2 * r + 1) := by
      rw [kMajSlope, kMajSlope, show (2 * r + 1) / 2 = r by omega,
        show (2 * (r + 1) + 1) / 2 = r + 1 by omega, show 2 * r + 1 - 1 = 2 * r by omega,
        show 2 * (r + 1) + 1 - 1 = 2 * r + 2 by omega,
        show (1 - ((2 * (r + 1) + 1 : ℕ) : ℤ)) = (1 - ((2 * r + 1 : ℕ) : ℤ)) - 2 by omega,
        zpow_sub₀ (by norm_num), show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      have hcR : (2 * (r : ℝ) + 2) * ((2 * r + 2).choose (r + 1) : ℝ) =
          4 * (2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ) := by
        have ha := Nat.add_one_mul_choose_eq (2 * r + 1) r
        have hb := Nat.add_one_mul_choose_eq (2 * r) r
        have hc' := (Nat.choose_symm_half r).symm
        exact_mod_cast (show (2 * r + 2) * (2 * r + 2).choose (r + 1) =
          4 * (2 * r + 1) * (2 * r).choose r by nlinarith)
      push_cast
      linear_combination ((2 : ℝ) ^ (1 - (2 * (r : ℤ) + 1)) / 4 * (2 * (r : ℝ) + 3)) * hcR
    have hpos : (0 : ℝ) < 2 * (r : ℝ) + 2 := by positivity
    nlinarith

private lemma isMajorityTypeWith_kMajUpdate_odd_aux {r : ℕ} (hr : 1 ≤ r) :
    IsMajorityTypeWith (kMajUpdate (2 * r + 1)) (r + 1)
      (((2 * r + 1).choose r : ℝ)) (kMajSlope (2 * r + 1)) := by
  have heq : kMajUpdate (2 * r + 1) = binomUpperTail (2 * r + 1) (r + 1) :=
    funext (kMajUpdate_odd_eq_binomUpperTail r)
  have hsymm : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 - binomUpperTail (2 * r + 1) (r + 1) (1 - x) = binomUpperTail (2 * r + 1) (r + 1) x :=
    fun x _ ↦ by simpa [show 2 * r + 1 + 1 - (r + 1) = r + 1 by omega] using
      one_sub_binomUpperTail_one_sub (k := 2 * r + 1) (q := r + 1) (by omega) x
  have hhalf : binomUpperTail (2 * r + 1) (r + 1) (1 / 2) = 1 / 2 := by
    have h := hsymm (1 / 2) ⟨by norm_num, by norm_num⟩; norm_num at h; linarith
  refine
    { two_le_m := by omega
      beta_pos := by exact_mod_cast Nat.choose_pos (show r ≤ 2 * r + 1 by omega)
      gamma_gt_one := lt_of_lt_of_le (by norm_num) (three_halves_le_kMajSlope (by omega))
      mapsTo := by rw [heq]; exact fun x hx ↦ binomUpperTail_mem_Icc (2 * r + 1) (r + 1) hx
      contDiffOn := by rw [heq]; exact (contDiff_binomUpperTail (2 * r + 1) (r + 1)).contDiffOn
      convexOn := by
        rw [heq]
        refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 (1 / 2))
          (contDiff_binomUpperTail (2 * r + 1) (r + 1) (n := 1)).continuous.continuousOn
          ((contDiff_binomUpperTail (2 * r + 1) (r + 1) (n := 1)).differentiable
            (by decide)).differentiableOn ?_
        rw [interior_Icc]; intro x hx y hy hxy
        rw [(hasDerivAt_binomUpperTail (k := 2 * r + 1) (q := r + 1) (by omega) (by omega) x).deriv,
          (hasDerivAt_binomUpperTail (k := 2 * r + 1) (q := r + 1) (by omega) (by omega) y).deriv]
        simp only [Nat.add_sub_cancel, show 2 * r + 1 - (r + 1) = r by omega]
        rw [mul_assoc (_ * _), ← mul_pow, mul_assoc (_ * _), ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by nlinarith [hx.1, hx.2])
          (by nlinarith [hx.1, hx.2, hy.1, hy.2, hxy]) r) (by positivity)
      symm := by rw [heq]; exact hsymm
      isBigO_zero := by
        rw [heq, ← Nat.choose_symm_half r]
        exact (isBigO_zero_binomUpperTail (2 * r + 1) (r + 1)).mono nhdsWithin_le_nhds
      isBigO_half := by
        rw [heq]
        have hb := isBigO_half_binomUpperTail (k := 2 * r + 1) (q := r + 1) (by omega) (by omega)
        have hslope : ((2 * r + 1 : ℕ) : ℝ) * (((2 * r + 1 - 1).choose (r + 1 - 1) : ℕ) : ℝ) *
            (2 : ℝ) ^ (1 - ((2 * r + 1 : ℕ) : ℤ)) = kMajSlope (2 * r + 1) := by
          rw [kMajSlope, show (2 * r + 1) / 2 = r by omega, show 2 * r + 1 - 1 = 2 * r by omega,
            Nat.add_sub_cancel]; ring
        rwa [hhalf, hslope] at hb }

/-- For every `k ≥ 3`, the `k`-majority update function `kMajUpdate k` is of majority type with
parameters `(kMajOrder k, kMajLeadCoeff k, kMajSlope k)`. -/
theorem isMajorityTypeWith_kMajUpdate {k : ℕ} (hk : 3 ≤ k) :
    IsMajorityTypeWith (kMajUpdate k) (kMajOrder k) (kMajLeadCoeff k) (kMajSlope k) := by
  rcases Nat.even_or_odd k with ⟨s, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ s by omega)
    rw [show r + 2 + (r + 2) = (2 * (r + 1) + 1) + 1 by omega,
      kMajUpdate_add_one_of_odd ⟨r + 1, rfl⟩, kMajSlope_add_one_of_odd ⟨r + 1, rfl⟩,
      kMajLeadCoeff_eq_choose_order (by omega),
      show kMajOrder ((2 * (r + 1) + 1) + 1) = r + 2 by rw [kMajOrder]; omega,
      show 2 * (r + 2) - 1 = 2 * (r + 1) + 1 by omega, show r + 2 - 1 = r + 1 by omega]
    exact isMajorityTypeWith_kMajUpdate_odd_aux (by omega)
  · rw [show kMajOrder (2 * r + 1) = r + 1 by rw [kMajOrder]; omega,
      kMajLeadCoeff_of_odd ⟨r, rfl⟩, show (2 * r + 1) / 2 = r by omega]
    exact isMajorityTypeWith_kMajUpdate_odd_aux (by omega)

/-- For odd `k ≥ 3`, `kMajUpdate k` is of majority type with `(⌈k/2⌉, C(k, ⌊k/2⌋), γ_{k-maj})`. -/
theorem isMajorityTypeWith_kMajUpdate_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    IsMajorityTypeWith (kMajUpdate k) (kMajOrder k) (k.choose (k / 2) : ℝ) (kMajSlope k) := by
  rw [← kMajLeadCoeff_of_odd hodd]; exact isMajorityTypeWith_kMajUpdate hk

/-- Explicit cubic polynomial form of `3`-majority: `kMajUpdate 3 x = 3 x^2 - 2 x^3`. -/
theorem kMajUpdate_three (x : ℝ) : kMajUpdate 3 x = 3 * x ^ 2 - 2 * x ^ 3 := by
  change kMajUpdate (2 * 1 + 1) x = 3 * x ^ 2 - 2 * x ^ 3
  rw [kMajUpdate_odd_eq_binomUpperTail, binomUpperTail, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide)]; norm_num; ring

/-- `3`-majority is of majority type with parameters `(m, β, γ) = (2, 3, 3 / 2)`. -/
theorem isMajorityTypeWith_kMajUpdate_three : IsMajorityTypeWith (kMajUpdate 3) 2 3 (3 / 2) := by
  have h := isMajorityTypeWith_kMajUpdate (k := 3) (by decide)
  have hlead : kMajLeadCoeff 3 = 3 := by rw [kMajLeadCoeff_of_odd (k := 3) ⟨1, rfl⟩]; norm_num
  rwa [show kMajOrder 3 = 2 by decide, hlead, show kMajSlope 3 = 3 / 2 by rw [kMajSlope]; norm_num]
    at h

/-- Explicit cubic polynomial form of `4`-majority: `kMajUpdate 4 x = 3 x^2 - 2 x^3`. -/
theorem kMajUpdate_four (x : ℝ) : kMajUpdate 4 x = 3 * x ^ 2 - 2 * x ^ 3 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, congrFun (kMajUpdate_add_one_of_odd (k := 3) ⟨1, rfl⟩) x,
    kMajUpdate_three]

/-- `4`-majority is of majority type with parameters `(m, β, γ) = (2, 3, 3 / 2)`. -/
theorem isMajorityTypeWith_kMajUpdate_four : IsMajorityTypeWith (kMajUpdate 4) 2 3 (3 / 2) := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, kMajUpdate_add_one_of_odd (k := 3) ⟨1, rfl⟩]
  exact isMajorityTypeWith_kMajUpdate_three

/-- Counterexample showing that for even `k = 4`, the unhalved binomial coefficient
`C(4, 2) = 6` is not the leading monomial coefficient of `kMajUpdate 4`. -/
theorem not_isMajorityTypeWith_kMajUpdate_four_unhalved :
    ¬ IsMajorityTypeWith (kMajUpdate 4) 2 (Nat.choose 4 2 : ℝ) (kMajSlope 4) := fun h ↦ by
  have heq :=
    leadCoeff_eq_of_isBigO_zero isMajorityTypeWith_kMajUpdate_four.isBigO_zero h.isBigO_zero
  rw [show Nat.choose 4 2 = 6 by decide] at heq; norm_num at heq

/-! ### Stirling Asymptotic for `kMajSlope` -/

private lemma centralBinom_div_four_pow_mul_sqrt_eq_stirling {r : ℕ} (hr : r ≠ 0) :
    ((2 * r).choose r : ℝ) / (4 : ℝ) ^ r * √(r : ℝ) =
      Stirling.stirlingSeq (2 * r) / Stirling.stirlingSeq r ^ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hfact : ((2 * r).factorial : ℝ) = ((2 * r).choose r : ℝ) * (r.factorial : ℝ) ^ 2 := by
    have h := Nat.add_choose_mul_factorial_mul_factorial r r
    rw [← two_mul, mul_assoc, ← sq] at h; exact_mod_cast h.symm
  have hsqrt4 : √(2 * ((2 * r : ℕ) : ℝ)) = 2 * √(r : ℝ) := by
    rw [show (2 : ℝ) * ((2 * r : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (r : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  set E : ℝ := ((r : ℝ) / Real.exp 1) ^ r
  have hE : E ≠ 0 := by positivity
  have hpow2 : (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) = (4 : ℝ) ^ r * E ^ 2 := by
    dsimp only [E]
    rw [show ((2 * r : ℕ) : ℝ) / Real.exp 1 = 2 * ((r : ℝ) / Real.exp 1) by push_cast; ring,
      mul_pow, pow_mul, pow_mul']; norm_num
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq, hfact, hsqrt4, hpow2]
  change ((2 * r).choose r : ℝ) / (4 : ℝ) ^ r * √(r : ℝ) =
    ((2 * r).choose r : ℝ) * (r.factorial : ℝ) ^ 2 / (2 * √(r : ℝ) * ((4 : ℝ) ^ r * E ^ 2)) /
      ((r.factorial : ℝ) / (√(2 * (r : ℝ)) * E)) ^ 2
  have hrfact : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hrfact, hE, hrpos.ne']; rw [Real.sq_sqrt hrpos.le]

private lemma tendsto_sqrt_two_mul_add_div (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun r : ℕ ↦ √((2 * (r : ℝ) + a) / (2 * (r : ℝ) + b))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun r : ℕ ↦ (a - b) * (2 * (r : ℝ) + b)⁻¹) atTop (𝓝 ((a - b) * 0)) :=
    tendsto_const_nhds.mul
      (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).inv_tendsto_atTop)
  have h1 : Tendsto (fun r : ℕ ↦ (2 * (r : ℝ) + a) / (2 * (r : ℝ) + b)) atTop (𝓝 1) := by
    have hsum : Tendsto (fun r : ℕ ↦ (1 : ℝ) + (a - b) * (2 * (r : ℝ) + b)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hden : 2 * (r : ℝ) + b ≠ 0 := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    field_simp [hden]; ring
  simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto).comp h1

private lemma tendsto_kMajSlope_odd :
    Tendsto (fun r : ℕ ↦ kMajSlope (2 * r + 1) / √(2 * ((2 * r + 1 : ℕ) : ℝ) / Real.pi))
      atTop (𝓝 1) := by
  have hstirl : Tendsto (fun r : ℕ ↦ Stirling.stirlingSeq (2 * r) / Stirling.stirlingSeq r ^ 2)
      atTop (𝓝 (√Real.pi / √Real.pi ^ 2)) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.const_mul_atTop' two_pos)).div
      (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2) (by positivity)
  have hrat : Tendsto (fun r : ℕ ↦ √((2 * (r : ℝ) + 1) / (2 * (r : ℝ)))) atTop (𝓝 1) := by
    simpa using tendsto_sqrt_two_mul_add_div 1 le_rfl
  have hprod := (hstirl.mul (tendsto_const_nhds (x := √Real.pi))).mul hrat
  rw [show √Real.pi / √Real.pi ^ 2 * √Real.pi * 1 = 1 by
    have hpi : √Real.pi ≠ 0 := by positivity
    field_simp [hpi]] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [← centralBinom_div_four_pow_mul_sqrt_eq_stirling (by omega), kMajSlope,
    show (2 * r + 1) / 2 = r by omega, show 2 * r + 1 - 1 = 2 * r by omega,
    show (1 - ((2 * r + 1 : ℕ) : ℤ)) = -((2 * r : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hpipos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsq : √(r : ℝ) * √Real.pi * √((2 * (r : ℝ) + 1) / (2 * (r : ℝ))) =
      ((2 * r + 1 : ℕ) : ℝ) / √(2 * ((2 * r + 1 : ℕ) : ℝ) / Real.pi) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √(r : ℝ) * √Real.pi * _),
      ← Real.sqrt_sq (by positivity : 0 ≤ ((2 * r + 1 : ℕ) : ℝ) / _)]
    refine congrArg Real.sqrt ?_
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hrpos.le, Real.sq_sqrt hpipos.le,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast; field_simp [hrpos.ne', hpipos.ne', (show (2 * (r : ℝ) + 1) ≠ 0 by positivity)]
  calc
    ((2 * r).choose r : ℝ) / 4 ^ r * √(r : ℝ) * √Real.pi *
        √((2 * (r : ℝ) + 1) / (2 * (r : ℝ)))
      = (((2 * r).choose r : ℝ) / 4 ^ r) *
        (√(r : ℝ) * √Real.pi * √((2 * (r : ℝ) + 1) / (2 * (r : ℝ)))) := by ring
    _ = (((2 * r).choose r : ℝ) / 4 ^ r) *
        (((2 * r + 1 : ℕ) : ℝ) / √(2 * ((2 * r + 1 : ℕ) : ℝ) / Real.pi)) := by rw [hsq]
    _ = ((2 * r).choose r : ℝ) * (4 ^ r)⁻¹ * ((2 * r + 1 : ℕ) : ℝ) /
        √(2 * ((2 * r + 1 : ℕ) : ℝ) / Real.pi) := by ring

/-- Stirling asymptotic for the `k`-majority slope:
`γ_{k-maj} / √(2k / π) → 1` as `k → ∞`. -/
theorem tendsto_kMajSlope_div_sqrt :
    Tendsto (fun k : ℕ ↦ kMajSlope k / Real.sqrt (2 * (k : ℝ) / Real.pi)) atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun k ↦ kMajSlope k / Real.sqrt (2 * (k : ℝ) / Real.pi)
  have heven_shift : Tendsto (fun r : ℕ ↦ u (2 * r + 2)) atTop (𝓝 1) := by
    have hrat : Tendsto (fun r : ℕ ↦ √(2 * ((2 * r + 1 : ℕ) : ℝ) / Real.pi) /
        √(2 * ((2 * r + 2 : ℕ) : ℝ) / Real.pi)) atTop (𝓝 1) := by
      refine (tendsto_sqrt_two_mul_add_div 1 (by norm_num : (0 : ℝ) ≤ 2)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with r _
      rw [← Real.sqrt_div (by positivity)]; refine congrArg Real.sqrt ?_
      have hden : (2 * (r : ℝ) + 2) ≠ 0 := by positivity
      push_cast; rw [div_div_div_cancel_right₀ Real.pi_ne_zero]; field_simp [hden]
    have hmul : Tendsto (fun r : ℕ ↦
        (kMajSlope (2 * r + 1) / √(2 * ((2 * r + 1 : ℕ) : ℝ) / Real.pi)) *
        (√(2 * ((2 * r + 1 : ℕ) : ℝ) / Real.pi) /
          √(2 * ((2 * r + 2 : ℕ) : ℝ) / Real.pi))) atTop (𝓝 1) := by
      simpa using tendsto_kMajSlope_odd.mul hrat
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r _
    dsimp only [u]
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by rfl, kMajSlope_add_one_of_odd ⟨r, rfl⟩]
    have hden : √(2 * ((2 * r + 1 : ℕ) : ℝ) / Real.pi) ≠ 0 := by positivity
    field_simp [hden]
  have heven : Tendsto (fun r : ℕ ↦ u (2 * r)) atTop (𝓝 1) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]; simpa [Nat.mul_add] using heven_shift
  rw [Filter.tendsto_iff_forall_eventually_mem]; intro s hs
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (heven.eventually hs)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (tendsto_kMajSlope_odd.eventually hs)
  refine eventually_atTop.mpr ⟨2 * max R₀ R₁ + 1, fun k hk ↦ ?_⟩
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [← two_mul]; exact hR₀ r (by omega)
  · exact hR₁ r (by omega)

/-! ### Uniform Two-Point Distribution on `ℕ` -/

/-- Uniform probability mass function on a two-element subset `{a, b} ⊆ ℕ` (`a ≠ b`), assigning
probability `1 / 2` to `a` and `b` and `0` elsewhere. -/
noncomputable def unifPairPMF (a b : ℕ) (hab : a ≠ b) : PMF ℕ :=
  PMF.ofFinset (fun n ↦ if n = a ∨ n = b then (1 / 2 : ℝ≥0∞) else 0) {a, b}
    (by
      rw [Finset.sum_pair hab]
      simp only [true_or, or_true, ↓reduceIte]
      exact ENNReal.add_halves 1)
    (fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2])

/-- Evaluation of `unifPairPMF` in `ℝ≥0∞`. -/
@[simp]
theorem unifPairPMF_apply (a b : ℕ) (hab : a ≠ b) (n : ℕ) :
    unifPairPMF a b hab n = if n = a ∨ n = b then (1 / 2 : ℝ≥0∞) else 0 := by
  rw [unifPairPMF, PMF.ofFinset_apply]

/-- Real-valued probability mass of `unifPairPMF`. -/
theorem toReal_unifPairPMF_apply (a b : ℕ) (hab : a ≠ b) (n : ℕ) :
    (unifPairPMF a b hab n).toReal = if n = a ∨ n = b then (1 / 2 : ℝ) else 0 := by
  rw [unifPairPMF_apply]; split_ifs <;> norm_num

/-- Support of `unifPairPMF a b hab` is `{a, b}`. -/
@[simp]
theorem support_unifPairPMF (a b : ℕ) (hab : a ≠ b) :
    (unifPairPMF a b hab).support = {a, b} := by
  ext n
  by_cases h : n = a ∨ n = b <;> simp [PMF.mem_support_iff, unifPairPMF_apply, h]

/-- Minimum element of the support of `unifPairPMF a b` when `a < b`. -/
theorem sInf_support_unifPairPMF {a b : ℕ} (hab : a < b) :
    sInf (unifPairPMF a b hab.ne).support = a := by
  rw [support_unifPairPMF]
  exact le_antisymm (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (by simp))
    (le_csInf ⟨a, by simp⟩ (by rintro n (rfl | rfl) <;> omega))

/-! ### Protocol 2: Randomized `k`-Majority (`rand-k-maj`) -/

/-- Update function `f(x) = ∑_{k ∈ ℕ} P(K = k) f_k(x)` of the randomized `k`-majority protocol
driven by sample-size distribution `p : PMF ℕ`. -/
noncomputable def randKMajUpdate (p : PMF ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (p k).toReal * kMajUpdate k x

/-- Definitional unfolding of `randKMajUpdate`. -/
theorem randKMajUpdate_def (p : PMF ℕ) (x : ℝ) :
    randKMajUpdate p x = ∑' k : ℕ, (p k).toReal * kMajUpdate k x := by
  rfl

/-- Finite-sum representation of `randKMajUpdate p` when `p` is supported in `[3, M]`. -/
theorem randKMajUpdate_eq_sum_Icc {p : PMF ℕ} {M : ℕ} (hp : p.support ⊆ Set.Icc 3 M) (x : ℝ) :
    randKMajUpdate p x = ∑ k ∈ Finset.Icc 3 M, (p k).toReal * kMajUpdate k x := by
  rw [randKMajUpdate]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hp0 : p k = 0 := pmf_eq_zero_of_notMem (by simpa using hp) hk
  simp [hp0]

/-- Smallest sample size `k₁ = inf {k : P(K = k) > 0}` in the support of `p`. -/
noncomputable def randKMajMinSupport (p : PMF ℕ) : ℕ :=
  sInf p.support

/-- Definitional unfolding of `randKMajMinSupport`. -/
theorem randKMajMinSupport_def (p : PMF ℕ) : randKMajMinSupport p = sInf p.support := by rfl

/-- Boundary-decay order `m = ⌈k₁ / 2⌉ = (k₁ + 1) / 2` of `randKMajUpdate p`. -/
noncomputable def randKMajOrder (p : PMF ℕ) : ℕ :=
  kMajOrder (randKMajMinSupport p)

/-- Definitional unfolding of `randKMajOrder`. -/
theorem randKMajOrder_def (p : PMF ℕ) :
    randKMajOrder p = kMajOrder (randKMajMinSupport p) := by rfl

/-- Leading monomial coefficient `β = (P(K = 2m - 1) + P(K = 2m)) C(2m - 1, m - 1)` of
`randKMajUpdate p` at `x = 0`, accounting for both `f_{2m - 1}` and `f_{2m} = f_{2m - 1}`. -/
noncomputable def randKMajLeadCoeff (p : PMF ℕ) : ℝ :=
  ((p (2 * randKMajOrder p - 1)).toReal + (p (2 * randKMajOrder p)).toReal) *
    ((2 * randKMajOrder p - 1).choose (randKMajOrder p - 1) : ℝ)

/-- Definitional unfolding of `randKMajLeadCoeff`. -/
theorem randKMajLeadCoeff_def (p : PMF ℕ) :
    randKMajLeadCoeff p =
      ((p (2 * randKMajOrder p - 1)).toReal + (p (2 * randKMajOrder p)).toReal) *
        ((2 * randKMajOrder p - 1).choose (randKMajOrder p - 1) : ℝ) := by
  rfl

/-- When `k₁` is odd and `p (k₁ + 1) = 0`, `randKMajLeadCoeff p` simplifies to
`P(K = k₁) * C(k₁, ⌊k₁ / 2⌋)`. -/
theorem randKMajLeadCoeff_of_odd {p : PMF ℕ} (hodd : Odd (randKMajMinSupport p))
    (hnext : p (randKMajMinSupport p + 1) = 0) :
    randKMajLeadCoeff p =
      (p (randKMajMinSupport p)).toReal *
        ((randKMajMinSupport p).choose (randKMajMinSupport p / 2) : ℝ) := by
  obtain ⟨r, hr⟩ := hodd
  rw [randKMajLeadCoeff, randKMajOrder, hr, show kMajOrder (2 * r + 1) = r + 1 by
    rw [kMajOrder]; omega]
  have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  have h2 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
  have hnext' : p (2 * r + 1 + 1) = 0 := hr ▸ hnext
  rw [h1, h2, hnext', ENNReal.toReal_zero, add_zero, Nat.add_sub_cancel,
    show (2 * r + 1) / 2 = r by omega]

/-- Instability slope `γ = E[C(K - 1, ⌊K / 2⌋) 2^{1 - K} K]` of `randKMajUpdate p` at `1 / 2`. -/
noncomputable def randKMajSlope (p : PMF ℕ) : ℝ :=
  ∑' k : ℕ, (p k).toReal * kMajSlope k

/-- Definitional unfolding of `randKMajSlope`. -/
theorem randKMajSlope_def (p : PMF ℕ) :
    randKMajSlope p = ∑' k : ℕ, (p k).toReal * kMajSlope k := by rfl

/-- Finite-sum representation of `randKMajSlope p` when `p` is supported in `[3, M]`. -/
theorem randKMajSlope_eq_sum_Icc {p : PMF ℕ} {M : ℕ} (hp : p.support ⊆ Set.Icc 3 M) :
    randKMajSlope p = ∑ k ∈ Finset.Icc 3 M, (p k).toReal * kMajSlope k := by
  rw [randKMajSlope]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hp0 : p k = 0 := pmf_eq_zero_of_notMem (by simpa using hp) hk
  simp [hp0]

/-- For every distribution `p : PMF ℕ` supported on `[3, M]`, `randKMajUpdate p` is of majority
type with parameters `(randKMajOrder p, randKMajLeadCoeff p, randKMajSlope p)`. -/
theorem isMajorityTypeWith_randKMajUpdate {p : PMF ℕ} {M : ℕ} (hp : p.support ⊆ Set.Icc 3 M) :
    IsMajorityTypeWith (randKMajUpdate p) (randKMajOrder p)
      (randKMajLeadCoeff p) (randKMajSlope p) := by
  let s := Finset.Icc 3 M
  have hs : p.support ⊆ ↑s := by simpa [s] using hp
  have hsum1 : ∑ k ∈ s, (p k).toReal = 1 := sum_toReal_pmf_eq_one hs
  have hfun : randKMajUpdate p = fun x ↦ ∑ k ∈ s, (p k).toReal * kMajUpdate k x := by
    ext x; exact randKMajUpdate_eq_sum_Icc hp x
  have hk₁_mem : randKMajMinSupport p ∈ p.support := Nat.sInf_mem p.support_nonempty
  have hk₁_Icc : randKMajMinSupport p ∈ Set.Icc 3 M := hp hk₁_mem
  have hm_ge : 2 ≤ randKMajOrder p := by
    rw [randKMajOrder, kMajOrder]; have := hk₁_Icc.1; omega
  have hk₁_cases : randKMajMinSupport p = 2 * randKMajOrder p - 1 ∨
      randKMajMinSupport p = 2 * randKMajOrder p := by
    rw [randKMajOrder, kMajOrder]; have := hk₁_Icc.1; omega
  have hpk₁_pos : 0 < (p (randKMajMinSupport p)).toReal :=
    ENNReal.toReal_pos hk₁_mem (p.apply_ne_top _)
  refine
    { two_le_m := hm_ge
      beta_pos := by
        rw [randKMajLeadCoeff]
        have hwpos : 0 < (p (2 * randKMajOrder p - 1)).toReal +
            (p (2 * randKMajOrder p)).toReal := by
          rcases hk₁_cases with h | h <;> rw [← h]
          · exact add_pos_of_pos_of_nonneg hpk₁_pos ENNReal.toReal_nonneg
          · exact add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hpk₁_pos
        have hcpos : (0 : ℝ) <
            ((2 * randKMajOrder p - 1).choose (randKMajOrder p - 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        positivity
      gamma_gt_one := by
        rw [randKMajSlope_eq_sum_Icc hp]
        have hle : ∑ k ∈ s, (p k).toReal * (3 / 2 : ℝ) ≤
            ∑ k ∈ s, (p k).toReal * kMajSlope k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          exact mul_le_mul_of_nonneg_left (three_halves_le_kMajSlope hk3) ENNReal.toReal_nonneg
        rw [← Finset.sum_mul, hsum1, one_mul] at hle
        linarith
      mapsTo := by
        intro x hx
        rw [randKMajUpdate_eq_sum_Icc hp]
        refine ⟨Finset.sum_nonneg fun k hk ↦ ?_, ?_⟩
        · have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          exact mul_nonneg ENNReal.toReal_nonneg
            ((isMajorityTypeWith_kMajUpdate hk3).mapsTo hx).1
        · calc ∑ k ∈ s, (p k).toReal * kMajUpdate k x
              ≤ ∑ k ∈ s, (p k).toReal * 1 := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
                exact mul_le_mul_of_nonneg_left
                  ((isMajorityTypeWith_kMajUpdate hk3).mapsTo hx).2 ENNReal.toReal_nonneg
            _ = 1 := by simp [hsum1]
      contDiffOn := by
        rw [hfun]
        exact (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_kMajUpdate k)).contDiffOn
      convexOn := by
        rw [hfun]
        exact convexOn_finset_sum s (convex_Icc 0 (1 / 2)) (fun k _ ↦ ENNReal.toReal_nonneg)
          fun k hk ↦ (isMajorityTypeWith_kMajUpdate (Finset.mem_Icc.mp hk).1).convexOn
      symm := by
        intro x hx
        rw [randKMajUpdate_eq_sum_Icc hp, randKMajUpdate_eq_sum_Icc hp]
        calc 1 - ∑ k ∈ s, (p k).toReal * kMajUpdate k (1 - x)
            = (∑ k ∈ s, (p k).toReal) - ∑ k ∈ s, (p k).toReal * kMajUpdate k (1 - x) := by
              rw [hsum1]
          _ = ∑ k ∈ s, (p k).toReal * (1 - kMajUpdate k (1 - x)) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k ∈ s, (p k).toReal * kMajUpdate k x := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [(isMajorityTypeWith_kMajUpdate (Finset.mem_Icc.mp hk).1).symm x hx]
      isBigO_zero := by
        let m := randKMajOrder p
        let N := max M (2 * m)
        have hpN : p.support ⊆ Set.Icc 3 N := fun k hk ↦
          ⟨(hp hk).1, le_trans (hp hk).2 (le_max_left _ _)⟩
        let t := Finset.Icc 3 N
        have hm1_mem : 2 * m - 1 ∈ t := by rw [Finset.mem_Icc]; omega
        have hm2_mem : 2 * m ∈ t := by rw [Finset.mem_Icc]; omega
        let c : ℕ → ℝ := fun k ↦
          if k = 2 * m - 1 ∨ k = 2 * m then
            (p k).toReal * ((2 * m - 1).choose (m - 1) : ℝ)
          else 0
        have hcsum : ∑ k ∈ t, c k = randKMajLeadCoeff p := by
          have hsub : ({2 * m - 1, 2 * m} : Finset ℕ) ⊆ t := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> assumption
          have hsum_eq : ∑ k ∈ t, c k = ∑ k ∈ ({2 * m - 1, 2 * m} : Finset ℕ), c k := by
            symm
            refine Finset.sum_subset hsub fun k _ hk ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
          rw [hsum_eq, Finset.sum_pair (by omega)]
          dsimp only [c]
          simp only [true_or, or_true, ↓reduceIte, randKMajLeadCoeff]
          ring
        have hrew : (fun x : ℝ ↦ randKMajUpdate p x - randKMajLeadCoeff p * x ^ m) =
            fun x ↦ ∑ k ∈ t, ((p k).toReal * kMajUpdate k x - c k * x ^ m) := by
          ext x
          rw [randKMajUpdate_eq_sum_Icc hpN, ← hcsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        rw [hrew]
        refine isBigO_finset_sum t fun k hk ↦ ?_
        have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        by_cases hk_pair : k = 2 * m - 1 ∨ k = 2 * m
        · have hck : c k = (p k).toReal * kMajLeadCoeff k := by
            dsimp only [c]
            rw [ite_eq_left_iff.mpr fun h ↦ (h hk_pair).elim,
              kMajLeadCoeff_eq_choose_order (by omega)]
            have hord : kMajOrder k = m := by rw [kMajOrder]; omega
            rw [hord]
          have hord : kMajOrder k = m := by rw [kMajOrder]; omega
          rw [hck]
          have hb := (isMajorityTypeWith_kMajUpdate hk3).isBigO_zero
          rw [hord] at hb
          simpa [mul_sub, mul_assoc] using hb.const_mul_left (p k).toReal
        · have hck : c k = 0 := by
            dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ (hk_pair h).elim
          simp only [hck, zero_mul, sub_zero]
          rcases lt_or_ge k (randKMajMinSupport p) with hklt | hkge
          · have hp0 : p k = 0 :=
              Classical.not_not.mp (notMem_of_lt_csInf hklt ⟨0, fun _ _ ↦ Nat.zero_le _⟩)
            simp only [hp0, ENNReal.toReal_zero, zero_mul]
            exact Asymptotics.isBigO_zero (fun x : ℝ ↦ x ^ (m + 1)) (𝓝[Icc (0 : ℝ) 1] 0)
          · have hord_gt : m + 1 ≤ kMajOrder k := by
              have : 2 * m + 1 ≤ k := by omega
              rw [kMajOrder]; omega
            have hb1 := (isMajorityTypeWith_kMajUpdate hk3).isBigO_zero
            have hpow1 : (fun x : ℝ ↦ x ^ (kMajOrder k + 1)) =O[𝓝[Icc (0 : ℝ) 1] 0]
                (fun x : ℝ ↦ x ^ (m + 1)) :=
              (isBigO_pow_of_factor (P := fun x ↦ x ^ (kMajOrder k - m)) (by fun_prop) fun x ↦ by
                rw [← pow_add, show kMajOrder k - m + (m + 1) = kMajOrder k + 1 by omega]).mono
                nhdsWithin_le_nhds
            have hpow0 : (fun x : ℝ ↦ kMajLeadCoeff k * x ^ kMajOrder k) =O[𝓝[Icc (0 : ℝ) 1] 0]
                (fun x : ℝ ↦ x ^ (m + 1)) :=
              (isBigO_pow_of_factor (P := fun x ↦ kMajLeadCoeff k * x ^ (kMajOrder k - (m + 1)))
                (by fun_prop) fun x ↦ by
                  rw [mul_assoc, ← pow_add,
                    show kMajOrder k - (m + 1) + (m + 1) = kMajOrder k by omega]).mono
                nhdsWithin_le_nhds
            have htot : kMajUpdate k =O[𝓝[Icc (0 : ℝ) 1] 0] (fun x : ℝ ↦ x ^ (m + 1)) := by
              simpa using (hb1.trans hpow1).add hpow0
            exact htot.const_mul_left (p k).toReal
      isBigO_half := by
        have hrew : (fun x : ℝ ↦ randKMajUpdate p (1 / 2 + x) - (1 / 2 + randKMajSlope p * x)) =
            fun x ↦ ∑ k ∈ s, (p k).toReal *
              (kMajUpdate k (1 / 2 + x) - (1 / 2 + kMajSlope k * x)) := by
          ext x
          rw [randKMajUpdate_eq_sum_Icc hp, randKMajSlope_eq_sum_Icc hp]
          have h1 : (1 / 2 : ℝ) + (∑ k ∈ s, (p k).toReal * kMajSlope k) * x =
              ∑ k ∈ s, (p k).toReal * (1 / 2 + kMajSlope k * x) := by
            calc (1 / 2 : ℝ) + (∑ k ∈ s, (p k).toReal * kMajSlope k) * x
                = (∑ k ∈ s, (p k).toReal) * (1 / 2) +
                    ∑ k ∈ s, (p k).toReal * kMajSlope k * x := by
                  rw [hsum1, one_mul, Finset.sum_mul]
              _ = ∑ k ∈ s, (p k).toReal * (1 / 2 + kMajSlope k * x) := by
                    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [h1, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrew]
        exact isBigO_finset_sum s fun k hk ↦
          ((isMajorityTypeWith_kMajUpdate (Finset.mem_Icc.mp hk).1).isBigO_half).const_mul_left
            (p k).toReal }

/-- Random-variable formulation of `rand-k-maj`: for a bounded sample-size random variable `K`
taking values almost surely in `[3, M]` on a probability space `(Ω, P)`, the mixture update
`x ↦ ∑_{3 ≤ k ≤ M} P(K = k) f_k(x)` is of majority type. -/
theorem isMajorityTypeWith_randKMajUpdate_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : Ω → ℕ} (hK : AEMeasurable K P) {M : ℕ}
    (hbdd : ∀ᵐ ω ∂P, K ω ∈ Set.Icc 3 M) :
    let _ : IsProbabilityMeasure (P.map K) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hK MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let p : PMF ℕ := (P.map K).toPMF
    IsMajorityTypeWith (fun x ↦ ∑ k ∈ Finset.Icc 3 M, P.real {ω | K ω = k} * kMajUpdate k x)
      (randKMajOrder p) (randKMajLeadCoeff p) (randKMajSlope p) := by
  let _ : IsProbabilityMeasure (P.map K) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hK MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let p : PMF ℕ := (P.map K).toPMF
  have hp_supp : p.support ⊆ Set.Icc 3 M := fun k hk ↦ by
    by_contra hk_not; apply hk
    rw [Measure.toPMF_apply, Measure.map_apply_of_aemeasurable hK (measurableSet_singleton k)]
    exact measure_mono_null
      (show K ⁻¹' {k} ⊆ {ω | ¬ K ω ∈ Set.Icc 3 M} from
        fun ω hω hmem ↦ hk_not ((Set.mem_preimage.mp hω) ▸ hmem)) (ae_iff.mp hbdd)
  have hfun : (fun x ↦ ∑ k ∈ Finset.Icc 3 M, P.real {ω | K ω = k} * kMajUpdate k x) =
      randKMajUpdate p := by
    ext x; rw [randKMajUpdate_eq_sum_Icc hp_supp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.toPMF_apply, Measure.map_apply_of_aemeasurable hK (measurableSet_singleton k),
      measureReal_def]; rfl
  change IsMajorityTypeWith (fun x ↦ ∑ k ∈ Finset.Icc 3 M, P.real {ω | K ω = k} * kMajUpdate k x)
    (randKMajOrder p) (randKMajLeadCoeff p) (randKMajSlope p)
  rw [hfun]; exact isMajorityTypeWith_randKMajUpdate hp_supp

/-- Counterexample for `K ~ Unif{3, 4}`: `k₁ = 3` is odd and `K` is supported on `{3, 4}`, yet
because `f_4 = f_3`, the true leading coefficient is `randKMajLeadCoeff p = 3` rather than
`P(K = 3) C(3, 1) = 3 / 2`. -/
theorem not_isMajorityTypeWith_randKMajUpdate_three_four_naive :
    let p := unifPairPMF 3 4 (by decide)
    randKMajMinSupport p = 3 ∧ Odd (randKMajMinSupport p) ∧ p.support ⊆ Set.Icc 3 4 ∧
      randKMajLeadCoeff p = 3 ∧
      ¬ IsMajorityTypeWith (randKMajUpdate p) (randKMajOrder p)
          ((p 3).toReal * (Nat.choose 3 1 : ℝ)) (randKMajSlope p) := by
  let p := unifPairPMF 3 4 (by decide)
  have hk₁ : randKMajMinSupport p = 3 := sInf_support_unifPairPMF (by decide)
  have hsupp : p.support ⊆ Set.Icc 3 4 := by
    rw [support_unifPairPMF]; rintro k (rfl | rfl) <;> simp
  have hord : randKMajOrder p = 2 := by rw [randKMajOrder, hk₁, kMajOrder]
  have hlead : randKMajLeadCoeff p = 3 := by
    rw [randKMajLeadCoeff, hord, show Nat.choose (2 * 2 - 1) (2 - 1) = 3 by decide]
    simp only [p, toReal_unifPairPMF_apply]; norm_num
  refine ⟨hk₁, by rw [hk₁]; exact ⟨1, rfl⟩, hsupp, hlead, fun hbad ↦ ?_⟩
  have htrue := isMajorityTypeWith_randKMajUpdate hsupp
  have heq := leadCoeff_eq_of_isBigO_zero htrue.isBigO_zero hbad.isBigO_zero
  rw [hlead, show Nat.choose 3 1 = 3 by decide] at heq
  simp only [toReal_unifPairPMF_apply] at heq
  norm_num at heq

/-! ### Protocol 3: Random-Threshold `k`-Neighbor Protocol (`k-neighb-rand`) -/

/-- Update function `f(x) = ∑_{2 ≤ q ≤ k - 1} P(Q = q) P(Bin(k, x) ≥ q)` of the `k-neighb-rand`
protocol with threshold distribution `pQ : PMF ℕ`. -/
noncomputable def kNeighbRandUpdate (k : ℕ) (pQ : PMF ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 2 (k - 1), (pQ q).toReal * binomUpperTail k q x

/-- Definitional unfolding of `kNeighbRandUpdate`. -/
theorem kNeighbRandUpdate_def (k : ℕ) (pQ : PMF ℕ) (x : ℝ) :
    kNeighbRandUpdate k pQ x =
      ∑ q ∈ Finset.Icc 2 (k - 1), (pQ q).toReal * binomUpperTail k q x := by
  rfl

/-- Smallest active threshold `q₁ = inf {q : P(Q = q) > 0}` of `k-neighb-rand`. -/
noncomputable def kNeighbRandOrder (pQ : PMF ℕ) : ℕ :=
  sInf pQ.support

/-- Definitional unfolding of `kNeighbRandOrder`. -/
theorem kNeighbRandOrder_def (pQ : PMF ℕ) : kNeighbRandOrder pQ = sInf pQ.support := by rfl

/-- Leading monomial coefficient `β = P(Q = q₁) C(k, q₁)` of `kNeighbRandUpdate k pQ` at `0`. -/
noncomputable def kNeighbRandLeadCoeff (k : ℕ) (pQ : PMF ℕ) : ℝ :=
  (pQ (kNeighbRandOrder pQ)).toReal * (k.choose (kNeighbRandOrder pQ) : ℝ)

/-- Definitional unfolding of `kNeighbRandLeadCoeff`. -/
theorem kNeighbRandLeadCoeff_def (k : ℕ) (pQ : PMF ℕ) :
    kNeighbRandLeadCoeff k pQ =
      (pQ (kNeighbRandOrder pQ)).toReal * (k.choose (kNeighbRandOrder pQ) : ℝ) := by
  rfl

/-- Instability slope `γ = E[C(k - 1, Q - 1)] k 2^{1 - k}` of `kNeighbRandUpdate k pQ` at
`1 / 2`. -/
noncomputable def kNeighbRandSlope (k : ℕ) (pQ : PMF ℕ) : ℝ :=
  (∑ q ∈ Finset.Icc 2 (k - 1), (pQ q).toReal * ((k - 1).choose (q - 1) : ℝ)) *
    (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))

/-- Definitional unfolding of `kNeighbRandSlope`. -/
theorem kNeighbRandSlope_def (k : ℕ) (pQ : PMF ℕ) :
    kNeighbRandSlope k pQ =
      (∑ q ∈ Finset.Icc 2 (k - 1), (pQ q).toReal * ((k - 1).choose (q - 1) : ℝ)) *
        (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by
  rfl

/-- Symmetry of `kNeighbRandUpdate k pQ` around `1 / 2` whenever `pQ` is supported on
`[2, k - 1]` and symmetric (`pQ q = pQ (k + 1 - q)`). -/
theorem one_sub_kNeighbRandUpdate_one_sub {k : ℕ} (hk : 3 ≤ k) {pQ : PMF ℕ}
    (hpQ_supp : pQ.support ⊆ Set.Icc 2 (k - 1))
    (hpQ_symm : ∀ q ∈ Set.Icc 2 (k - 1), pQ q = pQ (k + 1 - q)) (x : ℝ) :
    1 - kNeighbRandUpdate k pQ (1 - x) = kNeighbRandUpdate k pQ x := by
  let s := Finset.Icc 2 (k - 1)
  have hsum1 : ∑ q ∈ s, (pQ q).toReal = 1 := sum_toReal_pmf_eq_one (by simpa [s] using hpQ_supp)
  nth_rw 1 [← hsum1]
  rw [kNeighbRandUpdate, kNeighbRandUpdate, ← Finset.sum_sub_distrib]
  have hterm : ∑ q ∈ s, ((pQ q).toReal - (pQ q).toReal * binomUpperTail k q (1 - x)) =
      ∑ q ∈ s, (pQ (k + 1 - q)).toReal * binomUpperTail k (k + 1 - q) x := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' : q ∈ Set.Icc 2 (k - 1) := Finset.mem_Icc.mp hq
    have hqk : q ≤ k + 1 := by have := hq'.2; omega
    rw [show (pQ q).toReal - (pQ q).toReal * binomUpperTail k q (1 - x) =
      (pQ q).toReal * (1 - binomUpperTail k q (1 - x)) by ring,
      hpQ_symm q hq', one_sub_binomUpperTail_one_sub hqk]
  rw [hterm]
  refine Finset.sum_bij (fun q _ ↦ k + 1 - q) ?_ ?_ ?_ ?_
  · intro q hq; simp only [s, Finset.mem_Icc] at hq ⊢; omega
  · intro q₁ hq₁ q₂ hq₂ _; simp only [s, Finset.mem_Icc] at hq₁ hq₂; omega
  · intro j hj; refine ⟨k + 1 - j, ?_, ?_⟩ <;> simp only [s, Finset.mem_Icc] at hj ⊢ <;> omega
  · intro _ _; rfl

/-- Repaired majority-type theorem for `k-neighb-rand`: if `k ≥ 3`, `pQ` is supported on
`[2, k - 1]` and symmetric (`pQ q = pQ (k + 1 - q)`), `kNeighbRandUpdate k pQ` is convex on
`[0, 1 / 2]`, and `kNeighbRandSlope k pQ > 1`, then `kNeighbRandUpdate k pQ` is of majority type
with parameters `(kNeighbRandOrder pQ, kNeighbRandLeadCoeff k pQ, kNeighbRandSlope k pQ)`. -/
theorem isMajorityTypeWith_kNeighbRandUpdate {k : ℕ} (hk : 3 ≤ k) {pQ : PMF ℕ}
    (hpQ_supp : pQ.support ⊆ Set.Icc 2 (k - 1))
    (hpQ_symm : ∀ q ∈ Set.Icc 2 (k - 1), pQ q = pQ (k + 1 - q))
    (hconv : ConvexOn ℝ (Set.Icc 0 (1 / 2)) (kNeighbRandUpdate k pQ))
    (hγ : 1 < kNeighbRandSlope k pQ) :
    IsMajorityTypeWith (kNeighbRandUpdate k pQ) (kNeighbRandOrder pQ)
      (kNeighbRandLeadCoeff k pQ) (kNeighbRandSlope k pQ) := by
  let s := Finset.Icc 2 (k - 1)
  have hsum1 : ∑ q ∈ s, (pQ q).toReal = 1 := sum_toReal_pmf_eq_one (by simpa [s] using hpQ_supp)
  let q₁ := kNeighbRandOrder pQ
  have hq₁_mem : q₁ ∈ pQ.support := Nat.sInf_mem pQ.support_nonempty
  have hq₁_Icc : q₁ ∈ Set.Icc 2 (k - 1) := hpQ_supp hq₁_mem
  have hsymm := one_sub_kNeighbRandUpdate_one_sub hk hpQ_supp hpQ_symm
  have hhalf : kNeighbRandUpdate k pQ (1 / 2) = 1 / 2 := by
    have h := hsymm (1 / 2); norm_num at h; linarith
  refine
    { two_le_m := hq₁_Icc.1
      beta_pos := by
        rw [kNeighbRandLeadCoeff]
        have hppos : 0 < (pQ q₁).toReal := ENNReal.toReal_pos hq₁_mem (pQ.apply_ne_top _)
        have hcpos : (0 : ℝ) < (k.choose q₁ : ℝ) := by
          exact_mod_cast Nat.choose_pos (by have := hq₁_Icc.2; omega)
        positivity
      gamma_gt_one := hγ
      mapsTo := by
        intro x hx; rw [kNeighbRandUpdate]
        refine ⟨Finset.sum_nonneg fun q _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (binomUpperTail_mem_Icc k q hx).1, ?_⟩
        calc ∑ q ∈ s, (pQ q).toReal * binomUpperTail k q x
            ≤ ∑ q ∈ s, (pQ q).toReal * 1 := Finset.sum_le_sum fun q _ ↦
              mul_le_mul_of_nonneg_left (binomUpperTail_mem_Icc k q hx).2 ENNReal.toReal_nonneg
          _ = 1 := by simp [hsum1]
      contDiffOn := by
        unfold kNeighbRandUpdate
        exact (ContDiff.sum fun q _ ↦ contDiff_const.mul (contDiff_binomUpperTail k q)).contDiffOn
      convexOn := hconv
      symm := fun x _ ↦ hsymm x
      isBigO_zero := by
        have hq₁_s : q₁ ∈ s := Finset.mem_Icc.mpr hq₁_Icc
        have hrew : (fun x : ℝ ↦ kNeighbRandUpdate k pQ x - kNeighbRandLeadCoeff k pQ * x ^ q₁) =
            fun x ↦ ∑ q ∈ s, ((pQ q).toReal * binomUpperTail k q x -
              (if q = q₁ then kNeighbRandLeadCoeff k pQ else 0) * x ^ q₁) := by
          ext x
          have hite : kNeighbRandLeadCoeff k pQ * x ^ q₁ =
              ∑ q ∈ s, (if q = q₁ then kNeighbRandLeadCoeff k pQ else 0) * x ^ q₁ := by
            simp [Finset.sum_ite_eq', hq₁_s]
          rw [kNeighbRandUpdate, hite, ← Finset.sum_sub_distrib]
        rw [hrew]
        refine (isBigO_finset_sum s fun q hq ↦ ?_).mono nhdsWithin_le_nhds
        rcases lt_trichotomy q q₁ with hlt | heq | hgt
        · have hp0 : pQ q = 0 :=
            Classical.not_not.mp (notMem_of_lt_csInf hlt ⟨0, fun _ _ ↦ Nat.zero_le _⟩)
          simp only [ite_eq_right_iff.mpr fun h ↦ (hlt.ne h).elim, hp0, ENNReal.toReal_zero,
            zero_mul, sub_zero]
          exact Asymptotics.isBigO_zero (fun x : ℝ ↦ x ^ (q₁ + 1)) (𝓝 (0 : ℝ))
        · simp only [heq, ↓reduceIte, kNeighbRandLeadCoeff]
          simpa [mul_sub, mul_assoc] using
            (isBigO_zero_binomUpperTail k q₁).const_mul_left (pQ q₁).toReal
        · simp only [hgt.ne', ↓reduceIte, zero_mul, sub_zero]
          have hpow1 : (fun x : ℝ ↦ x ^ (q + 1)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (q₁ + 1)) :=
            isBigO_pow_of_factor (P := fun x ↦ x ^ (q - q₁)) (by fun_prop) fun x ↦ by
              rw [← pow_add, show q - q₁ + (q₁ + 1) = q + 1 by omega]
          have hpow0 : (fun x : ℝ ↦ (k.choose q : ℝ) * x ^ q) =O[𝓝 (0 : ℝ)]
              (fun x : ℝ ↦ x ^ (q₁ + 1)) :=
            isBigO_pow_of_factor (P := fun x ↦ (k.choose q : ℝ) * x ^ (q - (q₁ + 1)))
              (by fun_prop) fun x ↦ by
                rw [mul_assoc, ← pow_add, show q - (q₁ + 1) + (q₁ + 1) = q by omega]
          have htot : binomUpperTail k q =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (q₁ + 1)) := by
            simpa using ((isBigO_zero_binomUpperTail k q).trans hpow1).add hpow0
          exact htot.const_mul_left (pQ q).toReal
      isBigO_half := by
        have hsum_val : ∑ q ∈ s, (pQ q).toReal * binomUpperTail k q (1 / 2) = 1 / 2 := by
          simpa [kNeighbRandUpdate, s] using hhalf
        have hrew : (fun x : ℝ ↦ kNeighbRandUpdate k pQ (1 / 2 + x) -
              (1 / 2 + kNeighbRandSlope k pQ * x)) =
            fun x ↦ ∑ q ∈ s, (pQ q).toReal * (binomUpperTail k q (1 / 2 + x) -
              (binomUpperTail k q (1 / 2) +
                (k : ℝ) * ((k - 1).choose (q - 1) : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) * x)) := by
          ext x
          have hlin : (1 / 2 : ℝ) + kNeighbRandSlope k pQ * x =
              ∑ q ∈ s, (pQ q).toReal * (binomUpperTail k q (1 / 2) +
                (k : ℝ) * ((k - 1).choose (q - 1) : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) * x) := by
            nth_rw 1 [← hsum_val]; rw [kNeighbRandSlope]
            calc (∑ q ∈ s, (pQ q).toReal * binomUpperTail k q (1 / 2)) +
                  (∑ q ∈ s, (pQ q).toReal * ((k - 1).choose (q - 1) : ℝ)) *
                    (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) * x
                = (∑ q ∈ s, (pQ q).toReal * binomUpperTail k q (1 / 2)) +
                    ∑ q ∈ s, (pQ q).toReal * ((k : ℝ) * ((k - 1).choose (q - 1) : ℝ) *
                      (2 : ℝ) ^ (1 - (k : ℤ)) * x) := by
                  congr 1; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun q _ ↦ by ring
              _ = _ := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun q _ ↦ by ring
          rw [kNeighbRandUpdate, hlin, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hrew]
        refine isBigO_finset_sum s fun q hq ↦ ?_
        have hq' := Finset.mem_Icc.mp hq
        exact (isBigO_half_binomUpperTail (by omega) (by omega)).const_mul_left (pQ q).toReal }

/-- Non-trivial sub-majority `k-neighb-rand` witness: for `k = 5` and `Q ~ Unif{2, 4}` (which puts
positive weight `1 / 2` on the sub-majority threshold `q = 2`), `kNeighbRandUpdate 5 pQ` is
unconditionally convex on `[0, 1 / 2]` and of majority type with `(m, β, γ) = (2, 5, 5 / 4)`. -/
theorem isMajorityTypeWith_kNeighbRandUpdate_five_two_four :
    IsMajorityTypeWith (kNeighbRandUpdate 5 (unifPairPMF 2 4 (by decide))) 2 5 (5 / 4) := by
  let pQ := unifPairPMF 2 4 (by decide)
  have hsupp : pQ.support ⊆ Set.Icc 2 (5 - 1) := by
    rw [support_unifPairPMF]; rintro q (rfl | rfl) <;> simp
  have hsymm : ∀ q ∈ Set.Icc 2 (5 - 1), pQ q = pQ (5 + 1 - q) := by
    intro q ⟨hq2, hq4⟩
    have hcases : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [pQ, unifPairPMF_apply]
  have hpoly : ∀ x : ℝ, kNeighbRandUpdate 5 pQ x =
      5 * x ^ 2 - 10 * x ^ 3 + 10 * x ^ 4 - 4 * x ^ 5 := fun x ↦ by
    rw [kNeighbRandUpdate, show Finset.Icc 2 (5 - 1) = {2, 3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), pQ, toReal_unifPairPMF_apply]
    norm_num
    rw [binomUpperTail, binomUpperTail, show Finset.Icc 2 5 = {2, 3, 4, 5} by decide,
      show Finset.Icc 4 5 = {4, 5} by decide]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_pair (by decide : (4 : ℕ) ≠ 5)]
    norm_num [Nat.choose]; ring
  have hconv : ConvexOn ℝ (Set.Icc 0 (1 / 2)) (kNeighbRandUpdate 5 pQ) := by
    rw [funext hpoly]
    let f' : ℝ → ℝ := fun x ↦ 10 * x - 30 * x ^ 2 + 40 * x ^ 3 - 20 * x ^ 4
    let f'' : ℝ → ℝ := fun x ↦ 10 * (1 - 2 * x) ^ 3
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'')
      (convex_Icc 0 (1 / 2)) (by fun_prop) (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x hx ↦ ?_)
    · refine ((((((hasDerivAt_pow 2 x).const_mul 5).sub ((hasDerivAt_pow 3 x).const_mul 10)).add
        ((hasDerivAt_pow 4 x).const_mul 10)).sub
        ((hasDerivAt_pow 5 x).const_mul 4)).congr_deriv ?_).hasDerivWithinAt
      dsimp only [f']; ring
    · refine ((((((hasDerivAt_id x).const_mul 10).sub ((hasDerivAt_pow 2 x).const_mul 30)).add
        ((hasDerivAt_pow 3 x).const_mul 40)).sub
        ((hasDerivAt_pow 4 x).const_mul 20)).congr_deriv ?_).hasDerivWithinAt
      dsimp only [f'']; ring
    · rw [interior_Icc] at hx; dsimp only [f'']
      have hpos : 0 ≤ 1 - 2 * x := by linarith [hx.2]
      positivity
  have hord : kNeighbRandOrder pQ = 2 := sInf_support_unifPairPMF (by decide)
  have hlead : kNeighbRandLeadCoeff 5 pQ = 5 := by
    rw [kNeighbRandLeadCoeff, hord, show Nat.choose 5 2 = 10 by decide]
    simp only [pQ, toReal_unifPairPMF_apply]; norm_num
  have hslope : kNeighbRandSlope 5 pQ = 5 / 4 := by
    rw [kNeighbRandSlope, show Finset.Icc 2 (5 - 1) = {2, 3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), pQ, toReal_unifPairPMF_apply]
    norm_num [Nat.choose]
  have hmain := isMajorityTypeWith_kNeighbRandUpdate (k := 5) (by decide) hsupp hsymm hconv
    (by rw [hslope]; norm_num)
  rwa [hord, hlead, hslope] at hmain

/-- Genuine-carrier counterexample for `k-neighb-rand` (`k = 6`, `Q ~ Unif{2, 5}`): `Q` is
supported on `{2, …, 5}` and symmetric (`P(Q = q) = P(Q = 7 - q)`), yet `γ = 15 / 16 < 1`,
`kNeighbRandUpdate 6 pQ` fails convexity on `[0, 1 / 2]`, and `kNeighbRandUpdate 6 pQ` is not of
majority type for any parameters. -/
theorem not_isMajorityType_kNeighbRandUpdate_six_two_five :
    let pQ := unifPairPMF 2 5 (by decide)
    pQ.support ⊆ Set.Icc 2 (6 - 1) ∧
      (∀ q ∈ Set.Icc 2 (6 - 1), pQ q = pQ (6 + 1 - q)) ∧
      kNeighbRandSlope 6 pQ = 15 / 16 ∧
      ¬ ConvexOn ℝ (Set.Icc 0 (1 / 2)) (kNeighbRandUpdate 6 pQ) ∧
      ¬ IsMajorityType (kNeighbRandUpdate 6 pQ) := by
  let pQ := unifPairPMF 2 5 (by decide)
  have hsupp : pQ.support ⊆ Set.Icc 2 (6 - 1) := by
    rw [support_unifPairPMF]; rintro q (rfl | rfl) <;> simp
  have hsymm : ∀ q ∈ Set.Icc 2 (6 - 1), pQ q = pQ (6 + 1 - q) := by
    intro q ⟨hq2, hq5⟩
    have hcases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [pQ, unifPairPMF_apply]
  have hslope : kNeighbRandSlope 6 pQ = 15 / 16 := by
    rw [kNeighbRandSlope, show Finset.Icc 2 (6 - 1) = {2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_pair (by decide : (4 : ℕ) ≠ 5), pQ, toReal_unifPairPMF_apply]
    norm_num [Nat.choose]
  have hpoly : ∀ x : ℝ, kNeighbRandUpdate 6 pQ x =
      (1 / 2 : ℝ) * (1 - (1 - x) ^ 6 - 6 * x * (1 - x) ^ 5 + 6 * x ^ 5 * (1 - x) + x ^ 6) := by
    intro x
    rw [kNeighbRandUpdate, show Finset.Icc 2 (6 - 1) = {2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_pair (by decide : (4 : ℕ) ≠ 5), pQ, toReal_unifPairPMF_apply]
    norm_num
    have hb5 : binomUpperTail 6 5 x = 6 * x ^ 5 * (1 - x) + x ^ 6 := by
      rw [binomUpperTail, show Finset.Icc 5 6 = {5, 6} by decide, Finset.sum_pair (by decide)]
      norm_num [Nat.choose]
    have hb2 : binomUpperTail 6 2 x = 1 - (1 - x) ^ 6 - 6 * x * (1 - x) ^ 5 := by
      have h := one_sub_binomUpperTail_one_sub (k := 6) (q := 5) (by decide) x
      have hb5' : binomUpperTail 6 5 (1 - x) = 6 * (1 - x) ^ 5 * x + (1 - x) ^ 6 := by
        rw [binomUpperTail, show Finset.Icc 5 6 = {5, 6} by decide, Finset.sum_pair (by decide)]
        norm_num [Nat.choose]
      rw [show 6 + 1 - 5 = 2 by decide, hb5'] at h
      linarith
    rw [hb2, hb5]; ring
  have hnot_conv : ¬ ConvexOn ℝ (Set.Icc 0 (1 / 2)) (kNeighbRandUpdate 6 pQ) := by
    intro hconv
    have hineq := hconv.2 (show (1 / 4 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hpoly] at hineq
    norm_num at hineq
  refine ⟨hsupp, hsymm, hslope, hnot_conv, fun hmaj ↦ ?_⟩
  obtain ⟨_, _, _, hf⟩ := isMajorityType_iff.mp hmaj
  exact hnot_conv hf.convexOn

end Papers.arxiv_2605_19131
