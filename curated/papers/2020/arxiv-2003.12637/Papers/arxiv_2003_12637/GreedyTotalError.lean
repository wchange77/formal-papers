module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfaun Noorani, Yagiz Savas, Alec Koppel,
   John Baras, Ufuk Topcu, Brian M. Sadler, "Collaborative Beamforming Under Localization
   Errors: A Discrete Optimization Approach", arXiv:2003.12637 (v2),
   https://arxiv.org/abs/2003.12637. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12637.Defs
public import Papers.arxiv_2003_12637.GainMoments

import Mathlib.Data.Finset.Sort

/-!
# Monotonicity, Greedy Total-Error Optimality, and Two-Agent Sufficiency

This module formalizes the subset-selection monotonicity results (Proposition 4), Algorithm 1
greedy optimality for total effective error variance, the repaired Proposition 5
fixed-cardinality equivalence, and the two-agent sufficiency criterion (Theorem 1, Condition (C1))
from Section V of `arXiv:2003.12637v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_12637.expectedGainClosedForm_mono`,
  `Papers.arxiv_2003_12637.integral_nominalBeamformingGain_mono`,
  `Papers.arxiv_2003_12637.varianceGainClosedForm_mono`,
  `Papers.arxiv_2003_12637.expectedGainClosedForm_antitone_errors`,
  `Papers.arxiv_2003_12637.expectedGainClosedForm_strictAntitone_errors`:
  monotonicity of expected gain (Proposition 4) and variance under set inclusion (both closed-form
  and measure-theoretic in the 3D Gaussian model), and antitonicity of expected gain under
  coordinatewise error increases.
- `Papers.arxiv_2003_12637.greedySelect_mem_chainPrefix`,
  `Papers.arxiv_2003_12637.greedySelect_feasible`,
  `Papers.arxiv_2003_12637.greedySelect_card_minimal`,
  `Papers.arxiv_2003_12637.greedySelect_isOptimalTotalErrorSelection`:
  prefix-chain representation, feasibility, minimality, and global optimality of Algorithm 1 for
  the minimum total effective error variance problem (Equations (11a)–(11b)).
- `Papers.arxiv_2003_12637.totalEffectiveError_argmin_iff_expectedGainClosedForm_argmax`,
  `Papers.arxiv_2003_12637.totalEffectiveError_argmin_iff_expectedGainClosedForm_argmax_card_zero`,
  `Papers.arxiv_2003_12637.expectedGainClosedForm_argmax_ne_totalEffectiveError_argmin_card_one`:
  repaired Proposition 5 fixed-cardinality equivalence for $K = 0$ and $2 \le K \le N$, and
  explicit counterexample at $K = 1$.
- `Papers.arxiv_2003_12637.isOptimalGainSelection_of_two_feasible`,
  `Papers.arxiv_2003_12637.greedySelect_isOptimalGainSelection_of_two_feasible`,
  `Papers.arxiv_2003_12637.greedySelect_isOptimalStochasticSelection_of_two_feasible`:
  global variance optimality (closed-form and stochastic Problem 1 in the 3D Gaussian model)
  whenever the two smallest-error agents already meet $\Gamma$ (Theorem 1, Condition (C1)).

## Source correspondence

- `main_results_conf.tex` (Section V, Proposition 4): `expectedGainClosedForm_mono` and
  `integral_nominalBeamformingGain_mono`.
- `main_results_conf.tex` (Section V-A, Algorithm 1, Equations (11a)–(11b)):
  `greedySelect_mem_chainPrefix`, `greedySelect_feasible`, `greedySelect_card_minimal`,
  `greedySelect_isOptimalTotalErrorSelection`.
- `main_results_conf.tex` (Section V-A, Proposition 5) and `appendices.tex` (Proof of
  Proposition 5): repaired for $2 \le K \le N$ and counterexample at $K = 1$.
- `main_results_conf.tex` (Section V-A, Theorem 1, Condition (C1)): two-agent feasibility
  sufficiency.

## Formalization Notes

Proposition 5 in `main_results_conf.tex:39-44` (`arXiv:2003.12637v2`) omits the cardinality lower
bound $K \ge 2$ and fails at $K = 1$; `totalEffectiveError_argmin_iff_expectedGainClosedForm_argmax`
formalizes the repaired equivalence for $2 \le K$ alongside the explicit counterexample
`expectedGainClosedForm_argmax_ne_totalEffectiveError_argmin_card_one`. See `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2003_12637

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-! ### 1. Monotonicity and Error-Antitonicity of Expected Gain and Variance -/

/-- Algebraic square-root factorization $\sqrt{e^{-a} e^{-b}} = e^{-a/2} e^{-b/2}$. -/
theorem sqrt_exp_neg_mul {a b : ℝ} :
    √(Real.exp (-a) * Real.exp (-b)) = Real.exp (-a / 2) * Real.exp (-b / 2) := by
  have ha : Real.exp (-a) = Real.exp (-a / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hb : Real.exp (-b) = Real.exp (-b / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [ha, hb, ← mul_pow, Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]

private lemma sum_sum_erase_eq_equiv {ι : Type*} [DecidableEq ι] {K : ℕ}
    {S : Finset ι} (τ : Fin K ≃ S) (f : ι → ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) =
      ∑ p : Fin K, ∑ q ∈ Finset.univ.erase p, f (τ p).1 (τ q).1 := by
  rw [← Finset.sum_coe_sort S, ← Fintype.sum_equiv τ
    (fun p : Fin K ↦ ∑ j ∈ S.erase (τ p).1, f (τ p).1 j)
    (fun x : S ↦ ∑ j ∈ S.erase x.1, f x.1 j) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine (Finset.sum_bij (fun q _ ↦ (τ q).1) ?_ ?_ ?_ ?_).symm
  · intro q hq
    rw [Finset.mem_erase] at hq ⊢
    exact ⟨fun h ↦ hq.1 (τ.injective (Subtype.ext h)), (τ q).2⟩
  · intro q₁ _ q₂ _ h
    exact τ.injective (Subtype.ext h)
  · intro j hj
    rw [Finset.mem_erase] at hj
    refine ⟨τ.symm ⟨j, hj.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro h
      apply hj.1
      have h' := congrArg (fun x : Fin K ↦ (τ x).1) h
      simpa using h'
    · simp
  · intro _ _; rfl

private lemma sum_sum_erase_sum_erase_eq_equiv {ι : Type*} [DecidableEq ι] {K : ℕ}
    {S : Finset ι} (τ : Fin K ≃ S) (f : ι → ι → ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f i j k) =
      ∑ p : Fin K, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
        f (τ p).1 (τ q).1 (τ r).1 := by
  rw [sum_sum_erase_eq_equiv τ]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  refine (Finset.sum_bij (fun r _ ↦ (τ r).1) ?_ ?_ ?_ ?_).symm
  · intro r hr
    rw [Finset.mem_erase, Finset.mem_erase] at hr ⊢
    exact ⟨fun h ↦ hr.1 (τ.injective (Subtype.ext h)),
      ⟨fun h ↦ hr.2.1 (τ.injective (Subtype.ext h)), (τ r).2⟩⟩
  · intro r₁ _ r₂ _ h
    exact τ.injective (Subtype.ext h)
  · intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    refine ⟨τ.symm ⟨k, hk.2.2⟩,
      Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, ?_⟩
    · intro h
      exact hk.1 (by simpa using congrArg (fun x : Fin K ↦ (τ x).1) h)
    · intro h
      exact hk.2.1 (by simpa using congrArg (fun x : Fin K ↦ (τ x).1) h)
    · simp
  · intro _ _; rfl

/-- Symmetry identity swapping ordered off-diagonal summation indices over `S`. -/
theorem sum_sum_erase_symm {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i := by
  have hrew (g : ι → ι → ℝ) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, g i j) =
        ∑ i ∈ S, ∑ j ∈ S, if j = i then 0 else g i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.filter_ne' S i, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i <;> simp [hij]
  rw [hrew f, hrew (fun i j ↦ f j i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : j = i
  · simp [hij]
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- Monotonicity of `expectedGainClosedForm` under subset inclusion (Proposition 4). -/
theorem expectedGainClosedForm_mono {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {S S' : Finset ι} (hSS' : S ⊆ S') :
    expectedGainClosedForm γ S ≤ expectedGainClosedForm γ S' := by
  rw [expectedGainClosedForm_def, expectedGainClosedForm_def]
  refine add_le_add (Nat.cast_le.mpr (Finset.card_le_card hSS')) ?_
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hSS' fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hSS')
    fun _ _ _ ↦ Real.sqrt_nonneg _

/-- Measure-theoretic Proposition 4: in the 3D Gaussian localization model, the expected nominal
beamforming gain $\mathbb{E}[\overline{G}(S)]$ is monotone under subset inclusion
$S \subseteq S'$. -/
theorem integral_nominalBeamformingGain_mono {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ) {S S' : Finset ι}
    (hSS' : S ⊆ S')
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    ∫ ω, nominalBeamformingGain S (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P ≤
      ∫ ω, nominalBeamformingGain S' (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P := by
  classical
  rw [integral_nominalBeamformingGain_eq η S hr hind hcov hrc hlam,
    integral_nominalBeamformingGain_eq η S' hr hind hcov hrc hlam]
  exact expectedGainClosedForm_mono _ hSS'

/-- Monotonicity of `varianceGainClosedForm` under subset inclusion. -/
theorem varianceGainClosedForm_mono {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {S S' : Finset ι} (hSS' : S ⊆ S') :
    varianceGainClosedForm γ S ≤ varianceGainClosedForm γ S' := by
  rw [varianceGainClosedForm_def, varianceGainClosedForm_def]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hSS' fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hSS')
      fun _ _ _ ↦ sq_nonneg _
  · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hSS' fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hSS') fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase j (Finset.erase_subset_erase i hSS'))
      fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

/-- Increasing coordinatewise effective errors decreases `expectedGainClosedForm`. -/
theorem expectedGainClosedForm_antitone_errors {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    [DecidableEq ι₂] {K : ℕ} {γ₁ : ι₁ → ℝ} {γ₂ : ι₂ → ℝ} {S₁ : Finset ι₁}
    {S₂ : Finset ι₂} (τ₁ : Fin K ≃ S₁) (τ₂ : Fin K ≃ S₂)
    (hγ : ∀ r : Fin K, γ₁ (τ₁ r) ≤ γ₂ (τ₂ r)) :
    expectedGainClosedForm γ₂ S₂ ≤ expectedGainClosedForm γ₁ S₁ := by
  have hcard₁ : S₁.card = K := by simpa using Fintype.card_congr τ₁.symm
  have hcard₂ : S₂.card = K := by simpa using Fintype.card_congr τ₂.symm
  rw [expectedGainClosedForm_def, expectedGainClosedForm_def, hcard₁, hcard₂,
    sum_sum_erase_eq_equiv τ₁, sum_sum_erase_eq_equiv τ₂]
  refine add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_)
  exact Real.sqrt_le_sqrt (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hγ p)))
    (Real.exp_le_exp.mpr (neg_le_neg (hγ q))) (Real.exp_nonneg _) (Real.exp_nonneg _))

/-- Strictly increasing at least one coordinatewise error strictly decreases
`expectedGainClosedForm` when $K \ge 2$. -/
theorem expectedGainClosedForm_strictAntitone_errors {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    [DecidableEq ι₂] {K : ℕ} (hK : 2 ≤ K) {γ₁ : ι₁ → ℝ} {γ₂ : ι₂ → ℝ}
    {S₁ : Finset ι₁} {S₂ : Finset ι₂} (τ₁ : Fin K ≃ S₁) (τ₂ : Fin K ≃ S₂)
    (hγ : ∀ r : Fin K, γ₁ (τ₁ r) ≤ γ₂ (τ₂ r))
    (hstrict : ∃ r : Fin K, γ₁ (τ₁ r) < γ₂ (τ₂ r)) :
    expectedGainClosedForm γ₂ S₂ < expectedGainClosedForm γ₁ S₁ := by
  have hcard₁ : S₁.card = K := by simpa using Fintype.card_congr τ₁.symm
  have hcard₂ : S₂.card = K := by simpa using Fintype.card_congr τ₂.symm
  rw [expectedGainClosedForm_def, expectedGainClosedForm_def, hcard₁, hcard₂,
    sum_sum_erase_eq_equiv τ₁, sum_sum_erase_eq_equiv τ₂]
  refine add_lt_add_of_le_of_lt le_rfl ?_
  rcases hstrict with ⟨r₀, hr₀⟩
  let q₀ : Fin K := ⟨(r₀.val + 1) % K, Nat.mod_lt _ (by omega)⟩
  have hq₀ : q₀ ≠ r₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [q₀] at hv
    have hrlt : r₀.val < K := r₀.isLt
    by_cases h1 : r₀.val + 1 < K
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hKeq : r₀.val + 1 = K := by omega
      rw [hKeq, Nat.mod_self] at hv; omega
  refine Finset.sum_lt_sum (fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_)
    ⟨r₀, Finset.mem_univ r₀, Finset.sum_lt_sum (fun q _ ↦ ?_)
      ⟨q₀, Finset.mem_erase.mpr ⟨hq₀, Finset.mem_univ q₀⟩, ?_⟩⟩
  · exact Real.sqrt_le_sqrt (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hγ p)))
      (Real.exp_le_exp.mpr (neg_le_neg (hγ q))) (Real.exp_nonneg _) (Real.exp_nonneg _))
  · exact Real.sqrt_le_sqrt (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hγ r₀)))
      (Real.exp_le_exp.mpr (neg_le_neg (hγ q))) (Real.exp_nonneg _) (Real.exp_nonneg _))
  · refine Real.sqrt_lt_sqrt (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) ?_
    have hmul1 :
        Real.exp (-γ₂ (τ₂ r₀)) * Real.exp (-γ₂ (τ₂ q₀)) <
          Real.exp (-γ₁ (τ₁ r₀)) * Real.exp (-γ₂ (τ₂ q₀)) :=
      mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg hr₀)) (Real.exp_pos _)
    have hmul2 :
        Real.exp (-γ₁ (τ₁ r₀)) * Real.exp (-γ₂ (τ₂ q₀)) ≤
          Real.exp (-γ₁ (τ₁ r₀)) * Real.exp (-γ₁ (τ₁ q₀)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hγ q₀))) (Real.exp_pos _).le
    exact hmul1.trans_le hmul2

/-- Equivalence invariance of `varianceGainClosedForm` when errors match coordinatewise along
bijections $\tau_1 : \mathrm{Fin}\,K \simeq S_1$ and $\tau_2 : \mathrm{Fin}\,K \simeq S_2$. -/
theorem varianceGainClosedForm_congr_equiv {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    [DecidableEq ι₂] {K : ℕ} {γ₁ : ι₁ → ℝ} {γ₂ : ι₂ → ℝ} {S₁ : Finset ι₁}
    {S₂ : Finset ι₂} (τ₁ : Fin K ≃ S₁) (τ₂ : Fin K ≃ S₂)
    (hγ : ∀ r : Fin K, γ₁ (τ₁ r) = γ₂ (τ₂ r)) :
    varianceGainClosedForm γ₁ S₁ = varianceGainClosedForm γ₂ S₂ := by
  rw [varianceGainClosedForm_def, varianceGainClosedForm_def,
    sum_sum_erase_eq_equiv τ₁, sum_sum_erase_eq_equiv τ₂,
    sum_sum_erase_sum_erase_eq_equiv τ₁, sum_sum_erase_sum_erase_eq_equiv τ₂]
  refine congrArg₂ (· + 2 * ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hγ p, hγ q]
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hγ p, hγ q, hγ r]

/-! ### 2. Algorithm 1: Greedy Prefix Selection and Total-Error Optimality -/

private lemma greedyPrefixFrom_spec {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    ∀ m ≤ N,
      ∃ k : Fin (N + 1),
        N - m ≤ k.val ∧
        greedyPrefixFrom σ γ Γ m = chainPrefix σ k ∧
        (∀ j : Fin (N + 1), N - m ≤ j.val → j.val < k.val →
          expectedGainClosedForm γ (chainPrefix σ j) < Γ) ∧
        (Γ ≤ expectedGainClosedForm γ (chainPrefix σ k) ∨ k = Fin.last N) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨Fin.last N, by simp, greedyPrefixFrom_zero σ γ Γ, ?_, Or.inr rfl⟩
    intro j hj1 hj2
    rw [Fin.val_last] at hj2
    omega
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    let k₀ : Fin (N + 1) := ⟨N - (m + 1), by omega⟩
    have hstep :
        greedyPrefixFrom σ γ Γ (m + 1) =
          if Γ ≤ expectedGainClosedForm γ (chainPrefix σ k₀) then chainPrefix σ k₀
          else greedyPrefixFrom σ γ Γ m := by
      rw [greedyPrefixFrom_succ]
      have hk_lt : N - (m + 1) < N + 1 := by omega
      simp only [k₀, hk_lt, ↓reduceDIte]
    rw [hstep]
    by_cases hfeas : Γ ≤ expectedGainClosedForm γ (chainPrefix σ k₀)
    · refine ⟨k₀, le_rfl, by simp [hfeas], ?_, Or.inl hfeas⟩
      intro j hj1 hj2
      dsimp [k₀] at hj2
      omega
    · rcases ih hm' with ⟨k, hkm, hEq, hmin, hlast⟩
      refine ⟨k, by omega, by simpa [hfeas] using hEq, ?_, hlast⟩
      intro j hj1 hj2
      by_cases hj_eq : j.val = N - (m + 1)
      · rw [show j = k₀ from Fin.ext hj_eq]
        exact lt_of_not_ge hfeas
      · exact hmin j (by omega) hj2

/-- `greedySelect σ γ Γ` is a prefix `chainPrefix σ k` for some $k \in \{0, \dots, N\}$. -/
theorem greedySelect_mem_chainPrefix {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    ∃ k : Fin (N + 1), greedySelect σ γ Γ = chainPrefix σ k := by
  rcases greedyPrefixFrom_spec σ γ Γ N le_rfl with ⟨k, _, hEq, _, _⟩
  exact ⟨k, (greedySelect_def σ γ Γ).trans hEq⟩

/-- Whenever the grand coalition is feasible, `greedySelect σ γ Γ` satisfies the expected
beamforming gain constraint $\mathbb{E}[\overline{G}(S)] \ge \Gamma$. -/
theorem greedySelect_feasible {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) {Γ : ℝ}
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ) :
    Γ ≤ expectedGainClosedForm γ (greedySelect σ γ Γ) := by
  rcases greedyPrefixFrom_spec σ γ Γ N le_rfl with ⟨k, _, hEq, _, hlast⟩
  rw [greedySelect_def, hEq]
  rcases hlast with h | rfl
  · exact h
  · simpa [chainPrefix_last σ] using hfeas

/-- Every strict prefix shorter than `greedySelect σ γ Γ` violates the threshold $\Gamma$. -/
theorem greedySelect_card_minimal {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) {k : Fin (N + 1)}
    (hk : k.val < (greedySelect σ γ Γ).card) :
    expectedGainClosedForm γ (chainPrefix σ k) < Γ := by
  rcases greedyPrefixFrom_spec σ γ Γ N le_rfl with ⟨k_star, _, hEq, hmin, _⟩
  rw [greedySelect_def, hEq, card_chainPrefix] at hk
  exact hmin k (by omega) hk

/-- Characterization of `greedySelect σ γ Γ` as the unique minimal feasible prefix. -/
theorem greedySelect_eq_chainPrefix_of_minimal {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) {Γ : ℝ} {k₀ : Fin (N + 1)}
    (hk₀ : Γ ≤ expectedGainClosedForm γ (chainPrefix σ k₀))
    (hstrict : ∀ j : Fin (N + 1), j.val < k₀.val →
      expectedGainClosedForm γ (chainPrefix σ j) < Γ) :
    greedySelect σ γ Γ = chainPrefix σ k₀ := by
  have hfeas_last : Γ ≤ expectedGainClosedForm γ (chainPrefix σ (Fin.last N)) :=
    hk₀.trans (expectedGainClosedForm_mono γ (chainPrefix_mono σ (Fin.le_last k₀)))
  rcases greedyPrefixFrom_spec σ γ Γ N le_rfl with ⟨k, _, hEq, hmin, hlast⟩
  have hgreedy_feas : Γ ≤ expectedGainClosedForm γ (chainPrefix σ k) := by
    rcases hlast with h | rfl
    · exact h
    · exact hfeas_last
  have hk_eq : k = k₀ := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hstrict k hlt).not_ge hgreedy_feas
    · exact (hmin k₀ (by omega) hgt).not_ge hk₀
  rw [greedySelect_def, hEq, hk_eq]

/-- Any strictly monotone map $f : \mathrm{Fin}\,k \to \mathrm{Fin}\,N$ satisfies
$r \le f(r)$ for all $r \in \mathrm{Fin}\,k$. -/
theorem fin_val_le_of_strictMono {k N : ℕ} {f : Fin k → Fin N}
    (hf : StrictMono f) (r : Fin k) : r.val ≤ (f r).val := by
  cases k with
  | zero => exact Fin.elim0 r
  | succ m =>
    induction r using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (f i.castSucc).val < (f i.succ).val := hf Fin.castSucc_lt_succ
      rw [Fin.val_succ, Fin.val_castSucc] at *
      omega

/-- Canonical equivalence between $\mathrm{Fin}\,k$ and the $k$-prefix `chainPrefix σ k`. -/
noncomputable def chainPrefixEquiv {N : ℕ} {ι : Type*} (σ : Fin N ≃ ι)
    (k : Fin (N + 1)) : Fin k.val ≃ chainPrefix σ k where
  toFun r := ⟨σ ⟨r.val, by omega⟩, mem_chainPrefix_iff.mpr (by simp [r.isLt])⟩
  invFun x := ⟨(σ.symm x.1).val, mem_chainPrefix_iff.mp x.2⟩
  left_inv r := Fin.ext (by simp)
  right_inv x := Subtype.ext (by simp)

/-- Value of `chainPrefixEquiv σ k r` in $\iota$. -/
@[simp]
theorem chainPrefixEquiv_val {N : ℕ} {ι : Type*} (σ : Fin N ≃ ι)
    (k : Fin (N + 1)) (r : Fin k.val) :
    (chainPrefixEquiv σ k r).1 = σ ⟨r.val, by omega⟩ := by
  rfl

/-- Order embedding $\mathrm{Fin}\,|S| \hookrightarrow_o \mathrm{Fin}\,N$ enumerating the
$\sigma$-indices of $S$ in increasing order. -/
noncomputable def orderedSubsetEmb {N : ℕ} {ι : Type*} (σ : Fin N ≃ ι)
    (S : Finset ι) : Fin S.card ↪o Fin N :=
  let A : Finset (Fin N) := S.map σ.symm.toEmbedding
  A.orderEmbOfFin (Finset.card_map _)

/-- Increasing equivalence $\mathrm{Fin}\,|S| \simeq S$ induced by the ordering $\sigma$. -/
noncomputable def orderedSubsetEquiv {N : ℕ} {ι : Type*} (σ : Fin N ≃ ι)
    (S : Finset ι) : Fin S.card ≃ S := by
  classical
  let f := orderedSubsetEmb σ S
  have hf_mem (r : Fin S.card) : σ (f r) ∈ S := by
    have hmem : f r ∈ S.map σ.symm.toEmbedding :=
      Finset.orderEmbOfFin_mem (S.map σ.symm.toEmbedding) (Finset.card_map _) r
    rcases Finset.mem_map.mp hmem with ⟨y, hy, hyEq⟩
    dsimp at hyEq
    have : σ (f r) = y := by rw [← hyEq, σ.apply_symm_apply]
    rwa [this]
  let g : Fin S.card → S := fun r ↦ ⟨σ (f r), hf_mem r⟩
  have hg_inj : Function.Injective g := fun r₁ r₂ h ↦
    f.injective (σ.injective (congrArg Subtype.val h))
  exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩)

/-- Value of `orderedSubsetEquiv σ S r` in $\iota$. -/
@[simp]
theorem orderedSubsetEquiv_val {N : ℕ} {ι : Type*} (σ : Fin N ≃ ι) (S : Finset ι)
    (r : Fin S.card) :
    (orderedSubsetEquiv σ S r).1 = σ (orderedSubsetEmb σ S r) := by
  rfl

/-- Coordinatewise index dominance between `chainPrefixEquiv` and `orderedSubsetEquiv`. -/
theorem chainPrefixEquiv_le_orderedSubsetEquiv {N : ℕ} {ι : Type*} (σ : Fin N ≃ ι)
    (S : Finset ι) (hk : S.card < N + 1) (r : Fin S.card) :
    σ.symm (chainPrefixEquiv σ ⟨S.card, hk⟩ r).1 ≤
      σ.symm (orderedSubsetEquiv σ S r).1 := by
  rw [chainPrefixEquiv_val, orderedSubsetEquiv_val, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact Fin.le_def.mpr (fin_val_le_of_strictMono (orderedSubsetEmb σ S).strictMono r)

/-- Replacing any subset $S$ by the prefix of the same cardinality does not decrease
`expectedGainClosedForm` along a nondecreasing enumeration $\sigma$. -/
theorem expectedGainClosedForm_le_chainPrefix {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) {γ : ι → ℝ} (hmono : Monotone (γ ∘ σ)) (S : Finset ι) :
    ∃ hk : S.card < N + 1,
      expectedGainClosedForm γ S ≤
        expectedGainClosedForm γ (chainPrefix σ ⟨S.card, hk⟩) := by
  have : Fintype ι := Fintype.ofEquiv (Fin N) σ
  have hk : S.card < N + 1 := by
    have h1 : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    have h2 : Fintype.card ι = N := (Fintype.card_congr σ.symm).trans (Fintype.card_fin N)
    omega
  refine ⟨hk, expectedGainClosedForm_antitone_errors (chainPrefixEquiv σ ⟨S.card, hk⟩)
    (orderedSubsetEquiv σ S) fun r ↦ ?_⟩
  simpa [Function.comp_apply] using hmono (chainPrefixEquiv_le_orderedSubsetEquiv σ S hk r)

/-- Algorithm 1 (`greedySelect`) returns a globally optimal solution to the minimum total
effective error problem whenever `γ ≥ 0`, `σ` sorts `γ` nondecreasingly, and `Finset.univ` is
feasible. -/
theorem greedySelect_isOptimalTotalErrorSelection {N : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Fin N ≃ ι) {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    (hmono : Monotone (γ ∘ σ)) {Γ : ℝ}
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ) :
    IsOptimalTotalErrorSelection γ Γ (greedySelect σ γ Γ) := by
  rw [isOptimalTotalErrorSelection_iff]
  refine ⟨greedySelect_feasible σ γ hfeas, fun S hS ↦ ?_⟩
  rcases greedySelect_mem_chainPrefix σ γ Γ with ⟨k_star, hG⟩
  rw [hG]
  have hcard_le : k_star.val ≤ S.card := by
    by_contra hlt
    have hlt' : S.card < (greedySelect σ γ Γ).card := by
      rw [hG, card_chainPrefix]; omega
    rcases expectedGainClosedForm_le_chainPrefix σ hmono S with ⟨hk, hgain⟩
    linarith [greedySelect_card_minimal σ γ Γ (k := ⟨S.card, hk⟩) hlt']
  have hkS : S.card < N + 1 := by
    have h1 : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    have h2 : Fintype.card ι = N := (Fintype.card_congr σ.symm).trans (Fintype.card_fin N)
    omega
  let τ₁ := chainPrefixEquiv σ k_star
  let τ₂ := orderedSubsetEquiv σ S
  let f₂ : Fin k_star.val ↪ S :=
    ⟨fun r ↦ τ₂ ⟨r.val, r.isLt.trans_le hcard_le⟩, fun r₁ r₂ h ↦ Fin.ext (by
      have := Fin.ext_iff.mp (τ₂.injective h)
      simpa using this)⟩
  rw [totalEffectiveError_def, totalEffectiveError_def,
    ← Finset.sum_coe_sort (chainPrefix σ k_star), ← Equiv.sum_comp τ₁]
  have hsum_le :
      (∑ r : Fin k_star.val, γ (τ₁ r).1) ≤ ∑ r : Fin k_star.val, γ (f₂ r).1 := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h1 : σ.symm (τ₁ r).1 ≤ σ.symm (f₂ r).1 := by
      have hr_lt : r.val < S.card := r.isLt.trans_le hcard_le
      have hord := chainPrefixEquiv_le_orderedSubsetEquiv σ S hkS ⟨r.val, hr_lt⟩
      have hleft : (σ.symm (τ₁ r).1).val = r.val := by
        dsimp [τ₁]; rw [chainPrefixEquiv_val, Equiv.symm_apply_apply]
      have hleft' :
          (σ.symm (chainPrefixEquiv σ ⟨S.card, hkS⟩ ⟨r.val, hr_lt⟩).1).val = r.val := by
        rw [chainPrefixEquiv_val, Equiv.symm_apply_apply]
      have hright : f₂ r = τ₂ ⟨r.val, hr_lt⟩ := rfl
      rw [Fin.le_def, hleft, hright]
      exact hleft'.symm.trans_le (Fin.le_def.mp hord)
    simpa [Function.comp_apply] using hmono h1
  refine hsum_le.trans ?_
  rw [← Finset.sum_coe_sort S, ← Finset.sum_map (Finset.univ : Finset (Fin k_star.val)) f₂
    (fun x : S ↦ γ x.1)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hγ x.1

/-! ### 3. Proposition 5: Equivalence for $2 \le K$ and $K = 1$ Counterexample -/

private lemma sum_eq_sum_inter_add_sum_sdiff {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (γ : ι → ℝ) :
    (∑ x ∈ S, γ x) = (∑ x ∈ S ∩ T, γ x) + ∑ x ∈ S \ T, γ x := by
  have hs := Finset.sum_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S) (f := γ)
  rw [Finset.sdiff_inter_self_left] at hs
  linarith

private lemma totalEffectiveError_argmin_iff_forall_le {ι : Type*}
    (γ : ι → ℝ) {K : ℕ} {S : Finset ι} (hS : S.card = K) :
    (∀ T : Finset ι, T.card = K → totalEffectiveError γ S ≤ totalEffectiveError γ T) ↔
      ∀ x ∈ S, ∀ y ∉ S, γ x ≤ γ y := by
  classical
  constructor
  · intro hmin x hx y hy
    let T : Finset ι := insert y (S.erase x)
    have hTcard : T.card = K := by
      have hy' : y ∉ S.erase x := fun h ↦ hy (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hx]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hle := hmin T hTcard
    rw [totalEffectiveError_def, totalEffectiveError_def] at hle
    have hTsum : ∑ z ∈ T, γ z = γ y + ∑ z ∈ S.erase x, γ z :=
      Finset.sum_insert fun h ↦ hy (Finset.mem_of_mem_erase h)
    have hSsum : ∑ z ∈ S, γ z = γ x + ∑ z ∈ S.erase x, γ z :=
      (Finset.add_sum_erase S γ hx).symm
    linarith
  · intro hle T hT
    rw [totalEffectiveError_def, totalEffectiveError_def]
    have hcardEq : (S \ T).card = (T \ S).card := by
      have h1 : (S ∩ T).card + (S \ T).card = S.card := Finset.card_inter_add_card_sdiff S T
      have h2 : (T ∩ S).card + (T \ S).card = T.card := Finset.card_inter_add_card_sdiff T S
      rw [Finset.inter_comm T S] at h2
      omega
    let φ : ↥(S \ T) ≃ ↥(T \ S) := Fintype.equivOfCardEq (by simpa using hcardEq)
    rw [sum_eq_sum_inter_add_sum_sdiff S T γ, sum_eq_sum_inter_add_sum_sdiff T S γ,
      Finset.inter_comm T S]
    refine add_le_add le_rfl ?_
    rw [← Finset.sum_coe_sort (S \ T), ← Finset.sum_coe_sort (T \ S),
      ← Fintype.sum_equiv φ (fun x : ↥(S \ T) ↦ γ (φ x).1) (fun y : ↥(T \ S) ↦ γ y.1)
        (fun _ ↦ rfl)]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    exact hle x.1 (Finset.mem_sdiff.mp x.2).1 (φ x).1 (Finset.mem_sdiff.mp (φ x).2).2

/-- Repaired Proposition 5: for $2 \le K$, minimizing `totalEffectiveError` over cardinality-$K$
subsets is equivalent to maximizing `expectedGainClosedForm` over cardinality-$K$ subsets. -/
theorem totalEffectiveError_argmin_iff_expectedGainClosedForm_argmax
    {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) {K : ℕ} (hK : 2 ≤ K)
    {S : Finset ι} (hS : S.card = K) :
    (∀ T : Finset ι, T.card = K → totalEffectiveError γ S ≤ totalEffectiveError γ T) ↔
      (∀ T : Finset ι, T.card = K →
        expectedGainClosedForm γ T ≤ expectedGainClosedForm γ S) := by
  rw [totalEffectiveError_argmin_iff_forall_le γ hS]
  constructor
  · intro hle T hT
    have hcardEq : (S \ T).card = (T \ S).card := by
      have h1 : (S ∩ T).card + (S \ T).card = S.card := Finset.card_inter_add_card_sdiff S T
      have h2 : (T ∩ S).card + (T \ S).card = T.card := Finset.card_inter_add_card_sdiff T S
      rw [Finset.inter_comm T S] at h2
      omega
    let φ : ↥(S \ T) ≃ ↥(T \ S) := Fintype.equivOfCardEq (by simpa using hcardEq)
    let f : S → T := fun z ↦
      if hz : z.1 ∈ T then ⟨z.1, hz⟩
      else ⟨(φ ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩).1,
        (Finset.mem_sdiff.mp (φ ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩).2).1⟩
    have hf_inj : Function.Injective f := by
      intro z₁ z₂ h
      dsimp [f] at h
      by_cases h1 : z₁.1 ∈ T <;> by_cases h2 : z₂.1 ∈ T
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h
        exact Subtype.ext h
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h
        have hmem : (φ ⟨z₂.1, Finset.mem_sdiff.mpr ⟨z₂.2, h2⟩⟩).1 ∉ S :=
          (Finset.mem_sdiff.mp (φ ⟨z₂.1, Finset.mem_sdiff.mpr ⟨z₂.2, h2⟩⟩).2).2
        exact absurd (h ▸ z₁.2) hmem
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h
        have hmem : (φ ⟨z₁.1, Finset.mem_sdiff.mpr ⟨z₁.2, h1⟩⟩).1 ∉ S :=
          (Finset.mem_sdiff.mp (φ ⟨z₁.1, Finset.mem_sdiff.mpr ⟨z₁.2, h1⟩⟩).2).2
        exact absurd (h.symm ▸ z₂.2) hmem
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h
        exact Subtype.ext (congrArg (fun x : ↥(S \ T) ↦ x.1) (φ.injective (Subtype.ext h)))
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hS, hT]⟩
    let τ₁ : Fin K ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
    let τ₂ : Fin K ≃ T := τ₁.trans (Equiv.ofBijective f hf_bij)
    refine expectedGainClosedForm_antitone_errors τ₁ τ₂ fun r ↦ ?_
    dsimp [τ₂, f]
    by_cases hr : (τ₁ r).1 ∈ T
    · simp [hr]
    · simp only [hr, ↓reduceDIte]
      exact hle (τ₁ r).1 (τ₁ r).2 _ (Finset.mem_sdiff.mp (φ _).2).2
  · intro hmax x hx y hy
    by_contra hlt
    have hlt' : γ y < γ x := lt_of_not_ge hlt
    let T : Finset ι := insert y (S.erase x)
    have hTcard : T.card = K := by
      have hy' : y ∉ S.erase x := fun h ↦ hy (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hx]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    let f : S → T := fun z ↦
      if hz : z.1 = x then ⟨y, Finset.mem_insert_self _ _⟩
      else ⟨z.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz, z.2⟩)⟩
    have hf_inj : Function.Injective f := by
      intro z₁ z₂ h
      dsimp [f] at h
      by_cases h1 : z₁.1 = x <;> by_cases h2 : z₂.1 = x
      · exact Subtype.ext (h1.trans h2.symm)
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h
        exact absurd (h ▸ z₂.2) hy
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h
        exact absurd (h.symm ▸ z₁.2) hy
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h
        exact Subtype.ext h
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hS, hTcard]⟩
    let τ₁ : Fin K ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
    let τ₂ : Fin K ≃ T := τ₁.trans (Equiv.ofBijective f hf_bij)
    have hgain : expectedGainClosedForm γ S < expectedGainClosedForm γ T := by
      refine expectedGainClosedForm_strictAntitone_errors hK τ₂ τ₁ (fun r ↦ ?_)
        ⟨τ₁.symm ⟨x, hx⟩, ?_⟩
      · dsimp [τ₂, f]
        by_cases hr : (τ₁ r).1 = x
        · simp [hr, hlt'.le]
        · simp [hr]
      · dsimp [τ₂, f]
        simp [hlt']
    exact hgain.not_ge (hmax T hTcard)

/-- Trivial $K = 0$ case of Proposition 5: when $|S| = 0$, every cardinality-$0$ subset equals
$\emptyset$, so both optimality conditions hold vacuously. -/
theorem totalEffectiveError_argmin_iff_expectedGainClosedForm_argmax_card_zero
    {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) {S : Finset ι} (hS : S.card = 0) :
    (∀ T : Finset ι, T.card = 0 → totalEffectiveError γ S ≤ totalEffectiveError γ T) ↔
      (∀ T : Finset ι, T.card = 0 →
        expectedGainClosedForm γ T ≤ expectedGainClosedForm γ S) := by
  rw [Finset.card_eq_zero.mp hS]
  constructor
  · intro _ T hT
    rw [Finset.card_eq_zero.mp hT]
  · intro _ T hT
    rw [Finset.card_eq_zero.mp hT]

/-- Literal $K = 1$ counterexample to Proposition 5: for $N = 2$ and $\gamma(i) = i$, $\{1\}$
maximizes `expectedGainClosedForm` among singletons (value $1$) yet fails to minimize
`totalEffectiveError` ($1 > 0$). -/
theorem expectedGainClosedForm_argmax_ne_totalEffectiveError_argmin_card_one :
    let γ : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    (∀ i, 0 ≤ γ i) ∧
    ({1} : Finset (Fin 2)).card = 1 ∧
    (∀ T : Finset (Fin 2), T.card = 1 →
      expectedGainClosedForm γ T ≤ expectedGainClosedForm γ {1}) ∧
    ¬ (∀ T : Finset (Fin 2), T.card = 1 →
      totalEffectiveError γ {1} ≤ totalEffectiveError γ T) := by
  intro γ
  refine ⟨fun i ↦ Nat.cast_nonneg i.val, Finset.card_singleton 1, ?_, ?_⟩
  · intro T hT
    rcases Finset.card_eq_one.mp hT with ⟨a, rfl⟩
    rw [expectedGainClosedForm_singleton, expectedGainClosedForm_singleton]
  · intro hmin
    have h0 := hmin {0} (Finset.card_singleton 0)
    rw [totalEffectiveError_singleton, totalEffectiveError_singleton] at h0
    dsimp [γ] at h0
    norm_num at h0

/-! ### 4. Theorem 1 (Bullet 1): Two-Agent Feasibility Sufficiency -/

private lemma varianceGainClosedForm_pair {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {a b : ι} (hab : a ≠ b) :
    varianceGainClosedForm γ {a, b} =
      2 * (1 - Real.exp (-(γ a + γ b))) ^ 2 := by
  rw [varianceGainClosedForm_def]
  have ha_erase : ({a, b} : Finset ι).erase a = {b} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr hab)
  have hb_erase : ({a, b} : Finset ι).erase b = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)
  have h1 :
      (∑ i ∈ ({a, b} : Finset ι), ∑ j ∈ ({a, b} : Finset ι).erase i,
        (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) =
      2 * (1 - Real.exp (-(γ a + γ b))) ^ 2 := by
    rw [Finset.sum_pair hab, ha_erase, hb_erase, Finset.sum_singleton, Finset.sum_singleton]
    have ha : Real.exp (-γ a) * Real.exp (-γ b) = Real.exp (-(γ a + γ b)) := by
      rw [← Real.exp_add]; ring_nf
    have hb : Real.exp (-γ b) * Real.exp (-γ a) = Real.exp (-(γ a + γ b)) := by
      rw [← Real.exp_add]; ring_nf
    rw [ha, hb]; ring
  have h2 :
      (∑ i ∈ ({a, b} : Finset ι), ∑ j ∈ ({a, b} : Finset ι).erase i,
        ∑ k ∈ (({a, b} : Finset ι).erase i).erase j,
          (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) = 0 := by
    rw [Finset.sum_pair hab, ha_erase, hb_erase, Finset.sum_singleton, Finset.sum_singleton,
      Finset.erase_singleton, Finset.erase_singleton, Finset.sum_empty, Finset.sum_empty]
    ring
  rw [h1, h2]; ring

/-- Whenever every agent in $S$ has zero effective error, `varianceGainClosedForm γ S = 0`. -/
theorem varianceGainClosedForm_eq_zero_of_forall_eq_zero {ι : Type*} [DecidableEq ι]
    (γ : ι → ℝ) {S : Finset ι} (hzero : ∀ x ∈ S, γ x = 0) :
    varianceGainClosedForm γ S = 0 := by
  rw [varianceGainClosedForm_def]
  have h1 :
      (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero i hi, hzero j (Finset.mem_of_mem_erase hj)]; simp
  have h2 :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
        (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by rw [hzero i hi]; simp
  rw [h1, h2]; ring

/-- Theorem 1 (bullet 1): when the two smallest-error agents already satisfy the gain threshold
$\mathbb{E}[\overline{G}(\{\sigma(0), \sigma(1)\})] \ge \Gamma$, any minimum total-error
solution is a global solution to Problem 1. -/
theorem isOptimalGainSelection_of_two_feasible {N : ℕ} {ι : Type*}
    [DecidableEq ι] (hN : 2 ≤ N) (σ : Fin N ≃ ι) {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hmono : Monotone (γ ∘ σ)) {Γ : ℝ}
    (hΓ : Γ ≤ expectedGainClosedForm γ ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩}))
    {S' : Finset ι} (hopt : IsOptimalTotalErrorSelection γ Γ S') :
    IsOptimalGainSelection γ Γ S' := by
  rw [isOptimalTotalErrorSelection_iff] at hopt
  rw [isOptimalGainSelection_iff]
  refine ⟨hopt.1, fun S hS ↦ ?_⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let P₂ : Finset ι := {σ i₀, σ i₁}
  have hi₀₁ : σ i₀ ≠ σ i₁ := fun h ↦ by
    have hv := congrArg Fin.val (σ.injective h)
    dsimp [i₀, i₁] at hv
    omega
  have hmin_le : ∀ x : ι, γ (σ i₀) ≤ γ x := fun x ↦ by
    have h0 : i₀ ≤ σ.symm x := Fin.le_def.mpr (Nat.zero_le _)
    simpa [Function.comp_apply, i₀] using hmono h0
  by_cases hcard1 : S'.card ≤ 1
  · have hvar0 : varianceGainClosedForm γ S' = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, varianceGainClosedForm_empty]
      · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
        exact varianceGainClosedForm_singleton γ x
    rw [hvar0]
    exact varianceGainClosedForm_nonneg γ S
  · by_cases hcard2 : S'.card = 2
    · rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, rfl⟩
      by_cases hS1 : S.card ≤ 1
      · have htot0 : totalEffectiveError γ {x, y} ≤ 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS1 with h0 | h1
          · rw [Finset.card_eq_zero.mp h0, expectedGainClosedForm_empty] at hS
            have := hopt.2 ∅ (by simpa [expectedGainClosedForm_empty] using hS)
            simpa [totalEffectiveError_empty] using this
          · rcases Finset.card_eq_one.mp h1 with ⟨z, rfl⟩
            rw [expectedGainClosedForm_singleton] at hS
            have hfeas0 : Γ ≤ expectedGainClosedForm γ {σ i₀} := by
              simpa [expectedGainClosedForm_singleton] using hS
            have hle := hopt.2 {σ i₀} hfeas0
            rw [totalEffectiveError_def, totalEffectiveError_def, Finset.sum_pair hxy,
              Finset.sum_singleton] at hle
            have hx0 : γ (σ i₀) ≤ γ x := hmin_le x
            have hy0 : γ (σ i₀) ≤ γ y := hmin_le y
            have hnn := hγ (σ i₀)
            rw [totalEffectiveError_def, Finset.sum_pair hxy]
            linarith
        have hxy0 : ∀ w ∈ ({x, y} : Finset ι), γ w = 0 := fun w hw ↦ by
          rw [totalEffectiveError_def] at htot0
          exact le_antisymm
            ((Finset.single_le_sum (fun z _ ↦ hγ z) hw).trans htot0) (hγ w)
        rw [varianceGainClosedForm_eq_zero_of_forall_eq_zero γ hxy0]
        exact varianceGainClosedForm_nonneg γ S
      · have hS2 : 1 < S.card := by omega
        rcases Finset.one_lt_card.mp hS2 with ⟨a, ha, b, hb, hab⟩
        have hsub : ({a, b} : Finset ι) ⊆ S := Finset.insert_subset_iff.mpr
          ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
        have hP2_le_ab :
            totalEffectiveError γ P₂ ≤ totalEffectiveError γ {a, b} := by
          dsimp [P₂]
          rw [totalEffectiveError_def, totalEffectiveError_def, Finset.sum_pair hi₀₁,
            Finset.sum_pair hab]
          have hne : σ.symm a ≠ σ.symm b := fun h ↦ hab (σ.symm.injective h)
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have h1 : i₁ ≤ σ.symm b := by
              have hlt' : (σ.symm a).val < (σ.symm b).val := hlt
              exact Fin.le_def.mpr (by dsimp [i₁]; omega)
            have ha' : γ (σ i₀) ≤ γ a := hmin_le a
            have hb' : γ (σ i₁) ≤ γ b := by simpa [Function.comp_apply] using hmono h1
            linarith
          · have h1 : i₁ ≤ σ.symm a := by
              have hlt' : (σ.symm b).val < (σ.symm a).val := hlt
              exact Fin.le_def.mpr (by dsimp [i₁]; omega)
            have hb' : γ (σ i₀) ≤ γ b := hmin_le b
            have ha' : γ (σ i₁) ≤ γ a := by simpa [Function.comp_apply] using hmono h1
            linarith
        have hxy_le_P2 :
            totalEffectiveError γ {x, y} ≤ totalEffectiveError γ P₂ := hopt.2 P₂ hΓ
        have hsum_le : γ x + γ y ≤ γ a + γ b := by
          have htr := hxy_le_P2.trans hP2_le_ab
          rwa [totalEffectiveError_def, totalEffectiveError_def, Finset.sum_pair hxy,
            Finset.sum_pair hab] at htr
        have hsum_nn : 0 ≤ γ x + γ y := add_nonneg (hγ x) (hγ y)
        have hexp : Real.exp (-(γ a + γ b)) ≤ Real.exp (-(γ x + γ y)) :=
          Real.exp_le_exp.mpr (neg_le_neg hsum_le)
        have hexp1 : Real.exp (-(γ x + γ y)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum_nn)
        have hsq :
            (1 - Real.exp (-(γ x + γ y))) ^ 2 ≤ (1 - Real.exp (-(γ a + γ b))) ^ 2 := by
          nlinarith
        calc
          varianceGainClosedForm γ {x, y}
            = 2 * (1 - Real.exp (-(γ x + γ y))) ^ 2 := varianceGainClosedForm_pair γ hxy
          _ ≤ 2 * (1 - Real.exp (-(γ a + γ b))) ^ 2 := by linarith
          _ = varianceGainClosedForm γ {a, b} := (varianceGainClosedForm_pair γ hab).symm
          _ ≤ varianceGainClosedForm γ S := varianceGainClosedForm_mono γ hsub
    · have hS3 : 3 ≤ S'.card := by omega
      let f := orderedSubsetEmb σ S'
      let τ₂ := orderedSubsetEquiv σ S'
      let r₀ : Fin S'.card := ⟨0, by omega⟩
      let r₁ : Fin S'.card := ⟨1, by omega⟩
      let rlast : Fin S'.card := ⟨S'.card - 1, by omega⟩
      have hr01 : r₀ < r₁ := Fin.lt_def.mpr (by simp [r₀, r₁])
      have hr1last : r₁ < rlast := Fin.lt_def.mpr (by dsimp [r₁, rlast]; omega)
      have hf01 : f r₀ < f r₁ := f.strictMono hr01
      have hf1last : f r₁ < f rlast := f.strictMono hr1last
      have hsub3 : ({(τ₂ r₀).1, (τ₂ r₁).1, (τ₂ rlast).1} : Finset ι) ⊆ S' := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (τ₂ r₀).2
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact (τ₂ r₁).2
          · rw [Finset.mem_singleton.mp hw]
            exact (τ₂ rlast).2
      have hne01 : (τ₂ r₀).1 ≠ (τ₂ r₁).1 := fun h ↦ hr01.ne (τ₂.injective (Subtype.ext h))
      have hne0last : (τ₂ r₀).1 ≠ (τ₂ rlast).1 :=
        fun h ↦ (hr01.trans hr1last).ne (τ₂.injective (Subtype.ext h))
      have hne1last : (τ₂ r₁).1 ≠ (τ₂ rlast).1 :=
        fun h ↦ hr1last.ne (τ₂.injective (Subtype.ext h))
      have hsum3 :
          γ (τ₂ r₀).1 + γ (τ₂ r₁).1 + γ (τ₂ rlast).1 ≤ totalEffectiveError γ S' := by
        rw [totalEffectiveError_def]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun w _ _ ↦ hγ w
        have hnot1 : (τ₂ r₁).1 ∉ ({(τ₂ rlast).1} : Finset ι) :=
          Finset.notMem_singleton.mpr hne1last
        have hnot0 : (τ₂ r₀).1 ∉ ({(τ₂ r₁).1, (τ₂ rlast).1} : Finset ι) := by
          simp [hne01, hne0last]
        rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton] at hle
        linarith
      have hP2_le : totalEffectiveError γ S' ≤ γ (σ i₀) + γ (σ i₁) := by
        have htr := hopt.2 P₂ hΓ
        dsimp [P₂] at htr
        rw [totalEffectiveError_def γ {σ i₀, σ i₁}, Finset.sum_pair hi₀₁] at htr
        exact htr
      have hge0 : γ (σ i₀) ≤ γ (τ₂ r₀).1 := hmin_le _
      have hge1 : γ (σ i₁) ≤ γ (τ₂ r₁).1 := by
        have h1 : i₁ ≤ f r₁ := by
          have hlt' : (f r₀).val < (f r₁).val := hf01
          exact Fin.le_def.mpr (by dsimp [i₁]; omega)
        simpa [τ₂, orderedSubsetEquiv_val, f, Function.comp_apply] using hmono h1
      have hlast0 : γ (τ₂ rlast).1 = 0 := by
        have hnn := hγ (τ₂ rlast).1
        linarith
      have hall0 : ∀ w ∈ S', γ w = 0 := fun w hw ↦ by
        let r := τ₂.symm ⟨w, hw⟩
        have hwEq : w = (τ₂ r).1 := by simp [r]
        have hle_last : r ≤ rlast := Fin.le_def.mpr (by dsimp [rlast]; have := r.isLt; omega)
        have hmono_r : γ (τ₂ r).1 ≤ γ (τ₂ rlast).1 := by
          simpa [τ₂, orderedSubsetEquiv_val, f, Function.comp_apply] using
            hmono (f.monotone hle_last)
        rw [hwEq]
        exact le_antisymm (hmono_r.trans_eq hlast0) (hγ _)
      rw [varianceGainClosedForm_eq_zero_of_forall_eq_zero γ hall0]
      exact varianceGainClosedForm_nonneg γ S

/-- Corollary: under the two-agent feasibility condition, Algorithm 1 (`greedySelect`) solves
Problem 1. -/
theorem greedySelect_isOptimalGainSelection_of_two_feasible {N : ℕ} {ι : Type*}
    [DecidableEq ι] (hN : 2 ≤ N) (σ : Fin N ≃ ι) {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hmono : Monotone (γ ∘ σ)) {Γ : ℝ}
    (hΓ : Γ ≤ expectedGainClosedForm γ ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩})) :
    IsOptimalGainSelection γ Γ (greedySelect σ γ Γ) := by
  have : Fintype ι := Fintype.ofEquiv (Fin N) σ
  refine isOptimalGainSelection_of_two_feasible hN σ hγ hmono hΓ ?_
  have hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ :=
    hΓ.trans (expectedGainClosedForm_mono γ (Finset.subset_univ _))
  exact greedySelect_isOptimalTotalErrorSelection σ hγ hmono hfeas

/-- End-to-end 3D Gaussian stochastic Problem 1 optimality for Algorithm 1 (`greedySelect`) under
the Theorem 1 bullet 1 two-agent feasibility condition. -/
theorem greedySelect_isOptimalStochasticSelection_of_two_feasible {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} {ι : Type*} [DecidableEq ι]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ)
    (hN : 2 ≤ N) (σ : Fin N ≃ ι)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0)
    (hmono : Monotone ((fun i ↦ effectiveError r_c lam_c (covMat i)) ∘ σ)) {Γ : ℝ}
    (hΓ : Γ ≤ ∫ ω, nominalBeamformingGain ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩})
      (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
      (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) :
    IsOptimalStochasticSelection P (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
      (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η Γ
      (greedySelect σ (fun i ↦ effectiveError r_c lam_c (covMat i)) Γ) := by
  rw [isOptimalStochasticSelection_iff_isOptimalGainSelection hr hind hcov hrc hlam]
  rw [integral_nominalBeamformingGain_eq η _ hr hind hcov hrc hlam] at hΓ
  exact greedySelect_isOptimalGainSelection_of_two_feasible hN σ
    (fun i ↦ effectiveError_nonneg r_c lam_c (hcov i)) hmono hΓ

end Papers.arxiv_2003_12637
