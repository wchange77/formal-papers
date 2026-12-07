module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Arvinte, Jonathan I. Tamir,
   "Wideband and Entropy-Aware Deep Soft Bit Quantization", arXiv:2110.09541 (v1),
   https://arxiv.org/abs/2110.09541. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Field

/-!
# Soft Entropy Estimation and Asymptotic Convergence

This module formalizes the differentiable soft entropy estimator used for entropy-aware deep
soft-bit quantization in Arvinte and Tamir (`arXiv:2110.09541v1`, Section III.C) together with
its inverse-temperature annealing schedule (Section IV.A).

## Main Definitions

- `Papers.arxiv_2110_09541.softAssignment`: Softmax allocation of a latent scalar `z` across
  codebook entries `Q : Fin M → ℝ` at inverse temperature `τ`.
- `Papers.arxiv_2110_09541.discreteEntropy`: Discrete Shannon entropy `-∑ i, p i * log (p i)`
  in nats of a probability mass function on `Fin M`.
- `Papers.arxiv_2110_09541.empiricalFrequency`: Empirical codebook frequency obtained by
  counting hard nearest-neighbor assignments `iStar : Fin N → Fin M` over `N` samples.
- `Papers.arxiv_2110_09541.softEntropy`: Empirical cross-entropy surrogate
  `-(1 / N) * ∑ i, ∑ j, softAssignment Q τ (z j) i * log (p i)`.
- `Papers.arxiv_2110_09541.annealingTemp`: Exponential inverse-temperature schedule
  `t ↦ 40 * 1.001 ^ t`.

## Main Results

- `Papers.arxiv_2110_09541.tendsto_softAssignment_atTop`: When `z` has a unique nearest
  codebook entry `iStar`, `softAssignment Q τ z i` converges to `1` for `i = iStar` and `0`
  otherwise as `τ → +∞`.
- `Papers.arxiv_2110_09541.tendsto_softEntropy_atTop`: When each sample `z j` has a unique
  nearest codebook entry `iStar j` and `p = empiricalFrequency iStar`, `softEntropy Q p τ z`
  converges to `discreteEntropy p` as `τ → +∞`.
- `Papers.arxiv_2110_09541.tendsto_softEntropy_annealed`: Along the exponential annealing
  schedule `annealingTemp`, the soft entropy converges to `discreteEntropy p` as `t → ∞`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_09541

open Filter Finset Topology

/-! ### Soft Codebook Assignment -/

/-- Softmax allocation of a scalar `z` to the `i`-th entry of a quantization codebook `Q` at
inverse temperature `τ`. -/
def softAssignment {M : ℕ} (Q : Fin M → ℝ) (τ z : ℝ) (i : Fin M) : ℝ :=
  Real.exp (-τ * (z - Q i) ^ 2) / ∑ m : Fin M, Real.exp (-τ * (z - Q m) ^ 2)

/-- Unfolding lemma for `softAssignment`. -/
theorem softAssignment_def {M : ℕ} (Q : Fin M → ℝ) (τ z : ℝ) (i : Fin M) :
    softAssignment Q τ z i =
      Real.exp (-τ * (z - Q i) ^ 2) / ∑ m : Fin M, Real.exp (-τ * (z - Q m) ^ 2) :=
  rfl

/-- For any nonempty codebook (`0 < M`), every soft assignment weight is strictly positive. -/
theorem softAssignment_pos {M : ℕ} (Q : Fin M → ℝ) (τ z : ℝ) (i : Fin M) (hM : 0 < M) :
    0 < softAssignment Q τ z i := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rw [softAssignment_def]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun m _ ↦ Real.exp_pos _) hne)

/-- Every soft assignment weight is nonnegative. -/
theorem softAssignment_nonneg {M : ℕ} (Q : Fin M → ℝ) (τ z : ℝ) (i : Fin M) :
    0 ≤ softAssignment Q τ z i := by
  rw [softAssignment_def]
  exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun m _ ↦ Real.exp_nonneg _)

/-- For any nonempty codebook (`0 < M`), the soft assignment weights sum to `1`. -/
theorem sum_softAssignment_eq_one {M : ℕ} (Q : Fin M → ℝ) (τ z : ℝ) (hM : 0 < M) :
    ∑ i : Fin M, softAssignment Q τ z i = 1 := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hden : ∑ m : Fin M, Real.exp (-τ * (z - Q m) ^ 2) ≠ 0 :=
    (Finset.sum_pos (fun m _ ↦ Real.exp_pos _) hne).ne'
  simp_rw [softAssignment_def]
  rw [← Finset.sum_div, div_self hden]

/-- Every soft assignment weight is at most `1`. -/
theorem softAssignment_le_one {M : ℕ} (Q : Fin M → ℝ) (τ z : ℝ) (i : Fin M) :
    softAssignment Q τ z i ≤ 1 := by
  calc
    softAssignment Q τ z i ≤ ∑ m : Fin M, softAssignment Q τ z m :=
      Finset.single_le_sum (fun m _ ↦ softAssignment_nonneg Q τ z m) (Finset.mem_univ i)
    _ = 1 := sum_softAssignment_eq_one Q τ z (Fin.pos i)

private lemma tendsto_finset_sum {M : ℕ} {l : Filter ℝ} (s : Finset (Fin M))
    {f : Fin M → ℝ → ℝ} {a : Fin M → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_exp_neg_mul_diff_sq {M : ℕ} (Q : Fin M → ℝ) (z : ℝ) (iStar m : Fin M)
    (hUnique : ∀ j ≠ iStar, (z - Q iStar) ^ 2 < (z - Q j) ^ 2) :
    Tendsto (fun τ ↦ Real.exp (-τ * ((z - Q m) ^ 2 - (z - Q iStar) ^ 2))) atTop
      (nhds (if m = iStar then 1 else 0)) := by
  by_cases hm : m = iStar
  · subst hm
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hdiff : 0 < (z - Q m) ^ 2 - (z - Q iStar) ^ 2 := sub_pos.mpr (hUnique m hm)
    have hneg : -((z - Q m) ^ 2 - (z - Q iStar) ^ 2) < 0 := neg_lt_zero.mpr hdiff
    have hlin : Tendsto (fun τ ↦ -τ * ((z - Q m) ^ 2 - (z - Q iStar) ^ 2)) atTop atBot := by
      have hmul : Tendsto (fun τ ↦ -((z - Q m) ^ 2 - (z - Q iStar) ^ 2) * τ) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg hneg).mpr tendsto_id
      refine hmul.congr fun τ ↦ ?_
      ring
    exact Real.tendsto_exp_atBot.comp hlin

/-- As the inverse temperature `τ → +∞`, the soft assignment weights concentrate on the unique
nearest codebook entry `iStar`, converging to `1` at `iStar` and `0` elsewhere. -/
theorem tendsto_softAssignment_atTop {M : ℕ} (Q : Fin M → ℝ) (z : ℝ) (iStar i : Fin M)
    (hUnique : ∀ j ≠ iStar, (z - Q iStar) ^ 2 < (z - Q j) ^ 2) :
    Tendsto (fun τ ↦ softAssignment Q τ z i) atTop (nhds (if i = iStar then 1 else 0)) := by
  have hrewrite :
      (fun τ ↦ softAssignment Q τ z i) =
        fun τ ↦
          Real.exp (-τ * ((z - Q i) ^ 2 - (z - Q iStar) ^ 2)) /
            ∑ m : Fin M, Real.exp (-τ * ((z - Q m) ^ 2 - (z - Q iStar) ^ 2)) := by
    ext τ
    rw [softAssignment_def]
    have hfactor : ∀ m : Fin M,
        Real.exp (-τ * (z - Q m) ^ 2) =
          Real.exp (-τ * (z - Q iStar) ^ 2) *
            Real.exp (-τ * ((z - Q m) ^ 2 - (z - Q iStar) ^ 2)) := by
      intro m
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfactor i]
    have hsum_eq :
        ∑ m : Fin M, Real.exp (-τ * (z - Q m) ^ 2) =
          ∑ m : Fin M,
            Real.exp (-τ * (z - Q iStar) ^ 2) *
              Real.exp (-τ * ((z - Q m) ^ 2 - (z - Q iStar) ^ 2)) :=
      Finset.sum_congr rfl fun m _ ↦ hfactor m
    rw [hsum_eq, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  rw [hrewrite]
  have hnum := tendsto_exp_neg_mul_diff_sq Q z iStar i hUnique
  have hden :
      Tendsto (fun τ ↦ ∑ m : Fin M, Real.exp (-τ * ((z - Q m) ^ 2 - (z - Q iStar) ^ 2))) atTop
        (nhds 1) := by
    have hsum := tendsto_finset_sum Finset.univ fun m _ ↦
      tendsto_exp_neg_mul_diff_sq Q z iStar m hUnique
    simpa [Finset.sum_ite_eq'] using hsum
  have hdiv :
      Tendsto
        (fun τ ↦
          Real.exp (-τ * ((z - Q i) ^ 2 - (z - Q iStar) ^ 2)) /
            ∑ m : Fin M, Real.exp (-τ * ((z - Q m) ^ 2 - (z - Q iStar) ^ 2)))
        atTop (nhds ((if i = iStar then 1 else 0) / 1)) :=
    hnum.div hden one_ne_zero
  simpa only [div_one] using hdiv

/-! ### Discrete Shannon Entropy -/

/-- Discrete Shannon entropy (in nats) of a probability vector `p` over `Fin M`. -/
def discreteEntropy {M : ℕ} (p : Fin M → ℝ) : ℝ :=
  -∑ i : Fin M, p i * Real.log (p i)

/-- Unfolding lemma for `discreteEntropy`. -/
theorem discreteEntropy_def {M : ℕ} (p : Fin M → ℝ) :
    discreteEntropy p = -∑ i : Fin M, p i * Real.log (p i) :=
  rfl

/-- The discrete Shannon entropy of any probability vector on `Fin M` is nonnegative. -/
theorem discreteEntropy_nonneg {M : ℕ} {p : Fin M → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin M, p i = 1) :
    0 ≤ discreteEntropy p := by
  rw [discreteEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hp_le : p i ≤ 1 := by
    calc
      p i ≤ ∑ m : Fin M, p m :=
        Finset.single_le_sum (fun m _ ↦ hp_nonneg m) (Finset.mem_univ i)
      _ = 1 := hp_sum
  exact mul_nonpos_of_nonneg_of_nonpos (hp_nonneg i) (Real.log_nonpos (hp_nonneg i) hp_le)

/-! ### Empirical Codebook Frequencies -/

/-- Empirical probability of codebook index `i` under hard assignments `iStar : Fin N → Fin M`. -/
def empiricalFrequency {M N : ℕ} (iStar : Fin N → Fin M) (i : Fin M) : ℝ :=
  ((Finset.univ.filter (fun j : Fin N ↦ iStar j = i)).card : ℝ) / (N : ℝ)

/-- Unfolding lemma for `empiricalFrequency`. -/
theorem empiricalFrequency_def {M N : ℕ} (iStar : Fin N → Fin M) (i : Fin M) :
    empiricalFrequency iStar i =
      ((Finset.univ.filter (fun j : Fin N ↦ iStar j = i)).card : ℝ) / (N : ℝ) :=
  rfl

/-- Every empirical codebook frequency is nonnegative. -/
theorem empiricalFrequency_nonneg {M N : ℕ} (iStar : Fin N → Fin M) (i : Fin M) :
    0 ≤ empiricalFrequency iStar i := by
  rw [empiricalFrequency_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every empirical codebook frequency is at most `1`. -/
theorem empiricalFrequency_le_one {M N : ℕ} (iStar : Fin N → Fin M) (i : Fin M) :
    empiricalFrequency iStar i ≤ 1 := by
  rw [empiricalFrequency_def]
  have hcard : (Finset.univ.filter (fun j : Fin N ↦ iStar j = i)).card ≤ N := by
    calc
      (Finset.univ.filter (fun j : Fin N ↦ iStar j = i)).card ≤
          (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := Finset.card_fin N
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

/-- For any positive sample count `0 < N`, the empirical codebook frequencies sum to `1`. -/
theorem sum_empiricalFrequency_eq_one {M N : ℕ} (iStar : Fin N → Fin M) (hN : 0 < N) :
    ∑ i : Fin M, empiricalFrequency iStar i = 1 := by
  simp_rw [empiricalFrequency_def]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hfib :
      ∑ i : Fin M, (Finset.univ.filter (fun j : Fin N ↦ iStar j = i)).card =
        (Finset.univ : Finset (Fin N)).card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise fun j _ ↦ Finset.mem_univ (iStar j)
  rw [hfib, Finset.card_fin, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-! ### Soft Entropy Estimator and Asymptotic Convergence -/

/-- Differentiable `τ`-soft entropy estimate over `N` samples `z : Fin N → ℝ` with codebook `Q`
and codebook probability estimates `p`. -/
def softEntropy {M N : ℕ} (Q : Fin M → ℝ) (p : Fin M → ℝ) (τ : ℝ) (z : Fin N → ℝ) : ℝ :=
  -(1 / (N : ℝ)) * ∑ i : Fin M, ∑ j : Fin N, softAssignment Q τ (z j) i * Real.log (p i)

/-- Unfolding lemma for `softEntropy`. -/
theorem softEntropy_def {M N : ℕ} (Q : Fin M → ℝ) (p : Fin M → ℝ) (τ : ℝ) (z : Fin N → ℝ) :
    softEntropy Q p τ z =
      -(1 / (N : ℝ)) * ∑ i : Fin M, ∑ j : Fin N, softAssignment Q τ (z j) i * Real.log (p i) :=
  rfl

/-- Whenever `p` takes values in `[0, 1]`, the soft entropy estimator is nonnegative. -/
theorem softEntropy_nonneg {M N : ℕ} (Q : Fin M → ℝ) (p : Fin M → ℝ) (τ : ℝ) (z : Fin N → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_le_one : ∀ i, p i ≤ 1) :
    0 ≤ softEntropy Q p τ z := by
  rw [softEntropy_def]
  have hsum_nonpos :
      ∑ i : Fin M, ∑ j : Fin N, softAssignment Q τ (z j) i * Real.log (p i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos
      (softAssignment_nonneg Q τ (z j) i) (Real.log_nonpos (hp_nonneg i) (hp_le_one i))
  have hcoeff : -(1 / (N : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact mul_nonneg_of_nonpos_of_nonpos hcoeff hsum_nonpos

/-- As `τ → +∞`, if each sample `z j` has a unique nearest codebook entry `iStar j` and `p` is
the empirical codebook frequency vector `empiricalFrequency iStar`, then `softEntropy Q p τ z`
converges to the discrete Shannon entropy `discreteEntropy p`. -/
theorem tendsto_softEntropy_atTop {M N : ℕ} (Q : Fin M → ℝ) (p : Fin M → ℝ)
    (z : Fin N → ℝ) (iStar : Fin N → Fin M) (hN : 0 < N)
    (hUnique : ∀ j, ∀ i ≠ iStar j, (z j - Q (iStar j)) ^ 2 < (z j - Q i) ^ 2)
    (hp : p = empiricalFrequency iStar) :
    Tendsto (fun τ ↦ softEntropy Q p τ z) atTop (nhds (discreteEntropy p)) := by
  subst hp
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ i : Fin M, ∀ j : Fin N,
      Tendsto (fun τ ↦ softAssignment Q τ (z j) i * Real.log (empiricalFrequency iStar i))
        atTop (nhds ((if i = iStar j then 1 else 0) * Real.log (empiricalFrequency iStar i))) :=
    fun i j ↦ (tendsto_softAssignment_atTop Q (z j) (iStar j) i (hUnique j)).mul_const _
  have hsum :
      Tendsto
        (fun τ ↦ -(1 / (N : ℝ)) *
          ∑ i : Fin M, ∑ j : Fin N,
            softAssignment Q τ (z j) i * Real.log (empiricalFrequency iStar i))
        atTop
        (nhds (-(1 / (N : ℝ)) *
          ∑ i : Fin M, ∑ j : Fin N,
            (if i = iStar j then 1 else 0) * Real.log (empiricalFrequency iStar i))) :=
    (tendsto_finset_sum Finset.univ fun i _ ↦
      tendsto_finset_sum Finset.univ fun j _ ↦ hterm i j).const_mul _
  have hlim :
      -(1 / (N : ℝ)) *
        ∑ i : Fin M, ∑ j : Fin N,
          (if i = iStar j then 1 else 0) * Real.log (empiricalFrequency iStar i) =
      discreteEntropy (empiricalFrequency iStar) := by
    rw [discreteEntropy_def]
    have hinner : ∀ i : Fin M,
        ∑ j : Fin N, (if i = iStar j then (1 : ℝ) else 0) * Real.log (empiricalFrequency iStar i) =
          (empiricalFrequency iStar i * (N : ℝ)) * Real.log (empiricalFrequency iStar i) := by
      intro i
      rw [← Finset.sum_mul]
      congr 1
      have hcount :
          ∑ j : Fin N, (if i = iStar j then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun j : Fin N ↦ iStar j = i)).card : ℝ) := by
        simp [eq_comm, Finset.sum_boole]
      rw [hcount, empiricalFrequency_def, div_mul_cancel₀ _ hN_ne]
    simp_rw [hinner]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hN_ne]
  simp_rw [softEntropy_def]
  exact hlim ▸ hsum

/-! ### Inverse-Temperature Annealing Schedule -/

/-- Exponential inverse-temperature annealing schedule `τ_t = 40 * 1.001 ^ t` across training
epochs `t : ℕ`. -/
def annealingTemp (t : ℕ) : ℝ :=
  40 * (1.001 : ℝ) ^ t

/-- Unfolding lemma for `annealingTemp`. -/
theorem annealingTemp_def (t : ℕ) :
    annealingTemp t = 40 * (1.001 : ℝ) ^ t :=
  rfl

/-- At epoch `0`, the annealing inverse temperature equals `40`. -/
theorem annealingTemp_zero : annealingTemp 0 = 40 := by
  simp [annealingTemp_def]

/-- The annealing inverse temperature is strictly positive at every epoch `t`. -/
theorem annealingTemp_pos (t : ℕ) : 0 < annealingTemp t := by
  rw [annealingTemp_def]
  positivity

/-- The annealing inverse-temperature schedule is strictly increasing in the epoch index `t`. -/
theorem strictMono_annealingTemp : StrictMono annealingTemp := by
  intro a b hab
  simp only [annealingTemp_def]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hab) (by norm_num)

/-- As the training epoch `t → ∞`, the annealing inverse temperature diverges to `+∞`. -/
theorem tendsto_annealingTemp_atTop : Tendsto annealingTemp atTop atTop := by
  have h : Tendsto (fun t : ℕ ↦ 40 * (1.001 : ℝ) ^ t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 1.001)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 40)
  exact h

/-- Along the exponential inverse-temperature annealing schedule `annealingTemp`, the soft
entropy estimator converges to the discrete Shannon entropy as `t → ∞`. -/
theorem tendsto_softEntropy_annealed {M N : ℕ} (Q : Fin M → ℝ) (z : Fin N → ℝ)
    (iStar : Fin N → Fin M) (hN : 0 < N)
    (hUnique : ∀ j, ∀ i ≠ iStar j, (z j - Q (iStar j)) ^ 2 < (z j - Q i) ^ 2) :
    Tendsto (fun t ↦ softEntropy Q (empiricalFrequency iStar) (annealingTemp t) z)
      atTop (nhds (discreteEntropy (empiricalFrequency iStar))) :=
  (tendsto_softEntropy_atTop Q (empiricalFrequency iStar) z iStar hN hUnique rfl).comp
    tendsto_annealingTemp_atTop

end Papers.arxiv_2110_09541

end
