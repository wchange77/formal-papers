module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Vatedka, Venkat Chandar, Aslan
   Tchamkerten, "Local Decoding in Distributed Compression", arXiv:2204.07518 (v1),
   https://arxiv.org/abs/2204.07518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07518.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Slepian–Wolf Theorem: Product Marginals and Rate-Region Converse (Section II.A, Theorem 1a)

Formalization of the product-distribution marginal identities and the finite-blocklength and
asymptotic converse part of Theorem 1 (, Section II.A) of
*Random Access in Distributed Source Coding* (`arXiv:2204.07518v1`):
- Product PMF marginals and sub-block indicator projections (`sum_pi_fst_eq_pi_marginalY`,
  `sum_pi_snd_eq_pi_marginalX`, `sum_pi_subblock_indicator`).
- Quantitative finite-blocklength Slepian–Wolf converse (`slepian_wolf_finite_block_converse`).
- Asymptotic rate-region converse (`slepian_wolf_converse`, `slepian_wolf_converse_of_rate_le`)
  showing that any sequence of distributed block codes with vanishing block error probability must
  lie in the Slepian–Wolf rate region $R_1 \ge H(X \mid Y)$, $R_2 \ge H(Y \mid X)$,
  $R_1 + R_2 \ge H(X, Y)$.
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

/-! ### Product PMF marginals and sub-block projections -/

section ProductMarginals

variable {𝒳 𝒴 α : Type*}

/-- Canonical equivalence `(Fin n → 𝒳 × 𝒴) ≃ (Fin n → 𝒳) × (Fin n → 𝒴)`. -/
def piProdEquiv (n : ℕ) (𝒳 𝒴 : Type*) :
    (Fin n → 𝒳 × 𝒴) ≃ (Fin n → 𝒳) × (Fin n → 𝒴) where
  toFun xy := (fun i ↦ (xy i).1, fun i ↦ (xy i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_pi_fst_eq_pi_marginalY [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) (n : ℕ) (y : Fin n → 𝒴) :
    (∑ x : Fin n → 𝒳, (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, marginalY_toReal_apply, Fintype.prod_sum]

lemma sum_pi_snd_eq_pi_marginalX [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (n : ℕ) (x : Fin n → 𝒳) :
    (∑ y : Fin n → 𝒴, (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, marginalX_toReal_apply, Fintype.prod_sum]

lemma sum_pi_indicator_fst [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (n : ℕ)
    (P : (Fin n → 𝒳) → Prop) [DecidablePred P] :
    (∑ xy : Fin n → 𝒳 × 𝒴,
      if P (fun i ↦ (xy i).1) then (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) =
    (∑ x : Fin n → 𝒳,
      if P x then (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal else 0) := by
  rw [← (piProdEquiv n 𝒳 𝒴).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (∑ y : Fin n → 𝒴,
      if P x then (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal else 0) =
    if P x then (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal else 0
  split_ifs with hP
  · exact sum_pi_snd_eq_pi_marginalX p n x
  · exact Finset.sum_const_zero

lemma sum_pi_indicator_snd [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (n : ℕ)
    (P : (Fin n → 𝒴) → Prop) [DecidablePred P] :
    (∑ xy : Fin n → 𝒳 × 𝒴,
      if P (fun i ↦ (xy i).2) then (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) =
    (∑ y : Fin n → 𝒴,
      if P y then (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal else 0) := by
  rw [← (piProdEquiv n 𝒳 𝒴).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change (∑ x : Fin n → 𝒳,
      if P y then (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal else 0) =
    if P y then (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal else 0
  split_ifs with hP
  · exact sum_pi_fst_eq_pi_marginalY p n y
  · exact Finset.sum_const_zero

lemma sum_pi_subblock_indicator [Fintype α] (q : PMF α) {n offset b : ℕ} (hoff : offset + b ≤ n)
    (P : (Fin b → α) → Prop) [DecidablePred P] :
    (∑ z : Fin n → α,
      if P (fun u : Fin b ↦ z ⟨offset + u.1, by omega⟩) then
        (PMF.pi (fun _ : Fin n ↦ q) z).toReal
      else 0) =
    (∑ w : Fin b → α,
      if P w then (PMF.pi (fun _ : Fin b ↦ q) w).toReal else 0) := by
  classical
  let Pred : Fin n → Prop := fun i ↦ offset ≤ i.1 ∧ i.1 < offset + b
  let eSub : Fin b ≃ {i : Fin n // Pred i} :=
    { toFun := fun u ↦
        ⟨⟨offset + u.1, by omega⟩, ⟨Nat.le_add_right offset u.1, Nat.add_lt_add_left u.2 offset⟩⟩
      invFun := fun i ↦ ⟨i.1.1 - offset, by have := i.2.1; have := i.2.2; omega⟩
      left_inv := fun u ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; have := i.2.1; omega }
  let eSplit : (Fin n → α) ≃ (Fin b → α) × ({i : Fin n // ¬ Pred i} → α) :=
    (Equiv.piEquivPiSubtypeProd Pred (fun _ ↦ α)).trans
      (Equiv.prodCongr (Equiv.piCongrLeft' (fun _ ↦ α) eSub.symm) (Equiv.refl _))
  have hextract : ∀ z : Fin n → α,
      (fun u : Fin b ↦ z ⟨offset + u.1, by omega⟩) = (eSplit z).1 := fun z ↦ by
    ext u; simp [eSplit, eSub]
  have hfactor : ∀ z : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ q) z).toReal =
        (PMF.pi (fun _ : Fin b ↦ q) (eSplit z).1).toReal *
          (PMF.pi (fun _ : {i : Fin n // ¬ Pred i} ↦ q) (eSplit z).2).toReal := fun z ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ENNReal.toReal_prod, ← Fintype.prod_subtype_mul_prod_subtype Pred (fun i ↦ (q (z i)).toReal)]
    congr 1
    rw [← hextract z]
    exact (eSub.prod_comp (fun i : {i : Fin n // Pred i} ↦ (q (z i.1)).toReal)).symm
  simp_rw [hextract, hfactor]
  rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Equiv.apply_symm_apply]
  split_ifs with hP
  · rw [← Finset.mul_sum, (PMF.pi fun _ : {i : Fin n // ¬ Pred i} ↦ q).sum_toReal_eq_one, mul_one]
  · exact Finset.sum_const_zero

end ProductMarginals

/-! ### Theorem 1(a): Finite-blocklength and asymptotic Slepian–Wolf converse -/

section SlepianWolfConverse

variable {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]

private lemma gibbs_subprob_bound {Ω : Type*} [Fintype Ω] (Q : PMF Ω) (B w : Ω → ℝ)
    (hB_nn : ∀ ω, 0 ≤ B ω) (hB_pos : ∀ ω, (Q ω).toReal ≠ 0 → 0 < B ω)
    (hw_pos : ∀ ω, 0 < w ω) (hsum : ∑ ω : Ω, B ω * w ω ≤ 1) :
    (∑ ω : Ω, (Real.negMulLog (Q ω).toReal + (Q ω).toReal * Real.log (B ω))) ≤
      ∑ ω : Ω, (Q ω).toReal * (-Real.log (w ω)) := by
  have hterm : ∀ ω : Ω,
      Real.negMulLog (Q ω).toReal + (Q ω).toReal * Real.log (B ω) ≤
        (Q ω).toReal * (-Real.log (w ω)) + (B ω * w ω - (Q ω).toReal) := fun ω ↦ by
    rcases eq_or_ne (Q ω).toReal 0 with h0 | hne
    · simp only [h0, Real.negMulLog_zero, zero_mul, add_zero, sub_zero, zero_add]
      exact mul_nonneg (hB_nn ω) (hw_pos ω).le
    · have hQ_pos : 0 < (Q ω).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hne.symm
      have hBp : 0 < B ω := hB_pos ω hne
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hBp (hw_pos ω)) hQ_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hQ_pos.le
      rw [Real.log_div (mul_pos hBp (hw_pos ω)).ne' hQ_pos.ne',
        Real.log_mul hBp.ne' (hw_pos ω).ne'] at hmul
      have hrhs : (Q ω).toReal * (B ω * w ω / (Q ω).toReal - 1) =
          B ω * w ω - (Q ω).toReal := by field_simp [hQ_pos.ne']
      rw [hrhs] at hmul
      rw [Real.negMulLog_def]
      linarith
  calc
    ∑ ω : Ω, (Real.negMulLog (Q ω).toReal + (Q ω).toReal * Real.log (B ω))
      ≤ ∑ ω : Ω, ((Q ω).toReal * (-Real.log (w ω)) + (B ω * w ω - (Q ω).toReal)) :=
        Finset.sum_le_sum fun ω _ ↦ hterm ω
    _ = (∑ ω : Ω, (Q ω).toReal * (-Real.log (w ω))) +
          ((∑ ω : Ω, B ω * w ω) - (∑ ω : Ω, (Q ω).toReal)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ ∑ ω : Ω, (Q ω).toReal * (-Real.log (w ω)) := by
        rw [Q.sum_toReal_eq_one]; linarith

private lemma sum_negMulLog_add_log_marginalY (p : PMF (𝒳 × 𝒴)) (n : ℕ) :
    (∑ xy : Fin n → 𝒳 × 𝒴,
      (Real.negMulLog (PMF.pi (fun _ : Fin n ↦ p) xy).toReal +
        (PMF.pi (fun _ : Fin n ↦ p) xy).toReal *
          Real.log (PMF.pi (fun _ : Fin n ↦ marginalY p) (fun i ↦ (xy i).2)).toReal)) =
    Real.log 2 * ((n : ℝ) * condEntropyXGivenY p) := by
  have hlog2 : Real.log (2 : ℕ) = Real.log 2 := by norm_num
  have h1 : (∑ xy : Fin n → 𝒳 × 𝒴, Real.negMulLog (PMF.pi (fun _ : Fin n ↦ p) xy).toReal) =
      Real.log 2 * ((n : ℝ) * jointEntropy p) := by
    have := pmfEntropyBase_pi_const 2 n p
    rw [pmfEntropyBase_def, hlog2, div_eq_iff (Real.log_pos one_lt_two).ne'] at this
    rw [this, jointEntropy_def]; ring
  have h2 : (∑ xy : Fin n → 𝒳 × 𝒴,
      (PMF.pi (fun _ : Fin n ↦ p) xy).toReal *
        Real.log (PMF.pi (fun _ : Fin n ↦ marginalY p) (fun i ↦ (xy i).2)).toReal) =
      -Real.log 2 * ((n : ℝ) * entropyY p) := by
    rw [← (piProdEquiv n 𝒳 𝒴).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ y : Fin n → 𝒴,
        (∑ x : Fin n → 𝒳,
          (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal *
            Real.log (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal) =
        -Real.negMulLog (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal := fun y ↦ by
      rw [← Finset.sum_mul, sum_pi_fst_eq_pi_marginalY, Real.negMulLog_def]; ring
    simp_rw [piProdEquiv, Equiv.coe_fn_symm_mk, hinner, Finset.sum_neg_distrib]
    have := pmfEntropyBase_pi_const 2 n (marginalY p)
    rw [pmfEntropyBase_def, hlog2, div_eq_iff (Real.log_pos one_lt_two).ne'] at this
    rw [this, entropyY_def]; ring
  rw [Finset.sum_add_distrib, h1, h2, condEntropyXGivenY_def]; ring

private lemma sum_negMulLog_add_log_marginalX (p : PMF (𝒳 × 𝒴)) (n : ℕ) :
    (∑ xy : Fin n → 𝒳 × 𝒴,
      (Real.negMulLog (PMF.pi (fun _ : Fin n ↦ p) xy).toReal +
        (PMF.pi (fun _ : Fin n ↦ p) xy).toReal *
          Real.log (PMF.pi (fun _ : Fin n ↦ marginalX p) (fun i ↦ (xy i).1)).toReal)) =
    Real.log 2 * ((n : ℝ) * condEntropyYGivenX p) := by
  have hlog2 : Real.log (2 : ℕ) = Real.log 2 := by norm_num
  have h1 : (∑ xy : Fin n → 𝒳 × 𝒴, Real.negMulLog (PMF.pi (fun _ : Fin n ↦ p) xy).toReal) =
      Real.log 2 * ((n : ℝ) * jointEntropy p) := by
    have := pmfEntropyBase_pi_const 2 n p
    rw [pmfEntropyBase_def, hlog2, div_eq_iff (Real.log_pos one_lt_two).ne'] at this
    rw [this, jointEntropy_def]; ring
  have h2 : (∑ xy : Fin n → 𝒳 × 𝒴,
      (PMF.pi (fun _ : Fin n ↦ p) xy).toReal *
        Real.log (PMF.pi (fun _ : Fin n ↦ marginalX p) (fun i ↦ (xy i).1)).toReal) =
      -Real.log 2 * ((n : ℝ) * entropyX p) := by
    rw [← (piProdEquiv n 𝒳 𝒴).symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin n → 𝒳,
        (∑ y : Fin n → 𝒴,
          (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal *
            Real.log (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal) =
        -Real.negMulLog (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal := fun x ↦ by
      rw [← Finset.sum_mul, sum_pi_snd_eq_pi_marginalX, Real.negMulLog_def]; ring
    simp_rw [piProdEquiv, Equiv.coe_fn_symm_mk, hinner, Finset.sum_neg_distrib]
    have := pmfEntropyBase_pi_const 2 n (marginalX p)
    rw [pmfEntropyBase_def, hlog2, div_eq_iff (Real.log_pos one_lt_two).ne'] at this
    rw [this, entropyX_def]; ring
  rw [Finset.sum_add_distrib, h1, h2, condEntropyYGivenX_def]; ring

/-- **Quantitative finite-blocklength Slepian–Wolf converse**: for any distributed block code
`C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂` of blocklength `n ≥ 1`, the source entropies
$H(X \mid Y)$, $H(Y \mid X)$, and $H(X, Y)$ are upper-bounded by the code rates plus a term
proportional to the block error probability `C.blockErrorProb p`. -/
theorem slepian_wolf_finite_block_converse (p : PMF (𝒳 × 𝒴)) {n k₁ k₂ : ℕ} (hn : 1 ≤ n)
    (C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂) :
    condEntropyXGivenY p ≤ ((k₁ : ℝ) + 1) / (n : ℝ) +
      C.blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒳) / Real.log 2) ∧
    condEntropyYGivenX p ≤ ((k₂ : ℝ) + 1) / (n : ℝ) +
      C.blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒴) / Real.log 2) ∧
    jointEntropy p ≤ ((k₁ : ℝ) + (k₂ : ℝ) + 1) / (n : ℝ) +
      C.blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card (𝒳 × 𝒴)) / Real.log 2) := by
  classical
  obtain ⟨⟨x₀, y₀⟩, _⟩ := p.support_nonempty
  have hX_pos : (0 : ℝ) < Fintype.card 𝒳 := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x₀⟩)
  have hY_pos : (0 : ℝ) < Fintype.card 𝒴 := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y₀⟩)
  have hXY_pos : (0 : ℝ) < Fintype.card (𝒳 × 𝒴) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(x₀, y₀)⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Q := PMF.pi (fun _ : Fin n ↦ p)
  let QY := PMF.pi (fun _ : Fin n ↦ marginalY p)
  let QX := PMF.pi (fun _ : Fin n ↦ marginalX p)
  have hbound_log : ∀ (K M : ℕ) (hM : (0 : ℝ) < M) (Good : (Fin n → 𝒳 × 𝒴) → Prop)
      [DecidablePred Good]
      (hgood : ∀ xy, C.dec (C.enc₁ (fun i ↦ (xy i).1)) (C.enc₂ (fun i ↦ (xy i).2)) = xy → Good xy),
      (∑ xy : Fin n → 𝒳 × 𝒴, (Q xy).toReal * (-Real.log
        ((if Good xy then (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ else 0) +
          (1 / 2 : ℝ) * (((M : ℝ) ^ n)⁻¹)))) ≤
        ((K : ℝ) + 1) * Real.log 2 +
          C.blockErrorProb p * (Real.log 2 + (n : ℝ) * Real.log M) := by
    intro K M hM Good _ hgood
    let w : (Fin n → 𝒳 × 𝒴) → ℝ := fun xy ↦
      (if Good xy then (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ else 0) +
        (1 / 2 : ℝ) * (((M : ℝ) ^ n)⁻¹)
    have hterm : ∀ xy : Fin n → 𝒳 × 𝒴,
        (Q xy).toReal * (-Real.log (w xy)) ≤
          (Q xy).toReal * (((K : ℝ) + 1) * Real.log 2) +
            (if C.dec (C.enc₁ (fun i ↦ (xy i).1)) (C.enc₂ (fun i ↦ (xy i).2)) ≠ xy then
              (Q xy).toReal else 0) * (Real.log 2 + (n : ℝ) * Real.log M) := fun xy ↦ by
      by_cases herr : C.dec (C.enc₁ (fun i ↦ (xy i).1)) (C.enc₂ (fun i ↦ (xy i).2)) = xy
      · simp only [ne_eq, herr, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
        have hG : Good xy := hgood xy herr
        have hw_ge : (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ ≤ w xy := by
          dsimp [w]; simp only [hG, ↓reduceIte]
          exact le_add_of_nonneg_right (by positivity)
        have hlog_le : -Real.log (w xy) ≤ ((K : ℝ) + 1) * Real.log 2 := by
          have h1 := Real.log_le_log (by positivity) hw_ge
          rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_inv,
            Real.log_pow] at h1
          linarith
        exact mul_le_mul_of_nonneg_left hlog_le ENNReal.toReal_nonneg
      · simp only [ne_eq, herr, not_false_eq_true, ↓reduceIte]
        have hw_ge : (1 / 2 : ℝ) * (((M : ℝ) ^ n)⁻¹) ≤ w xy :=
          le_add_of_nonneg_left (by split_ifs <;> positivity)
        have hlog_le : -Real.log (w xy) ≤ Real.log 2 + (n : ℝ) * Real.log M := by
          have h1 := Real.log_le_log (by positivity) hw_ge
          rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_inv,
            Real.log_pow] at h1
          linarith
        have hK_nn : 0 ≤ (Q xy).toReal * (((K : ℝ) + 1) * Real.log 2) := by positivity
        linarith [mul_le_mul_of_nonneg_left hlog_le (@ENNReal.toReal_nonneg (Q xy))]
    refine (Finset.sum_le_sum fun xy _ ↦ hterm xy).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul,
      DistributedBlockCode.blockErrorProb_def]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Bound on H(X | Y)
    let Good₁ : (Fin n → 𝒳 × 𝒴) → Prop := fun xy ↦
      (fun i ↦ (xy i).1) ∈ Finset.univ.image
        (fun u₁ : Fin k₁ → Bool ↦ fun i ↦ (C.dec u₁ (C.enc₂ (fun j ↦ (xy j).2)) i).1)
    let w₁ : (Fin n → 𝒳 × 𝒴) → ℝ := fun xy ↦
      (if Good₁ xy then (1 / 2 : ℝ) * ((2 : ℝ) ^ k₁)⁻¹ else 0) +
        (1 / 2 : ℝ) * (((Fintype.card 𝒳 : ℝ) ^ n)⁻¹)
    have hsum₁ : ∑ xy : Fin n → 𝒳 × 𝒴, (QY (fun i ↦ (xy i).2)).toReal * w₁ xy ≤ 1 := by
      rw [← (piProdEquiv n 𝒳 𝒴).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have hfib : ∀ y : Fin n → 𝒴,
          ∑ x : Fin n → 𝒳, w₁ ((piProdEquiv n 𝒳 𝒴).symm (x, y)) ≤ 1 := fun y ↦ by
        dsimp [w₁, Good₁, piProdEquiv]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          ← Finset.sum_filter]
        have hcard : ((Finset.univ.filter (fun x : Fin n → 𝒳 ↦
            x ∈ Finset.univ.image (fun u₁ : Fin k₁ → Bool ↦
              fun i ↦ (C.dec u₁ (C.enc₂ y) i).1))).card : ℝ) ≤ (2 : ℝ) ^ k₁ := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact (Nat.cast_le.mpr Finset.card_image_le).trans_eq (by simp)
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((Finset.univ.filter (fun x : Fin n → 𝒳 ↦
            x ∈ Finset.univ.image (fun u₁ : Fin k₁ → Bool ↦
              fun i ↦ (C.dec u₁ (C.enc₂ y) i).1))).card : ℝ) *
            (1 / 2 * ((2 : ℝ) ^ k₁)⁻¹) ≤ 1 / 2 := by
          calc _ ≤ (2 : ℝ) ^ k₁ * (1 / 2 * ((2 : ℝ) ^ k₁)⁻¹) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 1 / 2 := by field_simp
        have h2 : (Fintype.card 𝒳 : ℝ) ^ n * (1 / 2 * ((Fintype.card 𝒳 : ℝ) ^ n)⁻¹) = 1 / 2 := by
          field_simp [hX_pos.ne']
        linarith
      calc
        ∑ y : Fin n → 𝒴, ∑ x : Fin n → 𝒳,
            (QY y).toReal * w₁ ((piProdEquiv n 𝒳 𝒴).symm (x, y))
          = ∑ y : Fin n → 𝒴, (QY y).toReal *
              ∑ x : Fin n → 𝒳, w₁ ((piProdEquiv n 𝒳 𝒴).symm (x, y)) := by
            refine Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ y : Fin n → 𝒴, (QY y).toReal * 1 :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hfib y) ENNReal.toReal_nonneg
        _ = 1 := by simp [QY.sum_toReal_eq_one]
    have hB₁_pos :
        ∀ xy : Fin n → 𝒳 × 𝒴, (Q xy).toReal ≠ 0 → 0 < (QY (fun i ↦ (xy i).2)).toReal := by
      intro xy hne
      have hQ_pos : 0 < (Q xy).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hne.symm
      refine lt_of_lt_of_le hQ_pos (ENNReal.toReal_mono (QY.apply_ne_top _) ?_)
      dsimp [Q, QY]
      exact Finset.prod_le_prod fun i _ ↦ le_marginalY p (xy i).1 (xy i).2
    have hgibbs := gibbs_subprob_bound Q (fun xy ↦ (QY (fun i ↦ (xy i).2)).toReal) w₁
      (fun _ ↦ ENNReal.toReal_nonneg) hB₁_pos
      (fun xy ↦ by dsimp [w₁]; split_ifs <;> positivity) hsum₁
    rw [sum_negMulLog_add_log_marginalY] at hgibbs
    have hlog := hbound_log k₁ (Fintype.card 𝒳) hX_pos Good₁ fun xy hdec ↦
      Finset.mem_image.mpr ⟨C.enc₁ (fun i ↦ (xy i).1), Finset.mem_univ _, by rw [hdec]⟩
    have hcomb := hgibbs.trans hlog
    rw [← mul_le_mul_iff_left₀ (mul_pos hlog2_pos hn_pos)]
    calc
      condEntropyXGivenY p * (Real.log 2 * (n : ℝ))
        = Real.log 2 * ((n : ℝ) * condEntropyXGivenY p) := by ring
      _ ≤ ((k₁ : ℝ) + 1) * Real.log 2 +
            C.blockErrorProb p * (Real.log 2 + (n : ℝ) * Real.log (Fintype.card 𝒳)) := hcomb
      _ = (((k₁ : ℝ) + 1) / (n : ℝ) +
            C.blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒳) / Real.log 2)) *
            (Real.log 2 * (n : ℝ)) := by field_simp [hn_pos.ne', hlog2_pos.ne']
  · -- 2. Bound on H(Y | X)
    let Good₂ : (Fin n → 𝒳 × 𝒴) → Prop := fun xy ↦
      (fun i ↦ (xy i).2) ∈ Finset.univ.image
        (fun u₂ : Fin k₂ → Bool ↦ fun i ↦ (C.dec (C.enc₁ (fun j ↦ (xy j).1)) u₂ i).2)
    let w₂ : (Fin n → 𝒳 × 𝒴) → ℝ := fun xy ↦
      (if Good₂ xy then (1 / 2 : ℝ) * ((2 : ℝ) ^ k₂)⁻¹ else 0) +
        (1 / 2 : ℝ) * (((Fintype.card 𝒴 : ℝ) ^ n)⁻¹)
    have hsum₂ : ∑ xy : Fin n → 𝒳 × 𝒴, (QX (fun i ↦ (xy i).1)).toReal * w₂ xy ≤ 1 := by
      rw [← (piProdEquiv n 𝒳 𝒴).symm.sum_comp, Fintype.sum_prod_type]
      have hfib : ∀ x : Fin n → 𝒳,
          ∑ y : Fin n → 𝒴, w₂ ((piProdEquiv n 𝒳 𝒴).symm (x, y)) ≤ 1 := fun x ↦ by
        dsimp [w₂, Good₂, piProdEquiv]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          ← Finset.sum_filter]
        have hcard : ((Finset.univ.filter (fun y : Fin n → 𝒴 ↦
            y ∈ Finset.univ.image (fun u₂ : Fin k₂ → Bool ↦
              fun i ↦ (C.dec (C.enc₁ x) u₂ i).2))).card : ℝ) ≤ (2 : ℝ) ^ k₂ := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact (Nat.cast_le.mpr Finset.card_image_le).trans_eq (by simp)
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((Finset.univ.filter (fun y : Fin n → 𝒴 ↦
            y ∈ Finset.univ.image (fun u₂ : Fin k₂ → Bool ↦
              fun i ↦ (C.dec (C.enc₁ x) u₂ i).2))).card : ℝ) *
            (1 / 2 * ((2 : ℝ) ^ k₂)⁻¹) ≤ 1 / 2 := by
          calc _ ≤ (2 : ℝ) ^ k₂ * (1 / 2 * ((2 : ℝ) ^ k₂)⁻¹) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 1 / 2 := by field_simp
        have h2 : (Fintype.card 𝒴 : ℝ) ^ n * (1 / 2 * ((Fintype.card 𝒴 : ℝ) ^ n)⁻¹) = 1 / 2 := by
          field_simp [hY_pos.ne']
        linarith
      calc
        ∑ x : Fin n → 𝒳, ∑ y : Fin n → 𝒴,
            (QX x).toReal * w₂ ((piProdEquiv n 𝒳 𝒴).symm (x, y))
          = ∑ x : Fin n → 𝒳, (QX x).toReal *
              ∑ y : Fin n → 𝒴, w₂ ((piProdEquiv n 𝒳 𝒴).symm (x, y)) := by
            refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ x : Fin n → 𝒳, (QX x).toReal * 1 :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfib x) ENNReal.toReal_nonneg
        _ = 1 := by simp [QX.sum_toReal_eq_one]
    have hB₂_pos :
        ∀ xy : Fin n → 𝒳 × 𝒴, (Q xy).toReal ≠ 0 → 0 < (QX (fun i ↦ (xy i).1)).toReal := by
      intro xy hne
      have hQ_pos : 0 < (Q xy).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hne.symm
      refine lt_of_lt_of_le hQ_pos (ENNReal.toReal_mono (QX.apply_ne_top _) ?_)
      dsimp [Q, QX]
      exact Finset.prod_le_prod fun i _ ↦ le_marginalX p (xy i).1 (xy i).2
    have hgibbs := gibbs_subprob_bound Q (fun xy ↦ (QX (fun i ↦ (xy i).1)).toReal) w₂
      (fun _ ↦ ENNReal.toReal_nonneg) hB₂_pos
      (fun xy ↦ by dsimp [w₂]; split_ifs <;> positivity) hsum₂
    rw [sum_negMulLog_add_log_marginalX] at hgibbs
    have hlog := hbound_log k₂ (Fintype.card 𝒴) hY_pos Good₂ fun xy hdec ↦
      Finset.mem_image.mpr ⟨C.enc₂ (fun i ↦ (xy i).2), Finset.mem_univ _, by rw [hdec]⟩
    have hcomb := hgibbs.trans hlog
    rw [← mul_le_mul_iff_left₀ (mul_pos hlog2_pos hn_pos)]
    calc
      condEntropyYGivenX p * (Real.log 2 * (n : ℝ))
        = Real.log 2 * ((n : ℝ) * condEntropyYGivenX p) := by ring
      _ ≤ ((k₂ : ℝ) + 1) * Real.log 2 +
            C.blockErrorProb p * (Real.log 2 + (n : ℝ) * Real.log (Fintype.card 𝒴)) := hcomb
      _ = (((k₂ : ℝ) + 1) / (n : ℝ) +
            C.blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒴) / Real.log 2)) *
            (Real.log 2 * (n : ℝ)) := by field_simp [hn_pos.ne', hlog2_pos.ne']
  · -- 3. Bound on H(X, Y)
    let Good₁₂ : (Fin n → 𝒳 × 𝒴) → Prop := fun xy ↦
      xy ∈ Finset.univ.image
        (fun u : (Fin k₁ → Bool) × (Fin k₂ → Bool) ↦ C.dec u.1 u.2)
    let w₁₂ : (Fin n → 𝒳 × 𝒴) → ℝ := fun xy ↦
      (if Good₁₂ xy then (1 / 2 : ℝ) * ((2 : ℝ) ^ (k₁ + k₂))⁻¹ else 0) +
        (1 / 2 : ℝ) * (((Fintype.card (𝒳 × 𝒴) : ℝ) ^ n)⁻¹)
    have hsum₁₂ : ∑ xy : Fin n → 𝒳 × 𝒴, (1 : ℝ) * w₁₂ xy ≤ 1 := by
      simp_rw [one_mul]
      dsimp [w₁₂, Good₁₂]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      have hcard : ((Finset.univ.image
          (fun u : (Fin k₁ → Bool) × (Fin k₂ → Bool) ↦ C.dec u.1 u.2)).card : ℝ) ≤
          (2 : ℝ) ^ (k₁ + k₂) :=
        (Nat.cast_le.mpr Finset.card_image_le).trans_eq (by simp [pow_add])
      have h1 : ((Finset.univ.image
          (fun u : (Fin k₁ → Bool) × (Fin k₂ → Bool) ↦ C.dec u.1 u.2)).card : ℝ) *
          (1 / 2 * ((2 : ℝ) ^ (k₁ + k₂))⁻¹) ≤ 1 / 2 := by
        calc _ ≤ (2 : ℝ) ^ (k₁ + k₂) * (1 / 2 * ((2 : ℝ) ^ (k₁ + k₂))⁻¹) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 1 / 2 := by field_simp
      have h2 : (Fintype.card (𝒳 × 𝒴) : ℝ) ^ n *
          (1 / 2 * ((Fintype.card (𝒳 × 𝒴) : ℝ) ^ n)⁻¹) = 1 / 2 := by
        field_simp [hXY_pos.ne']
      linarith
    have hgibbs := gibbs_subprob_bound Q (fun _ ↦ 1) w₁₂
      (fun _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one)
      (fun xy ↦ by dsimp [w₁₂]; split_ifs <;> positivity) hsum₁₂
    simp only [Real.log_one, mul_zero, add_zero] at hgibbs
    have h1 : (∑ xy : Fin n → 𝒳 × 𝒴, Real.negMulLog (Q xy).toReal) =
        Real.log 2 * ((n : ℝ) * jointEntropy p) := by
      have := pmfEntropyBase_pi_const 2 n p
      rw [pmfEntropyBase_def, show Real.log (2 : ℕ) = Real.log 2 by norm_num,
        div_eq_iff hlog2_pos.ne'] at this
      rw [this, jointEntropy_def]; ring
    rw [h1] at hgibbs
    have hlog := hbound_log (k₁ + k₂) (Fintype.card (𝒳 × 𝒴)) hXY_pos Good₁₂ fun xy hdec ↦
      Finset.mem_image.mpr ⟨(C.enc₁ (fun i ↦ (xy i).1), C.enc₂ (fun i ↦ (xy i).2)),
        Finset.mem_univ _, hdec⟩
    rw [Nat.cast_add] at hlog
    have hcomb := hgibbs.trans hlog
    rw [← mul_le_mul_iff_left₀ (mul_pos hlog2_pos hn_pos)]
    calc
      jointEntropy p * (Real.log 2 * (n : ℝ))
        = Real.log 2 * ((n : ℝ) * jointEntropy p) := by ring
      _ ≤ ((k₁ : ℝ) + (k₂ : ℝ) + 1) * Real.log 2 +
            C.blockErrorProb p * (Real.log 2 + (n : ℝ) * Real.log (Fintype.card (𝒳 × 𝒴))) := hcomb
      _ = (((k₁ : ℝ) + (k₂ : ℝ) + 1) / (n : ℝ) +
            C.blockErrorProb p *
              (1 / (n : ℝ) + Real.log (Fintype.card (𝒳 × 𝒴)) / Real.log 2)) *
            (Real.log 2 * (n : ℝ)) := by field_simp [hn_pos.ne', hlog2_pos.ne']

/-- **Asymptotic Slepian–Wolf converse**: any sequence of distributed
block codes `C n : DistributedBlockCode 𝒳 𝒴 n (k₁ n) (k₂ n)` with asymptotic rates
`k₁ n / n → R₁`, `k₂ n / n → R₂` and vanishing block error probability
`(C n).blockErrorProb p → 0` satisfies `InSlepianWolfRegion p R₁ R₂`. -/
theorem slepian_wolf_converse (p : PMF (𝒳 × 𝒴)) {R₁ R₂ : ℝ}
    {k₁ k₂ : ℕ → ℕ} (C : ∀ n, DistributedBlockCode 𝒳 𝒴 n (k₁ n) (k₂ n))
    (hr₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 R₁))
    (hr₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 R₂))
    (herr : Tendsto (fun n : ℕ ↦ (C n).blockErrorProb p) atTop (𝓝 0)) :
    InSlepianWolfRegion p R₁ R₂ := by
  have h1div : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have herr_term : ∀ c : ℝ,
      Tendsto (fun n : ℕ ↦ (C n).blockErrorProb p * (1 / (n : ℝ) + c)) atTop (𝓝 0) := fun c ↦ by
    simpa using herr.mul (h1div.add tendsto_const_nhds)
  have hlim₁ : Tendsto (fun n : ℕ ↦ ((k₁ n : ℝ) + 1) / (n : ℝ) +
      (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒳) / Real.log 2))
      atTop (𝓝 R₁) := by
    have hfun : (fun n : ℕ ↦ ((k₁ n : ℝ) + 1) / (n : ℝ) +
        (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒳) / Real.log 2)) =
      fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ) + 1 / (n : ℝ) +
        (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒳) / Real.log 2) := by
      ext n; ring
    rw [hfun]
    simpa using (hr₁.add h1div).add (herr_term _)
  have hlim₂ : Tendsto (fun n : ℕ ↦ ((k₂ n : ℝ) + 1) / (n : ℝ) +
      (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒴) / Real.log 2))
      atTop (𝓝 R₂) := by
    have hfun : (fun n : ℕ ↦ ((k₂ n : ℝ) + 1) / (n : ℝ) +
        (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒴) / Real.log 2)) =
      fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ) + 1 / (n : ℝ) +
        (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒴) / Real.log 2) := by
      ext n; ring
    rw [hfun]
    simpa using (hr₂.add h1div).add (herr_term _)
  have hlim₁₂ : Tendsto (fun n : ℕ ↦ ((k₁ n : ℝ) + (k₂ n : ℝ) + 1) / (n : ℝ) +
      (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card (𝒳 × 𝒴)) / Real.log 2))
      atTop (𝓝 (R₁ + R₂)) := by
    have hfun : (fun n : ℕ ↦ ((k₁ n : ℝ) + (k₂ n : ℝ) + 1) / (n : ℝ) +
        (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card (𝒳 × 𝒴)) / Real.log 2)) =
      fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ) + (k₂ n : ℝ) / (n : ℝ) + 1 / (n : ℝ) +
        (C n).blockErrorProb p *
          (1 / (n : ℝ) + Real.log (Fintype.card (𝒳 × 𝒴)) / Real.log 2) := by
      ext n; ring
    rw [hfun]
    simpa using ((hr₁.add hr₂).add h1div).add (herr_term _)
  refine ⟨ge_of_tendsto hlim₁ (eventually_ge_atTop 1 |>.mono fun n hn ↦
      (slepian_wolf_finite_block_converse p hn (C n)).1),
    ge_of_tendsto hlim₂ (eventually_ge_atTop 1 |>.mono fun n hn ↦
      (slepian_wolf_finite_block_converse p hn (C n)).2.1),
    ge_of_tendsto hlim₁₂ (eventually_ge_atTop 1 |>.mono fun n hn ↦
      (slepian_wolf_finite_block_converse p hn (C n)).2.2)⟩

/-- **Asymptotic Slepian–Wolf converse under eventual rate bounds**: if `k₁ n ≤ n * R₁` and
`k₂ n ≤ n * R₂` eventually and `(C n).blockErrorProb p → 0`, then `InSlepianWolfRegion p R₁ R₂`. -/
theorem slepian_wolf_converse_of_rate_le (p : PMF (𝒳 × 𝒴)) {R₁ R₂ : ℝ}
    {k₁ k₂ : ℕ → ℕ} (C : ∀ n, DistributedBlockCode 𝒳 𝒴 n (k₁ n) (k₂ n))
    (hr : ∀ᶠ n in atTop, (k₁ n : ℝ) ≤ (n : ℝ) * R₁ ∧ (k₂ n : ℝ) ≤ (n : ℝ) * R₂)
    (herr : Tendsto (fun n : ℕ ↦ (C n).blockErrorProb p) atTop (𝓝 0)) :
    InSlepianWolfRegion p R₁ R₂ := by
  have h1div : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have herr_term : ∀ c : ℝ,
      Tendsto (fun n : ℕ ↦ (C n).blockErrorProb p * (1 / (n : ℝ) + c)) atTop (𝓝 0) := fun c ↦ by
    simpa using herr.mul (h1div.add tendsto_const_nhds)
  have hlim₁ : Tendsto (fun n : ℕ ↦ R₁ + 1 / (n : ℝ) +
      (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒳) / Real.log 2))
      atTop (𝓝 R₁) := by
    simpa using (tendsto_const_nhds.add h1div).add (herr_term _)
  have hlim₂ : Tendsto (fun n : ℕ ↦ R₂ + 1 / (n : ℝ) +
      (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card 𝒴) / Real.log 2))
      atTop (𝓝 R₂) := by
    simpa using (tendsto_const_nhds.add h1div).add (herr_term _)
  have hlim₁₂ : Tendsto (fun n : ℕ ↦ R₁ + R₂ + 1 / (n : ℝ) +
      (C n).blockErrorProb p * (1 / (n : ℝ) + Real.log (Fintype.card (𝒳 × 𝒴)) / Real.log 2))
      atTop (𝓝 (R₁ + R₂)) := by
    simpa using (tendsto_const_nhds.add h1div).add (herr_term _)
  refine ⟨ge_of_tendsto hlim₁ ((eventually_ge_atTop 1 |>.and hr).mono fun n ⟨hn, hk₁, _⟩ ↦ ?_),
    ge_of_tendsto hlim₂ ((eventually_ge_atTop 1 |>.and hr).mono fun n ⟨hn, _, hk₂⟩ ↦ ?_),
    ge_of_tendsto hlim₁₂ ((eventually_ge_atTop 1 |>.and hr).mono fun n ⟨hn, hk₁, hk₂⟩ ↦ ?_)⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiv : ((k₁ n : ℝ) + 1) / (n : ℝ) ≤ R₁ + 1 / (n : ℝ) := by
      rw [add_div]; linarith [(div_le_iff₀ hn_pos).mpr (by linarith : (k₁ n : ℝ) ≤ R₁ * (n : ℝ))]
    linarith [(slepian_wolf_finite_block_converse p hn (C n)).1]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiv : ((k₂ n : ℝ) + 1) / (n : ℝ) ≤ R₂ + 1 / (n : ℝ) := by
      rw [add_div]; linarith [(div_le_iff₀ hn_pos).mpr (by linarith : (k₂ n : ℝ) ≤ R₂ * (n : ℝ))]
    linarith [(slepian_wolf_finite_block_converse p hn (C n)).2.1]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiv : ((k₁ n : ℝ) + (k₂ n : ℝ) + 1) / (n : ℝ) ≤ R₁ + R₂ + 1 / (n : ℝ) := by
      rw [add_div]; linarith [(div_le_iff₀ hn_pos).mpr (by linarith :
        (k₁ n : ℝ) + (k₂ n : ℝ) ≤ (R₁ + R₂) * (n : ℝ))]
    linarith [(slepian_wolf_finite_block_converse p hn (C n)).2.2]

end SlepianWolfConverse

end Papers.arxiv_2204_07518

end
