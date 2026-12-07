module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_1005_2442.HomogeneousRiccati

import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Sinopoli Critical Threshold for Kalman Filtering with Intermittent Observations

This module formalizes the Sinopoli lower bound, the upper bound $p_c < 1$ under detectability,
divergence at $p = 0$ for unstable controllable pairs, openness of the bounded-covariance arrival
probability set, initial-covariance invariance under controllability of $(A, Q^{1/2})$, and
Sinopoli's critical threshold theorem for the intermittent
Kalman–Riccati recursion (`arXiv:1005.2442v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Sinopoli lower bound**: `not_isExpectedRiccatiBounded_of_le_one_sub_inv_norm_sq`,
  `one_sub_inv_norm_sq_le_uniformCriticalArrivalProb_of_nonempty`, `sinopoli_lower_bound_complex`,
  `sinopoli_lower_bound_normalized_complex`, `sinopoli_lower_bound_real`,
  `sinopoli_lower_bound_real_of_posDef`.
- **Upper bound `p_c < 1` and `p = 0` divergence**:
  `isExpectedRiccatiBounded_near_one_of_isDetectable`, `boundedProbSet_nonempty_of_isDetectable`,
  `uniformCriticalArrivalProb_lt_one_of_isDetectable`,
  `not_isExpectedRiccatiBounded_zero_of_not_isSchurStable`.
- **Openness, initial-covariance upgrade, and critical threshold**:
  `exists_expectedGBarRiccati_trace_lt_of_isExpectedRiccatiBounded_zero`,
  `isExpectedRiccatiBounded_of_zero_of_isControllable`, `isExpectedRiccatiBounded_zero_Ioo_open`,
  `sinopoli_critical_threshold`, `sinopoli_critical_threshold_of_spectrum`, `theorem_lambdaCrit`.

## Source correspondence

`journal2009kalman.tex` (Section II, lines 97–104; Sections V–VI,
lines 760, 1108):
- `\label{theorem:lambdaCrit}`, `\eqref{eqn:lambdaCrit}`: `sinopoli_critical_threshold`,
  `sinopoli_critical_threshold_of_spectrum`, `theorem_lambdaCrit`.
- Sinopoli lower bound cited at lines 760 and 1108: `sinopoli_lower_bound_complex`,
  `sinopoli_lower_bound_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology

/-! ### 1. Sinopoli Lower Bound over `[RCLike 𝕜]`, `ℂ`, and `ℝ` -/

section SinopoliLowerBound

private lemma posSemidef_re_quad_nonneg {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (v : n → 𝕜) :
    0 ≤ RCLike.re (star v ⬝ᵥ (M *ᵥ v)) := by
  have h := RCLike.nonneg_iff.mp
    (hM.2 (Finsupp.onFinset Finset.univ v fun _ _ ↦ Finset.mem_univ _))
  have heq : RCLike.re (star v ⬝ᵥ (M *ᵥ v)) = RCLike.re ((Finsupp.onFinset Finset.univ v
      fun _ _ ↦ Finset.mem_univ _).sum fun i a ↦ (Finsupp.onFinset Finset.univ v
        fun _ _ ↦ Finset.mem_univ _).sum fun j b ↦ star a * M i j * b) := by
    simp [dotProduct, mulVec, Finsupp.sum_fintype, Finset.mul_sum, mul_assoc]
  exact heq ▸ h.1

private lemma le_re_quad_of_le {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {M₁ M₂ : Matrix n n 𝕜} (h : M₁ ≤ M₂) (v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ (M₁ *ᵥ v)) ≤ RCLike.re (star v ⬝ᵥ (M₂ *ᵥ v)) := by
  have hnn := posSemidef_re_quad_nonneg (show (M₂ - M₁).PosSemidef from h) v
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hnn; exact hnn

private lemma pow_conjTranspose_mulVec_of_eig {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜] {A : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜}
    (hAv : Aᴴ *ᵥ v = star μ • v) (j : ℕ) : (Aᴴ ^ j) *ᵥ v = star μ ^ j • v := by
  induction j with | zero => simp | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, pow_succ', mul_comm]

private lemma re_star_mulVec_conj_pow {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A Q : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜} (hAv : Aᴴ *ᵥ v = star μ • v) (j : ℕ) :
    RCLike.re (star v ⬝ᵥ ((A ^ j * Q * (Aᴴ ^ j)) *ᵥ v)) =
      ‖μ‖ ^ (2 * j) * RCLike.re (star v ⬝ᵥ (Q *ᵥ v)) := by
  have h1 := pow_conjTranspose_mulVec_of_eig hAv j
  have h2 : star v ᵥ* (A ^ j) = μ ^ j • star v := by
    have hs := congrArg star h1
    rwa [← conjTranspose_pow A j, star_mulVec, conjTranspose_conjTranspose, star_smul, star_pow,
      star_star] at hs
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h1, dotProduct_mulVec, h2,
    smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    show μ ^ j * star μ ^ j = ((‖μ‖ ^ (2 * j) : ℝ) : 𝕜) by
      rw [← mul_pow, show star μ = starRingEnd 𝕜 μ from rfl, RCLike.mul_conj]
      norm_cast; rw [← pow_mul, mul_comm 2 j], RCLike.re_ofReal_mul]

private lemma intermittentRiccati_all_false_ge {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef)
    {γ : ℕ → Bool} {k : ℕ} (hγ : ∀ i < k, γ i = false) :
    (∑ j ∈ Finset.range k, A ^ j * Q * (Aᴴ ^ j)) ≤ intermittentRiccati A C Q P₀ R γ k := by
  induction k with
  | zero => exact le_iff.mpr (by simpa using hP₀)
  | succ k ih =>
    have hprev := ih fun i hi ↦ hγ i (Nat.lt_succ_of_lt hi)
    rw [intermittentRiccati_succ, hγ k (Nat.lt_succ_self k), intermittentKalmanStep_false,
      Finset.sum_range_succ']
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
    have hstep : A * (∑ j ∈ Finset.range k, A ^ j * Q * (Aᴴ ^ j)) * Aᴴ =
        ∑ j ∈ Finset.range k, A ^ (j + 1) * Q * (Aᴴ ^ (j + 1)) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_succ' A j, pow_succ (Aᴴ) j]; simp only [Matrix.mul_assoc]
    rw [show (∑ j ∈ Finset.range k, A ^ (j + 1) * Q * (Aᴴ ^ (j + 1))) + Q =
        A * (∑ j ∈ Finset.range k, A ^ j * Q * (Aᴴ ^ j)) * Aᴴ + Q by rw [hstep], le_iff]
    rw [le_iff] at hprev
    rw [show (A * intermittentRiccati A C Q P₀ R γ k * Aᴴ + Q) -
        (A * (∑ j ∈ Finset.range k, A ^ j * Q * (Aᴴ ^ j)) * Aᴴ + Q) =
        A * (intermittentRiccati A C Q P₀ R γ k - ∑ j ∈ Finset.range k, A ^ j * Q * (Aᴴ ^ j)) *
          Aᴴ by rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact hprev.mul_mul_conjTranspose_same A

private lemma intermittentRiccati_trailing_false_ge {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) {γ : ℕ → Bool} {t j : ℕ}
    (hfalse : ∀ i, t + 1 ≤ i → i < t + 1 + j → γ i = false) :
    A ^ j * Q * (Aᴴ ^ j) ≤ intermittentRiccati A C Q P₀ R γ (t + 1 + j) := by
  induction j with
  | zero =>
    simpa only [Nat.add_zero, pow_zero, Matrix.one_mul, Matrix.mul_one, intermittentRiccati_succ]
      using noise_le_intermittentKalmanStep A C Q
        (posSemidef_intermittentRiccati A C hP₀ hQ hR γ t) hR (γ t)
  | succ j ih =>
    have hprev := ih fun i h1 h2 ↦ hfalse i h1 (Nat.lt_succ_of_lt h2)
    rw [← Nat.add_assoc, intermittentRiccati_succ,
      hfalse (t + 1 + j) (Nat.le_add_right _ _) (Nat.lt_succ_self _),
      intermittentKalmanStep_false, le_iff]
    rw [le_iff] at hprev
    rw [show A ^ (j + 1) * Q * (Aᴴ ^ (j + 1)) = A * (A ^ j * Q * (Aᴴ ^ j)) * Aᴴ by
        rw [pow_succ' A j, pow_succ (Aᴴ) j]; simp only [Matrix.mul_assoc],
      show (A * intermittentRiccati A C Q P₀ R γ (t + 1 + j) * Aᴴ + Q) -
        A * (A ^ j * Q * (Aᴴ ^ j)) * Aᴴ =
        A * (intermittentRiccati A C Q P₀ R γ (t + 1 + j) - A ^ j * Q * (Aᴴ ^ j)) * Aᴴ + Q by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact (hprev.mul_mul_conjTranspose_same A).add hQ

private lemma bernoulliPrefixProb_append {p : ℝ} {k l : ℕ} (σ₁ : Fin k → Bool)
    (σ₂ : Fin l → Bool) :
    bernoulliPrefixProb p (Fin.append σ₁ σ₂) =
      bernoulliPrefixProb p σ₁ * bernoulliPrefixProb p σ₂ := by
  simp only [bernoulliPrefixProb_def, Fin.prod_univ_add]
  congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma expectedIntermittentRiccati_zero_prob {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (k : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R 0 k =
      intermittentRiccati A C Q P₀ R (fun _ ↦ false) k := by
  classical
  let σ0 : Fin k → Bool := fun _ ↦ false
  rw [expectedIntermittentRiccati_def, Finset.sum_eq_single σ0]
  · rw [show bernoulliPrefixProb 0 σ0 = 1 by simp [bernoulliPrefixProb_def, σ0]]
    simp only [RCLike.ofReal_one, one_smul]
    exact intermittentRiccati_congr A C Q P₀ R fun i hi ↦ by simp [hi, σ0]
  · intro σ _ hne
    obtain ⟨i, hi⟩ : ∃ i, σ i = true := by
      by_contra ha; push Not at ha; exact hne (funext fun i ↦ Bool.eq_false_of_not_eq_true (ha i))
    have hp0 : bernoulliPrefixProb 0 σ = 0 := by
      rw [bernoulliPrefixProb_def]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hp0]
  · intro h; exact absurd (Finset.mem_univ σ0) h

private lemma sum_bernoulliPrefixProb_trailing_false (p : ℝ) {k : ℕ} (j : Fin k) :
    let S := Finset.univ.filter fun σ : Fin k → Bool ↦ σ ⟨k - 1 - j.1, by omega⟩ = true ∧
      ∀ i : Fin k, k - 1 - j.1 < i.1 → σ i = false
    ∑ σ ∈ S, bernoulliPrefixProb p σ = p * (1 - p) ^ j.1 := by
  intro S; let t : ℕ := k - 1 - j.1; have hkt : t + (1 + j.1) = k := by omega
  let ext : (Fin t → Bool) → (Fin k → Bool) := fun τ i ↦
    if h : i.1 < t then τ ⟨i.1, h⟩ else if i.1 = t then true else false
  have hext_inj : Function.Injective ext := fun τ₁ τ₂ h ↦ by
    ext i; simpa [ext, i.2] using congrFun h ⟨i.1, by omega⟩
  have himage : S = Finset.univ.image ext := by
    ext σ; simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hσ ↦ ⟨fun i ↦ σ ⟨i.1, by omega⟩, funext fun i ↦ ?_⟩, ?_⟩
    · dsimp only [ext]; split_ifs with h1 h2
      · rfl
      · have hi : i = ⟨t, by omega⟩ := Fin.ext h2; rw [hi, hσ.1]
      · exact (hσ.2 i (by omega)).symm
    · rintro ⟨τ, rfl⟩
      exact ⟨by simp [ext, t], fun i hi ↦ by
        simp [ext, show ¬ (i.1 < t) by omega, show i.1 ≠ t by omega]⟩
  rw [himage, Finset.sum_image fun a _ b _ h ↦ hext_inj h]
  have hprod_ext : ∀ τ : Fin t → Bool,
      bernoulliPrefixProb p (ext τ) = bernoulliPrefixProb p τ * (p * (1 - p) ^ j.1) := fun τ ↦ by
    let tail : Fin (1 + j.1) → Bool := fun i ↦ if i.1 = 0 then true else false
    have hfin : ext τ = (Fin.append τ tail) ∘ (finCongr hkt.symm) := by
      ext i; simp only [ext, Function.comp_apply]
      by_cases hit : i.1 < t
      · have hcoe : finCongr hkt.symm i = Fin.castAdd (1 + j.1) ⟨i.1, hit⟩ := by ext; rfl
        simp only [hit, ↓reduceDIte, hcoe, Fin.append_left]
      · have hcoe : finCongr hkt.symm i = Fin.natAdd t ⟨i.1 - t, by omega⟩ := by
          ext; simp [Nat.add_sub_cancel' (not_lt.mp hit)]
        simp only [hit, ↓reduceDIte, hcoe, Fin.append_right, tail]
        by_cases h0 : i.1 = t
        · simp [h0]
        · simp [h0, show i.1 - t ≠ 0 by omega]
    have hcast : bernoulliPrefixProb p ((Fin.append τ tail) ∘ (finCongr hkt.symm)) =
        bernoulliPrefixProb p (Fin.append τ tail) := by
      simp only [bernoulliPrefixProb_def]
      exact Fintype.prod_equiv (finCongr hkt.symm) _ _ fun _ ↦ rfl
    rw [hfin, hcast, bernoulliPrefixProb_append]; congr 1
    simp only [bernoulliPrefixProb_def, Fin.prod_univ_add, Fin.prod_univ_one, tail]; simp
  simp_rw [hprod_ext, ← Finset.sum_mul, sum_bernoulliPrefixProb, one_mul]

private lemma expectedIntermittentRiccati_quad_ge_linear {n m 𝕜 : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) {μ : 𝕜} {v : n → 𝕜} (hAv : Aᴴ *ᵥ v = star μ • v) (hμ : 1 < ‖μ‖)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 - ‖μ‖⁻¹ ^ 2)) (k : ℕ) :
    let q₀ := RCLike.re (star v ⬝ᵥ (Q *ᵥ v))
    0 ≤ q₀ → (if p = 0 then (k : ℝ) * q₀ else (k : ℝ) * p * q₀) ≤
      RCLike.re (star v ⬝ᵥ (expectedIntermittentRiccati A C Q P₀ R p k *ᵥ v)) := by
  classical
  intro q₀ hq₀
  have hμ_sq : 1 ≤ (1 - p) * ‖μ‖ ^ 2 := by
    have hμ0 : 0 < ‖μ‖ := zero_lt_one.trans hμ
    calc 1 = ‖μ‖⁻¹ ^ 2 * ‖μ‖ ^ 2 := by field_simp [hμ0.ne']
      _ ≤ (1 - p) * ‖μ‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [hp.2]) (sq_nonneg _)
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hp.1, by linarith [hp.2, show (0 : ℝ) < ‖μ‖⁻¹ ^ 2 by positivity]⟩
  split_ifs with hp0
  · subst hp0; rw [expectedIntermittentRiccati_zero_prob]
    have h1 := le_re_quad_of_le (intermittentRiccati_all_false_ge A C (Q := Q) (R := R) (k := k)
      hP₀ fun _ _ ↦ rfl) v
    rw [sum_mulVec, dotProduct_sum, map_sum] at h1
    calc (k : ℝ) * q₀ = ∑ _j ∈ Finset.range k, q₀ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range k, ‖μ‖ ^ (2 * j) * q₀ :=
          Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_left hq₀ (one_le_pow₀ hμ.le)
      _ ≤ _ := (Finset.sum_le_sum fun j _ ↦ (re_star_mulVec_conj_pow hAv j).symm.le).trans h1
  · have hquad_sum : RCLike.re (star v ⬝ᵥ (expectedIntermittentRiccati A C Q P₀ R p k *ᵥ v)) =
        ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ * RCLike.re (star v ⬝ᵥ
          (intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false)
            k *ᵥ v)) := by
      rw [expectedIntermittentRiccati_def, sum_mulVec, dotProduct_sum, map_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.re_ofReal_mul]
    have hterm_nn : ∀ σ : Fin k → Bool, 0 ≤ bernoulliPrefixProb p σ * RCLike.re (star v ⬝ᵥ
        (intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false)
          k *ᵥ v)) := fun σ ↦ mul_nonneg (bernoulliPrefixProb_nonneg hp_mem σ)
      (posSemidef_re_quad_nonneg (posSemidef_intermittentRiccati A C hP₀ hQ hR _ k) v)
    let S : Fin k → Finset (Fin k → Bool) := fun j ↦
      Finset.univ.filter fun σ ↦ σ ⟨k - 1 - j.1, by omega⟩ = true ∧
        ∀ i : Fin k, k - 1 - j.1 < i.1 → σ i = false
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S := by
      intro j₁ _ j₂ _ hne; change Disjoint (S j₁) (S j₂); rw [Finset.disjoint_left]
      intro σ h1 h2; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
      · exact Bool.false_ne_true
          ((h2.2 ⟨k - 1 - j₁.1, by omega⟩ (by dsimp; omega)).symm.trans h1.1)
      · exact hne (Fin.ext heq)
      · exact Bool.false_ne_true
          ((h1.2 ⟨k - 1 - j₂.1, by omega⟩ (by dsimp; omega)).symm.trans h2.1)
    have hterm_ge : ∀ j : Fin k, p * q₀ ≤ ∑ σ ∈ S j, bernoulliPrefixProb p σ *
        RCLike.re (star v ⬝ᵥ (intermittentRiccati A C Q P₀ R
          (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k *ᵥ v)) := fun j ↦ by
      let t : ℕ := k - 1 - j.1
      have hquad_each : ∀ σ ∈ S j, ‖μ‖ ^ (2 * j.1) * q₀ ≤ RCLike.re (star v ⬝ᵥ
          (intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false)
            k *ᵥ v)) := fun σ hσ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have htr := intermittentRiccati_trailing_false_ge A C hP₀ hQ hR
          (γ := fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) (t := t) (j := j.1)
          fun i h1 h2 ↦ by
            have hik : i < k := by omega
            simp only [hik, ↓reduceDIte]; exact hσ.2 ⟨i, hik⟩ h1
        rw [show t + 1 + j.1 = k by omega] at htr
        simpa [re_star_mulVec_conj_pow hAv j.1] using le_re_quad_of_le htr v
      calc p * q₀ ≤ (p * ((1 - p) * ‖μ‖ ^ 2) ^ j.1) * q₀ := by
            have h1 := le_mul_of_one_le_left hq₀ (one_le_pow₀ hμ_sq : 1 ≤ ((1 - p) * ‖μ‖ ^ 2) ^ j.1)
            linarith [mul_le_mul_of_nonneg_left h1 hp.1]
        _ = (p * (1 - p) ^ j.1) * (‖μ‖ ^ (2 * j.1) * q₀) := by
            rw [mul_pow, ← pow_mul, mul_comm 2 j.1]; ring
        _ = ∑ σ ∈ S j, bernoulliPrefixProb p σ * (‖μ‖ ^ (2 * j.1) * q₀) := by
            rw [← Finset.sum_mul, sum_bernoulliPrefixProb_trailing_false p j]
        _ ≤ _ := Finset.sum_le_sum fun σ hσ ↦
            mul_le_mul_of_nonneg_left (hquad_each σ hσ) (bernoulliPrefixProb_nonneg hp_mem σ)
    have hsub_le : (∑ j : Fin k, ∑ σ ∈ S j, bernoulliPrefixProb p σ * RCLike.re (star v ⬝ᵥ
        (intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false)
          k *ᵥ v))) ≤
        RCLike.re (star v ⬝ᵥ (expectedIntermittentRiccati A C Q P₀ R p k *ᵥ v)) := by
      rw [hquad_sum, ← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ ↦ hterm_nn σ
    calc (k : ℝ) * p * q₀ = ∑ _j : Fin k, p * q₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := (Finset.sum_le_sum fun j _ ↦ hterm_ge j).trans hsub_le

/-- **Sinopoli divergence criterion** over `[RCLike 𝕜]`: if `Aᴴ *ᵥ v = star μ • v` with `1 < ‖μ‖`
and `0 < RCLike.re (star v ⬝ᵥ (Q *ᵥ v))`, then for all `p ∈ [0, 1 - ‖μ‖⁻¹ ^ 2]`, the expected
intermittent Riccati sequence is unbounded. -/
theorem not_isExpectedRiccatiBounded_of_le_one_sub_inv_norm_sq {n m 𝕜 : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) {μ : 𝕜} {v : n → 𝕜} (hAv : Aᴴ *ᵥ v = star μ • v) (hμ : 1 < ‖μ‖)
    (hQv : 0 < RCLike.re (star v ⬝ᵥ (Q *ᵥ v)))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 - ‖μ‖⁻¹ ^ 2)) :
    ¬ IsExpectedRiccatiBounded A C Q P₀ R p := by
  rintro ⟨M, _, hM⟩
  let B : ℝ := RCLike.re (star v ⬝ᵥ (M *ᵥ v)); let q₀ : ℝ := RCLike.re (star v ⬝ᵥ (Q *ᵥ v))
  have hB : ∀ k : ℕ, RCLike.re (star v ⬝ᵥ (expectedIntermittentRiccati A C Q P₀ R p k *ᵥ v)) ≤ B :=
    fun k ↦ by
      have hnn := posSemidef_re_quad_nonneg (hM k) v
      rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hnn; exact hnn
  have hlin := fun k ↦ expectedIntermittentRiccati_quad_ge_linear A C hP₀ hQ hR hAv hμ hp k hQv.le
  by_cases hp0 : p = 0
  · obtain ⟨k, hk⟩ := exists_nat_gt (B / q₀)
    have h1 := (hlin k).trans (hB k); simp only [hp0, ↓reduceIte] at h1
    linarith [(div_lt_iff₀ hQv).mp hk]
  · have hqp : 0 < p * q₀ := mul_pos (lt_of_le_of_ne hp.1 (Ne.symm hp0)) hQv
    obtain ⟨k, hk⟩ := exists_nat_gt (B / (p * q₀))
    have h1 := (hlin k).trans (hB k); simp only [hp0, ↓reduceIte] at h1
    linarith [(div_lt_iff₀ hqp).mp hk]

private lemma mem_spectrum_conjTranspose_of_mem_spectrum {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Field 𝕜] [StarRing 𝕜] {A : Matrix n n 𝕜} {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 A) :
    star μ ∈ spectrum 𝕜 Aᴴ := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ ⊢
  intro hu; apply hμ
  rw [← show (star μ • (1 : Matrix n n 𝕜) - Aᴴ)ᴴ = μ • (1 : Matrix n n 𝕜) - A by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose,
      star_star], Matrix.det_conjTranspose]
  exact hu.star

open scoped Matrix.Norms.Frobenius in
private lemma trace_re_conj_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    {B M : Matrix n n ℂ} {c₀ γ : ℝ} (hγ0 : 0 ≤ γ) (hc₀ : 0 ≤ c₀)
    (hpow : ∀ j : ℕ, ‖B ^ j‖ ≤ c₀ * γ ^ j) (j : ℕ) :
    (B ^ j * M * (B ^ j)ᴴ).trace.re ≤ (Fintype.card n : ℝ) * (c₀ ^ 2 * ‖M‖) * (γ ^ 2) ^ j := by
  have hentry : ∀ i : n, ‖(B ^ j * M * (B ^ j)ᴴ) i i‖ ≤ ‖B ^ j * M * (B ^ j)ᴴ‖ := fun i ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
    exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖(B ^ j * M * (B ^ j)ᴴ) i b‖)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (s := Finset.univ)
        (f := fun a : n ↦ ∑ b : n, ‖(B ^ j * M * (B ^ j)ᴴ) a b‖ ^ 2)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖(B ^ j * M * (B ^ j)ᴴ) a b‖)
        (Finset.mem_univ i))
  have hre_le : (B ^ j * M * (B ^ j)ᴴ).trace.re ≤
      (Fintype.card n : ℝ) * ‖B ^ j * M * (B ^ j)ᴴ‖ := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    calc ∑ i : n, ((B ^ j * M * (B ^ j)ᴴ) i i).re
        ≤ ∑ i : n, ‖(B ^ j * M * (B ^ j)ᴴ) i i‖ := Finset.sum_le_sum fun i _ ↦ Complex.re_le_norm _
      _ ≤ ∑ _i : n, ‖B ^ j * M * (B ^ j)ᴴ‖ := Finset.sum_le_sum fun i _ ↦ hentry i
      _ = (Fintype.card n : ℝ) * ‖B ^ j * M * (B ^ j)ᴴ‖ := by simp
  have hfn : ‖B ^ j * M * (B ^ j)ᴴ‖ ≤ (c₀ ^ 2 * ‖M‖) * (γ ^ 2) ^ j := by
    have hc0 : 0 ≤ c₀ * γ ^ j := by positivity
    calc ‖B ^ j * M * (B ^ j)ᴴ‖ ≤ ‖B ^ j * M‖ * ‖(B ^ j)ᴴ‖ := frobenius_norm_mul _ _
      _ ≤ ‖B ^ j‖ * ‖M‖ * ‖(B ^ j)ᴴ‖ := by gcongr; exact frobenius_norm_mul _ _
      _ = ‖B ^ j‖ * ‖M‖ * ‖B ^ j‖ := by rw [frobenius_norm_conjTranspose]
      _ ≤ (c₀ * γ ^ j) * ‖M‖ * (c₀ * γ ^ j) := by gcongr <;> exact hpow j
      _ = (c₀ ^ 2 * ‖M‖) * (γ ^ j) ^ 2 := by ring
      _ = (c₀ ^ 2 * ‖M‖) * (γ ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]
  exact hre_le.trans (by nlinarith [show (0 : ℝ) ≤ Fintype.card n from Nat.cast_nonneg _])

private lemma isExpectedRiccatiBounded_one_of_isComplexDetectable {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} {C : Matrix m n ℂ}
    (hdet : IsComplexDetectable A C) {Q P₀ : Matrix n n ℂ} {R : Matrix m m ℂ}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    IsExpectedRiccatiBounded A C Q P₀ R 1 := by
  obtain ⟨L, hL⟩ := (isComplexDetectable_iff A C).mp hdet
  let B : Matrix n n ℂ := A - L * C; let W : Matrix n n ℂ := Q + L * R * Lᴴ
  by_cases hne : Nonempty n
  · open scoped Matrix.Norms.Frobenius in
    have hgr : gelfandRadius B < 1 := ENNReal.ofReal_lt_one.mp <| by
      simpa [spectrum.spectralRadius_eq_gelfandRadius] using
        spectrum.spectralRadius_lt_of_forall_lt B (r := 1) fun μ hμ ↦
          mod_cast tendsto_pow_atTop_nhds_zero_iff_forall_mem_spectrum_norm_lt_one.mp hL μ hμ
    open scoped Matrix.Norms.Frobenius in
    let γ : ℝ := (gelfandRadius B + 1) / 2
    open scoped Matrix.Norms.Frobenius in
    have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by have := gelfandRadius_nonneg B; dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨c₀, hc₀, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B
      (show gelfandRadius B < γ by dsimp [γ]; linarith)
    have hP_le : ∀ k : ℕ, intermittentRiccati A C Q P₀ R (fun _ ↦ true) k ≤
        B ^ k * P₀ * (B ^ k)ᴴ + ∑ j ∈ Finset.range k, B ^ j * W * (B ^ j)ᴴ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [intermittentRiccati_succ]
        have h1 := intermittentKalmanStep_true_le_gain A C Q
          (posSemidef_intermittentRiccati A C hP₀ hQ hR (fun _ ↦ true) k) hR L
        have h2 : B * intermittentRiccati A C Q P₀ R (fun _ ↦ true) k * Bᴴ + Q + L * R * Lᴴ ≤
            B * (B ^ k * P₀ * (B ^ k)ᴴ + ∑ j ∈ Finset.range k, B ^ j * W * (B ^ j)ᴴ) * Bᴴ +
              W := by
          rw [le_iff] at ih ⊢
          rw [show B * (B ^ k * P₀ * (B ^ k)ᴴ + ∑ j ∈ Finset.range k, B ^ j * W * (B ^ j)ᴴ) *
              Bᴴ + W - (B * intermittentRiccati A C Q P₀ R (fun _ ↦ true) k * Bᴴ + Q +
                L * R * Lᴴ) = B * ((B ^ k * P₀ * (B ^ k)ᴴ +
                ∑ j ∈ Finset.range k, B ^ j * W * (B ^ j)ᴴ) -
                intermittentRiccati A C Q P₀ R (fun _ ↦ true) k) * Bᴴ by
            dsimp only [W]
            rw [add_assoc (B * _ * Bᴴ) Q, add_sub_add_right_eq_sub, ← Matrix.sub_mul,
              ← Matrix.mul_sub]]
          exact ih.mul_mul_conjTranspose_same B
        have hsum : B * (B ^ k * P₀ * (B ^ k)ᴴ +
              ∑ j ∈ Finset.range k, B ^ j * W * (B ^ j)ᴴ) * Bᴴ + W =
            B ^ (k + 1) * P₀ * (B ^ (k + 1))ᴴ +
              ∑ j ∈ Finset.range (k + 1), B ^ j * W * (B ^ j)ᴴ := by
          rw [Finset.sum_range_succ', pow_zero, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
            show B * (B ^ k * P₀ * (B ^ k)ᴴ) * Bᴴ = B ^ (k + 1) * P₀ * (B ^ (k + 1))ᴴ by
              conv_rhs => rw [pow_succ' B k, conjTranspose_mul]
              simp only [Matrix.mul_assoc],
            Finset.sum_congr rfl fun j _ ↦ show B * (B ^ j * W * (B ^ j)ᴴ) * Bᴴ =
              B ^ (j + 1) * W * (B ^ (j + 1))ᴴ by
                conv_rhs => rw [pow_succ' B j, conjTranspose_mul]
                simp only [Matrix.mul_assoc]]
          abel
        exact (h1.trans h2).trans_eq hsum
    refine (isExpectedRiccatiBounded_iff_trace_bdd hP₀ hQ hR ⟨zero_le_one, le_rfl⟩).mpr
      ⟨(Fintype.card n : ℝ) * (c₀ ^ 2 * ‖P₀‖) +
        (Fintype.card n : ℝ) * (c₀ ^ 2 * ‖W‖) / (1 - γ ^ 2), fun k ↦ ?_⟩
    have hexp : expectedIntermittentRiccati A C Q P₀ R 1 k =
        intermittentRiccati A C Q P₀ R (fun _ ↦ true) k := by
      let σ1 : Fin k → Bool := fun _ ↦ true
      rw [expectedIntermittentRiccati_def, Finset.sum_eq_single σ1]
      · rw [show bernoulliPrefixProb 1 σ1 = 1 by simp [bernoulliPrefixProb_def, σ1],
          RCLike.ofReal_one, one_smul]
        exact intermittentRiccati_congr A C Q P₀ R fun i hi ↦ by simp [hi, σ1]
      · intro σ _ hne
        obtain ⟨i, hi⟩ : ∃ i, σ i = false := by
          by_contra ha; push Not at ha
          exact hne (funext fun i ↦ Bool.eq_true_of_not_eq_false (ha i))
        have hp0 : bernoulliPrefixProb 1 σ = 0 := by
          rw [bernoulliPrefixProb_def]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simp [hp0]
      · intro h; exact absurd (Finset.mem_univ σ1) h
    have htr1 : (intermittentRiccati A C Q P₀ R (fun _ ↦ true) k).trace.re ≤
        (B ^ k * P₀ * (B ^ k)ᴴ).trace.re +
          (∑ j ∈ Finset.range k, B ^ j * W * (B ^ j)ᴴ).trace.re := by
      have h := (hP_le k).trace_nonneg
      rw [Complex.nonneg_iff, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re,
        Complex.add_re] at h; linarith [h.1]
    have hP0_le : (B ^ k * P₀ * (B ^ k)ᴴ).trace.re ≤
        (Fintype.card n : ℝ) * (c₀ ^ 2 * ‖P₀‖) :=
      (trace_re_conj_pow_le hγ_mem.1.le hc₀.le hpow k).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (pow_le_one₀ (sq_nonneg γ) (by nlinarith [hγ_mem.1, hγ_mem.2]) : (γ ^ 2) ^ k ≤ 1)
          (by positivity))
    have hsum_le : (∑ j ∈ Finset.range k, B ^ j * W * (B ^ j)ᴴ).trace.re ≤
        (Fintype.card n : ℝ) * (c₀ ^ 2 * ‖W‖) / (1 - γ ^ 2) := by
      have hlt' : γ ^ 2 < 1 := by nlinarith [hγ_mem.1, hγ_mem.2]
      have hgeom : ∑ j ∈ Finset.range k, (γ ^ 2) ^ j ≤ (1 - γ ^ 2)⁻¹ := by
        rw [geom_sum_eq hlt'.ne, show ((γ ^ 2) ^ k - 1) / (γ ^ 2 - 1) =
          (1 - (γ ^ 2) ^ k) / (1 - γ ^ 2) by
            rw [div_eq_div_iff (sub_ne_zero.mpr hlt'.ne) (sub_ne_zero.mpr hlt'.ne')]; ring]
        exact (div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg γ) k])
          (by linarith)).trans_eq (one_div _)
      rw [Matrix.trace_sum, Complex.re_sum]
      calc ∑ j ∈ Finset.range k, (B ^ j * W * (B ^ j)ᴴ).trace.re
          ≤ ((Fintype.card n : ℝ) * (c₀ ^ 2 * ‖W‖)) * ∑ j ∈ Finset.range k, (γ ^ 2) ^ j := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun j _ ↦ trace_re_conj_pow_le hγ_mem.1.le hc₀.le hpow j
        _ ≤ ((Fintype.card n : ℝ) * (c₀ ^ 2 * ‖W‖)) * (1 - γ ^ 2)⁻¹ := by gcongr
        _ = (Fintype.card n : ℝ) * (c₀ ^ 2 * ‖W‖) / (1 - γ ^ 2) := (div_eq_mul_inv _ _).symm
    rw [RCLike.re_to_complex, hexp]; linarith
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨0, PosSemidef.zero, fun k ↦ by
      rw [Subsingleton.elim (0 - expectedIntermittentRiccati A C Q P₀ R 1 k) 0]
      exact PosSemidef.zero⟩

/-- Generic comparison between `1 - ‖μ‖⁻¹ ^ 2` and `criticalArrivalProb` whenever the boundedness
set is nonempty. -/
theorem one_sub_inv_norm_sq_le_criticalArrivalProb_of_nonempty {n m 𝕜 : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef) (hP₀ : P₀.PosSemidef)
    (hR : R.PosDef) {μ : 𝕜} {v : n → 𝕜} (hAv : Aᴴ *ᵥ v = star μ • v) (hμ : 1 < ‖μ‖)
    (hQv : 0 < RCLike.re (star v ⬝ᵥ (Q *ᵥ v)))
    (hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpectedRiccatiBounded A C Q P₀ R p}).Nonempty) :
    1 - ‖μ‖⁻¹ ^ 2 ≤ criticalArrivalProb A C Q P₀ R := by
  rw [criticalArrivalProb_def]; refine le_csInf hne fun p hp ↦ ?_; by_contra! hlt
  exact not_isExpectedRiccatiBounded_of_le_one_sub_inv_norm_sq A C hP₀ hQ hR hAv hμ
    hQv ⟨hp.1.1, hlt.le⟩ hp.2

/-- Generic comparison between `1 - ‖μ‖⁻¹ ^ 2` and `uniformCriticalArrivalProb` whenever the
initial-condition-uniform boundedness set is nonempty. -/
theorem one_sub_inv_norm_sq_le_uniformCriticalArrivalProb_of_nonempty {n m 𝕜 : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {μ : 𝕜} {v : n → 𝕜} (hAv : Aᴴ *ᵥ v = star μ • v) (hμ : 1 < ‖μ‖)
    (hQv : 0 < RCLike.re (star v ⬝ᵥ (Q *ᵥ v)))
    (hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ P₀ : Matrix n n 𝕜, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p}).Nonempty) :
    1 - ‖μ‖⁻¹ ^ 2 ≤ uniformCriticalArrivalProb A C Q R := by
  rw [uniformCriticalArrivalProb_def]; refine le_csInf hne fun p hp ↦ ?_; by_contra! hlt
  exact not_isExpectedRiccatiBounded_of_le_one_sub_inv_norm_sq A C PosSemidef.zero hQ hR hAv hμ
    hQv ⟨hp.1.1, hlt.le⟩ (hp.2 0 PosSemidef.zero)

/-- **Sinopoli lower bound over `ℂ`**: for any complex detectable pair `(A, C)` with `Q.PosDef`,
`P₀.PosSemidef`, `R.PosDef`, and eigenvalue `μ ∈ spectrum ℂ A` satisfying `1 < ‖μ‖`, the critical
arrival probability satisfies `1 - ‖μ‖⁻¹ ^ 2 ≤ criticalArrivalProb A C Q P₀ R`. -/
theorem sinopoli_lower_bound_complex {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℂ) (C : Matrix m n ℂ) {Q P₀ : Matrix n n ℂ}
    {R : Matrix m m ℂ} (hQ : Q.PosDef) (hP₀ : P₀.PosSemidef) (hR : R.PosDef)
    (hdet : IsComplexDetectable A C) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) (hμ1 : 1 < ‖μ‖) :
    1 - ‖μ‖⁻¹ ^ 2 ≤ criticalArrivalProb A C Q P₀ R := by
  have hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpectedRiccatiBounded A C Q P₀ R p}).Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩,
      isExpectedRiccatiBounded_one_of_isComplexDetectable hdet hP₀ hQ.posSemidef hR⟩
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (mem_spectrum_conjTranspose_of_mem_spectrum hμ)
  exact one_sub_inv_norm_sq_le_criticalArrivalProb_of_nonempty A C hQ.posSemidef hP₀ hR hAv hμ1
    (hQ.re_dotProduct_pos hv_ne) hne

/-- **Normalized Sinopoli lower bound over `ℂ`**: `1 - ‖μ‖⁻¹ ^ 2 ≤ normalizedCriticalProb A C`
under complex detectability when `μ ∈ spectrum ℂ A` satisfies `1 < ‖μ‖`. -/
theorem sinopoli_lower_bound_normalized_complex {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (C : Matrix m n ℂ)
    (hdet : IsComplexDetectable A C) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) (hμ1 : 1 < ‖μ‖) :
    1 - ‖μ‖⁻¹ ^ 2 ≤ normalizedCriticalProb A C := by
  rw [normalizedCriticalProb_def]
  exact sinopoli_lower_bound_complex A C PosDef.one PosDef.one.posSemidef PosDef.one hdet hμ hμ1

private lemma exists_eig_and_pos_quad_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (hctrl : IsControllable A (covSqrt Q))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofRealHom)) :
    ∃ v : n → ℂ, (A.map Complex.ofRealHom)ᴴ *ᵥ v = star (star μ) • v ∧
      0 < Complex.re (star v ⬝ᵥ ((Q.map Complex.ofRealHom) *ᵥ v)) := by
  have hμt : μ ∈ spectrum ℂ (Aᵀ.map Complex.ofRealHom) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ ⊢
    intro hu; apply hμ
    rw [← Matrix.det_transpose, show (μ • (1 : Matrix n n ℂ) - Aᵀ.map Complex.ofRealHom)ᵀ =
      μ • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom by
        ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]] at hu
    exact hu
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμt
  have hB_ne := (isControllable_real_iff_pbh.mp hctrl) μ v hv_ne hAv
  have hB_symm : (covSqrt Q)ᵀ = covSqrt Q := isSymm_covSqrt Q
  let Bℂ : Matrix n n ℂ := (covSqrt Q).map Complex.ofRealHom
  refine ⟨v, by simpa [show (A.map Complex.ofRealHom)ᴴ = Aᵀ.map Complex.ofRealHom by ext i j; simp]
    using hAv, ?_⟩
  have hQeq : Q.map Complex.ofRealHom = Bℂᴴ * Bℂ := by
    have hB_h : Bℂᴴ = Bℂ := by ext i j; simpa [Bℂ] using congrFun (congrFun hB_symm i) j
    rw [hB_h, show Bℂ * Bℂ = (covSqrt Q * covSqrt Q).map Complex.ofRealHom by
      ext i j; simp [Bℂ, Matrix.mul_apply], hQ.covSqrt_mul_self]
  rw [hQeq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have hBv : Bℂ *ᵥ v ≠ 0 := by
    rwa [show Bℂ = (covSqrt Q)ᵀ.map (algebraMap ℝ ℂ) by ext i j; simp [Bℂ, hB_symm]]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hBv
  have hsum : (star (Bℂ *ᵥ v) ⬝ᵥ (Bℂ *ᵥ v)).re = ∑ j : n, Complex.normSq ((Bℂ *ᵥ v) j) := by
    simp only [dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hsum]
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i))

/-- **Sinopoli lower bound over `ℝ` (controllable `Q`)**: for a real controllable pair
`(A, covSqrt Q)` and detectable pair `(A, C)` with `Q.PosSemidef`, `R.PosDef`, and
`μ ∈ spectrum ℂ (A.map Complex.ofRealHom)` with `1 < ‖μ‖`, we have
`1 - ‖μ‖⁻¹ ^ 2 ≤ uniformCriticalArrivalProb A C Q R`. -/
theorem sinopoli_lower_bound_real {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hctrl : IsControllable A (covSqrt Q))
    (hdet : IsDetectable A C) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofRealHom))
    (hμ1 : 1 < ‖μ‖) :
    1 - ‖μ‖⁻¹ ^ 2 ≤ uniformCriticalArrivalProb A C Q R := by
  rw [← uniformCriticalArrivalProb_map_ofReal A C hQ hR]
  have hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ P₀ : Matrix n n ℂ, P₀.PosSemidef → IsExpectedRiccatiBounded (A.map Complex.ofRealHom)
        (C.map Complex.ofRealHom) (Q.map Complex.ofRealHom) P₀
          (R.map Complex.ofRealHom) p}).Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, fun P₀ hP₀ ↦
      isExpectedRiccatiBounded_one_of_isComplexDetectable
        (isDetectable_isComplexDetectable hdet) hP₀
        (posSemidef_map_ofReal hQ) (posDef_map_ofReal hR)⟩
  obtain ⟨v, hAv, hQv⟩ := exists_eig_and_pos_quad_of_mem_spectrum hQ hctrl hμ
  simpa using one_sub_inv_norm_sq_le_uniformCriticalArrivalProb_of_nonempty
    (A.map Complex.ofRealHom) (C.map Complex.ofRealHom) (posSemidef_map_ofReal hQ)
    (posDef_map_ofReal hR) hAv (by simpa using hμ1) (by simpa using hQv) hne

/-- **Sinopoli lower bound over `ℝ` (`Q.PosDef` variant)**: when `Q.PosDef` and `R.PosDef`,
controllability of `(A, covSqrt Q)` holds automatically, so
`1 - ‖μ‖⁻¹ ^ 2 ≤ uniformCriticalArrivalProb A C Q R` under detectability of `(A, C)`. -/
theorem sinopoli_lower_bound_real_of_posDef {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hdet : IsDetectable A C)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofRealHom)) (hμ1 : 1 < ‖μ‖) :
    1 - ‖μ‖⁻¹ ^ 2 ≤ uniformCriticalArrivalProb A C Q R := by
  have hctrl : IsControllable A (covSqrt Q) := by
    rw [isControllable_iff, eq_top_iff]; intro x _
    obtain ⟨v, hv⟩ : ∃ v, (covSqrt Q) *ᵥ v = x := ⟨(covSqrt Q)⁻¹ *ᵥ x, by
      rw [mulVec_mulVec, mul_nonsing_inv _ ((covSqrt Q).isUnit_iff_isUnit_det.mp
        hQ.posDef_covSqrt.isUnit), one_mulVec]⟩
    exact hv ▸ mulVec_mem_reachableSubmodule A (covSqrt Q) v
  exact sinopoli_lower_bound_real A C hQ.posSemidef hR hctrl hdet hμ hμ1

end SinopoliLowerBound

/-! ### 2. Upper Bound `p_c < 1` under Detectability and Divergence at `p = 0` -/

section UpperBoundAndZeroDivergence

private lemma expectedIntermittentRiccati_succ_le_gain {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q P₀ : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (L : Matrix n m ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p (k + 1) ≤
      (1 - p) • (A * expectedIntermittentRiccati A C Q P₀ R p k * Aᵀ) +
        p • ((A - L * C) * expectedIntermittentRiccati A C Q P₀ R p k * (A - L * C)ᵀ) +
        (Q + L * R * Lᵀ) := by
  classical
  let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) := Fin.snocEquiv (fun _ ↦ Bool)
  let Pσ : (Fin k → Bool) → Matrix n n ℝ := fun σ ↦
    intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k
  have hEsucc : expectedIntermittentRiccati A C Q P₀ R p (k + 1) =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ •
        (p • intermittentKalmanStep A C Q R (Pσ σ) true +
          (1 - p) • intermittentKalmanStep A C Q R (Pσ σ) false) := by
    simp only [expectedIntermittentRiccati_def, RCLike.ofReal_real_eq_id, id_eq]
    rw [← Fintype.sum_equiv e _ (fun τ ↦ bernoulliPrefixProb p τ • intermittentRiccati A C Q P₀ R
        (fun i ↦ if h : i < k + 1 then τ ⟨i, h⟩ else false) (k + 1)) fun _ ↦ rfl]
    simp only [e, Fin.snocEquiv_apply, bernoulliPrefixProb_snoc]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Fintype.sum_bool]
    have hcongr : ∀ b : Bool,
        intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k + 1 then
          Fin.snoc (α := fun _ ↦ Bool) σ b ⟨i, h⟩ else false) (k + 1) =
        intermittentKalmanStep A C Q R (Pσ σ) b := fun b ↦ by
      rw [intermittentRiccati_succ]
      have hb : (if h : k < k + 1 then
          Fin.snoc (α := fun _ ↦ Bool) σ b ⟨k, h⟩ else false) = b := by simp [Fin.snoc]
      have hk : intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k + 1 then
          Fin.snoc (α := fun _ ↦ Bool) σ b ⟨i, h⟩ else false) k = Pσ σ :=
        intermittentRiccati_congr A C Q P₀ R fun i hi ↦ by
          have hi1 : i < k + 1 := Nat.lt_succ_of_lt hi
          have hcast : (⟨i, hi1⟩ : Fin (k + 1)) = (⟨i, hi⟩ : Fin k).castSucc := rfl
          simp only [hi, hi1, ↓reduceDIte, hcast, Fin.snoc_castSucc]
      rw [hb, hk]
    simp only [hcongr, ↓reduceIte, Bool.false_eq_true, smul_add, smul_smul, mul_comm]
  have hrhs : (1 - p) • (A * expectedIntermittentRiccati A C Q P₀ R p k * Aᵀ) +
      p • ((A - L * C) * expectedIntermittentRiccati A C Q P₀ R p k * (A - L * C)ᵀ) +
      (Q + L * R * Lᵀ) =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ •
        (p • ((A - L * C) * Pσ σ * (A - L * C)ᵀ + Q + L * R * Lᵀ) +
          (1 - p) • (A * Pσ σ * Aᵀ + (Q + L * R * Lᵀ))) := by
    rw [show expectedIntermittentRiccati A C Q P₀ R p k =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ • Pσ σ from rfl,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]
    conv_lhs => rw [show Q + L * R * Lᵀ =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ • (Q + L * R * Lᵀ) by
        rw [← Finset.sum_smul, sum_bernoulliPrefixProb, one_smul]]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hEsucc, hrhs, le_iff, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ _ ↦ ?_; rw [← smul_sub]
  refine PosSemidef.smul ?_ (bernoulliPrefixProb_nonneg hp σ)
  have hPσ : (Pσ σ).PosSemidef := posSemidef_intermittentRiccati A C hP₀ hQ hR _ k
  have htrue := le_iff.mp (by simpa only [conjTranspose_eq_transpose_of_trivial] using
    intermittentKalmanStep_true_le_gain A C Q hPσ hR L)
  have hfalse : (A * Pσ σ * Aᵀ + (Q + L * R * Lᵀ) -
      intermittentKalmanStep A C Q R (Pσ σ) false).PosSemidef := by
    rw [intermittentKalmanStep_false, conjTranspose_eq_transpose_of_trivial,
      show A * Pσ σ * Aᵀ + (Q + L * R * Lᵀ) - (A * Pσ σ * Aᵀ + Q) = L * R * Lᵀ by abel]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.mul_mul_conjTranspose_same L
  simpa only [smul_sub, add_sub_add_comm] using
    (htrue.smul hp.1).add (hfalse.smul (sub_nonneg.mpr hp.2))

/-- Under detectability of `(A, C)`, there exists `p₁ ∈ (0, 1)` such that for all `p ∈ [p₁, 1]`
and all `P₀ ≥ 0`, the expected intermittent Riccati sequence is uniformly bounded. -/
theorem isExpectedRiccatiBounded_near_one_of_isDetectable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hdet : IsDetectable A C) :
    ∃ p₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ Set.Icc p₁ 1,
      ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p := by
  obtain ⟨L, hL⟩ := isDetectable_iff.mp hdet
  let B : Matrix n n ℝ := A - L * C; have hBt : Bᵀ.IsSchurStable := hL.transpose
  let Ps : Matrix n n ℝ := steinSeries Bᵀ 1
  have hPs_psd : Ps.PosSemidef := (hBt.posDef_steinSeries PosDef.one).posSemidef
  have hPs_sub : (1 : Matrix n n ℝ) ≤ Ps := hBt.posSemidef_steinSeries_sub_self PosSemidef.one
  have hPs_eq : Ps - B * Ps * Bᵀ = 1 := by
    simpa [Ps, steinLinearMap_apply, transpose_transpose] using hBt.steinLinearMap_steinSeries 1
  have hPs_tr : 0 ≤ Ps.trace := by simpa using hPs_psd.trace_nonneg
  let b : ℝ := Ps.trace + 1; have hb1 : 1 ≤ b := by dsimp [b]; linarith
  let η : ℝ := b⁻¹; have hη_pos : 0 < η := inv_pos.mpr (zero_lt_one.trans_le hb1)
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hBPs_le : B * Ps * Bᵀ ≤ (1 - η) • Ps := by
    have hPs_le_b : Ps ≤ b • (1 : Matrix n n ℝ) := by
      have h1 : Ps ≤ Ps.trace • (1 : Matrix n n ℝ) := by
        simpa using posSemidef_le_re_trace_smul_one hPs_psd
      exact h1.trans (le_iff.mpr (by rw [← sub_smul]; exact PosSemidef.one.smul (by linarith)))
    have hηPs : η • Ps ≤ (1 : Matrix n n ℝ) := by
      have hsm := (le_iff.mp hPs_le_b).smul hη_pos.le
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le hb1).ne', one_smul] at hsm
    rw [le_iff, show (1 - η) • Ps - B * Ps * Bᵀ = (Ps - B * Ps * Bᵀ) - η • Ps by
      rw [sub_smul, one_smul]; abel, hPs_eq]; exact hηPs
  let M_A : ℝ := (A * Ps * Aᵀ).trace
  have hAPs_psd : (A * Ps * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hPs_psd.mul_mul_conjTranspose_same A
  have hMA_nn : 0 ≤ M_A := by simpa [M_A] using hAPs_psd.trace_nonneg
  have hAPs_le : A * Ps * Aᵀ ≤ M_A • Ps := by
    have h1 : A * Ps * Aᵀ ≤ M_A • (1 : Matrix n n ℝ) := by
      simpa [M_A] using posSemidef_le_re_trace_smul_one hAPs_psd
    exact h1.trans (le_iff.mpr (by rw [← smul_sub]; exact (le_iff.mp hPs_sub).smul hMA_nn))
  let p₁ : ℝ := 1 - η / (2 * (M_A + 1))
  have hp₁_pos : 0 < p₁ := by
    have hdiv : η / (2 * (M_A + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp only [p₁]; linarith
  have hp₁_lt1 : p₁ < 1 := by
    have hpos : 0 < η / (2 * (M_A + 1)) := by positivity
    dsimp only [p₁]; linarith
  refine ⟨p₁, ⟨hp₁_pos, hp₁_lt1⟩, fun p hp P₀ hP₀ ↦ ?_⟩
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₁_pos.le.trans hp.1, hp.2⟩
  let r : ℝ := 1 - η / 2; have hr_lt1 : r < 1 := by dsimp only [r]; linarith
  have hr_comb : (1 - p) * M_A + p * (1 - η) ≤ r := by
    have h1p_le : 1 - p ≤ η / (2 * (M_A + 1)) := by dsimp only [p₁] at hp; linarith [hp.1]
    have hm : (1 - p) * (M_A + η - 1) ≤ (1 - p) * (M_A + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hp.2)
    have hm2 : (1 - p) * (M_A + 1) ≤ η / 2 :=
      (mul_le_mul_of_nonneg_right h1p_le (by linarith)).trans_eq
        (by field_simp [show M_A + 1 ≠ 0 by linarith])
    calc (1 - p) * M_A + p * (1 - η) = (1 - η) + (1 - p) * (M_A + η - 1) := by ring
      _ ≤ r := by dsimp only [r]; linarith
  let W : Matrix n n ℝ := Q + L * R * Lᵀ
  have hW_psd : W.PosSemidef := by
    simpa only [W, conjTranspose_eq_transpose_of_trivial] using
      hQ.add (hR.posSemidef.mul_mul_conjTranspose_same L)
  let w : ℝ := W.trace; have hw_nn : 0 ≤ w := by simpa [w] using hW_psd.trace_nonneg
  have hW_le : W ≤ w • Ps := by
    have h1 : W ≤ w • (1 : Matrix n n ℝ) := by
      simpa [w] using posSemidef_le_re_trace_smul_one hW_psd
    exact h1.trans (le_iff.mpr (by rw [← smul_sub]; exact (le_iff.mp hPs_sub).smul hw_nn))
  let c : ℝ := max P₀.trace (w / (1 - r))
  have hc_nn : 0 ≤ c := le_trans (by positivity) (le_max_right _ _)
  have hc_step : c * r + w ≤ c := by
    linarith [(div_le_iff₀ (sub_pos.mpr hr_lt1)).mp (le_max_right P₀.trace (w / (1 - r)))]
  refine ⟨c • Ps, hPs_psd.smul hc_nn, fun k ↦ ?_⟩
  induction k with
  | zero =>
    rw [← le_iff, expectedIntermittentRiccati_zero]
    have h1 : P₀ ≤ P₀.trace • (1 : Matrix n n ℝ) := by
      simpa using posSemidef_le_re_trace_smul_one hP₀
    have h2 : P₀.trace • (1 : Matrix n n ℝ) ≤ c • (1 : Matrix n n ℝ) :=
      le_iff.mpr (by rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr (le_max_left _ _)))
    have h3 : c • (1 : Matrix n n ℝ) ≤ c • Ps :=
      le_iff.mpr (by rw [← smul_sub]; exact (le_iff.mp hPs_sub).smul hc_nn)
    exact (h1.trans h2).trans h3
  | succ k ih =>
    have hg := expectedIntermittentRiccati_succ_le_gain A C hP₀ hQ hR L hp_mem k
    have hEk_le : (1 - p) • (A * expectedIntermittentRiccati A C Q P₀ R p k * Aᵀ) +
        p • (B * expectedIntermittentRiccati A C Q P₀ R p k * Bᵀ) + W ≤
        (1 - p) • (A * (c • Ps) * Aᵀ) + p • (B * (c • Ps) * Bᵀ) + w • Ps := by
      rw [le_iff] at hW_le ⊢
      rw [show ((1 - p) • (A * (c • Ps) * Aᵀ) + p • (B * (c • Ps) * Bᵀ) + w • Ps) -
          ((1 - p) • (A * expectedIntermittentRiccati A C Q P₀ R p k * Aᵀ) +
            p • (B * expectedIntermittentRiccati A C Q P₀ R p k * Bᵀ) + W) =
          (1 - p) • (A * (c • Ps - expectedIntermittentRiccati A C Q P₀ R p k) * Aᵀ) +
            p • (B * (c • Ps - expectedIntermittentRiccati A C Q P₀ R p k) * Bᵀ) +
            (w • Ps - W) by simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel]
      exact ((PosSemidef.smul (by simpa only [conjTranspose_eq_transpose_of_trivial] using
        ih.mul_mul_conjTranspose_same A) (sub_nonneg.mpr hp.2)).add
        (PosSemidef.smul (by simpa only [conjTranspose_eq_transpose_of_trivial] using
          ih.mul_mul_conjTranspose_same B) hp_mem.1)).add hW_le
    have hcomb1 : (1 - p) • (A * Ps * Aᵀ) + p • (B * Ps * Bᵀ) ≤ r • Ps := by
      have hsub1 : (1 - p) • (A * Ps * Aᵀ) + p • (B * Ps * Bᵀ) ≤
          ((1 - p) * M_A + p * (1 - η)) • Ps := by
        rw [le_iff, add_smul, mul_smul, mul_smul]
        have hsum := ((show (M_A • Ps - A * Ps * Aᵀ).PosSemidef from hAPs_le).smul
          (sub_nonneg.mpr hp.2)).add ((show ((1 - η) • Ps - B * Ps * Bᵀ).PosSemidef
            from hBPs_le).smul hp_mem.1)
        simp only [smul_sub] at hsum; rwa [← add_sub_add_comm] at hsum
      exact hsub1.trans
        (le_iff.mpr (by rw [← sub_smul]; exact hPs_psd.smul (sub_nonneg.mpr hr_comb)))
    have hc_comb : (1 - p) • (A * (c • Ps) * Aᵀ) + p • (B * (c • Ps) * Bᵀ) + w • Ps ≤
        c • Ps := by
      rw [show (1 - p) • (A * (c • Ps) * Aᵀ) + p • (B * (c • Ps) * Bᵀ) =
          c • ((1 - p) • (A * Ps * Aᵀ) + p • (B * Ps * Bᵀ)) by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_comm c]]
      rw [le_iff] at hcomb1 ⊢
      have h1 : (c • (r • Ps) + w • Ps -
          (c • ((1 - p) • (A * Ps * Aᵀ) + p • (B * Ps * Bᵀ)) + w • Ps)).PosSemidef := by
        rw [add_sub_add_right_eq_sub, ← smul_sub]; exact hcomb1.smul hc_nn
      have h2 : (c • Ps - (c • (r • Ps) + w • Ps)).PosSemidef := by
        rw [smul_smul, ← add_smul, ← sub_smul]; exact hPs_psd.smul (sub_nonneg.mpr hc_step)
      simpa only [sub_add_sub_cancel] using h2.add h1
    exact (hg.trans hEk_le).trans hc_comb

/-- Under detectability of `(A, C)`, the bounded-covariance arrival-probability set is nonempty. -/
theorem boundedProbSet_nonempty_of_isDetectable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hdet : IsDetectable A C) :
    ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p}).Nonempty := by
  obtain ⟨p₁, hp₁, hbdd⟩ := isExpectedRiccatiBounded_near_one_of_isDetectable A C hQ hR hdet
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hbdd 1 ⟨hp₁.2.le, le_rfl⟩⟩

/-- **Upper bound `p_c < 1` under detectability**: for any detectable pair `(A, C)` with
`Q.PosSemidef` and `R.PosDef`, `uniformCriticalArrivalProb A C Q R < 1`. -/
theorem uniformCriticalArrivalProb_lt_one_of_isDetectable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hdet : IsDetectable A C) :
    uniformCriticalArrivalProb A C Q R < 1 := by
  obtain ⟨p₁, hp₁, hbdd⟩ := isExpectedRiccatiBounded_near_one_of_isDetectable A C hQ hR hdet
  let S : Set ℝ := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p}
  have hp₁_mem : p₁ ∈ S := ⟨⟨hp₁.1.le, hp₁.2.le⟩, hbdd p₁ ⟨le_rfl, hp₁.2.le⟩⟩
  rw [uniformCriticalArrivalProb_def]
  exact (csInf_le (s := S) ⟨0, fun _ hq ↦ hq.1.1⟩ hp₁_mem).trans_lt hp₁.2

/-- **Divergence at `p = 0`**: if `¬ A.IsSchurStable`, `Q.PosSemidef`, and
`IsControllable A (covSqrt Q)`, then the expected intermittent Riccati sequence at `p = 0`
initialized at `P₀ = 0` is unbounded. -/
theorem not_isExpectedRiccatiBounded_zero_of_not_isSchurStable {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q : Matrix n n ℝ} (R : Matrix m m ℝ) (hQ : Q.PosSemidef)
    (hctrl : IsControllable A (covSqrt Q)) (hunst : ¬ A.IsSchurStable) :
    ¬ IsExpectedRiccatiBounded A C Q 0 R 0 := by
  have hspec : ∃ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), 1 ≤ ‖μ‖ := by
    by_contra hnone; push Not at hnone
    exact hunst (isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr hnone)
  obtain ⟨μ, hμ, hμ1⟩ := hspec
  obtain ⟨v, hAv_conj, hQv⟩ := exists_eig_and_pos_quad_of_mem_spectrum hQ hctrl hμ
  let q₀ : ℝ := Complex.re (star v ⬝ᵥ ((Q.map Complex.ofRealHom) *ᵥ v))
  rintro ⟨M, _, hM⟩
  let B : ℝ := Complex.re (star v ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ v))
  obtain ⟨k, hk⟩ := exists_nat_gt (B / q₀)
  have hBk : Complex.re (star v ⬝ᵥ ((expectedIntermittentRiccati A C Q 0 R 0 k).map
      Complex.ofRealHom *ᵥ v)) ≤ B := by
    have hsub := posSemidef_map_ofReal (hM k); rw [Matrix.map_sub _ (map_sub _)] at hsub
    have hnn := posSemidef_re_quad_nonneg hsub v
    rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hnn; exact hnn
  have hge : (∑ j ∈ Finset.range k, A ^ j * Q * (Aᵀ ^ j)) ≤
      expectedIntermittentRiccati A C Q 0 R 0 k := by
    rw [expectedIntermittentRiccati_zero_prob]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      intermittentRiccati_all_false_ge A C PosSemidef.zero fun _ _ ↦ rfl
  have hgeℂ : (∑ j ∈ Finset.range k, (A.map Complex.ofRealHom) ^ j * (Q.map Complex.ofRealHom) *
      ((A.map Complex.ofRealHom)ᴴ ^ j)) ≤
      (expectedIntermittentRiccati A C Q 0 R 0 k).map Complex.ofRealHom := by
    have hmap : (∑ j ∈ Finset.range k, A ^ j * Q * (Aᵀ ^ j)).map Complex.ofRealHom =
        ∑ j ∈ Finset.range k, (A.map Complex.ofRealHom) ^ j * (Q.map Complex.ofRealHom) *
          ((A.map Complex.ofRealHom)ᴴ ^ j) := by
      have hsum : (∑ j ∈ Finset.range k, A ^ j * Q * (Aᵀ ^ j)).map Complex.ofRealHom =
          ∑ j ∈ Finset.range k, (A ^ j * Q * (Aᵀ ^ j)).map Complex.ofRealHom := by
        ext a b; simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofRealHom_eq_coe,
          Complex.ofReal_sum]
      rw [hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpowA : (A.map Complex.ofRealHom) ^ j = (A ^ j).map Complex.ofRealHom := by
        simpa only [RingHom.mapMatrix_apply] using (map_pow Complex.ofRealHom.mapMatrix A j).symm
      have hpowAt : (Aᵀ.map Complex.ofRealHom) ^ j = (Aᵀ ^ j).map Complex.ofRealHom := by
        simpa only [RingHom.mapMatrix_apply] using (map_pow Complex.ofRealHom.mapMatrix Aᵀ j).symm
      rw [show (A.map Complex.ofRealHom)ᴴ = Aᵀ.map Complex.ofRealHom by ext a b; simp,
        hpowA, hpowAt, ← Matrix.map_mul (f := Complex.ofRealHom),
        ← Matrix.map_mul (f := Complex.ofRealHom)]
    rw [← hmap, le_iff]; rw [le_iff] at hge
    simpa [Matrix.map_sub] using posSemidef_map_ofReal hge
  have hq_ge : (k : ℝ) * q₀ ≤ Complex.re (star v ⬝ᵥ
      ((expectedIntermittentRiccati A C Q 0 R 0 k).map Complex.ofRealHom *ᵥ v)) := by
    have h1 := le_re_quad_of_le hgeℂ v; rw [sum_mulVec, dotProduct_sum, map_sum] at h1
    have h2 : (k : ℝ) * q₀ ≤ ∑ j ∈ Finset.range k, RCLike.re (star v ⬝ᵥ
        (((A.map Complex.ofRealHom) ^ j * (Q.map Complex.ofRealHom) *
          ((A.map Complex.ofRealHom)ᴴ ^ j)) *ᵥ v)) := by
      calc (k : ℝ) * q₀ = ∑ _j ∈ Finset.range k, q₀ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range k, ‖star μ‖ ^ (2 * j) * q₀ :=
            Finset.sum_le_sum fun j _ ↦
              le_mul_of_one_le_left hQv.le (one_le_pow₀ (by simpa using hμ1))
        _ = _ := Finset.sum_congr rfl fun j _ ↦ (re_star_mulVec_conj_pow hAv_conj j).symm
    exact h2.trans (by simpa using h1)
  linarith [(div_lt_iff₀ hQv).mp hk]

end UpperBoundAndZeroDivergence

/-! ### 3. Openness, Initial-Covariance Upgrade, and Sinopoli's Critical Threshold Theorem -/

section CriticalThreshold
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Initial-covariance invariance under controllability of `(A, covSqrt Q)`**: for `p ∈ [0, 1)`,
if `IsControllable A (covSqrt Q)` and `IsExpectedRiccatiBounded A C Q 0 R p`, then
`IsExpectedRiccatiBounded A C Q P₀ R p` for every `P₀.PosSemidef`. -/
theorem isExpectedRiccatiBounded_of_zero_of_isControllable (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hctrl : IsControllable A (covSqrt Q)) {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hbdd0 : IsExpectedRiccatiBounded A C Q 0 R p) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) :
    IsExpectedRiccatiBounded A C Q P₀ R p := by
  by_cases hp0 : p = 0
  · subst hp0
    have hstab : A.IsSchurStable := by
      by_contra hunst
      exact not_isExpectedRiccatiBounded_zero_of_not_isSchurStable A C R hQ hctrl hunst hbdd0
    have hAt : Aᵀ.IsSchurStable := hstab.transpose
    let Ps : Matrix n n ℝ := steinSeries Aᵀ 1
    have hPs_psd : Ps.PosSemidef := (hAt.posDef_steinSeries PosDef.one).posSemidef
    have hPs_sub : (1 : Matrix n n ℝ) ≤ Ps := hAt.posSemidef_steinSeries_sub_self PosSemidef.one
    have hPs_eq : Ps - A * Ps * Aᵀ = 1 := by
      simpa [Ps, steinLinearMap_apply, transpose_transpose] using hAt.steinLinearMap_steinSeries 1
    have hPs_tr : 0 ≤ Ps.trace := by simpa using hPs_psd.trace_nonneg
    let b : ℝ := Ps.trace + 1; have hb1 : 1 ≤ b := by dsimp [b]; linarith
    let η : ℝ := b⁻¹; have hη_pos : 0 < η := inv_pos.mpr (zero_lt_one.trans_le hb1)
    have hAPs_le : A * Ps * Aᵀ ≤ (1 - η) • Ps := by
      have hPs_le_b : Ps ≤ b • (1 : Matrix n n ℝ) := by
        have h1 : Ps ≤ Ps.trace • (1 : Matrix n n ℝ) := by
          simpa using posSemidef_le_re_trace_smul_one hPs_psd
        exact h1.trans (le_iff.mpr (by rw [← sub_smul]; exact PosSemidef.one.smul (by linarith)))
      have hηPs : η • Ps ≤ (1 : Matrix n n ℝ) := by
        have hsm := (le_iff.mp hPs_le_b).smul hη_pos.le
        rwa [smul_sub, smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le hb1).ne', one_smul] at hsm
      rw [le_iff, show (1 - η) • Ps - A * Ps * Aᵀ = (Ps - A * Ps * Aᵀ) - η • Ps by
        rw [sub_smul, one_smul]; abel, hPs_eq]; exact hηPs
    let c : ℝ := max P₀.trace (Q.trace / η)
    have hc_nn : 0 ≤ c := le_trans (div_nonneg (by simpa using hQ.trace_nonneg) hη_pos.le)
      (le_max_right _ _)
    have hc_step : c * (1 - η) + Q.trace ≤ c := by
      have h1 : Q.trace ≤ c * η := (div_le_iff₀ hη_pos).mp (le_max_right _ _)
      linarith
    refine ⟨c • Ps, hPs_psd.smul hc_nn, fun k ↦ ?_⟩
    induction k with
    | zero =>
      rw [← le_iff, expectedIntermittentRiccati_zero]
      have h1 : P₀ ≤ P₀.trace • (1 : Matrix n n ℝ) := by
        simpa using posSemidef_le_re_trace_smul_one hP₀
      have h2 : P₀.trace • (1 : Matrix n n ℝ) ≤ c • (1 : Matrix n n ℝ) := by
        rw [le_iff, ← sub_smul]
        exact PosSemidef.one.smul (sub_nonneg.mpr (le_max_left _ _))
      have h3 : c • (1 : Matrix n n ℝ) ≤ c • Ps :=
        le_iff.mpr (by rw [← smul_sub]; exact (le_iff.mp hPs_sub).smul hc_nn)
      exact (h1.trans h2).trans h3
    | succ k ih =>
      have hopen :=
        expectedIntermittentRiccati_succ_le_openLoop A C hP₀ hQ hR ⟨le_rfl, zero_le_one⟩ k
      have hQ_le : Q ≤ Q.trace • Ps := by
        have hq1 : Q ≤ Q.trace • (1 : Matrix n n ℝ) := by
          simpa using posSemidef_le_re_trace_smul_one hQ
        have hq_nn : 0 ≤ Q.trace := by simpa using hQ.trace_nonneg
        exact hq1.trans (le_iff.mpr (by rw [← smul_sub]; exact (le_iff.mp hPs_sub).smul hq_nn))
      have hstep1 : A * expectedIntermittentRiccati A C Q P₀ R 0 k * Aᵀ + Q ≤
          c • (A * Ps * Aᵀ) + Q.trace • Ps := by
        rw [le_iff] at hQ_le ⊢
        rw [show c • (A * Ps * Aᵀ) + Q.trace • Ps -
            (A * expectedIntermittentRiccati A C Q P₀ R 0 k * Aᵀ + Q) =
            A * (c • Ps - expectedIntermittentRiccati A C Q P₀ R 0 k) * Aᵀ +
              (Q.trace • Ps - Q) by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; abel]
        have hih : (A * (c • Ps - expectedIntermittentRiccati A C Q P₀ R 0 k) * Aᵀ).PosSemidef := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using ih.mul_mul_conjTranspose_same A
        exact hih.add hQ_le
      have hstep2 : c • (A * Ps * Aᵀ) + Q.trace • Ps ≤ c • Ps := by
        rw [le_iff] at hAPs_le ⊢
        have ha : (c • ((1 - η) • Ps) + Q.trace • Ps -
            (c • (A * Ps * Aᵀ) + Q.trace • Ps)).PosSemidef := by
          rw [add_sub_add_right_eq_sub, ← smul_sub]; exact hAPs_le.smul hc_nn
        have hb : (c • Ps - (c • ((1 - η) • Ps) + Q.trace • Ps)).PosSemidef := by
          rw [smul_smul, ← add_smul, ← sub_smul]
          exact hPs_psd.smul (sub_nonneg.mpr hc_step)
        simpa only [sub_add_sub_cancel] using hb.add ha
      exact (hopen.trans hstep1).trans hstep2
  · have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
    let N := Fintype.card n
    have hgram_pd : (controllabilityGramian A (covSqrt Q) N).PosDef :=
      isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
    have hgram_eq : controllabilityGramian A (covSqrt Q) N =
        ∑ j ∈ Finset.range N, A ^ j * Q * (Aᵀ ^ j) := by
      rw [controllabilityGramian_eq_sum_mul_transpose_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [isSymm_covSqrt Q, Matrix.mul_assoc (A ^ j), hQ.covSqrt_mul_self]
    let σ0 : Fin N → Bool := fun _ ↦ false
    have hp0_pos : 0 < bernoulliPrefixProb p σ0 := by
      rw [bernoulliPrefixProb_def]
      exact Finset.prod_pos fun _ _ ↦ by simp [σ0, sub_pos.mpr hp.2]
    obtain ⟨c₀, hc₀, hc₀_le⟩ := posDef_exists_pos_smul_one_le hgram_pd
    let α : ℝ := max 1 ((P₀.trace + 1) / c₀)
    have h1_le_α : 1 ≤ α := le_max_left _ _
    have hα_pos : 0 < α := zero_lt_one.trans_le h1_le_α
    have hP₀_le : P₀ ≤ α • intermittentRiccati A C Q 0 R
        (fun i ↦ if h : i < N then σ0 ⟨i, h⟩ else false) N := by
      have h1 : P₀ ≤ (P₀.trace + 1) • (1 : Matrix n n ℝ) := by
        have ha : P₀ ≤ P₀.trace • (1 : Matrix n n ℝ) := by
          simpa using posSemidef_le_re_trace_smul_one hP₀
        exact ha.trans (le_iff.mpr (by rw [← sub_smul]; exact PosSemidef.one.smul (by linarith)))
      have h2 : (P₀.trace + 1) • (1 : Matrix n n ℝ) ≤
          α • controllabilityGramian A (covSqrt Q) N := by
        have hαc : P₀.trace + 1 ≤ α * c₀ :=
          (div_le_iff₀ hc₀).mp (le_max_right 1 ((P₀.trace + 1) / c₀))
        have hb : (P₀.trace + 1) • (1 : Matrix n n ℝ) ≤ (α * c₀) • (1 : Matrix n n ℝ) :=
          le_iff.mpr (by rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr hαc))
        have hc : (α * c₀) • (1 : Matrix n n ℝ) ≤ α • controllabilityGramian A (covSqrt Q) N := by
          rw [le_iff, mul_smul, ← smul_sub]; exact (le_iff.mp hc₀_le).smul hα_pos.le
        exact hb.trans hc
      have h3 : α • controllabilityGramian A (covSqrt Q) N ≤ α • intermittentRiccati A C Q 0 R
          (fun i ↦ if h : i < N then σ0 ⟨i, h⟩ else false) N := by
        rw [le_iff, ← smul_sub, hgram_eq]
        have hall := intermittentRiccati_all_false_ge A C (Q := Q) (R := R) (k := N)
          PosSemidef.zero (γ := fun i ↦ if h : i < N then σ0 ⟨i, h⟩ else false)
          fun _ _ ↦ by simp [σ0]
        simp only [conjTranspose_eq_transpose_of_trivial] at hall
        exact (le_iff.mp hall).smul hα_pos.le
      exact (h1.trans h2).trans h3
    obtain ⟨M₀, hM₀_psd, hM₀⟩ := hbdd0
    refine ⟨(α * (bernoulliPrefixProb p σ0)⁻¹) • M₀,
      hM₀_psd.smul (mul_nonneg hα_pos.le (inv_nonneg.mpr hp0_pos.le)), fun k ↦ ?_⟩
    rw [← le_iff]
    let X₀ := intermittentRiccati A C Q 0 R (fun i ↦ if h : i < N then σ0 ⟨i, h⟩ else false) N
    have hQ_le : Q ≤ α • Q := by
      rw [le_iff, show α • Q - Q = (α - 1) • Q by rw [sub_smul, one_smul]]
      exact hQ.smul (sub_nonneg.mpr h1_le_α)
    have hR_le : R ≤ α • R := by
      rw [le_iff, show α • R - R = (α - 1) • R by rw [sub_smul, one_smul]]
      exact hR.posSemidef.smul (sub_nonneg.mpr h1_le_α)
    have hstep1 : expectedIntermittentRiccati A C Q P₀ R p k ≤
        expectedIntermittentRiccati A C (α • Q) (α • X₀) (α • R) p k :=
      expectedIntermittentRiccati_mono A C hP₀ hP₀_le hQ hQ_le hR hR_le hp_Icc k
    have hscale : expectedIntermittentRiccati A C (α • Q) (α • X₀) (α • R) p k =
        α • expectedIntermittentRiccati A C Q X₀ R p k := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        expectedIntermittentRiccati_smul A C Q X₀ R hα_pos p k
    have hcond : bernoulliPrefixProb p σ0 • expectedIntermittentRiccati A C Q X₀ R p k ≤
        expectedIntermittentRiccati A C Q 0 R p (N + k) := by
      rw [expectedIntermittentRiccati_add_eq_sum, le_iff,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ0), add_sub_cancel_left]
      exact posSemidef_sum _ fun σ _ ↦
        (posSemidef_expectedIntermittentRiccati A C
          (posSemidef_intermittentRiccati A C PosSemidef.zero hQ hR _ N) hQ hR hp_Icc k).smul
          (bernoulliPrefixProb_nonneg hp_Icc σ)
    have hstep2 : α • expectedIntermittentRiccati A C Q X₀ R p k ≤
        (α * (bernoulliPrefixProb p σ0)⁻¹) • expectedIntermittentRiccati A C Q 0 R p (N + k) := by
      have hsm := (le_iff.mp hcond).smul (mul_nonneg hα_pos.le (inv_nonneg.mpr hp0_pos.le))
      rw [smul_sub, smul_smul, mul_assoc, inv_mul_cancel₀ hp0_pos.ne', mul_one, ← le_iff] at hsm
      exact hsm
    have hstep3 : (α * (bernoulliPrefixProb p σ0)⁻¹) •
        expectedIntermittentRiccati A C Q 0 R p (N + k) ≤
        (α * (bernoulliPrefixProb p σ0)⁻¹) • M₀ := by
      rw [le_iff, ← smul_sub]
      exact (hM₀ (N + k)).smul (mul_nonneg hα_pos.le (inv_nonneg.mpr hp0_pos.le))
    exact (hstep1.trans_eq hscale).trans (hstep2.trans hstep3)

/-- **Homogeneous trace contraction at a bounded arrival probability**: if
`IsExpectedRiccatiBounded A C Q 0 R p` holds at `p ∈ (0, 1)` under controllability of
`(A, covSqrt Q)`, then for every `r > 0` there exists `K ≥ 1` with
`(expectedGBarRiccati A C 1 p K).trace < r`. -/
theorem exists_expectedGBarRiccati_trace_lt_of_isExpectedRiccatiBounded_zero
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hctrl : IsControllable A (covSqrt Q))
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hbdd0 : IsExpectedRiccatiBounded A C Q 0 R p)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, 1 ≤ K ∧ (expectedGBarRiccati A C 1 p K).trace < r := by
  have hp_Ico : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hbdd1 := isExpectedRiccatiBounded_of_zero_of_isControllable A C hQ hR hctrl hp_Ico hbdd0
    PosSemidef.one
  obtain ⟨B, hB⟩ := (isExpectedRiccatiBounded_iff_trace_bdd PosSemidef.one hQ hR hp_Icc).mp hbdd1
  have htr_le : ∀ k : ℕ, (expectedGBarRiccati A C 1 p k).trace ≤ B := fun k ↦ by
    have hle := expectedGBarRiccati_le_expectedIntermittentRiccati A C PosSemidef.one hQ hR hp_Icc k
    have hnn : 0 ≤ (expectedIntermittentRiccati A C Q 1 R p k -
        expectedGBarRiccati A C 1 p k).trace := by simpa using (le_iff.mp hle).trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg] at hnn
    exact hnn.trans (by simpa using hB k)
  by_cases hne : Nonempty n
  · by_contra hno; push Not at hno
    let N : ℕ := Fintype.card n
    have hN_pos : 1 ≤ N := Fintype.card_pos_iff.mpr hne
    have hgram_pd : (controllabilityGramian A (covSqrt Q) N).PosDef :=
      isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
    have hgram_eq : controllabilityGramian A (covSqrt Q) N =
        ∑ j ∈ Finset.range N, A ^ j * Q * (Aᵀ ^ j) := by
      rw [controllabilityGramian_eq_sum_mul_transpose_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [isSymm_covSqrt Q, Matrix.mul_assoc (A ^ j), hQ.covSqrt_mul_self]
    obtain ⟨c₀, hc₀, hc₀_le⟩ := posDef_exists_pos_smul_one_le hgram_pd
    let σ0 : Fin N → Bool := fun _ ↦ false
    have hp0_pos : 0 < bernoulliPrefixProb p σ0 := by
      rw [bernoulliPrefixProb_def]
      exact Finset.prod_pos fun _ _ ↦ by simp [σ0, sub_pos.mpr hp.2]
    let δ : ℝ := bernoulliPrefixProb p σ0 * c₀
    have hδ_pos : 0 < δ := mul_pos hp0_pos hc₀
    have hX0_ge : c₀ • (1 : Matrix n n ℝ) ≤
        intermittentRiccati A C Q 0 R (fun i ↦ if h : i < N then σ0 ⟨i, h⟩ else false) N := by
      refine hc₀_le.trans ?_
      rw [hgram_eq]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        intermittentRiccati_all_false_ge A C (Q := Q) (R := R) (k := N) PosSemidef.zero
          fun _ _ ↦ by simp [σ0]
    have hsum_ge : ∀ q : ℕ, δ • (∑ i ∈ Finset.range q, expectedGBarRiccati A C 1 p (i * N)) ≤
        expectedIntermittentRiccati A C Q 0 R p (q * N) := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_range_succ, smul_add, Nat.succ_mul]
        have hstep1 : expectedIntermittentRiccati A C Q 0 R p (q * N + N) =
            ∑ σ₁ : Fin N → Bool, bernoulliPrefixProb p σ₁ •
              expectedIntermittentRiccati A C Q
                (intermittentRiccati A C Q 0 R (fun i ↦ if h : i < N then σ₁ ⟨i, h⟩ else false) N)
                R p (q * N) := by
          rw [add_comm (q * N) N, expectedIntermittentRiccati_add_eq_sum]
        have hstep2 : expectedIntermittentRiccati A C Q 0 R p (q * N) +
            δ • expectedGBarRiccati A C 1 p (q * N) ≤
            expectedIntermittentRiccati A C Q 0 R p (q * N + N) := by
          rw [hstep1]
          have hE_eq : expectedIntermittentRiccati A C Q 0 R p (q * N) =
              ∑ σ₁ : Fin N → Bool, bernoulliPrefixProb p σ₁ •
                expectedIntermittentRiccati A C Q 0 R p (q * N) := by
            rw [← Finset.sum_smul, sum_bernoulliPrefixProb, one_smul]
          have hother : ∀ σ₁ : Fin N → Bool,
              bernoulliPrefixProb p σ₁ • expectedIntermittentRiccati A C Q 0 R p (q * N) ≤
                bernoulliPrefixProb p σ₁ • expectedIntermittentRiccati A C Q
                  (intermittentRiccati A C Q 0 R
                    (fun i ↦ if h : i < N then σ₁ ⟨i, h⟩ else false) N) R p (q * N) := fun σ₁ ↦ by
            rw [le_iff, ← smul_sub]
            have hXσ := posSemidef_intermittentRiccati A C PosSemidef.zero hQ hR
              (fun i ↦ if h : i < N then σ₁ ⟨i, h⟩ else false) N
            exact (le_iff.mp (expectedIntermittentRiccati_mono A C PosSemidef.zero hXσ.nonneg
              hQ le_rfl hR le_rfl hp_Icc (q * N))).smul (bernoulliPrefixProb_nonneg hp_Icc σ₁)
          have hσ0_term :
              bernoulliPrefixProb p σ0 • expectedIntermittentRiccati A C Q 0 R p (q * N) +
                δ • expectedGBarRiccati A C 1 p (q * N) ≤
              bernoulliPrefixProb p σ0 • expectedIntermittentRiccati A C Q
                (intermittentRiccati A C Q 0 R
                  (fun i ↦ if h : i < N then σ0 ⟨i, h⟩ else false) N) R p (q * N) := by
            have hsup := expectedIntermittentRiccati_add_expectedGBarRiccati_le A C
              PosSemidef.zero (PosSemidef.one.smul hc₀.le) hQ hR hp_Icc (q * N)
            rw [zero_add, expectedGBarRiccati_smul A C PosSemidef.one hc₀.le p (q * N)] at hsup
            have hmono := expectedIntermittentRiccati_mono A C (PosSemidef.one.smul hc₀.le)
              hX0_ge hQ le_rfl hR le_rfl hp_Icc (q * N)
            have hsm := (le_iff.mp (hsup.trans hmono)).smul hp0_pos.le
            rw [smul_sub, smul_add, smul_smul, show bernoulliPrefixProb p σ0 * c₀ = δ by rfl,
              ← le_iff] at hsm
            exact hsm
          rw [hE_eq, le_iff, add_comm (∑ σ₁, _)]
          rw [← Finset.add_sum_erase Finset.univ (fun σ₁ ↦ bernoulliPrefixProb p σ₁ •
            expectedIntermittentRiccati A C Q
              (intermittentRiccati A C Q 0 R (fun i ↦ if h : i < N then σ₁ ⟨i, h⟩ else false) N)
              R p (q * N)) (Finset.mem_univ σ0)]
          rw [← Finset.add_sum_erase Finset.univ (fun σ₁ ↦ bernoulliPrefixProb p σ₁ •
            expectedIntermittentRiccati A C Q 0 R p (q * N)) (Finset.mem_univ σ0)]
          rw [show (bernoulliPrefixProb p σ0 • expectedIntermittentRiccati A C Q _ R p (q * N) +
              ∑ σ₁ ∈ Finset.univ.erase σ0, bernoulliPrefixProb p σ₁ •
                expectedIntermittentRiccati A C Q _ R p (q * N)) -
              (δ • expectedGBarRiccati A C 1 p (q * N) +
                (bernoulliPrefixProb p σ0 • expectedIntermittentRiccati A C Q 0 R p (q * N) +
                  ∑ σ₁ ∈ Finset.univ.erase σ0, bernoulliPrefixProb p σ₁ •
                    expectedIntermittentRiccati A C Q 0 R p (q * N))) =
              (bernoulliPrefixProb p σ0 • expectedIntermittentRiccati A C Q _ R p (q * N) -
                (bernoulliPrefixProb p σ0 • expectedIntermittentRiccati A C Q 0 R p (q * N) +
                  δ • expectedGBarRiccati A C 1 p (q * N))) +
                ∑ σ₁ ∈ Finset.univ.erase σ0, (bernoulliPrefixProb p σ₁ •
                  expectedIntermittentRiccati A C Q _ R p (q * N) -
                  bernoulliPrefixProb p σ₁ • expectedIntermittentRiccati A C Q 0 R p (q * N)) by
            rw [Finset.sum_sub_distrib]; abel]
          exact (le_iff.mp hσ0_term).add (posSemidef_sum _ fun σ₁ _ ↦ le_iff.mp (hother σ₁))
        have hadd : δ • ∑ i ∈ Finset.range q, expectedGBarRiccati A C 1 p (i * N) +
            δ • expectedGBarRiccati A C 1 p (q * N) ≤
            expectedIntermittentRiccati A C Q 0 R p (q * N) +
              δ • expectedGBarRiccati A C 1 p (q * N) := by
          rw [le_iff] at ih ⊢; simpa only [add_sub_add_right_eq_sub] using ih
        exact hadd.trans hstep2
    obtain ⟨B₀, hB₀⟩ := (isExpectedRiccatiBounded_iff_trace_bdd PosSemidef.zero hQ hR hp_Icc).mp
      hbdd0
    obtain ⟨q_blk, hq_blk⟩ := exists_nat_gt (B₀ / (δ * r))
    have hsum_tr : (q_blk : ℝ) * (δ * r) ≤ B₀ := by
      have hge := hsum_ge (q_blk + 1)
      have htr_diff : 0 ≤ (expectedIntermittentRiccati A C Q 0 R p ((q_blk + 1) * N) -
          δ • ∑ i ∈ Finset.range (q_blk + 1), expectedGBarRiccati A C 1 p (i * N)).trace := by
        simpa using (le_iff.mp hge).trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, sub_nonneg]
        at htr_diff
      have hB_blk : (expectedIntermittentRiccati A C Q 0 R p ((q_blk + 1) * N)).trace ≤ B₀ := by
        simpa using hB₀ ((q_blk + 1) * N)
      have hsplit : ∑ i ∈ Finset.range (q_blk + 1), (expectedGBarRiccati A C 1 p (i * N)).trace =
          (expectedGBarRiccati A C 1 p 0).trace +
            ∑ i ∈ Finset.range q_blk, (expectedGBarRiccati A C 1 p ((i + 1) * N)).trace := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      have hge_r : ∀ i ∈ Finset.range q_blk,
          r ≤ (expectedGBarRiccati A C 1 p ((i + 1) * N)).trace := fun i _ ↦
        hno ((i + 1) * N) (Nat.mul_pos (Nat.succ_pos i) hN_pos)
      have hsum_r : (q_blk : ℝ) * r ≤
          ∑ i ∈ Finset.range (q_blk + 1), (expectedGBarRiccati A C 1 p (i * N)).trace := by
        rw [hsplit]
        have h0_nn : 0 ≤ (expectedGBarRiccati A C 1 p 0).trace := by
          simp
        have hq : (q_blk : ℝ) * r ≤
            ∑ i ∈ Finset.range q_blk, (expectedGBarRiccati A C 1 p ((i + 1) * N)).trace := by
          calc (q_blk : ℝ) * r = ∑ _i ∈ Finset.range q_blk, r := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum hge_r
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hsum_r hδ_pos.le]
    have hlt_B : B₀ < (q_blk : ℝ) * (δ * r) := (div_lt_iff₀ (mul_pos hδ_pos hr)).mp hq_blk
    linarith
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, le_rfl, ?_⟩
    simpa only [trace_eq_zero_of_isEmpty] using hr

private lemma isExpectedRiccatiBounded_zero_of_expectedGBarRiccati_trace_lt_one
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {K : ℕ} (hK : 1 ≤ K) (hctr : (expectedGBarRiccati A C 1 p K).trace < 1) :
    IsExpectedRiccatiBounded A C Q 0 R p := by
  by_cases hne : Nonempty n
  · let gap : ℝ := 1 - (expectedGBarRiccati A C 1 p K).trace
    have hgap : 0 < gap := sub_pos.mpr hctr
    let η : ℝ := gap / (2 * (Fintype.card n : ℝ))
    have hη : 0 < η := div_pos hgap (by positivity)
    have happrox : ∀ σ : Fin K → Bool, ∃ (Φ : Matrix n n ℝ) (c : ℝ), 0 ≤ c ∧
        (∀ P₀ : Matrix n n ℝ, P₀.PosSemidef →
          intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < K then σ ⟨i, h⟩ else false) K ≤
            Φ * P₀ * Φᵀ + c • (1 : Matrix n n ℝ)) ∧
        Φ * 1 * Φᵀ ≤ gBarRiccati A C 1
          (fun i ↦ if h : i < K then σ ⟨i, h⟩ else false) K + η • (1 : Matrix n n ℝ) :=
      fun σ ↦ exists_linear_upper_approx_gBarRiccati A C hQ hR K _ hη
    choose Φ c hc_nn hrec hΦ using happrox
    let L1 : Matrix n n ℝ := ∑ σ : Fin K → Bool, bernoulliPrefixProb p σ • (Φ σ * 1 * (Φ σ)ᵀ)
    let Cnoise : ℝ := ∑ σ : Fin K → Bool, bernoulliPrefixProb p σ * c σ
    have hCnoise_nn : 0 ≤ Cnoise := Finset.sum_nonneg fun σ _ ↦
      mul_nonneg (bernoulliPrefixProb_nonneg hp σ) (hc_nn σ)
    have hL1_le : L1 ≤ expectedGBarRiccati A C 1 p K + η • (1 : Matrix n n ℝ) := by
      dsimp only [L1]
      rw [le_iff, expectedGBarRiccati_def, show η • (1 : Matrix n n ℝ) =
          ∑ σ : Fin K → Bool, bernoulliPrefixProb p σ • (η • (1 : Matrix n n ℝ)) by
        rw [← Finset.sum_smul, sum_bernoulliPrefixProb, one_smul], ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine posSemidef_sum Finset.univ fun σ _ ↦ ?_
      rw [← smul_add, ← smul_sub]
      exact (le_iff.mp (hΦ σ)).smul (bernoulliPrefixProb_nonneg hp σ)
    let r : ℝ := L1.trace
    have hL1_psd : L1.PosSemidef := posSemidef_sum Finset.univ fun σ _ ↦
      (show (Φ σ * 1 * (Φ σ)ᵀ).PosSemidef by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          PosSemidef.one.mul_mul_conjTranspose_same (Φ σ)).smul (bernoulliPrefixProb_nonneg hp σ)
    have hr_lt1 : r < 1 := by
      have htr : 0 ≤ (expectedGBarRiccati A C 1 p K + η • (1 : Matrix n n ℝ) - L1).trace := by
        simpa using (le_iff.mp hL1_le).trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        sub_nonneg] at htr
      have hη_tr : η * (Fintype.card n : ℝ) = gap / 2 := by
        dsimp only [η]; field_simp
      dsimp only [r, gap] at htr ⊢; linarith
    let b : ℝ := Cnoise / (1 - r)
    have hb_nn : 0 ≤ b := div_nonneg hCnoise_nn (sub_pos.mpr hr_lt1).le
    have hstep_b : expectedIntermittentRiccati A C Q (b • 1) R p K ≤ b • (1 : Matrix n n ℝ) := by
      have hsum_step : expectedIntermittentRiccati A C Q (b • 1) R p K ≤
          b • L1 + Cnoise • (1 : Matrix n n ℝ) := by
        rw [expectedIntermittentRiccati_def, le_iff]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        have hrhs_eq : b • L1 + Cnoise • (1 : Matrix n n ℝ) =
            ∑ σ : Fin K → Bool, bernoulliPrefixProb p σ •
              (Φ σ * (b • 1) * (Φ σ)ᵀ + c σ • (1 : Matrix n n ℝ)) := by
          dsimp only [L1, Cnoise]
          rw [Finset.smul_sum, Finset.sum_smul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, smul_smul,
            mul_comm b (bernoulliPrefixProb p σ)]
        rw [hrhs_eq, ← Finset.sum_sub_distrib]
        refine posSemidef_sum Finset.univ fun σ _ ↦ ?_
        rw [← smul_sub]
        exact (le_iff.mp (hrec σ (b • 1) (PosSemidef.one.smul hb_nn))).smul
          (bernoulliPrefixProb_nonneg hp σ)
      have hL1_b : b • L1 ≤ (b * r) • (1 : Matrix n n ℝ) := by
        have h1 : L1 ≤ r • (1 : Matrix n n ℝ) := by
          simpa [r] using posSemidef_le_re_trace_smul_one hL1_psd
        rw [mul_comm b r, mul_smul, le_iff]
        have hsm := (le_iff.mp h1).smul hb_nn
        rwa [smul_sub, smul_comm b r] at hsm
      have hadd_b : (b * r) • (1 : Matrix n n ℝ) + Cnoise • (1 : Matrix n n ℝ) =
          b • (1 : Matrix n n ℝ) := by
        rw [← add_smul]; congr 1; dsimp only [b]; field_simp [(sub_pos.mpr hr_lt1).ne']; ring
      refine hsum_step.trans ?_
      rw [← hadd_b, le_iff, add_sub_add_right_eq_sub]
      exact le_iff.mp hL1_b
    exact isExpectedRiccatiBounded_zero_of_step_fixed_le A C (PosSemidef.one.smul hb_nn) hQ hR hp hK
      hstep_b
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨0, PosSemidef.zero, fun k ↦ by
      rw [Subsingleton.elim (0 - expectedIntermittentRiccati A C Q 0 R p k) 0]
      exact PosSemidef.zero⟩

/-- **Openness of the bounded-covariance arrival-probability set at `P₀ = 0`**: under
controllability of `(A, covSqrt Q)`, if `IsExpectedRiccatiBounded A C Q 0 R p₀` holds at
`p₀ ∈ (0, 1)`, then there exists `p₁ ∈ (0, p₀)` such that `IsExpectedRiccatiBounded A C Q 0 R p`
holds for all `p ∈ [p₁, 1]`. -/
theorem isExpectedRiccatiBounded_zero_Ioo_open (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hctrl : IsControllable A (covSqrt Q)) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hbdd0 : IsExpectedRiccatiBounded A C Q 0 R p₀) :
    ∃ p₁ ∈ Set.Ioo (0 : ℝ) p₀, ∀ p ∈ Set.Icc p₁ 1, IsExpectedRiccatiBounded A C Q 0 R p := by
  obtain ⟨K, hK, htr⟩ := exists_expectedGBarRiccati_trace_lt_of_isExpectedRiccatiBounded_zero A C hQ
    hR hctrl hp₀ hbdd0 (show (0 : ℝ) < 1 / 2 by norm_num)
  have hcont : Continuous fun p : ℝ ↦ (expectedGBarRiccati A C 1 p K).trace :=
    continuous_finsetSum _ fun i _ ↦ (continuous_expectedGBarRiccati A C 1 K).matrix_elem i i
  have hopen : IsOpen {p : ℝ | (expectedGBarRiccati A C 1 p K).trace < 1} :=
    isOpen_lt hcont continuous_const
  have hp₀_mem : p₀ ∈ {p : ℝ | (expectedGBarRiccati A C 1 p K).trace < 1} :=
    htr.trans (by norm_num)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀_mem
  let p₁ : ℝ := max (p₀ / 2) (p₀ - ε / 2)
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le (half_pos hp₀.1) (le_max_left _ _)
  have hp₁_lt : p₁ < p₀ := max_lt (half_lt_self hp₀.1) (sub_lt_self p₀ (half_pos hε_pos))
  refine ⟨p₁, ⟨hp₁_pos, hp₁_lt⟩, fun p hp ↦ ?_⟩
  by_cases hp_le : p ≤ p₀
  · have hmem_ball : p ∈ Metric.ball p₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : p₀ - ε / 2 ≤ p₁ := le_max_right _ _
      constructor <;> linarith [hp.1]
    exact isExpectedRiccatiBounded_zero_of_expectedGBarRiccati_trace_lt_one A C hQ hR
      ⟨hp₁_pos.le.trans hp.1, hp.2⟩ hK (hε_ball hmem_ball)
  · push Not at hp_le
    exact isExpectedRiccatiBounded_mono_prob A C PosSemidef.zero hQ hR ⟨hp₀.1.le, hp₀.2.le⟩
      ⟨hp₁_pos.le.trans hp.1, hp.2⟩ hp_le.le hbdd0

/-- **Sinopoli's critical threshold theorem**: under controllability of `(A, covSqrt Q)` and
detectability of `(A, C)` with `Q.PosSemidef` and `R.PosDef`:
1. `uniformCriticalArrivalProb A C Q R < 1`;
2. for every `p > uniformCriticalArrivalProb A C Q R` in `[0, 1]` and every `P₀ ≥ 0`,
   `IsExpectedRiccatiBounded A C Q P₀ R p`;
3. for every `p ≤ uniformCriticalArrivalProb A C Q R` in `[0, 1]` with
   `0 < uniformCriticalArrivalProb A C Q R`, `¬ IsExpectedRiccatiBounded A C Q 0 R p`. -/
theorem sinopoli_critical_threshold (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hctrl : IsControllable A (covSqrt Q))
    (hdet : IsDetectable A C) :
    uniformCriticalArrivalProb A C Q R < 1 ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, uniformCriticalArrivalProb A C Q R < p →
      ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p) ∧
    (0 < uniformCriticalArrivalProb A C Q R →
      ∀ p ∈ Set.Icc (0 : ℝ) (uniformCriticalArrivalProb A C Q R),
        ¬ IsExpectedRiccatiBounded A C Q 0 R p) := by
  have hlt1 := uniformCriticalArrivalProb_lt_one_of_isDetectable A C hQ hR hdet
  have hne := boundedProbSet_nonempty_of_isDetectable A C hQ hR hdet
  refine ⟨hlt1, fun p hp hgt P₀ hP₀ ↦
    isExpectedRiccatiBounded_of_gt_uniformCriticalArrivalProb A C hQ hR hne hp hgt hP₀,
    fun hpc_pos p hp_le hbdd0 ↦ ?_⟩
  let pc := uniformCriticalArrivalProb A C Q R
  have hp_lt1 : p < 1 := hp_le.2.trans_lt hlt1
  by_cases hp0 : p = 0
  · subst hp0
    have hbdd_all : ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R 0 :=
      fun _ hP₀ ↦ isExpectedRiccatiBounded_of_zero_of_isControllable A C hQ hR
        hctrl ⟨le_rfl, zero_lt_one⟩ hbdd0 hP₀
    have hpc_le0 : pc ≤ 0 := by
      dsimp only [pc]; rw [uniformCriticalArrivalProb_def]
      exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨le_rfl, zero_le_one⟩, hbdd_all⟩
    linarith
  · have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hp_le.1 (Ne.symm hp0), hp_lt1⟩
    by_cases hp_eq : p = pc
    · subst hp_eq
      obtain ⟨p₁, hp₁_mem, hp₁_bdd⟩ := isExpectedRiccatiBounded_zero_Ioo_open A C hQ hR hctrl
        hp_Ioo hbdd0
      have hbdd_all : ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p₁ :=
        fun _ hP₀ ↦ isExpectedRiccatiBounded_of_zero_of_isControllable A C hQ hR
          hctrl ⟨hp₁_mem.1.le, hp₁_mem.2.trans hlt1⟩ (hp₁_bdd p₁ ⟨le_rfl, hp₁_mem.2.le.trans
            hlt1.le⟩) hP₀
      have hpc_le : pc ≤ p₁ := by
        dsimp only [pc]; rw [uniformCriticalArrivalProb_def]
        exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩
          ⟨⟨hp₁_mem.1.le, hp₁_mem.2.le.trans hlt1.le⟩, hbdd_all⟩
      linarith [hp₁_mem.2]
    · have hp_lt : p < pc := lt_of_le_of_ne hp_le.2 hp_eq
      have hbdd_all : ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p :=
        fun _ hP₀ ↦ isExpectedRiccatiBounded_of_zero_of_isControllable A C hQ hR
          hctrl ⟨hp_Ioo.1.le, hp_Ioo.2⟩ hbdd0 hP₀
      have hpc_le : pc ≤ p := by
        dsimp only [pc]; rw [uniformCriticalArrivalProb_def]
        exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩
          ⟨⟨hp_Ioo.1.le, hp_Ioo.2.le⟩, hbdd_all⟩
      linarith

/-- **Sinopoli's critical threshold theorem with spectral lower bound**: combines
`sinopoli_critical_threshold` with `sinopoli_lower_bound_real` to yield
`1 - ‖μ‖⁻¹ ^ 2 ≤ uniformCriticalArrivalProb A C Q R < 1` for every unstable eigenvalue
`μ ∈ spectrum ℂ (A.map Complex.ofRealHom)`. -/
theorem sinopoli_critical_threshold_of_spectrum (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hctrl : IsControllable A (covSqrt Q))
    (hdet : IsDetectable A C) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofRealHom))
    (hμ1 : 1 < ‖μ‖) :
    1 - ‖μ‖⁻¹ ^ 2 ≤ uniformCriticalArrivalProb A C Q R ∧
    uniformCriticalArrivalProb A C Q R < 1 ∧
    (∀ p ∈ Set.Icc (0 : ℝ) (1 - ‖μ‖⁻¹ ^ 2), ¬ IsExpectedRiccatiBounded A C Q 0 R p) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, uniformCriticalArrivalProb A C Q R < p →
      ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p) := by
  have hlb := sinopoli_lower_bound_real A C hQ hR hctrl hdet hμ hμ1
  have hct := sinopoli_critical_threshold A C hQ hR hctrl hdet
  have hpos_lb : 0 < 1 - ‖μ‖⁻¹ ^ 2 := by
    have h1 : ‖μ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
    have h2 : ‖μ‖⁻¹ ^ 2 < 1 := by nlinarith [inv_nonneg.mpr (zero_lt_one.trans hμ1).le]
    linarith
  exact ⟨hlb, hct.1, fun p hp ↦ hct.2.2 (hpos_lb.trans_le hlb) p ⟨hp.1, hp.2.trans hlb⟩,
    hct.2.1⟩

/-- **Sinopoli's critical threshold theorem in existential form**: if `(A, covSqrt Q)` is
controllable, `(A, C)` is detectable, and `A` is unstable (`¬ A.IsSchurStable`), then there exists
`p_c ∈ [0, 1)` such that:
1. for all `0 ≤ p ≤ p_c`, `∃ P₀ ≥ 0`, `¬ IsExpectedRiccatiBounded A C Q P₀ R p`;
2. for all `p_c < p ≤ 1` and all `P₀ ≥ 0`, `∃ M > 0` (`M.PosDef`), `∀ k, E[P_k] ≤ M`. -/
theorem theorem_lambdaCrit (A : Matrix n n ℝ) (C : Matrix m n ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hctrl : IsControllable A (covSqrt Q)) (hdet : IsDetectable A C)
    (hunst : ¬ A.IsSchurStable) :
    ∃ p_c ∈ Set.Ico (0 : ℝ) 1,
      (∀ p ∈ Set.Icc (0 : ℝ) p_c,
        ∃ P₀ : Matrix n n ℝ, P₀.PosSemidef ∧ ¬ IsExpectedRiccatiBounded A C Q P₀ R p) ∧
      (∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix n n ℝ, P₀.PosSemidef →
        ∃ M : Matrix n n ℝ, M.PosDef ∧
          ∀ k : ℕ, expectedIntermittentRiccati A C Q P₀ R p k ≤ M) := by
  let p_c := uniformCriticalArrivalProb A C Q R
  have hct := sinopoli_critical_threshold A C hQ hR hctrl hdet
  refine ⟨p_c, ⟨uniformCriticalArrivalProb_nonneg A C Q R, hct.1⟩, fun p hp ↦ ?_,
    fun p hp P₀ hP₀ ↦ ?_⟩
  · refine ⟨0, PosSemidef.zero, ?_⟩
    rcases (uniformCriticalArrivalProb_nonneg A C Q R).eq_or_lt with h0 | hpos
    · have hp0 : p = 0 := le_antisymm (hp.2.trans h0.symm.le) hp.1
      subst hp0; exact not_isExpectedRiccatiBounded_zero_of_not_isSchurStable A C R hQ hctrl hunst
    · exact hct.2.2 hpos p hp
  · obtain ⟨M₀, hM₀_psd, hM₀⟩ :=
      hct.2.1 p ⟨(uniformCriticalArrivalProb_nonneg A C Q R).trans hp.1.le, hp.2⟩ hp.1 P₀ hP₀
    refine ⟨1 + M₀, PosDef.one.add_posSemidef hM₀_psd, fun k ↦ ?_⟩
    rw [le_iff, show 1 + M₀ - expectedIntermittentRiccati A C Q P₀ R p k =
      1 + (M₀ - expectedIntermittentRiccati A C Q P₀ R p k) by abel]
    exact (PosDef.one.add_posSemidef (hM₀ k)).posSemidef

end CriticalThreshold

end Papers.arxiv_1005_2442
