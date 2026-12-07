module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Shutty, Mary Wootters, "Low-bandwidth
   recovery of linear functions of Reed-Solomon-encoded data", arXiv:2107.11847 (v1),
   https://arxiv.org/abs/2107.11847, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.117. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11847.RSFramework

import Mathlib.LinearAlgebra.Lagrange

/-!
# Low-Bandwidth Evaluation Schemes for Full-Alphabet Reed–Solomon Codes

This module formalizes Section 5 (`proofs.tex`) of Shutty and Wootters (*Low-bandwidth recovery of
linear functions of Reed-Solomon-encoded data*, `arXiv:2107.11847v1`):

1. **Full-alphabet good-triple construction (`isGoodTuple_of_fullAlphabet_window`)**: for a
   bijective evaluation map `α : ι → F` (`n = Q = q^t`, `t ≥ 2`) and any integer `1 ≤ y < q`,
   the triple `(d, jMin, jMax) = (y q^{t-1}, y q^{t-2} + 1, Q - k)` is good (Definition 8) for
   the `[Q, k]` Reed–Solomon code whenever `1 ≤ k` and `k + y q^{t-2} + 1 ≤ Q`.
2. **Rate-approaching-`1/2` scheme (`rateHalf_isGoodTuple`, `exists_evaluationScheme_rateHalf`)**:
   formalization of Theorem 12, achieving bandwidth `n ⌈log_2 q⌉` for any Reed–Solomon
   code of length `n = Q = q^t` (`t ≥ 2`) and dimension `k ≤ Q (⌊q/2⌋ / q) (1 - 1/q)`.
3. **High-rate fault-tolerant scheme up to the Singleton bound (`delta_ge_useful`,
   `mainScheme_isGoodTuple`, `exists_consistent_decomposition`,
   `exists_faultTolerantEvaluationScheme_main`)**: formalization of Claim 14, Claim 15, Claim 16,
   and Theorem 13, decomposing any linear functional into `s`
   windowed functionals with `I`-vanishing consistent polynomials constructed via Lagrange
   interpolation, tolerating failures in any `I` of size `|I| < γ n` with bandwidth at most
   `(n - |I|) (1 / (ε - δ)) ⌈log_2 q⌉`.

Shortened Reed–Solomon codes (Remark 8, `proofs.tex:89-94`), Theorem 3 (`intro.tex:90-96`), and
concrete non-vacuity witnesses live in `Papers.arxiv_2107_11847.AsymptoticAndShortened`.

## Main declarations

* `Papers.arxiv_2107_11847.isGoodTuple_of_fullAlphabet_window`: shared good-triple construction on
  `F_Q` (`Q = q^t`, `t ≥ 2`).
* `Papers.arxiv_2107_11847.exists_evaluationScheme_rateHalf`: Theorem 12.
* `Papers.arxiv_2107_11847.delta_ge_useful`: Claim 14.
* `Papers.arxiv_2107_11847.mainScheme_isGoodTuple`: Claim 15.
* `Papers.arxiv_2107_11847.exists_consistent_decomposition`: Claim 16.
* `Papers.arxiv_2107_11847.exists_faultTolerantEvaluationScheme_main`: Theorem 13.

## Source correspondence

* `proofs.tex:4-63` (Theorem 12): `rateHalf_isGoodTuple`,
  `exists_evaluationScheme_rateHalf`.
* `proofs.tex:101-114` (Claim 14): `delta_ge_useful`.
* `proofs.tex:118-195` (Claim 15): `mainScheme_isGoodTuple`.
* `proofs.tex:197-263` (Claim 16): `exists_consistent_decomposition`.
* `proofs.tex:68-82, 265-289` (Theorem 13): `exists_faultTolerantEvaluationScheme_main`.

## Formalization notes

* **`proofs.tex:62` (end of proof of Theorem 12)**: writes `n ⌊log q⌋` where Theorem 12
  (`proofs.tex:8`) and Theorem 11 give `n ⌈log_2 q⌉`.
* **`proofs.tex:142` (proof of Claim 15)**: `"For all q ≤ r ≤ s"` is a typographical slip for
  `"For all 1 ≤ r ≤ s"`.
-/

public section

open Finset Function Matrix Polynomial Submodule TauCeti
open scoped Matrix

namespace Papers.arxiv_2107_11847

/-! ### Shared Full-Alphabet Good-Triple Construction -/

section FullAlphabetWindow

private lemma card_eq_pow_finrank_of_bijective
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Bijective α) :
    Fintype.card ι = Fintype.card B ^ Module.finrank B F := by
  let _ : Fintype F := Fintype.ofBijective α hα
  have hF : Fintype.card F = Fintype.card B ^ Module.finrank B F := by
    simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := B) (V := F)
  rw [Fintype.card_congr (Equiv.ofBijective α hα), hF]

private lemma linearIndependent_grsVandermonde_row
    {F ι : Type*} [Field F] [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    LinearIndependent F (grsVandermonde α 1 k).row := by
  rw [linearIndependent_iff']
  intro s g hg r hr
  have h0 : reedSolomonEncode α k (fun i : Fin k ↦ if i ∈ s then g i else 0) = 0 := by
    ext j
    rw [reedSolomonEncode_apply, Pi.zero_apply]
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, grsVandermonde_apply,
      Pi.one_apply, Units.val_one, one_mul, smul_eq_mul, Pi.zero_apply] at hj
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [hi])]
    simpa [mul_comm] using hj
  have hfun := injective_reedSolomonEncode hα hk
    (h0.trans (reedSolomonEncode α k).map_zero.symm)
  have hr_eq := congrFun hfun r
  simpa [hr] using hr_eq

/-- For a bijective evaluation map `α : ι → F` onto a finite field `F` of size `Q = q^t`
(`q = |B|`, `t = [F : B] ≥ 2`) and any integer `1 ≤ y < q`, the triple
`(jMin, jMax, d) = (y * q^{t-2} + 1, Q - k, y * q^{t-1})` is good for the `[Q, k]` Reed–Solomon
code whenever `1 ≤ k` and `k + y * q^{t-2} + 1 ≤ Q`. -/
theorem isGoodTuple_of_fullAlphabet_window
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Bijective α)
    (ht : 2 ≤ Module.finrank B F)
    {k y : ℕ} (hk1 : 1 ≤ k) (hy1 : 1 ≤ y) (hyq : y < Fintype.card B)
    (hk_bound : k + y * Fintype.card B ^ (Module.finrank B F - 2) + 1 ≤
      Fintype.card B ^ Module.finrank B F) :
    let q := Fintype.card B
    let t := Module.finrank B F
    let Q := q ^ t
    IsGoodTuple B F α k (y * q ^ (t - 2) + 1) (Q - k) (y * q ^ (t - 1)) := by
  classical
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := q ^ t
  let _ : Fintype F := Fintype.ofBijective α hα
  have hcard_ι : Fintype.card ι = Q := card_eq_pow_finrank_of_bijective hα
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hcard_F : Fintype.card F = Q := by
    rw [← Fintype.card_congr (Equiv.ofBijective α hα), hcard_ι]
  have hQ2 : 2 ≤ Q := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hm_pos : 0 < Q - 1 := by omega
  have ht1 : t - 1 = (t - 2) + 1 := by omega
  have hpow_rel : q ^ (t - 1) = q ^ (t - 2) * q := by rw [ht1, pow_succ]
  have hpow_t2_pos : 1 ≤ q ^ (t - 2) := Nat.one_le_pow _ _ (by omega)
  have hpow_t1_pos : 1 ≤ q ^ (t - 1) := Nat.one_le_pow _ _ (by omega)
  have hd_lt_Q : y * q ^ (t - 1) < Q := by
    have hQ_eq : q ^ t = q * q ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      rw [pow_succ']
    change y * q ^ (t - 1) < q ^ t
    rw [hQ_eq]
    exact Nat.mul_lt_mul_of_pos_right hyq hpow_t1_pos
  have hle_d : y * q ^ (t - 2) + 1 ≤ y * q ^ (t - 1) := by
    have h1 : 1 ≤ y * q ^ (t - 2) := Nat.mul_pos hy1 hpow_t2_pos
    have h2 : y * q ^ (t - 2) * 2 ≤ y * q ^ (t - 2) * q := Nat.mul_le_mul_left _ hq2
    rw [hpow_rel, ← mul_assoc]
    omega
  refine
    { jMin_pos := by omega
      jMin_le_jMax := by omega
      jMin_le_d := hle_d
      d_lt := by rw [hcard_ι]; exact hd_lt_Q
      jMax_add_lt := by rw [hcard_ι]; omega
      no_sigma_mem := ?_
      mem_sigma_zero := ?_ }
  · intro i hi1 hit j hj
    rw [Finset.mem_Icc] at hj
    rw [sigma_of_bijective hα q i j, hcard_F, Finset.mem_singleton]
    intro hmod_eq
    have hj_pos : 0 < j := by omega
    have hjqi_pos : 0 < j * q ^ i := Nat.mul_pos hj_pos (pow_pos (by omega) i)
    have hcong1 : y * q ^ (t - 1) ≡ j * q ^ i [MOD (Q - 1)] :=
      ((modStar_eq_iff_of_pos hjqi_pos hm_pos).mp hmod_eq.symm).2.2
    have hQ_mod : Q ≡ 1 [MOD (Q - 1)] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ Q)).mpr dvd_rfl).symm
    have hcong2 : (y * q ^ (t - 1)) * q ^ (t - i) ≡ (j * q ^ i) * q ^ (t - i) [MOD (Q - 1)] :=
      hcong1.mul_right _
    have hlhs : (y * q ^ (t - 1)) * q ^ (t - i) ≡ y * q ^ (t - i - 1) [MOD (Q - 1)] := by
      have hexp : (t - 1) + (t - i) = (t - i - 1) + t := by omega
      calc
        (y * q ^ (t - 1)) * q ^ (t - i) = y * (q ^ (t - 1) * q ^ (t - i)) := by ring
        _ = y * q ^ ((t - 1) + (t - i)) := by rw [← pow_add]
        _ = y * q ^ ((t - i - 1) + t) := by rw [hexp]
        _ = (y * q ^ (t - i - 1)) * Q := by rw [pow_add]; dsimp only [Q]; ring
        _ ≡ (y * q ^ (t - i - 1)) * 1 [MOD (Q - 1)] := hQ_mod.mul_left _
        _ = y * q ^ (t - i - 1) := by ring
    have hrhs : (j * q ^ i) * q ^ (t - i) ≡ j [MOD (Q - 1)] := by
      calc
        (j * q ^ i) * q ^ (t - i) = j * (q ^ i * q ^ (t - i)) := by ring
        _ = j * q ^ (i + (t - i)) := by rw [← pow_add]
        _ = j * Q := by rw [Nat.add_sub_of_le (by omega)]
        _ ≡ j * 1 [MOD (Q - 1)] := hQ_mod.mul_left _
        _ = j := by ring
    have hcong3 : y * q ^ (t - i - 1) ≡ j [MOD (Q - 1)] := hlhs.symm.trans (hcong2.trans hrhs)
    have hsmall_le : y * q ^ (t - i - 1) ≤ y * q ^ (t - 2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_d : y * q ^ (t - 2) < y * q ^ (t - 1) := by omega
    have hsmall_lt : y * q ^ (t - i - 1) < Q - 1 := by
      calc
        y * q ^ (t - i - 1) ≤ y * q ^ (t - 2) := hsmall_le
        _ < y * q ^ (t - 1) := hlt_d
        _ ≤ Q - 1 := by omega
    have hsmall_pos : 0 < y * q ^ (t - i - 1) :=
      Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    have hj_ne : j ≠ Q - 1 := by
      intro hjeq
      rw [Nat.ModEq, Nat.mod_eq_of_lt hsmall_lt, hjeq, Nat.mod_self] at hcong3
      omega
    have hj_lt : j < Q - 1 := by omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hsmall_lt, Nat.mod_eq_of_lt hj_lt] at hcong3
    omega
  · refine ⟨y * q ^ (t - 1), Finset.mem_Icc.mpr ⟨hle_d, by omega⟩, ?_⟩
    have hd_lt_n : y * q ^ (t - 1) < Fintype.card ι := by rw [hcard_ι]; exact hd_lt_Q
    rw [sigma_zero_of_lt α q hd_lt_n, Finset.mem_singleton]

end FullAlphabetWindow

/-! ### Rate-Approaching-`1/2` Scheme (Theorem 12) -/

section RateHalf

private lemma rateHalf_k_le_nat {q t k : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (hk_rate : (k : ℝ) ≤ (q ^ t : ℕ) * (((q / 2 : ℕ) : ℝ) / q) * (1 - 1 / (q : ℝ))) :
    k ≤ (q / 2) * (q - 1) * q ^ (t - 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos hq_pos
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hmul : (k : ℝ) * (q : ℝ) ^ 2 ≤ ((q ^ t : ℕ) : ℝ) * ((q / 2 : ℕ) : ℝ) * ((q : ℝ) - 1) := by
    calc
      (k : ℝ) * (q : ℝ) ^ 2 ≤
          (q ^ t : ℕ) * (((q / 2 : ℕ) : ℝ) / q) * (1 - 1 / (q : ℝ)) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hk_rate (le_of_lt hq2_pos)
      _ = ((q ^ t : ℕ) : ℝ) * ((q / 2 : ℕ) : ℝ) * ((q : ℝ) - 1) := by field_simp [hq_ne]
  have hqt_split : q ^ t = q ^ (t - 2) * q ^ 2 := by
    conv_lhs => rw [show t = (t - 2) + 2 by omega]
    rw [pow_add]
  rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ q), hqt_split] at hmul
  have hmul' : (k : ℝ) * (q : ℝ) ^ 2 ≤
      (((q / 2) * (q - 1) * q ^ (t - 2) : ℕ) : ℝ) * (q : ℝ) ^ 2 := by
    push_cast at hmul ⊢
    linarith
  exact Nat.cast_le.mp (le_of_mul_le_mul_right hmul' hq2_pos)

/-- Good-triple verification for Theorem 12: for `Q = q^t` (`t ≥ 2`) and
`1 ≤ k ≤ Q * (⌊q/2⌋ / q) * (1 - 1/q)`, `(⌊q/2⌋ q^{t-2} + 1, Q - k, ⌊q/2⌋ q^{t-1})` is good. -/
theorem rateHalf_isGoodTuple
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Bijective α)
    (ht : 2 ≤ Module.finrank B F)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_rate : (k : ℝ) ≤ (Fintype.card B ^ Module.finrank B F : ℕ) *
      (((Fintype.card B / 2 : ℕ) : ℝ) / Fintype.card B) * (1 - 1 / (Fintype.card B : ℝ))) :
    let q := Fintype.card B
    let t := Module.finrank B F
    let Q := q ^ t
    IsGoodTuple B F α k ((q / 2) * q ^ (t - 2) + 1) (Q - k) ((q / 2) * q ^ (t - 1)) := by
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := q ^ t
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hk_nat := rateHalf_k_le_nat hq2 ht hk_rate
  have hQ_expand : q ^ t = q * q ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ']
  have hpow_rel : q ^ (t - 1) = q ^ (t - 2) * q := by
    rw [show t - 1 = (t - 2) + 1 by omega, pow_succ]
  have hk_bound : k + (q / 2) * q ^ (t - 2) + 1 ≤ Q := by
    have hpow_pos : 1 ≤ q ^ (t - 2) := Nat.one_le_pow _ _ (by omega)
    have h2 : (q / 2) * (q - 1) * q ^ (t - 2) + (q / 2) * q ^ (t - 2) =
        (q / 2) * q * q ^ (t - 2) := by
      zify [show 1 ≤ q by omega]
      ring
    have h3 : (q / 2) * q * q ^ (t - 2) + 1 ≤ q ^ t := by
      rw [hQ_expand, hpow_rel]
      have h4 : (q / 2) * q * q ^ (t - 2) = ((q / 2) * q ^ (t - 2)) * q := by ring
      have h5 : (q / 2) * q ^ (t - 2) + 1 ≤ q * q ^ (t - 2) := by
        have : q / 2 + 1 ≤ q := by omega
        calc
          (q / 2) * q ^ (t - 2) + 1 ≤ (q / 2) * q ^ (t - 2) + q ^ (t - 2) := by omega
          _ = (q / 2 + 1) * q ^ (t - 2) := by ring
          _ ≤ q * q ^ (t - 2) := Nat.mul_le_mul_right _ this
      calc
        (q / 2) * q * q ^ (t - 2) + 1 ≤ ((q / 2) * q ^ (t - 2) + 1) * q := by
          rw [h4, add_mul, one_mul]
          omega
        _ ≤ (q * q ^ (t - 2)) * q := Nat.mul_le_mul_right _ h5
        _ = q * (q ^ (t - 2) * q) := by ring
    omega
  exact isGoodTuple_of_fullAlphabet_window hα ht hk1 (by omega) (by omega) hk_bound

/-- **Theorem 12**: let `Q = q^t` with `q = |B|` and `t = [F : B] ≥ 2`, and let
`k ≤ Q * (⌊q/2⌋ / q) * (1 - 1/q)`. For the full-alphabet Reed–Solomon code `reedSolomonEncode α k`
(`α : ι → F` bijective, `n = Q`) and the class `linearFunctionFamily Set.univ` of all linear
functionals `F^k → F`, there exists an evaluation scheme with bandwidth at most `n * ⌈log_2 q⌉`. -/
theorem exists_evaluationScheme_rateHalf
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Bijective α)
    (ht : 2 ≤ Module.finrank B F)
    {k : ℕ}
    (hk_rate : (k : ℝ) ≤ (Fintype.card B ^ Module.finrank B F : ℕ) *
      (((Fintype.card B / 2 : ℕ) : ℝ) / Fintype.card B) * (1 - 1 / (Fintype.card B : ℝ))) :
    HasEvaluationScheme (reedSolomonEncode α k) (linearFunctionFamily Set.univ)
      ((Fintype.card ι * Nat.clog 2 (Fintype.card B) : ℕ) : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact (hasFaultTolerantEvaluationScheme_zero_dim (reedSolomonEncode α 0)
      (Nat.cast_nonneg _) (∅ : Set ι)).hasEvaluationScheme
  let _ : Fintype F := Fintype.ofBijective α hα
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := q ^ t
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hgood := rateHalf_isGoodTuple hα ht hk1 hk_rate
  have hkn : k ≤ Fintype.card ι := by have := hgood.jMax_add_lt; omega
  let ζ : Module.Basis (Fin t) B F := Module.finBasisOfFinrankEq B F rfl
  have hk_nat := rateHalf_k_le_nat hq2 ht hk_rate
  have hP_win : ∀ p ∈ (Set.univ : Set (Fin k → F)), ∀ ℓ : Fin k, p ℓ ≠ 0 →
      ellMin (Q - k) ((q / 2) * q ^ (t - 1)) ≤ (ℓ : ℕ) ∧
      (ℓ : ℕ) ≤ ellMax k ((q / 2) * q ^ (t - 2) + 1) ((q / 2) * q ^ (t - 1)) := by
    intro _ _ ℓ _
    have hdiff : (q / 2) * q ^ (t - 1) - (q / 2) * q ^ (t - 2) =
        (q / 2) * (q - 1) * q ^ (t - 2) := by
      have hadd_eq : (q / 2) * (q - 1) * q ^ (t - 2) + (q / 2) * q ^ (t - 2) =
          (q / 2) * q ^ (t - 1) := by
        rw [show t - 1 = (t - 2) + 1 by omega, pow_succ, ← add_mul]
        nth_rw 2 [← mul_one (q / 2)]
        rw [← mul_add, Nat.sub_add_cancel (by omega : 1 ≤ q)]
        ring
      exact Nat.sub_eq_of_eq_add hadd_eq.symm
    have hk_le_d : k ≤ (q / 2) * q ^ (t - 1) := by
      have h1 : (q / 2) * (q - 1) * q ^ (t - 2) ≤ (q / 2) * q * q ^ (t - 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le q 1))
      rw [show t - 1 = (t - 2) + 1 by omega, pow_succ]
      have : (q / 2) * q * q ^ (t - 2) = (q / 2) * (q ^ (t - 2) * q) := by ring
      omega
    have h2 : 2 * ((q / 2) * q ^ (t - 1)) ≤ Q := by
      have hQ_eq : q ^ t = q * q ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        rw [pow_succ']
      change 2 * ((q / 2) * q ^ (t - 1)) ≤ q ^ t
      rw [hQ_eq, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_div_le q 2)
    refine ⟨?_, ?_⟩
    · rw [ellMin_def]; omega
    · rw [ellMax_def]
      have hk_le_sub : k ≤ (q / 2) * q ^ (t - 1) - (q / 2) * q ^ (t - 2) := by
        rw [hdiff]; exact hk_nat
      exact le_min (Nat.le_pred_of_lt ℓ.2) (by omega)
  obtain ⟨φ, hφ⟩ :=
    exists_linearEvaluationScheme_of_isGoodTuple hα.injective ζ hk1 hkn hgood hP_win
  rw [← linearEncode_grsVandermonde_one]
  exact evaluationScheme_of_providesLinearEvaluationScheme
    (linearIndependent_grsVandermonde_row hα.injective hkn) hφ

end RateHalf

/-! ### High-Rate Fault-Tolerant Scheme (Claim 14, Claim 15, Claim 16, Theorem 13) -/

section MainTheorem

/-- **Claim 14**: if `q ≥ 2`, `ε ≥ δ ≥ γ + 1 / q`, and `γ > 0`, then
`δ ≥ (1 - ε) / (q - 1) + γ / (1 - 1 / q)`. -/
theorem delta_ge_useful {q : ℕ} (hq : 2 ≤ q) {ε γ δ : ℝ}
    (hδ_ge : γ + 1 / (q : ℝ) ≤ δ) (hεδ : δ ≤ ε) :
    (1 - ε) / ((q : ℝ) - 1) + γ / (1 - 1 / (q : ℝ)) ≤ δ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    linarith
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hq1_pos
  have h1q_ne : 1 - 1 / (q : ℝ) ≠ 0 := by
    have : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hq_ne]
    rw [this]
    exact div_ne_zero hq1_ne hq_ne
  have hstep1 : γ + 1 / (q : ℝ) =
      (1 - 1 / (q : ℝ) - γ) / ((q : ℝ) - 1) + γ / (1 - 1 / (q : ℝ)) := by
    field_simp [hq_ne, hq1_ne, h1q_ne]
    ring
  have hnum : 1 - ε ≤ 1 - 1 / (q : ℝ) - γ := by linarith
  have hdiv : (1 - ε) / ((q : ℝ) - 1) ≤ (1 - 1 / (q : ℝ) - γ) / ((q : ℝ) - 1) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hq1_pos)
  linarith

/-- **Claim 15**: for `Q = q^t` (`t ≥ 2`), `0 < γ < δ < ε`, `δ ≥ γ + 1/q`,
`m = (ε - δ) q ∈ ℕ`, `1 ≤ k ≤ Q (1 - ε)`, and `s` the largest integer with `s < 1 / (ε - δ)`,
setting `y_r = m (r + 1)` (`r < s`), `d_r = y_r q^{t-1}`, `jMin_r = y_r q^{t-2} + 1`, and
`jMax_r = Q - k` yields:
1. `(jMin_r, jMax_r, d_r)` is good for all `r < s`;
2. `d_0 ≤ jMax_0`;
3. `d_{s-1} - jMin_{s-1} ≥ k - 1 + Q γ`;
4. `(d_r - jMin_r) - (d_{r+1} - jMax_{r+1}) ≥ Q γ - 1` for all `r + 1 < s`. -/
theorem mainScheme_isGoodTuple
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Bijective α)
    (ht : 2 ≤ Module.finrank B F)
    {ε γ δ : ℝ} (hγ : 0 < γ) (hδ_ge : γ + 1 / (Fintype.card B : ℝ) ≤ δ) (hεδ : δ < ε)
    {m : ℕ} (hm_eq : (ε - δ) * (Fintype.card B : ℝ) = m)
    {k s : ℕ} (hk1 : 1 ≤ k)
    (hk_le : (k : ℝ) ≤ (Fintype.card B ^ Module.finrank B F : ℕ) * (1 - ε))
    (hs_lt : (s : ℝ) < 1 / (ε - δ)) (hs_ge : 1 / (ε - δ) - 1 ≤ (s : ℝ)) :
    let q := Fintype.card B
    let t := Module.finrank B F
    let Q := q ^ t
    let d : ℕ → ℕ := fun r ↦ m * (r + 1) * q ^ (t - 1)
    let jMin : ℕ → ℕ := fun r ↦ m * (r + 1) * q ^ (t - 2) + 1
    let jMax : ℕ → ℕ := fun _ ↦ Q - k
    (∀ r < s, IsGoodTuple B F α k (jMin r) (jMax r) (d r)) ∧
      d 0 ≤ jMax 0 ∧
      ((k - 1 : ℕ) : ℝ) + (Q : ℝ) * γ ≤ ((d (s - 1) - jMin (s - 1) : ℕ) : ℝ) ∧
      ∀ r, r + 1 < s →
        (Q : ℝ) * γ - 1 ≤ ((d r - jMin r : ℕ) : ℝ) - ((d (r + 1) : ℝ) - (jMax (r + 1) : ℝ)) := by
  classical
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := q ^ t
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) t)
  have hεδ_pos : 0 < ε - δ := sub_pos.mpr hεδ
  have hm_eq' : (ε - δ) * (q : ℝ) = m := hm_eq
  have hδ_ge' : γ + 1 / (q : ℝ) ≤ δ := hδ_ge
  have hk_le' : (k : ℝ) ≤ (Q : ℝ) * (1 - ε) := hk_le
  have hm_pos : 1 ≤ m := (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_pos hεδ_pos hq_pos])
  have hQ1 : (Q : ℝ) = (q : ℝ) * ((q ^ (t - 1) : ℕ) : ℝ) := by
    have : q ^ t = q * q ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      rw [pow_succ']
    change ((q ^ t : ℕ) : ℝ) = _
    rw [this, Nat.cast_mul]
  have hy_lt_q : ∀ r < s, m * (r + 1) < q := by
    intro r hr
    have hr1_le_s : ((r + 1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (by omega)
    have hmul_lt : ((m * (r + 1) : ℕ) : ℝ) < (q : ℝ) := by
      rw [Nat.cast_mul, ← hm_eq']
      calc
        (ε - δ) * (q : ℝ) * ((r + 1 : ℕ) : ℝ) ≤ (ε - δ) * (q : ℝ) * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hr1_le_s (mul_nonneg (le_of_lt hεδ_pos) (le_of_lt hq_pos))
        _ < (ε - δ) * (q : ℝ) * (1 / (ε - δ)) :=
          mul_lt_mul_of_pos_left hs_lt (mul_pos hεδ_pos hq_pos)
        _ = (q : ℝ) := by field_simp [ne_of_gt hεδ_pos]
    exact Nat.cast_lt.mp hmul_lt
  have hk_bound : ∀ r < s, k + m * (r + 1) * q ^ (t - 2) + 1 ≤ Q := by
    intro r hr
    have hyq := hy_lt_q r hr
    have hpow_t2_pos : 1 ≤ q ^ (t - 2) := Nat.one_le_pow _ _ (by omega)
    have hy_step : m * (r + 1) * q ^ (t - 2) + 1 ≤ q ^ (t - 1) := by
      have h1 : m * (r + 1) + 1 ≤ q := by omega
      have h2 : q ^ (t - 1) = q * q ^ (t - 2) := by
        rw [show t - 1 = (t - 2) + 1 by omega, pow_succ']
      calc
        m * (r + 1) * q ^ (t - 2) + 1 ≤ m * (r + 1) * q ^ (t - 2) + q ^ (t - 2) := by omega
        _ = (m * (r + 1) + 1) * q ^ (t - 2) := by ring
        _ ≤ q * q ^ (t - 2) := Nat.mul_le_mul_right _ h1
        _ = q ^ (t - 1) := h2.symm
    have hk_le_sub : k + q ^ (t - 1) ≤ Q := by
      have hreal : ((k + q ^ (t - 1) : ℕ) : ℝ) ≤ (Q : ℝ) := by
        rw [Nat.cast_add]
        have h1 : (k : ℝ) ≤ (Q : ℝ) * (1 - ε) := hk_le'
        have h2 : ε ≥ 1 / (q : ℝ) := by linarith
        have h3 : ((q ^ (t - 1) : ℕ) : ℝ) = (Q : ℝ) / (q : ℝ) := by
          rw [hQ1]; field_simp [hq_ne]
        calc
          (k : ℝ) + ((q ^ (t - 1) : ℕ) : ℝ) ≤ (Q : ℝ) * (1 - ε) + (Q : ℝ) / (q : ℝ) := by linarith
          _ ≤ (Q : ℝ) * (1 - 1 / (q : ℝ)) + (Q : ℝ) / (q : ℝ) := by nlinarith
          _ = (Q : ℝ) := by ring
      exact Nat.cast_le.mp hreal
    omega
  have hδ_pos : 0 < δ := by
    have : 0 < 1 / (q : ℝ) := one_div_pos.mpr hq_pos
    linarith [hδ_ge', hγ]
  have hδQ_pos : 0 < δ * (Q : ℝ) := mul_pos hδ_pos hQ_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    exact isGoodTuple_of_fullAlphabet_window hα ht hk1
      (Nat.mul_pos hm_pos (Nat.succ_pos r)) (hy_lt_q r hr) (hk_bound r hr)
  · have hd0 : ((m * (0 + 1) * q ^ (t - 1) : ℕ) : ℝ) = (ε - δ) * (Q : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, ← hm_eq', hQ1]
      push_cast
      ring
    have hk_le_exp : (k : ℝ) ≤ (Q : ℝ) - ε * (Q : ℝ) := by
      linarith [hk_le', show (Q : ℝ) * (1 - ε) = (Q : ℝ) - ε * (Q : ℝ) by ring]
    have hd0_exp : ((m * (0 + 1) * q ^ (t - 1) : ℕ) : ℝ) = ε * (Q : ℝ) - δ * (Q : ℝ) := by
      linarith [hd0, show (ε - δ) * (Q : ℝ) = ε * (Q : ℝ) - δ * (Q : ℝ) by ring]
    have hk_sub : k + m * (0 + 1) * q ^ (t - 1) ≤ Q :=
      (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_add]; linarith [hk_le_exp, hd0_exp, hδQ_pos])
    dsimp only
    omega
  · have hs_pos : 1 ≤ s := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hε_lt_one : ε < 1 := by
        nlinarith [hk_le', hQ_pos, hk_pos]
      have h1_lt : 1 < 1 / (ε - δ) := by
        rw [one_lt_div hεδ_pos]
        linarith
      exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
    have huseful := delta_ge_useful hq2 hδ_ge' (le_of_lt hεδ)
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2; linarith
    have h1q_pos : (0 : ℝ) < 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (Nat.cast_le.mpr hq2)
      linarith
    have hstep_useful : 1 - ε + γ ≤ (1 - ε + δ) * (1 - 1 / (q : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right huseful (le_of_lt h1q_pos)
      have hid : ((1 - ε) / ((q : ℝ) - 1) + γ / (1 - 1 / (q : ℝ))) * (1 - 1 / (q : ℝ)) =
          (1 - ε) / (q : ℝ) + γ := by
        field_simp [hq_ne, ne_of_gt hq1_pos, ne_of_gt h1q_pos]
      rw [hid] at hmul
      have hid2 : (1 - ε + δ) * (1 - 1 / (q : ℝ)) - (1 - ε + γ) =
          δ * (1 - 1 / (q : ℝ)) - ((1 - ε) / (q : ℝ) + γ) := by
        field_simp [hq_ne]; ring
      linarith [hmul, hid2]
    have hpow_le : q ^ (t - 2) ≤ q ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsub_nat : m * (s - 1 + 1) * q ^ (t - 1) - (m * (s - 1 + 1) * q ^ (t - 2) + 1) =
        m * s * (q ^ (t - 1) - q ^ (t - 2)) - 1 := by
      rw [Nat.sub_add_cancel hs_pos, ← Nat.sub_sub, ← Nat.mul_sub]
    have hpow_diff : ((q ^ (t - 1) - q ^ (t - 2) : ℕ) : ℝ) =
        ((Q : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ)) := by
      have hQ2 : ((q ^ (t - 1) : ℕ) : ℝ) = (q : ℝ) * ((q ^ (t - 2) : ℕ) : ℝ) := by
        have : q ^ (t - 1) = q * q ^ (t - 2) := by rw [show t - 1 = (t - 2) + 1 by omega, pow_succ']
        rw [this, Nat.cast_mul]
      rw [Nat.cast_sub hpow_le]
      field_simp [hq_ne]
      rw [hQ1, hQ2]
      ring
    have hms_ge1 : 1 ≤ m * s * (q ^ (t - 1) - q ^ (t - 2)) := by
      have hpow_sub_pos : 1 ≤ q ^ (t - 1) - q ^ (t - 2) := by
        have h1 : q ^ (t - 1) = q ^ (t - 2) * q := by
          rw [show t - 1 = (t - 2) + 1 by omega, pow_succ', mul_comm]
        have h2 : 1 ≤ q ^ (t - 2) := Nat.one_le_pow _ _ (by omega)
        have h3 : q ^ (t - 2) * 2 ≤ q ^ (t - 2) * q := Nat.mul_le_mul_left _ hq2
        omega
      exact Nat.mul_pos (Nat.mul_pos hm_pos hs_pos) hpow_sub_pos
    rw [hsub_nat, Nat.cast_sub hms_ge1, Nat.cast_sub hk1, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_one, hpow_diff]
    have hms_real : (m : ℝ) * (s : ℝ) ≥ (1 - ε + δ) * (q : ℝ) := by
      rw [← hm_eq']
      have h2 : ((ε - δ) * (q : ℝ)) * (1 / (ε - δ) - 1) ≤ ((ε - δ) * (q : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_left hs_ge (mul_nonneg (le_of_lt hεδ_pos) (le_of_lt hq_pos))
      have h3 : ((ε - δ) * (q : ℝ)) * (1 / (ε - δ) - 1) = (1 - ε + δ) * (q : ℝ) := by
        field_simp [ne_of_gt hεδ_pos]; ring
      linarith
    have hprod_ge : ((m : ℝ) * (s : ℝ)) * (((Q : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ))) ≥
        ((1 - ε + δ) * (q : ℝ)) * (((Q : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ))) :=
      mul_le_mul_of_nonneg_right hms_real (by positivity)
    have hsimpl : ((1 - ε + δ) * (q : ℝ)) * (((Q : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ))) =
        (Q : ℝ) * ((1 - ε + δ) * (1 - 1 / (q : ℝ))) := by field_simp [hq_ne]
    rw [hsimpl] at hprod_ge
    nlinarith
  · intro r hr
    have h_good_r := isGoodTuple_of_fullAlphabet_window hα ht hk1
      (Nat.mul_pos hm_pos (Nat.succ_pos r)) (hy_lt_q r (by omega)) (hk_bound r (by omega))
    have h1_le : m * (r + 1) * q ^ (t - 2) + 1 ≤ m * (r + 1) * q ^ (t - 1) := h_good_r.jMin_le_d
    have hkn : k ≤ Q := by
      have hlt := h_good_r.jMax_add_lt
      rw [card_eq_pow_finrank_of_bijective (B := B) hα] at hlt
      dsimp only [Q, q, t] at hlt ⊢
      omega
    rw [Nat.cast_sub h1_le, Nat.cast_sub hkn]
    have hQ1' : ((q ^ (t - 1) : ℕ) : ℝ) = (Q : ℝ) / (q : ℝ) := by rw [hQ1]; field_simp [hq_ne]
    have hQ2' : ((q ^ (t - 2) : ℕ) : ℝ) = (Q : ℝ) / (q : ℝ) ^ 2 := by
      have hqt_2 : q ^ t = q ^ 2 * q ^ (t - 2) := by
        conv_lhs => rw [show t = (t - 2) + 2 by omega]
        rw [pow_add, mul_comm]
      have hQ_cast : (Q : ℝ) = (q : ℝ) ^ 2 * ((q ^ (t - 2) : ℕ) : ℝ) := by
        change ((q ^ t : ℕ) : ℝ) = _
        rw [hqt_2, Nat.cast_mul, Nat.cast_pow]
      rw [hQ_cast]; field_simp [hq_ne]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hQ1', hQ2']
    have hr_le_s : ((r : ℝ) + 1) ≤ (s : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ s)
    have hm_r1 : (m : ℝ) * ((r : ℝ) + 1) ≤ (m : ℝ) * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hr_le_s (Nat.cast_nonneg m)
    have hms_le : (m : ℝ) * (s : ℝ) ≤ (q : ℝ) := by
      rw [← hm_eq]
      calc
        (ε - δ) * (q : ℝ) * (s : ℝ) ≤ (ε - δ) * (q : ℝ) * (1 / (ε - δ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hs_lt)
            (mul_nonneg (le_of_lt hεδ_pos) (le_of_lt hq_pos))
        _ = (q : ℝ) := by field_simp [ne_of_gt hεδ_pos]
    have hdiff_id :
        (m : ℝ) * ((r : ℝ) + 1) * ((Q : ℝ) / (q : ℝ)) -
          ((m : ℝ) * ((r : ℝ) + 1) * ((Q : ℝ) / (q : ℝ) ^ 2) + 1) -
          ((m : ℝ) * ((r : ℝ) + 1 + 1) * ((Q : ℝ) / (q : ℝ)) - ((Q : ℝ) - (k : ℝ))) =
        (Q : ℝ) * (ε - (m : ℝ) / (q : ℝ) - (m : ℝ) * ((r : ℝ) + 1) / (q : ℝ) ^ 2) -
          1 + ((Q : ℝ) * (1 - ε) - (k : ℝ)) := by
      field_simp [hq_ne]; ring
    rw [hdiff_id]
    have hterm_ge : ε - (m : ℝ) / (q : ℝ) - (m : ℝ) * ((r : ℝ) + 1) / (q : ℝ) ^ 2 ≥ γ := by
      have h1 : (m : ℝ) / (q : ℝ) = ε - δ := by rw [← hm_eq']; field_simp [hq_ne]
      have h2 : (m : ℝ) * ((r : ℝ) + 1) / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hq_pos) hq_pos]; nlinarith
      linarith
    have hQ_cast : ((q ^ t : ℕ) : ℝ) = (Q : ℝ) := rfl
    rw [hQ_cast]
    nlinarith

private noncomputable def vanishingConsistentPolyOfSplit
    {F ι : Type*} [Field F] [DecidableEq F] [DecidableEq ι]
    (α : ι → F) (I : Finset ι) (a b d : ℕ) (g : ℕ → F) : F[X] :=
  let vHigh : F[X] := ∑ j ∈ Finset.Icc (b + 1) d, Polynomial.C (g j) * X ^ j
  let I₀ : Finset ι := I.filter fun i ↦ α i ≠ 0
  let R : F[X] := Lagrange.interpolate I₀ α (fun i ↦ -vHigh.eval (α i) / (α i) ^ a)
  X ^ a * R + vHigh

private lemma support_vanishingConsistentPolyOfSplit
    {F ι : Type*} [Field F] [DecidableEq F] [DecidableEq ι]
    {α : ι → F} (hα : Function.Injective α) (I : Finset ι)
    {a b d : ℕ} (hab : a ≤ b + 1) (hbd : b ≤ d)
    (hI : I.card ≤ b + 1 - a) (g : ℕ → F) :
    ∀ j : ℕ, (vanishingConsistentPolyOfSplit α I a b d g).coeff j ≠ 0 → a ≤ j ∧ j ≤ d := by
  intro j hj
  dsimp only [vanishingConsistentPolyOfSplit] at hj
  rw [Polynomial.coeff_add] at hj
  set vHigh : F[X] := ∑ m ∈ Finset.Icc (b + 1) d, Polynomial.C (g m) * X ^ m
  set I₀ : Finset ι := I.filter fun i ↦ α i ≠ 0
  set R : F[X] := Lagrange.interpolate I₀ α (fun i ↦ -vHigh.eval (α i) / (α i) ^ a)
  have hI₀ : I₀.card ≤ b + 1 - a := (Finset.card_filter_le _ _).trans hI
  by_cases hj_low : (X ^ a * R).coeff j ≠ 0
  · rw [Polynomial.coeff_X_pow_mul'] at hj_low
    split_ifs at hj_low with haj
    · refine ⟨haj, ?_⟩
      by_contra hjd
      have hR0 : R ≠ 0 := fun hR ↦ hj_low (by simp [hR])
      have hdeg_lt : R.degree < I₀.card :=
        Lagrange.degree_interpolate_lt _ (hα.injOn (s := (I₀ : Set ι)))
      rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt] at hdeg_lt
      exact hj_low (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    · exact absurd rfl hj_low
  · push Not at hj_low
    rw [hj_low, zero_add] at hj
    dsimp only [vHigh] at hj
    have hcoeff : ∀ n : ℕ,
        (∑ m ∈ Finset.Icc (b + 1) d, Polynomial.C (g m) * X ^ m).coeff n =
          ∑ m ∈ Finset.Icc (b + 1) d, (Polynomial.C (g m) * X ^ m).coeff n := by
      intro n
      induction Finset.Icc (b + 1) d using Finset.induction_on with
      | empty => simp
      | insert m s hm _ => simp [Finset.sum_insert hm]
    rw [hcoeff] at hj
    obtain ⟨m, hm, hmj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [Finset.mem_Icc] at hm
    simp only [Polynomial.coeff_C_mul_X_pow, ne_eq, ite_eq_right_iff, Classical.not_imp] at hmj
    rcases hmj with ⟨rfl, _⟩
    omega

private lemma coeff_high_vanishingConsistentPolyOfSplit
    {F ι : Type*} [Field F] [DecidableEq F] [DecidableEq ι]
    {α : ι → F} (hα : Function.Injective α) (I : Finset ι)
    {a b d : ℕ} (hab : a ≤ b + 1)
    (hI : I.card ≤ b + 1 - a) (g : ℕ → F)
    {j : ℕ} (hj1 : b + 1 ≤ j) (hj2 : j ≤ d) :
    (vanishingConsistentPolyOfSplit α I a b d g).coeff j = g j := by
  dsimp only [vanishingConsistentPolyOfSplit]
  rw [Polynomial.coeff_add]
  set vHigh : F[X] := ∑ m ∈ Finset.Icc (b + 1) d, Polynomial.C (g m) * X ^ m
  set I₀ : Finset ι := I.filter fun i ↦ α i ≠ 0
  set R : F[X] := Lagrange.interpolate I₀ α (fun i ↦ -vHigh.eval (α i) / (α i) ^ a)
  have hI₀ : I₀.card ≤ b + 1 - a := (Finset.card_filter_le _ _).trans hI
  have hlow_zero : (X ^ a * R).coeff j = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with haj
    · by_cases hR0 : R = 0
      · simp [hR0]
      · have hdeg_lt : R.degree < I₀.card :=
          Lagrange.degree_interpolate_lt _ (hα.injOn (s := (I₀ : Set ι)))
        rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt] at hdeg_lt
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  rw [hlow_zero, zero_add]
  dsimp only [vHigh]
  have hcoeff : (∑ m ∈ Finset.Icc (b + 1) d, Polynomial.C (g m) * X ^ m).coeff j =
      ∑ m ∈ Finset.Icc (b + 1) d, (Polynomial.C (g m) * X ^ m).coeff j := by
    induction Finset.Icc (b + 1) d using Finset.induction_on with
    | empty => simp
    | insert m s hm _ => simp [Finset.sum_insert hm]
  rw [hcoeff, Finset.sum_eq_single j
    (fun m _ hmj ↦ by simp [Ne.symm hmj])
    (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)))]
  simp

private lemma eval_vanishingConsistentPolyOfSplit
    {F ι : Type*} [Field F] [DecidableEq F] [DecidableEq ι]
    {α : ι → F} (hα : Function.Injective α) (I : Finset ι)
    {a b d : ℕ} (ha1 : 1 ≤ a) (g : ℕ → F) {i : ι} (hi : i ∈ I) :
    (vanishingConsistentPolyOfSplit α I a b d g).eval (α i) = 0 := by
  dsimp only [vanishingConsistentPolyOfSplit]
  set vHigh : F[X] := ∑ m ∈ Finset.Icc (b + 1) d, Polynomial.C (g m) * X ^ m
  set I₀ : Finset ι := I.filter fun u ↦ α u ≠ 0
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hαi : α i = 0
  · rw [hαi, zero_pow (by omega), zero_mul, zero_add]
    dsimp only [vHigh]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    simp [zero_pow (by omega : m ≠ 0)]
  · have hi₀ : i ∈ I₀ := Finset.mem_filter.mpr ⟨hi, hαi⟩
    rw [Lagrange.eval_interpolate_at_node _ (hα.injOn (s := (I₀ : Set ι))) hi₀]
    have hpow_ne : (α i) ^ a ≠ 0 := pow_ne_zero a hαi
    field_simp [hpow_ne]
    ring

private structure ConsistentStepState {F ι : Type*} [Semiring F]
    (α : ι → F) (I : Finset ι) (k : ℕ) (d jMin jMax : ℕ → ℕ) (p : Fin k → F) (r : ℕ) where
  prev : ℕ → (Fin k → F)
  supp : ∀ m < r, ∀ ℓ : Fin k, prev m ℓ ≠ 0 →
    ellMin (jMax m) (d m) ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ ellMax k (jMin m) (d m)
  consistent : ∀ m < r, ∃ v : F[X], IsConsistent k (jMin m) (jMax m) (d m) (prev m) v ∧
    ∀ i ∈ I, v.eval (α i) = 0
  ih : ∀ ℓ : Fin k, (ℓ : ℕ) < ellMin (jMax r) (d r) →
    (∑ m ∈ Finset.range r, prev m ℓ) = p ℓ

/-- **Claim 16**: under the parameters of Claim 15 and any failure set `I` of
size `|I| < γ Q`, every target vector `p : Fin k → F` decomposes as `p = ∑_{r < s} pSeq r` where
each `pSeq r` has support in `[ellMin_r, ellMax_r]` and admits a consistent polynomial `vSeq r`
vanishing at `α i` for all `i ∈ I`. -/
theorem exists_consistent_decomposition
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F] [Finite ι]
    {α : ι → F} (hα : Function.Bijective α)
    (ht : 2 ≤ Module.finrank B F)
    {ε γ δ : ℝ} (hγ : 0 < γ) (hδ_ge : γ + 1 / (Fintype.card B : ℝ) ≤ δ) (hεδ : δ < ε)
    {m : ℕ} (hm_eq : (ε - δ) * (Fintype.card B : ℝ) = m)
    {k s : ℕ} (hk1 : 1 ≤ k)
    (hk_le : (k : ℝ) ≤ (Fintype.card B ^ Module.finrank B F : ℕ) * (1 - ε))
    (hs_lt : (s : ℝ) < 1 / (ε - δ)) (hs_ge : 1 / (ε - δ) - 1 ≤ (s : ℝ))
    (I : Finset ι) (hI_card : (I.card : ℝ) < γ * (Fintype.card B ^ Module.finrank B F : ℕ))
    (p : Fin k → F) :
    let q := Fintype.card B
    let t := Module.finrank B F
    let Q := q ^ t
    let d : ℕ → ℕ := fun r ↦ m * (r + 1) * q ^ (t - 1)
    let jMin : ℕ → ℕ := fun r ↦ m * (r + 1) * q ^ (t - 2) + 1
    let jMax : ℕ → ℕ := fun _ ↦ Q - k
    ∃ (pSeq : Fin s → (Fin k → F)) (vSeq : Fin s → F[X]),
      (∀ r : Fin s, ∀ ℓ : Fin k, pSeq r ℓ ≠ 0 →
        ellMin (jMax r) (d r) ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ ellMax k (jMin r) (d r)) ∧
      (∀ r : Fin s, IsConsistent k (jMin r) (jMax r) (d r) (pSeq r) (vSeq r)) ∧
      (∀ r : Fin s, ∀ i ∈ I, (vSeq r).eval (α i) = 0) ∧
      (∑ r : Fin s, pSeq r) = p := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := q ^ t
  let d : ℕ → ℕ := fun r ↦ m * (r + 1) * q ^ (t - 1)
  let jMin : ℕ → ℕ := fun r ↦ m * (r + 1) * q ^ (t - 2) + 1
  let jMax : ℕ → ℕ := fun _ ↦ Q - k
  have hcard_ι : Fintype.card ι = Q := card_eq_pow_finrank_of_bijective hα
  have hδ_ge' : γ + 1 / (q : ℝ) ≤ δ := hδ_ge
  have hk_le' : (k : ℝ) ≤ (Q : ℝ) * (1 - ε) := hk_le
  have hI_card' : (I.card : ℝ) < (Q : ℝ) * γ := by simpa only [Q, mul_comm] using hI_card
  have hres_good :=
    mainScheme_isGoodTuple hα ht hγ hδ_ge hεδ hm_eq hk1 hk_le hs_lt hs_ge
  change (∀ r < s, IsGoodTuple B F α k (jMin r) (jMax r) (d r)) ∧
      d 0 ≤ jMax 0 ∧
      ((k - 1 : ℕ) : ℝ) + (Q : ℝ) * γ ≤ ((d (s - 1) - jMin (s - 1) : ℕ) : ℝ) ∧
      ∀ r, r + 1 < s →
        (Q : ℝ) * γ - 1 ≤ ((d r - jMin r : ℕ) : ℝ) - ((d (r + 1) : ℝ) - (jMax (r + 1) : ℝ))
    at hres_good
  obtain ⟨hgood_all, hd0_le, hlast_ge', hstep_ge'⟩ := hres_good
  have hs_pos : 1 ≤ s := by
    have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
    have hεδ_pos : 0 < ε - δ := sub_pos.mpr hεδ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) t)
    have hε_le1 : ε ≤ 1 := by nlinarith [hk_le']
    have hq_inv_pos : 0 < 1 / (q : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    have h1_lt : 1 < 1 / (ε - δ) := by rw [one_lt_div hεδ_pos]; linarith
    exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
  have hL0 : ellMin (jMax 0) (d 0) = 0 := by rw [ellMin_def]; omega
  have hUs_eq : ellMax k (jMin (s - 1)) (d (s - 1)) = k - 1 := by
    rw [ellMax_def]
    have hreal : ((k - 1 : ℕ) : ℝ) ≤ ((d (s - 1) - jMin (s - 1) : ℕ) : ℝ) := by
      have : 0 ≤ (Q : ℝ) * γ := mul_nonneg (Nat.cast_nonneg Q) (le_of_lt hγ)
      linarith
    exact min_eq_left ((Nat.cast_le (α := ℝ)).mp hreal)
  have hUs_slack : I.card + (k - 1) ≤ d (s - 1) - jMin (s - 1) :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_add]; linarith)
  have hinit : ConsistentStepState α I k d jMin jMax p 0 :=
    { prev := fun _ _ ↦ 0
      supp := fun m hm ↦ absurd hm (Nat.not_lt_zero m)
      consistent := fun m hm ↦ absurd hm (Nat.not_lt_zero m)
      ih := fun ℓ hℓ ↦ by rw [hL0] at hℓ; exact absurd hℓ (Nat.not_lt_zero _) }
  have hstep : ∀ (r : ℕ), r + 1 < s →
      ConsistentStepState α I k d jMin jMax p r →
      ConsistentStepState α I k d jMin jMax p (r + 1) := by
    intro r hr st
    by_cases hzero : d (r + 1) ≤ jMax (r + 1)
    · have hLr1_zero : ellMin (jMax (r + 1)) (d (r + 1)) = 0 := by rw [ellMin_def]; omega
      refine
        { prev := Function.update st.prev r 0
          supp := ?_
          consistent := ?_
          ih := ?_ }
      · intro m hm ℓ hℓ
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)] at hℓ
          exact st.supp m hlt ℓ hℓ
        · subst m
          rw [Function.update_self] at hℓ
          exact absurd rfl hℓ
      · intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
          exact st.consistent m hlt
        · subst m
          rw [Function.update_self]
          refine ⟨0, ⟨fun j hj ↦ ?_, fun j _ _ hj ↦ ?_⟩, fun i _ ↦ Polynomial.eval_zero⟩
          · simp at hj
          · simp
      · intro ℓ hℓ
        rw [hLr1_zero] at hℓ
        exact absurd hℓ (Nat.not_lt_zero _)
    · have hjMax_le_d1 : jMax (r + 1) ≤ d (r + 1) := Nat.le_of_not_le hzero
      have hslack : I.card + (d (r + 1) - jMax (r + 1)) ≤ d r - jMin r + 1 := by
        have h1 := hstep_ge' r hr
        rw [← Nat.cast_sub hjMax_le_d1] at h1
        exact (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith)
      have hLr1_le_dr : d (r + 1) - jMax (r + 1) ≤ d r - jMin r := by
        have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Fintype.card_pos)
        have hQγ_pos : 0 < (Q : ℝ) * γ := mul_pos hQ_pos hγ
        have hstep_r := hstep_ge' r hr
        rw [← Nat.cast_sub hjMax_le_d1] at hstep_r
        have hlt_real : ((d (r + 1) - jMax (r + 1) : ℕ) : ℝ) < ((d r - jMin r : ℕ) : ℝ) + 1 := by
          linarith
        have hlt_nat : d (r + 1) - jMax (r + 1) < d r - jMin r + 1 := by
          exact_mod_cast hlt_real
        omega
      have hgood1 := hgood_all (r + 1) hr
      have hkn : k ≤ Q := by
        have hlt := hgood1.jMax_add_lt
        rw [hcard_ι] at hlt
        dsimp only [jMax, Q, q, t] at hlt ⊢
        omega
      have hd1_lt : d (r + 1) < Q := by have h := hgood1.d_lt; rw [hcard_ι] at h; exact h
      have hLr1_le_Ur : ellMin (jMax (r + 1)) (d (r + 1)) ≤ ellMax k (jMin r) (d r) := by
        dsimp only [jMax] at hd1_lt ⊢
        rw [ellMin_def, ellMax_def]
        refine le_min ?_ ?_
        · omega
        · exact hLr1_le_dr
      have hgood_r := hgood_all r (by omega)
      let b : ℕ := d r - ellMin (jMax (r + 1)) (d (r + 1))
      have h1 : ellMin (jMax (r + 1)) (d (r + 1)) ≤ d r - jMin r :=
        le_trans hLr1_le_Ur (by rw [ellMax_def]; exact min_le_right _ _)
      rw [ellMin_def] at h1
      have h2 := hgood_r.jMin_le_d
      have hab : jMin r ≤ b + 1 := by dsimp only [b]; rw [ellMin_def]; omega
      have hbd : b ≤ d r := Nat.sub_le _ _
      have hI_split : I.card ≤ b + 1 - jMin r := by
        dsimp only [b]; rw [ellMin_def]; omega
      let g : ℕ → F := fun j ↦
        if h : d r - j < k then
          p ⟨d r - j, h⟩ - ∑ m ∈ Finset.range r, st.prev m ⟨d r - j, h⟩
        else 0
      let v_r : F[X] := vanishingConsistentPolyOfSplit α I (jMin r) b (d r) g
      let p_r : Fin k → F := fun ℓ ↦
        if (ℓ : ℕ) < ellMin (jMax r) (d r) then 0
        else if (ℓ : ℕ) < ellMin (jMax (r + 1)) (d (r + 1)) then
          p ℓ - ∑ m ∈ Finset.range r, st.prev m ℓ
        else if (ℓ : ℕ) ≤ ellMax k (jMin r) (d r) then
          v_r.coeff (d r - (ℓ : ℕ))
        else 0
      refine
        { prev := Function.update st.prev r p_r
          supp := ?_
          consistent := ?_
          ih := ?_ }
      · intro m hm ℓ hℓ
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)] at hℓ
          exact st.supp m hlt ℓ hℓ
        · subst m
          rw [Function.update_self] at hℓ
          dsimp only [p_r] at hℓ
          split_ifs at hℓ with h1' h2' h3'
          · exact absurd rfl hℓ
          · exact ⟨Nat.not_lt.mp h1', le_trans (Nat.le_of_lt h2') hLr1_le_Ur⟩
          · exact ⟨Nat.not_lt.mp h1', h3'⟩
          · exact absurd rfl hℓ
      · intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
          exact st.consistent m hlt
        · subst m
          rw [Function.update_self]
          refine ⟨v_r, ⟨?_, ?_⟩, fun i hi ↦
            eval_vanishingConsistentPolyOfSplit hα.injective I hgood_r.jMin_pos g hi⟩
          · intro j hj
            have hsupp := support_vanishingConsistentPolyOfSplit
              hα.injective I hab hbd hI_split g j hj
            refine ⟨hsupp.1, ?_⟩
            by_cases hLr0' : d r - jMax r = 0
            · have := hsupp.2; omega
            · by_cases hj_le : j ≤ jMax r
              · exact hj_le
              · exfalso
                have hj_gt : jMax r < j := Nat.not_le.mp hj_le
                have hsub_lt_L : d r - j < d r - jMax r := by have := hsupp.2; omega
                have hd_lt_Q : d r < Q := by have h := hgood_r.d_lt; rw [hcard_ι] at h; exact h
                have hsub_lt_k : d r - j < k := by
                  dsimp only [jMax, Q] at hj_gt
                  generalize d r = D at hd_lt_Q ⊢
                  omega
                have hb1_le_j : b + 1 ≤ j := by
                  have hmono : ellMin (jMax r) (d r) ≤ ellMin (jMax (r + 1)) (d (r + 1)) := by
                    rw [ellMin_def, ellMin_def]; dsimp only [jMax, d, Q]
                    have : m * (r + 1) * q ^ (t - 1) ≤ m * (r + 1 + 1) * q ^ (t - 1) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
                    omega
                  dsimp only [b]; rw [ellMin_def] at hmono; omega
                rw [coeff_high_vanishingConsistentPolyOfSplit
                  hα.injective I hab hI_split g hb1_le_j hsupp.2] at hj
                dsimp only [g] at hj
                rw [dite_eq_left hsub_lt_k,
                  sub_eq_zero.mpr (st.ih ⟨d r - j, hsub_lt_k⟩ hsub_lt_L).symm] at hj
                exact hj rfl
          · intro j hj1 hj2 hj
            by_cases hjb : b + 1 ≤ j
            · rw [coeff_high_vanishingConsistentPolyOfSplit hα.injective I hab hI_split g hjb hj.1]
              dsimp only [g, p_r]
              rw [dite_eq_left hj.2]
              have hlt_Lr1 : d r - j < ellMin (jMax (r + 1)) (d (r + 1)) := by
                dsimp only [b] at hjb; omega
              by_cases hlt_Lr : d r - j < ellMin (jMax r) (d r)
              · rw [ite_eq_left hlt_Lr, st.ih ⟨d r - j, hj.2⟩ hlt_Lr, sub_self]
              · rw [ite_eq_right hlt_Lr, ite_eq_left hlt_Lr1]
            · have hge_Lr1 : ellMin (jMax (r + 1)) (d (r + 1)) ≤ d r - j := by
                have hLr1_le_d : ellMin (jMax (r + 1)) (d (r + 1)) ≤ d r := by
                  rw [ellMin_def]; omega
                dsimp only [b] at hjb; omega
              have hnot_Lr : ¬ (d r - j < ellMin (jMax r) (d r)) := by
                have hmono : ellMin (jMax r) (d r) ≤ ellMin (jMax (r + 1)) (d (r + 1)) := by
                  rw [ellMin_def, ellMin_def]; dsimp only [jMax, d, Q]
                  have : m * (r + 1) * q ^ (t - 1) ≤ m * (r + 1 + 1) * q ^ (t - 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
                  omega
                exact Nat.not_lt.mpr (hmono.trans hge_Lr1)
              have hle_Ur : d r - j ≤ ellMax k (jMin r) (d r) := by
                rw [ellMax_def]; exact le_min (by omega) (by omega)
              dsimp only [p_r]
              rw [ite_eq_right hnot_Lr, ite_eq_right (Nat.not_lt.mpr hge_Lr1),
                ite_eq_left hle_Ur, Nat.sub_sub_self hj.1]
      · intro ℓ hℓ
        rw [Finset.sum_range_succ, Function.update_self]
        have hsum_prev : ∑ m ∈ Finset.range r, Function.update st.prev r p_r m ℓ =
            ∑ m ∈ Finset.range r, st.prev m ℓ := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          exact congrFun (Function.update_of_ne (Nat.ne_of_lt hm) p_r st.prev) ℓ
        rw [hsum_prev]
        by_cases hlt_Lr : (ℓ : ℕ) < ellMin (jMax r) (d r)
        · dsimp only [p_r]; rw [ite_eq_left hlt_Lr, add_zero, st.ih ℓ hlt_Lr]
        · dsimp only [p_r]; rw [ite_eq_right hlt_Lr, ite_eq_left hℓ, add_sub_cancel]
  have hrec : ∀ r ≤ s - 1, ConsistentStepState α I k d jMin jMax p r := by
    intro r
    induction r with
    | zero => intro _; exact hinit
    | succ r ih => intro hr; exact hstep r (by omega) (ih (by omega))
  obtain ⟨prev, hprev_supp, hprev_v, hprev_ih⟩ := hrec (s - 1) le_rfl
  have hgood_last := hgood_all (s - 1) (by omega)
  have hUs_le : k - 1 ≤ d (s - 1) - jMin (s - 1) :=
    (Nat.cast_le (α := ℝ)).mp
      (by have : 0 ≤ (Q : ℝ) * γ := mul_nonneg (Nat.cast_nonneg Q) (le_of_lt hγ); linarith)
  have hjMin_last : jMin (s - 1) ≤ d (s - 1) := hgood_last.jMin_le_d
  have hjMin_last_pos : 1 ≤ jMin (s - 1) := hgood_last.jMin_pos
  let bLast : ℕ := d (s - 1) - k
  have hab_last : jMin (s - 1) ≤ bLast + 1 := by dsimp only [bLast]; omega
  have hbd_last : bLast ≤ d (s - 1) := Nat.sub_le _ _
  have hI_last : I.card ≤ bLast + 1 - jMin (s - 1) := by dsimp only [bLast]; omega
  let gLast : ℕ → F := fun j ↦
    if h : d (s - 1) - j < k then
      p ⟨d (s - 1) - j, h⟩ - ∑ m ∈ Finset.range (s - 1), prev m ⟨d (s - 1) - j, h⟩
    else 0
  let vLast : F[X] := vanishingConsistentPolyOfSplit α I (jMin (s - 1)) bLast (d (s - 1)) gLast
  let pLast : Fin k → F := fun ℓ ↦
    if (ℓ : ℕ) < ellMin (jMax (s - 1)) (d (s - 1)) then 0
    else p ℓ - ∑ m ∈ Finset.range (s - 1), prev m ℓ
  let finalSeq : ℕ → (Fin k → F) := Function.update prev (s - 1) pLast
  refine ⟨fun r ↦ finalSeq r.1,
    fun r ↦ if h : r.1 = s - 1 then vLast else (hprev_v r.1 (by omega)).choose,
    ?_, ?_, ?_, ?_⟩
  · intro r ℓ hℓ
    dsimp only at hℓ ⊢
    by_cases hr : r.1 = s - 1
    · dsimp only [finalSeq] at hℓ
      rw [hr, Function.update_self] at hℓ
      dsimp only [pLast] at hℓ
      split_ifs at hℓ with h1
      · exact absurd rfl hℓ
      · rw [hr, hUs_eq]; exact ⟨Nat.not_lt.mp h1, Nat.le_pred_of_lt ℓ.2⟩
    · dsimp only [finalSeq] at hℓ
      rw [Function.update_of_ne hr] at hℓ
      exact hprev_supp r.1 (by omega) ℓ hℓ
  · intro r
    dsimp only
    by_cases hr : r.1 = s - 1
    · rw [dite_eq_left hr]
      dsimp only [finalSeq]
      rw [hr, Function.update_self]
      refine ⟨?_, ?_⟩
      · intro j hj
        have hsupp := support_vanishingConsistentPolyOfSplit hα.injective I
          hab_last hbd_last hI_last gLast j hj
        refine ⟨hsupp.1, ?_⟩
        by_cases hLs0 : d (s - 1) - jMax (s - 1) = 0
        · dsimp only [jMax] at hLs0; have := hsupp.2; omega
        · by_cases hj_le : j ≤ jMax (s - 1)
          · exact hj_le
          · exfalso
            have hj_gt : jMax (s - 1) < j := Nat.not_le.mp hj_le
            have hsub_lt_L : d (s - 1) - j < d (s - 1) - jMax (s - 1) := by have := hsupp.2; omega
            have hd_lt_Q : d (s - 1) < Q := by have h := hgood_last.d_lt; rw [hcard_ι] at h; exact h
            have hkn_last : k ≤ Q := by
              have hlt := hgood_last.jMax_add_lt
              rw [hcard_ι] at hlt
              dsimp only [jMax, Q, q, t] at hlt ⊢
              omega
            have hsub_lt_k : d (s - 1) - j < k := by
              dsimp only [jMax, Q] at hj_gt
              generalize d (s - 1) = D at hd_lt_Q ⊢
              omega
            have hb1_le_j : bLast + 1 ≤ j := by dsimp only [bLast]; omega
            rw [coeff_high_vanishingConsistentPolyOfSplit hα.injective I hab_last hI_last gLast
              hb1_le_j hsupp.2] at hj
            dsimp only [gLast] at hj
            rw [dite_eq_left hsub_lt_k,
              sub_eq_zero.mpr (hprev_ih ⟨d (s - 1) - j, hsub_lt_k⟩ hsub_lt_L).symm] at hj
            exact hj rfl
      · intro j hj1 hj2 hj
        have hlt_add : d (s - 1) < k + j := (Nat.sub_lt_iff_lt_add hj.1).mp hj.2
        have hb1_le_j : bLast + 1 ≤ j := by dsimp only [bLast]; omega
        rw [coeff_high_vanishingConsistentPolyOfSplit hα.injective I hab_last hI_last gLast
          hb1_le_j hj.1]
        dsimp only [gLast, pLast]
        rw [dite_eq_left hj.2]
        by_cases hlt_L : d (s - 1) - j < ellMin (jMax (s - 1)) (d (s - 1))
        · rw [ite_eq_left hlt_L, hprev_ih ⟨d (s - 1) - j, hj.2⟩ hlt_L, sub_self]
        · rw [ite_eq_right hlt_L]
    · rw [dite_eq_right hr]
      dsimp only [finalSeq]
      rw [Function.update_of_ne hr]
      exact (hprev_v r.1 (by omega)).choose_spec.1
  · intro r i hi
    dsimp only
    by_cases hr : r.1 = s - 1
    · rw [dite_eq_left hr]
      exact eval_vanishingConsistentPolyOfSplit hα.injective I hgood_last.jMin_pos gLast hi
    · rw [dite_eq_right hr]
      exact (hprev_v r.1 (by omega)).choose_spec.2 i hi
  · ext ℓ
    rw [Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun m ↦ finalSeq m ℓ) s]
    have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs_pos).symm
    rw [hs_eq, Finset.sum_range_succ]
    dsimp only [finalSeq]
    rw [Function.update_self]
    have hsum_prev : ∑ m ∈ Finset.range (s - 1), Function.update prev (s - 1) pLast m ℓ =
        ∑ m ∈ Finset.range (s - 1), prev m ℓ := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      exact congrFun (Function.update_of_ne (Nat.ne_of_lt hm) pLast prev) ℓ
    rw [hsum_prev]
    by_cases hlt_L : (ℓ : ℕ) < ellMin (jMax (s - 1)) (d (s - 1))
    · dsimp only [pLast]; rw [ite_eq_left hlt_L, add_zero, hprev_ih ℓ hlt_L]
    · dsimp only [pLast]; rw [ite_eq_right hlt_L, add_sub_cancel]

/-- **Theorem 13**: let `Q = q^t` with `q = |B|` and `t = [F : B] ≥ 2`. Suppose
`ε, γ > 0`, `δ ≥ γ + 1/q`, `ε > δ`, and `(ε - δ) q` is an integer. Let `k ≤ Q(1 - ε)`,
`α : ι → F` be bijective (`n = Q`), and `I : Finset ι` have `|I| < γ n`. Then there exists an
evaluation scheme for `reedSolomonEncode α k` and `linearFunctionFamily Set.univ` tolerating
failures in `I` with bandwidth at most `(n - |I|) * (1 / (ε - δ)) * ⌈log_2 q⌉`. -/
theorem exists_faultTolerantEvaluationScheme_main
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Bijective α)
    (ht : 2 ≤ Module.finrank B F)
    {ε γ δ : ℝ} (hγ : 0 < γ) (hδ_ge : γ + 1 / (Fintype.card B : ℝ) ≤ δ) (hεδ : δ < ε)
    {m : ℕ} (hm_eq : (ε - δ) * (Fintype.card B : ℝ) = m)
    {k : ℕ}
    (hk_le : (k : ℝ) ≤ (Fintype.card B ^ Module.finrank B F : ℕ) * (1 - ε))
    (I : Finset ι) (hI_card : (I.card : ℝ) < γ * (Fintype.card B ^ Module.finrank B F : ℕ)) :
    HasFaultTolerantEvaluationScheme (reedSolomonEncode α k) (linearFunctionFamily Set.univ)
      ((Fintype.card ι - I.card : ℝ) * (1 / (ε - δ)) * (Nat.clog 2 (Fintype.card B) : ℝ))
      (I : Set ι) := by
  classical
  have hεδ_pos : 0 < ε - δ := sub_pos.mpr hεδ
  have hI_le_n : I.card ≤ Fintype.card ι := Finset.card_le_univ I
  have hbw_nonneg :
      0 ≤ (Fintype.card ι - I.card : ℝ) * (1 / (ε - δ)) * (Nat.clog 2 (Fintype.card B) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (Fintype.card ι - I.card : ℝ) := by
      have : (I.card : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hI_le_n
      linarith
    exact mul_nonneg (mul_nonneg h1 (le_of_lt (one_div_pos.mpr hεδ_pos))) (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact hasFaultTolerantEvaluationScheme_zero_dim (reedSolomonEncode α 0) hbw_nonneg (I : Set ι)
  let _ : Fintype F := Fintype.ofBijective α hα
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := q ^ t
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hcard_ι : Fintype.card ι = Q := card_eq_pow_finrank_of_bijective hα
  let s : ℕ := ⌈1 / (ε - δ)⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈1 / (ε - δ)⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr hεδ_pos)
  have hs_lt : (s : ℝ) < 1 / (ε - δ) := by
    dsimp only [s]
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have := Nat.ceil_lt_add_one (le_of_lt (one_div_pos.mpr hεδ_pos))
    linarith
  have hs_ge : 1 / (ε - δ) - 1 ≤ (s : ℝ) := by
    dsimp only [s]
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have := Nat.le_ceil (1 / (ε - δ))
    linarith
  obtain ⟨hgood_all, _, _, _⟩ :=
    mainScheme_isGoodTuple hα ht hγ hδ_ge hεδ hm_eq hk1 hk_le hs_lt hs_ge
  let d : ℕ → ℕ := fun r ↦ m * (r + 1) * q ^ (t - 1)
  let jMin : ℕ → ℕ := fun r ↦ m * (r + 1) * q ^ (t - 2) + 1
  let jMax : ℕ → ℕ := fun _ ↦ Q - k
  have hkn : k ≤ Fintype.card ι := by
    have hs_pos : 1 ≤ s := by
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) t)
      have hk_pos : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      have hk_le' : (k : ℝ) ≤ (Q : ℝ) * (1 - ε) := hk_le
      have h1ε_pos : 0 < 1 - ε := by
        by_contra hle
        push Not at hle
        have : (Q : ℝ) * (1 - ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hQ_pos) hle
        linarith
      have hε_lt1 : ε < 1 := by linarith
      have hδ_ge' : γ + 1 / (q : ℝ) ≤ δ := hδ_ge
      have hq_inv_pos : 0 < 1 / (q : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hδ_pos : 0 < δ := by linarith
      have h1_lt : 1 < 1 / (ε - δ) := by
        rw [one_lt_div hεδ_pos]
        linarith
      exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
    have := (hgood_all 0 hs_pos).jMax_add_lt
    omega
  let ζ : Module.Basis (Fin t) B F := Module.finBasisOfFinrankEq B F rfl
  let decomp (p : Fin k → F) :=
    exists_consistent_decomposition hα ht hγ hδ_ge hεδ hm_eq hk1 hk_le hs_lt hs_ge I hI_card p
  let P_set : Fin s → Set (Fin k → F) := fun r ↦
    {u : Fin k → F | ∃ p : Fin k → F, (decomp p).choose r = u}
  let vOf : Fin s → (Fin k → F) → F[X] := fun r u ↦
    if hu : ∃ p : Fin k → F, (decomp p).choose r = u then
      (decomp hu.choose).choose_spec.choose r
    else 0
  have hscheme_r : ∀ r : Fin s,
      ∃ Φr : EvaluationScheme (reedSolomonEncode α k) (linearFunctionFamily (P_set r)),
        Φr.HasBandwidth (((Fintype.card ι - I.card) * Nat.clog 2 q : ℕ) : ℝ) ∧
        Φr.ToleratesFailures (I : Set ι) := by
    intro r
    have hP_r : ∀ u ∈ P_set r, ∀ ℓ : Fin k, u ℓ ≠ 0 →
        ellMin (jMax r) (d r) ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ ellMax k (jMin r) (d r) := by
      rintro u ⟨p, rfl⟩ ℓ hℓ
      exact (decomp p).choose_spec.choose_spec.1 r ℓ hℓ
    have hv_r : ∀ u ∈ P_set r, IsConsistent k (jMin r) (jMax r) (d r) u (vOf r u) := by
      intro u hu
      have hu' : ∃ p : Fin k → F, (decomp p).choose r = u := hu
      dsimp only [vOf]
      rw [dite_eq_left hu']
      have heq : (decomp hu'.choose).choose r = u := hu'.choose_spec
      simpa only [heq] using (decomp hu'.choose).choose_spec.choose_spec.2.1 r
    have hI_sub : (I : Set ι) ⊆ {j : ι | ∀ u ∈ P_set r, (vOf r u).eval (α j) = 0} := by
      intro j hj u hu
      have hu' : ∃ p : Fin k → F, (decomp p).choose r = u := hu
      dsimp only [vOf]
      rw [dite_eq_left hu']
      exact (decomp hu'.choose).choose_spec.choose_spec.2.2.1 r j (Finset.mem_coe.mp hj)
    have hfw := exists_faultTolerantLinearEvaluationScheme_of_isGoodTuple
      hα.injective ζ hk1 hkn (hgood_all r.1 r.2) hP_r (vOf r) hv_r
    dsimp only at hfw
    let I_full : Set ι := {j : ι | ∀ u ∈ P_set r, (vOf r u).eval (α j) = 0}
    have hI_ncard : I.card ≤ I_full.ncard := by
      rw [Set.ncard_eq_toFinset_card' I_full]
      exact Finset.card_le_card fun j hj ↦ Set.mem_toFinset.mpr (hI_sub (Finset.mem_coe.mp hj))
    have hφ_r : ProvidesLinearEvaluationScheme B (grsVandermonde α 1 k) ζ (P_set r)
        (fun u j ↦ Submodule.span B {(vOf r u).eval (α j)})
        (((Fintype.card ι - I.card) * Nat.clog 2 q : ℕ) : ℝ) := by
      rw [providesLinearEvaluationScheme_iff] at hfw ⊢
      refine ⟨Nat.cast_nonneg _, fun u hu ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hfw.1.2 u hu
      refine ⟨h1, h2.trans (Nat.cast_le.mpr ?_)⟩
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hI_ncard _)
    have htol_r : LinearSchemeToleratesFailures (P_set r)
        (fun u j ↦ Submodule.span B {(vOf r u).eval (α j)}) (I : Set ι) := by
      rw [linearSchemeToleratesFailures_iff] at hfw ⊢
      intro u hu j hj
      exact hfw.2 u hu j (hI_sub hj)
    have hev := faultTolerantEvaluationScheme_of_providesLinearEvaluationScheme
      (linearIndependent_grsVandermonde_row hα.injective hkn) hφ_r htol_r
    rw [linearEncode_grsVandermonde_one, hasFaultTolerantEvaluationScheme_iff] at hev
    exact hev.2
  let Φr : ∀ r : Fin s, EvaluationScheme (reedSolomonEncode α k) (linearFunctionFamily (P_set r)) :=
    fun r ↦ (hscheme_r r).choose
  let fOf : linearFunctionFamily Set.univ → ∀ r : Fin s, linearFunctionFamily (P_set r) :=
    fun f r ↦
      have hf := mem_linearFunctionFamily.mp f.2
      ⟨fun x ↦ x ⬝ᵥ (decomp hf.choose).choose r,
        mem_linearFunctionFamily.mpr ⟨(decomp hf.choose).choose r, ⟨hf.choose, rfl⟩, rfl⟩⟩
  let Φ : EvaluationScheme (reedSolomonEncode α k) (linearFunctionFamily Set.univ) :=
    { bits := fun f j ↦ ∑ r : Fin s, (Φr r).bits (fOf f r) j
      localEnc := fun f j c ↦
        bitsPiEquiv (fun r : Fin s ↦ (Φr r).bits (fOf f r) j)
          (fun r ↦ (Φr r).localEnc (fOf f r) j c)
      decode := fun f msg ↦
        ∑ r : Fin s, (Φr r).decode (fOf f r)
          (bitsPiEquiv (fun j ↦ (Φr r).bits (fOf f r) j) fun j ↦
            (bitsPiEquiv (fun r' : Fin s ↦ (Φr r').bits (fOf f r') j)).symm
              ((bitsPiEquiv (fun j' ↦ ∑ r' : Fin s, (Φr r').bits (fOf f r') j')).symm msg j) r)
      correct := fun f x ↦ by
        have hsum_rec : ∑ r : Fin s,
            (Φr r).decode (fOf f r)
              (bitsPiEquiv (fun j ↦ (Φr r).bits (fOf f r) j) fun j ↦
                (bitsPiEquiv (fun r' : Fin s ↦ (Φr r').bits (fOf f r') j)).symm
                  ((bitsPiEquiv (fun j' ↦ ∑ r' : Fin s, (Φr r').bits (fOf f r') j')).symm
                    (bitsPiEquiv (fun j' ↦ ∑ r' : Fin s, (Φr r').bits (fOf f r') j')
                      fun j' ↦ bitsPiEquiv (fun r' : Fin s ↦ (Φr r').bits (fOf f r') j')
                        fun r' ↦
                          (Φr r').localEnc (fOf f r') j' (reedSolomonEncode α k x j')) j) r) =
            ∑ r : Fin s, (fOf f r).1 x := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Equiv.symm_apply_apply]
          exact (Φr r).correct (fOf f r) x
        rw [hsum_rec]
        have hf := mem_linearFunctionFamily.mp f.2
        have hdecomp_sum := (decomp hf.choose).choose_spec.choose_spec.2.2.2
        have hf_eq := hf.choose_spec.2
        calc
          ∑ r : Fin s, (fOf f r).1 x = ∑ r : Fin s, x ⬝ᵥ (decomp hf.choose).choose r := rfl
          _ = x ⬝ᵥ (∑ r : Fin s, (decomp hf.choose).choose r) := by
                simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
                rw [Finset.sum_comm]
          _ = x ⬝ᵥ hf.choose := by rw [hdecomp_sum]
          _ = f.1 x := (congrFun hf_eq x).symm }
  rw [hasFaultTolerantEvaluationScheme_iff]
  refine ⟨hbw_nonneg, Φ, ?_, ?_⟩
  · rw [EvaluationScheme.hasBandwidth_iff]
    intro f
    have hsum_bw : (∑ j : ι, Φ.bits f j) ≤
        s * ((Fintype.card ι - I.card) * Nat.clog 2 q) := by
      dsimp only [Φ]
      rw [Finset.sum_comm]
      calc
        ∑ r : Fin s, ∑ j : ι, (Φr r).bits (fOf f r) j
            ≤ ∑ _r : Fin s, (Fintype.card ι - I.card) * Nat.clog 2 q := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hbw_r := (hscheme_r r).choose_spec.1
              rw [EvaluationScheme.hasBandwidth_iff] at hbw_r
              exact Nat.cast_le.mp (hbw_r (fOf f r))
        _ = s * ((Fintype.card ι - I.card) * Nat.clog 2 q) := by simp
    have hcast_le : ((∑ j : ι, Φ.bits f j : ℕ) : ℝ) ≤
        (s : ℝ) * (((Fintype.card ι - I.card) * Nat.clog 2 q : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hsum_bw
      simpa [Nat.cast_mul] using this
    rw [Nat.cast_mul, Nat.cast_sub hI_le_n] at hcast_le
    have hnonneg_tail : 0 ≤ (Fintype.card ι - I.card : ℝ) * (Nat.clog 2 q : ℝ) := by
      have : (I.card : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hI_le_n
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    calc
      ((∑ j : ι, Φ.bits f j : ℕ) : ℝ)
          ≤ (s : ℝ) * ((Fintype.card ι - I.card : ℝ) * (Nat.clog 2 q : ℝ)) := hcast_le
      _ ≤ (1 / (ε - δ)) * ((Fintype.card ι - I.card : ℝ) * (Nat.clog 2 q : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hs_lt) hnonneg_tail
      _ = (Fintype.card ι - I.card : ℝ) * (1 / (ε - δ)) * (Nat.clog 2 q : ℝ) := by ring
  · rw [EvaluationScheme.toleratesFailures_iff]
    intro f j hj
    dsimp only [Φ]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have htol_r := (hscheme_r r).choose_spec.2
    rw [EvaluationScheme.toleratesFailures_iff] at htol_r
    exact htol_r (fOf f r) j hj

end MainTheorem

end Papers.arxiv_2107_11847
