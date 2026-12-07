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

public import Mathlib.Algebra.Polynomial.Div
public import Papers.arxiv_2107_11847.LinearSchemes

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.Trace

/-!
# Reed–Solomon Polynomial Framework via Trace Residues

This module formalizes Section 4 (`framework.tex`) of Shutty and Wootters (*Low-bandwidth recovery
of linear functions of Reed-Solomon-encoded data*, `arXiv:2107.11847v1`), turning `B`-linear trace
orthogonality constraints on evaluation points into `F`-linear coefficient equations on target
vectors:

1. **Vanishing polynomial, degree set, and Frobenius degree sets (`vanishingPoly`, `degSet`,
   `sigma`)**: for distinct evaluation points `α : ι → F`, `p_A(X) = ∏_{j ∈ ι} (X - α j)` and
   `σ_i(j) = degSet (X^{j q^i} %ₘ p_A)` (Definition 7), together with `σ_0(j) = {j}` for
   `j < |ι|` (Remark 5) and the full-alphabet specialization `p_F(X) = X^Q - X` where
   `σ_i(j) = {j q^i mod* (Q - 1)}` (Remark 6), including the base-`q` circular digit
   shift identity (with the `mod t` exponent modulus repaired from the source's `mod (t - 1)`).
2. **Good triples and consistent polynomials (`IsGoodTuple`, `ellMin`, `ellMax`, `IsConsistent`,
   `defaultConsistentPoly`)**: formalization of Definition 8 (with the strict inequality `j_min < d`
   relaxed to `j_min ≤ d` so boundary instances such as `q = 2, t = 2, k = 1` are included) and
   Definition 9.
3. **Trace-residue orthogonality lemma (`forall_mem_traceOrtho_imp_dotProduct_eq_zero`)**:
   formalization of Lemma 10, proving that when `(j_min, j_max, d)` is good and
   `v(X)` is consistent with `p`, any polynomial `g(X)` of degree `< k` with
   `g(α_j) ∈ (span_B {v(α_j)})^{⊥_B}` for all `j` satisfies `g ⬝ᵥ p = 0`.
4. **Main Reed–Solomon framework theorem (`exists_linearEvaluationScheme_of_isGoodTuple`,
   `exists_faultTolerantLinearEvaluationScheme_of_isGoodTuple`)**: formalization of Theorem 11,
   producing linear evaluation schemes of bandwidth at most
   `(n - |I|) * ⌈log_2 |B|⌉` tolerating failures in `I = {j | ∀ p ∈ P, v_p(α_j) = 0}`.

## Main declarations

* `Papers.arxiv_2107_11847.vanishingPoly`, `Papers.arxiv_2107_11847.degSet`,
  `Papers.arxiv_2107_11847.sigma`: vanishing polynomial `p_A(X)` and Frobenius residue support
  sets `σ_i(j)` (Definition 7).
* `Papers.arxiv_2107_11847.sigma_zero_of_lt`: `σ_0(j) = {j}` for `j < |ι|` (Remark 5).
* `Papers.arxiv_2107_11847.modStar`, `Papers.arxiv_2107_11847.sigma_of_bijective`,
  `Papers.arxiv_2107_11847.modStar_mul_pow_eq_baseExpansion_shift`: full-alphabet specialization
  `p_A(X) = X^Q - X`, `σ_i(j) = {j q^i mod* (Q - 1)}`, and base-`q` circular shift
  (Remark 6).
* `Papers.arxiv_2107_11847.IsGoodTuple`, `Papers.arxiv_2107_11847.ellMin`,
  `Papers.arxiv_2107_11847.ellMax`, `Papers.arxiv_2107_11847.IsConsistent`,
  `Papers.arxiv_2107_11847.defaultConsistentPoly`: good triples (Definition 8) and consistent
  polynomials (Definition 9).
* `Papers.arxiv_2107_11847.forall_mem_traceOrtho_imp_dotProduct_eq_zero`: trace-residue parity
  lemma (Lemma 10).
* `Papers.arxiv_2107_11847.exists_faultTolerantLinearEvaluationScheme_of_isGoodTuple`,
  `Papers.arxiv_2107_11847.exists_linearEvaluationScheme_of_isGoodTuple`: Main Framework Theorem
  (Theorem 11).

## Source correspondence

* `framework.tex:5-13` (Definition 7): `vanishingPoly`, `degSet`, `sigma`.
* `framework.tex:16-18` (Remark 5): `sigma_zero_of_lt`.
* `framework.tex:20-31` (Remark 6): `modStar`, `vanishingPoly_eq_X_pow_sub_X`,
  `sigma_of_bijective`, `modStar_mul_pow_eq_baseExpansion_shift`.
* `framework.tex:33-47` (Definition 8): `IsGoodTuple`, `ellMin`, `ellMax`.
* `framework.tex:49-58` (Definition 9): `IsConsistent`, `defaultConsistentPoly`,
  `isConsistent_defaultConsistentPoly`.
* `framework.tex:60-72, 111-156` (Lemma 10):
  `forall_mem_traceOrtho_imp_dotProduct_eq_zero`.
* `framework.tex:76-108` (Theorem 11):
  `exists_faultTolerantLinearEvaluationScheme_of_isGoodTuple`,
  `exists_linearEvaluationScheme_of_isGoodTuple`.

## Formalization notes

1. **`framework.tex:29` (Remark 6)**: the source writes the circular-shift exponent as
   `b + i \bmod (t - 1)`, which is off by one (when `t = 2` and `i = 1`, `b + 1 \bmod 1 = 0` for
   all `b`, collapsing all digits onto `q^0`); the true cyclic shift of base-`q` digits is
   `(b + i) \bmod t`, formalized in `modStar_mul_pow_eq_baseExpansion_shift`.
2. **`framework.tex:35` (Definition 8)**: the source requires `j_{\min} < d`, which excludes the
   valid boundary instance `q = 2, t = 2, Q = 4, k = 1` where `d = 2` and `j_{\min} = 2`. Relaxing
   `j_{\min} < d` to `j_{\min} \le d` preserves Lemma 10 and Theorem 11 verbatim.
-/

public section

open Finset Function Matrix Polynomial Submodule TauCeti
open scoped Matrix

namespace Papers.arxiv_2107_11847

/-! ### Vanishing Polynomial and Frobenius Degree Sets (Definition 7, Remark 5) -/

section SigmaDefinition

/-- Vanishing polynomial `p_A(X) = ∏_{j ∈ ι} (X - α j)` associated with evaluation points
`α : ι → F`. -/
noncomputable def vanishingPoly {F ι : Type*} [Field F] [Fintype ι] (α : ι → F) : F[X] :=
  ∏ j : ι, (X - Polynomial.C (α j))

/-- `vanishingPoly α` is monic of degree `Fintype.card ι`. -/
theorem monic_vanishingPoly {F ι : Type*} [Field F] [Fintype ι] (α : ι → F) :
    (vanishingPoly α).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)

/-- The degree of `vanishingPoly α` equals `Fintype.card ι`. -/
@[simp]
theorem natDegree_vanishingPoly {F ι : Type*} [Field F] [Fintype ι] (α : ι → F) :
    (vanishingPoly α).natDegree = Fintype.card ι := by
  rw [vanishingPoly, Polynomial.natDegree_prod_of_monic _ _
    fun j _ ↦ Polynomial.monic_X_sub_C (α j)]
  simp

/-- `vanishingPoly α` evaluates to `0` at every evaluation point `α j`. -/
@[simp]
theorem eval_vanishingPoly_self {F ι : Type*} [Field F] [Fintype ι] (α : ι → F) (j : ι) :
    (vanishingPoly α).eval (α j) = 0 := by
  rw [vanishingPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Taking the monic remainder `P %ₘ vanishingPoly α` preserves evaluations at all `α j`. -/
@[simp]
theorem eval_modByMonic_vanishingPoly {F ι : Type*} [Field F] [Fintype ι]
    (α : ι → F) (P : F[X]) (j : ι) :
    (P %ₘ vanishingPoly α).eval (α j) = P.eval (α j) := by
  have hdiv := Polynomial.modByMonic_add_div P (vanishingPoly α)
  have heval := congrArg (fun Q : F[X] ↦ Q.eval (α j)) hdiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_vanishingPoly_self, zero_mul,
    add_zero] at heval
  exact heval

/-- Any polynomial of degree strictly less than `Fintype.card ι` that vanishes at all `α j`
(for injective `α`) is identically zero. -/
theorem eq_zero_of_natDegree_lt_of_eval_vanishing {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {R : F[X]}
    (hdeg : R.natDegree < Fintype.card ι) (heval : ∀ j : ι, R.eval (α j) = 0) :
    R = 0 := by
  by_contra hR
  have hdeg' : R.degree < ↑(Finset.univ : Finset ι).card := by
    rw [Finset.card_univ, Polynomial.degree_eq_natDegree hR]
    exact Nat.cast_lt.mpr hdeg
  exact hR (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg'
    fun j _ ↦ heval j)

/-- The **degree set** `degSet(f) = {d ∈ ℕ | coeff f d ≠ 0}` of a polynomial `f : F[X]`. -/
def degSet {F : Type*} [Semiring F] (f : F[X]) : Finset ℕ :=
  f.support

/-- Membership in `degSet f` holds if and only if `f.coeff d ≠ 0`. -/
@[simp, grind =]
theorem mem_degSet {F : Type*} [Semiring F] {f : F[X]} {d : ℕ} :
    d ∈ degSet f ↔ f.coeff d ≠ 0 :=
  Polynomial.mem_support_iff

/-- Degree set of a monomial `X ^ j` is the singleton `{j}`. -/
@[simp]
theorem degSet_X_pow (F : Type*) [Semiring F] [Nontrivial F] (j : ℕ) :
    degSet (X ^ j : F[X]) = {j} := by
  ext d
  rw [mem_degSet, Polynomial.coeff_X_pow, Finset.mem_singleton]
  by_cases hdj : d = j
  · subst hdj; simp
  · simp [hdj]

/-- The Frobenius-residue degree set `σ_i(j) = degSet (X^{j q^i} %ₘ p_A)` (Definition 7). -/
noncomputable def sigma {F ι : Type*} [Field F] [Fintype ι]
    (α : ι → F) (q i j : ℕ) : Finset ℕ :=
  degSet ((X ^ (j * q ^ i) : F[X]) %ₘ vanishingPoly α)

/-- **Remark 5**: when `j < Fintype.card ι`, `σ_0(j) = {j}`. -/
@[simp]
theorem sigma_zero_of_lt {F ι : Type*} [Field F] [Fintype ι]
    (α : ι → F) (q : ℕ) {j : ℕ} (hj : j < Fintype.card ι) :
    sigma α q 0 j = {j} := by
  have hmod : (X ^ (j * q ^ 0) : F[X]) %ₘ vanishingPoly α = X ^ j := by
    rw [pow_zero, mul_one, Polynomial.modByMonic_eq_self_iff (monic_vanishingPoly α),
      Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree (monic_vanishingPoly α).ne_zero,
      natDegree_vanishingPoly]
    exact Nat.cast_lt.mpr hj
  rw [sigma, hmod, degSet_X_pow]

/-- Modified remainder `x mod* m` in `{0, 1, ..., m}` equal to `0` when `x = 0`, `m` when
`x > 0` and `m ∣ x`, and `x % m` otherwise (Remark 6). -/
@[expose] def modStar (x m : ℕ) : ℕ :=
  if x = 0 then 0 else if x % m = 0 then m else x % m

/-- Definitional equation for `modStar`. -/
theorem modStar_def (x m : ℕ) :
    modStar x m = if x = 0 then 0 else if x % m = 0 then m else x % m :=
  rfl

/-- `modStar` characterizes residues in `{1, ..., m}` for positive `x` and `m ≥ 1`. -/
theorem modStar_pos_lt {x m : ℕ} (hx : 0 < x) (hm : 0 < m) :
    0 < modStar x m ∧ modStar x m ≤ m := by
  rw [modStar, ite_eq_right (Nat.ne_of_gt hx)]
  split_ifs with hmod
  · exact ⟨hm, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero hmod, Nat.le_of_lt (Nat.mod_lt x hm)⟩

/-- `modStar x m` is congruent to `x` modulo `m`. -/
theorem modStar_modEq (x m : ℕ) : modStar x m ≡ x [MOD m] := by
  rw [modStar]
  split_ifs with hx hmod
  · subst hx; rfl
  · rw [Nat.ModEq, Nat.mod_self, hmod]
  · exact Nat.mod_modEq x m

/-- `modStar` characterization for `y ∈ {1, ..., m}` when `x > 0` and `m > 0`:
`modStar x m = y ↔ 1 ≤ y ∧ y ≤ m ∧ y ≡ x [MOD m]`. -/
theorem modStar_eq_iff_of_pos {x m y : ℕ} (hx : 0 < x) (hm : 0 < m) :
    modStar x m = y ↔ 1 ≤ y ∧ y ≤ m ∧ y ≡ x [MOD m] := by
  constructor
  · rintro rfl
    obtain ⟨hpos, hle⟩ := modStar_pos_lt hx hm
    exact ⟨hpos, hle, modStar_modEq x m⟩
  · rintro ⟨hy1, hym, hcong⟩
    have h1 := modStar_pos_lt hx hm
    have h2 : modStar x m ≡ y [MOD m] := (modStar_modEq x m).trans hcong.symm
    rcases lt_or_eq_of_le h1.2 with hlt1 | heq1
    · rcases lt_or_eq_of_le hym with hlt2 | heq2
      · rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h2
        exact h2
      · subst heq2
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_self] at h2
        omega
    · rw [heq1] at h2 ⊢
      rcases lt_or_eq_of_le hym with hlt2 | heq2
      · rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at h2
        omega
      · exact heq2.symm

/-- For `x > 0` and `0 < m`, `X ^ x ≡ X ^ (modStar x m) [MOD (X ^ (m + 1) - X)]` in `F[X]`. -/
private lemma X_pow_sub_X_pow_modStar_dvd {F : Type*} [Field F] {x m : ℕ}
    (hx : 0 < x) (hm : 0 < m) :
    (X ^ (m + 1) - X : F[X]) ∣ (X ^ x - X ^ modStar x m : F[X]) := by
  obtain ⟨hy1, _, hcong⟩ := (modStar_eq_iff_of_pos hx hm).mp rfl
  have hle : modStar x m ≤ x := by
    by_contra hlt
    push Not at hlt
    have hlt_m : x < m := by omega
    have hmod_ne : x % m ≠ 0 := by rw [Nat.mod_eq_of_lt hlt_m]; omega
    rw [modStar, ite_eq_right (Nat.ne_of_gt hx), ite_eq_right hmod_ne,
      Nat.mod_eq_of_lt hlt_m] at hlt
    omega
  obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' hle).mp hcong
  set s := modStar x m
  have hx_eq : x = s + m * r := by omega
  have hfac : (X ^ (m + 1) - X : F[X]) = X * (X ^ m - 1) := by
    rw [pow_succ', mul_sub, mul_one]
  rw [hfac, hx_eq, pow_add, pow_mul]
  have hdvd1 : (X ^ m - 1 : F[X]) ∣ ((X ^ m) ^ r - 1 ^ r) :=
    sub_dvd_pow_sub_pow (X ^ m) 1 r
  rw [one_pow] at hdvd1
  have hsplit : (X ^ s * (X ^ m) ^ r - X ^ s : F[X]) =
      (X * ((X ^ m) ^ r - 1)) * X ^ (s - 1) := by
    calc
      (X ^ s * (X ^ m) ^ r - X ^ s : F[X])
          = X ^ (s - 1 + 1) * ((X ^ m) ^ r - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hy1]
              ring
      _ = (X * ((X ^ m) ^ r - 1)) * X ^ (s - 1) := by
              rw [pow_succ']
              ring
  rw [hsplit]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left X hdvd1) _

/-- When `α : ι → F` is a bijection onto a finite field `F` of size `Q = Fintype.card F`,
`vanishingPoly α = X ^ Q - X`. -/
theorem vanishingPoly_eq_X_pow_sub_X {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {α : ι → F} (hα : Function.Bijective α) :
    vanishingPoly α = X ^ Fintype.card F - X := by
  have hQ2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hmonic : (X ^ Fintype.card F - X : F[X]).Monic :=
    Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]
      exact Nat.one_lt_cast.mpr (by omega))
  have hnatDeg : (X ^ Fintype.card F - X : F[X]).natDegree = Fintype.card F := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp; omega
  have hdiff_zero : vanishingPoly α - (X ^ Fintype.card F - X) = 0 := by
    apply eq_zero_of_natDegree_lt_of_eval_vanishing Function.injective_id
    · have hvp_deg : (vanishingPoly α).natDegree = Fintype.card F := by
        rw [natDegree_vanishingPoly, Fintype.card_congr (Equiv.ofBijective α hα)]
      by_cases hdiff : vanishingPoly α - (X ^ Fintype.card F - X) = 0
      · simp [hdiff]; omega
      · have hlt : (vanishingPoly α - (X ^ Fintype.card F - X)).degree <
            ((Fintype.card F : ℕ) : WithBot ℕ) := by
          have h1 : (vanishingPoly α).degree = ((Fintype.card F : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree (monic_vanishingPoly α).ne_zero, hvp_deg]
          have h2 : (X ^ Fintype.card F - X : F[X]).degree =
              ((Fintype.card F : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hnatDeg]
          exact (Polynomial.degree_sub_lt_left (h1.trans h2.symm) (monic_vanishingPoly α).ne_zero
            (by rw [(monic_vanishingPoly α).leadingCoeff, hmonic.leadingCoeff])).trans_eq h1
        rw [Polynomial.degree_eq_natDegree hdiff] at hlt
        exact Nat.cast_lt.mp hlt
    · intro a
      obtain ⟨j, rfl⟩ := hα.2 a
      simp only [id_eq, Polynomial.eval_sub, eval_vanishingPoly_self, Polynomial.eval_pow,
        Polynomial.eval_X, FiniteField.pow_card, sub_self]
  exact sub_eq_zero.mp hdiff_zero

/-- **Remark 6 (first part)**: when `α : ι → F` is a bijection onto `F`
(`n = Q = Fintype.card F`), `σ_i(j) = {j * q^i mod* (Q - 1)}`. -/
theorem sigma_of_bijective {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {α : ι → F} (hα : Function.Bijective α) (q i j : ℕ) :
    sigma α q i j = {modStar (j * q ^ i) (Fintype.card F - 1)} := by
  have hQ2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hm_pos : 0 < Fintype.card F - 1 := by omega
  have hvp : vanishingPoly α = X ^ Fintype.card F - X := vanishingPoly_eq_X_pow_sub_X hα
  rcases eq_or_ne (j * q ^ i) 0 with hx0 | hx_ne
  · have hmod : (X ^ (j * q ^ i) : F[X]) %ₘ vanishingPoly α = X ^ 0 := by
      have hn_pos : 0 < Fintype.card ι := by
        rw [Fintype.card_congr (Equiv.ofBijective α hα)]
        omega
      rw [hx0, pow_zero, Polynomial.modByMonic_eq_self_iff (monic_vanishingPoly α),
        Polynomial.degree_one, Polynomial.degree_eq_natDegree (monic_vanishingPoly α).ne_zero,
        natDegree_vanishingPoly]
      exact WithBot.coe_lt_coe.mpr hn_pos
    rw [sigma, hmod, degSet_X_pow, hx0, modStar, ite_eq_left rfl]
  · have hx_pos : 0 < j * q ^ i := Nat.pos_of_ne_zero hx_ne
    obtain ⟨_, hle_m⟩ := modStar_pos_lt hx_pos hm_pos
    have hlt_Q : modStar (j * q ^ i) (Fintype.card F - 1) < Fintype.card F := by omega
    have hlt_n : modStar (j * q ^ i) (Fintype.card F - 1) < Fintype.card ι := by
      rwa [Fintype.card_congr (Equiv.ofBijective α hα)]
    have hrem : (X ^ (j * q ^ i) : F[X]) %ₘ vanishingPoly α =
        X ^ modStar (j * q ^ i) (Fintype.card F - 1) := by
      have hdvd : vanishingPoly α ∣
          (X ^ (j * q ^ i) - X ^ modStar (j * q ^ i) (Fintype.card F - 1) : F[X]) := by
        rw [hvp, show Fintype.card F = (Fintype.card F - 1) + 1 by omega]
        exact X_pow_sub_X_pow_modStar_dvd hx_pos hm_pos
      rw [Polynomial.modByMonic_eq_of_dvd_sub (monic_vanishingPoly α) hdvd,
        Polynomial.modByMonic_eq_self_iff (monic_vanishingPoly α),
        Polynomial.degree_X_pow,
        Polynomial.degree_eq_natDegree (monic_vanishingPoly α).ne_zero, natDegree_vanishingPoly]
      exact Nat.cast_lt.mpr hlt_n
    rw [sigma, hrem, degSet_X_pow]

private lemma mod_pow_eq_sum_digits {q : ℕ} (hq : 0 < q) :
    ∀ (k x : ℕ), x % q ^ k = ∑ b ∈ Finset.range k, ((x / q ^ b) % q) * q ^ b
  | 0, x => by simp [Nat.mod_one]
  | k + 1, x => by
      rw [Finset.sum_range_succ', pow_zero, Nat.div_one, Nat.mul_one]
      have hdiv : ∀ b : ℕ, x / q ^ (b + 1) = (x / q) / q ^ b := fun b ↦ by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hterm : ∀ b : ℕ, ((x / q ^ (b + 1)) % q) * q ^ (b + 1) =
          (((x / q) / q ^ b) % q * q ^ b) * q := fun b ↦ by
        rw [hdiv b, pow_succ']
        ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← mod_pow_eq_sum_digits hq k (x / q), pow_succ', Nat.mod_mul]
      ring

private lemma sum_pred_mul_pow_eq_pow_sub_one {q : ℕ} (hq : 1 ≤ q) :
    ∀ t : ℕ, ∑ c ∈ Finset.range t, (q - 1) * q ^ c = q ^ t - 1
  | 0 => by simp
  | t + 1 => by
      rw [Finset.sum_range_succ, sum_pred_mul_pow_eq_pow_sub_one hq t]
      have hqt : 1 ≤ q ^ t := Nat.one_le_pow t q hq
      have hmul_le : q ^ t ≤ q * q ^ t := Nat.le_mul_of_pos_left _ (by omega)
      rw [pow_succ']
      zify [hq, hqt, show 1 ≤ q * q ^ t by omega]
      ring

private lemma add_mod_sub_cancel {t i z : ℕ} (ht : 0 < t) (hz : z < t) :
    ((z + i % t) % t + (t - i % t)) % t = z := by
  have hi_lt : i % t < t := Nat.mod_lt i ht
  by_cases hlt_t : z + i % t < t
  · rw [Nat.mod_eq_of_lt hlt_t]
    have hsum_t : z + i % t + (t - i % t) = z + t := by omega
    rw [hsum_t, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  · have hge_t : t ≤ z + i % t := by omega
    have hlt_2t : z + i % t - t < t := by omega
    have hmod_sub : (z + i % t) % t = z + i % t - t := by
      rw [Nat.mod_eq_sub_mod hge_t, Nat.mod_eq_of_lt hlt_2t]
    rw [hmod_sub]
    have hsum_eq : z + i % t - t + (t - i % t) = z := by omega
    rw [hsum_eq, Nat.mod_eq_of_lt hz]

/-- **Remark 6 (base-`q` circular shift)**: for `Q = q^t` (`q ≥ 2, t ≥ 1`) and
`x < Q`, `modStar (x * q^i) (Q - 1)` equals the base-`q` circular digit shift
`∑ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ ((b + i) % t)`. -/
theorem modStar_mul_pow_eq_baseExpansion_shift {q t i x : ℕ}
    (hq : 2 ≤ q) (ht : 1 ≤ t) (hx : x < q ^ t) :
    modStar (x * q ^ i) (q ^ t - 1) =
      ∑ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ ((b + i) % t) := by
  have hq0 : 0 < q := by omega
  have hqt2 : 2 ≤ q ^ t := le_trans (by simpa using hq) (Nat.pow_le_pow_right (by omega) ht)
  have hm_pos : 0 < q ^ t - 1 := by omega
  have hdecomp : x = ∑ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ b := by
    conv_lhs => rw [← Nat.mod_eq_of_lt hx]
    exact mod_pow_eq_sum_digits hq0 t x
  rcases eq_or_ne x 0 with rfl | hx_ne
  · simp [modStar]
  · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx_ne
    have hxi_pos : 0 < x * q ^ i := Nat.mul_pos hx_pos (pow_pos hq0 i)
    set S := ∑ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ ((b + i) % t)
    have hS1 : 1 ≤ S := by
      by_contra hS0
      have hzero : ∀ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ ((b + i) % t) = 0 := by
        intro b hb
        have hle := Finset.single_le_sum
          (f := fun c ↦ ((x / q ^ c) % q) * q ^ ((c + i) % t))
          (fun _ _ ↦ Nat.zero_le _) hb
        omega
      have hx0 : x = 0 := by
        rw [hdecomp]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have h0 := hzero b hb
        rcases mul_eq_zero.mp h0 with hd | hp
        · simp [hd]
        · exact absurd hp (Nat.ne_of_gt (pow_pos hq0 _))
      exact hx_ne hx0
    have hSm : S ≤ q ^ t - 1 := by
      have hub : S ≤ ∑ b ∈ Finset.range t, (q - 1) * q ^ ((b + i) % t) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        refine Nat.mul_le_mul_right _ ?_
        have hmod_lt := Nat.mod_lt (x / q ^ b) hq0
        omega
      have hbij : ∑ b ∈ Finset.range t, (q - 1) * q ^ ((b + i) % t) =
          ∑ c ∈ Finset.range t, (q - 1) * q ^ c := by
        refine Finset.sum_bij (fun b _ ↦ (b + i) % t) ?_ ?_ ?_ ?_
        · intro b _
          exact Finset.mem_range.mpr (Nat.mod_lt _ ht)
        · intro b₁ hb₁ b₂ hb₂ heq
          rw [Finset.mem_range] at hb₁ hb₂
          have h1 : (b₁ + i) % t = ((b₁ % t) + (i % t)) % t := Nat.add_mod b₁ i t
          have h2 : (b₂ + i) % t = ((b₂ % t) + (i % t)) % t := Nat.add_mod b₂ i t
          rw [Nat.mod_eq_of_lt hb₁] at h1
          rw [Nat.mod_eq_of_lt hb₂] at h2
          rw [h1, h2] at heq
          have hsub := congrArg (fun z ↦ (z + (t - i % t)) % t) heq
          rw [add_mod_sub_cancel ht hb₁, add_mod_sub_cancel ht hb₂] at hsub
          exact hsub
        · intro c hc
          rw [Finset.mem_range] at hc
          refine ⟨(c + (t - i % t)) % t, Finset.mem_range.mpr (Nat.mod_lt _ ht), ?_⟩
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hi_lt : i % t < t := Nat.mod_lt i ht
          have hi_le : i % t ≤ i := Nat.mod_le i t
          have hdvd_t : t ∣ (i - i % t) := ⟨i / t, by have := Nat.mod_add_div i t; omega⟩
          obtain ⟨r, hr⟩ := hdvd_t
          have hsum_t' : c + (t - i % t) + i = c + t * (r + 1) := by
            calc
              c + (t - i % t) + i = c + t + (i - i % t) := by omega
              _ = c + t + t * r := by rw [hr]
              _ = c + t * (r + 1) := by ring
          rw [hsum_t', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
        · intro _ _; rfl
      exact hub.trans (hbij.trans_le (le_of_eq (sum_pred_mul_pow_eq_pow_sub_one (by omega) t)))
    have hqt_mod : q ^ t ≡ 1 [MOD (q ^ t - 1)] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q ^ t)).mpr dvd_rfl).symm
    have hSmod : S ≡ x * q ^ i [MOD (q ^ t - 1)] := by
      have hterm : ∀ b : ℕ,
          ((x / q ^ b) % q) * q ^ ((b + i) % t) ≡
            ((x / q ^ b) % q) * q ^ (b + i) [MOD (q ^ t - 1)] := by
        intro b
        refine Nat.ModEq.mul_left _ ?_
        have hdiv_mod : (b + i) % t + t * ((b + i) / t) = b + i := Nat.mod_add_div (b + i) t
        conv_rhs => rw [← hdiv_mod, pow_add, pow_mul]
        have hpow_one : (q ^ t) ^ ((b + i) / t) ≡ 1 [MOD (q ^ t - 1)] := by
          simpa using hqt_mod.pow ((b + i) / t)
        simpa using Nat.ModEq.mul_left (q ^ ((b + i) % t)) hpow_one.symm
      have hsum_mod :
          S ≡ ∑ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ (b + i) [MOD (q ^ t - 1)] := by
        dsimp only [S]
        induction Finset.range t using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (hterm a).add ih
      have hmul_eq : (∑ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ (b + i)) = x * q ^ i := by
        calc
          ∑ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ (b + i)
              = ∑ b ∈ Finset.range t, (((x / q ^ b) % q) * q ^ b) * q ^ i := by
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  rw [pow_add, mul_assoc]
          _ = (∑ b ∈ Finset.range t, ((x / q ^ b) % q) * q ^ b) * q ^ i := by
                  rw [← Finset.sum_mul]
          _ = x * q ^ i := by rw [← hdecomp]
      rwa [hmul_eq] at hsum_mod
    exact (modStar_eq_iff_of_pos hxi_pos hm_pos).mpr ⟨hS1, hSm, hSmod⟩

end SigmaDefinition

/-! ### Good Triples (Definition 8) and Consistent Polynomials (Definition 9) -/

section GoodAndConsistent

/-- A triple `(jMin, jMax, d)` is **good** for the Reed–Solomon code of dimension `k` over `F / B`
with evaluation points `α : ι → F` (Definition 8, with `jMin ≤ d` relaxing `jMin < d` to include
valid boundary cases). -/
structure IsGoodTuple (B F : Type*) {ι : Type*} [Field B] [Fintype B] [Field F] [Algebra B F]
    [Fintype ι] (α : ι → F) (k jMin jMax d : ℕ) : Prop where
  /-- Positivity of `jMin`. -/
  jMin_pos : 0 < jMin
  /-- Ordering `jMin ≤ jMax`. -/
  jMin_le_jMax : jMin ≤ jMax
  /-- Lower bound `jMin ≤ d`. -/
  jMin_le_d : jMin ≤ d
  /-- Upper bound `d < n`. -/
  d_lt : d < Fintype.card ι
  /-- Upper bound `jMax + k - 1 < n`. -/
  jMax_add_lt : jMax + k - 1 < Fintype.card ι
  /-- Frobenius exclusion `d ∉ ⋃_{j = jMin}^{jMax + k - 1} σ_i(j)` for `1 ≤ i < [F : B]`. -/
  no_sigma_mem : ∀ i : ℕ, 1 ≤ i → i < Module.finrank B F →
    ∀ j ∈ Finset.Icc jMin (jMax + k - 1), d ∉ sigma α (Fintype.card B) i j
  /-- Degree coverage `d ∈ ⋃_{j = jMin}^{jMax + k - 1} σ_0(j)`. -/
  mem_sigma_zero : ∃ j ∈ Finset.Icc jMin (jMax + k - 1), d ∈ sigma α (Fintype.card B) 0 j

/-- Lower window endpoint `ℓ_min = max(0, d - jMax)` (`eq:ells`). -/
@[expose] def ellMin (jMax d : ℕ) : ℕ :=
  d - jMax

/-- Definitional equation for `ellMin`. -/
theorem ellMin_def (jMax d : ℕ) : ellMin jMax d = d - jMax := rfl

/-- Upper window endpoint `ℓ_max = min(k - 1, d - jMin)` (`eq:ells`). -/
@[expose] def ellMax (k jMin d : ℕ) : ℕ :=
  min (k - 1) (d - jMin)

/-- Definitional equation for `ellMax`. -/
theorem ellMax_def (k jMin d : ℕ) : ellMax k jMin d = min (k - 1) (d - jMin) := rfl

/-- A polynomial `v : F[X]` is **consistent** with `p : Fin k → F` with respect to `(d, jMin, jMax)`
if `v` has support contained in `[jMin, jMax]` and `v.coeff j = p ⟨d - j, _⟩` whenever `j ≤ d` and
`d - j < k` (Definition 9). -/
@[expose] def IsConsistent {F : Type*} [Semiring F]
    (k jMin jMax d : ℕ) (p : Fin k → F) (v : F[X]) : Prop :=
  (∀ j : ℕ, v.coeff j ≠ 0 → jMin ≤ j ∧ j ≤ jMax) ∧
    ∀ j : ℕ, jMin ≤ j → j ≤ jMax → (hj : j ≤ d ∧ d - j < k) → v.coeff j = p ⟨d - j, hj.2⟩

/-- Explicit canonical consistent polynomial
`v(X) = ∑_{j = max(d + 1 - k, jMin)}^{min(d, jMax)} p_{d - j} X^j` (`framework.tex:57`). -/
noncomputable def defaultConsistentPoly {F : Type*} [Semiring F] (k jMin jMax d : ℕ)
    (p : Fin k → F) : F[X] :=
  ∑ j ∈ Finset.Icc (max (d + 1 - k) jMin) (min d jMax),
    if h : j ≤ d ∧ d - j < k then Polynomial.C (p ⟨d - j, h.2⟩) * X ^ j else 0

private lemma finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- `defaultConsistentPoly k jMin jMax d p` is consistent with `p`. -/
theorem isConsistent_defaultConsistentPoly {F : Type*} [Semiring F]
    (k jMin jMax d : ℕ) (p : Fin k → F) :
    IsConsistent k jMin jMax d p (defaultConsistentPoly k jMin jMax d p) := by
  constructor
  · intro j hj
    rw [defaultConsistentPoly, finset_sum_coeff] at hj
    obtain ⟨m, hm, hmj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [Finset.mem_Icc] at hm
    split_ifs at hmj with hcond
    · rw [Polynomial.coeff_C_mul_X_pow] at hmj
      split_ifs at hmj with heq
      · subst heq
        exact ⟨le_trans (le_max_right _ _) hm.1, le_trans hm.2 (min_le_right _ _)⟩
      · exact absurd rfl hmj
    · exact absurd rfl hmj
  · intro j hj1 hj2 hj
    rw [defaultConsistentPoly, finset_sum_coeff]
    have hj_mem : j ∈ Finset.Icc (max (d + 1 - k) jMin) (min d jMax) := by
      rw [Finset.mem_Icc]
      refine ⟨max_le ?_ hj1, le_min hj.1 hj2⟩
      omega
    rw [Finset.sum_eq_single j
      (fun m _ hmj ↦ by
        split_ifs with hcond
        · simp [Ne.symm hmj]
        · simp)
      (fun hnot ↦ False.elim (hnot hj_mem))]
    rw [dite_eq_left hj, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]

end GoodAndConsistent

/-! ### Trace-Residue Parity Lemma (Lemma 10) and Main Framework (Theorem 11) -/

section ParityAndFramework

private lemma add_pow_char_pow' {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (a b : R) : ∀ m : ℕ, (a + b) ^ p ^ m = a ^ p ^ m + b ^ p ^ m
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_char_pow' p a b m, add_pow_char]

private lemma sum_pow_char_pow {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] {ι : Type*} (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ s, f i) ^ p ^ m = ∑ i ∈ s, f i ^ p ^ m := by
  classical
  have hp_prime : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact zero_pow (Nat.ne_of_gt (pow_pos hp_prime.pos m))
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_char_pow', ih, Finset.sum_insert ha]

private lemma modByMonic_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) {M : F[X]} (hM : M.Monic) :
    (∑ i ∈ s, f i) %ₘ M = ∑ i ∈ s, (f i %ₘ M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.zero_modByMonic]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have huniq := (Polynomial.div_modByMonic_unique
        (f := f a + ∑ i ∈ s, f i)
        (f a /ₘ M + (∑ i ∈ s, f i) /ₘ M)
        (f a %ₘ M + ∑ i ∈ s, (f i %ₘ M)) hM ⟨?_, ?_⟩).2
      · exact huniq
      · calc
          (f a %ₘ M + ∑ i ∈ s, (f i %ₘ M)) + M * (f a /ₘ M + (∑ i ∈ s, f i) /ₘ M)
              = (f a %ₘ M + M * (f a /ₘ M)) +
                  ((∑ i ∈ s, f i) %ₘ M + M * ((∑ i ∈ s, f i) /ₘ M)) := by
                  rw [ih]; ring
          _ = f a + ∑ i ∈ s, f i := by
                  rw [Polynomial.modByMonic_add_div, Polynomial.modByMonic_add_div]
      · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact Polynomial.degree_modByMonic_lt (f a) hM
        · rw [← ih]
          exact Polynomial.degree_modByMonic_lt _ hM

private lemma C_mul_modByMonic {F : Type*} [Field F] (c : F) (P : F[X])
    {M : F[X]} (hM : M.Monic) :
    (Polynomial.C c * P) %ₘ M = Polynomial.C c * (P %ₘ M) := by
  by_cases hc : c = 0
  · subst hc; simp [Polynomial.zero_modByMonic]
  · have hdeg_lt : (Polynomial.C c * (P %ₘ M)).degree < M.degree := by
      rw [Polynomial.degree_C_mul hc]
      exact Polynomial.degree_modByMonic_lt P hM
    exact (Polynomial.div_modByMonic_unique
      (f := Polynomial.C c * P)
      (Polynomial.C c * (P /ₘ M))
      (Polynomial.C c * (P %ₘ M)) hM ⟨by
        calc
          Polynomial.C c * (P %ₘ M) + M * (Polynomial.C c * (P /ₘ M))
              = Polynomial.C c * (P %ₘ M + M * (P /ₘ M)) := by ring
          _ = Polynomial.C c * P := by rw [Polynomial.modByMonic_add_div P M], hdeg_lt⟩).2

/-- **Lemma 10**: suppose `(jMin, jMax, d)` is good for the Reed–Solomon code of
dimension `k` (`1 ≤ k ≤ n`) with evaluation points `α`, `p : Fin k → F` has support in
`[ellMin, ellMax]`, and `v : F[X]` is consistent with `p`. If `g : Fin k → F` satisfies
`g(α_j) ∈ (span_B {v(α_j)})^{⊥_B}` for all `j : ι` (where `g(X) = ∑_{ℓ=0}^{k-1} g_ℓ X^ℓ`),
then `g ⬝ᵥ p = 0`. -/
theorem forall_mem_traceOrtho_imp_dotProduct_eq_zero
    {B F ι : Type*} [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι)
    {jMin jMax d : ℕ} (hgood : IsGoodTuple B F α k jMin jMax d)
    {p : Fin k → F}
    (hp_supp : ∀ ℓ : Fin k, p ℓ ≠ 0 → ellMin jMax d ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ ellMax k jMin d)
    {v : F[X]} (hv : IsConsistent k jMin jMax d p v)
    (g : Fin k → F)
    (hg : ∀ j : ι,
      (∑ ℓ : Fin k, g ℓ * α j ^ (ℓ : ℕ)) ∈ traceOrtho B F (Submodule.span B {v.eval (α j)})) :
    g ⬝ᵥ p = 0 := by
  classical
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  have ht_pos : 0 < t := Module.finrank_pos
  let gPoly : F[X] := ∑ ℓ : Fin k, Polynomial.C (g ℓ) * X ^ (ℓ : ℕ)
  have hgPoly_eval : ∀ a : F, gPoly.eval a = ∑ ℓ : Fin k, g ℓ * a ^ (ℓ : ℕ) := by
    intro a
    simp [gPoly, Polynomial.eval_finsetSum]
  have htrace_zero : ∀ j : ι, Algebra.trace B F ((v * gPoly).eval (α j)) = 0 := by
    intro j
    have hmem := (mem_traceOrtho_span_singleton).mp (hg j)
    rw [Polynomial.eval_mul, hgPoly_eval (α j), mul_comm]
    exact hmem
  let P : F[X] := ∑ i ∈ Finset.range t, (v * gPoly) ^ (q ^ i)
  have hP_eval : ∀ j : ι, P.eval (α j) = 0 := by
    intro j
    have htr := FiniteField.algebraMap_trace_eq_sum_pow B F ((v * gPoly).eval (α j))
    rw [htrace_zero j, map_zero, Nat.card_eq_fintype_card] at htr
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_pow]
    exact htr.symm
  let R : F[X] := P %ₘ vanishingPoly α
  have hR_zero : R = 0 := by
    apply eq_zero_of_natDegree_lt_of_eval_vanishing hα
    · have hvp_ne : vanishingPoly α ≠ 0 := (monic_vanishingPoly α).ne_zero
      have hdeg_lt := Polynomial.degree_modByMonic_lt P (monic_vanishingPoly α)
      by_cases hR0 : R = 0
      · simp [hR0]; omega
      · rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hvp_ne,
          natDegree_vanishingPoly] at hdeg_lt
        exact Nat.cast_lt.mp hdeg_lt
    · intro j
      rw [eval_modByMonic_vanishingPoly, hP_eval j]
  have hR_coeff : R.coeff d = 0 := by rw [hR_zero, Polynomial.coeff_zero]
  obtain ⟨charP_val, hcharF⟩ := CharP.exists F
  have hp_prime : charP_val.Prime := CharP.char_is_prime F charP_val
  have _ : Fact charP_val.Prime := ⟨hp_prime⟩
  have _ : CharP B charP_val := by
    rw [CharP.charP_iff_prime_eq_zero hp_prime]
    exact (algebraMap B F).injective (by simp)
  obtain ⟨mB, _, hcardB⟩ := FiniteField.card B charP_val
  have hq_pow : q = charP_val ^ mB.1 := hcardB
  have hv_sum : v = ∑ j ∈ Finset.Icc jMin jMax, Polynomial.C (v.coeff j) * X ^ j := by
    ext n
    rw [finset_sum_coeff]
    by_cases hn : n ∈ Finset.Icc jMin jMax
    · rw [Finset.sum_eq_single n
        (fun m _ hmn ↦ by simp [Ne.symm hmn])
        (fun hnot ↦ False.elim (hnot hn))]
      simp
    · rw [Finset.sum_eq_zero fun m hm ↦ by
        have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
        simp [hmn.symm]]
      by_contra hvn
      have hb := hv.1 n hvn
      exact hn (Finset.mem_Icc.mpr hb)
  have hterm_expand : ∀ i : ℕ,
      ((v * gPoly) ^ (q ^ i) %ₘ vanishingPoly α).coeff d =
        ∑ j ∈ Finset.Icc jMin jMax, ∑ ℓ : Fin k,
          v.coeff j ^ (q ^ i) * g ℓ ^ (q ^ i) *
            ((X ^ ((j + (ℓ : ℕ)) * q ^ i) : F[X]) %ₘ vanishingPoly α).coeff d := by
    intro i
    have hqi : q ^ i = charP_val ^ (mB.1 * i) := by rw [hq_pow, pow_mul]
    have hv_pow : v ^ (q ^ i) =
        ∑ j ∈ Finset.Icc jMin jMax, Polynomial.C (v.coeff j ^ (q ^ i)) * X ^ (j * q ^ i) := by
      conv_lhs => rw [hv_sum, hqi]
      rw [sum_pow_char_pow charP_val]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hqi, mul_pow, ← Polynomial.C_pow, ← pow_mul]
    have hg_pow : gPoly ^ (q ^ i) =
        ∑ ℓ : Fin k, Polynomial.C (g ℓ ^ (q ^ i)) * X ^ ((ℓ : ℕ) * q ^ i) := by
      dsimp only [gPoly]
      rw [hqi, sum_pow_char_pow charP_val]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← hqi, mul_pow, ← Polynomial.C_pow, ← pow_mul]
    have hprod : (v * gPoly) ^ (q ^ i) =
        ∑ j ∈ Finset.Icc jMin jMax, ∑ ℓ : Fin k,
          Polynomial.C (v.coeff j ^ (q ^ i) * g ℓ ^ (q ^ i)) * X ^ ((j + (ℓ : ℕ)) * q ^ i) := by
      rw [mul_pow, hv_pow, hg_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [map_mul, add_mul, pow_add]
      ring
    rw [hprod, modByMonic_sum _ _ (monic_vanishingPoly α), finset_sum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [modByMonic_sum _ _ (monic_vanishingPoly α), finset_sum_coeff]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [C_mul_modByMonic _ _ (monic_vanishingPoly α), Polynomial.coeff_C_mul]
  have hR_sum : R.coeff d =
      ∑ i ∈ Finset.range t, ∑ j ∈ Finset.Icc jMin jMax, ∑ ℓ : Fin k,
        v.coeff j ^ (q ^ i) * g ℓ ^ (q ^ i) *
          ((X ^ ((j + (ℓ : ℕ)) * q ^ i) : F[X]) %ₘ vanishingPoly α).coeff d := by
    dsimp only [R, P]
    rw [modByMonic_sum _ _ (monic_vanishingPoly α), finset_sum_coeff]
    exact Finset.sum_congr rfl fun i _ ↦ hterm_expand i
  rw [hR_coeff] at hR_sum
  have ht_split : ∃ t' : ℕ, t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨t', ht'⟩ := ht_split
  rw [ht', Finset.sum_range_succ'] at hR_sum
  have htail_zero :
      (∑ i' ∈ Finset.range t', ∑ j ∈ Finset.Icc jMin jMax, ∑ ℓ : Fin k,
        v.coeff j ^ (q ^ (i' + 1)) * g ℓ ^ (q ^ (i' + 1)) *
          ((X ^ ((j + (ℓ : ℕ)) * q ^ (i' + 1)) : F[X]) %ₘ vanishingPoly α).coeff d) = 0 := by
    refine Finset.sum_eq_zero fun i' hi' ↦ Finset.sum_eq_zero fun j hj ↦
      Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rw [Finset.mem_range] at hi'
    rw [Finset.mem_Icc] at hj
    have hjl_mem : j + (ℓ : ℕ) ∈ Finset.Icc jMin (jMax + k - 1) := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    have hnot_mem := hgood.no_sigma_mem (i' + 1) (by omega) (by omega) (j + (ℓ : ℕ)) hjl_mem
    rw [sigma, mem_degSet, not_not] at hnot_mem
    rw [hnot_mem, mul_zero]
  rw [htail_zero, zero_add] at hR_sum
  have hzero_term : ∀ j ∈ Finset.Icc jMin jMax, ∀ ℓ : Fin k,
      v.coeff j ^ (q ^ 0) * g ℓ ^ (q ^ 0) *
        ((X ^ ((j + (ℓ : ℕ)) * q ^ 0) : F[X]) %ₘ vanishingPoly α).coeff d =
      if d = j + (ℓ : ℕ) then v.coeff j * g ℓ else 0 := by
    intro j hj ℓ
    rw [Finset.mem_Icc] at hj
    have hlt_n : j + (ℓ : ℕ) < Fintype.card ι := by
      have := hgood.jMax_add_lt
      omega
    have hmod_self : (X ^ (j + (ℓ : ℕ)) : F[X]) %ₘ vanishingPoly α = X ^ (j + (ℓ : ℕ)) := by
      rw [Polynomial.modByMonic_eq_self_iff (monic_vanishingPoly α), Polynomial.degree_X_pow,
        Polynomial.degree_eq_natDegree (monic_vanishingPoly α).ne_zero, natDegree_vanishingPoly]
      exact Nat.cast_lt.mpr hlt_n
    rw [pow_zero, pow_one, pow_one, mul_one, hmod_self, Polynomial.coeff_X_pow]
    split_ifs with hdj
    · rw [mul_one]
    · rw [mul_zero]
  have hsingle_sum :
      (∑ j ∈ Finset.Icc jMin jMax, ∑ ℓ : Fin k,
        (if d = j + (ℓ : ℕ) then v.coeff j * g ℓ else 0)) = 0 := by
    calc
      (∑ j ∈ Finset.Icc jMin jMax, ∑ ℓ : Fin k,
          (if d = j + (ℓ : ℕ) then v.coeff j * g ℓ else 0))
          = ∑ j ∈ Finset.Icc jMin jMax, ∑ ℓ : Fin k,
              v.coeff j ^ (q ^ 0) * g ℓ ^ (q ^ 0) *
                ((X ^ ((j + (ℓ : ℕ)) * q ^ 0) : F[X]) %ₘ vanishingPoly α).coeff d := by
            refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
            exact (hzero_term j hj ℓ).symm
      _ = 0 := hR_sum.symm
  rw [Finset.sum_comm] at hsingle_sum
  have hcollapse : ∀ ℓ : Fin k,
      (∑ j ∈ Finset.Icc jMin jMax, (if d = j + (ℓ : ℕ) then v.coeff j * g ℓ else 0)) =
        p ℓ * g ℓ := by
    intro ℓ
    by_cases hwin : ellMin jMax d ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ ellMax k jMin d
    · dsimp only [ellMin, ellMax] at hwin
      have h2a : (ℓ : ℕ) ≤ d - jMin := le_trans hwin.2 (min_le_right _ _)
      have hjd : jMin ≤ d := hgood.jMin_le_d
      have hj_mem : d - (ℓ : ℕ) ∈ Finset.Icc jMin jMax := by
        rw [Finset.mem_Icc]
        omega
      have hsub_eq : d - (d - (ℓ : ℕ)) = (ℓ : ℕ) := by omega
      have hjd_le : d - (ℓ : ℕ) ≤ d ∧ d - (d - (ℓ : ℕ)) < k :=
        ⟨Nat.sub_le d _, by omega⟩
      have hsub_fin : (⟨d - (d - (ℓ : ℕ)), hjd_le.2⟩ : Fin k) = ℓ := by
        ext; exact hsub_eq
      rw [Finset.sum_eq_single (d - (ℓ : ℕ))
        (fun j _ hne ↦ by
          have hne' : d ≠ j + (ℓ : ℕ) := by omega
          rw [ite_eq_right hne'])
        (fun hnot ↦ False.elim (hnot hj_mem))]
      have heq_d : d = (d - (ℓ : ℕ)) + (ℓ : ℕ) := by omega
      rw [ite_eq_left heq_d, hv.2 (d - (ℓ : ℕ)) (Finset.mem_Icc.mp hj_mem).1
        (Finset.mem_Icc.mp hj_mem).2 hjd_le, hsub_fin]
    · have hp0 : p ℓ = 0 := by
        by_contra hpne
        exact hwin (hp_supp ℓ hpne)
      rw [hp0, zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hne : d ≠ j + (ℓ : ℕ) := by
        intro heq
        apply hwin
        refine ⟨?_, ?_⟩
        · dsimp only [ellMin]; omega
        · dsimp only [ellMax]; exact le_min (by omega) (by omega)
      rw [ite_eq_right hne]
  simp_rw [hcollapse] at hsingle_sum
  calc
    g ⬝ᵥ p = ∑ ℓ : Fin k, p ℓ * g ℓ := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _
    _ = 0 := hsingle_sum

/-- **Main Framework Theorem (Theorem 11, fault-tolerant version)**: suppose `(jMin, jMax, d)`
is good for the Reed–Solomon code of dimension `k` (`1 ≤ k ≤ n`) with injective evaluation points
`α : ι → F`, `P ⊆ {p : Fin k → F | supp p ⊆ [ellMin, ellMax]}`, and for each `p ∈ P`, `vOf p` is a
polynomial consistent with `p`. Then `φ p j := span_B {vOf p (α j)}` provides a linear evaluation
scheme for `P` and `grsVandermonde α 1 k` of bandwidth at most `(n - |I|) * ⌈log_2 |B|⌉` that
tolerates failures in `I = {j : ι | ∀ p ∈ P, vOf p (α j) = 0}`. -/
theorem exists_faultTolerantLinearEvaluationScheme_of_isGoodTuple
    {B F ι τ : Type*} [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (ζ : Module.Basis τ B F)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι)
    {jMin jMax d : ℕ} (hgood : IsGoodTuple B F α k jMin jMax d)
    {P : Set (Fin k → F)}
    (hP : ∀ p ∈ P, ∀ ℓ : Fin k, p ℓ ≠ 0 → ellMin jMax d ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ ellMax k jMin d)
    (vOf : (Fin k → F) → F[X])
    (hvOf : ∀ p ∈ P, IsConsistent k jMin jMax d p (vOf p)) :
    let φ : (Fin k → F) → (ι → Submodule B F) :=
      fun p j ↦ Submodule.span B {(vOf p).eval (α j)}
    let I : Set ι := {j : ι | ∀ p ∈ P, (vOf p).eval (α j) = 0}
    ProvidesLinearEvaluationScheme B (grsVandermonde α 1 k) ζ P φ
      (((Fintype.card ι - I.ncard) * Nat.clog 2 (Fintype.card B) : ℕ) : ℝ) ∧
    LinearSchemeToleratesFailures P φ I := by
  classical
  dsimp only
  let φ : (Fin k → F) → (ι → Submodule B F) :=
    fun p j ↦ Submodule.span B {(vOf p).eval (α j)}
  let I : Set ι := {j : ι | ∀ p ∈ P, (vOf p).eval (α j) = 0}
  have hI_tol : LinearSchemeToleratesFailures P φ I := by
    rw [linearSchemeToleratesFailures_iff]
    intro p hp j hj
    simp [φ, hj p hp]
  rw [providesLinearEvaluationScheme_iff]
  refine ⟨⟨Nat.cast_nonneg _, ?_⟩, hI_tol⟩
  intro p hp
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_grsVandermonde_mulVec_eq hα hkn p
    rw [isLinearEvaluationSchemeFor_iff]
    refine ⟨w, hw, ?_⟩
    rw [isLinearEvaluationSchemeFor_iff_mem_euclideanDual_span_inter
        (grsVandermonde α 1 k) ζ (φ p) w,
      generatedBy_grsVandermonde, ← reedSolomonCode_def, Submodule.mem_euclideanDual_span]
    rintro c ⟨hc_rs, hc_pi⟩
    obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp (range_reedSolomonEncode α k ▸ hc_rs)
    have hg_ortho : ∀ j : ι,
        (∑ ℓ : Fin k, g ℓ * α j ^ (ℓ : ℕ)) ∈
          traceOrtho B F (Submodule.span B {(vOf p).eval (α j)}) := by
      intro j
      have hj_mem := hc_pi j (Set.mem_univ j)
      rw [reedSolomonEncode_apply] at hj_mem
      exact hj_mem
    have hdot0 : g ⬝ᵥ p = 0 :=
      forall_mem_traceOrtho_imp_dotProduct_eq_zero hα hk1 hkn hgood (hP p hp) (hvOf p hp) g hg_ortho
    calc
      reedSolomonEncode α k g ⬝ᵥ w = ((grsVandermonde α 1 k)ᵀ *ᵥ g) ⬝ᵥ w := by
            rw [reedSolomonEncode_eq_mulVec_transpose]
      _ = ∑ j : ι, (∑ ℓ : Fin k, grsVandermonde α 1 k ℓ j * g ℓ) * w j := by
            simp [dotProduct, Matrix.mulVec_apply]
      _ = ∑ j : ι, ∑ ℓ : Fin k, g ℓ * (grsVandermonde α 1 k ℓ j * w j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = ∑ ℓ : Fin k, ∑ j : ι, g ℓ * (grsVandermonde α 1 k ℓ j * w j) := Finset.sum_comm
      _ = g ⬝ᵥ (grsVandermonde α 1 k *ᵥ w) := by
            simp [dotProduct, Matrix.mulVec_apply, Finset.mul_sum]
      _ = g ⬝ᵥ p := by rw [hw]
      _ = 0 := hdot0
  · have hncard : I.ncard = I.toFinset.card := Set.ncard_eq_toFinset_card' I
    rw [hncard]
    refine Nat.cast_le.mpr (linearSchemeBandwidth_le_of_finrank_le_one B
      (fun j ↦ ?_) (fun j hj ↦ ?_))
    · exact (finrank_span_le_card ({(vOf p).eval (α j)} : Set F)).trans (by simp)
    · rw [linearSchemeToleratesFailures_iff] at hI_tol
      exact hI_tol p hp j (Set.mem_toFinset.mp hj)

/-- **Main Framework Theorem (Theorem 11, plain version)**: suppose `(jMin, jMax, d)` is
good for the Reed–Solomon code of dimension `k` (`1 ≤ k ≤ n`) with injective evaluation points
`α : ι → F`, and `P ⊆ {p : Fin k → F | supp p ⊆ [ellMin, ellMax]}`. Then there exists a linear
evaluation scheme `φ` for `P` and `grsVandermonde α 1 k` of bandwidth at most `n * ⌈log_2 |B|⌉`. -/
theorem exists_linearEvaluationScheme_of_isGoodTuple
    {B F ι τ : Type*} [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (ζ : Module.Basis τ B F)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι)
    {jMin jMax d : ℕ} (hgood : IsGoodTuple B F α k jMin jMax d)
    {P : Set (Fin k → F)}
    (hP : ∀ p ∈ P, ∀ ℓ : Fin k, p ℓ ≠ 0 → ellMin jMax d ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ ellMax k jMin d) :
    ∃ φ : (Fin k → F) → (ι → Submodule B F),
      ProvidesLinearEvaluationScheme B (grsVandermonde α 1 k) ζ P φ
        ((Fintype.card ι * Nat.clog 2 (Fintype.card B) : ℕ) : ℝ) := by
  classical
  let vOf : (Fin k → F) → F[X] := fun p ↦ defaultConsistentPoly k jMin jMax d p
  have hmain := exists_faultTolerantLinearEvaluationScheme_of_isGoodTuple
    hα ζ hk1 hkn hgood hP vOf (fun p _ ↦ isConsistent_defaultConsistentPoly k jMin jMax d p)
  refine ⟨fun p j ↦ Submodule.span B {(vOf p).eval (α j)}, ?_⟩
  rw [providesLinearEvaluationScheme_iff]
  refine ⟨Nat.cast_nonneg _, fun p hp ↦ ?_⟩
  have hmain1 := hmain.1
  rw [providesLinearEvaluationScheme_iff] at hmain1
  obtain ⟨hsch, hbw⟩ := hmain1.2 p hp
  refine ⟨hsch, hbw.trans (Nat.cast_le.mpr ?_)⟩
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end ParityAndFramework

end Papers.arxiv_2107_11847
