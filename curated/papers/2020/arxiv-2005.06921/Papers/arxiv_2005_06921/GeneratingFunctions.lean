module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myna Vajha, Vinayak Ramkumar, Mayank
   Jhamtani, P. Vijay Kumar, "On the Performance Analysis of Streaming Codes over the
   Gilbert-Elliott Channel", arXiv:2005.06921 (v1), https://arxiv.org/abs/2005.06921v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06921.StateCounts
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Generating Functions and Closed-Form State-Count Coefficients (`arXiv:2005.06921v1`)

Formalization of the bivariate generating-function derivation in Section 3.1 (`sec:comp_prob`,
lines 312–363 and Fig. 4) of Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, and P. Vijay Kumar,
*On the Performance Analysis of Streaming Codes over the Gilbert-Elliott Channel*
(`arXiv:2005.06921v1`, `GE_rev_v11_full.tex`):

- **Bivariate generating functions (`\eqref{eq:genfn}`)**: `goodBadGenFun` ($G_B(L, Z)$),
  `badBadGenFun` ($B_B(L, Z)$), `genFunDenom` ($D(L, Z)$), `constantCoeff_genFunDenom`,
  `isUnit_genFunDenom`, `goodBadGenFun_badBadGenFun_rec`, and `goodBadGenFun_badBadGenFun_eq`.
- **Inverse denominator coefficients (`\eqref{eq:gbfromm}`)**: `mCoeff` ($m(n, r)$),
  `goodBadCountProb_eq_mCoeff`, and `badBadCountProb_eq_mCoeff`.
- **Explicit binomial expansion (`\eqref{eq:mnr}`)**: `mCoeff_eq_sum`.

## Source correspondence

In `GE_rev_v11_full.tex` (Section 3.1, lines 312–363):
- `\eqref{eq:genfn}` (lines 312–339, Fig. 4): `goodBadGenFun`, `badBadGenFun`, `genFunDenom`,
  `goodBadGenFun_badBadGenFun_rec`, `goodBadGenFun_badBadGenFun_eq`.
- `\eqref{eq:gbfromm}` (lines 343–354): `mCoeff`, `goodBadCountProb_eq_mCoeff`,
  `badBadCountProb_eq_mCoeff`.
- `\eqref{eq:mnr}` (lines 355–363): `mCoeff_eq_sum`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_06921

open scoped BigOperators
open InformationTheory

/-! ### 1. Bivariate generating functions and closed-form inversion -/

section GeneratingFunctions

/-- Bivariate generating function $G_B(L, Z) = \sum_{n,r \ge 0} g_B(n, r, \pi) L^n Z^r$ in
`MvPowerSeries (Fin 2) ℝ`, with $L = X_0$ and $Z = X_1$. -/
def goodBadGenFun (ch : GilbertElliottChannel) (π : ℝ) : MvPowerSeries (Fin 2) ℝ :=
  fun d ↦ goodBadCountProb ch π (d 0) (d 1)

/-- Definitional unfolding of `goodBadGenFun`. -/
lemma goodBadGenFun_def (ch : GilbertElliottChannel) (π : ℝ) :
    goodBadGenFun ch π = fun d ↦ goodBadCountProb ch π (d 0) (d 1) := by rfl

/-- Coefficient extraction for `goodBadGenFun`. -/
@[simp]
theorem coeff_goodBadGenFun (ch : GilbertElliottChannel) (π : ℝ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (goodBadGenFun ch π) = goodBadCountProb ch π (d 0) (d 1) := by rfl

/-- Bivariate generating function $B_B(L, Z) = \sum_{n,r \ge 0} b_B(n, r, \pi) L^n Z^r$ in
`MvPowerSeries (Fin 2) ℝ`, with $L = X_0$ and $Z = X_1$. -/
def badBadGenFun (ch : GilbertElliottChannel) (π : ℝ) : MvPowerSeries (Fin 2) ℝ :=
  fun d ↦ badBadCountProb ch π (d 0) (d 1)

/-- Definitional unfolding of `badBadGenFun`. -/
lemma badBadGenFun_def (ch : GilbertElliottChannel) (π : ℝ) :
    badBadGenFun ch π = fun d ↦ badBadCountProb ch π (d 0) (d 1) := by rfl

/-- Coefficient extraction for `badBadGenFun`. -/
@[simp]
theorem coeff_badBadGenFun (ch : GilbertElliottChannel) (π : ℝ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (badBadGenFun ch π) = badBadCountProb ch π (d 0) (d 1) := by rfl

/-- Characteristic denominator $D(L, Z) = 1 - (1 - \alpha) L - (1 - \beta) L Z +
(1 - \alpha - \beta) Z L^2$ of the Gilbert–Elliott state-count generating functions. -/
def genFunDenom (ch : GilbertElliottChannel) : MvPowerSeries (Fin 2) ℝ :=
  1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0 -
    MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1 +
    MvPowerSeries.C (1 - ch.alpha - ch.beta) * MvPowerSeries.X 1 * (MvPowerSeries.X 0) ^ 2

/-- Definitional unfolding of `genFunDenom`. -/
lemma genFunDenom_def (ch : GilbertElliottChannel) :
    genFunDenom ch =
      1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0 -
        MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1 +
        MvPowerSeries.C (1 - ch.alpha - ch.beta) * MvPowerSeries.X 1 *
          (MvPowerSeries.X 0) ^ 2 := by rfl

/-- Constant coefficient of `genFunDenom ch` is `1`. -/
@[simp]
theorem constantCoeff_genFunDenom (ch : GilbertElliottChannel) :
    MvPowerSeries.constantCoeff (genFunDenom ch) = 1 := by
  simp [genFunDenom_def]

/-- `genFunDenom ch` is a unit in `MvPowerSeries (Fin 2) ℝ`. -/
theorem isUnit_genFunDenom (ch : GilbertElliottChannel) : IsUnit (genFunDenom ch) :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private lemma coeff_mul_X0 (f : MvPowerSeries (Fin 2) ℝ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 0 * f) =
      if 0 < d 0 then MvPowerSeries.coeff (d - Finsupp.single 0 1) f else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single (0 : Fin 2) 1 ≤ d ↔ 0 < d 0 := by
    rw [Finsupp.single_le_iff]; omega
  simp [hle]

private lemma coeff_mul_X0_X1 (f : MvPowerSeries (Fin 2) ℝ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 0 * MvPowerSeries.X 1 * f) =
      if 0 < d 0 ∧ 0 < d 1 then
        MvPowerSeries.coeff (d - Finsupp.single 0 1 - Finsupp.single 1 1) f
      else 0 := by
  rw [mul_assoc, coeff_mul_X0]
  by_cases h0 : 0 < d 0
  · simp only [h0, true_and, ↓reduceIte]
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
    have hle : Finsupp.single (1 : Fin 2) 1 ≤ d - Finsupp.single 0 1 ↔ 0 < d 1 := by
      rw [Finsupp.single_le_iff]
      change 1 ≤ d 1 - Finsupp.single (0 : Fin 2) 1 1 ↔ 0 < d 1
      rw [Finsupp.single_eq_of_ne (by decide)]
      omega
    simp [hle]
  · simp [h0]

/-- Coupled linear generating-function recurrence satisfied by `goodBadGenFun` and
`badBadGenFun`. -/
theorem goodBadGenFun_badBadGenFun_rec (ch : GilbertElliottChannel) (π : ℝ) :
    goodBadGenFun ch π =
        MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0 * goodBadGenFun ch π +
          MvPowerSeries.C ch.beta * MvPowerSeries.X 0 * badBadGenFun ch π +
          MvPowerSeries.C π ∧
      badBadGenFun ch π =
        MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
            goodBadGenFun ch π +
          MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
            badBadGenFun ch π +
          MvPowerSeries.C (1 - π) := by
  constructor
  · ext d
    simp only [map_add, coeff_goodBadGenFun, mul_assoc, MvPowerSeries.coeff_C_mul, coeff_mul_X0]
    cases hn : d 0 with
    | zero =>
      have hd : d = 0 ↔ d 1 = 0 := ⟨fun h ↦ by simp [h], fun h1 ↦ by
        ext i; fin_cases i <;> simp [hn, h1]⟩
      classical
      rw [MvPowerSeries.coeff_C]; simp [hd]
    | succ n =>
      have hne : d ≠ 0 := fun h ↦ by simp [h] at hn
      rw [MvPowerSeries.coeff_C_of_ne_zero hne, add_zero]
      simp [hn, goodBadCountProb_succ]
  · ext d
    simp only [map_add, coeff_badBadGenFun, mul_assoc, MvPowerSeries.coeff_C_mul]
    have h01 :
        MvPowerSeries.coeff d
            (MvPowerSeries.X 0 * (MvPowerSeries.X 1 * goodBadGenFun ch π)) =
          if 0 < d 0 ∧ 0 < d 1 then goodBadCountProb ch π (d 0 - 1) (d 1 - 1) else 0 := by
      rw [← mul_assoc, coeff_mul_X0_X1]; split_ifs <;> simp
    have h02 :
        MvPowerSeries.coeff d
            (MvPowerSeries.X 0 * (MvPowerSeries.X 1 * badBadGenFun ch π)) =
          if 0 < d 0 ∧ 0 < d 1 then badBadCountProb ch π (d 0 - 1) (d 1 - 1) else 0 := by
      rw [← mul_assoc, coeff_mul_X0_X1]; split_ifs <;> simp
    rw [h01, h02]
    cases hn : d 0 with
    | zero =>
      have hd : d = 0 ↔ d 1 = 0 := ⟨fun h ↦ by simp [h], fun h1 ↦ by
        ext i; fin_cases i <;> simp [hn, h1]⟩
      classical
      rw [MvPowerSeries.coeff_C]; simp [hd]
    | succ n =>
      have hne : d ≠ 0 := fun h ↦ by simp [h] at hn
      rw [MvPowerSeries.coeff_C_of_ne_zero hne, add_zero]
      cases hr : d 1 with
      | zero => simp
      | succ r => simp [badBadCountProb_succ_succ]

/-- Closed-form matrix solution for `goodBadGenFun` and `badBadGenFun`, in both denominator
cleared and `(genFunDenom ch)⁻¹` forms. -/
theorem goodBadGenFun_badBadGenFun_eq (ch : GilbertElliottChannel) (π : ℝ) :
    IsUnit (genFunDenom ch) ∧
      genFunDenom ch * goodBadGenFun ch π =
        (1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
            MvPowerSeries.C π +
          MvPowerSeries.C ch.beta * MvPowerSeries.X 0 * MvPowerSeries.C (1 - π) ∧
      genFunDenom ch * badBadGenFun ch π =
        MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
            MvPowerSeries.C π +
          (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) *
            MvPowerSeries.C (1 - π) ∧
      goodBadGenFun ch π =
        (genFunDenom ch)⁻¹ *
          ((1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
              MvPowerSeries.C π +
            MvPowerSeries.C ch.beta * MvPowerSeries.X 0 * MvPowerSeries.C (1 - π)) ∧
      badBadGenFun ch π =
        (genFunDenom ch)⁻¹ *
          (MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
              MvPowerSeries.C π +
            (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) *
              MvPowerSeries.C (1 - π)) := by
  obtain ⟨hG, hB⟩ := goodBadGenFun_badBadGenFun_rec ch π
  have hG' :
      (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) * goodBadGenFun ch π =
        MvPowerSeries.C ch.beta * MvPowerSeries.X 0 * badBadGenFun ch π + MvPowerSeries.C π := by
    calc (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) * goodBadGenFun ch π
        = goodBadGenFun ch π -
            MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0 * goodBadGenFun ch π := by ring
      _ = _ := by nth_rw 1 [hG]; ring
  have hB' :
      (1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
          badBadGenFun ch π =
        MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1 * goodBadGenFun ch π +
          MvPowerSeries.C (1 - π) := by
    calc (1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
            badBadGenFun ch π
        = badBadGenFun ch π -
            MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
              badBadGenFun ch π := by ring
      _ = _ := by nth_rw 1 [hB]; ring
  have hDet :
      genFunDenom ch =
        (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) *
            (1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) -
          (MvPowerSeries.C ch.beta * MvPowerSeries.X 0) *
            (MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
    rw [genFunDenom_def]
    have hcoeff :
        MvPowerSeries.C (σ := Fin 2) (1 - ch.alpha - ch.beta) =
          MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.C (1 - ch.beta) -
            MvPowerSeries.C ch.beta * MvPowerSeries.C ch.alpha := by
      rw [← map_mul, ← map_mul, ← map_sub]; congr 1; ring
    rw [hcoeff]; ring
  have hDG :
      genFunDenom ch * goodBadGenFun ch π =
        (1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
            MvPowerSeries.C π +
          MvPowerSeries.C ch.beta * MvPowerSeries.X 0 * MvPowerSeries.C (1 - π) := by
    have hB'' :
        MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1 * goodBadGenFun ch π =
          (1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
              badBadGenFun ch π - MvPowerSeries.C (1 - π) := by rw [hB']; ring
    calc genFunDenom ch * goodBadGenFun ch π
        = (1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
              ((1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) *
                goodBadGenFun ch π) -
            (MvPowerSeries.C ch.beta * MvPowerSeries.X 0) *
              (MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
                goodBadGenFun ch π) := by rw [hDet]; ring
      _ = _ := by rw [hG', hB'']; ring
  have hDB :
      genFunDenom ch * badBadGenFun ch π =
        MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.C π +
          (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) *
            MvPowerSeries.C (1 - π) := by
    have hG'' :
        MvPowerSeries.C ch.beta * MvPowerSeries.X 0 * badBadGenFun ch π =
          (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) * goodBadGenFun ch π -
            MvPowerSeries.C π := by rw [hG']; ring
    calc genFunDenom ch * badBadGenFun ch π
        = (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) *
              ((1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                badBadGenFun ch π) -
            (MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
              (MvPowerSeries.C ch.beta * MvPowerSeries.X 0 * badBadGenFun ch π) := by
            rw [hDet]; ring
      _ = _ := by rw [hB', hG'']; ring
  have hD0 : MvPowerSeries.constantCoeff (genFunDenom ch) ≠ 0 := by simp
  refine ⟨isUnit_genFunDenom ch, hDG, hDB, ?_, ?_⟩
  · rw [← hDG, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hD0, one_mul]
  · rw [← hDB, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hD0, one_mul]

end GeneratingFunctions

/-! ### 2. Coefficients of $M(L, Z) = D(L, Z)^{-1}$ and closed-form expressions -/

section MCoeffAndBinomialExpansion

/-- Coefficient `m(n, r)` of $L^n Z^r$ in the formal power series inverse
$M(L, Z) = D(L, Z)^{-1}$. -/
def mCoeff (ch : GilbertElliottChannel) (n r : ℕ) : ℝ :=
  MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 r) (genFunDenom ch)⁻¹

/-- Definitional unfolding of `mCoeff`. -/
lemma mCoeff_def (ch : GilbertElliottChannel) (n r : ℕ) :
    mCoeff ch n r =
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 r) (genFunDenom ch)⁻¹ := by
  rfl

private lemma coeff_invDenom_mul_X0 (ch : GilbertElliottChannel) (n r : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 r)
        ((genFunDenom ch)⁻¹ * MvPowerSeries.X 0) =
      if 0 < n then mCoeff ch (n - 1) r else 0 := by
  rw [mul_comm, coeff_mul_X0]
  have hd0 :
      (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) r : Fin 2 →₀ ℕ) 0 = n := by
    simp
  rw [hd0]
  split_ifs with hn
  · have hidx :
        (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 r) - Finsupp.single 0 1 =
          Finsupp.single 0 (n - 1) + Finsupp.single 1 r := by
      ext i; fin_cases i <;> simp
    rw [hidx, mCoeff_def]
  · rfl

private lemma coeff_invDenom_mul_X0_X1 (ch : GilbertElliottChannel) (n r : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 r)
        ((genFunDenom ch)⁻¹ * (MvPowerSeries.X 0 * MvPowerSeries.X 1)) =
      if 0 < n ∧ 0 < r then mCoeff ch (n - 1) (r - 1) else 0 := by
  rw [mul_comm, coeff_mul_X0_X1]
  have hd0 :
      (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) r : Fin 2 →₀ ℕ) 0 = n := by
    simp
  have hd1 :
      (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) r : Fin 2 →₀ ℕ) 1 = r := by
    simp
  rw [hd0, hd1]
  split_ifs with hnr
  · have hidx :
        (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 r) - Finsupp.single 0 1 -
            Finsupp.single 1 1 =
          Finsupp.single 0 (n - 1) + Finsupp.single 1 (r - 1) := by
      ext i; fin_cases i <;> simp
    rw [hidx, mCoeff_def]
  · rfl

/-- Closed-form formula for $g_B(n, r, \pi)$ in terms of `mCoeff`. -/
theorem goodBadCountProb_eq_mCoeff (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    goodBadCountProb ch π n r =
      π * mCoeff ch n r +
        ch.beta * (1 - π) * (if 0 < n then mCoeff ch (n - 1) r else 0) -
        (1 - ch.beta) * π * (if 0 < n ∧ 0 < r then mCoeff ch (n - 1) (r - 1) else 0) := by
  have hG := (goodBadGenFun_badBadGenFun_eq ch π).2.2.2.1
  have hrew :
      (genFunDenom ch)⁻¹ *
          ((1 - MvPowerSeries.C (1 - ch.beta) * MvPowerSeries.X 0 * MvPowerSeries.X 1) *
              MvPowerSeries.C π +
            MvPowerSeries.C ch.beta * MvPowerSeries.X 0 * MvPowerSeries.C (1 - π)) =
        MvPowerSeries.C π * (genFunDenom ch)⁻¹ +
          MvPowerSeries.C (ch.beta * (1 - π)) * ((genFunDenom ch)⁻¹ * MvPowerSeries.X 0) -
          MvPowerSeries.C ((1 - ch.beta) * π) *
            ((genFunDenom ch)⁻¹ * (MvPowerSeries.X 0 * MvPowerSeries.X 1)) := by
    simp only [map_mul]; ring
  rw [hrew] at hG
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 r)) hG
  rw [coeff_goodBadGenFun, map_sub, map_add, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, coeff_invDenom_mul_X0,
    coeff_invDenom_mul_X0_X1, ← mCoeff_def] at hc
  simpa using hc

/-- Closed-form formula for $b_B(n, r, \pi)$ in terms of `mCoeff`. -/
theorem badBadCountProb_eq_mCoeff (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    badBadCountProb ch π n r =
      (1 - π) * mCoeff ch n r -
        (1 - ch.alpha) * (1 - π) * (if 0 < n then mCoeff ch (n - 1) r else 0) +
        ch.alpha * π * (if 0 < n ∧ 0 < r then mCoeff ch (n - 1) (r - 1) else 0) := by
  have hB := (goodBadGenFun_badBadGenFun_eq ch π).2.2.2.2
  have hrew :
      (genFunDenom ch)⁻¹ *
          (MvPowerSeries.C ch.alpha * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
              MvPowerSeries.C π +
            (1 - MvPowerSeries.C (1 - ch.alpha) * MvPowerSeries.X 0) *
              MvPowerSeries.C (1 - π)) =
        MvPowerSeries.C (1 - π) * (genFunDenom ch)⁻¹ -
          MvPowerSeries.C ((1 - ch.alpha) * (1 - π)) *
            ((genFunDenom ch)⁻¹ * MvPowerSeries.X 0) +
          MvPowerSeries.C (ch.alpha * π) *
            ((genFunDenom ch)⁻¹ * (MvPowerSeries.X 0 * MvPowerSeries.X 1)) := by
    simp only [map_mul]; ring
  rw [hrew] at hB
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 r)) hB
  rw [coeff_badBadGenFun, map_add, map_sub, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, coeff_invDenom_mul_X0,
    coeff_invDenom_mul_X0_X1, ← mCoeff_def] at hc
  simpa using hc

private def denomStep (ch : GilbertElliottChannel) : MvPowerSeries (Fin 2) ℝ :=
  MvPowerSeries.X 0 *
    (MvPowerSeries.C (1 - ch.alpha) +
      (MvPowerSeries.C (1 - ch.beta) +
        MvPowerSeries.C (ch.alpha - (1 - ch.beta)) * MvPowerSeries.X 0) * MvPowerSeries.X 1)

private lemma genFunDenom_eq_one_sub (ch : GilbertElliottChannel) :
    genFunDenom ch = 1 - denomStep ch := by
  rw [genFunDenom_def, denomStep]
  have hcoeff :
      MvPowerSeries.C (σ := Fin 2) (ch.alpha - (1 - ch.beta)) =
        -MvPowerSeries.C (σ := Fin 2) (1 - ch.alpha - ch.beta) := by
    rw [← map_neg]; congr 1; ring
  rw [hcoeff]; ring

private lemma coeff_denomStep_pow_eq_zero (ch : GilbertElliottChannel) {d : Fin 2 →₀ ℕ} {a : ℕ}
    (ha : d 0 < a) :
    MvPowerSeries.coeff d (denomStep ch ^ a) = 0 := by
  have hpow : denomStep ch ^ a =
      MvPowerSeries.monomial (Finsupp.single 0 a) 1 *
        (MvPowerSeries.C (1 - ch.alpha) +
          (MvPowerSeries.C (1 - ch.beta) +
            MvPowerSeries.C (ch.alpha - (1 - ch.beta)) * MvPowerSeries.X 0) *
            MvPowerSeries.X 1) ^ a := by
    rw [denomStep, mul_pow, MvPowerSeries.X_pow_eq]
  rw [hpow, MvPowerSeries.coeff_monomial_mul, ite_eq_right_iff]
  intro hle
  have := hle 0
  simp only [Finsupp.single_eq_same] at this
  omega

private lemma inv_genFunDenom_coeff (ch : GilbertElliottChannel) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (genFunDenom ch)⁻¹ =
      ∑ a ∈ Finset.range (d 0 + 1), MvPowerSeries.coeff d (denomStep ch ^ a) := by
  let invSer : MvPowerSeries (Fin 2) ℝ :=
    fun e ↦ ∑ a ∈ Finset.range (e 0 + 1), MvPowerSeries.coeff e (denomStep ch ^ a)
  have hmul : invSer * genFunDenom ch = 1 := by
    rw [mul_comm, genFunDenom_eq_one_sub]
    ext e
    let N := e 0 + 1
    have hcoeff_inv : ∀ p ∈ Finset.antidiagonal e,
        MvPowerSeries.coeff p.2 invSer =
          MvPowerSeries.coeff p.2 (∑ a ∈ Finset.range N, denomStep ch ^ a) := fun p hp ↦ by
      have hp0 : p.2 0 ≤ e 0 := by
        rw [← Finset.mem_antidiagonal.mp hp]; exact Nat.le_add_left _ _
      change (∑ a ∈ Finset.range (p.2 0 + 1), MvPowerSeries.coeff p.2 (denomStep ch ^ a)) = _
      rw [map_sum]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hnot ↦ ?_
      rw [Finset.mem_range] at ha hnot
      exact coeff_denomStep_pow_eq_zero ch (by omega)
    classical
    calc MvPowerSeries.coeff e ((1 - denomStep ch) * invSer)
        = ∑ p ∈ Finset.antidiagonal e,
            MvPowerSeries.coeff p.1 (1 - denomStep ch) * MvPowerSeries.coeff p.2 invSer :=
          MvPowerSeries.coeff_mul _ _ _
      _ = ∑ p ∈ Finset.antidiagonal e,
            MvPowerSeries.coeff p.1 (1 - denomStep ch) *
              MvPowerSeries.coeff p.2 (∑ a ∈ Finset.range N, denomStep ch ^ a) :=
          Finset.sum_congr rfl fun p hp ↦ by rw [hcoeff_inv p hp]
      _ = MvPowerSeries.coeff e
            ((1 - denomStep ch) * ∑ a ∈ Finset.range N, denomStep ch ^ a) :=
          (MvPowerSeries.coeff_mul _ _ _).symm
      _ = MvPowerSeries.coeff e (1 - denomStep ch ^ N) := by
          have hg := mul_geom_sum (denomStep ch) N
          have hgeom : (1 - denomStep ch) * ∑ a ∈ Finset.range N, denomStep ch ^ a =
              1 - denomStep ch ^ N := by
            calc _ = -((denomStep ch - 1) * ∑ a ∈ Finset.range N, denomStep ch ^ a) := by ring
              _ = -(denomStep ch ^ N - 1) := by rw [hg]
              _ = 1 - denomStep ch ^ N := by ring
          rw [hgeom]
      _ = MvPowerSeries.coeff e 1 := by
          rw [map_sub, coeff_denomStep_pow_eq_zero ch (Nat.lt_succ_self (e 0)), sub_zero]
  have hD0 : MvPowerSeries.constantCoeff (genFunDenom ch) ≠ 0 := by simp
  rw [(MvPowerSeries.inv_eq_iff_mul_eq_one hD0).mpr hmul]; rfl

/-- Explicit closed-form binomial sum for `mCoeff ch n r`. -/
theorem mCoeff_eq_sum (ch : GilbertElliottChannel) (n r : ℕ) :
    mCoeff ch n r =
      ∑ a ∈ Finset.Icc (max r (n - r)) n,
        (a.choose r : ℝ) * (r.choose (n - a) : ℝ) *
          (ch.alpha - (1 - ch.beta)) ^ (n - a) *
          (1 - ch.beta) ^ (a + r - n) *
          (1 - ch.alpha) ^ (a - r) := by
  rw [mCoeff_def, inv_genFunDenom_coeff]
  have hd0 :
      (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) r : Fin 2 →₀ ℕ) 0 = n := by
    simp
  rw [hd0]
  have hnat : ∀ m : ℕ, (m : MvPowerSeries (Fin 2) ℝ) = MvPowerSeries.C (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm => simp only [Nat.cast_succ, map_add, map_one, ihm]
  have hterm : ∀ a ∈ Finset.range (n + 1),
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 r) (denomStep ch ^ a) =
        if max r (n - r) ≤ a then
          (a.choose r : ℝ) * (r.choose (n - a) : ℝ) *
            (ch.alpha - (1 - ch.beta)) ^ (n - a) *
            (1 - ch.beta) ^ (a + r - n) *
            (1 - ch.alpha) ^ (a - r)
        else 0 := fun a ha ↦ by
    rw [Finset.mem_range] at ha
    let A : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.C (1 - ch.alpha)
    let B : MvPowerSeries (Fin 2) ℝ :=
      MvPowerSeries.C (1 - ch.beta) +
        MvPowerSeries.C (ch.alpha - (1 - ch.beta)) * MvPowerSeries.X 0
    have hpow1 :
        denomStep ch ^ a =
          ∑ z ∈ Finset.range (a + 1),
            (MvPowerSeries.X 0) ^ a * (B * MvPowerSeries.X 1) ^ z * A ^ (a - z) *
              (a.choose z : MvPowerSeries (Fin 2) ℝ) := by
      rw [denomStep, mul_pow]
      change (MvPowerSeries.X 0) ^ a * (A + B * MvPowerSeries.X 1) ^ a = _
      rw [add_comm A (B * MvPowerSeries.X 1), add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    have hpow2 : ∀ z ∈ Finset.range (a + 1),
        (MvPowerSeries.X 0) ^ a * (B * MvPowerSeries.X 1) ^ z * A ^ (a - z) *
            (a.choose z : MvPowerSeries (Fin 2) ℝ) =
          ∑ b ∈ Finset.range (z + 1),
            MvPowerSeries.monomial (Finsupp.single 0 (a + b) + Finsupp.single 1 z)
              ((a.choose z : ℝ) * (z.choose b : ℝ) *
                (ch.alpha - (1 - ch.beta)) ^ b * (1 - ch.beta) ^ (z - b) *
                (1 - ch.alpha) ^ (a - z)) := fun z _ ↦ by
      have hB :
          B ^ z =
            ∑ b ∈ Finset.range (z + 1),
              (MvPowerSeries.C (ch.alpha - (1 - ch.beta)) * MvPowerSeries.X 0) ^ b *
                (MvPowerSeries.C (1 - ch.beta)) ^ (z - b) *
                (z.choose b : MvPowerSeries (Fin 2) ℝ) := by
        dsimp [B]; rw [add_comm]; exact add_pow _ _ z
      rw [mul_pow, hB, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hmon :
          MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (a + b) + Finsupp.single 1 z)
              ((a.choose z : ℝ) * (z.choose b : ℝ) *
                (ch.alpha - (1 - ch.beta)) ^ b * (1 - ch.beta) ^ (z - b) *
                (1 - ch.alpha) ^ (a - z)) =
            MvPowerSeries.C ((a.choose z : ℝ) * (z.choose b : ℝ) *
                (ch.alpha - (1 - ch.beta)) ^ b * (1 - ch.beta) ^ (z - b) *
                (1 - ch.alpha) ^ (a - z)) *
              ((MvPowerSeries.X 0) ^ (a + b) * (MvPowerSeries.X 1) ^ z) := by
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
          one_mul, ← MvPowerSeries.monomial_zero_eq_C_apply,
          MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
      rw [hmon, hnat, hnat]
      dsimp [A]
      rw [mul_pow, pow_add]
      rw [← map_pow (MvPowerSeries.C (σ := Fin 2)) (ch.alpha - (1 - ch.beta)) b,
        ← map_pow (MvPowerSeries.C (σ := Fin 2)) (1 - ch.beta) (z - b),
        ← map_pow (MvPowerSeries.C (σ := Fin 2)) (1 - ch.alpha) (a - z),
        map_mul, map_mul, map_mul, map_mul]
      ring
    rw [hpow1]; simp_rw [Finset.sum_congr rfl hpow2, map_sum]
    have hcoeff_mon : ∀ (z b : ℕ) (c : ℝ),
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 r)
            (MvPowerSeries.monomial
              (Finsupp.single (0 : Fin 2) (a + b) + Finsupp.single 1 z) c) =
          if n = a + b ∧ r = z then c else 0 := fun z b c ↦ by
      classical
      rw [MvPowerSeries.coeff_monomial]
      have heq :
          (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 r =
            Finsupp.single 0 (a + b) + Finsupp.single 1 z) ↔ (n = a + b ∧ r = z) := by
        constructor
        · intro h
          have h0 := congrFun (congrArg DFunLike.coe h) 0
          have h1 := congrFun (congrArg DFunLike.coe h) 1
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add] at h0 h1
          exact ⟨h0, h1⟩
        · rintro ⟨rfl, rfl⟩; rfl
      rw [if_congr heq rfl rfl]
    simp_rw [hcoeff_mon]
    split_ifs with hmax
    · have har : r ≤ a := le_trans (le_max_left _ _) hmax
      have hanr : n - r ≤ a := le_trans (le_max_right _ _) hmax
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single (n - a)]
        · have hna : n = a + (n - a) := by omega
          have har_sub : r - (n - a) = a + r - n := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hna, rfl⟩), har_sub]
        · intro b _ hb
          exact ite_eq_right_iff.mpr fun hc ↦ absurd (by omega) hb
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
      · intro z _ hz
        exact Finset.sum_eq_zero fun b _ ↦
          ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.symm hz
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    · refine Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_range] at hz hb
      exact ite_eq_right_iff.mpr fun hc ↦ absurd (by omega) hmax
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

end MCoeffAndBinomialExpansion

end Papers.arxiv_2005_06921
