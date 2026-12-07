module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Algebra.Lie.DynkinSpechtWever
public import Mathlib.Algebra.FreeAlgebra
public import Papers.arxiv_2606_12833.FilteredCalculus
public import Papers.arxiv_2606_12833.QuaternionGeometry
public import TauCeti.Algebra.Lie.Free.Grading

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# Formal BCH Series and Cubic SLERP Expansions

Formalizes the formal exponential, formal logarithm, and formal Baker--Campbell--Hausdorff (BCH)
series over arbitrary $\mathbb{Q}$-algebras, together with formal inverse, commuting exponential,
ring-homomorphism naturality, order-of-vanishing, and cubic BCH / SLERP identities on `QSeries` and
`PowerSeries ℍ`.

## Main declarations

- **Formal BCH series and identities**:
  - `formalExp`, `formalLogOneAdd`, `formalBch`, `formalBchSlerp`, `formalBchSlerpRem`,
    `formalBchSlerpScalar`.
  - `formalExp_formalLogOneAdd`, `formalLogOneAdd_formalExp`, `formalExp_add_of_commute`,
    `coeff_formalBch_lt_four_mul`, `coeff_formalBchSlerp_lt_four_mul`,
    `coeff_formalBchSlerpRem_eq_zero_of_lt`, `coeff_formalBchSlerpScalar_lt_four_mul`,
    `coeff_formalBchSlerpScalar_sub_eq_zero_of_lt`.
- **Low-order BCH and SLERP coefficients**:
  - `coeff_one_formalBch_X_C`, `coeff_two_formalBch_X_C`, `coeff_three_formalBch_X_C`,
    `coeff_one_formalBchSlerp_X_C`, `coeff_two_formalBchSlerp_X_C`,
    `coeff_three_formalBchSlerp_X_C`.

## Source correspondence

- `leu26_BCH_NoFormat.tex` (arXiv:2606.12833v1):
  - Section 3 (`\label{lem:cubic_bch}`): formal cubic BCH and SLERP expansions and vanishing of the
    quadratic term.
-/

@[expose] public section

open scoped Quaternion TensorProduct

namespace Papers.arxiv_2606_12833

/-! ### 1. Formal Exponential, Logarithm, and BCH Series -/

section FormalExpLogBch

variable {A : Type*} [Ring A] [Algebra ℚ A]

private def expCoeff (k : ℕ) : ℚ := (k.factorial : ℚ)⁻¹
private def expSubOneCoeff (k : ℕ) : ℚ := if k = 0 then 0 else (k.factorial : ℚ)⁻¹
private def logCoeff (k : ℕ) : ℚ := if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / k

private noncomputable def formalApply (c : ℕ → ℚ) (F : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun r ↦ ∑ k ∈ Finset.range (r + 1), c k • PowerSeries.coeff r (F ^ k)

/-- Formal exponential series $\exp(F) = \sum_{k=0}^\infty \frac{1}{k!} F^k$ in `PowerSeries A`. -/
noncomputable def formalExp (F : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun r ↦
    ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℚ)⁻¹) • PowerSeries.coeff r (F ^ k)

/-- Unfolding lemma for `formalExp`. -/
theorem formalExp_def (F : PowerSeries A) :
    formalExp F = PowerSeries.mk fun r ↦
      ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℚ)⁻¹) • PowerSeries.coeff r (F ^ k) := rfl

@[simp]
theorem coeff_formalExp (F : PowerSeries A) (r : ℕ) :
    PowerSeries.coeff r (formalExp F) =
      ∑ k ∈ Finset.range (r + 1), ((k.factorial : ℚ)⁻¹) • PowerSeries.coeff r (F ^ k) :=
  PowerSeries.coeff_mk r _

@[simp]
theorem constantCoeff_formalExp (F : PowerSeries A) :
    PowerSeries.constantCoeff (formalExp F) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalExp]; simp

@[simp]
theorem formalExp_zero : formalExp (0 : PowerSeries A) = 1 := by
  apply PowerSeries.ext; intro r; rw [coeff_formalExp, PowerSeries.coeff_one]
  rcases r with _ | r
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | k <;> simp [PowerSeries.coeff_one, zero_pow]

/-- Formal logarithm series $\log(1 + U) = \sum_{k=1}^\infty \frac{(-1)^{k+1}}{k} U^k$. -/
noncomputable def formalLogOneAdd (U : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun r ↦
    ∑ k ∈ Finset.range (r + 1),
      (if k = 0 then 0 else ((-1 : ℚ) ^ (k + 1) / k)) • PowerSeries.coeff r (U ^ k)

/-- Unfolding lemma for `formalLogOneAdd`. -/
theorem formalLogOneAdd_def (U : PowerSeries A) :
    formalLogOneAdd U = PowerSeries.mk fun r ↦
      ∑ k ∈ Finset.range (r + 1),
        (if k = 0 then 0 else ((-1 : ℚ) ^ (k + 1) / k)) • PowerSeries.coeff r (U ^ k) := rfl

@[simp]
theorem coeff_formalLogOneAdd (U : PowerSeries A) (r : ℕ) :
    PowerSeries.coeff r (formalLogOneAdd U) =
      ∑ k ∈ Finset.range (r + 1),
        (if k = 0 then 0 else ((-1 : ℚ) ^ (k + 1) / k)) • PowerSeries.coeff r (U ^ k) :=
  PowerSeries.coeff_mk r _

@[simp]
theorem constantCoeff_formalLogOneAdd (U : PowerSeries A) :
    PowerSeries.constantCoeff (formalLogOneAdd U) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalLogOneAdd]; simp

@[simp]
theorem formalLogOneAdd_zero : formalLogOneAdd (0 : PowerSeries A) = 0 := by
  apply PowerSeries.ext; intro r; rw [coeff_formalLogOneAdd, map_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases k with _ | k <;> simp [zero_pow]

/-- Formal Baker--Campbell--Hausdorff series $\mathrm{BCH}(F, G) = \log(\exp F \exp G)$. -/
noncomputable def formalBch (F G : PowerSeries A) : PowerSeries A :=
  formalLogOneAdd (formalExp F * formalExp G - 1)

/-- Unfolding lemma for `formalBch`. -/
theorem formalBch_def (F G : PowerSeries A) :
    formalBch F G = formalLogOneAdd (formalExp F * formalExp G - 1) := rfl

@[simp]
theorem constantCoeff_formalBch (F G : PowerSeries A) :
    PowerSeries.constantCoeff (formalBch F G) = 0 := constantCoeff_formalLogOneAdd _

end FormalExpLogBch

/-- Formal SLERP-BCH series $\mathcal{S}_\lambda(X, Y)$ on `QSeries`. -/
noncomputable def formalBchSlerp (lam : Polynomial ℝ) (X Y : QSeries) : QSeries :=
  formalBch X (polySmulQSeries lam (formalBch (-X) Y))

/-- Unfolding lemma for `formalBchSlerp`. -/
theorem formalBchSlerp_def (lam : Polynomial ℝ) (X Y : QSeries) :
    formalBchSlerp lam X Y = formalBch X (polySmulQSeries lam (formalBch (-X) Y)) := rfl

/-- Nonlinear remainder $\mathcal{S}_\lambda(X, Y) - ((1 - \lambda) X + \lambda Y)$ on
`QSeries`. -/
noncomputable def formalBchSlerpRem (lam : Polynomial ℝ) (X Y : QSeries) : QSeries :=
  formalBchSlerp lam X Y - (polySmulQSeries (1 - lam) X + polySmulQSeries lam Y)

/-- Unfolding lemma for `formalBchSlerpRem`. -/
theorem formalBchSlerpRem_def (lam : Polynomial ℝ) (X Y : QSeries) :
    formalBchSlerpRem lam X Y =
      formalBchSlerp lam X Y - (polySmulQSeries (1 - lam) X + polySmulQSeries lam Y) := rfl

/-- Scalar-weight formal SLERP-BCH series $\mathcal{S}_\lambda(X, Y)$ on `PowerSeries ℍ`. -/
noncomputable def formalBchSlerpScalar (lam : ℝ) (X Y : PowerSeries ℍ) : PowerSeries ℍ :=
  formalBch X (lam • formalBch (-X) Y)

/-- Unfolding lemma for `formalBchSlerpScalar`. -/
theorem formalBchSlerpScalar_def (lam : ℝ) (X Y : PowerSeries ℍ) :
    formalBchSlerpScalar lam X Y = formalBch X (lam • formalBch (-X) Y) := rfl

section FormalIdentities

variable {A : Type*} [Ring A] [Algebra ℚ A]

omit [Algebra ℚ A] in
/-- If all coefficients of `F` of index `< m` vanish, then all coefficients of `F ^ k` of index
`< k * m` vanish. -/
theorem coeff_pow_eq_zero_of_lt {F : PowerSeries A} {m : ℕ}
    (hF : ∀ j < m, PowerSeries.coeff j F = 0) {k r : ℕ} (hr : r < k * m) :
    PowerSeries.coeff r (F ^ k) = 0 := by
  have hk : ((k * m : ℕ) : ℕ∞) ≤ (F ^ k).order :=
    (by simp : ((k * m : ℕ) : ℕ∞) = k • (m : ℕ∞)).trans_le
      ((nsmul_le_nsmul_right (PowerSeries.nat_le_order F m hF) k).trans
        (PowerSeries.le_order_pow F k))
  exact PowerSeries.coeff_of_lt_order r (lt_of_lt_of_le (Nat.cast_lt.mpr hr) hk)

omit [Algebra ℚ A] in
/-- If `F` has zero constant coefficient, then `PowerSeries.coeff r (F ^ k) = 0` for `r < k`. -/
theorem coeff_pow_eq_zero_of_constantCoeff_zero {F : PowerSeries A}
    (hF : PowerSeries.constantCoeff F = 0) {k r : ℕ} (hr : r < k) :
    PowerSeries.coeff r (F ^ k) = 0 :=
  coeff_pow_eq_zero_of_lt (m := 1) (fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]) (by simpa using hr)

omit [Algebra ℚ A] in
private lemma coeff_mul_eq_zero_of_lt_add {P Q : PowerSeries A} {a b r : ℕ}
    (hP : ∀ j < a, PowerSeries.coeff j P = 0) (hQ : ∀ j < b, PowerSeries.coeff j Q = 0)
    (hr : r < a + b) : PowerSeries.coeff r (P * Q) = 0 := by
  have hab : ((a + b : ℕ) : ℕ∞) ≤ (P * Q).order :=
    (by simp : ((a + b : ℕ) : ℕ∞) = (a : ℕ∞) + (b : ℕ∞)).trans_le
      ((add_le_add (PowerSeries.nat_le_order P a hP) (PowerSeries.nat_le_order Q b hQ)).trans
        (PowerSeries.le_order_mul P Q))
  exact PowerSeries.coeff_of_lt_order r (lt_of_lt_of_le (Nat.cast_lt.mpr hr) hab)

omit [Algebra ℚ A] in
private lemma coeff_eq_of_sub_eq_zero_lt {P P' Q Q' : PowerSeries A} {N : ℕ}
    (hP : ∀ j < N, PowerSeries.coeff j P = PowerSeries.coeff j P')
    (hQ : ∀ j < N, PowerSeries.coeff j Q = PowerSeries.coeff j Q') :
    ∀ r < N, PowerSeries.coeff r (P * Q) = PowerSeries.coeff r (P' * Q') := by
  intro r hr
  rw [← sub_eq_zero, ← map_sub, show P * Q - P' * Q' = (P - P') * Q + P' * (Q - Q') by noncomm_ring,
    map_add, coeff_mul_eq_zero_of_lt_add (P := P - P') (Q := Q) (a := N) (b := 0)
      (fun j hj ↦ by rw [map_sub, sub_eq_zero]; exact hP j hj)
      (fun j hj ↦ absurd hj (Nat.not_lt_zero j)) (by simpa using hr),
    coeff_mul_eq_zero_of_lt_add (P := P') (Q := Q - Q') (a := 0) (b := N)
      (fun j hj ↦ absurd hj (Nat.not_lt_zero j))
      (fun j hj ↦ by rw [map_sub, sub_eq_zero]; exact hQ j hj) (by simpa using hr), add_zero]

private lemma coeff_formalApply_eq_sum_of_lt (c : ℕ → ℚ) {F : PowerSeries A} {m N r : ℕ}
    (hF : ∀ j < m, PowerSeries.coeff j F = 0) (hr : r < (N + 1) * m) :
    PowerSeries.coeff r (formalApply c F) =
      ∑ k ∈ Finset.range (N + 1), c k • PowerSeries.coeff r (F ^ k) := by
  rw [formalApply, PowerSeries.coeff_mk]
  let M := max (r + 1) (N + 1)
  have h1 : ∑ k ∈ Finset.range (r + 1), c k • PowerSeries.coeff r (F ^ k) =
      ∑ k ∈ Finset.range M, c k • PowerSeries.coeff r (F ^ k) :=
    Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hkn ↦ by
      have hk_ge : r + 1 ≤ k := Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hkn)
      rcases eq_or_ne m 0 with rfl | hm0
      · omega
      · rw [coeff_pow_eq_zero_of_lt hF
          (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left k (Nat.pos_of_ne_zero hm0))),
          smul_zero]
  have h2 : ∑ k ∈ Finset.range (N + 1), c k • PowerSeries.coeff r (F ^ k) =
      ∑ k ∈ Finset.range M, c k • PowerSeries.coeff r (F ^ k) :=
    Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hkn ↦ by
      have hk_ge : N + 1 ≤ k := Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hkn)
      rw [coeff_pow_eq_zero_of_lt hF (lt_of_lt_of_le hr (Nat.mul_le_mul_right m hk_ge)), smul_zero]
  exact h1.trans h2.symm

/-- Truncated sum formula for `PowerSeries.coeff r (formalExp F)` when `F` vanishes below `m`. -/
theorem coeff_formalExp_eq_sum_of_lt {F : PowerSeries A} {m N r : ℕ}
    (hF : ∀ j < m, PowerSeries.coeff j F = 0) (hr : r < (N + 1) * m) :
    PowerSeries.coeff r (formalExp F) =
      ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℚ)⁻¹) • PowerSeries.coeff r (F ^ k) :=
  coeff_formalApply_eq_sum_of_lt expCoeff hF hr

/-- Truncated sum formula for `PowerSeries.coeff r (formalLogOneAdd U)` when `U` vanishes
below `m`. -/
theorem coeff_formalLogOneAdd_eq_sum_of_lt {U : PowerSeries A} {m N r : ℕ}
    (hU : ∀ j < m, PowerSeries.coeff j U = 0) (hr : r < (N + 1) * m) :
    PowerSeries.coeff r (formalLogOneAdd U) =
      ∑ k ∈ Finset.range (N + 1),
        (if k = 0 then 0 else ((-1 : ℚ) ^ (k + 1) / k)) • PowerSeries.coeff r (U ^ k) :=
  coeff_formalApply_eq_sum_of_lt logCoeff hU hr

theorem coeff_formalExp_sub_one_eq_zero_of_lt {F : PowerSeries A} {m r : ℕ}
    (hF : ∀ j < m, PowerSeries.coeff j F = 0) (hr : r < m) :
    PowerSeries.coeff r (formalExp F - 1) = 0 := by
  rw [map_sub, coeff_formalExp_eq_sum_of_lt hF (N := 0) (by simpa using hr)]; simp

theorem coeff_formalLogOneAdd_eq_zero_of_lt {U : PowerSeries A} {m r : ℕ}
    (hU : ∀ j < m, PowerSeries.coeff j U = 0) (hr : r < m) :
    PowerSeries.coeff r (formalLogOneAdd U) = 0 := by
  rw [coeff_formalLogOneAdd_eq_sum_of_lt hU (N := 0) (by simpa using hr)]; simp

theorem coeff_formalBch_eq_zero_of_lt {F G : PowerSeries A} {m r : ℕ}
    (hF : ∀ j < m, PowerSeries.coeff j F = 0) (hG : ∀ j < m, PowerSeries.coeff j G = 0)
    (hr : r < m) : PowerSeries.coeff r (formalBch F G) = 0 := by
  rw [formalBch_def]
  refine coeff_formalLogOneAdd_eq_zero_of_lt (m := m) (fun j hj ↦ ?_) hr
  rw [show formalExp F * formalExp G - 1 =
      (formalExp F - 1) * formalExp G + (formalExp G - 1) by noncomm_ring, map_add,
    coeff_mul_eq_zero_of_lt_add (P := formalExp F - 1) (Q := formalExp G) (a := m) (b := 0)
      (fun l hl ↦ coeff_formalExp_sub_one_eq_zero_of_lt hF hl)
      (fun l hl ↦ absurd hl (Nat.not_lt_zero l)) (by simpa using hj),
    coeff_formalExp_sub_one_eq_zero_of_lt hG hj, add_zero]

private lemma sum_range_double_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M]
    (r : ℕ) (f : ℕ → ℕ → M) (hf : ∀ i j, r < i + j → f i j = 0) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1), f i j =
      ∑ n ∈ Finset.range (r + 1), ∑ p ∈ Finset.antidiagonal n, f p.1 p.2 := by
  have hlhs :
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1), f i j =
        ∑ x ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
            (fun x : ℕ × ℕ ↦ x.1 + x.2 ≤ r), f x.1 x.2 := by
    rw [← Finset.sum_product']; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnf ↦
      hf x.1 x.2 (Nat.lt_of_not_ge fun hle ↦ hnf (Finset.mem_filter.mpr ⟨hx, hle⟩))
  rw [hlhs, Finset.sum_sigma' (Finset.range (r + 1)) Finset.antidiagonal (fun _ p ↦ f p.1 p.2)]
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x⟩) (fun y ↦ y.2)
    (fun _ hx ↦ Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_filter.mp hx).2), Finset.mem_antidiagonal.mpr rfl⟩)
    (fun y hy ↦ by
      rcases Finset.mem_sigma.mp hy with ⟨hy1, hy2⟩
      have hn : y.1 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy1)
      have hsum : y.2.1 + y.2.2 = y.1 := Finset.mem_antidiagonal.mp hy2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩)
    (fun _ _ ↦ rfl)
    (fun y hy ↦ by
      rcases y with ⟨n, p⟩
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).2
      subst hsum; rfl)
    (fun _ _ ↦ rfl)

private lemma formalExp_sub_one_eq_formalApply (F : PowerSeries A) :
    formalExp F - 1 = formalApply expSubOneCoeff F := by
  apply PowerSeries.ext; intro r
  rw [map_sub, coeff_formalExp, formalApply, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases r with _ | r
  · simp [expSubOneCoeff]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
    rw [Finset.sum_range_succ' (fun k ↦ ((k.factorial : ℚ)⁻¹) • PowerSeries.coeff (r + 1) (F ^ k)),
      Finset.sum_range_succ' (fun k ↦ expSubOneCoeff k • PowerSeries.coeff (r + 1) (F ^ k))]
    simp [expSubOneCoeff, PowerSeries.coeff_one]

private def powWeight (d : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => ∑ p ∈ Finset.antidiagonal n, powWeight d m p.1 * d p.2

private def compWeight (c d : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), c m * powWeight d m n

private lemma powWeight_eq_zero_of_lt {d : ℕ → ℚ} (hd : d 0 = 0) :
    ∀ {m n : ℕ}, n < m → powWeight d m n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n, h => Finset.sum_eq_zero fun p hp ↦ by
      have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · simp [hp2, hd]
      · rw [powWeight_eq_zero_of_lt hd (by omega), zero_mul]

private lemma coeff_formalApply_pow (d : ℕ → ℚ) {F : PowerSeries A}
    (hF : PowerSeries.constantCoeff F = 0) :
    ∀ (m r : ℕ),
      PowerSeries.coeff r ((formalApply d F) ^ m) =
        ∑ n ∈ Finset.range (r + 1), powWeight d m n • PowerSeries.coeff r (F ^ n)
  | 0, r => by simp only [pow_zero, powWeight]; rw [Finset.sum_eq_single 0] <;> simp +contextual
  | m + 1, r => by
    rw [pow_succ, PowerSeries.coeff_mul]
    have hcoeff_prod :
        ∀ p ∈ Finset.antidiagonal r,
          PowerSeries.coeff p.1 ((formalApply d F) ^ m) *
              PowerSeries.coeff p.2 (formalApply d F) =
            ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
              (powWeight d m i * d j) •
                (PowerSeries.coeff p.1 (F ^ i) * PowerSeries.coeff p.2 (F ^ j)) := by
      intro p hp
      have hp_sum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
      rw [coeff_formalApply_pow d hF m p.1, formalApply, PowerSeries.coeff_mk]
      have hs1 : ∑ i ∈ Finset.range (p.1 + 1),
            powWeight d m i • PowerSeries.coeff p.1 (F ^ i) =
          ∑ i ∈ Finset.range (r + 1), powWeight d m i • PowerSeries.coeff p.1 (F ^ i) :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hni ↦ by
          rw [coeff_pow_eq_zero_of_constantCoeff_zero hF
            (Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hni)), smul_zero]
      have hs2 : ∑ j ∈ Finset.range (p.2 + 1), d j • PowerSeries.coeff p.2 (F ^ j) =
          ∑ j ∈ Finset.range (r + 1), d j • PowerSeries.coeff p.2 (F ^ j) :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnj ↦ by
          rw [coeff_pow_eq_zero_of_constantCoeff_zero hF
            (Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hnj)), smul_zero]
      rw [hs1, hs2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_mul_smul_comm _ _ _ _
    rw [Finset.sum_congr rfl hcoeff_prod, Finset.sum_comm]
    have h2 :
        ∑ i ∈ Finset.range (r + 1), ∑ p ∈ Finset.antidiagonal r, ∑ j ∈ Finset.range (r + 1),
            (powWeight d m i * d j) •
              (PowerSeries.coeff p.1 (F ^ i) * PowerSeries.coeff p.2 (F ^ j)) =
          ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
            (powWeight d m i * d j) • PowerSeries.coeff r (F ^ (i + j)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.smul_sum, ← PowerSeries.coeff_mul, ← pow_add]
    rw [h2, sum_range_double_eq_sum_antidiagonal r _ fun i j hij ↦ by
      rw [coeff_pow_eq_zero_of_constantCoeff_zero hF hij, smul_zero]]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [powWeight, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]

private lemma coeff_formalApply_formalApply (c d : ℕ → ℚ) (hd : d 0 = 0)
    {F : PowerSeries A} (hF : PowerSeries.constantCoeff F = 0) (r : ℕ) :
    PowerSeries.coeff r (formalApply c (formalApply d F)) =
      ∑ n ∈ Finset.range (r + 1), compWeight c d n • PowerSeries.coeff r (F ^ n) := by
  rw [formalApply, PowerSeries.coeff_mk]
  have hs :
      ∑ m ∈ Finset.range (r + 1), c m • PowerSeries.coeff r ((formalApply d F) ^ m) =
        ∑ m ∈ Finset.range (r + 1),
          ∑ n ∈ Finset.range (r + 1), (c m * powWeight d m n) • PowerSeries.coeff r (F ^ n) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [coeff_formalApply_pow d hF m r, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ smul_smul _ _ _
  rw [hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← Finset.sum_smul, compWeight]
  congr 1; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))) fun m _ hmn ↦ ?_
  rw [powWeight_eq_zero_of_lt hd (Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hmn)),
    mul_zero]

private lemma coeff_formalApply_rat_subst (c d : ℕ → ℚ) (hd : d 0 = 0) (r : ℕ) :
    compWeight c d r = PowerSeries.coeff r ((PowerSeries.mk c).subst (PowerSeries.mk d)) := by
  have hd_const : PowerSeries.constantCoeff (PowerSeries.mk d : PowerSeries ℚ) = 0 := by
    simpa using hd
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hd_const
  have hX : formalApply d (PowerSeries.X : PowerSeries ℚ) = PowerSeries.mk d := by
    apply PowerSeries.ext; intro n
    rw [formalApply, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_eq_single n] <;>
      simp +contextual [eq_comm]
  have h1 := coeff_formalApply_formalApply (A := ℚ) c d hd (F := PowerSeries.X)
    PowerSeries.constantCoeff_X r
  rw [hX] at h1
  have h2 : ∑ n ∈ Finset.range (r + 1), compWeight c d n •
      PowerSeries.coeff r ((PowerSeries.X : PowerSeries ℚ) ^ n) = compWeight c d r := by
    rw [Finset.sum_eq_single r] <;> simp +contextual [eq_comm]
  rw [h2] at h1
  rw [← h1, PowerSeries.coeff_subst' hsub, formalApply, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mk]; symm
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range (r + 1)) fun m hm ↦ ?_
  rw [Function.mem_support] at hm; by_contra hnm
  simp [coeff_pow_eq_zero_of_constantCoeff_zero hd_const
    (Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hnm))] at hm

private lemma compWeight_exp_log (r : ℕ) :
    compWeight expCoeff logCoeff r = if r = 0 ∨ r = 1 then 1 else 0 := by
  rw [coeff_formalApply_rat_subst expCoeff logCoeff (by simp [logCoeff]) r]
  have hexp : PowerSeries.mk expCoeff = PowerSeries.exp ℚ := by
    apply PowerSeries.ext; intro n; simp [expCoeff, PowerSeries.coeff_exp]
  have hlog : PowerSeries.mk logCoeff = PowerSeries.log ℚ := by
    apply PowerSeries.ext; intro n; simp [logCoeff, PowerSeries.coeff_log]
  rw [hexp, hlog, PowerSeries.subst_exp_log ℚ, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  rcases r with _ | _ | r <;> simp

private lemma compWeight_log_expSubOne (r : ℕ) :
    compWeight logCoeff expSubOneCoeff r = if r = 1 then 1 else 0 := by
  rw [coeff_formalApply_rat_subst logCoeff expSubOneCoeff (by simp [expSubOneCoeff]) r]
  have hexp : PowerSeries.mk expSubOneCoeff = PowerSeries.exp ℚ - 1 := by
    apply PowerSeries.ext; intro n
    rcases n with _ | n <;> simp [expSubOneCoeff, PowerSeries.coeff_exp]
  have hlog : PowerSeries.mk logCoeff = PowerSeries.log ℚ := by
    apply PowerSeries.ext; intro n; simp [logCoeff, PowerSeries.coeff_log]
  rw [hexp, hlog, PowerSeries.subst_log_exp_sub_one ℚ, PowerSeries.coeff_X]

/-- Formal inverse identity $\exp(\log(1 + U)) = 1 + U$ whenever `U` has zero constant term. -/
theorem formalExp_formalLogOneAdd {U : PowerSeries A}
    (hU : PowerSeries.constantCoeff U = 0) : formalExp (formalLogOneAdd U) = 1 + U := by
  apply PowerSeries.ext; intro r
  change PowerSeries.coeff r (formalApply expCoeff (formalApply logCoeff U)) = _
  rw [coeff_formalApply_formalApply expCoeff logCoeff (by simp [logCoeff]) hU r]
  simp_rw [compWeight_exp_log]; rw [map_add, PowerSeries.coeff_one]
  rcases r with _ | r
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk1; by_cases hk0 : k = 0 <;> simp [hk0, hk1, PowerSeries.coeff_one]
    · simp

/-- Formal inverse identity $\log(\exp F) = F$ whenever `F` has zero constant term. -/
theorem formalLogOneAdd_formalExp {F : PowerSeries A}
    (hF : PowerSeries.constantCoeff F = 0) : formalLogOneAdd (formalExp F - 1) = F := by
  apply PowerSeries.ext; intro r
  change PowerSeries.coeff r (formalApply logCoeff (formalExp F - 1)) = _
  rw [formalExp_sub_one_eq_formalApply,
    coeff_formalApply_formalApply logCoeff expSubOneCoeff (by simp [expSubOneCoeff]) hF r]
  simp_rw [compWeight_log_expSubOne]
  rcases r with _ | r
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF]
  · rw [Finset.sum_eq_single 1] <;> simp +contextual

@[simp]
theorem formalBch_zero_left {G : PowerSeries A} (hG : PowerSeries.constantCoeff G = 0) :
    formalBch 0 G = G := by
  rw [formalBch_def, formalExp_zero, one_mul]; exact formalLogOneAdd_formalExp hG

@[simp]
theorem formalBch_zero_right {F : PowerSeries A} (hF : PowerSeries.constantCoeff F = 0) :
    formalBch F 0 = F := by
  rw [formalBch_def, formalExp_zero, mul_one]; exact formalLogOneAdd_formalExp hF

/-- Commuting formal exponential addition law: if `F` and `G` commute and have zero constant term,
then `formalExp (F + G) = formalExp F * formalExp G`. -/
theorem formalExp_add_of_commute {F G : PowerSeries A} (hcomm : Commute F G)
    (hF : PowerSeries.constantCoeff F = 0) (hG : PowerSeries.constantCoeff G = 0) :
    formalExp (F + G) = formalExp F * formalExp G := by
  apply PowerSeries.ext; intro r
  rw [coeff_formalExp, PowerSeries.coeff_mul]
  have hLHS :
      ∑ n ∈ Finset.range (r + 1), ((n.factorial : ℚ)⁻¹) • PowerSeries.coeff r ((F + G) ^ n) =
        ∑ n ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (n + 1),
          ((m.factorial : ℚ)⁻¹ * ((n - m).factorial : ℚ)⁻¹) •
            PowerSeries.coeff r (F ^ m * G ^ (n - m)) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [hcomm.add_pow, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, PowerSeries.coeff_smul, smul_smul]
      congr 1
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hnm0 : ((n - m).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
      have hchoose : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
      field_simp [hn0, hm0, hnm0]; linarith [hchoose]
  have hprod :
      ∀ p ∈ Finset.antidiagonal r,
        PowerSeries.coeff p.1 (formalExp F) * PowerSeries.coeff p.2 (formalExp G) =
          ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
            ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) •
              (PowerSeries.coeff p.1 (F ^ i) * PowerSeries.coeff p.2 (G ^ j)) := by
    intro p hp
    have hp_sum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
    rw [coeff_formalExp, coeff_formalExp]
    have hs1 : ∑ i ∈ Finset.range (p.1 + 1),
          ((i.factorial : ℚ)⁻¹) • PowerSeries.coeff p.1 (F ^ i) =
        ∑ i ∈ Finset.range (r + 1), ((i.factorial : ℚ)⁻¹) • PowerSeries.coeff p.1 (F ^ i) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hni ↦ by
        rw [coeff_pow_eq_zero_of_constantCoeff_zero hF
          (Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hni)), smul_zero]
    have hs2 : ∑ j ∈ Finset.range (p.2 + 1),
          ((j.factorial : ℚ)⁻¹) • PowerSeries.coeff p.2 (G ^ j) =
        ∑ j ∈ Finset.range (r + 1), ((j.factorial : ℚ)⁻¹) • PowerSeries.coeff p.2 (G ^ j) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnj ↦ by
        rw [coeff_pow_eq_zero_of_constantCoeff_zero hG
          (Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hnj)), smul_zero]
    rw [hs1, hs2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_mul_smul_comm _ _ _ _
  rw [hLHS, Finset.sum_congr rfl hprod, Finset.sum_comm]
  have hRHS2 :
      ∑ i ∈ Finset.range (r + 1), ∑ p ∈ Finset.antidiagonal r, ∑ j ∈ Finset.range (r + 1),
          ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) •
            (PowerSeries.coeff p.1 (F ^ i) * PowerSeries.coeff p.2 (G ^ j)) =
        ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
          ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) • PowerSeries.coeff r (F ^ i * G ^ j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.smul_sum, ← PowerSeries.coeff_mul]
  rw [hRHS2, sum_range_double_eq_sum_antidiagonal r _ fun i j hij ↦ by
    rw [coeff_mul_eq_zero_of_lt_add (fun a ha ↦ coeff_pow_eq_zero_of_constantCoeff_zero hF ha)
      (fun b hb ↦ coeff_pow_eq_zero_of_constantCoeff_zero hG hb) hij, smul_zero]]
  exact Finset.sum_congr rfl fun n _ ↦ (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) •
      PowerSeries.coeff r (F ^ i * G ^ j)) n).symm

theorem formalExp_neg_mul_formalExp {F : PowerSeries A}
    (hF : PowerSeries.constantCoeff F = 0) : formalExp (-F) * formalExp F = 1 := by
  rw [← formalExp_add_of_commute (Commute.neg_left (Commute.refl F)) (by simp [hF]) hF,
    neg_add_cancel, formalExp_zero]

theorem formalExp_mul_formalExp_neg {F : PowerSeries A}
    (hF : PowerSeries.constantCoeff F = 0) : formalExp F * formalExp (-F) = 1 := by
  rw [← formalExp_add_of_commute (Commute.neg_right (Commute.refl F)) hF (by simp [hF]),
    add_neg_cancel, formalExp_zero]

@[simp]
theorem formalBch_neg_self {F : PowerSeries A} (hF : PowerSeries.constantCoeff F = 0) :
    formalBch (-F) F = 0 := by
  rw [formalBch_def, formalExp_neg_mul_formalExp hF, sub_self, formalLogOneAdd_zero]

@[simp]
theorem formalBch_self_neg {F : PowerSeries A} (hF : PowerSeries.constantCoeff F = 0) :
    formalBch F (-F) = 0 := by
  rw [formalBch_def, formalExp_mul_formalExp_neg hF, sub_self, formalLogOneAdd_zero]

/-- Naturality of `formalExp` under any ring homomorphism between $\mathbb{Q}$-algebras. -/
theorem map_formalExp {B : Type*} [Ring B] [Algebra ℚ B] (φ : A →+* B) (F : PowerSeries A) :
    PowerSeries.map φ (formalExp F) = formalExp (PowerSeries.map φ F) := by
  apply PowerSeries.ext; intro r
  simp only [PowerSeries.coeff_map, coeff_formalExp, map_sum, ← map_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap]

/-- Naturality of `formalLogOneAdd` under any ring homomorphism between $\mathbb{Q}$-algebras. -/
theorem map_formalLogOneAdd {B : Type*} [Ring B] [Algebra ℚ B] (φ : A →+* B)
    (U : PowerSeries A) :
    PowerSeries.map φ (formalLogOneAdd U) = formalLogOneAdd (PowerSeries.map φ U) := by
  apply PowerSeries.ext; intro r
  simp only [PowerSeries.coeff_map, coeff_formalLogOneAdd, map_sum, ← map_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap]

/-- Naturality of `formalBch` under any ring homomorphism between $\mathbb{Q}$-algebras. -/
theorem map_formalBch {B : Type*} [Ring B] [Algebra ℚ B] (φ : A →+* B)
    (F G : PowerSeries A) :
    PowerSeries.map φ (formalBch F G) =
      formalBch (PowerSeries.map φ F) (PowerSeries.map φ G) := by
  rw [formalBch_def, formalBch_def, map_formalLogOneAdd, map_sub, map_mul, map_one,
    map_formalExp, map_formalExp]

private noncomputable def bchCubicApprox (F G : PowerSeries A) : PowerSeries A :=
  F + G + (1 / 2 : ℚ) • (F * G - G * F) +
    (1 / 12 : ℚ) • (F * (F * G - G * F) - (F * G - G * F) * F) +
    (1 / 12 : ℚ) • (G * (G * F - F * G) - (G * F - F * G) * G)

private lemma rat_smul_cancel_of_ne_zero {n : ℚ} (hn : n ≠ 0) {x y : PowerSeries A}
    (h : n • x = n • y) : x = y := by simpa [smul_smul, hn] using congrArg (n⁻¹ • ·) h

private lemma rat_smul_coeff_cancel_of_ne_zero {n : ℚ} (hn : n ≠ 0) {x y : PowerSeries A} {r : ℕ}
    (h : PowerSeries.coeff r (n • x) = PowerSeries.coeff r (n • y)) :
    PowerSeries.coeff r x = PowerSeries.coeff r y := by
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul] at h
  simpa [smul_smul, hn] using congrArg (n⁻¹ • ·) h

omit [Algebra ℚ A] in
private lemma coeff_vanish_add {P Q : PowerSeries A} {a : ℕ}
    (hP : ∀ j < a, PowerSeries.coeff j P = 0) (hQ : ∀ j < a, PowerSeries.coeff j Q = 0) :
    ∀ j < a, PowerSeries.coeff j (P + Q) = 0 := fun j hj ↦ by
  rw [map_add, hP j hj, hQ j hj, add_zero]

omit [Algebra ℚ A] in
private lemma coeff_vanish_sub {P Q : PowerSeries A} {a : ℕ}
    (hP : ∀ j < a, PowerSeries.coeff j P = 0) (hQ : ∀ j < a, PowerSeries.coeff j Q = 0) :
    ∀ j < a, PowerSeries.coeff j (P - Q) = 0 := fun j hj ↦ by
  rw [map_sub, hP j hj, hQ j hj, sub_zero]

private lemma coeff_vanish_smul {P : PowerSeries A} {a : ℕ} (q : ℚ)
    (hP : ∀ j < a, PowerSeries.coeff j P = 0) :
    ∀ j < a, PowerSeries.coeff j (q • P) = 0 := fun j hj ↦ by
  rw [PowerSeries.coeff_smul, hP j hj, smul_zero]

omit [Algebra ℚ A] in
private lemma coeff_vanish_mono {P : PowerSeries A} {a b : ℕ} (hab : a ≤ b)
    (hP : ∀ j < b, PowerSeries.coeff j P = 0) :
    ∀ j < a, PowerSeries.coeff j P = 0 := fun j hj ↦ hP j (lt_of_lt_of_le hj hab)

private lemma bchCubicApprox_congr_lt {F F' G G' : PowerSeries A} {N : ℕ}
    (hF : ∀ j < N, PowerSeries.coeff j F = PowerSeries.coeff j F')
    (hG : ∀ j < N, PowerSeries.coeff j G = PowerSeries.coeff j G') :
    ∀ r < N, PowerSeries.coeff r (bchCubicApprox F G) =
      PowerSeries.coeff r (bchCubicApprox F' G') := by
  intro r hr
  have hFG : ∀ j < N, PowerSeries.coeff j (F * G - G * F) =
      PowerSeries.coeff j (F' * G' - G' * F') := fun j hj ↦ by
    rw [map_sub, map_sub, coeff_eq_of_sub_eq_zero_lt hF hG j hj,
      coeff_eq_of_sub_eq_zero_lt hG hF j hj]
  have hGF : ∀ j < N, PowerSeries.coeff j (G * F - F * G) =
      PowerSeries.coeff j (G' * F' - F' * G') := fun j hj ↦ by
    rw [map_sub, map_sub, coeff_eq_of_sub_eq_zero_lt hG hF j hj,
      coeff_eq_of_sub_eq_zero_lt hF hG j hj]
  dsimp only [bchCubicApprox]
  simp only [map_add, PowerSeries.coeff_smul]
  rw [hF r hr, hG r hr, hFG r hr]
  simp only [map_sub]
  rw [coeff_eq_of_sub_eq_zero_lt hF hFG r hr, coeff_eq_of_sub_eq_zero_lt hFG hF r hr,
    coeff_eq_of_sub_eq_zero_lt hG hGF r hr, coeff_eq_of_sub_eq_zero_lt hGF hG r hr]

/-- Cubic BCH expansion: if `F` and `G` vanish below index `m`, then for all `r < 4 * m`,
$\mathrm{BCH}(F, G)_r$ agrees with
$F + G + \frac{1}{2}[F, G] + \frac{1}{12}[F, [F, G]] + \frac{1}{12}[G, [G, F]]$. -/
theorem coeff_formalBch_lt_four_mul {F G : PowerSeries A} {m : ℕ}
    (hF : ∀ j < m, PowerSeries.coeff j F = 0) (hG : ∀ j < m, PowerSeries.coeff j G = 0)
    {r : ℕ} (hr : r < 4 * m) :
    PowerSeries.coeff r (formalBch F G) =
      PowerSeries.coeff r
        (F + G + (1 / 2 : ℚ) • (F * G - G * F) +
          (1 / 12 : ℚ) • (F * (F * G - G * F) - (F * G - G * F) * F) +
          (1 / 12 : ℚ) • (G * (G * F - F * G) - (G * F - F * G) * G)) := by
  change PowerSeries.coeff r (formalBch F G) = PowerSeries.coeff r (bchCubicApprox F G)
  let E3F : PowerSeries A := 1 + F + (1 / 2 : ℚ) • F ^ 2 + (1 / 6 : ℚ) • F ^ 3
  let E3G : PowerSeries A := 1 + G + (1 / 2 : ℚ) • G ^ 2 + (1 / 6 : ℚ) • G ^ 3
  have hEF : ∀ j < 4 * m, PowerSeries.coeff j (formalExp F) = PowerSeries.coeff j E3F :=
    fun j hj ↦ by
      rw [coeff_formalExp_eq_sum_of_lt hF (N := 3) hj]
      simp [E3F, Finset.sum_range_succ, Nat.factorial]
  have hEG : ∀ j < 4 * m, PowerSeries.coeff j (formalExp G) = PowerSeries.coeff j E3G :=
    fun j hj ↦ by
      rw [coeff_formalExp_eq_sum_of_lt hG (N := 3) hj]
      simp [E3G, Finset.sum_range_succ, Nat.factorial]
  let V1 : PowerSeries A := F + G
  let V2 : PowerSeries A := (1 / 2 : ℚ) • F ^ 2 + F * G + (1 / 2 : ℚ) • G ^ 2
  let V3 : PowerSeries A := (1 / 6 : ℚ) • F ^ 3 + (1 / 2 : ℚ) • (F ^ 2 * G) +
    (1 / 2 : ℚ) • (F * G ^ 2) + (1 / 6 : ℚ) • G ^ 3
  have hF2 : ∀ j < 2 * m, PowerSeries.coeff j (F ^ 2) = 0 :=
    fun _ hj ↦ coeff_pow_eq_zero_of_lt hF hj
  have hG2 : ∀ j < 2 * m, PowerSeries.coeff j (G ^ 2) = 0 :=
    fun _ hj ↦ coeff_pow_eq_zero_of_lt hG hj
  have hF3 : ∀ j < 3 * m, PowerSeries.coeff j (F ^ 3) = 0 :=
    fun _ hj ↦ coeff_pow_eq_zero_of_lt hF hj
  have hG3 : ∀ j < 3 * m, PowerSeries.coeff j (G ^ 3) = 0 :=
    fun _ hj ↦ coeff_pow_eq_zero_of_lt hG hj
  have hV1 : ∀ j < m, PowerSeries.coeff j V1 = 0 := coeff_vanish_add hF hG
  have hV2 : ∀ j < 2 * m, PowerSeries.coeff j V2 = 0 := coeff_vanish_add (coeff_vanish_add
    (coeff_vanish_smul _ hF2) (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hF hG (by omega)))
    (coeff_vanish_smul _ hG2)
  have hV3 : ∀ j < 3 * m, PowerSeries.coeff j V3 = 0 := coeff_vanish_add (coeff_vanish_add
    (coeff_vanish_add (coeff_vanish_smul _ hF3)
      (coeff_vanish_smul _ (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hF2 hG (by omega))))
      (coeff_vanish_smul _ (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hF hG2 (by omega))))
      (coeff_vanish_smul _ hG3)
  have hE_diff : ∀ j < 4 * m,
      PowerSeries.coeff j (formalExp F * formalExp G - 1) = PowerSeries.coeff j (V1 + V2 + V3) := by
    intro j hj
    rw [map_sub, coeff_eq_of_sub_eq_zero_lt hEF hEG j hj, ← map_sub]
    apply rat_smul_coeff_cancel_of_ne_zero (n := (36 : ℚ)) (by norm_num)
    rw [← sub_eq_zero, ← map_sub, ← smul_sub, show (36 : ℚ) • ((E3F * E3G - 1) - (V1 + V2 + V3)) =
        (6 : ℚ) • (F * G ^ 3) + (9 : ℚ) • (F ^ 2 * G ^ 2) + (3 : ℚ) • (F ^ 2 * G ^ 3) +
          (6 : ℚ) • (F ^ 3 * G) + (3 : ℚ) • (F ^ 3 * G ^ 2) + F ^ 3 * G ^ 3 from by
      dsimp only [E3F, E3G, V1, V2, V3]
      simp only [mul_add, add_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
        one_mul, mul_one]; norm_num; noncomm_ring]
    exact coeff_vanish_add (coeff_vanish_add (coeff_vanish_add (coeff_vanish_add (coeff_vanish_add
      (coeff_vanish_smul _ (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF hG3 (by omega)))
      (coeff_vanish_smul _ (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF2 hG2 (by omega))))
      (coeff_vanish_smul _ (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF2 hG3 (by omega))))
      (coeff_vanish_smul _ (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF3 hG (by omega))))
      (coeff_vanish_smul _ (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF3 hG2 (by omega))))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF3 hG3 (by omega)) j hj
  let U : PowerSeries A := formalExp F * formalExp G - 1
  have hU_lt : ∀ j < m, PowerSeries.coeff j U = 0 := fun j hj ↦ by
    rw [hE_diff j (by omega), map_add, map_add, hV1 j hj, hV2 j (by omega), hV3 j (by omega),
      add_zero, add_zero]
  rw [formalBch_def,
    show formalLogOneAdd (formalExp F * formalExp G - 1) = formalLogOneAdd U from rfl,
    coeff_formalLogOneAdd_eq_sum_of_lt hU_lt (N := 3) hr]
  have hlog : ∑ k ∈ Finset.range 4,
        (if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / k) • PowerSeries.coeff r (U ^ k) =
      PowerSeries.coeff r (U - (1 / 2 : ℚ) • U ^ 2 + (1 / 3 : ℚ) • U ^ 3) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ↓reduceIte,
      zero_smul, one_ne_zero, Nat.cast_one, div_one, pow_one, OfNat.ofNat_ne_zero, Nat.cast_ofNat]
    norm_num; simp [sub_eq_add_neg]
  rw [hlog]
  let W : PowerSeries A := V1 + V2 + V3
  have hU2 : ∀ j < 4 * m, PowerSeries.coeff j (U ^ 2) = PowerSeries.coeff j (W ^ 2) :=
    fun j hj ↦ by rw [sq, sq]; exact coeff_eq_of_sub_eq_zero_lt hE_diff hE_diff j hj
  have hU3 : ∀ j < 4 * m, PowerSeries.coeff j (U ^ 3) = PowerSeries.coeff j (W ^ 3) :=
    fun j hj ↦ by rw [pow_succ, pow_succ]; exact coeff_eq_of_sub_eq_zero_lt hU2 hE_diff j hj
  rw [map_add, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    hE_diff r hr, hU2 r hr, hU3 r hr]
  have hW2_eq : PowerSeries.coeff r (W ^ 2) = PowerSeries.coeff r (V1 ^ 2 + V1 * V2 + V2 * V1) := by
    rw [← sub_eq_zero, ← map_sub, show W ^ 2 - (V1 ^ 2 + V1 * V2 + V2 * V1) =
        V1 * V3 + V3 * V1 + V2 * V2 + V2 * V3 + V3 * V2 + V3 * V3 by dsimp only [W]; noncomm_ring]
    exact coeff_vanish_add (coeff_vanish_add (coeff_vanish_add (coeff_vanish_add (coeff_vanish_add
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV1 hV3 (by omega))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV3 hV1 (by omega)))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV2 hV2 (by omega)))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV2 hV3 (by omega)))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV3 hV2 (by omega)))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV3 hV3 (by omega)) r hr
  have hW3_eq : PowerSeries.coeff r (W ^ 3) = PowerSeries.coeff r (V1 ^ 3) := by
    rw [← sub_eq_zero, ← map_sub]
    let R23 : PowerSeries A := V2 + V3
    have hR23 : ∀ j < 2 * m, PowerSeries.coeff j R23 = 0 :=
      coeff_vanish_add hV2 (coeff_vanish_mono (by omega) hV3)
    rw [show W ^ 3 - V1 ^ 3 = (V1 * V1 + V1 * R23 + R23 * V1 + R23 * R23) * R23 +
        (V1 * R23 + R23 * V1 + R23 * R23) * V1 by
      rw [show W = V1 + R23 from add_assoc V1 V2 V3]; noncomm_ring]
    have h2m : ∀ j < 2 * m,
        PowerSeries.coeff j (V1 * V1 + V1 * R23 + R23 * V1 + R23 * R23) = 0 :=
      coeff_vanish_add (coeff_vanish_add (coeff_vanish_add
        (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV1 hV1 (by omega))
        (coeff_vanish_mono (a := 2 * m) (b := 3 * m) (by omega)
          (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV1 hR23 (by omega))))
        (coeff_vanish_mono (a := 2 * m) (b := 3 * m) (by omega)
          (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hR23 hV1 (by omega))))
        (coeff_vanish_mono (a := 2 * m) (b := 4 * m) (by omega)
          (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hR23 hR23 (by omega)))
    have h3m : ∀ j < 3 * m, PowerSeries.coeff j (V1 * R23 + R23 * V1 + R23 * R23) = 0 :=
      coeff_vanish_add (coeff_vanish_add
        (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hV1 hR23 (by omega))
        (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hR23 hV1 (by omega)))
        (coeff_vanish_mono (a := 3 * m) (b := 4 * m) (by omega)
          (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hR23 hR23 (by omega)))
    exact coeff_vanish_add (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add h2m hR23 (by omega))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add h3m hV1 (by omega)) r hr
  have hmain : W - (1 / 2 : ℚ) • (V1 ^ 2 + V1 * V2 + V2 * V1) + (1 / 3 : ℚ) • V1 ^ 3 =
      bchCubicApprox F G := by
    apply rat_smul_cancel_of_ne_zero (n := (12 : ℚ)) (by norm_num)
    rw [← sub_eq_zero, ← smul_sub]
    dsimp only [W, V1, V2, V3, bchCubicApprox]
    simp only [mul_add, add_mul, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul, pow_succ, pow_zero, one_mul]
    norm_num; simp only [Algebra.smul_def, map_ofNat]; noncomm_ring
  rw [hW2_eq, hW3_eq, ← PowerSeries.coeff_smul, ← PowerSeries.coeff_smul, ← map_sub, ← map_add,
    hmain]

omit [Algebra ℚ A] in
private lemma commute_C_of_central {c : A} (hc : ∀ a : A, Commute c a) (P : PowerSeries A) :
    Commute (PowerSeries.C c) P := by
  rw [commute_iff_eq]; apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, (hc _).eq]

private lemma coeff_bchSlerp_central_lt_four_mul {c : A} (hc : ∀ a : A, Commute c a)
    {F G : PowerSeries A} {m : ℕ}
    (hF : ∀ j < m, PowerSeries.coeff j F = 0) (hG : ∀ j < m, PowerSeries.coeff j G = 0)
    {r : ℕ} (hr : r < 4 * m) :
    PowerSeries.coeff r (formalBch F (PowerSeries.C c * formalBch (-F) G)) =
      PowerSeries.coeff r
        ((1 - PowerSeries.C c) * F + PowerSeries.C c * G +
          (1 / 12 : ℚ) • (PowerSeries.C c * (1 - PowerSeries.C c) *
            ((G - F) * (F * G - G * F) - (F * G - G * F) * (G - F)))) := by
  have hcomm : ∀ P : PowerSeries A, PowerSeries.C c * P = P * PowerSeries.C c :=
    fun P ↦ (commute_C_of_central hc P).eq
  have hnegF : ∀ j < m, PowerSeries.coeff j (-F) = 0 :=
    fun j hj ↦ by rw [map_neg, hF j hj, neg_zero]
  let Z : PowerSeries A := formalBch (-F) G
  have hZ_lt : ∀ j < m, PowerSeries.coeff j Z = 0 :=
    fun _ hj ↦ coeff_formalBch_eq_zero_of_lt hnegF hG hj
  let W : PowerSeries A := PowerSeries.C c * Z
  have hW_lt : ∀ j < m, PowerSeries.coeff j W = 0 := fun j hj ↦ by
    dsimp only [W]; rw [PowerSeries.coeff_C_mul, hZ_lt j hj, mul_zero]
  rw [show formalBch F (PowerSeries.C c * formalBch (-F) G) = formalBch F W from rfl,
    coeff_formalBch_lt_four_mul hF hW_lt hr]
  change PowerSeries.coeff r (bchCubicApprox F W) = _
  let Z1 : PowerSeries A := G - F
  let Z2 : PowerSeries A := (-(1 / 2 : ℚ)) • (F * G - G * F)
  let Z3 : PowerSeries A := (1 / 12 : ℚ) • (F * (F * G - G * F) - (F * G - G * F) * F) +
    (1 / 12 : ℚ) • (G * (F * G - G * F) - (F * G - G * F) * G)
  have hZ_cubic : ∀ j < 4 * m, PowerSeries.coeff j Z = PowerSeries.coeff j (Z1 + Z2 + Z3) := by
    intro j hj
    dsimp only [Z]; rw [coeff_formalBch_lt_four_mul hnegF hG hj]; congr 1
    apply rat_smul_cancel_of_ne_zero (n := (12 : ℚ)) (by norm_num)
    rw [← sub_eq_zero, ← smul_sub]; dsimp only [Z1, Z2, Z3]
    simp only [sub_mul, mul_sub, mul_neg, neg_mul, smul_add, smul_sub, smul_smul]
    norm_num; simp only [Algebra.smul_def, map_ofNat]; noncomm_ring
  let W1 : PowerSeries A := PowerSeries.C c * Z1
  let W2 : PowerSeries A := PowerSeries.C c * Z2
  let W3 : PowerSeries A := PowerSeries.C c * Z3
  have hC_vanish : ∀ {k} {P : PowerSeries A}, (∀ j < k, PowerSeries.coeff j P = 0) →
      ∀ j < k, PowerSeries.coeff j (PowerSeries.C c * P) = 0 :=
    fun hP j hj ↦ by rw [PowerSeries.coeff_C_mul, hP j hj, mul_zero]
  have hFG : ∀ l < 2 * m, PowerSeries.coeff l (F * G - G * F) = 0 :=
    coeff_vanish_sub (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF hG (by omega))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hG hF (by omega))
  have hW1 : ∀ j < m, PowerSeries.coeff j W1 = 0 := hC_vanish (coeff_vanish_sub hG hF)
  have hW2 : ∀ j < 2 * m, PowerSeries.coeff j W2 = 0 := hC_vanish (coeff_vanish_smul _ hFG)
  have hW3 : ∀ j < 3 * m, PowerSeries.coeff j W3 = 0 := hC_vanish (coeff_vanish_add
    (coeff_vanish_smul _ (coeff_vanish_sub
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF hFG (by omega))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hFG hF (by omega))))
    (coeff_vanish_smul _ (coeff_vanish_sub
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hG hFG (by omega))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hFG hG (by omega)))))
  let W' : PowerSeries A := W1 + W2 + W3
  have hW_eq : ∀ j < 4 * m, PowerSeries.coeff j W = PowerSeries.coeff j W' := fun j hj ↦ by
    rw [show W' = PowerSeries.C c * (Z1 + Z2 + Z3) by dsimp only [W', W1, W2, W3]; noncomm_ring]
    dsimp only [W]; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hZ_cubic j hj]
  rw [bchCubicApprox_congr_lt (fun _ _ ↦ rfl) hW_eq r hr]
  have hW23 : ∀ j < 2 * m, PowerSeries.coeff j (W2 + W3) = 0 :=
    coeff_vanish_add hW2 (coeff_vanish_mono (by omega) hW3)
  let S : PowerSeries A := F + W' + (1 / 2 : ℚ) • (F * (W1 + W2) - (W1 + W2) * F) +
    (1 / 12 : ℚ) • (F * (F * W1 - W1 * F) - (F * W1 - W1 * F) * F) +
    (1 / 12 : ℚ) • (W1 * (W1 * F - F * W1) - (W1 * F - F * W1) * W1)
  have hS_eq : PowerSeries.coeff r (bchCubicApprox F W') = PowerSeries.coeff r S := by
    rw [← sub_eq_zero, ← map_sub]
    have hid :
        bchCubicApprox F W' - S =
          (1 / 2 : ℚ) • (F * W3 - W3 * F) +
            (1 / 12 : ℚ) • (F * (F * (W2 + W3) - (W2 + W3) * F) -
              (F * (W2 + W3) - (W2 + W3) * F) * F) +
            (1 / 12 : ℚ) • ((W1 * ((W2 + W3) * F - F * (W2 + W3)) -
                ((W2 + W3) * F - F * (W2 + W3)) * W1) +
              ((W2 + W3) * ((W1 + W2 + W3) * F - F * (W1 + W2 + W3)) -
                ((W1 + W2 + W3) * F - F * (W1 + W2 + W3)) * (W2 + W3))) := by
      dsimp only [bchCubicApprox, S, W']
      apply rat_smul_cancel_of_ne_zero (n := (12 : ℚ)) (by norm_num)
      simp only [smul_add, smul_sub, smul_smul]; norm_num
      simp only [Algebra.smul_def, map_ofNat]; noncomm_ring
    have hF_W23 := coeff_vanish_sub (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF hW23 (by omega))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hW23 hF (by omega)) (a := 3 * m)
    have hW23_F := coeff_vanish_sub (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hW23 hF (by omega))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF hW23 (by omega)) (a := 3 * m)
    have hW'_lt2 : ∀ j < m, PowerSeries.coeff j (W1 + W2 + W3) = 0 :=
      fun j hj ↦ by rw [← hW_eq j (by omega)]; exact hW_lt j hj
    have hWF_lt := coeff_vanish_sub (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hW'_lt2 hF (by omega))
      (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF hW'_lt2 (by omega)) (a := 2 * m)
    rw [hid]
    exact coeff_vanish_add (coeff_vanish_add
      (coeff_vanish_smul _ (coeff_vanish_sub
        (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF hW3 (by omega))
        (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hW3 hF (by omega))))
      (coeff_vanish_smul _ (coeff_vanish_sub
        (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF hF_W23 (by omega))
        (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hF_W23 hF (by omega)))))
      (coeff_vanish_smul _ (coeff_vanish_add
        (coeff_vanish_sub (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hW1 hW23_F (by omega))
          (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hW23_F hW1 (by omega)))
        (coeff_vanish_sub (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hW23 hWF_lt (by omega))
          (fun _ hl ↦ coeff_mul_eq_zero_of_lt_add hWF_lt hW23 (by omega))))) r hr
  rw [hS_eq]; congr 1
  apply rat_smul_cancel_of_ne_zero (n := (12 : ℚ)) (by norm_num)
  rw [← sub_eq_zero, ← smul_sub]; dsimp only [S, W', W1, W2, W3, Z1, Z2, Z3]
  have hCF : F * PowerSeries.C c = PowerSeries.C c * F := (hcomm F).symm
  have hCG : G * PowerSeries.C c = PowerSeries.C c * G := (hcomm G).symm
  simp only [mul_add, add_mul, sub_mul, mul_sub, mul_neg, smul_add, smul_sub,
    smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
  simp only [Algebra.smul_def, map_ofNat, mul_assoc]
  have push1 : ∀ X : PowerSeries A, F * (PowerSeries.C c * X) = PowerSeries.C c * (F * X) :=
    fun X ↦ by rw [← mul_assoc, hCF, mul_assoc]
  have push2 : ∀ X : PowerSeries A, G * (PowerSeries.C c * X) = PowerSeries.C c * (G * X) :=
    fun X ↦ by rw [← mul_assoc, hCG, mul_assoc]
  simp only [push1, push2, ← mul_assoc]; simp only [mul_assoc, push1]; noncomm_ring

private lemma central_poly_qPoly (p : Polynomial ℝ) (q : QPoly) :
    Commute (⟨p, 0, 0, 0⟩ : QPoly) q := by
  rw [commute_iff_eq]; apply QuaternionAlgebra.ext <;> simp <;> ring

private lemma polySmulQSeries_eq_C_mul (p : Polynomial ℝ) (F : QSeries) :
    polySmulQSeries p F = PowerSeries.C (⟨p, 0, 0, 0⟩ : QPoly) * F := by
  apply PowerSeries.ext; intro r
  rw [coeff_polySmulQSeries, PowerSeries.coeff_C_mul]; apply QuaternionAlgebra.ext <;> simp

private lemma central_coe_real_quat (lam : ℝ) (q : ℍ) : Commute (lam : ℍ) q :=
  Algebra.commutes lam q

private lemma real_smul_powerSeries_eq_C_mul (lam : ℝ) (F : PowerSeries ℍ) :
    lam • F = PowerSeries.C (lam : ℍ) * F := by
  apply PowerSeries.ext; intro r
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, Algebra.smul_def]; rfl

/-- Cubic SLERP-BCH expansion on `QSeries`: if `X` and `Y` vanish below index `m`, then for all
`r < 4 * m`, `formalBchSlerp lam X Y` agrees with
`(1 - lam) X + lam Y + (lam * (1 - lam) / 12) • [(Y - X), [X, Y]]`. -/
theorem coeff_formalBchSlerp_lt_four_mul (lam : Polynomial ℝ) {X Y : QSeries} {m : ℕ}
    (hX : ∀ j < m, PowerSeries.coeff j X = 0) (hY : ∀ j < m, PowerSeries.coeff j Y = 0)
    {r : ℕ} (hr : r < 4 * m) :
    PowerSeries.coeff r (formalBchSlerp lam X Y) =
      PowerSeries.coeff r
        (polySmulQSeries (1 - lam) X + polySmulQSeries lam Y +
          polySmulQSeries (lam * (1 - lam) * Polynomial.C (1 / 12 : ℝ))
            ((Y - X) * (X * Y - Y * X) - (X * Y - Y * X) * (Y - X))) := by
  rw [formalBchSlerp_def, polySmulQSeries_eq_C_mul,
    coeff_bchSlerp_central_lt_four_mul (central_poly_qPoly lam) hX hY hr]
  congr 1; rw [polySmulQSeries_eq_C_mul, polySmulQSeries_eq_C_mul, polySmulQSeries_eq_C_mul]
  have h1m : PowerSeries.C (⟨1 - lam, 0, 0, 0⟩ : QPoly) =
      1 - PowerSeries.C (⟨lam, 0, 0, 0⟩ : QPoly) := by
    rw [← map_one (PowerSeries.C (R := QPoly)), ← map_sub]
    congr 1; apply QuaternionAlgebra.ext <;> simp
  have h12 : PowerSeries.C (⟨lam * (1 - lam) * Polynomial.C (1 / 12 : ℝ), 0, 0, 0⟩ : QPoly) =
      (1 / 12 : ℚ) • (PowerSeries.C (⟨lam, 0, 0, 0⟩ : QPoly) *
        (1 - PowerSeries.C (⟨lam, 0, 0, 0⟩ : QPoly))) := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C_mul]
    rcases n with _ | n
    · simp only [↓reduceIte, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C]
      apply QuaternionAlgebra.ext
      · change _ = ((1 / 12 : ℚ) • (⟨lam, 0, 0, 0⟩ * (1 - ⟨lam, 0, 0, 0⟩) : QPoly)).re
        have hre : (⟨lam, 0, 0, 0⟩ * (1 - ⟨lam, 0, 0, 0⟩) : QPoly).re = lam * (1 - lam) := by simp
        rw [show ((1 / 12 : ℚ) • (⟨lam, 0, 0, 0⟩ * (1 - ⟨lam, 0, 0, 0⟩) : QPoly)).re =
            (1 / 12 : ℚ) • (lam * (1 - lam)) from by rw [← hre]; rfl]
        ext k; simp [Rat.smul_def, mul_comm]
      · simp
      · simp
      · simp
    · simp
  rw [h1m, h12, smul_mul_assoc]

/-- Order-of-vanishing of the nonlinear SLERP-BCH remainder on `QSeries`. -/
theorem coeff_formalBchSlerpRem_eq_zero_of_lt (lam : Polynomial ℝ) {X Y : QSeries} {m : ℕ}
    (hX : ∀ j < m, PowerSeries.coeff j X = 0) (hY : ∀ j < m, PowerSeries.coeff j Y = 0)
    {r : ℕ} (hr : r < 3 * m) : PowerSeries.coeff r (formalBchSlerpRem lam X Y) = 0 := by
  rw [formalBchSlerpRem_def, map_sub,
    coeff_formalBchSlerp_lt_four_mul lam hX hY (by omega), map_add]
  have hXY := coeff_vanish_sub (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hX hY (by omega))
    (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hY hX (by omega)) (a := 2 * m)
  have hYX := coeff_vanish_sub hY hX (a := m)
  have hcub := coeff_vanish_sub (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hYX hXY (by omega))
    (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hXY hYX (by omega)) (a := 3 * m)
  rw [coeff_polySmulQSeries, hcub r hr, smul_zero, add_zero, sub_self]

/-- Cubic SLERP-BCH expansion on `PowerSeries ℍ` for scalar `lam : ℝ`. -/
theorem coeff_formalBchSlerpScalar_lt_four_mul (lam : ℝ) {X Y : PowerSeries ℍ} {m : ℕ}
    (hX : ∀ j < m, PowerSeries.coeff j X = 0) (hY : ∀ j < m, PowerSeries.coeff j Y = 0)
    {r : ℕ} (hr : r < 4 * m) :
    PowerSeries.coeff r (formalBchSlerpScalar lam X Y) =
      PowerSeries.coeff r
        ((1 - lam) • X + lam • Y +
          (lam * (1 - lam) / 12) •
            ((Y - X) * (X * Y - Y * X) - (X * Y - Y * X) * (Y - X))) := by
  rw [formalBchSlerpScalar_def, real_smul_powerSeries_eq_C_mul,
    coeff_bchSlerp_central_lt_four_mul (central_coe_real_quat lam) hX hY hr]
  congr 1
  have h1m : 1 - PowerSeries.C (lam : ℍ) = PowerSeries.C ((1 - lam : ℝ) : ℍ) := by
    rw [← map_one (PowerSeries.C (R := ℍ)), ← map_sub]; congr 1; norm_cast
  have h12 : (1 / 12 : ℚ) • (PowerSeries.C (lam : ℍ) * (1 - PowerSeries.C (lam : ℍ))) =
      PowerSeries.C ((lam * (1 - lam) / 12 : ℝ) : ℍ) := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C]
    rcases n with _ | n
    · simp only [↓reduceIte, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C]
      have hcoe : ((lam : ℍ) * (1 - (lam : ℍ))) = ((lam * (1 - lam) : ℝ) : ℍ) := by norm_cast
      rw [hcoe, Rat.smul_def, show ((1 / 12 : ℚ) : ℍ) = (((1 / 12 : ℚ) : ℝ) : ℍ) by rfl,
        ← Quaternion.coe_mul]
      congr 1; norm_num; ring
    · simp
  rw [← smul_mul_assoc, h12, h1m, ← real_smul_powerSeries_eq_C_mul (1 - lam),
    ← real_smul_powerSeries_eq_C_mul lam,
    ← real_smul_powerSeries_eq_C_mul (lam * (1 - lam) / 12)]

/-- Order-of-vanishing of the nonlinear SLERP-BCH remainder on `PowerSeries ℍ`. -/
theorem coeff_formalBchSlerpScalar_sub_eq_zero_of_lt (lam : ℝ) {X Y : PowerSeries ℍ} {m : ℕ}
    (hX : ∀ j < m, PowerSeries.coeff j X = 0) (hY : ∀ j < m, PowerSeries.coeff j Y = 0)
    {r : ℕ} (hr : r < 3 * m) :
    PowerSeries.coeff r (formalBchSlerpScalar lam X Y - ((1 - lam) • X + lam • Y)) = 0 := by
  rw [map_sub, coeff_formalBchSlerpScalar_lt_four_mul lam hX hY (by omega), map_add]
  have hXY := coeff_vanish_sub (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hX hY (by omega))
    (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hY hX (by omega)) (a := 2 * m)
  have hYX := coeff_vanish_sub hY hX (a := m)
  have hcub := coeff_vanish_sub (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hYX hXY (by omega))
    (fun _ hj ↦ coeff_mul_eq_zero_of_lt_add hXY hYX (by omega)) (a := 3 * m)
  rw [PowerSeries.coeff_smul, hcub r hr, smul_zero, add_zero, sub_self]

omit [Algebra ℚ A] in
private lemma coeff_X_mul_C_lt_one (a : A) :
    ∀ j < 1, PowerSeries.coeff j (PowerSeries.X * PowerSeries.C a) = 0 := fun j hj ↦ by
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rw [PowerSeries.coeff_zero_X_mul]

@[simp]
theorem coeff_zero_formalBch_X_C (a b : A) :
    PowerSeries.coeff 0 (formalBch (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalBch]

@[simp]
theorem coeff_one_formalBch_X_C (a b : A) :
    PowerSeries.coeff 1 (formalBch (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = a + b := by
  rw [coeff_formalBch_lt_four_mul (coeff_X_mul_C_lt_one a) (coeff_X_mul_C_lt_one b)
    (by decide : 1 < 4 * 1)]
  simp only [mul_sub, sub_mul, map_add, map_sub, PowerSeries.coeff_smul, mul_assoc]
  simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul]

@[simp]
theorem coeff_two_formalBch_X_C (a b : A) :
    PowerSeries.coeff 2 (formalBch (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = (1 / 2 : ℚ) • (a * b - b * a) := by
  rw [coeff_formalBch_lt_four_mul (coeff_X_mul_C_lt_one a) (coeff_X_mul_C_lt_one b)
    (by decide : 2 < 4 * 1)]
  simp only [mul_sub, sub_mul, map_add, map_sub, PowerSeries.coeff_smul, mul_assoc]
  simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]

@[simp]
theorem coeff_three_formalBch_X_C (a b : A) :
    PowerSeries.coeff 3 (formalBch (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) =
      (1 / 12 : ℚ) • (a * (a * b - b * a) - (a * b - b * a) * a) +
        (1 / 12 : ℚ) • (b * (b * a - a * b) - (b * a - a * b) * b) := by
  rw [coeff_formalBch_lt_four_mul (coeff_X_mul_C_lt_one a) (coeff_X_mul_C_lt_one b)
    (by decide : 3 < 4 * 1)]
  simp only [mul_sub, sub_mul, map_add, map_sub, PowerSeries.coeff_smul, mul_assoc]
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_X, OfNat.ofNat_ne_one, ↓reduceIte, zero_mul, mul_zero, one_mul,
    sub_self, smul_zero, add_zero, zero_add]

end FormalIdentities

section SlerpIdentities

@[simp]
theorem formalBchSlerp_zero_lam {X Y : QSeries} (hX : PowerSeries.constantCoeff X = 0) :
    formalBchSlerp 0 X Y = X := by
  rw [formalBchSlerp_def, show polySmulQSeries 0 (formalBch (-X) Y) = 0 from by
    apply PowerSeries.ext; intro r; simp, formalBch_zero_right hX]

theorem formalBchSlerp_one_lam {X Y : QSeries}
    (hX : PowerSeries.constantCoeff X = 0) (hY : PowerSeries.constantCoeff Y = 0) :
    formalBchSlerp 1 X Y = Y := by
  rw [formalBchSlerp_def, polySmulQSeries_one, formalBch_def, formalBch_def]
  rw [formalExp_formalLogOneAdd (by simp [map_sub, map_mul]), add_sub_cancel, ← mul_assoc,
    formalExp_mul_formalExp_neg hX, one_mul]
  exact formalLogOneAdd_formalExp hY

@[simp]
theorem formalBchSlerp_self {lam : Polynomial ℝ} {X : QSeries}
    (hX : PowerSeries.constantCoeff X = 0) : formalBchSlerp lam X X = X := by
  rw [formalBchSlerp_def, formalBch_neg_self hX, polySmulQSeries_zero, formalBch_zero_right hX]

@[simp]
theorem formalBchSlerpScalar_zero_lam {X Y : PowerSeries ℍ}
    (hX : PowerSeries.constantCoeff X = 0) : formalBchSlerpScalar 0 X Y = X := by
  rw [formalBchSlerpScalar_def, zero_smul, formalBch_zero_right hX]

theorem formalBchSlerpScalar_one_lam {X Y : PowerSeries ℍ}
    (hX : PowerSeries.constantCoeff X = 0) (hY : PowerSeries.constantCoeff Y = 0) :
    formalBchSlerpScalar 1 X Y = Y := by
  rw [formalBchSlerpScalar_def, one_smul, formalBch_def, formalBch_def]
  rw [formalExp_formalLogOneAdd (by simp [map_sub, map_mul]), add_sub_cancel, ← mul_assoc,
    formalExp_mul_formalExp_neg hX, one_mul]
  exact formalLogOneAdd_formalExp hY

@[simp]
theorem formalBchSlerpScalar_self {lam : ℝ} {X : PowerSeries ℍ}
    (hX : PowerSeries.constantCoeff X = 0) : formalBchSlerpScalar lam X X = X := by
  rw [formalBchSlerpScalar_def, formalBch_neg_self hX, smul_zero, formalBch_zero_right hX]

theorem evalQSeries_formalBch (ξ : ℝ) (F G : QSeries) :
    evalQSeries ξ (formalBch F G) = formalBch (evalQSeries ξ F) (evalQSeries ξ G) :=
  map_formalBch (evalQPoly ξ) F G

theorem shiftQSeries_formalBch (F G : QSeries) :
    shiftQSeries (formalBch F G) = formalBch (shiftQSeries F) (shiftQSeries G) :=
  map_formalBch shiftQPoly F G

theorem evalQSeries_formalBchSlerp (ξ : ℝ) (lam : Polynomial ℝ) (X Y : QSeries) :
    evalQSeries ξ (formalBchSlerp lam X Y) =
      formalBchSlerpScalar (lam.eval ξ) (evalQSeries ξ X) (evalQSeries ξ Y) := by
  rw [formalBchSlerp_def, formalBchSlerpScalar_def, evalQSeries_formalBch,
    evalQSeries_polySmulQSeries, evalQSeries_formalBch, map_neg]

theorem shiftQSeries_formalBchSlerp (lam : Polynomial ℝ) (X Y : QSeries) :
    shiftQSeries (formalBchSlerp lam X Y) =
      formalBchSlerp (shiftPoly lam) (shiftQSeries X) (shiftQSeries Y) := by
  rw [formalBchSlerp_def, formalBchSlerp_def, shiftQSeries_formalBch,
    shiftQSeries_polySmulQSeries, shiftQSeries_formalBch, map_neg]

theorem evalQSeries_formalBchSlerpRem (ξ : ℝ) (lam : Polynomial ℝ) (X Y : QSeries) :
    evalQSeries ξ (formalBchSlerpRem lam X Y) =
      formalBchSlerpScalar (lam.eval ξ) (evalQSeries ξ X) (evalQSeries ξ Y) -
        ((1 - lam.eval ξ) • evalQSeries ξ X + lam.eval ξ • evalQSeries ξ Y) := by
  rw [formalBchSlerpRem_def, map_sub, map_add, evalQSeries_formalBchSlerp,
    evalQSeries_polySmulQSeries, evalQSeries_polySmulQSeries]; simp

theorem shiftQSeries_formalBchSlerpRem (lam : Polynomial ℝ) (X Y : QSeries) :
    shiftQSeries (formalBchSlerpRem lam X Y) =
      formalBchSlerpRem (shiftPoly lam) (shiftQSeries X) (shiftQSeries Y) := by
  rw [formalBchSlerpRem_def, formalBchSlerpRem_def, map_sub, map_add,
    shiftQSeries_formalBchSlerp, shiftQSeries_polySmulQSeries, shiftQSeries_polySmulQSeries]; simp

@[simp]
theorem coeff_zero_formalBchSlerpScalar_X_C (lam : ℝ) (a b : ℍ) :
    PowerSeries.coeff 0 (formalBchSlerpScalar lam (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = 0 := by
  rw [formalBchSlerpScalar_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_formalBch]

@[simp]
theorem coeff_one_formalBchSlerpScalar_X_C (lam : ℝ) (a b : ℍ) :
    PowerSeries.coeff 1 (formalBchSlerpScalar lam (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = (1 - lam) • a + lam • b := by
  rw [coeff_formalBchSlerpScalar_lt_four_mul lam (coeff_X_mul_C_lt_one a)
    (coeff_X_mul_C_lt_one b) (by decide : 1 < 4 * 1)]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, sub_mul, mul_sub, mul_assoc]
  simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul]

@[simp]
theorem coeff_two_formalBchSlerpScalar_X_C (lam : ℝ) (a b : ℍ) :
    PowerSeries.coeff 2 (formalBchSlerpScalar lam (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = 0 := by
  rw [coeff_formalBchSlerpScalar_lt_four_mul lam (coeff_X_mul_C_lt_one a)
    (coeff_X_mul_C_lt_one b) (by decide : 2 < 4 * 1)]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, mul_sub, sub_mul, mul_assoc]
  simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]

@[simp]
theorem coeff_three_formalBchSlerpScalar_X_C (lam : ℝ) (a b : ℍ) :
    PowerSeries.coeff 3 (formalBchSlerpScalar lam (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) =
      (lam * (1 - lam) / 12) • qComm (b - a) (qComm a b) := by
  rw [coeff_formalBchSlerpScalar_lt_four_mul lam (coeff_X_mul_C_lt_one a)
    (coeff_X_mul_C_lt_one b) (by decide : 3 < 4 * 1)]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, mul_sub, sub_mul, mul_assoc]
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_C,
    PowerSeries.coeff_succ_C, zero_add, smul_zero, add_zero]
  rw [qComm_def, qComm_def]; congr 1; noncomm_ring

@[simp]
theorem coeff_zero_formalBchSlerp_X_C (lam : Polynomial ℝ) (a b : QPoly) :
    PowerSeries.coeff 0 (formalBchSlerp lam (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = 0 := by
  rw [formalBchSlerp_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalBch]

@[simp]
theorem coeff_one_formalBchSlerp_X_C (lam : Polynomial ℝ) (a b : QPoly) :
    PowerSeries.coeff 1 (formalBchSlerp lam (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = (1 - lam) • a + lam • b := by
  rw [coeff_formalBchSlerp_lt_four_mul lam (coeff_X_mul_C_lt_one a)
    (coeff_X_mul_C_lt_one b) (by decide : 1 < 4 * 1)]
  simp only [map_add, coeff_polySmulQSeries, sub_mul, mul_sub, map_sub, mul_assoc]
  simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul]

@[simp]
theorem coeff_two_formalBchSlerp_X_C (lam : Polynomial ℝ) (a b : QPoly) :
    PowerSeries.coeff 2 (formalBchSlerp lam (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) = 0 := by
  rw [coeff_formalBchSlerp_lt_four_mul lam (coeff_X_mul_C_lt_one a)
    (coeff_X_mul_C_lt_one b) (by decide : 2 < 4 * 1)]
  simp only [map_add, coeff_polySmulQSeries, sub_mul, mul_sub, map_sub, mul_assoc]
  simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]

@[simp]
theorem coeff_three_formalBchSlerp_X_C (lam : Polynomial ℝ) (a b : QPoly) :
    PowerSeries.coeff 3 (formalBchSlerp lam (PowerSeries.X * PowerSeries.C a)
      (PowerSeries.X * PowerSeries.C b)) =
      (lam * (1 - lam) * Polynomial.C (1 / 12 : ℝ)) •
        ((b - a) * (a * b - b * a) - (a * b - b * a) * (b - a)) := by
  rw [coeff_formalBchSlerp_lt_four_mul lam (coeff_X_mul_C_lt_one a)
    (coeff_X_mul_C_lt_one b) (by decide : 3 < 4 * 1)]
  simp only [map_add, coeff_polySmulQSeries, sub_mul, mul_sub, map_sub, mul_assoc]
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_C,
    PowerSeries.coeff_succ_C, zero_add, smul_zero, add_zero]

end SlerpIdentities

end Papers.arxiv_2606_12833
