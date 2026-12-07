module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Quaternion
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Filtered Divided-Error Calculus for SIDER Interpolation

Formalizes Section 4 of Shingyu Leung,
*A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation* (`arXiv:2606.12833`):
the nodal product $\Pi_k(\xi) = \prod_{m=0}^k (\xi - m)$, polynomial shift operators, formal power
series with quaternion polynomial coefficients, degree-filtered formal series, the filtered finite
difference lemma, and coefficientwise nodal division.

## Main declarations

- **Nodal products and shift operator**:
  - `nodalPoly`, `nodalVal`, `nodalPoly_neville_left`, `nodalPoly_neville_right`,
    `nodalVal_neville_left`, `nodalVal_neville_right`, `shiftPoly`,
    `sub_shiftPoly_eq_zero_of_natDegree_eq_zero`, `natDegree_sub_shiftPoly_le`,
    `dvd_of_eval_nat_eq_zero`.
- **Quaternion polynomial power series**:
  - `QPoly`, `QSeries`, `qPolyDegLe`, `evalQPoly`, `shiftQPoly`, `constQPoly`,
    `polySmulQSeries`, `evalQSeries`, `shiftQSeries`, `IsPureQSeries`.
- **Filtered series and divided-error calculus**:
  - `IsDegreeFiltered` (Definition `\label{def:filtered_series}`),
    `HasFilteredDividedErrorForm` (Equation `\label{eq:filtered_divided_error_form}`),
    `shiftDiffDivX`, `isDegreeFiltered_shiftDiffDivX`, `isDegreeFiltered_sub_shiftQSeries_div_X`
    (Lemma `\label{lem:filtered_difference}`), `exists_eq_nodalPoly_smul_of_eval_zero`,
    `exists_eq_nodalPoly_smul_of_isDegreeFiltered`,
    `hasFilteredDividedErrorForm_of_isDegreeFiltered_of_eval_zero`
    (Lemma `\label{lem:hadamard_nodal}`).

## Source correspondence

- `leu26_BCH_NoFormat.tex`, Section 4
  (`\label{sec:filtered_calculus}`):
  - Definition `\label{def:filtered_series}` -> `IsDegreeFiltered`.
  - Lemma `\label{lem:filtered_difference}` -> `isDegreeFiltered_shiftDiffDivX`,
    `isDegreeFiltered_sub_shiftQSeries_div_X`.
  - Equation `\label{eq:filtered_divided_error_form}` -> `HasFilteredDividedErrorForm`.
  - Lemma `\label{lem:hadamard_nodal}` -> `exists_eq_nodalPoly_smul_of_eval_zero`,
    `exists_eq_nodalPoly_smul_of_isDegreeFiltered`,
    `hasFilteredDividedErrorForm_of_isDegreeFiltered_of_eval_zero`.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2606_12833

/-! ### Nodal Products and Polynomial Shifts -/

/-- The nodal product polynomial $\Pi_k(\xi) = \prod_{m=0}^k (\xi - m)$ over $\mathbb{R}$. -/
noncomputable def nodalPoly (k : ℕ) : Polynomial ℝ :=
  ∏ m ∈ Finset.range (k + 1), (Polynomial.X - Polynomial.C (m : ℝ))

/-- The pointwise nodal product $\Pi_k(\xi) = \prod_{m=0}^k (\xi - m)$ at $\xi \in \mathbb{R}$. -/
def nodalVal (k : ℕ) (ξ : ℝ) : ℝ :=
  ∏ m ∈ Finset.range (k + 1), (ξ - (m : ℝ))

/-- Unfolding lemma for `nodalPoly`. -/
theorem nodalPoly_def (k : ℕ) :
    nodalPoly k = ∏ m ∈ Finset.range (k + 1), (Polynomial.X - Polynomial.C (m : ℝ)) :=
  rfl

/-- Unfolding lemma for `nodalVal`. -/
theorem nodalVal_def (k : ℕ) (ξ : ℝ) :
    nodalVal k ξ = ∏ m ∈ Finset.range (k + 1), (ξ - (m : ℝ)) :=
  rfl

@[simp]
theorem nodalPoly_eval (k : ℕ) (ξ : ℝ) : (nodalPoly k).eval ξ = nodalVal k ξ := by
  simp [nodalPoly, nodalVal, Polynomial.eval_prod]

@[simp]
theorem nodalPoly_zero : nodalPoly 0 = Polynomial.X := by
  simp [nodalPoly]

theorem nodalPoly_succ (k : ℕ) :
    nodalPoly (k + 1) = nodalPoly k * (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℝ)) := by
  simp [nodalPoly, Finset.prod_range_succ]

theorem nodalPoly_two :
    nodalPoly 2 = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C 2) := by
  simp [nodalPoly_succ, nodalPoly_zero]

theorem nodalPoly_monic (k : ℕ) : (nodalPoly k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C (m : ℝ)

@[simp]
theorem nodalPoly_natDegree (k : ℕ) : (nodalPoly k).natDegree = k + 1 := by
  rw [nodalPoly, Polynomial.natDegree_prod_of_monic
    (f := fun m : ℕ ↦ Polynomial.X - Polynomial.C (m : ℝ)) (s := Finset.range (k + 1))
    (fun m _ ↦ Polynomial.monic_X_sub_C (m : ℝ))]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

theorem nodalPoly_ne_zero (k : ℕ) : nodalPoly k ≠ 0 :=
  (nodalPoly_monic k).ne_zero

theorem nodalPoly_eval_nat_eq_zero {k m : ℕ} (hm : m ≤ k) :
    (nodalPoly k).eval (m : ℝ) = 0 := by
  rw [nodalPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) (by simp)

theorem nodalVal_nat_eq_zero {k m : ℕ} (hm : m ≤ k) : nodalVal k (m : ℝ) = 0 := by
  rw [← nodalPoly_eval]
  exact nodalPoly_eval_nat_eq_zero hm

/-- Left Neville recurrence identity for the nodal polynomial $\Pi_k$. -/
theorem nodalPoly_neville_left {k : ℕ} (hk : 1 ≤ k) :
    (1 - Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X) * nodalPoly (k - 1) =
      -Polynomial.C ((k : ℝ)⁻¹) * nodalPoly k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hsucc : nodalPoly k = nodalPoly (k - 1) * (Polynomial.X - Polynomial.C (k : ℝ)) := by
    have h := nodalPoly_succ (k - 1)
    rwa [Nat.sub_add_cancel hk] at h
  rw [hsucc]
  have hlin :
      1 - Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X =
        -Polynomial.C ((k : ℝ)⁻¹) * (Polynomial.X - Polynomial.C (k : ℝ)) := by
    have hmul : Polynomial.C ((k : ℝ)⁻¹) * Polynomial.C (k : ℝ) = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hk0, Polynomial.C_1]
    calc
      1 - Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X
          = Polynomial.C ((k : ℝ)⁻¹) * Polynomial.C (k : ℝ) -
              Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X := by rw [hmul]
      _ = -Polynomial.C ((k : ℝ)⁻¹) * (Polynomial.X - Polynomial.C (k : ℝ)) := by ring
  rw [hlin]
  ring

/-- Right Neville recurrence identity for the shifted nodal polynomial $\Pi_{k-1}(\xi - 1)$. -/
theorem nodalPoly_neville_right {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X) *
        (nodalPoly (k - 1)).comp (Polynomial.X - 1) =
      Polynomial.C ((k : ℝ)⁻¹) * nodalPoly k := by
  have hcomp :
      Polynomial.X * (nodalPoly (k - 1)).comp (Polynomial.X - 1) = nodalPoly k := by
    rw [nodalPoly, Polynomial.prod_comp]
    have hprod :
        ∏ m ∈ Finset.range (k - 1 + 1),
            (Polynomial.X - Polynomial.C (m : ℝ)).comp (Polynomial.X - 1) =
          ∏ m ∈ Finset.range k, (Polynomial.X - Polynomial.C ((m + 1 : ℕ) : ℝ)) := by
      rw [Nat.sub_add_cancel hk]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
        Nat.cast_one, map_add, map_one]
      ring
    rw [hprod, nodalPoly, Finset.prod_range_succ']
    simp [mul_comm]
  calc
    (Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X) *
        (nodalPoly (k - 1)).comp (Polynomial.X - 1)
        = Polynomial.C ((k : ℝ)⁻¹) *
            (Polynomial.X * (nodalPoly (k - 1)).comp (Polynomial.X - 1)) := by ring
    _ = Polynomial.C ((k : ℝ)⁻¹) * nodalPoly k := by rw [hcomp]

/-- Pointwise left Neville recurrence identity for `nodalVal`. -/
theorem nodalVal_neville_left {k : ℕ} (hk : 1 ≤ k) (ξ : ℝ) :
    (1 - (k : ℝ)⁻¹ * ξ) * nodalVal (k - 1) ξ = -(k : ℝ)⁻¹ * nodalVal k ξ := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval ξ) (nodalPoly_neville_left hk)
  simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, nodalPoly_eval] using h

/-- Pointwise right Neville recurrence identity for `nodalVal`. -/
theorem nodalVal_neville_right {k : ℕ} (hk : 1 ≤ k) (ξ : ℝ) :
    ((k : ℝ)⁻¹ * ξ) * nodalVal (k - 1) (ξ - 1) = (k : ℝ)⁻¹ * nodalVal k ξ := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval ξ) (nodalPoly_neville_right hk)
  simpa [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, nodalPoly_eval] using h

/-- The backward unit-shift operator $p(\xi) \mapsto p(\xi - 1)$ on real polynomials. -/
noncomputable def shiftPoly (p : Polynomial ℝ) : Polynomial ℝ :=
  p.comp (Polynomial.X - 1)

/-- Unfolding lemma for `shiftPoly`. -/
theorem shiftPoly_def (p : Polynomial ℝ) : shiftPoly p = p.comp (Polynomial.X - 1) :=
  rfl

@[simp]
theorem shiftPoly_eval (p : Polynomial ℝ) (ξ : ℝ) : (shiftPoly p).eval ξ = p.eval (ξ - 1) := by
  simp [shiftPoly, Polynomial.eval_comp]

@[simp]
theorem shiftPoly_zero : shiftPoly 0 = 0 := by
  simp [shiftPoly]

@[simp]
theorem shiftPoly_one : shiftPoly 1 = 1 := by
  simp [shiftPoly]

@[simp]
theorem shiftPoly_C (c : ℝ) : shiftPoly (Polynomial.C c) = Polynomial.C c := by
  simp [shiftPoly]

@[simp]
theorem shiftPoly_add (p q : Polynomial ℝ) : shiftPoly (p + q) = shiftPoly p + shiftPoly q := by
  simp [shiftPoly, Polynomial.add_comp]

@[simp]
theorem shiftPoly_sub (p q : Polynomial ℝ) : shiftPoly (p - q) = shiftPoly p - shiftPoly q := by
  simp [shiftPoly, Polynomial.sub_comp]

@[simp]
theorem shiftPoly_mul (p q : Polynomial ℝ) : shiftPoly (p * q) = shiftPoly p * shiftPoly q := by
  simp [shiftPoly, Polynomial.mul_comp]

@[simp]
theorem shiftPoly_natDegree (p : Polynomial ℝ) : (shiftPoly p).natDegree = p.natDegree := by
  have hX : (Polynomial.X - (1 : Polynomial ℝ)).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ℝ)
  rw [shiftPoly, Polynomial.natDegree_comp, hX, mul_one]

/-- A degree-zero real polynomial is invariant under `shiftPoly`. -/
theorem sub_shiftPoly_eq_zero_of_natDegree_eq_zero {p : Polynomial ℝ} (hp : p.natDegree = 0) :
    p - shiftPoly p = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp, shiftPoly_C, sub_self]

/-- Taking the unit finite difference $p(\xi) - p(\xi - 1)$ lowers the degree by at least one. -/
theorem natDegree_sub_shiftPoly_le {p : Polynomial ℝ} (r : ℕ) (hp : p.natDegree ≤ r + 1) :
    (p - shiftPoly p).natDegree ≤ r := by
  by_cases hlt : p.natDegree < r + 1
  · have hle : p.natDegree ≤ r := Nat.le_of_lt_succ hlt
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hle (by simpa using hle))
  · have heq : p.natDegree = r + 1 := Nat.le_antisymm hp (Nat.le_of_not_lt hlt)
    have hXdeg : (Polynomial.X - (1 : Polynomial ℝ)).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℝ)
    have hXlc : (Polynomial.X - (1 : Polynomial ℝ)).leadingCoeff = 1 := by
      simpa using (Polynomial.monic_X_sub_C (1 : ℝ)).leadingCoeff
    have hshift_lc : (shiftPoly p).leadingCoeff = p.leadingCoeff := by
      rw [shiftPoly, Polynomial.leadingCoeff_comp (by rw [hXdeg]; exact one_ne_zero),
        hXlc, one_pow, mul_one]
    have hcoeff_eq : (p - shiftPoly p).coeff (r + 1) = 0 := by
      rw [Polynomial.coeff_sub, ← heq, Polynomial.coeff_natDegree, ← shiftPoly_natDegree p,
        Polynomial.coeff_natDegree, hshift_lc, sub_self]
    have hdeg_le : (p - shiftPoly p).natDegree ≤ r + 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hp (by simpa using hp))
    by_cases hzero : p - shiftPoly p = 0
    · simp [hzero]
    · have hne : (p - shiftPoly p).natDegree ≠ r + 1 := by
        intro hdeg
        have hlc : (p - shiftPoly p).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, hdeg, hcoeff_eq]
        exact Polynomial.leadingCoeff_ne_zero.mpr hzero hlc
      exact Nat.le_of_lt_succ (lt_of_le_of_ne hdeg_le hne)

/-- If a real polynomial vanishes at $0, 1, \ldots, k$, then $\Pi_k$ divides it. -/
theorem dvd_of_eval_nat_eq_zero {k : ℕ} {p : Polynomial ℝ}
    (hp : ∀ m ≤ k, p.eval (m : ℝ) = 0) :
    nodalPoly k ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [nodalPoly_zero]
    have h0 : Polynomial.IsRoot p 0 := by simpa using hp 0 le_rfl
    simpa using Polynomial.dvd_iff_isRoot.mpr h0
  | succ k ih =>
    have hprev : nodalPoly k ∣ p := ih (fun m hm ↦ hp m (Nat.le_succ_of_le hm))
    rcases hprev with ⟨q, rfl⟩
    have hroot : (nodalPoly k * q).eval ((k + 1 : ℕ) : ℝ) = 0 := hp (k + 1) le_rfl
    rw [Polynomial.eval_mul] at hroot
    have hnodal_ne : (nodalPoly k).eval ((k + 1 : ℕ) : ℝ) ≠ 0 := by
      rw [nodalPoly, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      have hmlt : m < k + 1 := Finset.mem_range.mp hm
      exact_mod_cast Nat.ne_of_gt hmlt
    have hq0 : Polynomial.IsRoot q ((k + 1 : ℕ) : ℝ) :=
      (mul_eq_zero.mp hroot).resolve_left hnodal_ne
    rcases Polynomial.dvd_iff_isRoot.mpr hq0 with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [nodalPoly_succ, mul_assoc]

/-! ### Quaternion Polynomials and Formal Power Series -/

/-- Quaternions with real-polynomial coefficients, representing polynomial functions of $\xi$. -/
abbrev QPoly : Type := Quaternion (Polynomial ℝ)

/-- Formal power series in $h$ whose coefficients are quaternion polynomials in $\xi$. -/
abbrev QSeries : Type := PowerSeries QPoly

/-- Componentwise degree bound $\deg_\xi q \le d$ for a quaternion polynomial. -/
def qPolyDegLe (q : QPoly) (d : ℕ) : Prop :=
  q.re.natDegree ≤ d ∧ q.imI.natDegree ≤ d ∧ q.imJ.natDegree ≤ d ∧ q.imK.natDegree ≤ d

private theorem natDegree_add_le_of_le {a b : Polynomial ℝ} {d : ℕ}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (a + b).natDegree ≤ d :=
  (Polynomial.natDegree_add_le a b).trans (max_le ha hb)

private theorem natDegree_sub_le_of_le {a b : Polynomial ℝ} {d : ℕ}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (a - b).natDegree ≤ d :=
  (Polynomial.natDegree_sub_le a b).trans (max_le ha hb)

private theorem natDegree_mul_le_of_le {a b : Polynomial ℝ} {d₁ d₂ : ℕ}
    (ha : a.natDegree ≤ d₁) (hb : b.natDegree ≤ d₂) :
    (a * b).natDegree ≤ d₁ + d₂ :=
  (Polynomial.natDegree_mul_le (p := a) (q := b)).trans (Nat.add_le_add ha hb)

theorem qPolyDegLe_zero (d : ℕ) : qPolyDegLe 0 d := by
  simp [qPolyDegLe]

theorem qPolyDegLe_one (d : ℕ) : qPolyDegLe 1 d := by
  simp [qPolyDegLe]

theorem qPolyDegLe_add {p q : QPoly} {d : ℕ}
    (hp : qPolyDegLe p d) (hq : qPolyDegLe q d) :
    qPolyDegLe (p + q) d := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  rcases hq with ⟨g1, g2, g3, g4⟩
  exact ⟨natDegree_add_le_of_le h1 g1, natDegree_add_le_of_le h2 g2,
    natDegree_add_le_of_le h3 g3, natDegree_add_le_of_le h4 g4⟩

theorem qPolyDegLe_neg {q : QPoly} {d : ℕ} (hq : qPolyDegLe q d) :
    qPolyDegLe (-q) d := by
  rcases hq with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa using ‹_›

theorem qPolyDegLe_sub {p q : QPoly} {d : ℕ}
    (hp : qPolyDegLe p d) (hq : qPolyDegLe q d) :
    qPolyDegLe (p - q) d := by
  rw [sub_eq_add_neg]
  exact qPolyDegLe_add hp (qPolyDegLe_neg hq)

theorem qPolyDegLe_mul {p q : QPoly} {d₁ d₂ : ℕ}
    (hp : qPolyDegLe p d₁) (hq : qPolyDegLe q d₂) :
    qPolyDegLe (p * q) (d₁ + d₂) := by
  rcases hp with ⟨p1, p2, p3, p4⟩
  rcases hq with ⟨q1, q2, q3, q4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [QuaternionAlgebra.re_mul] using
      natDegree_sub_le_of_le
        (natDegree_sub_le_of_le
          (natDegree_sub_le_of_le (natDegree_mul_le_of_le p1 q1) (natDegree_mul_le_of_le p2 q2))
          (natDegree_mul_le_of_le p3 q3))
        (natDegree_mul_le_of_le p4 q4)
  · simpa [QuaternionAlgebra.imI_mul] using
      natDegree_sub_le_of_le
        (natDegree_add_le_of_le
          (natDegree_add_le_of_le (natDegree_mul_le_of_le p1 q2) (natDegree_mul_le_of_le p2 q1))
          (natDegree_mul_le_of_le p3 q4))
        (natDegree_mul_le_of_le p4 q3)
  · simpa [QuaternionAlgebra.imJ_mul] using
      natDegree_add_le_of_le
        (natDegree_add_le_of_le
          (natDegree_sub_le_of_le (natDegree_mul_le_of_le p1 q3) (natDegree_mul_le_of_le p2 q4))
          (natDegree_mul_le_of_le p3 q1))
        (natDegree_mul_le_of_le p4 q2)
  · simpa [QuaternionAlgebra.imK_mul] using
      natDegree_add_le_of_le
        (natDegree_sub_le_of_le
          (natDegree_add_le_of_le (natDegree_mul_le_of_le p1 q4) (natDegree_mul_le_of_le p2 q3))
          (natDegree_mul_le_of_le p3 q2))
        (natDegree_mul_le_of_le p4 q1)

theorem qPolyDegLe_smul {p : Polynomial ℝ} {q : QPoly} {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : qPolyDegLe q d₂) :
    qPolyDegLe (p • q) (d₁ + d₂) := by
  rcases hq with ⟨h1, h2, h3, h4⟩
  exact ⟨natDegree_mul_le_of_le hp h1, natDegree_mul_le_of_le hp h2,
    natDegree_mul_le_of_le hp h3, natDegree_mul_le_of_le hp h4⟩

theorem qPolyDegLe_mono {q : QPoly} {d₁ d₂ : ℕ}
    (hq : qPolyDegLe q d₁) (hd : d₁ ≤ d₂) :
    qPolyDegLe q d₂ := by
  rcases hq with ⟨h1, h2, h3, h4⟩
  exact ⟨h1.trans hd, h2.trans hd, h3.trans hd, h4.trans hd⟩

theorem qPolyDegLe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → QPoly) (d : ℕ)
    (hf : ∀ i ∈ s, qPolyDegLe (f i) d) :
    qPolyDegLe (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using qPolyDegLe_zero d
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact qPolyDegLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Evaluation of a quaternion polynomial at $\xi \in \mathbb{R}$, as a ring homomorphism
`QPoly →+* ℍ`. -/
noncomputable def evalQPoly (ξ : ℝ) : QPoly →+* ℍ where
  toFun q := ⟨q.re.eval ξ, q.imI.eval ξ, q.imJ.eval ξ, q.imK.eval ξ⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_mul' p q := by ext <;> simp <;> ring

@[simp]
theorem evalQPoly_re (ξ : ℝ) (q : QPoly) : (evalQPoly ξ q).re = q.re.eval ξ :=
  rfl

@[simp]
theorem evalQPoly_imI (ξ : ℝ) (q : QPoly) : (evalQPoly ξ q).imI = q.imI.eval ξ :=
  rfl

@[simp]
theorem evalQPoly_imJ (ξ : ℝ) (q : QPoly) : (evalQPoly ξ q).imJ = q.imJ.eval ξ :=
  rfl

@[simp]
theorem evalQPoly_imK (ξ : ℝ) (q : QPoly) : (evalQPoly ξ q).imK = q.imK.eval ξ :=
  rfl

@[simp]
theorem evalQPoly_smul (ξ : ℝ) (p : Polynomial ℝ) (q : QPoly) :
    evalQPoly ξ (p • q) = p.eval ξ • evalQPoly ξ q := by
  ext <;> simp

/-- Componentwise backward unit-shift ring homomorphism $q(\xi) \mapsto q(\xi - 1)$ on `QPoly`. -/
noncomputable def shiftQPoly : QPoly →+* QPoly where
  toFun q := ⟨shiftPoly q.re, shiftPoly q.imI, shiftPoly q.imJ, shiftPoly q.imK⟩
  map_zero' := by apply QuaternionAlgebra.ext <;> simp
  map_one' := by apply QuaternionAlgebra.ext <;> simp
  map_add' p q := by apply QuaternionAlgebra.ext <;> simp
  map_mul' p q := by apply QuaternionAlgebra.ext <;> simp <;> ring

@[simp]
theorem shiftQPoly_re (q : QPoly) : (shiftQPoly q).re = shiftPoly q.re :=
  rfl

@[simp]
theorem shiftQPoly_imI (q : QPoly) : (shiftQPoly q).imI = shiftPoly q.imI :=
  rfl

@[simp]
theorem shiftQPoly_imJ (q : QPoly) : (shiftQPoly q).imJ = shiftPoly q.imJ :=
  rfl

@[simp]
theorem shiftQPoly_imK (q : QPoly) : (shiftQPoly q).imK = shiftPoly q.imK :=
  rfl

@[simp]
theorem evalQPoly_shiftQPoly (ξ : ℝ) (q : QPoly) :
    evalQPoly ξ (shiftQPoly q) = evalQPoly (ξ - 1) q := by
  ext <;> simp

/-- A degree-zero quaternion polynomial is invariant under `shiftQPoly`. -/
theorem sub_shiftQPoly_eq_zero_of_deg_zero {q : QPoly} (hq : qPolyDegLe q 0) :
    q - shiftQPoly q = 0 := by
  rcases hq with ⟨h1, h2, h3, h4⟩
  apply QuaternionAlgebra.ext
  · exact sub_shiftPoly_eq_zero_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h1)
  · exact sub_shiftPoly_eq_zero_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h2)
  · exact sub_shiftPoly_eq_zero_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h3)
  · exact sub_shiftPoly_eq_zero_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h4)

/-- Componentwise degree drop under the finite difference $q(\xi) - q(\xi - 1)$. -/
theorem qPolyDegLe_sub_shiftQPoly {q : QPoly} {r : ℕ} (hq : qPolyDegLe q (r + 1)) :
    qPolyDegLe (q - shiftQPoly q) r := by
  rcases hq with ⟨h1, h2, h3, h4⟩
  exact ⟨natDegree_sub_shiftPoly_le r h1, natDegree_sub_shiftPoly_le r h2,
    natDegree_sub_shiftPoly_le r h3, natDegree_sub_shiftPoly_le r h4⟩

@[simp]
theorem shiftQPoly_smul (p : Polynomial ℝ) (q : QPoly) :
    shiftQPoly (p • q) = shiftPoly p • shiftQPoly q := by
  apply QuaternionAlgebra.ext <;> simp

/-- Embedding of constant quaternions $\mathbb{H}$ into quaternion polynomials `QPoly`. -/
noncomputable def constQPoly : ℍ →+* QPoly where
  toFun q := ⟨Polynomial.C q.re, Polynomial.C q.imI, Polynomial.C q.imJ, Polynomial.C q.imK⟩
  map_zero' := by apply QuaternionAlgebra.ext <;> simp
  map_one' := by apply QuaternionAlgebra.ext <;> simp
  map_add' p q := by apply QuaternionAlgebra.ext <;> simp
  map_mul' p q := by apply QuaternionAlgebra.ext <;> simp <;> ring

theorem qPolyDegLe_constQPoly (q : ℍ) : qPolyDegLe (constQPoly q) 0 := by
  simp [qPolyDegLe, constQPoly]

@[simp]
theorem evalQPoly_constQPoly (ξ : ℝ) (q : ℍ) : evalQPoly ξ (constQPoly q) = q := by
  ext <;> simp [constQPoly]

@[simp]
theorem shiftQPoly_constQPoly (q : ℍ) : shiftQPoly (constQPoly q) = constQPoly q := by
  apply QuaternionAlgebra.ext <;> simp [constQPoly]

/-- Coefficientwise scalar multiplication of a formal series `F : QSeries` by a real
polynomial $p(\xi)$. -/
noncomputable def polySmulQSeries (p : Polynomial ℝ) (F : QSeries) : QSeries :=
  PowerSeries.mk fun r ↦ p • PowerSeries.coeff r F

@[simp]
theorem coeff_polySmulQSeries (p : Polynomial ℝ) (F : QSeries) (r : ℕ) :
    PowerSeries.coeff r (polySmulQSeries p F) = p • PowerSeries.coeff r F :=
  PowerSeries.coeff_mk r _

@[simp]
theorem polySmulQSeries_zero (p : Polynomial ℝ) : polySmulQSeries p 0 = 0 := by
  apply PowerSeries.ext
  intro r
  simp

@[simp]
theorem polySmulQSeries_one (F : QSeries) : polySmulQSeries 1 F = F := by
  apply PowerSeries.ext
  intro r
  simp

theorem polySmulQSeries_add (p : Polynomial ℝ) (F G : QSeries) :
    polySmulQSeries p (F + G) = polySmulQSeries p F + polySmulQSeries p G := by
  apply PowerSeries.ext
  intro r
  simp [smul_add]

theorem polySmulQSeries_sub (p : Polynomial ℝ) (F G : QSeries) :
    polySmulQSeries p (F - G) = polySmulQSeries p F - polySmulQSeries p G := by
  apply PowerSeries.ext
  intro r
  simp [smul_sub]

theorem polySmulQSeries_neg (p : Polynomial ℝ) (F : QSeries) :
    polySmulQSeries p (-F) = -polySmulQSeries p F := by
  apply PowerSeries.ext
  intro r
  simp

theorem polySmulQSeries_mul_assoc (p q : Polynomial ℝ) (F : QSeries) :
    polySmulQSeries (p * q) F = polySmulQSeries p (polySmulQSeries q F) := by
  apply PowerSeries.ext
  intro r
  simp [mul_smul]

theorem polySmulQSeries_mul_left (p : Polynomial ℝ) (F G : QSeries) :
    polySmulQSeries p (F * G) = polySmulQSeries p F * G := by
  apply PowerSeries.ext
  intro r
  rw [coeff_polySmulQSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.smul_sum (r := p)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_polySmulQSeries, smul_mul_assoc]

theorem polySmulQSeries_mul_right (p : Polynomial ℝ) (F G : QSeries) :
    polySmulQSeries p (F * G) = F * polySmulQSeries p G := by
  apply PowerSeries.ext
  intro r
  rw [coeff_polySmulQSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.smul_sum (r := p)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_polySmulQSeries, mul_smul_comm]

theorem polySmulQSeries_C_mul_X_pow (p : Polynomial ℝ) (n : ℕ) (F : QSeries) :
    polySmulQSeries p (PowerSeries.X ^ n * F) = PowerSeries.X ^ n * polySmulQSeries p F :=
  polySmulQSeries_mul_right p (PowerSeries.X ^ n) F

/-- Coefficientwise evaluation of a quaternion polynomial power series at $\xi \in \mathbb{R}$. -/
noncomputable def evalQSeries (ξ : ℝ) : QSeries →+* PowerSeries ℍ :=
  PowerSeries.map (evalQPoly ξ)

@[simp]
theorem coeff_evalQSeries (ξ : ℝ) (F : QSeries) (r : ℕ) :
    PowerSeries.coeff r (evalQSeries ξ F) = evalQPoly ξ (PowerSeries.coeff r F) :=
  rfl

@[simp]
theorem evalQSeries_polySmulQSeries (ξ : ℝ) (p : Polynomial ℝ) (F : QSeries) :
    evalQSeries ξ (polySmulQSeries p F) = p.eval ξ • evalQSeries ξ F := by
  apply PowerSeries.ext
  intro r
  simp

/-- Coefficientwise backward unit-shift ring homomorphism on `QSeries`. -/
noncomputable def shiftQSeries : QSeries →+* QSeries :=
  PowerSeries.map shiftQPoly

@[simp]
theorem coeff_shiftQSeries (F : QSeries) (r : ℕ) :
    PowerSeries.coeff r (shiftQSeries F) = shiftQPoly (PowerSeries.coeff r F) :=
  rfl

@[simp]
theorem shiftQSeries_polySmulQSeries (p : Polynomial ℝ) (F : QSeries) :
    shiftQSeries (polySmulQSeries p F) = polySmulQSeries (shiftPoly p) (shiftQSeries F) := by
  apply PowerSeries.ext
  intro r
  simp

@[simp]
theorem evalQSeries_shiftQSeries (ξ : ℝ) (F : QSeries) :
    evalQSeries ξ (shiftQSeries F) = evalQSeries (ξ - 1) F := by
  apply PowerSeries.ext
  intro r
  simp

/-- A formal quaternion polynomial power series is pure imaginary if every coefficient has zero
real part. -/
def IsPureQSeries (F : QSeries) : Prop :=
  ∀ r : ℕ, (PowerSeries.coeff r F).re = 0

/-! ### Degree-Filtered Series and Divided-Error Calculus -/

/-- A formal series $C(\xi, h) = \sum_{r=0}^\infty h^r C_r(\xi)$ is degree-filtered if for every
$r \in \mathbb{N}$ the polynomial coefficient $C_r(\xi)$ has degree at most $r$ in $\xi$. -/
def IsDegreeFiltered (C : QSeries) : Prop :=
  ∀ r : ℕ, qPolyDegLe (PowerSeries.coeff r C) r

theorem isDegreeFiltered_zero : IsDegreeFiltered 0 := by
  intro r
  simpa using qPolyDegLe_zero r

theorem isDegreeFiltered_one : IsDegreeFiltered 1 := by
  intro r
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact qPolyDegLe_one r
  · exact qPolyDegLe_zero r

theorem isDegreeFiltered_add {F G : QSeries}
    (hF : IsDegreeFiltered F) (hG : IsDegreeFiltered G) :
    IsDegreeFiltered (F + G) := by
  intro r
  rw [map_add]
  exact qPolyDegLe_add (hF r) (hG r)

theorem isDegreeFiltered_neg {F : QSeries} (hF : IsDegreeFiltered F) :
    IsDegreeFiltered (-F) := by
  intro r
  rw [map_neg]
  exact qPolyDegLe_neg (hF r)

theorem isDegreeFiltered_sub {F G : QSeries}
    (hF : IsDegreeFiltered F) (hG : IsDegreeFiltered G) :
    IsDegreeFiltered (F - G) := by
  intro r
  rw [map_sub]
  exact qPolyDegLe_sub (hF r) (hG r)

theorem isDegreeFiltered_mul {F G : QSeries}
    (hF : IsDegreeFiltered F) (hG : IsDegreeFiltered G) :
    IsDegreeFiltered (F * G) := by
  intro r
  rw [PowerSeries.coeff_mul]
  refine qPolyDegLe_finset_sum _ _ r fun x hx ↦ ?_
  have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
  rw [← hsum]
  exact qPolyDegLe_mul (hF x.1) (hG x.2)

theorem isDegreeFiltered_pow {F : QSeries} (hF : IsDegreeFiltered F) (n : ℕ) :
    IsDegreeFiltered (F ^ n) := by
  induction n with
  | zero =>
    simpa using isDegreeFiltered_one
  | succ n ih =>
    rw [pow_succ]
    exact isDegreeFiltered_mul ih hF

theorem isDegreeFiltered_finset_sum {ι : Type*} (s : Finset ι) (f : ι → QSeries)
    (hf : ∀ i ∈ s, IsDegreeFiltered (f i)) :
    IsDegreeFiltered (∑ i ∈ s, f i) := by
  intro r
  rw [map_sum]
  exact qPolyDegLe_finset_sum s (fun i ↦ PowerSeries.coeff r (f i)) r
    fun i hi ↦ hf i hi r

theorem isDegreeFiltered_C_constQPoly (q : ℍ) :
    IsDegreeFiltered (PowerSeries.C (constQPoly q)) := by
  intro r
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact qPolyDegLe_mono (qPolyDegLe_constQPoly q) (Nat.zero_le r)
  · exact qPolyDegLe_zero r

theorem isDegreeFiltered_X_mul {G : QSeries} (hG : IsDegreeFiltered G) :
    IsDegreeFiltered (PowerSeries.X * G) := by
  intro r
  cases r with
  | zero =>
    simpa using qPolyDegLe_zero 0
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul]
    exact qPolyDegLe_mono (hG r) (Nat.le_succ r)

theorem isDegreeFiltered_shiftQSeries {C : QSeries} (hC : IsDegreeFiltered C) :
    IsDegreeFiltered (shiftQSeries C) := by
  intro r
  rcases hC r with ⟨h1, h2, h3, h4⟩
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

theorem isDegreeFiltered_polySmul_X_mul {p : Polynomial ℝ} {G : QSeries}
    (hp : p.natDegree ≤ 1) (hG : IsDegreeFiltered G) :
    IsDegreeFiltered (polySmulQSeries p (PowerSeries.X * G)) := by
  intro r
  cases r with
  | zero =>
    simp [qPolyDegLe_zero]
  | succ r =>
    rw [coeff_polySmulQSeries, PowerSeries.coeff_succ_X_mul]
    simpa [Nat.add_comm] using qPolyDegLe_smul hp (hG r)

theorem isDegreeFiltered_C_smul (c : ℝ) {C : QSeries} (hC : IsDegreeFiltered C) :
    IsDegreeFiltered (polySmulQSeries (Polynomial.C c) C) := by
  intro r
  rw [coeff_polySmulQSeries]
  have hc : (Polynomial.C c).natDegree ≤ 0 := by simp
  simpa using qPolyDegLe_smul hc (hC r)

/-- A formal series $E(\xi, h)$ has filtered divided-error form of level $k$ if
$E(\xi, h) = h^{k+1} \Pi_k(\xi) C(\xi, h)$ for some degree-filtered series $C$. -/
def HasFilteredDividedErrorForm (k : ℕ) (E : QSeries) : Prop :=
  ∃ C : QSeries, IsDegreeFiltered C ∧
    E = PowerSeries.X ^ (k + 1) * polySmulQSeries (nodalPoly k) C

/-- The formal divided finite difference $(C(\xi, h) - C(\xi - 1, h)) / h$, defined by shifting
the $h$-index of $C - \mathrm{shiftQSeries}(C)$ down by one. -/
noncomputable def shiftDiffDivX (C : QSeries) : QSeries :=
  PowerSeries.mk fun r ↦ PowerSeries.coeff (r + 1) C - shiftQPoly (PowerSeries.coeff (r + 1) C)

/-- The constant term of $C(\xi, h) - C(\xi - 1, h)$ vanishes whenever $C$ is degree-filtered. -/
theorem constantCoeff_sub_shiftQSeries {C : QSeries} (hC : IsDegreeFiltered C) :
    PowerSeries.constantCoeff (C - shiftQSeries C) = 0 := by
  rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftQSeries]
  exact sub_shiftQPoly_eq_zero_of_deg_zero (hC 0)

/-- Multiplying `shiftDiffDivX C` by $h$ recovers $C(\xi, h) - C(\xi - 1, h)$ when $C$ is
degree-filtered. -/
theorem X_mul_shiftDiffDivX {C : QSeries} (hC : IsDegreeFiltered C) :
    PowerSeries.X * shiftDiffDivX C = C - shiftQSeries C := by
  apply PowerSeries.ext
  intro r
  cases r with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_sub_shiftQSeries hC]
  | succ r =>
    simp [shiftDiffDivX]

/-- Filtered finite difference lemma: if $C$ is degree-filtered, then
$(C(\xi, h) - C(\xi - 1, h)) / h$ is again degree-filtered. -/
theorem isDegreeFiltered_shiftDiffDivX {C : QSeries} (hC : IsDegreeFiltered C) :
    IsDegreeFiltered (shiftDiffDivX C) := by
  intro r
  rw [shiftDiffDivX, PowerSeries.coeff_mk]
  exact qPolyDegLe_sub_shiftQPoly (hC (r + 1))

/-- Existential form of the filtered finite difference lemma: if $C$ is degree-filtered, then
there exists a degree-filtered series $D$ with $h D(\xi, h) = C(\xi, h) - C(\xi - 1, h)$. -/
theorem isDegreeFiltered_sub_shiftQSeries_div_X {C : QSeries} (hC : IsDegreeFiltered C) :
    ∃ D : QSeries, IsDegreeFiltered D ∧ PowerSeries.X * D = C - shiftQSeries C :=
  ⟨shiftDiffDivX C, isDegreeFiltered_shiftDiffDivX hC, X_mul_shiftDiffDivX hC⟩

private theorem evalQPoly_eq_zero_iff (ξ : ℝ) (q : QPoly) :
    evalQPoly ξ q = 0 ↔
      q.re.eval ξ = 0 ∧ q.imI.eval ξ = 0 ∧ q.imJ.eval ξ = 0 ∧ q.imK.eval ξ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg QuaternionAlgebra.re h
    · simpa using congrArg QuaternionAlgebra.imI h
    · simpa using congrArg QuaternionAlgebra.imJ h
    · simpa using congrArg QuaternionAlgebra.imK h
  · rintro ⟨h1, h2, h3, h4⟩
    ext <;> assumption

private theorem poly_quotient_eq_zero_and_deg {k r : ℕ} {a b : Polynomial ℝ}
    (hab : a = nodalPoly k * b) (ha : a.natDegree ≤ r) :
    (r < k + 1 → b = 0) ∧ (k + 1 ≤ r → b.natDegree ≤ r - (k + 1)) := by
  constructor
  · intro hr
    by_contra hb
    have hdeg : a.natDegree = k + 1 + b.natDegree := by
      rw [hab, Polynomial.natDegree_mul (nodalPoly_ne_zero k) hb, nodalPoly_natDegree]
    omega
  · intro hr
    by_cases hb : b = 0
    · simp [hb]
    · have hdeg : a.natDegree = k + 1 + b.natDegree := by
        rw [hab, Polynomial.natDegree_mul (nodalPoly_ne_zero k) hb, nodalPoly_natDegree]
      omega

/-- Coefficientwise division by the nodal factor: if a formal quaternion polynomial series
vanishes at the nodes $\xi = 0, 1, \ldots, k$, then it is divisible by $\Pi_k(\xi)$. -/
theorem exists_eq_nodalPoly_smul_of_eval_zero {k : ℕ} {F : QSeries}
    (hF : ∀ m ≤ k, evalQSeries (m : ℝ) F = 0) :
    ∃ D : QSeries, F = polySmulQSeries (nodalPoly k) D := by
  have hcoeff : ∀ r : ℕ, ∃ d : QPoly, PowerSeries.coeff r F = nodalPoly k • d := by
    intro r
    have hvan : ∀ m ≤ k, evalQPoly (m : ℝ) (PowerSeries.coeff r F) = 0 := by
      intro m hm
      have := congrArg (PowerSeries.coeff r) (hF m hm)
      simpa using this
    have hre : nodalPoly k ∣ (PowerSeries.coeff r F).re :=
      dvd_of_eval_nat_eq_zero fun m hm ↦ ((evalQPoly_eq_zero_iff (m : ℝ) _).mp (hvan m hm)).1
    have himI : nodalPoly k ∣ (PowerSeries.coeff r F).imI :=
      dvd_of_eval_nat_eq_zero fun m hm ↦ ((evalQPoly_eq_zero_iff (m : ℝ) _).mp (hvan m hm)).2.1
    have himJ : nodalPoly k ∣ (PowerSeries.coeff r F).imJ :=
      dvd_of_eval_nat_eq_zero fun m hm ↦ ((evalQPoly_eq_zero_iff (m : ℝ) _).mp (hvan m hm)).2.2.1
    have himK : nodalPoly k ∣ (PowerSeries.coeff r F).imK :=
      dvd_of_eval_nat_eq_zero fun m hm ↦ ((evalQPoly_eq_zero_iff (m : ℝ) _).mp (hvan m hm)).2.2.2
    rcases hre with ⟨d1, hd1⟩
    rcases himI with ⟨d2, hd2⟩
    rcases himJ with ⟨d3, hd3⟩
    rcases himK with ⟨d4, hd4⟩
    refine ⟨⟨d1, d2, d3, d4⟩, ?_⟩
    apply QuaternionAlgebra.ext <;> simpa using ‹_›
  choose d hd using hcoeff
  refine ⟨PowerSeries.mk d, ?_⟩
  apply PowerSeries.ext
  intro r
  simp [hd r]

/-- Division by the nodal factor with degree control: if a degree-filtered series $F$ vanishes at
the nodes $\xi = 0, 1, \ldots, k$, then $F = \Pi_k(\xi) D$ where the coefficients of $D$ vanish
for $r < k + 1$ and have degree at most $r - (k + 1)$ for $r \ge k + 1$. -/
theorem exists_eq_nodalPoly_smul_of_isDegreeFiltered {k : ℕ} {F : QSeries}
    (hfilt : IsDegreeFiltered F) (hF : ∀ m ≤ k, evalQSeries (m : ℝ) F = 0) :
    ∃ D : QSeries,
      F = polySmulQSeries (nodalPoly k) D ∧
      (∀ r < k + 1, PowerSeries.coeff r D = 0) ∧
      (∀ r, k + 1 ≤ r → qPolyDegLe (PowerSeries.coeff r D) (r - (k + 1))) := by
  rcases exists_eq_nodalPoly_smul_of_eval_zero hF with ⟨D, hD⟩
  refine ⟨D, hD, ?_, ?_⟩
  · intro r hr
    have hcoeff : PowerSeries.coeff r F = nodalPoly k • PowerSeries.coeff r D := by
      simpa using congrArg (PowerSeries.coeff r) hD
    rcases hfilt r with ⟨h1, h2, h3, h4⟩
    have e1 : (PowerSeries.coeff r F).re = nodalPoly k * (PowerSeries.coeff r D).re := by
      simpa using congrArg QuaternionAlgebra.re hcoeff
    have e2 : (PowerSeries.coeff r F).imI = nodalPoly k * (PowerSeries.coeff r D).imI := by
      simpa using congrArg QuaternionAlgebra.imI hcoeff
    have e3 : (PowerSeries.coeff r F).imJ = nodalPoly k * (PowerSeries.coeff r D).imJ := by
      simpa using congrArg QuaternionAlgebra.imJ hcoeff
    have e4 : (PowerSeries.coeff r F).imK = nodalPoly k * (PowerSeries.coeff r D).imK := by
      simpa using congrArg QuaternionAlgebra.imK hcoeff
    apply QuaternionAlgebra.ext
    · exact (poly_quotient_eq_zero_and_deg e1 h1).1 hr
    · exact (poly_quotient_eq_zero_and_deg e2 h2).1 hr
    · exact (poly_quotient_eq_zero_and_deg e3 h3).1 hr
    · exact (poly_quotient_eq_zero_and_deg e4 h4).1 hr
  · intro r hr
    have hcoeff : PowerSeries.coeff r F = nodalPoly k • PowerSeries.coeff r D := by
      simpa using congrArg (PowerSeries.coeff r) hD
    rcases hfilt r with ⟨h1, h2, h3, h4⟩
    have e1 : (PowerSeries.coeff r F).re = nodalPoly k * (PowerSeries.coeff r D).re := by
      simpa using congrArg QuaternionAlgebra.re hcoeff
    have e2 : (PowerSeries.coeff r F).imI = nodalPoly k * (PowerSeries.coeff r D).imI := by
      simpa using congrArg QuaternionAlgebra.imI hcoeff
    have e3 : (PowerSeries.coeff r F).imJ = nodalPoly k * (PowerSeries.coeff r D).imJ := by
      simpa using congrArg QuaternionAlgebra.imJ hcoeff
    have e4 : (PowerSeries.coeff r F).imK = nodalPoly k * (PowerSeries.coeff r D).imK := by
      simpa using congrArg QuaternionAlgebra.imK hcoeff
    exact ⟨(poly_quotient_eq_zero_and_deg e1 h1).2 hr,
      (poly_quotient_eq_zero_and_deg e2 h2).2 hr,
      (poly_quotient_eq_zero_and_deg e3 h3).2 hr,
      (poly_quotient_eq_zero_and_deg e4 h4).2 hr⟩

/-- Any degree-filtered series vanishing at the nodes $\xi = 0, 1, \ldots, k$ has the filtered
divided-error form $h^{k+1} \Pi_k(\xi) C(\xi, h)$ with $C$ degree-filtered. -/
theorem hasFilteredDividedErrorForm_of_isDegreeFiltered_of_eval_zero {k : ℕ} {F : QSeries}
    (hfilt : IsDegreeFiltered F) (hF : ∀ m ≤ k, evalQSeries (m : ℝ) F = 0) :
    HasFilteredDividedErrorForm k F := by
  rcases exists_eq_nodalPoly_smul_of_isDegreeFiltered hfilt hF with ⟨D, hD, hlow, hdeg⟩
  let C : QSeries := PowerSeries.mk fun r ↦ PowerSeries.coeff (r + (k + 1)) D
  refine ⟨C, ?_, ?_⟩
  · intro r
    rw [PowerSeries.coeff_mk]
    simpa [Nat.add_sub_cancel] using hdeg (r + (k + 1)) (Nat.le_add_left (k + 1) r)
  · rw [hD, ← polySmulQSeries_C_mul_X_pow]
    congr 1
    apply PowerSeries.ext
    intro r
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hr
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hr]
    · exact hlow r (Nat.lt_of_not_ge hr)

end Papers.arxiv_2606_12833
