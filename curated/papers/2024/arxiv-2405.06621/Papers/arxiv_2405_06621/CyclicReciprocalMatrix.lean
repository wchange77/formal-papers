module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.GaloisCyclic
public import PaperLib.InformationTheory.Coding.StreamingCode.DiagonalEmbedding

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Reciprocal Parity-Check Matrices and Sub-Column Engine for Cyclic Codes (`arXiv:2405.06621v1`)

Formalization of the zero-run functional $Z(p(X))$, Toeplitz parity-check matrices from the
reciprocal polynomial, canonical check/reciprocal polynomials of arbitrary cyclic codes via
`InformationTheory.cyclicCodeGenPolyEquiv`, and the prefix-column / zero-subcolumn engine from
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, *On Streaming Codes for Simultaneously
Correcting Burst and Random Erasures* (`arXiv:2405.06621v1`,
`extended_v1.tex`, Sections II-A, II-C, and V).

## Main declarations

* `Papers.arxiv_2405_06621.IsZeroCoeffRun`, `Papers.arxiv_2405_06621.maxZeroRun`,
  `Papers.arxiv_2405_06621.maxZeroRun_lt_natDegree`,
  `Papers.arxiv_2405_06621.exists_isZeroCoeffRun_maxZeroRun`,
  `Papers.arxiv_2405_06621.maxZeroRun_eq_zero_iff`,
  `Papers.arxiv_2405_06621.le_maxZeroRun_iff_exists_Ioo`,
  `Papers.arxiv_2405_06621.maxZeroRun_C_mul`.
* `Papers.arxiv_2405_06621.cyclicReciprocalParityCheck`,
  `Papers.arxiv_2405_06621.row_cyclicReciprocalParityCheck`,
  `Papers.arxiv_2405_06621.cyclicShift_row_cyclicReciprocalParityCheck`,
  `Papers.arxiv_2405_06621.linearIndependent_row_cyclicReciprocalParityCheck`,
  `Papers.arxiv_2405_06621.generatedBy_cyclicReciprocalParityCheck`,
  `Papers.arxiv_2405_06621.isParityCheckMatrix_cyclicReciprocalParityCheck`,
  `Papers.arxiv_2405_06621.cyclicCodeGenPoly`,
  `Papers.arxiv_2405_06621.cyclicCodeCheckPoly`,
  `Papers.arxiv_2405_06621.cyclicCodeReciprocalPoly`,
  `Papers.arxiv_2405_06621.isParityCheckMatrix_cyclicReciprocalParityCheck_of_isCyclicCode`.
* `Papers.arxiv_2405_06621.linearIndepOn_col_cyclicReciprocalParityCheck_lt`,
  `Papers.arxiv_2405_06621.mem_span_col_cyclicReciprocalParityCheck_lt_iff`,
  `Papers.arxiv_2405_06621.exists_col_zero_suffix_iff_le_maxZeroRun`,
  `Papers.arxiv_2405_06621.maxZeroRun_reverse_lt_sub`,
  `Papers.arxiv_2405_06621.maxZeroRun_cyclicCodeReciprocalPoly_lt_sub`,
  `Papers.arxiv_2405_06621.two_le_hammingMinDist_cyclicCode`,
  `Papers.arxiv_2405_06621.two_le_hammingMinDist_of_isCyclicCode`.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`):
  * Section II-A (lines 227–228, `Z(p(X))`): `IsZeroCoeffRun`, `maxZeroRun`.
  * Section II-C (lines 291–301): `cyclicReciprocalParityCheck`,
    `isParityCheckMatrix_cyclicReciprocalParityCheck`,
    `isParityCheckMatrix_cyclicReciprocalParityCheck_of_isCyclicCode`.
  * Section V (lines 473–482 & 494–496): `linearIndepOn_col_cyclicReciprocalParityCheck_lt`,
    `mem_span_col_cyclicReciprocalParityCheck_lt_iff`,
    `exists_col_zero_suffix_iff_le_maxZeroRun`, `maxZeroRun_reverse_lt_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open Finset Polynomial InformationTheory PaperLib.InformationTheory
open scoped Matrix

/-! ### 1. Longest run of consecutive zero coefficients `Z(p(X))` -/

section MaxZeroRun

variable {R : Type*} [Semiring R]

/-- A run of `s` consecutive zero coefficients of `p : R[X]` strictly between index `i₁` and
`p.natDegree`, namely `p.coeff m = 0` for all `i₁ < m ≤ i₁ + s` with `i₁ + s < p.natDegree`. -/
def IsZeroCoeffRun (p : R[X]) (i₁ s : ℕ) : Prop :=
  i₁ + s < p.natDegree ∧ ∀ m : ℕ, i₁ < m → m ≤ i₁ + s → p.coeff m = 0

/-- Defining equation for `IsZeroCoeffRun`. -/
theorem isZeroCoeffRun_def (p : R[X]) (i₁ s : ℕ) :
    IsZeroCoeffRun p i₁ s =
      (i₁ + s < p.natDegree ∧ ∀ m : ℕ, i₁ < m → m ≤ i₁ + s → p.coeff m = 0) :=
  rfl

/-- Equivalence characterization of `IsZeroCoeffRun`. -/
@[simp, grind =]
theorem isZeroCoeffRun_iff {p : R[X]} {i₁ s : ℕ} :
    IsZeroCoeffRun p i₁ s ↔
      i₁ + s < p.natDegree ∧ ∀ m : ℕ, i₁ < m → m ≤ i₁ + s → p.coeff m = 0 :=
  Iff.rfl

/-- Every polynomial of positive `natDegree` admits the empty zero run `(i₁ = 0, s = 0)`. -/
theorem isZeroCoeffRun_zero {p : R[X]} (hp : 0 < p.natDegree) : IsZeroCoeffRun p 0 0 :=
  ⟨hp, fun _ hm hle ↦ (by omega : False).elim⟩

/-- Any shorter run inside a zero-coefficient run is again a zero-coefficient run. -/
theorem IsZeroCoeffRun.mono {p : R[X]} {i₁ s s' : ℕ} (h : IsZeroCoeffRun p i₁ s)
    (hs : s' ≤ s) : IsZeroCoeffRun p i₁ s' :=
  ⟨by have := h.1; omega, fun m hm hle ↦ h.2 m hm (by omega)⟩

/-- The length of any zero-coefficient run of `p` is strictly smaller than `p.natDegree`. -/
theorem IsZeroCoeffRun.lt_natDegree {p : R[X]} {i₁ s : ℕ} (h : IsZeroCoeffRun p i₁ s) :
    s < p.natDegree := by
  have := h.1
  omega

/-- The length of the longest run of consecutive zero coefficients strictly below `p.natDegree`.
Defaults to `0` when `p.natDegree = 0` or no interior coefficient vanishes. -/
noncomputable def maxZeroRun (p : R[X]) : ℕ :=
  sSup {s : ℕ | ∃ i₁ : ℕ, IsZeroCoeffRun p i₁ s}

/-- Defining equation for `maxZeroRun`. -/
theorem maxZeroRun_def (p : R[X]) :
    maxZeroRun p = sSup {s : ℕ | ∃ i₁ : ℕ, IsZeroCoeffRun p i₁ s} :=
  rfl

/-- The set of zero-coefficient run lengths of `p` is bounded above by `p.natDegree - 1`. -/
theorem bddAbove_isZeroCoeffRun (p : R[X]) :
    BddAbove {s : ℕ | ∃ i₁ : ℕ, IsZeroCoeffRun p i₁ s} :=
  ⟨p.natDegree - 1, fun _ ⟨_, h⟩ ↦ Nat.le_sub_one_of_lt h.lt_natDegree⟩

/-- When `p.natDegree = 0`, `maxZeroRun p = 0`. -/
theorem maxZeroRun_eq_zero_of_natDegree_eq_zero {p : R[X]} (hp : p.natDegree = 0) :
    maxZeroRun p = 0 := by
  have hempty : {s : ℕ | ∃ i₁ : ℕ, IsZeroCoeffRun p i₁ s} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i₁ h
    have := h.1
    omega
  rw [maxZeroRun_def, hempty, csSup_empty]
  rfl

/-- Every valid zero-coefficient run length bounds `maxZeroRun p` from below. -/
theorem le_maxZeroRun_of_isZeroCoeffRun {p : R[X]} {i₁ s : ℕ} (h : IsZeroCoeffRun p i₁ s) :
    s ≤ maxZeroRun p :=
  le_csSup (bddAbove_isZeroCoeffRun p) ⟨i₁, h⟩

/-- When `0 < p.natDegree`, `maxZeroRun p` is attained by some starting index `i₁`. -/
theorem exists_isZeroCoeffRun_maxZeroRun {p : R[X]} (hp : 0 < p.natDegree) :
    ∃ i₁ : ℕ, IsZeroCoeffRun p i₁ (maxZeroRun p) := by
  have hne : ({s : ℕ | ∃ i₁ : ℕ, IsZeroCoeffRun p i₁ s}).Nonempty :=
    ⟨0, 0, isZeroCoeffRun_zero hp⟩
  exact Nat.sSup_mem hne (bddAbove_isZeroCoeffRun p)

/-- When `0 < p.natDegree`, `maxZeroRun p < p.natDegree`. -/
theorem maxZeroRun_lt_natDegree {p : R[X]} (hp : 0 < p.natDegree) :
    maxZeroRun p < p.natDegree := by
  obtain ⟨_, h⟩ := exists_isZeroCoeffRun_maxZeroRun hp
  exact h.lt_natDegree

/-- For `0 < p.natDegree`, `maxZeroRun p = 0` iff no interior coefficient `p.coeff m`
(`0 < m < p.natDegree`) vanishes. -/
theorem maxZeroRun_eq_zero_iff {p : R[X]} (hp : 0 < p.natDegree) :
    maxZeroRun p = 0 ↔ ∀ m : ℕ, 0 < m → m < p.natDegree → p.coeff m ≠ 0 := by
  constructor
  · intro h0 m hm0 hmlt hcoeff
    have hrun : IsZeroCoeffRun p (m - 1) 1 :=
      ⟨by omega, fun j hj hle ↦ by
        have hjm : j = m := by omega
        rw [hjm, hcoeff]⟩
    have hle := le_maxZeroRun_of_isZeroCoeffRun hrun
    omega
  · intro hnz
    obtain ⟨i₁, hrun⟩ := exists_isZeroCoeffRun_maxZeroRun hp
    by_contra hpos
    have h1 : 1 ≤ maxZeroRun p := Nat.pos_of_ne_zero hpos
    exact hnz (i₁ + 1) (Nat.succ_pos i₁) (by have := hrun.1; omega)
      (hrun.2 (i₁ + 1) (Nat.lt_succ_self i₁) (by omega))

/-- For `0 < p.natDegree`, `0 < maxZeroRun p` iff some interior coefficient `p.coeff m`
(`0 < m < p.natDegree`) vanishes. -/
theorem maxZeroRun_pos_iff {p : R[X]} (hp : 0 < p.natDegree) :
    0 < maxZeroRun p ↔ ∃ m : ℕ, 0 < m ∧ m < p.natDegree ∧ p.coeff m = 0 := by
  have h := not_congr (maxZeroRun_eq_zero_iff hp)
  push Not at h
  simpa only [Nat.pos_iff_ne_zero] using h

/-- Equivalence with the endpoint formulation `(i₂ - i₁) - 1 = s` over `0 ≤ i₁ < i₂ ≤ p.natDegree`:
when `0 < p.natDegree`, `s ≤ maxZeroRun p` iff there exist `i₁ < i₂ ≤ p.natDegree` with
`(i₂ - i₁) - 1 = s` such that `p.coeff m = 0` for all `i₁ < m < i₂`. -/
theorem le_maxZeroRun_iff_exists_Ioo {p : R[X]} (hp : 0 < p.natDegree) (s : ℕ) :
    s ≤ maxZeroRun p ↔
      ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ i₂ ≤ p.natDegree ∧ (i₂ - i₁) - 1 = s ∧
        ∀ m : ℕ, i₁ < m → m < i₂ → p.coeff m = 0 := by
  constructor
  · intro hs
    obtain ⟨i₁, hrun⟩ := exists_isZeroCoeffRun_maxZeroRun hp
    have hsub := hrun.mono hs
    refine ⟨i₁, i₁ + s + 1, by omega, by have := hsub.1; omega, by omega,
      fun m hm1 hm2 ↦ hsub.2 m hm1 (by omega)⟩
  · rintro ⟨i₁, i₂, hi12, hi2deg, hlen, hcoeff⟩
    refine le_maxZeroRun_of_isZeroCoeffRun (i₁ := i₁) ⟨by omega, fun m hm1 hm2 ↦ ?_⟩
    exact hcoeff m hm1 (by omega)

/-- Scaling by a nonzero field element preserves `IsZeroCoeffRun`. -/
theorem isZeroCoeffRun_C_mul_iff {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (p : F[X]) (i₁ s : ℕ) :
    IsZeroCoeffRun (C c * p) i₁ s ↔ IsZeroCoeffRun p i₁ s := by
  have hdeg : (C c * p).natDegree = p.natDegree := natDegree_C_mul hc
  simp only [isZeroCoeffRun_iff, hdeg, coeff_C_mul, mul_eq_zero, hc, false_or]

/-- Scaling by a nonzero field element preserves `maxZeroRun`. -/
@[simp]
theorem maxZeroRun_C_mul {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (p : F[X]) :
    maxZeroRun (C c * p) = maxZeroRun p := by
  simp only [maxZeroRun_def, isZeroCoeffRun_C_mul_iff hc]

end MaxZeroRun

/-! ### 2. Toeplitz parity-check matrix from the reciprocal polynomial -/

section ReciprocalParityCheckMatrix

section Semiring

variable {R : Type*} [Semiring R]

/-- The `(n - k) × n` Toeplitz parity-check matrix associated to a polynomial `h : R[X]` of degree
at most `k`, with `(r, c)` entry `h.coeff (c - r)` for `r ≤ c ≤ r + k` and `0` otherwise. -/
def cyclicReciprocalParityCheck (n k : ℕ) (h : R[X]) : Matrix (Fin (n - k)) (Fin n) R :=
  Matrix.of fun r c ↦ if r.1 ≤ c.1 ∧ c.1 ≤ r.1 + k then h.coeff (c.1 - r.1) else 0

/-- Defining equation for `cyclicReciprocalParityCheck`. -/
theorem cyclicReciprocalParityCheck_def (n k : ℕ) (h : R[X]) :
    cyclicReciprocalParityCheck n k h =
      Matrix.of fun r c ↦ if r.1 ≤ c.1 ∧ c.1 ≤ r.1 + k then h.coeff (c.1 - r.1) else 0 :=
  rfl

/-- Entry evaluation of `cyclicReciprocalParityCheck`. -/
@[simp, grind =]
theorem cyclicReciprocalParityCheck_apply (n k : ℕ) (h : R[X]) (r : Fin (n - k)) (c : Fin n) :
    cyclicReciprocalParityCheck n k h r c =
      if r.1 ≤ c.1 ∧ c.1 ≤ r.1 + k then h.coeff (c.1 - r.1) else 0 :=
  rfl

/-- Entries strictly below the main diagonal vanish in `cyclicReciprocalParityCheck`. -/
theorem cyclicReciprocalParityCheck_apply_of_lt {n k : ℕ} {h : R[X]}
    {r : Fin (n - k)} {c : Fin n} (hrc : c.1 < r.1) :
    cyclicReciprocalParityCheck n k h r c = 0 := by
  simp [Nat.not_le.mpr hrc]

/-- Entries strictly above the `k`-th superdiagonal vanish in `cyclicReciprocalParityCheck`. -/
theorem cyclicReciprocalParityCheck_apply_of_add_lt {n k : ℕ} {h : R[X]}
    {r : Fin (n - k)} {c : Fin n} (hrc : r.1 + k < c.1) :
    cyclicReciprocalParityCheck n k h r c = 0 := by
  simp [Nat.not_le.mpr hrc]

/-- Diagonal entries `r.1 = c.1` of `cyclicReciprocalParityCheck n k h` equal `h.coeff 0`. -/
theorem cyclicReciprocalParityCheck_apply_self {n k : ℕ} {h : R[X]}
    {r : Fin (n - k)} {c : Fin n} (hrc : r.1 = c.1) :
    cyclicReciprocalParityCheck n k h r c = h.coeff 0 := by
  simp [hrc]

/-- When `h.natDegree ≤ k`, `cyclicReciprocalParityCheck n k h r c` simplifies to
`if r.1 ≤ c.1 then h.coeff (c.1 - r.1) else 0`. -/
theorem cyclicReciprocalParityCheck_apply_of_natDegree_le {n k : ℕ} {h : R[X]}
    (hdeg : h.natDegree ≤ k) (r : Fin (n - k)) (c : Fin n) :
    cyclicReciprocalParityCheck n k h r c = if r.1 ≤ c.1 then h.coeff (c.1 - r.1) else 0 := by
  rw [cyclicReciprocalParityCheck_apply]
  by_cases hrc : r.1 ≤ c.1
  · by_cases hck : c.1 ≤ r.1 + k
    · simp [hrc, hck]
    · simp only [hrc, hck, and_false, ↓reduceIte]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · simp [hrc]

/-- When `h.natDegree ≤ k`, row `r` of `cyclicReciprocalParityCheck n k h` is
`TauCeti.polyToCodeword n (X ^ r.1 * h)`. -/
theorem row_cyclicReciprocalParityCheck {n k : ℕ} {h : R[X]} (hdeg : h.natDegree ≤ k)
    (r : Fin (n - k)) :
    (cyclicReciprocalParityCheck n k h).row r = TauCeti.polyToCodeword n (X ^ r.1 * h) := by
  ext c
  rw [Matrix.row_apply, cyclicReciprocalParityCheck_apply_of_natDegree_le hdeg,
    TauCeti.polyToCodeword_apply, Polynomial.coeff_X_pow_mul']

/-- When `h.natDegree ≤ k`, each row of `cyclicReciprocalParityCheck n k h` after row `0` is the
right cyclic shift `TauCeti.cyclicShift R n` of the row above it. -/
theorem cyclicShift_row_cyclicReciprocalParityCheck {n k : ℕ} {h : R[X]} (hdeg : h.natDegree ≤ k)
    {r : Fin (n - k)} (hr : r.1 + 1 < n - k) :
    TauCeti.cyclicShift R n ((cyclicReciprocalParityCheck n k h).row r) =
      (cyclicReciprocalParityCheck n k h).row ⟨r.1 + 1, hr⟩ := by
  have hnpos : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  ext c
  rw [TauCeti.cyclicShift_apply, Matrix.row_apply, Matrix.row_apply]
  have hsymm : ((TauCeti.cyclicShiftPerm n).symm c : ℕ) = (c.1 + (n - 1)) % n :=
    TauCeti.cyclicShiftPerm_symm_apply_val c
  rcases Nat.eq_zero_or_pos c.1 with hc0 | hcpos
  · have hprev_val : ((TauCeti.cyclicShiftPerm n).symm c : ℕ) = n - 1 := by
      rw [hsymm, hc0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hnpos Nat.one_pos)]
    have hgt : r.1 + k < ((TauCeti.cyclicShiftPerm n).symm c : ℕ) := by
      rw [hprev_val]
      omega
    rw [cyclicReciprocalParityCheck_apply_of_add_lt hgt,
      cyclicReciprocalParityCheck_apply_of_lt (by dsimp; omega)]
  · have hprev_val : ((TauCeti.cyclicShiftPerm n).symm c : ℕ) = c.1 - 1 := by
      rw [hsymm, show c.1 + (n - 1) = (c.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [cyclicReciprocalParityCheck_apply_of_natDegree_le hdeg,
      cyclicReciprocalParityCheck_apply_of_natDegree_le hdeg, hprev_val]
    dsimp only
    by_cases hle : r.1 + 1 ≤ c.1
    · have hle' : r.1 ≤ c.1 - 1 := by omega
      simp only [hle, hle', ↓reduceIte]
      congr 1
      omega
    · have hle' : ¬ r.1 ≤ c.1 - 1 := by omega
      simp only [hle, hle', ↓reduceIte]

end Semiring

section Field

variable {F : Type*} [Field F]

/-- Over a field `F`, if `h.coeff 0 ≠ 0`, the rows of `cyclicReciprocalParityCheck n k h` are
linearly independent over `F`. -/
theorem linearIndependent_row_cyclicReciprocalParityCheck {n k : ℕ} {h : F[X]}
    (hc0 : h.coeff 0 ≠ 0) :
    LinearIndependent F (cyclicReciprocalParityCheck n k h).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum r
  by_contra har
  let supp : Finset (Fin (n - k)) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hne : supp.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, har⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := supp.exists_min_image Fin.val hne
  have har₀ : a r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hcol : (Finset.univ.sum fun i ↦ a i • (cyclicReciprocalParityCheck n k h).row i)
      ⟨r₀.1, lt_of_lt_of_le r₀.2 (Nat.sub_le n k)⟩ = 0 := by
    rw [hsum, Pi.zero_apply]
  have hterm : ∀ i : Fin (n - k), i ≠ r₀ →
      a i * cyclicReciprocalParityCheck n k h i ⟨r₀.1, lt_of_lt_of_le r₀.2 (Nat.sub_le n k)⟩ =
        0 := by
    intro i hi
    by_cases hai : a i = 0
    · simp [hai]
    · have himem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
      have hle : r₀.1 ≤ i.1 := hr₀_min i himem
      have hlt : r₀.1 < i.1 := lt_of_le_of_ne hle fun hval ↦ hi (Fin.ext hval.symm)
      rw [cyclicReciprocalParityCheck_apply_of_lt hlt, mul_zero]
  rw [Finset.sum_apply, Finset.sum_eq_single r₀ (fun i _ hi ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using hterm i hi) (by simp)] at hcol
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
    cyclicReciprocalParityCheck_apply_self (r := r₀)
      (c := (⟨r₀.1, lt_of_lt_of_le r₀.2 (Nat.sub_le n k)⟩ : Fin n)) rfl,
    mul_eq_zero] at hcol
  exact hcol.elim har₀ hc0

private lemma natDegree_reverse_eq_of_mul_eq {n k : ℕ} [NeZero n] {f g : F[X]}
    (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k) :
    f.reverse.natDegree = k := by
  rw [TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩, hfdeg]

/-- When `f * g = X ^ n - 1` (`NeZero n`), the constant term of `f.reverse` is nonzero. -/
theorem coeff_zero_reverse_ne_zero_of_mul_eq {n : ℕ} [NeZero n] {f g : F[X]}
    (hfg : f * g = X ^ n - 1) :
    f.reverse.coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_reverse]
  exact Polynomial.leadingCoeff_ne_zero.mpr
    (TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩)

/-- When `f * g = X ^ n - 1` (`NeZero n`) and `f.natDegree = k`, the degree-`k` coefficient of
`f.reverse` is nonzero. -/
theorem coeff_natDegree_reverse_ne_zero_of_mul_eq {n k : ℕ} [NeZero n] {f g : F[X]}
    (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k) :
    f.reverse.coeff k ≠ 0 := by
  rw [← hfdeg, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]
  exact TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩

/-- The rows of `cyclicReciprocalParityCheck n k f.reverse` generate
`TauCeti.cyclicCodeOfGenPoly n f.reverse` whenever `f * g = X ^ n - 1` and `f.natDegree = k`. -/
theorem generatedBy_cyclicReciprocalParityCheck {n k : ℕ} [NeZero n] {f g : F[X]}
    (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k) :
    (cyclicReciprocalParityCheck n k f.reverse).generatedBy =
      TauCeti.cyclicCodeOfGenPoly n f.reverse := by
  have hf_dvd : f ∣ X ^ n - 1 := ⟨g, hfg.symm⟩
  have hfn : k ≤ n := hfdeg ▸ TauCeti.natDegree_le_of_dvd_X_pow_sub_one hf_dvd
  have hrev_deg : f.reverse.natDegree = k := natDegree_reverse_eq_of_mul_eq hfg hfdeg
  have hrev_dvd : f.reverse ∣ X ^ n - 1 := TauCeti.reverse_dvd_X_pow_sub_one hfg
  have hrev_ne : f.reverse ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hrev_dvd
  have hc0 : f.reverse.coeff 0 ≠ 0 := coeff_zero_reverse_ne_zero_of_mul_eq hfg
  have hle : (cyclicReciprocalParityCheck n k f.reverse).generatedBy ≤
      TauCeti.cyclicCodeOfGenPoly n f.reverse := by
    rw [Matrix.generatedBy_le_iff]
    intro r
    rw [row_cyclicReciprocalParityCheck (le_of_eq hrev_deg)]
    refine TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt ?_ (dvd_mul_left _ _)
    have hmul_ne : (X ^ r.1 * f.reverse : F[X]) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ X_ne_zero) hrev_ne
    rw [Polynomial.degree_eq_natDegree hmul_ne,
      Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hrev_ne, Polynomial.natDegree_X_pow,
      hrev_deg, Nat.cast_lt]
    have hr := r.2
    omega
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hli := linearIndependent_row_cyclicReciprocalParityCheck (n := n) (k := k) hc0
  rw [Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin,
    TauCeti.finrank_cyclicCodeOfGenPoly hrev_dvd, hrev_deg]

/-- `cyclicReciprocalParityCheck n k f.reverse` is a parity-check matrix for
`TauCeti.cyclicCodeOfGenPoly n g` whenever `f * g = X ^ n - 1` and `f.natDegree = k`. -/
theorem isParityCheckMatrix_cyclicReciprocalParityCheck {n k : ℕ} [NeZero n] {f g : F[X]}
    (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k) :
    (TauCeti.cyclicCodeOfGenPoly n g).IsParityCheckMatrix
      (cyclicReciprocalParityCheck n k f.reverse) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_eq_euclideanDual_generatedBy,
    generatedBy_cyclicReciprocalParityCheck hfg hfdeg,
    ← TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hfg,
    Submodule.euclideanDual_euclideanDual]

/-- The code checked by `cyclicReciprocalParityCheck n k f.reverse` is
`TauCeti.cyclicCodeOfGenPoly n g` whenever `f * g = X ^ n - 1` and `f.natDegree = k`. -/
theorem checkedBy_cyclicReciprocalParityCheck {n k : ℕ} [NeZero n] {f g : F[X]}
    (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k) :
    (cyclicReciprocalParityCheck n k f.reverse).checkedBy = TauCeti.cyclicCodeOfGenPoly n g :=
  (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp
    (isParityCheckMatrix_cyclicReciprocalParityCheck hfg hfdeg)

/-- Canonical monic generator polynomial `g ∣ X ^ n - 1` of an arbitrary cyclic linear code
`C : TauCeti.LinearCode F (Fin n)`. -/
noncomputable def cyclicCodeGenPoly {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) : F[X] :=
  ((InformationTheory.cyclicCodeGenPolyEquiv F n).symm ⟨C, hC⟩).1

/-- Explicit unfolding equation for `cyclicCodeGenPoly`. -/
theorem cyclicCodeGenPoly_def {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    cyclicCodeGenPoly hC = ((InformationTheory.cyclicCodeGenPolyEquiv F n).symm ⟨C, hC⟩).1 := rfl

theorem monic_cyclicCodeGenPoly {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    (cyclicCodeGenPoly hC).Monic :=
  ((InformationTheory.cyclicCodeGenPolyEquiv F n).symm ⟨C, hC⟩).2.1

theorem cyclicCodeGenPoly_dvd {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    cyclicCodeGenPoly hC ∣ X ^ n - 1 :=
  ((InformationTheory.cyclicCodeGenPolyEquiv F n).symm ⟨C, hC⟩).2.2

@[simp]
theorem cyclicCodeOfGenPoly_cyclicCodeGenPoly {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    TauCeti.cyclicCodeOfGenPoly n (cyclicCodeGenPoly hC) = C :=
  InformationTheory.cyclicCodeOfGenPoly_coe_cyclicCodeGenPolyEquiv_symm ⟨C, hC⟩

/-- Canonical check polynomial `(X ^ n - 1) / cyclicCodeGenPoly hC` of a cyclic code `C`. -/
noncomputable def cyclicCodeCheckPoly {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) : F[X] :=
  (X ^ n - 1) / cyclicCodeGenPoly hC

/-- Explicit unfolding equation for `cyclicCodeCheckPoly`. -/
theorem cyclicCodeCheckPoly_def {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    cyclicCodeCheckPoly hC = (X ^ n - 1) / cyclicCodeGenPoly hC := rfl

theorem cyclicCodeCheckPoly_mul_cyclicCodeGenPoly {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    cyclicCodeCheckPoly hC * cyclicCodeGenPoly hC = X ^ n - 1 := by
  rw [cyclicCodeCheckPoly_def, mul_comm]
  exact EuclideanDomain.mul_div_cancel'
    (TauCeti.ne_zero_of_dvd_X_pow_sub_one (cyclicCodeGenPoly_dvd hC))
    (cyclicCodeGenPoly_dvd hC)

theorem natDegree_cyclicCodeCheckPoly {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    (cyclicCodeCheckPoly hC).natDegree = Module.finrank F C := by
  have hg_dvd := cyclicCodeGenPoly_dvd hC
  have hf_ne : cyclicCodeCheckPoly hC ≠ 0 :=
    TauCeti.ne_zero_of_dvd_X_pow_sub_one
      ⟨cyclicCodeGenPoly hC, (cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC).symm⟩
  have hg_ne : cyclicCodeGenPoly hC ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd
  have hsum : (cyclicCodeCheckPoly hC).natDegree + (cyclicCodeGenPoly hC).natDegree = n := by
    rw [← Polynomial.natDegree_mul hf_ne hg_ne, cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC,
      ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hdim : Module.finrank F C = n - (cyclicCodeGenPoly hC).natDegree := by
    conv_lhs => rw [← cyclicCodeOfGenPoly_cyclicCodeGenPoly hC]
    exact TauCeti.finrank_cyclicCodeOfGenPoly hg_dvd
  have hgn : (cyclicCodeGenPoly hC).natDegree ≤ n :=
    TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg_dvd
  omega

/-- Canonical reciprocal polynomial `(cyclicCodeCheckPoly hC).reverse` of a cyclic code `C`. -/
noncomputable def cyclicCodeReciprocalPoly {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) : F[X] :=
  (cyclicCodeCheckPoly hC).reverse

/-- Explicit unfolding equation for `cyclicCodeReciprocalPoly`. -/
theorem cyclicCodeReciprocalPoly_def {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    cyclicCodeReciprocalPoly hC = (cyclicCodeCheckPoly hC).reverse := rfl

/-- `cyclicReciprocalParityCheck n (Module.finrank F C) (cyclicCodeReciprocalPoly hC)` is a
parity-check matrix for any cyclic linear code `C : TauCeti.LinearCode F (Fin n)`
(`extended_v1.tex`, Eq. `\label{eq:pcm}`, lines 291–301). -/
theorem isParityCheckMatrix_cyclicReciprocalParityCheck_of_isCyclicCode {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    C.IsParityCheckMatrix
      (cyclicReciprocalParityCheck n (Module.finrank F C) (cyclicCodeReciprocalPoly hC)) := by
  conv_lhs => rw [← cyclicCodeOfGenPoly_cyclicCodeGenPoly hC]
  exact isParityCheckMatrix_cyclicReciprocalParityCheck
    (cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC) (natDegree_cyclicCodeCheckPoly hC)

/-- Scalar invariance of `maxZeroRun` across any factorization `f * g = X ^ n - 1` generating the
same cyclic code `C`. -/
theorem maxZeroRun_reverse_eq_cyclicCodeReciprocalPoly {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) {f g : F[X]}
    (hfg : f * g = X ^ n - 1) (hCg : TauCeti.cyclicCodeOfGenPoly n g = C) :
    maxZeroRun f.reverse = maxZeroRun (cyclicCodeReciprocalPoly hC) := by
  have hg_dvd : g ∣ X ^ n - 1 := ⟨f, by rw [← hfg, mul_comm]⟩
  have hg_ne : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  let u : Fˣ := Units.mk0 g.leadingCoeff hlc
  let g₀ : F[X] := Polynomial.C (u⁻¹ : Fˣ).1 * g
  have hg₀_m : g₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hlc]
  have hg₀_dvd : g₀ ∣ X ^ n - 1 := by
    refine ⟨Polynomial.C (u : Fˣ).1 * f, ?_⟩
    calc X ^ n - 1 = (Polynomial.C ((u⁻¹ : Fˣ).1 * (u : Fˣ).1)) * (f * g) := by simp [hfg]
      _ = g₀ * (Polynomial.C (u : Fˣ).1 * f) := by
          dsimp only [g₀]; rw [map_mul]; ring
  have hCg₀ : TauCeti.cyclicCodeOfGenPoly n g₀ = C := by
    simpa [g₀, Units.val_inv_eq_inv_val] using
      (TauCeti.cyclicCodeOfGenPoly_C_mul_unit n u⁻¹ g).trans hCg
  have hg_eq : g₀ = cyclicCodeGenPoly hC :=
    (InformationTheory.cyclicCodeOfGenPoly_eq_iff_eq_of_monic_dvd hg₀_m hg₀_dvd
      (monic_cyclicCodeGenPoly hC) (cyclicCodeGenPoly_dvd hC)).mp
      (hCg₀.trans (cyclicCodeOfGenPoly_cyclicCodeGenPoly hC).symm)
  have hf_eq : f * g = (Polynomial.C (u⁻¹ : Fˣ).1 * cyclicCodeCheckPoly hC) * g := by
    calc f * g = X ^ n - 1 := hfg
      _ = cyclicCodeCheckPoly hC * cyclicCodeGenPoly hC :=
          (cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC).symm
      _ = cyclicCodeCheckPoly hC * (Polynomial.C (u⁻¹ : Fˣ).1 * g) := by rw [← hg_eq]
      _ = (Polynomial.C (u⁻¹ : Fˣ).1 * cyclicCodeCheckPoly hC) * g := by ring
  have hf_rel : f = Polynomial.C (u⁻¹ : Fˣ).1 * cyclicCodeCheckPoly hC :=
    mul_right_cancel₀ hg_ne hf_eq
  have hrev_rel : f.reverse = Polynomial.C (u⁻¹ : Fˣ).1 * cyclicCodeReciprocalPoly hC := by
    rw [hf_rel, Polynomial.reverse_mul_of_domain, Polynomial.reverse_C]
    rfl
  rw [hrev_rel, maxZeroRun_C_mul (Units.ne_zero u⁻¹)]

end Field

end ReciprocalParityCheckMatrix

/-! ### 3. Prefix-column spans and zero sub-column characterization -/

section SubColumnEngine

variable {F : Type*} [Field F]

/-- When `h.coeff 0 ≠ 0` and `m ≤ n - k`, the first `m` columns of
`cyclicReciprocalParityCheck n k h` are linearly independent over `F`. -/
theorem linearIndepOn_col_cyclicReciprocalParityCheck_lt {n k m : ℕ} {h : F[X]}
    (hc0 : h.coeff 0 ≠ 0) (hm : m ≤ n - k) :
    LinearIndepOn F (cyclicReciprocalParityCheck n k h).col {c : Fin n | c.1 < m} := by
  classical
  rw [linearIndepOn_iff']
  intro t a ht hsum c hct
  by_contra hac
  let supp : Finset (Fin n) := t.filter fun x ↦ a x ≠ 0
  have hne : supp.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hct, hac⟩⟩
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ := supp.exists_max_image Fin.val hne
  have hac₀ : a c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
  have hc₀_lt_m : c₀.1 < m := ht (Finset.mem_filter.mp hc₀_mem).1
  let r₀ : Fin (n - k) := ⟨c₀.1, lt_of_lt_of_le hc₀_lt_m hm⟩
  have heval : (∑ x ∈ t, a x • (cyclicReciprocalParityCheck n k h).col x) r₀ = 0 := by
    rw [hsum, Pi.zero_apply]
  have hterm : ∀ x ∈ t, x ≠ c₀ →
      a x * cyclicReciprocalParityCheck n k h r₀ x = 0 := by
    intro x hxt hxne
    by_cases hax : a x = 0
    · simp [hax]
    · have hxmem : x ∈ supp := Finset.mem_filter.mpr ⟨hxt, hax⟩
      have hle : x.1 ≤ c₀.1 := hc₀_max x hxmem
      have hlt : x.1 < c₀.1 := lt_of_le_of_ne hle fun hval ↦ hxne (Fin.ext hval)
      rw [cyclicReciprocalParityCheck_apply_of_lt hlt, mul_zero]
  rw [Finset.sum_apply, Finset.sum_eq_single c₀ (fun x hxt hxne ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using hterm x hxt hxne)
    (fun hnot ↦ absurd (Finset.mem_filter.mp hc₀_mem).1 hnot)] at heval
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
    cyclicReciprocalParityCheck_apply_self (r := r₀) (c := c₀) rfl, mul_eq_zero] at heval
  exact heval.elim hac₀ hc0

/-- When `h.coeff 0 ≠ 0` and `m ≤ n - k`, the span of the first `m` columns of
`cyclicReciprocalParityCheck n k h` consists precisely of the vectors vanishing on all rows
`r ≥ m`. -/
theorem mem_span_col_cyclicReciprocalParityCheck_lt_iff {n k m : ℕ} {h : F[X]}
    (hc0 : h.coeff 0 ≠ 0) (hm : m ≤ n - k) (v : Fin (n - k) → F) :
    v ∈ Submodule.span F ((cyclicReciprocalParityCheck n k h).col '' {c : Fin n | c.1 < m}) ↔
      ∀ r : Fin (n - k), m ≤ r.1 → v r = 0 := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨c, hc, rfl⟩ r hr
      exact cyclicReciprocalParityCheck_apply_of_lt (lt_of_lt_of_le hc hr)
    · intro _ _
      rfl
    · intro u w _ _ hu hw r hr
      rw [Pi.add_apply, hu r hr, hw r hr, add_zero]
    · intro a w _ hw r hr
      rw [Pi.smul_apply, hw r hr, smul_zero]
  · induction m generalizing v with
    | zero =>
      intro hv
      have hv0 : v = 0 := funext fun r ↦ hv r (Nat.zero_le r.1)
      rw [hv0]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro hv
      let r_m : Fin (n - k) := ⟨m, hm⟩
      let c_m : Fin n := ⟨m, lt_of_lt_of_le hm (Nat.sub_le n k)⟩
      let a : F := v r_m / h.coeff 0
      let v' : Fin (n - k) → F := v - a • (cyclicReciprocalParityCheck n k h).col c_m
      have hv'_zero : ∀ r : Fin (n - k), m ≤ r.1 → v' r = 0 := by
        intro r hr
        rcases eq_or_lt_of_le hr with hreq | hrlt
        · have hr_eq : r = r_m := Fin.ext hreq.symm
          rw [hr_eq]
          simp only [v', a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
            cyclicReciprocalParityCheck_apply_self (r := r_m) (c := c_m) rfl,
            div_mul_cancel₀ _ hc0, sub_self]
        · have hcm_lt : c_m.1 < r.1 := hrlt
          simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
            hv r hrlt, cyclicReciprocalParityCheck_apply_of_lt hcm_lt, mul_zero, sub_zero]
      have hv'_span_m :
          v' ∈ Submodule.span F
            ((cyclicReciprocalParityCheck n k h).col '' {c : Fin n | c.1 < m}) :=
        ih (Nat.le_of_succ_le hm) v' hv'_zero
      have hv'_span :
          v' ∈ Submodule.span F
            ((cyclicReciprocalParityCheck n k h).col '' {c : Fin n | c.1 < m + 1}) :=
        Submodule.span_mono
          (Set.image_mono fun _ hc ↦ lt_trans hc (Nat.lt_succ_self m)) hv'_span_m
      have hcol_span :
          (cyclicReciprocalParityCheck n k h).col c_m ∈ Submodule.span F
            ((cyclicReciprocalParityCheck n k h).col '' {c : Fin n | c.1 < m + 1}) :=
        Submodule.subset_span ⟨c_m, Nat.lt_succ_self m, rfl⟩
      have hv_eq : v = v' + a • (cyclicReciprocalParityCheck n k h).col c_m := by
        simp [v']
      rw [hv_eq]
      exact Submodule.add_mem _ hv'_span (Submodule.smul_mem _ a hcol_span)

/-- Exact characterization of when `cyclicReciprocalParityCheck n k h` has a column `j ≥ n - k`
whose entries in rows `i, i + 1, ..., n - k - 1` all vanish: this holds iff
`(n - k) - i ≤ maxZeroRun h`. -/
theorem exists_col_ge_zero_suffix_iff_le_maxZeroRun {n k i : ℕ} [NeZero n] {h : F[X]}
    (hk0 : 0 < k) (hdeg : h.natDegree = k) (hck : h.coeff k ≠ 0)
    (hi : i ≤ n - k) :
    (∃ j : Fin n, n - k ≤ j.1 ∧
        ∀ r : Fin (n - k), i ≤ r.1 → cyclicReciprocalParityCheck n k h r j = 0) ↔
      (n - k) - i ≤ maxZeroRun h := by
  constructor
  · rintro ⟨j, hjnk, hzero⟩
    rcases eq_or_lt_of_le hi with rfl | hilt
    · simp
    · have hlt_k : j.1 - i < k := by
        by_contra hge
        have hge' : k ≤ j.1 - i := Nat.le_of_not_lt hge
        have hr_lt : j.1 - k < n - k := by have := j.2; omega
        have hi_le_r : i ≤ j.1 - k := by omega
        have hval := hzero ⟨j.1 - k, hr_lt⟩ hi_le_r
        have hr_le_j : j.1 - k ≤ j.1 := Nat.sub_le j.1 k
        have hj_eq : j.1 = (j.1 - k) + k := by omega
        rw [cyclicReciprocalParityCheck_apply] at hval
        simp only [hr_le_j, le_of_eq hj_eq, and_self, ↓reduceIte] at hval
        have : j.1 - (j.1 - k) = k := by omega
        rw [this] at hval
        exact hck hval
      refine le_maxZeroRun_of_isZeroCoeffRun (i₁ := j.1 - (n - k))
        ⟨by rw [hdeg]; omega, fun m hm1 hm2 ↦ ?_⟩
      have hr_lt : j.1 - m < n - k := by omega
      have hi_le_r : i ≤ j.1 - m := by omega
      have hval := hzero ⟨j.1 - m, hr_lt⟩ hi_le_r
      have hr_le_j : j.1 - m ≤ j.1 := Nat.sub_le j.1 m
      have hj_le_rk : j.1 ≤ (j.1 - m) + k := by omega
      rw [cyclicReciprocalParityCheck_apply] at hval
      simp only [hr_le_j, hj_le_rk, and_self, ↓reduceIte] at hval
      have : j.1 - (j.1 - m) = m := by omega
      rwa [this] at hval
  · intro hsle
    rcases eq_or_lt_of_le hi with rfl | hilt
    · have hlt : n - k < n := Nat.sub_lt (NeZero.pos n) hk0
      exact ⟨⟨n - k, hlt⟩, le_rfl, fun r hr ↦ absurd hr (not_le_of_gt r.2)⟩
    · have hdeg_pos : 0 < h.natDegree := hdeg ▸ hk0
      obtain ⟨i₁, hrun⟩ := exists_isZeroCoeffRun_maxZeroRun hdeg_pos
      have hsub := hrun.mono hsle
      have hj_lt : (n - k) + i₁ < n := by
        have := hsub.1
        rw [hdeg] at this
        omega
      refine ⟨⟨(n - k) + i₁, hj_lt⟩, Nat.le_add_right (n - k) i₁, fun r hr ↦ ?_⟩
      have hr_le_j : r.1 ≤ (n - k) + i₁ := by have := r.2; omega
      have hj_le_rk : (n - k) + i₁ ≤ r.1 + k := by
        have := hsub.1
        rw [hdeg] at this
        omega
      rw [cyclicReciprocalParityCheck_apply]
      simp only [hr_le_j, hj_le_rk, and_self, ↓reduceIte]
      exact hsub.2 ((n - k) + i₁ - r.1) (by have := r.2; omega) (by omega)

/-- Exact characterization of when `cyclicReciprocalParityCheck n k h` has a column `j ≥ i`
whose entries in rows `i, i + 1, ..., n - k - 1` all vanish: this holds iff
`(n - k) - i ≤ maxZeroRun h`. -/
theorem exists_col_zero_suffix_iff_le_maxZeroRun {n k i : ℕ} [NeZero n] {h : F[X]}
    (hk0 : 0 < k) (hdeg : h.natDegree = k) (hc0 : h.coeff 0 ≠ 0) (hck : h.coeff k ≠ 0)
    (hi : i ≤ n - k) :
    (∃ j : Fin n, i ≤ j.1 ∧
        ∀ r : Fin (n - k), i ≤ r.1 → cyclicReciprocalParityCheck n k h r j = 0) ↔
      (n - k) - i ≤ maxZeroRun h := by
  constructor
  · rintro ⟨j, hij, hzero⟩
    have hjnk : n - k ≤ j.1 := by
      by_contra hlt
      have hj_lt : j.1 < n - k := Nat.lt_of_not_ge hlt
      have hval := hzero ⟨j.1, hj_lt⟩ hij
      rw [cyclicReciprocalParityCheck_apply_self (r := ⟨j.1, hj_lt⟩) (c := j) rfl] at hval
      exact hc0 hval
    exact (exists_col_ge_zero_suffix_iff_le_maxZeroRun hk0 hdeg hck hi).mp ⟨j, hjnk, hzero⟩
  · intro hsle
    obtain ⟨j, hjnk, hzero⟩ :=
      (exists_col_ge_zero_suffix_iff_le_maxZeroRun hk0 hdeg hck hi).mpr hsle
    exact ⟨j, hi.trans hjnk, hzero⟩

private lemma cyclicShiftPerm_pow_apply_val {n m : ℕ} [NeZero n] (x : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ m) x : ℕ) = (x.1 + m) % n := by
  induction m with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
    exact (Nat.mod_eq_of_lt x.2).symm
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShift_single_one {n : ℕ} (a : Fin n) :
    TauCeti.cyclicShift F n (Pi.single a (1 : F)) =
      Pi.single (TauCeti.cyclicShiftPerm n a) (1 : F) := by
  ext c
  rw [TauCeti.cyclicShift_apply, Pi.single_apply, Pi.single_apply]
  have heq : (TauCeti.cyclicShiftPerm n).symm c = a ↔ c = TauCeti.cyclicShiftPerm n a :=
    (TauCeti.cyclicShiftPerm n).symm_apply_eq
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · rfl

private lemma eq_top_of_single_mem_of_isCyclicCode {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) {j : Fin n}
    (hj : Pi.single j (1 : F) ∈ C) :
    C = ⊤ := by
  have hshift : ∀ d : ℕ,
      Pi.single (((TauCeti.cyclicShiftPerm n) ^ d) j) (1 : F) ∈ C := by
    intro d
    induction d with
    | zero => simpa using hj
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← cyclicShift_single_one]
      exact hC _ ih
  have hall : ∀ c : Fin n, Pi.single c (1 : F) ∈ C := by
    intro c
    let d : ℕ := c.1 + (n - j.1)
    have hidx : ((TauCeti.cyclicShiftPerm n) ^ d) j = c := by
      refine Fin.ext ?_
      rw [cyclicShiftPerm_pow_apply_val]
      have hjlt : j.1 < n := j.2
      rw [show j.1 + (c.1 + (n - j.1)) = c.1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt c.2]
    exact hidx ▸ hshift d
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ c : Fin n, v c • Pi.single c (1 : F) := by
    ext i
    simp [Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem C fun c _ ↦ C.smul_mem (v c) (hall c)

private lemma col_ne_zero_cyclicReciprocalParityCheck {n k : ℕ} [NeZero n]
    (hkn : k < n) {f g : F[X]} (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k)
    (j : Fin n) :
    (cyclicReciprocalParityCheck n k f.reverse).col j ≠ 0 := by
  intro hcol
  let C := TauCeti.cyclicCodeOfGenPoly n g
  have hH : C.IsParityCheckMatrix (cyclicReciprocalParityCheck n k f.reverse) :=
    isParityCheckMatrix_cyclicReciprocalParityCheck hfg hfdeg
  have hmem : Pi.single j (1 : F) ∈ C := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH]
    ext r
    rw [Matrix.mulVec, dotProduct]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact congrFun hcol r
  have hC : TauCeti.IsCyclicCode C :=
    TauCeti.isCyclicCode_cyclicCodeOfGenPoly ⟨f, by rw [← hfg, mul_comm]⟩
  have htop : C = ⊤ := eq_top_of_single_mem_of_isCyclicCode hC hmem
  have hdim : Module.finrank F C = k := by
    have hg_dvd : g ∣ X ^ n - 1 := ⟨f, by rw [← hfg, mul_comm]⟩
    have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩
    have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd
    have hsum : f.natDegree + g.natDegree = n := by
      rw [← Polynomial.natDegree_mul hf0 hg0, hfg, ← Polynomial.C_1,
        Polynomial.natDegree_X_pow_sub_C]
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg_dvd]
    omega
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega

/-- For every proper nonzero cyclic code `TauCeti.cyclicCodeOfGenPoly n g` (`0 < k < n`,
`f * g = X ^ n - 1`, `f.natDegree = k`), the longest zero run of its reciprocal polynomial
satisfies `maxZeroRun f.reverse < n - k`. -/
theorem maxZeroRun_reverse_lt_sub {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n)
    {f g : F[X]} (hfg : f * g = X ^ n - 1) (hfdeg : f.natDegree = k) :
    maxZeroRun f.reverse < n - k := by
  by_contra hge
  have hle : (n - k) - 0 ≤ maxZeroRun f.reverse := by
    simpa only [Nat.sub_zero] using Nat.le_of_not_lt hge
  have hdeg : f.reverse.natDegree = k := natDegree_reverse_eq_of_mul_eq hfg hfdeg
  have hc0 : f.reverse.coeff 0 ≠ 0 := coeff_zero_reverse_ne_zero_of_mul_eq hfg
  have hck : f.reverse.coeff k ≠ 0 := coeff_natDegree_reverse_ne_zero_of_mul_eq hfg hfdeg
  obtain ⟨j, _, hj⟩ :=
    (exists_col_zero_suffix_iff_le_maxZeroRun hk0 hdeg hc0 hck (Nat.zero_le _)).mpr hle
  have hcol0 : (cyclicReciprocalParityCheck n k f.reverse).col j = 0 := by
    ext r
    exact hj r (Nat.zero_le r.1)
  exact col_ne_zero_cyclicReciprocalParityCheck hkn hfg hfdeg j hcol0

/-- For an arbitrary proper nonzero cyclic code `C : TauCeti.LinearCode F (Fin n)` (`0 < k < n`),
`maxZeroRun (cyclicCodeReciprocalPoly hC) < n - Module.finrank F C`. -/
theorem maxZeroRun_cyclicCodeReciprocalPoly_lt_sub {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C)
    (hk0 : 0 < Module.finrank F C) (hkn : Module.finrank F C < n) :
    maxZeroRun (cyclicCodeReciprocalPoly hC) < n - Module.finrank F C :=
  maxZeroRun_reverse_lt_sub hk0 hkn (cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC)
    (natDegree_cyclicCodeCheckPoly hC)

/-- Every proper nonzero cyclic code `TauCeti.cyclicCodeOfGenPoly n g` (`0 < k < n`) has minimum
Hamming distance at least `2`. -/
theorem two_le_hammingMinDist_cyclicCode [DecidableEq F] {n k : ℕ} [NeZero n]
    (hk0 : 0 < k) (hkn : k < n) {f g : F[X]} (hfg : f * g = X ^ n - 1)
    (hfdeg : f.natDegree = k) :
    2 ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  let C := TauCeti.cyclicCodeOfGenPoly n g
  change 2 ≤ (C : Set (Fin n → F)).hammingMinDist
  have hC_ne : C ≠ ⊥ := by
    have hg_dvd : g ∣ X ^ n - 1 := ⟨f, by rw [← hfg, mul_comm]⟩
    have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩
    have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd
    have hsum : f.natDegree + g.natDegree = n := by
      rw [← Polynomial.natDegree_mul hf0 hg0, hfg, ← Polynomial.C_1,
        Polynomial.natDegree_X_pow_sub_C]
    intro hbot
    have hdim : Module.finrank F C = n - g.natDegree :=
      TauCeti.finrank_cyclicCodeOfGenPoly hg_dvd
    rw [hbot, finrank_bot] at hdim
    omega
  have hH : C.IsParityCheckMatrix (cyclicReciprocalParityCheck n k f.reverse) :=
    isParityCheckMatrix_cyclicReciprocalParityCheck hfg hfdeg
  rw [TauCeti.LinearCode.two_le_hammingMinDist_iff_col_ne_zero hC_ne hH]
  exact col_ne_zero_cyclicReciprocalParityCheck hkn hfg hfdeg

/-- Every arbitrary proper nonzero cyclic code `C` (`0 < Module.finrank F C < n`) has minimum
Hamming distance at least `2`. -/
theorem two_le_hammingMinDist_of_isCyclicCode [DecidableEq F] {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C)
    (hk0 : 0 < Module.finrank F C) (hkn : Module.finrank F C < n) :
    2 ≤ (C : Set (Fin n → F)).hammingMinDist := by
  conv_rhs => rw [← cyclicCodeOfGenPoly_cyclicCodeGenPoly hC]
  exact two_le_hammingMinDist_cyclicCode hk0 hkn
    (cyclicCodeCheckPoly_mul_cyclicCodeGenPoly hC) (natDegree_cyclicCodeCheckPoly hC)

end SubColumnEngine

end Papers.arxiv_2405_06621
