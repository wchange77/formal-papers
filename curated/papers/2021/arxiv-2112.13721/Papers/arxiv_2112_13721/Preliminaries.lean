module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ScaledCayley
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebraic Preliminaries for Variational Isospectral SDIRK Integrators (`arXiv:2112.13721`)

Formalization of the algebraic foundations of Section 2
(`preliminaries.tex`) and ordered stage products used throughout
Sections 3--4 and Appendix A:

1. **Ordered stage group products**: `stageProd` and `stageProdRev` representing
   $\prod_{i=1}^s A_i$ and $\prod_{i=s}^1 A_i$, their inductive step formulas, conjugate-transpose
   reversal, invertibility, inverse-product identities, and closure in `Matrix.quadraticSubgroup`.
2. **Matrix similarity & isospectral invariants**: `IsSimilarTo` equivalence relation,
   unit-conjugation invariance of `charpoly`, `det`, `trace`, Casimir trace powers
   $\mathrm{tr}(B^k)$, eigenvalues, and `spectrum`.
3. **Skew-Hermitian Cayley invertibility & differential adjoint identity**: invertibility of
   $1 \pm r A$ for skew-Hermitian $A$ ($A^\dagger = -A$) over $\mathbb{R}$ or $\mathbb{C}$,
   and adjoint identities $\mathrm{dcay}_\xi = \mathrm{Ad}_{\mathrm{cay}(\xi)} \circ
   \mathrm{dcay}_{-\xi}$ and $\mathrm{dcay}_\xi^{-1} \circ \mathrm{Ad}_{\mathrm{cay}(\xi)} =
   \mathrm{dcay}_{-\xi}^{-1}$.

## Main declarations

* **Ordered stage products**: `stageProd`, `stageProdRev`, `stageProd_def`, `stageProdRev_def`,
  `stageProd_zero`, `stageProdRev_zero`, `stageProd_one`, `stageProdRev_one`, `stageProd_succ`,
  `stageProd_castSucc`, `stageProdRev_succ`, `stageProdRev_castSucc`,
  `stageProd_conjTranspose`, `stageProdRev_conjTranspose`, `isUnit_stageProd`,
  `isUnit_stageProdRev`, `isUnit_stageProd_iff`, `isUnit_stageProdRev_iff`,
  `stageProdRev_mul_stageProd_inv`, `stageProd_inv_mul_stageProdRev`,
  `stageProdRev_inv_eq_stageProd_inv`, `stageProd_inv_eq_stageProdRev_inv`,
  `stageProd_mem_quadraticSubgroup`, `stageProdRev_mem_quadraticSubgroup`.
* **Matrix similarity & invariants**: `IsSimilarTo`, `isSimilarTo_def`, `isSimilarTo_iff`,
  `isSimilarTo_refl`, `isSimilarTo_symm`, `isSimilarTo_trans`, `charpoly_conj_of_isUnit`,
  `det_conj_of_isUnit`, `trace_conj_of_isUnit`, `pow_conj_of_isUnit`,
  `trace_pow_conj_of_isUnit`, `spectrum_conj_of_isUnit`,
  `hasEigenvalue_toLin'_conj_of_isUnit`, `spectrum_toLin'_conj_of_isUnit`,
  `IsSimilarTo.charpoly_eq`, `IsSimilarTo.det_eq`, `IsSimilarTo.trace_eq`,
  `IsSimilarTo.trace_pow_eq`, `IsSimilarTo.spectrum_eq`, `IsSimilarTo.spectrum_toLin'_eq`,
  `IsSimilarTo.hasEigenvalue_toLin'_iff`.
* **Skew-Hermitian Cayley & adjoint identities**:
  `isUnit_one_add_real_smul_of_skewHermitian`, `isUnit_one_sub_real_smul_of_skewHermitian`,
  `scaledCayley_mem_quadraticSubgroup_one_of_skewHermitian`,
  `isUnit_one_add_real_smul_of_mem_so`, `isUnit_one_sub_real_smul_of_mem_so`,
  `scaledCayley_mem_quadraticSubgroup_one_of_mem_so`,
  `scaledCayley_mem_orthogonalGroup_of_mem_so`,
  `scaledCayley_mem_specialOrthogonalGroup_of_mem_so`,
  `isUnit_one_add_real_smul_of_mem_u`, `isUnit_one_sub_real_smul_of_mem_u`,
  `scaledCayley_mem_quadraticSubgroup_one_of_mem_u`,
  `scaledCayley_mem_unitaryGroup_of_mem_u`, `dScaledCayley_eq_conj_neg`,
  `dScaledCayleyInv_conj_neg`.

## Source correspondence

* `preliminaries.tex`:
  - Line 22: `dScaledCayley_eq_conj_neg`, `dScaledCayleyInv_conj_neg`.
  - Lines 29--46: `isUnit_one_add_real_smul_of_skewHermitian`,
    `isUnit_one_sub_real_smul_of_skewHermitian`,
    `scaledCayley_mem_quadraticSubgroup_one_of_skewHermitian`,
    `scaledCayley_mem_orthogonalGroup_of_mem_so`,
    `scaledCayley_mem_unitaryGroup_of_mem_u`.
  - Lines 78--79 (`rk_cayley.tex:143`, `numerics.tex:137`): `IsSimilarTo`,
    `charpoly_conj_of_isUnit`, `trace_pow_conj_of_isUnit`, `spectrum_toLin'_conj_of_isUnit`,
    `hasEigenvalue_toLin'_conj_of_isUnit`.
* `rk_cayley.tex` (lines 96, 101, 108) &
  `variational.tex` (line 45):
  `stageProd`, `stageProdRev`, `stageProdRev_mul_stageProd_inv`,
  `stageProd_mem_quadraticSubgroup`.

## Formalization notes

* `preliminaries.tex:22`: prints $\mathrm{d}\tau_\xi = \mathrm{Ad}_{\tau(\xi)} \circ
  \mathrm{d}\tau^{-1}_{-\xi}$, erroneously placing an inverse on $\mathrm{d}\tau_{-\xi}$; the
  true identity is $\mathrm{d}\tau_\xi = \mathrm{Ad}_{\tau(\xi)} \circ \mathrm{d}\tau_{-\xi}$
  (`dScaledCayley_eq_conj_neg`).
* `preliminaries.tex:31`: prints $J^\dagger g J = g$ instead of $g^\dagger J g = J$ (cf. the
  tangent condition $J\xi + \xi^\dagger J = 0$ at `preliminaries.tex:33`).
-/

public section

namespace Papers.arxiv_2112_13721

open Matrix

/-! ### Ordered Stage Group Products -/

section StageProd

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Forward ordered stage product `∏_{i=0}^{s-1} A_i = A_0 * A_1 * ... * A_{s-1}`. -/
def stageProd {s : ℕ} (A : Fin s → Matrix n n R) : Matrix n n R :=
  (List.ofFn A).prod

/-- Reversed ordered stage product `∏_{i=s-1}^{0} A_i = A_{s-1} * ... * A_1 * A_0`. -/
def stageProdRev {s : ℕ} (A : Fin s → Matrix n n R) : Matrix n n R :=
  (List.ofFn A).reverse.prod

/-- Definitional unfolding of `stageProd`. -/
theorem stageProd_def {s : ℕ} (A : Fin s → Matrix n n R) :
    stageProd A = (List.ofFn A).prod := by rfl

/-- Definitional unfolding of `stageProdRev`. -/
theorem stageProdRev_def {s : ℕ} (A : Fin s → Matrix n n R) :
    stageProdRev A = (List.ofFn A).reverse.prod := by rfl

/-- The empty forward stage product equals `1`. -/
@[simp, grind =]
theorem stageProd_zero (A : Fin 0 → Matrix n n R) : stageProd A = 1 := by
  simp [stageProd_def]

/-- The empty reversed stage product equals `1`. -/
@[simp, grind =]
theorem stageProdRev_zero (A : Fin 0 → Matrix n n R) : stageProdRev A = 1 := by
  simp [stageProdRev_def]

/-- A single-stage forward product equals `A 0`. -/
@[simp, grind =]
theorem stageProd_one (A : Fin 1 → Matrix n n R) : stageProd A = A 0 := by
  simp [stageProd_def]

/-- A single-stage reversed product equals `A 0`. -/
@[simp, grind =]
theorem stageProdRev_one (A : Fin 1 → Matrix n n R) : stageProdRev A = A 0 := by
  simp [stageProdRev_def]

/-- Head-splitting recurrence for `stageProd`. -/
@[grind =]
theorem stageProd_succ {s : ℕ} (A : Fin (s + 1) → Matrix n n R) :
    stageProd A = A 0 * stageProd (A ∘ Fin.succ) := by
  rw [stageProd_def, stageProd_def, List.ofFn_succ, List.prod_cons]
  rfl

/-- Tail-splitting recurrence for `stageProd`. -/
@[grind =]
theorem stageProd_castSucc {s : ℕ} (A : Fin (s + 1) → Matrix n n R) :
    stageProd A = stageProd (A ∘ Fin.castSucc) * A (Fin.last s) := by
  rw [stageProd_def, stageProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton]
  rfl

/-- Head-splitting recurrence for `stageProdRev`. -/
@[grind =]
theorem stageProdRev_succ {s : ℕ} (A : Fin (s + 1) → Matrix n n R) :
    stageProdRev A = stageProdRev (A ∘ Fin.succ) * A 0 := by
  rw [stageProdRev_def, stageProdRev_def, List.ofFn_succ, List.reverse_cons, List.prod_append,
    List.prod_singleton]
  rfl

/-- Tail-splitting recurrence for `stageProdRev`. -/
@[grind =]
theorem stageProdRev_castSucc {s : ℕ} (A : Fin (s + 1) → Matrix n n R) :
    stageProdRev A = A (Fin.last s) * stageProdRev (A ∘ Fin.castSucc) := by
  rw [stageProdRev_def, stageProdRev_def, List.ofFn_succ', List.concat_eq_append,
    List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]
  rfl

/-- Conjugate transpose reverses a forward stage product into a reversed stage product. -/
theorem stageProd_conjTranspose [StarRing R] {s : ℕ} (A : Fin s → Matrix n n R) :
    (stageProd A)ᴴ = stageProdRev (fun i ↦ (A i)ᴴ) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [stageProd_succ, conjTranspose_mul, ih, stageProdRev_succ]
      rfl

/-- Conjugate transpose reverses a reversed stage product into a forward stage product. -/
theorem stageProdRev_conjTranspose [StarRing R] {s : ℕ} (A : Fin s → Matrix n n R) :
    (stageProdRev A)ᴴ = stageProd (fun i ↦ (A i)ᴴ) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [stageProdRev_succ, conjTranspose_mul, ih, stageProd_succ]
      rfl

/-- `stageProd A` is a unit whenever every stage factor `A i` is a unit. -/
theorem isUnit_stageProd {s : ℕ} {A : Fin s → Matrix n n R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (stageProd A) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [stageProd_succ]
      exact (hA 0).mul (ih fun i ↦ hA i.succ)

/-- `stageProdRev A` is a unit whenever every stage factor `A i` is a unit. -/
theorem isUnit_stageProdRev {s : ℕ} {A : Fin s → Matrix n n R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (stageProdRev A) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [stageProdRev_succ]
      exact (ih fun i ↦ hA i.succ).mul (hA 0)

/-- `stageProd A` is a unit if and only if every stage factor `A i` is a unit. -/
theorem isUnit_stageProd_iff {s : ℕ} (A : Fin s → Matrix n n R) :
    IsUnit (stageProd A) ↔ ∀ i, IsUnit (A i) := by
  refine ⟨fun h ↦ ?_, isUnit_stageProd⟩
  induction s with
  | zero => exact fun i ↦ i.elim0
  | succ s ih =>
      rw [stageProd_succ] at h
      have hdet : IsUnit ((A 0).det * (stageProd (A ∘ Fin.succ)).det) := by
        rw [← det_mul]
        exact (Matrix.isUnit_iff_isUnit_det _).mp h
      rw [IsUnit.mul_iff] at hdet
      have h0 : IsUnit (A 0) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.1
      have htail := ih (A ∘ Fin.succ) ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.2)
      exact Fin.cases h0 htail

/-- `stageProdRev A` is a unit if and only if every stage factor `A i` is a unit. -/
theorem isUnit_stageProdRev_iff {s : ℕ} (A : Fin s → Matrix n n R) :
    IsUnit (stageProdRev A) ↔ ∀ i, IsUnit (A i) := by
  refine ⟨fun h ↦ ?_, isUnit_stageProdRev⟩
  induction s with
  | zero => exact fun i ↦ i.elim0
  | succ s ih =>
      rw [stageProdRev_succ] at h
      have hdet : IsUnit ((stageProdRev (A ∘ Fin.succ)).det * (A 0).det) := by
        rw [← det_mul]
        exact (Matrix.isUnit_iff_isUnit_det _).mp h
      rw [IsUnit.mul_iff] at hdet
      have h0 : IsUnit (A 0) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.2
      have htail := ih (A ∘ Fin.succ) ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.1)
      exact Fin.cases h0 htail

/-- Reversed stage product cancels the forward stage product of pointwise inverses on the right. -/
theorem stageProdRev_mul_stageProd_inv {s : ℕ} {A : Fin s → Matrix n n R}
    (hA : ∀ i, IsUnit (A i)) :
    stageProdRev A * stageProd (fun i ↦ (A i)⁻¹) = 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hd0 : IsUnit (A 0).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA 0)
      have hih : stageProdRev (A ∘ Fin.succ) * stageProd (fun i ↦ (A i.succ)⁻¹) = 1 :=
        ih (A := A ∘ Fin.succ) fun i ↦ hA i.succ
      rw [stageProdRev_succ, stageProd_succ]
      calc (stageProdRev (A ∘ Fin.succ) * A 0) * ((A 0)⁻¹ * stageProd (fun i ↦ (A i.succ)⁻¹))
          = stageProdRev (A ∘ Fin.succ) * (A 0 * (A 0)⁻¹) *
              stageProd (fun i ↦ (A i.succ)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = stageProdRev (A ∘ Fin.succ) * stageProd (fun i ↦ (A i.succ)⁻¹) := by
              rw [mul_nonsing_inv _ hd0, Matrix.mul_one]
        _ = 1 := hih

/-- Forward stage product of pointwise inverses cancels the reversed stage product on the right. -/
theorem stageProd_inv_mul_stageProdRev {s : ℕ} {A : Fin s → Matrix n n R}
    (hA : ∀ i, IsUnit (A i)) :
    stageProd (fun i ↦ (A i)⁻¹) * stageProdRev A = 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hd0 : IsUnit (A 0).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA 0)
      have hih : stageProd (fun i ↦ (A i.succ)⁻¹) * stageProdRev (A ∘ Fin.succ) = 1 :=
        ih (A := A ∘ Fin.succ) fun i ↦ hA i.succ
      rw [stageProd_succ, stageProdRev_succ]
      calc ((A 0)⁻¹ * stageProd (fun i ↦ (A i.succ)⁻¹)) * (stageProdRev (A ∘ Fin.succ) * A 0)
          = (A 0)⁻¹ * (stageProd (fun i ↦ (A i.succ)⁻¹) * stageProdRev (A ∘ Fin.succ)) *
              A 0 := by simp only [Matrix.mul_assoc]
        _ = (A 0)⁻¹ * A 0 := by rw [hih, Matrix.mul_one]
        _ = 1 := nonsing_inv_mul _ hd0

/-- Reversed stage product of pointwise inverses equals the inverse of the forward stage product. -/
theorem stageProdRev_inv_eq_stageProd_inv {s : ℕ} {A : Fin s → Matrix n n R}
    (hA : ∀ i, IsUnit (A i)) :
    stageProdRev (fun i ↦ (A i)⁻¹) = (stageProd A)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  have hinv : ∀ i, IsUnit (A i)⁻¹ := fun i ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [det_nonsing_inv]; exact ((Matrix.isUnit_iff_isUnit_det _).mp (hA i)).ringInverse)
  have h := stageProd_inv_mul_stageProdRev (A := fun i ↦ (A i)⁻¹) hinv
  have hAA : (fun i ↦ (A i)⁻¹⁻¹) = A := funext fun i ↦
    Matrix.nonsing_inv_nonsing_inv (A i) ((Matrix.isUnit_iff_isUnit_det _).mp (hA i))
  simpa [hAA] using h

/-- Forward stage product of pointwise inverses equals the inverse of the reversed stage product. -/
theorem stageProd_inv_eq_stageProdRev_inv {s : ℕ} {A : Fin s → Matrix n n R}
    (hA : ∀ i, IsUnit (A i)) :
    stageProd (fun i ↦ (A i)⁻¹) = (stageProdRev A)⁻¹ :=
  (Matrix.inv_eq_right_inv (stageProdRev_mul_stageProd_inv hA)).symm

/-- `Matrix.quadraticSubgroup J` is closed under `stageProd`. -/
theorem stageProd_mem_quadraticSubgroup {𝕜 : Type*} [RCLike 𝕜] {J : Matrix n n 𝕜} {s : ℕ}
    {A : Fin s → Matrix n n 𝕜} (hA : ∀ i, IsUnit (A i))
    (hmem : ∀ i, (hA i).unit ∈ quadraticSubgroup J) :
    (isUnit_stageProd hA).unit ∈ quadraticSubgroup J := by
  rw [mem_quadraticSubgroup]
  change (stageProd A)ᴴ * J * stageProd A = J
  induction s with
  | zero => simp
  | succ s ih =>
      have h0 : (A 0)ᴴ * J * A 0 = J := by
        simpa [IsUnit.unit_spec] using mem_quadraticSubgroup.mp (hmem 0)
      have htail : (stageProd (A ∘ Fin.succ))ᴴ * J * stageProd (A ∘ Fin.succ) = J :=
        ih (fun i ↦ hA i.succ) (fun i ↦ hmem i.succ)
      rw [stageProd_succ, conjTranspose_mul]
      calc (stageProd (A ∘ Fin.succ))ᴴ * (A 0)ᴴ * J * (A 0 * stageProd (A ∘ Fin.succ))
          = (stageProd (A ∘ Fin.succ))ᴴ * ((A 0)ᴴ * J * A 0) *
              stageProd (A ∘ Fin.succ) := by simp only [Matrix.mul_assoc]
        _ = J := by rw [h0, htail]

/-- `Matrix.quadraticSubgroup J` is closed under `stageProdRev`. -/
theorem stageProdRev_mem_quadraticSubgroup {𝕜 : Type*} [RCLike 𝕜] {J : Matrix n n 𝕜} {s : ℕ}
    {A : Fin s → Matrix n n 𝕜} (hA : ∀ i, IsUnit (A i))
    (hmem : ∀ i, (hA i).unit ∈ quadraticSubgroup J) :
    (isUnit_stageProdRev hA).unit ∈ quadraticSubgroup J := by
  rw [mem_quadraticSubgroup]
  change (stageProdRev A)ᴴ * J * stageProdRev A = J
  induction s with
  | zero => simp
  | succ s ih =>
      have h0 : (A 0)ᴴ * J * A 0 = J := by
        simpa [IsUnit.unit_spec] using mem_quadraticSubgroup.mp (hmem 0)
      have htail : (stageProdRev (A ∘ Fin.succ))ᴴ * J * stageProdRev (A ∘ Fin.succ) = J :=
        ih (fun i ↦ hA i.succ) (fun i ↦ hmem i.succ)
      rw [stageProdRev_succ, conjTranspose_mul]
      calc (A 0)ᴴ * (stageProdRev (A ∘ Fin.succ))ᴴ * J * (stageProdRev (A ∘ Fin.succ) * A 0)
          = (A 0)ᴴ * ((stageProdRev (A ∘ Fin.succ))ᴴ * J * stageProdRev (A ∘ Fin.succ)) *
              A 0 := by simp only [Matrix.mul_assoc]
        _ = J := by rw [htail, h0]

end StageProd

/-! ### Matrix Similarity and Isospectral Invariants -/

section Isospectral

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Matrix similarity relation `A ~ B`: there exists an invertible matrix `P` such that
`A = P * B * P⁻¹`. -/
def IsSimilarTo (A B : Matrix n n R) : Prop :=
  ∃ P : Matrix n n R, IsUnit P ∧ A = P * B * P⁻¹

/-- Definitional unfolding of `IsSimilarTo`. -/
theorem isSimilarTo_def (A B : Matrix n n R) :
    IsSimilarTo A B = ∃ P : Matrix n n R, IsUnit P ∧ A = P * B * P⁻¹ := by rfl

/-- Characterization of `IsSimilarTo`. -/
@[grind =]
theorem isSimilarTo_iff (A B : Matrix n n R) :
    IsSimilarTo A B ↔ ∃ P : Matrix n n R, IsUnit P ∧ A = P * B * P⁻¹ := by rfl

/-- Matrix similarity is reflexive. -/
@[refl]
theorem isSimilarTo_refl (A : Matrix n n R) : IsSimilarTo A A :=
  ⟨1, isUnit_one, by simp⟩

/-- Matrix similarity is symmetric. -/
@[symm]
theorem isSimilarTo_symm {A B : Matrix n n R} (h : IsSimilarTo A B) : IsSimilarTo B A := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hPinv : IsUnit P⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_nonsing_inv]; exact hd.ringInverse)
  refine ⟨P⁻¹, hPinv, ?_⟩
  rw [nonsing_inv_nonsing_inv P hd]
  calc B = (P⁻¹ * P) * B * (P⁻¹ * P) := by rw [nonsing_inv_mul _ hd, Matrix.one_mul, Matrix.mul_one]
    _ = P⁻¹ * (P * B * P⁻¹) * P := by simp only [Matrix.mul_assoc]

/-- Matrix similarity is transitive. -/
@[trans]
theorem isSimilarTo_trans {A B C : Matrix n n R} (hAB : IsSimilarTo A B)
    (hBC : IsSimilarTo B C) : IsSimilarTo A C := by
  obtain ⟨P, hP, rfl⟩ := hAB
  obtain ⟨Q, hQ, rfl⟩ := hBC
  refine ⟨P * Q, hP.mul hQ, ?_⟩
  rw [Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

/-- Conjugation by a unit preserves the characteristic polynomial. -/
theorem charpoly_conj_of_isUnit {P B : Matrix n n R} (hP : IsUnit P) :
    (P * B * P⁻¹).charpoly = B.charpoly := by
  obtain ⟨u, rfl⟩ := hP
  exact Matrix.charpoly_units_conj u B

/-- Conjugation by a unit preserves the determinant. -/
theorem det_conj_of_isUnit {P B : Matrix n n R} (hP : IsUnit P) :
    (P * B * P⁻¹).det = B.det := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  rw [det_mul, det_mul, det_nonsing_inv, mul_assoc, mul_comm B.det, ← mul_assoc,
    Ring.mul_inverse_cancel _ hd, one_mul]

/-- Conjugation by a unit preserves the trace. -/
theorem trace_conj_of_isUnit {P B : Matrix n n R} (hP : IsUnit P) :
    (P * B * P⁻¹).trace = B.trace := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  rw [trace_mul_comm (P * B) P⁻¹, ← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul]

/-- Powers commute with conjugation by a unit: `(P * B * P⁻¹)^k = P * B^k * P⁻¹`. -/
theorem pow_conj_of_isUnit {P B : Matrix n n R} (hP : IsUnit P) (k : ℕ) :
    (P * B * P⁻¹) ^ k = P * B ^ k * P⁻¹ := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  induction k with
  | zero => simp [mul_nonsing_inv _ hd]
  | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc (P * B ^ k * P⁻¹) * (P * B * P⁻¹)
          = P * B ^ k * (P⁻¹ * P) * B * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * (B ^ k * B) * P⁻¹ := by
              rw [nonsing_inv_mul _ hd, Matrix.mul_one]
              simp only [Matrix.mul_assoc]

/-- Conjugation by a unit preserves all Casimir trace powers `tr(B^k)`. -/
theorem trace_pow_conj_of_isUnit {P B : Matrix n n R} (hP : IsUnit P) (k : ℕ) :
    ((P * B * P⁻¹) ^ k).trace = (B ^ k).trace := by
  rw [pow_conj_of_isUnit hP k, trace_conj_of_isUnit hP]

/-- Similar matrices have identical characteristic polynomials. -/
theorem IsSimilarTo.charpoly_eq {A B : Matrix n n R} (h : IsSimilarTo A B) :
    A.charpoly = B.charpoly := by
  obtain ⟨P, hP, rfl⟩ := h
  exact charpoly_conj_of_isUnit hP

/-- Similar matrices have identical determinants. -/
theorem IsSimilarTo.det_eq {A B : Matrix n n R} (h : IsSimilarTo A B) : A.det = B.det := by
  obtain ⟨P, hP, rfl⟩ := h
  exact det_conj_of_isUnit hP

/-- Similar matrices have identical traces. -/
theorem IsSimilarTo.trace_eq {A B : Matrix n n R} (h : IsSimilarTo A B) : A.trace = B.trace := by
  obtain ⟨P, hP, rfl⟩ := h
  exact trace_conj_of_isUnit hP

/-- Similar matrices have identical Casimir trace powers `tr(A^k) = tr(B^k)`. -/
theorem IsSimilarTo.trace_pow_eq {A B : Matrix n n R} (h : IsSimilarTo A B) (k : ℕ) :
    (A ^ k).trace = (B ^ k).trace := by
  obtain ⟨P, hP, rfl⟩ := h
  exact trace_pow_conj_of_isUnit hP k

/-- Conjugation by a unit preserves the algebra spectrum of a matrix. -/
theorem spectrum_conj_of_isUnit {P B : Matrix n n R} (hP : IsUnit P) :
    spectrum R (P * B * P⁻¹) = spectrum R B := by
  obtain ⟨u, rfl⟩ := hP
  have huinv : (u : Matrix n n R)⁻¹ = ((u⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) :=
    (Matrix.coe_units_inv u).symm
  rw [huinv]
  exact spectrum.units_conjugate

/-- Similar matrices have identical algebra spectra. -/
theorem IsSimilarTo.spectrum_eq {A B : Matrix n n R} (h : IsSimilarTo A B) :
    spectrum R A = spectrum R B := by
  obtain ⟨P, hP, rfl⟩ := h
  exact spectrum_conj_of_isUnit hP

end Isospectral

section IsospectralField

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]

/-- Conjugation by a unit preserves eigenvalues of `Matrix.toLin'`. -/
theorem hasEigenvalue_toLin'_conj_of_isUnit {P B : Matrix n n 𝕜} (hP : IsUnit P) (μ : 𝕜) :
    Module.End.HasEigenvalue (P * B * P⁻¹).toLin' μ ↔ Module.End.HasEigenvalue B.toLin' μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', Matrix.charpoly_toLin', charpoly_conj_of_isUnit hP]

/-- Conjugation by a unit preserves the spectrum of `Matrix.toLin'`. -/
theorem spectrum_toLin'_conj_of_isUnit {P B : Matrix n n 𝕜} (hP : IsUnit P) :
    spectrum 𝕜 (P * B * P⁻¹).toLin' = spectrum 𝕜 B.toLin' := by
  ext μ
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, Module.End.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', Matrix.charpoly_toLin', charpoly_conj_of_isUnit hP]

/-- Similar matrices over a field have the same eigenvalues via `Matrix.toLin'`. -/
theorem IsSimilarTo.hasEigenvalue_toLin'_iff {A B : Matrix n n 𝕜} (h : IsSimilarTo A B) (μ : 𝕜) :
    Module.End.HasEigenvalue A.toLin' μ ↔ Module.End.HasEigenvalue B.toLin' μ := by
  obtain ⟨P, hP, rfl⟩ := h
  exact hasEigenvalue_toLin'_conj_of_isUnit hP μ

/-- Similar matrices over a field have the same spectrum via `Matrix.toLin'`. -/
theorem IsSimilarTo.spectrum_toLin'_eq {A B : Matrix n n 𝕜} (h : IsSimilarTo A B) :
    spectrum 𝕜 A.toLin' = spectrum 𝕜 B.toLin' := by
  obtain ⟨P, hP, rfl⟩ := h
  exact spectrum_toLin'_conj_of_isUnit hP

end IsospectralField

/-! ### Skew-Hermitian Cayley Invertibility and Differential Adjoint Identity -/

section SkewHermitianCayley

private lemma star_dotProduct_mulVec_of_skewHermitian {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : Aᴴ = -A) (v : n → 𝕜) :
    star (star v ⬝ᵥ (A *ᵥ v)) = -(star v ⬝ᵥ (A *ᵥ v)) := by
  have hentry : ∀ i j, star (A i j) = -A j i := fun i j ↦ by
    have h := congrFun (congrFun hA j) i
    simpa [Matrix.conjTranspose_apply] using h
  calc star (star v ⬝ᵥ (A *ᵥ v))
      = ∑ i, ∑ j, star (v j) * (-A j i) * v i := by
          simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hentry i j]; ring
    _ = ∑ j, ∑ i, star (v j) * (-A j i) * v i := Finset.sum_comm
    _ = -∑ j, star (v j) * ∑ i, A j i * v i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = -(star v ⬝ᵥ (A *ᵥ v)) := by simp [dotProduct, Matrix.mulVec]

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For any skew-Hermitian matrix `A` (`Aᴴ = -A`) and real scalar `r`, `1 + r • A` is a unit. -/
theorem isUnit_one_add_real_smul_of_skewHermitian {A : Matrix n n 𝕜} (hA : Aᴴ = -A) (r : ℝ) :
    IsUnit (1 + r • A) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp <|
    (injective_iff_map_eq_zero (1 + r • A).toLin').mpr fun v hv ↦ ?_
  have h0 : star v ⬝ᵥ ((1 + r • A) *ᵥ v) = 0 := by
    rw [← Matrix.toLin'_apply, hv, dotProduct_zero]
  have hre0 : RCLike.re (star v ⬝ᵥ ((1 + r • A) *ᵥ v)) = 0 := by rw [h0, map_zero]
  have hA_re : RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = 0 := by
    have hs := congrArg RCLike.re (star_dotProduct_mulVec_of_skewHermitian hA v)
    rw [RCLike.star_def, RCLike.conj_re, map_neg] at hs
    linarith
  have hdot1 : RCLike.re (star v ⬝ᵥ v) = ∑ i : n, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, map_sum, RCLike.star_def, RCLike.conj_mul,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hsmul : (r • A) *ᵥ v = r • (A *ᵥ v) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_assoc]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, hsmul, dotProduct_add, dotProduct_smul, map_add,
    RCLike.smul_re, hdot1, hA_re, mul_zero, add_zero] at hre0
  have hsq0 : ∀ i ∈ (Finset.univ : Finset n), ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hre0
  ext i
  have hi : ‖v i‖ = 0 := sq_eq_zero_iff.mp (hsq0 i (Finset.mem_univ i))
  exact norm_eq_zero.mp hi

/-- For any skew-Hermitian matrix `A` (`Aᴴ = -A`) and real scalar `r`, `1 - r • A` is a unit. -/
theorem isUnit_one_sub_real_smul_of_skewHermitian {A : Matrix n n 𝕜} (hA : Aᴴ = -A) (r : ℝ) :
    IsUnit (1 - r • A) := by
  simpa [sub_eq_add_neg, neg_smul] using isUnit_one_add_real_smul_of_skewHermitian hA (-r)

/-- For any skew-Hermitian matrix `A` (`Aᴴ = -A`), `scaledCayley A` lies in
`Matrix.quadraticSubgroup 1`. -/
theorem scaledCayley_mem_quadraticSubgroup_one_of_skewHermitian {A : Matrix n n 𝕜}
    (hA : Aᴴ = -A) :
    (isUnit_scaledCayley
      (isUnit_one_sub_real_smul_of_skewHermitian hA (1 / 2))
      (isUnit_one_add_real_smul_of_skewHermitian hA (1 / 2))).unit ∈
      quadraticSubgroup (1 : Matrix n n 𝕜) :=
  scaledCayley_mem_quadraticSubgroup
    (by rw [mem_quadraticLieSubalgebra, Matrix.one_mul, Matrix.mul_one, hA, add_neg_cancel])
    (isUnit_one_sub_real_smul_of_skewHermitian hA (1 / 2))
    (isUnit_one_add_real_smul_of_skewHermitian hA (1 / 2))

/-- For `A ∈ so(n, ℝ)` and `r : ℝ`, `1 + r • A` is a unit. -/
theorem isUnit_one_add_real_smul_of_mem_so {A : Matrix n n ℝ}
    (hA : A ∈ LieAlgebra.Orthogonal.so n ℝ) (r : ℝ) : IsUnit (1 + r • A) :=
  isUnit_one_add_real_smul_of_skewHermitian
    (by
      rw [conjTranspose_eq_transpose_of_trivial]
      exact (LieAlgebra.Orthogonal.mem_so n ℝ A).mp hA) r

/-- For `A ∈ so(n, ℝ)` and `r : ℝ`, `1 - r • A` is a unit. -/
theorem isUnit_one_sub_real_smul_of_mem_so {A : Matrix n n ℝ}
    (hA : A ∈ LieAlgebra.Orthogonal.so n ℝ) (r : ℝ) : IsUnit (1 - r • A) :=
  isUnit_one_sub_real_smul_of_skewHermitian
    (by
      rw [conjTranspose_eq_transpose_of_trivial]
      exact (LieAlgebra.Orthogonal.mem_so n ℝ A).mp hA) r

/-- For `A ∈ so(n, ℝ)`, `scaledCayley A` lies in `Matrix.quadraticSubgroup 1`. -/
theorem scaledCayley_mem_quadraticSubgroup_one_of_mem_so {A : Matrix n n ℝ}
    (hA : A ∈ LieAlgebra.Orthogonal.so n ℝ) :
    (isUnit_scaledCayley
      (isUnit_one_sub_real_smul_of_mem_so hA (1 / 2))
      (isUnit_one_add_real_smul_of_mem_so hA (1 / 2))).unit ∈
      quadraticSubgroup (1 : Matrix n n ℝ) :=
  scaledCayley_mem_quadraticSubgroup_one_of_skewHermitian
    (by
      rw [conjTranspose_eq_transpose_of_trivial]
      exact (LieAlgebra.Orthogonal.mem_so n ℝ A).mp hA)

/-- For `A ∈ so(n, ℝ)`, `scaledCayley A` lies in `Matrix.orthogonalGroup n ℝ`. -/
theorem scaledCayley_mem_orthogonalGroup_of_mem_so {A : Matrix n n ℝ}
    (hA : A ∈ LieAlgebra.Orthogonal.so n ℝ) :
    scaledCayley A ∈ Matrix.orthogonalGroup n ℝ :=
  mem_quadraticSubgroup_one_iff_orthogonalGroup.mp
    (scaledCayley_mem_quadraticSubgroup_one_of_mem_so hA)

/-- For `A ∈ so(n, ℝ)`, `scaledCayley A` lies in `Matrix.specialOrthogonalGroup n ℝ`. -/
theorem scaledCayley_mem_specialOrthogonalGroup_of_mem_so {A : Matrix n n ℝ}
    (hA : A ∈ LieAlgebra.Orthogonal.so n ℝ) :
    scaledCayley A ∈ Matrix.specialOrthogonalGroup n ℝ := by
  rw [scaledCayley_eq_orthCayley]
  refine orthCayley_mem_specialOrthogonalGroup ?_
  rw [mem_skewAdjoint_matrix_iff, Matrix.transpose_neg, Matrix.transpose_smul,
    (LieAlgebra.Orthogonal.mem_so n ℝ A).mp hA, smul_neg, neg_neg]

/-- For `A ∈ u(n)` and `r : ℝ`, `1 + r • A` is a unit. -/
theorem isUnit_one_add_real_smul_of_mem_u {A : Matrix n n ℂ}
    (hA : A ∈ LieAlgebra.Unitary.u n) (r : ℝ) : IsUnit (1 + r • A) :=
  isUnit_one_add_real_smul_of_skewHermitian
    (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hA) r

/-- For `A ∈ u(n)` and `r : ℝ`, `1 - r • A` is a unit. -/
theorem isUnit_one_sub_real_smul_of_mem_u {A : Matrix n n ℂ}
    (hA : A ∈ LieAlgebra.Unitary.u n) (r : ℝ) : IsUnit (1 - r • A) :=
  isUnit_one_sub_real_smul_of_skewHermitian
    (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hA) r

/-- For `A ∈ u(n)`, `scaledCayley A` lies in `Matrix.quadraticSubgroup 1`. -/
theorem scaledCayley_mem_quadraticSubgroup_one_of_mem_u {A : Matrix n n ℂ}
    (hA : A ∈ LieAlgebra.Unitary.u n) :
    (isUnit_scaledCayley
      (isUnit_one_sub_real_smul_of_mem_u hA (1 / 2))
      (isUnit_one_add_real_smul_of_mem_u hA (1 / 2))).unit ∈
      quadraticSubgroup (1 : Matrix n n ℂ) :=
  scaledCayley_mem_quadraticSubgroup_one_of_skewHermitian
    (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hA)

/-- For `A ∈ u(n)`, `scaledCayley A` lies in `Matrix.unitaryGroup n ℂ`. -/
theorem scaledCayley_mem_unitaryGroup_of_mem_u {A : Matrix n n ℂ}
    (hA : A ∈ LieAlgebra.Unitary.u n) :
    scaledCayley A ∈ Matrix.unitaryGroup n ℂ :=
  mem_quadraticSubgroup_one_iff_unitaryGroup.mp
    (scaledCayley_mem_quadraticSubgroup_one_of_mem_u hA)

/-- Differential adjoint identity `dScaledCayley ξ η = Ad_{scaledCayley ξ} (dScaledCayley (-ξ) η)`
whenever `1 ± ξ/2` are units. -/
theorem dScaledCayley_eq_conj_neg {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ))
    (η : Matrix n n 𝕜) :
    dScaledCayley ξ η = scaledCayley ξ * dScaledCayley (-ξ) η * (scaledCayley ξ)⁻¹ := by
  have hsub_neg : IsUnit (1 - (1 / 2 : ℝ) • (-ξ)) := by
    simpa [smul_neg, sub_neg_eq_add] using hadd
  have hadd_neg : IsUnit (1 + (1 / 2 : ℝ) • (-ξ)) := by
    simpa [smul_neg, sub_eq_add_neg] using hsub
  have h1 := dScaledCayleyInv_conj_scaledCayley hsub hadd (dScaledCayley (-ξ) η)
  rw [dScaledCayleyInv_dScaledCayley hsub_neg hadd_neg] at h1
  have h2 := congrArg (dScaledCayley ξ) h1
  rwa [dScaledCayley_dScaledCayleyInv hsub hadd, eq_comm] at h2

/-- Inverse differential adjoint identity
`dScaledCayleyInv ξ (scaledCayley ξ * η * (scaledCayley ξ)⁻¹) = dScaledCayleyInv (-ξ) η`. -/
theorem dScaledCayleyInv_conj_neg {ξ : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ξ)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • ξ))
    (η : Matrix n n 𝕜) :
    dScaledCayleyInv ξ (scaledCayley ξ * η * (scaledCayley ξ)⁻¹) = dScaledCayleyInv (-ξ) η :=
  dScaledCayleyInv_conj_scaledCayley hsub hadd η

end SkewHermitianCayley

end Papers.arxiv_2112_13721

end
