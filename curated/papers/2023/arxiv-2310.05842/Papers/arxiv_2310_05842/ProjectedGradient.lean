module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Gesine Reinert, David Wipf,
   Mihai Cucuringu, "Robust Angular Synchronization via Directed Graph Neural Networks",
   arXiv:2310.05842 (v1), https://arxiv.org/abs/2310.05842. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2310_05842.ArchDefs

import Papers.arxiv_2310_05842.LossStationarity

/-!
# Projected Gradient Steps and Angular Embedding Matrices (`arXiv:2310.05842v1`)

This module formalizes the Hermitian characterization of angular embedding matrices and the
range and noiseless fixed-point properties of the projected gradient updates (Algorithm 1) from
Section 5.3 and `projected_algorithm.tex` of Yixuan He, Gesine Reinert, David Wipf, and Mihai
Cucuringu, *Robust Angular Synchronization via Directed Graph Neural Networks*
(`arXiv:2310.05842v1`), under standard Lean axioms:

1. **Angular embedding matrices**:
   `angularHermitianMatrix_isHermitian_of_skewModTwoPi` shows Hermitianness whenever `A` has zero
   diagonal, symmetric support, and `(A_{i,j} + A_{j,i}) mod 2π = 0`;
   `not_isHermitian_angularHermitianMatrix_of_oneSided` records that a one-sided matrix `A` with a
   nonzero entry yields a non-Hermitian `H` whose Hermitian symmetrization is `H + Hᴴ`
   (`isHermitian_angularHermitianMatrix_add_conjTranspose`).
2. **Projected gradient updates (Algorithm 1)**:
   `projectedGradStep_mem_Ico`, `projectedGradSteps_mem_Ico`, and
   `projectedGradSteps_mem_Ico_of_pos` establish that outputs lie in `[0, 2π)`;
   `projectedGradSteps_noiseless_fixedPoint` proves exact fixed-point preservation on noiseless
   offsets.

## Main declarations

- `Papers.arxiv_2310_05842.angularHermitianMatrix_isHermitian_of_skewModTwoPi`,
  `Papers.arxiv_2310_05842.not_isHermitian_angularHermitianMatrix_of_oneSided`,
  `Papers.arxiv_2310_05842.isHermitian_angularHermitianMatrix_add_conjTranspose`.
- `Papers.arxiv_2310_05842.projectedGradStep_mem_Ico`,
  `Papers.arxiv_2310_05842.projectedGradSteps_mem_Ico`,
  `Papers.arxiv_2310_05842.projectedGradSteps_mem_Ico_of_pos`,
  `Papers.arxiv_2310_05842.projectedGradSteps_noiseless_fixedPoint`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`) and
`projected_algorithm.tex`:

- Section 5.3 and Algorithm 1 (`ICLR2024.tex:195, 329-337`,
  `projected_algorithm.tex:7, 12-25`):
  `angularHermitianMatrix_isHermitian_of_skewModTwoPi`,
  `not_isHermitian_angularHermitianMatrix_of_oneSided`,
  `isHermitian_angularHermitianMatrix_add_conjTranspose`, `projectedGradStep_mem_Ico`,
  `projectedGradSteps_mem_Ico`, `projectedGradSteps_mem_Ico_of_pos`,
  `projectedGradSteps_noiseless_fixedPoint`.
-/

public section

namespace Papers.arxiv_2310_05842

open scoped BigOperators Matrix

/-! ### 1. Angular Embedding Hermitianness and Symmetrization -/

private lemma exp_I_mul_modTwoPi (x : ℝ) :
    Complex.exp (Complex.I * (modTwoPi x : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [mul_comm Complex.I, mul_comm Complex.I, modTwoPi_def, ← self_sub_toIcoDiv_zsmul,
    Complex.ofReal_sub, Complex.ofReal_zsmul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact Complex.exp_mul_I_periodic.sub_zsmul_eq _

private lemma complexAngleModTwoPi_pos_mul_exp {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    complexAngleModTwoPi ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = θ := by
  rw [complexAngleModTwoPi_def, modTwoPi_def, mul_comm Complex.I, Complex.exp_mul_I,
    Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod hc, toIcoMod_toIocMod]
  exact (toIcoMod_eq_self Real.two_pi_pos).mpr (by simpa using hθ)

/-- `angularHermitianMatrix A` is Hermitian whenever `A` has zero diagonal, symmetric support,
and skew-symmetric off-diagonal entries modulo `2π`. -/
theorem angularHermitianMatrix_isHermitian_of_skewModTwoPi {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i : Fin n, A i i = 0)
    (hzero : ∀ i j : Fin n, A i j = 0 ↔ A j i = 0)
    (hskew : ∀ i j : Fin n, i ≠ j → A i j ≠ 0 → modTwoPi (A i j + A j i) = 0) :
    (angularHermitianMatrix A).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hij_eq : i = j
  · subst hij_eq
    simp [hdiag i]
  · by_cases hAij : A i j = 0
    · have hAji : A j i = 0 := (hzero i j).mp hAij
      simp [hAij, hAji]
    · have hAji : A j i ≠ 0 := mt (hzero i j).mpr hAij
      rw [angularHermitianMatrix_of_ne_zero hAji, angularHermitianMatrix_of_ne_zero hAij,
        RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hmod := congr_arg (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
        (hskew i j hij_eq hAij)
      rw [exp_I_mul_modTwoPi, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Complex.ofReal_add, mul_add, Complex.exp_add] at hmod
      have hmod' :
          Complex.exp (Complex.I * (A j i : ℂ)) * Complex.exp (Complex.I * (A i j : ℂ)) = 1 := by
        rwa [mul_comm]
      rw [neg_mul, Complex.exp_neg]
      exact (mul_eq_one_iff_inv_eq₀ (Complex.exp_ne_zero _)).mp hmod'

/-- For any one-sided adjacency matrix `A` with at least one nonzero entry,
`angularHermitianMatrix A` is not Hermitian. -/
theorem not_isHermitian_angularHermitianMatrix_of_oneSided {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsOneSidedAdjacency A) (hne : ∃ i j : Fin n, A i j ≠ 0) :
    ¬ (angularHermitianMatrix A).IsHermitian := by
  obtain ⟨i, j, hij⟩ := hne
  have hji : A j i = 0 := ((isOneSidedAdjacency_iff.mp hA).2 i j).resolve_left hij
  intro hHerm
  have hentry := congr_fun (congr_fun hHerm.eq i) j
  rw [Matrix.conjTranspose_apply, angularHermitianMatrix_of_eq_zero hji, star_zero,
    angularHermitianMatrix_of_ne_zero hij] at hentry
  exact Complex.exp_ne_zero _ hentry.symm

/-- Symmetrizing `angularHermitianMatrix A` with its conjugate transpose always yields a Hermitian
matrix `H + Hᴴ`. -/
theorem isHermitian_angularHermitianMatrix_add_conjTranspose {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (angularHermitianMatrix A + (angularHermitianMatrix A)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-! ### 2. Projected Gradient Range and Noiseless Fixed-Point Properties -/

/-- A single projected gradient update maps every node angle into `[0, 2π)`. -/
theorem projectedGradStep_mem_Ico {n : ℕ} (α : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (y : Fin n → ℝ) (i : Fin n) :
    projectedGradStep α H y i ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  rw [projectedGradStep_apply, complexAngleModTwoPi_def]
  exact modTwoPi_mem_Ico _

/-- If all initial angles lie in `[0, 2π)`, then `projectedGradSteps` keeps every entry in
`[0, 2π)` for every step count `Γ ≥ 0`. -/
theorem projectedGradSteps_mem_Ico {n k Γ : ℕ} (αs : Fin Γ → ℝ)
    (H : Matrix (Fin n) (Fin n) ℂ) {r₀ : Matrix (Fin n) (Fin k) ℝ}
    (hr₀ : ∀ (i : Fin n) (l : Fin k), r₀ i l ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (i : Fin n) (l : Fin k) :
    projectedGradSteps αs H r₀ i l ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  induction Γ generalizing r₀ with
  | zero =>
      rw [projectedGradSteps_zero]
      exact hr₀ i l
  | succ Γ ih =>
      rw [projectedGradSteps_succ]
      exact ih (fun γ ↦ αs γ.succ)
        (fun u m ↦ by simpa using projectedGradStep_mem_Ico (αs 0) H (fun v ↦ r₀ v m) u)

/-- For at least one projected gradient step (`1 ≤ Γ`), every output entry of `projectedGradSteps`
lies in `[0, 2π)` unconditionally, without any range assumption on `r₀`. -/
theorem projectedGradSteps_mem_Ico_of_pos {n k Γ : ℕ} (hΓ : 1 ≤ Γ) (αs : Fin Γ → ℝ)
    (H : Matrix (Fin n) (Fin n) ℂ) (r₀ : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) (l : Fin k) :
    projectedGradSteps αs H r₀ i l ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  obtain ⟨Γ', rfl⟩ := Nat.exists_eq_add_of_le' hΓ
  rw [projectedGradSteps_succ]
  exact projectedGradSteps_mem_Ico (fun γ ↦ αs γ.succ) H
    (fun u m ↦ by simpa using projectedGradStep_mem_Ico (αs 0) H (fun v ↦ r₀ v m) u) i l

private lemma projectedGradStep_noiseless_fixedPoint {n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hy : ∀ u : Fin n, y u ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hA : ∀ u v : Fin n, A u v ≠ 0 → A u v = noiselessOffset y u v) (i : Fin n) :
    projectedGradStep α (angularHermitianMatrix A) y i = y i := by
  classical
  let deg : ℝ := ∑ j : Fin n, if A i j = 0 then (0 : ℝ) else 1
  have hdeg : 0 ≤ deg := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  have hsum :
      (∑ j : Fin n, angularHermitianMatrix A i j * Complex.exp (Complex.I * (y j : ℂ))) =
        (deg : ℂ) * Complex.exp (Complex.I * (y i : ℂ)) := by
    dsimp only [deg]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : A i j = 0
    · simp [hij]
    · have hite : (if A i j = 0 then (0 : ℝ) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hij
      rw [hite, Complex.ofReal_one, one_mul, angularHermitianMatrix_of_ne_zero hij, hA i j hij,
        noiselessOffset_def, exp_I_mul_modTwoPi, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  rw [projectedGradStep_apply, hsum, ← add_mul, ← Complex.ofReal_add]
  exact complexAngleModTwoPi_pos_mul_exp (by linarith) (hy i)

/-- Noiseless fixed-point preservation for projected gradient angular updates: if column `l` of `θ`
has entries in `[0, 2π)` and every nonzero entry of `A` equals the noiseless offset
`(θ_u - θ_v) mod 2π` along column `l`, then `projectedGradSteps` with positive step sizes `α_γ > 0`
leaves column `l` identically unchanged. -/
theorem projectedGradSteps_noiseless_fixedPoint {n k Γ : ℕ} {αs : Fin Γ → ℝ}
    (hα : ∀ γ : Fin Γ, 0 < αs γ) {A : Matrix (Fin n) (Fin n) ℝ}
    {θ : Matrix (Fin n) (Fin k) ℝ} {l : Fin k}
    (hθ : ∀ u : Fin n, θ u l ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hA : ∀ u v : Fin n, A u v ≠ 0 → A u v = noiselessOffset (fun w ↦ θ w l) u v)
    (i : Fin n) :
    projectedGradSteps αs (angularHermitianMatrix A) θ i l = θ i l := by
  suffices haux :
      ∀ (r : Matrix (Fin n) (Fin k) ℝ),
        (∀ u : Fin n, r u l = θ u l) →
        projectedGradSteps αs (angularHermitianMatrix A) r i l = θ i l from
    haux θ (fun _ ↦ rfl)
  induction Γ with
  | zero =>
      intro r hr
      rw [projectedGradSteps_zero]
      exact hr i
  | succ Γ ih =>
      intro r hr
      rw [projectedGradSteps_succ]
      refine ih (fun γ ↦ hα γ.succ) _ fun u ↦ ?_
      simp only [Matrix.of_apply]
      have hcol : (fun v ↦ r v l) = (fun v ↦ θ v l) := funext hr
      rw [hcol]
      exact projectedGradStep_noiseless_fixedPoint (hα 0) hθ hA u

end Papers.arxiv_2310_05842
