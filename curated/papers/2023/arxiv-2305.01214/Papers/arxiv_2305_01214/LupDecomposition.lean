module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Jannis Clausius, Stephan
   ten Brink, "Rate-Compatible Polar Codes for Automorphism Ensemble Decoding", arXiv:2305.01214
   (v1), https://arxiv.org/abs/2305.01214v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bruhat / LUP Factorization of $\mathrm{GL}_n(\mathbb{F}_2)$

This module establishes the Bruhat / LUP decomposition of $\mathrm{GL}_n(\mathbb{F}_2)$ into
lower-triangular matrices and permutation matrices, used in the proof of Theorem 1 of Geiselhart,
Clausius, and ten Brink (`arXiv:2305.01214v1`).

## Main declarations

* `Papers.arxiv_2305_01214.permGLMatrix`: embedding of permutations $\sigma \in S_n$ into
  $\mathrm{GL}_n(\mathbb{F}_2)$ as permutation matrices.
* `Papers.arxiv_2305_01214.lowerTriangular_inv`: inverse of a lower-triangular matrix in
  $\mathrm{GL}_n(\mathbb{F}_2)$ is lower triangular with unit diagonal.
* `Papers.arxiv_2305_01214.lup_decomposition_gl`: every
  $\mathbf{A} \in \mathrm{GL}_n(\mathbb{F}_2)$ factors as
  $\mathbf{A} = \mathbf{L}_1 \mathbf{P}_\sigma \mathbf{L}_2$ with $\mathbf{L}_1, \mathbf{L}_2$
  lower triangular and $\sigma \in S_n$.

## Source correspondence

* Section II-E (`main.tex:259-260`): auxiliary factorization supporting Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01214

/-- The permutation matrix in $\mathrm{GL}_n(\mathbb{F}_2)$ corresponding to $\sigma \in S_n$. -/
def permGLMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) where
  val := Matrix.of fun r c ↦ if σ c = r then (1 : ZMod 2) else 0
  inv := Matrix.of fun r c ↦ if σ.symm c = r then (1 : ZMod 2) else 0
  val_inv := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm c))]
    have hrest : ∑ k ∈ Finset.univ.erase (σ.symm c),
        (if σ k = r then (1 : ZMod 2) else 0) * (if σ.symm c = k then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkc : k ≠ σ.symm c := (Finset.mem_erase.mp hk).1
      simp [hkc.symm]
    rw [hrest, add_zero]
    simp [Equiv.apply_symm_apply, eq_comm]
  inv_val := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ c))]
    have hrest : ∑ k ∈ Finset.univ.erase (σ c),
        (if σ.symm k = r then (1 : ZMod 2) else 0) * (if σ c = k then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkc : k ≠ σ c := (Finset.mem_erase.mp hk).1
      simp [hkc.symm]
    rw [hrest, add_zero]
    simp [Equiv.symm_apply_apply, eq_comm]

@[simp]
theorem permGLMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (r c : Fin n) :
    (permGLMatrix σ).1 r c = if σ c = r then (1 : ZMod 2) else 0 := by
  unfold permGLMatrix
  rfl

theorem permGLMatrix_one (n : ℕ) : permGLMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext r c
  simp [permGLMatrix_apply, Matrix.one_apply, eq_comm]

theorem permGLMatrix_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    permGLMatrix (σ₁ * σ₂) = permGLMatrix σ₁ * permGLMatrix σ₂ := by
  ext r c
  simp only [permGLMatrix_apply, Units.val_mul, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ₂ c))]
  have hrest : ∑ k ∈ Finset.univ.erase (σ₂ c),
      (if σ₁ k = r then (1 : ZMod 2) else 0) * (if σ₂ c = k then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ne : k ≠ σ₂ c := (Finset.mem_erase.mp hk).1
    simp [hk_ne.symm]
  rw [hrest, add_zero]
  simp only [↓reduceIte, mul_one]
  rfl

private def involutionGL {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M * M = 1) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) where
  val := M
  inv := M
  val_inv := hM
  inv_val := hM

private theorem involutionGL_mul_self {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : M * M = 1) :
    involutionGL M hM * involutionGL M hM = 1 :=
  Units.ext hM

private theorem one_add_sq_zero_eq_one {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hB : B * B = 0) :
    (1 + B) * (1 + B) = 1 := by
  have htwo : B + B = 0 := by
    ext r c
    exact CharTwo.add_self_eq_zero (B r c)
  simp only [Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, hB, add_zero, add_assoc, htwo]

private def rowAtElimMat {n : ℕ} (r₀ : Fin n) (v : Fin n → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  1 + Matrix.of fun r c ↦ if c = r₀ then v r else 0

private theorem rowAtElimMat_mul_self {n : ℕ} (r₀ : Fin n) (v : Fin n → ZMod 2)
    (hv0 : v r₀ = 0) :
    rowAtElimMat r₀ v * rowAtElimMat r₀ v = 1 := by
  apply one_add_sq_zero_eq_one
  ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have hrest : ∑ k ∈ Finset.univ.erase r₀,
      (if k = r₀ then v r else 0) * (if c = r₀ then v k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k ≠ r₀ := (Finset.mem_erase.mp hk).1
    simp [hkr]
  rw [hrest, add_zero]
  simp [hv0]

private def colAtElimMat {n : ℕ} (c₀ : Fin n) (w : Fin n → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  1 + Matrix.of fun r c ↦ if r = c₀ then w c else 0

private theorem colAtElimMat_mul_self {n : ℕ} (c₀ : Fin n) (w : Fin n → ZMod 2)
    (hw : w c₀ = 0) :
    colAtElimMat c₀ w * colAtElimMat c₀ w = 1 := by
  apply one_add_sq_zero_eq_one
  ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  have hrest : ∑ k ∈ Finset.univ.erase c₀,
      (if r = c₀ then w k else 0) * (if k = c₀ then w c else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkc : k ≠ c₀ := (Finset.mem_erase.mp hk).1
    simp [hkc]
  rw [hrest, add_zero]
  simp [hw]

private theorem isLowerTriangular_mul {n : ℕ}
    {A B : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    (hA : ∀ r c : Fin n, r < c → A.1 r c = 0)
    (hB : ∀ r c : Fin n, r < c → B.1 r c = 0) :
    ∀ r c : Fin n, r < c → (A * B).1 r c = 0 := by
  intro r c hrc
  simp only [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hrk : r < k
  · rw [hA r k hrk, zero_mul]
  · have hkc : k < c := lt_of_le_of_lt (not_lt.mp hrk) hrc
    rw [hB k c hkc, mul_zero]

private def ColReduced {n : ℕ} (k : ℕ) (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) : Prop :=
  ∃ piv : Fin n → Fin n,
    ∀ c : Fin n, n - k ≤ c.val →
      (∀ r : Fin n, M.1 r c = if r = piv c then 1 else 0) ∧
      (∀ c' : Fin n, c' < c → M.1 (piv c) c' = 0)

/-- The inverse of a lower-triangular matrix in $\mathrm{GL}_n(\mathbb{F}_2)$ is lower triangular
with unit diagonal. -/
theorem lowerTriangular_inv {n : ℕ}
    (L : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hL : ∀ r c : Fin n, r < c → L.1 r c = 0) :
    (∀ r : Fin n, L.1 r r = 1) ∧ (∀ r c : Fin n, r < c → (L⁻¹).1 r c = 0) := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hmul : L.1 * (L⁻¹).1 = 1 := Units.mul_inv L
  have main : ∀ m : ℕ, ∀ r : Fin n, r.val = m →
      L.1 r r = 1 ∧ ∀ c : Fin n, r < c → (L⁻¹).1 r c = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r hr_val
      have hdiag : L.1 r r = 1 := by
        have h1 := congr_fun (congr_fun hmul r) r
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h1
        have hsum0 : ∑ k ∈ Finset.univ.erase r, L.1 r k * (L⁻¹).1 k r = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
          rcases lt_trichotomy k r with hlt | rfl | hgt
          · rw [(ih k.val (by omega) k rfl).2 r hlt, mul_zero]
          · exact absurd rfl hkr
          · rw [hL r k hgt, zero_mul]
        rw [hsum0, add_zero] at h1
        rcases hz2 (L.1 r r) with h0 | h1'
        · rw [h0, zero_mul] at h1; exact absurd h1 zero_ne_one
        · exact h1'
      refine ⟨hdiag, fun c hrc ↦ ?_⟩
      have h0 := congr_fun (congr_fun hmul r) c
      simp only [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_lt hrc)] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h0
      have hsum0 : ∑ k ∈ Finset.univ.erase r, L.1 r k * (L⁻¹).1 k c = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
        rcases lt_trichotomy k r with hlt | rfl | hgt
        · rw [(ih k.val (by omega) k rfl).2 c (hlt.trans hrc), mul_zero]
        · exact absurd rfl hkr
        · rw [hL r k hgt, zero_mul]
      rw [hsum0, add_zero, hdiag, one_mul] at h0
      exact h0
  exact ⟨fun r ↦ (main r.val r rfl).1, fun r c hrc ↦ (main r.val r rfl).2 c hrc⟩

/-- Every invertible matrix in $\mathrm{GL}_n(\mathbb{F}_2)$ admits a Bruhat / LUP factorization
$\mathbf{A} = \mathbf{L}_1 \mathbf{P}_\sigma \mathbf{L}_2$ with $\mathbf{L}_1, \mathbf{L}_2$
lower triangular and $\sigma \in S_n$. -/
theorem lup_decomposition_gl (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    ∃ (L₁ L₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (σ : Equiv.Perm (Fin n)),
      (∀ r c : Fin n, r < c → L₁.1 r c = 0) ∧
      (∀ r c : Fin n, r < c → L₂.1 r c = 0) ∧
      A = L₁ * permGLMatrix σ * L₂ := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ (L₁ L₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)),
        (∀ r c : Fin n, r < c → L₁.1 r c = 0) ∧
        (∀ r c : Fin n, r < c → L₂.1 r c = 0) ∧
        ColReduced k (L₁ * A * L₂) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, 1, fun r c hrc ↦ ?_, fun r c hrc ↦ ?_, fun x ↦ x, fun c hc ↦ ?_⟩
      · simp [ne_of_lt hrc]
      · simp [ne_of_lt hrc]
      · omega
    | succ k ih =>
      intro hk
      obtain ⟨L₁, L₂, hL₁, hL₂, piv, hpiv⟩ := ih (Nat.le_of_succ_le hk)
      let M := L₁ * A * L₂
      let m : Fin n := ⟨n - (k + 1), by omega⟩
      have hex_pivot : ∃ r : Fin n, M.1 r m = 1 := by
        by_contra hno
        push Not at hno
        have hcolm0 : ∀ r : Fin n, M.1 r m = 0 := fun r ↦ by
          rcases hz2 (M.1 r m) with h0 | h1
          · exact h0
          · exact absurd h1 (hno r)
        have hinv : (M⁻¹).1 * M.1 = 1 := Units.inv_mul M
        have h1 := congr_fun (congr_fun hinv m) m
        simp [Matrix.mul_apply, hcolm0] at h1
      let Sm : Finset (Fin n) := Finset.univ.filter fun r ↦ M.1 r m = 1
      have hSm : Sm.Nonempty := by
        rcases hex_pivot with ⟨r, hr⟩
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      let r₀ : Fin n := Sm.min' hSm
      have hr₀_val : M.1 r₀ m = 1 := (Finset.mem_filter.mp (Finset.min'_mem Sm hSm)).2
      have hr₀_min : ∀ r : Fin n, r < r₀ → M.1 r m = 0 := by
        intro r hlt
        rcases hz2 (M.1 r m) with h0 | h1
        · exact h0
        · have hle := Finset.min'_le Sm r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩)
          exact absurd hle (not_le_of_gt hlt)
      have hr₀_fresh : ∀ c : Fin n, m < c → r₀ ≠ piv c := by
        intro c hmc heq
        have hc_ge : n - k ≤ c.val := by simp [m, Fin.lt_def] at hmc; omega
        have hzero := (hpiv c hc_ge).2 m hmc
        rw [← heq, hr₀_val] at hzero
        exact one_ne_zero hzero
      let w : Fin n → ZMod 2 := fun c ↦ if c < m then M.1 r₀ c else 0
      have hw0 : w m = 0 := by simp [w]
      let E₂ := involutionGL (colAtElimMat m w) (colAtElimMat_mul_self m w hw0)
      have hE₂_lower : ∀ r c : Fin n, r < c → E₂.1 r c = 0 := by
        intro r c hrc
        simp only [E₂, involutionGL, colAtElimMat, Matrix.add_apply, Matrix.one_apply_ne
          (ne_of_lt hrc), Matrix.of_apply, zero_add, ite_eq_right_iff]
        rintro rfl
        simp [w, not_lt_of_gt hrc]
      let M₁ := M * E₂
      have hM₁_apply : ∀ r c : Fin n, M₁.1 r c = M.1 r c + M.1 r m * w c := by
        intro r c
        have hmul_eq : M₁.1 = M.1 + M.1 * Matrix.of (fun r' c' ↦ if r' = m then w c' else 0) := by
          simp only [M₁, E₂, involutionGL, colAtElimMat, Units.val_mul, Matrix.mul_add,
            Matrix.mul_one]
        rw [hmul_eq]
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
        have hrest : ∑ x ∈ Finset.univ.erase m, M.1 r x * (if x = m then w c else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
          simp [hxm]
        rw [hrest, add_zero]
        simp
      have hM₁_row_r₀ : ∀ c : Fin n, M₁.1 r₀ c = if c = m then 1 else 0 := by
        intro c
        rw [hM₁_apply, hr₀_val, one_mul]
        by_cases hcm : c = m
        · subst hcm; simp [hw0, hr₀_val]
        · simp only [hcm, ↓reduceIte]
          by_cases hlt : c < m
          · have htwo : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
            simp [w, hlt, htwo]
          · have hgt : m < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hcm)
            have hc_ge : n - k ≤ c.val := by simp [m, Fin.lt_def] at hgt; omega
            have hzero : M.1 r₀ c = 0 := by
              rw [(hpiv c hc_ge).1 r₀]
              simp [hr₀_fresh c hgt]
            simp [w, not_lt_of_gt hgt, hzero]
      have hM₁_ge_m : ∀ c : Fin n, m ≤ c → ∀ r : Fin n, M₁.1 r c = M.1 r c := by
        intro c hmc r
        rw [hM₁_apply]
        have hwc : w c = 0 := by simp [w, not_lt_of_ge hmc]
        rw [hwc, mul_zero, add_zero]
      let v : Fin n → ZMod 2 := fun r ↦ if r₀ < r then M₁.1 r m else 0
      have hv0 : v r₀ = 0 := by simp [v]
      let E₁ := involutionGL (rowAtElimMat r₀ v) (rowAtElimMat_mul_self r₀ v hv0)
      have hE₁_lower : ∀ r c : Fin n, r < c → E₁.1 r c = 0 := by
        intro r c hrc
        simp only [E₁, involutionGL, rowAtElimMat, Matrix.add_apply, Matrix.one_apply_ne
          (ne_of_lt hrc), Matrix.of_apply, zero_add, ite_eq_right_iff]
        rintro rfl
        simp [v, not_lt_of_gt hrc]
      let M₂ := E₁ * M₁
      have hM₂_apply : ∀ r c : Fin n, M₂.1 r c = M₁.1 r c + v r * M₁.1 r₀ c := by
        intro r c
        have hmul_eq :
        M₂.1 = M₁.1 + Matrix.of (fun r' c' ↦ if c' = r₀ then v r' else 0) * M₁.1 := by
          simp only [M₂, E₁, involutionGL, rowAtElimMat, Units.val_mul, Matrix.add_mul,
            Matrix.one_mul]
        rw [hmul_eq]
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
        have hrest : ∑ x ∈ Finset.univ.erase r₀, (if x = r₀ then v r else 0) * M₁.1 x c = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxr : x ≠ r₀ := (Finset.mem_erase.mp hx).1
          simp [hxr]
        rw [hrest, add_zero]
        simp
      refine ⟨E₁ * L₁, L₂ * E₂, isLowerTriangular_mul hE₁_lower hL₁,
        isLowerTriangular_mul hL₂ hE₂_lower,
        fun c ↦ if c = m then r₀ else piv c, ?_⟩
      have hM₂_eq : (E₁ * L₁) * A * (L₂ * E₂) = M₂ := by
        simp only [M₂, M₁, M]
        group
      rw [hM₂_eq]
      intro c hc_ge
      by_cases hcm : c = m
      · subst hcm
        simp only [↓reduceIte]
        refine ⟨fun r ↦ ?_, fun c' hc' ↦ ?_⟩
        · rw [hM₂_apply, hM₁_row_r₀ m]
          simp only [↓reduceIte, mul_one, hM₁_ge_m m le_rfl]
          by_cases hrr₀ : r = r₀
          · subst hrr₀; simp [hv0, hr₀_val]
          · simp only [hrr₀, ↓reduceIte]
            by_cases hlt : r₀ < r
            · have htwo : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
              simp only [v, hlt, ↓reduceIte, hM₁_ge_m m le_rfl r, htwo]
            · have hgt : r < r₀ := lt_of_le_of_ne (not_lt.mp hlt) hrr₀
              simp [v, not_lt_of_gt hgt, hr₀_min r hgt]
        · rw [hM₂_apply, hM₁_row_r₀ c']
          simp [ne_of_lt hc']
      · have hmc : m < c := by
          have hm_val : m.val = n - (k + 1) := rfl
          have hne_val : c.val ≠ m.val := fun h ↦ hcm (Fin.ext h)
          rw [Fin.lt_def]
          omega
        simp only [hcm, ↓reduceIte]
        have hc_ge' : n - k ≤ c.val := by simp [m, Fin.lt_def] at hmc; omega
        refine ⟨fun r ↦ ?_, fun c' hc' ↦ ?_⟩
        · rw [hM₂_apply, hM₁_row_r₀ c]
          simp only [hcm, ↓reduceIte, mul_zero, add_zero, hM₁_ge_m c (le_of_lt hmc) r]
          exact (hpiv c hc_ge').1 r
        · rw [hM₂_apply]
          have hpiv_m : M.1 (piv c) m = 0 := (hpiv c hc_ge').2 m hmc
          by_cases hc'm : c' = m
          · subst hc'm
            rw [hM₁_row_r₀ m]
            simp [v, hM₁_ge_m m le_rfl, hpiv_m]
          · rw [hM₁_row_r₀ c']
            simp only [hc'm, ↓reduceIte, mul_zero, add_zero, hM₁_apply, hpiv_m, zero_mul]
            exact (hpiv c hc_ge').2 c' hc'
  obtain ⟨L₁inv, L₂inv, hL₁inv, hL₂inv, piv, hpiv⟩ := hstep n le_rfl
  let P := L₁inv * A * L₂inv
  have hP_col : ∀ c : Fin n, ∀ r : Fin n, P.1 r c = if r = piv c then 1 else 0 :=
    fun c ↦ (hpiv c (by simp)).1
  have hpiv_inj : Function.Injective piv := by
    intro c₁ c₂ heq
    by_contra hne
    have hinvP : (P⁻¹).1 * P.1 = 1 := Units.inv_mul P
    have h1 := congr_fun (congr_fun hinvP c₂) c₁
    simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hne), hP_col, heq] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (piv c₂))] at h1
    have hrest : ∑ x ∈ Finset.univ.erase (piv c₂),
        (P⁻¹).1 c₂ x * (if x = piv c₂ then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxp : x ≠ piv c₂ := (Finset.mem_erase.mp hx).1
      simp [hxp]
    rw [hrest, add_zero] at h1
    simp only [↓reduceIte, mul_one] at h1
    have h2 := congr_fun (congr_fun hinvP c₂) c₂
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, hP_col] at h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (piv c₂)), hrest, add_zero] at h2
    simp only [↓reduceIte, mul_one] at h2
    rw [h1] at h2
    exact zero_ne_one h2
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective piv ((Fintype.bijective_iff_injective_and_card piv).mpr ⟨hpiv_inj, rfl⟩)
  have hP_eq : P = permGLMatrix σ := by
    ext r c
    simp [permGLMatrix_apply, hP_col, σ, eq_comm]
  refine ⟨L₁inv⁻¹, L₂inv⁻¹, σ,
    (lowerTriangular_inv L₁inv hL₁inv).2, (lowerTriangular_inv L₂inv hL₂inv).2, ?_⟩
  have hA_eq : A = L₁inv⁻¹ * P * L₂inv⁻¹ := by
    simp only [P]
    group
  rw [hA_eq, hP_eq]

/-- Equivalence with Mathlib's `Matrix.IsLowerTriangular` predicate. -/
theorem isLowerTriangular_iff_forall_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M.IsLowerTriangular ↔ ∀ r c : Fin n, r < c → M r c = 0 :=
  ⟨fun h _ _ hrc ↦ h hrc, fun h _ _ hrc ↦ h _ _ hrc⟩

end Papers.arxiv_2305_01214
