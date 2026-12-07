module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Becker, Holger Hermanns, "Stability
   Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)",
   arXiv:2606.24880, https://arxiv.org/abs/2606.24880. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.JordanForm.Basic
public import PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical
public import Papers.arxiv_2606_24880.CesaroBasis

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Cesàro Limits of Linear Projections of Matrix Powers via Jordan Normal Form

This module proves the exact necessary and sufficient condition for the Cesàro-averaged sequence
`(k + 1)⁻¹ • ∑_{i=0}^k L (B^i *ᵥ v)` to converge to a vector `y`, both for an arbitrary complex
Jordan normal form of `B` (`PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical`) and in the
diagonalizable eigenbasis case (`main.tex` Section 4, lines 736–845).

## Main definitions

* `Papers.arxiv_2606_24880.jordanDiagMatrix`: block-diagonal matrix placing `1` on the `d`-th
  superdiagonal of every Jordan block whose eigenvalue equals `λ`.
* `Papers.arxiv_2606_24880.jordanPairs`: finite set of `(λ, d)` pairs appearing in a Jordan
  block decomposition.

## Main results

* `Papers.arxiv_2606_24880.elemJordanBlock_pow_apply`: closed form for `(J_s(λ)^i) p q`.
* `Papers.arxiv_2606_24880.jordanBlockMatrix_pow_eq_sum`: expansion of `J^i` in terms of
  `jordanDiagMatrix`.
* `Papers.arxiv_2606_24880.tendsto_cesaro_linMap_pow_iff`: exact Jordan characterization of
  Cesàro convergence of `L (B^i *ᵥ v)`, grouping identical eigenvalues across blocks.
* `Papers.arxiv_2606_24880.tendsto_cesaro_linMap_pow_of_eigenbasis_iff`: diagonalizable
  specialization.
-/

public section

namespace Papers.arxiv_2606_24880

open Filter Topology
open scoped Matrix

private theorem tendsto_finset_sum_complex' {α : Type*} (s : Finset α) {f : α → ℕ → ℂ}
    {l : α → ℂ} (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Entry formula for powers of an elementary Jordan block:
`((elemJordanBlock s λ)^i) p q = if p ≤ q then choose(i, q - p) λ^{i - (q - p)} else 0`. -/
theorem elemJordanBlock_pow_apply (s : ℕ) (lam : ℂ) (i : ℕ) (p q : Fin s) :
    ((Matrix.elemJordanBlock s lam) ^ i) p q =
      if p.1 ≤ q.1 then (Nat.choose i (q.1 - p.1) : ℂ) * lam ^ (i - (q.1 - p.1)) else 0 := by
  induction i generalizing p q with
  | zero =>
    rw [pow_zero]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [Matrix.one_apply_ne hpq]
      split_ifs with hle
      · have hpos : 0 < q.1 - p.1 := by
          have : p.1 ≠ q.1 := fun h ↦ hpq (Fin.ext h)
          omega
        simp [Nat.choose_eq_zero_of_lt hpos]
      · rfl
  | succ i ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hsum : ∑ r : Fin s,
        Matrix.elemJordanBlock s lam p r * ((Matrix.elemJordanBlock s lam) ^ i) r q =
        lam * ((Matrix.elemJordanBlock s lam) ^ i) p q +
          if hp1 : p.1 + 1 < s then
            ((Matrix.elemJordanBlock s lam) ^ i) ⟨p.1 + 1, hp1⟩ q
          else 0 := by
      by_cases hp1 : p.1 + 1 < s
      · let p' : Fin s := ⟨p.1 + 1, hp1⟩
        have hpne : p ≠ p' := fun h ↦ by have := congrArg Fin.val h; dsimp [p'] at this; omega
        have hsub : ∑ r : Fin s,
            Matrix.elemJordanBlock s lam p r * ((Matrix.elemJordanBlock s lam) ^ i) r q =
            ∑ r ∈ ({p, p'} : Finset (Fin s)),
              Matrix.elemJordanBlock s lam p r * ((Matrix.elemJordanBlock s lam) ^ i) r q := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hnot ↦ ?_).symm
          have h1 : p ≠ r := fun h ↦ hnot (by simp [h])
          have h2 : r.1 ≠ p.1 + 1 := fun h ↦ hnot (by
            have hr : r = p' := Fin.ext h
            simp [hr])
          rw [Matrix.elemJordanBlock_apply_of_ne lam h1 h2, zero_mul]
        rw [hsub, Finset.sum_pair hpne, Matrix.elemJordanBlock_apply_diag,
          Matrix.elemJordanBlock_apply_superdiag lam (show p'.1 = p.1 + 1 from rfl), one_mul]
        simp [hp1, p']
      · rw [Finset.sum_eq_single p]
        · rw [Matrix.elemJordanBlock_apply_diag]
          simp [hp1]
        · intro r _ hrp
          have h2 : r.1 ≠ p.1 + 1 := fun h ↦ hp1 (h ▸ r.2)
          rw [Matrix.elemJordanBlock_apply_of_ne lam hrp.symm h2, zero_mul]
        · intro h; exact absurd (Finset.mem_univ p) h
    rw [hsum, ih p q]
    by_cases hle : p.1 ≤ q.1
    · simp only [hle, ↓reduceIte]
      by_cases heq : p.1 = q.1
      · rw [heq, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right, Nat.sub_zero,
          Nat.sub_zero, Nat.cast_one, one_mul, one_mul]
        have hsecond : (if hp1 : q.1 + 1 < s then
            ((Matrix.elemJordanBlock s lam) ^ i) ⟨q.1 + 1, hp1⟩ q else 0) = 0 := by
          split_ifs with hp1
          · rw [ih]; split_ifs with hle'
            · dsimp at hle'; omega
            · rfl
          · rfl
        rw [hsecond, add_zero, pow_succ']
      · have hlt : p.1 < q.1 := lt_of_le_of_ne hle heq
        have hp1 : p.1 + 1 < s := lt_of_le_of_lt hlt q.2
        simp only [hp1, ↓reduceDIte]
        rw [ih ⟨p.1 + 1, hp1⟩ q]
        have hle' : p.1 + 1 ≤ q.1 := hlt
        simp only [hle', ↓reduceIte]
        set d : ℕ := q.1 - (p.1 + 1) with hd_def
        have hd1 : q.1 - p.1 = d + 1 := by omega
        rw [hd1]
        by_cases hid : d ≤ i
        · by_cases hid1 : d + 1 ≤ i
          · have hsub1 : i + 1 - (d + 1) = i - d := by omega
            have hsub2 : i - d = (i - (d + 1)) + 1 := by omega
            rw [hsub1, Nat.choose_succ_succ i d, Nat.cast_add, add_mul, hsub2, pow_succ']
            ring
          · have hEqd : i = d := by omega
            subst hEqd
            simp
        · have hch1 : Nat.choose i (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hch2 : Nat.choose i d = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hch3 : Nat.choose (i + 1) (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hch1, hch2, hch3]
    · simp only [hle, ↓reduceIte, mul_zero, zero_add]
      split_ifs with hp1
      · rw [ih]; split_ifs with hle'
        · dsimp at hle'; omega
        · rfl
      · rfl

/-- Powers of `Matrix.jordanBlockMatrix` act blockwise on each Jordan block. -/
theorem jordanBlockMatrix_pow_apply_block_eq {k N : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = N) (i : ℕ) (b : Fin k) (r₁ r₂ : Fin (sizes b)) :
    ((Matrix.jordanBlockMatrix sizes eigs hsum) ^ i)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₁⟩)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₂⟩) =
      ((Matrix.elemJordanBlock (sizes b) (eigs b)) ^ i) r₁ r₂ := by
  let e := Matrix.jordanBlockIndexEquiv sizes hsum
  have hall : ∀ m : ℕ,
      (∀ (b : Fin k) (r₁ r₂ : Fin (sizes b)),
        ((Matrix.jordanBlockMatrix sizes eigs hsum) ^ m) (e ⟨b, r₁⟩) (e ⟨b, r₂⟩) =
          ((Matrix.elemJordanBlock (sizes b) (eigs b)) ^ m) r₁ r₂) ∧
      (∀ (b₁ b₂ : Fin k), b₁ ≠ b₂ → ∀ (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)),
        ((Matrix.jordanBlockMatrix sizes eigs hsum) ^ m) (e ⟨b₁, r₁⟩) (e ⟨b₂, r₂⟩) = 0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun b r₁ r₂ ↦ ?_, fun b₁ b₂ hb r₁ r₂ ↦ ?_⟩
      · simp only [pow_zero]
        by_cases h : r₁ = r₂
        · subst h; simp
        · have hne : e ⟨b, r₁⟩ ≠ e ⟨b, r₂⟩ := fun heq ↦ h (by
            have := e.injective heq
            exact eq_of_heq (Sigma.mk.inj_iff.mp this).2)
          rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne h]
      · rw [pow_zero, Matrix.one_apply_ne]
        intro heq
        exact hb (congrArg Sigma.fst (e.injective heq))
    | succ m ih =>
      refine ⟨fun b r₁ r₂ ↦ ?_, fun b₁ b₂ hb r₁ r₂ ↦ ?_⟩
      · rw [pow_succ', Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
        rw [Finset.sum_eq_single b]
        · rw [pow_succ', Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.jordanBlockMatrix_apply_block_eq, ih.1]
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [Matrix.jordanBlockMatrix_apply_block_ne _ _ _ hb'.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ b) h
      · rw [pow_succ', Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases h1 : b₁ = b'
        · subst h1
          rw [ih.2 b₁ b₂ hb, mul_zero]
        · rw [Matrix.jordanBlockMatrix_apply_block_ne _ _ _ h1, zero_mul]
  exact (hall i).1 b r₁ r₂

/-- Off-block entries of powers of `Matrix.jordanBlockMatrix` vanish. -/
theorem jordanBlockMatrix_pow_apply_block_ne {k N : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = N) (i : ℕ) {b₁ b₂ : Fin k} (hb : b₁ ≠ b₂)
    (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)) :
    ((Matrix.jordanBlockMatrix sizes eigs hsum) ^ i)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) = 0 := by
  let e := Matrix.jordanBlockIndexEquiv sizes hsum
  induction i generalizing b₁ r₁ with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro heq
    exact hb (congrArg Sigma.fst (e.injective heq))
  | succ i ih =>
    rw [pow_succ', Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : b₁ = b'
    · subst h1
      rw [ih hb, mul_zero]
    · rw [Matrix.jordanBlockMatrix_apply_block_ne _ _ _ h1, zero_mul]

/-- The matrix placing `1` on the `d`-th superdiagonal of every Jordan block whose eigenvalue
equals `lam`, and `0` elsewhere. -/
noncomputable def jordanDiagMatrix {k N : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = N) (lam : ℂ) (d : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  let _ := Classical.decEq ℂ
  let e := Matrix.jordanBlockIndexEquiv sizes hsum
  Matrix.of fun i j ↦
    if (e.symm i).1 = (e.symm j).1 ∧ eigs (e.symm i).1 = lam ∧
        (e.symm j).2.1 = (e.symm i).2.1 + d then 1 else 0

/-- Entry formula for `jordanDiagMatrix` in Jordan block coordinates. -/
theorem jordanDiagMatrix_apply_index {k N : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = N) (lam : ℂ) (d : ℕ) (b₁ b₂ : Fin k)
    (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)) :
    jordanDiagMatrix sizes eigs hsum lam d
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) =
      if b₁ = b₂ ∧ eigs b₁ = lam ∧ r₂.1 = r₁.1 + d then 1 else 0 := by
  classical
  unfold jordanDiagMatrix
  dsimp only [Matrix.of_apply]
  generalize hx₁ : (Matrix.jordanBlockIndexEquiv sizes hsum).symm
      (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩) = x₁
  generalize hx₂ : (Matrix.jordanBlockIndexEquiv sizes hsum).symm
      (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) = x₂
  rw [Equiv.symm_apply_apply] at hx₁ hx₂
  subst hx₁ hx₂
  simp

/-- Finite set of all `(eigenvalue, superdiagonal offset)` pairs appearing in a Jordan block
decomposition. -/
noncomputable def jordanPairs {k : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ) :
    Finset (ℂ × ℕ) :=
  let _ := Classical.decEq ℂ
  Finset.univ.biUnion fun b : Fin k ↦ (Finset.range (sizes b)).image fun d ↦ (eigs b, d)

/-- Exact expansion of `(jordanBlockMatrix sizes eigs hsum) ^ i` in terms of `jordanDiagMatrix`. -/
theorem jordanBlockMatrix_pow_eq_sum {k N : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = N) (i : ℕ) :
    (Matrix.jordanBlockMatrix sizes eigs hsum) ^ i =
      ∑ p ∈ jordanPairs sizes eigs,
        ((Nat.choose i p.2 : ℂ) * p.1 ^ (i - p.2)) • jordanDiagMatrix sizes eigs hsum p.1 p.2 := by
  classical
  ext row col
  obtain ⟨⟨b₁, r₁⟩, rfl⟩ := (Matrix.jordanBlockIndexEquiv sizes hsum).surjective row
  obtain ⟨⟨b₂, r₂⟩, rfl⟩ := (Matrix.jordanBlockIndexEquiv sizes hsum).surjective col
  rw [Matrix.sum_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [jordanBlockMatrix_pow_apply_block_eq, elemJordanBlock_pow_apply]
    by_cases hle : r₁.1 ≤ r₂.1
    · simp only [hle, ↓reduceIte]
      have hmem : (eigs b₁, r₂.1 - r₁.1) ∈ jordanPairs sizes eigs := by
        unfold jordanPairs
        refine Finset.mem_biUnion.mpr ⟨b₁, Finset.mem_univ b₁, ?_⟩
        refine Finset.mem_image.mpr ⟨r₂.1 - r₁.1, Finset.mem_range.mpr (by omega), rfl⟩
      symm
      rw [Finset.sum_eq_single (eigs b₁, r₂.1 - r₁.1)]
      · rw [Matrix.smul_apply, smul_eq_mul, jordanDiagMatrix_apply_index]
        have hcond : b₁ = b₁ ∧ eigs b₁ = eigs b₁ ∧ r₂.1 = r₁.1 + (r₂.1 - r₁.1) :=
          ⟨rfl, rfl, by omega⟩
        split_ifs with h
        · exact mul_one _
        · exact absurd hcond h
      · intro p _ hne
        rw [Matrix.smul_apply, smul_eq_mul, jordanDiagMatrix_apply_index]
        split_ifs with hcond
        · exfalso
          apply hne
          exact Prod.ext hcond.2.1.symm (by omega)
        · simp
      · intro h; exact absurd hmem h
    · simp only [hle, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, jordanDiagMatrix_apply_index]
      split_ifs with hcond
      · omega
      · simp
  · rw [jordanBlockMatrix_pow_apply_block_ne _ _ _ _ hb]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, jordanDiagMatrix_apply_index]
    split_ifs with hcond
    · exact absurd hcond.1 hb
    · simp

/-- `jordanDiagMatrix` vanishes whenever `(lam, d)` does not appear in `jordanPairs`. -/
theorem jordanDiagMatrix_eq_zero_of_notMem {k N : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = N) {lam : ℂ} {d : ℕ} (hnot : (lam, d) ∉ jordanPairs sizes eigs) :
    jordanDiagMatrix sizes eigs hsum lam d = 0 := by
  classical
  ext row col
  obtain ⟨⟨b₁, r₁⟩, rfl⟩ := (Matrix.jordanBlockIndexEquiv sizes hsum).surjective row
  obtain ⟨⟨b₂, r₂⟩, rfl⟩ := (Matrix.jordanBlockIndexEquiv sizes hsum).surjective col
  rw [Matrix.zero_apply, jordanDiagMatrix_apply_index]
  split_ifs with hcond
  · exfalso
    apply hnot
    unfold jordanPairs
    refine Finset.mem_biUnion.mpr ⟨b₁, Finset.mem_univ b₁, ?_⟩
    have hd_lt : d < sizes b₁ := by
      have hb : b₁ = b₂ := hcond.1
      subst hb
      have hr₂ : r₂.1 < sizes b₁ := r₂.2
      omega
    exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd_lt, Prod.ext hcond.2.1 rfl⟩
  · rfl

/-- **Main Jordan Cesàro Characterization**:
for any complex matrix `B = S * J * S⁻¹` in Jordan normal form, linear projection
`L : (Fin N → ℂ) →ₗ[ℂ] (Fin n → ℂ)`, vector `v`, and target `y`, the Cesàro average
`(k + 1)⁻¹ ∑_{i=0}^k L (B^i *ᵥ v)` converges to `y` if and only if every diverging
`(λ, d)`-component vanishes after applying `L` and the `(1, 0)`-component equals `y`. -/
theorem tendsto_cesaro_linMap_pow_iff {k N n : ℕ} {B S : Matrix (Fin N) (Fin N) ℂ}
    {sizes : Fin k → ℕ} {eigs : Fin k → ℂ} {hsum : ∑ b, sizes b = N}
    (hS : IsUnit S) (hJ : B = S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹)
    (L : (Fin N → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (v : Fin N → ℂ) (y : Fin n → ℂ) :
    Tendsto (fun t : ℕ ↦ ((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1), L ((B ^ i) *ᵥ v))
      atTop (𝓝 y) ↔
      (∀ (lam : ℂ) (d : ℕ), IsDivergingJordanPair lam d →
        L ((S * jordanDiagMatrix sizes eigs hsum lam d * S⁻¹) *ᵥ v) = 0) ∧
      L ((S * jordanDiagMatrix sizes eigs hsum 1 0 * S⁻¹) *ᵥ v) = y := by
  classical
  have hSdet : IsUnit S.det := hS.map Matrix.detMonoidHom
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hBpow : ∀ i : ℕ, B ^ i = S * (Matrix.jordanBlockMatrix sizes eigs hsum) ^ i * S⁻¹ := by
    intro i
    induction i with
    | zero =>
      simp [Matrix.mul_nonsing_inv S hSdet]
    | succ i ih =>
      rw [pow_succ, ih, hJ]
      calc S * Matrix.jordanBlockMatrix sizes eigs hsum ^ i * S⁻¹ *
            (S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹)
          = S * Matrix.jordanBlockMatrix sizes eigs hsum ^ i * (S⁻¹ * S) *
              Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹ := by simp [Matrix.mul_assoc]
        _ = S * (Matrix.jordanBlockMatrix sizes eigs hsum ^ i *
              Matrix.jordanBlockMatrix sizes eigs hsum) * S⁻¹ := by
            rw [hSinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = S * Matrix.jordanBlockMatrix sizes eigs hsum ^ (i + 1) * S⁻¹ := by rw [pow_succ]
  let P : Finset (ℂ × ℕ) := jordanPairs sizes eigs
  let P_div : Finset (ℂ × ℕ) := P.filter fun p ↦ IsDivergingJordanPair p.1 p.2
  let P_conv : Finset (ℂ × ℕ) := P.filter fun p ↦ ¬IsDivergingJordanPair p.1 p.2
  let w : ℂ × ℕ → Fin n → ℂ := fun p ↦
    L ((S * jordanDiagMatrix sizes eigs hsum p.1 p.2 * S⁻¹) *ᵥ v)
  have hces_eq : ∀ (t : ℕ) (r : Fin n),
      (((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1), L ((B ^ i) *ᵥ v)) r =
        ∑ p ∈ P, w p r * jordanCesaro p.1 p.2 t := by
    intro t r
    have hstep : ∀ i : ℕ, L ((B ^ i) *ᵥ v) r =
        ∑ p ∈ P, w p r * ((Nat.choose i p.2 : ℂ) * p.1 ^ (i - p.2)) := by
      intro i
      rw [hBpow i, jordanBlockMatrix_pow_eq_sum, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.sum_mulVec, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, map_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hstep]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [jordanCesaro_eq, ← Finset.mul_sum]
    ring
  have hconv_lim : ∀ r : Fin n,
      Tendsto (fun t : ℕ ↦ ∑ p ∈ P_conv, w p r * jordanCesaro p.1 p.2 t)
        atTop (𝓝 (w (1, 0) r)) := by
    intro r
    have hterm : ∀ p ∈ P_conv, Tendsto (fun t : ℕ ↦ w p r * jordanCesaro p.1 p.2 t)
        atTop (𝓝 (if p = (1, 0) then w (1, 0) r else 0)) := by
      intro p hp
      have hndiv : ¬IsDivergingJordanPair p.1 p.2 := (Finset.mem_filter.mp hp).2
      rw [isDivergingJordanPair_iff] at hndiv
      push Not at hndiv
      by_cases h10 : p = (1, 0)
      · subst h10
        simp [jordanCesaro_one_zero]
      · simp only [h10, ↓reduceIte]
        by_cases hlt : ‖p.1‖ < 1
        · simpa using (tendsto_jordanCesaro_zero_of_norm_lt_one hlt p.2).const_mul (w p r)
        · have hnorm1 : ‖p.1‖ = 1 := le_antisymm hndiv.1 (not_lt.mp hlt)
          have hd0 : p.2 = 0 := Nat.eq_zero_of_not_pos (not_le.mpr (hndiv.2 hnorm1))
          have hne1 : p.1 ≠ 1 := fun h1 ↦ h10 (Prod.ext h1 hd0)
          rw [hd0]
          simpa using
            (tendsto_jordanCesaro_zero_of_norm_eq_one_ne_one hnorm1 hne1).const_mul (w p r)
    have hsum := tendsto_finset_sum_complex' P_conv hterm
    have hval : ∑ p ∈ P_conv, (if p = (1, 0) then w (1, 0) r else 0) = w (1, 0) r := by
      by_cases hmem : (1, 0) ∈ P_conv
      · simp [hmem]
      · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
        have hnotP : (1, 0) ∉ P := by
          intro hP
          apply hmem
          refine Finset.mem_filter.mpr ⟨hP, ?_⟩
          rw [isDivergingJordanPair_iff]
          simp
        dsimp [w]
        rw [jordanDiagMatrix_eq_zero_of_notMem _ _ _ hnotP]
        simp
    rwa [hval] at hsum
  have hsplit : ∀ (t : ℕ) (r : Fin n),
      ∑ p ∈ P, w p r * jordanCesaro p.1 p.2 t =
        (∑ p ∈ P_div, w p r * jordanCesaro p.1 p.2 t) +
          (∑ p ∈ P_conv, w p r * jordanCesaro p.1 p.2 t) := fun t r ↦
    (Finset.sum_filter_add_sum_filter_not P (fun p ↦ IsDivergingJordanPair p.1 p.2) _).symm
  rw [tendsto_pi_nhds]
  constructor
  · intro hlim
    have hcoord : ∀ r : Fin n,
        (∀ p ∈ P_div, w p r = 0) ∧ y r - w (1, 0) r = 0 := by
      intro r
      have hr : Tendsto (fun t ↦ ∑ p ∈ P, w p r * jordanCesaro p.1 p.2 t) atTop (𝓝 (y r)) :=
        (hlim r).congr fun t ↦ hces_eq t r
      have hdiv_lim : Tendsto (fun t ↦ ∑ p ∈ P_div, w p r * jordanCesaro p.1 p.2 t)
          atTop (𝓝 (y r - w (1, 0) r)) := by
        have hsub := hr.sub (hconv_lim r)
        refine hsub.congr fun t ↦ ?_
        rw [hsplit t r, add_sub_cancel_right]
      exact jordanCesaro_linear_independence P_div
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) (fun p ↦ w p r) hdiv_lim
    refine ⟨fun lam d hdiv ↦ ?_, ?_⟩
    · ext r
      by_cases hmem : (lam, d) ∈ P
      · exact (hcoord r).1 (lam, d) (Finset.mem_filter.mpr ⟨hmem, hdiv⟩)
      · rw [jordanDiagMatrix_eq_zero_of_notMem _ _ _ hmem]
        simp
    · ext r
      exact (sub_eq_zero.mp (hcoord r).2).symm
  · rintro ⟨hvanish, hlim10⟩ r
    have hr : Tendsto (fun t ↦ ∑ p ∈ P, w p r * jordanCesaro p.1 p.2 t) atTop (𝓝 (y r)) := by
      have hdiv0 : ∀ t : ℕ, ∑ p ∈ P_div, w p r * jordanCesaro p.1 p.2 t = 0 := fun t ↦
        Finset.sum_eq_zero fun p hp ↦ by
          have hw0 : w p r = 0 := congrFun (hvanish p.1 p.2 (Finset.mem_filter.mp hp).2) r
          rw [hw0, zero_mul]
      have hc := hconv_lim r
      dsimp only [w] at hc
      rw [congrFun hlim10 r] at hc
      refine hc.congr fun t ↦ ?_
      rw [hsplit t r, hdiv0 t, zero_add]
    exact hr.congr fun t ↦ (hces_eq t r).symm

/-- **Diagonalizable Cesàro Characterization**:
if `B` has columns of `M` as eigenvectors with eigenvalues `lam j` and `v = M *ᵥ a`, then
`(k + 1)⁻¹ ∑_{i=0}^k L (B^i *ᵥ v)` converges to `y` if and only if for every `lam₀` with
`‖lam₀‖ > 1`, `∑_{j | lam j = lam₀} a j • L (M.col j) = 0`, and
`∑_{j | lam j = 1} a j • L (M.col j) = y` (`main.tex` lines 746–756, 792–801). -/
theorem tendsto_cesaro_linMap_pow_of_eigenbasis_iff {N n : ℕ}
    {B M : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ}
    (heig : ∀ j : Fin N, B *ᵥ M.col j = lam j • M.col j)
    (L : (Fin N → ℂ) →ₗ[ℂ] (Fin n → ℂ)) {v : Fin N → ℂ} {a : Fin N → ℂ}
    (hv : v = M *ᵥ a) (y : Fin n → ℂ) :
    Tendsto (fun t : ℕ ↦ ((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1), L ((B ^ i) *ᵥ v))
      atTop (𝓝 y) ↔
      (∀ lam₀ : ℂ, 1 < ‖lam₀‖ →
        ∑ j : Fin N with lam j = lam₀, a j • L (M.col j) = 0) ∧
      ∑ j : Fin N with lam j = 1, a j • L (M.col j) = y := by
  classical
  have hBpow_col : ∀ (i : ℕ) (j : Fin N), (B ^ i) *ᵥ M.col j = (lam j ^ i) • M.col j := by
    intro i j
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig j, smul_smul, pow_succ',
        mul_comm]
  have hv_sum : v = ∑ j : Fin N, a j • M.col j := by
    rw [hv]
    ext r
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  let vals : Finset ℂ := Finset.univ.image lam
  let cvec : ℂ → Fin n → ℂ := fun lam₀ ↦ ∑ j : Fin N with lam j = lam₀, a j • L (M.col j)
  have hces_eq : ∀ (t : ℕ) (r : Fin n),
      (((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1), L ((B ^ i) *ᵥ v)) r =
        ∑ lam₀ ∈ vals, cvec lam₀ r * jordanCesaro lam₀ 0 t := by
    intro t r
    have hstep : ∀ i : ℕ, L ((B ^ i) *ᵥ v) r = ∑ lam₀ ∈ vals, cvec lam₀ r * lam₀ ^ i := by
      intro i
      rw [hv_sum, Matrix.mulVec_sum, map_sum, Finset.sum_apply]
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := vals) (g := lam)
        (f := fun j : Fin N ↦ L ((B ^ i) *ᵥ (a j • M.col j)) r)
        (fun j _ ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun lam₀ _ ↦ ?_
      dsimp [cvec]
      rw [Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlj : lam j = lam₀ := (Finset.mem_filter.mp hj).2
      rw [Matrix.mulVec_smul, hBpow_col i j, hlj, map_smul, map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hstep]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam₀ _ ↦ ?_
    rw [jordanCesaro_eq]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, ← Finset.mul_sum]
    ring
  let V_div : Finset ℂ := vals.filter fun lam₀ ↦ 1 < ‖lam₀‖
  let V_conv : Finset ℂ := vals.filter fun lam₀ ↦ ¬(1 < ‖lam₀‖)
  have hconv_lim : ∀ r : Fin n,
      Tendsto (fun t : ℕ ↦ ∑ lam₀ ∈ V_conv, cvec lam₀ r * jordanCesaro lam₀ 0 t)
        atTop (𝓝 (cvec 1 r)) := by
    intro r
    have hterm : ∀ lam₀ ∈ V_conv, Tendsto (fun t : ℕ ↦ cvec lam₀ r * jordanCesaro lam₀ 0 t)
        atTop (𝓝 (if lam₀ = 1 then cvec 1 r else 0)) := by
      intro lam₀ hlam₀
      have hle : ‖lam₀‖ ≤ 1 := not_lt.mp (Finset.mem_filter.mp hlam₀).2
      by_cases h1 : lam₀ = 1
      · subst h1; simp [jordanCesaro_one_zero]
      · simp only [h1, ↓reduceIte]
        by_cases hlt : ‖lam₀‖ < 1
        · simpa using (tendsto_jordanCesaro_zero_of_norm_lt_one hlt 0).const_mul (cvec lam₀ r)
        · have heq1 : ‖lam₀‖ = 1 := le_antisymm hle (not_lt.mp hlt)
          simpa using (tendsto_jordanCesaro_zero_of_norm_eq_one_ne_one heq1 h1).const_mul
            (cvec lam₀ r)
    have hsum := tendsto_finset_sum_complex' V_conv hterm
    have hval : ∑ lam₀ ∈ V_conv, (if lam₀ = 1 then cvec 1 r else 0) = cvec 1 r := by
      by_cases hmem : (1 : ℂ) ∈ V_conv
      · simp [hmem]
      · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
        have hnot : (1 : ℂ) ∉ vals := fun hv' ↦ hmem (Finset.mem_filter.mpr ⟨hv', by simp⟩)
        dsimp [cvec]
        rw [Finset.sum_apply]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlj : lam j = 1 := (Finset.mem_filter.mp hj).2
        exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hlj⟩) hnot
    rwa [hval] at hsum
  have hsplit : ∀ (t : ℕ) (r : Fin n),
      ∑ lam₀ ∈ vals, cvec lam₀ r * jordanCesaro lam₀ 0 t =
        (∑ lam₀ ∈ V_div, cvec lam₀ r * jordanCesaro lam₀ 0 t) +
          (∑ lam₀ ∈ V_conv, cvec lam₀ r * jordanCesaro lam₀ 0 t) := fun t r ↦
    (Finset.sum_filter_add_sum_filter_not vals (fun lam₀ ↦ 1 < ‖lam₀‖) _).symm
  rw [tendsto_pi_nhds]
  constructor
  · intro hlim
    have hcoord : ∀ r : Fin n, (∀ lam₀ ∈ V_div, cvec lam₀ r = 0) ∧ y r - cvec 1 r = 0 := by
      intro r
      have hr : Tendsto (fun t ↦ ∑ lam₀ ∈ vals, cvec lam₀ r * jordanCesaro lam₀ 0 t)
          atTop (𝓝 (y r)) := (hlim r).congr fun t ↦ hces_eq t r
      have hdiv_lim : Tendsto (fun t ↦ ∑ lam₀ ∈ V_div, cvec lam₀ r * jordanCesaro lam₀ 0 t)
          atTop (𝓝 (y r - cvec 1 r)) := by
        refine (hr.sub (hconv_lim r)).congr fun t ↦ ?_
        rw [hsplit t r, add_sub_cancel_right]
      let S_div : Finset (ℂ × ℕ) := V_div.image fun lam₀ ↦ (lam₀, 0)
      have hS_lim : Tendsto (fun t ↦ ∑ p ∈ S_div, cvec p.1 r * jordanCesaro p.1 p.2 t)
          atTop (𝓝 (y r - cvec 1 r)) := by
        refine hdiv_lim.congr fun t ↦ ?_
        exact (Finset.sum_image
          (f := fun p : ℂ × ℕ ↦ cvec p.1 r * jordanCesaro p.1 p.2 t)
          (g := fun lam₀ : ℂ ↦ (lam₀, 0))
          fun _ _ _ _ h ↦ congrArg Prod.fst h).symm
      have hind := jordanCesaro_linear_independence S_div
        (fun p hp ↦ by
          rcases Finset.mem_image.mp hp with ⟨lam₀, hlam₀, rfl⟩
          exact (isDivergingJordanPair_iff lam₀ 0).mpr (Or.inl (Finset.mem_filter.mp hlam₀).2))
        (fun p ↦ cvec p.1 r) hS_lim
      exact ⟨fun lam₀ hlam₀ ↦ hind.1 (lam₀, 0) (Finset.mem_image.mpr ⟨lam₀, hlam₀, rfl⟩), hind.2⟩
    refine ⟨fun lam₀ hgt ↦ ?_, ?_⟩
    · ext r
      by_cases hmem : lam₀ ∈ vals
      · exact (hcoord r).1 lam₀ (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
      · dsimp [cvec]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩) hmem
    · ext r
      exact (sub_eq_zero.mp (hcoord r).2).symm
  · rintro ⟨hvanish, hlim1⟩ r
    have hr : Tendsto (fun t ↦ ∑ lam₀ ∈ vals, cvec lam₀ r * jordanCesaro lam₀ 0 t)
        atTop (𝓝 (y r)) := by
      have hdiv0 : ∀ t : ℕ, ∑ lam₀ ∈ V_div, cvec lam₀ r * jordanCesaro lam₀ 0 t = 0 := fun t ↦
        Finset.sum_eq_zero fun lam₀ hlam₀ ↦ by
          have hc0 : cvec lam₀ r = 0 :=
            congrFun (hvanish lam₀ (Finset.mem_filter.mp hlam₀).2) r
          rw [hc0, zero_mul]
      have hc := hconv_lim r
      dsimp only [cvec] at hc
      rw [congrFun hlim1 r] at hc
      refine hc.congr fun t ↦ ?_
      rw [hsplit t r, hdiv0 t, zero_add]
    exact hr.congr fun t ↦ (hces_eq t r).symm

end Papers.arxiv_2606_24880
