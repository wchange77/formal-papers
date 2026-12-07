module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Eigenvalues and
   Singular Values of Dual Quaternion Matrices", arXiv:2111.12211,
   https://arxiv.org/abs/2111.12211. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.SVD
public import Papers.arxiv_2111_12211.Defs
public import Papers.arxiv_2111_12211.PerfectHermitian

import PaperLib.LinearAlgebra.Quaternion.SingularValue
import Mathlib.Analysis.Real.Sqrt

/-!
# Section 6: Singular Value Decomposition of a Dual Quaternion Matrix

This module formalizes Section 6 of Liqun Qi and Ziyan Luo, *Eigenvalues and Singular Values of
Dual Quaternion Matrices* (`arXiv:2111.12211`), under standard Lean axioms.

## Main results

* `le_of_isPartiallyUnitary`, `exists_unitary_ext_partiallyUnitary`: every partially unitary
  `m × r` dual quaternion matrix satisfies `r ≤ m` and extends to an `m × m` dual quaternion
  unitary matrix.
* `dualQuat_svd_unique`: uniqueness of the appreciable rank `r`, rank `t`, and antitone singular
  value tuple `μ` in any dual quaternion singular value decomposition.
* `thm_6_1`: existence and uniqueness of the singular value decomposition
  `Vhatᴴ * B * Uhat = rectDiagonal m n μ` of any `m × n` dual quaternion matrix `B` (Theorem 6.1).
* `dualQuatSingularValues`, `dualQuatAppreciableRank`, `dualQuatRank`: canonical singular values,
  appreciable rank, and rank of a dual quaternion matrix, with full uniqueness API.
* `prop_6_2`: the appreciable rank of `B` equals the division-ring rank of its standard part
  `B_st` (Proposition 6.2).
* `prop_6_3`: for any partially unitary `P : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`, both the appreciable
  rank and the rank of `P` equal `n` (Proposition 6.3).
-/

public section

namespace Papers.arxiv_2111_12211

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

/-! ### Private Algebraic and Block-Matrix Helpers -/

/-- The positive square root `dualSqrt` is antitone on dual numbers with positive standard parts. -/
private theorem leLex_dualSqrt_of_leLex {a b : ℝ[ε]} (ha : 0 < a.fst) (hb : 0 < b.fst)
    (hab : DualNumber.leLex b a) : DualNumber.leLex (dualSqrt b) (dualSqrt a) := by
  rw [DualNumber.leLex_def] at hab ⊢
  rw [fst_dualSqrt_of_pos ha, fst_dualSqrt_of_pos hb,
    snd_dualSqrt_of_pos ha, snd_dualSqrt_of_pos hb]
  rcases hab with hlt | ⟨heq, hsnd⟩
  · exact Or.inl (Real.sqrt_lt_sqrt hb.le hlt)
  · right
    refine ⟨by rw [heq], ?_⟩
    rw [heq]
    have hpos : 0 < 2 * Real.sqrt a.fst := by positivity
    exact div_le_div_of_nonneg_right hsnd hpos.le

/-- Standard part of `rectDiagonal m n` of dual-number entries. -/
private theorem quatDualFst_rectDiagonal_coe {m n r : ℕ} (d : Fin r → ℝ[ε]) :
    Matrix.quatDualFst (Matrix.rectDiagonal m n (fun k ↦ (d k : ℍ[ℝ[ε]]))) =
      Matrix.rectDiagonal m n (fun k ↦ ((d k).fst : ℍ[ℝ])) := by
  apply Matrix.ext; intro i j
  rw [Matrix.quatDualFst_apply, ← dqSt_def]
  by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
  · rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ h.1 h.2,
      Matrix.rectDiagonal_apply_same _ _ _ _ _ h.1 h.2, dqSt_coe]
  · simp only [Matrix.rectDiagonal_def, Matrix.of_apply, dite_eq_right h, dqSt_zero]

/-- Infinitesimal part of `rectDiagonal m n` of dual-number entries. -/
private theorem quatDualSnd_rectDiagonal_coe {m n r : ℕ} (d : Fin r → ℝ[ε]) :
    Matrix.quatDualSnd (Matrix.rectDiagonal m n (fun k ↦ (d k : ℍ[ℝ[ε]]))) =
      Matrix.rectDiagonal m n (fun k ↦ ((d k).snd : ℍ[ℝ])) := by
  apply Matrix.ext; intro i j
  rw [Matrix.quatDualSnd_apply, ← dqInf_def]
  by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
  · rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ h.1 h.2,
      Matrix.rectDiagonal_apply_same _ _ _ _ _ h.1 h.2, dqInf_coe]
  · simp only [Matrix.rectDiagonal_def, Matrix.of_apply, dite_eq_right h, dqInf_zero]

/-- Truncating `rectDiagonal` at `t ≤ r` leaves the matrix unchanged if entries from `t` vanish. -/
private theorem rectDiagonal_eq_take {m n r t : ℕ} (ht : t ≤ r) {R : Type*} [Zero R]
    (d : Fin r → R) (hd0 : ∀ k : Fin r, t ≤ k.1 → d k = 0) :
    Matrix.rectDiagonal m n d =
      Matrix.rectDiagonal m n (fun k : Fin t ↦ d ⟨k.1, lt_of_lt_of_le k.2 ht⟩) := by
  apply Matrix.ext; intro i j
  by_cases hij : (i : ℕ) = (j : ℕ)
  · by_cases hit : (i : ℕ) < t
    · have hir : (i : ℕ) < r := lt_of_lt_of_le hit ht
      rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ hij hir,
        Matrix.rectDiagonal_apply_same _ _ _ _ _ hij hit]
    · rw [Matrix.rectDiagonal_apply_of_ge _ _ _ (Nat.le_of_not_lt hit)]
      by_cases hir : (i : ℕ) < r
      · rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ hij hir]
        exact hd0 ⟨i.1, hir⟩ (Nat.le_of_not_lt hit)
      · rw [Matrix.rectDiagonal_apply_of_ge _ _ _ (Nat.le_of_not_lt hir)]
  · rw [Matrix.rectDiagonal_apply_ne _ _ _ hij, Matrix.rectDiagonal_apply_ne _ _ _ hij]

/-- Block splitting equivalence `Fin r ⊕ Fin (n - r) ≃ Fin n` for `r ≤ n`. -/
private def finSplitEquiv {r n : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))

@[simp]
private theorem finSplitEquiv_inl {r n : ℕ} (hr : r ≤ n) (i : Fin r) :
    (finSplitEquiv hr (Sum.inl i) : ℕ) = i.1 := by
  simp [finSplitEquiv]

private theorem finSplitEquiv_inl_eq_castLE {r n : ℕ} (hr : r ≤ n) (i : Fin r) :
    finSplitEquiv hr (Sum.inl i) = Fin.castLE hr i :=
  Fin.ext (by simp)

@[simp]
private theorem finSplitEquiv_inr {r n : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    (finSplitEquiv hr (Sum.inr j) : ℕ) = r + j.1 := by
  simp [finSplitEquiv]

/-- Matrix multiplication commutes with reindexing along matching middle equivalences. -/
private theorem reindex_mul {m₁ m₂ p₁ p₂ n₁ n₂ : Type*} [Fintype p₁] [Fintype p₂]
    {R : Type*} [NonUnitalNonAssocSemiring R]
    (e₁ : m₁ ≃ m₂) (e₂ : p₁ ≃ p₂) (e₃ : n₁ ≃ n₂)
    (A : Matrix m₁ p₁ R) (B : Matrix p₁ n₁ R) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e₂.symm.sum_comp]

/-- Reindexing the identity matrix by the same equivalence on rows and columns gives `1`. -/
private theorem reindex_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    {R : Type*} [Zero R] [One R] (e : m ≃ n) :
    Matrix.reindex e e (1 : Matrix m m R) = 1 := by
  apply Matrix.ext; intro i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Conjugate transpose of a column-concatenated block matrix `fromCols A B`. -/
private theorem fromCols_conjTranspose {m n₁ n₂ : Type*} {R : Type*} [Star R]
    (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    (Matrix.fromCols A B)ᴴ = Matrix.fromRows Aᴴ Bᴴ := by
  apply Matrix.ext; intro i j
  cases i with
  | inl a => simp [Matrix.conjTranspose_apply]
  | inr b => simp [Matrix.conjTranspose_apply]

/-- Left unitary identity `Uᴴ * U = 1`. -/
private theorem unitary_h_mul {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Semiring R] [StarRing R]
    {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).1

/-- Right unitary identity `U * Uᴴ = 1`. -/
private theorem unitary_mul_h {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Semiring R] [StarRing R]
    {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2

/-- A nonzero real scalar embeds as a nonzero quaternion. -/
private theorem coe_real_quat_ne_zero {x : ℝ} (hx : x ≠ 0) : (x : ℍ[ℝ]) ≠ 0 := by
  intro h
  have hre := congrArg QuaternionAlgebra.re h
  simp only [QuaternionAlgebra.re_zero] at hre
  exact hx hre

/-- Unitary matrix over `ℍ[ℝ]` is a unit in the matrix ring. -/
private theorem isUnit_of_mem_unitary_quat {n : ℕ} {U : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) : IsUnit U :=
  (Matrix.isUnit_iff_exists_eq_one_mul U).mpr ⟨Uᴴ, unitary_h_mul hU⟩

/-- Embedding a quaternion unitary matrix as a dual quaternion unitary matrix. -/
private theorem quatDualMk_zero_mem_unitary {n : ℕ} {W : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hW : W ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    Matrix.quatDualMk W 0 ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := by
  rw [Matrix.mem_unitary_quatDual_iff, Matrix.quatDualFst_quatDualMk,
    Matrix.quatDualSnd_quatDualMk, Matrix.conjTranspose_zero, Matrix.mul_zero]
  exact ⟨hW, zero_mem _⟩

/-- Block diagonal matrix `diag(I_r, W)` on `Fin n` for `r ≤ n`. -/
private def blockDiagOne {r n : ℕ} (hr : r ≤ n) {R : Type*} [Zero R] [One R]
    (W : Matrix (Fin (n - r)) (Fin (n - r)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.reindex (finSplitEquiv hr) (finSplitEquiv hr)
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 W)

/-- `blockDiagOne hr W` is unitary whenever `W` is unitary. -/
private theorem blockDiagOne_mem_unitary {r n : ℕ} (hr : r ≤ n)
    {W : Matrix (Fin (n - r)) (Fin (n - r)) ℍ[ℝ[ε]]}
    (hW : W ∈ unitary (Matrix (Fin (n - r)) (Fin (n - r)) ℍ[ℝ[ε]])) :
    blockDiagOne hr W ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := by
  rw [mem_unitary_dualQuat_iff_conjTranspose_mul]
  dsimp only [blockDiagOne]
  rw [Matrix.conjTranspose_reindex, reindex_mul, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  have hWL : Wᴴ * W = 1 := unitary_h_mul hW
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hWL, Matrix.fromBlocks_one,
    reindex_one]

/-- If `Aᴴ * A = 0` for a quaternion matrix `A`, then `A = 0`. -/
private theorem quat_eq_zero_of_conjTranspose_mul_self {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ]} (hA : Aᴴ * A = 0) : A = 0 := by
  apply Matrix.ext; intro i j
  let v : Fin m → ℍ[ℝ] := fun k ↦ A k j
  have hv : star v ⬝ᵥ v = 0 := by
    have hjj := congrFun (congrFun hA j) j
    simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hjj
  have hv0 : v = 0 := (quat_star_dotProduct_self_eq_zero_iff v).mp hv
  exact congrFun hv0 i

/-- The `divRingRank` of a rectangular diagonal quaternion matrix with `r ≤ min m n` nonzero
initial diagonal entries and zeros thereafter equals `r`. -/
private theorem divRingRank_rectDiagonal_prefix_nonzero {m n r : ℕ} (hr : r ≤ min m n)
    {d : Fin (min m n) → ℍ[ℝ]}
    (hpos : ∀ k : Fin (min m n), k.1 < r → d k ≠ 0)
    (hzero : ∀ k : Fin (min m n), r ≤ k.1 → d k = 0) :
    (Matrix.rectDiagonal m n d).divRingRank = r := by
  have hrm : r ≤ m := le_trans hr (min_le_left m n)
  have hrn : r ≤ n := le_trans hr (min_le_right m n)
  have hle : (Matrix.rectDiagonal m n d).divRingRank ≤ r := by
    let P : Matrix (Fin m) (Fin r) ℍ[ℝ] := Matrix.rectDiagonal m r (fun _ : Fin r ↦ (1 : ℍ[ℝ]))
    let Q : Matrix (Fin r) (Fin n) ℍ[ℝ] :=
      Matrix.rectDiagonal r n (fun k : Fin r ↦ d ⟨k.1, lt_of_lt_of_le k.2 hr⟩)
    have hPQ : Matrix.rectDiagonal m n d = P * Q := by
      have hmul := Matrix.rectDiagonal_mul_rectDiagonal m r n
        (fun _ : Fin r ↦ (1 : ℍ[ℝ])) (fun k : Fin r ↦ d ⟨k.1, lt_of_lt_of_le k.2 hr⟩)
      simp only [one_mul] at hmul
      rw [hmul]
      exact rectDiagonal_eq_take hr d hzero
    rw [hPQ]
    exact le_trans (Matrix.divRingRank_mul_le_left P Q)
      (by simpa [Fintype.card_fin] using Matrix.divRingRank_le_card_cols P)
  have hge : r ≤ (Matrix.rectDiagonal m n d).divRingRank := by
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < r
    have hcard : s.card = r := by
      have hbij : (Finset.univ : Finset (Fin r)).card = s.card := by
        refine Finset.card_bij (fun a _ ↦ ⟨a.1, lt_of_lt_of_le a.2 hrn⟩) ?_ ?_ ?_
        · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
        · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (fun x : Fin n ↦ x.1) h)
        · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simpa using hbij.symm
    have hli : LinearIndependent ℍ[ℝ]ᵐᵒᵖ (fun j : s ↦ (Matrix.rectDiagonal m n d).col j.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hjr : j.1.1 < r := (Finset.mem_filter.mp j.2).2
      have hjm : j.1.1 < m := lt_of_lt_of_le hjr hrm
      have hmin : j.1.1 < min m n := lt_of_lt_of_le hjr hr
      let row : Fin m := ⟨j.1.1, hjm⟩
      have heval := congrFun hc row
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply,
        MulOpposite.smul_eq_mul_unop] at heval
      rw [Finset.sum_eq_single j] at heval
      · rw [Matrix.rectDiagonal_apply_same m n d row j.1 rfl hmin] at heval
        have hdne : d ⟨j.1.1, hmin⟩ ≠ 0 := hpos ⟨j.1.1, hmin⟩ hjr
        have hzero_unop : MulOpposite.unop (c j) = 0 :=
          (mul_eq_zero.mp heval).resolve_left hdne
        exact MulOpposite.unop_injective (by simpa using hzero_unop)
      · intro k _ hkj
        have hne : (row : ℕ) ≠ (k.1 : ℕ) := fun h ↦ hkj (Subtype.ext (Fin.ext h.symm))
        rw [Matrix.rectDiagonal_apply_ne _ _ _ hne, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [← hcard]
    exact Matrix.card_le_divRingRank_of_linearIndependent_cols _ hli
  exact le_antisymm hle hge

/-! ### Partially Unitary Extension for Dual Quaternion Matrices -/

/-- Any partially unitary `m × r` dual quaternion matrix satisfies `r ≤ m`. -/
theorem le_of_isPartiallyUnitary {m r : ℕ} {V₁ : Matrix (Fin m) (Fin r) ℍ[ℝ[ε]]}
    (hV₁ : IsPartiallyUnitary V₁) : r ≤ m := by
  rw [isPartiallyUnitary_iff] at hV₁
  have hst : (Matrix.quatDualFst V₁)ᴴ * Matrix.quatDualFst V₁ = 1 := by
    have h := congrArg Matrix.quatDualFst hV₁
    rwa [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_one] at h
  have h1 : r = ((Matrix.quatDualFst V₁)ᴴ * Matrix.quatDualFst V₁).divRingRank := by
    rw [hst, Matrix.divRingRank_one, Fintype.card_fin]
  have h2 : ((Matrix.quatDualFst V₁)ᴴ * Matrix.quatDualFst V₁).divRingRank ≤
      (Matrix.quatDualFst V₁).divRingRank :=
    Matrix.divRingRank_mul_le_right _ _
  have h3 : (Matrix.quatDualFst V₁).divRingRank ≤ m := by
    simpa [Fintype.card_fin] using Matrix.divRingRank_le_card_rows (Matrix.quatDualFst V₁)
  omega

/-- Every partially unitary `m × r` dual quaternion matrix `V₁` extends to an `m × m` dual
quaternion unitary matrix `V` whose first `r` columns coincide with `V₁`. -/
theorem exists_unitary_ext_partiallyUnitary {m r : ℕ} {V₁ : Matrix (Fin m) (Fin r) ℍ[ℝ[ε]]}
    (hV₁ : IsPartiallyUnitary V₁) :
    ∃ (hrm : r ≤ m) (V : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]),
      V ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
      ∀ (i : Fin m) (j : Fin r), V i (Fin.castLE hrm j) = V₁ i j := by
  have hrm : r ≤ m := le_of_isPartiallyUnitary hV₁
  rw [isPartiallyUnitary_iff] at hV₁
  let A₁ : Matrix (Fin m) (Fin r) ℍ[ℝ] := Matrix.quatDualFst V₁
  let B₁ : Matrix (Fin m) (Fin r) ℍ[ℝ] := Matrix.quatDualSnd V₁
  have hA₁_gram : A₁ᴴ * A₁ = 1 := by
    have h := congrArg Matrix.quatDualFst hV₁
    simpa [A₁, Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose,
      Matrix.quatDualFst_one] using h
  have hAB₁ : A₁ᴴ * B₁ + B₁ᴴ * A₁ = 0 := by
    have h := congrArg Matrix.quatDualSnd hV₁
    simpa [A₁, B₁, Matrix.quatDualSnd_mul, Matrix.quatDualSnd_conjTranspose,
      Matrix.quatDualFst_conjTranspose, Matrix.quatDualSnd_one] using h
  have horth : ∀ a b : Fin r, star (A₁.col a) ⬝ᵥ A₁.col b = if a = b then 1 else 0 := by
    intro a b
    have hab := congrFun (congrFun hA₁_gram a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply,
      Matrix.one_apply, dotProduct] using hab
  obtain ⟨U₀, hU₀⟩ := Matrix.exists_quatUnitary_ext_orthonormal hrm (fun a ↦ A₁.col a) horth
  have hU₀_cols : ∀ (i : Fin m) (j : Fin r), U₀.1 i (Fin.castLE hrm j) = A₁ i j := by
    intro i j
    have hj := congrFun (hU₀ j) i
    simpa [Matrix.mulVec_single, Matrix.col_apply] using hj
  let A₂ : Matrix (Fin m) (Fin (m - r)) ℍ[ℝ] :=
    Matrix.of fun i j ↦ U₀.1 i (finSplitEquiv hrm (Sum.inr j))
  have hU₀_split : U₀.1 * Matrix.reindex (Equiv.refl (Fin m)) (finSplitEquiv hrm).symm 1 =
      U₀.1.submatrix id (finSplitEquiv hrm) := by
    apply Matrix.ext; intro i j
    simp [Matrix.mul_apply, Matrix.reindex_apply, Matrix.one_apply]
  have hA₁₂ : A₁ᴴ * A₂ = 0 := by
    apply Matrix.ext; intro a b
    have hL : U₀.1ᴴ * U₀.1 = 1 := (Unitary.mem_iff.mp U₀.2).1
    have hne : Fin.castLE hrm a ≠ finSplitEquiv hrm (Sum.inr b) := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castLE, finSplitEquiv_inr] at hv
      omega
    have h0 := congrFun (congrFun hL (Fin.castLE hrm a)) (finSplitEquiv hrm (Sum.inr b))
    rw [Matrix.one_apply_ne hne] at h0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, A₂, hU₀_cols] using h0
  have hA₂₁ : A₂ᴴ * A₁ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose A₁, ← Matrix.conjTranspose_mul, hA₁₂,
      Matrix.conjTranspose_zero]
  have hA₂₂ : A₂ᴴ * A₂ = 1 := by
    apply Matrix.ext; intro a b
    have hL : U₀.1ᴴ * U₀.1 = 1 := (Unitary.mem_iff.mp U₀.2).1
    have h0 := congrFun (congrFun hL (finSplitEquiv hrm (Sum.inr a)))
      (finSplitEquiv hrm (Sum.inr b))
    have hiff : finSplitEquiv hrm (Sum.inr a) = finSplitEquiv hrm (Sum.inr b) ↔ a = b := by
      constructor
      · intro h; exact Sum.inr.inj ((finSplitEquiv hrm).injective h)
      · rintro rfl; rfl
    simp only [Matrix.one_apply, hiff] at h0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, A₂, Matrix.one_apply] using h0
  let B₂ : Matrix (Fin m) (Fin (m - r)) ℍ[ℝ] := -(A₁ * B₁ᴴ * A₂)
  let V₂ : Matrix (Fin m) (Fin (m - r)) ℍ[ℝ[ε]] := Matrix.quatDualMk A₂ B₂
  have hV₁₂ : V₁ᴴ * V₂ = 0 := by
    apply Matrix.ext_quatDual
    · rw [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_zero]
      simpa [V₂, A₁] using hA₁₂
    · rw [Matrix.quatDualSnd_mul, Matrix.quatDualSnd_conjTranspose,
        Matrix.quatDualFst_conjTranspose, Matrix.quatDualSnd_zero]
      simp only [V₂, Matrix.quatDualFst_quatDualMk, Matrix.quatDualSnd_quatDualMk]
      change A₁ᴴ * B₂ + B₁ᴴ * A₂ = 0
      dsimp only [B₂]
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA₁_gram, Matrix.one_mul,
        neg_add_cancel]
  have hV₂₁ : V₂ᴴ * V₁ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose V₁, ← Matrix.conjTranspose_mul, hV₁₂,
      Matrix.conjTranspose_zero]
  have hV₂₂ : V₂ᴴ * V₂ = 1 := by
    apply Matrix.ext_quatDual
    · rw [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_one]
      simpa [V₂] using hA₂₂
    · rw [Matrix.quatDualSnd_mul, Matrix.quatDualSnd_conjTranspose,
        Matrix.quatDualFst_conjTranspose, Matrix.quatDualSnd_one]
      simp only [V₂, Matrix.quatDualFst_quatDualMk, Matrix.quatDualSnd_quatDualMk]
      have hterm1 : A₂ᴴ * B₂ = 0 := by
        dsimp only [B₂]
        rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA₂₁, Matrix.zero_mul,
          Matrix.zero_mul, neg_zero]
      have hterm2 : B₂ᴴ * A₂ = 0 := by
        rw [← Matrix.conjTranspose_conjTranspose A₂, ← Matrix.conjTranspose_mul, hterm1,
          Matrix.conjTranspose_zero]
      rw [hterm1, hterm2, add_zero]
  let V : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] :=
    Matrix.reindex (Equiv.refl (Fin m)) (finSplitEquiv hrm) (Matrix.fromCols V₁ V₂)
  have hV_unit : V ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) := by
    rw [mem_unitary_dualQuat_iff_conjTranspose_mul]
    dsimp only [V]
    rw [Matrix.conjTranspose_reindex, reindex_mul]
    have hprod : (Matrix.fromCols V₁ V₂)ᴴ * Matrix.fromCols V₁ V₂ = 1 := by
      rw [fromCols_conjTranspose, Matrix.fromRows_mul_fromCols, hV₁, hV₁₂, hV₂₁, hV₂₂,
        Matrix.fromBlocks_one]
    rw [hprod, reindex_one]
  refine ⟨hrm, V, hV_unit, fun i j ↦ ?_⟩
  have hcast : Fin.castLE hrm j = finSplitEquiv hrm (Sum.inl j) := by
    apply Fin.ext; simp
  rw [hcast]
  dsimp only [V]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  simp [Matrix.fromCols_apply_inl]

/-! ### Theorem 6.1: Uniqueness and Existence of Dual Quaternion SVD -/

/-- Uniqueness of the appreciable rank `r`, rank `t`, and antitone singular value tuple `μ` in any
singular value decomposition of a dual quaternion matrix `B` (uniqueness part of Theorem 6.1). -/
theorem dualQuat_svd_unique {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]}
    {V₁ V₂ : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {U₁ U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    {r₁ t₁ r₂ t₂ : ℕ} {μ₁ μ₂ : Fin (min m n) → ℝ[ε]}
    (hV₁ : V₁ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hU₁ : U₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hV₂ : V₂ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hr₁ : r₁ ≤ t₁) (ht₁ : t₁ ≤ min m n) (hr₂ : r₂ ≤ t₂) (ht₂ : t₂ ≤ min m n)
    (hanti₁ : Antitone (DualNumber.toLexProd ∘ μ₁))
    (hanti₂ : Antitone (DualNumber.toLexProd ∘ μ₂))
    (hpart₁ : ∀ k : Fin (min m n),
      (k.1 < r₁ → IsAppreciableDual (μ₁ k) ∧ DualNumber.ltLex 0 (μ₁ k)) ∧
      (r₁ ≤ k.1 ∧ k.1 < t₁ → IsInfinitesimalDual (μ₁ k) ∧ DualNumber.ltLex 0 (μ₁ k)) ∧
      (t₁ ≤ k.1 → μ₁ k = 0))
    (hpart₂ : ∀ k : Fin (min m n),
      (k.1 < r₂ → IsAppreciableDual (μ₂ k) ∧ DualNumber.ltLex 0 (μ₂ k)) ∧
      (r₂ ≤ k.1 ∧ k.1 < t₂ → IsInfinitesimalDual (μ₂ k) ∧ DualNumber.ltLex 0 (μ₂ k)) ∧
      (t₂ ≤ k.1 → μ₂ k = 0))
    (hB₁ : V₁ᴴ * B * U₁ = Matrix.rectDiagonal m n (fun k ↦ (μ₁ k : ℍ[ℝ[ε]])))
    (hB₂ : V₂ᴴ * B * U₂ = Matrix.rectDiagonal m n (fun k ↦ (μ₂ k : ℍ[ℝ[ε]]))) :
    r₁ = r₂ ∧ t₁ = t₂ ∧ μ₁ = μ₂ := by
  have hr₁_le : r₁ ≤ min m n := le_trans hr₁ ht₁
  have hr₂_le : r₂ ≤ min m n := le_trans hr₂ ht₂
  have hr₁_n : r₁ ≤ n := le_trans hr₁_le (min_le_right m n)
  have hr₂_n : r₂ ≤ n := le_trans hr₂_le (min_le_right m n)
  have hr₁_m : r₁ ≤ m := le_trans hr₁_le (min_le_left m n)
  -- Step 1: Identify `r₁ = r₂` and the appreciable singular values via `Bᴴ * B` and Theorem 5.1.
  let d₁ : Fin n → ℝ[ε] := fun j ↦
    if h : j.1 < min m n then μ₁ ⟨j.1, h⟩ * μ₁ ⟨j.1, h⟩ else 0
  let d₂ : Fin n → ℝ[ε] := fun j ↦
    if h : j.1 < min m n then μ₂ ⟨j.1, h⟩ * μ₂ ⟨j.1, h⟩ else 0
  have hsq_eq : ∀ (r t : ℕ) (μ : Fin (min m n) → ℝ[ε])
      (V : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (U : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]),
      V ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) →
      r ≤ t → t ≤ min m n →
      Antitone (DualNumber.toLexProd ∘ μ) →
      (∀ k : Fin (min m n),
        (k.1 < r → IsAppreciableDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
        (r ≤ k.1 ∧ k.1 < t → IsInfinitesimalDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
        (t ≤ k.1 → μ k = 0)) →
      Vᴴ * B * U = Matrix.rectDiagonal m n (fun k ↦ (μ k : ℍ[ℝ[ε]])) →
      let d : Fin n → ℝ[ε] := fun j ↦
        if h : j.1 < min m n then μ ⟨j.1, h⟩ * μ ⟨j.1, h⟩ else 0
      Antitone (DualNumber.toLexProd ∘ d) ∧
      Uᴴ * (Bᴴ * B) * U = Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ[ε]])) ∧
      (∀ j : Fin n, (j.1 < r → 0 < (d j).fst) ∧ (r ≤ j.1 → d j = 0)) := by
    intro r t μ V U hV hrt ht hanti hpart hB d
    have hμ_part : ∀ j : Fin n, (j.1 < r → 0 < (d j).fst) ∧ (r ≤ j.1 → d j = 0) := by
      intro j
      constructor
      · intro hj
        have hmin : j.1 < min m n := lt_of_lt_of_le hj (le_trans hrt ht)
        have hpos : 0 < (μ ⟨j.1, hmin⟩).fst :=
          (isAppreciable_and_zero_ltLex_iff _).mp ((hpart ⟨j.1, hmin⟩).1 hj)
        simp only [d, dite_eq_left hmin, fst_mul]
        positivity
      · intro hj
        by_cases hmin : j.1 < min m n
        · simp only [d, dite_eq_left hmin]
          by_cases hjt : j.1 < t
          · have h0 : (μ ⟨j.1, hmin⟩).fst = 0 :=
              ((isInfinitesimal_and_zero_ltLex_iff _).mp ((hpart ⟨j.1, hmin⟩).2.1 ⟨hj, hjt⟩)).1
            apply TrivSqZeroExt.ext <;> simp [h0]
          · rw [(hpart ⟨j.1, hmin⟩).2.2 (Nat.le_of_not_lt hjt), zero_mul]
        · simp only [d, dite_eq_right hmin]
    have hd_anti : Antitone (DualNumber.toLexProd ∘ d) := by
      intro i j hij
      rw [Function.comp_apply, Function.comp_apply, DualNumber.toLexProd_le_iff]
      by_cases hjr : j.1 < r
      · have hir : i.1 < r := lt_of_le_of_lt hij hjr
        have him : i.1 < min m n := lt_of_lt_of_le hir (le_trans hrt ht)
        have hjm : j.1 < min m n := lt_of_lt_of_le hjr (le_trans hrt ht)
        have hpi : 0 < (μ ⟨i.1, him⟩).fst :=
          (isAppreciable_and_zero_ltLex_iff _).mp ((hpart ⟨i.1, him⟩).1 hir)
        have hpj : 0 < (μ ⟨j.1, hjm⟩).fst :=
          (isAppreciable_and_zero_ltLex_iff _).mp ((hpart ⟨j.1, hjm⟩).1 hjr)
        have hle : DualNumber.leLex (μ ⟨j.1, hjm⟩) (μ ⟨i.1, him⟩) :=
          (DualNumber.toLexProd_le_iff _ _).mp (hanti (Fin.le_def.mpr hij))
        simp only [d, dite_eq_left him, dite_eq_left hjm]
        rw [DualNumber.leLex_def] at hle ⊢
        rcases hle with hlt | ⟨heq, hsnd⟩
        · exact Or.inl (by simp only [fst_mul]; nlinarith)
        · right
          refine ⟨by simp [heq], ?_⟩
          simp only [DualNumber.snd_mul, heq]
          nlinarith
      · rw [(hμ_part j).2 (Nat.le_of_not_lt hjr)]
        by_cases hir : i.1 < r
        · exact (DualNumber.zero_leLex_iff _).mpr (Or.inl ((hμ_part i).1 hir))
        · rw [(hμ_part i).2 (Nat.le_of_not_lt hir)]
          exact DualNumber.leLex_refl 0
    have hdiag : Uᴴ * (Bᴴ * B) * U = Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ[ε]])) := by
      have hVV : V * Vᴴ = 1 := (Unitary.mem_iff.mp hV).2
      have hprod : (Vᴴ * B * U)ᴴ * (Vᴴ * B * U) = Uᴴ * (Bᴴ * B) * U := by
        calc
          (Vᴴ * B * U)ᴴ * (Vᴴ * B * U)
              = (Uᴴ * (Bᴴ * V)) * (Vᴴ * B * U) := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
          _ = Uᴴ * (Bᴴ * (V * Vᴴ) * B) * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * (Bᴴ * B) * U := by rw [hVV, Matrix.mul_one]
      rw [← hprod, hB, Matrix.conjTranspose_rectDiagonal_mul_rectDiagonal]
      congr 1; funext j
      by_cases hmin : j.1 < min m n
      · have hjm : j.1 < m := lt_of_lt_of_le hmin (min_le_left m n)
        simp only [d, dite_eq_left hmin, dite_eq_left (And.intro hjm hmin),
          Quaternion.star_coe, Quaternion.coe_mul]
      · have hnot : ¬ (j.1 < m ∧ j.1 < min m n) := fun h ↦ hmin h.2
        simp only [d, dite_eq_right hmin, dite_eq_right hnot, Quaternion.coe_zero]
    exact ⟨hd_anti, hdiag, hμ_part⟩
  obtain ⟨hd₁_anti, hdiag₁, hpart_d₁⟩ := hsq_eq r₁ t₁ μ₁ V₁ U₁ hV₁ hr₁ ht₁ hanti₁ hpart₁ hB₁
  obtain ⟨hd₂_anti, hdiag₂, hpart_d₂⟩ := hsq_eq r₂ t₂ μ₂ V₂ U₂ hV₂ hr₂ ht₂ hanti₂ hpart₂ hB₂
  obtain ⟨_, r₀, d₀, _, _, _, _, _, huniq₅⟩ := thm_5_1 B
  have h1 := huniq₅ U₁ r₁ d₁ hU₁ hr₁_n hd₁_anti hdiag₁ hpart_d₁
  have h2 := huniq₅ U₂ r₂ d₂ hU₂ hr₂_n hd₂_anti hdiag₂ hpart_d₂
  have hr_eq : r₁ = r₂ := h1.1.trans h2.1.symm
  have hd_eq : d₁ = d₂ := h1.2.trans h2.2.symm
  subst hr_eq
  have hμ_app : ∀ k : Fin (min m n), k.1 < r₁ → μ₁ k = μ₂ k := by
    intro k hk
    have hkn : k.1 < n := lt_of_lt_of_le k.2 (min_le_right m n)
    have hsq := congrFun hd_eq ⟨k.1, hkn⟩
    simp only [d₁, d₂, dite_eq_left k.2] at hsq
    have hp₁ : 0 < (μ₁ k).fst := (isAppreciable_and_zero_ltLex_iff _).mp ((hpart₁ k).1 hk)
    have hp₂ : 0 < (μ₂ k).fst := (isAppreciable_and_zero_ltLex_iff _).mp ((hpart₂ k).1 hk)
    exact eq_of_sq_eq_of_fst_pos hp₁ hp₂ hsq
  -- Step 2: Identify the infinitesimal singular values via block decoupling of `P * S₁ = S₂ * Q`.
  let P : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := V₂ᴴ * V₁
  let Q : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := U₂ᴴ * U₁
  have hP_unit : P ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :=
    Submonoid.mul_mem _ (Unitary.star_mem hV₂) hV₁
  have hQ_unit : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) :=
    Submonoid.mul_mem _ (Unitary.star_mem hU₂) hU₁
  let S₁ : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := Matrix.rectDiagonal m n (fun k ↦ (μ₁ k : ℍ[ℝ[ε]]))
  let S₂ : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := Matrix.rectDiagonal m n (fun k ↦ (μ₂ k : ℍ[ℝ[ε]]))
  have hPQ_rel : P * S₁ = S₂ * Q := by
    have hV₁_mul : V₁ * V₁ᴴ = 1 := unitary_mul_h hV₁
    have hU₂_mul : U₂ * U₂ᴴ = 1 := unitary_mul_h hU₂
    calc
      P * S₁ = V₂ᴴ * (V₁ * V₁ᴴ) * B * U₁ := by
        simp only [P, S₁, ← hB₁, Matrix.mul_assoc]
      _ = V₂ᴴ * B * U₁ := by rw [hV₁_mul, Matrix.mul_one]
      _ = V₂ᴴ * B * (U₂ * U₂ᴴ) * U₁ := by rw [hU₂_mul, Matrix.mul_one]
      _ = S₂ * Q := by simp only [S₂, Q, ← hB₂, Matrix.mul_assoc]
  let Pst : Matrix (Fin m) (Fin m) ℍ[ℝ] := Matrix.quatDualFst P
  let Qst : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.quatDualFst Q
  have hPst_unit : Pst ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) :=
    (Matrix.mem_unitary_quatDual_iff P).mp hP_unit |>.1
  have hQst_unit : Qst ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
    (Matrix.mem_unitary_quatDual_iff Q).mp hQ_unit |>.1
  have hPst_L : Pstᴴ * Pst = 1 := unitary_h_mul hPst_unit
  have hQst_R : Qst * Qstᴴ = 1 := unitary_mul_h hQst_unit
  have hst_rel : Pst * Matrix.quatDualFst S₁ = Matrix.quatDualFst S₂ * Qst := by
    have h := congrArg Matrix.quatDualFst hPQ_rel
    simpa [Pst, Qst, Matrix.quatDualFst_mul] using h
  have hfst_zero_of_ge : ∀ (μ : Fin (min m n) → ℝ[ε]) (t : ℕ),
      (∀ k : Fin (min m n),
        (k.1 < r₁ → IsAppreciableDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
        (r₁ ≤ k.1 ∧ k.1 < t → IsInfinitesimalDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
        (t ≤ k.1 → μ k = 0)) →
      ∀ k : Fin (min m n), r₁ ≤ k.1 → (μ k).fst = 0 := by
    intro μ t hpart k hk
    by_cases hkt : k.1 < t
    · exact ((isInfinitesimal_and_zero_ltLex_iff _).mp ((hpart k).2.1 ⟨hk, hkt⟩)).1
    · rw [(hpart k).2.2 (Nat.le_of_not_lt hkt)]; rfl
  -- Show `Pst` is block diagonal: `Pst i j = 0` for `i ≥ r₁, j < r₁`, hence also `i < r₁, j ≥ r₁`.
  have hPst_21 : ∀ (i : Fin m) (j : Fin m), r₁ ≤ i.1 → j.1 < r₁ → Pst i j = 0 := by
    intro i j hi hj
    have hjn : j.1 < n := lt_of_lt_of_le hj hr₁_n
    have hjmin : j.1 < min m n := lt_of_lt_of_le hj hr₁_le
    have hent := congrFun (congrFun hst_rel i) ⟨j.1, hjn⟩
    rw [quatDualFst_rectDiagonal_coe, quatDualFst_rectDiagonal_coe, Matrix.mul_apply,
      Matrix.mul_apply] at hent
    have hL : ∑ x : Fin m, Pst i x * Matrix.rectDiagonal m n (fun k ↦ ((μ₁ k).fst : ℍ[ℝ])) x
        ⟨j.1, hjn⟩ = Pst i j * ((μ₁ ⟨j.1, hjmin⟩).fst : ℍ[ℝ]) := by
      rw [Finset.sum_eq_single j]
      · rw [Matrix.rectDiagonal_apply_same m n _ j ⟨j.1, hjn⟩ rfl hjmin]
      · intro x _ hxj
        rw [Matrix.rectDiagonal_apply_ne m n _ (fun h ↦ hxj (Fin.ext h)), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have hR : ∑ x : Fin n, Matrix.rectDiagonal m n (fun k ↦ ((μ₂ k).fst : ℍ[ℝ])) i x *
        Qst x ⟨j.1, hjn⟩ = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hix : (i : ℕ) = (x : ℕ)
      · by_cases himin : (i : ℕ) < min m n
        · rw [Matrix.rectDiagonal_apply_same m n _ i x hix himin,
            hfst_zero_of_ge μ₂ t₂ hpart₂ ⟨i.1, himin⟩ hi]
          simp
        · rw [Matrix.rectDiagonal_apply_of_ge m n _ (Nat.le_of_not_lt himin), zero_mul]
      · rw [Matrix.rectDiagonal_apply_ne m n _ hix, zero_mul]
    rw [hL, hR] at hent
    have hμne : ((μ₁ ⟨j.1, hjmin⟩).fst : ℍ[ℝ]) ≠ 0 := by
      have hpos : 0 < (μ₁ ⟨j.1, hjmin⟩).fst :=
        (isAppreciable_and_zero_ltLex_iff _).mp ((hpart₁ ⟨j.1, hjmin⟩).1 hj)
      exact coe_real_quat_ne_zero hpos.ne'
    exact (mul_eq_zero.mp hent).resolve_right hμne
  have hQst_12 : ∀ (i : Fin n) (j : Fin n), i.1 < r₁ → r₁ ≤ j.1 → Qst i j = 0 := by
    intro i j hi hj
    have him : i.1 < m := lt_of_lt_of_le hi hr₁_m
    have himin : i.1 < min m n := lt_of_lt_of_le hi hr₁_le
    have hent := congrFun (congrFun hst_rel ⟨i.1, him⟩) j
    rw [quatDualFst_rectDiagonal_coe, quatDualFst_rectDiagonal_coe, Matrix.mul_apply,
      Matrix.mul_apply] at hent
    have hL : ∑ x : Fin m, Pst ⟨i.1, him⟩ x *
        Matrix.rectDiagonal m n (fun k ↦ ((μ₁ k).fst : ℍ[ℝ])) x j = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxj : (x : ℕ) = (j : ℕ)
      · by_cases hxmin : (x : ℕ) < min m n
        · have hxge : r₁ ≤ (x : ℕ) := by omega
          rw [Matrix.rectDiagonal_apply_same m n _ x j hxj hxmin,
            hfst_zero_of_ge μ₁ t₁ hpart₁ ⟨x.1, hxmin⟩ hxge]
          simp
        · rw [Matrix.rectDiagonal_apply_of_ge m n _ (Nat.le_of_not_lt hxmin), mul_zero]
      · rw [Matrix.rectDiagonal_apply_ne m n _ hxj, mul_zero]
    have hR : ∑ x : Fin n, Matrix.rectDiagonal m n (fun k ↦ ((μ₂ k).fst : ℍ[ℝ])) ⟨i.1, him⟩ x *
        Qst x j = ((μ₂ ⟨i.1, himin⟩).fst : ℍ[ℝ]) * Qst i j := by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.rectDiagonal_apply_same m n _ ⟨i.1, him⟩ i rfl himin]
      · intro x _ hxi
        rw [Matrix.rectDiagonal_apply_ne m n _ (fun h ↦ hxi (Fin.ext h.symm)), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hL, hR] at hent
    have hμne : ((μ₂ ⟨i.1, himin⟩).fst : ℍ[ℝ]) ≠ 0 := by
      have hpos : 0 < (μ₂ ⟨i.1, himin⟩).fst :=
        (isAppreciable_and_zero_ltLex_iff _).mp ((hpart₂ ⟨i.1, himin⟩).1 hi)
      exact coe_real_quat_ne_zero hpos.ne'
    exact (mul_eq_zero.mp hent.symm).resolve_left hμne
  -- Extract lower-right unitary blocks `P₂₂` and `Q₂₂`.
  let P₁₁ : Matrix (Fin r₁) (Fin r₁) ℍ[ℝ] :=
    Matrix.of fun i j ↦ Pst (Fin.castLE hr₁_m i) (Fin.castLE hr₁_m j)
  let P₁₂ : Matrix (Fin r₁) (Fin (m - r₁)) ℍ[ℝ] :=
    Matrix.of fun i j ↦ Pst (Fin.castLE hr₁_m i) (finSplitEquiv hr₁_m (Sum.inr j))
  let P₂₂ : Matrix (Fin (m - r₁)) (Fin (m - r₁)) ℍ[ℝ] :=
    Matrix.of fun i j ↦ Pst (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_m (Sum.inr j))
  have hP₁₁_L : P₁₁ᴴ * P₁₁ = 1 := by
    apply Matrix.ext; intro a b
    have hL := congrFun (congrFun hPst_L (Fin.castLE hr₁_m a)) (Fin.castLE hr₁_m b)
    rw [Matrix.mul_apply, ← (finSplitEquiv hr₁_m).sum_comp, Fintype.sum_sum_type] at hL
    have h2 : ∑ x : Fin (m - r₁),
        Pstᴴ (Fin.castLE hr₁_m a) (finSplitEquiv hr₁_m (Sum.inr x)) *
          Pst (finSplitEquiv hr₁_m (Sum.inr x)) (Fin.castLE hr₁_m b) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hPst_21 _ _ (by simp) b.2, mul_zero]
    rw [h2, add_zero] at hL
    have hiff : Fin.castLE hr₁_m a = Fin.castLE hr₁_m b ↔ a = b :=
      ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin m ↦ x.1) h), fun h ↦ by rw [h]⟩
    simp only [Matrix.one_apply, hiff, finSplitEquiv_inl_eq_castLE] at hL
    simpa [P₁₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hL
  have hP₁₁_R : P₁₁ * P₁₁ᴴ = 1 := (Matrix.mul_eq_one_iff_eq_one_mul _ _).mp hP₁₁_L
  have hP₁₂_zero : P₁₂ = 0 := by
    have hprod : P₁₁ᴴ * P₁₂ = 0 := by
      apply Matrix.ext; intro a b
      have hL := congrFun (congrFun hPst_L (Fin.castLE hr₁_m a))
        (finSplitEquiv hr₁_m (Sum.inr b))
      have hne : Fin.castLE hr₁_m a ≠ finSplitEquiv hr₁_m (Sum.inr b) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      rw [Matrix.one_apply_ne hne, Matrix.mul_apply, ← (finSplitEquiv hr₁_m).sum_comp,
        Fintype.sum_sum_type] at hL
      have h2 : ∑ x : Fin (m - r₁),
          Pstᴴ (Fin.castLE hr₁_m a) (finSplitEquiv hr₁_m (Sum.inr x)) *
            Pst (finSplitEquiv hr₁_m (Sum.inr x)) (finSplitEquiv hr₁_m (Sum.inr b)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [Matrix.conjTranspose_apply, hPst_21 _ _ (by simp) a.2, star_zero, zero_mul]
      rw [h2, add_zero] at hL
      simp only [finSplitEquiv_inl_eq_castLE] at hL
      simpa [P₁₁, P₁₂, Matrix.mul_apply, Matrix.conjTranspose_apply] using hL
    calc
      P₁₂ = 1 * P₁₂ := (Matrix.one_mul P₁₂).symm
      _ = P₁₁ * (P₁₁ᴴ * P₁₂) := by rw [← Matrix.mul_assoc, hP₁₁_R]
      _ = 0 := by rw [hprod, Matrix.mul_zero]
  have hP₂₂_unit : P₂₂ ∈ unitary (Matrix (Fin (m - r₁)) (Fin (m - r₁)) ℍ[ℝ]) := by
    have hL : P₂₂ᴴ * P₂₂ = 1 := by
      apply Matrix.ext; intro a b
      have h0 := congrFun (congrFun hPst_L (finSplitEquiv hr₁_m (Sum.inr a)))
        (finSplitEquiv hr₁_m (Sum.inr b))
      rw [Matrix.mul_apply, ← (finSplitEquiv hr₁_m).sum_comp, Fintype.sum_sum_type] at h0
      have h1 : ∑ x : Fin r₁,
          Pstᴴ (finSplitEquiv hr₁_m (Sum.inr a)) (finSplitEquiv hr₁_m (Sum.inl x)) *
            Pst (finSplitEquiv hr₁_m (Sum.inl x)) (finSplitEquiv hr₁_m (Sum.inr b)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hcast : finSplitEquiv hr₁_m (Sum.inl x) = Fin.castLE hr₁_m x := by
          apply Fin.ext; simp
        have hx : Pst (finSplitEquiv hr₁_m (Sum.inl x)) (finSplitEquiv hr₁_m (Sum.inr b)) = 0 := by
          rw [hcast]
          exact congrFun (congrFun hP₁₂_zero x) b
        rw [hx, mul_zero]
      rw [h1, zero_add] at h0
      have hiff : finSplitEquiv hr₁_m (Sum.inr a) = finSplitEquiv hr₁_m (Sum.inr b) ↔ a = b :=
        ⟨fun h ↦ Sum.inr.inj ((finSplitEquiv hr₁_m).injective h), fun h ↦ by rw [h]⟩
      simp only [Matrix.one_apply, hiff] at h0
      simpa [P₂₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h0
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    exact ⟨hL, (Matrix.mul_eq_one_iff_eq_one_mul _ _).mp hL⟩
  let Q₁₁ : Matrix (Fin r₁) (Fin r₁) ℍ[ℝ] :=
    Matrix.of fun i j ↦ Qst (Fin.castLE hr₁_n i) (Fin.castLE hr₁_n j)
  let Q₂₁ : Matrix (Fin (n - r₁)) (Fin r₁) ℍ[ℝ] :=
    Matrix.of fun i j ↦ Qst (finSplitEquiv hr₁_n (Sum.inr i)) (Fin.castLE hr₁_n j)
  let Q₂₂ : Matrix (Fin (n - r₁)) (Fin (n - r₁)) ℍ[ℝ] :=
    Matrix.of fun i j ↦ Qst (finSplitEquiv hr₁_n (Sum.inr i)) (finSplitEquiv hr₁_n (Sum.inr j))
  have hQ₁₁_R : Q₁₁ * Q₁₁ᴴ = 1 := by
    apply Matrix.ext; intro a b
    have hR := congrFun (congrFun hQst_R (Fin.castLE hr₁_n a)) (Fin.castLE hr₁_n b)
    rw [Matrix.mul_apply, ← (finSplitEquiv hr₁_n).sum_comp, Fintype.sum_sum_type] at hR
    have h2 : ∑ x : Fin (n - r₁),
        Qst (Fin.castLE hr₁_n a) (finSplitEquiv hr₁_n (Sum.inr x)) *
          Qstᴴ (finSplitEquiv hr₁_n (Sum.inr x)) (Fin.castLE hr₁_n b) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hQst_12 _ _ a.2 (by simp), zero_mul]
    rw [h2, add_zero] at hR
    have hiff : Fin.castLE hr₁_n a = Fin.castLE hr₁_n b ↔ a = b :=
      ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.1) h), fun h ↦ by rw [h]⟩
    simp only [Matrix.one_apply, hiff, finSplitEquiv_inl_eq_castLE] at hR
    simpa [Q₁₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hR
  have hQ₁₁_L : Q₁₁ᴴ * Q₁₁ = 1 := (Matrix.mul_eq_one_iff_eq_one_mul _ _).mpr hQ₁₁_R
  have hQ₂₁_zero : Q₂₁ = 0 := by
    have hprod : Q₂₁ * Q₁₁ᴴ = 0 := by
      apply Matrix.ext; intro a b
      have hR := congrFun (congrFun hQst_R (finSplitEquiv hr₁_n (Sum.inr a)))
        (Fin.castLE hr₁_n b)
      have hne : finSplitEquiv hr₁_n (Sum.inr a) ≠ Fin.castLE hr₁_n b := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      rw [Matrix.one_apply_ne hne, Matrix.mul_apply, ← (finSplitEquiv hr₁_n).sum_comp,
        Fintype.sum_sum_type] at hR
      have h2 : ∑ x : Fin (n - r₁),
          Qst (finSplitEquiv hr₁_n (Sum.inr a)) (finSplitEquiv hr₁_n (Sum.inr x)) *
            Qstᴴ (finSplitEquiv hr₁_n (Sum.inr x)) (Fin.castLE hr₁_n b) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [Matrix.conjTranspose_apply,
          hQst_12 (Fin.castLE hr₁_n b) (finSplitEquiv hr₁_n (Sum.inr x)) b.2 (by simp),
          star_zero, mul_zero]
      rw [h2, add_zero] at hR
      simp only [finSplitEquiv_inl_eq_castLE] at hR
      simpa [Q₁₁, Q₂₁, Matrix.mul_apply, Matrix.conjTranspose_apply] using hR
    calc
      Q₂₁ = Q₂₁ * 1 := (Matrix.mul_one Q₂₁).symm
      _ = (Q₂₁ * Q₁₁ᴴ) * Q₁₁ := by rw [Matrix.mul_assoc, hQ₁₁_L]
      _ = 0 := by rw [hprod, Matrix.zero_mul]
  have hQ₂₂_unit : Q₂₂ ∈ unitary (Matrix (Fin (n - r₁)) (Fin (n - r₁)) ℍ[ℝ]) := by
    have hR : Q₂₂ * Q₂₂ᴴ = 1 := by
      apply Matrix.ext; intro a b
      have h0 := congrFun (congrFun hQst_R (finSplitEquiv hr₁_n (Sum.inr a)))
        (finSplitEquiv hr₁_n (Sum.inr b))
      rw [Matrix.mul_apply, ← (finSplitEquiv hr₁_n).sum_comp, Fintype.sum_sum_type] at h0
      have h1 : ∑ x : Fin r₁,
          Qst (finSplitEquiv hr₁_n (Sum.inr a)) (finSplitEquiv hr₁_n (Sum.inl x)) *
            Qstᴴ (finSplitEquiv hr₁_n (Sum.inl x)) (finSplitEquiv hr₁_n (Sum.inr b)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hcast : finSplitEquiv hr₁_n (Sum.inl x) = Fin.castLE hr₁_n x := by
          apply Fin.ext; simp
        have hx : Qst (finSplitEquiv hr₁_n (Sum.inr a)) (finSplitEquiv hr₁_n (Sum.inl x)) = 0 := by
          rw [hcast]
          exact congrFun (congrFun hQ₂₁_zero a) x
        rw [hx, zero_mul]
      rw [h1, zero_add] at h0
      have hiff : finSplitEquiv hr₁_n (Sum.inr a) = finSplitEquiv hr₁_n (Sum.inr b) ↔ a = b :=
        ⟨fun h ↦ Sum.inr.inj ((finSplitEquiv hr₁_n).injective h), fun h ↦ by rw [h]⟩
      simp only [Matrix.one_apply, hiff] at h0
      simpa [Q₂₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h0
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    exact ⟨(Matrix.mul_eq_one_iff_eq_one_mul _ _).mpr hR, hR⟩
  -- Take the infinitesimal part of the `(2, 2)` block of `P * S₁ = S₂ * Q`.
  let τ₁ : Fin (min (m - r₁) (n - r₁)) → ℝ :=
    fun k ↦ (μ₁ ⟨r₁ + k.1, by omega⟩).snd
  let τ₂ : Fin (min (m - r₁) (n - r₁)) → ℝ :=
    fun k ↦ (μ₂ ⟨r₁ + k.1, by omega⟩).snd
  let D₁ : Matrix (Fin (m - r₁)) (Fin (n - r₁)) ℍ[ℝ] :=
    Matrix.rectDiagonal (m - r₁) (n - r₁) (fun k ↦ (τ₁ k : ℍ[ℝ]))
  let D₂ : Matrix (Fin (m - r₁)) (Fin (n - r₁)) ℍ[ℝ] :=
    Matrix.rectDiagonal (m - r₁) (n - r₁) (fun k ↦ (τ₂ k : ℍ[ℝ]))
  have hinf_rel : Pst * Matrix.quatDualSnd S₁ + Matrix.quatDualSnd P * Matrix.quatDualFst S₁ =
      Matrix.quatDualFst S₂ * Matrix.quatDualSnd Q + Matrix.quatDualSnd S₂ * Qst := by
    have h := congrArg Matrix.quatDualSnd hPQ_rel
    rwa [Matrix.quatDualSnd_mul P S₁, Matrix.quatDualSnd_mul S₂ Q] at h
  have hD_rel : P₂₂ * D₁ = D₂ * Q₂₂ := by
    apply Matrix.ext; intro i j
    have hent := congrFun (congrFun hinf_rel (finSplitEquiv hr₁_m (Sum.inr i)))
      (finSplitEquiv hr₁_n (Sum.inr j))
    dsimp only [S₁, S₂] at hent
    simp only [Matrix.add_apply, quatDualFst_rectDiagonal_coe,
      quatDualSnd_rectDiagonal_coe] at hent
    -- Vanish the two terms involving standard parts of `S₁`, `S₂` at indices `≥ r₁`.
    have htermL2 : (Matrix.quatDualSnd P *
        Matrix.rectDiagonal m n (fun k ↦ ((μ₁ k).fst : ℍ[ℝ])))
        (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_n (Sum.inr j)) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxj : (x : ℕ) = (finSplitEquiv hr₁_n (Sum.inr j) : ℕ)
      · by_cases hxmin : (x : ℕ) < min m n
        · rw [Matrix.rectDiagonal_apply_same m n _ x _ hxj hxmin,
            hfst_zero_of_ge μ₁ t₁ hpart₁ ⟨x.1, hxmin⟩ (by rw [hxj, finSplitEquiv_inr]; omega)]
          simp
        · rw [Matrix.rectDiagonal_apply_of_ge m n _ (Nat.le_of_not_lt hxmin), mul_zero]
      · rw [Matrix.rectDiagonal_apply_ne m n _ hxj, mul_zero]
    have htermR1 : (Matrix.rectDiagonal m n (fun k ↦ ((μ₂ k).fst : ℍ[ℝ])) *
        Matrix.quatDualSnd Q)
        (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_n (Sum.inr j)) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hix : (finSplitEquiv hr₁_m (Sum.inr i) : ℕ) = (x : ℕ)
      · by_cases himin : (finSplitEquiv hr₁_m (Sum.inr i) : ℕ) < min m n
        · rw [Matrix.rectDiagonal_apply_same m n _ _ x hix himin,
            hfst_zero_of_ge μ₂ t₂ hpart₂ ⟨_, himin⟩ (by simp)]
          simp
        · rw [Matrix.rectDiagonal_apply_of_ge m n _ (Nat.le_of_not_lt himin), zero_mul]
      · rw [Matrix.rectDiagonal_apply_ne m n _ hix, zero_mul]
    rw [htermL2, add_zero, htermR1, zero_add] at hent
    have hL : (Pst * Matrix.rectDiagonal m n (fun k ↦ ((μ₁ k).snd : ℍ[ℝ])))
        (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_n (Sum.inr j)) = (P₂₂ * D₁) i j := by
      rw [Matrix.mul_apply, ← (finSplitEquiv hr₁_m).sum_comp, Fintype.sum_sum_type]
      have h1 : ∑ x : Fin r₁,
          Pst (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_m (Sum.inl x)) *
            Matrix.rectDiagonal m n (fun k ↦ ((μ₁ k).snd : ℍ[ℝ]))
              (finSplitEquiv hr₁_m (Sum.inl x)) (finSplitEquiv hr₁_n (Sum.inr j)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [hPst_21 _ _ (by simp) (by simp), zero_mul]
      rw [h1, zero_add, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [P₂₂, D₁]
      congr 1
      by_cases hxj : (x : ℕ) = (j : ℕ)
      · have hmin1 : (x : ℕ) < min (m - r₁) (n - r₁) := by omega
        have hmin2 : (finSplitEquiv hr₁_m (Sum.inr x) : ℕ) < min m n := by simp; omega
        rw [Matrix.rectDiagonal_apply_same m n _ _ _ (by simp [hxj]) hmin2,
          Matrix.rectDiagonal_apply_same (m - r₁) (n - r₁) _ x j hxj hmin1]
        dsimp only [τ₁]
        congr 2
      · rw [Matrix.rectDiagonal_apply_ne m n _ (by simp; omega),
          Matrix.rectDiagonal_apply_ne (m - r₁) (n - r₁) _ hxj]
    have hR : (Matrix.rectDiagonal m n (fun k ↦ ((μ₂ k).snd : ℍ[ℝ])) * Qst)
        (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_n (Sum.inr j)) = (D₂ * Q₂₂) i j := by
      rw [Matrix.mul_apply, ← (finSplitEquiv hr₁_n).sum_comp, Fintype.sum_sum_type]
      have h1 : ∑ x : Fin r₁,
          Matrix.rectDiagonal m n (fun k ↦ ((μ₂ k).snd : ℍ[ℝ]))
            (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_n (Sum.inl x)) *
            Qst (finSplitEquiv hr₁_n (Sum.inl x)) (finSplitEquiv hr₁_n (Sum.inr j)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [hQst_12 _ _ (by simp) (by simp), mul_zero]
      rw [h1, zero_add, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Q₂₂, D₂]
      congr 1
      by_cases hix : (i : ℕ) = (x : ℕ)
      · have hmin1 : (i : ℕ) < min (m - r₁) (n - r₁) := by omega
        have hmin2 : (finSplitEquiv hr₁_m (Sum.inr i) : ℕ) < min m n := by simp; omega
        rw [Matrix.rectDiagonal_apply_same m n _ _ _ (by simp [hix]) hmin2,
          Matrix.rectDiagonal_apply_same (m - r₁) (n - r₁) _ i x hix hmin1]
        dsimp only [τ₂]
        congr 2
      · rw [Matrix.rectDiagonal_apply_ne m n _ (by simp; omega),
          Matrix.rectDiagonal_apply_ne (m - r₁) (n - r₁) _ hix]
    change (Pst * Matrix.rectDiagonal m n (fun k ↦ ((μ₁ k).snd : ℍ[ℝ])))
        (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_n (Sum.inr j)) =
      (Matrix.rectDiagonal m n (fun k ↦ ((μ₂ k).snd : ℍ[ℝ])) * Qst)
        (finSplitEquiv hr₁_m (Sum.inr i)) (finSplitEquiv hr₁_n (Sum.inr j)) at hent
    rwa [hL, hR] at hent
  have hD₁_eq : D₁ = P₂₂ᴴ * D₂ * Q₂₂ := by
    calc
      D₁ = 1 * D₁ := (Matrix.one_mul D₁).symm
      _ = P₂₂ᴴ * (P₂₂ * D₁) := by rw [← Matrix.mul_assoc, unitary_h_mul hP₂₂_unit]
      _ = P₂₂ᴴ * D₂ * Q₂₂ := by rw [hD_rel, Matrix.mul_assoc]
  have hτ_props : ∀ (μ : Fin (min m n) → ℝ[ε]) (t : ℕ),
      Antitone (DualNumber.toLexProd ∘ μ) →
      (∀ k : Fin (min m n),
        (k.1 < r₁ → IsAppreciableDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
        (r₁ ≤ k.1 ∧ k.1 < t → IsInfinitesimalDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
        (t ≤ k.1 → μ k = 0)) →
      Antitone (fun k : Fin (min (m - r₁) (n - r₁)) ↦ (μ ⟨r₁ + k.1, by omega⟩).snd) ∧
      (∀ k : Fin (min (m - r₁) (n - r₁)), 0 ≤ (μ ⟨r₁ + k.1, by omega⟩).snd) := by
    intro μ t hanti hpart
    constructor
    · intro a b hab
      have hle : DualNumber.leLex (μ ⟨r₁ + b.1, by omega⟩) (μ ⟨r₁ + a.1, by omega⟩) :=
        (DualNumber.toLexProd_le_iff _ _).mp (hanti (Fin.le_def.mpr (Nat.add_le_add_left hab r₁)))
      have ha0 : (μ ⟨r₁ + a.1, by omega⟩).fst = 0 :=
        hfst_zero_of_ge μ t hpart ⟨r₁ + a.1, by omega⟩ (Nat.le_add_right r₁ a.1)
      have hb0 : (μ ⟨r₁ + b.1, by omega⟩).fst = 0 :=
        hfst_zero_of_ge μ t hpart ⟨r₁ + b.1, by omega⟩ (Nat.le_add_right r₁ b.1)
      rw [DualNumber.leLex_def, ha0, hb0] at hle
      rcases hle with hlt | ⟨_, hsnd⟩
      · exact absurd hlt (lt_irrefl 0)
      · exact hsnd
    · intro k
      by_cases hkt : r₁ + k.1 < t
      · exact ((isInfinitesimal_and_zero_ltLex_iff _).mp
          ((hpart ⟨r₁ + k.1, by omega⟩).2.1 ⟨Nat.le_add_right r₁ k.1, hkt⟩)).2.le
      · rw [(hpart ⟨r₁ + k.1, by omega⟩).2.2 (Nat.le_of_not_lt hkt)]; simp
  obtain ⟨hτ₁_anti, hτ₁_nn⟩ := hτ_props μ₁ t₁ hanti₁ hpart₁
  obtain ⟨hτ₂_anti, hτ₂_nn⟩ := hτ_props μ₂ t₂ hanti₂ hpart₂
  have hτ_eq : ∀ k : Fin (min (m - r₁) (n - r₁)), τ₁ k = τ₂ k := by
    intro k
    have h1 : Matrix.quatSingularValue D₁ k = τ₁ k :=
      Matrix.quatSingularValue_eq_of_ordered_svd
        (one_mem (unitary (Matrix (Fin (m - r₁)) (Fin (m - r₁)) ℍ[ℝ])))
        (one_mem (unitary (Matrix (Fin (n - r₁)) (Fin (n - r₁)) ℍ[ℝ])))
        hτ₁_anti hτ₁_nn (by simp [D₁, τ₁]) k
    have h2 : Matrix.quatSingularValue D₁ k = τ₂ k :=
      Matrix.quatSingularValue_eq_of_ordered_svd
        (Unitary.star_mem hP₂₂_unit) (Unitary.star_mem hQ₂₂_unit)
        hτ₂_anti hτ₂_nn
        (by
          simpa [D₂, τ₂, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
            using hD₁_eq)
        k
    exact h1.symm.trans h2
  have hμ_eq : μ₁ = μ₂ := by
    funext k
    by_cases hkr : k.1 < r₁
    · exact hμ_app k hkr
    · have hkge : r₁ ≤ k.1 := Nat.le_of_not_lt hkr
      have hfst₁ : (μ₁ k).fst = 0 := hfst_zero_of_ge μ₁ t₁ hpart₁ k hkge
      have hfst₂ : (μ₂ k).fst = 0 := hfst_zero_of_ge μ₂ t₂ hpart₂ k hkge
      have hsnd : (μ₁ k).snd = (μ₂ k).snd := by
        let j : Fin (min (m - r₁) (n - r₁)) := ⟨k.1 - r₁, by omega⟩
        have hj := hτ_eq j
        have hidx : (⟨r₁ + j.1, by omega⟩ : Fin (min m n)) = k := Fin.ext (by dsimp [j]; omega)
        simpa [τ₁, τ₂, hidx] using hj
      exact TrivSqZeroExt.ext (hfst₁.trans hfst₂.symm) hsnd
  have ht_eq : t₁ = t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let k : Fin (min m n) := ⟨t₁, lt_of_lt_of_le hlt ht₂⟩
      have h0 : μ₁ k = 0 := (hpart₁ k).2.2 (le_refl t₁)
      have hpos : DualNumber.ltLex 0 (μ₂ k) := ((hpart₂ k).2.1 ⟨hr₁, hlt⟩).2
      rw [← hμ_eq, h0, DualNumber.ltLex_def] at hpos
      simp at hpos
    · let k : Fin (min m n) := ⟨t₂, lt_of_lt_of_le hgt ht₁⟩
      have h0 : μ₂ k = 0 := (hpart₂ k).2.2 (le_refl t₂)
      have hpos : DualNumber.ltLex 0 (μ₁ k) := ((hpart₁ k).2.1 ⟨hr₂, hgt⟩).2
      rw [hμ_eq, h0, DualNumber.ltLex_def] at hpos
      simp at hpos
  exact ⟨rfl, ht_eq, hμ_eq⟩

/-- **Theorem 6.1 (Singular Value Decomposition of a Dual Quaternion Matrix)**:
For every `B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`, there exist dual quaternion unitary matrices
`Vhat ∈ U_m(ℍ[ℝ[ε]])` and `Uhat ∈ U_n(ℍ[ℝ[ε]])`, integers `r ≤ t ≤ min m n`, and an antitone
tuple `μ : Fin (min m n) → ℝ[ε]` such that `Vhatᴴ * B * Uhat = rectDiagonal m n μ`, with
`μ_0 ≥ … ≥ μ_{r-1}` positive appreciable, `μ_r ≥ … ≥ μ_{t-1}` positive infinitesimal, and
`μ_k = 0` for `k ≥ t`. Moreover, `r`, `t`, and `μ` are uniquely determined by `B`. -/
theorem thm_6_1 {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (Vhat : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (Uhat : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])
      (r t : ℕ) (μ : Fin (min m n) → ℝ[ε]),
      Vhat ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
      Uhat ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      r ≤ t ∧
      t ≤ min m n ∧
      Antitone (DualNumber.toLexProd ∘ μ) ∧
      (∀ k : Fin (min m n),
        (k.1 < r → IsAppreciableDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
        (r ≤ k.1 ∧ k.1 < t → IsInfinitesimalDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
        (t ≤ k.1 → μ k = 0)) ∧
      Vhatᴴ * B * Uhat = Matrix.rectDiagonal m n (fun k ↦ (μ k : ℍ[ℝ[ε]])) ∧
      (∀ (V' : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (U' : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])
        (r' t' : ℕ) (μ' : Fin (min m n) → ℝ[ε]),
        V' ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) →
        U' ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) →
        r' ≤ t' → t' ≤ min m n →
        Antitone (DualNumber.toLexProd ∘ μ') →
        (∀ k : Fin (min m n),
          (k.1 < r' → IsAppreciableDual (μ' k) ∧ DualNumber.ltLex 0 (μ' k)) ∧
          (r' ≤ k.1 ∧ k.1 < t' → IsInfinitesimalDual (μ' k) ∧ DualNumber.ltLex 0 (μ' k)) ∧
          (t' ≤ k.1 → μ' k = 0)) →
        V'ᴴ * B * U' = Matrix.rectDiagonal m n (fun k ↦ (μ' k : ℍ[ℝ[ε]])) →
        r' = r ∧ t' = t ∧ μ' = μ) := by
  obtain ⟨U, r, d, hU_unit, hrn, hd_anti, hU_diag, hpart_d, _⟩ := thm_5_1 B
  let σ : Fin r → ℝ[ε] := fun i ↦ dualSqrt (d (Fin.castLE hrn i))
  have hσ_pos : ∀ i : Fin r, 0 < (σ i).fst := fun i ↦ by
    have hd_pos : 0 < (d (Fin.castLE hrn i)).fst := (hpart_d (Fin.castLE hrn i)).1 i.2
    dsimp only [σ]
    rw [fst_dualSqrt_of_pos hd_pos]
    exact Real.sqrt_pos.mpr hd_pos
  have hσ_sq : ∀ i : Fin r, σ i * σ i = d (Fin.castLE hrn i) := fun i ↦
    dualSqrt_mul_self ((hpart_d (Fin.castLE hrn i)).1 i.2)
  have hσ_anti : Antitone (DualNumber.toLexProd ∘ σ) := by
    intro i j hij
    rw [Function.comp_apply, Function.comp_apply, DualNumber.toLexProd_le_iff]
    exact leLex_dualSqrt_of_leLex
      ((hpart_d (Fin.castLE hrn i)).1 i.2) ((hpart_d (Fin.castLE hrn j)).1 j.2)
      ((DualNumber.toLexProd_le_iff _ _).mp (hd_anti (Fin.le_def.mpr hij)))
  let Sr : Matrix (Fin r) (Fin r) ℍ[ℝ[ε]] := Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ[ε]]))
  let SrInv : Matrix (Fin r) (Fin r) ℍ[ℝ[ε]] := Matrix.diagonal (fun i ↦ (dualInv (σ i) : ℍ[ℝ[ε]]))
  have hSr_herm : Srᴴ = Sr := by
    dsimp only [Sr]; rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; simp
  have hSrInv_herm : SrInvᴴ = SrInv := by
    dsimp only [SrInv]; rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; simp
  have hSrInv_mul : SrInv * Sr = 1 := by
    dsimp only [Sr, SrInv]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [← Quaternion.coe_mul, dualInv_mul_cancel ((isAppreciableDual_iff _).mpr (hσ_pos i).ne'),
      Quaternion.coe_one]
  have hSr_mul : Sr * SrInv = 1 := by
    dsimp only [Sr, SrInv]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [← Quaternion.coe_mul, mul_dualInv_cancel ((isAppreciableDual_iff _).mpr (hσ_pos i).ne'),
      Quaternion.coe_one]
  -- Partition `U = [U₁, U₂]` into its first `r` and last `n - r` columns.
  let U₁ : Matrix (Fin n) (Fin r) ℍ[ℝ[ε]] :=
    Matrix.of fun i j ↦ U i (Fin.castLE hrn j)
  let U₂ : Matrix (Fin n) (Fin (n - r)) ℍ[ℝ[ε]] :=
    Matrix.of fun i j ↦ U i (finSplitEquiv hrn (Sum.inr j))
  have hU_re : Matrix.reindex (Equiv.refl (Fin n)) (finSplitEquiv hrn) (Matrix.fromCols U₁ U₂) =
      U := by
    apply Matrix.ext; intro i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases h : (finSplitEquiv hrn).symm j with
    | inl a =>
      have hj : j = Fin.castLE hrn a := by
        have h1 : finSplitEquiv hrn (Sum.inl a) = j := by
          rw [← h, Equiv.apply_symm_apply]
        exact Fin.ext (by rw [← h1]; simp)
      simp [U₁, hj]
    | inr b =>
      have hj : j = finSplitEquiv hrn (Sum.inr b) := by
        have h1 : finSplitEquiv hrn (Sum.inr b) = j := by
          rw [← h, Equiv.apply_symm_apply]
        exact h1.symm
      simp [U₂, hj]
  have hU₁_gram : U₁ᴴ * (Bᴴ * B) * U₁ = Sr * Sr := by
    apply Matrix.ext; intro a b
    have h := congrFun (congrFun hU_diag (Fin.castLE hrn a)) (Fin.castLE hrn b)
    have hL : (U₁ᴴ * (Bᴴ * B) * U₁) a b = (Uᴴ * (Bᴴ * B) * U) (Fin.castLE hrn a)
        (Fin.castLE hrn b) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U₁, Matrix.of_apply]
    rw [hL, h, Matrix.diagonal_mul_diagonal]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, ← Quaternion.coe_mul, hσ_sq a]
    · have hne : Fin.castLE hrn a ≠ Fin.castLE hrn b :=
        fun h' ↦ hab (Fin.ext (congrArg (fun x : Fin n ↦ x.1) h'))
      rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hab]
  have hU₁₂_gram : U₁ᴴ * (Bᴴ * B) * U₂ = 0 := by
    apply Matrix.ext; intro a b
    have h := congrFun (congrFun hU_diag (Fin.castLE hrn a)) (finSplitEquiv hrn (Sum.inr b))
    have hne : Fin.castLE hrn a ≠ finSplitEquiv hrn (Sum.inr b) := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    rw [Matrix.diagonal_apply_ne _ hne] at h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, U₁, U₂] using h
  have hU₂₂_gram : U₂ᴴ * (Bᴴ * B) * U₂ = 0 := by
    apply Matrix.ext; intro a b
    have h := congrFun (congrFun hU_diag (finSplitEquiv hrn (Sum.inr a)))
      (finSplitEquiv hrn (Sum.inr b))
    have hL : (U₂ᴴ * (Bᴴ * B) * U₂) a b = (Uᴴ * (Bᴴ * B) * U)
        (finSplitEquiv hrn (Sum.inr a)) (finSplitEquiv hrn (Sum.inr b)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U₂, Matrix.of_apply]
    rw [hL, h, Matrix.zero_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, (hpart_d (finSplitEquiv hrn (Sum.inr a))).2 (by simp)]
      simp
    · have hne : finSplitEquiv hrn (Sum.inr a) ≠ finSplitEquiv hrn (Sum.inr b) :=
        fun h' ↦ hab (Sum.inr.inj ((finSplitEquiv hrn).injective h'))
      rw [Matrix.diagonal_apply_ne _ hne]
  -- Define `V₁ = B * U₁ * SrInv` and extend to unitary `V = [V₁, V₂]`.
  let V₁ : Matrix (Fin m) (Fin r) ℍ[ℝ[ε]] := B * U₁ * SrInv
  have hV₁_part : IsPartiallyUnitary V₁ := by
    rw [isPartiallyUnitary_iff]
    calc
      V₁ᴴ * V₁ = SrInv * (U₁ᴴ * (Bᴴ * B) * U₁) * SrInv := by
        simp only [V₁, Matrix.conjTranspose_mul, hSrInv_herm, Matrix.mul_assoc]
      _ = (SrInv * Sr) * (Sr * SrInv) := by rw [hU₁_gram]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSrInv_mul, hSr_mul, Matrix.one_mul]
  obtain ⟨hrm, V, hV_unit, hV_cols⟩ := exists_unitary_ext_partiallyUnitary hV₁_part
  have hr_min : r ≤ min m n := le_min hrm hrn
  let V₂ : Matrix (Fin m) (Fin (m - r)) ℍ[ℝ[ε]] :=
    Matrix.of fun i j ↦ V i (finSplitEquiv hrm (Sum.inr j))
  have hV_re : Matrix.reindex (Equiv.refl (Fin m)) (finSplitEquiv hrm) (Matrix.fromCols V₁ V₂) =
      V := by
    apply Matrix.ext; intro i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases h : (finSplitEquiv hrm).symm j with
    | inl a =>
      have hj : j = Fin.castLE hrm a := by
        have h1 : finSplitEquiv hrm (Sum.inl a) = j := by
          rw [← h, Equiv.apply_symm_apply]
        exact Fin.ext (by rw [← h1]; simp)
      simp [hj, hV_cols]
    | inr b =>
      have hj : j = finSplitEquiv hrm (Sum.inr b) := by
        have h1 : finSplitEquiv hrm (Sum.inr b) = j := by
          rw [← h, Equiv.apply_symm_apply]
        exact h1.symm
      simp [V₂, hj]
  have hV₂₁ : V₂ᴴ * V₁ = 0 := by
    apply Matrix.ext; intro a b
    have hL := congrFun (congrFun (unitary_h_mul hV_unit)
      (finSplitEquiv hrm (Sum.inr a))) (Fin.castLE hrm b)
    have hne : finSplitEquiv hrm (Sum.inr a) ≠ Fin.castLE hrm b := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    rw [Matrix.one_apply_ne hne] at hL
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, V₂, hV_cols] using hL
  have hBU₁ : B * U₁ = V₁ * Sr := by
    calc
      B * U₁ = B * U₁ * (SrInv * Sr) := by rw [hSrInv_mul, Matrix.mul_one]
      _ = V₁ * Sr := by simp only [V₁, Matrix.mul_assoc]
  have hV₁BU₁ : V₁ᴴ * B * U₁ = Sr := by
    calc
      V₁ᴴ * B * U₁ = V₁ᴴ * (V₁ * Sr) := by rw [Matrix.mul_assoc, hBU₁]
      _ = Sr := by rw [← Matrix.mul_assoc, (isPartiallyUnitary_iff V₁).mp hV₁_part, Matrix.one_mul]
  have hV₁BU₂ : V₁ᴴ * B * U₂ = 0 := by
    calc
      V₁ᴴ * B * U₂ = SrInv * (U₁ᴴ * (Bᴴ * B) * U₂) := by
        simp only [V₁, Matrix.conjTranspose_mul, hSrInv_herm, Matrix.mul_assoc]
      _ = 0 := by rw [hU₁₂_gram, Matrix.mul_zero]
  have hV₂BU₁ : V₂ᴴ * B * U₁ = 0 := by
    calc
      V₂ᴴ * B * U₁ = (V₂ᴴ * V₁) * Sr := by rw [Matrix.mul_assoc, hBU₁, ← Matrix.mul_assoc]
      _ = 0 := by rw [hV₂₁, Matrix.zero_mul]
  have hBU₂_fst : Matrix.quatDualFst (B * U₂) = 0 := by
    apply quat_eq_zero_of_conjTranspose_mul_self
    have h := congrArg Matrix.quatDualFst hU₂₂_gram
    simpa [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_zero,
      Matrix.mul_assoc] using h
  let G : Matrix (Fin (m - r)) (Fin (n - r)) ℍ[ℝ] :=
    (Matrix.quatDualFst V₂)ᴴ * Matrix.quatDualSnd (B * U₂)
  have hV₂BU₂ : V₂ᴴ * B * U₂ = Matrix.quatDualMk 0 G := by
    apply Matrix.ext_quatDual
    · rw [Matrix.mul_assoc, Matrix.quatDualFst_mul, hBU₂_fst, Matrix.mul_zero,
        Matrix.quatDualFst_quatDualMk]
    · rw [Matrix.mul_assoc, Matrix.quatDualSnd_mul, Matrix.quatDualFst_conjTranspose, hBU₂_fst,
        Matrix.mul_zero, add_zero, Matrix.quatDualSnd_quatDualMk]
  -- Apply quaternion SVD to `G`.
  obtain ⟨W₁, W₂, τ, hW₁_unit, hW₂_unit, hτ_anti, hτ_nn, hG_svd⟩ :=
    Matrix.exists_ordered_svd_quaternion G
  have hW₁GW₂ : W₁ᴴ * G * W₂ = Matrix.rectDiagonal (m - r) (n - r) (fun k ↦ (τ k : ℍ[ℝ])) := by
    calc
      W₁ᴴ * G * W₂ = (W₁ᴴ * W₁) * Matrix.rectDiagonal (m - r) (n - r) (fun k ↦ (τ k : ℍ[ℝ])) *
          (W₂ᴴ * W₂) := by rw [hG_svd]; simp only [Matrix.mul_assoc]
      _ = Matrix.rectDiagonal (m - r) (n - r) (fun k ↦ (τ k : ℍ[ℝ])) := by
        rw [unitary_h_mul hW₁_unit, unitary_h_mul hW₂_unit, Matrix.one_mul, Matrix.mul_one]
  let W₁D : Matrix (Fin (m - r)) (Fin (m - r)) ℍ[ℝ[ε]] := Matrix.quatDualMk W₁ 0
  let W₂D : Matrix (Fin (n - r)) (Fin (n - r)) ℍ[ℝ[ε]] := Matrix.quatDualMk W₂ 0
  let Vhat : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := V * blockDiagOne hrm W₁D
  let Uhat : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := U * blockDiagOne hrn W₂D
  have hVhat_unit : Vhat ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :=
    Submonoid.mul_mem _ hV_unit
      (blockDiagOne_mem_unitary hrm (quatDualMk_zero_mem_unitary hW₁_unit))
  have hUhat_unit : Uhat ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) :=
    Submonoid.mul_mem _ hU_unit
      (blockDiagOne_mem_unitary hrn (quatDualMk_zero_mem_unitary hW₂_unit))
  -- Construct `t` and the combined singular value vector `μ : Fin (min m n) → ℝ[ε]`.
  let s : ℕ := (Finset.univ.filter fun j : Fin (min (m - r) (n - r)) ↦ 0 < τ j).card
  have hs_le : s ≤ min (m - r) (n - r) := by
    simpa [s] using Finset.card_filter_le (Finset.univ : Finset (Fin (min (m - r) (n - r)))) _
  let t : ℕ := r + s
  have hrt : r ≤ t := Nat.le_add_right r s
  have ht_min : t ≤ min m n := by omega
  let μ : Fin (min m n) → ℝ[ε] := fun k ↦
    if h : k.1 < r then σ ⟨k.1, h⟩
    else TrivSqZeroExt.inr (τ ⟨k.1 - r, by omega⟩)
  have hτ_pos_iff : ∀ j : Fin (min (m - r) (n - r)), 0 < τ j ↔ j.1 < s :=
    Matrix.antitone_pos_iff_lt_card hτ_anti
  have hpart_μ : ∀ k : Fin (min m n),
      (k.1 < r → IsAppreciableDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
      (r ≤ k.1 ∧ k.1 < t → IsInfinitesimalDual (μ k) ∧ DualNumber.ltLex 0 (μ k)) ∧
      (t ≤ k.1 → μ k = 0) := by
    intro k
    refine ⟨fun hkr ↦ ?_, fun ⟨hge, hlt⟩ ↦ ?_, fun hge ↦ ?_⟩
    · rw [isAppreciable_and_zero_ltLex_iff]
      simp only [μ, dite_eq_left hkr]
      exact hσ_pos ⟨k.1, hkr⟩
    · rw [isInfinitesimal_and_zero_ltLex_iff]
      have hnot : ¬ k.1 < r := Nat.not_lt.mpr hge
      simp only [μ, dite_eq_right hnot, fst_inr, snd_inr, true_and]
      have hlt' : k.1 - r < s := by dsimp only [t] at hlt; omega
      exact (hτ_pos_iff ⟨k.1 - r, by omega⟩).mpr hlt'
    · have hnot : ¬ k.1 < r := by omega
      simp only [μ, dite_eq_right hnot]
      have hnpos : ¬ 0 < τ ⟨k.1 - r, by omega⟩ := by
        rw [hτ_pos_iff]
        change ¬ k.1 - r < s
        dsimp only [t] at hge; omega
      have h0 : τ ⟨k.1 - r, by omega⟩ = 0 := le_antisymm (le_of_not_gt hnpos) (hτ_nn _)
      rw [h0, inr_zero]
  have hanti_μ : Antitone (DualNumber.toLexProd ∘ μ) := by
    intro i j hij
    rw [Function.comp_apply, Function.comp_apply, DualNumber.toLexProd_le_iff]
    by_cases hir : i.1 < r
    · by_cases hjr : j.1 < r
      · simp only [μ, dite_eq_left hir, dite_eq_left hjr]
        exact (DualNumber.toLexProd_le_iff _ _).mp (hσ_anti (Fin.le_def.mpr hij))
      · simp only [μ, dite_eq_left hir, dite_eq_right hjr]
        rw [DualNumber.leLex_def]
        exact Or.inl (by simp [hσ_pos ⟨i.1, hir⟩])
    · have hjr : ¬ j.1 < r := fun h ↦ hir (lt_of_le_of_lt hij h)
      simp only [μ, dite_eq_right hir, dite_eq_right hjr]
      rw [DualNumber.leLex_def]
      right
      refine ⟨by simp, ?_⟩
      simp only [snd_inr]
      exact hτ_anti (Fin.le_def.mpr (Nat.sub_le_sub_right hij r))
  -- Verify `Vhatᴴ * B * Uhat = rectDiagonal m n μ`.
  have hVBU_blocks : Vᴴ * B * U =
      Matrix.reindex (finSplitEquiv hrm) (finSplitEquiv hrn)
        (Matrix.fromBlocks Sr 0 0 (Matrix.quatDualMk 0 G)) := by
    calc
      Vᴴ * B * U = (Matrix.reindex (Equiv.refl (Fin m)) (finSplitEquiv hrm)
          (Matrix.fromCols V₁ V₂))ᴴ * B *
          Matrix.reindex (Equiv.refl (Fin n)) (finSplitEquiv hrn) (Matrix.fromCols U₁ U₂) := by
        rw [hV_re, hU_re]
      _ = Matrix.reindex (finSplitEquiv hrm) (finSplitEquiv hrn)
          ((Matrix.fromCols V₁ V₂)ᴴ * B * Matrix.fromCols U₁ U₂) := by
        rw [Matrix.conjTranspose_reindex]
        apply Matrix.ext; intro i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.refl_symm, Equiv.coe_refl, id_eq]
      _ = Matrix.reindex (finSplitEquiv hrm) (finSplitEquiv hrn)
          (Matrix.fromBlocks Sr 0 0 (Matrix.quatDualMk 0 G)) := by
        congr 1
        rw [fromCols_conjTranspose, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
          hV₁BU₁, hV₁BU₂, hV₂BU₁, hV₂BU₂]
  have hW₁DW₂D : W₁Dᴴ * Matrix.quatDualMk 0 G * W₂D =
      Matrix.quatDualMk 0 (Matrix.rectDiagonal (m - r) (n - r) (fun k ↦ (τ k : ℍ[ℝ]))) := by
    dsimp only [W₁D, W₂D]
    rw [Matrix.quatDualMk_conjTranspose, Matrix.conjTranspose_zero, Matrix.quatDualMk_mul,
      Matrix.quatDualMk_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hW₁GW₂]
  have hVhatBUhat : Vhatᴴ * B * Uhat = Matrix.rectDiagonal m n (fun k ↦ (μ k : ℍ[ℝ[ε]])) := by
    have hstep : Vhatᴴ * B * Uhat =
        Matrix.reindex (finSplitEquiv hrm) (finSplitEquiv hrn)
          (Matrix.fromBlocks Sr 0 0
            (Matrix.quatDualMk 0
              (Matrix.rectDiagonal (m - r) (n - r) (fun k ↦ (τ k : ℍ[ℝ]))))) := by
      calc
        Vhatᴴ * B * Uhat
            = (blockDiagOne hrm W₁D)ᴴ * (Vᴴ * B * U) * blockDiagOne hrn W₂D := by
              simp only [Vhat, Uhat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Matrix.reindex (finSplitEquiv hrm) (finSplitEquiv hrn)
              ((Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℍ[ℝ[ε]]) 0 0 W₁D)ᴴ *
                Matrix.fromBlocks Sr 0 0 (Matrix.quatDualMk 0 G) *
                Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℍ[ℝ[ε]]) 0 0 W₂D) := by
              rw [hVBU_blocks]
              dsimp only [blockDiagOne]
              rw [Matrix.conjTranspose_reindex, reindex_mul, reindex_mul]
        _ = Matrix.reindex (finSplitEquiv hrm) (finSplitEquiv hrn)
              (Matrix.fromBlocks Sr 0 0
                (Matrix.quatDualMk 0
                  (Matrix.rectDiagonal (m - r) (n - r) (fun k ↦ (τ k : ℍ[ℝ]))))) := by
              congr 1
              rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
                Matrix.fromBlocks_multiply]
              simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul,
                Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hW₁DW₂D]
    rw [hstep]
    apply Matrix.ext; intro i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : (finSplitEquiv hrm).symm i with
    | inl a =>
      have hi_val : (i : ℕ) = a.1 := by
        have := congrArg (fun x ↦ (finSplitEquiv hrm x : ℕ)) hi
        simpa using this
      cases hj : (finSplitEquiv hrn).symm j with
      | inl b =>
        have hj_val : (j : ℕ) = b.1 := by
          have := congrArg (fun x ↦ (finSplitEquiv hrn x : ℕ)) hj
          simpa using this
        rw [Matrix.fromBlocks_apply₁₁]
        by_cases hab : a = b
        · subst hab
          have hij : (i : ℕ) = (j : ℕ) := by omega
          have hmin : (i : ℕ) < min m n := by omega
          rw [Matrix.rectDiagonal_apply_same m n _ i j hij hmin]
          simp only [Sr, Matrix.diagonal_apply_eq, μ, dite_eq_left (by omega : (i : ℕ) < r)]
          congr 2; exact Fin.ext hi_val.symm
        · have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hab (Fin.ext (by omega))
          rw [Matrix.rectDiagonal_apply_ne m n _ hij]
          simp [Sr, Matrix.diagonal_apply_ne _ hab]
      | inr b =>
        have hj_val : (j : ℕ) = r + b.1 := by
          have := congrArg (fun x ↦ (finSplitEquiv hrn x : ℕ)) hj
          simpa using this
        have hij : (i : ℕ) ≠ (j : ℕ) := by omega
        rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.rectDiagonal_apply_ne m n _ hij]
    | inr a =>
      have hi_val : (i : ℕ) = r + a.1 := by
        have := congrArg (fun x ↦ (finSplitEquiv hrm x : ℕ)) hi
        simpa using this
      cases hj : (finSplitEquiv hrn).symm j with
      | inl b =>
        have hj_val : (j : ℕ) = b.1 := by
          have := congrArg (fun x ↦ (finSplitEquiv hrn x : ℕ)) hj
          simpa using this
        have hij : (i : ℕ) ≠ (j : ℕ) := by omega
        rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.rectDiagonal_apply_ne m n _ hij]
      | inr b =>
        have hj_val : (j : ℕ) = r + b.1 := by
          have := congrArg (fun x ↦ (finSplitEquiv hrn x : ℕ)) hj
          simpa using this
        rw [Matrix.fromBlocks_apply₂₂, Matrix.quatDualMk_apply, Matrix.zero_apply]
        by_cases hab : (a : ℕ) = (b : ℕ)
        · have hij : (i : ℕ) = (j : ℕ) := by omega
          have hmin1 : (a : ℕ) < min (m - r) (n - r) := by omega
          have hmin2 : (i : ℕ) < min m n := by omega
          rw [Matrix.rectDiagonal_apply_same (m - r) (n - r) _ a b hab hmin1,
            Matrix.rectDiagonal_apply_same m n _ i j hij hmin2]
          have hnot : ¬ (i : ℕ) < r := by omega
          simp only [μ, dite_eq_right hnot]
          have hidx : (⟨(i : ℕ) - r, by omega⟩ : Fin (min (m - r) (n - r))) = ⟨a.1, hmin1⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hidx, ← dqMk_def]
          apply dq_ext
          · rw [dqSt_dqMk, dqSt_coe, fst_inr]; simp
          · rw [dqInf_dqMk, dqInf_coe, snd_inr]
        · have hij : (i : ℕ) ≠ (j : ℕ) := by omega
          rw [Matrix.rectDiagonal_apply_ne (m - r) (n - r) _ hab,
            Matrix.rectDiagonal_apply_ne m n _ hij, ← dqMk_def]
          apply dq_ext <;> simp
  refine ⟨Vhat, Uhat, r, t, μ, hVhat_unit, hUhat_unit, hrt, ht_min, hanti_μ, hpart_μ,
    hVhatBUhat, ?_⟩
  intro V' U' r' t' μ' hV' hU' hr' ht' hanti' hpart' hB'
  exact dualQuat_svd_unique hV' hU' hVhat_unit hUhat_unit hr' ht' hrt ht_min hanti' hanti_μ
    hpart' hpart_μ hB' hVhatBUhat

/-! ### Canonical Singular Values, Appreciable Rank, and Rank -/

/-- Canonical antitone tuple of `min m n` dual-number singular values of `B` (Section 6). -/
noncomputable def dualQuatSingularValues {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    Fin (min m n) → ℝ[ε] :=
  (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The *appreciable rank* of `B`: the number `r` of positive appreciable singular values. -/
noncomputable def dualQuatAppreciableRank {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : ℕ :=
  (thm_6_1 B).choose_spec.choose_spec.choose

/-- The *rank* of `B`: the number `t` of positive (appreciable or infinitesimal) singular values. -/
noncomputable def dualQuatRank {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : ℕ :=
  (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose

/-- The appreciable rank of `B` is at most the rank of `B`. -/
theorem dualQuatAppreciableRank_le_dualQuatRank {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatAppreciableRank B ≤ dualQuatRank B :=
  (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1

/-- The rank of `B` is at most `min m n`. -/
theorem dualQuatRank_le_min {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatRank B ≤ min m n :=
  (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1

/-- The canonical singular value tuple of `B` is antitone in the lexicographic order. -/
theorem dualQuatSingularValues_antitone {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    Antitone (DualNumber.toLexProd ∘ dualQuatSingularValues B) :=
  (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1

/-- Trichotomy characterizing the positive appreciable, positive infinitesimal, and zero entries of
`dualQuatSingularValues B`. -/
theorem dualQuatSingularValues_spec {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (k : Fin (min m n)) :
    (k.1 < dualQuatAppreciableRank B →
      IsAppreciableDual (dualQuatSingularValues B k) ∧
        DualNumber.ltLex 0 (dualQuatSingularValues B k)) ∧
    (dualQuatAppreciableRank B ≤ k.1 ∧ k.1 < dualQuatRank B →
      IsInfinitesimalDual (dualQuatSingularValues B k) ∧
        DualNumber.ltLex 0 (dualQuatSingularValues B k)) ∧
    (dualQuatRank B ≤ k.1 → dualQuatSingularValues B k = 0) :=
  (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 k

/-- Existence of unitary matrices realizing `dualQuatSingularValues B`. -/
theorem exists_svd_dualQuatSingularValues {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (Vhat : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (Uhat : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]),
      Vhat ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
      Uhat ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      Vhatᴴ * B * Uhat =
        Matrix.rectDiagonal m n (fun k ↦ (dualQuatSingularValues B k : ℍ[ℝ[ε]])) :=
  ⟨(thm_6_1 B).choose, (thm_6_1 B).choose_spec.choose,
    (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1,
    (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1⟩

/-- Block-truncated form of eq. `(e20)` exhibiting the leading `t × t` positive diagonal block
`Σ_t` padded by zeros. -/
theorem exists_svd_dualQuatSingularValues_block {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (Vhat : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (Uhat : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]),
      Vhat ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
      Uhat ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      Vhatᴴ * B * Uhat =
        Matrix.rectDiagonal m n (fun k : Fin (dualQuatRank B) ↦
          (dualQuatSingularValues B ⟨k.1, lt_of_lt_of_le k.2 (dualQuatRank_le_min B)⟩ :
            ℍ[ℝ[ε]])) := by
  obtain ⟨Vhat, Uhat, hV, hU, hdiag⟩ := exists_svd_dualQuatSingularValues B
  refine ⟨Vhat, Uhat, hV, hU, ?_⟩
  rw [hdiag]
  exact rectDiagonal_eq_take (dualQuatRank_le_min B) _ fun k hk ↦ by
    rw [(dualQuatSingularValues_spec B k).2.2 hk]; simp

/-- Any ordered SVD of `B` yields `dualQuatAppreciableRank B`, `dualQuatRank B`, and
`dualQuatSingularValues B`. -/
theorem eq_dualQuatSingularValues_of_svd {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]}
    {V' : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {U' : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    {r' t' : ℕ} {μ' : Fin (min m n) → ℝ[ε]}
    (hV' : V' ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hU' : U' ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hr' : r' ≤ t') (ht' : t' ≤ min m n)
    (hanti' : Antitone (DualNumber.toLexProd ∘ μ'))
    (hpart' : ∀ k : Fin (min m n),
      (k.1 < r' → IsAppreciableDual (μ' k) ∧ DualNumber.ltLex 0 (μ' k)) ∧
      (r' ≤ k.1 ∧ k.1 < t' → IsInfinitesimalDual (μ' k) ∧ DualNumber.ltLex 0 (μ' k)) ∧
      (t' ≤ k.1 → μ' k = 0))
    (hB' : V'ᴴ * B * U' = Matrix.rectDiagonal m n (fun k ↦ (μ' k : ℍ[ℝ[ε]]))) :
    r' = dualQuatAppreciableRank B ∧ t' = dualQuatRank B ∧ μ' = dualQuatSingularValues B :=
  (thm_6_1 B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2
    V' U' r' t' μ' hV' hU' hr' ht' hanti' hpart' hB'

/-! ### Propositions 6.2 and 6.3: Appreciable Rank and Rank Properties -/

/-- **Proposition 6.2**: For every dual quaternion matrix `B = B_st + B_I ε`, the appreciable rank
of `B` equals the rank of its standard part `B_st`. -/
theorem prop_6_2 {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatAppreciableRank B = (Matrix.quatDualFst B).divRingRank := by
  obtain ⟨Vhat, Uhat, hV_unit, hU_unit, hdiag⟩ := exists_svd_dualQuatSingularValues B
  have hVst_unit : Matrix.quatDualFst Vhat ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) :=
    (Matrix.mem_unitary_quatDual_iff Vhat).mp hV_unit |>.1
  have hUst_unit : Matrix.quatDualFst Uhat ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
    (Matrix.mem_unitary_quatDual_iff Uhat).mp hU_unit |>.1
  have hfst : (Matrix.quatDualFst Vhat)ᴴ * Matrix.quatDualFst B * Matrix.quatDualFst Uhat =
      Matrix.rectDiagonal m n (fun k ↦ ((dualQuatSingularValues B k).fst : ℍ[ℝ])) := by
    have h := congrArg Matrix.quatDualFst hdiag
    rwa [Matrix.quatDualFst_mul, Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose,
      quatDualFst_rectDiagonal_coe] at h
  have hVst_star_unit : IsUnit (Matrix.quatDualFst Vhat)ᴴ := by
    have h := isUnit_of_mem_unitary_quat (Unitary.star_mem hVst_unit)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hrank_eq : (Matrix.quatDualFst B).divRingRank =
      (Matrix.rectDiagonal m n
        (fun k ↦ ((dualQuatSingularValues B k).fst : ℍ[ℝ]))).divRingRank := by
    rw [← hfst, Matrix.divRingRank_eq_of_mul_isUnit (isUnit_of_mem_unitary_quat hUst_unit),
      Matrix.divRingRank_eq_of_isUnit_mul hVst_star_unit]
  rw [hrank_eq]
  have hr_min : dualQuatAppreciableRank B ≤ min m n :=
    le_trans (dualQuatAppreciableRank_le_dualQuatRank B) (dualQuatRank_le_min B)
  symm
  refine divRingRank_rectDiagonal_prefix_nonzero hr_min (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hpos : 0 < (dualQuatSingularValues B k).fst :=
      (isAppreciable_and_zero_ltLex_iff _).mp ((dualQuatSingularValues_spec B k).1 hk)
    exact coe_real_quat_ne_zero hpos.ne'
  · by_cases hkt : k.1 < dualQuatRank B
    · have h0 : (dualQuatSingularValues B k).fst = 0 :=
        ((isInfinitesimal_and_zero_ltLex_iff _).mp
          ((dualQuatSingularValues_spec B k).2.1 ⟨hk, hkt⟩)).1
      simp [h0]
    · rw [(dualQuatSingularValues_spec B k).2.2 (Nat.le_of_not_lt hkt)]; simp

/-- **Proposition 6.3**: If `P : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` is partially unitary, then both
the appreciable rank of `P` and the rank of `P` are equal to `n`. -/
theorem prop_6_3 {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (hP : IsPartiallyUnitary P) :
    dualQuatAppreciableRank P = n ∧ dualQuatRank P = n := by
  have hnm : n ≤ m := le_of_isPartiallyUnitary hP
  rw [isPartiallyUnitary_iff] at hP
  have hst : (Matrix.quatDualFst P)ᴴ * Matrix.quatDualFst P = 1 := by
    have h := congrArg Matrix.quatDualFst hP
    rwa [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_one] at h
  have hrank_ge : n ≤ (Matrix.quatDualFst P).divRingRank := by
    calc
      n = ((Matrix.quatDualFst P)ᴴ * Matrix.quatDualFst P).divRingRank := by
        rw [hst, Matrix.divRingRank_one, Fintype.card_fin]
      _ ≤ (Matrix.quatDualFst P).divRingRank := Matrix.divRingRank_mul_le_right _ _
  have hrank_le : (Matrix.quatDualFst P).divRingRank ≤ n := by
    simpa [Fintype.card_fin] using Matrix.divRingRank_le_card_cols (Matrix.quatDualFst P)
  have happ : dualQuatAppreciableRank P = n := by
    rw [prop_6_2 P]
    exact le_antisymm hrank_le hrank_ge
  have hrank_le_min : dualQuatRank P ≤ min m n := dualQuatRank_le_min P
  have hmin_eq : min m n = n := min_eq_right hnm
  have hle : dualQuatAppreciableRank P ≤ dualQuatRank P :=
    dualQuatAppreciableRank_le_dualQuatRank P
  exact ⟨happ, by omega⟩

end Papers.arxiv_2111_12211
