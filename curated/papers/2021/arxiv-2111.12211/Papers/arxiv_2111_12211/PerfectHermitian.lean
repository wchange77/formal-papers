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

public import Papers.arxiv_2111_12211.Defs
public import Papers.arxiv_2111_12211.UnitaryDecomposition

import Mathlib.Analysis.Real.Sqrt

/-!
# Section 5: Perfect Hermitian Matrices

This module formalizes Section 5 of Liqun Qi and Ziyan Luo, *Eigenvalues and Singular Values of
Dual Quaternion Matrices* (`arXiv:2111.12211`), under standard Lean axioms.

## Main results

* `epsIdentity`, `isDualQuatPosSemidef_epsIdentity`, `hermitian_mul_self_ne_epsIdentity`,
  `not_isPerfectHermitian_epsIdentity`: the pure-infinitesimal identity matrix `I_n ε` is positive
  semidefinite Hermitian, yet for `0 < n` admits no Hermitian square root and hence is not perfect
  Hermitian.
* `epsIdentity_two_eq_sq_nonhermitian`: explicit non-Hermitian `2 × 2` dual quaternion matrix `L`
  satisfying `L * L = I_2 ε`, showing that the Hermitian condition on `L` is necessary in the
  counterexample remark of Section 5.
* `isHermitian_conjTranspose_mul_self`, `thm_5_1_zero_of_fst_eq_zero`: `Bᴴ * B` is Hermitian, and
  every eigenvalue of `Bᴴ * B` has nonnegative standard part and vanishes whenever its standard
  part is zero.
* `thm_5_1`: unitary diagonalization of `Bᴴ * B` into `r` positive appreciable eigenvalues followed
  by `n - r` exact zeros, with uniqueness of both `r` and the antitone eigenvalue tuple `d`
  (Theorem 5.1).
* `thm_5_1_block_form`: grouped contiguous block-diagonal form of Theorem 5.1 matching eq.
  `(block-diag)`.
* `cor_5_2`: `Bᴴ * B` is a perfect Hermitian matrix for every dual quaternion matrix `B`
  (Corollary 5.2).
-/

public section

namespace Papers.arxiv_2111_12211

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

/-! ### Private Helpers -/

/-- The real part of a finite sum of dual quaternions is the sum of the real parts. -/
private theorem dq_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuaternionAlgebra.re_add, ih]

/-- For a single dual quaternion `q`, `star q * q` is a dual number. -/
private theorem dq_star_mul_self_eq_coe_re (q : ℍ[ℝ[ε]]) :
    star q * q = ((star q * q).re : ℍ[ℝ[ε]]) := by
  have h := dq_star_dotProduct_self_eq_coe_re (fun _ : Unit ↦ q)
  simpa [dotProduct] using h

/-- For a single dual quaternion `q`, `(star q * q).re` is nonnegative in `DualNumber.leLex`. -/
private theorem dq_star_mul_self_re_nonneg (q : ℍ[ℝ[ε]]) :
    DualNumber.leLex 0 (star q * q).re := by
  have h := dq_star_dotProduct_self_nonneg (fun _ : Unit ↦ q)
  simpa [dotProduct] using h

/-- Antitonicity in `DualNumber.toLexProd` implies antitonicity of standard parts. -/
private theorem antitone_fst_of_antitone_toLexProd {ι : Type*} [Preorder ι] {d : ι → ℝ[ε]}
    (hd : Antitone (DualNumber.toLexProd ∘ d)) : Antitone (fun i ↦ (d i).fst) := by
  intro i j hij
  have hlex : DualNumber.leLex (d j) (d i) :=
    (DualNumber.toLexProd_le_iff (d j) (d i)).mp (hd hij)
  exact ((DualNumber.leLex_iff (d j) (d i)).mp hlex).1

/-- Cardinality of `{j : Fin n | j.1 < k}` equals `k` whenever `k ≤ n`. -/
private theorem card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
  have hbij : (Finset.univ : Finset (Fin k)).card =
      (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card := by
    refine Finset.card_bij (fun a _ ↦ ⟨a.1, lt_of_lt_of_le a.2 hk⟩) ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
    · intro a₁ _ a₂ _ h
      exact Fin.ext (congrArg (fun x : Fin n ↦ x.1) h)
    · intro j hj
      exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simpa using hbij.symm

/-- Splitting equivalence peeling off the last index of a dependent sum over `Fin (s + 1)`. -/
private def sigmaFinSuccEquiv {s : ℕ} (k : Fin (s + 1) → ℕ) :
    (Σ i : Fin s, Fin (k i.castSucc)) ⊕ Fin (k (Fin.last s)) ≃ Σ i : Fin (s + 1), Fin (k i) where
  toFun
    | Sum.inl p => ⟨p.1.castSucc, p.2⟩
    | Sum.inr q => ⟨Fin.last s, q⟩
  invFun p :=
    Fin.lastCases (fun j ↦ Sum.inr j) (fun i j ↦ Sum.inl ⟨i, j⟩) p.1 p.2
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨i, j⟩
      simp
    | inr q =>
      simp
  right_inv p := by
    rcases p with ⟨i, j⟩
    refine Fin.lastCases ?_ ?_ i j
    · intro j; simp
    · intro i j; simp

/-! ### Counterexample `M = I_n ε` and Non-Hermitian Square Root -/

/-- The pure-infinitesimal identity matrix `I_n ε = 0 + I_n ε` over `ℍ[ℝ[ε]]`. -/
def epsIdentity (n : ℕ) : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] :=
  Matrix.quatDualMk 0 1

/-- Defining formula for `epsIdentity`. -/
theorem epsIdentity_def (n : ℕ) :
    epsIdentity n = Matrix.quatDualMk (0 : Matrix (Fin n) (Fin n) ℍ[ℝ]) 1 := by rfl

@[simp]
theorem quatDualFst_epsIdentity (n : ℕ) : Matrix.quatDualFst (epsIdentity n) = 0 := by
  rw [epsIdentity_def, Matrix.quatDualFst_quatDualMk]

@[simp]
theorem quatDualSnd_epsIdentity (n : ℕ) : Matrix.quatDualSnd (epsIdentity n) = 1 := by
  rw [epsIdentity_def, Matrix.quatDualSnd_quatDualMk]

/-- The pure-infinitesimal identity matrix `I_n ε` is positive semidefinite Hermitian. -/
theorem isDualQuatPosSemidef_epsIdentity (n : ℕ) : IsDualQuatPosSemidef (epsIdentity n) := by
  rw [isDualQuatPosSemidef_def]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isHermitian_dualQuat_iff, quatDualFst_epsIdentity, quatDualSnd_epsIdentity]
    exact ⟨Matrix.isHermitian_zero, Matrix.isHermitian_one⟩
  · have hst_vec : vecSt (epsIdentity n *ᵥ x) = 0 := by
      rw [vecSt_mulVec, quatDualFst_epsIdentity, Matrix.zero_mulVec]
    have hinf_vec : vecInf (epsIdentity n *ᵥ x) = vecSt x := by
      rw [vecInf_mulVec, quatDualFst_epsIdentity, quatDualSnd_epsIdentity,
        Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    have hfst : ((star x ⬝ᵥ (epsIdentity n *ᵥ x)).re).fst = 0 := by
      have h := congrArg QuaternionAlgebra.re (dqSt_star_dotProduct x (epsIdentity n *ᵥ x))
      rw [hst_vec, dotProduct_zero, QuaternionAlgebra.re_zero] at h
      simpa [dqSt_def] using h
    have hsnd : 0 ≤ ((star x ⬝ᵥ (epsIdentity n *ᵥ x)).re).snd := by
      have h := congrArg QuaternionAlgebra.re (dqInf_star_dotProduct x (epsIdentity n *ᵥ x))
      rw [hst_vec, hinf_vec, dotProduct_zero, add_zero, quat_star_dotProduct_self] at h
      have hre : ((star x ⬝ᵥ (epsIdentity n *ᵥ x)).re).snd =
          (dqInf (star x ⬝ᵥ (epsIdentity n *ᵥ x))).re := by
        rw [dqInf_def]; rfl
      rw [hre, h]
      change 0 ≤ ∑ i : Fin n, Quaternion.normSq (vecSt x i)
      exact Finset.sum_nonneg fun i _ ↦ Quaternion.normSq_nonneg
    exact (DualNumber.zero_leLex_iff _).mpr (Or.inr ⟨hfst, hsnd⟩)

/-- For `0 < n`, no Hermitian dual quaternion matrix `L` satisfies `L * L = I_n ε`. -/
theorem hermitian_mul_self_ne_epsIdentity {n : ℕ} (hn : 0 < n)
    {L : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hL : L.IsHermitian) :
    L * L ≠ epsIdentity n := by
  intro hsq
  have hLst_herm : (Matrix.quatDualFst L).IsHermitian := (isHermitian_dualQuat_iff L).mp hL |>.1
  have hLst_sq : (Matrix.quatDualFst L)ᴴ * Matrix.quatDualFst L = 0 := by
    have h := congrArg Matrix.quatDualFst hsq
    rw [Matrix.quatDualFst_mul, quatDualFst_epsIdentity] at h
    rwa [hLst_herm.eq]
  have hLst_zero : Matrix.quatDualFst L = 0 := by
    apply Matrix.ext; intro i j
    let v : Fin n → ℍ[ℝ] := fun k ↦ Matrix.quatDualFst L k j
    have hv : star v ⬝ᵥ v = 0 := by
      have hjj := congrFun (congrFun hLst_sq j) j
      simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hjj
    have hv0 : v = 0 := (quat_star_dotProduct_self_eq_zero_iff v).mp hv
    exact congrFun hv0 i
  have h01 : (0 : Matrix (Fin n) (Fin n) ℍ[ℝ]) = 1 := by
    have h := congrArg Matrix.quatDualSnd hsq
    rw [Matrix.quatDualSnd_mul, quatDualSnd_epsIdentity, hLst_zero,
      Matrix.zero_mul, Matrix.mul_zero, add_zero] at h
    exact h
  have hent := congrFun (congrFun h01 ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at hent
  exact zero_ne_one hent

/-- For `0 < n`, the positive semidefinite Hermitian matrix `I_n ε` is not perfect Hermitian. -/
theorem not_isPerfectHermitian_epsIdentity {n : ℕ} (hn : 0 < n) :
    ¬ IsPerfectHermitian (epsIdentity n) := by
  rw [isPerfectHermitian_def]
  rintro ⟨_, L, hL, hsq⟩
  exact hermitian_mul_self_ne_epsIdentity hn ((isDualQuatPosSemidef_def L).mp hL).1 hsq.symm

/-- Explicit non-Hermitian `2 × 2` dual quaternion matrix `L` satisfying `L * L = I_2 ε`, showing
that `L` must be restricted to Hermitian matrices in the Section 5 square-root remark. -/
theorem epsIdentity_two_eq_sq_nonhermitian :
    ∃ L : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]], ¬ L.IsHermitian ∧ L * L = epsIdentity 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![0, 1], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![0, 0], ![1, 0]]
  refine ⟨Matrix.quatDualMk A B, ?_, ?_⟩
  · intro hH
    have hA : A.IsHermitian := by
      have h := (isHermitian_dualQuat_iff (Matrix.quatDualMk A B)).mp hH |>.1
      rwa [Matrix.quatDualFst_quatDualMk] at h
    have h01 := congrFun (congrFun hA.eq 0) 1
    simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, star_zero] at h01
    exact zero_ne_one h01
  · rw [epsIdentity_def, Matrix.quatDualMk_mul]
    congr 1
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [A, B]

/-! ### Theorem 5.1: Spectral Structure of `Bᴴ * B` -/

/-- For any dual quaternion matrix `B`, the product `Bᴴ * B` is Hermitian. -/
theorem isHermitian_conjTranspose_mul_self {m n : Type*} [Fintype m]
    (B : Matrix m n ℍ[ℝ[ε]]) : (Bᴴ * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Every canonical eigenvalue of `Bᴴ * B` has nonnegative standard part, and vanishes identically
whenever its standard part is zero. -/
theorem thm_5_1_zero_of_fst_eq_zero {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (i : Fin n) :
    0 ≤ (hermitianEigenvalues (Bᴴ * B) (isHermitian_conjTranspose_mul_self B) i).fst ∧
      ((hermitianEigenvalues (Bᴴ * B) (isHermitian_conjTranspose_mul_self B) i).fst = 0 →
        hermitianEigenvalues (Bᴴ * B) (isHermitian_conjTranspose_mul_self B) i = 0) := by
  have hpsd : IsDualQuatPosSemidef (Bᴴ * B) := isDualQuatPosSemidef_conjTranspose_mul_self B
  have hA : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  let d : Fin n → ℝ[ε] := hermitianEigenvalues (Bᴴ * B) hA
  have hnonneg : DualNumber.leLex 0 (d i) := (thm_4_4 hA).2.2.1.mp hpsd i
  have hfst_nonneg : 0 ≤ (d i).fst := ((DualNumber.leLex_iff 0 (d i)).mp hnonneg).1
  refine ⟨hfst_nonneg, fun hfst0 ↦ ?_⟩
  obtain ⟨U, hU_unit, hU_diag⟩ := exists_unitary_diagonal_hermitianEigenvalues (Bᴴ * B) hA
  let e : Fin n → ℍ[ℝ[ε]] := Pi.single i (1 : ℍ[ℝ[ε]])
  let u : Fin n → ℍ[ℝ[ε]] := U *ᵥ e
  have hu_quad : star u ⬝ᵥ ((Bᴴ * B) *ᵥ u) = (d i : ℍ[ℝ[ε]]) := by
    have h1 : star u ⬝ᵥ ((Bᴴ * B) *ᵥ u) =
        star e ⬝ᵥ (Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ[ε]])) *ᵥ e) := by
      calc
        star u ⬝ᵥ ((Bᴴ * B) *ᵥ u)
            = star (Uᴴᴴ *ᵥ e) ⬝ᵥ ((Bᴴ * B) *ᵥ (U *ᵥ e)) := by
              rw [Matrix.conjTranspose_conjTranspose]
        _ = star e ⬝ᵥ (Uᴴ *ᵥ ((Bᴴ * B) *ᵥ (U *ᵥ e))) := (star_dotProduct_mulVec Uᴴ e _).symm
        _ = star e ⬝ᵥ ((Uᴴ * (Bᴴ * B) * U) *ᵥ e) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star e ⬝ᵥ (Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ[ε]])) *ᵥ e) := by rw [hU_diag]
    rw [h1, dotProduct, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  let w : Fin m → ℍ[ℝ[ε]] := B *ᵥ u
  have hw_eq : star w ⬝ᵥ w = (d i : ℍ[ℝ[ε]]) := by
    calc
      star w ⬝ᵥ w = star (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := rfl
      _ = star (Bᴴᴴ *ᵥ u) ⬝ᵥ (B *ᵥ u) := by rw [Matrix.conjTranspose_conjTranspose]
      _ = star u ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ u)) := (star_dotProduct_mulVec Bᴴ u (B *ᵥ u)).symm
      _ = star u ⬝ᵥ ((Bᴴ * B) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = (d i : ℍ[ℝ[ε]]) := hu_quad
  have hw_st : vecSt w = 0 := by
    have hst : star (vecSt w) ⬝ᵥ vecSt w = 0 := by
      rw [← dqSt_star_dotProduct, hw_eq, dqSt_coe, hfst0]
      simp
    exact (quat_star_dotProduct_self_eq_zero_iff (vecSt w)).mp hst
  have hsnd0 : (d i).snd = 0 := by
    have hinf := congrArg dqInf hw_eq
    rw [dqInf_star_dotProduct, hw_st, dqInf_coe] at hinf
    simp only [star_zero, zero_dotProduct, dotProduct_zero, add_zero] at hinf
    simpa using congrArg QuaternionAlgebra.re hinf.symm
  exact TrivSqZeroExt.ext hfst0 hsnd0

/-- Unitary diagonalization of `Bᴴ * B` with `r ≤ n` positive appreciable eigenvalues followed by
`n - r` zero eigenvalues, together with uniqueness of both `r` and the sorted eigenvalue tuple. -/
theorem thm_5_1 {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) (r : ℕ) (d : Fin n → ℝ[ε]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      r ≤ n ∧
      Antitone (DualNumber.toLexProd ∘ d) ∧
      Uᴴ * (Bᴴ * B) * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) ∧
      (∀ i : Fin n, (i.1 < r → 0 < (d i).fst) ∧ (r ≤ i.1 → d i = 0)) ∧
      (∀ (U' : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) (r' : ℕ) (d' : Fin n → ℝ[ε]),
        U' ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) →
        r' ≤ n →
        Antitone (DualNumber.toLexProd ∘ d') →
        U'ᴴ * (Bᴴ * B) * U' = Matrix.diagonal (fun i ↦ (d' i : ℍ[ℝ[ε]])) →
        (∀ i : Fin n, (i.1 < r' → 0 < (d' i).fst) ∧ (r' ≤ i.1 → d' i = 0)) →
        r' = r ∧ d' = d) := by
  have hA : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  let d : Fin n → ℝ[ε] := hermitianEigenvalues (Bᴴ * B) hA
  have hd_anti : Antitone (DualNumber.toLexProd ∘ d) := hermitianEigenvalues_antitone (Bᴴ * B) hA
  have hfst_anti : Antitone (fun i ↦ (d i).fst) := antitone_fst_of_antitone_toLexProd hd_anti
  obtain ⟨U, hU_unit, hU_diag⟩ := exists_unitary_diagonal_hermitianEigenvalues (Bᴴ * B) hA
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < (d i).fst
  let r : ℕ := S.card
  have hr_le : r ≤ n := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ 0 < (d i).fst)
    simpa [r, S] using h
  have hpart : ∀ i : Fin n, (i.1 < r → 0 < (d i).fst) ∧ (r ≤ i.1 → d i = 0) := by
    intro i
    constructor
    · intro hi
      by_contra hnpos
      have hsub : S ⊆ Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 := by
        intro j hj
        have hj_pos : 0 < (d j).fst := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        by_contra hj_ge
        have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj_ge)
        exact hnpos (lt_of_lt_of_le hj_pos (hfst_anti hij))
      have hcard := Finset.card_le_card hsub
      rw [card_filter_lt_fin (Nat.le_of_lt i.2)] at hcard
      omega
    · intro hi
      have hnpos : ¬ 0 < (d i).fst := by
        intro hpos
        have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1) ⊆ S := by
          intro j hj
          have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_lt_of_le hpos (hfst_anti hji)⟩
        have hcard := Finset.card_le_card hsub
        rw [card_filter_lt_fin i.2] at hcard
        omega
      have hzero_spec := thm_5_1_zero_of_fst_eq_zero B i
      have hfst0 : (d i).fst = 0 := le_antisymm (le_of_not_gt hnpos) hzero_spec.1
      exact hzero_spec.2 hfst0
  refine ⟨U, r, d, hU_unit, hr_le, hd_anti, hU_diag, hpart, ?_⟩
  intro U' r' d' hU' hr' hd' hdiag' hpart'
  have hd_eq : d' = d :=
    dualQuat_hermitian_diagonal_unique hU' hU_unit hd' hd_anti hdiag' hU_diag
  have hr_eq : r' = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let i : Fin n := ⟨r', lt_of_lt_of_le hlt hr_le⟩
      have h0 : d' i = 0 := (hpart' i).2 (le_refl r')
      have hpos : 0 < (d i).fst := (hpart i).1 hlt
      rw [← hd_eq, h0] at hpos
      simp at hpos
    · let i : Fin n := ⟨r, lt_of_lt_of_le hgt hr'⟩
      have h0 : d i = 0 := (hpart i).2 (le_refl r)
      have hpos : 0 < (d' i).fst := (hpart' i).1 hgt
      rw [hd_eq, h0] at hpos
      simp at hpos
  exact ⟨hr_eq, hd_eq⟩

/-- Grouped contiguous block-diagonal form of the unitary decomposition of `Bᴴ * B`, separating
the `s` blocks of strictly decreasing positive standard-part eigenvalues `λ_1 > … > λ_s > 0`
(with antitone infinitesimal parts `λ_{i,1} ≥ … ≥ λ_{i,k_i}`) from the trailing zero block of
size `z`. -/
theorem thm_5_1_block_form {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (s : ℕ) (k : Fin s → ℕ) (z : ℕ) (lam : Fin s → ℝ) (lamInf : ∀ i : Fin s, Fin (k i) → ℝ)
      (e : (Σ i : Fin s, Fin (k i)) ⊕ Fin z ≃ Fin n)
      (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])),
      (∀ i, 0 < k i) ∧
      (∑ i, k i) + z = n ∧
      StrictAnti lam ∧
      (∀ i, 0 < lam i) ∧
      (∀ i, Antitone (lamInf i)) ∧
      (∀ p q : Σ i : Fin s, Fin (k i),
        e (Sum.inl p) ≤ e (Sum.inl q) ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) ≤ q.2)) ∧
      (∀ (p : Σ i : Fin s, Fin (k i)) (q : Fin z), e (Sum.inl p) < e (Sum.inr q)) ∧
      (∀ q₁ q₂ : Fin z, e (Sum.inr q₁) ≤ e (Sum.inr q₂) ↔ q₁ ≤ q₂) ∧
      U.1ᴴ * (Bᴴ * B) * U.1 =
        Matrix.diagonal (fun t ↦
          match e.symm t with
          | Sum.inl p =>
              ((TrivSqZeroExt.inl (lam p.1) +
                TrivSqZeroExt.inr (lamInf p.1 p.2) : ℝ[ε]) : ℍ[ℝ[ε]])
          | Sum.inr _ => 0) ∧
      (∀ p : Σ i : Fin s, Fin (k i),
        hermitianEigenvalues (Bᴴ * B) (isHermitian_conjTranspose_mul_self B)
            (e (Sum.inl p)) =
          TrivSqZeroExt.inl (lam p.1) + TrivSqZeroExt.inr (lamInf p.1 p.2)) ∧
      (∀ q : Fin z,
        hermitianEigenvalues (Bᴴ * B) (isHermitian_conjTranspose_mul_self B)
          (e (Sum.inr q)) = 0) ∧
      (∀ i, k i = (Finset.univ.filter fun t : Fin n ↦
        (hermitianEigenvalues (Bᴴ * B)
          (isHermitian_conjTranspose_mul_self B) t).fst = lam i).card) ∧
      z = (Finset.univ.filter fun t : Fin n ↦
        (hermitianEigenvalues (Bᴴ * B) (isHermitian_conjTranspose_mul_self B) t).fst = 0 ∧
        (hermitianEigenvalues (Bᴴ * B) (isHermitian_conjTranspose_mul_self B) t).snd = 0).card := by
  have hA : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  let d : Fin n → ℝ[ε] := hermitianEigenvalues (Bᴴ * B) hA
  obtain ⟨r, k₀, lam₀, lamInf₀, e₀, U, hk₀_pos, hk₀_sum, hlam₀_anti, hlamInf₀_anti, he₀_ord,
    hU_diag, _, hcard₀⟩ := thm_4_1_block_form hA
  let d₀ : Fin n → ℝ[ε] := fun t ↦
    TrivSqZeroExt.inl (lam₀ (e₀.symm t).1) +
      TrivSqZeroExt.inr (lamInf₀ (e₀.symm t).1 (e₀.symm t).2)
  have hd₀_anti : Antitone (DualNumber.toLexProd ∘ d₀) := by
    intro t₁ t₂ ht
    cases hp : e₀.symm t₁ with
    | mk i₁ j₁ =>
      cases hq : e₀.symm t₂ with
      | mk i₂ j₂ =>
        have hord := (he₀_ord ⟨i₁, j₁⟩ ⟨i₂, j₂⟩).mp
          (by rw [← hp, ← hq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ht)
        rw [Function.comp_apply, Function.comp_apply, DualNumber.toLexProd_le_iff,
          DualNumber.leLex_def]
        rcases hord with hlt | ⟨heq, hle⟩
        · left
          simpa [d₀, hp, hq] using hlam₀_anti hlt
        · right
          dsimp only at heq hle
          subst heq
          refine ⟨by simp [d₀, hp, hq], ?_⟩
          have h1 : (d₀ t₁).snd = lamInf₀ i₁ j₁ := by
            dsimp only [d₀]
            rw [hp]
            simp
          have h2 : (d₀ t₂).snd = lamInf₀ i₁ j₂ := by
            dsimp only [d₀]
            rw [hq]
            simp
          rw [h1, h2]
          exact hlamInf₀_anti i₁ (Fin.le_def.mpr hle)
  have hd_eq_d₀ : d = d₀ :=
    (eq_hermitianEigenvalues_of_unitary_diagonal hA U.2 hd₀_anti hU_diag).symm
  have hd_e₀ : ∀ p : Σ i : Fin r, Fin (k₀ i),
      d (e₀ p) = TrivSqZeroExt.inl (lam₀ p.1) + TrivSqZeroExt.inr (lamInf₀ p.1 p.2) := by
    intro p
    rw [hd_eq_d₀]
    dsimp only [d₀]
    rw [Equiv.symm_apply_apply]
  have hlam₀_nonneg : ∀ i : Fin r, 0 ≤ lam₀ i := by
    intro i
    have h0 := (thm_5_1_zero_of_fst_eq_zero B (e₀ ⟨i, ⟨0, hk₀_pos i⟩⟩)).1
    have hfst : (d (e₀ ⟨i, ⟨0, hk₀_pos i⟩⟩)).fst = lam₀ i := by
      rw [hd_e₀]; simp
    simpa [d, hfst] using h0
  by_cases hall : ∀ i : Fin r, 0 < lam₀ i
  · let e : (Σ i : Fin r, Fin (k₀ i)) ⊕ Fin 0 ≃ Fin n :=
      (Equiv.sumEmpty (Σ i : Fin r, Fin (k₀ i)) (Fin 0)).trans e₀
    have he_inl : ∀ p : Σ i : Fin r, Fin (k₀ i), e (Sum.inl p) = e₀ p := fun _ ↦ rfl
    have he_symm : ∀ t : Fin n, e.symm t = Sum.inl (e₀.symm t) := fun _ ↦ rfl
    have hz_card : (0 : ℕ) =
        (Finset.univ.filter fun t : Fin n ↦ (d t).fst = 0 ∧ (d t).snd = 0).card := by
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ht0
      have hpos : 0 < (d t).fst := by
        rw [hd_eq_d₀]
        simpa [d₀] using hall (e₀.symm t).1
      linarith [ht0.1]
    refine ⟨r, k₀, 0, lam₀, lamInf₀, e, U, hk₀_pos, by simpa using hk₀_sum, hlam₀_anti, hall,
      hlamInf₀_anti, ?_, ?_, ?_, ?_, ?_, ?_, hcard₀, hz_card⟩
    · intro p q; exact he₀_ord p q
    · intro _ q; exact Fin.elim0 q
    · intro q₁; exact Fin.elim0 q₁
    · exact hU_diag
    · intro p; exact hd_e₀ p
    · intro q; exact Fin.elim0 q
  · push Not at hall
    obtain ⟨i₀, hi₀_le⟩ := hall
    have hi₀_zero : lam₀ i₀ = 0 := le_antisymm hi₀_le (hlam₀_nonneg i₀)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ i₀))
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hi₀_last : i₀ = Fin.last s := by
      by_contra hne
      have hlt : i₀ < Fin.last s := lt_of_le_of_ne (Fin.le_last i₀) hne
      have hgt := hlam₀_anti hlt
      linarith [hlam₀_nonneg (Fin.last s)]
    have hlast_zero : lam₀ (Fin.last s) = 0 := hi₀_last ▸ hi₀_zero
    let k : Fin s → ℕ := fun i ↦ k₀ i.castSucc
    let z : ℕ := k₀ (Fin.last s)
    let lam : Fin s → ℝ := fun i ↦ lam₀ i.castSucc
    let lamInf : ∀ i : Fin s, Fin (k i) → ℝ := fun i j ↦ lamInf₀ i.castSucc j
    let e : (Σ i : Fin s, Fin (k i)) ⊕ Fin z ≃ Fin n := (sigmaFinSuccEquiv k₀).trans e₀
    have he_inl : ∀ p : Σ i : Fin s, Fin (k i), e (Sum.inl p) = e₀ ⟨p.1.castSucc, p.2⟩ :=
      fun _ ↦ rfl
    have he_inr : ∀ q : Fin z, e (Sum.inr q) = e₀ ⟨Fin.last s, q⟩ := fun _ ↦ rfl
    have hlam_pos : ∀ i : Fin s, 0 < lam i := fun i ↦ by
      have hlt : lam₀ (Fin.last s) < lam₀ i.castSucc := hlam₀_anti (Fin.castSucc_lt_last i)
      simpa [lam, hlast_zero] using hlt
    have hsum : (∑ i : Fin s, k i) + z = n := by
      have h := Fin.sum_univ_castSucc k₀
      simpa [k, z, hk₀_sum] using h.symm
    have hd_inr : ∀ q : Fin z, d (e (Sum.inr q)) = 0 := by
      intro q
      have hfst0 : (d (e (Sum.inr q))).fst = 0 := by
        rw [he_inr, hd_e₀]
        simpa using hlast_zero
      exact (thm_5_1_zero_of_fst_eq_zero B (e (Sum.inr q))).2 hfst0
    have hdiag_block :
        U.1ᴴ * (Bᴴ * B) * U.1 =
          Matrix.diagonal (fun t ↦
            match e.symm t with
            | Sum.inl p =>
                ((TrivSqZeroExt.inl (lam p.1) +
                  TrivSqZeroExt.inr (lamInf p.1 p.2) : ℝ[ε]) : ℍ[ℝ[ε]])
            | Sum.inr _ => 0) := by
      rw [hU_diag]
      congr 1; funext t
      cases hst : e.symm t with
      | inl p =>
        have ht : t = e₀ ⟨p.1.castSucc, p.2⟩ := by
          have := congrArg e hst
          simpa [he_inl] using this
        subst ht
        rw [Equiv.symm_apply_apply]
      | inr q =>
        have ht : t = e (Sum.inr q) := by
          have := congrArg e hst
          simpa using this
        have hdt0 : d t = 0 := by rw [ht]; exact hd_inr q
        have hdt_eq : (d t : ℍ[ℝ[ε]]) =
            ((TrivSqZeroExt.inl (lam₀ (e₀.symm t).1) +
              TrivSqZeroExt.inr (lamInf₀ (e₀.symm t).1 (e₀.symm t).2) : ℝ[ε]) : ℍ[ℝ[ε]]) := by
          rw [hd_eq_d₀]
        rw [← hdt_eq, hdt0]
        simp
    have hz_card : z =
        (Finset.univ.filter fun t : Fin n ↦ (d t).fst = 0 ∧ (d t).snd = 0).card := by
      have hfilt : (Finset.univ.filter fun t : Fin n ↦ (d t).fst = lam₀ (Fin.last s)) =
          Finset.univ.filter fun t : Fin n ↦ (d t).fst = 0 ∧ (d t).snd = 0 := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlast_zero]
        refine ⟨fun hf ↦ ?_, fun h0 ↦ h0.1⟩
        have hdt0 : d t = 0 := (thm_5_1_zero_of_fst_eq_zero B t).2 hf
        rw [hdt0]
        simp
      rw [← hfilt]
      exact hcard₀ (Fin.last s)
    refine ⟨s, k, z, lam, lamInf, e, U, fun i ↦ hk₀_pos i.castSucc, hsum,
      fun i j hij ↦ hlam₀_anti (Fin.castSucc_lt_castSucc_iff.mpr hij), hlam_pos,
      fun i ↦ hlamInf₀_anti i.castSucc, ?_, ?_, ?_, hdiag_block, ?_, hd_inr,
      fun i ↦ hcard₀ i.castSucc, hz_card⟩
    · intro p q
      rw [he_inl, he_inl, he₀_ord]
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · intro p q
      rw [he_inl, he_inr]
      refine lt_of_le_of_ne ((he₀_ord _ _).mpr (Or.inl (Fin.castSucc_lt_last p.1))) ?_
      intro heq
      have hp := e₀.injective heq
      have h1 : p.1.castSucc = Fin.last s := congrArg Sigma.fst hp
      exact (Fin.castSucc_lt_last p.1).ne h1
    · intro q₁ q₂
      rw [he_inr, he_inr, he₀_ord]
      simp
    · intro p
      rw [he_inl]
      exact hd_e₀ ⟨p.1.castSucc, p.2⟩

/-! ### Corollary 5.2: `Bᴴ * B` Is Perfect Hermitian -/

/-- For any dual quaternion matrix `B`, the Hermitian product `Bᴴ * B` is a perfect Hermitian
matrix. -/
theorem cor_5_2 {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    IsPerfectHermitian (Bᴴ * B) := by
  rw [isPerfectHermitian_def]
  refine ⟨isDualQuatPosSemidef_conjTranspose_mul_self B, ?_⟩
  obtain ⟨U, r, d, hU_unit, _, _, hU_diag, hpart, _⟩ := thm_5_1 B
  have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU_unit).1
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU_unit).2
  let s : Fin n → ℝ[ε] := fun i ↦ dualSqrt (d i)
  let Ds : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := Matrix.diagonal (fun i ↦ (s i : ℍ[ℝ[ε]]))
  let L : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := U * Ds * Uᴴ
  have hs_nonneg : ∀ i : Fin n, DualNumber.leLex 0 (s i) := by
    intro i
    by_cases hi : i.1 < r
    · have hpos : 0 < (d i).fst := (hpart i).1 hi
      have hs_pos : 0 < (s i).fst := by
        dsimp only [s]
        rw [fst_dualSqrt_of_pos hpos]
        exact Real.sqrt_pos.mpr hpos
      exact (DualNumber.zero_leLex_iff (s i)).mpr (Or.inl hs_pos)
    · have hdi0 : d i = 0 := (hpart i).2 (Nat.le_of_not_lt hi)
      have hsi0 : s i = 0 := by simp [s, hdi0]
      rw [hsi0]
      exact DualNumber.leLex_refl 0
  have hs_sq : ∀ i : Fin n, s i * s i = d i := by
    intro i
    by_cases hi : i.1 < r
    · exact dualSqrt_mul_self ((hpart i).1 hi)
    · have hdi0 : d i = 0 := (hpart i).2 (Nat.le_of_not_lt hi)
      simp [s, hdi0]
  have hL_herm : L.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [L]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hDs_star : Dsᴴ = Ds := by
      dsimp only [Ds]
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext i; simp
    rw [hDs_star, Matrix.mul_assoc]
  have hL_psd : IsDualQuatPosSemidef L := by
    rw [isDualQuatPosSemidef_def]
    refine ⟨hL_herm, fun x ↦ ?_⟩
    let y : Fin n → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
    have hquad : star x ⬝ᵥ (L *ᵥ x) = star y ⬝ᵥ (Ds *ᵥ y) := by
      calc
        star x ⬝ᵥ (L *ᵥ x) = star x ⬝ᵥ (U *ᵥ (Ds *ᵥ y)) := by
          simp only [L, y, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = star y ⬝ᵥ (Ds *ᵥ y) := star_dotProduct_mulVec U x (Ds *ᵥ y)
    have hre : (star x ⬝ᵥ (L *ᵥ x)).re = ∑ i : Fin n, s i * (star (y i) * y i).re := by
      rw [hquad, dotProduct, dq_re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Ds]
      rw [Pi.star_apply, Matrix.mulVec_diagonal, ← mul_assoc,
        ← coe_dualNumber_commute (s i) (star (y i)), mul_assoc, dq_star_mul_self_eq_coe_re (y i)]
      change ((s i : ℍ[ℝ[ε]]) * ((star (y i) * y i).re : ℍ[ℝ[ε]])).re =
        s i * (star (y i) * y i).re
      simp
    rw [hre]
    exact sum_nonneg_leLex Finset.univ _ fun i _ ↦
      mul_nonneg_leLex (hs_nonneg i) (dq_star_mul_self_re_nonneg (y i))
  have hDs_sq : Ds * Ds = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) := by
    dsimp only [Ds]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Quaternion.coe_mul, hs_sq i]
  have hL_sq : Bᴴ * B = L * L := by
    calc
      Bᴴ * B = (U * Uᴴ) * (Bᴴ * B) * (U * Uᴴ) := by
        rw [hUR, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * (Bᴴ * B) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Ds * Ds) * Uᴴ := by rw [hU_diag, hDs_sq]
      _ = U * Ds * (Uᴴ * U) * Ds * Uᴴ := by
        simp only [hUL, Matrix.mul_one, Matrix.mul_assoc]
      _ = L * L := by simp only [L, Matrix.mul_assoc]
  exact ⟨L, hL_psd, hL_sq⟩

end Papers.arxiv_2111_12211
