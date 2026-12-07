module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, "The
   eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer
   program", arXiv:2203.02273, https://arxiv.org/abs/2203.02273. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02273.QuaternionDetEigen

import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Quaternionic Cauchy–Binet Formula

This module formalizes the unitary last-column completion lemma and Theorem 3.1
(`\label{cauchy}`, the quaternionic Cauchy–Binet type formula for Chen's determinant) from
Section 3.1 of Yuchao He, Mengda Wu, and Yonghui Xia (`arXiv:2203.02273`).

## Main declarations

- `Papers.arxiv_2203_02273.exists_unitary_lastCol_eq`: unitary completion of any unit
  quaternion vector as the last column of a unitary matrix via
  `TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq`.
- `Papers.arxiv_2203_02273.qdet_cauchy_binet`,
  `Papers.arxiv_2203_02273.qdet_cauchy_binet_quatHermitianEigenvalues`: Theorem 3.1,
  $\left(\prod_{k \ne i_0} \lambda_k(A)\right) \det((B \mid v)^* (B \mid v)) = \det(B^* A B)$.

## Source correspondence

- Section 3.1 (`main.tex`, lines 224–239): Theorem 3.1.
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix

private lemma isUnit_of_left_inv_quat {n : ℕ}
    {L M : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hLM : L * M = 1) : IsUnit M := by
  have hq : L.quatToReal * M.quatToReal = 1 := by
    rw [← Matrix.quatToReal_mul, hLM, Matrix.quatToReal_one]
  exact Matrix.isUnit_quatToReal_iff.mp
    ⟨⟨M.quatToReal, L.quatToReal,
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hq, hq⟩, rfl⟩

/-! ### 1. Unitary Completion and Zero-Eigenvalue Reduction -/

/-- Any unit quaternion vector $v \in \mathbb{H}^{n+1}$ ($v^* v = 1$) occurs as the last column
of a quaternion unitary matrix $W \in U(n + 1, \mathbb{H})$. -/
theorem exists_unitary_lastCol_eq {n : ℕ} (v : Fin (n + 1) → Quaternion ℝ)
    (hv : star v ⬝ᵥ v = 1) :
    ∃ W ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)),
      ∀ i : Fin (n + 1), W i (Fin.last n) = v i := by
  let x : PiLp 2 (fun _ : Fin (n + 1) ↦ Quaternion ℝ) := WithLp.toLp 2 v
  have hxsq : ‖x‖ ^ 2 = 1 := by
    have h := TauCeti.star_dotProduct_self_ofLp x
    rw [WithLp.ofLp_toLp, hv] at h
    exact Quaternion.coe_inj.mp h.symm
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  obtain ⟨W, hW⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (Fin.last n) hx
  refine ⟨W.1, W.2, fun i ↦ ?_⟩
  have hi := congrFun (congrArg WithLp.ofLp hW) i
  simpa [TauCeti.quaternionUnitaryIsometry_apply, x, Matrix.mulVec_single, mul_one] using hi

private lemma exists_unitary_lastCol_diag_of_zero_eigen {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hA : A.IsHermitian)
    {v : Fin (n + 1) → Quaternion ℝ}
    (hv_norm : star v ⬝ᵥ v = 1)
    (hv_eig : A *ᵥ v = 0) :
    ∃ (V : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))) (lam₀ : Fin n → ℝ),
      (∀ i : Fin (n + 1), V.1 i (Fin.last n) = v i) ∧
      V.1ᴴ * A * V.1 =
        Matrix.diagonal (Fin.lastCases (0 : Quaternion ℝ) fun k ↦ (lam₀ k : Quaternion ℝ)) := by
  obtain ⟨W, hW_mem, hW_last⟩ := exists_unitary_lastCol_eq v hv_norm
  have hWm := hW_mem
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hWm
  let B := Wᴴ * A * W
  have hB_herm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, ← Matrix.mul_assoc]
  have hB_last_col : ∀ i : Fin (n + 1), B i (Fin.last n) = 0 := by
    intro i
    have hAW : ∀ k : Fin (n + 1), (A * W) k (Fin.last n) = 0 := fun k ↦ by
      rw [Matrix.mul_apply]
      simpa [hW_last, Matrix.mulVec, dotProduct] using congrFun hv_eig k
    dsimp [B]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hAW k, mul_zero]
  have hB_last_row : ∀ j : Fin (n + 1), B (Fin.last n) j = 0 := by
    intro j
    have hst : B (Fin.last n) j = star (B j (Fin.last n)) := by
      have := congrFun (congrFun hB_herm.eq (Fin.last n)) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hst, hB_last_col j, star_zero]
  let B₀ : Matrix (Fin n) (Fin n) (Quaternion ℝ) := B.submatrix Fin.castSucc Fin.castSucc
  have hB₀_herm : B₀.IsHermitian := hB_herm.submatrix Fin.castSucc
  obtain ⟨U₀, lam₀, _, hdiag₀⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hB₀_herm
  have hU₀m := U₀.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU₀m
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) := borderOne U₀.1
  have hU_conj : Uᴴ = borderOne U₀.1ᴴ := by
    refine Matrix.ext fun i j ↦ ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [U, Matrix.conjTranspose_apply, borderOne_last_last, borderOne_last_castSucc,
        borderOne_castSucc_last, borderOne_castSucc_castSucc]
  have hU_mem : U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    constructor
    · refine Matrix.ext fun i j ↦ ?_
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp only [U, hU_conj, Matrix.mul_apply, Fin.sum_univ_castSucc, borderOne_castSucc_castSucc,
          borderOne_castSucc_last, borderOne_last_castSucc, borderOne_last_last, mul_zero,
          zero_mul, add_zero, zero_add, mul_one, Matrix.one_apply, Fin.castSucc_inj,
          Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, ↓reduceIte,
          Finset.sum_const_zero]
      exact congrFun (congrFun hU₀m.1 _) _
    · refine Matrix.ext fun i j ↦ ?_
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp only [U, hU_conj, Matrix.mul_apply, Fin.sum_univ_castSucc, borderOne_castSucc_castSucc,
          borderOne_castSucc_last, borderOne_last_castSucc, borderOne_last_last, mul_zero,
          zero_mul, add_zero, zero_add, mul_one, Matrix.one_apply, Fin.castSucc_inj,
          Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, ↓reduceIte,
          Finset.sum_const_zero]
      exact congrFun (congrFun hU₀m.2 _) _
  have hUm := hU_mem
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUm
  have hWU_mem : W * U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    constructor
    · calc (W * U)ᴴ * (W * U) = Uᴴ * (Wᴴ * W) * U := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * U := by rw [hWm.1, Matrix.mul_one]
        _ = 1 := hUm.1
    · calc (W * U) * (W * U)ᴴ = W * (U * Uᴴ) * Wᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = W * Wᴴ := by rw [hUm.2, Matrix.mul_one]
        _ = 1 := hWm.2
  let V : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) := ⟨W * U, hWU_mem⟩
  refine ⟨V, lam₀, fun i ↦ ?_, ?_⟩
  · simp [V, U, Matrix.mul_apply, Fin.sum_univ_castSucc, hW_last, borderOne_last_last,
      borderOne_castSucc_last]
  · have hVconj : V.1ᴴ * A * V.1 = Uᴴ * B * U := by
      dsimp [V, B]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hUB_last_row : ∀ q : Fin (n + 1), (Uᴴ * B) (Fin.last n) q = 0 := fun q ↦ by
      simp [U, hU_conj, Matrix.mul_apply, Fin.sum_univ_castSucc, hB_last_row,
        borderOne_last_last, borderOne_last_castSucc]
    have hUB_last_col : ∀ p : Fin (n + 1), (Uᴴ * B) p (Fin.last n) = 0 := fun p ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hB_last_col k, mul_zero]
    rw [hVconj]
    refine Matrix.ext fun i j ↦ ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp [U, Matrix.mul_apply, Fin.sum_univ_castSucc, borderOne_castSucc_last,
        borderOne_last_last, hB_last_col]
    · rename_i j'
      simp [Matrix.mul_apply, hUB_last_row, (Fin.castSucc_ne_last j').symm]
    · rename_i i'
      simp [U, Matrix.mul_apply, Fin.sum_univ_castSucc, borderOne_castSucc_last,
        borderOne_last_last, hB_last_col, Fin.castSucc_ne_last i']
    · rename_i i' j'
      have hsub := congrFun (congrFun hdiag₀ i') j'
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.castSucc_inj, Fin.lastCases_castSucc]
        at hsub ⊢
      have hinner : ∀ k : Fin n, (Uᴴ * B) i'.castSucc k.castSucc = (U₀.1ᴴ * B₀) i' k := by
        intro k
        simp [U, hU_conj, B₀, Matrix.mul_apply, Fin.sum_univ_castSucc, hB_last_row,
          borderOne_castSucc_castSucc, borderOne_castSucc_last]
      change ∑ k : Fin (n + 1), (Uᴴ * B) i'.castSucc k * U k j'.castSucc = _
      rw [Fin.sum_univ_castSucc, hUB_last_col i'.castSucc, zero_mul, add_zero]
      simp only [U, borderOne_castSucc_castSucc, hinner]
      exact hsub

private lemma prod_erase_eq_of_diag_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    {U : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))}
    {lam : Fin (n + 1) → ℝ}
    (hdiagU : U.1ᴴ * A * U.1 = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)))
    {i₀ : Fin (n + 1)} (hzero : lam i₀ = 0)
    {V : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))}
    {lam₀ : Fin n → ℝ}
    (hdiagV : V.1ᴴ * A * V.1 =
      Matrix.diagonal (Fin.lastCases (0 : Quaternion ℝ) fun k ↦ (lam₀ k : Quaternion ℝ))) :
    ∏ k ∈ Finset.univ.erase i₀, lam k = ∏ k : Fin n, lam₀ k := by
  let lamV : Fin (n + 1) → ℝ := Fin.lastCases 0 lam₀
  have hdiagV' : V.1ᴴ * A * V.1 = Matrix.diagonal (fun k ↦ (lamV k : Quaternion ℝ)) := by
    rw [hdiagV]
    refine Matrix.ext fun a b ↦ ?_
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [lamV, Matrix.diagonal_apply]
  have hcard_eq : ∀ r : ℝ,
      (Finset.univ.filter (fun k : Fin (n + 1) ↦ lam k = r)).card =
        (Finset.univ.filter (fun k : Fin (n + 1) ↦ lamV k = r)).card := fun r ↦ by
    have hmult := (rootMultiplicity_charpoly_phiMatrix hdiagU r).symm.trans
      (rootMultiplicity_charpoly_phiMatrix hdiagV' r)
    omega
  have hms : (Finset.univ.erase i₀).val.map lam = (Finset.univ : Finset (Fin n)).val.map lam₀ := by
    refine Multiset.ext.mpr fun r ↦ ?_
    have hcount_lam : ∀ (s : Finset (Fin (n + 1))),
        Multiset.count r (s.val.map lam) = (s.filter (fun k ↦ lam k = r)).card := fun s ↦ by
      rw [Multiset.count_map]
      rw [← Finset.filter_val, ← Finset.card_def]
      exact congrArg Finset.card (by ext k; simp [eq_comm])
    have hcount_lam₀ :
        Multiset.count r ((Finset.univ : Finset (Fin n)).val.map lam₀) =
          (Finset.univ.filter (fun k : Fin n ↦ lam₀ k = r)).card := by
      rw [Multiset.count_map]
      rw [← Finset.filter_val, ← Finset.card_def]
      exact congrArg Finset.card (by ext k; simp [eq_comm])
    rw [hcount_lam, hcount_lam₀]
    have hsplitV : (Finset.univ.filter (fun k : Fin (n + 1) ↦ lamV k = r)).card =
        (if (0 : ℝ) = r then 1 else 0) +
          (Finset.univ.filter (fun k : Fin n ↦ lam₀ k = r)).card := by
      have himg : Finset.univ.filter (fun k : Fin (n + 1) ↦ lamV k = r) =
          (if (0 : ℝ) = r then {Fin.last n} else ∅) ∪
            (Finset.univ.filter (fun k : Fin n ↦ lam₀ k = r)).image Fin.castSucc := by
        ext k
        induction k using Fin.lastCases with
        | last =>
          split_ifs with h0
          · simp [lamV, h0, Fin.castSucc_ne_last]
          · simp [lamV, h0, Fin.castSucc_ne_last]
        | cast j =>
          split_ifs <;> simp [lamV]
      have hdisj : Disjoint (if (0 : ℝ) = r then ({Fin.last n} : Finset (Fin (n + 1))) else ∅)
          ((Finset.univ.filter (fun k : Fin n ↦ lam₀ k = r)).image Fin.castSucc) := by
        split_ifs
        · simp [Fin.castSucc_ne_last]
        · exact Finset.disjoint_empty_left _
      rw [himg, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
      split_ifs <;> simp
    have hsplitU : (Finset.univ.filter (fun k : Fin (n + 1) ↦ lam k = r)).card =
        (if (0 : ℝ) = r then 1 else 0) +
          ((Finset.univ.erase i₀).filter (fun k : Fin (n + 1) ↦ lam k = r)).card := by
      have himg : Finset.univ.filter (fun k : Fin (n + 1) ↦ lam k = r) =
          (if (0 : ℝ) = r then {i₀} else ∅) ∪
            (Finset.univ.erase i₀).filter (fun k : Fin (n + 1) ↦ lam k = r) := by
        ext k
        by_cases hki : k = i₀
        · subst hki; split_ifs with h0 <;> simp [hzero, h0]
        · split_ifs <;> simp [hki]
      have hdisj : Disjoint (if (0 : ℝ) = r then ({i₀} : Finset (Fin (n + 1))) else ∅)
          ((Finset.univ.erase i₀).filter (fun k : Fin (n + 1) ↦ lam k = r)) := by
        split_ifs
        · simp
        · exact Finset.disjoint_empty_left _
      rw [himg, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have h := hcard_eq r
    rw [hsplitU, hsplitV] at h
    omega
  simpa [Finset.prod] using congrArg Multiset.prod hms

/-! ### 2. Lower-Bordered Transvection for Theorem 3.1 -/

private def lowerBorder {n : ℕ} (y : Fin n → Quaternion ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  Matrix.of fun a b ↦
    Fin.lastCases (Fin.lastCases 1 y b)
      (fun a' ↦ Fin.lastCases 0 (fun b' ↦ if a' = b' then 1 else 0) b) a

private lemma lowerBorder_zero {n : ℕ} :
    lowerBorder (fun _ : Fin n ↦ (0 : Quaternion ℝ)) = 1 := by
  refine Matrix.ext fun a b ↦ ?_
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [lowerBorder, Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm]

private lemma lowerBorder_insert {n : ℕ} (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s)
    (y : Fin n → Quaternion ℝ) :
    lowerBorder (fun j ↦ if j ∈ insert k s then y j else 0) =
      lowerBorder (fun j ↦ if j ∈ s then y j else 0) *
        transvectionCol k.castSucc (Fin.last n) (y k) := by
  refine Matrix.ext fun a b ↦ ?_
  have hT_cast : ∀ (x : Fin n) (b : Fin (n + 1)),
      transvectionCol k.castSucc (Fin.last n) (y k) x.castSucc b =
        if x.castSucc = b then 1 else 0 := fun x b ↦ by
    simp [transvectionCol_apply, (Fin.castSucc_ne_last x).symm]
  have hT_last : ∀ b : Fin (n + 1),
      transvectionCol k.castSucc (Fin.last n) (y k) (Fin.last n) b =
        (if Fin.last n = b then 1 else 0) + (if k.castSucc = b then y k else 0) := fun b ↦ by
    simp [transvectionCol_apply]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp_rw [hT_cast, hT_last]
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  · have hsum : (∑ x : Fin n,
        lowerBorder (fun j ↦ if j ∈ s then y j else 0) (Fin.last n) x.castSucc *
          (if x.castSucc = Fin.last n then (1 : Quaternion ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [Fin.castSucc_ne_last]
    rw [hsum]
    simp [lowerBorder]
  · rename_i b'
    have hsum : (∑ x : Fin n,
        lowerBorder (fun j ↦ if j ∈ s then y j else 0) (Fin.last n) x.castSucc *
          (if x.castSucc = b'.castSucc then (1 : Quaternion ℝ) else 0)) =
        if b' ∈ s then y b' else 0 := by
      rw [Finset.sum_eq_single b']
      · simp [lowerBorder]
      · intro x _ hxb; simp [(Fin.castSucc_injective n).ne hxb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    simp only [lowerBorder, (Fin.castSucc_ne_last b').symm, ↓reduceIte, Fin.castSucc_inj,
      Finset.mem_insert]
    by_cases hbk : b' = k
    · subst hbk; simp [hk]
    · simp [hbk, Ne.symm hbk]
  · rename_i a'
    have hsum : (∑ x : Fin n,
        lowerBorder (fun j ↦ if j ∈ s then y j else 0) a'.castSucc x.castSucc *
          (if x.castSucc = Fin.last n then (1 : Quaternion ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [Fin.castSucc_ne_last]
    rw [hsum]
    simp [lowerBorder, Fin.castSucc_ne_last]
  · rename_i a' b'
    have hsum : (∑ x : Fin n,
        lowerBorder (fun j ↦ if j ∈ s then y j else 0) a'.castSucc x.castSucc *
          (if x.castSucc = b'.castSucc then (1 : Quaternion ℝ) else 0)) =
        if a' = b' then 1 else 0 := by
      rw [Finset.sum_eq_single b']
      · simp [lowerBorder]
      · intro x _ hxb; simp [(Fin.castSucc_injective n).ne hxb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    simp [lowerBorder]

private lemma qdet_conj_lowerBorder {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hH : H.IsHermitian)
    (y : Fin n → Quaternion ℝ) :
    qdet ((lowerBorder y)ᴴ * H * lowerBorder y) = qdet H := by
  classical
  have hgen : ∀ s : Finset (Fin n),
      qdet ((lowerBorder fun j ↦ if j ∈ s then y j else 0)ᴴ * H *
        (lowerBorder fun j ↦ if j ∈ s then y j else 0)) = qdet H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun j : Fin n ↦ if j ∈ (∅ : Finset (Fin n)) then y j else 0) = fun _ ↦ 0 := rfl
      rw [h0, lowerBorder_zero]
      simp
    | @insert k s hk ih =>
      rw [lowerBorder_insert s k hk y]
      set L := lowerBorder fun j ↦ if j ∈ s then y j else 0
      set T := transvectionCol k.castSucc (Fin.last n) (y k)
      have hH_L : (Lᴴ * H * L).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hH.eq, ← Matrix.mul_assoc]
      have hassoc : (L * T)ᴴ * H * (L * T) = Tᴴ * (Lᴴ * H * L) * T := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc, qdet_conj_transvection hH_L (Fin.castSucc_ne_last k).symm (y k), ih]
  have huniv : (fun j : Fin n ↦ if j ∈ (Finset.univ : Finset (Fin n)) then y j else 0) = y :=
    funext fun j ↦ by simp
  simpa [huniv] using hgen Finset.univ

/-! ### 3. Theorem 3.1: Quaternionic Cauchy–Binet Formula -/

/-- Theorem 3.1 (`\label{cauchy}`, Quaternionic Cauchy–Binet type formula):
if $A = A^* \in \mathbb{H}^{(n+1) \times (n+1)}$ has a zero right eigenvalue $\lambda_{i_0}(A) = 0$
with unit eigenvector $v$ ($v^* v = 1$), then for any $(n + 1) \times n$ quaternion matrix $B$,
$$\left(\prod_{k \ne i_0} \lambda_k(A)\right) \det\!\bigl((B \mid v)^* (B \mid v)\bigr)
= \det(B^* A B).$$ -/
theorem qdet_cauchy_binet {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hA : A.IsHermitian)
    {U : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))}
    {lam : Fin (n + 1) → ℝ}
    (hdiag : U.1ᴴ * A * U.1 = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)))
    {i₀ : Fin (n + 1)} (hzero : lam i₀ = 0)
    {v : Fin (n + 1) → Quaternion ℝ}
    (hv_norm : star v ⬝ᵥ v = 1)
    (hv_eig : A *ᵥ v = 0)
    (B : Matrix (Fin (n + 1)) (Fin n) (Quaternion ℝ)) :
    let BV : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
      Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ B i j') j
    ((∏ k ∈ Finset.univ.erase i₀, lam k : ℝ) : Quaternion ℝ) * qdet (BVᴴ * BV) =
      qdet (Bᴴ * A * B) := by
  intro BV
  obtain ⟨V, lam₀, hV_last, hV_diag⟩ := exists_unitary_lastCol_diag_of_zero_eigen hA hv_norm hv_eig
  have hVm := V.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hVm
  let P : Matrix (Fin (n + 1)) (Fin n) (Quaternion ℝ) := V.1ᴴ * B
  let B₁ : Matrix (Fin n) (Fin n) (Quaternion ℝ) := Matrix.of fun i j ↦ P i.castSucc j
  let x : Fin n → Quaternion ℝ := fun j ↦ P (Fin.last n) j
  let D₀ : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    Matrix.diagonal (fun k ↦ (lam₀ k : Quaternion ℝ))
  have hD₀_herm : D₀.IsHermitian := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [D₀]
    · simp [D₀, hij, Ne.symm hij]
  have hBAB : Bᴴ * A * B = B₁ᴴ * D₀ * B₁ := by
    have hVAV : A = V.1 * (V.1ᴴ * A * V.1) * V.1ᴴ := by
      calc A = (V.1 * V.1ᴴ) * A * (V.1 * V.1ᴴ) := by rw [hVm.2, Matrix.one_mul, Matrix.mul_one]
        _ = V.1 * (V.1ᴴ * A * V.1) * V.1ᴴ := by simp only [Matrix.mul_assoc]
    have hPeq : Bᴴ * A * B = Pᴴ * (V.1ᴴ * A * V.1) * P := by
      calc Bᴴ * A * B
          = Bᴴ * (V.1 * (V.1ᴴ * A * V.1) * V.1ᴴ) * B := by rw [← hVAV]
        _ = (V.1ᴴ * B)ᴴ * (V.1ᴴ * A * V.1) * (V.1ᴴ * B) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
    rw [hPeq, hV_diag]
    let D' : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
      Matrix.diagonal (Fin.lastCases (0 : Quaternion ℝ) fun k ↦ (lam₀ k : Quaternion ℝ))
    have hPD_cast : ∀ (i : Fin n) (k : Fin n),
        (Pᴴ * D') i k.castSucc = (B₁ᴴ * D₀) i k := fun i k ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have htail : Pᴴ i (Fin.last n) * D' (Fin.last n) k.castSucc = 0 := by
        simp [D', (Fin.castSucc_ne_last k).symm]
      rw [htail, add_zero, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [D', D₀, B₁, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    have hPD_last : ∀ i : Fin n, (Pᴴ * D') i (Fin.last n) = 0 := fun i ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have h0 : (∑ r : Fin n, Pᴴ i r.castSucc * D' r.castSucc (Fin.last n)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [D', Fin.castSucc_ne_last r]
      rw [h0]
      simp [D']
    refine Matrix.ext fun i j ↦ ?_
    change (Pᴴ * D' * P) i j = (B₁ᴴ * D₀ * B₁) i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hPD_last i, zero_mul, add_zero,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hPD_cast i k]
    rfl
  have hVBV : V.1ᴴ * BV = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 x j)
        (fun i' ↦ Fin.lastCases 0 (fun j' ↦ B₁ i' j') j) i := by
    refine Matrix.ext fun a b ↦ ?_
    induction b using Fin.lastCases with
    | last =>
      have hcol : (V.1ᴴ * BV) a (Fin.last n) = if a = Fin.last n then 1 else 0 := by
        have hvv : (V.1ᴴ * V.1) a (Fin.last n) = if a = Fin.last n then 1 else 0 := by
          simpa [Matrix.one_apply] using congrFun (congrFun hVm.1 a) (Fin.last n)
        rw [Matrix.mul_apply] at hvv ⊢
        simpa [BV, hV_last] using hvv
      rw [hcol]
      induction a using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
    | cast b' =>
      induction a using Fin.lastCases with
      | last =>
        simp [P, x, BV, Matrix.mul_apply]
      | cast a' =>
        simp [P, B₁, BV, Matrix.mul_apply]
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
    (V.1ᴴ * BV) * lowerBorder (-x)
  have hQ_eq : Q = Matrix.of fun a b ↦
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) b)
        (fun a' ↦ Fin.lastCases 0 (fun b' ↦ B₁ a' b') b) a := by
    refine Matrix.ext fun a b ↦ ?_
    dsimp [Q]
    rw [hVBV, Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [lowerBorder]
  have hQQ : Qᴴ * Q = borderOne (B₁ᴴ * B₁) := by
    rw [hQ_eq]
    refine Matrix.ext fun a b ↦ ?_
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.conjTranspose_apply,
        borderOne_last_last, borderOne_last_castSucc, borderOne_castSucc_last,
        borderOne_castSucc_castSucc]
  have hBV_eq : qdet (BVᴴ * BV) = qdet (B₁ᴴ * B₁) := by
    have hBV_herm : (BVᴴ * BV).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hQconj : (lowerBorder (-x))ᴴ * (BVᴴ * BV) * lowerBorder (-x) = Qᴴ * Q := by
      dsimp [Q]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (lowerBorder (-x))ᴴ * (BVᴴ * BV) * lowerBorder (-x)
          = (lowerBorder (-x))ᴴ * (BVᴴ * (V.1 * V.1ᴴ) * BV) * lowerBorder (-x) := by
            rw [hVm.2, Matrix.mul_one]
        _ = (lowerBorder (-x))ᴴ * (BVᴴ * V.1) * (V.1ᴴ * BV * lowerBorder (-x)) := by
            simp only [Matrix.mul_assoc]
    rw [← qdet_conj_lowerBorder hBV_herm (-x), hQconj, hQQ, qdet_borderOne]
  rw [hBV_eq, hBAB]
  have hlam_prod : ∏ k ∈ Finset.univ.erase i₀, lam k = ∏ k : Fin n, lam₀ k :=
    prod_erase_eq_of_diag_zero hdiag hzero hV_diag
  rw [hlam_prod]
  by_cases hB_unit : IsUnit B₁
  · obtain ⟨r, hr_pos, hr_det, hq1⟩ := qdet_conj_isUnit Matrix.isHermitian_one hB_unit
    obtain ⟨r', hr'_pos, hr'_det, hqD⟩ := qdet_conj_isUnit hD₀_herm hB_unit
    have hrr : r = r' := by
      have h4 : r ^ 4 = r' ^ 4 := hr_det.trans hr'_det.symm
      have h2 : r ^ 2 = r' ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg r']
      nlinarith
    have hq1_one : qdet (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
      rw [← Matrix.diagonal_one, qdet_diagonal]
      simp
    have hq1' : qdet (B₁ᴴ * B₁) = (r : Quaternion ℝ) := by
      rw [Matrix.mul_one] at hq1
      rw [hq1, hq1_one, mul_one]
    have hD_prod : qdet D₀ = ((∏ k : Fin n, lam₀ k : ℝ) : Quaternion ℝ) := qdet_diagonal_coe lam₀
    rw [hq1', hqD, ← hrr, hD_prod, real_coe_mul_comm]
  · have hnB1 : ¬ IsUnit (B₁ᴴ * B₁) := fun ⟨u, hu⟩ ↦
      hB_unit (isUnit_of_left_inv_quat (L := (↑u⁻¹ : Matrix (Fin n) (Fin n) (Quaternion ℝ)) * B₁ᴴ)
        (by rw [Matrix.mul_assoc, ← hu]; simp))
    have hnBD : ¬ IsUnit (B₁ᴴ * D₀ * B₁) := fun ⟨u, hu⟩ ↦
      hB_unit (isUnit_of_left_inv_quat
        (L := (↑u⁻¹ : Matrix (Fin n) (Fin n) (Quaternion ℝ)) * (B₁ᴴ * D₀))
        (by simp only [Matrix.mul_assoc, ← hu]; simp))
    have hB1_herm : (B₁ᴴ * B₁).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hBD_herm : (B₁ᴴ * D₀ * B₁).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD₀_herm.eq, ← Matrix.mul_assoc]
    have h01 : qdet (B₁ᴴ * B₁) = 0 := by
      by_contra hne
      exact hnB1 ((qdet_isUnit_iff hB1_herm).mpr hne)
    have h02 : qdet (B₁ᴴ * D₀ * B₁) = 0 := by
      by_contra hne
      exact hnBD ((qdet_isUnit_iff hBD_herm).mpr hne)
    rw [h01, h02, mul_zero]

/-- Theorem 3.1, canonical ordered-spectrum specialization using
`Matrix.quatHermitianEigenvalues`. -/
theorem qdet_cauchy_binet_quatHermitianEigenvalues {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hA : A.IsHermitian)
    {i₀ : Fin (n + 1)} (hzero : Matrix.quatHermitianEigenvalues A hA i₀ = 0)
    {v : Fin (n + 1) → Quaternion ℝ}
    (hv_norm : star v ⬝ᵥ v = 1)
    (hv_eig : A *ᵥ v = 0)
    (B : Matrix (Fin (n + 1)) (Fin n) (Quaternion ℝ)) :
    let BV : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
      Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ B i j') j
    ((∏ k ∈ Finset.univ.erase i₀, Matrix.quatHermitianEigenvalues A hA k : ℝ) : Quaternion ℝ) *
        qdet (BVᴴ * BV) =
      qdet (Bᴴ * A * B) := by
  obtain ⟨U, hU, hfac⟩ := Matrix.exists_unitary_mul_diagonal_quatHermitianEigenvalues A hA
  have hUm := hU
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUm
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
    Matrix.diagonal (fun k ↦ (Matrix.quatHermitianEigenvalues A hA k : Quaternion ℝ))
  have hdiag : Uᴴ * A * U = D := by
    calc Uᴴ * A * U = Uᴴ * (U * D * Uᴴ) * U := by rw [hfac]
      _ = (Uᴴ * U) * (D * (Uᴴ * U)) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hUm.1, Matrix.one_mul, Matrix.mul_one]
  exact qdet_cauchy_binet hA (U := ⟨U, hU⟩) hdiag hzero hv_norm hv_eig B

end Papers.arxiv_2203_02273

end
