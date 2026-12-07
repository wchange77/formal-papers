module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Ilse C. F. Ipsen,
   Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith, "Robust Parameter Identifiability
   Analysis via Column Subset Selection", arXiv:2205.04203, https://arxiv.org/abs/2205.04203.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04203.SpectralAndQR

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius

/-!
# Strong Rank-Revealing QR (`alg_srrqr`): Correctness, Termination, and Bounds

Formalization of Section 4.4 (`sec4.tex`, Algorithm `alg_srrqr`, eq. `e_rhoij`, Theorem `t_srrqr`)
and Appendix A.4 (`supp2.tex`, Lemmas `l_srrqr1` and `l_srrqr`) of Pearce, Ipsen, Haider,
Saibaba, and Smith (`arXiv:2205.04203`) inside `namespace Papers.«arxiv-2205.04203»`:

1. **Lemma `l_srrqr1` (`supp2.tex:22-153`, eq. `e_rhoij`)**: uniform adjugate-determinant proof
   of `(block11 k hk R').det = (block11 k hk R).det * srrqrRho k hk R i j` and the ratio formula
   for all `i < k` and `j < p - k`, together with `1 / srrqrRowNormInv = srrqrInvRowNorm`.
2. **Algorithm 4 (`alg_srrqr`, `sec4.tex:488-508`)**: CPQR initialization
   (`exists_cpqr_nonsing_block11`), step existence and invariant/determinant growth
   (`srrqrStep_exists`, `srrqrStep_preserves`), trace invariant (`srrqrTrace_invariant`), and
   finite termination (`exists_srrqr_trace_terminated`, `exists_srrqr_terminated`) for `1 ≤ f`.
3. **Lemma `l_srrqr` & Theorem `t_srrqr` (`supp2.tex:159-245`, `sec4.tex:449-478`)**: all three
   strong rank-revealing QR bounds (`|R₁₁⁻¹ R₁₂|_{ij} ≤ f`, lower bound on `σ_i(R₁₁) = σ_i(S₁)`,
   and upper bound on `σ_j((I - S₁ S₁†) S) = σ_j((I - S₁ S₁†) S₂) = σ_j(R₂₂)`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

private theorem isOrthonormalCols_mul {m p r : ℕ} {Q₁ : Matrix (Fin m) (Fin p) ℝ}
    {Q₂ : Matrix (Fin p) (Fin r) ℝ} (hQ₁ : Q₁.IsOrthonormalCols)
    (hQ₂ : Q₂.IsOrthonormalCols) : (Q₁ * Q₂).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ₁ hQ₂ ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, hQ₁, Matrix.one_mul, hQ₂]

private theorem det_block11_nonneg {p : ℕ} (k : ℕ) (hk : k ≤ p)
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsUpperTriangular) (hnn : IsNonnegDiag R) :
    0 ≤ (block11 k hk R).det := by
  rw [Matrix.det_of_isUpperTriangular (block11_isUpperTriangular k hk hR)]
  exact Finset.prod_nonneg fun t _ ↦ by
    rw [block11_apply]; exact (isNonnegDiag_iff.mp hnn) (Fin.castLE hk t)

private theorem det_block11_pos {p : ℕ} (k : ℕ) (hk : k ≤ p)
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsUpperTriangular) (hnn : IsNonnegDiag R)
    (h11 : IsUnit (block11 k hk R)) : 0 < (block11 k hk R).det :=
  lt_of_le_of_ne (det_block11_nonneg k hk hR hnn)
    ((Matrix.isUnit_iff_isUnit_det _).mp h11).ne_zero.symm

/-! ### 1. Lemma `l_srrqr1`: Determinant-Growth Identity (`e_rhoij`) -/

section LemmaL_srrqr1

/-- Reciprocal identity `1 / ω_i(R₁₁) = ‖e_iᵀ R₁₁⁻¹‖₂` (`supp2.tex`). -/
theorem one_div_srrqrRowNormInv {k : ℕ} (R₁₁ : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    1 / srrqrRowNormInv R₁₁ i = srrqrInvRowNorm R₁₁ i := by
  rw [srrqrRowNormInv_def, one_div, inv_inv]

/-- Equivalence between `srrqrRho` (`e_rhoij`) and the quotient form with `ω_i(R₁₁)`. -/
theorem srrqrRho_eq_div_rowNormInv {p k : ℕ} (hk : k ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin k) (j : Fin (p - k)) :
    srrqrRho k hk R i j =
      Real.sqrt (((block11 k hk R)⁻¹ * block12 k hk R) i j ^ 2 +
        (srrqrColNorm (block22 k hk R) j / srrqrRowNormInv (block11 k hk R) i) ^ 2) := by
  rw [srrqrRho_def, div_eq_mul_inv, srrqrRowNormInv_def, inv_inv]

private theorem srrqrColNorm_sq {m : ℕ} (R₂₂ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    srrqrColNorm R₂₂ j ^ 2 = ∑ l : Fin m, R₂₂ l j ^ 2 := by
  rw [srrqrColNorm_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs]

private theorem srrqrInvRowNorm_sq {k : ℕ} (R₁₁ : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    srrqrInvRowNorm R₁₁ i ^ 2 = ∑ t : Fin k, R₁₁⁻¹ i t ^ 2 := by
  rw [srrqrInvRowNorm_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [Real.norm_eq_abs]

/-- **Lemma `l_srrqr1` (`supp2.tex:22-153`, eq. `e_rhoij`)**: swapping columns `i < k` and `k + j`
of upper-triangular `R` (`IsNonnegDiag R`, `IsUnit R₁₁`) and re-triangularizing
`R * P_ij = Q' * R'` with `IsNonnegDiag R'` gives `det(R'₁₁) = det(R₁₁) * ρ_{ij}` uniformly. -/
theorem det_block11_eq_mul_srrqrRho {p k : ℕ} (hk : k ≤ p) {R Q' R' : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsUpperTriangular) (hR_nn : IsNonnegDiag R) (h11 : IsUnit (block11 k hk R))
    (i : Fin k) (j : Fin (p - k))
    (hQR : IsThinQR (R * Matrix.permMatrixHom (R := ℝ)
      (Equiv.swap (Fin.castLE hk i) ⟨k + j.1, by omega⟩)) Q' R')
    (hR'_nn : IsNonnegDiag R') :
    (block11 k hk R').det = (block11 k hk R).det * srrqrRho k hk R i j := by
  let π_ij : Equiv.Perm (Fin p) := Equiv.swap (Fin.castLE hk i) ⟨k + j.1, by omega⟩
  let P_ij := Matrix.permMatrixHom (R := ℝ) π_ij
  let A := colBlockLeft k hk (R * P_ij)
  let R₁₁ := block11 k hk R; let R₁₂ := block12 k hk R; let R₂₂ := block22 k hk R
  let C := R₁₁⁻¹ * R₁₂
  let N : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun l t ↦ if t = i then C l j else if l = t then 1 else 0
  let B := (R₁₁ * N)ᵀ * (R₁₁ * N)
  let M := R₁₁ᵀ * R₁₁
  let γ := srrqrColNorm R₂₂ j
  obtain ⟨hQ'_orth, hR'_tri, hfac⟩ := (isThinQR_iff).mp hQR
  have hQ₁_orth : (colBlockLeft k hk Q').IsOrthonormalCols :=
    colBlockLeft_isOrthonormalCols k hk hQ'_orth
  have hA_gram : (Aᵀ * A).det = (block11 k hk R').det ^ 2 := by
    have hA_eq : A = colBlockLeft k hk Q' * block11 k hk R' := by
      dsimp only [A, P_ij]; rw [hfac]
      exact colBlockLeft_mul_of_block21_eq_zero k hk Q'
        (block21_eq_zero_of_isUpperTriangular k hk hR'_tri)
    have hAtA : Aᵀ * A = (block11 k hk R')ᵀ * block11 k hk R' := by
      rw [hA_eq, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (colBlockLeft k hk Q')ᵀ, Matrix.isOrthonormalCols_iff.mp hQ₁_orth,
        Matrix.one_mul]
    rw [hAtA, Matrix.det_mul, Matrix.det_transpose, sq]
  have hA_apply : ∀ (a : Fin p) (t : Fin k),
      A a t = if t = i then R a ⟨k + j.1, by omega⟩ else R a (Fin.castLE hk t) := by
    intro a t
    simp only [A, colBlockLeft_apply, P_ij, mul_permMatrixHom, Matrix.submatrix_apply, id_eq]
    by_cases ht : t = i
    · subst ht; simp [π_ij]
    · have hne1 : Fin.castLE hk t ≠ Fin.castLE hk i := fun h ↦ ht (Fin.castLE_injective hk h)
      have hne2 : Fin.castLE hk t ≠ ⟨k + j.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [ht, π_ij, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hR₁₁_mul_inv : R₁₁ * R₁₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R₁₁ ((Matrix.isUnit_iff_isUnit_det R₁₁).mp h11)
  have hTop : ∀ r t : Fin k, A (Fin.castLE hk r) t = (R₁₁ * N) r t := by
    intro r t
    rw [hA_apply, Matrix.mul_apply]
    by_cases ht : t = i
    · have hsum : (∑ l : Fin k, R₁₁ r l * N l i) = (R₁₁ * C) r j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [N, Matrix.of_apply, ↓reduceIte]
      have hRC : R₁₁ * C = R₁₂ := by
        dsimp only [C]; rw [← Matrix.mul_assoc, hR₁₁_mul_inv, Matrix.one_mul]
      simp only [ht, ↓reduceIte]
      rw [hsum, hRC]
      dsimp only [R₁₂]
      rw [block12_apply]
    · simp only [ht, ↓reduceIte]
      rw [Finset.sum_eq_single t]
      · simp [N, ht, R₁₁, block11_apply]
      · intro l _ hlt; simp [N, ht, hlt]
      · intro h; exact absurd (Finset.mem_univ t) h
  have hBot : ∀ (s : Fin (p - k)) (t : Fin k),
      A ⟨k + s.1, by omega⟩ t = if t = i then R₂₂ s j else 0 := by
    intro s t
    rw [hA_apply]
    by_cases ht : t = i
    · simp [ht, R₂₂, block22_apply]
    · simp only [ht, ↓reduceIte]
      exact hR (Fin.lt_def.mpr (by simp; omega))
  have hAtA_eq : Aᵀ * A = B.updateRow i (B i + Pi.single i (γ ^ 2)) := by
    ext r t
    rw [Matrix.mul_apply, sum_fin_split k hk]
    have htop_sum : (∑ a : Fin k, Aᵀ r (Fin.castLE hk a) * A (Fin.castLE hk a) t) = B r t := by
      dsimp only [B]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.transpose_apply, hTop a r, hTop a t]
    have hbot_sum :
        (∑ a : Fin (p - k), Aᵀ r ⟨k + a.1, by omega⟩ * A ⟨k + a.1, by omega⟩ t) =
          if r = i then (Pi.single i (γ ^ 2) : Fin k → ℝ) t else 0 := by
      by_cases hr : r = i
      · rw [hr]
        by_cases ht : t = i
        · rw [ht]
          simp only [Matrix.transpose_apply, hBot _ i, ↓reduceIte, Pi.single_eq_same]
          simpa only [sq] using (srrqrColNorm_sq R₂₂ j).symm
        · simp [hBot _ i, hBot _ t, ht]
      · simp [hBot _ r, hr]
    rw [htop_sum, hbot_sum]
    by_cases hr : r = i
    · rw [hr]; simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, hr]
  have hdet_split : (Aᵀ * A).det = B.det + γ ^ 2 * B.adjugate i i := by
    rw [hAtA_eq, Matrix.det_updateRow_add]
    have hB_self : B.updateRow i (B i) = B := by
      ext r t; by_cases hr : r = i <;> simp [Matrix.updateRow_apply, hr]
    have hsmul : Pi.single i (γ ^ 2) = γ ^ 2 • Pi.single i (1 : ℝ) := by
      ext t; by_cases ht : t = i <;> simp [ht]
    rw [hB_self, hsmul, Matrix.det_updateRow_smul, ← Matrix.adjugate_apply B i i]
  have hN_det : N.det = C i j := by
    rw [← Matrix.det_transpose]
    have hNt : Nᵀ = (1 : Matrix (Fin k) (Fin k) ℝ).updateRow i (fun t ↦ C t j) := by
      ext r t
      by_cases hr : r = i
      · rw [hr]; simp [N, Matrix.updateRow_apply]
      · simp [N, Matrix.updateRow_apply, hr, Ne.symm hr, Matrix.one_apply, eq_comm]
    have hrow_sum : (fun t : Fin k ↦ C t j) =
        ∑ m : Fin k, C m j • (1 : Matrix (Fin k) (Fin k) ℝ) m := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
      rw [Finset.sum_eq_single t] <;> simp +contextual
    rw [hNt, hrow_sum, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
  have hB_det : B.det = R₁₁.det ^ 2 * C i j ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_mul, hN_det, mul_pow]
  have hBM_off : ∀ r t : Fin k, r ≠ i → t ≠ i → B r t = M r t := by
    intro r t hr ht
    have hB_eq : B = Nᵀ * (M * N) := by
      dsimp only [B, M]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have hMN : ∀ a : Fin k, (M * N) a t = M a t := fun a ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · simp [N, ht]
      · intro s _ hst
        have hst' : s ≠ t := hst
        simp [N, ht, hst']
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [hB_eq, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [Matrix.transpose_apply, hMN r]
      dsimp only [N]
      simp [hr]
    · intro s _ hsr
      have hsr' : s ≠ r := hsr
      simp [N, hr, hsr']
    · intro h; exact absurd (Finset.mem_univ r) h
  have hB_adj : B.adjugate i i = M.adjugate i i := by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.det_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·) ?_
    by_cases hσ : σ i = i
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : r = i
      · rw [hr]; simp [hσ, Matrix.updateRow_apply]
      · have hσr : σ r ≠ i := fun h ↦ hr (σ.injective (h.trans hσ.symm))
        simp [Matrix.updateRow_apply, hσr, hBM_off (σ r) r hσr hr]
    · let r₀ := σ⁻¹ i
      have hr₀ : r₀ ≠ i := fun h ↦ hσ (by simpa [r₀] using congrArg σ h.symm)
      have hσr₀ : σ r₀ = i := σ.apply_symm_apply i
      have h0 : ∀ X : Matrix (Fin k) (Fin k) ℝ,
          ∏ r : Fin k, X.updateRow i (Pi.single i (1 : ℝ)) (σ r) r = 0 := fun X ↦
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by
          rw [hσr₀, Matrix.updateRow_self, Pi.single_eq_of_ne hr₀])
      rw [h0 B, h0 M]
  have hM_adj : M.adjugate i i = R₁₁.det ^ 2 * srrqrInvRowNorm R₁₁ i ^ 2 := by
    let Minv := R₁₁⁻¹ * (R₁₁⁻¹)ᵀ
    have hdet11 : IsUnit R₁₁.det := (Matrix.isUnit_iff_isUnit_det R₁₁).mp h11
    have hMinv : Minv * M = 1 := by
      dsimp only [Minv, M]
      calc (R₁₁⁻¹ * (R₁₁⁻¹)ᵀ) * (R₁₁ᵀ * R₁₁)
          = R₁₁⁻¹ * ((R₁₁⁻¹)ᵀ * R₁₁ᵀ) * R₁₁ := by simp only [Matrix.mul_assoc]
        _ = R₁₁⁻¹ * (R₁₁ * R₁₁⁻¹)ᵀ * R₁₁ := by rw [← Matrix.transpose_mul]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv R₁₁ hdet11, Matrix.transpose_one, Matrix.mul_one,
              Matrix.nonsing_inv_mul R₁₁ hdet11]
    have hadj_eq : M.adjugate = M.det • Minv := by
      calc M.adjugate = (Minv * M) * M.adjugate := by rw [hMinv, Matrix.one_mul]
        _ = Minv * (M * M.adjugate) := Matrix.mul_assoc _ _ _
        _ = Minv * (M.det • 1) := by rw [Matrix.mul_adjugate]
        _ = M.det • Minv := by rw [Matrix.mul_smul, Matrix.mul_one]
    have hMinv_ii : Minv i i = srrqrInvRowNorm R₁₁ i ^ 2 := by
      simp only [Minv, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact (srrqrInvRowNorm_sq R₁₁ i).symm
    have hM_det : M.det = R₁₁.det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hadj_eq, Matrix.smul_apply, smul_eq_mul, hM_det, hMinv_ii]
  have hsq : (block11 k hk R').det ^ 2 = (R₁₁.det * srrqrRho k hk R i j) ^ 2 := by
    rw [← hA_gram, hdet_split, hB_det, hB_adj, hM_adj, mul_pow, srrqrRho_def,
      Real.sq_sqrt (by positivity)]
    ring
  have hlhs_nn : 0 ≤ (block11 k hk R').det := det_block11_nonneg k hk hR'_tri hR'_nn
  have hrho_nn : 0 ≤ srrqrRho k hk R i j := by
    rw [srrqrRho_def]; exact Real.sqrt_nonneg _
  have hrhs_nn : 0 ≤ R₁₁.det * srrqrRho k hk R i j :=
    mul_nonneg (det_block11_nonneg k hk hR hR_nn) hrho_nn
  exact (sq_eq_sq₀ hlhs_nn hrhs_nn).mp hsq

/-- Ratio form of Lemma `l_srrqr1` (`supp2.tex:40`, `sec4.tex:434`):
`det(R'₁₁) / det(R₁₁) = ρ_{ij}`. -/
theorem det_block11_div_eq_srrqrRho {p k : ℕ} (hk : k ≤ p) {R Q' R' : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsUpperTriangular) (hR_nn : IsNonnegDiag R) (h11 : IsUnit (block11 k hk R))
    (i : Fin k) (j : Fin (p - k))
    (hQR : IsThinQR (R * Matrix.permMatrixHom (R := ℝ)
      (Equiv.swap (Fin.castLE hk i) ⟨k + j.1, by omega⟩)) Q' R')
    (hR'_nn : IsNonnegDiag R') :
    (block11 k hk R').det / (block11 k hk R).det = srrqrRho k hk R i j := by
  have hdet_ne : (block11 k hk R).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp h11).ne_zero
  rw [det_block11_eq_mul_srrqrRho hk hR hR_nn h11 i j hQR hR'_nn, mul_div_cancel_left₀ _ hdet_ne]

end LemmaL_srrqr1

/-! ### 2. Algorithm 4 (`alg_srrqr`): CPQR Initialization, Step Existence, and Termination -/

section Alg_srrqr

private noncomputable def permGramDet {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : ℝ :=
  let S₁ := colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π)
  (S₁ᵀ * S₁).det

private theorem permGramDet_eq_det_block11_sq {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    {S Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ} {π : Equiv.Perm (Fin p)}
    (hQR : IsPivotedQR S Q R π) :
    permGramDet k hk S π = (block11 k hk R).det ^ 2 := by
  have hQ₁ := colBlockLeft_isOrthonormalCols k hk ((isPivotedQR_iff).mp hQR).1
  have hS₁ := colBlockLeft_of_isPivotedQR k hk hQR
  dsimp only [permGramDet]
  rw [hS₁, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (colBlockLeft k hk Q)ᵀ,
    Matrix.isOrthonormalCols_iff.mp hQ₁, Matrix.one_mul, Matrix.det_mul, Matrix.det_transpose, sq]

/-- **CPQR initialization (`sec4.tex:492`)**: for `k ≤ p ≤ n` and `k ≤ S.rank`, there exists a
column-pivoted thin QR factorization `S * P₀ = Q₀ * R₀` with `IsNonnegDiag R₀` and nonsingular
leading `k × k` block `block11 k hkp R₀`. -/
theorem exists_cpqr_nonsing_block11 {n p k : ℕ} (hkp : k ≤ p) (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} (hrank : k ≤ S.rank) :
    ∃ (Q₀ : Matrix (Fin n) (Fin p) ℝ) (R₀ : Matrix (Fin p) (Fin p) ℝ)
      (π₀ : Equiv.Perm (Fin p)),
      IsPivotedQR S Q₀ R₀ π₀ ∧ IsNonnegDiag R₀ ∧ IsUnit (block11 k hkp R₀) := by
  obtain ⟨Q, hQ, R, π, hR_trap, hR_zero, hR_pos, _, hS_eq⟩ := Matrix.exists_cpqr_factorization S
  let Q₀ : Matrix (Fin n) (Fin p) ℝ := Q.submatrix id (Fin.castLE hpn)
  let R₀ : Matrix (Fin p) (Fin p) ℝ := R.submatrix (Fin.castLE hpn) id
  let π₀ : Equiv.Perm (Fin p) := π⁻¹
  have hQ₀_orth : Q₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup hQ hpn
  have hR₀_tri : R₀.IsUpperTriangular :=
    hR_trap.submatrix_castLE_isUpperTriangular hpn le_rfl
  have hperm_eq : Matrix.permMatrixHom (R := ℝ) π₀ = π.permMatrix ℝ := by
    rw [← Matrix.one_mul (Matrix.permMatrixHom (R := ℝ) π₀), mul_permMatrixHom,
      ← Matrix.mul_permMatrix (1 : Matrix (Fin p) (Fin p) ℝ) π, Matrix.one_mul]
  have hQR_eq : Q * R = Q₀ * R₀ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hpn) ⊆ (Finset.univ : Finset (Fin n)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hpn hab]; rfl
    · intro l _ hl
      have hpl : p ≤ (l : ℕ) := by
        by_contra hlt
        exact hl (Finset.mem_image.mpr ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [Matrix.isUpperTrapezoidal_iff.mp hR_trap l j (lt_of_lt_of_le j.2 hpl), mul_zero]
  have hfac : S * Matrix.permMatrixHom (R := ℝ) π₀ = Q₀ * R₀ := by
    rw [hperm_eq, ← hQR_eq]
    calc S * π.permMatrix ℝ
        = (Q * R * (π.permMatrix ℝ)ᴴ) * π.permMatrix ℝ := by rw [← hS_eq]
      _ = Q * R * ((π.permMatrix ℝ)ᴴ * π.permMatrix ℝ) := Matrix.mul_assoc _ _ _
      _ = Q * R := by rw [Matrix.conjTranspose_permMatrix_mul, Matrix.mul_one]
  have hR₀_nn : IsNonnegDiag R₀ := (isNonnegDiag_iff).mpr fun i ↦ by
    by_cases hi : i.1 < S.rank
    · exact (hR_pos ⟨i.1, hi⟩).le
    · have h0 := hR_zero (Fin.castLE hpn i) (by simp; omega) i
      exact h0 ▸ le_rfl
  have h11_unit : IsUnit (block11 k hkp R₀) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_of_isUpperTriangular (block11_isUpperTriangular k hkp hR₀_tri)]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [block11_apply]; exact (hR_pos ⟨i.1, by omega⟩).ne'
  exact ⟨Q₀, R₀, π₀, (isPivotedQR_iff).mpr ⟨hQ₀_orth, hR₀_tri, hfac⟩, hR₀_nn, h11_unit⟩

/-- A valid Algorithm 4 step `SrrqrStepRel k hk f s s'` (`0 < f`) preserves `IsPivotedQR`,
`IsNonnegDiag`, and `IsUnit (block11 k hk s'.R)`, while scaling `det(R₁₁)` strictly above `f`. -/
theorem srrqrStep_preserves {n p k : ℕ} (hk : k ≤ p) {S : Matrix (Fin n) (Fin p) ℝ}
    {f : ℝ} (hf : 0 < f) {s s' : QRFactors n p}
    (hQR : IsPivotedQR S s.Q s.R s.perm) (hnn : IsNonnegDiag s.R)
    (h11 : IsUnit (block11 k hk s.R)) (hstep : SrrqrStepRel k hk f s s') :
    IsPivotedQR S s'.Q s'.R s'.perm ∧ IsNonnegDiag s'.R ∧ IsUnit (block11 k hk s'.R) ∧
      f * (block11 k hk s.R).det < (block11 k hk s'.R).det := by
  obtain ⟨i, j, Q', R', hrho, hThin, hnn', hperm', hQ', hR'⟩ :=
    (srrqrStepRel_def k hk f s s').mp hstep
  obtain ⟨hQ_orth, hR_tri, hSP⟩ := (isPivotedQR_iff).mp hQR
  obtain ⟨hQ'_orth, hR'_tri, hRP⟩ := (isThinQR_iff).mp hThin
  have hQR' : IsPivotedQR S s'.Q s'.R s'.perm := by
    refine (isPivotedQR_iff).mpr ⟨hQ' ▸ isOrthonormalCols_mul hQ_orth hQ'_orth,
      hR' ▸ hR'_tri, ?_⟩
    rw [hperm', hQ', hR', map_mul, ← Matrix.mul_assoc, hSP, Matrix.mul_assoc, hRP,
      ← Matrix.mul_assoc]
  have hdet_pos : 0 < (block11 k hk s.R).det := det_block11_pos k hk hR_tri hnn h11
  have hdet_eq := det_block11_eq_mul_srrqrRho hk hR_tri hnn h11 i j hThin hnn'
  have hdet_gt : f * (block11 k hk s.R).det < (block11 k hk s'.R).det := by
    rw [hR', hdet_eq, mul_comm f]
    exact mul_lt_mul_of_pos_left hrho hdet_pos
  have h11' : IsUnit (block11 k hk s'.R) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have h0 : 0 < f * (block11 k hk s.R).det := mul_pos hf hdet_pos
    linarith
  exact ⟨hQR', hR' ▸ hnn', h11', hdet_gt⟩

/-- Single-step existence for Algorithm 4 (`alg_srrqr`): whenever `¬ IsSrrqrTerminated k hk f s.R`
with `IsPivotedQR S s.Q s.R s.perm`, `IsNonnegDiag s.R`, `IsUnit (block11 k hk s.R)`, and
`0 < f`, there exists a successor `s'` satisfying `SrrqrStepRel k hk f s s'` and preserving all
invariants with strict determinant increase `f * det(s.R₁₁) < det(s'.R₁₁)`. -/
theorem srrqrStep_exists {n p k : ℕ} (hk : k ≤ p) {S : Matrix (Fin n) (Fin p) ℝ}
    {f : ℝ} (hf : 0 < f) {s : QRFactors n p}
    (hQR : IsPivotedQR S s.Q s.R s.perm) (hnn : IsNonnegDiag s.R)
    (h11 : IsUnit (block11 k hk s.R)) (hnot : ¬ IsSrrqrTerminated k hk f s.R) :
    ∃ s' : QRFactors n p, SrrqrStepRel k hk f s s' ∧
      IsPivotedQR S s'.Q s'.R s'.perm ∧ IsNonnegDiag s'.R ∧ IsUnit (block11 k hk s'.R) ∧
      f * (block11 k hk s.R).det < (block11 k hk s'.R).det := by
  rw [isSrrqrTerminated_iff] at hnot
  push Not at hnot
  obtain ⟨i, j, hrho⟩ := hnot
  let π_ij : Equiv.Perm (Fin p) := Equiv.swap (Fin.castLE hk i) ⟨k + j.1, by omega⟩
  obtain ⟨Q', R', hThin, hnn', _⟩ :=
    exists_thin_qr_real (le_refl p) (s.R * Matrix.permMatrixHom (R := ℝ) π_ij)
  let s' : QRFactors n p := ⟨s.perm * π_ij, s.Q * Q', R'⟩
  have hstep : SrrqrStepRel k hk f s s' :=
    (srrqrStepRel_def k hk f s s').mpr ⟨i, j, Q', R', hrho, hThin, hnn', rfl, rfl, rfl⟩
  exact ⟨s', hstep, srrqrStep_preserves hk hf hQR hnn h11 hstep⟩

/-- Every state along an Algorithm 4 trace (`0 < f`) preserves `IsPivotedQR`, `IsNonnegDiag`, and
`IsUnit (block11 k hk (st t).R)`. -/
theorem srrqrTrace_invariant {n p k T : ℕ} (hk : k ≤ p) {S : Matrix (Fin n) (Fin p) ℝ}
    {f : ℝ} (hf : 0 < f) {st : Fin (T + 1) → QRFactors n p}
    (hQR₀ : IsPivotedQR S (st 0).Q (st 0).R (st 0).perm)
    (hnn₀ : IsNonnegDiag (st 0).R) (h11₀ : IsUnit (block11 k hk (st 0).R))
    (hsteps : ∀ t : Fin T, SrrqrStepRel k hk f (st t.castSucc) (st t.succ))
    (t : Fin (T + 1)) :
    IsPivotedQR S (st t).Q (st t).R (st t).perm ∧ IsNonnegDiag (st t).R ∧
      IsUnit (block11 k hk (st t).R) := by
  induction t using Fin.induction with
  | zero => exact ⟨hQR₀, hnn₀, h11₀⟩
  | succ i ih =>
    obtain ⟨hQRi, hnni, h11i⟩ := ih
    exact ⟨(srrqrStep_preserves hk hf hQRi hnni h11i (hsteps i)).1,
      (srrqrStep_preserves hk hf hQRi hnni h11i (hsteps i)).2.1,
      (srrqrStep_preserves hk hf hQRi hnni h11i (hsteps i)).2.2.1⟩

private theorem exists_srrqr_trace_from {n p k : ℕ} (hk : k ≤ p)
    {S : Matrix (Fin n) (Fin p) ℝ} {f : ℝ} (hf : 1 ≤ f) :
    ∀ (m : ℕ) (s₀ : QRFactors n p),
      IsPivotedQR S s₀.Q s₀.R s₀.perm → IsNonnegDiag s₀.R → IsUnit (block11 k hk s₀.R) →
      (Finset.univ.filter fun τ : Equiv.Perm (Fin p) ↦
        permGramDet k hk S s₀.perm < permGramDet k hk S τ).card ≤ m →
      ∃ (T : ℕ) (st : Fin (T + 1) → QRFactors n p), st 0 = s₀ ∧
        (∀ t : Fin T, SrrqrStepRel k hk f (st t.castSucc) (st t.succ)) ∧
        IsSrrqrTerminated k hk f (st (Fin.last T)).R := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s₀ hQR₀ hnn₀ h11₀ hm
    by_cases hterm : IsSrrqrTerminated k hk f s₀.R
    · exact ⟨0, fun _ ↦ s₀, rfl, fun t ↦ Fin.elim0 t, hterm⟩
    · obtain ⟨s₁, hstep₀, hQR₁, hnn₁, h11₁, hgt⟩ :=
        srrqrStep_exists hk (lt_of_lt_of_le zero_lt_one hf) hQR₀ hnn₀ h11₀ hterm
      have hdet0_pos : 0 < (block11 k hk s₀.R).det :=
        det_block11_pos k hk ((isPivotedQR_iff).mp hQR₀).2.1 hnn₀ h11₀
      have hdet_lt : (block11 k hk s₀.R).det < (block11 k hk s₁.R).det :=
        (le_mul_of_one_le_left hdet0_pos.le hf).trans_lt hgt
      have hgram_lt : permGramDet k hk S s₀.perm < permGramDet k hk S s₁.perm := by
        rw [permGramDet_eq_det_block11_sq k hk hQR₀, permGramDet_eq_det_block11_sq k hk hQR₁]
        exact pow_lt_pow_left₀ hdet_lt hdet0_pos.le (by decide)
      let c₁ := (Finset.univ.filter fun τ : Equiv.Perm (Fin p) ↦
        permGramDet k hk S s₁.perm < permGramDet k hk S τ).card
      have hlt_m : c₁ < m := by
        refine lt_of_lt_of_le (Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
          ⟨s₁.perm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgram_lt⟩, by simp⟩)) hm
        exact fun τ hτ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hgram_lt.trans (Finset.mem_filter.mp hτ).2⟩
      obtain ⟨T₁, st₁, hst₁0, hsteps₁, hterm₁⟩ := ih c₁ hlt_m s₁ hQR₁ hnn₁ h11₁ le_rfl
      refine ⟨T₁ + 1, Fin.cons s₀ st₁, rfl, fun t ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun t' ↦ ?_) t
        · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hst₁0]; exact hstep₀
        · rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]; exact hsteps₁ t'
      · rw [show Fin.last (T₁ + 1) = (Fin.last T₁).succ from Fin.ext rfl, Fin.cons_succ]
        exact hterm₁

/-- **Finite trace termination of Algorithm 4 (`alg_srrqr`, `sec4.tex:488-508`)**: for
`k ≤ p ≤ n`, `k ≤ S.rank`, and `1 ≤ f`, there exists a finite execution trace from a CPQR
initialization to a terminated strong rank-revealing QR state. -/
theorem exists_srrqr_trace_terminated {n p k : ℕ} (hkp : k ≤ p) (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} (hrank : k ≤ S.rank) {f : ℝ} (hf : 1 ≤ f) :
    ∃ (T : ℕ) (st : Fin (T + 1) → QRFactors n p),
      IsPivotedQR S (st 0).Q (st 0).R (st 0).perm ∧
      IsNonnegDiag (st 0).R ∧
      IsUnit (block11 k hkp (st 0).R) ∧
      (∀ t : Fin T, SrrqrStepRel k hkp f (st t.castSucc) (st t.succ)) ∧
      IsSrrqrTerminated k hkp f (st (Fin.last T)).R := by
  obtain ⟨Q₀, R₀, π₀, hQR₀, hnn₀, h11₀⟩ := exists_cpqr_nonsing_block11 hkp hpn hrank
  let s₀ : QRFactors n p := ⟨π₀, Q₀, R₀⟩
  obtain ⟨T, st, hst0, hsteps, hterm⟩ :=
    exists_srrqr_trace_from hkp hf (Fintype.card (Equiv.Perm (Fin p))) s₀ hQR₀ hnn₀ h11₀
      (Finset.card_filter_le _ _)
  exact ⟨T, st, hst0 ▸ hQR₀, hst0 ▸ hnn₀, hst0 ▸ h11₀, hsteps, hterm⟩

/-- **Terminated state existence for Algorithm 4 (`alg_srrqr`)**: for `k ≤ p ≤ n`, `k ≤ S.rank`,
and `1 ≤ f`, there exists a pivoted QR factorization `(Q, R, π)` with `IsNonnegDiag R`,
`IsUnit (block11 k hkp R)`, and `IsSrrqrTerminated k hkp f R`. -/
theorem exists_srrqr_terminated {n p k : ℕ} (hkp : k ≤ p) (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} (hrank : k ≤ S.rank) {f : ℝ} (hf : 1 ≤ f) :
    ∃ (Q : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
      (π : Equiv.Perm (Fin p)),
      IsPivotedQR S Q R π ∧ IsNonnegDiag R ∧ IsUnit (block11 k hkp R) ∧
        IsSrrqrTerminated k hkp f R := by
  obtain ⟨T, st, hQR₀, hnn₀, h11₀, hsteps, hterm⟩ :=
    exists_srrqr_trace_terminated hkp hpn hrank hf
  obtain ⟨hQRT, hnnT, h11T⟩ :=
    srrqrTrace_invariant hkp (lt_of_lt_of_le zero_lt_one hf) hQR₀ hnn₀ h11₀ hsteps (Fin.last T)
  exact ⟨(st (Fin.last T)).Q, (st (Fin.last T)).R, (st (Fin.last T)).perm,
    hQRT, hnnT, h11T, hterm⟩

end Alg_srrqr

/-! ### 3. Lemma `l_srrqr` and Theorem `t_srrqr`: Strong Rank-Revealing QR Bounds -/

section TheoremT_srrqr

private theorem singularValue_smul_nonneg {m r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix (Fin m) (Fin r) ℝ) (j : ℕ) :
    (c • A).singularValue j = c * A.singularValue j := by
  have hlin : (c • A).toEuclideanLin = c • A.toEuclideanLin := by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [Matrix.singularValue_def, Matrix.singularValue_def, hlin,
    LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg hc]

private theorem singularValue_blockDiagJoin {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin (p - k)) (Fin (p - k)) ℝ)
    (hdom : B.singularValue 0 ≤ A.singularValue (k - 1)) :
    (∀ i : Fin k, (blockDiagJoin k hkp.le A B).singularValue i.1 = A.singularValue i.1) ∧
      (∀ j : Fin (p - k),
        (blockDiagJoin k hkp.le A B).singularValue (k + j.1) = B.singularValue j.1) := by
  obtain ⟨D₁, hD₁⟩ := Matrix.exists_fullSVD A
  obtain ⟨D₂, hD₂⟩ := Matrix.exists_fullSVD B
  let U := blockDiagJoin k hkp.le D₁.U D₂.U
  let V := blockDiagJoin k hkp.le D₁.V D₂.V
  let d : Fin p → ℝ := fun t ↦
    if ht : t.1 < k then A.singularValue t.1 else B.singularValue (t.1 - k)
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    blockDiagJoin_mem_orthogonalGroup k hkp.le hD₁.1 hD₂.1
  have hV_mem : V ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    blockDiagJoin_mem_orthogonalGroup k hkp.le hD₁.2.1 hD₂.2.1
  have hfac : blockDiagJoin k hkp.le A B = U * Matrix.diagonal d * Vᵀ := by
    have hdiag_split : Matrix.diagonal d =
        blockDiagJoin k hkp.le
          (Matrix.diagonal fun i : Fin k ↦ A.singularValue i.1)
          (Matrix.diagonal fun j : Fin (p - k) ↦ B.singularValue j.1) := by
      ext r t
      by_cases hr : r.1 < k <;> by_cases ht : t.1 < k
      · simp [d, hr, ht, Matrix.diagonal_apply, Fin.ext_iff]
      · have hne : r ≠ t := fun h ↦ ht (h ▸ hr)
        simp [d, hr, ht, hne]
      · have hne : r ≠ t := fun h ↦ hr (h ▸ ht)
        simp [d, hr, ht, hne]
      · have hiff : r = t ↔ (⟨r.1 - k, by omega⟩ : Fin (p - k)) = ⟨t.1 - k, by omega⟩ := by
          simp only [Fin.ext_iff]; omega
        simp [d, hr, ht, Matrix.diagonal_apply, hiff]
    have hsigma_diag : ∀ {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} {D : Matrix.FullSVD m m},
        D.IsFullSVD X → D.sigmaMatrix = Matrix.diagonal fun t : Fin m ↦ X.singularValue t.1 := by
      intro m X D hD; ext r t; by_cases hrt : r = t
      · subst hrt; simpa [Matrix.singularValue_def] using hD.singularValues_eq ⟨r.1, by simp⟩
      · simp [Matrix.FullSVD.sigmaMatrix_apply, hrt, Fin.val_ne_of_ne hrt]
    rw [hdiag_split, blockDiagJoin_transpose, blockDiagJoin_mul, blockDiagJoin_mul,
      ← hsigma_diag hD₁, ← hsigma_diag hD₂]
    congr 1; exacts [hD₁.2.2.2.2, hD₂.2.2.2.2]
  have hd_nn : ∀ t : Fin p, 0 ≤ d t := fun t ↦ by
    dsimp only [d]; split_ifs <;> exact Matrix.singularValue_nonneg _ _
  have hd_anti : Antitone d := fun a b hab ↦ by
    have hab' : a.1 ≤ b.1 := hab
    dsimp only [d]; split_ifs with hb ha ha
    · exact A.singularValue_antitone hab'
    · omega
    · exact (B.singularValue_antitone (Nat.zero_le _)).trans
        (hdom.trans (A.singularValue_antitone (by omega)))
    · exact B.singularValue_antitone (by omega)
  have hVt_mem : Vᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr (by
      rw [Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV_mem)
  have heq : ∀ t : Fin p, (blockDiagJoin k hkp.le A B).singularValue t.1 = d t := fun t ↦ by
    rw [hfac, singularValue_mul_orthogonal_right _ hVt_mem,
      singularValue_orthogonal_mul_left hU_mem, singularValue_diagonal_of_antitone hd_nn hd_anti]
  refine ⟨fun i ↦ by simpa [d, i.2] using heq (Fin.castLE hkp.le i), fun j ↦ ?_⟩
  have hnot : ¬ (k + j.1 < k) := by omega
  simpa [d, hnot] using heq ⟨k + j.1, by omega⟩

private theorem spectralNorm_fromFinBlocks_upper {p k : ℕ} (hk : k ≤ p)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (M : Matrix (Fin k) (Fin (p - k)) ℝ) :
    Matrix.spectralNorm (fromFinBlocks k hk (a • 1) M 0 (b • 1)) ≤
      Real.sqrt (a ^ 2 + b ^ 2 + Matrix.spectralNorm M ^ 2) := by
  let W := fromFinBlocks k hk (a • 1) M 0 (b • 1); let c := Matrix.spectralNorm M
  rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  let x₁ : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i : Fin k ↦ x.ofLp (Fin.castLE hk i))
  let x₂ : EuclideanSpace ℝ (Fin (p - k)) :=
    WithLp.toLp 2 (fun j : Fin (p - k) ↦ x.ofLp ⟨k + j.1, by omega⟩)
  have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_fin_split k hk]
  let y₁ : EuclideanSpace ℝ (Fin k) := a • x₁ + M.toEuclideanLin x₂
  let y₂ : EuclideanSpace ℝ (Fin (p - k)) := b • x₂
  have hy_top : ∀ i : Fin k,
      (W.toEuclideanLin x).ofLp (Fin.castLE hk i) = y₁.ofLp i := fun i ↦ by
    change (W *ᵥ x.ofLp) (Fin.castLE hk i) = a * x₁.ofLp i + (M *ᵥ x₂.ofLp) i
    rw [Matrix.mulVec, dotProduct, sum_fin_split k hk, Matrix.mulVec, dotProduct]
    have h1 : (∑ t : Fin k, W (Fin.castLE hk i) (Fin.castLE hk t) *
        x.ofLp (Fin.castLE hk t)) = a * x₁.ofLp i := by
      rw [Finset.sum_eq_single i]
      · simp [W, fromFinBlocks_apply, i.2, x₁]
      · intro t _ hti; have hne : (i : Fin k) ≠ t := hti.symm
        simp [W, fromFinBlocks_apply, i.2, t.2, hne]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    have h2 : (∑ j : Fin (p - k), W (Fin.castLE hk i) ⟨k + j.1, by omega⟩ *
        x.ofLp ⟨k + j.1, by omega⟩) = ∑ j : Fin (p - k), M i j * x₂.ofLp j :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hnot : ¬ (k + j.1 < k) := by omega
        simp [W, fromFinBlocks_apply, i.2, hnot, x₂]
    rw [h1, h2]
  have hy_bot : ∀ j : Fin (p - k),
      (W.toEuclideanLin x).ofLp ⟨k + j.1, by omega⟩ = y₂.ofLp j := fun j ↦ by
    change (W *ᵥ x.ofLp) ⟨k + j.1, by omega⟩ = b * x₂.ofLp j
    rw [Matrix.mulVec, dotProduct, sum_fin_split k hk]
    have hnotj : ¬ (k + j.1 < k) := by omega
    have h1 : (∑ t : Fin k, W ⟨k + j.1, by omega⟩ (Fin.castLE hk t) *
        x.ofLp (Fin.castLE hk t)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [W, fromFinBlocks_apply, hnotj, t.2]
    have h2 : (∑ t : Fin (p - k), W ⟨k + j.1, by omega⟩ ⟨k + t.1, by omega⟩ *
        x.ofLp ⟨k + t.1, by omega⟩) = b * x₂.ofLp j := by
      rw [Finset.sum_eq_single j]
      · simp [W, fromFinBlocks_apply, hnotj, x₂]
      · intro t _ htj; have hnott : ¬ (k + t.1 < k) := by omega
        simp [W, fromFinBlocks_apply, hnotj, hnott, htj.symm]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    rw [h1, zero_add, h2]
  have hWx_sq : ‖W.toEuclideanLin x‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_fin_split k hk]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hy_top i])
      (Finset.sum_congr rfl fun j _ ↦ by rw [hy_bot j])
  have hy₁_norm : ‖y₁‖ ≤ a * ‖x₁‖ + c * ‖x₂‖ :=
    (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha])
      (Matrix.norm_toEuclideanLin_le_spectralNorm M x₂))
  have hy₁_sq : ‖y₁‖ ^ 2 ≤ (a * ‖x₁‖ + c * ‖x₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy₁_norm 2
  have hy₂_sq : ‖y₂‖ ^ 2 = b ^ 2 * ‖x₂‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, mul_pow]
  rw [hWx_sq, hy₂_sq, hx_sq]
  nlinarith [sq_nonneg (b * ‖x₁‖), sq_nonneg (c * ‖x₁‖ - a * ‖x₂‖)]

private theorem srrqr_sum_norm_sq_le {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    {R : Matrix (Fin p) (Fin p) ℝ} (h11 : IsUnit (block11 k hkp.le R))
    {f : ℝ} (hterm : IsSrrqrTerminated k hkp.le f R) :
    let R₁₁ := block11 k hkp.le R
    let R₁₂ := block12 k hkp.le R
    let R₂₂ := block22 k hkp.le R
    let C := R₁₁⁻¹ * R₁₂
    let α := R₂₂.singularValue 0 / R₁₁.singularValue (k - 1)
    1 + α ^ 2 + Matrix.spectralNorm C ^ 2 ≤ 1 + f ^ 2 * (k : ℝ) * (p - k : ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  intro R₁₁ R₁₂ R₂₂ C α
  have hC_sq : Matrix.spectralNorm C ^ 2 ≤ ∑ i : Fin k, ∑ j : Fin (p - k), C i j ^ 2 := by
    have h1 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg C)
      (Matrix.spectralNorm_le_frobenius_norm C) 2
    rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq] at h1
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h1
    exact h1.trans_eq Finset.sum_comm
  have hα_eq : α = Matrix.spectralNorm R₂₂ * Matrix.spectralNorm R₁₁⁻¹ := by
    dsimp only [α]
    rw [Matrix.singularValue_zero_eq_spectralNorm,
      spectralNorm_inv_eq_inv_singularValue_last hk1 h11, div_eq_mul_inv]
  have hR₂₂_sq : Matrix.spectralNorm R₂₂ ^ 2 ≤ ∑ j : Fin (p - k), srrqrColNorm R₂₂ j ^ 2 := by
    have h2 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg R₂₂)
      (Matrix.spectralNorm_le_frobenius_norm R₂₂) 2
    rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq] at h2
    simp_rw [srrqrColNorm_def]; exact h2
  have hR₁₁_sq : Matrix.spectralNorm R₁₁⁻¹ ^ 2 ≤ ∑ i : Fin k, srrqrInvRowNorm R₁₁ i ^ 2 := by
    have h3 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg (R₁₁⁻¹)ᵀ)
      (Matrix.spectralNorm_le_frobenius_norm (R₁₁⁻¹)ᵀ) 2
    rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq, Matrix.spectralNorm_transpose] at h3
    simp_rw [srrqrInvRowNorm_def]; exact h3
  have hα_sq : α ^ 2 ≤
      ∑ i : Fin k, ∑ j : Fin (p - k), (srrqrColNorm R₂₂ j * srrqrInvRowNorm R₁₁ i) ^ 2 := by
    rw [hα_eq, mul_pow]
    refine (mul_le_mul hR₂₂_sq hR₁₁_sq (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq ?_
    rw [mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_rho :
      (∑ i : Fin k, ∑ j : Fin (p - k),
        (C i j ^ 2 + (srrqrColNorm R₂₂ j * srrqrInvRowNorm R₁₁ i) ^ 2)) ≤
        f ^ 2 * (k : ℝ) * (p - k : ℝ) := by
    calc (∑ i : Fin k, ∑ j : Fin (p - k),
          (C i j ^ 2 + (srrqrColNorm R₂₂ j * srrqrInvRowNorm R₁₁ i) ^ 2))
        = ∑ i : Fin k, ∑ j : Fin (p - k), srrqrRho k hkp.le R i j ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [srrqrRho_def, Real.sq_sqrt (by positivity)]
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin (p - k), f ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hle := (isSrrqrTerminated_iff).mp hterm i j
            rw [srrqrRho_def] at hle ⊢; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      _ = f ^ 2 * (k : ℝ) * (p - k : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Nat.cast_sub hkp.le]; ring
  calc 1 + α ^ 2 + Matrix.spectralNorm C ^ 2
      ≤ 1 + (∑ i : Fin k, ∑ j : Fin (p - k),
          (srrqrColNorm R₂₂ j * srrqrInvRowNorm R₁₁ i) ^ 2) +
          ∑ i : Fin k, ∑ j : Fin (p - k), C i j ^ 2 := by linarith
    _ = 1 + ∑ i : Fin k, ∑ j : Fin (p - k),
          (C i j ^ 2 + (srrqrColNorm R₂₂ j * srrqrInvRowNorm R₁₁ i) ^ 2) := by
        rw [add_assoc]; congr 1; simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ 1 + f ^ 2 * (k : ℝ) * (p - k : ℝ) := by linarith

/-- **Lemma `l_srrqr` (`supp2.tex:159-245`)**: if `S * P = Q * R` is a column-pivoted thin QR
factorization with `1 ≤ k < p`, `IsUnit (block11 k hk.le R)`, and `IsSrrqrTerminated k hk.le f R`,
then:
1. `∀ (i : Fin k) (j : Fin (p - k)), |(R₁₁⁻¹ * R₁₂) i j| ≤ f`;
2. `∀ j : Fin (p - k), σ_j(R₂₂) ≤ σ_{k + j}(S) * √(1 + f² k (p - k))`;
3. `∀ i : Fin k, σ_i(S) / √(1 + f² k (p - k)) ≤ σ_i(R₁₁)`. -/
theorem l_srrqr {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    {S Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {π : Equiv.Perm (Fin p)} {f : ℝ}
    (hQR : IsPivotedQR S Q R π) (h11 : IsUnit (block11 k hkp.le R))
    (hterm : IsSrrqrTerminated k hkp.le f R) :
    (∀ (i : Fin k) (j : Fin (p - k)),
        |((block11 k hkp.le R)⁻¹ * block12 k hkp.le R) i j| ≤ f) ∧
      (∀ j : Fin (p - k),
        (block22 k hkp.le R).singularValue j.1 ≤
          S.singularValue (k + j.1) * Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ))) ∧
      (∀ i : Fin k,
        S.singularValue i.1 / Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ)) ≤
          (block11 k hkp.le R).singularValue i.1) := by
  let R₁₁ := block11 k hkp.le R; let R₁₂ := block12 k hkp.le R; let R₂₂ := block22 k hkp.le R
  let C := R₁₁⁻¹ * R₁₂; let α := R₂₂.singularValue 0 / R₁₁.singularValue (k - 1)
  let Msqrt := Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ))
  have h21 : block21 k hkp.le R = 0 :=
    block21_eq_zero_of_isUpperTriangular k hkp.le ((isPivotedQR_iff).mp hQR).2.1
  have hR_blocks : R = fromFinBlocks k hkp.le R₁₁ R₁₂ 0 R₂₂ := by
    conv_lhs => rw [← fromFinBlocks_eq_self k hkp.le R, h21]
  have hR₁₁_mul_inv : R₁₁ * R₁₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R₁₁ ((Matrix.isUnit_iff_isUnit_det R₁₁).mp h11)
  have hR₁₁_C : R₁₁ * C = R₁₂ := by
    dsimp only [C]; rw [← Matrix.mul_assoc, hR₁₁_mul_inv, Matrix.one_mul]
  have hσ_last_pos : 0 < R₁₁.singularValue (k - 1) :=
    (isUnit_iff_singularValue_last_pos hk1 R₁₁).mp h11
  have hα_nn : 0 ≤ α := div_nonneg (Matrix.singularValue_nonneg R₂₂ 0) hσ_last_pos.le
  have hsum_le := srrqr_sum_norm_sq_le hk1 hkp h11 hterm
  have hMsqrt_pos : 0 < Msqrt := Real.sqrt_pos.mpr (by
    have hnn : 0 ≤ f ^ 2 * (k : ℝ) * (p - k : ℝ) :=
      mul_nonneg (mul_nonneg (sq_nonneg f) (Nat.cast_nonneg k))
        (sub_nonneg.mpr (Nat.cast_le.mpr hkp.le))
    linarith)
  have hbound1 : ∀ (i : Fin k) (j : Fin (p - k)), |C i j| ≤ f := fun i j ↦ by
    calc |C i j| = Real.sqrt (C i j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ srrqrRho k hkp.le R i j := by
          rw [srrqrRho_def]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      _ ≤ f := (isSrrqrTerminated_iff).mp hterm i j
  have hbound2 : ∀ j : Fin (p - k),
      R₂₂.singularValue j.1 ≤ S.singularValue (k + j.1) * Msqrt := by
    intro j
    let R_D := blockDiagJoin k hkp.le (α • R₁₁) R₂₂
    let W := fromFinBlocks k hkp.le (α • 1) (-C) 0 ((1 : ℝ) • 1)
    have hdom : R₂₂.singularValue 0 ≤ (α • R₁₁).singularValue (k - 1) := by
      rw [singularValue_smul_nonneg hα_nn]; dsimp only [α]
      rw [div_mul_cancel₀ _ hσ_last_pos.ne']
    have hRD_sv := (singularValue_blockDiagJoin hk1 hkp (α • R₁₁) R₂₂ hdom).2 j
    have hfac : R_D = R * W := by
      rw [hR_blocks]; dsimp only [R_D, W]; rw [blockDiagJoin_def, fromFinBlocks_mul, one_smul]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, hR₁₁_C, neg_add_cancel]
    have hW_norm : Matrix.spectralNorm W ≤ Msqrt := by
      have h1 := spectralNorm_fromFinBlocks_upper hkp.le hα_nn zero_le_one (-C)
      rw [Matrix.spectralNorm_neg, one_pow] at h1
      exact h1.trans (Real.sqrt_le_sqrt (by linarith [hsum_le]))
    have hweyl := singularValue_mul_le_mul_spectralNorm R W (k + j.1)
    rw [← hfac, hRD_sv] at hweyl; rw [singularValue_eq_of_isPivotedQR hQR (k + j.1)]
    exact hweyl.trans (mul_le_mul_of_nonneg_left hW_norm (Matrix.singularValue_nonneg R _))
  have hbound3 : ∀ i : Fin k, S.singularValue i.1 / Msqrt ≤ R₁₁.singularValue i.1 := by
    intro i; refine (div_le_iff₀ hMsqrt_pos).mpr ?_; rw [singularValue_eq_of_isPivotedQR hQR i.1]
    by_cases h22 : R₂₂.singularValue 0 = 0
    · have h22_zero : R₂₂ = 0 := by
        rw [← Matrix.spectralNorm_eq_zero_iff, ← Matrix.singularValue_zero_eq_spectralNorm]
        exact h22
      let Rhat_D := blockDiagJoin k hkp.le R₁₁ (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ)
      let What := fromFinBlocks k hkp.le ((1 : ℝ) • 1) C 0 ((0 : ℝ) • 1)
      have hdom : (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ).singularValue 0 ≤
          R₁₁.singularValue (k - 1) := by rw [Matrix.singularValue_zero]; exact hσ_last_pos.le
      have hRD_sv := (singularValue_blockDiagJoin hk1 hkp R₁₁ _ hdom).1 i
      have hfac : R = Rhat_D * What := by
        conv_lhs => rw [hR_blocks, h22_zero]
        dsimp only [Rhat_D, What]; rw [blockDiagJoin_def, fromFinBlocks_mul, one_smul, zero_smul]
        simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, hR₁₁_C]
      have hWhat_norm : Matrix.spectralNorm What ≤ Msqrt := by
        have h1 := spectralNorm_fromFinBlocks_upper hkp.le zero_le_one le_rfl C
        rw [one_pow, show (0 : ℝ) ^ 2 = 0 by ring, add_zero] at h1
        exact h1.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α, hsum_le]))
      have hweyl := singularValue_mul_le_mul_spectralNorm Rhat_D What i.1
      rw [← hfac, hRD_sv] at hweyl
      exact hweyl.trans (mul_le_mul_of_nonneg_left hWhat_norm (Matrix.singularValue_nonneg R₁₁ _))
    · have h22_pos : 0 < R₂₂.singularValue 0 :=
        lt_of_le_of_ne (Matrix.singularValue_nonneg R₂₂ 0) (Ne.symm h22)
      have hα_pos : 0 < α := div_pos h22_pos hσ_last_pos
      let Rhat_D := blockDiagJoin k hkp.le R₁₁ (α⁻¹ • R₂₂)
      let What := fromFinBlocks k hkp.le ((1 : ℝ) • 1) C 0 (α • 1)
      have hdom : (α⁻¹ • R₂₂).singularValue 0 ≤ R₁₁.singularValue (k - 1) := by
        rw [singularValue_smul_nonneg (inv_nonneg.mpr hα_nn)]; dsimp only [α]
        rw [inv_div, div_mul_cancel₀ _ h22_pos.ne']
      have hRD_sv := (singularValue_blockDiagJoin hk1 hkp R₁₁ (α⁻¹ • R₂₂) hdom).1 i
      have hfac : R = Rhat_D * What := by
        conv_lhs => rw [hR_blocks]
        dsimp only [Rhat_D, What]
        rw [blockDiagJoin_def, fromFinBlocks_mul, one_smul]
        simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, hR₁₁_C,
          Matrix.mul_smul, smul_smul, smul_zero, mul_inv_cancel₀ hα_pos.ne', one_smul]
      have hWhat_norm : Matrix.spectralNorm What ≤ Msqrt := by
        have h1 := spectralNorm_fromFinBlocks_upper hkp.le zero_le_one hα_nn C
        rw [one_pow] at h1; exact h1.trans (Real.sqrt_le_sqrt (by linarith [hsum_le]))
      have hweyl := singularValue_mul_le_mul_spectralNorm Rhat_D What i.1
      rw [← hfac, hRD_sv] at hweyl
      exact hweyl.trans (mul_le_mul_of_nonneg_left hWhat_norm (Matrix.singularValue_nonneg R₁₁ _))
  exact ⟨hbound1, hbound2, hbound3⟩

/-- **Approximate nullspace residual (`sec4.tex:414-420`)**: for a terminated strong
rank-revealing QR factorization `S * P = Q * R` with `1 ≤ k < p` and invertible `R₁₁`, the
columns of `P * Z` where `Z = [-(R₁₁⁻¹ * R₁₂); I_{p-k}]` have full column rank `p - k`,
entries bounded by `f` in the top `k` rows, and residual `S * (P * Z) = Q₂ * R₂₂` with
`‖S * (P * Z)‖₂ = ‖R₂₂‖₂ ≤ σ_k(S) * √(1 + f² k (p - k))`. -/
theorem srrqr_nullspace_residual {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    {S Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {π : Equiv.Perm (Fin p)} {f : ℝ}
    (hQR : IsPivotedQR S Q R π) (h11 : IsUnit (block11 k hkp.le R))
    (hterm : IsSrrqrTerminated k hkp.le f R) :
    let P := Matrix.permMatrixHom (R := ℝ) π
    let R₁₁ := block11 k hkp.le R
    let R₁₂ := block12 k hkp.le R
    let R₂₂ := block22 k hkp.le R
    let Z : Matrix (Fin p) (Fin (p - k)) ℝ := Matrix.of fun r j ↦
      if hr : r.1 < k then -(R₁₁⁻¹ * R₁₂) ⟨r.1, hr⟩ j else if r.1 - k = j.1 then 1 else 0
    Z.rank = p - k ∧
      S * (P * Z) = colBlockRight k hkp.le Q * R₂₂ ∧
      Matrix.spectralNorm (S * (P * Z)) = Matrix.spectralNorm R₂₂ ∧
      Matrix.spectralNorm (S * (P * Z)) ≤
        S.singularValue k * Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ)) ∧
      (∀ (i : Fin k) (j : Fin (p - k)), |Z (Fin.castLE hkp.le i) j| ≤ f) := by
  intro P R₁₁ R₁₂ R₂₂ Z
  obtain ⟨hQ_orth, hR_tri, hSP⟩ := (isPivotedQR_iff).mp hQR
  obtain ⟨hbound1, hbound2, _⟩ := l_srrqr hk1 hkp hQR h11 hterm
  have hZ_rank : Z.rank = p - k := by
    have hinj : Function.Injective Z.mulVecLin := fun x y hxy ↦ by
      ext j
      have hj := congrFun hxy ⟨k + j.1, by omega⟩
      have hbot : ∀ v : Fin (p - k) → ℝ, (Z *ᵥ v) ⟨k + j.1, by omega⟩ = v j := fun v ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp [Z]
        · intro t _ htj
          have hne : j.1 ≠ t.1 := Fin.val_ne_of_ne htj.symm
          simp [Z, hne]
        · exact fun h ↦ absurd (Finset.mem_univ j) h
      simpa only [Matrix.mulVecLin_apply, hbot] using hj
    simpa [Matrix.rank] using LinearMap.finrank_range_of_inj hinj
  have hR₁₁_mul_inv : R₁₁ * R₁₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R₁₁ ((Matrix.isUnit_iff_isUnit_det R₁₁).mp h11)
  have hR₁₁_C : R₁₁ * (R₁₁⁻¹ * R₁₂) = R₁₂ := by
    rw [← Matrix.mul_assoc, hR₁₁_mul_inv, Matrix.one_mul]
  have hRZ : ∀ (r : Fin p) (j : Fin (p - k)),
      (R * Z) r j = if hr : r.1 < k then 0 else R₂₂ ⟨r.1 - k, by omega⟩ j := fun r j ↦ by
    rw [Matrix.mul_apply, sum_fin_split k hkp.le]
    by_cases hr : r.1 < k
    · simp only [hr, ↓reduceDIte]
      have htop : (∑ t : Fin k, R r (Fin.castLE hkp.le t) * Z (Fin.castLE hkp.le t) j) =
          -R₁₂ ⟨r.1, hr⟩ j := by
        calc (∑ t : Fin k, R r (Fin.castLE hkp.le t) * Z (Fin.castLE hkp.le t) j)
            = ∑ t : Fin k, -(R₁₁ ⟨r.1, hr⟩ t * (R₁₁⁻¹ * R₁₂) t j) :=
              Finset.sum_congr rfl fun t _ ↦ by
                have hlt : (Fin.castLE hkp.le t).1 < k := t.2
                simp only [Z, Matrix.of_apply, hlt, ↓reduceDIte, mul_neg]
                congr 1
                have hr' : Fin.castLE hkp.le ⟨r.1, hr⟩ = r := Fin.ext rfl
                have ht' : (⟨(Fin.castLE hkp.le t).1, hlt⟩ : Fin k) = t := Fin.ext rfl
                simp only [R₁₁, block11_apply, hr', ht']
          _ = -(R₁₁ * (R₁₁⁻¹ * R₁₂)) ⟨r.1, hr⟩ j := by
              rw [Finset.sum_neg_distrib, Matrix.mul_apply]
          _ = -R₁₂ ⟨r.1, hr⟩ j := by rw [hR₁₁_C]
      have hbot : (∑ s : Fin (p - k), R r ⟨k + s.1, by omega⟩ * Z ⟨k + s.1, by omega⟩ j) =
          R₁₂ ⟨r.1, hr⟩ j := by
        rw [Finset.sum_eq_single j]
        · have hnot : ¬ (k + j.1 < k) := by omega
          simp only [Z, Matrix.of_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
            ↓reduceIte, mul_one, R₁₂, block12_apply]; rfl
        · intro s _ hsj
          have hnot : ¬ (k + s.1 < k) := by omega
          have hne : s.1 ≠ j.1 := Fin.val_ne_of_ne hsj
          simp [Z, hnot, hne]
        · exact fun h ↦ absurd (Finset.mem_univ j) h
      rw [htop, hbot, neg_add_cancel]
    · simp only [hr, ↓reduceDIte]
      have htop : (∑ t : Fin k, R r (Fin.castLE hkp.le t) * Z (Fin.castLE hkp.le t) j) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          rw [hR_tri (Fin.lt_def.mpr (by simp; omega)), zero_mul]
      have hbot : (∑ s : Fin (p - k), R r ⟨k + s.1, by omega⟩ * Z ⟨k + s.1, by omega⟩ j) =
          R₂₂ ⟨r.1 - k, by omega⟩ j := by
        rw [Finset.sum_eq_single j]
        · have hnot : ¬ (k + j.1 < k) := by omega
          simp only [Z, Matrix.of_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
            ↓reduceIte, mul_one, R₂₂, block22_apply]
          have hr_eq : (⟨k + (r.1 - k), by omega⟩ : Fin p) = r := Fin.ext (by dsimp; omega)
          rw [hr_eq]
        · intro s _ hsj
          have hnot : ¬ (k + s.1 < k) := by omega
          have hne : s.1 ≠ j.1 := Fin.val_ne_of_ne hsj
          simp [Z, hnot, hne]
        · exact fun h ↦ absurd (Finset.mem_univ j) h
      rw [htop, zero_add, hbot]
  have hSZ : S * (P * Z) = colBlockRight k hkp.le Q * R₂₂ := by
    rw [← Matrix.mul_assoc, hSP, Matrix.mul_assoc]
    ext a j
    rw [Matrix.mul_apply, sum_fin_split k hkp.le, Matrix.mul_apply]
    have htop : (∑ t : Fin k, Q a (Fin.castLE hkp.le t) * (R * Z) (Fin.castLE hkp.le t) j) =
        0 := Finset.sum_eq_zero fun t _ ↦ by simp [hRZ, t.2]
    have hbot : (∑ s : Fin (p - k), Q a ⟨k + s.1, by omega⟩ * (R * Z) ⟨k + s.1, by omega⟩ j) =
        ∑ s : Fin (p - k), colBlockRight k hkp.le Q a s * R₂₂ s j :=
      Finset.sum_congr rfl fun s _ ↦ by
        have hnot : ¬ (k + s.1 < k) := by omega
        simp only [hRZ, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, colBlockRight_apply]
    rw [htop, zero_add, hbot]
  have hnorm : Matrix.spectralNorm (S * (P * Z)) = Matrix.spectralNorm R₂₂ := by
    rw [hSZ, ← Matrix.singularValue_zero_eq_spectralNorm,
      ← Matrix.singularValue_zero_eq_spectralNorm]
    exact (colBlockRight_isOrthonormalCols k hkp.le hQ_orth).singularValue_mul_left R₂₂ 0
  have hnorm_le : Matrix.spectralNorm (S * (P * Z)) ≤
      S.singularValue k * Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ)) := by
    rw [hnorm, ← Matrix.singularValue_zero_eq_spectralNorm]
    simpa only [Nat.add_zero] using hbound2 ⟨0, Nat.sub_pos_of_lt hkp⟩
  have hZ_bound : ∀ (i : Fin k) (j : Fin (p - k)), |Z (Fin.castLE hkp.le i) j| ≤ f := by
    intro i j
    have hi : (Fin.castLE hkp.le i).1 < k := i.2
    simp only [Z, Matrix.of_apply, hi, ↓reduceDIte, abs_neg]
    exact hbound1 ⟨(Fin.castLE hkp.le i).1, hi⟩ j
  exact ⟨hZ_rank, hSZ, hnorm, hnorm_le, hZ_bound⟩

/-- **Theorem `t_srrqr` (terminated-factor form, `sec4.tex:449-478`)**: from any terminated
strong rank-revealing QR factorization `S * P = Q * R` with `IsUnit R₁₁`, both the leading block
`R₁₁` (and `S₁ = colBlockLeft k _ (S * P)`) and trailing block `R₂₂` (and the CSS residuals
`(I - S₁ S₁†) S₂` and `(I - S₁ S₁†) S`) satisfy the full two-sided singular-value guarantees and
`|R₁₁⁻¹ R₁₂|_{ij} ≤ f`. -/
theorem t_srrqr_of_terminated {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    {S Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {π : Equiv.Perm (Fin p)} {f : ℝ}
    (hQR : IsPivotedQR S Q R π) (h11 : IsUnit (block11 k hkp.le R))
    (hterm : IsSrrqrTerminated k hkp.le f R) :
    let P := Matrix.permMatrixHom (R := ℝ) π
    let S₁ := colBlockLeft k hkp.le (S * P)
    let S₂ := colBlockRight k hkp.le (S * P)
    let R₁₁ := block11 k hkp.le R
    let R₁₂ := block12 k hkp.le R
    let R₂₂ := block22 k hkp.le R
    (∀ i : Fin k,
      S.singularValue i.1 / Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ)) ≤
          R₁₁.singularValue i.1 ∧
        R₁₁.singularValue i.1 = S₁.singularValue i.1 ∧
        S₁.singularValue i.1 ≤ S.singularValue i.1) ∧
    (∀ j : Fin (p - k),
      S.singularValue (k + j.1) ≤ R₂₂.singularValue j.1 ∧
        R₂₂.singularValue j.1 = (cssResidual S₁ S₂).singularValue j.1 ∧
        (cssResidual S₁ S₂).singularValue j.1 = (cssResidual S₁ S).singularValue j.1 ∧
        (cssResidual S₁ S).singularValue j.1 ≤
          S.singularValue (k + j.1) * Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ))) ∧
    (∀ (i : Fin k) (j : Fin (p - k)), |(R₁₁⁻¹ * R₁₂) i j| ≤ f) := by
  intro P S₁ S₂ R₁₁ R₁₂ R₂₂
  obtain ⟨h1, h2, h3⟩ := l_srrqr hk1 hkp hQR h11 hterm
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, h1⟩
  · exact ⟨h3 i, (singularValue_colBlockLeft_eq_block11 k hkp.le hQR i.1).symm,
      singularValue_colBlockLeft_perm_le k hkp.le S π i.1⟩
  · have hcss1 := singularValue_cssResidual_colBlockRight_eq_block22 k hkp.le hQR h11 j.1
    have hcss2 := singularValue_cssResidual_eq_colBlockRight k hkp.le S π j.1
    refine ⟨singularValue_add_le_block22_of_isPivotedQR k hkp.le hQR j.1, hcss1.symm, hcss2.symm,
      ?_⟩
    dsimp only [S₁, S₂, P] at hcss2 ⊢
    rw [hcss2, hcss1]
    exact h2 j

/-- **Theorem `t_srrqr` (Algorithm 4 existential form, `sec4.tex:449-478`)**: for `1 ≤ k < p ≤ n`,
`k ≤ S.rank`, and `1 ≤ f`, Algorithm 4 terminates in finitely many steps from a CPQR
initialization to a pivoted QR decomposition satisfying all two-sided singular-value and CSS
residual bounds of `t_srrqr_of_terminated` and `|(R₁₁⁻¹ R₁₂) i j| ≤ f`. -/
theorem t_srrqr {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} (hrank : k ≤ S.rank) {f : ℝ} (hf : 1 ≤ f) :
    ∃ (T : ℕ) (st : Fin (T + 1) → QRFactors n p),
      IsPivotedQR S (st 0).Q (st 0).R (st 0).perm ∧
      IsNonnegDiag (st 0).R ∧
      IsUnit (block11 k hkp.le (st 0).R) ∧
      (∀ t : Fin T, SrrqrStepRel k hkp.le f (st t.castSucc) (st t.succ)) ∧
      IsSrrqrTerminated k hkp.le f (st (Fin.last T)).R ∧
      let P := Matrix.permMatrixHom (R := ℝ) (st (Fin.last T)).perm
      let S₁ := colBlockLeft k hkp.le (S * P)
      let S₂ := colBlockRight k hkp.le (S * P)
      let R₁₁ := block11 k hkp.le (st (Fin.last T)).R
      let R₁₂ := block12 k hkp.le (st (Fin.last T)).R
      let R₂₂ := block22 k hkp.le (st (Fin.last T)).R
      (∀ i : Fin k,
        S.singularValue i.1 / Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ)) ≤
            R₁₁.singularValue i.1 ∧
          R₁₁.singularValue i.1 = S₁.singularValue i.1 ∧
          S₁.singularValue i.1 ≤ S.singularValue i.1) ∧
      (∀ j : Fin (p - k),
        S.singularValue (k + j.1) ≤ R₂₂.singularValue j.1 ∧
          R₂₂.singularValue j.1 = (cssResidual S₁ S₂).singularValue j.1 ∧
          (cssResidual S₁ S₂).singularValue j.1 = (cssResidual S₁ S).singularValue j.1 ∧
          (cssResidual S₁ S).singularValue j.1 ≤
            S.singularValue (k + j.1) * Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ))) ∧
      (∀ (i : Fin k) (j : Fin (p - k)), |(R₁₁⁻¹ * R₁₂) i j| ≤ f) := by
  obtain ⟨T, st, hQR₀, hnn₀, h11₀, hsteps, hterm⟩ :=
    exists_srrqr_trace_terminated hkp.le hpn hrank hf
  obtain ⟨hQRT, _, h11T⟩ :=
    srrqrTrace_invariant hkp.le (lt_of_lt_of_le zero_lt_one hf) hQR₀ hnn₀ h11₀ hsteps (Fin.last T)
  exact ⟨T, st, hQR₀, hnn₀, h11₀, hsteps, hterm,
    t_srrqr_of_terminated hk1 hkp hQRT h11T hterm⟩

/-- **Theorem `t_srrqr` (relative numerical-rank corollary, `sec4.tex:476-478`)**: if
`1 ≤ k < p ≤ n`, `1 ≤ f`, and `S` has relative numerical rank `k` at tolerance `η`, then
`k ≤ S.rank` holds automatically and Algorithm 4 terminates in finitely many steps to `S₁`
satisfying `SensIdentifiable S₁`, `S₁.rank = k`,
`η * σ₀(S) / √(1 + f² k (p - k)) < σ_{k-1}(S₁)`, and
`‖(I - S₁ S₁†) S‖₂ ≤ η * σ₀(S) * √(1 + f² k (p - k))`. -/
theorem t_srrqr_of_isRelNumericalRank {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p ≤ n)
    {S : Matrix (Fin n) (Fin p) ℝ} {η f : ℝ}
    (hrank : IsRelNumericalRank S η k) (hf : 1 ≤ f) :
    ∃ (T : ℕ) (st : Fin (T + 1) → QRFactors n p),
      IsPivotedQR S (st 0).Q (st 0).R (st 0).perm ∧
      IsNonnegDiag (st 0).R ∧
      IsUnit (block11 k hkp.le (st 0).R) ∧
      (∀ t : Fin T, SrrqrStepRel k hkp.le f (st t.castSucc) (st t.succ)) ∧
      IsSrrqrTerminated k hkp.le f (st (Fin.last T)).R ∧
      let P := Matrix.permMatrixHom (R := ℝ) (st (Fin.last T)).perm
      let S₁ := colBlockLeft k hkp.le (S * P)
      SensIdentifiable S₁ ∧
        S₁.rank = k ∧
        η * S.singularValue 0 / Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ)) <
          S₁.singularValue (k - 1) ∧
        Matrix.spectralNorm (cssResidual S₁ S) ≤
          (η * S.singularValue 0) * Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ)) := by
  have htol_nn : 0 ≤ η * S.singularValue 0 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm]; exact hrank.1
  obtain ⟨hgt, hle⟩ := (isRelNumericalRank_iff_of_pos hk1).mp hrank
  have hσ_pos : 0 < S.singularValue (k - 1) := lt_of_le_of_lt htol_nn hgt
  have hrank' : k ≤ S.rank := by
    have hlt := (Matrix.singularValue_pos_iff S (k - 1)).mp hσ_pos
    omega
  obtain ⟨T, st, hQR₀, hnn₀, h11₀, hsteps, hterm, hb1, hb2, _⟩ :=
    t_srrqr hk1 hkp hpn hrank' hf
  let Msqrt := Real.sqrt (1 + f ^ 2 * (k : ℝ) * (p - k : ℝ))
  have hMsqrt_pos : 0 < Msqrt := Real.sqrt_pos.mpr (by
    have hnn : 0 ≤ f ^ 2 * (k : ℝ) * (p - k : ℝ) :=
      mul_nonneg (mul_nonneg (sq_nonneg f) (Nat.cast_nonneg k))
        (sub_nonneg.mpr (Nat.cast_le.mpr hkp.le))
    linarith)
  obtain ⟨h1_low, h1_eq, _⟩ := hb1 ⟨k - 1, by omega⟩
  have hS₁_low : η * S.singularValue 0 / Msqrt <
      (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R :=
        ℝ) (st (Fin.last T)).perm)).singularValue
        (k - 1) := by
    calc η * S.singularValue 0 / Msqrt
        < S.singularValue (k - 1) / Msqrt := div_lt_div_of_pos_right hgt hMsqrt_pos
      _ ≤ (block11 k hkp.le (st (Fin.last T)).R).singularValue (k - 1) := h1_low
      _ = _ := h1_eq
  have hS₁_pos : 0 <
      (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R :=
        ℝ) (st (Fin.last T)).perm)).singularValue
        (k - 1) :=
    lt_of_le_of_lt (div_nonneg htol_nn hMsqrt_pos.le) hS₁_low
  have hS₁_id :
      SensIdentifiable
        (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ) (st (Fin.last T)).perm)) :=
    (sensIdentifiable_iff_singularValue_last_pos hk1 _).mpr hS₁_pos
  have hS₁_rank :
      (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ) (st (Fin.last T)).perm)).rank = k :=
    (sensIdentifiable_iff_rank_eq _).mp hS₁_id
  obtain ⟨_, _, _, h2_up⟩ := hb2 ⟨0, Nat.sub_pos_of_lt hkp⟩
  have hres_le :
      Matrix.spectralNorm
        (cssResidual
          (colBlockLeft k hkp.le (S * Matrix.permMatrixHom (R := ℝ) (st (Fin.last T)).perm)) S) ≤
        (η * S.singularValue 0) * Msqrt := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm]
    refine h2_up.trans ?_
    simpa only [Nat.add_zero] using mul_le_mul_of_nonneg_right hle hMsqrt_pos.le
  exact ⟨T, st, hQR₀, hnn₀, h11₀, hsteps, hterm, hS₁_id, hS₁_rank, hS₁_low, hres_le⟩

/-- Non-vacuity of `SrrqrStepRel` and `T ≥ 1` termination: on `R = [[1, 2], [0, 1]]` (`k = 1`,
`f = 1`), `¬ IsSrrqrTerminated`, a concrete `SrrqrStepRel` transition exists, and Algorithm 4 from
`s₀ = ⟨1, 1, R⟩` requires `1 ≤ T` swap steps to terminate. -/
theorem srrqrStep_and_trace_nonvacuity :
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i.1 = 0 then (if j.1 = 0 then 1 else 2) else (if j.1 = 1 then 1 else 0)
    let s₀ : QRFactors 2 2 := ⟨1, 1, R⟩
    IsPivotedQR R s₀.Q s₀.R s₀.perm ∧
      IsNonnegDiag s₀.R ∧
      IsUnit (block11 1 (by decide) s₀.R) ∧
      ¬ IsSrrqrTerminated 1 (by decide) 1 s₀.R ∧
      (∃ s₁ : QRFactors 2 2, SrrqrStepRel 1 (by decide) 1 s₀ s₁) ∧
      ∃ (T : ℕ) (st : Fin (T + 1) → QRFactors 2 2),
        1 ≤ T ∧
        st 0 = s₀ ∧
        (∀ t : Fin T, SrrqrStepRel 1 (by decide) 1 (st t.castSucc) (st t.succ)) ∧
        IsSrrqrTerminated 1 (by decide) 1 (st (Fin.last T)).R := by
  intro R s₀
  have hQR₀ : IsPivotedQR R s₀.Q s₀.R s₀.perm :=
    (isPivotedQR_iff).mpr ⟨Matrix.isOrthonormalCols_one,
      fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp [s₀, R] at hji ⊢, by simp [s₀]⟩
  have hnn₀ : IsNonnegDiag s₀.R :=
    (isNonnegDiag_iff).mpr fun i ↦ by fin_cases i <;> simp [s₀, R]
  have h11_eq : block11 1 (by decide) s₀.R = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [s₀, R]
  have h11₀ : IsUnit (block11 1 (by decide) s₀.R) := by rw [h11_eq]; exact isUnit_one
  have hnot : ¬ IsSrrqrTerminated 1 (by decide) 1 s₀.R := by
    intro hterm
    have h00 := (isSrrqrTerminated_iff).mp hterm 0 0
    have hC00 : (((block11 1 (by decide) s₀.R)⁻¹ * block12 1 (by decide) s₀.R) 0 0) = 2 := by
      rw [h11_eq, inv_one, Matrix.one_mul]; simp [s₀, R]
    have hrho_gt : (1 : ℝ) < srrqrRho 1 (by decide) s₀.R 0 0 := by
      rw [srrqrRho_def, hC00]
      calc
        (1 : ℝ) < 2 := by norm_num
        _ = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 ^ 2 + (srrqrColNorm (block22 1 (by decide) s₀.R) 0 *
            srrqrInvRowNorm (block11 1 (by decide) s₀.R) 0) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    linarith
  obtain ⟨s₁, hstep, _⟩ := srrqrStep_exists (by decide) zero_lt_one hQR₀ hnn₀ h11₀ hnot
  obtain ⟨T, st, h0, hsteps, hterm⟩ :=
    exists_srrqr_trace_from (by decide : 1 ≤ 2) (le_refl (1 : ℝ))
      (Fintype.card (Equiv.Perm (Fin 2))) s₀ hQR₀ hnn₀ h11₀ (Finset.card_filter_le _ _)
  have hT_pos : 1 ≤ T := by
    by_contra hlt
    have hT0 : T = 0 := by omega
    subst hT0
    exact hnot (by simpa [h0] using hterm)
  exact ⟨hQR₀, hnn₀, h11₀, hnot, ⟨s₁, hstep⟩, T, st, hT_pos, h0, hsteps, hterm⟩

/-- Non-vacuity of `IsRelNumericalRank` at `1 ≤ k < p ≤ n` and `1 ≤ f`: `S = diag(10, 1)` has
relative numerical rank `1` at `η = 1 / 5`, jointly satisfying all hypotheses of the numerical-rank
corollaries (`t_PCAB1_of_isRelNumericalRank` through `t_srrqr_of_isRelNumericalRank`). -/
theorem isRelNumericalRank_fin_two_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
    IsRelNumericalRank S (1 / 5) 1 ∧
      S.rank = 2 ∧
      SensIdentifiable S ∧
      ∃ (T : ℕ) (st : Fin (T + 1) → QRFactors 2 2),
        IsSrrqrTerminated 1 (by decide) 1 (st (Fin.last T)).R ∧
        let S₁ := colBlockLeft 1 (by decide) (S * Matrix.permMatrixHom (R :=
          ℝ) (st (Fin.last T)).perm)
        SensIdentifiable S₁ ∧ S₁.rank = 1 := by
  intro S
  have hanti : Antitone (![10, 1] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hnn : ∀ i : Fin 2, 0 ≤ (![10, 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hsv0 : S.singularValue 0 = 10 := singularValue_diagonal_of_antitone hnn hanti 0
  have hsv1 : S.singularValue 1 = 1 := singularValue_diagonal_of_antitone hnn hanti 1
  have hrel : IsRelNumericalRank S (1 / 5) 1 := by
    rw [isRelNumericalRank_iff_of_pos (by decide : 1 ≤ 1), hsv0, hsv1]
    constructor <;> norm_num
  have hrank : S.rank = 2 := by
    have hlt := (Matrix.singularValue_pos_iff S 1).mp (by rw [hsv1]; norm_num)
    have hle : S.rank ≤ 2 := by simpa using S.rank_le_width
    omega
  obtain ⟨T, st, _, _, _, _, hterm, hS₁_id, hS₁_rank, _, _⟩ :=
    t_srrqr_of_isRelNumericalRank (by decide : 1 ≤ 1) (by decide : 1 < 2) (le_refl 2)
      hrel (le_refl 1)
  exact ⟨hrel, hrank, (sensIdentifiable_iff_rank_eq S).mpr hrank, T, st, hterm, hS₁_id, hS₁_rank⟩

end TheoremT_srrqr

end Papers.arxiv_2205_04203
