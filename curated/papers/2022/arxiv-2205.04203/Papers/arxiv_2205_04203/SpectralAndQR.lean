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

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import Papers.arxiv_2205_04203.TriangularBounds

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Spectral Theory, Floating-Point Caution, CSS Criteria, and QR Factorizations

Sections 2.1, 3, and Appendix A (`e_inter`) of `arXiv:2205.04203` in `Papers.«arxiv-2205.04203»`:
identifiability, Fisher SVD (`e_fev`, `e_SVDS`), binary64 collapse, CSS (`e_c1`, `e_c2`), `4×4`
non-uniqueness (+ printed `P₄` erratum), numerical rank, thin/pivoted QR (`e_qr`, `e_pqr`,
`r_CH`), block QR (`e_part`, `e_c1b`, repaired `e_c2b` + `2×2` erratum), and `e_inter`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

/-! ### 1. Sensitivity-Identifiability Rank and Singular-Value Characterizations -/

/-- Parameters are sensitivity-identifiable iff `S` has full column rank `p` (Sec. 2.1, 3.2). -/
theorem sensIdentifiable_iff_rank_eq {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) :
    SensIdentifiable S ↔ S.rank = p := by
  rw [sensIdentifiable_iff]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
    Fintype.card_fin] using Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card S

/-- For `1 ≤ p`, parameters are sensitivity-identifiable iff `0 < S.singularValue (p - 1)`. -/
theorem sensIdentifiable_iff_singularValue_last_pos {n p : ℕ} (hp : 1 ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) : SensIdentifiable S ↔ 0 < S.singularValue (p - 1) := by
  rw [sensIdentifiable_iff_rank_eq, Matrix.singularValue_pos_iff]
  have hle : S.rank ≤ p := by simpa only [Fintype.card_fin] using S.rank_le_width
  omega

/-! ### 2. Eigenvalue / Singular-Value Bridge for the Fisher Matrix -/

private theorem sigmaMatrix_transpose_mul_self {n p : ℕ} (hpn : p ≤ n)
    (D : Matrix.FullSVD n p) : D.sigmaMatrixᵀ * D.sigmaMatrix =
      Matrix.diagonal (fun j : Fin p ↦ D.s ⟨j.1, by omega⟩ ^ 2) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_eq_single ⟨i.1, by omega⟩]
  · split_ifs with hij
    · subst hij; simp [Matrix.FullSVD.sigmaMatrix_apply, sq]
    · simp [Matrix.FullSVD.sigmaMatrix_apply, Fin.val_ne_of_ne hij]
  · exact fun t _ ht ↦ by simp [Matrix.FullSVD.sigmaMatrix_apply, Fin.val_ne_of_ne ht]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Spectral factorization `Sᵀ * S = V * diag(s_j^2) * Vᵀ` from a full SVD (`e_fev`, `e_SVDS`). -/
theorem fisher_eq_fullSVD {n p : ℕ} (hpn : p ≤ n) {S : Matrix (Fin n) (Fin p) ℝ}
    {D : Matrix.FullSVD n p} (hD : D.IsFullSVD S) :
    Sᵀ * S = D.V * Matrix.diagonal (fun j : Fin p ↦ D.s ⟨j.1, by omega⟩ ^ 2) * D.Vᵀ := by
  rcases hD with ⟨hU, _, _, _, rfl⟩; rw [Matrix.FullSVD.eval_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.Uᵀ D.U _, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU,
    Matrix.one_mul, ← Matrix.mul_assoc D.sigmaMatrixᵀ, sigmaMatrix_transpose_mul_self hpn D]

/-- Eigenvalue equation `(Sᵀ * S) *ᵥ v_j = s_j^2 • v_j` for each column of `D.V` (`e_fev`). -/
theorem fisher_mulVec_col_V {n p : ℕ} (hpn : p ≤ n) {S : Matrix (Fin n) (Fin p) ℝ}
    {D : Matrix.FullSVD n p} (hD : D.IsFullSVD S) (j : Fin p) :
    (Sᵀ * S) *ᵥ (fun i ↦ D.V i j) = (D.s ⟨j.1, by omega⟩ ^ 2) • (fun i ↦ D.V i j) := by
  have h := hD.toOrderedThinSVD.1.transpose_mul_self_mulVec_col_V ⟨j.1, by omega⟩
  simpa only [Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s, Matrix.submatrix_apply, id_eq,
    Fin.castLE_mk] using h

/-- `Vᵀ *ᵥ e_j = fun t ↦ V j t` (Section 3.2). -/
theorem transpose_mulVec_single {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    Vᵀ *ᵥ Pi.single j (1 : ℝ) = fun t ↦ V j t := by ext t; simp [Matrix.mulVec_single]

/-- Action of `Sᵀ * S` on the `j`-th standard basis vector via `D.V` (Section 3.2). -/
theorem fisher_mulVec_single {n p : ℕ} (hpn : p ≤ n) {S : Matrix (Fin n) (Fin p) ℝ}
    {D : Matrix.FullSVD n p} (hD : D.IsFullSVD S) (j : Fin p) : (Sᵀ * S) *ᵥ Pi.single j 1 =
      (D.V * Matrix.diagonal (fun t : Fin p ↦ D.s ⟨t.1, by omega⟩ ^ 2) * D.Vᵀ) *ᵥ
        Pi.single j (1 : ℝ) := by rw [fisher_eq_fullSVD hpn hD]

/-- Squared singular values of `S` give the eigenvalues of `Sᵀ * S` (eq. `e_SVDS`). -/
theorem fisher_eq_fullSVD_singularValue {n p : ℕ} (hpn : p ≤ n) {S : Matrix (Fin n) (Fin p) ℝ}
    {D : Matrix.FullSVD n p} (hD : D.IsFullSVD S) :
    Sᵀ * S = D.V * Matrix.diagonal (fun j : Fin p ↦ S.singularValue j.1 ^ 2) * D.Vᵀ := by
  rw [fisher_eq_fullSVD hpn hD]; congr 2; ext j j'
  by_cases hj : j = j' <;> simp [hj, Matrix.singularValue_def, hD.singularValues_eq]

/-! ### 3. Double-Precision Fisher Rank-Collapse Caution -/

/-- Golub–Van Loan rank-loss sensitivity matrix `[[1, 1], [10⁻⁹, 0], [0, 10⁻⁹]]`. -/
noncomputable def doublePrecRankLossMatrix : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 then 1
  else if (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) then (10 : ℝ) ^ (-9 : ℤ) else 0
/-- Definitional unfolding of `doublePrecRankLossMatrix`. -/
theorem doublePrecRankLossMatrix_def : doublePrecRankLossMatrix = Matrix.of fun i j ↦
    if i.1 = 0 then 1
    else if (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) then (10 : ℝ) ^ (-9 : ℤ) else 0 := by rfl
/-- Entrywise evaluation of `doublePrecRankLossMatrix`. -/
@[simp, grind =] theorem doublePrecRankLossMatrix_apply (i : Fin 3) (j : Fin 2) :
    doublePrecRankLossMatrix i j = if i.1 = 0 then 1
      else if (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) then (10 : ℝ) ^ (-9 : ℤ) else 0 := by rfl

/-- `doublePrecRankLossMatrix` has full column rank `2` (Section 3.2 Caution). -/
theorem doublePrecRankLossMatrix_rank : doublePrecRankLossMatrix.rank = 2 := by
  have hinj : Function.Injective doublePrecRankLossMatrix.mulVecLin := fun x y hxy ↦ by
    have h1 := congrFun hxy 1; have h2 := congrFun hxy 2
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      doublePrecRankLossMatrix_apply] at h1 h2
    norm_num at h1 h2; ext i; fin_cases i <;> assumption
  simpa [Matrix.rank] using LinearMap.finrank_range_of_inj hinj

/-- `doublePrecRankLossMatrix` is sensitivity-identifiable (Section 3.2 Caution). -/
theorem sensIdentifiable_doublePrecRankLossMatrix : SensIdentifiable doublePrecRankLossMatrix :=
  (sensIdentifiable_iff_rank_eq doublePrecRankLossMatrix).mpr doublePrecRankLossMatrix_rank

/-- Entrywise IEEE-754 binary64 (`p = 53`) rounded Fisher matrix `fl(Sᵀ * S)`. -/
noncomputable def doublePrecRoundedFisher : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  FloatingPoint.rnBinade 53 ((doublePrecRankLossMatrixᵀ * doublePrecRankLossMatrix) i j)
/-- Definitional unfolding of `doublePrecRoundedFisher`. -/
theorem doublePrecRoundedFisher_def : doublePrecRoundedFisher = Matrix.of fun i j ↦
    FloatingPoint.rnBinade 53 ((doublePrecRankLossMatrixᵀ * doublePrecRankLossMatrix) i j) := by
  rfl
/-- Entrywise evaluation of `doublePrecRoundedFisher`. -/
@[simp, grind =] theorem doublePrecRoundedFisher_apply (i j : Fin 2) :
    doublePrecRoundedFisher i j = FloatingPoint.rnBinade 53
      ((doublePrecRankLossMatrixᵀ * doublePrecRankLossMatrix) i j) := by rfl

/-- In IEEE-754 binary64 arithmetic, `fl(Sᵀ * S)` collapses to the all-ones `2×2` matrix. -/
theorem doublePrecRoundedFisher_eq_ones : doublePrecRoundedFisher = Matrix.of fun _ _ ↦ 1 := by
  have h1 : FloatingPoint.rnBinade 53 1 = 1 := FloatingPoint.rnBinade_one (by norm_num)
  have hdiag : FloatingPoint.rnBinade 53 (1 + ((10 : ℝ) ^ 9)⁻¹ * ((10 : ℝ) ^ 9)⁻¹) = 1 :=
    le_antisymm ((FloatingPoint.rnBinade_mono (by norm_num) (by norm_num)).trans_eq
      FloatingPoint.rnBinade_binary64_one_add_ten_pow_neg_sixteen)
      (h1.symm.trans_le (FloatingPoint.rnBinade_mono (by norm_num) (by norm_num)))
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [doublePrecRoundedFisher_apply, Matrix.mul_apply, Fin.sum_univ_three, hdiag, h1]

/-- The double-precision rounded Fisher matrix has determinant `0`. -/
theorem doublePrecRoundedFisher_det : doublePrecRoundedFisher.det = 0 := by
  rw [doublePrecRoundedFisher_eq_ones, Matrix.det_fin_two]; norm_num

/-- The double-precision rounded Fisher matrix is singular. -/
theorem not_isUnit_doublePrecRoundedFisher : ¬ IsUnit doublePrecRoundedFisher := by
  rw [Matrix.isUnit_iff_isUnit_det, doublePrecRoundedFisher_det]; simp

/-- The double-precision rounded Fisher matrix loses rank from `2` down to `1`. -/
theorem doublePrecRoundedFisher_rank : doublePrecRoundedFisher.rank = 1 := by
  let u : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  refine le_antisymm ?_ (Nat.pos_of_ne_zero fun h0 ↦ ?_)
  · rw [show doublePrecRoundedFisher = u * uᵀ from by
      ext i j; rw [doublePrecRoundedFisher_eq_ones]; simp [u, Matrix.mul_apply]]
    exact (Matrix.rank_mul_le_left u uᵀ).trans (by simpa using u.rank_le_width)
  · have hm : doublePrecRoundedFisher *ᵥ (fun _ ↦ 1) ∈
        LinearMap.range doublePrecRoundedFisher.mulVecLin := ⟨fun _ ↦ 1, rfl⟩
    rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at hm
    simpa [doublePrecRoundedFisher_eq_ones, Matrix.mulVec, dotProduct] using congrFun hm 0

/-! ### 4. Column Subset Selection Criteria (`e_c1` and `e_c2`) -/

private theorem col_include_right_isOrthonormalCols {p k : ℕ} (hk : k ≤ p) :
    (Matrix.of fun (i : Fin p) (a : Fin (p - k)) ↦
      if i.1 = k + a.1 then (1 : ℝ) else 0).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.one_apply]; rw [Finset.sum_eq_single ⟨k + a.1, by omega⟩]
  · by_cases hab : a = b <;> simp [hab, Fin.val_ne_of_ne]
  · exact fun x _ hx ↦ by simp [show x.1 ≠ k + a.1 from fun h ↦ hx (Fin.ext h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- First CSS criterion (`e_c1`): `σ_j((S * P)₁) ≤ σ_j(S)` (Section 3.3, eq. `e_c1`). -/
theorem singularValue_colBlockLeft_perm_le {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) (j : ℕ) :
    (colBlockLeft k hk (S * Matrix.permMatrixHom π)).singularValue j ≤ S.singularValue j :=
  (singularValue_colBlockLeft_le k hk (S * Matrix.permMatrixHom π) j).trans_eq
    (singularValue_mul_permMatrixHom S π j)

/-- The CSS residual on `S₁` itself vanishes (`(I - S₁ S₁†) S₁ = 0`, Section 3.3). -/
theorem cssResidual_self_eq_zero {n k : ℕ} (S₁ : Matrix (Fin n) (Fin k) ℝ) :
    cssResidual S₁ S₁ = 0 := by
  rw [cssResidual_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]

/-- CSS residual on `S * P = [S₁ S₂]` vanishes on `S₁` and equals `cssResidual S₁ S₂` on `S₂`. -/
theorem cssResidual_perm_mul {n p : ℕ} (k : ℕ) (hk : k ≤ p) (S : Matrix (Fin n) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    let P := Matrix.permMatrixHom (R := ℝ) π
    let S₁ := colBlockLeft k hk (S * P); let S₂ := colBlockRight k hk (S * P)
    colBlockLeft k hk (cssResidual S₁ (S * P)) = 0 ∧
      colBlockRight k hk (cssResidual S₁ (S * P)) = cssResidual S₁ S₂ := by
  intro P S₁ S₂; constructor
  · rw [← cssResidual_self_eq_zero S₁]; ext i j
    simp only [cssResidual_def, colBlockLeft_apply, Matrix.mul_apply, S₁, P]
  · ext i j; simp only [cssResidual_def, colBlockRight_apply, Matrix.mul_apply, S₂, P]

/-- Exact singular-value invariance `σ_j((I - S₁ S₁†) S) = σ_j((I - S₁ S₁†) S₂)` (`e_c2`). -/
theorem singularValue_cssResidual_eq_colBlockRight {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) (j : ℕ) :
    let P := Matrix.permMatrixHom (R := ℝ) π
    let S₁ := colBlockLeft k hk (S * P); let S₂ := colBlockRight k hk (S * P)
    (cssResidual S₁ S).singularValue j = (cssResidual S₁ S₂).singularValue j := by
  intro P S₁ S₂
  let E : Matrix (Fin p) (Fin (p - k)) ℝ := Matrix.of fun i a ↦ if i.1 = k + a.1 then 1 else 0
  have ⟨hL, hR⟩ := cssResidual_perm_mul k hk S π
  have hfac : cssResidual S₁ (S * P) = cssResidual S₁ S₂ * Eᵀ := by
    ext i l; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, E, mul_boole]
    by_cases hl : l.1 < k
    · have h0 := congrFun (congrFun hL i) ⟨l.1, hl⟩
      simp only [colBlockLeft_apply, Matrix.zero_apply] at h0
      rw [show cssResidual S₁ (S * P) i l = 0 from h0, Finset.sum_eq_zero fun a _ ↦
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega)]
    · have h1 := congrFun (congrFun hR i) ⟨l.1 - k, by omega⟩
      simp only [colBlockRight_apply, show (⟨k + (l.1 - k), by omega⟩ : Fin p) = l from
        Fin.ext (by dsimp; omega)] at h1
      rw [h1]; simp only [show ∀ a : Fin (p - k), l.1 = k + a.1 ↔ a = ⟨l.1 - k, by omega⟩ from
          fun a ↦ by rw [Fin.ext_iff]; dsimp; omega,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  rw [← singularValue_mul_permMatrixHom (cssResidual S₁ S) π j, show cssResidual S₁ S * P =
      cssResidual S₁ (S * P) by simp only [cssResidual_def, Matrix.mul_assoc],
    hfac, (col_include_right_isOrthonormalCols hk).singularValue_mul_transpose_right]

/-- Equality of CSS residual spectral norms `‖(I - S₁ S₁†) S‖₂ = ‖(I - S₁ S₁†) S₂‖₂` (`e_c2`). -/
theorem spectralNorm_cssResidual_eq_colBlockRight {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) :
    let P := Matrix.permMatrixHom (R := ℝ) π
    let S₁ := colBlockLeft k hk (S * P); let S₂ := colBlockRight k hk (S * P)
    Matrix.spectralNorm (cssResidual S₁ S) = Matrix.spectralNorm (cssResidual S₁ S₂) := by
  intro P S₁ S₂; simp only [← Matrix.singularValue_zero_eq_spectralNorm]
  exact singularValue_cssResidual_eq_colBlockRight k hk S π 0

/-- Second CSS criterion (`e_c2`): `σ_k(S) ≤ ‖(I - S₁ S₁†) S‖₂` (Section 3.3, eq. `e_c2`). -/
theorem singularValue_le_spectralNorm_cssResidual {n p k : ℕ}
    (S₁ : Matrix (Fin n) (Fin k) ℝ) (S : Matrix (Fin n) (Fin p) ℝ) :
    S.singularValue k ≤ Matrix.spectralNorm (cssResidual S₁ S) := by
  let P₁ := S₁ * S₁.pinv * S
  let f (A : Matrix (Fin n) (Fin p) ℝ) := A.toEuclideanLin.toContinuousLinearMap
  have hrank : P₁.rank ≤ k := (Matrix.rank_mul_le_left _ S).trans
    ((Matrix.rank_mul_le_left S₁ _).trans (by simpa using S₁.rank_le_width))
  have hadd : f (P₁ + cssResidual S₁ S) = f P₁ + f (cssResidual S₁ S) := by
    ext x i; simp [f, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h := NNReal.coe_le_coe.mpr
    (ContinuousLinearMap.singularValue_add_index_le (f P₁) (f (cssResidual S₁ S)) k 0)
  simp only [← hadd, show P₁ + cssResidual S₁ S = S by
    rw [cssResidual_def, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul], Nat.add_zero,
    NNReal.coe_add, f, ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at h
  change S.singularValue k ≤ P₁.singularValue k + (cssResidual S₁ S).singularValue 0 at h
  rwa [Matrix.singularValue_eq_zero_of_rank_le hrank, zero_add,
    Matrix.singularValue_zero_eq_spectralNorm] at h

/-- Corollary of `e_c2` for `S * P = [S₁ S₂]`: `σ_k(S) ≤ ‖(I - S₁ S₁†) S₂‖₂`. -/
theorem singularValue_le_spectralNorm_cssResidual_colBlockRight {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) :
    let P := Matrix.permMatrixHom (R := ℝ) π
    let S₁ := colBlockLeft k hk (S * P); let S₂ := colBlockRight k hk (S * P)
    S.singularValue k ≤ Matrix.spectralNorm (cssResidual S₁ S₂) := by
  intro P S₁ S₂; rw [← spectralNorm_cssResidual_eq_colBlockRight k hk S π]
  exact singularValue_le_spectralNorm_cssResidual S₁ S

/-! ### 5. Non-Uniqueness Caution (`4×4` Example and Printed `P₄` Erratum) -/

/-- The `4×4` rank-2 sensitivity matrix from the CSS non-uniqueness caution (Sec. 3.3). -/
def nonUniqMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.1 < 2 ∧ j.1 % 2 = i.1 then 1 else 0
/-- Definitional unfolding of `nonUniqMatrix`. -/
theorem nonUniqMatrix_def : nonUniqMatrix =
    Matrix.of fun i j : Fin 4 ↦ if i.1 < 2 ∧ j.1 % 2 = i.1 then (1 : ℝ) else 0 := by rfl
/-- Entrywise evaluation of `nonUniqMatrix`. -/
@[simp, grind =] theorem nonUniqMatrix_apply (i j : Fin 4) :
    nonUniqMatrix i j = if i.1 < 2 ∧ j.1 % 2 = i.1 then 1 else 0 := by rfl

private noncomputable def nonUniqThinSVD : Matrix.CompactSVD 4 4 (min 4 4) :=
  let r : ℝ := (Real.sqrt 2)⁻¹
  { U := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    s := fun j ↦ if j.1 < 2 then Real.sqrt 2 else 0
    V := Matrix.of fun i j ↦
      if (j.1 = 0 ∧ (i.1 = 0 ∨ i.1 = 2)) ∨ (j.1 = 1 ∧ (i.1 = 1 ∨ i.1 = 3)) ∨
         (j.1 = 2 ∧ i.1 = 0) ∨ (j.1 = 3 ∧ i.1 = 1) then r
      else if (j.1 = 2 ∧ i.1 = 2) ∨ (j.1 = 3 ∧ i.1 = 3) then -r else 0 }

private theorem nonUniqThinSVD_isOrderedThinSVD :
    nonUniqThinSVD.IsOrderedThinSVD nonUniqMatrix := by
  have hr2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num), one_div]
  have heval (f : Fin (min 4 4) → ℝ) :
      (∑ x, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ :=
    Fin.sum_univ_four (fun x : Fin 4 ↦ f x)
  refine ⟨⟨?_, ?_, fun i ↦ by fin_cases i <;> simp [nonUniqThinSVD], ?_⟩, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [nonUniqThinSVD, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a <;> fin_cases b <;>
      simp only [nonUniqThinSVD, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_four] <;> norm_num <;> linarith [hr2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.CompactSVD.eval_apply, heval, nonUniqThinSVD, nonUniqMatrix_apply]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp only [nonUniqThinSVD] <;>
      first | rfl | positivity | exact absurd hab (by decide)

/-- `nonUniqMatrix` has rank `2` (Section 3.3 Caution). -/
theorem nonUniqMatrix_rank : nonUniqMatrix.rank = 2 := by
  rw [← nonUniqThinSVD_isOrderedThinSVD.card_pos_eq_rank,
    show (Finset.univ.filter fun i : Fin (min 4 4) ↦ 0 < nonUniqThinSVD.s i) =
      ({0, 1} : Finset (Fin 4)) from by ext i; fin_cases i <;> simp [nonUniqThinSVD]]; decide

private theorem nonUniqMatrix_sv (j : Fin 4) :
    nonUniqMatrix.singularValue j.1 = nonUniqThinSVD.s ⟨j.1, j.2⟩ := by
  rw [Matrix.singularValue_def, ← nonUniqThinSVD_isOrderedThinSVD.singularValues_eq ⟨j.1, j.2⟩]
/-- The leading singular value of `nonUniqMatrix` is `√2` (Section 3.3 Caution). -/
theorem nonUniqMatrix_singularValue_zero : nonUniqMatrix.singularValue 0 = Real.sqrt 2 := by
  simpa [nonUniqThinSVD] using nonUniqMatrix_sv 0
/-- The second singular value of `nonUniqMatrix` is `√2` (Section 3.3 Caution). -/
theorem nonUniqMatrix_singularValue_one : nonUniqMatrix.singularValue 1 = Real.sqrt 2 := by
  simpa [nonUniqThinSVD] using nonUniqMatrix_sv 1
/-- The third singular value of `nonUniqMatrix` is `0` (Section 3.3 Caution). -/
theorem nonUniqMatrix_singularValue_two : nonUniqMatrix.singularValue 2 = 0 := by
  simpa [nonUniqThinSVD] using nonUniqMatrix_sv 2
/-- The fourth singular value of `nonUniqMatrix` is `0` (Section 3.3 Caution). -/
theorem nonUniqMatrix_singularValue_three : nonUniqMatrix.singularValue 3 = 0 := by
  simpa [nonUniqThinSVD] using nonUniqMatrix_sv 3

/-- First CSS permutation (identity) from the `4×4` non-uniqueness caution. -/
def nonUniqPerm1 : Equiv.Perm (Fin 4) := 1
/-- Second CSS permutation (`(0 2)(1 3)`) from the `4×4` non-uniqueness caution. -/
def nonUniqPerm2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
/-- Third CSS permutation (`(1 3 2)`) from the `4×4` non-uniqueness caution. -/
def nonUniqPerm3 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
/-- Repaired fourth CSS permutation (`(0 2)`, selecting columns `(2, 1)`). -/
def nonUniqPerm4 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
/-- Literally printed fourth permutation matrix from Section 3.3 Caution (`(0 1 2)`). -/
def nonUniqPerm4Printed : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
/-- Definitional unfolding of `nonUniqPerm1`. -/
theorem nonUniqPerm1_def : nonUniqPerm1 = (1 : Equiv.Perm (Fin 4)) := by rfl
/-- Definitional unfolding of `nonUniqPerm2`. -/
theorem nonUniqPerm2_def : nonUniqPerm2 = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by rfl
/-- Definitional unfolding of `nonUniqPerm3`. -/
theorem nonUniqPerm3_def : nonUniqPerm3 = Equiv.swap (1 : Fin 4) 3 * Equiv.swap 2 3 := by rfl
/-- Definitional unfolding of `nonUniqPerm4`. -/
theorem nonUniqPerm4_def : nonUniqPerm4 = Equiv.swap (0 : Fin 4) 2 := by rfl
/-- Definitional unfolding of `nonUniqPerm4Printed`. -/
theorem nonUniqPerm4Printed_def : nonUniqPerm4Printed = Equiv.swap 0 1 * Equiv.swap 1 2 := by rfl

/-- The four CSS permutations `nonUniqPerm1..nonUniqPerm4` are pairwise distinct. -/
theorem nonUniqPerms_pairwise_ne :
    nonUniqPerm1 ≠ nonUniqPerm2 ∧ nonUniqPerm1 ≠ nonUniqPerm3 ∧ nonUniqPerm1 ≠ nonUniqPerm4 ∧
      nonUniqPerm2 ≠ nonUniqPerm3 ∧ nonUniqPerm2 ≠ nonUniqPerm4 ∧
      nonUniqPerm3 ≠ nonUniqPerm4 := by
  rw [nonUniqPerm1_def, nonUniqPerm2_def, nonUniqPerm3_def, nonUniqPerm4_def]; decide

/-- All four permutations yield `[[1, 0], [0, 1], [0, 0], [0, 0]]` as leading `4×2` block. -/
theorem colBlockLeft_nonUniqMatrix_eq :
    let t : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    colBlockLeft 2 (by decide) (nonUniqMatrix * Matrix.permMatrixHom nonUniqPerm1) = t ∧
    colBlockLeft 2 (by decide) (nonUniqMatrix * Matrix.permMatrixHom nonUniqPerm2) = t ∧
    colBlockLeft 2 (by decide) (nonUniqMatrix * Matrix.permMatrixHom nonUniqPerm3) = t ∧
    colBlockLeft 2 (by decide) (nonUniqMatrix * Matrix.permMatrixHom nonUniqPerm4) = t := by
  have hp : (nonUniqPerm2 0 = 2 ∧ nonUniqPerm2 1 = 3) ∧ (nonUniqPerm3 0 = 0 ∧ nonUniqPerm3 1 = 3)
      ∧ (nonUniqPerm4 0 = 2 ∧ nonUniqPerm4 1 = 1) := by
    rw [nonUniqPerm2_def, nonUniqPerm3_def, nonUniqPerm4_def]; decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; rw [colBlockLeft_apply, mul_permMatrixHom, Matrix.submatrix_apply, id_eq]
     fin_cases i <;> fin_cases j <;> simp [nonUniqPerm1_def, hp])

private theorem isMoorePenroseInverse_transpose_of_isOrthonormalCols {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsOrthonormalCols) :
    Matrix.IsMoorePenroseInverse A Aᵀ := by
  have hAtA := Matrix.isOrthonormalCols_iff.mp hA
  exact (Matrix.isMoorePenroseInverse_iff).mpr
    ⟨by rw [Matrix.mul_assoc, hAtA, Matrix.mul_one], by rw [hAtA, Matrix.one_mul],
      Matrix.isHermitian_mul_conjTranspose_self A, hAtA.symm ▸ Matrix.isHermitian_one⟩

/-- When `S₁ = [[1, 0], [0, 1], [0, 0], [0, 0]]`, `‖(I - S₁ S₁†) nonUniqMatrix‖₂ = 0`. -/
theorem spectralNorm_cssResidual_nonUniqMatrix_eq_zero :
    let S₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    Matrix.spectralNorm (cssResidual S₁ nonUniqMatrix) = 0 := by
  intro S₁
  have hS₁ : S₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [S₁, Matrix.mul_apply, Fin.sum_univ_four]
  rw [show cssResidual S₁ nonUniqMatrix = 0 from by
    rw [cssResidual_def, (isMoorePenroseInverse_transpose_of_isOrthonormalCols hS₁).eq_pinv.symm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Fin.sum_univ_four, Fin.sum_univ_two], Matrix.spectralNorm_zero]

/-- Erratum witness: printed `P₄` swaps cols 0–1, differing from `P₁` on leading `4×2` block. -/
theorem erratum_sec3_nonUniq_perm4 :
    colBlockLeft 2 (by decide) (nonUniqMatrix * Matrix.permMatrixHom nonUniqPerm4Printed) ≠
      colBlockLeft 2 (by decide) (nonUniqMatrix * Matrix.permMatrixHom nonUniqPerm1) := by
  intro h; have hp4 : nonUniqPerm4Printed 0 = 1 := by rw [nonUniqPerm4Printed_def]; decide
  have h00 := congrFun (congrFun h 0) 0
  rw [colBlockLeft_apply, colBlockLeft_apply, mul_permMatrixHom, mul_permMatrixHom] at h00
  simp [hp4, nonUniqPerm1_def] at h00

/-! ### 6. Absolute and Relative Numerical Rank -/

/-- `S` has absolute numerical rank `k` at `η`: `0 ≤ η` and `S.numericalRank η = k` (Sec. 3.4). -/
public abbrev IsAbsNumericalRank {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (η : ℝ) (k : ℕ) : Prop :=
  0 ≤ η ∧ S.numericalRank η = k
/-- Definitional unfolding of `IsAbsNumericalRank`. -/
theorem isAbsNumericalRank_def {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (η : ℝ) (k : ℕ) :
    IsAbsNumericalRank S η k ↔ 0 ≤ η ∧ S.numericalRank η = k := Iff.rfl
/-- Singular-value characterization of `IsAbsNumericalRank` (Section 3.4). -/
theorem isAbsNumericalRank_iff {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ} {k : ℕ} :
    IsAbsNumericalRank S η k ↔
      (∀ j : ℕ, j < k → η < S.singularValue j) ∧ S.singularValue k ≤ η := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hη, rfl⟩
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [Matrix.singularValue_def]
      exact (Matrix.lt_numericalRank_iff S hη j).mp hj
    · rw [Matrix.singularValue_def]
      exact (Matrix.numericalRank_le_iff S hη (S.numericalRank η)).mp le_rfl
  · rintro ⟨hgt, hle⟩
    have hη : 0 ≤ η := (S.singularValue_nonneg k).trans hle
    refine ⟨hη, le_antisymm ?_ ?_⟩
    · exact (Matrix.numericalRank_le_iff S hη k).mpr (Matrix.singularValue_def S k ▸ hle)
    · by_cases hk : k = 0
      · simp [hk]
      · have hlt : η < (Matrix.toEuclideanLin S).singularValues (k - 1) := by
          rw [← Matrix.singularValue_def]
          exact hgt (k - 1) (by omega)
        have hlt' : k - 1 < S.numericalRank η :=
          (Matrix.lt_numericalRank_iff S hη (k - 1)).mpr hlt
        omega

/-- For `1 ≤ k`, absolute numerical rank `k` simplifies to `η < σ_{k-1}(S) ∧ σ_k(S) ≤ η`. -/
theorem isAbsNumericalRank_iff_of_pos {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ}
    {k : ℕ} (hk : 1 ≤ k) :
    IsAbsNumericalRank S η k ↔ η < S.singularValue (k - 1) ∧ S.singularValue k ≤ η := by
  rw [isAbsNumericalRank_iff]
  exact ⟨fun h ↦ ⟨h.1 (k - 1) (by omega), h.2⟩,
    fun ⟨hgt, hle⟩ ↦ ⟨fun j hj ↦ lt_of_lt_of_le hgt (S.singularValue_antitone (by omega)), hle⟩⟩

/-- The absolute numerical rank at a fixed tolerance `η` is unique. -/
theorem IsAbsNumericalRank.unique {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ}
    {k₁ k₂ : ℕ} (h₁ : IsAbsNumericalRank S η k₁) (h₂ : IsAbsNumericalRank S η k₂) : k₁ = k₂ :=
  h₁.2.symm.trans h₂.2

/-- At tolerance `η = 0`, absolute numerical rank coincides with exact matrix rank. -/
theorem isAbsNumericalRank_zero_eq_rank {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    IsAbsNumericalRank S 0 k ↔ k = S.rank := by
  rw [isAbsNumericalRank_iff]; refine ⟨fun ⟨hgt, hle⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸
    ⟨fun _ hj ↦ S.singularValue_pos_of_lt_rank hj,
      (S.singularValue_eq_zero_of_rank_le le_rfl).le⟩⟩
  have hr := (S.singularValue_eq_zero_iff k).mp (le_antisymm hle (S.singularValue_nonneg k))
  have hp := hgt S.rank (lt_of_le_of_ne hr (Ne.symm hne))
  rw [S.singularValue_eq_zero_of_rank_le le_rfl] at hp; exact lt_irrefl 0 hp

/-- For every `η ≥ 0`, `S` has a unique absolute numerical rank `k ≤ S.rank`. -/
theorem exists_isAbsNumericalRank {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) {η : ℝ}
    (hη : 0 ≤ η) : ∃ k ≤ S.rank, IsAbsNumericalRank S η k := by
  classical
  have hr : S.singularValue S.rank ≤ η := (S.singularValue_eq_zero_of_rank_le le_rfl).trans_le hη
  have hex : ∃ k, S.singularValue k ≤ η := ⟨S.rank, hr⟩
  exact ⟨Nat.find hex, Nat.find_le hr, (isAbsNumericalRank_iff).mpr
    ⟨fun _ hj ↦ lt_of_not_ge (Nat.find_min hex hj), Nat.find_spec hex⟩⟩

/-- `S` has relative numerical rank `k` at `η`: `IsAbsNumericalRank S (η * ‖S‖₂) k` (Sec. 3.4). -/
public abbrev IsRelNumericalRank {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (η : ℝ) (k : ℕ) : Prop :=
  IsAbsNumericalRank S (η * Matrix.spectralNorm S) k
/-- Definitional unfolding of `IsRelNumericalRank`. -/
theorem isRelNumericalRank_def {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (η : ℝ) (k : ℕ) :
    IsRelNumericalRank S η k ↔ IsAbsNumericalRank S (η * Matrix.spectralNorm S) k := Iff.rfl
/-- Singular-value characterization of `IsRelNumericalRank` (Section 3.4). -/
theorem isRelNumericalRank_iff {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ} {k : ℕ} :
    IsRelNumericalRank S η k ↔
      (∀ j : ℕ, j < k → η * S.singularValue 0 < S.singularValue j) ∧
        S.singularValue k ≤ η * S.singularValue 0 := by
  rw [isRelNumericalRank_def, Matrix.singularValue_zero_eq_spectralNorm, isAbsNumericalRank_iff]
/-- Relative numerical rank reduces to absolute numerical rank at tolerance `η * σ₀(S)`. -/
theorem isRelNumericalRank_iff_isAbsNumericalRank {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ)
    (η : ℝ) (k : ℕ) :
    IsRelNumericalRank S η k ↔ IsAbsNumericalRank S (η * S.singularValue 0) k := by
  rw [isRelNumericalRank_def, Matrix.singularValue_zero_eq_spectralNorm]

/-- For `1 ≤ k`, relative numerical rank `k` is `η * σ₀(S) < σ_{k-1}(S) ∧ σ_k(S) ≤ η * σ₀(S)`. -/
theorem isRelNumericalRank_iff_of_pos {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ}
    {k : ℕ} (hk : 1 ≤ k) : IsRelNumericalRank S η k ↔
      η * S.singularValue 0 < S.singularValue (k - 1) ∧
        S.singularValue k ≤ η * S.singularValue 0 :=
  (isRelNumericalRank_iff_isAbsNumericalRank S η k).trans (isAbsNumericalRank_iff_of_pos hk)

/-- The relative numerical rank at a fixed tolerance `η` is unique. -/
theorem IsRelNumericalRank.unique {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {η : ℝ}
    {k₁ k₂ : ℕ} (h₁ : IsRelNumericalRank S η k₁) (h₂ : IsRelNumericalRank S η k₂) : k₁ = k₂ :=
  IsAbsNumericalRank.unique h₁ h₂

/-! ### 7. Thin QR, Pivoted QR, and the Chan–Hansen SVD Remark (`e_qr`, `e_pqr`, `r_CH`) -/

section ThinAndPivotedQR
variable {n p : ℕ} {S Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}

/-- Under thin QR `S = Q * R`, the Fisher matrix satisfies `Sᵀ * S = Rᵀ * R` (eq. `e_qr`). -/
theorem fisher_eq_of_isThinQR (hQR : IsThinQR S Q R) : Sᵀ * S = Rᵀ * R := by
  rcases (isThinQR_iff).mp hQR with ⟨hQ, _, rfl⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R,
    Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul]

/-- Under thin QR `S = Q * R`, `S` and `R` have identical singular values (eq. `e_qr`). -/
theorem singularValue_eq_of_isThinQR (hQR : IsThinQR S Q R) (j : ℕ) :
    S.singularValue j = R.singularValue j := by
  rcases (isThinQR_iff).mp hQR with ⟨hQ, _, rfl⟩; exact hQ.singularValue_mul_left R j

/-- Under thin QR `S = Q * R`, full column rank `S.rank = p` implies `R` is invertible. -/
theorem isUnit_of_isThinQR_of_rank_eq (hQR : IsThinQR S Q R) (hrank : S.rank = p) : IsUnit R := by
  have hF : IsUnit (Rᵀ * R) := fisher_eq_of_isThinQR hQR ▸
    (sensIdentifiable_iff).mp ((sensIdentifiable_iff_rank_eq S).mpr hrank)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hF
  exact (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_of_mul_isUnit_right hF)

variable {π : Equiv.Perm (Fin p)}

/-- Under pivoted QR `S * P = Q * R`, `Sᵀ * S = P * (Rᵀ * R) * Pᵀ` (eq. `e_pqr`). -/
theorem fisher_eq_of_isPivotedQR (hQR : IsPivotedQR S Q R π) :
    Sᵀ * S = Matrix.permMatrixHom π * (Rᵀ * R) * (Matrix.permMatrixHom π)ᵀ := by
  rcases (isPivotedQR_iff).mp hQR with ⟨hQ, _, hSP⟩; let P := Matrix.permMatrixHom (R := ℝ) π
  rw [show S = Q * R * Pᵀ by rw [← hSP, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff
    (Fin p) ℝ).mp (permMatrixHom_mem_orthogonalGroup π), Matrix.mul_one]]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul]

/-- Under pivoted QR `S * P = Q * R`, `S` and `R` have identical singular values (eq. `e_pqr`). -/
theorem singularValue_eq_of_isPivotedQR (hQR : IsPivotedQR S Q R π) (j : ℕ) :
    S.singularValue j = R.singularValue j := by
  rcases (isPivotedQR_iff).mp hQR with ⟨hQ, _, hSP⟩
  rw [← singularValue_mul_permMatrixHom S π j, hSP, hQ.singularValue_mul_left R j]

/-- Eigenvector transfer under pivoted QR (`e_pqr`): `(Rᵀ * R) *ᵥ v = μ • v` for `P *ᵥ v`. -/
theorem fisher_mulVec_of_isPivotedQR (hQR : IsPivotedQR S Q R π) {v : Fin p → ℝ} {μ : ℝ}
    (hv : (Rᵀ * R) *ᵥ v = μ • v) : (Sᵀ * S) *ᵥ (Matrix.permMatrixHom (R := ℝ) π *ᵥ v) =
      μ • (Matrix.permMatrixHom (R := ℝ) π *ᵥ v) := by
  let P := Matrix.permMatrixHom (R := ℝ) π
  have hPtP : Pᵀ * P = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp (permMatrixHom_mem_orthogonalGroup π)
  rw [fisher_eq_of_isPivotedQR hQR, ← Matrix.mulVec_mulVec (P *ᵥ v) (P * (Rᵀ * R)) Pᵀ,
    Matrix.mulVec_mulVec v Pᵀ P, hPtP, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec v P (Rᵀ * R), hv, Matrix.mulVec_smul]

/-- Chan–Hansen (`r_CH`): pivoted QR `S * P = Q * R` and SVD of `R` give thin SVD of `S * P`. -/
theorem chanHansen_svd_of_pivotedQR (hQR : IsPivotedQR S Q R π) {D : Matrix.FullSVD p p}
    (hD : D.IsFullSVD R) :
    (Q * D.U).IsOrthonormalCols ∧
      S * Matrix.permMatrixHom π = (Q * D.U) * D.sigmaMatrix * D.Vᵀ ∧
      ∀ (j : ℕ) (hj : j < p), D.s ⟨j, by omega⟩ = S.singularValue j := by
  rcases (isPivotedQR_iff).mp hQR with ⟨hQ, _, hSP⟩
  refine ⟨hQ.mul ((isOrthonormalCols_iff_mem_orthogonalGroup D.U).mpr hD.1),
    by rw [hSP, hD.2.2.2.2, Matrix.FullSVD.eval_def]; simp only [Matrix.mul_assoc], fun j hj ↦ by
      rw [hD.singularValues_eq ⟨j, by omega⟩, ← Matrix.singularValue_def,
        ← singularValue_eq_of_isPivotedQR hQR]⟩

end ThinAndPivotedQR

/-! ### 8. Block Pivoted QR, Repaired `e_c2b`, Erratum Witness, and Interlacing (`e_inter`) -/

section BlockPivotedQR
variable {n p : ℕ} (k : ℕ) (hk : k ≤ p) {S Q : Matrix (Fin n) (Fin p) ℝ}
  {R : Matrix (Fin p) (Fin p) ℝ} {π : Equiv.Perm (Fin p)}

/-- First column-block identity of partitioned pivoted QR (`e_part`): `S₁ = Q₁ * R₁₁`. -/
theorem colBlockLeft_of_isPivotedQR (hQR : IsPivotedQR S Q R π) :
    colBlockLeft k hk (S * Matrix.permMatrixHom π) = colBlockLeft k hk Q * block11 k hk R := by
  rcases (isPivotedQR_iff).mp hQR with ⟨_, hR, hSP⟩; rw [hSP]
  exact colBlockLeft_mul_of_block21_eq_zero k hk Q (block21_eq_zero_of_isUpperTriangular k hk hR)

/-- Second column-block identity (`e_part`): `S₂ = Q₁ * R₁₂ + Q₂ * R₂₂`. -/
theorem colBlockRight_of_isPivotedQR (hQR : IsPivotedQR S Q R π) :
    colBlockRight k hk (S * Matrix.permMatrixHom π) =
      colBlockLeft k hk Q * block12 k hk R + colBlockRight k hk Q * block22 k hk R := by
  rw [((isPivotedQR_iff).mp hQR).2.2, colBlockRight_mul]

/-- Leading singular values under partitioned pivoted QR (`e_c1b`): `σ_j(S₁) = σ_j(R₁₁)`. -/
theorem singularValue_colBlockLeft_eq_block11 (hQR : IsPivotedQR S Q R π) (j : ℕ) :
    (colBlockLeft k hk (S * Matrix.permMatrixHom π)).singularValue j =
      (block11 k hk R).singularValue j := by
  rw [colBlockLeft_of_isPivotedQR k hk hQR]
  exact (colBlockLeft_isOrthonormalCols k hk ((isPivotedQR_iff).mp hQR).1).singularValue_mul_left
    (block11 k hk R) j

/-- Moore–Penrose pseudoinverse formula `S₁† = R₁₁⁻¹ * Q₁ᵀ` when `R₁₁` is invertible. -/
theorem pinv_colBlockLeft_of_isPivotedQR (hQR : IsPivotedQR S Q R π)
    (h11 : IsUnit (block11 k hk R)) : (colBlockLeft k hk (S * Matrix.permMatrixHom π)).pinv =
      (block11 k hk R)⁻¹ * (colBlockLeft k hk Q)ᵀ := by
  let Q₁ := colBlockLeft k hk Q; let R₁₁ := block11 k hk R
  have hQ₁ := Matrix.isOrthonormalCols_iff.mp
    (colBlockLeft_isOrthonormalCols k hk ((isPivotedQR_iff).mp hQR).1)
  have hdet := (Matrix.isUnit_iff_isUnit_det R₁₁).mp h11
  have hGS : (R₁₁⁻¹ * Q₁ᵀ) * (Q₁ * R₁₁) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, hQ₁, Matrix.one_mul,
      Matrix.nonsing_inv_mul R₁₁ hdet]
  rw [colBlockLeft_of_isPivotedQR k hk hQR]
  refine (Matrix.IsMoorePenroseInverse.eq_pinv ((Matrix.isMoorePenroseInverse_iff).mpr
    ⟨by rw [Matrix.mul_assoc, hGS, Matrix.mul_one], by rw [hGS, Matrix.one_mul],
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R₁₁, Matrix.mul_nonsing_inv R₁₁ hdet,
        Matrix.one_mul] : (Q₁ * R₁₁) * (R₁₁⁻¹ * Q₁ᵀ) = Q₁ * Q₁ᵀ) ▸
        Matrix.isHermitian_mul_conjTranspose_self Q₁, hGS ▸ Matrix.isHermitian_one⟩)).symm

/-- Repaired `e_c2b` identity: `(I - S₁ S₁†) S₂ = Q₂ * R₂₂` when `IsUnit (block11 k hk R)`. -/
theorem cssResidual_colBlockRight_of_isPivotedQR (hQR : IsPivotedQR S Q R π)
    (h11 : IsUnit (block11 k hk R)) : cssResidual (colBlockLeft k hk
      (S * Matrix.permMatrixHom π)) (colBlockRight k hk (S * Matrix.permMatrixHom π)) =
    colBlockRight k hk Q * block22 k hk R := by
  let Q₁ := colBlockLeft k hk Q; let R₁₁ := block11 k hk R
  have hQR' := (isPivotedQR_iff).mp hQR
  have hQ₁ := Matrix.isOrthonormalCols_iff.mp (colBlockLeft_isOrthonormalCols k hk hQR'.1)
  rw [cssResidual_def, pinv_colBlockLeft_of_isPivotedQR k hk hQR h11,
    colBlockLeft_of_isPivotedQR k hk hQR, colBlockRight_of_isPivotedQR k hk hQR,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc Q₁ R₁₁,
    ← Matrix.mul_assoc R₁₁, Matrix.mul_nonsing_inv R₁₁ ((Matrix.isUnit_iff_isUnit_det R₁₁).mp
      h11), Matrix.one_mul, Matrix.mul_assoc Q₁ Q₁ᵀ, ← Matrix.mul_assoc Q₁ᵀ, hQ₁,
    Matrix.one_mul, Matrix.mul_assoc Q₁ Q₁ᵀ, ← Matrix.mul_assoc Q₁ᵀ,
    colBlockLeft_transpose_mul_colBlockRight k hk hQR'.1, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, add_sub_cancel_left]

/-- Repaired `e_c2b` (`S₂`): `σ_j((I - S₁ S₁†) S₂) = σ_j(R₂₂)` if `IsUnit (block11 k hk R)`. -/
theorem singularValue_cssResidual_colBlockRight_eq_block22 (hQR : IsPivotedQR S Q R π)
    (h11 : IsUnit (block11 k hk R)) (j : ℕ) :
    (cssResidual (colBlockLeft k hk (S * Matrix.permMatrixHom π))
        (colBlockRight k hk (S * Matrix.permMatrixHom π))).singularValue j =
      (block22 k hk R).singularValue j := by
  rw [cssResidual_colBlockRight_of_isPivotedQR k hk hQR h11]
  exact (colBlockRight_isOrthonormalCols k hk ((isPivotedQR_iff).mp hQR).1).singularValue_mul_left
    (block22 k hk R) j

/-- Repaired `e_c2b` on `S`: `σ_j((I - S₁ S₁†) S) = σ_j(R₂₂)` under `IsUnit (block11 k hk R)`. -/
theorem singularValue_cssResidual_eq_block22 (hQR : IsPivotedQR S Q R π)
    (h11 : IsUnit (block11 k hk R)) (j : ℕ) :
    (cssResidual (colBlockLeft k hk (S * Matrix.permMatrixHom π)) S).singularValue j =
      (block22 k hk R).singularValue j := by
  rw [singularValue_cssResidual_eq_colBlockRight k hk S π j]
  exact singularValue_cssResidual_colBlockRight_eq_block22 k hk hQR h11 j

/-- Upper interlacing (`e_inter`): `σ_j(R₁₁) ≤ σ_j(S)` (Appendix A). -/
theorem singularValue_block11_le_of_isPivotedQR (hQR : IsPivotedQR S Q R π) (j : ℕ) :
    (block11 k hk R).singularValue j ≤ S.singularValue j :=
  (singularValue_block11_le k hk R j).trans_eq (singularValue_eq_of_isPivotedQR hQR j).symm

/-- Lower interlacing (`e_inter`): `σ_{k+j}(S) ≤ σ_j(R₂₂)` (Appendix A). -/
theorem singularValue_add_le_block22_of_isPivotedQR (hQR : IsPivotedQR S Q R π) (j : ℕ) :
    S.singularValue (k + j) ≤ (block22 k hk R).singularValue j := by
  rw [singularValue_eq_of_isPivotedQR hQR (k + j)]; exact singularValue_add_le_block22 k hk
    (block21_eq_zero_of_isUpperTriangular k hk ((isPivotedQR_iff).mp hQR).2.1) j

end BlockPivotedQR

/-- Erratum witness for unguarded `e_c2b` (Sec. 3.5.3): `S = [[0, 1], [0, 1]]` (`rank = 1`),
`Q = 1`, `R = S`, `π = 1`, `k = 1` satisfies `IsPivotedQR` and `IsNonnegDiag`, yet
`σ₀((I - S₁ S₁†) S₂) = √2 ≠ 1 = σ₀(R₂₂)` because `block11 1 _ R = 0` is singular. -/
theorem erratum_sec3_e_c2b_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then 0 else 1
    let S₁ := colBlockLeft 1 (by decide) (S * Matrix.permMatrixHom (1 : Equiv.Perm (Fin 2)))
    let S₂ := colBlockRight 1 (by decide) (S * Matrix.permMatrixHom (1 : Equiv.Perm (Fin 2)))
    S.rank = 1 ∧ IsPivotedQR S 1 S 1 ∧ IsNonnegDiag S ∧
      (cssResidual S₁ S₂).singularValue 0 = Real.sqrt 2 ∧
      (block22 1 (by decide) S).singularValue 0 = 1 ∧
      (cssResidual S₁ S₂).singularValue 0 ≠ (block22 1 (by decide) S).singularValue 0 := by
  intro S S₁ S₂
  let Q₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹
  have hQ₂ : Q₂.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
    simp [Q₂, Matrix.mul_apply, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hσ₂ : (cssResidual S₁ S₂).singularValue 0 = Real.sqrt 2 := by
    rw [cssResidual_def,
      show S₁ = 0 from by ext i j; fin_cases i <;> fin_cases j <;> simp [S₁, S],
      Matrix.pinv_zero, Matrix.mul_zero, sub_zero, Matrix.one_mul,
      show S₂ = Q₂ * Matrix.diagonal (fun _ : Fin 1 ↦ Real.sqrt 2) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂, S₂, S], hQ₂.singularValue_mul_left]
    exact singularValue_diagonal_of_antitone (fun _ ↦ Real.sqrt_nonneg 2) antitone_const 0
  have hσ22 : (block22 1 (by decide) S).singularValue 0 = 1 := by
    rw [show block22 1 (by decide) S = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) from by
      ext i j; fin_cases i; fin_cases j; simp [S]]
    exact singularValue_diagonal_of_antitone (fun _ ↦ zero_le_one) antitone_const 0
  have hrank : S.rank = 1 := by
    refine le_antisymm ?_ (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    · rw [show S = (Matrix.of fun _ (_ : Fin 1) ↦ (1 : ℝ)) * Matrix.of (fun _ j ↦ S 0 j) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]]
      exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_width _)
    · have hm : S *ᵥ Pi.single 1 (1 : ℝ) ∈ LinearMap.range S.mulVecLin := ⟨_, rfl⟩
      rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at hm
      simpa [S, Matrix.mulVec_single] using congrFun hm 0
  refine ⟨hrank, (isPivotedQR_iff).mpr ⟨Matrix.isOrthonormalCols_one, fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [S], by simp⟩,
    (isNonnegDiag_iff).mpr fun i ↦ by fin_cases i <;> simp [S], hσ₂, hσ22, fun h ↦ by
    have hsq := congrArg (· ^ 2) (hσ₂ ▸ hσ22 ▸ h)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq; norm_num at hsq⟩

end Papers.arxiv_2205_04203
