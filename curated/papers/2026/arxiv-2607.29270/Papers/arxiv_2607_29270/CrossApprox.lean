module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2607_29270.CUR

import PaperLib.LinearAlgebra.Matrix.CrossApproximation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Exact Cross Approximation and Split-Quaternion CUR Algorithm

This module formalizes Sections 5.3 and 5.4 of Ahmadi-Asl, Leplat, and Alkousa,
*"Iterative Methods for Computing the Moore--Penrose Inverse of Split-Quaternion Matrices with
Applications"* (`arXiv:2607.29270`):

1. **Exact cross approximation (`Section 5.3`)**: the reverse-order Moore--Penrose law
   `pinv_mul_of_full_rank` for real full-rank factorizations,
   `splitQuatPinv_cross_eq_optimal_middle` (`W† = C† A R†`), `exact_cross_approximation`
   (`A = C W† R`) when `sigmaRank W = sigmaRank A`, its `Matrix.splitQuatCurApprox` bridge
   `exact_splitQuatCurApprox`, and the nonsingular cross remark
   (`mul_splitQuatPinv_of_isUnit_realRep`, `splitQuatPinv_mul_of_isUnit_realRep`).
2. **Algorithm 5 and separation/intended-domain witnesses (`Sections 5.3–5.4`)**:
   `split_cur_algorithm_cases` characterizing the two middle-matrix branches (`U_opt = C† A R†`
   vs. `U_cross = W†`) of Algorithm 5, the rank-deficient counterexample witness
   `exists_cross_ne_curOptimalMiddle_of_sigmaRank_lt` with `sigmaRank W < sigmaRank A` and
   `W† ≠ C† A R†`, and the non-degenerate split-quaternion positive witness `exact_cross_witness`.

## Main declarations

* `Papers.arxiv_2607_29270.pinv_mul_of_full_rank`,
  `Papers.arxiv_2607_29270.splitQuatPinv_cross_eq_optimal_middle`,
  `Papers.arxiv_2607_29270.exact_cross_approximation`,
  `Papers.arxiv_2607_29270.exact_splitQuatCurApprox`,
  `Papers.arxiv_2607_29270.mul_splitQuatPinv_of_isUnit_realRep`,
  `Papers.arxiv_2607_29270.splitQuatPinv_mul_of_isUnit_realRep`.
* `Papers.arxiv_2607_29270.split_cur_algorithm_cases`,
  `Papers.arxiv_2607_29270.exists_cross_ne_curOptimalMiddle_of_sigmaRank_lt`,
  `Papers.arxiv_2607_29270.exact_cross_witness`.

## Source correspondence

* `main_split_Q_for_proofreading.tex`:
  - `\label{thm:exact-cross}` and Remark: `pinv_mul_of_full_rank`,
    `splitQuatPinv_cross_eq_optimal_middle`, `exact_cross_approximation`,
    `exact_splitQuatCurApprox`, `mul_splitQuatPinv_of_isUnit_realRep`,
    `splitQuatPinv_mul_of_isUnit_realRep`, `exists_cross_ne_curOptimalMiddle_of_sigmaRank_lt`,
    `exact_cross_witness`.
  - Algorithm 5: `split_cur_algorithm_cases`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2607_29270

/-! ### 1. Exact Cross Approximation -/

section ExactCross

private lemma sum_map_id_id {α : Type*} : Sum.map (id : α → α) (id : α → α) = id := by
  ext (x | x) <;> rfl

private lemma pinv_mul_self_of_rank_eq_card {a r : Type*} [Fintype a] [Fintype r] [DecidableEq r]
    (X : Matrix a r ℝ) (hX : X.rank = Fintype.card r) : X.pinv * X = 1 := by
  have hXinj : Function.Injective X.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective X).mp hX
  have hunit : IsUnit (Xᴴ * X) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card X).mpr hX
  have hdet : IsUnit (Xᴴ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_mulVec_injective hXinj, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

private lemma mul_pinv_self_of_rank_eq_card {r b : Type*} [Fintype r] [Fintype b] [DecidableEq r]
    (Y : Matrix r b ℝ) (hY : Y.rank = Fintype.card r) : Y * Y.pinv = 1 := by
  have hYinj : Function.Injective Y.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective Y).mp hY
  have hunit : IsUnit (Y * Yᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card Y).mpr hY
  have hdet : IsUnit (Y * Yᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hYinj, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

private lemma submatrix_mul_submatrix_id {a b c p q : Type*} [Fintype b]
    (L : Matrix a b ℝ) (K : Matrix b c ℝ) (I : p → a) (J : q → c) :
    (L * K).submatrix I J = L.submatrix I id * K.submatrix id J := by
  ext i j
  simp [Matrix.mul_apply]

/-- **Reverse-order Moore--Penrose law for real full-rank factorizations**: if `X : Matrix a r ℝ`
has full column rank `Fintype.card r` and `Y : Matrix r b ℝ` has full row rank `Fintype.card r`,
then `(X * Y).pinv = Y.pinv * X.pinv`. -/
theorem pinv_mul_of_full_rank {a r b : Type*} [Fintype a] [Fintype r] [Fintype b]
    (X : Matrix a r ℝ) (Y : Matrix r b ℝ)
    (hX : X.rank = Fintype.card r) (hY : Y.rank = Fintype.card r) :
    (X * Y).pinv = Y.pinv * X.pinv := by
  classical
  have hXY := Matrix.isMoorePenroseInverse_of_full_rank_mul rfl hX hY
  have hXinj : Function.Injective X.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective X).mp hX
  have hYinj : Function.Injective Y.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective Y).mp hY
  rw [← hXY.eq_pinv, Matrix.pinv_eq_of_mulVec_injective hXinj,
    Matrix.pinv_eq_of_vecMul_injective hYinj]
  simp only [Matrix.mul_assoc]

/-- **Exact cross middle matrix identity**: if the intersection submatrix `W = A.submatrix I J`
satisfies `sigmaRank W = sigmaRank A`, then `W† = C† A R†`. -/
theorem splitQuatPinv_cross_eq_optimal_middle {m n k₁ k₂ : Type*}
    [Fintype m] [Fintype n] [Fintype k₁] [Fintype k₂]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : k₁ → m) (J : k₂ → n)
    (hW : sigmaRank (A.submatrix I J) = sigmaRank A) :
    Matrix.splitQuatPinv (A.submatrix I J) =
      curOptimalMiddle A (A.submatrix id J) (A.submatrix I id) := by
  classical
  let M : Matrix (m ⊕ m) (n ⊕ n) ℝ := realRep A
  let F : Matrix (m ⊕ m) (k₂ ⊕ k₂) ℝ := realRep (A.submatrix id J)
  let G : Matrix (k₁ ⊕ k₁) (n ⊕ n) ℝ := realRep (A.submatrix I id)
  let H : Matrix (k₁ ⊕ k₁) (k₂ ⊕ k₂) ℝ := realRep (A.submatrix I J)
  obtain ⟨L, K, hM⟩ := M.exists_eq_mul_fin_rank
  let L_R : Matrix (k₁ ⊕ k₁) (Fin M.rank) ℝ := L.submatrix (Sum.map I I) id
  let K_C : Matrix (Fin M.rank) (k₂ ⊕ k₂) ℝ := K.submatrix id (Sum.map J J)
  have hF : F = L * K_C := by
    have hsub : F = M.submatrix id (Sum.map J J) := by
      simpa only [F, M, sum_map_id_id] using realRep_submatrix A id J
    refine hsub.trans ((congrArg (·.submatrix id (Sum.map J J)) hM).trans ?_)
    simpa only [Matrix.submatrix_id_id] using submatrix_mul_submatrix_id L K id (Sum.map J J)
  have hG : G = L_R * K := by
    have hsub : G = M.submatrix (Sum.map I I) id := by
      simpa only [G, M, sum_map_id_id] using realRep_submatrix A I id
    refine hsub.trans ((congrArg (·.submatrix (Sum.map I I) id) hM).trans ?_)
    simpa only [Matrix.submatrix_id_id] using submatrix_mul_submatrix_id L K (Sum.map I I) id
  have hH : H = L_R * K_C := by
    have hsub : H = M.submatrix (Sum.map I I) (Sum.map J J) := realRep_submatrix A I J
    exact hsub.trans ((congrArg (·.submatrix (Sum.map I I) (Sum.map J J)) hM).trans
      (submatrix_mul_submatrix_id L K (Sum.map I I) (Sum.map J J)))
  have hM_card : M.rank = Fintype.card (Fin M.rank) := (Fintype.card_fin M.rank).symm
  have hH_card : H.rank = Fintype.card (Fin M.rank) := by
    have hH_rank : H.rank = M.rank := by
      simpa only [H, M, sigmaRank_def] using hW
    exact hH_rank.trans hM_card
  have hL_rank : L.rank = Fintype.card (Fin M.rank) :=
    Matrix.rank_left_factor_eq hM_card hM
  have hK_rank : K.rank = Fintype.card (Fin M.rank) := by
    refine le_antisymm K.rank_le_card_height ?_
    calc Fintype.card (Fin M.rank) = M.rank := Fintype.card_fin M.rank
      _ = (L * K).rank := congrArg Matrix.rank hM
      _ ≤ K.rank := Matrix.rank_mul_le_right L K
  have hL_R_rank : L_R.rank = Fintype.card (Fin M.rank) :=
    Matrix.rank_left_factor_eq hH_card hH
  have hK_C_rank : K_C.rank = Fintype.card (Fin M.rank) := by
    refine le_antisymm K_C.rank_le_card_height ?_
    calc Fintype.card (Fin M.rank) = H.rank := hH_card.symm
      _ = (L_R * K_C).rank := congrArg Matrix.rank hH
      _ ≤ K_C.rank := Matrix.rank_mul_le_right L_R K_C
  have hH_pinv : H.pinv = K_C.pinv * L_R.pinv := by
    rw [hH]
    exact pinv_mul_of_full_rank L_R K_C hL_R_rank hK_C_rank
  have hF_pinv : F.pinv = K_C.pinv * L.pinv := by
    rw [hF]
    exact pinv_mul_of_full_rank L K_C hL_rank hK_C_rank
  have hG_pinv : G.pinv = K.pinv * L_R.pinv := by
    rw [hG]
    exact pinv_mul_of_full_rank L_R K hL_R_rank hK_rank
  have hL_pinv_L : L.pinv * L = 1 := pinv_mul_self_of_rank_eq_card L hL_rank
  have hK_K_pinv : K * K.pinv = 1 := mul_pinv_self_of_rank_eq_card K hK_rank
  apply realRep_injective
  rw [realRep_splitQuatPinv, realRep_curOptimalMiddle]
  change H.pinv = F.pinv * M * G.pinv
  let Ir : Matrix (Fin M.rank) (Fin M.rank) ℝ := 1
  calc H.pinv
      = K_C.pinv * L_R.pinv := hH_pinv
    _ = K_C.pinv * Ir * Ir * L_R.pinv := by simp only [Ir, Matrix.mul_one]
    _ = K_C.pinv * (L.pinv * L) * (K * K.pinv) * L_R.pinv := by rw [hL_pinv_L, hK_K_pinv]
    _ = (K_C.pinv * L.pinv) * (L * K) * (K.pinv * L_R.pinv) := by simp only [Matrix.mul_assoc]
    _ = F.pinv * M * G.pinv := by
        rw [hF_pinv, hG_pinv]
        exact congrArg (fun X ↦ (K_C.pinv * L.pinv) * X * (K.pinv * L_R.pinv)) hM.symm

/-- **Exact cross approximation**: if `W = A.submatrix I J` has `sigmaRank W = sigmaRank A`, then
`A = A.submatrix id J * Matrix.splitQuatPinv (A.submatrix I J) * A.submatrix I id`
(`A = C W† R`). -/
theorem exact_cross_approximation {m n k₁ k₂ : Type*}
    [Fintype n] [Fintype k₁] [Fintype k₂]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : k₁ → m) (J : k₂ → n)
    (hW : sigmaRank (A.submatrix I J) = sigmaRank A) :
    A = A.submatrix id J * Matrix.splitQuatPinv (A.submatrix I J) * A.submatrix I id := by
  have hrank : ((realRep A).submatrix (Sum.map I I) (Sum.map J J)).rank = (realRep A).rank := by
    simpa only [sigmaRank_def, realRep_submatrix] using hW
  have hcur := Matrix.pinvCurApprox_eq_self_of_rank_eq (realRep A) (Sum.map I I) (Sum.map J J) hrank
  rw [Matrix.pinvCurApprox_def, ← realRep_submatrix] at hcur
  have hF : (realRep A).submatrix id (Sum.map J J) = realRep (A.submatrix id J) := by
    simpa only [sum_map_id_id] using (realRep_submatrix A id J).symm
  have hG : (realRep A).submatrix (Sum.map I I) id = realRep (A.submatrix I id) := by
    simpa only [sum_map_id_id] using (realRep_submatrix A I id).symm
  rw [hF, hG, ← realRep_splitQuatPinv, ← realRep_mul, ← realRep_mul] at hcur
  exact (realRep_injective hcur).symm

/-- Compatibility with `Matrix.splitQuatCurApprox`: when `sigmaRank (A.submatrix I J) =
sigmaRank A`, `Matrix.splitQuatCurApprox A I J = A`. -/
theorem exact_splitQuatCurApprox {m n k₁ k₂ : Type*}
    [Fintype n] [Fintype k₁] [Fintype k₂]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : k₁ → m) (J : k₂ → n)
    (hW : sigmaRank (A.submatrix I J) = sigmaRank A) :
    Matrix.splitQuatCurApprox A I J = A := by
  rw [Matrix.splitQuatCurApprox_def]
  exact (exact_cross_approximation A I J hW).symm

/-- Remark: if `W^σ` is nonsingular (`IsUnit (realRep W)`), then
`W * Matrix.splitQuatPinv W = 1`. -/
theorem mul_splitQuatPinv_of_isUnit_realRep {k : Type*} [Fintype k] [DecidableEq k]
    {W : Matrix k k (SplitQuaternion ℝ)} (hW : IsUnit (realRep W)) :
    W * Matrix.splitQuatPinv W = 1 := by
  have hdet : IsUnit (realRep W).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  apply realRep_injective
  rw [realRep_mul, realRep_splitQuatPinv, realRep_one, Matrix.IsUnit.pinv_eq_inv hW,
    Matrix.mul_nonsing_inv _ hdet]

/-- Remark: if `W^σ` is nonsingular (`IsUnit (realRep W)`), then
`Matrix.splitQuatPinv W * W = 1`. -/
theorem splitQuatPinv_mul_of_isUnit_realRep {k : Type*} [Fintype k] [DecidableEq k]
    {W : Matrix k k (SplitQuaternion ℝ)} (hW : IsUnit (realRep W)) :
    Matrix.splitQuatPinv W * W = 1 := by
  have hdet : IsUnit (realRep W).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  apply realRep_injective
  rw [realRep_mul, realRep_splitQuatPinv, realRep_one, Matrix.IsUnit.pinv_eq_inv hW,
    Matrix.nonsing_inv_mul _ hdet]

end ExactCross

/-! ### 2. Algorithm 5 Branch Characterization and Witnesses -/

section AlgorithmAndWitnesses

/-- **Algorithm 5 branch characterization**: for sampled columns
`C = A.submatrix id J`, sampled rows `R = A.submatrix I id`, and intersection
`W = A.submatrix I J`:
1. the optimal middle branch `U_opt = curOptimalMiddle A C R` always minimizes
   `Matrix.splitQuatFrobNorm (A - C * U * R)` over all middle matrices `U`;
2. whenever `sigmaRank W = sigmaRank A`, the cross branch `U_cross = Matrix.splitQuatPinv W`
   coincides with `U_opt` and yields exact reconstruction `A = C * U_cross * R`. -/
theorem split_cur_algorithm_cases {m n k₁ k₂ : Type*}
    [Fintype m] [Fintype n] [Fintype k₁] [Fintype k₂]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : k₁ → m) (J : k₂ → n) :
    let C := A.submatrix id J
    let R := A.submatrix I id
    let W := A.submatrix I J
    (∀ U : Matrix k₂ k₁ (SplitQuaternion ℝ),
      Matrix.splitQuatFrobNorm (A - C * curOptimalMiddle A C R * R) ≤
        Matrix.splitQuatFrobNorm (A - C * U * R)) ∧
      (sigmaRank W = sigmaRank A →
        Matrix.splitQuatPinv W = curOptimalMiddle A C R ∧
          A = C * Matrix.splitQuatPinv W * R) := by
  intro C R W
  exact ⟨fun U ↦ cur_optimal_middle_min A C R U,
    fun hW ↦ ⟨splitQuatPinv_cross_eq_optimal_middle A I J hW,
      exact_cross_approximation A I J hW⟩⟩

/-- **Rank-deficient cross counterexample witness**: when `sigmaRank W < sigmaRank A`, the cross
factor `W†` need not equal the optimal middle matrix `C† A R†`. -/
theorem exists_cross_ne_curOptimalMiddle_of_sigmaRank_lt :
    ∃ (A : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ)) (I J : Fin 1 → Fin 2),
      sigmaRank (A.submatrix I J) < sigmaRank A ∧
      Matrix.splitQuatPinv (A.submatrix I J) ≠
        curOptimalMiddle A (A.submatrix id J) (A.submatrix I id) := by
  let A : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) :=
    Matrix.of ![![1, SplitQuaternion.i], ![SplitQuaternion.j, 0]]
  let B : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) :=
    Matrix.of ![![0, SplitQuaternion.j], ![-SplitQuaternion.i, SplitQuaternion.k]]
  let I : Fin 1 → Fin 2 := fun _ ↦ 0
  let J : Fin 1 → Fin 2 := fun _ ↦ 0
  have hAB : A * B = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA : B * A = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_unit : IsUnit (realRep A) := by
    refine ⟨⟨realRep A, realRep B, ?_, ?_⟩, rfl⟩
    · rw [← realRep_mul, hAB, realRep_one]
    · rw [← realRep_mul, hBA, realRep_one]
  have hA_rank : sigmaRank A = 4 := by
    rw [sigmaRank_def, Matrix.rank_of_isUnit (realRep A) hA_unit]
    simp
  have hW_eq : A.submatrix I J = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a
    fin_cases b
    simp [A, I, J]
  have hW_rank : sigmaRank (A.submatrix I J) = 2 := by
    rw [sigmaRank_def, hW_eq, realRep_one, Matrix.rank_one]
    simp
  have hW_pinv : Matrix.splitQuatPinv (A.submatrix I J) = 1 := by
    rw [hW_eq, Matrix.splitQuatPinv_one]
  let C := A.submatrix id J
  let R := A.submatrix I id
  let C' : Matrix (Fin 1) (Fin 2) (SplitQuaternion ℝ) :=
    (1 / 2 : ℝ) • Matrix.of ![![1, SplitQuaternion.j]]
  let R' : Matrix (Fin 2) (Fin 1) (SplitQuaternion ℝ) :=
    (1 / 2 : ℝ) • Matrix.of ![![1], ![-SplitQuaternion.i]]
  have hCC : C * C' =
      (1 / 2 : ℝ) • Matrix.of ![![1, SplitQuaternion.j], ![SplitQuaternion.j, 1]] := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [C, C', A, J, Matrix.mul_apply, Matrix.smul_apply]
  have hCC2 : C' * C = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply, ↓reduceIte, C, C', A, J, Matrix.submatrix_apply, id_eq]
    ext <;> simp; norm_num
  have hC_pinv : Matrix.splitQuatPinv C = C' := by
    apply realRep_injective
    rw [realRep_splitQuatPinv, eq_comm, Matrix.eq_pinv_iff_isMoorePenroseInverse,
      Matrix.isMoorePenroseInverse_iff]
    have hj : SplitQuaternion.conjI (SplitQuaternion.j : SplitQuaternion ℝ) =
        SplitQuaternion.j := by ext <;> simp
    have hCC_herm : Matrix.conjITranspose (C * C') = C * C' := by
      rw [hCC]
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [Matrix.conjITranspose_apply, Matrix.smul_apply, hj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [realRep_mul] using congrArg realRep
        (show C * C' * C = C by rw [Matrix.mul_assoc, hCC2, Matrix.mul_one])
    · simpa only [realRep_mul] using congrArg realRep
        (show C' * C * C' = C' by rw [hCC2, Matrix.one_mul])
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← realRep_mul,
        ← realRep_conjITranspose, hCC_herm]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← realRep_mul,
        ← realRep_conjITranspose, hCC2, Matrix.conjITranspose_one]
  have hRR1 : R * R' = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply, ↓reduceIte, R, R', A, I, Matrix.submatrix_apply, id_eq]
    ext <;> simp; norm_num
  have hRR2 : R' * R =
      (1 / 2 : ℝ) • Matrix.of ![![1, SplitQuaternion.i], ![-SplitQuaternion.i, 1]] := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [R, R', A, I, Matrix.mul_apply, Matrix.smul_apply]
  have hR_pinv : Matrix.splitQuatPinv R = R' := by
    apply realRep_injective
    rw [realRep_splitQuatPinv, eq_comm, Matrix.eq_pinv_iff_isMoorePenroseInverse,
      Matrix.isMoorePenroseInverse_iff]
    have hi : SplitQuaternion.conjI (SplitQuaternion.i : SplitQuaternion ℝ) =
        -SplitQuaternion.i := by ext <;> simp
    have hRR2_herm : Matrix.conjITranspose (R' * R) = R' * R := by
      rw [hRR2]
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [Matrix.conjITranspose_apply, Matrix.smul_apply, hi]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [realRep_mul] using congrArg realRep
        (show R * R' * R = R by rw [hRR1, Matrix.one_mul])
    · simpa only [realRep_mul] using congrArg realRep
        (show R' * R * R' = R' by rw [Matrix.mul_assoc, hRR1, Matrix.mul_one])
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← realRep_mul,
        ← realRep_conjITranspose, hRR1, Matrix.conjITranspose_one]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← realRep_mul,
        ← realRep_conjITranspose, hRR2_herm]
  refine ⟨A, I, J, by omega, ?_⟩
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (SplitQuaternion ℝ) ↦ (M 0 0).re) heq
  rw [hW_pinv, curOptimalMiddle_def, hC_pinv, hR_pinv] at h00
  simp [C', R', A, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

/-- **Positive intended-domain witness**: a genuinely non-degenerate `2 × 2` split-quaternion
matrix `A` (with all four component matrices `rePart`, `imIPart`, `imJPart`, `imKPart` nonzero) and
a `1 × 1` cross `W` with `sigmaRank W = sigmaRank A = 2` jointly satisfying the hypotheses and
conclusions of optimal middle selection, exact CUR representation, and exact cross approximation. -/
theorem exact_cross_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ)) (I J : Fin 1 → Fin 2),
      rePart A ≠ 0 ∧ imIPart A ≠ 0 ∧ imJPart A ≠ 0 ∧ imKPart A ≠ 0 ∧
      sigmaRank (A.submatrix I J) = 2 ∧ sigmaRank A = 2 ∧
      (realRep (A.submatrix id J)).rank = Fintype.card (Fin 1 ⊕ Fin 1) ∧
      (realRep (A.submatrix I id)).rank = Fintype.card (Fin 1 ⊕ Fin 1) ∧
      sigmaColSpace A ≤ sigmaColSpace (A.submatrix id J) ∧
      sigmaRowSpace A ≤ sigmaRowSpace (A.submatrix I id) ∧
      IsUnit (realRep (A.submatrix I J)) ∧
      Matrix.splitQuatPinv (A.submatrix I J) =
        curOptimalMiddle A (A.submatrix id J) (A.submatrix I id) ∧
      A = A.submatrix id J * Matrix.splitQuatPinv (A.submatrix I J) * A.submatrix I id := by
  let q₀ : SplitQuaternion ℝ := ⟨2, 1, 1, 1⟩
  let c : Matrix (Fin 2) (Fin 1) (SplitQuaternion ℝ) := Matrix.of ![![1], ![SplitQuaternion.i]]
  let r : Matrix (Fin 1) (Fin 2) (SplitQuaternion ℝ) := Matrix.of ![![q₀, q₀ * SplitQuaternion.k]]
  let A : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) := c * r
  let I : Fin 1 → Fin 2 := fun _ ↦ 0
  let J : Fin 1 → Fin 2 := fun _ ↦ 0
  have hnorm_ne : QuaternionAlgebra.normForm (-1) 0 1 q₀ ≠ 0 := by
    rw [SplitQuaternion.normForm_apply_eq]; norm_num [q₀]
  have hA00 : A 0 0 = q₀ := by simp [A, c, r]
  have hre : rePart A ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [rePart_apply, hA00, q₀] at h00
  have himI : imIPart A ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [imIPart_apply, hA00, q₀] at h00
  have himJ : imJPart A ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [imJPart_apply, hA00, q₀] at h00
  have himK : imKPart A ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [imKPart_apply, hA00, q₀] at h00
  have hW_eq : A.submatrix I J = Matrix.of ![![q₀]] := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a; fin_cases b; simp [I, J, hA00]
  have hW_unit : IsUnit (realRep (A.submatrix I J)) := by
    let Winv : Matrix (Fin 1) (Fin 1) (SplitQuaternion ℝ) := Matrix.of ![![SplitQuaternion.inv q₀]]
    have h1 : A.submatrix I J * Winv = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a; fin_cases b
      simp [hW_eq, Winv, Matrix.mul_apply, SplitQuaternion.mul_inv_self hnorm_ne]
    have h2 : Winv * A.submatrix I J = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a; fin_cases b
      simp [hW_eq, Winv, Matrix.mul_apply, SplitQuaternion.inv_mul_self hnorm_ne]
    refine ⟨⟨realRep (A.submatrix I J), realRep Winv, ?_, ?_⟩, rfl⟩
    · rw [← realRep_mul, h1, realRep_one]
    · rw [← realRep_mul, h2, realRep_one]
  have hW_rank : sigmaRank (A.submatrix I J) = 2 := by
    rw [sigmaRank_def, Matrix.rank_of_isUnit _ hW_unit]; simp
  have hA_rank_le : sigmaRank A ≤ 2 := by
    rw [sigmaRank_def]; change (realRep (c * r)).rank ≤ 2; rw [realRep_mul]
    exact (Matrix.rank_mul_le_left (realRep c) (realRep r)).trans
      (by simpa using (realRep c).rank_le_card_width)
  have hW_le_A : sigmaRank (A.submatrix I J) ≤ sigmaRank A := sigmaRank_submatrix_le A I J
  have hA_rank : sigmaRank A = 2 := by omega
  have hWA : sigmaRank (A.submatrix I J) = sigmaRank A := by omega
  have hC_rank : sigmaRank (A.submatrix id J) = sigmaRank A := by
    have h1 : sigmaRank (A.submatrix I J) ≤ sigmaRank (A.submatrix id J) := by
      simpa only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id] using
        sigmaRank_submatrix_le (A.submatrix id J) I id
    have h2 : sigmaRank (A.submatrix id J) ≤ sigmaRank A := sigmaRank_submatrix_le A id J
    omega
  have hR_rank : sigmaRank (A.submatrix I id) = sigmaRank A := by
    have h1 : sigmaRank (A.submatrix I J) ≤ sigmaRank (A.submatrix I id) := by
      simpa only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id] using
        sigmaRank_submatrix_le (A.submatrix I id) id J
    have h2 : sigmaRank (A.submatrix I id) ≤ sigmaRank A := sigmaRank_submatrix_le A I id
    omega
  have hC_full : (realRep (A.submatrix id J)).rank = Fintype.card (Fin 1 ⊕ Fin 1) := by
    rw [← sigmaRank_def, hC_rank, hA_rank]; simp
  have hR_full : (realRep (A.submatrix I id)).rank = Fintype.card (Fin 1 ⊕ Fin 1) := by
    rw [← sigmaRank_def, hR_rank, hA_rank]; simp
  have hcol : sigmaColSpace A ≤ sigmaColSpace (A.submatrix id J) :=
    (sigmaColSpace_le_submatrix_iff_sigmaRank_eq A J).mpr hC_rank
  have hrow : sigmaRowSpace A ≤ sigmaRowSpace (A.submatrix I id) :=
    (sigmaRowSpace_le_submatrix_iff_sigmaRank_eq A I).mpr hR_rank
  exact ⟨A, I, J, hre, himI, himJ, himK, hW_rank, hA_rank, hC_full, hR_full, hcol, hrow, hW_unit,
    splitQuatPinv_cross_eq_optimal_middle A I J hWA, exact_cross_approximation A I J hWA⟩

end AlgorithmAndWitnesses

end Papers.arxiv_2607_29270
