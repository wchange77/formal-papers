module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2605_22426.LinearCodes

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Efficient Matrix Construction of Linear Monotone Erasure Codes

This module formalizes Section 5.1 (Algorithm 5.1) and the completeness analysis in Section 5.2
(Lemmas 2–3 and Theorem 4) of Vivien Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa, and
Christian Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under standard Lean axioms.
Matrix dimension formulas (Theorem 5), storage overhead (Proposition 6), and Figure 2 are
formalized in `Papers.arxiv_2605_22426.MatrixDimensions`.

## Main declarations

* `Papers.arxiv_2605_22426.kroneckerIdFin`, `Papers.arxiv_2605_22426.isUnit_kronecker_one`,
  `Papers.arxiv_2605_22426.linearIndepOn_col_kroneckerIdFin`,
  `Papers.arxiv_2605_22426.isUnit_kroneckerBlockDiagMul`: column linear independence of
  `M ⊗ₖ I_s` and invertibility of `(A ⊗ₖ I_s) * diag(R_1, ..., R_t)`.
* `Papers.arxiv_2605_22426.AccessTree.minFieldSize`, `Papers.arxiv_2605_22426.matrixRows`,
  `Papers.arxiv_2605_22426.AccessTree.minPrimePowFieldSize`,
  `Papers.arxiv_2605_22426.matrixCols`, `Papers.arxiv_2605_22426.matrixGenerator`,
  `Papers.arxiv_2605_22426.matrixColAssign`, `Papers.arxiv_2605_22426.matrixBuild`:
  field-size bound, smallest prime power, and recursive Kronecker–Vandermonde generator matrix and
  column-labeling construction.
* `Papers.arxiv_2605_22426.matrixConstructionCode`,
  `Papers.arxiv_2605_22426.matrixConstructionCode_isComplete`,
  `Papers.arxiv_2605_22426.minPrimePowMatrixCode_isComplete`: completeness of the resulting
  `[matrixCols T, matrixRows T]`-linear monotone erasure code over prime-power Galois fields.

## Source correspondence

* Section 5.1 (`\label{alg:matrix_construction}`, lines 829–891):
  `AccessTree.maxNonUnitChildren`, `AccessTree.minFieldSize`, `smallestPrimePowGe`,
  `AccessTree.minPrimePowFieldSize`, `matrixRows`, `childRowLcm`, `matrixCols`, `stepVandermonde`,
  `matrixColAssign`, `matrixGenerator`, `MatrixConstructionOutput`, `matrixBuild`.
* Section 5.2, Lemma 2 (`\label{Lemma:completness_of_construction_1}`, lines 897–912):
  `kroneckerIdFin`, `linearIndepOn_col_kronecker_one_prod`, `linearIndepOn_col_kroneckerIdFin`,
  `isUnit_kronecker_one`, `isUnit_kroneckerIdFin`.
* Section 5.2, Lemma 3 (`\label{Lemma:completness_of_construction_2}`, lines 913–919):
  `blockDiagProd`, `kroneckerMulBlockDiag`, `kroneckerBlockDiagMul`,
  `isUnit_kronecker_one_mul_blockDiagonal`, `isUnit_kroneckerBlockDiagMul`.
* Section 5.2, Theorem 4 (`\label{theo: completeness efficient construction}`, lines 921–937):
  `exists_isUnit_submatrix_of_satisfies`, `exists_set_ncard_and_linearIndepOn_of_satisfies`,
  `rank_matrixGenerator`, `matrixConstructionCode`, `matrixConstructionCode_isComplete`,
  `matrixConstructionCodeOfCardGe_isComplete`, `minPrimePowMatrixCode`,
  `minPrimePowMatrixCode_isComplete`,
  `exists_complete_linearMonotoneErasureCode_of_isNontrivialAccessStructure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_22426

open scoped Matrix Kronecker

/-! ### Section 5.2 preliminaries: Lemma 2 (Kronecker product with identity) -/

/-- Kronecker product `M ⊗ₖ I_s` of a `k × ν` matrix `M` with the `s × s` identity matrix,
reindexed along `finProdFinEquiv` to `Matrix (Fin (k * s)) (Fin (ν * s)) R`. -/
@[expose] def kroneckerIdFin {R : Type*} [Zero R] [One R] [Mul R] {k ν : ℕ}
    (M : Matrix (Fin k) (Fin ν) R) (s : ℕ) : Matrix (Fin (k * s)) (Fin (ν * s)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ (1 : Matrix (Fin s) (Fin s) R))

@[simp] theorem kroneckerIdFin_apply {R : Type*} [Zero R] [One R] [Mul R] {k ν : ℕ}
    (M : Matrix (Fin k) (Fin ν) R) (s : ℕ) (i : Fin (k * s)) (j : Fin (ν * s)) :
    kroneckerIdFin M s i j =
      (M ⊗ₖ (1 : Matrix (Fin s) (Fin s) R)) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) :=
  rfl
/-- Entry evaluation of `kroneckerIdFin` on `finProdFinEquiv` index pairs. -/
theorem kroneckerIdFin_finProdFinEquiv {R : Type*} [Zero R] [One R] [Mul R] {k ν : ℕ}
    (M : Matrix (Fin k) (Fin ν) R) (s : ℕ) (i : Fin k) (u : Fin s) (j : Fin ν) (v : Fin s) :
    kroneckerIdFin M s (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      M i j * (1 : Matrix (Fin s) (Fin s) R) u v := by simp [kroneckerIdFin]

/-- Linearly independent columns of `M` on `Γ` lift to linearly independent columns of `M ⊗ₖ I_s`
on `{p : Fin ν × Fin s | p.1 ∈ Γ}`. -/
theorem linearIndepOn_col_kronecker_one_prod {F : Type*} [Field F] {k ν : ℕ}
    {M : Matrix (Fin k) (Fin ν) F} {Γ : Set (Fin ν)} (hM : LinearIndepOn F M.col Γ) (s : ℕ) :
    LinearIndepOn F (M ⊗ₖ (1 : Matrix (Fin s) (Fin s) F)).col {p : Fin ν × Fin s | p.1 ∈ Γ} := by
  classical
  let S : Set (Fin ν × Fin s) := {p | p.1 ∈ Γ}
  change LinearIndependent F (fun p : S ↦ (M ⊗ₖ (1 : Matrix (Fin s) (Fin s) F)).col p.1)
  change LinearIndependent F (fun j : Γ ↦ M.col j.1) at hM
  rw [Fintype.linearIndependent_iff] at hM ⊢; intro c hc ⟨⟨j₀, u₀⟩, hj₀⟩
  refine hM (fun x ↦ c ⟨(x.1, u₀), x.2⟩) (by
    ext i; have hi := congrFun hc (i, u₀)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.col_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero] at hi ⊢
    rw [← hi, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (x : Γ) _ ↦ (⟨(x.1, u₀), x.2⟩ : S))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg (fun z : S ↦ z.1.1) h))
      (fun ⟨⟨j, u⟩, hj⟩ hp ↦ ?_) (fun _ _ ↦ rfl)
    obtain rfl : u₀ = u := (Finset.mem_filter.mp hp).2
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) ⟨j₀, hj₀⟩

/-- Linearly independent columns of `M` on `Γ` lift to linearly independent columns of
`kroneckerIdFin M s` on `{j : Fin (ν * s) | (finProdFinEquiv.symm j).1 ∈ Γ}`. -/
theorem linearIndepOn_col_kroneckerIdFin {F : Type*} [Field F] {k ν : ℕ}
    {M : Matrix (Fin k) (Fin ν) F} {Γ : Set (Fin ν)} (hM : LinearIndepOn F M.col Γ) (s : ℕ) :
    LinearIndepOn F (kroneckerIdFin M s).col
      {j : Fin (ν * s) | (finProdFinEquiv.symm j).1 ∈ Γ} := by
  classical
  have hprod := linearIndepOn_col_kronecker_one_prod hM s
  let S : Set (Fin ν × Fin s) := {p | p.1 ∈ Γ}
  let S' : Set (Fin (ν * s)) := {j | (finProdFinEquiv.symm j).1 ∈ Γ}
  change LinearIndependent F (fun p : S ↦ (M ⊗ₖ (1 : Matrix (Fin s) (Fin s) F)).col p.1) at hprod
  change LinearIndependent F (fun j : S' ↦ (kroneckerIdFin M s).col j.1)
  rw [Fintype.linearIndependent_iff] at hprod ⊢
  let e : S ≃ S' :=
    { toFun := fun p ↦ ⟨finProdFinEquiv p.1, by
        dsimp [S']; rw [finProdFinEquiv.symm_apply_apply]; exact p.2⟩
      invFun := fun j ↦ ⟨finProdFinEquiv.symm j.1, j.2⟩
      left_inv := fun p ↦ Subtype.ext (finProdFinEquiv.symm_apply_apply p.1)
      right_inv := fun j ↦ Subtype.ext (finProdFinEquiv.apply_symm_apply j.1) }
  intro c hc j
  have hc' : ∑ p : S, c (e p) • (M ⊗ₖ (1 : Matrix (Fin s) (Fin s) F)).col p.1 = 0 := by
    ext iu; have hiu := congrFun hc (finProdFinEquiv iu)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.col_apply]
      at hiu ⊢
    rw [← hiu]; exact Fintype.sum_equiv e _ _ fun p ↦ by simp [e, kroneckerIdFin]
  have hj := hprod (fun p ↦ c (e p)) hc' (e.symm j); rwa [e.apply_symm_apply] at hj

/-- A square matrix over a field is invertible if and only if its columns are linearly
independent. -/
theorem isUnit_iff_linearIndependent_col {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) : IsUnit A ↔ LinearIndependent F A.col := by
  refine ⟨fun hA ↦ Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_, fun hli ↦ ?_⟩
  · let u := hA.unit
    have hmul : A *ᵥ c = 0 := funext fun r ↦ by
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using
        congrFun hc r
    have hc0 : c = 0 := by
      rw [← Matrix.one_mulVec c, ← Units.inv_mul u, IsUnit.unit_spec, ← Matrix.mulVec_mulVec,
        hmul, Matrix.mulVec_zero]
    exact congrFun hc0 i
  · have hsurj : Function.Surjective A.mulVecLin :=
      LinearMap.injective_iff_surjective.mp <| injective_iff_map_eq_zero _ |>.mpr fun c hc ↦
        funext fun i ↦ Fintype.linearIndependent_iff.mp hli c (funext fun r ↦ by
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
            smul_eq_mul, mul_comm] using congrFun hc r) i
    let B : Matrix ι ι F := Matrix.of fun i j ↦ Function.surjInv hsurj (Pi.single j 1) i
    have hB : A * B = 1 := by
      ext i j; simpa [B, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Pi.single_apply, eq_comm] using
        congrFun (Function.surjInv_eq hsurj (Pi.single j 1)) i
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_right_inverse hB)

/-- Kronecker product `A ⊗ₖ I_s` of an invertible `t × t` matrix `A` with `I_s` is invertible. -/
theorem isUnit_kronecker_one {F : Type*} [Field F] {t : ℕ}
    {A : Matrix (Fin t) (Fin t) F} (hA : IsUnit A) (s : ℕ) :
    IsUnit (A ⊗ₖ (1 : Matrix (Fin s) (Fin s) F)) := by
  rw [isUnit_iff_linearIndependent_col] at hA ⊢
  exact (linearIndepOn_col_kronecker_one_prod (Γ := Set.univ)
    (hA.comp Subtype.val Subtype.val_injective) s).comp
    (fun p ↦ ⟨p, trivial⟩) (fun _ _ h ↦ congrArg Subtype.val h)

/-- Reindexed Kronecker product `kroneckerIdFin A s` of an invertible `A` with `I_s` is
invertible. -/
theorem isUnit_kroneckerIdFin {F : Type*} [Field F] {t : ℕ}
    {A : Matrix (Fin t) (Fin t) F} (hA : IsUnit A) (s : ℕ) : IsUnit (kroneckerIdFin A s) :=
  (Matrix.isUnit_submatrix_equiv finProdFinEquiv.symm finProdFinEquiv.symm).mpr
    (isUnit_kronecker_one hA s)

/-! ### Section 5.2 preliminaries: Lemma 3 (block-diagonal Kronecker product) -/

/-- Block-diagonal matrix `diag(B_1, ..., B_r)` with `r` blocks of common height `s` and widths
`m a`, indexed by `(Fin r × Fin s)` rows and `(Σ a : Fin r, Fin (m a))` columns. -/
@[expose] def blockDiagProd {R : Type*} [Zero R] {r s : ℕ} {m : Fin r → ℕ}
    (B : ∀ a : Fin r, Matrix (Fin s) (Fin (m a)) R) :
    Matrix (Fin r × Fin s) (Σ a : Fin r, Fin (m a)) R :=
  (Matrix.blockDiagonal' B).submatrix (Equiv.sigmaEquivProd (Fin r) (Fin s)).symm id

/-- Rectangular Kronecker-block product `(A ⊗ₖ I_s) * diag(B_1, ..., B_r)` reindexed to
`Matrix (Fin (t * s)) (Fin (∑ a, m a)) R`. -/
@[expose] def kroneckerMulBlockDiag {R : Type*} [Semiring R] {t r s : ℕ} {m : Fin r → ℕ}
    (A : Matrix (Fin t) (Fin r) R) (B : ∀ a : Fin r, Matrix (Fin s) (Fin (m a)) R) :
    Matrix (Fin (t * s)) (Fin (∑ a : Fin r, m a)) R :=
  Matrix.reindex finProdFinEquiv finSigmaFinEquiv
    ((A ⊗ₖ (1 : Matrix (Fin s) (Fin s) R)) * blockDiagProd B)

@[simp] theorem kroneckerMulBlockDiag_apply_equiv {R : Type*} [Semiring R] {t r s : ℕ}
    {m : Fin r → ℕ} (A : Matrix (Fin t) (Fin r) R) (B : ∀ a : Fin r, Matrix (Fin s) (Fin (m a)) R)
    (i : Fin t) (u : Fin s) (a : Fin r) (j : Fin (m a)) :
    kroneckerMulBlockDiag A B (finProdFinEquiv (i, u)) (finSigmaFinEquiv ⟨a, j⟩) =
      A i a * B a u j := by
  simp only [kroneckerMulBlockDiag, Matrix.reindex_apply, Matrix.submatrix_apply,
    finProdFinEquiv.symm_apply_apply, finSigmaFinEquiv.symm_apply_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, blockDiagProd, id_eq,
    Equiv.sigmaEquivProd_symm_apply, Matrix.blockDiagonal'_apply']
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single u]
    · simp
    · exact fun v _ hvu ↦ by simp [Ne.symm hvu]
    · exact fun hu ↦ absurd (Finset.mem_univ u) hu
  · exact fun b _ hba ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hba]
  · exact fun ha ↦ absurd (Finset.mem_univ a) ha

/-- Square product `(A ⊗ₖ I_s) * diag(R_1, ..., R_t)` reindexed to `Fin (t * s)`. -/
@[expose] def kroneckerBlockDiagMul {R : Type*} [Semiring R] {t s : ℕ}
    (A : Matrix (Fin t) (Fin t) R) (B : Fin t → Matrix (Fin s) (Fin s) R) :
    Matrix (Fin (t * s)) (Fin (t * s)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv ((A ⊗ₖ (1 : Matrix (Fin s) (Fin s) R)) *
    Matrix.reindex (Equiv.sigmaEquivProd _ _) (Equiv.sigmaEquivProd _ _) (Matrix.blockDiagonal' B))

@[simp] theorem kroneckerBlockDiagMul_apply_equiv {R : Type*} [Semiring R] {t s : ℕ}
    (A : Matrix (Fin t) (Fin t) R) (B : Fin t → Matrix (Fin s) (Fin s) R)
    (i : Fin t) (u : Fin s) (q : Fin t) (v : Fin s) :
    kroneckerBlockDiagMul A B (finProdFinEquiv (i, u)) (finProdFinEquiv (q, v)) =
      A i q * B q u v := by
  rw [← kroneckerMulBlockDiag_apply_equiv A B i u q v]
  simp [kroneckerBlockDiagMul, kroneckerMulBlockDiag, blockDiagProd, Matrix.mul_apply]

/-- If `A` is invertible of size `t × t` and each `B i` is invertible of size `s × s`, then the
product `(A ⊗ₖ I_s) * diag(B_1, ..., B_t)` on `Fin t × Fin s` is invertible. -/
theorem isUnit_kronecker_one_mul_blockDiagonal {F : Type*} [Field F] {t s : ℕ}
    {A : Matrix (Fin t) (Fin t) F} (hA : IsUnit A)
    {B : Fin t → Matrix (Fin s) (Fin s) F} (hB : ∀ i, IsUnit (B i)) :
    IsUnit ((A ⊗ₖ (1 : Matrix (Fin s) (Fin s) F)) *
      Matrix.reindex (Equiv.sigmaEquivProd (Fin t) (Fin s))
        (Equiv.sigmaEquivProd (Fin t) (Fin s)) (Matrix.blockDiagonal' B)) := by
  refine IsUnit.mul (isUnit_kronecker_one hA s) ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, Matrix.det_blockDiagonal',
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (B i)).mp (hB i))

/-- Reindexed square invertibility: if `A` and every block `B i` are invertible, then
`kroneckerBlockDiagMul A B` on `Fin (t * s)` is invertible. -/
theorem isUnit_kroneckerBlockDiagMul {F : Type*} [Field F] {t s : ℕ}
    {A : Matrix (Fin t) (Fin t) F} (hA : IsUnit A)
    {B : Fin t → Matrix (Fin s) (Fin s) F} (hB : ∀ i, IsUnit (B i)) :
    IsUnit (kroneckerBlockDiagMul A B) :=
  (Matrix.isUnit_submatrix_equiv finProdFinEquiv.symm finProdFinEquiv.symm).mpr
    (isUnit_kronecker_one_mul_blockDiagonal hA hB)

/-! ### Section 5.1: Field-size bound and smallest prime power -/

/-- Maximum child count `r_v` over all internal gates `.gate t ts` of `T` with `t ≠ 1` (`0` if all
internal gates have unit threshold or `T` is a leaf). -/
@[expose] def AccessTree.maxNonUnitChildren {P : Type*} : AccessTree P → ℕ
  | .leaf _ => 0
  | .gate t ts => max (if t = 1 then 0 else ts.length) (maxNonUnitList ts)
where
  /-- Maximum of `maxNonUnitChildren` across a list of child subtrees. -/
  maxNonUnitList : List (AccessTree P) → ℕ
    | [] => 0
    | T :: ts => max T.maxNonUnitChildren (maxNonUnitList ts)

@[simp] theorem AccessTree.maxNonUnitChildren_leaf {P : Type*} (p : P) :
    (AccessTree.leaf p).maxNonUnitChildren = 0 := rfl
@[simp] theorem AccessTree.maxNonUnitChildren_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).maxNonUnitChildren =
      max (if t = 1 then 0 else ts.length)
        (ts.foldr (fun T acc ↦ max T.maxNonUnitChildren acc) 0) := by
  suffices AccessTree.maxNonUnitChildren.maxNonUnitList ts =
      ts.foldr (fun T acc ↦ max T.maxNonUnitChildren acc) 0 by
    simp [AccessTree.maxNonUnitChildren, this]
  induction ts with
  | nil => rfl
  | cons T ts ih => simp [AccessTree.maxNonUnitChildren.maxNonUnitList, ih]

/-- Every child subtree of `.gate t ts` has `maxNonUnitChildren` bounded by that of the parent. -/
theorem AccessTree.maxNonUnitChildren_le_gate_of_mem {P : Type*} {t : ℕ}
    {ts : List (AccessTree P)} {T : AccessTree P} (hT : T ∈ ts) :
    T.maxNonUnitChildren ≤ (AccessTree.gate t ts).maxNonUnitChildren := by
  rw [maxNonUnitChildren_gate]; refine le_trans ?_ (le_max_right _ _)
  induction ts with
  | nil => cases hT
  | cons T₀ ts ih =>
    exact (List.mem_cons.mp hT).elim (fun h ↦ h ▸ le_max_left _ _)
      (fun h ↦ (ih h).trans (le_max_right _ _))

/-- At any internal gate `.gate t ts` with `t ≠ 1`, `ts.length ≤ maxNonUnitChildren`. -/
theorem AccessTree.length_le_maxNonUnitChildren_of_ne_one {P : Type*} {t : ℕ}
    (ts : List (AccessTree P)) (ht : t ≠ 1) :
    ts.length ≤ (AccessTree.gate t ts).maxNonUnitChildren := by
  rw [maxNonUnitChildren_gate]; simp [ht]

/-- Lower bound `max 2 (max_{t_v ≠ 1} r_v)` on the finite-field order required on `T`. -/
@[expose] def AccessTree.minFieldSize {P : Type*} (T : AccessTree P) : ℕ :=
  max 2 T.maxNonUnitChildren
theorem AccessTree.two_le_minFieldSize {P : Type*} (T : AccessTree P) : 2 ≤ T.minFieldSize :=
  le_max_left 2 T.maxNonUnitChildren
theorem AccessTree.maxNonUnitChildren_le_minFieldSize {P : Type*} (T : AccessTree P) :
    T.maxNonUnitChildren ≤ T.minFieldSize := le_max_right 2 T.maxNonUnitChildren

/-- Existence of a prime power `2 ^ max 1 B` at least `B`. -/
theorem exists_isPrimePow_ge (B : ℕ) : ∃ q : ℕ, IsPrimePow q ∧ B ≤ q :=
  ⟨2 ^ max 1 B, Nat.prime_two.isPrimePow.pow (by omega),
    B.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (le_max_right 1 B))⟩

/-- Smallest prime power `q ≥ B`. -/
@[expose] noncomputable def smallestPrimePowGe (B : ℕ) : ℕ :=
  @Nat.find (fun q : ℕ ↦ IsPrimePow q ∧ B ≤ q) (Classical.decPred _) (exists_isPrimePow_ge B)
theorem isPrimePow_smallestPrimePowGe (B : ℕ) : IsPrimePow (smallestPrimePowGe B) :=
  (@Nat.find_spec (fun q : ℕ ↦ IsPrimePow q ∧ B ≤ q) (Classical.decPred _)
    (exists_isPrimePow_ge B)).1
theorem le_smallestPrimePowGe (B : ℕ) : B ≤ smallestPrimePowGe B :=
  (@Nat.find_spec (fun q : ℕ ↦ IsPrimePow q ∧ B ≤ q) (Classical.decPred _)
    (exists_isPrimePow_ge B)).2
theorem smallestPrimePowGe_le {B q : ℕ} (hq : IsPrimePow q) (hBq : B ≤ q) :
    smallestPrimePowGe B ≤ q :=
  @Nat.find_min' (fun q : ℕ ↦ IsPrimePow q ∧ B ≤ q) (Classical.decPred _)
    (exists_isPrimePow_ge B) q ⟨hq, hBq⟩
@[simp] theorem smallestPrimePowGe_eq_of_isPrimePow {B : ℕ} (hB : IsPrimePow B) :
    smallestPrimePowGe B = B :=
  le_antisymm (smallestPrimePowGe_le hB le_rfl) (le_smallestPrimePowGe B)

/-- Smallest prime-power field order `q ≥ T.minFieldSize` selected for an access tree `T`. -/
@[expose] noncomputable def AccessTree.minPrimePowFieldSize {P : Type*} (T : AccessTree P) : ℕ :=
  smallestPrimePowGe T.minFieldSize
theorem AccessTree.isPrimePow_minPrimePowFieldSize {P : Type*} (T : AccessTree P) :
    IsPrimePow T.minPrimePowFieldSize := isPrimePow_smallestPrimePowGe T.minFieldSize
theorem AccessTree.minFieldSize_le_minPrimePowFieldSize {P : Type*} (T : AccessTree P) :
    T.minFieldSize ≤ T.minPrimePowFieldSize := le_smallestPrimePowGe T.minFieldSize
theorem AccessTree.minPrimePowFieldSize_le {P : Type*} (T : AccessTree P) {q : ℕ}
    (hq : IsPrimePow q) (hTq : T.minFieldSize ≤ q) : T.minPrimePowFieldSize ≤ q :=
  smallestPrimePowGe_le hq hTq

/-! ### Section 5.1: Recursive matrix dimensions, Vandermonde steps, and generator construction -/

/-- Recursive row count `k_T` produced on an access tree `T`: `1` at a leaf and `t * λ` at an
internal gate `.gate t ts` where `λ` is the least common multiple of the child row counts. -/
@[expose] def matrixRows {P : Type*} : AccessTree P → ℕ
  | .leaf _ => 1
  | .gate t ts => t * lcmRows ts
where
  /-- Least common multiple of `matrixRows` across a list of child subtrees. -/
  lcmRows : List (AccessTree P) → ℕ
    | [] => 1
    | T :: ts => Nat.lcm (matrixRows T) (lcmRows ts)

/-- Least common multiple `λ = lcm_{T ∈ ts} k_T` of child subtree row counts. -/
@[expose] def childRowLcm {P : Type*} (ts : List (AccessTree P)) : ℕ :=
  ts.foldr (fun T acc ↦ Nat.lcm (matrixRows T) acc) 1
private lemma lcmRows_eq_childRowLcm {P : Type*} (ts : List (AccessTree P)) :
    matrixRows.lcmRows ts = childRowLcm ts := by
  induction ts with
  | nil => rfl
  | cons T ts ih => simp [matrixRows.lcmRows, childRowLcm, ih]

@[simp] theorem matrixRows_leaf {P : Type*} (p : P) : matrixRows (.leaf p) = 1 := rfl
@[simp] theorem matrixRows_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    matrixRows (.gate t ts) = t * childRowLcm ts := by rw [matrixRows, lcmRows_eq_childRowLcm]
theorem matrixRows_gate_comm {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    matrixRows (.gate t ts) = childRowLcm ts * t := by rw [matrixRows_gate, Nat.mul_comm]
theorem matrixRows_dvd_childRowLcm {P : Type*} {T : AccessTree P} {ts : List (AccessTree P)}
    (hT : T ∈ ts) : matrixRows T ∣ childRowLcm ts := by
  induction ts with
  | nil => cases hT
  | cons T₀ ts ih =>
    exact (List.mem_cons.mp hT).elim (fun h ↦ h ▸ Nat.dvd_lcm_left _ _)
      (fun h ↦ dvd_trans (ih h) (Nat.dvd_lcm_right _ _))
theorem matrixRows_mul_div_childRowLcm {P : Type*} {T : AccessTree P} {ts : List (AccessTree P)}
    (hT : T ∈ ts) : matrixRows T * (childRowLcm ts / matrixRows T) = childRowLcm ts :=
  Nat.mul_div_cancel' (matrixRows_dvd_childRowLcm hT)
theorem childRowLcm_pos {P : Type*} {ts : List (AccessTree P)}
    (hpos : ∀ T ∈ ts, 0 < matrixRows T) : 0 < childRowLcm ts := by
  induction ts with
  | nil => simp [childRowLcm]
  | cons T₀ ts ih =>
    exact Nat.lcm_pos (hpos T₀ List.mem_cons_self)
      (ih fun T hT ↦ hpos T (List.mem_cons_of_mem _ hT))

/-- Every valid access tree has strictly positive row count `0 < matrixRows T`. -/
theorem matrixRows_pos {P : Type*} {T : AccessTree P} (hT : T.IsValid) : 0 < matrixRows T := by
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    rw [AccessTree.isValid_gate] at hT; rcases hT with ⟨ht1, _, hValid⟩; rw [matrixRows_gate]
    exact Nat.mul_pos (by omega) (childRowLcm_pos fun T hTm ↦ ih T hTm (hValid T hTm))

/-- Recursive column count `ν_T` produced on an access tree `T`: `1` at a leaf and
`∑ a, ν_a * (λ / k_a)` across the children of `.gate t ts`. -/
@[expose] def matrixCols {P : Type*} : AccessTree P → ℕ
  | .leaf _ => 1
  | .gate _ ts => sumCols (matrixRows.lcmRows ts) ts
where
  /-- Sum of `matrixCols T * (lam / matrixRows T)` across child subtrees `ts`. -/
  sumCols (lam : ℕ) : List (AccessTree P) → ℕ
    | [] => 0
    | T :: ts => matrixCols T * (lam / matrixRows T) + sumCols lam ts

@[simp] theorem matrixCols_leaf {P : Type*} (p : P) : matrixCols (.leaf p) = 1 := rfl
@[simp] theorem matrixCols_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    matrixCols (.gate t ts) =
      ∑ a : Fin ts.length, matrixCols ts[a] * (childRowLcm ts / matrixRows ts[a]) := by
  rw [matrixCols, lcmRows_eq_childRowLcm]; generalize childRowLcm ts = lam
  induction ts with
  | nil => simp [matrixCols.sumCols]
  | cons T ts ih =>
    rw [matrixCols.sumCols, ih]; symm
    exact Fin.sum_univ_succ fun a : Fin (ts.length + 1) ↦
      matrixCols (T :: ts)[a] * (lam / matrixRows (T :: ts)[a])
theorem matrixCols_gate_comm {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    matrixCols (.gate t ts) =
      ∑ a : Fin ts.length, (childRowLcm ts / matrixRows ts[a]) * matrixCols ts[a] := by
  rw [matrixCols_gate]; exact Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _

/-- Step Vandermonde matrix of size `t × r` over `F`: the all-ones `1 × r` Vandermonde matrix when
`t = 1`, and `TauCeti.grsVandermonde (emb r hr) 1 t` when `t ≠ 1`. -/
@[expose] def stepVandermonde {F : Type*} [Field F] {B : ℕ} (t r : ℕ)
    (emb : ∀ m ≤ B, Fin m ↪ F) (hr : t ≠ 1 → r ≤ B) : Matrix (Fin t) (Fin r) F :=
  if ht : t = 1 then Matrix.of fun _ _ ↦ 1 else TauCeti.grsVandermonde (emb r (hr ht)) 1 t

/-- Every `t × t` column submatrix of `stepVandermonde t r emb hr` along `e : Fin t ↪ Fin r` is
invertible. -/
theorem isUnit_stepVandermonde_submatrix {F : Type*} [Field F] {B : ℕ} {t r : ℕ}
    (emb : ∀ m ≤ B, Fin m ↪ F) (hr : t ≠ 1 → r ≤ B) (e : Fin t ↪ Fin r) :
    IsUnit ((stepVandermonde t r emb hr).submatrix id e) := by
  unfold stepVandermonde; split_ifs with ht
  · subst ht
    have hEq : (Matrix.of (fun (_ : Fin 1) (_ : Fin r) ↦ (1 : F))).submatrix id e = 1 := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hEq]; exact isUnit_one
  · let α : Fin t → F := fun q ↦ emb r (hr ht) (e q)
    have hSub : (TauCeti.grsVandermonde (emb r (hr ht)) 1 t).submatrix id e =
        (Matrix.vandermonde α)ᵀ := by
      ext i q; simp [TauCeti.grsVandermonde_apply, Matrix.vandermonde, α]
    rw [hSub, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ((emb r (hr ht)).injective.comp e.injective)

/-- Recursive column-to-node labeling `ϕ_T : Fin (matrixCols T) → P` replicating each child label
`α_a = λ / k_a` times and concatenating across child subtrees. -/
@[expose] def matrixColAssign {P : Type*} (T : AccessTree P) : Fin (matrixCols T) → P :=
  match T with
  | .leaf p => fun _ ↦ p
  | .gate t ts =>
    let blockCols : Fin ts.length → ℕ :=
      fun a ↦ matrixCols ts[a] * (childRowLcm ts / matrixRows ts[a])
    fun j ↦
      let aj := finSigmaFinEquiv (n := blockCols).symm (Fin.cast (matrixCols_gate t ts) j)
      matrixColAssign ts[aj.1] (finProdFinEquiv.symm aj.2).1
termination_by sizeOf T
decreasing_by
  have hmem := List.sizeOf_lt_of_mem (List.getElem_mem
    (finSigmaFinEquiv.symm (Fin.cast (matrixCols_gate t ts) j)).1.isLt)
  simp only [Fin.getElem_fin, AccessTree.gate.sizeOf_spec] at hmem ⊢; omega

@[simp] theorem matrixColAssign_leaf {P : Type*} (p : P) (j : Fin (matrixCols (.leaf p))) :
    matrixColAssign (.leaf p) j = p := by rw [matrixColAssign]
@[simp] theorem matrixColAssign_gate_block {P : Type*} (t : ℕ) (ts : List (AccessTree P))
    (a : Fin ts.length) (c : Fin (matrixCols ts[a.1]))
    (z : Fin (childRowLcm ts / matrixRows ts[a.1])) :
    matrixColAssign (.gate t ts)
      (Fin.cast (matrixCols_gate t ts).symm
        (finSigmaFinEquiv (n := fun b : Fin ts.length ↦
          matrixCols ts[b.1] * (childRowLcm ts / matrixRows ts[b.1]))
          ⟨a, finProdFinEquiv (c, z)⟩)) = matrixColAssign ts[a.1] c := by
  let f : (b : Fin ts.length) × Fin (matrixCols ts[b] * (childRowLcm ts / matrixRows ts[b])) → P :=
    fun p ↦ matrixColAssign ts[p.1] (finProdFinEquiv.symm p.2).1
  have hStep : matrixColAssign (.gate t ts)
      (Fin.cast (matrixCols_gate t ts).symm (finSigmaFinEquiv ⟨a, finProdFinEquiv (c, z)⟩)) =
      f ⟨a, finProdFinEquiv (c, z)⟩ := by
    (conv_lhs => rw [matrixColAssign]); exact congrArg f (by simp)
  rw [hStep]; dsimp [f]; rw [finProdFinEquiv.symm_apply_apply]

/-- Recursive Kronecker–Vandermonde generator matrix `M_T : Matrix (Fin k_T) (Fin ν_T) F`
constructed on an access tree `T` using evaluation-point embeddings `emb`. -/
@[expose] def matrixGenerator {F P : Type*} [Field F] (T : AccessTree P)
    (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) :
    Matrix (Fin (matrixRows T)) (Fin (matrixCols T)) F :=
  match T with
  | .leaf _ => Matrix.of fun _ _ ↦ 1
  | .gate t ts =>
    let lam := childRowLcm ts
    let blockCols : Fin ts.length → ℕ := fun a ↦ matrixCols ts[a] * (lam / matrixRows ts[a])
    let R : ∀ a : Fin ts.length, Matrix (Fin lam) (Fin (blockCols a)) F := fun a ↦
      let Ma := matrixGenerator ts[a] (fun r hr ↦ emb r
        (hr.trans (AccessTree.maxNonUnitChildren_le_gate_of_mem (List.getElem_mem a.isLt))))
      let hka : matrixRows ts[a] * (lam / matrixRows ts[a]) = lam :=
        matrixRows_mul_div_childRowLcm (List.getElem_mem a.isLt)
      (kroneckerIdFin Ma (lam / matrixRows ts[a])).submatrix (Fin.cast hka.symm) id
    let A := stepVandermonde t ts.length emb (AccessTree.length_le_maxNonUnitChildren_of_ne_one ts)
    (kroneckerMulBlockDiag A R).submatrix
      (Fin.cast (matrixRows_gate t ts)) (Fin.cast (matrixCols_gate t ts))
termination_by sizeOf T
decreasing_by
  have hmem := List.sizeOf_lt_of_mem (List.getElem_mem a.isLt)
  simp only [Fin.getElem_fin, AccessTree.gate.sizeOf_spec] at hmem ⊢; omega

@[simp] theorem matrixGenerator_leaf_apply {F P : Type*} [Field F] (p : P)
    (emb : ∀ r ≤ (AccessTree.leaf p).maxNonUnitChildren, Fin r ↪ F)
    (i : Fin (matrixRows (.leaf p))) (j : Fin (matrixCols (.leaf p))) :
    matrixGenerator (.leaf p) emb i j = 1 := by rw [matrixGenerator]; rfl
theorem matrixGenerator_gate_apply {F P : Type*} [Field F] (t : ℕ) (ts : List (AccessTree P))
    (emb : ∀ r ≤ (AccessTree.gate t ts).maxNonUnitChildren, Fin r ↪ F)
    (i : Fin t) (u : Fin (childRowLcm ts)) (a : Fin ts.length)
    (j : Fin (matrixCols ts[a] * (childRowLcm ts / matrixRows ts[a]))) :
    matrixGenerator (.gate t ts) emb
      (Fin.cast (matrixRows_gate t ts).symm (finProdFinEquiv (i, u)))
      (Fin.cast (matrixCols_gate t ts).symm
        (finSigmaFinEquiv (n := fun b : Fin ts.length ↦
          matrixCols ts[b] * (childRowLcm ts / matrixRows ts[b])) ⟨a, j⟩)) =
      stepVandermonde t ts.length emb (AccessTree.length_le_maxNonUnitChildren_of_ne_one ts) i a *
        kroneckerIdFin
          (matrixGenerator ts[a] (fun r hr ↦ emb r
            (hr.trans (AccessTree.maxNonUnitChildren_le_gate_of_mem (List.getElem_mem a.isLt)))))
          (childRowLcm ts / matrixRows ts[a])
          (Fin.cast (matrixRows_mul_div_childRowLcm (List.getElem_mem a.isLt)).symm u) j := by
  conv_lhs => rw [matrixGenerator]
  simp only [Matrix.submatrix_apply, Fin.cast_cast, Fin.cast_eq_self,
    kroneckerMulBlockDiag_apply_equiv, id_eq]

/-- Output 4-tuple `(M_T, ν_T, k_T, L_T)` produced by the recursive matrix construction. -/
structure MatrixConstructionOutput (F P : Type*) where
  /-- Number of columns `ν_T` of `M_T`. -/
  cols : ℕ
  /-- Number of rows `k_T` of `M_T`. -/
  rows : ℕ
  /-- The `k_T × ν_T` generator matrix `M_T`. -/
  matrix : Matrix (Fin rows) (Fin cols) F
  /-- Column-to-node labeling `L_T : Fin ν_T → P`. -/
  colAssign : Fin cols → P

/-- Recursive tuple constructor packaging `(M_T, ν_T, k_T, L_T)` for an access tree `T`. -/
@[expose] def matrixBuild {F P : Type*} [Field F] (T : AccessTree P)
    (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) : MatrixConstructionOutput F P :=
  ⟨matrixCols T, matrixRows T, matrixGenerator T emb, matrixColAssign T⟩

/-! ### Section 5.2: Theorem 4 (completeness of the matrix construction) -/

/-- Any `k × ι` matrix over a field admitting an invertible `k × k` column submatrix has full row
rank `k`. -/
theorem rank_eq_of_isUnit_submatrix_col {F ι : Type*} [Field F] [Fintype ι] {k : ℕ}
    (M : Matrix (Fin k) ι F) (e : Fin k → ι) (hS : IsUnit (M.submatrix id e)) : M.rank = k := by
  classical
  let S : Matrix (Fin k) (Fin k) F := M.submatrix id e
  have hli : LinearIndependent F S.col := (isUnit_iff_linearIndependent_col S).mp hS
  have hub : M.rank ≤ k := M.rank_transpose ▸ Mᵀ.rank_le_card_width.trans_eq (Fintype.card_fin k)
  have hspan : Submodule.span F (Set.range S.col) ≤ Submodule.span F (Set.range M.col) :=
    Submodule.span_mono fun _ ⟨c, hc⟩ ↦ hc ▸ ⟨e c, rfl⟩
  refine le_antisymm hub ?_
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = Module.finrank F (Submodule.span F (Set.range S.col)) := (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank F (Submodule.span F (Set.range M.col)) := Submodule.finrank_mono hspan
    _ = Mᵀ.rank := Mᵀ.rank_eq_finrank_span_row.symm
    _ = M.rank := M.rank_transpose

private lemma exists_finProdFinEquiv {a b : ℕ} (x : Fin (a * b)) :
    ∃ (p : Fin a) (q : Fin b), x = finProdFinEquiv (p, q) :=
  ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2,
    (finProdFinEquiv.apply_symm_apply x).symm⟩

/-- Whenever a node set `B` satisfies a valid access tree `T`, `matrixGenerator T emb` contains an
invertible `k_T × k_T` column submatrix whose columns are all assigned to nodes in `B`. -/
theorem exists_isUnit_submatrix_of_satisfies {F P : Type*} [Field F] {T : AccessTree P}
    (hT : T.IsValid) (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) {B : Set P}
    (hSat : T.Satisfies B) :
    ∃ colEmb : Fin (matrixRows T) ↪ Fin (matrixCols T),
      (∀ i, matrixColAssign T (colEmb i) ∈ B) ∧
        IsUnit ((matrixGenerator T emb).submatrix id colEmb) := by
  induction T using AccessTree.induct with
  | leaf p =>
    rw [AccessTree.satisfies_leaf] at hSat
    refine ⟨(finCongr rfl).toEmbedding, fun _ ↦ by rwa [matrixColAssign_leaf], ?_⟩
    have hSub : Subsingleton (Fin (matrixRows (.leaf p))) :=
      show Subsingleton (Fin 1) from inferInstance
    convert isUnit_one (M := Matrix (Fin (matrixRows (.leaf p))) (Fin (matrixRows (.leaf p))) F)
    ext i j; rw [Matrix.submatrix_apply, id_eq, matrixGenerator_leaf_apply,
      Subsingleton.elim i j, Matrix.one_apply_eq]
  | gate t ts ih =>
    rw [AccessTree.isValid_gate] at hT; rcases hT with ⟨_, _, hValid⟩
    rw [AccessTree.satisfies_gate] at hSat; rcases hSat with ⟨J, hJc, hJ⟩
    let eJ : Fin t ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJc)).symm
    let childEmb : ∀ a : Fin ts.length, ∀ r ≤ ts[a].maxNonUnitChildren, Fin r ↪ F := fun a r hr ↦
      emb r (hr.trans (AccessTree.maxNonUnitChildren_le_gate_of_mem (List.getElem_mem a.isLt)))
    choose subEmb hSubMem hSubUnit using fun q : Fin t ↦
      ih ts[(eJ q).1] (List.getElem_mem _) (hValid ts[(eJ q).1] (List.getElem_mem _))
        (childEmb (eJ q).1) (hJ (eJ q).1 (eJ q).2)
    let lam := childRowLcm ts
    let α : Fin ts.length → ℕ := fun a ↦ lam / matrixRows ts[a]
    let blockCols : Fin ts.length → ℕ := fun a ↦ matrixCols ts[a] * α a
    have hka : ∀ a : Fin ts.length, matrixRows ts[a] * α a = lam :=
      fun a ↦ matrixRows_mul_div_childRowLcm (List.getElem_mem a.isLt)
    let liftCol : ∀ q : Fin t, Fin lam ↪ Fin (blockCols (eJ q).1) := fun q ↦
      (finCongr (hka (eJ q).1).symm).toEmbedding.trans <| finProdFinEquiv.symm.toEmbedding.trans <|
        ((subEmb q).prodMap (Function.Embedding.refl _)).trans finProdFinEquiv.toEmbedding
    let rawEmb : Fin (t * lam) → Fin (matrixCols (.gate t ts)) := fun w ↦
      let qu := finProdFinEquiv.symm w
      Fin.cast (matrixCols_gate t ts).symm
        (finSigmaFinEquiv (n := blockCols) ⟨(eJ qu.1).1, liftCol qu.1 qu.2⟩)
    have hRawInj : Function.Injective rawEmb := fun w₁ w₂ hw ↦ by
      have hsig := finSigmaFinEquiv.injective (Fin.cast_injective _ hw)
      rcases h₁ : finProdFinEquiv.symm w₁ with ⟨q₁, u₁⟩
      rcases h₂ : finProdFinEquiv.symm w₂ with ⟨q₂, u₂⟩; rw [h₁, h₂] at hsig
      obtain rfl : q₁ = q₂ := eJ.injective (Subtype.ext (congrArg Sigma.fst hsig))
      obtain rfl : u₁ = u₂ := (liftCol q₁).injective (eq_of_heq (Sigma.ext_iff.mp hsig).2)
      exact finProdFinEquiv.symm.injective (h₁.trans h₂.symm)
    let gateEmb : Fin (matrixRows (.gate t ts)) ↪ Fin (matrixCols (.gate t ts)) :=
      ⟨fun w ↦ rawEmb (Fin.cast (matrixRows_gate t ts) w), hRawInj.comp (Fin.cast_injective _)⟩
    have hlift : ∀ (q : Fin t) (u : Fin lam) c z,
        Fin.cast (hka (eJ q).1).symm u = finProdFinEquiv (c, z) →
        liftCol q u = finProdFinEquiv (subEmb q c, z) := fun q u c z hcz ↦ by
      dsimp [liftCol]; rw [finCongr_apply, hcz, finProdFinEquiv.symm_apply_apply]; rfl
    refine ⟨gateEmb, fun w ↦ ?_, ?_⟩
    · obtain ⟨q, u, hqu⟩ := exists_finProdFinEquiv (Fin.cast (matrixRows_gate t ts) w)
      obtain ⟨c, z, hcz⟩ := exists_finProdFinEquiv (Fin.cast (hka (eJ q).1).symm u)
      have hEq : gateEmb w = Fin.cast (matrixCols_gate t ts).symm
          (finSigmaFinEquiv (n := blockCols) ⟨(eJ q).1, finProdFinEquiv (subEmb q c, z)⟩) := by
        dsimp [gateEmb, rawEmb]; rw [hqu, finProdFinEquiv.symm_apply_apply, hlift q u c z hcz]
      rw [hEq, matrixColAssign_gate_block]; exact hSubMem q c
    · let R' : Fin t → Matrix (Fin lam) (Fin lam) F := fun q ↦
        Matrix.reindex (finProdFinEquiv.trans (finCongr (hka (eJ q).1)))
          (finProdFinEquiv.trans (finCongr (hka (eJ q).1)))
          (((matrixGenerator ts[(eJ q).1] (childEmb (eJ q).1)).submatrix id (subEmb q)) ⊗ₖ
            (1 : Matrix (Fin (α (eJ q).1)) (Fin (α (eJ q).1)) F))
      have hR' : ∀ q : Fin t, IsUnit (R' q) := fun q ↦
        (Matrix.isUnit_submatrix_equiv _ _).mpr (isUnit_kronecker_one (hSubUnit q) _)
      let subStepEmb : Fin t ↪ Fin ts.length := eJ.toEmbedding.trans (Function.Embedding.subtype _)
      let hBound := AccessTree.length_le_maxNonUnitChildren_of_ne_one (t := t) ts
      let A' : Matrix (Fin t) (Fin t) F :=
        (stepVandermonde t ts.length emb hBound).submatrix id subStepEmb
      have hSubEq : (matrixGenerator (.gate t ts) emb).submatrix id gateEmb =
          (kroneckerBlockDiagMul A' R').submatrix
            (Fin.cast (matrixRows_gate t ts)) (Fin.cast (matrixRows_gate t ts)) := by
        ext w₁ w₂
        obtain ⟨i, u, hw₁⟩ := exists_finProdFinEquiv (Fin.cast (matrixRows_gate t ts) w₁)
        obtain ⟨q, v, hw₂⟩ := exists_finProdFinEquiv (Fin.cast (matrixRows_gate t ts) w₂)
        have hw₁' : w₁ = Fin.cast (matrixRows_gate t ts).symm (finProdFinEquiv (i, u)) := by
          rw [← hw₁]; simp
        have hg₂ : gateEmb w₂ = Fin.cast (matrixCols_gate t ts).symm
            (finSigmaFinEquiv (n := blockCols) ⟨(eJ q).1, liftCol q v⟩) := by
          dsimp [gateEmb, rawEmb]; rw [hw₂, finProdFinEquiv.symm_apply_apply]
        obtain ⟨c₁, z₁, hu₁⟩ := exists_finProdFinEquiv (Fin.cast (hka (eJ q).1).symm u)
        obtain ⟨c₂, z₂, hv₂⟩ := exists_finProdFinEquiv (Fin.cast (hka (eJ q).1).symm v)
        have hR'_apply : kroneckerIdFin (matrixGenerator ts[(eJ q).1] (childEmb (eJ q).1))
            (α (eJ q).1) (Fin.cast (hka (eJ q).1).symm u) (liftCol q v) = R' q u v := by
          have hR'def : R' q u v =
              (((matrixGenerator ts[(eJ q).1] (childEmb (eJ q).1)).submatrix id (subEmb q)) ⊗ₖ
                (1 : Matrix (Fin (α (eJ q).1)) (Fin (α (eJ q).1)) F))
                (finProdFinEquiv.symm (Fin.cast (hka (eJ q).1).symm u))
                (finProdFinEquiv.symm (Fin.cast (hka (eJ q).1).symm v)) := rfl
          rw [hlift q v c₂ z₂ hv₂, hu₁, kroneckerIdFin_finProdFinEquiv, hR'def, hu₁, hv₂,
            finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]; rfl
        calc (matrixGenerator (.gate t ts) emb).submatrix id gateEmb w₁ w₂
            = matrixGenerator (.gate t ts) emb
                (Fin.cast (matrixRows_gate t ts).symm (finProdFinEquiv (i, u)))
                (Fin.cast (matrixCols_gate t ts).symm
                  (finSigmaFinEquiv (n := blockCols) ⟨(eJ q).1, liftCol q v⟩)) := by
              simp only [Matrix.submatrix_apply, id_eq, hg₂, hw₁']
          _ = stepVandermonde t ts.length emb hBound i (eJ q).1 * R' q u v := by
              rw [matrixGenerator_gate_apply]; exact congrArg _ hR'_apply
          _ = (kroneckerBlockDiagMul A' R').submatrix
                (Fin.cast (matrixRows_gate t ts)) (Fin.cast (matrixRows_gate t ts)) w₁ w₂ := by
              simp [Matrix.submatrix_apply, hw₁, hw₂, A', subStepEmb]
      rw [hSubEq]; exact (Matrix.isUnit_submatrix_equiv (finCongr (matrixRows_gate t ts))
        (finCongr (matrixRows_gate t ts))).mpr
        (isUnit_kroneckerBlockDiagMul (isUnit_stepVandermonde_submatrix emb hBound subStepEmb) hR')

/-- Set-cardinality form of column linear independence: whenever `T.Satisfies B`, there is a subset
`Γ` of `k_T` columns assigned to `B` on which `(matrixGenerator T emb).col` is linearly
independent over `F`. -/
theorem exists_set_ncard_and_linearIndepOn_of_satisfies {F P : Type*} [Field F] {T : AccessTree P}
    (hT : T.IsValid) (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) {B : Set P}
    (hSat : T.Satisfies B) :
    ∃ Γ : Set (Fin (matrixCols T)), (∀ j ∈ Γ, matrixColAssign T j ∈ B) ∧
      Γ.ncard = matrixRows T ∧ LinearIndepOn F (matrixGenerator T emb).col Γ := by
  obtain ⟨colEmb, hMem, hUnit⟩ := exists_isUnit_submatrix_of_satisfies hT emb hSat
  refine ⟨Set.range colEmb, fun _ ⟨i, hi⟩ ↦ hi ▸ hMem i,
    by rw [Set.ncard_range_of_injective colEmb.injective, Nat.card_fin], ?_⟩
  let eRange := Equiv.ofInjective colEmb colEmb.injective
  have hEq : (fun j : Set.range colEmb ↦ (matrixGenerator T emb).col j.1) =
      ((matrixGenerator T emb).submatrix id colEmb).col ∘ eRange.symm := funext fun j ↦
    funext fun r ↦ congrArg (matrixGenerator T emb r)
      (congrArg Subtype.val (eRange.apply_symm_apply j)).symm
  change LinearIndependent F (fun j : Set.range colEmb ↦ (matrixGenerator T emb).col j.1)
  rw [hEq]; exact ((isUnit_iff_linearIndependent_col _).mp hUnit).comp eRange.symm
    eRange.symm.injective

/-- For every valid access tree `T`, `matrixGenerator T emb` has full row rank `matrixRows T`. -/
theorem rank_matrixGenerator {F P : Type*} [Field F] {T : AccessTree P} (hT : T.IsValid)
    (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) :
    (matrixGenerator T emb).rank = matrixRows T :=
  let ⟨colEmb, _, hUnit⟩ :=
    exists_isUnit_submatrix_of_satisfies hT emb (T.satisfies_univ_of_isValid hT)
  rank_eq_of_isUnit_submatrix_col (matrixGenerator T emb) colEmb hUnit

/-- The rows of `matrixGenerator T emb` are linearly independent over `F` for every valid `T`. -/
theorem linearIndependent_row_matrixGenerator {F P : Type*} [Field F] {T : AccessTree P}
    (hT : T.IsValid) (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) :
    LinearIndependent F (matrixGenerator T emb).row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact (Matrix.rank_eq_finrank_span_row (matrixGenerator T emb) ▸
    rank_matrixGenerator hT emb).symm

/-- Linear monotone erasure code `[matrixCols T, matrixRows T]` produced by the recursive
Kronecker–Vandermonde matrix construction on a valid access tree `T`. -/
@[expose] def matrixConstructionCode {F P : Type*} [Field F] (T : AccessTree P) (hT : T.IsValid)
    (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) :
    LinearMonotoneErasureCode F P (matrixRows T) (matrixCols T) :=
  ⟨matrixGenerator T emb, rank_matrixGenerator hT emb, matrixColAssign T⟩

/-- Every node subset `B ⊆ P` satisfying `T` is sufficient for `matrixConstructionCode T hT emb`. -/
theorem matrixConstructionCode_isSufficient_of_satisfies {F P : Type*} [Field F]
    {T : AccessTree P} (hT : T.IsValid) (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F)
    {B : Set P} (hSat : T.Satisfies B) :
    (matrixConstructionCode T hT emb).IsSufficient B := by
  rw [(matrixConstructionCode T hT emb).isSufficient_iff_rank_setSubmatrix_eq]
  obtain ⟨colEmb, hMem, hUnit⟩ := exists_isUnit_submatrix_of_satisfies hT emb hSat
  exact rank_eq_of_isUnit_submatrix_col
    ((matrixConstructionCode T hT emb).setSubmatrix B) (fun i ↦ ⟨colEmb i, hMem i⟩) hUnit

/-- Completeness of the recursive Kronecker–Vandermonde matrix construction: for any valid access
tree `T`, `matrixConstructionCode T hT emb` is complete for `T.toAccessStructure`. -/
theorem matrixConstructionCode_isComplete {F P : Type*} [Field F] {T : AccessTree P}
    (hT : T.IsValid) (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) :
    (matrixConstructionCode T hT emb).IsComplete T.toAccessStructure :=
  fun _ hA ↦ matrixConstructionCode_isSufficient_of_satisfies hT emb hA.prop

/-! ### Finite-field and smallest prime-power specializations -/

/-- Canonical family of evaluation-point embeddings `Fin r ↪ F` (`r ≤ B`) into any finite type `F`
with `B ≤ Nat.card F`. -/
noncomputable def fieldEmbSupplyOfCardGe {F : Type*} [Finite F] {B : ℕ}
    (hB : B ≤ Nat.card F) : ∀ r ≤ B, Fin r ↪ F :=
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : B ≤ Fintype.card F := Nat.card_eq_fintype_card (α := F) ▸ hB
  fun _ hr ↦ (Fin.castLEEmb (hr.trans hcard)).trans (Fintype.equivFin F).symm.toEmbedding

/-- Computable natural-cast evaluation-point embeddings `0, 1, ..., r - 1` into `ZMod p` when
`B ≤ p`. -/
@[expose] def zmodEmbSupply {p B : ℕ} (hB : B ≤ p) : ∀ r ≤ B, Fin r ↪ ZMod p :=
  fun _ hr ↦
    { toFun := fun i ↦ (i.1 : ZMod p)
      inj' := fun i j hij ↦ Fin.ext <| by
        have _ : NeZero p := ⟨by have := i.2; omega⟩
        have hval := congrArg ZMod.val hij
        rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 (hr.trans hB)),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 (hr.trans hB))] at hval }

/-- Specialization of `matrixConstructionCode` over any finite field `F` of cardinality at least
`T.minFieldSize`. -/
@[expose] noncomputable def matrixConstructionCodeOfCardGe {F P : Type*} [Field F] [Finite F]
    (T : AccessTree P) (hT : T.IsValid) (hF : T.minFieldSize ≤ Nat.card F) :
    LinearMonotoneErasureCode F P (matrixRows T) (matrixCols T) :=
  matrixConstructionCode T hT
    (fieldEmbSupplyOfCardGe (T.maxNonUnitChildren_le_minFieldSize.trans hF))

/-- Completeness of `matrixConstructionCodeOfCardGe` for `T.toAccessStructure`. -/
theorem matrixConstructionCodeOfCardGe_isComplete {F P : Type*} [Field F] [Finite F]
    {T : AccessTree P} (hT : T.IsValid) (hF : T.minFieldSize ≤ Nat.card F) :
    (matrixConstructionCodeOfCardGe T hT hF).IsComplete T.toAccessStructure :=
  matrixConstructionCode_isComplete hT _

/-- Prime-power decomposition `(p, e)` with `p ^ e = smallestPrimePowGe B`. -/
@[expose] noncomputable def primePowDecomp (B : ℕ) :
    {pe : ℕ × ℕ // pe.1.Prime ∧ 0 < pe.2 ∧ pe.1 ^ pe.2 = smallestPrimePowGe B} :=
  let h := (isPrimePow_nat_iff (smallestPrimePowGe B)).mp (isPrimePow_smallestPrimePowGe B)
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2⟩
/-- Primality typeclass witness for `(primePowDecomp B).1.1`. -/
instance instFactPrimeDecomp (B : ℕ) : Fact (primePowDecomp B).1.1.Prime := ⟨(primePowDecomp B).2.1⟩
/-- Canonical `GaloisField` of smallest prime-power order `q = T.minPrimePowFieldSize`. -/
abbrev MinPrimePowField {P : Type*} (T : AccessTree P) : Type :=
  GaloisField (primePowDecomp T.minFieldSize).1.1 (primePowDecomp T.minFieldSize).1.2
@[simp] theorem card_minPrimePowField {P : Type*} (T : AccessTree P) :
    Nat.card (MinPrimePowField T) = T.minPrimePowFieldSize := by
  rw [GaloisField.card _ _ (primePowDecomp T.minFieldSize).2.2.1.ne',
    (primePowDecomp T.minFieldSize).2.2.2]; rfl

/-- Unconditional `[matrixCols T, matrixRows T]`-linear monotone erasure code over the smallest
prime-power Galois field `MinPrimePowField T` of order `T.minPrimePowFieldSize`. -/
@[expose] noncomputable def minPrimePowMatrixCode {P : Type*} (T : AccessTree P) (hT : T.IsValid) :
    LinearMonotoneErasureCode (MinPrimePowField T) P (matrixRows T) (matrixCols T) :=
  matrixConstructionCodeOfCardGe T hT
    ((card_minPrimePowField T).symm ▸ T.minFieldSize_le_minPrimePowFieldSize)
/-- Completeness of `minPrimePowMatrixCode T hT` for `T.toAccessStructure`. -/
theorem minPrimePowMatrixCode_isComplete {P : Type*} {T : AccessTree P} (hT : T.IsValid) :
    (minPrimePowMatrixCode T hT).IsComplete T.toAccessStructure :=
  matrixConstructionCodeOfCardGe_isComplete hT
    ((card_minPrimePowField T).symm ▸ T.minFieldSize_le_minPrimePowFieldSize)
theorem matrixRows_le_matrixCols {P : Type*} {T : AccessTree P} (hT : T.IsValid) :
    matrixRows T ≤ matrixCols T := (minPrimePowMatrixCode T hT).k_le_m
theorem matrixCols_pos {P : Type*} {T : AccessTree P} (hT : T.IsValid) : 0 < matrixCols T :=
  lt_of_lt_of_le (matrixRows_pos hT) (matrixRows_le_matrixCols hT)

/-- Every nontrivial access structure `𝒜` over a finite node type `P` admits a valid access tree
`T` and a complete `[matrixCols T, matrixRows T]`-linear monotone erasure code over
`MinPrimePowField T` constructed by the recursive Kronecker–Vandermonde algorithm. -/
theorem exists_complete_linearMonotoneErasureCode_of_isNontrivialAccessStructure
    {P : Type*} [Finite P] {𝒜 : Set (Set P)} (h𝒜 : IsNontrivialAccessStructure 𝒜) :
    ∃ (T : AccessTree P) (hT : T.IsValid),
      T.toAccessStructure = 𝒜 ∧ (minPrimePowMatrixCode T hT).IsComplete 𝒜 := by
  obtain ⟨T, hT, rfl⟩ := exists_isValid_accessTree_eq h𝒜
  exact ⟨T, hT, rfl, minPrimePowMatrixCode_isComplete hT⟩

end Papers.arxiv_2605_22426

end
