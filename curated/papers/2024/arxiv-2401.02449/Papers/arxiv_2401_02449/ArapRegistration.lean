module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Unyi, "Gradient Calculations for
   Nonrigid Surface Registration", arXiv:2401.02449, https://arxiv.org/abs/2401.02449. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02449.ArapGradients
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# As-Rigid-As-Possible Nonrigid Surface Registration System

Formalization (under standard Lean axioms) of the `(6 + 6 * N) × (6 + 6 * N)` block linear
system for linearized as-rigid-as-possible (ARAP) surface registration in $\mathbb{R}^3$:
`(r, t, rloc, z)` packing/unpacking, literal vs. repaired ARAP matrices, symmetric weighting,
positive semidefiniteness, global optimality equivalence, a non-collinear 4-vertex tetrahedron
and compact 2-sphere global-minimizer counterexample to the literal paper diagonal sign, strict
positive definiteness and unique minimizer existence under local non-collinearity, and a 4-vertex
tetrahedron witness.

## Main declarations

- **Packing and unpacking**: `arapPackIdx`, `arapPack`, `arapUnpack`, `arapUnpack_arapPack`,
  `arapPack_arapUnpack`.
- **ARAP system matrices and right-hand sides**: `arapBlockMatrix`, `arapMatrixPaper`,
  `arapMatrixRepaired`, `arapWeightedMatrixRepaired`, `arapRhs`, `arapWeightedRhs`.
- **Stationarity, definiteness, optimality, and witnesses**: `arapMatrixRepaired_mulVec_eq_iff`,
  `arapWeightedMatrixRepaired_mulVec_eq_repaired_iff`, `arapWeightedMatrixRepaired_mulVec_eq_iff`,
  `isSymm_arapWeightedMatrixRepaired`, `dotProduct_arapWeightedMatrixRepaired_mulVec`,
  `posSemidef_arapWeightedMatrixRepaired`, `arapLinearizedObjective_sub_eq`,
  `isMinOn_arapLinearizedObjective_iff`, `arapArlocPaper_counterexample`,
  `posDef_arapWeightedMatrixRepaired_of_noncollinear`,
  `existsUnique_isMinOn_arapLinearizedObjective_of_noncollinear`, `arap_tetrahedron_witness`.

## Source correspondence

From Dániel Unyi, *Nonrigid Surface Registration: Gradient Calculations*
(`arXiv:2401.02449v1`), Section 2 (as-rigid-as-possible registration):
- Assembly of the `(6 + 6 * N)` ARAP linear system $\mathbf{A}\mathbf{x} = \mathbf{b}$
  (`main.tex:176-232`).
- Symmetric weighting, positive semidefiniteness, global optimality equivalence, and strict
  positive definiteness under local non-collinearity.

## Formalization notes

3. In the ARAP block matrix assembly (`main.tex:202-207`), `arapArlocPaper` carries a leading
   minus sign $-\sum_k \mathbf{L}_{jk}(\mathbf{X}_j^t - \mathbf{X}_k^t)^2 \preceq 0$ instead
   of the sign-consistent block `arapArlocRepaired` ($\succeq 0$), witnessed on a 4-vertex
   non-collinear tetrahedron and compact 2-sphere target surface by
   `arapArlocPaper_counterexample`.
-/

public section

namespace Papers.arxiv_2401_02449

open InnerProductGeometry Matrix
open scoped Matrix

/-! ### 1. Packing and unpacking `(r, t, rloc, z)` vectors -/

section PackUnpack

/-- Sum-indexed packing helper for `(r, t, rloc, z)`. -/
def arapPackIdx {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) : ArapIdx N → ℝ
  | Sum.inl a => r a
  | Sum.inr (Sum.inl a) => t a
  | Sum.inr (Sum.inr (Sum.inl (i, a))) => rloc i a
  | Sum.inr (Sum.inr (Sum.inr (i, a))) => z i a
/-- Value of `arapPackIdx` at `Sum.inl a`. -/
@[simp] theorem arapPackIdx_inl {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    arapPackIdx r t rloc z (Sum.inl a) = r a := by rfl
/-- Value of `arapPackIdx` at `Sum.inr (Sum.inl a)`. -/
@[simp] theorem arapPackIdx_inr_inl {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    arapPackIdx r t rloc z (Sum.inr (Sum.inl a)) = t a := by rfl
/-- Value of `arapPackIdx` at `Sum.inr (Sum.inr (Sum.inl (i, a)))`. -/
@[simp] theorem arapPackIdx_inr_inr_inl {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (a : Fin 3) :
    arapPackIdx r t rloc z (Sum.inr (Sum.inr (Sum.inl (i, a)))) = rloc i a := by rfl
/-- Value of `arapPackIdx` at `Sum.inr (Sum.inr (Sum.inr (i, a)))`. -/
@[simp] theorem arapPackIdx_inr_inr_inr {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (a : Fin 3) :
    arapPackIdx r t rloc z (Sum.inr (Sum.inr (Sum.inr (i, a)))) = z i a := by rfl

/-- Pack `(r, t, rloc, z)` into a single vector in `Fin (6 + 6 * N) → ℝ`. -/
def arapPack {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin (6 + 6 * N) → ℝ :=
  arapPackIdx r t rloc z ∘ (arapIdxEquiv N).symm
/-- Definitional expansion of `arapPack`. -/
theorem arapPack_def {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPack r t rloc z = arapPackIdx r t rloc z ∘ (arapIdxEquiv N).symm := by rfl
/-- Value of `arapPack` at `arapIdxEquiv N (Sum.inl a)`. -/
@[simp] theorem arapPack_inl {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    arapPack r t rloc z (arapIdxEquiv N (Sum.inl a)) = r a := by simp [arapPack_def]
/-- Value of `arapPack` at `arapIdxEquiv N (Sum.inr (Sum.inl a))`. -/
@[simp] theorem arapPack_inr_inl {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    arapPack r t rloc z (arapIdxEquiv N (Sum.inr (Sum.inl a))) = t a := by simp [arapPack_def]
/-- Value of `arapPack` at `arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inl (i, a))))`. -/
@[simp] theorem arapPack_inr_inr_inl {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (a : Fin 3) :
    arapPack r t rloc z (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inl (i, a))))) = rloc i a := by
  simp [arapPack_def]
/-- Value of `arapPack` at `arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inr (i, a))))`. -/
@[simp] theorem arapPack_inr_inr_inr {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (a : Fin 3) :
    arapPack r t rloc z (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inr (i, a))))) = z i a := by
  simp [arapPack_def]

/-- Unpack a vector `v : Fin (6 + 6 * N) → ℝ` into `(r, t, rloc, z)`. -/
def arapUnpack {N : ℕ} (v : Fin (6 + 6 * N) → ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
      (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin N → EuclideanSpace ℝ (Fin 3)) :=
  (WithLp.toLp 2 fun a ↦ v (arapIdxEquiv N (Sum.inl a)),
   WithLp.toLp 2 fun a ↦ v (arapIdxEquiv N (Sum.inr (Sum.inl a))),
   fun i ↦ WithLp.toLp 2 fun a ↦ v (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inl (i, a))))),
   fun i ↦ WithLp.toLp 2 fun a ↦ v (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inr (i, a))))))
/-- Definitional expansion of `arapUnpack`. -/
theorem arapUnpack_def {N : ℕ} (v : Fin (6 + 6 * N) → ℝ) :
    arapUnpack v =
      (WithLp.toLp 2 fun a ↦ v (arapIdxEquiv N (Sum.inl a)),
       WithLp.toLp 2 fun a ↦ v (arapIdxEquiv N (Sum.inr (Sum.inl a))),
       fun i ↦ WithLp.toLp 2 fun a ↦ v (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inl (i, a))))),
       fun i ↦ WithLp.toLp 2 fun a ↦
         v (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inr (i, a)))))) := by rfl
/-- Coordinate `a` of `(arapUnpack v).1`. -/
@[simp] theorem arapUnpack_fst_apply {N : ℕ} (v : Fin (6 + 6 * N) → ℝ) (a : Fin 3) :
    (arapUnpack v).1 a = v (arapIdxEquiv N (Sum.inl a)) := by rfl
/-- Coordinate `a` of `(arapUnpack v).2.1`. -/
@[simp] theorem arapUnpack_snd_fst_apply {N : ℕ} (v : Fin (6 + 6 * N) → ℝ) (a : Fin 3) :
    (arapUnpack v).2.1 a = v (arapIdxEquiv N (Sum.inr (Sum.inl a))) := by rfl
/-- Coordinate `(i, a)` of `(arapUnpack v).2.2.1`. -/
@[simp] theorem arapUnpack_snd_snd_fst_apply {N : ℕ} (v : Fin (6 + 6 * N) → ℝ)
    (i : Fin N) (a : Fin 3) :
    (arapUnpack v).2.2.1 i a = v (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inl (i, a))))) := by rfl
/-- Coordinate `(i, a)` of `(arapUnpack v).2.2.2`. -/
@[simp] theorem arapUnpack_snd_snd_snd_apply {N : ℕ} (v : Fin (6 + 6 * N) → ℝ)
    (i : Fin N) (a : Fin 3) :
    (arapUnpack v).2.2.2 i a = v (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inr (i, a))))) := by rfl

/-- Unpacking a packed tuple `(r, t, rloc, z)` recovers `(r, t, rloc, z)`. -/
@[simp] theorem arapUnpack_arapPack {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapUnpack (arapPack r t rloc z) = (r, t, rloc, z) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ext <;> simp

/-- Packing an unpacked vector `v` recovers `v`. -/
@[simp] theorem arapPack_arapUnpack {N : ℕ} (v : Fin (6 + 6 * N) → ℝ) :
    arapPack (arapUnpack v).1 (arapUnpack v).2.1 (arapUnpack v).2.2.1
      (arapUnpack v).2.2.2 = v := by
  ext k; rw [← arapIdxEquiv_symm_apply N k]
  rcases (arapIdxEquiv N).symm k with a | a | ⟨i, a⟩ | ⟨i, a⟩ <;> simp

end PackUnpack

/-! ### 2. Assembled `(6 + 6 * N) × (6 + 6 * N)` ARAP matrices and right-hand sides -/

section ArapMatrices

/-- Sum-indexed ARAP block matrix parameterized by row scales `(rScale, rlocScale)` and sign
`arlocSign` on the local-rotation diagonal blocks. -/
def arapBlockMatrix {N : ℕ} (rScale rlocScale arlocSign w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (ArapIdx N) (ArapIdx N) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl a, Sum.inl b => rScale * arapArr x a b
    | Sum.inl a, Sum.inr (Sum.inl b) => rScale * arapAtr x a b
    | Sum.inl _, Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inl a, Sum.inr (Sum.inr (Sum.inr (i, b))) => rScale * arapAzr x i a b
    | Sum.inr (Sum.inl a), Sum.inl b => rScale * arapArt x a b
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => rScale * arapAtt N a b
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr (Sum.inr (_, b))) => rScale * arapAzt a b
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl (j, a))), Sum.inr (Sum.inr (Sum.inl (i, b))) =>
        if j = i then rlocScale * (arlocSign * arapArlocRepaired G x j a b) else 0
    | Sum.inr (Sum.inr (Sum.inl (j, a))), Sum.inr (Sum.inr (Sum.inr (i, b))) =>
        rlocScale * arapAzrloc G x j i a b
    | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inl b => arapArz w₂ x j a b
    | Sum.inr (Sum.inr (Sum.inr (_, a))), Sum.inr (Sum.inl b) => arapAtz w₂ a b
    | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inr (Sum.inr (Sum.inl (i, b))) =>
        arapArlocz w₃ G x j i a b
    | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inr (Sum.inr (Sum.inr (i, b))) =>
        arapAzz w₁ w₂ w₃ G j i a b
/-- Definitional expansion of `arapBlockMatrix`. -/
theorem arapBlockMatrix_def {N : ℕ} (rScale rlocScale arlocSign w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapBlockMatrix rScale rlocScale arlocSign w₁ w₂ w₃ G x =
      Matrix.of fun row col ↦ arapBlockMatrix rScale rlocScale arlocSign w₁ w₂ w₃ G x row col :=
  by rfl
/-- Entry `(row, col)` of `arapBlockMatrix`. -/
@[simp, grind =] theorem arapBlockMatrix_apply {N : ℕ}
    (rScale rlocScale arlocSign w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (row col : ArapIdx N) :
    arapBlockMatrix rScale rlocScale arlocSign w₁ w₂ w₃ G x row col =
      match row, col with
      | Sum.inl a, Sum.inl b => rScale * arapArr x a b
      | Sum.inl a, Sum.inr (Sum.inl b) => rScale * arapAtr x a b
      | Sum.inl _, Sum.inr (Sum.inr (Sum.inl _)) => 0
      | Sum.inl a, Sum.inr (Sum.inr (Sum.inr (i, b))) => rScale * arapAzr x i a b
      | Sum.inr (Sum.inl a), Sum.inl b => rScale * arapArt x a b
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => rScale * arapAtt N a b
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inl _)) => 0
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inr (Sum.inr (_, b))) => rScale * arapAzt a b
      | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
      | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (Sum.inl (j, a))), Sum.inr (Sum.inr (Sum.inl (i, b))) =>
          if j = i then rlocScale * (arlocSign * arapArlocRepaired G x j a b) else 0
      | Sum.inr (Sum.inr (Sum.inl (j, a))), Sum.inr (Sum.inr (Sum.inr (i, b))) =>
          rlocScale * arapAzrloc G x j i a b
      | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inl b => arapArz w₂ x j a b
      | Sum.inr (Sum.inr (Sum.inr (_, a))), Sum.inr (Sum.inl b) => arapAtz w₂ a b
      | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inr (Sum.inr (Sum.inl (i, b))) =>
          arapArlocz w₃ G x j i a b
      | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inr (Sum.inr (Sum.inr (i, b))) =>
          arapAzz w₁ w₂ w₃ G j i a b := by rfl

/-- Literal paper `(6 + 6 * N) × (6 + 6 * N)` ARAP system matrix (with `arapArlocPaper`). -/
def arapMatrixPaper {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin (6 + 6 * N)) (Fin (6 + 6 * N)) ℝ :=
  (arapBlockMatrix 1 1 (-1) w₁ w₂ w₃ G x).reindex (arapIdxEquiv N) (arapIdxEquiv N)
/-- Definitional expansion of `arapMatrixPaper`. -/
theorem arapMatrixPaper_def {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapMatrixPaper w₁ w₂ w₃ G x = (arapBlockMatrix 1 1 (-1) w₁ w₂ w₃ G x).reindex
      (arapIdxEquiv N) (arapIdxEquiv N) := by rfl
/-- Entry `(i, j)` of `arapMatrixPaper`. -/
@[simp, grind =] theorem arapMatrixPaper_apply {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin (6 + 6 * N)) :
    arapMatrixPaper w₁ w₂ w₃ G x i j = arapBlockMatrix 1 1 (-1) w₁ w₂ w₃ G x
      ((arapIdxEquiv N).symm i) ((arapIdxEquiv N).symm j) := by rfl

/-- Repaired `(6 + 6 * N) × (6 + 6 * N)` ARAP system matrix (with `arapArlocRepaired`). -/
def arapMatrixRepaired {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin (6 + 6 * N)) (Fin (6 + 6 * N)) ℝ :=
  (arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x).reindex (arapIdxEquiv N) (arapIdxEquiv N)
/-- Definitional expansion of `arapMatrixRepaired`. -/
theorem arapMatrixRepaired_def {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapMatrixRepaired w₁ w₂ w₃ G x = (arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x).reindex
      (arapIdxEquiv N) (arapIdxEquiv N) := by rfl
/-- Entry `(i, j)` of `arapMatrixRepaired`. -/
@[simp, grind =] theorem arapMatrixRepaired_apply {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (6 + 6 * N)) :
    arapMatrixRepaired w₁ w₂ w₃ G x i j = arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x
      ((arapIdxEquiv N).symm i) ((arapIdxEquiv N).symm j) := by rfl

/-- Symmetrically weighted repaired `(6 + 6 * N) × (6 + 6 * N)` ARAP matrix. -/
def arapWeightedMatrixRepaired {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin (6 + 6 * N)) (Fin (6 + 6 * N)) ℝ :=
  (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x).reindex (arapIdxEquiv N) (arapIdxEquiv N)
/-- Definitional expansion of `arapWeightedMatrixRepaired`. -/
theorem arapWeightedMatrixRepaired_def {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapWeightedMatrixRepaired w₁ w₂ w₃ G x = (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x).reindex
      (arapIdxEquiv N) (arapIdxEquiv N) := by rfl
/-- Entry `(i, j)` of `arapWeightedMatrixRepaired`. -/
@[simp, grind =] theorem arapWeightedMatrixRepaired_apply {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (6 + 6 * N)) :
    arapWeightedMatrixRepaired w₁ w₂ w₃ G x i j = arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x
      ((arapIdxEquiv N).symm i) ((arapIdxEquiv N).symm j) := by rfl

/-- Right-hand side vector `b` of the `(6 + 6 * N)` ARAP linear system. -/
def arapRhs {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin (6 + 6 * N) → ℝ :=
  arapPack 0 (- ∑ i : Fin N, x i) 0
    (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ k : Fin N, G.lapMatrix ℝ j k • x k)
/-- Definitional expansion of `arapRhs`. -/
theorem arapRhs_def {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapRhs w₁ w₂ w₃ G p x = arapPack 0 (- ∑ i : Fin N, x i) 0
      (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ k : Fin N, G.lapMatrix ℝ j k • x k) := by rfl
/-- Coordinate `k` of `arapRhs`. -/
@[simp, grind =] theorem arapRhs_apply {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p x : Fin N → EuclideanSpace ℝ (Fin 3)) (k : Fin (6 + 6 * N)) :
    arapRhs w₁ w₂ w₃ G p x k = arapPack 0 (- ∑ i : Fin N, x i) 0
      (fun j ↦ w₁ • p j + w₂ • x j +
        (2 * w₃) • ∑ m : Fin N, G.lapMatrix ℝ j m • x m) k := by rfl

/-- Symmetrically weighted right-hand side vector matching `arapWeightedMatrixRepaired`. -/
def arapWeightedRhs {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin (6 + 6 * N) → ℝ :=
  arapPack 0 (w₂ • (- ∑ i : Fin N, x i)) 0
    (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ k : Fin N, G.lapMatrix ℝ j k • x k)
/-- Definitional expansion of `arapWeightedRhs`. -/
theorem arapWeightedRhs_def {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapWeightedRhs w₁ w₂ w₃ G p x = arapPack 0 (w₂ • (- ∑ i : Fin N, x i)) 0
      (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ k : Fin N, G.lapMatrix ℝ j k • x k) := by rfl
/-- Coordinate `k` of `arapWeightedRhs`. -/
@[simp, grind =] theorem arapWeightedRhs_apply {N : ℕ} (w₁ w₂ w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p x : Fin N → EuclideanSpace ℝ (Fin 3)) (k : Fin (6 + 6 * N)) :
    arapWeightedRhs w₁ w₂ w₃ G p x k = arapPack 0 (w₂ • (- ∑ i : Fin N, x i)) 0
      (fun j ↦ w₁ • p j + w₂ • x j +
        (2 * w₃) • ∑ m : Fin N, G.lapMatrix ℝ j m • x m) k := by rfl

end ArapMatrices

/-! ### 3. Algebraic, cross-product, and block-row bridge theorems -/

section BridgeLemmas

private lemma cross3_cross3_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v u) = - (hatMatrix u * hatMatrix u).toEuclideanLin v := by
  rw [cross3_anticomm v u, cross3_neg_right, ← hatMatrix_toEuclideanLin u v,
    ← hatMatrix_toEuclideanLin u ((hatMatrix u).toEuclideanLin v),
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma sum_toEuclideanLin {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (∑ i ∈ s, M i).toEuclideanLin v = ∑ i ∈ s, (M i).toEuclideanLin v := by
  rw [map_sum, LinearMap.sum_apply]

private lemma toEuclideanLin_ofLp (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- If `cross3 r a = 0` and `cross3 r b = 0` for non-collinear `a, b` (`cross3 a b ≠ 0`),
then `r = 0`. -/
theorem eq_zero_of_cross3_eq_zero {r a b : EuclideanSpace ℝ (Fin 3)}
    (hra : cross3 r a = 0) (hrb : cross3 r b = 0) (hab : cross3 a b ≠ 0) : r = 0 := by
  have harb : cross3 a (cross3 r b) = 0 := by rw [hrb, cross3_zero_right]
  have hbra : cross3 b (cross3 r a) = 0 := by rw [hra, cross3_zero_right]
  rw [cross3_cross3_right] at harb hbra
  have h1 := sub_eq_zero.mp harb
  have h2 : inner ℝ a b • r = inner ℝ b r • a := by
    rw [real_inner_comm b a]; exact sub_eq_zero.mp hbra
  have hnsq := norm_cross3_sq r (cross3 a b)
  rw [show cross3 r (cross3 a b) = 0 by
    rw [cross3_cross3_right, real_inner_comm b r, ← h2, real_inner_comm a r, ← h1, sub_self],
    show inner ℝ r (cross3 a b) = 0 by rw [inner_cross3_right, hra, inner_zero_left],
    norm_zero] at hnsq
  norm_num at hnsq; exact hnsq.resolve_right hab

/-- A global minimizer of a differentiable function on a real Hilbert space has zero gradient. -/
theorem hasGradientAt_eq_zero_of_forall_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) (hmin : ∀ y, f x ≤ f y) : f' = 0 :=
  (InnerProductSpace.toDual ℝ E).injective
    ((IsLocalMin.hasFDerivAt_eq_zero (Filter.Eventually.of_forall hmin) hf.hasFDerivAt).trans
      (map_zero _).symm)

/-- Matrix-vector multiplication of a reindexed `ArapIdx N` matrix on `arapPack r t rloc z`. -/
theorem reindex_mulVec_arapPack {N : ℕ} (M : Matrix (ArapIdx N) (ArapIdx N) ℝ)
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3))
    (idx : ArapIdx N) :
    (M.reindex (arapIdxEquiv N) (arapIdxEquiv N) *ᵥ arapPack r t rloc z)
        (arapIdxEquiv N idx) = (M *ᵥ arapPackIdx r t rloc z) idx := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact (Fintype.sum_equiv (arapIdxEquiv N) _ _ fun _ ↦ by
    simp [Matrix.reindex_apply, arapPack_def]).symm

/-- Equivalence between `M.reindex *ᵥ arapPack r t rloc z = b` and blockwise equality on
`ArapIdx N`. -/
theorem reindex_mulVec_eq_iff {N : ℕ} (M : Matrix (ArapIdx N) (ArapIdx N) ℝ)
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin (6 + 6 * N) → ℝ) :
    M.reindex (arapIdxEquiv N) (arapIdxEquiv N) *ᵥ arapPack r t rloc z = b ↔
      ∀ idx : ArapIdx N, (M *ᵥ arapPackIdx r t rloc z) idx = b (arapIdxEquiv N idx) :=
  ⟨fun h idx ↦ by rw [← reindex_mulVec_arapPack M r t rloc z idx, h],
   fun h ↦ by ext k; rw [← arapIdxEquiv_symm_apply N k, reindex_mulVec_arapPack]; exact h _⟩

/-- Quadratic form reduction of a reindexed `ArapIdx N` matrix on `arapPack r t rloc z`. -/
theorem dotProduct_reindex_arapPack {N : ℕ} (M : Matrix (ArapIdx N) (ArapIdx N) ℝ)
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPack r t rloc z ⬝ᵥ
        (M.reindex (arapIdxEquiv N) (arapIdxEquiv N) *ᵥ arapPack r t rloc z) =
      arapPackIdx r t rloc z ⬝ᵥ (M *ᵥ arapPackIdx r t rloc z) := by
  rw [dotProduct, dotProduct]
  exact (Fintype.sum_equiv (arapIdxEquiv N) _ _ fun _ ↦ by
    rw [reindex_mulVec_arapPack, arapPack_def, Function.comp_apply,
      symm_arapIdxEquiv_apply]).symm

/-- Global-rotation block row `Sum.inl a` of `arapBlockMatrix *ᵥ arapPackIdx`. -/
theorem arapBlockMatrix_mulVec_inl {N : ℕ} (rScale rlocScale arlocSign w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    (arapBlockMatrix rScale rlocScale arlocSign w₁ w₂ w₃ G x *ᵥ
        arapPackIdx r t rloc z) (Sum.inl a) =
      rScale * ((arapArr x *ᵥ r.ofLp + arapAtr x *ᵥ t.ofLp +
        ∑ i : Fin N, arapAzr x i *ᵥ (z i).ofLp) a) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, arapBlockMatrix_apply,
    arapPackIdx_inl, arapPackIdx_inr_inl, arapPackIdx_inr_inr_inr, zero_mul,
    Finset.sum_const_zero, mul_assoc, ← Finset.mul_sum, Pi.add_apply, Finset.sum_apply,
    Matrix.mulVec, dotProduct, mul_add, zero_add, add_assoc]

/-- Global-translation block row `Sum.inr (Sum.inl a)` of `arapBlockMatrix *ᵥ arapPackIdx`. -/
theorem arapBlockMatrix_mulVec_inr_inl {N : ℕ} (rScale rlocScale arlocSign w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    (arapBlockMatrix rScale rlocScale arlocSign w₁ w₂ w₃ G x *ᵥ
        arapPackIdx r t rloc z) (Sum.inr (Sum.inl a)) =
      rScale * ((arapArt x *ᵥ r.ofLp + arapAtt N *ᵥ t.ofLp +
        ∑ i : Fin N, arapAzt *ᵥ (z i).ofLp) a) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, arapBlockMatrix_apply,
    arapPackIdx_inl, arapPackIdx_inr_inl, arapPackIdx_inr_inr_inr, zero_mul,
    Finset.sum_const_zero, mul_assoc, ← Finset.mul_sum, Pi.add_apply, Finset.sum_apply,
    Matrix.mulVec, dotProduct, mul_add, zero_add, add_assoc]

/-- Local-rotation block row `Sum.inr (Sum.inr (Sum.inl (j, a)))` of
`arapBlockMatrix *ᵥ arapPackIdx`. -/
theorem arapBlockMatrix_mulVec_inr_inr_inl {N : ℕ}
    (rScale rlocScale arlocSign w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (a : Fin 3) :
    (arapBlockMatrix rScale rlocScale arlocSign w₁ w₂ w₃ G x *ᵥ
        arapPackIdx r t rloc z) (Sum.inr (Sum.inr (Sum.inl (j, a)))) =
      rlocScale * ((arlocSign • (arapArlocRepaired G x j *ᵥ (rloc j).ofLp) +
        ∑ i : Fin N, arapAzrloc G x j i *ᵥ (z i).ofLp) a) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, arapBlockMatrix_apply,
    arapPackIdx_inl, arapPackIdx_inr_inl, arapPackIdx_inr_inr_inl, arapPackIdx_inr_inr_inr,
    zero_mul, Finset.sum_const_zero, zero_add]
  have hdiag : (∑ i : Fin N, ∑ b : Fin 3,
      (if j = i then rlocScale * (arlocSign * arapArlocRepaired G x j a b) else 0) *
        rloc i b) =
      rlocScale * (arlocSign * (arapArlocRepaired G x j *ᵥ (rloc j).ofLp) a) := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change rlocScale * (arlocSign * arapArlocRepaired G x j a b) * (rloc j).ofLp b =
      rlocScale * (arlocSign * (arapArlocRepaired G x j a b * (rloc j).ofLp b))
    ring
  rw [hdiag]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]

/-- Deformed-vertex block row `Sum.inr (Sum.inr (Sum.inr (j, a)))` of
`arapBlockMatrix *ᵥ arapPackIdx`. -/
theorem arapBlockMatrix_mulVec_inr_inr_inr {N : ℕ}
    (rScale rlocScale arlocSign w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (a : Fin 3) :
    (arapBlockMatrix rScale rlocScale arlocSign w₁ w₂ w₃ G x *ᵥ
        arapPackIdx r t rloc z) (Sum.inr (Sum.inr (Sum.inr (j, a)))) =
      (arapArz w₂ x j *ᵥ r.ofLp + arapAtz w₂ *ᵥ t.ofLp +
        ∑ i : Fin N, arapArlocz w₃ G x j i *ᵥ (rloc i).ofLp +
        ∑ i : Fin N, arapAzz w₁ w₂ w₃ G j i *ᵥ (z i).ofLp) a := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, arapBlockMatrix_apply,
    arapPackIdx_inl, arapPackIdx_inr_inl, arapPackIdx_inr_inr_inl, arapPackIdx_inr_inr_inr,
    Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, add_assoc]

private lemma sum_lapMatrix_smul_hatMatrix_sub_mulVec {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x v : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    (∑ i : Fin N, G.lapMatrix ℝ j i • ((hatMatrix (x j) - hatMatrix (x i)) *ᵥ (v i).ofLp)) =
      ∑ k ∈ G.neighborFinset j, (hatMatrix (x k) - hatMatrix (x j)) *ᵥ (v k).ofLp := by
  rw [sum_lapMatrix_smul_eq G j (fun i ↦ (hatMatrix (x j) - hatMatrix (x i)) *ᵥ (v i).ofLp)]
  simp only [sub_self, Matrix.zero_mulVec, sub_zero, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Matrix.neg_mulVec, neg_sub]

private lemma arapAzrloc_mulVec_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    (∑ i : Fin N, arapAzrloc G x j i *ᵥ (z i).ofLp) =
      ∑ k ∈ G.neighborFinset j, (hatMatrix (x k) - hatMatrix (x j)) *ᵥ (z j - z k).ofLp := by
  simp_rw [fun i ↦ show arapAzrloc G x j i *ᵥ (z i).ofLp =
    (if j = i then (∑ k : Fin N,
      G.lapMatrix ℝ j k • (hatMatrix (x j) - hatMatrix (x k))) *ᵥ (z j).ofLp else 0) -
    G.lapMatrix ℝ j i • ((hatMatrix (x j) - hatMatrix (x i)) *ᵥ (z i).ofLp) by
    rw [arapAzrloc_def, Matrix.sub_mulVec, Matrix.smul_mulVec]
    by_cases h : j = i <;> simp [h],
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    sum_lapMatrix_smul_sub_eq G j (fun k ↦ hatMatrix (x k)),
    sum_lapMatrix_smul_hatMatrix_sub_mulVec, ← Finset.sum_neg_distrib, Matrix.sum_mulVec,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, ← neg_sub (hatMatrix (x k)) (hatMatrix (x j)),
      neg_neg]

private lemma arapArlocz_mulVec_sum {N : ℕ} (w₃ : ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x rloc : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    (∑ i : Fin N, arapArlocz w₃ G x j i *ᵥ (rloc i).ofLp) =
      -w₃ • ∑ k ∈ G.neighborFinset j,
        (hatMatrix (x k) - hatMatrix (x j)) *ᵥ (rloc j + rloc k).ofLp := by
  simp_rw [fun i ↦ show arapArlocz w₃ G x j i *ᵥ (rloc i).ofLp =
    -w₃ • ((if j = i then (∑ k : Fin N,
      G.lapMatrix ℝ j k • (hatMatrix (x j) - hatMatrix (x k))) *ᵥ (rloc j).ofLp else 0) +
    G.lapMatrix ℝ j i • ((hatMatrix (x j) - hatMatrix (x i)) *ᵥ (rloc i).ofLp)) by
    rw [arapArlocz_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
    by_cases h : j = i <;> simp [h],
    ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [sum_lapMatrix_smul_sub_eq G j (fun k ↦ hatMatrix (x k)),
    sum_lapMatrix_smul_hatMatrix_sub_mulVec, ← Finset.sum_neg_distrib, Matrix.sum_mulVec,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [WithLp.ofLp_add, Matrix.mulVec_add, ← neg_sub (hatMatrix (x k)) (hatMatrix (x j)),
      neg_neg]

private lemma arapAzz_mulVec_sum {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    (∑ i : Fin N, arapAzz w₁ w₂ w₃ G j i *ᵥ (z i).ofLp) =
      (w₁ + w₂) • (z j).ofLp - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (z k - z j).ofLp := by
  simp_rw [fun i ↦ show arapAzz w₁ w₂ w₃ G j i *ᵥ (z i).ofLp =
    (if j = i then (w₁ + w₂) • (z j).ofLp else 0) +
      (2 * w₃) • (G.lapMatrix ℝ j i • (z i).ofLp) by
    rw [arapAzz_def, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul, smul_smul, mul_assoc]
    by_cases h : j = i <;> simp [h],
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.smul_sum, sum_lapMatrix_smul_eq G j (fun i ↦ (z i).ofLp), WithLp.ofLp_sub,
    smul_neg, sub_eq_add_neg]

private lemma arap_r_block_ofLp {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapArr x *ᵥ r.ofLp + arapAtr x *ᵥ t.ofLp + ∑ i : Fin N, arapAzr x i *ᵥ (z i).ofLp =
      (∑ i : Fin N, cross3 (x i) (cross3 r (x i) + t - z i)).ofLp := by
  simp_rw [fun i ↦ show cross3 (x i) (cross3 r (x i) + t - z i) =
    - (hatMatrix (x i) * hatMatrix (x i)).toEuclideanLin r +
      (hatMatrix (x i)).toEuclideanLin t - (hatMatrix (x i)).toEuclideanLin (z i) by
    rw [sub_eq_add_neg (cross3 r (x i) + t), cross3_add_right, cross3_add_right,
      cross3_cross3_self_right, ← hatMatrix_toEuclideanLin (x i) t, cross3_neg_right,
      hatMatrix_toEuclideanLin (x i) (z i), ← sub_eq_add_neg]]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← sum_toEuclideanLin, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_sum, toEuclideanLin_ofLp,
    Matrix.neg_mulVec, arapArr_def, arapAtr_def, arapAzr_def]

private lemma arap_t_block_ofLp {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapArt x *ᵥ r.ofLp + arapAtt N *ᵥ t.ofLp + ∑ i : Fin N, arapAzt *ᵥ (z i).ofLp =
      (∑ i : Fin N, (cross3 r (x i) + t - z i)).ofLp := by
  simp only [cross3_eq_neg_hatMatrix, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← sum_toEuclideanLin, WithLp.ofLp_add, WithLp.ofLp_neg,
    WithLp.ofLp_smul, WithLp.ofLp_sum, toEuclideanLin_ofLp, arapArt_def, arapAtt_def,
    arapAzt_def, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma arap_rloc_block_ofLp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    arapArlocRepaired G x j *ᵥ (rloc j).ofLp + ∑ i : Fin N, arapAzrloc G x j i *ᵥ (z i).ofLp =
      (∑ k ∈ G.neighborFinset j,
        cross3 (x k - x j) (cross3 (rloc j) (x k - x j) - (z k - z j))).ofLp := by
  rw [arapArlocRepaired_def, sum_lapMatrix_smul_sq_hatMatrix, arapAzrloc_mulVec_sum]
  simp_rw [fun k ↦ show cross3 (x k - x j) (cross3 (rloc j) (x k - x j) - (z k - z j)) =
    - ((hatMatrix (x k) - hatMatrix (x j)) *
        (hatMatrix (x k) - hatMatrix (x j))).toEuclideanLin (rloc j) +
      (hatMatrix (x k) - hatMatrix (x j)).toEuclideanLin (z j - z k) by
    rw [sub_eq_add_neg (cross3 (rloc j) (x k - x j)), cross3_add_right,
      cross3_cross3_self_right, cross3_neg_right, ← hatMatrix_toEuclideanLin (x k - x j),
      hatMatrix_sub, ← neg_sub (z k) (z j), LinearMap.map_neg]]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← sum_toEuclideanLin,
    WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_sum, toEuclideanLin_ofLp, Matrix.neg_mulVec]

/-- Equivalence between vanishing of the global-rotation block row of `arapBlockMatrix` and
the global-rotation stationarity equation. -/
theorem arap_block_r_iff {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∀ a : Fin 3,
      (arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z) (Sum.inl a) = 0) ↔
      - (∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)).toEuclideanLin r +
        (∑ i : Fin N, hatMatrix (x i)).toEuclideanLin t -
        ∑ i : Fin N, (hatMatrix (x i)).toEuclideanLin (z i) = 0 := by
  rw [← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_zero, funext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [arapBlockMatrix_mulVec_inl, one_mul, Pi.zero_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_sum, toEuclideanLin_ofLp,
    arapArr_def, arapAtr_def, arapAzr_def, Matrix.neg_mulVec, Finset.sum_neg_distrib,
    sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, Finset.sum_apply]

/-- Equivalence between the global-translation block row of `arapBlockMatrix` and the
global-translation stationarity equation. -/
theorem arap_block_t_iff {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∀ a : Fin 3,
      (arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z) (Sum.inr (Sum.inl a)) =
        (- ∑ i : Fin N, x i) a) ↔
      - (∑ i : Fin N, hatMatrix (x i)).toEuclideanLin r + (N : ℝ) • t - ∑ i : Fin N, z i =
        - ∑ i : Fin N, x i := by
  rw [← (WithLp.ofLp_injective 2).eq_iff, funext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [arapBlockMatrix_mulVec_inr_inl, one_mul]
  simp only [WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_sum,
    toEuclideanLin_ofLp, arapArt_def, arapAtt_def, arapAzt_def, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Finset.sum_neg_distrib, sub_eq_add_neg,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Equivalence between vanishing of the local-rotation block rows of `arapBlockMatrix` and
the local-rotation stationarity equations. -/
theorem arap_block_rloc_iff {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∀ j : Fin N, ∀ a : Fin 3,
      (arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z)
        (Sum.inr (Sum.inr (Sum.inl (j, a)))) = 0) ↔
      ∀ j : Fin N,
        - (∑ k ∈ G.neighborFinset j,
            (hatMatrix (x k) - hatMatrix (x j)) * (hatMatrix (x k) - hatMatrix (x j))) *ᵥ
            (rloc j).ofLp +
          ∑ k ∈ G.neighborFinset j,
            (hatMatrix (x k) - hatMatrix (x j)) *ᵥ (z j - z k).ofLp = 0 := by
  refine forall_congr' fun j ↦ ?_; rw [funext_iff]; refine forall_congr' fun a ↦ ?_
  rw [arapBlockMatrix_mulVec_inr_inr_inl, one_mul, one_smul, Pi.zero_apply,
    arapArlocRepaired_def, sum_lapMatrix_smul_sq_hatMatrix, arapAzrloc_mulVec_sum]

/-- Explicit coordinate formula for the deformed-vertex block row `z j` of
`arapBlockMatrix 1 1 1`. -/
theorem arap_block_z_apply {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (a : Fin 3) :
    (arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z)
        (Sum.inr (Sum.inr (Sum.inr (j, a)))) =
      ((w₁ + w₂) • z j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (z k - z j) +
        w₂ • (hatMatrix (x j)).toEuclideanLin r - w₂ • t -
        w₃ • ∑ k ∈ G.neighborFinset j,
          (hatMatrix (x k) - hatMatrix (x j)).toEuclideanLin (rloc j + rloc k)) a := by
  rw [arapBlockMatrix_mulVec_inr_inr_inr, arapArz_def, arapAtz_def, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, arapArlocz_mulVec_sum, arapAzz_mulVec_sum]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum,
    toEuclideanLin_ofLp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]; ring

end BridgeLemmas

/-! ### 4. Main ARAP linear system, symmetry, definiteness, and witnesses -/

section MainTheorems

/-- Equivalence between solving the repaired `(6 + 6 * N) × (6 + 6 * N)` ARAP linear system
and vanishing of all four partial gradients of `arapLinearizedObjective` (when `w₂ ≠ 0`,
`w₃ ≠ 0`). -/
theorem arapMatrixRepaired_mulVec_eq_iff {N : ℕ} {w₂ w₃ : ℝ} (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0)
    (w₁ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapMatrixRepaired w₁ w₂ w₃ G x *ᵥ arapPack r t rloc z = arapRhs w₁ w₂ w₃ G p x ↔
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) = 0) ∧
      ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) = 0) ∧
      (∀ j : Fin N, (2 * w₃) • ∑ k ∈ G.neighborFinset j,
        cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)) = 0) ∧
      (∀ j : Fin N, (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
        w₃ • ∑ k ∈ G.neighborFinset j,
          ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
            (2 : ℝ) • (z k - z j))) = 0) := by
  have hz_row : (∀ j : Fin N, ∀ a : Fin 3,
      (arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z)
          (Sum.inr (Sum.inr (Sum.inr (j, a)))) =
        arapRhs w₁ w₂ w₃ G p x (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inr (j, a)))))) ↔
      ∀ j : Fin N, (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
        w₃ • ∑ k ∈ G.neighborFinset j,
          ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
            (2 : ℝ) • (z k - z j))) = 0 := by
    simp_rw [arap_z_stationarity_iff w₁ w₂ w₃ G p x r t rloc]
    refine forall_congr' fun j ↦ ?_; rw [← (WithLp.ofLp_injective 2).eq_iff, funext_iff]
    refine forall_congr' fun a ↦ ?_
    rw [arap_block_z_apply, arapRhs_apply, arapPack_inr_inr_inr,
      sum_lapMatrix_smul_eq G j (fun k ↦ x k)]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg,
      WithLp.ofLp_sum, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul]
    exact iff_of_eq (congr_arg _ (by ring))
  rw [arapMatrixRepaired_def, reindex_mulVec_eq_iff, arap_r_stationarity_iff hw₂,
    arap_t_stationarity_iff hw₂]
  simp_rw [arap_rloc_stationarity_iff hw₃, ← arap_block_r_iff w₁ w₂ w₃ G x r t rloc z,
    ← arap_block_t_iff w₁ w₂ w₃ G x r t rloc z, ← arap_block_rloc_iff w₁ w₂ w₃ G x r t rloc z,
    ← hz_row]
  refine ⟨fun h ↦ ⟨fun a ↦ by simpa [arapRhs_apply] using h (Sum.inl a),
      fun a ↦ by simpa [arapRhs_apply] using h (Sum.inr (Sum.inl a)),
      fun j a ↦ by simpa [arapRhs_apply] using h (Sum.inr (Sum.inr (Sum.inl (j, a)))),
      fun j a ↦ h _⟩,
    fun ⟨h1, h2, h3, h4⟩ idx ↦ ?_⟩
  rcases idx with a | a | ⟨j, a⟩ | ⟨j, a⟩
  · simpa [arapRhs_apply] using h1 a
  · simpa [arapRhs_apply] using h2 a
  · simpa [arapRhs_apply] using h3 j a
  · exact h4 j a

/-- Equivalence between solving the weighted and unweighted repaired ARAP systems when
`w₂ ≠ 0` and `w₃ ≠ 0`. -/
theorem arapWeightedMatrixRepaired_mulVec_eq_repaired_iff {N : ℕ} {w₂ w₃ : ℝ}
    (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) (w₁ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapWeightedMatrixRepaired w₁ w₂ w₃ G x *ᵥ arapPack r t rloc z =
        arapWeightedRhs w₁ w₂ w₃ G p x ↔
      arapMatrixRepaired w₁ w₂ w₃ G x *ᵥ arapPack r t rloc z = arapRhs w₁ w₂ w₃ G p x := by
  rw [arapWeightedMatrixRepaired_def, arapMatrixRepaired_def, reindex_mulVec_eq_iff,
    reindex_mulVec_eq_iff]
  refine forall_congr' fun idx ↦ ?_
  rcases idx with a | a | ⟨j, a⟩ | ⟨j, a⟩
  · simp [arapBlockMatrix_mulVec_inl, hw₂]
  · simp [arapBlockMatrix_mulVec_inr_inl, ← mul_neg, hw₂]
  · simp [arapBlockMatrix_mulVec_inr_inr_inl, hw₃]
  · simp [arapBlockMatrix_mulVec_inr_inr_inr]

/-- Equivalence between solving the symmetrically weighted repaired `(6 + 6 * N)` ARAP
linear system and vanishing of all four partial gradients of `arapLinearizedObjective` (when
`w₂ ≠ 0`, `w₃ ≠ 0`). -/
theorem arapWeightedMatrixRepaired_mulVec_eq_iff {N : ℕ} {w₂ w₃ : ℝ}
    (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) (w₁ : ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapWeightedMatrixRepaired w₁ w₂ w₃ G x *ᵥ arapPack r t rloc z =
        arapWeightedRhs w₁ w₂ w₃ G p x ↔
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) = 0) ∧
      ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) = 0) ∧
      (∀ j : Fin N, (2 * w₃) • ∑ k ∈ G.neighborFinset j,
        cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)) = 0) ∧
      (∀ j : Fin N, (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
        w₃ • ∑ k ∈ G.neighborFinset j,
          ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
            (2 : ℝ) • (z k - z j))) = 0) := by
  rw [arapWeightedMatrixRepaired_mulVec_eq_repaired_iff hw₂ hw₃,
    arapMatrixRepaired_mulVec_eq_iff hw₂ hw₃]

private lemma hatMatrix_mul_hatMatrix_transpose (u : EuclideanSpace ℝ (Fin 3)) :
    (hatMatrix u * hatMatrix u)ᵀ = hatMatrix u * hatMatrix u := by
  rw [Matrix.transpose_mul, hatMatrix_transpose, neg_mul_neg]

private lemma smul_arapAzrloc_transpose {N : ℕ} (w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (j i : Fin N) :
    (w₃ • arapAzrloc G x j i)ᵀ = arapArlocz w₃ G x i j := by
  rw [arapAzrloc_def, arapArlocz_def]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, sub_self, smul_zero, sub_zero, add_zero, Matrix.transpose_smul,
      Matrix.transpose_sum, Matrix.transpose_sub, hatMatrix_transpose, neg_sub_neg]
    rw [neg_smul, ← smul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_neg, neg_sub]
  · simp only [hji, ↓reduceIte, Ne.symm hji, zero_sub, zero_add, Matrix.transpose_smul,
      Matrix.transpose_neg, Matrix.transpose_sub, hatMatrix_transpose, neg_sub_neg, smul_neg,
      (G.isSymm_lapMatrix ℝ).apply i j, neg_smul]

/-- Symmetry of `arapWeightedMatrixRepaired`. -/
theorem isSymm_arapWeightedMatrixRepaired {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (arapWeightedMatrixRepaired w₁ w₂ w₃ G x).IsSymm := by
  ext k l
  rw [Matrix.transpose_apply, arapWeightedMatrixRepaired_apply, arapWeightedMatrixRepaired_apply]
  have hat : (arapAtr x)ᵀ = arapArt x := by
    rw [arapAtr_def, arapArt_def, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hatMatrix_transpose (x i)
  rcases (arapIdxEquiv N).symm k with a | a | ⟨j, a⟩ | ⟨j, a⟩ <;>
    rcases (arapIdxEquiv N).symm l with b | b | ⟨i, b⟩ | ⟨i, b⟩ <;>
    simp only [arapBlockMatrix_apply]
  · have ht : (arapArr x)ᵀ = arapArr x := by
      rw [arapArr_def, Matrix.transpose_neg, Matrix.transpose_sum]
      exact congr_arg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ hatMatrix_mul_hatMatrix_transpose _)
    rw [← Matrix.transpose_apply (arapArr x), ht]
  · rw [← Matrix.transpose_apply (arapAtr x), hat]
  · simp only [arapAzr_def, arapArz_def, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Matrix.transpose_apply (hatMatrix (x i)), hatMatrix_transpose, Matrix.neg_apply]
  · rw [← Matrix.transpose_apply (arapAtr x), hat]
  · simp only [arapAtt_def, Matrix.smul_apply, Matrix.one_apply, eq_comm]
  · simp only [arapAzt_def, arapAtz_def, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      eq_comm, smul_eq_mul]; ring
  · by_cases hij : j = i
    · subst hij
      have ht : (arapArlocRepaired G x j)ᵀ = arapArlocRepaired G x j := by
        rw [arapArlocRepaired_def, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [Matrix.transpose_smul, ← hatMatrix_sub, hatMatrix_mul_hatMatrix_transpose]
      simp only [↓reduceIte]; rw [← Matrix.transpose_apply (arapArlocRepaired G x j), ht]
    · simp only [hij, Ne.symm hij, ↓reduceIte]
  · simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using
      (congr_fun (congr_fun (smul_arapAzrloc_transpose w₃ G x j i) b) a).symm
  · simp only [arapArz_def, arapAzr_def, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    rw [← Matrix.transpose_apply (hatMatrix (x j)), hatMatrix_transpose, Matrix.neg_apply]; ring
  · simp only [arapAtz_def, arapAzt_def, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
      eq_comm, smul_eq_mul]; ring
  · simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using
      congr_fun (congr_fun (smul_arapAzrloc_transpose w₃ G x i j) a) b
  · simp only [arapAzz_def, Matrix.smul_apply, Matrix.one_apply, eq_comm,
      (G.isSymm_lapMatrix ℝ).apply i j]

private lemma sum_neighborFinset_inner_cross3_add {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∑ j : Fin N, ∑ k ∈ G.neighborFinset j,
      inner ℝ (z j) (cross3 (rloc k + rloc j) (x k - x j) - (2 : ℝ) • (z k - z j))) =
      ∑ j : Fin N, ∑ k ∈ G.neighborFinset j,
        inner ℝ (-(z k - z j)) (cross3 (rloc j) (x k - x j) - (z k - z j)) := by
  simp_rw [fun j k ↦ show
      inner ℝ (z j) (cross3 (rloc k + rloc j) (x k - x j) - (2 : ℝ) • (z k - z j)) =
      inner ℝ (z j) (cross3 (rloc k) (x k - x j)) +
        inner ℝ (z j) (cross3 (rloc j) (x k - x j)) -
        inner ℝ (z j) (z k - z j) - inner ℝ (z j) (z k - z j) by
    rw [cross3_add_left, inner_sub_right, inner_add_right, two_smul, inner_add_right]; ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hswap1 : (∑ j : Fin N, ∑ k ∈ G.neighborFinset j,
      inner ℝ (z j) (cross3 (rloc k) (x k - x j))) =
      ∑ j : Fin N, ∑ k ∈ G.neighborFinset j,
        inner ℝ (-z k) (cross3 (rloc j) (x k - x j)) := by
    rw [sum_neighborFinset_comm G (fun j k ↦ inner ℝ (z j) (cross3 (rloc k) (x k - x j)))]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [← neg_sub (x k) (x j), cross3_neg_right, inner_neg_right, inner_neg_left]
  have hswap2 : (∑ j : Fin N, ∑ k ∈ G.neighborFinset j, inner ℝ (z j) (z k - z j)) =
      - ∑ j : Fin N, ∑ k ∈ G.neighborFinset j, inner ℝ (z k) (z k - z j) := by
    rw [sum_neighborFinset_comm G (fun j k ↦ inner ℝ (z j) (z k - z j)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← neg_sub (z k) (z j), inner_neg_right]
  rw [hswap1]; nth_rw 1 [hswap2]
  simp_rw [sub_neg_eq_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [inner_neg_left, inner_sub_left, inner_sub_right]; ring

/-- Exact quadratic form of `arapWeightedMatrixRepaired` on `arapPack r t rloc z`. -/
theorem dotProduct_arapWeightedMatrixRepaired_mulVec {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPack r t rloc z ⬝ᵥ
        (arapWeightedMatrixRepaired w₁ w₂ w₃ G x *ᵥ arapPack r t rloc z) =
      w₁ * ∑ i : Fin N, ‖z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖cross3 r (x i) + t - z i‖ ^ 2 +
        w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
          ‖cross3 (rloc i) (x k - x i) - (z k - z i)‖ ^ 2 := by
  let g i := cross3 r (x i) + t - z i
  let e i k := cross3 (rloc i) (x k - x i) - (z k - z i)
  rw [arapWeightedMatrixRepaired_def, dotProduct_reindex_arapPack, dotProduct]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (∑ a : Fin 3, arapPackIdx r t rloc z (Sum.inl a) *
      (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z) (Sum.inl a)) =
      w₂ * ∑ i : Fin N, inner ℝ (cross3 r (x i)) (g i) := by
    simp_rw [arapBlockMatrix_mulVec_inl, arap_r_block_ofLp, arapPackIdx_inl, ← mul_assoc,
      mul_comm _ w₂, mul_assoc, ← Finset.mul_sum]
    congr 1; change r.ofLp ⬝ᵥ (∑ i : Fin N, cross3 (x i) (g i)).ofLp = _
    rw [← inner_euclidean3_eq_dot, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ inner_cross3_right _ _ _
  have h2 : (∑ a : Fin 3, arapPackIdx r t rloc z (Sum.inr (Sum.inl a)) *
      (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z) (Sum.inr (Sum.inl a))) =
      w₂ * ∑ i : Fin N, inner ℝ t (g i) := by
    simp_rw [arapBlockMatrix_mulVec_inr_inl, arap_t_block_ofLp, arapPackIdx_inr_inl, ← mul_assoc,
      mul_comm _ w₂, mul_assoc, ← Finset.mul_sum]
    congr 1; change t.ofLp ⬝ᵥ (∑ i : Fin N, g i).ofLp = _
    rw [← inner_euclidean3_eq_dot, inner_sum]
  have h3 : (∑ j : Fin N, ∑ a : Fin 3,
      arapPackIdx r t rloc z (Sum.inr (Sum.inr (Sum.inl (j, a)))) *
        (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z)
          (Sum.inr (Sum.inr (Sum.inl (j, a))))) =
      w₃ * ∑ j : Fin N, ∑ k ∈ G.neighborFinset j,
        inner ℝ (cross3 (rloc j) (x k - x j)) (e j k) := by
    simp_rw [arapBlockMatrix_mulVec_inr_inr_inl, one_smul, arap_rloc_block_ofLp,
      arapPackIdx_inr_inr_inl, ← mul_assoc, mul_comm _ w₃, mul_assoc, ← Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (rloc j).ofLp ⬝ᵥ (∑ k ∈ G.neighborFinset j, cross3 (x k - x j) (e j k)).ofLp = _
    rw [← inner_euclidean3_eq_dot, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ inner_cross3_right _ _ _
  have h4 : (∑ j : Fin N, ∑ a : Fin 3,
      arapPackIdx r t rloc z (Sum.inr (Sum.inr (Sum.inr (j, a)))) *
        (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z)
          (Sum.inr (Sum.inr (Sum.inr (j, a))))) =
      w₁ * ∑ j : Fin N, ‖z j‖ ^ 2 + w₂ * ∑ j : Fin N, inner ℝ (-z j) (g j) +
        w₃ * ∑ j : Fin N, ∑ k ∈ G.neighborFinset j, inner ℝ (-(z k - z j)) (e j k) := by
    have hrow : ∀ j a, (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z)
        (Sum.inr (Sum.inr (Sum.inr (j, a)))) =
        (w₁ • z j - w₂ • g j + w₃ • ∑ k ∈ G.neighborFinset j,
          (cross3 (rloc k + rloc j) (x k - x j) - (2 : ℝ) • (z k - z j))).ofLp a := fun j a ↦ by
      rw [arapBlockMatrix_mulVec_inr_inr_inr, ← arapBlockMatrix_mulVec_inr_inr_inr 1 1 1,
        arap_block_z_apply]
      have hvec : (w₁ + w₂) • z j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (z k - z j) +
            w₂ • (hatMatrix (x j)).toEuclideanLin r - w₂ • t -
            w₃ • ∑ k ∈ G.neighborFinset j,
              (hatMatrix (x k) - hatMatrix (x j)).toEuclideanLin (rloc j + rloc k) =
          w₁ • z j - w₂ • g j + w₃ • ∑ k ∈ G.neighborFinset j,
            (cross3 (rloc k + rloc j) (x k - x j) - (2 : ℝ) • (z k - z j)) := by
        have hstat := congr_arg
          (· + (w₂ • x j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (x k - x j)))
          (arap_z_stationarity_eq w₁ w₂ w₃ G 0 x r t rloc z j)
        simp only [Pi.zero_apply, sub_zero, smul_zero, zero_add, sub_add_cancel] at hstat
        rw [← hstat]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add,
          smul_sub, ← Finset.smul_sum, smul_smul, mul_comm w₃ 2, g]; abel
      rw [hvec]
    simp_rw [fun j ↦ show (∑ a : Fin 3,
          arapPackIdx r t rloc z (Sum.inr (Sum.inr (Sum.inr (j, a)))) *
            (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z)
              (Sum.inr (Sum.inr (Sum.inr (j, a))))) =
        w₁ * ‖z j‖ ^ 2 + w₂ * inner ℝ (-z j) (g j) + w₃ * ∑ k ∈ G.neighborFinset j,
          inner ℝ (z j) (cross3 (rloc k + rloc j) (x k - x j) - (2 : ℝ) • (z k - z j)) by
      rw [show (∑ a : Fin 3, arapPackIdx r t rloc z (Sum.inr (Sum.inr (Sum.inr (j, a)))) *
            (arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x *ᵥ arapPackIdx r t rloc z)
              (Sum.inr (Sum.inr (Sum.inr (j, a))))) =
          inner ℝ (z j) (w₁ • z j - w₂ • g j + w₃ • ∑ k ∈ G.neighborFinset j,
            (cross3 (rloc k + rloc j) (x k - x j) - (2 : ℝ) • (z k - z j))) by
        simp_rw [hrow, arapPackIdx_inr_inr_inr]; exact (inner_euclidean3_eq_dot _ _).symm,
        inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, inner_neg_left, inner_sum]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; exact congr_arg (w₃ * ·) (sum_neighborFinset_inner_cross3_add G x rloc z)
  rw [h1, h2, h3, h4]
  have hw2 : w₂ * ∑ i : Fin N, inner ℝ (cross3 r (x i)) (g i) +
      w₂ * ∑ i : Fin N, inner ℝ t (g i) + w₂ * ∑ i : Fin N, inner ℝ (-z i) (g i) =
      w₂ * ∑ i : Fin N, ‖g i‖ ^ 2 := by
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congr_arg (w₂ * ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [← inner_add_left, ← inner_add_left, ← sub_eq_add_neg, real_inner_self_eq_norm_sq])
  have hw3 : w₃ * ∑ j : Fin N, ∑ k ∈ G.neighborFinset j,
      inner ℝ (cross3 (rloc j) (x k - x j)) (e j k) +
      w₃ * ∑ j : Fin N, ∑ k ∈ G.neighborFinset j, inner ℝ (-(z k - z j)) (e j k) =
      w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i, ‖e i k‖ ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congr_arg (w₃ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_); rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← inner_add_left, ← sub_eq_add_neg, real_inner_self_eq_norm_sq]
  linarith

/-- Positive semidefiniteness of `arapWeightedMatrixRepaired` when
`0 ≤ w₁`, `0 ≤ w₂`, `0 ≤ w₃`. -/
theorem posSemidef_arapWeightedMatrixRepaired {N : ℕ} {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (arapWeightedMatrixRepaired w₁ w₂ w₃ G x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_arapWeightedMatrixRepaired w₁ w₂ w₃ G x) fun v ↦ ?_
  rw [star_trivial, ← arapPack_arapUnpack v, dotProduct_arapWeightedMatrixRepaired_mulVec]
  positivity

private lemma norm_sq_add_sub_norm_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u + v‖ ^ 2 - ‖u‖ ^ 2 = 2 * inner ℝ v u + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_comm u v]; ring

private lemma arapLinearizedObjective_sub_rloc {N : ℕ} (w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x rloc rloc' z z' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    w₃ * (∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
      (‖(x k - x i) + cross3 (rloc' i) (x k - x i) - (z' k - z' i)‖ ^ 2 -
        ‖(x k - x i) + cross3 (rloc i) (x k - x i) - (z k - z i)‖ ^ 2)) =
      (∑ j : Fin N, inner ℝ (rloc' j - rloc j) ((2 * w₃) • ∑ k ∈ G.neighborFinset j,
        cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)))) +
      (∑ j : Fin N, inner ℝ (z' j - z j) ((2 : ℝ) • (w₃ • ∑ k ∈ G.neighborFinset j,
        ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
          (2 : ℝ) • (z k - z j))))) +
      w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
        ‖cross3 (rloc' i - rloc i) (x k - x i) - ((z' k - z k) - (z' i - z i))‖ ^ 2 := by
  let drloc i := rloc' i - rloc i; let dz i := z' i - z i
  let e i k := (x k - x i) + cross3 (rloc i) (x k - x i) - (z k - z i)
  have hik : ∀ i k : Fin N,
      ‖(x k - x i) + cross3 (rloc' i) (x k - x i) - (z' k - z' i)‖ ^ 2 - ‖e i k‖ ^ 2 =
      2 * inner ℝ (drloc i) (cross3 (x k - x i) (e i k)) +
      (2 * inner ℝ (dz i) (e i k) - 2 * inner ℝ (dz k) (e i k)) +
      ‖cross3 (drloc i) (x k - x i) - (dz k - dz i)‖ ^ 2 := fun i k ↦ by
    rw [show (x k - x i) + cross3 (rloc' i) (x k - x i) - (z' k - z' i) =
          e i k + (cross3 (drloc i) (x k - x i) - (dz k - dz i)) by
        rw [show rloc' i = rloc i + drloc i by simp only [drloc]; abel, cross3_add_left]
        simp only [e, dz]; abel,
      norm_sq_add_sub_norm_sq, inner_sub_left, inner_sub_left, ← inner_cross3_right]; ring
  have hswap : (∑ i : Fin N, ∑ k ∈ G.neighborFinset i, inner ℝ (dz k) (e i k)) =
      - ∑ j : Fin N, ∑ k ∈ G.neighborFinset j,
        inner ℝ (dz j) ((x k - x j) + cross3 (rloc k) (x k - x j) - (z k - z j)) := by
    rw [sum_neighborFinset_comm G (fun i k ↦ inner ℝ (dz k) (e i k)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show e k j = -((x k - x j) + cross3 (rloc k) (x k - x j) - (z k - z j)) by
        simp only [e]; rw [← neg_sub (x k) (x j), cross3_neg_right]; abel, inner_neg_right]
  have hdz_sum : 2 * (∑ i : Fin N, ∑ k ∈ G.neighborFinset i, inner ℝ (dz i) (e i k)) -
      2 * (∑ i : Fin N, ∑ k ∈ G.neighborFinset i, inner ℝ (dz k) (e i k)) =
      ∑ j : Fin N, inner ℝ (dz j) ((2 : ℝ) • ∑ k ∈ G.neighborFinset j,
        ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
          (2 : ℝ) • (z k - z j))) := by
    rw [hswap, mul_neg, sub_neg_eq_add, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, inner_smul_right, inner_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← inner_add_right, cross3_add_left]; congr 1; simp only [e, two_smul]; abel
  conv_lhs =>
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hik i k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdz_sum]; simp_rw [mul_add, Finset.mul_sum, inner_smul_right, inner_sum, drloc, dz, e]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl

/-- Exact Taylor expansion of `arapLinearizedObjective` into gradient inner products plus the
quadratic form of `arapWeightedMatrixRepaired`. -/
theorem arapLinearizedObjective_sub_eq {N : ℕ} (w₁ w₂ w₃ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3))
    (r' t' : EuclideanSpace ℝ (Fin 3)) (rloc' z' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapLinearizedObjective w₁ w₂ w₃ G p x r' t' rloc' z' -
        arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc z =
      inner ℝ (r' - r)
        ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i)) +
      inner ℝ (t' - t)
        ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i)) +
      (∑ j : Fin N, inner ℝ (rloc' j - rloc j)
        ((2 * w₃) • ∑ k ∈ G.neighborFinset j,
          cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)))) +
      (∑ j : Fin N, inner ℝ (z' j - z j)
        ((2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
          w₃ • ∑ k ∈ G.neighborFinset j,
            ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
              (2 : ℝ) • (z k - z j))))) +
      arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i) ⬝ᵥ
        (arapWeightedMatrixRepaired w₁ w₂ w₃ G x *ᵥ
          arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i)) := by
  let dr := r' - r; let dt := t' - t; let dz i := z' i - z i
  let u i := x i + cross3 r (x i) + t - z i
  have hdiff : arapLinearizedObjective w₁ w₂ w₃ G p x r' t' rloc' z' -
      arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc z =
      w₁ * ∑ i : Fin N, (‖p i - z' i‖ ^ 2 - ‖p i - z i‖ ^ 2) +
      w₂ * ∑ i : Fin N, (‖x i + cross3 r' (x i) + t' - z' i‖ ^ 2 - ‖u i‖ ^ 2) +
      w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
        (‖(x k - x i) + cross3 (rloc' i) (x k - x i) - (z' k - z' i)‖ ^ 2 -
          ‖(x k - x i) + cross3 (rloc i) (x k - x i) - (z k - z i)‖ ^ 2) := by
    simp only [arapLinearizedObjective_def, Finset.sum_sub_distrib, mul_sub, u]; ring
  have hterm1 : w₁ * ∑ i : Fin N, (‖p i - z' i‖ ^ 2 - ‖p i - z i‖ ^ 2) =
      (∑ j : Fin N, inner ℝ (dz j) ((2 : ℝ) • (w₁ • (z j - p j)))) +
        w₁ * ∑ i : Fin N, ‖dz i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show p i - z' i = (p i - z i) + (-dz i) by simp only [dz]; abel, norm_sq_add_sub_norm_sq,
      norm_neg, inner_neg_left, inner_smul_right, inner_smul_right, ← neg_sub (z i) (p i),
      inner_neg_right]; ring
  have hterm2 : w₂ * ∑ i : Fin N, (‖x i + cross3 r' (x i) + t' - z' i‖ ^ 2 - ‖u i‖ ^ 2) =
      inner ℝ dr ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (u i)) +
      inner ℝ dt ((2 * w₂) • ∑ i : Fin N, u i) +
      (∑ j : Fin N, inner ℝ (dz j) ((2 : ℝ) • (w₂ • (z j - x j - cross3 r (x j) - t)))) +
      w₂ * ∑ i : Fin N, ‖cross3 dr (x i) + dt - dz i‖ ^ 2 := by
    simp_rw [fun i ↦ show ‖x i + cross3 r' (x i) + t' - z' i‖ ^ 2 - ‖u i‖ ^ 2 =
        2 * inner ℝ dr (cross3 (x i) (u i)) + 2 * inner ℝ dt (u i) +
        inner ℝ (dz i) ((2 : ℝ) • (z i - x i - cross3 r (x i) - t)) +
        ‖cross3 dr (x i) + dt - dz i‖ ^ 2 by
      rw [show x i + cross3 r' (x i) + t' - z' i = u i + (cross3 dr (x i) + dt - dz i) by
          rw [← sub_add_cancel r' r, cross3_add_left]; simp only [u, dr, dt, dz]; abel,
        norm_sq_add_sub_norm_sq, inner_sub_left, inner_add_left, ← inner_cross3_right,
        show z i - x i - cross3 r (x i) - t = -(u i) by dsimp only [u]; abel,
        inner_smul_right, inner_neg_right]; ring,
      Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    simp only [inner_sum, inner_smul_right]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (by ring) (by ring))
      (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
  rw [hdiff, dotProduct_arapWeightedMatrixRepaired_mulVec, hterm1, hterm2,
    arapLinearizedObjective_sub_rloc]
  simp_rw [smul_add, inner_add_right, Finset.sum_add_distrib]; dsimp only [dr, dt, dz, u]; ring

/-- Global optimality characterization for `arapLinearizedObjective` when `0 ≤ w₁`, `0 < w₂`,
`0 < w₃`: `(r, t, rloc, z)` is a global minimizer if and only if it solves the repaired ARAP
linear system. -/
theorem isMinOn_arapLinearizedObjective_iff {N : ℕ} {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∀ r' t' rloc' z',
      arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc z ≤
        arapLinearizedObjective w₁ w₂ w₃ G p x r' t' rloc' z') ↔
      arapMatrixRepaired w₁ w₂ w₃ G x *ᵥ arapPack r t rloc z = arapRhs w₁ w₂ w₃ G p x := by
  rw [arapMatrixRepaired_mulVec_eq_iff hw₂.ne' hw₃.ne']
  refine ⟨fun hmin ↦ ⟨hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_arapLinearizedObjective_r w₁ w₂ w₃ G p x r t rloc z)
        (fun r' ↦ hmin r' _ _ _),
      hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_arapLinearizedObjective_t w₁ w₂ w₃ G p x r t rloc z)
        (fun t' ↦ hmin _ t' _ _),
      fun j ↦ hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_arapLinearizedObjective_rloc w₁ w₂ w₃ G p x r t rloc z j)
        (fun rj ↦ by simpa using hmin r t (Function.update rloc j rj) z),
      fun j ↦ hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_arapLinearizedObjective_z w₁ w₂ w₃ G p x r t rloc z j)
        (fun zj ↦ by simpa using hmin r t rloc (Function.update z j zj))⟩, ?_⟩
  rintro ⟨hr, ht, hrloc, hz⟩ r' t' rloc' z'
  rw [← sub_nonneg, arapLinearizedObjective_sub_eq, hr, ht]
  simp only [hrloc, hz, inner_zero_right, Finset.sum_const_zero, add_zero, zero_add]
  simpa only [star_trivial] using
    (posSemidef_arapWeightedMatrixRepaired hw₁ hw₂.le hw₃.le G x).dotProduct_mulVec_nonneg
      (arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i))

/-- Genuine-carrier counterexample witnessing the sign discrepancy on `arapArlocPaper`
(`main.tex:202-207`): on the 4-vertex complete graph `⊤ : SimpleGraph (Fin 4)` with a
non-collinear 3D tetrahedron `x`, nonempty compact 2-sphere target surface
`Y = Metric.sphere 0 3 ⊆ ℝ³`, closest points `p i = Metric.nearestPointProj Y (z_prev i)`, and
positive weights `w₁ = w₂ = w₃ = 1`, the unique global minimizer `(r, 0, rloc, z)` of
`arapLinearizedObjective` solves `arapMatrixRepaired` whereas `arapMatrixPaper` fails. -/
theorem arapArlocPaper_counterexample :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 3)))
      (x z_prev p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r t : EuclideanSpace ℝ (Fin 3))
      (rloc z : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      Y.Nonempty ∧ IsCompact Y ∧
      (∀ i : Fin 4, ∃ k₁ k₂ : Fin 4,
        (⊤ : SimpleGraph (Fin 4)).Adj i k₁ ∧ (⊤ : SimpleGraph (Fin 4)).Adj i k₂ ∧
          cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0) ∧
      (∀ i : Fin 4, p i = Metric.nearestPointProj Y (z_prev i)) ∧
      (∀ r' t' rloc' z',
        arapLinearizedObjective 1 1 1 (⊤ : SimpleGraph (Fin 4)) p x r t rloc z ≤
          arapLinearizedObjective 1 1 1 (⊤ : SimpleGraph (Fin 4)) p x r' t' rloc' z') ∧
      arapMatrixRepaired 1 1 1 (⊤ : SimpleGraph (Fin 4)) x *ᵥ arapPack r t rloc z =
        arapRhs 1 1 1 (⊤ : SimpleGraph (Fin 4)) p x ∧
      arapMatrixPaper 1 1 1 (⊤ : SimpleGraph (Fin 4)) x *ᵥ arapPack r t rloc z ≠
        arapRhs 1 1 1 (⊤ : SimpleGraph (Fin 4)) p x := by
  let Y : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 3
  let G : SimpleGraph (Fin 4) := ⊤
  let x : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![2, 0, 1], WithLp.toLp 2 ![-2, 0, 1],
      WithLp.toLp 2 ![0, 2, 1], WithLp.toLp 2 ![0, 0, 3]]
  let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let rloc : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ r
  let z : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![2, 2, 1], WithLp.toLp 2 ![-2, -2, 1],
      WithLp.toLp 2 ![-2, 2, 1], WithLp.toLp 2 ![0, 0, 3]]
  let p : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ Metric.nearestPointProj Y (z i)
  have hz_mem : ∀ i : Fin 4, z i ∈ Y := by
    intro i
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [z] <;> norm_num
  have hY_ne : Y.Nonempty := ⟨z 0, hz_mem 0⟩
  have hY_comp : IsCompact Y := isCompact_sphere 0 3
  have hp_eq : ∀ i : Fin 4, p i = z i := fun i ↦ nearestPointProj_eq_self_of_mem (hz_mem i)
  have hne : ∀ (a : Fin 3) (u v : EuclideanSpace ℝ (Fin 3)),
      cross3 u v a ≠ 0 → cross3 u v ≠ 0 :=
    fun a u v ha h0 ↦ ha (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp a) h0)
  have hx_nc : ∀ i : Fin 4, ∃ k₁ k₂ : Fin 4,
      G.Adj i k₁ ∧ G.Adj i k₂ ∧ cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0 := by
    intro i; fin_cases i
    · exact ⟨1, 2, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two]; norm_num)⟩
    · exact ⟨0, 2, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 1, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two]; norm_num)⟩
    · exact ⟨0, 2, by decide, by decide, hne 0 _ _ (by simp [x, cross3_apply_zero]; norm_num)⟩
  have hx_res : ∀ i : Fin 4, x i + cross3 r (x i) + 0 - z i = 0 := by
    intro i; ext a; fin_cases i <;> fin_cases a <;>
      simp [x, r, z, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  have he_res : ∀ i k : Fin 4,
      (x k - x i) + cross3 (rloc i) (x k - x i) - (z k - z i) = 0 := fun i k ↦ by
    have hsub : (x k - x i) + cross3 r (x k - x i) - (z k - z i) =
        (x k + cross3 r (x k) + 0 - z k) - (x i + cross3 r (x i) + 0 - z i) := by
      rw [cross3_sub_right]; abel
    dsimp only [rloc]; rw [hsub, hx_res k, hx_res i, sub_self]
  have hobj0 : arapLinearizedObjective 1 1 1 G p x r 0 rloc z = 0 := by
    rw [arapLinearizedObjective_def]
    simp_rw [hp_eq, sub_self, hx_res, he_res, norm_zero]
    norm_num
  have hmin : ∀ r' t' rloc' z',
      arapLinearizedObjective 1 1 1 G p x r 0 rloc z ≤
        arapLinearizedObjective 1 1 1 G p x r' t' rloc' z' := fun r' t' rloc' z' ↦ by
    rw [hobj0, arapLinearizedObjective_def]
    positivity
  have hrep : arapMatrixRepaired 1 1 1 G x *ᵥ arapPack r 0 rloc z = arapRhs 1 1 1 G p x :=
    (isMinOn_arapLinearizedObjective_iff zero_le_one zero_lt_one zero_lt_one G p x r 0 rloc z).mp
      hmin
  refine ⟨Y, x, z, p, r, 0, rloc, z, hY_ne, hY_comp, hx_nc, fun _ ↦ rfl, hmin, hrep,
    fun hpap ↦ ?_⟩
  have h1 := congr_fun hrep (arapIdxEquiv 4 (Sum.inr (Sum.inr (Sum.inl (0, 2)))))
  have h2 := congr_fun hpap (arapIdxEquiv 4 (Sum.inr (Sum.inr (Sum.inl (0, 2)))))
  rw [arapMatrixRepaired_def, reindex_mulVec_arapPack, arapBlockMatrix_mulVec_inr_inr_inl,
    one_mul, one_smul, arapRhs_apply, arapPack_inr_inr_inl, Pi.zero_apply] at h1
  rw [arapMatrixPaper_def, reindex_mulVec_arapPack, arapBlockMatrix_mulVec_inr_inr_inl,
    one_mul, neg_one_smul, arapRhs_apply, arapPack_inr_inr_inl, Pi.zero_apply] at h2
  simp only [Pi.add_apply, Pi.neg_apply, WithLp.ofLp_zero, Pi.zero_apply] at h1 h2
  have hdiag : (arapArlocRepaired G x 0 *ᵥ (rloc 0).ofLp) 2 = 0 := by linarith
  have hnf0 : G.neighborFinset 0 = {1, 2, 3} := by ext k; fin_cases k <;> simp [G]
  rw [arapArlocRepaired_def, sum_lapMatrix_smul_sq_hatMatrix, hnf0, Matrix.neg_mulVec,
    Pi.neg_apply, neg_eq_zero] at hdiag
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ← hatMatrix_sub, ← toEuclideanLin_ofLp,
    map_add, LinearMap.add_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    hatMatrix_toEuclideanLin, WithLp.ofLp_add, Pi.add_apply] at hdiag
  have hc1 : (cross3 (x 1 - x 0) (cross3 (x 1 - x 0) (rloc 0))).ofLp 2 = -16 := by
    simp [x, rloc, r, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num
  have hc2 : (cross3 (x 2 - x 0) (cross3 (x 2 - x 0) (rloc 0))).ofLp 2 = -8 := by
    simp [x, rloc, r, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num
  have hc3 : (cross3 (x 3 - x 0) (cross3 (x 3 - x 0) (rloc 0))).ofLp 2 = -4 := by
    simp [x, rloc, r, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num
  linarith

/-- Strict positive definiteness of `arapWeightedMatrixRepaired` when `0 < N`, `0 < w₁`,
`0 < w₂`, `0 < w₃`, and every vertex has two adjacent neighbors whose edge vectors from `x i`
are non-collinear. -/
theorem posDef_arapWeightedMatrixRepaired_of_noncollinear {N : ℕ} {w₁ w₂ w₃ : ℝ}
    (hN : 0 < N) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {x : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i : Fin N, ∃ k₁ k₂ : Fin N,
      G.Adj i k₁ ∧ G.Adj i k₂ ∧ cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0) :
    (arapWeightedMatrixRepaired w₁ w₂ w₃ G x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_arapWeightedMatrixRepaired w₁ w₂ w₃ G x))
    fun u hu ↦ ?_
  refine lt_of_le_of_ne
    ((posSemidef_arapWeightedMatrixRepaired hw₁.le hw₂.le hw₃.le G x).dotProduct_mulVec_nonneg u)
    fun heq ↦ hu ?_
  set r := (arapUnpack u).1; set t := (arapUnpack u).2.1
  set rloc := (arapUnpack u).2.2.1; set z := (arapUnpack u).2.2.2
  have heq' : arapPack r t rloc z ⬝ᵥ
      (arapWeightedMatrixRepaired w₁ w₂ w₃ G x *ᵥ arapPack r t rloc z) = 0 := by
    dsimp only [r, t, rloc, z]; simpa only [star_trivial, arapPack_arapUnpack] using heq.symm
  rw [dotProduct_arapWeightedMatrixRepaired_mulVec] at heq'
  have hsplit := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp heq'
  have hsplit12 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp hsplit.1
  have hz : ∀ i : Fin N, z i = 0 := fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp
      ((mul_eq_zero.mp hsplit12.1).resolve_left hw₁.ne') i (Finset.mem_univ i)))
  have hglob : ∀ i : Fin N, cross3 r (x i) + t = 0 := fun i ↦ by
    simpa only [hz i, sub_zero] using norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp
        ((mul_eq_zero.mp hsplit12.2).resolve_left hw₂.ne') i (Finset.mem_univ i)))
  have hedge : ∀ i : Fin N, ∀ k ∈ G.neighborFinset i, cross3 (rloc i) (x k - x i) = 0 :=
    fun i k hk ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun m _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)).mp
        ((mul_eq_zero.mp hsplit.2).resolve_left hw₃.ne') i (Finset.mem_univ i)
      simpa only [hz k, hz i, sub_self, sub_zero] using norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp hi k hk))
  have hrloc : ∀ i : Fin N, rloc i = 0 := fun i ↦ by
    obtain ⟨k₁, k₂, hk₁, hk₂, hnc⟩ := hx i
    exact eq_zero_of_cross3_eq_zero (hedge i k₁ ((G.mem_neighborFinset i k₁).mpr hk₁))
      (hedge i k₂ ((G.mem_neighborFinset i k₂).mpr hk₂)) hnc
  let i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨k₁, k₂, _, _, hnc₀⟩ := hx i₀
  have hdiff : ∀ k : Fin N, cross3 r (x k - x i₀) = 0 := fun k ↦ by
    rw [cross3_sub_right, show cross3 r (x k) - cross3 r (x i₀) =
      (cross3 r (x k) + t) - (cross3 r (x i₀) + t) by abel, hglob k, hglob i₀, sub_self]
  have hr0 : r = 0 := eq_zero_of_cross3_eq_zero (hdiff k₁) (hdiff k₂) hnc₀
  have ht0 : t = 0 := by have hi := hglob i₀; rwa [hr0, cross3_zero_left, zero_add] at hi
  rw [← arapPack_arapUnpack u]; change arapPack r t rloc z = 0; rw [hr0, ht0]
  ext m; rw [← arapIdxEquiv_symm_apply N m]
  rcases (arapIdxEquiv N).symm m with a | a | ⟨j, a⟩ | ⟨j, a⟩ <;> simp [hrloc, hz]

/-- Existence and uniqueness of the global minimizer of `arapLinearizedObjective` when `0 < N`,
`0 < w₁`, `0 < w₂`, `0 < w₃`, and every vertex has two adjacent neighbors whose edge vectors
from `x i` are non-collinear. -/
theorem existsUnique_isMinOn_arapLinearizedObjective_of_noncollinear {N : ℕ} {w₁ w₂ w₃ : ℝ}
    (hN : 0 < N) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i : Fin N, ∃ k₁ k₂ : Fin N,
      G.Adj i k₁ ∧ G.Adj i k₂ ∧ cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0) :
    ∃! sol : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin N → EuclideanSpace ℝ (Fin 3)),
      ∀ r' t' rloc' z',
        arapLinearizedObjective w₁ w₂ w₃ G p x sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 ≤
          arapLinearizedObjective w₁ w₂ w₃ G p x r' t' rloc' z' := by
  have hpd := posDef_arapWeightedMatrixRepaired_of_noncollinear hN hw₁ hw₂ hw₃ G hx
  obtain ⟨u, hu⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hpd.isUnit)
    (arapWeightedRhs w₁ w₂ w₃ G p x)
  refine ⟨arapUnpack u, ?_, fun sol hsol ↦ ?_⟩
  · dsimp only
    rw [isMinOn_arapLinearizedObjective_iff hw₁.le hw₂ hw₃,
      ← arapWeightedMatrixRepaired_mulVec_eq_repaired_iff hw₂.ne' hw₃.ne',
      arapPack_arapUnpack]
    exact hu
  · dsimp only at hsol
    rw [isMinOn_arapLinearizedObjective_iff hw₁.le hw₂ hw₃,
      ← arapWeightedMatrixRepaired_mulVec_eq_repaired_iff hw₂.ne' hw₃.ne'] at hsol
    simpa only [arapUnpack_arapPack] using
      congrArg arapUnpack (hpd.mulVec_injective (hsol.trans hu.symm))

/-- Non-degenerate 4-vertex tetrahedron witness on `⊤ : SimpleGraph (Fin 4)` with
`w₁ = w₂ = w₃ = 1`: `arapWeightedMatrixRepaired` is strictly positive definite and
`arapLinearizedObjective` admits a unique global minimizer for every closest-point assignment. -/
theorem arap_tetrahedron_witness :
    let x : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![0, WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
    (arapWeightedMatrixRepaired 1 1 1 (⊤ : SimpleGraph (Fin 4)) x).PosDef ∧
      ∀ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
        ∃! sol : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
            (Fin 4 → EuclideanSpace ℝ (Fin 3)) × (Fin 4 → EuclideanSpace ℝ (Fin 3)),
          ∀ r' t' rloc' z',
            arapLinearizedObjective 1 1 1 (⊤ : SimpleGraph (Fin 4)) p x
                sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 ≤
              arapLinearizedObjective 1 1 1 (⊤ : SimpleGraph (Fin 4)) p x r' t' rloc' z' := by
  intro x
  have hne : ∀ (a : Fin 3) (u v : EuclideanSpace ℝ (Fin 3)),
      cross3 u v a ≠ 0 → cross3 u v ≠ 0 :=
    fun a u v ha h0 ↦ ha (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp a) h0)
  have hx : ∀ i : Fin 4, ∃ k₁ k₂ : Fin 4,
      (⊤ : SimpleGraph (Fin 4)).Adj i k₁ ∧ (⊤ : SimpleGraph (Fin 4)).Adj i k₂ ∧
        cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0 := by
    intro i; fin_cases i
    · exact ⟨1, 2, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 2, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 1, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 1, by decide, by decide, hne 1 _ _ (by simp [x, cross3_apply_one])⟩
  exact ⟨posDef_arapWeightedMatrixRepaired_of_noncollinear
      (by decide) zero_lt_one zero_lt_one zero_lt_one (⊤ : SimpleGraph (Fin 4)) hx,
    fun p ↦ existsUnique_isMinOn_arapLinearizedObjective_of_noncollinear
      (by decide) zero_lt_one zero_lt_one zero_lt_one (⊤ : SimpleGraph (Fin 4)) p x hx⟩

end MainTheorems

end Papers.arxiv_2401_02449
