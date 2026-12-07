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

public import Papers.arxiv_2401_02449.RigidGradients
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Linearized Rigid Surface Registration, Optimality, and Tikhonov Regularization

Assembly of the `(6 + 3 * N) × (6 + 3 * N)` symmetric block linear system for linearized rigid
surface registration in $\mathbb{R}^3$, equivalence with partial-gradient stationarity and global
optimality, strict positive definiteness and uniqueness under non-collinearity, Tikhonov
regularization yielding unconditional strict positive definiteness for $N > 0$, and a concrete
non-collinear triangle witness, proven under standard Lean axioms.

## Main declarations

- **Block linear system and packing**: `rigidBlockMatrix`, `rigidBlockMatrix_def`,
  `rigidBlockMatrix_apply`, `rigidMatrix`, `rigidMatrix_def`, `rigidMatrix_apply`, `rigidRhs`,
  `rigidRhs_def`, `rigidRhs_apply`, `rigidPack`, `rigidUnpack`, `rigidUnpack_rigidPack`,
  `rigidPack_rigidUnpack`.
- **Tikhonov rotation regularization**: `rigidTikhonovObjective`,
  `hasGradientAt_rigidTikhonovObjective_r`, `rigidTikhonov_r_stationarity_iff`,
  `rigidTikhonovBlockMatrix`, `rigidTikhonovMatrix`, `isSymm_rigidTikhonovMatrix`,
  `rigidTikhonovMatrix_mulVec_eq_iff`, `dotProduct_rigidTikhonovMatrix_mulVec`,
  `posSemidef_rigidTikhonovMatrix`, `rigidTikhonovObjective_sub_eq`,
  `isMinOn_rigidTikhonovObjective_iff`, `posDef_rigidTikhonovMatrix`,
  `existsUnique_isMinOn_rigidTikhonovObjective`.
- **Standard rigid optimality and non-collinearity**: `rigidMatrix_mulVec_eq_iff`,
  `isSymm_rigidMatrix`, `dotProduct_rigidMatrix_mulVec`, `posSemidef_rigidMatrix`,
  `rigidLinearizedObjective_sub_eq`, `isMinOn_rigidLinearizedObjective_iff`,
  `posDef_rigidMatrix_of_noncollinear`,
  `existsUnique_isMinOn_rigidLinearizedObjective_of_noncollinear`,
  `rigid_noncollinear_triangle_witness`.

## Source correspondence

From Dániel Unyi, *Nonrigid Surface Registration: Gradient Calculations*
(`arXiv:2401.02449v1`), Section 1 (rigid registration):
- Assembly of the `(6 + 3 * N)` linear system $\mathbf{A}\mathbf{x} = \mathbf{b}$
  (`main.tex:109-138`) and Tikhonov rotation regularization (`main.tex:87`).
- Symmetry, positive semidefiniteness, global optimality equivalence, and strict positive
  definiteness under non-collinearity.
-/

public section

namespace Papers.arxiv_2401_02449

open InnerProductGeometry Matrix
open scoped Matrix

/-! ### 1. Block linear system assembly, packing/unpacking, and Tikhonov definitions -/

/-- Block matrix indexed by `RigidIdx N` assembling `rigidArr` through `rigidAzz`. -/
noncomputable def rigidBlockMatrix {N : ℕ} (w₁ w₂ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (RigidIdx N) (RigidIdx N) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl a, Sum.inl b => rigidArr x a b
    | Sum.inl a, Sum.inr (Sum.inl b) => rigidAtr x a b
    | Sum.inl a, Sum.inr (Sum.inr jb) => rigidAzr x a jb
    | Sum.inr (Sum.inl a), Sum.inl b => rigidArt x a b
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => rigidAtt N a b
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr jb) => rigidAzt N a jb
    | Sum.inr (Sum.inr ia), Sum.inl b => rigidArz x ia b
    | Sum.inr (Sum.inr ia), Sum.inr (Sum.inl b) => rigidAtz N ia b
    | Sum.inr (Sum.inr ia), Sum.inr (Sum.inr jb) => rigidAzz N w₁ w₂ ia jb

/-- Definitional expansion of `rigidBlockMatrix`. -/
theorem rigidBlockMatrix_def {N : ℕ} (w₁ w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidBlockMatrix w₁ w₂ x = Matrix.of fun row col ↦ match row, col with
      | Sum.inl a, Sum.inl b => rigidArr x a b
      | Sum.inl a, Sum.inr (Sum.inl b) => rigidAtr x a b
      | Sum.inl a, Sum.inr (Sum.inr jb) => rigidAzr x a jb
      | Sum.inr (Sum.inl a), Sum.inl b => rigidArt x a b
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => rigidAtt N a b
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inr jb) => rigidAzt N a jb
      | Sum.inr (Sum.inr ia), Sum.inl b => rigidArz x ia b
      | Sum.inr (Sum.inr ia), Sum.inr (Sum.inl b) => rigidAtz N ia b
      | Sum.inr (Sum.inr ia), Sum.inr (Sum.inr jb) => rigidAzz N w₁ w₂ ia jb := by rfl

/-- Entry `(row, col)` of `rigidBlockMatrix w₁ w₂ x`. -/
@[simp, grind =]
theorem rigidBlockMatrix_apply {N : ℕ} (w₁ w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (row col : RigidIdx N) :
    rigidBlockMatrix w₁ w₂ x row col = match row, col with
      | Sum.inl a, Sum.inl b => rigidArr x a b
      | Sum.inl a, Sum.inr (Sum.inl b) => rigidAtr x a b
      | Sum.inl a, Sum.inr (Sum.inr jb) => rigidAzr x a jb
      | Sum.inr (Sum.inl a), Sum.inl b => rigidArt x a b
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => rigidAtt N a b
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inr jb) => rigidAzt N a jb
      | Sum.inr (Sum.inr ia), Sum.inl b => rigidArz x ia b
      | Sum.inr (Sum.inr ia), Sum.inr (Sum.inl b) => rigidAtz N ia b
      | Sum.inr (Sum.inr ia), Sum.inr (Sum.inr jb) => rigidAzz N w₁ w₂ ia jb := by rfl

/-- The `(6 + 3 * N) × (6 + 3 * N)` symmetric system matrix of linearized rigid registration. -/
noncomputable def rigidMatrix {N : ℕ} (w₁ w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin (6 + 3 * N)) (Fin (6 + 3 * N)) ℝ :=
  (rigidBlockMatrix w₁ w₂ x).submatrix (rigidIdxEquiv N).symm (rigidIdxEquiv N).symm

/-- Definitional expansion of `rigidMatrix`. -/
theorem rigidMatrix_def {N : ℕ} (w₁ w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidMatrix w₁ w₂ x = (rigidBlockMatrix w₁ w₂ x).submatrix
      (rigidIdxEquiv N).symm (rigidIdxEquiv N).symm := by rfl

/-- Entry `(i, j)` of `rigidMatrix w₁ w₂ x`. -/
@[simp, grind =]
theorem rigidMatrix_apply {N : ℕ} (w₁ w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin (6 + 3 * N)) : rigidMatrix w₁ w₂ x i j =
      rigidBlockMatrix w₁ w₂ x ((rigidIdxEquiv N).symm i) ((rigidIdxEquiv N).symm j) := by rfl

/-- Right-hand side vector `Fin (6 + 3 * N) → ℝ` of the linearized rigid registration system. -/
noncomputable def rigidRhs {N : ℕ} (w₁ w₂ : ℝ) (p x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Fin (6 + 3 * N) → ℝ := fun k ↦ match (rigidIdxEquiv N).symm k with
  | Sum.inl _a => 0 | Sum.inr (Sum.inl a) => (- ∑ i : Fin N, (x i).ofLp) a
  | Sum.inr (Sum.inr (i, a)) => ((w₁ / w₂) • (p i).ofLp + (x i).ofLp) a

/-- Definitional expansion of `rigidRhs`. -/
theorem rigidRhs_def {N : ℕ} (w₁ w₂ : ℝ) (p x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidRhs w₁ w₂ p x = fun k ↦ match (rigidIdxEquiv N).symm k with
      | Sum.inl _a => 0 | Sum.inr (Sum.inl a) => (- ∑ i : Fin N, (x i).ofLp) a
      | Sum.inr (Sum.inr (i, a)) => ((w₁ / w₂) • (p i).ofLp + (x i).ofLp) a := by rfl

/-- Coordinate `k` of `rigidRhs w₁ w₂ p x`. -/
@[simp, grind =]
theorem rigidRhs_apply {N : ℕ} (w₁ w₂ : ℝ) (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (k : Fin (6 + 3 * N)) : rigidRhs w₁ w₂ p x k = match (rigidIdxEquiv N).symm k with
  | Sum.inl _a => 0 | Sum.inr (Sum.inl a) => (- ∑ i : Fin N, (x i).ofLp) a
  | Sum.inr (Sum.inr (i, a)) => ((w₁ / w₂) • (p i).ofLp + (x i).ofLp) a := by rfl

/-- Pack `(r, t, z)` into a single vector in `Fin (6 + 3 * N) → ℝ`. -/
def rigidPack {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin (6 + 3 * N) → ℝ :=
  fun k ↦ match (rigidIdxEquiv N).symm k with
    | Sum.inl a => r a | Sum.inr (Sum.inl a) => t a | Sum.inr (Sum.inr (i, a)) => z i a

/-- Definitional expansion of `rigidPack`. -/
theorem rigidPack_def {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) : rigidPack r t z = fun k ↦
  match (rigidIdxEquiv N).symm k with
    | Sum.inl a => r a | Sum.inr (Sum.inl a) => t a | Sum.inr (Sum.inr (i, a)) => z i a := by rfl

/-- Coordinate `k` of `rigidPack r t z`. -/
@[simp, grind =]
theorem rigidPack_apply {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (k : Fin (6 + 3 * N)) : rigidPack r t z k =
  match (rigidIdxEquiv N).symm k with
    | Sum.inl a => r a | Sum.inr (Sum.inl a) => t a | Sum.inr (Sum.inr (i, a)) => z i a := by rfl

/-- Evaluation of `rigidPack r t z` on rotation block index `Sum.inl a`. -/
theorem rigidPack_inl {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    rigidPack r t z (rigidIdxEquiv N (Sum.inl a)) = r a := by
  rw [rigidPack_apply, Equiv.symm_apply_apply]

/-- Evaluation of `rigidPack r t z` on translation block index `Sum.inr (Sum.inl a)`. -/
theorem rigidPack_inr_inl {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    rigidPack r t z (rigidIdxEquiv N (Sum.inr (Sum.inl a))) = t a := by
  rw [rigidPack_apply, Equiv.symm_apply_apply]

/-- Evaluation of `rigidPack r t z` on target-point block index `Sum.inr (Sum.inr (i, a))`. -/
theorem rigidPack_inr_inr {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (a : Fin 3) :
    rigidPack r t z (rigidIdxEquiv N (Sum.inr (Sum.inr (i, a)))) = z i a := by
  rw [rigidPack_apply, Equiv.symm_apply_apply]

/-- Unpack a vector `u : Fin (6 + 3 * N) → ℝ` into `(r, t, z)`. -/
def rigidUnpack {N : ℕ} (u : Fin (6 + 3 * N) → ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × (Fin N → EuclideanSpace ℝ (Fin 3)) :=
  ( WithLp.toLp 2 fun a : Fin 3 ↦ u (rigidIdxEquiv N (Sum.inl a)),
    WithLp.toLp 2 fun a : Fin 3 ↦ u (rigidIdxEquiv N (Sum.inr (Sum.inl a))),
    fun i : Fin N ↦ WithLp.toLp 2 fun a : Fin 3 ↦ u (rigidIdxEquiv N (Sum.inr (Sum.inr (i, a)))) )

/-- Definitional expansion of `rigidUnpack`. -/
theorem rigidUnpack_def {N : ℕ} (u : Fin (6 + 3 * N) → ℝ) : rigidUnpack u =
    ( WithLp.toLp 2 fun a : Fin 3 ↦ u (rigidIdxEquiv N (Sum.inl a)),
      WithLp.toLp 2 fun a : Fin 3 ↦ u (rigidIdxEquiv N (Sum.inr (Sum.inl a))),
      fun i : Fin N ↦ WithLp.toLp 2 fun a : Fin 3 ↦
        u (rigidIdxEquiv N (Sum.inr (Sum.inr (i, a)))) ) := by rfl

/-- Coordinate `a` of `(rigidUnpack u).1`. -/
@[simp] theorem rigidUnpack_fst_apply {N : ℕ} (u : Fin (6 + 3 * N) → ℝ) (a : Fin 3) :
    (rigidUnpack u).1 a = u (rigidIdxEquiv N (Sum.inl a)) := by rfl

/-- Coordinate `a` of `(rigidUnpack u).2.1`. -/
@[simp] theorem rigidUnpack_snd_fst_apply {N : ℕ} (u : Fin (6 + 3 * N) → ℝ) (a : Fin 3) :
    (rigidUnpack u).2.1 a = u (rigidIdxEquiv N (Sum.inr (Sum.inl a))) := by rfl

/-- Coordinate `(i, a)` of `(rigidUnpack u).2.2`. -/
@[simp] theorem rigidUnpack_snd_snd_apply {N : ℕ} (u : Fin (6 + 3 * N) → ℝ)
    (i : Fin N) (a : Fin 3) :
    (rigidUnpack u).2.2 i a = u (rigidIdxEquiv N (Sum.inr (Sum.inr (i, a)))) := by rfl

/-- Unpacking a packed triple `(r, t, z)` recovers `(r, t, z)`. -/
@[simp] theorem rigidUnpack_rigidPack {N : ℕ} (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) : rigidUnpack (rigidPack r t z) = (r, t, z) := by
  ext a <;> simp

/-- Packing an unpacked vector `u` recovers `u`. -/
@[simp] theorem rigidPack_rigidUnpack {N : ℕ} (u : Fin (6 + 3 * N) → ℝ) :
    rigidPack (rigidUnpack u).1 (rigidUnpack u).2.1 (rigidUnpack u).2.2 = u := by
  ext k; obtain ⟨q, rfl⟩ := (rigidIdxEquiv N).surjective k; rcases q with a | a | ⟨i, a⟩ <;> simp

/-- Tikhonov-regularized linearized rigid registration objective adding `wreg * ‖r‖ ^ 2`. -/
noncomputable def rigidTikhonovObjective {N : ℕ} (w₁ w₂ wreg : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  rigidLinearizedObjective w₁ w₂ p x r t z + wreg * ‖r‖ ^ 2

/-- Definitional expansion of `rigidTikhonovObjective`. -/
theorem rigidTikhonovObjective_def {N : ℕ} (w₁ w₂ wreg : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidTikhonovObjective w₁ w₂ wreg p x r t z =
      rigidLinearizedObjective w₁ w₂ p x r t z + wreg * ‖r‖ ^ 2 := by rfl

/-- Exact partial gradient of `rigidTikhonovObjective` with respect to `r`. -/
theorem hasGradientAt_rigidTikhonovObjective_r {N : ℕ} (w₁ w₂ wreg : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun r' ↦ rigidTikhonovObjective w₁ w₂ wreg p x r' t z)
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) +
        (2 * wreg) • r) r := by
  have hreg : HasGradientAt (fun r' : EuclideanSpace ℝ (Fin 3) ↦ wreg * ‖r'‖ ^ 2)
      ((2 * wreg) • r) r := by
    simpa only [zero_add, smul_smul, mul_comm wreg 2] using
      hasGradientAt_const_mul wreg (hasGradientAt_norm_sq_add_const 0 r)
  simpa only [rigidTikhonovObjective_def] using
    hasGradientAt_add (hasGradientAt_rigidLinearizedObjective_r w₁ w₂ p x r t z) hreg

/-- Stationarity equivalence for the `r`-gradient of `rigidTikhonovObjective` when `w₂ ≠ 0`. -/
theorem rigidTikhonov_r_stationarity_iff {N : ℕ} {w₂ wreg : ℝ} (hw₂ : w₂ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) +
        (2 * wreg) • r = 0) ↔
      ((- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i) +
          (wreg / w₂) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ r.ofLp +
        (∑ i : Fin N, hatMatrix (x i)) *ᵥ t.ofLp -
        ∑ i : Fin N, hatMatrix (x i) *ᵥ (z i).ofLp = 0) := by
  have heq : (2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) +
      (2 * wreg) • r = (2 * w₂) • (∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) +
        (wreg / w₂) • r) := by
    rw [smul_add, smul_smul, show (2 * w₂) * (wreg / w₂) = 2 * wreg by field_simp [hw₂]]
  have hof : ∀ v : EuclideanSpace ℝ (Fin 3), v = 0 ↔ v.ofLp = 0 := fun v ↦
    ⟨fun h ↦ by rw [h, WithLp.ofLp_zero], fun h ↦ by ext a; exact congrFun h a⟩
  rw [heq, smul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hw₂), hof, WithLp.ofLp_add,
    WithLp.ofLp_smul, sum_cross3_residual_ofLp, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  constructor <;> intro h <;> ext a <;> have ha := congrFun h a <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at ha ⊢ <;> linarith

/-- Block matrix indexed by `RigidIdx N` for the Tikhonov-regularized system,
adding `(wreg / w₂) • 1` to the `A_{rr}` block. -/
noncomputable def rigidTikhonovBlockMatrix {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (RigidIdx N) (RigidIdx N) ℝ :=
  Matrix.of fun row col ↦ rigidBlockMatrix w₁ w₂ x row col + match row, col with
    | Sum.inl a, Sum.inl b => ((wreg / w₂) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b | _, _ => 0

/-- Definitional expansion of `rigidTikhonovBlockMatrix`. -/
theorem rigidTikhonovBlockMatrix_def {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : rigidTikhonovBlockMatrix w₁ w₂ wreg x =
  Matrix.of fun row col ↦ rigidBlockMatrix w₁ w₂ x row col + match row, col with
    | Sum.inl a, Sum.inl b => ((wreg / w₂) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b
    | _, _ => 0 := by rfl

/-- Entry `(row, col)` of `rigidTikhonovBlockMatrix w₁ w₂ wreg x`. -/
@[simp, grind =]
theorem rigidTikhonovBlockMatrix_apply {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (row col : RigidIdx N) :
    rigidTikhonovBlockMatrix w₁ w₂ wreg x row col = rigidBlockMatrix w₁ w₂ x row col +
      match row, col with
      | Sum.inl a, Sum.inl b => ((wreg / w₂) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b
      | _, _ => 0 := by rfl

/-- The `(6 + 3 * N) × (6 + 3 * N)` symmetric Tikhonov-regularized system matrix. -/
noncomputable def rigidTikhonovMatrix {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin (6 + 3 * N)) (Fin (6 + 3 * N)) ℝ :=
  (rigidTikhonovBlockMatrix w₁ w₂ wreg x).submatrix (rigidIdxEquiv N).symm (rigidIdxEquiv N).symm

/-- Definitional expansion of `rigidTikhonovMatrix`. -/
theorem rigidTikhonovMatrix_def {N : ℕ} (w₁ w₂ wreg : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidTikhonovMatrix w₁ w₂ wreg x = (rigidTikhonovBlockMatrix w₁ w₂ wreg x).submatrix
      (rigidIdxEquiv N).symm (rigidIdxEquiv N).symm := by rfl

/-- Entry `(i, j)` of `rigidTikhonovMatrix w₁ w₂ wreg x`. -/
@[simp, grind =]
theorem rigidTikhonovMatrix_apply {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin (6 + 3 * N)) :
    rigidTikhonovMatrix w₁ w₂ wreg x i j = rigidTikhonovBlockMatrix w₁ w₂ wreg x
      ((rigidIdxEquiv N).symm i) ((rigidIdxEquiv N).symm j) := by rfl

/-! ### 2. Unified Tikhonov system: stationarity, symmetry, quadratic form, optimality -/

private lemma rigidPack_zero {N : ℕ} :
    rigidPack (0 : EuclideanSpace ℝ (Fin 3)) 0 (0 : Fin N → EuclideanSpace ℝ (Fin 3)) = 0 := by
  ext k; obtain ⟨q, rfl⟩ := (rigidIdxEquiv N).surjective k; rcases q with a | a | ⟨i, a⟩ <;> simp

private lemma rigidMatrix_eq_tikhonov_zero {N : ℕ} (w₁ w₂ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidMatrix w₁ w₂ x = rigidTikhonovMatrix w₁ w₂ 0 x := by
  ext i j
  simp only [rigidMatrix_apply, rigidTikhonovMatrix_apply, rigidTikhonovBlockMatrix_apply,
    zero_div, zero_smul]
  rcases (rigidIdxEquiv N).symm i with a | a | ⟨i', a⟩ <;>
    rcases (rigidIdxEquiv N).symm j with b | b | ⟨j', b⟩ <;> simp

private lemma rigidAzt_pair {N : ℕ} (a : Fin 3) (i : Fin N) (b : Fin 3) :
    rigidAzt N a (i, b) = -(1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
  rw [rigidAzt_apply]

private lemma sum_smul_one_mul (c : ℝ) (f : Fin 3 → ℝ) (a : Fin 3) :
    (∑ b : Fin 3, (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b * f b) = c * f a := by
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_neg_one_mul (f : Fin 3 → ℝ) (a : Fin 3) :
    (∑ b : Fin 3, -(1 : Matrix (Fin 3) (Fin 3) ℝ) a b * f b) = -f a := by
  simp only [neg_mul, Finset.sum_neg_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma rigidTikhonovMatrix_mulVec_inl {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ) (a : Fin 3) :
    let r := (rigidUnpack u).1; let t := (rigidUnpack u).2.1; let z := (rigidUnpack u).2.2
    (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ u) (rigidIdxEquiv N (Sum.inl a)) =
      ((- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i) +
          (wreg / w₂) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ r.ofLp +
        (∑ i : Fin N, hatMatrix (x i)) *ᵥ t.ofLp -
        ∑ i : Fin N, hatMatrix (x i) *ᵥ (z i).ofLp) a := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (rigidIdxEquiv N)]
  simp only [rigidTikhonovMatrix_apply, rigidTikhonovBlockMatrix_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, rigidBlockMatrix_apply, rigidArr_apply,
    rigidAtr_apply, rigidAzr_apply, add_zero]
  simp only [add_mul, Finset.sum_add_distrib, sum_smul_one_mul, neg_mul, Finset.sum_neg_distrib,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_apply,
    rigidUnpack_fst_apply, rigidUnpack_snd_fst_apply, rigidUnpack_snd_snd_apply]
  ring

private lemma rigidTikhonovMatrix_mulVec_inr_inl {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ) (a : Fin 3) :
    let r := (rigidUnpack u).1; let t := (rigidUnpack u).2.1; let z := (rigidUnpack u).2.2
    (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ u) (rigidIdxEquiv N (Sum.inr (Sum.inl a))) =
      (- (∑ i : Fin N, hatMatrix (x i)) *ᵥ r.ofLp + (N : ℝ) • t.ofLp -
        ∑ i : Fin N, (z i).ofLp) a := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (rigidIdxEquiv N)]
  simp only [rigidTikhonovMatrix_apply, rigidTikhonovBlockMatrix_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, rigidBlockMatrix_apply, rigidArt_apply,
    rigidAtt_apply, rigidAzt_pair, add_zero, sum_smul_one_mul, Finset.sum_neg_distrib,
    Matrix.neg_apply, neg_mul, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.neg_mulVec, Matrix.mulVec, dotProduct, Finset.sum_apply,
    rigidUnpack_fst_apply, rigidUnpack_snd_fst_apply, rigidUnpack_snd_snd_apply]
  ring

private lemma rigidTikhonovMatrix_mulVec_inr_inr {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ)
    (i : Fin N) (a : Fin 3) :
    let r := (rigidUnpack u).1; let t := (rigidUnpack u).2.1; let z := (rigidUnpack u).2.2
    (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ u) (rigidIdxEquiv N (Sum.inr (Sum.inr (i, a)))) =
      (hatMatrix (x i) *ᵥ r.ofLp - t.ofLp + (1 + w₁ / w₂) • (z i).ofLp) a := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (rigidIdxEquiv N)]
  simp only [rigidTikhonovMatrix_apply, rigidTikhonovBlockMatrix_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, rigidBlockMatrix_apply, rigidArz_apply,
    rigidAtz_apply, rigidAzz_apply, add_zero]
  have hz : (∑ j : Fin N, ∑ b : Fin 3,
      (if i = j then (1 + w₁ / w₂) * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b else 0) *
        u (rigidIdxEquiv N (Sum.inr (Sum.inr (j, b))))) =
      (1 + w₁ / w₂) * u (rigidIdxEquiv N (Sum.inr (Sum.inr (i, a)))) := by
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [sum_neg_one_mul, hz, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, rigidUnpack_fst_apply, rigidUnpack_snd_fst_apply,
    rigidUnpack_snd_snd_apply]
  ring

private lemma hatMatrix_entry_swap (u : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    hatMatrix u a b = -hatMatrix u b a := by
  have h := congrFun (congrFun (hatMatrix_transpose u) a) b
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith

/-- Symmetry of `rigidTikhonovMatrix w₁ w₂ wreg x`. -/
theorem isSymm_rigidTikhonovMatrix {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : (rigidTikhonovMatrix w₁ w₂ wreg x).IsSymm := by
  have hblock : (rigidTikhonovBlockMatrix w₁ w₂ wreg x).IsSymm := by
    ext row col
    simp only [Matrix.transpose_apply, rigidTikhonovBlockMatrix_apply, rigidBlockMatrix_apply]
    rcases row with a | a | ⟨i, a⟩ <;> rcases col with b | b | ⟨j, b⟩
    · have hsq : (- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i))ᵀ =
          - ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i) := by
        rw [Matrix.transpose_neg, Matrix.transpose_sum]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Matrix.transpose_mul, hatMatrix_transpose, neg_mul_neg]
      have hba : (- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)) b a =
          (- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)) a b := by
        simpa only [Matrix.transpose_apply] using congrFun (congrFun hsq a) b
      have hone : (a = b) ↔ (b = a) := eq_comm
      simp only [rigidArr_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hba, hone]
    · simp only [rigidArt_apply, rigidAtr_apply, add_zero, Matrix.neg_apply, Matrix.sum_apply,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (hatMatrix_entry_swap (x k) a b).symm
    · simp only [rigidArz_apply, rigidAzr_apply, add_zero]; exact hatMatrix_entry_swap (x j) b a
    · simp only [rigidAtr_apply, rigidArt_apply, add_zero, Matrix.neg_apply, Matrix.sum_apply,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hatMatrix_entry_swap (x k) b a
    · simp [rigidAtt_apply, Matrix.one_apply, eq_comm]
    · simp [rigidAtz_apply, rigidAzt_apply, Matrix.one_apply, eq_comm]
    · simp only [rigidAzr_apply, rigidArz_apply, add_zero]
      exact (hatMatrix_entry_swap (x i) a b).symm
    · simp [rigidAzt_apply, rigidAtz_apply, Matrix.one_apply, eq_comm]
    · simp only [rigidAzz_apply, add_zero]
      by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply, eq_comm]
      · simp [hij, Ne.symm hij]
  rw [rigidTikhonovMatrix_def, Matrix.IsSymm, Matrix.transpose_submatrix, hblock.eq]

/-- Equivalence between the Tikhonov-regularized linear system and the three partial gradient
stationarity equations when `w₂ ≠ 0`. -/
theorem rigidTikhonovMatrix_mulVec_eq_iff {N : ℕ} {w₁ w₂ wreg : ℝ} (hw₂ : w₂ ≠ 0)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ rigidPack r t z = rigidRhs w₁ w₂ p x ↔
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) +
          (2 * wreg) • r = 0) ∧
        ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) = 0) ∧
        (∀ j : Fin N,
          (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t)) = 0) := by
  rw [rigidTikhonov_r_stationarity_iff hw₂, rigid_t_stationarity_iff hw₂]
  simp_rw [rigid_z_stationarity_iff hw₂]
  constructor
  · intro h; refine ⟨?_, ?_, fun j ↦ ?_⟩ <;> ext a
    · have ha := congrFun h (rigidIdxEquiv N (Sum.inl a))
      rwa [rigidTikhonovMatrix_mulVec_inl, rigidUnpack_rigidPack, rigidRhs_apply,
        Equiv.symm_apply_apply] at ha
    · have ha := congrFun h (rigidIdxEquiv N (Sum.inr (Sum.inl a)))
      rwa [rigidTikhonovMatrix_mulVec_inr_inl, rigidUnpack_rigidPack, rigidRhs_apply,
        Equiv.symm_apply_apply] at ha
    · have ha := congrFun h (rigidIdxEquiv N (Sum.inr (Sum.inr (j, a))))
      rwa [rigidTikhonovMatrix_mulVec_inr_inr, rigidUnpack_rigidPack, rigidRhs_apply,
        Equiv.symm_apply_apply] at ha
  · rintro ⟨hr, ht, hz⟩; ext k; obtain ⟨q, rfl⟩ := (rigidIdxEquiv N).surjective k
    rcases q with a | a | ⟨j, a⟩
    · rw [rigidTikhonovMatrix_mulVec_inl, rigidUnpack_rigidPack, rigidRhs_apply,
        Equiv.symm_apply_apply]; exact congrFun hr a
    · rw [rigidTikhonovMatrix_mulVec_inr_inl, rigidUnpack_rigidPack, rigidRhs_apply,
        Equiv.symm_apply_apply]; exact congrFun ht a
    · rw [rigidTikhonovMatrix_mulVec_inr_inr, rigidUnpack_rigidPack, rigidRhs_apply,
        Equiv.symm_apply_apply]; exact congrFun (hz j) a

private lemma rigidTikhonovMatrix_mulVec_inl_cross3 {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ) (a : Fin 3) :
    let r := (rigidUnpack u).1; let t := (rigidUnpack u).2.1; let z := (rigidUnpack u).2.2
    (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ u) (rigidIdxEquiv N (Sum.inl a)) =
      (∑ i : Fin N, cross3 (x i) (cross3 r (x i) + t - z i) + (wreg / w₂) • r).ofLp a := by
  intro r t z
  simp_rw [show ∀ i : Fin N, cross3 (x i) (cross3 r (x i) + t - z i) =
      cross3 (x i) (x i + cross3 r (x i) + t - z i) from fun i ↦ by
    rw [show x i + cross3 r (x i) + t - z i = x i + (cross3 r (x i) + (t - z i)) by abel,
      cross3_add_right, cross3_self, zero_add, ← add_sub_assoc]]
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, sum_cross3_residual_ofLp,
    rigidTikhonovMatrix_mulVec_inl, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [r, t, z]; ring

private lemma rigidTikhonovMatrix_mulVec_inr_inl_cross3 {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ) (a : Fin 3) :
    let r := (rigidUnpack u).1; let t := (rigidUnpack u).2.1; let z := (rigidUnpack u).2.2
    (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ u) (rigidIdxEquiv N (Sum.inr (Sum.inl a))) =
      (∑ i : Fin N, (cross3 r (x i) + t - z i)).ofLp a := by
  intro r t z; rw [rigidTikhonovMatrix_mulVec_inr_inl]
  have hsum : ∑ i : Fin N, (cross3 r (x i) + t - z i) =
      (-(∑ i : Fin N, hatMatrix (x i)).toEuclideanLin r) + (N : ℝ) • t - ∑ i : Fin N, z i := by
    simp_rw [cross3_eq_neg_hatMatrix, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N t]
    congr 3; rw [← LinearMap.sum_apply, ← map_sum]
  rw [hsum, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum]
  dsimp only [r, t, z]; rw [Matrix.neg_mulVec]

private lemma rigidTikhonovMatrix_mulVec_inr_inr_cross3 {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ)
    (i : Fin N) (a : Fin 3) :
    let r := (rigidUnpack u).1; let t := (rigidUnpack u).2.1; let z := (rigidUnpack u).2.2
    (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ u) (rigidIdxEquiv N (Sum.inr (Sum.inr (i, a)))) =
      ((w₁ / w₂) • z i - (cross3 r (x i) + t - z i)).ofLp a := by
  intro r t z; rw [rigidTikhonovMatrix_mulVec_inr_inr, cross3_eq_neg_hatMatrix]
  rw [show (w₁ / w₂) • z i - (-(hatMatrix (x i)).toEuclideanLin r + t - z i) =
      (hatMatrix (x i)).toEuclideanLin r - t + (1 + w₁ / w₂) • z i by
    rw [add_smul, one_smul]; abel]
  rw [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

private lemma dotProduct_rigidPack_tikhonovMulVec {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r' t' r t : EuclideanSpace ℝ (Fin 3)) (z' z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidPack r' t' z' ⬝ᵥ (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ rigidPack r t z) =
      ∑ i : Fin N, inner ℝ (cross3 r' (x i) + t' - z' i) (cross3 r (x i) + t - z i) +
        (w₁ / w₂) * ∑ i : Fin N, inner ℝ (z' i) (z i) + (wreg / w₂) * inner ℝ r' r := by
  rw [dotProduct, ← Equiv.sum_comp (rigidIdxEquiv N)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, rigidTikhonovMatrix_mulVec_inl_cross3,
    rigidTikhonovMatrix_mulVec_inr_inl_cross3, rigidTikhonovMatrix_mulVec_inr_inr_cross3,
    rigidUnpack_rigidPack, rigidPack_inl, rigidPack_inr_inl, rigidPack_inr_inr]
  have hr : r'.ofLp ⬝ᵥ (∑ i : Fin N, cross3 (x i) (cross3 r (x i) + t - z i) +
      (wreg / w₂) • r).ofLp = (∑ i : Fin N, inner ℝ (cross3 r' (x i))
        (cross3 r (x i) + t - z i)) + (wreg / w₂) * inner ℝ r' r := by
    rw [← inner_euclidean3_eq_dot, inner_add_right, inner_sum, inner_smul_right]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ inner_cross3_right r' (x i) _
  have ht : t'.ofLp ⬝ᵥ (∑ i : Fin N, (cross3 r (x i) + t - z i)).ofLp =
      ∑ i : Fin N, inner ℝ t' (cross3 r (x i) + t - z i) := by
    rw [← inner_euclidean3_eq_dot, inner_sum]
  have hz : ∀ i : Fin N, (z' i).ofLp ⬝ᵥ ((w₁ / w₂) • z i - (cross3 r (x i) + t - z i)).ofLp =
      inner ℝ (-z' i) (cross3 r (x i) + t - z i) + (w₁ / w₂) * inner ℝ (z' i) (z i) := fun i ↦ by
    rw [← inner_euclidean3_eq_dot, inner_sub_right, inner_smul_right, inner_neg_left]; ring
  change r'.ofLp ⬝ᵥ _ + (t'.ofLp ⬝ᵥ _ + ∑ i, (z' i).ofLp ⬝ᵥ _) = _
  simp only [hr, ht, hz, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : (∑ i : Fin N, inner ℝ (cross3 r' (x i)) (cross3 r (x i) + t - z i)) +
      ∑ i : Fin N, inner ℝ t' (cross3 r (x i) + t - z i) +
      ∑ i : Fin N, inner ℝ (-z' i) (cross3 r (x i) + t - z i) =
      ∑ i : Fin N, inner ℝ (cross3 r' (x i) + t' - z' i) (cross3 r (x i) + t - z i) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← inner_add_left, ← inner_add_left, ← sub_eq_add_neg]
  linarith

/-- Quadratic form identity for `rigidTikhonovMatrix w₁ w₂ wreg x`. -/
theorem dotProduct_rigidTikhonovMatrix_mulVec {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ) :
    let r := (rigidUnpack u).1; let t := (rigidUnpack u).2.1; let z := (rigidUnpack u).2.2
    u ⬝ᵥ (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ u) =
      ∑ i : Fin N, ‖cross3 r (x i) + t - z i‖ ^ 2 +
        (w₁ / w₂) * ∑ i : Fin N, ‖z i‖ ^ 2 + (wreg / w₂) * ‖r‖ ^ 2 := by
  intro r t z; dsimp only [r, t, z]
  conv_lhs => rw [← rigidPack_rigidUnpack u]
  rw [dotProduct_rigidPack_tikhonovMulVec]; simp_rw [real_inner_self_eq_norm_sq]

/-- Quadratic form identity for `rigidTikhonovMatrix` specialized to `rigidPack r t z`. -/
@[simp]
theorem dotProduct_rigidTikhonovMatrix_mulVec_rigidPack {N : ℕ} (w₁ w₂ wreg : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidPack r t z ⬝ᵥ (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ rigidPack r t z) =
      ∑ i : Fin N, ‖cross3 r (x i) + t - z i‖ ^ 2 +
        (w₁ / w₂) * ∑ i : Fin N, ‖z i‖ ^ 2 + (wreg / w₂) * ‖r‖ ^ 2 := by
  simpa only [rigidUnpack_rigidPack] using
    dotProduct_rigidTikhonovMatrix_mulVec w₁ w₂ wreg x (rigidPack r t z)

/-- Positive semidefiniteness of `rigidTikhonovMatrix w₁ w₂ wreg x` when `0 ≤ w₁`, `0 < w₂`, and
`0 ≤ wreg`. -/
theorem posSemidef_rigidTikhonovMatrix {N : ℕ} {w₁ w₂ wreg : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂) (hwreg : 0 ≤ wreg)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : (rigidTikhonovMatrix w₁ w₂ wreg x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_rigidTikhonovMatrix w₁ w₂ wreg x)) fun u ↦ ?_
  rw [star_trivial, dotProduct_rigidTikhonovMatrix_mulVec]
  have h1 : 0 ≤ w₁ / w₂ := div_nonneg hw₁ hw₂.le
  have h2 : 0 ≤ wreg / w₂ := div_nonneg hwreg hw₂.le
  positivity

private lemma dotProduct_rigidPack_rhs {N : ℕ} (w₁ w₂ : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (dr dt : EuclideanSpace ℝ (Fin 3)) (dz : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidPack dr dt dz ⬝ᵥ rigidRhs w₁ w₂ p x =
      (∑ i : Fin N, inner ℝ (cross3 dr (x i) + dt - dz i) (-x i)) +
        (w₁ / w₂) * ∑ i : Fin N, inner ℝ (dz i) (p i) := by
  rw [dotProduct, ← Equiv.sum_comp (rigidIdxEquiv N)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, rigidPack_inl, rigidRhs_apply,
    Equiv.symm_apply_apply, mul_zero, Finset.sum_const_zero, zero_add, rigidPack_inr_inl,
    rigidPack_inr_inr]
  have ht : dt.ofLp ⬝ᵥ (-∑ i : Fin N, (x i).ofLp) = ∑ i : Fin N, inner ℝ dt (-x i) := by
    rw [show (-∑ i : Fin N, (x i).ofLp) = (∑ i : Fin N, -x i).ofLp by
      ext a; simp [Finset.sum_neg_distrib], ← inner_euclidean3_eq_dot, inner_sum]
  have hz : ∀ i : Fin N, (dz i).ofLp ⬝ᵥ ((w₁ / w₂) • (p i).ofLp + (x i).ofLp) =
      inner ℝ (-dz i) (-x i) + (w₁ / w₂) * inner ℝ (dz i) (p i) := fun i ↦ by
    rw [← WithLp.ofLp_smul, ← WithLp.ofLp_add, ← inner_euclidean3_eq_dot, inner_add_right,
      inner_smul_right, inner_neg_left, inner_neg_right, neg_neg]; ring
  change dt.ofLp ⬝ᵥ _ + ∑ i, (dz i).ofLp ⬝ᵥ _ = _
  simp only [ht, hz, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sub_left, inner_add_left,
    show inner ℝ (cross3 dr (x i)) (-x i) = 0 by
      rw [inner_neg_right, inner_cross3_right_self, neg_zero],
    zero_add, ← inner_sub_left, ← inner_add_left, ← sub_eq_add_neg]

private lemma two_inner_sub_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    2 * inner ℝ (v - u) u + ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - ‖u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
  rw [real_inner_comm u v]; ring

private lemma sum_norm_sq_sub_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f g : ι → E) : (∑ i, ‖g i‖ ^ 2) - ∑ i, ‖f i‖ ^ 2 =
      2 * ∑ i, inner ℝ (g i - f i) (f i) + ∑ i, ‖g i - f i‖ ^ 2 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (two_inner_sub_add_norm_sq (f i) (g i)).symm

/-- Exact quadratic excess identity for `rigidTikhonovObjective` when `w₂ ≠ 0`. -/
theorem rigidTikhonovObjective_sub_eq {N : ℕ} {w₁ w₂ : ℝ} (hw₂ : w₂ ≠ 0) (wreg : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (r' t' : EuclideanSpace ℝ (Fin 3)) (z' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidTikhonovObjective w₁ w₂ wreg p x r' t' z' -
        rigidTikhonovObjective w₁ w₂ wreg p x r t z =
      2 * w₂ * (rigidPack (r' - r) (t' - t) (z' - z) ⬝ᵥ
        (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ rigidPack r t z - rigidRhs w₁ w₂ p x)) +
      w₂ * (rigidPack (r' - r) (t' - t) (z' - z) ⬝ᵥ
        (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ rigidPack (r' - r) (t' - t) (z' - z))) := by
  set dr := r' - r; set dt := t' - t; set dz := z' - z
  have hlin : rigidPack dr dt dz ⬝ᵥ
      (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ rigidPack r t z - rigidRhs w₁ w₂ p x) =
      (∑ i : Fin N, inner ℝ (cross3 dr (x i) + dt - dz i) (x i + cross3 r (x i) + t - z i)) +
        (w₁ / w₂) * ∑ i : Fin N, inner ℝ (dz i) (z i - p i) + (wreg / w₂) * inner ℝ dr r := by
    rw [dotProduct_sub, dotProduct_rigidPack_tikhonovMulVec, dotProduct_rigidPack_rhs]
    have h1 : (∑ i : Fin N, inner ℝ (cross3 dr (x i) + dt - dz i) (cross3 r (x i) + t - z i)) -
        ∑ i : Fin N, inner ℝ (cross3 dr (x i) + dt - dz i) (-x i) =
        ∑ i : Fin N, inner ℝ (cross3 dr (x i) + dt - dz i) (x i + cross3 r (x i) + t - z i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← inner_sub_right]; congr 1; abel
    have h2 : (w₁ / w₂) * (∑ i : Fin N, inner ℝ (dz i) (z i)) -
        (w₁ / w₂) * ∑ i : Fin N, inner ℝ (dz i) (p i) =
        (w₁ / w₂) * ∑ i : Fin N, inner ℝ (dz i) (z i - p i) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (inner_sub_right _ _ _).symm
    linarith
  have hS1 := sum_norm_sq_sub_eq (fun i : Fin N ↦ x i + cross3 r (x i) + t - z i)
    (fun i : Fin N ↦ x i + cross3 r' (x i) + t' - z' i)
  have hS2 := sum_norm_sq_sub_eq (fun i : Fin N ↦ z i - p i) (fun i : Fin N ↦ z' i - p i)
  simp_rw [show ∀ i : Fin N, (x i + cross3 r' (x i) + t' - z' i) -
      (x i + cross3 r (x i) + t - z i) = cross3 dr (x i) + dt - dz i from fun i ↦ by
    simp only [dr, dt, dz, Pi.sub_apply, cross3_sub_left]; abel] at hS1
  simp_rw [show ∀ i : Fin N, (z' i - p i) - (z i - p i) = dz i from fun i ↦ by
    simp only [dz, Pi.sub_apply]; abel, norm_sub_rev _ (p _)] at hS2
  rw [hlin, dotProduct_rigidPack_tikhonovMulVec]; simp_rw [real_inner_self_eq_norm_sq]
  rw [rigidTikhonovObjective_def, rigidTikhonovObjective_def,
    rigidLinearizedObjective_def, rigidLinearizedObjective_def]
  rw [show (w₁ * ∑ i : Fin N, ‖p i - z' i‖ ^ 2 +
      w₂ * ∑ i : Fin N, ‖x i + cross3 r' (x i) + t' - z' i‖ ^ 2 + wreg * ‖r'‖ ^ 2) -
      (w₁ * ∑ i : Fin N, ‖p i - z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖x i + cross3 r (x i) + t - z i‖ ^ 2 + wreg * ‖r‖ ^ 2) =
      w₁ * ((∑ i : Fin N, ‖p i - z' i‖ ^ 2) - ∑ i : Fin N, ‖p i - z i‖ ^ 2) +
      w₂ * ((∑ i : Fin N, ‖x i + cross3 r' (x i) + t' - z' i‖ ^ 2) -
        ∑ i : Fin N, ‖x i + cross3 r (x i) + t - z i‖ ^ 2) +
      wreg * (‖r'‖ ^ 2 - ‖r‖ ^ 2) by ring, hS1, hS2, (two_inner_sub_add_norm_sq r r').symm]
  field_simp [hw₂]; ring

private lemma hasGradientAt_eq_zero_of_forall_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g a : E} (hf : HasGradientAt f g a) (hmin : ∀ y, f a ≤ f y) : g = 0 := by
  have hloc : IsLocalMin f a := Filter.Eventually.of_forall hmin
  exact (InnerProductSpace.toDual ℝ E).injective
    ((hloc.hasFDerivAt_eq_zero hf.hasFDerivAt).trans (map_zero _).symm)

/-- Global optimality equivalence for `rigidTikhonovObjective` when `0 ≤ w₁`, `0 < w₂`, and
`0 ≤ wreg`. -/
theorem isMinOn_rigidTikhonovObjective_iff {N : ℕ} {w₁ w₂ wreg : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂) (hwreg : 0 ≤ wreg)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∀ r' t' z', rigidTikhonovObjective w₁ w₂ wreg p x r t z ≤
        rigidTikhonovObjective w₁ w₂ wreg p x r' t' z') ↔
      rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ rigidPack r t z = rigidRhs w₁ w₂ p x := by
  rw [rigidTikhonovMatrix_mulVec_eq_iff hw₂.ne']
  constructor
  · intro hmin
    refine ⟨hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_rigidTikhonovObjective_r w₁ w₂ wreg p x r t z) (fun r' ↦ hmin r' t z),
      hasGradientAt_eq_zero_of_forall_le
        ((hasGradientAt_rigidLinearizedObjective_t w₁ w₂ p x r t z).add_const (wreg * ‖r‖ ^ 2))
        (fun t' ↦ hmin r t' z),
      fun j ↦ hasGradientAt_eq_zero_of_forall_le
        ((hasGradientAt_rigidLinearizedObjective_z w₁ w₂ p x r t z j).add_const (wreg * ‖r‖ ^ 2))
        fun zj ↦ by rw [Function.update_eq_self]; exact hmin r t (Function.update z j zj)⟩
  · intro hstat r' t' z'
    have hsol := (rigidTikhonovMatrix_mulVec_eq_iff hw₂.ne' p x r t z).mpr hstat
    have hsub := rigidTikhonovObjective_sub_eq (w₁ := w₁) hw₂.ne' wreg p x r t z r' t' z'
    rw [hsol, sub_self, dotProduct_zero, mul_zero, zero_add] at hsub
    have hpsd : 0 ≤ rigidPack (r' - r) (t' - t) (z' - z) ⬝ᵥ
        (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ rigidPack (r' - r) (t' - t) (z' - z)) := by
      simpa only [star_trivial] using
        (posSemidef_rigidTikhonovMatrix hw₁ hw₂ hwreg x).dotProduct_mulVec_nonneg _
    linarith [mul_nonneg hw₂.le hpsd]

private lemma tikhonov_dotProduct_eq_zero {N : ℕ} {w₁ w₂ wreg : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hwreg : 0 ≤ wreg)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ)
    (hu : star u ⬝ᵥ (rigidTikhonovMatrix w₁ w₂ wreg x *ᵥ u) = 0) :
    (∀ m : Fin N, (rigidUnpack u).2.2 m = 0) ∧
      (∀ m : Fin N, cross3 (rigidUnpack u).1 (x m) + (rigidUnpack u).2.1 = 0) ∧
      (wreg / w₂) * ‖(rigidUnpack u).1‖ ^ 2 = 0 := by
  rw [star_trivial, dotProduct_rigidTikhonovMatrix_mulVec] at hu
  set r := (rigidUnpack u).1; set t := (rigidUnpack u).2.1; set z := (rigidUnpack u).2.2
  have h1_nn : 0 ≤ ∑ m : Fin N, ‖cross3 r (x m) + t - z m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_nn : 0 ≤ (w₁ / w₂) * ∑ m : Fin N, ‖z m‖ ^ 2 :=
    mul_nonneg (div_nonneg hw₁.le hw₂.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h12 := (add_eq_zero_iff_of_nonneg (add_nonneg h1_nn h2_nn)
    (mul_nonneg (div_nonneg hwreg hw₂.le) (sq_nonneg _))).mp hu
  have h1 := (add_eq_zero_iff_of_nonneg h1_nn h2_nn).mp h12.1
  have hz_sum := (mul_eq_zero.mp h1.2).resolve_left (div_ne_zero hw₁.ne' hw₂.ne')
  have hz : ∀ m : Fin N, z m = 0 := fun m ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hz_sum m (Finset.mem_univ m)))
  have hlin : ∀ m : Fin N, cross3 r (x m) + t = 0 := fun m ↦ by
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      h1.1 m (Finset.mem_univ m)
    simpa only [hz m, sub_zero] using norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  exact ⟨hz, hlin, h12.2⟩

private lemma existsUnique_of_posDef_mulVec_iff {N : ℕ}
    {A : Matrix (Fin (6 + 3 * N)) (Fin (6 + 3 * N)) ℝ} {b : Fin (6 + 3 * N) → ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ} (hpd : A.PosDef)
    (hiff : ∀ r t z, (∀ r' t' z', f r t z ≤ f r' t' z') ↔ A *ᵥ rigidPack r t z = b) :
    ∃! rtz : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        (Fin N → EuclideanSpace ℝ (Fin 3)),
      ∀ r' t' z', f rtz.1 rtz.2.1 rtz.2.2 ≤ f r' t' z' := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  set u := A⁻¹ *ᵥ b; set rtz := rigidUnpack u
  have hsol : A *ᵥ rigidPack rtz.1 rtz.2.1 rtz.2.2 = b := by
    rw [rigidPack_rigidUnpack u]; change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨rtz, (hiff rtz.1 rtz.2.1 rtz.2.2).mpr hsol, fun rtz' hmin' ↦ ?_⟩
  simpa only [rigidUnpack_rigidPack] using congrArg rigidUnpack
    (hpd.mulVec_injective (((hiff rtz'.1 rtz'.2.1 rtz'.2.2).mp hmin').trans hsol.symm))

/-- Unconditional strict positive definiteness of `rigidTikhonovMatrix w₁ w₂ wreg x` for any
point cloud `x` when `0 < N`, `0 < w₁`, `0 < w₂`, and `0 < wreg`. -/
theorem posDef_rigidTikhonovMatrix {N : ℕ} {w₁ w₂ wreg : ℝ}
    (hN : 0 < N) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hwreg : 0 < wreg)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : (rigidTikhonovMatrix w₁ w₂ wreg x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_rigidTikhonovMatrix w₁ w₂ wreg x)) fun u hu ↦ ?_
  refine lt_of_le_of_ne
    ((posSemidef_rigidTikhonovMatrix hw₁.le hw₂ hwreg.le x).dotProduct_mulVec_nonneg u) ?_
  intro heq
  obtain ⟨hz, hlin, hreg⟩ := tikhonov_dotProduct_eq_zero hw₁ hw₂ hwreg.le x u heq.symm
  have hr0 : (rigidUnpack u).1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hreg).resolve_left (div_ne_zero hwreg.ne' hw₂.ne')))
  have ht0 : (rigidUnpack u).2.1 = 0 := by
    have h0 := hlin ⟨0, hN⟩; rwa [hr0, cross3_zero_left, zero_add] at h0
  apply hu
  rw [← rigidPack_rigidUnpack u, hr0, ht0, show (rigidUnpack u).2.2 = 0 from funext hz]
  exact rigidPack_zero

/-- Existence and uniqueness of the global minimizer of `rigidTikhonovObjective` for any point
cloud `x` when `0 < N`, `0 < w₁`, `0 < w₂`, and `0 < wreg`. -/
theorem existsUnique_isMinOn_rigidTikhonovObjective {N : ℕ} {w₁ w₂ wreg : ℝ}
    (hN : 0 < N) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hwreg : 0 < wreg)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ∃! rtz : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        (Fin N → EuclideanSpace ℝ (Fin 3)),
      ∀ r' t' z', rigidTikhonovObjective w₁ w₂ wreg p x rtz.1 rtz.2.1 rtz.2.2 ≤
        rigidTikhonovObjective w₁ w₂ wreg p x r' t' z' :=
  existsUnique_of_posDef_mulVec_iff (posDef_rigidTikhonovMatrix hN hw₁ hw₂ hwreg x)
    (fun r t z ↦ isMinOn_rigidTikhonovObjective_iff hw₁.le hw₂ hwreg.le p x r t z)

/-! ### 3. Standard rigid system: optimality and non-collinear positive definiteness -/

/-- Equivalence between `rigidMatrix w₁ w₂ x *ᵥ rigidPack r t z = rigidRhs w₁ w₂ p x` and
the three partial gradient stationarity equations when `w₂ ≠ 0`. -/
theorem rigidMatrix_mulVec_eq_iff {N : ℕ} {w₁ w₂ : ℝ} (hw₂ : w₂ ≠ 0)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidMatrix w₁ w₂ x *ᵥ rigidPack r t z = rigidRhs w₁ w₂ p x ↔
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) = 0) ∧
        ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) = 0) ∧
        (∀ j : Fin N,
          (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t)) = 0) := by
  simpa only [rigidMatrix_eq_tikhonov_zero, mul_zero, zero_smul, add_zero] using
    rigidTikhonovMatrix_mulVec_eq_iff (w₁ := w₁) (wreg := 0) hw₂ p x r t z

/-- Symmetry of the `(6 + 3 * N) × (6 + 3 * N)` system matrix `rigidMatrix w₁ w₂ x`. -/
theorem isSymm_rigidMatrix {N : ℕ} (w₁ w₂ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (rigidMatrix w₁ w₂ x).IsSymm := by
  rw [rigidMatrix_eq_tikhonov_zero]; exact isSymm_rigidTikhonovMatrix w₁ w₂ 0 x

/-- Quadratic form identity for `rigidMatrix w₁ w₂ x`. -/
theorem dotProduct_rigidMatrix_mulVec {N : ℕ} (w₁ w₂ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (u : Fin (6 + 3 * N) → ℝ) :
    let r := (rigidUnpack u).1; let t := (rigidUnpack u).2.1; let z := (rigidUnpack u).2.2
    u ⬝ᵥ (rigidMatrix w₁ w₂ x *ᵥ u) =
      ∑ i : Fin N, ‖cross3 r (x i) + t - z i‖ ^ 2 + (w₁ / w₂) * ∑ i : Fin N, ‖z i‖ ^ 2 := by
  simpa only [rigidMatrix_eq_tikhonov_zero, zero_div, zero_mul, add_zero] using
    dotProduct_rigidTikhonovMatrix_mulVec w₁ w₂ 0 x u

/-- Quadratic form identity for `rigidMatrix` specialized to `rigidPack r t z`. -/
@[simp]
theorem dotProduct_rigidMatrix_mulVec_rigidPack {N : ℕ} (w₁ w₂ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidPack r t z ⬝ᵥ (rigidMatrix w₁ w₂ x *ᵥ rigidPack r t z) =
      ∑ i : Fin N, ‖cross3 r (x i) + t - z i‖ ^ 2 + (w₁ / w₂) * ∑ i : Fin N, ‖z i‖ ^ 2 := by
  simpa only [rigidUnpack_rigidPack] using dotProduct_rigidMatrix_mulVec w₁ w₂ x (rigidPack r t z)

/-- Positive semidefiniteness of `rigidMatrix w₁ w₂ x` when `0 ≤ w₁` and `0 < w₂`. -/
theorem posSemidef_rigidMatrix {N : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : (rigidMatrix w₁ w₂ x).PosSemidef := by
  rw [rigidMatrix_eq_tikhonov_zero]; exact posSemidef_rigidTikhonovMatrix hw₁ hw₂ le_rfl x

/-- Exact quadratic excess identity for `rigidLinearizedObjective` when `w₂ ≠ 0`. -/
theorem rigidLinearizedObjective_sub_eq {N : ℕ} {w₁ w₂ : ℝ} (hw₂ : w₂ ≠ 0)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (r' t' : EuclideanSpace ℝ (Fin 3)) (z' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidLinearizedObjective w₁ w₂ p x r' t' z' -
        rigidLinearizedObjective w₁ w₂ p x r t z =
      2 * w₂ * (rigidPack (r' - r) (t' - t) (z' - z) ⬝ᵥ
        (rigidMatrix w₁ w₂ x *ᵥ rigidPack r t z - rigidRhs w₁ w₂ p x)) +
      w₂ * (rigidPack (r' - r) (t' - t) (z' - z) ⬝ᵥ
        (rigidMatrix w₁ w₂ x *ᵥ rigidPack (r' - r) (t' - t) (z' - z))) := by
  simpa only [rigidTikhonovObjective_def, zero_mul, add_zero, rigidMatrix_eq_tikhonov_zero] using
    rigidTikhonovObjective_sub_eq (w₁ := w₁) hw₂ 0 p x r t z r' t' z'

/-- Global optimality equivalence for `rigidLinearizedObjective` when `0 ≤ w₁` and `0 < w₂`. -/
theorem isMinOn_rigidLinearizedObjective_iff {N : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∀ r' t' z', rigidLinearizedObjective w₁ w₂ p x r t z ≤
        rigidLinearizedObjective w₁ w₂ p x r' t' z') ↔
      rigidMatrix w₁ w₂ x *ᵥ rigidPack r t z = rigidRhs w₁ w₂ p x := by
  simpa only [rigidTikhonovObjective_def, zero_mul, add_zero, rigidMatrix_eq_tikhonov_zero] using
    isMinOn_rigidTikhonovObjective_iff hw₁ hw₂ le_rfl p x r t z

private lemma eq_zero_of_cross3_eq_zero {a b r : EuclideanSpace ℝ (Fin 3)}
    (hab : cross3 a b ≠ 0) (hra : cross3 r a = 0) (hrb : cross3 r b = 0) : r = 0 := by
  have ha : inner ℝ r a ^ 2 = ‖r‖ ^ 2 * ‖a‖ ^ 2 := by
    have h := norm_cross3_sq r a; rw [hra, norm_zero, sq, mul_zero] at h; linarith
  have hb : inner ℝ r b ^ 2 = ‖r‖ ^ 2 * ‖b‖ ^ 2 := by
    have h := norm_cross3_sq r b; rw [hrb, norm_zero, sq, mul_zero] at h; linarith
  have hcab : inner ℝ a b • r - inner ℝ a r • b = 0 := by
    rw [← cross3_cross3_right, hrb, cross3_zero_right]
  have hdot : inner ℝ a b * ‖r‖ ^ 2 = inner ℝ r a * inner ℝ r b := by
    have h0 := congrArg (fun v ↦ inner ℝ v r) hcab
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_zero_left] at h0
    rw [real_inner_comm r a, real_inner_comm r b] at h0; linarith
  have hsq : inner ℝ a b ^ 2 * (‖r‖ ^ 2) ^ 2 = (‖r‖ ^ 2 * ‖a‖ ^ 2) * (‖r‖ ^ 2 * ‖b‖ ^ 2) := by
    calc inner ℝ a b ^ 2 * (‖r‖ ^ 2) ^ 2 = (inner ℝ a b * ‖r‖ ^ 2) ^ 2 := by ring
      _ = (inner ℝ r a * inner ℝ r b) ^ 2 := by rw [hdot]
      _ = inner ℝ r a ^ 2 * inner ℝ r b ^ 2 := by ring
      _ = (‖r‖ ^ 2 * ‖a‖ ^ 2) * (‖r‖ ^ 2 * ‖b‖ ^ 2) := by rw [ha, hb]
  have hprod : ‖cross3 a b‖ ^ 2 * (‖r‖ ^ 2) ^ 2 = 0 := by rw [norm_cross3_sq]; linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)))))

/-- Strict positive definiteness of `rigidMatrix w₁ w₂ x` under non-collinearity of `x`. -/
theorem posDef_rigidMatrix_of_noncollinear {N : ℕ} {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {x : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hx : ∃ i j k : Fin N, cross3 (x j - x i) (x k - x i) ≠ 0) :
    (rigidMatrix w₁ w₂ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_rigidMatrix w₁ w₂ x)) fun u hu ↦ ?_
  refine lt_of_le_of_ne ((posSemidef_rigidMatrix hw₁.le hw₂ x).dotProduct_mulVec_nonneg u) ?_
  intro heq; conv_rhs at heq => rw [rigidMatrix_eq_tikhonov_zero]
  obtain ⟨hz, hlin, _⟩ := tikhonov_dotProduct_eq_zero hw₁ hw₂ le_rfl x u heq.symm
  obtain ⟨i, j, k, hijk⟩ := hx
  have hdiff : ∀ m : Fin N, cross3 (rigidUnpack u).1 (x m - x i) = 0 := fun m ↦ by
    rw [cross3_sub_right, show cross3 (rigidUnpack u).1 (x m) - cross3 (rigidUnpack u).1 (x i) =
      (cross3 (rigidUnpack u).1 (x m) + (rigidUnpack u).2.1) -
        (cross3 (rigidUnpack u).1 (x i) + (rigidUnpack u).2.1) by abel, hlin m, hlin i, sub_zero]
  have hr0 : (rigidUnpack u).1 = 0 := eq_zero_of_cross3_eq_zero hijk (hdiff j) (hdiff k)
  have ht0 : (rigidUnpack u).2.1 = 0 := by
    have hi := hlin i; rwa [hr0, cross3_zero_left, zero_add] at hi
  apply hu
  rw [← rigidPack_rigidUnpack u, hr0, ht0, show (rigidUnpack u).2.2 = 0 from funext hz]
  exact rigidPack_zero

/-- Existence and uniqueness of the global minimizer of `rigidLinearizedObjective` under
non-collinearity of `x` when `0 < w₁` and `0 < w₂`. -/
theorem existsUnique_isMinOn_rigidLinearizedObjective_of_noncollinear {N : ℕ} {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (p : Fin N → EuclideanSpace ℝ (Fin 3))
    {x : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hx : ∃ i j k : Fin N, cross3 (x j - x i) (x k - x i) ≠ 0) :
    ∃! rtz : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        (Fin N → EuclideanSpace ℝ (Fin 3)),
      ∀ r' t' z', rigidLinearizedObjective w₁ w₂ p x rtz.1 rtz.2.1 rtz.2.2 ≤
        rigidLinearizedObjective w₁ w₂ p x r' t' z' :=
  existsUnique_of_posDef_mulVec_iff (posDef_rigidMatrix_of_noncollinear hw₁ hw₂ hx)
    (fun r t z ↦ isMinOn_rigidLinearizedObjective_iff hw₁.le hw₂ p x r t z)

/-! ### 4. Joint intended-domain non-vacuity witness -/

/-- Concrete non-collinear triangle witness in $\mathbb{R}^3$ establishing joint non-vacuity of
non-collinearity, strict positive definiteness of `rigidMatrix 1 1 x`, and uniqueness of
the global minimizer of `rigidLinearizedObjective`. -/
theorem rigid_noncollinear_triangle_witness (p : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
    (∃ i j k : Fin 3, cross3 (x j - x i) (x k - x i) ≠ 0) ∧
      (rigidMatrix 1 1 x).PosDef ∧
      (∃! rtz : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
          (Fin 3 → EuclideanSpace ℝ (Fin 3)),
        ∀ r' t' z', rigidLinearizedObjective 1 1 p x rtz.1 rtz.2.1 rtz.2.2 ≤
          rigidLinearizedObjective 1 1 p x r' t' z') := by
  intro x
  have hx : ∃ i j k : Fin 3, cross3 (x j - x i) (x k - x i) ≠ 0 := by
    refine ⟨0, 1, 2, fun h0 ↦ ?_⟩
    have h2 := congrFun (congrArg WithLp.ofLp h0) 2
    rw [cross3_apply_two] at h2; simp [x] at h2
  exact ⟨hx, posDef_rigidMatrix_of_noncollinear zero_lt_one zero_lt_one hx,
    existsUnique_isMinOn_rigidLinearizedObjective_of_noncollinear zero_lt_one zero_lt_one p hx⟩

end Papers.arxiv_2401_02449
