module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Path
   Tracking using Echoes in an Unknown Environment: the Issue of Symmetries and How to Break
   Them", arXiv:2403.00698, https://arxiv.org/abs/2403.00698. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2403_00698.CayleyMenger
public import Papers.arxiv_2403_00698.SubmatrixMatching
public import Papers.arxiv_2403_00698.SymmetryBreaking
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2403_00698.SymmetryExamples

/-!
# Self-Location and Path Reconstruction

Formalization of Algorithm `aLocate`, Equations `eqCMPolynomial` and `eqNail`, Theorem `tLocate`,
and the end-to-end three-dimensional generic-loudspeaker localization corollary from Section 5 of
Mireille Boutin and Gregor Kemper, *Path Tracking using Echoes in an Unknown Environment: the
Issue of Symmetries and How to Break Them* (`arXiv:2403.00698`), under standard Lean axioms.

## Main Definitions

* `rigidApply`: rigid motion action `x ↦ A x + v` of `O₃(ℝ) × ℝ³` on `EuclideanSpace ℝ (Fin 3)`.
* `cayleyMengerPolyMatrix`, `cayleyMengerPoly`: the `6 × 6` Cayley–Menger polynomial matrix and
  determinant `f_D(x₁, x₂, x₃, x₄)` (`\label{eqCMPolynomial}`).
* `homogMatrix`, `nailMatrix`, `reconstructPoint`: homogeneous coordinate matrix `M`, upper
  `3 × 4` block `B` of `M⁻ᵀ`, and point reconstruction (`\label{eqNail}`).
* `recoverPoseMatrix`, `recoverAttitude`, `recoverPosition`: Step (6) attitude `A` and center of
  mass `v` recovery.
* `detectedDistMatrix`, `appendNewSources`, `locateStep`: Step (3) squared-distance matrix,
  Step (7) source-list update, and full Steps (3)–(7) of Algorithm `aLocate`.

## Main Results

* `cayleyMengerPoly_eq_zero_of_point`: vanishing of `cayleyMengerPoly` on true squared distances
  from rigidly moved microphones to any sound source.
* `isUnit_homogMatrix_iff_affineSpan_eq_top`, `nail_identity`, `pose_recovery_eq`: invertibility
  of the homogeneous coordinate matrix, point reconstruction (`\label{eqNail}`), and exact
  recovery of `(A, v)`.
* `detectedDistMatrix_eq_sqDistMatrix`: Step (3) recovery of `sqDistMatrix t`.
* `locateStep_correct_init`, `locateStep_correct_with_known`: Theorem `tLocate` for the
  zero-input initialization branch and the known-sources self-location branch.
* `generic_loudspeaker_locateStep_correct`: combined end-to-end correctness theorem pairing
  `symmetries_three_dim_implies_source_rigidity` (`\label{tSymmetries3D}`) with
  `locateStep_correct_with_known` (`\label{tLocate}`).
* `witness_locateStep_correct`: concrete three-dimensional witness jointly inhabiting all
  hypotheses of `generic_loudspeaker_locateStep_correct` and `locateStep_correct_with_known` with
  a nontrivial rotation `A ≠ 1` and nonzero translation `v ≠ 0`.
-/

namespace Papers.arxiv_2403_00698

open scoped Matrix RealInnerProductSpace

public section

/-! ### Affine Span and Bordered Rank in Dimension 3 -/

private lemma affineSpan_eq_top_iff_finrank_direction_eq_three {k : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 3)) :
    affineSpan ℝ (Set.range p) = ⊤ ↔
      Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction = 3 := by
  constructor
  · intro h
    rw [h, AffineSubspace.direction_top, finrank_top]
    simp [finrank_euclideanSpace]
  · intro hdim
    cases k with
    | zero =>
      have h0 : affineSpan ℝ (Set.range p) = ⊥ := by simp
      rw [h0, AffineSubspace.direction_bot, finrank_bot] at hdim
      omega
    | succ k' =>
      have hx₀ : p 0 ∈ affineSpan ℝ (Set.range p) := subset_affineSpan ℝ _ ⟨0, rfl⟩
      have hdir : (affineSpan ℝ (Set.range p)).direction = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdim]; simp [finrank_euclideanSpace])
      ext x
      simp only [AffineSubspace.mem_top, iff_true]
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, hdir]
      trivial

private lemma finrank_direction_le_three {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction ≤ 3 := by
  simpa [finrank_euclideanSpace] using
    Submodule.finrank_le (affineSpan ℝ (Set.range p)).direction

private lemma borderedRank_sqDistMatrix_eq_three_iff_affineSpan_eq_top {k : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 3)) :
    borderedRank (sqDistMatrix p) = 3 ↔ affineSpan ℝ (Set.range p) = ⊤ := by
  cases k with
  | zero =>
    have hrank : (borderMatrix (sqDistMatrix p)).rank ≤ 1 := by
      simpa [Matrix.rank, Module.finrank_pi_fintype, Fintype.card_fin] using
        Submodule.finrank_le (LinearMap.range (borderMatrix (sqDistMatrix p)).mulVecLin)
    have hbr : borderedRank (sqDistMatrix p) = 0 := by
      rw [borderedRank_def]; omega
    simp [hbr]
  | succ k' =>
    rw [borderedRank_sqDistMatrix_eq_finrank_direction,
      affineSpan_eq_top_iff_finrank_direction_eq_three]

private lemma three_le_borderedRank_sqDistMatrix_iff_affineSpan_eq_top {k : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 3)) :
    3 ≤ borderedRank (sqDistMatrix p) ↔ affineSpan ℝ (Set.range p) = ⊤ := by
  cases k with
  | zero =>
    have hrank : (borderMatrix (sqDistMatrix p)).rank ≤ 1 := by
      simpa [Matrix.rank, Module.finrank_pi_fintype, Fintype.card_fin] using
        Submodule.finrank_le (LinearMap.range (borderMatrix (sqDistMatrix p)).mulVecLin)
    have hbr : borderedRank (sqDistMatrix p) = 0 := by
      rw [borderedRank_def]; omega
    simp [hbr]
  | succ k' =>
    rw [borderedRank_sqDistMatrix_eq_finrank_direction,
      affineSpan_eq_top_iff_finrank_direction_eq_three]
    have hle := finrank_direction_le_three p
    omega

/-! ### Rigid Motions on `EuclideanSpace ℝ (Fin 3)` -/

/-- Rigid motion action `x ↦ A x + v` of `O₃(ℝ) × ℝ³` on `EuclideanSpace ℝ (Fin 3)`. -/
def rigidApply (A : Matrix (Fin 3) (Fin 3) ℝ) (v x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp) + v

/-- Definitional unfolding of `rigidApply`. -/
theorem rigidApply_def (A : Matrix (Fin 3) (Fin 3) ℝ) (v x : EuclideanSpace ℝ (Fin 3)) :
    rigidApply A v x = WithLp.toLp 2 (A *ᵥ x.ofLp) + v := by rfl

/-- Coordinatewise evaluation of `rigidApply`. -/
@[simp, grind =]
theorem rigidApply_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    rigidApply A v x i = (A *ᵥ x.ofLp) i + v i := by
  simp [rigidApply_def]

/-- Orthogonal rigid motions preserve Euclidean distances. -/
theorem norm_rigidApply_sub {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v x y : EuclideanSpace ℝ (Fin 3)) :
    ‖rigidApply A v x - rigidApply A v y‖ = ‖x - y‖ := by
  have hAtA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  have hdiff : rigidApply A v x - rigidApply A v y = WithLp.toLp 2 (A *ᵥ (x - y).ofLp) := by
    ext i
    simp [rigidApply_apply, Matrix.mulVec_sub]
  rw [hdiff]
  have hsq : ‖WithLp.toLp 2 (A *ᵥ (x - y).ofLp)‖ ^ 2 = ‖x - y‖ ^ 2 := by
    have h1 : ‖WithLp.toLp 2 (A *ᵥ (x - y).ofLp)‖ ^ 2 =
        (A *ᵥ (x - y).ofLp) ⬝ᵥ (A *ᵥ (x - y).ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    have h2 : ‖x - y‖ ^ 2 = (x - y).ofLp ⬝ᵥ (x - y).ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hAtA, Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Orthogonal rigid motions preserve the squared-distance matrix of any point family. -/
theorem sqDistMatrix_rigidApply {k : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (p : Fin k → EuclideanSpace ℝ (Fin 3)) :
    sqDistMatrix (fun i ↦ rigidApply A v (p i)) = sqDistMatrix p := by
  ext i j
  simp [norm_rigidApply_sub hA]

/-- Orthogonal rigid motions preserve the Cayley–Menger matrix of any point family. -/
theorem cayleyMengerMatrix_rigidApply {k : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (p : Fin k → EuclideanSpace ℝ (Fin 3)) :
    cayleyMengerMatrix (fun i ↦ rigidApply A v (p i)) = cayleyMengerMatrix p := by
  rw [cayleyMengerMatrix_def, cayleyMengerMatrix_def, sqDistMatrix_rigidApply hA]

/-! ### Cayley–Menger Polynomial (`\label{eqCMPolynomial}`) -/

/-- The `6 × 6` matrix defining the Cayley–Menger polynomial `f_D(x₁, x₂, x₃, x₄)`: the upper-left
`5 × 5` block is `cayleyMengerMatrix m`, the final row and column carry `(1, x₀, x₁, x₂, x₃)`, and
the bottom-right entry is `0`. -/
noncomputable def cayleyMengerPolyMatrix (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (x : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (0 : ℝ) (fun j' ↦ Fin.cases (1 : ℝ) x j') j)
      (fun i' ↦ Fin.lastCases (Fin.cases (1 : ℝ) x i') (fun j' ↦ cayleyMengerMatrix m i' j') j) i

/-- Definitional unfolding of `cayleyMengerPolyMatrix`. -/
theorem cayleyMengerPolyMatrix_def (m : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x : Fin 4 → ℝ) :
    cayleyMengerPolyMatrix m x = Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases (0 : ℝ) (fun j' ↦ Fin.cases (1 : ℝ) x j') j)
        (fun i' ↦ Fin.lastCases (Fin.cases (1 : ℝ) x i')
          (fun j' ↦ cayleyMengerMatrix m i' j') j) i := by rfl

@[simp, grind =]
theorem cayleyMengerPolyMatrix_castSucc_castSucc (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (x : Fin 4 → ℝ) (i j : Fin 5) :
    cayleyMengerPolyMatrix m x i.castSucc j.castSucc = cayleyMengerMatrix m i j := by
  rw [cayleyMengerPolyMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

@[simp, grind =]
theorem cayleyMengerPolyMatrix_castSucc_last (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (x : Fin 4 → ℝ) (i : Fin 5) :
    cayleyMengerPolyMatrix m x i.castSucc (Fin.last 5) = Fin.cases (1 : ℝ) x i := by
  rw [cayleyMengerPolyMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp, grind =]
theorem cayleyMengerPolyMatrix_last_castSucc (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (x : Fin 4 → ℝ) (j : Fin 5) :
    cayleyMengerPolyMatrix m x (Fin.last 5) j.castSucc = Fin.cases (1 : ℝ) x j := by
  rw [cayleyMengerPolyMatrix_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

@[simp, grind =]
theorem cayleyMengerPolyMatrix_last_last (m : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x : Fin 4 → ℝ) :
    cayleyMengerPolyMatrix m x (Fin.last 5) (Fin.last 5) = 0 := by
  rw [cayleyMengerPolyMatrix_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_last]

/-- The Cayley–Menger polynomial `f_D(x₁, x₂, x₃, x₄)` (`\label{eqCMPolynomial}`). -/
noncomputable def cayleyMengerPoly (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (x : Fin 4 → ℝ) : ℝ :=
  (cayleyMengerPolyMatrix m x).det

/-- Definitional unfolding of `cayleyMengerPoly`. -/
theorem cayleyMengerPoly_def (m : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x : Fin 4 → ℝ) :
    cayleyMengerPoly m x = (cayleyMengerPolyMatrix m x).det := by rfl

/-- The Cayley–Menger polynomial vanishes on the vector of squared distances from rigidly moved
microphones `rigidApply A v (m i)` to any point `t ∈ ℝ³`. -/
theorem cayleyMengerPoly_eq_zero_of_point {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v t : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    cayleyMengerPoly m (fun i ↦ ‖rigidApply A v (m i) - t‖ ^ 2) = 0 := by
  let p : Fin 5 → EuclideanSpace ℝ (Fin 3) := Fin.lastCases t (fun i ↦ rigidApply A v (m i))
  have hlast5 : (Fin.last 5 : Fin 6) = (Fin.last 4 : Fin 5).succ := rfl
  have h0cast : ((0 : Fin 5).castSucc : Fin 6) = 0 := rfl
  have hmat : cayleyMengerPolyMatrix m (fun i ↦ ‖rigidApply A v (m i) - t‖ ^ 2) =
      cayleyMengerMatrix p := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [cayleyMengerPolyMatrix_last_last, hlast5, cayleyMengerMatrix_succ_succ]
      simp
    · refine Fin.cases ?_ (fun j'' ↦ ?_) j'
      · rw [cayleyMengerPolyMatrix_last_castSucc, Fin.cases_zero, hlast5, h0cast,
          cayleyMengerMatrix_succ_zero]
      · have hj : (j''.succ.castSucc : Fin 6) = (j''.castSucc : Fin 5).succ := rfl
        rw [cayleyMengerPolyMatrix_last_castSucc, Fin.cases_succ, hj, hlast5,
          cayleyMengerMatrix_succ_succ]
        simp only [p, Fin.lastCases_last, Fin.lastCases_castSucc, norm_sub_rev]
    · refine Fin.cases ?_ (fun i'' ↦ ?_) i'
      · rw [cayleyMengerPolyMatrix_castSucc_last, Fin.cases_zero, hlast5, h0cast,
          cayleyMengerMatrix_zero_succ]
      · have hi : (i''.succ.castSucc : Fin 6) = (i''.castSucc : Fin 5).succ := rfl
        rw [cayleyMengerPolyMatrix_castSucc_last, Fin.cases_succ, hi, hlast5,
          cayleyMengerMatrix_succ_succ]
        simp only [p, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine Fin.cases ?_ (fun i'' ↦ ?_) i' <;> refine Fin.cases ?_ (fun j'' ↦ ?_) j'
      · rw [cayleyMengerPolyMatrix_castSucc_castSucc, h0cast,
          cayleyMengerMatrix_zero_zero, cayleyMengerMatrix_zero_zero]
      · have hj : (j''.succ.castSucc : Fin 6) = (j''.castSucc : Fin 5).succ := rfl
        rw [cayleyMengerPolyMatrix_castSucc_castSucc, h0cast, hj,
          cayleyMengerMatrix_zero_succ, cayleyMengerMatrix_zero_succ]
      · have hi : (i''.succ.castSucc : Fin 6) = (i''.castSucc : Fin 5).succ := rfl
        rw [cayleyMengerPolyMatrix_castSucc_castSucc, h0cast, hi,
          cayleyMengerMatrix_succ_zero, cayleyMengerMatrix_succ_zero]
      · have hi : (i''.succ.castSucc : Fin 6) = (i''.castSucc : Fin 5).succ := rfl
        have hj : (j''.succ.castSucc : Fin 6) = (j''.castSucc : Fin 5).succ := rfl
        rw [cayleyMengerPolyMatrix_castSucc_castSucc, hi, hj,
          cayleyMengerMatrix_succ_succ, cayleyMengerMatrix_succ_succ]
        simp only [p, Fin.lastCases_castSucc, norm_rigidApply_sub hA]
  rw [cayleyMengerPoly_def, hmat]
  by_contra hdet
  have hunit : IsUnit (cayleyMengerMatrix p) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hrank6 : (cayleyMengerMatrix p).rank = 6 := by
    simpa [Fintype.card_fin] using Matrix.rank_of_isUnit (cayleyMengerMatrix p) hunit
  have hrank_le : (cayleyMengerMatrix p).rank ≤ 5 := by
    rw [cayleyMengerMatrix_rank_eq p]
    have := finrank_direction_le_three p
    omega
  omega

/-! ### Homogeneous Coordinate Matrix, Equation `\label{eqNail}`, and Pose Recovery -/

/-- The `4 × 4` homogeneous coordinate matrix whose columns are `(b j, 1)ᵀ`. -/
def homogMatrix (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (1 : ℝ) (fun r : Fin 3 ↦ b j r) i

/-- Definitional unfolding of `homogMatrix`. -/
theorem homogMatrix_def (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    homogMatrix b = Matrix.of fun i j ↦ Fin.lastCases (1 : ℝ) (fun r : Fin 3 ↦ b j r) i := by rfl

@[simp, grind =]
theorem homogMatrix_castSucc (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r : Fin 3) (j : Fin 4) :
    homogMatrix b r.castSucc j = b j r := by
  rw [homogMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =]
theorem homogMatrix_last (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    homogMatrix b (Fin.last 3) j = 1 := by
  rw [homogMatrix_def, Matrix.of_apply, Fin.lastCases_last]

/-- Four points `b : Fin 4 → ℝ³` are non-coplanar (`affineSpan ℝ (Set.range b) = ⊤`) if and only
if their `4 × 4` homogeneous coordinate matrix `homogMatrix b` is invertible. -/
theorem isUnit_homogMatrix_iff_affineSpan_eq_top (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    IsUnit (homogMatrix b) ↔ affineSpan ℝ (Set.range b) = ⊤ := by
  rw [← borderedRank_sqDistMatrix_eq_three_iff_affineSpan_eq_top,
    ← affineIndependent_iff_borderedRank_sqDistMatrix]
  have hmulVec : ∀ c : Fin 4 → ℝ,
      homogMatrix b *ᵥ c = 0 ↔ ∑ j : Fin 4, c j = 0 ∧ ∑ j : Fin 4, c j • b j = 0 := by
    intro c
    constructor
    · intro h
      have hlast : ∑ j : Fin 4, c j = 0 := by
        have h3 := congrFun h (Fin.last 3)
        simp only [Matrix.mulVec, dotProduct, homogMatrix_last, one_mul, Pi.zero_apply] at h3
        exact h3
      refine ⟨hlast, ?_⟩
      ext r
      have hr := congrFun h r.castSucc
      simp only [Matrix.mulVec, dotProduct, homogMatrix_castSucc, Pi.zero_apply] at hr
      simpa [mul_comm] using hr
    · rintro ⟨hsum, hcomb⟩
      ext i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp only [Matrix.mulVec, dotProduct, homogMatrix_last, one_mul, Pi.zero_apply]
        exact hsum
      · have hr := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x r) hcomb
        simp only [Matrix.mulVec, dotProduct, homogMatrix_castSucc, Pi.zero_apply]
        simpa [mul_comm] using hr
  have hinj_iff : Function.Injective (homogMatrix b).mulVecLin ↔ AffineIndependent ℝ b := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, affineIndependent_iff_linearIndependent_vsub
      ℝ b (0 : Fin 4)]
    constructor
    · intro hker
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      let c : Fin 4 → ℝ := Fin.cases (-(∑ j : Fin 3, g ⟨j.succ, Fin.succ_ne_zero j⟩))
        (fun j : Fin 3 ↦ g ⟨j.succ, Fin.succ_ne_zero j⟩)
      have hc_sum : ∑ j : Fin 4, c j = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [c, Fin.cases_zero, Fin.cases_succ]
        ring
      have hsum_sub : ∑ j : Fin 3, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (b j.succ - b 0) = 0 := by
        let e : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
          { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
            invFun := fun x ↦ x.1.pred x.2
            left_inv := fun j ↦ Fin.pred_succ j
            right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
        simpa [e, vsub_eq_sub] using (Equiv.sum_comp e (fun x ↦ g x • (b x -ᵥ b 0))).trans hg
      have hc_comb : ∑ j : Fin 4, c j • b j = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [c, Fin.cases_zero, Fin.cases_succ, neg_smul, Finset.sum_smul]
        calc -(∑ j : Fin 3, g ⟨j.succ, Fin.succ_ne_zero j⟩ • b 0) +
              ∑ j : Fin 3, g ⟨j.succ, Fin.succ_ne_zero j⟩ • b j.succ
            = ∑ j : Fin 3, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (b j.succ - b 0) := by
              simp only [smul_sub, Finset.sum_sub_distrib]
              abel
          _ = 0 := hsum_sub
      have hc0 : c = 0 := hker c ((hmulVec c).mpr ⟨hc_sum, hc_comb⟩)
      have hi_eq : (i.1.pred i.2).succ = i.1 := Fin.succ_pred i.1 i.2
      have hci := congrFun hc0 (i.1.pred i.2).succ
      simp only [c, Fin.cases_succ, Pi.zero_apply] at hci
      convert hci using 2
      exact Subtype.ext hi_eq.symm
    · intro hli c hc
      obtain ⟨hsum, hcomb⟩ := (hmulVec c).mp hc
      have h0 : c 0 = -(∑ j : Fin 3, c j.succ) := by
        rw [Fin.sum_univ_succ] at hsum
        linarith
      have hsub0 : ∑ j : Fin 3, c j.succ • (b j.succ - b 0) = 0 := by
        rw [Fin.sum_univ_succ, h0, neg_smul, Finset.sum_smul] at hcomb
        calc ∑ j : Fin 3, c j.succ • (b j.succ - b 0)
            = -(∑ j : Fin 3, c j.succ • b 0) + ∑ j : Fin 3, c j.succ • b j.succ := by
              simp only [smul_sub, Finset.sum_sub_distrib]
              abel
          _ = 0 := hcomb
      let e : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
        { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
          invFun := fun x ↦ x.1.pred x.2
          left_inv := fun j ↦ Fin.pred_succ j
          right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
      have hli3 : LinearIndependent ℝ (fun j : Fin 3 ↦ b j.succ - b 0) := by
        have hcomp : (fun j : Fin 3 ↦ b j.succ - b 0) =
            (fun x : {x : Fin 4 // x ≠ 0} ↦ b x -ᵥ b 0) ∘ e := by
          ext j; simp [e, vsub_eq_sub]
        rw [hcomp]
        exact (linearIndependent_equiv e).mpr hli
      have hcs : ∀ j : Fin 3, c j.succ = 0 := Fintype.linearIndependent_iff.mp hli3 _ hsub0
      ext i
      refine Fin.cases ?_ (fun j ↦ hcs j) i
      rw [h0]
      simp [hcs]
  rw [← hinj_iff]
  constructor
  · rintro ⟨u, hu⟩
    intro x y hxy
    have hmul := congrArg (fun z ↦ (u⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ z) hxy
    simpa [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using hmul
  · intro hinj
    have hsurj : Function.Surjective (homogMatrix b).mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      LinearEquiv.ofBijective (homogMatrix b).mulVecLin ⟨hinj, hsurj⟩
    let B : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : homogMatrix b * B = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun x ↦ e.apply_symm_apply x
    have hBA : B * homogMatrix b = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun x ↦ e.symm_apply_apply x
    exact ⟨⟨homogMatrix b, B, hAB, hBA⟩, rfl⟩

/-- The `3 × 4` upper block `B` of `(homogMatrix b)ᵀ⁻¹` used in Steps (6) and (7). -/
noncomputable def nailMatrix (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun r j ↦ (homogMatrix b)ᵀ⁻¹ r.castSucc j

/-- Definitional unfolding of `nailMatrix`. -/
theorem nailMatrix_def (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    nailMatrix b = Matrix.of fun r j ↦ (homogMatrix b)ᵀ⁻¹ r.castSucc j := by rfl

@[simp, grind =]
theorem nailMatrix_apply (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) (r : Fin 3) (j : Fin 4) :
    nailMatrix b r j = (homogMatrix b)ᵀ⁻¹ r.castSucc j := by
  simp [nailMatrix_def]

/-- Point reconstruction from squared distances `d : Fin 4 → ℝ` to four reference points `b`
via Equation `\label{eqNail}`. -/
noncomputable def reconstructPoint (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • WithLp.toLp 2 (nailMatrix b *ᵥ fun j ↦ ‖b j‖ ^ 2 - d j)

/-- Definitional unfolding of `reconstructPoint`. -/
theorem reconstructPoint_def (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : Fin 4 → ℝ) :
    reconstructPoint b d =
      (1 / 2 : ℝ) • WithLp.toLp 2 (nailMatrix b *ᵥ fun j ↦ ‖b j‖ ^ 2 - d j) := by rfl

@[simp, grind =]
theorem reconstructPoint_apply (b : Fin 4 → EuclideanSpace ℝ (Fin 3)) (d : Fin 4 → ℝ) (r : Fin 3) :
    reconstructPoint b d r = (1 / 2 : ℝ) * (nailMatrix b *ᵥ fun j ↦ ‖b j‖ ^ 2 - d j) r := by
  simp [reconstructPoint_def]

/-- Equation `\label{eqNail}`: any point `w ∈ ℝ³` is recovered from its squared distances to four
non-coplanar reference points `b`. -/
theorem nail_identity {b : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hb : affineSpan ℝ (Set.range b) = ⊤) (w : EuclideanSpace ℝ (Fin 3)) :
    reconstructPoint b (fun j ↦ ‖b j - w‖ ^ 2) = w := by
  let u : Fin 4 → ℝ := Fin.lastCases (-(‖w‖ ^ 2)) (fun r : Fin 3 ↦ 2 * w r)
  have hMu : (homogMatrix b)ᵀ *ᵥ u = fun j ↦ ‖b j‖ ^ 2 - ‖b j - w‖ ^ 2 := by
    ext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [Matrix.transpose_apply, homogMatrix_castSucc, homogMatrix_last, u,
      Fin.lastCases_castSucc, Fin.lastCases_last, one_mul]
    have hinner : ∑ r : Fin 3, b j r * (2 * w r) = 2 * ⟪b j, w⟫ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [hinner, norm_sub_sq_real]
    ring
  have hunit : IsUnit (homogMatrix b) := (isUnit_homogMatrix_iff_affineSpan_eq_top b).mpr hb
  have hdetT : IsUnit (homogMatrix b)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsol : (homogMatrix b)ᵀ⁻¹ *ᵥ (fun j ↦ ‖b j‖ ^ 2 - ‖b j - w‖ ^ 2) = u := by
    rw [← hMu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]
  ext r
  rw [reconstructPoint_apply]
  have hr : (nailMatrix b *ᵥ fun j ↦ ‖b j‖ ^ 2 - ‖b j - w‖ ^ 2) r = u r.castSucc := by
    rw [← hsol]
    simp [Matrix.mulVec, dotProduct]
  rw [hr]
  simp only [u, Fin.lastCases_castSucc]
  ring

/-- Step (6) `3 × 4` pose matrix `(A | v)` computed from `m`, reference sources `b`, and the
`4 × 4` microphone-to-reference squared-distance matrix `sqD`. -/
noncomputable def recoverPoseMatrix (m b : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sqD : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  (1 / 2 : ℝ) •
    (nailMatrix b * (Matrix.of fun j k ↦ ‖b j‖ ^ 2 - sqD k j) * (homogMatrix m)⁻¹)

/-- Definitional unfolding of `recoverPoseMatrix`. -/
theorem recoverPoseMatrix_def (m b : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sqD : Matrix (Fin 4) (Fin 4) ℝ) :
    recoverPoseMatrix m b sqD =
      (1 / 2 : ℝ) •
        (nailMatrix b * (Matrix.of fun j k ↦ ‖b j‖ ^ 2 - sqD k j) * (homogMatrix m)⁻¹) := by rfl

/-- Step (6) recovered vehicle attitude matrix `A ∈ ℝ^{3 × 3}`. -/
noncomputable def recoverAttitude (m b : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sqD : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ recoverPoseMatrix m b sqD r c.castSucc

/-- Definitional unfolding of `recoverAttitude`. -/
theorem recoverAttitude_def (m b : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sqD : Matrix (Fin 4) (Fin 4) ℝ) :
    recoverAttitude m b sqD = Matrix.of fun r c ↦ recoverPoseMatrix m b sqD r c.castSucc := by rfl

@[simp, grind =]
theorem recoverAttitude_apply (m b : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sqD : Matrix (Fin 4) (Fin 4) ℝ) (r c : Fin 3) :
    recoverAttitude m b sqD r c = recoverPoseMatrix m b sqD r c.castSucc := by
  simp [recoverAttitude_def]

/-- Step (6) recovered vehicle center-of-mass position `v ∈ ℝ³`. -/
noncomputable def recoverPosition (m b : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sqD : Matrix (Fin 4) (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun r ↦ recoverPoseMatrix m b sqD r (Fin.last 3))

/-- Definitional unfolding of `recoverPosition`. -/
theorem recoverPosition_def (m b : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sqD : Matrix (Fin 4) (Fin 4) ℝ) :
    recoverPosition m b sqD =
      WithLp.toLp 2 (fun r ↦ recoverPoseMatrix m b sqD r (Fin.last 3)) := by rfl

@[simp, grind =]
theorem recoverPosition_apply (m b : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sqD : Matrix (Fin 4) (Fin 4) ℝ) (r : Fin 3) :
    recoverPosition m b sqD r = recoverPoseMatrix m b sqD r (Fin.last 3) := by
  simp [recoverPosition_def]

/-- Correctness of Step (6) pose recovery: given non-coplanar `m` and `b` and exact squared
distances `sqD k j = ‖b j - (A_true m_k + v_true)‖²`, `recoverAttitude` and `recoverPosition`
recover `A_true` and `v_true` exactly. -/
theorem pose_recovery_eq {m b : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hm : affineSpan ℝ (Set.range m) = ⊤) (hb : affineSpan ℝ (Set.range b) = ⊤)
    {A_true : Matrix (Fin 3) (Fin 3) ℝ} {v_true : EuclideanSpace ℝ (Fin 3)}
    {sqD : Matrix (Fin 4) (Fin 4) ℝ}
    (hsqD : ∀ k j, sqD k j = ‖b j - rigidApply A_true v_true (m k)‖ ^ 2) :
    recoverAttitude m b sqD = A_true ∧ recoverPosition m b sqD = v_true := by
  let P : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of fun r c ↦ Fin.lastCases (v_true r) (fun c' ↦ A_true r c') c
  have hX : (1 / 2 : ℝ) • (nailMatrix b * Matrix.of fun j k ↦ ‖b j‖ ^ 2 - sqD k j) =
      P * homogMatrix m := by
    ext r k
    have hnail := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x r)
      (nail_identity hb (rigidApply A_true v_true (m k)))
    have hmul : ((1 / 2 : ℝ) • (nailMatrix b * Matrix.of fun j k ↦ ‖b j‖ ^ 2 - sqD k j)) r k =
        reconstructPoint b (fun j ↦ ‖b j - rigidApply A_true v_true (m k)‖ ^ 2) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hsqD]
    have hPm : (P * homogMatrix m) r k = rigidApply A_true v_true (m k) r := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [P, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        homogMatrix_castSucc, homogMatrix_last, mul_one, rigidApply_apply, Matrix.mulVec,
        dotProduct]
    rw [hmul, hnail, hPm]
  have hdetM : IsUnit (homogMatrix m).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_homogMatrix_iff_affineSpan_eq_top m).mpr hm)
  have hpose : recoverPoseMatrix m b sqD = P := by
    rw [recoverPoseMatrix_def, ← Matrix.smul_mul, hX, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdetM, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · ext r c
    rw [recoverAttitude_apply, hpose]
    simp only [P, Matrix.of_apply, Fin.lastCases_castSucc]
  · ext r
    rw [recoverPosition_apply, hpose]
    simp only [P, Matrix.of_apply, Fin.lastCases_last]

/-! ### Step (3) Distance Matrix and Algorithm `\label{aLocate}` -/

/-- Step (3) squared-distance matrix `D^det := Δbarᵀ * C⁻¹ * Δbar` computed from the microphone
positions `m` and the `4 × k` microphone-to-source squared-distance matrix `Δ`. -/
noncomputable def detectedDistMatrix {k : ℕ} (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (Δ : Matrix (Fin 4) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let Δbar : Matrix (Fin 5) (Fin k) ℝ :=
    Matrix.of fun i l ↦ Fin.cases (1 : ℝ) (fun r ↦ Δ r l) i
  Δbarᵀ * (cayleyMengerMatrix m)⁻¹ * Δbar

/-- Definitional unfolding of `detectedDistMatrix`. -/
theorem detectedDistMatrix_def {k : ℕ} (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (Δ : Matrix (Fin 4) (Fin k) ℝ) :
    detectedDistMatrix m Δ =
      let Δbar : Matrix (Fin 5) (Fin k) ℝ :=
        Matrix.of fun i l ↦ Fin.cases (1 : ℝ) (fun r ↦ Δ r l) i
      Δbarᵀ * (cayleyMengerMatrix m)⁻¹ * Δbar := by rfl

/-- Correctness of Step (3): for non-coplanar microphones `m` moved by an orthogonal rigid motion
`(A, v)` and exact microphone-to-source squared distances `Δ r l = ‖A m_r + v - t_l‖²`,
`detectedDistMatrix m Δ` equals `sqDistMatrix t`. -/
theorem detectedDistMatrix_eq_sqDistMatrix {k : ℕ}
    {m : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hm : affineSpan ℝ (Set.range m) = ⊤)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} {t : Fin k → EuclideanSpace ℝ (Fin 3)}
    {Δ : Matrix (Fin 4) (Fin k) ℝ}
    (hΔ : ∀ r l, Δ r l = ‖rigidApply A v (m r) - t l‖ ^ 2) :
    detectedDistMatrix m Δ = sqDistMatrix t := by
  let m' : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun r ↦ rigidApply A v (m r)
  have hm'_span : affineSpan ℝ (Set.range m') = ⊤ := by
    rw [← borderedRank_sqDistMatrix_eq_three_iff_affineSpan_eq_top,
      sqDistMatrix_rigidApply hA, borderedRank_sqDistMatrix_eq_three_iff_affineSpan_eq_top]
    exact hm
  have hΔbar : (Matrix.of fun (i : Fin 5) (l : Fin k) ↦ Fin.cases (1 : ℝ) (fun r ↦ Δ r l) i) =
      distBorderMatrix m' t := by
    ext i l
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · simp
    · simp [m', hΔ r l, norm_sub_rev]
  rw [detectedDistMatrix_def]
  dsimp only
  rw [hΔbar, ← cayleyMengerMatrix_rigidApply hA v m]
  exact (sqDistMatrix_eq_transpose_mul_inv_cayleyMenger_mul
    (by simp [finrank_euclideanSpace]) hm'_span t).symm

/-- Step (7) source-list update: appends to `known` those points in `detected` not already
present in `known`. -/
noncomputable def appendNewSources (known detected : List (EuclideanSpace ℝ (Fin 3))) :
    List (EuclideanSpace ℝ (Fin 3)) :=
  known ++ detected.filter (fun x ↦ @decide (x ∉ known) (Classical.propDecidable _))

/-- Definitional unfolding of `appendNewSources`. -/
theorem appendNewSources_def (known detected : List (EuclideanSpace ℝ (Fin 3))) :
    appendNewSources known detected =
      known ++ detected.filter (fun x ↦ @decide (x ∉ known) (Classical.propDecidable _)) := by rfl

/-- Membership in `appendNewSources known detected` is the union of memberships in `known` and
`detected`. -/
@[simp, grind =]
theorem mem_appendNewSources_iff (known detected : List (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ appendNewSources known detected ↔ x ∈ known ∨ x ∈ detected := by
  simp only [appendNewSources_def, List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

/-- Steps (3)–(7) of Algorithm `\label{aLocate}` (self-location and environment-geometry update):
given microphone coordinates `m`, echo-matched squared distances `Δ`, and an optional list of
known sound sources `known`, returns either `none` (`FAIL`) or `some (updated, poseOpt)` where
`poseOpt = none` on initialization (`known = none`) and `poseOpt = some (A, v)` when known
sources were supplied. -/
noncomputable def locateStep {k : ℕ} (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (Δ : Matrix (Fin 4) (Fin k) ℝ)
    (known : Option (Σ n : ℕ, Fin n → EuclideanSpace ℝ (Fin 3))) :
    Option (List (EuclideanSpace ℝ (Fin 3)) ×
      Option (Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3))) :=
  let Ddet := detectedDistMatrix m Δ
  if borderedRank Ddet < 3 then none
  else
    match known with
    | none =>
      let t : Fin k → EuclideanSpace ℝ (Fin 3) :=
        fun l ↦ reconstructPoint m (fun r ↦ Δ r l)
      some (List.ofFn t, none)
    | some ⟨n, s⟩ =>
      if h : 4 ≤ k ∧ 4 ≤ n then
        let Dknown := sqDistMatrix s
        match matchSubmatrices (r := 4) Ddet Dknown (by omega) h.1 h.2 with
        | none => none
        | some (idxI, idxJ) =>
          let b : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun j ↦ s (idxJ j)
          let sqD : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun l j ↦ Δ l (idxI j)
          let A := recoverAttitude m b sqD
          let v := recoverPosition m b sqD
          let t : Fin k → EuclideanSpace ℝ (Fin 3) :=
            fun l ↦ reconstructPoint b (fun j ↦ Ddet (idxI j) l)
          some (appendNewSources (List.ofFn s) (List.ofFn t), some (A, v))
      else none

/-- Definitional unfolding of `locateStep`. -/
theorem locateStep_def {k : ℕ} (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (Δ : Matrix (Fin 4) (Fin k) ℝ)
    (known : Option (Σ n : ℕ, Fin n → EuclideanSpace ℝ (Fin 3))) :
    locateStep m Δ known =
      let Ddet := detectedDistMatrix m Δ
      if borderedRank Ddet < 3 then none
      else
        match known with
        | none =>
          let t : Fin k → EuclideanSpace ℝ (Fin 3) :=
            fun l ↦ reconstructPoint m (fun r ↦ Δ r l)
          some (List.ofFn t, none)
        | some ⟨n, s⟩ =>
          if h : 4 ≤ k ∧ 4 ≤ n then
            let Dknown := sqDistMatrix s
            match matchSubmatrices (r := 4) Ddet Dknown (by omega) h.1 h.2 with
            | none => none
            | some (idxI, idxJ) =>
              let b : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun j ↦ s (idxJ j)
              let sqD : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun l j ↦ Δ l (idxI j)
              let A := recoverAttitude m b sqD
              let v := recoverPosition m b sqD
              let t : Fin k → EuclideanSpace ℝ (Fin 3) :=
                fun l ↦ reconstructPoint b (fun j ↦ Ddet (idxI j) l)
              some (appendNewSources (List.ofFn s) (List.ofFn t), some (A, v))
          else none := by rfl

/-! ### Theorem `\label{tLocate}`: Correctness of Algorithm `\label{aLocate}` -/

/-- Theorem `\label{tLocate}` (zero-input initialization branch): when no known sources are
supplied and no ghost walls are detected (`Δ r l = ‖m r - t l‖²`), `locateStep` succeeds if and
only if the detected sources `t` are non-coplanar, and on success returns `List.ofFn t` with no
pose output. -/
theorem locateStep_correct_init {k : ℕ} {m : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hm : affineSpan ℝ (Set.range m) = ⊤) {t : Fin k → EuclideanSpace ℝ (Fin 3)}
    {Δ : Matrix (Fin 4) (Fin k) ℝ} (hΔ : ∀ r l, Δ r l = ‖m r - t l‖ ^ 2) :
    ((locateStep m Δ none).isSome ↔ affineSpan ℝ (Set.range t) = ⊤) ∧
    ∀ out poseOpt, locateStep m Δ none = some (out, poseOpt) →
      poseOpt = none ∧ out = List.ofFn t := by
  have h1_orth : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp
  have hΔ' : ∀ r l, Δ r l = ‖rigidApply 1 0 (m r) - t l‖ ^ 2 := by
    intro r l
    have hrig : rigidApply 1 0 (m r) = m r := by
      ext i
      simp [rigidApply_apply]
    rw [hrig, hΔ r l]
  have hDdet : detectedDistMatrix m Δ = sqDistMatrix t :=
    detectedDistMatrix_eq_sqDistMatrix hm h1_orth hΔ'
  have hbr_iff : ¬ borderedRank (sqDistMatrix t) < 3 ↔ affineSpan ℝ (Set.range t) = ⊤ := by
    rw [not_lt, three_le_borderedRank_sqDistMatrix_iff_affineSpan_eq_top]
  constructor
  · rw [locateStep_def]
    dsimp only
    rw [hDdet]
    split_ifs with hlt
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hspan
      exact (hbr_iff.mpr hspan) hlt
    · simp only [Option.isSome_some, true_iff]
      exact hbr_iff.mp hlt
  · intro out poseOpt heq
    rw [locateStep_def] at heq
    dsimp only at heq
    rw [hDdet] at heq
    by_cases hlt : borderedRank (sqDistMatrix t) < 3
    · simp only [hlt, ↓reduceIte] at heq
      cases heq
    · simp only [hlt, ↓reduceIte] at heq
      cases heq
      refine ⟨rfl, ?_⟩
      congr 1
      funext l
      simpa [hΔ] using nail_identity hm (t l)

/-- Theorem `\label{tLocate}` (with-input self-location and map-update branch): under no ghost
walls (`\label{tLocateA}`) and sound-source distance rigidity (`\label{tLocateB}`), `locateStep`
succeeds if and only if four non-coplanar detected sources match known sources, and on success
recovers the exact vehicle attitude `A_true ∈ O₃(ℝ)`, position `v_true`, and updated source set
`Set.range s ∪ Set.range t`. -/
theorem locateStep_correct_with_known {k n : ℕ} {m : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hm : affineSpan ℝ (Set.range m) = ⊤)
    (A_true : Matrix.orthogonalGroup (Fin 3) ℝ) (v_true : EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : SourceDistanceRigidity S)
    {s : Fin n → EuclideanSpace ℝ (Fin 3)} (hs : ∀ j, s j ∈ S)
    {t : Fin k → EuclideanSpace ℝ (Fin 3)} (ht : ∀ l, t l ∈ S)
    {Δ : Matrix (Fin 4) (Fin k) ℝ}
    (hΔ : ∀ r l, Δ r l = ‖rigidApply A_true.1 v_true (m r) - t l‖ ^ 2) :
    ((locateStep m Δ (some ⟨n, s⟩)).isSome ↔
      ∃ (idxI : Fin 4 → Fin k) (idxJ : Fin 4 → Fin n),
        StrictMono idxI ∧ Function.Injective idxJ ∧
        affineSpan ℝ (Set.range (t ∘ idxI)) = ⊤ ∧
        ∀ a, t (idxI a) = s (idxJ a)) ∧
    ∀ updated poseOpt, locateStep m Δ (some ⟨n, s⟩) = some (updated, poseOpt) →
      (∃ A_out v_out, poseOpt = some (A_out, v_out) ∧
        A_out = A_true.1 ∧ A_out ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ v_out = v_true) ∧
      ∀ x, x ∈ updated ↔ x ∈ Set.range s ∪ Set.range t := by
  have hDdet : detectedDistMatrix m Δ = sqDistMatrix t :=
    detectedDistMatrix_eq_sqDistMatrix hm A_true.2 hΔ
  have hmatch_eq : ∀ (idxI : Fin 4 → Fin k) (idxJ : Fin 4 → Fin n),
      IsMatchingSubmatrix (sqDistMatrix t) (sqDistMatrix s) idxI idxJ →
      affineSpan ℝ (Set.range (t ∘ idxI)) = ⊤ ∧ ∀ a, t (idxI a) = s (idxJ a) := by
    intro idxI idxJ hmatch
    rw [isMatchingSubmatrix_iff, sqDistMatrix_submatrix, sqDistMatrix_submatrix] at hmatch
    obtain ⟨_, _, hsub, hbr⟩ := hmatch
    have hspan : affineSpan ℝ (Set.range (t ∘ idxI)) = ⊤ :=
      (borderedRank_sqDistMatrix_eq_three_iff_affineSpan_eq_top (t ∘ idxI)).mp hbr
    have hdist : ∀ a b : Fin 4, a < b → ‖(t ∘ idxI) a - (t ∘ idxI) b‖ =
        ‖(s ∘ idxJ) a - (s ∘ idxJ) b‖ := by
      intro a b _
      have hab := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M a b) hsub
      simp only [sqDistMatrix_apply] at hab
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hab
    exact ⟨hspan, (sourceDistanceRigidity_iff S).mp hS (t ∘ idxI) (s ∘ idxJ)
      (fun a ↦ ht (idxI a)) (fun a ↦ hs (idxJ a)) hspan hdist⟩
  constructor
  · constructor
    · intro hsome
      rw [locateStep_def] at hsome
      dsimp only at hsome
      rw [hDdet] at hsome
      by_cases hlt : borderedRank (sqDistMatrix t) < 3
      · simp only [hlt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hsome
      · simp only [hlt, ↓reduceIte] at hsome
        by_cases h4 : 4 ≤ k ∧ 4 ≤ n
        · simp only [h4.1, h4.2, and_self, ↓reduceDIte] at hsome
          cases hmatch : matchSubmatrices (r := 4) (sqDistMatrix t) (sqDistMatrix s)
              (by omega) h4.1 h4.2 with
          | none => simp [hmatch] at hsome
          | some p =>
            rcases p with ⟨idxI, idxJ⟩
            have hm_spec := (matchSubmatrices_correct_euclidean t (by omega) h4.1 h4.2
              (isSymm_sqDistMatrix s)).1 idxI idxJ hmatch
            have ⟨hspan, heq⟩ := hmatch_eq idxI idxJ hm_spec
            rw [isMatchingSubmatrix_iff] at hm_spec
            exact ⟨idxI, idxJ, hm_spec.1, hm_spec.2.1, hspan, heq⟩
        · simp only [h4, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] at hsome
    · rintro ⟨idxI, idxJ, hmono, hinj, hspan, heq⟩
      have hk4 : 4 ≤ k := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective idxI hmono.injective
      have hn4 : 4 ≤ n := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective idxJ hinj
      have ht_span : affineSpan ℝ (Set.range t) = ⊤ :=
        top_le_iff.mp (hspan ▸ affineSpan_mono ℝ (Set.range_comp_subset_range idxI t))
      have hnotlt : ¬ borderedRank (sqDistMatrix t) < 3 := by
        rw [not_lt, three_le_borderedRank_sqDistMatrix_iff_affineSpan_eq_top]
        exact ht_span
      have hspec : IsMatchingSubmatrix (sqDistMatrix t) (sqDistMatrix s) idxI idxJ := by
        rw [isMatchingSubmatrix_iff, sqDistMatrix_submatrix, sqDistMatrix_submatrix]
        refine ⟨hmono, hinj, ?_,
          (borderedRank_sqDistMatrix_eq_three_iff_affineSpan_eq_top (t ∘ idxI)).mpr hspan⟩
        ext a b
        simp [heq a, heq b]
      have hmsome : (matchSubmatrices (r := 4) (sqDistMatrix t) (sqDistMatrix s)
          (by omega) hk4 hn4).isSome :=
        (matchSubmatrices_correct_euclidean t (by omega) hk4 hn4
          (isSymm_sqDistMatrix s)).2.mpr ⟨idxI, idxJ, hspec⟩
      obtain ⟨⟨idxI', idxJ'⟩, hmatch⟩ := Option.isSome_iff_exists.mp hmsome
      rw [locateStep_def]
      dsimp only
      rw [hDdet]
      simp only [hnotlt, ↓reduceIte, hk4, hn4, and_self, ↓reduceDIte, hmatch, Option.isSome_some]
  · intro updated poseOpt hloc
    rw [locateStep_def] at hloc
    dsimp only at hloc
    rw [hDdet] at hloc
    by_cases hlt : borderedRank (sqDistMatrix t) < 3
    · simp only [hlt, ↓reduceIte] at hloc
      cases hloc
    · simp only [hlt, ↓reduceIte] at hloc
      by_cases h4 : 4 ≤ k ∧ 4 ≤ n
      · simp only [h4.1, h4.2, and_self, ↓reduceDIte] at hloc
        cases hmatch : matchSubmatrices (r := 4) (sqDistMatrix t) (sqDistMatrix s)
            (by omega) h4.1 h4.2 with
        | none => simp [hmatch] at hloc
        | some p =>
          rcases p with ⟨idxI, idxJ⟩
          rw [hmatch] at hloc
          injection hloc with hpair
          injection hpair with hupd hpose
          have hm_spec := (matchSubmatrices_correct_euclidean t (by omega) h4.1 h4.2
            (isSymm_sqDistMatrix s)).1 idxI idxJ hmatch
          have ⟨hspan_tI, heq_ts⟩ := hmatch_eq idxI idxJ hm_spec
          let b : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun j ↦ s (idxJ j)
          have hb_eq : b = t ∘ idxI := funext fun j ↦ (heq_ts j).symm
          have hb_span : affineSpan ℝ (Set.range b) = ⊤ := hb_eq ▸ hspan_tI
          let sqD : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun l j ↦ Δ l (idxI j)
          have hsqD : ∀ l j, sqD l j = ‖b j - rigidApply A_true.1 v_true (m l)‖ ^ 2 := by
            intro l j
            simp only [sqD, Matrix.of_apply, hΔ l (idxI j), b, ← heq_ts j, norm_sub_rev]
          have ⟨hA_rec, hv_rec⟩ := pose_recovery_eq hm hb_span hsqD
          have ht_rec : (fun l ↦ reconstructPoint b (fun j ↦ sqDistMatrix t (idxI j) l)) = t := by
            ext l r
            have harg : (fun j ↦ sqDistMatrix t (idxI j) l) = fun j ↦ ‖b j - t l‖ ^ 2 := by
              ext j
              simp [b, ← heq_ts j]
            rw [harg, nail_identity hb_span (t l)]
          refine ⟨⟨recoverAttitude m b sqD, recoverPosition m b sqD,
            hpose.symm, hA_rec, hA_rec ▸ A_true.2, hv_rec⟩, fun x ↦ ?_⟩
          rw [← hupd, ht_rec, mem_appendNewSources_iff, List.mem_ofFn, List.mem_ofFn,
            Set.mem_union, Set.mem_range, Set.mem_range]
      · simp only [h4, ↓reduceDIte] at hloc
        cases hloc

/-! ### Combined End-to-End 3D Theorem (`\label{tSymmetries3D}` + `\label{tLocate}`) -/

/-- End-to-end three-dimensional localization theorem combining Theorem `\label{tSymmetries3D}`
(`symmetries_three_dim_implies_source_rigidity`) and Theorem `\label{tLocate}`
(`locateStep_correct_with_known`): for any finite arrangement `ℋ` of affine hyperplanes in `ℝ³`,
there exists a nonzero polynomial `f ∈ ℝ[x₀, x₁, x₂]` such that for every loudspeaker position
`L` with `f(L) ≠ 0`, `locateStep` is sound and exact on the resulting sound-source set
`insert L {ref_H(L) | H ∈ ℋ}`. -/
theorem generic_loudspeaker_locateStep_correct
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))))
    (hℋ : ∀ H ∈ ℋ, IsAffineHyperplane H) :
    ∃ f : MvPolynomial (Fin 3) ℝ, f ≠ 0 ∧
      ∀ L : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval L.ofLp f ≠ 0 →
        let S : Set (EuclideanSpace ℝ (Fin 3)) :=
          insert L ((fun H ↦ hyperplaneRefl H L) '' (ℋ : Set _))
        ∀ {k n : ℕ} {m : Fin 4 → EuclideanSpace ℝ (Fin 3)},
          affineSpan ℝ (Set.range m) = ⊤ →
          ∀ (A_true : Matrix.orthogonalGroup (Fin 3) ℝ)
            (v_true : EuclideanSpace ℝ (Fin 3))
            {s : Fin n → EuclideanSpace ℝ (Fin 3)}
            {t : Fin k → EuclideanSpace ℝ (Fin 3)}
            {Δ : Matrix (Fin 4) (Fin k) ℝ},
            (∀ j, s j ∈ S) → (∀ l, t l ∈ S) →
            (∀ r l, Δ r l = ‖rigidApply A_true.1 v_true (m r) - t l‖ ^ 2) →
            ((locateStep m Δ (some ⟨n, s⟩)).isSome ↔
              ∃ (idxI : Fin 4 → Fin k) (idxJ : Fin 4 → Fin n),
                StrictMono idxI ∧ Function.Injective idxJ ∧
                affineSpan ℝ (Set.range (t ∘ idxI)) = ⊤ ∧
                ∀ a, t (idxI a) = s (idxJ a)) ∧
            ∀ updated poseOpt,
              locateStep m Δ (some ⟨n, s⟩) = some (updated, poseOpt) →
                (∃ A_out v_out, poseOpt = some (A_out, v_out) ∧
                  A_out = A_true.1 ∧ A_out ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
                  v_out = v_true) ∧
                ∀ x, x ∈ updated ↔ x ∈ Set.range s ∪ Set.range t := by
  obtain ⟨f, hf_ne, hrig⟩ := symmetries_three_dim_implies_source_rigidity ℋ hℋ
  exact ⟨f, hf_ne, fun L hL _ _ _ hm A_true v_true _ _ _ hs ht hΔ ↦
    locateStep_correct_with_known hm A_true v_true (hrig L hL) hs ht hΔ⟩

/-! ### Concrete Intended-Domain 3D Non-Vacuity Witness -/

/-- Every nonzero multivariate polynomial over `ℝ` has a non-root in `ℝ³`. -/
private lemma exists_eval_ne_zero_fin3 {f : MvPolynomial (Fin 3) ℝ} (hf : f ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval v.ofLp f ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hf
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact hall (WithLp.toLp 2 x)

/-- Concrete three-dimensional intended-domain non-vacuity witness jointly inhabiting all
hypotheses of `generic_loudspeaker_locateStep_correct` and `locateStep_correct_with_known`:
the microphone tetrahedron `(0, e₀, e₁, e₂)`, a `90°` z-axis rotation `A_true ≠ 1`, translation
`v_true = (3, -2, 5) ≠ 0`, four room walls `{x₀ = 0, x₁ = 0, x₂ = 0, x₀ = 1}`, and a generic
loudspeaker position `L` where `locateStep` succeeds (`≠ none`) and recovers `(A_true, v_true)`
and the updated 5-source map. -/
theorem witness_locateStep_correct :
    ∃ (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))))
      (f : MvPolynomial (Fin 3) ℝ) (L : EuclideanSpace ℝ (Fin 3))
      (m : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (A_true : Matrix.orthogonalGroup (Fin 3) ℝ) (v_true : EuclideanSpace ℝ (Fin 3))
      (s : Fin 4 → EuclideanSpace ℝ (Fin 3)) (t : Fin 5 → EuclideanSpace ℝ (Fin 3))
      (Δ : Matrix (Fin 4) (Fin 5) ℝ) (updated : List (EuclideanSpace ℝ (Fin 3))),
      (∀ H ∈ ℋ, IsAffineHyperplane H) ∧
      f ≠ 0 ∧ MvPolynomial.eval L.ofLp f ≠ 0 ∧
      affineSpan ℝ (Set.range m) = ⊤ ∧
      A_true.1 ≠ 1 ∧ v_true ≠ 0 ∧
      (∀ j, s j ∈ insert L ((fun H ↦ hyperplaneRefl H L) '' (ℋ : Set _))) ∧
      (∀ l, t l ∈ insert L ((fun H ↦ hyperplaneRefl H L) '' (ℋ : Set _))) ∧
      (∀ r l, Δ r l = ‖rigidApply A_true.1 v_true (m r) - t l‖ ^ 2) ∧
      locateStep m Δ (some ⟨4, s⟩) = some (updated, some (A_true.1, v_true)) ∧
      (∀ x, x ∈ updated ↔ x ∈ Set.range s ∪ Set.range t) := by
  classical
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun r ↦ EuclideanSpace.single r 1
  have he_norm : ∀ r : Fin 3, ‖e r‖ = 1 := fun r ↦ by simp [e]
  have he_ne : ∀ r : Fin 3, e r ≠ 0 := fun r h0 ↦ by
    have h1 : ‖e r‖ = 0 := by rw [h0, norm_zero]
    rw [he_norm r] at h1
    norm_num at h1
  let H₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := normalHyperplane (e 0) 0
  let H₁ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := normalHyperplane (e 1) 0
  let H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := normalHyperplane (e 2) 0
  let H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := normalHyperplane (e 0) 1
  let ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := {H₀, H₁, H₂, H₃}
  have hℋ : ∀ H ∈ ℋ, IsAffineHyperplane H := by
    intro H hH
    simp only [ℋ, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl | rfl <;> exact isAffineHyperplane_normalHyperplane (he_ne _) _
  obtain ⟨f, hf_ne, hf⟩ := generic_loudspeaker_locateStep_correct ℋ hℋ
  let g : MvPolynomial (Fin 3) ℝ :=
    f * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  have hg_ne : g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hf_ne (MvPolynomial.X_ne_zero 0))
      (MvPolynomial.X_ne_zero 1)) (MvPolynomial.X_ne_zero 2)
  obtain ⟨L, hLg⟩ := exists_eval_ne_zero_fin3 hg_ne
  simp only [g, map_mul, MvPolynomial.eval_X] at hLg
  have hLf : MvPolynomial.eval L.ofLp f ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hLg))
  have hL0 : L 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hLg))
  have hL1 : L 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hLg)
  have hL2 : L 2 ≠ 0 := right_ne_zero_of_mul hLg
  let m : Fin 4 → EuclideanSpace ℝ (Fin 3) := Fin.cases 0 e
  have hm_span : affineSpan ℝ (Set.range m) = ⊤ := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ affineSpan ℝ (Set.range m) :=
      subset_affineSpan ℝ _ ⟨0, rfl⟩
    have hdir : (affineSpan ℝ (Set.range m)).direction = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
        ext r; fin_cases r <;> simp [e]
      have he_dir : ∀ r : Fin 3, e r ∈ (affineSpan ℝ (Set.range m)).direction := fun r ↦ by
        have hmem := AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ (Set.range m) ⟨r.succ, rfl⟩) h0
        simpa [m, vsub_eq_sub, sub_zero] using hmem
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (he_dir 0))
          (Submodule.smul_mem _ _ (he_dir 1)))
        (Submodule.smul_mem _ _ (he_dir 2))
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem h0, hdir]
    trivial
  let A_mat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 1 => -1
      | 1, 0 => 1
      | 2, 2 => 1
      | _, _ => 0
  have hA_orth : A_mat ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A_mat, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  let A_true : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨A_mat, hA_orth⟩
  have hA_ne : A_true.1 ≠ 1 := by
    intro h1
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h1
    simp [A_true, A_mat] at h00
  let v_true : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, -2, 5]
  have hv_ne : v_true ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0
    simp [v_true] at h0'
  let s : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    Fin.cases L (fun r ↦ hyperplaneRefl (normalHyperplane (e r) 0) L)
  let t : Fin 5 → EuclideanSpace ℝ (Fin 3) := Fin.lastCases (hyperplaneRefl H₃ L) s
  let Δ : Matrix (Fin 4) (Fin 5) ℝ :=
    Matrix.of fun r l ↦ ‖rigidApply A_true.1 v_true (m r) - t l‖ ^ 2
  have hs_mem : ∀ j, s j ∈ insert L ((fun H ↦ hyperplaneRefl H L) '' (ℋ : Set _)) := by
    intro j
    refine Fin.cases (Set.mem_insert L _) (fun r ↦ Set.mem_insert_of_mem L ?_) j
    refine ⟨normalHyperplane (e r) 0, ?_, rfl⟩
    fin_cases r <;> simp [ℋ, H₀, H₁, H₂]
  have ht_mem : ∀ l, t l ∈ insert L ((fun H ↦ hyperplaneRefl H L) '' (ℋ : Set _)) := by
    intro l
    refine Fin.lastCases ?_ (fun j ↦ ?_) l
    · simp only [t, Fin.lastCases_last]
      exact Set.mem_insert_of_mem L ⟨H₃, by simp [ℋ], rfl⟩
    · simp only [t, Fin.lastCases_castSucc]
      exact hs_mem j
  have hrefl_coord : ∀ r : Fin 3,
      hyperplaneRefl (normalHyperplane (e r) 0) L - L = (-(2 * L r)) • e r := by
    intro r
    have hHr := isAffineHyperplane_normalHyperplane (he_ne r) 0
    have he_mem : e r ∈ (normalHyperplane (e r) 0).directionᗮ := by
      rw [orthogonal_direction_normalHyperplane (he_ne r) 0]
      exact Submodule.subset_span (Set.mem_singleton _)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ normalHyperplane (e r) 0 := by
      simp
    rw [hyperplaneRefl_formula hHr (he_norm r) he_mem h0_mem L, sub_zero,
      EuclideanSpace.inner_single_left]
    simp only [conj_trivial, one_mul, neg_smul]
    abel
  have hs_span : affineSpan ℝ (Set.range s) = ⊤ := by
    have hL_mem : L ∈ affineSpan ℝ (Set.range s) := subset_affineSpan ℝ _ ⟨0, rfl⟩
    have hdir : (affineSpan ℝ (Set.range s)).direction = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have he_dir : ∀ r : Fin 3, e r ∈ (affineSpan ℝ (Set.range s)).direction := fun r ↦ by
        have hLr : L r ≠ 0 := by fin_cases r <;> assumption
        have hdiff : (-(2 * L r)) • e r ∈ (affineSpan ℝ (Set.range s)).direction := by
          have hmem := AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ (Set.range s) ⟨r.succ, rfl⟩) hL_mem
          simpa [s, vsub_eq_sub, hrefl_coord r] using hmem
        have hscaled := Submodule.smul_mem _ (-(2 * L r))⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hLr)),
          one_smul] at hscaled
      have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
        ext r; fin_cases r <;> simp [e]
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (he_dir 0))
          (Submodule.smul_mem _ _ (he_dir 1)))
        (Submodule.smul_mem _ _ (he_dir 2))
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hL_mem, hdir]
    trivial
  have hΔ : ∀ r l, Δ r l = ‖rigidApply A_true.1 v_true (m r) - t l‖ ^ 2 := fun r l ↦ rfl
  have ⟨hisSome_iff, hsound⟩ := hf L hLf hm_span A_true v_true hs_mem ht_mem hΔ
  have hisSome : (locateStep m Δ (some ⟨4, s⟩)).isSome := by
    refine hisSome_iff.mpr ⟨Fin.castSucc, id, Fin.strictMono_castSucc, Function.injective_id,
      ?_, fun a ↦ by simp [t]⟩
    have hcomp : t ∘ Fin.castSucc = s := funext fun a ↦ by simp [t]
    rw [hcomp]
    exact hs_span
  obtain ⟨⟨updated, poseOpt⟩, hloc⟩ := Option.isSome_iff_exists.mp hisSome
  obtain ⟨⟨A_out, v_out, hpose, rfl, _, rfl⟩, hupd⟩ := hsound updated poseOpt hloc
  rw [hpose] at hloc
  exact ⟨ℋ, f, L, m, A_true, v_true, s, t, Δ, updated,
    hℋ, hf_ne, hLf, hm_span, hA_ne, hv_ne, hs_mem, ht_mem, hΔ, hloc, hupd⟩

end

end Papers.arxiv_2403_00698
