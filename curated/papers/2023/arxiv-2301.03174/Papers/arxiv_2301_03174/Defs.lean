module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Liqun Qi, Xiangke Wang, Chunfeng Cui, "Augmented Quaternion and Augmented Unit Quaternion
   Optimization", arXiv:2301.03174 (v1), https://arxiv.org/abs/2301.03174. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Sqrt

/-!
# Augmented Quaternions, Augmented Unit Quaternions, and Weighted Norms

Core carriers, algebraic operations, cross-product and rotation matrix bridges, and weighted norms
for augmented quaternions (`arXiv:2301.03174v1`, Sections 2, 3, and 5):

1. **Cross-product matrix and rotation matrix bridge**: `AugmentedQuaternion.crossMatrix` (`T(q)`),
   `AugmentedQuaternion.rotAct`, `AugmentedQuaternion.rotTransposeAct`, and the explicit expansion
   `AugmentedQuaternion.rotMatrix_transpose_eq_vecMulVec` matching `Quaternion.rotMatrix`.
2. **Augmented quaternions `AugmentedQuaternion` (`𝔸`)**: pairs `[p, t] ∈ ℍ[ℝ] × ℝ³` forming a
   7-dimensional real inner-product space (`AugmentedQuaternion.finrank_eq_seven`) equipped with
   augmented multiplication `x * y = [p * q, u + R(q)ᵀ t]` and identity `1 = [1, 0]`.
3. **Augmented unit quaternions `AugmentedUnitQuaternion` (`𝔸𝕌`) and augmented vector quaternions
   `AugmentedVectorQuaternion` (`𝔸𝕍`)**: unit-quaternion pairs `|p| = 1` and the 6-dimensional
   real subspace of pure-quaternion pairs `[0, r, t]`.
4. **Weighted norms**: `AugmentedQuaternion.weightedNorm σ` (`|x|_σ`) on `𝔸` and
   `AugmentedQuaternion.vecWeightedNorm σ` (`‖x‖_σ`) on `𝔸ⁿ` for `σ > 0`, together with full
   positivity, definiteness, homogeneity, and triangle-inequality proofs.

## Source correspondence

* `main.tex` (`arXiv:2301.03174v1`):
  - Section 2 (`\label{cross}`): `AugmentedQuaternion.crossMatrix`,
    `AugmentedQuaternion.crossMatrix_mulVec`, `AugmentedQuaternion.crossMatrix_transpose_mulVec`.
  - Section 3 (`\label{eq:Aproduct}`, `\label{eq:R}`): `AugmentedQuaternion`,
    `AugmentedQuaternion.instMul`, `AugmentedQuaternion.instOne`,
    `AugmentedQuaternion.rotMatrix_transpose_eq_vecMulVec`, `AugmentedUnitQuaternion`,
    `AugmentedVectorQuaternion`.
  - Section 5 (`|x|`, `‖x‖`, `σ > 0`): `AugmentedQuaternion.weightedNorm`,
    `AugmentedQuaternion.vecWeightedNorm` and norm axioms for `σ > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2301_03174

open scoped Matrix Quaternion RealInnerProductSpace

/-- An augmented quaternion `x = [p, t]` consisting of a real quaternion `quat : ℍ[ℝ]` and a
three-dimensional Euclidean translation vector `trans : EuclideanSpace ℝ (Fin 3)`. -/
@[ext]
structure AugmentedQuaternion where
  /-- The quaternion part `p ∈ ℍ[ℝ]`. -/
  quat : ℍ[ℝ]
  /-- The three-dimensional translation part `t ∈ ℝ³`. -/
  trans : EuclideanSpace ℝ (Fin 3)

/-- An augmented unit quaternion `x = [p, t]` whose quaternion part satisfies `|p|² = 1`. -/
@[ext]
structure AugmentedUnitQuaternion where
  /-- The unit quaternion part `p ∈ ℍ[ℝ]`. -/
  quat : ℍ[ℝ]
  /-- The three-dimensional translation part `t ∈ ℝ³`. -/
  trans : EuclideanSpace ℝ (Fin 3)
  /-- Unit reduced-norm constraint `normSq quat = 1`. -/
  normSq_eq : Quaternion.normSq quat = 1

namespace AugmentedQuaternion

section CrossAndRotation

/-- Skew-symmetric cross-product matrix `T(q)` such that `T(q) p = p × q`. -/
def crossMatrix (q : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, q 2, -q 1],
      ![-q 2, 0, q 0],
      ![q 1, -q 0, 0]]

/-- Explicit matrix formula for `AugmentedQuaternion.crossMatrix`. -/
theorem crossMatrix_def (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q =
      Matrix.of
        ![![0, q 2, -q 1],
          ![-q 2, 0, q 0],
          ![q 1, -q 0, 0]] := rfl

@[simp, grind =] theorem crossMatrix_zero_zero (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 0 0 = 0 := rfl
@[simp, grind =] theorem crossMatrix_zero_one (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 0 1 = q 2 := rfl
@[simp, grind =] theorem crossMatrix_zero_two (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 0 2 = -q 1 := rfl
@[simp, grind =] theorem crossMatrix_one_zero (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 1 0 = -q 2 := rfl
@[simp, grind =] theorem crossMatrix_one_one (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 1 1 = 0 := rfl
@[simp, grind =] theorem crossMatrix_one_two (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 1 2 = q 0 := rfl
@[simp, grind =] theorem crossMatrix_two_zero (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 2 0 = q 1 := rfl
@[simp, grind =] theorem crossMatrix_two_one (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 2 1 = -q 0 := rfl
@[simp, grind =] theorem crossMatrix_two_two (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q 2 2 = 0 := rfl

/-- Relation `T(q) = -crossProductMatrix ℝ q` to `TauCeti.crossProductMatrix`. -/
theorem crossMatrix_eq_neg_tauCeti (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix q = -TauCeti.crossProductMatrix ℝ (WithLp.ofLp q) := by
  rw [TauCeti.crossProductMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetry `T(-q) = T(q)ᵀ` of `crossMatrix`. -/
@[simp, grind =] theorem crossMatrix_neg (q : EuclideanSpace ℝ (Fin 3)) :
    crossMatrix (-q) = (crossMatrix q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Right cross-product identity `T(q) p = p × q`. -/
theorem crossMatrix_mulVec (p q : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (crossMatrix q *ᵥ WithLp.ofLp p) =
      WithLp.toLp 2 (WithLp.ofLp p ⨯₃ WithLp.ofLp q) := by
  rw [crossMatrix_eq_neg_tauCeti, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec,
    cross_anticomm]

/-- Left cross-product identity `T(p)ᵀ q = p × q`. -/
theorem crossMatrix_transpose_mulVec (p q : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((crossMatrix p)ᵀ *ᵥ WithLp.ofLp q) =
      WithLp.toLp 2 (WithLp.ofLp p ⨯₃ WithLp.ofLp q) := by
  rw [← crossMatrix_neg, crossMatrix_mulVec]
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- Explicit outer-product and skew-matrix expansion of `R(q)ᵀ` matching `Quaternion.rotMatrix`. -/
theorem rotMatrix_transpose_eq_vecMulVec (q : ℍ[ℝ]) :
    (Quaternion.rotMatrix q)ᵀ =
      (2 : ℝ) • Matrix.vecMulVec (WithLp.ofLp q.vecPart) (WithLp.ofLp q.vecPart) +
        (q.re ^ 2 - ⟪q.vecPart, q.vecPart⟫) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (2 * q.re) • (crossMatrix q.vecPart)ᵀ := by
  have him : ⟪q.vecPart, q.vecPart⟫ = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Quaternion.vecPart_def, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    dsimp
    ring
  rw [him]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Quaternion.vecPart_def] <;> ring

/-- Action of `R(q)` on `t : EuclideanSpace ℝ (Fin 3)` via `Quaternion.rotateVec q t`. -/
noncomputable def rotAct (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Quaternion.rotateVec q t

/-- Explicit definition of `AugmentedQuaternion.rotAct`. -/
theorem rotAct_def (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct q t = Quaternion.rotateVec q t := rfl

/-- Action of `R(q)ᵀ` on `t : EuclideanSpace ℝ (Fin 3)` via `Quaternion.rotateVec (star q) t`. -/
noncomputable def rotTransposeAct (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  Quaternion.rotateVec (star q) t

/-- Explicit definition of `AugmentedQuaternion.rotTransposeAct`. -/
theorem rotTransposeAct_def (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct q t = Quaternion.rotateVec (star q) t := rfl

@[simp, grind =] theorem rotAct_one (t : EuclideanSpace ℝ (Fin 3)) : rotAct 1 t = t :=
  Quaternion.rotateVec_one t

@[simp, grind =] theorem rotTransposeAct_one (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct 1 t = t := by
  rw [rotTransposeAct_def, star_one, Quaternion.rotateVec_one]

@[simp, grind =] theorem rotAct_zero (q : ℍ[ℝ]) : rotAct q 0 = 0 := by
  rw [rotAct_def, Quaternion.rotateVec_def, Quaternion.ofVec_zero, mul_zero, zero_mul,
    Quaternion.vecPart_zero]

@[simp, grind =] theorem rotTransposeAct_zero (q : ℍ[ℝ]) : rotTransposeAct q 0 = 0 :=
  rotAct_zero (star q)

@[simp, grind =] theorem rotAct_add (q : ℍ[ℝ]) (u v : EuclideanSpace ℝ (Fin 3)) :
    rotAct q (u + v) = rotAct q u + rotAct q v :=
  Quaternion.rotateVec_add q u v

@[simp, grind =] theorem rotTransposeAct_add (q : ℍ[ℝ]) (u v : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct q (u + v) = rotTransposeAct q u + rotTransposeAct q v :=
  Quaternion.rotateVec_add (star q) u v

@[simp, grind =] theorem rotAct_neg (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct q (-t) = -rotAct q t := by
  rw [rotAct_def, rotAct_def, ← neg_one_smul ℝ t, Quaternion.rotateVec_smul, neg_one_smul]

@[simp, grind =] theorem rotTransposeAct_neg (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct q (-t) = -rotTransposeAct q t := by
  simpa [rotTransposeAct_def, rotAct_def] using rotAct_neg (star q) t

@[simp, grind =] theorem rotAct_smul (q : ℍ[ℝ]) (c : ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct q (c • t) = c • rotAct q t :=
  Quaternion.rotateVec_smul q c t

@[simp, grind =] theorem rotTransposeAct_smul (q : ℍ[ℝ]) (c : ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct q (c • t) = c • rotTransposeAct q t :=
  Quaternion.rotateVec_smul (star q) c t

@[simp, grind =] theorem rotAct_neg_quat (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct (-q) t = rotAct q t :=
  Quaternion.rotateVec_neg q t

@[simp, grind =] theorem rotTransposeAct_neg_quat (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct (-q) t = rotTransposeAct q t := by
  rw [rotTransposeAct_def, star_neg, Quaternion.rotateVec_neg, ← rotTransposeAct_def]

@[simp, grind =] theorem rotTransposeAct_star (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct (star q) t = rotAct q t := by
  rw [rotTransposeAct_def, star_star, rotAct_def]

@[simp, grind =] theorem rotAct_star (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct (star q) t = rotTransposeAct q t := rfl

/-- Composition law `R(p * q) t = R(p) (R(q) t)`. -/
theorem rotAct_mul (p q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct (p * q) t = rotAct p (rotAct q t) :=
  Quaternion.rotateVec_mul p q t

/-- Anti-composition law `R(p * q)ᵀ t = R(q)ᵀ (R(p)ᵀ t)`. -/
theorem rotTransposeAct_mul (p q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct (p * q) t = rotTransposeAct q (rotTransposeAct p t) := by
  rw [rotTransposeAct_def, star_mul, Quaternion.rotateVec_mul]
  rfl

/-- Matrix-vector formula `WithLp.ofLp (rotAct q t) = Quaternion.rotMatrix q *ᵥ WithLp.ofLp t`. -/
theorem ofLp_rotAct (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (rotAct q t) = Quaternion.rotMatrix q *ᵥ WithLp.ofLp t := by
  have hpure :
      Quaternion.pureOfVec (WithLp.ofLp (rotAct q t)) =
        Quaternion.pureOfVec (Quaternion.rotMatrix q *ᵥ WithLp.ofLp t) := by
    rw [Quaternion.pureOfVec_rotMatrix_mulVec, rotAct_def]
    have hof := Quaternion.ofVec_rotateVec q t
    have h1 : ∀ v : EuclideanSpace ℝ (Fin 3),
        Quaternion.ofVec v = Quaternion.pureOfVec (WithLp.ofLp v) := fun v ↦ by
      ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, Quaternion.pureOfVec_def]
    rw [← h1, ← h1, hof]
  exact Quaternion.pureOfVec_injective hpure

/-- Matrix-vector formula
`WithLp.ofLp (rotTransposeAct q t) = (Quaternion.rotMatrix q)ᵀ *ᵥ WithLp.ofLp t`. -/
theorem ofLp_rotTransposeAct (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (rotTransposeAct q t) = (Quaternion.rotMatrix q)ᵀ *ᵥ WithLp.ofLp t := by
  rw [← Quaternion.rotMatrix_star, rotTransposeAct_def]
  exact ofLp_rotAct (star q) t

/-- Scalar-quaternion scaling `rotAct (r : ℍ[ℝ]) t = r ^ 2 • t`. -/
theorem rotAct_coe (r : ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct (r : ℍ[ℝ]) t = r ^ 2 • t := by
  rw [rotAct_def]
  apply Quaternion.ofVec_inj.mp
  rw [Quaternion.ofVec_rotateVec, Quaternion.star_coe, Quaternion.mul_coe_eq_smul,
    Quaternion.coe_mul_eq_smul, smul_smul, ← sq, Quaternion.ofVec_smul]

/-- For any quaternion `q`, `rotTransposeAct q (rotAct q t) = (normSq q) ^ 2 • t`. -/
theorem rotTransposeAct_rotAct (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct q (rotAct q t) = Quaternion.normSq q ^ 2 • t := by
  rw [rotTransposeAct_def, ← rotAct_def, ← rotAct_mul, Quaternion.star_mul_self, rotAct_coe]

/-- For any quaternion `q`, `rotAct q (rotTransposeAct q t) = (normSq q) ^ 2 • t`. -/
theorem rotAct_rotTransposeAct (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct q (rotTransposeAct q t) = Quaternion.normSq q ^ 2 • t := by
  rw [rotTransposeAct_def, ← rotAct_def, ← rotAct_mul, Quaternion.self_mul_star, rotAct_coe]

/-- For a unit quaternion (`normSq q = 1`), `rotTransposeAct q (rotAct q t) = t`. -/
@[simp, grind =] theorem rotTransposeAct_rotAct_of_normSq_eq_one {q : ℍ[ℝ]}
    (hq : Quaternion.normSq q = 1) (t : EuclideanSpace ℝ (Fin 3)) :
    rotTransposeAct q (rotAct q t) = t := by
  rw [rotTransposeAct_rotAct, hq, one_pow, one_smul]

/-- For a unit quaternion (`normSq q = 1`), `rotAct q (rotTransposeAct q t) = t`. -/
@[simp, grind =] theorem rotAct_rotTransposeAct_of_normSq_eq_one {q : ℍ[ℝ]}
    (hq : Quaternion.normSq q = 1) (t : EuclideanSpace ℝ (Fin 3)) :
    rotAct q (rotTransposeAct q t) = t := by
  rw [rotAct_rotTransposeAct, hq, one_pow, one_smul]

end CrossAndRotation

section VectorSpaceAndMul

/-- Construct an augmented quaternion `[p₀, p, t]` from scalar `p₀`, imaginary vector `p`, and
translation vector `t`. -/
noncomputable def ofParts (p₀ : ℝ) (p t : EuclideanSpace ℝ (Fin 3)) : AugmentedQuaternion :=
  ⟨Quaternion.mkVec p₀ p, t⟩

/-- Explicit definition of `AugmentedQuaternion.ofParts`. -/
theorem ofParts_def (p₀ : ℝ) (p t : EuclideanSpace ℝ (Fin 3)) :
    ofParts p₀ p t = ⟨Quaternion.mkVec p₀ p, t⟩ := rfl

@[simp, grind =] theorem ofParts_quat (p₀ : ℝ) (p t : EuclideanSpace ℝ (Fin 3)) :
    (ofParts p₀ p t).quat = Quaternion.mkVec p₀ p := rfl

@[simp, grind =] theorem ofParts_trans (p₀ : ℝ) (p t : EuclideanSpace ℝ (Fin 3)) :
    (ofParts p₀ p t).trans = t := rfl

/-- Zero element `0_A = [0, 0]` of `AugmentedQuaternion`. -/
instance : Zero AugmentedQuaternion := ⟨⟨0, 0⟩⟩
/-- Identity element `e = [1, 0]` of `AugmentedQuaternion`. -/
instance : One AugmentedQuaternion := ⟨⟨1, 0⟩⟩
/-- Componentwise addition on `AugmentedQuaternion`. -/
instance : Add AugmentedQuaternion := ⟨fun x y ↦ ⟨x.quat + y.quat, x.trans + y.trans⟩⟩
/-- Componentwise negation on `AugmentedQuaternion`. -/
instance : Neg AugmentedQuaternion := ⟨fun x ↦ ⟨-x.quat, -x.trans⟩⟩
/-- Componentwise subtraction on `AugmentedQuaternion`. -/
instance : Sub AugmentedQuaternion := ⟨fun x y ↦ ⟨x.quat - y.quat, x.trans - y.trans⟩⟩
/-- Componentwise real scalar multiplication on `AugmentedQuaternion`. -/
instance : SMul ℝ AugmentedQuaternion := ⟨fun c x ↦ ⟨c • x.quat, c • x.trans⟩⟩

/-- Multiplication `x ∘ y = [p * q, u + R(q)ᵀ t]` on `AugmentedQuaternion`. -/
noncomputable instance : Mul AugmentedQuaternion :=
  ⟨fun x y ↦ ⟨x.quat * y.quat, y.trans + rotTransposeAct y.quat x.trans⟩⟩

/-- Explicit formula for `0 : AugmentedQuaternion`. -/
theorem zero_def : (0 : AugmentedQuaternion) = ⟨0, 0⟩ := rfl
/-- Explicit formula for `1 : AugmentedQuaternion`. -/
theorem one_def : (1 : AugmentedQuaternion) = ⟨1, 0⟩ := rfl
/-- Explicit formula for `x + y` on `AugmentedQuaternion`. -/
theorem add_def (x y : AugmentedQuaternion) : x + y = ⟨x.quat + y.quat, x.trans + y.trans⟩ := rfl
/-- Explicit formula for `-x` on `AugmentedQuaternion`. -/
theorem neg_def (x : AugmentedQuaternion) : -x = ⟨-x.quat, -x.trans⟩ := rfl
/-- Explicit formula for `x - y` on `AugmentedQuaternion`. -/
theorem sub_def (x y : AugmentedQuaternion) : x - y = ⟨x.quat - y.quat, x.trans - y.trans⟩ := rfl
/-- Explicit formula for `c • x` on `AugmentedQuaternion`. -/
theorem smul_def (c : ℝ) (x : AugmentedQuaternion) : c • x = ⟨c • x.quat, c • x.trans⟩ := rfl
/-- Explicit formula for `x * y` on `AugmentedQuaternion`. -/
theorem mul_def (x y : AugmentedQuaternion) :
    x * y = ⟨x.quat * y.quat, y.trans + rotTransposeAct y.quat x.trans⟩ := rfl

@[simp, grind =] theorem zero_quat : (0 : AugmentedQuaternion).quat = 0 := rfl
@[simp, grind =] theorem zero_trans : (0 : AugmentedQuaternion).trans = 0 := rfl
@[simp, grind =] theorem one_quat : (1 : AugmentedQuaternion).quat = 1 := rfl
@[simp, grind =] theorem one_trans : (1 : AugmentedQuaternion).trans = 0 := rfl
@[simp, grind =] theorem add_quat (x y : AugmentedQuaternion) :
    (x + y).quat = x.quat + y.quat := rfl
@[simp, grind =] theorem add_trans (x y : AugmentedQuaternion) :
    (x + y).trans = x.trans + y.trans := rfl
@[simp, grind =] theorem neg_quat (x : AugmentedQuaternion) : (-x).quat = -x.quat := rfl
@[simp, grind =] theorem neg_trans (x : AugmentedQuaternion) : (-x).trans = -x.trans := rfl
@[simp, grind =] theorem sub_quat (x y : AugmentedQuaternion) :
    (x - y).quat = x.quat - y.quat := rfl
@[simp, grind =] theorem sub_trans (x y : AugmentedQuaternion) :
    (x - y).trans = x.trans - y.trans := rfl
@[simp, grind =] theorem smul_quat (c : ℝ) (x : AugmentedQuaternion) :
    (c • x).quat = c • x.quat := rfl
@[simp, grind =] theorem smul_trans (c : ℝ) (x : AugmentedQuaternion) :
    (c • x).trans = c • x.trans := rfl
@[simp, grind =] theorem mul_quat (x y : AugmentedQuaternion) :
    (x * y).quat = x.quat * y.quat := rfl
@[simp, grind =] theorem mul_trans (x y : AugmentedQuaternion) :
    (x * y).trans = y.trans + rotTransposeAct y.quat x.trans := rfl

/-- Additive commutative group structure on `AugmentedQuaternion`. -/
instance : AddCommGroup AugmentedQuaternion where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `AugmentedQuaternion`. -/
instance : Module ℝ AugmentedQuaternion where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [smul_add]
  add_smul a b x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

/-- Explicit `ℝ`-linear coordinate isomorphism `AugmentedQuaternion ≃ₗ[ℝ] (Fin 7 → ℝ)`. -/
noncomputable def linearEquivFinSeven : AugmentedQuaternion ≃ₗ[ℝ] (Fin 7 → ℝ) where
  toFun x :=
    ![x.quat.re, x.quat.imI, x.quat.imJ, x.quat.imK, x.trans 0, x.trans 1, x.trans 2]
  invFun v :=
    ⟨⟨v 0, v 1, v 2, v 3⟩, WithLp.toLp 2 ![v 4, v 5, v 6]⟩
  left_inv x := by
    ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rename_i i; fin_cases i <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- `AugmentedQuaternion` has real vector-space dimension `7`. -/
theorem finrank_eq_seven : Module.finrank ℝ AugmentedQuaternion = 7 := by
  rw [linearEquivFinSeven.finrank_eq, Module.finrank_fin_fun]

/-- Left distributivity fails on `AugmentedQuaternion` because `R(q)` is quadratic in `q`. -/
theorem not_left_distrib :
    ¬ ∀ x y z : AugmentedQuaternion, x * (y + z) = x * y + x * z := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let x : AugmentedQuaternion := ⟨1, e₀⟩
  let y : AugmentedQuaternion := ⟨1, 0⟩
  have hxy := congrArg (fun a ↦ (a.trans : EuclideanSpace ℝ (Fin 3)) 0) (h x y y)
  have h2 : (y + y).quat = ((2 : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [y]
    norm_num
  have h1 : y.quat = 1 := rfl
  have hrot2 : rotTransposeAct (y + y).quat e₀ = (4 : ℝ) • e₀ := by
    rw [h2, ← Quaternion.star_coe, rotTransposeAct_star, rotAct_coe]
    norm_num
  have hrot1 : rotTransposeAct y.quat e₀ = e₀ := by rw [h1, rotTransposeAct_one]
  simp only [mul_trans, add_trans, x] at hxy
  rw [hrot2, hrot1] at hxy
  have he0 : e₀ 0 = 1 := rfl
  have hy0 : y.trans 0 = 0 := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, hy0] at hxy
  norm_num at hxy

end VectorSpaceAndMul

section WeightedNorm

/-- Weighted real inner product `(p₁ · p₂) + σ ⟪t₁, t₂⟫` on `AugmentedQuaternion` for `σ : ℝ`. -/
noncomputable def weightedInner (σ : ℝ) (x y : AugmentedQuaternion) : ℝ :=
  (x.quat.re * y.quat.re + x.quat.imI * y.quat.imI +
    x.quat.imJ * y.quat.imJ + x.quat.imK * y.quat.imK) + σ * ⟪x.trans, y.trans⟫

/-- Explicit definition of `AugmentedQuaternion.weightedInner`. -/
theorem weightedInner_def (σ : ℝ) (x y : AugmentedQuaternion) :
    weightedInner σ x y =
      (x.quat.re * y.quat.re + x.quat.imI * y.quat.imI +
        x.quat.imJ * y.quat.imJ + x.quat.imK * y.quat.imK) + σ * ⟪x.trans, y.trans⟫ := rfl

/-- Weighted norm `|x|_σ = √(|p|² + σ ‖t‖²)` of an augmented quaternion for `σ : ℝ`. -/
noncomputable def weightedNorm (σ : ℝ) (x : AugmentedQuaternion) : ℝ :=
  Real.sqrt (Quaternion.normSq x.quat + σ * ‖x.trans‖ ^ 2)

/-- Explicit definition of `AugmentedQuaternion.weightedNorm`. -/
theorem weightedNorm_def (σ : ℝ) (x : AugmentedQuaternion) :
    weightedNorm σ x = Real.sqrt (Quaternion.normSq x.quat + σ * ‖x.trans‖ ^ 2) := rfl

@[simp, grind =] theorem weightedInner_self (σ : ℝ) (x : AugmentedQuaternion) :
    weightedInner σ x x = Quaternion.normSq x.quat + σ * ‖x.trans‖ ^ 2 := by
  rw [weightedInner_def, Quaternion.normSq_def', ← real_inner_self_eq_norm_sq]
  ring

/-- Symmetry of the weighted inner product `weightedInner σ`. -/
theorem weightedInner_symm (σ : ℝ) (x y : AugmentedQuaternion) :
    weightedInner σ x y = weightedInner σ y x := by
  rw [weightedInner_def, weightedInner_def, real_inner_comm x.trans y.trans]
  ring

/-- Left additivity of the weighted inner product `weightedInner σ`. -/
theorem weightedInner_add_left (σ : ℝ) (x y z : AugmentedQuaternion) :
    weightedInner σ (x + y) z = weightedInner σ x z + weightedInner σ y z := by
  simp only [weightedInner_def, add_quat, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, add_trans, inner_add_left]
  ring

/-- Left homogeneity of the weighted inner product `weightedInner σ`. -/
theorem weightedInner_smul_left (σ c : ℝ) (x y : AugmentedQuaternion) :
    weightedInner σ (c • x) y = c * weightedInner σ x y := by
  simp only [weightedInner_def, smul_quat, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_trans, real_inner_smul_left,
    smul_eq_mul]
  ring

private theorem weightedInner_add_right (σ : ℝ) (x y z : AugmentedQuaternion) :
    weightedInner σ x (y + z) = weightedInner σ x y + weightedInner σ x z := by
  rw [weightedInner_symm, weightedInner_add_left, weightedInner_symm σ y x,
    weightedInner_symm σ z x]

private theorem weightedInner_smul_right (σ c : ℝ) (x y : AugmentedQuaternion) :
    weightedInner σ x (c • y) = c * weightedInner σ x y := by
  rw [weightedInner_symm, weightedInner_smul_left, weightedInner_symm]

/-- Nonnegativity of `weightedInner σ x x` for `σ ≥ 0`. -/
theorem weightedInner_self_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (x : AugmentedQuaternion) :
    0 ≤ weightedInner σ x x := by
  have hqnn : 0 ≤ Quaternion.normSq x.quat := Quaternion.normSq_nonneg
  rw [weightedInner_self]
  exact add_nonneg hqnn (mul_nonneg hσ (sq_nonneg _))

/-- Cauchy–Schwarz inequality for `weightedInner σ` when `0 ≤ σ`. -/
theorem weightedInner_sq_le {σ : ℝ} (hσ : 0 ≤ σ) (x y : AugmentedQuaternion) :
    weightedInner σ x y ^ 2 ≤ weightedInner σ x x * weightedInner σ y y := by
  have hquad : ∀ t : ℝ, 0 ≤ weightedInner σ (t • x + y) (t • x + y) :=
    fun t ↦ weightedInner_self_nonneg hσ _
  have hexp : ∀ t : ℝ,
      weightedInner σ (t • x + y) (t • x + y) =
        weightedInner σ x x * (t * t) + 2 * weightedInner σ x y * t + weightedInner σ y y := by
    intro t
    rw [weightedInner_add_left, weightedInner_add_right, weightedInner_add_right,
      weightedInner_smul_left, weightedInner_smul_right, weightedInner_smul_left,
      weightedInner_smul_right, weightedInner_symm σ y x]
    ring
  have hdisc := discrim_le_zero (fun t ↦ by rw [← hexp t]; exact hquad t)
  rw [discrim] at hdisc
  linarith

@[simp, grind =] theorem weightedNorm_sq {σ : ℝ} (hσ : 0 ≤ σ) (x : AugmentedQuaternion) :
    weightedNorm σ x ^ 2 = Quaternion.normSq x.quat + σ * ‖x.trans‖ ^ 2 := by
  have hqnn : 0 ≤ Quaternion.normSq x.quat := Quaternion.normSq_nonneg
  exact Real.sq_sqrt (add_nonneg hqnn (mul_nonneg hσ (sq_nonneg _)))

/-- Nonnegativity of `weightedNorm σ x`. -/
theorem weightedNorm_nonneg (σ : ℝ) (x : AugmentedQuaternion) : 0 ≤ weightedNorm σ x :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem weightedNorm_zero (σ : ℝ) : weightedNorm σ 0 = 0 := by
  simp [weightedNorm_def]

/-- Positive-definiteness of `weightedNorm σ` for `σ > 0`. -/
theorem weightedNorm_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) (x : AugmentedQuaternion) :
    weightedNorm σ x = 0 ↔ x = 0 := by
  have hqnn : 0 ≤ Quaternion.normSq x.quat := Quaternion.normSq_nonneg
  rw [weightedNorm_def, Real.sqrt_eq_zero (add_nonneg hqnn (mul_nonneg hσ.le (sq_nonneg _)))]
  constructor
  · intro h
    have hq0 : Quaternion.normSq x.quat = 0 := by
      nlinarith [mul_nonneg hσ.le (sq_nonneg ‖x.trans‖)]
    have ht0 : σ * ‖x.trans‖ ^ 2 = 0 := by linarith
    have hq : x.quat = 0 := Quaternion.normSq_eq_zero.mp hq0
    have ht : x.trans = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht0).resolve_left hσ.ne'))
    exact AugmentedQuaternion.ext hq ht
  · rintro rfl; simp

/-- Positive homogeneity `|c • x|_σ = |c| * |x|_σ`. -/
theorem weightedNorm_smul (σ c : ℝ) (x : AugmentedQuaternion) :
    weightedNorm σ (c • x) = |c| * weightedNorm σ x := by
  rw [weightedNorm_def, smul_quat, smul_trans, Quaternion.normSq_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hmul :
      c ^ 2 * Quaternion.normSq x.quat + σ * (c ^ 2 * ‖x.trans‖ ^ 2) =
        c ^ 2 * (Quaternion.normSq x.quat + σ * ‖x.trans‖ ^ 2) := by ring
  rw [hmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, weightedNorm_def]

/-- Triangle inequality `|x + y|_σ ≤ |x|_σ + |y|_σ` for `0 ≤ σ`. -/
theorem weightedNorm_add_le {σ : ℝ} (hσ : 0 ≤ σ) (x y : AugmentedQuaternion) :
    weightedNorm σ (x + y) ≤ weightedNorm σ x + weightedNorm σ y := by
  rw [← sq_le_sq₀ (weightedNorm_nonneg σ _) (add_nonneg (weightedNorm_nonneg σ _)
    (weightedNorm_nonneg σ _))]
  have hcs : weightedInner σ x y ≤ weightedNorm σ x * weightedNorm σ y := by
    rw [weightedNorm_def, weightedNorm_def, ← weightedInner_self σ x, ← weightedInner_self σ y,
      ← Real.sqrt_mul (weightedInner_self_nonneg hσ x)]
    exact Real.le_sqrt_of_sq_le (weightedInner_sq_le hσ x y)
  have hadd : weightedInner σ (x + y) (x + y) =
      weightedInner σ x x + 2 * weightedInner σ x y + weightedInner σ y y := by
    rw [weightedInner_add_left, weightedInner_add_right, weightedInner_add_right,
      weightedInner_symm σ y x]
    ring
  rw [weightedNorm_sq hσ, ← weightedInner_self, hadd, weightedInner_self, weightedInner_self,
    ← weightedNorm_sq hσ, ← weightedNorm_sq hσ]
  nlinarith

/-- Weighted Euclidean norm `‖x‖_σ = √(∑ i, |xᵢ|_σ²)` on `n`-tuples of augmented quaternions. -/
noncomputable def vecWeightedNorm (σ : ℝ) {n : ℕ} (vx : Fin n → AugmentedQuaternion) : ℝ :=
  Real.sqrt (∑ i : Fin n, weightedNorm σ (vx i) ^ 2)

/-- Explicit definition of `AugmentedQuaternion.vecWeightedNorm`. -/
theorem vecWeightedNorm_def (σ : ℝ) {n : ℕ} (vx : Fin n → AugmentedQuaternion) :
    vecWeightedNorm σ vx = Real.sqrt (∑ i : Fin n, weightedNorm σ (vx i) ^ 2) := rfl

@[simp, grind =] theorem vecWeightedNorm_sq (σ : ℝ) {n : ℕ} (vx : Fin n → AugmentedQuaternion) :
    vecWeightedNorm σ vx ^ 2 = ∑ i : Fin n, weightedNorm σ (vx i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `vecWeightedNorm σ vx`. -/
theorem vecWeightedNorm_nonneg (σ : ℝ) {n : ℕ} (vx : Fin n → AugmentedQuaternion) :
    0 ≤ vecWeightedNorm σ vx :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem vecWeightedNorm_zero (σ : ℝ) (n : ℕ) :
    vecWeightedNorm σ (0 : Fin n → AugmentedQuaternion) = 0 := by
  simp [vecWeightedNorm_def]

/-- Positive-definiteness of `vecWeightedNorm σ` for `σ > 0`. -/
theorem vecWeightedNorm_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {n : ℕ}
    (vx : Fin n → AugmentedQuaternion) :
    vecWeightedNorm σ vx = 0 ↔ vx = 0 := by
  rw [vecWeightedNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, weightedNorm_eq_zero_iff hσ,
    funext_iff, Pi.zero_apply]

/-- Positive homogeneity `‖c • x‖_σ = |c| * ‖x‖_σ` on `Fin n → AugmentedQuaternion`. -/
theorem vecWeightedNorm_smul (σ c : ℝ) {n : ℕ} (vx : Fin n → AugmentedQuaternion) :
    vecWeightedNorm σ (c • vx) = |c| * vecWeightedNorm σ vx := by
  rw [vecWeightedNorm_def]
  have hsum :
      (∑ i : Fin n, weightedNorm σ ((c • vx) i) ^ 2) =
        c ^ 2 * ∑ i : Fin n, weightedNorm σ (vx i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, weightedNorm_smul, mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, vecWeightedNorm_def]

/-- Triangle inequality `‖x + y‖_σ ≤ ‖x‖_σ + ‖y‖_σ` on `Fin n → AugmentedQuaternion`. -/
theorem vecWeightedNorm_add_le {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ}
    (vx vy : Fin n → AugmentedQuaternion) :
    vecWeightedNorm σ (vx + vy) ≤ vecWeightedNorm σ vx + vecWeightedNorm σ vy := by
  rw [← sq_le_sq₀ (vecWeightedNorm_nonneg σ _) (add_nonneg (vecWeightedNorm_nonneg σ _)
    (vecWeightedNorm_nonneg σ _))]
  have hcs :
      (∑ i : Fin n, weightedNorm σ (vx i) * weightedNorm σ (vy i)) ≤
        vecWeightedNorm σ vx * vecWeightedNorm σ vy := by
    rw [vecWeightedNorm_def, vecWeightedNorm_def,
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    simpa [sq] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ weightedNorm σ (vx i)) (fun i ↦ weightedNorm σ (vy i)))
  have hpt :
      (∑ i : Fin n, weightedNorm σ ((vx + vy) i) ^ 2) ≤
        ∑ i : Fin n, (weightedNorm σ (vx i) + weightedNorm σ (vy i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.add_apply]
    exact sq_le_sq₀ (weightedNorm_nonneg σ _)
      (add_nonneg (weightedNorm_nonneg σ _) (weightedNorm_nonneg σ _)) |>.mpr
      (weightedNorm_add_le hσ (vx i) (vy i))
  have hexp :
      (∑ i : Fin n, (weightedNorm σ (vx i) + weightedNorm σ (vy i)) ^ 2) =
        vecWeightedNorm σ vx ^ 2 +
          2 * (∑ i : Fin n, weightedNorm σ (vx i) * weightedNorm σ (vy i)) +
          vecWeightedNorm σ vy ^ 2 := by
    rw [vecWeightedNorm_sq, vecWeightedNorm_sq, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [vecWeightedNorm_sq]
  linarith

end WeightedNorm

section EuclideanNormInstance

/-- Standard Euclidean inner-product core on `AugmentedQuaternion` (`σ = 1`). -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core ℝ AugmentedQuaternion where
  inner x y := weightedInner 1 x y
  conj_inner_symm x y := by simpa using weightedInner_symm 1 y x
  re_inner_nonneg x := by simpa using weightedInner_self_nonneg zero_le_one x
  add_left x y z := weightedInner_add_left 1 x y z
  smul_left x y r := weightedInner_smul_left 1 r x y
  definite x h := by
    have h0 : weightedInner 1 x x = 0 := h
    rw [weightedInner_self] at h0
    exact (weightedNorm_eq_zero_iff zero_lt_one x).mp
      (by rw [weightedNorm_def, h0, Real.sqrt_zero])

/-- Standard Euclidean normed additive group structure (`σ = 1`) on `AugmentedQuaternion`. -/
noncomputable instance : NormedAddCommGroup AugmentedQuaternion :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Standard Euclidean real inner-product space structure (`σ = 1`) on `AugmentedQuaternion`. -/
noncomputable instance : InnerProductSpace ℝ AugmentedQuaternion :=
  InnerProductSpace.ofCore innerCore.toCore

/-- The canonical norm on `AugmentedQuaternion` equals `weightedNorm 1`. -/
theorem norm_eq_weightedNorm_one (x : AugmentedQuaternion) :
    ‖x‖ = weightedNorm 1 x := by
  rw [← sq_eq_sq₀ (norm_nonneg x) (weightedNorm_nonneg 1 x),
    ← real_inner_self_eq_norm_sq, weightedNorm_sq zero_le_one]
  exact weightedInner_self 1 x

/-- Squared norm formula `‖x‖ ^ 2 = normSq x.quat + ‖x.trans‖ ^ 2` on `AugmentedQuaternion`. -/
@[simp, grind =] theorem norm_sq_eq (x : AugmentedQuaternion) :
    ‖x‖ ^ 2 = Quaternion.normSq x.quat + ‖x.trans‖ ^ 2 := by
  rw [norm_eq_weightedNorm_one, weightedNorm_sq zero_le_one, one_mul]

/-- Explicit inner-product formula `⟪x, y⟫ = weightedInner 1 x y` on `AugmentedQuaternion`. -/
theorem inner_eq_weightedInner_one (x y : AugmentedQuaternion) :
    ⟪x, y⟫ = weightedInner 1 x y := rfl

end EuclideanNormInstance

end AugmentedQuaternion

namespace AugmentedUnitQuaternion

/-- Coercion from an augmented unit quaternion `x ∈ 𝔸𝕌` to an augmented quaternion `x ∈ 𝔸`. -/
@[coe]
def toAQ (x : AugmentedUnitQuaternion) : AugmentedQuaternion :=
  ⟨x.quat, x.trans⟩

/-- Coercion instance from `AugmentedUnitQuaternion` to `AugmentedQuaternion`. -/
instance : CoeHead AugmentedUnitQuaternion AugmentedQuaternion := ⟨toAQ⟩

/-- Explicit expansion `(x : AugmentedQuaternion) = ⟨x.quat, x.trans⟩`. -/
theorem toAQ_def (x : AugmentedUnitQuaternion) :
    (x : AugmentedQuaternion) = ⟨x.quat, x.trans⟩ := rfl

@[simp, grind =] theorem toAQ_quat (x : AugmentedUnitQuaternion) :
    (x : AugmentedQuaternion).quat = x.quat := rfl

@[simp, grind =] theorem toAQ_trans (x : AugmentedUnitQuaternion) :
    (x : AugmentedQuaternion).trans = x.trans := rfl

@[simp, grind =] theorem normSq_quat (x : AugmentedUnitQuaternion) :
    Quaternion.normSq x.quat = 1 := x.normSq_eq

/-- Injectivity of the coercion `AugmentedUnitQuaternion → AugmentedQuaternion`. -/
theorem toAQ_injective : Function.Injective toAQ := fun _ _ h ↦
  AugmentedUnitQuaternion.ext (congrArg AugmentedQuaternion.quat h)
    (congrArg AugmentedQuaternion.trans h)

@[simp] theorem toAQ_inj {x y : AugmentedUnitQuaternion} :
    (x : AugmentedQuaternion) = (y : AugmentedQuaternion) ↔ x = y :=
  toAQ_injective.eq_iff

end AugmentedUnitQuaternion

/-- The six-dimensional real subspace `𝔸𝕍` of augmented vector quaternions `[0, r, t]`,
consisting of augmented quaternions whose quaternion scalar part vanishes. -/
def AugmentedVectorQuaternion : Submodule ℝ AugmentedQuaternion where
  carrier := { x | x.quat.re = 0 }
  add_mem' {a b} ha hb := by
    have ha' : a.quat.re = 0 := ha
    have hb' : b.quat.re = 0 := hb
    exact show (a + b).quat.re = 0 by rw [AugmentedQuaternion.add_quat, QuaternionAlgebra.re_add,
      ha', hb', add_zero]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    have hx' : x.quat.re = 0 := hx
    exact show (c • x).quat.re = 0 by rw [AugmentedQuaternion.smul_quat, QuaternionAlgebra.re_smul,
      hx', smul_zero]

namespace AugmentedVectorQuaternion

@[simp, grind =] theorem mem_iff {x : AugmentedQuaternion} :
    x ∈ AugmentedVectorQuaternion ↔ x.quat.re = 0 := Iff.rfl

/-- Construct an element `[0, r, t] ∈ 𝔸𝕍` from two 3D Euclidean vectors `r` and `t`. -/
noncomputable def mk (r t : EuclideanSpace ℝ (Fin 3)) : AugmentedVectorQuaternion :=
  ⟨AugmentedQuaternion.ofParts 0 r t, by
    change (AugmentedQuaternion.ofParts 0 r t).quat.re = 0
    simp⟩

@[simp, grind =] theorem coe_mk (r t : EuclideanSpace ℝ (Fin 3)) :
    ((mk r t : AugmentedVectorQuaternion) : AugmentedQuaternion) =
      AugmentedQuaternion.ofParts 0 r t := rfl

/-- Explicit `ℝ`-linear coordinate isomorphism `AugmentedVectorQuaternion ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
noncomputable def linearEquivFinSix : AugmentedVectorQuaternion ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := ![x.1.quat.imI, x.1.quat.imJ, x.1.quat.imK, x.1.trans 0, x.1.trans 1, x.1.trans 2]
  invFun v := ⟨⟨⟨0, v 0, v 1, v 2⟩, WithLp.toLp 2 ![v 3, v 4, v 5]⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    ext
    · exact x.2.symm
    · rfl
    · rfl
    · rfl
    · rename_i i; fin_cases i <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- `AugmentedVectorQuaternion` has real vector-space dimension `6`. -/
theorem finrank_eq_six : Module.finrank ℝ AugmentedVectorQuaternion = 6 := by
  rw [linearEquivFinSix.finrank_eq, Module.finrank_fin_fun]

end AugmentedVectorQuaternion

end Papers.arxiv_2301_03174
