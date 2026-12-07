module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costanza Conti, Sergio López-Ureña,
   Dionisio F. Yáñez, "Weighted least squares subdivision schemes for noisy data on triangular
   meshes", arXiv:2507.18976, https://arxiv.org/abs/2507.18976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Weighted Least Squares Degree-1 Polynomial Fitting

This module formalizes Section 3.1 (degree-$1$ bivariate weighted least squares polynomial
approximation and its closed-form subdivision weights) together with the negative-weight stencil
configuration of Figure `fig:negative_weights` from Conti, López-Ureña, and Yáñez,
*Weighted least squares subdivision schemes for noisy data on triangular meshes*
(`arXiv:2507.18976`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_18976.R2`, `mkR2`, `affinePolyEval`, `det2Pts`, `det3Pts`:
  planar Euclidean coordinates, degree-$1$ bivariate polynomial evaluation, and $2 \times 2$ /
  $3 \times 3$ vertex determinants together with collinearity and affine-independence criteria.
* `Papers.arxiv_2507_18976.wlsObjective`, `normalMatrix`, `normalRhs`,
  `isMinimizer_wlsObjective_iff_normalEq`: the weighted least squares minimization problem and its
  equivalence with the $3 \times 3$ normal equations.
* `Papers.arxiv_2507_18976.muCoeff`, `wlsDenom`, `wlsAlpha`, `wlsEval`:
  determinant coefficients $\mu_j$, normalized weights $\alpha_i$, and shifted evaluation formula.
* `Papers.arxiv_2507_18976.det_normalMatrix_eq_wlsDenom`, `muCoeff_eq_sum_lt_det`,
  `muCoeff_eq_half_sum`, `det_normalMatrix_eq_sum_triples`, `det_normalMatrix_eq_sum_lt_lt`,
  `det_normalMatrix_pos_of_noncollinear`: Cauchy–Binet-type multilinearity expansions and
  positivity of the normal matrix determinant whenever weights are positive and three points are
  non-collinear.
* `Papers.arxiv_2507_18976.wlsEval_eq_cramer`, `wlsEval_eq_affinePoly_of_isMinimizer`,
  `existsUnique_isMinimizer_wlsObjective`, `sum_wlsAlpha_eq_one`, `wlsEval_affine_reproduction`:
  uniqueness of the minimizer, equivalence with Cramer's rule, partition of unity, and linear
  polynomial reproduction.
* `Papers.arxiv_2507_18976.muCoeff_eq_of_firstMoment_zero`,
  `wlsAlpha_eq_div_sum_of_firstMoment_zero`, `wlsAlpha_homog_scale`, `negative_weights_witness`:
  balanced first-moment simplification, $0$-homogeneity under uniform scaling, and the $7$-point
  stencil exhibiting a negative weight $-16 / 1025$.

## Source correspondence

* Section 3.1: `wlsObjective`, `normalMatrix`, `normalRhs`,
  `isMinimizer_wlsObjective_iff_normalEq`.
* Equation `\eqref{eq:mu}`: `muCoeff`, `wlsDenom`, `det_normalMatrix_eq_wlsDenom`.
* Equation `\eqref{eq:pre_rule}`: `wlsAlpha`, `wlsEval`, `wlsEval_eq_cramer`,
  `wlsEval_eq_affinePoly_of_isMinimizer`, `existsUnique_isMinimizer_wlsObjective`,
  `sum_wlsAlpha_eq_one`, `wlsEval_affine_reproduction`.
* Equation `\eqref{eq:mu_final}`: `muCoeff_eq_sum_lt_det`, `muCoeff_eq_half_sum`.
* Remark `\label{rmk_well_defined}` (i): `det_normalMatrix_eq_sum_triples`,
  `det_normalMatrix_eq_sum_lt_lt`, `det_normalMatrix_pos_of_noncollinear`.
* Remark `\label{rmk_well_defined}` (ii) and `\eqref{rulespecific}`:
  `muCoeff_eq_of_firstMoment_zero`, `wlsAlpha_eq_div_sum_of_firstMoment_zero`.
* Scaling homogeneity: `wlsAlpha_homog_scale`.
* Figure `\label{fig:negative_weights}`: `negative_weights_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_18976

open scoped BigOperators Matrix

/-! ### Planar points, affine polynomials, and vertex determinants -/

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `R2` from Cartesian coordinates `(x, y)`. -/
def mkR2 (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `mkR2`. -/
theorem mkR2_def (x y : ℝ) : mkR2 x y = WithLp.toLp 2 ![x, y] := rfl

/-- First coordinate of `mkR2 x y`. -/
@[simp, grind =]
theorem mkR2_apply_zero (x y : ℝ) : mkR2 x y 0 = x := rfl

/-- Second coordinate of `mkR2 x y`. -/
@[simp, grind =]
theorem mkR2_apply_one (x y : ℝ) : mkR2 x y 1 = y := rfl

/-- Addition of `mkR2` points acts coordinatewise. -/
@[simp, grind =]
theorem mkR2_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkR2 x₁ y₁ + mkR2 x₂ y₂ = mkR2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> simp

/-- Subtraction of `mkR2` points acts coordinatewise. -/
@[simp, grind =]
theorem mkR2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkR2 x₁ y₁ - mkR2 x₂ y₂ = mkR2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp

/-- Scalar multiplication of `mkR2` acts coordinatewise. -/
@[simp, grind =]
theorem mkR2_smul (c x y : ℝ) : c • mkR2 x y = mkR2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp

/-- Evaluate the degree-1 bivariate polynomial `a 0 + a 1 * x + a 2 * y` at `v`. -/
def affinePolyEval (a : Fin 3 → ℝ) (v : R2) : ℝ :=
  a 0 + a 1 * v 0 + a 2 * v 1

/-- Definitional unfolding of `affinePolyEval`. -/
theorem affinePolyEval_def (a : Fin 3 → ℝ) (v : R2) :
    affinePolyEval a v = a 0 + a 1 * v 0 + a 2 * v 1 := rfl

/-- Evaluation of an affine polynomial on `mkR2 x y`. -/
@[simp, grind =]
theorem affinePolyEval_mkR2 (a : Fin 3 → ℝ) (x y : ℝ) :
    affinePolyEval a (mkR2 x y) = a 0 + a 1 * x + a 2 * y := by
  simp [affinePolyEval_def]

/-- Evaluation of an affine polynomial at the origin equals its constant coefficient. -/
@[simp, grind =]
theorem affinePolyEval_zero (a : Fin 3 → ℝ) :
    affinePolyEval a 0 = a 0 := by
  simp [affinePolyEval_def]

/-- Evaluation of an affine polynomial is linear in the coefficient vector. -/
theorem affinePolyEval_add (a b : Fin 3 → ℝ) (v : R2) :
    affinePolyEval (a + b) v = affinePolyEval a v + affinePolyEval b v := by
  simp [affinePolyEval_def]
  ring

/-- Scalar multiplication of coefficient vectors scales `affinePolyEval`. -/
theorem affinePolyEval_smul (t : ℝ) (a : Fin 3 → ℝ) (v : R2) :
    affinePolyEval (t • a) v = t * affinePolyEval a v := by
  simp [affinePolyEval_def]
  ring

/-- Shift a degree-1 polynomial coefficient vector by translating coordinates by `c`. -/
private def shiftCoeffs (a : Fin 3 → ℝ) (c : R2) : Fin 3 → ℝ :=
  ![affinePolyEval a c, a 1, a 2]

private lemma affinePolyEval_shiftCoeffs (a : Fin 3 → ℝ) (c v : R2) :
    affinePolyEval (shiftCoeffs a c) (v - c) = affinePolyEval a v := by
  simp only [shiftCoeffs, affinePolyEval_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, PiLp.sub_apply]
  ring

/-- The $2 \times 2$ determinant $\det [u, v] = u_0 v_1 - u_1 v_0$ of two planar points. -/
def det2Pts (u v : R2) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `det2Pts`. -/
theorem det2Pts_def (u v : R2) :
    det2Pts u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- Evaluation of `det2Pts` on `mkR2` coordinates. -/
@[simp, grind =]
theorem det2Pts_mkR2 (x₁ y₁ x₂ y₂ : ℝ) :
    det2Pts (mkR2 x₁ y₁) (mkR2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by
  simp [det2Pts_def]

/-- `det2Pts` vanishes when its two arguments agree. -/
@[simp, grind =]
theorem det2Pts_self (u : R2) : det2Pts u u = 0 := by
  simp [det2Pts_def]
  ring

/-- `det2Pts` is antisymmetric under swapping its two arguments. -/
theorem det2Pts_swap (u v : R2) : det2Pts u v = -det2Pts v u := by
  simp [det2Pts_def]
  ring

/-- Scaling both arguments of `det2Pts` by `h` scales the determinant by `h ^ 2`. -/
theorem det2Pts_smul_smul (h : ℝ) (u v : R2) :
    det2Pts (h • u) (h • v) = h ^ 2 * det2Pts u v := by
  simp [det2Pts_def]
  ring

/-- The $3 \times 3$ determinant with first row `(1, 1, 1)` and columns from `u, v, w : R2`. -/
def det3Pts (u v w : R2) : ℝ :=
  Matrix.det (Matrix.of ![![1, 1, 1], ![u 0, v 0, w 0], ![u 1, v 1, w 1]])

/-- Definitional unfolding of `det3Pts`. -/
theorem det3Pts_def (u v w : R2) :
    det3Pts u v w = Matrix.det (Matrix.of ![![1, 1, 1], ![u 0, v 0, w 0], ![u 1, v 1, w 1]]) :=
  rfl

/-- Explicit polynomial expansion of `det3Pts u v w` in terms of `det2Pts (v - u) (w - u)`. -/
theorem det3Pts_eq (u v w : R2) :
    det3Pts u v w = (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) := by
  rw [det3Pts_def, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

/-- Relation between `det2Pts` of translated vectors and `det3Pts`. -/
@[simp, grind =]
theorem det2Pts_sub_eq (c u v : R2) :
    det2Pts (u - c) (v - c) = det3Pts c u v := by
  rw [det2Pts_def, det3Pts_eq]
  simp

/-- Translation invariance of `det3Pts`: subtracting `c` from all three points preserves
`det3Pts`. -/
@[simp, grind =]
theorem det3Pts_sub_eq (c u v w : R2) :
    det3Pts (u - c) (v - c) (w - c) = det3Pts u v w := by
  simp only [det3Pts_eq, PiLp.sub_apply]
  ring

/-- `det3Pts` vanishes when its second and third arguments coincide. -/
@[simp, grind =]
theorem det3Pts_self_right (u v : R2) : det3Pts u v v = 0 := by
  simp [det3Pts_eq]
  ring

/-- `det3Pts` vanishes when its first and second arguments coincide. -/
@[simp, grind =]
theorem det3Pts_self_left (u w : R2) : det3Pts u u w = 0 := by
  simp [det3Pts_eq]

/-- `det3Pts` vanishes when its first and third arguments coincide. -/
@[simp, grind =]
theorem det3Pts_self_mid (u v : R2) : det3Pts u v u = 0 := by
  simp [det3Pts_eq]

/-- `det3Pts` changes sign when its last two arguments are swapped. -/
theorem det3Pts_swap_right (u v w : R2) : det3Pts u v w = -det3Pts u w v := by
  simp [det3Pts_eq]
  ring

/-- `det3Pts` is invariant under cyclic permutation of its three arguments. -/
theorem det3Pts_cycle (u v w : R2) : det3Pts u v w = det3Pts v w u := by
  simp [det3Pts_eq]
  ring

/-- `det3Pts` is symmetric in magnitude under swapping its first two arguments. -/
theorem det3Pts_sq_perm₁ (u v w : R2) : det3Pts u v w ^ 2 = det3Pts v u w ^ 2 := by
  have h : det3Pts u v w = -det3Pts v u w := by
    simp [det3Pts_eq]
    ring
  rw [h, neg_sq]

/-- Scaling all three points of `det3Pts` by `h` scales the determinant by `h ^ 2`. -/
theorem det3Pts_smul (h : ℝ) (u v w : R2) :
    det3Pts (h • u) (h • v) (h • w) = h ^ 2 * det3Pts u v w := by
  simp [det3Pts_eq]
  ring

/-- Three points in `R2` are affinely independent if and only if `det3Pts u v w ≠ 0`. -/
theorem affineIndependent_iff_det3Pts_ne_zero (u v w : R2) :
    AffineIndependent ℝ ![u, v, w] ↔ det3Pts u v w ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![u, v, w] 0]
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![v 0 - u 0, w 0 - u 0], ![v 1 - u 1, w 1 - u 1]]
  have hM : M.det = det3Pts u v w := by
    rw [Matrix.det_fin_two, det3Pts_eq]
    simp [M]
    ring
  constructor
  · intro hlin hdet
    rw [← hM] at hdet
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [linearIndependent_iff'] at hlin
    let g : { x : Fin 3 // x ≠ 0 } → ℝ := fun x =>
      if x.1 = 1 then c 0 else c 1
    have hsum : ∑ i ∈ (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }),
        g i • (![u, v, w] i.1 -ᵥ ![u, v, w] 0) = 0 := by
      have h1 : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩ := by decide
      have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair h1]
      ext k
      have hk0 := congrFun hMc k
      fin_cases k
      · simp [g, M, Matrix.mulVec, dotProduct, vsub_eq_sub] at hk0 ⊢
        linarith
      · simp [g, M, Matrix.mulVec, dotProduct, vsub_eq_sub] at hk0 ⊢
        linarith
    have hzero := hlin Finset.univ g hsum
    apply hc0
    ext i
    fin_cases i
    · simpa [g] using hzero ⟨1, by decide⟩ (Finset.mem_univ _)
    · simpa [g] using hzero ⟨2, by decide⟩ (Finset.mem_univ _)
  · intro hdet
    rw [linearIndependent_iff']
    intro s g hg i hi
    let g' : Fin 3 → ℝ := fun j =>
      if h : j ≠ 0 then (if ⟨j, h⟩ ∈ s then g ⟨j, h⟩ else 0) else 0
    have hsum_eq : ∑ x ∈ s, g x • (![u, v, w] x.1 -ᵥ ![u, v, w] 0) =
        g' 1 • (v - u) + g' 2 • (w - u) := by
      let g'' : { x : Fin 3 // x ≠ 0 } → R2 := fun x =>
        (if x ∈ s then g x else 0) • (![u, v, w] x.1 -ᵥ ![u, v, w] 0)
      have hs : ∑ x ∈ s, g x • (![u, v, w] x.1 -ᵥ ![u, v, w] 0) = ∑ x ∈ s, g'' x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [g'', hx]
      have hu : ∑ x ∈ s, g'' x = ∑ x : { x : Fin 3 // x ≠ 0 }, g'' x := by
        refine Finset.sum_subset (Finset.subset_univ s) fun x _ hx => ?_
        simp [g'', hx]
      have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      have h12 : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩ := by decide
      rw [hs, hu, huniv, Finset.sum_pair h12]
      simp [g'', g', vsub_eq_sub]
    rw [hg] at hsum_eq
    let c : Fin 2 → ℝ := ![g' 1, g' 2]
    have hMc : M *ᵥ c = 0 := by
      ext k
      have hk := congrArg (fun f : R2 => f k) hsum_eq.symm
      fin_cases k
      · simp [M, c, Matrix.mulVec, dotProduct] at hk ⊢
        linarith
      · simp [M, c, Matrix.mulVec, dotProduct] at hk ⊢
        linarith
    have hMdet : M.det ≠ 0 := by
      rw [hM]
      exact hdet
    have hc0 : c = 0 := by
      by_contra hne
      exact hMdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hMc⟩)
    rcases i with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · have hc1 : c 0 = 0 := congrFun hc0 0
      dsimp [c, g'] at hc1
      split_ifs at hc1 <;> first | exact hc1 | contradiction
    · have hc2 : c 1 = 0 := congrFun hc0 1
      dsimp [c, g'] at hc2
      split_ifs at hc2 <;> first | exact hc2 | contradiction

/-- Three points in `R2` are affinely independent if `det3Pts u v w ≠ 0`. -/
theorem det3Pts_ne_zero_of_affineIndependent {u v w : R2}
    (h : AffineIndependent ℝ ![u, v, w]) : det3Pts u v w ≠ 0 :=
  (affineIndependent_iff_det3Pts_ne_zero u v w).mp h

/-- Three points in `R2` satisfy `det3Pts u v w ≠ 0` iff they are not collinear. -/
theorem det3Pts_ne_zero_iff_not_collinear (u v w : R2) :
    det3Pts u v w ≠ 0 ↔ ¬Collinear ℝ ({u, v, w} : Set R2) := by
  rw [← affineIndependent_iff_det3Pts_ne_zero, affineIndependent_iff_not_collinear_set]

/-- Three points in `R2` are not collinear iff `det3Pts u v w ≠ 0`. -/
theorem not_collinear_iff_det3Pts_ne_zero (u v w : R2) :
    ¬Collinear ℝ ({u, v, w} : Set R2) ↔ det3Pts u v w ≠ 0 :=
  (det3Pts_ne_zero_iff_not_collinear u v w).symm

/-! ### Weighted least squares objective and normal equations -/

/-- Weighted least squares objective function for degree-1 polynomial fitting. -/
noncomputable def wlsObjective {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ)
    (a : Fin 3 → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (affinePolyEval a (v i) - z i) ^ 2

/-- Definitional unfolding of `wlsObjective`. -/
theorem wlsObjective_def {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ)
    (a : Fin 3 → ℝ) :
    wlsObjective s v w z a = ∑ i ∈ s, w i * (affinePolyEval a (v i) - z i) ^ 2 := rfl

/-- Nonnegativity of `wlsObjective` when all weights are nonnegative. -/
theorem wlsObjective_nonneg {ι : Type*} {s : Finset ι} {v : ι → R2} {w z : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (a : Fin 3 → ℝ) : 0 ≤ wlsObjective s v w z a :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

/-- Shift invariance of `wlsObjective` under translating the planar points by `c`. -/
theorem wlsObjective_shift {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ)
    (c : R2) (a : Fin 3 → ℝ) :
    wlsObjective s (fun i => v i - c) w z ![affinePolyEval a c, a 1, a 2] =
      wlsObjective s v w z a := by
  simp only [wlsObjective_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : affinePolyEval ![affinePolyEval a c, a 1, a 2] (v i - c) = affinePolyEval a (v i) :=
    affinePolyEval_shiftCoeffs a c (v i)
  rw [h]

private def basisVec (v : R2) : Fin 3 → ℝ := ![1, v 0, v 1]

/-- The $3 \times 3$ normal matrix of the weighted least squares degree-1 regression problem. -/
noncomputable def normalMatrix {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![ ![∑ i ∈ s, w i, ∑ i ∈ s, w i * v i 0, ∑ i ∈ s, w i * v i 1],
       ![∑ i ∈ s, w i * v i 0, ∑ i ∈ s, w i * v i 0 ^ 2, ∑ i ∈ s, w i * v i 0 * v i 1],
       ![∑ i ∈ s, w i * v i 1, ∑ i ∈ s, w i * v i 0 * v i 1, ∑ i ∈ s, w i * v i 1 ^ 2] ]

/-- Definitional unfolding of `normalMatrix`. -/
theorem normalMatrix_def {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) :
    normalMatrix s v w =
      Matrix.of
        ![ ![∑ i ∈ s, w i, ∑ i ∈ s, w i * v i 0, ∑ i ∈ s, w i * v i 1],
           ![∑ i ∈ s, w i * v i 0, ∑ i ∈ s, w i * v i 0 ^ 2, ∑ i ∈ s, w i * v i 0 * v i 1],
           ![∑ i ∈ s, w i * v i 1, ∑ i ∈ s, w i * v i 0 * v i 1, ∑ i ∈ s, w i * v i 1 ^ 2] ] :=
  rfl

/-- Entrywise expansion of `normalMatrix` using the basis vector `![1, v i 0, v i 1]`. -/
theorem normalMatrix_apply {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ)
    (r c : Fin 3) :
    normalMatrix s v w r c = ∑ i ∈ s, w i * ![1, v i 0, v i 1] r * ![1, v i 0, v i 1] c := by
  fin_cases r <;> fin_cases c <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd] <;>
    ring

/-- The normal matrix is symmetric. -/
theorem normalMatrix_isSymm {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) :
    (normalMatrix s v w).IsSymm := by
  ext r c
  simp only [Matrix.transpose_apply, normalMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The right-hand side vector of the $3 \times 3$ normal equations. -/
noncomputable def normalRhs {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ) :
    Fin 3 → ℝ :=
  ![∑ i ∈ s, w i * z i, ∑ i ∈ s, w i * z i * v i 0, ∑ i ∈ s, w i * z i * v i 1]

/-- Definitional unfolding of `normalRhs`. -/
theorem normalRhs_def {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ) :
    normalRhs s v w z =
      ![∑ i ∈ s, w i * z i, ∑ i ∈ s, w i * z i * v i 0, ∑ i ∈ s, w i * z i * v i 1] :=
  rfl

/-- Entrywise expansion of `normalRhs`. -/
@[simp, grind =]
theorem normalRhs_apply {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ) (r : Fin 3) :
    normalRhs s v w z r = ∑ i ∈ s, w i * z i * ![1, v i 0, v i 1] r := by
  fin_cases r <;> simp [normalRhs_def]

private lemma affinePolyEval_eq_dot_basisVec (a : Fin 3 → ℝ) (p : R2) :
    affinePolyEval a p = ∑ r : Fin 3, a r * basisVec p r := by
  rw [Fin.sum_univ_three]
  simp [affinePolyEval_def, basisVec]

private lemma normalMatrix_mulVec_apply {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ)
    (a : Fin 3 → ℝ) (r : Fin 3) :
    (normalMatrix s v w *ᵥ a) r = ∑ i ∈ s, w i * affinePolyEval a (v i) * basisVec (v i) r := by
  simp only [Matrix.mulVec, dotProduct, normalMatrix_apply]
  calc
    ∑ c : Fin 3, (∑ i ∈ s, w i * ![1, v i 0, v i 1] r * ![1, v i 0, v i 1] c) * a c
      = ∑ c : Fin 3, ∑ i ∈ s, w i * (a c * basisVec (v i) c) * basisVec (v i) r := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [basisVec]
        ring
    _ = ∑ i ∈ s, ∑ c : Fin 3, w i * (a c * basisVec (v i) c) * basisVec (v i) r :=
        Finset.sum_comm
    _ = ∑ i ∈ s, w i * affinePolyEval a (v i) * basisVec (v i) r := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [affinePolyEval_eq_dot_basisVec, Finset.mul_sum, Finset.sum_mul]

private lemma wlsObjective_add_eq {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ)
    (a δ : Fin 3 → ℝ) :
    wlsObjective s v w z (a + δ) =
      wlsObjective s v w z a +
        2 * dotProduct δ (normalMatrix s v w *ᵥ a - normalRhs s v w z) +
        ∑ i ∈ s, w i * affinePolyEval δ (v i) ^ 2 := by
  have hlin : dotProduct δ (normalMatrix s v w *ᵥ a - normalRhs s v w z) =
      ∑ i ∈ s, w i * (affinePolyEval a (v i) - z i) * affinePolyEval δ (v i) := by
    simp only [dotProduct, Pi.sub_apply, normalMatrix_mulVec_apply, normalRhs_apply]
    calc
      ∑ r : Fin 3, δ r *
          ((∑ i ∈ s, w i * affinePolyEval a (v i) * basisVec (v i) r) -
           ∑ i ∈ s, w i * z i * ![1, v i 0, v i 1] r)
        = ∑ r : Fin 3, ∑ i ∈ s,
            w i * (affinePolyEval a (v i) - z i) * (δ r * basisVec (v i) r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [basisVec]
          ring
      _ = ∑ i ∈ s, ∑ r : Fin 3,
            w i * (affinePolyEval a (v i) - z i) * (δ r * basisVec (v i) r) :=
          Finset.sum_comm
      _ = ∑ i ∈ s, w i * (affinePolyEval a (v i) - z i) * affinePolyEval δ (v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ← affinePolyEval_eq_dot_basisVec]
  rw [hlin]
  simp only [wlsObjective_def]
  calc
    ∑ i ∈ s, w i * (affinePolyEval (a + δ) (v i) - z i) ^ 2
      = ∑ i ∈ s, (w i * (affinePolyEval a (v i) - z i) ^ 2 +
          2 * (w i * (affinePolyEval a (v i) - z i) * affinePolyEval δ (v i)) +
          w i * affinePolyEval δ (v i) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [affinePolyEval_add]
        ring
    _ = ∑ i ∈ s, w i * (affinePolyEval a (v i) - z i) ^ 2 +
          2 * ∑ i ∈ s, w i * (affinePolyEval a (v i) - z i) * affinePolyEval δ (v i) +
          ∑ i ∈ s, w i * affinePolyEval δ (v i) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- A vector `a` minimizes `wlsObjective` iff it satisfies the $3 \times 3$ normal equations,
assuming all weights on `s` are nonnegative. -/
theorem isMinimizer_wlsObjective_iff_normalEq {ι : Type*} {s : Finset ι} {v : ι → R2}
    {w z : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (a : Fin 3 → ℝ) :
    (∀ b : Fin 3 → ℝ, wlsObjective s v w z a ≤ wlsObjective s v w z b) ↔
      normalMatrix s v w *ᵥ a = normalRhs s v w z := by
  constructor
  · intro hmin
    set g := normalMatrix s v w *ᵥ a - normalRhs s v w z
    have hquad : ∀ t : ℝ,
        0 ≤ 2 * t * dotProduct g g + t ^ 2 * ∑ i ∈ s, w i * affinePolyEval g (v i) ^ 2 := by
      intro t
      have hle := hmin (a + t • g)
      rw [wlsObjective_add_eq] at hle
      have hdot : dotProduct (t • g) g = t * dotProduct g g := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      have hsq : ∑ i ∈ s, w i * affinePolyEval (t • g) (v i) ^ 2 =
          t ^ 2 * ∑ i ∈ s, w i * affinePolyEval g (v i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [affinePolyEval_smul]
        ring
      rw [hdot, hsq] at hle
      linarith
    have hg_dot : dotProduct g g = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct g g := by
        have hnn : 0 ≤ dotProduct g g :=
          Finset.sum_nonneg fun r _ => mul_self_nonneg (g r)
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      set C := ∑ i ∈ s, w i * affinePolyEval g (v i) ^ 2
      have hC : 0 ≤ C := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
      let t : ℝ := -(dotProduct g g) / (C + 1)
      have ht := hquad t
      have hC1 : 0 < C + 1 := by linarith
      have hval : 2 * t * dotProduct g g + t ^ 2 * C =
          -(dotProduct g g) ^ 2 * (C + 2) / (C + 1) ^ 2 := by
        dsimp [t]
        field_simp [hC1.ne']
        ring
      rw [hval] at ht
      have hnum : 0 < (dotProduct g g) ^ 2 * (C + 2) :=
        mul_pos (sq_pos_of_pos hpos) (by linarith)
      have hden : 0 < (C + 1) ^ 2 := sq_pos_of_pos hC1
      have hneg : -(dotProduct g g) ^ 2 * (C + 2) / (C + 1) ^ 2 < 0 := by
        rw [neg_mul, neg_div]
        exact neg_lt_zero.mpr (div_pos hnum hden)
      linarith
    have hg0 : g = 0 := by
      ext r
      have hsq : g r * g r = 0 := by
        have hle : g r * g r ≤ dotProduct g g :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ r)
        rw [hg_dot] at hle
        exact le_antisymm hle (mul_self_nonneg _)
      exact mul_self_eq_zero.mp hsq
    exact sub_eq_zero.mp hg0
  · intro heq b
    have hdiff : b = a + (b - a) := (add_sub_cancel a b).symm
    rw [hdiff, wlsObjective_add_eq, heq, sub_self, dotProduct_zero, mul_zero, add_zero]
    have hnn : 0 ≤ ∑ i ∈ s, w i * affinePolyEval (b - a) (v i) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    linarith

/-! ### Determinant coefficients `muCoeff`, normalized weights `wlsAlpha`, and `wlsEval` -/

/-- The $3 \times 3$ determinant coefficient $\mu_j$ with column 0 given by `![1, v j 0, v j 1]`
and columns 1, 2 taken from `normalMatrix`. -/
noncomputable def muCoeff {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) (j : ι) : ℝ :=
  ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]).det

/-- Definitional unfolding of `muCoeff`. -/
theorem muCoeff_def {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) (j : ι) :
    muCoeff s v w j = ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]).det := rfl

/-- The denominator $\sum_{j \in s} w_j \mu_j$ appearing in the weighted least squares weights. -/
noncomputable def wlsDenom {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) : ℝ :=
  ∑ j ∈ s, w j * muCoeff s v w j

/-- Definitional unfolding of `wlsDenom`. -/
theorem wlsDenom_def {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) :
    wlsDenom s v w = ∑ j ∈ s, w j * muCoeff s v w j := rfl

/-- The normalized weighted least squares subdivision weight
$\alpha_i = w_i \mu_i / \sum w_j \mu_j$. -/
noncomputable def wlsAlpha {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) (i : ι) : ℝ :=
  (w i * muCoeff s v w i) / wlsDenom s v w

/-- Definitional unfolding of `wlsAlpha`. -/
theorem wlsAlpha_def {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) (i : ι) :
    wlsAlpha s v w i = (w i * muCoeff s v w i) / wlsDenom s v w := rfl

/-- Evaluation at `vHat` of the weighted least squares degree-1 polynomial fit to `(v, w, z)`. -/
noncomputable def wlsEval {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ)
    (vHat : R2) : ℝ :=
  ∑ i ∈ s, wlsAlpha s (fun j => v j - vHat) w i * z i

/-- Definitional unfolding of `wlsEval`. -/
theorem wlsEval_def {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ) (vHat : R2) :
    wlsEval s v w z vHat = ∑ i ∈ s, wlsAlpha s (fun j => v j - vHat) w i * z i := rfl

private lemma det_updateCol_finset_sum {ι : Type*} (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3)
    (s : Finset ι) (f : ι → Fin 3 → ℝ) :
    (A.updateCol j (fun r => ∑ i ∈ s, f i r)).det = ∑ i ∈ s, (A.updateCol j (f i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero j fun r => by simp
  | insert a s ha ih =>
    have hfun : (fun r => ∑ i ∈ insert a s, f i r) = f a + fun r => ∑ i ∈ s, f i r := by
      ext r
      simp [Finset.sum_insert ha]
    rw [hfun, Matrix.det_updateCol_add, Finset.sum_insert ha, ih]

/-- The determinant of the normal matrix equals `wlsDenom`. -/
theorem det_normalMatrix_eq_wlsDenom {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) :
    (normalMatrix s v w).det = wlsDenom s v w := by
  have hcol : normalMatrix s v w =
      (normalMatrix s v w).updateCol 0
        (fun r : Fin 3 => ∑ j ∈ s, w j * ![1, v j 0, v j 1] r) := by
    ext r c
    by_cases hc : c = 0
    · subst hc
      rw [Matrix.updateCol_self, normalMatrix_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    · rw [Matrix.updateCol_ne hc]
  conv_lhs => rw [hcol]
  rw [det_updateCol_finset_sum, wlsDenom_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsmul : (fun r : Fin 3 => w j * ![1, v j 0, v j 1] r) = w j • ![1, v j 0, v j 1] := rfl
  rw [hsmul, Matrix.det_updateCol_smul, muCoeff_def]

/-- Expansion of `muCoeff` as half the unordered double sum over pairs in `s`. -/
theorem muCoeff_eq_half_sum {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) (j : ι) :
    muCoeff s v w j =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ l ∈ s,
        w i * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) := by
  have hexpand : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.det =
        A 0 0 * (A 1 1 * A 2 2 - A 2 1 * A 1 2) -
        A 1 0 * (A 0 1 * A 2 2 - A 2 1 * A 0 2) +
        A 2 0 * (A 0 1 * A 1 2 - A 1 1 * A 0 2) := by
    intro A
    rw [Matrix.det_fin_three]
    ring
  rw [muCoeff_def, hexpand]
  have h00 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 0 0 = 1 := by simp
  have h10 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 1 0 = v j 0 := by simp
  have h20 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 2 0 = v j 1 := by simp
  have h01 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 0 1 = ∑ i ∈ s, w i * v i 0 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  have h02 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 0 2 = ∑ l ∈ s, w l * v l 1 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  have h11 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 1 1 =
      ∑ i ∈ s, w i * v i 0 ^ 2 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  have h12 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 1 2 =
      ∑ l ∈ s, w l * v l 0 * v l 1 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  have h21 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 2 1 =
      ∑ i ∈ s, w i * v i 0 * v i 1 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  have h22 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 2 2 =
      ∑ l ∈ s, w l * v l 1 ^ 2 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  rw [h00, h10, h20, h01, h02, h11, h12, h21, h22]
  have hsum1 :
      1 * ((∑ i ∈ s, w i * v i 0 ^ 2) * (∑ l ∈ s, w l * v l 1 ^ 2) -
          (∑ i ∈ s, w i * v i 0 * v i 1) * (∑ l ∈ s, w l * v l 0 * v l 1)) -
        v j 0 * ((∑ i ∈ s, w i * v i 0) * (∑ l ∈ s, w l * v l 1 ^ 2) -
          (∑ i ∈ s, w i * v i 0 * v i 1) * (∑ l ∈ s, w l * v l 1)) +
        v j 1 * ((∑ i ∈ s, w i * v i 0) * (∑ l ∈ s, w l * v l 0 * v l 1) -
          (∑ i ∈ s, w i * v i 0 ^ 2) * (∑ l ∈ s, w l * v l 1)) =
      ∑ i ∈ s, ∑ l ∈ s,
        w i * w l * v i 0 * v l 1 * det3Pts (v j) (v i) (v l) := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [det3Pts_eq]
    ring
  rw [hsum1]
  have hswap :
      (∑ i ∈ s, ∑ l ∈ s, w i * w l * v i 0 * v l 1 * det3Pts (v j) (v i) (v l)) =
        -(∑ i ∈ s, ∑ l ∈ s, w i * w l * v l 0 * v i 1 * det3Pts (v j) (v i) (v l)) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [det3Pts_swap_right (v j) (v l) (v i)]
    ring
  have hhalf :
      2 * (∑ i ∈ s, ∑ l ∈ s, w i * w l * v i 0 * v l 1 * det3Pts (v j) (v i) (v l)) =
        ∑ i ∈ s, ∑ l ∈ s, w i * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) := by
    have hcomb :
        2 * (∑ i ∈ s, ∑ l ∈ s, w i * w l * v i 0 * v l 1 * det3Pts (v j) (v i) (v l)) =
          (∑ i ∈ s, ∑ l ∈ s, w i * w l * v i 0 * v l 1 * det3Pts (v j) (v i) (v l)) -
          (∑ i ∈ s, ∑ l ∈ s, w i * w l * v l 0 * v i 1 * det3Pts (v j) (v i) (v l)) := by
      linarith [hswap]
    rw [hcomb]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [det2Pts_def]
    ring
  linarith

private lemma sum_pair_eq_two_mul_sum_lt {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (f : ι → ι → ℝ) (hsymm : ∀ i l, f i l = f l i) (hdiag : ∀ i, f i i = 0) :
    (∑ i ∈ s, ∑ l ∈ s, f i l) = 2 * ∑ i ∈ s, ∑ l ∈ s with i < l, f i l := by
  have hsplit : ∀ i ∈ s,
      (∑ l ∈ s, f i l) =
        (∑ l ∈ s with i < l, f i l) + ∑ l ∈ s with l < i, f i l := by
    intro i _
    rw [← Finset.sum_filter_add_sum_filter_not s (fun l => i < l)]
    congr 1
    have hle : (∑ l ∈ s with ¬i < l, f i l) =
        ∑ l ∈ s with l < i, f i l := by
      rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun l => ¬i < l) (fun l => l < i)]
      have h1 : (s.filter fun l => ¬i < l).filter (fun l => l < i) = s.filter fun l => l < i := by
        ext l
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hs, _⟩, hl⟩ => ⟨hs, hl⟩, fun ⟨hs, hl⟩ => ⟨⟨hs, not_lt.mpr hl.le⟩, hl⟩⟩
      have h2 : ∑ l ∈ (s.filter fun l => ¬i < l).filter (fun l => ¬l < i), f i l = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        simp only [Finset.mem_filter] at hl
        have heq : l = i := le_antisymm (not_lt.mp hl.1.2) (not_lt.mp hl.2)
        subst heq
        exact hdiag l
      rw [h1, h2, add_zero]
    exact hle
  calc
    ∑ i ∈ s, ∑ l ∈ s, f i l
      = ∑ i ∈ s, ((∑ l ∈ s with i < l, f i l) + ∑ l ∈ s with l < i, f i l) :=
        Finset.sum_congr rfl hsplit
    _ = (∑ i ∈ s, ∑ l ∈ s with i < l, f i l) +
          ∑ i ∈ s, ∑ l ∈ s with l < i, f i l := Finset.sum_add_distrib
    _ = 2 * ∑ i ∈ s, ∑ l ∈ s with i < l, f i l := by
        have hswap : (∑ i ∈ s, ∑ l ∈ s with l < i, f i l) =
            ∑ i ∈ s, ∑ l ∈ s with i < l, f i l := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hli
          · rw [hsymm l i]
          · rfl
        rw [hswap, two_mul]

/-- Closed-form ordered pair expansion of `muCoeff`. -/
theorem muCoeff_eq_sum_lt_det {ι : Type*} [LinearOrder ι] (s : Finset ι) (v : ι → R2)
    (w : ι → ℝ) (j : ι) :
    muCoeff s v w j =
      ∑ i ∈ s, ∑ l ∈ s with i < l,
        w i * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) := by
  rw [muCoeff_eq_half_sum]
  have hsymm : ∀ i l : ι,
      w i * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) =
        w l * w i * det2Pts (v l) (v i) * det3Pts (v j) (v l) (v i) := by
    intro i l
    rw [det2Pts_swap (v i) (v l), det3Pts_swap_right (v j) (v i) (v l)]
    ring
  have hdiag : ∀ i : ι,
      w i * w i * det2Pts (v i) (v i) * det3Pts (v j) (v i) (v i) = 0 := by
    intro i
    simp
  rw [sum_pair_eq_two_mul_sum_lt s _ hsymm hdiag]
  ring

/-! ### Determinant of the normal matrix as a sum of squared triangle areas -/

private lemma det2Pts_cyclic_sum_eq_det3Pts (u v w : R2) :
    det2Pts v w - det2Pts u w + det2Pts u v = det3Pts u v w := by
  rw [det2Pts_def, det2Pts_def, det2Pts_def, det3Pts_eq]
  ring

/-- Expansion of `(normalMatrix s v w).det` as `(1 / 6)` times the unordered triple sum of
`w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2`. -/
theorem det_normalMatrix_eq_sum_triples {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) :
    (normalMatrix s v w).det =
      (1 / 6 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s,
        w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2 := by
  rw [det_normalMatrix_eq_wlsDenom, wlsDenom_def]
  simp_rw [muCoeff_eq_half_sum, Finset.mul_sum]
  let T : ℝ :=
    ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
      w j * ((1 / 2 : ℝ) * (w i * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l)))
  have hT_cyc₁ : T =
      (1 / 2 : ℝ) * ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
        w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) := by
    dsimp [T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hT_cyc₂ : T =
      (1 / 2 : ℝ) * ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
        w i * w j * w l * det2Pts (v l) (v j) * det3Pts (v j) (v i) (v l) := by
    rw [hT_cyc₁]
    congr 1
    calc
      ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
          w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l)
        = ∑ j ∈ s, ∑ l ∈ s, ∑ i ∈ s,
            w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ l ∈ s, ∑ j ∈ s, ∑ i ∈ s,
            w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) :=
          Finset.sum_comm
      _ = ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
            w i * w j * w l * det2Pts (v l) (v j) * det3Pts (v j) (v i) (v l) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [det3Pts_cycle (v j) (v i) (v l)]
          ring
  have hT_cyc₃ : T =
      (1 / 2 : ℝ) * ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
        w i * w j * w l * det2Pts (v j) (v i) * det3Pts (v j) (v i) (v l) := by
    rw [hT_cyc₁]
    congr 1
    calc
      ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
          w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l)
        = ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s,
            w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) :=
          Finset.sum_comm
      _ = ∑ i ∈ s, ∑ l ∈ s, ∑ j ∈ s,
            w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
            w i * w j * w l * det2Pts (v j) (v i) * det3Pts (v j) (v i) (v l) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [det3Pts_cycle (v j) (v i) (v l), det3Pts_cycle (v i) (v l) (v j)]
          ring
  have h3T : 3 * T =
      (1 / 2 : ℝ) * ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
        w i * w j * w l * det3Pts (v j) (v i) (v l) ^ 2 := by
    have hadd :
        (1 / 2 : ℝ) * ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
            w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) +
        (1 / 2 : ℝ) * ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
            w i * w j * w l * det2Pts (v l) (v j) * det3Pts (v j) (v i) (v l) +
        (1 / 2 : ℝ) * ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s,
            w i * w j * w l * det2Pts (v j) (v i) * det3Pts (v j) (v i) (v l) = 3 * T := by
      rw [← hT_cyc₁, ← hT_cyc₂, ← hT_cyc₃]
      ring
    rw [← hadd, ← mul_add, ← mul_add]
    congr 1
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    have hdet := det2Pts_cyclic_sum_eq_det3Pts (v j) (v i) (v l)
    calc
      w i * w j * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l) +
          w i * w j * w l * det2Pts (v l) (v j) * det3Pts (v j) (v i) (v l) +
          w i * w j * w l * det2Pts (v j) (v i) * det3Pts (v j) (v i) (v l)
        = w i * w j * w l * (det2Pts (v i) (v l) - det2Pts (v j) (v l) + det2Pts (v j) (v i)) *
            det3Pts (v j) (v i) (v l) := by
          rw [det2Pts_swap (v l) (v j)]
          ring
      _ = w i * w j * w l * det3Pts (v j) (v i) (v l) ^ 2 := by
          rw [hdet]
          ring
  have hreord :
      (∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s, w i * w j * w l * det3Pts (v j) (v i) (v l) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [det3Pts_sq_perm₁]
  have hT_eq : T = (1 / 6 : ℝ) *
      ∑ j ∈ s, ∑ i ∈ s, ∑ l ∈ s, w i * w j * w l * det3Pts (v j) (v i) (v l) ^ 2 := by
    linarith
  change T = ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s,
    (1 / 6 : ℝ) * (w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2)
  rw [hT_eq, hreord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

private lemma sum_triple_symm_eq_six_mul {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (g : ι → ι → ι → ℝ)
    (h12 : ∀ a b c, g a b c = g b a c)
    (h23 : ∀ a b c, g a b c = g a c b)
    (hd12 : ∀ a c, g a a c = 0)
    (hd13 : ∀ a b, g a b a = 0)
    (hd23 : ∀ a b, g a b b = 0) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, g i j l) =
      6 * ∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with j < l, g i j l := by
  have h13 : ∀ a b c, g a b c = g c b a := fun a b c => by
    rw [h12 a b c, h23 b a c, h12 b c a]
  have hinner : ∀ i ∈ s, ∀ j ∈ s,
      (∑ l ∈ s, g i j l) =
        (∑ l ∈ s with j < l, g i j l) + ∑ l ∈ s with l < j, g i j l := by
    intro i _ j _
    rw [← Finset.sum_filter_add_sum_filter_not s (fun l => j < l)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun l => ¬j < l) (fun l => l < j)]
    have hA : (s.filter fun l => ¬j < l).filter (fun l => l < j) = s.filter fun l => l < j := by
      ext l
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hs, _⟩, hl⟩ => ⟨hs, hl⟩, fun ⟨hs, hl⟩ => ⟨⟨hs, not_lt.mpr hl.le⟩, hl⟩⟩
    have hB : ∑ l ∈ (s.filter fun l => ¬j < l).filter (fun l => ¬l < j), g i j l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_filter] at hl
      have heq : l = j := le_antisymm (not_lt.mp hl.1.2) (not_lt.mp hl.2)
      subst heq
      exact hd23 i l
    rw [hA, hB, add_zero]
  have hpair :
      (∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, g i j l) =
        2 * ∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s, g i j l := by
    refine sum_pair_eq_two_mul_sum_lt s (fun i j => ∑ l ∈ s, g i j l) ?_ ?_
    · intro i j
      refine Finset.sum_congr rfl fun l _ => h12 i j l
    · intro i
      exact Finset.sum_eq_zero fun l _ => hd12 i l
  rw [hpair]
  have hmid :
      (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s, g i j l) =
        3 * ∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with j < l, g i j l := by
    let F : ℝ := ∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with j < l, g i j l
    have hsplit_ij : ∀ i ∈ s, ∀ j ∈ s, i < j →
        (∑ l ∈ s, g i j l) =
          (∑ l ∈ s with j < l, g i j l) +
            (∑ l ∈ s with i < l ∧ l < j, g i j l) +
            (∑ l ∈ s with l < i, g i j l) := by
      intro i hi j hj hij
      rw [hinner i hi j hj, add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun l => l < j) (fun l => i < l)]
      congr 1
      · congr 1
        ext l
        simp only [Finset.mem_filter, and_assoc]
        tauto
      · rw [← Finset.sum_filter_add_sum_filter_not
          ((s.filter fun l => l < j).filter fun l => ¬i < l) (fun l => l < i)]
        have hlt : ((s.filter fun l => l < j).filter fun l => ¬i < l).filter (fun l => l < i) =
            s.filter fun l => l < i := by
          ext l
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨⟨⟨hs, _⟩, _⟩, hli⟩ => ⟨hs, hli⟩,
            fun ⟨hs, hli⟩ => ⟨⟨⟨hs, hli.trans hij⟩, not_lt.mpr hli.le⟩, hli⟩⟩
        have heq0 : ∑ l ∈ ((s.filter fun l => l < j).filter fun l => ¬i < l).filter
            (fun l => ¬l < i), g i j l = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          simp only [Finset.mem_filter] at hl
          have heq : l = i := le_antisymm (not_lt.mp hl.1.2) (not_lt.mp hl.2)
          subst heq
          exact hd13 l j
        rw [hlt, heq0, add_zero]
    have hsum1 :
        (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s, g i j l) =
          F +
          (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with i < l ∧ l < j, g i j l) +
          (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with l < i, g i j l) := by
      have hcongr :
          (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s, g i j l) =
            ∑ i ∈ s, ∑ j ∈ s with i < j,
              ((∑ l ∈ s with j < l, g i j l) +
               (∑ l ∈ s with i < l ∧ l < j, g i j l) +
               (∑ l ∈ s with l < i, g i j l)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_congr rfl fun j hj => ?_
        exact hsplit_ij i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      rw [hcongr]
      simp only [Finset.sum_add_distrib]
      rfl
    have hsum2 :
        (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with i < l ∧ l < j, g i j l) = F := by
      dsimp [F]
      simp_rw [Finset.sum_filter]
      calc
        ∑ i ∈ s, ∑ j ∈ s, (if i < j then ∑ l ∈ s, (if i < l ∧ l < j then g i j l else 0) else 0)
          = ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s,
              if i < l ∧ l < j then g i l j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hij
            · refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs with hcond
              · rw [h23 i j l]
              · rfl
            · symm
              refine Finset.sum_eq_zero fun l _ => ?_
              split_ifs with hcond
              · exact absurd (hcond.1.trans hcond.2) hij
              · rfl
        _ = ∑ i ∈ s, ∑ l ∈ s, ∑ j ∈ s,
              if i < l ∧ l < j then g i l j else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i ∈ s, ∑ l ∈ s,
              (if i < l then ∑ j ∈ s, (if l < j then g i l j else 0) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            split_ifs with hil
            · refine Finset.sum_congr rfl fun j _ => ?_
              simp [hil]
            · refine Finset.sum_eq_zero fun j _ => ?_
              simp [hil]
    have hsum3 :
        (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with l < i, g i j l) = F := by
      dsimp [F]
      simp_rw [Finset.sum_filter]
      calc
        ∑ i ∈ s, ∑ j ∈ s, (if i < j then ∑ l ∈ s, (if l < i then g i j l else 0) else 0)
          = ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s,
              if l < i ∧ i < j then g l i j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hij
            · refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs with hli hcond hcond
              · rw [h13 i j l, h23 l j i]
              · exact absurd ⟨hli, hij⟩ hcond
              · exact absurd hcond.1 hli
              · rfl
            · symm
              refine Finset.sum_eq_zero fun l _ => ?_
              split_ifs with hcond
              · exact absurd hcond.2 hij
              · rfl
        _ = ∑ i ∈ s, ∑ l ∈ s, ∑ j ∈ s,
              if l < i ∧ i < j then g l i j else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ l ∈ s, ∑ i ∈ s, ∑ j ∈ s,
              if l < i ∧ i < j then g l i j else 0 := Finset.sum_comm
        _ = ∑ l ∈ s, ∑ i ∈ s,
              (if l < i then ∑ j ∈ s, (if i < j then g l i j else 0) else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hli
            · refine Finset.sum_congr rfl fun j _ => ?_
              simp [hli]
            · refine Finset.sum_eq_zero fun j _ => ?_
              simp [hli]
    rw [hsum1, hsum2, hsum3]
    change F + F + F = 3 * F
    ring
  rw [hmid]
  ring

/-- Cauchy–Binet ordered triple expansion of `(normalMatrix s v w).det`. -/
theorem det_normalMatrix_eq_sum_lt_lt {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (v : ι → R2) (w : ι → ℝ) :
    (normalMatrix s v w).det =
      ∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with j < l,
        w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2 := by
  rw [det_normalMatrix_eq_sum_triples]
  let g : ι → ι → ι → ℝ := fun i j l => w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2
  have h12 : ∀ a b c, g a b c = g b a c := fun a b c => by
    dsimp [g]
    rw [det3Pts_sq_perm₁]
    ring
  have h23 : ∀ a b c, g a b c = g a c b := fun a b c => by
    dsimp [g]
    rw [det3Pts_swap_right (v a) (v b) (v c), neg_sq]
    ring
  have hd12 : ∀ a c, g a a c = 0 := fun a c => by simp [g]
  have hd13 : ∀ a b, g a b a = 0 := fun a b => by simp [g]
  have hd23 : ∀ a b, g a b b = 0 := fun a b => by simp [g]
  have h6 := sum_triple_symm_eq_six_mul s g h12 h23 hd12 hd13 hd23
  change (1 / 6 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, g i j l) =
    ∑ i ∈ s, ∑ j ∈ s with i < j, ∑ l ∈ s with j < l, g i j l
  rw [h6]
  ring

/-- The normal matrix determinant is nonnegative whenever all weights on `s` are nonnegative. -/
theorem det_normalMatrix_nonneg {ι : Type*} {s : Finset ι} {v : ι → R2} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ (normalMatrix s v w).det := by
  rw [det_normalMatrix_eq_sum_triples]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
    Finset.sum_nonneg fun l hl => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hw l hl)) (sq_nonneg _)

/-- Positivity of `(normalMatrix s v w).det` when weights are positive on `s` and `s` contains
three vertices with nonzero `det3Pts`. -/
theorem det_normalMatrix_pos_of_noncollinear {ι : Type*} {s : Finset ι} {v : ι → R2}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hnc : ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, det3Pts (v a) (v b) (v c) ≠ 0) :
    0 < (normalMatrix s v w).det := by
  rw [det_normalMatrix_eq_sum_triples]
  refine mul_pos (by norm_num) ?_
  rcases hnc with ⟨a, ha, b, hb, c, hc, hdet⟩
  have hnonneg : ∀ i ∈ s, 0 ≤ ∑ j ∈ s, ∑ l ∈ s, w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2 :=
    fun i hi => Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun l hl =>
      mul_nonneg (mul_nonneg (mul_nonneg (hw i hi).le (hw j hj).le) (hw l hl).le) (sq_nonneg _)
  have hpos_term :
      0 < w a * w b * w c * det3Pts (v a) (v b) (v c) ^ 2 :=
    mul_pos (mul_pos (mul_pos (hw a ha) (hw b hb)) (hw c hc)) (sq_pos_of_ne_zero hdet)
  have hinner_pos :
      0 < ∑ l ∈ s, w a * w b * w l * det3Pts (v a) (v b) (v l) ^ 2 :=
    Finset.sum_pos' (fun l hl => mul_nonneg
      (mul_nonneg (mul_nonneg (hw a ha).le (hw b hb).le) (hw l hl).le) (sq_nonneg _))
      ⟨c, hc, hpos_term⟩
  have hmid_pos :
      0 < ∑ j ∈ s, ∑ l ∈ s, w a * w j * w l * det3Pts (v a) (v j) (v l) ^ 2 :=
    Finset.sum_pos' (fun j hj => Finset.sum_nonneg fun l hl => mul_nonneg
      (mul_nonneg (mul_nonneg (hw a ha).le (hw j hj).le) (hw l hl).le) (sq_nonneg _))
      ⟨b, hb, hinner_pos⟩
  exact Finset.sum_pos' hnonneg ⟨a, ha, hmid_pos⟩

/-- Positivity of `(normalMatrix s v w).det` when weights are positive on `s` and `s` contains
three non-collinear vertices. -/
theorem det_normalMatrix_pos_of_not_collinear {ι : Type*} {s : Finset ι} {v : ι → R2}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hnc : ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ¬Collinear ℝ ({v a, v b, v c} : Set R2)) :
    0 < (normalMatrix s v w).det := by
  apply det_normalMatrix_pos_of_noncollinear hw
  rcases hnc with ⟨a, ha, b, hb, c, hc, hcol⟩
  exact ⟨a, ha, b, hb, c, hc, (not_collinear_iff_det3Pts_ne_zero _ _ _).mp hcol⟩

/-- Translating all vertices by `vHat` leaves `wlsDenom` (and `(normalMatrix).det`) invariant. -/
theorem wlsDenom_shift_eq {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) (vHat : R2) :
    wlsDenom s (fun j => v j - vHat) w = (normalMatrix s v w).det := by
  rw [← det_normalMatrix_eq_wlsDenom, det_normalMatrix_eq_sum_triples,
    det_normalMatrix_eq_sum_triples]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [det3Pts_sub_eq]

/-- Positivity of the shifted denominator `wlsDenom` under positive weights and three non-collinear
vertices. -/
theorem wlsDenom_shift_pos_of_noncollinear {ι : Type*} {s : Finset ι} {v : ι → R2}
    {w : ι → ℝ} (vHat : R2) (hw : ∀ i ∈ s, 0 < w i)
    (hnc : ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, det3Pts (v a) (v b) (v c) ≠ 0) :
    0 < wlsDenom s (fun j => v j - vHat) w := by
  rw [wlsDenom_shift_eq]
  exact det_normalMatrix_pos_of_noncollinear hw hnc

/-- Positivity of the shifted denominator `wlsDenom` under positive weights and three
`¬Collinear` vertices. -/
theorem wlsDenom_shift_pos_of_not_collinear {ι : Type*} {s : Finset ι} {v : ι → R2}
    {w : ι → ℝ} (vHat : R2) (hw : ∀ i ∈ s, 0 < w i)
    (hnc : ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ¬Collinear ℝ ({v a, v b, v c} : Set R2)) :
    0 < wlsDenom s (fun j => v j - vHat) w := by
  rw [wlsDenom_shift_eq]
  exact det_normalMatrix_pos_of_not_collinear hw hnc

/-! ### Cramer's formula, minimizer uniqueness, and affine reproduction -/

/-- Cramer's formula at the origin: the weighted sum `∑ i ∈ s, wlsAlpha s v w i * z i` equals the
ratio of the `updateCol 0 (normalRhs)` determinant to `(normalMatrix s v w).det`. -/
theorem wlsEval_zero_eq_cramer {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ) :
    wlsEval s v w z 0 =
      ((normalMatrix s v w).updateCol 0 (normalRhs s v w z)).det / (normalMatrix s v w).det := by
  have hv0 : (fun j => v j - (0 : R2)) = v := funext fun j => sub_zero (v j)
  rw [wlsEval_def, hv0]
  simp_rw [wlsAlpha_def]
  have hrhs : normalRhs s v w z =
      fun r : Fin 3 => ∑ i ∈ s, (w i * z i) * ![1, v i 0, v i 1] r := by
    ext r
    exact normalRhs_apply s v w z r
  have hmul : ∀ i, w i * muCoeff s v w i / wlsDenom s v w * z i =
      (w i * z i * muCoeff s v w i) / wlsDenom s v w := fun i => by ring
  simp_rw [hmul]
  rw [det_normalMatrix_eq_wlsDenom, hrhs, det_updateCol_finset_sum, ← Finset.sum_div]
  refine congrArg (· / wlsDenom s v w) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsmul : (fun r : Fin 3 => (w i * z i) * ![1, v i 0, v i 1] r) =
      (w i * z i) • ![1, v i 0, v i 1] := rfl
  rw [hsmul, Matrix.det_updateCol_smul, muCoeff_def]

/-- Shifted Cramer's formula: `wlsEval s v w z vHat` equals the Cramer ratio for the shifted points
`fun j => v j - vHat`. -/
theorem wlsEval_eq_cramer {ι : Type*} (s : Finset ι) (v : ι → R2) (w z : ι → ℝ) (vHat : R2) :
    wlsEval s v w z vHat =
      ((normalMatrix s (fun j => v j - vHat) w).updateCol 0
        (normalRhs s (fun j => v j - vHat) w z)).det /
      (normalMatrix s (fun j => v j - vHat) w).det := by
  have h := wlsEval_zero_eq_cramer s (fun j => v j - vHat) w z
  simpa [wlsEval_def, sub_zero] using h

/-- If `a` is a minimizer of `wlsObjective s v w z` (with nonnegative weights) and
`(normalMatrix s v w).det ≠ 0`, then `affinePolyEval a vHat = wlsEval s v w z vHat`. -/
theorem wlsEval_eq_affinePoly_of_isMinimizer {ι : Type*} {s : Finset ι} {v : ι → R2}
    {w z : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hdet : (normalMatrix s v w).det ≠ 0)
    {a : Fin 3 → ℝ} (ha : ∀ b : Fin 3 → ℝ, wlsObjective s v w z a ≤ wlsObjective s v w z b)
    (vHat : R2) :
    affinePolyEval a vHat = wlsEval s v w z vHat := by
  let a' : Fin 3 → ℝ := ![affinePolyEval a vHat, a 1, a 2]
  have ha'_min : ∀ b' : Fin 3 → ℝ,
      wlsObjective s (fun j => v j - vHat) w z a' ≤
        wlsObjective s (fun j => v j - vHat) w z b' := by
    intro b'
    have hshift_a : wlsObjective s (fun j => v j - vHat) w z a' = wlsObjective s v w z a :=
      wlsObjective_shift s v w z vHat a
    have hshift_b : wlsObjective s (fun j => v j - vHat) w z b' =
        wlsObjective s v w z (shiftCoeffs b' (-vHat)) := by
      rw [← wlsObjective_shift s v w z vHat (shiftCoeffs b' (-vHat))]
      have h2 : ![affinePolyEval (shiftCoeffs b' (-vHat)) vHat,
          shiftCoeffs b' (-vHat) 1, shiftCoeffs b' (-vHat) 2] = b' := by
        ext i
        fin_cases i
        · simp [shiftCoeffs, affinePolyEval_def]
          ring
        · simp [shiftCoeffs]
        · simp [shiftCoeffs]
      rw [h2]
    rw [hshift_a, hshift_b]
    exact ha _
  have hnorm : normalMatrix s (fun j => v j - vHat) w *ᵥ a' =
      normalRhs s (fun j => v j - vHat) w z :=
    (isMinimizer_wlsObjective_iff_normalEq hw a').mp ha'_min
  have hdet' : (normalMatrix s (fun j => v j - vHat) w).det ≠ 0 := by
    rw [det_normalMatrix_eq_wlsDenom, wlsDenom_shift_eq]
    exact hdet
  have hcramer :
      (normalMatrix s (fun j => v j - vHat) w).cramer
          (normalRhs s (fun j => v j - vHat) w z) 0 =
        (normalMatrix s (fun j => v j - vHat) w).det * a' 0 := by
    rw [← hnorm, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.cramer_apply] at hcramer
  rw [wlsEval_eq_cramer]
  have ha'0 : a' 0 = affinePolyEval a vHat := rfl
  rw [← ha'0]
  field_simp [hdet']
  linarith

/-- When `(normalMatrix s v w).det ≠ 0` and all weights on `s` are nonnegative, there is a unique
minimizer of `wlsObjective s v w z`. -/
theorem existsUnique_isMinimizer_wlsObjective {ι : Type*} {s : Finset ι} {v : ι → R2}
    {w z : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hdet : (normalMatrix s v w).det ≠ 0) :
    ∃! a : Fin 3 → ℝ, ∀ b : Fin 3 → ℝ, wlsObjective s v w z a ≤ wlsObjective s v w z b := by
  let d := (normalMatrix s v w).det
  let a : Fin 3 → ℝ := d⁻¹ • (normalMatrix s v w).cramer (normalRhs s v w z)
  have hnorm : normalMatrix s v w *ᵥ a = normalRhs s v w z := by
    dsimp [a, d]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  refine ⟨a, (isMinimizer_wlsObjective_iff_normalEq hw a).mpr hnorm, fun b hb => ?_⟩
  have hnorm_b : normalMatrix s v w *ᵥ b = normalRhs s v w z :=
    (isMinimizer_wlsObjective_iff_normalEq hw b).mp hb
  have hdiff : normalMatrix s v w *ᵥ (b - a) = 0 := by
    rw [Matrix.mulVec_sub, hnorm_b, hnorm, sub_self]
  by_contra hne
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨b - a, sub_ne_zero.mpr hne, hdiff⟩)

/-- Partition of unity: whenever `wlsDenom s v w ≠ 0`, the weights `wlsAlpha s v w i` sum to 1. -/
theorem sum_wlsAlpha_eq_one {ι : Type*} {s : Finset ι} {v : ι → R2} {w : ι → ℝ}
    (hden : wlsDenom s v w ≠ 0) :
    ∑ i ∈ s, wlsAlpha s v w i = 1 := by
  simp only [wlsAlpha_def]
  rw [← Finset.sum_div, ← wlsDenom_def, div_self hden]

/-- Linear polynomial reproduction: if `(normalMatrix s v w).det ≠ 0`, weights are nonnegative,
and `z i = affinePolyEval p (v i)` for all `i ∈ s`, then
`wlsEval s v w z vHat = affinePolyEval p vHat`. -/
theorem wlsEval_affine_reproduction {ι : Type*} {s : Finset ι} {v : ι → R2} {w z : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hdet : (normalMatrix s v w).det ≠ 0) (p : Fin 3 → ℝ)
    (hz : ∀ i ∈ s, z i = affinePolyEval p (v i)) (vHat : R2) :
    wlsEval s v w z vHat = affinePolyEval p vHat := by
  have hp_min : ∀ b : Fin 3 → ℝ, wlsObjective s v w z p ≤ wlsObjective s v w z b := by
    intro b
    have hp0 : wlsObjective s v w z p = 0 := by
      rw [wlsObjective_def]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hz i hi, sub_self, sq, zero_mul, mul_zero]
    rw [hp0]
    exact wlsObjective_nonneg hw b
  exact (wlsEval_eq_affinePoly_of_isMinimizer hw hdet hp_min vHat).symm

/-! ### Balanced first-moment simplification, 0-homogeneity, and negative-weight witness -/

/-- When the weighted first moments vanish, `muCoeff s v w j` is independent of `j` and equals
the determinant of the $2 \times 2$ second-moment submatrix. -/
theorem muCoeff_eq_of_firstMoment_zero {ι : Type*} {s : Finset ι} {v : ι → R2} {w : ι → ℝ}
    (hx : ∑ i ∈ s, w i * v i 0 = 0) (hy : ∑ i ∈ s, w i * v i 1 = 0) (j : ι) :
    muCoeff s v w j =
      (∑ i ∈ s, w i * v i 0 ^ 2) * (∑ i ∈ s, w i * v i 1 ^ 2) -
        (∑ i ∈ s, w i * v i 0 * v i 1) ^ 2 := by
  rw [muCoeff_def, Matrix.det_fin_three]
  have h00 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 0 0 = 1 := by simp
  have h10 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 1 0 = v j 0 := by simp
  have h20 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 2 0 = v j 1 := by simp
  have h01 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 0 1 = 0 := by
    simp [Matrix.updateCol_ne, normalMatrix_def, hx]
  have h02 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 0 2 = 0 := by
    simp [Matrix.updateCol_ne, normalMatrix_def, hy]
  have h11 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 1 1 =
      ∑ i ∈ s, w i * v i 0 ^ 2 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  have h12 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 1 2 =
      ∑ i ∈ s, w i * v i 0 * v i 1 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  have h21 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 2 1 =
      ∑ i ∈ s, w i * v i 0 * v i 1 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  have h22 : ((normalMatrix s v w).updateCol 0 ![1, v j 0, v j 1]) 2 2 =
      ∑ i ∈ s, w i * v i 1 ^ 2 := by
    simp [Matrix.updateCol_ne, normalMatrix_def]
  rw [h00, h10, h20, h01, h02, h11, h12, h21, h22]
  ring

/-- When the weighted first moments vanish and `wlsDenom s v w ≠ 0`, each `wlsAlpha s v w i`
reduces to `w i / ∑ j ∈ s, w j` (Shepard-type weights). -/
theorem wlsAlpha_eq_div_sum_of_firstMoment_zero {ι : Type*} {s : Finset ι} {v : ι → R2}
    {w : ι → ℝ} (hx : ∑ i ∈ s, w i * v i 0 = 0) (hy : ∑ i ∈ s, w i * v i 1 = 0)
    (hden : wlsDenom s v w ≠ 0) (i : ι) :
    wlsAlpha s v w i = w i / ∑ j ∈ s, w j := by
  set M := (∑ k ∈ s, w k * v k 0 ^ 2) * (∑ k ∈ s, w k * v k 1 ^ 2) -
    (∑ k ∈ s, w k * v k 0 * v k 1) ^ 2
  have hmu : ∀ j, muCoeff s v w j = M := fun j => muCoeff_eq_of_firstMoment_zero hx hy j
  have hden_eq : wlsDenom s v w = (∑ j ∈ s, w j) * M := by
    rw [wlsDenom_def]
    simp_rw [hmu]
    rw [← Finset.sum_mul]
  have hM : M ≠ 0 := by
    intro hM0
    apply hden
    rw [hden_eq, hM0, mul_zero]
  rw [wlsAlpha_def, hmu i, hden_eq]
  exact mul_div_mul_right (w i) (∑ j ∈ s, w j) hM

/-- Scaling all vertices by `h` scales `muCoeff` by `h ^ 4`. -/
theorem muCoeff_homog_scale {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ)
    (h : ℝ) (j : ι) :
    muCoeff s (fun i => h • v i) w j = h ^ 4 * muCoeff s v w j := by
  rw [muCoeff_eq_half_sum, muCoeff_eq_half_sum]
  calc
    (1 / 2 : ℝ) * ∑ i ∈ s, ∑ l ∈ s,
        w i * w l * det2Pts (h • v i) (h • v l) * det3Pts (h • v j) (h • v i) (h • v l)
      = (1 / 2 : ℝ) * ∑ i ∈ s, ∑ l ∈ s,
          h ^ 4 * (w i * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [det2Pts_smul_smul, det3Pts_smul]
        ring
    _ = h ^ 4 * ((1 / 2 : ℝ) * ∑ i ∈ s, ∑ l ∈ s,
          w i * w l * det2Pts (v i) (v l) * det3Pts (v j) (v i) (v l)) := by
        simp only [← Finset.mul_sum]
        ring

/-- Scaling all vertices by `h` scales `(normalMatrix s v w).det` by `h ^ 4`. -/
theorem det_normalMatrix_homog_scale {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ)
    (h : ℝ) :
    (normalMatrix s (fun i => h • v i) w).det = h ^ 4 * (normalMatrix s v w).det := by
  rw [det_normalMatrix_eq_sum_triples, det_normalMatrix_eq_sum_triples]
  calc
    (1 / 6 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s,
        w i * w j * w l * det3Pts (h • v i) (h • v j) (h • v l) ^ 2
      = (1 / 6 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s,
          h ^ 4 * (w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [det3Pts_smul]
        ring
    _ = h ^ 4 * ((1 / 6 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s,
          w i * w j * w l * det3Pts (v i) (v j) (v l) ^ 2) := by
        simp only [← Finset.mul_sum]
        ring

/-- Scaling all vertices by `h` scales `wlsDenom` by `h ^ 4`. -/
theorem wlsDenom_homog_scale {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ) (h : ℝ) :
    wlsDenom s (fun i => h • v i) w = h ^ 4 * wlsDenom s v w := by
  rw [← det_normalMatrix_eq_wlsDenom, ← det_normalMatrix_eq_wlsDenom]
  exact det_normalMatrix_homog_scale s v w h

/-- `0`-homogeneity of the subdivision weights `wlsAlpha` under nonzero vertex scaling. -/
theorem wlsAlpha_homog_scale {ι : Type*} (s : Finset ι) (v : ι → R2) (w : ι → ℝ)
    {h : ℝ} (hh : h ≠ 0) (i : ι) :
    wlsAlpha s (fun j => h • v j) w i = wlsAlpha s v w i := by
  rw [wlsAlpha_def, wlsAlpha_def, muCoeff_homog_scale, wlsDenom_homog_scale]
  have hh4 : h ^ 4 ≠ 0 := pow_ne_zero 4 hh
  have hnum : w i * (h ^ 4 * muCoeff s v w i) = h ^ 4 * (w i * muCoeff s v w i) := by ring
  rw [hnum]
  exact mul_div_mul_left (w i * muCoeff s v w i) (wlsDenom s v w) hh4

/-- Explicit $7$-point stencil with constant weights $w_i = 1$ whose normal matrix determinant
is $1025$ and whose fifth weight $\alpha_4 = -16 / 1025$ is strictly negative. -/
theorem negative_weights_witness :
    let v : Fin 7 → R2 :=
      ![mkR2 (-4) 1, mkR2 (-3) 1, mkR2 (-2) 1, mkR2 (-1) 1,
        mkR2 4 1, mkR2 0 0, mkR2 3 (-1)]
    let w : Fin 7 → ℝ := fun _ => 1
    (normalMatrix Finset.univ v w).det = 1025 ∧
      wlsAlpha Finset.univ v w ⟨4, by decide⟩ = -(16 / 1025) ∧
      wlsAlpha Finset.univ v w ⟨4, by decide⟩ < 0 := by
  intro v w
  have hm : normalMatrix Finset.univ v w =
      Matrix.of ![![7, -3, 4], ![-3, 55, -9], ![4, -9, 6]] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      dsimp [normalMatrix, v, w] <;>
      simp [Fin.sum_univ_succ] <;>
      norm_num
  have hdet : (normalMatrix Finset.univ v w).det = 1025 := by
    rw [hm, Matrix.det_fin_three]
    norm_num
  have hmu4 : muCoeff Finset.univ v w ⟨4, by decide⟩ = -16 := by
    rw [muCoeff_def, hm, Matrix.det_fin_three]
    simp [v]
    norm_num
  have hden : wlsDenom Finset.univ v w = 1025 := by
    rw [← det_normalMatrix_eq_wlsDenom, hdet]
  have halpha4 : wlsAlpha Finset.univ v w ⟨4, by decide⟩ = -(16 / 1025) := by
    rw [wlsAlpha_def, hmu4, hden]
    simp [w]
    ring
  refine ⟨hdet, halpha4, ?_⟩
  rw [halpha4]
  norm_num

end Papers.arxiv_2507_18976
