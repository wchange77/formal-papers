module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi,
   "Data-driven discovery of polynomial ODEs with provably bounded solutions", arXiv:2604.26933v1,
   https://arxiv.org/abs/2604.26933v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AbsorbingSet
public import PaperLib.Optimization.SumOfSquares.ClosedCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Optimizing Polynomial Lyapunov Functions for Polynomial ODEs

Formalization of Section 2.2 ("Optimizing polynomial Lyapunov functions for polynomial ODEs") of
Albert Alcalde and Giovanni Fantuzzi, *Data-driven discovery of polynomial ODEs with provably
bounded solutions* (`arXiv:2604.26933`), proved in Lean with standard axioms:

1. **Polynomial evaluations on Euclidean space**: `polyScalarEval` and `polyVectorFieldEval`,
   smoothness `ContDiff ℝ ⊤`, explicit Fréchet derivatives via formal partial derivatives, and
   `LocallyLipschitzOn Set.univ` for polynomial vector fields.
2. **Formal Lie derivative and gradient identity**: `lieDerivPoly` ($\langle f, \nabla v \rangle$),
   total-degree bound `d_v + d_f - 1`, and the Hilbert-space inner-product bridge
   `⟪polyVectorFieldEval f x, ∇ (polyScalarEval v) x⟫_ℝ = eval (fun j ↦ x j) (lieDerivPoly f v)`.
3. **Quadratic coercive lower-bound polynomial**: `quadPenaltyPoly` representing
   $\|\Lambda x + \mu\|^2$, its Euclidean evaluation identity, total-degree bound `≤ 2`, SOS
   membership `IsBoundedDegreeSOS 1`, and coercivity transfer when `IsUnit Λ`.
4. **Nonnegativity and SOS Lyapunov optimization problems**: `IsFeasibleLyapNonneg` and
   `IsFeasibleLyapSOS`, inclusion of SOS-feasible pairs into nonnegative-feasible pairs (and the
   corresponding `sInf` relaxation bound), coercivity, and existence of compact absorbing sublevel
   sets (`ODE.IsAbsorbingSet`).
5. **Lossless nonlinearities**: if `polyScalarEval v` is coercive and satisfies the dissipative
   Lyapunov inequality for `0 < α`, then `lieDerivPoly f v` has even total degree; consequently,
   when `d_f` and `d_v` are even, the leading homogeneous parts `h_f` and `h_v` satisfy
   `lieDerivPoly h_f h_v = 0`—both under general nonnegativity and directly under the bounded-degree
   SOS constraint.
6. **Active and sharpness `Fin 2` witnesses**: linear damped field `(-X 0, -X 1)` with quadratic
   Lyapunov function `X 0 ^ 2 + X 1 ^ 2` yielding `{0}` as a compact absorbing set, nonlinear
   lossless quadratic field `(-X 0 + X 0 * X 1, -X 1 - X 0 ^ 2)` with degree-2 lossless vanishing,
   and an odd-degree counterexample `(X 0 ^ 2, 0)` where feasibility fails.

## Main declarations

* `polyScalarEval`, `polyScalarEval_def`, `polyScalarEval_apply`, `contDiff_polyScalarEval`,
  `hasFDerivAt_polyScalarEval`.
* `polyVectorFieldEval`, `polyVectorFieldEval_def`, `polyVectorFieldEval_apply`,
  `contDiff_polyVectorFieldEval`, `locallyLipschitzOn_polyVectorFieldEval`.
* `lieDerivPoly`, `lieDerivPoly_def`, `eval_lieDerivPoly`, `totalDegree_lieDerivPoly_le`,
  `inner_polyVectorFieldEval_gradient_polyScalarEval`.
* `quadPenaltyPoly`, `quadPenaltyPoly_def`, `eval_quadPenaltyPoly_eq_norm_sq`,
  `quadPenaltyPoly_totalDegree_le`, `isBoundedDegreeSOS_quadPenaltyPoly`,
  `isCoercive_polyScalarEval_of_quadPenaltyPoly_le`.
* `IsFeasibleLyapNonneg`, `isFeasibleLyapNonneg_def`, `isFeasibleLyapNonneg_iff`,
  `IsFeasibleLyapSOS`, `isFeasibleLyapSOS_def`, `isFeasibleLyapSOS_iff`,
  `IsFeasibleLyapSOS.to_nonneg`, `sInf_abs_nonneg_le_sInf_abs_sos`,
  `IsFeasibleLyapNonneg.isCoercive`, `IsFeasibleLyapNonneg.isAbsorbingSet`,
  `IsFeasibleLyapSOS.isCoercive`, `IsFeasibleLyapSOS.isAbsorbingSet`.
* `even_totalDegree_lieDerivPoly_of_coercive_dissipative`,
  `lieDerivPoly_leadingHom_eq_zero_of_even`, `lossless_nonlinearity_of_feasibleLyapSOS`,
  `lossless_nonlinearity_of_feasibleLyapNonneg`.
* `witnessLinearField2`, `witnessQuadraticLyap2`, `isFeasibleLyapSOS_witnessLinear2`,
  `isAbsorbingSet_witnessLinear2`, `witnessLosslessField2`, `isFeasibleLyapSOS_witnessLossless2`,
  `isAbsorbingSet_witnessLossless2`, `witnessLossless2_leadingHom`,
  `not_isFeasibleLyapNonneg_odd_witness`.

## Source correspondence

Corresponds to `sections/02-methods.tex`
(`\label{ss:model-based-lyap}`):
- `\label{e:lyap-opt-1}`: `IsFeasibleLyapNonneg`, `quadPenaltyPoly`,
  `IsFeasibleLyapNonneg.isCoercive`, `IsFeasibleLyapNonneg.isAbsorbingSet`.
- `\label{e:lyap-opt-sos}`: `IsFeasibleLyapSOS`, `IsFeasibleLyapSOS.to_nonneg`,
  `sInf_abs_nonneg_le_sInf_abs_sos`, `IsFeasibleLyapSOS.isAbsorbingSet`.
- `\label{rem:lossless-nnl}`: `even_totalDegree_lieDerivPoly_of_coercive_dissipative`,
  `lieDerivPoly_leadingHom_eq_zero_of_even`, `lossless_nonlinearity_of_feasibleLyapSOS`,
  `lossless_nonlinearity_of_feasibleLyapNonneg`.

-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2604_26933

/-! ## 1. Polynomial Evaluations, Smoothness, and Local Lipschitzness -/

section PolyEval

/-- Evaluate a real multivariate polynomial `v : MvPolynomial (Fin n) ℝ` at a point
`x : EuclideanSpace ℝ (Fin n)` via its coordinate vector `fun i ↦ x i`. -/
noncomputable def polyScalarEval {n : ℕ} (v : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  eval (fun i ↦ x i) v

/-- Definitional formula for `polyScalarEval`. -/
theorem polyScalarEval_def {n : ℕ} (v : MvPolynomial (Fin n) ℝ) :
    polyScalarEval v = fun x ↦ eval (fun i ↦ x i) v := rfl

/-- Pointwise evaluation formula for `polyScalarEval`. -/
@[simp, grind =]
theorem polyScalarEval_apply {n : ℕ} (v : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyScalarEval v x = eval (fun i ↦ x i) v := rfl

/-- Evaluate a polynomial vector field `f : Fin n → MvPolynomial (Fin n) ℝ` at
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyVectorFieldEval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ eval (fun j ↦ x j) (f i))

/-- Definitional formula for `polyVectorFieldEval`. -/
theorem polyVectorFieldEval_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    polyVectorFieldEval f = fun x ↦ WithLp.toLp 2 (fun i ↦ eval (fun j ↦ x j) (f i)) := rfl

/-- Pointwise formula for `polyVectorFieldEval`. -/
@[simp, grind =]
theorem polyVectorFieldEval_apply {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyVectorFieldEval f x = WithLp.toLp 2 (fun i ↦ eval (fun j ↦ x j) (f i)) := rfl

/-- Coordinate formula for `polyVectorFieldEval`. -/
theorem polyVectorFieldEval_coord {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    polyVectorFieldEval f x i = eval (fun j ↦ x j) (f i) := rfl

/-- Every polynomial scalar function `polyScalarEval v` is infinitely differentiable (`C^∞`) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_polyScalarEval {n : ℕ} (v : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (polyScalarEval v) := by
  have han : AnalyticOnNhd ℝ (polyScalarEval v) Set.univ :=
    AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap v
  exact han.contDiff

/-- Explicit Fréchet derivative of `polyScalarEval v` at `x : EuclideanSpace ℝ (Fin n)` in terms
of the formal partial derivatives `pderiv j v` and coordinate projections
`EuclideanSpace.proj j`. -/
theorem hasFDerivAt_polyScalarEval {n : ℕ} (v : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (polyScalarEval v)
      (∑ j : Fin n, eval (fun i ↦ x i) (pderiv j v) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have hcomp := (v.hasFDerivAt_eval (EuclideanSpace.equiv (Fin n) ℝ x)).comp x
    (EuclideanSpace.equiv (Fin n) ℝ).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Every polynomial vector field `polyVectorFieldEval f` is infinitely differentiable (`C^∞`) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_polyVectorFieldEval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (polyVectorFieldEval f) := by
  have hpi : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin n ↦
      polyScalarEval (f i) x) :=
    contDiff_pi.mpr fun i ↦ contDiff_polyScalarEval (f i)
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp hpi

/-- Every polynomial vector field `polyVectorFieldEval f` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_polyVectorFieldEval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    LocallyLipschitzOn Set.univ (polyVectorFieldEval f) :=
  ((contDiff_polyVectorFieldEval f).of_le le_top).locallyLipschitz.locallyLipschitzOn

end PolyEval

/-! ## 2. Formal Lie Derivative and Gradient Inner-Product Identity -/

section LieDeriv

/-- The formal polynomial Lie derivative `∑ i, f i * pderiv i v` representing
`⟨f(x), ∇v(x)⟩` for a polynomial vector field `f` and polynomial `v`. -/
noncomputable def lieDerivPoly {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (v : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, f i * pderiv i v

/-- Definitional formula for `lieDerivPoly`. -/
theorem lieDerivPoly_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (v : MvPolynomial (Fin n) ℝ) :
    lieDerivPoly f v = ∑ i : Fin n, f i * pderiv i v := rfl

/-- Pointwise evaluation formula for `lieDerivPoly`. -/
@[simp, grind =]
theorem eval_lieDerivPoly {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (v : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (lieDerivPoly f v) = ∑ i : Fin n, eval x (f i) * eval x (pderiv i v) := by
  simp [lieDerivPoly_def]

private lemma totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (i : σ)
    (v : MvPolynomial σ R) :
    (pderiv i v).totalDegree ≤ v.totalDegree - 1 := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  have hcs : (pderiv i v).coeff s ≠ 0 := mem_support_iff.mp hs
  rw [coeff_pderiv] at hcs
  have hv_coeff : v.coeff (s + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hcs
  have hv_le : (s + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ v.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hv_coeff)
  have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = (s.sum fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl]
  omega

/-- Total-degree bound for the polynomial Lie derivative: if `v.totalDegree ≤ d_v` and
`(f i).totalDegree ≤ d_f` for all `i`, then `(lieDerivPoly f v).totalDegree ≤ d_v + d_f - 1`. -/
theorem totalDegree_lieDerivPoly_le {n d_v d_f : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {v : MvPolynomial (Fin n) ℝ}
    (hv : v.totalDegree ≤ d_v) (hf : ∀ i, (f i).totalDegree ≤ d_f) :
    (lieDerivPoly f v).totalDegree ≤ d_v + d_f - 1 := by
  rw [lieDerivPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  by_cases hdv : d_v = 0
  · subst hdv
    have hv0 : v.totalDegree = 0 := Nat.eq_zero_of_le_zero hv
    have hvC : v = C (v.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hv0
    rw [hvC, pderiv_C, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · calc (f i * pderiv i v).totalDegree
        ≤ (f i).totalDegree + (pderiv i v).totalDegree := totalDegree_mul _ _
      _ ≤ d_f + (v.totalDegree - 1) := Nat.add_le_add (hf i) (totalDegree_pderiv_le i v)
      _ ≤ d_v + d_f - 1 := by omega

/-- Gradient–Lie derivative identity on `EuclideanSpace ℝ (Fin n)`:
`⟪polyVectorFieldEval f x, ∇ (polyScalarEval v) x⟫_ℝ = eval (fun j ↦ x j) (lieDerivPoly f v)`. -/
theorem inner_polyVectorFieldEval_gradient_polyScalarEval {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (v : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪polyVectorFieldEval f x, ∇ (polyScalarEval v) x⟫_ℝ =
      eval (fun j ↦ x j) (lieDerivPoly f v) := by
  rw [ODE.inner_gradient_eq_fderiv_apply (hasFDerivAt_polyScalarEval v x)]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, eval_lieDerivPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyVectorFieldEval_coord, mul_comm]

end LieDeriv

/-! ## 3. Affine Quadratic Coercivity Lower Bound Polynomial -/

section QuadPenalty

/-- The quadratic penalty polynomial `∑ i, (∑ j, Λ i j * X j + μ i) ^ 2` representing
`‖Λ x + μ‖ ^ 2`. -/
noncomputable def quadPenaltyPoly {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, (∑ j : Fin n, C (Λ i j) * X j + C (μ i)) ^ 2

/-- Definitional formula for `quadPenaltyPoly`. -/
theorem quadPenaltyPoly_def {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) :
    quadPenaltyPoly Λ μ = ∑ i : Fin n, (∑ j : Fin n, C (Λ i j) * X j + C (μ i)) ^ 2 := rfl

/-- Evaluating `quadPenaltyPoly Λ μ` at `x : Fin n → ℝ` gives `‖WithLp.toLp 2 (Λ *ᵥ x + μ)‖ ^ 2`.
-/
theorem eval_quadPenaltyPoly_eq_norm_sq {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (μ x : Fin n → ℝ) :
    eval x (quadPenaltyPoly Λ μ) = ‖WithLp.toLp 2 (Λ *ᵥ x + μ)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, quadPenaltyPoly_def]
  simp only [map_sum, map_pow, map_add, map_mul, eval_C, eval_X, Pi.add_apply, Matrix.mulVec,
    dotProduct]

/-- The quadratic penalty polynomial has total degree at most `2`. -/
theorem quadPenaltyPoly_totalDegree_le {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) :
    (quadPenaltyPoly Λ μ).totalDegree ≤ 2 := by
  rw [quadPenaltyPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine (totalDegree_pow _ 2).trans ?_
  have hlin : (∑ j : Fin n, C (Λ i j) * X j + C (μ i)).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  omega

/-- The quadratic penalty polynomial is a bounded-degree sum of squares of half-degree at most
`1`. -/
theorem isBoundedDegreeSOS_quadPenaltyPoly {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) :
    IsBoundedDegreeSOS 1 (quadPenaltyPoly Λ μ) := by
  rw [quadPenaltyPoly_def]
  refine IsBoundedDegreeSOS.sum fun i _ ↦ isBoundedDegreeSOS_sq ?_
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

private noncomputable def continuousLinearEquivOfIsUnitMatrix {n : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let u := hΛ.unit
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x ↦ (u : Matrix (Fin n) (Fin n) ℝ) *ᵥ x
      map_add' := fun x y ↦ Matrix.mulVec_add _ x y
      map_smul' := fun r x ↦ Matrix.mulVec_smul _ r x
      invFun := fun y ↦ (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y
      left_inv := fun x ↦ by
        dsimp
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        dsimp
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }
  let eEucl : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans
      (e.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)
  { toLinearEquiv := eEucl
    continuous_toFun := eEucl.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := eEucl.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Any polynomial `v` bounded below by `quadPenaltyPoly Λ μ` with invertible `Λ` defines a
norm-coercive function `polyScalarEval v` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isCoercive_polyScalarEval_of_quadPenaltyPoly_le {n : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {v : MvPolynomial (Fin n) ℝ}
    (hΛ : IsUnit Λ) (hle : ∀ x : Fin n → ℝ, eval x (quadPenaltyPoly Λ μ) ≤ eval x v) :
    ODE.IsCoercive (polyScalarEval v) := by
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    continuousLinearEquivOfIsUnitMatrix hΛ
  let μVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 μ
  have hcoercQuad : ODE.IsCoercive (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖L x + μVec‖ ^ 2) :=
    ODE.isCoercive_norm_sq_add_const_of_continuousLinearEquiv L μVec
  refine hcoercQuad.of_le fun x ↦ ?_
  have hL : L x + μVec = WithLp.toLp 2 (Λ *ᵥ (fun i ↦ x i) + μ) := by
    ext i
    simp [L, continuousLinearEquivOfIsUnitMatrix, μVec, Matrix.mulVec, dotProduct]
  rw [hL, ← eval_quadPenaltyPoly_eq_norm_sq Λ μ (fun i ↦ x i), polyScalarEval_apply]
  exact hle (fun i ↦ x i)

end QuadPenalty

/-! ## 4. Nonnegativity and SOS Lyapunov Optimization Problems -/

section LyapunovOpt

/-- Feasibility predicate for the nonnegativity-constrained polynomial Lyapunov optimization
problem: `v` has degree at most `d_v`, dominates `quadPenaltyPoly Λ μ` everywhere, and satisfies
the polynomial Lyapunov inequality `0 ≤ b - v(x) - α * lieDerivPoly f v x`. -/
def IsFeasibleLyapNonneg {n : ℕ} (α : ℝ) (d_v : ℕ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (v : MvPolynomial (Fin n) ℝ) (b : ℝ) : Prop :=
  v.totalDegree ≤ d_v ∧
    (∀ x : Fin n → ℝ, 0 ≤ eval x (v - quadPenaltyPoly Λ μ)) ∧
    (∀ x : Fin n → ℝ, 0 ≤ eval x (C b - v - C α * lieDerivPoly f v))

/-- Definitional formula for `IsFeasibleLyapNonneg`. -/
theorem isFeasibleLyapNonneg_def {n : ℕ} (α : ℝ) (d_v : ℕ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (v : MvPolynomial (Fin n) ℝ) (b : ℝ) :
    IsFeasibleLyapNonneg α d_v Λ μ f v b =
      (v.totalDegree ≤ d_v ∧
        (∀ x : Fin n → ℝ, 0 ≤ eval x (v - quadPenaltyPoly Λ μ)) ∧
        (∀ x : Fin n → ℝ, 0 ≤ eval x (C b - v - C α * lieDerivPoly f v))) := rfl

/-- Characterization of `IsFeasibleLyapNonneg`. -/
@[grind =]
theorem isFeasibleLyapNonneg_iff {n : ℕ} {α : ℝ} {d_v : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {v : MvPolynomial (Fin n) ℝ} {b : ℝ} :
    IsFeasibleLyapNonneg α d_v Λ μ f v b ↔
      v.totalDegree ≤ d_v ∧
        (∀ x : Fin n → ℝ, 0 ≤ eval x (v - quadPenaltyPoly Λ μ)) ∧
        (∀ x : Fin n → ℝ, 0 ≤ eval x (C b - v - C α * lieDerivPoly f v)) := Iff.rfl

/-- Feasibility predicate for the SOS strengthening of the polynomial Lyapunov optimization
problem: `v` has degree at most `d_v`, `v - quadPenaltyPoly Λ μ` belongs to the bounded-degree
SOS cone of half-degree `d_v / 2`, and `C b - v - C α * lieDerivPoly f v` belongs to the
bounded-degree SOS cone of half-degree `(d_v + d_f - 1) / 2`. -/
def IsFeasibleLyapSOS {n : ℕ} (α : ℝ) (d_v d_f : ℕ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (v : MvPolynomial (Fin n) ℝ) (b : ℝ) : Prop :=
  v.totalDegree ≤ d_v ∧
    IsBoundedDegreeSOS (d_v / 2) (v - quadPenaltyPoly Λ μ) ∧
    IsBoundedDegreeSOS ((d_v + d_f - 1) / 2) (C b - v - C α * lieDerivPoly f v)

/-- Definitional formula for `IsFeasibleLyapSOS`. -/
theorem isFeasibleLyapSOS_def {n : ℕ} (α : ℝ) (d_v d_f : ℕ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (v : MvPolynomial (Fin n) ℝ) (b : ℝ) :
    IsFeasibleLyapSOS α d_v d_f Λ μ f v b =
      (v.totalDegree ≤ d_v ∧
        IsBoundedDegreeSOS (d_v / 2) (v - quadPenaltyPoly Λ μ) ∧
        IsBoundedDegreeSOS ((d_v + d_f - 1) / 2)
          (C b - v - C α * lieDerivPoly f v)) := rfl

/-- Characterization of `IsFeasibleLyapSOS`. -/
@[grind =]
theorem isFeasibleLyapSOS_iff {n : ℕ} {α : ℝ} {d_v d_f : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {v : MvPolynomial (Fin n) ℝ} {b : ℝ} :
    IsFeasibleLyapSOS α d_v d_f Λ μ f v b ↔
      v.totalDegree ≤ d_v ∧
        IsBoundedDegreeSOS (d_v / 2) (v - quadPenaltyPoly Λ μ) ∧
        IsBoundedDegreeSOS ((d_v + d_f - 1) / 2)
          (C b - v - C α * lieDerivPoly f v) := Iff.rfl

/-- Equivalent `IsSumSq` plus degree-bound characterization of `IsFeasibleLyapSOS`. -/
theorem isFeasibleLyapSOS_iff_isSumSq {n : ℕ} {α : ℝ} {d_v d_f : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {v : MvPolynomial (Fin n) ℝ} {b : ℝ} :
    IsFeasibleLyapSOS α d_v d_f Λ μ f v b ↔
      v.totalDegree ≤ d_v ∧
        (IsSumSq (v - quadPenaltyPoly Λ μ) ∧ (v - quadPenaltyPoly Λ μ).totalDegree ≤ d_v) ∧
        (IsSumSq (C b - v - C α * lieDerivPoly f v) ∧
          (C b - v - C α * lieDerivPoly f v).totalDegree ≤ d_v + d_f - 1) := by
  simp only [isFeasibleLyapSOS_iff, isBoundedDegreeSOS_div_two_iff_isSumSq_and_totalDegree_le]

/-- Every SOS-feasible pair `(v, b)` is feasible for the nonnegativity problem. -/
theorem IsFeasibleLyapSOS.to_nonneg {n : ℕ} {α : ℝ} {d_v d_f : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {v : MvPolynomial (Fin n) ℝ} {b : ℝ}
    (h : IsFeasibleLyapSOS α d_v d_f Λ μ f v b) :
    IsFeasibleLyapNonneg α d_v Λ μ f v b :=
  ⟨h.1, fun x ↦ h.2.1.eval_nonneg x, fun x ↦ h.2.2.eval_nonneg x⟩

/-- Whenever the SOS strengthening is feasible, its optimal objective value `sInf` of `|b|` is an
upper bound on the optimal objective value of the nonnegativity relaxation. -/
theorem sInf_abs_nonneg_le_sInf_abs_sos {n : ℕ} {α : ℝ} {d_v d_f : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    (hfeas : ∃ v b, IsFeasibleLyapSOS α d_v d_f Λ μ f v b) :
    sInf {r : ℝ | ∃ v b, IsFeasibleLyapNonneg α d_v Λ μ f v b ∧ r = |b|} ≤
      sInf {r : ℝ | ∃ v b, IsFeasibleLyapSOS α d_v d_f Λ μ f v b ∧ r = |b|} := by
  obtain ⟨v₀, b₀, h₀⟩ := hfeas
  refine csInf_le_csInf ⟨0, by rintro _ ⟨_, b, _, rfl⟩; exact abs_nonneg b⟩
    ⟨|b₀|, v₀, b₀, h₀, rfl⟩ ?_
  rintro r ⟨v, b, hv, rfl⟩
  exact ⟨v, b, hv.to_nonneg, rfl⟩

/-- Any feasible Lyapunov polynomial `v` for the nonnegativity problem with invertible `Λ`
induces a norm-coercive function `polyScalarEval v`. -/
theorem IsFeasibleLyapNonneg.isCoercive {n : ℕ} {α : ℝ} {d_v : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {v : MvPolynomial (Fin n) ℝ} {b : ℝ}
    (hΛ : IsUnit Λ) (hfeas : IsFeasibleLyapNonneg α d_v Λ μ f v b) :
    ODE.IsCoercive (polyScalarEval v) := by
  refine isCoercive_polyScalarEval_of_quadPenaltyPoly_le (μ := μ) hΛ fun x ↦ ?_
  have hx := hfeas.2.1 x
  rw [map_sub] at hx
  linarith

/-- Any feasible Lyapunov polynomial `v` for the SOS strengthening with invertible `Λ` induces a
norm-coercive function `polyScalarEval v`. -/
theorem IsFeasibleLyapSOS.isCoercive {n : ℕ} {α : ℝ} {d_v d_f : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {v : MvPolynomial (Fin n) ℝ} {b : ℝ}
    (hΛ : IsUnit Λ) (hfeas : IsFeasibleLyapSOS α d_v d_f Λ μ f v b) :
    ODE.IsCoercive (polyScalarEval v) :=
  hfeas.to_nonneg.isCoercive hΛ

/-- Any feasible pair `(v, b)` for the nonnegativity problem with invertible `Λ` and `0 < α`
yields a compact absorbing set `{x | polyScalarEval v x ≤ b}` for the polynomial ODE
`polyVectorFieldEval f`. -/
theorem IsFeasibleLyapNonneg.isAbsorbingSet {n : ℕ} {α : ℝ} {d_v : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {v : MvPolynomial (Fin n) ℝ} {b : ℝ}
    (hΛ : IsUnit Λ) (hα : 0 < α) (hfeas : IsFeasibleLyapNonneg α d_v Λ μ f v b) :
    ODE.IsAbsorbingSet (polyVectorFieldEval f)
      {x : EuclideanSpace ℝ (Fin n) | polyScalarEval v x ≤ b} := by
  refine ODE.isAbsorbingSet_sublevel_of_lyapunov (locallyLipschitzOn_polyVectorFieldEval f)
    (hfeas.isCoercive hΛ) (hasFDerivAt_polyScalarEval v) hα fun z ↦ ?_
  rw [inner_polyVectorFieldEval_gradient_polyScalarEval, polyScalarEval_apply]
  have hz := hfeas.2.2 (fun i ↦ z i)
  simpa only [map_sub, map_mul, eval_C] using hz

/-- Any feasible pair `(v, b)` for the SOS strengthening with invertible `Λ` and `0 < α` yields a
compact absorbing set `{x | polyScalarEval v x ≤ b}` for `polyVectorFieldEval f`. -/
theorem IsFeasibleLyapSOS.isAbsorbingSet {n : ℕ} {α : ℝ} {d_v d_f : ℕ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {v : MvPolynomial (Fin n) ℝ} {b : ℝ}
    (hΛ : IsUnit Λ) (hα : 0 < α) (hfeas : IsFeasibleLyapSOS α d_v d_f Λ μ f v b) :
    ODE.IsAbsorbingSet (polyVectorFieldEval f)
      {x : EuclideanSpace ℝ (Fin n) | polyScalarEval v x ≤ b} :=
  hfeas.to_nonneg.isAbsorbingSet hΛ hα

end LyapunovOpt

/-! ## 5. Lossless Nonlinearities -/

section LosslessNonlinearities

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree = p.totalDegree := by
  refine le_antisymm ?_ ?_
  · simpa only [neg_one_smul] using totalDegree_smul_le (-1 : ℝ) p
  · conv_lhs => rw [← neg_neg p]
    simpa only [neg_one_smul] using totalDegree_smul_le (-1 : ℝ) (-p)

private lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add p (-q)).trans (by rw [totalDegree_neg_eq])

private lemma totalDegree_C_mul_eq {σ : Type*} {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial σ ℝ) :
    (C c * p).totalDegree = p.totalDegree := by
  refine le_antisymm ?_ ?_
  · simpa only [totalDegree_C, zero_add] using totalDegree_mul (C c) p
  · conv_lhs => rw [show p = C c⁻¹ * (C c * p) by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]]
    simpa only [totalDegree_C, zero_add] using totalDegree_mul (C c⁻¹) (C c * p)

private lemma sum_homogeneousComponent_of_totalDegree_le {σ R : Type*} [CommSemiring R]
    {d : ℕ} {q : MvPolynomial σ R} (hq : q.totalDegree ≤ d) :
    ∑ k ∈ Finset.range (d + 1), homogeneousComponent k q = q := by
  conv_rhs => rw [← sum_homogeneousComponent q]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq)) ?_).symm
  intro k hk hknot
  simp only [Finset.mem_range, not_lt] at hk hknot
  exact homogeneousComponent_eq_zero k q hknot

private lemma exists_eval_neg_of_eval_homogeneousComponent_neg {n d : ℕ}
    {q : MvPolynomial (Fin n) ℝ} (hd : 1 ≤ d) (hq : q.totalDegree ≤ d) {x₀ : Fin n → ℝ}
    (hx₀ : eval x₀ (homogeneousComponent d q) < 0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → eval (t • x₀) q < 0 := by
  let c : ℕ → ℝ := fun k ↦ eval x₀ (homogeneousComponent k q)
  have hcd_neg : c d < 0 := hx₀
  have hcd_pos : 0 < -c d := neg_pos.mpr hcd_neg
  let A : ℝ := ∑ k ∈ Finset.range d, |c k|
  let T : ℝ := max 1 ((A + 1) / (-c d))
  refine ⟨T, le_max_left 1 _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hTA : A + 1 ≤ t * (-c d) := by
    rw [← div_le_iff₀ hcd_pos]
    exact (le_max_right 1 _).trans ht
  have heval : eval (t • x₀) q = (∑ k ∈ Finset.range d, t ^ k * c k) + t ^ d * c d := by
    conv_lhs => rw [← sum_homogeneousComponent_of_totalDegree_le hq, map_sum]
    have hterm : ∀ k, eval (t • x₀) (homogeneousComponent k q) = t ^ k * c k := fun k ↦ by
      rw [(homogeneousComponent_isHomogeneous k q).eval_smul]
    simp_rw [hterm]
    exact Finset.sum_range_succ _ d
  have hlow : ∑ k ∈ Finset.range d, t ^ k * c k ≤ t ^ (d - 1) * A := by
    calc ∑ k ∈ Finset.range d, t ^ k * c k
        ≤ ∑ k ∈ Finset.range d, |t ^ k * c k| := Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ = ∑ k ∈ Finset.range d, t ^ k * |c k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_pow, abs_of_pos ht0]
      _ ≤ ∑ k ∈ Finset.range d, t ^ (d - 1) * |c k| := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hklt : k < d := Finset.mem_range.mp hk
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 (by omega)) (abs_nonneg _)
      _ = t ^ (d - 1) * A := (Finset.mul_sum _ _ _).symm
  have hpow_pos : 0 < t ^ (d - 1) := pow_pos ht0 _
  have htd : t ^ d = t ^ (d - 1) * t := by
    have hsucc : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hsucc, pow_succ]
  have hlead : t ^ (d - 1) * (A + 1) ≤ -(t ^ d * c d) := by
    rw [htd, show -(t ^ (d - 1) * t * c d) = t ^ (d - 1) * (t * (-c d)) by ring]
    exact mul_le_mul_of_nonneg_left hTA hpow_pos.le
  rw [heval]
  linarith

private lemma coercive_degree_and_leading_nonneg {n : ℕ} (hn : 0 < n)
    {v : MvPolynomial (Fin n) ℝ} (hcoerc : ODE.IsCoercive (polyScalarEval v)) :
    2 ≤ v.totalDegree ∧ Even v.totalDegree ∧
      (∀ x₀ : Fin n → ℝ, 0 ≤ eval x₀ (homogeneousComponent v.totalDegree v)) ∧
      ∃ x₀ : Fin n → ℝ, 0 < eval x₀ (homogeneousComponent v.totalDegree v) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e₀, PiLp.single_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hv_pos_deg : 1 ≤ v.totalDegree := by
    by_contra hlt
    have hv0 : v.totalDegree = 0 := by omega
    have hvC : v = C (v.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hv0
    obtain ⟨R, hR⟩ := ODE.isCoercive_iff_forall_exists_norm_le.mp hcoerc (v.coeff 0 + 1)
    let x : EuclideanSpace ℝ (Fin n) := (max R 0) • e₀
    have hx_norm : R ≤ ‖x‖ := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (le_max_right R 0)]
      exact le_max_left R 0
    have hx_le := hR x hx_norm
    rw [polyScalarEval_apply] at hx_le
    conv_lhs at hx_le => rw [add_comm]
    have hx_val : eval (fun i ↦ x i) v = v.coeff 0 := by
      conv_lhs => rw [hvC, eval_C]
    rw [hx_val] at hx_le
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, totalDegree_zero] at hv_pos_deg
    omega
  have hhom_nonneg : ∀ x₀ : Fin n → ℝ, 0 ≤ eval x₀ (homogeneousComponent v.totalDegree v) := by
    intro x₀
    by_contra hneg
    push Not at hneg
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hev0 : eval x₀ (homogeneousComponent v.totalDegree v) = 0 := by
        rw [h0]
        have hev := (homogeneousComponent_isHomogeneous v.totalDegree v).eval_smul (0 : ℝ)
          (0 : Fin n → ℝ)
        rw [zero_smul, zero_pow (by omega), zero_mul] at hev
        exact hev
      linarith
    let xVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x₀
    have hxVec_ne : xVec ≠ 0 := by
      intro h0
      apply hx₀_ne
      ext i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h0
    have hxVec_pos : 0 < ‖xVec‖ := norm_pos_iff.mpr hxVec_ne
    obtain ⟨T, hT1, hT⟩ :=
      exists_eval_neg_of_eval_homogeneousComponent_neg hv_pos_deg le_rfl hneg
    obtain ⟨R, hR⟩ := ODE.isCoercive_iff_forall_exists_norm_le.mp hcoerc 0
    let t : ℝ := max T (R / ‖xVec‖)
    have htT : T ≤ t := le_max_left T _
    have ht_nonneg : 0 ≤ t := (zero_le_one.trans hT1).trans htT
    have hnorm : R ≤ ‖t • xVec‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, ← div_le_iff₀ hxVec_pos]
      exact le_max_right T _
    have hcoerc_eval : 0 ≤ eval (t • x₀) v := by
      have hRx := hR (t • xVec) hnorm
      rw [polyScalarEval_apply] at hRx
      exact hRx
    linarith [hT t htT]
  let hom := homogeneousComponent v.totalDegree v
  have hhom_ne : hom ≠ 0 := homogeneousComponent_totalDegree_ne_zero v hv_ne
  have hhom_deg : hom.IsHomogeneous v.totalDegree :=
    homogeneousComponent_isHomogeneous v.totalDegree v
  have hhom_ev : Even hom.totalDegree := even_totalDegree_of_forall_eval_nonneg hhom_nonneg
  have hv_ev : Even v.totalDegree := by
    rwa [hhom_deg.totalDegree hhom_ne] at hhom_ev
  have hv_two : 2 ≤ v.totalDegree := by
    obtain ⟨k, hk⟩ := hv_ev
    omega
  have hex_pos : ∃ x₀ : Fin n → ℝ, 0 < eval x₀ hom := by
    by_contra! hle0
    have hall0 : ∀ x₀ : Fin n → ℝ, eval x₀ hom = 0 := fun x₀ ↦
      le_antisymm (hle0 x₀) (hhom_nonneg x₀)
    exact hhom_ne (hhom_deg.eq_zero_of_forall_eval_eq_zero hall0)
  exact ⟨hv_two, hv_ev, hhom_nonneg, hex_pos⟩

/-- **Even degree of the Lie derivative under coercivity and dissipation**: if `polyScalarEval v`
is norm-coercive, `0 < α`, and `C b - v - C α * lieDerivPoly f v` is everywhere nonnegative, then
`(lieDerivPoly f v).totalDegree` is even. -/
theorem even_totalDegree_lieDerivPoly_of_coercive_dissipative {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {v : MvPolynomial (Fin n) ℝ} {α b : ℝ}
    (hcoerc : ODE.IsCoercive (polyScalarEval v)) (hα : 0 < α)
    (hdiss : ∀ x : Fin n → ℝ, 0 ≤ eval x (C b - v - C α * lieDerivPoly f v)) :
    Even (lieDerivPoly f v).totalDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : lieDerivPoly f v = 0 := by simp [lieDerivPoly_def]
    simp [hzero]
  · obtain ⟨hv_two, hv_ev, -, ⟨x₀, hx₀⟩⟩ := coercive_degree_and_leading_nonneg hn hcoerc
    set d : ℕ := v.totalDegree
    set m : ℕ := (lieDerivPoly f v).totalDegree
    let p : MvPolynomial (Fin n) ℝ := C b - v - C α * lieDerivPoly f v
    have hp_ev : Even p.totalDegree := MvPolynomial.even_totalDegree_of_forall_eval_nonneg hdiss
    rcases lt_trichotomy m d with hlt | heq | hgt
    · exfalso
      have hp_deg : p.totalDegree ≤ d := by
        refine totalDegree_sub_le.trans (max_le (totalDegree_sub_le.trans (max_le (by simp)
          le_rfl)) ?_)
        exact (totalDegree_mul _ _).trans (by simp; omega)
      have hhom_p : homogeneousComponent d p = -homogeneousComponent d v := by
        have hCb : homogeneousComponent d (C b : MvPolynomial (Fin n) ℝ) = 0 :=
          homogeneousComponent_eq_zero d (C b) (by simp; omega)
        have hlie : homogeneousComponent d (C α * lieDerivPoly f v) = 0 := by
          refine homogeneousComponent_eq_zero d _ ?_
          rw [totalDegree_C_mul_eq hα.ne']
          exact hlt
        simp [p, hCb, hlie]
      have hx₀_neg : eval x₀ (homogeneousComponent d p) < 0 := by
        rw [hhom_p, map_neg]
        linarith
      obtain ⟨T, -, hT⟩ :=
        exists_eval_neg_of_eval_homogeneousComponent_neg (by omega) hp_deg hx₀_neg
      exact not_le.mpr (hT T le_rfl) (hdiss (T • x₀))
    · rwa [heq]
    · have hCb_v : (C b - v).totalDegree < (-(C α * lieDerivPoly f v)).totalDegree := by
        rw [totalDegree_neg_eq, totalDegree_C_mul_eq hα.ne']
        exact (totalDegree_sub_le.trans (max_le (by simp) le_rfl)).trans_lt hgt
      have hp_eq : p = -(C α * lieDerivPoly f v) + (C b - v) := by
        dsimp [p]; ring
      have hp_deg : p.totalDegree = m := by
        rw [hp_eq, totalDegree_add_eq_left_of_totalDegree_lt hCb_v, totalDegree_neg_eq,
          totalDegree_C_mul_eq hα.ne']
      rwa [← hp_deg]

private lemma pderiv_homogeneousComponent_of_pos {σ R : Type*} [CommSemiring R] (i : σ)
    {d : ℕ} (hd : 1 ≤ d) (p : MvPolynomial σ R) :
    pderiv i (homogeneousComponent d p) = homogeneousComponent (d - 1) (pderiv i p) := by
  classical
  ext m
  rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
  have hdeg : (m + Finsupp.single i 1).degree = m.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [hdeg]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · simp

private lemma homogeneousComponent_add_mul {σ R : Type*} [CommSemiring R] {A B : ℕ}
    {a b : MvPolynomial σ R} (ha : a.totalDegree ≤ A) (hb : b.totalDegree ≤ B) :
    homogeneousComponent (A + B) (a * b) =
      homogeneousComponent A a * homogeneousComponent B b := by
  classical
  ext s
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hs : s.degree = A + B
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdeg_sum : x.1.degree + x.2.degree = A + B := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hs]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = A
    · have h2 : x.2.degree = B := by omega
      simp [h1, h2]
    · by_cases h1lt : A < x.1.degree
      · have h1sum : a.totalDegree < ∑ i ∈ x.1.support, x.1 i := by
          simpa [Finsupp.degree_apply] using ha.trans_lt h1lt
        rw [coeff_eq_zero_of_totalDegree_lt h1sum]
        simp [h1]
      · have h2lt : B < x.2.degree := by omega
        have h2sum : b.totalDegree < ∑ i ∈ x.2.support, x.2 i := by
          simpa [Finsupp.degree_apply] using hb.trans_lt h2lt
        rw [coeff_eq_zero_of_totalDegree_lt h2sum]
        have h2ne : x.2.degree ≠ B := ne_of_gt h2lt
        simp [h1, h2ne]
  · simp only [hs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = A
    · have h2 : x.2.degree ≠ B := by
        intro h2
        apply hs
        rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2]
      simp [h2]
    · simp [h1]

private lemma homogeneousComponent_lieDerivPoly {n d_f d_v : ℕ} (hdv : 1 ≤ d_v)
    {f : Fin n → MvPolynomial (Fin n) ℝ} {v : MvPolynomial (Fin n) ℝ}
    (hf : ∀ i, (f i).totalDegree ≤ d_f) (hv : v.totalDegree ≤ d_v) :
    homogeneousComponent (d_f + d_v - 1) (lieDerivPoly f v) =
      lieDerivPoly (fun i ↦ homogeneousComponent d_f (f i)) (homogeneousComponent d_v v) := by
  have hadd : d_f + d_v - 1 = d_f + (d_v - 1) := by omega
  rw [hadd, lieDerivPoly_def, lieDerivPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpd : (pderiv i v).totalDegree ≤ d_v - 1 :=
    (totalDegree_pderiv_le i v).trans (Nat.sub_le_sub_right hv 1)
  rw [homogeneousComponent_add_mul (hf i) hpd, pderiv_homogeneousComponent_of_pos i hdv]

/-- **Lossless-nonlinearity vanishing from even Lie-derivative degree**: if `d_f` and `d_v` are
even with `1 ≤ d_f`, `2 ≤ d_v`, `(f i).totalDegree ≤ d_f`, `v.totalDegree ≤ d_v`, and
`(lieDerivPoly f v).totalDegree` is even, then the leading homogeneous parts
`h_f i = homogeneousComponent d_f (f i)` and `h_v = homogeneousComponent d_v v` satisfy
`lieDerivPoly h_f h_v = 0`. -/
theorem lieDerivPoly_leadingHom_eq_zero_of_even {n d_f d_v : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {v : MvPolynomial (Fin n) ℝ}
    (heven_lie : Even (lieDerivPoly f v).totalDegree)
    (heven_df : Even d_f) (hdf : 1 ≤ d_f) (hf : ∀ i, (f i).totalDegree ≤ d_f)
    (heven_dv : Even d_v) (hdv : 2 ≤ d_v) (hv : v.totalDegree ≤ d_v) :
    lieDerivPoly (fun i ↦ homogeneousComponent d_f (f i)) (homogeneousComponent d_v v) = 0 := by
  rw [← homogeneousComponent_lieDerivPoly (by omega) hf hv]
  have hle : (lieDerivPoly f v).totalDegree ≤ d_f + d_v - 1 := by
    simpa [add_comm] using totalDegree_lieDerivPoly_le hv hf
  have hne : (lieDerivPoly f v).totalDegree ≠ d_f + d_v - 1 := by
    obtain ⟨k, hk⟩ := heven_lie
    obtain ⟨a, ha⟩ := heven_df
    obtain ⟨c, hc⟩ := heven_dv
    omega
  exact homogeneousComponent_eq_zero _ _ (lt_of_le_of_ne hle hne)

/-- **Lossless nonlinearities from the SOS strengthening**: if `(v, b)` is feasible for the SOS
problem with even degrees `d_f ≥ 2`, `d_v ≥ 2`, `0 < α`, and `(f i).totalDegree ≤ d_f`, then
the leading homogeneous parts satisfy `lieDerivPoly h_f h_v = 0` directly from the bounded-degree
SOS degree ceiling `2 * ((d_v + d_f - 1) / 2) = d_v + d_f - 2 < d_v + d_f - 1`. -/
theorem lossless_nonlinearity_of_feasibleLyapSOS {n d_v d_f : ℕ} {α b : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {v : MvPolynomial (Fin n) ℝ}
    (hα : 0 < α) (heven_df : Even d_f) (hdf : 2 ≤ d_f)
    (hf : ∀ i, (f i).totalDegree ≤ d_f)
    (heven_dv : Even d_v) (hdv : 2 ≤ d_v)
    (hfeas : IsFeasibleLyapSOS α d_v d_f Λ μ f v b) :
    lieDerivPoly (fun i ↦ homogeneousComponent d_f (f i)) (homogeneousComponent d_v v) = 0 := by
  rw [← homogeneousComponent_lieDerivPoly (by omega) hf hfeas.1]
  have hp_le : (C b - v - C α * lieDerivPoly f v).totalDegree ≤ d_v + d_f - 2 := by
    have hdeg := hfeas.2.2.totalDegree_le
    obtain ⟨a, ha⟩ := heven_dv
    obtain ⟨c, hc⟩ := heven_df
    have htwo : 2 * ((d_v + d_f - 1) / 2) = d_v + d_f - 2 := by omega
    omega
  have hCb_v : (C b - v).totalDegree ≤ d_v + d_f - 2 := by
    refine (totalDegree_sub_le.trans (max_le (by simp) hfeas.1)).trans ?_
    omega
  have hmul_eq : C α * lieDerivPoly f v = (C b - v) - (C b - v - C α * lieDerivPoly f v) := by
    ring
  have hlie_le : (lieDerivPoly f v).totalDegree ≤ d_v + d_f - 2 := by
    rw [← totalDegree_C_mul_eq hα.ne', hmul_eq]
    exact totalDegree_sub_le.trans (max_le hCb_v hp_le)
  refine homogeneousComponent_eq_zero _ _ ?_
  omega

/-- **Lossless nonlinearities from the nonnegativity problem**: if `(v, b)` is feasible for the
nonnegativity problem with invertible `Λ`, `0 < α`, and even degrees `d_f ≥ 1`, `d_v ≥ 2`
satisfying `(f i).totalDegree ≤ d_f`, then `lieDerivPoly h_f h_v = 0`. -/
theorem lossless_nonlinearity_of_feasibleLyapNonneg {n d_v d_f : ℕ} {α b : ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {v : MvPolynomial (Fin n) ℝ}
    (hΛ : IsUnit Λ) (hα : 0 < α)
    (heven_df : Even d_f) (hdf : 1 ≤ d_f) (hf : ∀ i, (f i).totalDegree ≤ d_f)
    (heven_dv : Even d_v) (hdv : 2 ≤ d_v)
    (hfeas : IsFeasibleLyapNonneg α d_v Λ μ f v b) :
    lieDerivPoly (fun i ↦ homogeneousComponent d_f (f i)) (homogeneousComponent d_v v) = 0 :=
  lieDerivPoly_leadingHom_eq_zero_of_even
    (even_totalDegree_lieDerivPoly_of_coercive_dissipative (hfeas.isCoercive hΛ) hα hfeas.2.2)
    heven_df hdf hf heven_dv hdv hfeas.1

end LosslessNonlinearities

/-! ## 6. Active and Sharpness `Fin 2` Witnesses -/

section Witnesses

/-- Linear damped vector field `(-X 0, -X 1)` on `ℝ²`. -/
noncomputable def witnessLinearField2 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-X 0, -X 1]

/-- Standard quadratic Lyapunov polynomial `X 0 ^ 2 + X 1 ^ 2` on `ℝ²`. -/
noncomputable def witnessQuadraticLyap2 : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 + X 1 ^ 2

private lemma witnessQuadraticLyap2_totalDegree_le :
    witnessQuadraticLyap2.totalDegree ≤ 2 := by
  rw [witnessQuadraticLyap2]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
  · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])

private lemma quadPenaltyPoly_one_zero_finTwo :
    quadPenaltyPoly (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = witnessQuadraticLyap2 := by
  rw [quadPenaltyPoly_def, witnessQuadraticLyap2, Fin.sum_univ_two]
  simp [Fin.sum_univ_two]

private lemma witnessQuadraticLyap2_sublevel_zero :
    {x : EuclideanSpace ℝ (Fin 2) | polyScalarEval witnessQuadraticLyap2 x ≤ 0} =
      {(0 : EuclideanSpace ℝ (Fin 2))} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, polyScalarEval_apply,
    witnessQuadraticLyap2, map_add, map_pow, eval_X]
  have hnorm : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hnorm]
  constructor
  · intro hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg ‖x‖)))
  · rintro rfl
    simp

/-- Active `Fin 2` feasibility witness: `(witnessQuadraticLyap2, 0)` is SOS-feasible for
`witnessLinearField2` with `α = 1`, `d_v = 2`, `d_f = 1`, `Λ = 1`, `μ = 0`. -/
theorem isFeasibleLyapSOS_witnessLinear2 :
    IsFeasibleLyapSOS 1 2 1 1 0 witnessLinearField2 witnessQuadraticLyap2 0 := by
  refine ⟨witnessQuadraticLyap2_totalDegree_le, ?_, ?_⟩
  · rw [quadPenaltyPoly_one_zero_finTwo, sub_self]
    exact isBoundedDegreeSOS_zero _
  · have hlie : lieDerivPoly witnessLinearField2 witnessQuadraticLyap2 =
        -(2 * witnessQuadraticLyap2) := by
      rw [lieDerivPoly_def, Fin.sum_univ_two, witnessLinearField2, witnessQuadraticLyap2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    have heq : (C (0 : ℝ) - witnessQuadraticLyap2 -
          C (1 : ℝ) * lieDerivPoly witnessLinearField2 witnessQuadraticLyap2) =
        witnessQuadraticLyap2 := by
      rw [hlie]
      simp only [map_zero, map_one, one_mul, zero_sub]
      ring
    rw [heq, show (2 + 1 - 1) / 2 = 1 by decide, witnessQuadraticLyap2]
    exact isBoundedDegreeSOS_X_zero_sq_add_X_one_sq

/-- Active `Fin 2` absorbing-set witness: `{0}` is a compact absorbing set for the linear damped
polynomial ODE `witnessLinearField2`. -/
theorem isAbsorbingSet_witnessLinear2 :
    ODE.IsAbsorbingSet (polyVectorFieldEval witnessLinearField2)
      {(0 : EuclideanSpace ℝ (Fin 2))} := by
  rw [← witnessQuadraticLyap2_sublevel_zero]
  exact isFeasibleLyapSOS_witnessLinear2.isAbsorbingSet isUnit_one zero_lt_one

/-- Nonlinear quadratic lossless vector field `(-X 0 + X 0 * X 1, -X 1 - X 0 ^ 2)` on `ℝ²`. -/
noncomputable def witnessLosslessField2 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-X 0 + X 0 * X 1, -X 1 - X 0 ^ 2]

/-- Active nonlinear `Fin 2` SOS-feasibility witness (`d_f = 2`, `d_v = 2`) for
`witnessLosslessField2`. -/
theorem isFeasibleLyapSOS_witnessLossless2 :
    IsFeasibleLyapSOS 1 2 2 1 0 witnessLosslessField2 witnessQuadraticLyap2 0 := by
  refine ⟨witnessQuadraticLyap2_totalDegree_le, ?_, ?_⟩
  · rw [quadPenaltyPoly_one_zero_finTwo, sub_self]
    exact isBoundedDegreeSOS_zero _
  · have hlie : lieDerivPoly witnessLosslessField2 witnessQuadraticLyap2 =
        -(2 * witnessQuadraticLyap2) := by
      rw [lieDerivPoly_def, Fin.sum_univ_two, witnessLosslessField2, witnessQuadraticLyap2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    have heq : (C (0 : ℝ) - witnessQuadraticLyap2 -
          C (1 : ℝ) * lieDerivPoly witnessLosslessField2 witnessQuadraticLyap2) =
        witnessQuadraticLyap2 := by
      rw [hlie]
      simp only [map_zero, map_one, one_mul, zero_sub]
      ring
    rw [heq, show (2 + 2 - 1) / 2 = 1 by decide, witnessQuadraticLyap2]
    exact isBoundedDegreeSOS_X_zero_sq_add_X_one_sq

/-- Active nonlinear `Fin 2` absorbing-set witness: `{0}` is a compact absorbing set for
`witnessLosslessField2`. -/
theorem isAbsorbingSet_witnessLossless2 :
    ODE.IsAbsorbingSet (polyVectorFieldEval witnessLosslessField2)
      {(0 : EuclideanSpace ℝ (Fin 2))} := by
  rw [← witnessQuadraticLyap2_sublevel_zero]
  exact isFeasibleLyapSOS_witnessLossless2.isAbsorbingSet isUnit_one zero_lt_one

/-- Verification of the lossless-nonlinearity condition on the quadratic `Fin 2` witness
`witnessLosslessField2`. -/
theorem witnessLossless2_leadingHom :
    lieDerivPoly (fun i ↦ homogeneousComponent 2 (witnessLosslessField2 i))
      (homogeneousComponent 2 witnessQuadraticLyap2) = 0 := by
  refine lossless_nonlinearity_of_feasibleLyapSOS zero_lt_one even_two le_rfl (fun i ↦ ?_)
    even_two le_rfl isFeasibleLyapSOS_witnessLossless2
  fin_cases i
  · dsimp [witnessLosslessField2]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg_eq, totalDegree_X]; decide
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  · dsimp [witnessLosslessField2]
    refine totalDegree_sub_le.trans (max_le ?_ ?_)
    · rw [totalDegree_neg_eq, totalDegree_X]; decide
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])

/-- Sharpness witness on `Fin 2`: the odd-degree Lie derivative produced by `(X 0 ^ 2, 0)` and
`witnessQuadraticLyap2` violates feasibility of the nonnegativity problem for every `α > 0` and
`b : ℝ`. -/
theorem not_isFeasibleLyapNonneg_odd_witness {α : ℝ} (hα : 0 < α) (b : ℝ) :
    ¬ IsFeasibleLyapNonneg α 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      ![(X 0 : MvPolynomial (Fin 2) ℝ) ^ 2, 0] witnessQuadraticLyap2 b := by
  intro hfeas
  have hev := even_totalDegree_lieDerivPoly_of_coercive_dissipative
    (hfeas.isCoercive isUnit_one) hα hfeas.2.2
  have hlie : lieDerivPoly ![(X 0 : MvPolynomial (Fin 2) ℝ) ^ 2, 0] witnessQuadraticLyap2 =
      2 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3 := by
    rw [lieDerivPoly_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, witnessQuadraticLyap2, map_add,
      pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      zero_mul, add_zero]
    ring
  rw [hlie] at hev
  have hdeg : (2 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3).totalDegree = 3 := by
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) by exact (map_ofNat C 2).symm,
      totalDegree_C_mul_eq (by norm_num), totalDegree_X_pow]
  rw [hdeg] at hev
  obtain ⟨k, hk⟩ := hev
  omega

end Witnesses

end Papers.arxiv_2604_26933
