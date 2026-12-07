module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Analytical Linearization (First-Order Taylor Approximation)

Formalization of analytical linearization around a point `xbar : EuclideanSpace ℝ nx` via the
Fréchet derivative `fderiv ℝ g xbar`, from Section II-B3 of
Kullberg, Skoglund, Skog, and Hendeby, *Dynamically Iterated Filters: A unified framework for
improved iterated filtering via smoothing* (`arXiv:2404.15359`).

## Main declarations

* `Papers.arxiv_2404_15359.analyticalLinearizationMatrix`,
  `Papers.arxiv_2404_15359.analyticalLinearizationMatrix_def`,
  `Papers.arxiv_2404_15359.analyticalLinearizationMatrix_apply`,
  `Papers.arxiv_2404_15359.toEuclideanLin_analyticalLinearizationMatrix`,
  `Papers.arxiv_2404_15359.analyticalLinearizationOffset`,
  `Papers.arxiv_2404_15359.analyticalLinearizationOffset_def`,
  `Papers.arxiv_2404_15359.analyticalLinearizationOffset_apply`,
  `Papers.arxiv_2404_15359.analyticalLinearization_eval_eq`,
  `Papers.arxiv_2404_15359.analyticalLinearization_eval_self`,
  `Papers.arxiv_2404_15359.continuous_toEuclideanLin`,
  `Papers.arxiv_2404_15359.analyticalLinearization_hasFDerivAt`,
  `Papers.arxiv_2404_15359.analyticalLinearization_eq_of_affine`,
  `Papers.arxiv_2404_15359.toEuclideanLin_eval_eq_sum`.

## Source correspondence

* `sections/linearization.tex`,
  :
  `Papers.arxiv_2404_15359.analyticalLinearizationMatrix`,
  `Papers.arxiv_2404_15359.toEuclideanLin_analyticalLinearizationMatrix`,
  `Papers.arxiv_2404_15359.analyticalLinearizationOffset`,
  `Papers.arxiv_2404_15359.analyticalLinearization_eval_eq`,
  `Papers.arxiv_2404_15359.analyticalLinearization_eval_self`,
  `Papers.arxiv_2404_15359.analyticalLinearization_hasFDerivAt`,
  `Papers.arxiv_2404_15359.analyticalLinearization_eq_of_affine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

section MatrixDef

variable {nx nz : Type*} [DecidableEq nx]

/-- Jacobian matrix of `g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz` at `xbar`, whose `(i, j)`
entry is the `i`-th coordinate of `fderiv ℝ g xbar (EuclideanSpace.single j 1)`. -/
noncomputable def analyticalLinearizationMatrix
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar : EuclideanSpace ℝ nx) :
    Matrix nz nx ℝ :=
  fun i j ↦ (fderiv ℝ g xbar (EuclideanSpace.single j 1)) i

/-- Definitional unfolding of `analyticalLinearizationMatrix`. -/
lemma analyticalLinearizationMatrix_def
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar : EuclideanSpace ℝ nx) :
    analyticalLinearizationMatrix g xbar =
      fun i j ↦ (fderiv ℝ g xbar (EuclideanSpace.single j 1)) i := rfl

/-- Entry `(i, j)` of `analyticalLinearizationMatrix g xbar`. -/
@[simp, grind =]
lemma analyticalLinearizationMatrix_apply
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar : EuclideanSpace ℝ nx)
    (i : nz) (j : nx) :
    analyticalLinearizationMatrix g xbar i j =
      (fderiv ℝ g xbar (EuclideanSpace.single j 1)) i := rfl

end MatrixDef

section Theory

variable {nx nz : Type*} [Fintype nx] [DecidableEq nx]

/-- Coordinate evaluation `(A.toEuclideanLin x) i = ∑ k, A i k * x k`. -/
lemma toEuclideanLin_eval_eq_sum (A : Matrix nz nx ℝ) (x : EuclideanSpace ℝ nx) (i : nz) :
    A.toEuclideanLin x i = ∑ k : nx, A i k * x k := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]

/-- The Euclidean linear map induced by `analyticalLinearizationMatrix g xbar` equals the
Fréchet derivative `fderiv ℝ g xbar`. -/
theorem toEuclideanLin_analyticalLinearizationMatrix
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar : EuclideanSpace ℝ nx) :
    (analyticalLinearizationMatrix g xbar).toEuclideanLin =
      (fderiv ℝ g xbar : EuclideanSpace ℝ nx →ₗ[ℝ] EuclideanSpace ℝ nz) := by
  refine (EuclideanSpace.basisFun nx ℝ).toBasis.ext fun j ↦ ?_
  rw [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply]
  ext i
  change ((analyticalLinearizationMatrix g xbar).toEuclideanLin
    (EuclideanSpace.single j 1)).ofLp i = (fderiv ℝ g xbar (EuclideanSpace.single j 1)) i
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  simp [PiLp.single_apply, analyticalLinearizationMatrix_apply]

/-- Affine offset `g xbar - (analyticalLinearizationMatrix g xbar).toEuclideanLin xbar` of the
analytical linearization of `g` at `xbar`. -/
noncomputable def analyticalLinearizationOffset
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar : EuclideanSpace ℝ nx) :
    EuclideanSpace ℝ nz :=
  g xbar - (analyticalLinearizationMatrix g xbar).toEuclideanLin xbar

/-- Definitional unfolding of `analyticalLinearizationOffset`. -/
lemma analyticalLinearizationOffset_def
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar : EuclideanSpace ℝ nx) :
    analyticalLinearizationOffset g xbar =
      g xbar - (analyticalLinearizationMatrix g xbar).toEuclideanLin xbar := rfl

/-- Coordinate `i` of `analyticalLinearizationOffset g xbar`. -/
@[simp, grind =]
lemma analyticalLinearizationOffset_apply
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar : EuclideanSpace ℝ nx) (i : nz) :
    analyticalLinearizationOffset g xbar i =
      g xbar i - (analyticalLinearizationMatrix g xbar).toEuclideanLin xbar i := rfl

/-- Evaluating the analytical linearization `A x + b` reproduces the first-order Taylor affine
expansion `g xbar + fderiv ℝ g xbar (x - xbar)`. -/
theorem analyticalLinearization_eval_eq
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar x : EuclideanSpace ℝ nx) :
    (analyticalLinearizationMatrix g xbar).toEuclideanLin x +
        analyticalLinearizationOffset g xbar =
      g xbar + fderiv ℝ g xbar (x - xbar) := by
  rw [analyticalLinearizationOffset_def, toEuclideanLin_analyticalLinearizationMatrix]
  change (fderiv ℝ g xbar) x + (g xbar - (fderiv ℝ g xbar) xbar) =
    g xbar + (fderiv ℝ g xbar) (x - xbar)
  rw [map_sub]
  abel

/-- Evaluating the analytical linearization at the linearization point `xbar` recovers `g xbar`. -/
@[simp]
theorem analyticalLinearization_eval_self
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xbar : EuclideanSpace ℝ nx) :
    (analyticalLinearizationMatrix g xbar).toEuclideanLin xbar +
        analyticalLinearizationOffset g xbar = g xbar := by
  rw [analyticalLinearization_eval_eq, sub_self, map_zero, add_zero]

/-- Continuity of the Euclidean linear map `A.toEuclideanLin` induced by a matrix
`A : Matrix nz nx ℝ`. -/
theorem continuous_toEuclideanLin (A : Matrix nz nx ℝ) :
    Continuous (A.toEuclideanLin : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) := by
  have hfun : (A.toEuclideanLin : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) =
      fun x ↦ WithLp.toLp 2 (fun i : nz ↦ ∑ k : nx, A i k * x k) := by
    ext x i
    rfl
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : nz ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun k _ ↦ ?_)
  exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : nx ↦ ℝ) k)

/-- When `g` is differentiable at `xbar`, `(analyticalLinearizationMatrix g xbar).toEuclideanLin`
is the Fréchet derivative of `g` at `xbar`. -/
theorem analyticalLinearization_hasFDerivAt
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xbar : EuclideanSpace ℝ nx}
    (hg : DifferentiableAt ℝ g xbar) :
    HasFDerivAt g
      ⟨(analyticalLinearizationMatrix g xbar).toEuclideanLin,
        continuous_toEuclideanLin (analyticalLinearizationMatrix g xbar)⟩
      xbar := by
  convert hg.hasFDerivAt using 1
  exact ContinuousLinearMap.ext fun x ↦
    DFunLike.congr_fun (toEuclideanLin_analyticalLinearizationMatrix g xbar) x

/-- Exact recovery of affine maps under analytical linearization: if `g x = A₀ x + b₀` for all
`x`, then at every point `xbar` the Jacobian matrix is `A₀` and the offset is `b₀`. -/
theorem analyticalLinearization_eq_of_affine [Finite nz]
    (A₀ : Matrix nz nx ℝ) (b₀ : EuclideanSpace ℝ nz)
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz}
    (hg : ∀ x, g x = A₀.toEuclideanLin x + b₀) (xbar : EuclideanSpace ℝ nx) :
    analyticalLinearizationMatrix g xbar = A₀ ∧ analyticalLinearizationOffset g xbar = b₀ := by
  cases nonempty_fintype nz
  let L : EuclideanSpace ℝ nx →L[ℝ] EuclideanSpace ℝ nz :=
    ⟨A₀.toEuclideanLin, continuous_toEuclideanLin A₀⟩
  have hf : HasFDerivAt g L xbar := by
    have hfun : g = fun x ↦ L x + b₀ := funext hg
    rw [hfun]
    simpa using (L.hasFDerivAt (x := xbar)).add_const b₀
  have hA : analyticalLinearizationMatrix g xbar = A₀ := by
    ext i j
    rw [analyticalLinearizationMatrix_apply, hf.fderiv]
    change (A₀.toEuclideanLin (EuclideanSpace.single j 1)) i = A₀ i j
    rw [toEuclideanLin_eval_eq_sum]
    simp
  refine ⟨hA, ?_⟩
  rw [analyticalLinearizationOffset_def, hA, hg xbar]
  abel

end Theory

end Papers.arxiv_2404_15359
