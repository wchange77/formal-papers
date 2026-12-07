module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Pavlov, Iman Shames, Chris Manzie,
   "Interior Point Differential Dynamic Programming", arXiv:2004.12710 (v1),
   https://arxiv.org/abs/2004.12710v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_12710.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Coordinate Fréchet Calculus, Stage Lagrangian Derivatives, and Quadratic Taylor Bounds

Calculus infrastructure supporting the continuity proofs (Lemma 1 and Lemma 2) and the local
quadratic convergence proofs (Theorem 2 and Theorem 3) of `arXiv:2004.12710v1`:

1. **Continuity and Fréchet derivatives of coordinate gradients, Jacobians, Hessians, and tensors**:
   continuity of `gradVec`, `hessianMat`, `partialGradX`, `partialGradU`, `jacobianX`, `jacobianU`,
   `partialHessXX`, `partialHessUU`, `partialHessXU`, `partialHessUX`, `tensorXX`, `tensorUU`,
   `tensorXU`, and `tensorUX` under $C^2$ regularity, together with the Fréchet derivative formulas
   for `gradVec`, `partialGradX`, and `partialGradU`.
2. **Stage Lagrangian derivative decompositions**: explicit formulas expressing
   $\ell_x, \ell_u, \ell_{xx}, \ell_{uu}, \ell_{xu}, \ell_{ux}$ in terms of the derivatives of $q$
   and $c$ and the dual vector $s$, and their joint continuity under `OptimalControlProblem.IsC2`.
3. **Local boundedness and open invertibility**: neighborhood invertibility
   `eventually_isUnit_matrix` and closed-ball norm bounds `exists_closedBall_bound_of_continuousAt`
   for matrix- and vector-valued functions continuous at a point.
4. **Compact closed-ball Lipschitz and quadratic Taylor remainder bounds**:
   `exists_quad_taylor_bound_on_closedBall` and coordinate specializations for $C^2$ and $C^3$
   maps.

## Main declarations

- `Papers.arxiv_2004_12710.continuous_gradVec`,
  `Papers.arxiv_2004_12710.continuous_hessianMat`,
  `Papers.arxiv_2004_12710.continuous_partialGradX`,
  `Papers.arxiv_2004_12710.continuous_partialGradU`,
  `Papers.arxiv_2004_12710.continuous_jacobianX`,
  `Papers.arxiv_2004_12710.continuous_jacobianU`,
  `Papers.arxiv_2004_12710.continuous_partialHessXX`,
  `Papers.arxiv_2004_12710.continuous_partialHessUU`,
  `Papers.arxiv_2004_12710.continuous_partialHessXU`,
  `Papers.arxiv_2004_12710.continuous_partialHessUX`.
- `Papers.arxiv_2004_12710.fderiv_gradVec_eq_hessianMat_mulVec`,
  `Papers.arxiv_2004_12710.fderiv_partialGradX_eq_partialHess`,
  `Papers.arxiv_2004_12710.fderiv_partialGradU_eq_partialHess`.
- `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianX_eq`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianU_eq`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianXX_eq`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianUU_eq`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianXU_eq`,
  `Papers.arxiv_2004_12710.OptimalControlProblem.stageLagrangianUX_eq`.
- `Papers.arxiv_2004_12710.eventually_isUnit_matrix`,
  `Papers.arxiv_2004_12710.exists_quad_taylor_bound_on_closedBall`,
  `Papers.arxiv_2004_12710.partialGradX_quad_taylor_bound`,
  `Papers.arxiv_2004_12710.partialGradU_quad_taylor_bound`,
  `Papers.arxiv_2004_12710.vec_quad_taylor_bound`,
  `Papers.arxiv_2004_12710.gradVec_quad_taylor_bound`,
  `Papers.arxiv_2004_12710.jacobianX_transpose_mulVec_fixed_quad_taylor_bound`,
  `Papers.arxiv_2004_12710.jacobianU_transpose_mulVec_fixed_quad_taylor_bound`.

## Source correspondence

Supports  (lines 399–413),  and `\eqref{taylor}` (lines 449–513),
 (lines 607–619), and Theorem 3 (lines 626–672) of
`ms.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2004_12710

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff

/-! ### 1. Continuity and Fréchet Derivatives of Coordinate Derivatives -/

section CoordinateContinuity
variable {n m l k : ℕ}

private lemma contDiff_one_fderiv_of_contDiff_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) : ContDiff ℝ 1 (fderiv ℝ Φ) := by
  exact (contDiff_succ_iff_fderiv.1 hΦ).2.2

private lemma continuous_fderiv_of_contDiff_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) : Continuous (fderiv ℝ Φ) :=
  (contDiff_one_fderiv_of_contDiff_two hΦ).continuous

private lemma continuous_snd_fderiv_of_contDiff_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) : Continuous (fderiv ℝ (fderiv ℝ Φ)) :=
  (contDiff_one_fderiv_of_contDiff_two hΦ).continuous_fderiv one_ne_zero

/-- If $\varphi : \mathbb{R}^n \to \mathbb{R}$ is $C^2$, its gradient vector `gradVec φ` is
continuous. -/
theorem continuous_gradVec {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (gradVec φ) :=
  continuous_pi fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous).comp
      (continuous_fderiv_of_contDiff_two hφ)

/-- If $\varphi : \mathbb{R}^n \to \mathbb{R}$ is $C^3$, its gradient vector `gradVec φ` is $C^2$.
-/
theorem contDiff_two_gradVec {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ) :
    ContDiff ℝ 2 (gradVec φ) := by
  have hf : ContDiff ℝ 2 (fderiv ℝ φ) := (contDiff_succ_iff_fderiv.1 hφ).2.2
  rw [contDiff_pi]
  intro i
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff).comp hf

/-- If $\varphi : \mathbb{R}^n \to \mathbb{R}$ is $C^2$, its Hessian matrix `hessianMat φ` is
continuous. -/
theorem continuous_hessianMat {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (hessianMat φ) := by
  refine continuous_matrix fun i j ↦ ?_
  have h1 : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1)) :=
    ((ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (Pi.single i 1)).continuous).comp
      (continuous_snd_fderiv_of_contDiff_two hφ)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous).comp h1

/-- If $\mathrm{uncurry}\,g$ is $C^2$, `partialGradX g` is jointly continuous in $(x, u)$. -/
theorem continuous_partialGradX {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX g p.1 p.2) :=
  continuous_pi fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, 0)).continuous).comp
      (continuous_fderiv_of_contDiff_two hg)

/-- If $\mathrm{uncurry}\,g$ is $C^3$, `partialGradX g` is $C^2$ in $(x, u)$. -/
theorem contDiff_two_partialGradX {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) :
    ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX g p.1 p.2) := by
  have hf : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry g)) := (contDiff_succ_iff_fderiv.1 hg).2.2
  rw [contDiff_pi]
  intro i
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, (0 : Fin m → ℝ))).contDiff).comp hf

/-- If $\mathrm{uncurry}\,g$ is $C^2$, `partialGradU g` is jointly continuous in $(x, u)$. -/
theorem continuous_partialGradU {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU g p.1 p.2) :=
  continuous_pi fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single j 1)).continuous).comp
      (continuous_fderiv_of_contDiff_two hg)

/-- If $\mathrm{uncurry}\,g$ is $C^3$, `partialGradU g` is $C^2$ in $(x, u)$. -/
theorem contDiff_two_partialGradU {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) :
    ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU g p.1 p.2) := by
  have hf : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry g)) := (contDiff_succ_iff_fderiv.1 hg).2.2
  rw [contDiff_pi]
  intro j
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), Pi.single j 1)).contDiff).comp hf

/-- If $\mathrm{uncurry}\,F$ is $C^2$, `jacobianX F` is jointly continuous in $(x, u)$. -/
theorem continuous_jacobianX {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ jacobianX F p.1 p.2) := by
  refine continuous_matrix fun a i ↦ ?_
  have h1 : Continuous (fun p ↦ fderiv ℝ (Function.uncurry F) p (Pi.single i 1, 0)) :=
    ((ContinuousLinearMap.apply ℝ (Fin k → ℝ) (Pi.single i 1, 0)).continuous).comp
      (continuous_fderiv_of_contDiff_two hF)
  exact (continuous_apply a).comp h1

/-- If $\mathrm{uncurry}\,F$ is $C^2$, `jacobianU F` is jointly continuous in $(x, u)$. -/
theorem continuous_jacobianU {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ jacobianU F p.1 p.2) := by
  refine continuous_matrix fun a j ↦ ?_
  have h1 : Continuous (fun p ↦ fderiv ℝ (Function.uncurry F) p (0, Pi.single j 1)) :=
    ((ContinuousLinearMap.apply ℝ (Fin k → ℝ) (0, Pi.single j 1)).continuous).comp
      (continuous_fderiv_of_contDiff_two hF)
  exact (continuous_apply a).comp h1

/-- If $\mathrm{uncurry}\,g$ is $C^2$, `partialHessXX g` is jointly continuous in $(x, u)$. -/
theorem continuous_partialHessXX {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialHessXX g p.1 p.2) := by
  refine continuous_matrix fun i k ↦ ?_
  have h1 := ((ContinuousLinearMap.apply ℝ (((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ)
    (Pi.single i 1, 0)).continuous).comp (continuous_snd_fderiv_of_contDiff_two hg)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1, 0)).continuous).comp h1

/-- If $\mathrm{uncurry}\,g$ is $C^2$, `partialHessUU g` is jointly continuous in $(x, u)$. -/
theorem continuous_partialHessUU {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialHessUU g p.1 p.2) := by
  refine continuous_matrix fun j l ↦ ?_
  have h1 := ((ContinuousLinearMap.apply ℝ (((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ)
    (0, Pi.single j 1)).continuous).comp (continuous_snd_fderiv_of_contDiff_two hg)
  exact ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single l 1)).continuous).comp h1

/-- If $\mathrm{uncurry}\,g$ is $C^2$, `partialHessXU g` is jointly continuous in $(x, u)$. -/
theorem continuous_partialHessXU {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialHessXU g p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have h1 := ((ContinuousLinearMap.apply ℝ (((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ)
    (Pi.single i 1, 0)).continuous).comp (continuous_snd_fderiv_of_contDiff_two hg)
  exact ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single j 1)).continuous).comp h1

/-- If $\mathrm{uncurry}\,g$ is $C^2$, `partialHessUX g` is jointly continuous in $(x, u)$. -/
theorem continuous_partialHessUX {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialHessUX g p.1 p.2) :=
  (continuous_partialHessXU hg).matrix_transpose

/-- If $\mathrm{uncurry}\,F$ is $C^r$, each component $(x, u) \mapsto F(x, u)_a$ is $C^r$. -/
theorem contDiff_component {r : ℕ∞} {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)}
    (hF : ContDiff ℝ r (Function.uncurry F)) (a : Fin k) :
    ContDiff ℝ r (Function.uncurry fun x u ↦ F x u a) := by
  have h1 : (Function.uncurry fun x u ↦ F x u a) =
      (ContinuousLinearMap.proj (R := ℝ) a) ∘ (Function.uncurry F) := by
    ext p; rfl
  rw [h1]
  exact (ContinuousLinearMap.proj (R := ℝ) a).contDiff.comp hF

/-- Fréchet derivative of `gradVec φ` at $x$ applied to $\delta x$ equals
$\nabla^2 \varphi(x) \delta x$ whenever $\varphi$ is $C^2$. -/
theorem fderiv_gradVec_eq_hessianMat_mulVec {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x dx : Fin n → ℝ) :
    fderiv ℝ (gradVec φ) x dx = hessianMat φ x *ᵥ dx := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (contDiff_one_fderiv_of_contDiff_two hφ).differentiable one_ne_zero x
  have hcomp_all : ∀ k : Fin n, HasFDerivAt (fun x' ↦ gradVec φ x' k)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : Fin n → ℝ)).comp
        (fderiv ℝ (fderiv ℝ φ) x)) x := by
    intro k
    have heq : (fun x' ↦ gradVec φ x' k) =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : Fin n → ℝ)) ∘ fderiv ℝ φ := by
      ext x'; simp [gradVec_apply]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ
      (Pi.single k (1 : ℝ) : Fin n → ℝ)).hasFDerivAt.comp x hdiff.hasFDerivAt
  ext i
  have hpi : fderiv ℝ (gradVec φ) x dx i = fderiv ℝ (fun x' ↦ gradVec φ x' i) x dx := by
    change fderiv ℝ (fun x' k ↦ gradVec φ x' k) x dx i = _
    rw [fderiv_pi fun k ↦ (hcomp_all k).differentiableAt]
    rfl
  rw [hpi, (hcomp_all i).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,
    hφ.contDiffAt.isSymmSndFDerivAt (by norm_num) dx (Pi.single i (1 : ℝ))]
  have hsum : ∑ j : Fin n, dx j • (Pi.single j (1 : ℝ) : Fin n → ℝ) = dx := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [← hsum]
  simp [map_sum, map_smul, mulVec, dotProduct, hessianMat_apply, mul_comm]

/-- Fréchet derivative of `(x, u) ↦ partialGradX g x u` at $(x, u)$ applied to $(\delta x,
\delta u)$ equals $g_{xx}(x, u) \delta x + g_{xu}(x, u) \delta u$ when $\mathrm{uncurry}\,g$ is
$C^2$. -/
theorem fderiv_partialGradX_eq_partialHess {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (x dx : Fin n → ℝ) (u du : Fin m → ℝ) :
    fderiv ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX g p.1 p.2) (x, u) (dx, du) =
      partialHessXX g x u *ᵥ dx + partialHessXU g x u *ᵥ du := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (x, u) :=
    (contDiff_one_fderiv_of_contDiff_two hg).differentiable one_ne_zero (x, u)
  have hcomp_all : ∀ k : Fin n,
      HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX g p.1 p.2 k)
        ((ContinuousLinearMap.apply ℝ ℝ
          ((Pi.single k (1 : ℝ) : Fin n → ℝ), (0 : Fin m → ℝ))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u))) (x, u) := by
    intro k
    have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX g p.1 p.2 k) =
        (ContinuousLinearMap.apply ℝ ℝ ((Pi.single k (1 : ℝ) : Fin n → ℝ), (0 : Fin m → ℝ))) ∘
          fderiv ℝ (Function.uncurry g) := by
      ext p; simp [partialGradX_apply]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ
      ((Pi.single k (1 : ℝ) : Fin n → ℝ), (0 : Fin m → ℝ))).hasFDerivAt.comp
      (x, u) hdiff.hasFDerivAt
  ext i
  have hpi :
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX g p.1 p.2) (x, u) (dx, du) i =
        fderiv ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX g p.1 p.2 i) (x, u)
          (dx, du) := by
    change fderiv ℝ (fun p k ↦ partialGradX g p.1 p.2 k) (x, u) (dx, du) i = _
    rw [fderiv_pi fun k ↦ (hcomp_all k).differentiableAt]
    rfl
  rw [hpi, (hcomp_all i).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hg.contDiffAt.isSymmSndFDerivAt (by norm_num) (dx, du)
      ((Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : Fin m → ℝ))]
  let L := fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u)
    ((Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : Fin m → ℝ))
  change L (dx, du) = (partialHessXX g x u *ᵥ dx + partialHessXU g x u *ᵥ du) i
  have hprod :
      (∑ k : Fin n, dx k • ((Pi.single k (1 : ℝ) : Fin n → ℝ), (0 : Fin m → ℝ))) +
        (∑ j : Fin m, du j • ((0 : Fin n → ℝ), (Pi.single j (1 : ℝ) : Fin m → ℝ))) =
        (dx, du) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  rw [← hprod, L.map_add, map_sum, map_sum]
  simp only [Pi.add_apply, mulVec, dotProduct, partialHessXX_apply, partialHessXU_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, mul_comm]

/-- Fréchet derivative of `(x, u) ↦ partialGradU g x u` at $(x, u)$ applied to $(\delta x,
\delta u)$ equals $g_{ux}(x, u) \delta x + g_{uu}(x, u) \delta u$ when $\mathrm{uncurry}\,g$ is
$C^2$. -/
theorem fderiv_partialGradU_eq_partialHess {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (x dx : Fin n → ℝ) (u du : Fin m → ℝ) :
    fderiv ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU g p.1 p.2) (x, u) (dx, du) =
      partialHessUX g x u *ᵥ dx + partialHessUU g x u *ᵥ du := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (x, u) :=
    (contDiff_one_fderiv_of_contDiff_two hg).differentiable one_ne_zero (x, u)
  have hcomp_all : ∀ k : Fin m,
      HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU g p.1 p.2 k)
        ((ContinuousLinearMap.apply ℝ ℝ
          ((0 : Fin n → ℝ), (Pi.single k (1 : ℝ) : Fin m → ℝ))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u))) (x, u) := by
    intro k
    have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU g p.1 p.2 k) =
        (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (Pi.single k (1 : ℝ) : Fin m → ℝ))) ∘
          fderiv ℝ (Function.uncurry g) := by
      ext p; simp [partialGradU_apply]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ
      ((0 : Fin n → ℝ), (Pi.single k (1 : ℝ) : Fin m → ℝ))).hasFDerivAt.comp
      (x, u) hdiff.hasFDerivAt
  ext j
  have hpi :
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU g p.1 p.2) (x, u) (dx, du) j =
        fderiv ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU g p.1 p.2 j) (x, u)
          (dx, du) := by
    change fderiv ℝ (fun p k ↦ partialGradU g p.1 p.2 k) (x, u) (dx, du) j = _
    rw [fderiv_pi fun k ↦ (hcomp_all k).differentiableAt]
    rfl
  rw [hpi, (hcomp_all j).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hg.contDiffAt.isSymmSndFDerivAt (by norm_num) (dx, du)
      ((0 : Fin n → ℝ), (Pi.single j (1 : ℝ) : Fin m → ℝ))]
  let L := fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u)
    ((0 : Fin n → ℝ), (Pi.single j (1 : ℝ) : Fin m → ℝ))
  change L (dx, du) = (partialHessUX g x u *ᵥ dx + partialHessUU g x u *ᵥ du) j
  have hprod :
      (∑ i : Fin n, dx i • ((Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : Fin m → ℝ))) +
        (∑ l : Fin m, du l • ((0 : Fin n → ℝ), (Pi.single l (1 : ℝ) : Fin m → ℝ))) =
        (dx, du) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  rw [← hprod, L.map_add, map_sum, map_sum]
  simp only [Pi.add_apply, mulVec, dotProduct, partialHessUX_apply, partialHessXU_apply,
    partialHessUU_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, mul_comm]
    dsimp only [L]
    rw [hg.contDiffAt.isSymmSndFDerivAt (by norm_num)
      ((0 : Fin n → ℝ), Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ), (0 : Fin m → ℝ))]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, mul_comm]

end CoordinateContinuity

/-! ### 2. Stage Lagrangian Derivative Decompositions and Continuity -/

namespace OptimalControlProblem
variable {n m l N : ℕ}

private lemma hasFDerivAt_stageLagrangian_uncurry (P : OptimalControlProblem n m l N)
    {x : Fin n → ℝ} {u : Fin m → ℝ} (s : Fin l → ℝ)
    (hq : DifferentiableAt ℝ (Function.uncurry P.q) (x, u))
    (hc : DifferentiableAt ℝ (Function.uncurry P.c) (x, u)) :
    HasFDerivAt (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s)
      (fderiv ℝ (Function.uncurry P.q) (x, u) +
        ∑ a : Fin l, s a • ((ContinuousLinearMap.proj (R := ℝ) a).comp
          (fderiv ℝ (Function.uncurry P.c) (x, u)))) (x, u) := by
  have heq : (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) =
      fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        Function.uncurry P.q p + ∑ a : Fin l, s a •
          (ContinuousLinearMap.proj (R := ℝ) a (Function.uncurry P.c p)) := by
    ext p; simp [Function.uncurry, stageLagrangian_def, dotProduct]
  rw [heq]
  refine hq.hasFDerivAt.add ?_
  exact HasFDerivAt.fun_sum fun a _ ↦
    ((((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt).comp (x, u)
      hc.hasFDerivAt).const_smul (s a))

/-- Decomposition $\ell_x(x, u, s) = q_x(x, u) + c_x(x, u)^T s$ when $q$ and $c$ are
differentiable at $(x, u)$. -/
theorem stageLagrangianX_eq (P : OptimalControlProblem n m l N)
    {x : Fin n → ℝ} {u : Fin m → ℝ} (s : Fin l → ℝ)
    (hq : DifferentiableAt ℝ (Function.uncurry P.q) (x, u))
    (hc : DifferentiableAt ℝ (Function.uncurry P.c) (x, u)) :
    P.stageLagrangianX x u s = partialGradX P.q x u + (jacobianX P.c x u)ᵀ *ᵥ s := by
  ext i
  rw [stageLagrangianX_def, partialGradX_apply,
    (P.hasFDerivAt_stageLagrangian_uncurry s hq hc).fderiv]
  simp [mulVec, dotProduct, partialGradX_apply, jacobianX_apply, mul_comm]

/-- Decomposition $\ell_u(x, u, s) = q_u(x, u) + c_u(x, u)^T s$ when $q$ and $c$ are
differentiable at $(x, u)$. -/
theorem stageLagrangianU_eq (P : OptimalControlProblem n m l N)
    {x : Fin n → ℝ} {u : Fin m → ℝ} (s : Fin l → ℝ)
    (hq : DifferentiableAt ℝ (Function.uncurry P.q) (x, u))
    (hc : DifferentiableAt ℝ (Function.uncurry P.c) (x, u)) :
    P.stageLagrangianU x u s = partialGradU P.q x u + (jacobianU P.c x u)ᵀ *ᵥ s := by
  ext j
  rw [stageLagrangianU_def, partialGradU_apply,
    (P.hasFDerivAt_stageLagrangian_uncurry s hq hc).fderiv]
  simp [mulVec, dotProduct, partialGradU_apply, jacobianU_apply, mul_comm]

private lemma fderiv_snd_stageLagrangian_eq (P : OptimalControlProblem n m l N)
    {x : Fin n → ℝ} {u : Fin m → ℝ} (s : Fin l → ℝ) (hP : P.IsC2) :
    fderiv ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s)) (x, u) =
      fderiv ℝ (fderiv ℝ (Function.uncurry P.q)) (x, u) +
        ∑ a : Fin l, s a •
          fderiv ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.c x' u' a)) (x, u) := by
  have hq1 : ∀ p, DifferentiableAt ℝ (Function.uncurry P.q) p :=
    fun p ↦ (hP.2.2.1.of_le one_le_two).differentiable one_ne_zero p
  have hc1 : ∀ p, DifferentiableAt ℝ (Function.uncurry P.c) p :=
    fun p ↦ (hP.2.1.of_le one_le_two).differentiable one_ne_zero p
  have hfeq : fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) =
      fun p ↦ fderiv ℝ (Function.uncurry P.q) p +
        ∑ a : Fin l, s a • fderiv ℝ (Function.uncurry fun x' u' ↦ P.c x' u' a) p := by
    ext p : 1
    rw [(P.hasFDerivAt_stageLagrangian_uncurry s (hq1 p) (hc1 p)).fderiv]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hca : (Function.uncurry fun x' u' ↦ P.c x' u' a) =
        (ContinuousLinearMap.proj (R := ℝ) a) ∘ (Function.uncurry P.c) := by ext q; rfl
    rw [hca]
    exact ((((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt).comp p
      (hc1 p).hasFDerivAt).fderiv).symm
  rw [hfeq]
  have hq2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry P.q)) (x, u) :=
    (contDiff_one_fderiv_of_contDiff_two hP.2.2.1).differentiable one_ne_zero (x, u)
  have hc2 : ∀ a : Fin l,
      DifferentiableAt ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.c x' u' a)) (x, u) :=
    fun a ↦ (contDiff_one_fderiv_of_contDiff_two
      (contDiff_component hP.2.1 a)).differentiable one_ne_zero (x, u)
  have hsum : HasFDerivAt (fun p ↦ ∑ a : Fin l, s a •
      fderiv ℝ (Function.uncurry fun x' u' ↦ P.c x' u' a) p)
      (∑ a : Fin l, s a • fderiv ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.c x' u' a)) (x, u))
      (x, u) :=
    HasFDerivAt.fun_sum fun a _ ↦ ((hc2 a).hasFDerivAt.const_smul (s a))
  exact (hq2.hasFDerivAt.add hsum).fderiv

/-- Decomposition $\ell_{xx}(x, u, s) = q_{xx}(x, u) + s \cdot c_{xx}(x, u)$ under $C^2$. -/
theorem stageLagrangianXX_eq (P : OptimalControlProblem n m l N)
    (hP : P.IsC2) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianXX x u s =
      partialHessXX P.q x u + tensorContract s (tensorXX P.c x u) := by
  ext i k
  rw [stageLagrangianXX_def, partialHessXX_apply, P.fderiv_snd_stageLagrangian_eq s hP]
  simp [tensorContract_apply, tensorXX_apply, partialHessXX_apply]

/-- Decomposition $\ell_{uu}(x, u, s) = q_{uu}(x, u) + s \cdot c_{uu}(x, u)$ under $C^2$. -/
theorem stageLagrangianUU_eq (P : OptimalControlProblem n m l N)
    (hP : P.IsC2) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianUU x u s =
      partialHessUU P.q x u + tensorContract s (tensorUU P.c x u) := by
  ext j l'
  rw [stageLagrangianUU_def, partialHessUU_apply, P.fderiv_snd_stageLagrangian_eq s hP]
  simp [tensorContract_apply, tensorUU_apply, partialHessUU_apply]

/-- Decomposition $\ell_{xu}(x, u, s) = q_{xu}(x, u) + s \cdot c_{xu}(x, u)$ under $C^2$. -/
theorem stageLagrangianXU_eq (P : OptimalControlProblem n m l N)
    (hP : P.IsC2) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianXU x u s =
      partialHessXU P.q x u + tensorContract s (tensorXU P.c x u) := by
  ext i j
  rw [stageLagrangianXU_def, partialHessXU_apply, P.fderiv_snd_stageLagrangian_eq s hP]
  simp [tensorContract_apply, tensorXU_apply, partialHessXU_apply]

/-- Decomposition $\ell_{ux}(x, u, s) = q_{ux}(x, u) + s \cdot c_{ux}(x, u)$ under $C^2$. -/
theorem stageLagrangianUX_eq (P : OptimalControlProblem n m l N)
    (hP : P.IsC2) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    P.stageLagrangianUX x u s =
      partialHessUX P.q x u + tensorContract s (tensorUX P.c x u) := by
  rw [stageLagrangianUX_def, P.stageLagrangianXU_eq hP, Matrix.transpose_add,
    tensorContract_transpose]
  rfl

end OptimalControlProblem

/-! ### 3. Local Boundedness, Open Invertibility, and Quadratic Taylor Remainders -/

section TaylorBounds

/-- If a matrix-valued map $M : X \to \mathbb{R}^{\iota \times \iota}$ is continuous at $x_0$ and
$M(x_0)$ is invertible, then $M(x)$ is invertible for all $x$ in a neighborhood of $x_0$. -/
theorem eventually_isUnit_matrix {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {M : X → Matrix ι ι ℝ} {x₀ : X} (hcont : ContinuousAt M x₀) (hunit : IsUnit (M x₀)) :
    ∀ᶠ x in 𝓝 x₀, IsUnit (M x) := by
  have hdet0 : (M x₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (M x₀)).1 hunit).ne_zero
  have hcdet : ContinuousAt (fun x ↦ (M x).det) x₀ :=
    continuous_id.matrix_det.continuousAt.comp hcont
  filter_upwards [hcdet.eventually_ne hdet0] with x hx
  exact (Matrix.isUnit_iff_isUnit_det (M x)).2 (IsUnit.mk0 _ hx)

/-- If a finite family of maps $g_t : E \to F$ is continuous at $z_0$, there exist $\bar\varepsilon
\in (0, 1]$ and $B \ge 0$ such that $\|g_t(z)\| \le B$ for all $t$ and all $z \in
\overline{B}(z_0, \bar\varepsilon)$. -/
theorem exists_closedBall_bound_of_continuousAt_family {E F ι : Type*} [Finite ι]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {g : ι → E → F} {z₀ : E} (hcont : ∀ t, ContinuousAt (g t) z₀) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ B ≥ 0, ∀ t, ∀ z ∈ Metric.closedBall z₀ ε, ‖g t z‖ ≤ B := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
      exact ⟨1, zero_lt_one, le_rfl, 0, le_rfl, fun t ↦ IsEmpty.elim ‹IsEmpty ι› t⟩
  | inr _ =>
      let _ : Fintype ι := Fintype.ofFinite ι
      have hev : ∀ᶠ z in 𝓝 z₀, ∀ t : ι, ‖g t z‖ ≤ ∑ s : ι, ‖g s z₀‖ + 1 := by
        rw [eventually_all]
        intro t
        have h1 : ∀ᶠ z in 𝓝 z₀, dist (g t z) (g t z₀) < 1 :=
          Metric.continuousAt_iff'.1 (hcont t) 1 zero_lt_one
        filter_upwards [h1] with z hz
        rw [dist_eq_norm] at hz
        have hle : ‖g t z₀‖ ≤ ∑ s : ι, ‖g s z₀‖ :=
          Finset.single_le_sum (fun s _ ↦ norm_nonneg (g s z₀)) (Finset.mem_univ t)
        have htri : ‖g t z‖ ≤ ‖g t z₀‖ + ‖g t z - g t z₀‖ := norm_le_insert' (g t z) (g t z₀)
        linarith
      rcases Metric.eventually_nhds_iff_ball.1 hev with ⟨δ, hδ_pos, hδ⟩
      refine ⟨min (δ / 2) 1, lt_min (half_pos hδ_pos) zero_lt_one, min_le_right _ _,
        ∑ s : ι, ‖g s z₀‖ + 1,
        add_nonneg (Finset.sum_nonneg fun s _ ↦ norm_nonneg _) zero_le_one,
        fun t z hz ↦ hδ z ?_ t⟩
      rw [Metric.mem_ball]
      calc dist z z₀ ≤ min (δ / 2) 1 := Metric.mem_closedBall.1 hz
        _ ≤ δ / 2 := min_le_left _ _
        _ < δ := half_lt_self hδ_pos

/-- **Closed-ball Lipschitz and quadratic Taylor remainder theorem for $C^2$ maps**: on any closed
ball $\overline{B}(z_0, R)$ in a finite-dimensional real normed space $E$, a $C^2$ map
$\Phi : E \to F$ admits a uniform constant $L \ge 0$ such that for all $y, z \in
\overline{B}(z_0, R)$,
$\|\Phi(y) - \Phi(z)\| \le L \|y - z\|$ and
$\|\Phi(y) - \Phi(z) - D\Phi(z)(y - z)\| \le L \|y - z\|^2$. -/
theorem exists_quad_taylor_bound_on_closedBall {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) (z₀ : E) (R : ℝ) :
    ∃ L ≥ 0, ∀ y ∈ Metric.closedBall z₀ R, ∀ z ∈ Metric.closedBall z₀ R,
      ‖Φ y - Φ z‖ ≤ L * ‖y - z‖ ∧
        ‖Φ y - Φ z - fderiv ℝ Φ z (y - z)‖ ≤ L * ‖y - z‖ ^ 2 := by
  let S := Metric.closedBall z₀ R
  have hcomp : IsCompact S := isCompact_closedBall z₀ R
  have hconv : Convex ℝ S := convex_closedBall z₀ R
  have hcont1 : ContinuousOn (fderiv ℝ Φ) S :=
    (continuous_fderiv_of_contDiff_two hΦ).continuousOn
  have hcont2 : ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) S :=
    (continuous_snd_fderiv_of_contDiff_two hΦ).continuousOn
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hcont1
  obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn hcont2
  let L := max 0 (max M₁ M₂)
  have hL0 : 0 ≤ L := le_max_left 0 _
  have hLM₁ : M₁ ≤ L := (le_max_left M₁ M₂).trans (le_max_right 0 _)
  have hLM₂ : M₂ ≤ L := (le_max_right M₁ M₂).trans (le_max_right 0 _)
  have hdiff1 : ∀ w ∈ S, DifferentiableAt ℝ Φ w :=
    fun w _ ↦ (hΦ.of_le one_le_two).differentiable one_ne_zero w
  have hdiff2 : ∀ w ∈ S, DifferentiableAt ℝ (fderiv ℝ Φ) w :=
    fun w _ ↦ (contDiff_one_fderiv_of_contDiff_two hΦ).differentiable one_ne_zero w
  refine ⟨L, hL0, fun y hy z hz ↦ ⟨?_, ?_⟩⟩
  · exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff1
      (fun w hw ↦ (hM₁ w hw).trans hLM₁) hz hy
  · have hseg_sub : segment ℝ z y ⊆ S := hconv.segment_subset hz hy
    have hseg_conv : Convex ℝ (segment ℝ z y) := convex_segment z y
    have hbound : ∀ w ∈ segment ℝ z y, ‖fderiv ℝ Φ w - fderiv ℝ Φ z‖ ≤ L * ‖y - z‖ := by
      intro w hw
      have h1 : ‖fderiv ℝ Φ w - fderiv ℝ Φ z‖ ≤ L * ‖w - z‖ :=
        hconv.norm_image_sub_le_of_norm_fderiv_le hdiff2
          (fun u hu ↦ (hM₂ u hu).trans hLM₂) hz (hseg_sub hw)
      have h2 : ‖w - z‖ ≤ ‖y - z‖ := by
        rcases hw with ⟨a, b, _, hb, hab, rfl⟩
        have hwz : a • z + b • y - z = b • (y - z) := by
          calc a • z + b • y - z
            _ = a • z + b • y - (a + b) • z := by rw [hab, one_smul]
            _ = b • (y - z) := by rw [add_smul, smul_sub]; abel
        rw [hwz, norm_smul, Real.norm_of_nonneg hb]
        have hb1 : b ≤ 1 := by linarith
        simpa using mul_le_mul_of_nonneg_right hb1 (norm_nonneg (y - z))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL0)
    have hres := hseg_conv.norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw ↦ hdiff1 w (hseg_sub hw)) hbound (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
    simpa [sq, mul_assoc] using hres

end TaylorBounds

/-! ### 4. Coordinate Quadratic Taylor Bounds for Optimal Control Maps -/

section QuadTaylorHelpers
variable {n m : ℕ}

/-- Closed-ball bound and quadratic Taylor remainder for the state gradient of a $C^3$ scalar
function $g : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$. -/
theorem partialGradX_quad_taylor_bound {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) (p₀ : (Fin n → ℝ) × (Fin m → ℝ)) (R : ℝ) :
    ∃ L ≥ 0, ∀ x y : Fin n → ℝ, ∀ u v : Fin m → ℝ,
      (x, u) ∈ Metric.closedBall p₀ R → (y, v) ∈ Metric.closedBall p₀ R →
      ‖partialGradX g y v - partialGradX g x u‖ ≤ L * ‖(y - x, v - u)‖ ∧
        ‖partialGradX g y v - partialGradX g x u -
            (partialHessXX g x u *ᵥ (y - x) + partialHessXU g x u *ᵥ (v - u))‖ ≤
          L * ‖(y - x, v - u)‖ ^ 2 := by
  have h2 := contDiff_two_partialGradX hg
  obtain ⟨L, hL0, hL⟩ := exists_quad_taylor_bound_on_closedBall h2 p₀ R
  refine ⟨L, hL0, fun x y u v hxu hyv ↦ ?_⟩
  obtain ⟨hLip, hTay⟩ := hL (y, v) hyv (x, u) hxu
  have hsub : (y, v) - (x, u) = (y - x, v - u) := rfl
  rw [hsub] at hLip hTay
  have hfd := fderiv_partialGradX_eq_partialHess (hg.of_le (by norm_num)) x (y - x) u (v - u)
  exact ⟨hLip, by simpa [hfd] using hTay⟩

/-- Closed-ball bound and quadratic Taylor remainder for the control gradient of a $C^3$ scalar
function $g : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$. -/
theorem partialGradU_quad_taylor_bound {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) (p₀ : (Fin n → ℝ) × (Fin m → ℝ)) (R : ℝ) :
    ∃ L ≥ 0, ∀ x y : Fin n → ℝ, ∀ u v : Fin m → ℝ,
      (x, u) ∈ Metric.closedBall p₀ R → (y, v) ∈ Metric.closedBall p₀ R →
      ‖partialGradU g y v - partialGradU g x u‖ ≤ L * ‖(y - x, v - u)‖ ∧
        ‖partialGradU g y v - partialGradU g x u -
            (partialHessUX g x u *ᵥ (y - x) + partialHessUU g x u *ᵥ (v - u))‖ ≤
          L * ‖(y - x, v - u)‖ ^ 2 := by
  have h2 := contDiff_two_partialGradU hg
  obtain ⟨L, hL0, hL⟩ := exists_quad_taylor_bound_on_closedBall h2 p₀ R
  refine ⟨L, hL0, fun x y u v hxu hyv ↦ ?_⟩
  obtain ⟨hLip, hTay⟩ := hL (y, v) hyv (x, u) hxu
  have hsub : (y, v) - (x, u) = (y - x, v - u) := rfl
  rw [hsub] at hLip hTay
  have hfd := fderiv_partialGradU_eq_partialHess (hg.of_le (by norm_num)) x (y - x) u (v - u)
  exact ⟨hLip, by simpa [hfd] using hTay⟩

/-- Closed-ball bound and quadratic Taylor remainder for a vector-valued $C^2$ map
$F : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^k$. -/
theorem vec_quad_taylor_bound {k : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (p₀ : (Fin n → ℝ) × (Fin m → ℝ)) (R : ℝ) :
    ∃ L ≥ 0, ∀ x y : Fin n → ℝ, ∀ u v : Fin m → ℝ,
      (x, u) ∈ Metric.closedBall p₀ R → (y, v) ∈ Metric.closedBall p₀ R →
      ‖F y v - F x u‖ ≤ L * ‖(y - x, v - u)‖ ∧
        ‖F y v - F x u - (jacobianX F x u *ᵥ (y - x) + jacobianU F x u *ᵥ (v - u))‖ ≤
          L * ‖(y - x, v - u)‖ ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := exists_quad_taylor_bound_on_closedBall hF p₀ R
  refine ⟨L, hL0, fun x y u v hxu hyv ↦ ?_⟩
  obtain ⟨hLip, hTay⟩ := hL (y, v) hyv (x, u) hxu
  have hsub : (y, v) - (x, u) = (y - x, v - u) := rfl
  rw [hsub] at hLip hTay
  have hfd := fderiv_vec_uncurry_eq_jacobian F x (y - x) u (v - u)
  exact ⟨hLip, by simpa [Function.uncurry, hfd] using hTay⟩

/-- Closed-ball bound and quadratic Taylor remainder for `gradVec φ` of a $C^3$ terminal cost
$\varphi : \mathbb{R}^n \to \mathbb{R}$. -/
theorem gradVec_quad_taylor_bound {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (x₀ : Fin n → ℝ) (R : ℝ) :
    ∃ L ≥ 0, ∀ x y : Fin n → ℝ,
      x ∈ Metric.closedBall x₀ R → y ∈ Metric.closedBall x₀ R →
      ‖gradVec φ y - gradVec φ x‖ ≤ L * ‖y - x‖ ∧
        ‖gradVec φ y - gradVec φ x - hessianMat φ x *ᵥ (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := exists_quad_taylor_bound_on_closedBall (contDiff_two_gradVec hφ) x₀ R
  refine ⟨L, hL0, fun x y hx hy ↦ ?_⟩
  obtain ⟨hLip, hTay⟩ := hL y hy x hx
  have hfd := fderiv_gradVec_eq_hessianMat_mulVec (hφ.of_le (by norm_num)) x (y - x)
  exact ⟨hLip, by simpa [hfd] using hTay⟩

private lemma jacobianX_transpose_mulVec_single_eq {k : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (a : Fin k) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (jacobianX F x u)ᵀ *ᵥ (Pi.single a (1 : ℝ)) =
      partialGradX (fun x' u' ↦ F x' u' a) x u := by
  ext i
  have hc : (Function.uncurry fun x'' u'' ↦ F x'' u'' a) =
      (ContinuousLinearMap.proj (R := ℝ) a) ∘ Function.uncurry F := by
    ext p; rfl
  have hdiff : DifferentiableAt ℝ (Function.uncurry F) (x, u) :=
    (hF.of_le (by norm_num)).differentiable one_ne_zero (x, u)
  have hcomp_f : fderiv ℝ (Function.uncurry fun x'' u'' ↦ F x'' u'' a) (x, u) =
      (ContinuousLinearMap.proj (R := ℝ) a).comp (fderiv ℝ (Function.uncurry F) (x, u)) := by
    rw [hc]
    exact (((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt).comp (x, u)
      hdiff.hasFDerivAt).fderiv
  simp only [mulVec, dotProduct, Matrix.transpose_apply, jacobianX_apply, partialGradX_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hcomp_f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private lemma jacobianU_transpose_mulVec_single_eq {k : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (a : Fin k) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (jacobianU F x u)ᵀ *ᵥ (Pi.single a (1 : ℝ)) =
      partialGradU (fun x' u' ↦ F x' u' a) x u := by
  ext j
  have hc : (Function.uncurry fun x'' u'' ↦ F x'' u'' a) =
      (ContinuousLinearMap.proj (R := ℝ) a) ∘ Function.uncurry F := by
    ext p; rfl
  have hdiff : DifferentiableAt ℝ (Function.uncurry F) (x, u) :=
    (hF.of_le (by norm_num)).differentiable one_ne_zero (x, u)
  have hcomp_f : fderiv ℝ (Function.uncurry fun x'' u'' ↦ F x'' u'' a) (x, u) =
      (ContinuousLinearMap.proj (R := ℝ) a).comp (fderiv ℝ (Function.uncurry F) (x, u)) := by
    rw [hc]
    exact (((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt).comp (x, u)
      hdiff.hasFDerivAt).fderiv
  simp only [mulVec, dotProduct, Matrix.transpose_apply, jacobianU_apply, partialGradU_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hcomp_f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- Closed-ball quadratic Taylor remainder for `(x, u) ↦ (jacobianX F x u)ᵀ *ᵥ w` with fixed
multiplier vector `w : Fin k → ℝ` when `F` is $C^3$. -/
theorem jacobianX_transpose_mulVec_fixed_quad_taylor_bound {k : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (p₀ : (Fin n → ℝ) × (Fin m → ℝ)) (R : ℝ) :
    ∃ L ≥ 0, ∀ (w_vec : Fin k → ℝ) (x y : Fin n → ℝ) (u v : Fin m → ℝ),
      (x, u) ∈ Metric.closedBall p₀ R → (y, v) ∈ Metric.closedBall p₀ R →
      ‖(jacobianX F y v)ᵀ *ᵥ w_vec - (jacobianX F x u)ᵀ *ᵥ w_vec‖ ≤
          L * ‖w_vec‖ * ‖(y - x, v - u)‖ ∧
        ‖(jacobianX F y v)ᵀ *ᵥ w_vec - (jacobianX F x u)ᵀ *ᵥ w_vec -
            (tensorContract w_vec (tensorXX F x u) *ᵥ (y - x) +
              tensorContract w_vec (tensorXU F x u) *ᵥ (v - u))‖ ≤
          L * ‖w_vec‖ * ‖(y - x, v - u)‖ ^ 2 := by
  classical
  have hcomp : ∀ a : Fin k, ∃ L_a ≥ 0, ∀ (x y : Fin n → ℝ) (u v : Fin m → ℝ),
      (x, u) ∈ Metric.closedBall p₀ R → (y, v) ∈ Metric.closedBall p₀ R →
      ‖partialGradX (fun x' u' ↦ F x' u' a) y v -
          partialGradX (fun x' u' ↦ F x' u' a) x u‖ ≤ L_a * ‖(y - x, v - u)‖ ∧
        ‖partialGradX (fun x' u' ↦ F x' u' a) y v -
            partialGradX (fun x' u' ↦ F x' u' a) x u -
            (tensorXX F x u a *ᵥ (y - x) + tensorXU F x u a *ᵥ (v - u))‖ ≤
          L_a * ‖(y - x, v - u)‖ ^ 2 := fun a ↦
    partialGradX_quad_taylor_bound (contDiff_component hF a) p₀ R
  choose L_a hL_a0 hL_a using hcomp
  let L₀ : ℝ := ∑ a : Fin k, L_a a
  have hL₀ : 0 ≤ L₀ := Finset.sum_nonneg fun a _ ↦ hL_a0 a
  refine ⟨(k : ℝ) * L₀, by positivity, fun w_vec x y u v hxu hyv ↦ ?_⟩
  have hlin : ∀ M : Matrix (Fin k) (Fin n) ℝ,
      Mᵀ *ᵥ w_vec = ∑ a : Fin k, w_vec a • (Mᵀ *ᵥ (Pi.single a (1 : ℝ))) := by
    intro M
    ext i
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hcontract_x : tensorContract w_vec (tensorXX F x u) *ᵥ (y - x) =
      ∑ a : Fin k, w_vec a • (tensorXX F x u a *ᵥ (y - x)) := by
    ext i
    simp only [mulVec, dotProduct, tensorContract_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcontract_u : tensorContract w_vec (tensorXU F x u) *ᵥ (v - u) =
      ∑ a : Fin k, w_vec a • (tensorXU F x u a *ᵥ (v - u)) := by
    ext i
    simp only [mulVec, dotProduct, tensorContract_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hbound : ∀ a : Fin k,
      ‖(jacobianX F y v)ᵀ *ᵥ Pi.single a 1 - (jacobianX F x u)ᵀ *ᵥ Pi.single a 1‖ ≤
          L₀ * ‖(y - x, v - u)‖ ∧
        ‖(jacobianX F y v)ᵀ *ᵥ Pi.single a 1 - (jacobianX F x u)ᵀ *ᵥ Pi.single a 1 -
            (tensorXX F x u a *ᵥ (y - x) + tensorXU F x u a *ᵥ (v - u))‖ ≤
          L₀ * ‖(y - x, v - u)‖ ^ 2 := by
    intro a
    rw [jacobianX_transpose_mulVec_single_eq hF a y v,
      jacobianX_transpose_mulVec_single_eq hF a x u]
    obtain ⟨h1, h2⟩ := hL_a a x y u v hxu hyv
    have hle : L_a a ≤ L₀ := Finset.single_le_sum (fun b _ ↦ hL_a0 b) (Finset.mem_univ a)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩
  constructor
  · rw [hlin (jacobianX F y v), hlin (jacobianX F x u), ← Finset.sum_sub_distrib]
    calc ‖∑ a : Fin k, (w_vec a • ((jacobianX F y v)ᵀ *ᵥ Pi.single a 1) -
            w_vec a • ((jacobianX F x u)ᵀ *ᵥ Pi.single a 1))‖
        ≤ ∑ a : Fin k, ‖w_vec a • (((jacobianX F y v)ᵀ *ᵥ Pi.single a 1) -
            ((jacobianX F x u)ᵀ *ᵥ Pi.single a 1))‖ := by
          simp_rw [← smul_sub]
          exact norm_sum_le _ _
      _ = ∑ a : Fin k, |w_vec a| * ‖((jacobianX F y v)ᵀ *ᵥ Pi.single a 1) -
            ((jacobianX F x u)ᵀ *ᵥ Pi.single a 1)‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _a : Fin k, ‖w_vec‖ * (L₀ * ‖(y - x, v - u)‖) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul (norm_le_pi_norm w_vec a)
            (hbound a).1 (norm_nonneg _) (norm_nonneg _)
      _ = (k : ℝ) * L₀ * ‖w_vec‖ * ‖(y - x, v - u)‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [hlin (jacobianX F y v), hlin (jacobianX F x u), hcontract_x, hcontract_u,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    calc ‖∑ a : Fin k, (w_vec a • ((jacobianX F y v)ᵀ *ᵥ Pi.single a 1) -
            w_vec a • ((jacobianX F x u)ᵀ *ᵥ Pi.single a 1) -
            (w_vec a • (tensorXX F x u a *ᵥ (y - x)) +
              w_vec a • (tensorXU F x u a *ᵥ (v - u))))‖
        ≤ ∑ a : Fin k, ‖w_vec a • (((jacobianX F y v)ᵀ *ᵥ Pi.single a 1) -
            ((jacobianX F x u)ᵀ *ᵥ Pi.single a 1) -
            (tensorXX F x u a *ᵥ (y - x) + tensorXU F x u a *ᵥ (v - u)))‖ := by
          refine norm_sum_le_of_le _ fun a _ ↦ le_of_eq ?_
          congr 1; simp only [smul_add, smul_sub]
      _ = ∑ a : Fin k, |w_vec a| * ‖((jacobianX F y v)ᵀ *ᵥ Pi.single a 1) -
            ((jacobianX F x u)ᵀ *ᵥ Pi.single a 1) -
            (tensorXX F x u a *ᵥ (y - x) + tensorXU F x u a *ᵥ (v - u))‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _a : Fin k, ‖w_vec‖ * (L₀ * ‖(y - x, v - u)‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul (norm_le_pi_norm w_vec a)
            (hbound a).2 (norm_nonneg _) (norm_nonneg _)
      _ = (k : ℝ) * L₀ * ‖w_vec‖ * ‖(y - x, v - u)‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Closed-ball quadratic Taylor remainder for `(x, u) ↦ (jacobianU F x u)ᵀ *ᵥ w` with fixed
multiplier vector `w : Fin k → ℝ` when `F` is $C^3$. -/
theorem jacobianU_transpose_mulVec_fixed_quad_taylor_bound {k : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (p₀ : (Fin n → ℝ) × (Fin m → ℝ)) (R : ℝ) :
    ∃ L ≥ 0, ∀ (w_vec : Fin k → ℝ) (x y : Fin n → ℝ) (u v : Fin m → ℝ),
      (x, u) ∈ Metric.closedBall p₀ R → (y, v) ∈ Metric.closedBall p₀ R →
      ‖(jacobianU F y v)ᵀ *ᵥ w_vec - (jacobianU F x u)ᵀ *ᵥ w_vec‖ ≤
          L * ‖w_vec‖ * ‖(y - x, v - u)‖ ∧
        ‖(jacobianU F y v)ᵀ *ᵥ w_vec - (jacobianU F x u)ᵀ *ᵥ w_vec -
            (tensorContract w_vec (tensorUX F x u) *ᵥ (y - x) +
              tensorContract w_vec (tensorUU F x u) *ᵥ (v - u))‖ ≤
          L * ‖w_vec‖ * ‖(y - x, v - u)‖ ^ 2 := by
  classical
  have hcomp : ∀ a : Fin k, ∃ L_a ≥ 0, ∀ (x y : Fin n → ℝ) (u v : Fin m → ℝ),
      (x, u) ∈ Metric.closedBall p₀ R → (y, v) ∈ Metric.closedBall p₀ R →
      ‖partialGradU (fun x' u' ↦ F x' u' a) y v -
          partialGradU (fun x' u' ↦ F x' u' a) x u‖ ≤ L_a * ‖(y - x, v - u)‖ ∧
        ‖partialGradU (fun x' u' ↦ F x' u' a) y v -
            partialGradU (fun x' u' ↦ F x' u' a) x u -
            (tensorUX F x u a *ᵥ (y - x) + tensorUU F x u a *ᵥ (v - u))‖ ≤
          L_a * ‖(y - x, v - u)‖ ^ 2 := fun a ↦
    partialGradU_quad_taylor_bound (contDiff_component hF a) p₀ R
  choose L_a hL_a0 hL_a using hcomp
  let L₀ : ℝ := ∑ a : Fin k, L_a a
  have hL₀ : 0 ≤ L₀ := Finset.sum_nonneg fun a _ ↦ hL_a0 a
  refine ⟨(k : ℝ) * L₀, by positivity, fun w_vec x y u v hxu hyv ↦ ?_⟩
  have hlin : ∀ M : Matrix (Fin k) (Fin m) ℝ,
      Mᵀ *ᵥ w_vec = ∑ a : Fin k, w_vec a • (Mᵀ *ᵥ (Pi.single a (1 : ℝ))) := by
    intro M
    ext j
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hcontract_x : tensorContract w_vec (tensorUX F x u) *ᵥ (y - x) =
      ∑ a : Fin k, w_vec a • (tensorUX F x u a *ᵥ (y - x)) := by
    ext j
    simp only [mulVec, dotProduct, tensorContract_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hcontract_u : tensorContract w_vec (tensorUU F x u) *ᵥ (v - u) =
      ∑ a : Fin k, w_vec a • (tensorUU F x u a *ᵥ (v - u)) := by
    ext j
    simp only [mulVec, dotProduct, tensorContract_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hbound : ∀ a : Fin k,
      ‖(jacobianU F y v)ᵀ *ᵥ Pi.single a 1 - (jacobianU F x u)ᵀ *ᵥ Pi.single a 1‖ ≤
          L₀ * ‖(y - x, v - u)‖ ∧
        ‖(jacobianU F y v)ᵀ *ᵥ Pi.single a 1 - (jacobianU F x u)ᵀ *ᵥ Pi.single a 1 -
            (tensorUX F x u a *ᵥ (y - x) + tensorUU F x u a *ᵥ (v - u))‖ ≤
          L₀ * ‖(y - x, v - u)‖ ^ 2 := by
    intro a
    rw [jacobianU_transpose_mulVec_single_eq hF a y v,
      jacobianU_transpose_mulVec_single_eq hF a x u]
    obtain ⟨h1, h2⟩ := hL_a a x y u v hxu hyv
    have hle : L_a a ≤ L₀ := Finset.single_le_sum (fun b _ ↦ hL_a0 b) (Finset.mem_univ a)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩
  constructor
  · rw [hlin (jacobianU F y v), hlin (jacobianU F x u), ← Finset.sum_sub_distrib]
    calc ‖∑ a : Fin k, (w_vec a • ((jacobianU F y v)ᵀ *ᵥ Pi.single a 1) -
            w_vec a • ((jacobianU F x u)ᵀ *ᵥ Pi.single a 1))‖
        ≤ ∑ a : Fin k, ‖w_vec a • (((jacobianU F y v)ᵀ *ᵥ Pi.single a 1) -
            ((jacobianU F x u)ᵀ *ᵥ Pi.single a 1))‖ := by
          simp_rw [← smul_sub]
          exact norm_sum_le _ _
      _ = ∑ a : Fin k, |w_vec a| * ‖((jacobianU F y v)ᵀ *ᵥ Pi.single a 1) -
            ((jacobianU F x u)ᵀ *ᵥ Pi.single a 1)‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _a : Fin k, ‖w_vec‖ * (L₀ * ‖(y - x, v - u)‖) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul (norm_le_pi_norm w_vec a)
            (hbound a).1 (norm_nonneg _) (norm_nonneg _)
      _ = (k : ℝ) * L₀ * ‖w_vec‖ * ‖(y - x, v - u)‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [hlin (jacobianU F y v), hlin (jacobianU F x u), hcontract_x, hcontract_u,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    calc ‖∑ a : Fin k, (w_vec a • ((jacobianU F y v)ᵀ *ᵥ Pi.single a 1) -
            w_vec a • ((jacobianU F x u)ᵀ *ᵥ Pi.single a 1) -
            (w_vec a • (tensorUX F x u a *ᵥ (y - x)) +
              w_vec a • (tensorUU F x u a *ᵥ (v - u))))‖
        ≤ ∑ a : Fin k, ‖w_vec a • (((jacobianU F y v)ᵀ *ᵥ Pi.single a 1) -
            ((jacobianU F x u)ᵀ *ᵥ Pi.single a 1) -
            (tensorUX F x u a *ᵥ (y - x) + tensorUU F x u a *ᵥ (v - u)))‖ := by
          refine norm_sum_le_of_le _ fun a _ ↦ le_of_eq ?_
          congr 1; simp only [smul_add, smul_sub]
      _ = ∑ a : Fin k, |w_vec a| * ‖((jacobianU F y v)ᵀ *ᵥ Pi.single a 1) -
            ((jacobianU F x u)ᵀ *ᵥ Pi.single a 1) -
            (tensorUX F x u a *ᵥ (y - x) + tensorUU F x u a *ᵥ (v - u))‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _a : Fin k, ‖w_vec‖ * (L₀ * ‖(y - x, v - u)‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul (norm_le_pi_norm w_vec a)
            (hbound a).2 (norm_nonneg _) (norm_nonneg _)
      _ = (k : ℝ) * L₀ * ‖w_vec‖ * ‖(y - x, v - u)‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

end QuadTaylorHelpers

end Papers.arxiv_2004_12710
