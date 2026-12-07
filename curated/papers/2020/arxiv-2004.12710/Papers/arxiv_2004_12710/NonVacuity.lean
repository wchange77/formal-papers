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

public import Papers.arxiv_2004_12710.FeasibleConvergence
public import Papers.arxiv_2004_12710.InfeasibleConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Coordinate Fréchet Helpers and Joint Intended-Domain Non-Vacuity Witnesses

Verifies joint non-vacuity of the main assumptions and theorems on explicit $N = 2$ nonlinear
optimal control problems (`n = m = l = 1, N = 2`):

1. **Coordinate Fréchet calculus helpers for `Fin 1 → ℝ`**: projections `projX1`, `projU1`,
   `projVec1`, `liftVec1`, derivative extraction lemmas (`gradVec1_eq`, `hessianMat1_eq`,
   `partialGrad1_eq`, `jacobian1_eq`, `partialHess1_eq`, `tensor1_eq`), and `posDef_fin1_iff`.
2. **`nonlinearHorizon2Problem`**: a 2-stage optimal control problem with nonlinear dynamics
   $f(x, u) = x + u + \frac{1}{2} x^2$ and nonlinear constraint $c(x, u) = x^2 + u - 1$ having
   nonzero $V_x^1, c_u, f_{xx}, c_{xx}$ at the stationary point $w^\star$, jointly witnessing
   `IsC3`, strict feasibility, $F(w^\star, 1) = 0$, and Assumption 2 (`SatisfiesAssumption2Feas`
   and `SatisfiesAssumption2Infeas`).
3. **`nonlinearKKTProblem`**: a 2-stage nonlinear problem witnessing `SatisfiesAssumption1` at
the unperturbed KKT solution $(\bm{0}, \bm{0}, \bm{0}, \bm{0})$.

## Main declarations

- `Papers.arxiv_2004_12710.nonlinearHorizon2Problem`
- `Papers.arxiv_2004_12710.nonlinearHorizon2FeasStar`
- `Papers.arxiv_2004_12710.nonlinearHorizon2InfeasStar`
- `Papers.arxiv_2004_12710.nonvacuous_nonlinear_horizon2`
- `Papers.arxiv_2004_12710.nonlinearKKTProblem`
- `Papers.arxiv_2004_12710.nonvacuous_assumption1`
-/

@[expose] public section

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff

namespace Papers.arxiv_2004_12710

open OptimalControlProblem

/-! ### 1. Calculus Helpers for `Fin 1 → ℝ` Coordinate Derivatives -/

section Fin1Calculus

/-- First coordinate projection $((x, u) \in \mathbb{R}^1 \times \mathbb{R}^1) \mapsto x_0$. -/
noncomputable def projX1 : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Evaluation lemma for `projX1`. -/
theorem projX1_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : projX1 p = p.1 0 := rfl

/-- Second coordinate projection $((x, u) \in \mathbb{R}^1 \times \mathbb{R}^1) \mapsto u_0$. -/
noncomputable def projU1 : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Evaluation lemma for `projU1`. -/
theorem projU1_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : projU1 p = p.2 0 := rfl

/-- Coordinate projection $(x \in \mathbb{R}^1) \mapsto x_0$. -/
noncomputable def projVec1 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)

/-- Evaluation lemma for `projVec1`. -/
theorem projVec1_apply (x : Fin 1 → ℝ) : projVec1 x = x 0 := rfl

/-- Lift a scalar-valued linear functional on $\mathbb{R}^1 \times \mathbb{R}^1$ into
$\mathbb{R}^1$. -/
noncomputable def liftVec1 (L : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ) :
    ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ L

/-- Lift a `HasFDerivAt` certificate for the unique coordinate of a `Fin 1 → ℝ` map. -/
theorem hasFDerivAt_liftVec1 {F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {L : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ} {p : (Fin 1 → ℝ) × (Fin 1 → ℝ)}
    (h : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ F q.1 q.2 0) L p) :
    HasFDerivAt (Function.uncurry F) (liftVec1 L) p := by
  rw [liftVec1, hasFDerivAt_pi]
  intro i
  rw [Fin.eq_zero i]
  exact h

/-- Extract `gradVec` on `Fin 1 → ℝ` from a `HasFDerivAt` certificate. -/
theorem gradVec1_eq {φ : (Fin 1 → ℝ) → ℝ} {x : Fin 1 → ℝ} {a : ℝ}
    (h : HasFDerivAt φ (a • projVec1) x) : gradVec φ x = fun _ ↦ a := by
  ext i
  rw [Fin.eq_zero i, gradVec_apply, h.fderiv]
  simp [projVec1]

/-- Extract `hessianMat` on `Fin 1 → ℝ` from a second-derivative `HasFDerivAt` certificate. -/
theorem hessianMat1_eq {φ : (Fin 1 → ℝ) → ℝ} {x : Fin 1 → ℝ} {a : ℝ}
    (h : HasFDerivAt (fderiv ℝ φ) ((a • projVec1).smulRight projVec1) x) :
    hessianMat φ x = Matrix.of (fun _ _ ↦ a) := by
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, hessianMat_apply, h.fderiv]
  simp [projVec1]

/-- Extract `partialGradX` and `partialGradU` on `Fin 1 → ℝ` from a `HasFDerivAt` certificate. -/
theorem partialGrad1_eq {g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    {x u : Fin 1 → ℝ} {gx gu : ℝ}
    (h : HasFDerivAt (Function.uncurry g) (gx • projX1 + gu • projU1) (x, u)) :
    partialGradX g x u = (fun _ ↦ gx) ∧ partialGradU g x u = (fun _ ↦ gu) := by
  constructor <;> ext i <;> rw [Fin.eq_zero i] <;>
    simp [partialGradX_apply, partialGradU_apply, h.fderiv, projX1, projU1]

/-- Extract `jacobianX` and `jacobianU` on `Fin 1 → ℝ` from a lifted `HasFDerivAt` certificate. -/
theorem jacobian1_eq {F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {x u : Fin 1 → ℝ} {fx fu : ℝ}
    (h : HasFDerivAt (Function.uncurry F) (liftVec1 (fx • projX1 + fu • projU1)) (x, u)) :
    jacobianX F x u = Matrix.of (fun _ _ ↦ fx) ∧
      jacobianU F x u = Matrix.of (fun _ _ ↦ fu) := by
  constructor <;> ext a i <;> rw [Fin.eq_zero a, Fin.eq_zero i] <;>
    simp [jacobianX_apply, jacobianU_apply, h.fderiv, liftVec1, projX1, projU1]

/-- Extract `partialHessXX`, `partialHessXU`, and `partialHessUU` on `Fin 1 → ℝ`. -/
theorem partialHess1_eq {g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    {x u : Fin 1 → ℝ} {hxx hxu huu : ℝ}
    (h : HasFDerivAt (fderiv ℝ (Function.uncurry g))
      ((hxx • projX1 + hxu • projU1).smulRight projX1 +
        (hxu • projX1 + huu • projU1).smulRight projU1) (x, u)) :
    partialHessXX g x u = Matrix.of (fun _ _ ↦ hxx) ∧
      partialHessXU g x u = Matrix.of (fun _ _ ↦ hxu) ∧
      partialHessUU g x u = Matrix.of (fun _ _ ↦ huu) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
    simp [partialHessXX_apply, partialHessXU_apply, partialHessUU_apply, h.fderiv, projX1, projU1]

/-- Extract `tensorXX`, `tensorXU`, and `tensorUU` for maps into `Fin 1 → ℝ`. -/
theorem tensor1_eq {F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {x u : Fin 1 → ℝ} {hxx hxu huu : ℝ}
    (h : HasFDerivAt (fderiv ℝ (Function.uncurry fun x' u' ↦ F x' u' 0))
      ((hxx • projX1 + hxu • projU1).smulRight projX1 +
        (hxu • projX1 + huu • projU1).smulRight projU1) (x, u)) :
    tensorXX F x u = (fun _ ↦ Matrix.of (fun _ _ ↦ hxx)) ∧
      tensorXU F x u = (fun _ ↦ Matrix.of (fun _ _ ↦ hxu)) ∧
      tensorUU F x u = (fun _ ↦ Matrix.of (fun _ _ ↦ huu)) := by
  obtain ⟨h1, h2, h3⟩ := partialHess1_eq h
  refine ⟨funext fun a ↦ ?_, funext fun a ↦ ?_, funext fun a ↦ ?_⟩ <;>
    rw [Fin.eq_zero a] <;> simp [tensorXX_apply, tensorXU_apply, tensorUU_apply, h1, h2, h3]

/-- Positive definiteness of a $1 \times 1$ real matrix reduces to positivity of its `(0, 0)` entry.
-/
theorem posDef_fin1_iff (M : Matrix (Fin 1) (Fin 1) ℝ) : M.PosDef ↔ 0 < M 0 0 := by
  rw [posDef_iff_isSymm_and_dotProduct_mulVec_pos]
  constructor
  · rintro ⟨_, h⟩
    have h0 := h (fun _ ↦ 1) (by intro h0; have := congr_fun h0 0; norm_num at this)
    simpa [dotProduct, Matrix.mulVec] using h0
  · intro hM
    refine ⟨by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    have hdot : v ⬝ᵥ (M *ᵥ v) = (v 0) ^ 2 * M 0 0 := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [hdot]
    exact mul_pos (sq_pos_of_ne_zero hv0) hM

end Fin1Calculus

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses (`N = 2` Nonlinear) -/

section NonVacuity

/-- Nonlinear 2-stage optimal control problem ($n = m = l = 1, N = 2$) with quadratic-drift
dynamics $f(x, u) = x + u + \frac{1}{2} x^2$, nonlinear constraint $c(x, u) = x^2 + u - 1$,
stage cost $q(x, u) = \frac{1}{2} x^2 + \frac{1}{2} u^2 - 2 u$, and terminal cost
$p(x) = x + \frac{1}{2} x^2$. At $w^\star$ with $\mu = 1$, $V_x^1 = V_x^2 = 1$, $c_u = 1$,
$f_{xx} = 1$, and $c_{xx} = 2$ are all nonzero. -/
noncomputable def nonlinearHorizon2Problem : OptimalControlProblem 1 1 1 2 where
  f := fun x u _ ↦ x 0 + u 0 + (1 / 2 : ℝ) * (x 0) ^ 2
  c := fun x u _ ↦ (x 0) ^ 2 + u 0 - 1
  q := fun x u ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * (u 0) ^ 2 - 2 * u 0
  p := fun x ↦ x 0 + (1 / 2 : ℝ) * (x 0) ^ 2

/-- Stationary trajectory tuple $w^\star = (\bm{0}, \bm{0}, \bm{1})$ for `nonlinearHorizon2Problem`
at $\mu = 1$. -/
def nonlinearHorizon2FeasStar : FeasTuple 1 1 1 2 :=
  (fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 1)

/-- Stationary trajectory tuple $w^\star = (\bm{0}, \bm{0}, \bm{1}, \bm{1})$ for
`nonlinearHorizon2Problem` in Infeasible-IPDDP at $\mu = 1$. -/
def nonlinearHorizon2InfeasStar : InfeasTuple 1 1 1 2 :=
  (fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1)

private lemma nonlinearHorizon2_isC3 : nonlinearHorizon2Problem.IsC3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fun _ : Fin 1 ↦
      p.1 0 + p.2 0 + (1 / 2 : ℝ) * (p.1 0) ^ 2)
    rw [contDiff_pi]; intro _; fun_prop
  · change ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fun _ : Fin 1 ↦
      (p.1 0) ^ 2 + p.2 0 - 1)
    rw [contDiff_pi]; intro _; fun_prop
  · change ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (1 / 2 : ℝ) * (p.1 0) ^ 2 + (1 / 2 : ℝ) * (p.2 0) ^ 2 - 2 * p.2 0)
    fun_prop
  · change ContDiff ℝ 3 (fun x : Fin 1 → ℝ ↦ x 0 + (1 / 2 : ℝ) * (x 0) ^ 2)
    fun_prop

private lemma nonlinearHorizon2_derivs_at_zero :
    gradVec nonlinearHorizon2Problem.p 0 = (fun _ ↦ 1) ∧
    hessianMat nonlinearHorizon2Problem.p 0 = Matrix.of (fun _ _ ↦ 1) ∧
    partialGradX nonlinearHorizon2Problem.q 0 0 = 0 ∧
    partialGradU nonlinearHorizon2Problem.q 0 0 = (fun _ ↦ -2) ∧
    partialHessXX nonlinearHorizon2Problem.q 0 0 = Matrix.of (fun _ _ ↦ 1) ∧
    partialHessXU nonlinearHorizon2Problem.q 0 0 = 0 ∧
    partialHessUU nonlinearHorizon2Problem.q 0 0 = Matrix.of (fun _ _ ↦ 1) ∧
    jacobianX nonlinearHorizon2Problem.f 0 0 = Matrix.of (fun _ _ ↦ 1) ∧
    jacobianU nonlinearHorizon2Problem.f 0 0 = Matrix.of (fun _ _ ↦ 1) ∧
    tensorXX nonlinearHorizon2Problem.f 0 0 = (fun _ ↦ Matrix.of (fun _ _ ↦ 1)) ∧
    tensorXU nonlinearHorizon2Problem.f 0 0 = 0 ∧
    tensorUU nonlinearHorizon2Problem.f 0 0 = 0 ∧
    jacobianX nonlinearHorizon2Problem.c 0 0 = 0 ∧
    jacobianU nonlinearHorizon2Problem.c 0 0 = Matrix.of (fun _ _ ↦ 1) ∧
    tensorXX nonlinearHorizon2Problem.c 0 0 = (fun _ ↦ Matrix.of (fun _ _ ↦ 2)) ∧
    tensorXU nonlinearHorizon2Problem.c 0 0 = 0 ∧
    tensorUU nonlinearHorizon2Problem.c 0 0 = 0 := by
  have hp1 : ∀ x : Fin 1 → ℝ, HasFDerivAt nonlinearHorizon2Problem.p
      ((1 + x 0) • projVec1) x := fun x ↦ by
    have h := (projVec1.hasFDerivAt (x := x)).add
      (((projVec1.hasFDerivAt (x := x)).pow 2).const_smul (1 / 2 : ℝ))
    refine h.congr_fderiv ?_
    ext v; simp [projVec1]; ring
  have hp2 : HasFDerivAt (fderiv ℝ nonlinearHorizon2Problem.p)
      (((1 : ℝ) • projVec1).smulRight projVec1) 0 := by
    rw [show fderiv ℝ nonlinearHorizon2Problem.p = fun x ↦ (1 + x 0) • projVec1 from
      funext fun x ↦ (hp1 x).fderiv]
    refine (((hasFDerivAt_const (1 : ℝ) (0 : Fin 1 → ℝ)).add
      projVec1.hasFDerivAt).smul_const projVec1).congr_fderiv ?_
    ext v w; simp [projVec1]
  have hq1 : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), HasFDerivAt (Function.uncurry
      nonlinearHorizon2Problem.q) ((p.1 0) • projX1 + (p.2 0 - 2) • projU1) p := fun p ↦ by
    have h := (((projX1.hasFDerivAt (x := p)).pow 2).const_smul (1 / 2 : ℝ)).add
      (((projU1.hasFDerivAt (x := p)).pow 2).const_smul (1 / 2 : ℝ)) |>.sub
      ((projU1.hasFDerivAt (x := p)).const_smul (2 : ℝ))
    refine h.congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projX1, projU1]; ring
  have hq2 : HasFDerivAt (fderiv ℝ (Function.uncurry nonlinearHorizon2Problem.q))
      (((1 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projX1 +
        ((0 : ℝ) • projX1 + (1 : ℝ) • projU1).smulRight projU1) (0, 0) := by
    rw [show fderiv ℝ (Function.uncurry nonlinearHorizon2Problem.q) =
      fun p ↦ (p.1 0) • projX1 + (p.2 0 - 2) • projU1 from funext fun p ↦ (hq1 p).fderiv]
    have h1 := projX1.hasFDerivAt (x := ((0, 0) : (Fin 1 → ℝ) × (Fin 1 → ℝ)))
    have h2 := projU1.hasFDerivAt (x := ((0, 0) : (Fin 1 → ℝ) × (Fin 1 → ℝ)))
    refine ((h1.smul_const projX1).add ((h2.sub (hasFDerivAt_const (2 : ℝ) _)).smul_const
      projU1)).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨w1, w2⟩
    simp [projX1, projU1]
  have hf1 : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), HasFDerivAt
      (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearHorizon2Problem.f q.1 q.2 0)
      ((1 + p.1 0) • projX1 + (1 : ℝ) • projU1) p := fun p ↦ by
    have h := (projX1.hasFDerivAt (x := p)).add (projU1.hasFDerivAt (x := p)) |>.add
      (((projX1.hasFDerivAt (x := p)).pow 2).const_smul (1 / 2 : ℝ))
    refine h.congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projX1, projU1]; ring
  have hf2 : HasFDerivAt
      (fderiv ℝ (Function.uncurry fun x u ↦ nonlinearHorizon2Problem.f x u 0))
      (((1 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projX1 +
        ((0 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projU1) (0, 0) := by
    rw [show fderiv ℝ (Function.uncurry fun x u ↦ nonlinearHorizon2Problem.f x u 0) =
      fun p ↦ (1 + p.1 0) • projX1 + (1 : ℝ) • projU1 from funext fun p ↦ (hf1 p).fderiv]
    refine ((((hasFDerivAt_const (1 : ℝ) _).add projX1.hasFDerivAt).smul_const projX1).add
      ((hasFDerivAt_const (1 : ℝ) _).smul_const projU1)).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨w1, w2⟩
    simp [projX1, projU1]
  have hc1 : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), HasFDerivAt
      (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearHorizon2Problem.c q.1 q.2 0)
      ((2 * p.1 0) • projX1 + (1 : ℝ) • projU1) p := fun p ↦ by
    have h := ((projX1.hasFDerivAt (x := p)).pow 2).add (projU1.hasFDerivAt (x := p)) |>.sub
      (hasFDerivAt_const (1 : ℝ) p)
    refine h.congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projX1, projU1]
  have hc2 : HasFDerivAt
      (fderiv ℝ (Function.uncurry fun x u ↦ nonlinearHorizon2Problem.c x u 0))
      (((2 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projX1 +
        ((0 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projU1) (0, 0) := by
    rw [show fderiv ℝ (Function.uncurry fun x u ↦ nonlinearHorizon2Problem.c x u 0) =
      fun p ↦ (2 * p.1 0) • projX1 + (1 : ℝ) • projU1 from funext fun p ↦ (hc1 p).fderiv]
    refine (((projX1.hasFDerivAt.const_smul (2 : ℝ)).smul_const projX1).add
      ((hasFDerivAt_const (1 : ℝ) _).smul_const projU1)).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨w1, w2⟩
    simp [projX1, projU1]
  obtain ⟨hgqx, hgqu⟩ := partialGrad1_eq (hq1 (0, 0))
  obtain ⟨hqqxx, hqqxu, hqquu⟩ := partialHess1_eq hq2
  obtain ⟨hjfx, hjfu⟩ := jacobian1_eq (hasFDerivAt_liftVec1 (hf1 (0, 0)))
  obtain ⟨htfxx, htfxu, htfuu⟩ := tensor1_eq hf2
  obtain ⟨hjcx, hjcu⟩ := jacobian1_eq (hasFDerivAt_liftVec1 (hc1 (0, 0)))
  obtain ⟨htcxx, htcxu, htcuu⟩ := tensor1_eq hc2
  refine ⟨by rw [gradVec1_eq (hp1 0)]; ext i; simp, hessianMat1_eq hp2, ?_,
    by rw [hgqu]; ext i; simp, hqqxx, ?_, hqquu, by rw [hjfx]; ext i j; simp, hjfu, htfxx,
    ?_, ?_, ?_, hjcu, htcxx, ?_, ?_⟩
  · rw [hgqx]; ext i; simp
  · rw [hqqxu]; ext i j; simp
  · rw [htfxu]; ext a i j; simp
  · rw [htfuu]; ext a i j; simp
  · rw [hjcx]; ext a i; simp
  · rw [htcxu]; ext a i j; simp
  · rw [htcuu]; ext a i j; simp

/-- **Joint non-vacuity witness (`N = 2` nonlinear, Theorems 1–3, Lemmas 1–2, Corollary 1)**:
`nonlinearHorizon2Problem` satisfies `IsC3`, strict primal-dual / strict dual feasibility at
`nonlinearHorizon2FeasStar` / `nonlinearHorizon2InfeasStar`, stationarity $F(w^\star, 1) = 0$, and
Assumption 2 (`SatisfiesAssumption2Feas` and `SatisfiesAssumption2Infeas`), with nonzero $V_x^1$,
$c_u$, $f_{xx}$, and $c_{xx}$. -/
theorem nonvacuous_nonlinear_horizon2 :
    nonlinearHorizon2Problem.IsC3 ∧
    nonlinearHorizon2Problem.IsStrictPrimalDualFeasible nonlinearHorizon2FeasStar ∧
    nonlinearHorizon2Problem.feasStationarityMap 1 nonlinearHorizon2FeasStar = 0 ∧
    nonlinearHorizon2Problem.SatisfiesAssumption2Feas 1 nonlinearHorizon2FeasStar ∧
    nonlinearHorizon2Problem.IsStrictDualFeasible nonlinearHorizon2InfeasStar ∧
    nonlinearHorizon2Problem.infeasStationarityMap 1 nonlinearHorizon2InfeasStar = 0 ∧
    nonlinearHorizon2Problem.SatisfiesAssumption2Infeas 1 nonlinearHorizon2InfeasStar := by
  have hC3 := nonlinearHorizon2_isC3
  obtain ⟨hgp, hhp, hgqx, hgqu, hqqxx, hqqxu, hqquu, hjfx, hjfu, htfxx, htfxu, htfuu,
    hjcx, hjcu, htcxx, htcxu, htcuu⟩ := nonlinearHorizon2_derivs_at_zero
  have hq1 := hC3.isC2.2.2.1.differentiable (by norm_num) (0, 0)
  have hc1 := hC3.isC2.2.1.differentiable (by norm_num) (0, 0)
  have hlX : nonlinearHorizon2Problem.stageLagrangianX 0 0 (fun _ ↦ 1) = 0 := by
    rw [nonlinearHorizon2Problem.stageLagrangianX_eq (fun _ ↦ 1) hq1 hc1, hgqx, hjcx]; simp
  have hlU : nonlinearHorizon2Problem.stageLagrangianU 0 0 (fun _ ↦ 1) = (fun _ ↦ -1) := by
    rw [nonlinearHorizon2Problem.stageLagrangianU_eq (fun _ ↦ 1) hq1 hc1, hgqu, hjcu]
    ext i; simp [mulVec, dotProduct]; norm_num
  have hlXX : nonlinearHorizon2Problem.stageLagrangianXX 0 0 (fun _ ↦ 1) =
      Matrix.of (fun _ _ ↦ 3) := by
    rw [nonlinearHorizon2Problem.stageLagrangianXX_eq hC3.isC2, hqqxx, htcxx]
    ext i j; simp; ring
  have hlXU : nonlinearHorizon2Problem.stageLagrangianXU 0 0 (fun _ ↦ 1) = 0 := by
    rw [nonlinearHorizon2Problem.stageLagrangianXU_eq hC3.isC2, hqqxu, htcxu]; ext i j; simp
  have hlUU : nonlinearHorizon2Problem.stageLagrangianUU 0 0 (fun _ ↦ 1) =
      Matrix.of (fun _ _ ↦ 1) := by
    rw [nonlinearHorizon2Problem.stageLagrangianUU_eq hC3.isC2, hqquu, htcuu]; ext i j; simp
  have hQstep : ∀ Vx Vxx : ℝ,
      let Q := nonlinearHorizon2Problem.stageQModel 0 0 (fun _ ↦ 1) (fun _ ↦ Vx)
        (Matrix.of (fun _ _ ↦ Vxx))
      Q.Qs = (fun _ ↦ -1) ∧ Q.Qsx = 0 ∧ Q.Qsu = Matrix.of (fun _ _ ↦ 1) ∧
      Q.Qx = (fun _ ↦ Vx) ∧ Q.Qu = (fun _ ↦ Vx - 1) ∧
      Q.Qxx = Matrix.of (fun _ _ ↦ 3 + Vxx + Vx) ∧
      Q.Qxu = Matrix.of (fun _ _ ↦ Vxx) ∧ Q.Quu = Matrix.of (fun _ _ ↦ 1 + Vxx) := by
    intro Vx Vxx
    refine ⟨?_, hjcx, hjcu, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; simp [nonlinearHorizon2Problem, stageQModel]
    · ext i; simp [stageQModel, hlX, hjfx, mulVec, dotProduct]
    · ext i; simp [stageQModel, hlU, hjfu, mulVec, dotProduct]; ring
    · ext i j; simp [stageQModel, hlXX, hjfx, htfxx, Matrix.mul_apply, tensorContract_apply]
    · ext i j; simp [stageQModel, hlXU, hjfx, hjfu, htfxu, Matrix.mul_apply, tensorContract_apply]
    · ext i j; simp [stageQModel, hlUU, hjfu, htfuu, Matrix.mul_apply, tensorContract_apply]
  have hV2f : nonlinearHorizon2Problem.feasValueModel 1 nonlinearHorizon2FeasStar (Fin.last 2) =
      (fun _ ↦ 1, Matrix.of (fun _ _ ↦ 1)) := by
    have hx2 : nonlinearHorizon2FeasStar.x (Fin.last 2) = 0 := by ext; rfl
    rw [feasValueModel_last, hx2]
    exact Prod.ext hgp hhp
  have hr_zero : nonlinearHorizon2Problem.compResidual 1 0 0 (fun _ ↦ 1) = 0 := by
    ext i; simp [nonlinearHorizon2Problem, compResidual_apply]
  obtain ⟨hQ1s, hQ1sx, hQ1su, hQ1x, hQ1u, hQ1xx, hQ1xu, hQ1uu⟩ := hQstep 1 1
  have hV1f_eq : nonlinearHorizon2Problem.feasValueModel 1 nonlinearHorizon2FeasStar (1 : Fin 3) =
      (fun _ ↦ 1, Matrix.of (fun _ _ ↦ 14 / 3)) := by
    change nonlinearHorizon2Problem.feasValueModel 1 nonlinearHorizon2FeasStar
      (1 : Fin 2).castSucc = _
    rw [feasValueModel_castSucc]
    have hsuc : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hsuc, hV2f]
    have hx : nonlinearHorizon2FeasStar.x (1 : Fin 2).castSucc = 0 := by ext; rfl
    have hu : nonlinearHorizon2FeasStar.u (1 : Fin 2) = 0 := by ext; rfl
    have hs : nonlinearHorizon2FeasStar.s (1 : Fin 2) = fun _ ↦ 1 := rfl
    rw [hx, hu, hs, feasValueStep_def]
    dsimp only
    set Q := nonlinearHorizon2Problem.stageQModel 0 0 (fun _ ↦ 1) (fun _ ↦ 1)
      (Matrix.of (fun _ _ ↦ 1))
    have hCinv : (diagMat Q.Qs)⁻¹ = Matrix.of (fun _ _ ↦ -1) := by
      rw [hQ1s, inv_diagMat (fun _ ↦ by norm_num)]
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    have hhat : feasHatQOfQ Q (fun _ ↦ 1)
        (nonlinearHorizon2Problem.compResidual 1 0 0 (fun _ ↦ 1)) =
        ⟨fun _ ↦ 1, 0, Matrix.of (fun _ _ ↦ 5), Matrix.of (fun _ _ ↦ 1),
          Matrix.of (fun _ _ ↦ 3)⟩ := by
      rw [feasHatQOfQ_def, hr_zero, hCinv]
      simp only [StageQModel.Qxs_def, StageQModel.Qus_def]
      dsimp only [Q]
      rw [hQ1sx, hQ1su, hQ1x, hQ1u, hQ1xx, hQ1xu, hQ1uu]
      ext <;> simp [diagMat_def, Matrix.mul_apply] <;> norm_num
    have hC_unit : IsUnit (diagMat Q.Qs) := by
      rw [hQ1s]; exact (isUnit_diagMat_iff _).2 (fun _ ↦ by norm_num)
    have hH_unit : IsUnit (feasHatQOfQ Q (fun _ ↦ 1)
        (nonlinearHorizon2Problem.compResidual 1 0 0 (fun _ ↦ 1))).hatQuu := by
      rw [hhat, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]; norm_num
    have halpha : (feasCoeffsOfQ Q (fun _ ↦ 1)
        (nonlinearHorizon2Problem.compResidual 1 0 0 (fun _ ↦ 1))).alpha = 0 := by
      rw [feasCoeffsOfQ_alpha_eq hC_unit hH_unit, hhat]; simp
    have hbeta : (feasCoeffsOfQ Q (fun _ ↦ 1)
        (nonlinearHorizon2Problem.compResidual 1 0 0 (fun _ ↦ 1))).beta =
        Matrix.of (fun _ _ ↦ -(1 / 3 : ℝ)) := by
      rw [feasCoeffsOfQ_beta_eq hC_unit hH_unit, hhat]
      have hinv3 : (Matrix.of (fun _ _ : Fin 1 ↦ (3 : ℝ)))⁻¹ =
          Matrix.of (fun _ _ ↦ (1 / 3 : ℝ)) := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply]
      rw [hinv3]; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [FeasHatQ.hatQux, Matrix.mul_apply]
    rw [halpha, hbeta, hhat]
    refine Prod.ext (by ext i; simp) (by ext i j; simp [Matrix.mul_apply]; norm_num)
  obtain ⟨hQ0s, hQ0sx, hQ0su, hQ0x, hQ0u, hQ0xx, hQ0xu, hQ0uu⟩ := hQstep 1 (14 / 3)
  have hfeas_strict : nonlinearHorizon2Problem.IsStrictPrimalDualFeasible
      nonlinearHorizon2FeasStar := by
    refine ⟨fun t i ↦ ?_, fun t i ↦ ?_, fun t ↦ ?_⟩
    · simp [nonlinearHorizon2Problem, nonlinearHorizon2FeasStar]
    · simp [nonlinearHorizon2FeasStar]
    · ext i; simp [nonlinearHorizon2Problem, nonlinearHorizon2FeasStar]
  have hfeas_stat : nonlinearHorizon2Problem.feasStationarityMap 1
      nonlinearHorizon2FeasStar = 0 := by
    rw [feasStationarityMap_eq_zero_iff]
    refine ⟨fun t ↦ ?_, fun _ ↦ hr_zero⟩
    fin_cases t
    · change (nonlinearHorizon2Problem.feasQ 1 nonlinearHorizon2FeasStar 0).Qu = 0
      rw [feasQ_def, show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hV1f_eq]
      have hx0 : nonlinearHorizon2FeasStar.x (0 : Fin 2).castSucc = 0 := by ext; rfl
      have hu0 : nonlinearHorizon2FeasStar.u 0 = 0 := by ext; rfl
      have hs0 : nonlinearHorizon2FeasStar.s 0 = fun _ ↦ 1 := rfl
      rw [hx0, hu0, hs0, hQ0u]; ext i; norm_num
    · change (nonlinearHorizon2Problem.feasQ 1 nonlinearHorizon2FeasStar 1).Qu = 0
      rw [feasQ_def, show (1 : Fin 2).succ = Fin.last 2 from rfl, hV2f]
      have hx1 : nonlinearHorizon2FeasStar.x (1 : Fin 2).castSucc = 0 := by ext; rfl
      have hu1 : nonlinearHorizon2FeasStar.u 1 = 0 := by ext; rfl
      have hs1 : nonlinearHorizon2FeasStar.s 1 = fun _ ↦ 1 := rfl
      rw [hx1, hu1, hs1, hQ1u]; ext i; norm_num
  have hfeas_as2 : nonlinearHorizon2Problem.SatisfiesAssumption2Feas 1
      nonlinearHorizon2FeasStar := by
    rw [satisfiesAssumption2Feas_iff]
    intro t
    fin_cases t
    · change (nonlinearHorizon2Problem.feasHatQ 1 nonlinearHorizon2FeasStar 0).hatQuu.PosDef
      rw [feasHatQ_def, feasHatQOfQ_def, feasQ_def,
        show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hV1f_eq]
      have hx0 : nonlinearHorizon2FeasStar.x (0 : Fin 2).castSucc = 0 := by ext; rfl
      have hu0 : nonlinearHorizon2FeasStar.u 0 = 0 := by ext; rfl
      have hs0 : nonlinearHorizon2FeasStar.s 0 = fun _ ↦ 1 := rfl
      rw [hx0, hu0, hs0]
      dsimp only
      rw [posDef_fin1_iff, StageQModel.Qus_def]
      have hCinv : (diagMat (nonlinearHorizon2Problem.stageQModel 0 0 (fun _ ↦ 1) (fun _ ↦ 1)
          (Matrix.of (fun _ _ ↦ 14 / 3))).Qs)⁻¹ = Matrix.of (fun _ _ ↦ -1) := by
        rw [hQ0s, inv_diagMat (fun _ ↦ by norm_num)]
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      simp only [hQ0uu, hQ0su, hCinv]
      simp [diagMat_def, Matrix.mul_apply]; norm_num
    · change (nonlinearHorizon2Problem.feasHatQ 1 nonlinearHorizon2FeasStar 1).hatQuu.PosDef
      rw [feasHatQ_def, feasHatQOfQ_def, feasQ_def,
        show (1 : Fin 2).succ = Fin.last 2 from rfl, hV2f]
      have hx1 : nonlinearHorizon2FeasStar.x (1 : Fin 2).castSucc = 0 := by ext; rfl
      have hu1 : nonlinearHorizon2FeasStar.u 1 = 0 := by ext; rfl
      have hs1 : nonlinearHorizon2FeasStar.s 1 = fun _ ↦ 1 := rfl
      rw [hx1, hu1, hs1]
      dsimp only
      rw [posDef_fin1_iff, StageQModel.Qus_def]
      have hCinv : (diagMat (nonlinearHorizon2Problem.stageQModel 0 0 (fun _ ↦ 1) (fun _ ↦ 1)
          (Matrix.of (fun _ _ ↦ 1))).Qs)⁻¹ = Matrix.of (fun _ _ ↦ -1) := by
        rw [hQ1s, inv_diagMat (fun _ ↦ by norm_num)]
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      simp only [hQ1uu, hQ1su, hCinv]
      simp [diagMat_def, Matrix.mul_apply]; norm_num
  have hV2i : nonlinearHorizon2Problem.infeasValueModel 1 nonlinearHorizon2InfeasStar (Fin.last 2) =
      (fun _ ↦ 1, Matrix.of (fun _ _ ↦ 1)) := by
    have hx2 : nonlinearHorizon2InfeasStar.x (Fin.last 2) = 0 := by ext; rfl
    rw [infeasValueModel_last, hx2]
    exact Prod.ext hgp hhp
  have hrp_zero : nonlinearHorizon2Problem.primalResidual 0 0 (fun _ ↦ 1) = 0 := by
    ext i; simp [nonlinearHorizon2Problem, primalResidual_apply]
  have hrd_zero : dualResidual 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) = 0 := by
    ext i; simp [dualResidual_apply]
  have hIQ : ∀ x u s vx vxx, nonlinearHorizon2Problem.infeasStageQModel x u s vx vxx =
      nonlinearHorizon2Problem.stageQModel x u s vx vxx := fun _ _ _ _ _ ↦ rfl
  have hV1i_eq : nonlinearHorizon2Problem.infeasValueModel 1 nonlinearHorizon2InfeasStar
      (1 : Fin 3) = (fun _ ↦ 1, Matrix.of (fun _ _ ↦ 14 / 3)) := by
    change nonlinearHorizon2Problem.infeasValueModel 1 nonlinearHorizon2InfeasStar
      (1 : Fin 2).castSucc = _
    rw [infeasValueModel_castSucc]
    have hsuc : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hsuc, hV2i]
    have hx : nonlinearHorizon2InfeasStar.x (1 : Fin 2).castSucc = 0 := by ext; rfl
    have hu : nonlinearHorizon2InfeasStar.u (1 : Fin 2) = 0 := by ext; rfl
    have hs : nonlinearHorizon2InfeasStar.s (1 : Fin 2) = fun _ ↦ 1 := rfl
    have hy : nonlinearHorizon2InfeasStar.y (1 : Fin 2) = fun _ ↦ 1 := rfl
    rw [hx, hu, hs, hy]
    dsimp only [infeasValueStep]
    rw [hIQ, hrp_zero, hrd_zero]
    set Q := nonlinearHorizon2Problem.stageQModel 0 0 (fun _ ↦ 1) (fun _ ↦ 1)
      (Matrix.of (fun _ _ ↦ 1))
    have hYinv : (diagMat (fun _ : Fin 1 ↦ (1 : ℝ)))⁻¹ = 1 := by
      rw [inv_diagMat (fun _ ↦ one_ne_zero)]; ext i j; simp [diagMat_def, Matrix.one_apply]
    have hhat : infeasHatQOfQ Q (fun _ ↦ 1) (fun _ ↦ 1)
        (infeasElimResidual (fun _ ↦ 1) 0 0) =
        ⟨fun _ ↦ 1, 0, Matrix.of (fun _ _ ↦ 5), Matrix.of (fun _ _ ↦ 1),
          Matrix.of (fun _ _ ↦ 3)⟩ := by
      rw [infeasHatQOfQ, infeasElimResidual_def, Matrix.mulVec_zero, sub_zero, hYinv,
        Matrix.mul_one]
      simp only [StageQModel.Qxs_def, StageQModel.Qus_def]
      dsimp only [Q]
      rw [hQ1su, hQ1x, hQ1u, hQ1xx, hQ1xu, hQ1uu, hQ1sx]
      ext <;> simp [diagMat_def, Matrix.mul_apply] <;> norm_num
    have hy1 : VecLT 0 (fun _ : Fin 1 ↦ (1 : ℝ)) := fun _ ↦ zero_lt_one
    have hhat_pd : (infeasHatQOfQ Q (fun _ ↦ 1) (fun _ ↦ 1)
        (infeasElimResidual (fun _ ↦ 1) 0 0)).hatQuu.PosDef := by
      rw [hhat, posDef_fin1_iff]; norm_num
    have halpha : (infeasCoeffsOfQ Q (fun _ ↦ 1) (fun _ ↦ 1) 0 0).alpha = 0 := by
      rw [infeasCoeffsOfQ_alpha_eq Q _ _ _ _ hy1 hhat_pd, hhat]; simp
    have hbeta : (infeasCoeffsOfQ Q (fun _ ↦ 1) (fun _ ↦ 1) 0 0).beta =
        Matrix.of (fun _ _ ↦ -(1 / 3 : ℝ)) := by
      rw [infeasCoeffsOfQ_beta_eq Q _ _ _ _ hy1 hhat_pd, hhat]
      have hinv3 : (Matrix.of (fun _ _ : Fin 1 ↦ (3 : ℝ)))⁻¹ =
          Matrix.of (fun _ _ ↦ (1 / 3 : ℝ)) := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply]
      rw [hinv3]; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [InfeasHatQ.hatQux, Matrix.mul_apply]
    rw [halpha, hbeta, hhat]
    refine Prod.ext (by ext i; simp) (by ext i j; simp [Matrix.mul_apply]; norm_num)
  have hinfeas_strict : nonlinearHorizon2Problem.IsStrictDualFeasible
      nonlinearHorizon2InfeasStar :=
    ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ ↦ by
      ext i; simp [nonlinearHorizon2Problem, nonlinearHorizon2InfeasStar]⟩
  have hinfeas_stat : nonlinearHorizon2Problem.infeasStationarityMap 1
      nonlinearHorizon2InfeasStar = 0 := by
    rw [infeasStationarityMap_eq_zero_iff]
    refine ⟨fun t ↦ ?_, fun _ ↦ hrp_zero, fun _ ↦ hrd_zero⟩
    fin_cases t
    · change (nonlinearHorizon2Problem.infeasQ 1 nonlinearHorizon2InfeasStar 0).Qu = 0
      rw [infeasQ, infeasStageQModel, show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hV1i_eq]
      have hx0 : nonlinearHorizon2InfeasStar.x (0 : Fin 2).castSucc = 0 := by ext; rfl
      have hu0 : nonlinearHorizon2InfeasStar.u 0 = 0 := by ext; rfl
      have hs0 : nonlinearHorizon2InfeasStar.s 0 = fun _ ↦ 1 := rfl
      rw [hx0, hu0, hs0]
      exact hQ0u ▸ (by ext i; simp)
    · change (nonlinearHorizon2Problem.infeasQ 1 nonlinearHorizon2InfeasStar 1).Qu = 0
      rw [infeasQ, infeasStageQModel, show (1 : Fin 2).succ = Fin.last 2 from rfl, hV2i]
      have hx1 : nonlinearHorizon2InfeasStar.x (1 : Fin 2).castSucc = 0 := by ext; rfl
      have hu1 : nonlinearHorizon2InfeasStar.u 1 = 0 := by ext; rfl
      have hs1 : nonlinearHorizon2InfeasStar.s 1 = fun _ ↦ 1 := rfl
      rw [hx1, hu1, hs1]
      exact hQ1u ▸ (by ext i; simp)
  have hinfeas_as2 : nonlinearHorizon2Problem.SatisfiesAssumption2Infeas 1
      nonlinearHorizon2InfeasStar := by
    rw [satisfiesAssumption2Infeas_iff]
    intro t
    have hYinv : (diagMat (fun _ : Fin 1 ↦ (1 : ℝ)))⁻¹ = 1 := by
      rw [inv_diagMat (fun _ ↦ one_ne_zero)]; ext i j; simp [diagMat_def, Matrix.one_apply]
    fin_cases t
    · change (nonlinearHorizon2Problem.infeasHatQ 1 nonlinearHorizon2InfeasStar 0).hatQuu.PosDef
      rw [infeasHatQ, infeasHatQOfQ, infeasQ, hIQ,
        show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hV1i_eq]
      dsimp only
      have hx : nonlinearHorizon2InfeasStar.x (0 : Fin 2).castSucc = 0 := by ext; rfl
      have hu : nonlinearHorizon2InfeasStar.u 0 = 0 := by ext; rfl
      have hs : nonlinearHorizon2InfeasStar.s 0 = fun _ ↦ 1 := rfl
      have hy : nonlinearHorizon2InfeasStar.y 0 = fun _ ↦ 1 := rfl
      rw [hx, hu, hs, hy, posDef_fin1_iff, StageQModel.Qus_def, hYinv]
      simp only [hQ0uu, hQ0su]
      simp [diagMat_def, Matrix.mul_apply]; norm_num
    · change (nonlinearHorizon2Problem.infeasHatQ 1 nonlinearHorizon2InfeasStar 1).hatQuu.PosDef
      rw [infeasHatQ, infeasHatQOfQ, infeasQ, hIQ,
        show (1 : Fin 2).succ = Fin.last 2 from rfl, hV2i]
      dsimp only
      have hx : nonlinearHorizon2InfeasStar.x (1 : Fin 2).castSucc = 0 := by ext; rfl
      have hu : nonlinearHorizon2InfeasStar.u 1 = 0 := by ext; rfl
      have hs : nonlinearHorizon2InfeasStar.s 1 = fun _ ↦ 1 := rfl
      have hy : nonlinearHorizon2InfeasStar.y 1 = fun _ ↦ 1 := rfl
      rw [hx, hu, hs, hy, posDef_fin1_iff, StageQModel.Qus_def, hYinv]
      simp only [hQ1uu, hQ1su]
      simp [diagMat_def, Matrix.mul_apply]; norm_num
  exact ⟨hC3, hfeas_strict, hfeas_stat, hfeas_as2, hinfeas_strict, hinfeas_stat, hinfeas_as2⟩

/-- Companion $N = 2$ nonlinear optimal control problem verifying `SatisfiesAssumption1` at the
unperturbed KKT point $(\bm{0}, \bm{0}, \bm{0}, \bm{0})$:
$f(x, u) = x + u + \frac{1}{2} x^2$, $c(x, u) = x^2 - 1$, $q(x, u) = \frac{1}{2}(x^2 + u^2)$,
$p(x) = \frac{1}{2} x^2$. -/
noncomputable def nonlinearKKTProblem : OptimalControlProblem 1 1 1 2 where
  f := fun x u _ ↦ x 0 + u 0 + (1 / 2 : ℝ) * (x 0) ^ 2
  c := fun x _ _ ↦ (x 0) ^ 2 - 1
  q := fun x u ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * (u 0) ^ 2
  p := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2

/-- `nonlinearKKTProblem` satisfies Assumption 1 at the unperturbed KKT point
$(\bm{0}, \bm{0}, \bm{0}, \bm{0})$ with $\bar x_0 = 0$. -/
theorem nonvacuous_assumption1 :
    nonlinearKKTProblem.SatisfiesAssumption1 0 0 0 0 0 := by
  have hq1 := (by change ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (1 / 2 : ℝ) * (p.1 0) ^ 2 + (1 / 2 : ℝ) * (p.2 0) ^ 2); fun_prop :
    ContDiff ℝ 2 (Function.uncurry nonlinearKKTProblem.q)).differentiable (by norm_num) (0, 0)
  have hc1 := (by change ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fun _ : Fin 1 ↦
      (p.1 0) ^ 2 - 1); rw [contDiff_pi]; intro _; fun_prop :
    ContDiff ℝ 2 (Function.uncurry nonlinearKKTProblem.c)).differentiable (by norm_num) (0, 0)
  have hC2 : nonlinearKKTProblem.IsC2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fun _ : Fin 1 ↦
        p.1 0 + p.2 0 + (1 / 2 : ℝ) * (p.1 0) ^ 2)
      rw [contDiff_pi]; intro _; fun_prop
    · change ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fun _ : Fin 1 ↦
        (p.1 0) ^ 2 - 1)
      rw [contDiff_pi]; intro _; fun_prop
    · change ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (1 / 2 : ℝ) * (p.1 0) ^ 2 + (1 / 2 : ℝ) * (p.2 0) ^ 2)
      fun_prop
    · change ContDiff ℝ 2 (fun x : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (x 0) ^ 2)
      fun_prop
  have hp1 : ∀ x : Fin 1 → ℝ, HasFDerivAt nonlinearKKTProblem.p ((x 0) • projVec1) x :=
    fun x ↦ by
      refine (((projVec1.hasFDerivAt (x := x)).pow 2).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp [projVec1]; ring
  have hp2 : HasFDerivAt (fderiv ℝ nonlinearKKTProblem.p)
      (((1 : ℝ) • projVec1).smulRight projVec1) 0 := by
    rw [show fderiv ℝ nonlinearKKTProblem.p = fun x ↦ (x 0) • projVec1 from
      funext fun x ↦ (hp1 x).fderiv]
    refine (projVec1.hasFDerivAt (x := (0 : Fin 1 → ℝ))).smul_const projVec1 |>.congr_fderiv ?_
    ext v w; simp [projVec1]
  have hq_fd : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), HasFDerivAt (Function.uncurry
      nonlinearKKTProblem.q) ((p.1 0) • projX1 + (p.2 0) • projU1) p := fun p ↦ by
    have h := (((projX1.hasFDerivAt (x := p)).pow 2).const_smul (1 / 2 : ℝ)).add
      (((projU1.hasFDerivAt (x := p)).pow 2).const_smul (1 / 2 : ℝ))
    refine h.congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projX1, projU1]; ring
  have hq2 : HasFDerivAt (fderiv ℝ (Function.uncurry nonlinearKKTProblem.q))
      (((1 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projX1 +
        ((0 : ℝ) • projX1 + (1 : ℝ) • projU1).smulRight projU1) (0, 0) := by
    rw [show fderiv ℝ (Function.uncurry nonlinearKKTProblem.q) =
      fun p ↦ (p.1 0) • projX1 + (p.2 0) • projU1 from funext fun p ↦ (hq_fd p).fderiv]
    refine ((projX1.hasFDerivAt.smul_const projX1).add
      (projU1.hasFDerivAt.smul_const projU1)).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨w1, w2⟩
    simp [projX1, projU1]
  have hgp : gradVec nonlinearKKTProblem.p 0 = 0 := by
    rw [gradVec1_eq (hp1 0)]; ext i; simp
  have hhp := hessianMat1_eq hp2
  obtain ⟨hgqx, hgqu⟩ := partialGrad1_eq (hq_fd (0, 0))
  obtain ⟨hqqxx, hqqxu, hqquu⟩ := partialHess1_eq hq2
  have hlX : nonlinearKKTProblem.stageLagrangianX 0 0 0 = 0 := by
    rw [nonlinearKKTProblem.stageLagrangianX_eq 0 hq1 hc1]; ext i; simp [hgqx]
  have hlU : nonlinearKKTProblem.stageLagrangianU 0 0 0 = 0 := by
    rw [nonlinearKKTProblem.stageLagrangianU_eq 0 hq1 hc1]; ext i; simp [hgqu]
  have hlXX : nonlinearKKTProblem.stageLagrangianXX 0 0 0 = Matrix.of (fun _ _ ↦ 1) := by
    rw [nonlinearKKTProblem.stageLagrangianXX_eq hC2]; simp [hqqxx]
  have hlXU : nonlinearKKTProblem.stageLagrangianXU 0 0 0 = 0 := by
    rw [nonlinearKKTProblem.stageLagrangianXU_eq hC2]; ext i j; simp [hqqxu]
  have hlUU : nonlinearKKTProblem.stageLagrangianUU 0 0 0 = Matrix.of (fun _ _ ↦ 1) := by
    rw [nonlinearKKTProblem.stageLagrangianUU_eq hC2]; simp [hqquu]
  refine ⟨?_, ?_, fun dx du hcrit hne ↦ ?_⟩
  · rw [isKKT_iff, isPerturbedKKT_iff]
    refine ⟨fun t ↦ ?_, ?_, fun t ↦ ?_, ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ le_rfl⟩
    · simp [gradLagrangianX_def, hlX]
    · simp [gradLagrangianXN_def, hgp]
    · simp [gradLagrangianU_def, hlU]
    · simp [gradLagrangianLambda0_def]
    · ext i; simp [gradLagrangianLambdaSucc_def, nonlinearKKTProblem]
    · ext i; simp [compResidual_apply]
    · intro i; simp [nonlinearKKTProblem]
  · intro t i; simp [nonlinearKKTProblem]
  · rw [lagrangianQuadForm_def]
    simp only [Pi.zero_apply, hlXX, hlXU, hlUU, hhp, tensorContract_zero_left, add_zero,
      Matrix.zero_mulVec, dotProduct_zero, mul_zero]
    have hsum : (∑ t : Fin 2, (dx t.castSucc ⬝ᵥ (Matrix.of (fun _ _ ↦ (1 : ℝ)) *ᵥ
        dx t.castSucc) + du t ⬝ᵥ (Matrix.of (fun _ _ ↦ (1 : ℝ)) *ᵥ du t))) +
        dx (Fin.last 2) ⬝ᵥ (Matrix.of (fun _ _ ↦ (1 : ℝ)) *ᵥ dx (Fin.last 2)) =
        (dx 0 0) ^ 2 + (dx 1 0) ^ 2 + (dx 2 0) ^ 2 + (du 0 0) ^ 2 + (du 1 0) ^ 2 := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec]; ring
    rw [hsum]
    have hsum3 : (dx 0 0) ^ 2 + (dx 1 0) ^ 2 + (dx 2 0) ^ 2 = ∑ j : Fin 3, (dx j 0) ^ 2 := by
      simp [Fin.sum_univ_three]
    have hsum2 : (du 0 0) ^ 2 + (du 1 0) ^ 2 = ∑ j : Fin 2, (du j 0) ^ 2 := by
      simp [Fin.sum_univ_two]
    rcases hne with hdx | hdu
    · obtain ⟨t, ht⟩ : ∃ t : Fin 3, dx t 0 ≠ 0 := by
        by_contra h
        push Not at h
        exact hdx (funext fun t ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h t)
      have hle := Finset.single_le_sum (f := fun j : Fin 3 ↦ (dx j 0) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ t)
      have hpos_t : 0 < (dx t 0) ^ 2 := sq_pos_of_ne_zero ht
      linarith [sq_nonneg (du 0 0), sq_nonneg (du 1 0)]
    · obtain ⟨t, ht⟩ : ∃ t : Fin 2, du t 0 ≠ 0 := by
        by_contra h
        push Not at h
        exact hdu (funext fun t ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h t)
      have hle := Finset.single_le_sum (f := fun j : Fin 2 ↦ (du j 0) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ t)
      have hpos_t : 0 < (du t 0) ^ 2 := sq_pos_of_ne_zero ht
      linarith [sq_nonneg (dx 0 0), sq_nonneg (dx 1 0), sq_nonneg (dx 2 0)]

end NonVacuity

end Papers.arxiv_2004_12710
