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

public import Papers.arxiv_2004_12710.FeasibleIPDDP

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Fréchet Derivative Bridges for the Lagrangian and Stage $Q$-Function

Exact calculus bridges verifying that the closed-form gradient, Hessian, and stage-model formulas
in `Preliminaries.lean` and `FeasibleIPDDP.lean` coincide with the true Fréchet derivatives of
`OptimalControlProblem.lagrangian` and
`OptimalControlProblem.feasQFun` (`\eqref{dQ}`) under $C^2$ regularity:

1. **Full Lagrangian Fréchet gradient & perturbed KKT equivalence**: `fderiv_lagrangian_eq` and
`isPerturbedKKT_iff_fderiv_lagrangian`.
2. **Full Lagrangian second Fréchet derivative**:
   `snd_fderiv_lagrangian_eq_lagrangianQuadForm`.
3. **Stage $Q$-function derivatives (`\eqref{dQ}`)**: `partialGradX_feasQFun_eq`,
   `partialGradU_feasQFun_eq`, `partialHessXX_feasQFun_eq`, `partialHessXU_feasQFun_eq`, and
   `partialHessUU_feasQFun_eq`.

## Main declarations

- `Papers.arxiv_2004_12710.OptimalControlProblem.fderiv_lagrangian_eq`
- `Papers.arxiv_2004_12710.OptimalControlProblem.isPerturbedKKT_iff_fderiv_lagrangian`
- `Papers.arxiv_2004_12710.OptimalControlProblem.snd_fderiv_lagrangian_eq_lagrangianQuadForm`
- `Papers.arxiv_2004_12710.OptimalControlProblem.partialGradX_feasQFun_eq`
- `Papers.arxiv_2004_12710.OptimalControlProblem.partialGradU_feasQFun_eq`
- `Papers.arxiv_2004_12710.OptimalControlProblem.partialHessXX_feasQFun_eq`
- `Papers.arxiv_2004_12710.OptimalControlProblem.partialHessXU_feasQFun_eq`
- `Papers.arxiv_2004_12710.OptimalControlProblem.partialHessUU_feasQFun_eq`

## Source correspondence

In `ms.tex`:
- Section 2 (, , , lines 193–218):
  `fderiv_lagrangian_eq`, `isPerturbedKKT_iff_fderiv_lagrangian`,
  `snd_fderiv_lagrangian_eq_lagrangianQuadForm`.
- Section 3.A (`\eqref{dQ}`, lines 261–282): `partialGradX_feasQFun_eq`,
  `partialGradU_feasQFun_eq`, `partialHessXX_feasQFun_eq`, `partialHessXU_feasQFun_eq`,
  `partialHessUU_feasQFun_eq`.
-/

public section

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff

namespace Papers.arxiv_2004_12710

namespace OptimalControlProblem
variable {n m l N : ℕ}

/-! ### 1. Full Lagrangian Fréchet Gradient and Perturbed KKT Equivalence -/

private lemma sum_lam_dot_shift (lam dx : Fin (N + 1) → Fin n → ℝ) :
    lam 0 ⬝ᵥ dx 0 + ∑ t : Fin N, lam t.succ ⬝ᵥ dx t.succ =
      (∑ t : Fin N, lam t.castSucc ⬝ᵥ dx t.castSucc) + lam (Fin.last N) ⬝ᵥ dx (Fin.last N) := by
  rw [← Fin.sum_univ_succ (f := fun t : Fin (N + 1) ↦ lam t ⬝ᵥ dx t),
    Fin.sum_univ_castSucc (f := fun t : Fin (N + 1) ↦ lam t ⬝ᵥ dx t)]

private lemma hasFDerivAt_stageLagrangian_at (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    DifferentiableAt ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) (x, u) := by
  have hq := (hP.2.2.1.of_le one_le_two).differentiable one_ne_zero (x, u)
  have heq : (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) =
      fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        Function.uncurry P.q p +
          ∑ a : Fin l, s a * Function.uncurry (fun x' u' ↦ P.c x' u' a) p := by
    ext p; simp [Function.uncurry, stageLagrangian_def, dotProduct]
  rw [heq]
  exact hq.fun_add <| DifferentiableAt.fun_sum fun a _ ↦
    (((contDiff_component hP.2.1 a).of_le one_le_two).differentiable one_ne_zero (x, u)).const_mul
      (s a)

private lemma hasFDerivAt_lagrangian_full (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (x₀ : Fin n → ℝ) (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) :
    let X := Fin (N + 1) → Fin n → ℝ
    let U := Fin N → Fin m → ℝ
    HasFDerivAt (fun p : X × U × X ↦ P.lagrangian x₀ p.1 p.2.1 p.2.2 s)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun d : X × U × X ↦
            (∑ t : Fin N, P.gradLagrangianX x u lam s t ⬝ᵥ d.1 t.castSucc) +
              P.gradLagrangianXN x lam ⬝ᵥ d.1 (Fin.last N) +
              (∑ t : Fin N, P.gradLagrangianU x u lam s t ⬝ᵥ d.2.1 t) +
              gradLagrangianLambda0 x₀ x ⬝ᵥ d.2.2 0 +
              ∑ t : Fin N, P.gradLagrangianLambdaSucc x u t ⬝ᵥ d.2.2 t.succ
           map_add' := fun a b ↦ by
             dsimp only [X, U] at a b ⊢
             simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add,
               Finset.sum_add_distrib]
             ring
           map_smul' := fun (c : ℝ) a ↦ by
             dsimp only [X, U] at a ⊢
             simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
               RingHom.id_apply, ← Finset.mul_sum]
             ring } : (X × U × X) →ₗ[ℝ] ℝ))
      (x, u, lam) := by
  intro X U
  let px (t : Fin (N + 1)) : (X × U × X) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) t).comp (ContinuousLinearMap.fst ℝ X (U × X))
  let pu (t : Fin N) : (X × U × X) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) t).comp
      ((ContinuousLinearMap.fst ℝ U X).comp (ContinuousLinearMap.snd ℝ X (U × X)))
  let pl (t : Fin (N + 1)) : (X × U × X) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) t).comp
      ((ContinuousLinearMap.snd ℝ U X).comp (ContinuousLinearMap.snd ℝ X (U × X)))
  have hf1 := (hP.1.of_le one_le_two).differentiable one_ne_zero
  have hp1 := (hP.2.2.2.of_le one_le_two).differentiable one_ne_zero
  have h1 : HasFDerivAt
      (fun p : X × U × X ↦ ∑ t : Fin N, P.stageLagrangian (p.1 t.castSucc) (p.2.1 t) (s t))
      (∑ t : Fin N,
        (fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' (s t))
          (x t.castSucc, u t)).comp ((px t.castSucc).prod (pu t)))
      (x, u, lam) :=
    HasFDerivAt.fun_sum fun t _ ↦
      show HasFDerivAt
          ((Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' (s t)) ∘
            ((px t.castSucc).prod (pu t))) _ (x, u, lam) from
        (P.hasFDerivAt_stageLagrangian_at hP (x t.castSucc) (u t) (s t)).hasFDerivAt.comp
          (x, u, lam) ((px t.castSucc).prod (pu t)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : X × U × X ↦ P.p (p.1 (Fin.last N)))
      ((fderiv ℝ P.p (x (Fin.last N))).comp (px (Fin.last N))) (x, u, lam) :=
    (hp1 (x (Fin.last N))).hasFDerivAt.comp (x, u, lam) (px (Fin.last N)).hasFDerivAt
  have h3 : HasFDerivAt (fun p : X × U × X ↦ p.2.2 0 ⬝ᵥ (x₀ - p.1 0))
      (∑ i : Fin n,
        (lam 0 i • (-(ContinuousLinearMap.proj (R := ℝ) i).comp (px 0)) +
          (x₀ i - x 0 i) • ((ContinuousLinearMap.proj (R := ℝ) i).comp (pl 0))))
      (x, u, lam) := by
    have heq : (fun p : X × U × X ↦ p.2.2 0 ⬝ᵥ (x₀ - p.1 0)) =
        fun p ↦ ∑ i : Fin n, p.2.2 0 i * (x₀ i - p.1 0 i) :=
      funext fun p ↦ by simp [dotProduct]
    rw [heq]
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have ha : HasFDerivAt (fun p : X × U × X ↦ p.2.2 0 i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (pl 0)) (x, u, lam) :=
      ((ContinuousLinearMap.proj (R := ℝ) i).comp (pl 0)).hasFDerivAt
    have hb : HasFDerivAt (fun p : X × U × X ↦ x₀ i - p.1 0 i)
        (-((ContinuousLinearMap.proj (R := ℝ) i).comp (px 0))) (x, u, lam) :=
      ((hasFDerivAt_const (x₀ i) (x, u, lam)).fun_sub
        (((ContinuousLinearMap.proj (R := ℝ) i).comp (px 0)).hasFDerivAt)).congr_fderiv
        (zero_sub _)
    exact ha.fun_mul hb
  have h4 : HasFDerivAt
      (fun p : X × U × X ↦ ∑ t : Fin N,
        p.2.2 t.succ ⬝ᵥ (P.f (p.1 t.castSucc) (p.2.1 t) - p.1 t.succ))
      (∑ t : Fin N, ∑ a : Fin n,
        (lam t.succ a • (((ContinuousLinearMap.proj (R := ℝ) a).comp
            ((fderiv ℝ (Function.uncurry P.f) (x t.castSucc, u t)).comp
              ((px t.castSucc).prod (pu t)))) -
            ((ContinuousLinearMap.proj (R := ℝ) a).comp (px t.succ))) +
          (P.f (x t.castSucc) (u t) a - x t.succ a) •
            ((ContinuousLinearMap.proj (R := ℝ) a).comp (pl t.succ))))
      (x, u, lam) := by
    have heq : (fun p : X × U × X ↦
        ∑ t : Fin N, p.2.2 t.succ ⬝ᵥ (P.f (p.1 t.castSucc) (p.2.1 t) - p.1 t.succ)) =
        fun p ↦ ∑ t : Fin N, ∑ a : Fin n,
          p.2.2 t.succ a * (P.f (p.1 t.castSucc) (p.2.1 t) a - p.1 t.succ a) :=
      funext fun p ↦ by simp [dotProduct]
    rw [heq]
    refine HasFDerivAt.fun_sum fun t _ ↦ HasFDerivAt.fun_sum fun a _ ↦ ?_
    have ha : HasFDerivAt (fun p : X × U × X ↦ p.2.2 t.succ a)
        ((ContinuousLinearMap.proj (R := ℝ) a).comp (pl t.succ)) (x, u, lam) :=
      ((ContinuousLinearMap.proj (R := ℝ) a).comp (pl t.succ)).hasFDerivAt
    have hft : HasFDerivAt (fun p : X × U × X ↦ P.f (p.1 t.castSucc) (p.2.1 t) a)
        ((ContinuousLinearMap.proj (R := ℝ) a).comp
          ((fderiv ℝ (Function.uncurry P.f) (x t.castSucc, u t)).comp
            ((px t.castSucc).prod (pu t)))) (x, u, lam) :=
      show HasFDerivAt
          (((ContinuousLinearMap.proj (R := ℝ) a) ∘ Function.uncurry P.f) ∘
            ((px t.castSucc).prod (pu t))) _ (x, u, lam) from
        (((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt.comp (x t.castSucc, u t)
            (hf1 (x t.castSucc, u t)).hasFDerivAt).comp (x, u, lam)
            ((px t.castSucc).prod (pu t)).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.comp_assoc _ _ _)
    have hxt : HasFDerivAt (fun p : X × U × X ↦ p.1 t.succ a)
        ((ContinuousLinearMap.proj (R := ℝ) a).comp (px t.succ)) (x, u, lam) :=
      ((ContinuousLinearMap.proj (R := ℝ) a).comp (px t.succ)).hasFDerivAt
    exact ha.fun_mul (hft.fun_sub hxt)
  have hsum : HasFDerivAt (fun p : X × U × X ↦ P.lagrangian x₀ p.1 p.2.1 p.2.2 s) _ (x, u, lam) :=
    ((h1.fun_add h2).fun_add h3).fun_add h4
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dx, du, dlam⟩
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    add_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, neg_apply, sub_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, px, pu, pl]
  have hstage : ∀ t : Fin N,
      fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' (s t))
        (x t.castSucc, u t) (dx t.castSucc, du t) =
      P.stageLagrangianX (x t.castSucc) (u t) (s t) ⬝ᵥ dx t.castSucc +
        P.stageLagrangianU (x t.castSucc) (u t) (s t) ⬝ᵥ du t := fun t ↦
    fderiv_uncurry_eq_partialGrad _ _ _ _ _
  have hp_term : fderiv ℝ P.p (x (Fin.last N)) (dx (Fin.last N)) =
      gradVec P.p (x (Fin.last N)) ⬝ᵥ dx (Fin.last N) := (gradVec_dotProduct _ _ _).symm
  have h3_term :
      (∑ i : Fin n, (lam 0 i * -dx 0 i + (x₀ i - x 0 i) * dlam 0 i)) =
      -(lam 0 ⬝ᵥ dx 0) + gradLagrangianLambda0 x₀ x ⬝ᵥ dlam 0 := by
    simp only [Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, dotProduct,
      gradLagrangianLambda0_def, Pi.sub_apply]
  have h4_term :
      (∑ t : Fin N, ∑ a : Fin n,
        (lam t.succ a * (fderiv ℝ (Function.uncurry P.f) (x t.castSucc, u t)
            (dx t.castSucc, du t) a - dx t.succ a) +
          (P.f (x t.castSucc) (u t) a - x t.succ a) * dlam t.succ a)) =
      (∑ t : Fin N, ((jacobianX P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ) ⬝ᵥ dx t.castSucc) +
        (∑ t : Fin N, ((jacobianU P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ) ⬝ᵥ du t) -
        (∑ t : Fin N, lam t.succ ⬝ᵥ dx t.succ) +
        ∑ t : Fin N, P.gradLagrangianLambdaSucc x u t ⬝ᵥ dlam t.succ := by
    have hstep : ∀ t : Fin N,
        (∑ a : Fin n,
          (lam t.succ a * (fderiv ℝ (Function.uncurry P.f) (x t.castSucc, u t)
              (dx t.castSucc, du t) a - dx t.succ a) +
            (P.f (x t.castSucc) (u t) a - x t.succ a) * dlam t.succ a)) =
        (((jacobianX P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ) ⬝ᵥ dx t.castSucc +
          ((jacobianU P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ) ⬝ᵥ du t -
          lam t.succ ⬝ᵥ dx t.succ) +
          P.gradLagrangianLambdaSucc x u t ⬝ᵥ dlam t.succ := by
      intro t
      rw [fderiv_vec_uncurry_eq_jacobian]
      have hdot1 : lam t.succ ⬝ᵥ (jacobianX P.f (x t.castSucc) (u t) *ᵥ dx t.castSucc) =
          ((jacobianX P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ) ⬝ᵥ dx t.castSucc := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hdot2 : lam t.succ ⬝ᵥ (jacobianU P.f (x t.castSucc) (u t) *ᵥ du t) =
          ((jacobianU P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ) ⬝ᵥ du t := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [← hdot1, ← hdot2]
      simp only [Finset.sum_add_distrib, dotProduct, Pi.add_apply, Pi.sub_apply,
        gradLagrangianLambdaSucc_def, mul_sub, mul_add, Finset.sum_sub_distrib]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hp_term, h3_term, h4_term]
  simp_rw [hstage, Finset.sum_add_distrib]
  have hshift := sum_lam_dot_shift lam dx
  have hgx : (∑ t : Fin N, P.gradLagrangianX x u lam s t ⬝ᵥ dx t.castSucc) =
      (∑ t : Fin N, P.stageLagrangianX (x t.castSucc) (u t) (s t) ⬝ᵥ dx t.castSucc) +
        (∑ t : Fin N, ((jacobianX P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ) ⬝ᵥ dx t.castSucc) -
        ∑ t : Fin N, lam t.castSucc ⬝ᵥ dx t.castSucc := by
    simp only [gradLagrangianX_def, sub_dotProduct, add_dotProduct, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hgxN : P.gradLagrangianXN x lam ⬝ᵥ dx (Fin.last N) =
      gradVec P.p (x (Fin.last N)) ⬝ᵥ dx (Fin.last N) - lam (Fin.last N) ⬝ᵥ dx (Fin.last N) := by
    simp only [gradLagrangianXN_def, sub_dotProduct]
  have hgu : (∑ t : Fin N, P.gradLagrangianU x u lam s t ⬝ᵥ du t) =
      (∑ t : Fin N, P.stageLagrangianU (x t.castSucc) (u t) (s t) ⬝ᵥ du t) +
        ∑ t : Fin N, ((jacobianU P.f (x t.castSucc) (u t))ᵀ *ᵥ lam t.succ) ⬝ᵥ du t := by
    simp only [gradLagrangianU_def, add_dotProduct, Finset.sum_add_distrib]
  linarith

/-- **Full Lagrangian Fréchet derivative**: under $C^2$
regularity, the Fréchet derivative of $(\bm{x}, \bm{u}, \bm{\lambda}) \mapsto
L(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s})$ equals the inner product with `gradLagrangianX`,
`gradLagrangianXN`, `gradLagrangianU`, `gradLagrangianLambda0`, and `gradLagrangianLambdaSucc`. -/
theorem fderiv_lagrangian_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (x₀ : Fin n → ℝ) (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ)
    (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ)
    (dlam : Fin (N + 1) → Fin n → ℝ) :
    fderiv ℝ (fun p : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ) ×
        (Fin (N + 1) → Fin n → ℝ) ↦ P.lagrangian x₀ p.1 p.2.1 p.2.2 s)
      (x, u, lam) (dx, du, dlam) =
    (∑ t : Fin N, P.gradLagrangianX x u lam s t ⬝ᵥ dx t.castSucc) +
      P.gradLagrangianXN x lam ⬝ᵥ dx (Fin.last N) +
      (∑ t : Fin N, P.gradLagrangianU x u lam s t ⬝ᵥ du t) +
      gradLagrangianLambda0 x₀ x ⬝ᵥ dlam 0 +
      ∑ t : Fin N, P.gradLagrangianLambdaSucc x u t ⬝ᵥ dlam t.succ := by
  rw [(P.hasFDerivAt_lagrangian_full hP x₀ x u lam s).fderiv]
  rfl

/-- **Exact equivalence of `IsPerturbedKKT` with Fréchet stationarity of `lagrangian`**: under
$C^2$ regularity, `P.IsPerturbedKKT x₀ μ x u lam s` holds if and only if
the full Fréchet derivative of $L(\cdot, \cdot, \cdot, \bm{s})$ at $(\bm{x}, \bm{u}, \bm{\lambda})$
vanishes together with perturbed complementarity and primal-dual sign feasibility. -/
theorem isPerturbedKKT_iff_fderiv_lagrangian (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (x₀ : Fin n → ℝ) (μ : ℝ) (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) :
    P.IsPerturbedKKT x₀ μ x u lam s ↔
      fderiv ℝ (fun p : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ) ×
          (Fin (N + 1) → Fin n → ℝ) ↦ P.lagrangian x₀ p.1 p.2.1 p.2.2 s) (x, u, lam) = 0 ∧
        (∀ t : Fin N, P.compResidual μ (x t.castSucc) (u t) (s t) = 0) ∧
        (∀ t : Fin N, P.c (x t.castSucc) (u t) ≤ 0) ∧
        (∀ t : Fin N, 0 ≤ s t) := by
  rw [isPerturbedKKT_iff]
  constructor
  · rintro ⟨hx, hxN, hu, hl0, hlS, hcomp, hc, hs⟩
    refine ⟨?_, hcomp, hc, hs⟩
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du, dlam⟩
    rw [P.fderiv_lagrangian_eq hP x₀ x u lam s dx du dlam]
    simp [hx, hxN, hu, hl0, hlS]
  · rintro ⟨hfd, hcomp, hc, hs⟩
    have heval : ∀ (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ)
        (dlam : Fin (N + 1) → Fin n → ℝ),
        (∑ t : Fin N, P.gradLagrangianX x u lam s t ⬝ᵥ dx t.castSucc) +
          P.gradLagrangianXN x lam ⬝ᵥ dx (Fin.last N) +
          (∑ t : Fin N, P.gradLagrangianU x u lam s t ⬝ᵥ du t) +
          gradLagrangianLambda0 x₀ x ⬝ᵥ dlam 0 +
          ∑ t : Fin N, P.gradLagrangianLambdaSucc x u t ⬝ᵥ dlam t.succ = 0 := fun dx du dlam ↦ by
      rw [← P.fderiv_lagrangian_eq hP x₀ x u lam s dx du dlam, hfd]
      rfl
    refine ⟨fun t ↦ funext fun i ↦ ?_, funext fun i ↦ ?_, fun t ↦ funext fun j ↦ ?_,
      funext fun i ↦ ?_, fun t ↦ funext fun i ↦ ?_, hcomp, hc, hs⟩
    · have h0 := heval (Pi.single t.castSucc (Pi.single i 1)) 0 0
      rw [Finset.sum_eq_single t (fun t' _ hne ↦ by
        simp [Pi.single_eq_of_ne (Fin.castSucc_injective N |>.ne hne)]) (by simp)] at h0
      simpa [Pi.single_apply, Fin.castSucc_ne_last, dotProduct] using h0
    · have h0 := heval (Pi.single (Fin.last N) (Pi.single i 1)) 0 0
      simpa [Pi.single_apply, (Fin.castSucc_ne_last _).symm, dotProduct] using h0
    · have h0 := heval 0 (Pi.single t (Pi.single j 1)) 0
      simp only [Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero, zero_add, add_zero] at h0
      rw [Finset.sum_eq_single t (fun t' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (by simp)] at h0
      simpa [Pi.single_apply, dotProduct] using h0
    · have h0 := heval 0 0 (Pi.single 0 (Pi.single i 1))
      simpa [Pi.single_apply, Fin.succ_ne_zero, dotProduct] using h0
    · have h0 := heval 0 0 (Pi.single t.succ (Pi.single i 1))
      simp only [Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero, zero_add, add_zero,
        Pi.single_eq_of_ne (Fin.succ_ne_zero t).symm] at h0
      rw [Finset.sum_eq_single t (fun t' _ hne ↦ by
        simp [Pi.single_eq_of_ne (Fin.succ_injective N |>.ne hne)]) (by simp)] at h0
      simpa [Pi.single_apply, dotProduct] using h0

/-! ### 2. Second Fréchet Derivative of the Full Lagrangian -/

private lemma contDiff_two_lagrangian_xu (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (x₀ : Fin n → ℝ) (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ) :
    ContDiff ℝ 2 (fun p : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦
      P.lagrangian x₀ p.1 p.2 lam s) := by
  let X := Fin (N + 1) → Fin n → ℝ
  let U := Fin N → Fin m → ℝ
  let px (t : Fin (N + 1)) : (X × U) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) t).comp (ContinuousLinearMap.fst ℝ X U)
  let pu (t : Fin N) : (X × U) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) t).comp (ContinuousLinearMap.snd ℝ X U)
  have h1 : ContDiff ℝ 2 (fun p : X × U ↦
      ∑ t : Fin N, P.stageLagrangian (p.1 t.castSucc) (p.2 t) (s t)) :=
    ContDiff.sum fun t _ ↦ by
      have hq : ContDiff ℝ 2 (fun p : X × U ↦ P.q (p.1 t.castSucc) (p.2 t)) :=
        hP.2.2.1.comp ((px t.castSucc).prod (pu t)).contDiff
      have hc : ContDiff ℝ 2
          (fun p : X × U ↦ ∑ a : Fin l, s t a * P.c (p.1 t.castSucc) (p.2 t) a) :=
        ContDiff.sum fun a _ ↦
          (contDiff_const (c := s t a)).mul ((contDiff_component hP.2.1 a).comp
            ((px t.castSucc).prod (pu t)).contDiff)
      simpa [stageLagrangian_def, dotProduct] using hq.add hc
  have h2 : ContDiff ℝ 2 (fun p : X × U ↦ P.p (p.1 (Fin.last N))) :=
    hP.2.2.2.comp (px (Fin.last N)).contDiff
  have h3 : ContDiff ℝ 2 (fun p : X × U ↦ lam 0 ⬝ᵥ (x₀ - p.1 0)) := by
    have heq : (fun p : X × U ↦ lam 0 ⬝ᵥ (x₀ - p.1 0)) =
        fun p ↦ ∑ i : Fin n, lam 0 i * (x₀ i - p.1 0 i) :=
      funext fun p ↦ by simp [dotProduct]
    rw [heq]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul
      (contDiff_const.sub (((ContinuousLinearMap.proj (R := ℝ) i).comp (px 0)).contDiff))
  have h4 : ContDiff ℝ 2 (fun p : X × U ↦
      ∑ t : Fin N, lam t.succ ⬝ᵥ (P.f (p.1 t.castSucc) (p.2 t) - p.1 t.succ)) :=
    ContDiff.sum fun t _ ↦ by
      have heq : (fun p : X × U ↦ lam t.succ ⬝ᵥ (P.f (p.1 t.castSucc) (p.2 t) - p.1 t.succ)) =
          fun p ↦ ∑ a : Fin n, lam t.succ a * (P.f (p.1 t.castSucc) (p.2 t) a - p.1 t.succ a) :=
        funext fun p ↦ by simp [dotProduct]
      rw [heq]
      exact ContDiff.sum fun a _ ↦ contDiff_const.mul
        (((contDiff_component hP.1 a).comp ((px t.castSucc).prod (pu t)).contDiff).sub
          (((ContinuousLinearMap.proj (R := ℝ) a).comp (px t.succ)).contDiff))
  exact ((h1.add h2).add h3).add h4

private lemma fderiv_lagrangian_xu_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (x₀ : Fin n → ℝ) (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ)
    (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ) :
    fderiv ℝ (fun p : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦
        P.lagrangian x₀ p.1 p.2 lam s) (x, u) (dx, du) =
      (∑ t : Fin N, P.gradLagrangianX x u lam s t ⬝ᵥ dx t.castSucc) +
        P.gradLagrangianXN x lam ⬝ᵥ dx (Fin.last N) +
        ∑ t : Fin N, P.gradLagrangianU x u lam s t ⬝ᵥ du t := by
  let X := Fin (N + 1) → Fin n → ℝ
  let U := Fin N → Fin m → ℝ
  let emb : X × U → X × U × X := fun p ↦ (p.1, p.2, lam)
  have hemb : HasFDerivAt emb
      ((ContinuousLinearMap.fst ℝ X U).prod
        ((ContinuousLinearMap.snd ℝ X U).prod (0 : (X × U) →L[ℝ] X))) (x, u) :=
    (ContinuousLinearMap.fst ℝ X U).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ X U).hasFDerivAt.prodMk (hasFDerivAt_const lam (x, u)))
  have hcomp := (P.hasFDerivAt_lagrangian_full hP x₀ x u lam s).comp (x, u) hemb
  rw [show (fun p : X × U ↦ P.lagrangian x₀ p.1 p.2 lam s) =
      (fun p : X × U × X ↦ P.lagrangian x₀ p.1 p.2.1 p.2.2 s) ∘ emb from rfl, hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, X]

private lemma hasFDerivAt_dot_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {g : E → Fin d → ℝ} {L : E →L[ℝ] (Fin d → ℝ)} {p : E} (v : Fin d → ℝ)
    (hg : HasFDerivAt g L p) :
    HasFDerivAt (fun z ↦ g z ⬝ᵥ v)
      (ContinuousLinearMap.mk
        ({ toFun := fun h ↦ L h ⬝ᵥ v
           map_add' := fun a b ↦ by simp [add_dotProduct]
           map_smul' := fun (c : ℝ) a ↦ by simp [smul_dotProduct] } : E →ₗ[ℝ] ℝ)
        (L.continuous.dotProduct continuous_const)) p := by
  have heq : (fun z ↦ g z ⬝ᵥ v) = fun z ↦ ∑ i : Fin d, g z i * v i := funext fun _ ↦ rfl
  rw [heq]
  have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin d, g z i * v i)
      (∑ i : Fin d, v i • ((ContinuousLinearMap.proj (R := ℝ) i).comp L)) p :=
    HasFDerivAt.fun_sum fun i _ ↦
      show HasFDerivAt (fun z ↦ ((ContinuousLinearMap.proj (R := ℝ) i) ∘ g) z * v i) _ p from
        (((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp p hg).mul_const (v i))
  refine hsum.congr_fderiv ?_
  ext h
  simp [dotProduct, mul_comm]

private lemma fderiv_jacobianX_transpose_mulVec_eq {k : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)} (hF : ContDiff ℝ 2 (Function.uncurry F))
    (w : Fin k → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (jacobianX F p.1 p.2)ᵀ *ᵥ w)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun d : (Fin n → ℝ) × (Fin m → ℝ) ↦
            tensorContract w (tensorXX F x u) *ᵥ d.1 + tensorContract w (tensorXU F x u) *ᵥ d.2
           map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]; abel
           map_smul' := fun (c : ℝ) a ↦ by
             simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_add,
               RingHom.id_apply] } : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ))) (x, u) := by
  have hf1 : ∀ p, DifferentiableAt ℝ (Function.uncurry F) p :=
    fun p ↦ (hF.of_le one_le_two).differentiable one_ne_zero p
  have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (jacobianX F p.1 p.2)ᵀ *ᵥ w) =
      fun p ↦ ∑ a : Fin k, w a • partialGradX (fun x' u' ↦ F x' u' a) p.1 p.2 := by
    ext p i
    simp only [mulVec, dotProduct, Matrix.transpose_apply, jacobianX_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, partialGradX_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hca : (Function.uncurry fun x' u' ↦ F x' u' a) =
        (ContinuousLinearMap.proj (R := ℝ) a) ∘ Function.uncurry F := by ext q; rfl
    rw [hca,
      (((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt).comp p (hf1 p).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mul_comm]
  rw [heq]
  have hsum : HasFDerivAt
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        ∑ a : Fin k, w a • partialGradX (fun x' u' ↦ F x' u' a) p.1 p.2)
      (∑ a : Fin k, w a • fderiv ℝ
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX (fun x' u' ↦ F x' u' a) p.1 p.2)
        (x, u)) (x, u) :=
    HasFDerivAt.fun_sum fun a _ ↦ by
      have hd :
          DifferentiableAt ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ F x' u' a)) (x, u) :=
        ((contDiff_succ_iff_fderiv.1 (contDiff_component hF a)).2.2).differentiable one_ne_zero
          (x, u)
      have hcomp : DifferentiableAt ℝ
          (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX (fun x' u' ↦ F x' u' a) p.1 p.2)
          (x, u) := by
        rw [differentiableAt_pi]
        intro i
        have : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
            partialGradX (fun x' u' ↦ F x' u' a) p.1 p.2 i) =
            (ContinuousLinearMap.apply ℝ ℝ ((Pi.single i (1 : ℝ)), (0 : Fin m → ℝ))) ∘
              fderiv ℝ (Function.uncurry fun x' u' ↦ F x' u' a) := by ext p; rfl
        rw [this]
        exact ((ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp (x, u)
          hd.hasFDerivAt).differentiableAt
      exact hcomp.hasFDerivAt.const_smul (w a)
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨vx, vu⟩
  ext i
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    fderiv_partialGradX_eq_partialHess (contDiff_component hF _), mulVec, dotProduct,
    tensorContract_apply, tensorXX_apply, tensorXU_apply, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1 <;>
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma fderiv_jacobianU_transpose_mulVec_eq {k : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin k → ℝ)} (hF : ContDiff ℝ 2 (Function.uncurry F))
    (w : Fin k → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (jacobianU F p.1 p.2)ᵀ *ᵥ w)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun d : (Fin n → ℝ) × (Fin m → ℝ) ↦
            tensorContract w (tensorUX F x u) *ᵥ d.1 + tensorContract w (tensorUU F x u) *ᵥ d.2
           map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]; abel
           map_smul' := fun (c : ℝ) a ↦ by
             simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_add,
               RingHom.id_apply] } : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin m → ℝ))) (x, u) := by
  have hf1 : ∀ p, DifferentiableAt ℝ (Function.uncurry F) p :=
    fun p ↦ (hF.of_le one_le_two).differentiable one_ne_zero p
  have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (jacobianU F p.1 p.2)ᵀ *ᵥ w) =
      fun p ↦ ∑ a : Fin k, w a • partialGradU (fun x' u' ↦ F x' u' a) p.1 p.2 := by
    ext p j
    simp only [mulVec, dotProduct, Matrix.transpose_apply, jacobianU_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, partialGradU_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hca : (Function.uncurry fun x' u' ↦ F x' u' a) =
        (ContinuousLinearMap.proj (R := ℝ) a) ∘ Function.uncurry F := by ext q; rfl
    rw [hca,
      (((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt).comp p (hf1 p).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mul_comm]
  rw [heq]
  have hsum : HasFDerivAt
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        ∑ a : Fin k, w a • partialGradU (fun x' u' ↦ F x' u' a) p.1 p.2)
      (∑ a : Fin k, w a • fderiv ℝ
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU (fun x' u' ↦ F x' u' a) p.1 p.2)
        (x, u)) (x, u) :=
    HasFDerivAt.fun_sum fun a _ ↦ by
      have hd :
          DifferentiableAt ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ F x' u' a)) (x, u) :=
        ((contDiff_succ_iff_fderiv.1 (contDiff_component hF a)).2.2).differentiable one_ne_zero
          (x, u)
      have hcomp : DifferentiableAt ℝ
          (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU (fun x' u' ↦ F x' u' a) p.1 p.2)
          (x, u) := by
        rw [differentiableAt_pi]
        intro j
        have : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
            partialGradU (fun x' u' ↦ F x' u' a) p.1 p.2 j) =
            (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (Pi.single j (1 : ℝ)))) ∘
              fderiv ℝ (Function.uncurry fun x' u' ↦ F x' u' a) := by ext p; rfl
        rw [this]
        exact ((ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp (x, u)
          hd.hasFDerivAt).differentiableAt
      exact hcomp.hasFDerivAt.const_smul (w a)
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨vx, vu⟩
  ext j
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    fderiv_partialGradU_eq_partialHess (contDiff_component hF _), mulVec, dotProduct,
    tensorContract_apply, tensorUX_apply, tensorXU_apply, tensorUU_apply, partialHessUX_def,
    Matrix.transpose_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1 <;>
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Second Fréchet derivative of `lagrangian` equals `lagrangianQuadForm`**:
under $C^2$ regularity, evaluating the second Fréchet derivative of
$(\bm{x}, \bm{u}) \mapsto L(\bm{x}, \bm{u}, \bm{\lambda}, \bm{s})$ on $((\delta\bm{x},
\delta\bm{u}), (\delta\bm{x}, \delta\bm{u}))$ equals `P.lagrangianQuadForm x u lam s dx du`. -/
theorem snd_fderiv_lagrangian_eq_lagrangianQuadForm (P : OptimalControlProblem n m l N)
    (hP : P.IsC2) (x₀ : Fin n → ℝ) (x : Fin (N + 1) → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (lam : Fin (N + 1) → Fin n → ℝ) (s : Fin N → Fin l → ℝ)
    (dx : Fin (N + 1) → Fin n → ℝ) (du : Fin N → Fin m → ℝ) :
    fderiv ℝ (fderiv ℝ (fun p : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ) ↦
        P.lagrangian x₀ p.1 p.2 lam s)) (x, u) (dx, du) (dx, du) =
      P.lagrangianQuadForm x u lam s dx du := by
  let X := Fin (N + 1) → Fin n → ℝ
  let U := Fin N → Fin m → ℝ
  let Φ : X × U → ℝ := fun p ↦ P.lagrangian x₀ p.1 p.2 lam s
  have hΦ2 : ContDiff ℝ 2 Φ := P.contDiff_two_lagrangian_xu hP x₀ lam s
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ Φ) (x, u) :=
    ((contDiff_succ_iff_fderiv.1 hΦ2).2.2).differentiable one_ne_zero (x, u)
  have hcomp_eval : HasFDerivAt (fun p : X × U ↦ fderiv ℝ Φ p (dx, du))
      ((ContinuousLinearMap.apply ℝ ℝ (dx, du)).comp (fderiv ℝ (fderiv ℝ Φ) (x, u))) (x, u) :=
    (ContinuousLinearMap.apply ℝ ℝ (dx, du)).hasFDerivAt.comp (x, u) hdiff_fd.hasFDerivAt
  have hfun_eq : (fun p : X × U ↦ fderiv ℝ Φ p (dx, du)) = fun p : X × U ↦
      (∑ t : Fin N, P.gradLagrangianX p.1 p.2 lam s t ⬝ᵥ dx t.castSucc) +
        P.gradLagrangianXN p.1 lam ⬝ᵥ dx (Fin.last N) +
        ∑ t : Fin N, P.gradLagrangianU p.1 p.2 lam s t ⬝ᵥ du t :=
    funext fun p ↦ P.fderiv_lagrangian_xu_eq hP x₀ p.1 p.2 lam s dx du
  let px (t : Fin (N + 1)) : (X × U) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) t).comp (ContinuousLinearMap.fst ℝ X U)
  let pu (t : Fin N) : (X × U) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) t).comp (ContinuousLinearMap.snd ℝ X U)
  have hq1 := (hP.2.2.1.of_le one_le_two).differentiable one_ne_zero
  have hc1 := (hP.2.1.of_le one_le_two).differentiable one_ne_zero
  have hgx_fd : ∀ t : Fin N, HasFDerivAt
      (fun p : X × U ↦ P.gradLagrangianX p.1 p.2 lam s t)
      ((fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX P.q q.1 q.2)
          (x t.castSucc, u t)).comp ((px t.castSucc).prod (pu t)) +
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun d : (Fin n → ℝ) × (Fin m → ℝ) ↦
              tensorContract (s t) (tensorXX P.c (x t.castSucc) (u t)) *ᵥ d.1 +
                tensorContract (s t) (tensorXU P.c (x t.castSucc) (u t)) *ᵥ d.2
             map_add' := fun a b ↦ by
               simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]; abel
             map_smul' := fun (c : ℝ) a ↦ by
               simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_add,
                 RingHom.id_apply] } :
            ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ))).comp
          ((px t.castSucc).prod (pu t)) +
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun d : (Fin n → ℝ) × (Fin m → ℝ) ↦
              tensorContract (lam t.succ) (tensorXX P.f (x t.castSucc) (u t)) *ᵥ d.1 +
                tensorContract (lam t.succ) (tensorXU P.f (x t.castSucc) (u t)) *ᵥ d.2
             map_add' := fun a b ↦ by
               simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]; abel
             map_smul' := fun (c : ℝ) a ↦ by
               simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_add,
                 RingHom.id_apply] } :
            ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ))).comp
          ((px t.castSucc).prod (pu t)))
      (x, u) := fun t ↦ by
    have heq : (fun p : X × U ↦ P.gradLagrangianX p.1 p.2 lam s t) = fun p ↦
        (partialGradX P.q (p.1 t.castSucc) (p.2 t) +
          (jacobianX P.c (p.1 t.castSucc) (p.2 t))ᵀ *ᵥ s t +
          (jacobianX P.f (p.1 t.castSucc) (p.2 t))ᵀ *ᵥ lam t.succ) - lam t.castSucc :=
      funext fun p ↦ by rw [gradLagrangianX_def, P.stageLagrangianX_eq (s t) (hq1 _) (hc1 _)]
    rw [heq]
    have hq_d : DifferentiableAt ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX P.q q.1 q.2)
        (x t.castSucc, u t) := by
      rw [differentiableAt_pi]
      intro i
      have hd := ((contDiff_succ_iff_fderiv.1 hP.2.2.1).2.2).differentiable one_ne_zero
        (x t.castSucc, u t)
      have : (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradX P.q q.1 q.2 i) =
          (ContinuousLinearMap.apply ℝ ℝ ((Pi.single i (1 : ℝ)), (0 : Fin m → ℝ))) ∘
            fderiv ℝ (Function.uncurry P.q) := by ext q; rfl
      rw [this]
      exact ((ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp _ hd.hasFDerivAt).differentiableAt
    have hq_c := hq_d.hasFDerivAt.comp (x, u) ((px t.castSucc).prod (pu t)).hasFDerivAt
    have hc_c := (fderiv_jacobianX_transpose_mulVec_eq hP.2.1 (s t) (x t.castSucc) (u t)).comp
      (x, u) ((px t.castSucc).prod (pu t)).hasFDerivAt
    have hf_c := (fderiv_jacobianX_transpose_mulVec_eq hP.1 (lam t.succ) (x t.castSucc)
      (u t)).comp (x, u) ((px t.castSucc).prod (pu t)).hasFDerivAt
    exact (((hq_c.fun_add hc_c).fun_add hf_c).fun_sub
      (hasFDerivAt_const (lam t.castSucc) (x, u))).congr_fderiv (sub_zero _)
  have hgu_fd : ∀ t : Fin N, HasFDerivAt
      (fun p : X × U ↦ P.gradLagrangianU p.1 p.2 lam s t)
      ((fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU P.q q.1 q.2)
          (x t.castSucc, u t)).comp ((px t.castSucc).prod (pu t)) +
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun d : (Fin n → ℝ) × (Fin m → ℝ) ↦
              tensorContract (s t) (tensorUX P.c (x t.castSucc) (u t)) *ᵥ d.1 +
                tensorContract (s t) (tensorUU P.c (x t.castSucc) (u t)) *ᵥ d.2
             map_add' := fun a b ↦ by
               simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]; abel
             map_smul' := fun (c : ℝ) a ↦ by
               simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_add,
                 RingHom.id_apply] } :
            ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin m → ℝ))).comp
          ((px t.castSucc).prod (pu t)) +
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun d : (Fin n → ℝ) × (Fin m → ℝ) ↦
              tensorContract (lam t.succ) (tensorUX P.f (x t.castSucc) (u t)) *ᵥ d.1 +
                tensorContract (lam t.succ) (tensorUU P.f (x t.castSucc) (u t)) *ᵥ d.2
             map_add' := fun a b ↦ by
               simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]; abel
             map_smul' := fun (c : ℝ) a ↦ by
               simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_add,
                 RingHom.id_apply] } :
            ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin m → ℝ))).comp
          ((px t.castSucc).prod (pu t)))
      (x, u) := fun t ↦ by
    have heq : (fun p : X × U ↦ P.gradLagrangianU p.1 p.2 lam s t) = fun p ↦
        partialGradU P.q (p.1 t.castSucc) (p.2 t) +
          (jacobianU P.c (p.1 t.castSucc) (p.2 t))ᵀ *ᵥ s t +
          (jacobianU P.f (p.1 t.castSucc) (p.2 t))ᵀ *ᵥ lam t.succ :=
      funext fun p ↦ by rw [gradLagrangianU_def, P.stageLagrangianU_eq (s t) (hq1 _) (hc1 _)]
    rw [heq]
    have hq_d : DifferentiableAt ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU P.q q.1 q.2)
        (x t.castSucc, u t) := by
      rw [differentiableAt_pi]
      intro j
      have hd := ((contDiff_succ_iff_fderiv.1 hP.2.2.1).2.2).differentiable one_ne_zero
        (x t.castSucc, u t)
      have : (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ partialGradU P.q q.1 q.2 j) =
          (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (Pi.single j (1 : ℝ)))) ∘
            fderiv ℝ (Function.uncurry P.q) := by ext q; rfl
      rw [this]
      exact ((ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp _ hd.hasFDerivAt).differentiableAt
    have hq_c := hq_d.hasFDerivAt.comp (x, u) ((px t.castSucc).prod (pu t)).hasFDerivAt
    have hc_c := (fderiv_jacobianU_transpose_mulVec_eq hP.2.1 (s t) (x t.castSucc) (u t)).comp
      (x, u) ((px t.castSucc).prod (pu t)).hasFDerivAt
    have hf_c := (fderiv_jacobianU_transpose_mulVec_eq hP.1 (lam t.succ) (x t.castSucc)
      (u t)).comp (x, u) ((px t.castSucc).prod (pu t)).hasFDerivAt
    exact (hq_c.fun_add hc_c).fun_add hf_c
  have hgp_d : DifferentiableAt ℝ (gradVec P.p) (x (Fin.last N)) := by
    rw [differentiableAt_pi]
    intro i
    have hd := ((contDiff_succ_iff_fderiv.1 hP.2.2.2).2.2).differentiable one_ne_zero
      (x (Fin.last N))
    have : (fun y : Fin n → ℝ ↦ gradVec P.p y i) =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ P.p := by ext y; rfl
    rw [this]
    exact ((ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp _ hd.hasFDerivAt).differentiableAt
  have hgxN_fd : HasFDerivAt (fun p : X × U ↦ P.gradLagrangianXN p.1 lam)
      ((fderiv ℝ (gradVec P.p) (x (Fin.last N))).comp (px (Fin.last N))) (x, u) := by
    have heq : (fun p : X × U ↦ P.gradLagrangianXN p.1 lam) =
        fun p ↦ gradVec P.p (p.1 (Fin.last N)) - lam (Fin.last N) := funext fun _ ↦ rfl
    rw [heq]
    have hgp_c := hgp_d.hasFDerivAt.comp (x, u) (px (Fin.last N)).hasFDerivAt
    exact (hgp_c.fun_sub (hasFDerivAt_const (lam (Fin.last N)) (x, u))).congr_fderiv (sub_zero _)
  have htotal_x : HasFDerivAt
      (fun p : X × U ↦ ∑ t : Fin N, P.gradLagrangianX p.1 p.2 lam s t ⬝ᵥ dx t.castSucc)
      (∑ t : Fin N, _) (x, u) :=
    HasFDerivAt.fun_sum fun t _ ↦ hasFDerivAt_dot_fixed (dx t.castSucc) (hgx_fd t)
  have htotal_u : HasFDerivAt
      (fun p : X × U ↦ ∑ t : Fin N, P.gradLagrangianU p.1 p.2 lam s t ⬝ᵥ du t)
      (∑ t : Fin N, _) (x, u) :=
    HasFDerivAt.fun_sum fun t _ ↦ hasFDerivAt_dot_fixed (du t) (hgu_fd t)
  have htotal := (htotal_x.fun_add (hasFDerivAt_dot_fixed (dx (Fin.last N)) hgxN_fd)).fun_add
    htotal_u
  rw [← hfun_eq] at htotal
  have huniq := hcomp_eval.unique htotal
  have heval := congrArg (fun L : (X × U) →L[ℝ] ℝ ↦ L (dx, du)) huniq
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at heval
  rw [heval]
  simp only [add_apply, sum_apply, ContinuousLinearMap.coe_mk',
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', px, pu,
    fderiv_partialGradX_eq_partialHess hP.2.2.1,
    fderiv_partialGradU_eq_partialHess hP.2.2.1, fderiv_gradVec_eq_hessianMat_mulVec hP.2.2.2]
  rw [lagrangianQuadForm_def]
  have hterm : ∀ t : Fin N,
      ((partialHessXX P.q (x t.castSucc) (u t) *ᵥ dx t.castSucc +
          partialHessXU P.q (x t.castSucc) (u t) *ᵥ du t) +
        (tensorContract (s t) (tensorXX P.c (x t.castSucc) (u t)) *ᵥ dx t.castSucc +
          tensorContract (s t) (tensorXU P.c (x t.castSucc) (u t)) *ᵥ du t) +
        (tensorContract (lam t.succ) (tensorXX P.f (x t.castSucc) (u t)) *ᵥ dx t.castSucc +
          tensorContract (lam t.succ) (tensorXU P.f (x t.castSucc) (u t)) *ᵥ du t)) ⬝ᵥ
          dx t.castSucc +
      ((partialHessUX P.q (x t.castSucc) (u t) *ᵥ dx t.castSucc +
          partialHessUU P.q (x t.castSucc) (u t) *ᵥ du t) +
        (tensorContract (s t) (tensorUX P.c (x t.castSucc) (u t)) *ᵥ dx t.castSucc +
          tensorContract (s t) (tensorUU P.c (x t.castSucc) (u t)) *ᵥ du t) +
        (tensorContract (lam t.succ) (tensorUX P.f (x t.castSucc) (u t)) *ᵥ dx t.castSucc +
          tensorContract (lam t.succ) (tensorUU P.f (x t.castSucc) (u t)) *ᵥ du t)) ⬝ᵥ du t =
      dx t.castSucc ⬝ᵥ
        ((P.stageLagrangianXX (x t.castSucc) (u t) (s t) +
            tensorContract (lam t.succ) (tensorXX P.f (x t.castSucc) (u t))) *ᵥ dx t.castSucc) +
      2 * (dx t.castSucc ⬝ᵥ
        ((P.stageLagrangianXU (x t.castSucc) (u t) (s t) +
            tensorContract (lam t.succ) (tensorXU P.f (x t.castSucc) (u t))) *ᵥ du t)) +
      du t ⬝ᵥ
        ((P.stageLagrangianUU (x t.castSucc) (u t) (s t) +
            tensorContract (lam t.succ) (tensorUU P.f (x t.castSucc) (u t))) *ᵥ du t) := by
    intro t
    rw [P.stageLagrangianXX_eq hP, P.stageLagrangianXU_eq hP, P.stageLagrangianUU_eq hP]
    have hcross : ∀ (M : Matrix (Fin n) (Fin m) ℝ),
        (Mᵀ *ᵥ dx t.castSucc) ⬝ᵥ du t = dx t.castSucc ⬝ᵥ (M *ᵥ du t) := fun M ↦ by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_mulVec]
    have h1 := hcross (partialHessXU P.q (x t.castSucc) (u t))
    have h2 := hcross (tensorContract (s t) (tensorXU P.c (x t.castSucc) (u t)))
    have h3 := hcross (tensorContract (lam t.succ) (tensorXU P.f (x t.castSucc) (u t)))
    rw [← partialHessUX_def] at h1
    rw [tensorContract_transpose, ← tensorUX_def] at h2 h3
    simp only [Matrix.add_mulVec, add_dotProduct, dotProduct_add]
    rw [h1, h2, h3, dotProduct_comm _ (dx t.castSucc), dotProduct_comm _ (dx t.castSucc),
      dotProduct_comm _ (dx t.castSucc), dotProduct_comm _ (dx t.castSucc),
      dotProduct_comm _ (dx t.castSucc), dotProduct_comm _ (dx t.castSucc),
      dotProduct_comm _ (du t), dotProduct_comm _ (du t), dotProduct_comm _ (du t)]
    ring
  rw [add_right_comm, ← Finset.sum_add_distrib]
  simp_rw [hterm]
  rw [dotProduct_comm _ (dx (Fin.last N))]

/-! ### 3. Stage $Q$-Function Derivatives (`\eqref{dQ}`) -/

private lemma hasFDerivAt_feasValueQuad (x_next : Fin n → ℝ) (V : ValueModel n)
    (hV : V.2.IsSymm) (y : Fin n → ℝ) :
    HasFDerivAt (feasValueQuad x_next V)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Fin n → ℝ ↦ (V.1 + V.2 *ᵥ (y - x_next)) ⬝ᵥ v
           map_add' := fun a b ↦ by simp [dotProduct_add]
           map_smul' := fun (c : ℝ) a ↦ by simp [dotProduct_smul] } : (Fin n → ℝ) →ₗ[ℝ] ℝ)) y := by
  have heq : feasValueQuad x_next V = fun z ↦
      (∑ i : Fin n, V.1 i * (z i - x_next i)) +
        (1 / 2 : ℝ) * ∑ i : Fin n, (z i - x_next i) * ∑ j : Fin n, V.2 i j * (z j - x_next j) :=
    funext fun z ↦ by
      change V.1 ⬝ᵥ (z - x_next) + (1 / 2 : ℝ) * ((z - x_next) ⬝ᵥ (V.2 *ᵥ (z - x_next))) = _
      simp [dotProduct, Matrix.mulVec]
  rw [heq]
  have hlin : HasFDerivAt (fun z : Fin n → ℝ ↦ ∑ i : Fin n, V.1 i * (z i - x_next i))
      (∑ i : Fin n, V.1 i • (ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      have hi : HasFDerivAt (fun z : Fin n → ℝ ↦ z i - x_next i)
          (ContinuousLinearMap.proj (R := ℝ) i) y := by
        simpa [sub_zero] using ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := y)).fun_sub
          (hasFDerivAt_const (x_next i) y)
      exact hi.const_mul (V.1 i)
  have hquad : HasFDerivAt
      (fun z : Fin n → ℝ ↦
        ∑ i : Fin n, (z i - x_next i) * ∑ j : Fin n, V.2 i j * (z j - x_next j))
      (∑ i : Fin n,
        ((y i - x_next i) • (∑ j : Fin n, V.2 i j • ContinuousLinearMap.proj (R := ℝ) j) +
          (∑ j : Fin n, V.2 i j * (y j - x_next j)) • ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      have ha : HasFDerivAt (fun z : Fin n → ℝ ↦ z i - x_next i)
          (ContinuousLinearMap.proj (R := ℝ) i) y := by
        simpa [sub_zero] using ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := y)).fun_sub
          (hasFDerivAt_const (x_next i) y)
      have hb : HasFDerivAt (fun z : Fin n → ℝ ↦ ∑ j : Fin n, V.2 i j * (z j - x_next j))
          (∑ j : Fin n, V.2 i j • ContinuousLinearMap.proj (R := ℝ) j) y :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          have hj : HasFDerivAt (fun z : Fin n → ℝ ↦ z j - x_next j)
              (ContinuousLinearMap.proj (R := ℝ) j) y := by
            simpa [sub_zero] using
              ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt (x := y)).fun_sub
                (hasFDerivAt_const (x_next j) y)
          exact hj.const_mul (V.2 i j)
      exact ha.fun_mul hb
  refine (hlin.fun_add (hquad.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
    Pi.add_apply, Pi.sub_apply, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, add_mul,
    Finset.sum_add_distrib]
  have hsym : (∑ i : Fin n, ∑ j : Fin n, (y i - x_next i) * (V.2 i j * v j)) =
      ∑ i : Fin n, ∑ j : Fin n, V.2 i j * (y j - x_next j) * v i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : V.2 i j = V.2 j i := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hV.eq j) i
    rw [hij]; ring
  rw [hsym]; ring

private lemma fderiv_feasQFun_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (x_next : Fin n → ℝ) (V : ValueModel n) (hV : V.2.IsSymm) (s : Fin l → ℝ)
    (p : (Fin n → ℝ) × (Fin m → ℝ)) (d : (Fin n → ℝ) × (Fin m → ℝ)) :
    fderiv ℝ (Function.uncurry fun x' u' ↦ P.feasQFun x_next V x' u' s) p d =
      fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) p d +
        (V.1 + V.2 *ᵥ (P.f p.1 p.2 - x_next)) ⬝ᵥ (fderiv ℝ (Function.uncurry P.f) p d) := by
  rcases p with ⟨x, u⟩
  have h1 := (P.hasFDerivAt_stageLagrangian_at hP x u s).hasFDerivAt
  have hf := ((hP.1.of_le one_le_two).differentiable one_ne_zero (x, u)).hasFDerivAt
  have h2 := (hasFDerivAt_feasValueQuad x_next V hV (P.f x u)).comp (x, u) hf
  have hsum := h1.fun_add h2
  rw [show (Function.uncurry fun x' u' ↦ P.feasQFun x_next V x' u' s) =
      fun q ↦ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) q +
        (feasValueQuad x_next V ∘ Function.uncurry P.f) q from rfl, hsum.fderiv]
  rfl

/-- **Stage $Q$-function state gradient (`\eqref{dQ}`)**: at $(x, u)$ with $x_{\mathrm{next}} =
f(x, u)$ and symmetric $V_{xx}'$, $\nabla_x Q^t(x, u, s) = Q_x^t = \ell_x + f_x^T V_x'$. -/
theorem partialGradX_feasQFun_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (V : ValueModel n) (hV : V.2.IsSymm) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    partialGradX (fun x' u' ↦ P.feasQFun (P.f x u) V x' u' s) x u =
      (P.stageQModel x u s V.1 V.2).Qx := by
  ext i
  rw [partialGradX_apply, P.fderiv_feasQFun_eq hP (P.f x u) V hV s (x, u) (Pi.single i 1, 0),
    sub_self, Matrix.mulVec_zero, add_zero, stageQModel_Qx]
  simp [stageLagrangianX_def, partialGradX_apply, mulVec, dotProduct, jacobianX_apply, mul_comm]

/-- **Stage $Q$-function control gradient (`\eqref{dQ}`)**: at $(x, u)$ with $x_{\mathrm{next}} =
f(x, u)$ and symmetric $V_{xx}'$, $\nabla_u Q^t(x, u, s) = Q_u^t = \ell_u + f_u^T V_x'$. -/
theorem partialGradU_feasQFun_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (V : ValueModel n) (hV : V.2.IsSymm) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    partialGradU (fun x' u' ↦ P.feasQFun (P.f x u) V x' u' s) x u =
      (P.stageQModel x u s V.1 V.2).Qu := by
  ext j
  rw [partialGradU_apply, P.fderiv_feasQFun_eq hP (P.f x u) V hV s (x, u) (0, Pi.single j 1),
    sub_self, Matrix.mulVec_zero, add_zero, stageQModel_Qu]
  simp [stageLagrangianU_def, partialGradU_apply, mulVec, dotProduct, jacobianU_apply, mul_comm]

private lemma contDiff_two_feasQFun (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (x_next : Fin n → ℝ) (V : ValueModel n) (s : Fin l → ℝ) :
    ContDiff ℝ 2 (Function.uncurry fun x' u' ↦ P.feasQFun x_next V x' u' s) := by
  have hstage : ContDiff ℝ 2 (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) := by
    have heq : (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) =
        fun p ↦ Function.uncurry P.q p + ∑ a : Fin l, s a * Function.uncurry P.c p a := by
      ext p; simp [Function.uncurry, stageLagrangian_def, dotProduct]
    rw [heq]
    exact hP.2.2.1.add (ContDiff.sum fun a _ ↦ contDiff_const.mul (contDiff_component hP.2.1 a))
  have hval : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
      feasValueQuad x_next V (Function.uncurry P.f p)) := by
    have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        feasValueQuad x_next V (Function.uncurry P.f p)) = fun p ↦
        (∑ i : Fin n, V.1 i * (Function.uncurry P.f p i - x_next i)) +
          (1 / 2 : ℝ) * ∑ i : Fin n, (Function.uncurry P.f p i - x_next i) *
            ∑ j : Fin n, V.2 i j * (Function.uncurry P.f p j - x_next j) :=
      funext fun p ↦ by
        change V.1 ⬝ᵥ (Function.uncurry P.f p - x_next) +
            (1 / 2 : ℝ) * ((Function.uncurry P.f p - x_next) ⬝ᵥ
              (V.2 *ᵥ (Function.uncurry P.f p - x_next))) = _
        simp [dotProduct, Matrix.mulVec]
    rw [heq]
    have hcomp : ∀ i : Fin n,
        ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Function.uncurry P.f p i - x_next i) :=
      fun i ↦ (contDiff_component hP.1 i).sub contDiff_const
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul (hcomp i)).add
      (contDiff_const.mul (ContDiff.sum fun i _ ↦ (hcomp i).mul
        (ContDiff.sum fun j _ ↦ contDiff_const.mul (hcomp j))))
  exact hstage.add hval

private lemma snd_fderiv_feasQFun_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (V : ValueModel n) (hV : V.2.IsSymm) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ)
    (d₁ d₂ : (Fin n → ℝ) × (Fin m → ℝ)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.feasQFun (P.f x u) V x' u' s))
        (x, u) d₁ d₂ =
      fderiv ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s)) (x, u) d₁ d₂ +
        (∑ a : Fin n, V.1 a *
          fderiv ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.f x' u' a)) (x, u) d₁ d₂) +
        (V.2 *ᵥ fderiv ℝ (Function.uncurry P.f) (x, u) d₁) ⬝ᵥ
          (fderiv ℝ (Function.uncurry P.f) (x, u) d₂) := by
  let Q := Function.uncurry fun x' u' ↦ P.feasQFun (P.f x u) V x' u' s
  have hQ2 : ContDiff ℝ 2 Q := P.contDiff_two_feasQFun hP (P.f x u) V s
  have hdiffQ : DifferentiableAt ℝ (fderiv ℝ Q) (x, u) :=
    ((contDiff_succ_iff_fderiv.1 hQ2).2.2).differentiable one_ne_zero (x, u)
  have hLHS : HasFDerivAt (fun p ↦ fderiv ℝ Q p d₂)
      ((ContinuousLinearMap.apply ℝ ℝ d₂).comp (fderiv ℝ (fderiv ℝ Q) (x, u))) (x, u) :=
    (ContinuousLinearMap.apply ℝ ℝ d₂).hasFDerivAt.comp (x, u) hdiffQ.hasFDerivAt
  have hfun_eq : (fun p ↦ fderiv ℝ Q p d₂) = fun p ↦
      fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) p d₂ +
        (∑ a : Fin n, V.1 a * fderiv ℝ (Function.uncurry fun x' u' ↦ P.f x' u' a) p d₂) +
        ∑ a : Fin n, (V.2 *ᵥ (P.f p.1 p.2 - P.f x u)) a *
          (fderiv ℝ (Function.uncurry P.f) p d₂ a) := by
    ext p
    rw [P.fderiv_feasQFun_eq hP (P.f x u) V hV s p d₂, add_dotProduct]
    have hproj : ∀ a : Fin n, fderiv ℝ (Function.uncurry fun x' u' ↦ P.f x' u' a) p d₂ =
        fderiv ℝ (Function.uncurry P.f) p d₂ a := fun a ↦ by
      have hf1 := ((hP.1.of_le one_le_two).differentiable one_ne_zero p).hasFDerivAt
      have hca : (Function.uncurry fun x' u' ↦ P.f x' u' a) =
          (ContinuousLinearMap.proj (R := ℝ) a) ∘ Function.uncurry P.f := by ext q; rfl
      rw [hca, ((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt.comp p hf1).fderiv]
      rfl
    simp only [dotProduct, hproj, add_assoc]
  have hstage2 : ContDiff ℝ 2 (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) := by
    have heq : (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) =
        fun p ↦ Function.uncurry P.q p + ∑ a : Fin l, s a * Function.uncurry P.c p a := by
      ext p; simp [Function.uncurry, stageLagrangian_def, dotProduct]
    rw [heq]
    exact hP.2.2.1.add (ContDiff.sum fun a _ ↦ contDiff_const.mul (contDiff_component hP.2.1 a))
  have h1 : HasFDerivAt
      (fun p ↦ fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s) p d₂)
      ((ContinuousLinearMap.apply ℝ ℝ d₂).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.stageLagrangian x' u' s)) (x, u)))
      (x, u) :=
    (ContinuousLinearMap.apply ℝ ℝ d₂).hasFDerivAt.comp (x, u)
      (((contDiff_succ_iff_fderiv.1 hstage2).2.2).differentiable one_ne_zero (x, u)).hasFDerivAt
  have h2 : HasFDerivAt
      (fun p ↦ ∑ a : Fin n, V.1 a * fderiv ℝ (Function.uncurry fun x' u' ↦ P.f x' u' a) p d₂)
      (∑ a : Fin n, V.1 a • ((ContinuousLinearMap.apply ℝ ℝ d₂).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry fun x' u' ↦ P.f x' u' a)) (x, u)))) (x, u) :=
    HasFDerivAt.fun_sum fun a _ ↦
      ((ContinuousLinearMap.apply ℝ ℝ d₂).hasFDerivAt.comp (x, u)
        (((contDiff_succ_iff_fderiv.1 (contDiff_component hP.1 a)).2.2).differentiable
          one_ne_zero (x, u)).hasFDerivAt).const_mul (V.1 a)
  have h3 : HasFDerivAt
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        ∑ a : Fin n, (V.2 *ᵥ (P.f p.1 p.2 - P.f x u)) a *
          (fderiv ℝ (Function.uncurry P.f) p d₂ a))
      (∑ a : Fin n,
        (fderiv ℝ (Function.uncurry P.f) (x, u) d₂ a) •
          ((ContinuousLinearMap.proj (R := ℝ) a).comp
            ((Matrix.mulVecLin V.2).toContinuousLinearMap.comp
              (fderiv ℝ (Function.uncurry P.f) (x, u))))) (x, u) := by
    have hf1 : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.f p.1 p.2)
        (fderiv ℝ (Function.uncurry P.f) (x, u)) (x, u) :=
      ((hP.1.of_le one_le_two).differentiable one_ne_zero (x, u)).hasFDerivAt
    have hfd2 := ((contDiff_succ_iff_fderiv.1 hP.1).2.2).differentiable one_ne_zero (x, u)
    refine HasFDerivAt.fun_sum fun a _ ↦ ?_
    have hleft : HasFDerivAt
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (V.2 *ᵥ (P.f p.1 p.2 - P.f x u)) a)
        ((ContinuousLinearMap.proj (R := ℝ) a).comp
          ((Matrix.mulVecLin V.2).toContinuousLinearMap.comp
            (fderiv ℝ (Function.uncurry P.f) (x, u)))) (x, u) := by
      have hsub : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.f p.1 p.2 - P.f x u)
          (fderiv ℝ (Function.uncurry P.f) (x, u)) (x, u) :=
        (hf1.fun_sub (hasFDerivAt_const (P.f x u) (x, u))).congr_fderiv (sub_zero _)
      have hmv : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ V.2 *ᵥ (P.f p.1 p.2 - P.f x u))
          ((Matrix.mulVecLin V.2).toContinuousLinearMap.comp
            (fderiv ℝ (Function.uncurry P.f) (x, u))) (x, u) :=
        (Matrix.mulVecLin V.2).toContinuousLinearMap.hasFDerivAt.comp (x, u) hsub
      exact (ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt.comp (x, u) hmv
    have hright : DifferentiableAt ℝ
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ fderiv ℝ (Function.uncurry P.f) p d₂ a) (x, u) := by
      have hcomp := (ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt.comp (x, u)
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) d₂).hasFDerivAt.comp (x, u) hfd2.hasFDerivAt)
      exact hcomp.differentiableAt
    refine (hleft.fun_mul hright.hasFDerivAt).congr_fderiv ?_
    simp [sub_self, Matrix.mulVec_zero]
  have hRHS := (h1.fun_add h2).fun_add h3
  rw [← hfun_eq] at hRHS
  have huniq := congrArg (fun L : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ ↦ L d₁) (hLHS.unique hRHS)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, smul_eq_mul] at huniq
  rw [huniq]
  congr 1
  simp only [dotProduct, mul_comm]

/-- **Stage $Q$-function state-state Hessian (`\eqref{dQ}`)**: at $(x, u)$ with
$x_{\mathrm{next}} = f(x, u)$ and symmetric $V_{xx}'$,
$\nabla_{xx}^2 Q^t(x, u, s) = Q_{xx}^t = \ell_{xx} + f_x^T V_{xx}' f_x + V_x' \cdot f_{xx}$. -/
theorem partialHessXX_feasQFun_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (V : ValueModel n) (hV : V.2.IsSymm) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    partialHessXX (fun x' u' ↦ P.feasQFun (P.f x u) V x' u' s) x u =
      (P.stageQModel x u s V.1 V.2).Qxx := by
  ext i k
  rw [partialHessXX_apply,
    P.snd_fderiv_feasQFun_eq hP V hV x u s (Pi.single i 1, 0) (Pi.single k 1, 0),
    stageQModel_Qxx]
  have hquad : (V.2 *ᵥ fderiv ℝ (Function.uncurry P.f) (x, u) (Pi.single i 1, 0)) ⬝ᵥ
      fderiv ℝ (Function.uncurry P.f) (x, u) (Pi.single k 1, 0) =
      ((jacobianX P.f x u)ᵀ * V.2 * jacobianX P.f x u) i k := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      jacobianX_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hab : V.2 a b = V.2 b a := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hV.eq b) a
    rw [hab]; ring
  rw [hquad]
  simp only [Matrix.add_apply, stageLagrangianXX_def, partialHessXX_apply, tensorContract_apply,
    tensorXX_apply]
  ring

/-- **Stage $Q$-function state-control Hessian (`\eqref{dQ}`)**: at $(x, u)$ with
$x_{\mathrm{next}} = f(x, u)$ and symmetric $V_{xx}'$,
$\nabla_{xu}^2 Q^t(x, u, s) = Q_{xu}^t = \ell_{xu} + f_x^T V_{xx}' f_u + V_x' \cdot f_{xu}$. -/
theorem partialHessXU_feasQFun_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (V : ValueModel n) (hV : V.2.IsSymm) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    partialHessXU (fun x' u' ↦ P.feasQFun (P.f x u) V x' u' s) x u =
      (P.stageQModel x u s V.1 V.2).Qxu := by
  ext i j
  rw [partialHessXU_apply,
    P.snd_fderiv_feasQFun_eq hP V hV x u s (Pi.single i 1, 0) (0, Pi.single j 1),
    stageQModel_Qxu]
  have hquad : (V.2 *ᵥ fderiv ℝ (Function.uncurry P.f) (x, u) (Pi.single i 1, 0)) ⬝ᵥ
      fderiv ℝ (Function.uncurry P.f) (x, u) (0, Pi.single j 1) =
      ((jacobianX P.f x u)ᵀ * V.2 * jacobianU P.f x u) i j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      jacobianX_apply, jacobianU_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hab : V.2 a b = V.2 b a := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hV.eq b) a
    rw [hab]; ring
  rw [hquad]
  simp only [Matrix.add_apply, stageLagrangianXU_def, partialHessXU_apply, tensorContract_apply,
    tensorXU_apply]
  ring

/-- **Stage $Q$-function control-control Hessian (`\eqref{dQ}`)**: at $(x, u)$ with
$x_{\mathrm{next}} = f(x, u)$ and symmetric $V_{xx}'$,
$\nabla_{uu}^2 Q^t(x, u, s) = Q_{uu}^t = \ell_{uu} + f_u^T V_{xx}' f_u + V_x' \cdot f_{uu}$. -/
theorem partialHessUU_feasQFun_eq (P : OptimalControlProblem n m l N) (hP : P.IsC2)
    (V : ValueModel n) (hV : V.2.IsSymm) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) :
    partialHessUU (fun x' u' ↦ P.feasQFun (P.f x u) V x' u' s) x u =
      (P.stageQModel x u s V.1 V.2).Quu := by
  ext j l'
  rw [partialHessUU_apply,
    P.snd_fderiv_feasQFun_eq hP V hV x u s (0, Pi.single j 1) (0, Pi.single l' 1),
    stageQModel_Quu]
  have hquad : (V.2 *ᵥ fderiv ℝ (Function.uncurry P.f) (x, u) (0, Pi.single j 1)) ⬝ᵥ
      fderiv ℝ (Function.uncurry P.f) (x, u) (0, Pi.single l' 1) =
      ((jacobianU P.f x u)ᵀ * V.2 * jacobianU P.f x u) j l' := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      jacobianU_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hab : V.2 a b = V.2 b a := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hV.eq b) a
    rw [hab]; ring
  rw [hquad]
  simp only [Matrix.add_apply, stageLagrangianUU_def, partialHessUU_apply, tensorContract_apply,
    tensorUU_apply]
  ring

end OptimalControlProblem

end Papers.arxiv_2004_12710
