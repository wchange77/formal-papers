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

public import Papers.arxiv_2004_12710.Calculus

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Instances.Matrix

/-!
# Feasible-Interior-Point Differential Dynamic Programming

Sections 3.A–3.B (`ms.tex`, lines 251–447): feasibility, backward pass
(`\eqref{dQ}`–`\eqref{updateV}`), Schur elimination
(`\ref{rem:alternative}`), Assumption 2, forward pass (`\eqref{newiter}`),
Lemma 1, and Theorem 1. Errata: none in Sections 3.A–3.B.
-/

@[expose] public section

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff

namespace Papers.arxiv_2004_12710
namespace OptimalControlProblem
variable {n m l N : ℕ}

/-! ### 1. Primal-Dual Feasibility -/

/-- Definition 1: $w = (\bm{x}, \bm{u}, \bm{s})$ is *primal-dual feasible*
if $c(x_t, u_t) \le 0$, $s_t \ge 0$, and $x_{t+1} = f(x_t, u_t)$ for all $t$. -/
def IsPrimalDualFeasible (P : OptimalControlProblem n m l N) (w : FeasTuple n m l N) : Prop :=
  (∀ t : Fin N, P.c (w.x t.castSucc) (w.u t) ≤ 0) ∧
    (∀ t : Fin N, 0 ≤ w.s t) ∧ P.IsDynamicallyFeasible w.x w.u
theorem isPrimalDualFeasible_def (P : OptimalControlProblem n m l N) (w : FeasTuple n m l N) :
    P.IsPrimalDualFeasible w = ((∀ t : Fin N, P.c (w.x t.castSucc) (w.u t) ≤ 0) ∧
      (∀ t : Fin N, 0 ≤ w.s t) ∧ P.IsDynamicallyFeasible w.x w.u) := rfl
@[simp, grind =] theorem isPrimalDualFeasible_iff (P : OptimalControlProblem n m l N) (w) :
    P.IsPrimalDualFeasible w ↔ ((∀ t : Fin N, P.c (w.x t.castSucc) (w.u t) ≤ 0) ∧
      (∀ t : Fin N, 0 ≤ w.s t) ∧ P.IsDynamicallyFeasible w.x w.u) := Iff.rfl

/-- Definition 1 (, strict): $w = (\bm{x}, \bm{u}, \bm{s})$ is *strictly
primal-dual feasible* if $c(x_t, u_t) < 0$, $s_t > 0$, and $x_{t+1} = f(x_t, u_t)$ for all $t$. -/
def IsStrictPrimalDualFeasible (P : OptimalControlProblem n m l N) (w : FeasTuple n m l N) : Prop :=
  (∀ t : Fin N, VecLT (P.c (w.x t.castSucc) (w.u t)) 0) ∧
    (∀ t : Fin N, VecLT 0 (w.s t)) ∧ P.IsDynamicallyFeasible w.x w.u
theorem isStrictPrimalDualFeasible_def (P : OptimalControlProblem n m l N) (w) :
    P.IsStrictPrimalDualFeasible w = ((∀ t : Fin N, VecLT (P.c (w.x t.castSucc) (w.u t)) 0) ∧
      (∀ t : Fin N, VecLT 0 (w.s t)) ∧ P.IsDynamicallyFeasible w.x w.u) := rfl
@[simp, grind =] theorem isStrictPrimalDualFeasible_iff (P : OptimalControlProblem n m l N) (w) :
    P.IsStrictPrimalDualFeasible w ↔ ((∀ t : Fin N, VecLT (P.c (w.x t.castSucc) (w.u t)) 0) ∧
      (∀ t : Fin N, VecLT 0 (w.s t)) ∧ P.IsDynamicallyFeasible w.x w.u) := Iff.rfl
/-- Strict primal-dual feasibility implies primal-dual feasibility. -/
theorem IsStrictPrimalDualFeasible.isPrimalDualFeasible {P : OptimalControlProblem n m l N}
    {w : FeasTuple n m l N} (h : P.IsStrictPrimalDualFeasible w) : P.IsPrimalDualFeasible w :=
  ⟨fun t ↦ (h.1 t).le, fun t ↦ (h.2.1 t).le, h.2.2⟩

/-! ### 2. Quadratic Models, Backward Pass, and Assumption 2 (`\eqref{dQ}`–) -/

/-- Stage $Q$-model coefficients `\eqref{dQ}` computed at $(x, u, s)$ from $(V_x', V_{xx}')$. -/
@[simps] noncomputable def stageQModel (P : OptimalControlProblem n m l N) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (s : Fin l → ℝ) (Vx' : Fin n → ℝ) (Vxx' : Matrix (Fin n) (Fin n) ℝ) :
    StageQModel n m l where
  Qs := P.c x u; Qsx := jacobianX P.c x u; Qsu := jacobianU P.c x u
  Qx := P.stageLagrangianX x u s + (jacobianX P.f x u)ᵀ *ᵥ Vx'
  Qu := P.stageLagrangianU x u s + (jacobianU P.f x u)ᵀ *ᵥ Vx'
  Qxx := P.stageLagrangianXX x u s +
    (jacobianX P.f x u)ᵀ * Vxx' * jacobianX P.f x u + tensorContract Vx' (tensorXX P.f x u)
  Quu := P.stageLagrangianUU x u s +
    (jacobianU P.f x u)ᵀ * Vxx' * jacobianU P.f x u + tensorContract Vx' (tensorUU P.f x u)
  Qxu := P.stageLagrangianXU x u s +
    (jacobianX P.f x u)ᵀ * Vxx' * jacobianU P.f x u + tensorContract Vx' (tensorXU P.f x u)

/-- Quadratic stage value model
$V^t(x) := (V_x^t)^T (x - x_t) + \frac{1}{2} (x - x_t)^T V_{xx}^t (x - x_t)$. -/
noncomputable def feasValueQuad (x_t : Fin n → ℝ) (V : ValueModel n) (x : Fin n → ℝ) : ℝ :=
  V.1 ⬝ᵥ (x - x_t) + (1 / 2 : ℝ) * ((x - x_t) ⬝ᵥ (V.2 *ᵥ (x - x_t)))
@[simp] theorem feasValueQuad_self (x_t : Fin n → ℝ) (V : ValueModel n) :
    feasValueQuad x_t V x_t = 0 := by simp [feasValueQuad]

/-- Stage $Q$-function $Q^t(x, u, s) := \ell(x, u, s) + V^{t+1}(f(x, u))$. -/
noncomputable def feasQFun (P : OptimalControlProblem n m l N) (x_next : Fin n → ℝ)
    (V_next : ValueModel n) (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) : ℝ :=
  P.stageLagrangian x u s + feasValueQuad x_next V_next (P.f x u)

/-- Second-order variation $\delta Q^t(\delta x, \delta u, \delta s)$ with $Q_{ss}^t = 0$. -/
noncomputable def feasDeltaQ (Q : StageQModel n m l) (dx : Fin n → ℝ) (du : Fin m → ℝ)
    (ds : Fin l → ℝ) : ℝ :=
  (Q.Qx ⬝ᵥ dx + Q.Qu ⬝ᵥ du + Q.Qs ⬝ᵥ ds) + (1 / 2 : ℝ) *
    (dx ⬝ᵥ (Q.Qxx *ᵥ dx) + dx ⬝ᵥ (Q.Qxu *ᵥ du) + dx ⬝ᵥ (Q.Qxs *ᵥ ds) + du ⬝ᵥ (Q.Qux *ᵥ dx) +
     du ⬝ᵥ (Q.Quu *ᵥ du) + du ⬝ᵥ (Q.Qus *ᵥ ds) + ds ⬝ᵥ (Q.Qsx *ᵥ dx) + ds ⬝ᵥ (Q.Qsu *ᵥ du))

private lemma dotProduct_mulVec_comm {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : α → ℝ) (w : β → ℝ) : v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
/-- Simplified expansion of `feasDeltaQ` combining symmetric off-diagonal cross terms. -/
theorem feasDeltaQ_eq (Q : StageQModel n m l) (dx : Fin n → ℝ) (du : Fin m → ℝ) (ds : Fin l → ℝ) :
    feasDeltaQ Q dx du ds = Q.Qx ⬝ᵥ dx + (Q.Qu + Q.Qux *ᵥ dx + Q.Qus *ᵥ ds) ⬝ᵥ du +
      (Q.Qs + Q.Qsx *ᵥ dx) ⬝ᵥ ds + (1 / 2 : ℝ) * (dx ⬝ᵥ (Q.Qxx *ᵥ dx) + du ⬝ᵥ (Q.Quu *ᵥ du)) := by
  rw [feasDeltaQ, dotProduct_mulVec_comm Q.Qxu, ← Q.Qux_def, dotProduct_mulVec_comm Q.Qxs,
    Q.Qxs_def, Matrix.transpose_transpose, dotProduct_mulVec_comm Q.Qsu, ← Q.Qus_def,
    dotProduct_comm du (Q.Qux *ᵥ dx), dotProduct_comm du (Q.Qus *ᵥ ds),
    dotProduct_comm ds (Q.Qsx *ᵥ dx)]; simp only [add_dotProduct]; ring

private noncomputable def dotCLM {d : ℕ} (a : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  { toFun := fun v ↦ a ⬝ᵥ v, map_add' := dotProduct_add a
    map_smul' := fun _ _ ↦ by simp [dotProduct_smul]
    cont := continuous_const.dotProduct continuous_id }
private lemma hasFDerivAt_dotProduct_mulVec_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : HasFDerivAt (fun y ↦ y ⬝ᵥ (M *ᵥ y)) (dotCLM (Mᵀ *ᵥ x + M *ᵥ x)) x := by
  rw [show (fun y : Fin d → ℝ ↦ y ⬝ᵥ (M *ᵥ y)) = fun y ↦ ∑ i, y i * ∑ j, M i j * y j from
    funext fun y ↦ by simp [dotProduct, Matrix.mulVec]]
  refine (HasFDerivAt.fun_sum fun i _ ↦ ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
    (x := x)).mul (HasFDerivAt.fun_sum fun j _ ↦ ((ContinuousLinearMap.proj (R := ℝ)
      j).hasFDerivAt (x := x)).const_smul (M i j))).congr_fderiv ?_
  ext h; simp only [dotCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Pi.add_apply, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ rfl; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
private lemma gradVec_of_hasFDerivAt_dotCLM {d : ℕ} {φ : (Fin d → ℝ) → ℝ} {x v : Fin d → ℝ}
    (h : HasFDerivAt φ (dotCLM v) x) : gradVec φ x = v := by
  ext i; rw [gradVec_apply, h.fderiv]; simp [dotCLM, dotProduct, Pi.single_apply]

/-- Directional gradient $\nabla_{\delta u} \delta Q^t(\delta x, \delta u, \delta s)$
when $Q_{uu}^t$ is symmetric. -/
theorem gradVec_feasDeltaQ_u (Q : StageQModel n m l) (hQuu : Q.Quu.IsSymm) (dx : Fin n → ℝ)
    (du : Fin m → ℝ) (ds : Fin l → ℝ) : gradVec (fun du' ↦ feasDeltaQ Q dx du' ds) du =
      Q.Qu + Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds := by
  let c := Q.Qx ⬝ᵥ dx + (Q.Qs + Q.Qsx *ᵥ dx) ⬝ᵥ ds + (1 / 2 : ℝ) * (dx ⬝ᵥ (Q.Qxx *ᵥ dx))
  rw [show (fun du' ↦ feasDeltaQ Q dx du' ds) = fun du' ↦ c + (Q.Qu + Q.Qux *ᵥ dx +
      Q.Qus *ᵥ ds) ⬝ᵥ du' + (1 / 2 : ℝ) * (du' ⬝ᵥ (Q.Quu *ᵥ du')) from
    funext fun du' ↦ by rw [feasDeltaQ_eq]; dsimp [c]; ring]
  refine gradVec_of_hasFDerivAt_dotCLM ((((hasFDerivAt_const c du).add ((dotCLM (Q.Qu +
    Q.Qux *ᵥ dx + Q.Qus *ᵥ ds)).hasFDerivAt (x := du))).add ((hasFDerivAt_dotProduct_mulVec_self
    Q.Quu du).const_smul (1 / 2 : ℝ))).congr_fderiv ?_)
  ext v; simp only [dotCLM, add_apply, smul_apply, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, zero_add, smul_eq_mul, hQuu.eq, add_dotProduct]; ring

/-- Stationarity equivalence for `\eqref{eq:deltau}` when $Q_{uu}^t$ is symmetric. -/
theorem feasDeltaQ_stationary_u_iff (Q : StageQModel n m l) (hQuu : Q.Quu.IsSymm) (dx du ds) :
    gradVec (fun du' ↦ feasDeltaQ Q dx du' ds) du = 0 ↔
      Q.Qu + Q.Qux *ᵥ dx + Q.Quu *ᵥ du + Q.Qus *ᵥ ds = 0 := by rw [gradVec_feasDeltaQ_u Q hQuu]

/-- Dual gradient $\nabla_s Q^t(x, u, s) = c(x, u)$ matching $Q_s^t$ in `\eqref{dQ}`. -/
theorem gradVec_feasQFun_s (P : OptimalControlProblem n m l N) (x_next V_next x u s) :
    gradVec (fun s' ↦ P.feasQFun x_next V_next x u s') s = P.c x u := by
  rw [show (fun s' ↦ P.feasQFun x_next V_next x u s') = fun s' ↦ (P.q x u +
      feasValueQuad x_next V_next (P.f x u)) + P.c x u ⬝ᵥ s' from funext fun s' ↦ by
    rw [feasQFun, stageLagrangian_def, dotProduct_comm (P.c x u) s']; ring]
  have h := (hasFDerivAt_const (P.q x u + feasValueQuad x_next V_next (P.f x u)) s).add
    ((dotCLM (P.c x u)).hasFDerivAt (x := s))
  rw [zero_add] at h; exact gradVec_of_hasFDerivAt_dotCLM h

/-- Condensed $Q$-coefficients `\eqref{hatQ}` built from $Q$, dual $s$, and residual $r$. -/
noncomputable def feasHatQOfQ (Q : StageQModel n m l) (s r : Fin l → ℝ) : FeasHatQ n m where
  hatQx := Q.Qx - (Q.Qxs * (diagMat Q.Qs)⁻¹) *ᵥ r; hatQu := Q.Qu - (Q.Qus * (diagMat Q.Qs)⁻¹) *ᵥ r
  hatQxx := Q.Qxx - Q.Qxs * (diagMat Q.Qs)⁻¹ * diagMat s * Q.Qsx
  hatQxu := Q.Qxu - Q.Qxs * (diagMat Q.Qs)⁻¹ * diagMat s * Q.Qsu
  hatQuu := Q.Quu - Q.Qus * (diagMat Q.Qs)⁻¹ * diagMat s * Q.Qsu
theorem feasHatQOfQ_def (Q : StageQModel n m l) (s r : Fin l → ℝ) : feasHatQOfQ Q s r =
    ⟨Q.Qx - (Q.Qxs * (diagMat Q.Qs)⁻¹) *ᵥ r, Q.Qu - (Q.Qus * (diagMat Q.Qs)⁻¹) *ᵥ r,
      Q.Qxx - Q.Qxs * (diagMat Q.Qs)⁻¹ * diagMat s * Q.Qsx,
      Q.Qxu - Q.Qxs * (diagMat Q.Qs)⁻¹ * diagMat s * Q.Qsu,
      Q.Quu - Q.Qus * (diagMat Q.Qs)⁻¹ * diagMat s * Q.Qsu⟩ := rfl

/-- Feasible-IPDDP KKT block matrix from `\eqref{eqnsys}`. -/
def feasSystemMatrix (Q : StageQModel n m l) (s : Fin l → ℝ) :
    Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ :=
  Matrix.fromBlocks Q.Quu Q.Qus (diagMat s * Q.Qsu) (diagMat Q.Qs)
theorem feasSystemMatrix_def (Q : StageQModel n m l) (s : Fin l → ℝ) :
    feasSystemMatrix Q s = Matrix.fromBlocks Q.Quu Q.Qus (diagMat s * Q.Qsu) (diagMat Q.Qs) := rfl

/-- Inverse operator $P_t$ from Lemma 1, i.e., `feasSystemMatrix⁻¹`. -/
noncomputable def feasInvOperator (Q : StageQModel n m l) (s : Fin l → ℝ) :
    Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ := (feasSystemMatrix Q s)⁻¹
theorem feasInvOperator_def (Q : StageQModel n m l) (s : Fin l → ℝ) :
    feasInvOperator Q s = (feasSystemMatrix Q s)⁻¹ := rfl

/-- Solve `\eqref{coefficients}` using `feasInvOperator`. -/
noncomputable def feasCoeffsOfQ (Q : StageQModel n m l) (s r : Fin l → ℝ) :
    FeasBackwardCoeffs n m l :=
  let P := feasInvOperator Q s; let solVec := -(P *ᵥ Sum.elim Q.Qu r)
  let solMat := -(P * Matrix.fromRows Q.Qux (diagMat s * Q.Qsx))
  { alpha := fun j ↦ solVec (.inl j), beta := Matrix.of fun j i ↦ solMat (.inl j) i
    eta := fun a ↦ solVec (.inr a), theta := Matrix.of fun a i ↦ solMat (.inr a) i }

/-- Backward value-function update $(V_x^t, V_{xx}^t)$ from `\eqref{updateV}`. -/
noncomputable def feasValueStep (P : OptimalControlProblem n m l N) (μ : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s : Fin l → ℝ) (Vnext : ValueModel n) : ValueModel n :=
  let Q := P.stageQModel x u s Vnext.1 Vnext.2; let r := P.compResidual μ x u s
  ((feasHatQOfQ Q s r).hatQx + (feasHatQOfQ Q s r).hatQxu *ᵥ (feasCoeffsOfQ Q s r).alpha,
    (feasHatQOfQ Q s r).hatQxx + (feasHatQOfQ Q s r).hatQxu * (feasCoeffsOfQ Q s r).beta)
theorem feasValueStep_def (P : OptimalControlProblem n m l N) (μ x u s Vnext) :
    P.feasValueStep μ x u s Vnext =
      let Q := P.stageQModel x u s Vnext.1 Vnext.2; let r := P.compResidual μ x u s
      ((feasHatQOfQ Q s r).hatQx + (feasHatQOfQ Q s r).hatQxu *ᵥ (feasCoeffsOfQ Q s r).alpha,
        (feasHatQOfQ Q s r).hatQxx + (feasHatQOfQ Q s r).hatQxu * (feasCoeffsOfQ Q s r).beta) := rfl

/-- Backward pass recursion producing $V^t(w) = (V_x^t, V_{xx}^t)$ for $0 \le t \le N$. -/
noncomputable def feasValueModel (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : FeasTuple n m l N) : Fin (N + 1) → ValueModel n :=
  finBackwardRec (gradVec P.p (w.x (Fin.last N)), hessianMat P.p (w.x (Fin.last N)))
    (fun t Vnext ↦ P.feasValueStep μ (w.x t.castSucc) (w.u t) (w.s t) Vnext)
@[simp] theorem feasValueModel_last (P : OptimalControlProblem n m l N) (μ w) :
    P.feasValueModel μ w (Fin.last N) = (gradVec P.p (w.x (Fin.last N)),
      hessianMat P.p (w.x (Fin.last N))) := finBackwardRec_last _ _
@[simp] theorem feasValueModel_castSucc (P : OptimalControlProblem n m l N) (μ w) (t : Fin N) :
    P.feasValueModel μ w t.castSucc = P.feasValueStep μ (w.x t.castSucc) (w.u t) (w.s t)
      (P.feasValueModel μ w t.succ) := finBackwardRec_castSucc _ _ t

/-- Stage $Q$-model at step $t$ along trajectory $w$ for Feasible-IPDDP. -/
noncomputable def feasQ (P : OptimalControlProblem n m l N) (μ : ℝ) (w : FeasTuple n m l N)
    (t : Fin N) : StageQModel n m l := P.stageQModel (w.x t.castSucc) (w.u t) (w.s t)
  (P.feasValueModel μ w t.succ).1 (P.feasValueModel μ w t.succ).2
theorem feasQ_def (P : OptimalControlProblem n m l N) (μ w t) : P.feasQ μ w t = P.stageQModel
    (w.x t.castSucc) (w.u t) (w.s t) (P.feasValueModel μ w t.succ).1
    (P.feasValueModel μ w t.succ).2 := rfl

/-- Condensed $\hat Q^t$ along trajectory $w$ for Feasible-IPDDP (`\eqref{hatQ}`). -/
noncomputable def feasHatQ (P : OptimalControlProblem n m l N) (μ : ℝ) (w : FeasTuple n m l N)
    (t : Fin N) : FeasHatQ n m := feasHatQOfQ (P.feasQ μ w t) (w.s t)
  (P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t))
theorem feasHatQ_def (P : OptimalControlProblem n m l N) (μ w t) : P.feasHatQ μ w t =
    feasHatQOfQ (P.feasQ μ w t) (w.s t)
      (P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t)) := rfl

/-- KKT operator $P_t(w)$ from Lemma 1. -/
noncomputable def feasOperator (P : OptimalControlProblem n m l N) (μ : ℝ) (w : FeasTuple n m l N)
    (t : Fin N) : Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ :=
  feasInvOperator (P.feasQ μ w t) (w.s t)
theorem feasOperator_def (P : OptimalControlProblem n m l N) (μ w t) :
    P.feasOperator μ w t = feasInvOperator (P.feasQ μ w t) (w.s t) := rfl

/-- Backward pass feedback gains $(\alpha_t, \beta_t, \eta_t, \theta_t)$ along trajectory $w$. -/
noncomputable def feasCoeffs (P : OptimalControlProblem n m l N) (μ : ℝ) (w : FeasTuple n m l N)
    (t : Fin N) : FeasBackwardCoeffs n m l := feasCoeffsOfQ (P.feasQ μ w t) (w.s t)
  (P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t))
theorem feasCoeffs_def (P : OptimalControlProblem n m l N) (μ w t) : P.feasCoeffs μ w t =
    feasCoeffsOfQ (P.feasQ μ w t) (w.s t)
      (P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t)) := rfl

/-- Assumption 2 ( for Feasible-IPDDP): $\hat Q_{uu}^t$ (`Matrix.PosDef`) for all
$t \in \{0, \ldots, N-1\}$. -/
def SatisfiesAssumption2Feas (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : FeasTuple n m l N) : Prop := ∀ t : Fin N, (P.feasHatQ μ w t).hatQuu.PosDef
theorem satisfiesAssumption2Feas_def (P : OptimalControlProblem n m l N) (μ w) :
    P.SatisfiesAssumption2Feas μ w = ∀ t : Fin N, (P.feasHatQ μ w t).hatQuu.PosDef := rfl
@[simp, grind =] theorem satisfiesAssumption2Feas_iff (P : OptimalControlProblem n m l N)
    (μ w) : P.SatisfiesAssumption2Feas μ w ↔ ∀ t : Fin N, (P.feasHatQ μ w t).hatQuu.PosDef :=
  Iff.rfl

/-! ### 3. Schur-Complement Elimination and Symmetry (Remark `\ref{rem:alternative}`) -/

private lemma inv_diagMat_mul_diagMat {d : ℕ} (v s : Fin d → ℝ) :
    (diagMat v)⁻¹ * diagMat s = diagMat s * (diagMat v)⁻¹ := by
  by_cases hv : ∀ i, v i ≠ 0
  · rw [inv_diagMat hv, diagMat_mul_diagMat, diagMat_mul_diagMat, hadamardProd_comm]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by
      rw [← Matrix.isUnit_iff_isUnit_det, isUnit_diagMat_iff]; exact hv),
      Matrix.zero_mul, Matrix.mul_zero]

/-- On a strictly primal-dual feasible tuple, $-C_t$ is positive definite (`Matrix.PosDef`). -/
theorem neg_diagC_posDef_of_strictFeas {P : OptimalControlProblem n m l N} {w : FeasTuple n m l N}
    (hw : P.IsStrictPrimalDualFeasible w) (t : Fin N) :
    (-diagMat (P.c (w.x t.castSucc) (w.u t))).PosDef := by
  rw [diagMat_def, Matrix.diagonal_neg, ← diagMat_def]
  exact posDef_diagMat_of_pos fun i ↦ neg_pos.2 (hw.1 t i)

/-- On a strictly primal-dual feasible tuple, $C_t = \mathrm{diag}[c(x_t, u_t)]$ is invertible. -/
theorem isUnit_diagC_of_strictFeas {P : OptimalControlProblem n m l N} {w : FeasTuple n m l N}
    (hw : P.IsStrictPrimalDualFeasible w) (t : Fin N) :
    IsUnit (diagMat (P.c (w.x t.castSucc) (w.u t))) :=
  isUnit_neg_of_posDef (neg_diagC_posDef_of_strictFeas hw t)

/-- If $C_t$ and $\hat Q_{uu}^t$ are invertible, then `feasSystemMatrix` is invertible. -/
theorem isUnit_feasSystemMatrix_of_schur {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu) :
    IsUnit (feasSystemMatrix Q s) := by
  rw [feasSystemMatrix_def]
  exact isUnit_fromBlocks_of_schur hC (by simpa only [feasHatQOfQ_def, Matrix.mul_assoc] using hH)

/-- Under strict primal-dual feasibility and Assumption 2, `feasSystemMatrix` is invertible. -/
theorem isUnit_feasSystemMatrix {P : OptimalControlProblem n m l N} {μ : ℝ} {w}
    (hw : P.IsStrictPrimalDualFeasible w) (has : P.SatisfiesAssumption2Feas μ w) (t : Fin N) :
    IsUnit (feasSystemMatrix (P.feasQ μ w t) (w.s t)) :=
  isUnit_feasSystemMatrix_of_schur (isUnit_diagC_of_strictFeas hw t) (has t).isUnit

/-- Explicit $2 \times 2$ block inverse formula for `feasInvOperator` via Schur complement. -/
theorem feasInvOperator_eq {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu) :
    feasInvOperator Q s = let Cinv := (diagMat Q.Qs)⁻¹; let S := diagMat s
      let H := feasHatQOfQ Q s r
      Matrix.fromBlocks H.hatQuu⁻¹ (-H.hatQuu⁻¹ * Q.Qus * Cinv) (-Cinv * S * Q.Qsu * H.hatQuu⁻¹)
        (Cinv + Cinv * S * Q.Qsu * H.hatQuu⁻¹ * Q.Qus * Cinv) := by
  rw [feasInvOperator_def, feasSystemMatrix_def,
    inv_fromBlocks_of_schur hC (by simpa only [feasHatQOfQ_def, Matrix.mul_assoc] using hH),
    show Q.Quu - Q.Qus * (diagMat Q.Qs)⁻¹ * (diagMat s * Q.Qsu) = (feasHatQOfQ Q s r).hatQuu from
      by simp only [feasHatQOfQ_def, Matrix.mul_assoc]]; simp only [Matrix.mul_assoc]

private lemma feasHatQOfQ_hatQux_eq (Q : StageQModel n m l) (s r : Fin l → ℝ) :
    (feasHatQOfQ Q s r).hatQux = Q.Qux - Q.Qus * (diagMat Q.Qs)⁻¹ * diagMat s * Q.Qsx := by
  rw [FeasHatQ.hatQux_def, feasHatQOfQ_def]; dsimp only
  rw [Matrix.transpose_sub, ← Q.Qux_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, ← Q.Qus_def, (isSymm_diagMat s).eq, (isSymm_inv_diagMat Q.Qs).eq,
    Q.Qxs_def, Matrix.transpose_transpose, ← Matrix.mul_assoc (diagMat s),
    ← inv_diagMat_mul_diagMat]; simp only [Matrix.mul_assoc]

/-- Condensed expression $\alpha_t = -(\hat Q_{uu}^t)^{-1} \hat Q_u^t$. -/
theorem feasCoeffsOfQ_alpha_eq {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu) :
    (feasCoeffsOfQ Q s r).alpha = -(feasHatQOfQ Q s r).hatQuu⁻¹ *ᵥ (feasHatQOfQ Q s r).hatQu := by
  rw [feasCoeffsOfQ, feasInvOperator_eq hC hH, fromBlocks_mulVec_sum_elim, feasHatQOfQ_def]
  ext j; simp only [Sum.elim_inl, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Matrix.neg_mul,
    Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]; ring

/-- Condensed expression $\beta_t = -(\hat Q_{uu}^t)^{-1} \hat Q_{ux}^t$. -/
theorem feasCoeffsOfQ_beta_eq {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu) :
    (feasCoeffsOfQ Q s r).beta = -(feasHatQOfQ Q s r).hatQuu⁻¹ * (feasHatQOfQ Q s r).hatQux := by
  rw [feasCoeffsOfQ, feasInvOperator_eq hC hH, Matrix.fromBlocks_mul_fromRows]
  ext j i; simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.fromRows_apply_inl,
    feasHatQOfQ_hatQux_eq, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.sub_apply,
    Matrix.add_apply]; ring

/-- Elimination identity $\eta_t = -C_t^{-1}(r_t + S_t Q_{su}^t \alpha_t)$. -/
theorem feasCoeffsOfQ_eta_eq {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu) :
    (feasCoeffsOfQ Q s r).eta =
      -(diagMat Q.Qs)⁻¹ *ᵥ (r + (diagMat s * Q.Qsu) *ᵥ (feasCoeffsOfQ Q s r).alpha) := by
  rw [feasCoeffsOfQ_alpha_eq hC hH, feasCoeffsOfQ, feasInvOperator_eq hC hH,
    fromBlocks_mulVec_sum_elim, feasHatQOfQ_def]
  ext a; simp only [Sum.elim_inr, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Matrix.neg_mul,
    Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]; ring

/-- Elimination identity $\theta_t = -C_t^{-1}(S_t Q_{sx}^t + S_t Q_{su}^t \beta_t)$. -/
theorem feasCoeffsOfQ_theta_eq {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu) :
    (feasCoeffsOfQ Q s r).theta = -(diagMat Q.Qs)⁻¹ *
      (diagMat s * Q.Qsx + diagMat s * Q.Qsu * (feasCoeffsOfQ Q s r).beta) := by
  rw [feasCoeffsOfQ_beta_eq hC hH, feasCoeffsOfQ, feasInvOperator_eq hC hH,
    Matrix.fromBlocks_mul_fromRows]
  ext a i; simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.fromRows_apply_inr,
    feasHatQOfQ_hatQux_eq, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply]; ring

/-- Parametric system `\eqref{eqnsys}` satisfied by `\eqref{updatelaws}` for every $\delta x$. -/
theorem feasSystemMatrix_mulVec_coeffs {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hunit : IsUnit (feasSystemMatrix Q s)) (dx : Fin n → ℝ) :
    let C := feasCoeffsOfQ Q s r
    feasSystemMatrix Q s *ᵥ Sum.elim (C.alpha + C.beta *ᵥ dx) (C.eta + C.theta *ᵥ dx) =
      -Sum.elim Q.Qu r - Sum.elim (Q.Qux *ᵥ dx) ((diagMat s * Q.Qsx) *ᵥ dx) := by
  intro C; rw [show Sum.elim (C.alpha + C.beta *ᵥ dx) (C.eta + C.theta *ᵥ dx) =
      Sum.elim C.alpha C.eta + Matrix.fromRows C.beta C.theta *ᵥ dx from by
      rw [Matrix.fromRows_mulVec]; ext (j | a) <;> rfl,
    show Sum.elim C.alpha C.eta = -(feasInvOperator Q s *ᵥ Sum.elim Q.Qu r) from by
      ext (j | a) <;> rfl, show Matrix.fromRows C.beta C.theta = -(feasInvOperator Q s *
      Matrix.fromRows Q.Qux (diagMat s * Q.Qsx)) from by ext (j | a) i <;> rfl,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec, ← neg_add,
    ← Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, feasInvOperator_def,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit), Matrix.one_mulVec,
    neg_add, ← sub_eq_add_neg]

/-- Direct-vs-condensed identity $V_x^t = Q_x^t + Q_{xu}^t \alpha_t + Q_{xs}^t \eta_t$. -/
theorem feasValueModel_fst_eq_Q_coeffs {P : OptimalControlProblem n m l N} {μ : ℝ} {w}
    (hw : P.IsStrictPrimalDualFeasible w) (has : P.SatisfiesAssumption2Feas μ w) (t : Fin N) :
    let Q := P.feasQ μ w t; let C := P.feasCoeffs μ w t
    (P.feasValueModel μ w t.castSucc).1 = Q.Qx + Q.Qxu *ᵥ C.alpha + Q.Qxs *ᵥ C.eta := by
  intro Q C
  have heta := feasCoeffsOfQ_eta_eq (r := P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t))
    (isUnit_diagC_of_strictFeas hw t) (has t).isUnit
  rw [feasValueModel_castSucc, feasValueStep_def]; dsimp only
  rw [← feasQ_def, ← feasCoeffs_def] at *; rw [heta, feasHatQOfQ_def]; dsimp only
  ext i; simp only [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.sub_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply]; ring

/-- Direct-vs-condensed identity $V_{xx}^t = Q_{xx}^t + Q_{xu}^t \beta_t + Q_{xs}^t \theta_t$. -/
theorem feasValueModel_snd_eq_Q_coeffs {P : OptimalControlProblem n m l N} {μ : ℝ} {w}
    (hw : P.IsStrictPrimalDualFeasible w) (has : P.SatisfiesAssumption2Feas μ w) (t : Fin N) :
    let Q := P.feasQ μ w t; let C := P.feasCoeffs μ w t
    (P.feasValueModel μ w t.castSucc).2 = Q.Qxx + Q.Qxu * C.beta + Q.Qxs * C.theta := by
  intro Q C
  have htheta := feasCoeffsOfQ_theta_eq (r := P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t))
    (isUnit_diagC_of_strictFeas hw t) (has t).isUnit
  rw [feasValueModel_castSucc, feasValueStep_def]; dsimp only
  rw [← feasQ_def, ← feasCoeffs_def] at *; rw [htheta, feasHatQOfQ_def]; dsimp only
  ext i j; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring

private lemma hatQux_add_hatQuu_mul_beta_eq_zero {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu) :
    (feasHatQOfQ Q s r).hatQux + (feasHatQOfQ Q s r).hatQuu * (feasCoeffsOfQ Q s r).beta = 0 := by
  rw [feasCoeffsOfQ_beta_eq hC hH, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hH), Matrix.one_mul,
    add_neg_cancel]

/-- Symmetry simplification in `\eqref{updateV}` for $V_x^t$. -/
theorem feasValueStep_fst_symm_eq {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu)
    (hSymm : (feasHatQOfQ Q s r).hatQuu.IsSymm) :
    let H := feasHatQOfQ Q s r; let C := feasCoeffsOfQ Q s r
    H.hatQx + C.betaᵀ *ᵥ H.hatQu + (H.hatQux + H.hatQuu * C.beta)ᵀ *ᵥ C.alpha =
      H.hatQx + H.hatQxu *ᵥ C.alpha := by
  intro H C
  rw [hatQux_add_hatQuu_mul_beta_eq_zero hC hH, Matrix.transpose_zero, Matrix.zero_mulVec,
    add_zero, feasCoeffsOfQ_beta_eq hC hH, feasCoeffsOfQ_alpha_eq hC hH, Matrix.neg_mul,
    Matrix.transpose_neg, Matrix.transpose_mul, H.hatQux_def, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hSymm.eq]
  simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]; rfl

/-- Symmetry simplification in `\eqref{updateV}` for $V_{xx}^t$. -/
theorem feasValueStep_snd_symm_eq {Q : StageQModel n m l} {s r : Fin l → ℝ}
    (hC : IsUnit (diagMat Q.Qs)) (hH : IsUnit (feasHatQOfQ Q s r).hatQuu) :
    let H := feasHatQOfQ Q s r; let C := feasCoeffsOfQ Q s r
    H.hatQxx + H.hatQxu * C.beta + C.betaᵀ * H.hatQux + C.betaᵀ * H.hatQuu * C.beta =
      H.hatQxx + H.hatQxu * C.beta := by
  intro H C; rw [add_assoc (H.hatQxx + H.hatQxu * C.beta), Matrix.mul_assoc C.betaᵀ,
    ← Matrix.mul_add, hatQux_add_hatQuu_mul_beta_eq_zero hC hH, Matrix.mul_zero, add_zero]

/-! ### 4. Inductive Hessian Symmetry -/

private lemma isSymm_conj_transpose {α β : Type*} [Fintype β] {A : Matrix β α ℝ}
    {M : Matrix β β ℝ} (hM : M.IsSymm) : (Aᵀ * M * A).IsSymm := by
  change (Aᵀ * M * A)ᵀ = _; rw [Matrix.transpose_mul, Matrix.transpose_mul, hM.eq,
    Matrix.transpose_transpose, Matrix.mul_assoc]
private lemma isSymm_tensorContract {k d : ℕ} {v : Fin k → ℝ}
    {T : Fin k → Matrix (Fin d) (Fin d) ℝ} (hT : ∀ a, (T a).IsSymm) :
    (tensorContract v T).IsSymm := by
  change (tensorContract v T)ᵀ = _; rw [tensorContract_transpose]; congr 1; ext a i j
  exact congr_fun (congr_fun (hT a).eq i) j
private lemma isSymm_sub_diag_sandwich {a b : ℕ} {M : Matrix (Fin a) (Fin a) ℝ}
    {B : Matrix (Fin b) (Fin a) ℝ} {v s : Fin b → ℝ} (hM : M.IsSymm) :
    (M - Bᵀ * (diagMat v)⁻¹ * diagMat s * B).IsSymm := by
  refine hM.sub ?_; change (Bᵀ * (diagMat v)⁻¹ * diagMat s * B)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_diagMat s).eq,
    (isSymm_inv_diagMat v).eq, Matrix.transpose_transpose, ← Matrix.mul_assoc (diagMat s),
    ← inv_diagMat_mul_diagMat]; simp only [Matrix.mul_assoc]

/-- Under $C^2$ regularity, `stageQModel.Qxx` is symmetric whenever $V_{xx}'$ is symmetric. -/
theorem stageQModel_Qxx_isSymm (P : OptimalControlProblem n m l N) (hP : P.IsC2) (x u s Vx')
    {Vxx' : Matrix (Fin n) (Fin n) ℝ} (hVxx : Vxx'.IsSymm) :
    (P.stageQModel x u s Vx' Vxx').Qxx.IsSymm := by
  rw [stageQModel_Qxx, P.stageLagrangianXX_eq hP]
  exact ((Matrix.IsSymm.add (partialHessXX_isSymm hP.2.2.1.contDiffAt) (isSymm_tensorContract fun a
    ↦ partialHessXX_isSymm (contDiff_component hP.2.1 a).contDiffAt)).add (isSymm_conj_transpose
    hVxx)).add (isSymm_tensorContract fun a ↦
      partialHessXX_isSymm (contDiff_component hP.1 a).contDiffAt)

/-- Under $C^2$ regularity, `stageQModel.Quu` is symmetric whenever $V_{xx}'$ is symmetric. -/
theorem stageQModel_Quu_isSymm (P : OptimalControlProblem n m l N) (hP : P.IsC2) (x u s Vx')
    {Vxx' : Matrix (Fin n) (Fin n) ℝ} (hVxx : Vxx'.IsSymm) :
    (P.stageQModel x u s Vx' Vxx').Quu.IsSymm := by
  rw [stageQModel_Quu, P.stageLagrangianUU_eq hP]
  exact ((Matrix.IsSymm.add (partialHessUU_isSymm hP.2.2.1.contDiffAt) (isSymm_tensorContract fun a
    ↦ partialHessUU_isSymm (contDiff_component hP.2.1 a).contDiffAt)).add (isSymm_conj_transpose
    hVxx)).add (isSymm_tensorContract fun a ↦
      partialHessUU_isSymm (contDiff_component hP.1 a).contDiffAt)

/-- If $Q_{xx}$ is symmetric, then the condensed matrix $\hat Q_{xx}$ is symmetric. -/
theorem feasHatQOfQ_hatQxx_isSymm {Q : StageQModel n m l} (hQ : Q.Qxx.IsSymm) (s r : Fin l → ℝ) :
    (feasHatQOfQ Q s r).hatQxx.IsSymm := by
  rw [feasHatQOfQ_def, Q.Qxs_def]; exact isSymm_sub_diag_sandwich hQ

/-- If $Q_{uu}$ is symmetric, then the condensed matrix $\hat Q_{uu}$ is symmetric. -/
theorem feasHatQOfQ_hatQuu_isSymm {Q : StageQModel n m l} (hQ : Q.Quu.IsSymm) (s r : Fin l → ℝ) :
    (feasHatQOfQ Q s r).hatQuu.IsSymm := by
  rw [feasHatQOfQ_def, Q.Qus_def]; exact isSymm_sub_diag_sandwich hQ

/-- Inductive Hessian symmetry: under $C^2$, strict feasibility, and Assumption 2, $V_{xx}^t$ is
symmetric for all $t \in \{0, \ldots, N\}$. -/
theorem feasValueModel_snd_isSymm (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {w : FeasTuple n m l N} (hw : P.IsStrictPrimalDualFeasible w)
    (has : P.SatisfiesAssumption2Feas μ w) :
    ∀ t : Fin (N + 1), (P.feasValueModel μ w t).2.IsSymm := by
  refine fin_backward_induction (N := N) ?_ ?_
  · rw [feasValueModel_last]; exact hessianMat_isSymm hP.2.2.2.contDiffAt
  · intro t hVxx; let r := P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t)
    have hH := has t; have hH_symm := Matrix.isHermitian_iff_isSymm.1 hH.isHermitian
    have hhatQxx := feasHatQOfQ_hatQxx_isSymm (P.stageQModel_Qxx_isSymm hP (w.x t.castSucc)
      (w.u t) (w.s t) (P.feasValueModel μ w t.succ).1 hVxx) (w.s t) r
    have hbeta := feasCoeffsOfQ_beta_eq (Q := P.feasQ μ w t) (s := w.s t) (r := r)
      (isUnit_diagC_of_strictFeas hw t) hH.isUnit
    rw [feasValueModel_castSucc, feasValueStep_def]; dsimp only
    rw [← feasQ_def, ← feasHatQ_def, hbeta, ← feasHatQ_def, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, FeasHatQ.hatQux_def]
    exact hhatQxx.add (Matrix.IsSymm.neg <| by
      simpa [Matrix.transpose_transpose] using isSymm_conj_transpose
        (A := (P.feasHatQ μ w t).hatQxuᵀ) (show ((P.feasHatQ μ w t).hatQuu⁻¹).IsSymm from by
          change ((P.feasHatQ μ w t).hatQuu⁻¹)ᵀ = _; rw [Matrix.transpose_nonsing_inv, hH_symm.eq]))

/-! ### 5. Forward Pass and Stationarity Map (`\eqref{updateguess}`, `\eqref{newiter}`) -/

/-- Line-search control update $\phi_t(x, \gamma) = u_t + \gamma \alpha_t + \beta_t (x - x_t)$. -/
def feasControlPolicy (x_t : Fin n → ℝ) (u_t : Fin m → ℝ) (C : FeasBackwardCoeffs n m l)
    (γ : ℝ) (x : Fin n → ℝ) : Fin m → ℝ := u_t + γ • C.alpha + C.beta *ᵥ (x - x_t)
theorem feasControlPolicy_def (x_t u_t C γ x) :
    @feasControlPolicy n m l x_t u_t C γ x = u_t + γ • C.alpha + C.beta *ᵥ (x - x_t) := rfl

/-- Line-search dual update $\psi_t(x, \gamma) = s_t + \gamma \eta_t + \theta_t (x - x_t)$. -/
def feasDualPolicy (x_t : Fin n → ℝ) (s_t : Fin l → ℝ) (C : FeasBackwardCoeffs n m l)
    (γ : ℝ) (x : Fin n → ℝ) : Fin l → ℝ := s_t + γ • C.eta + C.theta *ᵥ (x - x_t)
theorem feasDualPolicy_def (x_t s_t C γ x) :
    @feasDualPolicy n l m x_t s_t C γ x = s_t + γ • C.eta + C.theta *ᵥ (x - x_t) := rfl

/-- Forward-pass state rollout `\eqref{newiter}` with step length $\gamma$. -/
noncomputable def feasForwardStatesWithStep (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : FeasTuple n m l N) (γ : ℝ) : Fin (N + 1) → Fin n → ℝ :=
  finForwardRec (w.x 0) fun t xplus ↦
    P.f xplus (feasControlPolicy (w.x t.castSucc) (w.u t) (P.feasCoeffs μ w t) γ xplus)
@[simp] theorem feasForwardStatesWithStep_zero (P : OptimalControlProblem n m l N) (μ w γ) :
    P.feasForwardStatesWithStep μ w γ 0 = w.x 0 := finForwardRec_zero _ _
@[simp] theorem feasForwardStatesWithStep_succ (P : OptimalControlProblem n m l N) (μ w γ)
    (t : Fin N) : P.feasForwardStatesWithStep μ w γ t.succ =
      P.f (P.feasForwardStatesWithStep μ w γ t.castSucc) (feasControlPolicy (w.x t.castSucc) (w.u t)
        (P.feasCoeffs μ w t) γ (P.feasForwardStatesWithStep μ w γ t.castSucc)) :=
  finForwardRec_succ _ _ t

/-- Full Feasible-IPDDP forward pass with step length $\gamma \in [0, 1]$ (`\ref{linesearch}`). -/
noncomputable def feasForwardPassWithStep (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : FeasTuple n m l N) (γ : ℝ) : FeasTuple n m l N :=
  let xp := P.feasForwardStatesWithStep μ w γ; let C := fun t ↦ P.feasCoeffs μ w t
  (xp, fun t ↦ feasControlPolicy (w.x t.castSucc) (w.u t) (C t) γ (xp t.castSucc),
    fun t ↦ feasDualPolicy (w.x t.castSucc) (w.s t) (C t) γ (xp t.castSucc))

/-- Undamped ($\gamma = 1$) Feasible-IPDDP forward pass `\eqref{newiter}`. -/
noncomputable def feasForwardPass (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : FeasTuple n m l N) : FeasTuple n m l N := P.feasForwardPassWithStep μ w 1
theorem feasForwardPass_def (P : OptimalControlProblem n m l N) (μ w) :
    P.feasForwardPass μ w = P.feasForwardPassWithStep μ w 1 := rfl

/-- Exact forward-pass step equations `\eqref{newiter}` at $\gamma = 1$. -/
theorem feasForwardPass_eq (P : OptimalControlProblem n m l N) (μ w) :
    let wp := P.feasForwardPass μ w; wp.x 0 = w.x 0 ∧ (∀ t : Fin N, wp.u t = feasControlPolicy
        (w.x t.castSucc) (w.u t) (P.feasCoeffs μ w t) 1 (wp.x t.castSucc)) ∧ (∀ t : Fin N, wp.s t
        = feasDualPolicy (w.x t.castSucc) (w.s t) (P.feasCoeffs μ w t) 1 (wp.x t.castSucc)) ∧
      P.IsDynamicallyFeasible wp.x wp.u :=
  ⟨P.feasForwardStatesWithStep_zero μ w 1, fun _ ↦ rfl, fun _ ↦ rfl,
    fun t ↦ P.feasForwardStatesWithStep_succ μ w 1 t⟩

/-- Stationarity residual map $F(w, \mu) = (Q_u^0, \ldots, Q_u^{N-1}, r_0, \ldots, r_{N-1})$. -/
noncomputable def feasStationarityMap (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : FeasTuple n m l N) : (Fin N → Fin m → ℝ) × (Fin N → Fin l → ℝ) :=
  (fun t ↦ (P.feasQ μ w t).Qu, fun t ↦ P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t))
theorem feasStationarityMap_def (P : OptimalControlProblem n m l N) (μ w) :
    P.feasStationarityMap μ w = (fun t ↦ (P.feasQ μ w t).Qu,
      fun t ↦ P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t)) := rfl
/-- Zero of $F(w, \mu)$ unfolds to $Q_u^t = 0$ and $r_t = 0$ for all $t \in \{0, \ldots, N-1\}$. -/
theorem feasStationarityMap_eq_zero_iff (P : OptimalControlProblem n m l N) (μ w) :
    P.feasStationarityMap μ w = 0 ↔ (∀ t : Fin N, (P.feasQ μ w t).Qu = 0) ∧
      (∀ t : Fin N, P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t) = 0) := by
  simp [feasStationarityMap_def, Prod.ext_iff, funext_iff]

/-! ### 6. Lemma 1 and Theorem 1 -/

section FeasibleTheory

private lemma cAt_mMul {X α β γ : Type*} [TopologicalSpace X] [Fintype β]
    {A : X → Matrix α β ℝ} {B : X → Matrix β γ ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) : ContinuousAt (fun x ↦ A x * B x) x₀ :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hA.prodMk hB)
private lemma cAt_mMulVec {X α β : Type*} [TopologicalSpace X] [Fintype β]
    {A : X → Matrix α β ℝ} {v : X → β → ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hv : ContinuousAt v x₀) : ContinuousAt (fun x ↦ A x *ᵥ v x) x₀ :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hA.prodMk hv)
private lemma cAt_mTrans {X α β : Type*} [TopologicalSpace X] {A : X → Matrix α β ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) : ContinuousAt (fun x ↦ (A x)ᵀ) x₀ :=
  continuous_id.matrix_transpose.continuousAt.comp hA
private lemma cAt_diag {X : Type*} [TopologicalSpace X] {a : ℕ} {v : X → Fin a → ℝ} {x₀ : X}
    (hv : ContinuousAt v x₀) : ContinuousAt (fun x ↦ diagMat (v x)) x₀ := by
  simp_rw [diagMat_def]; exact continuous_id.matrix_diagonal.continuousAt.comp hv
private lemma cAt_e {X α β : Type*} [TopologicalSpace X] {M : X → Matrix α β ℝ} {x₀ : X}
    (hM : ContinuousAt M x₀) (i : α) (j : β) : ContinuousAt (fun x ↦ M x i j) x₀ :=
  (continuous_id.matrix_elem i j).continuousAt.comp hM
private lemma cAt_s (w₀ : FeasTuple n m l N) (t : Fin N) :
    ContinuousAt (fun w : FeasTuple n m l N ↦ w.s t) w₀ := by
  simp_rw [FeasTuple.s_def]; exact ((continuous_apply _).comp continuous_snd.snd).continuousAt

private lemma continuousAt_feasQ_fields (P : OptimalControlProblem n m l N) (μ : ℝ)
    (hP : P.IsC2) {w₀ : FeasTuple n m l N} (t : Fin N)
    (hV : ContinuousAt (fun w ↦ P.feasValueModel μ w t.succ) w₀) :
    let Q := fun w ↦ P.feasQ μ w t
    ContinuousAt (fun w ↦ (Q w).Qs) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Qsx) w₀ ∧
    ContinuousAt (fun w ↦ (Q w).Qsu) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Qx) w₀ ∧
    ContinuousAt (fun w ↦ (Q w).Qu) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Qxx) w₀ ∧
    ContinuousAt (fun w ↦ (Q w).Quu) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Qxu) w₀ := by
  have hxu : ContinuousAt (fun w : FeasTuple n m l N ↦ (w.x t.castSucc, w.u t)) w₀ := by
    simp_rw [FeasTuple.x_def, FeasTuple.u_def]
    exact ((continuous_apply _).comp continuous_fst).continuousAt.prodMk
      ((continuous_apply _).comp continuous_snd.fst).continuousAt
  have hs := cAt_s w₀ t
  have hVx := continuous_fst.continuousAt.comp hV; have hVxx := continuous_snd.continuousAt.comp hV
  have hcx := (continuous_jacobianX hP.2.1).continuousAt.comp hxu
  have hcu := (continuous_jacobianU hP.2.1).continuousAt.comp hxu
  have hfx := (continuous_jacobianX hP.1).continuousAt.comp hxu
  have hfu := (continuous_jacobianU hP.1).continuousAt.comp hxu
  have hq1 := (hP.2.2.1.of_le one_le_two).differentiable one_ne_zero
  have hc1 := (hP.2.1.of_le one_le_two).differentiable one_ne_zero
  let hcc := contDiff_component hP.2.1; let hfc := contDiff_component hP.1
  have htc {k a b : ℕ} {v : FeasTuple n m l N → Fin k → ℝ} (hv : ContinuousAt v w₀)
      {T : Fin k → (Fin n → ℝ) → (Fin m → ℝ) → Matrix (Fin a) (Fin b) ℝ}
      (hT : ∀ c, Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ T c p.1 p.2)) :
      ContinuousAt (fun w ↦ tensorContract (v w) (fun c ↦ T c (w.x t.castSucc) (w.u t))) w₀ :=
    continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ by
      simp_rw [tensorContract_apply]; exact tendsto_finsetSum _ fun c _ ↦
        ((continuous_apply c).continuousAt.comp hv).mul (cAt_e ((hT c).continuousAt.comp hxu) i j)
  dsimp only [feasQ, stageQModel]
  refine ⟨hP.2.1.continuous.continuousAt.comp hxu, hcx, hcu, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [fun w : FeasTuple n m l N ↦
      P.stageLagrangianX_eq (w.s t) (hq1 (w.x t.castSucc, w.u t)) (hc1 (w.x t.castSucc, w.u t))]
    exact (((continuous_partialGradX hP.2.2.1).continuousAt.comp hxu).add
      (cAt_mMulVec (cAt_mTrans hcx) hs)).add (cAt_mMulVec (cAt_mTrans hfx) hVx)
  · simp_rw [fun w : FeasTuple n m l N ↦
      P.stageLagrangianU_eq (w.s t) (hq1 (w.x t.castSucc, w.u t)) (hc1 (w.x t.castSucc, w.u t))]
    exact (((continuous_partialGradU hP.2.2.1).continuousAt.comp hxu).add
      (cAt_mMulVec (cAt_mTrans hcu) hs)).add (cAt_mMulVec (cAt_mTrans hfu) hVx)
  · simp_rw [P.stageLagrangianXX_eq hP]
    exact ((((continuous_partialHessXX hP.2.2.1).continuousAt.comp hxu).add (htc hs fun a ↦
      continuous_partialHessXX (hcc a))).add (cAt_mMul (cAt_mMul (cAt_mTrans hfx) hVxx) hfx)).add
      (htc hVx fun a ↦ continuous_partialHessXX (hfc a))
  · simp_rw [P.stageLagrangianUU_eq hP]
    exact ((((continuous_partialHessUU hP.2.2.1).continuousAt.comp hxu).add (htc hs fun a ↦
      continuous_partialHessUU (hcc a))).add (cAt_mMul (cAt_mMul (cAt_mTrans hfu) hVxx) hfu)).add
      (htc hVx fun a ↦ continuous_partialHessUU (hfc a))
  · simp_rw [P.stageLagrangianXU_eq hP]
    exact ((((continuous_partialHessXU hP.2.2.1).continuousAt.comp hxu).add (htc hs fun a ↦
      continuous_partialHessXU (hcc a))).add (cAt_mMul (cAt_mMul (cAt_mTrans hfx) hVxx) hfu)).add
      (htc hVx fun a ↦ continuous_partialHessXU (hfc a))

private lemma continuousAt_feasOperator_of_Vnext (P : OptimalControlProblem n m l N) (μ : ℝ)
    (hP : P.IsC2) {w₀ : FeasTuple n m l N} (hw : P.IsStrictPrimalDualFeasible w₀)
    (has : P.SatisfiesAssumption2Feas μ w₀) (t : Fin N)
    (hV : ContinuousAt (fun w ↦ P.feasValueModel μ w t.succ) w₀) :
    ContinuousAt (fun w ↦ P.feasOperator μ w t) w₀ := by
  obtain ⟨hQs, _, hQsu, _, _, _, hQuu, _⟩ := continuousAt_feasQ_fields P μ hP t hV
  have hQus : ContinuousAt (fun w ↦ (P.feasQ μ w t).Qus) w₀ := by
    simp_rw [StageQModel.Qus_def]; exact cAt_mTrans hQsu
  simp_rw [feasOperator_def, feasInvOperator_def, feasSystemMatrix_def]
  refine ContinuousAt.matrix_inv (continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ by
    rcases i with i | i <;> rcases j with j | j
    · exact cAt_e hQuu i j
    · exact cAt_e hQus i j
    · exact cAt_e (cAt_mMul (cAt_diag (cAt_s w₀ t)) hQsu) i j
    · exact cAt_e (cAt_diag hQs) i j) (isUnit_feasSystemMatrix hw has t)

/-- Backward continuity helper: under $C^2$, strict primal-dual feasibility at $w$, and
Assumption 2, $(V_x^t, V_{xx}^t)$ is continuous at $w$ for all $t$. -/
theorem continuousAt_feasBackward (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {w₀ : FeasTuple n m l N} (hw : P.IsStrictPrimalDualFeasible w₀)
    (has : P.SatisfiesAssumption2Feas μ w₀) :
    ∀ t : Fin (N + 1), ContinuousAt (fun w ↦ P.feasValueModel μ w t) w₀ := by
  refine fin_backward_induction (N := N) ?_ ?_
  · have hxN : ContinuousAt (fun w : FeasTuple n m l N ↦ w.x (Fin.last N)) w₀ := by
      simp_rw [FeasTuple.x_def]; exact ((continuous_apply _).comp continuous_fst).continuousAt
    simp_rw [feasValueModel_last]; exact ((continuous_gradVec hP.2.2.2).continuousAt.comp
      hxN).prodMk ((continuous_hessianMat hP.2.2.2).continuousAt.comp hxN)
  · intro t hVnext
    obtain ⟨hQs, hQsx, hQsu, hQx, hQu, hQxx, _, hQxu⟩ := continuousAt_feasQ_fields P μ hP t hVnext
    have hS := cAt_diag (cAt_s w₀ t)
    have hCinv := ContinuousAt.matrix_inv (cAt_diag hQs) (isUnit_diagC_of_strictFeas hw t)
    have hr : ContinuousAt (fun w ↦ P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t)) w₀ := by
      simp_rw [compResidual_def]; exact (cAt_mMulVec hS hQs).add continuousAt_const
    have hPinv := continuousAt_feasOperator_of_Vnext P μ hP hw has t hVnext
    have hQxs : ContinuousAt (fun w ↦ (P.feasQ μ w t).Qxs) w₀ := by
      simp_rw [StageQModel.Qxs_def]; exact cAt_mTrans hQsx
    have hhatQxu : ContinuousAt (fun w ↦ (P.feasHatQ μ w t).hatQxu) w₀ := by
      simp_rw [feasHatQ_def, feasHatQOfQ_def]
      exact hQxu.sub (cAt_mMul (cAt_mMul (cAt_mMul hQxs hCinv) hS) hQsu)
    have halpha : ContinuousAt (fun w ↦ (P.feasCoeffs μ w t).alpha) w₀ := continuousAt_pi.2
      fun j ↦ continuousAt_pi.1 (cAt_mMulVec hPinv (continuousAt_pi.2 fun
        | .inl k => continuousAt_pi.1 hQu k
        | .inr a => continuousAt_pi.1 hr a)).neg (.inl j)
    have hbeta : ContinuousAt (fun w ↦ (P.feasCoeffs μ w t).beta) w₀ := continuousAt_pi.2
      fun j ↦ continuousAt_pi.2 fun i ↦ cAt_e (cAt_mMul hPinv (continuousAt_pi.2 fun
        | .inl k => by simp_rw [StageQModel.Qux_def]; exact continuousAt_pi.1 (cAt_mTrans hQxu) k
        | .inr a => continuousAt_pi.1 (cAt_mMul hS hQsx) a)).neg (.inl j) i
    simp_rw [feasValueModel_castSucc, feasValueStep_def, ← feasQ_def, ← feasHatQ_def,
      ← feasCoeffs_def]
    refine (ContinuousAt.add ?_ (cAt_mMulVec hhatQxu halpha)).prodMk
      (ContinuousAt.add ?_ (cAt_mMul hhatQxu hbeta)) <;> simp_rw [feasHatQ_def, feasHatQOfQ_def]
    · exact hQx.sub (cAt_mMulVec (cAt_mMul hQxs hCinv) hr)
    · exact hQxx.sub (cAt_mMul (cAt_mMul (cAt_mMul hQxs hCinv) hS) hQsx)

/-- **Lemma 1**: Under Assumption 2 and $C^2$, if $w$ is
strictly primal-dual feasible, then $P_t(w)$ exists (`IsUnit`) and is continuous at $w$. -/
theorem feasible_backward_continuity (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {w₀ : FeasTuple n m l N} (hw : P.IsStrictPrimalDualFeasible w₀)
    (has : P.SatisfiesAssumption2Feas μ w₀) (t : Fin N) :
    IsUnit (feasSystemMatrix (P.feasQ μ w₀ t) (w₀.s t)) ∧
      ContinuousAt (fun w ↦ P.feasOperator μ w t) w₀ :=
  ⟨isUnit_feasSystemMatrix hw has t, continuousAt_feasOperator_of_Vnext P μ hP hw has t
    (P.continuousAt_feasBackward μ hP hw has t.succ)⟩

private lemma feasCoeffs_alpha_eta_zero_of_stationarity {P : OptimalControlProblem n m l N}
    {μ : ℝ} {w : FeasTuple n m l N} (hF : P.feasStationarityMap μ w = 0) (t : Fin N) :
    (P.feasCoeffs μ w t).alpha = 0 ∧ (P.feasCoeffs μ w t).eta = 0 := by
  obtain ⟨hQ, hr⟩ := (P.feasStationarityMap_eq_zero_iff μ w).1 hF
  have hrhs : Sum.elim (P.feasQ μ w t).Qu (P.compResidual μ (w.x t.castSucc) (w.u t) (w.s t)) =
      0 := by ext (j | a) <;> simp [hQ, hr]
  constructor <;> ext _ <;> simp [feasCoeffs_def, feasCoeffsOfQ, hrhs]

/-- At any stationary point $F(w, \mu) = 0$, $\alpha_t, \eta_t$ vanish and $V_x^t = Q_x^t$. -/
theorem feasValueModel_fst_eq_Qx_of_stationarity {P : OptimalControlProblem n m l N} {μ : ℝ}
    {w : FeasTuple n m l N} (hF : P.feasStationarityMap μ w = 0) (t : Fin N) :
    (P.feasValueModel μ w t.castSucc).1 = (P.feasQ μ w t).Qx := by
  have hr := ((P.feasStationarityMap_eq_zero_iff μ w).1 hF).2
  rw [feasValueModel_castSucc, feasValueStep_def]; dsimp only
  rw [← feasQ_def, ← feasHatQ_def, ← feasCoeffs_def,
    (feasCoeffs_alpha_eta_zero_of_stationarity hF t).1, Matrix.mulVec_zero, add_zero,
    feasHatQ_def, feasHatQOfQ_def]; simp [hr]

/-- **Theorem 1**: If $w = (\bm{x}, \bm{u}, \bm{s})$ is primal-dual feasible and
$F(w, \mu) = 0$, then setting $\lambda_t = V_x^t$ yields a perturbed KKT point (`\eqref{KKT}`)
at $x_0 = w.x_0$. -/
theorem feasible_stationary_isPerturbedKKT (P : OptimalControlProblem n m l N) (μ : ℝ)
    {w : FeasTuple n m l N} (hw : P.IsPrimalDualFeasible w)
    (hF : P.feasStationarityMap μ w = 0) :
    let lam : Fin (N + 1) → Fin n → ℝ := fun t ↦ (P.feasValueModel μ w t).1
    P.IsPerturbedKKT (w.x 0) μ w.x w.u lam w.s := by
  intro lam; obtain ⟨hQ, hr⟩ := (P.feasStationarityMap_eq_zero_iff μ w).1 hF
  refine ⟨fun t ↦ ?_, by simp [gradLagrangianXN_def, lam], fun t ↦ by
    rw [gradLagrangianU_def]; exact hQ t, by simp [gradLagrangianLambda0_def], fun t ↦ by
    rw [gradLagrangianLambdaSucc_def, hw.2.2 t, sub_self], hr, hw.1, hw.2.1⟩
  rw [gradLagrangianX_def]; dsimp only [lam]
  rw [P.feasValueModel_fst_eq_Qx_of_stationarity hF t, feasQ_def]
  dsimp only [stageQModel]; exact sub_self _

/-- Any primal-dual feasible zero of $F(w, \mu)$ for $\mu > 0$ is strictly primal-dual feasible. -/
theorem isStrictPrimalDualFeasible_of_stationarity (P : OptimalControlProblem n m l N) {μ : ℝ}
    (hμ : 0 < μ) {w : FeasTuple n m l N} (hw : P.IsPrimalDualFeasible w)
    (hF : P.feasStationarityMap μ w = 0) : P.IsStrictPrimalDualFeasible w := by
  have hr := ((P.feasStationarityMap_eq_zero_iff μ w).1 hF).2
  refine ⟨fun t i ↦ lt_of_le_of_ne (hw.1 t i) fun h0 ↦ ?_, fun t i ↦ lt_of_le_of_ne (hw.2.1 t i)
    fun h0 ↦ ?_, hw.2.2⟩ <;>
    (have hc := congr_fun (hr t) i; rw [compResidual_apply, Pi.zero_apply] at hc
     first | (change P.c (w.x t.castSucc) (w.u t) i = 0 at h0; rw [h0, mul_zero] at hc)
           | (change 0 = w.s t i at h0; rw [← h0, zero_mul] at hc)
     linarith)

/-- Any primal-dual feasible zero of $F(w, \mu)$ is a fixed point of `feasForwardPass`. -/
theorem feasForwardPass_fixedPoint_of_stationarity (P : OptimalControlProblem n m l N) (μ : ℝ)
    {w : FeasTuple n m l N} (hw : P.IsPrimalDualFeasible w)
    (hF : P.feasStationarityMap μ w = 0) : P.feasForwardPass μ w = w := by
  have h0 := feasCoeffs_alpha_eta_zero_of_stationarity hF
  have hx : P.feasForwardStatesWithStep μ w 1 = w.x := funext <| fin_forward_induction
    (motive := fun t ↦ P.feasForwardStatesWithStep μ w 1 t = w.x t) (by simp)
    (fun k hk ↦ by rw [feasForwardStatesWithStep_succ, hk, feasControlPolicy_def, (h0 k).1,
      sub_self, smul_zero, Matrix.mulVec_zero, add_zero, add_zero, ← hw.2.2 k])
  refine Prod.ext (hx.trans w.x_def) (Prod.ext ?_ ?_) <;>
    (ext t a; dsimp only [feasForwardPass_def, feasForwardPassWithStep]
     first | (rw [hx, feasControlPolicy_def, (h0 t).1]; simp [FeasTuple.u_def])
           | (rw [hx, feasDualPolicy_def, (h0 t).2]; simp [FeasTuple.s_def]))

end FeasibleTheory
end OptimalControlProblem
end Papers.arxiv_2004_12710
