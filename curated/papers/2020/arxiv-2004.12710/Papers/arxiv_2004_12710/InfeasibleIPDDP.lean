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

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Primal-Dual Infeasible-Interior-Point Differential Dynamic Programming

Formalization of Sections 3.C and 3.D (through Corollary 1, lines 515–625) of `arXiv:2004.12710v1`:
residuals and dual feasibility, backward pass and Assumption 2
(`\eqref{infeas:sys}`, `\eqref{infeas:coefficients}`, `\eqref{hatQinfeas}`, ),
Schur-complement elimination and Hessian symmetry, forward pass (`\eqref{infeas:iter}`),
Lemma 2, and Corollary 1. Source discrepancies: None.
-/

@[expose] public section

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff

namespace Papers.arxiv_2004_12710

namespace OptimalControlProblem
variable {n m l N : ℕ}

/-! ### 1. Infeasible Residuals and Dual Feasibility -/

/-- Primal constraint-slack residual $r_t^p := c(x_t, u_t) + y_t \in \mathbb{R}^l$. -/
def primalResidual (P : OptimalControlProblem n m l N) (x : Fin n → ℝ) (u : Fin m → ℝ)
    (y : Fin l → ℝ) : Fin l → ℝ := P.c x u + y
theorem primalResidual_def (P : OptimalControlProblem n m l N) (x u y) :
    P.primalResidual x u y = P.c x u + y := rfl
@[simp, grind =] theorem primalResidual_apply (P : OptimalControlProblem n m l N) (x u y i) :
    P.primalResidual x u y i = P.c x u i + y i := rfl

/-- Dual complementarity residual $r_t^d := S_t y_t - \bm{\mu} \in \mathbb{R}^l$. -/
def dualResidual (μ : ℝ) (s y : Fin l → ℝ) : Fin l → ℝ := diagMat s *ᵥ y - perturbationVec l μ
theorem dualResidual_def (μ : ℝ) (s y : Fin l → ℝ) :
    dualResidual μ s y = diagMat s *ᵥ y - perturbationVec l μ := rfl
@[simp, grind =] theorem dualResidual_apply (μ : ℝ) (s y : Fin l → ℝ) (i : Fin l) :
    dualResidual μ s y i = s i * y i - μ := by simp [dualResidual_def]

/-- Eliminated residual $\hat r_t := S_t r_t^p - r_t^d \in \mathbb{R}^l$. -/
def infeasElimResidual (s rp rd : Fin l → ℝ) : Fin l → ℝ := diagMat s *ᵥ rp - rd
theorem infeasElimResidual_def (s rp rd : Fin l → ℝ) :
    infeasElimResidual s rp rd = diagMat s *ᵥ rp - rd := rfl
@[simp, grind =] theorem infeasElimResidual_apply (s rp rd : Fin l → ℝ) (i : Fin l) :
    infeasElimResidual s rp rd i = s i * rp i - rd i := by simp [infeasElimResidual_def]

/-- Algebraic identity $\hat r_t = S_t r_t^p - r_t^d = S_t c(x_t, u_t) + \bm{\mu}$. -/
theorem infeasElimResidual_eq_compResidual (P : OptimalControlProblem n m l N) (μ : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (s y : Fin l → ℝ) : infeasElimResidual s
      (P.primalResidual x u y) (dualResidual μ s y) = P.compResidual μ x u s := by
  ext i; simp [infeasElimResidual_apply, primalResidual_apply, dualResidual_apply,
    compResidual_apply]; ring

/-- Definition 2: $s_t \ge 0$, $y_t \ge 0$, and $x_{t+1} = f(x_t, u_t)$. -/
def IsDualFeasible (P : OptimalControlProblem n m l N) (w : InfeasTuple n m l N) : Prop :=
  (∀ t : Fin N, 0 ≤ w.s t) ∧ (∀ t : Fin N, 0 ≤ w.y t) ∧ P.IsDynamicallyFeasible w.x w.u
theorem isDualFeasible_def (P : OptimalControlProblem n m l N) (w) : P.IsDualFeasible w =
    ((∀ t, 0 ≤ w.s t) ∧ (∀ t, 0 ≤ w.y t) ∧ P.IsDynamicallyFeasible w.x w.u) := rfl
@[simp, grind =] theorem isDualFeasible_iff (P : OptimalControlProblem n m l N) (w) :
    P.IsDualFeasible w ↔
      (∀ t, 0 ≤ w.s t) ∧ (∀ t, 0 ≤ w.y t) ∧ P.IsDynamicallyFeasible w.x w.u := Iff.rfl

/-- Definition 2 (, strict): $s_t > 0$, $y_t > 0$, $x_{t+1} = f(x_t, u_t)$. -/
def IsStrictDualFeasible (P : OptimalControlProblem n m l N) (w : InfeasTuple n m l N) : Prop :=
  (∀ t : Fin N, VecLT 0 (w.s t)) ∧ (∀ t : Fin N, VecLT 0 (w.y t)) ∧
    P.IsDynamicallyFeasible w.x w.u
theorem isStrictDualFeasible_def (P : OptimalControlProblem n m l N) (w) :
    P.IsStrictDualFeasible w = ((∀ t, VecLT 0 (w.s t)) ∧ (∀ t, VecLT 0 (w.y t)) ∧
      P.IsDynamicallyFeasible w.x w.u) := rfl
@[simp, grind =] theorem isStrictDualFeasible_iff (P : OptimalControlProblem n m l N) (w) :
    P.IsStrictDualFeasible w ↔ (∀ t, VecLT 0 (w.s t)) ∧ (∀ t, VecLT 0 (w.y t)) ∧
      P.IsDynamicallyFeasible w.x w.u := Iff.rfl

/-- Strict dual feasibility implies dual feasibility. -/
theorem IsStrictDualFeasible.isDualFeasible {P : OptimalControlProblem n m l N}
    {w : InfeasTuple n m l N} (h : P.IsStrictDualFeasible w) : P.IsDualFeasible w :=
  ⟨fun t ↦ (h.1 t).le, fun t ↦ (h.2.1 t).le, h.2.2⟩

/-- When $w$ is dual feasible and $r_t^p = 0$ for all $t$, $c(x_t, u_t) \le 0$. -/
theorem isPrimalDualFeasible_of_primalResidual_zero {P : OptimalControlProblem n m l N}
    {w : InfeasTuple n m l N} (hw : P.IsDualFeasible w)
    (hrp : ∀ t, P.primalResidual (w.x t.castSucc) (w.u t) (w.y t) = 0) :
    P.IsConstraintFeasible w.x w.u ∧ (∀ t, 0 ≤ w.s t) ∧ P.IsDynamicallyFeasible w.x w.u :=
  ⟨fun t i ↦ by
    have hsum := congr_fun (hrp t) i; have hyi : 0 ≤ w.y t i := hw.2.1 t i
    rw [primalResidual_apply, Pi.zero_apply] at hsum; change P.c _ _ i ≤ 0; linarith,
    hw.1, hw.2.2⟩

/-! ### 2. Infeasible Backward Pass (`\eqref{infeas:sys}`, `\eqref{hatQinfeas}`) -/

/-- Stage $Q$-model `\eqref{dQ}` computed at $(x, u, s)$ from $(V_x', V_{xx}')$. -/
noncomputable def infeasStageQModel (P : OptimalControlProblem n m l N) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (s : Fin l → ℝ) (Vx' : Fin n → ℝ) (Vxx' : Matrix (Fin n) (Fin n) ℝ) :
    StageQModel n m l where
  Qs := P.c x u; Qsx := jacobianX P.c x u; Qsu := jacobianU P.c x u
  Qx := P.stageLagrangianX x u s + (jacobianX P.f x u)ᵀ *ᵥ Vx'
  Qu := P.stageLagrangianU x u s + (jacobianU P.f x u)ᵀ *ᵥ Vx'
  Qxx := P.stageLagrangianXX x u s + (jacobianX P.f x u)ᵀ * Vxx' * jacobianX P.f x u +
    tensorContract Vx' (tensorXX P.f x u)
  Quu := P.stageLagrangianUU x u s + (jacobianU P.f x u)ᵀ * Vxx' * jacobianU P.f x u +
    tensorContract Vx' (tensorUU P.f x u)
  Qxu := P.stageLagrangianXU x u s + (jacobianX P.f x u)ᵀ * Vxx' * jacobianU P.f x u +
    tensorContract Vx' (tensorXU P.f x u)

/-- Condensed $Q$-coefficients `\eqref{hatQinfeas}` built from $Q$, $(s, y)$, and $\hat r$. -/
noncomputable def infeasHatQOfQ (Q : StageQModel n m l) (s y rhat : Fin l → ℝ) : InfeasHatQ n m :=
  let Yinv := (diagMat y)⁻¹; let S := diagMat s
  { hatQx := Q.Qx + (Q.Qxs * Yinv) *ᵥ rhat, hatQu := Q.Qu + (Q.Qus * Yinv) *ᵥ rhat
    hatQxx := Q.Qxx + Q.Qxs * Yinv * S * Q.Qsx, hatQxu := Q.Qxu + Q.Qxs * Yinv * S * Q.Qsu
    hatQuu := Q.Quu + Q.Qus * Yinv * S * Q.Qsu }

/-- Infeasible-IPDDP $3 \times 3$ block matrix from `\eqref{infeas:sys}`. -/
def infeasSystemMatrix (Q : StageQModel n m l) (s y : Fin l → ℝ) :
    Matrix (Fin m ⊕ (Fin l ⊕ Fin l)) (Fin m ⊕ (Fin l ⊕ Fin l)) ℝ :=
  Matrix.fromBlocks Q.Quu (Matrix.fromCols Q.Qus 0)
    (Matrix.fromRows Q.Qsu 0) (Matrix.fromBlocks 0 1 (diagMat y) (diagMat s))

/-- Reduced $2 \times 2$ block matrix $[Q_{uu}^t, Q_{us}^t; S_t Q_{su}^t, -Y_t]$. -/
def infeasReducedMatrix (Q : StageQModel n m l) (s y : Fin l → ℝ) :
    Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ :=
  Matrix.fromBlocks Q.Quu Q.Qus (diagMat s * Q.Qsu) (-diagMat y)

/-- Inverse KKT operator $P_t = (\mathrm{infeasSystemMatrix}\,Q\,s\,y)^{-1}$. -/
noncomputable def infeasInvOperator (Q : StageQModel n m l) (s y : Fin l → ℝ) :
    Matrix (Fin m ⊕ (Fin l ⊕ Fin l)) (Fin m ⊕ (Fin l ⊕ Fin l)) ℝ := (infeasSystemMatrix Q s y)⁻¹

/-- Backward gains $(\alpha_t, \beta_t, \eta_t, \theta_t, \chi_t, \zeta_t)$ solving
`\eqref{infeas:coefficients}`. -/
noncomputable def infeasCoeffsOfQ (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ) :
    InfeasBackwardCoeffs n m l :=
  let P := infeasInvOperator Q s y; let v := -(P *ᵥ Sum.elim Q.Qu (Sum.elim rp rd))
  let M := -(P * Matrix.fromRows Q.Qux (Matrix.fromRows Q.Qsx (0 : Matrix (Fin l) _ _)))
  { alpha := fun j ↦ v (.inl j), beta := Matrix.of fun j i ↦ M (.inl j) i
    eta := fun a ↦ v (.inr (.inl a)), theta := Matrix.of fun a i ↦ M (.inr (.inl a)) i
    chi := fun a ↦ v (.inr (.inr a)), zeta := Matrix.of fun a i ↦ M (.inr (.inr a)) i }

/-- One backward-pass step $(V_x^{t+1}, V_{xx}^{t+1}) \mapsto (V_x^t, V_{xx}^t)$. -/
noncomputable def infeasValueStep (P : OptimalControlProblem n m l N) (μ : ℝ) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (s y : Fin l → ℝ) (Vnext : ValueModel n) : ValueModel n :=
  let Q := P.infeasStageQModel x u s Vnext.1 Vnext.2
  let rp := P.primalResidual x u y; let rd := dualResidual μ s y
  let H := infeasHatQOfQ Q s y (infeasElimResidual s rp rd); let C := infeasCoeffsOfQ Q s y rp rd
  (H.hatQx + H.hatQxu *ᵥ C.alpha, H.hatQxx + H.hatQxu * C.beta)

/-- Backward value-function recursion $V^t(w) = (V_x^t, V_{xx}^t)$ across $t = N, \ldots, 0$. -/
noncomputable def infeasValueModel (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : InfeasTuple n m l N) : Fin (N + 1) → ValueModel n :=
  finBackwardRec (gradVec P.p (w.x (Fin.last N)), hessianMat P.p (w.x (Fin.last N)))
    (fun t Vnext ↦ P.infeasValueStep μ (w.x t.castSucc) (w.u t) (w.s t) (w.y t) Vnext)
@[simp] theorem infeasValueModel_last (P : OptimalControlProblem n m l N) (μ w) :
    P.infeasValueModel μ w (Fin.last N) = (gradVec P.p (w.x (Fin.last N)),
      hessianMat P.p (w.x (Fin.last N))) := finBackwardRec_last _ _
@[simp] theorem infeasValueModel_castSucc (P : OptimalControlProblem n m l N) (μ w) (t : Fin N) :
    P.infeasValueModel μ w t.castSucc = P.infeasValueStep μ (w.x t.castSucc) (w.u t) (w.s t)
      (w.y t) (P.infeasValueModel μ w t.succ) := finBackwardRec_castSucc _ _ t

/-- Stage $Q$-model at step $t \in \{0, \ldots, N-1\}$ along $w$. -/
noncomputable def infeasQ (P : OptimalControlProblem n m l N) (μ : ℝ) (w : InfeasTuple n m l N)
    (t : Fin N) : StageQModel n m l := P.infeasStageQModel (w.x t.castSucc) (w.u t) (w.s t)
  (P.infeasValueModel μ w t.succ).1 (P.infeasValueModel μ w t.succ).2

/-- Condensed $\hat Q^t$ along $w$ (`\eqref{hatQinfeas}`). -/
noncomputable def infeasHatQ (P : OptimalControlProblem n m l N) (μ : ℝ) (w : InfeasTuple n m l N)
    (t : Fin N) : InfeasHatQ n m := infeasHatQOfQ (P.infeasQ μ w t) (w.s t) (w.y t)
  (infeasElimResidual (w.s t) (P.primalResidual (w.x t.castSucc) (w.u t) (w.y t))
    (dualResidual μ (w.s t) (w.y t)))

/-- KKT inverse operator $P_t(w)$ from Lemma 2. -/
noncomputable def infeasOperator (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : InfeasTuple n m l N) (t : Fin N) :
    Matrix (Fin m ⊕ (Fin l ⊕ Fin l)) (Fin m ⊕ (Fin l ⊕ Fin l)) ℝ :=
  infeasInvOperator (P.infeasQ μ w t) (w.s t) (w.y t)

/-- Backward feedback gains $(\alpha_t, \beta_t, \eta_t, \theta_t, \chi_t, \zeta_t)$ along $w$. -/
noncomputable def infeasCoeffs (P : OptimalControlProblem n m l N) (μ : ℝ) (w : InfeasTuple n m l N)
    (t : Fin N) : InfeasBackwardCoeffs n m l := infeasCoeffsOfQ (P.infeasQ μ w t) (w.s t) (w.y t)
  (P.primalResidual (w.x t.castSucc) (w.u t) (w.y t)) (dualResidual μ (w.s t) (w.y t))

/-- Assumption 2 ( for Infeasible-IPDDP): $\hat Q_{uu}^t \succ 0$ for all $t$. -/
def SatisfiesAssumption2Infeas (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : InfeasTuple n m l N) : Prop := ∀ t : Fin N, (P.infeasHatQ μ w t).hatQuu.PosDef
theorem satisfiesAssumption2Infeas_def (P : OptimalControlProblem n m l N) (μ w) :
    P.SatisfiesAssumption2Infeas μ w = ∀ t, (P.infeasHatQ μ w t).hatQuu.PosDef := rfl
@[simp, grind =] theorem satisfiesAssumption2Infeas_iff (P : OptimalControlProblem n m l N)
    (μ w) : P.SatisfiesAssumption2Infeas μ w ↔ ∀ t, (P.infeasHatQ μ w t).hatQuu.PosDef := Iff.rfl

/-! ### 3. Block Schur Inversion, Reduced Equivalence, and Coefficient Identities -/

section InfeasibleAlgebra

private lemma sum_elim_neg {α β γ : Type*} [Neg γ] (a : α → γ) (b : β → γ) :
    -Sum.elim a b = Sum.elim (-a) (-b) := by ext (_ | _) <;> rfl
private lemma sum_elim_sub {α β γ : Type*} [Sub γ] (a₁ a₂ : α → γ) (b₁ b₂ : β → γ) :
    Sum.elim a₁ b₁ - Sum.elim a₂ b₂ = Sum.elim (a₁ - a₂) (b₁ - b₂) := by ext (_ | _) <;> rfl
private lemma sum_elim_eq_iff {α β γ : Type*} {a₁ a₂ : α → γ} {b₁ b₂ : β → γ} :
    Sum.elim a₁ b₁ = Sum.elim a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨funext fun x ↦ congr_fun h (.inl x), funext fun y ↦ congr_fun h (.inr y)⟩,
    fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
private lemma eq_inv_mulVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    {a b : Fin d → ℝ} (h : M *ᵥ a = b) : a = M⁻¹ *ᵥ b := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hM),
    Matrix.one_mulVec]
private lemma eq_inv_mul {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M)
    {A B : Matrix (Fin d) (Fin k) ℝ} (h : M * A = B) : A = M⁻¹ * B := by
  rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hM),
    Matrix.one_mul]
private lemma infeasLowerBlock_mul_inv (s : Fin l → ℝ) {y : Fin l → ℝ} (hy : VecLT 0 y) :
    let D := Matrix.fromBlocks (0 : Matrix (Fin l) (Fin l) ℝ) 1 (diagMat y) (diagMat s)
    let Di := Matrix.fromBlocks (-(diagMat y)⁻¹ * diagMat s) (diagMat y)⁻¹ 1 0
    D * Di = 1 ∧ Di * D = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hy.isUnit_diagMat_of_pos
  constructor <;> rw [Matrix.fromBlocks_multiply] <;> simp [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, ← Matrix.fromBlocks_one]

/-- When $y > 0$, $D = \begin{bmatrix} 0 & I \\ Y & S \end{bmatrix}$ is invertible. -/
theorem isUnit_infeasLowerBlock (s : Fin l → ℝ) {y : Fin l → ℝ} (hy : VecLT 0 y) :
    IsUnit (Matrix.fromBlocks (0 : Matrix (Fin l) (Fin l) ℝ) 1 (diagMat y) (diagMat s)) :=
  let ⟨hr, hl⟩ := infeasLowerBlock_mul_inv s hy; ⟨⟨_, _, hr, hl⟩, rfl⟩

/-- Explicit inverse of $D = \begin{bmatrix} 0 & I \\ Y & S \end{bmatrix}$ for $y > 0$. -/
theorem inv_infeasLowerBlock (s : Fin l → ℝ) {y : Fin l → ℝ} (hy : VecLT 0 y) :
    (Matrix.fromBlocks (0 : Matrix (Fin l) (Fin l) ℝ) 1 (diagMat y) (diagMat s))⁻¹ =
      Matrix.fromBlocks (-(diagMat y)⁻¹ * diagMat s) (diagMat y)⁻¹ 1 0 :=
  Matrix.inv_eq_right_inv (infeasLowerBlock_mul_inv s hy).1

/-- Schur complement of `infeasSystemMatrix` equals `(infeasHatQOfQ Q s y rhat).hatQuu`. -/
theorem infeasSystemMatrix_schur_eq (Q : StageQModel n m l) (s : Fin l → ℝ) {y : Fin l → ℝ}
    (hy : VecLT 0 y) (rhat : Fin l → ℝ) : Q.Quu - Matrix.fromCols Q.Qus 0 *
      (Matrix.fromBlocks (0 : Matrix (Fin l) (Fin l) ℝ) 1 (diagMat y) (diagMat s))⁻¹ *
      Matrix.fromRows Q.Qsu 0 = (infeasHatQOfQ Q s y rhat).hatQuu := by
  rw [inv_infeasLowerBlock s hy, show Matrix.fromCols Q.Qus (0 : Matrix (Fin m) (Fin l) ℝ) *
      Matrix.fromBlocks (-(diagMat y)⁻¹ * diagMat s) (diagMat y)⁻¹ 1 0 =
      Matrix.fromCols (-(Q.Qus * (diagMat y)⁻¹ * diagMat s)) (Q.Qus * (diagMat y)⁻¹) by
    ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_assoc],
    Matrix.fromCols_mul_fromRows]
  simp [Matrix.neg_mul, infeasHatQOfQ, Matrix.mul_assoc]

/-- Under $y > 0$ and $\hat Q_{uu} \succ 0$, `infeasSystemMatrix` is invertible. -/
theorem isUnit_infeasSystemMatrix (Q : StageQModel n m l) {s y rhat : Fin l → ℝ}
    (hy : VecLT 0 y) (hhat : (infeasHatQOfQ Q s y rhat).hatQuu.PosDef) :
    IsUnit (infeasSystemMatrix Q s y) :=
  isUnit_fromBlocks_of_schur (isUnit_infeasLowerBlock s hy)
    (by rw [infeasSystemMatrix_schur_eq Q s hy rhat]; exact hhat.isUnit)

/-- Under $y > 0$ and $\hat Q_{uu} \succ 0$, `infeasReducedMatrix` is invertible. -/
theorem isUnit_infeasReducedMatrix (Q : StageQModel n m l) {s y rhat : Fin l → ℝ}
    (hy : VecLT 0 y) (hhat : (infeasHatQOfQ Q s y rhat).hatQuu.PosDef) :
    IsUnit (infeasReducedMatrix Q s y) := by
  have hnegY : (-diagMat y)⁻¹ = -(diagMat y)⁻¹ := Matrix.inv_eq_right_inv (by rw [Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 hy.isUnit_diagMat_of_pos)])
  exact isUnit_fromBlocks_of_schur hy.isUnit_diagMat_of_pos.neg <| by
    rw [show Q.Quu - Q.Qus * (-diagMat y)⁻¹ * (diagMat s * Q.Qsu) =
      (infeasHatQOfQ Q s y rhat).hatQuu by
        simp [hnegY, infeasHatQOfQ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]]
    exact hhat.isUnit

private lemma infeasSystemMatrix_mulVec_elim (Q : StageQModel n m l) (s y du ds dy) :
    infeasSystemMatrix Q s y *ᵥ Sum.elim du (Sum.elim ds dy) = Sum.elim (Q.Quu *ᵥ du + Q.Qus *ᵥ ds)
      (Sum.elim (Q.Qsu *ᵥ du + dy) (diagMat y *ᵥ ds + diagMat s *ᵥ dy)) := by
  rw [infeasSystemMatrix, fromBlocks_mulVec_sum_elim, Matrix.fromCols_mulVec_sumElim,
    Matrix.zero_mulVec, add_zero, Matrix.fromRows_mulVec, Matrix.zero_mulVec,
    fromBlocks_mulVec_sum_elim, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]
  ext (_ | (_ | _)) <;> simp
private lemma infeasSystemMatrix_mul_fromRows (Q : StageQModel n m l) (s y : Fin l → ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (T Z : Matrix (Fin l) (Fin n) ℝ) : infeasSystemMatrix Q s y *
      Matrix.fromRows B (Matrix.fromRows T Z) = Matrix.fromRows (Q.Quu * B + Q.Qus * T)
      (Matrix.fromRows (Q.Qsu * B + Z) (diagMat y * T + diagMat s * Z)) := by
  ext (_ | (_ | _)) _ <;>
    simp [infeasSystemMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Equivalence between `\eqref{infeas:sys}` and the reduced $2 \times 2$ system after eliminating
$\delta y = -r_t^p - Q_{su}\delta u - Q_{sx}\delta x$. -/
theorem infeasSystemMatrix_mulVec_iff_reduced (Q : StageQModel n m l) (s y rp rd dx du ds dy) :
    infeasSystemMatrix Q s y *ᵥ Sum.elim du (Sum.elim ds dy) = -Sum.elim Q.Qu (Sum.elim rp rd) -
        Matrix.fromRows Q.Qux (Matrix.fromRows Q.Qsx 0) *ᵥ dx ↔
      dy = -rp - Q.Qsu *ᵥ du - Q.Qsx *ᵥ dx ∧ infeasReducedMatrix Q s y *ᵥ Sum.elim du ds =
        -Sum.elim Q.Qu (infeasElimResidual s rp rd) -
          Matrix.fromRows Q.Qux (diagMat s * Q.Qsx) *ᵥ dx := by
  rw [infeasSystemMatrix_mulVec_elim, infeasReducedMatrix, fromBlocks_mulVec_sum_elim]
  simp only [Matrix.fromRows_mulVec, Matrix.zero_mulVec, sum_elim_neg, sum_elim_sub,
    sum_elim_eq_iff]
  have hid (a : Fin l) : (diagMat y *ᵥ ds + diagMat s *ᵥ (-rp - Q.Qsu *ᵥ du - Q.Qsx *ᵥ dx)) a -
      (-rd - (0 : Fin l → ℝ)) a = -(((diagMat s * Q.Qsu) *ᵥ du + (-diagMat y) *ᵥ ds) a -
        (-infeasElimResidual s rp rd - (diagMat s * Q.Qsx) *ᵥ dx) a) := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Matrix.mulVec_sub,
      Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec, diagMat_mulVec,
      hadamardProd_apply, infeasElimResidual_apply]; ring
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨hdy, h1, h2⟩ ↦ ⟨h1,
    (by rw [hdy]; ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring),
    funext fun a ↦ by have := congr_fun h2 a; rw [hdy]; linarith [hid a]⟩⟩
  have hdy : dy = -rp - Q.Qsu *ᵥ du - Q.Qsx *ᵥ dx := funext fun a ↦ by
    have h := congr_fun h2 a; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h ⊢; linarith
  exact ⟨hdy, h1, funext fun a ↦ by have := congr_fun h3 a; rw [hdy] at this; linarith [hid a]⟩

private lemma infeasCoeffsOfQ_solVec_eq (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) : let C := infeasCoeffsOfQ Q s y rp rd
    infeasSystemMatrix Q s y *ᵥ Sum.elim C.alpha (Sum.elim C.eta C.chi) =
      -Sum.elim Q.Qu (Sum.elim rp rd) := by
  intro C; rw [show Sum.elim C.alpha (Sum.elim C.eta C.chi) = -((infeasSystemMatrix Q s y)⁻¹ *ᵥ
    Sum.elim Q.Qu (Sum.elim rp rd)) from by ext (_ | (_ | _)) <;> rfl, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
    Matrix.one_mulVec]
private lemma infeasCoeffsOfQ_solMat_eq (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) : let C := infeasCoeffsOfQ Q s y rp rd
    infeasSystemMatrix Q s y * Matrix.fromRows C.beta (Matrix.fromRows C.theta C.zeta) =
      -Matrix.fromRows Q.Qux (Matrix.fromRows Q.Qsx 0) := by
  intro C; rw [show Matrix.fromRows C.beta (Matrix.fromRows C.theta C.zeta) = -((infeasSystemMatrix
    Q s y)⁻¹ * Matrix.fromRows Q.Qux (Matrix.fromRows Q.Qsx 0)) from by ext (_ | (_ | _)) _ <;>
    rfl, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 hunit), Matrix.one_mul]
private lemma infeasCoeffsOfQ_vec_rows (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) : let C := infeasCoeffsOfQ Q s y rp rd
    (Q.Quu *ᵥ C.alpha + Q.Qus *ᵥ C.eta = -Q.Qu) ∧ (Q.Qsu *ᵥ C.alpha + C.chi = -rp) ∧
      (diagMat y *ᵥ C.eta + diagMat s *ᵥ C.chi = -rd) := by
  have h := infeasCoeffsOfQ_solVec_eq Q s y rp rd hunit; dsimp only at h
  rw [infeasSystemMatrix_mulVec_elim] at h; simp only [sum_elim_neg, sum_elim_eq_iff] at h; exact h
private lemma infeasCoeffsOfQ_mat_rows (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) : let C := infeasCoeffsOfQ Q s y rp rd
    (Q.Quu * C.beta + Q.Qus * C.theta = -Q.Qux) ∧ (Q.Qsu * C.beta + C.zeta = -Q.Qsx) ∧
      (diagMat y * C.theta + diagMat s * C.zeta = 0) := by
  have h := infeasCoeffsOfQ_solMat_eq Q s y rp rd hunit; dsimp only at h
  rw [infeasSystemMatrix_mul_fromRows, Matrix.fromRows_neg, Matrix.fromRows_neg, neg_zero,
    Matrix.fromRows_ext_iff, Matrix.fromRows_ext_iff] at h; exact h

/-- The backward-pass gains solve `\eqref{infeas:sys}` for every state perturbation $\delta x$.
-/
theorem infeasSystemMatrix_mulVec_coeffs (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) (dx : Fin n → ℝ) :
    let C := infeasCoeffsOfQ Q s y rp rd
    infeasSystemMatrix Q s y *ᵥ Sum.elim (C.alpha + C.beta *ᵥ dx)
        (Sum.elim (C.eta + C.theta *ᵥ dx) (C.chi + C.zeta *ᵥ dx)) =
      -Sum.elim Q.Qu (Sum.elim rp rd) - Matrix.fromRows Q.Qux (Matrix.fromRows Q.Qsx 0) *ᵥ dx := by
  intro C; rw [show Sum.elim (C.alpha + C.beta *ᵥ dx) (Sum.elim (C.eta + C.theta *ᵥ dx)
      (C.chi + C.zeta *ᵥ dx)) = Sum.elim C.alpha (Sum.elim C.eta C.chi) + Matrix.fromRows C.beta
      (Matrix.fromRows C.theta C.zeta) *ᵥ dx from by ext (_ | (_ | _)) <;> simp, Matrix.mulVec_add,
    infeasCoeffsOfQ_solVec_eq Q s y rp rd hunit, Matrix.mulVec_mulVec,
    infeasCoeffsOfQ_solMat_eq Q s y rp rd hunit, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Explicit formula $\chi_t = -r_t^p - Q_{su}^t \alpha_t$. -/
theorem infeasCoeffsOfQ_chi_eq (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) :
    (infeasCoeffsOfQ Q s y rp rd).chi = -rp - Q.Qsu *ᵥ (infeasCoeffsOfQ Q s y rp rd).alpha :=
  eq_sub_of_add_eq' (infeasCoeffsOfQ_vec_rows Q s y rp rd hunit).2.1
/-- Explicit formula $\eta_t = Y_t^{-1} (\hat r_t + S_t Q_{su}^t \alpha_t)$. -/
theorem infeasCoeffsOfQ_eta_eq (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ) (hy : VecLT 0 y)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) : (infeasCoeffsOfQ Q s y rp rd).eta =
      (diagMat y)⁻¹ *ᵥ (infeasElimResidual s rp rd +
        (diagMat s * Q.Qsu) *ᵥ (infeasCoeffsOfQ Q s y rp rd).alpha) := by
  have h3 := (infeasCoeffsOfQ_vec_rows Q s y rp rd hunit).2.2
  rw [infeasCoeffsOfQ_chi_eq Q s y rp rd hunit] at h3
  refine eq_inv_mulVec hy.isUnit_diagMat_of_pos <| funext fun a ↦ ?_
  have ha := congr_fun h3 a; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.mulVec_sub,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, diagMat_mulVec, hadamardProd_apply,
    infeasElimResidual_apply] at ha ⊢; linarith
/-- Explicit formula $\alpha_t = -(\hat Q_{uu}^t)^{-1} \hat Q_u^t$. -/
theorem infeasCoeffsOfQ_alpha_eq (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hy : VecLT 0 y) (hhat : (infeasHatQOfQ Q s y (infeasElimResidual s rp rd)).hatQuu.PosDef) :
    let H := infeasHatQOfQ Q s y (infeasElimResidual s rp rd)
    (infeasCoeffsOfQ Q s y rp rd).alpha = -H.hatQuu⁻¹ *ᵥ H.hatQu := by
  intro H; have hunit := isUnit_infeasSystemMatrix Q hy hhat
  have hrow1 := (infeasCoeffsOfQ_vec_rows Q s y rp rd hunit).1
  rw [infeasCoeffsOfQ_eta_eq Q s y rp rd hy hunit] at hrow1
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_neg]
  refine eq_inv_mulVec hhat.isUnit <| funext fun j ↦ ?_; have hj := congr_fun hrow1 j
  simp only [H, infeasHatQOfQ, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Pi.add_apply, Pi.neg_apply] at hj ⊢; linarith
/-- Explicit formula $\zeta_t = -Q_{sx}^t - Q_{su}^t \beta_t$. -/
theorem infeasCoeffsOfQ_zeta_eq (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) :
    (infeasCoeffsOfQ Q s y rp rd).zeta = -Q.Qsx - Q.Qsu * (infeasCoeffsOfQ Q s y rp rd).beta :=
  eq_sub_of_add_eq' (infeasCoeffsOfQ_mat_rows Q s y rp rd hunit).2.1
/-- Explicit formula $\theta_t = Y_t^{-1} (S_t Q_{sx}^t + S_t Q_{su}^t \beta_t)$. -/
theorem infeasCoeffsOfQ_theta_eq (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ) (hy : VecLT 0 y)
    (hunit : IsUnit (infeasSystemMatrix Q s y)) : (infeasCoeffsOfQ Q s y rp rd).theta =
      (diagMat y)⁻¹ * (diagMat s * Q.Qsx +
        diagMat s * Q.Qsu * (infeasCoeffsOfQ Q s y rp rd).beta) := by
  have h3 := (infeasCoeffsOfQ_mat_rows Q s y rp rd hunit).2.2
  rw [infeasCoeffsOfQ_zeta_eq Q s y rp rd hunit] at h3
  refine eq_inv_mul hy.isUnit_diagMat_of_pos ?_; ext a i; have hai := congr_fun (congr_fun h3 a) i
  simp only [Matrix.add_apply, Matrix.mul_sub, Matrix.mul_neg, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.zero_apply, Matrix.mul_assoc] at hai ⊢; linarith
private lemma infeasHatQ_hatQux_eq (Q : StageQModel n m l) (s : Fin l → ℝ) {y : Fin l → ℝ}
    (hy : VecLT 0 y) (rhat : Fin l → ℝ) :
    (infeasHatQOfQ Q s y rhat).hatQux = Q.Qux + Q.Qus * (diagMat y)⁻¹ * diagMat s * Q.Qsx := by
  rw [InfeasHatQ.hatQux_def]; change (Q.Qxu + Q.Qxs * (diagMat y)⁻¹ * diagMat s * Q.Qsu)ᵀ = _
  rw [StageQModel.Qxs_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, diagMat_transpose, isSymm_inv_diagMat y, Matrix.transpose_transpose,
    ← StageQModel.Qux_def, ← StageQModel.Qus_def, ← Matrix.mul_assoc (diagMat s) (diagMat y)⁻¹,
    inv_diagMat (fun i ↦ (hy i).ne'), diagMat_mul_diagMat, hadamardProd_comm,
    ← diagMat_mul_diagMat, ← inv_diagMat (fun i ↦ (hy i).ne')]
  simp only [Matrix.mul_assoc]
/-- Explicit formula $\beta_t = -(\hat Q_{uu}^t)^{-1} \hat Q_{ux}^t$. -/
theorem infeasCoeffsOfQ_beta_eq (Q : StageQModel n m l) (s y rp rd : Fin l → ℝ)
    (hy : VecLT 0 y) (hhat : (infeasHatQOfQ Q s y (infeasElimResidual s rp rd)).hatQuu.PosDef) :
    let H := infeasHatQOfQ Q s y (infeasElimResidual s rp rd)
    (infeasCoeffsOfQ Q s y rp rd).beta = -H.hatQuu⁻¹ * H.hatQux := by
  intro H; have hunit := isUnit_infeasSystemMatrix Q hy hhat
  have hrow1 := (infeasCoeffsOfQ_mat_rows Q s y rp rd hunit).1
  rw [infeasCoeffsOfQ_theta_eq Q s y rp rd hy hunit] at hrow1
  rw [Matrix.neg_mul, ← Matrix.mul_neg]; refine eq_inv_mul hhat.isUnit ?_; ext j i
  change ((Q.Quu + Q.Qus * (diagMat y)⁻¹ * diagMat s * Q.Qsu) *
    (infeasCoeffsOfQ Q s y rp rd).beta) j i = (-H.hatQux) j i
  rw [infeasHatQ_hatQux_eq Q s hy]; have hji := congr_fun (congr_fun hrow1 j) i
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.add_apply,
    Matrix.neg_apply] at hji ⊢; linarith

/-- Value-gradient identity $V_x^t = Q_x^t + Q_{xu}^t \alpha_t + Q_{xs}^t \eta_t$. -/
theorem infeasValueModel_fst_eq_Q_coeffs (P : OptimalControlProblem n m l N) (μ : ℝ)
    {w : InfeasTuple n m l N} (t : Fin N) (hy : VecLT 0 (w.y t))
    (hhat : (P.infeasHatQ μ w t).hatQuu.PosDef) : (P.infeasValueModel μ w t.castSucc).1 =
      (P.infeasQ μ w t).Qx + (P.infeasQ μ w t).Qxu *ᵥ (P.infeasCoeffs μ w t).alpha +
        (P.infeasQ μ w t).Qxs *ᵥ (P.infeasCoeffs μ w t).eta := by
  rw [infeasValueModel_castSucc]; dsimp only [infeasValueStep]
  rw [← infeasQ, infeasCoeffs, infeasCoeffsOfQ_eta_eq (P.infeasQ μ w t) (w.s t) (w.y t) _ _ hy
    (isUnit_infeasSystemMatrix (P.infeasQ μ w t) hy hhat)]
  simp only [infeasHatQOfQ, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]; abel
/-- Value-Hessian identity $V_{xx}^t = Q_{xx}^t + Q_{xu}^t \beta_t + Q_{xs}^t \theta_t$. -/
theorem infeasValueModel_snd_eq_Q_coeffs (P : OptimalControlProblem n m l N) (μ : ℝ)
    {w : InfeasTuple n m l N} (t : Fin N) (hy : VecLT 0 (w.y t))
    (hhat : (P.infeasHatQ μ w t).hatQuu.PosDef) : (P.infeasValueModel μ w t.castSucc).2 =
      (P.infeasQ μ w t).Qxx + (P.infeasQ μ w t).Qxu * (P.infeasCoeffs μ w t).beta +
        (P.infeasQ μ w t).Qxs * (P.infeasCoeffs μ w t).theta := by
  rw [infeasValueModel_castSucc]; dsimp only [infeasValueStep]
  rw [← infeasQ, infeasCoeffs, infeasCoeffsOfQ_theta_eq (P.infeasQ μ w t) (w.s t) (w.y t) _ _ hy
    (isUnit_infeasSystemMatrix (P.infeasQ μ w t) hy hhat)]
  simp only [infeasHatQOfQ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

private lemma isSymm_tensorContract {k d : ℕ} (v : Fin k → ℝ)
    (T : Fin k → Matrix (Fin d) (Fin d) ℝ) (hT : ∀ a, (T a).IsSymm) :
    (tensorContract v T).IsSymm := by
  change (tensorContract v T)ᵀ = _; rw [tensorContract_transpose]; congr 1; exact funext hT
private lemma isSymm_transpose_mul_mul {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    {V : Matrix (Fin a) (Fin a) ℝ} (hV : V.IsSymm) : (Aᵀ * V * A).IsSymm := by
  change (Aᵀ * V * A)ᵀ = _; rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hV, Matrix.mul_assoc]

/-- Under $C^2$, strict dual feasibility, and Assumption 2, $V_{xx}^t$ is
symmetric for all $t \in \{0, \ldots, N\}$. -/
theorem infeasValueModel_snd_isSymm (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {w : InfeasTuple n m l N} (hw : P.IsStrictDualFeasible w)
    (has : P.SatisfiesAssumption2Infeas μ w) :
    ∀ t : Fin (N + 1), (P.infeasValueModel μ w t).2.IsSymm := by
  refine fin_backward_induction (N := N)
    (by rw [infeasValueModel_last]; exact hessianMat_isSymm hP.2.2.2.contDiffAt) fun t ih ↦ ?_
  rw [infeasValueModel_castSucc]
  have hQxx : (P.infeasQ μ w t).Qxx.IsSymm := by
    rw [infeasQ, infeasStageQModel, P.stageLagrangianXX_eq hP]
    exact (((partialHessXX_isSymm hP.2.2.1.contDiffAt).add (isSymm_tensorContract _ _ fun a ↦
      partialHessXX_isSymm (contDiff_component hP.2.1 a).contDiffAt)).add (isSymm_transpose_mul_mul
      _ ih)).add (isSymm_tensorContract _ _ fun a ↦
        partialHessXX_isSymm (contDiff_component hP.1 a).contDiffAt)
  have hhatQxx : (P.infeasHatQ μ w t).hatQxx.IsSymm := by
    have hdiag : ((diagMat (w.y t))⁻¹ * diagMat (w.s t)).IsSymm := by
      rw [inv_diagMat (fun i ↦ (hw.2.1 t i).ne'), diagMat_mul_diagMat]; exact isSymm_diagMat _
    refine hQxx.add ?_; rw [StageQModel.Qxs_def, Matrix.mul_assoc ((P.infeasQ μ w t).Qsx)ᵀ,
      Matrix.mul_assoc ((P.infeasQ μ w t).Qsx)ᵀ, ← Matrix.mul_assoc]
    exact isSymm_transpose_mul_mul (P.infeasQ μ w t).Qsx hdiag
  have hbeta := infeasCoeffsOfQ_beta_eq (P.infeasQ μ w t) (w.s t) (w.y t) (P.primalResidual
    (w.x t.castSucc) (w.u t) (w.y t)) (dualResidual μ (w.s t) (w.y t)) (hw.2.1 t) (has t)
  have hinv : ((P.infeasHatQ μ w t).hatQuu⁻¹).IsSymm := by
    change ((P.infeasHatQ μ w t).hatQuu⁻¹)ᵀ = _; rw [Matrix.transpose_nonsing_inv,
      ((posDef_iff_isSymm_and_dotProduct_mulVec_pos _).1 (has t)).1]
  dsimp only [infeasValueStep]; rw [← infeasQ, hbeta, ← infeasHatQ, InfeasHatQ.hatQux_def,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  exact hhatQxx.add <| by simpa [Matrix.transpose_transpose] using
    (isSymm_transpose_mul_mul ((P.infeasHatQ μ w t).hatQxuᵀ) hinv).neg

end InfeasibleAlgebra

/-! ### 4. Infeasible Forward Pass and Stationarity Map (`\eqref{infeas:iter}`) -/

/-- Control update $\phi_t(x, \gamma) = u_t + \gamma \alpha_t + \beta_t (x - x_t)$. -/
def infeasControlPolicy (x_t : Fin n → ℝ) (u_t : Fin m → ℝ) (C : InfeasBackwardCoeffs n m l)
    (γ : ℝ) (x : Fin n → ℝ) : Fin m → ℝ := u_t + γ • C.alpha + C.beta *ᵥ (x - x_t)
/-- Dual update $\psi_t(x, \gamma) = s_t + \gamma \eta_t + \theta_t (x - x_t)$. -/
def infeasDualPolicy (x_t : Fin n → ℝ) (s_t : Fin l → ℝ) (C : InfeasBackwardCoeffs n m l)
    (γ : ℝ) (x : Fin n → ℝ) : Fin l → ℝ := s_t + γ • C.eta + C.theta *ᵥ (x - x_t)
/-- Slack update $\xi_t(x, \gamma) = y_t + \gamma \chi_t + \zeta_t (x - x_t)$. -/
def infeasSlackPolicy (x_t : Fin n → ℝ) (y_t : Fin l → ℝ) (C : InfeasBackwardCoeffs n m l)
    (γ : ℝ) (x : Fin n → ℝ) : Fin l → ℝ := y_t + γ • C.chi + C.zeta *ᵥ (x - x_t)

/-- Forward-pass state rollout `\eqref{infeas:iter}` with step length $\gamma$. -/
noncomputable def infeasForwardStatesWithStep (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : InfeasTuple n m l N) (γ : ℝ) : Fin (N + 1) → Fin n → ℝ :=
  finForwardRec (w.x 0) fun t xplus ↦
    P.f xplus (infeasControlPolicy (w.x t.castSucc) (w.u t) (P.infeasCoeffs μ w t) γ xplus)
@[simp] theorem infeasForwardStatesWithStep_zero (P : OptimalControlProblem n m l N) (μ w γ) :
    P.infeasForwardStatesWithStep μ w γ 0 = w.x 0 := finForwardRec_zero _ _
@[simp] theorem infeasForwardStatesWithStep_succ (P : OptimalControlProblem n m l N) (μ w γ t) :
    P.infeasForwardStatesWithStep μ w γ t.succ =
      P.f (P.infeasForwardStatesWithStep μ w γ t.castSucc) (infeasControlPolicy (w.x t.castSucc)
        (w.u t) (P.infeasCoeffs μ w t) γ (P.infeasForwardStatesWithStep μ w γ t.castSucc)) :=
  finForwardRec_succ _ _ t

/-- Full Infeasible-IPDDP forward pass with step length $\gamma$. -/
noncomputable def infeasForwardPassWithStep (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : InfeasTuple n m l N) (γ : ℝ) : InfeasTuple n m l N :=
  let xp := P.infeasForwardStatesWithStep μ w γ; let C := fun t ↦ P.infeasCoeffs μ w t
  (xp, fun t ↦ infeasControlPolicy (w.x t.castSucc) (w.u t) (C t) γ (xp t.castSucc),
    fun t ↦ infeasDualPolicy (w.x t.castSucc) (w.s t) (C t) γ (xp t.castSucc),
    fun t ↦ infeasSlackPolicy (w.x t.castSucc) (w.y t) (C t) γ (xp t.castSucc))

/-- Undamped ($\gamma = 1$) Infeasible-IPDDP forward pass `\eqref{infeas:iter}`. -/
noncomputable def infeasForwardPass (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : InfeasTuple n m l N) : InfeasTuple n m l N := P.infeasForwardPassWithStep μ w 1

/-- Exact forward-pass equations `\eqref{infeas:iter}` at $\gamma = 1$. -/
theorem infeasForwardPass_eq (P : OptimalControlProblem n m l N) (μ w) :
    let wp := P.infeasForwardPass μ w; wp.x 0 = w.x 0 ∧
      (∀ t, wp.u t = infeasControlPolicy (w.x t.castSucc) (w.u t)
        (P.infeasCoeffs μ w t) 1 (wp.x t.castSucc)) ∧
      (∀ t, wp.s t = infeasDualPolicy (w.x t.castSucc) (w.s t)
        (P.infeasCoeffs μ w t) 1 (wp.x t.castSucc)) ∧
      (∀ t, wp.y t = infeasSlackPolicy (w.x t.castSucc) (w.y t)
        (P.infeasCoeffs μ w t) 1 (wp.x t.castSucc)) ∧ P.IsDynamicallyFeasible wp.x wp.u :=
  ⟨P.infeasForwardStatesWithStep_zero μ w 1, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun t ↦ P.infeasForwardStatesWithStep_succ μ w 1 t⟩

/-- Infeasible stationarity map $F(w, \mu) = (Q_u^0, \ldots, r_0^p, \ldots, r_0^d, \ldots)$. -/
noncomputable def infeasStationarityMap (P : OptimalControlProblem n m l N) (μ : ℝ)
    (w : InfeasTuple n m l N) : (Fin N → Fin m → ℝ) × (Fin N → Fin l → ℝ) × (Fin N → Fin l → ℝ) :=
  (fun t ↦ (P.infeasQ μ w t).Qu, fun t ↦ P.primalResidual (w.x t.castSucc) (w.u t) (w.y t),
    fun t ↦ dualResidual μ (w.s t) (w.y t))
theorem infeasStationarityMap_eq_zero_iff (P : OptimalControlProblem n m l N) (μ w) :
    P.infeasStationarityMap μ w = 0 ↔ (∀ t, (P.infeasQ μ w t).Qu = 0) ∧
      (∀ t, P.primalResidual (w.x t.castSucc) (w.u t) (w.y t) = 0) ∧
      (∀ t, dualResidual μ (w.s t) (w.y t) = 0) := by
  simp [infeasStationarityMap, Prod.ext_iff, funext_iff]

/-! ### 5. Lemma 2 and Corollary 1 -/

section InfeasibleTheory

private lemma cAt_mMulVec {X α β : Type*} [TopologicalSpace X] [Fintype β]
    {A : X → Matrix α β ℝ} {v : X → β → ℝ} {x₀ : X} (hA : ContinuousAt A x₀)
    (hv : ContinuousAt v x₀) : ContinuousAt (fun x ↦ A x *ᵥ v x) x₀ :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hA.prodMk hv)
private lemma cAt_mMul {X α β γ : Type*} [TopologicalSpace X] [Fintype β]
    {A : X → Matrix α β ℝ} {B : X → Matrix β γ ℝ} {x₀ : X} (hA : ContinuousAt A x₀)
    (hB : ContinuousAt B x₀) : ContinuousAt (fun x ↦ A x * B x) x₀ :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hA.prodMk hB)
private lemma cAt_mTrans {X α β : Type*} [TopologicalSpace X] {M : X → Matrix α β ℝ} {x₀ : X}
    (hM : ContinuousAt M x₀) : ContinuousAt (fun x ↦ (M x)ᵀ) x₀ :=
  continuous_id.matrix_transpose.continuousAt.comp hM
private lemma cAt_diag {X : Type*} [TopologicalSpace X] {k : ℕ} {v : X → Fin k → ℝ} {x₀ : X}
    (hv : ContinuousAt v x₀) : ContinuousAt (fun x ↦ diagMat (v x)) x₀ := by
  simp_rw [diagMat_def]; exact continuous_id.matrix_diagonal.continuousAt.comp hv
private lemma cAt_e {X α β : Type*} [TopologicalSpace X] {M : X → Matrix α β ℝ} {x₀ : X}
    (h : ContinuousAt M x₀) (i j) : ContinuousAt (fun x ↦ M x i j) x₀ :=
  (continuous_id.matrix_elem i j).continuousAt.comp h
private lemma cAt_fromRows {X α β γ : Type*} [TopologicalSpace X]
    {A : X → Matrix α γ ℝ} {B : X → Matrix β γ ℝ} {x₀ : X} (hA : ContinuousAt A x₀)
    (hB : ContinuousAt B x₀) : ContinuousAt (fun x ↦ Matrix.fromRows (A x) (B x)) x₀ :=
  continuousAt_pi.2 fun | .inl i => continuousAt_pi.1 hA i | .inr j => continuousAt_pi.1 hB j
private lemma cAt_se {X α β : Type*} [TopologicalSpace X] {a : X → α → ℝ} {b : X → β → ℝ}
    {x₀ : X} (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀) :
    ContinuousAt (fun x ↦ Sum.elim (a x) (b x)) x₀ :=
  continuousAt_pi.2 fun | .inl i => continuousAt_pi.1 ha i | .inr j => continuousAt_pi.1 hb j
private lemma cAt_fromBlocks {X α β γ δ : Type*} [TopologicalSpace X]
    {A : X → Matrix α γ ℝ} {B : X → Matrix α δ ℝ} {C : X → Matrix β γ ℝ} {D : X → Matrix β δ ℝ}
    {x₀ : X} (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) (hC : ContinuousAt C x₀)
    (hD : ContinuousAt D x₀) :
    ContinuousAt (fun x ↦ Matrix.fromBlocks (A x) (B x) (C x) (D x)) x₀ :=
  continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ by
    rcases i with i | i <;> rcases j with j | j <;>
      [exact cAt_e hA i j; exact cAt_e hB i j; exact cAt_e hC i j; exact cAt_e hD i j]

private lemma continuousAt_infeasStageQ_pieces {X : Type*} [TopologicalSpace X]
    (P : OptimalControlProblem n m l N) (hP : P.IsC2) {x : X → Fin n → ℝ} {u : X → Fin m → ℝ}
    {s : X → Fin l → ℝ} {Vx' : X → Fin n → ℝ} {Vxx' : X → Matrix (Fin n) (Fin n) ℝ} {w₀ : X}
    (hx : ContinuousAt x w₀) (hu : ContinuousAt u w₀) (hs : ContinuousAt s w₀)
    (hVx : ContinuousAt Vx' w₀) (hVxx : ContinuousAt Vxx' w₀) :
    let Q := fun w ↦ P.infeasStageQModel (x w) (u w) (s w) (Vx' w) (Vxx' w)
    ContinuousAt (fun w ↦ (Q w).Qsx) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Qsu) w₀ ∧
      ContinuousAt (fun w ↦ (Q w).Qx) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Qu) w₀ ∧
      ContinuousAt (fun w ↦ (Q w).Qxx) w₀ ∧ ContinuousAt (fun w ↦ (Q w).Quu) w₀ ∧
      ContinuousAt (fun w ↦ (Q w).Qxu) w₀ := by
  have hxu := hx.prodMk hu
  have hcx := (continuous_jacobianX hP.2.1).continuousAt.comp hxu
  have hcu := (continuous_jacobianU hP.2.1).continuousAt.comp hxu
  have hfx := (continuous_jacobianX hP.1).continuousAt.comp hxu
  have hfu := (continuous_jacobianU hP.1).continuousAt.comp hxu
  have hq1 := (hP.2.2.1.of_le one_le_two).differentiable one_ne_zero
  have hc1 := (hP.2.1.of_le one_le_two).differentiable one_ne_zero
  have htc {k a b : ℕ} {v : X → Fin k → ℝ} (hv : ContinuousAt v w₀)
      {T : Fin k → (Fin n → ℝ) → (Fin m → ℝ) → Matrix (Fin a) (Fin b) ℝ}
      (hT : ∀ c, Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ T c p.1 p.2)) :
      ContinuousAt (fun w ↦ tensorContract (v w) (fun c ↦ T c (x w) (u w))) w₀ := by
    refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
    simp_rw [tensorContract_apply]; exact tendsto_finsetSum _ fun c _ ↦
      ((continuous_apply c).continuousAt.comp hv).mul (cAt_e ((hT c).continuousAt.comp hxu) i j)
  refine ⟨hcx, hcu, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [infeasStageQModel, fun w ↦ P.stageLagrangianX_eq (s w) (hq1 (x w, u w))
      (hc1 (x w, u w))]
    exact (((continuous_partialGradX hP.2.2.1).continuousAt.comp hxu).add
      (cAt_mMulVec (cAt_mTrans hcx) hs)).add (cAt_mMulVec (cAt_mTrans hfx) hVx)
  · simp_rw [infeasStageQModel, fun w ↦ P.stageLagrangianU_eq (s w) (hq1 (x w, u w))
      (hc1 (x w, u w))]
    exact (((continuous_partialGradU hP.2.2.1).continuousAt.comp hxu).add
      (cAt_mMulVec (cAt_mTrans hcu) hs)).add (cAt_mMulVec (cAt_mTrans hfu) hVx)
  · simp_rw [infeasStageQModel, P.stageLagrangianXX_eq hP]
    exact (((continuous_partialHessXX hP.2.2.1).continuousAt.comp hxu).add (htc hs fun a ↦
      continuous_partialHessXX (contDiff_component hP.2.1 a))).add (cAt_mMul (cAt_mMul
      (cAt_mTrans hfx) hVxx) hfx) |>.add (htc hVx fun a ↦
      continuous_partialHessXX (contDiff_component hP.1 a))
  · simp_rw [infeasStageQModel, P.stageLagrangianUU_eq hP]
    exact (((continuous_partialHessUU hP.2.2.1).continuousAt.comp hxu).add (htc hs fun a ↦
      continuous_partialHessUU (contDiff_component hP.2.1 a))).add (cAt_mMul (cAt_mMul
      (cAt_mTrans hfu) hVxx) hfu) |>.add (htc hVx fun a ↦
      continuous_partialHessUU (contDiff_component hP.1 a))
  · simp_rw [infeasStageQModel, P.stageLagrangianXU_eq hP]
    exact (((continuous_partialHessXU hP.2.2.1).continuousAt.comp hxu).add (htc hs fun a ↦
      continuous_partialHessXU (contDiff_component hP.2.1 a))).add (cAt_mMul (cAt_mMul
      (cAt_mTrans hfx) hVxx) hfu) |>.add (htc hVx fun a ↦
      continuous_partialHessXU (contDiff_component hP.1 a))

private lemma continuousAt_infeasTuple_coords (w₀ : InfeasTuple n m l N) (t : Fin N) :
    ContinuousAt (fun w : InfeasTuple n m l N ↦ w.x t.castSucc) w₀ ∧
      ContinuousAt (fun w : InfeasTuple n m l N ↦ w.u t) w₀ ∧
      ContinuousAt (fun w : InfeasTuple n m l N ↦ w.s t) w₀ ∧
      ContinuousAt (fun w : InfeasTuple n m l N ↦ w.y t) w₀ := by
  simp_rw [InfeasTuple.x_def, InfeasTuple.u_def, InfeasTuple.s_def, InfeasTuple.y_def]
  exact ⟨((continuous_apply _).comp continuous_fst).continuousAt,
    ((continuous_apply _).comp continuous_snd.fst).continuousAt,
    ((continuous_apply _).comp continuous_snd.snd.fst).continuousAt,
    ((continuous_apply _).comp continuous_snd.snd.snd).continuousAt⟩

private lemma continuousAt_infeasOperator_of_Vnext (P : OptimalControlProblem n m l N) (μ : ℝ)
    (hP : P.IsC2) {w₀ : InfeasTuple n m l N} (hw : P.IsStrictDualFeasible w₀)
    (has : P.SatisfiesAssumption2Infeas μ w₀) (t : Fin N)
    (hV : ContinuousAt (fun w ↦ P.infeasValueModel μ w t.succ) w₀) :
    ContinuousAt (fun w ↦ P.infeasOperator μ w t) w₀ := by
  obtain ⟨hx_t, hu_t, hs_t, hy_t⟩ := continuousAt_infeasTuple_coords w₀ t
  obtain ⟨_, hQsu, _, _, _, hQuu, _⟩ := continuousAt_infeasStageQ_pieces P hP hx_t hu_t hs_t
    (continuous_fst.continuousAt.comp hV) (continuous_snd.continuousAt.comp hV)
  have hQus0 : ContinuousAt (fun w ↦ Matrix.fromCols (P.infeasQ μ w t).Qus
      (0 : Matrix (Fin m) (Fin l) ℝ)) w₀ := by
    convert cAt_mTrans (cAt_fromRows hQsu
      (continuousAt_const (y := (0 : Matrix (Fin l) (Fin m) ℝ)))) using 1
    ext w j (a | a) <;> simp [StageQModel.Qus_def, infeasQ]
  exact ContinuousAt.matrix_inv (cAt_fromBlocks hQuu hQus0 (cAt_fromRows hQsu continuousAt_const)
      (cAt_fromBlocks continuousAt_const continuousAt_const (cAt_diag hy_t) (cAt_diag hs_t)))
    (isUnit_infeasSystemMatrix (P.infeasQ μ w₀ t) (hw.2.1 t) (has t))

/-- Under $C^2$, strict dual feasibility at $w_0$, and Assumption 2,
$(V_x^t, V_{xx}^t)$ is continuous at $w_0$ for all $t \in \{0, \ldots, N\}$. -/
theorem continuousAt_infeasBackward (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {w₀ : InfeasTuple n m l N} (hw : P.IsStrictDualFeasible w₀)
    (has : P.SatisfiesAssumption2Infeas μ w₀) :
    ∀ t : Fin (N + 1), ContinuousAt (fun w ↦ P.infeasValueModel μ w t) w₀ := by
  refine fin_backward_induction (N := N) (by
    have hxN : ContinuousAt (fun w : InfeasTuple n m l N ↦ w.x (Fin.last N)) w₀ := by
      simp_rw [InfeasTuple.x_def]; exact ((continuous_apply _).comp continuous_fst).continuousAt
    simp_rw [infeasValueModel_last]; exact ((continuous_gradVec hP.2.2.2).continuousAt.comp
      hxN).prodMk ((continuous_hessianMat hP.2.2.2).continuousAt.comp hxN)) fun t hVnext ↦ ?_
  obtain ⟨hx_t, hu_t, hs_t, hy_t⟩ := continuousAt_infeasTuple_coords w₀ t
  obtain ⟨hQsx, hQsu, hQx, hQu, hQxx, _, hQxu⟩ := continuousAt_infeasStageQ_pieces P hP hx_t hu_t
    hs_t (continuous_fst.continuousAt.comp hVnext) (continuous_snd.continuousAt.comp hVnext)
  have hS := cAt_diag hs_t
  have hYinv := ContinuousAt.matrix_inv (cAt_diag hy_t) (hw.2.1 t).isUnit_diagMat_of_pos
  have hrp : ContinuousAt (fun w ↦ P.primalResidual (w.x t.castSucc) (w.u t) (w.y t)) w₀ :=
    (hP.2.1.continuous.continuousAt.comp (hx_t.prodMk hu_t)).add hy_t
  have hrd : ContinuousAt (fun w ↦ dualResidual μ (w.s t) (w.y t)) w₀ :=
    (cAt_mMulVec hS hy_t).sub continuousAt_const
  have hQxs : ContinuousAt (fun w ↦ (P.infeasQ μ w t).Qxs) w₀ := by
    simp_rw [StageQModel.Qxs_def]; exact cAt_mTrans hQsx
  have hP_cont := continuousAt_infeasOperator_of_Vnext P μ hP hw has t hVnext
  have halpha : ContinuousAt (fun w ↦ (P.infeasCoeffs μ w t).alpha) w₀ := continuousAt_pi.2 fun j ↦
    continuousAt_pi.1 (cAt_mMulVec hP_cont (cAt_se hQu (cAt_se hrp hrd))).neg (.inl j)
  have hbeta : ContinuousAt (fun w ↦ (P.infeasCoeffs μ w t).beta) w₀ :=
    continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun i ↦ cAt_e (cAt_mMul hP_cont (cAt_fromRows
      (by simp_rw [StageQModel.Qux_def]; exact cAt_mTrans hQxu) (cAt_fromRows hQsx
        (continuousAt_const (y := (0 : Matrix (Fin l) (Fin n) ℝ)))))).neg (.inl j) i
  have hM := cAt_mMul (cAt_mMul hQxs hYinv) hS; simp_rw [infeasValueModel_castSucc, infeasValueStep]
  exact ((hQx.add (cAt_mMulVec (cAt_mMul hQxs hYinv) ((cAt_mMulVec hS hrp).sub hrd))).add
    (cAt_mMulVec (hQxu.add (cAt_mMul hM hQsu)) halpha)).prodMk
    ((hQxx.add (cAt_mMul hM hQsx)).add (cAt_mMul (hQxu.add (cAt_mMul hM hQsu)) hbeta))

/-- **Lemma 2**: Under Assumption 2 and $C^2$, if $w$ is
strictly dual feasible, then for every $t \in \{0, \ldots, N-1\}$ the $3 \times 3$ KKT operator
$P_t(w)$ exists (`IsUnit`) and is continuous at $w$. -/
theorem infeasible_backward_continuity (P : OptimalControlProblem n m l N) (μ : ℝ) (hP : P.IsC2)
    {w₀ : InfeasTuple n m l N} (hw : P.IsStrictDualFeasible w₀)
    (has : P.SatisfiesAssumption2Infeas μ w₀) (t : Fin N) :
    IsUnit (infeasSystemMatrix (P.infeasQ μ w₀ t) (w₀.s t) (w₀.y t)) ∧
      ContinuousAt (fun w ↦ P.infeasOperator μ w t) w₀ :=
  ⟨isUnit_infeasSystemMatrix (P.infeasQ μ w₀ t) (hw.2.1 t) (has t),
    continuousAt_infeasOperator_of_Vnext P μ hP hw has t
      (P.continuousAt_infeasBackward μ hP hw has t.succ)⟩

private lemma infeasCoeffsOfQ_zero_of_rhs {Q : StageQModel n m l} (s y : Fin l → ℝ)
    {rp rd : Fin l → ℝ} (hQu : Q.Qu = 0) (hrp : rp = 0) (hrd : rd = 0) :
    let C := infeasCoeffsOfQ Q s y rp rd; C.alpha = 0 ∧ C.eta = 0 ∧ C.chi = 0 := by
  have hrhs : Sum.elim Q.Qu (Sum.elim rp rd) = 0 := by ext (_ | (_ | _)) <;> simp [hQu, hrp, hrd]
  refine ⟨?_, ?_, ?_⟩ <;> ext _ <;> · dsimp only [infeasCoeffsOfQ]; rw [hrhs]; simp

/-- At any stationary point $F(w, \mu) = 0$, $V_x^t = Q_x^t$ for all $t \in \{0, \ldots, N-1\}$.
-/
theorem infeasValueModel_fst_eq_Qx_of_stationarity {P : OptimalControlProblem n m l N} {μ : ℝ}
    {w : InfeasTuple n m l N} (hF : P.infeasStationarityMap μ w = 0) (t : Fin N) :
    (P.infeasValueModel μ w t.castSucc).1 = (P.infeasQ μ w t).Qx := by
  obtain ⟨hQ, hrp, hrd⟩ := (P.infeasStationarityMap_eq_zero_iff μ w).1 hF
  rw [infeasValueModel_castSucc]; dsimp only [infeasValueStep]; rw [← infeasQ]
  rw [(infeasCoeffsOfQ_zero_of_rhs (w.s t) (w.y t) (hQ t) (hrp t) (hrd t)).1, Matrix.mulVec_zero,
    add_zero]; simp [infeasHatQOfQ, infeasElimResidual_def, hrp t, hrd t]

/-- **Corollary 1**: Let $w = (\bm{x}, \bm{u}, \bm{s}, \bm{y})$ be dual feasible. If
$F(w, \mu) = 0$, then setting $\lambda_t = V_x^t$ yields a perturbed KKT point `\eqref{KKT}` at
initial state $w.x_0$. -/
theorem infeasible_stationary_isPerturbedKKT (P : OptimalControlProblem n m l N) (μ : ℝ)
    {w : InfeasTuple n m l N} (hw : P.IsDualFeasible w)
    (hF : P.infeasStationarityMap μ w = 0) :
    let lam : Fin (N + 1) → Fin n → ℝ := fun t ↦ (P.infeasValueModel μ w t).1
    P.IsPerturbedKKT (w.x 0) μ w.x w.u lam w.s := by
  intro lam; obtain ⟨hQ, hrp, hrd⟩ := (P.infeasStationarityMap_eq_zero_iff μ w).1 hF
  have hpf := isPrimalDualFeasible_of_primalResidual_zero hw hrp
  refine ⟨fun t ↦ ?_, by simp [gradLagrangianXN_def, lam], fun t ↦ by
    rw [gradLagrangianU_def]; exact hQ t, by simp [gradLagrangianLambda0_def], fun t ↦ by
    rw [gradLagrangianLambdaSucc_def, hpf.2.2 t, sub_self], fun t ↦ by
    rw [← infeasElimResidual_eq_compResidual, hrp t, hrd t, infeasElimResidual_def,
      Matrix.mulVec_zero, sub_zero], hpf.1, hpf.2.1⟩
  rw [gradLagrangianX_def]; dsimp only [lam]
  rw [P.infeasValueModel_fst_eq_Qx_of_stationarity hF t]; exact sub_self _

/-- Any dual feasible zero of $F(w, \mu)$ for $\mu > 0$ is strictly dual feasible. -/
theorem isStrictDualFeasible_of_stationarity (P : OptimalControlProblem n m l N) {μ : ℝ}
    (hμ : 0 < μ) {w : InfeasTuple n m l N} (hw : P.IsDualFeasible w)
    (hF : P.infeasStationarityMap μ w = 0) : P.IsStrictDualFeasible w := by
  have hrd := ((P.infeasStationarityMap_eq_zero_iff μ w).1 hF).2.2
  refine ⟨fun t i ↦ lt_of_le_of_ne (hw.1 t i) fun h0 ↦ ?_,
    fun t i ↦ lt_of_le_of_ne (hw.2.1 t i) fun h0 ↦ ?_, hw.2.2⟩
  · have hc := congr_fun (hrd t) i; rw [dualResidual_apply, Pi.zero_apply] at hc
    rw [← h0, Pi.zero_apply, zero_mul, zero_sub] at hc; linarith
  · have hc := congr_fun (hrd t) i; rw [dualResidual_apply, Pi.zero_apply] at hc
    rw [← h0, Pi.zero_apply, mul_zero, zero_sub] at hc; linarith

/-- Any dynamically feasible zero of $F(w, \mu)$ is a fixed point of `infeasForwardPass`. -/
theorem infeasForwardPass_fixedPoint_of_stationarity (P : OptimalControlProblem n m l N) (μ : ℝ)
    {w : InfeasTuple n m l N} (hdyn : P.IsDynamicallyFeasible w.x w.u)
    (hF : P.infeasStationarityMap μ w = 0) : P.infeasForwardPass μ w = w := by
  obtain ⟨hQ, hrp, hrd⟩ := (P.infeasStationarityMap_eq_zero_iff μ w).1 hF
  have hcoeff0 (t) : (P.infeasCoeffs μ w t).alpha = 0 ∧ (P.infeasCoeffs μ w t).eta = 0 ∧
      (P.infeasCoeffs μ w t).chi = 0 :=
    infeasCoeffsOfQ_zero_of_rhs (w.s t) (w.y t) (hQ t) (hrp t) (hrd t)
  have hx : P.infeasForwardStatesWithStep μ w 1 = w.x := by
    ext t i; revert i; refine fin_forward_induction (motive := fun t ↦
      ∀ i : Fin n, P.infeasForwardStatesWithStep μ w 1 t i = w.x t i) (fun _ ↦ by simp)
      (fun k hk i ↦ by rw [infeasForwardStatesWithStep_succ, funext hk, infeasControlPolicy,
        (hcoeff0 k).1, sub_self, smul_zero, Matrix.mulVec_zero, add_zero, add_zero, ← hdyn k]) t
  refine Prod.ext (hx.trans w.x_def) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · ext t a; dsimp only [infeasForwardPass, infeasForwardPassWithStep]
      first
      | (rw [hx, infeasControlPolicy, (hcoeff0 t).1]; simp [InfeasTuple.u_def])
      | (rw [hx, infeasDualPolicy, (hcoeff0 t).2.1]; simp [InfeasTuple.s_def])
      | (rw [hx, infeasSlackPolicy, (hcoeff0 t).2.2]; simp [InfeasTuple.y_def])

end InfeasibleTheory

end OptimalControlProblem

end Papers.arxiv_2004_12710
