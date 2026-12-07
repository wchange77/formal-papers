module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ParametricKKT.Basic
public import PaperLib.Optimization.NonlinearProgramming.ParametricKKT.ActiveSystem
public import PaperLib.Optimization.NonlinearProgramming.ParametricKKT.Sensitivity

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Parametric NLP Karush-Kuhn-Tucker Conditions and Regularity Qualifications

Formalization of the Euclidean $g(w, p) \le 0$ parametric nonlinear programming formulation,
primal-dual Euclidean packing, Lagrangian and KKT optimality conditions, multiplier set
$\mathcal{M}(p)$, strict complementarity (SC), linear independence constraint qualification
(LICQ) with multiplier uniqueness, and strong second-order sufficient condition (SSOSC) from
Section 4.4 of Zawadi Mdoe, Dinesh Krishnamoorthy, and Johannes Jäschke, *Stability Properties of
the Adaptive Horizon Multi-Stage MPC* (`arXiv:2305.19448v1`,
`manuscript.tex`), proved under standard Lean axioms by bridging to
`Optimization.ParametricNonlinearProgram.ofLeCon`.

## Main declarations

- **Primal-dual Euclidean packing**: `packPrimalDual`, `packPrimalDual_def`,
  `packPrimalDual_add`, `packPrimalDual_sub`, `packPrimalDual_smul`, `packPrimalDual_zero`,
  `packPrimalDual_norm_sq`, `packPrimalDual_norm_le`, `norm_fst_le_packPrimalDual`,
  `norm_snd_le_packPrimalDual`, `norm_trd_le_packPrimalDual`, `packPrimalDual_inj`.
- **Feasibility, active set, Lagrangian, and KKT system**: `IsLeConFeasible`, `leConFeasibleSet`,
  `leConActiveSet`, `leConLagrangian`, `leConLagrangianSecondDeriv`, `IsLeConKKTPoint`,
  `isLeConKKTPoint_iff_gradient`, `leConMultiplierSet`.
- **Constraint qualifications and second-order optimality**: `HasLeConStrictComplementarity`,
  `hasLeConStrictComplementarity_iff_pos_add_on_active`,
  `IsLeConKKTPoint.hasLeConStrictComplementarity_iff_pos_sub`, `HasLeConLICQ`,
  `HasLeConLICQ.eq_of_isLeConKKTPoint`, `HasLeConLICQ.leConMultiplierSet_subsingleton`,
  `HasLeConLICQ.leConMultiplierSet_eq_singleton`, `leConStrongActiveKernel`, `HasLeConSSOSC`,
  `hasLeConSSOSC_iff_matrix`.

## Source correspondence

- `manuscript.tex` (`arXiv:2305.19448v1`):
  - Section 4.4 (`\label{eq:parametricNLP}`, lines 531–557):
    `packPrimalDual`, `IsLeConFeasible`, `leConFeasibleSet`, `leConActiveSet`, `leConLagrangian`,
    `leConLagrangianSecondDeriv`, `IsLeConKKTPoint`, `isLeConKKTPoint_iff_gradient`,
    `leConMultiplierSet` ($\mathcal{M}(p)$, line 554).
  - Section 4.4 (SC definition, lines 558–560): `HasLeConStrictComplementarity`,
    `hasLeConStrictComplementarity_iff_pos_add_on_active` ($\mu_j + g_j(w^\star, p) > 0$ on
    $\mathcal{A}(w^\star)$, equivalent to $\mu_j > 0$ since $g_j = 0$ on $\mathcal{A}(w^\star)$),
    `IsLeConKKTPoint.hasLeConStrictComplementarity_iff_pos_sub`.
  - Section 4.4 (LICQ definition and multiplier uniqueness, lines 564–568): `HasLeConLICQ`,
    `hasLeConLICQ_iff_gradient`, `HasLeConLICQ.eq_of_isLeConKKTPoint`,
    `HasLeConLICQ.leConMultiplierSet_eq_singleton`.
  - Section 4.4 (SSOSC definition, lines 577–580): `leConStrongActiveKernel`, `HasLeConSSOSC`,
    `hasLeConSSOSC_iff_matrix`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2305_19448

open Optimization

/-! ## Section 4.4: Primal-Dual Euclidean Packing -/

section PackPrimalDual

variable {nw ne ni : ℕ}

/-- Bundles a primal vector `w` and dual vectors `(lam, mu)` into the joint Euclidean space
`EuclideanSpace ℝ (Fin (nw + ne + ni))`. -/
def packPrimalDual (w : EuclideanSpace ℝ (Fin nw)) (lam : EuclideanSpace ℝ (Fin ne))
    (mu : EuclideanSpace ℝ (Fin ni)) : EuclideanSpace ℝ (Fin (nw + ne + ni)) :=
  WithLp.toLp 2 (Fin.addCases (Fin.addCases w.ofLp lam.ofLp) mu.ofLp)

/-- Unfolding identity for `packPrimalDual`. -/
theorem packPrimalDual_def (w : EuclideanSpace ℝ (Fin nw)) (lam : EuclideanSpace ℝ (Fin ne))
    (mu : EuclideanSpace ℝ (Fin ni)) : packPrimalDual w lam mu =
      WithLp.toLp 2 (Fin.addCases (Fin.addCases w.ofLp lam.ofLp) mu.ofLp) := by rfl

private lemma fin_addCases2_ext {a b c : ℕ} {f g : Fin (a + b + c) → ℝ}
    (h1 : ∀ i, f (Fin.castAdd c (Fin.castAdd b i)) = g (Fin.castAdd c (Fin.castAdd b i)))
    (h2 : ∀ j, f (Fin.castAdd c (Fin.natAdd a j)) = g (Fin.castAdd c (Fin.natAdd a j)))
    (h3 : ∀ k, f (Fin.natAdd (a + b) k) = g (Fin.natAdd (a + b) k)) : f = g :=
  funext fun x ↦ Fin.addCases (motive := fun x ↦ f x = g x)
    (Fin.addCases (motive := fun y ↦ f (Fin.castAdd c y) = g (Fin.castAdd c y)) h1 h2) h3 x

/-- Componentwise additivity of `packPrimalDual`. -/
@[simp, grind =] lemma packPrimalDual_add (w₁ w₂ : EuclideanSpace ℝ (Fin nw))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin ne)) (mu₁ mu₂ : EuclideanSpace ℝ (Fin ni)) :
    packPrimalDual (w₁ + w₂) (lam₁ + lam₂) (mu₁ + mu₂) =
      packPrimalDual w₁ lam₁ mu₁ + packPrimalDual w₂ lam₂ mu₂ := by
  rw [packPrimalDual_def, packPrimalDual_def, packPrimalDual_def]; apply WithLp.ofLp_injective 2
  exact fin_addCases2_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Componentwise subtraction identity for `packPrimalDual`. -/
@[simp, grind =] lemma packPrimalDual_sub (w₁ w₂ : EuclideanSpace ℝ (Fin nw))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin ne)) (mu₁ mu₂ : EuclideanSpace ℝ (Fin ni)) :
    packPrimalDual (w₁ - w₂) (lam₁ - lam₂) (mu₁ - mu₂) =
      packPrimalDual w₁ lam₁ mu₁ - packPrimalDual w₂ lam₂ mu₂ := by
  rw [packPrimalDual_def, packPrimalDual_def, packPrimalDual_def]; apply WithLp.ofLp_injective 2
  exact fin_addCases2_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Scalar multiplication homogeneity of `packPrimalDual`. -/
@[simp, grind =] lemma packPrimalDual_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin nw))
    (lam : EuclideanSpace ℝ (Fin ne)) (mu : EuclideanSpace ℝ (Fin ni)) :
    packPrimalDual (c • w) (c • lam) (c • mu) = c • packPrimalDual w lam mu := by
  rw [packPrimalDual_def, packPrimalDual_def]; apply WithLp.ofLp_injective 2
  exact fin_addCases2_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Zero preservation of `packPrimalDual`. -/
@[simp, grind =] lemma packPrimalDual_zero : packPrimalDual (0 : EuclideanSpace ℝ (Fin nw))
    (0 : EuclideanSpace ℝ (Fin ne)) (0 : EuclideanSpace ℝ (Fin ni)) = 0 := by
  rw [packPrimalDual_def]; apply WithLp.ofLp_injective 2
  exact fin_addCases2_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Squared Euclidean norm decomposition for `packPrimalDual`. -/
theorem packPrimalDual_norm_sq (w : EuclideanSpace ℝ (Fin nw)) (lam : EuclideanSpace ℝ (Fin ne))
    (mu : EuclideanSpace ℝ (Fin ni)) :
    ‖packPrimalDual w lam mu‖ ^ 2 = ‖w‖ ^ 2 + ‖lam‖ ^ 2 + ‖mu‖ ^ 2 := by
  rw [packPrimalDual_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-- Triangle-inequality upper bound on the Euclidean norm of `packPrimalDual`. -/
theorem packPrimalDual_norm_le (w : EuclideanSpace ℝ (Fin nw)) (lam : EuclideanSpace ℝ (Fin ne))
    (mu : EuclideanSpace ℝ (Fin ni)) : ‖packPrimalDual w lam mu‖ ≤ ‖w‖ + ‖lam‖ + ‖mu‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [packPrimalDual_norm_sq]; nlinarith [norm_nonneg w, norm_nonneg lam, norm_nonneg mu]

/-- The primal component norm is bounded above by the Euclidean norm of `packPrimalDual`. -/
theorem norm_fst_le_packPrimalDual (w : EuclideanSpace ℝ (Fin nw))
    (lam : EuclideanSpace ℝ (Fin ne)) (mu : EuclideanSpace ℝ (Fin ni)) :
    ‖w‖ ≤ ‖packPrimalDual w lam mu‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [packPrimalDual_norm_sq]; nlinarith [sq_nonneg ‖lam‖, sq_nonneg ‖mu‖]

/-- The equality-multiplier norm is bounded above by the Euclidean norm of `packPrimalDual`. -/
theorem norm_snd_le_packPrimalDual (w : EuclideanSpace ℝ (Fin nw))
    (lam : EuclideanSpace ℝ (Fin ne)) (mu : EuclideanSpace ℝ (Fin ni)) :
    ‖lam‖ ≤ ‖packPrimalDual w lam mu‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [packPrimalDual_norm_sq]; nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖mu‖]

/-- The inequality-multiplier norm is bounded above by the Euclidean norm of `packPrimalDual`. -/
theorem norm_trd_le_packPrimalDual (w : EuclideanSpace ℝ (Fin nw))
    (lam : EuclideanSpace ℝ (Fin ne)) (mu : EuclideanSpace ℝ (Fin ni)) :
    ‖mu‖ ≤ ‖packPrimalDual w lam mu‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [packPrimalDual_norm_sq]; nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖lam‖]

/-- Injectivity characterization of `packPrimalDual`. -/
theorem packPrimalDual_inj {w₁ w₂ : EuclideanSpace ℝ (Fin nw)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin ne)} {mu₁ mu₂ : EuclideanSpace ℝ (Fin ni)} :
    packPrimalDual w₁ lam₁ mu₁ = packPrimalDual w₂ lam₂ mu₂ ↔
      w₁ = w₂ ∧ lam₁ = lam₂ ∧ mu₁ = mu₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hl, hm⟩ ↦ by subst hw hl hm; rfl⟩
  have hn : ‖packPrimalDual (w₁ - w₂) (lam₁ - lam₂) (mu₁ - mu₂)‖ ^ 2 = 0 := by
    simp [sub_eq_zero.2 h]
  rw [packPrimalDual_norm_sq] at hn
  have hnw := sq_nonneg ‖w₁ - w₂‖; have hnl := sq_nonneg ‖lam₁ - lam₂‖
  have hnm := sq_nonneg ‖mu₁ - mu₂‖
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))),
    sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))),
    sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith)))⟩

end PackPrimalDual

/-! ## Section 4.4: Euclidean $g(w, p) \le 0$ Parametric NLP Bridge -/

section LeConBridge

variable {nw np ne ni : ℕ} (J : EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
  (h : Fin ne → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
  (g : Fin ni → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)

section FeasAndActive

variable (w : EuclideanSpace ℝ (Fin nw)) (p : EuclideanSpace ℝ (Fin np))

/-- Primal feasibility under equality constraints $h_i(w, p) = 0$ and inequality constraints
$g_j(w, p) \le 0$. -/
def IsLeConFeasible : Prop := (∀ i, h i (w, p) = 0) ∧ (∀ j, g j (w, p) ≤ 0)

/-- Unfolding identity for `IsLeConFeasible`. -/
theorem isLeConFeasible_def :
    IsLeConFeasible h g w p = ((∀ i, h i (w, p) = 0) ∧ (∀ j, g j (w, p) ≤ 0)) := by rfl

/-- Characterization of `IsLeConFeasible`. -/
@[simp, grind =] theorem isLeConFeasible_iff :
    IsLeConFeasible h g w p ↔ (∀ i, h i (w, p) = 0) ∧ (∀ j, g j (w, p) ≤ 0) := by rfl

/-- Exact bridge between `NonlinearProgram.IsFeasible` on `ofLeCon` and `IsLeConFeasible`. -/
theorem isFeasible_atParam_ofLeCon_iff' : ((ParametricNonlinearProgram.ofLeCon J h g).atParam
    p).IsFeasible w ↔ IsLeConFeasible h g w p :=
  ParametricNonlinearProgram.isFeasible_atParam_ofLeCon_iff J h g p w

/-- Primal feasible set $\{w \mid h(w, p) = 0 \land g(w, p) \le 0\}$ at parameter `p`. -/
def leConFeasibleSet : Set (EuclideanSpace ℝ (Fin nw)) := {w | IsLeConFeasible h g w p}

/-- Unfolding identity for `leConFeasibleSet`. -/
theorem leConFeasibleSet_def : leConFeasibleSet h g p = {w | IsLeConFeasible h g w p} := by rfl

/-- Membership characterization for `leConFeasibleSet`. -/
@[simp, grind =] theorem mem_leConFeasibleSet_iff :
    w ∈ leConFeasibleSet h g p ↔ IsLeConFeasible h g w p := by rfl

/-- Equality between `(ofLeCon J h g).atParam p`'s feasible set and `leConFeasibleSet`. -/
theorem feasibleSet_atParam_ofLeCon_eq : ((ParametricNonlinearProgram.ofLeCon J h g).atParam
    p).feasibleSet = leConFeasibleSet h g p := by
  ext y; rw [NonlinearProgram.mem_feasibleSet_iff, isFeasible_atParam_ofLeCon_iff',
    mem_leConFeasibleSet_iff]

/-- Active inequality constraint index set $\mathcal{A}(w, p) = \{j \mid g_j(w, p) = 0\}$. -/
def leConActiveSet : Set (Fin ni) := {j | g j (w, p) = 0}

/-- Unfolding identity for `leConActiveSet`. -/
theorem leConActiveSet_def : leConActiveSet g w p = {j | g j (w, p) = 0} := by rfl

/-- Membership characterization for `leConActiveSet`. -/
@[simp, grind =] theorem mem_leConActiveSet_iff (j : Fin ni) :
    j ∈ leConActiveSet g w p ↔ g j (w, p) = 0 := by rfl

/-- Equality between `(ofLeCon J h g).atParam p`'s active set and `leConActiveSet`. -/
theorem activeSet_atParam_ofLeCon_eq :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).activeSet w = leConActiveSet g w p := by
  ext j; rw [ParametricNonlinearProgram.mem_activeSet_atParam_ofLeCon_iff, mem_leConActiveSet_iff]

end FeasAndActive

section LagAndKKT

variable (w : EuclideanSpace ℝ (Fin nw)) (lam : Fin ne → ℝ) (mu : Fin ni → ℝ)
  (p : EuclideanSpace ℝ (Fin np))

/-- Lagrangian function $\mathcal{L}(w, \lambda, \mu, p) = J(w, p) + \lambda^\top h(w, p) +
\mu^\top g(w, p)$ under the $g(w, p) \le 0$ sign convention. -/
def leConLagrangian : ℝ := J (w, p) + (∑ i, lam i * h i (w, p)) + ∑ j, mu j * g j (w, p)

/-- Unfolding identity for `leConLagrangian`. -/
theorem leConLagrangian_def : leConLagrangian J h g = fun w lam mu p ↦
    J (w, p) + (∑ i, lam i * h i (w, p)) + ∑ j, mu j * g j (w, p) := by rfl

/-- Pointwise evaluation of `leConLagrangian`. -/
@[simp, grind =] theorem leConLagrangian_apply : leConLagrangian J h g w lam mu p =
    J (w, p) + (∑ i, lam i * h i (w, p)) + ∑ j, mu j * g j (w, p) := by rfl

/-- Sign-flip bridge relating `NonlinearProgram.lagrangian` on `ofLeCon` at `(-lam, mu)` to
`leConLagrangian`. -/
theorem lagrangian_atParam_ofLeCon_eq :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).lagrangian w (-lam) mu =
      leConLagrangian J h g w lam mu p := by
  simp only [NonlinearProgram.lagrangian_apply, ParametricNonlinearProgram.atParam_obj,
    ParametricNonlinearProgram.atParam_eqCon, ParametricNonlinearProgram.atParam_ineqCon,
    ParametricNonlinearProgram.ofLeCon_obj, ParametricNonlinearProgram.ofLeCon_eqCon,
    ParametricNonlinearProgram.ofLeCon_ineqCon, Pi.neg_apply, neg_mul, mul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add, leConLagrangian_apply]

/-- Second partial Fréchet derivative $\nabla^2_{ww} \mathcal{L}(w, \lambda, \mu, p)$ with respect
to `w` under the $g(w, p) \le 0$ convention. -/
noncomputable def leConLagrangianSecondDeriv :
    EuclideanSpace ℝ (Fin nw) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin nw)) :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ leConLagrangian J h g z lam mu p) y) w

/-- Unfolding identity for `leConLagrangianSecondDeriv`. -/
theorem leConLagrangianSecondDeriv_def : leConLagrangianSecondDeriv J h g w lam mu p =
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ leConLagrangian J h g z lam mu p) y) w := by rfl

/-- Bilinear evaluation of `leConLagrangianSecondDeriv`. -/
@[simp, grind =] theorem leConLagrangianSecondDeriv_apply (q₁ q₂ : EuclideanSpace ℝ (Fin nw)) :
    leConLagrangianSecondDeriv J h g w lam mu p q₁ q₂ =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ leConLagrangian J h g z lam mu p) y) w q₁ q₂ := by rfl

/-- Equality between `lagrangianSecondDeriv` on `ofLeCon` at `(-lam, mu)` and
`leConLagrangianSecondDeriv`. -/
theorem lagrangianSecondDeriv_atParam_ofLeCon_eq :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).lagrangianSecondDeriv w (-lam) mu =
      leConLagrangianSecondDeriv J h g w lam mu p := by
  have hf' : (fun z ↦ ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).lagrangian z
      (-lam) mu) = fun z ↦ leConLagrangian J h g z lam mu p :=
    funext fun z ↦ lagrangian_atParam_ofLeCon_eq J h g z lam mu p
  rw [NonlinearProgram.lagrangianSecondDeriv_def, leConLagrangianSecondDeriv_def, hf']

/-- Partial Fréchet derivative of the `i`-th equality constraint of `ofLeCon` with respect to
`w`. -/
theorem fderiv_atParam_ofLeCon_eqCon (i : Fin ne) :
    fderiv ℝ (((ParametricNonlinearProgram.ofLeCon J h g).atParam p).eqCon i) w =
      fderiv ℝ (fun y ↦ h i (y, p)) w := by
  rw [show ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).eqCon i = fun y ↦ h i (y, p) by
    ext y; simp only [ParametricNonlinearProgram.atParam_eqCon,
      ParametricNonlinearProgram.ofLeCon_eqCon]]

/-- Partial Fréchet derivative of the `j`-th negated inequality constraint of `ofLeCon` with
respect to `w`. -/
theorem fderiv_atParam_ofLeCon_ineqCon (j : Fin ni) :
    fderiv ℝ (((ParametricNonlinearProgram.ofLeCon J h g).atParam p).ineqCon j) w =
      -fderiv ℝ (fun y ↦ g j (y, p)) w := by
  rw [show ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).ineqCon j = -fun y ↦ g j (y, p) by
    ext y; simp only [ParametricNonlinearProgram.atParam_ineqCon,
      ParametricNonlinearProgram.ofLeCon_ineqCon, Pi.neg_apply], fderiv_neg]

/-- Karush-Kuhn-Tucker optimality conditions for minimizing $J(w, p)$ subject to $h(w, p) = 0$ and
$g(w, p) \le 0$. -/
def IsLeConKKTPoint : Prop :=
  IsLeConFeasible h g w p ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g j (w, p) = 0) ∧
    fderiv ℝ (fun y ↦ J (y, p)) w + (∑ i, lam i • fderiv ℝ (fun y ↦ h i (y, p)) w) +
      (∑ j, mu j • fderiv ℝ (fun y ↦ g j (y, p)) w) = 0

/-- Unfolding identity for `IsLeConKKTPoint`. -/
theorem isLeConKKTPoint_def : IsLeConKKTPoint J h g w lam mu p =
    (IsLeConFeasible h g w p ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g j (w, p) = 0) ∧
      fderiv ℝ (fun y ↦ J (y, p)) w + (∑ i, lam i • fderiv ℝ (fun y ↦ h i (y, p)) w) +
        (∑ j, mu j • fderiv ℝ (fun y ↦ g j (y, p)) w) = 0) := by rfl

/-- Characterization of `IsLeConKKTPoint`. -/
@[simp, grind =] theorem isLeConKKTPoint_iff : IsLeConKKTPoint J h g w lam mu p ↔
    IsLeConFeasible h g w p ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g j (w, p) = 0) ∧
      fderiv ℝ (fun y ↦ J (y, p)) w + (∑ i, lam i • fderiv ℝ (fun y ↦ h i (y, p)) w) +
        (∑ j, mu j • fderiv ℝ (fun y ↦ g j (y, p)) w) = 0 := by rfl

/-- Exact bridge between `NonlinearProgram.IsKKTPoint` on `ofLeCon` at `(-lam, mu)` and
`IsLeConKKTPoint`. -/
theorem isKKTPoint_atParam_ofLeCon_iff :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).IsKKTPoint w (-lam) mu ↔
      IsLeConKKTPoint J h g w lam mu p := by
  rw [NonlinearProgram.isKKTPoint_iff, isFeasible_atParam_ofLeCon_iff', isLeConKKTPoint_iff]
  have hobj : ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).obj = fun y ↦ J (y, p) := by
    ext y; simp only [ParametricNonlinearProgram.atParam_obj,
      ParametricNonlinearProgram.ofLeCon_obj]
  have hcs : (∀ j, mu j * ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).ineqCon j w = 0) ↔
      ∀ j, mu j * g j (w, p) = 0 := forall_congr' fun j ↦ by
    simp only [ParametricNonlinearProgram.atParam_ineqCon,
      ParametricNonlinearProgram.ofLeCon_ineqCon, mul_neg, neg_eq_zero]
  rw [hobj]; simp_rw [fderiv_atParam_ofLeCon_eqCon, fderiv_atParam_ofLeCon_ineqCon, Pi.neg_apply,
    neg_smul, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, hcs]

/-- Set $\mathcal{M}(p)$ of all Lagrange multiplier pairs $(\lambda, \mu)$ satisfying the KKT
conditions at primal point `w` and parameter `p`. -/
def leConMultiplierSet : Set ((Fin ne → ℝ) × (Fin ni → ℝ)) :=
  {lm | IsLeConKKTPoint J h g w lm.1 lm.2 p}

/-- Unfolding identity for `leConMultiplierSet`. -/
theorem leConMultiplierSet_def :
    leConMultiplierSet J h g w p = {lm | IsLeConKKTPoint J h g w lm.1 lm.2 p} := by rfl

/-- Membership characterization for `leConMultiplierSet`. -/
@[simp, grind =] theorem mem_leConMultiplierSet_iff (lm : (Fin ne → ℝ) × (Fin ni → ℝ)) :
    lm ∈ leConMultiplierSet J h g w p ↔ IsLeConKKTPoint J h g w lm.1 lm.2 p := by rfl

end LagAndKKT

/-- Euclidean gradient reformulation of `IsLeConKKTPoint` when $J(\cdot, p)$, $h_i(\cdot, p)$, and
$g_j(\cdot, p)$ are differentiable at `w`. -/
theorem isLeConKKTPoint_iff_gradient {w : EuclideanSpace ℝ (Fin nw)} {lam : Fin ne → ℝ}
    {mu : Fin ni → ℝ} {p : EuclideanSpace ℝ (Fin np)}
    (hJ : DifferentiableAt ℝ (fun y ↦ J (y, p)) w)
    (hh : ∀ i, DifferentiableAt ℝ (fun y ↦ h i (y, p)) w)
    (hg : ∀ j, DifferentiableAt ℝ (fun y ↦ g j (y, p)) w) :
    IsLeConKKTPoint J h g w lam mu p ↔ IsLeConFeasible h g w p ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ j, mu j * g j (w, p) = 0) ∧ ∇ (fun y ↦ leConLagrangian J h g y lam mu p) w = 0 := by
  let Q := ParametricNonlinearProgram.ofLeCon J h g
  have hobj : (Q.atParam p).obj = fun y ↦ J (y, p) := by
    ext y; simp only [Q, ParametricNonlinearProgram.atParam_obj,
      ParametricNonlinearProgram.ofLeCon_obj]
  have heq : ∀ i, (Q.atParam p).eqCon i = fun y ↦ h i (y, p) := fun i ↦ by
    ext y; simp only [Q, ParametricNonlinearProgram.atParam_eqCon,
      ParametricNonlinearProgram.ofLeCon_eqCon]
  have hineq : ∀ j, (Q.atParam p).ineqCon j = -fun y ↦ g j (y, p) := fun j ↦ by
    ext y; simp only [Q, ParametricNonlinearProgram.atParam_ineqCon,
      ParametricNonlinearProgram.ofLeCon_ineqCon, Pi.neg_apply]
  rw [← isKKTPoint_atParam_ofLeCon_iff J h g, (Q.atParam p).isKKTPoint_iff_gradient_lagrangian
      (-lam) mu (hobj ▸ hJ) (fun i ↦ (heq i) ▸ hh i) (fun j ↦ (hineq j) ▸ (hg j).neg),
    isFeasible_atParam_ofLeCon_iff']
  have hlag : (fun y ↦ (Q.atParam p).lagrangian y (-lam) mu) =
      fun y ↦ leConLagrangian J h g y lam mu p :=
    funext fun y ↦ lagrangian_atParam_ofLeCon_eq J h g y lam mu p
  have hcs : (∀ j, mu j * (Q.atParam p).ineqCon j w = 0) ↔ ∀ j, mu j * g j (w, p) = 0 :=
    forall_congr' fun j ↦ by simp only [hineq j, Pi.neg_apply, mul_neg, neg_eq_zero]
  rw [hlag, hcs]

section StrictCompl

variable (w : EuclideanSpace ℝ (Fin nw)) (mu : Fin ni → ℝ) (p : EuclideanSpace ℝ (Fin np))

/-- Strict complementarity (SC) under $g(w, p) \le 0$: every active inequality constraint
$j \in \mathcal{A}(w, p)$ has strictly positive multiplier $\mu_j > 0$. -/
def HasLeConStrictComplementarity : Prop := ∀ j ∈ leConActiveSet g w p, 0 < mu j

/-- Unfolding identity for `HasLeConStrictComplementarity`. -/
theorem hasLeConStrictComplementarity_def :
    HasLeConStrictComplementarity g w mu p = (∀ j ∈ leConActiveSet g w p, 0 < mu j) := by rfl

/-- Characterization of `HasLeConStrictComplementarity`. -/
@[simp, grind =] theorem hasLeConStrictComplementarity_iff :
    HasLeConStrictComplementarity g w mu p ↔ ∀ j ∈ leConActiveSet g w p, 0 < mu j := by rfl

/-- Exact bridge between `NonlinearProgram.HasStrictComplementarity` on `ofLeCon` and
`HasLeConStrictComplementarity`. -/
theorem hasStrictComplementarity_atParam_ofLeCon_iff :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).HasStrictComplementarity w mu ↔
      HasLeConStrictComplementarity g w mu p := by
  rw [NonlinearProgram.hasStrictComplementarity_iff, activeSet_atParam_ofLeCon_eq,
    hasLeConStrictComplementarity_iff]

/-- Equivalence of `HasLeConStrictComplementarity` with the active-set sum condition
$\mu_j + g_j(w, p) > 0$ for all $j \in \mathcal{A}(w, p)$, since $g_j(w, p) = 0$ on the active
set. -/
theorem hasLeConStrictComplementarity_iff_pos_add_on_active :
    HasLeConStrictComplementarity g w mu p ↔
      ∀ j ∈ leConActiveSet g w p, 0 < mu j + g j (w, p) :=
  forall₂_congr fun j hj ↦ by rw [(mem_leConActiveSet_iff g w p j).1 hj, add_zero]

end StrictCompl

/-- Global characterization of strict complementarity at a KKT point under $g(w, p) \le 0$:
$\mu_j - g_j(w, p) > 0$ for all inequality indices `j`. -/
theorem IsLeConKKTPoint.hasLeConStrictComplementarity_iff_pos_sub
    {w : EuclideanSpace ℝ (Fin nw)} {lam : Fin ne → ℝ} {mu : Fin ni → ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hkkt : IsLeConKKTPoint J h g w lam mu p) :
    HasLeConStrictComplementarity g w mu p ↔ ∀ j, 0 < mu j - g j (w, p) := by
  rw [← hasStrictComplementarity_atParam_ofLeCon_iff J h g]
  simpa only [ParametricNonlinearProgram.atParam_ineqCon,
    ParametricNonlinearProgram.ofLeCon_ineqCon, ← sub_eq_add_neg] using
    ((isKKTPoint_atParam_ofLeCon_iff J h g w lam mu p).2 hkkt).hasStrictComplementarity_iff_pos_add

/-- At a KKT point, every inactive inequality index $j \notin \mathcal{A}(w, p)$ satisfies
$\mu_j = 0$ and $g_j(w, p) < 0$, so $\mu_j + g_j(w, p) < 0$. -/
theorem IsLeConKKTPoint.add_lt_zero_of_not_mem_activeSet
    {w : EuclideanSpace ℝ (Fin nw)} {lam : Fin ne → ℝ} {mu : Fin ni → ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hkkt : IsLeConKKTPoint J h g w lam mu p) {j : Fin ni}
    (hj : j ∉ leConActiveSet g w p) : mu j + g j (w, p) < 0 := by
  have hmu0 : mu j = 0 := ((isKKTPoint_atParam_ofLeCon_iff J h g w lam mu p).2
    hkkt).lam_eq_zero_of_not_mem_activeSet (by rwa [activeSet_atParam_ofLeCon_eq])
  linarith [lt_of_le_of_ne (hkkt.1.2 j) (by simpa [mem_leConActiveSet_iff] using hj)]

section LICQ

variable (w : EuclideanSpace ℝ (Fin nw)) (p : EuclideanSpace ℝ (Fin np))

/-- Linear independence constraint qualification (LICQ) under $g(w, p) \le 0$: linear independence
of all equality constraint derivatives and active inequality constraint derivatives with respect to
`w`. -/
def HasLeConLICQ : Prop :=
  LinearIndependent ℝ (Sum.elim (fun i : Fin ne ↦ fderiv ℝ (fun y ↦ h i (y, p)) w)
    (fun j : {j : Fin ni // j ∈ leConActiveSet g w p} ↦ fderiv ℝ (fun y ↦ g j.1 (y, p)) w))

/-- Unfolding identity for `HasLeConLICQ`. -/
theorem hasLeConLICQ_def : HasLeConLICQ h g w p = LinearIndependent ℝ
    (Sum.elim (fun i : Fin ne ↦ fderiv ℝ (fun y ↦ h i (y, p)) w)
      (fun j : {j : Fin ni // j ∈ leConActiveSet g w p} ↦
        fderiv ℝ (fun y ↦ g j.1 (y, p)) w)) := by rfl

/-- Characterization of `HasLeConLICQ`. -/
@[simp, grind =] theorem hasLeConLICQ_iff : HasLeConLICQ h g w p ↔ LinearIndependent ℝ
    (Sum.elim (fun i : Fin ne ↦ fderiv ℝ (fun y ↦ h i (y, p)) w)
      (fun j : {j : Fin ni // j ∈ leConActiveSet g w p} ↦
        fderiv ℝ (fun y ↦ g j.1 (y, p)) w)) := by rfl

/-- Trivial-combination characterization of `HasLeConLICQ` over multiplier perturbations vanishing
outside `leConActiveSet g w p`. -/
theorem hasLeConLICQ_iff_forall_sum_eq_zero : HasLeConLICQ h g w p ↔
    ∀ (dlam : Fin ne → ℝ) (dmu : Fin ni → ℝ), (∀ j, j ∉ leConActiveSet g w p → dmu j = 0) →
      (∑ i, dlam i • fderiv ℝ (fun y ↦ h i (y, p)) w) +
        (∑ j, dmu j • fderiv ℝ (fun y ↦ g j (y, p)) w) = 0 → dlam = 0 ∧ dmu = 0 := by
  classical
  let A := {j : Fin ni // j ∈ leConActiveSet g w p}
  rw [hasLeConLICQ_iff, Fintype.linearIndependent_iff]
  have sum_act : ∀ (dmu : Fin ni → ℝ), (∀ j, j ∉ leConActiveSet g w p → dmu j = 0) →
      (∑ j : A, dmu j.1 • fderiv ℝ (fun y ↦ g j.1 (y, p)) w) =
        ∑ j : Fin ni, dmu j • fderiv ℝ (fun y ↦ g j (y, p)) w := fun dmu hzero ↦ by
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : Fin ni ↦ j ∉ leConActiveSet g w p),
        dmu j • fderiv ℝ (fun y ↦ g j (y, p)) w = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.mem_filter.1 hj).2, zero_smul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin ni ↦ j ∈ leConActiveSet g w p), hinact, add_zero]
    exact (Finset.sum_subtype (Finset.univ.filter (fun j : Fin ni ↦ j ∈ leConActiveSet g w p))
      (p := fun j : Fin ni ↦ j ∈ leConActiveSet g w p) (fun _ ↦ by simp)
      (fun j ↦ dmu j • fderiv ℝ (fun y ↦ g j (y, p)) w)).symm
  refine ⟨fun hlicq dlam dmu hzero hsum ↦ ?_, fun hall c hcsum ↦ ?_⟩
  · have hc := hlicq (Sum.elim dlam fun j : A ↦ dmu j.1) (by
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]; rwa [sum_act dmu hzero])
    exact ⟨funext fun i ↦ hc (Sum.inl i), funext fun j ↦
      if hj : j ∈ leConActiveSet g w p then hc (Sum.inr ⟨j, hj⟩) else hzero j hj⟩
  · let dmu : Fin ni → ℝ :=
      fun j ↦ if hj : j ∈ leConActiveSet g w p then c (Sum.inr ⟨j, hj⟩) else 0
    have hzero : ∀ j, j ∉ leConActiveSet g w p → dmu j = 0 := fun j hj ↦ dite_eq_right hj
    have hsumA : ∑ j : Fin ni, dmu j • fderiv ℝ (fun y ↦ g j (y, p)) w =
        ∑ j : A, c (Sum.inr j) • fderiv ℝ (fun y ↦ g j.1 (y, p)) w := by
      rw [← sum_act dmu hzero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [dmu]; split_ifs with h'
      · rfl
      · exact absurd j.2 h'
    obtain ⟨hdlam, hdmu⟩ := hall (fun i ↦ c (Sum.inl i)) dmu hzero
      (by rw [hsumA]; rw [Fintype.sum_sum_type] at hcsum; simpa using hcsum)
    rintro (i | j)
    · exact congr_fun hdlam i
    · have h0 := congr_fun hdmu j.1; dsimp only [dmu] at h0
      split_ifs at h0 with h'
      · exact h0
      · exact absurd j.2 h'

/-- Exact bridge between `NonlinearProgram.HasLICQ` on `ofLeCon` and `HasLeConLICQ`. -/
theorem hasLICQ_atParam_ofLeCon_iff :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).HasLICQ w ↔ HasLeConLICQ h g w p := by
  rw [((ParametricNonlinearProgram.ofLeCon J h g).atParam p).hasLICQ_iff_forall_sum_eq_zero w,
    hasLeConLICQ_iff_forall_sum_eq_zero]
  simp only [activeSet_atParam_ofLeCon_eq, fderiv_atParam_ofLeCon_eqCon,
    fderiv_atParam_ofLeCon_ineqCon, smul_neg, Finset.sum_neg_distrib]
  refine ⟨fun hQ dlam dmu hzero hsum ↦ ?_, fun hL dlam dmu hzero hsum ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hQ dlam (-dmu) (fun j hj ↦ by simp [hzero j hj])
      (by simpa [sub_eq_add_neg] using hsum); exact ⟨h1, neg_eq_zero.1 h2⟩
  · obtain ⟨h1, h2⟩ := hL dlam (-dmu) (fun j hj ↦ by simp [hzero j hj])
      (by simpa [sub_eq_add_neg] using hsum); exact ⟨h1, neg_eq_zero.1 h2⟩

/-- Euclidean gradient reformulation of `HasLeConLICQ`. -/
theorem hasLeConLICQ_iff_gradient : HasLeConLICQ h g w p ↔ LinearIndependent ℝ
    (Sum.elim (fun i : Fin ne ↦ ∇ (fun y ↦ h i (y, p)) w)
      (fun j : {j : Fin ni // j ∈ leConActiveSet g w p} ↦ ∇ (fun y ↦ g j.1 (y, p)) w)) := by
  let e : EuclideanSpace ℝ (Fin nw) ≃ₗ[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin nw)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nw))).toLinearEquiv
  have hcomp : Sum.elim (fun i : Fin ne ↦ fderiv ℝ (fun y ↦ h i (y, p)) w)
      (fun j : {j : Fin ni // j ∈ leConActiveSet g w p} ↦ fderiv ℝ (fun y ↦ g j.1 (y, p)) w) =
      e.toLinearMap ∘ Sum.elim (fun i : Fin ne ↦ ∇ (fun y ↦ h i (y, p)) w)
        (fun j : {j : Fin ni // j ∈ leConActiveSet g w p} ↦ ∇ (fun y ↦ g j.1 (y, p)) w) := by
    funext k; cases k <;> simp [e]
  rw [hasLeConLICQ_iff, hcomp]
  exact ⟨fun h' ↦ h'.of_comp e.toLinearMap, fun h' ↦ h'.map' e.toLinearMap e.ker⟩

end LICQ

/-- Under `HasLeConLICQ`, any two KKT multiplier pairs $(\lambda_1, \mu_1)$ and
$(\lambda_2, \mu_2)$ at `(w, p)` coincide. -/
theorem HasLeConLICQ.eq_of_isLeConKKTPoint {w : EuclideanSpace ℝ (Fin nw)}
    {p : EuclideanSpace ℝ (Fin np)} {lam₁ lam₂ : Fin ne → ℝ} {mu₁ mu₂ : Fin ni → ℝ}
    (hlicq : HasLeConLICQ h g w p) (hk₁ : IsLeConKKTPoint J h g w lam₁ mu₁ p)
    (hk₂ : IsLeConKKTPoint J h g w lam₂ mu₂ p) : lam₁ = lam₂ ∧ mu₁ = mu₂ := by
  have hoff : ∀ j, j ∉ leConActiveSet g w p → (mu₁ - mu₂) j = 0 := fun j hj ↦ by
    have hg_ne : g j (w, p) ≠ 0 := by rwa [mem_leConActiveSet_iff] at hj
    have hm1 : mu₁ j = 0 := (mul_eq_zero.1 (hk₁.2.2.1 j)).resolve_right hg_ne
    have hm2 : mu₂ j = 0 := (mul_eq_zero.1 (hk₂.2.2.1 j)).resolve_right hg_ne
    simp [hm1, hm2]
  have hdiff : (∑ i, (lam₁ - lam₂) i • fderiv ℝ (fun y ↦ h i (y, p)) w) +
      (∑ j, (mu₁ - mu₂) j • fderiv ℝ (fun y ↦ g j (y, p)) w) = 0 := by
    have hsub := sub_eq_zero.2 (hk₁.2.2.2.trans hk₂.2.2.2.symm)
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    abel_nf at hsub ⊢; exact hsub
  obtain ⟨hl, hm⟩ := (hasLeConLICQ_iff_forall_sum_eq_zero h g w p).1 hlicq _ _ hoff hdiff
  exact ⟨sub_eq_zero.1 hl, sub_eq_zero.1 hm⟩

/-- Under `HasLeConLICQ`, the KKT multiplier set `leConMultiplierSet` has at most one element. -/
theorem HasLeConLICQ.leConMultiplierSet_subsingleton {w : EuclideanSpace ℝ (Fin nw)}
    {p : EuclideanSpace ℝ (Fin np)} (hlicq : HasLeConLICQ h g w p) :
    (leConMultiplierSet J h g w p).Subsingleton := fun ⟨lam₁, mu₁⟩ hk₁ ⟨lam₂, mu₂⟩ hk₂ ↦ by
  obtain ⟨hl, hm⟩ := HasLeConLICQ.eq_of_isLeConKKTPoint J h g hlicq hk₁ hk₂
  exact Prod.ext hl hm

/-- Under `HasLeConLICQ`, the multiplier set $\mathcal{M}(p)$ at a KKT point `(w, lam, mu, p)` is
the singleton `{(lam, mu)}`. -/
theorem HasLeConLICQ.leConMultiplierSet_eq_singleton {w : EuclideanSpace ℝ (Fin nw)}
    {lam : Fin ne → ℝ} {mu : Fin ni → ℝ} {p : EuclideanSpace ℝ (Fin np)}
    (hlicq : HasLeConLICQ h g w p) (hkkt : IsLeConKKTPoint J h g w lam mu p) :
    leConMultiplierSet J h g w p = {(lam, mu)} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨hkkt, fun ⟨lam', mu'⟩ hk' ↦ by
    obtain ⟨hl, hm⟩ := HasLeConLICQ.eq_of_isLeConKKTPoint J h g hlicq hk' hkkt
    exact Prod.ext hl hm⟩

section SSOSC

variable (w : EuclideanSpace ℝ (Fin nw)) (lam : Fin ne → ℝ) (mu : Fin ni → ℝ)
  (p : EuclideanSpace ℝ (Fin np))

/-- Strong active constraint kernel consisting of vectors `q` orthogonal to all equality constraint
gradients and to all strongly active inequality gradients ($j \in \mathcal{A}(w, p)$ with
$\mu_j > 0$). -/
def leConStrongActiveKernel : Submodule ℝ (EuclideanSpace ℝ (Fin nw)) where
  carrier := {q | (∀ i, fderiv ℝ (fun y ↦ h i (y, p)) w q = 0) ∧
    (∀ j ∈ leConActiveSet g w p, 0 < mu j → fderiv ℝ (fun y ↦ g j (y, p)) w q = 0)}
  add_mem' ha hb := ⟨fun i ↦ by rw [map_add, ha.1 i, hb.1 i, add_zero],
    fun j hj hmu ↦ by rw [map_add, ha.2 j hj hmu, hb.2 j hj hmu, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ _ _ ↦ map_zero _⟩
  smul_mem' _ _ ha := ⟨fun i ↦ by rw [map_smul, ha.1 i, smul_zero],
    fun j hj hmu ↦ by rw [map_smul, ha.2 j hj hmu, smul_zero]⟩

/-- Carrier unfolding identity for `leConStrongActiveKernel`. -/
theorem leConStrongActiveKernel_def :
    (leConStrongActiveKernel h g w mu p : Set (EuclideanSpace ℝ (Fin nw))) =
      {q | (∀ i, fderiv ℝ (fun y ↦ h i (y, p)) w q = 0) ∧
        (∀ j ∈ leConActiveSet g w p, 0 < mu j → fderiv ℝ (fun y ↦ g j (y, p)) w q = 0)} := by rfl

/-- Membership characterization for `leConStrongActiveKernel`. -/
@[simp, grind =] theorem mem_leConStrongActiveKernel_iff (q : EuclideanSpace ℝ (Fin nw)) :
    q ∈ leConStrongActiveKernel h g w mu p ↔ (∀ i, fderiv ℝ (fun y ↦ h i (y, p)) w q = 0) ∧
      (∀ j ∈ leConActiveSet g w p, 0 < mu j → fderiv ℝ (fun y ↦ g j (y, p)) w q = 0) := by rfl

/-- Euclidean gradient inner-product characterization of `leConStrongActiveKernel`. -/
theorem mem_leConStrongActiveKernel_iff_gradient (q : EuclideanSpace ℝ (Fin nw)) :
    q ∈ leConStrongActiveKernel h g w mu p ↔ (∀ i, ⟪∇ (fun y ↦ h i (y, p)) w, q⟫_ℝ = 0) ∧
      (∀ j ∈ leConActiveSet g w p, 0 < mu j → ⟪∇ (fun y ↦ g j (y, p)) w, q⟫_ℝ = 0) := by
  have hi : ∀ (φ : EuclideanSpace ℝ (Fin nw) → ℝ), ⟪∇ φ w, q⟫_ℝ = fderiv ℝ φ w q := fun φ ↦ by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nw)) (∇ φ w) q = fderiv ℝ φ w q
    simp [gradient]
  simp only [mem_leConStrongActiveKernel_iff, hi]

/-- Inclusion of `(ofLeCon J h g).atParam p`'s active kernel into `leConStrongActiveKernel`. -/
theorem activeKernel_atParam_ofLeCon_le :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).activeKernel w ≤
      leConStrongActiveKernel h g w mu p := by
  intro q hq; rw [NonlinearProgram.mem_activeKernel_iff, activeSet_atParam_ofLeCon_eq] at hq
  refine (mem_leConStrongActiveKernel_iff h g w mu p q).2 ⟨fun i ↦ ?_, fun j hj _ ↦ ?_⟩
  · simpa only [fderiv_atParam_ofLeCon_eqCon] using hq.1 i
  · have h1 := hq.2 j hj; rwa [fderiv_atParam_ofLeCon_ineqCon, neg_apply, neg_eq_zero] at h1

/-- Strong second-order sufficient condition (SSOSC) under $g(w, p) \le 0$: strict positivity of
$\nabla^2_{ww} \mathcal{L}(w, \lambda, \mu, p)[q, q]$ for every nonzero
$q \in \mathrm{leConStrongActiveKernel}$. -/
def HasLeConSSOSC : Prop := ∀ q ∈ leConStrongActiveKernel h g w mu p, q ≠ 0 →
  0 < leConLagrangianSecondDeriv J h g w lam mu p q q

/-- Unfolding identity for `HasLeConSSOSC`. -/
theorem hasLeConSSOSC_def : HasLeConSSOSC J h g w lam mu p =
    (∀ q ∈ leConStrongActiveKernel h g w mu p, q ≠ 0 →
      0 < leConLagrangianSecondDeriv J h g w lam mu p q q) := by rfl

/-- Characterization of `HasLeConSSOSC`. -/
@[simp, grind =] theorem hasLeConSSOSC_iff : HasLeConSSOSC J h g w lam mu p ↔
    ∀ q ∈ leConStrongActiveKernel h g w mu p, q ≠ 0 →
      0 < leConLagrangianSecondDeriv J h g w lam mu p q q := by rfl

/-- Forward transfer from `HasLeConSSOSC` to `NonlinearProgram.HasSSOSC` on `ofLeCon` at
`(-lam, mu)`. -/
theorem HasLeConSSOSC.to_hasSSOSC {w : EuclideanSpace ℝ (Fin nw)} {lam : Fin ne → ℝ}
    {mu : Fin ni → ℝ} {p : EuclideanSpace ℝ (Fin np)} (hssosc : HasLeConSSOSC J h g w lam mu p) :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).HasSSOSC w (-lam) mu := fun q hq hne ↦ by
  rw [lagrangianSecondDeriv_atParam_ofLeCon_eq]
  exact hssosc q (activeKernel_atParam_ofLeCon_le J h g w mu p hq) hne

/-- Under strict complementarity, `NonlinearProgram.HasSSOSC` on `ofLeCon` at `(-lam, mu)` is
equivalent to `HasLeConSSOSC`. -/
theorem hasSSOSC_atParam_ofLeCon_iff_of_sc {w : EuclideanSpace ℝ (Fin nw)}
    {lam : Fin ne → ℝ} {mu : Fin ni → ℝ} {p : EuclideanSpace ℝ (Fin np)}
    (hsc : HasLeConStrictComplementarity g w mu p) :
    ((ParametricNonlinearProgram.ofLeCon J h g).atParam p).HasSSOSC w (-lam) mu ↔
      HasLeConSSOSC J h g w lam mu p := by
  refine ⟨fun hss q hq hne ↦ ?_, fun hss ↦ hss.to_hasSSOSC J h g⟩
  rw [← lagrangianSecondDeriv_atParam_ofLeCon_eq J h g]; apply hss q _ hne
  rw [NonlinearProgram.mem_activeKernel_iff, activeSet_atParam_ofLeCon_eq]
  rw [mem_leConStrongActiveKernel_iff] at hq
  refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
  · simpa only [fderiv_atParam_ofLeCon_eqCon] using hq.1 i
  · rw [fderiv_atParam_ofLeCon_ineqCon, neg_apply, neg_eq_zero]; exact hq.2 j hj (hsc j hj)

/-- Coordinate Hessian-matrix quadratic-form characterization of `HasLeConSSOSC`. -/
theorem hasLeConSSOSC_iff_matrix : HasLeConSSOSC J h g w lam mu p ↔
    ∀ q : Fin nw → ℝ, WithLp.toLp 2 q ∈ leConStrongActiveKernel h g w mu p → q ≠ 0 →
      0 < q ⬝ᵥ (hessianMatrix (fun y ↦ leConLagrangian J h g y lam mu p) w *ᵥ q) := by
  refine ⟨fun hss q hq hne ↦ ?_, fun hss q hq hne ↦ ?_⟩
  · simpa only [leConLagrangianSecondDeriv_def, fderiv_fderiv_eq_dotProduct_mulVec] using
      hss (WithLp.toLp 2 q) hq fun h0 ↦ hne (by simpa using congr_arg WithLp.ofLp h0)
  · rw [leConLagrangianSecondDeriv_def, fderiv_fderiv_eq_dotProduct_mulVec]
    exact hss q.ofLp (by simpa using hq) fun h0 ↦ hne (by ext k; exact congr_fun h0 k)

end SSOSC

end LeConBridge

end Papers.arxiv_2305_19448
