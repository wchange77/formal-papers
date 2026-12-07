module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D

/-!
# Discrete Grid Spaces, Finite-Difference Calculus, and Discrete Poincaré Inequality

This module formalizes the two-dimensional uniform collocation grid $\Omega_h$ on $[0, 1]^2$ with
spacing $h = 1/N$ ($N \ge 1$), the discrete $L_2$ function space $D_h$, the homogeneous Dirichlet
subspace $D_{0,h}$, boundary-zeroing projection $\pi_0$, directional shift operators
$\tau_x^\pm, \tau_y^\pm$, forward and backward finite-difference operators $\nabla_\pm$, the
discrete Laplacian $\Delta_h$, and the discrete calculus lemmas culminating in the mesh-uniform
discrete Poincaré inequality $\|u\|_h \le 2 \|u\|_{\nabla, h}$.

## Main declarations

* `Papers.arxiv_2604_15398.GridPoint`, `Papers.arxiv_2604_15398.gridStep`,
  `Papers.arxiv_2604_15398.Dh`, `Papers.arxiv_2604_15398.isBoundaryPoint`,
  `Papers.arxiv_2604_15398.D0hSubmodule`, `Papers.arxiv_2604_15398.D0h`,
  `Papers.arxiv_2604_15398.projZeroBoundary`:
  collocation grid indexing, weighted discrete $L_2$ space, and zero-boundary subspace.
* `Papers.arxiv_2604_15398.shiftXPos`, `Papers.arxiv_2604_15398.shiftXNeg`,
  `Papers.arxiv_2604_15398.shiftYPos`, `Papers.arxiv_2604_15398.shiftYNeg`,
  `Papers.arxiv_2604_15398.diffXPos`, `Papers.arxiv_2604_15398.diffYPos`,
  `Papers.arxiv_2604_15398.diffXNeg`, `Papers.arxiv_2604_15398.diffYNeg`,
  `Papers.arxiv_2604_15398.discreteLaplacian`: shift, finite-difference, and discrete
  Laplace operators.
* `Papers.arxiv_2604_15398.gradInner`, `Papers.arxiv_2604_15398.gradNorm`: discrete
  gradient inner product and norm on $D_{0,h}$.
* `Papers.arxiv_2604_15398.shiftXPos_adjoint`, `Papers.arxiv_2604_15398.shiftYPos_adjoint`,
  `Papers.arxiv_2604_15398.shiftXNeg_comp_diffXPos`,
  `Papers.arxiv_2604_15398.shiftYNeg_comp_diffYPos`,
  `Papers.arxiv_2604_15398.diffXPos_mul`, `Papers.arxiv_2604_15398.diffYPos_mul`,
  `Papers.arxiv_2604_15398.inner_diffXPos_one_eq_zero`,
  `Papers.arxiv_2604_15398.inner_diffYPos_one_eq_zero`,
  `Papers.arxiv_2604_15398.inner_diffXPos_eq_neg_inner_diffXNeg`,
  `Papers.arxiv_2604_15398.inner_diffYPos_eq_neg_inner_diffYNeg`: discrete shift adjointness,
  gradient polarity reversal, discrete product rules, zero-integral property, and discrete
  integration by parts.
* `Papers.arxiv_2604_15398.norm_le_two_gradNorm`,
  `Papers.arxiv_2604_15398.exists_discretePoincare_const`: mesh-uniform discrete Poincaré
  inequality on $D_{0,h}$.

## Source correspondence

Corresponds to Section 2 (`paper.tex`, `arXiv:2604.15398v1`):
* Eqs. (3)–(8): `GridPoint`, `gridStep`, `Dh`, `D0hSubmodule`, `D0h`, `diffXPos`, `diffYPos`,
  `diffXNeg`, `diffYNeg`, `gradInner`, `gradNorm`, `discreteLaplacian`.
* Eq. (9): `shiftXPos`, `shiftXNeg`, `shiftYPos`, `shiftYNeg`.
* `\label{lem:shifts-are-adjoin}`: `shiftXPos_adjoint`, `shiftYPos_adjoint`.
* `\label{lem:shift-flips-gradient-polarity}`: `shiftXNeg_comp_diffXPos`,
  `shiftYNeg_comp_diffYPos`.
* `\label{lem:discrete-product-rule}`: `diffXPos_mul`, `diffYPos_mul`, `diffXNeg_mul`,
  `diffYNeg_mul`.
* `\label{lem:zero-gradient-integral}`: `inner_diffXPos_one_eq_zero`, `inner_diffYPos_one_eq_zero`.
* `\label{lem:discrete-by-parts}`: `inner_diffXPos_eq_neg_inner_diffXNeg`,
  `inner_diffYPos_eq_neg_inner_diffYNeg`,
  `inner_diffXPos_eq_neg_inner_diffXNeg_add_boundary`,
  `inner_diffYPos_eq_neg_inner_diffYNeg_add_boundary`.
* `\label{thm:discrete-poincare}`: `norm_le_two_gradNorm`, `exists_discretePoincare_const`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

/-! ### 1. Collocation Grid and Weighted Discrete $L_2$ Spaces -/

/-- Index type `Fin (N + 1) × Fin (N + 1)` representing the uniform collocation grid
$\Omega_h = \{(ih, jh) : 0 \le i, j \le N\}$ on $[0, 1]^2$. -/
abbrev GridPoint (N : ℕ) : Type :=
  Fin (N + 1) × Fin (N + 1)

/-- Uniform grid spacing $h = 1 / N$. -/
def gridStep (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹

theorem gridStep_def (N : ℕ) : gridStep N = (N : ℝ)⁻¹ :=
  rfl

lemma gridStep_pos (N : ℕ) [NeZero N] : 0 < gridStep N := by
  rw [gridStep_def]
  exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))

lemma gridStep_ne_zero (N : ℕ) [NeZero N] : gridStep N ≠ 0 :=
  (gridStep_pos N).ne'

lemma gridStep_sq_pos (N : ℕ) [NeZero N] : 0 < (gridStep N) ^ 2 :=
  sq_pos_of_pos (gridStep_pos N)

instance instFactGridStepSqPos (N : ℕ) [NeZero N] : Fact (0 < (gridStep N) ^ 2) :=
  ⟨gridStep_sq_pos N⟩

/-- The space $D_h$ of real-valued functions on $\Omega_h$ endowed with the $h^2$-weighted
discrete $L_2$ inner product $(u, v)_h = h^2 \sum_{p \in \Omega_h} u(p) v(p)$. -/
abbrev Dh (N : ℕ) : Type :=
  DiscreteL2Space (GridPoint N) ((gridStep N) ^ 2)

/-- Predicate asserting that a grid index $(i, j)$ lies on the boundary $\partial\Omega_h$, i.e.
$i \in \{0, N\}$ or $j \in \{0, N\}$. -/
def isBoundaryPoint {N : ℕ} (p : GridPoint N) : Prop :=
  p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N

lemma isBoundaryPoint_iff {N : ℕ} (p : GridPoint N) :
    isBoundaryPoint p ↔ p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N :=
  Iff.rfl

instance instDecidablePredIsBoundaryPoint (N : ℕ) : DecidablePred (@isBoundaryPoint N) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Pointwise multiplication of grid functions in $D_h$. -/
def mulDh {N : ℕ} (u v : Dh N) : Dh N :=
  ⟨fun p ↦ u p * v p⟩

@[simp, grind =]
lemma mulDh_apply {N : ℕ} (u v : Dh N) (p : GridPoint N) : mulDh u v p = u p * v p :=
  rfl

/-- Constant-one function $1 \in D_h$. -/
def oneDh (N : ℕ) : Dh N :=
  ⟨fun _ ↦ 1⟩

@[simp, grind =]
lemma oneDh_apply (N : ℕ) (p : GridPoint N) : oneDh N p = 1 :=
  rfl

/-- The submodule $D_{0,h} = \{ u \in D_h : u|_{\partial\Omega_h} = 0 \}$ of grid functions
vanishing on the discrete boundary. -/
def D0hSubmodule (N : ℕ) : Submodule ℝ (Dh N) where
  carrier := { u : Dh N | ∀ p : GridPoint N, isBoundaryPoint p → u p = 0 }
  zero_mem' _ _ := rfl
  add_mem' hu hv p hp := by simp [hu p hp, hv p hp]
  smul_mem' r _ hu p hp := by simp [hu p hp]

@[simp, grind =]
lemma mem_D0hSubmodule_iff {N : ℕ} {u : Dh N} :
    u ∈ D0hSubmodule N ↔ ∀ p : GridPoint N, isBoundaryPoint p → u p = 0 :=
  Iff.rfl

/-- The Hilbert space $D_{0,h}$ of discrete functions vanishing on $\partial\Omega_h$, equipped
with the discrete gradient inner product $(u, v)_{\nabla, h}$. -/
@[ext]
structure D0h (N : ℕ) where
  /-- Underlying grid function in $D_h$. -/
  val : Dh N
  /-- Vanishing condition on $\partial\Omega_h$. -/
  mem : val ∈ D0hSubmodule N

namespace D0h

variable {N : ℕ}

instance instCoeTC : Coe (D0h N) (Dh N) := ⟨D0h.val⟩

lemma val_injective : Function.Injective (@D0h.val N) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ rfl
  rfl

instance instZero : Zero (D0h N) := ⟨⟨0, (D0hSubmodule N).zero_mem⟩⟩
instance instAdd : Add (D0h N) := ⟨fun u v ↦ ⟨u.val + v.val, (D0hSubmodule N).add_mem u.mem v.mem⟩⟩
instance instNeg : Neg (D0h N) := ⟨fun u ↦ ⟨-u.val, (D0hSubmodule N).neg_mem u.mem⟩⟩
instance instSub : Sub (D0h N) := ⟨fun u v ↦ ⟨u.val - v.val, (D0hSubmodule N).sub_mem u.mem v.mem⟩⟩
instance instSMulNat : SMul ℕ (D0h N) :=
  ⟨fun n u ↦ ⟨n • u.val, (D0hSubmodule N).toAddSubmonoid.nsmul_mem u.mem n⟩⟩
instance instSMulInt : SMul ℤ (D0h N) :=
  ⟨fun n u ↦ ⟨n • u.val, (D0hSubmodule N).toAddSubgroup.zsmul_mem u.mem n⟩⟩
instance instSMulReal : SMul ℝ (D0h N) :=
  ⟨fun r u ↦ ⟨r • u.val, (D0hSubmodule N).smul_mem r u.mem⟩⟩

@[simp, grind =] lemma val_zero : (0 : D0h N).val = 0 := rfl
@[simp, grind =] lemma val_add (u v : D0h N) : (u + v).val = u.val + v.val := rfl
@[simp, grind =] lemma val_neg (u : D0h N) : (-u).val = -u.val := rfl
@[simp, grind =] lemma val_sub (u v : D0h N) : (u - v).val = u.val - v.val := rfl
@[simp, grind =] lemma val_smul (r : ℝ) (u : D0h N) : (r • u).val = r • u.val := rfl

instance instAddCommGroup : AddCommGroup (D0h N) :=
  Function.Injective.addCommGroup D0h.val val_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (D0h N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' D0h.val fun _ _ ↦ rfl) val_injective (fun _ _ ↦ rfl)

/-- Canonical `ℝ`-linear equivalence between `D0h N` and `D0hSubmodule N`. -/
def toSubmoduleEquiv (N : ℕ) : D0h N ≃ₗ[ℝ] D0hSubmodule N where
  toFun u := ⟨u.val, u.mem⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional [Finite (GridPoint N)] : FiniteDimensional ℝ (D0h N) :=
  Module.Finite.equiv (toSubmoduleEquiv N).symm

end D0h

/-- The projection $\pi_0 : D_h \to D_{0,h}$ setting boundary values to zero and preserving
interior values. -/
def projZeroBoundary (N : ℕ) : Dh N →ₗ[ℝ] D0h N where
  toFun u :=
    ⟨⟨fun p ↦ if isBoundaryPoint p then 0 else u p⟩, fun p hp ↦ by simp [hp]⟩
  map_add' u v := by
    ext p
    by_cases hp : isBoundaryPoint p <;> simp [hp]
  map_smul' r u := by
    ext p
    by_cases hp : isBoundaryPoint p <;> simp [hp]

@[simp, grind =]
lemma projZeroBoundary_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    (projZeroBoundary N u).val p = if isBoundaryPoint p then 0 else u p :=
  rfl

lemma inner_projZeroBoundary_eq {N : ℕ} [NeZero N] (w : Dh N) (u : D0h N) :
    ⟪(projZeroBoundary N w).val, u.val⟫ = ⟪w, u.val⟫ := by
  rw [DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : isBoundaryPoint p
  · simp [hp, u.mem p hp]
  · simp [hp]

/-! ### 2. Shift Operators and Finite-Difference Operators -/

/-- Forward shift $\tau_x^+$ in the $x$-direction, extended by zero at $i = N$. -/
def shiftXPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦ if h : p.1.1 < N then u (⟨p.1.1 + 1, by omega⟩, p.2) else 0⟩
  map_add' u v := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Backward shift $\tau_x^-$ in the $x$-direction, extended by zero at $i = 0$. -/
def shiftXNeg (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦ if h : 0 < p.1.1 then u (⟨p.1.1 - 1, by omega⟩, p.2) else 0⟩
  map_add' u v := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Forward shift $\tau_y^+$ in the $y$-direction, extended by zero at $j = N$. -/
def shiftYPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦ if h : p.2.1 < N then u (p.1, ⟨p.2.1 + 1, by omega⟩) else 0⟩
  map_add' u v := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Backward shift $\tau_y^-$ in the $y$-direction, extended by zero at $j = 0$. -/
def shiftYNeg (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦ if h : 0 < p.2.1 then u (p.1, ⟨p.2.1 - 1, by omega⟩) else 0⟩
  map_add' u v := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

@[simp, grind =]
lemma shiftXPos_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    shiftXPos N u p = if h : p.1.1 < N then u (⟨p.1.1 + 1, by omega⟩, p.2) else 0 :=
  rfl

@[simp, grind =]
lemma shiftXNeg_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    shiftXNeg N u p = if h : 0 < p.1.1 then u (⟨p.1.1 - 1, by omega⟩, p.2) else 0 :=
  rfl

@[simp, grind =]
lemma shiftYPos_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    shiftYPos N u p = if h : p.2.1 < N then u (p.1, ⟨p.2.1 + 1, by omega⟩) else 0 :=
  rfl

@[simp, grind =]
lemma shiftYNeg_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    shiftYNeg N u p = if h : 0 < p.2.1 then u (p.1, ⟨p.2.1 - 1, by omega⟩) else 0 :=
  rfl

/-- Forward finite difference $\nabla_{x+} u_{i,j} = (u_{i+1,j} - u_{i,j}) / h$ for $i < N$
and $0$ for $i = N$. -/
def diffXPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u :=
    ⟨fun p ↦ if h : p.1.1 < N then
      (u (⟨p.1.1 + 1, by omega⟩, p.2) - u p) / gridStep N else 0⟩
  map_add' u v := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Forward finite difference $\nabla_{y+} u_{i,j} = (u_{i,j+1} - u_{i,j}) / h$ for $j < N$
and $0$ for $j = N$. -/
def diffYPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u :=
    ⟨fun p ↦ if h : p.2.1 < N then
      (u (p.1, ⟨p.2.1 + 1, by omega⟩) - u p) / gridStep N else 0⟩
  map_add' u v := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Backward finite difference $\nabla_{x-} u_{i,j} = (u_{i,j} - u_{i-1,j}) / h$ for $i > 0$
and $0$ for $i = 0$. -/
def diffXNeg (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u :=
    ⟨fun p ↦ if h : 0 < p.1.1 then
      (u p - u (⟨p.1.1 - 1, by omega⟩, p.2)) / gridStep N else 0⟩
  map_add' u v := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Backward finite difference $\nabla_{y-} u_{i,j} = (u_{i,j} - u_{i,j-1}) / h$ for $j > 0$
and $0$ for $j = 0$. -/
def diffYNeg (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u :=
    ⟨fun p ↦ if h : 0 < p.2.1 then
      (u p - u (p.1, ⟨p.2.1 - 1, by omega⟩)) / gridStep N else 0⟩
  map_add' u v := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext p
    simp only [DiscreteL2Space.mk_apply, DiscreteL2Space.smul_apply, RingHom.id_apply]
    split_ifs <;> ring

@[simp, grind =]
lemma diffXPos_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    diffXPos N u p = if h : p.1.1 < N then
      (u (⟨p.1.1 + 1, by omega⟩, p.2) - u p) / gridStep N else 0 :=
  rfl

@[simp, grind =]
lemma diffYPos_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    diffYPos N u p = if h : p.2.1 < N then
      (u (p.1, ⟨p.2.1 + 1, by omega⟩) - u p) / gridStep N else 0 :=
  rfl

@[simp, grind =]
lemma diffXNeg_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    diffXNeg N u p = if h : 0 < p.1.1 then
      (u p - u (⟨p.1.1 - 1, by omega⟩, p.2)) / gridStep N else 0 :=
  rfl

@[simp, grind =]
lemma diffYNeg_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    diffYNeg N u p = if h : 0 < p.2.1 then
      (u p - u (p.1, ⟨p.2.1 - 1, by omega⟩)) / gridStep N else 0 :=
  rfl

/-- Discrete Laplace operator
$\Delta_h u = \nabla_{x+}(\nabla_{x-} u) + \nabla_{y+}(\nabla_{y-} u)$. -/
def discreteLaplacian (N : ℕ) : Dh N →ₗ[ℝ] Dh N :=
  diffXPos N ∘ₗ diffXNeg N + diffYPos N ∘ₗ diffYNeg N

lemma discreteLaplacian_apply {N : ℕ} (u : Dh N) (p : GridPoint N) :
    discreteLaplacian N u p =
      diffXPos N (diffXNeg N u) p + diffYPos N (diffYNeg N u) p :=
  rfl

/-! ### 3. Discrete Shift and Difference Calculus Identities -/

/-- Adjointness of $\tau_x^+$ and $\tau_x^-$ in $(D_h, (\cdot, \cdot)_h)$. -/
theorem shiftXPos_adjoint {N : ℕ} [NeZero N] (u v : Dh N) :
    ⟪shiftXPos N u, v⟫ = ⟪u, shiftXNeg N v⟫ := by
  rw [DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (N + 1) ↦ shiftXPos N u (i, j) * v (i, j)),
    Fin.sum_univ_succ (f := fun i : Fin (N + 1) ↦ u (i, j) * shiftXNeg N v (i, j))]
  simp only [shiftXPos_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
    shiftXNeg_apply, Fin.val_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i.castSucc : Fin (N + 1)).1 < N := i.2
  have hi' : 0 < (i.succ : Fin (N + 1)).1 := Nat.succ_pos i.1
  rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi')]
  rfl

/-- Adjointness of $\tau_y^+$ and $\tau_y^-$ in $(D_h, (\cdot, \cdot)_h)$. -/
theorem shiftYPos_adjoint {N : ℕ} [NeZero N] (u v : Dh N) :
    ⟪shiftYPos N u, v⟫ = ⟪u, shiftYNeg N v⟫ := by
  rw [DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc (f := fun j : Fin (N + 1) ↦ shiftYPos N u (i, j) * v (i, j)),
    Fin.sum_univ_succ (f := fun j : Fin (N + 1) ↦ u (i, j) * shiftYNeg N v (i, j))]
  simp only [shiftYPos_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
    shiftYNeg_apply, Fin.val_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j.castSucc : Fin (N + 1)).1 < N := j.2
  have hj' : 0 < (j.succ : Fin (N + 1)).1 := Nat.succ_pos j.1
  rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj')]
  rfl

/-- Backward shift flips forward $x$-difference polarity:
$\tau_x^- \circ \nabla_{x+} = \nabla_{x-}$. -/
theorem shiftXNeg_comp_diffXPos {N : ℕ} (u : Dh N) :
    shiftXNeg N (diffXPos N u) = diffXNeg N u := by
  ext ⟨i, j⟩
  rcases i with ⟨_ | k, hk⟩
  · simp
  · have hlt : k < N := Nat.lt_of_succ_lt_succ hk
    simp [hlt]

/-- Backward shift flips forward $y$-difference polarity:
$\tau_y^- \circ \nabla_{y+} = \nabla_{y-}$. -/
theorem shiftYNeg_comp_diffYPos {N : ℕ} (u : Dh N) :
    shiftYNeg N (diffYPos N u) = diffYNeg N u := by
  ext ⟨i, j⟩
  rcases j with ⟨_ | k, hk⟩
  · simp
  · have hlt : k < N := Nat.lt_of_succ_lt_succ hk
    simp [hlt]

/-- Discrete forward product rule in $x$:
$\nabla_{x+}(uv) = (\nabla_{x+} u) v + (\tau_x^+ u)(\nabla_{x+} v)$. -/
theorem diffXPos_mul {N : ℕ} (u v : Dh N) :
    diffXPos N (mulDh u v) =
      mulDh (diffXPos N u) v + mulDh (shiftXPos N u) (diffXPos N v) := by
  ext p
  simp only [diffXPos_apply, mulDh_apply, shiftXPos_apply, DiscreteL2Space.add_apply]
  split_ifs
  · ring
  · simp

/-- Discrete forward product rule in $y$:
$\nabla_{y+}(uv) = (\nabla_{y+} u) v + (\tau_y^+ u)(\nabla_{y+} v)$. -/
theorem diffYPos_mul {N : ℕ} (u v : Dh N) :
    diffYPos N (mulDh u v) =
      mulDh (diffYPos N u) v + mulDh (shiftYPos N u) (diffYPos N v) := by
  ext p
  simp only [diffYPos_apply, mulDh_apply, shiftYPos_apply, DiscreteL2Space.add_apply]
  split_ifs
  · ring
  · simp

/-- Discrete backward product rule in $x$:
$\nabla_{x-}(uv) = (\nabla_{x-} u) v + (\tau_x^- u)(\nabla_{x-} v)$. -/
theorem diffXNeg_mul {N : ℕ} (u v : Dh N) :
    diffXNeg N (mulDh u v) =
      mulDh (diffXNeg N u) v + mulDh (shiftXNeg N u) (diffXNeg N v) := by
  ext p
  simp only [diffXNeg_apply, mulDh_apply, shiftXNeg_apply, DiscreteL2Space.add_apply]
  split_ifs
  · ring
  · simp

/-- Discrete backward product rule in $y$:
$\nabla_{y-}(uv) = (\nabla_{y-} u) v + (\tau_y^- u)(\nabla_{y-} v)$. -/
theorem diffYNeg_mul {N : ℕ} (u v : Dh N) :
    diffYNeg N (mulDh u v) =
      mulDh (diffYNeg N u) v + mulDh (shiftYNeg N u) (diffYNeg N v) := by
  ext p
  simp only [diffYNeg_apply, mulDh_apply, shiftYNeg_apply, DiscreteL2Space.add_apply]
  split_ifs
  · ring
  · simp

private lemma fin_sum_sub_endpoints {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsub : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
        f (Fin.last m).castSucc - f 0 := ih (fun k : Fin (m + 1) ↦ f k.castSucc)
    rw [hsub, Fin.succ_last]
    ring

/-- Telescoping sum of $\nabla_{x+} w$ along rows with boundary evaluation. -/
lemma inner_diffXPos_one_eq_boundary {N : ℕ} [NeZero N] (w : Dh N) :
    ⟪diffXPos N w, oneDh N⟫ =
      gridStep N * ∑ j : Fin (N + 1), (w (Fin.last N, j) - w (0, j)) := by
  rw [DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type_right]
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  have hrow : ∀ j : Fin (N + 1),
      ∑ i : Fin (N + 1), diffXPos N w (i, j) * oneDh N (i, j) =
        (w (Fin.last N, j) - w (0, j)) / gridStep N := by
    intro j
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (N + 1) ↦ diffXPos N w (i, j) * oneDh N (i, j))]
    have hlast : diffXPos N w (Fin.last N, j) * oneDh N (Fin.last N, j) = 0 := by simp
    rw [hlast, add_zero]
    have hterm : ∀ i : Fin N,
        diffXPos N w (i.castSucc, j) * oneDh N (i.castSucc, j) =
          (w (i.succ, j) - w (i.castSucc, j)) / gridStep N := by
      intro i
      have hi : (i.castSucc : Fin (N + 1)).1 < N := i.2
      simp only [diffXPos_apply, oneDh_apply, mul_one]
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      rfl
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    exact fin_sum_sub_endpoints (fun k : Fin (N + 1) ↦ w (k, j))
  simp_rw [hrow, ← Finset.sum_div]
  field_simp [hh]

/-- Telescoping sum of $\nabla_{y+} w$ along columns with boundary evaluation. -/
lemma inner_diffYPos_one_eq_boundary {N : ℕ} [NeZero N] (w : Dh N) :
    ⟪diffYPos N w, oneDh N⟫ =
      gridStep N * ∑ i : Fin (N + 1), (w (i, Fin.last N) - w (i, 0)) := by
  rw [DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type]
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  have hcol : ∀ i : Fin (N + 1),
      ∑ j : Fin (N + 1), diffYPos N w (i, j) * oneDh N (i, j) =
        (w (i, Fin.last N) - w (i, 0)) / gridStep N := by
    intro i
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (N + 1) ↦ diffYPos N w (i, j) * oneDh N (i, j))]
    have hlast : diffYPos N w (i, Fin.last N) * oneDh N (i, Fin.last N) = 0 := by simp
    rw [hlast, add_zero]
    have hterm : ∀ j : Fin N,
        diffYPos N w (i, j.castSucc) * oneDh N (i, j.castSucc) =
          (w (i, j.succ) - w (i, j.castSucc)) / gridStep N := by
      intro j
      have hj : (j.castSucc : Fin (N + 1)).1 < N := j.2
      simp only [diffYPos_apply, oneDh_apply, mul_one]
      rw [dite_eq_left_of_eq_true (eq_true hj)]
      rfl
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    exact fin_sum_sub_endpoints (fun k : Fin (N + 1) ↦ w (i, k))
  simp_rw [hcol, ← Finset.sum_div]
  field_simp [hh]

/-- Zero discrete integral of forward $x$-difference for functions in $D_{0,h}$. -/
theorem inner_diffXPos_one_eq_zero {N : ℕ} [NeZero N] {u : Dh N} (hu : u ∈ D0hSubmodule N) :
    ⟪diffXPos N u, oneDh N⟫ = 0 := by
  rw [inner_diffXPos_one_eq_boundary]
  have hsum : ∑ j : Fin (N + 1), (u (Fin.last N, j) - u (0, j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : u (Fin.last N, j) = 0 := hu _ (Or.inr (Or.inl rfl))
    have h0 : u (0, j) = 0 := hu _ (Or.inl rfl)
    simp [h1, h0]
  rw [hsum, mul_zero]

/-- Zero discrete integral of forward $y$-difference for functions in $D_{0,h}$. -/
theorem inner_diffYPos_one_eq_zero {N : ℕ} [NeZero N] {u : Dh N} (hu : u ∈ D0hSubmodule N) :
    ⟪diffYPos N u, oneDh N⟫ = 0 := by
  rw [inner_diffYPos_one_eq_boundary]
  have hsum : ∑ i : Fin (N + 1), (u (i, Fin.last N) - u (i, 0)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : u (i, Fin.last N) = 0 := hu _ (Or.inr (Or.inr (Or.inr rfl)))
    have h0 : u (i, 0) = 0 := hu _ (Or.inr (Or.inr (Or.inl rfl)))
    simp [h1, h0]
  rw [hsum, mul_zero]

lemma inner_mulDh_one_eq_inner {N : ℕ} [NeZero N] (a b : Dh N) :
    ⟪mulDh a b, oneDh N⟫ = ⟪a, b⟫ := by
  rw [DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  simp

/-- Discrete summation by parts in $x$ with explicit boundary terms. -/
theorem inner_diffXPos_eq_neg_inner_diffXNeg_add_boundary {N : ℕ} [NeZero N] (u v : Dh N) :
    ⟪diffXPos N u, v⟫ =
      -⟪u, diffXNeg N v⟫ +
        gridStep N * ∑ j : Fin (N + 1), (u (Fin.last N, j) * v (Fin.last N, j) -
          u (0, j) * v (0, j)) := by
  have hprod := congrArg (fun z ↦ ⟪z, oneDh N⟫) (diffXPos_mul u v)
  rw [inner_diffXPos_one_eq_boundary, inner_add_left, inner_mulDh_one_eq_inner,
    inner_mulDh_one_eq_inner, shiftXPos_adjoint, shiftXNeg_comp_diffXPos] at hprod
  simp only [mulDh_apply] at hprod
  linarith

/-- Discrete summation by parts in $y$ with explicit boundary terms. -/
theorem inner_diffYPos_eq_neg_inner_diffYNeg_add_boundary {N : ℕ} [NeZero N] (u v : Dh N) :
    ⟪diffYPos N u, v⟫ =
      -⟪u, diffYNeg N v⟫ +
        gridStep N * ∑ i : Fin (N + 1), (u (i, Fin.last N) * v (i, Fin.last N) -
          u (i, 0) * v (i, 0)) := by
  have hprod := congrArg (fun z ↦ ⟪z, oneDh N⟫) (diffYPos_mul u v)
  rw [inner_diffYPos_one_eq_boundary, inner_add_left, inner_mulDh_one_eq_inner,
    inner_mulDh_one_eq_inner, shiftYPos_adjoint, shiftYNeg_comp_diffYPos] at hprod
  simp only [mulDh_apply] at hprod
  linarith

/-- Discrete integration by parts in $x$: $(\nabla_{x+} u, v)_h = -(u, \nabla_{x-} v)_h$ whenever
$u v \in D_{0,h}$. -/
theorem inner_diffXPos_eq_neg_inner_diffXNeg {N : ℕ} [NeZero N] {u v : Dh N}
    (huv : mulDh u v ∈ D0hSubmodule N) :
    ⟪diffXPos N u, v⟫ = -⟪u, diffXNeg N v⟫ := by
  have hprod := congrArg (fun z ↦ ⟪z, oneDh N⟫) (diffXPos_mul u v)
  rw [inner_diffXPos_one_eq_zero huv, inner_add_left, inner_mulDh_one_eq_inner,
    inner_mulDh_one_eq_inner, shiftXPos_adjoint, shiftXNeg_comp_diffXPos] at hprod
  linarith

/-- Discrete integration by parts in $y$: $(\nabla_{y+} u, v)_h = -(u, \nabla_{y-} v)_h$ whenever
$u v \in D_{0,h}$. -/
theorem inner_diffYPos_eq_neg_inner_diffYNeg {N : ℕ} [NeZero N] {u v : Dh N}
    (huv : mulDh u v ∈ D0hSubmodule N) :
    ⟪diffYPos N u, v⟫ = -⟪u, diffYNeg N v⟫ := by
  have hprod := congrArg (fun z ↦ ⟪z, oneDh N⟫) (diffYPos_mul u v)
  rw [inner_diffYPos_one_eq_zero huv, inner_add_left, inner_mulDh_one_eq_inner,
    inner_mulDh_one_eq_inner, shiftYPos_adjoint, shiftYNeg_comp_diffYPos] at hprod
  linarith

lemma mulDh_mem_D0h_of_left {N : ℕ} {u : Dh N} (hu : u ∈ D0hSubmodule N) (v : Dh N) :
    mulDh u v ∈ D0hSubmodule N := by
  intro p hp
  simp [hu p hp]

lemma mulDh_mem_D0h_of_right {N : ℕ} (u : Dh N) {v : Dh N} (hv : v ∈ D0hSubmodule N) :
    mulDh u v ∈ D0hSubmodule N := by
  intro p hp
  simp [hv p hp]

/-! ### 4. Forward/Backward Difference Norm Equivalence and Discrete Gradient Inner Product -/

/-- Forward and backward $x$-difference inner products agree on all of $D_h$. -/
lemma inner_diffXPos_eq_inner_diffXNeg {N : ℕ} [NeZero N] (u v : Dh N) :
    ⟪diffXPos N u, diffXPos N v⟫ = ⟪diffXNeg N u, diffXNeg N v⟫ := by
  rw [DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (N + 1) ↦ diffXPos N u (i, j) * diffXPos N v (i, j)),
    Fin.sum_univ_succ (f := fun i : Fin (N + 1) ↦ diffXNeg N u (i, j) * diffXNeg N v (i, j))]
  simp only [diffXPos_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero,
    diffXNeg_apply, Fin.val_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i.castSucc : Fin (N + 1)).1 < N := i.2
  have hi' : 0 < (i.succ : Fin (N + 1)).1 := Nat.succ_pos i.1
  simp only [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi')]
  rfl

/-- Forward and backward $y$-difference inner products agree on all of $D_h$. -/
lemma inner_diffYPos_eq_inner_diffYNeg {N : ℕ} [NeZero N] (u v : Dh N) :
    ⟪diffYPos N u, diffYPos N v⟫ = ⟪diffYNeg N u, diffYNeg N v⟫ := by
  rw [DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc (f := fun j : Fin (N + 1) ↦ diffYPos N u (i, j) * diffYPos N v (i, j)),
    Fin.sum_univ_succ (f := fun j : Fin (N + 1) ↦ diffYNeg N u (i, j) * diffYNeg N v (i, j))]
  simp only [diffYPos_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero,
    diffYNeg_apply, Fin.val_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j.castSucc : Fin (N + 1)).1 < N := j.2
  have hj' : 0 < (j.succ : Fin (N + 1)).1 := Nat.succ_pos j.1
  simp only [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj')]
  rfl

lemma norm_diffXPos_eq_norm_diffXNeg {N : ℕ} [NeZero N] (u : Dh N) :
    ‖diffXPos N u‖ = ‖diffXNeg N u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_diffXPos_eq_inner_diffXNeg]

lemma norm_diffYPos_eq_norm_diffYNeg {N : ℕ} [NeZero N] (u : Dh N) :
    ‖diffYPos N u‖ = ‖diffYNeg N u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_diffYPos_eq_inner_diffYNeg]

/-- Discrete gradient inner product $(u, v)_{\nabla, h} = (\nabla_{x+} u, \nabla_{x+} v)_h +
(\nabla_{y+} u, \nabla_{y+} v)_h$. -/
def gradInner {N : ℕ} [NeZero N] (u v : Dh N) : ℝ :=
  ⟪diffXPos N u, diffXPos N v⟫ + ⟪diffYPos N u, diffYPos N v⟫

/-- Discrete gradient seminorm $\|u\|_{\nabla, h} = \sqrt{(u, u)_{\nabla, h}}$. -/
def gradNorm {N : ℕ} [NeZero N] (u : Dh N) : ℝ :=
  Real.sqrt (gradInner u u)

lemma gradInner_self_eq_norm_sq {N : ℕ} [NeZero N] (u : Dh N) :
    gradInner u u = ‖diffXPos N u‖ ^ 2 + ‖diffYPos N u‖ ^ 2 := by
  simp [gradInner]

lemma gradInner_self_nonneg {N : ℕ} [NeZero N] (u : Dh N) : 0 ≤ gradInner u u := by
  rw [gradInner_self_eq_norm_sq]
  positivity

lemma gradNorm_sq {N : ℕ} [NeZero N] (u : Dh N) : gradNorm u ^ 2 = gradInner u u :=
  Real.sq_sqrt (gradInner_self_nonneg u)

lemma gradNorm_nonneg {N : ℕ} [NeZero N] (u : Dh N) : 0 ≤ gradNorm u :=
  Real.sqrt_nonneg _

lemma gradNorm_eq_zero_iff_of_mem_D0h {N : ℕ} [NeZero N] {u : Dh N} (hu : u ∈ D0hSubmodule N) :
    gradNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    have hsq : ‖diffXPos N u‖ ^ 2 + ‖diffYPos N u‖ ^ 2 = 0 := by
      rw [← gradInner_self_eq_norm_sq, ← gradNorm_sq, h0, sq, zero_mul]
    have hx0 : diffXPos N u = 0 := by
      have : ‖diffXPos N u‖ ^ 2 = 0 := by
        have hy : 0 ≤ ‖diffYPos N u‖ ^ 2 := sq_nonneg _
        have hx : 0 ≤ ‖diffXPos N u‖ ^ 2 := sq_nonneg _
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hh : gridStep N ≠ 0 := gridStep_ne_zero N
    ext ⟨i, j⟩
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      exact hu (⟨0, hk⟩, j) (Or.inl rfl)
    | succ k ih =>
      have hk' : k < N := Nat.lt_of_succ_lt_succ hk
      have hdiff := congrArg (fun w : Dh N ↦ w (⟨k, Nat.lt_succ_of_lt hk'⟩, j)) hx0
      simp only [diffXPos_apply, DiscreteL2Space.zero_apply] at hdiff
      rw [dite_eq_left_of_eq_true (eq_true hk')] at hdiff
      simp only [div_eq_zero_iff, hh, or_false, sub_eq_zero] at hdiff
      rw [hdiff, ih (Nat.lt_succ_of_lt hk')]
      rfl
  · rintro rfl
    simp [gradNorm, gradInner]

/-- Inner-product-space core on `D0h N` induced by `gradInner`. -/
@[instance_reducible]
noncomputable def coreD0h (N : ℕ) [NeZero N] :
    InnerProductSpace.Core ℝ (D0h N) where
  inner u v := gradInner u.val v.val
  conj_inner_symm u v := by
    simp only [gradInner, starRingEnd_apply, star_trivial]
    rw [real_inner_comm (diffXPos N u.val) (diffXPos N v.val),
      real_inner_comm (diffYPos N u.val) (diffYPos N v.val)]
  re_inner_nonneg u := gradInner_self_nonneg u.val
  definite u h := by
    have hgn : gradNorm u.val = 0 := by
      simp only [gradNorm] at h ⊢
      rw [h, Real.sqrt_zero]
    exact D0h.val_injective ((gradNorm_eq_zero_iff_of_mem_D0h u.mem).mp hgn)
  add_left u v w := by
    simp only [gradInner, D0h.val_add, map_add, inner_add_left]
    ring
  smul_left r u v := by
    simp only [gradInner, D0h.val_smul, map_smul, inner_smul_left, starRingEnd_apply,
      star_trivial]
    ring

noncomputable instance instNormedAddCommGroupD0h (N : ℕ) [NeZero N] :
    NormedAddCommGroup (D0h N) :=
  (coreD0h N).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceD0h (N : ℕ) [NeZero N] :
    InnerProductSpace ℝ (D0h N) :=
  InnerProductSpace.ofCore (coreD0h N).toCore

lemma norm_D0h_eq_gradNorm {N : ℕ} [NeZero N] (u : D0h N) :
    ‖u‖ = gradNorm u.val :=
  rfl

lemma inner_D0h_eq_gradInner {N : ℕ} [NeZero N] (u v : D0h N) :
    ⟪u, v⟫ = gradInner u.val v.val :=
  rfl

/-- Discrete Green's identity for the discrete Laplacian:
$(-\Delta_h u, v)_h = (u, v)_{\nabla, h}$ for all $u \in D_h$ and $v \in D_{0,h}$. -/
theorem inner_neg_discreteLaplacian_eq_gradInner {N : ℕ} [NeZero N] (u : Dh N) (v : D0h N) :
    ⟪-discreteLaplacian N u, v.val⟫ = gradInner u v.val := by
  rw [inner_neg_left]
  change -(⟪diffXPos N (diffXNeg N u) + diffYPos N (diffYNeg N u), v.val⟫) = gradInner u v.val
  rw [inner_add_left,
    inner_diffXPos_eq_neg_inner_diffXNeg (mulDh_mem_D0h_of_right _ v.mem),
    inner_diffYPos_eq_neg_inner_diffYNeg (mulDh_mem_D0h_of_right _ v.mem),
    ← inner_diffXPos_eq_inner_diffXNeg, ← inner_diffYPos_eq_inner_diffYNeg, gradInner]
  ring

/-! ### 5. Discrete Poincaré Inequality (`thm:discrete-poincare`) -/

lemma norm_shiftXPos_le {N : ℕ} [NeZero N] (u : Dh N) :
    ‖shiftXPos N u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Fin.sum_univ_castSucc
      (f := fun i : Fin (N + 1) ↦ shiftXPos N u (i, j) * shiftXPos N u (i, j)),
    Fin.sum_univ_succ (f := fun i : Fin (N + 1) ↦ u (i, j) * u (i, j))]
  simp only [shiftXPos_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
  have h0 : 0 ≤ u (0, j) * u (0, j) := mul_self_nonneg _
  have hsum : ∑ i : Fin N,
      (if h : (i.castSucc : Fin (N + 1)).1 < N then
        u (⟨(i.castSucc : Fin (N + 1)).1 + 1, by omega⟩, j) else 0) *
      (if h : (i.castSucc : Fin (N + 1)).1 < N then
        u (⟨(i.castSucc : Fin (N + 1)).1 + 1, by omega⟩, j) else 0) =
      ∑ i : Fin N, u (i.succ, j) * u (i.succ, j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i.castSucc : Fin (N + 1)).1 < N := i.2
    simp only [dite_eq_left_of_eq_true (eq_true hi)]
    rfl
  linarith

/-- Mesh-uniform discrete Poincaré inequality (`thm:discrete-poincare`):
$\|u\|_h \le 2 \|u\|_{\nabla, h}$ for every $N \ge 1$ and every $u \in D_{0,h}$. -/
theorem norm_le_two_gradNorm {N : ℕ} [NeZero N] {u : Dh N} (hu : u ∈ D0hSubmodule N) :
    ‖u‖ ≤ 2 * gradNorm u := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  have hh_nonneg : 0 ≤ gridStep N := (gridStep_pos N).le
  let g : Dh N := ⟨fun p ↦ (p.1.1 : ℝ) * gridStep N⟩
  have hg_diff : ∀ p : GridPoint N, diffXNeg N g p * (u p * u p) = u p * u p := by
    intro p
    rcases p with ⟨⟨_ | k, hk⟩, j⟩
    · have hu0 : u (0, j) = 0 := hu (0, j) (Or.inl rfl)
      change diffXNeg N g (0, j) * (u (0, j) * u (0, j)) = u (0, j) * u (0, j)
      rw [hu0]
      ring
    · have hkpos : 0 < k + 1 := Nat.succ_pos k
      have hd : diffXNeg N g (⟨k + 1, hk⟩, j) = 1 := by
        simp only [diffXNeg_apply, add_tsub_cancel_right, g, DiscreteL2Space.mk_apply,
          Nat.cast_add, Nat.cast_one]
        rw [dite_eq_left_of_eq_true (eq_true hkpos)]
        field_simp [hh]
        ring
      rw [hd, one_mul]
  have hnorm_sq : ‖u‖ ^ 2 = -⟪g, diffXPos N (mulDh u u)⟫ := by
    have hsum : ∑ p : GridPoint N, u p * u p = ∑ p : GridPoint N, diffXNeg N g p * (u p * u p) :=
      Finset.sum_congr rfl fun p _ ↦ (hg_diff p).symm
    have h1 : ‖u‖ ^ 2 = ⟪diffXNeg N g, mulDh u u⟫ := by
      rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, hsum,
        DiscreteL2Space.inner_eq_sum]
      simp
    have h2 : ⟪diffXPos N (mulDh u u), g⟫ = -⟪mulDh u u, diffXNeg N g⟫ :=
      inner_diffXPos_eq_neg_inner_diffXNeg
        (mulDh_mem_D0h_of_left (mulDh_mem_D0h_of_left hu u) g)
    have h3 : ⟪diffXNeg N g, mulDh u u⟫ = ⟪mulDh u u, diffXNeg N g⟫ := real_inner_comm _ _
    have h4 : ⟪g, diffXPos N (mulDh u u)⟫ = ⟪diffXPos N (mulDh u u), g⟫ := real_inner_comm _ _
    linarith
  have hprod : diffXPos N (mulDh u u) = mulDh (u + shiftXPos N u) (diffXPos N u) := by
    rw [diffXPos_mul]
    ext p
    simp only [DiscreteL2Space.add_apply, mulDh_apply]
    ring
  have hg_bound : ∀ p : GridPoint N, |g p| ≤ 1 := by
    intro p
    have hle : (p.1.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp p.1.2)
    have hnonneg : 0 ≤ (p.1.1 : ℝ) * gridStep N := mul_nonneg (Nat.cast_nonneg _) hh_nonneg
    change |(p.1.1 : ℝ) * gridStep N| ≤ 1
    rw [abs_of_nonneg hnonneg, gridStep_def]
    calc (p.1.1 : ℝ) * (N : ℝ)⁻¹ ≤ (N : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hcs : |⟪g, mulDh (u + shiftXPos N u) (diffXPos N u)⟫| ≤
      ‖u + shiftXPos N u‖ * ‖diffXPos N u‖ := by
    calc |⟪g, mulDh (u + shiftXPos N u) (diffXPos N u)⟫|
        = |⟪mulDh g (u + shiftXPos N u), diffXPos N u⟫| := by
          congr 1
          rw [DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [mulDh_apply]
          ring
      _ ≤ ‖mulDh g (u + shiftXPos N u)‖ * ‖diffXPos N u‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖u + shiftXPos N u‖ * ‖diffXPos N u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
            DiscreteL2Space.inner_eq_sum]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg _)
          simp only [mulDh_apply]
          have hg2 : g p ^ 2 ≤ 1 := by
            rw [← sq_abs]
            nlinarith [hg_bound p, abs_nonneg (g p)]
          nlinarith [sq_nonneg ((u + shiftXPos N u) p)]
  have hstep1 : ‖u‖ ^ 2 ≤ 2 * ‖u‖ * ‖diffXPos N u‖ := by
    calc ‖u‖ ^ 2 = -⟪g, diffXPos N (mulDh u u)⟫ := hnorm_sq
      _ ≤ |⟪g, diffXPos N (mulDh u u)⟫| := neg_le_abs _
      _ = |⟪g, mulDh (u + shiftXPos N u) (diffXPos N u)⟫| := by rw [hprod]
      _ ≤ ‖u + shiftXPos N u‖ * ‖diffXPos N u‖ := hcs
      _ ≤ (‖u‖ + ‖shiftXPos N u‖) * ‖diffXPos N u‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ ≤ (‖u‖ + ‖u‖) * ‖diffXPos N u‖ :=
          mul_le_mul_of_nonneg_right (by linarith [norm_shiftXPos_le u]) (norm_nonneg _)
      _ = 2 * ‖u‖ * ‖diffXPos N u‖ := by ring
  have hx_le_grad : ‖diffXPos N u‖ ≤ gradNorm u := by
    rw [← sq_le_sq₀ (norm_nonneg _) (gradNorm_nonneg _), gradNorm_sq, gradInner_self_eq_norm_sq]
    linarith [sq_nonneg ‖diffYPos N u‖]
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    exact mul_nonneg zero_le_two (gradNorm_nonneg u)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hdiv : ‖u‖ ≤ 2 * ‖diffXPos N u‖ := by nlinarith
    linarith

/-- Existential statement of the mesh-uniform discrete Poincaré inequality
(`thm:discrete-poincare`): there exists $K > 0$ independent of $N$ such that
$\|u_h\|_h \le K \|u_h\|_{\nabla, h}$ for all $N \ge 1$ and $u_h \in D_{0,h}$. -/
theorem exists_discretePoincare_const :
    ∃ K > 0, ∀ (N : ℕ) [NeZero N] (u : D0h N), ‖u.val‖ ≤ K * ‖u‖ :=
  ⟨2, ⟨zero_lt_two, fun _ _ u ↦ norm_le_two_gradNorm u.mem⟩⟩

end Papers.arxiv_2604_15398
