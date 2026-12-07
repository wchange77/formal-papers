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

public import Papers.arxiv_2604_15398.DiscreteGridCalculus

/-!
# Discrete Stokes Function Spaces and Vector/Tensor Finite-Difference Operators

This module defines the discrete Stokes function spaces and vector/tensor differential operators:

* Discrete velocity space $V_h = D_{0,h}^2$ equipped with the gradient inner product
  $(\bm{u}, \bm{v})_{\nabla, h} = (u_x, v_x)_{\nabla, h} + (u_y, v_y)_{\nabla, h}$ as well as
  its componentwise $L_2^h$ inner product $(\bm{u}, \bm{v})_h = (u_x, v_x)_h + (u_y, v_y)_h$.
* Discrete tensor stress space $S_h = D_h^4$ equipped with the componentwise $L_2^h$ inner
  product.
* Pressure boundary set $\Gamma_p$ and discrete pressure Hilbert space
  $P_h = D_h^p = \{ p \in D_h : p|_{\Gamma_p} = 0, (p, 1)_h = 0 \}$.
* Discrete divergence $\mathrm{div}_h = \nabla_- \cdot : V_h \to D_h$, forward scalar gradient
  $\nabla_+ : D_h \to D_h^2$, backward vector gradient $\nabla_- : D_h^2 \to S_h$, and forward
  tensor divergence $\nabla_+ \cdot : S_h \to D_h^2$, together with their discrete integration by
  parts identities.

## Main declarations

* `Papers.arxiv_2604_15398.Vh`: discrete velocity space $V_h = D_{0,h}^2$.
* `Papers.arxiv_2604_15398.Sh`: discrete tensor stress space $S_h = D_h^4$.
* `Papers.arxiv_2604_15398.isPressureBoundaryPoint`,
  `Papers.arxiv_2604_15398.PhSubmodule`, `Papers.arxiv_2604_15398.Ph`:
  pressure boundary predicate $\Gamma_p$ and discrete pressure space $P_h = D_h^p$.
* `Papers.arxiv_2604_15398.divH`, `Papers.arxiv_2604_15398.gradScalarPos`,
  `Papers.arxiv_2604_15398.gradVecNeg`, `Papers.arxiv_2604_15398.divTensorPos`:
  vector and tensor finite-difference operators.
* `Papers.arxiv_2604_15398.inner_divH_eq_neg_inner_gradScalarPos`,
  `Papers.arxiv_2604_15398.inner_divTensorPos_eq_neg_inner_gradVecNeg`,
  `Papers.arxiv_2604_15398.norm_gradVecNeg_eq_norm_Vh`: discrete adjointness and norm
  identities.

## Source correspondence

Corresponds to Section 3 (`paper.tex`, `arXiv:2604.15398v1`):
* Eqs. (11)–(14): `Vh`, `Sh`, `isPressureBoundaryPoint`, `PhSubmodule`, `Ph`, `divH`,
  `gradScalarPos`, `gradVecNeg`, `divTensorPos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

/-! ### 1. Discrete Velocity Space $V_h = D_{0,h}^2$ -/

/-- Discrete velocity space $V_h = D_{0,h}^2$ equipped with the discrete gradient inner product
$(\bm{u}, \bm{v})_{\nabla, h} = (u_x, v_x)_{\nabla, h} + (u_y, v_y)_{\nabla, h}$. -/
@[ext]
structure Vh (N : ℕ) where
  /-- Horizontal velocity component in $D_{0,h}$. -/
  x : D0h N
  /-- Vertical velocity component in $D_{0,h}$. -/
  y : D0h N

namespace Vh

variable {N : ℕ}

instance instZero : Zero (Vh N) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (Vh N) := ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y⟩⟩
instance instNeg : Neg (Vh N) := ⟨fun u ↦ ⟨-u.x, -u.y⟩⟩
instance instSub : Sub (Vh N) := ⟨fun u v ↦ ⟨u.x - v.x, u.y - v.y⟩⟩
instance instSMulNat : SMul ℕ (Vh N) := ⟨fun n u ↦ ⟨n • u.x, n • u.y⟩⟩
instance instSMulInt : SMul ℤ (Vh N) := ⟨fun n u ↦ ⟨n • u.x, n • u.y⟩⟩
instance instSMulReal : SMul ℝ (Vh N) := ⟨fun r u ↦ ⟨r • u.x, r • u.y⟩⟩

@[simp, grind =] lemma zero_x : (0 : Vh N).x = 0 := rfl
@[simp, grind =] lemma zero_y : (0 : Vh N).y = 0 := rfl
@[simp, grind =] lemma add_x (u v : Vh N) : (u + v).x = u.x + v.x := rfl
@[simp, grind =] lemma add_y (u v : Vh N) : (u + v).y = u.y + v.y := rfl
@[simp, grind =] lemma neg_x (u : Vh N) : (-u).x = -u.x := rfl
@[simp, grind =] lemma neg_y (u : Vh N) : (-u).y = -u.y := rfl
@[simp, grind =] lemma sub_x (u v : Vh N) : (u - v).x = u.x - v.x := rfl
@[simp, grind =] lemma sub_y (u v : Vh N) : (u - v).y = u.y - v.y := rfl
@[simp, grind =] lemma smul_x (r : ℝ) (u : Vh N) : (r • u).x = r • u.x := rfl
@[simp, grind =] lemma smul_y (r : ℝ) (u : Vh N) : (r • u).y = r • u.y := rfl

lemma toProd_injective : Function.Injective (fun u : Vh N ↦ (u.x, u.y)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

instance instAddCommGroup : AddCommGroup (Vh N) :=
  Function.Injective.addCommGroup (fun u : Vh N ↦ (u.x, u.y)) toProd_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (Vh N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' (fun u : Vh N ↦ (u.x, u.y)) fun _ _ ↦ rfl) toProd_injective (fun _ _ ↦ rfl)

/-- Canonical `ℝ`-linear equivalence between `Vh N` and `D0h N × D0h N`. -/
def toProdEquiv (N : ℕ) : Vh N ≃ₗ[ℝ] D0h N × D0h N where
  toFun u := (u.x, u.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional [Finite (GridPoint N)] : FiniteDimensional ℝ (Vh N) :=
  Module.Finite.equiv (toProdEquiv N).symm

/-- Inner-product-space core on `Vh N` induced by `(u.x, v.x)_{∇,h} + (u.y, v.y)_{∇,h}`. -/
@[instance_reducible]
noncomputable def core (N : ℕ) [NeZero N] : InnerProductSpace.Core ℝ (Vh N) where
  inner u v := ⟪u.x, v.x⟫ + ⟪u.y, v.y⟫
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    rw [real_inner_comm u.x v.x, real_inner_comm u.y v.y]
  re_inner_nonneg u := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite u h := by
    simp only [real_inner_self_eq_norm_sq] at h
    have hx : ‖u.x‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u.x‖, sq_nonneg ‖u.y‖]
    have hy : ‖u.y‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u.x‖, sq_nonneg ‖u.y‖]
    ext1
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
  add_left u v w := by
    simp only [add_x, add_y, inner_add_left]
    ring
  smul_left r u v := by
    simp only [smul_x, smul_y, inner_smul_left, starRingEnd_apply, star_trivial]
    ring

noncomputable instance instNormedAddCommGroup (N : ℕ) [NeZero N] :
    NormedAddCommGroup (Vh N) :=
  (core N).toNormedAddCommGroup

noncomputable instance instInnerProductSpace (N : ℕ) [NeZero N] :
    InnerProductSpace ℝ (Vh N) :=
  InnerProductSpace.ofCore (core N).toCore

lemma inner_eq (N : ℕ) [NeZero N] (u v : Vh N) :
    ⟪u, v⟫ = ⟪u.x, v.x⟫ + ⟪u.y, v.y⟫ :=
  rfl

lemma norm_sq_eq (N : ℕ) [NeZero N] (u : Vh N) :
    ‖u‖ ^ 2 = ‖u.x‖ ^ 2 + ‖u.y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Componentwise discrete $L_2^h$ inner product $(\bm{u}, \bm{v})_h = (u_x, v_x)_h +
(u_y, v_y)_h$ on $V_h$. -/
def l2Inner {N : ℕ} [NeZero N] (u v : Vh N) : ℝ :=
  ⟪u.x.val, v.x.val⟫ + ⟪u.y.val, v.y.val⟫

/-- Componentwise discrete $L_2^h$ norm squared $\|\bm{u}\|_h^2 = \|u_x\|_h^2 + \|u_y\|_h^2$ on
$V_h$. -/
def l2NormSq {N : ℕ} [NeZero N] (u : Vh N) : ℝ :=
  ‖u.x.val‖ ^ 2 + ‖u.y.val‖ ^ 2

lemma l2Inner_self_eq_l2NormSq {N : ℕ} [NeZero N] (u : Vh N) :
    l2Inner u u = l2NormSq u := by
  simp [l2Inner, l2NormSq]

lemma l2NormSq_nonneg {N : ℕ} [NeZero N] (u : Vh N) : 0 ≤ l2NormSq u := by
  rw [l2NormSq]
  positivity

lemma l2NormSq_le_four_norm_sq {N : ℕ} [NeZero N] (u : Vh N) :
    l2NormSq u ≤ 4 * ‖u‖ ^ 2 := by
  rw [l2NormSq, norm_sq_eq]
  have hx := norm_le_two_gradNorm u.x.mem
  have hy := norm_le_two_gradNorm u.y.mem
  change ‖u.x.val‖ ≤ 2 * ‖u.x‖ at hx
  change ‖u.y.val‖ ≤ 2 * ‖u.y‖ at hy
  nlinarith [norm_nonneg u.x.val, norm_nonneg u.y.val, norm_nonneg u.x, norm_nonneg u.y]

end Vh

/-! ### 2. Discrete Tensor Stress Space $S_h = D_h^4$ -/

/-- Discrete tensor stress space $S_h = D_h^4$ representing $2 \times 2$ tensor fields
$(\sigma_{xx}, \sigma_{xy}, \sigma_{yx}, \sigma_{yy})$ with componentwise $L_2^h$ inner product. -/
@[ext]
structure Sh (N : ℕ) where
  /-- $(x, x)$ tensor component. -/
  xx : Dh N
  /-- $(x, y)$ tensor component. -/
  xy : Dh N
  /-- $(y, x)$ tensor component. -/
  yx : Dh N
  /-- $(y, y)$ tensor component. -/
  yy : Dh N

namespace Sh

variable {N : ℕ}

instance instZero : Zero (Sh N) := ⟨⟨0, 0, 0, 0⟩⟩
instance instAdd : Add (Sh N) := ⟨fun a b ↦ ⟨a.xx + b.xx, a.xy + b.xy, a.yx + b.yx, a.yy + b.yy⟩⟩
instance instNeg : Neg (Sh N) := ⟨fun a ↦ ⟨-a.xx, -a.xy, -a.yx, -a.yy⟩⟩
instance instSub : Sub (Sh N) := ⟨fun a b ↦ ⟨a.xx - b.xx, a.xy - b.xy, a.yx - b.yx, a.yy - b.yy⟩⟩
instance instSMulNat : SMul ℕ (Sh N) := ⟨fun n a ↦ ⟨n • a.xx, n • a.xy, n • a.yx, n • a.yy⟩⟩
instance instSMulInt : SMul ℤ (Sh N) := ⟨fun n a ↦ ⟨n • a.xx, n • a.xy, n • a.yx, n • a.yy⟩⟩
instance instSMulReal : SMul ℝ (Sh N) := ⟨fun r a ↦ ⟨r • a.xx, r • a.xy, r • a.yx, r • a.yy⟩⟩

@[simp, grind =] lemma zero_xx : (0 : Sh N).xx = 0 := rfl
@[simp, grind =] lemma zero_xy : (0 : Sh N).xy = 0 := rfl
@[simp, grind =] lemma zero_yx : (0 : Sh N).yx = 0 := rfl
@[simp, grind =] lemma zero_yy : (0 : Sh N).yy = 0 := rfl
@[simp, grind =] lemma add_xx (a b : Sh N) : (a + b).xx = a.xx + b.xx := rfl
@[simp, grind =] lemma add_xy (a b : Sh N) : (a + b).xy = a.xy + b.xy := rfl
@[simp, grind =] lemma add_yx (a b : Sh N) : (a + b).yx = a.yx + b.yx := rfl
@[simp, grind =] lemma add_yy (a b : Sh N) : (a + b).yy = a.yy + b.yy := rfl
@[simp, grind =] lemma neg_xx (a : Sh N) : (-a).xx = -a.xx := rfl
@[simp, grind =] lemma neg_xy (a : Sh N) : (-a).xy = -a.xy := rfl
@[simp, grind =] lemma neg_yx (a : Sh N) : (-a).yx = -a.yx := rfl
@[simp, grind =] lemma neg_yy (a : Sh N) : (-a).yy = -a.yy := rfl
@[simp, grind =] lemma sub_xx (a b : Sh N) : (a - b).xx = a.xx - b.xx := rfl
@[simp, grind =] lemma sub_xy (a b : Sh N) : (a - b).xy = a.xy - b.xy := rfl
@[simp, grind =] lemma sub_yx (a b : Sh N) : (a - b).yx = a.yx - b.yx := rfl
@[simp, grind =] lemma sub_yy (a b : Sh N) : (a - b).yy = a.yy - b.yy := rfl
@[simp, grind =] lemma smul_xx (r : ℝ) (a : Sh N) : (r • a).xx = r • a.xx := rfl
@[simp, grind =] lemma smul_xy (r : ℝ) (a : Sh N) : (r • a).xy = r • a.xy := rfl
@[simp, grind =] lemma smul_yx (r : ℝ) (a : Sh N) : (r • a).yx = r • a.yx := rfl
@[simp, grind =] lemma smul_yy (r : ℝ) (a : Sh N) : (r • a).yy = r • a.yy := rfl

lemma toTuple_injective :
    Function.Injective (fun a : Sh N ↦ ((a.xx, a.xy), (a.yx, a.yy))) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  cases h
  rfl

instance instAddCommGroup : AddCommGroup (Sh N) :=
  Function.Injective.addCommGroup
    (fun a : Sh N ↦ ((a.xx, a.xy), (a.yx, a.yy))) toTuple_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (Sh N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' (fun a : Sh N ↦ ((a.xx, a.xy), (a.yx, a.yy))) fun _ _ ↦ rfl)
    toTuple_injective (fun _ _ ↦ rfl)

/-- Canonical `ℝ`-linear equivalence between `Sh N` and `(Dh N × Dh N) × (Dh N × Dh N)`. -/
def toTupleEquiv (N : ℕ) : Sh N ≃ₗ[ℝ] (Dh N × Dh N) × (Dh N × Dh N) where
  toFun a := ((a.xx, a.xy), (a.yx, a.yy))
  invFun t := ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional [Finite (GridPoint N)] : FiniteDimensional ℝ (Sh N) :=
  Module.Finite.equiv (toTupleEquiv N).symm

/-- Inner-product-space core on `Sh N` induced by componentwise $L_2^h$ inner products. -/
@[instance_reducible]
noncomputable def core (N : ℕ) [NeZero N] : InnerProductSpace.Core ℝ (Sh N) where
  inner a b := ⟪a.xx, b.xx⟫ + ⟪a.xy, b.xy⟫ + ⟪a.yx, b.yx⟫ + ⟪a.yy, b.yy⟫
  conj_inner_symm a b := by
    simp only [starRingEnd_apply, star_trivial]
    rw [real_inner_comm a.xx b.xx, real_inner_comm a.xy b.xy,
      real_inner_comm a.yx b.yx, real_inner_comm a.yy b.yy]
  re_inner_nonneg a := by
    dsimp [RCLike.re]
    have h1 : 0 ≤ ⟪a.xx, a.xx⟫ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪a.xy, a.xy⟫ := real_inner_self_nonneg
    have h3 : 0 ≤ ⟪a.yx, a.yx⟫ := real_inner_self_nonneg
    have h4 : 0 ≤ ⟪a.yy, a.yy⟫ := real_inner_self_nonneg
    linarith
  definite a h := by
    simp only [real_inner_self_eq_norm_sq] at h
    have h1 : ‖a.xx‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖a.xx‖, sq_nonneg ‖a.xy‖, sq_nonneg ‖a.yx‖, sq_nonneg ‖a.yy‖]
    have h2 : ‖a.xy‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖a.xx‖, sq_nonneg ‖a.xy‖, sq_nonneg ‖a.yx‖, sq_nonneg ‖a.yy‖]
    have h3 : ‖a.yx‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖a.xx‖, sq_nonneg ‖a.xy‖, sq_nonneg ‖a.yx‖, sq_nonneg ‖a.yy‖]
    have h4 : ‖a.yy‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖a.xx‖, sq_nonneg ‖a.xy‖, sq_nonneg ‖a.yx‖, sq_nonneg ‖a.yy‖]
    ext1
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h3)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h4)
  add_left a b c := by
    simp only [add_xx, add_xy, add_yx, add_yy, inner_add_left]
    ring
  smul_left r a b := by
    simp only [smul_xx, smul_xy, smul_yx, smul_yy, inner_smul_left, starRingEnd_apply, star_trivial]
    ring

noncomputable instance instNormedAddCommGroup (N : ℕ) [NeZero N] :
    NormedAddCommGroup (Sh N) :=
  (core N).toNormedAddCommGroup

noncomputable instance instInnerProductSpace (N : ℕ) [NeZero N] :
    InnerProductSpace ℝ (Sh N) :=
  InnerProductSpace.ofCore (core N).toCore

lemma inner_eq (N : ℕ) [NeZero N] (a b : Sh N) :
    ⟪a, b⟫ = ⟪a.xx, b.xx⟫ + ⟪a.xy, b.xy⟫ + ⟪a.yx, b.yx⟫ + ⟪a.yy, b.yy⟫ :=
  rfl

lemma norm_sq_eq (N : ℕ) [NeZero N] (a : Sh N) :
    ‖a‖ ^ 2 = ‖a.xx‖ ^ 2 + ‖a.xy‖ ^ 2 + ‖a.yx‖ ^ 2 + ‖a.yy‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

end Sh

/-! ### 3. Discrete Pressure Space $P_h = D_h^p$ -/

/-- Pressure boundary set $\Gamma_p = (\{0\} \times [0, 1] \cup [0, 1] \times \{0\}) \cap
\partial\Omega_h \cup \{(1, 1)\}$ consisting of grid indices $(i, j)$ with $i = 0$, $j = 0$, or
$(i, j) = (N, N)$. -/
def isPressureBoundaryPoint {N : ℕ} (p : GridPoint N) : Prop :=
  p.1.1 = 0 ∨ p.2.1 = 0 ∨ (p.1.1 = N ∧ p.2.1 = N)

lemma isPressureBoundaryPoint_iff {N : ℕ} (p : GridPoint N) :
    isPressureBoundaryPoint p ↔ p.1.1 = 0 ∨ p.2.1 = 0 ∨ (p.1.1 = N ∧ p.2.1 = N) :=
  Iff.rfl

instance instDecidablePredIsPressureBoundaryPoint (N : ℕ) :
    DecidablePred (@isPressureBoundaryPoint N) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ (_ ∧ _)))

/-- The submodule $D_h^p = \{ f \in D_h : f|_{\Gamma_p} = 0, (f, 1)_h = 0 \}$. -/
def PhSubmodule (N : ℕ) [NeZero N] : Submodule ℝ (Dh N) where
  carrier := { f : Dh N | (∀ p : GridPoint N, isPressureBoundaryPoint p → f p = 0) ∧
    ⟪f, oneDh N⟫ = 0 }
  zero_mem' := ⟨fun _ _ ↦ rfl, inner_zero_left _⟩
  add_mem' ha hb :=
    ⟨fun p hp ↦ by simp [ha.1 p hp, hb.1 p hp], by rw [inner_add_left, ha.2, hb.2, add_zero]⟩
  smul_mem' r _ ha :=
    ⟨fun p hp ↦ by simp [ha.1 p hp], by rw [inner_smul_left, ha.2, mul_zero]⟩

@[simp, grind =]
lemma mem_PhSubmodule_iff {N : ℕ} [NeZero N] {f : Dh N} :
    f ∈ PhSubmodule N ↔
      (∀ p : GridPoint N, isPressureBoundaryPoint p → f p = 0) ∧ ⟪f, oneDh N⟫ = 0 :=
  Iff.rfl

/-- Discrete pressure Hilbert space $P_h = D_h^p$ equipped with the $L_2^h$ inner product. -/
@[ext]
structure Ph (N : ℕ) [NeZero N] where
  /-- Underlying grid function in $D_h$. -/
  val : Dh N
  /-- Membership in $D_h^p$. -/
  mem : val ∈ PhSubmodule N

namespace Ph

variable {N : ℕ}

lemma val_injective [NeZero N] : Function.Injective (@Ph.val N _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

instance instZero [NeZero N] : Zero (Ph N) := ⟨⟨0, (PhSubmodule N).zero_mem⟩⟩
instance instAdd [NeZero N] : Add (Ph N) :=
  ⟨fun p q ↦ ⟨p.val + q.val, (PhSubmodule N).add_mem p.mem q.mem⟩⟩
instance instNeg [NeZero N] : Neg (Ph N) := ⟨fun p ↦ ⟨-p.val, (PhSubmodule N).neg_mem p.mem⟩⟩
instance instSub [NeZero N] : Sub (Ph N) :=
  ⟨fun p q ↦ ⟨p.val - q.val, (PhSubmodule N).sub_mem p.mem q.mem⟩⟩
instance instSMulNat [NeZero N] : SMul ℕ (Ph N) :=
  ⟨fun n p ↦ ⟨n • p.val, (PhSubmodule N).toAddSubmonoid.nsmul_mem p.mem n⟩⟩
instance instSMulInt [NeZero N] : SMul ℤ (Ph N) :=
  ⟨fun n p ↦ ⟨n • p.val, (PhSubmodule N).toAddSubgroup.zsmul_mem p.mem n⟩⟩
instance instSMulReal [NeZero N] : SMul ℝ (Ph N) :=
  ⟨fun r p ↦ ⟨r • p.val, (PhSubmodule N).smul_mem r p.mem⟩⟩

@[simp, grind =] lemma val_zero [NeZero N] : (0 : Ph N).val = 0 := rfl
@[simp, grind =] lemma val_add [NeZero N] (p q : Ph N) : (p + q).val = p.val + q.val := rfl
@[simp, grind =] lemma val_neg [NeZero N] (p : Ph N) : (-p).val = -p.val := rfl
@[simp, grind =] lemma val_sub [NeZero N] (p q : Ph N) : (p - q).val = p.val - q.val := rfl
@[simp, grind =] lemma val_smul [NeZero N] (r : ℝ) (p : Ph N) : (r • p).val = r • p.val := rfl

instance instAddCommGroup [NeZero N] : AddCommGroup (Ph N) :=
  Function.Injective.addCommGroup Ph.val val_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule [NeZero N] : Module ℝ (Ph N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' Ph.val fun _ _ ↦ rfl) val_injective (fun _ _ ↦ rfl)

/-- Canonical `ℝ`-linear equivalence between `Ph N` and `PhSubmodule N`. -/
def toSubmoduleEquiv (N : ℕ) [NeZero N] : Ph N ≃ₗ[ℝ] PhSubmodule N where
  toFun p := ⟨p.val, p.mem⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional [NeZero N] [Finite (GridPoint N)] :
    FiniteDimensional ℝ (Ph N) :=
  Module.Finite.equiv (toSubmoduleEquiv N).symm

/-- Inner-product-space core on `Ph N` induced by $(p, q)_h$. -/
@[instance_reducible]
noncomputable def core (N : ℕ) [NeZero N] : InnerProductSpace.Core ℝ (Ph N) where
  inner p q := ⟪p.val, q.val⟫
  conj_inner_symm p q := by
    simp only [starRingEnd_apply, star_trivial]
    exact real_inner_comm p.val q.val
  re_inner_nonneg p := by
    dsimp [RCLike.re]
    exact real_inner_self_nonneg
  definite p h := by
    simp only [inner_self_eq_zero] at h
    exact val_injective h
  add_left p q r := by simp only [val_add, inner_add_left]
  smul_left r p q := by simp only [val_smul, inner_smul_left, starRingEnd_apply, star_trivial]

noncomputable instance instNormedAddCommGroup [NeZero N] :
    NormedAddCommGroup (Ph N) :=
  (core N).toNormedAddCommGroup

noncomputable instance instInnerProductSpace [NeZero N] :
    InnerProductSpace ℝ (Ph N) :=
  InnerProductSpace.ofCore (core N).toCore

lemma inner_eq [NeZero N] (p q : Ph N) : ⟪p, q⟫ = ⟪p.val, q.val⟫ :=
  rfl

lemma norm_eq [NeZero N] (p : Ph N) : ‖p‖ = ‖p.val‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_eq]

end Ph

/-! ### 4. Vector and Tensor Discrete Differential Operators -/

/-- Discrete backward divergence $\mathrm{div}_h \bm{u}_h = \nabla_- \cdot \bm{u}_h =
\nabla_{x-} u_x + \nabla_{y-} u_y$ on $V_h$. -/
def divH (N : ℕ) : Vh N →ₗ[ℝ] Dh N where
  toFun u := diffXNeg N u.x.val + diffYNeg N u.y.val
  map_add' u v := by
    simp only [Vh.add_x, Vh.add_y, D0h.val_add, map_add]
    abel
  map_smul' r u := by
    simp only [Vh.smul_x, Vh.smul_y, D0h.val_smul, map_smul, RingHom.id_apply, smul_add]

lemma divH_apply {N : ℕ} (u : Vh N) :
    divH N u = diffXNeg N u.x.val + diffYNeg N u.y.val :=
  rfl

/-- Discrete forward scalar gradient $\nabla_+ p = (\nabla_{x+} p, \nabla_{y+} p)$. -/
def gradScalarPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N × Dh N where
  toFun p := (diffXPos N p, diffYPos N p)
  map_add' p q := by simp [Prod.mk_add_mk]
  map_smul' r p := by simp [Prod.smul_mk]

/-- Discrete backward vector gradient
$\nabla_- (u_x, u_y) = (\nabla_{x-} u_x, \nabla_{y-} u_x, \nabla_{x-} u_y, \nabla_{y-} u_y)$. -/
def gradVecNeg (N : ℕ) : Dh N × Dh N →ₗ[ℝ] Sh N where
  toFun u := ⟨diffXNeg N u.1, diffYNeg N u.1, diffXNeg N u.2, diffYNeg N u.2⟩
  map_add' u v := by
    ext1 <;> simp
  map_smul' r u := by
    ext1 <;> simp

/-- Discrete forward tensor divergence
$\nabla_+ \cdot \bm{\sigma} = (\nabla_{x+} \sigma_{xx} + \nabla_{y+} \sigma_{xy},
\nabla_{x+} \sigma_{yx} + \nabla_{y+} \sigma_{yy})$. -/
def divTensorPos (N : ℕ) : Sh N →ₗ[ℝ] Dh N × Dh N where
  toFun σ := (diffXPos N σ.xx + diffYPos N σ.xy, diffXPos N σ.yx + diffYPos N σ.yy)
  map_add' a b := by
    ext1 <;> simp <;> abel
  map_smul' r a := by
    ext1 <;> simp [smul_add]

lemma inner_divH_eq_neg_inner_gradScalarPos {N : ℕ} [NeZero N] (u : Vh N) (p : Dh N) :
    ⟪divH N u, p⟫ = -⟪u.x.val, diffXPos N p⟫ - ⟪u.y.val, diffYPos N p⟫ := by
  rw [divH_apply, inner_add_left, real_inner_comm p (diffXNeg N u.x.val),
    real_inner_comm p (diffYNeg N u.y.val),
    real_inner_comm (diffXPos N p) u.x.val,
    real_inner_comm (diffYPos N p) u.y.val]
  have hx := inner_diffXPos_eq_neg_inner_diffXNeg (mulDh_mem_D0h_of_right p u.x.mem)
  have hy := inner_diffYPos_eq_neg_inner_diffYNeg (mulDh_mem_D0h_of_right p u.y.mem)
  linarith

lemma inner_divTensorPos_eq_neg_inner_gradVecNeg {N : ℕ} [NeZero N]
    (σ : Sh N) (u : Vh N) :
    ⟪(divTensorPos N σ).1, u.x.val⟫ + ⟪(divTensorPos N σ).2, u.y.val⟫ =
      -⟪σ, gradVecNeg N (u.x.val, u.y.val)⟫ := by
  simp only [divTensorPos, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, Sh.inner_eq,
    gradVecNeg]
  rw [inner_diffXPos_eq_neg_inner_diffXNeg (mulDh_mem_D0h_of_right _ u.x.mem),
    inner_diffYPos_eq_neg_inner_diffYNeg (mulDh_mem_D0h_of_right _ u.x.mem),
    inner_diffXPos_eq_neg_inner_diffXNeg (mulDh_mem_D0h_of_right _ u.y.mem),
    inner_diffYPos_eq_neg_inner_diffYNeg (mulDh_mem_D0h_of_right _ u.y.mem)]
  ring

lemma norm_gradVecNeg_eq_norm_Vh {N : ℕ} [NeZero N] (u : Vh N) :
    ‖gradVecNeg N (u.x.val, u.y.val)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Sh.norm_sq_eq, Vh.norm_sq_eq,
    norm_D0h_eq_gradNorm, norm_D0h_eq_gradNorm, gradNorm_sq, gradNorm_sq,
    gradInner_self_eq_norm_sq, gradInner_self_eq_norm_sq]
  simp only [gradVecNeg, LinearMap.coe_mk, AddHom.coe_mk, norm_diffXPos_eq_norm_diffXNeg,
    norm_diffYPos_eq_norm_diffYNeg]
  ring

end Papers.arxiv_2604_15398
