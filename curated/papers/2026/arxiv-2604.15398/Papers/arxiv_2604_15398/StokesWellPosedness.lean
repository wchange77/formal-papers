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

public import Papers.arxiv_2604_15398.DiscreteBabuskaAziz
public import Papers.arxiv_2604_15398.RobustLossAndLaplace

/-!
# Well-Posedness of the First-Order Discrete Stokes Formulation

This module formalizes the first-order discrete Stokes mixed formulation, the graph-adjoint test
space $\mathcal{V}_h$, and the mesh-uniform Babuška–Nečas inf-sup stability analysis from
Sections 3, 4.2, and 5.2 of Służalec, Łoś, Vilkha, and Paszyński (`arXiv:2604.15398v1`):

* Trial Hilbert space $\mathcal{U}_h = V_h \times S_h \times P_h$ equipped with the componentwise
  discrete $L_2^h$ inner product
  $\langle (u_1, \sigma_1, p_1), (u_2, \sigma_2, p_2) \rangle_{\mathcal{U}_h} =
  (u_1, u_2)_h + (\sigma_1, \sigma_2)_h + (p_1, p_2)_h$ (Eq. 25).
* First-order Stokes bilinear form $a : \mathcal{U}_h \times \mathcal{U}_h \to \mathbb{R}$
  (Eq. 31), continuous operator $A : \mathcal{U}_h \to \mathcal{U}_h'$, and formal
  adjoint $A' : \mathcal{U}_h \to \mathcal{U}_h'$ (Eq. 32).
* Graph-adjoint test Hilbert space $\mathcal{V}_h = \mathcal{U}_h$ equipped with the graph inner
  product $\langle v_h, w_h \rangle_{\mathcal{V}_h} = \langle v_h, w_h \rangle_{\mathcal{U}_h} +
  \langle A' v_h, A' w_h \rangle_{\mathcal{U}_h'}$ (`paper.tex:595`) and the explicit formula in
  terms of zero-boundary projection $\pi_0$ (Eqs. 65–66, Section 4.2).
* Adjoint isomorphism lemma (`lem:adjoint-isomorphism`), mesh-uniform adjoint lower bound
  (`lem:adjoin-bound`, Claims 1–3), repaired mesh-uniform inf-sup well-posedness theorem
  (`thm:stokes-well-posed`, Eq. 33, with $\ge$ in place of the source's $=$ typo), an explicit
  $N = 2$ counterexample refuting the literal equality form of Eq. (33), and Dirichlet lifting
  invariance of the robust variational residual loss.

## Main declarations

* `Papers.arxiv_2604_15398.Uh`: trial space $\mathcal{U}_h = V_h \times S_h \times P_h$ with
  $L_2^h$ inner product.
* `Papers.arxiv_2604_15398.stokesBilinear`, `Papers.arxiv_2604_15398.stokesOp`,
  `Papers.arxiv_2604_15398.stokesAdjointOp`: discrete Stokes bilinear form and adjoint
  operators.
* `Papers.arxiv_2604_15398.VhTest`, `Papers.arxiv_2604_15398.stokesBilinearOp`: graph-adjoint
  test space $\mathcal{V}_h$ and operator $A : \mathcal{U}_h \to \mathcal{V}_h'$.
* `Papers.arxiv_2604_15398.stokesAdjoint_injective`,
  `Papers.arxiv_2604_15398.stokesAdjoint_equiv`: `lem:adjoint-isomorphism`.
* `Papers.arxiv_2604_15398.exists_stokesAdjoint_lower_bound`: `lem:adjoin-bound`.
* `Papers.arxiv_2604_15398.exists_stokes_well_posed_infSup`: repaired `thm:stokes-well-posed`.
* `Papers.arxiv_2604_15398.stokes_well_posed_equality_counterexample`: refutation of the `=`
  typo in `thm:stokes-well-posed`.
* `Papers.arxiv_2604_15398.stokesAdjointInner_eq_explicit`,
  `Papers.arxiv_2604_15398.graphAdjointInner_eq_explicit`,
  `Papers.arxiv_2604_15398.graphAdjointInner_eq_components`: explicit formulas for the formal
  adjoint and graph-adjoint test inner products (Section 4.2, Eqs. 65–66).
* `Papers.arxiv_2604_15398.robustLoss_shift_dirichlet`: Dirichlet datum shift invariance of
  the robust variational residual loss.

## Source correspondence

Corresponds to Sections 3, 4.2, and 5.2 (`paper.tex`,
`arXiv:2604.15398v1`):
* Eqs. (25), (31)–(32) and `paper.tex:595`: `Uh`, `stokesBilinear`, `stokesOp`, `stokesAdjointOp`,
  `VhTest`.
* Lemma `lem:adjoint-isomorphism` (lines 616–646): `stokesAdjoint_injective`,
  `stokesAdjoint_equiv`.
* Lemma `lem:adjoin-bound` (lines 730–970): `exists_stokesAdjoint_lower_bound`.
* Theorem `thm:stokes-well-posed` (Eq. 33, lines 601–612, 972–994):
  `exists_stokes_well_posed_infSup`, `stokes_well_posed_equality_counterexample`.
* Section 4.2, Eqs. (64)–(66) (lines 1290–1334): `stokesAdjointInner_eq_explicit`,
  `graphAdjointInner_eq_explicit`, `graphAdjointInner_eq_components`.
* Section 5.2 (lines 1577–1588): `robustLoss_shift_dirichlet`.

## Formalization Notes

* `thm:stokes-well-posed` (`paper.tex:610`, Eq. 33, `arXiv:2604.15398v1`) writes `=` instead of
  `\ge` in
  `sup_{v_h \in V_h \setminus \{0\}} a(u_h, v_h) / \|v_h\|_{V_h} = \gamma \|u_h\|_{U_h}`. Since
  $u_h \mapsto \sup_{v_h \ne 0} a(u_h, v_h) / \|v_h\|_{\mathcal{V}_h}$ is the operator norm
  $\|A u_h\|_{\mathcal{V}_h'}$ of an injective operator on a space of dimension $\ge 2$
  ($N \ge 2$) that is not a scalar multiple of an isometry, equality for a single constant
  $\gamma > 0$ fails; formalized in `stokes_well_posed_equality_counterexample` and repaired in
  `exists_stokes_well_posed_infSup`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

private lemma vh_l2Inner_eq {N : ℕ} [NeZero N] (u v : Vh N) :
    Vh.l2Inner u v = ⟪u.x.val, v.x.val⟫ + ⟪u.y.val, v.y.val⟫ :=
  rfl

private lemma vh_l2NormSq_eq {N : ℕ} [NeZero N] (u : Vh N) :
    Vh.l2NormSq u = ‖u.x.val‖ ^ 2 + ‖u.y.val‖ ^ 2 :=
  rfl

private lemma gradInner_eq {N : ℕ} [NeZero N] (u v : Dh N) :
    gradInner u v = ⟪diffXPos N u, diffXPos N v⟫ + ⟪diffYPos N u, diffYPos N v⟫ :=
  rfl

private lemma gradVecNeg_eq {N : ℕ} (u : Dh N × Dh N) :
    gradVecNeg N u = ⟨diffXNeg N u.1, diffYNeg N u.1, diffXNeg N u.2, diffYNeg N u.2⟩ :=
  rfl

private lemma divTensorPos_eq {N : ℕ} (σ : Sh N) :
    divTensorPos N σ = (diffXPos N σ.xx + diffYPos N σ.xy, diffXPos N σ.yx + diffYPos N σ.yy) :=
  rfl

private lemma robustLoss_eq {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    robustLoss A f u = ‖A u - f‖ ^ 2 :=
  rfl

/-! ### 1. Trial Space $\mathcal{U}_h = V_h \times S_h \times P_h$ with $L_2^h$ Inner Product -/

/-- Composite discrete Stokes trial space $\mathcal{U}_h = V_h \times S_h \times P_h$ equipped
with the componentwise discrete $L_2^h$ inner product
$\langle (u_1, \sigma_1, p_1), (u_2, \sigma_2, p_2) \rangle_{\mathcal{U}_h} =
(u_1, u_2)_h + (\sigma_1, \sigma_2)_h + (p_1, p_2)_h$. -/
@[ext]
structure Uh (N : ℕ) [NeZero N] where
  /-- Discrete velocity field $\bm{u}_h \in V_h$. -/
  u : Vh N
  /-- Discrete stress tensor $\bm{\sigma}_h \in S_h$. -/
  σ : Sh N
  /-- Discrete pressure field $p_h \in P_h$. -/
  p : Ph N

namespace Uh

section Algebraic

variable {N : ℕ} [NeZero N]

instance instZero : Zero (Uh N) := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add (Uh N) := ⟨fun x y ↦ ⟨x.u + y.u, x.σ + y.σ, x.p + y.p⟩⟩
instance instNeg : Neg (Uh N) := ⟨fun x ↦ ⟨-x.u, -x.σ, -x.p⟩⟩
instance instSub : Sub (Uh N) := ⟨fun x y ↦ ⟨x.u - y.u, x.σ - y.σ, x.p - y.p⟩⟩
instance instSMulNat : SMul ℕ (Uh N) := ⟨fun n x ↦ ⟨n • x.u, n • x.σ, n • x.p⟩⟩
instance instSMulInt : SMul ℤ (Uh N) := ⟨fun n x ↦ ⟨n • x.u, n • x.σ, n • x.p⟩⟩
instance instSMulReal : SMul ℝ (Uh N) := ⟨fun r x ↦ ⟨r • x.u, r • x.σ, r • x.p⟩⟩

@[simp, grind =] lemma zero_u : (0 : Uh N).u = 0 := rfl
@[simp, grind =] lemma zero_σ : (0 : Uh N).σ = 0 := rfl
@[simp, grind =] lemma zero_p : (0 : Uh N).p = 0 := rfl
@[simp, grind =] lemma add_u (x y : Uh N) : (x + y).u = x.u + y.u := rfl
@[simp, grind =] lemma add_σ (x y : Uh N) : (x + y).σ = x.σ + y.σ := rfl
@[simp, grind =] lemma add_p (x y : Uh N) : (x + y).p = x.p + y.p := rfl
@[simp, grind =] lemma neg_u (x : Uh N) : (-x).u = -x.u := rfl
@[simp, grind =] lemma neg_σ (x : Uh N) : (-x).σ = -x.σ := rfl
@[simp, grind =] lemma neg_p (x : Uh N) : (-x).p = -x.p := rfl
@[simp, grind =] lemma sub_u (x y : Uh N) : (x - y).u = x.u - y.u := rfl
@[simp, grind =] lemma sub_σ (x y : Uh N) : (x - y).σ = x.σ - y.σ := rfl
@[simp, grind =] lemma sub_p (x y : Uh N) : (x - y).p = x.p - y.p := rfl
@[simp, grind =] lemma smul_u (r : ℝ) (x : Uh N) : (r • x).u = r • x.u := rfl
@[simp, grind =] lemma smul_σ (r : ℝ) (x : Uh N) : (r • x).σ = r • x.σ := rfl
@[simp, grind =] lemma smul_p (r : ℝ) (x : Uh N) : (r • x).p = r • x.p := rfl

lemma toProd_injective : Function.Injective (fun x : Uh N ↦ (x.u, x.σ, x.p)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  cases h
  rfl

instance instAddCommGroup : AddCommGroup (Uh N) :=
  Function.Injective.addCommGroup (fun x : Uh N ↦ (x.u, x.σ, x.p)) toProd_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (Uh N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' (fun x : Uh N ↦ (x.u, x.σ, x.p)) fun _ _ ↦ rfl)
    toProd_injective (fun _ _ ↦ rfl)

end Algebraic

/-- Canonical `ℝ`-linear equivalence between `Uh N` and `Vh N × Sh N × Ph N`. -/
def toProdEquiv (N : ℕ) [NeZero N] : Uh N ≃ₗ[ℝ] Vh N × Sh N × Ph N where
  toFun x := (x.u, x.σ, x.p)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (N : ℕ) [NeZero N] [Finite (GridPoint N)] :
    FiniteDimensional ℝ (Uh N) :=
  Module.Finite.equiv (toProdEquiv N).symm

/-- Inner-product-space core on `Uh N` induced by the componentwise $L_2^h$ inner product
$(\bm{u}_1, \bm{u}_2)_h + (\bm{\sigma}_1, \bm{\sigma}_2)_h + (p_1, p_2)_h$. -/
@[instance_reducible]
noncomputable def core (N : ℕ) [NeZero N] : InnerProductSpace.Core ℝ (Uh N) where
  inner x y := Vh.l2Inner x.u y.u + ⟪x.σ, y.σ⟫ + ⟪x.p, y.p⟫
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial, vh_l2Inner_eq]
    rw [real_inner_comm x.u.x.val y.u.x.val, real_inner_comm x.u.y.val y.u.y.val,
      real_inner_comm x.σ y.σ, real_inner_comm x.p y.p]
  re_inner_nonneg x := by
    dsimp [RCLike.re]
    rw [Vh.l2Inner_self_eq_l2NormSq]
    exact add_nonneg (add_nonneg (Vh.l2NormSq_nonneg x.u) real_inner_self_nonneg)
      real_inner_self_nonneg
  definite x h := by
    rw [Vh.l2Inner_self_eq_l2NormSq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have hu : Vh.l2NormSq x.u = 0 := by
      linarith [Vh.l2NormSq_nonneg x.u, sq_nonneg ‖x.σ‖, sq_nonneg ‖x.p‖]
    have hσ : ‖x.σ‖ ^ 2 = 0 := by
      linarith [Vh.l2NormSq_nonneg x.u, sq_nonneg ‖x.σ‖, sq_nonneg ‖x.p‖]
    have hp : ‖x.p‖ ^ 2 = 0 := by
      linarith [Vh.l2NormSq_nonneg x.u, sq_nonneg ‖x.σ‖, sq_nonneg ‖x.p‖]
    rw [vh_l2NormSq_eq] at hu
    have hux : ‖x.u.x.val‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x.u.x.val‖, sq_nonneg ‖x.u.y.val‖]
    have huy : ‖x.u.y.val‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x.u.x.val‖, sq_nonneg ‖x.u.y.val‖]
    ext1
    · ext1
      · exact D0h.val_injective (norm_eq_zero.mp (sq_eq_zero_iff.mp hux))
      · exact D0h.val_injective (norm_eq_zero.mp (sq_eq_zero_iff.mp huy))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hσ)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  add_left x y z := by
    simp only [add_u, add_σ, add_p, vh_l2Inner_eq, Vh.add_x, Vh.add_y, D0h.val_add,
      inner_add_left]
    ring
  smul_left r x y := by
    simp only [smul_u, smul_σ, smul_p, vh_l2Inner_eq, Vh.smul_x, Vh.smul_y, D0h.val_smul,
      inner_smul_left, starRingEnd_apply, star_trivial]
    ring

noncomputable instance instNormedAddCommGroup (N : ℕ) [NeZero N] :
    NormedAddCommGroup (Uh N) :=
  (core N).toNormedAddCommGroup

noncomputable instance instInnerProductSpace (N : ℕ) [NeZero N] :
    InnerProductSpace ℝ (Uh N) :=
  InnerProductSpace.ofCore (core N).toCore

lemma inner_eq {N : ℕ} [NeZero N] (x y : Uh N) :
    ⟪x, y⟫ = Vh.l2Inner x.u y.u + ⟪x.σ, y.σ⟫ + ⟪x.p, y.p⟫ :=
  rfl

lemma norm_sq_eq {N : ℕ} [NeZero N] (x : Uh N) :
    ‖x‖ ^ 2 = Vh.l2NormSq x.u + ‖x.σ‖ ^ 2 + ‖x.p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, Vh.l2Inner_self_eq_l2NormSq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

end Uh

/-! ### 2. First-Order Stokes Bilinear Form $a$, Operator $A$, and Adjoint $A'$ (Eqs. 31–32) -/

/-- Discrete first-order Stokes bilinear form
$a : \mathcal{U}_h \times \mathcal{U}_h \to \mathbb{R}$ (Eq. 31):
$a((u_h, \sigma_h, p_h), (v_h, \tau_h, q_h)) =
(-\nabla_+ \cdot \bm{\sigma}_h + \nabla_+ p_h, \bm{v}_h)_h +
(\nabla_- \cdot \bm{u}_h, q_h)_h +
(\bm{\sigma}_h - \nabla_- \bm{u}_h, \bm{\tau}_h)_h$. -/
def stokesBilinear (N : ℕ) [NeZero N] : Uh N →ₗ[ℝ] Uh N →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦
        (⟪-(divTensorPos N x.σ).1 + diffXPos N x.p.val, y.u.x.val⟫ +
          ⟪-(divTensorPos N x.σ).2 + diffYPos N x.p.val, y.u.y.val⟫) +
        ⟪divH N x.u, y.p.val⟫ +
        ⟪x.σ - gradVecNeg N (x.u.x.val, x.u.y.val), y.σ⟫
      map_add' := fun y₁ y₂ ↦ by
        simp only [Uh.add_u, Uh.add_σ, Uh.add_p, Vh.add_x, Vh.add_y, D0h.val_add, Ph.val_add,
          inner_add_right]
        ring
      map_smul' := fun r y ↦ by
        simp only [Uh.smul_u, Uh.smul_σ, Uh.smul_p, Vh.smul_x, Vh.smul_y, D0h.val_smul,
          Ph.val_smul, inner_smul_right, RingHom.id_apply]
        ring }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Uh.add_u, Uh.add_σ, Uh.add_p,
      Vh.add_x, Vh.add_y, D0h.val_add, Ph.val_add, map_add, Prod.fst_add, Prod.snd_add,
      neg_add_rev, inner_add_left]
    rw [← Prod.mk_add_mk, map_add, add_sub_add_comm, inner_add_left]
    ring
  map_smul' r x := by
    ext y
    have hmk : ((r • x.u).x.val, (r • x.u).y.val) = r • (x.u.x.val, x.u.y.val) := rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Uh.smul_u, Uh.smul_σ,
      Uh.smul_p, hmk, map_smul, Prod.smul_fst, Prod.smul_snd, Ph.val_smul, RingHom.id_apply]
    simp only [inner_add_left, inner_neg_left, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    ring

lemma stokesBilinear_apply {N : ℕ} [NeZero N] (x y : Uh N) :
    stokesBilinear N x y =
      (⟪-(divTensorPos N x.σ).1 + diffXPos N x.p.val, y.u.x.val⟫ +
        ⟪-(divTensorPos N x.σ).2 + diffYPos N x.p.val, y.u.y.val⟫) +
      ⟪divH N x.u, y.p.val⟫ +
      ⟪x.σ - gradVecNeg N (x.u.x.val, x.u.y.val), y.σ⟫ :=
  rfl

/-- Discrete integration-by-parts duality between `stokesBilinear N x y` and its formal
adjoint expression (Eq. 32):
$a((u_h, \sigma_h, p_h), (v_h, \tau_h, q_h)) =
(\nabla_+ \cdot \bm{\tau}_h - \nabla_+ q_h, \bm{u}_h)_h +
(-\nabla_- \cdot \bm{v}_h, p_h)_h +
(\bm{\tau}_h + \nabla_- \bm{v}_h, \bm{\sigma}_h)_h$. -/
lemma stokesBilinear_eq_adjoint_form {N : ℕ} [NeZero N] (x y : Uh N) :
    stokesBilinear N x y =
      (⟪(divTensorPos N y.σ).1 - diffXPos N y.p.val, x.u.x.val⟫ +
        ⟪(divTensorPos N y.σ).2 - diffYPos N y.p.val, x.u.y.val⟫) +
      ⟪-divH N y.u, x.p.val⟫ +
      ⟪y.σ + gradVecNeg N (y.u.x.val, y.u.y.val), x.σ⟫ := by
  rw [stokesBilinear_apply]
  have h1 : ⟪-(divTensorPos N x.σ).1 + diffXPos N x.p.val, y.u.x.val⟫ +
      ⟪-(divTensorPos N x.σ).2 + diffYPos N x.p.val, y.u.y.val⟫ =
      ⟪x.σ, gradVecNeg N (y.u.x.val, y.u.y.val)⟫ - ⟪divH N y.u, x.p.val⟫ := by
    have hσ := inner_divTensorPos_eq_neg_inner_gradVecNeg x.σ y.u
    have hp := inner_divH_eq_neg_inner_gradScalarPos y.u x.p.val
    rw [inner_add_left, inner_add_left, inner_neg_left, inner_neg_left,
      real_inner_comm y.u.x.val (diffXPos N x.p.val),
      real_inner_comm y.u.y.val (diffYPos N x.p.val)]
    linarith
  have h2 : ⟪divH N x.u, y.p.val⟫ =
      -⟪diffXPos N y.p.val, x.u.x.val⟫ - ⟪diffYPos N y.p.val, x.u.y.val⟫ := by
    rw [inner_divH_eq_neg_inner_gradScalarPos,
      real_inner_comm x.u.x.val (diffXPos N y.p.val),
      real_inner_comm x.u.y.val (diffYPos N y.p.val)]
  have h3 : ⟪x.σ - gradVecNeg N (x.u.x.val, x.u.y.val), y.σ⟫ =
      ⟪y.σ, x.σ⟫ + ⟪(divTensorPos N y.σ).1, x.u.x.val⟫ +
        ⟪(divTensorPos N y.σ).2, x.u.y.val⟫ := by
    have hτ := inner_divTensorPos_eq_neg_inner_gradVecNeg y.σ x.u
    rw [inner_sub_left, real_inner_comm x.σ y.σ,
      real_inner_comm y.σ (gradVecNeg N (x.u.x.val, x.u.y.val))]
    linarith
  rw [h1, h2, h3, inner_neg_left, inner_sub_left, inner_sub_left, inner_add_left,
    real_inner_comm x.σ (gradVecNeg N (y.u.x.val, y.u.y.val))]
  ring

/-- Continuous Stokes operator $A : \mathcal{U}_h \to \mathcal{U}_h'$ defined by
$\langle A u_h, v_h \rangle = a(u_h, v_h)$ (`paper.tex:582-583`). -/
def stokesOp (N : ℕ) [NeZero N] : Uh N →L[ℝ] StrongDual ℝ (Uh N) :=
  ({ toFun := fun x ↦ (stokesBilinear N x).toContinuousLinearMap
     map_add' := fun x₁ x₂ ↦ by ext y; simp
     map_smul' := fun r x ↦ by ext y; simp } :
    Uh N →ₗ[ℝ] StrongDual ℝ (Uh N)).toContinuousLinearMap

/-- Continuous adjoint operator $A' : \mathcal{U}_h \to \mathcal{U}_h'$ defined by
$\langle A' v_h, u_h \rangle = a(u_h, v_h)$ (Eq. 32). -/
def stokesAdjointOp (N : ℕ) [NeZero N] : Uh N →L[ℝ] StrongDual ℝ (Uh N) :=
  ({ toFun := fun y ↦ ((stokesBilinear N).flip y).toContinuousLinearMap
     map_add' := fun y₁ y₂ ↦ by ext x; simp
     map_smul' := fun r y ↦ by ext x; simp } :
    Uh N →ₗ[ℝ] StrongDual ℝ (Uh N)).toContinuousLinearMap

lemma stokesOp_apply_apply {N : ℕ} [NeZero N] (x y : Uh N) :
    stokesOp N x y = stokesBilinear N x y :=
  rfl

lemma stokesAdjointOp_apply_apply {N : ℕ} [NeZero N] (y x : Uh N) :
    stokesAdjointOp N y x = stokesBilinear N x y :=
  rfl

/-- Explicit Riesz representative of $A' v_h \in \mathcal{U}_h'$ in $\mathcal{U}_h$ under the
componentwise $L_2^h$ inner product:
$R_{\mathcal{U}_h}(A' (v_h, \tau_h, q_h)) =
(\pi_0(\nabla_+ \cdot \bm{\tau}_h - \nabla_+ q_h),\, \bm{\tau}_h + \nabla_- \bm{v}_h,\,
-\nabla_- \cdot \bm{v}_h)$. -/
def stokesAdjointRiesz (N : ℕ) [NeZero N] : Uh N →ₗ[ℝ] Uh N where
  toFun y :=
    { u := ⟨projZeroBoundary N ((divTensorPos N y.σ).1 - diffXPos N y.p.val),
        projZeroBoundary N ((divTensorPos N y.σ).2 - diffYPos N y.p.val)⟩
      σ := y.σ + gradVecNeg N (y.u.x.val, y.u.y.val)
      p := ⟨-divH N y.u, (PhSubmodule N).neg_mem (divH_mem_PhSubmodule y.u)⟩ }
  map_add' y₁ y₂ := by
    ext1
    · ext1 <;>
        simp only [Uh.add_u, Uh.add_σ, Uh.add_p, Vh.add_x, Vh.add_y, Ph.val_add,
          map_add, Prod.fst_add, Prod.snd_add, map_sub] <;> abel
    · simp only [Uh.add_u, Uh.add_σ, Vh.add_x, Vh.add_y, D0h.val_add]
      rw [← Prod.mk_add_mk, map_add]
      abel
    · ext pt
      simp only [Uh.add_u, Uh.add_p, Ph.val_add, DiscreteL2Space.add_apply, map_add,
        DiscreteL2Space.neg_apply]
      ring
  map_smul' r y := by
    ext1
    · ext1 <;>
        simp only [Uh.smul_u, Uh.smul_σ, Uh.smul_p, Vh.smul_x, Vh.smul_y, Ph.val_smul,
          map_smul, Prod.smul_fst, Prod.smul_snd, ← smul_sub, RingHom.id_apply]
    · simp only [Uh.smul_u, Uh.smul_σ, Vh.smul_x, Vh.smul_y, D0h.val_smul, RingHom.id_apply]
      rw [← Prod.smul_mk, map_smul, smul_add]
    · ext pt
      simp only [Uh.smul_u, Uh.smul_p, Ph.val_smul, DiscreteL2Space.smul_apply, map_smul,
        DiscreteL2Space.neg_apply, RingHom.id_apply]
      ring

lemma inner_stokesAdjointRiesz_eq {N : ℕ} [NeZero N] (y x : Uh N) :
    ⟪stokesAdjointRiesz N y, x⟫ = stokesAdjointOp N y x := by
  rw [stokesAdjointOp_apply_apply, stokesBilinear_eq_adjoint_form, Uh.inner_eq, vh_l2Inner_eq,
    Ph.inner_eq]
  dsimp only [stokesAdjointRiesz, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_projZeroBoundary_eq, inner_projZeroBoundary_eq]
  ring

lemma norm_stokesAdjointOp_eq_norm_stokesAdjointRiesz {N : ℕ} [NeZero N] (y : Uh N) :
    ‖stokesAdjointOp N y‖ = ‖stokesAdjointRiesz N y‖ := by
  have heq : stokesAdjointOp N y =
      (InnerProductSpace.toDual ℝ (Uh N)) (stokesAdjointRiesz N y) := by
    ext x
    rw [InnerProductSpace.toDual_apply_apply, inner_stokesAdjointRiesz_eq]
  rw [heq, LinearIsometryEquiv.norm_map]

/-! ### 3. Graph-Adjoint Test Space $\mathcal{V}_h$ and Operator $A$ -/

/-- Graph-adjoint test space $\mathcal{V}_h = \mathcal{U}_h$ equipped with the graph inner product
$\langle v_h, w_h \rangle_{\mathcal{V}_h} = \langle v_h, w_h \rangle_{\mathcal{U}_h} +
\langle A' v_h, A' w_h \rangle_{\mathcal{U}_h'}$ (`paper.tex:595`). -/
@[ext]
structure VhTest (N : ℕ) [NeZero N] where
  /-- Underlying discrete Stokes field in $\mathcal{U}_h$. -/
  val : Uh N

namespace VhTest

section Algebraic

variable {N : ℕ} [NeZero N]

lemma val_injective : Function.Injective (@VhTest.val N _) := by
  rintro ⟨_⟩ ⟨_⟩ rfl
  rfl

instance instZero : Zero (VhTest N) := ⟨⟨0⟩⟩
instance instAdd : Add (VhTest N) := ⟨fun v w ↦ ⟨v.val + w.val⟩⟩
instance instNeg : Neg (VhTest N) := ⟨fun v ↦ ⟨-v.val⟩⟩
instance instSub : Sub (VhTest N) := ⟨fun v w ↦ ⟨v.val - w.val⟩⟩
instance instSMulNat : SMul ℕ (VhTest N) := ⟨fun n v ↦ ⟨n • v.val⟩⟩
instance instSMulInt : SMul ℤ (VhTest N) := ⟨fun n v ↦ ⟨n • v.val⟩⟩
instance instSMulReal : SMul ℝ (VhTest N) := ⟨fun r v ↦ ⟨r • v.val⟩⟩

@[simp, grind =] lemma zero_val : (0 : VhTest N).val = 0 := rfl
@[simp, grind =] lemma add_val (v w : VhTest N) : (v + w).val = v.val + w.val := rfl
@[simp, grind =] lemma neg_val (v : VhTest N) : (-v).val = -v.val := rfl
@[simp, grind =] lemma sub_val (v w : VhTest N) : (v - w).val = v.val - w.val := rfl
@[simp, grind =] lemma smul_val (r : ℝ) (v : VhTest N) : (r • v).val = r • v.val := rfl

instance instAddCommGroup : AddCommGroup (VhTest N) :=
  Function.Injective.addCommGroup VhTest.val val_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (VhTest N) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' VhTest.val fun _ _ ↦ rfl) val_injective (fun _ _ ↦ rfl)

end Algebraic

/-- Canonical `ℝ`-linear equivalence between `VhTest N` and `Uh N`. -/
def toUhEquiv (N : ℕ) [NeZero N] : VhTest N ≃ₗ[ℝ] Uh N where
  toFun v := v.val
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (N : ℕ) [NeZero N] [Finite (GridPoint N)] :
    FiniteDimensional ℝ (VhTest N) :=
  Module.Finite.equiv (toUhEquiv N).symm

/-- Inner-product-space core on `VhTest N` induced by the graph-adjoint inner product
$\langle v_h, w_h \rangle_{\mathcal{U}_h} + \langle A' v_h, A' w_h \rangle_{\mathcal{U}_h'}$. -/
@[instance_reducible]
noncomputable def core (N : ℕ) [NeZero N] : InnerProductSpace.Core ℝ (VhTest N) where
  inner v w := ⟪v.val, w.val⟫ + ⟪stokesAdjointRiesz N v.val, stokesAdjointRiesz N w.val⟫
  conj_inner_symm v w := by
    simp only [starRingEnd_apply, star_trivial]
    rw [real_inner_comm v.val w.val,
      real_inner_comm (stokesAdjointRiesz N v.val) (stokesAdjointRiesz N w.val)]
  re_inner_nonneg v := by
    dsimp [RCLike.re]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite v h := by
    simp only [real_inner_self_eq_norm_sq] at h
    have hv : ‖v.val‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖v.val‖, sq_nonneg ‖stokesAdjointRiesz N v.val‖]
    exact val_injective (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))
  add_left u v w := by
    simp only [add_val, map_add, inner_add_left]
    ring
  smul_left r v w := by
    simp only [smul_val, map_smul, inner_smul_left, starRingEnd_apply, star_trivial]
    ring

noncomputable instance instNormedAddCommGroup (N : ℕ) [NeZero N] :
    NormedAddCommGroup (VhTest N) :=
  (core N).toNormedAddCommGroup

noncomputable instance instInnerProductSpace (N : ℕ) [NeZero N] :
    InnerProductSpace ℝ (VhTest N) :=
  InnerProductSpace.ofCore (core N).toCore

lemma inner_eq {N : ℕ} [NeZero N] (v w : VhTest N) :
    ⟪v, w⟫ = ⟪v.val, w.val⟫ + ⟪stokesAdjointRiesz N v.val, stokesAdjointRiesz N w.val⟫ :=
  rfl

lemma inner_eq_add_stokesAdjointOp {N : ℕ} [NeZero N] (v w : VhTest N) :
    ⟪v, w⟫ = ⟪v.val, w.val⟫ + stokesAdjointOp N v.val (stokesAdjointRiesz N w.val) := by
  rw [inner_eq, inner_stokesAdjointRiesz_eq]

lemma norm_sq_eq {N : ℕ} [NeZero N] (v : VhTest N) :
    ‖v‖ ^ 2 = ‖v.val‖ ^ 2 + ‖stokesAdjointOp N v.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_stokesAdjointOp_eq_norm_stokesAdjointRiesz]

end VhTest

/-- Continuous discrete Stokes operator $A : \mathcal{U}_h \to \mathcal{V}_h'$ defined by
$\langle A u_h, v_h \rangle = a(u_h, v_h)$ (Section 3, `paper.tex:599`). -/
def stokesBilinearOp (N : ℕ) [NeZero N] : Uh N →L[ℝ] StrongDual ℝ (VhTest N) :=
  ({ toFun := fun x ↦
       ((stokesBilinear N x).comp (VhTest.toUhEquiv N).toLinearMap).toContinuousLinearMap
     map_add' := fun x₁ x₂ ↦ by ext y; simp
     map_smul' := fun r x ↦ by ext y; simp } :
    Uh N →ₗ[ℝ] StrongDual ℝ (VhTest N)).toContinuousLinearMap

@[simp, grind =]
lemma stokesBilinearOp_apply_apply {N : ℕ} [NeZero N] (x : Uh N) (y : VhTest N) :
    stokesBilinearOp N x y = stokesBilinear N x y.val :=
  rfl

/-- Explicit componentwise expression for the formal-adjoint test inner product
$\langle A' v_h, A' w_h \rangle_{\mathcal{U}_h'}$ in terms of $\pi_0$ (Section 4.2, Eq. (66),
`paper.tex:1326-1334`). -/
theorem stokesAdjointInner_eq_explicit {N : ℕ} [NeZero N] (v w : Uh N) :
    ⟪stokesAdjointRiesz N v, stokesAdjointRiesz N w⟫ =
      (⟪(projZeroBoundary N ((divTensorPos N v.σ).1 - diffXPos N v.p.val)).val,
          (projZeroBoundary N ((divTensorPos N w.σ).1 - diffXPos N w.p.val)).val⟫ +
        ⟪(projZeroBoundary N ((divTensorPos N v.σ).2 - diffYPos N v.p.val)).val,
          (projZeroBoundary N ((divTensorPos N w.σ).2 - diffYPos N w.p.val)).val⟫) +
      ⟪divH N v.u, divH N w.u⟫ +
      ⟪v.σ + gradVecNeg N (v.u.x.val, v.u.y.val),
        w.σ + gradVecNeg N (w.u.x.val, w.u.y.val)⟫ := by
  rw [Uh.inner_eq, Ph.inner_eq]
  change (⟪(projZeroBoundary N ((divTensorPos N v.σ).1 - diffXPos N v.p.val)).val,
          (projZeroBoundary N ((divTensorPos N w.σ).1 - diffXPos N w.p.val)).val⟫ +
        ⟪(projZeroBoundary N ((divTensorPos N v.σ).2 - diffYPos N v.p.val)).val,
          (projZeroBoundary N ((divTensorPos N w.σ).2 - diffYPos N w.p.val)).val⟫) +
      ⟪v.σ + gradVecNeg N (v.u.x.val, v.u.y.val),
        w.σ + gradVecNeg N (w.u.x.val, w.u.y.val)⟫ +
      ⟪-divH N v.u, -divH N w.u⟫ = _
  rw [inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- Componentwise expression for the graph-adjoint test inner product on $\mathcal{V}_h$
combining the $\mathcal{U}_h$ $L_2^h$ product (Eq. (65)) with Eq. (66)
(`paper.tex:595`, `paper.tex:1312-1334`). -/
theorem graphAdjointInner_eq_explicit {N : ℕ} [NeZero N] (v w : VhTest N) :
    ⟪v, w⟫ =
      ⟪v.val, w.val⟫ +
        Vh.l2Inner (stokesAdjointRiesz N v.val).u (stokesAdjointRiesz N w.val).u +
        ⟪divH N v.val.u, divH N w.val.u⟫ +
        ⟪v.val.σ + gradVecNeg N (v.val.u.x.val, v.val.u.y.val),
          w.val.σ + gradVecNeg N (w.val.u.x.val, w.val.u.y.val)⟫ := by
  rw [VhTest.inner_eq, stokesAdjointInner_eq_explicit]
  change ⟪v.val, w.val⟫ +
      (Vh.l2Inner (stokesAdjointRiesz N v.val).u (stokesAdjointRiesz N w.val).u +
        ⟪divH N v.val.u, divH N w.val.u⟫ +
        ⟪v.val.σ + gradVecNeg N (v.val.u.x.val, v.val.u.y.val),
          w.val.σ + gradVecNeg N (w.val.u.x.val, w.val.u.y.val)⟫) = _
  ring

/-- Fully expanded componentwise expression for the graph-adjoint test inner product on
$\mathcal{V}_h$ with $\pi_0$ written explicitly (Section 4.2, Eqs. (65)–(66),
`paper.tex:1312-1334`). -/
theorem graphAdjointInner_eq_components {N : ℕ} [NeZero N] (v w : VhTest N) :
    ⟪v, w⟫ =
      ⟪v.val, w.val⟫ +
        (⟪(projZeroBoundary N ((divTensorPos N v.val.σ).1 - diffXPos N v.val.p.val)).val,
            (projZeroBoundary N ((divTensorPos N w.val.σ).1 - diffXPos N w.val.p.val)).val⟫ +
          ⟪(projZeroBoundary N ((divTensorPos N v.val.σ).2 - diffYPos N v.val.p.val)).val,
            (projZeroBoundary N ((divTensorPos N w.val.σ).2 - diffYPos N w.val.p.val)).val⟫) +
        ⟪divH N v.val.u, divH N w.val.u⟫ +
        ⟪v.val.σ + gradVecNeg N (v.val.u.x.val, v.val.u.y.val),
          w.val.σ + gradVecNeg N (w.val.u.x.val, w.val.u.y.val)⟫ := by
  rw [VhTest.inner_eq, stokesAdjointInner_eq_explicit]
  ring

/-! ### 4. Adjoint Isomorphism (`lem:adjoint-isomorphism`) -/

/-- Injectivity of the Riesz representative $R_{\mathcal{U}_h} \circ A' : \mathcal{U}_h \to
\mathcal{U}_h$ (`lem:adjoint-isomorphism`, `paper.tex:621-646`). -/
theorem stokesAdjointRiesz_injective {N : ℕ} [NeZero N] :
    Function.Injective (stokesAdjointRiesz N) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hσ_eq : v.σ + gradVecNeg N (v.u.x.val, v.u.y.val) = 0 := congrArg Uh.σ hv
  have hσ : v.σ = -gradVecNeg N (v.u.x.val, v.u.y.val) := eq_neg_of_add_eq_zero_left hσ_eq
  have hp_eq : -divH N v.u = 0 := congrArg (fun x : Uh N ↦ x.p.val) hv
  have hdiv : divH N v.u = 0 := neg_eq_zero.mp hp_eq
  have htest_u : ⟪stokesAdjointRiesz N v, ⟨v.u, 0, 0⟩⟫ = 0 := by
    rw [hv, inner_zero_left]
  rw [inner_stokesAdjointRiesz_eq, stokesAdjointOp_apply_apply,
    stokesBilinear_eq_adjoint_form] at htest_u
  simp only [Ph.val_zero, inner_zero_right, add_zero] at htest_u
  have h1 := inner_divTensorPos_eq_neg_inner_gradVecNeg v.σ v.u
  have h2 := inner_divH_eq_neg_inner_gradScalarPos v.u v.p.val
  rw [hdiv, inner_zero_left, real_inner_comm (diffXPos N v.p.val) v.u.x.val,
    real_inner_comm (diffYPos N v.p.val) v.u.y.val] at h2
  have hunorm : ‖v.u‖ ^ 2 = 0 := by
    rw [← norm_gradVecNeg_eq_norm_Vh, ← real_inner_self_eq_norm_sq]
    have hneg_inner : -⟪v.σ, gradVecNeg N (v.u.x.val, v.u.y.val)⟫ =
        ⟪gradVecNeg N (v.u.x.val, v.u.y.val), gradVecNeg N (v.u.x.val, v.u.y.val)⟫ := by
      rw [hσ, inner_neg_left, neg_neg]
    rw [inner_sub_left, inner_sub_left] at htest_u
    linarith
  have hu : v.u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hunorm)
  have hσ0 : v.σ = 0 := by
    have hzero : ((0 : Dh N), (0 : Dh N)) = 0 := rfl
    rw [hσ, hu, Vh.zero_x, Vh.zero_y, D0h.val_zero, hzero, map_zero, neg_zero]
  have hp_range : v.p.val ∈ LinearMap.range (divH N) := by
    rw [range_divH_eq_Ph]
    exact v.p.mem
  obtain ⟨u₀, hu₀⟩ := hp_range
  have htest_p : ⟪stokesAdjointRiesz N v, ⟨u₀, 0, 0⟩⟫ = 0 := by
    rw [hv, inner_zero_left]
  rw [inner_stokesAdjointRiesz_eq, stokesAdjointOp_apply_apply,
    stokesBilinear_eq_adjoint_form] at htest_p
  simp only [hσ0, map_zero, Prod.fst_zero, Prod.snd_zero, zero_sub, Ph.val_zero,
    inner_neg_left, inner_zero_right, add_zero] at htest_p
  have h3 := inner_divH_eq_neg_inner_gradScalarPos u₀ v.p.val
  rw [hu₀, ← Ph.inner_eq, real_inner_self_eq_norm_sq,
    real_inner_comm (diffXPos N v.p.val) u₀.x.val,
    real_inner_comm (diffYPos N v.p.val) u₀.y.val] at h3
  have hpnorm : ‖v.p‖ ^ 2 = 0 := by linarith
  have hp : v.p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hpnorm)
  ext1
  · exact hu
  · exact hσ0
  · exact hp

/-- Injectivity of the formal Stokes adjoint $A' : \mathcal{U}_h \to \mathcal{U}_h'$
(`lem:adjoint-isomorphism`). -/
theorem stokesAdjoint_injective {N : ℕ} [NeZero N] :
    Function.Injective (stokesAdjointOp N) := by
  intro y₁ y₂ h
  apply stokesAdjointRiesz_injective
  have h1 := congrArg (fun f : StrongDual ℝ (Uh N) ↦ f (stokesAdjointRiesz N y₁ -
    stokesAdjointRiesz N y₂)) h
  rw [← inner_stokesAdjointRiesz_eq, ← inner_stokesAdjointRiesz_eq,
    ← sub_eq_zero, ← inner_sub_left, inner_self_eq_zero] at h1
  exact sub_eq_zero.mp h1

/-- Linear automorphism $R_{\mathcal{U}_h} \circ A' : \mathcal{U}_h \simeq_{\mathbb{R}}
\mathcal{U}_h$ (`lem:adjoint-isomorphism`). -/
def stokesAdjointRiesz_equiv (N : ℕ) [NeZero N] : Uh N ≃ₗ[ℝ] Uh N :=
  LinearEquiv.ofInjectiveEndo (stokesAdjointRiesz N) stokesAdjointRiesz_injective

@[simp, grind =]
lemma stokesAdjointRiesz_equiv_apply {N : ℕ} [NeZero N] (y : Uh N) :
    stokesAdjointRiesz_equiv N y = stokesAdjointRiesz N y :=
  rfl

/-- Linear isomorphism $A' : \mathcal{U}_h \simeq_{\mathbb{R}} \mathcal{U}_h'$
(`lem:adjoint-isomorphism`). -/
def stokesAdjoint_equiv (N : ℕ) [NeZero N] : Uh N ≃ₗ[ℝ] StrongDual ℝ (Uh N) :=
  (stokesAdjointRiesz_equiv N).trans (InnerProductSpace.toDual ℝ (Uh N)).toLinearEquiv

@[simp, grind =]
lemma stokesAdjoint_equiv_apply {N : ℕ} [NeZero N] (y : Uh N) :
    stokesAdjoint_equiv N y = stokesAdjointOp N y := by
  ext x
  simp [stokesAdjoint_equiv, inner_stokesAdjointRiesz_eq]

/-! ### 5. Mesh-Uniform Adjoint Lower Bound (`lem:adjoin-bound`) -/

private lemma inner_gradVecNeg_eq_inner_Vh {N : ℕ} [NeZero N] (u v : Vh N) :
    ⟪gradVecNeg N (u.x.val, u.y.val), gradVecNeg N (v.x.val, v.y.val)⟫ = ⟪u, v⟫ := by
  rw [Sh.inner_eq, Vh.inner_eq, inner_D0h_eq_gradInner, inner_D0h_eq_gradInner,
    gradInner_eq, gradInner_eq]
  simp only [gradVecNeg_eq, inner_diffXPos_eq_inner_diffXNeg,
    inner_diffYPos_eq_inner_diffYNeg]
  ring

private lemma l2Inner_vh_le {N : ℕ} [NeZero N] (u v : Vh N) :
    Vh.l2Inner u v ≤ 2 * Real.sqrt (Vh.l2NormSq u) * ‖v‖ := by
  have hx := abs_real_inner_le_norm u.x.val v.x.val
  have hy := abs_real_inner_le_norm u.y.val v.y.val
  have h1 : Vh.l2Inner u v ≤ ‖u.x.val‖ * ‖v.x.val‖ + ‖u.y.val‖ * ‖v.y.val‖ := by
    rw [vh_l2Inner_eq]
    linarith [le_abs_self ⟪u.x.val, v.x.val⟫, le_abs_self ⟪u.y.val, v.y.val⟫]
  have hcs : (‖u.x.val‖ * ‖v.x.val‖ + ‖u.y.val‖ * ‖v.y.val‖) ^ 2 ≤
      Vh.l2NormSq u * Vh.l2NormSq v := by
    rw [vh_l2NormSq_eq, vh_l2NormSq_eq]
    nlinarith [sq_nonneg (‖u.x.val‖ * ‖v.y.val‖ - ‖u.y.val‖ * ‖v.x.val‖)]
  have hv_sq : Vh.l2NormSq v ≤ (2 * ‖v‖) ^ 2 := by
    have h4 := Vh.l2NormSq_le_four_norm_sq v
    linarith
  have hprod_sq : (‖u.x.val‖ * ‖v.x.val‖ + ‖u.y.val‖ * ‖v.y.val‖) ^ 2 ≤
      (2 * Real.sqrt (Vh.l2NormSq u) * ‖v‖) ^ 2 := by
    calc (‖u.x.val‖ * ‖v.x.val‖ + ‖u.y.val‖ * ‖v.y.val‖) ^ 2
        ≤ Vh.l2NormSq u * Vh.l2NormSq v := hcs
      _ ≤ Vh.l2NormSq u * (2 * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hv_sq (Vh.l2NormSq_nonneg u)
      _ = (2 * Real.sqrt (Vh.l2NormSq u) * ‖v‖) ^ 2 := by
          have hrhs : (2 * Real.sqrt (Vh.l2NormSq u) * ‖v‖) ^ 2 =
              (2 : ℝ) ^ 2 * (Real.sqrt (Vh.l2NormSq u)) ^ 2 * ‖v‖ ^ 2 := by ring
          rw [hrhs, Real.sq_sqrt (Vh.l2NormSq_nonneg u)]
          ring
  have hnonneg_lhs : 0 ≤ ‖u.x.val‖ * ‖v.x.val‖ + ‖u.y.val‖ * ‖v.y.val‖ := by positivity
  have hnonneg_rhs : 0 ≤ 2 * Real.sqrt (Vh.l2NormSq u) * ‖v‖ := by positivity
  have hsqrt := (sq_le_sq₀ hnonneg_lhs hnonneg_rhs).mp hprod_sq
  linarith

private lemma stokesAdjointRiesz_component_eqs {N : ℕ} [NeZero N] {w rhs : Uh N}
    (hw : stokesAdjointRiesz N w = rhs) :
    w.σ = rhs.σ - gradVecNeg N (w.u.x.val, w.u.y.val) ∧
    divH N w.u = -rhs.p.val ∧
    ∀ u' : Vh N, ⟪w.u, u'⟫ + ⟪divH N u', w.p.val⟫ =
      Vh.l2Inner rhs.u u' + ⟪rhs.σ, gradVecNeg N (u'.x.val, u'.y.val)⟫ := by
  have hσ_eq : w.σ + gradVecNeg N (w.u.x.val, w.u.y.val) = rhs.σ := congrArg Uh.σ hw
  have hσ : w.σ = rhs.σ - gradVecNeg N (w.u.x.val, w.u.y.val) := eq_sub_of_add_eq hσ_eq
  have hp_eq : -divH N w.u = rhs.p.val := congrArg (fun x : Uh N ↦ x.p.val) hw
  have hdiv : divH N w.u = -rhs.p.val := neg_eq_iff_eq_neg.mp hp_eq
  refine ⟨hσ, hdiv, fun u' ↦ ?_⟩
  have hinner : ⟪stokesAdjointRiesz N w, ⟨u', 0, 0⟩⟫ = ⟪rhs, ⟨u', 0, 0⟩⟫ := by
    rw [hw]
  rw [inner_stokesAdjointRiesz_eq, stokesAdjointOp_apply_apply,
    stokesBilinear_eq_adjoint_form, Uh.inner_eq] at hinner
  simp only [Ph.val_zero, inner_zero_right, add_zero] at hinner
  have h1 : ⟪(divTensorPos N w.σ).1, u'.x.val⟫ + ⟪(divTensorPos N w.σ).2, u'.y.val⟫ =
      -⟪rhs.σ, gradVecNeg N (u'.x.val, u'.y.val)⟫ + ⟪w.u, u'⟫ := by
    rw [inner_divTensorPos_eq_neg_inner_gradVecNeg, hσ, inner_sub_left,
      inner_gradVecNeg_eq_inner_Vh]
    ring
  have h2 := inner_divH_eq_neg_inner_gradScalarPos u' w.p.val
  rw [real_inner_comm (diffXPos N w.p.val) u'.x.val,
    real_inner_comm (diffYPos N w.p.val) u'.y.val] at h2
  rw [inner_sub_left, inner_sub_left] at hinner
  linarith

/-- Claim 1 of `lem:adjoin-bound` (`paper.tex:753-835`): velocity-forcing stability bound
$\|v_h^{\bm{f}}\|_{\mathcal{U}_h}^2 \le 256000000000020 \|\bm{f}\|_h^2$. -/
theorem stokesAdjoint_claim1_bound {N : ℕ} [NeZero N] {w : Uh N} {f : Vh N}
    (hw : stokesAdjointRiesz N w = ⟨f, 0, 0⟩) :
    ‖w‖ ^ 2 ≤ 256000000000020 * Vh.l2NormSq f := by
  obtain ⟨hσ, hdiv, hvar⟩ := stokesAdjointRiesz_component_eqs hw
  simp only [Ph.val_zero, neg_zero, zero_sub, inner_zero_left, add_zero] at hσ hdiv hvar
  have hu_var := hvar w.u
  rw [hdiv, inner_zero_left, add_zero, real_inner_self_eq_norm_sq] at hu_var
  have hu_le1 : ‖w.u‖ ^ 2 ≤ (2 * Real.sqrt (Vh.l2NormSq f)) * ‖w.u‖ := by
    have := l2Inner_vh_le f w.u
    linarith
  have hu_le : ‖w.u‖ ≤ 2 * Real.sqrt (Vh.l2NormSq f) := by
    by_cases hu0 : ‖w.u‖ = 0
    · rw [hu0]
      positivity
    · have hpos : 0 < ‖w.u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      nlinarith
  have hu_sq : ‖w.u‖ ^ 2 ≤ 4 * Vh.l2NormSq f := by
    calc ‖w.u‖ ^ 2 ≤ (2 * Real.sqrt (Vh.l2NormSq f)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hu_le 2
      _ = 4 * Vh.l2NormSq f := by
          rw [mul_pow, Real.sq_sqrt (Vh.l2NormSq_nonneg f)]
          ring
  have hl2_sq : Vh.l2NormSq w.u ≤ 16 * Vh.l2NormSq f := by
    linarith [Vh.l2NormSq_le_four_norm_sq w.u]
  have hσ_sq : ‖w.σ‖ ^ 2 ≤ 4 * Vh.l2NormSq f := by
    rw [hσ, norm_neg, norm_gradVecNeg_eq_norm_Vh]
    exact hu_sq
  obtain ⟨u', hdiv_u', hu'_norm⟩ := exists_divH_eq_and_gradNorm_le w.p
  have hp_var := hvar u'
  rw [hdiv_u', ← Ph.inner_eq, real_inner_self_eq_norm_sq] at hp_var
  have hcs_u : |⟪w.u, u'⟫| ≤ ‖w.u‖ * ‖u'‖ := abs_real_inner_le_norm w.u u'
  have hl2_u' := l2Inner_vh_le f u'
  have hp_le1 : ‖w.p‖ ^ 2 ≤ 4 * Real.sqrt (Vh.l2NormSq f) * ‖u'‖ := by
    have h1 : -⟪w.u, u'⟫ ≤ ‖w.u‖ * ‖u'‖ := by linarith [neg_le_abs ⟪w.u, u'⟫]
    nlinarith [norm_nonneg u']
  have hp_le2 : ‖w.p‖ ^ 2 ≤ (16000000 * Real.sqrt (Vh.l2NormSq f)) * ‖w.p‖ := by
    have hu'b : ‖u'‖ ≤ 4000000 * ‖w.p‖ := by norm_num at hu'_norm; exact hu'_norm
    nlinarith [Real.sqrt_nonneg (Vh.l2NormSq f)]
  have hp_le : ‖w.p‖ ≤ 16000000 * Real.sqrt (Vh.l2NormSq f) := by
    by_cases hp0 : ‖w.p‖ = 0
    · rw [hp0]
      positivity
    · have hpos : 0 < ‖w.p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
      nlinarith
  have hp_sq : ‖w.p‖ ^ 2 ≤ 256000000000000 * Vh.l2NormSq f := by
    calc ‖w.p‖ ^ 2 ≤ (16000000 * Real.sqrt (Vh.l2NormSq f)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hp_le 2
      _ = 256000000000000 * Vh.l2NormSq f := by
          rw [mul_pow, Real.sq_sqrt (Vh.l2NormSq_nonneg f)]
          ring
  rw [Uh.norm_sq_eq]
  linarith

/-- Claim 2 of `lem:adjoin-bound` (`paper.tex:837-897`): tensor-forcing stability bound
$\|v_h^{\bm{h}}\|_{\mathcal{U}_h}^2 \le 64000000000008 \|\bm{h}\|_h^2$. -/
theorem stokesAdjoint_claim2_bound {N : ℕ} [NeZero N] {w : Uh N} {h : Sh N}
    (hw : stokesAdjointRiesz N w = ⟨0, h, 0⟩) :
    ‖w‖ ^ 2 ≤ 64000000000008 * ‖h‖ ^ 2 := by
  obtain ⟨hσ, hdiv, hvar⟩ := stokesAdjointRiesz_component_eqs hw
  simp only [Ph.val_zero, neg_zero, vh_l2Inner_eq, Vh.zero_x, Vh.zero_y, D0h.val_zero,
    inner_zero_left, add_zero, zero_add] at hσ hdiv hvar
  have hu_var := hvar w.u
  rw [hdiv, inner_zero_left, add_zero, real_inner_self_eq_norm_sq] at hu_var
  have hu_le1 : ‖w.u‖ ^ 2 ≤ ‖h‖ * ‖w.u‖ := by
    have hcs := abs_real_inner_le_norm h (gradVecNeg N (w.u.x.val, w.u.y.val))
    rw [norm_gradVecNeg_eq_norm_Vh] at hcs
    linarith [le_abs_self ⟪h, gradVecNeg N (w.u.x.val, w.u.y.val)⟫]
  have hu_le : ‖w.u‖ ≤ ‖h‖ := by
    by_cases hu0 : ‖w.u‖ = 0
    · rw [hu0]
      exact norm_nonneg _
    · have hpos : 0 < ‖w.u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      nlinarith
  have hu_sq : ‖w.u‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
  have hl2_sq : Vh.l2NormSq w.u ≤ 4 * ‖h‖ ^ 2 := by
    linarith [Vh.l2NormSq_le_four_norm_sq w.u]
  have hσ_norm : ‖w.σ‖ ≤ 2 * ‖h‖ := by
    calc ‖w.σ‖ = ‖h - gradVecNeg N (w.u.x.val, w.u.y.val)‖ := by rw [hσ]
      _ ≤ ‖h‖ + ‖gradVecNeg N (w.u.x.val, w.u.y.val)‖ := norm_sub_le _ _
      _ = ‖h‖ + ‖w.u‖ := by rw [norm_gradVecNeg_eq_norm_Vh]
      _ ≤ 2 * ‖h‖ := by linarith
  have hσ_sq : ‖w.σ‖ ^ 2 ≤ 4 * ‖h‖ ^ 2 := by
    calc ‖w.σ‖ ^ 2 ≤ (2 * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hσ_norm 2
      _ = 4 * ‖h‖ ^ 2 := by ring
  obtain ⟨u', hdiv_u', hu'_norm⟩ := exists_divH_eq_and_gradNorm_le w.p
  have hp_var := hvar u'
  rw [hdiv_u', ← Ph.inner_eq, real_inner_self_eq_norm_sq] at hp_var
  have hp_le1 : ‖w.p‖ ^ 2 ≤ 2 * ‖h‖ * ‖u'‖ := by
    have hcs1 := abs_real_inner_le_norm h (gradVecNeg N (u'.x.val, u'.y.val))
    rw [norm_gradVecNeg_eq_norm_Vh] at hcs1
    have hcs2 := abs_real_inner_le_norm w.u u'
    have h1 : ⟪h, gradVecNeg N (u'.x.val, u'.y.val)⟫ ≤ ‖h‖ * ‖u'‖ := by
      linarith [le_abs_self ⟪h, gradVecNeg N (u'.x.val, u'.y.val)⟫]
    have h2 : -⟪w.u, u'⟫ ≤ ‖w.u‖ * ‖u'‖ := by linarith [neg_le_abs ⟪w.u, u'⟫]
    nlinarith [norm_nonneg u']
  have hp_le2 : ‖w.p‖ ^ 2 ≤ (8000000 * ‖h‖) * ‖w.p‖ := by
    have hu'b : ‖u'‖ ≤ 4000000 * ‖w.p‖ := by norm_num at hu'_norm; exact hu'_norm
    nlinarith [norm_nonneg h]
  have hp_le : ‖w.p‖ ≤ 8000000 * ‖h‖ := by
    by_cases hp0 : ‖w.p‖ = 0
    · rw [hp0]
      positivity
    · have hpos : 0 < ‖w.p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
      nlinarith
  have hp_sq : ‖w.p‖ ^ 2 ≤ 64000000000000 * ‖h‖ ^ 2 := by
    calc ‖w.p‖ ^ 2 ≤ (8000000 * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp_le 2
      _ = 64000000000000 * ‖h‖ ^ 2 := by ring
  rw [Uh.norm_sq_eq]
  linarith

/-- Claim 3 of `lem:adjoin-bound` (`paper.tex:899-937`): pressure-forcing stability bound
$\|v_h^g\|_{\mathcal{U}_h}^2 \le 2048000000000384000000000000 \|g\|_h^2$. -/
theorem stokesAdjoint_claim3_bound {N : ℕ} [NeZero N] {w : Uh N} {g : Ph N}
    (hw : stokesAdjointRiesz N w = ⟨0, 0, g⟩) :
    ‖w‖ ^ 2 ≤ 2048000000000384000000000000 * ‖g‖ ^ 2 := by
  obtain ⟨v₀, hdiv_v₀, hv₀_norm⟩ := exists_divH_eq_and_gradNorm_le (-g)
  rw [Ph.val_neg] at hdiv_v₀
  rw [norm_neg] at hv₀_norm
  have hv₀b : ‖v₀‖ ≤ 4000000 * ‖g‖ := by norm_num at hv₀_norm; exact hv₀_norm
  let w_tilde : Uh N := w - ⟨v₀, 0, 0⟩
  have hw_tilde : stokesAdjointRiesz N w_tilde =
      ⟨0, -gradVecNeg N (v₀.x.val, v₀.y.val), 0⟩ := by
    dsimp only [w_tilde]
    rw [map_sub, hw]
    ext1
    · ext1 <;> simp [stokesAdjointRiesz]
    · simp [stokesAdjointRiesz]
    · ext pt
      simp [stokesAdjointRiesz, hdiv_v₀]
  have htilde_sq := stokesAdjoint_claim2_bound hw_tilde
  rw [norm_neg, norm_gradVecNeg_eq_norm_Vh] at htilde_sq
  have hv₀_sq : ‖v₀‖ ^ 2 ≤ 16000000000000 * ‖g‖ ^ 2 := by
    calc ‖v₀‖ ^ 2 ≤ (4000000 * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv₀b 2
      _ = 16000000000000 * ‖g‖ ^ 2 := by ring
  have hshift_sq : ‖(⟨v₀, 0, 0⟩ : Uh N)‖ ^ 2 ≤ 64000000000000 * ‖g‖ ^ 2 := by
    rw [Uh.norm_sq_eq]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith [Vh.l2NormSq_le_four_norm_sq v₀]
  have hw_eq : w = w_tilde + ⟨v₀, 0, 0⟩ := (sub_add_cancel w ⟨v₀, 0, 0⟩).symm
  have htri : ‖w‖ ≤ ‖w_tilde‖ + ‖(⟨v₀, 0, 0⟩ : Uh N)‖ := by
    rw [hw_eq]
    exact norm_add_le _ _
  have hw_sq : ‖w‖ ^ 2 ≤ 2 * ‖w_tilde‖ ^ 2 + 2 * ‖(⟨v₀, 0, 0⟩ : Uh N)‖ ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg w_tilde, norm_nonneg (⟨v₀, 0, 0⟩ : Uh N),
      sq_nonneg (‖w_tilde‖ - ‖(⟨v₀, 0, 0⟩ : Uh N)‖)]
  linarith

/-- Mesh-uniform lower bound for the formal Stokes adjoint $A' : \mathcal{U}_h \to \mathcal{U}_h'$
(`lem:adjoin-bound`, `paper.tex:730-970`): there exists $\alpha > 0$ independent of $N$ such that
$\|A' v_h\|_{\mathcal{U}_h'} \ge \alpha \|v_h\|_{\mathcal{U}_h}$ for all
$v_h \in \mathcal{U}_h$. -/
theorem exists_stokesAdjoint_lower_bound :
    ∃ α > 0, ∀ (N : ℕ) [NeZero N] (v : Uh N), α * ‖v‖ ≤ ‖stokesAdjointOp N v‖ := by
  refine ⟨1 / 80000000000000, by norm_num, fun N _ v ↦ ?_⟩
  let fR := stokesAdjointRiesz N v
  let w₁ : Uh N := (stokesAdjointRiesz_equiv N).symm ⟨fR.u, 0, 0⟩
  let w₂ : Uh N := (stokesAdjointRiesz_equiv N).symm ⟨0, fR.σ, 0⟩
  let w₃ : Uh N := (stokesAdjointRiesz_equiv N).symm ⟨0, 0, fR.p⟩
  have hw₁ : stokesAdjointRiesz N w₁ = ⟨fR.u, 0, 0⟩ :=
    (stokesAdjointRiesz_equiv N).apply_symm_apply _
  have hw₂ : stokesAdjointRiesz N w₂ = ⟨0, fR.σ, 0⟩ :=
    (stokesAdjointRiesz_equiv N).apply_symm_apply _
  have hw₃ : stokesAdjointRiesz N w₃ = ⟨0, 0, fR.p⟩ :=
    (stokesAdjointRiesz_equiv N).apply_symm_apply _
  have hv_decomp : v = w₁ + w₂ + w₃ := by
    apply stokesAdjointRiesz_injective
    rw [map_add, map_add, hw₁, hw₂, hw₃]
    ext1 <;> simp [fR]
  have h1 := stokesAdjoint_claim1_bound hw₁
  have h2 := stokesAdjoint_claim2_bound hw₂
  have h3 := stokesAdjoint_claim3_bound hw₃
  have htri : ‖v‖ ≤ ‖w₁‖ + ‖w₂‖ + ‖w₃‖ := by
    calc ‖v‖ = ‖w₁ + w₂ + w₃‖ := by rw [hv_decomp]
      _ ≤ ‖w₁ + w₂‖ + ‖w₃‖ := norm_add_le _ _
      _ ≤ ‖w₁‖ + ‖w₂‖ + ‖w₃‖ := by linarith [norm_add_le w₁ w₂]
  have hv_sq : ‖v‖ ^ 2 ≤ 3 * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖w₃‖ ^ 2) := by
    nlinarith [norm_nonneg v, norm_nonneg w₁, norm_nonneg w₂, norm_nonneg w₃,
      sq_nonneg (‖w₁‖ - ‖w₂‖), sq_nonneg (‖w₁‖ - ‖w₃‖), sq_nonneg (‖w₂‖ - ‖w₃‖)]
  have hfR_sq : ‖fR‖ ^ 2 = Vh.l2NormSq fR.u + ‖fR.σ‖ ^ 2 + ‖fR.p‖ ^ 2 := Uh.norm_sq_eq fR
  have hv_bound_sq : ‖v‖ ^ 2 ≤ 6400000000000000000000000000 * ‖stokesAdjointOp N v‖ ^ 2 := by
    rw [norm_stokesAdjointOp_eq_norm_stokesAdjointRiesz]
    change ‖v‖ ^ 2 ≤ 6400000000000000000000000000 * ‖fR‖ ^ 2
    nlinarith [Vh.l2NormSq_nonneg fR.u, sq_nonneg ‖fR.σ‖, sq_nonneg ‖fR.p‖]
  have hnonneg_lhs : 0 ≤ (1 / 80000000000000 : ℝ) * ‖v‖ := by positivity
  have hnonneg_rhs : 0 ≤ ‖stokesAdjointOp N v‖ := norm_nonneg (stokesAdjointOp N v)
  rw [← sq_le_sq₀ hnonneg_lhs hnonneg_rhs]
  linarith

/-! ### 6. Discrete Stokes Inf-Sup Well-Posedness (`thm:stokes-well-posed`) and Counterexample -/

private lemma stokes_infSup_set_bddAbove {N : ℕ} [NeZero N] (u : Uh N) :
    BddAbove { r : ℝ | ∃ v : VhTest N, v ≠ 0 ∧ r = stokesBilinear N u v.val / ‖v‖ } := by
  refine ⟨‖stokesBilinearOp N u‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [div_le_iff₀ hv_pos]
  calc stokesBilinear N u v.val
      = stokesBilinearOp N u v := rfl
    _ ≤ |stokesBilinearOp N u v| := le_abs_self _
    _ ≤ ‖stokesBilinearOp N u‖ * ‖v‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (stokesBilinearOp N u) v

private lemma exists_nonzero_VhTest (N : ℕ) [NeZero N] : ∃ v : VhTest N, v ≠ 0 := by
  refine ⟨⟨⟨0, ⟨oneDh N, 0, 0, 0⟩, 0⟩⟩, ?_⟩
  intro h0
  have hval := congrArg (fun x : VhTest N ↦ x.val.σ.xx (0, 0)) h0
  simp at hval

/-- Repaired mesh-uniform Babuška–Nečas inf-sup well-posedness theorem for the first-order
discrete Stokes formulation (`thm:stokes-well-posed`, Eq. (33), `paper.tex:601-612`, `972-994`):
there exists $\gamma > 0$ independent of $N$ such that
$\sup_{v_h \in \mathcal{V}_h \setminus \{0\}} \frac{a(u_h, v_h)}{\|v_h\|_{\mathcal{V}_h}} \ge
\gamma \|u_h\|_{\mathcal{U}_h}$ for all $u_h \in \mathcal{U}_h$. -/
theorem exists_stokes_well_posed_infSup :
    ∃ γ > 0, ∀ (N : ℕ) [NeZero N] (u : Uh N),
      γ * ‖u‖ ≤ sSup { r : ℝ | ∃ v : VhTest N, v ≠ 0 ∧ r = stokesBilinear N u v.val / ‖v‖ } := by
  obtain ⟨α, hα, hα_bound⟩ := exists_stokesAdjoint_lower_bound
  refine ⟨α / Real.sqrt (1 + α ^ 2),
    div_pos hα (Real.sqrt_pos.mpr (by positivity)), fun N _ u ↦ ?_⟩
  let S : Set ℝ := { r : ℝ | ∃ v : VhTest N, v ≠ 0 ∧ r = stokesBilinear N u v.val / ‖v‖ }
  have hS_bdd : BddAbove S := stokes_infSup_set_bddAbove u
  by_cases hu : u = 0
  · subst hu
    obtain ⟨v₀, hv₀⟩ := exists_nonzero_VhTest N
    have h0mem : (0 : ℝ) ∈ S := ⟨v₀, hv₀, by simp⟩
    have hle := le_csSup hS_bdd h0mem
    simpa [S] using hle
  · let w₀ : Uh N := (stokesAdjointRiesz_equiv N).symm u
    have hw₀ : stokesAdjointRiesz N w₀ = u := (stokesAdjointRiesz_equiv N).apply_symm_apply u
    let v₀ : VhTest N := ⟨w₀⟩
    have hv₀_norm_sq : ‖v₀‖ ^ 2 = ‖w₀‖ ^ 2 + ‖u‖ ^ 2 := by
      rw [VhTest.norm_sq_eq, norm_stokesAdjointOp_eq_norm_stokesAdjointRiesz]
      change ‖w₀‖ ^ 2 + ‖stokesAdjointRiesz N w₀‖ ^ 2 = ‖w₀‖ ^ 2 + ‖u‖ ^ 2
      rw [hw₀]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      have h0 : ‖v₀‖ ^ 2 = 0 := by rw [hv0, norm_zero, sq, zero_mul]
      nlinarith [sq_nonneg ‖w₀‖]
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    have hα_w₀ : α ^ 2 * ‖w₀‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have h1 := hα_bound N w₀
      rw [norm_stokesAdjointOp_eq_norm_stokesAdjointRiesz] at h1
      change α * ‖w₀‖ ≤ ‖stokesAdjointRiesz N w₀‖ at h1
      rw [hw₀] at h1
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      linarith
    have hv₀_le_sq : ‖v₀‖ ^ 2 ≤ ((1 + α ^ 2) / α ^ 2) * ‖u‖ ^ 2 := by
      have hmul : α ^ 2 * ‖v₀‖ ^ 2 ≤ (1 + α ^ 2) * ‖u‖ ^ 2 := by
        calc α ^ 2 * ‖v₀‖ ^ 2 = α ^ 2 * ‖w₀‖ ^ 2 + α ^ 2 * ‖u‖ ^ 2 := by
              rw [hv₀_norm_sq]; ring
          _ ≤ ‖u‖ ^ 2 + α ^ 2 * ‖u‖ ^ 2 := by linarith
          _ = (1 + α ^ 2) * ‖u‖ ^ 2 := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hα)]
      exact hmul
    have hv₀_le : ‖v₀‖ ≤ (Real.sqrt (1 + α ^ 2) / α) * ‖u‖ := by
      rw [← sq_le_sq₀ hv₀_pos.le (by positivity), mul_pow, div_pow,
        Real.sq_sqrt (by positivity)]
      exact hv₀_le_sq
    have hnum : stokesBilinear N u v₀.val = ‖u‖ ^ 2 := by
      rw [← stokesAdjointOp_apply_apply, ← inner_stokesAdjointRiesz_eq]
      change ⟪stokesAdjointRiesz N w₀, u⟫ = ‖u‖ ^ 2
      rw [hw₀, real_inner_self_eq_norm_sq]
    have hmem : stokesBilinear N u v₀.val / ‖v₀‖ ∈ S := ⟨v₀, hv₀_ne, rfl⟩
    have hbound : (α / Real.sqrt (1 + α ^ 2)) * ‖u‖ ≤ stokesBilinear N u v₀.val / ‖v₀‖ := by
      rw [hnum, le_div_iff₀ hv₀_pos]
      have hsqrt_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
      calc (α / Real.sqrt (1 + α ^ 2)) * ‖u‖ * ‖v₀‖
          ≤ (α / Real.sqrt (1 + α ^ 2)) * ‖u‖ * ((Real.sqrt (1 + α ^ 2) / α) * ‖u‖) :=
            mul_le_mul_of_nonneg_left hv₀_le (by positivity)
        _ = ‖u‖ ^ 2 := by
            field_simp [hα.ne', hsqrt_pos.ne']
    exact hbound.trans (le_csSup hS_bdd hmem)

private def deltaDh2 (a b : Fin 3) : Dh 2 :=
  ⟨fun p ↦ if p = (a, b) then 1 else 0⟩

private lemma inner_deltaDh2_left (a b : Fin 3) (f : Dh 2) :
    ⟪deltaDh2 a b, f⟫ = (1 / 4 : ℝ) * f (a, b) := by
  have hh : (gridStep 2) ^ 2 = 1 / 4 := by
    rw [gridStep_def]
    norm_num
  have hsum : ∑ p : GridPoint 2, deltaDh2 a b p * f p = f (a, b) := by
    rw [Finset.sum_eq_single (a, b)]
    · simp [deltaDh2]
    · intro p _ hp
      simp [deltaDh2, hp]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [DiscreteL2Space.inner_eq_sum, hsum]
  exact congrArg (· * f (a, b)) hh

private lemma norm_sq_deltaDh2 (a b : Fin 3) : ‖deltaDh2 a b‖ ^ 2 = 1 / 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_deltaDh2_left]
  simp [deltaDh2]

private lemma deltaDh2_11_mem_D0h : deltaDh2 1 1 ∈ D0hSubmodule 2 := by
  intro p hp
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [isBoundaryPoint_iff] at hp
  dsimp only at hp
  simp only [deltaDh2, DiscreteL2Space.mk_apply, Prod.mk.injEq, Fin.ext_iff, Fin.val_one]
  split_ifs with h
  · omega
  · rfl

/-- Explicit $N = 2$ counterexample refuting the literal equality form of `thm:stokes-well-posed`
(`paper.tex:610`, Eq. (33), `arXiv:2604.15398v1`), where `=` was written in place of `\ge`. -/
theorem stokes_well_posed_equality_counterexample :
    ¬ ∃ γ > 0, ∀ (N : ℕ) [NeZero N] (u : Uh N),
      sSup { r : ℝ | ∃ v : VhTest N, v ≠ 0 ∧ r = stokesBilinear N u v.val / ‖v‖ } = γ * ‖u‖ := by
  rintro ⟨γ, hγ, h_eq⟩
  -- Trial element `u₁ = ⟨0, σ₀, 0⟩` with `σ₀.xx` supported at `(0, 0)` gives `γ ^ 2 ≤ 1 / 2`.
  let σ₀ : Sh 2 := ⟨deltaDh2 0 0, 0, 0, 0⟩
  let u₁ : Uh 2 := ⟨0, σ₀, 0⟩
  have hu₁_norm_sq : ‖u₁‖ ^ 2 = 1 / 4 := by
    rw [Uh.norm_sq_eq, Sh.norm_sq_eq]
    dsimp only [u₁, σ₀]
    simp only [vh_l2NormSq_eq, Vh.zero_x, Vh.zero_y, D0h.val_zero, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
    exact norm_sq_deltaDh2 0 0
  have hu₁_pos : 0 < ‖u₁‖ := by
    have hne : ‖u₁‖ ≠ 0 := by
      intro h0
      rw [h0] at hu₁_norm_sq
      norm_num at hu₁_norm_sq
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have h_upper_u₁ :
      sSup { r : ℝ | ∃ v : VhTest 2, v ≠ 0 ∧ r = stokesBilinear 2 u₁ v.val / ‖v‖ } ≤
        Real.sqrt (1 / 2) * ‖u₁‖ := by
    apply csSup_le
    · obtain ⟨v₀, hv₀⟩ := exists_nonzero_VhTest 2
      exact ⟨_, ⟨v₀, hv₀, rfl⟩⟩
    · rintro r ⟨v, hv, rfl⟩
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [div_le_iff₀ hv_pos]
      have hbil : stokesBilinear 2 u₁ v.val = (1 / 4 : ℝ) * v.val.σ.xx (0, 0) := by
        rw [stokesBilinear_apply]
        have h1 : ⟪-(divTensorPos 2 σ₀).1 + diffXPos 2 (0 : Ph 2).val, v.val.u.x.val⟫ = 0 := by
          rw [DiscreteL2Space.inner_eq_sum]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ ?_)
          rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          by_cases hp0 : i = 0 ∧ j = 0
          · rcases hp0 with ⟨rfl, rfl⟩
            have hux0 : v.val.u.x.val (0, 0) = 0 := v.val.u.x.mem (0, 0) (Or.inl rfl)
            simp [hux0]
          · have hdiff0 : (-(divTensorPos 2 σ₀).1 + diffXPos 2 (0 : Ph 2).val)
                (⟨i, hi⟩, ⟨j, hj⟩) = 0 := by
              rw [DiscreteL2Space.add_apply, DiscreteL2Space.neg_apply, Ph.val_zero, map_zero,
                DiscreteL2Space.zero_apply, add_zero, neg_eq_zero, divTensorPos_eq]
              dsimp only [σ₀]
              rw [DiscreteL2Space.add_apply, diffXPos_apply, diffYPos_apply]
              simp only [deltaDh2, DiscreteL2Space.mk_apply, DiscreteL2Space.zero_apply, sub_zero,
                zero_div]
              split_ifs <;> simp_all
            rw [hdiff0, zero_mul]
        have h2 : ⟪-(divTensorPos 2 σ₀).2 + diffYPos 2 (0 : Ph 2).val, v.val.u.y.val⟫ = 0 := by
          simp [divTensorPos_eq, σ₀]
        have h3 : ⟪divH 2 u₁.u, v.val.p.val⟫ = 0 := by
          simp [u₁]
        have h4 : ⟪σ₀ - gradVecNeg 2 (u₁.u.x.val, u₁.u.y.val), v.val.σ⟫ =
            (1 / 4 : ℝ) * v.val.σ.xx (0, 0) := by
          have hzero : ((0 : Dh 2), (0 : Dh 2)) = 0 := rfl
          simp only [u₁, Vh.zero_x, Vh.zero_y, D0h.val_zero, hzero, map_zero, sub_zero,
            Sh.inner_eq, σ₀, inner_zero_left, add_zero]
          exact inner_deltaDh2_left 0 0 v.val.σ.xx
        dsimp only [u₁] at h1 h2 ⊢
        linarith
      have hterm1 : (1 / 4 : ℝ) * (v.val.σ.xx (0, 0)) ^ 2 ≤ ‖v.val‖ ^ 2 := by
        rw [Uh.norm_sq_eq, Sh.norm_sq_eq]
        have hxx : (1 / 4 : ℝ) * (v.val.σ.xx (0, 0)) ^ 2 ≤ ‖v.val.σ.xx‖ ^ 2 := by
          have hh : (gridStep 2) ^ 2 = 1 / 4 := by rw [gridStep_def]; norm_num
          have hsum : (v.val.σ.xx (0, 0)) ^ 2 ≤
              ∑ p : GridPoint 2, v.val.σ.xx p * v.val.σ.xx p :=
            calc (v.val.σ.xx (0, 0)) ^ 2 = v.val.σ.xx (0, 0) * v.val.σ.xx (0, 0) := sq _
              _ ≤ ∑ p : GridPoint 2, v.val.σ.xx p * v.val.σ.xx p :=
                  Finset.single_le_sum (fun p _ ↦ mul_self_nonneg _) (Finset.mem_univ (0, 0))
          rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum]
          exact (congrArg (· * (v.val.σ.xx (0, 0)) ^ 2) hh.symm).trans_le
            (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
        linarith [Vh.l2NormSq_nonneg v.val.u, sq_nonneg ‖v.val.σ.xy‖,
          sq_nonneg ‖v.val.σ.yx‖, sq_nonneg ‖v.val.σ.yy‖, sq_nonneg ‖v.val.p‖]
      have hterm2 : (1 / 4 : ℝ) * (v.val.σ.xx (0, 0)) ^ 2 ≤
          ‖v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)‖ ^ 2 := by
        rw [Sh.norm_sq_eq]
        have hxx : (1 / 4 : ℝ) * (v.val.σ.xx (0, 0)) ^ 2 ≤
            ‖(v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xx‖ ^ 2 := by
          have hh : (gridStep 2) ^ 2 = 1 / 4 := by rw [gridStep_def]; norm_num
          have h00 : (v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xx (0, 0) =
              v.val.σ.xx (0, 0) := by
            simp [gradVecNeg_eq, diffXNeg_apply]
          have hsum : (v.val.σ.xx (0, 0)) ^ 2 ≤ ∑ p : GridPoint 2,
              (v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xx p *
                (v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xx p := by
            calc (v.val.σ.xx (0, 0)) ^ 2
                = (v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xx (0, 0) *
                    (v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xx (0, 0) := by
                  rw [h00, sq]
              _ ≤ ∑ p : GridPoint 2,
                    (v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xx p *
                      (v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xx p :=
                  Finset.single_le_sum (fun p _ ↦ mul_self_nonneg _) (Finset.mem_univ (0, 0))
          rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum]
          exact (congrArg (· * (v.val.σ.xx (0, 0)) ^ 2) hh.symm).trans_le
            (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
        linarith [sq_nonneg ‖(v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).xy‖,
          sq_nonneg ‖(v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).yx‖,
          sq_nonneg ‖(v.val.σ + gradVecNeg 2 (v.val.u.x.val, v.val.u.y.val)).yy‖]
      have hv_sq : (1 / 2 : ℝ) * (v.val.σ.xx (0, 0)) ^ 2 ≤ ‖v‖ ^ 2 := by
        have hv_self : ‖v‖ ^ 2 = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
        rw [hv_self, graphAdjointInner_eq_explicit]
        simp only [real_inner_self_eq_norm_sq, Vh.l2Inner_self_eq_l2NormSq]
        linarith [Vh.l2NormSq_nonneg (stokesAdjointRiesz 2 v.val).u,
          sq_nonneg ‖divH 2 v.val.u‖]
      have hsq : (stokesBilinear 2 u₁ v.val) ^ 2 ≤ (Real.sqrt (1 / 2) * ‖u₁‖ * ‖v‖) ^ 2 := by
        rw [hbil]
        have hsqrt : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
        calc ((1 / 4 : ℝ) * v.val.σ.xx (0, 0)) ^ 2
            = (1 / 16 : ℝ) * (v.val.σ.xx (0, 0)) ^ 2 := by ring
          _ ≤ (1 / 8 : ℝ) * ‖v‖ ^ 2 := by linarith [hv_sq]
          _ = (Real.sqrt (1 / 2) * ‖u₁‖ * ‖v‖) ^ 2 := by
              have hrhs : (Real.sqrt (1 / 2) * ‖u₁‖ * ‖v‖) ^ 2 =
                  Real.sqrt (1 / 2) ^ 2 * ‖u₁‖ ^ 2 * ‖v‖ ^ 2 := by ring
              rw [hrhs, hsqrt, hu₁_norm_sq]
              ring
      have hle_abs : |stokesBilinear 2 u₁ v.val| ≤ Real.sqrt (1 / 2) * ‖u₁‖ * ‖v‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
        exact hsq
      exact (le_abs_self _).trans hle_abs
  have hγ_le_sq : γ ^ 2 ≤ 1 / 2 := by
    rw [h_eq 2 u₁] at h_upper_u₁
    have hγ_le : γ ≤ Real.sqrt (1 / 2) :=
      (mul_le_mul_iff_left₀ hu₁_pos).mp h_upper_u₁
    calc γ ^ 2 ≤ (Real.sqrt (1 / 2)) ^ 2 := pow_le_pow_left₀ hγ.le hγ_le 2
      _ = 1 / 2 := Real.sq_sqrt (by norm_num)
  -- Trial element `u₂ = ⟨v₀, 0, 0⟩` with `v₀.x` supported at `(1, 1)` gives `2 / 3 ≤ γ ^ 2`.
  let ux₀ : D0h 2 := ⟨deltaDh2 1 1, deltaDh2_11_mem_D0h⟩
  let u₂ : Uh 2 := ⟨⟨ux₀, 0⟩, 0, 0⟩
  have hu₂_norm_sq : ‖u₂‖ ^ 2 = 1 / 4 := by
    rw [Uh.norm_sq_eq]
    simp only [u₂, vh_l2NormSq_eq, ux₀, D0h.val_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact norm_sq_deltaDh2 1 1
  let τ : Sh 2 := ⟨deltaDh2 1 1, 0, 0, 0⟩
  let w : VhTest 2 := ⟨⟨0, -τ, 0⟩⟩
  have hbil_w : stokesBilinear 2 u₂ w.val = 1 / 2 := by
    rw [stokesBilinear_apply]
    have h1 : ⟪-(divTensorPos 2 u₂.σ).1 + diffXPos 2 u₂.p.val, w.val.u.x.val⟫ = 0 := by
      simp [w]
    have h2 : ⟪-(divTensorPos 2 u₂.σ).2 + diffYPos 2 u₂.p.val, w.val.u.y.val⟫ = 0 := by
      simp [w]
    have h3 : ⟪divH 2 u₂.u, w.val.p.val⟫ = 0 := by
      simp [w]
    have h4 : ⟪u₂.σ - gradVecNeg 2 (u₂.u.x.val, u₂.u.y.val), w.val.σ⟫ = 1 / 2 := by
      simp only [u₂, w, D0h.val_zero, zero_sub, inner_neg_left, inner_neg_right,
        neg_neg, Sh.inner_eq, gradVecNeg_eq, τ, inner_zero_right, add_zero, ux₀]
      rw [real_inner_comm, inner_deltaDh2_left]
      have hd11 : diffXNeg 2 (deltaDh2 1 1) (1, 1) = 2 := by
        simp only [diffXNeg_apply, deltaDh2, DiscreteL2Space.mk_apply]
        have hh : gridStep 2 = 1 / 2 := by rw [gridStep_def]; norm_num
        rw [hh]
        norm_num
      rw [hd11]
      norm_num
    linarith
  have hw_norm_sq : ‖w‖ ^ 2 = 3 / 2 := by
    rw [← real_inner_self_eq_norm_sq, graphAdjointInner_eq_explicit]
    simp only [real_inner_self_eq_norm_sq, Vh.l2Inner_self_eq_l2NormSq]
    have hval_sq : ‖w.val‖ ^ 2 = 1 / 4 := by
      rw [Uh.norm_sq_eq, Sh.norm_sq_eq]
      simp only [w, vh_l2NormSq_eq, Vh.zero_x, Vh.zero_y, D0h.val_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
        Sh.neg_xx, Sh.neg_xy, Sh.neg_yx, Sh.neg_yy, norm_neg, τ]
      exact norm_sq_deltaDh2 1 1
    have hadj_u_sq : Vh.l2NormSq (stokesAdjointRiesz 2 w.val).u = 1 := by
      rw [vh_l2NormSq_eq]
      have hy0 : (stokesAdjointRiesz 2 w.val).u.y = 0 := by
        simp [stokesAdjointRiesz, w, divTensorPos_eq, τ]
      rw [hy0, D0h.val_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
        ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum]
      have hh : (gridStep 2) ^ 2 = 1 / 4 := by rw [gridStep_def]; norm_num
      have hnb : ¬isBoundaryPoint ((1 : Fin 3), (1 : Fin 3)) := by
        simp [isBoundaryPoint_iff]
      have hsum : ∑ p : GridPoint 2,
          (stokesAdjointRiesz 2 w.val).u.x.val p *
            (stokesAdjointRiesz 2 w.val).u.x.val p = 4 := by
        rw [Finset.sum_eq_single (1, 1)]
        · have hx11 : (stokesAdjointRiesz 2 w.val).u.x.val (1, 1) = 2 := by
            simp only [stokesAdjointRiesz, LinearMap.coe_mk, AddHom.coe_mk, w, Ph.val_zero,
              map_zero, sub_zero, projZeroBoundary_apply, hnb, ↓reduceIte, divTensorPos_eq,
              Sh.neg_xx, Sh.neg_xy, τ]
            rw [DiscreteL2Space.add_apply, diffXPos_apply, diffYPos_apply]
            simp only [deltaDh2, DiscreteL2Space.neg_apply, DiscreteL2Space.mk_apply,
              DiscreteL2Space.zero_apply]
            have hh2 : gridStep 2 = 1 / 2 := by rw [gridStep_def]; norm_num
            rw [hh2]
            norm_num
          rw [hx11]
          norm_num
        · intro p _ hp
          rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          have hp' : ¬(i = 1 ∧ j = 1) := by
            intro h
            apply hp
            ext <;> simp [h]
          have hx0 : (stokesAdjointRiesz 2 w.val).u.x.val (⟨i, hi⟩, ⟨j, hj⟩) = 0 := by
            simp only [stokesAdjointRiesz, LinearMap.coe_mk, AddHom.coe_mk, w, Ph.val_zero,
              map_zero, sub_zero, projZeroBoundary_apply, isBoundaryPoint_iff, divTensorPos_eq,
              Sh.neg_xx, Sh.neg_xy, τ]
            rw [DiscreteL2Space.add_apply, diffXPos_apply, diffYPos_apply]
            simp only [deltaDh2, DiscreteL2Space.neg_apply, DiscreteL2Space.mk_apply]
            split_ifs <;> simp_all
          rw [hx0, zero_mul]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      have hmul4 : (gridStep 2) ^ 2 * 4 = 1 := by
        rw [hh]
        norm_num
      rw [hsum, hmul4]
    have hdiv_sq : ‖divH 2 w.val.u‖ ^ 2 = 0 := by
      simp [w]
    have hσ_sq : ‖w.val.σ + gradVecNeg 2 (w.val.u.x.val, w.val.u.y.val)‖ ^ 2 = 1 / 4 := by
      have hzero : ((0 : Dh 2), (0 : Dh 2)) = 0 := rfl
      rw [Sh.norm_sq_eq]
      dsimp only [w]
      simp only [Vh.zero_x, Vh.zero_y, D0h.val_zero, hzero, map_zero, add_zero,
        Sh.neg_xx, Sh.neg_xy, Sh.neg_yx, Sh.neg_yy, norm_neg, τ, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0)]
      exact norm_sq_deltaDh2 1 1
    linarith
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, norm_zero] at hw_norm_sq
    norm_num at hw_norm_sq
  have hmem_w : stokesBilinear 2 u₂ w.val / ‖w‖ ∈
      { r : ℝ | ∃ v : VhTest 2, v ≠ 0 ∧ r = stokesBilinear 2 u₂ v.val / ‖v‖ } :=
    ⟨w, hw_ne, rfl⟩
  have h_lower_u₂ : stokesBilinear 2 u₂ w.val / ‖w‖ ≤ γ * ‖u₂‖ := by
    rw [← h_eq 2 u₂]
    exact le_csSup (stokes_infSup_set_bddAbove u₂) hmem_w
  have hge_sq : 2 / 3 ≤ γ ^ 2 := by
    have hpos_lhs : 0 ≤ stokesBilinear 2 u₂ w.val / ‖w‖ := by
      rw [hbil_w]
      positivity
    have hsq := pow_le_pow_left₀ hpos_lhs h_lower_u₂ 2
    rw [div_pow, hbil_w, hw_norm_sq, mul_pow, hu₂_norm_sq] at hsq
    linarith
  linarith

/-! ### 7. Non-Homogeneous Dirichlet Lifting Invariance of the Robust Loss -/

/-- Shifting a non-homogeneous Dirichlet datum $u_{\mathrm{bc}}$ preserves the robust
variational residual loss:
$\mathcal{L}_{A, f - A u_{\mathrm{bc}}}(u - u_{\mathrm{bc}}) = \mathcal{L}_{A, f}(u)$
(`paper.tex:1577-1588`). -/
theorem robustLoss_shift_dirichlet {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u u_bc : U) :
    robustLoss A (f - A u_bc) (u - u_bc) = robustLoss A f u := by
  simp only [robustLoss_eq, map_sub]
  congr 2
  abel

end Papers.arxiv_2604_15398
