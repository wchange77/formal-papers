module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipa Valdeira, Cláudia Soares, João
   Gomes, "Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from
   Ranges, Bearings and Velocity measurements", arXiv:2304.05988v2,
   https://arxiv.org/abs/2304.05988v2, DOI: https://doi.org/10.1016/j.sigpro.2024.109471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2304_05988.DynamicModel

import Mathlib.Algebra.Order.Star.Real

/-!
# Block-Matrix Reformulation and Positive Semidefinite Hessian for Dynamic Localization

Stacked block-vector coordinates `ZVec` and Kronecker/block matrix reformulation of the
horizon-based convex relaxation for dynamic range-bearing-velocity network localization,
formalizing Section 3.1 of Filipa Valdeira, Cláudia Soares, and João Gomes, *Parameter-free
Maximum Likelihood Localization of a Network of Moving Agents from Ranges, Bearings and Velocity
measurements* (`ML_DynRangeBearing.tex`,
`arXiv:2304.05988v2`).

## Main declarations

- **Block index types and stacked variable `ZVec`**: `Papers.arxiv_2304_05988.XIdx`,
  `Papers.arxiv_2304_05988.YIdx`,
  `Papers.arxiv_2304_05988.WIdx`, `Papers.arxiv_2304_05988.SIdx`,
  `Papers.arxiv_2304_05988.BlockIdx`,
  `Papers.arxiv_2304_05988.blockIdxEquivSum`, `Papers.arxiv_2304_05988.instFintypeBlockIdx`,
  `Papers.arxiv_2304_05988.ZIdx`, `Papers.arxiv_2304_05988.ZVec`,
  `Papers.arxiv_2304_05988.mkZ`, `Papers.arxiv_2304_05988.zX`,
  `Papers.arxiv_2304_05988.zY`, `Papers.arxiv_2304_05988.zW`, `Papers.arxiv_2304_05988.zS`,
  `Papers.arxiv_2304_05988.zVec_ext_blocks`, `Papers.arxiv_2304_05988.inner_mkZ`,
  `Papers.arxiv_2304_05988.norm_mkZ_sq`,
  `Papers.arxiv_2304_05988.continuous_zX`, `Papers.arxiv_2304_05988.continuous_zY`,
  `Papers.arxiv_2304_05988.continuous_zW`,
  `Papers.arxiv_2304_05988.continuous_zS`.
- **Incidence, selector, Kronecker, weight, and block Gram matrices**:
  `Papers.arxiv_2304_05988.nodeEdgeMat`, `Papers.arxiv_2304_05988.velStepMat`,
  `Papers.arxiv_2304_05988.anchorSelMat`,
  `Papers.arxiv_2304_05988.matA`, `Papers.arxiv_2304_05988.matE`,
  `Papers.arxiv_2304_05988.matN`, `Papers.arxiv_2304_05988.sigN`,
  `Papers.arxiv_2304_05988.sigA`, `Papers.arxiv_2304_05988.sigV`,
  `Papers.arxiv_2304_05988.rawB1`, `Papers.arxiv_2304_05988.rawB2`,
  `Papers.arxiv_2304_05988.rawB3`, `Papers.arxiv_2304_05988.blkB1`,
  `Papers.arxiv_2304_05988.blkB2`,
  `Papers.arxiv_2304_05988.blkB3`, `Papers.arxiv_2304_05988.rawB1_mul_transpose`,
  `Papers.arxiv_2304_05988.rawB2_mul_transpose`, `Papers.arxiv_2304_05988.rawB3_mul_transpose`,
  `Papers.arxiv_2304_05988.matM1`, `Papers.arxiv_2304_05988.matM2`,
  `Papers.arxiv_2304_05988.matM3`, `Papers.arxiv_2304_05988.matM`,
  `Papers.arxiv_2304_05988.matM_posSemidef`, `Papers.arxiv_2304_05988.matM_isHermitian`,
  `Papers.arxiv_2304_05988.matM_isSymm`,
  `Papers.arxiv_2304_05988.dotProduct_matM_mulVec_nonneg`.

## Source correspondence

From `ML_DynRangeBearing.tex`:
- Section 3.1 (`\label{sec:Formulation_final}`, Eqs. (10)–(12), (14)–(15), lines 251–310; Eq. (13)
  `\label{eq:ang_node}` is in `CompositeObjective.lean`): `BlockIdx`, `ZVec`, `mkZ`,
  `nodeEdgeMat`, `velStepMat`, `anchorSelMat`, `matA`, `matE`, `matN`, `sigN`, `sigA`, `sigV`,
  `blkB1`, `blkB2`, `blkB3`, `matM1`, `matM2`, `matM3`, `matM`, `matM_posSemidef`.

## Formalization notes

- In Section 3.1 (line 260, `A = I_{T_0} \otimes (C \otimes I_p)`), the time-window identity
  matrix has dimension `T` (`Fin T`, matching the `T` time instants `t - T_0 \le \tau \le t`)
  rather than `T_0`; `matA` and `matE` use `Matrix (Fin T) (Fin T) ℝ`.
-/

@[expose] public section

open scoped InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2304_05988

/-! ### Block index types and stacked variable `ZVec` -/

section BlockIndices

/-- Time-node block index `(τ, i)` for agent positions `x_i(τ)`. -/
abbrev XIdx (V : Type*) (T : ℕ) := Fin T × V
/-- Time-arc block index `(τ, e)` for node-node direction proxies `y_{ij}(τ)`. -/
abbrev YIdx {V : Type*} (D : Digraph V) (T : ℕ) := Fin T × Arc D
/-- Time-anchor-pair block index `(τ, (i, k))` for node-anchor direction proxies `w_{ik}(τ)`. -/
abbrev WIdx {V K : Type*} (anchorRange : V → Finset K) (T : ℕ) := Fin T × AnchorPair anchorRange
/-- Inter-step node block index `(k, i)` for velocity displacement proxies `s_i(k)`. -/
abbrev SIdx (V : Type*) (T : ℕ) := Fin (T - 1) × V

/-- Four-block index sum for `z = (x, y, w, s)` without scalar coordinate `Fin p`. -/
inductive BlockIdx (V : Type*) {K : Type*} (anchorRange : V → Finset K) (D : Digraph V) (T : ℕ)
  /-- Agent position block index `(τ, i)`. -/
  | x (idx : XIdx V T)
  /-- Node-node range proxy block index `(τ, e)`. -/
  | y (idx : YIdx D T)
  /-- Node-anchor range proxy block index `(τ, ik)`. -/
  | w (idx : WIdx anchorRange T)
  /-- Inter-step velocity proxy block index `(k, i)`. -/
  | s (idx : SIdx V T)
  deriving DecidableEq

/-- Canonical equivalence between `BlockIdx` and `XIdx ⊕ YIdx ⊕ WIdx ⊕ SIdx`. -/
def blockIdxEquivSum (V : Type*) {K : Type*} (anchorRange : V → Finset K) (D : Digraph V)
    (T : ℕ) :
    BlockIdx V anchorRange D T ≃ XIdx V T ⊕ YIdx D T ⊕ WIdx anchorRange T ⊕ SIdx V T where
  toFun
    | .x idx => Sum.inl idx
    | .y idx => Sum.inr (Sum.inl idx)
    | .w idx => Sum.inr (Sum.inr (Sum.inl idx))
    | .s idx => Sum.inr (Sum.inr (Sum.inr idx))
  invFun
    | Sum.inl idx => .x idx
    | Sum.inr (Sum.inl idx) => .y idx
    | Sum.inr (Sum.inr (Sum.inl idx)) => .w idx
    | Sum.inr (Sum.inr (Sum.inr idx)) => .s idx
  left_inv b := by cases b <;> rfl
  right_inv q := by rcases q with _ | _ | _ | _ <;> rfl

section BlockIdxSimp
variable {V K : Type*} {anchorRange : V → Finset K} {D : Digraph V} {T : ℕ}
@[simp] theorem blockIdxEquivSum_x (idx : XIdx V T) :
    blockIdxEquivSum V anchorRange D T (.x idx) = Sum.inl idx := rfl
@[simp] theorem blockIdxEquivSum_y (idx : YIdx D T) :
    blockIdxEquivSum V anchorRange D T (.y idx) = Sum.inr (Sum.inl idx) := rfl
@[simp] theorem blockIdxEquivSum_w (idx : WIdx anchorRange T) :
    blockIdxEquivSum V anchorRange D T (.w idx) = Sum.inr (Sum.inr (Sum.inl idx)) := rfl
@[simp] theorem blockIdxEquivSum_s (idx : SIdx V T) :
    blockIdxEquivSum V anchorRange D T (.s idx) = Sum.inr (Sum.inr (Sum.inr idx)) := rfl
@[simp] theorem blockIdxEquivSum_symm_inl (idx : XIdx V T) :
    (blockIdxEquivSum V anchorRange D T).symm (Sum.inl idx) = .x idx := rfl
@[simp] theorem blockIdxEquivSum_symm_inr_inl (idx : YIdx D T) :
    (blockIdxEquivSum V anchorRange D T).symm (Sum.inr (Sum.inl idx)) = .y idx := rfl
@[simp] theorem blockIdxEquivSum_symm_inr_inr_inl (idx : WIdx anchorRange T) :
    (blockIdxEquivSum V anchorRange D T).symm (Sum.inr (Sum.inr (Sum.inl idx))) = .w idx := rfl
@[simp] theorem blockIdxEquivSum_symm_inr_inr_inr (idx : SIdx V T) :
    (blockIdxEquivSum V anchorRange D T).symm (Sum.inr (Sum.inr (Sum.inr idx))) = .s idx := rfl
end BlockIdxSimp

/-- Finite-type instance on `BlockIdx` induced by `blockIdxEquivSum`. -/
instance instFintypeBlockIdx {V K : Type*} [Fintype V] (anchorRange : V → Finset K)
    (D : Digraph V) [Fintype (Arc D)] (T : ℕ) : Fintype (BlockIdx V anchorRange D T) :=
  Fintype.ofEquiv _ (blockIdxEquivSum V anchorRange D T).symm

/-- Scalar-coordinate index `(b, c)` of the stacked optimization vector `z`. -/
abbrev ZIdx (V : Type*) {K : Type*} (anchorRange : V → Finset K) (D : Digraph V) (p T : ℕ) :=
  BlockIdx V anchorRange D T × Fin p
/-- Euclidean space of stacked block variables `z = (x, y, w, s)`. -/
abbrev ZVec (V : Type*) {K : Type*} (anchorRange : V → Finset K) (D : Digraph V) (p T : ℕ) :=
  EuclideanSpace ℝ (ZIdx V anchorRange D p T)

/-- Decomposition of a finite sum over `BlockIdx` into its four constituent blocks. -/
theorem sum_blockIdx {V K M : Type*} [AddCommMonoid M] [Fintype V]
    (anchorRange : V → Finset K) (D : Digraph V) [Fintype (Arc D)] (T : ℕ)
    (f : BlockIdx V anchorRange D T → M) :
    ∑ b : BlockIdx V anchorRange D T, f b =
      (∑ idx : XIdx V T, f (.x idx)) + (∑ idx : YIdx D T, f (.y idx)) +
        (∑ idx : WIdx anchorRange T, f (.w idx)) + (∑ idx : SIdx V T, f (.s idx)) := by
  rw [← (blockIdxEquivSum V anchorRange D T).symm.sum_comp]
  simp only [Fintype.sum_sum_type, blockIdxEquivSum_symm_inl, blockIdxEquivSum_symm_inr_inl,
    blockIdxEquivSum_symm_inr_inr_inl, blockIdxEquivSum_symm_inr_inr_inr, add_assoc]

/-- Decomposition of a finite sum over `ZIdx` into four triple sums over `(time, item, coord)`. -/
theorem sum_zIdx {V K M : Type*} [AddCommMonoid M] [Fintype V]
    (anchorRange : V → Finset K) (D : Digraph V) [Fintype (Arc D)] (p T : ℕ)
    (f : ZIdx V anchorRange D p T → M) :
    ∑ r : ZIdx V anchorRange D p T, f r =
      (∑ τ : Fin T, ∑ i : V, ∑ c : Fin p, f (.x (τ, i), c)) +
        (∑ τ : Fin T, ∑ e : Arc D, ∑ c : Fin p, f (.y (τ, e), c)) +
        (∑ τ : Fin T, ∑ ik : AnchorPair anchorRange, ∑ c : Fin p, f (.w (τ, ik), c)) +
        (∑ k : Fin (T - 1), ∑ i : V, ∑ c : Fin p, f (.s (k, i), c)) := by
  rw [Fintype.sum_prod_type, sum_blockIdx]; simp only [Fintype.sum_prod_type]

end BlockIndices

section ZVecBlocks

variable {V K : Type*} {anchorRange : V → Finset K} {D : Digraph V} {p T : ℕ}

/-- Assemble the stacked vector `z = (x, y, w, s)` in `ZVec V anchorRange D p T`. -/
def mkZ (D : Digraph V) (x : Fin T → V → EuclideanSpace ℝ (Fin p))
    (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) : ZVec V anchorRange D p T :=
  WithLp.toLp 2 fun r ↦ match r.1 with
    | .x (τ, i) => (x τ i).ofLp r.2
    | .y (τ, e) => (y τ e).ofLp r.2
    | .w (τ, ik) => (w τ ik).ofLp r.2
    | .s (k, i) => (s k i).ofLp r.2

/-- Extract the agent position block `x` from `z`. -/
def zX (z : ZVec V anchorRange D p T) (τ : Fin T) (i : V) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun c ↦ z.ofLp (.x (τ, i), c)
/-- Extract the node-node proxy block `y` from `z`. -/
def zY (z : ZVec V anchorRange D p T) (τ : Fin T) (e : Arc D) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun c ↦ z.ofLp (.y (τ, e), c)
/-- Extract the node-anchor proxy block `w` from `z`. -/
def zW (z : ZVec V anchorRange D p T) (τ : Fin T) (ik : AnchorPair anchorRange) :
    EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun c ↦ z.ofLp (.w (τ, ik), c)
/-- Extract the velocity displacement proxy block `s` from `z`. -/
def zS (z : ZVec V anchorRange D p T) (k : Fin (T - 1)) (i : V) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun c ↦ z.ofLp (.s (k, i), c)

section ZVecAPI
variable (x x₁ x₂ : Fin T → V → EuclideanSpace ℝ (Fin p))
  (y y₁ y₂ : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
  (w w₁ w₂ : Fin T → AnchorPair anchorRange → EuclideanSpace ℝ (Fin p))
  (s s₁ s₂ : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) (z z₁ z₂ : ZVec V anchorRange D p T)

/-- Definitional formula for `mkZ`. -/
theorem mkZ_def : mkZ D x y w s = WithLp.toLp 2 fun r ↦ match r.1 with
    | .x (τ, i) => (x τ i).ofLp r.2
    | .y (τ, e) => (y τ e).ofLp r.2
    | .w (τ, ik) => (w τ ik).ofLp r.2
    | .s (k, i) => (s k i).ofLp r.2 := by ext ⟨b, c⟩; cases b <;> rfl
/-- Definitional formula for `zX`. -/
theorem zX_def (τ : Fin T) (i : V) : zX z τ i = WithLp.toLp 2 fun c ↦ z.ofLp (.x (τ, i), c) := rfl
/-- Definitional formula for `zY`. -/
theorem zY_def (τ : Fin T) (e : Arc D) :
    zY z τ e = WithLp.toLp 2 fun c ↦ z.ofLp (.y (τ, e), c) := rfl
/-- Definitional formula for `zW`. -/
theorem zW_def (τ : Fin T) (ik : AnchorPair anchorRange) :
    zW z τ ik = WithLp.toLp 2 fun c ↦ z.ofLp (.w (τ, ik), c) := rfl
/-- Definitional formula for `zS`. -/
theorem zS_def (k : Fin (T - 1)) (i : V) :
    zS z k i = WithLp.toLp 2 fun c ↦ z.ofLp (.s (k, i), c) := rfl

@[simp] theorem mkZ_ofLp_x (τ : Fin T) (i : V) (c : Fin p) :
    (mkZ D x y w s).ofLp (.x (τ, i), c) = (x τ i).ofLp c := rfl
@[simp] theorem mkZ_ofLp_y (τ : Fin T) (e : Arc D) (c : Fin p) :
    (mkZ D x y w s).ofLp (.y (τ, e), c) = (y τ e).ofLp c := rfl
@[simp] theorem mkZ_ofLp_w (τ : Fin T) (ik : AnchorPair anchorRange) (c : Fin p) :
    (mkZ D x y w s).ofLp (.w (τ, ik), c) = (w τ ik).ofLp c := rfl
@[simp] theorem mkZ_ofLp_s (k : Fin (T - 1)) (i : V) (c : Fin p) :
    (mkZ D x y w s).ofLp (.s (k, i), c) = (s k i).ofLp c := rfl
@[simp] theorem zX_ofLp (τ : Fin T) (i : V) (c : Fin p) :
    (zX z τ i).ofLp c = z.ofLp (.x (τ, i), c) := rfl
@[simp] theorem zY_ofLp (τ : Fin T) (e : Arc D) (c : Fin p) :
    (zY z τ e).ofLp c = z.ofLp (.y (τ, e), c) := rfl
@[simp] theorem zW_ofLp (τ : Fin T) (ik : AnchorPair anchorRange) (c : Fin p) :
    (zW z τ ik).ofLp c = z.ofLp (.w (τ, ik), c) := rfl
@[simp] theorem zS_ofLp (k : Fin (T - 1)) (i : V) (c : Fin p) :
    (zS z k i).ofLp c = z.ofLp (.s (k, i), c) := rfl
@[simp] theorem zX_mkZ : zX (mkZ D x y w s) = x := by ext τ i c; rfl
@[simp] theorem zY_mkZ : zY (mkZ D x y w s) = y := by ext τ e c; rfl
@[simp] theorem zW_mkZ : zW (mkZ D x y w s) = w := by ext τ ik c; rfl
@[simp] theorem zS_mkZ : zS (mkZ D x y w s) = s := by ext k i c; rfl
@[simp] theorem mkZ_zX_zY_zW_zS : mkZ D (zX z) (zY z) (zW z) (zS z) = z := by
  ext ⟨b, c⟩; cases b <;> rfl
@[simp] theorem mkZ_zero :
    mkZ (anchorRange := anchorRange) D (0 : Fin T → V → EuclideanSpace ℝ (Fin p)) 0 0 0 = 0 := by
  ext ⟨b, c⟩; cases b <;> rfl

/-- Addition formula for `mkZ`. -/
theorem mkZ_add : mkZ D (x₁ + x₂) (y₁ + y₂) (w₁ + w₂) (s₁ + s₂) =
    mkZ D x₁ y₁ w₁ s₁ + mkZ D x₂ y₂ w₂ s₂ := by ext ⟨b, c⟩; cases b <;> rfl
/-- Subtraction formula for `mkZ`. -/
theorem mkZ_sub : mkZ D (x₁ - x₂) (y₁ - y₂) (w₁ - w₂) (s₁ - s₂) =
    mkZ D x₁ y₁ w₁ s₁ - mkZ D x₂ y₂ w₂ s₂ := by ext ⟨b, c⟩; cases b <;> rfl
/-- Negation formula for `mkZ`. -/
theorem mkZ_neg : mkZ D (-x) (-y) (-w) (-s) = -mkZ D x y w s := by ext ⟨b, c⟩; cases b <;> rfl
/-- Scalar multiplication formula for `mkZ`. -/
theorem mkZ_smul (a : ℝ) : mkZ D (a • x) (a • y) (a • w) (a • s) = a • mkZ D x y w s := by
  ext ⟨b, c⟩; cases b <;> rfl

@[simp] theorem zX_zero : zX (0 : ZVec V anchorRange D p T) = 0 := by ext τ i c; rfl
@[simp] theorem zY_zero : zY (0 : ZVec V anchorRange D p T) = 0 := by ext τ e c; rfl
@[simp] theorem zW_zero : zW (0 : ZVec V anchorRange D p T) = 0 := by ext τ ik c; rfl
@[simp] theorem zS_zero : zS (0 : ZVec V anchorRange D p T) = 0 := by ext k i c; rfl
@[simp] theorem zX_add : zX (z₁ + z₂) = zX z₁ + zX z₂ := by ext τ i c; rfl
@[simp] theorem zY_add : zY (z₁ + z₂) = zY z₁ + zY z₂ := by ext τ e c; rfl
@[simp] theorem zW_add : zW (z₁ + z₂) = zW z₁ + zW z₂ := by ext τ ik c; rfl
@[simp] theorem zS_add : zS (z₁ + z₂) = zS z₁ + zS z₂ := by ext k i c; rfl
@[simp] theorem zX_sub : zX (z₁ - z₂) = zX z₁ - zX z₂ := by ext τ i c; rfl
@[simp] theorem zY_sub : zY (z₁ - z₂) = zY z₁ - zY z₂ := by ext τ e c; rfl
@[simp] theorem zW_sub : zW (z₁ - z₂) = zW z₁ - zW z₂ := by ext τ ik c; rfl
@[simp] theorem zS_sub : zS (z₁ - z₂) = zS z₁ - zS z₂ := by ext k i c; rfl
@[simp] theorem zX_neg : zX (-z) = -zX z := by ext τ i c; rfl
@[simp] theorem zY_neg : zY (-z) = -zY z := by ext τ e c; rfl
@[simp] theorem zW_neg : zW (-z) = -zW z := by ext τ ik c; rfl
@[simp] theorem zS_neg : zS (-z) = -zS z := by ext k i c; rfl
@[simp] theorem zX_smul (a : ℝ) : zX (a • z) = a • zX z := by ext τ i c; rfl
@[simp] theorem zY_smul (a : ℝ) : zY (a • z) = a • zY z := by ext τ e c; rfl
@[simp] theorem zW_smul (a : ℝ) : zW (a • z) = a • zW z := by ext τ ik c; rfl
@[simp] theorem zS_smul (a : ℝ) : zS (a • z) = a • zS z := by ext k i c; rfl
end ZVecAPI

/-- Blockwise extensionality for `ZVec`. -/
theorem zVec_ext_blocks {z₁ z₂ : ZVec V anchorRange D p T}
    (hx : zX z₁ = zX z₂) (hy : zY z₁ = zY z₂) (hw : zW z₁ = zW z₂) (hs : zS z₁ = zS z₂) :
    z₁ = z₂ := by rw [← mkZ_zX_zY_zW_zS z₁, ← mkZ_zX_zY_zW_zS z₂, hx, hy, hw, hs]

/-- Continuity of the agent-position block extraction `z ↦ zX z τ i`. -/
@[continuity, fun_prop]
theorem continuous_zX (τ : Fin T) (i : V) :
    Continuous (fun z : ZVec V anchorRange D p T ↦ zX z τ i) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun c ↦ ?_)
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 (fun _ : ZIdx V anchorRange D p T ↦ ℝ))

/-- Continuity of the node-node range proxy block extraction `z ↦ zY z τ e`. -/
@[continuity, fun_prop]
theorem continuous_zY (τ : Fin T) (e : Arc D) :
    Continuous (fun z : ZVec V anchorRange D p T ↦ zY z τ e) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun c ↦ ?_)
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 (fun _ : ZIdx V anchorRange D p T ↦ ℝ))

/-- Continuity of the node-anchor range proxy block extraction `z ↦ zW z τ ik`. -/
@[continuity, fun_prop]
theorem continuous_zW (τ : Fin T) (ik : AnchorPair anchorRange) :
    Continuous (fun z : ZVec V anchorRange D p T ↦ zW z τ ik) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun c ↦ ?_)
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 (fun _ : ZIdx V anchorRange D p T ↦ ℝ))

/-- Continuity of the velocity proxy block extraction `z ↦ zS z k i`. -/
@[continuity, fun_prop]
theorem continuous_zS (k : Fin (T - 1)) (i : V) :
    Continuous (fun z : ZVec V anchorRange D p T ↦ zS z k i) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun c ↦ ?_)
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 (fun _ : ZIdx V anchorRange D p T ↦ ℝ))

/-- Block decomposition of the Euclidean inner product on `ZVec`. -/
theorem inner_zVec [Fintype V] [Fintype (Arc D)] (z₁ z₂ : ZVec V anchorRange D p T) :
    ⟪z₁, z₂⟫_ℝ = (∑ τ : Fin T, ∑ i : V, ⟪zX z₁ τ i, zX z₂ τ i⟫_ℝ) +
        (∑ τ : Fin T, ∑ e : Arc D, ⟪zY z₁ τ e, zY z₂ τ e⟫_ℝ) +
        (∑ τ : Fin T, ∑ ik : AnchorPair anchorRange, ⟪zW z₁ τ ik, zW z₂ τ ik⟫_ℝ) +
        (∑ k : Fin (T - 1), ∑ i : V, ⟪zS z₁ k i, zS z₂ k i⟫_ℝ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    zX_ofLp, zY_ofLp, zW_ofLp, zS_ofLp]
  exact sum_zIdx anchorRange D p T _

/-- Block decomposition of the Euclidean inner product of two assembled `mkZ` vectors. -/
theorem inner_mkZ [Fintype V] [Fintype (Arc D)]
    (x₁ x₂ : Fin T → V → EuclideanSpace ℝ (Fin p))
    (y₁ y₂ : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w₁ w₂ : Fin T → AnchorPair anchorRange → EuclideanSpace ℝ (Fin p))
    (s₁ s₂ : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    ⟪mkZ D x₁ y₁ w₁ s₁, mkZ D x₂ y₂ w₂ s₂⟫_ℝ = (∑ τ : Fin T, ∑ i : V, ⟪x₁ τ i, x₂ τ i⟫_ℝ) +
        (∑ τ : Fin T, ∑ e : Arc D, ⟪y₁ τ e, y₂ τ e⟫_ℝ) +
        (∑ τ : Fin T, ∑ ik : AnchorPair anchorRange, ⟪w₁ τ ik, w₂ τ ik⟫_ℝ) +
        (∑ k : Fin (T - 1), ∑ i : V, ⟪s₁ k i, s₂ k i⟫_ℝ) := by
  simpa using inner_zVec (mkZ D x₁ y₁ w₁ s₁) (mkZ D x₂ y₂ w₂ s₂)

/-- Block decomposition of the squared Euclidean norm on `ZVec`. -/
theorem norm_zVec_sq [Fintype V] [Fintype (Arc D)] (z : ZVec V anchorRange D p T) :
    ‖z‖ ^ 2 = (∑ τ : Fin T, ∑ i : V, ‖zX z τ i‖ ^ 2) + (∑ τ : Fin T, ∑ e : Arc D, ‖zY z τ e‖ ^ 2) +
        (∑ τ : Fin T, ∑ ik : AnchorPair anchorRange, ‖zW z τ ik‖ ^ 2) +
        (∑ k : Fin (T - 1), ∑ i : V, ‖zS z k i‖ ^ 2) := by
  simp_rw [← real_inner_self_eq_norm_sq]; exact inner_zVec z z

/-- Block decomposition of the squared Euclidean norm of `mkZ D x y w s`. -/
theorem norm_mkZ_sq [Fintype V] [Fintype (Arc D)]
    (x : Fin T → V → EuclideanSpace ℝ (Fin p)) (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    ‖mkZ D x y w s‖ ^ 2 =
      (∑ τ : Fin T, ∑ i : V, ‖x τ i‖ ^ 2) + (∑ τ : Fin T, ∑ e : Arc D, ‖y τ e‖ ^ 2) +
        (∑ τ : Fin T, ∑ ik : AnchorPair anchorRange, ‖w τ ik‖ ^ 2) +
        (∑ k : Fin (T - 1), ∑ i : V, ‖s k i‖ ^ 2) := by
  simpa using norm_zVec_sq (mkZ D x y w s)

end ZVecBlocks

/-! ### Incidence, selector, Kronecker, weight, and block Gram matrices -/

section MatrixHelpers

private lemma sum_ite_sub_ite {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    (f : α → ℝ) :
    (∑ x : α, (if x = a then 1 else if x = b then -1 else (0 : ℝ)) * f x) = f a - f b := by
  have hsplit : ∀ x : α, (if x = a then 1 else if x = b then -1 else (0 : ℝ)) * f x =
      (if x = a then f x else 0) - (if x = b then f x else 0) := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]
  simp [hsplit, Finset.sum_sub_distrib]

private lemma sum_prod_ite_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (a₀ : α) (c₀ : γ) (k : β → ℝ) (u : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, (if a₀ = a ∧ c₀ = c then k b else 0) * u a b c) =
      ∑ b : β, k b * u a₀ b c₀ := by
  rw [Finset.sum_eq_single a₀]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single c₀]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro hc; exact False.elim (hc (Finset.mem_univ c₀))
  · intro a _ ha; simp [Ne.symm ha]
  · intro ha; exact False.elim (ha (Finset.mem_univ a₀))

private lemma sum_prod_ite_neg_one_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (r₁ r₂ : α × β) :
    (∑ a : α, ∑ b : β,
      (if r₁ = (a, b) then (-1 : ℝ) else 0) * (if r₂ = (a, b) then -1 else 0)) =
      if r₁ = r₂ then 1 else 0 := by
  rcases r₁ with ⟨a₁, b₁⟩; rcases r₂ with ⟨a₂, b₂⟩
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single b₁]
    · by_cases ha : a₂ = a₁ <;> by_cases hb : b₂ = b₁ <;> simp [ha, hb, eq_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b₁))
  · intro a _ ha; simp [Ne.symm ha]
  · intro ha; exact False.elim (ha (Finset.mem_univ a₁))

private lemma sum_prod_ite_neg_one_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, (if (a₀, b₀) = (a, b) then (-1 : ℝ) else 0) * f a b) = -f a₀ b₀ := by
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b₀))
  · intro a _ ha; simp [Ne.symm ha]
  · intro ha; exact False.elim (ha (Finset.mem_univ a₀))

end MatrixHelpers

section IncidenceAndKronecker

variable {V K : Type*}

/-- Arc-node incidence matrix `C` of `D`, mapping `f` to `f e.1.1 - f e.1.2` along each arc. -/
noncomputable def nodeEdgeMat (D : Digraph V) : Matrix (Arc D) V ℝ :=
  Matrix.of fun e v ↦ by
    classical
    exact if e.1.1 = e.1.2 then 0 else if v = e.1.1 then 1 else if v = e.1.2 then -1 else 0

/-- Definitional entry formula for `nodeEdgeMat`. -/
theorem nodeEdgeMat_def [DecidableEq V] (D : Digraph V) :
    nodeEdgeMat D = Matrix.of fun e v ↦
      if e.1.1 = e.1.2 then 0 else if v = e.1.1 then 1 else if v = e.1.2 then -1 else 0 := by
  ext e v; dsimp [nodeEdgeMat]
  by_cases hl : e.1.1 = e.1.2 <;> by_cases h1 : v = e.1.1 <;> by_cases h2 : v = e.1.2 <;>
    simp [hl, h1, h2]

theorem nodeEdgeMat_apply [DecidableEq V] (D : Digraph V) (e : Arc D) (v : V) :
    nodeEdgeMat D e v =
      if e.1.1 = e.1.2 then 0 else if v = e.1.1 then 1 else if v = e.1.2 then -1 else 0 := by
  rw [nodeEdgeMat_def, Matrix.of_apply]

/-- On an orientation of a simple graph, `nodeEdgeMat D e v` simplifies without the loop guard. -/
theorem nodeEdgeMat_apply_of_isOrientationOf [DecidableEq V] {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) (e : Arc D) (v : V) :
    nodeEdgeMat D e v = if v = e.1.1 then 1 else if v = e.1.2 then -1 else 0 := by
  rw [nodeEdgeMat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (e.ne_of_isOrientationOf hD)]

@[simp] theorem nodeEdgeMat_mulVec_apply [Fintype V] (D : Digraph V) (f : V → ℝ) (e : Arc D) :
    (nodeEdgeMat D *ᵥ f) e = f e.1.1 - f e.1.2 := by
  classical
  simp only [Matrix.mulVec, dotProduct, nodeEdgeMat_apply]
  by_cases hloop : e.1.1 = e.1.2
  · simp [hloop]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hloop]; exact sum_ite_sub_ite hloop f

theorem transpose_nodeEdgeMat_mulVec_apply (D : Digraph V) [Fintype (Arc D)] (g : Arc D → ℝ)
    (v : V) : ((nodeEdgeMat D)ᵀ *ᵥ g) v = ∑ e : Arc D, nodeEdgeMat D e v * g e := rfl

/-- Inter-step temporal difference matrix `C_{\mathrm{vel}, 1}` over horizon `T`. -/
def velStepMat (T : ℕ) : Matrix (Fin (T - 1)) (Fin T) ℝ :=
  Matrix.of fun k τ ↦ if τ = stepCurr k then 1 else if τ = stepPrev k then -1 else 0

/-- Definitional formula for `velStepMat`. -/
theorem velStepMat_def (T : ℕ) : velStepMat T =
    Matrix.of fun k τ ↦ if τ = stepCurr k then 1 else if τ = stepPrev k then -1 else 0 := rfl
@[simp] theorem velStepMat_apply (T : ℕ) (k : Fin (T - 1)) (τ : Fin T) :
    velStepMat T k τ = if τ = stepCurr k then 1 else if τ = stepPrev k then -1 else 0 := rfl
@[simp] theorem velStepMat_mulVec_apply (T : ℕ) (f : Fin T → ℝ) (k : Fin (T - 1)) :
    (velStepMat T *ᵥ f) k = f (stepCurr k) - f (stepPrev k) :=
  sum_ite_sub_ite (stepPrev_ne_stepCurr k).symm f
theorem transpose_velStepMat_mulVec_apply (T : ℕ) (g : Fin (T - 1) → ℝ) (τ : Fin T) :
    ((velStepMat T)ᵀ *ᵥ g) τ = ∑ k : Fin (T - 1), velStepMat T k τ * g k := rfl

/-- Node-anchor selector matrix mapping node scalars `f` to `f ik.1`. -/
noncomputable def anchorSelMat (anchorRange : V → Finset K) :
    Matrix (AnchorPair anchorRange) V ℝ :=
  Matrix.of fun ik v ↦ by classical exact if v = ik.1 then 1 else 0

/-- Definitional formula for `anchorSelMat`. -/
theorem anchorSelMat_def [DecidableEq V] (anchorRange : V → Finset K) :
    anchorSelMat anchorRange = Matrix.of fun ik v ↦ if v = ik.1 then 1 else 0 := by
  ext ik v; dsimp [anchorSelMat]; by_cases hv : v = ik.1 <;> simp [hv]
theorem anchorSelMat_apply [DecidableEq V] (anchorRange : V → Finset K)
    (ik : AnchorPair anchorRange) (v : V) :
    anchorSelMat anchorRange ik v = if v = ik.1 then 1 else 0 := by
  rw [anchorSelMat_def, Matrix.of_apply]
@[simp] theorem anchorSelMat_mulVec_apply [Fintype V] (anchorRange : V → Finset K) (f : V → ℝ)
    (ik : AnchorPair anchorRange) : (anchorSelMat anchorRange *ᵥ f) ik = f ik.1 := by
  classical simp [Matrix.mulVec, dotProduct, anchorSelMat_apply]

@[simp] theorem transpose_anchorSelMat_mulVec_apply [Fintype V] (anchorRange : V → Finset K)
    (g : AnchorPair anchorRange → ℝ) (v : V) :
    ((anchorSelMat anchorRange)ᵀ *ᵥ g) v = ∑ k : {k : K // k ∈ anchorRange v}, g ⟨v, k⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, anchorSelMat_apply,
    Fintype.sum_sigma]
  have hterm : ∀ i : V,
      (∑ k : {k : K // k ∈ anchorRange i}, (if v = i then (1 : ℝ) else 0) * g ⟨i, k⟩) =
        if i = v then ∑ k : {k : K // k ∈ anchorRange i}, g ⟨i, k⟩ else 0 := fun i ↦ by
    by_cases hi : i = v
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  simp_rw [hterm]; simp

/-- Spatio-temporal node-arc incidence matrix `A = (I_T ⊗ C) ⊗ I_p`. -/
noncomputable def matA (D : Digraph V) (p T : ℕ) :
    Matrix (YIdx D T × Fin p) (XIdx V T × Fin p) ℝ :=
  ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ nodeEdgeMat D) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
/-- Definitional Kronecker formula for `matA`. -/
theorem matA_def (D : Digraph V) (p T : ℕ) : matA D p T =
    ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ nodeEdgeMat D) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := rfl
theorem matA_apply (D : Digraph V) (p T : ℕ) (r : YIdx D T × Fin p) (q : XIdx V T × Fin p) :
    matA D p T r q = if r.1.1 = q.1.1 ∧ r.2 = q.2 then nodeEdgeMat D r.1.2 q.1.2 else 0 := by
  rcases r with ⟨⟨τ, e⟩, c⟩; rcases q with ⟨⟨τ', v⟩, c'⟩
  simp only [matA_def, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hτ : τ = τ' <;> by_cases hc : c = c' <;> simp [hτ, hc]

/-- Spatio-temporal node-anchor selector matrix `E = (I_T ⊗ E_0) ⊗ I_p`. -/
noncomputable def matE (anchorRange : V → Finset K) (p T : ℕ) :
    Matrix (WIdx anchorRange T × Fin p) (XIdx V T × Fin p) ℝ :=
  ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ anchorSelMat anchorRange) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
/-- Definitional Kronecker formula for `matE`. -/
theorem matE_def (anchorRange : V → Finset K) (p T : ℕ) : matE anchorRange p T =
    ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ anchorSelMat anchorRange) ⊗ₖ
      (1 : Matrix (Fin p) (Fin p) ℝ) := rfl
theorem matE_apply (anchorRange : V → Finset K) (p T : ℕ)
    (r : WIdx anchorRange T × Fin p) (q : XIdx V T × Fin p) :
    matE anchorRange p T r q =
      if r.1.1 = q.1.1 ∧ r.2 = q.2 then anchorSelMat anchorRange r.1.2 q.1.2 else 0 := by
  rcases r with ⟨⟨τ, ik⟩, c⟩; rcases q with ⟨⟨τ', v⟩, c'⟩
  simp only [matE_def, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hτ : τ = τ' <;> by_cases hc : c = c' <;> simp [hτ, hc]

/-- Spatio-temporal velocity step-difference matrix `N = (C_{\mathrm{vel}, 1} ⊗ I_V) ⊗ I_p`. -/
noncomputable def matN (V : Type*) (p T : ℕ) :
    Matrix (SIdx V T × Fin p) (XIdx V T × Fin p) ℝ := by
  classical exact (velStepMat T ⊗ₖ (1 : Matrix V V ℝ)) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
/-- Definitional Kronecker formula for `matN`. -/
theorem matN_def [DecidableEq V] (p T : ℕ) :
    matN V p T = (velStepMat T ⊗ₖ (1 : Matrix V V ℝ)) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext ⟨⟨k, i⟩, c⟩ ⟨⟨τ, j⟩, c'⟩; dsimp [matN]; simp only [Matrix.one_apply]
  by_cases hi : i = j <;> by_cases hc : c = c' <;> simp [hi, hc]
theorem matN_apply [DecidableEq V] (p T : ℕ) (r : SIdx V T × Fin p) (q : XIdx V T × Fin p) :
    matN V p T r q = if r.1.2 = q.1.2 ∧ r.2 = q.2 then velStepMat T r.1.1 q.1.1 else 0 := by
  rcases r with ⟨⟨k, i⟩, c⟩; rcases q with ⟨⟨τ, j⟩, c'⟩
  rw [matN_def]; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hi : i = j <;> by_cases hc : c = c' <;> simp [hi, hc]

@[simp] theorem matA_mulVec_apply [Fintype V] (D : Digraph V) (p T : ℕ)
    (u : XIdx V T × Fin p → ℝ) (τ : Fin T) (e : Arc D) (c : Fin p) :
    (matA D p T *ᵥ u) ((τ, e), c) = u ((τ, e.1.1), c) - u ((τ, e.1.2), c) := by
  simp only [Matrix.mulVec, dotProduct, matA_apply, Fintype.sum_prod_type]
  rw [sum_prod_ite_eq τ c (nodeEdgeMat D e) (fun τ' v c' ↦ u ((τ', v), c'))]
  exact nodeEdgeMat_mulVec_apply D (fun v ↦ u ((τ, v), c)) e

@[simp] theorem matE_mulVec_apply [Fintype V] (anchorRange : V → Finset K) (p T : ℕ)
    (u : XIdx V T × Fin p → ℝ) (τ : Fin T) (ik : AnchorPair anchorRange) (c : Fin p) :
    (matE anchorRange p T *ᵥ u) ((τ, ik), c) = u ((τ, ik.1), c) := by
  simp only [Matrix.mulVec, dotProduct, matE_apply, Fintype.sum_prod_type]
  rw [sum_prod_ite_eq τ c (anchorSelMat anchorRange ik) (fun τ' v c' ↦ u ((τ', v), c'))]
  exact anchorSelMat_mulVec_apply anchorRange (fun v ↦ u ((τ, v), c)) ik

@[simp] theorem matN_mulVec_apply [Fintype V] (p T : ℕ) (u : XIdx V T × Fin p → ℝ)
    (k : Fin (T - 1)) (i : V) (c : Fin p) :
    (matN V p T *ᵥ u) ((k, i), c) = u ((stepCurr k, i), c) - u ((stepPrev k, i), c) := by
  classical
  simp only [Matrix.mulVec, dotProduct, matN_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, sum_prod_ite_eq i c (velStepMat T k) (fun j τ c' ↦ u ((τ, j), c'))]
  exact velStepMat_mulVec_apply T (fun τ ↦ u ((τ, i), c)) k

theorem transpose_matA_mulVec_apply (D : Digraph V) [Fintype (Arc D)] (p T : ℕ)
    (g : YIdx D T × Fin p → ℝ) (τ : Fin T) (i : V) (c : Fin p) :
    ((matA D p T)ᵀ *ᵥ g) ((τ, i), c) = ∑ e : Arc D, nodeEdgeMat D e i * g ((τ, e), c) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matA_apply, Fintype.sum_prod_type]
  have h1 : ∀ τ' : Fin T, ∀ e : Arc D, ∀ c' : Fin p,
      (if τ' = τ ∧ c' = c then nodeEdgeMat D e i else 0) =
        if τ = τ' ∧ c = c' then nodeEdgeMat D e i else 0 := fun τ' _ c' ↦ by
    by_cases hτ : τ = τ' <;> by_cases hc : c = c' <;> simp [hτ, hc, eq_comm]
  simp_rw [h1]
  exact sum_prod_ite_eq τ c (fun e ↦ nodeEdgeMat D e i) (fun τ' e c' ↦ g ((τ', e), c'))

theorem transpose_matE_mulVec_apply [Fintype V] (anchorRange : V → Finset K) (p T : ℕ)
    (g : WIdx anchorRange T × Fin p → ℝ) (τ : Fin T) (i : V) (c : Fin p) :
    ((matE anchorRange p T)ᵀ *ᵥ g) ((τ, i), c) =
      ∑ k : {k : K // k ∈ anchorRange i}, g ((τ, ⟨i, k⟩), c) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matE_apply, Fintype.sum_prod_type]
  have h1 : ∀ τ' : Fin T, ∀ ik : AnchorPair anchorRange, ∀ c' : Fin p,
      (if τ' = τ ∧ c' = c then anchorSelMat anchorRange ik i else 0) =
        if τ = τ' ∧ c = c' then anchorSelMat anchorRange ik i else 0 := fun τ' _ c' ↦ by
    by_cases hτ : τ = τ' <;> by_cases hc : c = c' <;> simp [hτ, hc, eq_comm]
  simp_rw [h1]
  rw [sum_prod_ite_eq τ c (fun ik ↦ anchorSelMat anchorRange ik i)
    (fun τ' ik c' ↦ g ((τ', ik), c'))]
  exact transpose_anchorSelMat_mulVec_apply anchorRange (fun ik ↦ g ((τ, ik), c)) i

theorem transpose_matN_mulVec_apply [Fintype V] (p T : ℕ)
    (g : SIdx V T × Fin p → ℝ) (τ : Fin T) (i : V) (c : Fin p) :
    ((matN V p T)ᵀ *ᵥ g) ((τ, i), c) = ∑ k : Fin (T - 1), velStepMat T k τ * g ((k, i), c) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matN_apply, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin (T - 1), ∀ j : V, ∀ c' : Fin p,
      (if j = i ∧ c' = c then velStepMat T k τ else 0) =
        if i = j ∧ c = c' then velStepMat T k τ else 0 := fun _ j c' ↦ by
    by_cases hj : i = j <;> by_cases hc : c = c' <;> simp [hj, hc, eq_comm]
  simp_rw [h1]; rw [Finset.sum_comm]
  exact sum_prod_ite_eq i c (fun k ↦ velStepMat T k τ) (fun j k c' ↦ g ((k, j), c'))

end IncidenceAndKronecker

section WeightAndBlockMatrices

variable {V K : Type*} {p T : ℕ}

/-- Inverse range-noise diagonal weight matrix `Σ_N = \mathrm{diag}(1 / σ_{ij}(τ))`. -/
noncomputable def sigN (N : DynLocNetwork V K p T) (D : Digraph V) :
    Matrix (YIdx D T × Fin p) (YIdx D T × Fin p) ℝ :=
  Matrix.of fun r r' ↦ by
    classical exact if r = r' then (N.rangeStd r.1.1 r.1.2.1.1 r.1.2.1.2)⁻¹ else 0
/-- Inverse anchor-range-noise diagonal weight matrix `Σ_A = \mathrm{diag}(1 / ς_{ik}(τ))`. -/
noncomputable def sigA (N : DynLocNetwork V K p T) :
    Matrix (WIdx N.anchorRange T × Fin p) (WIdx N.anchorRange T × Fin p) ℝ :=
  Matrix.of fun r r' ↦ by
    classical exact if r = r' then (N.anchorStd r.1.1 r.1.2.1 r.1.2.2.1)⁻¹ else 0
/-- Inverse velocity-noise diagonal weight matrix `Σ_V = \mathrm{diag}(1 / σ_i(k))`. -/
noncomputable def sigV (N : DynLocNetwork V K p T) :
    Matrix (SIdx V T × Fin p) (SIdx V T × Fin p) ℝ :=
  Matrix.of fun r r' ↦ by classical exact if r = r' then (N.velStd r.1.1 r.1.2)⁻¹ else 0

/-- Definitional entry formula for `sigN`. -/
theorem sigN_def [DecidableEq V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    sigN N D = Matrix.of fun r r' ↦
      if r = r' then (N.rangeStd r.1.1 r.1.2.1.1 r.1.2.1.2)⁻¹ else 0 := by
  ext r r'; dsimp [sigN]; by_cases h : r = r' <;> simp [h]
/-- Definitional entry formula for `sigA`. -/
theorem sigA_def [DecidableEq V] [DecidableEq K] (N : DynLocNetwork V K p T) :
    sigA N = Matrix.of fun r r' ↦
      if r = r' then (N.anchorStd r.1.1 r.1.2.1 r.1.2.2.1)⁻¹ else 0 := by
  ext r r'; dsimp [sigA]; by_cases h : r = r' <;> simp [h]
/-- Definitional entry formula for `sigV`. -/
theorem sigV_def [DecidableEq V] (N : DynLocNetwork V K p T) :
    sigV N = Matrix.of fun r r' ↦ if r = r' then (N.velStd r.1.1 r.1.2)⁻¹ else 0 := by
  ext r r'; dsimp [sigV]; by_cases h : r = r' <;> simp [h]

/-- Diagonal matrix representation of `sigN`. -/
theorem sigN_eq_diagonal [DecidableEq V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    sigN N D = Matrix.diagonal fun r ↦ (N.rangeStd r.1.1 r.1.2.1.1 r.1.2.1.2)⁻¹ := by
  ext r r'; rw [sigN_def, Matrix.of_apply, Matrix.diagonal_apply]
/-- Diagonal matrix representation of `sigA`. -/
theorem sigA_eq_diagonal [DecidableEq V] [DecidableEq K] (N : DynLocNetwork V K p T) :
    sigA N = Matrix.diagonal fun r ↦ (N.anchorStd r.1.1 r.1.2.1 r.1.2.2.1)⁻¹ := by
  ext r r'; rw [sigA_def, Matrix.of_apply, Matrix.diagonal_apply]
/-- Diagonal matrix representation of `sigV`. -/
theorem sigV_eq_diagonal [DecidableEq V] (N : DynLocNetwork V K p T) :
    sigV N = Matrix.diagonal fun r ↦ (N.velStd r.1.1 r.1.2)⁻¹ := by
  ext r r'; rw [sigV_def, Matrix.of_apply, Matrix.diagonal_apply]

@[simp] theorem sigN_transpose (N : DynLocNetwork V K p T) (D : Digraph V) :
    (sigN N D)ᵀ = sigN N D := by classical rw [sigN_eq_diagonal, Matrix.diagonal_transpose]
@[simp] theorem sigA_transpose (N : DynLocNetwork V K p T) : (sigA N)ᵀ = sigA N := by
  classical rw [sigA_eq_diagonal, Matrix.diagonal_transpose]
@[simp] theorem sigV_transpose (N : DynLocNetwork V K p T) : (sigV N)ᵀ = sigV N := by
  classical rw [sigV_eq_diagonal, Matrix.diagonal_transpose]
@[simp] theorem sigN_mulVec_apply (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    (u : YIdx D T × Fin p → ℝ) (r : YIdx D T × Fin p) :
    (sigN N D *ᵥ u) r = (N.rangeStd r.1.1 r.1.2.1.1 r.1.2.1.2)⁻¹ * u r := by
  classical rw [sigN_eq_diagonal, Matrix.mulVec_diagonal]
@[simp] theorem sigA_mulVec_apply [Fintype V] (N : DynLocNetwork V K p T)
    (u : WIdx N.anchorRange T × Fin p → ℝ) (r : WIdx N.anchorRange T × Fin p) :
    (sigA N *ᵥ u) r = (N.anchorStd r.1.1 r.1.2.1 r.1.2.2.1)⁻¹ * u r := by
  classical rw [sigA_eq_diagonal, Matrix.mulVec_diagonal]
@[simp] theorem sigV_mulVec_apply [Fintype V] (N : DynLocNetwork V K p T)
    (u : SIdx V T × Fin p → ℝ) (r : SIdx V T × Fin p) :
    (sigV N *ᵥ u) r = (N.velStd r.1.1 r.1.2)⁻¹ * u r := by
  classical rw [sigV_eq_diagonal, Matrix.mulVec_diagonal]

/-- Unweighted block row matrix `[A  -I  0  0]` for node-node range residuals `A x - y`. -/
noncomputable def rawB1 (anchorRange : V → Finset K) (D : Digraph V) (p T : ℕ) :
    Matrix (YIdx D T × Fin p) (ZIdx V anchorRange D p T) ℝ :=
  Matrix.of fun r q ↦ match q.1 with
    | .x idx => matA D p T r (idx, q.2)
    | .y idx => by classical exact if r = (idx, q.2) then -1 else 0
    | .w _ | .s _ => 0

/-- Unweighted block row matrix `[E  0  -I  0]` for node-anchor residuals `E x - w`. -/
noncomputable def rawB2 (anchorRange : V → Finset K) (D : Digraph V) (p T : ℕ) :
    Matrix (WIdx anchorRange T × Fin p) (ZIdx V anchorRange D p T) ℝ :=
  Matrix.of fun r q ↦ match q.1 with
    | .x idx => matE anchorRange p T r (idx, q.2)
    | .w idx => by classical exact if r = (idx, q.2) then -1 else 0
    | .y _ | .s _ => 0

/-- Unweighted block row matrix `[N  0  0  -I]` for velocity residuals `N x - s`. -/
noncomputable def rawB3 (anchorRange : V → Finset K) (D : Digraph V) (p T : ℕ) :
    Matrix (SIdx V T × Fin p) (ZIdx V anchorRange D p T) ℝ :=
  Matrix.of fun r q ↦ match q.1 with
    | .x idx => matN V p T r (idx, q.2)
    | .s idx => by classical exact if r = (idx, q.2) then -1 else 0
    | .y _ | .w _ => 0

/-- Definitional formula for `rawB1`. -/
theorem rawB1_def [DecidableEq V] (anchorRange : V → Finset K) (D : Digraph V) (p T : ℕ) :
    rawB1 anchorRange D p T = Matrix.of fun r q ↦ match q.1 with
      | .x idx => matA D p T r (idx, q.2)
      | .y idx => if r = (idx, q.2) then -1 else 0
      | .w _ | .s _ => 0 := by
  ext r ⟨b, c⟩; cases b with
  | y idx => dsimp [rawB1]; by_cases h : r = (idx, c) <;> simp [h]
  | _ => rfl

/-- Definitional formula for `rawB2`. -/
theorem rawB2_def [DecidableEq V] [DecidableEq K] (anchorRange : V → Finset K) (D : Digraph V)
    (p T : ℕ) :
    rawB2 anchorRange D p T = Matrix.of fun r q ↦ match q.1 with
      | .x idx => matE anchorRange p T r (idx, q.2)
      | .w idx => if r = (idx, q.2) then -1 else 0
      | .y _ | .s _ => 0 := by
  ext r ⟨b, c⟩; cases b with
  | w idx => dsimp [rawB2]; by_cases h : r = (idx, c) <;> simp [h]
  | _ => rfl

/-- Definitional formula for `rawB3`. -/
theorem rawB3_def [DecidableEq V] (anchorRange : V → Finset K) (D : Digraph V) (p T : ℕ) :
    rawB3 anchorRange D p T = Matrix.of fun r q ↦ match q.1 with
      | .x idx => matN V p T r (idx, q.2)
      | .s idx => if r = (idx, q.2) then -1 else 0
      | .y _ | .w _ => 0 := by
  ext r ⟨b, c⟩; cases b with
  | s idx => dsimp [rawB3]; by_cases h : r = (idx, c) <;> simp [h]
  | _ => rfl

/-- Row-Gram identity `[A  -I  0  0] [A  -I  0  0]ᵀ = A Aᵀ + I`. -/
theorem rawB1_mul_transpose [Fintype V] [DecidableEq V] (anchorRange : V → Finset K)
    (D : Digraph V) [Fintype (Arc D)] (p T : ℕ) :
    rawB1 anchorRange D p T * (rawB1 anchorRange D p T)ᵀ =
      matA D p T * (matA D p T)ᵀ + 1 := by
  ext r₁ r₂; rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_blockIdx]
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, rawB1_def,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact congrArg₂ (· + ·) (by simp [Matrix.mul_apply, Fintype.sum_prod_type])
    (sum_prod_ite_neg_one_mul r₁ r₂)

/-- Row-Gram identity `[E  0  -I  0] [E  0  -I  0]ᵀ = E Eᵀ + I`. -/
theorem rawB2_mul_transpose [Fintype V] [DecidableEq V] [DecidableEq K]
    (anchorRange : V → Finset K) (D : Digraph V) [Fintype (Arc D)] (p T : ℕ) :
    rawB2 anchorRange D p T * (rawB2 anchorRange D p T)ᵀ =
      matE anchorRange p T * (matE anchorRange p T)ᵀ + 1 := by
  ext r₁ r₂; rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_blockIdx]
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, rawB2_def,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact congrArg₂ (· + ·) (by simp [Matrix.mul_apply, Fintype.sum_prod_type])
    (sum_prod_ite_neg_one_mul r₁ r₂)

/-- Row-Gram identity `[N  0  0  -I] [N  0  0  -I]ᵀ = N Nᵀ + I`. -/
theorem rawB3_mul_transpose [Fintype V] [DecidableEq V] (anchorRange : V → Finset K)
    (D : Digraph V) [Fintype (Arc D)] (p T : ℕ) :
    rawB3 anchorRange D p T * (rawB3 anchorRange D p T)ᵀ =
      matN V p T * (matN V p T)ᵀ + 1 := by
  ext r₁ r₂; rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_blockIdx]
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, rawB3_def,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact congrArg₂ (· + ·) (by simp [Matrix.mul_apply, Fintype.sum_prod_type])
    (sum_prod_ite_neg_one_mul r₁ r₂)

@[simp] theorem rawB1_mulVec_apply [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    [Fintype (Arc D)] (z : ZVec V anchorRange D p T) (τ : Fin T) (e : Arc D) (c : Fin p) :
    (rawB1 anchorRange D p T *ᵥ z.ofLp) ((τ, e), c) =
      (zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e).ofLp c := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_blockIdx]
  simp only [rawB1_def, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [show (∑ idx : XIdx V T, ∑ c' : Fin p,
      matA D p T ((τ, e), c) (idx, c') * z.ofLp (.x idx, c')) =
      (matA D p T *ᵥ fun q ↦ z.ofLp (.x q.1, q.2)) ((τ, e), c) by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type],
    matA_mulVec_apply, sum_prod_ite_neg_one_apply (τ, e) c (fun idx c' ↦ z.ofLp (.y idx, c'))]
  simp [sub_eq_add_neg, add_assoc]

@[simp] theorem rawB2_mulVec_apply [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    [Fintype (Arc D)] (z : ZVec V anchorRange D p T)
    (τ : Fin T) (ik : AnchorPair anchorRange) (c : Fin p) :
    (rawB2 anchorRange D p T *ᵥ z.ofLp) ((τ, ik), c) = (zX z τ ik.1 - zW z τ ik).ofLp c := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_blockIdx]
  simp only [rawB2_def, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [show (∑ idx : XIdx V T, ∑ c' : Fin p,
      matE anchorRange p T ((τ, ik), c) (idx, c') * z.ofLp (.x idx, c')) =
      (matE anchorRange p T *ᵥ fun q ↦ z.ofLp (.x q.1, q.2)) ((τ, ik), c) by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type],
    matE_mulVec_apply, sum_prod_ite_neg_one_apply (τ, ik) c (fun idx c' ↦ z.ofLp (.w idx, c'))]
  simp [sub_eq_add_neg]

@[simp] theorem rawB3_mulVec_apply [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    [Fintype (Arc D)] (z : ZVec V anchorRange D p T) (k : Fin (T - 1)) (i : V) (c : Fin p) :
    (rawB3 anchorRange D p T *ᵥ z.ofLp) ((k, i), c) =
      (zX z (stepCurr k) i - zX z (stepPrev k) i - zS z k i).ofLp c := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_blockIdx]
  simp only [rawB3_def, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [show (∑ idx : XIdx V T, ∑ c' : Fin p,
      matN V p T ((k, i), c) (idx, c') * z.ofLp (.x idx, c')) =
      (matN V p T *ᵥ fun q ↦ z.ofLp (.x q.1, q.2)) ((k, i), c) by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type],
    matN_mulVec_apply, sum_prod_ite_neg_one_apply (k, i) c (fun idx c' ↦ z.ofLp (.s idx, c'))]
  simp [sub_eq_add_neg, add_assoc]

/-- `x`-block of `(rawB1 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB1_mulVec_x (anchorRange : V → Finset K) (D : Digraph V) [Fintype (Arc D)]
    (g : YIdx D T × Fin p → ℝ) (τ : Fin T) (i : V) (c : Fin p) :
    ((rawB1 anchorRange D p T)ᵀ *ᵥ g) (.x (τ, i), c) = ((matA D p T)ᵀ *ᵥ g) ((τ, i), c) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rawB1_def, Matrix.of_apply]

/-- `y`-block of `(rawB1 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB1_mulVec_y (anchorRange : V → Finset K) (D : Digraph V) [Fintype (Arc D)]
    (g : YIdx D T × Fin p → ℝ) (τ : Fin T) (e : Arc D) (c : Fin p) :
    ((rawB1 anchorRange D p T)ᵀ *ᵥ g) (.y (τ, e), c) = -g ((τ, e), c) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rawB1_def, Matrix.of_apply]
  rw [Finset.sum_eq_single ((τ, e), c)]
  · simp
  · intro _ _ hr; simp [hr]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `w`-block of `(rawB1 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB1_mulVec_w (anchorRange : V → Finset K) (D : Digraph V) [Fintype (Arc D)]
    (g : YIdx D T × Fin p → ℝ) (τ : Fin T) (ik : AnchorPair anchorRange) (c : Fin p) :
    ((rawB1 anchorRange D p T)ᵀ *ᵥ g) (.w (τ, ik), c) = 0 := by
  classical simp [Matrix.mulVec, dotProduct, rawB1_def]

/-- `s`-block of `(rawB1 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB1_mulVec_s (anchorRange : V → Finset K) (D : Digraph V) [Fintype (Arc D)]
    (g : YIdx D T × Fin p → ℝ) (k : Fin (T - 1)) (i : V) (c : Fin p) :
    ((rawB1 anchorRange D p T)ᵀ *ᵥ g) (.s (k, i), c) = 0 := by
  classical simp [Matrix.mulVec, dotProduct, rawB1_def]

/-- `x`-block of `(rawB2 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB2_mulVec_x [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    (g : WIdx anchorRange T × Fin p → ℝ) (τ : Fin T) (i : V) (c : Fin p) :
    ((rawB2 anchorRange D p T)ᵀ *ᵥ g) (.x (τ, i), c) =
      ((matE anchorRange p T)ᵀ *ᵥ g) ((τ, i), c) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rawB2_def, Matrix.of_apply]

/-- `y`-block of `(rawB2 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB2_mulVec_y [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    (g : WIdx anchorRange T × Fin p → ℝ) (τ : Fin T) (e : Arc D) (c : Fin p) :
    ((rawB2 anchorRange D p T)ᵀ *ᵥ g) (.y (τ, e), c) = 0 := by
  classical simp [Matrix.mulVec, dotProduct, rawB2_def]

/-- `w`-block of `(rawB2 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB2_mulVec_w [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    (g : WIdx anchorRange T × Fin p → ℝ) (τ : Fin T) (ik : AnchorPair anchorRange) (c : Fin p) :
    ((rawB2 anchorRange D p T)ᵀ *ᵥ g) (.w (τ, ik), c) = -g ((τ, ik), c) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rawB2_def, Matrix.of_apply]
  rw [Finset.sum_eq_single ((τ, ik), c)]
  · simp
  · intro _ _ hr; simp [hr]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `s`-block of `(rawB2 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB2_mulVec_s [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    (g : WIdx anchorRange T × Fin p → ℝ) (k : Fin (T - 1)) (i : V) (c : Fin p) :
    ((rawB2 anchorRange D p T)ᵀ *ᵥ g) (.s (k, i), c) = 0 := by
  classical simp [Matrix.mulVec, dotProduct, rawB2_def]

/-- `x`-block of `(rawB3 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB3_mulVec_x [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    (g : SIdx V T × Fin p → ℝ) (τ : Fin T) (i : V) (c : Fin p) :
    ((rawB3 anchorRange D p T)ᵀ *ᵥ g) (.x (τ, i), c) = ((matN V p T)ᵀ *ᵥ g) ((τ, i), c) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rawB3_def, Matrix.of_apply]

/-- `y`-block of `(rawB3 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB3_mulVec_y [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    (g : SIdx V T × Fin p → ℝ) (τ : Fin T) (e : Arc D) (c : Fin p) :
    ((rawB3 anchorRange D p T)ᵀ *ᵥ g) (.y (τ, e), c) = 0 := by
  classical simp [Matrix.mulVec, dotProduct, rawB3_def]

/-- `w`-block of `(rawB3 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB3_mulVec_w [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    (g : SIdx V T × Fin p → ℝ) (τ : Fin T) (ik : AnchorPair anchorRange) (c : Fin p) :
    ((rawB3 anchorRange D p T)ᵀ *ᵥ g) (.w (τ, ik), c) = 0 := by
  classical simp [Matrix.mulVec, dotProduct, rawB3_def]

/-- `s`-block of `(rawB3 anchorRange D p T)ᵀ *ᵥ g`. -/
theorem transpose_rawB3_mulVec_s [Fintype V] (anchorRange : V → Finset K) (D : Digraph V)
    (g : SIdx V T × Fin p → ℝ) (k : Fin (T - 1)) (i : V) (c : Fin p) :
    ((rawB3 anchorRange D p T)ᵀ *ᵥ g) (.s (k, i), c) = -g ((k, i), c) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rawB3_def, Matrix.of_apply]
  rw [Finset.sum_eq_single ((k, i), c)]
  · simp
  · intro _ _ hr; simp [hr]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Weighted block row matrix `B_1 = Σ_N [A  -I  0  0]` for node-node range measurements. -/
noncomputable def blkB1 (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    Matrix (YIdx D T × Fin p) (ZIdx V N.anchorRange D p T) ℝ :=
  sigN N D * rawB1 N.anchorRange D p T
/-- Weighted block row matrix `B_2 = Σ_A [E  0  -I  0]` for node-anchor range measurements. -/
noncomputable def blkB2 [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    Matrix (WIdx N.anchorRange T × Fin p) (ZIdx V N.anchorRange D p T) ℝ :=
  sigA N * rawB2 N.anchorRange D p T
/-- Weighted block row matrix `B_3 = Σ_V [N  0  0  -I]` for inter-step velocity measurements. -/
noncomputable def blkB3 [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    Matrix (SIdx V T × Fin p) (ZIdx V N.anchorRange D p T) ℝ :=
  sigV N * rawB3 N.anchorRange D p T

/-- Definitional formula for `blkB1`. -/
theorem blkB1_def (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    blkB1 N D = sigN N D * rawB1 N.anchorRange D p T := rfl
/-- Definitional formula for `blkB2`. -/
theorem blkB2_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    blkB2 N D = sigA N * rawB2 N.anchorRange D p T := rfl
/-- Definitional formula for `blkB3`. -/
theorem blkB3_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    blkB3 N D = sigV N * rawB3 N.anchorRange D p T := rfl

/-- Weighted row-Gram identity `B_1 B_1ᵀ = Σ_N (A Aᵀ + I) Σ_N`. -/
theorem blkB1_mul_transpose [Fintype V] [DecidableEq V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Fintype (Arc D)] :
    blkB1 N D * (blkB1 N D)ᵀ = sigN N D * (matA D p T * (matA D p T)ᵀ + 1) * sigN N D := by
  rw [blkB1_def, Matrix.transpose_mul, sigN_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rawB1 N.anchorRange D p T), rawB1_mul_transpose, Matrix.mul_assoc]

/-- Weighted row-Gram identity `B_2 B_2ᵀ = Σ_A (E Eᵀ + I) Σ_A`. -/
theorem blkB2_mul_transpose [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    blkB2 N D * (blkB2 N D)ᵀ =
      sigA N * (matE N.anchorRange p T * (matE N.anchorRange p T)ᵀ + 1) * sigA N := by
  rw [blkB2_def, Matrix.transpose_mul, sigA_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rawB2 N.anchorRange D p T), rawB2_mul_transpose, Matrix.mul_assoc]

/-- Weighted row-Gram identity `B_3 B_3ᵀ = Σ_V (N Nᵀ + I) Σ_V`. -/
theorem blkB3_mul_transpose [Fintype V] [DecidableEq V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Fintype (Arc D)] :
    blkB3 N D * (blkB3 N D)ᵀ = sigV N * (matN V p T * (matN V p T)ᵀ + 1) * sigV N := by
  rw [blkB3_def, Matrix.transpose_mul, sigV_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rawB3 N.anchorRange D p T), rawB3_mul_transpose, Matrix.mul_assoc]

section BlkBMulVec
variable [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
  (x : Fin T → V → EuclideanSpace ℝ (Fin p)) (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
  (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
  (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p))

@[simp] theorem blkB1_mulVec_apply (z : ZVec V N.anchorRange D p T)
    (τ : Fin T) (e : Arc D) (c : Fin p) : (blkB1 N D *ᵥ z.ofLp) ((τ, e), c) =
      (N.rangeStd τ e.1.1 e.1.2)⁻¹ * (zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e).ofLp c := by
  rw [blkB1_def, ← Matrix.mulVec_mulVec, sigN_mulVec_apply, rawB1_mulVec_apply]
@[simp] theorem blkB2_mulVec_apply (z : ZVec V N.anchorRange D p T)
    (τ : Fin T) (ik : AnchorPair N.anchorRange) (c : Fin p) : (blkB2 N D *ᵥ z.ofLp) ((τ, ik), c) =
      (N.anchorStd τ ik.1 ik.2.1)⁻¹ * (zX z τ ik.1 - zW z τ ik).ofLp c := by
  rw [blkB2_def, ← Matrix.mulVec_mulVec, sigA_mulVec_apply, rawB2_mulVec_apply]
@[simp] theorem blkB3_mulVec_apply (z : ZVec V N.anchorRange D p T)
    (k : Fin (T - 1)) (i : V) (c : Fin p) : (blkB3 N D *ᵥ z.ofLp) ((k, i), c) =
      (N.velStd k i)⁻¹ * (zX z (stepCurr k) i - zX z (stepPrev k) i - zS z k i).ofLp c := by
  rw [blkB3_def, ← Matrix.mulVec_mulVec, sigV_mulVec_apply, rawB3_mulVec_apply]

/-- Weighted node-node range residual vector `B_1 z` on `mkZ D x y w s`. -/
theorem blkB1_mulVec_mkZ (τ : Fin T) (e : Arc D) (c : Fin p) :
    (blkB1 N D *ᵥ (mkZ D x y w s).ofLp) ((τ, e), c) =
      (N.rangeStd τ e.1.1 e.1.2)⁻¹ * (x τ e.1.1 - x τ e.1.2 - y τ e).ofLp c := by simp
/-- Weighted node-anchor residual vector `B_2 z` on `mkZ D x y w s`. -/
theorem blkB2_mulVec_mkZ (τ : Fin T) (ik : AnchorPair N.anchorRange) (c : Fin p) :
    (blkB2 N D *ᵥ (mkZ D x y w s).ofLp) ((τ, ik), c) =
      (N.anchorStd τ ik.1 ik.2.1)⁻¹ * (x τ ik.1 - w τ ik).ofLp c := by simp
/-- Weighted velocity step residual vector `B_3 z` on `mkZ D x y w s`. -/
theorem blkB3_mulVec_mkZ (k : Fin (T - 1)) (i : V) (c : Fin p) :
    (blkB3 N D *ᵥ (mkZ D x y w s).ofLp) ((k, i), c) =
      (N.velStd k i)⁻¹ * (x (stepCurr k) i - x (stepPrev k) i - s k i).ofLp c := by simp
end BlkBMulVec

/-- Node-node range Gram matrix `M_1 = B_1ᵀ B_1`. -/
noncomputable def matM1 (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    Matrix (ZIdx V N.anchorRange D p T) (ZIdx V N.anchorRange D p T) ℝ := (blkB1 N D)ᵀ * blkB1 N D
/-- Node-anchor range Gram matrix `M_2 = B_2ᵀ B_2`. -/
noncomputable def matM2 [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    Matrix (ZIdx V N.anchorRange D p T) (ZIdx V N.anchorRange D p T) ℝ := (blkB2 N D)ᵀ * blkB2 N D
/-- Velocity displacement Gram matrix `M_3 = B_3ᵀ B_3`. -/
noncomputable def matM3 [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    Matrix (ZIdx V N.anchorRange D p T) (ZIdx V N.anchorRange D p T) ℝ := (blkB3 N D)ᵀ * blkB3 N D
/-- Total dynamic localization Hessian matrix `M = M_1 + M_2 + M_3`. -/
noncomputable def matM [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] : Matrix (ZIdx V N.anchorRange D p T) (ZIdx V N.anchorRange D p T) ℝ :=
  matM1 N D + matM2 N D + matM3 N D

/-- Definitional formula for `matM1`. -/
theorem matM1_def (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    matM1 N D = (blkB1 N D)ᵀ * blkB1 N D := rfl
/-- Definitional formula for `matM2`. -/
theorem matM2_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    matM2 N D = (blkB2 N D)ᵀ * blkB2 N D := rfl
/-- Definitional formula for `matM3`. -/
theorem matM3_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    matM3 N D = (blkB3 N D)ᵀ * blkB3 N D := rfl
/-- Definitional formula for `matM`. -/
theorem matM_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    matM N D = matM1 N D + matM2 N D + matM3 N D := rfl
/-- Decomposition `M = M_1 + M_2 + M_3`. -/
theorem matM_eq_add [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    matM N D = matM1 N D + matM2 N D + matM3 N D := rfl

/-- Positive semidefiniteness of `matM1`. -/
theorem matM1_posSemidef [Finite V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] : (matM1 N D).PosSemidef := by
  have hFinV : Fintype V := Fintype.ofFinite V
  simpa only [matM1_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (blkB1 N D)

/-- Positive semidefiniteness of `matM2`. -/
theorem matM2_posSemidef [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Finite (Arc D)] : (matM2 N D).PosSemidef := by
  have hFinE : Fintype (Arc D) := Fintype.ofFinite (Arc D)
  simpa only [matM2_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (blkB2 N D)

/-- Positive semidefiniteness of `matM3`. -/
theorem matM3_posSemidef [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Finite (Arc D)] : (matM3 N D).PosSemidef := by
  have hFinE : Fintype (Arc D) := Fintype.ofFinite (Arc D)
  simpa only [matM3_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (blkB3 N D)

section MatMProperties
variable [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]

/-- Positive semidefiniteness of the total Hessian `matM`. -/
theorem matM_posSemidef : (matM N D).PosSemidef :=
  ((matM1_posSemidef N D).add (matM2_posSemidef N D)).add (matM3_posSemidef N D)
/-- Real Hermitian symmetry of `matM`. -/
theorem matM_isHermitian : (matM N D).IsHermitian := (matM_posSemidef N D).isHermitian
/-- Transpose symmetry `(matM N D)ᵀ = matM N D`. -/
theorem matM_isSymm : (matM N D).IsSymm := (matM_isHermitian N D).isSymm
/-- Nonnegativity of the quadratic form `u ⬝ᵥ (matM N D *ᵥ u)`. -/
theorem dotProduct_matM_mulVec_nonneg (u : ZIdx V N.anchorRange D p T → ℝ) :
    0 ≤ u ⬝ᵥ (matM N D *ᵥ u) := by simpa using (matM_posSemidef N D).dotProduct_mulVec_nonneg u

end MatMProperties

end WeightAndBlockMatrices

end Papers.arxiv_2304_05988
