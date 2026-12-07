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

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2304_05988.BlockFormulation

import Mathlib.Algebra.Order.Star.Real

/-!
# Composite Quadratic Objective, `L`-Smoothness, and Indicator Projection

Blockwise action of the dynamic localization Hessian `matM`, linear measurement vector `vecB`,
exact equivalence between `dynRelaxObj` and the quadratic objective `quadObj`, convexity and
`L`-smoothness of `quadObj`, and closedness, convexity, and proximal projection of the ball
constraint set `dynConstraintSet`, formalizing Sections 3.1, 4, and 4.1 of Filipa Valdeira,
Cláudia Soares, and João Gomes, *Parameter-free Maximum Likelihood Localization of a Network of
Moving Agents from Ranges, Bearings and Velocity measurements*
(`ML_DynRangeBearing.tex`, `arXiv:2304.05988v2`).

## Main declarations

- **Block Hessian evaluation**: `Papers.arxiv_2304_05988.dotProduct_matM_mulVec`,
  `Papers.arxiv_2304_05988.zX_matM_mulVec`, `Papers.arxiv_2304_05988.zY_matM_mulVec`,
  `Papers.arxiv_2304_05988.zW_matM_mulVec`, `Papers.arxiv_2304_05988.zS_matM_mulVec`.
- **Linear vector `vecB`, quadratic objective `quadObj`, and calculus**:
  `Papers.arxiv_2304_05988.vecAlpha`, `Papers.arxiv_2304_05988.vecU`,
  `Papers.arxiv_2304_05988.vecQ`,
  `Papers.arxiv_2304_05988.vecV`, `Papers.arxiv_2304_05988.vecB1`,
  `Papers.arxiv_2304_05988.vecB2`,
  `Papers.arxiv_2304_05988.vecB`, `Papers.arxiv_2304_05988.anchorConstEnergy`,
  `Papers.arxiv_2304_05988.quadObj`,
  `Papers.arxiv_2304_05988.quadGrad`, `Papers.arxiv_2304_05988.zX_quadGrad`,
  `Papers.arxiv_2304_05988.zY_quadGrad`,
  `Papers.arxiv_2304_05988.zW_quadGrad`, `Papers.arxiv_2304_05988.zS_quadGrad`,
  `Papers.arxiv_2304_05988.dynRelaxObj_eq_quadObj_add`,
  `Papers.arxiv_2304_05988.quadObj_add_inner_add`,
  `Papers.arxiv_2304_05988.quadObj_add_inner_le`, `Papers.arxiv_2304_05988.convexOn_quadObj`,
  `Papers.arxiv_2304_05988.hasFDerivAt_quadObj`,
  `Papers.arxiv_2304_05988.hasGradientAt_quadObj`,
  `Papers.arxiv_2304_05988.hasLipschitzGrad_quadObj_of_le`,
  `Papers.arxiv_2304_05988.quadGrad_eq_toEuclideanLin`,
  `Papers.arxiv_2304_05988.quadObj_eq_toEuclideanLin`,
  `Papers.arxiv_2304_05988.hasLipschitzGrad_quadObj`.
- **Closed-ball constraint set, indicator, and proximal projection**:
  `Papers.arxiv_2304_05988.dynConstraintSet`,
  `Papers.arxiv_2304_05988.zero_mem_dynConstraintSet`,
  `Papers.arxiv_2304_05988.nonempty_dynConstraintSet`,
  `Papers.arxiv_2304_05988.isClosed_dynConstraintSet`,
  `Papers.arxiv_2304_05988.convex_dynConstraintSet`,
  `Papers.arxiv_2304_05988.isProper_erealIndicator_dynConstraintSet`,
  `Papers.arxiv_2304_05988.convex_epigraph_erealIndicator_dynConstraintSet`,
  `Papers.arxiv_2304_05988.lowerSemicontinuous_erealIndicator_dynConstraintSet`,
  `Papers.arxiv_2304_05988.dynProj`, `Papers.arxiv_2304_05988.dynProj_mem`,
  `Papers.arxiv_2304_05988.dynProj_eq_self_of_mem`,
  `Papers.arxiv_2304_05988.inner_sub_dynProj_nonpos`,
  `Papers.arxiv_2304_05988.proximalMap_erealIndicator_dynConstraintSet_eq_dynProj`.

## Source correspondence

From `ML_DynRangeBearing.tex`:
- Section 3.1 (`\label{eq:distance term M}`, Eqs. (10)–(15),
  lines 251–310): `dotProduct_matM_mulVec`, `vecAlpha`, `vecU`, `vecQ`, `vecV`, `vecB1`, `vecB2`,
  `vecB`, `anchorConstEnergy`, `quadObj`, `dynRelaxObj_eq_quadObj_add`.
- Section 4 (`\label{prob:FISTA}`, Eq. (16), lines 313–328; Eq. (17) `\label{eq:fista_method}`
  recurrence is formalized in `DistributedFista.lean`) and Section 4.1
  (`\label{def:Lipschitz_Continuous}`, Eq. (18), lines 332–350):
  `quadGrad`, `convexOn_quadObj`, `hasFDerivAt_quadObj`, `hasLipschitzGrad_quadObj_of_le`,
  `hasLipschitzGrad_quadObj`, `dynConstraintSet`, `dynProj`,
  `proximalMap_erealIndicator_dynConstraintSet_eq_dynProj`.

## Formalization notes

- Expanding `\frac{1}{2} \|\Sigma_A E x - \Sigma_A \alpha - \Sigma_A w\|^2` in Eq. (12)
  `\eqref{dist_anchor}` (line 273) into `\frac{1}{2} z^T M z - b^T z` in Eq. (15)
  `\eqref{Final_Formulation_Z}` (lines 293, 309) omits the `z`-independent constant
  `\frac{1}{2} \|\Sigma_A \alpha\|^2`, tracked explicitly via `anchorConstEnergy` in
  `dynRelaxObj_eq_quadObj_add`.
- In Section 3.1 above Eq. (13) `\eqref{eq:ang_node}` (line 276), `\tilde{u}_{ij}(\tau)` and
  `\tilde{q}_{ik}(\tau)` vanish on range-only edges and node-anchor pairs lacking bearing
  measurements (`vecU`, `vecQ`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2304_05988

/-! ### Block evaluation of the quadratic Hessian `matM` -/

section MatMProperties

variable {V K : Type*} {p T : ℕ}
variable [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]

private lemma dotProduct_transpose_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (u : n → ℝ) :
    u ⬝ᵥ ((Bᵀ * B) *ᵥ u) = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Exact sum-of-squares expansion of `z.ofLp ⬝ᵥ (matM N D *ᵥ z.ofLp)`. -/
theorem dotProduct_matM_mulVec (z : ZVec V N.anchorRange D p T) :
    z.ofLp ⬝ᵥ (matM N D *ᵥ z.ofLp) =
      (∑ τ : Fin T, ∑ e : Arc D,
        ‖zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e‖ ^ 2 / N.rangeStd τ e.1.1 e.1.2 ^ 2) +
      (∑ τ : Fin T, ∑ ik : AnchorPair N.anchorRange,
        ‖zX z τ ik.1 - zW z τ ik‖ ^ 2 / N.anchorStd τ ik.1 ik.2.1 ^ 2) +
      (∑ k : Fin (T - 1), ∑ i : V,
        ‖zX z (stepCurr k) i - zX z (stepPrev k) i - zS z k i‖ ^ 2 / N.velStd k i ^ 2) := by
  rw [matM_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    matM1_def, matM2_def, matM3_def,
    dotProduct_transpose_mul_mulVec (blkB1 N D) z.ofLp,
    dotProduct_transpose_mul_mulVec (blkB2 N D) z.ofLp,
    dotProduct_transpose_mul_mulVec (blkB3 N D) z.ofLp]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp only [dotProduct, Fintype.sum_prod_type, blkB1_mulVec_apply, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [dotProduct, Fintype.sum_prod_type, blkB2_mulVec_apply, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun ik _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [dotProduct, Fintype.sum_prod_type, blkB3_mulVec_apply, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Agent-position `x`-block of `matM N D *ᵥ z.ofLp`. -/
theorem zX_matM_mulVec (z : ZVec V N.anchorRange D p T) (τ : Fin T) (i : V) :
    zX (WithLp.toLp 2 (matM N D *ᵥ z.ofLp)) τ i =
      (∑ e : Arc D, (nodeEdgeMat D e i / N.rangeStd τ e.1.1 e.1.2 ^ 2) •
          (zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e)) +
        (∑ k : {k : K // k ∈ N.anchorRange i},
          (N.anchorStd τ i k.1 ^ 2)⁻¹ • (zX z τ i - zW z τ ⟨i, k⟩)) +
        (∑ k : Fin (T - 1), (velStepMat T k τ / N.velStd k i ^ 2) •
          (zX z (stepCurr k) i - zX z (stepPrev k) i - zS z k i)) := by
  ext c
  simp only [zX_ofLp, matM_def, Matrix.add_mulVec, Pi.add_apply, matM1_def, matM2_def, matM3_def,
    blkB1_def, blkB2_def, blkB3_def, Matrix.transpose_mul, sigN_transpose, sigA_transpose,
    sigV_transpose, ← Matrix.mulVec_mulVec, transpose_rawB1_mulVec_x, transpose_rawB2_mulVec_x,
    transpose_rawB3_mulVec_x, transpose_matA_mulVec_apply, transpose_matE_mulVec_apply,
    transpose_matN_mulVec_apply, sigN_mulVec_apply, sigA_mulVec_apply, sigV_mulVec_apply,
    rawB1_mulVec_apply, rawB2_mulVec_apply, rawB3_mulVec_apply, WithLp.ofLp_add, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring))
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Node-node proxy `y`-block of `matM N D *ᵥ z.ofLp`. -/
theorem zY_matM_mulVec (z : ZVec V N.anchorRange D p T) (τ : Fin T) (e : Arc D) :
    zY (WithLp.toLp 2 (matM N D *ᵥ z.ofLp)) τ e =
      -(N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ • (zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e) := by
  ext c
  simp only [zY_ofLp, matM_def, Matrix.add_mulVec, Pi.add_apply, matM1_def, matM2_def, matM3_def,
    blkB1_def, blkB2_def, blkB3_def, Matrix.transpose_mul, sigN_transpose, sigA_transpose,
    sigV_transpose, ← Matrix.mulVec_mulVec, transpose_rawB1_mulVec_y, transpose_rawB2_mulVec_y,
    transpose_rawB3_mulVec_y, add_zero, sigN_mulVec_apply, rawB1_mulVec_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Node-anchor proxy `w`-block of `matM N D *ᵥ z.ofLp`. -/
theorem zW_matM_mulVec (z : ZVec V N.anchorRange D p T)
    (τ : Fin T) (ik : AnchorPair N.anchorRange) :
    zW (WithLp.toLp 2 (matM N D *ᵥ z.ofLp)) τ ik =
      -(N.anchorStd τ ik.1 ik.2.1 ^ 2)⁻¹ • (zX z τ ik.1 - zW z τ ik) := by
  ext c
  simp only [zW_ofLp, matM_def, Matrix.add_mulVec, Pi.add_apply, matM1_def, matM2_def, matM3_def,
    blkB1_def, blkB2_def, blkB3_def, Matrix.transpose_mul, sigN_transpose, sigA_transpose,
    sigV_transpose, ← Matrix.mulVec_mulVec, transpose_rawB1_mulVec_w, transpose_rawB2_mulVec_w,
    transpose_rawB3_mulVec_w, zero_add, add_zero, sigA_mulVec_apply, rawB2_mulVec_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Velocity displacement proxy `s`-block of `matM N D *ᵥ z.ofLp`. -/
theorem zS_matM_mulVec (z : ZVec V N.anchorRange D p T) (k : Fin (T - 1)) (i : V) :
    zS (WithLp.toLp 2 (matM N D *ᵥ z.ofLp)) k i =
      -(N.velStd k i ^ 2)⁻¹ • (zX z (stepCurr k) i - zX z (stepPrev k) i - zS z k i) := by
  ext c
  simp only [zS_ofLp, matM_def, Matrix.add_mulVec, Pi.add_apply, matM1_def, matM2_def, matM3_def,
    blkB1_def, blkB2_def, blkB3_def, Matrix.transpose_mul, sigN_transpose, sigA_transpose,
    sigV_transpose, ← Matrix.mulVec_mulVec, transpose_rawB1_mulVec_s, transpose_rawB2_mulVec_s,
    transpose_rawB3_mulVec_s, zero_add, sigV_mulVec_apply, rawB3_mulVec_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

end MatMProperties

/-! ### Linear term `vecB`, constant energy, quadratic objective `quadObj`, and smoothness -/

section QuadraticObjective

variable {V K : Type*} {p T : ℕ}

/-- Stacked anchor trajectory vector `α` over `WIdx N.anchorRange T × Fin p`. -/
def vecAlpha (N : DynLocNetwork V K p T) : EuclideanSpace ℝ (WIdx N.anchorRange T × Fin p) :=
  WithLp.toLp 2 fun r ↦ (N.anchorPos r.1.1 r.1.2.2.1).ofLp r.2

/-- Definitional formula for `vecAlpha`. -/
theorem vecAlpha_def (N : DynLocNetwork V K p T) :
    vecAlpha N = WithLp.toLp 2 fun r ↦ (N.anchorPos r.1.1 r.1.2.2.1).ofLp r.2 := rfl

@[simp] theorem vecAlpha_ofLp (N : DynLocNetwork V K p T) (τ : Fin T)
    (ik : AnchorPair N.anchorRange) (c : Fin p) :
    (vecAlpha N).ofLp ((τ, ik), c) = (N.anchorPos τ ik.2.1).ofLp c := rfl

/-- Scaled node-node bearing vector `ũ_{ij}(τ)` on bearing edges (`0` on range-only edges). -/
noncomputable def vecU (N : DynLocNetwork V K p T) (D : Digraph V) (τ : Fin T) (e : Arc D) :
    EuclideanSpace ℝ (Fin p) := by
  classical
  exact if N.bearingGraph.Adj e.1.1 e.1.2 then
    (N.bearingConc τ e.1.1 e.1.2 * (N.distMeas τ e.1.1 e.1.2)⁻¹) • N.bearingDir τ e.1.1 e.1.2
  else 0

/-- Scaled node-anchor bearing vector `q̃_{ik}(τ)` on bearing pairs (`0` on range-only pairs). -/
noncomputable def vecQ (N : DynLocNetwork V K p T) (τ : Fin T) (ik : AnchorPair N.anchorRange) :
    EuclideanSpace ℝ (Fin p) := by
  classical
  exact if ik.2.1 ∈ N.anchorBearing ik.1 then
    (N.anchorConc τ ik.1 ik.2.1 * (N.anchorDistMeas τ ik.1 ik.2.1)⁻¹) •
      N.anchorDir τ ik.1 ik.2.1
  else 0

/-- Scaled velocity heading vector `ṽ_i(k) = (κ_i(k) / (V_i(k) ΔT)) v_i(k)`. -/
noncomputable def vecV (N : DynLocNetwork V K p T) (k : Fin (T - 1)) (i : V) :
    EuclideanSpace ℝ (Fin p) :=
  (N.velConc k i * (N.velSpeed k i * N.deltaT)⁻¹) • N.velDir k i

/-- Definitional formula for `vecU` under decidable bearing adjacency. -/
theorem vecU_def (N : DynLocNetwork V K p T) [DecidableRel N.bearingGraph.Adj] (D : Digraph V)
    (τ : Fin T) (e : Arc D) :
    vecU N D τ e = if N.bearingGraph.Adj e.1.1 e.1.2 then
      (N.bearingConc τ e.1.1 e.1.2 * (N.distMeas τ e.1.1 e.1.2)⁻¹) •
        N.bearingDir τ e.1.1 e.1.2
    else 0 := by
  dsimp [vecU]; by_cases h : N.bearingGraph.Adj e.1.1 e.1.2 <;> simp [h]

/-- Definitional formula for `vecQ` under `[DecidableEq K]`. -/
theorem vecQ_def [DecidableEq K] (N : DynLocNetwork V K p T) (τ : Fin T)
    (ik : AnchorPair N.anchorRange) :
    vecQ N τ ik = if ik.2.1 ∈ N.anchorBearing ik.1 then
      (N.anchorConc τ ik.1 ik.2.1 * (N.anchorDistMeas τ ik.1 ik.2.1)⁻¹) •
        N.anchorDir τ ik.1 ik.2.1
    else 0 := by
  dsimp [vecQ]; by_cases h : ik.2.1 ∈ N.anchorBearing ik.1 <;> simp [h]

/-- Definitional formula for `vecV`. -/
theorem vecV_def (N : DynLocNetwork V K p T) (k : Fin (T - 1)) (i : V) :
    vecV N k i = (N.velConc k i * (N.velSpeed k i * N.deltaT)⁻¹) • N.velDir k i := rfl

/-- Anchor-offset linear term `b_1 = B_2ᵀ Σ_A α`. -/
noncomputable def vecB1 [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    ZVec V N.anchorRange D p T :=
  WithLp.toLp 2 ((blkB2 N D)ᵀ *ᵥ (sigA N *ᵥ (vecAlpha N).ofLp))

/-- Angular and velocity-heading linear term `b_2 = (0, u, q, v)`. -/
noncomputable def vecB2 (N : DynLocNetwork V K p T) (D : Digraph V) :
    ZVec V N.anchorRange D p T :=
  mkZ D 0 (vecU N D) (vecQ N) (vecV N)

/-- Total linear vector `b = b_1 + b_2` in the quadratic localization objective. -/
noncomputable def vecB [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    ZVec V N.anchorRange D p T :=
  vecB1 N D + vecB2 N D

/-- Definitional formula for `vecB1`. -/
theorem vecB1_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    vecB1 N D = WithLp.toLp 2 ((blkB2 N D)ᵀ *ᵥ (sigA N *ᵥ (vecAlpha N).ofLp)) := rfl
/-- Definitional formula for `vecB2`. -/
theorem vecB2_def (N : DynLocNetwork V K p T) (D : Digraph V) :
    vecB2 N D = mkZ D 0 (vecU N D) (vecQ N) (vecV N) := rfl
/-- Definitional formula for `vecB`. -/
theorem vecB_def [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) :
    vecB N D = vecB1 N D + vecB2 N D := rfl

section VecBSimp
variable [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)

@[simp] theorem zX_vecB (τ : Fin T) (i : V) :
    zX (vecB N D) τ i =
      ∑ k : {k : K // k ∈ N.anchorRange i},
        (N.anchorStd τ i k.1 ^ 2)⁻¹ • N.anchorPos τ k.1 := by
  ext c
  simp only [vecB_def, vecB2_def, zX_add, zX_mkZ, Pi.add_apply, Pi.zero_apply, add_zero, zX_ofLp,
    vecB1_def, blkB2_def, Matrix.transpose_mul, sigA_transpose, ← Matrix.mulVec_mulVec,
    transpose_rawB2_mulVec_x, transpose_matE_mulVec_apply, sigA_mulVec_apply, vecAlpha_ofLp,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp] theorem zY_vecB (τ : Fin T) (e : Arc D) : zY (vecB N D) τ e = vecU N D τ e := by
  ext c
  simp only [vecB_def, vecB1_def, vecB2_def, blkB2_def, zY_add, zY_mkZ, zY_ofLp,
    Matrix.transpose_mul, sigA_transpose, ← Matrix.mulVec_mulVec, transpose_rawB2_mulVec_y,
    WithLp.ofLp_add, Pi.add_apply, zero_add]

@[simp] theorem zW_vecB (τ : Fin T) (ik : AnchorPair N.anchorRange) :
    zW (vecB N D) τ ik =
      vecQ N τ ik - (N.anchorStd τ ik.1 ik.2.1 ^ 2)⁻¹ • N.anchorPos τ ik.2.1 := by
  ext c
  simp only [vecB_def, vecB2_def, zW_add, zW_mkZ, zW_ofLp, vecB1_def, blkB2_def,
    Matrix.transpose_mul, sigA_transpose, ← Matrix.mulVec_mulVec, transpose_rawB2_mulVec_w,
    sigA_mulVec_apply, vecAlpha_ofLp, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

@[simp] theorem zS_vecB (k : Fin (T - 1)) (i : V) : zS (vecB N D) k i = vecV N k i := by
  ext c
  simp only [vecB_def, vecB1_def, vecB2_def, blkB2_def, zS_add, zS_mkZ, zS_ofLp,
    Matrix.transpose_mul, sigA_transpose, ← Matrix.mulVec_mulVec, transpose_rawB2_mulVec_s,
    WithLp.ofLp_add, Pi.add_apply, zero_add]

@[simp] theorem vecB_ofLp_x (τ : Fin T) (i : V) (c : Fin p) :
    (vecB N D).ofLp (.x (τ, i), c) =
      (∑ k : {k : K // k ∈ N.anchorRange i},
        (N.anchorStd τ i k.1 ^ 2)⁻¹ • N.anchorPos τ k.1).ofLp c := by rw [← zX_ofLp, zX_vecB]
@[simp] theorem vecB_ofLp_y (τ : Fin T) (e : Arc D) (c : Fin p) :
    (vecB N D).ofLp (.y (τ, e), c) = (vecU N D τ e).ofLp c := by rw [← zY_ofLp, zY_vecB]
@[simp] theorem vecB_ofLp_w (τ : Fin T) (ik : AnchorPair N.anchorRange) (c : Fin p) :
    (vecB N D).ofLp (.w (τ, ik), c) =
      (vecQ N τ ik - (N.anchorStd τ ik.1 ik.2.1 ^ 2)⁻¹ • N.anchorPos τ ik.2.1).ofLp c := by
  rw [← zW_ofLp, zW_vecB]
@[simp] theorem vecB_ofLp_s (k : Fin (T - 1)) (i : V) (c : Fin p) :
    (vecB N D).ofLp (.s (k, i), c) = (vecV N k i).ofLp c := by rw [← zS_ofLp, zS_vecB]
end VecBSimp

/-- Constant anchor-position energy `(1 / 2) * ∑_{τ, ik} ‖a_k(τ)‖^2 / ς_{ik}(τ)^2`. -/
noncomputable def anchorConstEnergy [Fintype V] (N : DynLocNetwork V K p T) : ℝ :=
  (1 / 2 : ℝ) * ∑ τ : Fin T, ∑ ik : AnchorPair N.anchorRange,
    ‖N.anchorPos τ ik.2.1‖ ^ 2 / N.anchorStd τ ik.1 ik.2.1 ^ 2

/-- Definitional formula for `anchorConstEnergy`. -/
theorem anchorConstEnergy_def [Fintype V] (N : DynLocNetwork V K p T) :
    anchorConstEnergy N = (1 / 2 : ℝ) * ∑ τ : Fin T, ∑ ik : AnchorPair N.anchorRange,
      ‖N.anchorPos τ ik.2.1‖ ^ 2 / N.anchorStd τ ik.1 ik.2.1 ^ 2 := rfl

/-- Nonnegativity of `anchorConstEnergy`. -/
theorem anchorConstEnergy_nonneg [Fintype V] (N : DynLocNetwork V K p T) :
    0 ≤ anchorConstEnergy N :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Smooth quadratic cost `g(z) = (1 / 2) zᵀ M z - ⟪b, z⟫` of the stacked dynamic relaxation. -/
noncomputable def quadObj [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] (z : ZVec V N.anchorRange D p T) : ℝ :=
  (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (matM N D *ᵥ z.ofLp)) - ⟪vecB N D, z⟫_ℝ

/-- Euclidean gradient field `∇g(z) = M z - b` of `quadObj`. -/
noncomputable def quadGrad [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] (z : ZVec V N.anchorRange D p T) : ZVec V N.anchorRange D p T :=
  WithLp.toLp 2 (matM N D *ᵥ z.ofLp) - vecB N D

section QuadCalculus
variable [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]

/-- Definitional formula for `quadObj`. -/
theorem quadObj_def (z : ZVec V N.anchorRange D p T) :
    quadObj N D z = (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (matM N D *ᵥ z.ofLp)) - ⟪vecB N D, z⟫_ℝ := rfl

/-- Definitional formula for `quadGrad`. -/
theorem quadGrad_def (z : ZVec V N.anchorRange D p T) :
    quadGrad N D z = WithLp.toLp 2 (matM N D *ᵥ z.ofLp) - vecB N D := rfl

/-- Agent-position `x`-block of `quadGrad N D z`. -/
theorem zX_quadGrad (z : ZVec V N.anchorRange D p T) (τ : Fin T) (i : V) :
    zX (quadGrad N D z) τ i =
      (∑ e : Arc D, (nodeEdgeMat D e i / N.rangeStd τ e.1.1 e.1.2 ^ 2) •
          (zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e)) +
        (∑ k : {k : K // k ∈ N.anchorRange i},
          (N.anchorStd τ i k.1 ^ 2)⁻¹ • (zX z τ i - zW z τ ⟨i, k⟩)) +
        (∑ k : Fin (T - 1), (velStepMat T k τ / N.velStd k i ^ 2) •
          (zX z (stepCurr k) i - zX z (stepPrev k) i - zS z k i)) -
        ∑ k : {k : K // k ∈ N.anchorRange i},
          (N.anchorStd τ i k.1 ^ 2)⁻¹ • N.anchorPos τ k.1 := by
  rw [quadGrad_def, zX_sub, Pi.sub_apply, Pi.sub_apply, zX_matM_mulVec, zX_vecB]

/-- Node-node proxy `y`-block of `quadGrad N D z`. -/
theorem zY_quadGrad (z : ZVec V N.anchorRange D p T) (τ : Fin T) (e : Arc D) :
    zY (quadGrad N D z) τ e =
      -(N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ • (zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e) -
        vecU N D τ e := by
  rw [quadGrad_def, zY_sub, Pi.sub_apply, Pi.sub_apply, zY_matM_mulVec, zY_vecB]

/-- Node-anchor proxy `w`-block of `quadGrad N D z`. -/
theorem zW_quadGrad (z : ZVec V N.anchorRange D p T) (τ : Fin T)
    (ik : AnchorPair N.anchorRange) :
    zW (quadGrad N D z) τ ik =
      -(N.anchorStd τ ik.1 ik.2.1 ^ 2)⁻¹ • (zX z τ ik.1 - N.anchorPos τ ik.2.1 - zW z τ ik) -
        vecQ N τ ik := by
  rw [quadGrad_def, zW_sub, Pi.sub_apply, Pi.sub_apply, zW_matM_mulVec, zW_vecB]
  ext c; simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Velocity proxy `s`-block of `quadGrad N D z`. -/
theorem zS_quadGrad (z : ZVec V N.anchorRange D p T) (k : Fin (T - 1)) (i : V) :
    zS (quadGrad N D z) k i =
      -(N.velStd k i ^ 2)⁻¹ • (zX z (stepCurr k) i - zX z (stepPrev k) i - zS z k i) -
        vecV N k i := by
  rw [quadGrad_def, zS_sub, Pi.sub_apply, Pi.sub_apply, zS_matM_mulVec, zS_vecB]

/-- Exact algebraic equivalence `dynRelaxObj = quadObj ∘ mkZ + anchorConstEnergy`. -/
theorem dynRelaxObj_eq_quadObj_add (x : Fin T → V → EuclideanSpace ℝ (Fin p))
    (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    dynRelaxObj N D x y w s = quadObj N D (mkZ D x y w s) + anchorConstEnergy N := by
  classical
  have hb1 : ⟪vecB1 N D, mkZ D x y w s⟫_ℝ =
      ∑ τ : Fin T, ∑ ik : AnchorPair N.anchorRange,
        ⟪N.anchorPos τ ik.2.1, x τ ik.1 - w τ ik⟫_ℝ / N.anchorStd τ ik.1 ik.2.1 ^ 2 := by
    rw [vecB1_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    simp only [dotProduct, Fintype.sum_prod_type, sigA_mulVec_apply, vecAlpha_ofLp,
      blkB2_mulVec_mkZ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun ik _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb2 : ⟪vecB2 N D, mkZ D x y w s⟫_ℝ = -dynAngObj N D y w +
      ∑ k : Fin (T - 1), ∑ i : V,
        N.velConc k i * ⟪N.velDir k i, (N.velSpeed k i * N.deltaT)⁻¹ • s k i⟫_ℝ := by
    rw [vecB2_def, inner_mkZ, dynAngObj_eq_sum]
    simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, zero_add, neg_neg]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [vecU_def]
      by_cases h : N.bearingGraph.Adj e.1.1 e.1.2
      · simp only [h, ↓reduceIte, real_inner_smul_left, real_inner_smul_right]; ring
      · simp [h]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ik _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [vecQ_def]
      by_cases h : ik.2.1 ∈ N.anchorBearing ik.1
      · simp only [h, ↓reduceIte, real_inner_smul_left, real_inner_smul_right]; ring
      · simp [h]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vecV_def, real_inner_smul_left, real_inner_smul_right]; ring
  have hanc : (∑ ik : AnchorPair N.anchorRange, ∑ τ : Fin T,
        ‖x τ ik.1 - N.anchorPos τ ik.2.1 - w τ ik‖ ^ 2 / (2 * N.anchorStd τ ik.1 ik.2.1 ^ 2)) =
      (1 / 2 : ℝ) * (∑ τ : Fin T, ∑ ik : AnchorPair N.anchorRange,
          ‖x τ ik.1 - w τ ik‖ ^ 2 / N.anchorStd τ ik.1 ik.2.1 ^ 2) -
        ⟪vecB1 N D, mkZ D x y w s⟫_ℝ + anchorConstEnergy N := by
    rw [Finset.sum_comm, hb1, anchorConstEnergy_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ik _ ↦ ?_
    have hsub : x τ ik.1 - N.anchorPos τ ik.2.1 - w τ ik =
        (x τ ik.1 - w τ ik) - N.anchorPos τ ik.2.1 := by abel
    rw [hsub, norm_sub_sq_real, real_inner_comm (x τ ik.1 - w τ ik) (N.anchorPos τ ik.2.1)]
    ring
  have hnode : (∑ e : Arc D, ∑ τ : Fin T,
        ‖x τ e.1.1 - x τ e.1.2 - y τ e‖ ^ 2 / (2 * N.rangeStd τ e.1.1 e.1.2 ^ 2)) =
      (1 / 2 : ℝ) * ∑ τ : Fin T, ∑ e : Arc D,
        ‖x τ e.1.1 - x τ e.1.2 - y τ e‖ ^ 2 / N.rangeStd τ e.1.1 e.1.2 ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvel : (∑ k : Fin (T - 1), ∑ i : V,
        ‖x (stepCurr k) i - x (stepPrev k) i - s k i‖ ^ 2 / (2 * N.velStd k i ^ 2)) =
      (1 / 2 : ℝ) * ∑ k : Fin (T - 1), ∑ i : V,
        ‖x (stepCurr k) i - x (stepPrev k) i - s k i‖ ^ 2 / N.velStd k i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [dynRelaxObj_def, dynDistObj_eq_sum, dynVelObj_def, quadObj_def, dotProduct_matM_mulVec,
    vecB_def, inner_add_left, hb2]
  simp only [zX_mkZ, zY_mkZ, zW_mkZ, zS_mkZ]
  linarith [hanc, hnode, hvel]

/-- Exact second-order Taylor identity for `quadObj`. -/
theorem quadObj_add_inner_add (z z' : ZVec V N.anchorRange D p T) :
    quadObj N D z' = quadObj N D z + ⟪quadGrad N D z, z' - z⟫_ℝ +
      (1 / 2 : ℝ) * ((z' - z).ofLp ⬝ᵥ (matM N D *ᵥ (z' - z).ofLp)) := by
  set M := matM N D; set u := z.ofLp; set h := (z' - z).ofLp
  have hz' : z'.ofLp = u + h := by ext q; simp [u, h]
  have hsym : u ⬝ᵥ (M *ᵥ h) = h ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (matM_isSymm N D).eq,
      dotProduct_comm]
  have hquad : z'.ofLp ⬝ᵥ (M *ᵥ z'.ofLp) =
      u ⬝ᵥ (M *ᵥ u) + 2 * (h ⬝ᵥ (M *ᵥ u)) + h ⬝ᵥ (M *ᵥ h) := by
    rw [hz', Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]; ring
  have hgrad : ⟪quadGrad N D z, z' - z⟫_ℝ =
      h ⬝ᵥ (M *ᵥ u) - ⟪vecB N D, z'⟫_ℝ + ⟪vecB N D, z⟫_ℝ := by
    rw [quadGrad_def, inner_sub_left, inner_sub_right (vecB N D),
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    dsimp [u, h, M]; ring
  rw [quadObj_def, quadObj_def]; dsimp [M] at hquad hgrad; linarith

/-- First-order supporting-hyperplane inequality for `quadObj`. -/
theorem quadObj_add_inner_le (z z' : ZVec V N.anchorRange D p T) :
    quadObj N D z + ⟪quadGrad N D z, z' - z⟫_ℝ ≤ quadObj N D z' := by
  linarith [quadObj_add_inner_add N D z z', dotProduct_matM_mulVec_nonneg N D (z' - z).ofLp]

/-- Global convexity of `quadObj` on `ZVec`. -/
theorem convexOn_quadObj : ConvexOn ℝ Set.univ (quadObj N D) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  set w := a • z₁ + b • z₂
  have h1 := quadObj_add_inner_le N D w z₁; have h2 := quadObj_add_inner_le N D w z₂
  have hw : a • (z₁ - w) + b • (z₂ - w) = 0 := by
    calc a • (z₁ - w) + b • (z₂ - w) = (a • z₁ + b • z₂) - (a + b) • w := by module
      _ = w - (1 : ℝ) • w := by rw [hab]
      _ = 0 := by simp
  have hin : a * ⟪quadGrad N D w, z₁ - w⟫_ℝ + b * ⟪quadGrad N D w, z₂ - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hw, inner_zero_right]
  have hcomb : (a + b) * quadObj N D w ≤ a * quadObj N D z₁ + b * quadObj N D z₂ := by
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  simpa [w, hab] using hcomb

/-- Fréchet differentiability of `quadObj` with Riesz gradient `quadGrad N D z`. -/
theorem hasFDerivAt_quadObj (z : ZVec V N.anchorRange D p T) :
    HasFDerivAt (quadObj N D) (innerSL ℝ (quadGrad N D z)) z := by
  classical
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K := (1 / 2 : ℝ) * ‖matM N D‖ + 1
  have hK : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ZVec V N.anchorRange D p T) (div_pos hc hK)]
    with h hh
  have hnorm_lt : ‖h‖ < c / K := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hdiff : quadObj N D (z + h) - quadObj N D z - (innerSL ℝ (quadGrad N D z)) h =
      (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (matM N D *ᵥ h.ofLp)) := by
    have ht := quadObj_add_inner_add N D z (z + h)
    simp only [add_sub_cancel_left] at ht; simp only [innerSL_apply_apply]; linarith
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hdot : |h.ofLp ⬝ᵥ (matM N D *ᵥ h.ofLp)| ≤ ‖matM N D‖ * ‖h‖ * ‖h‖ := by
    rw [show h.ofLp ⬝ᵥ (matM N D *ᵥ h.ofLp) = ⟪WithLp.toLp 2 (matM N D *ᵥ h.ofLp), h⟫_ℝ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mulVec (matM N D) h) (norm_nonneg h))
  have hle1 : (1 / 2 : ℝ) * |h.ofLp ⬝ᵥ (matM N D *ᵥ h.ofLp)| ≤ K * ‖h‖ * ‖h‖ := by
    dsimp [K]; nlinarith [norm_nonneg h]
  exact hle1.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀' hK).mp hnorm_lt.le) (norm_nonneg h))

/-- Hilbert gradient derivative `HasGradientAt` for `quadObj`. -/
theorem hasGradientAt_quadObj (z : ZVec V N.anchorRange D p T) :
    HasGradientAt (quadObj N D) (quadGrad N D z) z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_quadObj N D z)

/-- Coordinate-free `L`-smoothness of `quadObj` from any operator bound `‖M u‖ ≤ L * ‖u‖`. -/
theorem hasLipschitzGrad_quadObj_of_le {L : ℝ} (hL : 0 ≤ L)
    (hM : ∀ u : ZVec V N.anchorRange D p T,
      ‖WithLp.toLp 2 (matM N D *ᵥ u.ofLp)‖ ≤ L * ‖u‖) :
    TauCeti.HasLipschitzGrad L (quadObj N D) (quadGrad N D) := by
  refine ⟨hL, hasFDerivAt_quadObj N D, fun z₁ z₂ ↦ ?_⟩
  have hdiff : quadGrad N D z₁ - quadGrad N D z₂ =
      WithLp.toLp 2 (matM N D *ᵥ (z₁ - z₂).ofLp) := by
    ext q
    simp only [quadGrad_def, WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  rw [hdiff]; exact hM (z₁ - z₂)
end QuadCalculus

/-- Representation of `quadGrad` via `Matrix.toEuclideanLin`. -/
theorem quadGrad_eq_toEuclideanLin [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    (z : ZVec V N.anchorRange D p T) :
    quadGrad N D z = (matM N D).toEuclideanLin z - vecB N D := by
  rw [quadGrad_def, Matrix.toLpLin_apply 2 2 (matM N D) z]

/-- Representation of `quadObj` via `Matrix.toEuclideanLin`. -/
theorem quadObj_eq_toEuclideanLin [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    (z : ZVec V N.anchorRange D p T) :
    quadObj N D z = (1 / 2 : ℝ) * ⟪z, (matM N D).toEuclideanLin z⟫_ℝ - ⟪vecB N D, z⟫_ℝ := by
  rw [quadObj_def, Matrix.toLpLin_apply 2 2 (matM N D) z,
    EuclideanSpace.inner_eq_star_dotProduct z, star_trivial,
    dotProduct_comm (matM N D *ᵥ z.ofLp) z.ofLp]

/-- Canonical `‖matM N D‖`-smoothness of `quadObj` with respect to the L2 operator norm. -/
theorem hasLipschitzGrad_quadObj [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    TauCeti.HasLipschitzGrad ‖matM N D‖ (quadObj N D) (quadGrad N D) :=
  hasLipschitzGrad_quadObj_of_le N D (norm_nonneg (matM N D))
    (fun u ↦ Matrix.l2_opNorm_mulVec (matM N D) u)

end QuadraticObjective

/-! ### Closed-ball constraint set `dynConstraintSet`, indicator, and projection `dynProj` -/

section ConstraintAndProjection

variable {V K : Type*} {p T : ℕ}

/-- Stacked feasible set `mathcal{Z} = {z | IsDynFeasible N D (zY z) (zW z) (zS z)}`. -/
def dynConstraintSet (N : DynLocNetwork V K p T) (D : Digraph V) :
    Set (ZVec V N.anchorRange D p T) :=
  {z | IsDynFeasible N D (zY z) (zW z) (zS z)}

/-- Definitional formula for `dynConstraintSet`. -/
theorem dynConstraintSet_def (N : DynLocNetwork V K p T) (D : Digraph V) :
    dynConstraintSet N D = {z | IsDynFeasible N D (zY z) (zW z) (zS z)} := rfl

@[simp] theorem mem_dynConstraintSet_iff {N : DynLocNetwork V K p T} {D : Digraph V}
    {z : ZVec V N.anchorRange D p T} :
    z ∈ dynConstraintSet N D ↔ IsDynFeasible N D (zY z) (zW z) (zS z) := Iff.rfl

theorem mem_dynConstraintSet_mkZ_iff {N : DynLocNetwork V K p T} {D : Digraph V}
    {x : Fin T → V → EuclideanSpace ℝ (Fin p)} {y : Fin T → Arc D → EuclideanSpace ℝ (Fin p)}
    {w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)}
    {s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)} :
    mkZ D x y w s ∈ dynConstraintSet N D ↔ IsDynFeasible N D y w s := by simp

/-- When `D` orients `N.rangeGraph`, the origin belongs to `dynConstraintSet N D`. -/
theorem zero_mem_dynConstraintSet (N : DynLocNetwork V K p T) {D : Digraph V}
    (hD : D.IsOrientationOf N.rangeGraph) :
    (0 : ZVec V N.anchorRange D p T) ∈ dynConstraintSet N D := by
  rw [mem_dynConstraintSet_iff, isDynFeasible_iff]
  exact ⟨fun τ e ↦ by simpa using N.distMeas_nonneg τ (e.graph_adj_of_isOrientationOf hD),
    fun τ ik ↦ by simpa using N.anchorDistMeas_nonneg τ ik.mem,
    fun k i ↦ by simpa using mul_nonneg (N.velSpeed_nonneg k i) N.deltaT_pos.le⟩

/-- Nonemptiness of `dynConstraintSet N D` when `D` orients `N.rangeGraph`. -/
theorem nonempty_dynConstraintSet (N : DynLocNetwork V K p T) {D : Digraph V}
    (hD : D.IsOrientationOf N.rangeGraph) : (dynConstraintSet N D).Nonempty :=
  ⟨0, zero_mem_dynConstraintSet N hD⟩

/-- Closedness of `dynConstraintSet N D` in `ZVec`. -/
theorem isClosed_dynConstraintSet (N : DynLocNetwork V K p T) (D : Digraph V) :
    IsClosed (dynConstraintSet N D) := by
  have heq : dynConstraintSet N D =
      (⋂ (τ : Fin T) (e : Arc D), {z | ‖zY z τ e‖ ≤ N.distMeas τ e.1.1 e.1.2}) ∩
        (⋂ (τ : Fin T) (ik : AnchorPair N.anchorRange),
          {z | ‖zW z τ ik‖ ≤ N.anchorDistMeas τ ik.1 ik.2.1}) ∩
        (⋂ (k : Fin (T - 1)) (i : V), {z | ‖zS z k i‖ ≤ N.velSpeed k i * N.deltaT}) := by
    ext z; simp [isDynFeasible_iff, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun τ ↦ isClosed_iInter fun e ↦
      isClosed_le (continuous_zY τ e).norm continuous_const).inter
    (isClosed_iInter fun τ ↦ isClosed_iInter fun ik ↦
      isClosed_le (continuous_zW τ ik).norm continuous_const)).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun i ↦
      isClosed_le (continuous_zS k i).norm continuous_const)

/-- Convexity of `dynConstraintSet N D`. -/
theorem convex_dynConstraintSet (N : DynLocNetwork V K p T) (D : Digraph V) :
    Convex ℝ (dynConstraintSet N D) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_dynConstraintSet_iff, isDynFeasible_iff] at hz₁ hz₂ ⊢
  simp only [zY_add, zY_smul, zW_add, zW_smul, zS_add, zS_smul, Pi.add_apply, Pi.smul_apply]
  have hnorm {u v : EuclideanSpace ℝ (Fin p)} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
      ‖a • u + b • v‖ ≤ r :=
    (norm_add_le _ _).trans <| by
      rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
      calc a * ‖u‖ + b * ‖v‖ ≤ a * r + b * r :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
        _ = (a + b) * r := by ring
        _ = r := by rw [hab, one_mul]
  exact ⟨fun τ e ↦ hnorm (hz₁.1 τ e) (hz₂.1 τ e),
    fun τ ik ↦ hnorm (hz₁.2.1 τ ik) (hz₂.2.1 τ ik),
    fun k i ↦ hnorm (hz₁.2.2 k i) (hz₂.2.2 k i)⟩

/-- Properness of `erealIndicator (dynConstraintSet N D)` when `D` orients `N.rangeGraph`. -/
theorem isProper_erealIndicator_dynConstraintSet (N : DynLocNetwork V K p T) {D : Digraph V}
    (hD : D.IsOrientationOf N.rangeGraph) :
    TauCeti.IsProper (TauCeti.erealIndicator (dynConstraintSet N D)) :=
  TauCeti.isProper_erealIndicator_iff.mpr (nonempty_dynConstraintSet N hD)

/-- Convexity of the real epigraph of `erealIndicator (dynConstraintSet N D)`. -/
theorem convex_epigraph_erealIndicator_dynConstraintSet (N : DynLocNetwork V K p T)
    (D : Digraph V) :
    Convex ℝ {q : ZVec V N.anchorRange D p T × ℝ |
      TauCeti.erealIndicator (dynConstraintSet N D) q.1 ≤ q.2} :=
  TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_dynConstraintSet N D)

/-- Lower semicontinuity of `erealIndicator (dynConstraintSet N D)`. -/
theorem lowerSemicontinuous_erealIndicator_dynConstraintSet (N : DynLocNetwork V K p T)
    (D : Digraph V) : LowerSemicontinuous (TauCeti.erealIndicator (dynConstraintSet N D)) :=
  TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr (isClosed_dynConstraintSet N D)

/-- Blockwise Euclidean projection `P_{\mathcal{Z}}(z)` onto `dynConstraintSet N D`. -/
noncomputable def dynProj (N : DynLocNetwork V K p T) (D : Digraph V)
    (z : ZVec V N.anchorRange D p T) : ZVec V N.anchorRange D p T :=
  mkZ D (zX z)
    (fun τ e ↦ TauCeti.projClosedBall 0 (N.distMeas τ e.1.1 e.1.2) (zY z τ e))
    (fun τ ik ↦ TauCeti.projClosedBall 0 (N.anchorDistMeas τ ik.1 ik.2.1) (zW z τ ik))
    (fun k i ↦ TauCeti.projClosedBall 0 (N.velSpeed k i * N.deltaT) (zS z k i))

/-- Definitional formula for `dynProj`. -/
theorem dynProj_def (N : DynLocNetwork V K p T) (D : Digraph V)
    (z : ZVec V N.anchorRange D p T) :
    dynProj N D z = mkZ D (zX z)
      (fun τ e ↦ TauCeti.projClosedBall 0 (N.distMeas τ e.1.1 e.1.2) (zY z τ e))
      (fun τ ik ↦ TauCeti.projClosedBall 0 (N.anchorDistMeas τ ik.1 ik.2.1) (zW z τ ik))
      (fun k i ↦ TauCeti.projClosedBall 0 (N.velSpeed k i * N.deltaT) (zS z k i)) := rfl

@[simp] theorem zX_dynProj (N : DynLocNetwork V K p T) (D : Digraph V)
    (z : ZVec V N.anchorRange D p T) : zX (dynProj N D z) = zX z := by rw [dynProj_def, zX_mkZ]
@[simp] theorem zY_dynProj (N : DynLocNetwork V K p T) (D : Digraph V)
    (z : ZVec V N.anchorRange D p T) (τ : Fin T) (e : Arc D) :
    zY (dynProj N D z) τ e =
      TauCeti.projClosedBall 0 (N.distMeas τ e.1.1 e.1.2) (zY z τ e) := by
  rw [dynProj_def, zY_mkZ]
@[simp] theorem zW_dynProj (N : DynLocNetwork V K p T) (D : Digraph V)
    (z : ZVec V N.anchorRange D p T) (τ : Fin T) (ik : AnchorPair N.anchorRange) :
    zW (dynProj N D z) τ ik =
      TauCeti.projClosedBall 0 (N.anchorDistMeas τ ik.1 ik.2.1) (zW z τ ik) := by
  rw [dynProj_def, zW_mkZ]
@[simp] theorem zS_dynProj (N : DynLocNetwork V K p T) (D : Digraph V)
    (z : ZVec V N.anchorRange D p T) (k : Fin (T - 1)) (i : V) :
    zS (dynProj N D z) k i =
      TauCeti.projClosedBall 0 (N.velSpeed k i * N.deltaT) (zS z k i) := by
  rw [dynProj_def, zS_mkZ]

/-- Action of `dynProj` on an assembled vector `mkZ D x y w s`. -/
theorem dynProj_mkZ (N : DynLocNetwork V K p T) (D : Digraph V)
    (x : Fin T → V → EuclideanSpace ℝ (Fin p)) (y : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
    (w : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
    (s : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)) :
    dynProj N D (mkZ D x y w s) = mkZ D x
      (fun τ e ↦ TauCeti.projClosedBall 0 (N.distMeas τ e.1.1 e.1.2) (y τ e))
      (fun τ ik ↦ TauCeti.projClosedBall 0 (N.anchorDistMeas τ ik.1 ik.2.1) (w τ ik))
      (fun k i ↦ TauCeti.projClosedBall 0 (N.velSpeed k i * N.deltaT) (s k i)) := by
  rw [dynProj_def, zX_mkZ, zY_mkZ, zW_mkZ, zS_mkZ]

/-- When `D` orients `N.rangeGraph`, `dynProj N D z` lies in `dynConstraintSet N D`. -/
theorem dynProj_mem (N : DynLocNetwork V K p T) {D : Digraph V}
    (hD : D.IsOrientationOf N.rangeGraph) (z : ZVec V N.anchorRange D p T) :
    dynProj N D z ∈ dynConstraintSet N D := by
  rw [mem_dynConstraintSet_iff, isDynFeasible_iff]
  refine ⟨fun τ e ↦ ?_, fun τ ik ↦ ?_, fun k i ↦ ?_⟩
  · rw [zY_dynProj, ← sub_zero (TauCeti.projClosedBall 0 _ (zY z τ e))]
    exact TauCeti.norm_projClosedBall_sub_le
      (N.distMeas_nonneg τ (e.graph_adj_of_isOrientationOf hD)) _
  · rw [zW_dynProj, ← sub_zero (TauCeti.projClosedBall 0 _ (zW z τ ik))]
    exact TauCeti.norm_projClosedBall_sub_le (N.anchorDistMeas_nonneg τ ik.mem) _
  · rw [zS_dynProj, ← sub_zero (TauCeti.projClosedBall 0 _ (zS z k i))]
    exact TauCeti.norm_projClosedBall_sub_le
      (mul_nonneg (N.velSpeed_nonneg k i) N.deltaT_pos.le) _

/-- Every feasible point `z ∈ dynConstraintSet N D` is fixed by `dynProj N D`. -/
theorem dynProj_eq_self_of_mem {N : DynLocNetwork V K p T} {D : Digraph V}
    {z : ZVec V N.anchorRange D p T} (hz : z ∈ dynConstraintSet N D) : dynProj N D z = z := by
  rw [mem_dynConstraintSet_iff, isDynFeasible_iff] at hz
  refine zVec_ext_blocks (by simp) (funext fun τ ↦ funext fun e ↦ ?_)
    (funext fun τ ↦ funext fun ik ↦ ?_) (funext fun k ↦ funext fun i ↦ ?_)
  · rw [zY_dynProj]; exact TauCeti.projClosedBall_of_norm_sub_le (by simpa using hz.1 τ e)
  · rw [zW_dynProj]; exact TauCeti.projClosedBall_of_norm_sub_le (by simpa using hz.2.1 τ ik)
  · rw [zS_dynProj]; exact TauCeti.projClosedBall_of_norm_sub_le (by simpa using hz.2.2 k i)

/-- Variational inequality characterizing `dynProj`: for all `z' ∈ dynConstraintSet N D`,
`⟪z - dynProj N D z, z' - dynProj N D z⟫_ℝ ≤ 0`. -/
theorem inner_sub_dynProj_nonpos [Fintype V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] (z : ZVec V N.anchorRange D p T) {z' : ZVec V N.anchorRange D p T}
    (hz' : z' ∈ dynConstraintSet N D) : ⟪z - dynProj N D z, z' - dynProj N D z⟫_ℝ ≤ 0 := by
  rw [mem_dynConstraintSet_iff, isDynFeasible_iff] at hz'
  rw [inner_zVec]
  have hx : ∑ τ : Fin T, ∑ i : V,
      ⟪zX (z - dynProj N D z) τ i, zX (z' - dynProj N D z) τ i⟫_ℝ = 0 := by simp
  have hy : ∑ τ : Fin T, ∑ e : Arc D,
      ⟪zY (z - dynProj N D z) τ e, zY (z' - dynProj N D z) τ e⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun τ _ ↦ Finset.sum_nonpos fun e _ ↦ by
      rw [zY_sub, Pi.sub_apply, Pi.sub_apply, zY_sub, Pi.sub_apply, Pi.sub_apply, zY_dynProj]
      exact TauCeti.inner_sub_projClosedBall_nonpos 0 (N.distMeas τ e.1.1 e.1.2) (zY z τ e)
        (mem_closedBall_zero_iff.mpr (hz'.1 τ e))
  have hw : ∑ τ : Fin T, ∑ ik : AnchorPair N.anchorRange,
      ⟪zW (z - dynProj N D z) τ ik, zW (z' - dynProj N D z) τ ik⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun τ _ ↦ Finset.sum_nonpos fun ik _ ↦ by
      rw [zW_sub, Pi.sub_apply, Pi.sub_apply, zW_sub, Pi.sub_apply, Pi.sub_apply, zW_dynProj]
      exact TauCeti.inner_sub_projClosedBall_nonpos 0 (N.anchorDistMeas τ ik.1 ik.2.1)
        (zW z τ ik) (mem_closedBall_zero_iff.mpr (hz'.2.1 τ ik))
  have hs : ∑ k : Fin (T - 1), ∑ i : V,
      ⟪zS (z - dynProj N D z) k i, zS (z' - dynProj N D z) k i⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun i _ ↦ by
      rw [zS_sub, Pi.sub_apply, Pi.sub_apply, zS_sub, Pi.sub_apply, Pi.sub_apply, zS_dynProj]
      exact TauCeti.inner_sub_projClosedBall_nonpos 0 (N.velSpeed k i * N.deltaT) (zS z k i)
        (mem_closedBall_zero_iff.mpr (hz'.2.2 k i))
  linarith

/-- For `0 < γ` and `D` orienting `N.rangeGraph`, the Hilbert proximal operator of
`erealIndicator (dynConstraintSet N D)` equals `dynProj N D`. -/
theorem proximalMap_erealIndicator_dynConstraintSet_eq_dynProj [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) {γ : ℝ≥0} (hγ : 0 < γ)
    (z : ZVec V N.anchorRange D p T) :
    TauCeti.proximalMap (TauCeti.erealIndicator (dynConstraintSet N D)) γ z = dynProj N D z := by
  have hprop := isProper_erealIndicator_dynConstraintSet N hD
  have hconv := convex_epigraph_erealIndicator_dynConstraintSet N D
  have hlsc := lowerSemicontinuous_erealIndicator_dynConstraintSet N D
  refine ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hγ).mpr ?_).symm
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z'
  by_cases hz' : z' ∈ dynConstraintSet N D
  · rw [TauCeti.erealIndicator_of_mem (dynProj_mem N hD z), TauCeti.erealIndicator_of_mem hz',
      zero_add, zero_add, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, dist_eq_norm,
      EReal.coe_le_coe_iff]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    set q := dynProj N D z
    have hexp : ‖z - z'‖ ^ 2 = ‖z - q‖ ^ 2 + 2 * ⟪z - q, q - z'⟫_ℝ + ‖q - z'‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (z - q) (q - z')
    have hvi : 0 ≤ ⟪z - q, q - z'⟫_ℝ := by
      have hnp := inner_sub_dynProj_nonpos N D z hz'
      rw [show z' - q = -(q - z') by abel, inner_neg_right] at hnp
      linarith
    nlinarith [sq_nonneg ‖q - z'‖]
  · rw [TauCeti.erealIndicator_of_notMem hz',
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top

end ConstraintAndProjection

end Papers.arxiv_2304_05988
