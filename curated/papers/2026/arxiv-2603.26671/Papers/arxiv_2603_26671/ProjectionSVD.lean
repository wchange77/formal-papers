module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anika Singh, Aayush Dhaulakhandi, Varun
   Chopade, Likhith Malipati, David Martinez, Kevin Zhu, "Mitigating Forgetting in Continual
   Learning with Selective Gradient Projection", arXiv:2603.26671 (v1),
   https://arxiv.org/abs/2603.26671v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2603_26671.Interference

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Balancing
import TauCeti.Analysis.Calculus.Gradient

/-!
# Equality-Constrained Gradient Projection via KKT Conditions and Thin SVD

Formalization of Appendix C.1 ("Minimizing Gradient Interference Risk" and "SVD expression") of
Singh et al., "Mitigating Forgetting in Continual Learning with Selective Gradient Projection"
(`arXiv:2603.26671v1`), proved under standard Lean axioms.

Given a matrix `G : Matrix (Fin d) (Fin k) ℝ` whose columns represent `k` stored gradient
directions in `ℝ^d` and a current task gradient `g_t : EuclideanSpace ℝ (Fin d)`, this module
establishes:
1. Equivalence between membership in the orthogonal complement `(colSubmodule G)ᗮ`, the matrix
   constraint `Gᵀ *ᵥ u.ofLp = 0`, and columnwise orthogonality, together with the Moore–Penrose
   projector formulas `(1 - G * G.pinv)` and `(1 - G * (Gᵀ * G).pinv * Gᵀ)`.
2. Exact gradient, Karush–Kuhn–Tucker stationarity and primal feasibility conditions, the
   Moore–Penrose multiplier `mpMultiplier G g_t = ((Gᵀ * G).pinv * Gᵀ).toEuclideanLin g_t`,
   characterization of all KKT pairs `(u, lam)`, and equivalence with global primal optimality
   for the canonical quadratic program `Optimization.IsQPPrimalOpt`.
3. Thin singular value decomposition identities `Gᵀ * G = V_r Σ_r^2 V_rᵀ`,
   `(Gᵀ * G).pinv = V_r Σ_r^{-2} V_rᵀ`, `G * (Gᵀ * G).pinv * Gᵀ = U_r U_rᵀ`, and
   `orthComplProj (colSubmodule G) g_t = (1 - U_r * U_rᵀ).toEuclideanLin g_t` for any compact SVD
   with positive singular values, hence unconditionally at rank `r = G.rank`.
4. Concrete witnesses in `ℝ^3` verifying both full-column-rank and rank-deficient regimes.

## Main declarations

* `Papers.arxiv_2603_26671.colSubmodule`: column subspace `LinearMap.range G.toEuclideanLin`
  spanned by the columns of `G`, with orthogonal-complement and Moore–Penrose projector bridges
  `mem_colSubmodule_orthogonal_iff`, `orthComplProj_colSubmodule_eq_pinv`, and
  `orthComplProj_colSubmodule_eq_normal_pinv`.
* `Papers.arxiv_2603_26671.eqProjLagrangian`, `hasGradientAt_eqProjLagrangian`, `IsEqProjKKT`,
  `mpMultiplier`: Lagrangian, Fréchet gradient, KKT system, and canonical Moore–Penrose multiplier.
* `Papers.arxiv_2603_26671.normal_eq_mpMultiplier`, `isEqProjKKT_mpMultiplier`,
  `isEqProjKKT_iff_eq_orthComplProj`, `orthComplProj_isQPPrimalOpt`: normal-equation solution,
  KKT characterization, and unique primal optimality in `Optimization.IsQPPrimalOpt`.
* `Papers.arxiv_2603_26671.transpose_mul_self_eq_of_isCompactSVD`,
  `pinv_transpose_mul_self_of_isCompactSVD`, `proj_eq_leftSingular_mul_transpose_of_isCompactSVD`,
  `orthComplProj_eq_leftSingular_of_isCompactSVD`, `exists_rank_leftSingular_orthComplProj`:
  thin SVD Gram, pseudoinverse, and left-singular projector formulas.
* `Papers.arxiv_2603_26671.exists_kkt_svd_witness_fin3`,
  `exists_rank_deficient_kkt_svd_witness_fin3`: concrete `3 × 2` witnesses.

## Source correspondence

* Appendix C.1, constrained problem & Lagrangian (`acl_latex.tex:1113-1122`):
  `colSubmodule`, `mem_colSubmodule_orthogonal_iff`, `eqProjLagrangian`.
* Appendix C.1, KKT stationarity, primal feasibility & Moore–Penrose multiplier
  (`acl_latex.tex:1123-1150`): `hasGradientAt_eqProjLagrangian`, `IsEqProjKKT`, `mpMultiplier`,
  `normal_eq_mpMultiplier`, `isEqProjKKT_mpMultiplier`, `isEqProjKKT_iff_eq_orthComplProj`,
  `orthComplProj_colSubmodule_eq_normal_pinv`, `orthComplProj_isQPPrimalOpt`.
* Appendix C.1, SVD expression (`acl_latex.tex:1151-1172`):
  `transpose_mul_self_eq_of_isCompactSVD`, `pinv_transpose_mul_self_of_isCompactSVD`,
  `proj_eq_leftSingular_mul_transpose_of_isCompactSVD`,
  `orthComplProj_eq_leftSingular_of_isCompactSVD`, `exists_rank_leftSingular_orthComplProj`.

## Formalization Notes

* In `acl_latex.tex:1135-1136`, the implication `G^T g_t = G^T G λ => λ* = (G^T G)^† G^T g_t`
  selects one canonical multiplier (the minimum-norm Moore–Penrose solution); when `G` does not
  have full column rank, `G^T G` has a nontrivial kernel so KKT multipliers are not unique,
  although every KKT multiplier produces the same unique optimal update `u* = (I - P_S) g_t`
  (formalized in `isEqProjKKT_iff_eq_orthComplProj` and
  `exists_rank_deficient_kkt_svd_witness_fin3`).
-/

public section

namespace Papers.arxiv_2603_26671

open scoped ComplexOrder Gradient InnerProductSpace Matrix

/-! ### Column Subspace, Transpose Constraints, and Moore–Penrose Projector -/

section ColumnSubmodule

variable {d k : ℕ}

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  ext i
  simp

private lemma inner_toEuclideanLin_transpose_right (G : Matrix (Fin d) (Fin k) ℝ)
    (lam : EuclideanSpace ℝ (Fin k)) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪lam, Gᵀ.toEuclideanLin u⟫_ℝ = ⟪G.toEuclideanLin lam, u⟫_ℝ := by
  have hct : Gᵀ = Gᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial G).symm
  rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Column subspace `S = range(G)` in `EuclideanSpace ℝ (Fin d)` generated by a stored-gradient
matrix `G : Matrix (Fin d) (Fin k) ℝ`. -/
noncomputable def colSubmodule (G : Matrix (Fin d) (Fin k) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.range G.toEuclideanLin

/-- Definitional expansion of `colSubmodule`. -/
theorem colSubmodule_def (G : Matrix (Fin d) (Fin k) ℝ) :
    colSubmodule G = LinearMap.range G.toEuclideanLin := by
  rfl

@[simp, grind =]
theorem mem_colSubmodule_iff {G : Matrix (Fin d) (Fin k) ℝ}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ colSubmodule G ↔ ∃ w : EuclideanSpace ℝ (Fin k), G.toEuclideanLin w = v := by
  rfl

/-- `colSubmodule G` equals the linear span of the `k` column vectors of `G` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem colSubmodule_eq_span_cols (G : Matrix (Fin d) (Fin k) ℝ) :
    colSubmodule G =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ WithLp.toLp 2 (fun i ↦ G i j)) := by
  apply le_antisymm
  · rw [colSubmodule_def]
    rintro _ ⟨w, rfl⟩
    have hw : G.toEuclideanLin w =
        ∑ j : Fin k, w.ofLp j • WithLp.toLp 2 (fun i ↦ G i j) := by
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_colSubmodule_iff]
    refine ⟨EuclideanSpace.single j 1, ?_⟩
    ext i
    simp [Matrix.toLpLin_apply]

private lemma transpose_mulVec_apply_eq_inner_col (G : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    (Gᵀ *ᵥ u.ofLp) j = ⟪WithLp.toLp 2 (fun i ↦ G i j), u⟫_ℝ := by
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- A vector `u` belongs to `(colSubmodule G)ᗮ` if and only if `Gᵀ.toEuclideanLin u = 0`. -/
theorem mem_colSubmodule_orthogonal_iff_toEuclideanLin (G : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ (colSubmodule G)ᗮ ↔ Gᵀ.toEuclideanLin u = 0 := by
  rw [colSubmodule_def, Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · have h0 : ⟪Gᵀ.toEuclideanLin u, Gᵀ.toEuclideanLin u⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_transpose_right]
      exact h _ ⟨Gᵀ.toEuclideanLin u, rfl⟩
    exact inner_self_eq_zero.mp h0
  · rcases hw with ⟨x, rfl⟩
    rw [← inner_toEuclideanLin_transpose_right, h, inner_zero_right]

/-- Orthogonal-complement characterization via the matrix equality constraint `Gᵀ *ᵥ u.ofLp = 0`. -/
theorem mem_colSubmodule_orthogonal_iff (G : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ (colSubmodule G)ᗮ ↔ Gᵀ *ᵥ u.ofLp = 0 := by
  rw [mem_colSubmodule_orthogonal_iff_toEuclideanLin]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp j) h
    simpa [Matrix.toLpLin_apply] using hj
  · ext j
    simpa [Matrix.toLpLin_apply] using congrFun h j

/-- Columnwise inner-product characterization of membership in `(colSubmodule G)ᗮ`. -/
theorem mem_colSubmodule_orthogonal_iff_inner_col (G : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ (colSubmodule G)ᗮ ↔
      ∀ j : Fin k, ⟪WithLp.toLp 2 (fun i ↦ G i j), u⟫_ℝ = 0 := by
  rw [mem_colSubmodule_orthogonal_iff, funext_iff]
  simp [transpose_mulVec_apply_eq_inner_col]

/-- Normal-equation projector identity over `ℝ`: `G * (Gᵀ * G).pinv * Gᵀ = G * G.pinv`. -/
theorem mul_pinv_transpose_mul_self_mul_transpose (G : Matrix (Fin d) (Fin k) ℝ) :
    G * (Gᵀ * G).pinv * Gᵀ = G * G.pinv := by
  have hct : Gᵀ = Gᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial G).symm
  rw [hct, Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose]

/-- Orthogonal complement projection onto `(colSubmodule G)ᗮ` expressed via the Moore–Penrose
pseudoinverse `1 - G * G.pinv`. -/
theorem orthComplProj_colSubmodule_eq_pinv (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    orthComplProj (colSubmodule G) g_t = (1 - G * G.pinv).toEuclideanLin g_t := by
  have hproj : (colSubmodule G).starProjection g_t = (G * G.pinv).toEuclideanLin g_t := by
    rw [colSubmodule_def]
    have h := DFunLike.congr_fun (Matrix.toEuclideanLin_mul_pinv_eq_starProjection G) g_t
    exact h.symm
  rw [orthComplProj_apply, hproj, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]

/-- Orthogonal complement projection onto `(colSubmodule G)ᗮ` expressed via the normal-equation
pseudoinverse projector `1 - G * (Gᵀ * G).pinv * Gᵀ`. -/
theorem orthComplProj_colSubmodule_eq_normal_pinv (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    orthComplProj (colSubmodule G) g_t =
      (1 - G * (Gᵀ * G).pinv * Gᵀ).toEuclideanLin g_t := by
  rw [mul_pinv_transpose_mul_self_mul_transpose, orthComplProj_colSubmodule_eq_pinv]

end ColumnSubmodule

/-! ### Lagrangian, KKT Conditions, Moore–Penrose Multiplier, and Canonical QP -/

section KKT

variable {d k : ℕ}

/-- Lagrangian `L(u, lam) = (1 / 2) * ‖u - g_t‖ ^ 2 + ⟪lam, Gᵀ.toEuclideanLin u⟫_ℝ` for the
equality-constrained Euclidean projection onto `(colSubmodule G)ᗮ`. -/
noncomputable def eqProjLagrangian (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t u : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2 + ⟪lam, Gᵀ.toEuclideanLin u⟫_ℝ

/-- Definitional expansion of `eqProjLagrangian`. -/
theorem eqProjLagrangian_def (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t u : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) :
    eqProjLagrangian G g_t u lam =
      (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2 + ⟪lam, Gᵀ.toEuclideanLin u⟫_ℝ := by
  rfl

/-- On primal-feasible vectors `u ∈ (colSubmodule G)ᗮ`, the Lagrangian reduces to the quadratic
primal objective `(1 / 2) * ‖u - g_t‖ ^ 2` for every multiplier `lam`. -/
theorem eqProjLagrangian_of_mem_orthogonal {G : Matrix (Fin d) (Fin k) ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ (colSubmodule G)ᗮ)
    (g_t : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) :
    eqProjLagrangian G g_t u lam = (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2 := by
  rw [eqProjLagrangian_def, (mem_colSubmodule_orthogonal_iff_toEuclideanLin G u).mp hu,
    inner_zero_right, add_zero]

/-- Fréchet gradient of `eqProjLagrangian` with respect to `u`:
`∇_u L(u, lam) = u - g_t + G.toEuclideanLin lam`. -/
theorem hasGradientAt_eqProjLagrangian (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t u : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun v ↦ eqProjLagrangian G g_t v lam)
      (u - g_t + G.toEuclideanLin lam) u := by
  have hnorm : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖v - g_t‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (u - g_t)) u := by
    have hsq := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub g_t u)
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪lam, Gᵀ.toEuclideanLin v⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (G.toEuclideanLin lam)) u := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪lam, Gᵀ.toEuclideanLin v⟫_ℝ) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (G.toEuclideanLin lam) := by
      ext v
      rw [inner_toEuclideanLin_transpose_right, InnerProductSpace.toDual_apply_apply]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (G.toEuclideanLin lam)).hasFDerivAt
  have hfun : (fun v ↦ eqProjLagrangian G g_t v lam) =
      fun v ↦ (1 / 2 : ℝ) * ‖v - g_t‖ ^ 2 + ⟪lam, Gᵀ.toEuclideanLin v⟫_ℝ := by
    ext v
    rw [eqProjLagrangian_def]
  rw [hfun, hasGradientAt_iff_hasFDerivAt, map_add]
  exact hnorm.add hlin

/-- Explicit gradient operator formula for `eqProjLagrangian` with respect to `u`. -/
theorem gradient_eqProjLagrangian (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t u : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) :
    ∇ (fun v ↦ eqProjLagrangian G g_t v lam) u = u - g_t + G.toEuclideanLin lam :=
  (hasGradientAt_eqProjLagrangian G g_t u lam).gradient

/-- Karush–Kuhn–Tucker stationarity and primal feasibility conditions for minimizing
`(1 / 2) * ‖u - g_t‖ ^ 2` subject to `Gᵀ.toEuclideanLin u = 0`. -/
def IsEqProjKKT (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t u : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) : Prop :=
  u - g_t + G.toEuclideanLin lam = 0 ∧ Gᵀ.toEuclideanLin u = 0

/-- Definitional expansion of `IsEqProjKKT`. -/
theorem isEqProjKKT_def (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t u : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) :
    IsEqProjKKT G g_t u lam =
      (u - g_t + G.toEuclideanLin lam = 0 ∧ Gᵀ.toEuclideanLin u = 0) := by
  rfl

@[simp, grind =]
theorem isEqProjKKT_iff {G : Matrix (Fin d) (Fin k) ℝ}
    {g_t u : EuclideanSpace ℝ (Fin d)} {lam : EuclideanSpace ℝ (Fin k)} :
    IsEqProjKKT G g_t u lam ↔
      u - g_t + G.toEuclideanLin lam = 0 ∧ Gᵀ.toEuclideanLin u = 0 := by
  rfl

/-- Elimination of `u` via stationarity reduces `IsEqProjKKT` to `u = g_t - G.toEuclideanLin lam`
paired with the normal equation `(Gᵀ * G).toEuclideanLin lam = Gᵀ.toEuclideanLin g_t`. -/
theorem isEqProjKKT_iff_eq_sub_and_normal (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t u : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) :
    IsEqProjKKT G g_t u lam ↔
      u = g_t - G.toEuclideanLin lam ∧
        (Gᵀ * G).toEuclideanLin lam = Gᵀ.toEuclideanLin g_t := by
  rw [isEqProjKKT_iff]
  have hstat : u - g_t + G.toEuclideanLin lam = 0 ↔ u = g_t - G.toEuclideanLin lam := by
    constructor <;> intro h
    · exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp (by rw [← h]; abel))
    · rw [h]; abel
  rw [hstat]
  refine ⟨fun ⟨hu, hfeas⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hnorm⟩ ↦ ⟨hu, ?_⟩⟩
  · rw [hu, map_sub, ← toEuclideanLin_mul_apply, sub_eq_zero] at hfeas
    exact hfeas.symm
  · rw [hu, map_sub, ← toEuclideanLin_mul_apply, hnorm, sub_self]

/-- Canonical Moore–Penrose KKT multiplier `((Gᵀ * G).pinv * Gᵀ).toEuclideanLin g_t`. -/
noncomputable def mpMultiplier (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  ((Gᵀ * G).pinv * Gᵀ).toEuclideanLin g_t

/-- Definitional expansion of `mpMultiplier`. -/
theorem mpMultiplier_def (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    mpMultiplier G g_t = ((Gᵀ * G).pinv * Gᵀ).toEuclideanLin g_t := by
  rfl

/-- Normal-equation pseudoinverse contraction `(Gᵀ * G).pinv * Gᵀ = G.pinv`. -/
theorem pinv_transpose_mul_self_mul_transpose (G : Matrix (Fin d) (Fin k) ℝ) :
    (Gᵀ * G).pinv * Gᵀ = G.pinv := by
  have hct : Gᵀ = Gᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial G).symm
  rw [hct, Matrix.pinv_conjTranspose_mul_self, Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    (Matrix.isHermitian_mul_pinv G).eq, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

/-- `mpMultiplier G g_t` equals `G.pinv.toEuclideanLin g_t`. -/
theorem mpMultiplier_eq_pinv (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    mpMultiplier G g_t = G.pinv.toEuclideanLin g_t := by
  rw [mpMultiplier_def, pinv_transpose_mul_self_mul_transpose]

/-- `mpMultiplier G g_t` solves the normal equation
`(Gᵀ * G).toEuclideanLin (mpMultiplier G g_t) = Gᵀ.toEuclideanLin g_t`. -/
theorem normal_eq_mpMultiplier (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    (Gᵀ * G).toEuclideanLin (mpMultiplier G g_t) = Gᵀ.toEuclideanLin g_t := by
  rw [mpMultiplier_eq_pinv, ← toEuclideanLin_mul_apply]
  have hct : Gᵀ = Gᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial G).symm
  rw [hct, Matrix.conjTranspose_mul_self_mul_pinv]

/-- Orthogonal complement projection `orthComplProj (colSubmodule G) g_t` paired with
`mpMultiplier G g_t` satisfies the equality-constrained projection KKT conditions. -/
theorem isEqProjKKT_mpMultiplier (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    IsEqProjKKT G g_t (orthComplProj (colSubmodule G) g_t) (mpMultiplier G g_t) := by
  rw [isEqProjKKT_iff_eq_sub_and_normal]
  refine ⟨?_, normal_eq_mpMultiplier G g_t⟩
  rw [orthComplProj_colSubmodule_eq_pinv, mpMultiplier_eq_pinv, map_sub, LinearMap.sub_apply,
    toEuclideanLin_one_apply, toEuclideanLin_mul_apply]

private lemma pinv_transpose_mul_transpose_mul_self (G : Matrix (Fin d) (Fin k) ℝ) :
    G.pinvᵀ * (Gᵀ * G) = G := by
  have hct : Gᵀ = Gᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial G).symm
  have hpinv_ct : G.pinvᵀ = G.pinvᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial G.pinv).symm
  have h := congrArg Matrix.conjTranspose (Matrix.conjTranspose_mul_self_mul_pinv G)
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at h
  rwa [hct, hpinv_ct]

private lemma pinv_transpose_mul_transpose (G : Matrix (Fin d) (Fin k) ℝ) :
    G.pinvᵀ * Gᵀ = G * G.pinv := by
  have hct : Gᵀ = Gᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial G).symm
  have hpinv_ct : G.pinvᵀ = G.pinvᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial G.pinv).symm
  rw [hct, hpinv_ct, ← Matrix.conjTranspose_mul, (Matrix.isHermitian_mul_pinv G).eq]

/-- Complete characterization of KKT pairs: `(u, lam)` satisfies `IsEqProjKKT G g_t u lam` if and
only if `u = orthComplProj (colSubmodule G) g_t` and `lam` solves the normal equation
`(Gᵀ * G).toEuclideanLin lam = Gᵀ.toEuclideanLin g_t`. -/
theorem isEqProjKKT_iff_eq_orthComplProj (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t u : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin k)) :
    IsEqProjKKT G g_t u lam ↔
      u = orthComplProj (colSubmodule G) g_t ∧
        (Gᵀ * G).toEuclideanLin lam = Gᵀ.toEuclideanLin g_t := by
  rw [isEqProjKKT_iff_eq_sub_and_normal]
  have hGlam_of_norm : (Gᵀ * G).toEuclideanLin lam = Gᵀ.toEuclideanLin g_t →
      g_t - G.toEuclideanLin lam = orthComplProj (colSubmodule G) g_t := fun hnorm ↦ by
    have hGlam : G.toEuclideanLin lam = (G * G.pinv).toEuclideanLin g_t := by
      calc G.toEuclideanLin lam
          = (G.pinvᵀ * (Gᵀ * G)).toEuclideanLin lam := by
              rw [pinv_transpose_mul_transpose_mul_self]
        _ = G.pinvᵀ.toEuclideanLin ((Gᵀ * G).toEuclideanLin lam) :=
              toEuclideanLin_mul_apply _ _ _
        _ = G.pinvᵀ.toEuclideanLin (Gᵀ.toEuclideanLin g_t) := by rw [hnorm]
        _ = (G.pinvᵀ * Gᵀ).toEuclideanLin g_t := (toEuclideanLin_mul_apply _ _ _).symm
        _ = (G * G.pinv).toEuclideanLin g_t := by rw [pinv_transpose_mul_transpose]
    rw [hGlam, orthComplProj_colSubmodule_eq_pinv, map_sub, LinearMap.sub_apply,
      toEuclideanLin_one_apply]
  exact ⟨fun ⟨hu, hnorm⟩ ↦ ⟨hu.trans (hGlam_of_norm hnorm), hnorm⟩,
    fun ⟨hu, hnorm⟩ ↦ ⟨hu.trans (hGlam_of_norm hnorm).symm, hnorm⟩⟩

/-- Relation between `(1 / 2) * ‖u - g_t‖ ^ 2` and the canonical quadratic-program objective
`Optimization.qpObj 1 (-g_t.ofLp) u.ofLp`. -/
theorem half_norm_sub_sq_eq_qpObj_add (g_t u : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2 =
      Optimization.qpObj (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp) u.ofLp +
        (1 / 2 : ℝ) * ‖g_t‖ ^ 2 := by
  have hnorm_sub : ‖u - g_t‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪g_t, u⟫_ℝ + ‖g_t‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hu_sq : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [dotProduct, sq]
  have hinner : ⟪g_t, u⟫_ℝ = g_t.ofLp ⬝ᵥ u.ofLp := by
    rw [PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  rw [hnorm_sub, Optimization.qpObj_def, Matrix.one_mulVec, neg_dotProduct, hu_sq, hinner]
  ring

/-- Splitting `Gᵀ *ᵥ p = 0` into two-sided linear inequalities `Gᵀ *ᵥ p ≤ 0` and `-Gᵀ *ᵥ p ≤ 0`
characterizes `Optimization.IsQPFeasible (Matrix.fromRows Gᵀ (-Gᵀ)) 0 p`. -/
theorem isQPFeasible_fromRows_transpose_iff (G : Matrix (Fin d) (Fin k) ℝ)
    (p : Fin d → ℝ) :
    Optimization.IsQPFeasible (Matrix.fromRows Gᵀ (-Gᵀ)) 0 p ↔ Gᵀ *ᵥ p = 0 := by
  rw [Optimization.isQPFeasible_iff, funext_iff]
  simp only [Pi.zero_apply]
  refine ⟨fun h j ↦ ?_, fun h s ↦ ?_⟩
  · have h1 := h (Sum.inl j)
    have h2 := h (Sum.inr j)
    simp only [Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec,
      Pi.neg_apply] at h1 h2
    linarith
  · cases s with
    | inl j =>
      simp [Matrix.fromRows_mulVec, h j]
    | inr j =>
      simp [Matrix.fromRows_mulVec, Matrix.neg_mulVec, h j]

/-- Splitting `mpMultiplier G g_t` into positive and negative parts witnesses
`Optimization.IsQPKKT` for `min qpObj 1 (-g_t) p` subject to `fromRows Gᵀ (-Gᵀ) *ᵥ p ≤ 0`. -/
theorem isQPKKT_fromRows_mpMultiplier (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    let uStar := orthComplProj (colSubmodule G) g_t
    let lam := mpMultiplier G g_t
    Optimization.IsQPKKT (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp)
      (Matrix.fromRows Gᵀ (-Gᵀ)) 0 uStar.ofLp
      (Sum.elim (fun j ↦ max (lam.ofLp j) 0) (fun j ↦ max (-lam.ofLp j) 0)) := by
  intro uStar lam
  have hkkt := isEqProjKKT_mpMultiplier G g_t
  rw [isEqProjKKT_iff] at hkkt
  have hfeas_vec : Gᵀ *ᵥ uStar.ofLp = 0 :=
    (mem_colSubmodule_orthogonal_iff G uStar).mp (orthComplProj_mem_orthogonal _ g_t)
  rw [Optimization.isQPKKT_iff]
  refine ⟨(isQPFeasible_fromRows_transpose_iff G uStar.ofLp).mpr hfeas_vec, ?_, ?_, ?_⟩
  · intro s
    cases s with
    | inl _ => exact le_max_right _ 0
    | inr _ => exact le_max_right _ 0
  · intro s
    cases s <;> simp [Matrix.fromRows_mulVec, Matrix.neg_mulVec, hfeas_vec]
  · ext i
    have hstat := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hkkt.1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.toLpLin_apply] at hstat
    have hsplit : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]
    have hmul : ((Matrix.fromRows Gᵀ (-Gᵀ))ᵀ *ᵥ
        Sum.elim (fun j ↦ max (lam.ofLp j) 0) (fun j ↦ max (-lam.ofLp j) 0)) i =
        (G *ᵥ lam.ofLp) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.neg_apply, Sum.elim_inl,
        Sum.elim_inr]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc G i j * max (lam.ofLp j) 0 + -G i j * max (-lam.ofLp j) 0
          = G i j * (max (lam.ofLp j) 0 - max (-lam.ofLp j) 0) := by ring
        _ = G i j * lam.ofLp j := by rw [hsplit]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.one_mulVec, hmul]
    linarith

/-- Characterization of primal optimal solutions in `Optimization.IsQPPrimalOpt`: a vector
`p : Fin d → ℝ` is primal optimal if and only if `p = (orthComplProj (colSubmodule G) g_t).ofLp`. -/
theorem isQPPrimalOpt_iff_eq_orthComplProj (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) (p : Fin d → ℝ) :
    Optimization.IsQPPrimalOpt (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp)
      (Matrix.fromRows Gᵀ (-Gᵀ)) 0 p ↔
      p = (orthComplProj (colSubmodule G) g_t).ofLp := by
  have hposDef : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hopt : Optimization.IsQPPrimalOpt (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp)
      (Matrix.fromRows Gᵀ (-Gᵀ)) 0 (orthComplProj (colSubmodule G) g_t).ofLp :=
    Optimization.isQPPrimalOpt_of_isQPKKT hposDef.posSemidef (isQPKKT_fromRows_mpMultiplier G g_t)
  exact ⟨fun hp ↦ Optimization.eq_of_isQPPrimalOpt_of_posDef hposDef hp hopt,
    fun hp ↦ hp ▸ hopt⟩

/-- `orthComplProj (colSubmodule G) g_t` is the unique global primal minimizer of
`(1 / 2) * ‖u - g_t‖ ^ 2` subject to `Gᵀ *ᵥ u.ofLp = 0`, bridged to `Optimization.IsQPPrimalOpt`. -/
theorem orthComplProj_isQPPrimalOpt (G : Matrix (Fin d) (Fin k) ℝ)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    let uStar := orthComplProj (colSubmodule G) g_t
    Optimization.IsQPPrimalOpt (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp)
        (Matrix.fromRows Gᵀ (-Gᵀ)) 0 uStar.ofLp ∧
      (∀ u : EuclideanSpace ℝ (Fin d), Gᵀ *ᵥ u.ofLp = 0 →
        (1 / 2 : ℝ) * ‖uStar - g_t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2) ∧
      (∀ u : EuclideanSpace ℝ (Fin d), Gᵀ *ᵥ u.ofLp = 0 →
        (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖uStar - g_t‖ ^ 2 → u = uStar) := by
  intro uStar
  have hopt : Optimization.IsQPPrimalOpt (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp)
      (Matrix.fromRows Gᵀ (-Gᵀ)) 0 uStar.ofLp :=
    (isQPPrimalOpt_iff_eq_orthComplProj G g_t uStar.ofLp).mpr rfl
  refine ⟨hopt, fun u hu ↦ ?_, fun u hu hle ↦ ?_⟩
  · have hfeas := (isQPFeasible_fromRows_transpose_iff G u.ofLp).mpr hu
    have hqp := hopt.le_of_feasible hfeas
    rw [half_norm_sub_sq_eq_qpObj_add g_t uStar, half_norm_sub_sq_eq_qpObj_add g_t u]
    linarith
  · have hfeas := (isQPFeasible_fromRows_transpose_iff G u.ofLp).mpr hu
    have hqp_le : Optimization.qpObj (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp) u.ofLp ≤
        Optimization.qpObj (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp) uStar.ofLp := by
      rw [half_norm_sub_sq_eq_qpObj_add g_t u, half_norm_sub_sq_eq_qpObj_add g_t uStar] at hle
      linarith
    have hu_opt : Optimization.IsQPPrimalOpt (1 : Matrix (Fin d) (Fin d) ℝ) (-g_t.ofLp)
        (Matrix.fromRows Gᵀ (-Gᵀ)) 0 u.ofLp := by
      rw [Optimization.isQPPrimalOpt_iff]
      exact ⟨hfeas, fun q hq ↦ le_trans hqp_le (hopt.le_of_feasible hq)⟩
    have heq := (isQPPrimalOpt_iff_eq_orthComplProj G g_t u.ofLp).mp hu_opt
    ext i
    exact congrFun heq i

end KKT

/-! ### Thin SVD Factorization of the Orthogonal Projector -/

section ThinSVD

variable {d k r : ℕ}

private lemma pinv_of_isOrthonormalCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) : Q.pinv = Qᵀ := by
  have hQtQ : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hQtQ, Matrix.mul_one]
  · rw [hQtQ, Matrix.one_mul]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hQtQ]
    exact Matrix.isHermitian_one

/-- For any compact SVD `G = U_r Σ_r V_rᵀ`, the Gram matrix satisfies
`Gᵀ * G = V_r * diagonal (fun i ↦ s i ^ 2) * V_rᵀ`. -/
theorem transpose_mul_self_eq_of_isCompactSVD {G : Matrix (Fin d) (Fin k) ℝ}
    {D : Matrix.CompactSVD d k r} (hD : D.IsCompactSVD G) :
    Gᵀ * G = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
  obtain ⟨hU, _, _, rfl⟩ := (Matrix.CompactSVD.isCompactSVD_iff D G).mp hD
  rw [Matrix.CompactSVD.eval_def]
  have hGt : (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hGt]
  calc (D.V * Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
      = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hsq : (fun i : Fin r ↦ D.s i * D.s i) = fun i ↦ D.s i ^ 2 := by
            funext i
            ring
          rw [hsq]

/-- For any compact SVD `G = U_r Σ_r V_rᵀ` with strictly positive singular values,
`(Gᵀ * G).pinv = V_r * diagonal (fun i ↦ (s i ^ 2)⁻¹) * V_rᵀ`. -/
theorem pinv_transpose_mul_self_of_isCompactSVD {G : Matrix (Fin d) (Fin k) ℝ}
    {D : Matrix.CompactSVD d k r} (hD : D.IsCompactSVD G)
    (hpos : ∀ i : Fin r, 0 < D.s i) :
    (Gᵀ * G).pinv = D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ := by
  have hV_orth : D.V.IsOrthonormalCols := ((Matrix.CompactSVD.isCompactSVD_def D G).mp hD).2.1
  have hVtV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hV_orth
  have hVct : D.Vᴴ = D.Vᵀ := Matrix.conjTranspose_eq_transpose_of_trivial D.V
  have hVt_ct : D.Vᵀᴴ = D.V := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hL : IsUnit (D.Vᴴ * D.V) := by
    rw [hVct, hVtV]
    exact isUnit_one
  have hR : IsUnit (D.Vᵀ * D.Vᵀᴴ) := by
    rw [hVt_ct, hVtV]
    exact isUnit_one
  have hs_ne : ∀ i : Fin r, D.s i ^ 2 ≠ 0 := fun i ↦ pow_ne_zero 2 (hpos i).ne'
  have hS : IsUnit (Matrix.diagonal fun i ↦ D.s i ^ 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs_ne i
  have hV_pinv : D.V.pinv = D.Vᵀ := pinv_of_isOrthonormalCols hV_orth
  have hVt_pinv : D.Vᵀ.pinv = D.V := by
    have h1 := Matrix.pinv_conjTranspose D.V
    rw [hVct, hV_pinv, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose] at h1
    exact h1
  rw [transpose_mul_self_eq_of_isCompactSVD hD, Matrix.pinv_mul_mul_of_isUnit_gram hL hS hR,
    hVt_pinv, hV_pinv, Matrix.inv_diagonal_eq_diagonal_inv hs_ne]

/-- For any compact SVD `G = U_r Σ_r V_rᵀ` with strictly positive singular values, the orthogonal
projector matrix satisfies `G * (Gᵀ * G).pinv * Gᵀ = U_r * U_rᵀ`. -/
theorem proj_eq_leftSingular_mul_transpose_of_isCompactSVD {G : Matrix (Fin d) (Fin k) ℝ}
    {D : Matrix.CompactSVD d k r} (hD : D.IsCompactSVD G)
    (hpos : ∀ i : Fin r, 0 < D.s i) :
    G * (Gᵀ * G).pinv * Gᵀ = D.U * D.Uᵀ := by
  rw [pinv_transpose_mul_self_of_isCompactSVD hD hpos]
  obtain ⟨_, hV, _, rfl⟩ := (Matrix.CompactSVD.isCompactSVD_iff D G).mp hD
  rw [Matrix.CompactSVD.eval_def]
  have hGt : (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hGt]
  have hdiag : Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) *
      Matrix.diagonal D.s = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hfun : (fun i : Fin r ↦ D.s i * (D.s i ^ 2)⁻¹ * D.s i) = fun _ ↦ 1 := by
      funext i
      have hne : D.s i ≠ 0 := (hpos i).ne'
      field_simp [hne]
    rw [hfun, Matrix.diagonal_one]
  calc (D.U * Matrix.diagonal D.s * D.Vᵀ) *
        (D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ) *
        (D.V * Matrix.diagonal D.s * D.Uᵀ)
      = D.U * (Matrix.diagonal D.s * (D.Vᵀ * D.V) *
          Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * (D.Vᵀ * D.V) *
          Matrix.diagonal D.s) * D.Uᵀ := by simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) *
          Matrix.diagonal D.s) * D.Uᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_one]
    _ = D.U * D.Uᵀ := by rw [hdiag, Matrix.mul_one]

/-- Companion identity `G * G.pinv = U_r * U_rᵀ` for any compact SVD with positive singular
values. -/
theorem mul_pinv_eq_leftSingular_mul_transpose_of_isCompactSVD {G : Matrix (Fin d) (Fin k) ℝ}
    {D : Matrix.CompactSVD d k r} (hD : D.IsCompactSVD G)
    (hpos : ∀ i : Fin r, 0 < D.s i) :
    G * G.pinv = D.U * D.Uᵀ := by
  rw [← mul_pinv_transpose_mul_self_mul_transpose,
    proj_eq_leftSingular_mul_transpose_of_isCompactSVD hD hpos]

/-- Left-singular-vector formula for the optimal equality-constrained update:
`orthComplProj (colSubmodule G) g_t = (1 - U_r * U_rᵀ).toEuclideanLin g_t`. -/
theorem orthComplProj_eq_leftSingular_of_isCompactSVD {G : Matrix (Fin d) (Fin k) ℝ}
    {D : Matrix.CompactSVD d k r} (hD : D.IsCompactSVD G)
    (hpos : ∀ i : Fin r, 0 < D.s i) (g_t : EuclideanSpace ℝ (Fin d)) :
    orthComplProj (colSubmodule G) g_t = (1 - D.U * D.Uᵀ).toEuclideanLin g_t := by
  rw [orthComplProj_colSubmodule_eq_normal_pinv,
    proj_eq_leftSingular_mul_transpose_of_isCompactSVD hD hpos]

/-- Unconditional existence of rank-`r` (`r = G.rank`) orthonormal left singular vectors
`U_r : Matrix (Fin d) (Fin G.rank) ℝ` representing both `G * (Gᵀ * G).pinv * Gᵀ = U_r * U_rᵀ` and
`orthComplProj (colSubmodule G) g_t = (1 - U_r * U_rᵀ).toEuclideanLin g_t`. -/
theorem exists_rank_leftSingular_orthComplProj (G : Matrix (Fin d) (Fin k) ℝ) :
    ∃ U_r : Matrix (Fin d) (Fin G.rank) ℝ,
      U_r.IsOrthonormalCols ∧
        G * (Gᵀ * G).pinv * Gᵀ = U_r * U_rᵀ ∧
        ∀ g_t : EuclideanSpace ℝ (Fin d),
          orthComplProj (colSubmodule G) g_t = (1 - U_r * U_rᵀ).toEuclideanLin g_t := by
  obtain ⟨D, hD, hpos⟩ := Matrix.exists_compactSVD_rank G
  exact ⟨D.U, ((Matrix.CompactSVD.isCompactSVD_def D G).mp hD).1,
    proj_eq_leftSingular_mul_transpose_of_isCompactSVD hD hpos,
    orthComplProj_eq_leftSingular_of_isCompactSVD hD hpos⟩

end ThinSVD

/-! ### Concrete Witnesses in `ℝ^3` -/

section Witnesses

/-- Concrete full-column-rank witness in `ℝ^3` (`d = 3`, `k = 2`): `G` has orthonormal columns
`e_0, e_1` and `g_t = e_0 + 2 • e_2`, yielding `orthComplProj (colSubmodule G) g_t = 2 • e_2`,
satisfying `IsEqProjKKT` with `mpMultiplier G g_t`, and `G * (Gᵀ * G).pinv * Gᵀ = U_r * U_rᵀ`. -/
theorem exists_kkt_svd_witness_fin3 :
    ∃ (G : Matrix (Fin 3) (Fin 2) ℝ) (D : Matrix.CompactSVD 3 2 2)
      (g_t : EuclideanSpace ℝ (Fin 3)),
      G.IsOrthonormalCols ∧
        D.IsCompactSVD G ∧
        (∀ i : Fin 2, 0 < D.s i) ∧
        IsEqProjKKT G g_t (orthComplProj (colSubmodule G) g_t) (mpMultiplier G g_t) ∧
        orthComplProj (colSubmodule G) g_t = (2 : ℝ) • EuclideanSpace.single 2 1 ∧
        G * (Gᵀ * G).pinv * Gᵀ = D.U * D.Uᵀ := by
  let G : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if i.val = j.val then (1 : ℝ) else 0
  let D : Matrix.CompactSVD 3 2 2 := ⟨G, fun _ ↦ 1, 1⟩
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let g_t : EuclideanSpace ℝ (Fin 3) := e0 + (2 : ℝ) • e2
  have hGtG : Gᵀ * G = 1 := by
    ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_three]
  have hG_orth : G.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hGtG
  have hD : D.IsCompactSVD G := by
    rw [Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨hGtG, by simp [D], fun _ ↦ by norm_num [D], ?_⟩
    simp [D, Matrix.CompactSVD.eval_def, Matrix.diagonal_one]
  have hpos : ∀ i : Fin 2, 0 < D.s i := fun _ ↦ by norm_num [D]
  have hproj_vec : orthComplProj (colSubmodule G) g_t = (2 : ℝ) • e2 := by
    rw [orthComplProj_eq_leftSingular_of_isCompactSVD hD hpos g_t]
    ext i
    fin_cases i <;>
      simp [D, G, g_t, e0, e2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]
  exact ⟨G, D, g_t, hG_orth, hD, hpos, isEqProjKKT_mpMultiplier G g_t, hproj_vec,
    proj_eq_leftSingular_mul_transpose_of_isCompactSVD hD hpos⟩

/-- Concrete rank-deficient witness in `ℝ^3` (`d = 3`, `k = 2`, `r = 1`): `G` repeats column `e_0`
twice so `Gᵀ * G` is singular (`¬ IsUnit (Gᵀ * G)`) and distinct KKT multipliers exist, while the
rank-`1` compact SVD and `mpMultiplier` still recover the unique projection `2 • e_2`. -/
theorem exists_rank_deficient_kkt_svd_witness_fin3 :
    ∃ (G : Matrix (Fin 3) (Fin 2) ℝ) (D : Matrix.CompactSVD 3 2 1)
      (g_t : EuclideanSpace ℝ (Fin 3)) (lamAlt : EuclideanSpace ℝ (Fin 2)),
      ¬ IsUnit (Gᵀ * G) ∧
        D.IsCompactSVD G ∧
        (∀ i : Fin 1, 0 < D.s i) ∧
        lamAlt ≠ mpMultiplier G g_t ∧
        IsEqProjKKT G g_t (orthComplProj (colSubmodule G) g_t) lamAlt ∧
        orthComplProj (colSubmodule G) g_t = (2 : ℝ) • EuclideanSpace.single 2 1 ∧
        G * (Gᵀ * G).pinv * Gᵀ = D.U * D.Uᵀ := by
  let G : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 3) (_ : Fin 2) ↦ if i.val = 0 then (1 : ℝ) else 0
  let U1 : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i.val = 0 then (1 : ℝ) else 0
  let V1 : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (Real.sqrt 2)⁻¹
  let D : Matrix.CompactSVD 3 2 1 := ⟨U1, fun _ ↦ Real.sqrt 2, V1⟩
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let g_t : EuclideanSpace ℝ (Fin 3) := e0 + (2 : ℝ) • e2
  let lamAlt : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hnotUnit : ¬ IsUnit (Gᵀ * G) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
    simp [G, Matrix.mul_apply]
  have hD : D.IsCompactSVD G := by
    rw [Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨?_, ?_, fun _ ↦ Real.sqrt_nonneg 2, ?_⟩
    · ext a b
      fin_cases a
      fin_cases b
      simp [D, U1, Matrix.mul_apply]
    · ext a b
      fin_cases a
      fin_cases b
      simp [D, V1, Matrix.mul_apply, hsq2]
    · rw [Matrix.CompactSVD.eval_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, D, U1, V1, Matrix.mul_apply]
  have hpos : ∀ i : Fin 1, 0 < D.s i := fun _ ↦ Real.sqrt_pos.mpr (by norm_num)
  have hproj_vec : orthComplProj (colSubmodule G) g_t = (2 : ℝ) • e2 := by
    rw [orthComplProj_eq_leftSingular_of_isCompactSVD hD hpos g_t]
    ext i
    fin_cases i <;>
      simp [D, U1, g_t, e0, e2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Pi.single_apply]
  have hAlt_kkt : IsEqProjKKT G g_t (orthComplProj (colSubmodule G) g_t) lamAlt := by
    rw [isEqProjKKT_iff_eq_orthComplProj]
    refine ⟨rfl, ?_⟩
    ext j
    fin_cases j <;>
      simp [G, g_t, e0, e2, lamAlt, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Pi.single_apply]
  have hne_lam : lamAlt ≠ mpMultiplier G g_t := by
    intro hEq
    rw [mpMultiplier_def, pinv_transpose_mul_self_of_isCompactSVD hD hpos,
      Matrix.mul_assoc, Matrix.mul_assoc, toEuclideanLin_mul_apply] at hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hEq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hEq
    simp [lamAlt, D, V1, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply] at h0 h1
    linarith
  exact ⟨G, D, g_t, lamAlt, hnotUnit, hD, hpos, hne_lam, hAlt_kkt, hproj_vec,
    proj_eq_leftSingular_mul_transpose_of_isCompactSVD hD hpos⟩

end Witnesses

end Papers.arxiv_2603_26671
