module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Luca Carlone, "Certifiably
   Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global
   Optimization", arXiv:2109.03349 (v1), https://arxiv.org/abs/2109.03349. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.MultiBlockSDP
public import PaperLib.Optimization.SumOfSquares.MomentRelaxationHierarchy
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Certifiable Algorithms, Multi-Block Semidefinite Programs, and Outlier-Robust Estimation

This module formalizes the foundational definitions, primal-dual semidefinite programming
identities, dense Lasserre hierarchy properties, and polynomial outlier-robust M-estimation
structures from Heng Yang and Luca Carlone, *Certifiably Optimal Outlier-Robust Geometric
Perception: Semidefinite Relaxations and Scalable Global Optimization* (`arXiv:2109.03349v1`),
verified under standard Lean axioms:

1. **Relative suboptimality and certifiable algorithms**: the relative suboptimality ratio
   `relSuboptimality` and `IsCertifiableAlgorithm` combining polynomial-time step bounds, universal
   lower-bound suboptimality certificates, and certified global optimality on common instances.
2. **Multi-block semidefinite programming (`MultiBlockSDP`)**: primal and dual multi-block SDPs on
   `PiLp 2 (fun b ↦ Matrix.SymmFrobenius (Idx b))`, explicit primal and adjoint operator formulas,
   spectrahedra, Slater strict feasibility, Karush-Kuhn-Tucker (KKT) optimality and zero duality
   gap, and relative KKT residuals (`pfeas`, `dfeas`, `dualityGapRes`, `maxKKTResidual`).
3. **Combinatorial counts and Lasserre's hierarchy**: triangular numbers `triNum`, dense monomial
   dimensions `denseMonomialCount`, dense moment constraint counts `denseMomentConstraintCount`,
   and asymptotic convergence, rank-one global-minimizer correspondence, and rank-one optimality
   certification for polynomial optimization problems.
4. **Outlier-robust estimation and binary truncated least squares**: general M-estimation problems
   `RobustEstProblem`, polynomial expressibility `IsPolyExpressibleRobust`, the truncated least
   squares loss `tlsCost`, and the binary-variable polynomial TLS formulation `PolyTLSProblem`
   together with its canonical embedding `PolyTLSProblem.toSemialgebraicPOP`.

## Source correspondence

Corresponds to `arXiv:2109.03349v1`:
- `\label{def:certifiablealg}` (`sections/introduction.tex`) and `\eqref{eq:subopt}`
  (`sections/sdprelax.tex`): `relSuboptimality`, `IsCertifiableAlgorithm`,
  `IsCertifiableAlgorithm.isMinOn_of_mem_common`,
  `IsCertifiableAlgorithm.relSuboptimality_eq_zero_of_mem_common`.
- `\label{sec:pre-sdp}`, `\eqref{eq:primalSDP}`, `\eqref{eq:dualSDP}`,
  `\eqref{eq:adjointAmultiblk}`, `\eqref{eq:sdpKKT}`, `\eqref{eq:KKTresiduals}`
  (`sections/preliminaries.tex`): `MultiBlockSDP`, `MultiBlockSDP.primalMap`,
  `MultiBlockSDP.ofLp_adjoint_primalMap_apply`, `MultiBlockSDP.spectrahedron`,
  `MultiBlockSDP.IsDualPairFeasible`, `MultiBlockSDP.IsKKT`,
  `MultiBlockSDP.IsKKT.primalObj_eq_dualObj`,
  `MultiBlockSDP.isKKT_iff_optimal_and_strong_duality`, `blockSumNorm`,
  `MultiBlockSDP.pfeas`, `MultiBlockSDP.dfeas`, `MultiBlockSDP.dualityGapRes`,
  `MultiBlockSDP.maxKKTResidual`, `MultiBlockSDP.maxKKTResidual_eq_zero_iff_isKKT`.
- `\label{sec:pre-pop}`, `\eqref{eq:momentConstraints}`, `\label{thm:lasserre}`
  (`sections/preliminaries.tex`): `triNum`, `denseMonomialCount`,
  `card_boundedDegreeIndex_fin_eq_denseMonomialCount`, `denseMomentConstraintCount`,
  `lasserre_hierarchy_convergence`, `lasserre_hierarchy_rank_one_solutions`,
  `lasserre_hierarchy_optimality_certificate`.
- `\eqref{eq:robust}`, `\eqref{eq:tlsdef}`,
  `\eqref{eq:binaryTLS}` (`sections/robust-pop.tex`): `RobustEstProblem`,
  `IsPolyExpressibleRobust`, `tlsCost`, `PolyTLSProblem`, `PolyTLSProblem.toSemialgebraicPOP`,
  `PolyTLSProblem.popInf_toSemialgebraicPOP_eq`.
-/

public section

namespace Papers.arxiv_2109_03349

open scoped Topology
open Optimization.SumOfSquares

/-! ### Relative Suboptimality and Certifiable Algorithms -/

/-- Relative suboptimality gap `|lb - pHat| / (1 + |lb| + |pHat|)` between a lower bound `lb` and
a primal objective value `pHat`. -/
noncomputable def relSuboptimality (lb pHat : ℝ) : ℝ := |lb - pHat| / (1 + |lb| + |pHat|)

/-- Definitional formula for `relSuboptimality`. -/
theorem relSuboptimality_def (lb pHat : ℝ) :
    relSuboptimality lb pHat = |lb - pHat| / (1 + |lb| + |pHat|) := by rfl

private lemma one_add_abs_add_abs_pos (a b : ℝ) : 0 < 1 + |a| + |b| := by positivity

/-- Evaluating `relSuboptimality` at equal arguments yields `0`. -/
@[simp, grind =] theorem relSuboptimality_self (v : ℝ) : relSuboptimality v v = 0 := by
  simp [relSuboptimality_def]

/-- Relative suboptimality is always nonnegative. -/
theorem relSuboptimality_nonneg (lb pHat : ℝ) : 0 ≤ relSuboptimality lb pHat := by
  rw [relSuboptimality_def]
  exact div_nonneg (abs_nonneg _) (one_add_abs_add_abs_pos lb pHat).le

/-- Relative suboptimality is strictly bounded above by `1`. -/
theorem relSuboptimality_lt_one (lb pHat : ℝ) : relSuboptimality lb pHat < 1 := by
  rw [relSuboptimality_def, div_lt_one (one_add_abs_add_abs_pos lb pHat)]
  have htri : |lb - pHat| ≤ |lb| + |pHat| := by
    simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le lb 0 pHat
  linarith

/-- Symmetry of `relSuboptimality` in its two arguments. -/
theorem relSuboptimality_comm (lb pHat : ℝ) :
    relSuboptimality lb pHat = relSuboptimality pHat lb := by
  rw [relSuboptimality_def, relSuboptimality_def, abs_sub_comm]; ring_nf

/-- Relative suboptimality vanishes if and only if the lower bound equals the objective value. -/
theorem relSuboptimality_eq_zero_iff {lb pHat : ℝ} :
    relSuboptimality lb pHat = 0 ↔ lb = pHat := by
  rw [relSuboptimality_def, div_eq_zero_iff]
  exact ⟨fun h ↦ sub_eq_zero.mp (abs_eq_zero.mp (h.resolve_right
    (one_add_abs_add_abs_pos lb pHat).ne')), fun h ↦ Or.inl (by simp [h])⟩

section Certifiable
variable {D X : Type*}

/-- Formal specification of a certifiable optimization algorithm `solve : D → X × ℝ` returning a
candidate solution and lower-bound certificate on problem instances `d : D` of input size `size d`
in `steps d` operations: polynomial-time step bound, universal primal feasibility and lower-bound
certificate, and exact global optimality on `common` instances. -/
def IsCertifiableAlgorithm (size steps : D → ℕ) (feasible : D → Set X) (obj : D → X → ℝ)
    (common : Set D) (solve : D → X × ℝ) : Prop :=
  (∃ C k : ℕ, ∀ d : D, steps d ≤ C * (size d + 1) ^ k) ∧
    (∀ d : D, (feasible d).Nonempty →
      (solve d).1 ∈ feasible d ∧ ∀ x ∈ feasible d, (solve d).2 ≤ obj d x) ∧
    (∀ d ∈ common, (feasible d).Nonempty → (solve d).2 = obj d (solve d).1)

/-- Definitional equality for `IsCertifiableAlgorithm`. -/
theorem isCertifiableAlgorithm_def (size steps : D → ℕ) (feasible : D → Set X) (obj : D → X → ℝ)
    (common : Set D) (solve : D → X × ℝ) :
    IsCertifiableAlgorithm size steps feasible obj common solve =
      ((∃ C k : ℕ, ∀ d : D, steps d ≤ C * (size d + 1) ^ k) ∧
        (∀ d : D, (feasible d).Nonempty →
          (solve d).1 ∈ feasible d ∧ ∀ x ∈ feasible d, (solve d).2 ≤ obj d x) ∧
        (∀ d ∈ common, (feasible d).Nonempty → (solve d).2 = obj d (solve d).1)) := by rfl

/-- Logical characterization of `IsCertifiableAlgorithm`. -/
@[simp, grind =] theorem isCertifiableAlgorithm_iff {size steps : D → ℕ} {feasible : D → Set X}
    {obj : D → X → ℝ} {common : Set D} {solve : D → X × ℝ} :
    IsCertifiableAlgorithm size steps feasible obj common solve ↔
      (∃ C k : ℕ, ∀ d : D, steps d ≤ C * (size d + 1) ^ k) ∧
        (∀ d : D, (feasible d).Nonempty →
          (solve d).1 ∈ feasible d ∧ ∀ x ∈ feasible d, (solve d).2 ≤ obj d x) ∧
        (∀ d ∈ common, (feasible d).Nonempty → (solve d).2 = obj d (solve d).1) := by rfl

/-- On any nonempty common instance `d ∈ common`, a certifiable algorithm returns a global
minimizer of `obj d` over `feasible d`. -/
theorem IsCertifiableAlgorithm.isMinOn_of_mem_common {size steps : D → ℕ} {feasible : D → Set X}
    {obj : D → X → ℝ} {common : Set D} {solve : D → X × ℝ}
    (h : IsCertifiableAlgorithm size steps feasible obj common solve) {d : D} (hd : d ∈ common)
    (hne : (feasible d).Nonempty) : IsMinOn (obj d) (feasible d) (solve d).1 := by
  intro x hx; rw [← h.2.2 d hd hne]; exact (h.2.1 d hne).2 x hx

/-- On any nonempty common instance `d ∈ common`, the relative suboptimality of a certifiable
algorithm's output vanishes. -/
theorem IsCertifiableAlgorithm.relSuboptimality_eq_zero_of_mem_common {size steps : D → ℕ}
    {feasible : D → Set X} {obj : D → X → ℝ} {common : Set D} {solve : D → X × ℝ}
    (h : IsCertifiableAlgorithm size steps feasible obj common solve) {d : D} (hd : d ∈ common)
    (hne : (feasible d).Nonempty) :
    relSuboptimality (solve d).2 (obj d (solve d).1) = 0 :=
  relSuboptimality_eq_zero_iff.mpr (h.2.2 d hd hne)

/-- On every nonempty instance, the suboptimality gap `obj d (solve d).1 - (solve d).2` is
nonnegative. -/
theorem IsCertifiableAlgorithm.suboptimality_gap_nonneg {size steps : D → ℕ}
    {feasible : D → Set X} {obj : D → X → ℝ} {common : Set D} {solve : D → X × ℝ}
    (h : IsCertifiableAlgorithm size steps feasible obj common solve) {d : D}
    (hne : (feasible d).Nonempty) : 0 ≤ obj d (solve d).1 - (solve d).2 :=
  sub_nonneg.mpr ((h.2.1 d hne).2 (solve d).1 (h.2.1 d hne).1)
end Certifiable

/-! ### Multi-Block Semidefinite Programming -/

/-- Standard primal-form multi-block semidefinite program over block index type `B`, per-block
matrix index family `Idx : B → Type*`, and `m` scalar linear equality constraints. -/
@[ext]
structure MultiBlockSDP (B : Type*) (Idx : B → Type*) [Fintype B] [∀ b, Fintype (Idx b)]
    (m : ℕ) where
  /-- Block-diagonal symmetric cost matrix `C = (C_b)_{b ∈ B}`. -/
  cost : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)
  /-- Symmetric constraint matrices `A_{·, j} = (A_{b, j})_{b ∈ B}` for `j : Fin m`. -/
  constraint : Fin m → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)
  /-- Right-hand side vector `b ∈ ℝ^m`. -/
  rhs : EuclideanSpace ℝ (Fin m)

section BlockSumNorm
variable {B : Type*} {Idx : B → Type*} [Fintype B] [∀ b, Fintype (Idx b)]

/-- Blockwise sum of Frobenius norms `∑ b, ‖X_b‖` on a multi-block symmetric matrix tuple. -/
noncomputable def blockSumNorm (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : ℝ :=
  ∑ b : B, ‖X.ofLp b‖

/-- Definitional formula for `blockSumNorm`. -/
theorem blockSumNorm_def (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    blockSumNorm X = ∑ b : B, ‖X.ofLp b‖ := by rfl

/-- The blockwise Frobenius sum norm of `0` is `0`. -/
@[simp, grind =] theorem blockSumNorm_zero :
    blockSumNorm (0 : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) = 0 := by
  simp [blockSumNorm_def]

/-- Nonnegativity of `blockSumNorm`. -/
theorem blockSumNorm_nonneg (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    0 ≤ blockSumNorm X := by
  rw [blockSumNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `blockSumNorm X = 0` if and only if `X = 0`. -/
theorem blockSumNorm_eq_zero_iff {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} :
    blockSumNorm X = 0 ↔ X = 0 := by
  rw [blockSumNorm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact ⟨fun h ↦ PiLp.ext fun b ↦ norm_eq_zero.mp (h b (Finset.mem_univ b)),
    fun h b _ ↦ by simp [h]⟩
end BlockSumNorm

namespace MultiBlockSDP

section Core
variable {B : Type*} {Idx : B → Type*} [Fintype B] [∀ b, Fintype (Idx b)] {m : ℕ}

/-- Continuous linear primal constraint operator `𝒜 : 𝕏 →L[ℝ] ℝ^m` with `j`-th coordinate
`(𝒜 X)_j = ⟨A_{·, j}, X⟩`. -/
noncomputable def primalMap (P : MultiBlockSDP B Idx m) :
    (PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm :
    (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
    (ContinuousLinearMap.pi fun j : Fin m ↦ innerSL ℝ (P.constraint j))

/-- Pointwise `WithLp.toLp` formula for `MultiBlockSDP.primalMap`. -/
theorem primalMap_def (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.primalMap X = WithLp.toLp 2 (fun j : Fin m ↦ inner ℝ (P.constraint j) X) := by rfl

/-- Coordinate evaluation of `MultiBlockSDP.primalMap`. -/
@[simp, grind =] theorem ofLp_primalMap_apply (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (j : Fin m) :
    (P.primalMap X).ofLp j = inner ℝ (P.constraint j) X := by rfl

/-- Coordinate evaluation of `MultiBlockSDP.primalMap` as a sum of blockwise matrix traces. -/
theorem ofLp_primalMap_eq_sum_trace (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (j : Fin m) :
    (P.primalMap X).ofLp j =
      ∑ b : B, (((P.constraint j).ofLp b).toMatrix * (X.ofLp b).toMatrix).trace := by
  rw [ofLp_primalMap_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun b _ ↦ Matrix.SymmFrobenius.inner_eq_trace_mul _ _

/-- Explicit blockwise formula for the Hilbert adjoint `𝒜* : ℝ^m →L[ℝ] 𝕏` of `P.primalMap`. -/
@[simp, grind =] theorem ofLp_adjoint_primalMap_apply (P : MultiBlockSDP B Idx m)
    (y : EuclideanSpace ℝ (Fin m)) (b : B) :
    (P.primalMap.adjoint y).ofLp b = ∑ j : Fin m, y.ofLp j • (P.constraint j).ofLp b := by
  let Z : PiLp 2 fun b' : B ↦ Matrix.SymmFrobenius (Idx b') :=
    WithLp.toLp 2 fun b' : B ↦ ∑ j : Fin m, y.ofLp j • (P.constraint j).ofLp b'
  have hadj : ∀ X : PiLp 2 fun b' : B ↦ Matrix.SymmFrobenius (Idx b'),
      inner ℝ X (P.primalMap.adjoint y) = inner ℝ X Z := fun X ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
    simp only [ofLp_primalMap_apply, PiLp.inner_apply, Z, inner_sum, inner_smul_right]
    calc
      ∑ j : Fin m, y.ofLp j * ∑ b' : B, inner ℝ ((P.constraint j).ofLp b') (X.ofLp b')
          = ∑ j : Fin m, ∑ b' : B, y.ofLp j * inner ℝ (X.ofLp b') ((P.constraint j).ofLp b') := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b' _ ↦ by rw [real_inner_comm]
      _ = ∑ b' : B, ∑ j : Fin m, y.ofLp j * inner ℝ (X.ofLp b') ((P.constraint j).ofLp b') :=
            Finset.sum_comm
  rw [ext_inner_left ℝ hadj]

/-- Global sum expansion for the adjoint `P.primalMap.adjoint y`. -/
theorem adjoint_primalMap_apply (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m)) :
    P.primalMap.adjoint y = ∑ j : Fin m, y.ofLp j • P.constraint j := by
  refine PiLp.ext fun b ↦ ?_
  rw [ofLp_adjoint_primalMap_apply]
  have hsum : (∑ j : Fin m, y.ofLp j • P.constraint j).ofLp =
      ∑ j : Fin m, (y.ofLp j • P.constraint j).ofLp :=
    map_sum (WithLp.linearEquiv 2 ℝ (∀ b' : B, Matrix.SymmFrobenius (Idx b')))
      (fun j : Fin m ↦ y.ofLp j • P.constraint j) Finset.univ
  rw [hsum, Finset.sum_apply]; rfl

/-- Primal feasible spectrahedron `{X ∈ 𝒦 | 𝒜(X) = b}` of `P`. -/
noncomputable def spectrahedron (P : MultiBlockSDP B Idx m) :
    Set (PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :=
  (ProperCone.multiBlockPsdCone Idx).primalFeasible P.primalMap P.rhs

/-- Definitional equality for `MultiBlockSDP.spectrahedron`. -/
theorem spectrahedron_def (P : MultiBlockSDP B Idx m) :
    P.spectrahedron = (ProperCone.multiBlockPsdCone Idx).primalFeasible P.primalMap P.rhs := by rfl

/-- Membership in `P.spectrahedron` holds iff `X` is blockwise PSD and `P.primalMap X = P.rhs`. -/
@[simp, grind =] theorem mem_spectrahedron_iff {P : MultiBlockSDP B Idx m}
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} :
    X ∈ P.spectrahedron ↔ X ∈ ProperCone.multiBlockPsdCone Idx ∧ P.primalMap X = P.rhs := by rfl

/-- The primal spectrahedron of a multi-block SDP is closed. -/
theorem isClosed_spectrahedron (P : MultiBlockSDP B Idx m) : IsClosed P.spectrahedron := by
  rw [spectrahedron_def]
  exact (ProperCone.multiBlockPsdCone Idx).isClosed_primalFeasible P.primalMap P.rhs

/-- The primal spectrahedron of a multi-block SDP is convex. -/
theorem convex_spectrahedron (P : MultiBlockSDP B Idx m) : Convex ℝ P.spectrahedron := by
  rw [spectrahedron_def]
  exact (ProperCone.multiBlockPsdCone Idx).convex_primalFeasible P.primalMap P.rhs

/-- Linear primal objective `⟨C, X⟩` of `P`. -/
noncomputable def primalObj (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : ℝ := inner ℝ P.cost X

/-- Unapplied definitional equality for `MultiBlockSDP.primalObj`. -/
theorem primalObj_def (P : MultiBlockSDP B Idx m) :
    P.primalObj = fun X ↦ inner ℝ P.cost X := by rfl

/-- Pointwise evaluation of `MultiBlockSDP.primalObj`. -/
@[simp, grind =] theorem primalObj_apply (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.primalObj X = inner ℝ P.cost X := by rfl

/-- `P.primalObj` vanishes at `0`. -/
theorem primalObj_zero (P : MultiBlockSDP B Idx m) : P.primalObj 0 = 0 := by
  rw [primalObj_apply, inner_zero_right]

/-- Additivity of `P.primalObj`. -/
theorem primalObj_add (P : MultiBlockSDP B Idx m)
    (X Y : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.primalObj (X + Y) = P.primalObj X + P.primalObj Y := by
  simp only [primalObj_apply, inner_add_right]

/-- Subtraction linearity of `P.primalObj`. -/
theorem primalObj_sub (P : MultiBlockSDP B Idx m)
    (X Y : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.primalObj (X - Y) = P.primalObj X - P.primalObj Y := by
  simp only [primalObj_apply, inner_sub_right]

/-- Scalar-multiplication homogeneity of `P.primalObj`. -/
theorem primalObj_smul (P : MultiBlockSDP B Idx m) (r : ℝ)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.primalObj (r • X) = r * P.primalObj X := by
  simp only [primalObj_apply, inner_smul_right]

/-- Primal optimal value `inf_{X ∈ P.spectrahedron} ⟨C, X⟩` in `EReal`. -/
noncomputable def primalOptVal (P : MultiBlockSDP B Idx m) : EReal :=
  (ProperCone.multiBlockPsdCone Idx).primalOptVal P.primalMap P.rhs P.cost

/-- Definitional equality for `MultiBlockSDP.primalOptVal`. -/
theorem primalOptVal_def (P : MultiBlockSDP B Idx m) :
    P.primalOptVal = (ProperCone.multiBlockPsdCone Idx).primalOptVal P.primalMap P.rhs P.cost := by
  rfl

/-- Every point in `P.spectrahedron` upper-bounds `P.primalOptVal`. -/
theorem primalOptVal_le_of_mem_spectrahedron {P : MultiBlockSDP B Idx m}
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} (hX : X ∈ P.spectrahedron) :
    P.primalOptVal ≤ (P.primalObj X : EReal) := by
  rw [primalOptVal_def, primalObj_apply]
  rw [spectrahedron_def] at hX
  exact ProperCone.primalOptVal_le_of_mem hX

/-- Primal optimality predicate on `P`. -/
def IsPrimalOptimal (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : Prop :=
  (ProperCone.multiBlockPsdCone Idx).IsPrimalOptimal P.primalMap P.rhs P.cost X

/-- Definitional equality for `MultiBlockSDP.IsPrimalOptimal`. -/
theorem isPrimalOptimal_def (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.IsPrimalOptimal X =
      (ProperCone.multiBlockPsdCone Idx).IsPrimalOptimal P.primalMap P.rhs P.cost X := by rfl

/-- Characterization of primal optimality via `P.spectrahedron` and `P.primalObj`. -/
@[simp, grind =] theorem isPrimalOptimal_iff {P : MultiBlockSDP B Idx m}
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} :
    P.IsPrimalOptimal X ↔
      X ∈ P.spectrahedron ∧ ∀ X' ∈ P.spectrahedron, P.primalObj X ≤ P.primalObj X' := by rfl

/-- Primal optimality holds iff `X ∈ P.spectrahedron` and `P.primalOptVal = P.primalObj X`. -/
theorem isPrimalOptimal_iff_primalOptVal_eq {P : MultiBlockSDP B Idx m}
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} :
    P.IsPrimalOptimal X ↔ X ∈ P.spectrahedron ∧ P.primalOptVal = (P.primalObj X : EReal) := by
  rw [isPrimalOptimal_def, spectrahedron_def, primalOptVal_def, primalObj_apply]
  exact ProperCone.isPrimalOptimal_iff_primalOptVal_eq

/-- Linear dual objective `⟨b, y⟩` of `P`. -/
noncomputable def dualObj (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ P.rhs y

/-- Unapplied definitional equality for `MultiBlockSDP.dualObj`. -/
theorem dualObj_def (P : MultiBlockSDP B Idx m) : P.dualObj = fun y ↦ inner ℝ P.rhs y := by rfl

/-- Pointwise evaluation of `MultiBlockSDP.dualObj`. -/
@[simp, grind =] theorem dualObj_apply (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m)) :
    P.dualObj y = inner ℝ P.rhs y := by rfl

/-- Joint dual pair feasibility `𝒜*(y) + S = C` and `S ∈ 𝒦` for `(y, S)`. -/
def IsDualPairFeasible (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : Prop :=
  P.primalMap.adjoint y + S = P.cost ∧ S ∈ ProperCone.multiBlockPsdCone Idx

/-- Definitional equality for `MultiBlockSDP.IsDualPairFeasible`. -/
theorem isDualPairFeasible_def (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.IsDualPairFeasible y S =
      (P.primalMap.adjoint y + S = P.cost ∧ S ∈ ProperCone.multiBlockPsdCone Idx) := by rfl

/-- Characterization of `MultiBlockSDP.IsDualPairFeasible`. -/
@[simp, grind =] theorem isDualPairFeasible_iff {P : MultiBlockSDP B Idx m}
    {y : EuclideanSpace ℝ (Fin m)} {S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} :
    P.IsDualPairFeasible y S ↔
      P.primalMap.adjoint y + S = P.cost ∧ S ∈ ProperCone.multiBlockPsdCone Idx := by rfl

/-- Bridge between `IsDualPairFeasible y S` and conic `ProperCone.dualFeasible` membership. -/
theorem isDualPairFeasible_iff_mem_dualFeasible {P : MultiBlockSDP B Idx m}
    {y : EuclideanSpace ℝ (Fin m)} {S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} :
    P.IsDualPairFeasible y S ↔
      S = P.cost - P.primalMap.adjoint y ∧
        y ∈ (ProperCone.multiBlockPsdCone Idx).dualFeasible P.primalMap P.cost := by
  rw [isDualPairFeasible_iff, ProperCone.mem_dualFeasible_iff,
    ProperCone.innerDual_multiBlockPsdCone]
  refine ⟨fun ⟨heq, hS⟩ ↦ ?_, fun ⟨hS_eq, hS⟩ ↦ ?_⟩
  · have hS_eq : S = P.cost - P.primalMap.adjoint y := eq_sub_of_add_eq' heq
    exact ⟨hS_eq, hS_eq ▸ hS⟩
  · subst hS_eq; exact ⟨by abel, hS⟩

/-- Dual optimal value `sup_{y, S} ⟨b, y⟩` in `EReal`. -/
noncomputable def dualOptVal (P : MultiBlockSDP B Idx m) : EReal :=
  (ProperCone.multiBlockPsdCone Idx).dualOptVal P.primalMap P.rhs P.cost

/-- Definitional equality for `MultiBlockSDP.dualOptVal`. -/
theorem dualOptVal_def (P : MultiBlockSDP B Idx m) :
    P.dualOptVal = (ProperCone.multiBlockPsdCone Idx).dualOptVal P.primalMap P.rhs P.cost := by rfl

/-- Dual optimality predicate on `P`. -/
def IsDualOptimal (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  (ProperCone.multiBlockPsdCone Idx).IsDualOptimal P.primalMap P.rhs P.cost y

/-- Definitional equality for `MultiBlockSDP.IsDualOptimal`. -/
theorem isDualOptimal_def (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m)) :
    P.IsDualOptimal y =
      (ProperCone.multiBlockPsdCone Idx).IsDualOptimal P.primalMap P.rhs P.cost y := by rfl

/-- Characterization of `MultiBlockSDP.IsDualOptimal` via `ProperCone.dualFeasible`. -/
@[simp, grind =] theorem isDualOptimal_iff {P : MultiBlockSDP B Idx m}
    {y : EuclideanSpace ℝ (Fin m)} :
    P.IsDualOptimal y ↔
      y ∈ (ProperCone.multiBlockPsdCone Idx).dualFeasible P.primalMap P.cost ∧
        ∀ y' ∈ (ProperCone.multiBlockPsdCone Idx).dualFeasible P.primalMap P.cost,
          P.dualObj y' ≤ P.dualObj y := by rfl

/-- Primal Slater strict feasibility condition on `P`. -/
def HasPrimalSlater (P : MultiBlockSDP B Idx m) : Prop :=
  (ProperCone.multiBlockPsdCone Idx).HasPrimalSlater P.primalMap P.rhs

/-- Definitional equality for `MultiBlockSDP.HasPrimalSlater`. -/
theorem hasPrimalSlater_def (P : MultiBlockSDP B Idx m) :
    P.HasPrimalSlater = (ProperCone.multiBlockPsdCone Idx).HasPrimalSlater P.primalMap P.rhs := by
  rfl

/-- Primal Slater holds iff there exists a blockwise positive definite `X` with `𝒜(X) = b`. -/
theorem hasPrimalSlater_iff_posDef {P : MultiBlockSDP B Idx m} :
    P.HasPrimalSlater ↔ ∃ X, (∀ b, (X.ofLp b).toMatrix.PosDef) ∧ P.primalMap X = P.rhs := by
  simp [hasPrimalSlater_def]

/-- Primal Slater strict feasibility implies nonemptiness of `P.spectrahedron`. -/
theorem HasPrimalSlater.spectrahedron_nonempty {P : MultiBlockSDP B Idx m}
    (h : P.HasPrimalSlater) : P.spectrahedron.Nonempty := by
  rw [spectrahedron_def]; rw [hasPrimalSlater_def] at h
  exact ProperCone.HasPrimalSlater.primalFeasible_nonempty h

/-- Dual Slater strict feasibility condition on `P`. -/
def HasDualSlater (P : MultiBlockSDP B Idx m) : Prop :=
  (ProperCone.multiBlockPsdCone Idx).HasDualSlater P.primalMap P.cost

/-- Definitional equality for `MultiBlockSDP.HasDualSlater`. -/
theorem hasDualSlater_def (P : MultiBlockSDP B Idx m) :
    P.HasDualSlater = (ProperCone.multiBlockPsdCone Idx).HasDualSlater P.primalMap P.cost := by rfl

/-- Dual Slater holds iff there exists `y` whose slack `C - 𝒜*(y)` is blockwise positive
definite. -/
theorem hasDualSlater_iff_posDef {P : MultiBlockSDP B Idx m} :
    P.HasDualSlater ↔ ∃ y : EuclideanSpace ℝ (Fin m),
      ∀ b, ((P.cost - P.primalMap.adjoint y).ofLp b).toMatrix.PosDef := by
  simp [hasDualSlater_def]

/-- Karush-Kuhn-Tucker (KKT) conditions for `(X, y, S)` on `P`: primal feasibility, dual pair
feasibility, and complementary slackness `⟨X, S⟩ = 0`. -/
def IsKKT (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : Prop :=
  X ∈ P.spectrahedron ∧ P.IsDualPairFeasible y S ∧ inner ℝ X S = 0

/-- Definitional equality for `MultiBlockSDP.IsKKT`. -/
theorem isKKT_def (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.IsKKT X y S = (X ∈ P.spectrahedron ∧ P.IsDualPairFeasible y S ∧ inner ℝ X S = 0) := by rfl

/-- Characterization of `MultiBlockSDP.IsKKT`. -/
@[simp, grind =] theorem isKKT_iff {P : MultiBlockSDP B Idx m}
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)}
    {S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} :
    P.IsKKT X y S ↔ X ∈ P.spectrahedron ∧ P.IsDualPairFeasible y S ∧ inner ℝ X S = 0 := by rfl

/-- Pointwise weak SDP duality: `⟨b, y⟩ ≤ ⟨C, X⟩` for primal feasible `X` and dual feasible
`(y, S)`. -/
theorem weak_duality {P : MultiBlockSDP B Idx m}
    {X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)}
    (hX : X ∈ P.spectrahedron) (hd : P.IsDualPairFeasible y S) :
    P.dualObj y ≤ P.primalObj X := by
  rw [dualObj_apply, primalObj_apply]; rw [spectrahedron_def] at hX
  exact ProperCone.weak_duality_of_mem hX (isDualPairFeasible_iff_mem_dualFeasible.mp hd).2

/-- Unconditional weak SDP duality in `EReal`: `P.dualOptVal ≤ P.primalOptVal`. -/
theorem dualOptVal_le_primalOptVal (P : MultiBlockSDP B Idx m) :
    P.dualOptVal ≤ P.primalOptVal := by
  rw [dualOptVal_def, primalOptVal_def]
  exact (ProperCone.multiBlockPsdCone Idx).dualOptVal_le_primalOptVal P.primalMap P.rhs P.cost

/-- Strong SDP duality under primal Slater strict feasibility. -/
theorem HasPrimalSlater.dualOptVal_eq_primalOptVal {P : MultiBlockSDP B Idx m}
    (h : P.HasPrimalSlater) : P.dualOptVal = P.primalOptVal := by
  rw [dualOptVal_def, primalOptVal_def]; rw [hasPrimalSlater_def] at h
  exact ProperCone.HasPrimalSlater.dualOptVal_eq_primalOptVal h

/-- Dual attainment under primal Slater strict feasibility when `⊥ < P.primalOptVal`. -/
theorem HasPrimalSlater.exists_dualOptimal_of_bot_lt {P : MultiBlockSDP B Idx m}
    (h : P.HasPrimalSlater) (hfin : ⊥ < P.primalOptVal) :
    ∃ y : EuclideanSpace ℝ (Fin m), P.IsDualOptimal y ∧ (P.dualObj y : EReal) = P.primalOptVal := by
  rw [hasPrimalSlater_def] at h; rw [primalOptVal_def] at hfin ⊢
  simpa only [isDualOptimal_def, dualObj_apply] using
    ProperCone.HasPrimalSlater.exists_isDualOptimal_of_bot_lt_primalOptVal h hfin

/-- Strong SDP duality under dual Slater strict feasibility. -/
theorem HasDualSlater.dualOptVal_eq_primalOptVal {P : MultiBlockSDP B Idx m}
    (h : P.HasDualSlater) : P.dualOptVal = P.primalOptVal := by
  rw [dualOptVal_def, primalOptVal_def]; rw [hasDualSlater_def] at h
  exact ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal h

/-- Primal attainment under dual Slater strict feasibility when `P.spectrahedron` is nonempty. -/
theorem HasDualSlater.exists_primalOptimal_of_spectrahedron_nonempty {P : MultiBlockSDP B Idx m}
    (h : P.HasDualSlater) (hne : P.spectrahedron.Nonempty) :
    ∃ X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b),
      P.IsPrimalOptimal X ∧ (P.primalObj X : EReal) = P.dualOptVal := by
  rw [hasDualSlater_def] at h; rw [spectrahedron_def] at hne; rw [dualOptVal_def]
  simpa only [isPrimalOptimal_def, primalObj_apply] using
    ProperCone.HasDualSlater.exists_isPrimalOptimal_of_primalFeasible_nonempty h hne

/-- The KKT conditions imply zero duality gap `P.primalObj X = P.dualObj y` via the inner-product
chain `0 = ⟨X, S⟩ = ⟨X, C - 𝒜*(y)⟩ = ⟨C, X⟩ - ⟨𝒜(X), y⟩ = ⟨C, X⟩ - ⟨b, y⟩`. -/
theorem IsKKT.primalObj_eq_dualObj {P : MultiBlockSDP B Idx m}
    {X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)}
    (h : P.IsKKT X y S) : P.primalObj X = P.dualObj y := by
  rw [isKKT_iff, mem_spectrahedron_iff, isDualPairFeasible_iff] at h
  have hS : S = P.cost - P.primalMap.adjoint y := eq_sub_of_add_eq' h.2.1.1
  have hchain : (0 : ℝ) = P.primalObj X - P.dualObj y :=
    calc
      (0 : ℝ) = inner ℝ X S := h.2.2.symm
      _ = inner ℝ X (P.cost - P.primalMap.adjoint y) := by rw [hS]
      _ = inner ℝ P.cost X - inner ℝ (P.primalMap X) y := by
            rw [inner_sub_right, real_inner_comm X P.cost, ContinuousLinearMap.adjoint_inner_right]
      _ = P.primalObj X - P.dualObj y := by rw [h.1.2, primalObj_apply, dualObj_apply]
  exact sub_eq_zero.mp hchain.symm

/-- Necessary and sufficient KKT characterization of simultaneous primal-dual optimality and strong
duality. -/
theorem isKKT_iff_optimal_and_strong_duality {P : MultiBlockSDP B Idx m}
    {X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)} :
    P.IsKKT X y S ↔
      P.IsPrimalOptimal X ∧ P.IsDualOptimal y ∧ S = P.cost - P.primalMap.adjoint y ∧
        P.primalOptVal = P.dualOptVal := by
  rw [isKKT_iff, isDualPairFeasible_iff_mem_dualFeasible, spectrahedron_def, isPrimalOptimal_def,
    isDualOptimal_def, primalOptVal_def, dualOptVal_def]
  refine ⟨fun ⟨hX, ⟨hS, hy⟩, hcompl⟩ ↦ ?_, fun ⟨hXOpt, hyOpt, hS, hgap⟩ ↦ ?_⟩
  · subst hS
    obtain ⟨hXOpt, hyOpt, hgap⟩ :=
      ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff.mpr ⟨hX, hy, hcompl⟩
    exact ⟨hXOpt, hyOpt, rfl, hgap⟩
  · subst hS
    obtain ⟨hX, hy, hcompl⟩ :=
      ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff.mp ⟨hXOpt, hyOpt, hgap⟩
    exact ⟨hX, ⟨rfl, hy⟩, hcompl⟩

/-- Relative primal feasibility residual `‖𝒜(X) - b‖ / (1 + ‖b‖)`. -/
noncomputable def pfeas (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : ℝ :=
  ‖P.primalMap X - P.rhs‖ / (1 + ‖P.rhs‖)

/-- Definitional formula for `MultiBlockSDP.pfeas`. -/
theorem pfeas_def (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.pfeas X = ‖P.primalMap X - P.rhs‖ / (1 + ‖P.rhs‖) := by rfl

/-- Nonnegativity of `MultiBlockSDP.pfeas`. -/
theorem pfeas_nonneg (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : 0 ≤ P.pfeas X := by
  rw [pfeas_def]; positivity

/-- Relative dual feasibility residual `blockSumNorm (𝒜*(y) + S - C) / (1 + blockSumNorm C)`. -/
noncomputable def dfeas (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : ℝ :=
  blockSumNorm (P.primalMap.adjoint y + S - P.cost) / (1 + blockSumNorm P.cost)

/-- Definitional formula for `MultiBlockSDP.dfeas`. -/
theorem dfeas_def (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.dfeas y S = blockSumNorm (P.primalMap.adjoint y + S - P.cost) / (1 + blockSumNorm P.cost) :=
  by rfl

/-- Nonnegativity of `MultiBlockSDP.dfeas`. -/
theorem dfeas_nonneg (P : MultiBlockSDP B Idx m) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : 0 ≤ P.dfeas y S := by
  rw [dfeas_def]
  exact div_nonneg (blockSumNorm_nonneg _) (by linarith [blockSumNorm_nonneg P.cost])

/-- Relative duality gap residual `|⟨C, X⟩ - ⟨b, y⟩| / (1 + |⟨C, X⟩| + |⟨b, y⟩|)`. -/
noncomputable def dualityGapRes (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  |P.primalObj X - P.dualObj y| / (1 + |P.primalObj X| + |P.dualObj y|)

/-- Definitional formula for `MultiBlockSDP.dualityGapRes`. -/
theorem dualityGapRes_def (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    P.dualityGapRes X y = |P.primalObj X - P.dualObj y| / (1 + |P.primalObj X| + |P.dualObj y|) :=
  by rfl

/-- Nonnegativity of `MultiBlockSDP.dualityGapRes`. -/
theorem dualityGapRes_nonneg (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ P.dualityGapRes X y := by
  rw [dualityGapRes_def, ← relSuboptimality_def]
  exact relSuboptimality_nonneg (P.primalObj X) (P.dualObj y)

/-- Maximum relative KKT residual `max (P.pfeas X) (max (P.dfeas y S) (P.dualityGapRes X y))`. -/
noncomputable def maxKKTResidual (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : ℝ :=
  max (P.pfeas X) (max (P.dfeas y S) (P.dualityGapRes X y))

/-- Definitional formula for `MultiBlockSDP.maxKKTResidual`. -/
theorem maxKKTResidual_def (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.maxKKTResidual X y S = max (P.pfeas X) (max (P.dfeas y S) (P.dualityGapRes X y)) := by rfl

/-- Nonnegativity of `MultiBlockSDP.maxKKTResidual`. -/
theorem maxKKTResidual_nonneg (P : MultiBlockSDP B Idx m)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : 0 ≤ P.maxKKTResidual X y S := by
  rw [maxKKTResidual_def]; exact le_max_of_le_left (P.pfeas_nonneg X)

/-- For blockwise PSD `X` and `S`, the maximum KKT residual vanishes iff `(X, y, S)` satisfies the
exact KKT conditions `P.IsKKT X y S`. -/
theorem maxKKTResidual_eq_zero_iff_isKKT (P : MultiBlockSDP B Idx m)
    {X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} (y : EuclideanSpace ℝ (Fin m))
    (hX : X ∈ ProperCone.multiBlockPsdCone Idx) (hS : S ∈ ProperCone.multiBlockPsdCone Idx) :
    P.maxKKTResidual X y S = 0 ↔ P.IsKKT X y S := by
  have hp_pos : 0 < 1 + ‖P.rhs‖ := by positivity
  have hd_pos : 0 < 1 + blockSumNorm P.cost := by linarith [blockSumNorm_nonneg P.cost]
  have hp0 : P.pfeas X = 0 ↔ P.primalMap X = P.rhs := by
    rw [pfeas_def, div_eq_zero_iff, norm_sub_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hp_pos.ne', Or.inl⟩
  have hd0 : P.dfeas y S = 0 ↔ P.primalMap.adjoint y + S = P.cost := by
    rw [dfeas_def, div_eq_zero_iff, blockSumNorm_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hd_pos.ne', Or.inl⟩
  have hg0 : P.dualityGapRes X y = 0 ↔ P.primalObj X = P.dualObj y := by
    rw [dualityGapRes_def, ← relSuboptimality_def]; exact relSuboptimality_eq_zero_iff
  refine ⟨fun hmax ↦ ?_, fun hkkt ↦ ?_⟩
  · have hle : max (P.pfeas X) (max (P.dfeas y S) (P.dualityGapRes X y)) ≤ 0 := by
      rw [← maxKKTResidual_def, hmax]
    obtain ⟨hp_le, hdg_le⟩ := max_le_iff.mp hle
    obtain ⟨hd_le, hg_le⟩ := max_le_iff.mp hdg_le
    have hpr : P.primalMap X = P.rhs := hp0.mp (le_antisymm hp_le (P.pfeas_nonneg X))
    have hdu : P.primalMap.adjoint y + S = P.cost := hd0.mp (le_antisymm hd_le (P.dfeas_nonneg y S))
    have hgap : P.primalObj X = P.dualObj y :=
      hg0.mp (le_antisymm hg_le (P.dualityGapRes_nonneg X y))
    have hspec : X ∈ (ProperCone.multiBlockPsdCone Idx).primalFeasible P.primalMap P.rhs :=
      ⟨hX, hpr⟩
    have hS_eq : S = P.cost - P.primalMap.adjoint y := eq_sub_of_add_eq' hdu
    rw [isKKT_iff, mem_spectrahedron_iff, isDualPairFeasible_iff]
    refine ⟨⟨hX, hpr⟩, ⟨hdu, hS⟩, ?_⟩
    rw [hS_eq, ← ProperCone.sub_inner_eq_inner_dualSlack hspec, ← primalObj_apply, ← dualObj_apply]
    exact sub_eq_zero.mpr hgap
  · have hkkt' := hkkt
    rw [isKKT_iff, mem_spectrahedron_iff, isDualPairFeasible_iff] at hkkt'
    rw [maxKKTResidual_def, hp0.mpr hkkt'.1.2, hd0.mpr hkkt'.2.1.1,
      hg0.mpr hkkt.primalObj_eq_dualObj, max_self, max_self]
end Core

end MultiBlockSDP

/-! ### Combinatorial Counts and Dense Lasserre Hierarchy -/

/-- Dimension `n * (n + 1) / 2` of the space of `n × n` real symmetric matrices. -/
def triNum (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Unapplied definitional equality for `triNum`. -/
theorem triNum_def : triNum = fun n ↦ n * (n + 1) / 2 := by rfl

/-- Pointwise evaluation of `triNum`. -/
@[simp, grind =] theorem triNum_apply (n : ℕ) : triNum n = n * (n + 1) / 2 := by rfl

/-- Dimension `(d + κ).choose κ` of the dense monomial vector of degree at most `κ` in `d`
variables. -/
def denseMonomialCount (d κ : ℕ) : ℕ := (d + κ).choose κ

/-- Unapplied definitional equality for `denseMonomialCount`. -/
theorem denseMonomialCount_def : denseMonomialCount = fun d κ ↦ (d + κ).choose κ := by rfl

/-- Pointwise evaluation of `denseMonomialCount`. -/
@[simp, grind =] theorem denseMonomialCount_apply (d κ : ℕ) :
    denseMonomialCount d κ = (d + κ).choose κ := by rfl

/-- Cardinality of `BoundedDegreeIndex (Fin d) κ` matches `denseMonomialCount d κ`. -/
theorem card_boundedDegreeIndex_fin_eq_denseMonomialCount (d κ : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin d) κ) = denseMonomialCount d κ := by
  rw [card_boundedDegreeIndex, Fintype.card_fin, denseMonomialCount_apply, Nat.add_comm κ d,
    Nat.choose_symm_add]

/-- Number `triNum (denseMonomialCount d κ) - denseMonomialCount d (2 * κ) + 1` of affine moment
constraints in the order-`κ` dense Lasserre relaxation in `d` variables. -/
def denseMomentConstraintCount (d κ : ℕ) : ℕ :=
  triNum (denseMonomialCount d κ) - denseMonomialCount d (2 * κ) + 1

/-- Unapplied definitional equality for `denseMomentConstraintCount`. -/
theorem denseMomentConstraintCount_def :
    denseMomentConstraintCount =
      fun d κ ↦ triNum (denseMonomialCount d κ) - denseMonomialCount d (2 * κ) + 1 := by rfl

/-- Pointwise evaluation of `denseMomentConstraintCount`. -/
@[simp, grind =] theorem denseMomentConstraintCount_apply (d κ : ℕ) :
    denseMomentConstraintCount d κ =
      triNum (denseMonomialCount d κ) - denseMonomialCount d (2 * κ) + 1 := by rfl

/-- Lower-bound monotonicity and asymptotic convergence from below of the dense Lasserre hierarchy
for an Archimedean polynomial optimization problem on `Fin d` with finite optimal value. -/
theorem lasserre_hierarchy_convergence {d lh lg : ℕ}
    (P : SemialgebraicPOP (Fin d) (Fin lh) (Fin lg))
    (hbot : P.popInf ≠ ⊥) (htop : P.popInf ≠ ⊤) (hA : P.IsArchimedean) :
    (∀ κ : ℕ, P.minOrder ≤ κ → P.lasserreOptVal κ ≤ P.popInf) ∧
      (∀ κ₁ κ₂ : ℕ, P.minOrder ≤ κ₁ → κ₁ ≤ κ₂ →
        P.lasserreOptVal κ₁ ≤ P.lasserreOptVal κ₂) ∧
      Filter.Tendsto P.lasserreOptVal Filter.atTop (𝓝 P.popInf) ∧
      Filter.Tendsto (fun κ ↦ (P.lasserreOptVal κ).toReal) Filter.atTop (𝓝 P.popInf.toReal) :=
  ⟨fun _ hκ ↦ P.lasserreOptVal_le_popInf hκ,
    fun _ _ hmin hκ ↦ P.lasserreOptVal_mono hmin hκ,
    P.tendsto_lasserreOptVal_atTop hA,
    (EReal.tendsto_toReal htop hbot).comp (P.tendsto_lasserreOptVal_atTop hA)⟩

/-- Rank-one global-minimizer correspondence for the dense Lasserre hierarchy when exactness
`P.lasserreOptVal κ = P.popInf` holds at order `κ ≥ P.minOrder`: every global minimizer lifts to
an optimal moment vector with moment matrix `pointEvalMatrix κ xStar`, and every optimal moment
vector with rank-one moment matrix arises uniquely in this way from a global minimizer. -/
theorem lasserre_hierarchy_rank_one_solutions {d lh lg κ : ℕ}
    (P : SemialgebraicPOP (Fin d) (Fin lh) (Fin lg))
    (hκ : P.minOrder ≤ κ) (hexact : P.lasserreOptVal κ = P.popInf) :
    (∀ xStar : Fin d → ℝ, P.IsGlobalMinimizer xStar →
      P.IsLasserreOptimal κ (pointEvalMoments κ xStar) ∧
        momentMatrix κ (truncatedRieszMap κ (pointEvalMoments κ xStar)) =
          pointEvalMatrix κ xStar) ∧
      (∀ y : BoundedDegreeIndex (Fin d) (2 * κ) → ℝ,
        P.IsLasserreOptimal κ y →
        (momentMatrix κ (truncatedRieszMap κ y)).rank = 1 →
        ∃! xStar : Fin d → ℝ,
          P.IsGlobalMinimizer xStar ∧
            y = pointEvalMoments κ xStar ∧
            momentMatrix κ (truncatedRieszMap κ y) = pointEvalMatrix κ xStar) := by
  refine ⟨fun xStar hx ↦ ?_, fun y hy hr ↦ ?_⟩
  · obtain ⟨hopt, hmat, -⟩ := P.isLasserreOptimal_pointEvalMoments hκ hexact hx
    exact ⟨hopt, hmat⟩
  · obtain ⟨-, hmin, hy_eq⟩ := P.lasserreOptVal_eq_of_rank_eq_one hκ hy hr
    let x₀ : Fin d → ℝ := fun i ↦ truncatedRieszMap κ y (MvPolynomial.X i)
    have hM : momentMatrix κ (truncatedRieszMap κ y) = pointEvalMatrix κ x₀ := by
      conv_lhs => rw [hy_eq]
      exact momentMatrix_pointEvalMoments_eq_pointEvalMatrix κ x₀
    exact ⟨x₀, ⟨hmin, hy_eq, hM⟩, fun _ ⟨_, _, hM'⟩ ↦
      pointEvalMatrix_injective (Or.inl (P.one_le_minOrder.trans hκ)) (hM'.symm.trans hM)⟩

/-- Rank-one optimality certificate for the dense Lasserre hierarchy: if an optimal order-`κ`
moment solution `y` (`κ ≥ P.minOrder`) has rank-one moment matrix, then the relaxation is exact
(`P.lasserreOptVal κ = P.popInf`). -/
theorem lasserre_hierarchy_optimality_certificate {d lh lg κ : ℕ}
    (P : SemialgebraicPOP (Fin d) (Fin lh) (Fin lg)) (hκ : P.minOrder ≤ κ)
    {y : BoundedDegreeIndex (Fin d) (2 * κ) → ℝ} (hy : P.IsLasserreOptimal κ y)
    (hr : (momentMatrix κ (truncatedRieszMap κ y)).rank = 1) :
    P.lasserreOptVal κ = P.popInf :=
  (P.lasserreOptVal_eq_of_rank_eq_one hκ hy hr).1

/-! ### Outlier-Robust Estimation and Binary Truncated Least Squares -/

/-- Outlier-robust geometric M-estimation problem over `x ∈ domain ⊆ ℝ^d` given `N` measurements
`meas : Fin N → Z`, residual map `residual`, positive thresholds `beta`, and `regularizer`. -/
@[ext]
structure RobustEstProblem (d N : ℕ) (Z : Type*) where
  /-- Feasible geometric model domain `𝒳 ⊆ ℝ^d`. -/
  domain : Set (Fin d → ℝ)
  /-- Observed measurements `z_1, ..., z_N ∈ Z`. -/
  meas : Fin N → Z
  /-- Scalar measurement residual `r(x, z)`. -/
  residual : (Fin d → ℝ) → Z → ℝ
  /-- Inlier/outlier residual thresholds `β_1, ..., β_N`. -/
  beta : Fin N → ℝ
  /-- Regularization function `ψ(x)`. -/
  regularizer : (Fin d → ℝ) → ℝ

namespace RobustEstProblem
variable {d N : ℕ} {Z : Type*}

/-- Strict positivity `0 < R.beta i` of all measurement inlier thresholds. -/
def HasPosBeta (R : RobustEstProblem d N Z) : Prop := ∀ i : Fin N, 0 < R.beta i

/-- Definitional equality for `RobustEstProblem.HasPosBeta`. -/
theorem hasPosBeta_def (R : RobustEstProblem d N Z) :
    R.HasPosBeta = ∀ i : Fin N, 0 < R.beta i := by rfl

/-- Characterization of `RobustEstProblem.HasPosBeta`. -/
@[simp, grind =] theorem hasPosBeta_iff {R : RobustEstProblem d N Z} :
    R.HasPosBeta ↔ ∀ i : Fin N, 0 < R.beta i := by rfl

/-- M-estimation objective `(∑ i, ρ (r(x, z_i), β_i)) + ψ(x)` for a robust cost `ρ`. -/
def objective (R : RobustEstProblem d N Z) (ρ : ℝ → ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin N, ρ (R.residual x (R.meas i)) (R.beta i)) + R.regularizer x

/-- Unapplied definitional equality for `RobustEstProblem.objective`. -/
theorem objective_def (R : RobustEstProblem d N Z) (ρ : ℝ → ℝ → ℝ) :
    R.objective ρ =
      fun x ↦ (∑ i : Fin N, ρ (R.residual x (R.meas i)) (R.beta i)) + R.regularizer x := by rfl

/-- Pointwise evaluation of `RobustEstProblem.objective`. -/
@[simp, grind =] theorem objective_apply (R : RobustEstProblem d N Z) (ρ : ℝ → ℝ → ℝ)
    (x : Fin d → ℝ) :
    R.objective ρ x =
      (∑ i : Fin N, ρ (R.residual x (R.meas i)) (R.beta i)) + R.regularizer x := by rfl

/-- Optimal M-estimation value `inf_{x ∈ R.domain} R.objective ρ x` in `EReal`. -/
noncomputable def optVal (R : RobustEstProblem d N Z) (ρ : ℝ → ℝ → ℝ) : EReal :=
  sInf ((fun x ↦ (R.objective ρ x : EReal)) '' R.domain)

/-- Definitional `sInf` formula for `RobustEstProblem.optVal`. -/
theorem optVal_def (R : RobustEstProblem d N Z) (ρ : ℝ → ℝ → ℝ) :
    R.optVal ρ = sInf ((fun x ↦ (R.objective ρ x : EReal)) '' R.domain) := by rfl

/-- Every feasible model `x ∈ R.domain` upper-bounds `R.optVal ρ`. -/
theorem optVal_le_objective {R : RobustEstProblem d N Z} (ρ : ℝ → ℝ → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ R.domain) : R.optVal ρ ≤ (R.objective ρ x : EReal) := by
  rw [optVal_def]; exact sInf_le ⟨x, hx, rfl⟩

/-- Global minimizer predicate for `R` with robust loss `ρ`. -/
def IsGlobalMinimizer (R : RobustEstProblem d N Z) (ρ : ℝ → ℝ → ℝ) (x : Fin d → ℝ) : Prop :=
  x ∈ R.domain ∧ ∀ x' ∈ R.domain, R.objective ρ x ≤ R.objective ρ x'

/-- Definitional equality for `RobustEstProblem.IsGlobalMinimizer`. -/
theorem isGlobalMinimizer_def (R : RobustEstProblem d N Z) (ρ : ℝ → ℝ → ℝ) (x : Fin d → ℝ) :
    R.IsGlobalMinimizer ρ x =
      (x ∈ R.domain ∧ ∀ x' ∈ R.domain, R.objective ρ x ≤ R.objective ρ x') := by rfl

/-- Characterization of `RobustEstProblem.IsGlobalMinimizer`. -/
@[simp, grind =] theorem isGlobalMinimizer_iff {R : RobustEstProblem d N Z} {ρ : ℝ → ℝ → ℝ}
    {x : Fin d → ℝ} :
    R.IsGlobalMinimizer ρ x ↔
      x ∈ R.domain ∧ ∀ x' ∈ R.domain, R.objective ρ x ≤ R.objective ρ x' := by rfl

/-- Global optimality holds iff `x ∈ R.domain` and `R.optVal ρ = R.objective ρ x`. -/
theorem isGlobalMinimizer_iff_optVal_eq {R : RobustEstProblem d N Z} {ρ : ℝ → ℝ → ℝ}
    {x : Fin d → ℝ} :
    R.IsGlobalMinimizer ρ x ↔ x ∈ R.domain ∧ R.optVal ρ = (R.objective ρ x : EReal) := by
  rw [isGlobalMinimizer_iff, optVal_def]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm (sInf_le ⟨x, hx, rfl⟩)
    (le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun x' hx' ↦
      EReal.coe_le_coe_iff.mpr (hle x' hx'))⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun x' hx' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ sInf_le ⟨x', hx', rfl⟩)⟩⟩
end RobustEstProblem

/-- Polynomial residual, regularization, and basic closed semialgebraic domain expressibility for
an outlier-robust estimation problem `R : RobustEstProblem d N Z`. -/
def IsPolyExpressibleRobust {d N : ℕ} {Z : Type*} (R : RobustEstProblem d N Z) : Prop :=
  (∀ i : Fin N, ∃ q : MvPolynomial (Fin d) ℝ,
    ∀ x : Fin d → ℝ, (R.residual x (R.meas i)) ^ 2 = MvPolynomial.eval x q) ∧
    (∃ ψp : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℝ, R.regularizer x = MvPolynomial.eval x ψp) ∧
    ∃ (lh lg : ℕ) (h : Fin lh → MvPolynomial (Fin d) ℝ) (g : Fin lg → MvPolynomial (Fin d) ℝ),
      R.domain = {x : Fin d → ℝ |
        (∀ i, MvPolynomial.eval x (h i) = 0) ∧ (∀ j, 0 ≤ MvPolynomial.eval x (g j))}

/-- Definitional equality for `IsPolyExpressibleRobust`. -/
theorem isPolyExpressibleRobust_def {d N : ℕ} {Z : Type*} (R : RobustEstProblem d N Z) :
    IsPolyExpressibleRobust R =
      ((∀ i : Fin N, ∃ q : MvPolynomial (Fin d) ℝ,
        ∀ x : Fin d → ℝ, (R.residual x (R.meas i)) ^ 2 = MvPolynomial.eval x q) ∧
        (∃ ψp : MvPolynomial (Fin d) ℝ,
          ∀ x : Fin d → ℝ, R.regularizer x = MvPolynomial.eval x ψp) ∧
        ∃ (lh lg : ℕ) (h : Fin lh → MvPolynomial (Fin d) ℝ)
          (g : Fin lg → MvPolynomial (Fin d) ℝ),
          R.domain = {x : Fin d → ℝ |
            (∀ i, MvPolynomial.eval x (h i) = 0) ∧ (∀ j, 0 ≤ MvPolynomial.eval x (g j))}) := by
  rfl

/-- Characterization of `IsPolyExpressibleRobust`. -/
@[simp, grind =] theorem isPolyExpressibleRobust_iff {d N : ℕ} {Z : Type*}
    {R : RobustEstProblem d N Z} :
    IsPolyExpressibleRobust R ↔
      (∀ i : Fin N, ∃ q : MvPolynomial (Fin d) ℝ,
        ∀ x : Fin d → ℝ, (R.residual x (R.meas i)) ^ 2 = MvPolynomial.eval x q) ∧
        (∃ ψp : MvPolynomial (Fin d) ℝ,
          ∀ x : Fin d → ℝ, R.regularizer x = MvPolynomial.eval x ψp) ∧
        ∃ (lh lg : ℕ) (h : Fin lh → MvPolynomial (Fin d) ℝ)
          (g : Fin lg → MvPolynomial (Fin d) ℝ),
          R.domain = {x : Fin d → ℝ |
            (∀ i, MvPolynomial.eval x (h i) = 0) ∧ (∀ j, 0 ≤ MvPolynomial.eval x (g j))} := by
  rfl

/-- Truncated least squares (TLS) robust cost `min (r ^ 2 / β ^ 2) 1`. -/
noncomputable def tlsCost (r β : ℝ) : ℝ := min (r ^ 2 / β ^ 2) 1

/-- Unapplied definitional equality for `tlsCost`. -/
theorem tlsCost_def : tlsCost = fun r β ↦ min (r ^ 2 / β ^ 2) 1 := by rfl

/-- Pointwise evaluation of `tlsCost`. -/
@[simp, grind =] theorem tlsCost_apply (r β : ℝ) : tlsCost r β = min (r ^ 2 / β ^ 2) 1 := by rfl

/-- Piecewise characterization of `tlsCost r β` for `0 < β`. -/
theorem tlsCost_eq_ite {r β : ℝ} (hβ : 0 < β) :
    tlsCost r β = if |r| ≤ β then r ^ 2 / β ^ 2 else 1 := by
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  rw [tlsCost_apply]
  split_ifs with h
  · refine min_eq_left ((div_le_one hβ2).mpr ?_)
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg r) h 2
  · push Not at h
    refine min_eq_right ((one_le_div hβ2).mpr ?_)
    rw [← sq_abs r]
    exact (pow_lt_pow_left₀ h hβ.le two_ne_zero).le

/-- Explicit polynomial data for a truncated least squares estimation problem in `d` model
variables with `N` measurements, `lh` polynomial equalities, and `lg` polynomial inequalities. -/
@[ext]
structure PolyTLSProblem (d N lh lg : ℕ) where
  /-- Squared-residual polynomials `q_i(x) = r(x, z_i)^2`. -/
  resSq : Fin N → MvPolynomial (Fin d) ℝ
  /-- Inlier residual thresholds `β_i`. -/
  beta : Fin N → ℝ
  /-- Polynomial regularizer `ψ(x)`. -/
  reg : MvPolynomial (Fin d) ℝ
  /-- Polynomial equality constraints `h_i(x) = 0`. -/
  eqConstraint : Fin lh → MvPolynomial (Fin d) ℝ
  /-- Polynomial inequality constraints `g_j(x) ≥ 0`. -/
  ineqConstraint : Fin lg → MvPolynomial (Fin d) ℝ

namespace PolyTLSProblem
variable {d N lh lg : ℕ}

/-- Strict positivity `0 < T.beta i` of all TLS thresholds. -/
def HasPosBeta (T : PolyTLSProblem d N lh lg) : Prop := ∀ i : Fin N, 0 < T.beta i

/-- Definitional equality for `PolyTLSProblem.HasPosBeta`. -/
theorem hasPosBeta_def (T : PolyTLSProblem d N lh lg) :
    T.HasPosBeta = ∀ i : Fin N, 0 < T.beta i := by rfl

/-- Characterization of `PolyTLSProblem.HasPosBeta`. -/
@[simp, grind =] theorem hasPosBeta_iff {T : PolyTLSProblem d N lh lg} :
    T.HasPosBeta ↔ ∀ i : Fin N, 0 < T.beta i := by rfl

/-- Quadratic degree bound (total degree at most `2`) on all squared residuals, regularizer, and
domain constraints of `T`. -/
def IsQuadraticConstrained (T : PolyTLSProblem d N lh lg) : Prop :=
  (∀ i, (T.resSq i).totalDegree ≤ 2) ∧ T.reg.totalDegree ≤ 2 ∧
    (∀ i, (T.eqConstraint i).totalDegree ≤ 2) ∧ (∀ j, (T.ineqConstraint j).totalDegree ≤ 2)

/-- Definitional equality for `PolyTLSProblem.IsQuadraticConstrained`. -/
theorem isQuadraticConstrained_def (T : PolyTLSProblem d N lh lg) :
    T.IsQuadraticConstrained =
      ((∀ i, (T.resSq i).totalDegree ≤ 2) ∧ T.reg.totalDegree ≤ 2 ∧
        (∀ i, (T.eqConstraint i).totalDegree ≤ 2) ∧
        (∀ j, (T.ineqConstraint j).totalDegree ≤ 2)) := by rfl

/-- Characterization of `PolyTLSProblem.IsQuadraticConstrained`. -/
@[simp, grind =] theorem isQuadraticConstrained_iff {T : PolyTLSProblem d N lh lg} :
    T.IsQuadraticConstrained ↔
      (∀ i, (T.resSq i).totalDegree ≤ 2) ∧ T.reg.totalDegree ≤ 2 ∧
        (∀ i, (T.eqConstraint i).totalDegree ≤ 2) ∧
        (∀ j, (T.ineqConstraint j).totalDegree ≤ 2) := by rfl

/-- Basic closed semialgebraic model domain `𝒳 ⊆ ℝ^d` cut out by `T.eqConstraint` and
`T.ineqConstraint`. -/
def domain (T : PolyTLSProblem d N lh lg) : Set (Fin d → ℝ) :=
  {x | (∀ i, MvPolynomial.eval x (T.eqConstraint i) = 0) ∧
    (∀ j, 0 ≤ MvPolynomial.eval x (T.ineqConstraint j))}

/-- Definitional set equality for `PolyTLSProblem.domain`. -/
theorem domain_def (T : PolyTLSProblem d N lh lg) :
    T.domain = {x | (∀ i, MvPolynomial.eval x (T.eqConstraint i) = 0) ∧
      (∀ j, 0 ≤ MvPolynomial.eval x (T.ineqConstraint j))} := by rfl

/-- Membership characterization for `PolyTLSProblem.domain`. -/
@[simp, grind =] theorem mem_domain_iff {T : PolyTLSProblem d N lh lg} {x : Fin d → ℝ} :
    x ∈ T.domain ↔
      (∀ i, MvPolynomial.eval x (T.eqConstraint i) = 0) ∧
        (∀ j, 0 ≤ MvPolynomial.eval x (T.ineqConstraint j)) := by rfl

/-- Joint binary TLS feasible set `{(x, θ) | x ∈ T.domain ∧ ∀ i, θ_i ∈ {1, -1}}`. -/
def binaryFeasibleSet (T : PolyTLSProblem d N lh lg) : Set ((Fin d → ℝ) × (Fin N → ℝ)) :=
  {p | p.1 ∈ T.domain ∧ ∀ i : Fin N, p.2 i = 1 ∨ p.2 i = -1}

/-- Definitional set equality for `PolyTLSProblem.binaryFeasibleSet`. -/
theorem binaryFeasibleSet_def (T : PolyTLSProblem d N lh lg) :
    T.binaryFeasibleSet = {p | p.1 ∈ T.domain ∧ ∀ i : Fin N, p.2 i = 1 ∨ p.2 i = -1} := by rfl

/-- Membership characterization for `PolyTLSProblem.binaryFeasibleSet`. -/
@[simp, grind =] theorem mem_binaryFeasibleSet_iff {T : PolyTLSProblem d N lh lg}
    {p : (Fin d → ℝ) × (Fin N → ℝ)} :
    p ∈ T.binaryFeasibleSet ↔ p.1 ∈ T.domain ∧ ∀ i : Fin N, p.2 i = 1 ∨ p.2 i = -1 := by rfl

/-- Binary TLS polynomial objective evaluated at `(x, θ) ∈ ℝ^d × ℝ^N`. -/
noncomputable def binaryObjective (T : PolyTLSProblem d N lh lg) (x : Fin d → ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ((1 + θ i) / 2 * (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) +
    (1 - θ i) / 2)) + MvPolynomial.eval x T.reg

/-- Unapplied definitional equality for `PolyTLSProblem.binaryObjective`. -/
theorem binaryObjective_def (T : PolyTLSProblem d N lh lg) :
    T.binaryObjective = fun x θ ↦
      (∑ i : Fin N, ((1 + θ i) / 2 * (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) +
        (1 - θ i) / 2)) + MvPolynomial.eval x T.reg := by rfl

/-- Pointwise evaluation of `PolyTLSProblem.binaryObjective`. -/
@[simp, grind =] theorem binaryObjective_apply (T : PolyTLSProblem d N lh lg) (x : Fin d → ℝ)
    (θ : Fin N → ℝ) :
    T.binaryObjective x θ =
      (∑ i : Fin N, ((1 + θ i) / 2 * (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) +
        (1 - θ i) / 2)) + MvPolynomial.eval x T.reg := by rfl

/-- Canonical polynomial optimization problem on `Fin d ⊕ Fin N` representing the binary TLS
formulation with binary constraints `θ_i^2 - 1 = 0`. -/
noncomputable def toSemialgebraicPOP (T : PolyTLSProblem d N lh lg) :
    SemialgebraicPOP (Fin d ⊕ Fin N) (Fin lh ⊕ Fin N) (Fin lg) where
  obj :=
    (∑ i : Fin N,
      (MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X (Sum.inr i)) *
        (MvPolynomial.C (((T.beta i) ^ 2)⁻¹) * MvPolynomial.rename Sum.inl (T.resSq i)) +
        MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X (Sum.inr i)))) +
      MvPolynomial.rename Sum.inl T.reg
  eqCon := Sum.elim
    (fun i : Fin lh ↦ MvPolynomial.rename Sum.inl (T.eqConstraint i))
    (fun i : Fin N ↦ MvPolynomial.X (Sum.inr i) ^ 2 - 1)
  ineqCon := fun j : Fin lg ↦ MvPolynomial.rename Sum.inl (T.ineqConstraint j)

/-- Definitional formula for `PolyTLSProblem.toSemialgebraicPOP`. -/
theorem toSemialgebraicPOP_def (T : PolyTLSProblem d N lh lg) :
    T.toSemialgebraicPOP =
      { obj :=
          (∑ i : Fin N,
            (MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X (Sum.inr i)) *
              (MvPolynomial.C (((T.beta i) ^ 2)⁻¹) * MvPolynomial.rename Sum.inl (T.resSq i)) +
              MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X (Sum.inr i)))) +
            MvPolynomial.rename Sum.inl T.reg
        eqCon := Sum.elim
          (fun i : Fin lh ↦ MvPolynomial.rename Sum.inl (T.eqConstraint i))
          (fun i : Fin N ↦ MvPolynomial.X (Sum.inr i) ^ 2 - 1)
        ineqCon := fun j : Fin lg ↦ MvPolynomial.rename Sum.inl (T.ineqConstraint j) } := by
  rfl

/-- Evaluating `T.toSemialgebraicPOP.obj` at `Sum.elim x θ` recovers `T.binaryObjective x θ`. -/
@[simp, grind =] theorem eval_toSemialgebraicPOP_obj (T : PolyTLSProblem d N lh lg)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    MvPolynomial.eval (Sum.elim x θ) T.toSemialgebraicPOP.obj = T.binaryObjective x θ := by
  rw [toSemialgebraicPOP_def, binaryObjective_apply]
  simp only [map_add, map_sum, map_mul, map_sub, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X, MvPolynomial.eval_rename, Sum.elim_inl, Sum.elim_inr, Function.comp_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Equality constraint of `T.toSemialgebraicPOP` at `Sum.inl i`. -/
@[simp, grind =] theorem toSemialgebraicPOP_eqCon_inl (T : PolyTLSProblem d N lh lg)
    (i : Fin lh) :
    T.toSemialgebraicPOP.eqCon (Sum.inl i) = MvPolynomial.rename Sum.inl (T.eqConstraint i) :=
  by rfl

/-- Binary equality constraint of `T.toSemialgebraicPOP` at `Sum.inr i`. -/
@[simp, grind =] theorem toSemialgebraicPOP_eqCon_inr (T : PolyTLSProblem d N lh lg)
    (i : Fin N) :
    T.toSemialgebraicPOP.eqCon (Sum.inr i) = MvPolynomial.X (Sum.inr i) ^ 2 - 1 := by rfl

/-- Inequality constraint of `T.toSemialgebraicPOP` at `j`. -/
@[simp, grind =] theorem toSemialgebraicPOP_ineqCon (T : PolyTLSProblem d N lh lg)
    (j : Fin lg) :
    T.toSemialgebraicPOP.ineqCon j = MvPolynomial.rename Sum.inl (T.ineqConstraint j) := by rfl

/-- `Sum.elim x θ` lies in `T.toSemialgebraicPOP.popFeasibleSet` iff
`(x, θ) ∈ T.binaryFeasibleSet`. -/
theorem mem_popFeasibleSet_toSemialgebraicPOP_iff {T : PolyTLSProblem d N lh lg}
    {x : Fin d → ℝ} {θ : Fin N → ℝ} :
    Sum.elim x θ ∈ T.toSemialgebraicPOP.popFeasibleSet ↔ (x, θ) ∈ T.binaryFeasibleSet := by
  rw [SemialgebraicPOP.mem_popFeasibleSet_iff, toSemialgebraicPOP_def, mem_binaryFeasibleSet_iff,
    mem_domain_iff, Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval_rename, Function.comp_def, map_sub,
    map_pow, map_one, MvPolynomial.eval_X, sub_eq_zero, sq_eq_one_iff]
  tauto

/-- Equivalence between `T.toSemialgebraicPOP.popInf`, the binary TLS `EReal` infimum over
`T.binaryFeasibleSet`, and the direct TLS `EReal` infimum over `T.domain`. -/
theorem popInf_toSemialgebraicPOP_eq (T : PolyTLSProblem d N lh lg) :
    T.toSemialgebraicPOP.popInf =
        sInf ((fun p : (Fin d → ℝ) × (Fin N → ℝ) ↦ (T.binaryObjective p.1 p.2 : EReal)) ''
          T.binaryFeasibleSet) ∧
      T.toSemialgebraicPOP.popInf =
        sInf ((fun x : Fin d → ℝ ↦
          (((∑ i : Fin N, min (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) 1) +
            MvPolynomial.eval x T.reg : ℝ) : EReal)) '' T.domain) := by
  have hbin : T.toSemialgebraicPOP.popInf =
      sInf ((fun p : (Fin d → ℝ) × (Fin N → ℝ) ↦ (T.binaryObjective p.1 p.2 : EReal)) ''
        T.binaryFeasibleSet) := by
    rw [SemialgebraicPOP.popInf_def]
    congr 1; ext v; simp only [Set.mem_image]
    refine ⟨fun ⟨z, hz, hzv⟩ ↦ ?_, fun ⟨⟨x, θ⟩, hp, hpv⟩ ↦ ?_⟩
    · have hz_eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext (_ | _) <;> rfl
      rw [← hz_eq] at hz hzv
      exact ⟨(z ∘ Sum.inl, z ∘ Sum.inr), mem_popFeasibleSet_toSemialgebraicPOP_iff.mp hz,
        by rwa [eval_toSemialgebraicPOP_obj] at hzv⟩
    · exact ⟨Sum.elim x θ, mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr hp,
        by rwa [eval_toSemialgebraicPOP_obj]⟩
  refine ⟨hbin, hbin.trans (le_antisymm ?_ ?_)⟩
  · refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun x hx ↦ ?_
    classical
    let θ : Fin N → ℝ := fun i ↦
      if MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2 ≤ 1 then 1 else -1
    have hfeas : (x, θ) ∈ T.binaryFeasibleSet :=
      mem_binaryFeasibleSet_iff.mpr ⟨hx, fun i ↦ by dsimp [θ]; split_ifs <;> simp⟩
    have himg := Set.mem_image_of_mem
      (fun p : (Fin d → ℝ) × (Fin N → ℝ) ↦ (T.binaryObjective p.1 p.2 : EReal)) hfeas
    refine (sInf_le himg).trans_eq ?_
    congr 1; rw [binaryObjective_apply]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [θ]; split_ifs with h
    · rw [min_eq_left h]; ring
    · push Not at h; rw [min_eq_right h.le]; ring
  · refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun ⟨x, θ⟩ hp ↦ ?_
    obtain ⟨hx, hθ⟩ := mem_binaryFeasibleSet_iff.mp hp
    have himg := Set.mem_image_of_mem
      (fun x' : Fin d → ℝ ↦
        (((∑ i : Fin N, min (MvPolynomial.eval x' (T.resSq i) / (T.beta i) ^ 2) 1) +
          MvPolynomial.eval x' T.reg : ℝ) : EReal)) hx
    refine (sInf_le himg).trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [binaryObjective_apply]
    refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) _
    rcases hθ i with hi | hi <;> rw [hi]
    · linarith [min_le_left (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) 1]
    · linarith [min_le_right (MvPolynomial.eval x (T.resSq i) / (T.beta i) ^ 2) 1]
end PolyTLSProblem

end Papers.arxiv_2109_03349
