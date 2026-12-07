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

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import Papers.arxiv_2109_03349.SparseRelaxation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# STRIDE: Semidefinite-Relaxation-Driven Scalable Global Optimization

Formalizes `STRIDE` (`arXiv:2109.03349v1`) under standard Lean axioms: short `PGD` backbone
(`\label{sec:scalableopt}`, `\eqref{eq:pgd}`), smooth unconstrained Moreau projection dual
(`\label{sec:supp-projsubproblem}`, `\eqref{prob:projection}`–`\eqref{prob:projetion-dual-y}`,
eqs. (A22)–(A23)), rounding-local-search-lifting candidates (`\eqref{eq:roundingrestate}`–
`\eqref{eq:lifting}`, `\eqref{eq:strideprojection}`,
`\eqref{eq:accept-reject}`), global convergence (`\label{thm:strideconverge}`,
`\eqref{eq:strictdescent}`), and one-step optimality certification.
-/

public section

namespace Papers.arxiv_2109_03349

open Filter Set Topology PaperLib

namespace MultiBlockSDP

/-! ### Short Projected Gradient Descent Backbone -/

section PGD
variable {B : Type*} {Idx : B → Type*} [Fintype B] [∀ b, Fintype (Idx b)] {m : ℕ}

/-- Short projected gradient descent step `Π_{P.spectrahedron}(X - σ • P.cost)`. -/
noncomputable def pgdStep (P : MultiBlockSDP B Idx m) (σ : ℝ)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b) :=
  Optimization.convexProj P.spectrahedron (X - σ • P.cost)
/-- Unapplied definitional equality for `MultiBlockSDP.pgdStep`. -/
theorem pgdStep_def (P : MultiBlockSDP B Idx m) (σ : ℝ) :
    P.pgdStep σ = fun X ↦ Optimization.convexProj P.spectrahedron (X - σ • P.cost) := by rfl
/-- Pointwise evaluation formula for `MultiBlockSDP.pgdStep`. -/
@[simp, grind =] theorem pgdStep_apply (P : MultiBlockSDP B Idx m) (σ : ℝ)
    (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.pgdStep σ X = Optimization.convexProj P.spectrahedron (X - σ • P.cost) := by rfl
/-- Every `P.pgdStep σ X` lies in `P.spectrahedron` when `P.spectrahedron` is nonempty. -/
theorem pgdStep_mem_spectrahedron {P : MultiBlockSDP B Idx m} (hne : P.spectrahedron.Nonempty)
    (σ : ℝ) (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.pgdStep σ X ∈ P.spectrahedron := pgdStep_apply P σ X ▸
  Optimization.convexProj_mem hne P.isClosed_spectrahedron P.convex_spectrahedron _
/-- Three-point variational descent inequality for `P.pgdStep` against `Z ∈ P.spectrahedron`. -/
theorem pgdStep_three_point_le {P : MultiBlockSDP B Idx m} (hne : P.spectrahedron.Nonempty)
    (σ : ℝ) (X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b))
    {Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} (hZ : Z ∈ P.spectrahedron) :
    2 * σ * (P.primalObj (P.pgdStep σ X) - P.primalObj Z) + ‖P.pgdStep σ X - X‖ ^ 2 ≤
      ‖X - Z‖ ^ 2 - ‖P.pgdStep σ X - Z‖ ^ 2 := by
  set Xp := P.pgdStep σ X
  have hvi : inner ℝ ((X - σ • P.cost) - Xp) (Z - Xp) ≤ 0 := by
    simpa [Xp] using Optimization.inner_sub_convexProj_le_zero hne P.isClosed_spectrahedron
      P.convex_spectrahedron (X - σ • P.cost) hZ
  have hs : inner ℝ ((X - σ • P.cost) - Xp) (Z - Xp) = inner ℝ (X - Xp) (Z - Xp) -
      σ * (P.primalObj Z - P.primalObj Xp) := by
    rw [show (X - σ • P.cost) - Xp = (X - Xp) - σ • P.cost by abel, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, inner_sub_right P.cost Z Xp, primalObj_apply,
      primalObj_apply]
  have hn : ‖X - Z‖ ^ 2 = ‖X - Xp‖ ^ 2 - 2 * inner ℝ (X - Xp) (Z - Xp) + ‖Z - Xp‖ ^ 2 := by
    rw [show X - Z = (X - Xp) - (Z - Xp) by abel, norm_sub_sq_real]
  rw [norm_sub_rev Xp X, norm_sub_rev Xp Z]; linarith
/-- Sufficient objective decrease for a PGD step from `X ∈ P.spectrahedron` (`0 < σ`). -/
theorem primalObj_pgdStep_le {P : MultiBlockSDP B Idx m} {σ : ℝ} (hσ : 0 < σ)
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} (hX : X ∈ P.spectrahedron) :
    P.primalObj (P.pgdStep σ X) ≤ P.primalObj X - σ⁻¹ * ‖P.pgdStep σ X - X‖ ^ 2 := by
  have h3 := P.pgdStep_three_point_le ⟨X, hX⟩ σ X hX; rw [sub_self, norm_zero] at h3
  have hd := mul_le_mul_of_nonneg_left (show σ * (P.primalObj (P.pgdStep σ X) - P.primalObj X) ≤
    -‖P.pgdStep σ X - X‖ ^ 2 by nlinarith) (inv_nonneg.mpr hσ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, mul_neg] at hd; linarith
/-- Monotonicity of `P.primalObj` under a PGD step from a feasible iterate. -/
theorem primalObj_pgdStep_le_self {P : MultiBlockSDP B Idx m} {σ : ℝ} (hσ : 0 < σ)
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} (hX : X ∈ P.spectrahedron) :
    P.primalObj (P.pgdStep σ X) ≤ P.primalObj X := by
  linarith [P.primalObj_pgdStep_le hσ hX, show 0 ≤ σ⁻¹ * ‖P.pgdStep σ X - X‖ ^ 2 by positivity]
/-- Strict primal objective decrease whenever a PGD step moves a feasible iterate. -/
theorem primalObj_pgdStep_lt_of_ne {P : MultiBlockSDP B Idx m} {σ : ℝ} (hσ : 0 < σ)
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} (hX : X ∈ P.spectrahedron)
    (hne : P.pgdStep σ X ≠ X) : P.primalObj (P.pgdStep σ X) < P.primalObj X := by
  have hp : 0 < σ⁻¹ * ‖P.pgdStep σ X - X‖ ^ 2 :=
    mul_pos (inv_pos.mpr hσ) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith [P.primalObj_pgdStep_le hσ hX]
/-- Fixed-point optimality characterization: `P.pgdStep σ X = X ↔ P.IsPrimalOptimal X`. -/
theorem pgdStep_eq_self_iff_isPrimalOptimal {P : MultiBlockSDP B Idx m}
    (hne : P.spectrahedron.Nonempty) {σ : ℝ} (hσ : 0 < σ)
    {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} :
    P.pgdStep σ X = X ↔ P.IsPrimalOptimal X := by
  rw [pgdStep_apply, eq_comm, Optimization.eq_convexProj_iff_inner_le_zero hne
    P.isClosed_spectrahedron P.convex_spectrahedron, isPrimalOptimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun Z _ ↦ ?_
  rw [show (X - σ • P.cost) - X = -(σ • P.cost) by abel, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real, inner_sub_right, ← primalObj_apply, ← primalObj_apply, neg_nonpos,
    mul_nonneg_iff_of_pos_left hσ, sub_nonneg]
end PGD

/-! ### Spectrahedron Projection Dual and Smooth Moreau Formulation -/

section ProjectionDual
variable {B : Type*} {Idx : B → Type*} [Fintype B] [∀ b, Fintype (Idx b)] {m : ℕ}

/-- Primal squared-distance objective `(1 / 2) * ‖X - Z‖ ^ 2` of the projection subproblem. -/
noncomputable def projPrimalObj (Z X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : ℝ :=
  (1 / 2 : ℝ) * ‖X - Z‖ ^ 2
/-- Unapplied definitional equality for `MultiBlockSDP.projPrimalObj`. -/
theorem projPrimalObj_def (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    projPrimalObj Z = fun X ↦ (1 / 2 : ℝ) * ‖X - Z‖ ^ 2 := by rfl
/-- Pointwise evaluation formula for `MultiBlockSDP.projPrimalObj`. -/
@[simp, grind =] theorem projPrimalObj_apply
    (Z X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    projPrimalObj Z X = (1 / 2 : ℝ) * ‖X - Z‖ ^ 2 := by rfl
/-- `Optimization.convexProj P.spectrahedron Z` minimizes `projPrimalObj Z` on
`P.spectrahedron`. -/
theorem isMinOn_projPrimalObj_convexProj {P : MultiBlockSDP B Idx m}
    (hne : P.spectrahedron.Nonempty) (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    IsMinOn (projPrimalObj Z) P.spectrahedron (Optimization.convexProj P.spectrahedron Z) := by
  intro X hX; rw [Set.mem_ofPred_eq, projPrimalObj_apply, projPrimalObj_apply]
  have hp := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hne P.isClosed_spectrahedron
    P.convex_spectrahedron Z hX
  rw [norm_sub_rev Z X] at hp
  linarith [sq_nonneg ‖Optimization.convexProj P.spectrahedron Z - X‖]
/-- Constrained minimization dual objective `(1 / 2) * ‖S + 𝒜*(y) + Z‖ ^ 2 - ⟨b, y⟩`. -/
noncomputable def projDualConstrainedObj (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : ℝ :=
  (1 / 2 : ℝ) * ‖S + P.primalMap.adjoint y + Z‖ ^ 2 - inner ℝ P.rhs y
/-- Unapplied definitional equality for `MultiBlockSDP.projDualConstrainedObj`. -/
theorem projDualConstrainedObj_def (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : P.projDualConstrainedObj Z =
      fun y S ↦ (1 / 2 : ℝ) * ‖S + P.primalMap.adjoint y + Z‖ ^ 2 - inner ℝ P.rhs y := by rfl
/-- Pointwise evaluation formula for `MultiBlockSDP.projDualConstrainedObj`. -/
@[simp, grind =] theorem projDualConstrainedObj_apply (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : P.projDualConstrainedObj Z y S =
      (1 / 2 : ℝ) * ‖S + P.primalMap.adjoint y + Z‖ ^ 2 - inner ℝ P.rhs y := by rfl
/-- KKT conditions for projecting `Z` onto `P.spectrahedron`. -/
def IsProjKKT (P : MultiBlockSDP B Idx m)
    (Z X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : Prop :=
  P.primalMap X = P.rhs ∧ P.primalMap.adjoint y + S = X - Z ∧
    X ∈ ProperCone.multiBlockPsdCone Idx ∧ S ∈ ProperCone.multiBlockPsdCone Idx ∧ inner ℝ X S = 0
/-- Definitional equality for `MultiBlockSDP.IsProjKKT`. -/
theorem isProjKKT_def (P : MultiBlockSDP B Idx m)
    (Z X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m))
    (S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : P.IsProjKKT Z X y S =
      (P.primalMap X = P.rhs ∧ P.primalMap.adjoint y + S = X - Z ∧
        X ∈ ProperCone.multiBlockPsdCone Idx ∧ S ∈ ProperCone.multiBlockPsdCone Idx ∧
        inner ℝ X S = 0) := by rfl
/-- Characterization of `MultiBlockSDP.IsProjKKT`. -/
@[simp, grind =] theorem isProjKKT_iff {P : MultiBlockSDP B Idx m}
    {Z X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)} :
    P.IsProjKKT Z X y S ↔ P.primalMap X = P.rhs ∧ P.primalMap.adjoint y + S = X - Z ∧
      X ∈ ProperCone.multiBlockPsdCone Idx ∧ S ∈ ProperCone.multiBlockPsdCone Idx ∧
      inner ℝ X S = 0 := by rfl
/-- Every primal solution `X` satisfying `P.IsProjKKT Z X y S` lies in `P.spectrahedron`. -/
theorem IsProjKKT.mem_spectrahedron {P : MultiBlockSDP B Idx m}
    {Z X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)}
    (h : P.IsProjKKT Z X y S) : X ∈ P.spectrahedron :=
  mem_spectrahedron_iff.mpr ⟨(isProjKKT_iff.mp h).2.2.1, (isProjKKT_iff.mp h).1⟩
/-- Any KKT point `(X, y, S)` satisfies `X = Optimization.convexProj P.spectrahedron Z`. -/
theorem IsProjKKT.eq_convexProj {P : MultiBlockSDP B Idx m}
    {Z X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)}
    (h : P.IsProjKKT Z X y S) : X = Optimization.convexProj P.spectrahedron Z := by
  have hXm := h.mem_spectrahedron; obtain ⟨hpr, hdu, _, hS, hcm⟩ := isProjKKT_iff.mp h
  refine (Optimization.eq_convexProj_iff_inner_le_zero ⟨X, hXm⟩ P.isClosed_spectrahedron
    P.convex_spectrahedron).mpr ⟨hXm, fun W hW ↦ ?_⟩
  obtain ⟨hWc, hWp⟩ := mem_spectrahedron_iff.mp hW
  have hadj : inner ℝ (P.primalMap.adjoint y) (W - X) = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hWp, hpr, sub_self, inner_zero_right]
  have hSW : inner ℝ S (W - X) = inner ℝ W S := by
    rw [inner_sub_right, real_inner_comm W S, real_inner_comm X S, hcm, sub_zero]
  rw [show Z - X = -(P.primalMap.adjoint y + S) by rw [hdu]; abel, inner_neg_left, inner_add_left,
    hadj, zero_add, hSW]; linarith [ProperCone.inner_nonneg_of_mem_multiBlockPsdCone hWc hS]
/-- Closed-form dual slack `Π_𝒦(-𝒜*(y) - Z)` minimizing the constrained dual over `𝒦`. -/
noncomputable def projDualSlack (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b) :=
  (ProperCone.multiBlockPsdCone Idx).proj (-P.primalMap.adjoint y - Z)
/-- Unapplied definitional equality for `MultiBlockSDP.projDualSlack`. -/
theorem projDualSlack_def (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : P.projDualSlack Z =
      fun y ↦ (ProperCone.multiBlockPsdCone Idx).proj (-P.primalMap.adjoint y - Z) := by rfl
/-- Pointwise evaluation formula for `MultiBlockSDP.projDualSlack`. -/
@[simp, grind =] theorem projDualSlack_apply (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    P.projDualSlack Z y =
      (ProperCone.multiBlockPsdCone Idx).proj (-P.primalMap.adjoint y - Z) := by rfl
/-- `P.projDualSlack Z y` always belongs to `ProperCone.multiBlockPsdCone Idx`. -/
theorem projDualSlack_mem (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    P.projDualSlack Z y ∈ ProperCone.multiBlockPsdCone Idx :=
  projDualSlack_apply P Z y ▸ (ProperCone.multiBlockPsdCone Idx).proj_mem _
/-- For fixed `y`, `P.projDualSlack Z y` minimizes `P.projDualConstrainedObj Z y` over `𝒦`. -/
theorem isMinOn_projDualConstrainedObj_projDualSlack (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (P.projDualConstrainedObj Z y) (ProperCone.multiBlockPsdCone Idx)
      (P.projDualSlack Z y) := by
  intro S hS; rw [Set.mem_ofPred_eq, projDualConstrainedObj_apply, projDualConstrainedObj_apply]
  set K := ProperCone.multiBlockPsdCone Idx; set U := -P.primalMap.adjoint y - Z
  have hvi := K.inner_sub_proj_le_zero (z := U) hS
  have he : ‖U - S‖ ^ 2 = ‖U - K.proj U‖ ^ 2 -
      2 * inner ℝ (U - K.proj U) (S - K.proj U) + ‖S - K.proj U‖ ^ 2 := by
    rw [show U - S = (U - K.proj U) - (S - K.proj U) by abel, norm_sub_sq_real]
  rw [projDualSlack_apply, show K.proj U + P.primalMap.adjoint y + Z = -(U - K.proj U) by
      dsimp [U]; abel, show S + P.primalMap.adjoint y + Z = -(U - S) by dsimp [U]; abel,
    norm_neg, norm_neg]; linarith [sq_nonneg ‖S - K.proj U‖]
/-- Any KKT triple `(X, y, S)` satisfies `X = Π_𝒦(𝒜*(y) + Z)` and `S = P.projDualSlack Z y`. -/
theorem IsProjKKT.eq_proj_and_projDualSlack {P : MultiBlockSDP B Idx m}
    {Z X S : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y : EuclideanSpace ℝ (Fin m)}
    (h : P.IsProjKKT Z X y S) :
    X = (ProperCone.multiBlockPsdCone Idx).proj (P.primalMap.adjoint y + Z) ∧
      S = P.projDualSlack Z y := by
  obtain ⟨_, hdu, hX, _, hcompl⟩ := isProjKKT_iff.mp h
  set K := ProperCone.multiBlockPsdCone Idx; set W := P.primalMap.adjoint y + Z
  have hnegS : -S ∈ K.polar := by
    rwa [ProperCone.neg_mem_polar_iff_mem_innerDual, ProperCone.innerDual_multiBlockPsdCone]
  have hsum : W = X + (-S) := by have := eq_sub_of_add_eq hdu; dsimp [W]; rw [this]; abel
  obtain ⟨hXe, hSe⟩ := ProperCone.eq_proj_and_polar_proj_iff.mpr ⟨hX, hnegS,
    by rw [inner_neg_right, hcompl, neg_zero], hsum⟩
  refine ⟨hXe, neg_inj.mp ((hSe.trans
    (ProperCone.polar_proj_of_isSelfDual ProperCone.isSelfDual_multiBlockPsdCone W)).trans ?_)⟩
  rw [projDualSlack_apply]; congr 2; dsimp [W]; abel
/-- Smooth unconstrained Moreau dual objective `(1 / 2) * ‖Π_𝒦(𝒜*(y) + Z)‖ ^ 2 - ⟨b, y⟩`. -/
noncomputable def projDualUnconstrainedObj (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖(ProperCone.multiBlockPsdCone Idx).proj (P.primalMap.adjoint y + Z)‖ ^ 2 -
    inner ℝ P.rhs y
/-- Unapplied definitional equality for `MultiBlockSDP.projDualUnconstrainedObj`. -/
theorem projDualUnconstrainedObj_def (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : P.projDualUnconstrainedObj Z =
      fun y ↦ (1 / 2 : ℝ) * ‖(ProperCone.multiBlockPsdCone Idx).proj
        (P.primalMap.adjoint y + Z)‖ ^ 2 - inner ℝ P.rhs y := by rfl
/-- Pointwise evaluation formula for `MultiBlockSDP.projDualUnconstrainedObj`. -/
@[simp, grind =] theorem projDualUnconstrainedObj_apply (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    P.projDualUnconstrainedObj Z y = (1 / 2 : ℝ) * ‖(ProperCone.multiBlockPsdCone Idx).proj
      (P.primalMap.adjoint y + Z)‖ ^ 2 - inner ℝ P.rhs y := by rfl
/-- Moreau reduction: `P.projDualConstrainedObj Z y (P.projDualSlack Z y)` equals
`P.projDualUnconstrainedObj Z y`. -/
theorem projDualConstrainedObj_projDualSlack (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    P.projDualConstrainedObj Z y (P.projDualSlack Z y) = P.projDualUnconstrainedObj Z y := by
  rw [projDualConstrainedObj_apply, projDualSlack_apply, projDualUnconstrainedObj_apply]
  set W := P.primalMap.adjoint y + Z
  rw [show -P.primalMap.adjoint y - Z = -W by dsimp [W]; abel, add_assoc,
    ← ProperCone.proj_add_proj_neg_of_isSelfDual ProperCone.isSelfDual_multiBlockPsdCone W]
/-- Exact Hilbert gradient of `P.projDualUnconstrainedObj Z`: `𝒜(Π_𝒦(𝒜*(y) + Z)) - b`. -/
theorem hasGradientAt_projDualUnconstrainedObj (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (P.projDualUnconstrainedObj Z) (P.primalMap
      ((ProperCone.multiBlockPsdCone Idx).proj (P.primalMap.adjoint y + Z)) - P.rhs) y := by
  set K := ProperCone.multiBlockPsdCone Idx; set W := P.primalMap.adjoint y + Z
  have hsub : HasFDerivAt (P.projDualUnconstrainedObj Z)
      ((innerSL ℝ (K.proj W)).comp P.primalMap.adjoint - innerSL ℝ P.rhs) y := by
    rw [projDualUnconstrainedObj_def]
    exact ((K.hasFDerivAt_half_norm_proj_sq W).comp y
      ((P.primalMap.adjoint.hasFDerivAt (x := y)).add_const Z)).sub
        ((innerSL ℝ P.rhs).hasFDerivAt (x := y))
  rw [hasGradientAt_iff_hasFDerivAt]; convert hsub using 1; ext h
  simp only [InnerProductSpace.toDual_apply_apply, sub_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_right]
/-- Global Fréchet differentiability of `P.projDualUnconstrainedObj Z`. -/
theorem differentiable_projDualUnconstrainedObj (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    Differentiable ℝ (P.projDualUnconstrainedObj Z) :=
  fun y ↦ (P.hasGradientAt_projDualUnconstrainedObj Z y).differentiableAt
private lemma projDualUnconstrainedObj_tangent_le (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    P.projDualUnconstrainedObj Z y₁ + inner ℝ (P.primalMap ((ProperCone.multiBlockPsdCone
      Idx).proj (P.primalMap.adjoint y₁ + Z)) - P.rhs) (y₂ - y₁) ≤
      P.projDualUnconstrainedObj Z y₂ := by
  set K := ProperCone.multiBlockPsdCone Idx
  set W₁ := P.primalMap.adjoint y₁ + Z; set W₂ := P.primalMap.adjoint y₂ + Z
  have hself : inner ℝ (K.proj W₁) W₁ = ‖K.proj W₁‖ ^ 2 := by
    have h0 := K.inner_sub_proj_self W₁
    rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero, real_inner_comm] at h0
  have hpol : inner ℝ (K.proj W₁) W₂ ≤ inner ℝ (K.proj W₁) (K.proj W₂) := by
    have h0 := ProperCone.mem_polar_iff.mp (K.sub_proj_mem_polar W₂) (K.proj W₁) (K.proj_mem W₁)
    rwa [inner_sub_right, sub_nonpos] at h0
  have hsq : 2 * inner ℝ (K.proj W₁) (K.proj W₂) ≤ ‖K.proj W₁‖ ^ 2 + ‖K.proj W₂‖ ^ 2 := by
    have h0 := sq_nonneg ‖K.proj W₁ - K.proj W₂‖; rw [norm_sub_sq_real] at h0; linarith
  have hadj : inner ℝ (P.primalMap (K.proj W₁)) (y₂ - y₁) =
      inner ℝ (K.proj W₁) W₂ - inner ℝ (K.proj W₁) W₁ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, ← inner_sub_right]
    congr 1; dsimp [W₁, W₂]; abel
  rw [projDualUnconstrainedObj_apply, projDualUnconstrainedObj_apply, inner_sub_left, hadj,
    inner_sub_right, hself]; linarith
/-- Global convexity of `P.projDualUnconstrainedObj Z` on `EuclideanSpace ℝ (Fin m)`. -/
theorem convexOn_projDualUnconstrainedObj (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    ConvexOn ℝ Set.univ (P.projDualUnconstrainedObj Z) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩; let y₀ := a • y₁ + b • y₂
  have ha₁ := mul_le_mul_of_nonneg_left (P.projDualUnconstrainedObj_tangent_le Z y₀ y₁) ha
  have hb₂ := mul_le_mul_of_nonneg_left (P.projDualUnconstrainedObj_tangent_le Z y₀ y₂) hb
  have hvec : a • (y₁ - y₀) + b • (y₂ - y₀) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have h0 : a * inner ℝ (P.primalMap ((ProperCone.multiBlockPsdCone Idx).proj
      (P.primalMap.adjoint y₀ + Z)) - P.rhs) (y₁ - y₀) +
      b * inner ℝ (P.primalMap ((ProperCone.multiBlockPsdCone Idx).proj
      (P.primalMap.adjoint y₀ + Z)) - P.rhs) (y₂ - y₀) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hvec, inner_zero_right]
  have hsum : (a + b) * P.projDualUnconstrainedObj Z y₀ = P.projDualUnconstrainedObj Z y₀ := by
    rw [hab, one_mul]
  simp only [smul_eq_mul]; linarith
/-- Fermat optimality: `yStar` minimizes `P.projDualUnconstrainedObj Z` iff its gradient
vanishes. -/
theorem isMinOn_projDualUnconstrainedObj_iff_gradient_eq_zero (P : MultiBlockSDP B Idx m)
    (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) (yStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (P.projDualUnconstrainedObj Z) Set.univ yStar ↔ P.primalMap
      ((ProperCone.multiBlockPsdCone Idx).proj (P.primalMap.adjoint yStar + Z)) - P.rhs = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hgrad y _ ↦ ?_⟩
  · have hloc : IsLocalMin (P.projDualUnconstrainedObj Z) yStar :=
      Filter.Eventually.of_forall fun y ↦ hmin (Set.mem_univ y)
    have hf0 := hloc.hasFDerivAt_eq_zero
      (hasGradientAt_iff_hasFDerivAt.mp (P.hasGradientAt_projDualUnconstrainedObj Z yStar))
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).injective
      (hf0.trans (map_zero _).symm)
  · have htan := P.projDualUnconstrainedObj_tangent_le Z yStar y
    rwa [hgrad, inner_zero_left, add_zero] at htan
/-- Primal-dual recovery from any stationary point `yStar` of `P.projDualUnconstrainedObj Z`. -/
theorem isProjKKT_of_gradient_eq_zero {P : MultiBlockSDP B Idx m}
    {Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {yStar : EuclideanSpace ℝ (Fin m)}
    (hgrad : P.primalMap ((ProperCone.multiBlockPsdCone Idx).proj
      (P.primalMap.adjoint yStar + Z)) - P.rhs = 0) :
    let SStar := P.projDualSlack Z yStar; let XStar := P.primalMap.adjoint yStar + SStar + Z
    XStar = (ProperCone.multiBlockPsdCone Idx).proj (P.primalMap.adjoint yStar + Z) ∧
      P.IsProjKKT Z XStar yStar SStar ∧ XStar = Optimization.convexProj P.spectrahedron Z := by
  intro SStar XStar; set K := ProperCone.multiBlockPsdCone Idx
  set W := P.primalMap.adjoint yStar + Z
  have hS : SStar = K.proj (-W) := by
    dsimp [SStar]; rw [projDualSlack_apply]; congr 1; dsimp [W]; abel
  have hX : XStar = K.proj W := by
    rw [show XStar = SStar + W by dsimp [XStar, W]; abel, hS]
    exact ProperCone.proj_add_proj_neg_of_isSelfDual ProperCone.isSelfDual_multiBlockPsdCone W
  have hkkt : P.IsProjKKT Z XStar yStar SStar := isProjKKT_iff.mpr
    ⟨by rw [hX]; exact sub_eq_zero.mp hgrad, by dsimp [XStar]; abel, hX ▸ K.proj_mem W,
      P.projDualSlack_mem Z yStar, by rw [hX, hS]; exact
        ProperCone.inner_proj_proj_neg_of_isSelfDual ProperCone.isSelfDual_multiBlockPsdCone W⟩
  exact ⟨hX, hkkt, hkkt.eq_convexProj⟩
/-- Primal-dual recovery from any global minimizer `yStar` of `P.projDualUnconstrainedObj Z`. -/
theorem isProjKKT_of_isMinOn_projDualUnconstrainedObj {P : MultiBlockSDP B Idx m}
    {Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {yStar : EuclideanSpace ℝ (Fin m)}
    (hmin : IsMinOn (P.projDualUnconstrainedObj Z) Set.univ yStar) :
    let SStar := P.projDualSlack Z yStar; let XStar := P.primalMap.adjoint yStar + SStar + Z
    XStar = (ProperCone.multiBlockPsdCone Idx).proj (P.primalMap.adjoint yStar + Z) ∧
      P.IsProjKKT Z XStar yStar SStar ∧ XStar = Optimization.convexProj P.spectrahedron Z :=
  P.isProjKKT_of_gradient_eq_zero
    ((P.isMinOn_projDualUnconstrainedObj_iff_gradient_eq_zero Z yStar).mp hmin)
/-- Under `P.HasPrimalSlater`, `P.projDualUnconstrainedObj Z` attains its global minimum at a
KKT dual multiplier `yStar` for `Optimization.convexProj P.spectrahedron Z`. -/
theorem exists_isProjKKT_of_hasPrimalSlater {P : MultiBlockSDP B Idx m}
    (hSlater : P.HasPrimalSlater) (Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    ∃ yStar : EuclideanSpace ℝ (Fin m), IsMinOn (P.projDualUnconstrainedObj Z) Set.univ yStar ∧
      P.IsProjKKT Z (Optimization.convexProj P.spectrahedron Z) yStar
        (P.projDualSlack Z yStar) := by
  set XStar := Optimization.convexProj P.spectrahedron Z; have hne := hSlater.spectrahedron_nonempty
  have hXm := Optimization.convexProj_mem hne P.isClosed_spectrahedron P.convex_spectrahedron Z
  let P' : MultiBlockSDP B Idx m := { cost := XStar - Z, constraint := P.constraint, rhs := P.rhs }
  have hmap : P'.primalMap = P.primalMap :=
    ContinuousLinearMap.ext fun X ↦ PiLp.ext fun j ↦ by simp [P']
  have hspec : P'.spectrahedron = P.spectrahedron := by
    ext X; simp [mem_spectrahedron_iff, hmap, P']
  have hSlater' : P'.HasPrimalSlater := by
    rw [hasPrimalSlater_iff_posDef] at hSlater ⊢; simpa [hmap, P'] using hSlater
  have hXStar_opt : P'.IsPrimalOptimal XStar := by
    rw [isPrimalOptimal_iff, hspec]; refine ⟨hXm, fun W hW ↦ ?_⟩
    have hvi := Optimization.inner_sub_convexProj_le_zero hne P.isClosed_spectrahedron
      P.convex_spectrahedron Z hW
    have heq : inner ℝ (Z - XStar) (W - XStar) =
        inner ℝ (XStar - Z) XStar - inner ℝ (XStar - Z) W := by
      rw [show Z - XStar = -(XStar - Z) by abel, inner_neg_left, inner_sub_right]; ring
    rw [primalObj_apply, primalObj_apply]
    change inner ℝ (XStar - Z) XStar ≤ inner ℝ (XStar - Z) W; linarith
  obtain ⟨yStar, hyOpt, -⟩ := hSlater'.exists_dualOptimal_of_bot_lt
    ((isPrimalOptimal_iff_primalOptVal_eq.mp hXStar_opt).2 ▸ EReal.bot_lt_coe _)
  let SStar := P'.cost - P'.primalMap.adjoint yStar
  have hkkt' : P'.IsKKT XStar yStar SStar := isKKT_iff_optimal_and_strong_duality.mpr
    ⟨hXStar_opt, hyOpt, rfl, hSlater'.dualOptVal_eq_primalOptVal.symm⟩
  rw [isKKT_iff, hspec, mem_spectrahedron_iff, isDualPairFeasible_iff, hmap] at hkkt'
  have hkkt : P.IsProjKKT Z XStar yStar SStar :=
    isProjKKT_iff.mpr ⟨hkkt'.1.2, hkkt'.2.1.1, hkkt'.1.1, hkkt'.2.1.2, hkkt'.2.2⟩
  obtain ⟨hX_proj, hS_eq⟩ := hkkt.eq_proj_and_projDualSlack
  refine ⟨yStar, (P.isMinOn_projDualUnconstrainedObj_iff_gradient_eq_zero Z yStar).mpr ?_,
    hS_eq ▸ hkkt⟩; rw [← hX_proj, hkkt'.1.2, sub_self]
end ProjectionDual

end MultiBlockSDP

/-! ### Long Rank-One Candidate Step on Binary Truncated Least Squares -/

namespace PolyTLSProblem

section LongStep
variable {d N lh lg : ℕ}

private lemma exists_min_local_candidate (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ)))
    (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) : ∃ i : Fin (r + 1), ∀ j : Fin (r + 1),
      T.binaryObjective (nlp (roundSparseVec projX (v i))).1
        (nlp (roundSparseVec projX (v i))).2 ≤ T.binaryObjective
        (nlp (roundSparseVec projX (v j))).1 (nlp (roundSparseVec projX (v j))).2 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j : Fin (r + 1) ↦
    T.binaryObjective (nlp (roundSparseVec projX (v j))).1 (nlp (roundSparseVec projX (v j))).2)
    Finset.univ_nonempty
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩
/-- Best local-search pair among `nlp (roundSparseVec projX (v i))` minimizing
`T.binaryObjective`. -/
noncomputable def strideBestLocalPair (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ)))
    (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) : (Fin d → ℝ) × (Fin N → ℝ) :=
  nlp (roundSparseVec projX (v (Classical.choose (T.exists_min_local_candidate projX nlp v))))
/-- `T.strideBestLocalPair projX nlp v` equals `nlp (roundSparseVec projX (v i))`
for some `i`. -/
theorem exists_eq_strideBestLocalPair (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ)))
    (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) :
    ∃ i : Fin (r + 1), T.strideBestLocalPair projX nlp v = nlp (roundSparseVec projX (v i)) :=
  ⟨Classical.choose (T.exists_min_local_candidate projX nlp v), rfl⟩
/-- `T.strideBestLocalPair projX nlp v` minimizes `T.binaryObjective` over all hypotheses. -/
theorem binaryObjective_strideBestLocalPair_le (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ)))
    (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) (i : Fin (r + 1)) :
    T.binaryObjective (T.strideBestLocalPair projX nlp v).1
      (T.strideBestLocalPair projX nlp v).2 ≤ T.binaryObjective
      (nlp (roundSparseVec projX (v i))).1 (nlp (roundSparseVec projX (v i))).2 :=
  Classical.choose_spec (T.exists_min_local_candidate projX nlp v) i
/-- Long rank-one SDP candidate lifted from `T.strideBestLocalPair projX nlp v`. -/
noncomputable def strideLongCandidate (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ)))
    (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) :
    PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b) :=
  T.ssrLift (T.strideBestLocalPair projX nlp v).1 (T.strideBestLocalPair projX nlp v).2
/-- Definitional formula for `PolyTLSProblem.strideLongCandidate`. -/
theorem strideLongCandidate_def (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ)))
    (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) : T.strideLongCandidate projX nlp v = T.ssrLift
      (T.strideBestLocalPair projX nlp v).1 (T.strideBestLocalPair projX nlp v).2 := by rfl
/-- If `T.IsQuadraticConstrained` and `nlp` maps into `T.binaryFeasibleSet`, then
`T.strideLongCandidate projX nlp v ∈ T.ssrSDP.spectrahedron`. -/
theorem strideLongCandidate_mem_spectrahedron (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (hQ : T.IsQuadraticConstrained) (projX : (Fin d → ℝ) → (Fin d → ℝ))
    {nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ))}
    (hnlp : ∀ p, nlp p ∈ T.binaryFeasibleSet) (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) :
    T.strideLongCandidate projX nlp v ∈ T.ssrSDP.spectrahedron := by
  obtain ⟨i, hi⟩ := T.exists_eq_strideBestLocalPair projX nlp v
  exact strideLongCandidate_def T projX nlp v ▸
    T.ssrLift_mem_spectrahedron hQ (hi ▸ hnlp (roundSparseVec projX (v i)))
/-- If `T.IsQuadraticConstrained`, `projX` maps into `T.domain`, and `nlp` preserves
`T.binaryFeasibleSet`, then `T.strideLongCandidate projX nlp v ∈ T.ssrSDP.spectrahedron`. -/
theorem strideLongCandidate_mem_spectrahedron_of_mapsTo (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (hQ : T.IsQuadraticConstrained) {projX : (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ z, projX z ∈ T.domain)
    {nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ))}
    (hnlp : ∀ p ∈ T.binaryFeasibleSet, nlp p ∈ T.binaryFeasibleSet)
    (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) :
    T.strideLongCandidate projX nlp v ∈ T.ssrSDP.spectrahedron := by
  obtain ⟨i, hi⟩ := T.exists_eq_strideBestLocalPair projX nlp v
  exact strideLongCandidate_def T projX nlp v ▸ T.ssrLift_mem_spectrahedron hQ
    (hi ▸ hnlp _ (T.roundSparseVec_mem_binaryFeasibleSet hproj (v i)))
/-- `T.ssrSDP.primalObj` at `T.strideLongCandidate` is at most `T.binaryObjective` at each
refined hypothesis. -/
theorem primalObj_strideLongCandidate_le (T : PolyTLSProblem d N lh lg) {r : ℕ}
    (hQ : T.IsQuadraticConstrained) (projX : (Fin d → ℝ) → (Fin d → ℝ))
    (nlp : ((Fin d → ℝ) × (Fin N → ℝ)) → ((Fin d → ℝ) × (Fin N → ℝ)))
    (v : Fin (r + 1) → SparseBasisIdx d N → ℝ) (i : Fin (r + 1)) :
    T.ssrSDP.primalObj (T.strideLongCandidate projX nlp v) ≤ T.binaryObjective
      (nlp (roundSparseVec projX (v i))).1 (nlp (roundSparseVec projX (v i))).2 := by
  rw [strideLongCandidate_def, T.primalObj_ssrLift hQ]
  exact T.binaryObjective_strideBestLocalPair_le projX nlp v i
end LongStep

end PolyTLSProblem

/-! ### STRIDE Trajectory, Global Convergence, and One-Step Certification -/

namespace MultiBlockSDP

section StrideConvergence
variable {B : Type*} {Idx : B → Type*} [Fintype B] [∀ b, Fintype (Idx b)] {m : ℕ}

/-- Safeguarded accept-reject rule selecting `XHat` iff `P.primalObj XHat ≤ P.primalObj XBar - ε`
and `XHat ∈ P.spectrahedron`, and retaining `XBar` otherwise. -/
noncomputable def strideAcceptReject (P : MultiBlockSDP B Idx m) (ε : ℝ)
    (XBar XHat : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b) :=
  @ite _ (P.primalObj XHat ≤ P.primalObj XBar - ε ∧ XHat ∈ P.spectrahedron)
    (Classical.propDecidable _) XHat XBar
/-- Unapplied definitional equality for `MultiBlockSDP.strideAcceptReject`. -/
theorem strideAcceptReject_def (P : MultiBlockSDP B Idx m) (ε : ℝ) : P.strideAcceptReject ε =
    fun XBar XHat ↦ @ite _ (P.primalObj XHat ≤ P.primalObj XBar - ε ∧ XHat ∈ P.spectrahedron)
      (Classical.propDecidable _) XHat XBar := by rfl
/-- Pointwise evaluation formula for `MultiBlockSDP.strideAcceptReject`. -/
theorem strideAcceptReject_apply (P : MultiBlockSDP B Idx m) (ε : ℝ)
    (XBar XHat : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.strideAcceptReject ε XBar XHat = @ite _ (P.primalObj XHat ≤ P.primalObj XBar - ε ∧
      XHat ∈ P.spectrahedron) (Classical.propDecidable _) XHat XBar := by rfl
/-- `P.strideAcceptReject ε XBar XHat` preserves membership in `P.spectrahedron`. -/
theorem strideAcceptReject_mem_spectrahedron {P : MultiBlockSDP B Idx m} (ε : ℝ)
    {XBar : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} (hBar : XBar ∈ P.spectrahedron)
    (XHat : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.strideAcceptReject ε XBar XHat ∈ P.spectrahedron := by
  rw [strideAcceptReject_apply]; split_ifs with h; exacts [h.2, hBar]
/-- For `0 ≤ ε`, `P.strideAcceptReject ε XBar XHat` never exceeds `P.primalObj XBar`. -/
theorem primalObj_strideAcceptReject_le {P : MultiBlockSDP B Idx m} {ε : ℝ} (hε : 0 ≤ ε)
    (XBar XHat : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.primalObj (P.strideAcceptReject ε XBar XHat) ≤ P.primalObj XBar := by
  rw [strideAcceptReject_apply]; split_ifs with h; · linarith [h.1]
  exact le_rfl
/-- If `P.strideAcceptReject ε XBar XHat ≠ XBar`, then `XHat` was accepted into `P.spectrahedron`
with `P.primalObj XHat ≤ P.primalObj XBar - ε`. -/
theorem eq_and_primalObj_le_of_strideAcceptReject_ne {P : MultiBlockSDP B Idx m} {ε : ℝ}
    {XBar XHat : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    (hne : P.strideAcceptReject ε XBar XHat ≠ XBar) :
    P.strideAcceptReject ε XBar XHat = XHat ∧
      P.primalObj (P.strideAcceptReject ε XBar XHat) ≤ P.primalObj XBar - ε ∧
      XHat ∈ P.spectrahedron := by
  classical
  rw [strideAcceptReject_apply] at hne ⊢
  split_ifs at hne ⊢ with h; · exact ⟨rfl, h.1, h.2⟩
  exact absurd rfl hne
/-- Primal-dual `STRIDE` trajectory predicate with acceptance margin `ε` and step sizes `σ`. -/
def IsStrideTrajectory (P : MultiBlockSDP B Idx m) (ε : ℝ) (σ : ℕ → ℝ)
    (X : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b))
    (y : ℕ → EuclideanSpace ℝ (Fin m))
    (S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) : Prop :=
  X 0 ∈ ProperCone.multiBlockPsdCone Idx ∧ S 0 ∈ ProperCone.multiBlockPsdCone Idx ∧ ∀ k : ℕ,
    P.IsProjKKT (X k - σ k • P.cost) (P.pgdStep (σ k) (X k)) (y (k + 1)) (S (k + 1)) ∧
      ∃ XHat, X (k + 1) = P.strideAcceptReject ε (P.pgdStep (σ k) (X k)) XHat
/-- Definitional equality for `MultiBlockSDP.IsStrideTrajectory`. -/
theorem isStrideTrajectory_def (P : MultiBlockSDP B Idx m) (ε : ℝ) (σ : ℕ → ℝ)
    (X : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b))
    (y : ℕ → EuclideanSpace ℝ (Fin m))
    (S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.IsStrideTrajectory ε σ X y S = (X 0 ∈ ProperCone.multiBlockPsdCone Idx ∧
      S 0 ∈ ProperCone.multiBlockPsdCone Idx ∧ ∀ k : ℕ, P.IsProjKKT (X k - σ k • P.cost)
        (P.pgdStep (σ k) (X k)) (y (k + 1)) (S (k + 1)) ∧ ∃ XHat,
          X (k + 1) = P.strideAcceptReject ε (P.pgdStep (σ k) (X k)) XHat) := by rfl
/-- Characterization of `MultiBlockSDP.IsStrideTrajectory`. -/
@[simp, grind =] theorem isStrideTrajectory_iff {P : MultiBlockSDP B Idx m} {ε : ℝ} {σ : ℕ → ℝ}
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} : P.IsStrideTrajectory ε σ X y S ↔
      X 0 ∈ ProperCone.multiBlockPsdCone Idx ∧ S 0 ∈ ProperCone.multiBlockPsdCone Idx ∧ ∀ k : ℕ,
        P.IsProjKKT (X k - σ k • P.cost) (P.pgdStep (σ k) (X k)) (y (k + 1)) (S (k + 1)) ∧
          ∃ XHat, X (k + 1) = P.strideAcceptReject ε (P.pgdStep (σ k) (X k)) XHat := by rfl
/-- Under `P.HasPrimalSlater`, every cone-feasible `(X₀, S₀)` and candidate generator `longStep`
induces a valid `STRIDE` trajectory. -/
theorem exists_isStrideTrajectory {P : MultiBlockSDP B Idx m} (hSlater : P.HasPrimalSlater)
    (ε : ℝ) (σ : ℕ → ℝ) {X₀ S₀ : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    (hX₀ : X₀ ∈ ProperCone.multiBlockPsdCone Idx) (hS₀ : S₀ ∈ ProperCone.multiBlockPsdCone Idx)
    (y₀ : EuclideanSpace ℝ (Fin m))
    (longStep : ℕ → (PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) →
      PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    ∃ (X : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b))
      (y : ℕ → EuclideanSpace ℝ (Fin m))
      (S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)),
      X 0 = X₀ ∧ y 0 = y₀ ∧ S 0 = S₀ ∧ (∀ k, X (k + 1) = P.strideAcceptReject ε
        (P.pgdStep (σ k) (X k)) (longStep k (P.pgdStep (σ k) (X k)))) ∧
        P.IsStrideTrajectory ε σ X y S := by
  let X : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b) := Nat.rec X₀ fun k Xk ↦
    P.strideAcceptReject ε (P.pgdStep (σ k) Xk) (longStep k (P.pgdStep (σ k) Xk))
  have hex : ∀ k : ℕ, ∃ yPlus : EuclideanSpace ℝ (Fin m),
      P.IsProjKKT (X k - σ k • P.cost) (P.pgdStep (σ k) (X k)) yPlus
        (P.projDualSlack (X k - σ k • P.cost) yPlus) := fun k ↦ by
    obtain ⟨yPlus, -, hkkt⟩ := P.exists_isProjKKT_of_hasPrimalSlater hSlater (X k - σ k • P.cost)
    exact ⟨yPlus, pgdStep_apply P (σ k) (X k) ▸ hkkt⟩
  exact ⟨X, Nat.rec y₀ fun k _ ↦ Classical.choose (hex k),
    Nat.rec S₀ fun k _ ↦ P.projDualSlack (X k - σ k • P.cost) (Classical.choose (hex k)),
    rfl, rfl, rfl, fun _ ↦ rfl,
    isStrideTrajectory_iff.mpr ⟨hX₀, hS₀, fun k ↦ ⟨Classical.choose_spec (hex k), _, rfl⟩⟩⟩
/-- Along any `STRIDE` trajectory, every iterate `X (k + 1)` lies in `P.spectrahedron`. -/
theorem IsStrideTrajectory.mem_spectrahedron_succ {P : MultiBlockSDP B Idx m} {ε : ℝ} {σ : ℕ → ℝ}
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S) (k : ℕ) :
    X (k + 1) ∈ P.spectrahedron := by
  obtain ⟨hkkt, XHat, hX⟩ := (isStrideTrajectory_iff.mp htraj).2.2 k
  exact hX ▸ P.strideAcceptReject_mem_spectrahedron ε hkkt.mem_spectrahedron XHat
/-- Along any `STRIDE` trajectory (`0 ≤ ε`, `0 < σ k`), `P.primalObj (X ·)` is nonincreasing
from iteration `1` onward. -/
theorem IsStrideTrajectory.primalObj_le_of_one_le {P : MultiBlockSDP B Idx m} {ε : ℝ} (hε : 0 ≤ ε)
    {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k)
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S)
    {k : ℕ} (hk : 1 ≤ k) : P.primalObj (X (k + 1)) ≤ P.primalObj (X k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨_, XHat, hXnext⟩ := (isStrideTrajectory_iff.mp htraj).2.2 (n + 1)
  exact hXnext ▸ (P.primalObj_strideAcceptReject_le hε _ XHat).trans
    (P.primalObj_pgdStep_le_self (hσ_pos (n + 1)) (htraj.mem_spectrahedron_succ n))
/-- Antitonicity of `n ↦ P.primalObj (X (n + 1))` along a `STRIDE` trajectory. -/
theorem IsStrideTrajectory.antitone_primalObj_succ {P : MultiBlockSDP B Idx m} {ε : ℝ}
    (hε : 0 ≤ ε) {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k)
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S) :
    Antitone (fun n : ℕ ↦ P.primalObj (X (n + 1))) := antitone_nat_of_succ_le fun n ↦
  htraj.primalObj_le_of_one_le hε hσ_pos (Nat.succ_le_succ n.zero_le)
/-- Strict `ε`-decrease at every accepted long step from iteration `1` onward. -/
theorem IsStrideTrajectory.primalObj_lt_sub_of_accepted {P : MultiBlockSDP B Idx m} {ε : ℝ}
    (hε : 0 < ε) {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k)
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S)
    {k : ℕ} (hk : 1 ≤ k) (hacc : X (k + 1) ≠ P.pgdStep (σ k) (X k)) :
    P.primalObj (X (k + 1)) < P.primalObj (X k) - ε := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; have hXk := htraj.mem_spectrahedron_succ n
  obtain ⟨_, XHat, hXnext⟩ := (isStrideTrajectory_iff.mp htraj).2.2 (n + 1)
  obtain ⟨hacc_eq, hle_sub, hXHat_mem⟩ := P.eq_and_primalObj_le_of_strideAcceptReject_ne
    (show P.strideAcceptReject ε (P.pgdStep (σ (n + 1)) (X (n + 1))) XHat ≠
      P.pgdStep (σ (n + 1)) (X (n + 1)) from hXnext ▸ hacc)
  rw [← hXnext] at hle_sub
  have hpgd_ne : P.pgdStep (σ (n + 1)) (X (n + 1)) ≠ X (n + 1) := fun heq ↦ by
    have hOpt := (P.pgdStep_eq_self_iff_isPrimalOptimal ⟨X (n + 1), hXk⟩ (hσ_pos (n + 1))).mp heq
    have hmin : P.primalObj (X (n + 1)) ≤ P.primalObj (X (n + 2)) := by
      rw [hXnext, hacc_eq]; exact (isPrimalOptimal_iff.mp hOpt).2 XHat hXHat_mem
    rw [heq] at hle_sub; linarith
  linarith [P.primalObj_pgdStep_lt_of_ne (hσ_pos (n + 1)) hXk hpgd_ne]
private lemma primalObj_le_sub_card_accepted {P : MultiBlockSDP B Idx m} {ε : ℝ} (hε : 0 < ε)
    {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k)
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S)
    [DecidablePred fun k ↦ X (k + 1) ≠ P.pgdStep (σ k) (X k)] (N : ℕ) :
    P.primalObj (X (N + 1)) ≤ P.primalObj (X 1) - (((Finset.Ico 1 (N + 1)).filter
      (fun k ↦ X (k + 1) ≠ P.pgdStep (σ k) (X k))).card : ℝ) * ε := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIco : Finset.Ico 1 (N + 2) = insert (N + 1) (Finset.Ico 1 (N + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.filter_insert]; split_ifs with hacc
    · rw [Finset.card_insert_of_notMem (fun h ↦ by simp at h), Nat.cast_add, Nat.cast_one]
      linarith [htraj.primalObj_lt_sub_of_accepted hε hσ_pos (by omega) hacc]
    · linarith [htraj.primalObj_le_of_one_le hε.le hσ_pos (k := N + 1) (by omega)]
private lemma tendsto_primalObj_atBot_of_infinite_accepted {P : MultiBlockSDP B Idx m} {ε : ℝ}
    (hε : 0 < ε) {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k)
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S)
    (hinf : {k : ℕ | X (k + 1) ≠ P.pgdStep (σ k) (X k)}.Infinite) :
    Filter.Tendsto (fun n : ℕ ↦ P.primalObj (X (n + 1))) Filter.atTop Filter.atBot := by
  classical
  have hinf1 : {k : ℕ | 1 ≤ k ∧ X (k + 1) ≠ P.pgdStep (σ k) (X k)}.Infinite :=
    (hinf.sdiff (Set.finite_singleton 0)).mono
      (fun k (hk : k ∈ {k : ℕ | X (k + 1) ≠ P.pgdStep (σ k) (X k)} \ {0}) ↦
        ⟨Nat.one_le_iff_ne_zero.mpr hk.2, hk.1⟩)
  rw [Filter.tendsto_atTop_atBot]; intro B
  obtain ⟨M, hM⟩ := exists_nat_gt ((P.primalObj (X 1) - B) / ε)
  obtain ⟨F, hF_sub, hF_card⟩ := hinf1.exists_subset_card_eq M
  let N := F.sup id; refine ⟨N, fun n hn ↦ ?_⟩
  have hF_le : (M : ℝ) ≤ (((Finset.Ico 1 (N + 1)).filter
      (fun k ↦ X (k + 1) ≠ P.pgdStep (σ k) (X k))).card : ℝ) :=
    hF_card ▸ Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(hF_sub hk).1, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩,
        (hF_sub hk).2⟩)
  have hdec := primalObj_le_sub_card_accepted hε hσ_pos htraj N
  have hant := htraj.antitone_primalObj_succ hε.le hσ_pos hn
  have hMε : P.primalObj (X 1) - B < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  linarith [mul_le_mul_of_nonneg_right hF_le hε.le]
/-- Finiteness of accepted rank-one strides under `P.HasPrimalSlater`, `0 < ε`, `0 < σ k`, and
`⊥ < P.primalOptVal`. -/
theorem stride_accepted_steps_finite {P : MultiBlockSDP B Idx m} (hSlater : P.HasPrimalSlater)
    {ε : ℝ} (hε : 0 < ε) {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k) (hbot : ⊥ < P.primalOptVal)
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S) :
    {k : ℕ | X (k + 1) ≠ P.pgdStep (σ k) (X k)}.Finite := by
  obtain ⟨yStar, -, hy_eq⟩ := hSlater.exists_dualOptimal_of_bot_lt hbot; by_contra hinf
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.mp
    (tendsto_primalObj_atBot_of_infinite_accepted hε hσ_pos htraj hinf) (P.dualObj yStar - 1)
  have hlt : P.primalObj (X (N + 1)) < P.dualObj yStar := by linarith [hN N le_rfl]
  have hlb := P.primalOptVal_le_of_mem_spectrahedron (htraj.mem_spectrahedron_succ N)
  rw [← hy_eq, EReal.coe_le_coe_iff] at hlb; linarith
private lemma abel_sum_antitone_le {α d : ℕ → ℝ} (hα_anti : Antitone α)
    (hd_nn : ∀ j, 0 ≤ d j) (T : ℕ) :
    (∑ j ∈ Finset.range T, α j * (d j - d (j + 1))) + α T * d T ≤ α 0 * d 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hstep : (α (T + 1) - α T) * d (T + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hα_anti (Nat.le_succ T))) (hd_nn (T + 1))
    linarith
private lemma pgd_tail_primalObj_le {P : MultiBlockSDP B Idx m} (hne : P.spectrahedron.Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k) (hσ_mono : Monotone σ)
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S) {K₀ : ℕ}
    (hK₀ : 1 ≤ K₀) (htail : ∀ k ≥ K₀, X (k + 1) = P.pgdStep (σ k) (X k))
    {Z : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} (hZ : Z ∈ P.spectrahedron)
    {T : ℕ} (hT : 1 ≤ T) :
    P.primalObj (X (K₀ + T)) ≤ P.primalObj Z + ‖X K₀ - Z‖ ^ 2 / (2 * σ K₀ * T) := by
  let α : ℕ → ℝ := fun j ↦ (2 * σ (K₀ + j))⁻¹; let d : ℕ → ℝ := fun j ↦ ‖X (K₀ + j) - Z‖ ^ 2
  have hα_anti : Antitone α := fun i j hij ↦
    inv_anti₀ (by linarith [hσ_pos (K₀ + i)]) (by linarith [hσ_mono (Nat.add_le_add_left hij K₀)])
  have hterm : ∀ j : ℕ, P.primalObj (X (K₀ + j + 1)) - P.primalObj Z ≤ α j * (d j - d (j + 1)) :=
    fun j ↦ by
      have h3 := P.pgdStep_three_point_le hne (σ (K₀ + j)) (X (K₀ + j)) hZ
      rw [← htail (K₀ + j) (Nat.le_add_right K₀ j)] at h3
      have hnn : 0 ≤ ‖X (K₀ + j + 1) - X (K₀ + j)‖ ^ 2 := sq_nonneg _
      have hd1 : d (j + 1) = ‖X (K₀ + j + 1) - Z‖ ^ 2 := by dsimp [d]; rw [Nat.add_assoc]
      have hpos : 0 < 2 * σ (K₀ + j) := by linarith [hσ_pos (K₀ + j)]
      have hmul := mul_le_mul_of_nonneg_left (show 2 * σ (K₀ + j) *
        (P.primalObj (X (K₀ + j + 1)) - P.primalObj Z) ≤ d j - d (j + 1) by
          rw [hd1]; dsimp [d]; linarith) (inv_nonneg.mpr hpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
  have hmono_sum : (T : ℝ) * (P.primalObj (X (K₀ + T)) - P.primalObj Z) ≤
      ∑ j ∈ Finset.range T, (P.primalObj (X (K₀ + j + 1)) - P.primalObj Z) := by
    calc (T : ℝ) * (P.primalObj (X (K₀ + T)) - P.primalObj Z)
        = ∑ _j ∈ Finset.range T, (P.primalObj (X (K₀ + T)) - P.primalObj Z) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range T, (P.primalObj (X (K₀ + j + 1)) - P.primalObj Z) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjT : K₀ + j ≤ K₀ + T - 1 := by have := Finset.mem_range.mp hj; omega
            have hant := htraj.antitone_primalObj_succ hε hσ_pos hjT
            dsimp only at hant; rw [show K₀ + T - 1 + 1 = K₀ + T by omega] at hant; linarith
  have habel := @abel_sum_antitone_le α d hα_anti (fun j ↦ sq_nonneg _) T
  have hsum_le : (T : ℝ) * (P.primalObj (X (K₀ + T)) - P.primalObj Z) ≤ α 0 * d 0 := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range T) ↦ hterm j
    have h2 : 0 ≤ α T * d T :=
      mul_nonneg (inv_nonneg.mpr (by linarith [hσ_pos (K₀ + T)])) (sq_nonneg _)
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hdiv := (le_div_iff₀' hT_pos).mpr hsum_le
  have hrhs : α 0 * d 0 / (T : ℝ) = ‖X K₀ - Z‖ ^ 2 / (2 * σ K₀ * T) := by dsimp [α, d]; ring
  linarith
/-- **Global Convergence of `STRIDE`**: under `P.HasPrimalSlater`, `0 < ε`, and a nondecreasing
positive step-size schedule `σ`, `(P.primalObj (X k) : EReal)` converges to `P.primalOptVal`. -/
theorem stride_global_convergence {P : MultiBlockSDP B Idx m} (hSlater : P.HasPrimalSlater)
    {ε : ℝ} (hε : 0 < ε) {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k) (hσ_mono : Monotone σ)
    {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S) :
    Filter.Tendsto (fun k ↦ (P.primalObj (X k) : EReal)) Filter.atTop (𝓝 P.primalOptVal) := by
  classical
  have hne := hSlater.spectrahedron_nonempty
  let u : ℕ → EReal := fun n ↦ (P.primalObj (X (n + 1)) : EReal)
  have hu_tend := tendsto_atTop_iInf fun a b hab ↦
    EReal.coe_le_coe_iff.mpr (htraj.antitone_primalObj_succ hε.le hσ_pos hab)
  have hge : P.primalOptVal ≤ ⨅ n, u n :=
    le_iInf fun n ↦ P.primalOptVal_le_of_mem_spectrahedron (htraj.mem_spectrahedron_succ n)
  have hle : ⨅ n, u n ≤ P.primalOptVal := by
    by_cases hfin : {k : ℕ | X (k + 1) ≠ P.pgdStep (σ k) (X k)}.Finite
    · let K₀ := hfin.toFinset.sup id + 2
      have htail : ∀ k ≥ K₀, X (k + 1) = P.pgdStep (σ k) (X k) := fun k hk ↦ by
        by_contra hacc
        have hsup := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hacc); change k ≤ _ at hsup
        omega
      rw [primalOptVal_def, ProperCone.primalOptVal_def, ← spectrahedron_def]
      refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun Z hZ ↦ ?_; rw [← primalObj_apply]
      have hub : ∀ T : ℕ, ⨅ n, u n ≤
          ((P.primalObj Z + ‖X K₀ - Z‖ ^ 2 / (2 * σ K₀ * (T + 1 : ℕ)) : ℝ) : EReal) :=
        fun T ↦ (iInf_le u (K₀ + T)).trans <| EReal.coe_le_coe_iff.mpr <| by
          simpa [Nat.add_assoc] using pgd_tail_primalObj_le hne hε.le hσ_pos hσ_mono htraj
            (by omega) htail hZ (T := T + 1) (by omega)
      have hreal_tend : Filter.Tendsto
          (fun T : ℕ ↦ P.primalObj Z + ‖X K₀ - Z‖ ^ 2 / (2 * σ K₀ * (T + 1 : ℕ)))
          Filter.atTop (𝓝 (P.primalObj Z)) := by
        simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop
            (mul_pos two_pos (hσ_pos K₀))
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))))
      exact ge_of_tendsto (EReal.tendsto_coe.mpr hreal_tend) (Filter.Eventually.of_forall hub)
    · refine EReal.le_of_forall_lt_iff_le.mp fun z _ ↦ ?_
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.mp
        (tendsto_primalObj_atBot_of_infinite_accepted hε hσ_pos htraj hfin) z
      exact (iInf_le u N).trans (EReal.coe_le_coe_iff.mpr (hN N le_rfl))
  rw [le_antisymm hle hge] at hu_tend; exact (Filter.tendsto_add_atTop_iff_nat 1).mp hu_tend
/-- Real-valued corollary of `MultiBlockSDP.stride_global_convergence`
when `⊥ < P.primalOptVal`. -/
theorem stride_global_convergence_toReal {P : MultiBlockSDP B Idx m} (hSlater : P.HasPrimalSlater)
    {ε : ℝ} (hε : 0 < ε) {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k) (hσ_mono : Monotone σ)
    (hbot : ⊥ < P.primalOptVal) {X S : ℕ → PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)} (htraj : P.IsStrideTrajectory ε σ X y S) :
    Filter.Tendsto (fun k ↦ P.primalObj (X k)) Filter.atTop (𝓝 P.primalOptVal.toReal) := by
  obtain ⟨Z₀, hZ₀⟩ := hSlater.spectrahedron_nonempty
  have htop :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (P.primalOptVal_le_of_mem_spectrahedron hZ₀)
  simpa only [Function.comp_def, EReal.toReal_coe] using
    (EReal.tendsto_toReal htop hbot.ne').comp
      (P.stride_global_convergence hSlater hε hσ_pos hσ_mono htraj)
/-- **One-Step Optimality Certification**: if `X₀` is primal-optimal, `0 < σ₀`, `0 < ε`, and
`(P.pgdStep σ₀ X₀, y₁, S₁)` solves the first projection KKT subproblem, then
`P.pgdStep σ₀ X₀ = X₀`, `strideAcceptReject` returns `X₀`, and `(X₀, σ₀⁻¹ • y₁, σ₀⁻¹ • S₁)` has
zero KKT residual. -/
theorem one_step_certification_of_isPrimalOptimal {P : MultiBlockSDP B Idx m}
    {X₀ S₁ : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)} {y₁ : EuclideanSpace ℝ (Fin m)}
    {σ₀ ε : ℝ} (hOpt : P.IsPrimalOptimal X₀) (hσ : 0 < σ₀) (hε : 0 < ε)
    (hProjKKT : P.IsProjKKT (X₀ - σ₀ • P.cost) (P.pgdStep σ₀ X₀) y₁ S₁)
    (XHat : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)) :
    P.pgdStep σ₀ X₀ = X₀ ∧ P.strideAcceptReject ε (P.pgdStep σ₀ X₀) XHat = X₀ ∧
      P.IsKKT X₀ (σ₀⁻¹ • y₁) (σ₀⁻¹ • S₁) ∧
      P.maxKKTResidual X₀ (σ₀⁻¹ • y₁) (σ₀⁻¹ • S₁) = 0 := by
  obtain ⟨hX₀_mem, hX₀_min⟩ := isPrimalOptimal_iff.mp hOpt
  have hpgd := (P.pgdStep_eq_self_iff_isPrimalOptimal ⟨X₀, hX₀_mem⟩ hσ).mpr hOpt
  have hacc : P.strideAcceptReject ε (P.pgdStep σ₀ X₀) XHat = X₀ := by
    rw [hpgd, strideAcceptReject_apply]; split_ifs with h
    · linarith [hX₀_min XHat h.2, h.1]
    · rfl
  rw [hpgd, isProjKKT_iff] at hProjKKT; obtain ⟨_, hdu, hX₀_cone, hS₁_cone, hcompl⟩ := hProjKKT
  have hdu_scaled : P.primalMap.adjoint (σ₀⁻¹ • y₁) + σ₀⁻¹ • S₁ = P.cost := by
    rw [map_smul, ← smul_add, show P.primalMap.adjoint y₁ + S₁ = σ₀ • P.cost by rw [hdu]; abel,
      inv_smul_smul₀ hσ.ne']
  have hS_scaled : σ₀⁻¹ • S₁ ∈ ProperCone.multiBlockPsdCone Idx :=
    Submodule.smul_mem _ (NNReal.mk (σ₀⁻¹) (inv_nonneg.mpr hσ.le)) hS₁_cone
  have hkkt : P.IsKKT X₀ (σ₀⁻¹ • y₁) (σ₀⁻¹ • S₁) := isKKT_iff.mpr
    ⟨hX₀_mem, isDualPairFeasible_iff.mpr ⟨hdu_scaled, hS_scaled⟩,
      by rw [inner_smul_right, hcompl, mul_zero]⟩
  exact ⟨hpgd, hacc, hkkt,
    (P.maxKKTResidual_eq_zero_iff_isKKT (σ₀⁻¹ • y₁) hX₀_cone hS_scaled).mpr hkkt⟩
end StrideConvergence

end MultiBlockSDP

namespace PolyTLSProblem

/-- **One-Step Certification of Warm-Started Fast Heuristics**: when `(SSR)` is exact,
`T.IsQuadraticConstrained` holds, and `(xHat, θHat)` globally minimizes `T.toSemialgebraicPOP`,
lifting `X₀ := T.ssrLift xHat θHat` and solving one projection subproblem certifies optimality. -/
theorem one_step_certification_of_isGlobalMinimizer {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (hQ : T.IsQuadraticConstrained)
    (hexact : T.ssrSDP.primalOptVal = T.toSemialgebraicPOP.popInf)
    {xHat : Fin d → ℝ} {θHat : Fin N → ℝ}
    (hmin : T.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim xHat θHat))
    {σ₀ ε : ℝ} (hσ : 0 < σ₀) (hε : 0 < ε)
    {y₁ : EuclideanSpace ℝ (Fin T.ssrConstraintCount)}
    {S₁ : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)}
    (hProjKKT : T.ssrSDP.IsProjKKT (T.ssrLift xHat θHat - σ₀ • T.ssrSDP.cost)
      (T.ssrSDP.pgdStep σ₀ (T.ssrLift xHat θHat)) y₁ S₁)
    (XCand : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)) :
    let X₀ := T.ssrLift xHat θHat
    T.ssrSDP.pgdStep σ₀ X₀ = X₀ ∧
      T.ssrSDP.strideAcceptReject ε (T.ssrSDP.pgdStep σ₀ X₀) XCand = X₀ ∧
      T.ssrSDP.IsKKT X₀ (σ₀⁻¹ • y₁) (σ₀⁻¹ • S₁) ∧
      T.ssrSDP.maxKKTResidual X₀ (σ₀⁻¹ • y₁) (σ₀⁻¹ • S₁) = 0 :=
  T.ssrSDP.one_step_certification_of_isPrimalOptimal
    (((T.ssrSDP_rank_one_solutions hQ hexact).1 xHat θHat hmin).1) hσ hε hProjKKT XCand

end PolyTLSProblem

end Papers.arxiv_2109_03349
