module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling
   Liang, Heng Yang, "Fast and Certifiable Trajectory Optimization", arXiv:2406.05846,
   https://arxiv.org/abs/2406.05846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.VolumeLP
public import PaperLib.Optimization.SumOfSquares.SparsePositivstellensatz

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Fast and Certifiable Trajectory Optimization

Core mathematical objects for Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling Liang, and Heng Yang,
*Fast and Certifiable Trajectory Optimization* (`arXiv:2406.05846`):

1. **Polynomial Optimization with Chain-like Sparsity** (Definition 1,
   `eq:strom:popsdp:index-chainrule`, `eq:strom:popsdp:chain-sparse-pop`): built on the canonical
   library carriers `Optimization.SumOfSquares.HasChainSparsity` and
   `Optimization.SparseMoments.globalProj`, defining `ChainSparsePOP`, `ChainSparsePOP.IsFeasible`,
   `ChainSparsePOP.objective`, and `ChainSparsePOP.optVal`.
2. **Riesz Functional & Sparse Moment Relaxation** (Proposition 1,
   `eq:strom:popsdp:linearfunctional`, `eq:strom:popsdp:kappa-lowerbound`,
   `eq:strom:popsdp:sparse-momentrelax`): `monomialDim`, `cliqueRiesz`, `diracTMS`,
   `ChainSparsePOP.minOrder`, `ChainSparsePOP.cliqueMomentMatrix`,
   `ChainSparsePOP.cliqueLocalizingMatrix`, `ChainSparsePOP.cliqueLocalizingVector`,
   `ChainSparsePOP.IsSparseMomentFeasible`, `ChainSparsePOP.momentObj`, `ChainSparsePOP.relaxVal`,
   and `suboptimalityGap`.
3. **Multi-Block Symmetric Matrix Space, Standard Multi-Block SDP & Rank-1 Lifting**
   (`eq:def-X`, `eq:strom:popsdp:standardsdp`, `eq:strom:sgsadmm:standardsdp-dual`,
   `eq:strom:sgsadmm:rank1-lifting`): `BlockSymmSpace`, `blockPsdCone`, `blockPsdProj`,
   `MultiBlockSDP`, `rankOneMomentMatrix`, `rankOneLocalizingMatrix`, and `rankOneLift`.
-/

public section

namespace Papers.arxiv_2406_05846

open MvPolynomial Optimization.SumOfSquares PaperLib.Optimization.SparseMoments
open scoped Matrix BigOperators RealInnerProductSpace

/-! ### 1. Chain-like Sparsity and Chain-Sparse Polynomial Optimization -/

/-- Evaluation of a lifted clique polynomial `rename Subtype.val p` at `z` equals evaluating `p`
at `globalProj I z`. -/
@[simp]
theorem eval_rename_clique {d : ℕ} (I : Finset (Fin d)) (z : Fin d → ℝ)
    (p : MvPolynomial I ℝ) :
    MvPolynomial.eval z (MvPolynomial.rename Subtype.val p) =
      MvPolynomial.eval (globalProj I z) p := by
  rw [MvPolynomial.eval_rename, globalProj_def]
  rfl

/-- Polynomial optimization problem with chain-like sparsity (Definition 1,
`eq:strom:popsdp:chain-sparse-pop`). -/
structure ChainSparsePOP (d N : ℕ) where
  /-- Index cliques `I_1, ..., I_N ⊆ [d]`. -/
  cliques : Fin N → Finset (Fin d)
  /-- Chain-like sparsity condition (`eq:strom:popsdp:index-chainrule`). -/
  chain : HasChainSparsity cliques
  /-- Clique objective polynomials `f_k ∈ ℝ[z(I_k)]`. -/
  obj : ∀ k : Fin N, MvPolynomial (cliques k) ℝ
  /-- Number of inequality constraints `|𝒢_k|` in clique `k`. -/
  numIneq : Fin N → ℕ
  /-- Clique inequality polynomials `g_{k,i} ∈ ℝ[z(I_k)]` (`g_{k,i}(z(I_k)) ≥ 0`). -/
  ineq : ∀ k : Fin N, Fin (numIneq k) → MvPolynomial (cliques k) ℝ
  /-- Number of equality constraints `|ℋ_k|` in clique `k`. -/
  numEq : Fin N → ℕ
  /-- Clique equality polynomials `h_{k,j} ∈ ℝ[z(I_k)]` (`h_{k,j}(z(I_k)) = 0`). -/
  eqCon : ∀ k : Fin N, Fin (numEq k) → MvPolynomial (cliques k) ℝ

/-- Feasibility of `z ∈ ℝ^d` for the chain-sparse POP `P` (`eq:strom:popsdp:chain-sparse-pop`). -/
def ChainSparsePOP.IsFeasible {d N : ℕ} (P : ChainSparsePOP d N) (z : Fin d → ℝ) : Prop :=
  (∀ (k : Fin N) (i : Fin (P.numIneq k)),
      0 ≤ MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i)) ∧
    (∀ (k : Fin N) (j : Fin (P.numEq k)),
      MvPolynomial.eval (globalProj (P.cliques k) z) (P.eqCon k j) = 0)

/-- Definitional unfolding of `ChainSparsePOP.IsFeasible`. -/
theorem ChainSparsePOP.isFeasible_def {d N : ℕ} (P : ChainSparsePOP d N) (z : Fin d → ℝ) :
    P.IsFeasible z =
      ((∀ (k : Fin N) (i : Fin (P.numIneq k)),
          0 ≤ MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i)) ∧
        (∀ (k : Fin N) (j : Fin (P.numEq k)),
          MvPolynomial.eval (globalProj (P.cliques k) z) (P.eqCon k j) = 0)) := by
  rfl

@[simp]
theorem ChainSparsePOP.isFeasible_iff {d N : ℕ} {P : ChainSparsePOP d N} {z : Fin d → ℝ} :
    P.IsFeasible z ↔
      (∀ (k : Fin N) (i : Fin (P.numIneq k)),
          0 ≤ MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i)) ∧
        (∀ (k : Fin N) (j : Fin (P.numEq k)),
          MvPolynomial.eval (globalProj (P.cliques k) z) (P.eqCon k j) = 0) := by
  rfl

/-- Objective value `∑_{k=1}^N f_k(z(I_k))` of the chain-sparse POP `P`
(`eq:strom:popsdp:chain-sparse-pop-obj`). -/
noncomputable def ChainSparsePOP.objective {d N : ℕ} (P : ChainSparsePOP d N)
    (z : Fin d → ℝ) : ℝ :=
  ∑ k : Fin N, MvPolynomial.eval (globalProj (P.cliques k) z) (P.obj k)

/-- Definitional unfolding of `ChainSparsePOP.objective`. -/
theorem ChainSparsePOP.objective_def {d N : ℕ} (P : ChainSparsePOP d N) (z : Fin d → ℝ) :
    P.objective z =
      ∑ k : Fin N, MvPolynomial.eval (globalProj (P.cliques k) z) (P.obj k) := by
  rfl

/-- Feasible objective value set `{P.objective z | P.IsFeasible z}`. -/
noncomputable def ChainSparsePOP.objectiveSet {d N : ℕ} (P : ChainSparsePOP d N) : Set ℝ :=
  P.objective '' {z | P.IsFeasible z}

/-- Definitional unfolding of `ChainSparsePOP.objectiveSet`. -/
theorem ChainSparsePOP.objectiveSet_def {d N : ℕ} (P : ChainSparsePOP d N) :
    P.objectiveSet = P.objective '' {z | P.IsFeasible z} := by
  rfl

@[simp]
theorem ChainSparsePOP.mem_objectiveSet_iff {d N : ℕ} {P : ChainSparsePOP d N} {r : ℝ} :
    r ∈ P.objectiveSet ↔ ∃ z : Fin d → ℝ, P.IsFeasible z ∧ P.objective z = r := by
  rfl

/-- Optimal value `p⋆ = inf {P.objective z | P.IsFeasible z}` of `P`. -/
noncomputable def ChainSparsePOP.optVal {d N : ℕ} (P : ChainSparsePOP d N) : ℝ :=
  sInf P.objectiveSet

/-- Definitional unfolding of `ChainSparsePOP.optVal`. -/
theorem ChainSparsePOP.optVal_def {d N : ℕ} (P : ChainSparsePOP d N) :
    P.optVal = sInf P.objectiveSet := by
  rfl

/-- Set of equality constraint polynomials of clique `k`. -/
def ChainSparsePOP.cliqueEqSet {d N : ℕ} (P : ChainSparsePOP d N) (k : Fin N) :
    Set (MvPolynomial (P.cliques k) ℝ) :=
  Set.range (P.eqCon k)

/-- Set of inequality constraint polynomials of clique `k`. -/
def ChainSparsePOP.cliqueIneqSet {d N : ℕ} (P : ChainSparsePOP d N) (k : Fin N) :
    Set (MvPolynomial (P.cliques k) ℝ) :=
  Set.range (P.ineq k)

@[simp]
theorem ChainSparsePOP.mem_cliqueEqSet_iff {d N : ℕ} {P : ChainSparsePOP d N} {k : Fin N}
    {p : MvPolynomial (P.cliques k) ℝ} :
    p ∈ P.cliqueEqSet k ↔ ∃ j : Fin (P.numEq k), P.eqCon k j = p := by
  rfl

@[simp]
theorem ChainSparsePOP.mem_cliqueIneqSet_iff {d N : ℕ} {P : ChainSparsePOP d N} {k : Fin N}
    {p : MvPolynomial (P.cliques k) ℝ} :
    p ∈ P.cliqueIneqSet k ↔ ∃ i : Fin (P.numIneq k), P.ineq k i = p := by
  rfl

/-- Feasibility of `z` in terms of `Optimization.SumOfSquares.polyBasicSet` on each clique. -/
theorem ChainSparsePOP.isFeasible_iff_forall_mem_polyBasicSet {d N : ℕ} {P : ChainSparsePOP d N}
    {z : Fin d → ℝ} :
    P.IsFeasible z ↔
      ∀ k : Fin N, globalProj (P.cliques k) z ∈
        polyBasicSet (P.cliqueEqSet k) (P.cliqueIneqSet k) := by
  simp only [isFeasible_iff, mem_polyBasicSet_iff, mem_cliqueEqSet_iff, mem_cliqueIneqSet_iff]
  constructor
  · rintro ⟨hineq, heq⟩ k
    exact ⟨fun p ⟨j, hj⟩ ↦ hj ▸ heq k j, fun q ⟨i, hi⟩ ↦ hi ▸ hineq k i⟩
  · intro h
    exact ⟨fun k i ↦ (h k).2 (P.ineq k i) ⟨i, rfl⟩, fun k j ↦ (h k).1 (P.eqCon k j) ⟨j, rfl⟩⟩

/-! ### 2. Monomial Dimension, Riesz Functional, and Sparse Moment Relaxation -/

/-- Dimension `s(m, n) = C(n + m, m)` of the space of `m`-variate polynomials of degree `≤ n`. -/
def monomialDim (m n : ℕ) : ℕ :=
  (n + m).choose m

/-- Definitional unfolding of `monomialDim`. -/
theorem monomialDim_def (m n : ℕ) : monomialDim m n = (n + m).choose m := by
  rfl

/-- The cardinality of `BoundedDegreeIndex I n` equals `monomialDim I.card n`. -/
theorem card_boundedDegreeIndex_eq_monomialDim {d : ℕ} (I : Finset (Fin d)) (n : ℕ) :
    Fintype.card (BoundedDegreeIndex I n) = monomialDim I.card n := by
  rw [card_boundedDegreeIndex, Fintype.card_coe, monomialDim_def]

/-- Restriction of the global Riesz linear functional `MvPolynomial.rieszFunctional φ`
(`eq:strom:popsdp:linearfunctional`) to polynomials in clique `I`. -/
noncomputable def cliqueRiesz {d : ℕ} (I : Finset (Fin d)) (φ : (Fin d →₀ ℕ) → ℝ) :
    MvPolynomial I ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.rieszFunctional φ).comp (MvPolynomial.rename (R := ℝ) Subtype.val).toLinearMap

/-- Definitional unfolding of `cliqueRiesz`. -/
theorem cliqueRiesz_def {d : ℕ} (I : Finset (Fin d)) (φ : (Fin d →₀ ℕ) → ℝ) :
    cliqueRiesz I φ =
      (MvPolynomial.rieszFunctional φ).comp
        (MvPolynomial.rename (R := ℝ) Subtype.val).toLinearMap := by
  rfl

@[simp]
theorem cliqueRiesz_apply {d : ℕ} (I : Finset (Fin d)) (φ : (Fin d →₀ ℕ) → ℝ)
    (p : MvPolynomial I ℝ) :
    cliqueRiesz I φ p = MvPolynomial.rieszFunctional φ (MvPolynomial.rename Subtype.val p) := by
  rfl

theorem cliqueRiesz_one {d : ℕ} (I : Finset (Fin d)) (φ : (Fin d →₀ ℕ) → ℝ) :
    cliqueRiesz I φ 1 = φ 0 := by
  rw [cliqueRiesz_apply, map_one, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero',
    MvPolynomial.rieszFunctional_monomial, one_mul]

/-- The Dirac truncated moment sequence `φ_α = z^α` generated by a point `z ∈ ℝ^d`. -/
def diracTMS {d : ℕ} (z : Fin d → ℝ) : (Fin d →₀ ℕ) → ℝ :=
  fun α ↦ α.prod fun i e ↦ z i ^ e

/-- Definitional unfolding of `diracTMS`. -/
theorem diracTMS_def {d : ℕ} (z : Fin d → ℝ) :
    diracTMS z = fun α ↦ α.prod fun i e ↦ z i ^ e := by
  rfl

@[simp]
theorem diracTMS_apply {d : ℕ} (z : Fin d → ℝ) (α : Fin d →₀ ℕ) :
    diracTMS z α = α.prod fun i e ↦ z i ^ e := by
  rfl

theorem diracTMS_zero {d : ℕ} (z : Fin d → ℝ) : diracTMS z 0 = 1 := by
  simp [diracTMS_apply]

/-- The Riesz functional of `diracTMS z` equals polynomial evaluation at `z`. -/
theorem rieszFunctional_diracTMS {d : ℕ} (z : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.rieszFunctional (diracTMS z) p = MvPolynomial.eval z p := by
  rw [MvPolynomial.rieszFunctional_apply, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [diracTMS_apply, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- On any clique `I`, `cliqueRiesz I (diracTMS z)` equals
`(MvPolynomial.aeval (globalProj I z)).toLinearMap`. -/
theorem cliqueRiesz_diracTMS_eq_aeval {d : ℕ} (I : Finset (Fin d)) (z : Fin d → ℝ) :
    cliqueRiesz I (diracTMS z) = (MvPolynomial.aeval (globalProj I z)).toLinearMap := by
  ext p
  change cliqueRiesz I (diracTMS z) (MvPolynomial.monomial p 1) =
    MvPolynomial.eval (globalProj I z) (MvPolynomial.monomial p 1)
  rw [cliqueRiesz_apply, rieszFunctional_diracTMS, eval_rename_clique]

/-- Minimum relaxation order condition (`eq:strom:popsdp:kappa-lowerbound`):
`2 * κ ≥ max { deg(f_k), 2 * ⌈deg(g_{k,i})/2⌉, deg(h_{k,j}) }`. -/
def ChainSparsePOP.IsValidOrder {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) : Prop :=
  (∀ k : Fin N, (P.obj k).totalDegree ≤ 2 * κ) ∧
    (∀ (k : Fin N) (i : Fin (P.numIneq k)), polyHalfDegree (P.ineq k i) ≤ κ) ∧
    (∀ (k : Fin N) (j : Fin (P.numEq k)), (P.eqCon k j).totalDegree ≤ 2 * κ)

/-- Definitional unfolding of `ChainSparsePOP.IsValidOrder`. -/
theorem ChainSparsePOP.isValidOrder_def {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) :
    P.IsValidOrder κ =
      ((∀ k : Fin N, (P.obj k).totalDegree ≤ 2 * κ) ∧
        (∀ (k : Fin N) (i : Fin (P.numIneq k)), polyHalfDegree (P.ineq k i) ≤ κ) ∧
        (∀ (k : Fin N) (j : Fin (P.numEq k)), (P.eqCon k j).totalDegree ≤ 2 * κ)) := by
  rfl

@[simp]
theorem ChainSparsePOP.isValidOrder_iff {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ} :
    P.IsValidOrder κ ↔
      (∀ k : Fin N, (P.obj k).totalDegree ≤ 2 * κ) ∧
        (∀ (k : Fin N) (i : Fin (P.numIneq k)), polyHalfDegree (P.ineq k i) ≤ κ) ∧
        (∀ (k : Fin N) (j : Fin (P.numEq k)), (P.eqCon k j).totalDegree ≤ 2 * κ) := by
  rfl

/-- Explicit minimal relaxation order `κ₀` (`eq:strom:popsdp:kappa-lowerbound`). -/
noncomputable def ChainSparsePOP.minOrder {d N : ℕ} (P : ChainSparsePOP d N) : ℕ :=
  max (Finset.univ.sup fun k : Fin N ↦ polyHalfDegree (P.obj k))
    (max (Finset.univ.sup fun k : Fin N ↦
        Finset.univ.sup fun i : Fin (P.numIneq k) ↦ polyHalfDegree (P.ineq k i))
      (Finset.univ.sup fun k : Fin N ↦
        Finset.univ.sup fun j : Fin (P.numEq k) ↦ polyHalfDegree (P.eqCon k j)))

/-- Every `κ ≥ P.minOrder` satisfies `P.IsValidOrder κ`. -/
theorem ChainSparsePOP.isValidOrder_of_minOrder_le {d N : ℕ} (P : ChainSparsePOP d N)
    {κ : ℕ} (hκ : P.minOrder ≤ κ) : P.IsValidOrder κ := by
  have h1 : (Finset.univ.sup fun k : Fin N ↦ polyHalfDegree (P.obj k)) ≤ κ :=
    le_trans (le_max_left _ _) hκ
  have h23 : max (Finset.univ.sup fun k : Fin N ↦
        Finset.univ.sup fun i : Fin (P.numIneq k) ↦ polyHalfDegree (P.ineq k i))
      (Finset.univ.sup fun k : Fin N ↦
        Finset.univ.sup fun j : Fin (P.numEq k) ↦ polyHalfDegree (P.eqCon k j)) ≤ κ :=
    le_trans (le_max_right _ _) hκ
  have h2 : (Finset.univ.sup fun k : Fin N ↦
        Finset.univ.sup fun i : Fin (P.numIneq k) ↦ polyHalfDegree (P.ineq k i)) ≤ κ :=
    le_trans (le_max_left _ _) h23
  have h3 : (Finset.univ.sup fun k : Fin N ↦
        Finset.univ.sup fun j : Fin (P.numEq k) ↦ polyHalfDegree (P.eqCon k j)) ≤ κ :=
    le_trans (le_max_right _ _) h23
  refine ⟨fun k ↦ ?_, fun k i ↦ ?_, fun k j ↦ ?_⟩
  · exact (polyHalfDegree_le_iff).1 (le_trans (Finset.le_sup (f := fun k ↦ polyHalfDegree (P.obj k))
      (Finset.mem_univ k)) h1)
  · have hk2 : (Finset.univ.sup fun i : Fin (P.numIneq k) ↦ polyHalfDegree (P.ineq k i)) ≤ κ :=
      le_trans (Finset.le_sup (f := fun k : Fin N ↦
        Finset.univ.sup fun i : Fin (P.numIneq k) ↦ polyHalfDegree (P.ineq k i))
        (Finset.mem_univ k)) h2
    exact le_trans (Finset.le_sup (f := fun i ↦ polyHalfDegree (P.ineq k i)) (Finset.mem_univ i))
      hk2
  · have hk3 : (Finset.univ.sup fun j : Fin (P.numEq k) ↦ polyHalfDegree (P.eqCon k j)) ≤ κ :=
      le_trans (Finset.le_sup (f := fun k : Fin N ↦
        Finset.univ.sup fun j : Fin (P.numEq k) ↦ polyHalfDegree (P.eqCon k j))
        (Finset.mem_univ k)) h3
    exact (polyHalfDegree_le_iff).1 (le_trans
      (Finset.le_sup (f := fun j ↦ polyHalfDegree (P.eqCon k j)) (Finset.mem_univ j)) hk3)

/-- The `k`-th clique moment matrix `M_k = ℓ_φ([z(I_k)]_κ [z(I_k)]_κᵀ)`
(`eq:strom:popsdp:sparse-momentrelax-moment`). -/
noncomputable def ChainSparsePOP.cliqueMomentMatrix {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N) :
    Matrix (BoundedDegreeIndex (P.cliques k) κ) (BoundedDegreeIndex (P.cliques k) κ) ℝ :=
  momentMatrix κ (cliqueRiesz (P.cliques k) φ)

/-- Definitional unfolding of `ChainSparsePOP.cliqueMomentMatrix`. -/
theorem ChainSparsePOP.cliqueMomentMatrix_def {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N) :
    P.cliqueMomentMatrix κ φ k = momentMatrix κ (cliqueRiesz (P.cliques k) φ) := by
  rfl

/-- The `(k, i)`-th clique localizing matrix
`L_{k,i} = ℓ_φ(g_{k,i}(z(I_k)) · [z(I_k)]_{κ - d^g_{k,i}} [z(I_k)]_{κ - d^g_{k,i}}ᵀ)`
(`eq:strom:popsdp:sparse-momentrelax-inequality`). -/
noncomputable def ChainSparsePOP.cliqueLocalizingMatrix {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) :
    Matrix (BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i)))
      (BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i))) ℝ :=
  localizingMatrix (κ - polyHalfDegree (P.ineq k i)) (P.ineq k i) (cliqueRiesz (P.cliques k) φ)

/-- Definitional unfolding of `ChainSparsePOP.cliqueLocalizingMatrix`. -/
theorem ChainSparsePOP.cliqueLocalizingMatrix_def {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) :
    P.cliqueLocalizingMatrix κ φ k i =
      localizingMatrix (κ - polyHalfDegree (P.ineq k i)) (P.ineq k i)
        (cliqueRiesz (P.cliques k) φ) := by
  rfl

/-- The `(k, j)`-th clique equality localizing vector
`ℓ_φ(h_{k,j}(z(I_k)) · [z(I_k)]_{2κ - d^h_{k,j}})`
(`eq:strom:popsdp:sparse-momentrelax-equality`). -/
noncomputable def ChainSparsePOP.cliqueLocalizingVector {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N) (j : Fin (P.numEq k)) :
    BoundedDegreeIndex (P.cliques k) (2 * κ - (P.eqCon k j).totalDegree) → ℝ :=
  localizingVector κ (P.eqCon k j) (cliqueRiesz (P.cliques k) φ)

/-- Definitional unfolding of `ChainSparsePOP.cliqueLocalizingVector`. -/
theorem ChainSparsePOP.cliqueLocalizingVector_def {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N) (j : Fin (P.numEq k)) :
    P.cliqueLocalizingVector κ φ k j =
      localizingVector κ (P.eqCon k j) (cliqueRiesz (P.cliques k) φ) := by
  rfl

/-- Feasibility of a truncated moment sequence `φ` for the `κ`-th sparse moment relaxation
(Proposition 1, `eq:strom:popsdp:sparse-momentrelax`). -/
def ChainSparsePOP.IsSparseMomentFeasible {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) : Prop :=
  φ 0 = 1 ∧
    (∀ k : Fin N, (P.cliqueMomentMatrix κ φ k).PosSemidef) ∧
    (∀ (k : Fin N) (i : Fin (P.numIneq k)), (P.cliqueLocalizingMatrix κ φ k i).PosSemidef) ∧
    (∀ (k : Fin N) (j : Fin (P.numEq k)), P.cliqueLocalizingVector κ φ k j = 0)

/-- Definitional unfolding of `ChainSparsePOP.IsSparseMomentFeasible`. -/
theorem ChainSparsePOP.isSparseMomentFeasible_def {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) :
    P.IsSparseMomentFeasible κ φ =
      (φ 0 = 1 ∧
        (∀ k : Fin N, (P.cliqueMomentMatrix κ φ k).PosSemidef) ∧
        (∀ (k : Fin N) (i : Fin (P.numIneq k)), (P.cliqueLocalizingMatrix κ φ k i).PosSemidef) ∧
        (∀ (k : Fin N) (j : Fin (P.numEq k)), P.cliqueLocalizingVector κ φ k j = 0)) := by
  rfl

@[simp]
theorem ChainSparsePOP.isSparseMomentFeasible_iff {d N : ℕ} {P : ChainSparsePOP d N}
    {κ : ℕ} {φ : (Fin d →₀ ℕ) → ℝ} :
    P.IsSparseMomentFeasible κ φ ↔
      φ 0 = 1 ∧
        (∀ k : Fin N, (P.cliqueMomentMatrix κ φ k).PosSemidef) ∧
        (∀ (k : Fin N) (i : Fin (P.numIneq k)), (P.cliqueLocalizingMatrix κ φ k i).PosSemidef) ∧
        (∀ (k : Fin N) (j : Fin (P.numEq k)), P.cliqueLocalizingVector κ φ k j = 0) := by
  rfl

/-- Objective value `∑_{k=1}^N ℓ_φ(f_k(z(I_k)))` of the sparse moment relaxation
(`eq:strom:popsdp:sparse-momentrelax-objective`). -/
noncomputable def ChainSparsePOP.momentObj {d N : ℕ} (P : ChainSparsePOP d N)
    (φ : (Fin d →₀ ℕ) → ℝ) : ℝ :=
  ∑ k : Fin N, cliqueRiesz (P.cliques k) φ (P.obj k)

/-- Definitional unfolding of `ChainSparsePOP.momentObj`. -/
theorem ChainSparsePOP.momentObj_def {d N : ℕ} (P : ChainSparsePOP d N)
    (φ : (Fin d →₀ ℕ) → ℝ) :
    P.momentObj φ = ∑ k : Fin N, cliqueRiesz (P.cliques k) φ (P.obj k) := by
  rfl

/-- Set of relaxation objective values at order `κ`. -/
noncomputable def ChainSparsePOP.relaxObjSet {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) : Set ℝ :=
  P.momentObj '' {φ | P.IsSparseMomentFeasible κ φ}

/-- Definitional unfolding of `ChainSparsePOP.relaxObjSet`. -/
theorem ChainSparsePOP.relaxObjSet_def {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) :
    P.relaxObjSet κ = P.momentObj '' {φ | P.IsSparseMomentFeasible κ φ} := by
  rfl

@[simp]
theorem ChainSparsePOP.mem_relaxObjSet_iff {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ} {r : ℝ} :
    r ∈ P.relaxObjSet κ ↔
      ∃ φ : (Fin d →₀ ℕ) → ℝ, P.IsSparseMomentFeasible κ φ ∧ P.momentObj φ = r := by
  rfl

/-- Optimal value `p_κ⋆` of the `κ`-th sparse moment relaxation
(`eq:strom:popsdp:sparse-momentrelax`). -/
noncomputable def ChainSparsePOP.relaxVal {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) : ℝ :=
  sInf (P.relaxObjSet κ)

/-- Definitional unfolding of `ChainSparsePOP.relaxVal`. -/
theorem ChainSparsePOP.relaxVal_def {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) :
    P.relaxVal κ = sInf (P.relaxObjSet κ) := by
  rfl

/-- Relative suboptimality certificate `ξ = (pHat - pLower) / (1 + |pHat| + |pLower|)`
(`eq:suboptimality` and `eq:strom:sgsadmm:suboptimality-gap`). -/
noncomputable def suboptimalityGap (pHat pLower : ℝ) : ℝ :=
  (pHat - pLower) / (1 + |pHat| + |pLower|)

/-- Definitional unfolding of `suboptimalityGap`. -/
theorem suboptimalityGap_def (pHat pLower : ℝ) :
    suboptimalityGap pHat pLower = (pHat - pLower) / (1 + |pHat| + |pLower|) := by
  rfl

/-- The denominator `1 + |pHat| + |pLower|` of `suboptimalityGap` is strictly positive. -/
theorem suboptimalityGap_denom_pos (pHat pLower : ℝ) :
    0 < 1 + |pHat| + |pLower| := by
  have h1 : 0 ≤ |pHat| := abs_nonneg pHat
  have h2 : 0 ≤ |pLower| := abs_nonneg pLower
  linarith

/-- Whenever `pLower ≤ pHat`, the suboptimality certificate is nonnegative. -/
theorem suboptimalityGap_nonneg {pHat pLower : ℝ} (h : pLower ≤ pHat) :
    0 ≤ suboptimalityGap pHat pLower := by
  rw [suboptimalityGap_def]
  exact div_nonneg (sub_nonneg.2 h) (le_of_lt (suboptimalityGap_denom_pos pHat pLower))

/-! ### 3. Multi-Block Symmetric Matrix Space, Standard Multi-Block SDP, and Rank-1 Lifting -/

/-- Cartesian product `Ω` of finite-dimensional symmetric matrix spaces equipped with the
element-wise Frobenius inner product (`sections/pop-sdp-conversion.tex:217-224`). -/
abbrev BlockSymmSpace {Block : Type*} (dim : Block → Type*) :=
  PiLp 2 fun β : Block ↦ Matrix.SymmFrobenius (dim β)

/-- The multi-block positive semidefinite cone `Ω_+ ⊆ Ω` (`sections/pop-sdp-conversion.tex:217`). -/
def blockPsdCone {Block : Type*} (dim : Block → Type*)
    [∀ β, Fintype (dim β)] : ProperCone ℝ (BlockSymmSpace dim) where
  carrier := {X | ∀ β : Block, X β ∈ ProperCone.psdCone (dim β)}
  add_mem' hX hY β := (ProperCone.psdCone (dim β)).add_mem (hX β) (hY β)
  zero_mem' β := (ProperCone.psdCone (dim β)).zero_mem
  smul_mem' c _ hX β := (ProperCone.psdCone (dim β)).smul_mem' c (hX β)
  isClosed' := by
    have hEq : {X : BlockSymmSpace dim | ∀ β : Block, X β ∈ ProperCone.psdCone (dim β)} =
        ⋂ β : Block, (fun X : BlockSymmSpace dim ↦ X β) ⁻¹'
          (ProperCone.psdCone (dim β) : Set (Matrix.SymmFrobenius (dim β))) := by
      ext X; simp
    rw [hEq]
    exact isClosed_iInter fun β ↦ (ProperCone.psdCone (dim β)).isClosed.preimage
      (PiLp.continuous_apply 2 (fun β : Block ↦ Matrix.SymmFrobenius (dim β)) β)

@[simp]
theorem mem_blockPsdCone_iff {Block : Type*} {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {X : BlockSymmSpace dim} :
    X ∈ blockPsdCone dim ↔ ∀ β : Block, X β ∈ ProperCone.psdCone (dim β) := by
  rfl

/-- Blockwise spectral projection `Π_{Ω_+}` onto the multi-block PSD cone (`sgs-admm.tex:16`,
`gpu-solver.tex:46`). -/
noncomputable def blockPsdProj {Block : Type*} (dim : Block → Type*)
    [∀ β, Fintype (dim β)] (X : BlockSymmSpace dim) : BlockSymmSpace dim :=
  WithLp.toLp 2 fun β ↦ (X β).posPart

/-- Definitional unfolding of `blockPsdProj`. -/
theorem blockPsdProj_def {Block : Type*} (dim : Block → Type*)
    [∀ β, Fintype (dim β)] (X : BlockSymmSpace dim) :
    blockPsdProj dim X = WithLp.toLp 2 fun β ↦ (X β).posPart := by
  rfl

@[simp]
theorem blockPsdProj_apply {Block : Type*} (dim : Block → Type*)
    [∀ β, Fintype (dim β)] (X : BlockSymmSpace dim) (β : Block) :
    blockPsdProj dim X β = (X β).posPart := by
  rfl

/-- Standard multi-block semidefinite program (`eq:strom:popsdp:standardsdp`,
`eq:strom:sgsadmm:standardsdp-dual`):
- Primal: `min_X { ⟪C, X⟫ | 𝒜 X = b, X ∈ Ω_+ }`,
- Dual: `max_{y, S} { ⟪b, y⟫ | 𝒜^* y + S = C, S ∈ Ω_+ }`. -/
structure MultiBlockSDP {Block : Type*} [Fintype Block] (dim : Block → Type*)
    [∀ β, Fintype (dim β)] (m : Type*) [Fintype m] where
  /-- Cost tuple `C ∈ Ω`. -/
  cost : BlockSymmSpace dim
  /-- Constraint linear map `𝒜 : Ω →L[ℝ] ℝ^m`. -/
  linMap : BlockSymmSpace dim →L[ℝ] EuclideanSpace ℝ m
  /-- Right-hand side vector `b ∈ ℝ^m`. -/
  rhs : EuclideanSpace ℝ m

/-- Primal feasibility `𝒜 X = b ∧ X ∈ Ω_+` for a multi-block SDP. -/
def MultiBlockSDP.IsPrimalFeasible {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim) : Prop :=
  S.linMap X = S.rhs ∧ X ∈ blockPsdCone dim

@[simp]
theorem MultiBlockSDP.isPrimalFeasible_iff {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    {S : MultiBlockSDP dim m} {X : BlockSymmSpace dim} :
    S.IsPrimalFeasible X ↔ S.linMap X = S.rhs ∧ X ∈ blockPsdCone dim := by
  rfl

/-- Dual feasibility `𝒜^* y + Z = C ∧ Z ∈ Ω_+` for a multi-block SDP
(`eq:strom:sgsadmm:standardsdp-dual`). -/
def MultiBlockSDP.IsDualFeasible {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) (y : EuclideanSpace ℝ m) (Z : BlockSymmSpace dim) : Prop :=
  S.linMap.adjoint y + Z = S.cost ∧ Z ∈ blockPsdCone dim

@[simp]
theorem MultiBlockSDP.isDualFeasible_iff {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    {S : MultiBlockSDP dim m} {y : EuclideanSpace ℝ m} {Z : BlockSymmSpace dim} :
    S.IsDualFeasible y Z ↔ S.linMap.adjoint y + Z = S.cost ∧ Z ∈ blockPsdCone dim := by
  rfl

/-- Primal optimal value `inf { ⟪C, X⟫ | 𝒜 X = b, X ∈ Ω_+ }`. -/
noncomputable def MultiBlockSDP.primalVal {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) : ℝ :=
  sInf ((fun X ↦ ⟪S.cost, X⟫) '' {X | S.IsPrimalFeasible X})

/-- Definitional unfolding of `MultiBlockSDP.primalVal`. -/
theorem MultiBlockSDP.primalVal_def {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) :
    S.primalVal = sInf ((fun X ↦ ⟪S.cost, X⟫) '' {X | S.IsPrimalFeasible X}) := by
  rfl

/-- Block index type for the multi-block SDP associated with a chain-sparse POP `P`:
moment blocks `Sum.inl k` (`k ∈ Fin N`) and localizing blocks `Sum.inr ⟨k, i⟩`. -/
abbrev POPBlock {d N : ℕ} (P : ChainSparsePOP d N) : Type :=
  Fin N ⊕ Σ k : Fin N, Fin (P.numIneq k)

/-- Matrix index type for each block of the order-`κ` sparse moment relaxation of `P`. -/
noncomputable abbrev POPBlockDim {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) : POPBlock P → Type
  | Sum.inl k => BoundedDegreeIndex (P.cliques k) κ
  | Sum.inr ⟨k, i⟩ => BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i))

/-- `Fintype` instance for each block dimension `POPBlockDim P κ β`. -/
noncomputable instance instFintypePOPBlockDim {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (β : POPBlock P) : Fintype (POPBlockDim P κ β) :=
  match β with
  | Sum.inl k => inferInstanceAs (Fintype (BoundedDegreeIndex (P.cliques k) κ))
  | Sum.inr ⟨k, i⟩ =>
    inferInstanceAs (Fintype (BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i))))

/-- Rank-1 moment matrix `M_k(z) = [z(I_k)]_κ [z(I_k)]_κᵀ` (`eq:strom:sgsadmm:rank1-lifting`). -/
noncomputable def ChainSparsePOP.rankOneMomentMatrix {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (z : Fin d → ℝ) (k : Fin N) :
    Matrix (BoundedDegreeIndex (P.cliques k) κ) (BoundedDegreeIndex (P.cliques k) κ) ℝ :=
  Matrix.vecMulVec (monomialVec κ (globalProj (P.cliques k) z))
    (monomialVec κ (globalProj (P.cliques k) z))

/-- Definitional unfolding of `ChainSparsePOP.rankOneMomentMatrix`. -/
theorem ChainSparsePOP.rankOneMomentMatrix_def {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (z : Fin d → ℝ) (k : Fin N) :
    P.rankOneMomentMatrix κ z k =
      Matrix.vecMulVec (monomialVec κ (globalProj (P.cliques k) z))
        (monomialVec κ (globalProj (P.cliques k) z)) := by
  rfl

/-- `P.rankOneMomentMatrix κ z k` equals `P.cliqueMomentMatrix κ (diracTMS z) k`. -/
theorem ChainSparsePOP.rankOneMomentMatrix_eq_cliqueMomentMatrix {d N : ℕ}
    (P : ChainSparsePOP d N) (κ : ℕ) (z : Fin d → ℝ) (k : Fin N) :
    P.rankOneMomentMatrix κ z k = P.cliqueMomentMatrix κ (diracTMS z) k := by
  rw [rankOneMomentMatrix_def, cliqueMomentMatrix_def, cliqueRiesz_diracTMS_eq_aeval,
    momentMatrix_eval_eq_vecMulVec]

/-- Rank-1 localizing matrix
`L_{k,i}(z) = g_{k,i}(z(I_k)) · [z(I_k)]_{κ - d^g_{k,i}} [z(I_k)]_{κ - d^g_{k,i}}ᵀ`
(`eq:strom:sgsadmm:rank1-lifting`). -/
noncomputable def ChainSparsePOP.rankOneLocalizingMatrix {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (z : Fin d → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) :
    Matrix (BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i)))
      (BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i))) ℝ :=
  MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i) •
    Matrix.vecMulVec
      (monomialVec (κ - polyHalfDegree (P.ineq k i)) (globalProj (P.cliques k) z))
      (monomialVec (κ - polyHalfDegree (P.ineq k i)) (globalProj (P.cliques k) z))

/-- Definitional unfolding of `ChainSparsePOP.rankOneLocalizingMatrix`. -/
theorem ChainSparsePOP.rankOneLocalizingMatrix_def {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (z : Fin d → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) :
    P.rankOneLocalizingMatrix κ z k i =
      MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i) •
        Matrix.vecMulVec
          (monomialVec (κ - polyHalfDegree (P.ineq k i)) (globalProj (P.cliques k) z))
          (monomialVec (κ - polyHalfDegree (P.ineq k i)) (globalProj (P.cliques k) z)) := by
  rfl

/-- `P.rankOneLocalizingMatrix κ z k i` equals `P.cliqueLocalizingMatrix κ (diracTMS z) k i`. -/
theorem ChainSparsePOP.rankOneLocalizingMatrix_eq_cliqueLocalizingMatrix {d N : ℕ}
    (P : ChainSparsePOP d N) (κ : ℕ) (z : Fin d → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) :
    P.rankOneLocalizingMatrix κ z k i = P.cliqueLocalizingMatrix κ (diracTMS z) k i := by
  rw [rankOneLocalizingMatrix_def, cliqueLocalizingMatrix_def, cliqueRiesz_diracTMS_eq_aeval,
    localizingMatrix_eval_eq_smul_vecMulVec]

/-- Aggregation `X(φ)` of all clique moment and localizing matrices into `BlockSymmSpace`
(`eq:def-X`). -/
noncomputable def ChainSparsePOP.tmsToBlock {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) : BlockSymmSpace (POPBlockDim P κ) :=
  WithLp.toLp 2 fun β : POPBlock P ↦
    match β with
    | Sum.inl k => Matrix.SymmFrobenius.ofIsSymm (P.cliqueMomentMatrix κ φ k)
        (momentMatrix_isSymm _ _)
    | Sum.inr ⟨k, i⟩ => Matrix.SymmFrobenius.ofIsSymm (P.cliqueLocalizingMatrix κ φ k i)
        (localizingMatrix_isSymm _ _ _)

@[simp]
theorem ChainSparsePOP.tmsToBlock_inl_toMatrix {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N) :
    (P.tmsToBlock κ φ (Sum.inl k)).toMatrix = P.cliqueMomentMatrix κ φ k := by
  rfl

@[simp]
theorem ChainSparsePOP.tmsToBlock_inr_toMatrix {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) :
    (P.tmsToBlock κ φ (Sum.inr ⟨k, i⟩)).toMatrix = P.cliqueLocalizingMatrix κ φ k i := by
  rfl

/-- Rank-1 lifting `X(z) ∈ Ω` aggregating `{M_k(z)}` and `{L_{k,i}(z)}`
(`eq:strom:sgsadmm:rank1-lifting`, `sgs-admm.tex:46`). -/
noncomputable def ChainSparsePOP.rankOneLift {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (z : Fin d → ℝ) : BlockSymmSpace (POPBlockDim P κ) :=
  P.tmsToBlock κ (diracTMS z)

/-- Definitional unfolding of `ChainSparsePOP.rankOneLift`. -/
theorem ChainSparsePOP.rankOneLift_def {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (z : Fin d → ℝ) :
    P.rankOneLift κ z = P.tmsToBlock κ (diracTMS z) := by
  rfl

@[simp]
theorem ChainSparsePOP.rankOneLift_inl_toMatrix {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (z : Fin d → ℝ) (k : Fin N) :
    (P.rankOneLift κ z (Sum.inl k)).toMatrix = P.rankOneMomentMatrix κ z k := by
  rw [rankOneLift_def, tmsToBlock_inl_toMatrix, rankOneMomentMatrix_eq_cliqueMomentMatrix]

@[simp]
theorem ChainSparsePOP.rankOneLift_inr_toMatrix {d N : ℕ} (P : ChainSparsePOP d N)
    (κ : ℕ) (z : Fin d → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) :
    (P.rankOneLift κ z (Sum.inr ⟨k, i⟩)).toMatrix = P.rankOneLocalizingMatrix κ z k i := by
  rw [rankOneLift_def, tmsToBlock_inr_toMatrix, rankOneLocalizingMatrix_eq_cliqueLocalizingMatrix]

end Papers.arxiv_2406_05846
