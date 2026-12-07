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

public import Papers.arxiv_2406_05846.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-!
# Multi-Block PSD Cone Geometry, SDP Duality, and POP-to-Multi-Block-SDP Conversion

This module establishes the conic geometry, duality theory, and exact conversion from the sparse
moment relaxation to a standard multi-block semidefinite program for Shucheng Kang, Xiaoyang Xu,
Jay Sarva, Ling Liang, and Heng Yang, *Fast and Certifiable Trajectory Optimization*
(`arXiv:2406.05846`):

1. **Multi-Block PSD Cone Geometry & Projection** (`sections/pop-sdp-conversion.tex:217`,
   `sections/gpu-solver.tex:43-53`): elementwise Frobenius inner product, self-duality of
   `blockPsdCone`, and proof that blockwise spectral projection `blockPsdProj` equals the exact
   Euclidean projection `(blockPsdCone dim).proj`.
2. **Multi-Block SDP Duality** (`eq:strom:popsdp:standardsdp`,
   `eq:strom:sgsadmm:standardsdp-dual`): duality gap identity, weak duality, and zero-gap primal
   and dual optimality.
3. **POP-to-Multi-Block-SDP Conversion** (`sections/pop-sdp-conversion.tex:201-325`): explicit
   multi-block SDP `popToMultiBlockSDP` decomposing linear constraints into normalization, moment
   consistency, inequality localizing consistency, equality constraints, and clique consensus,
   together with exact equivalence of feasible sets, objective values, and feasibility of the
   rank-1 lifting `rankOneLift`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_05846

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix BigOperators RealInnerProductSpace

/-! ### 1. Multi-Block PSD Cone Geometry and Projection -/

section BlockPsdConePointwise

variable {Block : Type*} {dim : Block → Type*} [∀ β, Fintype (dim β)]

/-- Blockwise spectral projection maps every point into the multi-block PSD cone `Ω_+`. -/
theorem blockPsdProj_mem (X : BlockSymmSpace dim) :
    blockPsdProj dim X ∈ blockPsdCone dim := by
  rw [mem_blockPsdCone_iff]
  intro β
  rw [blockPsdProj_apply]
  exact (X β).posPart_mem_psdCone

/-- The residual `Π_{Ω_+}(X) - X` lies in `Ω_+` (used in Algorithm 1 Step 2). -/
theorem blockPsdProj_sub_mem (X : BlockSymmSpace dim) :
    blockPsdProj dim X - X ∈ blockPsdCone dim := by
  rw [mem_blockPsdCone_iff]
  intro β
  have hsub : (blockPsdProj dim X - X) β = -(X β).negPart := by
    rw [PiLp.sub_apply, blockPsdProj_apply]
    calc (X β).posPart - X β
        = (X β).posPart - ((X β).posPart + (X β).negPart) := by rw [(X β).posPart_add_negPart]
      _ = -(X β).negPart := by abel
  rw [hsub]
  exact (X β).neg_negPart_mem_psdCone

/-- A point is fixed by `blockPsdProj` if and only if it belongs to `Ω_+`. -/
theorem blockPsdProj_eq_self_iff (X : BlockSymmSpace dim) :
    blockPsdProj dim X = X ↔ X ∈ blockPsdCone dim := by
  rw [mem_blockPsdCone_iff]
  constructor
  · intro h β
    have hβ : (X β).posPart = X β := by
      rw [← blockPsdProj_apply dim X β, h]
    rw [← ProperCone.psdCone_proj_eq_posPart, ProperCone.proj_eq_self_iff] at hβ
    exact hβ
  · intro h
    apply WithLp.ofLp_injective 2
    funext β
    change blockPsdProj dim X β = X β
    rw [blockPsdProj_apply, ← ProperCone.psdCone_proj_eq_posPart, ProperCone.proj_of_mem (h β)]

end BlockPsdConePointwise

section BlockPsdConeGeometry

variable {Block : Type*} [Fintype Block] {dim : Block → Type*} [∀ β, Fintype (dim β)]

/-- The inner product on `BlockSymmSpace dim` is the sum of blockwise Frobenius inner products
(`sections/pop-sdp-conversion.tex:224`). -/
theorem inner_blockSymmSpace_eq_sum (X Y : BlockSymmSpace dim) :
    ⟪X, Y⟫ = ∑ β : Block, ⟪X β, Y β⟫ := by
  rw [PiLp.inner_apply]

/-- The inner product on `BlockSymmSpace dim` equals the sum of blockwise matrix product traces. -/
theorem inner_blockSymmSpace_eq_sum_trace (X Y : BlockSymmSpace dim) :
    ⟪X, Y⟫ = ∑ β : Block, ((X β).toMatrix * (Y β).toMatrix).trace := by
  rw [inner_blockSymmSpace_eq_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact Matrix.SymmFrobenius.inner_eq_trace_mul (X β) (Y β)

/-- The inner product of two elements in the multi-block PSD cone `Ω_+` is nonnegative. -/
theorem inner_nonneg_of_mem_blockPsdCone {X S : BlockSymmSpace dim}
    (hX : X ∈ blockPsdCone dim) (hS : S ∈ blockPsdCone dim) :
    0 ≤ ⟪X, S⟫ := by
  rw [mem_blockPsdCone_iff] at hX hS
  rw [inner_blockSymmSpace_eq_sum]
  exact Finset.sum_nonneg fun β _ ↦
    ProperCone.inner_nonneg_of_mem_psdCone (hX β) (hS β)

/-- Complementary slackness in `Ω_+`: `⟪X, S⟫ = 0` if and only if `X_β S_β = 0` for every block. -/
theorem inner_eq_zero_iff_mul_eq_zero_of_mem_blockPsdCone {X S : BlockSymmSpace dim}
    (hX : X ∈ blockPsdCone dim) (hS : S ∈ blockPsdCone dim) :
    ⟪X, S⟫ = 0 ↔ ∀ β : Block, (X β).toMatrix * (S β).toMatrix = 0 := by
  rw [mem_blockPsdCone_iff] at hX hS
  rw [inner_blockSymmSpace_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun β _ ↦
      ProperCone.inner_nonneg_of_mem_psdCone (hX β) (hS β))]
  constructor
  · intro h β
    exact (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone (hX β) (hS β)).1
      (h β (Finset.mem_univ β))
  · intro h β _
    exact (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone (hX β) (hS β)).2 (h β)

/-- The multi-block PSD cone `Ω_+` is self-dual with respect to the blockwise Frobenius inner
product. -/
theorem isSelfDual_blockPsdCone : (blockPsdCone dim).IsSelfDual := by
  classical
  rw [ProperCone.isSelfDual_iff]
  ext X
  rw [ProperCone.mem_innerDual, mem_blockPsdCone_iff]
  constructor
  · intro hX β
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro B hB
    let Y : BlockSymmSpace dim := WithLp.toLp 2 fun β' ↦ if h : β' = β then h ▸ B else 0
    have hY : Y ∈ blockPsdCone dim := by
      rw [mem_blockPsdCone_iff]
      intro β'
      change (if h : β' = β then h ▸ B else 0) ∈ ProperCone.psdCone (dim β')
      split_ifs with h
      · subst h; exact hB
      · exact (ProperCone.psdCone (dim β')).zero_mem
    have hinner : ⟪Y, X⟫ = ⟪X β, B⟫ := by
      rw [inner_blockSymmSpace_eq_sum]
      have hsum : ∑ β' : Block, ⟪Y β', X β'⟫ = ⟪Y β, X β⟫ := by
        refine Finset.sum_eq_single β (fun β' _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ β) h)
        have hzero : Y β' = 0 := by
          change (if h : β' = β then h ▸ B else 0) = 0
          simp [hne]
        rw [hzero, inner_zero_left]
      rw [hsum]
      have hYβ : Y β = B := by
        change (if h : β = β then h ▸ B else 0) = B
        simp
      rw [hYβ, real_inner_comm]
    rw [← hinner]
    exact hX hY
  · intro hX Y hY
    exact inner_nonneg_of_mem_blockPsdCone hY (mem_blockPsdCone_iff.2 hX)

/-- Orthogonality `⟪Π_{Ω_+}(X), Π_{Ω_+}(X) - X⟫ = 0` of the blockwise PSD projection. -/
theorem inner_blockPsdProj_sub (X : BlockSymmSpace dim) :
    ⟪blockPsdProj dim X, blockPsdProj dim X - X⟫ = 0 := by
  rw [inner_blockSymmSpace_eq_sum]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hsub : (blockPsdProj dim X - X) β = -(X β).negPart := by
    rw [PiLp.sub_apply, blockPsdProj_apply]
    calc (X β).posPart - X β
        = (X β).posPart - ((X β).posPart + (X β).negPart) := by rw [(X β).posPart_add_negPart]
      _ = -(X β).negPart := by abel
  rw [blockPsdProj_apply, hsub, inner_neg_right, Matrix.SymmFrobenius.inner_posPart_negPart,
    neg_zero]

/-- Blockwise parallel spectral projection `blockPsdProj` coincides with the exact Euclidean
projection `(blockPsdCone dim).proj` onto `Ω_+` (`sections/gpu-solver.tex:43-53`). -/
theorem blockPsdProj_eq_properCone_proj (X : BlockSymmSpace dim) :
    blockPsdProj dim X = (blockPsdCone dim).proj X := by
  rw [ProperCone.eq_proj_iff]
  refine ⟨blockPsdProj_mem X, ?_, ?_⟩
  · have hneg : X - blockPsdProj dim X = -(blockPsdProj dim X - X) := by abel
    rw [hneg, inner_neg_left, real_inner_comm, inner_blockPsdProj_sub, neg_zero]
  · rw [ProperCone.mem_polar_iff_neg_mem_innerDual, isSelfDual_blockPsdCone.innerDual_eq]
    have hneg : -(X - blockPsdProj dim X) = blockPsdProj dim X - X := by abel
    rw [hneg]
    exact blockPsdProj_sub_mem X

end BlockPsdConeGeometry

/-! ### 2. Multi-Block SDP Duality -/

section MultiBlockSDPDuality

variable {Block : Type*} [Fintype Block] {dim : Block → Type*} [∀ β, Fintype (dim β)]
  {m : Type*} [Fintype m]

/-- Fundamental duality gap identity `⟪C, X⟫ - ⟪b, y⟫ = ⟪X, Z⟫` for primal-dual affine-feasible
points (`eq:strom:popsdp:standardsdp`, `eq:strom:sgsadmm:standardsdp-dual`). -/
theorem MultiBlockSDP.duality_gap_eq_inner {S : MultiBlockSDP dim m}
    {X Z : BlockSymmSpace dim} {y : EuclideanSpace ℝ m}
    (hP : S.linMap X = S.rhs) (hD : S.linMap.adjoint y + Z = S.cost) :
    ⟪S.cost, X⟫ - ⟪S.rhs, y⟫ = ⟪X, Z⟫ := by
  have h1 : ⟪S.cost, X⟫ = ⟪S.linMap.adjoint y, X⟫ + ⟪Z, X⟫ := by
    rw [← hD, inner_add_left]
  have h2 : ⟪S.linMap.adjoint y, X⟫ = ⟪S.rhs, y⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hP, real_inner_comm]
  rw [h1, h2, real_inner_comm Z X]
  ring

/-- Weak duality for standard multi-block SDPs: `⟪b, y⟫ ≤ ⟪C, X⟫` for all primal-feasible `X` and
dual-feasible `(y, Z)`. -/
theorem MultiBlockSDP.weak_duality {S : MultiBlockSDP dim m}
    {X Z : BlockSymmSpace dim} {y : EuclideanSpace ℝ m}
    (hP : S.IsPrimalFeasible X) (hD : S.IsDualFeasible y Z) :
    ⟪S.rhs, y⟫ ≤ ⟪S.cost, X⟫ := by
  rw [MultiBlockSDP.isPrimalFeasible_iff] at hP
  rw [MultiBlockSDP.isDualFeasible_iff] at hD
  have hgap := S.duality_gap_eq_inner hP.1 hD.1
  have hnn := inner_nonneg_of_mem_blockPsdCone hP.2 hD.2
  linarith

/-- Any primal-dual feasible triple `(X, y, Z)` with zero complementarity gap `⟪X, Z⟫ = 0` is
globally optimal for both the primal and dual multi-block SDPs. -/
theorem MultiBlockSDP.isOptimal_of_zero_gap {S : MultiBlockSDP dim m}
    {X Z : BlockSymmSpace dim} {y : EuclideanSpace ℝ m}
    (hP : S.IsPrimalFeasible X) (hD : S.IsDualFeasible y Z) (hgap : ⟪X, Z⟫ = 0) :
    (∀ X', S.IsPrimalFeasible X' → ⟪S.cost, X⟫ ≤ ⟪S.cost, X'⟫) ∧
      (∀ y' Z', S.IsDualFeasible y' Z' → ⟪S.rhs, y'⟫ ≤ ⟪S.rhs, y⟫) := by
  have hP' := MultiBlockSDP.isPrimalFeasible_iff.1 hP
  have hD' := MultiBlockSDP.isDualFeasible_iff.1 hD
  have heq : ⟪S.cost, X⟫ = ⟪S.rhs, y⟫ := by
    have h := S.duality_gap_eq_inner hP'.1 hD'.1
    linarith
  refine ⟨fun X' hX' ↦ ?_, fun y' Z' hD'' ↦ ?_⟩
  · rw [heq]; exact S.weak_duality hX' hD
  · rw [← heq]; exact S.weak_duality hP hD''

end MultiBlockSDPDuality

/-! ### 3. POP-to-Multi-Block-SDP Conversion -/

section POPToMultiBlockSDP

/-! #### 3.1 Monomial splitting and single-entry symmetric basis matrices -/

private lemma exists_add_eq_of_degree_le {σ : Type*} :
    ∀ n : ℕ, ∀ (δ : σ →₀ ℕ) (a b : ℕ), δ.degree = n → n ≤ a + b →
      ∃ α β : σ →₀ ℕ, α.degree ≤ a ∧ β.degree ≤ b ∧ α + β = δ
  | 0, δ, a, b, hdeg, _ => by
      have hδ : δ = 0 := by
        ext i
        by_contra hi
        have hpos : 0 < δ i := Nat.pos_of_ne_zero hi
        have hmem : i ∈ δ.support := Finsupp.mem_support_iff.2 hi
        have hle : δ i ≤ δ.degree :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      exact ⟨0, 0, by simp, by simp, by simp [hδ]⟩
  | n + 1, δ, a, b, hdeg, hle => by
      classical
      have hne : δ ≠ 0 := by
        intro h0
        simp [h0] at hdeg
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
      have hpos : 0 < δ i := Nat.pos_of_ne_zero hi
      let e : σ →₀ ℕ := Finsupp.single i 1
      let δ' : σ →₀ ℕ := δ - e
      have hadd : δ' + e = δ := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [δ', e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [δ', e, hj]
      have hdeg_e : e.degree = 1 := by
        simp [e, Finsupp.degree_apply]
      have hdeg' : δ'.degree = n := by
        have hsum : (δ' + e).degree = δ'.degree + e.degree := map_add Finsupp.degree δ' e
        rw [hadd, hdeg, hdeg_e] at hsum
        omega
      by_cases ha : 0 < a
      · obtain ⟨α, β, hα, hβ, hαβ⟩ :=
          exists_add_eq_of_degree_le n δ' (a - 1) b hdeg' (by omega)
        refine ⟨α + e, β, ?_, hβ, ?_⟩
        · rw [map_add Finsupp.degree, hdeg_e]; omega
        · calc
            α + e + β = (α + β) + e := by abel
            _ = δ' + e := by rw [hαβ]
            _ = δ := hadd
      · obtain ⟨α, β, hα, hβ, hαβ⟩ :=
          exists_add_eq_of_degree_le n δ' a (b - 1) hdeg' (by omega)
        refine ⟨α, β + e, hα, ?_, ?_⟩
        · rw [map_add Finsupp.degree, hdeg_e]; omega
        · calc
            α + (β + e) = (α + β) + e := by abel
            _ = δ' + e := by rw [hαβ]
            _ = δ := hadd

/-- Deterministic splitting of a multi-index `δ` of degree `≤ 2 * κ` into a pair of multi-indices
`(α, β)` of degree `≤ κ` with `α + β = δ` (returning `(0, 0)` when `δ.degree > 2 * κ`). -/
noncomputable def splitMonomial {σ : Type*} (κ : ℕ) (δ : σ →₀ ℕ) :
    BoundedDegreeIndex σ κ × BoundedDegreeIndex σ κ := by
  classical
  exact if h : δ.degree ≤ 2 * κ then
    let hEx := exists_add_eq_of_degree_le δ.degree δ κ κ rfl (by omega)
    (⟨hEx.choose, hEx.choose_spec.choose_spec.1⟩,
      ⟨hEx.choose_spec.choose, hEx.choose_spec.choose_spec.2.1⟩)
  else
    (⟨0, by simp⟩, ⟨0, by simp⟩)

/-- Whenever `δ.degree ≤ 2 * κ`, the two halves of `splitMonomial κ δ` sum to `δ`. -/
theorem splitMonomial_add {σ : Type*} (κ : ℕ) {δ : σ →₀ ℕ} (hδ : δ.degree ≤ 2 * κ) :
    (splitMonomial κ δ).1.1 + (splitMonomial κ δ).2.1 = δ := by
  classical
  unfold splitMonomial
  simp only [hδ, ↓reduceDIte]
  exact (exists_add_eq_of_degree_le δ.degree δ κ κ rfl (by omega)).choose_spec.choose_spec.2.2

/-- Symmetric basis matrix extracting entry `(i, j)` of any `X : Matrix.SymmFrobenius n` via
`⟪entrySymm i j, X⟫ = X.toMatrix i j`. -/
noncomputable def entrySymm {n : Type*} [DecidableEq n] (i j : n) : Matrix.SymmFrobenius n :=
  if i = j then Matrix.SymmFrobenius.symmSingle i i
  else (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle i j

private lemma inner_entrySymm {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (X : Matrix.SymmFrobenius n) :
    ⟪entrySymm i j, X⟫ = X.toMatrix i j := by
  unfold entrySymm
  split_ifs with hij
  · subst hij
    exact Matrix.SymmFrobenius.inner_symmSingle_self_left i X
  · rw [inner_smul_left, Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hij X]
    simp

/-- Block-localized entry-extractor matrix in `BlockSymmSpace dim`. -/
noncomputable def blockEntry {Block : Type*} [DecidableEq Block] (dim : Block → Type*)
    [∀ β, DecidableEq (dim β)] (β₀ : Block) (i j : dim β₀) : BlockSymmSpace dim :=
  WithLp.toLp 2 fun β ↦ if h : β = β₀ then h ▸ entrySymm i j else 0

private lemma inner_blockEntry {Block : Type*} [Fintype Block] [DecidableEq Block]
    (dim : Block → Type*) [∀ β, Fintype (dim β)] [∀ β, DecidableEq (dim β)]
    (β₀ : Block) (i j : dim β₀) (X : BlockSymmSpace dim) :
    ⟪blockEntry dim β₀ i j, X⟫ = (X β₀).toMatrix i j := by
  rw [inner_blockSymmSpace_eq_sum]
  have hsum : ∑ β : Block, ⟪blockEntry dim β₀ i j β, X β⟫ =
      ⟪blockEntry dim β₀ i j β₀, X β₀⟫ := by
    refine Finset.sum_eq_single β₀ (fun β _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ β₀) h)
    have hzero : blockEntry dim β₀ i j β = 0 := by
      change (if h : β = β₀ then h ▸ entrySymm i j else 0) = 0
      simp [hne]
    rw [hzero, inner_zero_left]
  rw [hsum]
  have hval : blockEntry dim β₀ i j β₀ = entrySymm i j := by
    change (if h : β₀ = β₀ then h ▸ entrySymm i j else 0) = entrySymm i j
    simp
  rw [hval, inner_entrySymm]

/-! #### 3.2 Constraint index type and explicit multi-block SDP -/

/-- Constraint index type for the multi-block SDP conversion of a chain-sparse POP
(`sections/pop-sdp-conversion.tex:254-325`):
- `norm`: normalization `M_0(0, 0) = 1`,
- `mom`: moment consistency `M_k(α, β) - M_k(α', β') = 0` when `α + β = α' + β'`,
- `ineq`: localizing consistency `L_{k,i}(α, β) - ∑_γ coeff(g_{k,i}, γ) M_k(split(γ + α + β)) = 0`,
- `eq`: equality constraints `∑_γ coeff(h_{k,j}, γ) M_k(split(γ + α)) = 0`,
- `sen`: consensus constraints `M_k(α, β) - M_{k'}(α', β') = 0` across overlapping cliques. -/
inductive POPConstraintIdx {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) : Type
  | norm : POPConstraintIdx P κ
  | mom (k : Fin N)
      (α β α' β' : BoundedDegreeIndex (P.cliques k) κ)
      (h : α.1 + β.1 = α'.1 + β'.1) : POPConstraintIdx P κ
  | ineq (k : Fin N) (i : Fin (P.numIneq k))
      (α β : BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i))) :
      POPConstraintIdx P κ
  | eq (k : Fin N) (j : Fin (P.numEq k))
      (α : BoundedDegreeIndex (P.cliques k) (2 * κ - (P.eqCon k j).totalDegree)) :
      POPConstraintIdx P κ
  | sen (k k' : Fin N)
      (α β : BoundedDegreeIndex (P.cliques k) κ)
      (α' β' : BoundedDegreeIndex (P.cliques k') κ)
      (h : (α.1 + β.1).mapDomain Subtype.val = (α'.1 + β'.1).mapDomain Subtype.val) :
      POPConstraintIdx P κ

/-- `Fintype` instance on `POPConstraintIdx P κ`. -/
noncomputable instance instFintypePOPConstraintIdx {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) :
    Fintype (POPConstraintIdx P κ) := by
  have hfin : Finite (POPConstraintIdx P κ) := by
    let enc : POPConstraintIdx P κ →
        Unit ⊕
        (Σ k : Fin N, BoundedDegreeIndex (P.cliques k) κ × BoundedDegreeIndex (P.cliques k) κ ×
          BoundedDegreeIndex (P.cliques k) κ × BoundedDegreeIndex (P.cliques k) κ) ⊕
        (Σ (k : Fin N) (i : Fin (P.numIneq k)),
          BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i)) ×
            BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i))) ⊕
        (Σ (k : Fin N) (j : Fin (P.numEq k)),
          BoundedDegreeIndex (P.cliques k) (2 * κ - (P.eqCon k j).totalDegree)) ⊕
        (Σ (k : Fin N) (k' : Fin N),
          BoundedDegreeIndex (P.cliques k) κ × BoundedDegreeIndex (P.cliques k) κ ×
            BoundedDegreeIndex (P.cliques k') κ × BoundedDegreeIndex (P.cliques k') κ)
      | .norm => Sum.inl ()
      | .mom k α β α' β' _ => Sum.inr (Sum.inl ⟨k, α, β, α', β'⟩)
      | .ineq k i α β => Sum.inr (Sum.inr (Sum.inl ⟨k, i, α, β⟩))
      | .eq k j α => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, j, α⟩)))
      | .sen k k' α β α' β' _ => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, k', α, β, α', β'⟩)))
    refine Finite.of_injective enc ?_
    intro c₁ c₂ h
    cases c₁ <;> cases c₂ <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rfl
    · simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, hrest⟩
      simp only [heq_eq_eq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, hrest⟩
      simp only [heq_eq_eq, Sigma.mk.inj_iff] at hrest
      rcases hrest with ⟨rfl, hrest2⟩
      simp only [heq_eq_eq, Prod.mk.injEq] at hrest2
      rcases hrest2 with ⟨rfl, rfl⟩
      rfl
    · simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, hrest⟩
      simp only [heq_eq_eq, Sigma.mk.inj_iff] at hrest
      rcases hrest with ⟨rfl, hrest2⟩
      simp only [heq_eq_eq] at hrest2
      subst hrest2
      rfl
    · simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, hrest⟩
      simp only [heq_eq_eq, Sigma.mk.inj_iff] at hrest
      rcases hrest with ⟨rfl, hrest2⟩
      simp only [heq_eq_eq, Prod.mk.injEq] at hrest2
      rcases hrest2 with ⟨rfl, rfl, rfl, rfl⟩
      rfl
  exact @Fintype.ofFinite _ hfin

/-- Cost tuple `C ∈ Ω` representing `∑_k ℓ_φ(f_k)` in the multi-block SDP
(`sections/pop-sdp-conversion.tex:230-252`). -/
noncomputable def popCostMatrix {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) :
    BlockSymmSpace (POPBlockDim P κ) := by
  classical
  exact ∑ k : Fin N, ∑ γ ∈ (P.obj k).support,
    ((P.obj k).coeff γ) •
      blockEntry (POPBlockDim P κ) (Sum.inl k) (splitMonomial κ γ).1 (splitMonomial κ γ).2

/-- Constraint matrix `A_c ∈ Ω` for constraint index `c : POPConstraintIdx P κ`
(`sections/pop-sdp-conversion.tex:254-325`). -/
noncomputable def popConstraintMatrix {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N) (κ : ℕ) :
    POPConstraintIdx P κ → BlockSymmSpace (POPBlockDim P κ) := by
  classical
  intro c
  match c with
  | .norm =>
    exact blockEntry (POPBlockDim P κ) (Sum.inl ⟨0, hN⟩) ⟨0, by simp⟩ ⟨0, by simp⟩
  | .mom k α β α' β' _ =>
    exact blockEntry (POPBlockDim P κ) (Sum.inl k) α β -
      blockEntry (POPBlockDim P κ) (Sum.inl k) α' β'
  | .ineq k i α β =>
    exact blockEntry (POPBlockDim P κ) (Sum.inr ⟨k, i⟩) α β -
      ∑ γ ∈ (P.ineq k i).support, ((P.ineq k i).coeff γ) •
        blockEntry (POPBlockDim P κ) (Sum.inl k)
          (splitMonomial κ (γ + α.1 + β.1)).1 (splitMonomial κ (γ + α.1 + β.1)).2
  | .eq k j α =>
    exact ∑ γ ∈ (P.eqCon k j).support, ((P.eqCon k j).coeff γ) •
      blockEntry (POPBlockDim P κ) (Sum.inl k)
        (splitMonomial κ (γ + α.1)).1 (splitMonomial κ (γ + α.1)).2
  | .sen k k' α β α' β' _ =>
    exact blockEntry (POPBlockDim P κ) (Sum.inl k) α β -
      blockEntry (POPBlockDim P κ) (Sum.inl k') α' β'

/-- Right-hand side vector `b ∈ ℝ^m` (`1` on `.norm`, `0` on all other constraints). -/
noncomputable def popRhsVec {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) :
    EuclideanSpace ℝ (POPConstraintIdx P κ) :=
  WithLp.toLp 2 fun c ↦ match c with
    | .norm => 1
    | _ => 0

/-- Linear constraint operator `𝒜(X) = (⟪A_c, X⟫)_c` for the POP-to-SDP conversion. -/
noncomputable def popConstraintMap {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N) (κ : ℕ) :
    BlockSymmSpace (POPBlockDim P κ) →L[ℝ] EuclideanSpace ℝ (POPConstraintIdx P κ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun c ↦ ⟪popConstraintMatrix P hN κ c, X⟫
      map_add' := fun X Y ↦ by
        ext c
        simp [inner_add_right]
      map_smul' := fun r X ↦ by
        ext c
        simp [inner_smul_right] }

/-- Explicit conversion of the order-`κ` sparse moment relaxation of a chain-sparse POP `P` into a
standard multi-block SDP (`sections/pop-sdp-conversion.tex:201-325`,
`eq:strom:popsdp:standardsdp`). -/
noncomputable def popToMultiBlockSDP {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (_hκ : P.IsValidOrder κ) :
    MultiBlockSDP (POPBlockDim P κ) (POPConstraintIdx P κ) where
  cost := popCostMatrix P κ
  linMap := popConstraintMap P hN κ
  rhs := popRhsVec P κ

private lemma popToMultiBlockSDP_cost_inner {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) (X : BlockSymmSpace (POPBlockDim P κ)) :
    ⟪(popToMultiBlockSDP P hN κ hκ).cost, X⟫ =
      ∑ k : Fin N, ∑ γ ∈ (P.obj k).support,
        (P.obj k).coeff γ *
          (X (Sum.inl k)).toMatrix (splitMonomial κ γ).1 (splitMonomial κ γ).2 := by
  classical
  change ⟪popCostMatrix P κ, X⟫ = _
  unfold popCostMatrix
  simp only [sum_inner, inner_smul_left, RCLike.conj_to_real, inner_blockEntry]

private lemma popToMultiBlockSDP_linMap_apply {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) (X : BlockSymmSpace (POPBlockDim P κ))
    (c : POPConstraintIdx P κ) :
    ((popToMultiBlockSDP P hN κ hκ).linMap X).ofLp c =
      ⟪popConstraintMatrix P hN κ c, X⟫ :=
  rfl

private lemma cliqueRiesz_monomial {d : ℕ} (I : Finset (Fin d)) (φ : (Fin d →₀ ℕ) → ℝ)
    (γ : I →₀ ℕ) :
    cliqueRiesz I φ (MvPolynomial.monomial γ 1) = φ (γ.mapDomain Subtype.val) := by
  rw [cliqueRiesz_apply, MvPolynomial.rename_monomial, MvPolynomial.rieszFunctional_monomial,
    one_mul]

private lemma cliqueRiesz_poly_eq_sum {d : ℕ} (I : Finset (Fin d)) (φ : (Fin d →₀ ℕ) → ℝ)
    (p : MvPolynomial I ℝ) :
    cliqueRiesz I φ p =
      ∑ γ ∈ p.support, p.coeff γ * cliqueRiesz I φ (MvPolynomial.monomial γ 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hm : MvPolynomial.monomial γ (p.coeff γ) = p.coeff γ • MvPolynomial.monomial γ 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, smul_eq_mul]

private lemma cliqueRiesz_mul_monomial_eq_sum {d : ℕ} (I : Finset (Fin d))
    (φ : (Fin d →₀ ℕ) → ℝ) (p : MvPolynomial I ℝ) (μ : I →₀ ℕ) :
    cliqueRiesz I φ (p * MvPolynomial.monomial μ 1) =
      ∑ γ ∈ p.support, p.coeff γ * cliqueRiesz I φ (MvPolynomial.monomial (γ + μ) 1) := by
  conv_lhs => rw [p.as_sum]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, mul_one]
  have hm : MvPolynomial.monomial (γ + μ) (p.coeff γ) =
      p.coeff γ • MvPolynomial.monomial (γ + μ) 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, smul_eq_mul]

private lemma degree_le_totalDegree_of_mem_support {σ : Type*} {p : MvPolynomial σ ℝ}
    {γ : σ →₀ ℕ} (hγ : γ ∈ p.support) :
    γ.degree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hγ

/-- Evaluating the multi-block SDP cost on `P.tmsToBlock κ φ` reproduces the sparse moment
relaxation objective `P.momentObj φ`. -/
theorem popToMultiBlockSDP_cost_tmsToBlock {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) (φ : (Fin d →₀ ℕ) → ℝ) :
    ⟪(popToMultiBlockSDP P hN κ hκ).cost, P.tmsToBlock κ φ⟫ = P.momentObj φ := by
  have hκ' := ChainSparsePOP.isValidOrder_iff.1 hκ
  rw [popToMultiBlockSDP_cost_inner, ChainSparsePOP.momentObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cliqueRiesz_poly_eq_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hdeg : γ.degree ≤ 2 * κ :=
    le_trans (degree_le_totalDegree_of_mem_support hγ) (hκ'.1 k)
  rw [ChainSparsePOP.tmsToBlock_inl_toMatrix, ChainSparsePOP.cliqueMomentMatrix_def,
    momentMatrix_apply, splitMonomial_add κ hdeg]

/-- Every feasible truncated moment sequence `φ` maps to a primal-feasible point `P.tmsToBlock κ φ`
of `popToMultiBlockSDP P hN κ hκ`. -/
theorem popToMultiBlockSDP_feasible_of_tms {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) {φ : (Fin d →₀ ℕ) → ℝ}
    (hφ : P.IsSparseMomentFeasible κ φ) :
    (popToMultiBlockSDP P hN κ hκ).IsPrimalFeasible (P.tmsToBlock κ φ) := by
  classical
  have hκ' := ChainSparsePOP.isValidOrder_iff.1 hκ
  have hφ' := ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ
  rw [MultiBlockSDP.isPrimalFeasible_iff]
  refine ⟨?_, ?_⟩
  · ext c
    rw [popToMultiBlockSDP_linMap_apply]
    cases c with
    | norm =>
      change ⟪blockEntry (POPBlockDim P κ) (Sum.inl ⟨0, hN⟩) ⟨0, by simp⟩ ⟨0, by simp⟩,
        P.tmsToBlock κ φ⟫ = 1
      rw [inner_blockEntry, ChainSparsePOP.tmsToBlock_inl_toMatrix,
        ChainSparsePOP.cliqueMomentMatrix_def, momentMatrix_apply, zero_add, cliqueRiesz_monomial]
      simp [hφ'.1]
    | mom k α β α' β' h =>
      change ⟪blockEntry (POPBlockDim P κ) (Sum.inl k) α β -
        blockEntry (POPBlockDim P κ) (Sum.inl k) α' β', P.tmsToBlock κ φ⟫ = 0
      rw [inner_sub_left, inner_blockEntry, inner_blockEntry,
        ChainSparsePOP.tmsToBlock_inl_toMatrix, ChainSparsePOP.cliqueMomentMatrix_def,
        momentMatrix_apply, momentMatrix_apply, h, sub_self]
    | ineq k i α β =>
      change ⟪blockEntry (POPBlockDim P κ) (Sum.inr ⟨k, i⟩) α β -
        ∑ γ ∈ (P.ineq k i).support, ((P.ineq k i).coeff γ) •
          blockEntry (POPBlockDim P κ) (Sum.inl k)
            (splitMonomial κ (γ + α.1 + β.1)).1 (splitMonomial κ (γ + α.1 + β.1)).2,
        P.tmsToBlock κ φ⟫ = 0
      rw [inner_sub_left, inner_blockEntry, sum_inner, ChainSparsePOP.tmsToBlock_inr_toMatrix,
        ChainSparsePOP.cliqueLocalizingMatrix_def, localizingMatrix_apply,
        cliqueRiesz_mul_monomial_eq_sum]
      refine sub_eq_zero.2 (Finset.sum_congr rfl fun γ hγ ↦ ?_)
      rw [inner_smul_left, RCLike.conj_to_real, inner_blockEntry,
        ChainSparsePOP.tmsToBlock_inl_toMatrix, ChainSparsePOP.cliqueMomentMatrix_def,
        momentMatrix_apply]
      have hdeg : (γ + α.1 + β.1).degree ≤ 2 * κ := by
        have hγd : γ.degree ≤ 2 * polyHalfDegree (P.ineq k i) :=
          le_trans (degree_le_totalDegree_of_mem_support hγ)
            (totalDegree_le_two_mul_polyHalfDegree (P.ineq k i))
        have hd : polyHalfDegree (P.ineq k i) ≤ κ := hκ'.2.1 k i
        have hαd : α.1.degree ≤ κ - polyHalfDegree (P.ineq k i) := α.2
        have hβd : β.1.degree ≤ κ - polyHalfDegree (P.ineq k i) := β.2
        rw [map_add Finsupp.degree, map_add Finsupp.degree]
        omega
      rw [splitMonomial_add κ hdeg, add_assoc]
    | eq k j α =>
      change ⟪∑ γ ∈ (P.eqCon k j).support, ((P.eqCon k j).coeff γ) •
        blockEntry (POPBlockDim P κ) (Sum.inl k)
          (splitMonomial κ (γ + α.1)).1 (splitMonomial κ (γ + α.1)).2,
        P.tmsToBlock κ φ⟫ = 0
      have heq0 : P.cliqueLocalizingVector κ φ k j α = 0 := by
        rw [hφ'.2.2.2 k j]; rfl
      rw [ChainSparsePOP.cliqueLocalizingVector_def, localizingVector_apply,
        cliqueRiesz_mul_monomial_eq_sum] at heq0
      rw [sum_inner, ← heq0]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, inner_blockEntry,
        ChainSparsePOP.tmsToBlock_inl_toMatrix, ChainSparsePOP.cliqueMomentMatrix_def,
        momentMatrix_apply]
      have hdeg : (γ + α.1).degree ≤ 2 * κ := by
        have hγd : γ.degree ≤ (P.eqCon k j).totalDegree :=
          degree_le_totalDegree_of_mem_support hγ
        have hd : (P.eqCon k j).totalDegree ≤ 2 * κ := hκ'.2.2 k j
        have hαd : α.1.degree ≤ 2 * κ - (P.eqCon k j).totalDegree := α.2
        rw [map_add Finsupp.degree]
        omega
      rw [splitMonomial_add κ hdeg]
    | sen k k' α β α' β' h =>
      change ⟪blockEntry (POPBlockDim P κ) (Sum.inl k) α β -
        blockEntry (POPBlockDim P κ) (Sum.inl k') α' β', P.tmsToBlock κ φ⟫ = 0
      rw [inner_sub_left, inner_blockEntry, inner_blockEntry,
        ChainSparsePOP.tmsToBlock_inl_toMatrix, ChainSparsePOP.tmsToBlock_inl_toMatrix,
        ChainSparsePOP.cliqueMomentMatrix_def, ChainSparsePOP.cliqueMomentMatrix_def,
        momentMatrix_apply, momentMatrix_apply, cliqueRiesz_monomial, cliqueRiesz_monomial, h,
        sub_self]
  · rw [mem_blockPsdCone_iff]
    intro β
    rw [ProperCone.mem_psdCone_iff]
    cases β with
    | inl k =>
      rw [ChainSparsePOP.tmsToBlock_inl_toMatrix]
      exact hφ'.2.1 k
    | inr ki =>
      rw [ChainSparsePOP.tmsToBlock_inr_toMatrix]
      exact hφ'.2.2.1 ki.1 ki.2

/-- Every primal-feasible block matrix `X` of `popToMultiBlockSDP P hN κ hκ` arises from a
feasible truncated moment sequence `φ` with matching objective value. -/
theorem exists_tms_of_popToMultiBlockSDP_feasible {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) {X : BlockSymmSpace (POPBlockDim P κ)}
    (hX : (popToMultiBlockSDP P hN κ hκ).IsPrimalFeasible X) :
    ∃ φ : (Fin d →₀ ℕ) → ℝ,
      P.IsSparseMomentFeasible κ φ ∧
        P.tmsToBlock κ φ = X ∧
        P.momentObj φ = ⟪(popToMultiBlockSDP P hN κ hκ).cost, X⟫ := by
  classical
  have hκ' := ChainSparsePOP.isValidOrder_iff.1 hκ
  have hX' := MultiBlockSDP.isPrimalFeasible_iff.1 hX
  have hXpsd := mem_blockPsdCone_iff.1 hX'.2
  let hasRep (μ : Fin d →₀ ℕ) : Prop :=
    ∃ (k : Fin N) (α β : BoundedDegreeIndex (P.cliques k) κ),
      (α.1 + β.1).mapDomain Subtype.val = μ
  let φ : (Fin d →₀ ℕ) → ℝ := fun μ ↦
    if h : hasRep μ then
      (X (Sum.inl h.choose)).toMatrix h.choose_spec.choose h.choose_spec.choose_spec.choose
    else 0
  have hcon : ∀ c : POPConstraintIdx P κ,
      ⟪popConstraintMatrix P hN κ c, X⟫ = (popRhsVec P κ).ofLp c := fun c ↦
    congr_arg (fun v : EuclideanSpace ℝ (POPConstraintIdx P κ) ↦ v.ofLp c) hX'.1
  have hφ_eq : ∀ (k : Fin N) (α β : BoundedDegreeIndex (P.cliques k) κ),
      φ ((α.1 + β.1).mapDomain Subtype.val) = (X (Sum.inl k)).toMatrix α β := by
    intro k α β
    have hrep : hasRep ((α.1 + β.1).mapDomain Subtype.val) := ⟨k, α, β, rfl⟩
    simp only [φ, hrep, ↓reduceDIte]
    set k' := hrep.choose
    set α' := hrep.choose_spec.choose
    set β' := hrep.choose_spec.choose_spec.choose
    have hmap : (α'.1 + β'.1).mapDomain Subtype.val = (α.1 + β.1).mapDomain Subtype.val :=
      hrep.choose_spec.choose_spec.choose_spec
    have hsen := hcon (.sen k' k α' β' α β hmap)
    change ⟪blockEntry (POPBlockDim P κ) (Sum.inl k') α' β' -
      blockEntry (POPBlockDim P κ) (Sum.inl k) α β, X⟫ = 0 at hsen
    rw [inner_sub_left, inner_blockEntry, inner_blockEntry, sub_eq_zero] at hsen
    exact hsen
  have hmom_eq : ∀ k : Fin N, P.cliqueMomentMatrix κ φ k = (X (Sum.inl k)).toMatrix := by
    intro k
    ext α β
    rw [ChainSparsePOP.cliqueMomentMatrix_def, momentMatrix_apply, cliqueRiesz_monomial]
    exact hφ_eq k α β
  have hloc_eq : ∀ (k : Fin N) (i : Fin (P.numIneq k)),
      P.cliqueLocalizingMatrix κ φ k i = (X (Sum.inr ⟨k, i⟩)).toMatrix := by
    intro k i
    ext α β
    rw [ChainSparsePOP.cliqueLocalizingMatrix_def, localizingMatrix_apply,
      cliqueRiesz_mul_monomial_eq_sum]
    have hineq := hcon (.ineq k i α β)
    change ⟪blockEntry (POPBlockDim P κ) (Sum.inr ⟨k, i⟩) α β -
      ∑ γ ∈ (P.ineq k i).support, ((P.ineq k i).coeff γ) •
        blockEntry (POPBlockDim P κ) (Sum.inl k)
          (splitMonomial κ (γ + α.1 + β.1)).1 (splitMonomial κ (γ + α.1 + β.1)).2, X⟫ = 0
      at hineq
    rw [inner_sub_left, inner_blockEntry, sum_inner, sub_eq_zero] at hineq
    rw [hineq]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_blockEntry, ← hmom_eq k,
      ChainSparsePOP.cliqueMomentMatrix_def, momentMatrix_apply]
    have hdeg : (γ + α.1 + β.1).degree ≤ 2 * κ := by
      have hγd : γ.degree ≤ 2 * polyHalfDegree (P.ineq k i) :=
        le_trans (degree_le_totalDegree_of_mem_support hγ)
          (totalDegree_le_two_mul_polyHalfDegree (P.ineq k i))
      have hd : polyHalfDegree (P.ineq k i) ≤ κ := hκ'.2.1 k i
      have hαd : α.1.degree ≤ κ - polyHalfDegree (P.ineq k i) := α.2
      have hβd : β.1.degree ≤ κ - polyHalfDegree (P.ineq k i) := β.2
      rw [map_add Finsupp.degree, map_add Finsupp.degree]
      omega
    rw [splitMonomial_add κ hdeg, add_assoc]
  have hφ_feas : P.IsSparseMomentFeasible κ φ := by
    rw [ChainSparsePOP.isSparseMomentFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hnorm := hcon .norm
      change ⟪blockEntry (POPBlockDim P κ) (Sum.inl ⟨0, hN⟩) ⟨0, by simp⟩ ⟨0, by simp⟩,
        X⟫ = 1 at hnorm
      rw [inner_blockEntry] at hnorm
      have h0 := hφ_eq ⟨0, hN⟩ ⟨0, by simp⟩ ⟨0, by simp⟩
      simp only [zero_add, Finsupp.mapDomain_zero] at h0
      rw [h0, hnorm]
    · intro k
      rw [hmom_eq k]
      exact (ProperCone.mem_psdCone_iff).1 (hXpsd (Sum.inl k))
    · intro k i
      rw [hloc_eq k i]
      exact (ProperCone.mem_psdCone_iff).1 (hXpsd (Sum.inr ⟨k, i⟩))
    · intro k j
      funext α
      rw [ChainSparsePOP.cliqueLocalizingVector_def, localizingVector_apply,
        cliqueRiesz_mul_monomial_eq_sum]
      have heq := hcon (.eq k j α)
      change ⟪∑ γ ∈ (P.eqCon k j).support, ((P.eqCon k j).coeff γ) •
        blockEntry (POPBlockDim P κ) (Sum.inl k)
          (splitMonomial κ (γ + α.1)).1 (splitMonomial κ (γ + α.1)).2, X⟫ = 0 at heq
      rw [sum_inner] at heq
      rw [Pi.zero_apply, ← heq]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, inner_blockEntry, ← hmom_eq k,
        ChainSparsePOP.cliqueMomentMatrix_def, momentMatrix_apply]
      have hdeg : (γ + α.1).degree ≤ 2 * κ := by
        have hγd : γ.degree ≤ (P.eqCon k j).totalDegree :=
          degree_le_totalDegree_of_mem_support hγ
        have hd : (P.eqCon k j).totalDegree ≤ 2 * κ := hκ'.2.2 k j
        have hαd : α.1.degree ≤ 2 * κ - (P.eqCon k j).totalDegree := α.2
        rw [map_add Finsupp.degree]
        omega
      rw [splitMonomial_add κ hdeg]
  have htms : P.tmsToBlock κ φ = X := by
    apply WithLp.ofLp_injective 2
    funext β
    apply Matrix.SymmFrobenius.ext
    cases β with
    | inl k =>
      intro i j
      rw [ChainSparsePOP.tmsToBlock_inl_toMatrix, hmom_eq k]
    | inr ki =>
      intro i j
      rw [ChainSparsePOP.tmsToBlock_inr_toMatrix, hloc_eq ki.1 ki.2]
  refine ⟨φ, hφ_feas, htms, ?_⟩
  rw [← popToMultiBlockSDP_cost_tmsToBlock P hN κ hκ φ, htms]

/-- Exact equality of feasible objective sets between `popToMultiBlockSDP P hN κ hκ` and the
order-`κ` sparse moment relaxation (`eq:strom:popsdp:standardsdp`). -/
theorem popToMultiBlockSDP_objSet_eq_relaxObjSet {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) :
    (fun X ↦ ⟪(popToMultiBlockSDP P hN κ hκ).cost, X⟫) ''
        {X | (popToMultiBlockSDP P hN κ hκ).IsPrimalFeasible X} =
      P.momentObj '' {φ | P.IsSparseMomentFeasible κ φ} := by
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨φ, hφ, _, hobj⟩ := exists_tms_of_popToMultiBlockSDP_feasible P hN κ hκ hX
    exact ⟨φ, hφ, hobj⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨P.tmsToBlock κ φ, popToMultiBlockSDP_feasible_of_tms P hN κ hκ hφ,
      popToMultiBlockSDP_cost_tmsToBlock P hN κ hκ φ⟩

/-- Exact equality of infimal objective values between `popToMultiBlockSDP P hN κ hκ` and the
order-`κ` sparse moment relaxation (`eq:strom:popsdp:standardsdp`). -/
theorem popToMultiBlockSDP_sInf_eq_relax_sInf {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) :
    sInf ((fun X ↦ ⟪(popToMultiBlockSDP P hN κ hκ).cost, X⟫) ''
        {X | (popToMultiBlockSDP P hN κ hκ).IsPrimalFeasible X}) =
      sInf (P.momentObj '' {φ | P.IsSparseMomentFeasible κ φ}) :=
  congr_arg sInf (popToMultiBlockSDP_objSet_eq_relaxObjSet P hN κ hκ)

/-- Exact equality of optimal values `(popToMultiBlockSDP P hN κ hκ).primalVal = P.relaxVal κ`
(`eq:strom:popsdp:standardsdp`). -/
theorem popToMultiBlockSDP_primalVal_eq_relaxVal {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) :
    (popToMultiBlockSDP P hN κ hκ).primalVal = P.relaxVal κ := by
  rw [MultiBlockSDP.primalVal_def, ChainSparsePOP.relaxVal_def, ChainSparsePOP.relaxObjSet_def]
  exact popToMultiBlockSDP_sInf_eq_relax_sInf P hN κ hκ

/-- For any POP-feasible point `z`, the rank-1 lifting `P.rankOneLift κ z` is primal-feasible for
`popToMultiBlockSDP P hN κ hκ` and attains the exact POP objective value `P.objective z`
(`eq:strom:sgsadmm:rank1-lifting`, `sections/sgs-admm.tex:47-50`). -/
theorem rankOneLift_isPrimalFeasible {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ) {z : Fin d → ℝ} (hz : P.IsFeasible z) :
    (popToMultiBlockSDP P hN κ hκ).IsPrimalFeasible (P.rankOneLift κ z) ∧
      ⟪(popToMultiBlockSDP P hN κ hκ).cost, P.rankOneLift κ z⟫ = P.objective z := by
  have hz' := ChainSparsePOP.isFeasible_iff.1 hz
  have hdirac : P.IsSparseMomentFeasible κ (diracTMS z) := by
    rw [ChainSparsePOP.isSparseMomentFeasible_iff]
    refine ⟨diracTMS_zero z, ?_, ?_, ?_⟩
    · intro k
      rw [ChainSparsePOP.cliqueMomentMatrix_def, cliqueRiesz_diracTMS_eq_aeval,
        ← localizingMatrix_one]
      exact posSemidef_localizingMatrix_eval_of_nonneg κ (by simp)
    · intro k i
      rw [ChainSparsePOP.cliqueLocalizingMatrix_def, cliqueRiesz_diracTMS_eq_aeval]
      exact posSemidef_localizingMatrix_eval_of_nonneg _ (hz'.1 k i)
    · intro k j
      funext α
      rw [ChainSparsePOP.cliqueLocalizingVector_def, localizingVector_apply,
        cliqueRiesz_diracTMS_eq_aeval]
      change MvPolynomial.eval (PaperLib.Optimization.SparseMoments.globalProj (P.cliques k) z)
        (P.eqCon k j * MvPolynomial.monomial α.1 1) = 0
      rw [map_mul, hz'.2 k j, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [ChainSparsePOP.rankOneLift_def]
    exact popToMultiBlockSDP_feasible_of_tms P hN κ hκ hdirac
  · rw [ChainSparsePOP.rankOneLift_def, popToMultiBlockSDP_cost_tmsToBlock,
      ChainSparsePOP.momentObj_def, ChainSparsePOP.objective_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cliqueRiesz_diracTMS_eq_aeval]
    rfl

end POPToMultiBlockSDP

end Papers.arxiv_2406_05846
