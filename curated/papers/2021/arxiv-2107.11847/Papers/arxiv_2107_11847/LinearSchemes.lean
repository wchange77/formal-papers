module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Shutty, Mary Wootters, "Low-bandwidth
   recovery of linear functions of Reed-Solomon-encoded data", arXiv:2107.11847 (v1),
   https://arxiv.org/abs/2107.11847, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.117. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2107_11847.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear Evaluation Schemes and Trace-Orthogonal Characterization

This module formalizes Section 3 (`prelim.tex`) of Shutty and Wootters (*Low-bandwidth recovery
of linear functions of Reed-Solomon-encoded data*, `arXiv:2107.11847v1`), connecting linear
evaluation schemes over a subfield `B` of `F` with general bit-level evaluation schemes and
characterizing them via trace-orthogonal complements:

1. **General linear encoder (`linearEncode`)**: the `F`-linear map `x ↦ Gᵀ *ᵥ x` from `Fin k → F`
   to `ι → F`, with range `G.generatedBy`, injectivity and `G *ᵥ w = p` surjectivity under row
   linear independence `LinearIndependent F G.row`, and specialization to `reedSolomonEncode`.
2. **Linear evaluation schemes (`IsLinearEvaluationSchemeFor`, `ProvidesLinearEvaluationScheme`,
   `linearSchemeBandwidth`, `LinearSchemeToleratesFailures`)**: `B`-subspaces
   `V : ι → Submodule B F` such that `ζ i • w ∈ C^⊥ + Π_j V_j` for some (equivalently any, under
   row linear independence) `w` with `G *ᵥ w = p` and every (equivalently any) `B`-basis `ζ` of `F`,
   with bandwidth `(∑ j, dim_B V_j) * ⌈log_2 |B|⌉` (`Nat.clog 2 (Fintype.card B)`) and failure
   tolerance `V_j = ⊥`.
3. **Bit-level protocol (`faultTolerantEvaluationScheme_of_providesLinearEvaluationScheme`,
   `evaluationScheme_of_providesLinearEvaluationScheme`)**: Proposition 5,
   encoding `dim_B(V_j)` trace symbols per surviving node into `(∑ j, b_j) * Nat.clog 2 |B|` bits
   and inverting `x ↦ (Tr_{F/B}(ζ_i * x))_i`.
4. **Trace-orthogonal dual characterization (`forall_smul_mem_euclideanDual_sup_pi_iff`)**:
   Lemma 6, proving that `∀ i, ζ i • w ∈ C^⊥ + 𝒱` holds if and only if
   `w ∈ (span_F (C ∩ 𝒲))^⊥` where `𝒲 = Π_j V_j^{⊥_B}`.
5. **Non-linear quadratic sum and prime/base-field batch amortization (Remark 3,
   Remark 4, `intro.tex:117-129`)**: systematic Reed–Solomon encoding (`systematicRSEncode`),
   local node squaring reducing `x ↦ ∑_i x_i^2` on a `[n, k]` systematic RS code to linear
   evaluation on the `[n, 2k - 1]` RS code (`hasFaultTolerantEvaluationScheme_sum_sq_systematicRS`,
   `hasEvaluationScheme_sum_sq_systematicRS`), and subfield batch packing (`subfieldBatchPack`,
   `subfieldBatchPack_dotProduct`, `repr_subfieldBatchPack_dotProduct`).

## Main declarations

* `Papers.arxiv_2107_11847.nat_ceil_logb_two_eq_clog`,
  `Papers.arxiv_2107_11847.linearSchemeBandwidth_eq_sum_mul_ceil_logb`: equality of
  `Nat.clog 2 (Fintype.card B)` and `⌈Real.logb 2 |B|⌉₊`.
* `Papers.arxiv_2107_11847.linearEncode`,
  `Papers.arxiv_2107_11847.exists_mulVec_eq_of_linearIndependent`: general linear code encoder and
  full-row-rank duality surjectivity.
* `Papers.arxiv_2107_11847.IsLinearEvaluationSchemeFor`,
  `Papers.arxiv_2107_11847.ProvidesLinearEvaluationScheme`,
  `Papers.arxiv_2107_11847.LinearSchemeToleratesFailures`,
  `Papers.arxiv_2107_11847.linearFunctionFamily`: linear evaluation schemes (Definition 4).
* `Papers.arxiv_2107_11847.faultTolerantEvaluationScheme_of_providesLinearEvaluationScheme`,
  `Papers.arxiv_2107_11847.evaluationScheme_of_providesLinearEvaluationScheme`: reduction from
  linear evaluation schemes to bit-level evaluation schemes (Proposition 5).
* `Papers.arxiv_2107_11847.forall_smul_mem_euclideanDual_sup_pi_iff`,
  `Papers.arxiv_2107_11847.isLinearEvaluationSchemeFor_iff_mem_euclideanDual_span_inter`:
  trace-orthogonal characterization (Lemma 6).
* `Papers.arxiv_2107_11847.systematicRSEncode`,
  `Papers.arxiv_2107_11847.hasFaultTolerantEvaluationScheme_sum_sq_systematicRS`,
  `Papers.arxiv_2107_11847.hasEvaluationScheme_sum_sq_systematicRS`: quadratic evaluation on
  systematic Reed–Solomon codes (Remark 3).
* `Papers.arxiv_2107_11847.subfieldBatchPack`,
  `Papers.arxiv_2107_11847.subfieldBatchPack_dotProduct`,
  `Papers.arxiv_2107_11847.repr_subfieldBatchPack_dotProduct`,
  `Papers.arxiv_2107_11847.hasFaultTolerantEvaluationScheme_subfieldBatch`,
  `Papers.arxiv_2107_11847.exists_batch_recovery_subfieldBatch`: simultaneous `t`-way batch
  amortization of base-field linear functions over `F / B` (Remark 4).

## Source correspondence

* `prelim.tex:3-23` (Definition 4): `IsLinearEvaluationSchemeFor`,
  `linearSchemeSymbolCost`, `linearSchemeBandwidth`, `LinearSchemeToleratesFailures`,
  `ProvidesLinearEvaluationScheme`.
* `prelim.tex:26-72` (Proposition 5):
  `faultTolerantEvaluationScheme_of_providesLinearEvaluationScheme`,
  `evaluationScheme_of_providesLinearEvaluationScheme`.
* `prelim.tex:75-106` (Lemma 6):
  `forall_smul_mem_euclideanDual_sup_pi_iff`,
  `isLinearEvaluationSchemeFor_iff_mem_euclideanDual_span_inter`.
* `intro.tex:117-119` (Remark 3): `systematicRSEncode`,
  `hasFaultTolerantEvaluationScheme_sum_sq_systematicRS`,
  `hasEvaluationScheme_sum_sq_systematicRS`.
* `intro.tex:121-129` (Remark 4): `subfieldBatchPack`, `subfieldBatchPack_dotProduct`,
  `repr_subfieldBatchPack_dotProduct`, `hasFaultTolerantEvaluationScheme_subfieldBatch`,
  `exists_batch_recovery_subfieldBatch`.

## Formalization notes

Minor notation note in the paper's proof of Proposition 5 writing `β^{(i)}_ℓ` and `symbol i` where
`β^{(j)}_ℓ` and `symbol j` are meant; the mathematical proof is faithfully formalized with node
index `j`.
-/

public section

open Finset Function Matrix Submodule TauCeti
open scoped Matrix

namespace Papers.arxiv_2107_11847

/-! ### Bit-Length Logarithm Identity -/

section BitLengthLog

/-- For any integer `n ≥ 2`, `⌈Real.logb 2 n⌉₊` equals `Nat.clog 2 n`. -/
theorem nat_ceil_logb_two_eq_clog {n : ℕ} (hn : 2 ≤ n) :
    ⌈Real.logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n := by
  have h12 : (1 : ℕ) < 2 := by decide
  have h1n : 1 < n := by omega
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos h12 h1n
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 h1n
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog h12 n
  have hltR : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast hlt
  have hleR : (n : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 n : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hlog_gt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) hpos).mpr hltR
  have hlog_le : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr hleR
  rw [Nat.cast_sub hclog_pos, Nat.cast_one] at hlog_gt
  rw [Nat.ceil_eq_iff (Nat.ne_of_gt hclog_pos)]
  exact ⟨by simpa only [Nat.cast_pred hclog_pos] using hlog_gt, hlog_le⟩

/-- For any finite field `B`, `(⌈Real.logb 2 |B|⌉₊ : ℝ)` equals `(Nat.clog 2 (Fintype.card B) : ℝ)`.
-/
theorem nat_ceil_logb_two_card_field_eq_clog (B : Type*) [Field B] [Fintype B] :
    ((⌈Real.logb 2 (Fintype.card B : ℝ)⌉₊ : ℕ) : ℝ) =
      ((Nat.clog 2 (Fintype.card B) : ℕ) : ℝ) := by
  congr 1
  exact nat_ceil_logb_two_eq_clog (Nat.succ_le_of_lt Fintype.one_lt_card)

end BitLengthLog

/-! ### General Linear Code Encoder and Row-Space Duality -/

section LinearEncoder

variable {F ι : Type*} [Field F]

/-- Linear encoder `(Fin k → F) →ₗ[F] (ι → F)` associated with a generator matrix
`G : Matrix (Fin k) ι F`, mapping a message vector `x` to `Gᵀ *ᵥ x` (row linear combination
`fun j ↦ ∑ r, x r * G r j`). -/
@[expose] noncomputable def linearEncode {k : ℕ} (G : Matrix (Fin k) ι F) :
    (Fin k → F) →ₗ[F] (ι → F) :=
  G.vecMulLinear

/-- Definitional equation for `linearEncode`. -/
theorem linearEncode_def {k : ℕ} (G : Matrix (Fin k) ι F) :
    linearEncode G = G.vecMulLinear := rfl

/-- Evaluation formula for `linearEncode G` via matrix-vector product `Gᵀ *ᵥ x`. -/
@[simp, grind =]
theorem linearEncode_apply {k : ℕ} (G : Matrix (Fin k) ι F) (x : Fin k → F) :
    linearEncode G x = Gᵀ *ᵥ x := by
  ext j
  simp [linearEncode_def, Matrix.vecMul_apply, Matrix.mulVec_apply, dotProduct, mul_comm]

/-- For Reed–Solomon Vandermonde generator matrix `grsVandermonde α 1 k`, `linearEncode` coincides
with `reedSolomonEncode α k`. -/
theorem linearEncode_grsVandermonde_one (α : ι → F) (k : ℕ) :
    linearEncode (grsVandermonde α 1 k) = reedSolomonEncode α k := by
  refine LinearMap.ext fun x ↦ ?_
  rw [linearEncode_apply, reedSolomonEncode_eq_mulVec_transpose]

/-- The range of `linearEncode G` equals the code `G.generatedBy` generated by the rows of `G`. -/
@[simp]
theorem range_linearEncode {k : ℕ} (G : Matrix (Fin k) ι F) :
    LinearMap.range (linearEncode G) = G.generatedBy := by
  ext c
  rw [LinearMap.mem_range, Matrix.mem_generatedBy_iff]
  rfl

/-- If the rows of `G` are linearly independent over `F`, then `linearEncode G` is injective. -/
theorem injective_linearEncode {k : ℕ} {G : Matrix (Fin k) ι F}
    (hG : LinearIndependent F G.row) : Function.Injective (linearEncode G) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsum : ∑ r : Fin k, x r • G.row r = 0 := by
    ext j
    have hj := congrFun hx j
    simpa [linearEncode_def, Matrix.vecMul_apply, dotProduct, Finset.sum_apply] using hj
  exact funext fun r ↦ linearIndependent_iff'.mp hG Finset.univ x hsum r (Finset.mem_univ r)

/-- If the rows of `G : Matrix (Fin k) ι F` are linearly independent over `F`, then `G.mulVecLin`
is surjective: every `p : Fin k → F` satisfies `G *ᵥ w = p` for some `w : ι → F`. -/
theorem exists_mulVec_eq_of_linearIndependent [Fintype ι] {k : ℕ}
    {G : Matrix (Fin k) ι F} (hG : LinearIndependent F G.row) (p : Fin k → F) :
    ∃ w : ι → F, G *ᵥ w = p := by
  have hker_eq : LinearMap.ker G.mulVecLin = G.generatedBy.euclideanDual := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_euclideanDual]
    constructor
    · rintro hw _ hc
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
      rw [Matrix.mulVecLin_apply] at hw
      rw [← Matrix.dotProduct_mulVec, hw, dotProduct_zero]
    · intro hw
      ext r
      have hrow : G.row r ∈ G.generatedBy := by
        rw [Matrix.mem_generatedBy_iff]
        refine ⟨Pi.single r 1, ?_⟩
        ext j
        rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_single r
          (fun x _ hxr ↦ by simp [hxr])
          (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
        simp [Matrix.row_apply]
      simpa [Matrix.mulVec_apply, Matrix.row_apply] using hw _ hrow
  have hrk : Module.finrank F G.generatedBy = k := by
    rw [Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card hG, Fintype.card_fin]
  have hdual := Submodule.finrank_add_finrank_euclideanDual G.generatedBy
  have hmap := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [hker_eq, Module.finrank_fintype_fun_eq_card] at hmap
  have hrange_fin : Module.finrank F (LinearMap.range G.mulVecLin) =
      Module.finrank F (Fin k → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange_fin) p

end LinearEncoder

/-! ### Linear Evaluation Schemes (Definition 4) -/

section LinearEvaluationSchemes

/-- A tuple of `B`-subspaces `V : ι → Submodule B F` forms a **linear evaluation scheme** for
target vector `p : Fin k → F` and generator matrix `G : Matrix (Fin k) ι F` with respect to a
`B`-basis `ζ` of `F` if there exists `w : ι → F` with `G *ᵥ w = p` such that
`ζ i • w ∈ G.generatedBy.euclideanDual + Π_j V_j` for every `i`. -/
def IsLinearEvaluationSchemeFor (B : Type*) {F ι τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype ι]
    (G : Matrix (Fin k) ι F) (ζ : Module.Basis τ B F)
    (p : Fin k → F) (V : ι → Submodule B F) : Prop :=
  ∃ w : ι → F, G *ᵥ w = p ∧
    ∀ i : τ, ζ i • w ∈ G.generatedBy.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V

/-- Definitional characterization of `IsLinearEvaluationSchemeFor`. -/
@[simp, grind =]
theorem isLinearEvaluationSchemeFor_iff (B : Type*) {F ι τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype ι]
    (G : Matrix (Fin k) ι F) (ζ : Module.Basis τ B F)
    (p : Fin k → F) (V : ι → Submodule B F) :
    IsLinearEvaluationSchemeFor B G ζ p V ↔
      ∃ w : ι → F, G *ᵥ w = p ∧
        ∀ i : τ,
          ζ i • w ∈ G.generatedBy.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V :=
  Iff.rfl

/-- Invariance across `B`-bases `ζ`: `∀ i, ζ i • w ∈ S` holds if and only if `a • w ∈ S` for
every scalar `a : F`. -/
theorem forall_basis_smul_mem_iff {B F ι τ : Type*}
    [Field B] [Field F] [Algebra B F]
    (ζ : Module.Basis τ B F) (S : Submodule B (ι → F)) (w : ι → F) :
    (∀ i : τ, ζ i • w ∈ S) ↔ ∀ a : F, a • w ∈ S := by
  constructor
  · intro h a
    let T : Submodule B F :=
      { carrier := {x : F | x • w ∈ S}
        zero_mem' := by simp [S.zero_mem]
        add_mem' := fun {x y} hx hy ↦ by
          change (x + y) • w ∈ S
          rw [add_smul]
          exact S.add_mem hx hy
        smul_mem' := fun c x hx ↦ by
          change (c • x) • w ∈ S
          have hsmul : (c • x) • w = c • (x • w) := by
            ext j
            simp [Algebra.smul_def, mul_assoc]
          rw [hsmul]
          exact S.smul_mem c hx }
    have htop : T = ⊤ := by
      rw [eq_top_iff, ← ζ.span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact h i
    have ha : a ∈ T := htop ▸ Submodule.mem_top
    exact ha
  · intro h i
    exact h (ζ i)

/-- Basis-independent formulation of `IsLinearEvaluationSchemeFor`. -/
theorem isLinearEvaluationSchemeFor_iff_forall_scalar (B : Type*) {F ι τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype ι]
    (G : Matrix (Fin k) ι F) (ζ : Module.Basis τ B F)
    (p : Fin k → F) (V : ι → Submodule B F) :
    IsLinearEvaluationSchemeFor B G ζ p V ↔
      ∃ w : ι → F, G *ᵥ w = p ∧
        ∀ a : F,
          a • w ∈ G.generatedBy.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V := by
  rw [isLinearEvaluationSchemeFor_iff]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  exact forall_basis_smul_mem_iff ζ _ w

/-- Invariance across representatives `w` satisfying `G *ᵥ w = p` when `G` has linearly independent
rows: the condition holds for one `w` with `G *ᵥ w = p` iff it holds for all such `w`. -/
theorem isLinearEvaluationSchemeFor_iff_forall_mulVec_eq (B : Type*) {F ι τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype ι]
    {G : Matrix (Fin k) ι F} (hG : LinearIndependent F G.row) (ζ : Module.Basis τ B F)
    (p : Fin k → F) (V : ι → Submodule B F) :
    IsLinearEvaluationSchemeFor B G ζ p V ↔
      ∀ w : ι → F, G *ᵥ w = p →
        ∀ i : τ,
          ζ i • w ∈ G.generatedBy.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V := by
  set S : Submodule B (ι → F) :=
    G.generatedBy.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V
  constructor
  · rintro ⟨w₀, hw₀, hmem₀⟩ w hw i
    have hdiff : w - w₀ ∈ G.generatedBy.euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro c hc
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
      rw [← Matrix.dotProduct_mulVec, mulVec_sub, hw₀, hw, sub_self, dotProduct_zero]
    have hdiff_smul : ζ i • (w - w₀) ∈ G.generatedBy.euclideanDual.restrictScalars B :=
      G.generatedBy.euclideanDual.smul_mem (ζ i) hdiff
    have hsplit : ζ i • w = ζ i • (w - w₀) + ζ i • w₀ := by
      rw [← smul_add, sub_add_cancel]
    rw [hsplit]
    exact S.add_mem (Submodule.mem_sup_left hdiff_smul) (hmem₀ i)
  · intro h
    obtain ⟨w₀, hw₀⟩ := exists_mulVec_eq_of_linearIndependent hG p
    exact ⟨w₀, hw₀, h w₀ hw₀⟩

/-- Symbol download count `∑ j, dim_B(V_j)` of a subspace family `V : ι → Submodule B F`. -/
@[expose] noncomputable def linearSchemeSymbolCost {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    [Fintype ι] (V : ι → Submodule B F) : ℕ :=
  ∑ j : ι, Module.finrank B (V j)

/-- Definitional equation for `linearSchemeSymbolCost`. -/
theorem linearSchemeSymbolCost_def {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    [Fintype ι] (V : ι → Submodule B F) :
    linearSchemeSymbolCost V = ∑ j : ι, Module.finrank B (V j) := rfl

/-- Total bit bandwidth `(∑ j, dim_B(V_j)) * ⌈log_2 |B|⌉` of a linear evaluation scheme `V`. -/
@[expose] noncomputable def linearSchemeBandwidth (B : Type*) {F ι : Type*} [Field B] [Fintype B]
    [Field F] [Algebra B F] [Fintype ι] (V : ι → Submodule B F) : ℕ :=
  linearSchemeSymbolCost V * Nat.clog 2 (Fintype.card B)

/-- Definitional equation for `linearSchemeBandwidth`. -/
theorem linearSchemeBandwidth_def (B : Type*) {F ι : Type*} [Field B] [Fintype B]
    [Field F] [Algebra B F] [Fintype ι] (V : ι → Submodule B F) :
    linearSchemeBandwidth B V = linearSchemeSymbolCost V * Nat.clog 2 (Fintype.card B) := rfl

/-- Expresses `linearSchemeBandwidth` in terms of `⌈Real.logb 2 |B|⌉₊`. -/
theorem linearSchemeBandwidth_eq_sum_mul_ceil_logb (B : Type*) {F ι : Type*} [Field B] [Fintype B]
    [Field F] [Algebra B F] [Fintype ι] (V : ι → Submodule B F) :
    ((linearSchemeBandwidth B V : ℕ) : ℝ) =
      (∑ j : ι, (Module.finrank B (V j) : ℝ)) * (⌈Real.logb 2 (Fintype.card B : ℝ)⌉₊ : ℝ) := by
  rw [linearSchemeBandwidth, linearSchemeSymbolCost, Nat.cast_mul, Nat.cast_sum,
    nat_ceil_logb_two_card_field_eq_clog]

/-- A linear evaluation scheme family `φ` provides a linear evaluation scheme for `P ⊆ Fin k → F`
and `G` with bandwidth at most `b ≥ 0`. -/
def ProvidesLinearEvaluationScheme (B : Type*) {F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    (G : Matrix (Fin k) ι F) (ζ : Module.Basis τ B F)
    (P : Set (Fin k → F)) (φ : (Fin k → F) → (ι → Submodule B F)) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ p ∈ P,
    IsLinearEvaluationSchemeFor B G ζ p (φ p) ∧ ((linearSchemeBandwidth B (φ p) : ℕ) : ℝ) ≤ b

/-- Equivalence characterizing `ProvidesLinearEvaluationScheme`. -/
@[simp, grind =]
theorem providesLinearEvaluationScheme_iff (B : Type*) {F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    (G : Matrix (Fin k) ι F) (ζ : Module.Basis τ B F)
    (P : Set (Fin k → F)) (φ : (Fin k → F) → (ι → Submodule B F)) (b : ℝ) :
    ProvidesLinearEvaluationScheme B G ζ P φ b ↔
      0 ≤ b ∧ ∀ p ∈ P,
        IsLinearEvaluationSchemeFor B G ζ p (φ p) ∧ ((linearSchemeBandwidth B (φ p) : ℕ) : ℝ) ≤ b :=
  Iff.rfl

/-- A linear evaluation scheme family `φ` tolerates failures in `I : Set ι` when `φ p j = ⊥`
for every `p ∈ P` and every `j ∈ I`. -/
def LinearSchemeToleratesFailures {B F ι : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F]
    (P : Set (Fin k → F)) (φ : (Fin k → F) → (ι → Submodule B F)) (I : Set ι) : Prop :=
  ∀ p ∈ P, ∀ j ∈ I, φ p j = ⊥

/-- Equivalence characterizing `LinearSchemeToleratesFailures`. -/
@[simp, grind =]
theorem linearSchemeToleratesFailures_iff {B F ι : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F]
    (P : Set (Fin k → F)) (φ : (Fin k → F) → (ι → Submodule B F)) (I : Set ι) :
    LinearSchemeToleratesFailures P φ I ↔ ∀ p ∈ P, ∀ j ∈ I, φ p j = ⊥ :=
  Iff.rfl

/-- Bandwidth bound when every node subspace has `B`-dimension at most `1` and vanishes on a
`Finset` `I`. -/
theorem linearSchemeBandwidth_le_of_finrank_le_one (B : Type*) {F ι : Type*}
    [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    {V : ι → Submodule B F} (hdim : ∀ j : ι, Module.finrank B (V j) ≤ 1)
    {I : Finset ι} (hI : ∀ j ∈ I, V j = ⊥) :
    linearSchemeBandwidth B V ≤ (Fintype.card ι - I.card) * Nat.clog 2 (Fintype.card B) := by
  classical
  rw [linearSchemeBandwidth, linearSchemeSymbolCost]
  refine Nat.mul_le_mul_right _ ?_
  have hsum : ∑ j : ι, Module.finrank B (V j) =
      ∑ j ∈ Finset.univ \ I, Module.finrank B (V j) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I)]
    have hzero : ∑ j ∈ I, Module.finrank B (V j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hI j hj, finrank_bot]
    rw [add_comm, hzero, zero_add]
  rw [hsum]
  calc
    ∑ j ∈ Finset.univ \ I, Module.finrank B (V j)
        ≤ ∑ _j ∈ Finset.univ \ I, 1 := Finset.sum_le_sum fun j _ ↦ hdim j
    _ = (Finset.univ \ I).card := by simp
    _ = Fintype.card ι - I.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]

/-- The family of linear target functionals `{x ↦ x ⬝ᵥ p | p ∈ P}` parameterized by `P`. -/
def linearFunctionFamily {F : Type*} {k : ℕ} [Field F] (P : Set (Fin k → F)) :
    Set ((Fin k → F) → F) :=
  {f : (Fin k → F) → F | ∃ p ∈ P, f = fun x ↦ x ⬝ᵥ p}

/-- Membership characterization for `linearFunctionFamily P`. -/
@[simp, grind =]
theorem mem_linearFunctionFamily {F : Type*} {k : ℕ} [Field F]
    {P : Set (Fin k → F)} {f : (Fin k → F) → F} :
    f ∈ linearFunctionFamily P ↔ ∃ p ∈ P, f = fun x ↦ x ⬝ᵥ p :=
  Iff.rfl

end LinearEvaluationSchemes

/-! ### Proposition 5 and Lemma 6 -/

section PropositionAndLemma

private lemma trace_basis_mul_eq_zero_imp_eq_zero {B F τ : Type*}
    [Field B] [Field F] [Finite F] [Algebra B F] (ζ : Module.Basis τ B F) {s : F}
    (hs : ∀ i : τ, Algebra.trace B F (ζ i * s) = 0) : s = 0 := by
  by_contra hs0
  let T : Submodule B F :=
    { carrier := {y : F | Algebra.trace B F (y * s) = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change Algebra.trace B F ((x + y) * s) = 0
        rw [add_mul, map_add, hx, hy, add_zero]
      smul_mem' := fun c x hx ↦ by
        change Algebra.trace B F ((c • x) * s) = 0
        rw [smul_mul_assoc, map_smul, hx, smul_zero] }
  have htop : T = ⊤ := by
    rw [eq_top_iff, ← ζ.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hs i
  obtain ⟨u, hu⟩ := FiniteField.trace_surjective (K := B) (L := F) 1
  have hmem : u * s⁻¹ ∈ T := htop ▸ Submodule.mem_top
  change Algebra.trace B F ((u * s⁻¹) * s) = 0 at hmem
  rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one, hu] at hmem
  exact one_ne_zero hmem

private noncomputable def basisTraceEquiv {B F τ : Type*}
    [Field B] [Field F] [Finite F] [Algebra B F] [Fintype τ] (ζ : Module.Basis τ B F) :
    F ≃ₗ[B] (τ → B) := by
  let L : F →ₗ[B] (τ → B) :=
    { toFun := fun s i ↦ Algebra.trace B F (ζ i * s)
      map_add' := fun x y ↦ by ext i; rw [mul_add, map_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        ext i
        have hmul : ζ i * (c • x) = c • (ζ i * x) := mul_smul_comm c (ζ i) x
        simp [hmul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    exact trace_basis_mul_eq_zero_imp_eq_zero ζ (congrFun hs)
  have hfin : Module.finrank B F = Module.finrank B (τ → B) := by
    rw [Module.finrank_eq_card_basis ζ, Module.finrank_fintype_fun_eq_card]
  exact LinearEquiv.ofBijective L
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩

private noncomputable def finPiBitsEquiv (b c : ℕ) :
    (Fin b → Fin c → Bool) ≃ (Fin (b * c) → Bool) :=
  let e : (Fin b × Fin c) ≃ Fin (b * c) := finProdFinEquiv
  { toFun := fun w k ↦ w (e.symm k).1 (e.symm k).2
    invFun := fun v r s ↦ v (e (r, s))
    left_inv := fun w ↦ by ext r s; dsimp only; rw [e.symm_apply_apply]
    right_inv := fun v ↦ by ext k; dsimp only; rw [e.apply_symm_apply] }

/-- **Proposition 5 (fault-tolerant version)**: if `φ` provides a linear
evaluation scheme for `P` and a linear code with full-row-rank generator matrix `G` with bandwidth
`b` and tolerating failures in `I`, then there exists an evaluation scheme for `linearEncode G`
and `linearFunctionFamily P` with bandwidth at most `b` that tolerates failures in `I`. -/
theorem faultTolerantEvaluationScheme_of_providesLinearEvaluationScheme
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [Fintype ι]
    {G : Matrix (Fin k) ι F} (hG : LinearIndependent F G.row)
    {ζ : Module.Basis τ B F} {P : Set (Fin k → F)}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ} {I : Set ι}
    (hφ : ProvidesLinearEvaluationScheme B G ζ P φ b)
    (hI : LinearSchemeToleratesFailures P φ I) :
    HasFaultTolerantEvaluationScheme (linearEncode G) (linearFunctionFamily P) b I := by
  classical
  have _ : Finite τ := Module.Finite.finite_basis ζ
  let _ : Fintype τ := Fintype.ofFinite τ
  rw [hasFaultTolerantEvaluationScheme_iff]
  refine ⟨hφ.1, ?_⟩
  set cB : ℕ := Nat.clog 2 (Fintype.card B)
  have hcardB : Fintype.card B ≤ Fintype.card (Fin cB → Bool) := by
    simpa [Fintype.card_fun, Fintype.card_bool] using Nat.le_pow_clog (by decide : 1 < 2) _
  obtain ⟨encB⟩ := Function.Embedding.nonempty_of_card_le hcardB
  let decB : (Fin cB → Bool) → B := Function.invFun encB
  have hdecB : ∀ u : B, decB (encB u) = u := Function.leftInverse_invFun encB.injective
  let paramOf : linearFunctionFamily P → Fin k → F := fun f ↦ Classical.choose f.2
  have hparam_mem : ∀ f : linearFunctionFamily P, paramOf f ∈ P :=
    fun f ↦ (Classical.choose_spec f.2).1
  have hparam_eq : ∀ f : linearFunctionFamily P, ∀ x : Fin k → F, x ⬝ᵥ paramOf f = f.1 x := by
    intro f x
    have hfun := (Classical.choose_spec f.2).2
    exact (congrFun hfun x).symm
  have hscheme : ∀ f : linearFunctionFamily P,
      ∃ w : ι → F, ∃ z : τ → ι → F,
        G *ᵥ w = paramOf f ∧
        (∀ i : τ, z i ∈ G.generatedBy.euclideanDual) ∧
        (∀ i : τ, ∀ j : ι, ζ i * w j - z i j ∈ φ (paramOf f) j) := by
    intro f
    obtain ⟨w, hw, hmem⟩ := (hφ.2 (paramOf f) (hparam_mem f)).1
    have hmem' : ∀ i : τ, ∃ z ∈ G.generatedBy.euclideanDual,
        ∃ v ∈ Submodule.pi Set.univ (φ (paramOf f)), z + v = ζ i • w := by
      intro i
      exact Submodule.mem_sup.mp (hmem i)
    choose z hz v hv hzv using hmem'
    refine ⟨w, z, hw, hz, fun i j ↦ ?_⟩
    have hsub : ζ i * w j - z i j = v i j := by
      have hj := congrFun (hzv i) j
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (eq_sub_of_add_eq' hj).symm
    rw [hsub]
    exact hv i j (Set.mem_univ j)
  choose wOf zOf hwOf hzOf hvOf using hscheme
  have _ := hG
  let bNode : linearFunctionFamily P → ι → ℕ :=
    fun f j ↦ Module.finrank B (φ (paramOf f) j)
  let nodeBasis : ∀ (f : linearFunctionFamily P) (j : ι),
      Module.Basis (Fin (bNode f j)) B (φ (paramOf f) j) :=
    fun f j ↦ Module.finBasis B (φ (paramOf f) j)
  let traceEquiv := basisTraceEquiv ζ
  let Φ : EvaluationScheme (linearEncode G) (linearFunctionFamily P) :=
    { bits := fun f j ↦ bNode f j * cB
      localEnc := fun f j sym ↦
        finPiBitsEquiv (bNode f j) cB fun ℓ ↦
          encB (Algebra.trace B F (sym * (nodeBasis f j ℓ : F)))
      decode := fun f msg ↦
        let pmsg := (bitsPiEquiv (fun j ↦ bNode f j * cB)).symm msg
        let m : ∀ j : ι, Fin (bNode f j) → B := fun j ↦
          fun ℓ ↦ decB ((finPiBitsEquiv (bNode f j) cB).symm (pmsg j) ℓ)
        let targetTrace : τ → B := fun i ↦
          ∑ j : ι, ∑ ℓ : Fin (bNode f j),
            (nodeBasis f j).repr ⟨ζ i * wOf f j - zOf f i j, hvOf f i j⟩ ℓ * m j ℓ
        traceEquiv.symm targetTrace
      correct := fun f x ↦ by
        let c : ι → F := linearEncode G x
        have hc_mem : c ∈ G.generatedBy := by
          rw [← range_linearEncode]
          exact LinearMap.mem_range_self _ x
        let rawBits : ∀ j : ι, Fin (bNode f j * cB) → Bool := fun j ↦
          finPiBitsEquiv (bNode f j) cB fun ℓ ↦
            encB (Algebra.trace B F (c j * (nodeBasis f j ℓ : F)))
        let pmsg := (bitsPiEquiv (fun j ↦ bNode f j * cB)).symm
          (bitsPiEquiv (fun j ↦ bNode f j * cB) rawBits)
        have hpmsg : ∀ j : ι, pmsg j = rawBits j := by
          intro j
          change ((bitsPiEquiv _).symm ((bitsPiEquiv _) rawBits)) j = rawBits j
          rw [Equiv.symm_apply_apply]
        have hm_eq : ∀ (j : ι) (ℓ : Fin (bNode f j)),
            decB ((finPiBitsEquiv (bNode f j) cB).symm (pmsg j) ℓ) =
              Algebra.trace B F (c j * (nodeBasis f j ℓ : F)) := by
          intro j ℓ
          rw [hpmsg j]
          change decB ((finPiBitsEquiv (bNode f j) cB).symm
            (finPiBitsEquiv (bNode f j) cB _) ℓ) = _
          rw [Equiv.symm_apply_apply, hdecB]
        have htrace_eq : (fun i : τ ↦
            ∑ j : ι, ∑ ℓ : Fin (bNode f j),
              (nodeBasis f j).repr ⟨ζ i * wOf f j - zOf f i j, hvOf f i j⟩ ℓ *
                decB ((finPiBitsEquiv (bNode f j) cB).symm (pmsg j) ℓ)) =
            traceEquiv (c ⬝ᵥ wOf f) := by
          ext i
          simp_rw [hm_eq]
          have hlin : ∀ j : ι,
              ∑ ℓ : Fin (bNode f j),
                (nodeBasis f j).repr ⟨ζ i * wOf f j - zOf f i j, hvOf f i j⟩ ℓ *
                  Algebra.trace B F (c j * (nodeBasis f j ℓ : F)) =
                Algebra.trace B F (c j * (ζ i * wOf f j - zOf f i j)) := by
            intro j
            let a := (nodeBasis f j).repr ⟨ζ i * wOf f j - zOf f i j, hvOf f i j⟩
            have hdecomp : (∑ ℓ : Fin (bNode f j), a ℓ • (nodeBasis f j ℓ : F)) =
                ζ i * wOf f j - zOf f i j := by
              have hb : (∑ ℓ : Fin (bNode f j), a ℓ • nodeBasis f j ℓ) =
                  ⟨ζ i * wOf f j - zOf f i j, hvOf f i j⟩ :=
                (nodeBasis f j).sum_repr ⟨ζ i * wOf f j - zOf f i j, hvOf f i j⟩
              simpa only [Submodule.coe_sum, Submodule.coe_smul] using
                congrArg Subtype.val hb
            calc
              ∑ ℓ : Fin (bNode f j), a ℓ * Algebra.trace B F (c j * (nodeBasis f j ℓ : F))
                  = ∑ ℓ : Fin (bNode f j),
                      Algebra.trace B F (c j * (a ℓ • (nodeBasis f j ℓ : F))) := by
                    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
                    have hmul : c j * (a ℓ • (nodeBasis f j ℓ : F)) =
                        a ℓ • (c j * (nodeBasis f j ℓ : F)) := mul_smul_comm _ _ _
                    rw [hmul, map_smul, smul_eq_mul]
              _ = Algebra.trace B F (c j * ∑ ℓ : Fin (bNode f j), a ℓ • (nodeBasis f j ℓ : F)) := by
                    rw [Finset.mul_sum, map_sum]
              _ = Algebra.trace B F (c j * (ζ i * wOf f j - zOf f i j)) := by rw [hdecomp]
          simp_rw [hlin]
          rw [← map_sum]
          have hz0 : c ⬝ᵥ zOf f i = 0 :=
            (Submodule.mem_euclideanDual.mp (hzOf f i)) c hc_mem
          have hsum_id : (∑ j : ι, c j * (ζ i * wOf f j - zOf f i j)) = ζ i * (c ⬝ᵥ wOf f) := by
            calc
              ∑ j : ι, c j * (ζ i * wOf f j - zOf f i j)
                  = ∑ j : ι, (ζ i * (c j * wOf f j) - c j * zOf f i j) := by
                    refine Finset.sum_congr rfl fun j _ ↦ by ring
              _ = (∑ j : ι, ζ i * (c j * wOf f j)) - ∑ j : ι, c j * zOf f i j := by
                    rw [Finset.sum_sub_distrib]
              _ = ζ i * (c ⬝ᵥ wOf f) - c ⬝ᵥ zOf f i := by
                    rw [← Finset.mul_sum, dotProduct, dotProduct]
              _ = ζ i * (c ⬝ᵥ wOf f) := by rw [hz0, sub_zero]
          rw [hsum_id]
          rfl
        dsimp only
        rw [htrace_eq, traceEquiv.symm_apply_apply]
        have hdot_G : c ⬝ᵥ wOf f = x ⬝ᵥ (G *ᵥ wOf f) := by
          calc
            c ⬝ᵥ wOf f = ∑ j : ι, (∑ r : Fin k, G r j * x r) * wOf f j := by
                  simp [c, linearEncode_apply, dotProduct, Matrix.mulVec_apply]
            _ = ∑ j : ι, ∑ r : Fin k, x r * (G r j * wOf f j) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun r _ ↦ by ring
            _ = ∑ r : Fin k, ∑ j : ι, x r * (G r j * wOf f j) := Finset.sum_comm
            _ = x ⬝ᵥ (G *ᵥ wOf f) := by
                  simp [dotProduct, Matrix.mulVec_apply, Finset.mul_sum]
        rw [hdot_G, hwOf f, hparam_eq f x] }
  refine ⟨Φ, ?_, ?_⟩
  · rw [EvaluationScheme.hasBandwidth_iff]
    intro f
    have hbw : ((linearSchemeBandwidth B (φ (paramOf f)) : ℕ) : ℝ) ≤ b :=
      (hφ.2 (paramOf f) (hparam_mem f)).2
    have hsum : ∑ j : ι, Φ.bits f j = linearSchemeBandwidth B (φ (paramOf f)) := by
      change (∑ j : ι, bNode f j * cB) = (∑ j : ι, bNode f j) * cB
      rw [← Finset.sum_mul]
    rw [hsum]
    exact hbw
  · rw [EvaluationScheme.toleratesFailures_iff]
    intro f j hj
    change Module.finrank B (φ (paramOf f) j) * cB = 0
    rw [hI (paramOf f) (hparam_mem f) j hj, finrank_bot, zero_mul]

/-- **Proposition 5 (plain version)**: if `φ` provides a linear evaluation
scheme for `P` and a linear code with full-row-rank generator matrix `G` with bandwidth `b`, then
there exists an evaluation scheme for `linearEncode G` and `linearFunctionFamily P` with bandwidth
at most `b`. -/
theorem evaluationScheme_of_providesLinearEvaluationScheme
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [Fintype ι]
    {G : Matrix (Fin k) ι F} (hG : LinearIndependent F G.row)
    {ζ : Module.Basis τ B F} {P : Set (Fin k → F)}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ}
    (hφ : ProvidesLinearEvaluationScheme B G ζ P φ b) :
    HasEvaluationScheme (linearEncode G) (linearFunctionFamily P) b :=
  (faultTolerantEvaluationScheme_of_providesLinearEvaluationScheme (I := (∅ : Set ι)) hG hφ
    (fun _ _ _ h ↦ False.elim (Set.notMem_empty _ h))).hasEvaluationScheme

/-- **Lemma 6**: for a linear code `C ≤ ι → F` and `B`-subspaces
`V : ι → Submodule B F` with `B`-orthogonal complements `W_j = V_j^{⊥_B}`, `ζ i • w ∈ C^⊥ + Π_j V_j`
holds for every basis element `ζ i` if and only if `w ∈ (span_F (C ∩ Π_j W_j))^⊥`. -/
theorem forall_smul_mem_euclideanDual_sup_pi_iff
    {B F ι τ : Type*}
    [Field B] [Field F] [Finite F] [Algebra B F] [Fintype ι]
    (C : LinearCode F ι) (ζ : Module.Basis τ B F)
    (V : ι → Submodule B F) (w : ι → F) :
    (∀ i : τ, ζ i • w ∈ C.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V) ↔
      w ∈ (Submodule.span F ((C : Set (ι → F)) ∩
        (Submodule.pi Set.univ (fun j ↦ traceOrtho B F (V j)) : Set (ι → F)))).euclideanDual := by
  let 𝒱 : Submodule B (ι → F) := Submodule.pi Set.univ V
  let 𝒲 : Submodule B (ι → F) := Submodule.pi Set.univ (fun j ↦ traceOrtho B F (V j))
  have hW_ortho : wordTraceOrtho B F ι 𝒲 = 𝒱 := by
    simp only [𝒲, ← wordTraceOrtho_pi, wordTraceOrtho_wordTraceOrtho]
    rfl
  have hdual_eq :
      wordTraceOrtho B F ι (C.restrictScalars B ⊓ 𝒲) =
        C.euclideanDual.restrictScalars B ⊔ 𝒱 := by
    rw [wordTraceOrtho_inf, wordTraceOrtho_linearCode, hW_ortho]
  have hmem_inf : ∀ y : ι → F, y ∈ (C : Set (ι → F)) ∩ (𝒲 : Set (ι → F)) ↔
      y ∈ C.restrictScalars B ⊓ 𝒲 :=
    fun y ↦ Iff.rfl
  rw [Submodule.mem_euclideanDual_span]
  calc
    (∀ i : τ, ζ i • w ∈ C.euclideanDual.restrictScalars B ⊔ 𝒱)
        ↔ ∀ i : τ, ζ i • w ∈ wordTraceOrtho B F ι (C.restrictScalars B ⊓ 𝒲) := by
          rw [hdual_eq]
    _ ↔ ∀ i : τ, ∀ y ∈ C.restrictScalars B ⊓ 𝒲, Algebra.trace B F ((ζ i • w) ⬝ᵥ y) = 0 := by
          simp_rw [mem_wordTraceOrtho]
    _ ↔ ∀ y ∈ C.restrictScalars B ⊓ 𝒲, ∀ i : τ, Algebra.trace B F (ζ i * (w ⬝ᵥ y)) = 0 := by
          constructor
          · intro h y hy i
            have hdot : (ζ i • w) ⬝ᵥ y = ζ i * (w ⬝ᵥ y) := by
              simp [dotProduct, Finset.mul_sum, mul_assoc]
            rw [← hdot]
            exact h i y hy
          · intro h i y hy
            have hdot : (ζ i • w) ⬝ᵥ y = ζ i * (w ⬝ᵥ y) := by
              simp [dotProduct, Finset.mul_sum, mul_assoc]
            rw [hdot]
            exact h y hy i
    _ ↔ ∀ y ∈ C.restrictScalars B ⊓ 𝒲, w ⬝ᵥ y = 0 := by
          refine forall₂_congr fun y _ ↦ ?_
          exact ⟨fun h ↦ trace_basis_mul_eq_zero_imp_eq_zero ζ h,
            fun h i ↦ by rw [h, mul_zero, map_zero]⟩
    _ ↔ ∀ y ∈ (C : Set (ι → F)) ∩ (𝒲 : Set (ι → F)), y ⬝ᵥ w = 0 := by
          refine forall_congr' fun y ↦ ?_
          rw [hmem_inf]
          exact imp_congr_right fun _ ↦ by rw [dotProduct_comm]

/-- Corollary of `forall_smul_mem_euclideanDual_sup_pi_iff` specialized to `G.generatedBy`. -/
theorem isLinearEvaluationSchemeFor_iff_mem_euclideanDual_span_inter
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Field F] [Finite F] [Algebra B F] [Fintype ι]
    (G : Matrix (Fin k) ι F) (ζ : Module.Basis τ B F)
    (V : ι → Submodule B F) (w : ι → F) :
    (∀ i : τ,
        ζ i • w ∈ G.generatedBy.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V) ↔
      w ∈ (Submodule.span F ((G.generatedBy : Set (ι → F)) ∩
        (Submodule.pi Set.univ (fun j ↦ traceOrtho B F (V j)) : Set (ι → F)))).euclideanDual :=
  forall_smul_mem_euclideanDual_sup_pi_iff G.generatedBy ζ V w

end PropositionAndLemma

/-! ### Zero-Dimension Edge Case and Compiled Remarks (Remark 3, Remark 4) -/

section RemarksAndZeroDim

/-- At message dimension `k = 0`, every linear functional in `linearFunctionFamily Set.univ` is
identically zero, so any code `C : (Fin 0 → F) → (ι → F)` admits a `0`-bit evaluation scheme
tolerating arbitrary failures `I : Set ι` (`0 ≤ b`). -/
theorem hasFaultTolerantEvaluationScheme_zero_dim
    {F ι : Type*} [Field F] [Fintype ι]
    (C : (Fin 0 → F) → (ι → F)) {b : ℝ} (hb : 0 ≤ b) (I : Set ι) :
    HasFaultTolerantEvaluationScheme C (linearFunctionFamily (Set.univ : Set (Fin 0 → F))) b I := by
  rw [hasFaultTolerantEvaluationScheme_iff]
  refine ⟨hb, ⟨{
    bits := fun _ _ ↦ 0
    localEnc := fun _ _ _ ↦ Fin.elim0
    decode := fun _ _ ↦ 0
    correct := fun f x ↦ by
      obtain ⟨p, _, hf_eq⟩ := mem_linearFunctionFamily.mp f.2
      rw [hf_eq]
      simp [dotProduct]
  }, ?_, ?_⟩⟩
  · rw [EvaluationScheme.hasBandwidth_iff]
    intro _
    simpa using hb
  · rw [EvaluationScheme.toleratesFailures_iff]
    intro _ _ _
    rfl

/-- **Systematic Reed–Solomon encoder (Remark 3, `intro.tex:117-119`)**: given `k` message
coordinates `κ : ι` via an embedding `κ : Fin k ↪ ι` on distinct evaluation points `α : ι → F`,
maps each message `x : Fin k → F` to `(f(α_j))_{j : ι}` where `f ∈ F[X]` is the unique polynomial
of degree `< k` interpolating `f(α_{κ r}) = x_r` for `r : Fin k`. -/
noncomputable def systematicRSEncode {F ι : Type*} [Field F] {k : ℕ}
    (α : ι → F) (κ : Fin k ↪ ι) : (Fin k → F) →ₗ[F] (ι → F) :=
  { toFun := fun x j ↦
      (Lagrange.interpolate (Finset.univ : Finset (Fin k)) (α ∘ κ) x).eval (α j)
    map_add' := fun x y ↦ by
      ext j
      rw [Pi.add_apply, ← Polynomial.eval_add]
      congr 1
      exact LinearMap.map_add (Lagrange.interpolate Finset.univ (α ∘ κ)) x y
    map_smul' := fun c x ↦ by
      ext j
      rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Polynomial.eval_C_mul]
      congr 1
      simp [Polynomial.smul_eq_C_mul] }

/-- `systematicRSEncode α κ x` recovers `x r` at the systematic node `κ r`. -/
@[simp]
theorem systematicRSEncode_apply_node {F ι : Type*} [Field F]
    {k : ℕ} {α : ι → F} (hα : Function.Injective α) (κ : Fin k ↪ ι) (x : Fin k → F) (r : Fin k) :
    systematicRSEncode α κ x (κ r) = x r := by
  classical
  dsimp only [systematicRSEncode, LinearMap.coe_mk, AddHom.coe_mk]
  have hinj : Set.InjOn (α ∘ κ) (↑(Finset.univ : Finset (Fin k))) :=
    (hα.comp κ.injective).injOn
  exact Lagrange.eval_interpolate_at_node x hinj (Finset.mem_univ r)

/-- **Remark 3 (fault-tolerant version, `intro.tex:117-119`)**: if the `[n, 2k - 1]`
Reed–Solomon code `reedSolomonEncode α (2 * k - 1)` admits an evaluation scheme of bandwidth `b`
tolerating failures in `I` for all linear functions, then the `[n, k]` systematic Reed–Solomon code
`systematicRSEncode α κ` admits an evaluation scheme of bandwidth `b` tolerating failures in `I`
for the quadratic sum-of-squares functional `x ↦ ∑ r : Fin k, (x r) ^ 2` (by having each surviving
node locally square its stored symbol `c_j ↦ c_j^2`). -/
theorem hasFaultTolerantEvaluationScheme_sum_sq_systematicRS
    {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (κ : Fin k ↪ ι)
    {b : ℝ} {I : Set ι}
    (hRS : HasFaultTolerantEvaluationScheme (reedSolomonEncode α (2 * k - 1))
      (linearFunctionFamily Set.univ) b I) :
    HasFaultTolerantEvaluationScheme (systematicRSEncode α κ)
      ({fun x : Fin k → F ↦ ∑ r : Fin k, x r ^ 2}) b I := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [hasFaultTolerantEvaluationScheme_iff] at hRS ⊢
    refine ⟨hRS.1, ⟨{
      bits := fun _ _ ↦ 0
      localEnc := fun _ _ _ ↦ Fin.elim0
      decode := fun _ _ ↦ 0
      correct := fun f x ↦ by
        have hf := Set.mem_singleton_iff.mp f.2
        rw [hf]
        simp
    }, ?_, ?_⟩⟩
    · rw [EvaluationScheme.hasBandwidth_iff]
      intro _
      simpa using hRS.1
    · rw [EvaluationScheme.toleratesFailures_iff]
      intro _ _ _
      rfl
  · rw [hasFaultTolerantEvaluationScheme_iff] at hRS ⊢
    obtain ⟨hb, Φ, hbw, htol⟩ := hRS
    let pTarget : Fin (2 * k - 1) → F := fun m ↦ ∑ r : Fin k, (α (κ r)) ^ (m : ℕ)
    let fTarget : linearFunctionFamily (Set.univ : Set (Fin (2 * k - 1) → F)) :=
      ⟨fun g ↦ g ⬝ᵥ pTarget, mem_linearFunctionFamily.mpr ⟨pTarget, Set.mem_univ _, rfl⟩⟩
    refine ⟨hb, ⟨{
      bits := fun _ j ↦ Φ.bits fTarget j
      localEnc := fun _ j c ↦ Φ.localEnc fTarget j (c ^ 2)
      decode := fun _ msg ↦ Φ.decode fTarget msg
      correct := fun f x ↦ by
        let fx : Polynomial F := Lagrange.interpolate (Finset.univ : Finset (Fin k)) (α ∘ κ) x
        let gx : Polynomial F := fx ^ 2
        have hinj : Set.InjOn (α ∘ κ) (↑(Finset.univ : Finset (Fin k))) :=
          (hα.comp κ.injective).injOn
        have hgx_deg : gx.natDegree < 2 * k - 1 := by
          by_cases hfx0 : fx = 0
          · have hgx0 : gx = 0 := by simp [gx, hfx0]
            rw [hgx0, Polynomial.natDegree_zero]
            omega
          · have hdeg_fx : fx.degree < (Finset.univ : Finset (Fin k)).card :=
              Lagrange.degree_interpolate_lt x hinj
            rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_eq_natDegree hfx0,
              Nat.cast_lt] at hdeg_fx
            have hdeg_gx : gx.natDegree ≤ 2 * fx.natDegree := by
              dsimp only [gx]
              rw [sq]
              exact (Polynomial.natDegree_mul_le).trans (by omega)
            omega
        let gCoeff : Fin (2 * k - 1) → F := fun m ↦ gx.coeff m
        have hsq_codeword : (fun j : ι ↦ (systematicRSEncode α κ x j) ^ 2) =
            reedSolomonEncode α (2 * k - 1) gCoeff := by
          ext j
          rw [reedSolomonEncode_apply]
          have heval_gx : gx.eval (α j) = (systematicRSEncode α κ x j) ^ 2 := by
            dsimp only [gx, fx, systematicRSEncode, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Polynomial.eval_pow]
          rw [← heval_gx, Polynomial.eval_eq_sum_range' hgx_deg,
            ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ gx.coeff m * α j ^ m) (2 * k - 1)]
        have hcongr_enc : (fun j : ι ↦ Φ.localEnc fTarget j ((systematicRSEncode α κ x j) ^ 2)) =
            (fun j : ι ↦ Φ.localEnc fTarget j (reedSolomonEncode α (2 * k - 1) gCoeff j)) := by
          ext j
          rw [congrFun hsq_codeword j]
        rw [hcongr_enc, Φ.correct fTarget gCoeff]
        have hf_eq : f.1 = fun y : Fin k → F ↦ ∑ r : Fin k, y r ^ 2 := Set.mem_singleton_iff.mp f.2
        rw [hf_eq]
        dsimp only [fTarget, pTarget, gCoeff]
        calc
          gCoeff ⬝ᵥ pTarget
              = ∑ m : Fin (2 * k - 1), gx.coeff m * ∑ r : Fin k, (α (κ r)) ^ (m : ℕ) := rfl
          _ = ∑ r : Fin k, ∑ m : Fin (2 * k - 1), gx.coeff m * (α (κ r)) ^ (m : ℕ) := by
                simp_rw [Finset.mul_sum]
                exact Finset.sum_comm
          _ = ∑ r : Fin k, gx.eval (α (κ r)) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ gx.coeff m * α (κ r) ^ m) (2 * k - 1),
                  ← Polynomial.eval_eq_sum_range' hgx_deg]
          _ = ∑ r : Fin k, (x r) ^ 2 := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                dsimp only [gx, fx]
                rw [Polynomial.eval_pow]
                have hnode := systematicRSEncode_apply_node hα κ x r
                dsimp only [systematicRSEncode, LinearMap.coe_mk, AddHom.coe_mk] at hnode
                rw [hnode]
    }, ?_, ?_⟩⟩
    · rw [EvaluationScheme.hasBandwidth_iff] at hbw ⊢
      intro _
      exact hbw fTarget
    · rw [EvaluationScheme.toleratesFailures_iff] at htol ⊢
      intro _ j hj
      exact htol fTarget j hj

/-- **Remark 3 (plain version, `intro.tex:117-119`)**: non-erasure specialization of
`hasFaultTolerantEvaluationScheme_sum_sq_systematicRS`. -/
theorem hasEvaluationScheme_sum_sq_systematicRS
    {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (κ : Fin k ↪ ι)
    {b : ℝ}
    (hRS : HasEvaluationScheme (reedSolomonEncode α (2 * k - 1))
      (linearFunctionFamily Set.univ) b) :
    HasEvaluationScheme (systematicRSEncode α κ)
      ({fun x : Fin k → F ↦ ∑ r : Fin k, x r ^ 2}) b := by
  have hft : HasFaultTolerantEvaluationScheme (reedSolomonEncode α (2 * k - 1))
      (linearFunctionFamily Set.univ) b (∅ : Set ι) := by
    rw [hasEvaluationScheme_iff] at hRS
    rw [hasFaultTolerantEvaluationScheme_iff]
    obtain ⟨hb, Φ, hbw⟩ := hRS
    refine ⟨hb, Φ, hbw, ?_⟩
    rw [EvaluationScheme.toleratesFailures_iff]
    intro _ _ hj
    exact False.elim (Set.notMem_empty _ hj)
  exact (hasFaultTolerantEvaluationScheme_sum_sq_systematicRS hα κ hft).hasEvaluationScheme

/-- **Subfield batch packing (Remark 4, `intro.tex:121-129`)**: packs a batch `y : τ → Fin k → B`
of `t = |τ|` vectors over a base field `B` into a single extension-field vector `x : Fin k → F`
using a `B`-basis `ζ : Module.Basis τ B F` via `x_j = ∑ i, y_{i, j} • ζ_i`. -/
noncomputable def subfieldBatchPack {B F τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype τ]
    (ζ : Module.Basis τ B F) (y : τ → Fin k → B) : Fin k → F :=
  fun j ↦ ∑ i : τ, y i j • ζ i

/-- **Remark 4 (algebraic identity, `intro.tex:126`)**: for any coefficient vector
`c : Fin k → B` over the base field `B`, evaluating `x ↦ x ⬝ᵥ (algebraMap B F ∘ c)` on
`x = subfieldBatchPack ζ y` equals `∑ i : τ, (y i ⬝ᵥ c) • ζ i`. -/
theorem subfieldBatchPack_dotProduct {B F τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype τ]
    (ζ : Module.Basis τ B F) (y : τ → Fin k → B) (c : Fin k → B) :
    subfieldBatchPack ζ y ⬝ᵥ (fun j ↦ algebraMap B F (c j)) =
      ∑ i : τ, (y i ⬝ᵥ c) • ζ i := by
  dsimp only [subfieldBatchPack, dotProduct]
  calc
    ∑ j : Fin k, (∑ i : τ, y i j • ζ i) * algebraMap B F (c j)
        = ∑ j : Fin k, ∑ i : τ, (y i j * c j) • ζ i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          ring
    _ = ∑ i : τ, ∑ j : Fin k, (y i j * c j) • ζ i := Finset.sum_comm
    _ = ∑ i : τ, (∑ j : Fin k, y i j * c j) • ζ i := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul).symm

/-- **Remark 4 (coordinate recovery, `intro.tex:127`)**: reading off the `ζ`-coordinates
`ζ.repr` of `subfieldBatchPack ζ y ⬝ᵥ (algebraMap B F ∘ c)` recovers all `t = |τ|` base-field
linear evaluations `y i ⬝ᵥ c` simultaneously from a single `F`-evaluation. -/
@[simp]
theorem repr_subfieldBatchPack_dotProduct {B F τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype τ]
    (ζ : Module.Basis τ B F) (y : τ → Fin k → B) (c : Fin k → B) (i : τ) :
    ζ.repr (subfieldBatchPack ζ y ⬝ᵥ (fun j ↦ algebraMap B F (c j))) i = y i ⬝ᵥ c := by
  rw [subfieldBatchPack_dotProduct]
  change ζ.equivFun (∑ x : τ, (y x ⬝ᵥ c) • ζ x) i = y i ⬝ᵥ c
  rw [← ζ.equivFun_symm_apply (fun x : τ ↦ y x ⬝ᵥ c), LinearEquiv.apply_symm_apply]

/-- **Remark 4 (amortized packed evaluation scheme, `intro.tex:124-128`)**: any
fault-tolerant evaluation scheme of bandwidth `b` on `C : (Fin k → F) → (ι → F)` for `F`-linear
functions induces a fault-tolerant evaluation scheme of the same total bandwidth `b` on the packed
code `y ↦ C (subfieldBatchPack ζ y)` for the batch functional family
`{y ↦ ∑ i : τ, (y i ⬝ᵥ c) • ζ i | c : Fin k → B}` (whose single `F`-valued output determines all
`t = |τ|` base-field evaluations `y i ⬝ᵥ c` simultaneously via `ζ.repr`). -/
theorem hasFaultTolerantEvaluationScheme_subfieldBatch
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype ι] [Fintype τ]
    (ζ : Module.Basis τ B F)
    {C : (Fin k → F) → (ι → F)} {b : ℝ} {I : Set ι}
    (hC : HasFaultTolerantEvaluationScheme C (linearFunctionFamily Set.univ) b I) :
    HasFaultTolerantEvaluationScheme (fun y : τ → Fin k → B ↦ C (subfieldBatchPack ζ y))
      {f : (τ → Fin k → B) → F |
        ∃ c : Fin k → B, f = fun y ↦ ∑ i : τ, (y i ⬝ᵥ c) • ζ i} b I := by
  classical
  rw [hasFaultTolerantEvaluationScheme_iff] at hC ⊢
  obtain ⟨hb, Φ, hbw, htol⟩ := hC
  let fExtOf (c : Fin k → B) : linearFunctionFamily (Set.univ : Set (Fin k → F)) :=
    ⟨fun x ↦ x ⬝ᵥ (fun j ↦ algebraMap B F (c j)),
      mem_linearFunctionFamily.mpr ⟨fun j ↦ algebraMap B F (c j), Set.mem_univ _, rfl⟩⟩
  refine ⟨hb, ⟨{
    bits := fun f j ↦ Φ.bits (fExtOf f.2.choose) j
    localEnc := fun f j sym ↦ Φ.localEnc (fExtOf f.2.choose) j sym
    decode := fun f msg ↦ Φ.decode (fExtOf f.2.choose) msg
    correct := fun f y ↦ by
      rw [Φ.correct (fExtOf f.2.choose) (subfieldBatchPack ζ y)]
      dsimp only [fExtOf]
      rw [subfieldBatchPack_dotProduct]
      exact (congrFun f.2.choose_spec y).symm
  }, ?_, ?_⟩⟩
  · rw [EvaluationScheme.hasBandwidth_iff] at hbw ⊢
    intro f
    exact hbw (fExtOf f.2.choose)
  · rw [EvaluationScheme.toleratesFailures_iff] at htol ⊢
    intro f j hj
    exact htol (fExtOf f.2.choose) j hj

/-- **Remark 4 (simultaneous `t`-way `B`-tuple recovery, `intro.tex:124-128`)**: given
any fault-tolerant evaluation scheme of bandwidth `b` on `C : (Fin k → F) → (ι → F)` for `F`-linear
functions and any base-field coefficient vector `c : Fin k → B`, a **single** `≤ b`-bit download
tolerating failures in `I` decodes directly to the entire `t`-tuple `fun i : τ ↦ y i ⬝ᵥ c` in
`τ → B` (achieving amortized bandwidth `b / |τ|` per `B^k` evaluation). -/
theorem exists_batch_recovery_subfieldBatch
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Field F] [Algebra B F] [Fintype ι] [Fintype τ]
    (ζ : Module.Basis τ B F)
    {C : (Fin k → F) → (ι → F)} {b : ℝ} {I : Set ι}
    (hC : HasFaultTolerantEvaluationScheme C (linearFunctionFamily Set.univ) b I)
    (c : Fin k → B) :
    0 ≤ b ∧ ∃ (bits : ι → ℕ) (localEnc : ∀ j : ι, F → (Fin (bits j) → Bool))
      (batchDecode : (Fin (∑ j : ι, bits j) → Bool) → (τ → B)),
      ((∑ j : ι, bits j : ℕ) : ℝ) ≤ b ∧
      (∀ j ∈ I, bits j = 0) ∧
      ∀ y : τ → Fin k → B,
        batchDecode (bitsPiEquiv bits (fun j ↦ localEnc j (C (subfieldBatchPack ζ y) j))) =
          fun i : τ ↦ y i ⬝ᵥ c := by
  have hbatch := hasFaultTolerantEvaluationScheme_subfieldBatch ζ hC
  rw [hasFaultTolerantEvaluationScheme_iff] at hbatch
  obtain ⟨hb, Φ, hbw, htol⟩ := hbatch
  rw [EvaluationScheme.hasBandwidth_iff] at hbw
  rw [EvaluationScheme.toleratesFailures_iff] at htol
  let fBatch : {f : (τ → Fin k → B) → F |
      ∃ c' : Fin k → B, f = fun y ↦ ∑ i : τ, (y i ⬝ᵥ c') • ζ i} :=
    ⟨fun y ↦ ∑ i : τ, (y i ⬝ᵥ c) • ζ i, ⟨c, rfl⟩⟩
  refine ⟨hb, Φ.bits fBatch, Φ.localEnc fBatch, fun msg i ↦ ζ.repr (Φ.decode fBatch msg) i,
    hbw fBatch, fun j hj ↦ htol fBatch j hj, fun y ↦ ?_⟩
  ext i
  dsimp only
  rw [Φ.correct fBatch y]
  dsimp only [fBatch]
  rw [← subfieldBatchPack_dotProduct, repr_subfieldBatchPack_dotProduct]

end RemarksAndZeroDim

end Papers.arxiv_2107_11847
