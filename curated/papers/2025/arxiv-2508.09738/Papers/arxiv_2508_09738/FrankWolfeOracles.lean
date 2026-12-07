/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Faccio, Margherita Porcelli,
   Francesco Rinaldi, Martin Stoll, "Fast and Simple Multiclass Data Segmentation: An
   Eigendecomposition and Projection-Free Approach", arXiv:2508.09738,
   https://arxiv.org/abs/2508.09738, DOI: https://doi.org/10.1137/25m1787719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09738.SegmentationModel

import Mathlib.Topology.Algebra.Module.Basic

/-!
# Linear Minimization Oracles, Support Simplex, and GLMO = LMO Equivalence

Projection-free oracle foundations for penalty-based multiclass graph segmentation under standard
Lean axioms: the Linear Minimization Oracle (LMO), Frank–Wolfe duality gap and stationarity on `Σ`,
support-simplex geometry on `Optimization.stdSimplex` and the Greedy Linear Minimization Oracle
(GLMO), atom convex-hull representation, warm-start out-of-sample row invariance and sparse
neighborhood-local gradient evaluation, the Laplacian `ℓ^∞` bound `ρ^{\max}` with Gershgorin
comparison `λ_{\max}(L_s + D_ω) ≤ ρ^{\max} + d_ω^{\max}`, positivity criteria for
`ρ^{\max} + d_ω^{\max}`, and exact `GLMO = LMO` equivalence below the penalty threshold
`ε̃ = 1 / (K (ρ^{\max} + d_ω^{\max}))`.

## Main declarations

* **Oracles, stationarity & support simplex**: `lmoSet`, `mem_lmoSet_iff_exists_class`,
  `lmoSet_nonempty`, `fwGap`, `IsStationaryOnSigma`, `isStationaryOnSigma_iff_fwGap_eq_zero`,
  `rowSupport`, `rowSupport_nonempty_of_mem_stdSimplex`, `supportSimplex`,
  `toLp_mem_stdSimplex_of_mem_supportSimplex`, `fractionalNodes`, `glmoSet`, `glmoSet_nonempty`,
  `mem_glmoSet_iff_supportSimplex_min`, `glmoSet_eq_singleton_of_mem_binaryFeasibleSet` (all in
  `Papers.arxiv_2508_09738`).
* **FW/GFW sequences, warm-start invariance & sparse row locality**: `IsFwSequence`,
  `IsGfwSequence`, `fwSequence_mem_feasibleSet`, `gfwSequence_mem_feasibleSet_and_binary`,
  `fwSequence_mem_convexHull_atoms`, `gfwSequence_row_eq_of_mem_binarySimplex`,
  `gradient_penalizedEnergy_apply_eq_sum_adj`.
* **Laplacian `ℓ^∞` bound, penalty threshold `ε̃` & `GLMO = LMO`**: `laplacianInfNorm`,
  `laplacianInfNorm_add_omegaMax_pos_of_pos_omega`,
  `laplacianInfNorm_add_omegaMax_pos_of_offDiag_pos`,
  `maxEigenvalue_symNormLaplacian_add_fidelityMatrix_le_infNorm`, `gfwPenaltyThreshold`,
  `abs_gradient_binaryEnergy_apply_le`, `gradient_penalizedEnergy_strict_min_of_row_single`,
  `glmoSet_eq_lmoSet`, `glmoSet_eq_lmoSet_of_lt_threshold`.

## Source correspondence

* `main.tex` (`arXiv:2508.09738`),
  `\label{sec:projectionfreeapproaches}` (`\label{eq:linsubp}`, lines 388–461, 534–536):
  `lmoSet`, `fwGap`,
  `IsStationaryOnSigma`, `rowSupport`, `supportSimplex`, `fractionalNodes`, `glmoSet`,
  `IsFwSequence`, `IsGfwSequence`, `fwSequence_mem_convexHull_atoms`,
  `gfwSequence_row_eq_of_mem_binarySimplex`, `gradient_penalizedEnergy_apply_eq_sum_adj`.
* `main.tex` (`arXiv:2508.09738`), `\label{th:nonconvb}` (line 465)
  and Appendix D (lines 951–962): `laplacianInfNorm`,
  `laplacianInfNorm_add_omegaMax_pos_of_pos_omega`,
  `laplacianInfNorm_add_omegaMax_pos_of_offDiag_pos`,
  `maxEigenvalue_symNormLaplacian_add_fidelityMatrix_le_infNorm`, `gfwPenaltyThreshold`,
  `abs_gradient_binaryEnergy_apply_le`, `gradient_penalizedEnergy_strict_min_of_row_single`,
  `glmoSet_eq_lmoSet`, `glmoSet_eq_lmoSet_of_lt_threshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_09738

open Finset Matrix
open scoped Gradient InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. LMO, GLMO, Stationarity, Support Simplex, Convex Hull & Out-of-Sample Locality -/

private lemma sum_mul_single_one {κ : Type*} [Fintype κ] [DecidableEq κ] (g : κ → ℝ) (j : κ) :
    ∑ k : κ, g k * (Pi.single j 1 : κ → ℝ) k = g j := by
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]; simp

section OraclesAndStationarity
variable {V κ : Type*} [Fintype V] [Fintype κ]
/-- Linear Minimization Oracle set `\mathrm{LMO}_Σ(G) = \{S ∈ Σ̄ : ∀ Z ∈ Σ, ⟪G, S⟫_F ≤ ⟪G, Z⟫_F\}`
consisting of binary feasible matrices minimizing the Frobenius inner product with `G` over `Σ`. -/
def lmoSet (G : Matrix V κ ℝ) : Set (Matrix V κ ℝ) :=
  {S ∈ binaryFeasibleSet V κ | ∀ Z ∈ feasibleSet V κ, ⟪G, S⟫_ℝ ≤ ⟪G, Z⟫_ℝ}
/-- Definitional expansion of `lmoSet`. -/
theorem lmoSet_def (G : Matrix V κ ℝ) :
    lmoSet G = {S ∈ binaryFeasibleSet V κ | ∀ Z ∈ feasibleSet V κ, ⟪G, S⟫_ℝ ≤ ⟪G, Z⟫_ℝ} := by rfl
@[simp, grind =] theorem mem_lmoSet {G S : Matrix V κ ℝ} :
    S ∈ lmoSet G ↔ S ∈ binaryFeasibleSet V κ ∧ ∀ Z ∈ feasibleSet V κ, ⟪G, S⟫_ℝ ≤ ⟪G, Z⟫_ℝ := by
  rfl
/-- Every matrix returned by `lmoSet G` belongs to `binaryFeasibleSet V κ`. -/
theorem lmoSet_subset_binaryFeasibleSet (G : Matrix V κ ℝ) :
    lmoSet G ⊆ binaryFeasibleSet V κ := fun _ hS ↦ (mem_lmoSet.mp hS).1
private lemma row_dot_ge_min {g y : κ → ℝ} {m : ℝ}
    (hy : WithLp.toLp 2 y ∈ Optimization.stdSimplex κ) (hg : ∀ j, m ≤ g j) :
    m ≤ dotProduct g y := by
  have ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hy
  rw [dotProduct]
  calc m = m * ∑ j, y j := by rw [show (∑ j, y j) = 1 from hsum, mul_one]
    _ = ∑ j, m * y j := Finset.mul_sum _ _ _
    _ ≤ ∑ j, g j * y j := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hg j) (hnn j)
/-- Row-wise argmin characterization of `lmoSet G`: `S ∈ lmoSet G` iff each row `i` is a canonical
basis vector `e_{c(i)}` where `c(i)` minimizes `j ↦ G_{ij}`. -/
theorem mem_lmoSet_iff_exists_class [DecidableEq κ] {G S : Matrix V κ ℝ} :
    S ∈ lmoSet G ↔ ∃ c : V → κ, (∀ i, S i = Pi.single (c i) 1) ∧ ∀ i j, G i (c i) ≤ G i j := by
  rw [mem_lmoSet]
  refine ⟨fun ⟨hS, hmin⟩ ↦ ?_, fun ⟨c, hc, hle⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := mem_binaryFeasibleSet_iff_exists_class.mp hS
    refine ⟨c, hc, fun i j ↦ ?_⟩
    classical
    let Z : Matrix V κ ℝ :=
      Matrix.of fun i' m ↦ if i' = i then (Pi.single j 1 : κ → ℝ) m else S i' m
    have hZ : Z ∈ feasibleSet V κ := mem_feasibleSet.mpr fun i' ↦ by
      by_cases hi' : i' = i
      · subst hi'; rw [show Z i' = Pi.single j 1 by ext m; simp [Z]]
        exact toLp_single_mem_stdSimplex j
      · rw [show Z i' = S i' by ext m; simp [Z, hi']]
        exact mem_feasibleSet.mp (binaryFeasibleSet_subset_feasibleSet hS) i'
    have hineq := hmin Z hZ
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul] at hineq
    have hdiff : 0 ≤ ∑ i' : V, (∑ k : κ, G i' k * Z i' k - ∑ k : κ, G i' k * S i' k) := by
      rw [Finset.sum_sub_distrib]; linarith
    have hsub : ∑ i' : V, (∑ k : κ, G i' k * Z i' k - ∑ k : κ, G i' k * S i' k) =
        G i j - G i (c i) := by
      rw [Finset.sum_eq_single i]
      · simp_rw [show ∀ k, Z i k = (Pi.single j 1 : κ → ℝ) k from fun k ↦ by simp [Z],
          show ∀ k, S i k = (Pi.single (c i) 1 : κ → ℝ) k from fun k ↦ congrArg (· k) (hc i),
          sum_mul_single_one]
      · intro i' _ hi'; simp_rw [show ∀ k, Z i' k = S i' k from fun k ↦ by simp [Z, hi']]; ring
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    linarith
  · refine ⟨mem_binaryFeasibleSet_iff_exists_class.mpr ⟨c, hc⟩, fun Z hZ ↦ ?_⟩
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp_rw [show ∀ k, S i k = (Pi.single (c i) 1 : κ → ℝ) k from fun k ↦ congrArg (· k) (hc i),
      sum_mul_single_one]
    exact row_dot_ge_min (mem_feasibleSet.mp hZ i) (hle i)
/-- Over a nonempty class index type `κ`, `lmoSet G` is nonempty for every gradient matrix `G`. -/
theorem lmoSet_nonempty [Nonempty κ] (G : Matrix V κ ℝ) : (lmoSet G).Nonempty := by
  classical
  have hex (i : V) : ∃ j : κ, ∀ k : κ, G i j ≤ G i k := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : κ ↦ G i k)
    exact ⟨j, fun k ↦ hj ▸ Finset.inf'_le (fun m : κ ↦ G i m) (Finset.mem_univ k)⟩
  let c : V → κ := fun i ↦ (hex i).choose
  exact ⟨Matrix.of fun i ↦ Pi.single (c i) 1,
    mem_lmoSet_iff_exists_class.mpr ⟨c, fun _ ↦ rfl, fun i j ↦ (hex i).choose_spec j⟩⟩
/-- Frank–Wolfe duality gap `g = -⟪G, S - U⟫_F` associated with `G`, current iterate `U`, and atom
`S`. -/
noncomputable def fwGap (G U S : Matrix V κ ℝ) : ℝ := -⟪G, S - U⟫_ℝ
/-- Definitional expansion of `fwGap`. -/
theorem fwGap_def (G U S : Matrix V κ ℝ) : fwGap G U S = -⟪G, S - U⟫_ℝ := by rfl
/-- Nonnegativity `0 ≤ fwGap G U S` whenever `U ∈ feasibleSet V κ` and `S ∈ lmoSet G`. -/
theorem fwGap_nonneg_of_mem_lmoSet {G U S : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ)
    (hS : S ∈ lmoSet G) : 0 ≤ fwGap G U S := by
  rw [fwGap_def, inner_sub_right]; linarith [(mem_lmoSet.mp hS).2 U hU]
/-- First-order variational stationarity on `Σ`: `U ∈ Σ` and `∀ Z ∈ Σ, 0 ≤ ⟪G, Z - U⟫_F`. -/
def IsStationaryOnSigma (G U : Matrix V κ ℝ) : Prop :=
  U ∈ feasibleSet V κ ∧ ∀ Z ∈ feasibleSet V κ, 0 ≤ ⟪G, Z - U⟫_ℝ
/-- Definitional expansion of `IsStationaryOnSigma`. -/
theorem isStationaryOnSigma_def (G U : Matrix V κ ℝ) :
    IsStationaryOnSigma G U = (U ∈ feasibleSet V κ ∧ ∀ Z ∈ feasibleSet V κ, 0 ≤ ⟪G, Z - U⟫_ℝ) := by
  rfl
@[simp, grind =] theorem isStationaryOnSigma_iff {G U : Matrix V κ ℝ} :
    IsStationaryOnSigma G U ↔ U ∈ feasibleSet V κ ∧ ∀ Z ∈ feasibleSet V κ, 0 ≤ ⟪G, Z - U⟫_ℝ := by
  rfl
/-- For `U ∈ feasibleSet V κ` and `S ∈ lmoSet G`, `U` is stationary on `Σ` with respect to `G` iff
the Frank–Wolfe gap `fwGap G U S` vanishes. -/
theorem isStationaryOnSigma_iff_fwGap_eq_zero {G U S : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ)
    (hS : S ∈ lmoSet G) : IsStationaryOnSigma G U ↔ fwGap G U S = 0 := by
  rw [isStationaryOnSigma_iff, and_iff_right hU, fwGap_def]
  refine ⟨fun hstat ↦ ?_, fun hzero Z hZ ↦ ?_⟩
  · have h1 := hstat S (binaryFeasibleSet_subset_feasibleSet (lmoSet_subset_binaryFeasibleSet G hS))
    rw [inner_sub_right] at h1 ⊢; linarith [(mem_lmoSet.mp hS).2 U hU]
  · rw [inner_sub_right] at hzero ⊢; linarith [(mem_lmoSet.mp hS).2 Z hZ]
/-- Any point `U` belonging to its own linear minimization oracle `lmoSet G` is stationary
on `Σ`. -/
theorem isStationaryOnSigma_of_mem_lmoSet_self {G U : Matrix V κ ℝ} (hU : U ∈ lmoSet G) :
    IsStationaryOnSigma G U := by
  have hfeas := binaryFeasibleSet_subset_feasibleSet (lmoSet_subset_binaryFeasibleSet G hU)
  rw [isStationaryOnSigma_iff_fwGap_eq_zero hfeas hU, fwGap_def, sub_self, inner_zero_right,
    neg_zero]
end OraclesAndStationarity

section RowSupport
variable {κ : Type*}
/-- Support `\{j ∈ κ : u_j ≠ 0\}` of a class-membership row vector `u : κ → ℝ`. -/
def rowSupport (u : κ → ℝ) : Set κ := {j : κ | u j ≠ 0}
/-- Definitional expansion of `rowSupport`. -/
theorem rowSupport_def (u : κ → ℝ) : rowSupport u = {j : κ | u j ≠ 0} := by rfl
@[simp, grind =] theorem mem_rowSupport_iff {u : κ → ℝ} {j : κ} :
    j ∈ rowSupport u ↔ u j ≠ 0 := by rfl
end RowSupport

section SupportSimplexAndGLMO
variable {V κ : Type*} [Fintype κ]
/-- Support-restricted simplex `Δ̄(u)` of vectors `y : κ → ℝ` with
`WithLp.toLp 2 y ∈ Optimization.stdSimplex κ` and `y_j = 0` for all `j ∉ \mathrm{supp}(u)`. -/
def supportSimplex (u : κ → ℝ) : Set (κ → ℝ) :=
  {y | WithLp.toLp 2 y ∈ Optimization.stdSimplex κ ∧ ∀ j, j ∉ rowSupport u → y j = 0}
/-- Definitional expansion of `supportSimplex`. -/
theorem supportSimplex_def (u : κ → ℝ) :
    supportSimplex u =
      {y | WithLp.toLp 2 y ∈ Optimization.stdSimplex κ ∧ ∀ j, j ∉ rowSupport u → y j = 0} := by rfl
@[simp, grind =] theorem mem_supportSimplex {u y : κ → ℝ} :
    y ∈ supportSimplex u ↔
      WithLp.toLp 2 y ∈ Optimization.stdSimplex κ ∧ ∀ j, j ∉ rowSupport u → y j = 0 := by rfl
/-- Every vector in `supportSimplex u` maps into `Optimization.stdSimplex κ`. -/
theorem toLp_mem_stdSimplex_of_mem_supportSimplex {u y : κ → ℝ} (hy : y ∈ supportSimplex u) :
    WithLp.toLp 2 y ∈ Optimization.stdSimplex κ := (mem_supportSimplex.mp hy).1
/-- Every row whose `EuclideanSpace ℝ κ` image lies in `Optimization.stdSimplex κ` has nonempty
support. -/
theorem rowSupport_nonempty_of_mem_stdSimplex {u : κ → ℝ}
    (hu : WithLp.toLp 2 u ∈ Optimization.stdSimplex κ) : (rowSupport u).Nonempty := by
  have hsum : ∑ j : κ, u j = 1 := (Optimization.mem_stdSimplex_iff.mp hu).2
  by_contra h
  have hzero : ∀ j : κ, u j = 0 := fun j ↦ by by_contra hj; exact h ⟨j, mem_rowSupport_iff.mpr hj⟩
  linarith [Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ hzero j]
/-- Set `\mathcal{I}(U) = \{i ∈ V : U_i ∉ \{0, 1\}^κ ∩ Δ\}` of nodes whose row is fractional. -/
def fractionalNodes (U : Matrix V κ ℝ) : Set V := {i : V | U i ∉ binarySimplex κ}
/-- Definitional expansion of `fractionalNodes`. -/
theorem fractionalNodes_def (U : Matrix V κ ℝ) :
    fractionalNodes U = {i : V | U i ∉ binarySimplex κ} := by rfl
@[simp, grind =] theorem mem_fractionalNodes_iff {U : Matrix V κ ℝ} {i : V} :
    i ∈ fractionalNodes U ↔ U i ∉ binarySimplex κ := by rfl
/-- Greedy Linear Minimization Oracle set `\mathrm{GLMO}_Σ(U, G)`: on fractional rows
`i ∈ \mathcal{I}(U)` it picks a canonical basis vector `e_j` with `j ∈ \mathrm{supp}(U_i)`
minimizing `G_{ik}` over `k ∈ \mathrm{supp}(U_i)`, and on binary rows `i ∉ \mathcal{I}(U)` it
leaves `S_i = U_i` unchanged. -/
def glmoSet [DecidableEq κ] (U G : Matrix V κ ℝ) : Set (Matrix V κ ℝ) :=
  {S : Matrix V κ ℝ | ∀ i : V,
    (i ∈ fractionalNodes U → ∃ j ∈ rowSupport (U i),
      S i = Pi.single j 1 ∧ ∀ k ∈ rowSupport (U i), G i j ≤ G i k) ∧
    (i ∉ fractionalNodes U → S i = U i)}
/-- Definitional expansion of `glmoSet`. -/
theorem glmoSet_def [DecidableEq κ] (U G : Matrix V κ ℝ) :
    glmoSet U G = {S : Matrix V κ ℝ | ∀ i : V,
      (i ∈ fractionalNodes U → ∃ j ∈ rowSupport (U i),
        S i = Pi.single j 1 ∧ ∀ k ∈ rowSupport (U i), G i j ≤ G i k) ∧
      (i ∉ fractionalNodes U → S i = U i)} := by rfl
@[simp, grind =] theorem mem_glmoSet [DecidableEq κ] {U G S : Matrix V κ ℝ} :
    S ∈ glmoSet U G ↔ ∀ i : V,
      (i ∈ fractionalNodes U → ∃ j ∈ rowSupport (U i),
        S i = Pi.single j 1 ∧ ∀ k ∈ rowSupport (U i), G i j ≤ G i k) ∧
      (i ∉ fractionalNodes U → S i = U i) := by rfl
/-- Every matrix returned by `glmoSet U G` is binary feasible. -/
theorem glmoSet_subset_binaryFeasibleSet [DecidableEq κ] (U G : Matrix V κ ℝ) :
    glmoSet U G ⊆ binaryFeasibleSet V κ := fun S hS ↦ mem_binaryFeasibleSet_iff_forall_row.mpr
  fun i ↦ by
    by_cases hi : i ∈ fractionalNodes U
    · obtain ⟨j, _, hSj, _⟩ := (mem_glmoSet.mp hS i).1 hi
      exact mem_binarySimplex_iff_exists_single.mpr ⟨j, hSj⟩
    · rw [(mem_glmoSet.mp hS i).2 hi]; exact not_not.mp (mt mem_fractionalNodes_iff.mpr hi)
/-- For every feasible iterate `U ∈ feasibleSet V κ` and matrix `G`, `glmoSet U G` is nonempty. -/
theorem glmoSet_nonempty [DecidableEq κ] {U : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ)
    (G : Matrix V κ ℝ) : (glmoSet U G).Nonempty := by
  classical
  have hex (i : V) : ∃ j ∈ rowSupport (U i), ∀ k ∈ rowSupport (U i), G i j ≤ G i k := by
    let F : Finset κ := Finset.univ.filter fun k ↦ U i k ≠ 0
    have hF : F.Nonempty := by
      obtain ⟨j, hj⟩ := rowSupport_nonempty_of_mem_stdSimplex (mem_feasibleSet.mp hU i)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, mem_rowSupport_iff.mp hj⟩⟩
    obtain ⟨j, hjF, hjmin⟩ := Finset.exists_mem_eq_inf' hF (fun k : κ ↦ G i k)
    exact ⟨j, mem_rowSupport_iff.mpr (Finset.mem_filter.mp hjF).2, fun k hk ↦ hjmin ▸
      Finset.inf'_le (fun m : κ ↦ G i m)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, mem_rowSupport_iff.mp hk⟩)⟩
  let S : Matrix V κ ℝ := Matrix.of fun i m ↦
    if i ∈ fractionalNodes U then (Pi.single (hex i).choose 1 : κ → ℝ) m else U i m
  refine ⟨S, mem_glmoSet.mpr fun i ↦ ⟨fun hi ↦ ⟨(hex i).choose, (hex i).choose_spec.1, ?_,
    (hex i).choose_spec.2⟩, fun hi ↦ ?_⟩⟩ <;>
    (ext m; simp only [S, Matrix.of_apply, hi, ↓reduceIte])
/-- Support-simplex minimization characterization of `glmoSet`: for `U ∈ feasibleSet V κ`,
`S ∈ glmoSet U G` iff every row `S_i` is a binary vertex of `supportSimplex (U_i)` minimizing the
linear objective `y ↦ G_iᵀ y` over `supportSimplex (U_i)`. -/
theorem mem_glmoSet_iff_supportSimplex_min [DecidableEq κ] {U : Matrix V κ ℝ}
    (hU : U ∈ feasibleSet V κ) {G S : Matrix V κ ℝ} :
    S ∈ glmoSet U G ↔
      (∀ i, S i ∈ binarySimplex κ ∩ supportSimplex (U i)) ∧
        ∀ i, ∀ y ∈ supportSimplex (U i), dotProduct (G i) (S i) ≤ dotProduct (G i) y := by
  rw [mem_glmoSet]
  refine ⟨fun hS ↦ ⟨fun i ↦ ?_, fun i y hy ↦ ?_⟩, fun ⟨hmem, hmin⟩ i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
  · by_cases hi : i ∈ fractionalNodes U
    · obtain ⟨j, hj_supp, hSj, _⟩ := (hS i).1 hi
      refine ⟨mem_binarySimplex_iff_exists_single.mpr ⟨j, hSj⟩, mem_supportSimplex.mpr ?_⟩
      rw [hSj]; exact ⟨toLp_single_mem_stdSimplex j,
        fun m hm ↦ Pi.single_eq_of_ne (by rintro rfl; exact hm hj_supp) 1⟩
    · rw [(hS i).2 hi]
      exact ⟨not_not.mp (mt mem_fractionalNodes_iff.mpr hi), mem_supportSimplex.mpr
        ⟨mem_feasibleSet.mp hU i, fun m hm ↦ not_not.mp (mt mem_rowSupport_iff.mpr hm)⟩⟩
  · have ⟨hy_std, hy_zero⟩ := mem_supportSimplex.mp hy
    have ⟨hy_nn, hy_sum⟩ := Optimization.mem_stdSimplex_iff.mp hy_std
    by_cases hi : i ∈ fractionalNodes U
    · obtain ⟨j, _, hSj, hle⟩ := (hS i).1 hi
      rw [show dotProduct (G i) (S i) = G i j by
        rw [dotProduct, hSj]; exact sum_mul_single_one (G i) j, dotProduct]
      calc G i j = G i j * ∑ k, y k := by rw [show (∑ k, y k) = 1 from hy_sum, mul_one]
        _ = ∑ k, G i j * y k := Finset.mul_sum _ _ _
        _ ≤ ∑ k, G i k * y k := Finset.sum_le_sum fun k _ ↦ by
            by_cases hk : k ∈ rowSupport (U i)
            · exact mul_le_mul_of_nonneg_right (hle k hk) (hy_nn k)
            · rw [hy_zero k hk, mul_zero, mul_zero]
    · obtain ⟨j, hj⟩ := mem_binarySimplex_iff_exists_single.mp
        (not_not.mp (mt mem_fractionalNodes_iff.mpr hi))
      have hy_eq : y = U i := by
        ext m
        by_cases hmj : m = j
        · subst hmj
          have hsum_y : ∑ k, y k = y m := Finset.sum_eq_single m
            (fun k _ hkm ↦ hy_zero k (by rw [mem_rowSupport_iff, hj, Pi.single_eq_of_ne hkm,
              not_not]))
            (fun hm ↦ False.elim (hm (Finset.mem_univ m)))
          rw [← hsum_y, show ∑ k, y k = 1 from hy_sum, hj, Pi.single_eq_same]
        · rw [hj, Pi.single_eq_of_ne hmj]
          exact hy_zero m (by rw [mem_rowSupport_iff, hj, Pi.single_eq_of_ne hmj, not_not])
      rw [(hS i).2 hi, hy_eq]
  · obtain ⟨hbinS, hsuppS⟩ := hmem i
    obtain ⟨j, hj⟩ := mem_binarySimplex_iff_exists_single.mp hbinS
    have hj_supp : j ∈ rowSupport (U i) := by
      by_contra hj_not
      have h0 := (mem_supportSimplex.mp hsuppS).2 j hj_not
      rw [hj, Pi.single_eq_same] at h0; norm_num at h0
    refine ⟨j, hj_supp, hj, fun k hk ↦ ?_⟩
    have hyk : Pi.single k (1 : ℝ) ∈ supportSimplex (U i) :=
      mem_supportSimplex.mpr ⟨toLp_single_mem_stdSimplex k,
        fun m hm ↦ Pi.single_eq_of_ne (by rintro rfl; exact hm hk) 1⟩
    have hineq := hmin i (Pi.single k 1) hyk
    rwa [dotProduct, dotProduct, hj, sum_mul_single_one (G i) j,
      sum_mul_single_one (G i) k] at hineq
  · obtain ⟨j, hj⟩ := mem_binarySimplex_iff_exists_single.mp
      (not_not.mp (mt mem_fractionalNodes_iff.mpr hi))
    obtain ⟨hbinS, hsuppS⟩ := hmem i
    obtain ⟨l, hl⟩ := mem_binarySimplex_iff_exists_single.mp hbinS
    have hlj : l = j := by
      by_contra hne
      have h0 := (mem_supportSimplex.mp hsuppS).2 l
        (by rw [mem_rowSupport_iff, hj, Pi.single_eq_of_ne hne, not_not])
      rw [hl, Pi.single_eq_same] at h0; norm_num at h0
    rw [hl, hlj, hj]
/-- At any binary feasible partition `U ∈ binaryFeasibleSet V κ`, `glmoSet U G` is the singleton
`{U}`. -/
theorem glmoSet_eq_singleton_of_mem_binaryFeasibleSet [DecidableEq κ] {U : Matrix V κ ℝ}
    (hU : U ∈ binaryFeasibleSet V κ) (G : Matrix V κ ℝ) : glmoSet U G = {U} := by
  ext S; rw [Set.mem_singleton_iff, mem_glmoSet]
  have hnot (i : V) : i ∉ fractionalNodes U := by
    rw [mem_fractionalNodes_iff, not_not]; exact mem_binaryFeasibleSet_iff_forall_row.mp hU i
  exact ⟨fun hS ↦ by ext i m; exact congrFun ((hS i).2 (hnot i)) m,
    by rintro rfl i; exact ⟨fun hi ↦ False.elim (hnot i hi), fun _ ↦ rfl⟩⟩
end SupportSimplexAndGLMO

section SequencesAndInvariance
private lemma update_eq_convex_comb {V κ : Type*} (X Y : Matrix V κ ℝ) (a : ℝ) :
    X + a • (Y - X) = (1 - a) • X + a • Y := by
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- Classical Frank–Wolfe trajectory predicate (`U 0 ∈ Σ`, `S k ∈ \mathrm{LMO}_Σ(G k)`,
`α k ∈ (0, 1]`, `U (k + 1) = U k + α k • (S k - U k)`). -/
def IsFwSequence {V κ : Type*} [Fintype V] [Fintype κ] (G U S : ℕ → Matrix V κ ℝ) (α : ℕ → ℝ) :
    Prop :=
  U 0 ∈ feasibleSet V κ ∧ (∀ k, S k ∈ lmoSet (G k)) ∧ (∀ k, α k ∈ Set.Ioc 0 1) ∧
    ∀ k, U (k + 1) = U k + α k • (S k - U k)
/-- Definitional expansion of `IsFwSequence`. -/
theorem isFwSequence_def {V κ : Type*} [Fintype V] [Fintype κ] (G U S : ℕ → Matrix V κ ℝ)
    (α : ℕ → ℝ) : IsFwSequence G U S α =
      (U 0 ∈ feasibleSet V κ ∧ (∀ k, S k ∈ lmoSet (G k)) ∧ (∀ k, α k ∈ Set.Ioc 0 1) ∧
        ∀ k, U (k + 1) = U k + α k • (S k - U k)) := by rfl
@[simp, grind =] theorem isFwSequence_iff {V κ : Type*} [Fintype V] [Fintype κ]
    {G U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ} : IsFwSequence G U S α ↔
      U 0 ∈ feasibleSet V κ ∧ (∀ k, S k ∈ lmoSet (G k)) ∧ (∀ k, α k ∈ Set.Ioc 0 1) ∧
        ∀ k, U (k + 1) = U k + α k • (S k - U k) := by rfl
/-- Greedy Frank–Wolfe (GFW) trajectory predicate (`U 0 ∈ Σ`, `S k ∈ \mathrm{GLMO}_Σ(U k, G k)`,
`α k ∈ (0, 1]`, `U (k + 1) = U k + α k • (S k - U k)`). -/
def IsGfwSequence {V κ : Type*} [Fintype κ] [DecidableEq κ] (G U S : ℕ → Matrix V κ ℝ)
    (α : ℕ → ℝ) : Prop :=
  U 0 ∈ feasibleSet V κ ∧ (∀ k, S k ∈ glmoSet (U k) (G k)) ∧ (∀ k, α k ∈ Set.Ioc 0 1) ∧
    ∀ k, U (k + 1) = U k + α k • (S k - U k)
/-- Definitional expansion of `IsGfwSequence`. -/
theorem isGfwSequence_def {V κ : Type*} [Fintype κ] [DecidableEq κ] (G U S : ℕ → Matrix V κ ℝ)
    (α : ℕ → ℝ) : IsGfwSequence G U S α =
      (U 0 ∈ feasibleSet V κ ∧ (∀ k, S k ∈ glmoSet (U k) (G k)) ∧ (∀ k, α k ∈ Set.Ioc 0 1) ∧
        ∀ k, U (k + 1) = U k + α k • (S k - U k)) := by rfl
@[simp, grind =] theorem isGfwSequence_iff {V κ : Type*} [Fintype κ] [DecidableEq κ]
    {G U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ} : IsGfwSequence G U S α ↔
      U 0 ∈ feasibleSet V κ ∧ (∀ k, S k ∈ glmoSet (U k) (G k)) ∧ (∀ k, α k ∈ Set.Ioc 0 1) ∧
        ∀ k, U (k + 1) = U k + α k • (S k - U k) := by rfl
variable {V κ : Type*} [Fintype κ]
/-- Feasibility invariance of conditional-gradient convex-combination updates in
`feasibleSet V κ`. -/
theorem fwSequence_mem_feasibleSet {U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ}
    (hU0 : U 0 ∈ feasibleSet V κ) (hS : ∀ k, S k ∈ binaryFeasibleSet V κ)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k)) (k : ℕ) :
    U k ∈ feasibleSet V κ := by
  induction k with
  | zero => exact hU0
  | succ k ih =>
    rw [hupd k, update_eq_convex_comb]
    exact convex_feasibleSet ih (binaryFeasibleSet_subset_feasibleSet (hS k))
      (sub_nonneg.mpr (hα k).2) (hα k).1 (by ring)
/-- Every iterate of a Greedy Frank–Wolfe sequence remains in `feasibleSet V κ` and every oracle
output `S k` belongs to `binaryFeasibleSet V κ`. -/
theorem gfwSequence_mem_feasibleSet_and_binary [DecidableEq κ] {G U S : ℕ → Matrix V κ ℝ}
    {α : ℕ → ℝ} (hU0 : U 0 ∈ feasibleSet V κ) (hS : ∀ k, S k ∈ glmoSet (U k) (G k))
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k)) (k : ℕ) :
    U k ∈ feasibleSet V κ ∧ S k ∈ binaryFeasibleSet V κ :=
  have hS_bin : ∀ n, S n ∈ binaryFeasibleSet V κ :=
    fun n ↦ glmoSet_subset_binaryFeasibleSet (U n) (G n) (hS n)
  ⟨fwSequence_mem_feasibleSet hU0 hS_bin hα hupd k, hS_bin k⟩
/-- Active-set convex-hull representation: `U k` lies in the convex hull of
`{U 0} ∪ {S_0, …, S_{k-1}}`, and when `U 0 ∈ binaryFeasibleSet V κ`, `U k` lies in the convex hull
of a finite subset of `binaryFeasibleSet V κ` of cardinality at most `k + 1`. -/
theorem fwSequence_mem_convexHull_atoms {U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ}
    (hS : ∀ k, S k ∈ binaryFeasibleSet V κ) (hα : ∀ k, α k ∈ Set.Icc 0 1)
    (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k)) (k : ℕ) :
    U k ∈ convexHull ℝ ({U 0} ∪ (fun i : Fin k ↦ S i.val) '' Set.univ) ∧
      (U 0 ∈ binaryFeasibleSet V κ →
        ∃ A : Finset (Matrix V κ ℝ), (↑A : Set (Matrix V κ ℝ)) ⊆ binaryFeasibleSet V κ ∧
          A.card ≤ k + 1 ∧ U k ∈ convexHull ℝ (↑A : Set (Matrix V κ ℝ))) := by
  have hconv : U k ∈ convexHull ℝ ({U 0} ∪ (fun i : Fin k ↦ S i.val) '' Set.univ) := by
    induction k with
    | zero => exact subset_convexHull ℝ _ (Set.mem_union_left _ (Set.mem_singleton (U 0)))
    | succ k ih =>
      let T : Set (Matrix V κ ℝ) := {U 0} ∪ (fun i : Fin (k + 1) ↦ S i.val) '' Set.univ
      have hsub : {U 0} ∪ (fun i : Fin k ↦ S i.val) '' Set.univ ⊆ T := by
        rintro X (rfl | ⟨i, _, rfl⟩)
        exacts [Set.mem_union_left _ (Set.mem_singleton _),
          Set.mem_union_right _ ⟨Fin.castSucc i, trivial, rfl⟩]
      rw [hupd k, update_eq_convex_comb]
      exact (convex_convexHull ℝ T) (convexHull_mono hsub ih)
        (subset_convexHull ℝ T (Set.mem_union_right _ ⟨Fin.last k, trivial, rfl⟩))
        (sub_nonneg.mpr (hα k).2) (hα k).1 (by ring)
  refine ⟨hconv, fun hU0_bin ↦ ?_⟩
  classical
  let A : Finset (Matrix V κ ℝ) := insert (U 0) (Finset.univ.image fun i : Fin k ↦ S i.val)
  have hA_eq : (↑A : Set (Matrix V κ ℝ)) = {U 0} ∪ (fun i : Fin k ↦ S i.val) '' Set.univ := by
    ext X; simp [A]
  refine ⟨A, ?_, ?_, hA_eq ▸ hconv⟩
  · rw [hA_eq]; rintro X (rfl | ⟨i, _, rfl⟩); exacts [hU0_bin, hS i.val]
  · exact (Finset.card_insert_le _ _).trans
      ((Nat.add_le_add_right Finset.card_image_le 1).trans_eq (by simp))
/-- Warm-start out-of-sample inference invariance of GFW: any node `i` initialized with a binary
row `U 0 i ∈ binarySimplex κ` retains `U k i = U 0 i` across all GFW iterations `k`. -/
theorem gfwSequence_row_eq_of_mem_binarySimplex [DecidableEq κ] {G U S : ℕ → Matrix V κ ℝ}
    {α : ℕ → ℝ} (hS : ∀ k, S k ∈ glmoSet (U k) (G k))
    (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k))
    {i : V} (hi0 : U 0 i ∈ binarySimplex κ) (k : ℕ) : U k i = U 0 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hSi : S k i = U k i := (mem_glmoSet.mp (hS k) i).2
      (by rw [mem_fractionalNodes_iff, not_not, ih]; exact hi0)
    ext j
    have hstep := congrArg (fun M : Matrix V κ ℝ ↦ M i j) (hupd k)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hstep
    rw [hstep, congrFun hSi j, sub_self, mul_zero, add_zero, congrFun ih j]
/-- Neighborhood-local entrywise formula for `∇ E(U)_{ij}` under symmetric weights and positive
vertex degrees: row `i` of `∇ (penalizedEnergy W ε ω UHat) U` depends solely on `U i`,
`(ω i, UHat i)`, and the adjacent nodes `l ≠ i` with `W i l ≠ 0`. -/
theorem gradient_penalizedEnergy_apply_eq_sum_adj [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hd : ∀ l, 0 < vertexDegree W l)
    (ε : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) (i : V)
    [DecidablePred fun l ↦ l ≠ i ∧ W i l ≠ 0] (j : κ) :
    ∇ (penalizedEnergy W ε ω UHat) U i j =
      (1 - W i i / vertexDegree W i) * U i j -
        (∑ l ∈ Finset.univ.filter (fun l ↦ l ≠ i ∧ W i l ≠ 0),
          (W i l / (√(vertexDegree W i) * √(vertexDegree W l))) * U l j) +
        ε⁻¹ * (1 - 2 * U i j) - ω i * (UHat i j - U i j) := by
  rw [gradient_penalizedEnergy hW, Matrix.sub_apply, Matrix.add_apply, fidelityMatrix_def,
    Matrix.diagonal_mul, Matrix.sub_apply, Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), symNormLaplacian_apply_self (hd i)]
  have herase : ∑ l ∈ Finset.univ.erase i, symNormLaplacian W i l * U l j =
      -∑ l ∈ Finset.univ.erase i,
        (W i l / (√(vertexDegree W i) * √(vertexDegree W l))) * U l j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [symNormLaplacian_apply_of_ne W (Finset.ne_of_mem_erase hl).symm]; ring
  have hfilt : ∑ l ∈ Finset.univ.filter (fun l ↦ l ≠ i ∧ W i l ≠ 0),
        (W i l / (√(vertexDegree W i) * √(vertexDegree W l))) * U l j =
      ∑ l ∈ Finset.univ.erase i,
        (W i l / (√(vertexDegree W i) * √(vertexDegree W l))) * U l j := by
    refine Finset.sum_subset (fun l hl ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hl).2.1, Finset.mem_univ l⟩) fun l hl hnot ↦ ?_
    have hzero : W i l = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.ne_of_mem_erase hl, hne⟩)
    simp [hzero]
  rw [herase, hfilt]; ring
end SequencesAndInvariance

/-! ### 2. Laplacian `ℓ^∞` Bound, Penalty Threshold `ε̃`, and Exact `GLMO = LMO` Equivalence -/

section PenaltyThresholdAndEquivalence
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
/-- Row-wise `ℓ^∞` operator norm `ρ^{\max} = \max_{i ∈ V} ∑_{j ∈ V} |(L_s)_{ij}|` of
`symNormLaplacian W`. -/
noncomputable def laplacianInfNorm (W : Matrix V V ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, |symNormLaplacian W i j|
/-- Definitional expansion of `laplacianInfNorm`. -/
theorem laplacianInfNorm_def (W : Matrix V V ℝ) :
    laplacianInfNorm W =
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, |symNormLaplacian W i j| := by rfl
/-- Every row absolute-value sum of `symNormLaplacian W` is bounded above by
`laplacianInfNorm W`. -/
theorem sum_abs_symNormLaplacian_le (W : Matrix V V ℝ) (i : V) :
    ∑ j : V, |symNormLaplacian W i j| ≤ laplacianInfNorm W := by
  rw [laplacianInfNorm_def]
  exact Finset.le_sup' (fun i' : V ↦ ∑ j : V, |symNormLaplacian W i' j|) (Finset.mem_univ i)
/-- Nonnegativity `0 ≤ laplacianInfNorm W`. -/
theorem laplacianInfNorm_nonneg (W : Matrix V V ℝ) : 0 ≤ laplacianInfNorm W :=
  let ⟨i⟩ := ‹Nonempty V›
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (sum_abs_symNormLaplacian_le W i)
/-- Strict positivity `0 < laplacianInfNorm W + omegaMax ω` whenever at least one node has a
strictly positive fidelity weight `0 < ω i`. -/
theorem laplacianInfNorm_add_omegaMax_pos_of_pos_omega {W : Matrix V V ℝ} {ω : V → ℝ}
    (hω_pos : ∃ i, 0 < ω i) : 0 < laplacianInfNorm W + omegaMax ω := by
  obtain ⟨i, hi⟩ := hω_pos
  exact add_pos_of_nonneg_of_pos (laplacianInfNorm_nonneg W) (hi.trans_le (le_omegaMax ω i))
/-- Strict positivity `0 < laplacianInfNorm W + omegaMax ω` whenever vertex degrees are positive,
fidelity weights are nonnegative, and at least one off-diagonal edge weight `W i j` (`i ≠ j`) is
strictly positive. -/
theorem laplacianInfNorm_add_omegaMax_pos_of_offDiag_pos {W : Matrix V V ℝ}
    (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hW_pos : ∃ i j, i ≠ j ∧ 0 < W i j) : 0 < laplacianInfNorm W + omegaMax ω := by
  obtain ⟨i, j, hij, hWij⟩ := hW_pos
  have hentry : 0 < |symNormLaplacian W i j| := by
    rw [symNormLaplacian_apply_of_ne W hij, abs_div, abs_neg, abs_of_pos hWij,
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr (hd i)) (Real.sqrt_pos.mpr (hd j)))]
    exact div_pos hWij (mul_pos (Real.sqrt_pos.mpr (hd i)) (Real.sqrt_pos.mpr (hd j)))
  have hrow : |symNormLaplacian W i j| ≤ ∑ l : V, |symNormLaplacian W i l| :=
    Finset.single_le_sum (fun l _ ↦ abs_nonneg (symNormLaplacian W i l)) (Finset.mem_univ j)
  exact add_pos_of_pos_of_nonneg
    (hentry.trans_le (hrow.trans (sum_abs_symNormLaplacian_le W i))) (omegaMax_nonneg hω)
/-- Gershgorin / `ℓ^∞` upper bound `λ_{\max}(L_s + D_ω) ≤ ρ^{\max} + d_ω^{\max}`. -/
theorem maxEigenvalue_symNormLaplacian_add_fidelityMatrix_le_infNorm {W : Matrix V V ℝ}
    (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i)
    {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω).isHermitian.maxEigenvalue ≤
      laplacianInfNorm W + omegaMax ω := by
  let A : Matrix V V ℝ := symNormLaplacian W + fidelityMatrix ω
  let hPSD := posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω
  let hH := hPSD.isHermitian
  let k₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let j₀ : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) k₀
  let v : V → ℝ := ⇑(hH.eigenvectorBasis j₀)
  have hv_eq : A *ᵥ v = hH.maxEigenvalue • v := by
    rw [Matrix.IsHermitian.maxEigenvalue_def, ← hH.eigenvalues_apply_equivOfCardEq k₀]
    exact hH.mulVec_eigenvectorBasis j₀
  have hv_ne : ∃ i : V, v i ≠ 0 := by
    by_contra! hall
    have hnorm : ‖hH.eigenvectorBasis j₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j₀
    rw [show hH.eigenvectorBasis j₀ = 0 by ext i; exact hall i, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨iₘ, _, hiₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : V ↦ |v i|)
  have hv_le (j : V) : |v j| ≤ |v iₘ| :=
    (Finset.le_sup' (fun i : V ↦ |v i|) (Finset.mem_univ j)).trans_eq hiₘ
  have hviₘ_pos : 0 < |v iₘ| := let ⟨i₁, hi₁⟩ := hv_ne; (abs_pos.mpr hi₁).trans_le (hv_le i₁)
  have hcoord : hH.maxEigenvalue * |v iₘ| = |(A *ᵥ v) iₘ| := by
    have h1 := congrFun hv_eq iₘ; simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, abs_mul, abs_of_nonneg (maxEigenvalue_nonneg hPSD)]
  have hexp : (A *ᵥ v) iₘ = (∑ j : V, symNormLaplacian W iₘ j * v j) + ω iₘ * v iₘ := by
    rw [Matrix.add_mulVec, Pi.add_apply, fidelityMatrix_def, Matrix.mulVec_diagonal]; rfl
  have hL : |∑ j : V, symNormLaplacian W iₘ j * v j| ≤
      (∑ j : V, |symNormLaplacian W iₘ j|) * |v iₘ| := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le j) (abs_nonneg _)
  have hO : |ω iₘ * v iₘ| ≤ omegaMax ω * |v iₘ| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le_omegaMax hω iₘ) (abs_nonneg _)
  have hbound : |(A *ᵥ v) iₘ| ≤ (laplacianInfNorm W + omegaMax ω) * |v iₘ| := by
    rw [hexp]
    refine (abs_add_le _ _).trans ((add_le_add hL hO).trans ?_)
    nlinarith [sum_abs_symNormLaplacian_le W iₘ, abs_nonneg (v iₘ)]
  exact le_of_mul_le_mul_right (hcoord.trans_le hbound) hviₘ_pos
/-- Greedy Frank–Wolfe penalty threshold `ε̃ = 1 / (|κ| (ρ^{\max} + d_ω^{\max}))`. -/
noncomputable def gfwPenaltyThreshold (W : Matrix V V ℝ) (κ : Type*) [Fintype κ] (ω : V → ℝ) :
    ℝ := 1 / ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω))
/-- Definitional expansion of `gfwPenaltyThreshold`. -/
theorem gfwPenaltyThreshold_def (W : Matrix V V ℝ) (κ : Type*) [Fintype κ] (ω : V → ℝ) :
    gfwPenaltyThreshold W κ ω =
      1 / ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) := by rfl

section MatrixOracleEquivalence
variable {κ : Type*} [Fintype κ]
/-- Entrywise `ℓ^∞` bound `|(∇ Ē(U))_{ij}| ≤ ρ^{\max} + d_ω^{\max}` for
`UHat, U ∈ feasibleSet V κ`. -/
theorem abs_gradient_binaryEnergy_apply_le {W : Matrix V V ℝ} (hW : W.IsSymm)
    {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) {UHat U : Matrix V κ ℝ} (hUHat : UHat ∈ feasibleSet V κ)
    (hU : U ∈ feasibleSet V κ) (i : V) (j : κ) :
    |∇ (binaryEnergy W ω UHat) U i j| ≤ laplacianInfNorm W + omegaMax ω := by
  rw [gradient_binaryEnergy hW, Matrix.sub_apply, Matrix.mul_apply, fidelityMatrix_def,
    Matrix.diagonal_mul]
  have h1 : |∑ l : V, symNormLaplacian W i l * U l j| ≤ laplacianInfNorm W :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦ by
      rw [abs_mul, abs_of_nonneg (entry_nonneg_of_mem_feasibleSet hU l j)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (entry_le_one_of_mem_feasibleSet hU l j)).trans (sum_abs_symNormLaplacian_le W i))
  have hdiff_abs : |UHat i j - U i j| ≤ 1 := abs_le.mpr
    ⟨by
      linarith [entry_nonneg_of_mem_feasibleSet hUHat i j,
        entry_le_one_of_mem_feasibleSet hU i j],
      by
      linarith [entry_le_one_of_mem_feasibleSet hUHat i j,
        entry_nonneg_of_mem_feasibleSet hU i j]⟩
  have h2 : |ω i * (UHat i j - U i j)| ≤ omegaMax ω := by
    rw [abs_mul, abs_of_nonneg (hω i)]
    exact (mul_le_of_le_one_right (hω i) hdiff_abs).trans (le_omegaMax ω i)
  exact (abs_sub _ _).trans (add_le_add h1 h2)
omit [Nonempty V] in
private lemma grad_penalizedEnergy_eq_grad_binaryEnergy_add {W : Matrix V V ℝ} (hW : W.IsSymm)
    (ε : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) (i : V) (j : κ) :
    ∇ (penalizedEnergy W ε ω UHat) U i j =
      ∇ (binaryEnergy W ω UHat) U i j + ε⁻¹ * (1 - 2 * U i j) := by
  rw [gradient_penalizedEnergy hW, gradient_binaryEnergy hW]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  ring
/-- Below the GFW penalty threshold `ε |κ| (ρ^{\max} + d_ω^{\max}) < 1`, at any row `i` where
`U i = Pi.single c 1`, the `c`-th gradient coordinate strictly dominates every `j ≠ c`. -/
theorem gradient_penalizedEnergy_strict_min_of_row_single [DecidableEq κ] {W : Matrix V V ℝ}
    (hW : W.IsSymm) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) {UHat U : Matrix V κ ℝ}
    (hUHat : UHat ∈ feasibleSet V κ) (hU : U ∈ feasibleSet V κ) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1)
    {i : V} {c : κ} (hUi : U i = Pi.single c 1) {j : κ} (hjc : j ≠ c) :
    ∇ (penalizedEnergy W ε ω UHat) U i c < ∇ (penalizedEnergy W ε ω UHat) U i j := by
  have hK_ge1 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨c⟩ : 0 < Fintype.card κ)
  have hM_nonneg := add_nonneg (laplacianInfNorm_nonneg W) (omegaMax_nonneg hω)
  have hM_lt : ε * (laplacianInfNorm W + omegaMax ω) < 1 :=
    (by nlinarith [mul_le_mul_of_nonneg_right hK_ge1 hM_nonneg] :
      ε * (laplacianInfNorm W + omegaMax ω) ≤
        ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω))).trans_lt hε_lt
  have hinv_gt : laplacianInfNorm W + omegaMax ω < ε⁻¹ := by
    simpa [one_div] using (lt_div_iff₀' hε).mpr hM_lt
  have hbc := abs_gradient_binaryEnergy_apply_le hW hω hUHat hU i c
  have hbj := abs_gradient_binaryEnergy_apply_le hW hω hUHat hU i j
  rw [grad_penalizedEnergy_eq_grad_binaryEnergy_add hW,
    grad_penalizedEnergy_eq_grad_binaryEnergy_add hW, hUi, Pi.single_eq_same,
    Pi.single_eq_of_ne hjc]
  linarith [(abs_le.mp hbc).2, (abs_le.mp hbj).1]
/-- Exact equivalence `\mathrm{GLMO}_Σ(U, ∇ E(U)) = \mathrm{LMO}_Σ(∇ E(U))` on `feasibleSet V κ`
whenever `0 < ε` and `ε |κ| (ρ^{\max} + d_ω^{\max}) < 1`. -/
theorem glmoSet_eq_lmoSet [DecidableEq κ] {W : Matrix V V ℝ} (hW : W.IsSymm)
    {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) {UHat U : Matrix V κ ℝ} (hUHat : UHat ∈ feasibleSet V κ)
    (hU : U ∈ feasibleSet V κ) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1) :
    glmoSet U (∇ (penalizedEnergy W ε ω UHat) U) =
      lmoSet (∇ (penalizedEnergy W ε ω UHat) U) := by
  let G : Matrix V κ ℝ := ∇ (penalizedEnergy W ε ω UHat) U
  have hfrac_gap {i : V} {k l : κ} (hl_zero : U i l = 0)
      (hk_ge : 1 / (Fintype.card κ : ℝ) ≤ U i k) : G i k < G i l := by
    have hK_pos : (0 : ℝ) < (Fintype.card κ : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨l⟩)
    have hgap : laplacianInfNorm W + omegaMax ω < ε⁻¹ / (Fintype.card κ : ℝ) := by
      rw [lt_div_iff₀ hK_pos, mul_comm]; simpa [one_div] using (lt_div_iff₀' hε).mpr hε_lt
    have hbk := (abs_le.mp (abs_gradient_binaryEnergy_apply_le hW hω hUHat hU i k)).2
    have hbl := (abs_le.mp (abs_gradient_binaryEnergy_apply_le hW hω hUHat hU i l)).1
    have hpen_le : ε⁻¹ * (1 - 2 * U i k) ≤ ε⁻¹ * (1 - 2 * (1 / (Fintype.card κ : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le)
    have halg : ε⁻¹ * (1 - 2 * (1 / (Fintype.card κ : ℝ))) =
        ε⁻¹ - 2 * (ε⁻¹ / (Fintype.card κ : ℝ)) := by ring
    change ∇ (penalizedEnergy W ε ω UHat) U i k < ∇ (penalizedEnergy W ε ω UHat) U i l
    rw [grad_penalizedEnergy_eq_grad_binaryEnergy_add hW,
      grad_penalizedEnergy_eq_grad_binaryEnergy_add hW, hl_zero]
    linarith
  have hex_ge_inv_card (i : V) : ∃ k ∈ rowSupport (U i), 1 / (Fintype.card κ : ℝ) ≤ U i k := by
    obtain ⟨j₀, _⟩ := rowSupport_nonempty_of_mem_stdSimplex (mem_feasibleSet.mp hU i)
    have hK_pos : (0 : ℝ) < (Fintype.card κ : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j₀⟩)
    by_contra! hlt
    have hsum_lt : ∑ k : κ, U i k < ∑ _ : κ, (1 / (Fintype.card κ : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨j₀, Finset.mem_univ j₀⟩ fun k _ ↦ ?_
      by_cases hk : k ∈ rowSupport (U i)
      · exact hlt k hk
      · rw [mem_rowSupport_iff, not_not] at hk; rw [hk]; positivity
    have hconst : ∑ _ : κ, (1 / (Fintype.card κ : ℝ)) = 1 := by
      simp [div_eq_mul_inv, mul_inv_cancel₀ hK_pos.ne']
    linarith [row_sum_eq_one_of_mem_feasibleSet hU i]
  ext S; rw [mem_glmoSet, mem_lmoSet_iff_exists_class]
  refine ⟨fun hS ↦ ?_, fun ⟨c, hc, hmin⟩ i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := mem_binaryFeasibleSet_iff_exists_class.mp
      (glmoSet_subset_binaryFeasibleSet U G (mem_glmoSet.mpr hS))
    refine ⟨c, hc, fun i m ↦ ?_⟩
    by_cases hi : i ∈ fractionalNodes U
    · obtain ⟨j, hj_supp, hSj, hj_min⟩ := (hS i).1 hi
      have hcj : c i = j := by
        have h1 := congrArg (· j) ((hc i).symm.trans hSj); rw [Pi.single_eq_same] at h1
        by_contra hne; rw [Pi.single_eq_of_ne (Ne.symm hne)] at h1; norm_num at h1
      rw [hcj]
      by_cases hm : m ∈ rowSupport (U i)
      · exact hj_min m hm
      · rw [mem_rowSupport_iff, not_not] at hm
        obtain ⟨k, hk_supp, hk_ge⟩ := hex_ge_inv_card i
        exact (hj_min k hk_supp).trans (hfrac_gap hm hk_ge).le
    · have hUi : U i = Pi.single (c i) 1 := ((hS i).2 hi).symm.trans (hc i)
      by_cases hmc : m = c i
      · rw [hmc]
      · exact (gradient_penalizedEnergy_strict_min_of_row_single hW hω hUHat hU hε hε_lt hUi hmc).le
  · refine ⟨c i, ?_, hc i, fun k _ ↦ hmin i k⟩
    by_contra hnot; rw [mem_rowSupport_iff, not_not] at hnot
    obtain ⟨k, _, hk_ge⟩ := hex_ge_inv_card i
    linarith [hmin i k, hfrac_gap hnot hk_ge]
  · obtain ⟨j, hj⟩ := mem_binarySimplex_iff_exists_single.mp
      (not_not.mp (mt mem_fractionalNodes_iff.mpr hi))
    have hcj : c i = j := by
      by_contra hne
      linarith [hmin i j,
        gradient_penalizedEnergy_strict_min_of_row_single hW hω hUHat hU hε hε_lt hj hne]
    rw [hc i, hcj, hj]
/-- Literal penalty-threshold form of `glmoSet_eq_lmoSet` under
`0 < laplacianInfNorm W + omegaMax ω` and `0 < ε < gfwPenaltyThreshold W κ ω`. -/
theorem glmoSet_eq_lmoSet_of_lt_threshold [DecidableEq κ] {W : Matrix V V ℝ} (hW : W.IsSymm)
    {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hdenom : 0 < laplacianInfNorm W + omegaMax ω) {UHat U : Matrix V κ ℝ}
    (hUHat : UHat ∈ feasibleSet V κ) (hU : U ∈ feasibleSet V κ) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < gfwPenaltyThreshold W κ ω) :
    glmoSet U (∇ (penalizedEnergy W ε ω UHat) U) =
      lmoSet (∇ (penalizedEnergy W ε ω UHat) U) := by
  have hK_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by
    let ⟨i₀⟩ := ‹Nonempty V›
    obtain ⟨j₀, _⟩ := rowSupport_nonempty_of_mem_stdSimplex (mem_feasibleSet.mp hU i₀)
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j₀⟩)
  have hmul : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1 := by
    rwa [gfwPenaltyThreshold_def, lt_div_iff₀ (mul_pos hK_pos hdenom)] at hε_lt
  exact glmoSet_eq_lmoSet hW hω hUHat hU hε hmul
end MatrixOracleEquivalence
end PenaltyThresholdAndEquivalence

end Papers.arxiv_2508_09738
