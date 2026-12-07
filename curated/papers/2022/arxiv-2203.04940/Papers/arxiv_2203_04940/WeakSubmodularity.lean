module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Suraj Srinivas, Simon
   Lacoste-Julien, "Data-Efficient Structured Pruning via Submodular Optimization",
   arXiv:2203.04940 (v1), https://arxiv.org/abs/2203.04940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2203_04940.PruningObjectives

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Restricted Strong Convexity, Restricted Smoothness, and Weak Submodularity Bounds

Restricted strong convexity (RSC), restricted smoothness (RSM), block and singleton
submodularity-ratio lower bounds, and greedy approximation guarantees for neuron and channel
pruning objectives in `arXiv:2203.04940v1` under standard Lean axioms:

* **Restricted strong convexity and smoothness**: `IsRSC` and `IsRSM` on arbitrary pair domains
  $\Omega \subseteq \mathbb{R}^V \times \mathbb{R}^V$ with Fréchet-derivative and Riesz-gradient
  characterizations, sparse pair domains `sparsePairDomain`, least-squares regression loss
  `lsLoss` ($\|y - D w\|_2^2$) and `halfLsLoss` ($\tfrac{1}{2}\|y - D w\|_2^2$), exact Bregman
  identity `lsLoss_bregman`, and sparse-eigenvalue RSC/RSM certificates `lsLoss_isRSC`,
  `lsLoss_isRSM`, `halfLsLoss_isRSC`, and `halfLsLoss_isRSM`.
* **Block and singleton weak-submodularity proof**: normal-equation vanishing of the least-squares
  gradient on active support `gradient_lsLoss_sparseLS_apply_of_mem`, RSC marginal-gain upper
  bound `colSpanProj_sq_union_sub_le`, RSM single-block marginal-gain lower bound
  `colSpanProj_sq_union_sub_ge`, pairwise-disjoint block norm decomposition
  `sum_norm_sq_euclidRestrict_eq_channelMap`, and general regular-block ratio bound
  `elenberg_block_submodularityRatio_ge`.
* **Weak-submodularity propositions and greedy guarantees**: symmetric and asymmetric neuron and
  channel submodularity-ratio lower bounds (`submodularityRatio_pruningObj_ge`,
  `submodularityRatio_channelObj_ge`, `submodularityRatio_cnnChannelObj_ge`,
  `submodularityRatio_asymPruningObj_ge`, `submodularityRatio_asymChannelObj_ge`,
  `submodularityRatio_cnnAsymChannelObj_ge`), strict weak-submodularity corollaries under sparse
  column linear independence, and $(1 - e^{-\gamma})$ greedy pruning guarantees both in terms of
  `submodularityRatio` and in terms of explicit sparse singular-value ratios at sparsity level
  $\min(2k, |V|)$.

## Main declarations

* `Papers.arxiv_2203_04940.IsRSC`, `Papers.arxiv_2203_04940.IsRSM`,
  `Papers.arxiv_2203_04940.sparsePairDomain`, `Papers.arxiv_2203_04940.lsLoss`,
  `Papers.arxiv_2203_04940.lsLoss_isRSC`, `Papers.arxiv_2203_04940.lsLoss_isRSM`
* `Papers.arxiv_2203_04940.colSpanProj_sq_union_sub_le`,
  `Papers.arxiv_2203_04940.colSpanProj_sq_union_sub_ge`,
  `Papers.arxiv_2203_04940.elenberg_block_submodularityRatio_ge`
* `Papers.arxiv_2203_04940.submodularityRatio_pruningObj_ge`,
  `Papers.arxiv_2203_04940.isWeaklySubmodular_pruningObj`,
  `Papers.arxiv_2203_04940.submodularityRatio_channelObj_ge`,
  `Papers.arxiv_2203_04940.submodularityRatio_cnnChannelObj_ge`,
  `Papers.arxiv_2203_04940.submodularityRatio_asymPruningObj_ge`,
  `Papers.arxiv_2203_04940.submodularityRatio_asymChannelObj_ge`,
  `Papers.arxiv_2203_04940.submodularityRatio_cnnAsymChannelObj_ge`
* `Papers.arxiv_2203_04940.greedyPrune_pruningObj_approx`,
  `Papers.arxiv_2203_04940.greedyPrune_pruningObj_approx_sparseEig`,
  `Papers.arxiv_2203_04940.greedyPrune_channelObj_approx_sparseEig`,
  `Papers.arxiv_2203_04940.greedyPrune_asymPruningObj_approx_sparseEig`,
  `Papers.arxiv_2203_04940.greedyPrune_asymChannelObj_approx_sparseEig`

## Source correspondence

* `appendix-proofs.tex` (, lines 12–56): `IsRSC`, `IsRSM`,
  `sparsePairDomain`, `lsLoss`, `lsLoss_hasFDerivAt`, `lsLoss_isRSC`, `lsLoss_isRSM`,
  `colSpanProj_sq_union_sub_le`, `colSpanProj_sq_union_sub_ge`,
  `sum_norm_sq_euclidRestrict_eq_channelMap`, `elenberg_block_submodularityRatio_ge`.
* `onelayer-neurons.tex` (, , lines 27–39):
  `submodularityRatio_pruningObj_ge`, `isWeaklySubmodular_pruningObj`,
  `isWeaklySubmodular_pruningObj_of_linearIndependent`, `greedyPrune_pruningObj_approx`,
  `greedyPrune_pruningObj_approx_sparseEig`,
  `submodularityRatio_greedyPrune_pruningObj_pos_of_linearIndependent`.
* `onelayer-channels.tex` (, lines 23–36):
  `submodularityRatio_channelObj_ge`, `submodularityRatio_cnnChannelObj_ge`,
  `isWeaklySubmodular_channelObj`, `greedyPrune_channelObj_approx`,
  `greedyPrune_channelObj_approx_sparseEig`,
  `submodularityRatio_greedyPrune_channelObj_pos_of_linearIndependent`.
* `multiple-layers.tex` (, line 13) and `appendix-proofs.tex`
  (, , lines 59–68):
  `submodularityRatio_asymPruningObj_ge`, `isWeaklySubmodular_asymPruningObj`,
  `submodularityRatio_asymChannelObj_ge`, `submodularityRatio_cnnAsymChannelObj_ge`,
  `isWeaklySubmodular_asymChannelObj`, `greedyPrune_asymPruningObj_approx_sparseEig`,
  `greedyPrune_asymChannelObj_approx_sparseEig`.

## Formalization Notes

* In `appendix-proofs.tex` (`arXiv:2203.04940v1`), Proposition B.3
  (, lines 64–68) repeats the symbols $G$ and $A^\ell$ from
  Proposition 4.1 rather than the asymmetric channel objective
  $\tilde{G}$ and updated activation matrix $B^\ell$ announced in Section 5.1
  (`multiple-layers.tex`, line 13) and the preceding sentence (`appendix-proofs.tex`, line 59).
  On genuine full-rank $2 \times 2$ activation matrices (`Fin 2` channels with $1 \times 1$
  patches), `asymChannelObj_unreplaced_bound_counterexample` exhibits a concrete witness where the
  unreplaced $A$-eigenvalue ratio equals $1$ while $\gamma_{\emptyset, 2}(\tilde{G}) \le 1/2$;
  `submodularityRatio_asymChannelObj_ge` and `submodularityRatio_cnnAsymChannelObj_ge` prove the
  intended lower bound for $\tilde{G}$ in terms of $B$.
* In `appendix-proofs.tex` lines 20–22 and 32–35, the unscaled least-squares loss
  $\ell_m(w) = \|y - D w\|_2^2$ has Bregman divergence $\|D(w' - w)\|_2^2$, so its RSC/RSM
  constants are $2 \mu_k$ and $2 \nu_k$ (`lsLoss_isRSC`, `lsLoss_isRSM`), whereas the
  $\tfrac{1}{2}$-scaled loss $\tfrac{1}{2}\|y - D w\|_2^2$ from line 6 has RSC/RSM constants
  $\mu_k$ and $\nu_k$ (`halfLsLoss_isRSC`, `halfLsLoss_isRSM`); the factor of $2$ cancels in
  $\mu / \nu$ (`two_mul_sparseMinEigSq_div_two_mul_sparseMaxEigSq`).
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Restricted Strong Convexity, Restricted Smoothness, and Least-Squares Loss -/

/-- A function `ℓ : EuclideanSpace ℝ V → ℝ` satisfies `μ`-restricted strong convexity on `Ω` if
`ℓ` is differentiable and `(μ / 2) * ‖x - y‖ ^ 2 ≤ ℓ y - ℓ x - fderiv ℝ ℓ x (y - x)` on `Ω`. -/
def IsRSC {V : Type*} [Fintype V] (ℓ : EuclideanSpace ℝ V → ℝ)
    (Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)) (μ : ℝ) : Prop :=
  Differentiable ℝ ℓ ∧ ∀ x y : EuclideanSpace ℝ V, (x, y) ∈ Ω →
    μ / 2 * ‖x - y‖ ^ 2 ≤ ℓ y - ℓ x - fderiv ℝ ℓ x (y - x)

/-- Defining equivalence for `IsRSC`. -/
@[simp]
theorem isRSC_iff {V : Type*} [Fintype V] {ℓ : EuclideanSpace ℝ V → ℝ}
    {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} {μ : ℝ} :
    IsRSC ℓ Ω μ ↔ Differentiable ℝ ℓ ∧ ∀ x y : EuclideanSpace ℝ V, (x, y) ∈ Ω →
      μ / 2 * ‖x - y‖ ^ 2 ≤ ℓ y - ℓ x - fderiv ℝ ℓ x (y - x) := Iff.rfl

/-- A function `ℓ : EuclideanSpace ℝ V → ℝ` satisfies `ν`-restricted smoothness on `Ω` if `ℓ` is
differentiable and `ℓ y - ℓ x - fderiv ℝ ℓ x (y - x) ≤ (ν / 2) * ‖x - y‖ ^ 2` on `Ω`. -/
def IsRSM {V : Type*} [Fintype V] (ℓ : EuclideanSpace ℝ V → ℝ)
    (Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)) (ν : ℝ) : Prop :=
  Differentiable ℝ ℓ ∧ ∀ x y : EuclideanSpace ℝ V, (x, y) ∈ Ω →
    ℓ y - ℓ x - fderiv ℝ ℓ x (y - x) ≤ ν / 2 * ‖x - y‖ ^ 2

/-- Defining equivalence for `IsRSM`. -/
@[simp]
theorem isRSM_iff {V : Type*} [Fintype V] {ℓ : EuclideanSpace ℝ V → ℝ}
    {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} {ν : ℝ} :
    IsRSM ℓ Ω ν ↔ Differentiable ℝ ℓ ∧ ∀ x y : EuclideanSpace ℝ V, (x, y) ∈ Ω →
      ℓ y - ℓ x - fderiv ℝ ℓ x (y - x) ≤ ν / 2 * ‖x - y‖ ^ 2 := Iff.rfl

/-- Riesz-gradient formulation of `IsRSC` via `gradient ℓ`. -/
theorem isRSC_iff_gradient {V : Type*} [Fintype V] {ℓ : EuclideanSpace ℝ V → ℝ}
    {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} {μ : ℝ} :
    IsRSC ℓ Ω μ ↔ Differentiable ℝ ℓ ∧ ∀ x y : EuclideanSpace ℝ V, (x, y) ∈ Ω →
      μ / 2 * ‖x - y‖ ^ 2 ≤ ℓ y - ℓ x - ⟪gradient ℓ x, y - x⟫_ℝ := by
  simp only [isRSC_iff, inner_gradient_left]

/-- Riesz-gradient formulation of `IsRSM` via `gradient ℓ`. -/
theorem isRSM_iff_gradient {V : Type*} [Fintype V] {ℓ : EuclideanSpace ℝ V → ℝ}
    {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} {ν : ℝ} :
    IsRSM ℓ Ω ν ↔ Differentiable ℝ ℓ ∧ ∀ x y : EuclideanSpace ℝ V, (x, y) ∈ Ω →
      ℓ y - ℓ x - ⟪gradient ℓ x, y - x⟫_ℝ ≤ ν / 2 * ‖x - y‖ ^ 2 := by
  simp only [isRSM_iff, inner_gradient_left]

/-- Inner-product characterization of `IsRSC` when `ℓ` admits gradient `grad` everywhere. -/
theorem isRSC_iff_of_hasGradientAt {V : Type*} [Fintype V] {ℓ : EuclideanSpace ℝ V → ℝ}
    {grad : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hgrad : ∀ x, HasGradientAt ℓ (grad x) x)
    {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} {μ : ℝ} :
    IsRSC ℓ Ω μ ↔ ∀ x y : EuclideanSpace ℝ V, (x, y) ∈ Ω →
      μ / 2 * ‖x - y‖ ^ 2 ≤ ℓ y - ℓ x - ⟪grad x, y - x⟫_ℝ := by
  rw [isRSC_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ ⟨fun x ↦ (hgrad x).differentiableAt, fun x y hxy ↦ ?_⟩⟩
  · simpa [(hgrad x).fderiv_apply] using h.2 x y hxy
  · simpa [(hgrad x).fderiv_apply] using h x y hxy

/-- Inner-product characterization of `IsRSM` when `ℓ` admits gradient `grad` everywhere. -/
theorem isRSM_iff_of_hasGradientAt {V : Type*} [Fintype V] {ℓ : EuclideanSpace ℝ V → ℝ}
    {grad : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hgrad : ∀ x, HasGradientAt ℓ (grad x) x)
    {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} {ν : ℝ} :
    IsRSM ℓ Ω ν ↔ ∀ x y : EuclideanSpace ℝ V, (x, y) ∈ Ω →
      ℓ y - ℓ x - ⟪grad x, y - x⟫_ℝ ≤ ν / 2 * ‖x - y‖ ^ 2 := by
  rw [isRSM_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ ⟨fun x ↦ (hgrad x).differentiableAt, fun x y hxy ↦ ?_⟩⟩
  · simpa [(hgrad x).fderiv_apply] using h.2 x y hxy
  · simpa [(hgrad x).fderiv_apply] using h x y hxy

/-- Monotonicity of `IsRSC` under shrinking `Ω` and decreasing `μ`. -/
theorem IsRSC.mono {V : Type*} [Fintype V] {ℓ : EuclideanSpace ℝ V → ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} {μ₁ μ₂ : ℝ}
    (h : IsRSC ℓ Ω₂ μ₂) (hΩ : Ω₁ ⊆ Ω₂) (hμ : μ₁ ≤ μ₂) : IsRSC ℓ Ω₁ μ₁ := by
  rw [isRSC_iff] at h ⊢
  exact ⟨h.1, fun x y hxy ↦
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x - y‖)).trans (h.2 x y (hΩ hxy))⟩

/-- Monotonicity of `IsRSM` under shrinking `Ω` and increasing `ν`. -/
theorem IsRSM.mono {V : Type*} [Fintype V] {ℓ : EuclideanSpace ℝ V → ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} {ν₁ ν₂ : ℝ}
    (h : IsRSM ℓ Ω₂ ν₁) (hΩ : Ω₁ ⊆ Ω₂) (hν : ν₁ ≤ ν₂) : IsRSM ℓ Ω₁ ν₂ := by
  rw [isRSM_iff] at h ⊢
  exact ⟨h.1, fun x y hxy ↦ (h.2 x y (hΩ hxy)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x - y‖))⟩

/-- Sparse pair domain `{(x, y) | ‖x‖₀ ≤ k ∧ ‖y‖₀ ≤ k ∧ ‖x - y‖₀ ≤ k}` on `EuclideanSpace ℝ V`. -/
def sparsePairDomain (V : Type*) [Fintype V] (k : ℕ) :
    Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V) :=
  {p | p.1.l0Norm ≤ k ∧ p.2.l0Norm ≤ k ∧ (p.1 - p.2).l0Norm ≤ k}

/-- Membership equivalence for `sparsePairDomain`. -/
@[simp]
theorem mem_sparsePairDomain_iff {V : Type*} [Fintype V] {k : ℕ}
    {p : EuclideanSpace ℝ V × EuclideanSpace ℝ V} :
    p ∈ sparsePairDomain V k ↔
      p.1.l0Norm ≤ k ∧ p.2.l0Norm ≤ k ∧ (p.1 - p.2).l0Norm ≤ k := Iff.rfl

/-- Monotonicity of `sparsePairDomain V k` in `k`. -/
theorem sparsePairDomain_mono {V : Type*} [Fintype V] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sparsePairDomain V k₁ ⊆ sparsePairDomain V k₂ := fun _ hxy ↦ by
  rw [mem_sparsePairDomain_iff] at hxy ⊢
  exact ⟨hxy.1.trans hk, hxy.2.1.trans hk, hxy.2.2.trans hk⟩

/-- Two vectors supported inside a common finset `T` of size `≤ k` lie in
`sparsePairDomain V k`. -/
theorem mem_sparsePairDomain_of_supp_subset {V : Type*} [Fintype V] {k : ℕ} {T : Finset V}
    (hTk : T.card ≤ k) {x y : EuclideanSpace ℝ V}
    (hx : ∀ j ∉ T, x j = 0) (hy : ∀ j ∉ T, y j = 0) :
    (x, y) ∈ sparsePairDomain V k := by
  have hbound : ∀ u : EuclideanSpace ℝ V, (∀ j ∉ T, u j = 0) → u.l0Norm ≤ k := fun u hu ↦ by
    rw [← card_vecSupp_eq_l0Norm]
    exact (Finset.card_le_card (vecSupp_subset_iff.mpr hu)).trans hTk
  exact mem_sparsePairDomain_iff.mpr ⟨hbound x hx, hbound y hy,
    hbound (x - y) fun j hj ↦ by simp [hx j hj, hy j hj]⟩

/-- Squared Euclidean least-squares regression loss `ℓ(w) = ‖y - D w‖₂²`. -/
@[expose] noncomputable def lsLoss {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ V) : ℝ :=
  ‖y - matVecLin D w‖ ^ 2

/-- Unapplied function identity for `lsLoss`. -/
theorem lsLoss_def {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) :
    lsLoss D y = fun w ↦ ‖y - matVecLin D w‖ ^ 2 := by rfl

/-- Pointwise evaluation of `lsLoss`. -/
@[simp]
theorem lsLoss_apply {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ V) :
    lsLoss D y w = ‖y - matVecLin D w‖ ^ 2 := by rfl

/-- At `w = 0`, `lsLoss D y 0` equals `‖y‖ ^ 2`. -/
theorem lsLoss_zero {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) : lsLoss D y 0 = ‖y‖ ^ 2 := by
  simp [lsLoss_apply]

/-- Evaluating `lsLoss D y` at `sparseLS D S y` yields `‖colSpanRes D S y‖ ^ 2`. -/
theorem lsLoss_sparseLS {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (S : Finset V) (y : EuclideanSpace ℝ N) :
    lsLoss D y (sparseLS D S y) = ‖colSpanRes D S y‖ ^ 2 := by
  rw [lsLoss_apply, matVecLin_sparseLS, colSpanRes_def]

/-- Fréchet derivative of `lsLoss D y` at `x`: the dual of `2 • Dᵀ (D x - y)`. -/
theorem lsLoss_hasFDerivAt {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (x : EuclideanSpace ℝ V) :
    HasFDerivAt (lsLoss D y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)
        ((2 : ℝ) • matVecLin Dᵀ (matVecLin D x - y))) x := by
  let L : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ N := (matVecLin D).toContinuousLinearMap
  have hsub : HasFDerivAt (fun w ↦ y - matVecLin D w) (0 - L) x :=
    (hasFDerivAt_const y x).sub L.hasFDerivAt
  have hsq : HasFDerivAt (lsLoss D y) (2 • (innerSL ℝ (y - matVecLin D x)).comp (0 - L)) x := by
    rw [lsLoss_def]; exact hsub.norm_sq
  refine hsq.congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, zero_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  change (2 : ℕ) • ⟪y - matVecLin D x, 0 - matVecLin D h⟫_ℝ =
    ⟪(2 : ℝ) • matVecLin Dᵀ (matVecLin D x - y), h⟫_ℝ
  rw [nsmul_eq_mul, Nat.cast_ofNat, zero_sub, inner_neg_right, real_inner_smul_left]
  congr 1
  rw [real_inner_comm (matVecLin D h) (y - matVecLin D x), inner_matVecLin_left,
    real_inner_comm (matVecLin Dᵀ _) h, ← inner_neg_left, ← map_neg, neg_sub]

/-- Riesz gradient of `lsLoss D y` at `x` equals `2 • Dᵀ (D x - y)`. -/
theorem lsLoss_hasGradientAt {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (x : EuclideanSpace ℝ V) :
    HasGradientAt (lsLoss D y) ((2 : ℝ) • matVecLin Dᵀ (matVecLin D x - y)) x :=
  lsLoss_hasFDerivAt D y x

/-- Global differentiability of `lsLoss D y`. -/
theorem differentiable_lsLoss {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) : Differentiable ℝ (lsLoss D y) :=
  fun x ↦ (lsLoss_hasFDerivAt D y x).differentiableAt

/-- Explicit formula for `fderiv ℝ (lsLoss D y) x h`. -/
theorem fderiv_lsLoss_apply {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (x h : EuclideanSpace ℝ V) :
    fderiv ℝ (lsLoss D y) x h = 2 * ⟪matVecLin Dᵀ (matVecLin D x - y), h⟫_ℝ := by
  rw [(lsLoss_hasGradientAt D y x).fderiv_apply, real_inner_smul_left]

/-- Explicit formula for `gradient (lsLoss D y) x`. -/
theorem gradient_lsLoss {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (x : EuclideanSpace ℝ V) :
    gradient (lsLoss D y) x = (2 : ℝ) • matVecLin Dᵀ (matVecLin D x - y) :=
  (lsLoss_hasGradientAt D y x).gradient

/-- Exact quadratic Bregman identity for `lsLoss D y`. -/
theorem lsLoss_bregman {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (x w : EuclideanSpace ℝ V) :
    lsLoss D y w - lsLoss D y x - fderiv ℝ (lsLoss D y) x (w - x) =
      ‖matVecLin D (x - w)‖ ^ 2 := by
  rw [lsLoss_apply, lsLoss_apply, fderiv_lsLoss_apply]
  have hsplit : y - matVecLin D w = (y - matVecLin D x) + matVecLin D (x - w) := by
    rw [map_sub]; abel
  have hinner : ⟪y - matVecLin D x, matVecLin D (x - w)⟫_ℝ =
      ⟪matVecLin Dᵀ (matVecLin D x - y), w - x⟫_ℝ := by
    rw [real_inner_comm, inner_matVecLin_left, real_inner_comm]
    have h1 : y - matVecLin D x = -(matVecLin D x - y) := by abel
    have h2 : x - w = -(w - x) := by abel
    rw [h1, h2, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hsplit, norm_add_sq_real, hinner]; ring

/-- `lsLoss D y` satisfies `(2 * sparseMinEigSq D k)`-RSC on `sparsePairDomain V k`. -/
theorem lsLoss_isRSC {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (k : ℕ) :
    IsRSC (lsLoss D y) (sparsePairDomain V k) (2 * sparseMinEigSq D k) := by
  rw [isRSC_iff]
  refine ⟨differentiable_lsLoss D y, fun x w hxw ↦ ?_⟩
  rw [lsLoss_bregman]
  linarith [sparseMinEigSq_mul_norm_sq_le D (mem_sparsePairDomain_iff.mp hxw).2.2]

/-- For nonempty `V` and `1 ≤ k`, `lsLoss D y` satisfies `(2 * sparseMaxEigSq D k)`-RSM on
`sparsePairDomain V k`. -/
theorem lsLoss_isRSM {N V : Type*} [Fintype N] [Fintype V] [Nonempty V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) {k : ℕ} (hk : 1 ≤ k) :
    IsRSM (lsLoss D y) (sparsePairDomain V k) (2 * sparseMaxEigSq D k) := by
  rw [isRSM_iff]
  refine ⟨differentiable_lsLoss D y, fun x w hxw ↦ ?_⟩
  rw [lsLoss_bregman]
  linarith [norm_sq_le_sparseMaxEigSq_mul_norm_sq D hk (mem_sparsePairDomain_iff.mp hxw).2.2]

/-- Half-scaled least-squares regression loss `(1 / 2) * ‖y - D w‖₂²`. -/
@[expose] noncomputable def halfLsLoss {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ V) : ℝ :=
  (1 / 2 : ℝ) * lsLoss D y w

/-- Unapplied function identity for `halfLsLoss`. -/
theorem halfLsLoss_def {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) :
    halfLsLoss D y = fun w ↦ (1 / 2 : ℝ) * lsLoss D y w := by rfl

/-- Pointwise evaluation of `halfLsLoss`. -/
@[simp]
theorem halfLsLoss_apply {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ V) :
    halfLsLoss D y w = (1 / 2 : ℝ) * lsLoss D y w := by rfl

private theorem halfLsLoss_fderiv_apply {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (x h : EuclideanSpace ℝ V) :
    fderiv ℝ (halfLsLoss D y) x h = (1 / 2 : ℝ) * fderiv ℝ (lsLoss D y) x h := by
  have hd : HasFDerivAt (halfLsLoss D y)
      ((1 / 2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)
        ((2 : ℝ) • matVecLin Dᵀ (matVecLin D x - y))) x := by
    rw [halfLsLoss_def]; simpa using (lsLoss_hasFDerivAt D y x).const_mul (1 / 2 : ℝ)
  rw [hd.fderiv, (lsLoss_hasFDerivAt D y x).fderiv, smul_apply, smul_eq_mul]

/-- `halfLsLoss D y` satisfies `sparseMinEigSq D k`-RSC on `sparsePairDomain V k`. -/
theorem halfLsLoss_isRSC {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) (k : ℕ) :
    IsRSC (halfLsLoss D y) (sparsePairDomain V k) (sparseMinEigSq D k) := by
  rw [isRSC_iff]
  refine ⟨by rw [halfLsLoss_def]; exact (differentiable_lsLoss D y).const_mul _, fun x w hxw ↦ ?_⟩
  rw [halfLsLoss_apply, halfLsLoss_apply, halfLsLoss_fderiv_apply]
  linarith [lsLoss_bregman D y x w,
    sparseMinEigSq_mul_norm_sq_le D (mem_sparsePairDomain_iff.mp hxw).2.2]

/-- For nonempty `V` and `1 ≤ k`, `halfLsLoss D y` satisfies `sparseMaxEigSq D k`-RSM on
`sparsePairDomain V k`. -/
theorem halfLsLoss_isRSM {N V : Type*} [Fintype N] [Fintype V] [Nonempty V]
    (D : Matrix N V ℝ) (y : EuclideanSpace ℝ N) {k : ℕ} (hk : 1 ≤ k) :
    IsRSM (halfLsLoss D y) (sparsePairDomain V k) (sparseMaxEigSq D k) := by
  rw [isRSM_iff]
  refine ⟨by rw [halfLsLoss_def]; exact (differentiable_lsLoss D y).const_mul _, fun x w hxw ↦ ?_⟩
  rw [halfLsLoss_apply, halfLsLoss_apply, halfLsLoss_fderiv_apply]
  linarith [lsLoss_bregman D y x w,
    norm_sq_le_sparseMaxEigSq_mul_norm_sq D hk (mem_sparsePairDomain_iff.mp hxw).2.2]

/-- The factor `2` in the RSC and RSM parameters of `lsLoss` cancels in their ratio. -/
theorem two_mul_sparseMinEigSq_div_two_mul_sparseMaxEigSq {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (k₁ k₂ : ℕ) :
    (2 * sparseMinEigSq D k₁) / (2 * sparseMaxEigSq D k₂) =
      sparseMinEigSq D k₁ / sparseMaxEigSq D k₂ :=
  mul_div_mul_left _ _ two_ne_zero

/-! ### 2. Block and Singleton Weak-Submodularity Bounds via RSC and RSM -/

/-- Marginal gain in squared projection norm equals the reduction in `lsLoss` between sparse
least-squares minimizers. -/
theorem proj_sq_gain_eq_lsLoss_sub {N V' : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    (B : Matrix N V' ℝ) (L' S' : Finset V') (y : EuclideanSpace ℝ N) :
    ‖colSpanProj B (S' ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2 =
      lsLoss B y (sparseLS B L' y) - lsLoss B y (sparseLS B (S' ∪ L') y) := by
  rw [lsLoss_sparseLS, lsLoss_sparseLS]
  linarith [norm_sq_eq_colSpanProj_add_colSpanRes B (S' ∪ L') y,
    norm_sq_eq_colSpanProj_add_colSpanRes B L' y]

/-- Coordinate `j` of `matVecLin Bᵀ v` equals `⟪colVec B j, v⟫_ℝ`. -/
theorem matVecLin_transpose_apply {N V' : Type*} [Fintype N]
    (B : Matrix N V' ℝ) (v : EuclideanSpace ℝ N) (j : V') :
    matVecLin Bᵀ v j = ⟪colVec B j, v⟫_ℝ := by
  simp only [matVecLin_apply_apply, Matrix.transpose_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, colVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Residual form of the least-squares gradient at `sparseLS B L' y`. -/
theorem gradient_lsLoss_sparseLS_eq {N V' : Type*} [Fintype N] [Fintype V']
    (B : Matrix N V' ℝ) (L' : Finset V') (y : EuclideanSpace ℝ N) :
    gradient (lsLoss B y) (sparseLS B L' y) = -(2 : ℝ) • matVecLin Bᵀ (colSpanRes B L' y) := by
  rw [gradient_lsLoss, matVecLin_sparseLS]
  have hsub : colSpanProj B L' y - y = -colSpanRes B L' y := by rw [colSpanRes_def, neg_sub]
  rw [hsub, map_neg, smul_neg, neg_smul]

/-- Normal-equation vanishing: `gradient (lsLoss B y) (sparseLS B L' y)` vanishes on `L'`. -/
theorem gradient_lsLoss_sparseLS_apply_of_mem {N V' : Type*} [Fintype N] [Fintype V']
    (B : Matrix N V' ℝ) {L' : Finset V'} {j : V'} (hj : j ∈ L') (y : EuclideanSpace ℝ N) :
    gradient (lsLoss B y) (sparseLS B L' y) j = 0 := by
  rw [gradient_lsLoss_sparseLS_eq, PiLp.smul_apply, matVecLin_transpose_apply,
    inner_colVec_colSpanRes_eq_zero B hj y, smul_zero]

/-- Inner product of `g` with `euclidRestrict S' g` equals `‖euclidRestrict S' g‖ ^ 2`. -/
theorem inner_euclidRestrict_self {V' : Type*} [Fintype V']
    (S' : Finset V') (g : EuclideanSpace ℝ V') :
    ⟪g, euclidRestrict S' g⟫_ℝ = ‖euclidRestrict S' g‖ ^ 2 := by
  classical
  rw [PiLp.inner_apply, norm_sq_euclidRestrict]
  simp only [RCLike.inner_apply, conj_trivial, euclidRestrict_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S')]
  have h1 : Finset.univ.filter (· ∈ S') = S' := by ext j; simp
  have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S'),
      (if j ∈ S' then g j else 0) * g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [h2, add_zero, h1]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hj, sq]

/-- Pairwise disjoint blocks decompose `‖euclidRestrict (channelMap block S) g‖ ^ 2` into the sum
of squared block norms. -/
theorem sum_norm_sq_euclidRestrict_eq_channelMap {V V' : Type*} [Fintype V'] [DecidableEq V']
    {block : V → Finset V'} (hdisj : (Set.univ : Set V).PairwiseDisjoint block)
    (S : Finset V) (g : EuclideanSpace ℝ V') :
    ∑ i ∈ S, ‖euclidRestrict (block i) g‖ ^ 2 =
      ‖euclidRestrict (channelMap block S) g‖ ^ 2 := by
  symm
  rw [norm_sq_euclidRestrict, channelMap_def, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ (norm_sq_euclidRestrict (block i) g).symm
  · exact fun _ _ _ _ hne ↦ hdisj (Set.mem_univ _) (Set.mem_univ _) hne

private theorem two_mul_rsc_mul_colSpanProj_sq_sub_le {N V' : Type*} [Fintype N] [Fintype V']
    [DecidableEq V'] (B : Matrix N V' ℝ) {L' S' : Finset V'} {m : ℕ}
    (hcard : (S' ∪ L').card ≤ m) (y : EuclideanSpace ℝ N) :
    2 * (2 * sparseMinEigSq B m) *
        (‖colSpanProj B (S' ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2) ≤
      ‖euclidRestrict S' (gradient (lsLoss B y) (sparseLS B L' y))‖ ^ 2 := by
  set xL := sparseLS B L' y
  set xSL := sparseLS B (S' ∪ L') y
  set g := gradient (lsLoss B y) xL
  set μ := 2 * sparseMinEigSq B m
  have hxL_supp : ∀ j ∉ S' ∪ L', xL j = 0 := fun j hj ↦
    sparseLS_apply_of_notMem B y fun hjL ↦ hj (Finset.mem_union_right S' hjL)
  have hxSL_supp : ∀ j ∉ S' ∪ L', xSL j = 0 := fun j hj ↦ sparseLS_apply_of_notMem B y hj
  have hrsc := ((isRSC_iff_gradient.mp (lsLoss_isRSC B y m)).2) xL xSL
    (mem_sparsePairDomain_of_supp_subset hcard hxL_supp hxSL_supp)
  have hgrad_restrict : ⟪g, xSL - xL⟫_ℝ = ⟪euclidRestrict S' g, xSL - xL⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, euclidRestrict_apply]
    by_cases hjS : j ∈ S'
    · simp [hjS]
    · simp only [hjS, ↓reduceIte]
      by_cases hjL : j ∈ L'
      · have hg0 : g j = 0 := gradient_lsLoss_sparseLS_apply_of_mem B hjL y
        simp [hg0]
      · have hjSL : j ∉ S' ∪ L' := by simp [hjS, hjL]
        have hx0 : (xSL - xL) j = 0 := by simp [hxSL_supp j hjSL, hxL_supp j hjSL]
        simp [hx0]
  have hμ_nonneg : 0 ≤ μ := mul_nonneg zero_le_two (sparseMinEigSq_nonneg B m)
  have hnorm_symm : ‖xL - xSL‖ ^ 2 = ‖xSL - xL‖ ^ 2 := by rw [norm_sub_rev]
  have hquad : 0 ≤ ‖μ • (xSL - xL) + euclidRestrict S' g‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hμ_nonneg, mul_pow,
    real_inner_smul_left, real_inner_comm (euclidRestrict S' g)] at hquad
  rw [proj_sq_gain_eq_lsLoss_sub]
  have h1 : lsLoss B y xL - lsLoss B y xSL ≤
      -⟪euclidRestrict S' g, xSL - xL⟫_ℝ - μ / 2 * ‖xSL - xL‖ ^ 2 := by
    rw [← hgrad_restrict, ← hnorm_symm]
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * μ by linarith)
  linarith

/-- RSC marginal-gain upper bound: for `(S' ∪ L').card ≤ m` and `μ = 2 * sparseMinEigSq B m > 0`,
`‖proj_{S' ∪ L'} y‖₂² - ‖proj_{L'} y‖₂² ≤ ‖[∇ℓ(x^{L'})]_{S'}‖₂² / (2 μ)`. -/
theorem colSpanProj_sq_union_sub_le {N V' : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    (B : Matrix N V' ℝ) {L' S' : Finset V'} {m : ℕ} (hcard : (S' ∪ L').card ≤ m)
    (hμ : 0 < 2 * sparseMinEigSq B m) (y : EuclideanSpace ℝ N) :
    ‖colSpanProj B (S' ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2 ≤
      ‖euclidRestrict S' (gradient (lsLoss B y) (sparseLS B L' y))‖ ^ 2 /
        (2 * (2 * sparseMinEigSq B m)) := by
  rw [le_div_iff₀ (mul_pos zero_lt_two hμ), mul_comm]
  exact two_mul_rsc_mul_colSpanProj_sq_sub_le B hcard y

/-- RSM single-block marginal-gain lower bound: for `[Nonempty V']`, `1 ≤ m`,
`(I' ∪ L').card ≤ m`, and `ν = 2 * sparseMaxEigSq B m > 0`, evaluating
`x^{L'} - (1 / ν) • [∇ℓ(x^{L'})]_{I'}` yields
`‖[∇ℓ(x^{L'})]_{I'}‖₂² / (2 ν) ≤ ‖proj_{I' ∪ L'} y‖₂² - ‖proj_{L'} y‖₂²`. -/
theorem colSpanProj_sq_union_sub_ge {N V' : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    [Nonempty V'] (B : Matrix N V' ℝ) {L' I' : Finset V'} {m : ℕ} (hm : 1 ≤ m)
    (hcard : (I' ∪ L').card ≤ m) (hν : 0 < 2 * sparseMaxEigSq B m) (y : EuclideanSpace ℝ N) :
    ‖euclidRestrict I' (gradient (lsLoss B y) (sparseLS B L' y))‖ ^ 2 /
        (2 * (2 * sparseMaxEigSq B m)) ≤
      ‖colSpanProj B (I' ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2 := by
  set xL := sparseLS B L' y
  set g := gradient (lsLoss B y) xL
  set ν := 2 * sparseMaxEigSq B m
  let z : EuclideanSpace ℝ V' := xL - (1 / ν) • euclidRestrict I' g
  have hxL_supp : ∀ j ∉ I' ∪ L', xL j = 0 := fun j hj ↦
    sparseLS_apply_of_notMem B y fun hjL ↦ hj (Finset.mem_union_right I' hjL)
  have hz_supp : ∀ j ∉ I' ∪ L', z j = 0 := fun j hj ↦ by
    simp [z, hxL_supp j hj, show j ∉ I' from fun hjI ↦ hj (Finset.mem_union_left L' hjI)]
  have hmin : lsLoss B y (sparseLS B (I' ∪ L') y) ≤ lsLoss B y z :=
    (isSparseLSMinimizer_iff.mp (sparseLS_isSparseLSMinimizer B (I' ∪ L') y)).2 z hz_supp
  have hrsm := ((isRSM_iff_gradient.mp (lsLoss_isRSM B y hm)).2) xL z
    (mem_sparsePairDomain_of_supp_subset hcard hxL_supp hz_supp)
  have hinner : ⟪g, z - xL⟫_ℝ = -(1 / ν) * ‖euclidRestrict I' g‖ ^ 2 := by
    rw [show z - xL = -((1 / ν) • euclidRestrict I' g) by simp [z], inner_neg_right,
      real_inner_smul_right, inner_euclidRestrict_self]; ring
  have hν0 : ν ≠ 0 := hν.ne'
  have hnorm : ν / 2 * ‖xL - z‖ ^ 2 = ‖euclidRestrict I' g‖ ^ 2 / (2 * ν) := by
    rw [show xL - z = (1 / ν) • euclidRestrict I' g by simp [z], norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hν.le), mul_pow]
    field_simp [hν0]
  have hhalf : (1 / ν) * ‖euclidRestrict I' g‖ ^ 2 - ‖euclidRestrict I' g‖ ^ 2 / (2 * ν) =
      ‖euclidRestrict I' g‖ ^ 2 / (2 * ν) := by field_simp [hν0]; ring
  rw [proj_sq_gain_eq_lsLoss_sub]; linarith

/-- Refined regular-block submodularity-ratio bound with ambient cardinality caps
`min (U.card + k) (Fintype.card V)` and `min (U.card + 1) (Fintype.card V)`. -/
theorem elenberg_block_submodularityRatio_ge_min {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {r : ℕ}
    (hcard : ∀ c : V, (block c).card = r) (hr : 1 ≤ r) (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq B (r * min (U.card + k) (Fintype.card V)) /
        sparseMaxEigSq B (r * min (U.card + 1) (Fintype.card V)) ≤
      submodularityRatio (asymChannelObj A B W block) U k := by
  have hV' : Nonempty V' := by
    obtain ⟨c₀⟩ := ‹Nonempty V›
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (hr.trans_eq (hcard c₀).symm)
    exact ⟨v₀⟩
  set m_u := r * min (U.card + k) (Fintype.card V)
  set m_l := r * min (U.card + 1) (Fintype.card V)
  have hm_l : 1 ≤ m_l := Nat.mul_le_mul hr (le_min (Nat.succ_pos U.card) Fintype.card_pos)
  have hml_le_mu : m_l ≤ m_u :=
    Nat.mul_le_mul_left r (min_le_min_right (Fintype.card V) (Nat.add_le_add_left hk U.card))
  by_cases hB : B = 0
  · subst hB
    obtain ⟨z, _, heq⟩ :=
      exists_mem_sparseUnitSphere_eq_sparseMinEigSq (0 : Matrix N V' ℝ) (hm_l.trans hml_le_mu)
    have hz0 : matVecLin (0 : Matrix N V' ℝ) z = 0 := by ext i; simp
    rw [← heq, hz0, norm_zero, zero_pow two_ne_zero, zero_div]
    exact (monotone_asymChannelObj A 0 W block).submodularityRatio_nonneg U k
  · have hmax_pos : 0 < sparseMaxEigSq B m_l := sparseMaxEigSq_pos_of_ne_zero hB hm_l
    have hratio_le_one : sparseMinEigSq B m_u / sparseMaxEigSq B m_l ≤ 1 :=
      (div_le_one hmax_pos).mpr
        ((sparseMinEigSq_anti B hm_l hml_le_mu).trans (sparseMinEigSq_le_sparseMaxEigSq B hm_l))
    refine le_submodularityRatio_of_le_one hratio_le_one fun L S hLU hSk _ hne0 ↦ ?_
    have hpos_gain : 0 < contractSetFn (asymChannelObj A B W block) L S := by
      refine lt_of_le_of_ne ?_ (Ne.symm hne0)
      rw [contractSetFn_def]
      exact sub_nonneg.mpr (monotone_asymChannelObj A B W block Finset.subset_union_right)
    rw [le_div_iff₀ hpos_gain]
    have hcard_SL : (channelMap block S ∪ channelMap block L).card ≤ m_u := by
      rw [← channelMap_union, card_channelMap_of_pairwiseDisjoint hdisj]
      rw [show ∑ c ∈ S ∪ L, (block c).card = r * (S ∪ L).card by simp [hcard, mul_comm]]
      exact Nat.mul_le_mul_left r (le_min ((Finset.card_union_le S L).trans
        ((Nat.add_le_add hSk (Finset.card_le_card hLU)).trans_eq (Nat.add_comm k U.card)))
        (Finset.card_le_univ _))
    have hcard_iL : ∀ i : V, (block i ∪ channelMap block L).card ≤ m_l := fun i ↦ by
      rw [← channelMap_insert, card_channelMap_of_pairwiseDisjoint hdisj]
      rw [show ∑ c ∈ insert i L, (block c).card = r * (insert i L).card by simp [hcard, mul_comm]]
      exact Nat.mul_le_mul_left r (le_min
        ((Finset.card_insert_le i L).trans (Nat.add_le_add_right (Finset.card_le_card hLU) 1))
        (Finset.card_le_univ _))
    have hν_pos : 0 < 2 * sparseMaxEigSq B m_l := mul_pos zero_lt_two hmax_pos
    have hcol : ∀ m : M,
        (sparseMinEigSq B m_u / sparseMaxEigSq B m_l) *
          (‖colSpanProj B (channelMap block S ∪ channelMap block L) (colVec (A * W) m)‖ ^ 2 -
            ‖colSpanProj B (channelMap block L) (colVec (A * W) m)‖ ^ 2) ≤
          ∑ i ∈ S, (‖colSpanProj B (block i ∪ channelMap block L) (colVec (A * W) m)‖ ^ 2 -
            ‖colSpanProj B (channelMap block L) (colVec (A * W) m)‖ ^ 2) := fun m ↦ by
      set y := colVec (A * W) m
      set L' := channelMap block L
      set S' := channelMap block S
      set g := gradient (lsLoss B y) (sparseLS B L' y)
      have hup := two_mul_rsc_mul_colSpanProj_sq_sub_le B hcard_SL y
      have hsum_eq := (sum_norm_sq_euclidRestrict_eq_channelMap hdisj S g).symm
      have hlow : ∑ i ∈ S, ‖euclidRestrict (block i) g‖ ^ 2 ≤
          2 * (2 * sparseMaxEigSq B m_l) *
            ∑ i ∈ S, (‖colSpanProj B (block i ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ (div_le_iff₀' (mul_pos zero_lt_two hν_pos)).mp
          (colSpanProj_sq_union_sub_ge B hm_l (hcard_iL i) hν_pos y)
      have hcomb : 2 * (2 * sparseMinEigSq B m_u) *
            (‖colSpanProj B (S' ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2) ≤
          2 * (2 * sparseMaxEigSq B m_l) *
            ∑ i ∈ S, (‖colSpanProj B (block i ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2) := by
        linarith
      have hdiv : 2 * (2 * sparseMinEigSq B m_u) *
            (‖colSpanProj B (S' ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2) /
              (2 * (2 * sparseMaxEigSq B m_l)) ≤
          ∑ i ∈ S, (‖colSpanProj B (block i ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2) :=
        (div_le_iff₀' (mul_pos zero_lt_two hν_pos)).mpr hcomb
      have hratio : 2 * (2 * sparseMinEigSq B m_u) *
            (‖colSpanProj B (S' ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2) /
              (2 * (2 * sparseMaxEigSq B m_l)) =
          (sparseMinEigSq B m_u / sparseMaxEigSq B m_l) *
            (‖colSpanProj B (S' ∪ L') y‖ ^ 2 - ‖colSpanProj B L' y‖ ^ 2) := by
        have hne : sparseMaxEigSq B m_l ≠ 0 := hmax_pos.ne'
        field_simp [hne]
      rwa [hratio] at hdiv
    have hlhs : contractSetFn (asymChannelObj A B W block) L S =
        ∑ m : M, (‖colSpanProj B (channelMap block S ∪ channelMap block L)
            (colVec (A * W) m)‖ ^ 2 -
          ‖colSpanProj B (channelMap block L) (colVec (A * W) m)‖ ^ 2) := by
      rw [contractSetFn_def, asymChannelObj_def, asymChannelObj_def, channelMap_union,
        asymPruningObj_eq_sum_proj_sq, asymPruningObj_eq_sum_proj_sq, ← Finset.sum_sub_distrib]
    have hrhs : ∑ i ∈ S, marginalReturn (asymChannelObj A B W block) i L =
        ∑ m : M, ∑ i ∈ S,
          (‖colSpanProj B (block i ∪ channelMap block L) (colVec (A * W) m)‖ ^ 2 -
            ‖colSpanProj B (channelMap block L) (colVec (A * W) m)‖ ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [marginalReturn_def, asymChannelObj_def, asymChannelObj_def, channelMap_insert,
        asymPruningObj_eq_sum_proj_sq, asymPruningObj_eq_sum_proj_sq, ← Finset.sum_sub_distrib]
    rw [hlhs, Finset.mul_sum, hrhs]
    exact Finset.sum_le_sum fun m _ ↦ hcol m

/-- Monotonicity helper comparing sparse singular-value ratios across sparsity levels. -/
private theorem sparseEig_ratio_mono {N V' : Type*} [Fintype N] [Fintype V'] [Nonempty V']
    (B : Matrix N V' ℝ) {u₁ u₂ l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hl₁_u₂ : l₁ ≤ u₂)
    (hu : u₂ ≤ u₁) (hl : l₁ ≤ l₂) :
    sparseMinEigSq B u₁ / sparseMaxEigSq B l₂ ≤ sparseMinEigSq B u₂ / sparseMaxEigSq B l₁ := by
  have hu₂ : 1 ≤ u₂ := hl₁.trans hl₁_u₂
  have hmin_le : sparseMinEigSq B u₁ ≤ sparseMinEigSq B u₂ := sparseMinEigSq_anti B hu₂ hu
  have hmax_le : sparseMaxEigSq B l₁ ≤ sparseMaxEigSq B l₂ := sparseMaxEigSq_mono B hl₁ hl
  by_cases hpos : 0 < sparseMaxEigSq B l₁
  · exact div_le_div₀ (sparseMinEigSq_nonneg B u₂) hmin_le hpos hmax_le
  · have h0 : sparseMaxEigSq B l₁ = 0 :=
      le_antisymm (not_lt.mp hpos) (sparseMaxEigSq_nonneg B hl₁)
    have hmin0 : sparseMinEigSq B u₁ = 0 := le_antisymm
      (hmin_le.trans ((sparseMinEigSq_anti B hl₁ hl₁_u₂).trans
        ((sparseMinEigSq_le_sparseMaxEigSq B hl₁).trans_eq h0)))
      (sparseMinEigSq_nonneg B u₁)
    rw [hmin0, h0, zero_div, div_zero]

/-- General regular-block submodularity-ratio lower bound for `asymChannelObj A B W block` over
pairwise-disjoint blocks of uniform size `r ≥ 1`. -/
theorem elenberg_block_submodularityRatio_ge {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {r : ℕ}
    (hcard : ∀ c : V, (block c).card = r) (hr : 1 ≤ r) (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq B (r * (U.card + k)) / sparseMaxEigSq B (r * (U.card + 1)) ≤
      submodularityRatio (asymChannelObj A B W block) U k := by
  have hV' : Nonempty V' := by
    obtain ⟨c₀⟩ := ‹Nonempty V›
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (hr.trans_eq (hcard c₀).symm)
    exact ⟨v₀⟩
  refine (sparseEig_ratio_mono B
    (Nat.mul_le_mul hr (le_min (Nat.succ_pos U.card) Fintype.card_pos))
    (Nat.mul_le_mul_left r (min_le_min_right _ (Nat.add_le_add_left hk U.card)))
    (Nat.mul_le_mul_left r (min_le_left _ _))
    (Nat.mul_le_mul_left r (min_le_left _ _))).trans
    (elenberg_block_submodularityRatio_ge_min A B W hdisj hcard hr U hk)

/-! ### 3. Weak-Submodularity Propositions and Greedy Approximation Guarantees -/

/-- Submodularity-ratio lower bound for `asymChannelObj A B W block` over pairwise-disjoint blocks
of size `rh * rw ≥ 1`. -/
theorem submodularityRatio_asymChannelObj_ge {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {rh rw : ℕ}
    (hcard : ∀ c : V, (block c).card = rh * rw) (hr : 1 ≤ rh * rw)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq B (rh * rw * (U.card + k)) /
        sparseMaxEigSq B (rh * rw * (U.card + 1)) ≤
      submodularityRatio (asymChannelObj A B W block) U k :=
  elenberg_block_submodularityRatio_ge A B W hdisj hcard hr U hk

/-- Specialization of `submodularityRatio_asymChannelObj_ge` to `cnnChannelBlock rh rw`. -/
theorem submodularityRatio_cnnAsymChannelObj_ge {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] {rh rw : ℕ} (hr : 1 ≤ rh * rw)
    (A B : Matrix N (V × Fin rh × Fin rw) ℝ) (W : Matrix (V × Fin rh × Fin rw) M ℝ)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq B (rh * rw * (U.card + k)) /
        sparseMaxEigSq B (rh * rw * (U.card + 1)) ≤
      submodularityRatio (asymChannelObj A B W (cnnChannelBlock rh rw)) U k :=
  submodularityRatio_asymChannelObj_ge A B W (pairwiseDisjoint_cnnChannelBlock rh rw)
    (card_cnnChannelBlock rh rw) hr U hk

/-- Normalization, monotonicity, and strict weak submodularity of `asymChannelObj A B W block`
when `0 < sparseMinEigSq B (rh * rw * (U.card + k))`. -/
theorem isWeaklySubmodular_asymChannelObj {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {rh rw : ℕ}
    (hcard : ∀ c : V, (block c).card = rh * rw) (hr : 1 ≤ rh * rw)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) (hmin : 0 < sparseMinEigSq B (rh * rw * (U.card + k))) :
    asymChannelObj A B W block ∅ = 0 ∧ Monotone (asymChannelObj A B W block) ∧
      0 < sparseMinEigSq B (rh * rw * (U.card + k)) /
        sparseMaxEigSq B (rh * rw * (U.card + 1)) ∧
      IsWeaklySubmodular (asymChannelObj A B W block) U k
        (submodularityRatio (asymChannelObj A B W block) U k) := by
  have hV' : Nonempty V' := by
    obtain ⟨c₀⟩ := ‹Nonempty V›
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (hr.trans_eq (hcard c₀).symm)
    exact ⟨v₀⟩
  have hm₁ : 1 ≤ rh * rw * (U.card + 1) := Nat.mul_le_mul hr (Nat.succ_pos U.card)
  have hmax : 0 < sparseMaxEigSq B (rh * rw * (U.card + 1)) := hmin.trans_le
    ((sparseMinEigSq_anti B hm₁ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _))).trans
      (sparseMinEigSq_le_sparseMaxEigSq B hm₁))
  have hdiv_pos := div_pos hmin hmax
  exact ⟨asymChannelObj_empty A B W block, monotone_asymChannelObj A B W block, hdiv_pos,
    isWeaklySubmodular_submodularityRatio (monotone_asymChannelObj A B W block)
      (hdiv_pos.trans_le (submodularityRatio_asymChannelObj_ge A B W hdisj hcard hr U hk))⟩

/-- Submodularity-ratio lower bound for `channelObj A W block` over pairwise-disjoint blocks of
size `rh * rw ≥ 1`. -/
theorem submodularityRatio_channelObj_ge {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {rh rw : ℕ}
    (hcard : ∀ c : V, (block c).card = rh * rw) (hr : 1 ≤ rh * rw)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq A (rh * rw * (U.card + k)) /
        sparseMaxEigSq A (rh * rw * (U.card + 1)) ≤
      submodularityRatio (channelObj A W block) U k := by
  have heq : channelObj A W block = asymChannelObj A A W block := by
    ext S; rw [channelObj_def, pruningObj_def, asymChannelObj_def]
  rw [heq]; exact submodularityRatio_asymChannelObj_ge A A W hdisj hcard hr U hk

/-- Specialization of `submodularityRatio_channelObj_ge` to `cnnChannelBlock rh rw`. -/
theorem submodularityRatio_cnnChannelObj_ge {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] {rh rw : ℕ} (hr : 1 ≤ rh * rw)
    (A : Matrix N (V × Fin rh × Fin rw) ℝ) (W : Matrix (V × Fin rh × Fin rw) M ℝ)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq A (rh * rw * (U.card + k)) /
        sparseMaxEigSq A (rh * rw * (U.card + 1)) ≤
      submodularityRatio (channelObj A W (cnnChannelBlock rh rw)) U k :=
  submodularityRatio_channelObj_ge A W (pairwiseDisjoint_cnnChannelBlock rh rw)
    (card_cnnChannelBlock rh rw) hr U hk

/-- Normalization, monotonicity, and strict weak submodularity of `channelObj A W block` when
`0 < sparseMinEigSq A (rh * rw * (U.card + k))`. -/
theorem isWeaklySubmodular_channelObj {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {rh rw : ℕ}
    (hcard : ∀ c : V, (block c).card = rh * rw) (hr : 1 ≤ rh * rw)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) (hmin : 0 < sparseMinEigSq A (rh * rw * (U.card + k))) :
    channelObj A W block ∅ = 0 ∧ Monotone (channelObj A W block) ∧
      0 < sparseMinEigSq A (rh * rw * (U.card + k)) /
        sparseMaxEigSq A (rh * rw * (U.card + 1)) ∧
      IsWeaklySubmodular (channelObj A W block) U k
        (submodularityRatio (channelObj A W block) U k) := by
  have heq : channelObj A W block = asymChannelObj A A W block := by
    ext S; rw [channelObj_def, pruningObj_def, asymChannelObj_def]
  rw [heq]; exact isWeaklySubmodular_asymChannelObj A A W hdisj hcard hr U hk hmin

private theorem asymChannelObj_singleton_eq {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) :
    asymChannelObj A B W (fun j : V ↦ ({j} : Finset V)) = asymPruningObj A B W := by
  ext S
  rw [asymChannelObj_def, show channelMap (fun j : V ↦ ({j} : Finset V)) S = S by ext; simp]

private theorem pairwiseDisjoint_singleton_finset (V : Type*) :
    (Set.univ : Set V).PairwiseDisjoint (fun j : V ↦ ({j} : Finset V)) := by
  classical exact fun _ _ _ _ hij ↦ Finset.disjoint_singleton.mpr hij

/-- Submodularity-ratio lower bound for `asymPruningObj A B W`. -/
theorem submodularityRatio_asymPruningObj_ge {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq B (U.card + k) / sparseMaxEigSq B (U.card + 1) ≤
      submodularityRatio (asymPruningObj A B W) U k := by
  rw [← asymChannelObj_singleton_eq A B W]
  simpa using elenberg_block_submodularityRatio_ge A B W
    (pairwiseDisjoint_singleton_finset V) (fun _ ↦ Finset.card_singleton _) le_rfl U hk

/-- Normalization, monotonicity, and strict weak submodularity of `asymPruningObj A B W` when
`0 < sparseMinEigSq B (U.card + k)`. -/
theorem isWeaklySubmodular_asymPruningObj {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) (hmin : 0 < sparseMinEigSq B (U.card + k)) :
    asymPruningObj A B W ∅ = 0 ∧ Monotone (asymPruningObj A B W) ∧
      0 < sparseMinEigSq B (U.card + k) / sparseMaxEigSq B (U.card + 1) ∧
      IsWeaklySubmodular (asymPruningObj A B W) U k
        (submodularityRatio (asymPruningObj A B W) U k) := by
  have hm₁ : 1 ≤ U.card + 1 := Nat.succ_pos U.card
  have hmax : 0 < sparseMaxEigSq B (U.card + 1) := hmin.trans_le
    ((sparseMinEigSq_anti B hm₁ (Nat.add_le_add_left hk _)).trans
      (sparseMinEigSq_le_sparseMaxEigSq B hm₁))
  have hdiv_pos := div_pos hmin hmax
  exact ⟨asymPruningObj_empty A B W, monotone_asymPruningObj A B W, hdiv_pos,
    isWeaklySubmodular_submodularityRatio (monotone_asymPruningObj A B W)
      (hdiv_pos.trans_le (submodularityRatio_asymPruningObj_ge A B W U hk))⟩

/-- Submodularity-ratio lower bound for `pruningObj A W`. -/
theorem submodularityRatio_pruningObj_ge {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq A (U.card + k) / sparseMaxEigSq A (U.card + 1) ≤
      submodularityRatio (pruningObj A W) U k := by
  rw [show pruningObj A W = asymPruningObj A A W from funext (pruningObj_def A W)]
  exact submodularityRatio_asymPruningObj_ge A A W U hk

/-- Normalization, monotonicity, and strict weak submodularity of `pruningObj A W` when
`0 < sparseMinEigSq A (U.card + k)`. -/
theorem isWeaklySubmodular_pruningObj {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) (hmin : 0 < sparseMinEigSq A (U.card + k)) :
    pruningObj A W ∅ = 0 ∧ Monotone (pruningObj A W) ∧
      0 < sparseMinEigSq A (U.card + k) / sparseMaxEigSq A (U.card + 1) ∧
      IsWeaklySubmodular (pruningObj A W) U k (submodularityRatio (pruningObj A W) U k) := by
  rw [show pruningObj A W = asymPruningObj A A W from funext (pruningObj_def A W)]
  exact isWeaklySubmodular_asymPruningObj A A W U hk hmin

/-- Linear-independence criterion for strict weak submodularity of `pruningObj A W`. -/
theorem isWeaklySubmodular_pruningObj_of_linearIndependent {N V M : Type*} [Fintype N]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k)
    (hli : ∀ S : Finset V, S.card ≤ U.card + k → LinearIndependent ℝ (fun j : S ↦ colVec A j.1)) :
    0 < sparseMinEigSq A (U.card + k) / sparseMaxEigSq A (U.card + 1) ∧
      IsWeaklySubmodular (pruningObj A W) U k (submodularityRatio (pruningObj A W) U k) := by
  have h := isWeaklySubmodular_pruningObj A W U hk
    ((sparseMinEigSq_pos_iff_linearIndependent A (hk.trans (Nat.le_add_left k U.card))).mpr hli)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ### 4. Greedy Approximation Guarantees and Sparsity-Level Corollaries -/

private theorem one_sub_exp_neg_mul_mono {γ₁ γ₂ v : ℝ} (hγ : γ₁ ≤ γ₂) (hv : 0 ≤ v) :
    (1 - Real.exp (-γ₁)) * v ≤ (1 - Real.exp (-γ₂)) * v :=
  mul_le_mul_of_nonneg_right (by linarith [Real.exp_le_exp.mpr (neg_le_neg hγ)]) hv

/-- Greedy `(1 - exp(-γ))` approximation guarantee for `pruningObj A W`. -/
theorem greedyPrune_pruningObj_approx {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset V} (hTk : T.card ≤ k) :
    (1 - Real.exp (-submodularityRatio (pruningObj A W) (greedyPrune (pruningObj A W) k) k)) *
        pruningObj A W T ≤ pruningObj A W (greedyPrune (pruningObj A W) k) :=
  greedy_weaklySubmodular_approx (pruningObj_empty A W).ge (monotone_pruningObj A W) hk hTk

/-- Greedy `(1 - exp(-γ))` approximation guarantee for `asymPruningObj A B W`. -/
theorem greedyPrune_asymPruningObj_approx {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset V} (hTk : T.card ≤ k) :
    (1 - Real.exp
          (-submodularityRatio (asymPruningObj A B W) (greedyPrune (asymPruningObj A B W) k) k)) *
        asymPruningObj A B W T ≤ asymPruningObj A B W (greedyPrune (asymPruningObj A B W) k) :=
  greedy_weaklySubmodular_approx (asymPruningObj_empty A B W).ge
    (monotone_asymPruningObj A B W) hk hTk

/-- Greedy `(1 - exp(-γ))` approximation guarantee for `channelObj A W block`. -/
theorem greedyPrune_channelObj_approx {N V V' M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] [Fintype M] (A : Matrix N V' ℝ) (W : Matrix V' M ℝ)
    (block : V → Finset V') {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTk : T.card ≤ k) :
    (1 - Real.exp (-submodularityRatio (channelObj A W block)
          (greedyPrune (channelObj A W block) k) k)) *
        channelObj A W block T ≤ channelObj A W block (greedyPrune (channelObj A W block) k) :=
  greedy_weaklySubmodular_approx (channelObj_empty A W block).ge
    (monotone_channelObj A W block) hk hTk

/-- Greedy `(1 - exp(-γ))` approximation guarantee for `asymChannelObj A B W block`. -/
theorem greedyPrune_asymChannelObj_approx {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype M] (A B : Matrix N V' ℝ)
    (W : Matrix V' M ℝ) (block : V → Finset V') {k : ℕ} (hk : 1 ≤ k)
    {T : Finset V} (hTk : T.card ≤ k) :
    (1 - Real.exp (-submodularityRatio (asymChannelObj A B W block)
          (greedyPrune (asymChannelObj A B W block) k) k)) *
        asymChannelObj A B W block T ≤
      asymChannelObj A B W block (greedyPrune (asymChannelObj A B W block) k) :=
  greedy_weaklySubmodular_approx (asymChannelObj_empty A B W block).ge
    (monotone_asymChannelObj A B W block) hk hTk

/-- Explicit sparse-eigenvalue lower bound on the greedy submodularity ratio of
`asymChannelObj A B W block` at sparsity level `rh * rw * min (2 * k) (Fintype.card V)`. -/
theorem submodularityRatio_greedyPrune_asymChannelObj_ge {N V V' M : Type*} [Fintype N]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {rh rw : ℕ}
    (hcard : ∀ c : V, (block c).card = rh * rw) (hr : 1 ≤ rh * rw) {k : ℕ} (hk : 1 ≤ k) :
    sparseMinEigSq B (rh * rw * min (2 * k) (Fintype.card V)) /
        sparseMaxEigSq B (rh * rw * ((greedyPrune (asymChannelObj A B W block) k).card + 1)) ≤
      submodularityRatio (asymChannelObj A B W block)
        (greedyPrune (asymChannelObj A B W block) k) k := by
  have hV' : Nonempty V' := by
    obtain ⟨c₀⟩ := ‹Nonempty V›
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (hr.trans_eq (hcard c₀).symm)
    exact ⟨v₀⟩
  let S_hat := greedyPrune (asymChannelObj A B W block) k
  have h2k : S_hat.card + k ≤ 2 * k := by
    have hc : S_hat.card ≤ k := card_greedyPrune_le (asymChannelObj A B W block) k
    omega
  exact (sparseEig_ratio_mono B
    (Nat.mul_le_mul hr (le_min (Nat.succ_pos S_hat.card) Fintype.card_pos))
    (Nat.mul_le_mul_left _ (min_le_min_right _ (Nat.add_le_add_left hk S_hat.card)))
    (Nat.mul_le_mul_left _ (min_le_min_right _ h2k))
    (Nat.mul_le_mul_left _ (min_le_left _ _))).trans
    (elenberg_block_submodularityRatio_ge_min A B W hdisj hcard hr S_hat hk)

/-- Explicit sparse-eigenvalue greedy approximation bound for `asymChannelObj A B W block`. -/
theorem greedyPrune_asymChannelObj_approx_sparseEig {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {rh rw : ℕ}
    (hcard : ∀ c : V, (block c).card = rh * rw) (hr : 1 ≤ rh * rw)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTk : T.card ≤ k) :
    (1 - Real.exp (-(sparseMinEigSq B (rh * rw * min (2 * k) (Fintype.card V)) /
          sparseMaxEigSq B (rh * rw *
            ((greedyPrune (asymChannelObj A B W block) k).card + 1))))) *
        asymChannelObj A B W block T ≤
      asymChannelObj A B W block (greedyPrune (asymChannelObj A B W block) k) := by
  refine (one_sub_exp_neg_mul_mono
    (submodularityRatio_greedyPrune_asymChannelObj_ge A B W hdisj hcard hr hk) ?_).trans
    (greedyPrune_asymChannelObj_approx A B W block hk hTk)
  rw [asymChannelObj_def]; exact asymPruningObj_nonneg A B W _

/-- Explicit sparse-eigenvalue greedy approximation bound for `channelObj A W block`. -/
theorem greedyPrune_channelObj_approx_sparseEig {N V V' M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {rh rw : ℕ}
    (hcard : ∀ c : V, (block c).card = rh * rw) (hr : 1 ≤ rh * rw)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTk : T.card ≤ k) :
    (1 - Real.exp (-(sparseMinEigSq A (rh * rw * min (2 * k) (Fintype.card V)) /
          sparseMaxEigSq A (rh * rw * ((greedyPrune (channelObj A W block) k).card + 1))))) *
        channelObj A W block T ≤
      channelObj A W block (greedyPrune (channelObj A W block) k) := by
  have heq : channelObj A W block = asymChannelObj A A W block := by
    ext S; rw [channelObj_def, pruningObj_def, asymChannelObj_def]
  rw [heq]; exact greedyPrune_asymChannelObj_approx_sparseEig A A W hdisj hcard hr hk hTk

/-- Strict positivity of the greedy submodularity ratio of `channelObj A W block` whenever every
`rh * rw * min (2 * k) (Fintype.card V)` columns of `A` are linearly independent. -/
theorem submodularityRatio_greedyPrune_channelObj_pos_of_linearIndependent {N V V' M : Type*}
    [Fintype N] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype V'] [DecidableEq V']
    [Fintype M] (A : Matrix N V' ℝ) (W : Matrix V' M ℝ) {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {rh rw : ℕ}
    (hcard : ∀ c : V, (block c).card = rh * rw) (hr : 1 ≤ rh * rw) {k : ℕ} (hk : 1 ≤ k)
    (hli : ∀ S : Finset V', S.card ≤ rh * rw * min (2 * k) (Fintype.card V) →
      LinearIndependent ℝ (fun j : S ↦ colVec A j.1)) :
    0 < submodularityRatio (channelObj A W block) (greedyPrune (channelObj A W block) k) k := by
  have hV' : Nonempty V' := by
    obtain ⟨c₀⟩ := ‹Nonempty V›
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (hr.trans_eq (hcard c₀).symm)
    exact ⟨v₀⟩
  have hm : 1 ≤ rh * rw * min (2 * k) (Fintype.card V) :=
    Nat.mul_le_mul hr (le_min (by omega) Fintype.card_pos)
  have hmin := (sparseMinEigSq_pos_iff_linearIndependent A hm).mpr hli
  have hA : A ≠ 0 := by
    rintro rfl
    obtain ⟨z, _, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMinEigSq (0 : Matrix N V' ℝ) hm
    have hz0 : matVecLin (0 : Matrix N V' ℝ) z = 0 := by ext i; simp
    rw [← heq, hz0, norm_zero, zero_pow two_ne_zero] at hmin
    exact lt_irrefl 0 hmin
  have hmax := sparseMaxEigSq_pos_of_ne_zero hA
    (Nat.mul_le_mul hr (Nat.succ_pos (greedyPrune (channelObj A W block) k).card))
  have heq : channelObj A W block = asymChannelObj A A W block := by
    ext S; rw [channelObj_def, pruningObj_def, asymChannelObj_def]
  refine (div_pos hmin hmax).trans_le ?_
  rw [heq]; exact submodularityRatio_greedyPrune_asymChannelObj_ge A A W hdisj hcard hr hk

/-- Explicit sparse-eigenvalue greedy approximation bound for `asymPruningObj A B W`. -/
theorem greedyPrune_asymPruningObj_approx_sparseEig {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTk : T.card ≤ k) :
    (1 - Real.exp (-(sparseMinEigSq B (min (2 * k) (Fintype.card V)) /
          sparseMaxEigSq B ((greedyPrune (asymPruningObj A B W) k).card + 1)))) *
        asymPruningObj A B W T ≤
      asymPruningObj A B W (greedyPrune (asymPruningObj A B W) k) := by
  rw [← asymChannelObj_singleton_eq A B W]
  simpa using greedyPrune_asymChannelObj_approx_sparseEig A B W
    (pairwiseDisjoint_singleton_finset V) (rh := 1) (rw := 1)
    (fun _ ↦ Finset.card_singleton _) le_rfl hk hTk

/-- Explicit sparse-eigenvalue greedy approximation bound for `pruningObj A W`. -/
theorem greedyPrune_pruningObj_approx_sparseEig {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTk : T.card ≤ k) :
    (1 - Real.exp (-(sparseMinEigSq A (min (2 * k) (Fintype.card V)) /
          sparseMaxEigSq A ((greedyPrune (pruningObj A W) k).card + 1)))) *
        pruningObj A W T ≤ pruningObj A W (greedyPrune (pruningObj A W) k) := by
  rw [show pruningObj A W = asymPruningObj A A W from funext (pruningObj_def A W)]
  exact greedyPrune_asymPruningObj_approx_sparseEig A A W hk hTk

/-- Strict positivity of the greedy submodularity ratio of `pruningObj A W` whenever every
`min (2 * k) (Fintype.card V)` columns of `A` are linearly independent. -/
theorem submodularityRatio_greedyPrune_pruningObj_pos_of_linearIndependent {N V M : Type*}
    [Fintype N] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hli : ∀ S : Finset V, S.card ≤ min (2 * k) (Fintype.card V) →
      LinearIndependent ℝ (fun j : S ↦ colVec A j.1)) :
    0 < submodularityRatio (pruningObj A W) (greedyPrune (pruningObj A W) k) k := by
  have heq : pruningObj A W = channelObj A W (fun j : V ↦ ({j} : Finset V)) := by
    rw [funext (pruningObj_def A W), ← asymChannelObj_singleton_eq A A W]
    ext S; rw [channelObj_def, pruningObj_def, asymChannelObj_def]
  rw [heq]
  exact submodularityRatio_greedyPrune_channelObj_pos_of_linearIndependent A W
    (pairwiseDisjoint_singleton_finset V) (rh := 1) (rw := 1)
    (fun _ ↦ Finset.card_singleton _) le_rfl hk (by simpa using hli)

/-- Concrete `Fin 2` witness with `1 × 1` CNN patches where both `A` and `B` have full column rank
and `W ≠ 0`, yet the unreplaced `A`-eigenvalue ratio `1` strictly exceeds
`submodularityRatio (asymChannelObj A B W (cnnChannelBlock 1 1)) ∅ 2 ≤ 1 / 2`. -/
theorem asymChannelObj_unreplaced_bound_counterexample :
    ∃ (A B : Matrix (Fin 2) (Fin 2 × Fin 1 × Fin 1) ℝ)
      (W : Matrix (Fin 2 × Fin 1 × Fin 1) (Fin 1) ℝ),
      (∀ S : Finset (Fin 2 × Fin 1 × Fin 1),
        LinearIndependent ℝ (fun j : S ↦ colVec A j.1)) ∧
      (∀ S : Finset (Fin 2 × Fin 1 × Fin 1),
        LinearIndependent ℝ (fun j : S ↦ colVec B j.1)) ∧
      W ≠ 0 ∧
      submodularityRatio (asymChannelObj A B W (cnnChannelBlock 1 1)) ∅ 2 ≤ 1 / 2 ∧
      sparseMinEigSq A (1 * 1 * ((∅ : Finset (Fin 2)).card + 2)) /
          sparseMaxEigSq A (1 * 1 * ((∅ : Finset (Fin 2)).card + 1)) = 1 ∧
      ¬ (sparseMinEigSq A (1 * 1 * ((∅ : Finset (Fin 2)).card + 2)) /
            sparseMaxEigSq A (1 * 1 * ((∅ : Finset (Fin 2)).card + 1)) ≤
          submodularityRatio (asymChannelObj A B W (cnnChannelBlock 1 1)) ∅ 2) := by
  let q0 : Fin 2 × Fin 1 × Fin 1 := (0, 0, 0)
  let q1 : Fin 2 × Fin 1 × Fin 1 := (1, 0, 0)
  let A : Matrix (Fin 2) (Fin 2 × Fin 1 × Fin 1) ℝ :=
    Matrix.of fun i q ↦ if i = q.1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2 × Fin 1 × Fin 1) ℝ :=
    Matrix.of fun i q ↦ if i = 0 then 1 else if q.1 = 1 then 1 else 0
  let W : Matrix (Fin 2 × Fin 1 × Fin 1) (Fin 1) ℝ :=
    Matrix.of fun q _ ↦ if q.1 = 1 then 1 else 0
  have huniv_q : (Finset.univ : Finset (Fin 2 × Fin 1 × Fin 1)) = {q0, q1} := by
    ext ⟨c, a, b⟩; fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [q0, q1]
  have hAz_norm : ∀ z : EuclideanSpace ℝ (Fin 2 × Fin 1 × Fin 1),
      ‖matVecLin A z‖ ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, huniv_q,
      Finset.sum_pair (by decide : q0 ≠ q1), Fin.sum_univ_two]
    have h0 : matVecLin A z 0 = z q0 := by
      rw [matVecLin_apply_apply, huniv_q, Finset.sum_pair (by decide : q0 ≠ q1)]; simp [A, q0, q1]
    have h1 : matVecLin A z 1 = z q1 := by
      rw [matVecLin_apply_apply, huniv_q, Finset.sum_pair (by decide : q0 ≠ q1)]; simp [A, q0, q1]
    rw [h0, h1]
  have hAmin : sparseMinEigSq A 2 = 1 := by
    obtain ⟨z, hz, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMinEigSq A (by decide : 1 ≤ 2)
    rw [← heq, hAz_norm, (mem_sparseUnitSphere_iff.mp hz).1, one_pow]
  have hAmax : sparseMaxEigSq A 1 = 1 := by
    obtain ⟨z, hz, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMaxEigSq A (by decide : 1 ≤ 1)
    rw [← heq, hAz_norm, (mem_sparseUnitSphere_iff.mp hz).1, one_pow]
  have hAli : ∀ S : Finset (Fin 2 × Fin 1 × Fin 1),
      LinearIndependent ℝ (fun j : S ↦ colVec A j.1) := fun S ↦
    (sparseMinEigSq_pos_iff_linearIndependent A (by decide : 1 ≤ 2)).mp (by linarith) S
      ((Finset.card_le_univ S).trans (by decide))
  have hBli : ∀ S : Finset (Fin 2 × Fin 1 × Fin 1),
      LinearIndependent ℝ (fun j : S ↦ colVec B j.1) := fun S ↦ by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    let z : EuclideanSpace ℝ (Fin 2 × Fin 1 × Fin 1) :=
      WithLp.toLp 2 fun q ↦ if hq : q ∈ S then g ⟨q, hq⟩ else 0
    have hBz : matVecLin B z = 0 := by
      rw [matVecLin_apply_eq_sum, ← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Finset.sum_attach S (fun q ↦ z q • colVec B q), Finset.attach_eq_univ, ← hg]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [z, v.2]
      · intro v _ hv; simp [z, hv]
    have hBz1 : matVecLin B z 1 = 0 := by rw [hBz]; rfl
    have hBz0 : matVecLin B z 0 = 0 := by rw [hBz]; rfl
    rw [matVecLin_apply_apply, huniv_q, Finset.sum_pair (by decide : q0 ≠ q1)] at hBz0 hBz1
    have hBz0' : z q0 + z q1 = 0 := by simpa [B, q0, q1] using hBz0
    have hBz1' : z q1 = 0 := by simpa [B, q0, q1] using hBz1
    have hzq0 : z q0 = 0 := by linarith
    have hzq1 : z q1 = 0 := hBz1'
    rcases j with ⟨⟨c, a, b⟩, hjS⟩
    fin_cases c <;> fin_cases a <;> fin_cases b
    · have hmem0 : q0 ∈ S := hjS
      simpa [z, hmem0] using hzq0
    · have hmem1 : q1 ∈ S := hjS
      simpa [z, hmem1] using hzq1
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    have h1 : W q1 0 = 0 := by rw [h0]; rfl
    simp [W, q1] at h1
  set y := colVec (A * W) 0
  have hy0 : y 0 = 0 := by
    simp [y, colVec_apply, Matrix.mul_apply, huniv_q, Finset.sum_pair (by decide : q0 ≠ q1),
      A, W, q0, q1]
  have hy1 : y 1 = 1 := by
    simp [y, colVec_apply, Matrix.mul_apply, huniv_q, Finset.sum_pair (by decide : q0 ≠ q1),
      A, W, q0, q1]
  let G := asymChannelObj A B W (cnnChannelBlock 1 1)
  have hG_eq : ∀ S : Finset (Fin 2),
      G S = ‖colSpanProj B (channelMap (cnnChannelBlock 1 1) S) y‖ ^ 2 := fun S ↦ by
    dsimp only [G]; rw [asymChannelObj_def, asymPruningObj_eq_sum_proj_sq, Fin.sum_univ_one]
  have hmap0 : channelMap (cnnChannelBlock 1 1) ({0} : Finset (Fin 2)) = {q0} := by
    ext ⟨c, a, b⟩; fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [q0]
  have hmap1 : channelMap (cnnChannelBlock 1 1) ({1} : Finset (Fin 2)) = {q1} := by
    ext ⟨c, a, b⟩; fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [q1]
  have hmap01 : channelMap (cnnChannelBlock 1 1) ({0, 1} : Finset (Fin 2)) = {q0, q1} := by
    ext ⟨c, a, b⟩; fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [q0, q1]
  have hG0 : G {0} = 0 := by
    have hmin0 : IsSparseLSMinimizer B {q0} y 0 := isSparseLSMinimizer_iff_normal_eq.mpr
      ⟨fun _ _ ↦ rfl, fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj, map_zero, zero_sub, inner_neg_right, PiLp.inner_apply,
          Fin.sum_univ_two]; simp [B, q0, hy0, hy1]⟩
    have hproj0 : colSpanProj B {q0} y = 0 := by
      simpa using ((isSparseLSMinimizer_iff_proj.mp hmin0).2).symm
    rw [hG_eq, hmap0, hproj0, norm_zero, zero_pow two_ne_zero]
  have hG1 : G {1} = 1 / 2 := by
    let x1 : EuclideanSpace ℝ (Fin 2 × Fin 1 × Fin 1) := EuclideanSpace.single q1 (1 / 2 : ℝ)
    have hmin1 : IsSparseLSMinimizer B {q1} y x1 := by
      rw [isSparseLSMinimizer_iff_normal_eq]
      refine ⟨fun j hj ↦ by simp [x1, Finset.notMem_singleton.mp hj], fun j hj ↦ ?_⟩
      rw [Finset.mem_singleton.mp hj, PiLp.inner_apply, Fin.sum_univ_two, matVecLin_single]
      simp [B, q1, hy0, hy1]; norm_num
    rw [hG_eq, hmap1, ((isSparseLSMinimizer_iff_proj.mp hmin1).2).symm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, matVecLin_single]
    simp [B, q1]; norm_num
  have hG01 : G {0, 1} = 1 := by
    let x01 : EuclideanSpace ℝ (Fin 2 × Fin 1 × Fin 1) :=
      EuclideanSpace.single q1 1 - EuclideanSpace.single q0 1
    have hx01 : matVecLin B x01 = y := by
      ext i; rw [map_sub, matVecLin_single, matVecLin_single]
      fin_cases i <;> simp [B, q0, q1, hy0, hy1]
    have hy_mem : y ∈ colSubspace B {q0, q1} := mem_colSubspace_iff.mpr
      ⟨x01, fun q hq ↦ False.elim (hq (huniv_q ▸ Finset.mem_univ q)), hx01⟩
    rw [hG_eq, hmap01, colSpanProj_eq_self_of_mem hy_mem, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, hy0, hy1]; norm_num
  have hG_empty : G ∅ = 0 := asymChannelObj_empty A B W (cnnChannelBlock 1 1)
  have hmem_pair : ((∅ : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))) ∈
      activeSubmodularPairs G ∅ 2 := by
    rw [mem_activeSubmodularPairs_iff]
    refine ⟨Finset.Subset.refl _, (Finset.card_insert_le _ _).trans (by decide),
      Finset.disjoint_empty_left _, ?_⟩
    rw [contractSetFn_def, Finset.union_empty, hG01, hG_empty]; norm_num
  have hγ_le : submodularityRatio G ∅ 2 ≤ 1 / 2 := by
    refine (submodularityRatio_le_div_of_mem hmem_pair).trans ?_
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), marginalReturn_def, marginalReturn_def,
      contractSetFn_def, Finset.union_empty]
    change (G {0} - G ∅ + (G {1} - G ∅)) / (G {0, 1} - G ∅) ≤ 1 / 2
    rw [hG0, hG1, hG01, hG_empty]; norm_num
  have hAratio : sparseMinEigSq A (1 * 1 * ((∅ : Finset (Fin 2)).card + 2)) /
      sparseMaxEigSq A (1 * 1 * ((∅ : Finset (Fin 2)).card + 1)) = 1 := by simp [hAmin, hAmax]
  exact ⟨A, B, W, hAli, hBli, hW_ne, hγ_le, hAratio, by linarith⟩

end Papers.arxiv_2203_04940
