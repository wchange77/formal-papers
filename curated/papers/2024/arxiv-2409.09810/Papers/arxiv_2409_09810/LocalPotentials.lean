module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.BlockedMALA
public import Papers.arxiv_2409_09810.SmoothedTVCalculus

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Maximal Clique Potentials, Conditional Locality, and Local Block Potentials

Maximal clique factorization of the smoothed TV deblurring posterior, clipped subgrid neighborhoods
`Θ_α`, `Φ_α`, `Θ_i`, `Φ_i`, and `1`-pixel prior frames `x_i^{+1}`, single-pixel and blockwise
conditional Boltzmann locality, explicit local block likelihood and local block prior operators
and gradients, a counterexample refutation and repair for the omitted factor `δ` in the paper's
local block prior gradient formula, and exact equivalence of the single-block MALA-within-Gibbs
kernel with its purely local evaluation.

## Main declarations

* `Papers.«arxiv-2409.09810».cliquePotential`,
  `Papers.«arxiv-2409.09810».sum_cliquePotential_eq_smoothedPosteriorPotential`,
  `Papers.«arxiv-2409.09810».cliquePotentialPSF`: maximal clique potential factorization and
  discrete PSF stencil representation (`\label{eq:clique_pots}`, `\label{eq:max_clique_mat}`).
* `Papers.«arxiv-2409.09810».pixelTheta`, `Papers.«arxiv-2409.09810».pixelPhi`,
  `Papers.«arxiv-2409.09810».blockPixels`, `Papers.«arxiv-2409.09810».blockTheta`,
  `Papers.«arxiv-2409.09810».blockPhi`, `Papers.«arxiv-2409.09810».blockFrameOne`,
  `Papers.«arxiv-2409.09810».lem_cond_one_pixel`,
  `Papers.«arxiv-2409.09810».red_cond_blocks`: clipped subgrid neighborhoods, clique invariance off
  `Θ`, and exact pixel and block conditional factorizations (`\label{lem:cond_one_pixel}`,
  `\label{eq:cond_pixel}`, `\label{eq:red_cond_blocks}`).
* `Papers.«arxiv-2409.09810».subgridProj`, `Papers.«arxiv-2409.09810».subgridEmbed`,
  `Papers.«arxiv-2409.09810».localBlockMat`, `Papers.«arxiv-2409.09810».localBlockRHS`,
  `Papers.«arxiv-2409.09810».localBlockLikelihood`,
  `Papers.«arxiv-2409.09810».localBlockLikelihoodGrad`: local block likelihood operators, constant
  offset invariance, and exact gradient identity (`\label{eq:block_like_0}`–
  `\label{eq:block_like_grad}`).
* `Papers.«arxiv-2409.09810».localBlockPrior`, `Papers.«arxiv-2409.09810».localBlockPriorGradPaper`,
  `Papers.«arxiv-2409.09810».localBlockPriorGrad`,
  `Papers.«arxiv-2409.09810».exists_localBlockPriorGradPaper_ne_gradient`,
  `Papers.«arxiv-2409.09810».mlwgBlockKernel_smoothedPosterior_eq_local`: local block prior,
  concrete `2 × 2` refutation and `δ`-repaired gradient identity, and exact equivalence of global
  and local single-block MLwG kernels (`\label{eq:block_pr}`–`\label{eq:block_pr_grad}`).

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 5 (`\label{eq:clique_pots}`–`\label{eq:block_pr_grad}`,
  lines 500–639) and Appendix A.2 (`\label{app:loc_cond}`, `\label{eq:max_clique_mat}`,
  lines 1199–1232).

## Formalization notes

* In `\label{eq:block_pr_grad}` (`final.tex`, lines 626–634 of `arXiv:2409.09810`), the formula
  for the gradient of the local block prior `\label{eq:block_pr}` omits the leading prior weight
  `δ`. `exists_localBlockPriorGradPaper_ne_gradient` exhibits a concrete `2 × 2` image (`n = 2`,
  `m = 1`, `δ = 2`, `ε = 1`) where `localBlockPriorGradPaper` differs from
  `∇ (localBlockPrior ...)`, while `localBlockPriorGrad` restores the factor `δ` and satisfies
  `localBlockPriorGrad_eq_gradient` identically for all `w` and `0 < ε`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)
local notation:max "GridMat " k:max => Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ
local notation:max "BlockIdx " n:max m:max => Fin (n / m) × Fin (n / m)

/-! ### Section 1: Maximal Clique Potentials and PSF Stencil Formula -/

section MaximalCliquePotentials

/-- Maximal clique potential `V_α(x)` associated with pixel `α` (`\label{eq:clique_pots}`). -/
noncomputable def cliquePotential {n : ℕ} (lam δ ε : ℝ) (A : GridMat n) (y : GridSpace n)
    (α : Fin n × Fin n) (x : GridSpace n) : ℝ :=
  (lam / 2) * (y.ofLp α - (A *ᵥ x.ofLp) α) ^ 2 + δ * Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)

/-- Unapplied defining formula for `cliquePotential`. -/
theorem cliquePotential_def {n : ℕ} (lam δ ε : ℝ) (A : GridMat n) (y : GridSpace n)
    (α : Fin n × Fin n) :
    cliquePotential lam δ ε A y α = fun x ↦
      (lam / 2) * (y.ofLp α - (A *ᵥ x.ofLp) α) ^ 2 +
        δ * Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) := by rfl

@[simp, grind =] theorem cliquePotential_apply {n : ℕ} (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (α : Fin n × Fin n) (x : GridSpace n) :
    cliquePotential lam δ ε A y α x =
      (lam / 2) * (y.ofLp α - (A *ᵥ x.ofLp) α) ^ 2 +
        δ * Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) := by rfl

/-- Exact factorization `\label{eq:clique_pots}`: summing `cliquePotential` over all pixels
recovers `smoothedPosteriorPotential`. -/
theorem sum_cliquePotential_eq_smoothedPosteriorPotential {n : ℕ} (lam δ ε : ℝ) (A : GridMat n)
    (y x : GridSpace n) :
    ∑ α : Fin n × Fin n, cliquePotential lam δ ε A y α x =
      smoothedPosteriorPotential lam δ ε A y x := by
  simp only [cliquePotential_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    smoothedPosteriorPotential_apply, likelihoodPotential_def, smoothedTVPotential_def,
    EuclideanSpace.real_norm_sq_eq]; rfl

/-- Discrete PSF convolution matrix of Chebyshev radius `r` generated by `w : ℤ × ℤ → ℝ`. -/
def psfMatrix {n : ℕ} (r : ℕ) (w : ℤ × ℤ → ℝ) : GridMat n :=
  Matrix.of fun α β ↦
    if IsWithinChebyshevRadius r α β then w ((β.1 : ℤ) - α.1, (β.2 : ℤ) - α.2) else 0

/-- Defining formula for `psfMatrix`. -/
theorem psfMatrix_def {n : ℕ} (r : ℕ) (w : ℤ × ℤ → ℝ) :
    psfMatrix (n := n) r w = Matrix.of fun α β ↦
      if IsWithinChebyshevRadius r α β then w ((β.1 : ℤ) - α.1, (β.2 : ℤ) - α.2) else 0 := by rfl

@[simp, grind =] theorem psfMatrix_apply {n : ℕ} (r : ℕ) (w : ℤ × ℤ → ℝ) (α β : Fin n × Fin n) :
    psfMatrix r w α β =
      if IsWithinChebyshevRadius r α β then w ((β.1 : ℤ) - α.1, (β.2 : ℤ) - α.2) else 0 := by rfl

/-- Every PSF convolution matrix `psfMatrix r w` satisfies `HasPSFLocality r`. -/
theorem hasPSFLocality_psfMatrix {n : ℕ} (r : ℕ) (w : ℤ × ℤ → ℝ) :
    HasPSFLocality r (psfMatrix (n := n) r w) :=
  (hasPSFLocality_iff r _).mpr fun α β h ↦ by
    rw [psfMatrix_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Zero-padded pixel lookup `x(c, r)` on `ℤ × ℤ`, returning `0` outside `[0, n) × [0, n)`. -/
def zeroPadPixel {n : ℕ} (x : GridSpace n) (c r : ℤ) : ℝ :=
  if h : 0 ≤ c ∧ c < n ∧ 0 ≤ r ∧ r < n then
    x.ofLp (⟨c.toNat, by omega⟩, ⟨r.toNat, by omega⟩)
  else 0

/-- Defining formula for `zeroPadPixel`. -/
theorem zeroPadPixel_def {n : ℕ} (x : GridSpace n) (c r : ℤ) :
    zeroPadPixel x c r =
      if h : 0 ≤ c ∧ c < n ∧ 0 ≤ r ∧ r < n then
        x.ofLp (⟨c.toNat, by omega⟩, ⟨r.toNat, by omega⟩)
      else 0 := by rfl

/-- PSF matrix-vector product expressed as a local `[-r, r] × [-r, r]` stencil sum over
zero-padded pixels. -/
theorem psfMatrix_mulVec_eq_stencil {n : ℕ} (r : ℕ) (w : ℤ × ℤ → ℝ) (x : GridSpace n)
    (α : Fin n × Fin n) :
    (psfMatrix r w *ᵥ x.ofLp) α =
      ∑ μ ∈ Finset.Icc (-(r : ℤ)) r, ∑ ν ∈ Finset.Icc (-(r : ℤ)) r,
        w (μ, ν) * zeroPadPixel x ((α.1 : ℤ) + μ) ((α.2 : ℤ) + ν) := by
  classical
  let B := Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r
  rw [show ∑ μ ∈ Finset.Icc (-(r : ℤ)) r, ∑ ν ∈ Finset.Icc (-(r : ℤ)) r,
      w (μ, ν) * zeroPadPixel x ((α.1 : ℤ) + μ) ((α.2 : ℤ) + ν) =
      ∑ δ ∈ B, w δ * zeroPadPixel x ((α.1 : ℤ) + δ.1) ((α.2 : ℤ) + δ.2) by
    rw [Finset.sum_product]]
  let S := Finset.univ.filter (IsWithinChebyshevRadius r α)
  let inB : ℤ × ℤ → Prop := fun δ ↦
    0 ≤ (α.1 : ℤ) + δ.1 ∧ (α.1 : ℤ) + δ.1 < n ∧ 0 ≤ (α.2 : ℤ) + δ.2 ∧ (α.2 : ℤ) + δ.2 < n
  have hLHS : (psfMatrix r w *ᵥ x.ofLp) α =
      ∑ β ∈ S, w ((β.1 : ℤ) - α.1, (β.2 : ℤ) - α.2) * x.ofLp β := by
    simp only [Matrix.mulVec, dotProduct, psfMatrix_apply]
    rw [← Finset.sum_subset (Finset.filter_subset (IsWithinChebyshevRadius r α) Finset.univ)]
    · refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_filter.mp hβ).2 hn]
    · intro β _ hβ
      have hnot : ¬ IsWithinChebyshevRadius r α β := fun h ↦
        hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, zero_mul]
  have hRHS : ∑ δ ∈ B, w δ * zeroPadPixel x ((α.1 : ℤ) + δ.1) ((α.2 : ℤ) + δ.2) =
      ∑ δ ∈ B.filter inB, w δ * zeroPadPixel x ((α.1 : ℤ) + δ.1) ((α.2 : ℤ) + δ.2) := by
    rw [← Finset.sum_subset (Finset.filter_subset inB B)]
    intro δ hδ hnot
    have hcond : ¬ inB δ := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hδ, hc⟩)
    rw [zeroPadPixel_def]; split_ifs with hc
    · exact absurd hc hcond
    · rw [mul_zero]
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun β _ ↦ ((β.1 : ℤ) - α.1, (β.2 : ℤ) - α.2)) ?_ ?_ ?_ ?_
  · intro β hβ
    have hcheb := (Finset.mem_filter.mp hβ).2
    rw [isWithinChebyshevRadius_iff, abs_sub_le_iff, abs_sub_le_iff] at hcheb
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    dsimp only [inB]; have := β.1.2; have := β.2.2; omega
  · intro β₁ _ β₂ _ heq; rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro δ hδ
    rcases Finset.mem_filter.mp hδ with ⟨hB, h0, h1, h2, h3⟩
    rcases Finset.mem_product.mp hB with ⟨hμ, hν⟩
    rcases Finset.mem_Icc.mp hμ with ⟨hμ1, hμ2⟩; rcases Finset.mem_Icc.mp hν with ⟨hν1, hν2⟩
    let β : Fin n × Fin n := (⟨((α.1 : ℤ) + δ.1).toNat, by omega⟩,
      ⟨((α.2 : ℤ) + δ.2).toNat, by omega⟩)
    refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [isWithinChebyshevRadius_iff, abs_sub_le_iff, abs_sub_le_iff]; dsimp only [β]; omega
    · ext <;> dsimp only [β] <;> omega
  · intro β _
    have h1 : (α.1 : ℤ) + ((β.1 : ℤ) - α.1) = β.1 := by ring
    have h2 : (α.2 : ℤ) + ((β.2 : ℤ) - α.2) = β.2 := by ring
    have hcond : 0 ≤ (β.1 : ℤ) ∧ (β.1 : ℤ) < n ∧ 0 ≤ (β.2 : ℤ) ∧ (β.2 : ℤ) < n :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr β.1.2, Int.natCast_nonneg _, Int.ofNat_lt.mpr β.2.2⟩
    rw [h1, h2, zeroPadPixel_def]; split_ifs; congr 1

/-- Vertical forward difference in terms of `zeroPadPixel`. -/
theorem vertDiff_mulVec_eq_zeroPadPixel {n : ℕ} (x : GridSpace n) (α : Fin n × Fin n) :
    (vertDiff n *ᵥ x.ofLp) α = zeroPadPixel x α.1 ((α.2 : ℤ) + 1) - x.ofLp α := by
  by_cases h : α.2.1 + 1 < n
  · rw [vertDiff_mulVec_of_lt _ _ h, zeroPadPixel_def]; split_ifs with hc
    · congr 1
    · exfalso; exact hc ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr α.1.2, by omega, by omega⟩
  · have heq : α.2.1 + 1 = n := by have := α.2.2; omega
    rw [vertDiff_mulVec_of_eq _ _ heq, zeroPadPixel_def]; split_ifs with hc
    · omega
    · rw [zero_sub]

/-- Horizontal forward difference in terms of `zeroPadPixel`. -/
theorem horizDiff_mulVec_eq_zeroPadPixel {n : ℕ} (x : GridSpace n) (α : Fin n × Fin n) :
    (horizDiff n *ᵥ x.ofLp) α = zeroPadPixel x ((α.1 : ℤ) + 1) α.2 - x.ofLp α := by
  by_cases h : α.1.1 + 1 < n
  · rw [horizDiff_mulVec_of_lt _ _ h, zeroPadPixel_def]; split_ifs with hc
    · congr 1
    · exfalso; exact hc ⟨by omega, by omega, Int.natCast_nonneg _, Int.ofNat_lt.mpr α.2.2⟩
  · have heq : α.1.1 + 1 = n := by have := α.1.2; omega
    rw [horizDiff_mulVec_of_eq _ _ heq, zeroPadPixel_def]; split_ifs with hc
    · omega
    · rw [zero_sub]

/-- Explicit PSF stencil formula `\label{eq:max_clique_mat}` for `cliquePotential` when `A` is a
Chebyshev PSF convolution matrix `psfMatrix r w`. -/
theorem cliquePotentialPSF {n : ℕ} (r : ℕ) (w : ℤ × ℤ → ℝ) (lam δ ε : ℝ) (y : GridSpace n)
    (α : Fin n × Fin n) (x : GridSpace n) :
    cliquePotential lam δ ε (psfMatrix r w) y α x =
      (lam / 2) * (y.ofLp α - ∑ μ ∈ Finset.Icc (-(r : ℤ)) r, ∑ ν ∈ Finset.Icc (-(r : ℤ)) r,
          w (μ, ν) * zeroPadPixel x ((α.1 : ℤ) + μ) ((α.2 : ℤ) + ν)) ^ 2 +
        δ * Real.sqrt ((zeroPadPixel x α.1 ((α.2 : ℤ) + 1) - x.ofLp α) ^ 2 +
          (zeroPadPixel x ((α.1 : ℤ) + 1) α.2 - x.ofLp α) ^ 2 + ε) := by
  rw [cliquePotential_apply, psfMatrix_mulVec_eq_stencil, norm_pixelDiffVec_sq,
    vertDiff_mulVec_eq_zeroPadPixel, horizDiff_mulVec_eq_zeroPadPixel]

end MaximalCliquePotentials

/-! ### Section 2: Clipped Subgrid Neighborhoods and Conditional Locality -/

section SubgridNeighborhoods

/-- Pixel-centered radius-`r` Chebyshev neighborhood `Θ_α`. -/
def pixelTheta {n : ℕ} (r : ℕ) (α : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (IsWithinChebyshevRadius r α)

@[simp, grind =] theorem mem_pixelTheta {n : ℕ} (r : ℕ) (α β : Fin n × Fin n) :
    β ∈ pixelTheta r α ↔ IsWithinChebyshevRadius r α β := by simp [pixelTheta]

/-- Pixel-centered radius-`2r` Chebyshev neighborhood `Φ_α`. -/
def pixelPhi {n : ℕ} (r : ℕ) (α : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (IsWithinChebyshevRadius (2 * r) α)

@[simp, grind =] theorem mem_pixelPhi {n : ℕ} (r : ℕ) (α β : Fin n × Fin n) :
    β ∈ pixelPhi r α ↔ IsWithinChebyshevRadius (2 * r) α β := by simp [pixelPhi]

/-- Finset of global pixels belonging to `m × m` block `i`. -/
def blockPixels {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ ((blockPixelEquiv hm).symm p).1 = i

@[simp, grind =] theorem mem_blockPixels {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (p : Fin n × Fin n) : p ∈ blockPixels hm i ↔ ((blockPixelEquiv hm).symm p).1 = i := by
  simp [blockPixels]

/-- Characterization of `blockPixels hm i` as the image of `Fin m × Fin m` under
`blockPixelEquiv hm`. -/
theorem mem_blockPixels_iff_exists {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) (p : Fin n × Fin n) :
    p ∈ blockPixels hm i ↔ ∃ u : Fin m × Fin m, blockPixelEquiv hm (i, u) = p := by
  rw [mem_blockPixels]
  refine ⟨fun h ↦ ⟨((blockPixelEquiv hm).symm p).2, ?_⟩, ?_⟩
  · conv_rhs => rw [← (blockPixelEquiv hm).apply_symm_apply p]
    rw [← h]
  · rintro ⟨u, rfl⟩; exact congrArg Prod.fst ((blockPixelEquiv hm).symm_apply_apply (i, u))

/-- Clipped block neighborhood `Θ_i` of pixels within Chebyshev distance `r` of block `i`. -/
def blockTheta {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun α ↦ ∃ u : Fin m × Fin m,
    IsWithinChebyshevRadius r (blockPixelEquiv hm (i, u)) α

@[simp, grind =] theorem mem_blockTheta {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m)
    (α : Fin n × Fin n) :
    α ∈ blockTheta hm r i ↔ ∃ u : Fin m × Fin m,
      IsWithinChebyshevRadius r (blockPixelEquiv hm (i, u)) α := by simp [blockTheta]

/-- Clipped block neighborhood `Φ_i` of pixels within Chebyshev distance `2r` of block `i`. -/
def blockPhi {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun α ↦ ∃ u : Fin m × Fin m,
    IsWithinChebyshevRadius (2 * r) (blockPixelEquiv hm (i, u)) α

@[simp, grind =] theorem mem_blockPhi {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m)
    (α : Fin n × Fin n) :
    α ∈ blockPhi hm r i ↔ ∃ u : Fin m × Fin m,
      IsWithinChebyshevRadius (2 * r) (blockPixelEquiv hm (i, u)) α := by simp [blockPhi]

/-- One-pixel extended frame `x_i^{+1}` around block `i` used by the local block TV prior. -/
def blockFrameOne {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) : Finset (Fin n × Fin n) :=
  blockTheta hm 1 i

/-- Defining formula for `blockFrameOne`. -/
theorem blockFrameOne_def {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) :
    blockFrameOne hm i = blockTheta hm 1 i := by rfl

@[simp, grind =] theorem mem_blockFrameOne {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (α : Fin n × Fin n) :
    α ∈ blockFrameOne hm i ↔ ∃ u : Fin m × Fin m,
      IsWithinChebyshevRadius 1 (blockPixelEquiv hm (i, u)) α := by
  rw [blockFrameOne_def, mem_blockTheta]

/-- Every pixel in block `i` lies in `blockTheta hm r i`. -/
theorem blockPixels_subset_blockTheta {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m) :
    blockPixels hm i ⊆ blockTheta hm r i := fun p hp ↦ by
  rcases (mem_blockPixels_iff_exists hm i p).mp hp with ⟨u, rfl⟩
  exact (mem_blockTheta hm r i _).mpr ⟨u, isWithinChebyshevRadius_refl r _⟩

/-- Every pixel in `blockTheta hm r i` lies in `blockPhi hm r i`. -/
theorem blockTheta_subset_blockPhi {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m) :
    blockTheta hm r i ⊆ blockPhi hm r i := fun α hα ↦ by
  rcases (mem_blockTheta hm r i α).mp hα with ⟨u, hu⟩
  exact (mem_blockPhi hm r i α).mpr ⟨u, hu.mono (by omega)⟩

/-- Every pixel in block `i` lies in `blockPhi hm r i`. -/
theorem blockPixels_subset_blockPhi {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m) :
    blockPixels hm i ⊆ blockPhi hm r i :=
  (blockPixels_subset_blockTheta hm r i).trans (blockTheta_subset_blockPhi hm r i)

/-- Every pixel in `blockFrameOne hm i` lies in `blockTheta hm r i` when `1 ≤ r`. -/
theorem blockFrameOne_subset_blockTheta {n m : ℕ} (hm : m ∣ n) {r : ℕ} (hr : 1 ≤ r)
    (i : BlockIdx n m) : blockFrameOne hm i ⊆ blockTheta hm r i := fun α hα ↦ by
  rcases (mem_blockFrameOne hm i α).mp hα with ⟨u, hu⟩
  exact (mem_blockTheta hm r i α).mpr ⟨u, hu.mono hr⟩

/-- Every pixel in `blockFrameOne hm i` lies in `blockPhi hm r i` when `1 ≤ r`. -/
theorem blockFrameOne_subset_blockPhi {n m : ℕ} (hm : m ∣ n) {r : ℕ} (hr : 1 ≤ r)
    (i : BlockIdx n m) : blockFrameOne hm i ⊆ blockPhi hm r i :=
  (blockFrameOne_subset_blockTheta hm hr i).trans (blockTheta_subset_blockPhi hm r i)

private lemma mem_blockFrameOne_of_bounds {n m : ℕ} (hm : m ∣ n) (hm_pos : 0 < m)
    {i : BlockIdx n m} {β : Fin n × Fin n}
    (hc1 : i.1.1 * m ≤ β.1.1 + 1) (hc2 : β.1.1 ≤ (i.1.1 + 1) * m)
    (hr1 : i.2.1 * m ≤ β.2.1 + 1) (hr2 : β.2.1 ≤ (i.2.1 + 1) * m) :
    β ∈ blockFrameOne hm i := by
  have hm1 : (i.1.1 + 1) * m = i.1.1 * m + m := by ring
  have hm2 : (i.2.1 + 1) * m = i.2.1 * m + m := by ring
  let c : ℕ := if β.1.1 < i.1.1 * m then 0
    else if β.1.1 < (i.1.1 + 1) * m then β.1.1 - i.1.1 * m else m - 1
  let r : ℕ := if β.2.1 < i.2.1 * m then 0
    else if β.2.1 < (i.2.1 + 1) * m then β.2.1 - i.2.1 * m else m - 1
  have hc_lt : c < m := by dsimp only [c]; split_ifs <;> omega
  have hr_lt : r < m := by dsimp only [r]; split_ifs <;> omega
  refine (mem_blockFrameOne hm i β).mpr ⟨(⟨c, hc_lt⟩, ⟨r, hr_lt⟩), ?_⟩
  rw [isWithinChebyshevRadius_iff, abs_sub_le_iff, abs_sub_le_iff]
  have h1 : (blockPixelEquiv hm (i, (⟨c, hc_lt⟩, ⟨r, hr_lt⟩))).1.1 = i.1.1 * m + c :=
    (blockPixelEquiv_def hm (i, (⟨c, hc_lt⟩, ⟨r, hr_lt⟩))).1
  have h2 : (blockPixelEquiv hm (i, (⟨c, hc_lt⟩, ⟨r, hr_lt⟩))).2.1 = i.2.1 * m + r :=
    (blockPixelEquiv_def hm (i, (⟨c, hc_lt⟩, ⟨r, hr_lt⟩))).2
  rw [h1, h2]; dsimp only [c, r]; constructor <;> split_ifs <;> omega

private lemma mem_blockActivePixels_coord_bounds {n m : ℕ} (hm : m ∣ n) {i : BlockIdx n m}
    {α : Fin n × Fin n} (hα : α ∈ blockActivePixels hm i) :
    0 < m ∧ i.1.1 * m ≤ α.1.1 + 1 ∧ α.1.1 < (i.1.1 + 1) * m ∧
      i.2.1 * m ≤ α.2.1 + 1 ∧ α.2.1 < (i.2.1 + 1) * m := by
  rw [mem_blockActivePixels] at hα
  have hex : ∃ u : Fin m × Fin m,
      vertDiff n α (blockPixelEquiv hm (i, u)) ≠ 0 ∨
        horizDiff n α (blockPixelEquiv hm (i, u)) ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hα with hv | hh
    · apply hv; ext u; rw [imageBlock_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
      exact (hall u).1
    · apply hh; ext u; rw [imageBlock_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
      exact (hall u).2
  rcases hex with ⟨u, hne⟩
  have hm_pos : 0 < m := Nat.zero_lt_of_lt u.1.2
  have hu1 : (blockPixelEquiv hm (i, u)).1.1 = i.1.1 * m + u.1.1 := (blockPixelEquiv_def hm _).1
  have hu2 : (blockPixelEquiv hm (i, u)).2.1 = i.2.1 * m + u.2.1 := (blockPixelEquiv_def hm _).2
  have hm1 : (i.1.1 + 1) * m = i.1.1 * m + m := by ring
  have hm2 : (i.2.1 + 1) * m = i.2.1 * m + m := by ring
  have hfin : ∀ a b : Fin n, finDiff1D n a b ≠ 0 → a.1 = b.1 ∨ a.1 + 1 = b.1 := fun a b h ↦ by
    rw [finDiff1D_apply] at h; split_ifs at h with h1 h2
    · exact Or.inl (congrArg Fin.val h1)
    · exact Or.inr h2
    · exact absurd rfl h
  rcases hne with hv | hh
  · rw [vertDiff_apply] at hv; split_ifs at hv with h1
    · have := congrArg Fin.val h1; have := hfin α.2 (blockPixelEquiv hm (i, u)).2 hv
      have := u.1.2; have := u.2.2; exact ⟨hm_pos, by omega, by omega, by omega, by omega⟩
    · exact absurd rfl hv
  · rw [horizDiff_apply] at hh; split_ifs at hh with h2
    · have := congrArg Fin.val h2; have := hfin α.1 (blockPixelEquiv hm (i, u)).1 hh
      have := u.1.2; have := u.2.2; exact ⟨hm_pos, by omega, by omega, by omega, by omega⟩
    · exact absurd rfl hh

/-- Every active finite-difference pixel of block `i` lies in `blockFrameOne hm i`. -/
theorem blockActivePixels_subset_blockFrameOne {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) :
    blockActivePixels hm i ⊆ blockFrameOne hm i := fun _ hα ↦ by
  obtain ⟨hm_pos, h1, h2, h3, h4⟩ := mem_blockActivePixels_coord_bounds hm hα
  exact mem_blockFrameOne_of_bounds hm hm_pos h1 h2.le h3 h4.le

/-- Every active finite-difference pixel of block `i` lies in `blockTheta hm r i` when `1 ≤ r`. -/
theorem blockActivePixels_subset_blockTheta {n m : ℕ} (hm : m ∣ n) {r : ℕ} (hr : 1 ≤ r)
    (i : BlockIdx n m) : blockActivePixels hm i ⊆ blockTheta hm r i :=
  (blockActivePixels_subset_blockFrameOne hm i).trans (blockFrameOne_subset_blockTheta hm hr i)

/-- The local finite-difference pair `pixelDiffVec α x` depends only on pixels within Chebyshev
radius `1` of `α`. -/
theorem pixelDiffVec_eq_of_eqOn_chebyshev_one {n : ℕ} (α : Fin n × Fin n) {x x' : GridSpace n}
    (h : ∀ β : Fin n × Fin n, IsWithinChebyshevRadius 1 α β → x.ofLp β = x'.ofLp β) :
    pixelDiffVec α x = pixelDiffVec α x' := by
  have hv : (vertDiff n *ᵥ x.ofLp) α = (vertDiff n *ᵥ x'.ofLp) α := by
    by_cases hr : α.2.1 + 1 < n
    · rw [vertDiff_mulVec_of_lt _ _ hr, vertDiff_mulVec_of_lt _ _ hr,
        h α (isWithinChebyshevRadius_refl 1 α),
        h (α.1, ⟨α.2.1 + 1, hr⟩) (by
          rw [isWithinChebyshevRadius_iff, abs_sub_le_iff, abs_sub_le_iff]; dsimp; omega)]
    · have heq : α.2.1 + 1 = n := by have := α.2.2; omega
      rw [vertDiff_mulVec_of_eq _ _ heq, vertDiff_mulVec_of_eq _ _ heq,
        h α (isWithinChebyshevRadius_refl 1 α)]
  have hh : (horizDiff n *ᵥ x.ofLp) α = (horizDiff n *ᵥ x'.ofLp) α := by
    by_cases hc : α.1.1 + 1 < n
    · rw [horizDiff_mulVec_of_lt _ _ hc, horizDiff_mulVec_of_lt _ _ hc,
        h α (isWithinChebyshevRadius_refl 1 α),
        h (⟨α.1.1 + 1, hc⟩, α.2) (by
          rw [isWithinChebyshevRadius_iff, abs_sub_le_iff, abs_sub_le_iff]; dsimp; omega)]
    · have heq : α.1.1 + 1 = n := by have := α.1.2; omega
      rw [horizDiff_mulVec_of_eq _ _ heq, horizDiff_mulVec_of_eq _ _ heq,
        h α (isWithinChebyshevRadius_refl 1 α)]
  ext k; fin_cases k
  · exact (pixelDiffVec_apply_zero α x).trans (hv.trans (pixelDiffVec_apply_zero α x').symm)
  · exact (pixelDiffVec_apply_one α x).trans (hh.trans (pixelDiffVec_apply_one α x').symm)

/-- Under `HasPSFLocality r A`, `(A *ᵥ x) α` depends only on pixels within Chebyshev radius `r`
of `α`. -/
theorem mulVec_eq_of_eqOn_chebyshev {n r : ℕ} {A : GridMat n} (hA : HasPSFLocality r A)
    (α : Fin n × Fin n) {x x' : GridSpace n}
    (h : ∀ β : Fin n × Fin n, IsWithinChebyshevRadius r α β → x.ofLp β = x'.ofLp β) :
    (A *ᵥ x.ofLp) α = (A *ᵥ x'.ofLp) α := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases hcheb : IsWithinChebyshevRadius r α β
  · rw [h β hcheb]
  · rw [(hasPSFLocality_iff r A).mp hA α β hcheb, zero_mul, zero_mul]

/-- Under `HasPSFLocality r A` and `1 ≤ r`, `cliquePotential lam δ ε A y β x` depends only on
pixels within Chebyshev radius `r` of `β`. -/
theorem cliquePotential_eq_of_eqOn_chebyshev {n r : ℕ} {lam δ ε : ℝ} {A : GridMat n}
    (hA : HasPSFLocality r A) (hr : 1 ≤ r) (y : GridSpace n) (β : Fin n × Fin n)
    {x x' : GridSpace n}
    (h : ∀ γ : Fin n × Fin n, IsWithinChebyshevRadius r β γ → x.ofLp γ = x'.ofLp γ) :
    cliquePotential lam δ ε A y β x = cliquePotential lam δ ε A y β x' := by
  rw [cliquePotential_apply, cliquePotential_apply, mulVec_eq_of_eqOn_chebyshev hA β h,
    pixelDiffVec_eq_of_eqOn_chebyshev_one β fun γ hγ ↦ h γ (hγ.mono hr)]

/-- Changing pixel `α` leaves `cliquePotential ... β x` invariant for `β ∉ pixelTheta r α`. -/
theorem pixelClique_indep_of_notMem_pixelTheta {n r : ℕ} {lam δ ε : ℝ} {A : GridMat n}
    (hA : HasPSFLocality r A) (hr : 1 ≤ r) (y : GridSpace n) {α β : Fin n × Fin n}
    (hβ : β ∉ pixelTheta r α) (x : GridSpace n) (t : ℝ) :
    cliquePotential lam δ ε A y β (WithLp.toLp 2 (Function.update x.ofLp α t)) =
      cliquePotential lam δ ε A y β x := by
  refine cliquePotential_eq_of_eqOn_chebyshev hA hr y β fun γ hγ ↦ ?_
  have hγα : γ ≠ α := fun heq ↦ hβ ((mem_pixelTheta r α β).mpr (heq ▸ hγ.symm))
  simp [Function.update_of_ne hγα]

/-- For every `β ∈ pixelTheta r α`, `cliquePotential ... β x` depends only on
`x|_{pixelPhi r α}`. -/
theorem pixelClique_eq_of_eqOn_pixelPhi {n r : ℕ} {lam δ ε : ℝ} {A : GridMat n}
    (hA : HasPSFLocality r A) (hr : 1 ≤ r) (y : GridSpace n) {α β : Fin n × Fin n}
    (hβ : β ∈ pixelTheta r α) {x x' : GridSpace n}
    (h : ∀ γ ∈ pixelPhi r α, x.ofLp γ = x'.ofLp γ) :
    cliquePotential lam δ ε A y β x = cliquePotential lam δ ε A y β x' :=
  cliquePotential_eq_of_eqOn_chebyshev hA hr y β fun γ hγ ↦ h γ <| by
    rw [mem_pixelPhi, two_mul]; exact ((mem_pixelTheta r α β).mp hβ).trans_add hγ

/-- Updating block `i` leaves `cliquePotential ... β x` invariant for `β ∉ blockTheta hm r i`. -/
theorem blockClique_indep_of_notMem_blockTheta {n m r : ℕ} (hm : m ∣ n) {lam δ ε : ℝ}
    {A : GridMat n} (hA : HasPSFLocality r A) (hr : 1 ≤ r) (y : GridSpace n) (i : BlockIdx n m)
    {β : Fin n × Fin n} (hβ : β ∉ blockTheta hm r i) (x : GridSpace n) (w : GridSpace m) :
    cliquePotential lam δ ε A y β (updateImageBlock hm i x w) =
      cliquePotential lam δ ε A y β x := by
  refine cliquePotential_eq_of_eqOn_chebyshev hA hr y β fun γ hγ ↦ ?_
  have hnot : ((blockPixelEquiv hm).symm γ).1 ≠ i := fun hi ↦ by
    refine hβ ((mem_blockTheta hm r i β).mpr ⟨((blockPixelEquiv hm).symm γ).2, ?_⟩)
    have hγeq : blockPixelEquiv hm (i, ((blockPixelEquiv hm).symm γ).2) = γ := by
      rw [← hi, Prod.mk.eta, Equiv.apply_symm_apply]
    exact hγeq.symm ▸ hγ.symm
  rw [updateImageBlock_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- For every `β ∈ blockTheta hm r i`, `cliquePotential ... β x` depends only on
`x|_{blockPhi hm r i}`. -/
theorem blockClique_eq_of_eqOn_blockPhi {n m r : ℕ} (hm : m ∣ n) {lam δ ε : ℝ} {A : GridMat n}
    (hA : HasPSFLocality r A) (hr : 1 ≤ r) (y : GridSpace n) (i : BlockIdx n m)
    {β : Fin n × Fin n} (hβ : β ∈ blockTheta hm r i) {x x' : GridSpace n}
    (h : ∀ γ ∈ blockPhi hm r i, x.ofLp γ = x'.ofLp γ) :
    cliquePotential lam δ ε A y β x = cliquePotential lam δ ε A y β x' :=
  cliquePotential_eq_of_eqOn_chebyshev hA hr y β fun γ hγ ↦ h γ <| by
    rcases (mem_blockTheta hm r i β).mp hβ with ⟨u, hu⟩
    rw [mem_blockPhi, two_mul]; exact ⟨u, hu.trans_add hγ⟩

/-- Lemma 5.1 (`\label{lem:cond_one_pixel}`, `\label{eq:cond_pixel}`): exact Boltzmann
factorization of the smoothed posterior density around a single pixel `α`. Replacing coordinate `α`
by `t` leaves the off-`Θ_α` factor invariant, while the active `Θ_α` sum depends on `x` solely
through `x|_{Φ_α \ {α}}` and `t`. -/
theorem lem_cond_one_pixel {n r : ℕ} {lam δ ε : ℝ} {A : GridMat n} (hA : HasPSFLocality r A)
    (hr : 1 ≤ r) (y : GridSpace n) (α : Fin n × Fin n) :
    (∀ x : GridSpace n, ∀ t : ℝ,
      Real.exp (-smoothedPosteriorPotential lam δ ε A y
          (WithLp.toLp 2 (Function.update x.ofLp α t))) =
        Real.exp (-∑ β ∈ (pixelTheta r α)ᶜ, cliquePotential lam δ ε A y β x) *
          Real.exp (-∑ β ∈ pixelTheta r α,
            cliquePotential lam δ ε A y β (WithLp.toLp 2 (Function.update x.ofLp α t)))) ∧
    (∀ x x' : GridSpace n,
      (∀ γ ∈ pixelPhi r α, γ ≠ α → x.ofLp γ = x'.ofLp γ) →
      ∀ t : ℝ,
        ∑ β ∈ pixelTheta r α,
            cliquePotential lam δ ε A y β (WithLp.toLp 2 (Function.update x.ofLp α t)) =
          ∑ β ∈ pixelTheta r α,
            cliquePotential lam δ ε A y β (WithLp.toLp 2 (Function.update x'.ofLp α t))) := by
  constructor
  · intro x t
    rw [← sum_cliquePotential_eq_smoothedPosteriorPotential,
      ← Finset.sum_add_sum_compl (pixelTheta r α), neg_add, Real.exp_add, mul_comm]
    congr 3; refine Finset.sum_congr rfl fun β hβ ↦
      pixelClique_indep_of_notMem_pixelTheta hA hr y (Finset.mem_compl.mp hβ) x t
  · intro x x' hagree t
    refine Finset.sum_congr rfl fun β hβ ↦ pixelClique_eq_of_eqOn_pixelPhi hA hr y hβ fun γ hγ ↦ ?_
    by_cases hγα : γ = α
    · subst hγα; simp
    · simp [Function.update_of_ne hγα, hagree γ hγ hγα]

/-- Normalized single-pixel Boltzmann conditional density invariance (`\label{eq:cond_pixel}`):
for any `x` and `x'` agreeing on `Φ_α \ {α}`, the normalized conditional density of pixel `α`
depends only on `x|_{Φ_α \ {α}}`. -/
theorem pixelConditionalDensity_eq_of_eqOn_pixelPhi {n r : ℕ} {lam δ ε : ℝ} {A : GridMat n}
    (hA : HasPSFLocality r A) (hr : 1 ≤ r) (y : GridSpace n) (α : Fin n × Fin n)
    {x x' : GridSpace n} (hagree : ∀ γ ∈ pixelPhi r α, γ ≠ α → x.ofLp γ = x'.ofLp γ) (t : ℝ) :
    Real.exp (-smoothedPosteriorPotential lam δ ε A y
        (WithLp.toLp 2 (Function.update x.ofLp α t))) /
      (∫ s : ℝ, Real.exp (-smoothedPosteriorPotential lam δ ε A y
        (WithLp.toLp 2 (Function.update x.ofLp α s)))) =
    Real.exp (-smoothedPosteriorPotential lam δ ε A y
        (WithLp.toLp 2 (Function.update x'.ofLp α t))) /
      (∫ s : ℝ, Real.exp (-smoothedPosteriorPotential lam δ ε A y
        (WithLp.toLp 2 (Function.update x'.ofLp α s)))) := by
  obtain ⟨hfac, hloc⟩ := lem_cond_one_pixel hA hr (lam := lam) (δ := δ) (ε := ε) y α
  have hC : Real.exp (-∑ β ∈ (pixelTheta r α)ᶜ, cliquePotential lam δ ε A y β x) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hC' : Real.exp (-∑ β ∈ (pixelTheta r α)ᶜ, cliquePotential lam δ ε A y β x') ≠ 0 :=
    (Real.exp_pos _).ne'
  simp_rw [hfac x, hfac x', integral_const_mul, mul_div_mul_left _ _ hC,
    mul_div_mul_left _ _ hC', hloc x x' hagree]

/-- Blockwise reduced conditional identity (`\label{eq:red_cond_blocks}`):
`blockPotential hm (smoothedPosteriorPotential ...) i x w` splits into the local `Θ_i` clique sum
plus an off-`Θ_i` constant independent of `w`, and the local `Θ_i` sum depends on `x` solely
through `x|_{Φ_i \ blockPixels hm i}`. -/
theorem red_cond_blocks {n m r : ℕ} (hm : m ∣ n) {lam δ ε : ℝ} {A : GridMat n}
    (hA : HasPSFLocality r A) (hr : 1 ≤ r) (y : GridSpace n) (i : BlockIdx n m) :
    (∀ x : GridSpace n, ∀ w : GridSpace m,
      blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x w =
        (∑ β ∈ blockTheta hm r i, cliquePotential lam δ ε A y β (updateImageBlock hm i x w)) +
          ∑ β ∈ (blockTheta hm r i)ᶜ, cliquePotential lam δ ε A y β x) ∧
    (∀ x x' : GridSpace n,
      (∀ γ ∈ blockPhi hm r i, γ ∉ blockPixels hm i → x.ofLp γ = x'.ofLp γ) →
      ∀ w : GridSpace m,
        ∑ β ∈ blockTheta hm r i, cliquePotential lam δ ε A y β (updateImageBlock hm i x w) =
          ∑ β ∈ blockTheta hm r i, cliquePotential lam δ ε A y β (updateImageBlock hm i x' w)) := by
  constructor
  · intro x w
    rw [blockPotential_apply, ← sum_cliquePotential_eq_smoothedPosteriorPotential,
      ← Finset.sum_add_sum_compl (blockTheta hm r i)]
    congr 1; refine Finset.sum_congr rfl fun β hβ ↦
      blockClique_indep_of_notMem_blockTheta hm hA hr y i (Finset.mem_compl.mp hβ) x w
  · intro x x' hagree w
    refine Finset.sum_congr rfl fun β hβ ↦ blockClique_eq_of_eqOn_blockPhi hm hA hr y i hβ ?_
    intro γ hγ; rw [updateImageBlock_apply, updateImageBlock_apply]
    split_ifs with hmem
    · rfl
    · exact hagree γ hγ (by rwa [mem_blockPixels])

end SubgridNeighborhoods

/-! ### Section 3: Subgrid Operators and Local Block Likelihood -/

section LocalBlockLikelihood

/-- Continuous linear restriction of an `n × n` Euclidean image to a subgrid `S`. -/
noncomputable def subgridProj {n : ℕ} (S : Finset (Fin n × Fin n)) :
    GridSpace n →L[ℝ] EuclideanSpace ℝ ↥S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun p : ↥S ↦ x.ofLp p.1
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Unapplied defining formula for `subgridProj`. -/
theorem subgridProj_def {n : ℕ} (S : Finset (Fin n × Fin n)) (x : GridSpace n) :
    subgridProj S x = WithLp.toLp 2 fun p : ↥S ↦ x.ofLp p.1 := by rfl

@[simp, grind =] theorem subgridProj_apply {n : ℕ} (S : Finset (Fin n × Fin n))
    (x : GridSpace n) (p : ↥S) : (subgridProj S x).ofLp p = x.ofLp p.1 := by rfl

/-- Continuous linear zero-padded embedding of a subgrid `S` into `GridSpace n`. -/
noncomputable def subgridEmbed {n : ℕ} (S : Finset (Fin n × Fin n)) :
    EuclideanSpace ℝ ↥S →L[ℝ] GridSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun p ↦ if hp : p ∈ S then z.ofLp ⟨p, hp⟩ else 0
      map_add' := fun _ _ ↦ by
        ext p; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext p; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- Unapplied defining formula for `subgridEmbed`. -/
theorem subgridEmbed_def {n : ℕ} (S : Finset (Fin n × Fin n)) (z : EuclideanSpace ℝ ↥S) :
    subgridEmbed S z = WithLp.toLp 2 fun p ↦ if hp : p ∈ S then z.ofLp ⟨p, hp⟩ else 0 := by rfl

@[simp, grind =] theorem subgridEmbed_apply {n : ℕ} (S : Finset (Fin n × Fin n))
    (z : EuclideanSpace ℝ ↥S) (p : Fin n × Fin n) :
    (subgridEmbed S z).ofLp p = if hp : p ∈ S then z.ofLp ⟨p, hp⟩ else 0 := by rfl

@[simp, grind =] theorem subgridProj_subgridEmbed_same {n : ℕ} (S : Finset (Fin n × Fin n))
    (z : EuclideanSpace ℝ ↥S) : subgridProj S (subgridEmbed S z) = z := by ext p; simp [p.2]

@[simp, grind =] theorem inner_subgridEmbed_right {n : ℕ} (S : Finset (Fin n × Fin n))
    (x : GridSpace n) (z : EuclideanSpace ℝ ↥S) :
    ⟪x, subgridEmbed S z⟫_ℝ = ⟪subgridProj S x, z⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subgridEmbed_apply,
    subgridProj_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_attach S]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [p.2]
  · intro p _ hp; simp [hp]

/-- Adjoint of `subgridProj S` is `subgridEmbed S`. -/
theorem adjoint_subgridProj {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (subgridProj S).adjoint = subgridEmbed S :=
  ContinuousLinearMap.ext fun z ↦ ext_inner_left ℝ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_subgridEmbed_right]

/-- Adjoint of `subgridEmbed S` is `subgridProj S`. -/
theorem adjoint_subgridEmbed {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (subgridEmbed S).adjoint = subgridProj S := by
  rw [← adjoint_subgridProj S, ContinuousLinearMap.adjoint_adjoint]

/-- Submatrix restriction of an `n² × n²` matrix `M` to rows in `S` and columns in `T`. -/
def subgridMatrix {n : ℕ} (S T : Finset (Fin n × Fin n)) (M : GridMat n) : Matrix ↥S ↥T ℝ :=
  Matrix.of fun p q ↦ M p.1 q.1

/-- Defining formula for `subgridMatrix`. -/
theorem subgridMatrix_def {n : ℕ} (S T : Finset (Fin n × Fin n)) (M : GridMat n) :
    subgridMatrix S T M = Matrix.of fun p q ↦ M p.1 q.1 := by rfl

@[simp, grind =] theorem subgridMatrix_apply {n : ℕ} (S T : Finset (Fin n × Fin n)) (M : GridMat n)
    (p : ↥S) (q : ↥T) : subgridMatrix S T M p q = M p.1 q.1 := by rfl

private lemma adjoint_subgridProj_comp_embedImageBlock {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (S : Finset (Fin n × Fin n)) (hS : blockPixels hm i ⊆ S) (x : GridSpace n) :
    ((subgridProj S).comp (embedImageBlock hm i)).adjoint (subgridProj S x) =
      imageBlock hm i x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
    ← inner_embedImageBlock_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subgridProj_apply,
    embedImageBlock_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_attach S]
  · rfl
  · intro p _ hp
    have hnot : ((blockPixelEquiv hm).symm p).1 ≠ i := fun hi ↦
      hp (hS ((mem_blockPixels hm i p).mpr hi))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]

private lemma subgridFixedProj_add_select {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (S : Finset (Fin n × Fin n)) (hS : blockPixels hm i ⊆ S) (x : GridSpace n) (w : GridSpace m) :
    let U := (subgridProj S).comp (embedImageBlock hm i)
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ↥S) - U.comp U.adjoint) (subgridProj S x) + U w =
      subgridProj S (updateImageBlock hm i x w) := by
  intro U; ext p
  rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    adjoint_subgridProj_comp_embedImageBlock hm i S hS x]
  dsimp only [U]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, subgridProj_apply,
    embedImageBlock_apply, imageBlock_apply, updateImageBlock_apply]
  let q := p.1
  change x.ofLp q - (if ((blockPixelEquiv hm).symm q).1 = i then
      x.ofLp (blockPixelEquiv hm (i, ((blockPixelEquiv hm).symm q).2)) else 0) +
      (if ((blockPixelEquiv hm).symm q).1 = i then w.ofLp ((blockPixelEquiv hm).symm q).2 else 0) =
    if ((blockPixelEquiv hm).symm q).1 = i then w.ofLp ((blockPixelEquiv hm).symm q).2 else x.ofLp q
  split_ifs with h
  · have heq : blockPixelEquiv hm (i, ((blockPixelEquiv hm).symm q).2) = q := by
      rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [heq]; ring
  · ring

/-- Component selection operator `U_i^{+r} : ℝ^{|Θ_i|} →L[ℝ] ℝ^{|Φ_i|}`. -/
noncomputable def localBlockSelectR {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m) :
    EuclideanSpace ℝ ↥(blockTheta hm r i) →L[ℝ] EuclideanSpace ℝ ↥(blockPhi hm r i) :=
  (subgridProj (blockPhi hm r i)).comp (subgridEmbed (blockTheta hm r i))

/-- Adjoint identity `(U_i^{+r})ᵀ x_i^{+rr} = x_i^{+r}` on restricted subgrids. -/
@[simp] theorem adjoint_localBlockSelectR_subgridProj {n m : ℕ} (hm : m ∣ n) (r : ℕ)
    (i : BlockIdx n m) (x : GridSpace n) :
    (localBlockSelectR hm r i).adjoint (subgridProj (blockPhi hm r i) x) =
      subgridProj (blockTheta hm r i) x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, localBlockSelectR, ContinuousLinearMap.comp_apply,
    ← inner_subgridEmbed_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subgridProj_apply,
    subgridEmbed_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (blockTheta hm r i)),
    ← Finset.sum_attach (blockTheta hm r i)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [p.2, blockTheta_subset_blockPhi hm r i p.2]
  · intro p _ hp; simp [hp]

/-- Component selection operator `U_i : ℝ^{m²} →L[ℝ] ℝ^{|Φ_i|}`. -/
noncomputable def localBlockSelect {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m) :
    GridSpace m →L[ℝ] EuclideanSpace ℝ ↥(blockPhi hm r i) :=
  (subgridProj (blockPhi hm r i)).comp (embedImageBlock hm i)

/-- Adjoint identity `U_iᵀ x_i^{+rr} = x_i`. -/
@[simp] theorem adjoint_localBlockSelect_subgridProj {n m : ℕ} (hm : m ∣ n) (r : ℕ)
    (i : BlockIdx n m) (x : GridSpace n) :
    (localBlockSelect hm r i).adjoint (subgridProj (blockPhi hm r i) x) = imageBlock hm i x :=
  adjoint_subgridProj_comp_embedImageBlock hm i (blockPhi hm r i)
    (blockPixels_subset_blockPhi hm r i) x

/-- Orthogonal projector `P_i^{+rr} = I - U_i U_iᵀ` onto the fixed pixels in `Φ_i \ block_i`. -/
noncomputable def localBlockFixedProj {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m) :
    EuclideanSpace ℝ ↥(blockPhi hm r i) →L[ℝ] EuclideanSpace ℝ ↥(blockPhi hm r i) :=
  ContinuousLinearMap.id ℝ _ - (localBlockSelect hm r i).comp (localBlockSelect hm r i).adjoint

/-- Decomposing `subgridProj (blockPhi hm r i) (updateImageBlock hm i x w)` via `P_i^{+rr}` and
`U_i`. -/
theorem localBlockFixedProj_add_localBlockSelect {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) :
    localBlockFixedProj hm r i (subgridProj (blockPhi hm r i) x) + localBlockSelect hm r i w =
      subgridProj (blockPhi hm r i) (updateImageBlock hm i x w) :=
  subgridFixedProj_add_select hm i (blockPhi hm r i) (blockPixels_subset_blockPhi hm r i) x w

/-- Local block forward operator `A_i = (U_i^{+r})ᵀ A_i^{+rr} U_i` (`\label{eq:Aj}`). -/
noncomputable def localBlockMat {n m : ℕ} (hm : m ∣ n) (r : ℕ) (A : GridMat n) (i : BlockIdx n m) :
    GridSpace m →L[ℝ] EuclideanSpace ℝ ↥(blockTheta hm r i) :=
  ((localBlockSelectR hm r i).adjoint).comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (subgridMatrix (blockPhi hm r i) (blockPhi hm r i) A)).comp
      (localBlockSelect hm r i))

/-- Local block right-hand side `y^{k,i-1} = y_i^{+r} - (U_i^{+r})ᵀ A_i^{+rr} P_i^{+rr} x_i^{+rr}`
(`\label{eq:byk}`). -/
noncomputable def localBlockRHS {n m : ℕ} (hm : m ∣ n) (r : ℕ) (A : GridMat n) (y : GridSpace n)
    (i : BlockIdx n m) (x : GridSpace n) : EuclideanSpace ℝ ↥(blockTheta hm r i) :=
  subgridProj (blockTheta hm r i) y -
    (localBlockSelectR hm r i).adjoint
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (subgridMatrix (blockPhi hm r i) (blockPhi hm r i) A)
        (localBlockFixedProj hm r i (subgridProj (blockPhi hm r i) x)))

/-- Local block likelihood potential `l^{k,i-1}(w) = (λ/2) ‖y^{k,i-1} - A_i w‖²`
(`\label{eq:block_like}`). -/
noncomputable def localBlockLikelihood {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam : ℝ) (A : GridMat n)
    (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) : ℝ :=
  (lam / 2) * ‖localBlockRHS hm r A y i x - localBlockMat hm r A i w‖ ^ 2

/-- Unapplied defining formula for `localBlockLikelihood`. -/
theorem localBlockLikelihood_def {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam : ℝ) (A : GridMat n)
    (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n) :
    localBlockLikelihood hm r lam A y i x =
      fun w ↦ (lam / 2) * ‖localBlockRHS hm r A y i x - localBlockMat hm r A i w‖ ^ 2 := by rfl

/-- Local block likelihood gradient `-λ A_iᵀ (y^{k,i-1} - A_i w)` (`\label{eq:block_like_grad}`). -/
noncomputable def localBlockLikelihoodGrad {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam : ℝ) (A : GridMat n)
    (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) : GridSpace m :=
  (-lam) • (localBlockMat hm r A i).adjoint (localBlockRHS hm r A y i x - localBlockMat hm r A i w)

/-- Defining formula for `localBlockLikelihoodGrad`. -/
theorem localBlockLikelihoodGrad_def {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam : ℝ) (A : GridMat n)
    (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) :
    localBlockLikelihoodGrad hm r lam A y i x w =
      (-lam) • (localBlockMat hm r A i).adjoint
        (localBlockRHS hm r A y i x - localBlockMat hm r A i w) := by rfl

private lemma adjoint_localBlockSelectR_apply {n m : ℕ} (hm : m ∣ n) (r : ℕ) (i : BlockIdx n m)
    (z : EuclideanSpace ℝ ↥(blockPhi hm r i)) (p : ↥(blockTheta hm r i)) :
    ((localBlockSelectR hm r i).adjoint z).ofLp p =
      z.ofLp ⟨p.1, blockTheta_subset_blockPhi hm r i p.2⟩ := by
  have h1 := adjoint_localBlockSelectR_subgridProj hm r i (subgridEmbed (blockPhi hm r i) z)
  rw [subgridProj_subgridEmbed_same] at h1
  rw [h1, subgridProj_apply, subgridEmbed_apply]; split_ifs with hp
  · rfl
  · exact absurd (blockTheta_subset_blockPhi hm r i p.2) hp

/-- Under `HasPSFLocality r A`, the local residual `y^{k,i-1} - A_i w` equals the restriction of
the global residual `y - A (updateImageBlock hm i x w)` to `Θ_i`. -/
theorem localBlockRHS_sub_localBlockMat {n m r : ℕ} (hm : m ∣ n) {A : GridMat n}
    (hA : HasPSFLocality r A) (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n)
    (w : GridSpace m) :
    localBlockRHS hm r A y i x - localBlockMat hm r A i w =
      subgridProj (blockTheta hm r i)
        (y - Matrix.toEuclideanCLM (𝕜 := ℝ) A (updateImageBlock hm i x w)) := by
  have hlin : localBlockRHS hm r A y i x - localBlockMat hm r A i w =
      subgridProj (blockTheta hm r i) y -
        (localBlockSelectR hm r i).adjoint
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (subgridMatrix (blockPhi hm r i) (blockPhi hm r i) A)
            (subgridProj (blockPhi hm r i) (updateImageBlock hm i x w))) := by
    rw [localBlockRHS, localBlockMat, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, sub_sub, ← map_add, ← map_add,
      localBlockFixedProj_add_localBlockSelect]
  rw [hlin]; ext p
  rw [WithLp.ofLp_sub, Pi.sub_apply, subgridProj_apply, subgridProj_apply, WithLp.ofLp_sub,
    Pi.sub_apply, adjoint_localBlockSelectR_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM]
  congr 1; simp only [Matrix.mulVec, dotProduct, subgridMatrix_apply, subgridProj_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (blockPhi hm r i)),
    ← Finset.sum_attach (blockPhi hm r i)]
  · rfl
  · intro q _ hq
    have hnot : ¬ IsWithinChebyshevRadius r p.1 q := fun hpq ↦ by
      rcases (mem_blockTheta hm r i p.1).mp p.2 with ⟨u, hu⟩
      exact hq ((mem_blockPhi hm r i q).mpr ⟨u, two_mul r ▸ hu.trans_add hpq⟩)
    rw [(hasPSFLocality_iff r A).mp hA p.1 q hnot, zero_mul]

/-- The difference between `localBlockLikelihood` and the global block likelihood potential is
strictly constant in `w`. -/
theorem localBlockLikelihood_sub_blockPotential_const {n m r : ℕ} (hm : m ∣ n) {lam : ℝ}
    {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (i : BlockIdx n m)
    (x : GridSpace n) (w₁ w₂ : GridSpace m) :
    localBlockLikelihood hm r lam A y i x w₁ -
        blockPotential hm (likelihoodPotential lam A y) i x w₁ =
      localBlockLikelihood hm r lam A y i x w₂ -
        blockPotential hm (likelihoodPotential lam A y) i x w₂ := by
  have hexp : ∀ w : GridSpace m,
      localBlockLikelihood hm r lam A y i x w -
          blockPotential hm (likelihoodPotential lam A y) i x w =
        -(lam / 2) * ∑ β ∈ (blockTheta hm r i)ᶜ, (y.ofLp β - (A *ᵥ x.ofLp) β) ^ 2 := fun w ↦ by
    rw [localBlockLikelihood, localBlockRHS_sub_localBlockMat hm hA, blockPotential_apply,
      likelihoodPotential_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [subgridProj_apply, WithLp.ofLp_sub, Pi.sub_apply, Matrix.ofLp_toEuclideanCLM]
    rw [Finset.sum_coe_sort (blockTheta hm r i)
      (fun β ↦ (y.ofLp β - (A *ᵥ (updateImageBlock hm i x w).ofLp) β) ^ 2),
      ← Finset.sum_add_sum_compl (blockTheta hm r i)]
    have hcompl : ∑ β ∈ (blockTheta hm r i)ᶜ,
        (y.ofLp β - (A *ᵥ (updateImageBlock hm i x w).ofLp) β) ^ 2 =
        ∑ β ∈ (blockTheta hm r i)ᶜ, (y.ofLp β - (A *ᵥ x.ofLp) β) ^ 2 :=
      Finset.sum_congr rfl fun β hβ ↦ congrArg (fun t ↦ (y.ofLp β - t) ^ 2) <|
        mulVec_eq_of_eqOn_chebyshev hA β fun γ hγ ↦ by
          have hnot : ((blockPixelEquiv hm).symm γ).1 ≠ i := fun hi ↦ by
            refine (Finset.mem_compl.mp hβ)
              ((mem_blockTheta hm r i β).mpr ⟨((blockPixelEquiv hm).symm γ).2, ?_⟩)
            have hγeq : blockPixelEquiv hm (i, ((blockPixelEquiv hm).symm γ).2) = γ := by
              rw [← hi, Prod.mk.eta, Equiv.apply_symm_apply]
            exact hγeq.symm ▸ hγ.symm
          rw [updateImageBlock_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    rw [hcompl]; ring
  rw [hexp w₁, hexp w₂]

/-- Exact `HasGradientAt` formula for `localBlockLikelihood` (`\label{eq:block_like_grad}`). -/
theorem hasGradientAt_localBlockLikelihood {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam : ℝ)
    (A : GridMat n) (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) :
    HasGradientAt (localBlockLikelihood hm r lam A y i x)
      (localBlockLikelihoodGrad hm r lam A y i x w) w := by
  let L := localBlockMat hm r A i
  let rhs := localBlockRHS hm r A y i x
  have heq : localBlockLikelihood hm r lam A y i x = fun z ↦ (lam / 2) * ‖L z - rhs‖ ^ 2 := by
    ext z; rw [localBlockLikelihood, norm_sub_rev]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine (((hasGradientAt_norm_sq_sub rhs (L w)).hasFDerivAt.comp w L.hasFDerivAt).const_mul
    (lam / 2)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    localBlockLikelihoodGrad_def, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    smul_eq_mul, inner_sub_left, L, rhs]
  ring

/-- `localBlockLikelihoodGrad` equals the exact gradient of `localBlockLikelihood` and also equals
the block-projected gradient of `likelihoodPotential` under `HasPSFLocality r A`. -/
theorem localBlockLikelihoodGrad_eq_gradient {n m r : ℕ} (hm : m ∣ n) (lam : ℝ) {A : GridMat n}
    (hA : HasPSFLocality r A) (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n)
    (w : GridSpace m) :
    localBlockLikelihoodGrad hm r lam A y i x w = ∇ (localBlockLikelihood hm r lam A y i x) w ∧
      localBlockLikelihoodGrad hm r lam A y i x w =
        imageBlock hm i (∇ (likelihoodPotential lam A y) (updateImageBlock hm i x w)) := by
  have hg1 : localBlockLikelihoodGrad hm r lam A y i x w =
      ∇ (localBlockLikelihood hm r lam A y i x) w :=
    (hasGradientAt_localBlockLikelihood hm r lam A y i x w).gradient.symm
  have hconst : localBlockLikelihood hm r lam A y i x =
      fun z ↦ blockPotential hm (likelihoodPotential lam A y) i x z +
        (localBlockLikelihood hm r lam A y i x 0 -
          blockPotential hm (likelihoodPotential lam A y) i x 0) := by
    ext z; linarith [localBlockLikelihood_sub_blockPotential_const hm (lam := lam) hA y i x z 0]
  have hdiff : DifferentiableAt ℝ (likelihoodPotential lam A y) (updateImageBlock hm i x w) :=
    ((contDiff_likelihoodPotential lam A y).differentiable (by simp)) _
  have hg2 : HasGradientAt (localBlockLikelihood hm r lam A y i x)
      (imageBlock hm i (∇ (likelihoodPotential lam A y) (updateImageBlock hm i x w))) w := by
    rw [hconst]; exact (hasGradientAt_blockPotential hm i x w hdiff).add_const _
  exact ⟨hg1, hg1.trans hg2.gradient⟩

end LocalBlockLikelihood

/-! ### Section 4: Local Block Prior, Erratum Refutation, and Local MLwG Kernel -/

section LocalBlockPrior

/-- Selection operator `W_i : ℝ^{m²} →L[ℝ] ℝ^{|x_i^{+1}|}` embedding block `i` into its `1`-pixel
extended frame `blockFrameOne hm i`. -/
noncomputable def localPriorSelect {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) :
    GridSpace m →L[ℝ] EuclideanSpace ℝ ↥(blockFrameOne hm i) :=
  (subgridProj (blockFrameOne hm i)).comp (embedImageBlock hm i)

/-- Adjoint identity `W_iᵀ x_i^{+1} = x_i`. -/
@[simp] theorem adjoint_localPriorSelect_subgridProj {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (x : GridSpace n) :
    (localPriorSelect hm i).adjoint (subgridProj (blockFrameOne hm i) x) = imageBlock hm i x :=
  adjoint_subgridProj_comp_embedImageBlock hm i (blockFrameOne hm i)
    (blockPixels_subset_blockTheta hm 1 i) x

/-- Orthogonal projector `P_i^{+1} = I - W_i W_iᵀ` onto the fixed `1`-pixel border around block
`i`. -/
noncomputable def localPriorFixedProj {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) :
    EuclideanSpace ℝ ↥(blockFrameOne hm i) →L[ℝ] EuclideanSpace ℝ ↥(blockFrameOne hm i) :=
  ContinuousLinearMap.id ℝ _ - (localPriorSelect hm i).comp (localPriorSelect hm i).adjoint

/-- Decomposing `subgridProj (blockFrameOne hm i) (updateImageBlock hm i x w)` via `P_i^{+1}` and
`W_i`. -/
theorem localPriorFixedProj_add_localPriorSelect {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) :
    localPriorFixedProj hm i (subgridProj (blockFrameOne hm i) x) + localPriorSelect hm i w =
      subgridProj (blockFrameOne hm i) (updateImageBlock hm i x w) :=
  subgridFixedProj_add_select hm i (blockFrameOne hm i) (blockPixels_subset_blockTheta hm 1 i) x w

/-- Local vertical difference operator `D_i^{(v)} = D_i^{+1,(v)} W_i` on `blockFrameOne hm i`. -/
noncomputable def localBlockVertDiff {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) :
    GridSpace m →L[ℝ] EuclideanSpace ℝ ↥(blockFrameOne hm i) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (subgridMatrix (blockFrameOne hm i) (blockFrameOne hm i) (vertDiff n))).comp
    (localPriorSelect hm i)

/-- Local horizontal difference operator `D_i^{(h)} = D_i^{+1,(h)} W_i` on `blockFrameOne hm i`. -/
noncomputable def localBlockHorizDiff {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) :
    GridSpace m →L[ℝ] EuclideanSpace ℝ ↥(blockFrameOne hm i) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (subgridMatrix (blockFrameOne hm i) (blockFrameOne hm i) (horizDiff n))).comp
    (localPriorSelect hm i)

/-- Fixed vertical boundary vector `b_i^{(v)} = D_i^{+1,(v)} P_i^{+1} x_i^{+1}`. -/
noncomputable def localBlockVertBdry {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) (x : GridSpace n) :
    EuclideanSpace ℝ ↥(blockFrameOne hm i) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ)
    (subgridMatrix (blockFrameOne hm i) (blockFrameOne hm i) (vertDiff n))
    (localPriorFixedProj hm i (subgridProj (blockFrameOne hm i) x))

/-- Fixed horizontal boundary vector `b_i^{(h)} = D_i^{+1,(h)} P_i^{+1} x_i^{+1}`. -/
noncomputable def localBlockHorizBdry {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m) (x : GridSpace n) :
    EuclideanSpace ℝ ↥(blockFrameOne hm i) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ)
    (subgridMatrix (blockFrameOne hm i) (blockFrameOne hm i) (horizDiff n))
    (localPriorFixedProj hm i (subgridProj (blockFrameOne hm i) x))

/-- Local block prior potential `φ_ε^{k,i-1}(w)` (`\label{eq:block_pr}`). -/
noncomputable def localBlockPrior {n m : ℕ} (hm : m ∣ n) (δ ε : ℝ) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) : ℝ :=
  δ * ∑ α : ↥(blockFrameOne hm i),
    Real.sqrt (((localBlockVertDiff hm i w + localBlockVertBdry hm i x).ofLp α) ^ 2 +
      ((localBlockHorizDiff hm i w + localBlockHorizBdry hm i x).ofLp α) ^ 2 + ε)

/-- Unapplied defining formula for `localBlockPrior`. -/
theorem localBlockPrior_def {n m : ℕ} (hm : m ∣ n) (δ ε : ℝ) (i : BlockIdx n m) (x : GridSpace n) :
    localBlockPrior hm δ ε i x = fun w ↦
      δ * ∑ α : ↥(blockFrameOne hm i),
        Real.sqrt (((localBlockVertDiff hm i w + localBlockVertBdry hm i x).ofLp α) ^ 2 +
          ((localBlockHorizDiff hm i w + localBlockHorizBdry hm i x).ofLp α) ^ 2 + ε) := by rfl

/-- Exact formula printed in `\label{eq:block_pr_grad}` (`final.tex`, lines 626–634), omitting the
leading prior weight `δ`. -/
noncomputable def localBlockPriorGradPaper {n m : ℕ} (hm : m ∣ n) (ε : ℝ) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) : GridSpace m :=
  let v := localBlockVertDiff hm i w + localBlockVertBdry hm i x
  let h := localBlockHorizDiff hm i w + localBlockHorizBdry hm i x
  let denom := fun α : ↥(blockFrameOne hm i) ↦
    Real.sqrt ((v.ofLp α) ^ 2 + (h.ofLp α) ^ 2 + ε)
  (localBlockVertDiff hm i).adjoint (WithLp.toLp 2 fun α ↦ (denom α)⁻¹ * v.ofLp α) +
    (localBlockHorizDiff hm i).adjoint (WithLp.toLp 2 fun α ↦ (denom α)⁻¹ * h.ofLp α)

/-- Repaired local block prior gradient restoring the missing factor `δ` in
`\label{eq:block_pr_grad}`. -/
noncomputable def localBlockPriorGrad {n m : ℕ} (hm : m ∣ n) (δ ε : ℝ) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) : GridSpace m :=
  δ • localBlockPriorGradPaper hm ε i x w

/-- Defining formula for `localBlockPriorGrad`. -/
theorem localBlockPriorGrad_def {n m : ℕ} (hm : m ∣ n) (δ ε : ℝ) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) :
    localBlockPriorGrad hm δ ε i x w = δ • localBlockPriorGradPaper hm ε i x w := by rfl

private lemma localBlockVertDiff_add_bdry_of_active {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) (α : ↥(blockFrameOne hm i))
    (hα : α.1 ∈ blockActivePixels hm i) :
    (localBlockVertDiff hm i w + localBlockVertBdry hm i x).ofLp α =
      (vertDiff n *ᵥ (updateImageBlock hm i x w).ofLp) α.1 := by
  have hcomb : localBlockVertDiff hm i w + localBlockVertBdry hm i x =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (subgridMatrix (blockFrameOne hm i) (blockFrameOne hm i) (vertDiff n))
        (subgridProj (blockFrameOne hm i) (updateImageBlock hm i x w)) := by
    rw [localBlockVertDiff, localBlockVertBdry, ContinuousLinearMap.comp_apply, ← map_add,
      add_comm, localPriorFixedProj_add_localPriorSelect]
  rw [hcomb, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, subgridMatrix_apply, subgridProj_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (blockFrameOne hm i)),
    ← Finset.sum_attach (blockFrameOne hm i)]
  · rfl
  · intro β _ hβ
    obtain ⟨hm_pos, hc1, hc2, hr1, hr2⟩ := mem_blockActivePixels_coord_bounds hm hα
    have hzero : vertDiff n α.1 β = 0 := by
      rw [vertDiff_apply, finDiff1D_apply]; split_ifs with h1 h2 h3
      · exfalso; exact hβ (by rw [show β = α.1 from Prod.ext h1.symm h2.symm]; exact α.2)
      · exfalso; have := congrArg Fin.val h1
        exact hβ (mem_blockFrameOne_of_bounds hm hm_pos (by omega) (by omega) (by omega) (by omega))
      · rfl
      · rfl
    rw [hzero, zero_mul]

private lemma localBlockHorizDiff_add_bdry_of_active {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) (α : ↥(blockFrameOne hm i))
    (hα : α.1 ∈ blockActivePixels hm i) :
    (localBlockHorizDiff hm i w + localBlockHorizBdry hm i x).ofLp α =
      (horizDiff n *ᵥ (updateImageBlock hm i x w).ofLp) α.1 := by
  have hcomb : localBlockHorizDiff hm i w + localBlockHorizBdry hm i x =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (subgridMatrix (blockFrameOne hm i) (blockFrameOne hm i) (horizDiff n))
        (subgridProj (blockFrameOne hm i) (updateImageBlock hm i x w)) := by
    rw [localBlockHorizDiff, localBlockHorizBdry, ContinuousLinearMap.comp_apply, ← map_add,
      add_comm, localPriorFixedProj_add_localPriorSelect]
  rw [hcomb, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, subgridMatrix_apply, subgridProj_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (blockFrameOne hm i)),
    ← Finset.sum_attach (blockFrameOne hm i)]
  · rfl
  · intro β _ hβ
    obtain ⟨hm_pos, hc1, hc2, hr1, hr2⟩ := mem_blockActivePixels_coord_bounds hm hα
    have hzero : horizDiff n α.1 β = 0 := by
      rw [horizDiff_apply, finDiff1D_apply]; split_ifs with h2 h1 h3
      · exfalso; exact hβ (by rw [show β = α.1 from Prod.ext h1.symm h2.symm]; exact α.2)
      · exfalso; have := congrArg Fin.val h2
        exact hβ (mem_blockFrameOne_of_bounds hm hm_pos (by omega) (by omega) (by omega) (by omega))
      · rfl
      · rfl
    rw [hzero, zero_mul]

private lemma localBlockDiff_eq_zero_of_notMem_active {n m : ℕ} (hm : m ∣ n) (i : BlockIdx n m)
    (w : GridSpace m) (α : ↥(blockFrameOne hm i)) (hα : α.1 ∉ blockActivePixels hm i) :
    (localBlockVertDiff hm i w).ofLp α = 0 ∧ (localBlockHorizDiff hm i w).ofLp α = 0 := by
  rw [mem_blockActivePixels, not_or, not_ne_iff, not_ne_iff] at hα
  have haux : ∀ M : GridMat n, imageBlock hm i (WithLp.toLp 2 (M α.1)) = 0 →
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (subgridMatrix (blockFrameOne hm i) (blockFrameOne hm i) M)
        (localPriorSelect hm i w)).ofLp α = 0 := fun M hM ↦ by
    rw [Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct, subgridMatrix_apply, localPriorSelect,
      ContinuousLinearMap.comp_apply, subgridProj_apply, embedImageBlock_apply]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    let q := β.1
    change M α.1 q * (if ((blockPixelEquiv hm).symm q).1 = i then
      w.ofLp ((blockPixelEquiv hm).symm q).2 else 0) = 0
    split_ifs with hb
    · have h0 := congr_fun (congr_arg WithLp.ofLp hM) ((blockPixelEquiv hm).symm q).2
      rw [imageBlock_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] at h0
      have hqeq : blockPixelEquiv hm (i, ((blockPixelEquiv hm).symm q).2) = q := by
        rw [← hb, Prod.mk.eta, Equiv.apply_symm_apply]
      rw [hqeq] at h0; rw [h0, zero_mul]
    · rw [mul_zero]
  exact ⟨haux (vertDiff n) hα.1, haux (horizDiff n) hα.2⟩

/-- The difference between `localBlockPrior` and the global block smoothed TV potential is
strictly constant in `w`. -/
theorem localBlockPrior_sub_blockPotential_const {n m : ℕ} (hm : m ∣ n) (δ ε : ℝ)
    (i : BlockIdx n m) (x : GridSpace n) (w₁ w₂ : GridSpace m) :
    localBlockPrior hm δ ε i x w₁ - blockPotential hm (smoothedTVPotential δ ε) i x w₁ =
      localBlockPrior hm δ ε i x w₂ - blockPotential hm (smoothedTVPotential δ ε) i x w₂ := by
  classical
  let actSub : Finset ↥(blockFrameOne hm i) :=
    Finset.univ.filter fun α ↦ α.1 ∈ blockActivePixels hm i
  have hloc : ∀ w : GridSpace m,
      localBlockPrior hm δ ε i x w =
        δ * ∑ α ∈ blockActivePixels hm i,
            Real.sqrt (‖pixelDiffVec α (updateImageBlock hm i x w)‖ ^ 2 + ε) +
        δ * ∑ α ∈ actSubᶜ,
            Real.sqrt (((localBlockVertBdry hm i x).ofLp α) ^ 2 +
              ((localBlockHorizBdry hm i x).ofLp α) ^ 2 + ε) := fun w ↦ by
    rw [localBlockPrior, ← Finset.sum_add_sum_compl actSub, mul_add]
    congr 1
    · congr 1
      refine Finset.sum_bij (fun (α : ↥(blockFrameOne hm i)) _ ↦ α.1)
        (fun α hα ↦ (Finset.mem_filter.mp hα).2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun β hβ ↦ ⟨⟨β, blockActivePixels_subset_blockFrameOne hm i hβ⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩, rfl⟩)
        (fun α hα ↦ by
          have hact : α.1 ∈ blockActivePixels hm i := (Finset.mem_filter.mp hα).2
          rw [localBlockVertDiff_add_bdry_of_active hm i x w α hact,
            localBlockHorizDiff_add_bdry_of_active hm i x w α hact, norm_pixelDiffVec_sq])
    · congr 1; refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hnot : α.1 ∉ blockActivePixels hm i := fun hm' ↦
        Finset.mem_compl.mp hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)
      obtain ⟨hv0, hh0⟩ := localBlockDiff_eq_zero_of_notMem_active hm i w α hnot
      simp only [WithLp.ofLp_add, Pi.add_apply, hv0, hh0, zero_add]
  have hglob : ∀ w : GridSpace m,
      blockPotential hm (smoothedTVPotential δ ε) i x w =
        δ * ∑ α ∈ blockActivePixels hm i,
            Real.sqrt (‖pixelDiffVec α (updateImageBlock hm i x w)‖ ^ 2 + ε) +
        δ * ∑ α ∈ (blockActivePixels hm i)ᶜ,
            Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) := fun w ↦ by
    rw [blockPotential_apply, smoothedTVPotential_def,
      ← Finset.sum_add_sum_compl (blockActivePixels hm i), mul_add]
    congr 2; refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hzero : pixelDiffVec α (embedImageBlock hm i (w - imageBlock hm i x)) = 0 := by
      rw [pixelDiffVec_def]
      exact pixelDiffCLM_embedImageBlock_eq_zero_of_notMem hm (Finset.mem_compl.mp hα) _
    have heq : pixelDiffVec α (updateImageBlock hm i x w) = pixelDiffVec α x := by
      rw [updateImageBlock_def, pixelDiffVec_def, map_add, ← pixelDiffVec_def, ← pixelDiffVec_def,
        hzero, add_zero]
    rw [heq]
  rw [hloc w₁, hglob w₁, hloc w₂, hglob w₂]; ring

/-- Exact `HasGradientAt` formula for `localBlockPrior hm δ ε i x` (`0 < ε`), showing that the
repaired `localBlockPriorGrad` is the true Euclidean gradient. -/
theorem hasGradientAt_localBlockPrior {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) :
    HasGradientAt (localBlockPrior hm δ ε i x) (localBlockPriorGrad hm δ ε i x w) w := by
  let Dv := localBlockVertDiff hm i; let Dh := localBlockHorizDiff hm i
  let bv := localBlockVertBdry hm i x; let bh := localBlockHorizBdry hm i x
  let pairCLM (α : ↥(blockFrameOne hm i)) : GridSpace m →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ !₂[(Dv u).ofLp α, (Dh u).ofLp α]
        map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp
        map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp }
  let pairOff (α : ↥(blockFrameOne hm i)) : EuclideanSpace ℝ (Fin 2) := !₂[bv.ofLp α, bh.ofLp α]
  have hfun : localBlockPrior hm δ ε i x = fun z ↦
      δ * ∑ α : ↥(blockFrameOne hm i), smoothNormKernel ε (pairCLM α z + pairOff α) := by
    ext z; rw [localBlockPrior]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smoothNormKernel_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ α : ↥(blockFrameOne hm i),
      HasFDerivAt (fun z ↦ smoothNormKernel ε (pairCLM α z + pairOff α))
        (InnerProductSpace.toDual ℝ (GridSpace m)
          ((smoothNormKernel ε (pairCLM α w + pairOff α))⁻¹ •
            (pairCLM α).adjoint (pairCLM α w + pairOff α))) w := fun α ↦ by
    have haff : HasFDerivAt (fun z ↦ pairCLM α z + pairOff α) (pairCLM α) w :=
      (pairCLM α).hasFDerivAt.add_const (pairOff α)
    refine ((hasGradientAt_smoothNormKernel hε _).hasFDerivAt.comp w haff).congr_fderiv ?_
    ext u; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  refine ((HasFDerivAt.fun_sum fun α _ ↦ hterm α).const_mul δ).congr_fderiv ?_
  ext u
  rw [smul_apply, sum_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    localBlockPriorGrad_def, localBlockPriorGradPaper, real_inner_smul_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  congr 1
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsq : smoothNormKernel ε (pairCLM α w + pairOff α) =
      Real.sqrt (((Dv w + bv).ofLp α) ^ 2 + ((Dh w + bh).ofLp α) ^ 2 + ε) := by
    rw [smoothNormKernel_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  rw [hsq]
  change (Real.sqrt (((Dv w + bv).ofLp α) ^ 2 + ((Dh w + bh).ofLp α) ^ 2 + ε))⁻¹ *
      ((Dv u).ofLp α * (Dv w + bv).ofLp α + (Dh u).ofLp α * (Dh w + bh).ofLp α) =
    (Dv u).ofLp α * ((Real.sqrt (((Dv w + bv).ofLp α) ^ 2 +
        ((Dh w + bh).ofLp α) ^ 2 + ε))⁻¹ * (Dv w + bv).ofLp α) +
    (Dh u).ofLp α * ((Real.sqrt (((Dv w + bv).ofLp α) ^ 2 +
        ((Dh w + bh).ofLp α) ^ 2 + ε))⁻¹ * (Dh w + bh).ofLp α)
  ring

/-- `localBlockPriorGrad` equals the exact gradient of `localBlockPrior` (`0 < ε`). -/
theorem localBlockPriorGrad_eq_local_gradient {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) :
    localBlockPriorGrad hm δ ε i x w = ∇ (localBlockPrior hm δ ε i x) w :=
  (hasGradientAt_localBlockPrior hm δ hε i x w).gradient.symm

/-- Repaired local block prior gradient equals the exact block-projected global smoothed TV
gradient `imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x w))` for all `w`
and `0 < ε`. -/
theorem localBlockPriorGrad_eq_gradient {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) :
    localBlockPriorGrad hm δ ε i x w =
      imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x w)) := by
  have hconst : localBlockPrior hm δ ε i x =
      fun z ↦ blockPotential hm (smoothedTVPotential δ ε) i x z +
        (localBlockPrior hm δ ε i x 0 - blockPotential hm (smoothedTVPotential δ ε) i x 0) := by
    ext z; linarith [localBlockPrior_sub_blockPotential_const hm δ ε i x z 0]
  have hdiff : DifferentiableAt ℝ (smoothedTVPotential δ ε) (updateImageBlock hm i x w) :=
    ((contDiff_smoothedTVPotential δ hε).differentiable (by simp)) _
  have hg2 : HasGradientAt (localBlockPrior hm δ ε i x)
      (imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x w))) w := by
    rw [hconst]; exact (hasGradientAt_blockPotential hm i x w hdiff).add_const _
  exact (localBlockPriorGrad_eq_local_gradient hm δ hε i x w).trans hg2.gradient

/-- Counterexample witness refuting `\label{eq:block_pr_grad}` (`final.tex`, lines 626–634): on a
concrete `2 × 2` image (`n = 2`, `m = 1`, `δ = 2`, `ε = 1`), the printed formula
`localBlockPriorGradPaper` (missing the factor `δ`) differs from `∇ (localBlockPrior ...)`. -/
theorem exists_localBlockPriorGradPaper_ne_gradient :
    ∃ (hm : 1 ∣ 2) (δ ε : ℝ) (i : BlockIdx 2 1) (x : GridSpace 2) (w : GridSpace 1),
      0 < δ ∧ 0 < ε ∧
        localBlockPriorGradPaper hm ε i x w ≠ ∇ (localBlockPrior hm δ ε i x) w := by
  let hm : 1 ∣ 2 := ⟨2, rfl⟩; let i : BlockIdx 2 1 := (0, 0)
  let x : GridSpace 2 := 0; let w : GridSpace 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  refine ⟨hm, 2, 1, i, x, w, by norm_num, by norm_num, fun heq ↦ ?_⟩
  rw [← localBlockPriorGrad_eq_local_gradient hm 2 (by norm_num : (0 : ℝ) < 1) i x w,
    localBlockPriorGrad_def] at heq
  have hzero : localBlockPriorGradPaper hm 1 i x w = 0 := by
    have hsub := sub_eq_zero.mpr heq.symm; rwa [two_smul, add_sub_cancel_right] at hsub
  have hinner_zero : ⟪localBlockPriorGradPaper hm 1 i x w, w⟫_ℝ = 0 := by
    rw [hzero, inner_zero_left]
  have hbdry_v : localBlockVertBdry hm i x = 0 := by simp [localBlockVertBdry, x]
  have hbdry_h : localBlockHorizBdry hm i x = 0 := by simp [localBlockHorizBdry, x]
  let v := localBlockVertDiff hm i w; let h := localBlockHorizDiff hm i w
  have hinner_pos : 0 < ⟪localBlockPriorGradPaper hm 1 i x w, w⟫_ℝ := by
    dsimp only [localBlockPriorGradPaper]
    rw [hbdry_v, hbdry_h, add_zero, add_zero, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib]
    let p0 : Fin 2 × Fin 2 := (0, 0)
    have hp0 : p0 ∈ blockFrameOne hm i :=
      (mem_blockFrameOne hm i p0).mpr ⟨(0, 0), isWithinChebyshevRadius_refl 1 _⟩
    have halg : ∀ α : ↥(blockFrameOne hm i),
        v.ofLp α * ((Real.sqrt (v.ofLp α ^ 2 + h.ofLp α ^ 2 + 1))⁻¹ * v.ofLp α) +
        h.ofLp α * ((Real.sqrt (v.ofLp α ^ 2 + h.ofLp α ^ 2 + 1))⁻¹ * h.ofLp α) =
        (Real.sqrt (v.ofLp α ^ 2 + h.ofLp α ^ 2 + 1))⁻¹ * (v.ofLp α ^ 2 + h.ofLp α ^ 2) :=
      fun _ ↦ by ring
    refine Finset.sum_pos' (fun α _ ↦ by rw [halg α]; positivity)
      ⟨⟨p0, hp0⟩, Finset.mem_univ _, ?_⟩
    have hb00 : blockPixelEquiv hm (i, (0, 0)) = p0 := by ext <;> rfl
    have hs00 : ((blockPixelEquiv hm).symm p0).1 = i := by
      rw [← hb00]; exact congrArg Prod.fst ((blockPixelEquiv hm).symm_apply_apply (i, (0, 0)))
    have hp01 : (p0.1, (⟨p0.2.1 + 1, by decide⟩ : Fin 2)) = (0, 1) := rfl
    have hs01 : ((blockPixelEquiv hm).symm (0, (1 : Fin 2))).1 ≠ i := fun heq ↦
      absurd (congrArg (fun q : BlockIdx 2 1 ↦ q.2.1) heq) (by decide)
    have hact : p0 ∈ blockActivePixels hm i := by
      rw [mem_blockActivePixels]; left; intro h0
      have hc := congr_fun (congr_arg WithLp.ofLp h0) (0, 0)
      rw [imageBlock_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply, hb00] at hc
      norm_num [vertDiff_apply, finDiff1D_apply, p0] at hc
    have hv0 : v.ofLp ⟨p0, hp0⟩ = -1 := by
      have h1 := localBlockVertDiff_add_bdry_of_active hm i x w ⟨p0, hp0⟩ hact
      rw [hbdry_v, add_zero] at h1
      rw [h1, vertDiff_mulVec_of_lt _ p0 (by decide), hp01, updateImageBlock_apply,
        updateImageBlock_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hs01,
        ite_eq_left_iff.mpr fun h ↦ absurd hs00 h]
      norm_num [x, w]
    change 0 < _; rw [halg ⟨p0, hp0⟩, hv0]; positivity
  linarith

/-- Combined local block potential `l^{k,i-1}(w) + φ_ε^{k,i-1}(w)` (`\label{eq:loc_block_dens}`). -/
noncomputable def localBlockPotential {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) : ℝ :=
  localBlockLikelihood hm r lam A y i x w + localBlockPrior hm δ ε i x w

/-- Combined local block gradient `∇ l^{k,i-1}(w) + ∇ φ_ε^{k,i-1}(w)`. -/
noncomputable def localBlockGrad {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (i : BlockIdx n m) (x : GridSpace n) (w : GridSpace m) : GridSpace m :=
  localBlockLikelihoodGrad hm r lam A y i x w + localBlockPriorGrad hm δ ε i x w

/-- When `1 ≤ r` and `x, x'` agree on `blockPhi hm r i`, `localBlockPotential` agrees at `x` and
`x'`. -/
theorem localBlockPotential_eq_of_eqOn_blockPhi {n m r : ℕ} (hm : m ∣ n) (hr : 1 ≤ r)
    (lam δ ε : ℝ) (A : GridMat n) (y : GridSpace n) (i : BlockIdx n m) {x x' : GridSpace n}
    (h : ∀ p ∈ blockPhi hm r i, x.ofLp p = x'.ofLp p) :
    localBlockPotential hm r lam δ ε A y i x = localBlockPotential hm r lam δ ε A y i x' := by
  have hphi : subgridProj (blockPhi hm r i) x = subgridProj (blockPhi hm r i) x' := by
    ext p; exact h p.1 p.2
  have hf1 : subgridProj (blockFrameOne hm i) x = subgridProj (blockFrameOne hm i) x' := by
    ext p; exact h p.1 (blockFrameOne_subset_blockPhi hm hr i p.2)
  ext w; simp only [localBlockPotential, localBlockLikelihood, localBlockRHS, localBlockPrior,
    localBlockVertBdry, localBlockHorizBdry, hphi, hf1]

/-- When `1 ≤ r` and `x, x'` agree on `blockPhi hm r i`, `localBlockGrad` agrees at `x` and
`x'`. -/
theorem localBlockGrad_eq_of_eqOn_blockPhi {n m r : ℕ} (hm : m ∣ n) (hr : 1 ≤ r) (lam δ ε : ℝ)
    (A : GridMat n) (y : GridSpace n) (i : BlockIdx n m) {x x' : GridSpace n}
    (h : ∀ p ∈ blockPhi hm r i, x.ofLp p = x'.ofLp p) :
    localBlockGrad hm r lam δ ε A y i x = localBlockGrad hm r lam δ ε A y i x' := by
  have hphi : subgridProj (blockPhi hm r i) x = subgridProj (blockPhi hm r i) x' := by
    ext p; exact h p.1 p.2
  have hf1 : subgridProj (blockFrameOne hm i) x = subgridProj (blockFrameOne hm i) x' := by
    ext p; exact h p.1 (blockFrameOne_subset_blockPhi hm hr i p.2)
  ext w u; simp only [localBlockGrad, localBlockLikelihoodGrad, localBlockRHS, localBlockPriorGrad,
    localBlockPriorGradPaper, localBlockVertBdry, localBlockHorizBdry, hphi, hf1]

/-- Local single-block MALA proposal evaluated purely from `localBlockGrad`. -/
noncomputable def localMlwgProposal {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (τ : ℝ) (i : BlockIdx n m) (x : GridSpace n) (ξ : GridSpace m) :
    GridSpace m :=
  imageBlock hm i x - τ • localBlockGrad hm r lam δ ε A y i x (imageBlock hm i x) +
    Real.sqrt (2 * τ) • ξ

/-- Local single-block MALA log-acceptance ratio evaluated purely from `localBlockPotential` and
`localBlockGrad`. -/
noncomputable def localMlwgLogAcceptRatio {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ)
    (A : GridMat n) (y : GridSpace n) (τ : ℝ) (i : BlockIdx n m) (x : GridSpace n)
    (z : GridSpace m) : ℝ :=
  localBlockPotential hm r lam δ ε A y i x (imageBlock hm i x) -
      localBlockPotential hm r lam δ ε A y i x z -
    ‖imageBlock hm i x - z + τ • localBlockGrad hm r lam δ ε A y i x z‖ ^ 2 / (4 * τ) +
    ‖z - imageBlock hm i x +
        τ • localBlockGrad hm r lam δ ε A y i x (imageBlock hm i x)‖ ^ 2 / (4 * τ)

/-- Local single-block MALA acceptance probability. -/
noncomputable def localMlwgAcceptProb {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (τ : ℝ) (i : BlockIdx n m) (x : GridSpace n) (z : GridSpace m) : ℝ :=
  min 1 (Real.exp (localMlwgLogAcceptRatio hm r lam δ ε A y τ i x z))

/-- Deterministic single-block MLwG step evaluated purely from local block potentials and
gradients. -/
noncomputable def localMlwgBlockStep {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (τ : ℝ) (i : BlockIdx n m) (x : GridSpace n) (ξu : GridSpace m × ℝ) :
    GridSpace n :=
  if ξu.2 < localMlwgAcceptProb hm r lam δ ε A y τ i x
      (localMlwgProposal hm r lam δ ε A y τ i x ξu.1) then
    updateImageBlock hm i x (localMlwgProposal hm r lam δ ε A y τ i x ξu.1)
  else x

/-- Defining formula for `localMlwgBlockStep`. -/
theorem localMlwgBlockStep_def {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (τ : ℝ) (i : BlockIdx n m) (x : GridSpace n) (ξu : GridSpace m × ℝ) :
    localMlwgBlockStep hm r lam δ ε A y τ i x ξu =
      if ξu.2 < localMlwgAcceptProb hm r lam δ ε A y τ i x
          (localMlwgProposal hm r lam δ ε A y τ i x ξu.1) then
        updateImageBlock hm i x (localMlwgProposal hm r lam δ ε A y τ i x ξu.1)
      else x := by rfl

/-- Single-block MLwG Markov kernel evaluated purely from `localBlockLikelihood`,
`localBlockPrior`, `localBlockLikelihoodGrad`, and `localBlockPriorGrad`. -/
noncomputable def localMlwgBlockKernel {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (τ : ℝ) (i : BlockIdx n m) : Kernel (GridSpace n) (GridSpace n) :=
  Kernel.map (Kernel.id ×ₖ Kernel.const (GridSpace n) (mlwgStepNoiseMeasure m))
    (fun q ↦ localMlwgBlockStep hm r lam δ ε A y τ i q.1 q.2)

/-- Defining formula for `localMlwgBlockKernel`. -/
theorem localMlwgBlockKernel_def {n m : ℕ} (hm : m ∣ n) (r : ℕ) (lam δ ε : ℝ) (A : GridMat n)
    (y : GridSpace n) (τ : ℝ) (i : BlockIdx n m) :
    localMlwgBlockKernel hm r lam δ ε A y τ i =
      Kernel.map (Kernel.id ×ₖ Kernel.const (GridSpace n) (mlwgStepNoiseMeasure m))
        (fun q ↦ localMlwgBlockStep hm r lam δ ε A y τ i q.1 q.2) := by rfl

/-- `localBlockGrad` agrees identically with the block-projected gradient of
`smoothedPosteriorPotential` under `HasPSFLocality r A` and `0 < ε`. -/
theorem localBlockGrad_eq_imageBlock_gradient {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (i : BlockIdx n m)
    (x : GridSpace n) (w : GridSpace m) :
    localBlockGrad hm r lam δ ε A y i x w =
      imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y)
        (updateImageBlock hm i x w)) := by
  rw [localBlockGrad, (localBlockLikelihoodGrad_eq_gradient hm lam hA y i x w).2,
    localBlockPriorGrad_eq_gradient hm δ hε i x w, ← map_add,
    gradient_smoothedPosteriorPotential lam δ hε A y]

/-- Local and global single-block MALA proposals agree identically. -/
theorem localMlwgProposal_eq_mlwgProposal {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (τ : ℝ) (i : BlockIdx n m)
    (x : GridSpace n) (ξ : GridSpace m) :
    localMlwgProposal hm r lam δ ε A y τ i x ξ =
      mlwgProposal hm (smoothedPosteriorPotential lam δ ε A y) τ i x ξ := by
  rw [localMlwgProposal, mlwgProposal_def,
    localBlockGrad_eq_imageBlock_gradient hm lam δ hε hA y i x (imageBlock hm i x),
    updateImageBlock_imageBlock_self]

/-- Local and global single-block MALA log-acceptance ratios agree identically. -/
theorem localMlwgLogAcceptRatio_eq_mlwgLogAcceptRatio {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (τ : ℝ)
    (i : BlockIdx n m) (x : GridSpace n) (z : GridSpace m) :
    localMlwgLogAcceptRatio hm r lam δ ε A y τ i x z =
      mlwgLogAcceptRatio hm (smoothedPosteriorPotential lam δ ε A y) τ i x z := by
  have hdiff : localBlockPotential hm r lam δ ε A y i x (imageBlock hm i x) -
        localBlockPotential hm r lam δ ε A y i x z =
      smoothedPosteriorPotential lam δ ε A y x -
        smoothedPosteriorPotential lam δ ε A y (updateImageBlock hm i x z) := by
    have hl := localBlockLikelihood_sub_blockPotential_const hm (lam := lam) hA y i x
      (imageBlock hm i x) z
    have hp := localBlockPrior_sub_blockPotential_const hm δ ε i x (imageBlock hm i x) z
    simp only [blockPotential_apply, updateImageBlock_imageBlock_self] at hl hp
    simp only [localBlockPotential, smoothedPosteriorPotential_apply]; linarith
  rw [localMlwgLogAcceptRatio, mlwgLogAcceptRatio_def, hdiff,
    localBlockGrad_eq_imageBlock_gradient hm lam δ hε hA y i x z,
    localBlockGrad_eq_imageBlock_gradient hm lam δ hε hA y i x (imageBlock hm i x),
    updateImageBlock_imageBlock_self]

/-- Local and global single-block MALA acceptance probabilities agree identically. -/
theorem localMlwgAcceptProb_eq_mlwgAcceptProb {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (τ : ℝ)
    (i : BlockIdx n m) (x : GridSpace n) (z : GridSpace m) :
    localMlwgAcceptProb hm r lam δ ε A y τ i x z =
      mlwgAcceptProb hm (smoothedPosteriorPotential lam δ ε A y) τ i x z := by
  rw [localMlwgAcceptProb, mlwgAcceptProb_def,
    localMlwgLogAcceptRatio_eq_mlwgLogAcceptRatio hm lam δ hε hA y τ i x z]

/-- Local and global single-block MLwG step maps agree identically. -/
theorem localMlwgBlockStep_eq_mlwgBlockStep {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (τ : ℝ)
    (i : BlockIdx n m) (x : GridSpace n) (ξu : GridSpace m × ℝ) :
    localMlwgBlockStep hm r lam δ ε A y τ i x ξu =
      mlwgBlockStep hm (smoothedPosteriorPotential lam δ ε A y) τ i x ξu := by
  rw [localMlwgBlockStep, mlwgBlockStep_def,
    localMlwgProposal_eq_mlwgProposal hm lam δ hε hA y τ i x ξu.1,
    localMlwgAcceptProb_eq_mlwgAcceptProb hm lam δ hε hA y τ i x]

/-- Exact equivalence between the global single-block MLwG kernel and the purely local block MALA
kernel evaluated from `localBlockLikelihood`, `localBlockPrior`, `localBlockLikelihoodGrad`, and
`localBlockPriorGrad`. -/
theorem mlwgBlockKernel_smoothedPosterior_eq_local {n m r : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) {A : GridMat n} (hA : HasPSFLocality r A) (y : GridSpace n) (τ : ℝ)
    (i : BlockIdx n m) :
    mlwgBlockKernel hm (smoothedPosteriorPotential lam δ ε A y) τ i =
      localMlwgBlockKernel hm r lam δ ε A y τ i := by
  rw [mlwgBlockKernel_def, localMlwgBlockKernel]
  congr 1; funext q
  exact (localMlwgBlockStep_eq_mlwgBlockStep hm lam δ hε hA y τ i q.1 q.2).symm

end LocalBlockPrior

end Papers.arxiv_2409_09810
