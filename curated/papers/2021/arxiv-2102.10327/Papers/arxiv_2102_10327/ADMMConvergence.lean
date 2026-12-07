module

/- Source paper attribution (adapted work):
Title: Graph Laplacian for image deblurring
Authors: Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
Source: arXiv:2102.10327 (v1), https://arxiv.org/abs/2102.10327
Copyright: Copyright (c) 2021 Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Optimization.ADMM.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2102_10327.ADMMDuality
public import Papers.arxiv_2102_10327.ADMMSubproblems

/-!
# Algorithm 2, ADMM Pointwise Convergence, and Image Restoration Quality Metrics

Formalization of the Hilbert-space two-block ADMM embedding of the four-variable splitting
(``), Algorithm 2 (``), KKT-to-saddle-point construction,
the unconditional ADMM convergence theorem (Theorem 3.1, Boyd et al. Section 3.2), the end-to-end
Algorithm 1 + Algorithm 2 pipeline, and the Section 4 (``) restoration metrics
(`RRE`, `PSNR`, and Table 1 defaults) from Bianchi, Buccini, Donatelli, and Randazzo, *Graph
Laplacian for image deblurring* (`arXiv:2102.10327v1`).

## Main declarations

- **Hilbert-space splitting & subproblem equivalence**:
  `Papers.arxiv_2102_10327.SplitBlock1`, `Papers.arxiv_2102_10327.SplitBlock2`,
  `Papers.arxiv_2102_10327.SplitDual`, `Papers.arxiv_2102_10327.mkSplitBlock1`,
  `Papers.arxiv_2102_10327.mkSplitBlock2`, `Papers.arxiv_2102_10327.mkSplitDual`,
  `Papers.arxiv_2102_10327.block1Fst`, `Papers.arxiv_2102_10327.block1Snd`,
  `Papers.arxiv_2102_10327.block2Fst`, `Papers.arxiv_2102_10327.block2Snd`,
  `Papers.arxiv_2102_10327.dualFst`, `Papers.arxiv_2102_10327.dualSnd`,
  `Papers.arxiv_2102_10327.dualThd`, `Papers.arxiv_2102_10327.splitOpA`,
  `Papers.arxiv_2102_10327.splitOpB`, `Papers.arxiv_2102_10327.splitObjF`,
  `Papers.arxiv_2102_10327.convexOn_splitObjF`, `Papers.arxiv_2102_10327.splitObjG`,
  `Papers.arxiv_2102_10327.isAdmmXMin_split_iff`,
  `Papers.arxiv_2102_10327.isAdmmZMin_split_iff`.
- **Algorithm 2 (``), KKT saddle points & Theorem 3.1**:
  `Papers.arxiv_2102_10327.AdmmIterState`, `Papers.arxiv_2102_10327.admmDeblurInit`,
  `Papers.arxiv_2102_10327.admmDeblurStep`, `Papers.arxiv_2102_10327.admmDeblurSeq`,
  `Papers.arxiv_2102_10327.algo2DeblurAux`, `Papers.arxiv_2102_10327.algo2Deblur`,
  `Papers.arxiv_2102_10327.admmDeblurSeq_w_mem_nonnegCone`,
  `Papers.arxiv_2102_10327.admmDeblurSeq_w_mem_nonnegCone_all`,
  `Papers.arxiv_2102_10327.algo2Deblur_eq_seq_iterate`,
  `Papers.arxiv_2102_10327.admmDeblurSeq_isExactAdmmTraj`,
  `Papers.arxiv_2102_10327.exists_isAdmmSaddlePoint_of_isDeblurModelMin`,
  `Papers.arxiv_2102_10327.admmDeblur_convergence_of_saddlePoint`,
  `Papers.arxiv_2102_10327.admmDeblur_convergence`,
  `Papers.arxiv_2102_10327.algo1Algo2Deblur_convergence`,
  `Papers.arxiv_2102_10327.exists_nontrivial_algo1Algo2Deblur_witness`.
- **Restoration metrics (``) & PSNR formula disproof**:
  `Papers.arxiv_2102_10327.relRestorationError`,
  `Papers.arxiv_2102_10327.relRestorationError_nonneg`,
  `Papers.arxiv_2102_10327.relRestorationError_eq_zero_iff`,
  `Papers.arxiv_2102_10327.relRestorationError_zero`,
  `Papers.arxiv_2102_10327.psnrStd`, `Papers.arxiv_2102_10327.psnrLiteral`,
  `Papers.arxiv_2102_10327.psnrStd_eq_sub_logb_rre`,
  `Papers.arxiv_2102_10327.erratum4_psnrLiteral_const_in_x`,
  `Papers.arxiv_2102_10327.table1DefaultR`, `Papers.arxiv_2102_10327.table1DefaultSigma`,
  `Papers.arxiv_2102_10327.table1DefaultRho`, `Papers.arxiv_2102_10327.table1DefaultTau`,
  `Papers.arxiv_2102_10327.table1DefaultK`,
  `Papers.arxiv_2102_10327.table1DefaultParams_pos`.

## Source correspondence

`final_arxiv.tex` (`arXiv:2102.10327v1`):
L589–609 (``: `admmDeblurSeq`, `algo2Deblur`), L612–632 (Theorem 3.1:
`admmDeblur_convergence`, `algo1Algo2Deblur_convergence`), L644–652 (`relRestorationError`,
`psnrStd`), and L653–667 (``: `table1Default*`).

## Formalization Notes

1. L650 prints $\mathrm{PSNR}(\mathbf{x}) = 20\log_{10}(Nm / \|\mathbf{x}_{\mathrm{true}}\|_2)$
   (independent of $\mathbf{x}$, with $N$ instead of $\sqrt{N}$ and
   $\|\mathbf{x}_{\mathrm{true}}\|_2$ instead of $\|\mathbf{x} - \mathbf{x}_{\mathrm{true}}\|_2$);
   `erratum4_psnrLiteral_const_in_x` proves this literal formula is constant in $\mathbf{x}$,
   while `psnrStd_eq_sub_logb_rre` establishes the standard identity used in Table 2
   (``).
-/

@[expose] public section

namespace Papers.arxiv_2102_10327

open scoped BigOperators Matrix InnerProductSpace

/-! ### 1. Hilbert-Space Two-Block Embedding of the Splitting Problem -/

section SplitHilbertEmbedding

/-- First primal ADMM block space `(x, z) ∈ ℝ^N × ℝ^N`. -/
abbrev SplitBlock1 (N : ℕ) := EuclideanSpace ℝ (Fin N ⊕ Fin N)

/-- Second primal ADMM block space `(y, w) ∈ ℝ^N × ℝ^N`. -/
abbrev SplitBlock2 (N : ℕ) := EuclideanSpace ℝ (Fin N ⊕ Fin N)

/-- Dual / constraint ADMM space `(λ₁, λ₂, λ₃) ∈ ℝ^N × ℝ^N × ℝ^N`. -/
abbrev SplitDual (N : ℕ) := EuclideanSpace ℝ ((Fin N ⊕ Fin N) ⊕ Fin N)

/-- Pack `(x, z)` into `SplitBlock1 N`. -/
noncomputable def mkSplitBlock1 {N : ℕ} (x z : Fin N → ℝ) : SplitBlock1 N :=
  WithLp.toLp 2 (Sum.elim x z)

/-- Extract the `x` component from `SplitBlock1 N`. -/
def block1Fst {N : ℕ} (u : SplitBlock1 N) : Fin N → ℝ :=
  fun i ↦ WithLp.ofLp u (Sum.inl i)

/-- Extract the `z` component from `SplitBlock1 N`. -/
def block1Snd {N : ℕ} (u : SplitBlock1 N) : Fin N → ℝ :=
  fun i ↦ WithLp.ofLp u (Sum.inr i)

@[simp, grind =]
lemma block1Fst_mkSplitBlock1 {N : ℕ} (x z : Fin N → ℝ) :
    block1Fst (mkSplitBlock1 x z) = x := rfl

@[simp, grind =]
lemma block1Snd_mkSplitBlock1 {N : ℕ} (x z : Fin N → ℝ) :
    block1Snd (mkSplitBlock1 x z) = z := rfl

@[simp, grind =]
lemma mkSplitBlock1_block1Fst_block1Snd {N : ℕ} (u : SplitBlock1 N) :
    mkSplitBlock1 (block1Fst u) (block1Snd u) = u := by
  ext (i | i) <;> rfl

/-- Pack `(y, w)` into `SplitBlock2 N`. -/
noncomputable def mkSplitBlock2 {N : ℕ} (y w : Fin N → ℝ) : SplitBlock2 N :=
  WithLp.toLp 2 (Sum.elim y w)

/-- Extract the `y` component from `SplitBlock2 N`. -/
def block2Fst {N : ℕ} (v : SplitBlock2 N) : Fin N → ℝ :=
  fun i ↦ WithLp.ofLp v (Sum.inl i)

/-- Extract the `w` component from `SplitBlock2 N`. -/
def block2Snd {N : ℕ} (v : SplitBlock2 N) : Fin N → ℝ :=
  fun i ↦ WithLp.ofLp v (Sum.inr i)

@[simp, grind =]
lemma block2Fst_mkSplitBlock2 {N : ℕ} (y w : Fin N → ℝ) :
    block2Fst (mkSplitBlock2 y w) = y := rfl

@[simp, grind =]
lemma block2Snd_mkSplitBlock2 {N : ℕ} (y w : Fin N → ℝ) :
    block2Snd (mkSplitBlock2 y w) = w := rfl

@[simp, grind =]
lemma mkSplitBlock2_block2Fst_block2Snd {N : ℕ} (v : SplitBlock2 N) :
    mkSplitBlock2 (block2Fst v) (block2Snd v) = v := by
  ext (i | i) <;> rfl

/-- Pack `(λ₁, λ₂, λ₃)` into `SplitDual N`. -/
noncomputable def mkSplitDual {N : ℕ} (lam1 lam2 lam3 : Fin N → ℝ) : SplitDual N :=
  WithLp.toLp 2 (Sum.elim (Sum.elim lam1 lam2) lam3)

/-- Extract `λ₁` from `SplitDual N`. -/
def dualFst {N : ℕ} (d : SplitDual N) : Fin N → ℝ :=
  fun i ↦ WithLp.ofLp d (Sum.inl (Sum.inl i))

/-- Extract `λ₂` from `SplitDual N`. -/
def dualSnd {N : ℕ} (d : SplitDual N) : Fin N → ℝ :=
  fun i ↦ WithLp.ofLp d (Sum.inl (Sum.inr i))

/-- Extract `λ₃` from `SplitDual N`. -/
def dualThd {N : ℕ} (d : SplitDual N) : Fin N → ℝ :=
  fun i ↦ WithLp.ofLp d (Sum.inr i)

@[simp, grind =]
lemma dualFst_mkSplitDual {N : ℕ} (lam1 lam2 lam3 : Fin N → ℝ) :
    dualFst (mkSplitDual lam1 lam2 lam3) = lam1 := rfl

@[simp, grind =]
lemma dualSnd_mkSplitDual {N : ℕ} (lam1 lam2 lam3 : Fin N → ℝ) :
    dualSnd (mkSplitDual lam1 lam2 lam3) = lam2 := rfl

@[simp, grind =]
lemma dualThd_mkSplitDual {N : ℕ} (lam1 lam2 lam3 : Fin N → ℝ) :
    dualThd (mkSplitDual lam1 lam2 lam3) = lam3 := rfl

@[simp, grind =]
lemma mkSplitDual_components {N : ℕ} (d : SplitDual N) :
    mkSplitDual (dualFst d) (dualSnd d) (dualThd d) = d := by
  ext ((i | i) | i) <;> rfl

private lemma inner_mkSplitDual {N : ℕ} (a1 a2 a3 b1 b2 b3 : Fin N → ℝ) :
    ⟪mkSplitDual a1 a2 a3, mkSplitDual b1 b2 b3⟫_ℝ =
      dotProduct a1 b1 + dotProduct a2 b2 + dotProduct a3 b3 := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mkSplitDual, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply,
    conj_trivial, dotProduct]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_sq_mkSplitDual {N : ℕ} (a1 a2 a3 : Fin N → ℝ) :
    ‖mkSplitDual a1 a2 a3‖ ^ 2 =
      euclidNormSq a1 + euclidNormSq a2 + euclidNormSq a3 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkSplitDual, euclidNormSq_eq_dotProduct,
    euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct]

/-- Constraint operator `𝒜(x, z) = (x, z, x)` (``). -/
noncomputable def splitOpA (N : ℕ) : SplitBlock1 N →L[ℝ] SplitDual N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ mkSplitDual (block1Fst u) (block1Snd u) (block1Fst u)
      map_add' := fun u v ↦ by ext ((i | i) | i) <;> rfl
      map_smul' := fun c u ↦ by ext ((i | i) | i) <;> rfl }

/-- Constraint operator `ℬ(y, w) = (-y, -L y, -w)` (``). -/
noncomputable def splitOpB {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) :
    SplitBlock2 N →L[ℝ] SplitDual N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ mkSplitDual (-block2Fst v) (-(L *ᵥ block2Fst v)) (-block2Snd v)
      map_add' := fun u v ↦ by
        have hf : block2Fst (u + v) = block2Fst u + block2Fst v := rfl
        ext ((i | i) | i) <;>
          simp [block2Fst, block2Snd, mkSplitDual, hf, Matrix.mulVec_add] <;> ring
      map_smul' := fun c u ↦ by
        have hf : block2Fst (c • u) = c • block2Fst u := rfl
        ext ((i | i) | i) <;>
          simp [block2Fst, block2Snd, mkSplitDual, hf, Matrix.mulVec_smul] }

private lemma splitOpA_add_splitOpB {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    (x z y w : Fin N → ℝ) :
    splitOpA N (mkSplitBlock1 x z) + splitOpB L (mkSplitBlock2 y w) - 0 =
      mkSplitDual (x - y) (z - L *ᵥ y) (x - w) := by
  ext ((i | i) | i) <;> simp [splitOpA, splitOpB, mkSplitDual, sub_eq_add_neg]

/-- Block-1 real objective `f(x, z) = (1 / 2) * ‖A x - b^δ‖₂² + μ * ‖z‖₁`. -/
noncomputable def splitObjF {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ) (μ : ℝ)
    (u : SplitBlock1 N) : ℝ :=
  (1 / 2 : ℝ) * euclidNormSq (A *ᵥ block1Fst u - bDelta) + μ * l1NormVec (block1Snd u)

/-- Convexity of `splitObjF A bDelta μ` on `Set.univ` whenever `0 ≤ μ`. -/
theorem convexOn_splitObjF {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) : ConvexOn ℝ Set.univ (splitObjF A bDelta μ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_deblurModelObj A bDelta (1 : Matrix (Fin N) (Fin N) ℝ) hμ).2
    (Set.mem_univ (block1Fst u)) (Set.mem_univ (block1Fst v)) ha hb hab
  have h2 := (convexOn_deblurModelObj (0 : Matrix (Fin 1) (Fin N) ℝ) 0
    (1 : Matrix (Fin N) (Fin N) ℝ) hμ).2
    (Set.mem_univ (block1Snd u)) (Set.mem_univ (block1Snd v)) ha hb hab
  simp only [deblurModelObj_def, Matrix.zero_mulVec, sub_zero, euclidNormSq_apply,
    Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, zero_add, Matrix.one_mulVec, smul_eq_mul] at h1 h2
  have hf : block1Fst (a • u + b • v) = a • block1Fst u + b • block1Fst v := by ext i; rfl
  have hs : block1Snd (a • u + b • v) = a • block1Snd u + b • block1Snd v := by ext i; rfl
  simp only [splitObjF, hf, hs, smul_eq_mul]
  have hl1_u : 0 ≤ μ * l1NormVec (block1Fst u) := mul_nonneg hμ (l1NormVec_nonneg _)
  have hl1_v : 0 ≤ μ * l1NormVec (block1Fst v) := mul_nonneg hμ (l1NormVec_nonneg _)
  have hl1_ab : 0 ≤ μ * l1NormVec (a • block1Fst u + b • block1Fst v) :=
    mul_nonneg hμ (l1NormVec_nonneg _)
  have hconv_l1 : l1NormVec (a • block1Fst u + b • block1Fst v) ≤
      a * l1NormVec (block1Fst u) + b * l1NormVec (block1Fst v) := by
    rw [l1NormVec_apply, l1NormVec_apply, l1NormVec_apply, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * block1Fst u i + b * block1Fst v i|
        ≤ |a * block1Fst u i| + |b * block1Fst v i| := abs_add_le _ _
      _ = a * |block1Fst u i| + b * |block1Fst v i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hconv_sq : (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (a • block1Fst u + b • block1Fst v) - bDelta) ≤
      a * ((1 / 2 : ℝ) * euclidNormSq (A *ᵥ block1Fst u - bDelta)) +
        b * ((1 / 2 : ℝ) * euclidNormSq (A *ᵥ block1Fst v - bDelta)) := by
    have h0 := (convexOn_deblurModelObj A bDelta (1 : Matrix (Fin N) (Fin N) ℝ) le_rfl).2
      (Set.mem_univ (block1Fst u)) (Set.mem_univ (block1Fst v)) ha hb hab
    simpa [deblurModelObj_def, smul_eq_mul] using h0
  linarith

/-- Block-2 extended-real objective `g(y, w) = ι₀(w)`. -/
noncomputable def splitObjG (N : ℕ) (v : SplitBlock2 N) : EReal :=
  nonnegConeIndicator (block2Snd v)

private lemma convex_epigraph_splitObjG (N : ℕ) :
    Convex ℝ {p : SplitBlock2 N × ℝ | splitObjG N p.1 ≤ (p.2 : EReal)} := by
  let S : Set (SplitBlock2 N) := {v | block2Snd v ∈ nonnegCone N}
  have hS : Convex ℝ S := by
    intro u hu v hv a b ha hb hab i
    exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
  have hepi : {p : SplitBlock2 N × ℝ | splitObjG N p.1 ≤ (p.2 : EReal)} = S ×ˢ Set.Ici (0 : ℝ) := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
    by_cases hp : block2Snd p.1 ∈ nonnegCone N
    · rw [splitObjG, nonnegConeIndicator_of_mem hp, EReal.coe_nonneg]
      exact ⟨fun h0 ↦ ⟨hp, h0⟩, fun h ↦ h.2⟩
    · rw [splitObjG, nonnegConeIndicator_of_notMem hp]
      exact ⟨fun htop ↦ absurd (top_le_iff.mp htop) (EReal.coe_ne_top _), fun h ↦ absurd h.1 hp⟩
  rw [hepi]
  exact hS.prod (convex_Ici 0)

/-- Equivalence between `ADMM.IsAdmmXMin` for the two-block embedding and the closed-form
updates `(admmXUpdate, admmZUpdate)` (L553–554). -/
theorem isAdmmXMin_split_iff {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) {μ ρ : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ)
    (y w lam1 lam2 lam3 x' z' : Fin N → ℝ) :
    ADMM.IsAdmmXMin (splitObjF A bDelta μ) (splitOpA N) (splitOpB L) 0 ρ
        (mkSplitBlock2 y w) (mkSplitDual lam1 lam2 lam3) (mkSplitBlock1 x' z') ↔
      x' = admmXUpdate A bDelta ρ y w lam1 lam3 ∧ z' = admmZUpdate L μ ρ y lam2 := by
  let fx : (Fin N → ℝ) → ℝ := fun u ↦
    (1 / 2 : ℝ) * euclidNormSq (A *ᵥ u - bDelta) +
      dotProduct lam1 (u - y) + dotProduct lam3 (u - w) +
      (ρ / 2) * (euclidNormSq (u - y) + euclidNormSq (u - w))
  let fz : (Fin N → ℝ) → ℝ := fun v ↦
    μ * l1NormVec v + dotProduct lam2 (v - L *ᵥ y) + (ρ / 2) * euclidNormSq (v - L *ᵥ y)
  let c0 : ℝ := dotProduct lam1 y + dotProduct lam2 (L *ᵥ y) + dotProduct lam3 w
  have heval : ∀ (u v : Fin N → ℝ),
      splitObjF A bDelta μ (mkSplitBlock1 u v) +
          ⟪mkSplitDual lam1 lam2 lam3, splitOpA N (mkSplitBlock1 u v)⟫_ℝ +
          (ρ / 2) * ‖splitOpA N (mkSplitBlock1 u v) + splitOpB L (mkSplitBlock2 y w) - 0‖ ^ 2 =
        fx u + fz v + c0 := fun u v ↦ by
    have hA : splitOpA N (mkSplitBlock1 u v) = mkSplitDual u v u := rfl
    rw [splitOpA_add_splitOpB, hA, inner_mkSplitDual, norm_sq_mkSplitDual, splitObjF]
    simp only [block1Fst_mkSplitBlock1, block1Snd_mkSplitBlock1, fx, fz, c0, dotProduct_sub]
    ring
  rw [ADMM.isAdmmXMin_iff]
  constructor
  · intro hmin
    have hx_le : ∀ u : Fin N → ℝ, fx x' ≤ fx u := fun u ↦ by
      have h := hmin (mkSplitBlock1 u z')
      rw [heval x' z', heval u z'] at h
      linarith
    have hz_le : ∀ v : Fin N → ℝ, fz z' ≤ fz v := fun v ↦ by
      have h := hmin (mkSplitBlock1 x' v)
      rw [heval x' z', heval x' v] at h
      linarith
    exact ⟨(admmXUpdate_isUniqueMin A bDelta hρ y w lam1 lam3 x').2
        (hx_le (admmXUpdate A bDelta ρ y w lam1 lam3)),
      (admmZUpdate_isUniqueMin L hμ hρ y lam2 z').2
        (hz_le (admmZUpdate L μ ρ y lam2))⟩
  · rintro ⟨rfl, rfl⟩ u
    rw [← mkSplitBlock1_block1Fst_block1Snd u, heval, heval]
    have hx := (admmXUpdate_isUniqueMin A bDelta hρ y w lam1 lam3 (block1Fst u)).1
    have hz := (admmZUpdate_isUniqueMin L hμ hρ y lam2 (block1Snd u)).1
    dsimp only [fx, fz] at hx hz ⊢
    linarith

/-- Equivalence between `ADMM.IsAdmmZMin` for the two-block embedding and the closed-form
updates `(admmYUpdate, admmWUpdate)` (L555–556). -/
theorem isAdmmZMin_split_iff {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x' z' lam1 lam2 lam3 y' w' : Fin N → ℝ) :
    ADMM.IsAdmmZMin (splitObjG N) (splitOpA N) (splitOpB L) 0 ρ
        (mkSplitBlock1 x' z') (mkSplitDual lam1 lam2 lam3) (mkSplitBlock2 y' w') ↔
      y' = admmYUpdate L ρ x' z' lam1 lam2 ∧ w' = admmWUpdate ρ x' lam3 := by
  let fy : (Fin N → ℝ) → ℝ := fun u ↦
    dotProduct lam1 (x' - u) + dotProduct lam2 (z' - L *ᵥ u) +
      (ρ / 2) * (euclidNormSq (x' - u) + euclidNormSq (z' - L *ᵥ u))
  let fw : (Fin N → ℝ) → ℝ := fun v ↦
    dotProduct lam3 (x' - v) + (ρ / 2) * euclidNormSq (x' - v)
  let c0 : ℝ := -(dotProduct lam1 x' + dotProduct lam2 z' + dotProduct lam3 x')
  have heval : ∀ (u v : Fin N → ℝ),
      splitObjG N (mkSplitBlock2 u v) +
          ((⟪mkSplitDual lam1 lam2 lam3, splitOpB L (mkSplitBlock2 u v)⟫_ℝ +
              (ρ / 2) * ‖splitOpA N (mkSplitBlock1 x' z') +
                splitOpB L (mkSplitBlock2 u v) - 0‖ ^ 2 : ℝ) : EReal) =
        (nonnegConeIndicator v + (fw v : EReal)) + ((fy u + c0 : ℝ) : EReal) := fun u v ↦ by
    have hB : splitOpB L (mkSplitBlock2 u v) = mkSplitDual (-u) (-(L *ᵥ u)) (-v) := rfl
    rw [splitOpA_add_splitOpB, hB, inner_mkSplitDual, norm_sq_mkSplitDual, splitObjG,
      block2Snd_mkSplitBlock2]
    have hreal : dotProduct lam1 (-u) + dotProduct lam2 (-(L *ᵥ u)) + dotProduct lam3 (-v) +
        (ρ / 2) * (euclidNormSq (x' - u) + euclidNormSq (z' - L *ᵥ u) + euclidNormSq (x' - v)) =
        fw v + (fy u + c0) := by
      simp only [fy, fw, c0, dotProduct_neg, dotProduct_sub]
      ring
    rw [hreal, EReal.coe_add, ← add_assoc]
  rw [ADMM.isAdmmZMin_iff]
  constructor
  · intro hmin
    have hw_mem : w' ∈ nonnegCone N := by
      by_contra hnot
      have h0 := hmin (mkSplitBlock2 y' (admmWUpdate ρ x' lam3))
      rw [heval y' w', heval y' (admmWUpdate ρ x' lam3), nonnegConeIndicator_of_notMem hnot,
        nonnegConeIndicator_of_mem (admmWUpdate_mem_nonnegCone _ _ _), zero_add,
        EReal.top_add_coe, EReal.top_add_coe, top_le_iff] at h0
      exact absurd h0 (EReal.coe_ne_top _)
    have hw_le : nonnegConeIndicator (admmWUpdate ρ x' lam3) +
        ((fw (admmWUpdate ρ x' lam3) : ℝ) : EReal) ≤
        nonnegConeIndicator w' + ((fw w' : ℝ) : EReal) :=
      (admmWUpdate_isUniqueMin hρ x' lam3 w').1
    have hw_eq : w' = admmWUpdate ρ x' lam3 := by
      have h := hmin (mkSplitBlock2 y' (admmWUpdate ρ x' lam3))
      rw [heval y' w', heval y' (admmWUpdate ρ x' lam3), nonnegConeIndicator_of_mem hw_mem,
        nonnegConeIndicator_of_mem (admmWUpdate_mem_nonnegCone _ _ _), zero_add, zero_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      refine (admmWUpdate_isUniqueMin hρ x' lam3 w').2 ?_
      dsimp only
      rw [nonnegConeIndicator_of_mem hw_mem,
        nonnegConeIndicator_of_mem (admmWUpdate_mem_nonnegCone _ _ _), zero_add, zero_add,
        EReal.coe_le_coe_iff]
      dsimp only [fw] at h
      linarith
    have hy_le : fy y' ≤ fy (admmYUpdate L ρ x' z' lam1 lam2) := by
      have h := hmin (mkSplitBlock2 (admmYUpdate L ρ x' z' lam1 lam2) w')
      rw [heval y' w', heval (admmYUpdate L ρ x' z' lam1 lam2) w',
        nonnegConeIndicator_of_mem hw_mem, zero_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h
      linarith
    exact ⟨(admmYUpdate_isUniqueMin L hρ x' z' lam1 lam2 y').2 hy_le, hw_eq⟩
  · rintro ⟨rfl, rfl⟩ v
    rw [← mkSplitBlock2_block2Fst_block2Snd v, heval, heval]
    have hw := (admmWUpdate_isUniqueMin hρ x' lam3 (block2Snd v)).1
    have hy : ((fy (admmYUpdate L ρ x' z' lam1 lam2) + c0 : ℝ) : EReal) ≤
        ((fy (block2Fst v) + c0 : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      have h1 := (admmYUpdate_isUniqueMin L hρ x' z' lam1 lam2 (block2Fst v)).1
      dsimp only [fy] at h1 ⊢
      linarith
    exact add_le_add hw hy

end SplitHilbertEmbedding

/-! ### 2. Algorithm 2 (``) and Pointwise Convergence (Theorem 3.1) -/

section Algorithm2AndConvergence

/-- Full ADMM iterate state `(x, z, y, w, λ₁, λ₂, λ₃)` for Algorithm 2 (``). -/
@[ext]
structure AdmmIterState (N : ℕ) where
  /-- Primary image variable `x^{(k)}`. -/
  x : Fin N → ℝ
  /-- Auxiliary graph-gradient variable `z^{(k)}`. -/
  z : Fin N → ℝ
  /-- Splitting copy `y^{(k)}`. -/
  y : Fin N → ℝ
  /-- Nonnegative-cone projection variable `w^{(k)}`. -/
  w : Fin N → ℝ
  /-- First dual multiplier `λ₁^{(k)}`. -/
  lam1 : Fin N → ℝ
  /-- Second dual multiplier `λ₂^{(k)}`. -/
  lam2 : Fin N → ℝ
  /-- Third dual multiplier `λ₃^{(k)}`. -/
  lam3 : Fin N → ℝ

/-- Initial ADMM state `y^{(0)} = w^{(0)} = λ₁^{(0)} = λ₂^{(0)} = λ₃^{(0)} = 0` (L594). -/
def admmDeblurInit (N : ℕ) : AdmmIterState N where
  x := 0
  z := 0
  y := 0
  w := 0
  lam1 := 0
  lam2 := 0
  lam3 := 0

/-- Single ADMM iteration step (L596–602). -/
noncomputable def admmDeblurStep {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ : ℝ) (s : AdmmIterState N) : AdmmIterState N :=
  let xNext := admmXUpdate A bDelta ρ s.y s.w s.lam1 s.lam3
  let zNext := admmZUpdate L μ ρ s.y s.lam2
  let yNext := admmYUpdate L ρ xNext zNext s.lam1 s.lam2
  let wNext := admmWUpdate ρ xNext s.lam3
  { x := xNext
    z := zNext
    y := yNext
    w := wNext
    lam1 := s.lam1 + ρ • (xNext - yNext)
    lam2 := s.lam2 + ρ • (zNext - L *ᵥ yNext)
    lam3 := s.lam3 + ρ • (xNext - wNext) }

/-- Unbounded ADMM iterate sequence generated by `admmDeblurStep` from `admmDeblurInit N`. -/
noncomputable def admmDeblurSeq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ : ℝ) : ℕ → AdmmIterState N
  | 0 => admmDeblurInit N
  | k + 1 => admmDeblurStep A bDelta L μ ρ (admmDeblurSeq A bDelta L μ ρ k)

/-- Fuel-indexed recursion for bounded-horizon Algorithm 2 (``). -/
noncomputable def algo2DeblurAux {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ τ : ℝ) (K : ℕ) :
    ℕ → ℕ → AdmmIterState N → Fin N → ℝ
  | 0, _, s => (admmDeblurStep A bDelta L μ ρ s).x
  | rem + 1, k, s =>
      let sNext := admmDeblurStep A bDelta L μ ρ s
      if K ≤ k ∨ (1 < k ∧ Real.sqrt (euclidNormSq (sNext.x - s.x)) ≤
          τ * Real.sqrt (euclidNormSq s.x)) then
        sNext.x
      else
        algo2DeblurAux A bDelta L μ ρ τ K rem (k + 1) sNext

/-- Bounded-horizon Algorithm 2 (``, L595–607) with early stopping when
`1 < k` and `‖x^{(k+1)} - x^{(k)}‖₂ ≤ τ * ‖x^{(k)}‖₂`. -/
noncomputable def algo2Deblur {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ τ : ℝ) (K : ℕ) : Fin N → ℝ :=
  algo2DeblurAux A bDelta L μ ρ τ K K 0 (admmDeblurInit N)

/-- Every post-initialization state `(k + 1)` of `admmDeblurSeq` has `w^{(k+1)} ∈ nonnegCone N`. -/
theorem admmDeblurSeq_w_mem_nonnegCone {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ : ℝ) (k : ℕ) :
    (admmDeblurSeq A bDelta L μ ρ (k + 1)).w ∈ nonnegCone N :=
  admmWUpdate_mem_nonnegCone _ _ _

/-- Every iterate `k : ℕ` (including `k = 0`) of `admmDeblurSeq` has `w^{(k)} ∈ nonnegCone N`. -/
theorem admmDeblurSeq_w_mem_nonnegCone_all {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ : ℝ) (k : ℕ) :
    (admmDeblurSeq A bDelta L μ ρ k).w ∈ nonnegCone N := by
  cases k with
  | zero => exact zero_mem_nonnegCone N
  | succ k => exact admmDeblurSeq_w_mem_nonnegCone A bDelta L μ ρ k

private lemma algo2DeblurAux_eq_seq_iterate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ τ : ℝ) (K : ℕ) :
    ∀ (rem k : ℕ), k + rem = K →
      let s := admmDeblurSeq A bDelta L μ ρ
      ∃ kStop, k ≤ kStop ∧ kStop ≤ K ∧
        algo2DeblurAux A bDelta L μ ρ τ K rem k (s k) = (s (kStop + 1)).x ∧
          (kStop < K →
            1 < kStop ∧
              Real.sqrt (euclidNormSq ((s (kStop + 1)).x - (s kStop).x)) ≤
                τ * Real.sqrt (euclidNormSq (s kStop).x))
  | 0, k, hk =>
      ⟨k, le_rfl, hk.le, rfl, fun hlt ↦ absurd hlt (by omega)⟩
  | rem + 1, k, hk => by
      dsimp only [algo2DeblurAux]
      split_ifs with hcond
      · rcases hcond with hKk | hstop
        · exact absurd hKk (by omega)
        · exact ⟨k, le_rfl, by omega, rfl, fun _ ↦ hstop⟩
      · obtain ⟨kStop, hk1, hkStopK, heq, hlt⟩ :=
          algo2DeblurAux_eq_seq_iterate A bDelta L μ ρ τ K rem (k + 1) (by omega)
        exact ⟨kStop, by omega, hkStopK, heq, hlt⟩

/-- Algorithm 2 (``) outputs the `(kStop + 1)`-st iterate of `admmDeblurSeq`
for some `kStop ≤ K` that either reaches the horizon `K` or satisfies the relative-change
stopping criterion `1 < kStop` and `‖x^{(kStop+1)} - x^{(kStop)}‖₂ ≤ τ ‖x^{(kStop)}‖₂`. -/
theorem algo2Deblur_eq_seq_iterate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ τ : ℝ) (K : ℕ) :
    let s := admmDeblurSeq A bDelta L μ ρ
    ∃ kStop ≤ K,
      algo2Deblur A bDelta L μ ρ τ K = (s (kStop + 1)).x ∧
        (kStop < K →
          1 < kStop ∧
            Real.sqrt (euclidNormSq ((s (kStop + 1)).x - (s kStop).x)) ≤
              τ * Real.sqrt (euclidNormSq (s kStop).x)) := by
  obtain ⟨kStop, _, hkStopK, heq, hlt⟩ :=
    algo2DeblurAux_eq_seq_iterate A bDelta L μ ρ τ K K 0 (zero_add K)
  exact ⟨kStop, hkStopK, heq, hlt⟩

/-- `admmDeblurSeq` defines an exact two-block ADMM trajectory (`ADMM.IsInexactAdmmTraj` with
`e = 0`) whenever `0 ≤ μ` and `0 < ρ`. -/
theorem admmDeblurSeq_isExactAdmmTraj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) {μ ρ : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ) :
    let s := admmDeblurSeq A bDelta L μ ρ
    let u : ℕ → SplitBlock1 N := fun k ↦ mkSplitBlock1 (s k).x (s k).z
    let v : ℕ → SplitBlock2 N := fun k ↦ mkSplitBlock2 (s k).y (s k).w
    let d : ℕ → SplitDual N := fun k ↦ mkSplitDual (s k).lam1 (s k).lam2 (s k).lam3
    ADMM.IsInexactAdmmTraj (splitObjF A bDelta μ) (splitObjG N) (splitOpA N) (splitOpB L) 0 ρ
      u v v (fun _ ↦ 0) d := by
  intro s u v d k
  refine ⟨?_, ?_, ?_⟩
  · exact (isAdmmXMin_split_iff A bDelta L hμ hρ _ _ _ _ _ _ _).mpr ⟨rfl, rfl⟩
  · rw [ADMM.isInexactZUpdate_zero_err]
    exact ⟨(isAdmmZMin_split_iff L hρ _ _ _ _ _ _ _).mpr ⟨rfl, rfl⟩, rfl⟩
  · ext ((i | i) | i) <;> simp [d, u, v, s, admmDeblurSeq, admmDeblurStep, ADMM.admmDualUpdate_def,
      splitOpA, splitOpB, mkSplitDual, sub_eq_add_neg]

private lemma dotProduct_mulVec_transpose' {P Q : ℕ} (B : Matrix (Fin P) (Fin Q) ℝ)
    (v : Fin Q → ℝ) (q : Fin P → ℝ) :
    dotProduct v (Bᵀ *ᵥ q) = dotProduct q (B *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma quad_deblur_diff {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (x xStar : Fin N → ℝ) :
    (1 / 2 : ℝ) * euclidNormSq (A *ᵥ x - bDelta) -
      (1 / 2 : ℝ) * euclidNormSq (A *ᵥ xStar - bDelta) =
    dotProduct (Aᵀ *ᵥ (A *ᵥ xStar - bDelta)) (x - xStar) +
      (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (x - xStar)) := by
  have hlin : A *ᵥ x - bDelta = (A *ᵥ xStar - bDelta) + A *ᵥ (x - xStar) := by
    ext j
    simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hlin, euclidNormSq_apply, euclidNormSq_apply, euclidNormSq_apply]
  have hdot : dotProduct (Aᵀ *ᵥ (A *ᵥ xStar - bDelta)) (x - xStar) =
      dotProduct (A *ᵥ xStar - bDelta) (A *ᵥ (x - xStar)) := by
    rw [dotProduct_comm, dotProduct_mulVec_transpose']
  rw [hdot, dotProduct]
  simp only [Pi.add_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every global minimizer `xStar` of the constrained `ℓ²-ℓ¹` deblurring model (`0 ≤ μ`)
induces a two-block ADMM Lagrangian saddle point `((xStar, L xStar), (xStar, xStar),
(lam1Star, lam2Star, lam3Star))`. -/
theorem exists_isAdmmSaddlePoint_of_isDeblurModelMin {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) {xStar : Fin N → ℝ} (hmin : IsDeblurModelMin A bDelta L μ xStar) :
    ∃ lam1Star lam2Star lam3Star : Fin N → ℝ,
      ADMM.IsAdmmSaddlePoint (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
        (splitOpA N) (splitOpB L) 0
        (mkSplitBlock1 xStar (L *ᵥ xStar)) (mkSplitBlock2 xStar xStar)
        (mkSplitDual lam1Star lam2Star lam3Star) := by
  obtain ⟨lam1Star, lam2Star, lam3Star, hstat1, hstat2, hl1, hcone⟩ :=
    exists_deblurKKT_multipliers_of_isDeblurModelMin A bDelta L hμ hmin
  refine ⟨lam1Star, lam2Star, lam3Star, ?_⟩
  let uStar := mkSplitBlock1 xStar (L *ᵥ xStar)
  let vStar := mkSplitBlock2 xStar xStar
  let dStar := mkSplitDual lam1Star lam2Star lam3Star
  have hfeas : splitOpA N uStar + splitOpB L vStar = 0 := by
    have h0 := splitOpA_add_splitOpB L xStar (L *ᵥ xStar) xStar xStar
    rw [sub_zero] at h0
    change splitOpA N (mkSplitBlock1 xStar (L *ᵥ xStar)) +
      splitOpB L (mkSplitBlock2 xStar xStar) = 0
    rw [h0]
    ext ((i | i) | i) <;> simp [mkSplitDual]
  rw [ADMM.isAdmmSaddlePoint_iff]
  refine ⟨fun lam ↦ ?_, fun u v ↦ ?_⟩
  · change ADMM.admmLagrangian (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
        (splitOpA N) (splitOpB L) 0 uStar vStar lam ≤
      ADMM.admmLagrangian (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
        (splitOpA N) (splitOpB L) 0 uStar vStar dStar
    rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_of_feasible _ _ hfeas]
  · let x := block1Fst u
    let z := block1Snd u
    let y := block2Fst v
    let w := block2Snd v
    by_cases hw : w ∈ nonnegCone N
    · have hu_eq : u = mkSplitBlock1 x z := (mkSplitBlock1_block1Fst_block1Snd u).symm
      have hv_eq : v = mkSplitBlock2 y w := (mkSplitBlock2_block2Fst_block2Snd v).symm
      have hlhs : ADMM.admmLagrangian (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
          (splitOpA N) (splitOpB L) 0 uStar vStar dStar =
          ((splitObjF A bDelta μ uStar : ℝ) : EReal) := by
        rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, splitObjG, block2Snd_mkSplitBlock2,
          nonnegConeIndicator_of_mem hmin.1, add_zero]
      have hrhs : ADMM.admmLagrangian (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
          (splitOpA N) (splitOpB L) 0 u v dStar =
          ((splitObjF A bDelta μ u +
              ⟪dStar, splitOpA N u + splitOpB L v - 0⟫_ℝ : ℝ) : EReal) := by
        rw [ADMM.admmLagrangian_def, splitObjG, nonnegConeIndicator_of_mem hw, add_zero,
          ← EReal.coe_add]
      change ADMM.admmLagrangian (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
          (splitOpA N) (splitOpB L) 0 uStar vStar dStar ≤
        ADMM.admmLagrangian (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
          (splitOpA N) (splitOpB L) 0 u v dStar
      rw [hlhs, hrhs, EReal.coe_le_coe_iff]
      have hinner : ⟪dStar, splitOpA N u + splitOpB L v - 0⟫_ℝ =
          dotProduct lam1Star (x - y) + dotProduct lam2Star (z - L *ᵥ y) +
            dotProduct lam3Star (x - w) := by
        rw [hu_eq, hv_eq, splitOpA_add_splitOpB]
        exact inner_mkSplitDual lam1Star lam2Star lam3Star (x - y) (z - L *ᵥ y) (x - w)
      have hLy : dotProduct (Lᵀ *ᵥ lam2Star) (xStar - y) =
          dotProduct lam2Star (L *ᵥ xStar) - dotProduct lam2Star (L *ᵥ y) := by
        rw [dotProduct_comm, dotProduct_mulVec_transpose', Matrix.mulVec_sub, dotProduct_sub]
      have hdecomp : splitObjF A bDelta μ u + ⟪dStar, splitOpA N u + splitOpB L v - 0⟫_ℝ -
          splitObjF A bDelta μ uStar =
          ((1 / 2 : ℝ) * euclidNormSq (A *ᵥ x - bDelta) -
            (1 / 2 : ℝ) * euclidNormSq (A *ᵥ xStar - bDelta) +
            dotProduct (lam1Star + lam3Star) (x - xStar)) +
          dotProduct (lam1Star + Lᵀ *ᵥ lam2Star) (xStar - y) +
          (μ * l1NormVec z + dotProduct lam2Star z -
            (μ * l1NormVec (L *ᵥ xStar) + dotProduct lam2Star (L *ᵥ xStar))) +
          dotProduct lam3Star (xStar - w) := by
        rw [hinner, splitObjF, splitObjF]
        change (1 / 2 : ℝ) * euclidNormSq (A *ᵥ x - bDelta) + μ * l1NormVec z +
            (dotProduct lam1Star (x - y) + dotProduct lam2Star (z - L *ᵥ y) +
              dotProduct lam3Star (x - w)) -
            ((1 / 2 : ℝ) * euclidNormSq (A *ᵥ xStar - bDelta) + μ * l1NormVec (L *ᵥ xStar)) = _
        rw [add_dotProduct, add_dotProduct, hLy]
        simp only [dotProduct_sub]
        ring
      have hterm1 : 0 ≤ (1 / 2 : ℝ) * euclidNormSq (A *ᵥ x - bDelta) -
          (1 / 2 : ℝ) * euclidNormSq (A *ᵥ xStar - bDelta) +
          dotProduct (lam1Star + lam3Star) (x - xStar) := by
        have hlam13 : lam1Star + lam3Star = -(Aᵀ *ᵥ (A *ᵥ xStar - bDelta)) := by
          ext i
          have hi := congr_fun hstat2 i
          simp only [Pi.add_apply, Pi.zero_apply] at hi
          simp only [Pi.add_apply, Pi.neg_apply]
          linarith
        rw [quad_deblur_diff A bDelta x xStar, hlam13, neg_dotProduct]
        have hsq : 0 ≤ (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (x - xStar)) :=
          mul_nonneg (by positivity) (euclidNormSq_nonneg _)
        linarith
      have hterm2 : dotProduct (lam1Star + Lᵀ *ᵥ lam2Star) (xStar - y) = 0 := by
        rw [hstat1, zero_dotProduct]
      have hterm3 : 0 ≤ μ * l1NormVec z + dotProduct lam2Star z -
          (μ * l1NormVec (L *ᵥ xStar) + dotProduct lam2Star (L *ᵥ xStar)) := by
        have hcomp : μ * l1NormVec (L *ᵥ xStar) + dotProduct lam2Star (L *ᵥ xStar) = 0 := by
          rw [l1NormVec_apply, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun i _ ↦ by linarith [(hl1 i).2]
        rw [hcomp, sub_zero, l1NormVec_apply, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have habs : -(lam2Star i * z i) ≤ μ * |z i| := by
          calc -(lam2Star i * z i) ≤ |lam2Star i * z i| := neg_le_abs _
            _ = |lam2Star i| * |z i| := abs_mul _ _
            _ ≤ μ * |z i| := mul_le_mul_of_nonneg_right (hl1 i).1 (abs_nonneg _)
        linarith
      have hterm4 : 0 ≤ dotProduct lam3Star (xStar - w) := by
        rw [dotProduct]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hnw : lam3Star i * w i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hcone i).1 (hw i)
        calc 0 ≤ -(lam3Star i * w i) := neg_nonneg.mpr hnw
          _ = lam3Star i * xStar i - lam3Star i * w i := by rw [(hcone i).2, zero_sub]
          _ = lam3Star i * (xStar i - w i) := by ring
      linarith
    · have hrhs_top : ADMM.admmLagrangian (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
          (splitOpA N) (splitOpB L) 0 u v dStar = ⊤ := by
        rw [ADMM.admmLagrangian_def, splitObjG, nonnegConeIndicator_of_notMem hw, EReal.coe_add_top,
          EReal.top_add_coe]
      change _ ≤ ADMM.admmLagrangian (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
        (splitOpA N) (splitOpB L) 0 u v dStar
      rw [hrhs_top]
      exact le_top

/-- Saddle-point-parameterized ADMM convergence for `admmDeblurSeq` (`0 ≤ μ`, `0 < ρ`). -/
theorem admmDeblur_convergence_of_saddlePoint {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) {μ ρ : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ)
    {xStar zStar yStar wStar lam1Star lam2Star lam3Star : Fin N → ℝ}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
      (splitOpA N) (splitOpB L) 0
      (mkSplitBlock1 xStar zStar) (mkSplitBlock2 yStar wStar)
      (mkSplitDual lam1Star lam2Star lam3Star)) :
    let s := admmDeblurSeq A bDelta L μ ρ
    let pStar := splitObjF A bDelta μ (mkSplitBlock1 xStar zStar) +
      (splitObjG N (mkSplitBlock2 yStar wStar)).toReal
    Filter.Tendsto
      (fun k ↦ ‖splitOpA N (mkSplitBlock1 (s k).x (s k).z) +
        splitOpB L (mkSplitBlock2 (s k).y (s k).w)‖)
      Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).x - (s k).y) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).z - L *ᵥ (s k).y) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).x - (s k).w) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦
        (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (s k).x - bDelta) + μ * l1NormVec (s k).z +
          (nonnegConeIndicator (s k).w).toReal) Filter.atTop (nhds pStar) ∧
      ∃ lam1Limit lam2Limit lam3Limit : Fin N → ℝ,
        ADMM.IsAdmmSaddlePoint (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
          (splitOpA N) (splitOpB L) 0
          (mkSplitBlock1 xStar zStar) (mkSplitBlock2 yStar wStar)
          (mkSplitDual lam1Limit lam2Limit lam3Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam1) Filter.atTop (nhds lam1Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam2) Filter.atTop (nhds lam2Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam3) Filter.atTop (nhds lam3Limit) := by
  intro s pStar
  have hg_bot : ∀ v : SplitBlock2 N, splitObjG N v ≠ ⊥ := fun v ↦
    VariationalAnalysis.charIndicator_ne_bot (nonnegCone N) (block2Snd v)
  have hg_dom : ∃ v₀ : SplitBlock2 N, splitObjG N v₀ ≠ ⊤ :=
    ⟨mkSplitBlock2 0 0, by
      rw [splitObjG, block2Snd_mkSplitBlock2, nonnegConeIndicator_of_mem (zero_mem_nonnegCone N)]
      simp⟩
  obtain ⟨hres, _, _, hobj, ⟨lamLimit, hsad_lim, hlam_lim⟩⟩ :=
    ADMM.exact_admm_pointwise_convergence hρ (convexOn_splitObjF A bDelta hμ)
      (convex_epigraph_splitObjG N) hg_bot hg_dom
      (admmDeblurSeq_isExactAdmmTraj A bDelta L hμ hρ) (fun _ ↦ rfl) hsad
  have hres0 : Filter.Tendsto
      (fun k ↦ splitOpA N (mkSplitBlock1 (s k).x (s k).z) +
        splitOpB L (mkSplitBlock2 (s k).y (s k).w))
      Filter.atTop (nhds 0) := by
    simpa only [sub_zero] using hres
  have hres_norm : Filter.Tendsto
      (fun k ↦ ‖splitOpA N (mkSplitBlock1 (s k).x (s k).z) +
        splitOpB L (mkSplitBlock2 (s k).y (s k).w)‖)
      Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hres0.norm
  have hproj_dual : ∀ (idx : (Fin N ⊕ Fin N) ⊕ Fin N),
      Continuous (fun d : SplitDual N ↦ WithLp.ofLp d idx) := fun idx ↦
    (PiLp.continuous_apply 2 (fun _ : (Fin N ⊕ Fin N) ⊕ Fin N ↦ ℝ) idx)
  have hres' : Filter.Tendsto
      (fun k ↦ mkSplitDual ((s k).x - (s k).y) ((s k).z - L *ᵥ (s k).y) ((s k).x - (s k).w))
      Filter.atTop (nhds 0) := by
    convert hres using 1
    funext k
    exact (splitOpA_add_splitOpB L (s k).x (s k).z (s k).y (s k).w).symm
  have hxy : Filter.Tendsto (fun k ↦ (s k).x - (s k).y) Filter.atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact (hproj_dual (Sum.inl (Sum.inl i))).continuousAt.tendsto.comp hres'
  have hzy : Filter.Tendsto (fun k ↦ (s k).z - L *ᵥ (s k).y) Filter.atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact (hproj_dual (Sum.inl (Sum.inr i))).continuousAt.tendsto.comp hres'
  have hxw : Filter.Tendsto (fun k ↦ (s k).x - (s k).w) Filter.atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact (hproj_dual (Sum.inr i)).continuousAt.tendsto.comp hres'
  refine ⟨hres_norm, hxy, hzy, hxw, ?_, dualFst lamLimit, dualSnd lamLimit, dualThd lamLimit,
    ?_, ?_, ?_, ?_⟩
  · simpa [splitObjF, splitObjG, pStar] using hobj
  · simpa only [mkSplitDual_components] using hsad_lim
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact (hproj_dual (Sum.inl (Sum.inl i))).continuousAt.tendsto.comp hlam_lim
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact (hproj_dual (Sum.inl (Sum.inr i))).continuousAt.tendsto.comp hlam_lim
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact (hproj_dual (Sum.inr i)).continuousAt.tendsto.comp hlam_lim

/-- **Theorem 3.1 (Unconditional ADMM convergence for graph Laplacian deblurring, L612–632)**:
for `0 < μ`, `0 < ρ`, and `ker(A) ∩ ker(L) = {0}`, there exists a global minimizer `xStar` of
the constrained variational model (``) such that the iterates of `admmDeblurSeq`
satisfy:
1. asymptotic primal feasibility: joint residual norm `→ 0`, `x^{(k)} - y^{(k)} → 0`,
   `z^{(k)} - L y^{(k)} → 0`, and `x^{(k)} - w^{(k)} → 0`;
2. objective convergence `(1 / 2) * ‖A x^{(k)} - b^δ‖₂² + μ * ‖z^{(k)}‖₁ + (ι₀(w^{(k)})).toReal
   → deblurModelObj A bDelta L μ xStar` with `w^{(k)} ∈ nonnegCone N` for all `k`;
3. dual multiplier convergence `λ_1^{(k)} → λ_1^*`, `λ_2^{(k)} → λ_2^*`, `λ_3^{(k)} → λ_3^*` to
   a saddle point of the Lagrangian. -/
theorem admmDeblur_convergence {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ)
    (hker : ∀ x : Fin N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) :
    let s := admmDeblurSeq A bDelta L μ ρ
    ∃ xStar : Fin N → ℝ,
      IsDeblurModelMin A bDelta L μ xStar ∧
      Filter.Tendsto
        (fun k ↦ ‖splitOpA N (mkSplitBlock1 (s k).x (s k).z) +
          splitOpB L (mkSplitBlock2 (s k).y (s k).w)‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).x - (s k).y) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).z - L *ᵥ (s k).y) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).x - (s k).w) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, (s k).w ∈ nonnegCone N) ∧
      Filter.Tendsto (fun k ↦
        (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (s k).x - bDelta) + μ * l1NormVec (s k).z +
          (nonnegConeIndicator (s k).w).toReal)
        Filter.atTop (nhds (deblurModelObj A bDelta L μ xStar)) ∧
      ∃ lam1Limit lam2Limit lam3Limit : Fin N → ℝ,
        ADMM.IsAdmmSaddlePoint (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG N)
          (splitOpA N) (splitOpB L) 0
          (mkSplitBlock1 xStar (L *ᵥ xStar)) (mkSplitBlock2 xStar xStar)
          (mkSplitDual lam1Limit lam2Limit lam3Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam1) Filter.atTop (nhds lam1Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam2) Filter.atTop (nhds lam2Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam3) Filter.atTop (nhds lam3Limit) := by
  obtain ⟨xStar, hmin⟩ := exists_isDeblurModelMin A bDelta L hμ hker
  obtain ⟨lam1Star, lam2Star, lam3Star, hsad⟩ :=
    exists_isAdmmSaddlePoint_of_isDeblurModelMin A bDelta L hμ.le hmin
  obtain ⟨hres, hxy, hzy, hxw, hobj, hdual⟩ :=
    admmDeblur_convergence_of_saddlePoint A bDelta L hμ.le hρ hsad
  have hobj' : Filter.Tendsto (fun k ↦
      (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (admmDeblurSeq A bDelta L μ ρ k).x - bDelta) +
        μ * l1NormVec (admmDeblurSeq A bDelta L μ ρ k).z +
        (nonnegConeIndicator (admmDeblurSeq A bDelta L μ ρ k).w).toReal)
      Filter.atTop (nhds (deblurModelObj A bDelta L μ xStar)) := by
    simpa [splitObjF, splitObjG, deblurModelObj_def, nonnegConeIndicator_of_mem hmin.1] using hobj
  exact ⟨xStar, hmin, hres, hxy, hzy, hxw,
    admmDeblurSeq_w_mem_nonnegCone_all A bDelta L μ ρ, hobj', hdual⟩

/-- End-to-end unconditional convergence theorem pairing the Algorithm 1 graph Laplacian
`Lω = algo1GraphLaplacian A bDelta μ₀ σ R` with Algorithm 2 (`admmDeblurSeq`) whenever
`(A *ᵥ 1) 0 ≠ 0`, `1 ≤ R`, `0 < μ`, and `0 < ρ`. -/
theorem algo1Algo2Deblur_convergence {n : ℕ} [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ} (hA1 : (A *ᵥ fun _ ↦ (1 : ℝ)) 0 ≠ 0)
    (bDelta : Fin (n * n) → ℝ) (μ₀ σ : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    let Lω := algo1GraphLaplacian A bDelta μ₀ σ R
    let s := admmDeblurSeq A bDelta Lω μ ρ
    ∃ xStar : Fin (n * n) → ℝ,
      IsDeblurModelMin A bDelta Lω μ xStar ∧
      Filter.Tendsto
        (fun k ↦ ‖splitOpA (n * n) (mkSplitBlock1 (s k).x (s k).z) +
          splitOpB Lω (mkSplitBlock2 (s k).y (s k).w)‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).x - (s k).y) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).z - Lω *ᵥ (s k).y) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (s k).x - (s k).w) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, (s k).w ∈ nonnegCone (n * n)) ∧
      Filter.Tendsto (fun k ↦
        (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (s k).x - bDelta) + μ * l1NormVec (s k).z +
          (nonnegConeIndicator (s k).w).toReal)
        Filter.atTop (nhds (deblurModelObj A bDelta Lω μ xStar)) ∧
      ∃ lam1Limit lam2Limit lam3Limit : Fin (n * n) → ℝ,
        ADMM.IsAdmmSaddlePoint (fun u ↦ (splitObjF A bDelta μ u : EReal)) (splitObjG (n * n))
          (splitOpA (n * n)) (splitOpB Lω) 0
          (mkSplitBlock1 xStar (Lω *ᵥ xStar)) (mkSplitBlock2 xStar xStar)
          (mkSplitDual lam1Limit lam2Limit lam3Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam1) Filter.atTop (nhds lam1Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam2) Filter.atTop (nhds lam2Limit) ∧
        Filter.Tendsto (fun k ↦ (s k).lam3) Filter.atTop (nhds lam3Limit) := by
  refine admmDeblur_convergence A bDelta (algo1GraphLaplacian A bDelta μ₀ σ R) hμ hρ
    fun x hAx hLx ↦ ?_
  have hconst := (algo1GraphLaplacian_mulVec_eq_zero_iff A bDelta μ₀ σ hR x).mp hLx
  have hx : x = (x 0) • (fun _ ↦ (1 : ℝ)) := funext fun i ↦ by simp [hconst i 0]
  rw [hx, Matrix.mulVec_smul] at hAx
  have h0 := congrFun hAx 0
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0
  rw [hx, h0.resolve_right hA1, zero_smul]

/-- Concrete, unconditional, non-degenerate `n = 2` (`N = 4`) end-to-end witness instantiating
`algo1Algo2Deblur_convergence` with a non-scalar BCCB blur operator, nonzero data, and a nonzero
Algorithm 1 graph Laplacian. -/
theorem exists_nontrivial_algo1Algo2Deblur_witness :
    ∃ (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (bDelta : Fin (2 * 2) → ℝ),
      A ≠ 0 ∧
      (∀ c : ℝ, A ≠ c • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ)) ∧
      bDelta ≠ 0 ∧
      Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A) ∧
      algo1GraphLaplacian A bDelta 1 1 1 ≠ 0 ∧
      let Lω := algo1GraphLaplacian A bDelta 1 1 1
      let s := admmDeblurSeq A bDelta Lω 1 (1 / 10)
      ∃ xStar : Fin (2 * 2) → ℝ,
        IsDeblurModelMin A bDelta Lω 1 xStar ∧
        Filter.Tendsto
          (fun k ↦ ‖splitOpA (2 * 2) (mkSplitBlock1 (s k).x (s k).z) +
            splitOpB Lω (mkSplitBlock2 (s k).y (s k).w)‖)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦
          (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (s k).x - bDelta) + 1 * l1NormVec (s k).z +
            (nonnegConeIndicator (s k).w).toReal)
          Filter.atTop (nhds (deblurModelObj A bDelta Lω 1 xStar)) ∧
        ∃ lam1Limit lam2Limit lam3Limit : Fin (2 * 2) → ℝ,
          ADMM.IsAdmmSaddlePoint (fun u ↦ (splitObjF A bDelta 1 u : EReal)) (splitObjG (2 * 2))
            (splitOpA (2 * 2)) (splitOpB Lω) 0
            (mkSplitBlock1 xStar (Lω *ᵥ xStar)) (mkSplitBlock2 xStar xStar)
            (mkSplitDual lam1Limit lam2Limit lam3Limit) ∧
          Filter.Tendsto (fun k ↦ (s k).lam1) Filter.atTop (nhds lam1Limit) ∧
          Filter.Tendsto (fun k ↦ (s k).lam2) Filter.atTop (nhds lam2Limit) ∧
          Filter.Tendsto (fun k ↦ (s k).lam3) Filter.atTop (nhds lam3Limit) := by
  obtain ⟨A, bDelta, hA0, hAc, hb0, hAbccb, hcol, _, _, hL0⟩ :=
    exists_nontrivial_bccb_algo1_witness
  have hA1 : (A *ᵥ fun _ ↦ (1 : ℝ)) 0 ≠ 0 := by
    rw [isBCCB2D_mulVec_ones_eq_const 2 hAbccb 0]
    exact hcol
  obtain ⟨xStar, hmin, hres, _, _, _, _, hobj, hdual⟩ :=
    algo1Algo2Deblur_convergence hA1 bDelta 1 1 (R := 1) le_rfl (μ := 1) zero_lt_one
      (ρ := 1 / 10) (by norm_num)
  exact ⟨A, bDelta, hA0, hAc, hb0, hAbccb, hL0, xStar, hmin, hres, hobj, hdual⟩

end Algorithm2AndConvergence

/-! ### 3. Restoration Quality Metrics (Section 4) and PSNR Disproof -/

section RestorationMetrics

/-- Relative Restoration Error `RRE(x) = ‖x - x_true‖₂ / ‖x_true‖₂` (L646). -/
noncomputable def relRestorationError {N : ℕ} (x xTrue : Fin N → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq (x - xTrue)) / Real.sqrt (euclidNormSq xTrue)

lemma relRestorationError_nonneg {N : ℕ} (x xTrue : Fin N → ℝ) :
    0 ≤ relRestorationError x xTrue :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- For `xTrue ≠ 0`, `RRE(x) = 0` if and only if `x = xTrue`. -/
theorem relRestorationError_eq_zero_iff {N : ℕ} {x xTrue : Fin N → ℝ} (hxTrue : xTrue ≠ 0) :
    relRestorationError x xTrue = 0 ↔ x = xTrue := by
  have hden_pos : 0 < Real.sqrt (euclidNormSq xTrue) := by
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (euclidNormSq_nonneg _) fun h0 ↦ hxTrue ?_)
    exact (euclidNormSq_eq_zero_iff _).mp h0.symm
  rw [relRestorationError, div_eq_zero_iff, or_iff_left hden_pos.ne',
    Real.sqrt_eq_zero (euclidNormSq_nonneg _), euclidNormSq_eq_zero_iff, sub_eq_zero]

/-- At `x = 0` and `xTrue ≠ 0`, `RRE(0) = 1`. -/
theorem relRestorationError_zero {N : ℕ} {xTrue : Fin N → ℝ} (hxTrue : xTrue ≠ 0) :
    relRestorationError 0 xTrue = 1 := by
  have hden_pos : 0 < Real.sqrt (euclidNormSq xTrue) := by
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (euclidNormSq_nonneg _) fun h0 ↦ hxTrue ?_)
    exact (euclidNormSq_eq_zero_iff _).mp h0.symm
  have hnum : euclidNormSq (0 - xTrue) = euclidNormSq xTrue := by
    simp only [zero_sub, euclidNormSq_apply, Pi.neg_apply, neg_sq]
  rw [relRestorationError, hnum, div_self hden_pos.ne']

/-- Standard Peak Signal-to-Noise Ratio `PSNR(x) = 20 * log₁₀(√N * m / ‖x - x_true‖₂)`. -/
noncomputable def psnrStd {N : ℕ} (m : ℝ) (x xTrue : Fin N → ℝ) : ℝ :=
  20 * Real.logb 10 (Real.sqrt N * m / Real.sqrt (euclidNormSq (x - xTrue)))

/-- Literal expression printed in L650: `20 * log₁₀(N * m / ‖x_true‖₂)`. -/
noncomputable def psnrLiteral {N : ℕ} (m : ℝ) (xTrue : Fin N → ℝ) : ℝ :=
  20 * Real.logb 10 ((N : ℝ) * m / Real.sqrt (euclidNormSq xTrue))

/-- Identity `psnrStd m x xTrue = 20 * log₁₀(√N * m / ‖x_true‖₂) - 20 * log₁₀(RRE(x))` explaining
why higher PSNR is strictly equivalent to lower RRE (L717). -/
theorem psnrStd_eq_sub_logb_rre {N : ℕ} [NeZero N] {m : ℝ} (hm : 0 < m)
    {x xTrue : Fin N → ℝ} (hx : x ≠ xTrue) (hxTrue : xTrue ≠ 0) :
    psnrStd m x xTrue =
      20 * Real.logb 10 (Real.sqrt N * m / Real.sqrt (euclidNormSq xTrue)) -
        20 * Real.logb 10 (relRestorationError x xTrue) := by
  have hN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hnum_pos : 0 < Real.sqrt N * m := mul_pos hN_pos hm
  have herr_pos : 0 < Real.sqrt (euclidNormSq (x - xTrue)) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (euclidNormSq_nonneg _)
      fun h0 ↦ hx (sub_eq_zero.mp ((euclidNormSq_eq_zero_iff _).mp h0.symm)))
  have htrue_pos : 0 < Real.sqrt (euclidNormSq xTrue) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (euclidNormSq_nonneg _)
      fun h0 ↦ hxTrue ((euclidNormSq_eq_zero_iff _).mp h0.symm))
  have hrel_pos : 0 < relRestorationError x xTrue := div_pos herr_pos htrue_pos
  have hratio : Real.sqrt N * m / Real.sqrt (euclidNormSq (x - xTrue)) =
      (Real.sqrt N * m / Real.sqrt (euclidNormSq xTrue)) / relRestorationError x xTrue := by
    rw [relRestorationError]
    field_simp [herr_pos.ne', htrue_pos.ne']
  calc psnrStd m x xTrue
      = 20 * Real.logb 10 ((Real.sqrt N * m / Real.sqrt (euclidNormSq xTrue)) /
          relRestorationError x xTrue) := by rw [psnrStd, hratio]
    _ = 20 * (Real.logb 10 (Real.sqrt N * m / Real.sqrt (euclidNormSq xTrue)) -
          Real.logb 10 (relRestorationError x xTrue)) := by
        rw [Real.logb_div (div_pos hnum_pos htrue_pos).ne' hrel_pos.ne']
    _ = _ := by ring

/-- Disproof of the literal L650 PSNR formula: the printed expression
`20 * log₁₀(N * m / ‖x_true‖₂)` is independent of `x` and disagrees with `psnrStd m x xTrue`
for `N = 1`, `m = 1`, `xTrue = 1`, `x = fun _ ↦ 1 / 2` (`0` vs `20 * log₁₀ 2 ≠ 0`). -/
theorem erratum4_psnrLiteral_const_in_x :
    let xTrue : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    psnrLiteral 1 xTrue = 0 ∧
      psnrStd 1 x xTrue = 20 * Real.logb 10 2 ∧
      psnrLiteral 1 xTrue ≠ psnrStd 1 x xTrue := by
  intro xTrue x
  have htrue_norm : Real.sqrt (euclidNormSq xTrue) = 1 := by
    simp only [euclidNormSq_apply, Fin.sum_univ_one, xTrue, one_pow, Real.sqrt_one]
  have herr_norm : Real.sqrt (euclidNormSq (x - xTrue)) = 1 / 2 := by
    have hsq : euclidNormSq (x - xTrue) = (1 / 2 : ℝ) ^ 2 := by
      simp only [euclidNormSq_apply, Fin.sum_univ_one, Pi.sub_apply, x, xTrue]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hlit : psnrLiteral 1 xTrue = 0 := by
    simp only [psnrLiteral, Nat.cast_one, one_mul, htrue_norm, div_one, Real.logb_one, mul_zero]
  have hstd : psnrStd 1 x xTrue = 20 * Real.logb 10 2 := by
    simp only [psnrStd, Nat.cast_one, Real.sqrt_one, one_mul, herr_norm, one_div_one_div]
  refine ⟨hlit, hstd, ?_⟩
  rw [hlit, hstd]
  have hlog : Real.logb 10 2 ≠ 0 := by
    rw [Real.logb]
    exact div_ne_zero (Real.log_pos (by norm_num)).ne' (Real.log_pos (by norm_num)).ne'
  exact (mul_ne_zero (by norm_num : (20 : ℝ) ≠ 0) hlog).symm

/-- Table 1 default neighborhood radius `R = 10` (L659). -/
def table1DefaultR : ℕ := 10

/-- Table 1 default Gaussian weight scale `σ = 10⁻²` (L660). -/
noncomputable def table1DefaultSigma : ℝ := 1 / 100

/-- Table 1 default ADMM augmentation parameter `ρ = 10⁻¹` (L661). -/
noncomputable def table1DefaultRho : ℝ := 1 / 10

/-- Table 1 default relative stopping tolerance `τ = 10⁻⁴` (L662). -/
noncomputable def table1DefaultTau : ℝ := 1 / 10000

/-- Table 1 default maximum iteration count `K = 3000` (L663). -/
def table1DefaultK : ℕ := 3000

/-- Strict positivity of all Table 1 parameter defaults. -/
theorem table1DefaultParams_pos :
    1 ≤ table1DefaultR ∧ 0 < table1DefaultSigma ∧ 0 < table1DefaultRho ∧
      0 < table1DefaultTau ∧ 1 ≤ table1DefaultK := by
  dsimp only [table1DefaultR, table1DefaultSigma, table1DefaultRho, table1DefaultTau,
    table1DefaultK]
  norm_num

end RestorationMetrics

end Papers.arxiv_2102_10327
