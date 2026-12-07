module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo,
Antti Aarnio, Mikko Kettunen, Ekaterina Paasonen, Olli Gröhn, and Ville
Kolehmainen, "Sparse Dictionary-Based Solution of Dynamic Inverse Problems",
arXiv:2602.18593 (v1, 2026-02-20), https://arxiv.org/abs/2602.18593v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Compressed Sensing ADMM Baseline and Global Ergodic Convergence (`arXiv:2602.18593v1`)

Formalization in Lean with standard axioms of the dual-transform Compressed Sensing (CS) baseline
and its Alternating Direction Method of Multipliers (ADMM) splitting algorithm from the Appendix of
Mason-Mackay et al., *"Sparse Dictionary-Based Solution of Dynamic Inverse Problems"*
(`arXiv:2602.18593v1`), covering convexity and constrained transform splitting, the bridge between
scaled and unscaled augmented Lagrangians, exact primal subproblem characterizations via linear
normal equations and coordinatewise soft-thresholding, trajectory existence under positive
definiteness, global $O(1/N)$ ergodic convergence rates, and concrete non-vacuity and sharpness
witnesses.

## Main declarations

- `Papers.arxiv_2602_18593.csObjective`, `Papers.arxiv_2602_18593.csObjective_eq_sum`,
  `Papers.arxiv_2602_18593.convexOn_dataMisfit_mulVec`,
  `Papers.arxiv_2602_18593.convexOn_weightedL1_mulVec`,
  `Papers.arxiv_2602_18593.convexOn_csObjective`,
  `Papers.arxiv_2602_18593.continuous_csObjective`, `Papers.arxiv_2602_18593.csStackedMatrix`,
  `Papers.arxiv_2602_18593.injective_csStackedMatrix_mulVec_of_right`,
  `Papers.arxiv_2602_18593.weightedL1_csStackedMatrix_abs`,
  `Papers.arxiv_2602_18593.weightedL1_csStackedMatrix`,
  `Papers.arxiv_2602_18593.csObjective_eq_stacked`,
  `Papers.arxiv_2602_18593.isMinOn_csSplit_iff`,
  `Papers.arxiv_2602_18593.exists_isMinOn_csObjective_of_mulVec_injective`.
- `Papers.arxiv_2602_18593.csScaledAugLagrangian`,
  `Papers.arxiv_2602_18593.csScaledAugLagrangian_of_feasible`,
  `Papers.arxiv_2602_18593.csScaledAugLagrangian_coe_eq_admmAugLagrangian`,
  `Papers.arxiv_2602_18593.isMinOn_csObjective_of_isAdmmSaddlePoint`.
- `Papers.arxiv_2602_18593.csScaledAugLagrangian_sub_x`,
  `Papers.arxiv_2602_18593.isMinOn_csScaledAugLagrangian_x_iff_normalEq`,
  `Papers.arxiv_2602_18593.isAdmmXMin_cs_iff_normalEq`,
  `Papers.arxiv_2602_18593.posSemidef_csNormalMatrix`,
  `Papers.arxiv_2602_18593.posDef_csNormalMatrix_of_mulVec_injective`,
  `Papers.arxiv_2602_18593.posDef_csNormalMatrix_of_right_injective`,
  `Papers.arxiv_2602_18593.existsUnique_csNormalEq`,
  `Papers.arxiv_2602_18593.existsUnique_isMinOn_csScaledAugLagrangian_x`,
  `Papers.arxiv_2602_18593.isMinOn_csScaledAugLagrangian_q_iff_softThreshold`,
  `Papers.arxiv_2602_18593.isAdmmZMin_cs_iff_softThreshold`.
- `Papers.arxiv_2602_18593.IsCsAdmmTrajectory`, `Papers.arxiv_2602_18593.csPaperRawDualUpdate`,
  `Papers.arxiv_2602_18593.csPaperRawDualUpdate_eq_scaled_iff`,
  `Papers.arxiv_2602_18593.IsCsAdmmTrajectory.isInexactAdmmTraj`,
  `Papers.arxiv_2602_18593.exists_isCsAdmmTrajectory`,
  `Papers.arxiv_2602_18593.csAdmm_ergodic_rate`,
  `Papers.arxiv_2602_18593.csAdmm_stacked_csObjective_ergodic_rate`.
- `Papers.arxiv_2602_18593.exists_weightedL1_csStackedMatrix_ne_of_neg`,
  `Papers.arxiv_2602_18593.exists_csAdmm_fin_two_saddle_and_trajectory`.

## Source correspondence

Anchored to `Spotlight_Arxiv.tex` (`arXiv:2602.18593v1`):

- Introduction CS/ADMM convergence discussion (p. 3) & `\label{sec:ADMM}`, `\label{eqn:CSProblem}`:
  `Papers.arxiv_2602_18593.csObjective`, `Papers.arxiv_2602_18593.csObjective_eq_sum`,
  `Papers.arxiv_2602_18593.convexOn_weightedL1_mulVec`,
  `Papers.arxiv_2602_18593.convexOn_csObjective`,
  `Papers.arxiv_2602_18593.continuous_csObjective`, `Papers.arxiv_2602_18593.csStackedMatrix`,
  `Papers.arxiv_2602_18593.injective_csStackedMatrix_mulVec_of_right`,
  `Papers.arxiv_2602_18593.weightedL1_csStackedMatrix`,
  `Papers.arxiv_2602_18593.isMinOn_csSplit_iff`,
  `Papers.arxiv_2602_18593.exists_isMinOn_csObjective_of_mulVec_injective`.
- `\label{sec:ADMM}` scaled augmented Lagrangian:
  `Papers.arxiv_2602_18593.csScaledAugLagrangian`,
  `Papers.arxiv_2602_18593.csScaledAugLagrangian_coe_eq_admmAugLagrangian`.
- `\label{alg:ADMM}` primal subproblem updates (normal equations and soft-thresholding):
  `Papers.arxiv_2602_18593.isMinOn_csScaledAugLagrangian_x_iff_normalEq`,
  `Papers.arxiv_2602_18593.isAdmmXMin_cs_iff_normalEq`,
  `Papers.arxiv_2602_18593.existsUnique_isMinOn_csScaledAugLagrangian_x`,
  `Papers.arxiv_2602_18593.isMinOn_csScaledAugLagrangian_q_iff_softThreshold`,
  `Papers.arxiv_2602_18593.isAdmmZMin_cs_iff_softThreshold`.
- `\label{alg:ADMM}` full iteration and global convergence:
  `Papers.arxiv_2602_18593.IsCsAdmmTrajectory`, `Papers.arxiv_2602_18593.csPaperRawDualUpdate`,
  `Papers.arxiv_2602_18593.IsCsAdmmTrajectory.isInexactAdmmTraj`,
  `Papers.arxiv_2602_18593.csAdmm_ergodic_rate`,
  `Papers.arxiv_2602_18593.csAdmm_stacked_csObjective_ergodic_rate`.

## Formalization Notes

- **Scaled vs. unscaled dual update factor in `\label{sec:ADMM}` and `\label{alg:ADMM}`**: The
  appendix formulates the augmented Lagrangian in scaled dual form $\mathcal{L}_\rho(x, q, u) =
  \frac{1}{2}\|b - F x\|_2^2 + \|q\|_1 + \frac{\rho}{2}\|H x - q + u\|_2^2 -
  \frac{\rho}{2}\|u\|_2^2$ with scaled dual variable $u = \rho^{-1}\lambda$, and uses $u^{(k)}$ in
  scaled form inside both primal updates ($(q^{(k)} - u^{(k)})$ in the normal equations and
  $S_{1/\rho}(H x^{(k+1)} + u^{(k)})$ in soft-thresholding), whereas the printed dual step writes
  $u^{(k+1)} = u^{(k)} + \rho (H x^{(k+1)} - q^{(k+1)})$ with an extra factor of $\rho$ in place of
  the unit-step scaled dual update $u^{(k+1)} = u^{(k)} + (H x^{(k+1)} - q^{(k+1)})$ matching
  $\lambda^{(k+1)} = \lambda^{(k)} + \rho (H x^{(k+1)} - q^{(k+1)})$ under $\lambda^{(k)} = \rho
  u^{(k)}$. Both are recorded explicitly: `Papers.arxiv_2602_18593.IsCsAdmmTrajectory` uses the
  standard scaled update corresponding to `ADMM.admmDualUpdate`, while
  `Papers.arxiv_2602_18593.csPaperRawDualUpdate` records the literal printed expression for formal
  comparison.
-/

@[expose] public section

namespace Papers.arxiv_2602_18593

open Matrix Optimization Set
open scoped InnerProductSpace


/-! ### 1. Compressed sensing objective, convexity, and constrained splitting -/

section ObjectiveDefs

variable {nX nD m₁ m₂ : Type*} [Fintype nX] [Fintype nD] [Fintype m₁] [Fintype m₂]

/-- Dual-transform compressed sensing cost functional
$\frac{1}{2}\|b - F x\|_2^2 + \mu_1 \|H_1 x\|_1 + \mu_2 \|H_2 x\|_1$ on finite-dimensional
Euclidean spaces, with coordinate $\ell_1$ regularizers represented via `Optimization.weightedL1 1`.
-/
noncomputable def csObjective (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ) (μ₁ μ₂ : ℝ)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) (x : EuclideanSpace ℝ nX) : ℝ :=
  (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 +
    μ₁ * weightedL1 1 (WithLp.toLp 2 (H₁ *ᵥ x.ofLp)) +
    μ₂ * weightedL1 1 (WithLp.toLp 2 (H₂ *ᵥ x.ofLp))

/-- Definitional formula for `csObjective`. -/
theorem csObjective_def (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ) (μ₁ μ₂ : ℝ)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) (x : EuclideanSpace ℝ nX) :
    csObjective b F μ₁ μ₂ H₁ H₂ x =
      (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 +
        μ₁ * weightedL1 1 (WithLp.toLp 2 (H₁ *ᵥ x.ofLp)) +
        μ₂ * weightedL1 1 (WithLp.toLp 2 (H₂ *ᵥ x.ofLp)) := rfl

/-- Coordinate-sum expansion of `csObjective`. -/
theorem csObjective_eq_sum (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) (x : EuclideanSpace ℝ nX) :
    csObjective b F μ₁ μ₂ H₁ H₂ x =
      (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 +
        μ₁ * ∑ i : m₁, |(H₁ *ᵥ x.ofLp) i| +
        μ₂ * ∑ i : m₂, |(H₂ *ᵥ x.ofLp) i| := by
  rw [csObjective_def, weightedL1_def, weightedL1_def, one_mul, one_mul]

@[simp, grind =]
theorem csObjective_zero_penalties (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) (x : EuclideanSpace ℝ nX) :
    csObjective b F 0 0 H₁ H₂ x = (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 := by
  simp [csObjective_def]

/-- For nonnegative penalty weights `0 ≤ μ₁` and `0 ≤ μ₂`, `csObjective` is nonnegative. -/
theorem csObjective_nonneg (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) (x : EuclideanSpace ℝ nX) :
    0 ≤ csObjective b F μ₁ μ₂ H₁ H₂ x := by
  rw [csObjective_def]
  have h1 : 0 ≤ weightedL1 1 (WithLp.toLp 2 (H₁ *ᵥ x.ofLp)) := weightedL1_nonneg zero_le_one _
  have h2 : 0 ≤ weightedL1 1 (WithLp.toLp 2 (H₂ *ᵥ x.ofLp)) := weightedL1_nonneg zero_le_one _
  positivity

end ObjectiveDefs

private lemma toLp_mulVec_smul_add {nX m : Type*} [Fintype nX] (M : Matrix m nX ℝ)
    (a c : ℝ) (x y : EuclideanSpace ℝ nX) :
    WithLp.toLp 2 (M *ᵥ (a • x + c • y).ofLp) =
      a • WithLp.toLp 2 (M *ᵥ x.ofLp) + c • WithLp.toLp 2 (M *ᵥ y.ofLp) := by
  ext i
  simp [Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Convexity of the quadratic least-squares data-misfit functional
`x ↦ (1 / 2) * ‖b - F x‖₂²` on `EuclideanSpace ℝ nX`. -/
theorem convexOn_dataMisfit_mulVec {nX nD : Type*} [Fintype nX] [Fintype nD]
    (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ nX ↦ (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  set u : EuclideanSpace ℝ nD := b - WithLp.toLp 2 (F *ᵥ x.ofLp)
  set v : EuclideanSpace ℝ nD := b - WithLp.toLp 2 (F *ᵥ y.ofLp)
  have hcomb : b - WithLp.toLp 2 (F *ᵥ (a • x + c • y).ofLp) = a • u + c • v := by
    rw [toLp_mulVec_smul_add]
    have hb : b = (a + c) • b := by rw [hac, one_smul]
    conv_lhs => rw [hb, add_smul]
    simp only [u, v, smul_sub]
    abel
  have htri : ‖a • u + c • v‖ ≤ a * ‖u‖ + c * ‖v‖ :=
    (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  have hsq : ‖a • u + c • v‖ ^ 2 ≤ (a * ‖u‖ + c * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hjensen : (a * ‖u‖ + c * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 := by
    have hdiff : a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 - (a * ‖u‖ + c * ‖v‖) ^ 2 =
        a * c * (‖u‖ - ‖v‖) ^ 2 + (1 - (a + c)) * (a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2) := by ring
    have hrem : 1 - (a + c) = 0 := by linarith
    rw [hrem, zero_mul, add_zero] at hdiff
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg ha hc]
  simp only [smul_eq_mul]
  rw [hcomb]
  linarith

/-- Convexity of the linear-transform $\ell_1$ regularizer `x ↦ ‖H x‖₁` on
`EuclideanSpace ℝ nX`. -/
theorem convexOn_weightedL1_mulVec {nX m : Type*} [Fintype nX] [Fintype m]
    (H : Matrix m nX ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ nX ↦ weightedL1 1 (WithLp.toLp 2 (H *ᵥ x.ofLp))) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  dsimp only
  rw [toLp_mulVec_smul_add]
  exact (convexOn_weightedL1 (ι := m) zero_le_one).2 (mem_univ _) (mem_univ _) ha hc hac

/-- For nonnegative regularization weights `0 ≤ μ₁` and `0 ≤ μ₂`, the dual-transform compressed
sensing cost functional `csObjective b F μ₁ μ₂ H₁ H₂` is convex on `Set.univ`. -/
theorem convexOn_csObjective {nX nD m₁ m₂ : Type*} [Fintype nX] [Fintype nD]
    [Fintype m₁] [Fintype m₂] (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) :
    ConvexOn ℝ Set.univ (csObjective b F μ₁ μ₂ H₁ H₂) := by
  have hsum := (convexOn_dataMisfit_mulVec b F).add
    (((convexOn_weightedL1_mulVec H₁).smul hμ₁).add ((convexOn_weightedL1_mulVec H₂).smul hμ₂))
  refine ⟨convex_univ, fun x hx y hy a c ha hc hac ↦ ?_⟩
  simpa only [csObjective_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc] using
    hsum.2 hx hy ha hc hac

private lemma continuous_toLp_mulVec {nX m : Type*} [Fintype nX] (M : Matrix m nX ℝ) :
    Continuous (fun x : EuclideanSpace ℝ nX ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : nX ↦ ℝ)))

/-- Continuity of the dual-transform compressed sensing cost functional
`csObjective b F μ₁ μ₂ H₁ H₂` on `EuclideanSpace ℝ nX` for any weights `μ₁, μ₂ : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_csObjective {nX nD m₁ m₂ : Type*} [Fintype nX] [Fintype nD]
    [Fintype m₁] [Fintype m₂] (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) :
    Continuous (csObjective b F μ₁ μ₂ H₁ H₂) := by
  have hmis : Continuous (fun x : EuclideanSpace ℝ nX ↦
      (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2) :=
    continuous_const.mul ((continuous_const.sub (continuous_toLp_mulVec F)).norm.pow 2)
  have hl1 : Continuous (fun x : EuclideanSpace ℝ nX ↦
      μ₁ * weightedL1 1 (WithLp.toLp 2 (H₁ *ᵥ x.ofLp))) :=
    continuous_const.mul ((continuous_weightedL1 1).comp (continuous_toLp_mulVec H₁))
  have hl2 : Continuous (fun x : EuclideanSpace ℝ nX ↦
      μ₂ * weightedL1 1 (WithLp.toLp 2 (H₂ *ᵥ x.ofLp))) :=
    continuous_const.mul ((continuous_weightedL1 1).comp (continuous_toLp_mulVec H₂))
  exact (hmis.add hl1).add hl2

section StackedMatrix

variable {nX m₁ m₂ : Type*}

/-- Stacked regularization operator $H = \begin{bmatrix} \mu_1 H_1 \\ \mu_2 H_2 \end{bmatrix}$
mapping `nX` into the disjoint union index type `m₁ ⊕ m₂`. -/
noncomputable def csStackedMatrix (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) :
    Matrix (m₁ ⊕ m₂) nX ℝ :=
  Matrix.of fun s j ↦ Sum.elim (fun i₁ ↦ μ₁ * H₁ i₁ j) (fun i₂ ↦ μ₂ * H₂ i₂ j) s

/-- Definitional formula for `csStackedMatrix`. -/
theorem csStackedMatrix_def (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) :
    csStackedMatrix μ₁ μ₂ H₁ H₂ =
      Matrix.of fun s j ↦ Sum.elim (fun i₁ ↦ μ₁ * H₁ i₁ j) (fun i₂ ↦ μ₂ * H₂ i₂ j) s := rfl

@[simp, grind =]
theorem csStackedMatrix_inl (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ)
    (i₁ : m₁) (j : nX) : csStackedMatrix μ₁ μ₂ H₁ H₂ (Sum.inl i₁) j = μ₁ * H₁ i₁ j := rfl

@[simp, grind =]
theorem csStackedMatrix_inr (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ)
    (i₂ : m₂) (j : nX) : csStackedMatrix μ₁ μ₂ H₁ H₂ (Sum.inr i₂) j = μ₂ * H₂ i₂ j := rfl

@[simp, grind =]
theorem csStackedMatrix_mulVec_inl [Fintype nX] (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ)
    (H₂ : Matrix m₂ nX ℝ) (v : nX → ℝ) (i₁ : m₁) :
    (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ v) (Sum.inl i₁) = μ₁ * (H₁ *ᵥ v) i₁ := by
  simp only [Matrix.mulVec, dotProduct, csStackedMatrix_inl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =]
theorem csStackedMatrix_mulVec_inr [Fintype nX] (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ)
    (H₂ : Matrix m₂ nX ℝ) (v : nX → ℝ) (i₂ : m₂) :
    (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ v) (Sum.inr i₂) = μ₂ * (H₂ *ᵥ v) i₂ := by
  simp only [Matrix.mulVec, dotProduct, csStackedMatrix_inr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- If `μ₂ ≠ 0` and `H₂.mulVec` is injective, then `(csStackedMatrix μ₁ μ₂ H₁ H₂).mulVec` is
injective for any weight `μ₁` and any transform matrix `H₁` (including rank-deficient,
overcomplete, or zero `H₁`). -/
theorem injective_csStackedMatrix_mulVec_of_right [Fintype nX] (μ₁ : ℝ) {μ₂ : ℝ} (hμ₂ : μ₂ ≠ 0)
    (H₁ : Matrix m₁ nX ℝ) {H₂ : Matrix m₂ nX ℝ} (hH₂ : Function.Injective H₂.mulVec) :
    Function.Injective (csStackedMatrix μ₁ μ₂ H₁ H₂).mulVec := by
  intro v₁ v₂ hv
  apply hH₂
  ext i₂
  have hinr := congr_fun hv (Sum.inr i₂)
  rw [csStackedMatrix_mulVec_inr, csStackedMatrix_mulVec_inr] at hinr
  exact mul_left_cancel₀ hμ₂ hinr

end StackedMatrix

section ObjectiveAndSplitting

/-- Exact $\ell_1$ decomposition for `csStackedMatrix` with general real weights `μ₁, μ₂ : ℝ`:
`‖[μ₁ H₁; μ₂ H₂] x‖₁ = |μ₁| ‖H₁ x‖₁ + |μ₂| ‖H₂ x‖₁`. -/
theorem weightedL1_csStackedMatrix_abs {nX m₁ m₂ : Type*} [Fintype nX] [Fintype m₁] [Fintype m₂]
    (μ₁ μ₂ : ℝ) (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) (x : EuclideanSpace ℝ nX) :
    weightedL1 1 (WithLp.toLp 2 (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ x.ofLp)) =
      |μ₁| * weightedL1 1 (WithLp.toLp 2 (H₁ *ᵥ x.ofLp)) +
        |μ₂| * weightedL1 1 (WithLp.toLp 2 (H₂ *ᵥ x.ofLp)) := by
  rw [weightedL1_def, weightedL1_def, weightedL1_def, one_mul, one_mul, one_mul,
    Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    simp [abs_mul]
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp [abs_mul]

/-- For `0 ≤ μ₁` and `0 ≤ μ₂`, the $\ell_1$ norm of `csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ x` equals the
weighted sum `μ₁ * ‖H₁ x‖₁ + μ₂ * ‖H₂ x‖₁`. -/
theorem weightedL1_csStackedMatrix {nX m₁ m₂ : Type*} [Fintype nX] [Fintype m₁] [Fintype m₂]
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) (x : EuclideanSpace ℝ nX) :
    weightedL1 1 (WithLp.toLp 2 (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ x.ofLp)) =
      μ₁ * weightedL1 1 (WithLp.toLp 2 (H₁ *ᵥ x.ofLp)) +
        μ₂ * weightedL1 1 (WithLp.toLp 2 (H₂ *ᵥ x.ofLp)) := by
  rw [weightedL1_csStackedMatrix_abs, abs_of_nonneg hμ₁, abs_of_nonneg hμ₂]

/-- Reformulation of `csObjective` via the single stacked transform `csStackedMatrix` when
`0 ≤ μ₁` and `0 ≤ μ₂`. -/
theorem csObjective_eq_stacked {nX nD m₁ m₂ : Type*} [Fintype nX] [Fintype nD]
    [Fintype m₁] [Fintype m₂] (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ) (x : EuclideanSpace ℝ nX) :
    csObjective b F μ₁ μ₂ H₁ H₂ x =
      (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 +
        weightedL1 1 (WithLp.toLp 2 (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ x.ofLp)) := by
  rw [csObjective_def, weightedL1_csStackedMatrix hμ₁ hμ₂, add_assoc]

/-- Exact equivalence between constrained minimization of `(1 / 2) * ‖b - F x‖₂² + ‖q‖₁` subject to
the linear splitting constraint `H x - q = 0` (where `H = csStackedMatrix μ₁ μ₂ H₁ H₂`,
`0 ≤ μ₁`, `0 ≤ μ₂`) and unconstrained minimization of `csObjective b F μ₁ μ₂ H₁ H₂`. -/
theorem isMinOn_csSplit_iff {nX nD m₁ m₂ : Type*} [Fintype nX] [Fintype nD]
    [Fintype m₁] [Fintype m₂] (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ)
    (xStar : EuclideanSpace ℝ nX) (qStar : EuclideanSpace ℝ (m₁ ⊕ m₂)) :
    ((xStar, qStar) ∈
        {p : EuclideanSpace ℝ nX × EuclideanSpace ℝ (m₁ ⊕ m₂) |
          WithLp.toLp 2 (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ p.1.ofLp) - p.2 = 0} ∧
      IsMinOn
        (fun p : EuclideanSpace ℝ nX × EuclideanSpace ℝ (m₁ ⊕ m₂) ↦
          (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ p.1.ofLp)‖ ^ 2 + weightedL1 1 p.2)
        {p | WithLp.toLp 2 (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ p.1.ofLp) - p.2 = 0}
        (xStar, qStar)) ↔
      (qStar = WithLp.toLp 2 (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ xStar.ofLp) ∧
        IsMinOn (csObjective b F μ₁ μ₂ H₁ H₂) Set.univ xStar) := by
  set H := csStackedMatrix μ₁ μ₂ H₁ H₂
  rw [isMinOn_iff, isMinOn_univ_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hq : qStar = WithLp.toLp 2 (H *ᵥ xStar.ofLp) := (sub_eq_zero.mp hfeas).symm
    refine ⟨hq, fun x ↦ ?_⟩
    have hle := hmin (x, WithLp.toLp 2 (H *ᵥ x.ofLp)) (sub_self _)
    dsimp only at hle
    rw [hq] at hle
    rwa [csObjective_eq_stacked b F hμ₁ hμ₂ H₁ H₂ xStar,
      csObjective_eq_stacked b F hμ₁ hμ₂ H₁ H₂ x]
  · rintro ⟨rfl, hmin⟩
    refine ⟨sub_self _, fun p hp ↦ ?_⟩
    have hp_eq : p.2 = WithLp.toLp 2 (H *ᵥ p.1.ofLp) := (sub_eq_zero.mp hp).symm
    have hle := hmin p.1
    rw [csObjective_eq_stacked b F hμ₁ hμ₂ H₁ H₂ xStar,
      csObjective_eq_stacked b F hμ₁ hμ₂ H₁ H₂ p.1] at hle
    dsimp only
    rwa [hp_eq]

private lemma norm_le_weightedL1_one {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    ‖y‖ ≤ weightedL1 1 y := by
  have hsq : ‖y‖ ^ 2 ≤ (weightedL1 1 y) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, weightedL1_def, one_mul]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (y i)
  have hnonneg : 0 ≤ weightedL1 1 y := weightedL1_nonneg zero_le_one y
  exact (Real.sqrt_sq (norm_nonneg y)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnonneg))

private lemma exists_pos_mul_norm_le_norm_mulVec {nX m : Type*} [Fintype nX] [Fintype m]
    {M : Matrix m nX ℝ} (hM : Function.Injective M.mulVec) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ nX, c * ‖x‖ ≤ ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ := by
  let L : EuclideanSpace ℝ nX →ₗ[ℝ] EuclideanSpace ℝ m :=
    (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin M).comp (WithLp.linearEquiv 2 ℝ (nX → ℝ)).toLinearMap)
  have hL_inj : Function.Injective L :=
    (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.injective.comp
      (hM.comp (WithLp.linearEquiv 2 ℝ (nX → ℝ)).injective)
  obtain ⟨K, hK_pos, hanti⟩ :=
    LinearMap.exists_antilipschitzWith L (LinearMap.ker_eq_bot.mpr hL_inj)
  have hK_real_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr hK_pos
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK_real_pos, fun x ↦ ?_⟩
  have hdist := hanti.le_mul_dist x 0
  rw [dist_zero_right, map_zero, dist_zero_right] at hdist
  have hLx : L x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl
  rw [hLx] at hdist
  rw [inv_mul_le_iff₀ hK_real_pos]
  exact hdist

/-- Existence of a global minimizer of `csObjective b F μ₁ μ₂ H₁ H₂` on `Set.univ` whenever
`0 < μ₁`, `0 < μ₂`, and `csStackedMatrix μ₁ μ₂ H₁ H₂` has trivial nullspace
(`Function.Injective (csStackedMatrix μ₁ μ₂ H₁ H₂).mulVec`). -/
theorem exists_isMinOn_csObjective_of_mulVec_injective {nX nD m₁ m₂ : Type*}
    [Fintype nX] [Fintype nD] [Fintype m₁] [Fintype m₂]
    (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {H₁ : Matrix m₁ nX ℝ} {H₂ : Matrix m₂ nX ℝ}
    (hH_inj : Function.Injective (csStackedMatrix μ₁ μ₂ H₁ H₂).mulVec) :
    ∃ xStar : EuclideanSpace ℝ nX, IsMinOn (csObjective b F μ₁ μ₂ H₁ H₂) Set.univ xStar := by
  set f : EuclideanSpace ℝ nX → ℝ := csObjective b F μ₁ μ₂ H₁ H₂
  set H : Matrix (m₁ ⊕ m₂) nX ℝ := csStackedMatrix μ₁ μ₂ H₁ H₂
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_norm_le_norm_mulVec hH_inj
  let S : Set (EuclideanSpace ℝ nX) := {x | f x ≤ f 0}
  have h0S : (0 : EuclideanSpace ℝ nX) ∈ S := show f 0 ≤ f 0 from le_rfl
  have hS_closed : IsClosed S :=
    isClosed_Iic.preimage (continuous_csObjective b F μ₁ μ₂ H₁ H₂)
  have hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ nX) (f 0 / c) := by
    intro x hx
    have hx_le : f x ≤ f 0 := hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hstacked := csObjective_eq_stacked b F hμ₁.le hμ₂.le H₁ H₂ x
    have hmis_nn : 0 ≤ (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 := by positivity
    have hl1_le : weightedL1 1 (WithLp.toLp 2 (H *ᵥ x.ofLp)) ≤ f 0 := by
      dsimp only [f, H] at hx_le ⊢
      linarith
    have hnorm_le : c * ‖x‖ ≤ f 0 :=
      (hc_bound x).trans ((norm_le_weightedL1_one _).trans hl1_le)
    exact (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hnorm_le)
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ nX) (f 0 / c)).of_isClosed_subset
      hS_closed hS_sub
  obtain ⟨xStar, _, hxStar_min⟩ :=
    hS_compact.exists_isMinOn ⟨0, h0S⟩ (continuous_csObjective b F μ₁ μ₂ H₁ H₂).continuousOn
  refine ⟨xStar, isMinOn_univ_iff.mpr fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · exact hxStar_min hx
  · have hx_gt : f 0 < f x := lt_of_not_ge hx
    exact (hxStar_min h0S).trans hx_gt.le

end ObjectiveAndSplitting

/-! ### 2. Scaled augmented Lagrangian and bridge to `ADMM.admmAugLagrangian` -/

section AugmentedLagrangian

variable {nX nD mQ : Type*} [Fintype nX] [Fintype nD] [Fintype mQ]

/-- Scaled ADMM augmented Lagrangian
$\mathcal{L}_\rho(x, q, u) = \frac{1}{2}\|b - F x\|_2^2 + \|q\|_1 +
\frac{\rho}{2}\|H x - q + u\|_2^2 - \frac{\rho}{2}\|u\|_2^2$ for the compressed sensing splitting
problem `H x - q = 0` with scaled dual variable `u`. -/
noncomputable def csScaledAugLagrangian (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (H : Matrix mQ nX ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ nX) (q u : EuclideanSpace ℝ mQ) : ℝ :=
  (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 + weightedL1 1 q +
    (ρ / 2) * ‖WithLp.toLp 2 (H *ᵥ x.ofLp) - q + u‖ ^ 2 - (ρ / 2) * ‖u‖ ^ 2

/-- Definitional formula for `csScaledAugLagrangian`. -/
theorem csScaledAugLagrangian_def (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (H : Matrix mQ nX ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ nX) (q u : EuclideanSpace ℝ mQ) :
    csScaledAugLagrangian b F H ρ x q u =
      (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 + weightedL1 1 q +
        (ρ / 2) * ‖WithLp.toLp 2 (H *ᵥ x.ofLp) - q + u‖ ^ 2 - (ρ / 2) * ‖u‖ ^ 2 := rfl

@[simp, grind =]
theorem csScaledAugLagrangian_zero_penalty (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (H : Matrix mQ nX ℝ) (x : EuclideanSpace ℝ nX) (q u : EuclideanSpace ℝ mQ) :
    csScaledAugLagrangian b F H 0 x q u =
      (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 + weightedL1 1 q := by
  simp [csScaledAugLagrangian_def]

/-- On any primally feasible pair `H x - q = 0`, `csScaledAugLagrangian` reduces to the split
primal objective `(1 / 2) * ‖b - F x‖₂² + ‖q‖₁`. -/
theorem csScaledAugLagrangian_of_feasible (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    {H : Matrix mQ nX ℝ} (ρ : ℝ) {x : EuclideanSpace ℝ nX} {q : EuclideanSpace ℝ mQ}
    (hfeas : WithLp.toLp 2 (H *ᵥ x.ofLp) - q = 0) (u : EuclideanSpace ℝ mQ) :
    csScaledAugLagrangian b F H ρ x q u =
      (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2 + weightedL1 1 q := by
  rw [csScaledAugLagrangian_def, hfeas, zero_add]; ring

/-- Exact algebraic bridge between `csScaledAugLagrangian` in scaled dual variable `u` and
`ADMM.admmAugLagrangian` in unscaled dual multiplier `lam = ρ • u`. -/
theorem csScaledAugLagrangian_coe_eq_admmAugLagrangian [DecidableEq nX]
    (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ) (H : Matrix mQ nX ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ nX) (q u : EuclideanSpace ℝ mQ) :
    ((csScaledAugLagrangian b F H ρ x q u : ℝ) : EReal) =
      ADMM.admmAugLagrangian
        (fun y ↦ (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal))
        (fun w ↦ (weightedL1 1 w : EReal))
        (Matrix.toEuclideanLin H).toContinuousLinearMap
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mQ))
        0 ρ x q (ρ • u) := by
  rw [ADMM.admmAugLagrangian_eq, csScaledAugLagrangian_def]
  simp only [← EReal.coe_add, EReal.coe_eq_coe_iff, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, neg_apply, ContinuousLinearMap.id_apply, sub_zero, ← sub_eq_add_neg]
  set r : EuclideanSpace ℝ mQ := WithLp.toLp 2 (H *ᵥ x.ofLp) - q
  rw [norm_add_sq_real r u, real_inner_smul_left, real_inner_comm u r]
  ring

end AugmentedLagrangian

/-- Any ADMM Lagrangian saddle point `(xStar, qStar, lamStar)` for `H = csStackedMatrix μ₁ μ₂ H₁ H₂`
(`0 ≤ μ₁`, `0 ≤ μ₂`) satisfies `qStar = H xStar` and globally minimizes `csObjective` on
`Set.univ`. -/
theorem isMinOn_csObjective_of_isAdmmSaddlePoint {nX nD m₁ m₂ : Type*}
    [Fintype nX] [DecidableEq nX] [Fintype nD] [Fintype m₁] [Fintype m₂]
    (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (H₁ : Matrix m₁ nX ℝ) (H₂ : Matrix m₂ nX ℝ)
    {xStar : EuclideanSpace ℝ nX} {qStar lamStar : EuclideanSpace ℝ (m₁ ⊕ m₂)}
    (hsad : ADMM.IsAdmmSaddlePoint
      (fun y ↦ (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal))
      (fun w ↦ (weightedL1 1 w : EReal))
      (Matrix.toEuclideanLin (csStackedMatrix μ₁ μ₂ H₁ H₂)).toContinuousLinearMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (m₁ ⊕ m₂)))
      0 xStar qStar lamStar) :
    qStar = WithLp.toLp 2 (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ xStar.ofLp) ∧
      IsMinOn (csObjective b F μ₁ μ₂ H₁ H₂) Set.univ xStar := by
  set H := csStackedMatrix μ₁ μ₂ H₁ H₂
  have hf_bot : ∀ y : EuclideanSpace ℝ nX,
      (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal) ≠ ⊥ :=
    fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ w : EuclideanSpace ℝ (m₁ ⊕ m₂), (weightedL1 1 w : EReal) ≠ ⊥ :=
    fun _ ↦ EReal.coe_ne_bot _
  have hdom : ∃ (y : EuclideanSpace ℝ nX) (w : EuclideanSpace ℝ (m₁ ⊕ m₂)),
      (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal) ≠ ⊤ ∧
        (weightedL1 1 w : EReal) ≠ ⊤ :=
    ⟨0, 0, EReal.coe_ne_top _, EReal.coe_ne_top _⟩
  have hpf := hsad.primal_feasible hf_bot hg_bot hdom
  have hfeas : WithLp.toLp 2 (H *ᵥ xStar.ofLp) - qStar = 0 := by
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      neg_apply, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] using hpf.2.2.2.2
  refine (isMinOn_csSplit_iff b F hμ₁ hμ₂ H₁ H₂ xStar qStar).mp
    ⟨hfeas, isMinOn_iff.mpr fun p hp ↦ ?_⟩
  have hp_feas :
      (Matrix.toEuclideanLin H).toContinuousLinearMap p.1 +
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (m₁ ⊕ m₂))) p.2 = 0 := by
    have hp' : WithLp.toLp 2 (H *ᵥ p.1.ofLp) - p.2 = 0 := hp
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      neg_apply, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] using hp'
  have hopt := hsad.primal_optimal hf_bot hg_bot hdom hp_feas
  rwa [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt

/-! ### 3. ADMM primal subproblem characterizations: normal equations and soft-thresholding -/

private lemma inner_toLp_mulVec_right {m n : Type*} [Fintype m] [Fintype n]
    (v : EuclideanSpace ℝ m) (M : Matrix m n ℝ) (d : EuclideanSpace ℝ n) :
    ⟪v, WithLp.toLp 2 (M *ᵥ d.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp), d⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct_comm (M *ᵥ d.ofLp), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma dotProduct_transpose_mul_self_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

section Subproblems

variable {nX nD mQ : Type*} [Fintype nX] [Fintype nD] [Fintype mQ]

/-- Exact quadratic Taylor expansion of `x ↦ csScaledAugLagrangian b F H ρ x q u` around any
basepoint `xNext`. -/
theorem csScaledAugLagrangian_sub_x (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (H : Matrix mQ nX ℝ) (ρ : ℝ) (q u : EuclideanSpace ℝ mQ) (xNext y : EuclideanSpace ℝ nX) :
    csScaledAugLagrangian b F H ρ y q u - csScaledAugLagrangian b F H ρ xNext q u =
      ⟪WithLp.toLp 2 ((Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ xNext.ofLp -
          (Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q - u).ofLp))), y - xNext⟫_ℝ +
        (1 / 2) * ‖WithLp.toLp 2 (F *ᵥ (y - xNext).ofLp)‖ ^ 2 +
        (ρ / 2) * ‖WithLp.toLp 2 (H *ᵥ (y - xNext).ofLp)‖ ^ 2 := by
  set d : EuclideanSpace ℝ nX := y - xNext
  have hy : y = xNext + d := by simp [d]
  have hFy : WithLp.toLp 2 (F *ᵥ y.ofLp) =
      WithLp.toLp 2 (F *ᵥ xNext.ofLp) + WithLp.toLp 2 (F *ᵥ d.ofLp) := by
    ext i; simp [hy, Matrix.mulVec_add]
  have hHy : WithLp.toLp 2 (H *ᵥ y.ofLp) =
      WithLp.toLp 2 (H *ᵥ xNext.ofLp) + WithLp.toLp 2 (H *ᵥ d.ofLp) := by
    ext i; simp [hy, Matrix.mulVec_add]
  have hmis_diff : b - WithLp.toLp 2 (F *ᵥ y.ofLp) =
      (b - WithLp.toLp 2 (F *ᵥ xNext.ofLp)) - WithLp.toLp 2 (F *ᵥ d.ofLp) := by rw [hFy]; abel
  have hpen_diff : WithLp.toLp 2 (H *ᵥ y.ofLp) - q + u =
      (WithLp.toLp 2 (H *ᵥ xNext.ofLp) - (q - u)) + WithLp.toLp 2 (H *ᵥ d.ofLp) := by rw [hHy]; abel
  have hpen_base : WithLp.toLp 2 (H *ᵥ xNext.ofLp) - q + u =
      WithLp.toLp 2 (H *ᵥ xNext.ofLp) - (q - u) := by abel
  have hinner_F : ⟪b - WithLp.toLp 2 (F *ᵥ xNext.ofLp), WithLp.toLp 2 (F *ᵥ d.ofLp)⟫_ℝ =
      ⟪WithLp.toLp 2 (Fᵀ *ᵥ b.ofLp - (Fᵀ * F) *ᵥ xNext.ofLp), d⟫_ℝ := by
    rw [inner_toLp_mulVec_right]; congr 1; ext j; simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hinner_H : ⟪WithLp.toLp 2 (H *ᵥ xNext.ofLp) - (q - u), WithLp.toLp 2 (H *ᵥ d.ofLp)⟫_ℝ =
      ⟪WithLp.toLp 2 ((Hᵀ * H) *ᵥ xNext.ofLp - Hᵀ *ᵥ (q - u).ofLp), d⟫_ℝ := by
    rw [inner_toLp_mulVec_right]; congr 1; ext j; simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hgrad_split :
      WithLp.toLp 2 ((Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ xNext.ofLp -
          (Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q - u).ofLp))) =
        -WithLp.toLp 2 (Fᵀ *ᵥ b.ofLp - (Fᵀ * F) *ᵥ xNext.ofLp) +
          ρ • WithLp.toLp 2 ((Hᵀ * H) *ᵥ xNext.ofLp - Hᵀ *ᵥ (q - u).ofLp) := by
    ext j; simp [Matrix.add_mulVec, Matrix.smul_mulVec]; ring
  rw [csScaledAugLagrangian_def, csScaledAugLagrangian_def, hmis_diff, hpen_diff, hpen_base,
    norm_sub_sq_real, norm_add_sq_real, hinner_F, hinner_H, hgrad_split, inner_add_left,
    inner_neg_left, real_inner_smul_left]
  ring

/-- **ADMM Step 1 normal-equations optimality**: for `0 ≤ ρ`, `xNext` globally minimizes
`x ↦ csScaledAugLagrangian b F H ρ x q u` on `Set.univ` if and only if `xNext` solves the linear
normal equations `(Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ xNext = Fᵀ *ᵥ b + ρ • (Hᵀ *ᵥ (q - u))`. -/
theorem isMinOn_csScaledAugLagrangian_x_iff_normalEq (b : EuclideanSpace ℝ nD)
    (F : Matrix nD nX ℝ) (H : Matrix mQ nX ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (q u : EuclideanSpace ℝ mQ) (xNext : EuclideanSpace ℝ nX) :
    IsMinOn (fun x ↦ csScaledAugLagrangian b F H ρ x q u) Set.univ xNext ↔
      (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ xNext.ofLp =
        Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q - u).ofLp) := by
  set gVec : EuclideanSpace ℝ nX :=
    WithLp.toLp 2 ((Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ xNext.ofLp -
      (Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q - u).ofLp)))
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    suffices hg0 : gVec = 0 from sub_eq_zero.mp (congr_arg WithLp.ofLp hg0)
    by_contra hg_ne
    have hg_pos : 0 < ‖gVec‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    set cQuad : ℝ :=
      ‖WithLp.toLp 2 (F *ᵥ gVec.ofLp)‖ ^ 2 + ρ * ‖WithLp.toLp 2 (H *ᵥ gVec.ofLp)‖ ^ 2
    have hcQuad_pos : 0 < cQuad + 1 := by dsimp only [cQuad]; positivity
    set t : ℝ := ‖gVec‖ ^ 2 / (cQuad + 1)
    have ht_pos : 0 < t := div_pos hg_pos hcQuad_pos
    have hstep := hmin (xNext - t • gVec)
    have hexp := csScaledAugLagrangian_sub_x b F H ρ q u xNext (xNext - t • gVec)
    have hdiff_eq : xNext - t • gVec - xNext = -(t • gVec) := by abel
    have hF_smul : WithLp.toLp 2 (F *ᵥ (-(t • gVec)).ofLp) =
        (-t) • WithLp.toLp 2 (F *ᵥ gVec.ofLp) := by
      ext i; simp [Matrix.mulVec_neg, Matrix.mulVec_smul]
    have hH_smul : WithLp.toLp 2 (H *ᵥ (-(t • gVec)).ofLp) =
        (-t) • WithLp.toLp 2 (H *ᵥ gVec.ofLp) := by
      ext i; simp [Matrix.mulVec_neg, Matrix.mulVec_smul]
    rw [hdiff_eq, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hF_smul, hH_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht_pos, mul_pow, mul_pow] at hexp
    have hnonneg : 0 ≤ -(t * ‖gVec‖ ^ 2) + (1 / 2) * t ^ 2 * cQuad := by
      dsimp only [cQuad, gVec] at hexp ⊢; linarith
    have htc : t * (cQuad + 1) = ‖gVec‖ ^ 2 := div_mul_cancel₀ _ hcQuad_pos.ne'
    have hstrict : -(t * ‖gVec‖ ^ 2) + (1 / 2) * t ^ 2 * cQuad < 0 := by
      have hc0 : 0 ≤ cQuad := by dsimp only [cQuad]; positivity
      nlinarith
    linarith
  · intro heq y
    have hexp := csScaledAugLagrangian_sub_x b F H ρ q u xNext y
    have hg0 : gVec = 0 := by ext j; simp [gVec, heq]
    dsimp only [gVec] at hg0
    rw [hg0, inner_zero_left, zero_add] at hexp
    have hquad_nonneg :
        0 ≤ (1 / 2) * ‖WithLp.toLp 2 (F *ᵥ (y - xNext).ofLp)‖ ^ 2 +
          (ρ / 2) * ‖WithLp.toLp 2 (H *ᵥ (y - xNext).ofLp)‖ ^ 2 := by positivity
    linarith

/-- Bridge between `ADMM.IsAdmmXMin` at `(q, ρ • u)` and the compressed sensing normal equations
for `0 ≤ ρ`. -/
theorem isAdmmXMin_cs_iff_normalEq [DecidableEq nX] (b : EuclideanSpace ℝ nD)
    (F : Matrix nD nX ℝ) (H : Matrix mQ nX ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (q u : EuclideanSpace ℝ mQ) (xNext : EuclideanSpace ℝ nX) :
    ADMM.IsAdmmXMin (fun x ↦ (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ x.ofLp)‖ ^ 2)
        (Matrix.toEuclideanLin H).toContinuousLinearMap
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mQ)) 0 ρ q (ρ • u) xNext ↔
      (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ xNext.ofLp =
        Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q - u).ofLp) := by
  rw [ADMM.isAdmmXMin_iff_augLagrangian (g := fun w ↦ (weightedL1 1 w : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    ← isMinOn_csScaledAugLagrangian_x_iff_normalEq b F H hρ q u xNext, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [← csScaledAugLagrangian_coe_eq_admmAugLagrangian,
    ← csScaledAugLagrangian_coe_eq_admmAugLagrangian, EReal.coe_le_coe_iff]

end Subproblems

section NormalMatrixDefiniteness

/-- For `0 ≤ ρ`, the ADMM normal-equations matrix `Fᵀ * F + ρ • (Hᵀ * H)` is positive semidefinite.
-/
theorem posSemidef_csNormalMatrix {nX nD mQ : Type*} [Finite nX] [Fintype nD] [Fintype mQ]
    (F : Matrix nD nX ℝ) (H : Matrix mQ nX ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Fᵀ * F + ρ • (Hᵀ * H)).PosSemidef := by
  cases nonempty_fintype nX
  have hsymm : (Fᵀ * F + ρ • (Hᵀ * H)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_transpose_mul_self_eq_norm_sq]
  positivity

/-- Sufficient condition for positive definiteness of `Fᵀ * F + ρ • (Hᵀ * H)`: if `0 < ρ` and
`H` has trivial nullspace (`Function.Injective H.mulVec`), then `(Fᵀ * F + ρ • (Hᵀ * H)).PosDef`. -/
theorem posDef_csNormalMatrix_of_mulVec_injective {nX nD mQ : Type*} [Fintype nX] [Fintype nD]
    [Fintype mQ] (F : Matrix nD nX ℝ) {H : Matrix mQ nX ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH_inj : Function.Injective H.mulVec) :
    (Fᵀ * F + ρ • (Hᵀ * H)).PosDef := by
  have hpsd := posSemidef_csNormalMatrix F H hρ.le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_transpose_mul_self_eq_norm_sq]
  have hHv_ne : WithLp.toLp 2 (H *ᵥ v) ≠ 0 := fun h0 ↦
    hv (hH_inj (by simpa using congr_arg WithLp.ofLp h0))
  have hHv_pos : 0 < ‖WithLp.toLp 2 (H *ᵥ v)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hHv_ne)
  have hFv_nonneg : 0 ≤ ‖WithLp.toLp 2 (F *ᵥ v)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Sufficient condition for positive definiteness of the dual-transform CS normal matrix
`Fᵀ * F + ρ • (Hᵀ * H)` where `H = csStackedMatrix μ₁ μ₂ H₁ H₂`: if `0 < ρ`, `μ₂ ≠ 0`, and
`H₂.mulVec` is injective, then `(Fᵀ * F + ρ • (Hᵀ * H)).PosDef` for any `F` and any `H₁`. -/
theorem posDef_csNormalMatrix_of_right_injective {nX nD m₁ m₂ : Type*}
    [Fintype nX] [Fintype nD] [Fintype m₁] [Fintype m₂]
    (F : Matrix nD nX ℝ) (μ₁ : ℝ) {μ₂ : ℝ} (hμ₂ : μ₂ ≠ 0)
    (H₁ : Matrix m₁ nX ℝ) {H₂ : Matrix m₂ nX ℝ} (hH₂ : Function.Injective H₂.mulVec)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (Fᵀ * F + ρ • ((csStackedMatrix μ₁ μ₂ H₁ H₂)ᵀ * csStackedMatrix μ₁ μ₂ H₁ H₂)).PosDef :=
  posDef_csNormalMatrix_of_mulVec_injective F hρ
    (injective_csStackedMatrix_mulVec_of_right μ₁ hμ₂ H₁ hH₂)

end NormalMatrixDefiniteness

section SubproblemsUniqueAndSoftThreshold

variable {nX nD mQ : Type*} [Fintype nX] [Fintype nD] [Fintype mQ]

/-- Unique solvability of the ADMM Step 1 normal equations when
`(Fᵀ * F + ρ • (Hᵀ * H)).PosDef`. -/
theorem existsUnique_csNormalEq (b : EuclideanSpace ℝ nD) {F : Matrix nD nX ℝ}
    {H : Matrix mQ nX ℝ} {ρ : ℝ} (hpd : (Fᵀ * F + ρ • (Hᵀ * H)).PosDef)
    (q u : EuclideanSpace ℝ mQ) :
    ∃! xNext : EuclideanSpace ℝ nX,
      (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ xNext.ofLp =
        Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q - u).ofLp) := by
  classical
  set M : Matrix nX nX ℝ := Fᵀ * F + ρ • (Hᵀ * H)
  set rhs : nX → ℝ := Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q - u).ofLp)
  obtain ⟨uM, huM⟩ := hpd.isUnit
  refine ⟨WithLp.toLp 2 ((↑uM⁻¹ : Matrix nX nX ℝ) *ᵥ rhs), ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [← huM, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · ext j
    have hsol : M *ᵥ (WithLp.toLp 2 ((↑uM⁻¹ : Matrix nX nX ℝ) *ᵥ rhs)).ofLp = rhs := by
      dsimp only; rw [← huM, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    exact congr_fun (hpd.mulVec_injective (hy.trans hsol.symm)) j

/-- Unique global minimizer of `x ↦ csScaledAugLagrangian b F H ρ x q u` when `0 ≤ ρ` and
`(Fᵀ * F + ρ • (Hᵀ * H)).PosDef`. -/
theorem existsUnique_isMinOn_csScaledAugLagrangian_x (b : EuclideanSpace ℝ nD)
    {F : Matrix nD nX ℝ} {H : Matrix mQ nX ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpd : (Fᵀ * F + ρ • (Hᵀ * H)).PosDef) (q u : EuclideanSpace ℝ mQ) :
    ∃! xNext : EuclideanSpace ℝ nX,
      IsMinOn (fun x ↦ csScaledAugLagrangian b F H ρ x q u) Set.univ xNext := by
  simp only [isMinOn_csScaledAugLagrangian_x_iff_normalEq b F H hρ q u]
  exact existsUnique_csNormalEq b hpd q u

/-- **ADMM Step 2 soft-thresholding optimality**: for `0 < ρ`, `qNext` globally minimizes
`q ↦ csScaledAugLagrangian b F H ρ xNext q u` on `Set.univ` if and only if
`qNext = EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ xNext.ofLp) + u)`. -/
theorem isMinOn_csScaledAugLagrangian_q_iff_softThreshold (b : EuclideanSpace ℝ nD)
    (F : Matrix nD nX ℝ) (H : Matrix mQ nX ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (xNext : EuclideanSpace ℝ nX) (u qNext : EuclideanSpace ℝ mQ) :
    IsMinOn (fun q ↦ csScaledAugLagrangian b F H ρ xNext q u) Set.univ qNext ↔
      qNext = EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ xNext.ofLp) + u) := by
  set y : EuclideanSpace ℝ mQ := WithLp.toLp 2 (H *ᵥ xNext.ofLp) + u
  have hlam : 0 ≤ 1 / ρ := div_nonneg zero_le_one hρ.le
  rw [isMinOn_univ_iff, ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hlam y qNext]
  refine forall_congr' fun q' ↦ ?_
  have hrewrite : ∀ w : EuclideanSpace ℝ mQ,
      csScaledAugLagrangian b F H ρ xNext w u =
        ((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ xNext.ofLp)‖ ^ 2 - (ρ / 2) * ‖u‖ ^ 2) +
          ρ * ((1 / 2) * ‖y - w‖ ^ 2 + (1 / ρ) * ∑ j : mQ, |w j|) := fun w ↦ by
    rw [csScaledAugLagrangian_def, weightedL1_def, one_mul]
    have hdiff : WithLp.toLp 2 (H *ᵥ xNext.ofLp) - w + u = y - w := by simp only [y]; abel
    rw [hdiff]
    field_simp [hρ.ne']
    ring
  rw [hrewrite qNext, hrewrite q']
  constructor <;> intro h
  · have hmul : ρ * ((1 / 2) * ‖y - qNext‖ ^ 2 + (1 / ρ) * ∑ j : mQ, |qNext j|) ≤
        ρ * ((1 / 2) * ‖y - q'‖ ^ 2 + (1 / ρ) * ∑ j : mQ, |q' j|) := by linarith
    exact le_of_mul_le_mul_left hmul hρ
  · have hmul := mul_le_mul_of_nonneg_left h hρ.le
    linarith

end SubproblemsUniqueAndSoftThreshold

/-- Bridge between `ADMM.IsAdmmZMin` at `(xNext, ρ • u)` and coordinatewise soft-thresholding
`EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ xNext.ofLp) + u)` for `0 < ρ`. -/
theorem isAdmmZMin_cs_iff_softThreshold {nX mQ : Type*} [Fintype nX] [DecidableEq nX] [Fintype mQ]
    (H : Matrix mQ nX ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (xNext : EuclideanSpace ℝ nX) (u qNext : EuclideanSpace ℝ mQ) :
    ADMM.IsAdmmZMin (fun q ↦ (weightedL1 1 q : EReal))
        (Matrix.toEuclideanLin H).toContinuousLinearMap
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mQ)) 0 ρ xNext (ρ • u) qNext ↔
      qNext = EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ xNext.ofLp) + u) := by
  let b₀ : EuclideanSpace ℝ Unit := 0
  let F₀ : Matrix Unit nX ℝ := 0
  rw [ADMM.isAdmmZMin_iff_augLagrangian
    (f := fun x ↦ (((1 / 2) * ‖b₀ - WithLp.toLp 2 (F₀ *ᵥ x.ofLp)‖ ^ 2 : ℝ) : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    ← isMinOn_csScaledAugLagrangian_q_iff_softThreshold b₀ F₀ H hρ xNext u qNext, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  rw [← csScaledAugLagrangian_coe_eq_admmAugLagrangian,
    ← csScaledAugLagrangian_coe_eq_admmAugLagrangian, EReal.coe_le_coe_iff]

/-! ### 4. Scaled ADMM trajectories, raw paper dual update, and global $O(1/N)$ convergence -/

section TrajectoryDefs

variable {nX nD mQ : Type*} [Fintype nX] [Fintype nD] [Fintype mQ]

/-- Trajectory predicate for the compressed sensing ADMM algorithm in scaled dual form:
at each step `k`, `x (k + 1)` solves the normal equations, `q (k + 1)` is computed by
`EuclideanSpace.softThreshold (1 / ρ)`, and `u (k + 1) = u k + (H x (k + 1) - q (k + 1))` performs
the scaled dual ascent update. -/
def IsCsAdmmTrajectory (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ) (H : Matrix mQ nX ℝ)
    (ρ : ℝ) (x : ℕ → EuclideanSpace ℝ nX) (q u : ℕ → EuclideanSpace ℝ mQ) : Prop :=
  ∀ k : ℕ,
    (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ (x (k + 1)).ofLp =
        Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q k - u k).ofLp) ∧
      q (k + 1) =
        EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) + u k) ∧
      u (k + 1) = u k + (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) - q (k + 1))

/-- Definitional formula for `IsCsAdmmTrajectory`. -/
theorem isCsAdmmTrajectory_def (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (H : Matrix mQ nX ℝ) (ρ : ℝ) (x : ℕ → EuclideanSpace ℝ nX) (q u : ℕ → EuclideanSpace ℝ mQ) :
    IsCsAdmmTrajectory b F H ρ x q u ↔
      ∀ k : ℕ,
        (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ (x (k + 1)).ofLp =
            Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q k - u k).ofLp) ∧
          q (k + 1) =
            EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) + u k) ∧
          u (k + 1) = u k + (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) - q (k + 1)) := Iff.rfl

@[simp, grind =]
theorem isCsAdmmTrajectory_iff {b : EuclideanSpace ℝ nD} {F : Matrix nD nX ℝ}
    {H : Matrix mQ nX ℝ} {ρ : ℝ} {x : ℕ → EuclideanSpace ℝ nX} {q u : ℕ → EuclideanSpace ℝ mQ} :
    IsCsAdmmTrajectory b F H ρ x q u ↔
      ∀ k : ℕ,
        (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ (x (k + 1)).ofLp =
            Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q k - u k).ofLp) ∧
          q (k + 1) =
            EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) + u k) ∧
          u (k + 1) = u k + (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) - q (k + 1)) := Iff.rfl

end TrajectoryDefs

section RawDualUpdate

variable {nX mQ : Type*} [Fintype nX]

/-- Literal printed dual-update expression `u + ρ • (H xNext - qNext)` from the appendix algorithm
display, recorded alongside the standard scaled update `u + (H xNext - qNext)`. -/
noncomputable def csPaperRawDualUpdate (H : Matrix mQ nX ℝ) (ρ : ℝ)
    (xNext : EuclideanSpace ℝ nX) (qNext u : EuclideanSpace ℝ mQ) : EuclideanSpace ℝ mQ :=
  u + ρ • (WithLp.toLp 2 (H *ᵥ xNext.ofLp) - qNext)

/-- Definitional formula for `csPaperRawDualUpdate`. -/
theorem csPaperRawDualUpdate_def (H : Matrix mQ nX ℝ) (ρ : ℝ)
    (xNext : EuclideanSpace ℝ nX) (qNext u : EuclideanSpace ℝ mQ) :
    csPaperRawDualUpdate H ρ xNext qNext u =
      u + ρ • (WithLp.toLp 2 (H *ᵥ xNext.ofLp) - qNext) := rfl

@[simp, grind =]
theorem csPaperRawDualUpdate_zero (H : Matrix mQ nX ℝ) (xNext : EuclideanSpace ℝ nX)
    (qNext u : EuclideanSpace ℝ mQ) :
    csPaperRawDualUpdate H 0 xNext qNext u = u := by simp [csPaperRawDualUpdate_def]

@[simp, grind =]
theorem csPaperRawDualUpdate_one (H : Matrix mQ nX ℝ) (xNext : EuclideanSpace ℝ nX)
    (qNext u : EuclideanSpace ℝ mQ) :
    csPaperRawDualUpdate H 1 xNext qNext u =
      u + (WithLp.toLp 2 (H *ᵥ xNext.ofLp) - qNext) := by simp [csPaperRawDualUpdate_def]

/-- Exact characterization of when `csPaperRawDualUpdate` agrees with the unit-step scaled ADMM
dual update: they coincide if and only if `ρ = 1` or the primal residual vanishes
(`WithLp.toLp 2 (H *ᵥ xNext.ofLp) = qNext`). -/
theorem csPaperRawDualUpdate_eq_scaled_iff (H : Matrix mQ nX ℝ) (ρ : ℝ)
    (xNext : EuclideanSpace ℝ nX) (qNext u : EuclideanSpace ℝ mQ) :
    csPaperRawDualUpdate H ρ xNext qNext u =
        u + (WithLp.toLp 2 (H *ᵥ xNext.ofLp) - qNext) ↔
      ρ = 1 ∨ WithLp.toLp 2 (H *ᵥ xNext.ofLp) = qNext := by
  rw [csPaperRawDualUpdate_def]
  set r : EuclideanSpace ℝ mQ := WithLp.toLp 2 (H *ᵥ xNext.ofLp) - qNext
  have hcancel : u + ρ • r = u + r ↔ (ρ - 1) • r = 0 :=
    ⟨fun h ↦ by rw [sub_smul, one_smul, sub_eq_zero]; exact add_left_cancel h,
      fun h ↦ by rw [sub_smul, one_smul, sub_eq_zero] at h; rw [h]⟩
  rw [hcancel, smul_eq_zero, sub_eq_zero, sub_eq_zero]

end RawDualUpdate

section TrajectorySingleH

variable {nX nD mQ : Type*} [Fintype nX] [Fintype nD] [Fintype mQ]

/-- For `0 < ρ`, every `IsCsAdmmTrajectory b F H ρ x q u` lifts under the unscaled dual multiplier
map `lam k := ρ • u k` to an exact `ADMM.IsInexactAdmmTraj` (with `zTilde = q` and zero
perturbation `e = fun _ ↦ 0`). -/
theorem IsCsAdmmTrajectory.isInexactAdmmTraj [DecidableEq nX]
    {b : EuclideanSpace ℝ nD} {F : Matrix nD nX ℝ} {H : Matrix mQ nX ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : ℕ → EuclideanSpace ℝ nX} {q u : ℕ → EuclideanSpace ℝ mQ}
    (htraj : IsCsAdmmTrajectory b F H ρ x q u) :
    ADMM.IsInexactAdmmTraj (fun y ↦ (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2)
      (fun w ↦ (weightedL1 1 w : EReal)) (Matrix.toEuclideanLin H).toContinuousLinearMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mQ)) 0 ρ x q q (fun _ ↦ 0)
      (fun k ↦ ρ • u k) := by
  intro k; obtain ⟨hx_eq, hq_eq, hu_eq⟩ := htraj k
  refine ⟨(isAdmmXMin_cs_iff_normalEq b F H hρ.le (q k) (u k) (x (k + 1))).mpr hx_eq, ?_, ?_⟩
  · rw [ADMM.isInexactZUpdate_zero_err]
    exact ⟨(isAdmmZMin_cs_iff_softThreshold H hρ (x (k + 1)) (u k) (q (k + 1))).mpr hq_eq, rfl⟩
  · dsimp only; rw [ADMM.admmDualUpdate_def, hu_eq, smul_add]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      neg_apply, ContinuousLinearMap.id_apply, sub_zero, ← sub_eq_add_neg]

/-- Global existence of a compressed sensing ADMM trajectory from any initial state `(x₀, q₀, u₀)`
whenever `(Fᵀ * F + ρ • (Hᵀ * H)).PosDef`. -/
theorem exists_isCsAdmmTrajectory (b : EuclideanSpace ℝ nD) {F : Matrix nD nX ℝ}
    {H : Matrix mQ nX ℝ} {ρ : ℝ} (hpd : (Fᵀ * F + ρ • (Hᵀ * H)).PosDef)
    (x₀ : EuclideanSpace ℝ nX) (q₀ u₀ : EuclideanSpace ℝ mQ) :
    ∃ (x : ℕ → EuclideanSpace ℝ nX) (q u : ℕ → EuclideanSpace ℝ mQ),
      x 0 = x₀ ∧ q 0 = q₀ ∧ u 0 = u₀ ∧ IsCsAdmmTrajectory b F H ρ x q u := by
  let stepX : EuclideanSpace ℝ mQ × EuclideanSpace ℝ mQ → EuclideanSpace ℝ nX := fun qu ↦
    (existsUnique_csNormalEq b hpd qu.1 qu.2).choose
  have hstepX : ∀ qu : EuclideanSpace ℝ mQ × EuclideanSpace ℝ mQ,
      (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ (stepX qu).ofLp =
        Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (qu.1 - qu.2).ofLp) :=
    fun qu ↦ (existsUnique_csNormalEq b hpd qu.1 qu.2).choose_spec.1
  let nextQU : EuclideanSpace ℝ mQ × EuclideanSpace ℝ mQ →
      EuclideanSpace ℝ mQ × EuclideanSpace ℝ mQ := fun qu ↦
    let xNext := stepX qu
    let qNext := EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ xNext.ofLp) + qu.2)
    let uNext := qu.2 + (WithLp.toLp 2 (H *ᵥ xNext.ofLp) - qNext)
    (qNext, uNext)
  let quSeq : ℕ → EuclideanSpace ℝ mQ × EuclideanSpace ℝ mQ :=
    Nat.rec (q₀, u₀) (fun _ prev ↦ nextQU prev)
  let xSeq : ℕ → EuclideanSpace ℝ nX := fun n ↦
    Nat.casesOn n x₀ (fun k ↦ stepX (quSeq k))
  refine ⟨xSeq, fun k ↦ (quSeq k).1, fun k ↦ (quSeq k).2, rfl, rfl, rfl, fun k ↦ ?_⟩
  exact ⟨hstepX (quSeq k), rfl, rfl⟩

/-- **Global $O(1/N)$ ergodic convergence of compressed sensing ADMM**: along any
`IsCsAdmmTrajectory b F H ρ x q u` with `0 < ρ` and any ADMM saddle point `(xStar, qStar, lamStar)`
of the split problem, the `1`-shifted `N`-step ergodic averages `xBar = ADMM.ergodicAvg x N` and
`qBar = ADMM.ergodicAvg q N` (`0 < N`) satisfy simultaneous $O(1/N)$ bounds on the Lagrangian
optimality gap, the primal splitting residual `‖H xBar - qBar‖₂`, and the split objective gap. -/
theorem csAdmm_ergodic_rate [DecidableEq nX] {b : EuclideanSpace ℝ nD} {F : Matrix nD nX ℝ}
    {H : Matrix mQ nX ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : ℕ → EuclideanSpace ℝ nX} {q u : ℕ → EuclideanSpace ℝ mQ}
    (htraj : IsCsAdmmTrajectory b F H ρ x q u)
    {xStar : EuclideanSpace ℝ nX} {qStar lamStar : EuclideanSpace ℝ mQ}
    (hsad : ADMM.IsAdmmSaddlePoint
      (fun y ↦ (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal))
      (fun w ↦ (weightedL1 1 w : EReal)) (Matrix.toEuclideanLin H).toContinuousLinearMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mQ)) 0 xStar qStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • u 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖q 0 - qStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖ρ • u 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖q 0 - qStar‖ ^ 2
    let xBar : EuclideanSpace ℝ nX := ADMM.ergodicAvg x N
    let qBar : EuclideanSpace ℝ mQ := ADMM.ergodicAvg q N
    let gap : ℝ :=
      (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ xBar.ofLp)‖ ^ 2 + weightedL1 1 qBar +
        ⟪lamStar, WithLp.toLp 2 (H *ᵥ xBar.ofLp) - qBar⟫_ℝ -
        ((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ xStar.ofLp)‖ ^ 2 + weightedL1 1 qStar)
    (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
      ‖WithLp.toLp 2 (H *ᵥ xBar.ofLp) - qBar‖ ≤ D₀Plus / (N : ℝ) ∧
      |(1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ xBar.ofLp)‖ ^ 2 + weightedL1 1 qBar -
          (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ xStar.ofLp)‖ ^ 2 - weightedL1 1 qStar| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by
  dsimp only
  have hrate := ADMM.exact_admm_ergodic_rate hρ (convexOn_dataMisfit_mulVec b F)
    (convex_epigraph_weightedL1_ereal zero_le_one)
    (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
    (htraj.isInexactAdmmTraj hρ) (fun _ ↦ rfl) hsad hN
  simpa only [EReal.toReal_coe, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    neg_apply, ContinuousLinearMap.id_apply, sub_zero, norm_neg, ← sub_eq_add_neg] using hrate.2

end TrajectorySingleH

section TrajectoryAndConvergence

private lemma weightedL1_sub_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) :
    weightedL1 1 u - weightedL1 1 v ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖u - v‖ := by
  have htri : weightedL1 1 u - weightedL1 1 v ≤ weightedL1 1 (u - v) := by
    rw [weightedL1_def, weightedL1_def, weightedL1_def, one_mul, one_mul, one_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [WithLp.ofLp_sub, Pi.sub_apply] using abs_sub_abs_le_abs_sub (u i) (v i)
  refine htri.trans ?_
  obtain ⟨ξ, hξ⟩ := exists_mem_subdifferential_weightedL1 zero_le_one (u - v)
  have hξ_norm : ‖ξ‖ ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    simpa only [one_mul] using norm_le_of_mem_subdifferential_weightedL1 zero_le_one hξ
  have hval : weightedL1 1 (u - v) = ⟪ξ, u - v⟫_ℝ := by
    have hmul := (mem_subdifferential_weightedL1_iff_mul zero_le_one (u - v) ξ).mp hξ
    rw [weightedL1_def, one_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := (hmul i).2
    simp only [star_trivial]
    linarith
  rw [hval]
  exact (real_inner_le_norm ξ (u - v)).trans
    (mul_le_mul_of_nonneg_right hξ_norm (norm_nonneg (u - v)))

/-- **Global $O(1/N)$ ergodic convergence for the unsplit dual-transform CS objective**:
for `H = csStackedMatrix μ₁ μ₂ H₁ H₂` with `0 ≤ μ₁`, `0 ≤ μ₂`, and `0 < ρ`, along any
`IsCsAdmmTrajectory` admitting an ADMM saddle point `(xStar, qStar, lamStar)`, `xStar` globally
minimizes `csObjective b F μ₁ μ₂ H₁ H₂` and the ergodic iterate `xBar = ADMM.ergodicAvg x N`
(`0 < N`) satisfies `0 ≤ csObjective ... xBar - csObjective ... xStar ≤ C / N`. -/
theorem csAdmm_stacked_csObjective_ergodic_rate {nX nD m₁ m₂ : Type*}
    [Fintype nX] [DecidableEq nX] [Fintype nD] [Fintype m₁] [Fintype m₂]
    {b : EuclideanSpace ℝ nD} {F : Matrix nD nX ℝ} {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {H₁ : Matrix m₁ nX ℝ} {H₂ : Matrix m₂ nX ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : ℕ → EuclideanSpace ℝ nX} {q u : ℕ → EuclideanSpace ℝ (m₁ ⊕ m₂)}
    (htraj : IsCsAdmmTrajectory b F (csStackedMatrix μ₁ μ₂ H₁ H₂) ρ x q u)
    {xStar : EuclideanSpace ℝ nX} {qStar lamStar : EuclideanSpace ℝ (m₁ ⊕ m₂)}
    (hsad : ADMM.IsAdmmSaddlePoint
      (fun y ↦ (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal))
      (fun w ↦ (weightedL1 1 w : EReal))
      (Matrix.toEuclideanLin (csStackedMatrix μ₁ μ₂ H₁ H₂)).toContinuousLinearMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (m₁ ⊕ m₂))) 0 xStar qStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • u 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖q 0 - qStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖ρ • u 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖q 0 - qStar‖ ^ 2
    let xBar : EuclideanSpace ℝ nX := ADMM.ergodicAvg x N
    IsMinOn (csObjective b F μ₁ μ₂ H₁ H₂) Set.univ xStar ∧
      0 ≤ csObjective b F μ₁ μ₂ H₁ H₂ xBar - csObjective b F μ₁ μ₂ H₁ H₂ xStar ∧
      csObjective b F μ₁ μ₂ H₁ H₂ xBar - csObjective b F μ₁ μ₂ H₁ H₂ xStar ≤
        (D₀ + (‖lamStar‖ + Real.sqrt (Fintype.card (m₁ ⊕ m₂) : ℝ)) * D₀Plus) / (N : ℝ) := by
  dsimp only
  obtain ⟨hqStar, hminStar⟩ := isMinOn_csObjective_of_isAdmmSaddlePoint b F hμ₁ hμ₂ H₁ H₂ hsad
  have hrate := csAdmm_ergodic_rate hρ htraj hsad hN
  set H := csStackedMatrix μ₁ μ₂ H₁ H₂
  set xBar : EuclideanSpace ℝ nX := ADMM.ergodicAvg x N
  set qBar : EuclideanSpace ℝ (m₁ ⊕ m₂) := ADMM.ergodicAvg q N
  set D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • u 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖q 0 - qStar‖ ^ 2
  set D₀Plus : ℝ :=
    (1 / (2 * ρ)) * (‖ρ • u 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖q 0 - qStar‖ ^ 2
  refine ⟨hminStar, sub_nonneg.mpr (hminStar (mem_univ xBar)), ?_⟩
  have hobj_bar := csObjective_eq_stacked b F hμ₁ hμ₂ H₁ H₂ xBar
  have hobj_star := csObjective_eq_stacked b F hμ₁ hμ₂ H₁ H₂ xStar
  rw [← hqStar] at hobj_star
  have hl1_lip := weightedL1_sub_le_sqrt_card_mul_norm (WithLp.toLp 2 (H *ᵥ xBar.ofLp)) qBar
  have hres_le := mul_le_mul_of_nonneg_left hrate.2.1
    (Real.sqrt_nonneg (Fintype.card (m₁ ⊕ m₂) : ℝ))
  have hsplit_le : (1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ xBar.ofLp)‖ ^ 2 + weightedL1 1 qBar -
      ((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ xStar.ofLp)‖ ^ 2 + weightedL1 1 qStar) ≤
      (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by linarith [(le_abs_self _).trans hrate.2.2]
  have hcomb : (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) +
      Real.sqrt (Fintype.card (m₁ ⊕ m₂) : ℝ) * (D₀Plus / (N : ℝ)) =
      (D₀ + (‖lamStar‖ + Real.sqrt (Fintype.card (m₁ ⊕ m₂) : ℝ)) * D₀Plus) / (N : ℝ) := by ring
  linarith

end TrajectoryAndConvergence

/-! ### 5. Hypothesis-sharpness and concrete multi-dimensional ADMM witnesses -/

section Witnesses

/-- Sharpness of nonnegativity in `weightedL1_csStackedMatrix`: when `μ₁ < 0`, the stacked $\ell_1$
norm `‖[μ₁ H₁; μ₂ H₂] x‖₁` can strictly disagree with `μ₁ * ‖H₁ x‖₁ + μ₂ * ‖H₂ x‖₁`. -/
theorem exists_weightedL1_csStackedMatrix_ne_of_neg :
    ∃ (μ₁ μ₂ : ℝ) (H₁ H₂ : Matrix (Fin 1) (Fin 1) ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      μ₁ < 0 ∧ 0 ≤ μ₂ ∧
        weightedL1 1 (WithLp.toLp 2 (csStackedMatrix μ₁ μ₂ H₁ H₂ *ᵥ x.ofLp)) ≠
          μ₁ * weightedL1 1 (WithLp.toLp 2 (H₁ *ᵥ x.ofLp)) +
            μ₂ * weightedL1 1 (WithLp.toLp 2 (H₂ *ᵥ x.ofLp)) := by
  refine ⟨-1, 0, 1, 0, WithLp.toLp 2 fun _ ↦ 1, by norm_num, le_rfl, ?_⟩
  rw [weightedL1_csStackedMatrix_abs]
  simp [weightedL1_def]
  norm_num

/-- Non-vacuity witness on `Fin 2`: a concrete two-coordinate dual-transform compressed sensing
instance (`b = (2, 0)`, `F = I₂`, `μ₁ = μ₂ = 1`, coordinate projections `H₁, H₂`, and `ρ = 1`)
whose normal-equations matrix is positive definite, whose unique primal solution `xStar = (1, 0)`
extends to an explicit ADMM saddle point `(xStar, qStar, lamStar)`, and which admits a global
`IsCsAdmmTrajectory` from `(0, 0, 0)` with $O(1/N)$ ergodic convergence. -/
theorem exists_csAdmm_fin_two_saddle_and_trajectory :
    ∃ (b : EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
      (H₁ H₂ : Matrix (Fin 1) (Fin 2) ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (qStar lamStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (q u : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      let H := csStackedMatrix 1 1 H₁ H₂
      xStar ≠ 0 ∧
        (Fᵀ * F + (1 : ℝ) • (Hᵀ * H)).PosDef ∧
        ADMM.IsAdmmSaddlePoint
          (fun y ↦ (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal))
          (fun w ↦ (weightedL1 1 w : EReal))
          (Matrix.toEuclideanLin H).toContinuousLinearMap
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
          0 xStar qStar lamStar ∧
        IsMinOn (csObjective b F 1 1 H₁ H₂) Set.univ xStar ∧
        IsCsAdmmTrajectory b F H 1 x q u := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let F : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let H₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ := csStackedMatrix 1 1 H₁ H₂
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let qStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)))
  let hH_inl : ∀ (v : Fin 2 → ℝ) (i : Fin 1), (H *ᵥ v) (Sum.inl i) = v 0 := fun v i ↦ by
    rw [csStackedMatrix_mulVec_inl, one_mul]; simp [H₁, Matrix.mulVec, dotProduct]
  let hH_inr : ∀ (v : Fin 2 → ℝ) (i : Fin 1), (H *ᵥ v) (Sum.inr i) = v 1 := fun v i ↦ by
    rw [csStackedMatrix_mulVec_inr, one_mul]; simp [H₂, Matrix.mulVec, dotProduct]
  have hH_inj : Function.Injective H.mulVec := fun v₁ v₂ hv ↦ by
    ext j; fin_cases j
    · have h0 := congr_fun hv (Sum.inl 0); rwa [hH_inl, hH_inl] at h0
    · have h1 := congr_fun hv (Sum.inr 0); rwa [hH_inr, hH_inr] at h1
  have hpd : (Fᵀ * F + (1 : ℝ) • (Hᵀ * H)).PosDef :=
    posDef_csNormalMatrix_of_mulVec_injective F zero_lt_one hH_inj
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have hc : xStar.ofLp 0 = 0 := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [xStar] at hc
  have hfeas : (Matrix.toEuclideanLin H).toContinuousLinearMap xStar +
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) qStar = 0 := by
    ext s; rcases s with i | i <;> fin_cases i
    · simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, hH_inl, xStar, qStar]
    · simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, hH_inr, xStar, qStar]
  have hsad : ADMM.IsAdmmSaddlePoint
      (fun y ↦ (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal))
      (fun w ↦ (weightedL1 1 w : EReal)) (Matrix.toEuclideanLin H).toContinuousLinearMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) 0 xStar qStar qStar := by
    refine ⟨fun lam ↦ by simp [ADMM.admmLagrangian_of_feasible _ _ hfeas], fun y w ↦ ?_⟩
    rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, neg_apply, ContinuousLinearMap.id_apply, sub_zero]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, weightedL1_def, weightedL1_def, one_mul, one_mul,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [F, Matrix.one_mulVec, b, xStar, qStar, Matrix.cons_val_zero,
      Matrix.cons_val_one, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_neg,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Sum.elim_inl, Sum.elim_inr,
      hH_inl, hH_inr, star_trivial, abs_one, abs_zero]
    nlinarith [le_abs_self (w.ofLp (Sum.inl 0)), abs_nonneg (w.ofLp (Sum.inr 0)),
      sq_nonneg (y.ofLp 0 - 1), sq_nonneg (y.ofLp 1)]
  obtain ⟨x, q, u, _, _, _, htraj⟩ := exists_isCsAdmmTrajectory b hpd 0 0 0
  exact ⟨b, F, H₁, H₂, xStar, qStar, qStar, x, q, u, hxStar_ne, hpd, hsad,
    (isMinOn_csObjective_of_isAdmmSaddlePoint b F zero_le_one zero_le_one H₁ H₂ hsad).2, htraj⟩

end Witnesses

end Papers.arxiv_2602_18593
