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

public import Papers.arxiv_2602_18593.CompressedSensingADMM
public import Papers.arxiv_2602_18593.ForwardDictionary
public import Papers.arxiv_2602_18593.HierarchicalBayesian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# The Iterative Alternating Sequential (IAS) Algorithm and Global MAP Convergence

Formalization in Lean with standard axioms of the two-stage Iterative Alternating Sequential (IAS)
block coordinate descent algorithm, closed-form variance updates, matrix-free normal equations,
global convergence to the unique Maximum A Posteriori (MAP) estimate, zero-background exactness,
small-`η` $\ell_1$ sparsity limit, and a multi-frame dynamic Haar--cumulative-sum benchmark from
Aidan Mason-Mackay et al., *Sparse Dictionary-Based Solution of Dynamic Inverse Problems*
(`arXiv:2602.18593v1`).

## Main declarations

- **Stage 1 (`z`-update and normal equations)**: `Papers.arxiv_2602_18593.iasDiagSqrt`,
  `Papers.arxiv_2602_18593.iasDiagInvSqrt`, `Papers.arxiv_2602_18593.iasStage1Obj`,
  `Papers.arxiv_2602_18593.iasGibbsEnergy_eq_iasStage1Obj_add`,
  `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_fst_iff_iasStage1Obj`,
  `Papers.arxiv_2602_18593.iasStage1Obj_eq_stacked_norm_sq`,
  `Papers.arxiv_2602_18593.iasWhitenedStage1Obj`,
  `Papers.arxiv_2602_18593.isMinOn_iasStage1Obj_iff_whitened`,
  `Papers.arxiv_2602_18593.posDef_iasNormalMatrix`,
  `Papers.arxiv_2602_18593.isMinOn_iasWhitenedStage1Obj_iff_normalEq`,
  `Papers.arxiv_2602_18593.algAdjointOp_algForwardOp_add_eq_iff_normalEq`,
  `Papers.arxiv_2602_18593.iasZetaUpdate`, `Papers.arxiv_2602_18593.iasZUpdate`,
  `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_fst_iff_eq_iasZUpdate`,
  `Papers.arxiv_2602_18593.continuous_iasZUpdate`,
  `Papers.arxiv_2602_18593.continuousOn_iasZUpdate`.
- **Stage 2 (`θ`-update and reconciled pseudocode)**:
  `Papers.arxiv_2602_18593.iasThetaCoordUpdate`, `Papers.arxiv_2602_18593.iasThetaUpdate`,
  `Papers.arxiv_2602_18593.mul_le_iasThetaCoordUpdate`,
  `Papers.arxiv_2602_18593.iasThetaCoordUpdate_pos`,
  `Papers.arxiv_2602_18593.iasTheta_stationary_iff_quad`,
  `Papers.arxiv_2602_18593.iasTheta_pos_and_quad_iff_eq_iasThetaCoordUpdate`,
  `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_snd_iff_eq_iasThetaUpdate`,
  `Papers.arxiv_2602_18593.continuous_iasThetaUpdate`,
  `Papers.arxiv_2602_18593.iasThetaUpdate_iasDiagSqrt_mulVec`,
  `Papers.arxiv_2602_18593.iasTheta_l2_norm_pos`.
- **Block descent, global MAP convergence, zero background & $\ell_1$ limit**:
  `Papers.arxiv_2602_18593.iasThetaSeq`, `Papers.arxiv_2602_18593.iasZSeq`,
  `Papers.arxiv_2602_18593.iasThetaSeq_pos`,
  `Papers.arxiv_2602_18593.iasGibbsEnergy_iasSeq_two_stage_le`,
  `Papers.arxiv_2602_18593.iasStationary_iff_eq_iasMAP`,
  `Papers.arxiv_2602_18593.tendsto_iasSeq_iasMAP`,
  `Papers.arxiv_2602_18593.iasZUpdate_eq_zero_of_conjTranspose_mulVec_eq_zero`,
  `Papers.arxiv_2602_18593.iasThetaUpdate_iasZUpdate_of_conjTranspose_mulVec_eq_zero`,
  `Papers.arxiv_2602_18593.iasMAP_fst_eq_zero_iff`,
  `Papers.arxiv_2602_18593.iasL1LimitObjective`,
  `Papers.arxiv_2602_18593.tendsto_iasProfileGibbs_l1`,
  `Papers.arxiv_2602_18593.exists_isMinOn_iasL1LimitObjective`,
  `Papers.arxiv_2602_18593.tendsto_iasGibbsEnergy_iasMAP_l1`,
  `Papers.arxiv_2602_18593.tendsto_iasL1LimitObjective_iasMAP_fst`,
  `Papers.arxiv_2602_18593.tendsto_iasMAP_fst_of_unique_l1_min`,
  `Papers.arxiv_2602_18593.exists_dynamic_haar_cumsum_ias_admm_benchmark`.

## Source correspondence

- Section 1 (MAP convergence and zero-background convergence) and Subsection 5.3 ($\eta \to 0^+$
  $\ell_1$ limit): Section 3 below.
- Section `sec:IAS`, Subsections 5.1--5.2 (`eqn:IAS1`, `eg:LSksi`, `eqn:Stage1Normal`, `eqn:IAS2`,
  `eqn:Stage2Analytic`, `alg:IAS`): Sections 1--2 below.
- Section `sec:results` and Appendix `sec:ADMM`: Section 4 below.

## Formalization notes

- **Variance factor notation $L_\theta^{\pm 1/2}$ (`eq:CondGauss`, `eqn:IAS1`, `eg:LSksi`)**:
  Section 4 calls $L_\theta$ the Cholesky factor of $\mathrm{diag}(\theta)$, whereas Stage 1 and
  Algorithms 2--3 use $L_\theta^{1/2} = \mathrm{diag}(\sqrt{\theta})$ (`iasDiagSqrt`) and
  $L_\theta^{-1/2} = \mathrm{diag}(\theta^{-1/2})$ (`iasDiagInvSqrt`), so $L_\theta =
  \mathrm{diag}(\theta)$.
- **Signs and complex modulus in Stage 2 (`eqn:IAS2`, `eqn:Stage2Analytic`)**: Section 5.2 writes
  $\eta = 3/2 - \beta$, $+\eta \ln(\theta_i)$, $(z_i)^2/(2\theta_i)$, and
  $-\frac{z_i^2}{2}\theta_i^{-1}$, differentiating to
  $\frac{1}{\vartheta} - \eta\theta_i^{-1} - \frac{z_i^2}{2\theta_i^2} = 0$.
  Matching Section 5.3 ($\eta = \beta - 3/2 > 0$) and complex modulus $\|z_i\|^2$, minimizing
  $\theta_i/\vartheta - \eta\ln(\theta_i) + \|z_i\|^2/(2\theta_i)$ gives `iasThetaCoordUpdate`.
- **Whitened Stage 2 scaling in Algorithm 1 (`alg:IAS`)**: Step 2 prints $\theta_{(k+1)} =
  \vartheta(\frac{\eta}{2} + \sqrt{\frac{\eta^2}{4} + \frac{\zeta_{(k+1)}^2}{2\vartheta}})$ and
  $\|\theta_{(k)} - \theta_{(k-1)}\|/\|\theta_{(k-1)}\| < \mathrm{tol}$. Since $z_{(k)} =
  L_{\theta_{(k)}}^{1/2}\zeta_{(k)}$ gives $\|z_{(k),i}\|^2 = \theta_{(k),i}\|\zeta_{(k),i}\|^2$,
  expressing Stage 2 in terms of $\zeta_{(k)}$ introduces $\theta_{(k),i}$ under the radical
  (`iasThetaUpdate_iasDiagSqrt_mulVec`), and `iasTheta_l2_norm_pos` guards $\|\theta\|_2 > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2602_18593

open Filter Set
open scoped ComplexOrder Kronecker Matrix Topology


/-! ### 1. IAS Stage 1: Updating `z`, Whitened Least Squares, and Normal Equations -/

/-- Diagonal square-root covariance matrix $L_\theta^{1/2} = \mathrm{diag}(\sqrt{\theta_i})$. -/
noncomputable def iasDiagSqrt {P : Type*} [DecidableEq P] (θ : P → ℝ) : Matrix P P ℂ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (θ i) : ℂ)

/-- Diagonal precision factor $L_\theta^{-1/2} = \mathrm{diag}((\sqrt{\theta_i})^{-1})$. -/
noncomputable def iasDiagInvSqrt {P : Type*} [DecidableEq P] (θ : P → ℝ) : Matrix P P ℂ :=
  Matrix.diagonal fun i ↦ ((Real.sqrt (θ i))⁻¹ : ℂ)

section DiagSqrtBasic
variable {P : Type*} [DecidableEq P]

/-- Definitional expansion of `iasDiagSqrt`. -/
theorem iasDiagSqrt_def (θ : P → ℝ) :
    iasDiagSqrt θ = Matrix.diagonal fun i ↦ (Real.sqrt (θ i) : ℂ) := rfl

/-- Definitional expansion of `iasDiagInvSqrt`. -/
theorem iasDiagInvSqrt_def (θ : P → ℝ) :
    iasDiagInvSqrt θ = Matrix.diagonal fun i ↦ ((Real.sqrt (θ i))⁻¹ : ℂ) := rfl

/-- Entrywise evaluation of `iasDiagSqrt θ`. -/
@[simp, grind =]
theorem iasDiagSqrt_apply (θ : P → ℝ) (i j : P) :
    iasDiagSqrt θ i j = if i = j then (Real.sqrt (θ i) : ℂ) else 0 := Matrix.diagonal_apply _ i j

/-- Entrywise evaluation of `iasDiagInvSqrt θ`. -/
@[simp, grind =]
theorem iasDiagInvSqrt_apply (θ : P → ℝ) (i j : P) :
    iasDiagInvSqrt θ i j = if i = j then ((Real.sqrt (θ i))⁻¹ : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

/-- `iasDiagSqrt θ` is conjugate-symmetric (`(iasDiagSqrt θ)ᴴ = iasDiagSqrt θ`). -/
@[simp, grind =]
theorem conjTranspose_iasDiagSqrt (θ : P → ℝ) : (iasDiagSqrt θ)ᴴ = iasDiagSqrt θ := by
  rw [iasDiagSqrt_def, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp

/-- `iasDiagInvSqrt θ` is conjugate-symmetric (`(iasDiagInvSqrt θ)ᴴ = iasDiagInvSqrt θ`). -/
@[simp, grind =]
theorem conjTranspose_iasDiagInvSqrt (θ : P → ℝ) : (iasDiagInvSqrt θ)ᴴ = iasDiagInvSqrt θ := by
  rw [iasDiagInvSqrt_def, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp

end DiagSqrtBasic

section DiagSqrtMul
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Coordinatewise action of `iasDiagSqrt θ *ᵥ z`. -/
@[simp, grind =]
theorem iasDiagSqrt_mulVec (θ : P → ℝ) (z : P → ℂ) (i : P) :
    (iasDiagSqrt θ *ᵥ z) i = (Real.sqrt (θ i) : ℂ) * z i := Matrix.mulVec_diagonal _ z i

/-- Coordinatewise action of `iasDiagInvSqrt θ *ᵥ z`. -/
@[simp, grind =]
theorem iasDiagInvSqrt_mulVec (θ : P → ℝ) (z : P → ℂ) (i : P) :
    (iasDiagInvSqrt θ *ᵥ z) i = ((Real.sqrt (θ i))⁻¹ : ℂ) * z i := Matrix.mulVec_diagonal _ z i

/-- Right-inverse identity `iasDiagSqrt θ * iasDiagInvSqrt θ = 1` for `∀ i, 0 < θ i`. -/
@[simp, grind =]
theorem iasDiagSqrt_mul_iasDiagInvSqrt {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    iasDiagSqrt θ * iasDiagInvSqrt θ = 1 := by
  rw [iasDiagSqrt_def, iasDiagInvSqrt_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := P) (α := ℂ) using 2
  ext i; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hθ i)).ne')

/-- Left-inverse identity `iasDiagInvSqrt θ * iasDiagSqrt θ = 1` for `∀ i, 0 < θ i`. -/
@[simp, grind =]
theorem iasDiagInvSqrt_mul_iasDiagSqrt {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    iasDiagInvSqrt θ * iasDiagSqrt θ = 1 := by
  rw [iasDiagInvSqrt_def, iasDiagSqrt_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := P) (α := ℂ) using 2
  ext i; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hθ i)).ne')

end DiagSqrtMul

section Stage1Objectives
variable {M P : Type*} [Fintype M] [Fintype P] [DecidableEq P]

private lemma stacked_sum_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (u b : α → ℂ) (v : β → ℂ) :
    (1 / 2) * ‖WithLp.toLp 2 (Sum.elim u v - Sum.elim b 0)‖ ^ 2 =
      (1 / 2) * ‖WithLp.toLp 2 (b - u)‖ ^ 2 + (1 / 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fintype.sum_sum_type, mul_add]
  congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ ?_
  · change ‖u idx - b idx‖ ^ 2 = ‖b idx - u idx‖ ^ 2; rw [norm_sub_rev]
  · change ‖v idx - 0‖ ^ 2 = ‖v idx‖ ^ 2; rw [sub_zero]

/-- Stage 1 Tikhonov least-squares objective `(1/2) ‖b - A z‖₂² + (1/2) ‖L_θ^{-1/2} z‖₂²`. -/
noncomputable def iasStage1Obj (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) (z : P → ℂ) : ℝ :=
  (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 + (1 / 2) * ‖WithLp.toLp 2 (iasDiagInvSqrt θ *ᵥ z)‖ ^ 2

/-- Definitional expansion of `iasStage1Obj`. -/
theorem iasStage1Obj_def (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) (z : P → ℂ) :
    iasStage1Obj b A θ z = (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 +
      (1 / 2) * ‖WithLp.toLp 2 (iasDiagInvSqrt θ *ᵥ z)‖ ^ 2 := rfl

/-- Decomposition of `iasGibbsEnergy` into `iasStage1Obj` plus `z`-independent hyperprior terms. -/
theorem iasGibbsEnergy_eq_iasStage1Obj_add (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ)
    (z : P → ℂ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    iasGibbsEnergy b A ϑ η z θ =
      iasStage1Obj b A θ z + ∑ i : P, (θ i / ϑ - η * Real.log (θ i)) := by
  rw [iasGibbsEnergy_eq_norm_diagonal b A ϑ η z hθ, iasStage1Obj_def,
    iasDiagInvSqrt_def]

/-- Equivalence between `z`-minimization of `iasGibbsEnergy` and `iasStage1Obj` (`0 < θ i`). -/
theorem isMinOn_iasGibbsEnergy_fst_iff_iasStage1Obj (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ)
    {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (zStar : P → ℂ) :
    IsMinOn (fun z ↦ iasGibbsEnergy b A ϑ η z θ) Set.univ zStar ↔
      IsMinOn (iasStage1Obj b A θ) Set.univ zStar := by
  simp only [isMinOn_univ_iff, iasGibbsEnergy_eq_iasStage1Obj_add b A ϑ η _ hθ,
    add_le_add_iff_right]

/-- Stacked block-vector least-squares identity for `iasStage1Obj` on `EuclideanSpace ℂ (M ⊕ P)`. -/
theorem iasStage1Obj_eq_stacked_norm_sq (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) (z : P → ℂ) :
    iasStage1Obj b A θ z =
      (1 / 2) * ‖WithLp.toLp 2 (Sum.elim (A *ᵥ z) (iasDiagInvSqrt θ *ᵥ z) - Sum.elim b 0)‖ ^ 2 :=
  (stacked_sum_norm_sq (A *ᵥ z) b (iasDiagInvSqrt θ *ᵥ z)).symm

/-- Whitened Stage 1 least-squares objective `(1/2) ‖[A_θ ζ; ζ] - [b; 0]‖₂²`. -/
noncomputable def iasWhitenedStage1Obj (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) (ζ : P → ℂ) : ℝ :=
  (1 / 2) * ‖WithLp.toLp 2 (Sum.elim ((A * iasDiagSqrt θ) *ᵥ ζ) ζ - Sum.elim b 0)‖ ^ 2

/-- Definitional expansion of `iasWhitenedStage1Obj`. -/
theorem iasWhitenedStage1Obj_def (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) (ζ : P → ℂ) :
    iasWhitenedStage1Obj b A θ ζ =
      (1 / 2) * ‖WithLp.toLp 2 (Sum.elim ((A * iasDiagSqrt θ) *ᵥ ζ) ζ - Sum.elim b 0)‖ ^ 2 := rfl

private lemma iasWhitenedStage1Obj_eq_add (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) (ζ : P → ℂ) :
    iasWhitenedStage1Obj b A θ ζ = (1 / 2) * ‖WithLp.toLp 2 (b - (A * iasDiagSqrt θ) *ᵥ ζ)‖ ^ 2 +
      (1 / 2) * ‖WithLp.toLp 2 ζ‖ ^ 2 := stacked_sum_norm_sq ((A * iasDiagSqrt θ) *ᵥ ζ) b ζ

private lemma iasStage1Obj_iasDiagSqrt_mulVec (b : M → ℂ) (A : Matrix M P ℂ) {θ : P → ℝ}
    (hθ : ∀ i, 0 < θ i) (ζ : P → ℂ) :
    iasStage1Obj b A θ (iasDiagSqrt θ *ᵥ ζ) = iasWhitenedStage1Obj b A θ ζ := by
  rw [iasStage1Obj_eq_stacked_norm_sq, iasWhitenedStage1Obj_def, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, iasDiagInvSqrt_mul_iasDiagSqrt hθ, Matrix.one_mulVec]

private lemma iasWhitenedStage1Obj_iasDiagInvSqrt_mulVec (b : M → ℂ) (A : Matrix M P ℂ)
    {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℂ) :
    iasWhitenedStage1Obj b A θ (iasDiagInvSqrt θ *ᵥ z) = iasStage1Obj b A θ z := by
  have hz : z = iasDiagSqrt θ *ᵥ (iasDiagInvSqrt θ *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, iasDiagSqrt_mul_iasDiagInvSqrt hθ, Matrix.one_mulVec]
  conv_rhs => rw [hz]
  exact (iasStage1Obj_iasDiagSqrt_mulVec b A hθ _).symm

/-- Whitened change-of-variables equivalence for Stage 1 when `∀ i, 0 < θ i`. -/
theorem isMinOn_iasStage1Obj_iff_whitened (b : M → ℂ) (A : Matrix M P ℂ) {θ : P → ℝ}
    (hθ : ∀ i, 0 < θ i) (zStar : P → ℂ) :
    IsMinOn (iasStage1Obj b A θ) Set.univ zStar ↔
      ∃ ζStar, IsMinOn (iasWhitenedStage1Obj b A θ) Set.univ ζStar ∧
        zStar = iasDiagSqrt θ *ᵥ ζStar := by
  simp only [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ⟨iasDiagInvSqrt θ *ᵥ zStar, fun ζ ↦ ?_, ?_⟩, fun ⟨ζStar, hmin, hz⟩ ↦ ?_⟩
  · rw [iasWhitenedStage1Obj_iasDiagInvSqrt_mulVec b A hθ, ← iasStage1Obj_iasDiagSqrt_mulVec b A hθ]
    exact hmin (iasDiagSqrt θ *ᵥ ζ)
  · rw [Matrix.mulVec_mulVec, iasDiagSqrt_mul_iasDiagInvSqrt hθ, Matrix.one_mulVec]
  · subst hz; intro z
    rw [iasStage1Obj_iasDiagSqrt_mulVec b A hθ, ← iasWhitenedStage1Obj_iasDiagInvSqrt_mulVec b A hθ]
    exact hmin (iasDiagInvSqrt θ *ᵥ z)

end Stage1Objectives

section Stage1NormalEquations
open scoped InnerProductSpace

private lemma complex_star_dotProduct_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    star u ⬝ᵥ u = ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ)
  rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma inner_toLp_mulVec_complex {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (B : Matrix m n ℂ) (d : n → ℂ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 (B *ᵥ d)⟫_ℂ = ⟪WithLp.toLp 2 (Bᴴ *ᵥ u), WithLp.toLp 2 d⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, dotProduct_comm (B *ᵥ d), Matrix.dotProduct_mulVec,
    dotProduct_comm]

private lemma continuous_iasDiagSqrt {P : Type*} [DecidableEq P] :
    Continuous (iasDiagSqrt : (P → ℝ) → Matrix P P ℂ) :=
  Continuous.matrix_diagonal <| continuous_pi fun i ↦
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply i))

section NormalEqFixedDims
variable {M P : Type*} [Fintype M] [Fintype P] [DecidableEq P]

/-- Unconditional Hermitian positive definiteness of the Stage 1 normal matrix `A_θᴴ A_θ + 1`. -/
theorem posDef_iasNormalMatrix (A : Matrix M P ℂ) (θ : P → ℝ) :
    ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1).PosDef := by
  set B : Matrix M P ℂ := A * iasDiagSqrt θ
  have hHerm : (Bᴴ * B + 1).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    complex_star_dotProduct_self, complex_star_dotProduct_self, ← Complex.ofReal_add]
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (congr_arg WithLp.ofLp h0))
  exact_mod_cast add_pos_of_nonneg_of_pos (sq_nonneg _) hv_pos

private lemma iasWhitenedStage1Obj_sub (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ)
    (ζStar ζ : P → ℂ) :
    iasWhitenedStage1Obj b A θ ζ - iasWhitenedStage1Obj b A θ ζStar =
      RCLike.re ⟪WithLp.toLp 2 (((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1) *ᵥ ζStar -
          (A * iasDiagSqrt θ)ᴴ *ᵥ b), WithLp.toLp 2 (ζ - ζStar)⟫_ℂ +
        (1 / 2) * ‖WithLp.toLp 2 ((A * iasDiagSqrt θ) *ᵥ (ζ - ζStar))‖ ^ 2 +
        (1 / 2) * ‖WithLp.toLp 2 (ζ - ζStar)‖ ^ 2 := by
  set B : Matrix M P ℂ := A * iasDiagSqrt θ; set d : P → ℂ := ζ - ζStar
  have hζ : ζ = ζStar + d := (add_sub_cancel ζStar ζ).symm
  have hmis : WithLp.toLp 2 (b - B *ᵥ ζ) =
      WithLp.toLp 2 (b - B *ᵥ ζStar) - WithLp.toLp 2 (B *ᵥ d) := by
    ext m; simp [hζ, Matrix.mulVec_add]; ring
  have hreg : WithLp.toLp 2 ζ = WithLp.toLp 2 ζStar + WithLp.toLp 2 d := by ext i; simp [hζ]
  have hinner_B : ⟪WithLp.toLp 2 (b - B *ᵥ ζStar), WithLp.toLp 2 (B *ᵥ d)⟫_ℂ =
      ⟪WithLp.toLp 2 (Bᴴ *ᵥ b - (Bᴴ * B) *ᵥ ζStar), WithLp.toLp 2 d⟫_ℂ := by
    rw [inner_toLp_mulVec_complex]; congr 1; ext i; simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hgrad : WithLp.toLp 2 (((Bᴴ * B + 1) *ᵥ ζStar - Bᴴ *ᵥ b)) =
      -WithLp.toLp 2 (Bᴴ *ᵥ b - (Bᴴ * B) *ᵥ ζStar) + WithLp.toLp 2 ζStar := by
    ext i; simp [Matrix.add_mulVec, Matrix.one_mulVec]; ring
  rw [iasWhitenedStage1Obj_eq_add, iasWhitenedStage1Obj_eq_add, hmis, hreg, @norm_sub_sq ℂ,
    @norm_add_sq ℂ, hinner_B, hgrad, inner_add_left, inner_neg_left, map_add, map_neg]; ring

/-- Normal-equations optimality characterization for the whitened Stage 1 least-squares problem. -/
theorem isMinOn_iasWhitenedStage1Obj_iff_normalEq (b : M → ℂ) (A : Matrix M P ℂ)
    (θ : P → ℝ) (ζStar : P → ℂ) :
    IsMinOn (iasWhitenedStage1Obj b A θ) Set.univ ζStar ↔
      ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1) *ᵥ ζStar = (A * iasDiagSqrt θ)ᴴ *ᵥ b := by
  set B : Matrix M P ℂ := A * iasDiagSqrt θ; set g : P → ℂ := (Bᴴ * B + 1) *ᵥ ζStar - Bᴴ *ᵥ b
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    suffices hg0 : WithLp.toLp 2 g = 0 from sub_eq_zero.mp (congr_arg WithLp.ofLp hg0)
    by_contra hg_ne
    have hg_pos : 0 < ‖WithLp.toLp 2 g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    set cQuad : ℝ := ‖WithLp.toLp 2 (B *ᵥ g)‖ ^ 2 + ‖WithLp.toLp 2 g‖ ^ 2
    have hc_pos : 0 < cQuad + 1 := by dsimp only [cQuad]; positivity
    set t : ℝ := ‖WithLp.toLp 2 g‖ ^ 2 / (cQuad + 1)
    have ht_pos : 0 < t := div_pos hg_pos hc_pos
    have hstep := hmin (ζStar - (t : ℂ) • g)
    have hexp := iasWhitenedStage1Obj_sub b A θ ζStar (ζStar - (t : ℂ) • g)
    have hsub : ζStar - (t : ℂ) • g - ζStar = -((t : ℂ) • g) := sub_sub_cancel_left _ _
    have hdiff : WithLp.toLp 2 (-((t : ℂ) • g)) = -((t : ℂ) • WithLp.toLp 2 g) := by ext i; simp
    have hB_smul : WithLp.toLp 2 (B *ᵥ (-((t : ℂ) • g))) =
        -((t : ℂ) • WithLp.toLp 2 (B *ᵥ g)) := by
      ext m; rw [Matrix.mulVec_neg, Matrix.mulVec_smul]; simp
    have hinner_val : RCLike.re ⟪WithLp.toLp 2 g, -((t : ℂ) • WithLp.toLp 2 g)⟫_ℂ =
        -(t * ‖WithLp.toLp 2 g‖ ^ 2) := by
      rw [inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_neg]
      simp [RCLike.re_to_complex, ← Complex.ofReal_pow]
    rw [hsub, hdiff, hB_smul, hinner_val, norm_neg, norm_neg, norm_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow, mul_pow] at hexp
    have htc : t * (cQuad + 1) = ‖WithLp.toLp 2 g‖ ^ 2 := div_mul_cancel₀ _ hc_pos.ne'
    have hc0 : 0 ≤ cQuad := by dsimp only [cQuad]; positivity
    have hnonneg : 0 ≤ -(t * ‖WithLp.toLp 2 g‖ ^ 2) + (1 / 2) * t ^ 2 * cQuad := by
      dsimp only [cQuad, B, g] at hexp ⊢; linarith
    nlinarith
  · intro heq ζ
    have hexp := iasWhitenedStage1Obj_sub b A θ ζStar ζ
    have hg0 : WithLp.toLp 2 g = 0 := by ext i; simp [g, heq]
    dsimp only [B, g] at hg0; rw [hg0, inner_zero_left, map_zero, zero_add] at hexp
    have hquad_nn : 0 ≤ (1 / 2) * ‖WithLp.toLp 2 (B *ᵥ (ζ - ζStar))‖ ^ 2 +
        (1 / 2) * ‖WithLp.toLp 2 (ζ - ζStar)‖ ^ 2 := by positivity
    dsimp only [B] at hquad_nn; linarith

/-- Closed-form whitened Stage 1 solution `(A_θᴴ A_θ + 1)⁻¹ A_θᴴ b`. -/
noncomputable def iasZetaUpdate (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) : P → ℂ :=
  ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1)⁻¹ *ᵥ ((A * iasDiagSqrt θ)ᴴ *ᵥ b)

/-- Definitional expansion of `iasZetaUpdate`. -/
theorem iasZetaUpdate_def (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) :
    iasZetaUpdate b A θ =
      ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1)⁻¹ *ᵥ ((A * iasDiagSqrt θ)ᴴ *ᵥ b) := rfl

/-- Closed-form Stage 1 dictionary-coefficient update `z*(θ) = L_θ^{1/2} ζ*(θ)`. -/
noncomputable def iasZUpdate (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) : P → ℂ :=
  iasDiagSqrt θ *ᵥ iasZetaUpdate b A θ

/-- Definitional expansion of `iasZUpdate`. -/
theorem iasZUpdate_def (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) :
    iasZUpdate b A θ = iasDiagSqrt θ *ᵥ iasZetaUpdate b A θ := rfl

private lemma iasNormalMatrix_mulVec_iasZetaUpdate (b : M → ℂ) (A : Matrix M P ℂ) (θ : P → ℝ) :
    ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1) *ᵥ iasZetaUpdate b A θ =
      (A * iasDiagSqrt θ)ᴴ *ᵥ b := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_iasNormalMatrix A θ).isUnit
  rw [iasZetaUpdate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

private lemma isMinOn_iasWhitenedStage1Obj_iff_eq_iasZetaUpdate (b : M → ℂ) (A : Matrix M P ℂ)
    (θ : P → ℝ) (ζStar : P → ℂ) :
    IsMinOn (iasWhitenedStage1Obj b A θ) Set.univ ζStar ↔ ζStar = iasZetaUpdate b A θ := by
  rw [isMinOn_iasWhitenedStage1Obj_iff_normalEq]
  have hsol := iasNormalMatrix_mulVec_iasZetaUpdate b A θ
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hsol⟩
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_iasNormalMatrix A θ).isUnit
  calc ζStar = (((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1)⁻¹ *
      ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1)) *ᵥ ζStar := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    _ = iasZetaUpdate b A θ := by rw [← Matrix.mulVec_mulVec, h, iasZetaUpdate_def]

/-- Unique global optimality of `iasZUpdate` for the `z`-block of `iasGibbsEnergy` (`0 < θ i`). -/
theorem isMinOn_iasGibbsEnergy_fst_iff_eq_iasZUpdate (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ)
    {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (zStar : P → ℂ) :
    IsMinOn (fun z ↦ iasGibbsEnergy b A ϑ η z θ) Set.univ zStar ↔
      zStar = iasZUpdate b A θ := by
  rw [isMinOn_iasGibbsEnergy_fst_iff_iasStage1Obj b A ϑ η hθ,
    isMinOn_iasStage1Obj_iff_whitened b A hθ]
  simp_rw [isMinOn_iasWhitenedStage1Obj_iff_eq_iasZetaUpdate, exists_eq_left, iasZUpdate_def]

private lemma iasStage1Obj_sub_iasZUpdate (b : M → ℂ) (A : Matrix M P ℂ) {θ : P → ℝ}
    (hθ : ∀ i, 0 < θ i) (z : P → ℂ) :
    iasStage1Obj b A θ z - iasStage1Obj b A θ (iasZUpdate b A θ) =
      (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ (z - iasZUpdate b A θ))‖ ^ 2 +
        (1 / 2) * ‖WithLp.toLp 2 (iasDiagInvSqrt θ *ᵥ (z - iasZUpdate b A θ))‖ ^ 2 := by
  set ζ : P → ℂ := iasDiagInvSqrt θ *ᵥ z; set ζStar : P → ℂ := iasZetaUpdate b A θ
  have hz : z = iasDiagSqrt θ *ᵥ ζ := by
    rw [Matrix.mulVec_mulVec, iasDiagSqrt_mul_iasDiagInvSqrt hθ, Matrix.one_mulVec]
  have hdiff_ζ : ζ - ζStar = iasDiagInvSqrt θ *ᵥ (z - iasZUpdate b A θ) := by
    rw [Matrix.mulVec_sub, iasZUpdate_def, Matrix.mulVec_mulVec,
      iasDiagInvSqrt_mul_iasDiagSqrt hθ, Matrix.one_mulVec]
  have hA_diff : (A * iasDiagSqrt θ) *ᵥ (ζ - ζStar) = A *ᵥ (z - iasZUpdate b A θ) := by
    rw [hdiff_ζ, Matrix.mulVec_mulVec, Matrix.mul_assoc, iasDiagSqrt_mul_iasDiagInvSqrt hθ,
      Matrix.mul_one]
  have hgrad0 : ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1) *ᵥ ζStar -
      (A * iasDiagSqrt θ)ᴴ *ᵥ b = 0 := sub_eq_zero.mpr (iasNormalMatrix_mulVec_iasZetaUpdate b A θ)
  rw [hz, iasZUpdate_def, iasStage1Obj_iasDiagSqrt_mulVec b A hθ,
    iasStage1Obj_iasDiagSqrt_mulVec b A hθ, ← iasZUpdate_def, ← hz,
    iasWhitenedStage1Obj_sub b A θ ζStar ζ, hgrad0, WithLp.toLp_zero, inner_zero_left,
    map_zero, zero_add, hA_diff, hdiff_ζ]

/-- Global continuity of `θ ↦ iasZUpdate b A θ` on `P → ℝ`. -/
theorem continuous_iasZUpdate (b : M → ℂ) (A : Matrix M P ℂ) : Continuous (iasZUpdate b A) := by
  have hB : Continuous (fun θ : P → ℝ ↦ A * iasDiagSqrt θ) :=
    continuous_const.matrix_mul continuous_iasDiagSqrt
  have hN : Continuous (fun θ : P → ℝ ↦
      (A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + (1 : Matrix P P ℂ)) :=
    (hB.matrix_conjTranspose.matrix_mul hB).add continuous_const
  have hdet_ne : ∀ θ : P → ℝ,
      ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1).det ≠ 0 := fun θ ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_iasNormalMatrix A θ).isUnit).ne_zero
  have hInv : Continuous (fun θ : P → ℝ ↦ ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1)⁻¹) := by
    have hrew : (fun θ : P → ℝ ↦ ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1)⁻¹) =
        fun θ ↦ (((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1).det)⁻¹ •
          ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1).adjugate := by
      ext θ i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hrew]; exact (hN.matrix_det.inv₀ hdet_ne).smul hN.matrix_adjugate
  exact continuous_iasDiagSqrt.matrix_mulVec
    (hInv.matrix_mulVec (hB.matrix_conjTranspose.matrix_mulVec continuous_const))

/-- Continuity of `iasZUpdate b A` on the open positive variance orthant `{θ | ∀ i, 0 < θ i}`. -/
theorem continuousOn_iasZUpdate (b : M → ℂ) (A : Matrix M P ℂ) :
    ContinuousOn (iasZUpdate b A) {θ : P → ℝ | ∀ i, 0 < θ i} :=
  (continuous_iasZUpdate b A).continuousOn

end NormalEqFixedDims

/-- Matrix-free bridge for the Stage 1 normal equations via `algForwardOp` and `algAdjointOp`. -/
theorem algAdjointOp_algForwardOp_add_eq_iff_normalEq {nT nD nP nS nE : Type*}
    [Fintype nT] [DecidableEq nT] [Fintype nD] [Fintype nP]
    [Fintype nE] [DecidableEq nE] [Fintype nS] [DecidableEq nS]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ)
    (θ : nE × nS → ℝ) (b : nT × nD → ℂ) (ζStar : nE × nS → ℂ) :
    let A := dynamicForwardMatrix F * spatiotemporalDict S E
    algAdjointOp F S E θ
        (algForwardOp F S E θ ζStar) + ζStar =
      algAdjointOp F S E θ b ↔
      ((A * iasDiagSqrt θ)ᴴ * (A * iasDiagSqrt θ) + 1) *ᵥ ζStar = (A * iasDiagSqrt θ)ᴴ *ᵥ b := by
  dsimp only
  rw [algForwardOp_eq_mulVec,
    algAdjointOp_eq_conjTranspose_mulVec,
    algAdjointOp_eq_conjTranspose_mulVec,
    iasWeightedForwardMatrix_def, ← iasDiagSqrt_def,
    Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]

end Stage1NormalEquations

/-! ### 2. IAS Stage 2: Closed-Form Variance Update `θ` and Reconciled Algorithm 1 -/

/-- Closed-form scalar Stage 2 variance update `(ϑ / 2) * (η + √(η² + 2 rSq / ϑ))`. -/
noncomputable def iasThetaCoordUpdate (ϑ η rSq : ℝ) : ℝ :=
  (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * rSq / ϑ))

/-- Definitional expansion of `iasThetaCoordUpdate`. -/
theorem iasThetaCoordUpdate_def (ϑ η rSq : ℝ) :
    iasThetaCoordUpdate ϑ η rSq = (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * rSq / ϑ)) := rfl

/-- Componentwise Stage 2 variance update `i ↦ iasThetaCoordUpdate ϑ η (‖z i‖ ^ 2)`. -/
noncomputable def iasThetaUpdate {P : Type*} (ϑ η : ℝ) (z : P → ℂ) : P → ℝ :=
  fun i ↦ iasThetaCoordUpdate ϑ η (‖z i‖ ^ 2)

/-- Definitional expansion of `iasThetaUpdate`. -/
theorem iasThetaUpdate_def {P : Type*} (ϑ η : ℝ) (z : P → ℂ) :
    iasThetaUpdate ϑ η z = fun i ↦ iasThetaCoordUpdate ϑ η (‖z i‖ ^ 2) := rfl

/-- Coordinate evaluation of `iasThetaUpdate`. -/
@[simp, grind =]
theorem iasThetaUpdate_apply {P : Type*} (ϑ η : ℝ) (z : P → ℂ) (i : P) :
    iasThetaUpdate ϑ η z i = iasThetaCoordUpdate ϑ η (‖z i‖ ^ 2) := rfl

section Stage2Scalar

private lemma iasThetaCoordUpdate_zero_right (ϑ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    iasThetaCoordUpdate ϑ η 0 = ϑ * η := by
  rw [iasThetaCoordUpdate_def, mul_zero, zero_div, add_zero, Real.sqrt_sq hη]; ring

/-- Baseline variance floor `ϑ * η ≤ iasThetaCoordUpdate ϑ η rSq` (`0 < ϑ`, `0 < η`, `0 ≤ rSq`). -/
theorem mul_le_iasThetaCoordUpdate {ϑ η rSq : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (hr : 0 ≤ rSq) :
    ϑ * η ≤ iasThetaCoordUpdate ϑ η rSq := by
  rw [iasThetaCoordUpdate_def]
  have hsqrt : η ≤ Real.sqrt (η ^ 2 + 2 * rSq / ϑ) :=
    (Real.sqrt_sq hη.le).symm.trans_le <| Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg two_pos.le hr) hϑ.le))
  nlinarith

/-- Strict positivity of `iasThetaCoordUpdate ϑ η rSq` for `0 < ϑ`, `0 < η`, and `0 ≤ rSq`. -/
theorem iasThetaCoordUpdate_pos {ϑ η rSq : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (hr : 0 ≤ rSq) :
    0 < iasThetaCoordUpdate ϑ η rSq :=
  lt_of_lt_of_le (mul_pos hϑ hη) (mul_le_iasThetaCoordUpdate hϑ hη hr)

private lemma stationary_quotient_eq {ϑ θ₀ : ℝ} (hϑ : 0 < ϑ) (hθ₀ : 0 < θ₀) (η rSq : ℝ) :
    1 / ϑ - η / θ₀ - rSq / (2 * θ₀ ^ 2) =
      (θ₀ ^ 2 - ϑ * η * θ₀ - ϑ * rSq / 2) / (ϑ * θ₀ ^ 2) := by field_simp [hϑ.ne', hθ₀.ne']

private lemma quad_factor_iasThetaCoordUpdate {ϑ η rSq : ℝ} (hϑ : 0 < ϑ) (hr : 0 ≤ rSq) (θ₀ : ℝ) :
    θ₀ ^ 2 - ϑ * η * θ₀ - ϑ * rSq / 2 = (θ₀ - iasThetaCoordUpdate ϑ η rSq) *
      (θ₀ - (ϑ / 2) * (η - Real.sqrt (η ^ 2 + 2 * rSq / ϑ))) := by
  set s : ℝ := Real.sqrt (η ^ 2 + 2 * rSq / ϑ)
  have hs_sq : s ^ 2 = η ^ 2 + 2 * rSq / ϑ :=
    Real.sq_sqrt (add_nonneg (sq_nonneg η) (div_nonneg (mul_nonneg two_pos.le hr) hϑ.le))
  rw [iasThetaCoordUpdate_def]
  have hprod : (θ₀ - (ϑ / 2) * (η + s)) * (θ₀ - (ϑ / 2) * (η - s)) =
      θ₀ ^ 2 - ϑ * η * θ₀ - (ϑ ^ 2 / 4) * (s ^ 2 - η ^ 2) := by ring
  rw [hprod, hs_sq]; field_simp [hϑ.ne']; ring

private lemma conjugate_root_nonpos {ϑ rSq : ℝ} (hϑ : 0 < ϑ) (η : ℝ) (hr : 0 ≤ rSq) :
    (ϑ / 2) * (η - Real.sqrt (η ^ 2 + 2 * rSq / ϑ)) ≤ 0 := by
  have hle : η ≤ Real.sqrt (η ^ 2 + 2 * rSq / ϑ) :=
    (le_abs_self η).trans <| (Real.sqrt_sq_eq_abs η).symm.trans_le <|
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg (mul_nonneg two_pos.le hr) hϑ.le))
  nlinarith

/-- Equivalence between the Stage 2 first-order stationary equation and quadratic equation. -/
theorem iasTheta_stationary_iff_quad {ϑ θ₀ : ℝ} (hϑ : 0 < ϑ) (hθ₀ : 0 < θ₀) (η rSq : ℝ) :
    1 / ϑ - η / θ₀ - rSq / (2 * θ₀ ^ 2) = 0 ↔ θ₀ ^ 2 - ϑ * η * θ₀ - ϑ * rSq / 2 = 0 := by
  rw [stationary_quotient_eq hϑ hθ₀, div_eq_zero_iff]
  have hden : ϑ * θ₀ ^ 2 ≠ 0 := (mul_pos hϑ (sq_pos_of_pos hθ₀)).ne'
  tauto

/-- Unique positive root characterization of `iasThetaCoordUpdate ϑ η rSq`. -/
theorem iasTheta_pos_and_quad_iff_eq_iasThetaCoordUpdate {ϑ η rSq : ℝ}
    (hϑ : 0 < ϑ) (hη : 0 < η) (hr : 0 ≤ rSq) (θ₀ : ℝ) :
    0 < θ₀ ∧ θ₀ ^ 2 - ϑ * η * θ₀ - ϑ * rSq / 2 = 0 ↔ θ₀ = iasThetaCoordUpdate ϑ η rSq := by
  rw [quad_factor_iasThetaCoordUpdate hϑ hr]
  have hneg := conjugate_root_nonpos hϑ η hr
  refine ⟨fun ⟨hθ₀, hmul⟩ ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp hmul with h1 | h2
    · exact sub_eq_zero.mp h1
    · linarith
  · rintro rfl; exact ⟨iasThetaCoordUpdate_pos hϑ hη hr, by simp⟩

private lemma hasDerivAt_stage2Coord (ϑ η rSq : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ x / ϑ - η * Real.log x + rSq / (2 * x))
      (1 / ϑ - η / t - rSq / (2 * t ^ 2)) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ x / ϑ - η * Real.log x + (rSq / 2) * x⁻¹)
      (1 / ϑ - η / t - rSq / (2 * t ^ 2)) t :=
    ((((hasDerivAt_id t).div_const ϑ).fun_sub ((Real.hasDerivAt_log ht.ne').const_mul η)).fun_add
      ((hasDerivAt_inv ht.ne').const_mul (rSq / 2))).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma stage2Coord_strict_min {ϑ η rSq t : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (hr : 0 ≤ rSq)
    (ht : 0 < t) (hne : t ≠ iasThetaCoordUpdate ϑ η rSq) :
    iasThetaCoordUpdate ϑ η rSq / ϑ - η * Real.log (iasThetaCoordUpdate ϑ η rSq) +
        rSq / (2 * iasThetaCoordUpdate ϑ η rSq) < t / ϑ - η * Real.log t + rSq / (2 * t) := by
  set θStar : ℝ := iasThetaCoordUpdate ϑ η rSq
  set g : ℝ → ℝ := fun x ↦ x / ϑ - η * Real.log x + rSq / (2 * x)
  have hθStar_pos : 0 < θStar := iasThetaCoordUpdate_pos hϑ hη hr
  have hcont : ContinuousOn g (Set.Ioi 0) :=
    fun _ hx ↦ (hasDerivAt_stage2Coord ϑ η rSq hx).continuousAt.continuousWithinAt
  have hneg := conjugate_root_nonpos hϑ η hr
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine strictAntiOn_of_deriv_neg (convex_Ioc 0 θStar) (hcont.mono Set.Ioc_subset_Ioi_self)
      (fun x hx ↦ ?_) ⟨ht, hlt.le⟩ ⟨hθStar_pos, le_rfl⟩ hlt
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_stage2Coord ϑ η rSq hx.1).deriv, stationary_quotient_eq hϑ hx.1,
      quad_factor_iasThetaCoordUpdate hϑ hr]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (by linarith [hx.1]))
      (mul_pos hϑ (sq_pos_of_pos hx.1))
  · refine strictMonoOn_of_deriv_pos (convex_Ici θStar)
      (hcont.mono fun x (hx : θStar ≤ x) ↦ lt_of_lt_of_le hθStar_pos hx) (fun x hx ↦ ?_)
      (le_rfl : θStar ∈ Set.Ici θStar) hgt.le hgt
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans hθStar_pos hx
    rw [(hasDerivAt_stage2Coord ϑ η rSq hx_pos).deriv, stationary_quotient_eq hϑ hx_pos,
      quad_factor_iasThetaCoordUpdate hϑ hr]
    exact div_pos (mul_pos (sub_pos.mpr hx) (by linarith)) (mul_pos hϑ (sq_pos_of_pos hx_pos))

private lemma stage2Coord_min_le {ϑ η rSq t : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (hr : 0 ≤ rSq)
    (ht : 0 < t) :
    iasThetaCoordUpdate ϑ η rSq / ϑ - η * Real.log (iasThetaCoordUpdate ϑ η rSq) +
        rSq / (2 * iasThetaCoordUpdate ϑ η rSq) ≤ t / ϑ - η * Real.log t + rSq / (2 * t) :=
  if hne : t = iasThetaCoordUpdate ϑ η rSq then hne ▸ le_rfl
  else (stage2Coord_strict_min hϑ hη hr ht hne).le

end Stage2Scalar

section Stage2Vector

/-- Unique global optimality of `iasThetaUpdate ϑ η z` for Stage 2 of the IAS algorithm. -/
theorem isMinOn_iasGibbsEnergy_snd_iff_eq_iasThetaUpdate {M P : Type*} [Fintype M] [Fintype P]
    (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η)
    (z : P → ℂ) (θStar : P → ℝ) :
    ((∀ i, 0 < θStar i) ∧
      IsMinOn (fun θ ↦ iasGibbsEnergy b A ϑ η z θ)
        {θ | ∀ i, 0 < θ i} θStar) ↔ θStar = iasThetaUpdate ϑ η z := by
  rw [isMinOn_iff]
  have hsplit : ∀ θ : P → ℝ, iasGibbsEnergy b A ϑ η z θ =
      (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 +
        ∑ i : P, (θ i / ϑ - η * Real.log (θ i) + ‖z i‖ ^ 2 / (2 * θ i)) := fun θ ↦ by
    rw [iasGibbsEnergy_def, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  constructor
  · rintro ⟨hθStar_pos, hmin⟩
    have hle := hmin (iasThetaUpdate ϑ η z) fun i ↦ iasThetaCoordUpdate_pos hϑ hη (sq_nonneg _)
    rw [hsplit θStar, hsplit (iasThetaUpdate ϑ η z)] at hle; simp only [iasThetaUpdate_apply] at hle
    by_contra hne; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    linarith [Finset.sum_lt_sum
      (fun i _ ↦ stage2Coord_min_le hϑ hη (sq_nonneg ‖z i‖) (hθStar_pos i))
      ⟨i₀, Finset.mem_univ i₀,
        stage2Coord_strict_min hϑ hη (sq_nonneg ‖z i₀‖) (hθStar_pos i₀) hi₀⟩]
  · rintro rfl
    refine ⟨fun i ↦ iasThetaCoordUpdate_pos hϑ hη (sq_nonneg _), fun θ hθ ↦ ?_⟩
    rw [hsplit (iasThetaUpdate ϑ η z), hsplit θ]
    exact add_le_add_right
      (Finset.sum_le_sum fun i _ ↦ stage2Coord_min_le hϑ hη (sq_nonneg ‖z i‖) (hθ i)) _

/-- Global continuity of the Stage 2 variance update `iasThetaUpdate ϑ η : (P → ℂ) → (P → ℝ)`. -/
theorem continuous_iasThetaUpdate {P : Type*} (ϑ η : ℝ) :
    Continuous (iasThetaUpdate ϑ η : (P → ℂ) → (P → ℝ)) := by
  refine continuous_pi fun i ↦ ?_; simp only [iasThetaUpdate_apply, iasThetaCoordUpdate_def]
  exact continuous_const.mul <| continuous_const.add <| Real.continuous_sqrt.comp <|
    continuous_const.add ((continuous_const.mul (((continuous_apply i).norm).pow 2)).div_const ϑ)

/-- Reconciled Stage 2 variance formula in terms of the whitened iterate `ζ` (`z = L_θ^{1/2} ζ`). -/
theorem iasThetaUpdate_iasDiagSqrt_mulVec {P : Type*} [Fintype P] [DecidableEq P]
    (ϑ η : ℝ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (ζ : P → ℂ) (i : P) :
    iasThetaUpdate ϑ η (iasDiagSqrt θ *ᵥ ζ) i =
      ϑ * (η / 2 + Real.sqrt (η ^ 2 / 4 + θ i * ‖ζ i‖ ^ 2 / (2 * ϑ))) := by
  rw [iasThetaUpdate_apply, iasThetaCoordUpdate_def, iasDiagSqrt_mulVec, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hθ i).le]
  have hdiv4 : η ^ 2 / 4 + θ i * ‖ζ i‖ ^ 2 / (2 * ϑ) =
      (η ^ 2 + 2 * (θ i * ‖ζ i‖ ^ 2) / ϑ) / 4 := by ring
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hdiv4, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]; ring

/-- Nonvanishing Euclidean `ℓ₂` norm `‖WithLp.toLp 2 θ‖` for nonempty positive variances `θ`. -/
theorem iasTheta_l2_norm_pos {P : Type*} [Fintype P] [Nonempty P]
    {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) : 0 < ‖WithLp.toLp 2 θ‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty P›
  exact norm_pos_iff.mpr fun h0 ↦ (hθ i₀).ne' (congr_fun (congr_arg WithLp.ofLp h0) i₀)

end Stage2Vector

/-! ### 3. Block Descent, Stationarity = Global MAP, Convergence & Sparsity Limit -/

section BlockDescentAndConvergence
variable {M P : Type*} [Fintype M] [Fintype P] [DecidableEq P]

/-- Variance sequence `θ_k` generated by the two-stage IAS block coordinate descent algorithm. -/
noncomputable def iasThetaSeq (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (θ₀ : P → ℝ) :
    ℕ → (P → ℝ)
  | 0 => θ₀
  | k + 1 => iasThetaUpdate ϑ η (iasZUpdate b A (iasThetaSeq b A ϑ η θ₀ k))

/-- Dictionary-coefficient sequence `z_k = iasZUpdate b A (θ_k)` generated by the IAS algorithm. -/
noncomputable def iasZSeq (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (θ₀ : P → ℝ) (k : ℕ) :
    P → ℂ := iasZUpdate b A (iasThetaSeq b A ϑ η θ₀ k)

/-- Initial iterate of `iasThetaSeq`. -/
@[simp, grind =]
theorem iasThetaSeq_zero (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (θ₀ : P → ℝ) :
    iasThetaSeq b A ϑ η θ₀ 0 = θ₀ := rfl

/-- Recurrence equation for `iasThetaSeq`. -/
@[simp, grind =]
theorem iasThetaSeq_succ (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (θ₀ : P → ℝ) (k : ℕ) :
    iasThetaSeq b A ϑ η θ₀ (k + 1) =
      iasThetaUpdate ϑ η (iasZUpdate b A (iasThetaSeq b A ϑ η θ₀ k)) := rfl

/-- Definitional expansion of `iasZSeq`. -/
theorem iasZSeq_def (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (θ₀ : P → ℝ) (k : ℕ) :
    iasZSeq b A ϑ η θ₀ k = iasZUpdate b A (iasThetaSeq b A ϑ η θ₀ k) := rfl

/-- Strict positivity of every variance iterate `iasThetaSeq b A ϑ η θ₀ k i`. -/
theorem iasThetaSeq_pos {b : M → ℂ} {A : Matrix M P ℂ} {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η)
    {θ₀ : P → ℝ} (hθ₀ : ∀ i, 0 < θ₀ i) (k : ℕ) (i : P) : 0 < iasThetaSeq b A ϑ η θ₀ k i := by
  cases k with
  | zero => exact hθ₀ i
  | succ _ => exact iasThetaCoordUpdate_pos hϑ hη (sq_nonneg _)

/-- Two-stage monotone block descent: `f(z_{k+1}, θ_{k+2}) ≤ f(z_{k+1}, θ_{k+1}) ≤ f(z_k, θ_{k+1})`.
-/
theorem iasGibbsEnergy_iasSeq_two_stage_le (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (θ₀ : P → ℝ) (k : ℕ) :
    iasGibbsEnergy b A ϑ η (iasZSeq b A ϑ η θ₀ (k + 1))
        (iasThetaSeq b A ϑ η θ₀ (k + 2)) ≤
      iasGibbsEnergy b A ϑ η (iasZSeq b A ϑ η θ₀ (k + 1))
        (iasThetaSeq b A ϑ η θ₀ (k + 1)) ∧
    iasGibbsEnergy b A ϑ η (iasZSeq b A ϑ η θ₀ (k + 1))
        (iasThetaSeq b A ϑ η θ₀ (k + 1)) ≤
      iasGibbsEnergy b A ϑ η (iasZSeq b A ϑ η θ₀ k)
        (iasThetaSeq b A ϑ η θ₀ (k + 1)) := by
  have hθ_pos : ∀ i, 0 < iasThetaSeq b A ϑ η θ₀ (k + 1) i := fun _ ↦
    iasThetaCoordUpdate_pos hϑ hη (sq_nonneg _)
  exact ⟨isMinOn_iff.mp (((isMinOn_iasGibbsEnergy_snd_iff_eq_iasThetaUpdate b A hϑ hη
      (iasZSeq b A ϑ η θ₀ (k + 1)) (iasThetaSeq b A ϑ η θ₀ (k + 2))).mpr rfl).2) _ hθ_pos,
    isMinOn_univ_iff.mp ((isMinOn_iasGibbsEnergy_fst_iff_eq_iasZUpdate b A ϑ η hθ_pos
      (iasZSeq b A ϑ η θ₀ (k + 1))).mpr (iasZSeq_def b A ϑ η θ₀ (k + 1))) _⟩

private lemma hasDerivAt_norm_sq_line (z₀ δz : ℂ) :
    HasDerivAt (fun t : ℝ ↦ ‖z₀ + t • δz‖ ^ 2 - ‖z₀‖ ^ 2)
      (2 * (z₀.re * δz.re + z₀.im * δz.im)) 0 := by
  have hexp : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd : HasDerivAt (fun t : ℝ ↦
      t * (2 * (z₀.re * δz.re + z₀.im * δz.im)) + t ^ 2 * (δz.re ^ 2 + δz.im ^ 2))
      (2 * (z₀.re * δz.re + z₀.im * δz.im)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (2 * (z₀.re * δz.re + z₀.im * δz.im))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (δz.re ^ 2 + δz.im ^ 2))).congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [hexp, hexp]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring

private lemma hasDerivAt_iasGibbsEnergy_slice (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) {z : P → ℂ} {θ : P → ℝ} (hθ : ∀ i, 0 < θ i)
    (hz : z = iasZUpdate b A θ) (hθ_upd : θ = iasThetaUpdate ϑ η z) (z' : P → ℂ) (θ' : P → ℝ) :
    HasDerivAt (fun t : ℝ ↦
      iasGibbsEnergy b A ϑ η (z + t • (z' - z)) (θ + t • (θ' - θ))) 0 0 := by
  have hderiv_z : HasDerivAt
      (fun t : ℝ ↦ iasGibbsEnergy b A ϑ η (z + t • (z' - z)) θ) 0 0 := by
    set c₀ : ℝ := iasGibbsEnergy b A ϑ η z θ
    set c₂ : ℝ := (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ (z' - z))‖ ^ 2 +
      (1 / 2) * ‖WithLp.toLp 2 (iasDiagInvSqrt θ *ᵥ (z' - z))‖ ^ 2
    have hd0 : HasDerivAt (fun t : ℝ ↦ c₀ + t ^ 2 * c₂) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂).const_add c₀).congr_deriv (by ring)
    refine hd0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    have h1 := iasStage1Obj_sub_iasZUpdate b A hθ (z + t • (z' - z))
    rw [← hz, add_sub_cancel_left] at h1
    have hAsmul : WithLp.toLp 2 (A *ᵥ (t • (z' - z))) = t • WithLp.toLp 2 (A *ᵥ (z' - z)) := by
      ext m; change (A *ᵥ ((t : ℂ) • (z' - z))) m = _; rw [Matrix.mulVec_smul]; rfl
    have hDsmul : WithLp.toLp 2 (iasDiagInvSqrt θ *ᵥ (t • (z' - z))) =
        t • WithLp.toLp 2 (iasDiagInvSqrt θ *ᵥ (z' - z)) := by
      ext i; change (iasDiagInvSqrt θ *ᵥ ((t : ℂ) • (z' - z))) i = _; rw [Matrix.mulVec_smul]; rfl
    rw [hAsmul, hDsmul, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at h1
    dsimp only [c₀, c₂]
    rw [iasGibbsEnergy_eq_iasStage1Obj_add b A ϑ η _ hθ,
      iasGibbsEnergy_eq_iasStage1Obj_add b A ϑ η z hθ]; linarith
  have hderiv_θ : HasDerivAt
      (fun t : ℝ ↦ iasGibbsEnergy b A ϑ η z (θ + t • (θ' - θ))) 0 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (A' := fun _ ↦ (0 : ℝ)) fun i _ ↦ by
      have hstat : 1 / ϑ - η / θ i - ‖z i‖ ^ 2 / (2 * (θ i) ^ 2) = 0 :=
        (iasTheta_stationary_iff_quad hϑ (hθ i) η (‖z i‖ ^ 2)).mpr
          ((iasTheta_pos_and_quad_iff_eq_iasThetaCoordUpdate hϑ hη
            (sq_nonneg ‖z i‖) (θ i)).mpr (congr_fun hθ_upd i)).2
      have hlin : HasDerivAt (fun t : ℝ ↦ θ i + t * (θ' i - θ i)) (θ' i - θ i) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (θ' i - θ i)).const_add (θ i)).congr_deriv (by ring)
      have houter := (hasDerivAt_stage2Coord ϑ η (‖z i‖ ^ 2) (hθ i)).congr_deriv hstat
      exact (HasDerivAt.comp (0 : ℝ) (by simpa only [zero_mul, add_zero] using houter)
        hlin).congr_deriv (by ring)
    have hd0 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 + ∑ i : P,
        ((fun x ↦ x / ϑ - η * Real.log x + ‖z i‖ ^ 2 / (2 * x)) ∘
          fun s ↦ θ i + s * (θ' i - θ i)) t) 0 0 :=
      (hsum.const_add ((1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2)).congr_deriv (by simp)
    refine hd0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [iasGibbsEnergy_def, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_inv]; ring
  have hderiv_cross : HasDerivAt (fun t : ℝ ↦ (1 / 2) * ∑ i : P,
      (‖z i + t • (z' i - z i)‖ ^ 2 - ‖z i‖ ^ 2) * ((θ i + t * (θ' i - θ i))⁻¹ - (θ i)⁻¹)) 0 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (A' := fun _ ↦ (0 : ℝ)) fun i _ ↦ by
      have hu := hasDerivAt_norm_sq_line (z i) (z' i - z i)
      have hlin : HasDerivAt (fun t : ℝ ↦ θ i + t * (θ' i - θ i)) (θ' i - θ i) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (θ' i - θ i)).const_add (θ i)).congr_deriv (by ring)
      have hinv := HasDerivAt.comp (0 : ℝ)
        (by simpa only [zero_mul, add_zero] using hasDerivAt_inv (hθ i).ne') hlin
      exact (hu.fun_mul (hinv.sub_const (θ i)⁻¹)).congr_deriv (by simp)
    exact (hsum.const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
  have hd_tot : HasDerivAt (fun t : ℝ ↦
      (iasGibbsEnergy b A ϑ η (z + t • (z' - z)) θ +
        iasGibbsEnergy b A ϑ η z (θ + t • (θ' - θ)) -
        iasGibbsEnergy b A ϑ η z θ) +
      (1 / 2) * ∑ i : P, (‖z i + t • (z' i - z i)‖ ^ 2 - ‖z i‖ ^ 2) *
        ((θ i + t * (θ' i - θ i))⁻¹ - (θ i)⁻¹)) 0 0 :=
    (((hderiv_z.fun_add hderiv_θ).sub_const
      (iasGibbsEnergy b A ϑ η z θ)).fun_add hderiv_cross).congr_deriv (by ring)
  refine hd_tot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  simp only [iasGibbsEnergy_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  have hpersp : ∑ i : P, ‖z i + t • (z' i - z i)‖ ^ 2 * (θ i + t * (θ' i - θ i))⁻¹ =
      ∑ i : P, ‖z i + t • (z' i - z i)‖ ^ 2 * (θ i)⁻¹ +
        ∑ i : P, ‖z i‖ ^ 2 * (θ i + t * (θ' i - θ i))⁻¹ - ∑ i : P, ‖z i‖ ^ 2 * (θ i)⁻¹ +
        ∑ i : P, (‖z i + t • (z' i - z i)‖ ^ 2 - ‖z i‖ ^ 2) *
          ((θ i + t * (θ' i - θ i))⁻¹ - (θ i)⁻¹) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpersp]; ring

/-- **Blockwise-stationary = global MAP theorem**: for `0 < ϑ`, `0 < η`, and `∀ i, 0 < θ i`,
`(z = iasZUpdate b A θ ∧ θ = iasThetaUpdate ϑ η z) ↔ (z, θ) = iasMAP b A hϑ hη`.
-/
theorem iasStationary_iff_eq_iasMAP (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (z : P → ℂ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    (z = iasZUpdate b A θ ∧ θ = iasThetaUpdate ϑ η z) ↔
      (z, θ) = iasMAP b A hϑ hη := by
  have hp_mem : (z, θ) ∈ iasPosDomain P :=
    mem_iasPosDomain.mpr hθ
  constructor
  · rintro ⟨hz, hθ_upd⟩
    refine eq_iasMAP_of_isMinOn (p := (z, θ)) hϑ hη hp_mem
      (isMinOn_iff.mpr fun q hq ↦ ?_)
    have hderiv := hasDerivAt_iasGibbsEnergy_slice b A hϑ hη hθ hz hθ_upd q.1 q.2
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ :=
      fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hx).ne'
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left (nhdsWithin_mono 0 hsub)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hslope
    have hle_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ * (iasGibbsEnergy b A ϑ η (z + t • (q.1 - z)) (θ + t • (q.2 - θ)) -
          iasGibbsEnergy b A ϑ η z θ) ≤
        iasGibbsEnergy b A ϑ η q.1 q.2 -
          iasGibbsEnergy b A ϑ η z θ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv := (strictConvexOn_iasGibbsEnergy b A ϑ hη).convexOn.2
        hp_mem hq (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • (z, θ) + t • q = (z + t • (q.1 - z), θ + t • (q.2 - θ)) := by
        ext i <;> simp [Complex.real_smul] <;> ring
      rw [hpt] at hconv; dsimp only [smul_eq_mul] at hconv
      exact (inv_mul_le_iff₀ ht.1).mpr (by linarith)
    linarith [le_of_tendsto hslope hle_slope]
  · intro heq
    have hz_map : (iasMAP b A hϑ hη).1 = z := congr_arg Prod.fst heq.symm
    have hθ_map : (iasMAP b A hϑ hη).2 = θ := congr_arg Prod.snd heq.symm
    have hmin_z : IsMinOn (fun z' ↦ iasGibbsEnergy b A ϑ η z' θ) Set.univ z :=
      isMinOn_univ_iff.mpr fun z' ↦ by
        have h := iasGibbsEnergy_iasMAP_le b A hϑ hη
          (q := (z', θ)) (mem_iasPosDomain.mpr hθ)
        rwa [hz_map, hθ_map] at h
    have hmin_θ : IsMinOn (fun θ' ↦ iasGibbsEnergy b A ϑ η z θ')
        {θ' | ∀ i, 0 < θ' i} θ := isMinOn_iff.mpr fun θ' hθ' ↦ by
      have h := iasGibbsEnergy_iasMAP_le b A hϑ hη
        (q := (z, θ')) (mem_iasPosDomain.mpr hθ')
      rwa [hz_map, hθ_map] at h
    exact ⟨(isMinOn_iasGibbsEnergy_fst_iff_eq_iasZUpdate b A ϑ η hθ z).mp hmin_z,
      (isMinOn_iasGibbsEnergy_snd_iff_eq_iasThetaUpdate b A hϑ hη z θ).mp ⟨hθ, hmin_θ⟩⟩

/-- **Global convergence of the IAS algorithm**: for `0 < ϑ`, `0 < η`, and `∀ i, 0 < θ₀ i`,
`k ↦ (iasZSeq b A ϑ η θ₀ k, iasThetaSeq b A ϑ η θ₀ (k + 1))` converges to `iasMAP b A hϑ hη`. -/
theorem tendsto_iasSeq_iasMAP (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) {θ₀ : P → ℝ} (hθ₀ : ∀ i, 0 < θ₀ i) :
    Tendsto (fun k ↦ (iasZSeq b A ϑ η θ₀ k, iasThetaSeq b A ϑ η θ₀ (k + 1)))
      atTop (𝓝 (iasMAP b A hϑ hη)) := by
  let p : ℕ → (P → ℂ) × (P → ℝ) := fun k ↦ (iasZSeq b A ϑ η θ₀ k, iasThetaSeq b A ϑ η θ₀ (k + 1))
  let f : (P → ℂ) × (P → ℝ) → ℝ := fun q ↦ iasGibbsEnergy b A ϑ η q.1 q.2
  let Φ : (P → ℂ) × (P → ℝ) → (P → ℂ) × (P → ℝ) :=
    fun q ↦ (iasZUpdate b A q.2, iasThetaUpdate ϑ η (iasZUpdate b A q.2))
  let pMAP : (P → ℂ) × (P → ℝ) := iasMAP b A hϑ hη
  have hp_pos : ∀ k, p k ∈ iasPosDomain P :=
    fun k i ↦ iasThetaSeq_pos hϑ hη hθ₀ (k + 1) i
  have hΦ_cont : Continuous Φ := ((continuous_iasZUpdate b A).comp continuous_snd).prodMk
    ((continuous_iasThetaUpdate ϑ η).comp ((continuous_iasZUpdate b A).comp continuous_snd))
  have hanti : Antitone (fun k ↦ f (p k)) := antitone_nat_of_succ_le fun k ↦
    (iasGibbsEnergy_iasSeq_two_stage_le b A hϑ hη θ₀ k).1.trans
      (iasGibbsEnergy_iasSeq_two_stage_le b A hϑ hη θ₀ k).2
  have hbdd : BddBelow (Set.range fun k ↦ f (p k)) := ⟨f pMAP, Set.forall_mem_range.mpr fun k ↦
    iasGibbsEnergy_iasMAP_le b A hϑ hη (hp_pos k)⟩
  set L : ℝ := ⨅ k, f (p k)
  have hf_lim : Tendsto (fun k ↦ f (p k)) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  let K : Set ((P → ℂ) × (P → ℝ)) := {q ∈ iasPosDomain P | f q ≤ f (p 0)}
  have hK_compact : IsCompact K := isCompact_iasSublevel b A hϑ hη (f (p 0))
  have hpK : ∀ k, p k ∈ K := fun k ↦ ⟨hp_pos k, hanti (Nat.zero_le k)⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; simp only [not_forall, not_exists, not_lt] at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hfar 0)) fun _ r ↦ Classical.choose (hfar (r + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfar (ψ m + 1))).1
  have hψ_far : ∀ m, ε ≤ dist (p (ψ m)) pMAP := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hfar 0)).2
    | succ k => exact (Classical.choose_spec (hfar (ψ k + 1))).2
  obtain ⟨pStar, hpStarK, φ, hφ_mono, hp_sub⟩ := hK_compact.tendsto_subseq fun m ↦ hpK (ψ m)
  let χ : ℕ → ℕ := ψ ∘ φ; have hχ_mono : StrictMono χ := hψ_mono.comp hφ_mono
  have hdist_ge : ε ≤ dist pStar pMAP :=
    ge_of_tendsto (hp_sub.dist tendsto_const_nhds) (Eventually.of_forall fun m ↦ hψ_far (φ m))
  have hpStar_ne : pStar ≠ pMAP := fun heq ↦ by rw [heq, dist_self] at hdist_ge; linarith
  have hf_cont_star : ContinuousAt f pStar :=
    (continuousOn_iasGibbsEnergy b A ϑ η).continuousAt
      (isOpen_iasPosDomain.mem_nhds hpStarK.1)
  have hf_star : f pStar = L :=
    tendsto_nhds_unique (hf_cont_star.tendsto.comp hp_sub) (hf_lim.comp hχ_mono.tendsto_atTop)
  have hΦ_pos : Φ pStar ∈ iasPosDomain P :=
    fun _ ↦ iasThetaCoordUpdate_pos hϑ hη (sq_nonneg _)
  have hf_cont_Φ : ContinuousAt f (Φ pStar) :=
    (continuousOn_iasGibbsEnergy b A ϑ η).continuousAt
      (isOpen_iasPosDomain.mem_nhds hΦ_pos)
  have hχ_succ_atTop : Tendsto (fun m ↦ χ m + 1) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ hm ↦ Nat.add_lt_add_right (hχ_mono hm) 1
  have hf_Φ_star : f (Φ pStar) = L :=
    tendsto_nhds_unique (hf_cont_Φ.tendsto.comp (hΦ_cont.continuousAt.tendsto.comp hp_sub))
      (hf_lim.comp hχ_succ_atTop)
  set z₁ : P → ℂ := iasZUpdate b A pStar.2; set θ₁ : P → ℝ := iasThetaUpdate ϑ η z₁
  have hstage1_min := (isMinOn_iasGibbsEnergy_fst_iff_eq_iasZUpdate b A ϑ η hpStarK.1 z₁).mpr rfl
  have hstage2_min :=
    ((isMinOn_iasGibbsEnergy_snd_iff_eq_iasThetaUpdate b A hϑ hη z₁ θ₁).mpr rfl).2
  have hstage1_le : f (z₁, pStar.2) ≤ f pStar := isMinOn_univ_iff.mp hstage1_min pStar.1
  have hstage2_le : f (z₁, θ₁) ≤ f (z₁, pStar.2) := isMinOn_iff.mp hstage2_min pStar.2 hpStarK.1
  have hΦ_eq : f (z₁, θ₁) = f (Φ pStar) := rfl
  have hz_eq : pStar.1 = z₁ :=
    (isMinOn_iasGibbsEnergy_fst_iff_eq_iasZUpdate b A ϑ η hpStarK.1 pStar.1).mp
      (isMinOn_univ_iff.mpr fun z ↦ by linarith [isMinOn_univ_iff.mp hstage1_min z])
  have hθ_min : IsMinOn (fun θ ↦ iasGibbsEnergy b A ϑ η pStar.1 θ)
      {θ | ∀ i, 0 < θ i} pStar.2 := isMinOn_iff.mpr fun θ hθ ↦ by
    have hθ₁_le : f (z₁, θ₁) ≤ f (z₁, θ) := isMinOn_iff.mp hstage2_min θ hθ
    have hsame : f (z₁, θ) = f (pStar.1, θ) := by rw [hz_eq]
    dsimp only [f] at hsame hθ₁_le hΦ_eq hf_Φ_star hf_star ⊢; linarith
  have hθ_eq : pStar.2 = iasThetaUpdate ϑ η pStar.1 :=
    (isMinOn_iasGibbsEnergy_snd_iff_eq_iasThetaUpdate b A hϑ hη pStar.1 pStar.2).mp
      ⟨hpStarK.1, hθ_min⟩
  exact hpStar_ne ((iasStationary_iff_eq_iasMAP b A hϑ hη pStar.1 hpStarK.1).mp ⟨hz_eq, hθ_eq⟩)

/-- Zero-background Stage 1 exactness: whenever `Aᴴ *ᵥ b = 0`, `iasZUpdate b A θ = 0`. -/
theorem iasZUpdate_eq_zero_of_conjTranspose_mulVec_eq_zero {b : M → ℂ} {A : Matrix M P ℂ}
    (hAb : Aᴴ *ᵥ b = 0) (θ : P → ℝ) : iasZUpdate b A θ = 0 := by
  have hrhs : (A * iasDiagSqrt θ)ᴴ *ᵥ b = 0 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hAb, Matrix.mulVec_zero]
  rw [iasZUpdate_def, iasZetaUpdate_def, hrhs, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Zero-background one-step Stage 2 exactness: if `Aᴴ *ᵥ b = 0` and `0 ≤ η`, updating `z` and `θ`
lands immediately on `fun _ ↦ ϑ * η`. -/
theorem iasThetaUpdate_iasZUpdate_of_conjTranspose_mulVec_eq_zero {b : M → ℂ} {A : Matrix M P ℂ}
    (hAb : Aᴴ *ᵥ b = 0) (ϑ : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ : P → ℝ) :
    iasThetaUpdate ϑ η (iasZUpdate b A θ) = fun _ ↦ ϑ * η := by
  rw [iasZUpdate_eq_zero_of_conjTranspose_mulVec_eq_zero hAb θ]
  ext i; simp [iasThetaCoordUpdate_zero_right ϑ hη]

omit [DecidableEq P] in
/-- Necessary and sufficient condition for vanishing MAP dictionary coefficients:
`(iasMAP b A hϑ hη).1 = 0 ↔ Aᴴ *ᵥ b = 0`. -/
theorem iasMAP_fst_eq_zero_iff (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) :
    (iasMAP b A hϑ hη).1 = 0 ↔ Aᴴ *ᵥ b = 0 := by
  classical
  let pMAP := iasMAP b A hϑ hη
  have hp_pos : ∀ i, 0 < pMAP.2 i := iasMAP_mem b A hϑ hη
  obtain ⟨hz_eq, _⟩ := (iasStationary_iff_eq_iasMAP b A hϑ hη pMAP.1 hp_pos).mpr Prod.mk.eta.symm
  refine ⟨fun hz0 ↦ ?_, fun hAb ↦ ?_⟩
  · rw [hz0, iasZUpdate_def] at hz_eq
    have hζ0 : iasZetaUpdate b A pMAP.2 = 0 := by
      calc iasZetaUpdate b A pMAP.2
        _ = (iasDiagInvSqrt pMAP.2 * iasDiagSqrt pMAP.2) *ᵥ iasZetaUpdate b A pMAP.2 := by
            rw [iasDiagInvSqrt_mul_iasDiagSqrt hp_pos, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, ← hz_eq, Matrix.mulVec_zero]
    have hnorm_eq := iasNormalMatrix_mulVec_iasZetaUpdate b A pMAP.2
    rw [hζ0, Matrix.mulVec_zero, Matrix.conjTranspose_mul, conjTranspose_iasDiagSqrt,
      ← Matrix.mulVec_mulVec] at hnorm_eq
    calc Aᴴ *ᵥ b = (iasDiagInvSqrt pMAP.2 * iasDiagSqrt pMAP.2) *ᵥ (Aᴴ *ᵥ b) := by
            rw [iasDiagInvSqrt_mul_iasDiagSqrt hp_pos, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, ← hnorm_eq, Matrix.mulVec_zero]
  · rw [hz_eq, iasZUpdate_eq_zero_of_conjTranspose_mulVec_eq_zero hAb]

end BlockDescentAndConvergence

section L1Limit
variable {M P : Type*} [Fintype M] [Fintype P]

private lemma tendsto_finsetSum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Limiting $\ell_1$-regularized objective `(1/2) ‖b - A z‖₂² + √(2 / ϑ) ∑ i, ‖z i‖`. -/
noncomputable def iasL1LimitObjective (b : M → ℂ) (A : Matrix M P ℂ) (ϑ : ℝ) (z : P → ℂ) : ℝ :=
  (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 + Real.sqrt (2 / ϑ) * ∑ i : P, ‖z i‖

/-- Definitional expansion of `iasL1LimitObjective`. -/
theorem iasL1LimitObjective_def (b : M → ℂ) (A : Matrix M P ℂ) (ϑ : ℝ) (z : P → ℂ) :
    iasL1LimitObjective b A ϑ z =
      (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 + Real.sqrt (2 / ϑ) * ∑ i : P, ‖z i‖ := rfl

/-- **Small-`η` $\ell_1$ sparsity limit**: as `η → 0⁺` (`0 < ϑ`), the profile Gibbs energy
`iasGibbsEnergy b A ϑ η z (iasThetaUpdate ϑ η z)` converges to `iasL1LimitObjective b A ϑ z`. -/
theorem tendsto_iasProfileGibbs_l1 (b : M → ℂ) (A : Matrix M P ℂ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (z : P → ℂ) :
    Tendsto (fun η ↦ iasGibbsEnergy b A ϑ η z (iasThetaUpdate ϑ η z))
      (𝓝[>] 0) (𝓝 (iasL1LimitObjective b A ϑ z)) := by
  have hcoord : ∀ i : P, Tendsto (fun η : ℝ ↦
      (1 / 2) * (‖z i‖ ^ 2 / iasThetaCoordUpdate ϑ η (‖z i‖ ^ 2)) +
        (iasThetaCoordUpdate ϑ η (‖z i‖ ^ 2) / ϑ -
          η * Real.log (iasThetaCoordUpdate ϑ η (‖z i‖ ^ 2))))
      (𝓝[>] 0) (𝓝 (Real.sqrt (2 / ϑ) * ‖z i‖)) := fun i ↦ by
    rcases eq_or_lt_of_le (norm_nonneg (z i)) with hr0 | hr_pos
    · rw [← hr0, mul_zero]
      have hmul_log : Tendsto (fun η : ℝ ↦ η * Real.log η) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlin : Tendsto (fun η : ℝ ↦ η - η * Real.log ϑ - η * Real.log η) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hid.sub (hid.mul_const (Real.log ϑ))).sub hmul_log
      refine hlin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      rw [sq, zero_mul, iasThetaCoordUpdate_zero_right ϑ hη.le, zero_div, mul_zero, zero_add,
        mul_div_cancel_left₀ η hϑ.ne', Real.log_mul hϑ.ne' hη.ne']; ring
    · let r : ℝ := ‖z i‖; have hr_gt : 0 < r := hr_pos
      let c : ℝ := Real.sqrt (2 / ϑ)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos two_pos hϑ)
      have hc_sq : c ^ 2 = 2 / ϑ := Real.sq_sqrt (div_nonneg two_pos.le hϑ.le)
      have hθ0_eq : iasThetaCoordUpdate ϑ 0 (r ^ 2) = r / c := by
        rw [iasThetaCoordUpdate_def, sq (0 : ℝ), zero_mul, zero_add, zero_add]
        have hrad : 2 * r ^ 2 / ϑ = (c * r) ^ 2 := by rw [mul_pow, hc_sq]; ring
        have hϑ_eq : ϑ = 2 / c ^ 2 := by rw [hc_sq]; field_simp [hϑ.ne']
        rw [hrad, Real.sqrt_sq (mul_pos hc_pos hr_gt).le, hϑ_eq]; field_simp [hc_pos.ne']
      have hθ0_pos : 0 < iasThetaCoordUpdate ϑ 0 (r ^ 2) := hθ0_eq ▸ div_pos hr_gt hc_pos
      have hθ_cont : ContinuousAt (fun η : ℝ ↦ iasThetaCoordUpdate ϑ η (r ^ 2)) 0 :=
        (continuous_const.mul (continuous_id.add
          (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)))).continuousAt
      have hψ_cont : ContinuousAt (fun η : ℝ ↦ (1 / 2) * (r ^ 2 / iasThetaCoordUpdate ϑ η (r ^ 2)) +
          (iasThetaCoordUpdate ϑ η (r ^ 2) / ϑ -
            η * Real.log (iasThetaCoordUpdate ϑ η (r ^ 2)))) 0 :=
        (continuousAt_const.mul (continuousAt_const.div hθ_cont hθ0_pos.ne')).add
          ((hθ_cont.div_const ϑ).sub ((continuous_id.continuousAt (x := 0)).mul
            (ContinuousAt.comp (g := Real.log)
              (f := fun η : ℝ ↦ iasThetaCoordUpdate ϑ η (r ^ 2))
              (Real.continuousAt_log hθ0_pos.ne') hθ_cont)))
      have hval0 : (1 / 2) * (r ^ 2 / iasThetaCoordUpdate ϑ 0 (r ^ 2)) +
          (iasThetaCoordUpdate ϑ 0 (r ^ 2) / ϑ -
            0 * Real.log (iasThetaCoordUpdate ϑ 0 (r ^ 2))) = c * r := by
        rw [hθ0_eq, zero_mul, sub_zero]
        have h1 : r ^ 2 / (r / c) = c * r := by field_simp [hr_gt.ne', hc_pos.ne']
        have h2 : (r / c) / ϑ = (1 / 2) * (c * r) := by
          have hinv : 1 / ϑ = c ^ 2 / 2 := by rw [hc_sq]; ring
          rw [div_eq_mul_one_div, hinv]; field_simp [hc_pos.ne']
        rw [h1, h2]; ring
      simpa only [hval0] using hψ_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := tendsto_finsetSum_nhds Finset.univ fun i _ ↦ hcoord i
  rw [← Finset.mul_sum] at hsum
  have htot := (tendsto_const_nhds (x := (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2)).add hsum
  rw [← iasL1LimitObjective_def] at htot
  refine htot.congr fun η ↦ ?_
  rw [iasGibbsEnergy_def, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  rfl

private lemma continuous_iasL1LimitObjective (b : M → ℂ) (A : Matrix M P ℂ) (ϑ : ℝ) :
    Continuous (iasL1LimitObjective b A ϑ) := by
  have hmis : Continuous (fun z : P → ℂ ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2) := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    refine continuous_const.mul (continuous_finsetSum _ fun m _ ↦ ?_)
    have hcoord : Continuous (fun z : P → ℂ ↦ (b - A *ᵥ z) m) := by
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
      exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (continuous_apply i))
    exact hcoord.norm.pow 2
  exact hmis.add (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).norm))

/-- Global existence of a minimizer for `iasL1LimitObjective b A ϑ` (`0 < ϑ`) with no rank
assumption on `A`. -/
theorem exists_isMinOn_iasL1LimitObjective (b : M → ℂ) (A : Matrix M P ℂ) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ zStar : P → ℂ, IsMinOn (iasL1LimitObjective b A ϑ) Set.univ zStar := by
  let f : (P → ℂ) → ℝ := iasL1LimitObjective b A ϑ
  let R : ℝ := f 0 / Real.sqrt (2 / ϑ)
  let K : Set (P → ℂ) := Set.pi Set.univ fun _ : P ↦ Metric.closedBall (0 : ℂ) R
  let S : Set (P → ℂ) := {z : P → ℂ | f z ≤ f 0}
  have hc_pos : 0 < Real.sqrt (2 / ϑ) := Real.sqrt_pos.mpr (div_pos two_pos hϑ)
  have hS_sub : S ⊆ K := fun z hz i _ ↦ by
    have hmis_nn : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 := by positivity
    have hsum_le : Real.sqrt (2 / ϑ) * ∑ j : P, ‖z j‖ ≤ f 0 := by
      have hz' : f z ≤ f 0 := hz
      rw [show f z = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 +
        Real.sqrt (2 / ϑ) * ∑ j : P, ‖z j‖ from rfl] at hz'
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ i)).trans
      ((le_div_iff₀' hc_pos).mpr hsum_le)
  have hS_eq : S = K ∩ f ⁻¹' Set.Iic (f 0) :=
    Set.Subset.antisymm (fun z hz ↦ ⟨hS_sub hz, hz⟩) fun _ h ↦ h.2
  have hS_compact : IsCompact S := hS_eq ▸
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R).inter_right
      (isClosed_Iic.preimage (continuous_iasL1LimitObjective b A ϑ))
  obtain ⟨zStar, _, hzStar_min⟩ := hS_compact.exists_isMinOn ⟨0, (le_rfl : f 0 ≤ f 0)⟩
    (continuous_iasL1LimitObjective b A ϑ).continuousOn
  refine ⟨zStar, isMinOn_univ_iff.mpr fun z ↦ ?_⟩
  exact if hz : f z ≤ f 0 then hzStar_min hz else
    le_trans (hzStar_min (le_rfl : f 0 ≤ f 0)) (le_of_not_ge hz)

private lemma iasGibbsEnergy_l1_lower_bound (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (z : P → ℂ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 + Real.sqrt (2 * (1 - η) / ϑ) * ∑ i : P, ‖z i‖ +
        (Fintype.card P : ℝ) * (η * (1 - Real.log ϑ)) ≤ iasGibbsEnergy b A ϑ η z θ := by
  have hcoord : ∀ i : P, Real.sqrt (2 * (1 - η) / ϑ) * ‖z i‖ + η * (1 - Real.log ϑ) ≤
      (1 / 2) * (‖z i‖ ^ 2 / θ i) + (θ i / ϑ - η * Real.log (θ i)) := fun i ↦ by
    have hlog_div : Real.log (θ i) - Real.log ϑ ≤ θ i / ϑ - 1 := by
      rw [← Real.log_div (hθ i).ne' hϑ.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hθ i) hϑ)
    have hlog_bd : η * (1 - Real.log ϑ) ≤ η * (θ i / ϑ - Real.log (θ i)) :=
      mul_le_mul_of_nonneg_left (by linarith) hη0
    set s : ℝ := Real.sqrt (2 * (1 - η) / ϑ)
    have hs_sq : s ^ 2 = 2 * (1 - η) / ϑ :=
      Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hη1)) hϑ.le)
    have hsq : 0 ≤ (‖z i‖ - s * θ i) ^ 2 / (2 * θ i) :=
      div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le
    have hid : (1 / 2) * (‖z i‖ ^ 2 / θ i) + (1 - η) * (θ i / ϑ) - s * ‖z i‖ =
        (‖z i‖ - s * θ i) ^ 2 / (2 * θ i) := by
      have hs_eq : (1 - η) / ϑ = s ^ 2 / 2 := by rw [hs_sq]; ring
      calc (1 / 2) * (‖z i‖ ^ 2 / θ i) + (1 - η) * (θ i / ϑ) - s * ‖z i‖
        _ = (1 / 2) * (‖z i‖ ^ 2 / θ i) + (s ^ 2 / 2) * θ i - s * ‖z i‖ := by
            rw [show (1 - η) * (θ i / ϑ) = ((1 - η) / ϑ) * θ i by ring, hs_eq]
        _ = (‖z i‖ - s * θ i) ^ 2 / (2 * θ i) := by field_simp [(hθ i).ne']; ring
    have hsplit : θ i / ϑ - η * Real.log (θ i) =
        (1 - η) * (θ i / ϑ) + η * (θ i / ϑ - Real.log (θ i)) := by ring
    linarith
  have hsum : Real.sqrt (2 * (1 - η) / ϑ) * (∑ i : P, ‖z i‖) +
      (Fintype.card P : ℝ) * (η * (1 - Real.log ϑ)) ≤
      ∑ i : P, (1 / 2) * (‖z i‖ ^ 2 / θ i) + ∑ i : P, (θ i / ϑ - η * Real.log (θ i)) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hmul_half : (1 / 2 : ℝ) * ∑ i : P, ‖z i‖ ^ 2 / θ i =
      ∑ i : P, (1 / 2 : ℝ) * (‖z i‖ ^ 2 / θ i) := Finset.mul_sum ..
  rw [iasGibbsEnergy_def, hmul_half]; linarith

private lemma iasMAP_l1_sum_le (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (hη_half : η ≤ 1 / 2) :
    ∑ i : P, ‖(iasMAP b A hϑ hη).1 i‖ ≤
      ((1 / 2) * ‖WithLp.toLp 2 b‖ ^ 2 + (Fintype.card P : ℝ)) / Real.sqrt (1 / ϑ) := by
  let z := (iasMAP b A hϑ hη).1; let θ := (iasMAP b A hϑ hη).2
  have hlo := iasGibbsEnergy_l1_lower_bound b A hϑ hη.le (by linarith) z (iasMAP_mem b A hϑ hη)
  let θ₀ : P → ℝ := fun _ ↦ ϑ * η
  have hmap := iasGibbsEnergy_iasMAP_le b A hϑ hη (q := (0, θ₀)) (fun _ ↦ mul_pos hϑ hη)
  have hzero_en : iasGibbsEnergy b A ϑ η 0 θ₀ ≤ (1 / 2) * ‖WithLp.toLp 2 b‖ ^ 2 +
      (Fintype.card P : ℝ) * (η * (1 - Real.log ϑ)) + (Fintype.card P : ℝ) := by
    rw [iasGibbsEnergy_def, Matrix.mulVec_zero, sub_zero]
    have hpersp0 : ∑ i : P, ‖(0 : P → ℂ) i‖ ^ 2 / θ₀ i = 0 := by
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, Finset.sum_const_zero]
    have hsum_bd : ∑ i : P, (θ₀ i / ϑ - η * Real.log (θ₀ i)) ≤
        (Fintype.card P : ℝ) * (η * (1 - Real.log ϑ)) + (Fintype.card P : ℝ) := by
      calc ∑ i : P, (θ₀ i / ϑ - η * Real.log (θ₀ i))
        _ ≤ ∑ _i : P, (η * (1 - Real.log ϑ) + 1) := Finset.sum_le_sum fun i _ ↦ by
            dsimp only [θ₀]; rw [mul_div_cancel_left₀ η hϑ.ne', Real.log_mul hϑ.ne' hη.ne']
            have hlog_inv : -Real.log η ≤ η⁻¹ - 1 := by
              rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hη)
            have hmul_inv : η * (-Real.log η) ≤ 1 := by
              calc η * (-Real.log η) ≤ η * (η⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv hη.le
                _ = 1 - η := by rw [mul_sub, mul_inv_cancel₀ hη.ne', mul_one]
                _ ≤ 1 := by linarith
            linarith
        _ = (Fintype.card P : ℝ) * (η * (1 - Real.log ϑ)) + (Fintype.card P : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    linarith
  have hsqrt_le : Real.sqrt (1 / ϑ) ≤ Real.sqrt (2 * (1 - η) / ϑ) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hϑ.le)
  have hsum_nn : 0 ≤ ∑ i : P, ‖z i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (z i)
  have hmul_le : Real.sqrt (1 / ϑ) * ∑ i : P, ‖z i‖ ≤
      Real.sqrt (2 * (1 - η) / ϑ) * ∑ i : P, ‖z i‖ :=
    mul_le_mul_of_nonneg_right hsqrt_le hsum_nn
  have hmis_nn : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 := by positivity
  refine (le_div_iff₀' (Real.sqrt_pos.mpr (div_pos one_pos hϑ))).mpr ?_
  change Real.sqrt (1 / ϑ) * ∑ i : P, ‖z i‖ ≤ _
  change iasGibbsEnergy b A ϑ η z θ ≤ iasGibbsEnergy b A ϑ η 0 θ₀ at hmap; linarith

private lemma iasMAP_l1_gap_le (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (hη_half : η ≤ 1 / 2) :
    let S₀ : ℝ :=
      ((1 / 2) * ‖WithLp.toLp 2 b‖ ^ 2 + (Fintype.card P : ℝ)) / Real.sqrt (1 / ϑ)
    iasL1LimitObjective b A ϑ (iasMAP b A hϑ hη).1 -
        (Real.sqrt (2 / ϑ) * (1 - Real.sqrt (1 - η)) * S₀ -
          (Fintype.card P : ℝ) * (η * (1 - Real.log ϑ))) ≤
      iasGibbsEnergy b A ϑ η (iasMAP b A hϑ hη).1 (iasMAP b A hϑ hη).2 := by
  intro S₀
  have hlo := iasGibbsEnergy_l1_lower_bound b A hϑ hη.le (by linarith)
    (iasMAP b A hϑ hη).1 (iasMAP_mem b A hϑ hη)
  have hsqrt_eq : Real.sqrt (2 * (1 - η) / ϑ) = Real.sqrt (2 / ϑ) * Real.sqrt (1 - η) := by
    rw [show 2 * (1 - η) / ϑ = (2 / ϑ) * (1 - η) by ring]
    exact Real.sqrt_mul (div_nonneg two_pos.le hϑ.le) (1 - η)
  have hdiff_nn : 0 ≤ Real.sqrt (2 / ϑ) * (1 - Real.sqrt (1 - η)) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (sub_nonneg.mpr ((Real.sqrt_le_sqrt (by linarith : 1 - η ≤ 1)).trans_eq Real.sqrt_one))
  have hgap : (Real.sqrt (2 / ϑ) - Real.sqrt (2 * (1 - η) / ϑ)) *
      ∑ i : P, ‖(iasMAP b A hϑ hη).1 i‖ ≤ Real.sqrt (2 / ϑ) * (1 - Real.sqrt (1 - η)) * S₀ := by
    rw [show Real.sqrt (2 / ϑ) - Real.sqrt (2 * (1 - η) / ϑ) =
      Real.sqrt (2 / ϑ) * (1 - Real.sqrt (1 - η)) by rw [hsqrt_eq]; ring]
    exact mul_le_mul_of_nonneg_left (iasMAP_l1_sum_le b A hϑ hη hη_half) hdiff_nn
  rw [iasL1LimitObjective_def]; linarith

private lemma tendsto_iasL1_eps (cardP ϑ S₀ : ℝ) :
    Tendsto (fun η : ℝ ↦ Real.sqrt (2 / ϑ) * (1 - Real.sqrt (1 - η)) * S₀ -
        cardP * (η * (1 - Real.log ϑ))) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun η : ℝ ↦ Real.sqrt (2 / ϑ) * (1 - Real.sqrt (1 - η)) * S₀ -
      cardP * (η * (1 - Real.log ϑ))) := by fun_prop
  have hlim := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero, Real.sqrt_one, sub_self, mul_zero, zero_mul] at hlim
  exact hlim

/-- **Small-`η` convergence of the optimal IAS Gibbs energy**: as `η → 0⁺` (`0 < ϑ`), the
minimum Gibbs energy `iasGibbsEnergy b A ϑ η (iasMAP b A hϑ hη).1 (iasMAP b A hϑ hη).2`
converges to the `ℓ₁`-regularized minimum `iasL1LimitObjective b A ϑ zStar`. -/
theorem tendsto_iasGibbsEnergy_iasMAP_l1 (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {zStar : P → ℂ}
    (hzStar : IsMinOn (iasL1LimitObjective b A ϑ) Set.univ zStar) :
    Tendsto (fun η : ℝ ↦ if hη : 0 < η then
        iasGibbsEnergy b A ϑ η (iasMAP b A hϑ hη).1 (iasMAP b A hϑ hη).2 else 0)
      (𝓝[>] 0) (𝓝 (iasL1LimitObjective b A ϑ zStar)) := by
  let S₀ : ℝ := ((1 / 2) * ‖WithLp.toLp 2 b‖ ^ 2 + (Fintype.card P : ℝ)) / Real.sqrt (1 / ϑ)
  let eps : ℝ → ℝ := fun η ↦ Real.sqrt (2 / ϑ) * (1 - Real.sqrt (1 - η)) * S₀ -
    (Fintype.card P : ℝ) * (η * (1 - Real.log ϑ))
  let Lstar : ℝ := iasL1LimitObjective b A ϑ zStar
  have hlo_lim : Tendsto (fun η : ℝ ↦ Lstar - eps η) (𝓝[>] 0) (𝓝 (Lstar - 0)) :=
    tendsto_const_nhds.sub (tendsto_iasL1_eps (Fintype.card P : ℝ) ϑ S₀)
  rw [sub_zero] at hlo_lim
  refine hlo_lim.squeeze' (tendsto_iasProfileGibbs_l1 b A hϑ zStar) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η ⟨hη, hη_half⟩
    rw [dite_eq_left hη]
    have hz_min : Lstar ≤ iasL1LimitObjective b A ϑ (iasMAP b A hϑ hη).1 :=
      isMinOn_univ_iff.mp hzStar _
    have hgap := iasMAP_l1_gap_le b A hϑ hη hη_half; dsimp only [S₀, eps] at hgap ⊢; linarith
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [dite_eq_left hη]
    exact iasGibbsEnergy_iasMAP_le b A hϑ hη (q := (zStar, iasThetaUpdate ϑ η zStar))
      (fun _ ↦ iasThetaCoordUpdate_pos hϑ hη (sq_nonneg _))

/-- **Small-`η` convergence of the limiting `ℓ₁` objective along `iasMAP`**: as `η → 0⁺`
(`0 < ϑ`), `iasL1LimitObjective b A ϑ (iasMAP b A hϑ hη).1` converges to the `ℓ₁` minimum
`iasL1LimitObjective b A ϑ zStar`. -/
theorem tendsto_iasL1LimitObjective_iasMAP_fst (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {zStar : P → ℂ}
    (hzStar : IsMinOn (iasL1LimitObjective b A ϑ) Set.univ zStar) :
    Tendsto (fun η : ℝ ↦ if hη : 0 < η then iasL1LimitObjective b A ϑ (iasMAP b A hϑ hη).1 else 0)
      (𝓝[>] 0) (𝓝 (iasL1LimitObjective b A ϑ zStar)) := by
  let S₀ : ℝ := ((1 / 2) * ‖WithLp.toLp 2 b‖ ^ 2 + (Fintype.card P : ℝ)) / Real.sqrt (1 / ϑ)
  let eps : ℝ → ℝ := fun η ↦ Real.sqrt (2 / ϑ) * (1 - Real.sqrt (1 - η)) * S₀ -
    (Fintype.card P : ℝ) * (η * (1 - Real.log ϑ))
  let Lstar : ℝ := iasL1LimitObjective b A ϑ zStar
  have hhi_lim : Tendsto (fun η : ℝ ↦
      iasGibbsEnergy b A ϑ η zStar (iasThetaUpdate ϑ η zStar) + eps η) (𝓝[>] 0) (𝓝 (Lstar + 0)) :=
    (tendsto_iasProfileGibbs_l1 b A hϑ zStar).add (tendsto_iasL1_eps (Fintype.card P : ℝ) ϑ S₀)
  rw [add_zero] at hhi_lim
  refine (tendsto_const_nhds (x := Lstar)).squeeze' hhi_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [dite_eq_left hη]
    exact isMinOn_univ_iff.mp hzStar _
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η ⟨hη, hη_half⟩
    rw [dite_eq_left hη]
    have hgap := iasMAP_l1_gap_le b A hϑ hη hη_half
    have hmap := iasGibbsEnergy_iasMAP_le b A hϑ hη (q := (zStar, iasThetaUpdate ϑ η zStar))
      (fun _ ↦ iasThetaCoordUpdate_pos hϑ hη (sq_nonneg _))
    dsimp only [S₀, eps] at hgap ⊢; linarith

/-- **Small-`η` convergence of the IAS MAP dictionary coefficients to the unique `ℓ₁`
minimizer**: if `zStar` is the unique global minimizer of `iasL1LimitObjective b A ϑ`, then
`(iasMAP b A hϑ hη).1` converges to `zStar` as `η → 0⁺`. -/
theorem tendsto_iasMAP_fst_of_unique_l1_min (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {zStar : P → ℂ}
    (hzStar : IsMinOn (iasL1LimitObjective b A ϑ) Set.univ zStar)
    (huniq : ∀ z, IsMinOn (iasL1LimitObjective b A ϑ) Set.univ z → z = zStar) :
    Tendsto (fun η : ℝ ↦ if hη : 0 < η then (iasMAP b A hϑ hη).1 else 0) (𝓝[>] 0) (𝓝 zStar) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro η hη_tend
  let f : ℝ → (P → ℂ) := fun t ↦ if ht : 0 < t then (iasMAP b A hϑ ht).1 else 0
  change Tendsto (fun n ↦ f (η n)) atTop (𝓝 zStar)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; simp only [not_forall, not_exists, not_lt] at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  let ψ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hfar 0)) fun _ r ↦ Classical.choose (hfar (r + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfar (ψ m + 1))).1
  have hψ_far : ∀ m, ε ≤ dist (f (η (ψ m))) zStar := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hfar 0)).2
    | succ k => exact (Classical.choose_spec (hfar (ψ k + 1))).2
  have hψ_tend : Tendsto (fun m ↦ η (ψ m)) atTop (𝓝[>] 0) := hη_tend.comp hψ_mono.tendsto_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hψ_tend.eventually (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)))
  let η' : ℕ → ℝ := fun m ↦ η (ψ (m + N))
  have hη'_mem : ∀ m, η' m ∈ Set.Ioc (0 : ℝ) (1 / 2) := fun m ↦ hN (m + N) (Nat.le_add_left N m)
  let S₀ : ℝ := ((1 / 2) * ‖WithLp.toLp 2 b‖ ^ 2 + (Fintype.card P : ℝ)) / Real.sqrt (1 / ϑ)
  have h_in_K : ∀ m, f (η' m) ∈ Set.pi Set.univ fun _ : P ↦ Metric.closedBall (0 : ℂ) S₀ :=
    fun m i _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [f]
      rw [dite_eq_left (hη'_mem m).1]
      exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
        (iasMAP_l1_sum_le b A hϑ (hη'_mem m).1 (hη'_mem m).2)
  obtain ⟨zLim, _, φ, hφ_mono, hz_sub⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 S₀).tendsto_subseq h_in_K
  have hdist_ge : ε ≤ dist zLim zStar := ge_of_tendsto (hz_sub.dist tendsto_const_nhds)
    (Eventually.of_forall fun m ↦ hψ_far (φ m + N))
  have hz_ne : zLim ≠ zStar := fun heq ↦ by
    rw [heq, dist_self] at hdist_ge; exact hε.not_ge hdist_ge
  have hobj_lim1 : Tendsto (fun m ↦ iasL1LimitObjective b A ϑ (f (η' (φ m)))) atTop
      (𝓝 (iasL1LimitObjective b A ϑ zLim)) :=
    ((continuous_iasL1LimitObjective b A ϑ).continuousAt (x := zLim)).tendsto.comp hz_sub
  have hobj_lim2 : Tendsto (fun m ↦ iasL1LimitObjective b A ϑ (f (η' (φ m)))) atTop
      (𝓝 (iasL1LimitObjective b A ϑ zStar)) := by
    have h_ev := (tendsto_iasL1LimitObjective_iasMAP_fst b A hϑ hzStar).comp
      ((hψ_tend.comp (Filter.tendsto_add_atTop_nat N)).comp hφ_mono.tendsto_atTop)
    refine h_ev.congr fun m ↦ ?_
    dsimp only [Function.comp_apply, f]
    rw [dite_eq_left (hη'_mem (φ m)).1, dite_eq_left (hη'_mem (φ m)).1]
  have hobj_eq : iasL1LimitObjective b A ϑ zLim = iasL1LimitObjective b A ϑ zStar :=
    tendsto_nhds_unique hobj_lim1 hobj_lim2
  exact hz_ne (huniq zLim (isMinOn_univ_iff.mpr fun z ↦
    hobj_eq.symm ▸ (isMinOn_univ_iff.mp hzStar z)))

end L1Limit

/-! ### 4. Concrete Non-Degenerate Intended-Domain Benchmark -/

section Benchmark

/-- **Concrete multi-frame dynamic inverse problem benchmark (`Fin 2`)**: an explicit 2-pixel,
2-frame dynamic problem with orthonormal 2-point Haar spatial dictionary `S`, cumulative-sum
temporal dictionary `E = temporalCumsumMatrix ℂ 2`, time-varying full-rank projections `F 0 ≠ F 1`,
anisotropic covariance `Γ = diag(2, 4)`, hyperparameters `ϑ = 1 / 10`, `β = 5 / 2` (`η = 1`), and
nonzero data, certifying whitening, nonzero `iasMAP` dictionary reconstruction, global IAS
convergence, and a non-degenerate `IsCsAdmmTrajectory` on the real counterpart. -/
theorem exists_dynamic_haar_cumsum_ias_admm_benchmark :
    ∃ (Γ : Matrix (Fin 2) (Fin 2) ℂ) (hΓ : Γ.PosDef)
      (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (S E : Matrix (Fin 2) (Fin 2) ℂ)
      (bRaw : Fin 2 × Fin 2 → ℂ) (FR : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (SR : Matrix (Fin 2) (Fin 2) ℝ) (bCs : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (xAdmm : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (qAdmm uAdmm : ℕ → EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))),
      let ϑ : ℝ := 1 / 10; let β : ℝ := 5 / 2; let η : ℝ := β - 3 / 2
      have hϑ : 0 < ϑ := by norm_num [ϑ]
      have hη : 0 < η := by norm_num [η, β]
      let Wwhiten := whitenOperator (Fin 2) hΓ
      let bHat := Wwhiten *ᵥ bRaw
      let A := (Wwhiten * dynamicForwardMatrix F) *
        spatiotemporalDict S E
      let θ₀ : Fin 2 × Fin 2 → ℝ := fun _ ↦ ϑ
      let FCs := dynamicForwardMatrix FR
      let H := csStackedMatrix 1 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ SRᵀ)
        (temporalDiffMatrix ℝ 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      E = temporalCumsumMatrix ℂ 2 ∧
        F 0 ≠ F 1 ∧ (∀ t, IsUnit (F t)) ∧ Sᴴ * S = 1 ∧ SRᵀ * SR = 1 ∧
        temporalDiffMatrix ℂ 2 * E = 1 ∧
        Wwhiten * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Γ) * Wwhitenᴴ = 1 ∧
        bHat ≠ 0 ∧ (iasMAP bHat A hϑ hη).1 ≠ 0 ∧
        Tendsto (fun k ↦ (iasZSeq bHat A ϑ η θ₀ k, iasThetaSeq bHat A ϑ η θ₀ (k + 1)))
          atTop (𝓝 (iasMAP bHat A hϑ hη)) ∧
        (FCsᵀ * FCs + (1 : ℝ) • (Hᵀ * H)).PosDef ∧
        xAdmm 0 = 0 ∧ xAdmm 1 ≠ 0 ∧ IsCsAdmmTrajectory bCs FCs H 1 xAdmm qAdmm uAdmm := by
  let Γ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 4]
  have hΓ : Γ.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let invSqrt2 : ℝ := (Real.sqrt 2)⁻¹
  have hsq2 : invSqrt2 * invSqrt2 = 1 / 2 := by
    dsimp only [invSqrt2]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq2C : (invSqrt2 : ℂ) * (invSqrt2 : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, hsq2]; norm_num
  let SR : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then invSqrt2 else if j = 0 then invSqrt2 else -invSqrt2
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ (SR i j : ℂ)
  have hSR_symm : SRᵀ = SR := by ext i j; fin_cases i <;> fin_cases j <;> simp [SR]
  have hS_herm : Sᴴ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, SR]
  have hSR_sq : SR * SR = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SR, Matrix.mul_apply, Fin.sum_univ_two, hsq2]
    ring
  have hS_sq : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, SR, Matrix.mul_apply, Fin.sum_univ_two, hsq2C]
    ring
  let E : Matrix (Fin 2) (Fin 2) ℂ := temporalCumsumMatrix ℂ 2
  let FR : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ if t = 0 then 1 else Matrix.diagonal ![2, 1]
  let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ if t = 0 then 1 else Matrix.diagonal ![2, 1]
  have hF_ne : F 0 ≠ F 1 := fun h ↦ by
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h; norm_num [F] at h00
  have hF_unit : ∀ t : Fin 2, IsUnit (F t) := fun t ↦ by
    fin_cases t
    · simp [F]
    · change IsUnit (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  let bRaw : Fin 2 × Fin 2 → ℂ := Pi.single (0, 0) 1
  let Wwhiten := whitenOperator (Fin 2) hΓ
  let bHat := Wwhiten *ᵥ bRaw
  let A := (Wwhiten * dynamicForwardMatrix F) *
    spatiotemporalDict S E
  have hΓ_inv : Γ⁻¹ = Matrix.diagonal ![(2⁻¹ : ℂ), 4⁻¹] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
  have hWinv_bRaw : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Γ)⁻¹ *ᵥ bRaw ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun h0 (0, 0)
    rw [inv_one_kronecker, hΓ_inv] at h00
    simp [bRaw, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h00
  have hbHat_ne : bHat ≠ 0 := fun h0 ↦ hWinv_bRaw <| by
    rw [← conjTranspose_whitenOperator_mul_self hΓ, ← Matrix.mulVec_mulVec]
    change Wwhitenᴴ *ᵥ bHat = 0; rw [h0, Matrix.mulVec_zero]
  have hAh_bHat_ne : Aᴴ *ᵥ bHat ≠ 0 := fun h0 ↦ by
    let z₀ : Fin 2 × Fin 2 → ℂ := (temporalDiffMatrix ℂ 2 ⊗ₖ Sᴴ) *ᵥ bRaw
    have hDict_z₀ : spatiotemporalDict S E *ᵥ z₀ = bRaw := by
      rw [Matrix.mulVec_mulVec, spatiotemporalDict_def,
        ← Matrix.mul_kronecker_mul, temporalCumsumMatrix_mul_temporalDiffMatrix,
        hS_herm, hS_sq, Matrix.one_kronecker_one, Matrix.one_mulVec]
    have hF_bRaw : dynamicForwardMatrix F *ᵥ bRaw = bRaw := by
      ext ⟨t, i⟩; fin_cases t <;> fin_cases i <;>
        simp [F, bRaw, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hAz₀ : A *ᵥ z₀ = bHat := by
      dsimp only [A, bHat]
      rw [← Matrix.mulVec_mulVec, hDict_z₀, ← Matrix.mulVec_mulVec, hF_bRaw]
    have hdot0 : star bRaw ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Γ)⁻¹ *ᵥ bRaw) = 0 := by
      rw [← conjTranspose_whitenOperator_mul_self hΓ, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      change star bHat ⬝ᵥ bHat = 0; nth_rw 1 [← hAz₀]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, h0, dotProduct_zero]
    rw [inv_one_kronecker, hΓ_inv] at hdot0
    simp [bRaw, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two] at hdot0
  let ϑ : ℝ := 1 / 10; let β : ℝ := 5 / 2; let η : ℝ := β - 3 / 2
  have hϑ : 0 < ϑ := by norm_num [ϑ]
  have hη : 0 < η := by norm_num [η, β]
  let FCs : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := dynamicForwardMatrix FR
  let H₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ SRᵀ
  let H := csStackedMatrix 1 1 H₁
    (temporalDiffMatrix ℝ 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hH₁_inv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ SR) * H₁ = 1 := by
    dsimp only [H₁]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hSR_symm, hSR_sq,
      Matrix.one_kronecker_one]
  have hH_inj : Function.Injective H.mulVec := fun v₁ v₂ hv ↦ by
    have hH₁_eq : H₁ *ᵥ v₁ = H₁ *ᵥ v₂ := by
      ext ij; simpa [H, csStackedMatrix_mulVec_inl] using congr_fun hv (Sum.inl ij)
    calc v₁ = (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ SR) * H₁) *ᵥ v₁ := by
          rw [hH₁_inv, Matrix.one_mulVec]
      _ = v₂ := by rw [← Matrix.mulVec_mulVec, hH₁_eq, Matrix.mulVec_mulVec, hH₁_inv,
          Matrix.one_mulVec]
  have hCs_pd : (FCsᵀ * FCs + (1 : ℝ) • (Hᵀ * H)).PosDef :=
    posDef_csNormalMatrix_of_mulVec_injective FCs zero_lt_one hH_inj
  let bCs : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun _ ↦ 1
  obtain ⟨xAdmm, qAdmm, uAdmm, hx0, hq0, hu0, htraj⟩ :=
    exists_isCsAdmmTrajectory bCs hCs_pd 0 0 0
  have hx1_ne : xAdmm 1 ≠ 0 := fun hx1 ↦ by
    have hstep0 := (htraj 0).1
    have hof0 : (0 : EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))).ofLp = 0 := rfl
    have hofx0 : (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)).ofLp = 0 := rfl
    rw [hx1, hq0, hu0, sub_self, hof0, hofx0, Matrix.mulVec_zero, Matrix.mulVec_zero,
      smul_zero, add_zero] at hstep0
    have h00 := congr_fun hstep0 (0, 0)
    simp [FCs, FR, bCs, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two] at h00
  exact ⟨Γ, hΓ, F, S, E, bRaw, FR, SR, bCs, xAdmm, qAdmm, uAdmm,
    rfl, hF_ne, hF_unit, by rw [hS_herm, hS_sq], by rw [hSR_symm, hSR_sq],
    temporalDiffMatrix_mul_temporalCumsumMatrix ℂ 2,
    whitenOperator_mul_kronecker_mul_conjTranspose hΓ,
    hbHat_ne, mt (iasMAP_fst_eq_zero_iff bHat A hϑ hη).mp hAh_bHat_ne,
    tendsto_iasSeq_iasMAP bHat A hϑ hη (fun _ ↦ hϑ), hCs_pd, hx0, hx1_ne, htraj⟩

end Benchmark

end Papers.arxiv_2602_18593
