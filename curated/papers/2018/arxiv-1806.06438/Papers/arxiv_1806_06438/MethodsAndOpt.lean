module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Van Veen, Ajil Jalal, Mahdi
   Soltanolkotabi, Eric Price, Sriram Vishwanath, Alexandros G. Dimakis, "Compressed Sensing
   with Deep Image Prior and Learned Regularization", arXiv:1806.06438 (v4),
   https://arxiv.org/abs/1806.06438. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_06438.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 3 (MAP Equivalence, Learned Regularization, Algorithm 1) and Theorem C.5

Formalizes Section 3 (`methods.tex`, `alg_musig.tex`) and the non-smooth overparameterized
gradient-descent meta-theorem (Theorem C.5, `proofs.tex:83-105`, Oymak et al. 2019) from Van Veen,
Jalal, Soltanolkotabi, Price, Vishwanath, and Dimakis, *Compressed Sensing with Deep Image Prior
and Learned Regularization* (`arXiv:1806.06438v4`, 2018, updated 2020) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1806_06438.learnedReg`, `dipRegObjective`, `gaussLikelihood`,
  `gaussWeightPrior`, `map_eq_dipRegObjective`,
  `isMaxOn_posterior_iff_isMinOn_dipRegObjective`: learned Mahalanobis weight regularization
  (Eq. (5)), weight-decay special case, regularized CS-DIP objective (Eq. (3)), and Gaussian MAP
  equivalence (Eq. (4)).
* `Papers.arxiv_1806_06438.algSampleMat`, `algLayerMean`, `algSampleCov`, `algOutMean`,
  `algOutCov`, `algSampleCov_eq_centered_sum`, `posSemidef_algSampleCov`,
  `posSemidef_algOutCov`: Algorithm 1 empirical mean/covariance estimation, centered outer-sum
  identity, positive semidefiniteness, and non-degenerate `L = 2, Q = 2, S = 2, T = 2` witness.
* `Papers.arxiv_1806_06438.Assump1`, `Assump2`, `Assump3`, `metathm`, `metathm_dip`,
  `metathm_dip_nonvacuous`: Theorem C.5 (Oymak et al.) global linear convergence and
  bounded-trajectory meta-theorem (Eqs. (9)–(10)), specialization to single-hidden-layer ReLU DIP,
  and concrete witness.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_1806_06438

/-! ### 1. Section 3: Learned Regularization, CS-DIP Objective, and MAP Equivalence -/

section LearnedRegAndMAP

/-- Learned Gaussian prior regularization `LR(w) = (w - μ)ᵀ Σ⁻¹ (w - μ)`
(Eq. (5), `methods.tex:56-58`). -/
def learnedReg {d : ℕ} (μ : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) : ℝ :=
  (w - μ) ⬝ᵥ (Sigma⁻¹ *ᵥ (w - μ))

/-- Definitional expansion of `learnedReg`. -/
theorem learnedReg_def {d : ℕ} (μ : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) :
    learnedReg μ Sigma w = (w - μ) ⬝ᵥ (Sigma⁻¹ *ᵥ (w - μ)) := by rfl

/-- At `μ = 0` and `Σ = 1`, learned regularization reduces to squared `ℓ₂` weight decay
(`methods.tex:62`). -/
@[simp]
theorem learnedReg_zero_one {d : ℕ} (w : Fin d → ℝ) :
    learnedReg 0 (1 : Matrix (Fin d) (Fin d) ℝ) w = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [learnedReg_def, sub_zero, inv_one, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- Learned regularization is nonnegative whenever `Sigma` is positive semidefinite. -/
theorem learnedReg_nonneg_of_posSemidef {d : ℕ} (μ : Fin d → ℝ)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef) (w : Fin d → ℝ) :
    0 ≤ learnedReg μ Sigma w := by
  rw [learnedReg_def]
  simpa only [star_trivial] using hSigma.inv.dotProduct_mulVec_nonneg (w - μ)

/-- Learned regularization is nonnegative whenever `Sigma` is positive definite. -/
theorem learnedReg_nonneg {d : ℕ} (μ : Fin d → ℝ) {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosDef) (w : Fin d → ℝ) :
    0 ≤ learnedReg μ Sigma w :=
  learnedReg_nonneg_of_posSemidef μ hSigma.posSemidef w

/-- Full regularized CS-DIP objective `‖y - A G(z; w)‖₂² + lam_T TV(G(z; w)) + lam_L LR(w)`
(Eq. (3), `methods.tex:26-32`). -/
def dipRegObjective {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : (Fin k → ℝ) → (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (TV : (Fin n → ℝ) → ℝ) (μ : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (lam_T lam_L : ℝ) (w : Fin d → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (y - A *ᵥ G z w)‖ ^ 2 + lam_T * TV (G z w) +
    lam_L * learnedReg μ Sigma w

/-- Definitional expansion of `dipRegObjective`. -/
theorem dipRegObjective_def {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : (Fin k → ℝ) → (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (TV : (Fin n → ℝ) → ℝ) (μ : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (lam_T lam_L : ℝ) (w : Fin d → ℝ) :
    dipRegObjective A G z y TV μ Sigma lam_T lam_L w =
      ‖WithLp.toLp 2 (y - A *ᵥ G z w)‖ ^ 2 + lam_T * TV (G z w) +
        lam_L * learnedReg μ Sigma w := by rfl

/-- Gaussian measurement likelihood `p(y | w)` (`methods.tex:42-45`). -/
def gaussLikelihood {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : (Fin k → ℝ) → (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (lam_L : ℝ) (w : Fin d → ℝ) : ℝ :=
  Real.exp (-‖WithLp.toLp 2 (y - A *ᵥ G z w)‖ ^ 2 / (2 * lam_L)) /
    Real.sqrt ((2 * Real.pi * lam_L) ^ m)

/-- Definitional expansion of `gaussLikelihood`. -/
theorem gaussLikelihood_def {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : (Fin k → ℝ) → (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (lam_L : ℝ) (w : Fin d → ℝ) :
    gaussLikelihood A G z y lam_L w =
      Real.exp (-‖WithLp.toLp 2 (y - A *ᵥ G z w)‖ ^ 2 / (2 * lam_L)) /
        Real.sqrt ((2 * Real.pi * lam_L) ^ m) := by rfl

/-- Gaussian prior density `p(w)` on network weights (`methods.tex:42-45`). -/
def gaussWeightPrior {d : ℕ} (μ : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * learnedReg μ Sigma w) /
    Real.sqrt ((2 * Real.pi) ^ d * Sigma.det)

/-- Definitional expansion of `gaussWeightPrior`. -/
theorem gaussWeightPrior_def {d : ℕ} (μ : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) :
    gaussWeightPrior μ Sigma w =
      Real.exp (-(1 / 2 : ℝ) * learnedReg μ Sigma w) /
        Real.sqrt ((2 * Real.pi) ^ d * Sigma.det) := by rfl

/-- **MAP–regularized objective identity (Eq. (4), `methods.tex:50-53`)**: for `lam_L > 0` and
`Sigma.PosDef`, the unnormalized Gaussian posterior `p(y | w) p(w)` equals a positive
constant times `exp (-(2 lam_L)⁻¹ dipRegObjective ... 0 lam_L w)`. -/
theorem map_eq_dipRegObjective {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : (Fin k → ℝ) → (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (μ : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) {lam_L : ℝ} (hlam : 0 < lam_L)
    (hSigma : Sigma.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Fin d → ℝ,
      gaussLikelihood A G z y lam_L w * gaussWeightPrior μ Sigma w =
        C * Real.exp (-(2 * lam_L)⁻¹ *
          dipRegObjective A G z y (fun _ ↦ 0) μ Sigma 0 lam_L w) := by
  refine ⟨(Real.sqrt ((2 * Real.pi * lam_L) ^ m) *
      Real.sqrt ((2 * Real.pi) ^ d * Sigma.det))⁻¹, ?_, fun w ↦ ?_⟩
  · have h1 : 0 < Real.sqrt ((2 * Real.pi * lam_L) ^ m) :=
      Real.sqrt_pos.mpr (pow_pos (mul_pos (mul_pos two_pos Real.pi_pos) hlam) m)
    have h2 : 0 < Real.sqrt ((2 * Real.pi) ^ d * Sigma.det) :=
      Real.sqrt_pos.mpr (mul_pos (pow_pos (mul_pos two_pos Real.pi_pos) d) hSigma.det_pos)
    exact inv_pos.mpr (mul_pos h1 h2)
  · rw [gaussLikelihood_def, gaussWeightPrior_def, dipRegObjective_def]
    have hne : lam_L ≠ 0 := hlam.ne'
    have hexp : -‖WithLp.toLp 2 (y - A *ᵥ G z w)‖ ^ 2 / (2 * lam_L) +
          -(1 / 2 : ℝ) * learnedReg μ Sigma w =
        -(2 * lam_L)⁻¹ *
          (‖WithLp.toLp 2 (y - A *ᵥ G z w)‖ ^ 2 + 0 * 0 + lam_L * learnedReg μ Sigma w) := by
      field_simp [hne]; ring
    rw [div_mul_div_comm, ← Real.exp_add, hexp, div_eq_mul_inv, mul_comm]

/-- **MAP estimation equivalence (Eq. (4), `methods.tex:50-53`)**: maximizing the Gaussian posterior
`p(y | w) p(w)` over `w` is equivalent to minimizing the learned-regularized CS-DIP objective
(at `lam_T = 0`). -/
theorem isMaxOn_posterior_iff_isMinOn_dipRegObjective {m n d k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : (Fin k → ℝ) → (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (μ : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) {lam_L : ℝ} (hlam : 0 < lam_L)
    (hSigma : Sigma.PosDef) (wStar : Fin d → ℝ) :
    IsMaxOn (fun w ↦ gaussLikelihood A G z y lam_L w * gaussWeightPrior μ Sigma w)
        Set.univ wStar ↔
      IsMinOn (dipRegObjective A G z y (fun _ ↦ 0) μ Sigma 0 lam_L) Set.univ wStar := by
  obtain ⟨C, hC, hEq⟩ := map_eq_dipRegObjective A G z y μ Sigma hlam hSigma
  have hpos : 0 < (2 * lam_L)⁻¹ := inv_pos.mpr (mul_pos two_pos hlam)
  simp only [IsMaxOn, IsMinOn, hEq]
  refine ⟨fun h w _ ↦ ?_, fun h w _ ↦ ?_⟩
  · have h2 := Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hC).mp (h (Set.mem_univ w)))
    have h3 : (2 * lam_L)⁻¹ * dipRegObjective A G z y (fun _ ↦ 0) μ Sigma 0 lam_L wStar ≤
        (2 * lam_L)⁻¹ * dipRegObjective A G z y (fun _ ↦ 0) μ Sigma 0 lam_L w := by
      linarith only [h2]
    exact (mul_le_mul_iff_right₀ hpos).mp h3
  · have h1 : -(2 * lam_L)⁻¹ * dipRegObjective A G z y (fun _ ↦ 0) μ Sigma 0 lam_L w ≤
        -(2 * lam_L)⁻¹ * dipRegObjective A G z y (fun _ ↦ 0) μ Sigma 0 lam_L wStar := by
      have h' := (mul_le_mul_iff_right₀ hpos).mpr (h (Set.mem_univ w))
      linarith only [h']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hC.le

end LearnedRegAndMAP

/-! ### 2. Algorithm 1: Layerwise Empirical Mean and Covariance Estimation -/

section Algorithm1

/-- Subsampling operator for Algorithm 1 (`alg_musig.tex:10-13`): draws `S` layer weights at
each iteration `t` from optimal weight collection `Wstar` using chosen network `qSeq t` and
coordinate indices `idxSeq t l`. -/
def algDrawWeights {Q L S T : ℕ} {layerDim : Fin L → ℕ}
    (Wstar : Fin Q → (l : Fin L) → Fin (layerDim l) → ℝ) (qSeq : Fin T → Fin Q)
    (idxSeq : Fin T → (l : Fin L) → Fin S → Fin (layerDim l)) :
    Fin T → Fin L → Fin S → ℝ :=
  fun t l i ↦ Wstar (qSeq t) l (idxSeq t l i)

/-- Definitional expansion of `algDrawWeights`. -/
theorem algDrawWeights_def {Q L S T : ℕ} {layerDim : Fin L → ℕ}
    (Wstar : Fin Q → (l : Fin L) → Fin (layerDim l) → ℝ) (qSeq : Fin T → Fin Q)
    (idxSeq : Fin T → (l : Fin L) → Fin S → Fin (layerDim l)) :
    algDrawWeights Wstar qSeq idxSeq = fun t l i ↦ Wstar (qSeq t) l (idxSeq t l i) := by rfl

/-- Sample matrix `M_t ∈ ℝ^{L × S}` with row `l` given by sampled layer weights `v l`
(`alg_musig.tex:14`). -/
def algSampleMat {L S : ℕ} (v : Fin L → Fin S → ℝ) : Matrix (Fin L) (Fin S) ℝ :=
  Matrix.of v

/-- Definitional expansion of `algSampleMat`. -/
theorem algSampleMat_def {L S : ℕ} (v : Fin L → Fin S → ℝ) :
    algSampleMat v = Matrix.of v := by rfl

/-- Entry evaluation of `algSampleMat`. -/
@[simp]
theorem algSampleMat_apply {L S : ℕ} (v : Fin L → Fin S → ℝ) (l : Fin L) (i : Fin S) :
    algSampleMat v l i = v l i := by rfl

/-- Layerwise sample mean `μ_t[l] = S⁻¹ ∑_{i=1}^S v_{l, i}` (`alg_musig.tex:15`). -/
def algLayerMean {L S : ℕ} (v : Fin L → Fin S → ℝ) : Fin L → ℝ :=
  fun l ↦ (S : ℝ)⁻¹ * ∑ i : Fin S, v l i

/-- Definitional expansion of `algLayerMean`. -/
theorem algLayerMean_def {L S : ℕ} (v : Fin L → Fin S → ℝ) :
    algLayerMean v = fun l ↦ (S : ℝ)⁻¹ * ∑ i : Fin S, v l i := by rfl

/-- Coordinate evaluation of `algLayerMean`. -/
@[simp]
theorem algLayerMean_apply {L S : ℕ} (v : Fin L → Fin S → ℝ) (l : Fin L) :
    algLayerMean v l = (S : ℝ)⁻¹ * ∑ i : Fin S, v l i := by rfl

/-- Per-iteration sample covariance `Σ_t = S⁻¹ • (M_t * M_tᵀ) - μ_t μ_tᵀ` (`alg_musig.tex:17`). -/
def algSampleCov {L S : ℕ} (v : Fin L → Fin S → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  (S : ℝ)⁻¹ • (algSampleMat v * (algSampleMat v)ᵀ) -
    Matrix.vecMulVec (algLayerMean v) (algLayerMean v)

/-- Definitional expansion of `algSampleCov`. -/
theorem algSampleCov_def {L S : ℕ} (v : Fin L → Fin S → ℝ) :
    algSampleCov v =
      (S : ℝ)⁻¹ • (algSampleMat v * (algSampleMat v)ᵀ) -
        Matrix.vecMulVec (algLayerMean v) (algLayerMean v) := by rfl

/-- Algorithm 1 output mean `μ = T⁻¹ ∑_{t=1}^T μ_t` (`alg_musig.tex:19`). -/
def algOutMean {L S T : ℕ} (samples : Fin T → Fin L → Fin S → ℝ) : Fin L → ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin T, algLayerMean (samples t)

/-- Definitional expansion of `algOutMean`. -/
theorem algOutMean_def {L S T : ℕ} (samples : Fin T → Fin L → Fin S → ℝ) :
    algOutMean samples = (T : ℝ)⁻¹ • ∑ t : Fin T, algLayerMean (samples t) := by rfl

/-- Algorithm 1 output covariance `Σ = T⁻¹ ∑_{t=1}^T Σ_t` (`alg_musig.tex:20`). -/
def algOutCov {L S T : ℕ} (samples : Fin T → Fin L → Fin S → ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin T, algSampleCov (samples t)

/-- Definitional expansion of `algOutCov`. -/
theorem algOutCov_def {L S T : ℕ} (samples : Fin T → Fin L → Fin S → ℝ) :
    algOutCov samples = (T : ℝ)⁻¹ • ∑ t : Fin T, algSampleCov (samples t) := by rfl

/-- Centered outer-product sum formula for the Algorithm 1 per-iteration covariance:
`algSampleCov v = S⁻¹ • ∑ i, vecMulVec (col_i - μ_t) (col_i - μ_t)`. -/
theorem algSampleCov_eq_centered_sum {L S : ℕ} (v : Fin L → Fin S → ℝ) :
    algSampleCov v =
      (S : ℝ)⁻¹ • ∑ i : Fin S,
        Matrix.vecMulVec (fun l ↦ algSampleMat v l i - algLayerMean v l)
          (fun l ↦ algSampleMat v l i - algLayerMean v l) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · ext a b; simp [algSampleCov_def, algLayerMean_def, Matrix.vecMulVec_apply]
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  ext a b
  rw [algSampleCov_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.sum_apply, algSampleMat_apply, smul_eq_mul]
  have hsum : ∀ l : Fin L, ∑ i : Fin S, v l i = (S : ℝ) * algLayerMean v l := fun l ↦ by
    rw [algLayerMean_apply, ← mul_assoc, mul_inv_cancel₀ hS0, one_mul]
  have hexpand : ∑ i : Fin S, (v a i - algLayerMean v a) * (v b i - algLayerMean v b) =
      (∑ i : Fin S, v a i * v b i) - (S : ℝ) * (algLayerMean v a * algLayerMean v b) := by
    calc ∑ i : Fin S, (v a i - algLayerMean v a) * (v b i - algLayerMean v b)
        = (∑ i : Fin S, v a i * v b i) - (∑ i : Fin S, v a i) * algLayerMean v b -
            algLayerMean v a * (∑ i : Fin S, v b i) +
            ∑ _i : Fin S, algLayerMean v a * algLayerMean v b := by
          simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
          rw [Finset.sum_mul, Finset.mul_sum]; ring
      _ = (∑ i : Fin S, v a i * v b i) - (S : ℝ) * (algLayerMean v a * algLayerMean v b) := by
          rw [hsum a, hsum b, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [hexpand, mul_sub, ← mul_assoc, inv_mul_cancel₀ hS0, one_mul]

/-- The per-iteration Algorithm 1 covariance `Σ_t` is positive semidefinite. -/
theorem posSemidef_algSampleCov {L S : ℕ} (v : Fin L → Fin S → ℝ) :
    (algSampleCov v).PosSemidef := by
  rw [algSampleCov_eq_centered_sum]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg S))
  refine Finset.sum_induction _ (fun M : Matrix (Fin L) (Fin L) ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun i _ ↦ ?_
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (fun l ↦ algSampleMat v l i - algLayerMean v l)

/-- The Algorithm 1 output covariance `Σ = T⁻¹ ∑_{t=1}^T Σ_t` is positive semidefinite. -/
theorem posSemidef_algOutCov {L S T : ℕ} (samples : Fin T → Fin L → Fin S → ℝ) :
    (algOutCov samples).PosSemidef := by
  rw [algOutCov_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg T))
  exact Finset.sum_induction _ (fun M : Matrix (Fin L) (Fin L) ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun t _ ↦
      posSemidef_algSampleCov (samples t)

/-- Concrete non-degenerate `L = 2, Q = 2, S = 2, T = 2` Algorithm 1 example producing a
positive-definite output covariance `Σ = I₂` from rank-1 non-diagonal per-step covariances. -/
theorem algOut_example_fin_two :
    let Wstar : Fin 2 → (l : Fin 2) → Fin 2 → ℝ :=
      ![![![1, 3], ![2, 4]], ![![0, 2], ![1, -1]]]
    let qSeq : Fin 2 → Fin 2 := ![0, 1]
    let idxSeq : Fin 2 → (l : Fin 2) → Fin 2 → Fin 2 := fun _ _ i ↦ i
    let samples := algDrawWeights Wstar qSeq idxSeq
    algOutMean samples = (fun _ ↦ (3 / 2 : ℝ)) ∧
      algOutCov samples = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (algOutCov samples).PosDef ∧ algSampleCov (samples 0) 0 1 = 1 := by
  intro Wstar qSeq idxSeq samples
  have hmean : algOutMean samples = fun _ ↦ (3 / 2 : ℝ) := by
    ext l; fin_cases l <;>
      simp [samples, Wstar, qSeq, idxSeq, algOutMean_def, algLayerMean_def, algDrawWeights_def,
        Fin.sum_univ_two] <;> norm_num
  have hcov : algOutCov samples = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [samples, Wstar, qSeq, idxSeq, algOutCov_def, algSampleCov_def, algSampleMat_def,
        algLayerMean_def, algDrawWeights_def, Matrix.mul_apply, Function.swap,
        Matrix.vecMulVec_apply, Fin.sum_univ_two] <;> norm_num
  have hoff : algSampleCov (samples 0) 0 1 = 1 := by
    simp [samples, Wstar, qSeq, idxSeq, algSampleCov_def, algSampleMat_def, algLayerMean_def,
      algDrawWeights_def, Matrix.mul_apply, Function.swap, Matrix.vecMulVec_apply,
      Fin.sum_univ_two]; norm_num
  exact ⟨hmean, hcov, hcov ▸ Matrix.PosDef.one, hoff⟩

end Algorithm1

/-! ### 3. Theorem C.5 (Oymak Meta-Theorem for Non-Smooth Overparameterized Optimization) -/

section MetaTheorem

/-- Assumption 1 (`proofs.tex:88`): minimum row singular value at `θ₀` obeys
`minRowSingVal (J θ₀) ≥ 2 * α`. -/
def Assump1 {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (θ₀ : Fin p → ℝ) (α : ℝ) : Prop :=
  2 * α ≤ minRowSingVal (J θ₀)

/-- Definitional equality for `Assump1`. -/
theorem assump1_def {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (θ₀ : Fin p → ℝ) (α : ℝ) :
    Assump1 J θ₀ α = (2 * α ≤ minRowSingVal (J θ₀)) := by rfl

/-- Characterization of `Assump1`. -/
@[simp]
theorem assump1_iff {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (θ₀ : Fin p → ℝ) (α : ℝ) :
    Assump1 J θ₀ α ↔ 2 * α ≤ minRowSingVal (J θ₀) := by rfl

/-- Assumption 2 (`proofs.tex:90-91`): `domNorm` is dominated by the Euclidean `ℓ₂` norm, and
`J θ` stays within spectral distance `α / 3` of `J θ₀` on the `domNorm`-ball of radius `R`
around `θ₀`. -/
def Assump2 {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (domNorm : Seminorm ℝ (Fin p → ℝ)) (θ₀ : Fin p → ℝ) (R α : ℝ) : Prop :=
  (∀ θ, domNorm θ ≤ ‖WithLp.toLp 2 θ‖) ∧
    ∀ θ, domNorm (θ - θ₀) ≤ R → Matrix.spectralNorm (J θ₀ - J θ) ≤ α / 3

/-- Definitional equality for `Assump2`. -/
theorem assump2_def {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (domNorm : Seminorm ℝ (Fin p → ℝ)) (θ₀ : Fin p → ℝ) (R α : ℝ) :
    Assump2 J domNorm θ₀ R α =
      ((∀ θ, domNorm θ ≤ ‖WithLp.toLp 2 θ‖) ∧
        ∀ θ, domNorm (θ - θ₀) ≤ R → Matrix.spectralNorm (J θ₀ - J θ) ≤ α / 3) := by rfl

/-- Characterization of `Assump2`. -/
@[simp]
theorem assump2_iff {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (domNorm : Seminorm ℝ (Fin p → ℝ)) (θ₀ : Fin p → ℝ) (R α : ℝ) :
    Assump2 J domNorm θ₀ R α ↔
      (∀ θ, domNorm θ ≤ ‖WithLp.toLp 2 θ‖) ∧
        ∀ θ, domNorm (θ - θ₀) ≤ R → Matrix.spectralNorm (J θ₀ - J θ) ≤ α / 3 := by rfl

/-- Assumption 3 (`proofs.tex:93`): uniform spectral-norm bound `‖J θ‖ ≤ β` for all `θ`. -/
def Assump3 {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) (β : ℝ) : Prop :=
  ∀ θ, Matrix.spectralNorm (J θ) ≤ β

/-- Definitional equality for `Assump3`. -/
theorem assump3_def {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) (β : ℝ) :
    Assump3 J β = (∀ θ, Matrix.spectralNorm (J θ) ≤ β) := by rfl

/-- Characterization of `Assump3`. -/
@[simp]
theorem assump3_iff {p n : ℕ} (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) (β : ℝ) :
    Assump3 J β ↔ ∀ θ, Matrix.spectralNorm (J θ) ≤ β := by rfl

private lemma inner_toEuclideanLin_left {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪Aᵀ.toEuclideanLin u, v⟫ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hint : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun t ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hint a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hint : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    ∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun t ↦ Finset.sum_insert ha
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1 :=
      fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert ha,
      intervalIntegral.integral_add (hint a (Finset.mem_insert_self a s))
        (intervalIntegrable_finset_sum s f hs),
      ih hs]

private lemma spectralNorm_integral_le {n p : ℕ} (M : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (hint : ∀ i r, IntervalIntegrable (fun t ↦ M t i r) volume 0 1)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.spectralNorm (M t) ≤ c) :
    Matrix.spectralNorm (Matrix.of fun i r ↦ ∫ t in (0 : ℝ)..1, M t i r) ≤ c := by
  let Mavg : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i r ↦ ∫ t in (0 : ℝ)..1, M t i r
  refine (Matrix.spectralNorm_le_iff hc).mpr fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin n) := Mavg.toEuclideanLin x
  have hint_prod : ∀ i r,
      IntervalIntegrable (fun t ↦ (M t i r * x.ofLp r) * y.ofLp i) volume 0 1 := fun i r ↦
    ((hint i r).mul_const (x.ofLp r)).mul_const (y.ofLp i)
  have hint_row : ∀ i,
      IntervalIntegrable (fun t ↦ ∑ r : Fin p, (M t i r * x.ofLp r) * y.ofLp i) volume 0 1 :=
    fun i ↦ intervalIntegrable_finset_sum Finset.univ _ (fun r _ ↦ hint_prod i r)
  have hfun : (fun t ↦ ⟪y, (M t).toEuclideanLin x⟫) =
      fun t ↦ ∑ i : Fin n, ∑ r : Fin p, (M t i r * x.ofLp r) * y.ofLp i := by
    ext t
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
  have hint_inner : IntervalIntegrable (fun t ↦ ⟪y, (M t).toEuclideanLin x⟫) volume 0 1 := by
    rw [hfun]
    exact intervalIntegrable_finset_sum Finset.univ _ (fun i _ ↦ hint_row i)
  have hid : ‖y‖ ^ 2 = ∫ t in (0 : ℝ)..1, ⟪y, (M t).toEuclideanLin x⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have hlhs : ⟪y, Mavg.toEuclideanLin x⟫ =
        ∑ i : Fin n, ∑ r : Fin p, ((∫ t in (0 : ℝ)..1, M t i r) * x.ofLp r) * y.ofLp i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Mavg, Matrix.of_apply, Finset.sum_mul]
    have hrhs : ∫ t in (0 : ℝ)..1, ⟪y, (M t).toEuclideanLin x⟫ =
        ∑ i : Fin n, ∑ r : Fin p, ∫ t in (0 : ℝ)..1, (M t i r * x.ofLp r) * y.ofLp i := by
      rw [hfun, intervalIntegral_finset_sum Finset.univ _ (fun i _ ↦ hint_row i)]
      exact Finset.sum_congr rfl fun i _ ↦
        intervalIntegral_finset_sum Finset.univ _ (fun r _ ↦ hint_prod i r)
    change ⟪y, Mavg.toEuclideanLin x⟫ = _
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hmono : ∫ t in (0 : ℝ)..1, ⟪y, (M t).toEuclideanLin x⟫ ≤
      ∫ _t in (0 : ℝ)..1, ‖y‖ * (c * ‖x‖) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_inner intervalIntegrable_const ?_
    intro t ht
    calc ⟪y, (M t).toEuclideanLin x⟫ ≤ ‖y‖ * ‖(M t).toEuclideanLin x‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (Matrix.spectralNorm (M t) * ‖x‖) := mul_le_mul_of_nonneg_left
          (Matrix.norm_toEuclideanLin_le_spectralNorm _ x) (norm_nonneg y)
      _ ≤ ‖y‖ * (c * ‖x‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg x)) (norm_nonneg y)
  have hsq : ‖y‖ * ‖y‖ ≤ ‖y‖ * (c * ‖x‖) := by rw [← sq, hid]; exact hmono.trans_eq (by simp)
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
  · exact hy0.symm.trans_le (mul_nonneg hc (norm_nonneg x))
  · exact le_of_mul_le_mul_left hsq hypos

private lemma metathm_two_alpha_le_beta {p n : ℕ}
    {J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ} {θ₀ : Fin p → ℝ} {α β : ℝ}
    (h1 : Assump1 J θ₀ α) (h3 : Assump3 J β) : 2 * α ≤ β := by
  calc 2 * α ≤ minRowSingVal (J θ₀) := h1
    _ = (J θ₀)ᵀ.minSingularValue := minRowSingVal_def (J θ₀)
    _ ≤ ‖(J θ₀)ᵀ‖ := Matrix.minSingularValue_le_opNorm (J θ₀)ᵀ
    _ = Matrix.spectralNorm (J θ₀)ᵀ := (Matrix.spectralNorm_eq_l2OpNorm (J θ₀)ᵀ).symm
    _ = Matrix.spectralNorm (J θ₀) := Matrix.spectralNorm_transpose (J θ₀)
    _ ≤ β := h3 θ₀

private lemma metathm_lower_bounds {p : ℕ} {α : ℝ} (hα : 0 < α) {nr : ℝ} (hnr : 0 ≤ nr)
    {z e₁ e₂ : EuclideanSpace ℝ (Fin p)}
    (hz : 2 * α * nr ≤ ‖z‖) (he₁ : ‖e₁‖ ≤ (α / 3) * nr) (he₂ : ‖e₂‖ ≤ (α / 3) * nr) :
    (7 / 3) * α ^ 2 * nr ^ 2 ≤ 2 * ⟪z + e₂, z + e₁⟫ - ‖z + e₁‖ ^ 2 ∧
      (2 * α / 5) * nr * ‖z + e₁‖ ≤ 2 * ⟪z + e₂, z + e₁⟫ - ‖z + e₁‖ ^ 2 := by
  have hexpand : 2 * ⟪z + e₂, z + e₁⟫ - ‖z + e₁‖ ^ 2 =
      ‖z‖ ^ 2 + 2 * ⟪e₂, z⟫ + 2 * ⟪e₂, e₁⟫ - ‖e₁‖ ^ 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      norm_add_sq_real]; ring
  have hcs1 : -‖e₂‖ * ‖z‖ ≤ ⟪e₂, z⟫ := by
    linarith only [neg_le_of_abs_le (abs_real_inner_le_norm e₂ z)]
  have hcs2 : -‖e₂‖ * ‖e₁‖ ≤ ⟪e₂, e₁⟫ := by
    linarith only [neg_le_of_abs_le (abs_real_inner_le_norm e₂ e₁)]
  have hquad : ‖z‖ * (‖z‖ - 2 * ‖e₂‖) - 2 * ‖e₂‖ * ‖e₁‖ - ‖e₁‖ ^ 2 ≤
      2 * ⟪z + e₂, z + e₁⟫ - ‖z + e₁‖ ^ 2 := by
    have hmul : ‖z‖ * (‖z‖ - 2 * ‖e₂‖) = ‖z‖ ^ 2 - 2 * (‖e₂‖ * ‖z‖) := by ring
    linarith only [hexpand, hcs1, hcs2, hmul]
  have hz_sub : (4 / 3) * α * nr ≤ ‖z‖ - 2 * ‖e₂‖ := by linarith only [hz, he₂]
  have hprod : (2 * α * nr) * ((4 / 3) * α * nr) ≤ ‖z‖ * (‖z‖ - 2 * ‖e₂‖) :=
    mul_le_mul hz hz_sub (by positivity) (norm_nonneg z)
  have hcross : ‖e₂‖ * ‖e₁‖ ≤ ((α / 3) * nr) * ((α / 3) * nr) :=
    mul_le_mul he₂ he₁ (norm_nonneg e₁) (by positivity)
  have he1_sq : ‖e₁‖ ^ 2 ≤ ((α / 3) * nr) ^ 2 := pow_le_pow_left₀ (norm_nonneg e₁) he₁ 2
  have h1 : (7 / 3) * α ^ 2 * nr ^ 2 ≤ 2 * ⟪z + e₂, z + e₁⟫ - ‖z + e₁‖ ^ 2 := by
    have h73 : (7 / 3) * α ^ 2 * nr ^ 2 = (2 * α * nr) * ((4 / 3) * α * nr) -
        2 * (((α / 3) * nr) * ((α / 3) * nr)) - ((α / 3) * nr) ^ 2 := by ring
    linarith only [hquad, hprod, hcross, he1_sq, h73]
  refine ⟨h1, ?_⟩
  set v := z + e₁
  by_cases hv : 2 * α * nr ≤ ‖v‖
  · have hdiff : ‖e₂ - e₁‖ ≤ (2 * α / 3) * nr :=
      (norm_sub_le e₂ e₁).trans (by linarith only [he₁, he₂])
    have he21 : 2 * ⟪z + e₂, v⟫ - ‖v‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪e₂ - e₁, v⟫ := by
      rw [show z + e₂ = v + (e₂ - e₁) by dsimp only [v]; abel, inner_add_left,
        real_inner_self_eq_norm_sq]; ring
    have hcs3 : -‖e₂ - e₁‖ * ‖v‖ ≤ ⟪e₂ - e₁, v⟫ := by
      linarith only [neg_le_of_abs_le (abs_real_inner_le_norm (e₂ - e₁) v)]
    have hv_sub : (2 * α / 3) * nr ≤ ‖v‖ - 2 * ‖e₂ - e₁‖ := by linarith only [hv, hdiff]
    have hv_prod : (2 * α / 3) * nr * ‖v‖ ≤ ‖v‖ * (‖v‖ - 2 * ‖e₂ - e₁‖) := by
      rw [mul_comm ((2 * α / 3) * nr) ‖v‖]; exact mul_le_mul_of_nonneg_left hv_sub (norm_nonneg v)
    have hle5 : (2 * α / 5) * nr * ‖v‖ ≤ (2 * α / 3) * nr * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hα]) hnr) (norm_nonneg v)
    have hmulv : ‖v‖ * (‖v‖ - 2 * ‖e₂ - e₁‖) = ‖v‖ ^ 2 - 2 * (‖e₂ - e₁‖ * ‖v‖) := by ring
    linarith only [he21, hcs3, hv_prod, hle5, hmulv]
  · push Not at hv
    have hmul : (2 * α / 5) * nr * ‖v‖ ≤ (2 * α / 5) * nr * (2 * α * nr) :=
      mul_le_mul_of_nonneg_left hv.le (by positivity)
    have hcmp : (2 * α / 5) * nr * (2 * α * nr) ≤ (7 / 3) * α ^ 2 * nr ^ 2 := by
      have hnn : 0 ≤ α ^ 2 * nr ^ 2 := by positivity
      linarith only [hnn]
    exact (hmul.trans hcmp).trans h1

/-- **Theorem C.5 (`metathm`, `proofs.tex:96-105`, Eqs. (9)–(10), Oymak et al. 2019)**: under
Assumptions 1–3 and the segment FTC identity, constant-step gradient descent `η ≤ β⁻²` achieves
global linear convergence and remains inside the `domNorm`-ball of radius
`5 ‖y - f(θ₀)‖₂ / α` around `θ₀`. -/
theorem metathm {p n : ℕ} (f : (Fin p → ℝ) → (Fin n → ℝ))
    (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (θ₀ : Fin p → ℝ) (domNorm : Seminorm ℝ (Fin p → ℝ))
    {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη0 : 0 ≤ η) (hη : η ≤ (β ^ 2)⁻¹)
    (h1 : Assump1 J θ₀ α)
    (h2 : Assump2 J domNorm θ₀ (5 * ‖WithLp.toLp 2 (y - f θ₀)‖ / α) α)
    (h3 : Assump3 J β)
    (hftc : ∀ θ θ' : Fin p → ℝ,
      f θ' - f θ =
        (Matrix.of fun i r ↦ ∫ t in (0 : ℝ)..1, J (θ + t • (θ' - θ)) i r) *ᵥ (θ' - θ))
    (hint : ∀ (θ θ' : Fin p → ℝ) (i : Fin n) (r : Fin p),
      IntervalIntegrable (fun t ↦ J (θ + t • (θ' - θ)) i r) volume 0 1)
    (τ : ℕ) :
    ‖WithLp.toLp 2 (y - f (gdIterate f J y η θ₀ τ))‖ ≤
        (1 - η * α ^ 2 / 4) ^ τ * ‖WithLp.toLp 2 (y - f θ₀)‖ ∧
      (α / 5) * domNorm (gdIterate f J y η θ₀ τ - θ₀) +
          ‖WithLp.toLp 2 (y - f (gdIterate f J y η θ₀ τ))‖ ≤
        ‖WithLp.toLp 2 (y - f θ₀)‖ := by
  have h2ab : 2 * α ≤ β := metathm_two_alpha_le_beta h1 h3
  have hηβ_sq : η * β ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right hη (sq_nonneg β)).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero 2 hβ.ne'))
  have hηβ_le_inv2a : η * β ≤ (2 * α)⁻¹ := by
    have hηβ1 : η * β ≤ β⁻¹ := le_of_mul_le_mul_right
      ((show η * β * β = η * β ^ 2 by ring).trans_le
        (hηβ_sq.trans_eq (inv_mul_cancel₀ hβ.ne').symm)) hβ
    exact hηβ1.trans ((inv_le_inv₀ hβ (mul_pos two_pos hα)).mpr h2ab)
  have hηβ_le : η * β ≤ 5 / α := by
    refine hηβ_le_inv2a.trans ?_
    rw [inv_eq_one_div, show (1 : ℝ) / (2 * α) = (1 / 2) / α by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hα.le
  have hrho0 : 0 ≤ 1 - η * α ^ 2 / 4 := by
    have h4a : 4 * α ^ 2 ≤ β ^ 2 := by
      have hsq : (2 * α) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) h2ab 2
      linarith only [hsq]
    have hηα := mul_le_mul_of_nonneg_left h4a hη0
    linarith only [hηα, hηβ_sq]
  have hnorm_symm : ∀ θ : Fin p → ℝ,
      ‖WithLp.toLp 2 (f θ - y)‖ = ‖WithLp.toLp 2 (y - f θ)‖ := fun θ ↦ by
    rw [show WithLp.toLp 2 (y - f θ) = -WithLp.toLp 2 (f θ - y) by ext i; simp [neg_sub],
      norm_neg]
  let R : ℝ := 5 * ‖WithLp.toLp 2 (y - f θ₀)‖ / α
  induction τ with
  | zero =>
    simp only [gdIterate_zero, sub_self, map_zero, mul_zero, zero_add, pow_zero, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ τ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    let θ := gdIterate f J y η θ₀ τ
    let θ' := gdIterate f J y η θ₀ (τ + 1)
    let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (f θ - y)
    let r' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (f θ' - y)
    let v : EuclideanSpace ℝ (Fin p) := (J θ)ᵀ.toEuclideanLin r
    have hr_norm : ‖r‖ = ‖WithLp.toLp 2 (y - f θ)‖ := hnorm_symm θ
    have hr'_norm : ‖r'‖ = ‖WithLp.toLp 2 (y - f θ')‖ := hnorm_symm θ'
    have hθ' : θ' = θ - η • v.ofLp := by
      change gdIterate f J y η θ₀ (τ + 1) = θ - η • v.ofLp
      rw [gdIterate_succ, gdStep_def]; rfl
    have hv_norm : ‖v‖ ≤ β * ‖r‖ := by
      calc ‖v‖ ≤ Matrix.spectralNorm (J θ)ᵀ * ‖r‖ :=
            Matrix.norm_toEuclideanLin_le_spectralNorm (J θ)ᵀ r
        _ = Matrix.spectralNorm (J θ) * ‖r‖ := by rw [Matrix.spectralNorm_transpose]
        _ ≤ β * ‖r‖ := mul_le_mul_of_nonneg_right (h3 θ) (norm_nonneg r)
    have hdom_θ : domNorm (θ - θ₀) ≤ (5 / α) * (‖WithLp.toLp 2 (y - f θ₀)‖ - ‖r‖) := by
      have h1' : (α / 5) * domNorm (θ - θ₀) ≤ ‖WithLp.toLp 2 (y - f θ₀)‖ - ‖r‖ := by
        linarith only [ih2, hr_norm]
      have hinv : (5 / α) * (α / 5) = 1 := by
        rw [div_mul_div_comm, mul_comm 5 α, div_self (mul_ne_zero hα.ne' (by norm_num))]
      calc domNorm (θ - θ₀) = ((5 / α) * (α / 5)) * domNorm (θ - θ₀) := by rw [hinv, one_mul]
        _ = (5 / α) * ((α / 5) * domNorm (θ - θ₀)) := mul_assoc _ _ _
        _ ≤ (5 / α) * (‖WithLp.toLp 2 (y - f θ₀)‖ - ‖r‖) :=
            mul_le_mul_of_nonneg_left h1' (by positivity)
    have hdom_θ_R : domNorm (θ - θ₀) ≤ R := by
      have hsub : ‖WithLp.toLp 2 (y - f θ₀)‖ - ‖r‖ ≤ ‖WithLp.toLp 2 (y - f θ₀)‖ :=
        sub_le_self _ (norm_nonneg r)
      exact (hdom_θ.trans (mul_le_mul_of_nonneg_left hsub (by positivity))).trans_eq
        (by dsimp only [R]; ring)
    have hdom_step : domNorm (θ' - θ₀) ≤ domNorm (θ - θ₀) + η * ‖v‖ := by
      rw [show θ' - θ₀ = (θ - θ₀) - η • v.ofLp by rw [hθ']; abel]
      refine (map_sub_le_add domNorm (θ - θ₀) (η • v.ofLp)).trans ?_
      rw [map_smul_eq_mul, Real.norm_of_nonneg hη0]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2.1 v.ofLp) hη0)
    have hdom_θ'_R : domNorm (θ' - θ₀) ≤ R := by
      calc domNorm (θ' - θ₀) ≤ domNorm (θ - θ₀) + η * ‖v‖ := hdom_step
        _ ≤ domNorm (θ - θ₀) + η * (β * ‖r‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hv_norm hη0)
        _ ≤ (5 / α) * (‖WithLp.toLp 2 (y - f θ₀)‖ - ‖r‖) + (5 / α) * ‖r‖ := by
            rw [← mul_assoc]
            exact add_le_add hdom_θ (mul_le_mul_of_nonneg_right hηβ_le (norm_nonneg r))
        _ = R := by dsimp only [R]; ring
    have hball_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        domNorm ((θ + t • (θ' - θ)) - θ₀) ≤ R := fun t ht ↦ by
      rw [show (θ + t • (θ' - θ)) - θ₀ = (1 - t) • (θ - θ₀) + t • (θ' - θ₀) by
        ext i; simp; ring]
      refine (map_add_le_add domNorm _ _).trans ?_
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1]
      calc (1 - t) * domNorm (θ - θ₀) + t * domNorm (θ' - θ₀)
          ≤ (1 - t) * R + t * R :=
            add_le_add (mul_le_mul_of_nonneg_left hdom_θ_R (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left hdom_θ'_R ht.1)
        _ = R := by ring
    let Javg : Matrix (Fin n) (Fin p) ℝ :=
      Matrix.of fun i k ↦ ∫ t in (0 : ℝ)..1, J (θ + t • (θ' - θ)) i k
    have hJavg_diff : Matrix.spectralNorm (Javg - J θ₀) ≤ α / 3 := by
      have heq : Javg - J θ₀ =
          Matrix.of fun i k ↦ ∫ t in (0 : ℝ)..1, (J (θ + t • (θ' - θ)) - J θ₀) i k := by
        ext i k; simp only [Javg, Matrix.sub_apply, Matrix.of_apply]
        rw [intervalIntegral.integral_sub (hint θ θ' i k) intervalIntegrable_const]; simp
      rw [heq]
      refine spectralNorm_integral_le (fun t ↦ J (θ + t • (θ' - θ)) - J θ₀)
        (fun i k ↦ (hint θ θ' i k).sub intervalIntegrable_const) (by positivity) fun t ht ↦ ?_
      rw [Matrix.spectralNorm_sub_rev]; exact h2.2 _ (hball_seg t ht)
    have hJavg_norm : Matrix.spectralNorm Javg ≤ β :=
      spectralNorm_integral_le (fun t ↦ J (θ + t • (θ' - θ))) (hint θ θ') hβ.le fun t _ ↦ h3 _
    have hr'_eq : r' = r - η • Javg.toEuclideanLin v := by
      have hftc_step : f θ' - f θ = Javg *ᵥ (θ' - θ) := hftc θ θ'
      have hdiff : f θ' - f θ = -(η • (Javg *ᵥ v.ofLp)) := by
        rw [hftc_step, show θ' - θ = -(η • v.ofLp) by rw [hθ']; abel, Matrix.mulVec_neg,
          Matrix.mulVec_smul]
      ext i
      have hi : f θ' i - f θ i = -(η * (Javg *ᵥ v.ofLp) i) := congrFun hdiff i
      change f θ' i - y i = r.ofLp i - η * (Javg.toEuclideanLin v).ofLp i
      rw [show f θ' i - y i = (f θ i - y i) + (f θ' i - f θ i) by ring, hi]
      simp [r, Matrix.toLpLin_apply, sub_eq_add_neg]
    let w : EuclideanSpace ℝ (Fin p) := Javgᵀ.toEuclideanLin r
    let z : EuclideanSpace ℝ (Fin p) := (J θ₀)ᵀ.toEuclideanLin r
    have hinner_wv : ⟪r, Javg.toEuclideanLin v⟫ = ⟪w, v⟫ := inner_toEuclideanLin_left Javg r v
    have hr'_sq_bound : ‖r'‖ ^ 2 ≤ ‖r‖ ^ 2 - η * (2 * ⟪w, v⟫ - ‖v‖ ^ 2) := by
      have hJv : ‖Javg.toEuclideanLin v‖ ^ 2 ≤ β ^ 2 * ‖v‖ ^ 2 := by
        have hn := Matrix.norm_toEuclideanLin_le_spectralNorm Javg v
        have hs := mul_le_mul_of_nonneg_right hJavg_norm (norm_nonneg v)
        calc ‖Javg.toEuclideanLin v‖ ^ 2 ≤ (β * ‖v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hn.trans hs) 2
          _ = β ^ 2 * ‖v‖ ^ 2 := by ring
      have hη2 : η ^ 2 * ‖Javg.toEuclideanLin v‖ ^ 2 ≤ η * ‖v‖ ^ 2 := by
        calc η ^ 2 * ‖Javg.toEuclideanLin v‖ ^ 2 ≤ η ^ 2 * (β ^ 2 * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hJv (sq_nonneg η)
          _ = η * ((η * β ^ 2) * ‖v‖ ^ 2) := by ring
          _ ≤ η * (1 * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηβ_sq (sq_nonneg _)) hη0
          _ = η * ‖v‖ ^ 2 := by ring
      rw [hr'_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη0,
        mul_pow, hinner_wv]
      linarith only [hη2]
    have hz_lb : 2 * α * ‖r‖ ≤ ‖z‖ :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg r)).trans (minRowSingVal_mul_norm_le (J θ₀) r)
    have he₁_ub : ‖v - z‖ ≤ (α / 3) * ‖r‖ := by
      rw [show v - z = (J θ - J θ₀)ᵀ.toEuclideanLin r by
        ext i; simp [v, z, Matrix.toLpLin_apply, Matrix.transpose_sub]]
      calc ‖(J θ - J θ₀)ᵀ.toEuclideanLin r‖
          ≤ Matrix.spectralNorm (J θ - J θ₀)ᵀ * ‖r‖ :=
            Matrix.norm_toEuclideanLin_le_spectralNorm _ r
        _ = Matrix.spectralNorm (J θ₀ - J θ) * ‖r‖ := by
            rw [Matrix.spectralNorm_transpose, Matrix.spectralNorm_sub_rev]
        _ ≤ (α / 3) * ‖r‖ := mul_le_mul_of_nonneg_right (h2.2 θ hdom_θ_R) (norm_nonneg r)
    have he₂_ub : ‖w - z‖ ≤ (α / 3) * ‖r‖ := by
      rw [show w - z = (Javg - J θ₀)ᵀ.toEuclideanLin r by
        ext i; simp [w, z, Matrix.toLpLin_apply, Matrix.transpose_sub]]
      calc ‖(Javg - J θ₀)ᵀ.toEuclideanLin r‖
          ≤ Matrix.spectralNorm (Javg - J θ₀)ᵀ * ‖r‖ :=
            Matrix.norm_toEuclideanLin_le_spectralNorm _ r
        _ = Matrix.spectralNorm (Javg - J θ₀) * ‖r‖ := by rw [Matrix.spectralNorm_transpose]
        _ ≤ (α / 3) * ‖r‖ := mul_le_mul_of_nonneg_right hJavg_diff (norm_nonneg r)
    obtain ⟨hlb_a, hlb_b⟩ := metathm_lower_bounds hα (norm_nonneg r) hz_lb he₁_ub he₂_ub
    rw [show z + (v - z) = v by abel, show z + (w - z) = w by abel] at hlb_a hlb_b
    have hr'_rate : ‖r'‖ ≤ (1 - η * α ^ 2 / 4) * ‖r‖ := by
      have hmul := mul_le_mul_of_nonneg_left hlb_a hη0
      have hstep1 : ‖r'‖ ^ 2 ≤ (1 - (7 / 3) * η * α ^ 2) * ‖r‖ ^ 2 := by
        linarith only [hr'_sq_bound, hmul]
      have hid : (1 - η * α ^ 2 / 4) ^ 2 = 1 - η * α ^ 2 / 2 + (η * α ^ 2) ^ 2 / 16 := by ring
      have hcoef : 1 - (7 / 3) * η * α ^ 2 ≤ (1 - η * α ^ 2 / 4) ^ 2 := by
        have hnn : 0 ≤ η * α ^ 2 := mul_nonneg hη0 (sq_nonneg α)
        have hsq : 0 ≤ (η * α ^ 2) ^ 2 := sq_nonneg _
        linarith only [hid, hnn, hsq]
      have hstep2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖r‖)
      have hsq_le : ‖r'‖ ^ 2 ≤ ((1 - η * α ^ 2 / 4) * ‖r‖) ^ 2 := by
        rw [mul_pow]; exact hstep1.trans hstep2
      exact (pow_le_pow_iff_left₀ (norm_nonneg r')
        (mul_nonneg hrho0 (norm_nonneg r)) two_ne_zero).mp hsq_le
    have hgoal1 : ‖WithLp.toLp 2 (y - f θ')‖ ≤
        (1 - η * α ^ 2 / 4) ^ (τ + 1) * ‖WithLp.toLp 2 (y - f θ₀)‖ := by
      rw [← hr'_norm, pow_succ']
      calc ‖r'‖ ≤ (1 - η * α ^ 2 / 4) * ‖r‖ := hr'_rate
        _ ≤ (1 - η * α ^ 2 / 4) * ((1 - η * α ^ 2 / 4) ^ τ * ‖WithLp.toLp 2 (y - f θ₀)‖) :=
            mul_le_mul_of_nonneg_left (hr_norm ▸ ih1) hrho0
        _ = (1 - η * α ^ 2 / 4) * (1 - η * α ^ 2 / 4) ^ τ * ‖WithLp.toLp 2 (y - f θ₀)‖ := by ring
    have hr_sub_nn : 0 ≤ ‖r‖ - (α / 5) * η * ‖v‖ := by
      have hcoef : (α / 5) * (2 * α)⁻¹ = (1 / 10 : ℝ) := by
        rw [mul_inv, show (α / 5) * (2⁻¹ * α⁻¹) = (α * α⁻¹) * (1 / 10) by ring,
          mul_inv_cancel₀ hα.ne', one_mul]
      have hstep : (α / 5) * η * ‖v‖ ≤ (1 / 10 : ℝ) * ‖r‖ := by
        calc (α / 5) * η * ‖v‖
            ≤ (α / 5) * η * (β * ‖r‖) := mul_le_mul_of_nonneg_left hv_norm (by positivity)
          _ = (α / 5) * (η * β) * ‖r‖ := by ring
          _ ≤ (α / 5) * (2 * α)⁻¹ * ‖r‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hηβ_le_inv2a (by positivity)) (norm_nonneg r)
          _ = (1 / 10 : ℝ) * ‖r‖ := by rw [hcoef]
      linarith only [hstep, norm_nonneg r]
    have hr'_decr : ‖r'‖ ≤ ‖r‖ - (α / 5) * η * ‖v‖ := by
      have hmul := mul_le_mul_of_nonneg_left hlb_b hη0
      have hsq_pos : 0 ≤ ((α / 5) * η * ‖v‖) ^ 2 := sq_nonneg _
      have hsub_sq : (‖r‖ - (α / 5) * η * ‖v‖) ^ 2 =
          ‖r‖ ^ 2 - η * ((2 * α / 5) * ‖r‖ * ‖v‖) + ((α / 5) * η * ‖v‖) ^ 2 := by ring
      have hsq_le : ‖r'‖ ^ 2 ≤ (‖r‖ - (α / 5) * η * ‖v‖) ^ 2 := by
        linarith only [hr'_sq_bound, hmul, hsq_pos, hsub_sq]
      exact (pow_le_pow_iff_left₀ (norm_nonneg r') hr_sub_nn two_ne_zero).mp hsq_le
    have hgoal2 : (α / 5) * domNorm (θ' - θ₀) + ‖WithLp.toLp 2 (y - f θ')‖ ≤
        ‖WithLp.toLp 2 (y - f θ₀)‖ := by
      rw [← hr'_norm]
      calc (α / 5) * domNorm (θ' - θ₀) + ‖r'‖
          ≤ (α / 5) * (domNorm (θ - θ₀) + η * ‖v‖) + (‖r‖ - (α / 5) * η * ‖v‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hdom_step (by positivity)) hr'_decr
        _ = (α / 5) * domNorm (θ - θ₀) + ‖r‖ := by ring
        _ ≤ ‖WithLp.toLp 2 (y - f θ₀)‖ := hr_norm ▸ ih2
    exact ⟨hgoal1, hgoal2⟩

/-- **Corollary `metathm_dip`**: unconditional specialization of `metathm` to the
single-hidden-layer ReLU DIP generator `dipOutput V z`, Jacobian `dipJacobian V z`, domain
seminorm `opVecNorm d k`, and matrix iterates `dipGdIterate V z y η W₀ τ`. -/
theorem metathm_dip {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ)
    {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη0 : 0 ≤ η) (hη : η ≤ (β ^ 2)⁻¹)
    (h1 : 2 * α ≤ minRowSingVal (dipJacobian V z W₀))
    (h2 : ∀ W : Matrix (Fin d) (Fin k) ℝ,
      Matrix.spectralNorm (W - W₀) ≤ 5 * ‖WithLp.toLp 2 (y - dipOutput V z W₀)‖ / α →
        Matrix.spectralNorm (dipJacobian V z W₀ - dipJacobian V z W) ≤ α / 3)
    (h3 : ∀ W : Matrix (Fin d) (Fin k) ℝ, Matrix.spectralNorm (dipJacobian V z W) ≤ β)
    (τ : ℕ) :
    ‖WithLp.toLp 2 (y - dipOutput V z (dipGdIterate V z y η W₀ τ))‖ ≤
        (1 - η * α ^ 2 / 4) ^ τ * ‖WithLp.toLp 2 (y - dipOutput V z W₀)‖ ∧
      (α / 5) * Matrix.spectralNorm (dipGdIterate V z y η W₀ τ - W₀) +
          ‖WithLp.toLp 2 (y - dipOutput V z (dipGdIterate V z y η W₀ τ))‖ ≤
        ‖WithLp.toLp 2 (y - dipOutput V z W₀)‖ := by
  let f : (Fin (d * k) → ℝ) → (Fin n → ℝ) := fun θ ↦ dipOutput V z (unvecMat θ)
  let J : (Fin (d * k) → ℝ) → Matrix (Fin n) (Fin (d * k)) ℝ :=
    fun θ ↦ dipJacobian V z (unvecMat θ)
  have hass1 : Assump1 J (vecMat W₀) α := by
    rw [assump1_iff]; dsimp only [J]; rw [unvecMat_vecMat]; exact h1
  have hass2 : Assump2 J (opVecNorm d k) (vecMat W₀)
      (5 * ‖WithLp.toLp 2 (y - f (vecMat W₀))‖ / α) α := by
    refine ⟨opVecNorm_le_euclidean, fun θ hθ ↦ ?_⟩
    dsimp only [J, f] at hθ ⊢; rw [unvecMat_vecMat] at hθ ⊢
    rw [opVecNorm_apply, unvecMat_sub, unvecMat_vecMat] at hθ
    exact h2 (unvecMat θ) hθ
  have hass3 : Assump3 J β := fun θ ↦ h3 (unvecMat θ)
  have hseg : ∀ (θ θ' : Fin (d * k) → ℝ) (t : ℝ),
      unvecMat (θ + t • (θ' - θ)) = unvecMat θ + t • (unvecMat θ' - unvecMat θ) := fun θ θ' t ↦ by
    rw [unvecMat_add, unvecMat_smul, unvecMat_sub]
  have hftc : ∀ θ θ' : Fin (d * k) → ℝ, f θ' - f θ =
      (Matrix.of fun i r ↦ ∫ t in (0 : ℝ)..1, J (θ + t • (θ' - θ)) i r) *ᵥ (θ' - θ) := by
    intro θ θ'; dsimp only [f, J]
    rw [dipOutput_sub_eq_integral_dipJacobian V z (unvecMat θ) (unvecMat θ'),
      show vecMat (unvecMat θ' - unvecMat θ) = θ' - θ by
        rw [vecMat_sub, vecMat_unvecMat, vecMat_unvecMat]]
    congr 1; ext i r; simp only [Matrix.of_apply]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [hseg θ θ' t]
  have hint : ∀ (θ θ' : Fin (d * k) → ℝ) (i : Fin n) (r : Fin (d * k)),
      IntervalIntegrable (fun t ↦ J (θ + t • (θ' - θ)) i r) volume 0 1 := by
    intro θ θ' i r
    rw [show (fun t : ℝ ↦ J (θ + t • (θ' - θ)) i r) =
        fun t : ℝ ↦ dipJacobian V z (unvecMat θ + t • (unvecMat θ' - unvecMat θ)) i r from
      funext fun t ↦ by dsimp only [J]; rw [hseg θ θ' t]]
    exact intervalIntegrable_dipJacobian_segment V z (unvecMat θ) (unvecMat θ') i r
  have hmain := metathm f J y (vecMat W₀) (opVecNorm d k) hα hβ hη0 hη hass1 hass2 hass3
    hftc hint τ
  have hiter : unvecMat (gdIterate f J y η (vecMat W₀) τ) = dipGdIterate V z y η W₀ τ := by
    rw [← vecMat_dipGdIterate V z y η W₀ τ, unvecMat_vecMat]
  have hnorm : opVecNorm d k (gdIterate f J y η (vecMat W₀) τ - vecMat W₀) =
      Matrix.spectralNorm (dipGdIterate V z y η W₀ τ - W₀) := by
    rw [opVecNorm_apply, unvecMat_sub, hiter, unvecMat_vecMat]
  dsimp only [f] at hmain; rw [unvecMat_vecMat, hiter, hnorm] at hmain; exact hmain

/-- Concrete non-vacuity instantiation of `metathm_dip` for `n = 1, d = 2, k = 1`: all
hypotheses hold simultaneously with non-zero initial residual `1`, giving geometric decay
`(63 / 64) ^ τ` for every gradient-descent iterate `τ`. -/
theorem metathm_dip_nonvacuous :
    ∃ (V : Matrix (Fin 1) (Fin 2) ℝ) (z : Fin 1 → ℝ) (y : Fin 1 → ℝ)
      (W₀ : Matrix (Fin 2) (Fin 1) ℝ) (α β η : ℝ),
      0 < α ∧ 0 < β ∧ 0 ≤ η ∧ η ≤ (β ^ 2)⁻¹ ∧
      ‖WithLp.toLp 2 (y - dipOutput V z W₀)‖ = 1 ∧
      2 * α ≤ minRowSingVal (dipJacobian V z W₀) ∧
      (∀ W : Matrix (Fin 2) (Fin 1) ℝ,
        Matrix.spectralNorm (W - W₀) ≤ 5 * ‖WithLp.toLp 2 (y - dipOutput V z W₀)‖ / α →
          Matrix.spectralNorm (dipJacobian V z W₀ - dipJacobian V z W) ≤ α / 3) ∧
      (∀ W : Matrix (Fin 2) (Fin 1) ℝ, Matrix.spectralNorm (dipJacobian V z W) ≤ β) ∧
      ∀ τ : ℕ, ‖WithLp.toLp 2 (y - dipOutput V z (dipGdIterate V z y η W₀ τ))‖ ≤
        (63 / 64 : ℝ) ^ τ := by
  let V : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let z : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 1 → ℝ := fun _ ↦ 39
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 20
  let α : ℝ := 1 / 2
  let β : ℝ := 2
  let η : ℝ := 1 / 4
  have hz_norm : ‖WithLp.toLp 2 z‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [z]
  have hW0z : ∀ ℓ : Fin 2, (W₀ *ᵥ z) ℓ = 20 := fun ℓ ↦ by simp [W₀, z, Matrix.mulVec, dotProduct]
  have hres0 : ‖WithLp.toLp 2 (y - dipOutput V z W₀)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [V, y, dipOutput_apply, hW0z,
      TauCeti.Probability.relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]
    norm_num
  have h1 : 2 * α ≤ minRowSingVal (dipJacobian V z W₀) := by
    rw [show 2 * α = (1 : ℝ) by norm_num]
    refine le_minRowSingVal_of_sq_le zero_lt_one (dipJacobian V z W₀) zero_le_one fun u ↦ ?_
    have hmul : dipJacobian V z W₀ * (dipJacobian V z W₀)ᵀ =
        Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ) := by
      rw [dipJacobian_mul_transpose]; ext i j
      simp [V, z, dotProduct, Matrix.mul_apply, hW0z, Fin.sum_univ_two]; norm_num
    rw [hmul, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    nlinarith [sq_nonneg (u.ofLp 0)]
  have h2 : ∀ W : Matrix (Fin 2) (Fin 1) ℝ,
      Matrix.spectralNorm (W - W₀) ≤ 5 * ‖WithLp.toLp 2 (y - dipOutput V z W₀)‖ / α →
        Matrix.spectralNorm (dipJacobian V z W₀ - dipJacobian V z W) ≤ α / 3 := by
    intro W hW; rw [hres0] at hW
    have hbound : ‖(W - W₀).toEuclideanLin (WithLp.toLp 2 z)‖ ≤ 10 := by
      calc ‖(W - W₀).toEuclideanLin (WithLp.toLp 2 z)‖
          ≤ Matrix.spectralNorm (W - W₀) * ‖WithLp.toLp 2 z‖ :=
            Matrix.norm_toEuclideanLin_le_spectralNorm (W - W₀) (WithLp.toLp 2 z)
        _ ≤ 10 * 1 := by
            rw [hz_norm]
            exact mul_le_mul_of_nonneg_right (hW.trans_eq (by norm_num [α])) zero_le_one
        _ = 10 := mul_one 10
    have hpos : ∀ ℓ : Fin 2, 0 ≤ (W *ᵥ z) ℓ := fun ℓ ↦ by
      have hcoord := (PiLp.norm_apply_le ((W - W₀).toEuclideanLin (WithLp.toLp 2 z)) ℓ).trans
        hbound
      simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply,
        Real.norm_eq_abs] at hcoord
      linarith [abs_le.mp hcoord, hW0z ℓ]
    have hJeq : dipJacobian V z W₀ - dipJacobian V z W = 0 := by
      ext i r; obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
      rw [Matrix.sub_apply, dipJacobian_apply, dipJacobian_apply, hW0z ℓ,
        reluDeriv_of_nonneg (by norm_num), reluDeriv_of_nonneg (hpos ℓ), sub_self]; rfl
    rw [hJeq, Matrix.spectralNorm_zero]; norm_num [α]
  have h3 : ∀ W : Matrix (Fin 2) (Fin 1) ℝ, Matrix.spectralNorm (dipJacobian V z W) ≤ β := by
    intro W
    have hV : Matrix.spectralNorm V ≤ 2 := by
      refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, V, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    calc Matrix.spectralNorm (dipJacobian V z W)
        ≤ ‖WithLp.toLp 2 z‖ * Matrix.spectralNorm V := dipJacobian_opNorm_le V z W
      _ ≤ 1 * 2 := by rw [hz_norm]; exact mul_le_mul_of_nonneg_left hV zero_le_one
      _ = β := by norm_num [β]
  refine ⟨V, z, y, W₀, α, β, η, by norm_num [α], by norm_num [β], by norm_num [η],
    by norm_num [β, η], hres0, h1, h2, h3, fun τ ↦ ?_⟩
  have hmain := (metathm_dip V z y W₀ (by norm_num [α] : 0 < α) (by norm_num [β] : 0 < β)
    (by norm_num [η] : 0 ≤ η) (by norm_num [β, η] : η ≤ (β ^ 2)⁻¹) h1 h2 h3 τ).1
  have hrate : (1 - η * α ^ 2 / 4 : ℝ) = 63 / 64 := by norm_num [α, η]
  rw [hres0, mul_one, hrate] at hmain; exact hmain

end MetaTheorem

end Papers.arxiv_1806_06438
