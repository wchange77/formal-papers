module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo D'Alberto, Ashish Siarasao, Elliott
   Delaye, Rajeev Patwari, "Ablation, Statistical Inference, and Validation for KV-Cache
   Compression", arXiv:2607.09683 (v1), https://arxiv.org/abs/2607.09683v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# TurboQuant Walsh–Hadamard Rotation, Beta Marginals, Scalar Lloyd-Max, and QJL Sketching

Formalizes the core mathematical components of TurboQuant (TQ) and Quantized Johnson–Lindenstrauss
(QJL) residual sketching from Paolo D'Alberto, Ashish Siarasao, Elliott Delaye, and Rajeev Patwari,
*"Ablation, Statistical Inference, and Validation for KV-Cache Compression"* (`arXiv:2607.09683v1`).

## Main declarations

- **Walsh–Hadamard transform and TurboQuant rotation**: `IsSignVec`, `signFlip`, `wht`, `tqRotate`,
  `tqUnrotate`, `wht_wht`, `tqRotate_tqRotate_inv`, `tqRotateIsometry`, norm and inner-product
  preservation.
- **Sphere Beta marginals and Rademacher moments**: `map_tqRotateIsometry_uniformSphereMeasure`,
  `hasLaw_tqRotate_uniformSphereMeasure`, `variance_centered_beta_sphere`,
  `integral_tqRotate_rademacher`, `integral_sq_tqRotate_rademacher`.
- **Scalar Lloyd-Max quantization**: `scalarLloydIndex`, `scalarLloydQuantize`,
  `sq_sub_scalarLloydQuantize_le`, `scalarLloydStep`, `scalarLloydEnergy`, `scalarLloydMSE`,
  `scalarLloyd_mse_step_le`, `scalarLloyd_mse_iterate_antitone`.
- **QJL residual sketch, Gaussian unbiasedness, and variance**: `tqQjlCorrection`, `sqQjlScore`,
  `qjlSingleEst`, `qjlAvgEst`, `inner_toLp_tqQjlCorrection_eq_qjlAvgEst`,
  `integrable_qjlSingleEst`, `integral_qjlSingleEst`, `integral_sq_qjlSingleEst`,
  `variance_qjlSingleEst`, `integral_qjlAvgEst`, `variance_qjlAvgEst`, `integral_sqQjlScore`,
  `variance_sqQjlScore`.
- **Erratum witnesses and intended-domain benchmarks**: `sqQjlScorePrinted`,
  `sqQjlScorePrinted_biased`, `sqQjlScorePrinted_shape_ne`, `sqQjlScorePrintedLiteral_biased`,
  `rademacher_qjlSingleEst_biased_fin_two`, `tqRotate_fin_four_witness`,
  `qjl_gaussian_fin_two_witness`, `scalarLloyd_fin_four_step_witness`.

## Source correspondence

Corresponds to `kvcache_compression_benchmark.tex`
(`arXiv:2607.09683v1`):

- Section 2 (Background, lines 177–185): randomized Walsh–Hadamard rotation
  $y = \mathrm{WHT}(k \odot s)/\sqrt{d}$, Beta$((d-1)/2, (d-1)/2)$ coordinate marginal on the
  unit sphere (`hasLaw_tqRotate_uniformSphereMeasure`, `variance_centered_beta_sphere`), scalar
  Lloyd-Max quantization (`scalarLloydQuantize`, `scalarLloydStep`, `scalarLloyd_mse_step_le`),
  and RHT QJL correction `tqQjlCorrection`.
- Section 2 (lines 218–222), Section 4 (Results I: TQ Ablation, lines 358–375), and Section 5
  (Results II: Statistical Validation, lines 436–450): QJL estimator `qjlSingleEst`, $m$-projection
  average `qjlAvgEst`, repaired asymmetric SQ-QJL estimator `sqQjlScore`, exact unbiasedness, and
  $\propto \|q\|^2 \|e\|^2 / m$ variance scaling (`variance_qjlAvgEst`, `variance_qjlAvgEst_le`).

## Formalization Notes

- **Section 2 (lines 177–180 of `arXiv:2607.09683v1`) — WHT Beta marginals**: The paper describes
  $y = \mathrm{WHT}(k \odot s)/\sqrt{d}$ as *"approximately $\mathrm{Beta}((d-1)/2,(d-1)/2)$
  distributed for any $k$ on the unit sphere."* For a fixed unit vector $k$, random Rademacher
  signs $s \in \{-1, +1\}^d$ induce a finitely supported law with exact mean `0` and second moment
  `1 / 2^j` (`integral_tqRotate_rademacher`, `integral_sq_tqRotate_rademacher_of_norm_eq_one`),
  while a uniform sphere vector $u$ under `tqRotate j s` has the exact centered Beta marginal
  (`hasLaw_tqRotate_coord_uniformSphereMeasure`, `variance_centered_beta_sphere`).
- **Section 2 (lines 219–222 of `arXiv:2607.09683v1`) — Asymmetric SQ-QJL formula**: The paper
  prints $\mathrm{score}(q, k) = \langle q_Z, z_k \rangle + \frac{\sqrt{\pi/2}}{m}\|e_z\|\,
  q_Z^\top S\,\mathrm{sign}(z_k - \hat{z}_k)^\top S$ with
  $S \in \{-1, +1\}^{m \times d_{\mathrm{eff}}}$.
  This printed expression exhibits three mathematical discrepancies:
  1. Using unquantized $z_k$ rather than quantized $\hat{z}_k$ in the leading term shifts the
     expectation to $2\langle q_Z, z_k\rangle - \langle q_Z, \hat{z}_k\rangle$ under standard
     Gaussian rows (`sqQjlScorePrinted_biased`), differing from $\langle q_Z, z_k\rangle$
     whenever $\langle q_Z, z_k - \hat{z}_k\rangle \neq 0$.
  2. For $q_Z \in \mathbb{R}^{d_{\mathrm{eff}}}$ and $S \in \mathbb{R}^{m \times d_{\mathrm{eff}}}$,
     right-multiplication $q_Z^\top S$ requires $m = d_{\mathrm{eff}}$
     (`sqQjlScorePrinted_shape_ne`),
     incompatible with $m = 64$, $d_{\mathrm{eff}} = 8$ (line 313); moreover, $\mathrm{sign}$
     must be applied to $S(z_k - \hat{z}_k)$ rather than to $z_k - \hat{z}_k$
     (`sqQjlScorePrintedLiteral_biased`).
  3. With finite-dimensional Rademacher entries $S \in \{-1, +1\}^{m \times d}$ and scaling
     $\sqrt{\pi/2}$, exact unbiasedness fails on coordinate vectors
     (`rademacher_qjlSingleEst_biased_fin_two` gives expectation $\sqrt{\pi/2} \neq 1$),
     whereas standard Gaussian projections yield exact unbiasedness in every dimension
     (`integral_qjlSingleEst`, `integral_sqQjlScore`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2607_09683

/-! ### 1. Walsh–Hadamard Transform and TurboQuant Rotation -/

section WalshHadamardAndRotation

/-- Predicate asserting that `s : Fin d → ℝ` is a `±1` sign vector. -/
@[nolint defsWithUnderscore] def IsSignVec {d : ℕ} (s : Fin d → ℝ) : Prop := ∀ i, s i = 1 ∨ s i = -1
lemma isSignVec_def {d : ℕ} (s : Fin d → ℝ) :
    IsSignVec s = (∀ i, s i = 1 ∨ s i = -1) := by rfl
@[simp, grind =]
lemma isSignVec_iff {d : ℕ} (s : Fin d → ℝ) :
    IsSignVec s ↔ ∀ i, s i = 1 ∨ s i = -1 := by rfl

/-- Every entry of a sign vector squares to `1`. -/
lemma IsSignVec.sq_eq_one {d : ℕ} {s : Fin d → ℝ} (hs : IsSignVec s) (i : Fin d) :
    s i ^ 2 = 1 := by
  rcases hs i with h | h <;> simp [h]

/-- Multiplying an entry of a sign vector by itself gives `1`. -/
lemma IsSignVec.mul_self {d : ℕ} {s : Fin d → ℝ} (hs : IsSignVec s) (i : Fin d) :
    s i * s i = 1 := by
  simpa only [sq] using hs.sq_eq_one i

/-- Every entry of a sign vector has absolute value `1`. -/
lemma IsSignVec.abs_eq_one {d : ℕ} {s : Fin d → ℝ} (hs : IsSignVec s) (i : Fin d) : |s i| = 1 := by
  rcases hs i with h | h <;> simp [h]

/-- The all-ones vector is a sign vector. -/
lemma isSignVec_const_one (d : ℕ) : IsSignVec (fun _ : Fin d ↦ (1 : ℝ)) := fun _ ↦ Or.inl rfl

/-- Coordinatewise Hadamard product `k ⊙ s` flipping signs of `k` according to `s`. -/
@[nolint defsWithUnderscore] def signFlip {d : ℕ} (s k : Fin d → ℝ) : Fin d → ℝ := fun i ↦ s i * k i
lemma signFlip_def {d : ℕ} (s k : Fin d → ℝ) : signFlip s k = fun i ↦ s i * k i := by rfl
@[simp, grind =]
lemma signFlip_apply {d : ℕ} (s k : Fin d → ℝ) (i : Fin d) : signFlip s k i = s i * k i := by rfl

lemma signFlip_comm {d : ℕ} (s k : Fin d → ℝ) : signFlip s k = signFlip k s := by
  ext i; exact mul_comm (s i) (k i)
lemma signFlip_add {d : ℕ} (s x y : Fin d → ℝ) :
    signFlip s (x + y) = signFlip s x + signFlip s y := by ext i; simp [mul_add]
lemma signFlip_sub {d : ℕ} (s x y : Fin d → ℝ) :
    signFlip s (x - y) = signFlip s x - signFlip s y := by ext i; simp [mul_sub]
lemma signFlip_smul {d : ℕ} (s : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    signFlip s (c • x) = c • signFlip s x := by
  ext i; simp only [signFlip_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma signFlip_zero_right {d : ℕ} (s : Fin d → ℝ) : signFlip s 0 = 0 := by ext i; simp

/-- Applying a `±1` sign flip twice recovers the original vector. -/
lemma IsSignVec.signFlip_signFlip {d : ℕ} {s : Fin d → ℝ} (hs : IsSignVec s) (k : Fin d → ℝ) :
    signFlip s (signFlip s k) = k := by
  ext i; simp only [signFlip_apply, ← mul_assoc, hs.mul_self i, one_mul]

/-- A `±1` sign flip preserves the Euclidean inner product. -/
theorem IsSignVec.inner_toLp_signFlip {d : ℕ} {s : Fin d → ℝ} (hs : IsSignVec s) (q k : Fin d → ℝ) :
    ⟪WithLp.toLp 2 (signFlip s q), WithLp.toLp 2 (signFlip s k)⟫_ℝ =
      ⟪WithLp.toLp 2 q, WithLp.toLp 2 k⟫_ℝ := by
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, signFlip_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc s i * k i * (s i * q i) = (s i * s i) * (k i * q i) := by ring
    _ = k i * q i := by rw [hs.mul_self i, one_mul]

/-- A `±1` sign flip preserves the Euclidean norm. -/
theorem IsSignVec.norm_toLp_signFlip {d : ℕ} {s : Fin d → ℝ} (hs : IsSignVec s) (k : Fin d → ℝ) :
    ‖WithLp.toLp 2 (signFlip s k)‖ = ‖WithLp.toLp 2 k‖ := by
  have hsq : ‖WithLp.toLp 2 (signFlip s k)‖ ^ 2 = ‖WithLp.toLp 2 k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hs.inner_toLp_signFlip k k, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 (signFlip s k)), norm_nonneg (WithLp.toLp 2 k), hsq]

/-- Unnormalized Sylvester Walsh–Hadamard transform `H_j *ᵥ v` of order `2 ^ j`. -/
@[nolint defsWithUnderscore]
def wht (j : ℕ) (v : Fin (2 ^ j) → ℝ) : Fin (2 ^ j) → ℝ := (Matrix.sylvesterMatrix j) *ᵥ v
lemma wht_def (j : ℕ) (v : Fin (2 ^ j) → ℝ) : wht j v = (Matrix.sylvesterMatrix j) *ᵥ v := by rfl
@[simp, grind =]
lemma wht_apply (j : ℕ) (v : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    wht j v i = ((Matrix.sylvesterMatrix j) *ᵥ v) i := by rfl

lemma wht_add (j : ℕ) (u v : Fin (2 ^ j) → ℝ) : wht j (u + v) = wht j u + wht j v := by
  simp [wht, Matrix.mulVec_add]
lemma wht_sub (j : ℕ) (u v : Fin (2 ^ j) → ℝ) : wht j (u - v) = wht j u - wht j v := by
  simp [wht, Matrix.mulVec_sub]
lemma wht_smul (j : ℕ) (c : ℝ) (v : Fin (2 ^ j) → ℝ) : wht j (c • v) = c • wht j v := by
  simp [wht, Matrix.mulVec_smul]
@[simp] lemma wht_zero (j : ℕ) : wht j 0 = 0 := by simp [wht]

/-- Symmetry self-adjointness of `wht` under the standard dot product. -/
lemma dotProduct_wht_left (j : ℕ) (q k : Fin (2 ^ j) → ℝ) : wht j q ⬝ᵥ k = q ⬝ᵥ wht j k := by
  rw [wht, wht, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (Matrix.isSymm_sylvesterMatrix j).eq]

/-- Involution scaling of the Sylvester Walsh–Hadamard transform: `wht j (wht j v) = 2^j • v`. -/
theorem wht_wht (j : ℕ) (v : Fin (2 ^ j) → ℝ) : wht j (wht j v) = ((2 ^ j : ℕ) : ℝ) • v := by
  rw [wht, wht, Matrix.mulVec_mulVec, Matrix.sylvesterMatrix_mul_self, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- The unnormalized WHT scales the Euclidean inner product by `2 ^ j`. -/
theorem inner_toLp_wht (j : ℕ) (q k : Fin (2 ^ j) → ℝ) :
    ⟪WithLp.toLp 2 (wht j q), WithLp.toLp 2 (wht j k)⟫_ℝ =
      ((2 ^ j : ℕ) : ℝ) * ⟪WithLp.toLp 2 q, WithLp.toLp 2 k⟫_ℝ := by
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [dotProduct_comm, dotProduct_wht_left, wht_wht, dotProduct_smul, smul_eq_mul, dotProduct_comm]

/-- The unnormalized WHT scales squared Euclidean norm by `2 ^ j`. -/
theorem norm_sq_toLp_wht (j : ℕ) (k : Fin (2 ^ j) → ℝ) :
    ‖WithLp.toLp 2 (wht j k)‖ ^ 2 = ((2 ^ j : ℕ) : ℝ) * ‖WithLp.toLp 2 k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_wht, real_inner_self_eq_norm_sq]

/-- Orthonormal randomized TurboQuant rotation `y = WHT(k ⊙ s) / √(2^j)`. -/
@[nolint defsWithUnderscore] def tqRotate (j : ℕ) (s k : Fin (2 ^ j) → ℝ) : Fin (2 ^ j) → ℝ :=
  (1 / √((2 ^ j : ℕ) : ℝ)) • wht j (signFlip s k)
lemma tqRotate_def (j : ℕ) (s k : Fin (2 ^ j) → ℝ) :
    tqRotate j s k = (1 / √((2 ^ j : ℕ) : ℝ)) • wht j (signFlip s k) := by rfl
@[simp, grind =]
lemma tqRotate_apply (j : ℕ) (s k : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    tqRotate j s k i = (1 / √((2 ^ j : ℕ) : ℝ)) * wht j (signFlip s k) i := by rfl

lemma tqRotate_add (j : ℕ) (s x y : Fin (2 ^ j) → ℝ) :
    tqRotate j s (x + y) = tqRotate j s x + tqRotate j s y := by
  simp only [tqRotate, signFlip_add, wht_add, smul_add]
lemma tqRotate_sub (j : ℕ) (s x y : Fin (2 ^ j) → ℝ) :
    tqRotate j s (x - y) = tqRotate j s x - tqRotate j s y := by
  simp only [tqRotate, signFlip_sub, wht_sub, smul_sub]
lemma tqRotate_smul (j : ℕ) (s : Fin (2 ^ j) → ℝ) (c : ℝ) (k : Fin (2 ^ j) → ℝ) :
    tqRotate j s (c • k) = c • tqRotate j s k := by
  rw [tqRotate, signFlip_smul, wht_smul, smul_comm, tqRotate]
@[simp] lemma tqRotate_zero (j : ℕ) (s : Fin (2 ^ j) → ℝ) : tqRotate j s 0 = 0 := by
  simp [tqRotate, signFlip_zero_right]

/-- Inverse TurboQuant rotation `s ⊙ (WHT(y) / √(2^j))`. -/
@[nolint defsWithUnderscore] def tqUnrotate (j : ℕ) (s y : Fin (2 ^ j) → ℝ) : Fin (2 ^ j) → ℝ :=
  signFlip s ((1 / √((2 ^ j : ℕ) : ℝ)) • wht j y)
lemma tqUnrotate_def (j : ℕ) (s y : Fin (2 ^ j) → ℝ) :
    tqUnrotate j s y = signFlip s ((1 / √((2 ^ j : ℕ) : ℝ)) • wht j y) := by rfl
@[simp, grind =]
lemma tqUnrotate_apply (j : ℕ) (s y : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    tqUnrotate j s y i = s i * ((1 / √((2 ^ j : ℕ) : ℝ)) * wht j y i) := by rfl

private lemma tq_inv_scale (j : ℕ) (v : Fin (2 ^ j) → ℝ) :
    (1 / √((2 ^ j : ℕ) : ℝ)) • wht j ((1 / √((2 ^ j : ℕ) : ℝ)) • wht j v) = v := by
  have hd : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
  have hsq : √((2 ^ j : ℕ) : ℝ) * √((2 ^ j : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [wht_smul, wht_wht, smul_smul, smul_smul, mul_assoc]
  have hc : (1 / √((2 ^ j : ℕ) : ℝ)) * ((1 / √((2 ^ j : ℕ) : ℝ)) * ((2 ^ j : ℕ) : ℝ)) = 1 := by
    calc _ = ((2 ^ j : ℕ) : ℝ) / (√((2 ^ j : ℕ) : ℝ) * √((2 ^ j : ℕ) : ℝ)) := by ring
      _ = 1 := by rw [hsq, div_self hd]
  rw [hc, one_smul]

/-- Left inversion of `tqRotate` by `signFlip` and `tqRotate`. -/
theorem tqRotate_tqRotate_inv {j : ℕ} {s : Fin (2 ^ j) → ℝ} (hs : IsSignVec s)
    (k : Fin (2 ^ j) → ℝ) : signFlip s (tqRotate j s (signFlip s (tqRotate j s k))) = k := by
  rw [tqRotate, tqRotate, hs.signFlip_signFlip, tq_inv_scale, hs.signFlip_signFlip]

/-- Exact left inverse identity `tqUnrotate j s (tqRotate j s k) = k`. -/
theorem IsSignVec.tqUnrotate_tqRotate {j : ℕ} {s : Fin (2 ^ j) → ℝ} (hs : IsSignVec s)
    (k : Fin (2 ^ j) → ℝ) : tqUnrotate j s (tqRotate j s k) = k := by
  rw [tqUnrotate, tqRotate, tq_inv_scale, hs.signFlip_signFlip]

/-- Exact right inverse identity `tqRotate j s (tqUnrotate j s y) = y`. -/
theorem IsSignVec.tqRotate_tqUnrotate {j : ℕ} {s : Fin (2 ^ j) → ℝ} (hs : IsSignVec s)
    (y : Fin (2 ^ j) → ℝ) : tqRotate j s (tqUnrotate j s y) = y := by
  rw [tqRotate, tqUnrotate, hs.signFlip_signFlip, tq_inv_scale]

/-- For every `±1` sign vector `s`, `tqRotate j s` preserves the Euclidean inner product. -/
theorem IsSignVec.inner_toLp_tqRotate {j : ℕ} {s : Fin (2 ^ j) → ℝ} (hs : IsSignVec s)
    (q k : Fin (2 ^ j) → ℝ) :
    ⟪WithLp.toLp 2 (tqRotate j s q), WithLp.toLp 2 (tqRotate j s k)⟫_ℝ =
      ⟪WithLp.toLp 2 q, WithLp.toLp 2 k⟫_ℝ := by
  have hq : WithLp.toLp 2 (tqRotate j s q) =
      (1 / √((2 ^ j : ℕ) : ℝ)) • WithLp.toLp 2 (wht j (signFlip s q)) := by rfl
  have hk : WithLp.toLp 2 (tqRotate j s k) =
      (1 / √((2 ^ j : ℕ) : ℝ)) • WithLp.toLp 2 (wht j (signFlip s k)) := by rfl
  rw [hq, hk, real_inner_smul_left, real_inner_smul_right, inner_toLp_wht, hs.inner_toLp_signFlip]
  have hd : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
  have hsq : √((2 ^ j : ℕ) : ℝ) * √((2 ^ j : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (1 / √((2 ^ j : ℕ) : ℝ)) *
        ((1 / √((2 ^ j : ℕ) : ℝ)) * (((2 ^ j : ℕ) : ℝ) * ⟪WithLp.toLp 2 q, WithLp.toLp 2 k⟫_ℝ))
      = (((2 ^ j : ℕ) : ℝ) / (√((2 ^ j : ℕ) : ℝ) * √((2 ^ j : ℕ) : ℝ))) *
          ⟪WithLp.toLp 2 q, WithLp.toLp 2 k⟫_ℝ := by ring
    _ = ⟪WithLp.toLp 2 q, WithLp.toLp 2 k⟫_ℝ := by rw [hsq, div_self hd, one_mul]

/-- For every `±1` sign vector `s`, `tqRotate j s` preserves the Euclidean norm. -/
theorem IsSignVec.norm_toLp_tqRotate {j : ℕ} {s : Fin (2 ^ j) → ℝ} (hs : IsSignVec s)
    (k : Fin (2 ^ j) → ℝ) : ‖WithLp.toLp 2 (tqRotate j s k)‖ = ‖WithLp.toLp 2 k‖ := by
  have hsq : ‖WithLp.toLp 2 (tqRotate j s k)‖ ^ 2 = ‖WithLp.toLp 2 k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hs.inner_toLp_tqRotate k k, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 (tqRotate j s k)), norm_nonneg (WithLp.toLp 2 k), hsq]

/-- Linear isometric equivalence on `EuclideanSpace ℝ (Fin (2 ^ j))` induced by `tqRotate j s`
for any `±1` sign vector `s`. -/
@[nolint defsWithUnderscore] def tqRotateIsometry (j : ℕ) {s : Fin (2 ^ j) → ℝ} (hs : IsSignVec s) :
    EuclideanSpace ℝ (Fin (2 ^ j)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ j)) where
  toFun k := WithLp.toLp 2 (tqRotate j s k.ofLp)
  invFun y := WithLp.toLp 2 (tqUnrotate j s y.ofLp)
  map_add' x y := by ext i; exact congrFun (tqRotate_add j s x.ofLp y.ofLp) i
  map_smul' c x := by ext i; exact congrFun (tqRotate_smul j s c x.ofLp) i
  left_inv k := by ext i; exact congrFun (hs.tqUnrotate_tqRotate k.ofLp) i
  right_inv y := by ext i; exact congrFun (hs.tqRotate_tqUnrotate y.ofLp) i
  norm_map' k := hs.norm_toLp_tqRotate k.ofLp

@[simp]
lemma tqRotateIsometry_apply (j : ℕ) {s : Fin (2 ^ j) → ℝ} (hs : IsSignVec s)
    (k : EuclideanSpace ℝ (Fin (2 ^ j))) :
    tqRotateIsometry j hs k = WithLp.toLp 2 (tqRotate j s k.ofLp) := by rfl

@[simp]
lemma tqRotateIsometry_symm_apply (j : ℕ) {s : Fin (2 ^ j) → ℝ} (hs : IsSignVec s)
    (y : EuclideanSpace ℝ (Fin (2 ^ j))) :
    (tqRotateIsometry j hs).symm y = WithLp.toLp 2 (tqUnrotate j s y.ofLp) := by rfl

end WalshHadamardAndRotation

/-! ### 2. Beta Marginals on the Sphere and Rademacher Coordinate Moments -/

section BetaMarginalsAndRademacher

/-- Pushing the uniform sphere measure forward along `tqRotateIsometry j hs` preserves the
uniform sphere measure. -/
theorem map_tqRotateIsometry_uniformSphereMeasure (j : ℕ) {s : Fin (2 ^ j) → ℝ}
    (hs : IsSignVec s) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 ^ j)))).map
        (Subtype.map (tqRotateIsometry j hs) fun x hx ↦ by
          simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using hx) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 ^ j))) :=
  (tqRotateIsometry j hs).map_uniformSphereMeasure

/-- For `1 ≤ j` and any `±1` sign vector `s`, pushing a uniform random unit vector `u` through
`tqRotate j s` yields rescaled coordinates `(y i + 1) / 2` distributed identically as
`Beta((2^j - 1)/2, (2^j - 1)/2)`. -/
theorem hasLaw_tqRotate_uniformSphereMeasure {j : ℕ} (hj : 1 ≤ j) {s : Fin (2 ^ j) → ℝ}
    (hs : IsSignVec s) (i : Fin (2 ^ j)) :
    HasLaw
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ j))) 1 ↦
        (tqRotate j s u.1.ofLp i + 1) / 2)
      (betaMeasure (((2 ^ j : ℝ) - 1) / 2) (((2 ^ j : ℝ) - 1) / 2))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 ^ j)))) := by
  have htwo : 2 ≤ 2 ^ j := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
  let _ : Nontrivial (Fin (2 ^ j)) := Fin.nontrivial_iff_two_le.mpr htwo
  let rotSphere :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ j))) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ j))) 1 :=
    Subtype.map (tqRotateIsometry j hs) fun x hx ↦ by
      simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  have hrotLaw :
      HasLaw rotSphere
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 ^ j))))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 ^ j)))) :=
    ⟨(tqRotateIsometry j hs).continuous.measurable.subtype_map _ |>.aemeasurable,
      map_tqRotateIsometry_uniformSphereMeasure j hs⟩
  simpa only [rotSphere, Subtype.map_coe, tqRotateIsometry_apply, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using hrotLaw.add_one_div_two_eval_uniformSphereMeasure i

/-- For `1 ≤ j` and any `±1` sign vector `s`, each coordinate `tqRotate j s u i` of a uniform
unit vector `u` has the centered symmetric Beta law on `(-1, 1)`. -/
theorem hasLaw_tqRotate_coord_uniformSphereMeasure {j : ℕ} (hj : 1 ≤ j) {s : Fin (2 ^ j) → ℝ}
    (hs : IsSignVec s) (i : Fin (2 ^ j)) :
    HasLaw
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ j))) 1 ↦ tqRotate j s u.1.ofLp i)
      ((betaMeasure (((2 ^ j : ℝ) - 1) / 2) (((2 ^ j : ℝ) - 1) / 2)).map fun x ↦ -1 + 2 * x)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 ^ j)))) := by
  have hbeta := hasLaw_tqRotate_uniformSphereMeasure hj hs i
  have haff : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ j))) 1 ↦
      tqRotate j s u.1.ofLp i) =
      (fun x : ℝ ↦ -1 + 2 * x) ∘
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ j))) 1 ↦
          (tqRotate j s u.1.ofLp i + 1) / 2 := by
    ext u; simp only [Function.comp_apply]; ring
  rw [haff]
  exact ⟨(measurable_const.add (measurable_const.mul measurable_id)).aemeasurable.comp_aemeasurable
    hbeta.aemeasurable, by rw [← AEMeasurable.map_map_of_aemeasurable
      (by fun_prop) hbeta.aemeasurable, hbeta.map_eq]⟩

/-- For `2 ≤ d`, the centered symmetric Beta law on `(-1, 1)` with shape `(d - 1) / 2` has mean
`0` and variance `1 / d`. -/
theorem variance_centered_beta_sphere {d : ℕ} (hd : 2 ≤ d) :
    let ν : Measure ℝ :=
      (betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x)
    (∫ y, y ∂ν = 0) ∧ (Var[id; ν] = 1 / (d : ℝ)) := by
  intro ν
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdgt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hd
  have ha : 0 < a := by dsimp only [a]; linarith
  let _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have hint_id : Integrable (fun x : ℝ ↦ x) (betaMeasure a a) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure ha ha 1
  have hmean : ∫ y, y ∂ν = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop),
      integral_add (integrable_const (-1 : ℝ)) (hint_id.const_mul 2), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      TauCeti.Probability.integral_id_betaMeasure ha ha]
    have ha2 : a + a ≠ 0 := by positivity
    field_simp; ring
  have hvar : Var[id; ν] = 1 / (d : ℝ) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ 2 * id x) (betaMeasure a a) := by fun_prop
    rw [variance_id_map (by fun_prop)]
    change Var[fun x ↦ -1 + 2 * id x; betaMeasure a a] = 1 / (d : ℝ)
    rw [variance_const_add hmeas (-1 : ℝ), variance_const_mul 2 id (betaMeasure a a),
      TauCeti.Probability.variance_id_betaMeasure ha ha]
    have haa1 : a + a + 1 = (d : ℝ) := by dsimp only [a]; ring
    have ha2 : a + a = 2 * a := by ring
    rw [haa1, ha2]; field_simp [ha.ne', hdpos.ne']
  exact ⟨hmean, hvar⟩

private lemma integral_eval_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) (f : α → ℝ)
    (hf : AEStronglyMeasurable f (μ i)) :
    ∫ x, f (x i) ∂Measure.pi μ = ∫ y, f y ∂μ i := by
  have hmp := MeasureTheory.measurePreserving_eval μ i
  have h := integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hf)
  rw [hmp.map_eq] at h
  exact h.symm

private abbrev radPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)

private lemma integrable_eval_radPi {d : ℕ} (l : Fin d) :
    Integrable (fun s : Fin d → ℝ ↦ s l) (radPi d) := by
  dsimp only [radPi]
  simpa only [Function.comp_def] using
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) l).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_rademacherMeasure (fun x : ℝ ↦ x))

private lemma integral_eval_radPi {d : ℕ} (l : Fin d) :
    ∫ s : Fin d → ℝ, s l ∂(radPi d) = 0 :=
  (integral_eval_pi _ l id aestronglyMeasurable_id).trans
    TauCeti.Probability.integral_id_rademacherMeasure

private lemma integrable_eval_mul_eval_radPi {d : ℕ} (l₁ l₂ : Fin d) :
    Integrable (fun s : Fin d → ℝ ↦ s l₁ * s l₂) (radPi d) := by
  by_cases h : l₁ = l₂
  · subst h; dsimp only [radPi]
    simpa only [Function.comp_def, ← sq] using
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) l₁).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  · have hind : (fun s : Fin d → ℝ ↦ s l₁) ⟂ᵢ[radPi d] (fun s : Fin d → ℝ ↦ s l₂) :=
      (ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id).indepFun h
    exact hind.integrable_mul (integrable_eval_radPi l₁) (integrable_eval_radPi l₂)

private lemma integral_eval_mul_eval_radPi {d : ℕ} (l₁ l₂ : Fin d) :
    ∫ s : Fin d → ℝ, s l₁ * s l₂ ∂(radPi d) = if l₁ = l₂ then 1 else 0 := by
  split_ifs with h
  · subst h
    have heq : (fun s : Fin d → ℝ ↦ s l₁ * s l₁) = fun s ↦ (fun x : ℝ ↦ x ^ 2) (s l₁) := by
      ext s; simp [sq]
    rw [heq]
    have h2 : ∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by
      simpa only [pow_two, show Even 2 from by decide, ite_true] using
        TauCeti.Probability.integral_pow_rademacherMeasure 2
    exact (integral_eval_pi _ l₁ (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2).aestronglyMeasurable).trans h2
  · have hind : (fun s : Fin d → ℝ ↦ s l₁) ⟂ᵢ[radPi d] (fun s : Fin d → ℝ ↦ s l₂) :=
      (ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id).indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply l₁).aestronglyMeasurable
      (measurable_pi_apply l₂).aestronglyMeasurable,
      integral_eval_radPi l₁, integral_eval_radPi l₂, mul_zero]

private lemma tqRotate_coord_eq_sum (j : ℕ) (s k : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    tqRotate j s k i =
      ∑ l : Fin (2 ^ j), ((1 / √((2 ^ j : ℕ) : ℝ)) * Matrix.sylvesterMatrix j i l * k l) * s l := by
  simp only [tqRotate_apply, wht_apply, Matrix.mulVec, dotProduct, signFlip_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; ring

/-- Almost every sample from the product Rademacher measure is a `±1` sign vector. -/
theorem ae_isSignVec_pi_rademacher (d : ℕ) :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure), IsSignVec s := by
  simp_rw [isSignVec_def, ae_all_iff]
  intro i
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) i).map_eq

/-- Integrability of each rotated coordinate under product Rademacher signs. -/
theorem integrable_tqRotate_rademacher (j : ℕ) (k : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    Integrable (fun s ↦ tqRotate j s k i)
      (Measure.pi fun _ : Fin (2 ^ j) ↦ TauCeti.Probability.rademacherMeasure) := by
  simp_rw [tqRotate_coord_eq_sum]
  exact integrable_finsetSum _ fun l _ ↦ (integrable_eval_radPi l).const_mul _

/-- Every rotated coordinate has exact mean `0` under independent Rademacher signs `s`. -/
theorem integral_tqRotate_rademacher (j : ℕ) (k : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    ∫ s, tqRotate j s k i
        ∂(Measure.pi fun _ : Fin (2 ^ j) ↦ TauCeti.Probability.rademacherMeasure) = 0 := by
  simp_rw [tqRotate_coord_eq_sum]
  rw [integral_finsetSum _ fun l _ ↦ (integrable_eval_radPi l).const_mul _]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [integral_const_mul, integral_eval_radPi l, mul_zero]

/-- Integrability of the squared rotated coordinate under product Rademacher signs. -/
theorem integrable_sq_tqRotate_rademacher (j : ℕ) (k : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    Integrable (fun s ↦ (tqRotate j s k i) ^ 2)
      (Measure.pi fun _ : Fin (2 ^ j) ↦ TauCeti.Probability.rademacherMeasure) := by
  have hexpand : (fun s : Fin (2 ^ j) → ℝ ↦ (tqRotate j s k i) ^ 2) =
      fun s ↦ ∑ l₁ : Fin (2 ^ j), ∑ l₂ : Fin (2 ^ j),
        (((1 / √((2 ^ j : ℕ) : ℝ)) * Matrix.sylvesterMatrix j i l₁ * k l₁) *
          ((1 / √((2 ^ j : ℕ) : ℝ)) * Matrix.sylvesterMatrix j i l₂ * k l₂)) *
            (s l₁ * s l₂) := by
    ext s; rw [tqRotate_coord_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_; ring
  rw [hexpand]
  exact integrable_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦
    (integrable_eval_mul_eval_radPi l₁ l₂).const_mul _

/-- Under independent Rademacher signs `s`, the second moment of every rotated coordinate equals
`‖k‖² / 2^j`, matching the `1 / d` variance of the sphere Beta marginal when `‖k‖ = 1`. -/
theorem integral_sq_tqRotate_rademacher (j : ℕ) (k : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    ∫ s, (tqRotate j s k i) ^ 2
        ∂(Measure.pi fun _ : Fin (2 ^ j) ↦ TauCeti.Probability.rademacherMeasure) =
      ‖WithLp.toLp 2 k‖ ^ 2 / ((2 ^ j : ℕ) : ℝ) := by
  let c : Fin (2 ^ j) → ℝ := fun l ↦
    (1 / √((2 ^ j : ℕ) : ℝ)) * Matrix.sylvesterMatrix j i l * k l
  have hexpand : (fun s : Fin (2 ^ j) → ℝ ↦ (tqRotate j s k i) ^ 2) =
      fun s ↦ ∑ l₁ : Fin (2 ^ j), ∑ l₂ : Fin (2 ^ j), (c l₁ * c l₂) * (s l₁ * s l₂) := by
    ext s; rw [tqRotate_coord_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    dsimp only [c]; ring
  rw [hexpand, integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦
    (integrable_eval_mul_eval_radPi l₁ l₂).const_mul _]
  have hsum : (∑ l₁ : Fin (2 ^ j), ∫ s : Fin (2 ^ j) → ℝ,
      ∑ l₂ : Fin (2 ^ j), (c l₁ * c l₂) * (s l₁ * s l₂) ∂(radPi (2 ^ j))) =
      ∑ l₁ : Fin (2 ^ j), (c l₁) ^ 2 := by
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [integral_finsetSum _ fun l₂ _ ↦ (integrable_eval_mul_eval_radPi l₁ l₂).const_mul _]
    simp_rw [integral_const_mul, integral_eval_mul_eval_radPi]; simp [sq]
  rw [hsum]
  have hsq_sqrt : (√((2 ^ j : ℕ) : ℝ)) ^ 2 = ((2 ^ j : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hterm : ∀ l : Fin (2 ^ j), c l ^ 2 = k l ^ 2 / ((2 ^ j : ℕ) : ℝ) := fun l ↦ by
    dsimp only [c]
    rw [mul_pow, mul_pow, Matrix.sylvesterMatrix_sq_entry, one_div_pow, hsq_sqrt]; ring
  simp_rw [hterm, ← Finset.sum_div, EuclideanSpace.real_norm_sq_eq]

/-- For unit-norm vectors `‖k‖ = 1`, each rotated coordinate under Rademacher signs has second
moment `1 / 2^j`, matching the variance of the centered sphere Beta marginal. -/
theorem integral_sq_tqRotate_rademacher_of_norm_eq_one (j : ℕ) {k : Fin (2 ^ j) → ℝ}
    (hk : ‖WithLp.toLp 2 k‖ = 1) (i : Fin (2 ^ j)) :
    ∫ s, (tqRotate j s k i) ^ 2
        ∂(Measure.pi fun _ : Fin (2 ^ j) ↦ TauCeti.Probability.rademacherMeasure) =
      1 / ((2 ^ j : ℕ) : ℝ) := by
  rw [integral_sq_tqRotate_rademacher, hk, one_pow]

end BetaMarginalsAndRademacher

/-! ### 3. Scalar Lloyd-Max Quantization Step and MSE Descent -/

section ScalarLloydMax

/-- Nearest-codebook index assignment in `Fin (2 ^ b)` minimizing squared scalar quantization
error `(x - g k) ^ 2`. -/
@[nolint defsWithUnderscore]
def scalarLloydIndex (b : ℕ) (g : Fin (2 ^ b) → ℝ) (x : ℝ) : Fin (2 ^ b) :=
  let _ : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
  ProbabilityTheory.genVoronoiAssign (fun a c ↦ (a - c) ^ 2) g x

/-- Scalar Voronoi quantizer mapping `x : ℝ` to the nearest centroid in codebook
`g : Fin (2 ^ b) → ℝ`. -/
@[nolint defsWithUnderscore]
def scalarLloydQuantize (b : ℕ) (g : Fin (2 ^ b) → ℝ) (x : ℝ) : ℝ := g (scalarLloydIndex b g x)
lemma scalarLloydQuantize_def (b : ℕ) (g : Fin (2 ^ b) → ℝ) (x : ℝ) :
    scalarLloydQuantize b g x = g (scalarLloydIndex b g x) := by rfl

/-- Pointwise optimality of `scalarLloydQuantize`: the squared quantization error is at most the
squared distance to any codebook level `g k`. -/
theorem sq_sub_scalarLloydQuantize_le (b : ℕ) (g : Fin (2 ^ b) → ℝ) (x : ℝ) (k : Fin (2 ^ b)) :
    (x - scalarLloydQuantize b g x) ^ 2 ≤ (x - g k) ^ 2 := by
  let _ : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
  exact ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign (fun a c ↦ (a - c) ^ 2) g x k

/-- `scalarLloydQuantize` attains the exact finite infimum of `(x - g k) ^ 2` over `Fin (2 ^ b)`. -/
theorem sq_sub_scalarLloydQuantize_eq_inf' (b : ℕ) (g : Fin (2 ^ b) → ℝ) (x : ℝ) :
    (x - scalarLloydQuantize b g x) ^ 2 =
      (Finset.univ : Finset (Fin (2 ^ b))).inf'
        (@Finset.univ_nonempty (Fin (2 ^ b)) _ ⟨⟨0, pow_pos two_pos b⟩⟩)
        (fun k ↦ (x - g k) ^ 2) := by
  let _ : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
  exact ProbabilityTheory.loss_genVoronoiAssign_eq_inf' (fun a c ↦ (a - c) ^ 2) g x

/-- One scalar Lloyd-Max alternating-minimization step updating assignments to nearest codebook
levels and updating each level to the cluster empirical centroid `s.centroid ℝ u`. -/
@[nolint defsWithUnderscore] def scalarLloydStep (b : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (state : (ι → Fin (2 ^ b)) × (Fin (2 ^ b) → ℝ)) :
    (ι → Fin (2 ^ b)) × (Fin (2 ^ b) → ℝ) :=
  let _ : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
  ProbabilityTheory.lloydGenStep (fun x g ↦ (x - g) ^ 2) u (fun _ s ↦ s.centroid ℝ u) state
lemma scalarLloydStep_def (b : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (state : (ι → Fin (2 ^ b)) × (Fin (2 ^ b) → ℝ)) :
    scalarLloydStep b u state =
      (let _ : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
      ProbabilityTheory.lloydGenStep (fun x g ↦ (x - g) ^ 2) u (fun _ s ↦ s.centroid ℝ u)
        state) := by rfl

/-- Total squared scalar quantization energy over indexed data `u : ι → ℝ`. -/
@[nolint defsWithUnderscore]
def scalarLloydEnergy (b : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ) (c : ι → Fin (2 ^ b))
    (g : Fin (2 ^ b) → ℝ) : ℝ :=
  ProbabilityTheory.indexedGenCVTEnergy (fun x y : ℝ ↦ (x - y) ^ 2) u c g

/-- Empirical mean-squared quantization error (MSE) over indexed data `u : ι → ℝ`. -/
@[nolint defsWithUnderscore]
def scalarLloydMSE (b : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ) (c : ι → Fin (2 ^ b))
    (g : Fin (2 ^ b) → ℝ) : ℝ :=
  scalarLloydEnergy b u c g / (Fintype.card ι : ℝ)

/-- Every finite cluster centroid `s.centroid ℝ u` minimizes squared scalar cluster loss over
`Set.univ`. -/
theorem isIndexedGenCentroid_scalar_centroid {ι : Type*} (u : ι → ℝ) (s : Finset ι) :
    ProbabilityTheory.IsIndexedGenCentroid (fun x y : ℝ ↦ (x - y) ^ 2) u Set.univ s
      (s.centroid ℝ u) := by
  refine ⟨Set.mem_univ _, fun g' _ ↦ ?_⟩
  have hloss : (fun a c : ℝ ↦ (a - c) ^ 2) = fun a c : ℝ ↦ ‖a - c‖ ^ 2 := by
    ext a c; rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hloss, ProbabilityTheory.indexedGenClusterLoss_norm_sq_eq_clusterWCSS]
  exact ProbabilityTheory.clusterWCSS_centroid_le s u g'

/-- At Voronoi assignments, `scalarLloydEnergy` equals the sum of quantized squared errors. -/
theorem scalarLloydEnergy_voronoi_eq_sum (b : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (g : Fin (2 ^ b) → ℝ) :
    scalarLloydEnergy b u (scalarLloydIndex b g ∘ u) g =
      ∑ i : ι, (u i - scalarLloydQuantize b g (u i)) ^ 2 :=
  ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign (fun x y : ℝ ↦ (x - y) ^ 2) u
    (scalarLloydIndex b g ∘ u) g

/-- One scalar Lloyd step does not increase total quantization energy. -/
theorem scalarLloyd_energy_step_le (b : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (state : (ι → Fin (2 ^ b)) × (Fin (2 ^ b) → ℝ)) :
    scalarLloydEnergy b u (scalarLloydStep b u state).1 (scalarLloydStep b u state).2 ≤
      scalarLloydEnergy b u state.1 state.2 := by
  let _ : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
  exact ProbabilityTheory.indexedGenCVTEnergy_lloydGenStep_le (fun _ ↦ Set.mem_univ _)
    (fun _ s ↦ isIndexedGenCentroid_scalar_centroid u s)

/-- One scalar Lloyd-Max step does not increase empirical MSE. -/
theorem scalarLloyd_mse_step_le (b : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (state : (ι → Fin (2 ^ b)) × (Fin (2 ^ b) → ℝ)) :
    scalarLloydMSE b u (scalarLloydStep b u state).1 (scalarLloydStep b u state).2 ≤
      scalarLloydMSE b u state.1 state.2 :=
  div_le_div_of_nonneg_right (scalarLloyd_energy_step_le b u state) (Nat.cast_nonneg _)

/-- Iterating `scalarLloydStep` produces a monotonically nonincreasing MSE sequence. -/
theorem scalarLloyd_mse_iterate_antitone (b : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (state : (ι → Fin (2 ^ b)) × (Fin (2 ^ b) → ℝ)) :
    Antitone fun n : ℕ ↦
      scalarLloydMSE b u ((scalarLloydStep b u)^[n] state).1
        ((scalarLloydStep b u)^[n] state).2 := by
  let _ : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
  have hant := ProbabilityTheory.antitone_indexedGenCVTEnergy_iterate
    (loss := fun x y : ℝ ↦ (x - y) ^ 2) (u := u) (A := fun _ : Fin (2 ^ b) ↦ Set.univ)
    (φ := fun _ s ↦ s.centroid ℝ u) (state := state) (fun _ ↦ Set.mem_univ _)
    (fun _ s ↦ isIndexedGenCentroid_scalar_centroid u s)
  intro m n hmn
  exact div_le_div_of_nonneg_right (hant hmn) (Nat.cast_nonneg _)

/-- Population expected MSE of `scalarLloydQuantize` under any distribution `μ` is at most the
best constant-level MSE (via min–expectation interchange). -/
theorem integral_sq_sub_scalarLloydQuantize_le (b : ℕ) {μ : Measure ℝ}
    (g : Fin (2 ^ b) → ℝ) (hint : ∀ k : Fin (2 ^ b), Integrable (fun x ↦ (x - g k) ^ 2) μ) :
    ∫ x, (x - scalarLloydQuantize b g x) ^ 2 ∂μ ≤
      (Finset.univ : Finset (Fin (2 ^ b))).inf'
        (@Finset.univ_nonempty (Fin (2 ^ b)) _ ⟨⟨0, pow_pos two_pos b⟩⟩)
        (fun k ↦ ∫ x, (x - g k) ^ 2 ∂μ) := by
  simp_rw [sq_sub_scalarLloydQuantize_eq_inf']
  exact ProbabilityTheory.integral_finset_inf'_le
    (@Finset.univ_nonempty (Fin (2 ^ b)) _ ⟨⟨0, pow_pos two_pos b⟩⟩) (fun k _ ↦ hint k)

end ScalarLloydMax

/-! ### 4. QJL Residual Sketch, SQ-QJL, and Exact Gaussian Unbiasedness & Variance -/

section QjlSketchAndGaussianVariance

/-- TurboQuant RHT-QJL decode-time correction vector:
`(√(π/2) / 2^j * ‖e‖) • (s2 ⊙ WHT(sign(WHT(e ⊙ s2))))`. -/
@[nolint defsWithUnderscore]
def tqQjlCorrection (j : ℕ) (s2 e : Fin (2 ^ j) → ℝ) : Fin (2 ^ j) → ℝ :=
  (√(Real.pi / 2) / (2 ^ j : ℝ) * ‖WithLp.toLp 2 e‖) •
    signFlip s2 (wht j (fun i ↦ Real.sign (wht j (signFlip s2 e) i)))
lemma tqQjlCorrection_def (j : ℕ) (s2 e : Fin (2 ^ j) → ℝ) :
    tqQjlCorrection j s2 e =
      (√(Real.pi / 2) / (2 ^ j : ℝ) * ‖WithLp.toLp 2 e‖) •
        signFlip s2 (wht j (fun i ↦ Real.sign (wht j (signFlip s2 e) i))) := by rfl
@[simp, grind =]
lemma tqQjlCorrection_apply (j : ℕ) (s2 e : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    tqQjlCorrection j s2 e i =
      (√(Real.pi / 2) / (2 ^ j : ℝ) * ‖WithLp.toLp 2 e‖) *
        (s2 i * wht j (fun r ↦ Real.sign (wht j (signFlip s2 e) r)) i) := by rfl

/-- Repaired asymmetric SpectralQuant QJL score estimator in `Z` space:
`⟨qZ, zHat⟩ + (√(π/2) / m) * ‖ez‖ * ∑ r, (S *ᵥ qZ)_r * sign((S *ᵥ ez)_r)`. -/
@[nolint defsWithUnderscore] def sqQjlScore {m dEff : ℕ} (qZ zHat ez : Fin dEff → ℝ)
    (S : Matrix (Fin m) (Fin dEff) ℝ) : ℝ :=
  (∑ j, qZ j * zHat j) +
    (√(Real.pi / 2) / (m : ℝ)) * ‖WithLp.toLp 2 ez‖ *
      ∑ r : Fin m, ((S *ᵥ qZ) r) * Real.sign ((S *ᵥ ez) r)
lemma sqQjlScore_def {m dEff : ℕ} (qZ zHat ez : Fin dEff → ℝ)
    (S : Matrix (Fin m) (Fin dEff) ℝ) :
    sqQjlScore qZ zHat ez S =
      (∑ j, qZ j * zHat j) +
        (√(Real.pi / 2) / (m : ℝ)) * ‖WithLp.toLp 2 ez‖ *
          ∑ r : Fin m, ((S *ᵥ qZ) r) * Real.sign ((S *ᵥ ez) r) := by rfl

/-- Single-projection QJL inner-product estimator `√(π/2) * ‖e‖ * ⟪g, q⟫ * sign(⟪g, e⟫)`. -/
@[nolint defsWithUnderscore] def qjlSingleEst {d : ℕ} (q e g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(Real.pi / 2) * ‖e‖ * ⟪g, q⟫_ℝ * Real.sign ⟪g, e⟫_ℝ
lemma qjlSingleEst_def {d : ℕ} (q e g : EuclideanSpace ℝ (Fin d)) :
    qjlSingleEst q e g = √(Real.pi / 2) * ‖e‖ * ⟪g, q⟫_ℝ * Real.sign ⟪g, e⟫_ℝ := by rfl

/-- Multi-projection averaged QJL estimator over `m` projection vectors `G : Fin m → E`. -/
@[nolint defsWithUnderscore] def qjlAvgEst (m : ℕ) {d : ℕ} (q e : EuclideanSpace ℝ (Fin d))
    (G : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ r : Fin m, qjlSingleEst q e (G r)) / (m : ℝ)
lemma qjlAvgEst_def (m : ℕ) {d : ℕ} (q e : EuclideanSpace ℝ (Fin d))
    (G : Fin m → EuclideanSpace ℝ (Fin d)) :
    qjlAvgEst m q e G = (∑ r : Fin m, qjlSingleEst q e (G r)) / (m : ℝ) := by rfl

/-- Exact bridge: pairing a rotated query `qY` with `tqQjlCorrection j s2 e` equals `qjlAvgEst`
over the `2^j` RHT rows `i ↦ H_j(i, ·) ⊙ s2`. -/
theorem inner_toLp_tqQjlCorrection_eq_qjlAvgEst (j : ℕ) (s2 qY e : Fin (2 ^ j) → ℝ) :
    ⟪WithLp.toLp 2 qY, WithLp.toLp 2 (tqQjlCorrection j s2 e)⟫_ℝ =
      qjlAvgEst (2 ^ j) (WithLp.toLp 2 qY) (WithLp.toLp 2 e)
        (fun i ↦ WithLp.toLp 2 fun l ↦ Matrix.sylvesterMatrix j i l * s2 l) := by
  let b : Fin (2 ^ j) → ℝ := fun i ↦ Real.sign (wht j (signFlip s2 e) i)
  have hdot_symm : qY ⬝ᵥ signFlip s2 (wht j b) = wht j (signFlip s2 qY) ⬝ᵥ b := by
    calc qY ⬝ᵥ signFlip s2 (wht j b) = signFlip s2 qY ⬝ᵥ wht j b := by
          simp only [dotProduct, signFlip_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = wht j (signFlip s2 qY) ⬝ᵥ b := (dotProduct_wht_left j (signFlip s2 qY) b).symm
  have hinner_q : ∀ i : Fin (2 ^ j),
      ⟪WithLp.toLp 2 fun l ↦ Matrix.sylvesterMatrix j i l * s2 l, WithLp.toLp 2 qY⟫_ℝ =
        wht j (signFlip s2 qY) i := fun i ↦ by
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, wht_apply,
      Matrix.mulVec, signFlip_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  have hinner_e : ∀ i : Fin (2 ^ j),
      ⟪WithLp.toLp 2 fun l ↦ Matrix.sylvesterMatrix j i l * s2 l, WithLp.toLp 2 e⟫_ℝ =
        wht j (signFlip s2 e) i := fun i ↦ by
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, wht_apply,
      Matrix.mulVec, signFlip_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  calc
    ⟪WithLp.toLp 2 qY, WithLp.toLp 2 (tqQjlCorrection j s2 e)⟫_ℝ =
        ((√(Real.pi / 2) / ((2 ^ j : ℕ) : ℝ)) * ‖WithLp.toLp 2 e‖) *
          (signFlip s2 (wht j b) ⬝ᵥ qY) := by
      rw [tqQjlCorrection, EuclideanSpace.inner_toLp_toLp]
      simp only [Pi.smul_apply, smul_eq_mul, star_trivial, dotProduct, b]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
    _ = ((√(Real.pi / 2) / ((2 ^ j : ℕ) : ℝ)) * ‖WithLp.toLp 2 e‖) *
          (wht j (signFlip s2 qY) ⬝ᵥ b) := by rw [dotProduct_comm, hdot_symm]
    _ = qjlAvgEst (2 ^ j) (WithLp.toLp 2 qY) (WithLp.toLp 2 e)
          (fun i ↦ WithLp.toLp 2 fun l ↦ Matrix.sylvesterMatrix j i l * s2 l) := by
      simp only [qjlAvgEst, qjlSingleEst]
      simp_rw [hinner_q, hinner_e]
      simp only [b, dotProduct, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring

private lemma sqQjlScore_bridge {m dEff : ℕ} (qZ base ez : Fin dEff → ℝ)
    (G : Fin m → EuclideanSpace ℝ (Fin dEff)) :
    (∑ j, qZ j * base j) + (√(Real.pi / 2) / (m : ℝ)) * ‖WithLp.toLp 2 ez‖ *
        ∑ r : Fin m, (((Matrix.of fun r l ↦ G r l) *ᵥ qZ) r) *
          Real.sign (((Matrix.of fun r l ↦ G r l) *ᵥ ez) r) =
      ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 base⟫_ℝ +
        qjlAvgEst m (WithLp.toLp 2 qZ) (WithLp.toLp 2 ez) G := by
  have hsum : (∑ j : Fin dEff, qZ j * base j) = ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 base⟫_ℝ := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct]; simp only [star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hmul : ∀ (v : Fin dEff → ℝ) (r : Fin m),
      ((Matrix.of fun r l ↦ G r l) *ᵥ v) r = ⟪G r, WithLp.toLp 2 v⟫_ℝ := fun v r ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hsum]; congr 1
  simp only [qjlAvgEst, qjlSingleEst, hmul, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; ring

/-- Exact bridge expressing `sqQjlScore` for row vectors `G : Fin m → EuclideanSpace ℝ (Fin dEff)`
as `⟪qZ, zHat⟫ + qjlAvgEst m qZ ez G`. -/
theorem sqQjlScore_eq_add_qjlAvgEst {m dEff : ℕ} (qZ zHat ez : Fin dEff → ℝ)
    (G : Fin m → EuclideanSpace ℝ (Fin dEff)) :
    sqQjlScore qZ zHat ez (Matrix.of fun r l ↦ G r l) =
      ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zHat⟫_ℝ +
        qjlAvgEst m (WithLp.toLp 2 qZ) (WithLp.toLp 2 ez) G :=
  sqQjlScore_bridge qZ zHat ez G

private lemma householderReflection_invol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ‖u‖ = 1) (g : E) :
    (g - (2 * ⟪u, g⟫_ℝ) • u) - (2 * ⟪u, g - (2 * ⟪u, g⟫_ℝ) • u⟫_ℝ) • u = g := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hinner : ⟪u, g - (2 * ⟪u, g⟫_ℝ) • u⟫_ℝ = -⟪u, g⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, huu, mul_one]; ring
  rw [hinner, show 2 * (-⟪u, g⟫_ℝ) = -(2 * ⟪u, g⟫_ℝ) from by ring, neg_smul,
    sub_neg_eq_add, sub_add_cancel]

private def householderReflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toFun g := g - (2 * ⟪u, g⟫_ℝ) • u
  invFun g := g - (2 * ⟪u, g⟫_ℝ) • u
  left_inv := householderReflection_invol hu
  right_inv := householderReflection_invol hu
  map_add' x y := by simp only [inner_add_right, mul_add, add_smul]; abel
  map_smul' c x := by
    simp only [real_inner_smul_right, smul_sub, smul_smul, RingHom.id_apply]; congr 2; ring
  norm_map' g := by
    have hsq : ‖g - (2 * ⟪u, g⟫_ℝ) • u‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, real_inner_comm g u]; ring
    change ‖g - (2 * ⟪u, g⟫_ℝ) • u‖ = ‖g‖
    nlinarith [norm_nonneg (g - (2 * ⟪u, g⟫_ℝ) • u), norm_nonneg g, hsq]

private lemma abs_sign_le_one_real (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma mul_sign_eq_abs_real (r : ℝ) : r * Real.sign r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma sign_mul_pos_real {c r : ℝ} (hc : 0 < c) : Real.sign (c * r) = Real.sign r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hr), Real.sign_of_neg hr]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hr), Real.sign_of_pos hr]

/-- Measurability of the single-projection QJL estimator `qjlSingleEst q e`. -/
@[fun_prop]
theorem measurable_qjlSingleEst {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    Measurable (qjlSingleEst q e) := by
  unfold qjlSingleEst
  exact (measurable_const.mul (continuous_id.inner continuous_const).measurable).mul
    (TauCeti.measurable_real_sign.comp (continuous_id.inner continuous_const).measurable)

/-- Bochner integrability of `qjlSingleEst q e` under the standard Gaussian measure. -/
theorem integrable_qjlSingleEst {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    Integrable (qjlSingleEst q e) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hinner : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ |⟪g, q⟫_ℝ|)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (IsGaussian.integrable_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ q)).abs
  refine (hinner.const_mul (√(Real.pi / 2) * ‖e‖)).mono'
    (measurable_qjlSingleEst q e).aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, qjlSingleEst, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
  calc √(Real.pi / 2) * ‖e‖ * |⟪g, q⟫_ℝ| * |Real.sign ⟪g, e⟫_ℝ|
      ≤ √(Real.pi / 2) * ‖e‖ * |⟪g, q⟫_ℝ| * 1 :=
        mul_le_mul_of_nonneg_left (abs_sign_le_one_real _) (by positivity)
    _ = √(Real.pi / 2) * ‖e‖ * |⟪g, q⟫_ℝ| := mul_one _

/-- Square integrability (`MemLp _ 2`) of `qjlSingleEst q e` under the standard Gaussian measure.
-/
theorem memLp_two_qjlSingleEst {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    MemLp (qjlSingleEst q e) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [memLp_two_iff_integrable_sq (measurable_qjlSingleEst q e).aestronglyMeasurable]
  have hinner_sq : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, q⟫_ℝ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (innerSL ℝ q) 2 (by simp)).integrable_sq
  refine (hinner_sq.const_mul ((Real.pi / 2) * ‖e‖ ^ 2)).mono'
    ((measurable_qjlSingleEst q e).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), qjlSingleEst]
  have hsign : (Real.sign ⟪g, e⟫_ℝ) ^ 2 ≤ 1 := by
    rcases Real.sign_apply_eq ⟪g, e⟫_ℝ with h | h | h <;> norm_num [h]
  calc (√(Real.pi / 2) * ‖e‖ * ⟪g, q⟫_ℝ * Real.sign ⟪g, e⟫_ℝ) ^ 2
      = (Real.pi / 2) * ‖e‖ ^ 2 * ⟪g, q⟫_ℝ ^ 2 * (Real.sign ⟪g, e⟫_ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ (Real.pi / 2) * ‖e‖ ^ 2 * ⟪g, q⟫_ℝ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hsign (by positivity)
    _ = (Real.pi / 2) * ‖e‖ ^ 2 * ⟪g, q⟫_ℝ ^ 2 := mul_one _

private lemma integral_inner_mul_sign_orth_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {eHat qPerp : E} (horth : ⟪eHat, qPerp⟫_ℝ = 0) :
    ∫ g, ⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ ∂stdGaussian E = 0 := by
  by_cases hq : qPerp = 0
  · simp [hq]
  have hnq : 0 < ‖qPerp‖ := norm_pos_iff.mpr hq
  let u : E := ‖qPerp‖⁻¹ • qPerp
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnq),
      inv_mul_cancel₀ hnq.ne']
  let R : E ≃ₗᵢ[ℝ] E := householderReflection u hu
  have hR_map : (stdGaussian E).map R = stdGaussian E := stdGaussian_map R
  have hRe : ∀ g : E, ⟪R g, eHat⟫_ℝ = ⟪g, eHat⟫_ℝ := fun g ↦ by
    change ⟪g - (2 * ⟪u, g⟫_ℝ) • u, eHat⟫_ℝ = ⟪g, eHat⟫_ℝ
    have hue : ⟪u, eHat⟫_ℝ = 0 := by
      dsimp only [u]; rw [real_inner_smul_left, real_inner_comm, horth, mul_zero]
    rw [inner_sub_left, real_inner_smul_left, hue, mul_zero, sub_zero]
  have hRq : ∀ g : E, ⟪R g, qPerp⟫_ℝ = -⟪g, qPerp⟫_ℝ := fun g ↦ by
    change ⟪g - (2 * ⟪u, g⟫_ℝ) • u, qPerp⟫_ℝ = -⟪g, qPerp⟫_ℝ
    have huq : ⟪u, qPerp⟫_ℝ = ‖qPerp‖ := by
      dsimp only [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp [hnq.ne']
    have hug : ⟪u, g⟫_ℝ * ‖qPerp‖ = ⟪g, qPerp⟫_ℝ := by
      dsimp only [u]; rw [real_inner_smul_left, real_inner_comm qPerp g]; field_simp [hnq.ne']
    rw [inner_sub_left, real_inner_smul_left, huq]; linarith
  have hm : AEStronglyMeasurable (fun g : E ↦ ⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ)
      (stdGaussian E) :=
    ((continuous_id.inner continuous_const).measurable.mul
      (TauCeti.measurable_real_sign.comp
        (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
  have hneg : (∫ g, ⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ ∂stdGaussian E) =
      -(∫ g, ⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ ∂stdGaussian E) := by
    calc ∫ g, ⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ ∂stdGaussian E
        = ∫ g, ⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ ∂(stdGaussian E).map R := by rw [hR_map]
      _ = ∫ g, ⟪R g, qPerp⟫_ℝ * Real.sign ⟪R g, eHat⟫_ℝ ∂stdGaussian E :=
          integral_map R.continuous.measurable.aemeasurable (by rw [hR_map]; exact hm)
      _ = ∫ g, -(⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ) ∂stdGaussian E := by
          congr 1; funext g; rw [hRq g, hRe g, neg_mul]
      _ = -(∫ g, ⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ ∂stdGaussian E) := integral_neg _
  linarith

private lemma integral_abs_inner_unit_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    ∫ g, |⟪g, u⟫_ℝ| ∂stdGaussian E = √(2 / Real.pi) := by
  have hmap : (stdGaussian E).map (innerSL ℝ u) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ u), integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hu]
    simp
  have hcomp : (fun g : E ↦ |⟪g, u⟫_ℝ|) = fun g ↦ (fun x : ℝ ↦ |x|) (innerSL ℝ u g) := by
    ext g; simp [real_inner_comm]
  rw [hcomp, ← integral_map (f := fun x : ℝ ↦ |x|)
    (innerSL ℝ u).continuous.measurable.aemeasurable (by fun_prop), hmap]
  simpa using TauCeti.Probability.integral_abs_gaussianReal 1

/-- **Exact unbiasedness of single-projection Gaussian QJL**:
`∫ g, qjlSingleEst q e g ∂stdGaussian _ = ⟪q, e⟫_ℝ` for all `q, e : EuclideanSpace ℝ (Fin d)`.
-/
theorem integral_qjlSingleEst {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    ∫ g, qjlSingleEst q e g ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = ⟪q, e⟫_ℝ := by
  by_cases he : e = 0
  · subst he; simp [qjlSingleEst]
  have hne : 0 < ‖e‖ := norm_pos_iff.mpr he
  let eHat : EuclideanSpace ℝ (Fin d) := ‖e‖⁻¹ • e
  have heHat : ‖eHat‖ = 1 := by
    dsimp only [eHat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hne), inv_mul_cancel₀ hne.ne']
  let α : ℝ := ⟪q, eHat⟫_ℝ
  let qPerp : EuclideanSpace ℝ (Fin d) := q - α • eHat
  have horth : ⟪eHat, qPerp⟫_ℝ = 0 := by
    dsimp only [qPerp, α]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heHat, one_pow,
      mul_one, real_inner_comm, sub_self]
  have hq_decomp : q = α • eHat + qPerp := by dsimp only [qPerp]; abel
  have hsign_eq : ∀ g, Real.sign ⟪g, e⟫_ℝ = Real.sign ⟪g, eHat⟫_ℝ := fun g ↦ by
    have he_eq : e = ‖e‖ • eHat := by
      dsimp only [eHat]; rw [smul_smul, mul_inv_cancel₀ hne.ne', one_smul]
    nth_rewrite 1 [he_eq]; rw [real_inner_smul_right, sign_mul_pos_real hne]
  have hsplit : (fun g ↦ qjlSingleEst q e g) =
      fun g ↦ (√(Real.pi / 2) * ‖e‖ * α) * |⟪g, eHat⟫_ℝ| +
        (√(Real.pi / 2) * ‖e‖) * (⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ) := by
    funext g; rw [qjlSingleEst, hsign_eq g]; nth_rewrite 1 [hq_decomp]
    rw [inner_add_right, real_inner_smul_right]
    calc
      √(Real.pi / 2) * ‖e‖ * (α * ⟪g, eHat⟫_ℝ + ⟪g, qPerp⟫_ℝ) * Real.sign ⟪g, eHat⟫_ℝ =
          (√(Real.pi / 2) * ‖e‖ * α) * (⟪g, eHat⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ) +
            (√(Real.pi / 2) * ‖e‖) * (⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ) := by ring
      _ = (√(Real.pi / 2) * ‖e‖ * α) * |⟪g, eHat⟫_ℝ| +
            (√(Real.pi / 2) * ‖e‖) * (⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ) := by
        rw [mul_sign_eq_abs_real]
  have hint1 : Integrable (fun g ↦ (√(Real.pi / 2) * ‖e‖ * α) * |⟪g, eHat⟫_ℝ|)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hq : Integrable (innerSL ℝ eHat) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      IsGaussian.integrable_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ eHat)
    exact (hq.abs.congr (Filter.Eventually.of_forall fun g ↦ by
      simp [real_inner_comm])).const_mul _
  have hint2 : Integrable (fun g ↦ (√(Real.pi / 2) * ‖e‖) * (⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hq : Integrable (innerSL ℝ qPerp) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      IsGaussian.integrable_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ qPerp)
    have hq_abs : Integrable (fun g ↦ |⟪g, qPerp⟫_ℝ|) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      hq.abs.congr (Filter.Eventually.of_forall fun g ↦ by simp [real_inner_comm])
    refine (hq_abs.mono'
        (((continuous_id.inner continuous_const).measurable.mul
          (TauCeti.measurable_real_sign.comp
            (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun g ↦ ?_)).const_mul _
    change |⟪g, qPerp⟫_ℝ * Real.sign ⟪g, eHat⟫_ℝ| ≤ |⟪g, qPerp⟫_ℝ|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sign_le_one_real _)
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_abs_inner_unit_stdGaussian heHat,
    integral_inner_mul_sign_orth_stdGaussian horth, mul_zero, add_zero]
  have hpi : √(Real.pi / 2) * √(2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : Real.pi / 2 * (2 / Real.pi) = 1 := by
      have hne_pi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
    rw [hprod, Real.sqrt_one]
  have hinner_qe : ‖e‖ * α = ⟪q, e⟫_ℝ := by
    dsimp only [α, eHat]; rw [real_inner_smul_right]; field_simp [hne.ne']
  calc
    √(Real.pi / 2) * ‖e‖ * α * √(2 / Real.pi) =
        (√(Real.pi / 2) * √(2 / Real.pi)) * (‖e‖ * α) := by ring
    _ = ⟪q, e⟫_ℝ := by rw [hpi, one_mul, hinner_qe]

/-- **Exact second moment of single-projection Gaussian QJL**:
`∫ g, (qjlSingleEst q e g) ^ 2 ∂stdGaussian _ = (Real.pi / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2`. -/
theorem integral_sq_qjlSingleEst {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    ∫ g, (qjlSingleEst q e g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (Real.pi / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2 := by
  by_cases he : e = 0
  · subst he; simp [qjlSingleEst]
  have hae : (fun g : EuclideanSpace ℝ (Fin d) ↦ (qjlSingleEst q e g) ^ 2) =ᵐ[
        stdGaussian (EuclideanSpace ℝ (Fin d))]
      fun g ↦ (Real.pi / 2) * ‖e‖ ^ 2 * ⟪g, q⟫_ℝ ^ 2 := by
    filter_upwards [ae_inner_ne_zero_stdGaussian he] with g hg
    have hge : ⟪g, e⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
    have hsign_sq : Real.sign ⟪g, e⟫_ℝ ^ 2 = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero ⟪g, e⟫_ℝ hge with h | h <;> simp [h]
    rw [qjlSingleEst, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hsign_sq, mul_one]
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (innerSL ℝ q) =
      gaussianReal 0 (‖q‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ q), integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have hsq_inner : ∫ g : EuclideanSpace ℝ (Fin d), ⟪g, q⟫_ℝ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = ‖q‖ ^ 2 := by
    have hcomp : (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, q⟫_ℝ ^ 2) =
        fun g ↦ (fun x : ℝ ↦ x ^ 2) (innerSL ℝ q g) := by ext g; simp [real_inner_comm]
    rw [hcomp, ← integral_map (f := fun x : ℝ ↦ x ^ 2)
      (innerSL ℝ q).continuous.measurable.aemeasurable (by fun_prop), hmap,
      TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
    simp
  rw [integral_congr_ae hae, integral_const_mul, hsq_inner]; ring

/-- **Exact variance of single-projection Gaussian QJL**:
`Var[qjlSingleEst q e; stdGaussian _] = (Real.pi / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2 - ⟪q, e⟫_ℝ ^ 2`. -/
theorem variance_qjlSingleEst {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    Var[qjlSingleEst q e; stdGaussian (EuclideanSpace ℝ (Fin d))] =
      (Real.pi / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2 - ⟪q, e⟫_ℝ ^ 2 := by
  rw [variance_eq_sub (memLp_two_qjlSingleEst q e)]
  change (∫ g, (qjlSingleEst q e g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) -
      (∫ g, qjlSingleEst q e g ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 =
    (Real.pi / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2 - ⟪q, e⟫_ℝ ^ 2
  rw [integral_sq_qjlSingleEst, integral_qjlSingleEst]

/-- Variance upper bound `(π / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2` for single-projection Gaussian QJL. -/
theorem variance_qjlSingleEst_le {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    Var[qjlSingleEst q e; stdGaussian (EuclideanSpace ℝ (Fin d))] ≤
      (Real.pi / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2 := by
  rw [variance_qjlSingleEst]; linarith [sq_nonneg ⟪q, e⟫_ℝ]

private abbrev gaussPi (m d : ℕ) : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Integrability of the `m`-projection QJL average under i.i.d. standard Gaussian projections. -/
theorem integrable_qjlAvgEst (m : ℕ) {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    Integrable (qjlAvgEst m q e)
      (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  unfold qjlAvgEst
  exact (integrable_finsetSum _ fun r _ ↦
    (MeasureTheory.measurePreserving_eval _ r).integrable_comp_of_integrable
      (integrable_qjlSingleEst q e)).div_const _

/-- Square integrability (`MemLp _ 2`) of the `m`-projection QJL average under i.i.d. standard
Gaussian projections. -/
theorem memLp_two_qjlAvgEst (m : ℕ) {d : ℕ} (q e : EuclideanSpace ℝ (Fin d)) :
    MemLp (qjlAvgEst m q e) 2
      (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hterm : ∀ r : Fin m,
      MemLp (fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦ qjlSingleEst q e (G r)) 2
        (gaussPi m d) := fun r ↦
    (memLp_two_qjlSingleEst q e).comp_measurePreserving (MeasureTheory.measurePreserving_eval _ r)
  have hsum : MemLp (∑ r : Fin m, fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦
      qjlSingleEst q e (G r)) 2 (gaussPi m d) :=
    memLp_finsetSum' Finset.univ fun r _ ↦ hterm r
  convert hsum.const_mul (m : ℝ)⁻¹ using 1
  ext G; simp [qjlAvgEst, div_eq_inv_mul]

/-- **Exact unbiasedness of `m`-projection Gaussian QJL (`1 ≤ m`)**:
`∫ G, qjlAvgEst m q e G ∂(Measure.pi fun _ ↦ stdGaussian _) = ⟪q, e⟫_ℝ`. -/
theorem integral_qjlAvgEst {m d : ℕ} (hm : 1 ≤ m) (q e : EuclideanSpace ℝ (Fin d)) :
    ∫ G, qjlAvgEst m q e G
        ∂(Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) = ⟪q, e⟫_ℝ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ r : Fin m,
      Integrable (fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦ qjlSingleEst q e (G r))
        (gaussPi m d) := fun r ↦ by
    dsimp only [gaussPi]
    simpa only [Function.comp_def] using
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) r).integrable_comp_of_integrable
        (integrable_qjlSingleEst q e)
  have heval : ∀ r : Fin m,
      ∫ G : Fin m → EuclideanSpace ℝ (Fin d), qjlSingleEst q e (G r) ∂(gaussPi m d) =
        ⟪q, e⟫_ℝ := fun r ↦
    (integral_eval_pi _ r (qjlSingleEst q e)
      (measurable_qjlSingleEst q e).aestronglyMeasurable).trans (integral_qjlSingleEst q e)
  unfold qjlAvgEst
  rw [integral_div, integral_finsetSum _ fun r _ ↦ hterm r]
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hm0

/-- **Exact `1 / m` variance scaling of `m`-projection Gaussian QJL (`1 ≤ m`)**:
`Var[qjlAvgEst m q e; Measure.pi fun _ ↦ stdGaussian _] = ((π / 2) * ‖q‖² * ‖e‖² - ⟪q, e⟫²) / m`.
-/
theorem variance_qjlAvgEst {m d : ℕ} (hm : 1 ≤ m) (q e : EuclideanSpace ℝ (Fin d)) :
    Var[qjlAvgEst m q e; Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))] =
      ((Real.pi / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2 - ⟪q, e⟫_ℝ ^ 2) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : qjlAvgEst m q e = fun G ↦ (m : ℝ)⁻¹ * ∑ r : Fin m, qjlSingleEst q e (G r) := by
    ext G; simp [qjlAvgEst, div_eq_inv_mul]
  have hsum_eq : (fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ r : Fin m, qjlSingleEst q e (G r)) =
      ∑ r : Fin m, fun G ↦ qjlSingleEst q e (G r) := by ext G; simp
  rw [hfun, variance_const_mul, hsum_eq,
    variance_sum_pi (X := fun (_ : Fin m) ↦ qjlSingleEst q e) fun _ ↦ memLp_two_qjlSingleEst q e]
  simp_rw [variance_qjlSingleEst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hm0]

/-- Upper bound `((π / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2) / m` on the variance of `m`-projection Gaussian
QJL (`1 ≤ m`). -/
theorem variance_qjlAvgEst_le {m d : ℕ} (hm : 1 ≤ m) (q e : EuclideanSpace ℝ (Fin d)) :
    Var[qjlAvgEst m q e; Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))] ≤
      ((Real.pi / 2) * ‖q‖ ^ 2 * ‖e‖ ^ 2) / (m : ℝ) := by
  rw [variance_qjlAvgEst hm]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  linarith [sq_nonneg ⟪q, e⟫_ℝ]

/-- **Exact unbiasedness of the repaired asymmetric SQ-QJL estimator (`1 ≤ m`)**:
with `ez = zK - zHat` and i.i.d. standard Gaussian projection rows,
`E[sqQjlScore qZ zHat (zK - zHat) S] = ⟪qZ, zK⟫`. -/
theorem integral_sqQjlScore {m dEff : ℕ} (hm : 1 ≤ m) (qZ zK zHat : Fin dEff → ℝ) :
    ∫ G, sqQjlScore qZ zHat (zK - zHat) (Matrix.of fun r l ↦ G r l)
        ∂(Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin dEff))) =
      ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zK⟫_ℝ := by
  simp_rw [sqQjlScore_eq_add_qjlAvgEst]
  rw [integral_add (integrable_const _) (integrable_qjlAvgEst m _ _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_qjlAvgEst hm]
  have hsub : WithLp.toLp 2 (zK - zHat) = WithLp.toLp 2 zK - WithLp.toLp 2 zHat := by rfl
  rw [hsub, inner_sub_right]; ring

/-- **Exact variance of the repaired asymmetric SQ-QJL estimator (`1 ≤ m`)**:
`Var[sqQjlScore qZ zHat (zK - zHat) S] = ((π/2) * ‖qZ‖² * ‖zK - zHat‖² - ⟪qZ, zK - zHat⟫²) / m`.
-/
theorem variance_sqQjlScore {m dEff : ℕ} (hm : 1 ≤ m) (qZ zK zHat : Fin dEff → ℝ) :
    Var[fun G ↦ sqQjlScore qZ zHat (zK - zHat) (Matrix.of fun r l ↦ G r l);
        Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin dEff))] =
      ((Real.pi / 2) * ‖WithLp.toLp 2 qZ‖ ^ 2 * ‖WithLp.toLp 2 (zK - zHat)‖ ^ 2 -
        ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 (zK - zHat)⟫_ℝ ^ 2) / (m : ℝ) := by
  simp_rw [sqQjlScore_eq_add_qjlAvgEst]
  have hmLp : AEStronglyMeasurable (qjlAvgEst m (WithLp.toLp 2 qZ) (WithLp.toLp 2 (zK - zHat)))
      (gaussPi m dEff) := (memLp_two_qjlAvgEst m _ _).aestronglyMeasurable
  rw [variance_const_add hmLp _, variance_qjlAvgEst hm]

end QjlSketchAndGaussianVariance

/-! ### 5. Source Discrepancy Counterexamples and Concrete Intended-Domain Witnesses -/

section ErrataAndWitnesses

/-- Printed asymmetric SQ-QJL formula from Section 2 (lines 219–222 of `arXiv:2607.09683v1`),
using `zK` instead of `zHat` in the leading inner product and taking square `dEff × dEff`
projection matrices. -/
@[nolint defsWithUnderscore] def sqQjlScorePrinted {dEff : ℕ} (qZ zK zHat ez : Fin dEff → ℝ)
    (S : Matrix (Fin dEff) (Fin dEff) ℝ) : ℝ :=
  (∑ j, qZ j * zK j) +
    (√(Real.pi / 2) / (dEff : ℝ)) * ‖WithLp.toLp 2 ez‖ *
      ∑ r : Fin dEff, ((S *ᵥ qZ) r) * Real.sign ((S *ᵥ (zK - zHat)) r)

/-- Under standard Gaussian rows and `ez = zK - zHat`, `sqQjlScorePrinted` has expectation
`2 * ⟪qZ, zK⟫ - ⟪qZ, zHat⟫`, plus a concrete `dEff = 2` counterexample where it fails unbiasedness
for `⟪qZ, zK⟫`. -/
theorem sqQjlScorePrinted_biased :
    (∀ {dEff : ℕ} (qZ zK zHat : Fin dEff → ℝ),
      ∫ G, sqQjlScorePrinted qZ zK zHat (zK - zHat) (Matrix.of fun r l ↦ G r l)
          ∂(Measure.pi fun _ : Fin dEff ↦ stdGaussian (EuclideanSpace ℝ (Fin dEff))) =
        2 * ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zK⟫_ℝ -
          ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zHat⟫_ℝ) ∧
    (∃ (qZ zK zHat : Fin 2 → ℝ),
      ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 (zK - zHat)⟫_ℝ ≠ 0 ∧
      ∫ G, sqQjlScorePrinted qZ zK zHat (zK - zHat) (Matrix.of fun r l ↦ G r l)
          ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) ≠
        ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zK⟫_ℝ) := by
  have hexp : ∀ {dEff : ℕ} (qZ zK zHat : Fin dEff → ℝ),
      ∫ G, sqQjlScorePrinted qZ zK zHat (zK - zHat) (Matrix.of fun r l ↦ G r l)
          ∂(Measure.pi fun _ : Fin dEff ↦ stdGaussian (EuclideanSpace ℝ (Fin dEff))) =
        2 * ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zK⟫_ℝ -
          ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zHat⟫_ℝ := by
    intro dEff qZ zK zHat
    by_cases hd : dEff = 0
    · subst hd; simp [sqQjlScorePrinted, EuclideanSpace.inner_toLp_toLp, dotProduct]
    have hd1 : 1 ≤ dEff := Nat.pos_of_ne_zero hd
    have hbridge : ∀ G : Fin dEff → EuclideanSpace ℝ (Fin dEff),
        sqQjlScorePrinted qZ zK zHat (zK - zHat) (Matrix.of fun r l ↦ G r l) =
          ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zK⟫_ℝ +
            qjlAvgEst dEff (WithLp.toLp 2 qZ) (WithLp.toLp 2 (zK - zHat)) G := fun G ↦
      sqQjlScore_bridge qZ zK (zK - zHat) G
    simp_rw [hbridge]
    rw [integral_add (integrable_const _) (integrable_qjlAvgEst dEff _ _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_qjlAvgEst hd1]
    have hsub : WithLp.toLp 2 (zK - zHat) = WithLp.toLp 2 zK - WithLp.toLp 2 zHat := by rfl
    rw [hsub, inner_sub_right]; ring
  refine ⟨hexp, ![1, 0], ![2, 0], ![1, 0], ?_, ?_⟩
  · have h : ⟪WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ),
        WithLp.toLp 2 ((![2, 0] : Fin 2 → ℝ) - ![1, 0])⟫_ℝ = 1 := by
      simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Pi.sub_apply,
        Fin.sum_univ_two]
      norm_num
    linarith
  · rw [hexp]
    have hk : ⟪WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ), WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)⟫_ℝ = 2 := by
      simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Fin.sum_univ_two]
      norm_num
    have hh : ⟪WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ), WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)⟫_ℝ = 1 := by
      simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Fin.sum_univ_two]
      norm_num
    linarith

/-- Dimensional mismatch witness for the printed expression `q_Zᵀ S` (lines 220–222):
a `1 × dEff` row matrix `q_Zᵀ` can right-multiply an `m × dEff` matrix `S` only when `m = dEff`,
whereas Section 3 uses `m = 64` and `dEff = 8`. -/
theorem sqQjlScorePrinted_shape_ne :
    ∀ {m dEff : ℕ}, m ≠ dEff → ¬ (m = dEff) ∧ ((64 : ℕ) ≠ 8) :=
  fun h ↦ ⟨h, by decide⟩

/-- Even when `zHat` is used in the leading term and `m = dEff`, the literal vector–matrix form
`qZ ᵥ* S` and `sign(ez) ᵥ* S` (applying `sign` before multiplying by `S`) is biased under
standard Gaussian rows on `dEff = 2`. -/
theorem sqQjlScorePrintedLiteral_biased :
    let qZ : Fin 2 → ℝ := ![1, 0]
    let zK : Fin 2 → ℝ := ![1, 1]
    let zHat : Fin 2 → ℝ := ![0, 0]
    let litScore : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun S ↦
      (∑ j, qZ j * zHat j) +
        (√(Real.pi / 2) / 2) * ‖WithLp.toLp 2 (zK - zHat)‖ *
          ((qZ ᵥ* S) ⬝ᵥ ((fun i ↦ Real.sign ((zK - zHat) i)) ᵥ* S))
    ∫ G, litScore (Matrix.of fun r l ↦ G r l)
        ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) = √Real.pi ∧
      ∫ G, litScore (Matrix.of fun r l ↦ G r l)
          ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) ≠
        ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zK⟫_ℝ := by
  intro qZ zK zHat litScore
  have hnorm : ‖WithLp.toLp 2 (zK - zHat)‖ = √2 := by
    rw [EuclideanSpace.norm_eq]; simp [zK, zHat, Fin.sum_univ_two]; norm_num
  have hterm_eq : ∀ G : Fin 2 → EuclideanSpace ℝ (Fin 2),
      litScore (Matrix.of fun r l ↦ G r l) =
        (√(Real.pi / 2) * √2 / 2) *
          ((G 0 0 ^ 2 + G 0 1 ^ 2) + (G 0 0 * G 1 0 + G 0 1 * G 1 1)) := fun G ↦ by
    have hsum0 : (∑ j : Fin 2, qZ j * zHat j) = 0 := by simp [zHat]
    have hdot : (qZ ᵥ* Matrix.of fun r l ↦ G r l) ⬝ᵥ
        ((fun i ↦ Real.sign ((zK - zHat) i)) ᵥ* Matrix.of fun r l ↦ G r l) =
        (G 0 0 ^ 2 + G 0 1 ^ 2) + (G 0 0 * G 1 0 + G 0 1 * G 1 1) := by
      simp only [dotProduct, Matrix.vecMul, Matrix.of_apply, Fin.sum_univ_two, qZ, zK, zHat]
      norm_num [Real.sign_one]; ring
    simp only [litScore, hsum0, zero_add, hnorm, hdot]; ring
  have hproj_norm : ∀ c : Fin 2, ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c‖ = 1 := fun c ↦ by
    have hproj : EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c =
        innerSL ℝ (EuclideanSpace.single c (1 : ℝ)) := by
      ext x; simp [EuclideanSpace.inner_single_left]
    rw [hproj, innerSL_apply_norm, PiLp.norm_single]; simp
  have hcoord_sq : ∀ r c : Fin 2,
      ∫ G : Fin 2 → EuclideanSpace ℝ (Fin 2), G r c ^ 2 ∂(gaussPi 2 2) = 1 := fun r c ↦ by
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (EuclideanSpace.proj (𝕜 := ℝ) c) = gaussianReal 0 1 := by
      rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
        variance_dual_stdGaussian, hproj_norm c]; simp
    have hev : ∫ G : Fin 2 → EuclideanSpace ℝ (Fin 2),
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.proj (𝕜 := ℝ) c x) ^ 2) (G r)
          ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) =
        ∫ x : EuclideanSpace ℝ (Fin 2), (EuclideanSpace.proj (𝕜 := ℝ) c x) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
      integral_eval_pi _ r (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) c x) ^ 2)
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c).continuous.pow 2).aestronglyMeasurable)
    have him : ∫ x : EuclideanSpace ℝ (Fin 2),
          (fun t : ℝ ↦ t ^ 2) (EuclideanSpace.proj (𝕜 := ℝ) c x)
            ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 1 := by
      rw [← integral_map (f := fun t : ℝ ↦ t ^ 2)
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.aemeasurable (by fun_prop),
        hmap, TauCeti.Probability.integral_sq_gaussianReal]; simp
    exact hev.trans him
  have hint_sq : ∀ r c : Fin 2,
      Integrable (fun G : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ G r c ^ 2) (gaussPi 2 2) :=
    fun r c ↦ by
      have hi := (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) r).integrable_comp_of_integrable
        (IsGaussian.memLp_dual _ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c) 2
          (by simp)).integrable_sq
      simpa only [Function.comp_def, PiLp.proj_apply] using hi
  have hind : (fun G : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ G 0) ⟂ᵢ[gaussPi 2 2]
      (fun G : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ G 1) :=
    (ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2)))
      (X := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ x) fun _ ↦ aemeasurable_id).indepFun
      (by decide : (0 : Fin 2) ≠ 1)
  have hcross : ∀ c : Fin 2,
      ∫ G : Fin 2 → EuclideanSpace ℝ (Fin 2), G 0 c * G 1 c ∂(gaussPi 2 2) = 0 := fun c ↦ by
    have hpc := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c).continuous
    have hind_c := hind.comp hpc.measurable hpc.measurable
    have hmean : ∀ r : Fin 2,
        ∫ G : Fin 2 → EuclideanSpace ℝ (Fin 2),
          EuclideanSpace.proj (𝕜 := ℝ) c (G r) ∂(gaussPi 2 2) = 0 := fun r ↦
      (integral_eval_pi _ r (EuclideanSpace.proj (𝕜 := ℝ) c)
        hpc.aestronglyMeasurable).trans (integral_strongDual_stdGaussian _)
    change ∫ G, ((EuclideanSpace.proj (𝕜 := ℝ) c ∘ fun G : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
        G 0) G) * ((EuclideanSpace.proj (𝕜 := ℝ) c ∘ fun G ↦ G 1) G) ∂(gaussPi 2 2) = 0
    rw [hind_c.integral_fun_mul_eq_mul_integral
      (hpc.comp (continuous_apply 0)).aestronglyMeasurable
      (hpc.comp (continuous_apply 1)).aestronglyMeasurable]
    dsimp only [Function.comp_apply]
    rw [hmean 0, hmean 1, mul_zero]
  have hint_cross : ∀ c : Fin 2,
      Integrable (fun G : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ G 0 c * G 1 c) (gaussPi 2 2) :=
    fun c ↦ by
      have hind_c := hind.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c).continuous.measurable
      have hr : ∀ r : Fin 2, Integrable (fun G : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
          EuclideanSpace.proj (𝕜 := ℝ) c (G r)) (gaussPi 2 2) := fun r ↦
        (MeasureTheory.measurePreserving_eval
          (fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) r).integrable_comp_of_integrable
          (IsGaussian.integrable_dual _ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c))
      exact hind_c.integrable_mul (hr 0) (hr 1)
  have hintegral : ∫ G, litScore (Matrix.of fun r l ↦ G r l)
      ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) = √Real.pi := by
    simp_rw [hterm_eq, integral_const_mul]
    have hsplit_int : ∫ G : Fin 2 → EuclideanSpace ℝ (Fin 2),
        (G 0 0 ^ 2 + G 0 1 ^ 2) + (G 0 0 * G 1 0 + G 0 1 * G 1 1) ∂(gaussPi 2 2) = 2 := by
      have ha1 : Integrable (fun G : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ G 0 0 ^ 2 + G 0 1 ^ 2)
          (gaussPi 2 2) := (hint_sq 0 0).add (hint_sq 0 1)
      have ha2 : Integrable (fun G : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
          G 0 0 * G 1 0 + G 0 1 * G 1 1) (gaussPi 2 2) :=
        (hint_cross 0).add (hint_cross 1)
      rw [integral_add ha1 ha2, integral_add (hint_sq 0 0) (hint_sq 0 1),
        integral_add (hint_cross 0) (hint_cross 1),
        hcoord_sq 0 0, hcoord_sq 0 1, hcross 0, hcross 1]
      norm_num
    rw [hsplit_int]
    have hsqrt : √(Real.pi / 2) * √2 = √Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    calc √(Real.pi / 2) * √2 / 2 * 2 = √(Real.pi / 2) * √2 := by ring
      _ = √Real.pi := hsqrt
  refine ⟨hintegral, ?_⟩
  rw [hintegral]
  have hinner_val : ⟪WithLp.toLp 2 qZ, WithLp.toLp 2 zK⟫_ℝ = 1 := by
    simp [qZ, zK, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
  rw [hinner_val]
  have hpi1 : (1 : ℝ) < √Real.pi := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √Real.pi := Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  linarith

/-- Concrete `d = 2` witness showing that replacing standard Gaussian projections with product
Rademacher signs `S ∈ {-1, +1}^{m × d}` makes `qjlSingleEst` biased under the `√(π / 2)`
normalization on coordinate vectors `e = q = (1, 0)`. -/
theorem rademacher_qjlSingleEst_biased_fin_two :
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ∫ s, qjlSingleEst q e (WithLp.toLp 2 s)
        ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) = √(Real.pi / 2) ∧
      ∫ s, qjlSingleEst q e (WithLp.toLp 2 s)
          ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ≠ ⟪q, e⟫_ℝ := by
  intro q e
  have hne : ‖e‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e, Fin.sum_univ_two]
  have hae : (fun s : Fin 2 → ℝ ↦ qjlSingleEst q e (WithLp.toLp 2 s)) =ᵐ[radPi 2]
      fun _ ↦ √(Real.pi / 2) := by
    filter_upwards [ae_isSignVec_pi_rademacher 2] with s hs
    have hinner : ⟪WithLp.toLp 2 s, q⟫_ℝ = s 0 := by
      simp [q, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
    rw [qjlSingleEst, hne, mul_one, hinner]
    rcases hs 0 with h | h
    · simp [h]
    · rw [h, Real.sign_of_neg (by norm_num)]; ring
  have hint : ∫ s, qjlSingleEst q e (WithLp.toLp 2 s)
      ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) = √(Real.pi / 2) := by
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hint, ?_⟩
  rw [hint]
  have hinner_qe : ⟪q, e⟫_ℝ = 1 := by
    simp only [q, e, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Fin.sum_univ_two]
    norm_num
  rw [hinner_qe]
  have hgt : (1 : ℝ) < √(Real.pi / 2) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √(Real.pi / 2) := Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  linarith

/-- Intended-domain witness for TurboQuant WHT rotation on `d = 2^2 = 4` with non-constant
sign vector `s = ![1, -1, 1, -1]`: verifies `IsSignVec s`, norm preservation, inner-product
preservation, and exact inversion by `tqUnrotate`. -/
theorem tqRotate_fin_four_witness :
    let s : Fin (2 ^ 2) → ℝ := ![1, -1, 1, -1]
    let q : Fin (2 ^ 2) → ℝ := ![1, 2, -1, 3]
    let k : Fin (2 ^ 2) → ℝ := ![2, -1, 4, 1]
    IsSignVec s ∧
      ‖WithLp.toLp 2 (tqRotate 2 s k)‖ = ‖WithLp.toLp 2 k‖ ∧
      ⟪WithLp.toLp 2 (tqRotate 2 s q), WithLp.toLp 2 (tqRotate 2 s k)⟫_ℝ =
        ⟪WithLp.toLp 2 q, WithLp.toLp 2 k⟫_ℝ ∧
      tqUnrotate 2 s (tqRotate 2 s k) = k := by
  intro s k_q k
  have hs : IsSignVec s := fun i ↦ by fin_cases i <;> simp [s]
  exact ⟨hs, hs.norm_toLp_tqRotate k, hs.inner_toLp_tqRotate k_q k, hs.tqUnrotate_tqRotate k⟩

/-- Intended-domain witness for multi-projection Gaussian QJL on `d = 2`, `m = 4` with
non-collinear `q = !₂[3, 4]` and `e = !₂[1, 0]`: exact unbiasedness `= 3` and exact reduced
variance `((π / 2) * 25 - 9) / 4`. -/
theorem qjl_gaussian_fin_two_witness :
    let q : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
    let e : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    e ≠ 0 ∧
      ∫ G, qjlAvgEst 4 q e G
          ∂(Measure.pi fun _ : Fin 4 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) = 3 ∧
      Var[qjlAvgEst 4 q e;
          Measure.pi fun _ : Fin 4 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))] =
        ((Real.pi / 2) * 25 - 9) / 4 := by
  intro q e
  have he : e ≠ 0 := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e] at h0
  have hinner : ⟪q, e⟫_ℝ = 3 := by
    simp [q, e, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
  have hqnorm : ‖q‖ ^ 2 = 25 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [q, Fin.sum_univ_two]; norm_num
  have henorm : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [e, Fin.sum_univ_two]
  refine ⟨he, ?_, ?_⟩
  · rw [integral_qjlAvgEst (by norm_num), hinner]
  · rw [variance_qjlAvgEst (by norm_num), hqnorm, henorm, hinner]; norm_num

/-- Intended-domain witness for `scalarLloydStep` at bit budget `b = 1` (`2^1 = 2` levels) on
the 4-point dataset `u = ![-3, -1, 1, 3]`, starting from a suboptimal codebook `![0, 4]` and
strictly decreasing empirical MSE from `5` to `2` in one step. -/
theorem scalarLloyd_fin_four_step_witness :
    let u : Fin 4 → ℝ := ![-3, -1, 1, 3]
    let c₀ : Fin 4 → Fin (2 ^ 1) := ![0, 0, 1, 1]
    let g₀ : Fin (2 ^ 1) → ℝ := ![0, 4]
    scalarLloydMSE 1 u c₀ g₀ = 5 ∧
      scalarLloydMSE 1 u (scalarLloydStep 1 u (c₀, g₀)).1
        (scalarLloydStep 1 u (c₀, g₀)).2 = 2 ∧
      scalarLloydMSE 1 u (scalarLloydStep 1 u (c₀, g₀)).1
        (scalarLloydStep 1 u (c₀, g₀)).2 < scalarLloydMSE 1 u c₀ g₀ := by
  intro u c₀ g₀
  have hmse0 : scalarLloydMSE 1 u c₀ g₀ = 5 := by
    simp only [scalarLloydMSE, scalarLloydEnergy,
      ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [u, c₀, g₀]
  let c₁ : Fin 4 → Fin (2 ^ 1) := ![0, 0, 0, 1]
  let g₁ : Fin (2 ^ 1) → ℝ := ![-1, 3]
  have hfst : (scalarLloydStep 1 u (c₀, g₀)).1 = c₁ := by
    rw [scalarLloydStep_def]; dsimp only; rw [ProbabilityTheory.lloydGenStep_fst]
    let _ : NeZero (2 ^ 1) := ⟨pow_ne_zero 1 two_ne_zero⟩
    ext i; dsimp only [Function.comp_apply]
    fin_cases i <;> exact congrArg Fin.val (ProbabilityTheory.genVoronoiAssign_eq_of_strict _ g₀
      (k := c₁ _) fun j hj ↦ by fin_cases j <;> simp_all [u, g₀, c₁]; norm_num)
  have hsnd : (scalarLloydStep 1 u (c₀, g₀)).2 = g₁ := by
    ext k
    rw [scalarLloydStep_def]; dsimp only; rw [ProbabilityTheory.lloydGenStep_snd]
    have hassign : (let _ : NeZero (2 ^ 1) := ⟨pow_ne_zero 1 two_ne_zero⟩
        ProbabilityTheory.genVoronoiAssign (fun x g : ℝ ↦ (x - g) ^ 2) g₀ ∘ u) = c₁ := by
      simpa [scalarLloydStep_def, ProbabilityTheory.lloydGenStep_fst] using hfst
    rw [hassign]
    fin_cases k
    · have hfib : ProbabilityTheory.clusterFiber c₁ (0 : Fin (2 ^ 1)) = {0, 1, 2} := by
        ext i; fin_cases i <;> simp [c₁, ProbabilityTheory.mem_clusterFiber_iff]
      change (ProbabilityTheory.clusterFiber c₁ (0 : Fin (2 ^ 1))).centroid ℝ u = -1
      rw [hfib, Finset.centroid_def, Finset.affineCombination_apply]
      simp only [Finset.weightedVSubOfPoint_apply, Finset.centroidWeights_apply,
        Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.card_singleton, Nat.reduceAdd, Finset.sum_insert,
        Finset.sum_singleton, vsub_eq_sub, smul_eq_mul, vadd_eq_add]
      dsimp only [u]; norm_num; ring
    · have hfib : ProbabilityTheory.clusterFiber c₁ (1 : Fin (2 ^ 1)) = {3} := by
        ext i; fin_cases i <;> simp [c₁, ProbabilityTheory.mem_clusterFiber_iff]
      change (ProbabilityTheory.clusterFiber c₁ (1 : Fin (2 ^ 1))).centroid ℝ u = 3
      rw [hfib, Finset.centroid_singleton]; norm_num [u]
  have hmse1 : scalarLloydMSE 1 u (scalarLloydStep 1 u (c₀, g₀)).1
      (scalarLloydStep 1 u (c₀, g₀)).2 = 2 := by
    rw [hfst, hsnd]
    simp only [scalarLloydMSE, scalarLloydEnergy,
      ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign, Fin.sum_univ_four, Fintype.card_fin]
    have hcg : c₁ 0 = 0 ∧ c₁ 1 = 0 ∧ c₁ 2 = 0 ∧ c₁ 3 = 1 ∧ g₁ 0 = -1 ∧ g₁ 1 = 3 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hcg.1, hcg.2.1, hcg.2.2.1, hcg.2.2.2.1, hcg.2.2.2.2.1, hcg.2.2.2.2.2]; norm_num [u]
  refine ⟨hmse0, hmse1, ?_⟩; rw [hmse0, hmse1]; norm_num

end ErrataAndWitnesses

end Papers.arxiv_2607_09683
