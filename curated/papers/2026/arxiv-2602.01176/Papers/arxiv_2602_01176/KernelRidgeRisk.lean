module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Yunus Laitinen Imanov, Rana Irem
   Turhan, Isgandar Jafarli, "When Does Cheap Physics Help? Gated Multi-Fidelity
   Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees",
   arXiv:2602.01176 (v1), https://arxiv.org/abs/2602.01176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01176.Defs
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Independence.Integration

/-!
# Fixed-Design RKHS Kernel Ridge Regression Risk

Formalization of the fixed-design kernel ridge regression (KRR) analysis from `arXiv:2602.01176`:

1. Symmetry (`Matrix.IsHermitian`) and positive semidefiniteness (`Matrix.PosSemidef`) of the
   RKHS Gram matrix $G$ and normalized kernel matrix $K = N^{-1} G$.
2. Invertibility (`IsUnit`) of $K + \lambda I$ and $G + N\lambda I$ for $\lambda > 0$, together
   with the rescaling identity $G (G + N\lambda I)^{-1} = K (K + \lambda I)^{-1}$ and the bias
   operator identity $K (K + \lambda I)^{-1} - I = -\lambda (K + \lambda I)^{-1}$.
3. Closed-form representer identity (`krrEstimator_eq_sum_kerFun`) and global optimality and
   uniqueness (`krrEstimator_isLeast`, `krrEstimator_unique`) of `RKHS.krrEstimator` for
   `RKHS.krrObjective`.
4. Closed-form design evaluation $\hat f_\lambda(z_i) = (K(K + \lambda I)^{-1} y)_i$ and
   bias-variance error decomposition $\hat F - F = -\lambda(K + \lambda I)^{-1}F +
   K(K + \lambda I)^{-1}\varepsilon$.
5. Exact fixed-design risk identity
   $R_N(f, \lambda) = \frac{\lambda^2}{N}\|(K + \lambda I)^{-1}F\|^2 +
   \frac{\sigma^2}{N}\mathrm{df}(\lambda)$.
6. Spectral upper bound $\frac{\lambda^2}{N}\|(K + \lambda I)^{-1}F\|^2 \le
   \frac{\lambda}{4}\|f\|_{\mathcal{H}}^2$ via orthogonal eigendecomposition of $K$ and
   Cauchy-Schwarz in $\mathcal{H}$.
7. Combined fixed-design risk bound and specialization to the direct learner ($f = u_{\mathrm{HF}}$)
   and residual learner ($f = u_{\mathrm{HF}} - u_{\mathrm{LF}}$).
-/

public section

namespace Papers.arxiv_2602_01176

open MeasureTheory ProbabilityTheory Real InnerProductSpace Matrix

section Helpers

private lemma inv_smul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]

private lemma dotProduct_mulVec_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (x y : n → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

private lemma posDef_smul_one {n : Type*} [DecidableEq n]
    {c : ℝ} (hc : 0 < c) : (c • (1 : Matrix n n ℝ)).PosDef where
  left := by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  right x hx := by
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (c • (1 : Matrix n n ℝ)) i j * xj) =
        c * x.sum fun i xi ↦ xi ^ 2 := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        star_trivial, ite_mul, zero_mul]
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun i hi ↦ ?_
      simp_rw [eq_comm (a := i), Finsupp.sum_ite_eq']
      simp only [hi, ↓reduceIte]; ring
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
    rw [hsum]
    exact mul_pos hc <| Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
      ⟨i₀, hi₀, sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)⟩

end Helpers

section KernelMatrix

variable {Z : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Z ℝ]

/-- Quadratic form of the RKHS Gram matrix equals the squared RKHS norm of the kernel
expansion $\sum_{i=1}^N x_i k(\cdot, z_i)$. -/
theorem dotProduct_rkhsGramMatrix_mulVec {N : ℕ} (z : Fin N → Z) (x : Fin N → ℝ) :
    x ⬝ᵥ Matrix.mulVec (rkhsGramMatrix H z) x =
      ‖∑ i : Fin N, x i • RKHS.kerFun H (z i) 1‖ ^ 2 := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, sum_inner]
  simp only [dotProduct, Matrix.mulVec, rkhsGramMatrix_apply, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise evaluation of a finite linear combination of kernel functions at a design point
equals the corresponding entry of $G \alpha$. -/
theorem sum_smul_kerFun_apply {N : ℕ} (z : Fin N → Z) (alpha : Fin N → ℝ) (j : Fin N) :
    (∑ k : Fin N, alpha k • RKHS.kerFun H (z k) 1) (z j) =
      Matrix.mulVec (rkhsGramMatrix H z) alpha j := by
  have h1 : (∑ k : Fin N, alpha k • RKHS.kerFun H (z k) 1) (z j) =
      inner ℝ (∑ k : Fin N, alpha k • RKHS.kerFun H (z k) 1) (RKHS.kerFun H (z j) 1) := by
    simp [RKHS.inner_kerFun]
  rw [h1, sum_inner]
  simp only [Matrix.mulVec, dotProduct, rkhsGramMatrix_apply, real_inner_smul_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm]; ring

/-- The RKHS Gram matrix $G$ is Hermitian (real symmetric). -/
theorem rkhsGramMatrix_isHermitian {N : ℕ} (z : Fin N → Z) :
    (rkhsGramMatrix H z).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, rkhsGramMatrix_apply, rkhsGramMatrix_apply, star_trivial,
    real_inner_comm]

/-- The RKHS Gram matrix $G$ is positive semidefinite. -/
theorem rkhsGramMatrix_posSemidef {N : ℕ} (z : Fin N → Z) :
    (rkhsGramMatrix H z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (rkhsGramMatrix_isHermitian z) fun x ↦ ?_
  simp [dotProduct_rkhsGramMatrix_mulVec]

/-- The normalized kernel matrix $K = N^{-1} G$ is Hermitian (real symmetric). -/
theorem rkhsScaledKernel_isHermitian {N : ℕ} (z : Fin N → Z) :
    (rkhsScaledKernel H z).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, rkhsScaledKernel_apply, rkhsScaledKernel_apply, star_trivial]
  congr 1
  exact (rkhsGramMatrix_isHermitian z).apply i j

/-- The normalized kernel matrix $K = N^{-1} G$ is positive semidefinite. -/
theorem rkhsScaledKernel_posSemidef {N : ℕ} (z : Fin N → Z) :
    (rkhsScaledKernel H z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (rkhsScaledKernel_isHermitian z) fun x ↦ ?_
  rw [rkhsScaledKernel_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial,
    dotProduct_rkhsGramMatrix_mulVec]
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- For $\lambda > 0$, $K + \lambda I$ is positive definite. -/
theorem rkhsScaledKernel_add_smul_posDef {N : ℕ} (z : Fin N → Z) {lam : ℝ} (hlam : 0 < lam) :
    (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (rkhsScaledKernel_posSemidef z) (posDef_smul_one hlam)

/-- For $\lambda > 0$, $K + \lambda I$ is invertible (`IsUnit`). -/
theorem rkhsScaledKernel_add_smul_isUnit {N : ℕ} (z : Fin N → Z) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
  (rkhsScaledKernel_add_smul_posDef z hlam).isUnit

/-- For $N \ge 1$ and $\lambda > 0$, $G + N\lambda I$ is positive definite. -/
theorem rkhsGramMatrix_add_smul_posDef {N : ℕ} [NeZero N] (z : Fin N → Z)
    {lam : ℝ} (hlam : 0 < lam) :
    (rkhsGramMatrix H z + ((N : ℝ) * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (rkhsGramMatrix_posSemidef z)
    (posDef_smul_one (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) hlam))

/-- For $N \ge 1$ and $\lambda > 0$, $G + N\lambda I$ is invertible (`IsUnit`). -/
theorem rkhsGramMatrix_add_smul_isUnit {N : ℕ} [NeZero N] (z : Fin N → Z)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (rkhsGramMatrix H z + ((N : ℝ) * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
  (rkhsGramMatrix_add_smul_posDef z hlam).isUnit

/-- Rescaling relation $G + N\lambda I = N(K + \lambda I)$. -/
theorem rkhsGramMatrix_add_smul_eq_nsmul {N : ℕ} [NeZero N] (z : Fin N → Z) (lam : ℝ) :
    rkhsGramMatrix H z + ((N : ℝ) * lam) • (1 : Matrix (Fin N) (Fin N) ℝ) =
      (N : ℝ) • (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [rkhsScaledKernel_def, smul_add, smul_smul, mul_inv_cancel₀ hN, one_smul, smul_smul]

/-- Smoother matrix identity $G(G + N\lambda I)^{-1} = K(K + \lambda I)^{-1}$. -/
theorem rkhsGramMatrix_mul_inv_eq_scaled {N : ℕ} [NeZero N] (z : Fin N → Z)
    {lam : ℝ} (hlam : 0 < lam) :
    rkhsGramMatrix H z *
        (rkhsGramMatrix H z + ((N : ℝ) * lam) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      rkhsScaledKernel H z *
        (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hG_eq : rkhsGramMatrix H z = (N : ℝ) • rkhsScaledKernel H z := by
    rw [rkhsScaledKernel_def, smul_smul, mul_inv_cancel₀ hN, one_smul]
  rw [rkhsGramMatrix_add_smul_eq_nsmul,
    inv_smul_of_isUnit (rkhsScaledKernel_add_smul_isUnit z hlam) hN, hG_eq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- Bias operator identity $K(K + \lambda I)^{-1} - I = -\lambda(K + \lambda I)^{-1}$. -/
theorem rkhsScaledKernel_mul_inv_sub_one {N : ℕ} (z : Fin N → Z) {lam : ℝ} (hlam : 0 < lam) :
    rkhsScaledKernel H z * (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ - 1 =
      -(lam • (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) := by
  set K := rkhsScaledKernel H z
  set A := (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
  have hunit : IsUnit (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    rkhsScaledKernel_add_smul_isUnit z hlam
  have hmul : (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) * A = 1 :=
    Matrix.mul_nonsing_inv _
      ((K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).isUnit_iff_isUnit_det.mp hunit)
  calc K * A - 1
      = ((K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) - lam • 1) * A - 1 := by congr 2; abel
    _ = (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) * A -
          (lam • (1 : Matrix (Fin N) (Fin N) ℝ)) * A - 1 := by rw [Matrix.sub_mul]
    _ = 1 - lam • A - 1 := by rw [hmul, Matrix.smul_mul, Matrix.one_mul]
    _ = -(lam • A) := by abel

end KernelMatrix

section Representer

variable {Z : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Z ℝ]

/-- Closed-form representer identity for `RKHS.krrEstimator`:
$\hat f_\lambda = \sum_{j=1}^N \alpha_j k(\cdot, z_j)$ with
$\alpha = (G + N\lambda I)^{-1} y$. -/
theorem krrEstimator_eq_sum_kerFun {N : ℕ} [NeZero N] (z : Fin N → Z) (y : Fin N → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    RKHS.krrEstimator H z y hlam =
      ∑ j : Fin N,
        (Matrix.mulVec
          (rkhsGramMatrix H z + ((N : ℝ) * lam) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ y j) •
          RKHS.kerFun H (z j) 1 := by
  refine (RKHS.eq_krrEstimator_of_normal_eq H z y hlam ?_).symm
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set G := rkhsGramMatrix H z
  set M := G + ((N : ℝ) * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)
  set alpha := Matrix.mulVec M⁻¹ y
  set f : H := ∑ j : Fin N, alpha j • RKHS.kerFun H (z j) 1
  have hM_alpha : Matrix.mulVec M alpha = y := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp (rkhsGramMatrix_add_smul_isUnit z hlam)),
      Matrix.one_mulVec]
  have hker : ∀ (i : Fin N) (c : ℝ), RKHS.kerFun H (z i) c = c • RKHS.kerFun H (z i) 1 :=
    fun i c ↦ by conv_lhs => rw [← mul_one c, ← smul_eq_mul, map_smul]
  have hlam_f : lam • f =
      (N : ℝ)⁻¹ • ∑ i : Fin N, (((N : ℝ) * lam) * alpha i) • RKHS.kerFun H (z i) 1 := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; field_simp
  rw [RKHS.empiricalCovOp_apply, RKHS.empiricalRHS_def,
    Finset.sum_congr rfl fun i _ ↦ by rw [sum_smul_kerFun_apply z alpha i, hker],
    Finset.sum_congr rfl fun i _ ↦ hker i (y i), hlam_f, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul]
  have hi : Matrix.mulVec M alpha i = y i := congr_fun hM_alpha i
  have hM_expand : Matrix.mulVec M alpha i = Matrix.mulVec G alpha i + (N : ℝ) * lam * alpha i := by
    simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, mul_assoc]
  rw [show Matrix.mulVec G alpha i + (N : ℝ) * lam * alpha i = y i by linarith]

/-- Global optimality of `RKHS.krrEstimator`: $\hat f_\lambda$ achieves the global minimum of
`RKHS.krrObjective`. -/
theorem krrEstimator_isLeast {N : ℕ} (z : Fin N → Z) (y : Fin N → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (RKHS.krrObjective H z y lam))
      (RKHS.krrObjective H z y lam (RKHS.krrEstimator H z y hlam)) :=
  RKHS.isLeast_krrObjective H z y hlam

/-- Uniqueness of the global minimizer of `RKHS.krrObjective`. -/
theorem krrEstimator_unique {N : ℕ} (z : Fin N → Z) (y : Fin N → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {g : H}
    (hmin : IsMinOn (RKHS.krrObjective H z y lam) Set.univ g) :
    g = RKHS.krrEstimator H z y hlam :=
  RKHS.eq_krrEstimator_of_isMinOn H z y hlam hmin

/-- Closed-form fitted values at the design points:
$\hat f_\lambda(z_i) = \big(K(K + \lambda I)^{-1} y\big)_i$. -/
theorem krrEstimator_apply_design {N : ℕ} [NeZero N] (z : Fin N → Z) (y : Fin N → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin N) :
    RKHS.krrEstimator H z y hlam (z i) =
      Matrix.mulVec
        (rkhsScaledKernel H z *
          (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) y i := by
  rw [krrEstimator_eq_sum_kerFun z y hlam, sum_smul_kerFun_apply, Matrix.mulVec_mulVec,
    rkhsGramMatrix_mul_inv_eq_scaled z hlam]

/-- Bias-variance decomposition of the design residual for noisy observations
$y_j = f(z_j) + \varepsilon_j$:
$\hat f_\lambda(z_i) - f(z_i) = -\lambda\big((K + \lambda I)^{-1} F\big)_i +
\big(K(K + \lambda I)^{-1}\varepsilon\big)_i$. -/
theorem krrEstimator_sub_target_apply {N : ℕ} [NeZero N] (z : Fin N → Z) (f : H)
    (eps : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) (i : Fin N) :
    RKHS.krrEstimator H z (fun j ↦ f (z j) + eps j) hlam (z i) - f (z i) =
      -lam *
          Matrix.mulVec (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
            (fun j ↦ f (z j)) i +
        Matrix.mulVec
          (rkhsScaledKernel H z *
            (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) eps i := by
  set K := rkhsScaledKernel H z
  set A := (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
  set B := K * A
  set F : Fin N → ℝ := fun j ↦ f (z j)
  rw [krrEstimator_apply_design z _ hlam i,
    show (fun j ↦ f (z j) + eps j) = F + eps from rfl, Matrix.mulVec_add]
  have h1 : Matrix.mulVec B F i - F i = Matrix.mulVec (B - 1) F i := by
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec]
  rw [show B - 1 = -(lam • A) from rkhsScaledKernel_mul_inv_sub_one z hlam,
    Matrix.neg_mulVec, Matrix.smul_mulVec] at h1
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
  change Matrix.mulVec B F i + Matrix.mulVec B eps i - F i =
    -lam * Matrix.mulVec A F i + Matrix.mulVec B eps i
  linarith

end Representer

section ExactRisk

variable {Z : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Z ℝ]

private lemma trace_smoother_sq_eq_effectiveDim {N : ℕ} (z : Fin N → Z)
    {lam : ℝ} (hlam : 0 < lam) :
    (∑ i : Fin N, ∑ j : Fin N,
      (rkhsScaledKernel H z *
        (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) i j ^ 2) =
      effectiveDim (rkhsScaledKernel H z) lam := by
  set K := rkhsScaledKernel H z
  set A := (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
  have hK_symm : Kᵀ = K := (rkhsScaledKernel_isHermitian z).eq
  have hA_symm : Aᵀ = A := ((rkhsScaledKernel_add_smul_posDef z hlam).inv.isHermitian).eq
  have hdet : IsUnit (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).det :=
    (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).isUnit_iff_isUnit_det.mp
      (rkhsScaledKernel_add_smul_isUnit z hlam)
  have hAK_comm : A * K = K * A := by
    have hleft := Matrix.nonsing_inv_mul _ hdet
    have hright := Matrix.mul_nonsing_inv _ hdet
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hleft
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hright
    calc A * K = (A * K + lam • A) - lam • A := by abel
      _ = (K * A + lam • A) - lam • A := by rw [hleft, hright]
      _ = K * A := by abel
  have hBTB : (K * A)ᵀ * (K * A) = K ^ 2 * A ^ 2 := by
    rw [Matrix.transpose_mul, hA_symm, hK_symm, hAK_comm, Matrix.mul_assoc K A,
      ← Matrix.mul_assoc A K A, hAK_comm, sq, sq]
    simp only [Matrix.mul_assoc]
  rw [effectiveDim_def, ← hBTB, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Exact fixed-design risk decomposition under pairwise uncorrelated zero-mean noise with
common variance $\sigma^2$. -/
theorem thm_krr_exact_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] (z : Fin N → Z) (eps : Fin N → Ω → ℝ)
    (f : H) {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ)
    (hint1 : ∀ i, Integrable (eps i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (eps i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (eps i ω) ^ 2 ∂P = sigma ^ 2)
    (huncorr : ∀ i j, i ≠ j →
      Integrable (fun ω ↦ eps i ω * eps j ω) P ∧ ∫ ω, eps i ω * eps j ω ∂P = 0) :
    fixedDesignRisk H P z eps f hlam =
      (lam ^ 2 / (N : ℝ)) *
          ∑ i : Fin N,
            (Matrix.mulVec (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
              (fun j ↦ f (z j)) i) ^ 2 +
        (sigma ^ 2 / (N : ℝ)) * effectiveDim (rkhsScaledKernel H z) lam := by
  set K := rkhsScaledKernel H z
  set A := (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
  set B := K * A
  set F : Fin N → ℝ := fun j ↦ f (z j)
  set b : Fin N → ℝ := fun i ↦ -lam * Matrix.mulVec A F i
  let v : Fin N → Ω → ℝ := fun i ω ↦ Matrix.mulVec B (fun j ↦ eps j ω) i
  have hv_int : ∀ i, Integrable (v i) P := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint1 j).const_mul (B i j)
  have hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0 := fun i ↦ by
    rw [show v i = fun ω ↦ ∑ j : Fin N, B i j * eps j ω from rfl,
      integral_finsetSum Finset.univ fun j _ ↦ (hint1 j).const_mul (B i j)]
    simp [integral_const_mul, hmean]
  have hprod_int : ∀ j k : Fin N, Integrable (fun ω ↦ eps j ω * eps k ω) P := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; simpa [sq] using hint2 j
    · exact (huncorr j k hjk).1
  have hprod_int_val : ∀ j k : Fin N,
      (∫ ω, eps j ω * eps k ω ∂P) = if j = k then sigma ^ 2 else 0 := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; simpa [sq] using hvar j
    · simp [hjk, (huncorr j k hjk).2]
  have hv2_expand : ∀ i ω, v i ω ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, (B i j * B i k) * (eps j ω * eps k ω) := fun i ω ↦ by
    rw [show v i ω = ∑ j : Fin N, B i j * eps j ω from rfl, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hv2_int : ∀ i, Integrable (fun ω ↦ v i ω ^ 2) P := fun i ↦ by
    simp_rw [hv2_expand]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hprod_int j k).const_mul _
  have hv2_mean : ∀ i, (∫ ω, v i ω ^ 2 ∂P) = ∑ j : Fin N, B i j ^ 2 * sigma ^ 2 := fun i ↦ by
    simp_rw [hv2_expand]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hprod_int j k).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hprod_int j k).const_mul _]
    simp_rw [integral_const_mul, hprod_int_val]; simp [sq]
  have hterm_expand : ∀ i ω,
      (RKHS.krrEstimator H z (fun j ↦ f (z j) + eps j ω) hlam (z i) - f (z i)) ^ 2 =
        b i ^ 2 + 2 * b i * v i ω + v i ω ^ 2 := fun i ω ↦ by
    rw [krrEstimator_sub_target_apply z f (fun j ↦ eps j ω) hlam i]
    change (b i + v i ω) ^ 2 = b i ^ 2 + 2 * b i * v i ω + v i ω ^ 2; ring
  have hterm_int : ∀ i, Integrable
      (fun ω ↦ (RKHS.krrEstimator H z (fun j ↦ f (z j) + eps j ω) hlam (z i) - f (z i)) ^ 2)
      P := fun i ↦ by
    simp_rw [hterm_expand]
    exact ((integrable_const (b i ^ 2)).add ((hv_int i).const_mul (2 * b i))).add (hv2_int i)
  have hterm_mean : ∀ i,
      (∫ ω, (RKHS.krrEstimator H z (fun j ↦ f (z j) + eps j ω) hlam (z i) - f (z i)) ^ 2 ∂P) =
        b i ^ 2 + ∑ j : Fin N, B i j ^ 2 * sigma ^ 2 := fun i ↦ by
    simp_rw [hterm_expand]
    have h12 : Integrable (fun ω ↦ b i ^ 2 + 2 * b i * v i ω) P :=
      (integrable_const (b i ^ 2)).add ((hv_int i).const_mul (2 * b i))
    rw [integral_add h12 (hv2_int i),
      integral_add (integrable_const (b i ^ 2)) ((hv_int i).const_mul (2 * b i)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hv_mean i, mul_zero,
      add_zero, hv2_mean i]
  rw [fixedDesignRisk_def, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  simp_rw [hterm_mean, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
  rw [show (1 / (N : ℝ)) * ∑ i : Fin N, b i ^ 2 =
      (lam ^ 2 / (N : ℝ)) * ∑ i : Fin N, Matrix.mulVec A F i ^ 2 by
    simp_rw [show ∀ i : Fin N, b i ^ 2 = lam ^ 2 * Matrix.mulVec A F i ^ 2 from
      fun i ↦ by dsimp only [b]; ring, ← Finset.mul_sum]; ring,
    show (1 / (N : ℝ)) * ((∑ i : Fin N, ∑ j : Fin N, B i j ^ 2) * sigma ^ 2) =
      (sigma ^ 2 / (N : ℝ)) * effectiveDim K lam by
    rw [trace_smoother_sq_eq_effectiveDim z hlam]; ring]

/-- Exact fixed-design risk identity:
$R_N(f, \lambda) = \frac{\lambda^2}{N}\|(K + \lambda I)^{-1}F\|^2 +
\frac{\sigma^2}{N}\mathrm{df}(\lambda)$. -/
theorem thm_krr_exact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] (z : Fin N → Z) (eps : Fin N → Ω → ℝ) (f : H)
    {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ)
    (hint1 : ∀ i, Integrable (eps i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (eps i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (eps i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (eps i) (eps j) P)) :
    fixedDesignRisk H P z eps f hlam =
      (lam ^ 2 / (N : ℝ)) *
          ∑ i : Fin N,
            (Matrix.mulVec (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
              (fun j ↦ f (z j)) i) ^ 2 +
        (sigma ^ 2 / (N : ℝ)) * effectiveDim (rkhsScaledKernel H z) lam :=
  thm_krr_exact_of_uncorrelated P z eps f hlam sigma hint1 hint2 hmean hvar fun i j hij ↦
    ⟨(hindep hij).integrable_mul (hint1 i) (hint1 j), by
      rw [(hindep hij).integral_fun_mul_eq_mul_integral
        (hint1 i).aestronglyMeasurable (hint1 j).aestronglyMeasurable, hmean i, zero_mul]⟩

end ExactRisk

section BiasBound

variable {Z : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Z ℝ]

/-- RKHS Cauchy-Schwarz inequality on design evaluations: for any $w \in \mathbb{R}^N$ and
$f \in \mathcal{H}$, $(w \cdot F)^2 \le N (w^\top K w) \|f\|_{\mathcal{H}}^2$. -/
theorem dotProduct_sq_le_mul_rkhsScaledKernel {N : ℕ} [NeZero N] (z : Fin N → Z) (f : H)
    (w : Fin N → ℝ) :
    (w ⬝ᵥ fun j ↦ f (z j)) ^ 2 ≤
      (N : ℝ) * (w ⬝ᵥ Matrix.mulVec (rkhsScaledKernel H z) w) * ‖f‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set g_w : H := ∑ j : Fin N, w j • RKHS.kerFun H (z j) 1
  have hinner : inner ℝ g_w f = w ⬝ᵥ fun j ↦ f (z j) := by
    rw [sum_inner]
    simp only [dotProduct, real_inner_smul_left, RKHS.kerFun_inner, RCLike.inner_apply,
      conj_trivial, mul_one]
  have hnorm_sq : ‖g_w‖ ^ 2 = (N : ℝ) * (w ⬝ᵥ Matrix.mulVec (rkhsScaledKernel H z) w) := by
    rw [← dotProduct_rkhsGramMatrix_mulVec z w, rkhsScaledKernel_def, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hcs : |inner ℝ g_w f| ≤ ‖g_w‖ * ‖f‖ := abs_real_inner_le_norm g_w f
  calc (w ⬝ᵥ fun j ↦ f (z j)) ^ 2
      = |inner ℝ g_w f| ^ 2 := by rw [hinner, sq_abs]
    _ ≤ (‖g_w‖ * ‖f‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (inner ℝ g_w f)]) hcs
    _ = (N : ℝ) * (w ⬝ᵥ Matrix.mulVec (rkhsScaledKernel H z) w) * ‖f‖ ^ 2 := by
        rw [mul_pow, hnorm_sq]

/-- Spectral bias bound: $\frac{\lambda^2}{N}\|(K + \lambda I)^{-1}F\|^2 \le
\frac{\lambda}{4}\|f\|_{\mathcal{H}}^2$ for all $f \in \mathcal{H}$ and $\lambda > 0$. -/
theorem thm_krr_bias_bound {N : ℕ} [NeZero N] (z : Fin N → Z) (f : H)
    {lam : ℝ} (hlam : 0 < lam) :
    (lam ^ 2 / (N : ℝ)) *
        ∑ i : Fin N,
          (Matrix.mulVec (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
            (fun j ↦ f (z j)) i) ^ 2 ≤
      (lam / 4) * ‖f‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set K := rkhsScaledKernel H z
  set F : Fin N → ℝ := fun j ↦ f (z j)
  have hK : K.IsHermitian := rkhsScaledKernel_isHermitian z
  have hK_psd : K.PosSemidef := rkhsScaledKernel_posSemidef z
  let s : Fin N → ℝ := hK.eigenvalues
  let U : Matrix (Fin N) (Fin N) ℝ := (hK.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ hK_psd.eigenvalues_nonneg i
  have hU_mul_star : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hK.eigenvectorUnitary
  have hU_star_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hK_diag : K = U * Matrix.diagonal s * Uᵀ := by
    simpa [U, s, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hK.spectral_theorem
  have hKlam_inv : (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      U * Matrix.diagonal (fun i ↦ (s i + lam)⁻¹) * Uᵀ := by
    have hdiag_add : Matrix.diagonal (fun i ↦ s i + lam) =
        Matrix.diagonal s + lam • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    apply Matrix.inv_eq_right_inv
    rw [show K + lam • (1 : Matrix (Fin N) (Fin N) ℝ) =
        U * Matrix.diagonal (fun i ↦ s i + lam) * Uᵀ by
      rw [hdiag_add, Matrix.mul_add, Matrix.add_mul, ← hK_diag, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hU_mul_star]]
    calc (U * Matrix.diagonal (fun i ↦ s i + lam) * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (s i + lam)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ s i + lam) *
            ((Uᵀ * U) * Matrix.diagonal (fun i ↦ (s i + lam)⁻¹))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (s i + lam) * (s i + lam)⁻¹) * Uᵀ := by
          rw [hU_star_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          have hdiag : Matrix.diagonal (fun i ↦ (s i + lam) * (s i + lam)⁻¹) = 1 := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (hs_nonneg i) hlam).ne']
            · simp [hij]
          rw [hdiag, Matrix.mul_one, hU_mul_star]
  set c : Fin N → ℝ := Matrix.mulVec Uᵀ F
  have hinv_norm :
      ∑ i : Fin N, (Matrix.mulVec (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ F i) ^ 2 =
      ∑ i : Fin N, c i ^ 2 / (s i + lam) ^ 2 := by
    have hvec : Matrix.mulVec (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ F =
        Matrix.mulVec U (fun i ↦ (s i + lam)⁻¹ * c i) := by
      rw [hKlam_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext i; simp [c, Matrix.mulVec_diagonal]
    have hdot : ∑ i : Fin N,
        (Matrix.mulVec (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ F i) ^ 2 =
        (Matrix.mulVec U (fun i ↦ (s i + lam)⁻¹ * c i)) ⬝ᵥ
          (Matrix.mulVec U (fun i ↦ (s i + lam)⁻¹ * c i)) := by
      rw [hvec, dotProduct]; simp [sq]
    rw [hdot, dotProduct_mulVec_orthogonal hU_star_mul, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  have hv_quad : ∀ i : Fin N, U.col i ⬝ᵥ Matrix.mulVec K (U.col i) = s i := fun i ↦ by
    rw [← Matrix.mulVec_single_one, hK_diag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hU_star_mul, Matrix.one_mulVec, Matrix.diagonal_mulVec_single]
    simp
  let a : Fin N → ℝ := fun i ↦ if 0 < s i then c i / s i else 0
  let w : Fin N → ℝ := Matrix.mulVec U a
  have hwF : w ⬝ᵥ F = ∑ i : Fin N, if 0 < s i then c i ^ 2 / s i else 0 := by
    have h1 : w ⬝ᵥ F = a ⬝ᵥ c := by
      change (U *ᵥ a) ⬝ᵥ F = a ⬝ᵥ c
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [h1, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hsi : 0 < s i <;> simp [a, hsi, div_mul_eq_mul_div, sq]
  have hwKw : w ⬝ᵥ Matrix.mulVec K w = ∑ i : Fin N, if 0 < s i then c i ^ 2 / s i else 0 := by
    have hKw : Matrix.mulVec K w = Matrix.mulVec U (fun i ↦ s i * a i) := by
      rw [hK_diag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show Matrix.mulVec Uᵀ w = a by
          change Uᵀ *ᵥ (U *ᵥ a) = a; rw [Matrix.mulVec_mulVec, hU_star_mul, Matrix.one_mulVec]]
      congr 1; ext i; simp [Matrix.mulVec_diagonal]
    dsimp only [w] at hKw ⊢
    rw [hKw, dotProduct_mulVec_orthogonal hU_star_mul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hsi : 0 < s i
    · simp only [a, hsi, ↓reduceIte]; field_simp [hsi.ne']
    · simp [a, hsi]
  set S := ∑ i : Fin N, if 0 < s i then c i ^ 2 / s i else 0
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by
    split_ifs with hsi <;> [exact div_nonneg (sq_nonneg _) hsi.le; exact le_rfl]
  have hS_le : S ≤ (N : ℝ) * ‖f‖ ^ 2 := by
    have hS_sq : S ^ 2 ≤ (N : ℝ) * S * ‖f‖ ^ 2 := by
      have hcs := dotProduct_sq_le_mul_rkhsScaledKernel z f w; rwa [hwF, hwKw] at hcs
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · rw [← hS0]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith) hS_pos
  have hmode_bound : ∀ i : Fin N,
      lam ^ 2 * (c i ^ 2 / (s i + lam) ^ 2) ≤
        (lam / 4) * (if 0 < s i then c i ^ 2 / s i else 0) := by
    intro i
    by_cases hsi : 0 < s i
    · simp only [hsi, ↓reduceIte]
      have hdenom_pos : 0 < (s i + lam) ^ 2 := sq_pos_of_pos (add_pos hsi hlam)
      have hfrac : lam ^ 2 * s i / (s i + lam) ^ 2 ≤ lam / 4 := by
        rw [div_le_div_iff₀ hdenom_pos (by positivity)]
        nlinarith [sq_nonneg (s i - lam), mul_nonneg (sq_nonneg lam) (sq_nonneg (s i - lam))]
      calc lam ^ 2 * (c i ^ 2 / (s i + lam) ^ 2)
          = (c i ^ 2 / s i) * (lam ^ 2 * s i / (s i + lam) ^ 2) := by
            field_simp [hsi.ne', hdenom_pos.ne']
        _ ≤ (c i ^ 2 / s i) * (lam / 4) :=
            mul_le_mul_of_nonneg_left hfrac (div_nonneg (sq_nonneg _) hsi.le)
        _ = (lam / 4) * (c i ^ 2 / s i) := by ring
    · simp only [hsi, ↓reduceIte, mul_zero]
      have hcs_i := dotProduct_sq_le_mul_rkhsScaledKernel z f (U.col i)
      change c i ^ 2 ≤ (N : ℝ) * (U.col i ⬝ᵥ Matrix.mulVec K (U.col i)) * ‖f‖ ^ 2 at hcs_i
      rw [hv_quad i, le_antisymm (not_lt.mp hsi) (hs_nonneg i)] at hcs_i
      simp only [mul_zero, zero_mul] at hcs_i
      simp [le_antisymm hcs_i (sq_nonneg _)]
  have hsum_bound :
      lam ^ 2 * ∑ i : Fin N, c i ^ 2 / (s i + lam) ^ 2 ≤ (lam / 4) * S := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hmode_bound i
  rw [hinv_norm]
  calc (lam ^ 2 / (N : ℝ)) * ∑ i : Fin N, c i ^ 2 / (s i + lam) ^ 2
      = (1 / (N : ℝ)) * (lam ^ 2 * ∑ i : Fin N, c i ^ 2 / (s i + lam) ^ 2) := by ring
    _ ≤ (1 / (N : ℝ)) * ((lam / 4) * S) := mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ ≤ (1 / (N : ℝ)) * ((lam / 4) * ((N : ℝ) * ‖f‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_le (by positivity)) (by positivity)
    _ = (lam / 4) * ‖f‖ ^ 2 := by field_simp [hN_pos.ne']

end BiasBound

section MainTheorem

variable {Z : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Z ℝ]

/-- Fixed-design KRR risk upper bound:
$R_N(f, \lambda) \le \frac{\lambda}{4}\|f\|_{\mathcal{H}}^2 +
\frac{\sigma^2}{N}\mathrm{df}(\lambda)$. -/
theorem thm_krr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] (z : Fin N → Z) (eps : Fin N → Ω → ℝ) (f : H)
    {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ)
    (hint1 : ∀ i, Integrable (eps i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (eps i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (eps i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (eps i) (eps j) P)) :
    fixedDesignRisk H P z eps f hlam ≤
      (lam / 4) * ‖f‖ ^ 2 + (sigma ^ 2 / (N : ℝ)) * effectiveDim (rkhsScaledKernel H z) lam := by
  rw [thm_krr_exact P z eps f hlam sigma hint1 hint2 hmean hvar hindep]
  exact add_le_add (thm_krr_bias_bound z f hlam) le_rfl

/-- Direct learner exact fixed-design risk: $R_N(u_{\mathrm{HF}}, \lambda)$. -/
theorem thm_krr_direct_exact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] (z : Fin N → Z) (eps : Fin N → Ω → ℝ)
    (uHF : H) {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ)
    (hint1 : ∀ i, Integrable (eps i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (eps i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (eps i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (eps i) (eps j) P)) :
    fixedDesignRisk H P z eps uHF hlam =
      (lam ^ 2 / (N : ℝ)) *
          ∑ i : Fin N,
            (Matrix.mulVec (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
              (fun j ↦ uHF (z j)) i) ^ 2 +
        (sigma ^ 2 / (N : ℝ)) * effectiveDim (rkhsScaledKernel H z) lam :=
  thm_krr_exact P z eps uHF hlam sigma hint1 hint2 hmean hvar hindep

/-- Direct learner fixed-design risk bound:
$R_N(u_{\mathrm{HF}}, \lambda) \le \frac{\lambda}{4}\|u_{\mathrm{HF}}\|_{\mathcal{H}}^2 +
\frac{\sigma^2}{N}\mathrm{df}(\lambda)$. -/
theorem thm_krr_direct {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] (z : Fin N → Z) (eps : Fin N → Ω → ℝ) (uHF : H)
    {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ)
    (hint1 : ∀ i, Integrable (eps i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (eps i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (eps i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (eps i) (eps j) P)) :
    fixedDesignRisk H P z eps uHF hlam ≤
      (lam / 4) * ‖uHF‖ ^ 2 + (sigma ^ 2 / (N : ℝ)) * effectiveDim (rkhsScaledKernel H z) lam :=
  thm_krr P z eps uHF hlam sigma hint1 hint2 hmean hvar hindep

/-- Pointwise equivalence between residual learning on shifted observations
$y_j - u_{\mathrm{LF}}(z_j) = (u_{\mathrm{HF}}(z_j) + \varepsilon_j) - u_{\mathrm{LF}}(z_j)$
with $u_{\mathrm{LF}}$ added back and direct KRR on the discrepancy
$\delta = u_{\mathrm{HF}} - u_{\mathrm{LF}}$. -/
theorem residualEstimator_sub_uHF_apply {N : ℕ} (z : Fin N → Z) (uHF uLF : H)
    (eps : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) (i : Fin N) :
    (uLF (z i) +
        RKHS.krrEstimator H z (fun j ↦ (uHF (z j) + eps j) - uLF (z j)) hlam (z i)) -
      uHF (z i) =
      RKHS.krrEstimator H z (fun j ↦ (uHF - uLF) (z j) + eps j) hlam (z i) -
        (uHF - uLF) (z i) := by
  rw [show (fun j ↦ (uHF (z j) + eps j) - uLF (z j)) =
      (fun j ↦ (uHF - uLF) (z j) + eps j) from funext fun j ↦ by
    simp only [RKHS.coe_sub, Pi.sub_apply]; ring]
  simp only [RKHS.coe_sub, Pi.sub_apply]; ring

/-- The expected fixed-design squared prediction error of the residual learner
$u_{\mathrm{LF}} + \hat\delta_\lambda$ equals $R_N(u_{\mathrm{HF}} - u_{\mathrm{LF}}, \lambda)$. -/
theorem residualFixedDesignRisk_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (z : Fin N → Z) (eps : Fin N → Ω → ℝ) (uHF uLF : H) {lam : ℝ} (hlam : 0 < lam) :
    (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
      ((uLF (z i) +
          RKHS.krrEstimator H z (fun j ↦ (uHF (z j) + eps j ω) - uLF (z j)) hlam (z i)) -
        uHF (z i)) ^ 2 ∂P) =
      fixedDesignRisk H P z eps (uHF - uLF) hlam := by
  rw [fixedDesignRisk_def]
  congr 1 with ω; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [residualEstimator_sub_uHF_apply z uHF uLF (fun j ↦ eps j ω) hlam i]

/-- Residual learner exact fixed-design risk:
$R_N(u_{\mathrm{HF}} - u_{\mathrm{LF}}, \lambda)$. -/
theorem thm_krr_residual_exact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] (z : Fin N → Z) (eps : Fin N → Ω → ℝ)
    (uHF uLF : H) {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ)
    (hint1 : ∀ i, Integrable (eps i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (eps i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (eps i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (eps i) (eps j) P)) :
    fixedDesignRisk H P z eps (uHF - uLF) hlam =
      (lam ^ 2 / (N : ℝ)) *
          ∑ i : Fin N,
            (Matrix.mulVec (rkhsScaledKernel H z + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
              (fun j ↦ (uHF - uLF) (z j)) i) ^ 2 +
        (sigma ^ 2 / (N : ℝ)) * effectiveDim (rkhsScaledKernel H z) lam :=
  thm_krr_exact P z eps (uHF - uLF) hlam sigma hint1 hint2 hmean hvar hindep

/-- Residual learner fixed-design risk bound:
$R_N(u_{\mathrm{HF}} - u_{\mathrm{LF}}, \lambda) \le
\frac{\lambda}{4}\|u_{\mathrm{HF}} - u_{\mathrm{LF}}\|_{\mathcal{H}}^2 +
\frac{\sigma^2}{N}\mathrm{df}(\lambda)$. -/
theorem thm_krr_residual {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] (z : Fin N → Z) (eps : Fin N → Ω → ℝ)
    (uHF uLF : H) {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ)
    (hint1 : ∀ i, Integrable (eps i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (eps i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (eps i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (eps i) (eps j) P)) :
    fixedDesignRisk H P z eps (uHF - uLF) hlam ≤
      (lam / 4) * ‖uHF - uLF‖ ^ 2 +
        (sigma ^ 2 / (N : ℝ)) * effectiveDim (rkhsScaledKernel H z) lam :=
  thm_krr P z eps (uHF - uLF) hlam sigma hint1 hint2 hmean hvar hindep

/-- Residual learner prediction risk bound written directly in terms of
$u_{\mathrm{LF}} + \hat\delta_\lambda$. -/
theorem thm_krr_residual_learner {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] (z : Fin N → Z) (eps : Fin N → Ω → ℝ)
    (uHF uLF : H) {lam : ℝ} (hlam : 0 < lam) (sigma : ℝ)
    (hint1 : ∀ i, Integrable (eps i) P)
    (hint2 : ∀ i, Integrable (fun ω ↦ (eps i ω) ^ 2) P)
    (hmean : ∀ i, ∫ ω, eps i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (eps i ω) ^ 2 ∂P = sigma ^ 2)
    (hindep : Pairwise (fun i j ↦ IndepFun (eps i) (eps j) P)) :
    (∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
      ((uLF (z i) +
          RKHS.krrEstimator H z (fun j ↦ (uHF (z j) + eps j ω) - uLF (z j)) hlam (z i)) -
        uHF (z i)) ^ 2 ∂P) ≤
      (lam / 4) * ‖uHF - uLF‖ ^ 2 +
        (sigma ^ 2 / (N : ℝ)) * effectiveDim (rkhsScaledKernel H z) lam := by
  rw [residualFixedDesignRisk_eq]
  exact thm_krr_residual P z eps uHF uLF hlam sigma hint1 hint2 hmean hvar hindep

end MainTheorem

end Papers.arxiv_2602_01176
