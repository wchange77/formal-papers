module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "Blind
   Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown Kernels",
   arXiv:2411.00893 (v1), https://arxiv.org/abs/2411.00893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2411_00893.Defs

/-!
# Optimization Theory, KKT Optimality, and Parameter Recovery for Blind ToF Imaging

Formalization of the blind super-resolved Time-of-Flight (ToF) optimization theory in Section 4
and the PSNR metric in Section 5 of `arXiv:2411.00893v1` (Ruiming Guo and Ayush Bhandari, *Blind
Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown Kernels*), using
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

1. **Global objective, circulant symmetry, MSE, and PSNR (`SBD.tex:519-558, 750-754`)**:
   `globalObjective_nonneg`, `globalObjective_eq_zero_iff`, `globalObjective_eq_mul_mse`,
   `circConv_comm`, `globalObjective_ratio_eq`, `mse_nonneg`, `mse_symm`, `mse_eq_zero_iff`,
   `psnr_antitone_mse`, `psnr_smul`.
2. **Sub-problem P1 linearization and least-squares initialization (`SBD.tex:559-607`)**:
   `vMat_mulVec_eq_evalPolyVec`, `p1Linear_residual_eq`, `p1LinearObjective_eq`,
   `p1Linear_eq_ratio_of_self`, `p1MatC_mulVec_eq`, `p1MatC_objective_eq`,
   `p1InitialEstimate_isLeastSquaresSol`, `p1InitialEstimate_isLeastSquares`.
3. **Parseval normalization and KKT saddle-point optimality (`SBD.tex:608-652`)**:
   `parsevalInner_eq_dotProduct`, `parsevalInner_eq_one_iff_sum`, `isUnit_kktMatrix_iff`,
   `kkt_sol_optimal`, `kkt_unique_minimizer`, `p1_kkt_optimality`.
4. **Residue amplitude formula and delay branch erratum (`SBD.tex:575-581`)**:
   `derivative_qPolyOfNodes_inv`, `residueAmplitude_eq`, `residueAmplitude_smul`,
   `residueAmplitude_onGrid_zero`, `delayFromNode`, `delayFromNode_pronyNodes`,
   `delay_log_estimate_half_interval`, `delay_log_estimate_false`,
   `delay_log_estimate_counterexample`.
5. **Sub-problem P2 kernel least-squares optimality and singular guard (`SBD.tex:677-684`)**:
   `p2LeastSquaresUpdate_isLeastSquaresSol`, `p2LeastSquaresUpdate_isLeastSquares`,
   `p2LeastSquaresUpdate_singular_counterexample`.
6. **Non-vacuity witness (`N = 3, K = 1`)**: `optimization_nonvacuous`.

## Formalization Notes

* Delay estimation `\eqref{eq:parameter estimates}` (`SBD.tex:578`): the formula
  $\tau_{\mathbf{r}}[k] = -\frac{\tau}{2\pi}\mathrm{Im}(\log u_k)$ under the principal logarithm
  branch $\mathrm{Im}(\log z) \in (-\pi, \pi]$ fails for every $\tau > 0$ and every
  $\tau_{\mathbf{r}}[k] \in [\tau/2, \tau)$ (`delay_log_estimate_false`). The sharp repair
  `delayFromNode` wraps negative values into $[0, \tau)$ (`delayFromNode_pronyNodes`).
-/

public section

namespace Papers.arxiv_2411_00893

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Polynomial Real
open Complex

/-! ### 1. Global objective, circulant symmetry, MSE, and PSNR -/

/-- Nonnegativity of the blind deconvolution data-fidelity objective. -/
theorem globalObjective_nonneg {N : ℕ} (g φ d : Fin N → ℂ) : 0 ≤ globalObjective g φ d := by
  rw [globalObjective_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing of `globalObjective g φ d` characterizes exact circular convolution recovery
`circConv φ d = g`. -/
theorem globalObjective_eq_zero_iff {N : ℕ} (g φ d : Fin N → ℂ) :
    globalObjective g φ d = 0 ↔ circConv φ d = g := by
  rw [globalObjective_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun m ↦ ?_, fun h m _ ↦ by
    rw [h, sub_self, norm_zero, zero_pow two_ne_zero]⟩
  have hm := h m (Finset.mem_univ m)
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hm; exact hm.symm

/-- Exact relation `globalObjective g φ d = N * mse g (circConv φ d)` between squared residual
norm and mean-squared error. -/
theorem globalObjective_eq_mul_mse {N : ℕ} (g φ d : Fin N → ℂ) :
    globalObjective g φ d = (N : ℝ) * mse g (circConv φ d) := by
  rw [globalObjective_def, mse_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Commutativity of circular convolution `circConv` on `Fin N → ℂ`. -/
theorem circConv_comm {N : ℕ} (f g : Fin N → ℂ) : circConv f g = circConv g f := by
  rcases N with _ | N
  · ext n; exact n.elim0
  · ext n; simp only [circConv_apply]; rw [← Equiv.sum_comp (Equiv.subLeft n)]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Rational-substitution form of `globalObjective g φ d` when `d` evaluates `P / Q` at the `N`-th
roots of unity `xi N n.val`. -/
theorem globalObjective_ratio_eq {N : ℕ} (g φ d : Fin N → ℂ) (P Q : ℂ[X])
    (hd : ∀ n : Fin N, d n = P.eval (xi N n.val) / Q.eval (xi N n.val)) :
    globalObjective g φ d =
      ∑ m : Fin N,
        ‖g m - ∑ n : Fin N, Matrix.circulant φ m n *
          (P.eval (xi N n.val) / Q.eval (xi N n.val))‖ ^ 2 := by
  rw [globalObjective_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [circConv_def, Matrix.mulVec, dotProduct]; simp_rw [hd]

/-- Nonnegativity of mean-squared error `mse`. -/
theorem mse_nonneg {N : ℕ} (x y : Fin N → ℂ) : 0 ≤ mse x y := by
  rw [mse_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Symmetry of mean-squared error `mse x y = mse y x`. -/
theorem mse_symm {N : ℕ} (x y : Fin N → ℂ) : mse x y = mse y x := by
  rw [mse_def, mse_def]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_sub_rev]

/-- Definiteness of `mse x y` for `N > 0`: `mse x y = 0 ↔ x = y`. -/
theorem mse_eq_zero_iff {N : ℕ} (hN : 0 < N) (x y : Fin N → ℂ) : mse x y = 0 ↔ x = y := by
  have hNr : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [mse_def, mul_eq_zero, or_iff_right hNr,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h n _ ↦ by
    rw [h, sub_self, norm_zero, zero_pow two_ne_zero]⟩
  have hn := h n (Finset.mem_univ n); rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hn

/-- Antitonicity of `psnr` in positive mean-squared error. -/
theorem psnr_antitone_mse {N : ℕ} [NeZero N] (x y₁ y₂ : Fin N → ℂ)
    (hpos : 0 < mse x y₁) (hle : mse x y₁ ≤ mse x y₂) : psnr x y₂ ≤ psnr x y₁ := by
  rw [psnr_def, psnr_def]
  set S : ℝ := Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖x n‖ ^ 2
  rcases eq_or_lt_of_le (Finset.le_sup'_of_le (fun n ↦ ‖x n‖ ^ 2)
      (Finset.mem_univ 0) (sq_nonneg _)) with hS0 | hSpos
  · rw [show S = 0 from hS0.symm, zero_div, zero_div, Real.logb_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.logb_le_logb_of_le (by norm_num) (div_pos hSpos (lt_of_lt_of_le hpos hle))
      (div_le_div_of_nonneg_left hSpos.le hpos hle)

/-- Scale invariance of `psnr` under joint nonzero scalar multiplication. -/
theorem psnr_smul {N : ℕ} [NeZero N] {c : ℂ} (hc : c ≠ 0) (x y : Fin N → ℂ) :
    psnr (c • x) (c • y) = psnr x y := by
  rw [psnr_def, psnr_def]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖(c • x) n‖ ^ 2) =
      ‖c‖ ^ 2 * Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖x n‖ ^ 2 := by
    have hsmul : (fun n : Fin N ↦ ‖(c • x) n‖ ^ 2) = fun n ↦ ‖c‖ ^ 2 * ‖x n‖ ^ 2 := by
      ext n; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [hsmul]
    refine le_antisymm (Finset.sup'_le _ _ fun n hn ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ‖x k‖ ^ 2) hn) (sq_nonneg _)) ?_
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ‖x k‖ ^ 2)
    rw [hmax]; exact Finset.le_sup' (fun j ↦ ‖c‖ ^ 2 * ‖x j‖ ^ 2) hk
  have hmse : mse (c • x) (c • y) = ‖c‖ ^ 2 * mse x y := by
    rw [mse_def, mse_def]
    have hterm : (∑ n : Fin N, ‖(c • x) n - (c • y) n‖ ^ 2) =
        ‖c‖ ^ 2 * ∑ n : Fin N, ‖x n - y n‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow]
    rw [hterm]; ring
  rw [hsup, hmse, mul_div_mul_left _ _ hc2]

/-! ### 2. P1 linearization equivalence and initial least-squares estimate -/

/-- Evaluation identity linking the scaled inverse-DFT Vandermonde matrix `vMat` with polynomial
evaluation `evalPolyVec` at `xi N n.val`. -/
theorem vMat_mulVec_eq_evalPolyVec {N d : ℕ} (c : Fin d → ℂ) (n : Fin N) :
    (vMat N d *ᵥ c) n = (N : ℂ)⁻¹ * evalPolyVec c (xi N n.val) := by
  rw [Matrix.mulVec, dotProduct, evalPolyVec_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vMat_apply, xi_def, xi_def, ← Complex.exp_nat_mul]
  have hexp : (k.val : ℂ) * (2 * Real.pi * Complex.I * ((n.val : ℤ) : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * (((n.val * k.val : ℤ) : ℂ)) / (N : ℂ) := by push_cast; ring
  rw [hexp]; ring

private lemma invDiagMat_mulVec_apply {N K : ℕ} (qj : Fin (K + 1) → ℂ) (w : Fin N → ℂ)
    (n : Fin N) :
    (invDiagMat qj *ᵥ w) n = (N : ℂ) * w n / evalPolyVec qj (xi N n.val) := by
  rw [invDiagMat_def, Matrix.mulVec_diagonal, vMat_mulVec_eq_evalPolyVec, mul_inv_rev, inv_inv]
  ring

/-- Pointwise residual identity showing that `p1MatA *ᵥ q - p1MatB *ᵥ p` reproduces the linearized
polynomial ratio in the Steiglitz–McBride subproblem. -/
theorem p1Linear_residual_eq {N K : ℕ} (φ g d0 : Fin N → ℂ) (qj q : Fin (K + 1) → ℂ)
    (p : Fin K → ℂ) (m : Fin N) :
    p1Residual φ g d0 m + (p1MatA φ d0 qj *ᵥ q - p1MatB φ qj *ᵥ p) m =
      p1Residual φ g d0 m +
        ∑ n : Fin N, Matrix.circulant φ m n *
          ((d0 n * evalPolyVec q (xi N n.val) - evalPolyVec p (xi N n.val)) /
            evalPolyVec qj (xi N n.val)) := by
  congr 1; rw [Pi.sub_apply, p1MatA_def, p1MatB_def]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [← Pi.sub_apply, ← Matrix.mulVec_sub, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
  rw [Pi.sub_apply, invDiagMat_mulVec_apply, invDiagMat_mulVec_apply,
    Matrix.mulVec_diagonal, vMat_mulVec_eq_evalPolyVec, vMat_mulVec_eq_evalPolyVec]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos n).ne'
  field_simp [hNc]

/-- Objective equivalence between the matrix form `(p1MatA, p1MatB)` and the pointwise polynomial
ratio linearization of sub-problem P1. -/
theorem p1LinearObjective_eq {N K : ℕ} (φ g d0 : Fin N → ℂ) (qj q : Fin (K + 1) → ℂ)
    (p : Fin K → ℂ) :
    ∑ m : Fin N, ‖p1Residual φ g d0 m + (p1MatA φ d0 qj *ᵥ q - p1MatB φ qj *ᵥ p) m‖ ^ 2 =
      ∑ m : Fin N, ‖p1Residual φ g d0 m +
        ∑ n : Fin N, Matrix.circulant φ m n *
          ((d0 n * evalPolyVec q (xi N n.val) - evalPolyVec p (xi N n.val)) /
            evalPolyVec qj (xi N n.val))‖ ^ 2 :=
  Finset.sum_congr rfl fun m _ ↦ by rw [p1Linear_residual_eq]

/-- Fixed-point consistency of the P1 linearization: when `qj = q` and `q` has no roots at the
`N`-th roots of unity, the linearized residual equals the exact nonlinear rational residual
`g - circConv φ (p / q)`. -/
theorem p1Linear_eq_ratio_of_self {N K : ℕ} (φ g d0 : Fin N → ℂ) (q : Fin (K + 1) → ℂ)
    (p : Fin K → ℂ) (hq : ∀ n : Fin N, evalPolyVec q (xi N n.val) ≠ 0) :
    p1Residual φ g d0 + p1MatA φ d0 q *ᵥ q - p1MatB φ q *ᵥ p =
      g - circConv φ (fun n ↦ evalPolyVec p (xi N n.val) / evalPolyVec q (xi N n.val)) := by
  ext m; have hres := p1Linear_residual_eq φ g d0 q q p m; rw [add_sub_assoc]
  change p1Residual φ g d0 m + (p1MatA φ d0 q *ᵥ q - p1MatB φ q *ᵥ p) m =
    g m - circConv φ (fun n ↦ evalPolyVec p (xi N n.val) / evalPolyVec q (xi N n.val)) m
  rw [hres, p1Residual_apply, circConv_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hsum : (∑ n : Fin N, Matrix.circulant φ m n *
      ((d0 n * evalPolyVec q (xi N n.val) - evalPolyVec p (xi N n.val)) /
        evalPolyVec q (xi N n.val))) =
      (∑ n : Fin N, Matrix.circulant φ m n * d0 n) -
        ∑ n : Fin N, Matrix.circulant φ m n *
          (evalPolyVec p (xi N n.val) / evalPolyVec q (xi N n.val)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by have hqn := hq n; field_simp [hqn]
  rw [hsum]; ring

/-- Block-matrix vector action `-p1MatC φ d0 qj *ᵥ Sum.elim q p = p1MatA φ d0 qj *ᵥ q -
p1MatB φ qj *ᵥ p`. -/
theorem p1MatC_mulVec_eq {N K : ℕ} (φ d0 : Fin N → ℂ) (qj q : Fin (K + 1) → ℂ)
    (p : Fin K → ℂ) :
    -(p1MatC φ d0 qj *ᵥ Sum.elim q p) = p1MatA φ d0 qj *ᵥ q - p1MatB φ qj *ᵥ p := by
  ext m; rw [Pi.neg_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [p1MatC_inl, p1MatC_inr, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]; ring

/-- Squared-norm objective equivalence between `p1MatC` and `(p1MatA, p1MatB)`. -/
theorem p1MatC_objective_eq {N K : ℕ} (φ g d0 : Fin N → ℂ) (qj q : Fin (K + 1) → ℂ)
    (p : Fin K → ℂ) :
    ∑ m : Fin N, ‖p1Residual φ g d0 m - (p1MatC φ d0 qj *ᵥ Sum.elim q p) m‖ ^ 2 =
      ∑ m : Fin N, ‖p1Residual φ g d0 m + (p1MatA φ d0 qj *ᵥ q - p1MatB φ qj *ᵥ p) m‖ ^ 2 := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm := congrFun (p1MatC_mulVec_eq φ d0 qj q p) m
  rw [Pi.neg_apply] at hm; rw [sub_eq_add_neg, hm]

private lemma norm_sq_toEuclideanLin_sub_circulant {N : ℕ} (φ g d : Fin N → ℂ) :
    ‖(Matrix.circulant φ).toEuclideanLin (WithLp.toLp 2 d) - WithLp.toLp 2 g‖ ^ 2 =
      globalObjective g φ d := by
  rw [EuclideanSpace.norm_sq_eq, globalObjective_def]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      circConv_def, norm_sub_rev]

/-- When `gramMatrix (Matrix.circulant φ)` is invertible, `p1InitialEstimate φ g` is a
Euclidean least-squares solution to `Matrix.circulant φ *ᵥ d = g`. -/
theorem p1InitialEstimate_isLeastSquaresSol {N : ℕ} (φ g : Fin N → ℂ)
    (hG : IsUnit (gramMatrix (Matrix.circulant φ))) :
    (Matrix.circulant φ).IsLeastSquaresSol (WithLp.toLp 2 g)
      (WithLp.toLp 2 (p1InitialEstimate φ g)) := by
  classical
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    p1InitialEstimate_def, ← gramMatrix_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mulVec]

/-- Normal orthogonality, Euclidean least-squares optimality, and uniqueness of the initial P1
deconvolution estimate `p1InitialEstimate φ g` when `gramMatrix (Matrix.circulant φ)` is
invertible. -/
theorem p1InitialEstimate_isLeastSquares {N : ℕ} (φ g : Fin N → ℂ)
    (hG : IsUnit (gramMatrix (Matrix.circulant φ))) :
    (Matrix.circulant φ)ᴴ *ᵥ p1Residual φ g (p1InitialEstimate φ g) = 0 ∧
      (Matrix.circulant φ).IsLeastSquaresSol (WithLp.toLp 2 g)
        (WithLp.toLp 2 (p1InitialEstimate φ g)) ∧
      (∀ d : Fin N → ℂ, globalObjective g φ (p1InitialEstimate φ g) ≤ globalObjective g φ d) ∧
      (∀ d : Fin N → ℂ,
        globalObjective g φ d ≤ globalObjective g φ (p1InitialEstimate φ g) →
          d = p1InitialEstimate φ g) := by
  classical
  have hsol := p1InitialEstimate_isLeastSquaresSol φ g hG
  have hnorm : ((Matrix.circulant φ)ᴴ * Matrix.circulant φ) *ᵥ p1InitialEstimate φ g =
      (Matrix.circulant φ)ᴴ *ᵥ g := by
    simpa only [WithLp.ofLp_toLp] using Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hsol
  have horth : (Matrix.circulant φ)ᴴ *ᵥ p1Residual φ g (p1InitialEstimate φ g) = 0 := by
    rw [p1Residual_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
  have hmin : ∀ d : Fin N → ℂ,
      globalObjective g φ (p1InitialEstimate φ g) ≤ globalObjective g φ d := fun d ↦ by
    rw [← norm_sq_toEuclideanLin_sub_circulant, ← norm_sq_toEuclideanLin_sub_circulant]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((Matrix.isLeastSquaresSol_iff.mp hsol) (WithLp.toLp 2 d))
  refine ⟨horth, hsol, hmin, fun d hd ↦ ?_⟩
  have hdsol : (Matrix.circulant φ).IsLeastSquaresSol (WithLp.toLp 2 g) (WithLp.toLp 2 d) := by
    rw [Matrix.isLeastSquaresSol_iff]; intro y
    have hle : ‖(Matrix.circulant φ).toEuclideanLin (WithLp.toLp 2 d) - WithLp.toLp 2 g‖ ≤
        ‖(Matrix.circulant φ).toEuclideanLin (WithLp.toLp 2 (p1InitialEstimate φ g)) -
          WithLp.toLp 2 g‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        simpa only [norm_sq_toEuclideanLin_sub_circulant] using hd)
    exact hle.trans ((Matrix.isLeastSquaresSol_iff.mp hsol) y)
  have hdnorm : ((Matrix.circulant φ)ᴴ * Matrix.circulant φ) *ᵥ d =
      (Matrix.circulant φ)ᴴ *ᵥ g := by
    simpa only [WithLp.ofLp_toLp] using Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hdsol
  calc d = ((gramMatrix (Matrix.circulant φ))⁻¹ * gramMatrix (Matrix.circulant φ)) *ᵥ d := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mulVec]
    _ = (gramMatrix (Matrix.circulant φ))⁻¹ *ᵥ
          (((Matrix.circulant φ)ᴴ * Matrix.circulant φ) *ᵥ d) := by
        rw [gramMatrix_def, Matrix.mulVec_mulVec]
    _ = p1InitialEstimate φ g := by rw [hdnorm, p1InitialEstimate_def]

/-! ### 3. Parseval normalization and KKT saddle-point optimality -/

private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t ↦ ∑ j ∈ s, f j t) ∧
      ∫ t in a..b, ∑ j ∈ s, f j t = ∑ j ∈ s, ∫ t in a..b, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const, intervalIntegral.integral_zero]
  | insert i s hi ih =>
    have hc : Continuous (fun t ↦ ∑ j ∈ insert i s, f j t) := by
      simp only [Finset.sum_insert hi]; exact (hf i).add ih.1
    refine ⟨hc, ?_⟩
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hf i).intervalIntegrable _ _) (ih.1.intervalIntegrable _ _),
      ih.2]

private lemma intervalIntegral_cexp_int_mul_I (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp [intervalIntegral.integral_const, sub_zero]
  · have hmI : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ ((m : ℂ) * Complex.I)⁻¹ *
      Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * Complex.I * (t : ℂ))
          ((m : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) θ :=
        (Complex.ofRealCLM.hasDerivAt).const_mul ((m : ℂ) * Complex.I)
      convert (h1.cexp).const_mul (((m : ℂ) * Complex.I)⁻¹) using 1
      simp only [Complex.ofReal_one, mul_one]; field_simp [hmI]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hper : (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hper, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

/-- Parseval identity on the unit circle showing that `parsevalInner q0 q1` equals the complex
Euclidean inner product `∑ k, star (q0 k) * q1 k`. -/
theorem parsevalInner_eq_dotProduct {d : ℕ} (q0 q1 : Fin d → ℂ) :
    parsevalInner q0 q1 = ∑ k : Fin d, star (q0 k) * q1 k := by
  rw [parsevalInner_def]
  let gterm : Fin d × Fin d → ℝ → ℂ := fun p θ ↦
    (star (q0 p.1) * q1 p.2) *
      Complex.exp (((((p.1.val : ℤ) - (p.2.val : ℤ) : ℤ) : ℂ)) * Complex.I * (θ : ℂ))
  have hfun : (fun θ : ℝ ↦
      star (evalPolyVec q0 (Complex.exp (-Complex.I * (θ : ℂ)))) *
        evalPolyVec q1 (Complex.exp (-Complex.I * (θ : ℂ)))) =
      fun θ : ℝ ↦ ∑ p : Fin d × Fin d, gterm p θ := by
    ext θ
    rw [evalPolyVec_apply, evalPolyVec_apply, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hstar : star (Complex.exp (-Complex.I * (θ : ℂ)) ^ k.val) =
        Complex.exp ((k.val : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [star_pow, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg, ← Complex.exp_nat_mul]; congr 1; ring
    have hpow : Complex.exp (-Complex.I * (θ : ℂ)) ^ l.val =
        Complex.exp (-(l.val : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hcomb : Complex.exp ((k.val : ℂ) * Complex.I * (θ : ℂ)) *
        Complex.exp (-(l.val : ℂ) * Complex.I * (θ : ℂ)) =
        Complex.exp (((((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ)) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [star_mul]
    calc (star (Complex.exp (-Complex.I * (θ : ℂ)) ^ k.val) * star (q0 k)) *
          (q1 l * Complex.exp (-Complex.I * (θ : ℂ)) ^ l.val)
        = (star (q0 k) * q1 l) * (star (Complex.exp (-Complex.I * (θ : ℂ)) ^ k.val) *
            Complex.exp (-Complex.I * (θ : ℂ)) ^ l.val) := by ring
      _ = gterm (k, l) θ := by dsimp only [gterm]; rw [hstar, hpow, hcomb]
  have hint := (intervalIntegral_finset_sum_cont Finset.univ gterm (a := 0) (b := 2 * Real.pi)
    fun p ↦ continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).2
  rw [hfun, hint]
  simp_rw [gterm, intervalIntegral.integral_const_mul, intervalIntegral_cexp_int_mul_I]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only
  have hcollapse : (∑ l : Fin d, (star (q0 k) * q1 l) *
      if (k.val : ℤ) - (l.val : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
      (star (q0 k) * q1 k) * (2 * Real.pi : ℂ) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [show (k.val : ℤ) - (l.val : ℤ) ≠ 0 from fun h ↦ hlk.symm (Fin.ext (by omega))]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne'
  rw [hcollapse]; field_simp [hpi]

/-- Equivalence between the circle normalization `parsevalInner q0 q1 = 1` and the block KKT
feasibility condition `∑ i, star (Sum.elim q0 0 i) * Sum.elim q1 p1 i = 1`. -/
theorem parsevalInner_eq_one_iff_sum {K : ℕ} (q0 q1 : Fin (K + 1) → ℂ) (p1 : Fin K → ℂ) :
    parsevalInner q0 q1 = 1 ↔
      ∑ i : Fin (K + 1) ⊕ Fin K,
        star (Sum.elim q0 (0 : Fin K → ℂ) i) * Sum.elim q1 p1 i = 1 := by
  rw [parsevalInner_eq_dotProduct, Fintype.sum_sum_type]; simp

private lemma sum_star_mul_conjTranspose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) (x y : n → ℂ) :
    ∑ i : n, star (x i) * ((Cᴴ * C) *ᵥ y) i =
      ∑ k : m, star ((C *ᵥ x) k) * (C *ᵥ y) k := by
  calc ∑ i : n, star (x i) * ((Cᴴ * C) *ᵥ y) i
      = ∑ i : n, star (x i) * ∑ j : m, star (C j i) * (C *ᵥ y) j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
          simp [Matrix.conjTranspose_apply]
    _ = ∑ j : m, (∑ i : n, star (x i) * star (C j i)) * (C *ᵥ y) j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k : m, star ((C *ᵥ x) k) * (C *ᵥ y) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; rw [Matrix.mulVec, dotProduct, star_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, mul_comm]

private lemma kktMatrix_mulVec_inl {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) (x0 x : n → ℂ) (lam : ℂ) (i : n) :
    (kktMatrix C x0 *ᵥ Sum.elim x (fun _ ↦ lam)) (Sum.inl i) =
      ((Cᴴ * C) *ᵥ x) i + lam * x0 i := by
  rw [kktMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, gramMatrix_def]
  rw [← dotProduct, ← Matrix.mulVec, mul_comm lam]

private lemma kktMatrix_mulVec_inr {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) (x0 x : n → ℂ) (lam : ℂ) (u : Unit) :
    (kktMatrix C x0 *ᵥ Sum.elim x (fun _ ↦ lam)) (Sum.inr u) = ∑ j : n, star (x0 j) * x j := by
  rw [kktMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp

/-- Nonsingularity characterization of the KKT saddle-point block matrix `kktMatrix C x0`:
it is invertible if and only if `x0 ≠ 0` and `ker C ∩ {x0}⊥ = {0}`. -/
theorem isUnit_kktMatrix_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (x0 : n → ℂ) :
    IsUnit (kktMatrix C x0) ↔
      x0 ≠ 0 ∧ ∀ v : n → ℂ, C *ᵥ v = 0 → (∑ i : n, star (x0 i) * v i = 0) → v = 0 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine ⟨fun hinj ↦ ?_, fun ⟨hx0, hker⟩ ↦ ?_⟩
  · refine ⟨fun hx0 ↦ ?_, fun v hv horth ↦ ?_⟩
    · have h0 : kktMatrix C x0 *ᵥ Sum.elim (0 : n → ℂ) (fun _ ↦ (1 : ℂ)) =
          kktMatrix C x0 *ᵥ 0 := by
        ext i; rcases i with i | u <;> simp [kktMatrix_mulVec_inl, kktMatrix_mulVec_inr, hx0]
      have h1 := congrFun (hinj h0) (Sum.inr ()); simp at h1
    · have h0 : kktMatrix C x0 *ᵥ Sum.elim v (fun _ ↦ (0 : ℂ)) = kktMatrix C x0 *ᵥ 0 := by
        ext i; rcases i with i | u
        · rw [kktMatrix_mulVec_inl, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Pi.zero_apply,
            zero_mul, add_zero, Matrix.mulVec_zero, Pi.zero_apply]
        · rw [kktMatrix_mulVec_inr, horth, Matrix.mulVec_zero, Pi.zero_apply]
      ext i; exact congrFun (hinj h0) (Sum.inl i)
  · intro w₁ w₂ hw
    have hdiff : kktMatrix C x0 *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
    let v : n → ℂ := (w₁ - w₂) ∘ Sum.inl
    let μ : ℂ := (w₁ - w₂) (Sum.inr ())
    have hdecomp : w₁ - w₂ = Sum.elim v (fun _ ↦ μ) := by ext i; rcases i with i | ⟨⟩ <;> rfl
    rw [hdecomp] at hdiff
    have hinl : ∀ i : n, ((Cᴴ * C) *ᵥ v) i + μ * x0 i = 0 := fun i ↦ by
      simpa [kktMatrix_mulVec_inl] using congrFun hdiff (Sum.inl i)
    have hinr : ∑ j : n, star (x0 j) * v j = 0 := by
      simpa [kktMatrix_mulVec_inr] using congrFun hdiff (Sum.inr ())
    have hsplit : (∑ i : n, star (v i) * ((Cᴴ * C) *ᵥ v) i) +
        μ * star (∑ i : n, star (x0 i) * v i) = 0 := by
      calc _ = (∑ i : n, star (v i) * ((Cᴴ * C) *ᵥ v) i) +
              ∑ i : n, star (v i) * (μ * x0 i) := by
                congr 1; rw [star_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star]; ring
        _ = ∑ i : n, star (v i) * (((Cᴴ * C) *ᵥ v) i + μ * x0 i) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hinl i, mul_zero]
    rw [hinr, star_zero, mul_zero, add_zero, sum_star_mul_conjTranspose_mulVec] at hsplit
    have hnormsum : (∑ k : m, ((‖(C *ᵥ v) k‖ ^ 2 : ℝ) : ℂ)) = 0 :=
      Eq.trans (Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl) hsplit
    have hreal : (∑ k : m, ‖(C *ᵥ v) k‖ ^ 2) = 0 := by exact_mod_cast hnormsum
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hreal
    have hCv : C *ᵥ v = 0 := by
      ext k; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hreal k (Finset.mem_univ k)))
    have hv : v = 0 := hker v hCv hinr
    have hμ : μ = 0 := by
      obtain ⟨i, hi⟩ : ∃ i : n, x0 i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hx0 (funext hnone)
      have hi0 := hinl i
      rw [hv, Matrix.mulVec_zero, Pi.zero_apply, zero_add, mul_eq_zero] at hi0
      exact hi0.resolve_right hi
    exact sub_eq_zero.mp (by rw [hdecomp, hv, hμ]; ext i; rcases i with i | ⟨⟩ <;> rfl)

/-- Global optimality and Pythagoras excess identity for any solution `(x, lam)` to the linear
KKT system `kktMatrix C x0 *ᵥ Sum.elim x (fun _ ↦ lam) = kktRhs C u`. -/
theorem kkt_sol_optimal {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) (x0 : n → ℂ) (u : m → ℂ) (x : n → ℂ) (lam : ℂ)
    (hkkt : kktMatrix C x0 *ᵥ Sum.elim x (fun _ ↦ lam) = kktRhs C u) :
    (∑ i : n, star (x0 i) * x i = 1) ∧
      (∀ y : n → ℂ, (∑ i : n, star (x0 i) * y i = 1) →
        ∑ k : m, ‖u k - (C *ᵥ y) k‖ ^ 2 =
          ∑ k : m, ‖u k - (C *ᵥ x) k‖ ^ 2 + ∑ k : m, ‖(C *ᵥ (y - x)) k‖ ^ 2) ∧
      (∀ y : n → ℂ, (∑ i : n, star (x0 i) * y i = 1) →
        ∑ k : m, ‖u k - (C *ᵥ x) k‖ ^ 2 ≤ ∑ k : m, ‖u k - (C *ᵥ y) k‖ ^ 2) := by
  have hfeas : ∑ i : n, star (x0 i) * x i = 1 := by
    simpa [kktMatrix_mulVec_inr] using congrFun hkkt (Sum.inr ())
  have hstat : ∀ i : n, (Cᴴ *ᵥ (u - C *ᵥ x)) i = lam * x0 i := fun i ↦ by
    have hi := congrFun hkkt (Sum.inl i)
    rw [kktMatrix_mulVec_inl, kktRhs_inl] at hi
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec]
    exact sub_eq_of_eq_add' hi.symm
  have hpyth : ∀ y : n → ℂ, (∑ i : n, star (x0 i) * y i = 1) →
      ∑ k : m, ‖u k - (C *ᵥ y) k‖ ^ 2 =
        ∑ k : m, ‖u k - (C *ᵥ x) k‖ ^ 2 + ∑ k : m, ‖(C *ᵥ (y - x)) k‖ ^ 2 := fun y hy ↦ by
    have hxy : ∑ i : n, star (x0 i) * (y i - x i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hy, hfeas, sub_self]
    have horthC : ∑ k : m, star ((C *ᵥ (y - x)) k) * (u k - (C *ᵥ x) k) = 0 := by
      calc _ = ∑ k : m, ∑ i : n, (star (y i - x i) * star (C k i)) * (u k - (C *ᵥ x) k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, Pi.sub_apply, mul_comm]
        _ = ∑ i : n, star (y i - x i) * (Cᴴ *ᵥ (u - C *ᵥ x)) i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.conjTranspose_apply, mul_assoc]
        _ = lam * star (∑ i : n, star (x0 i) * (y i - x i)) := by
              simp_rw [hstat, star_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star]; ring
        _ = 0 := by rw [hxy, star_zero, mul_zero]
    let r₁ : EuclideanSpace ℂ m := WithLp.toLp 2 (u - C *ᵥ x)
    let r₂ : EuclideanSpace ℂ m := WithLp.toLp 2 (-(C *ᵥ (y - x)))
    have horthE : ⟪r₁, r₂⟫_ℂ = 0 := by
      rw [PiLp.inner_apply]
      calc ∑ k : m, ⟪r₁ k, r₂ k⟫_ℂ
          = - star (∑ k : m, star ((C *ᵥ (y - x)) k) * (u k - (C *ᵥ x) k)) := by
              rw [star_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [r₁, r₂, Pi.sub_apply, Pi.neg_apply, RCLike.inner_apply,
                ← Complex.star_def, star_mul, star_star]; ring
        _ = 0 := by rw [horthC, star_zero, neg_zero]
    have hsumE : r₁ + r₂ = WithLp.toLp 2 (u - C *ᵥ y) := by
      ext k; simp only [r₁, r₂, PiLp.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.mulVec_sub]; ring
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r₁ r₂ horthE
    rw [hsumE] at hnorm
    have hn1 : ‖r₁‖ * ‖r₁‖ = ∑ k : m, ‖u k - (C *ᵥ x) k‖ ^ 2 := by
      rw [← sq, EuclideanSpace.norm_sq_eq]; rfl
    have hn2 : ‖r₂‖ * ‖r₂‖ = ∑ k : m, ‖(C *ᵥ (y - x)) k‖ ^ 2 := by
      rw [← sq, EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by simp [r₂]
    have hn3 : ‖WithLp.toLp 2 (u - C *ᵥ y)‖ * ‖WithLp.toLp 2 (u - C *ᵥ y)‖ =
        ∑ k : m, ‖u k - (C *ᵥ y) k‖ ^ 2 := by rw [← sq, EuclideanSpace.norm_sq_eq]; rfl
    simpa only [hn1, hn2, hn3] using hnorm
  refine ⟨hfeas, hpyth, fun y hy ↦ ?_⟩
  rw [hpyth y hy]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unique constrained least-squares minimizer characterization when `kktMatrix C x0` is
invertible. -/
theorem kkt_unique_minimizer {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (x0 : n → ℂ) (u : m → ℂ) (hU : IsUnit (kktMatrix C x0)) :
    let x := ((kktMatrix C x0)⁻¹ *ᵥ kktRhs C u) ∘ Sum.inl
    (∑ i : n, star (x0 i) * x i = 1) ∧
      (∀ y : n → ℂ, (∑ i : n, star (x0 i) * y i = 1) →
        ∑ k : m, ‖u k - (C *ᵥ x) k‖ ^ 2 ≤ ∑ k : m, ‖u k - (C *ᵥ y) k‖ ^ 2) ∧
      (∀ y : n → ℂ, (∑ i : n, star (x0 i) * y i = 1) →
        ∑ k : m, ‖u k - (C *ᵥ y) k‖ ^ 2 ≤ ∑ k : m, ‖u k - (C *ᵥ x) k‖ ^ 2 → y = x) := by
  dsimp only
  let sol := (kktMatrix C x0)⁻¹ *ᵥ kktRhs C u
  let x : n → ℂ := sol ∘ Sum.inl
  let lam : ℂ := sol (Sum.inr ())
  have hsol : sol = Sum.elim x (fun _ ↦ lam) := by ext i; rcases i with i | ⟨⟩ <;> rfl
  have hkkt : kktMatrix C x0 *ᵥ Sum.elim x (fun _ ↦ lam) = kktRhs C u := by
    rw [← hsol]; dsimp [sol]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
      Matrix.one_mulVec]
  obtain ⟨hfeas, hpyth, hmin⟩ := kkt_sol_optimal C x0 u x lam hkkt
  refine ⟨hfeas, hmin, fun y hy hle ↦ ?_⟩
  have hpy := hpyth y hy
  have hCzero_sum : ∑ k : m, ‖(C *ᵥ (y - x)) k‖ ^ 2 = 0 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦
      sq_nonneg ‖(C *ᵥ (y - x)) k‖]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hCzero_sum
  have hCyx : C *ᵥ (y - x) = 0 := by
    ext k; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hCzero_sum k (Finset.mem_univ k)))
  have horth : ∑ i : n, star (x0 i) * (y - x) i = 0 := by
    simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hy, hfeas, sub_self]
  exact sub_eq_zero.mp (((isUnit_kktMatrix_iff C x0).mp hU).2 (y - x) hCyx horth)

/-- Optimality and uniqueness of the KKT update `(q, p)` for the linearized sub-problem P1 under
the Parseval circle normalization constraint `parsevalInner q0 q = 1`. -/
theorem p1_kkt_optimality {N K : ℕ} (φ g d0 : Fin N → ℂ) (qj q0 : Fin (K + 1) → ℂ)
    (hU : IsUnit (kktMatrix (p1MatC φ d0 qj) (Sum.elim q0 (0 : Fin K → ℂ)))) :
    let sol := (kktMatrix (p1MatC φ d0 qj) (Sum.elim q0 (0 : Fin K → ℂ)))⁻¹ *ᵥ
      kktRhs (p1MatC φ d0 qj) (p1Residual φ g d0)
    let q : Fin (K + 1) → ℂ := sol ∘ Sum.inl ∘ Sum.inl
    let p : Fin K → ℂ := sol ∘ Sum.inl ∘ Sum.inr
    parsevalInner q0 q = 1 ∧
      (∀ (q' : Fin (K + 1) → ℂ) (p' : Fin K → ℂ), parsevalInner q0 q' = 1 →
        ∑ m : Fin N, ‖p1Residual φ g d0 m + (p1MatA φ d0 qj *ᵥ q - p1MatB φ qj *ᵥ p) m‖ ^ 2 ≤
          ∑ m : Fin N,
            ‖p1Residual φ g d0 m + (p1MatA φ d0 qj *ᵥ q' - p1MatB φ qj *ᵥ p') m‖ ^ 2) ∧
      (∀ (q' : Fin (K + 1) → ℂ) (p' : Fin K → ℂ), parsevalInner q0 q' = 1 →
        ∑ m : Fin N,
          ‖p1Residual φ g d0 m + (p1MatA φ d0 qj *ᵥ q' - p1MatB φ qj *ᵥ p') m‖ ^ 2 ≤
            ∑ m : Fin N,
              ‖p1Residual φ g d0 m + (p1MatA φ d0 qj *ᵥ q - p1MatB φ qj *ᵥ p) m‖ ^ 2 →
          q' = q ∧ p' = p) := by
  dsimp only
  set C := p1MatC φ d0 qj; set x0 := Sum.elim q0 (0 : Fin K → ℂ); set u := p1Residual φ g d0
  set sol := (kktMatrix C x0)⁻¹ *ᵥ kktRhs C u
  set q : Fin (K + 1) → ℂ := sol ∘ Sum.inl ∘ Sum.inl
  set p : Fin K → ℂ := sol ∘ Sum.inl ∘ Sum.inr
  have hx : sol ∘ Sum.inl = Sum.elim q p := by ext i; rcases i with k | k <;> rfl
  obtain ⟨hfeas, hmin, huniq⟩ := kkt_unique_minimizer C x0 u hU
  rw [hx] at hfeas hmin huniq
  refine ⟨(parsevalInner_eq_one_iff_sum q0 q p).mpr hfeas, fun q' p' hq' ↦ ?_,
    fun q' p' hq' hle ↦ ?_⟩
  · rw [← p1MatC_objective_eq, ← p1MatC_objective_eq]
    exact hmin (Sum.elim q' p') ((parsevalInner_eq_one_iff_sum q0 q' p').mp hq')
  · rw [← p1MatC_objective_eq, ← p1MatC_objective_eq] at hle
    have heq := huniq (Sum.elim q' p') ((parsevalInner_eq_one_iff_sum q0 q' p').mp hq') hle
    exact ⟨funext fun k ↦ congrFun heq (Sum.inl k), funext fun k ↦ congrFun heq (Sum.inr k)⟩

/-! ### 4. Residue amplitude recovery and delay log-branch erratum -/

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ[X]) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h ↦ by subst h; exact ha hi),
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

private lemma erase_prod_eval_inv_eq_zero {K : ℕ} {u : Fin K → ℂ} {j k : Fin K}
    (hjk : j ≠ k) (hk : u k ≠ 0) :
    (∏ i ∈ Finset.univ.erase j, (1 - Polynomial.C (u i) * Polynomial.X)).eval (u k)⁻¹ = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
    (by simp [mul_inv_cancel₀ hk])

/-- Derivative formula for `qPolyOfNodes u` evaluated at the reciprocal node `(u k)⁻¹`. -/
theorem derivative_qPolyOfNodes_inv {K : ℕ} (u : Fin K → ℂ) (k : Fin K) (hk : u k ≠ 0) :
    (Polynomial.derivative (qPolyOfNodes u)).eval (u k)⁻¹ =
      -u k * ∏ j ∈ Finset.univ.erase k, (1 - u j * (u k)⁻¹) := by
  rw [qPolyOfNodes_def, derivative_finset_prod, eval_finset_sum Finset.univ, Finset.sum_eq_single k]
  · simp [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.eval_prod]
  · intro j _ hjk; simp [Polynomial.eval_mul, erase_prod_eval_inv_eq_zero hjk hk]
  · intro hmem; exact (hmem (Finset.mem_univ k)).elim

/-- Residue amplitude recovery identity: when `N ≠ 0`, nodes `u` are distinct and nonzero, and
no node lies on the `N`-th roots of unity grid (`u k ^ N ≠ 1`), `residueAmplitude` recovers `Γ k`
from `(pPolyOfNodes N Γ u, qPolyOfNodes u)`. -/
theorem residueAmplitude_eq {K : ℕ} (N : ℕ) (hN : N ≠ 0) (Γ u : Fin K → ℂ)
    (hu_inj : Function.Injective u) (hu_ne : ∀ j : Fin K, u j ≠ 0)
    (k : Fin K) (hgrid : u k ^ N ≠ 1) :
    residueAmplitude N (pPolyOfNodes N Γ u) (qPolyOfNodes u) (u k) = Γ k := by
  have huk : u k ≠ 0 := hu_ne k
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1u : 1 - u k ^ N ≠ 0 := sub_ne_zero.mpr hgrid.symm
  have hp_eval : (pPolyOfNodes N Γ u).eval (u k)⁻¹ =
      (N : ℂ)⁻¹ * (Γ k * (1 - u k ^ N) *
        ∏ j ∈ Finset.univ.erase k, (1 - u j * (u k)⁻¹)) := by
    rw [pPolyOfNodes_def, Polynomial.eval_smul, smul_eq_mul, eval_finset_sum Finset.univ]
    congr 1; rw [Finset.sum_eq_single k]
    · simp [Polynomial.eval_prod]
    · intro j _ hjk; simp [Polynomial.eval_mul, erase_prod_eval_inv_eq_zero hjk huk]
    · intro hmem; exact (hmem (Finset.mem_univ k)).elim
  set prodRest : ℂ := ∏ j ∈ Finset.univ.erase k, (1 - u j * (u k)⁻¹)
  have hprod_ne : prodRest ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j hj h0
    apply fun heq ↦ (Finset.mem_erase.mp hj).1 (hu_inj heq)
    calc u j = u j * ((u k)⁻¹ * u k) := by rw [inv_mul_cancel₀ huk, mul_one]
      _ = (u j * (u k)⁻¹) * u k := by ring
      _ = u k := by rw [(sub_eq_zero.mp h0).symm, one_mul]
  rw [residueAmplitude_def, hp_eval, derivative_qPolyOfNodes_inv u k huk]
  have hfac : -(N : ℂ) * u k * ((N : ℂ)⁻¹ * (Γ k * (1 - u k ^ N) * prodRest)) /
      ((1 - u k ^ N) * (-u k * prodRest)) =
      (-(N : ℂ) * u k * ((N : ℂ)⁻¹ * (Γ k * (1 - u k ^ N))) * prodRest) /
        (((1 - u k ^ N) * (-u k)) * prodRest) := by ring
  rw [hfac, mul_div_mul_right _ _ hprod_ne]; field_simp [hNc, huk, h1u]

/-- Scale invariance of `residueAmplitude` under joint nonzero scalar multiplication `(α • P,
α • Q)`, matching the Parseval normalization of `(P, Q)` in the KKT system. -/
theorem residueAmplitude_smul {α : ℂ} (hα : α ≠ 0) (N : ℕ) (P Q : ℂ[X]) (u : ℂ) :
    residueAmplitude N (α • P) (α • Q) u = residueAmplitude N P Q u := by
  rw [residueAmplitude_def, residueAmplitude_def, Polynomial.eval_smul,
    Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul]
  calc -(N : ℂ) * u * (α * P.eval u⁻¹) /
        ((1 - u ^ N) * (α * (Polynomial.derivative Q).eval u⁻¹))
      = (α * (-(N : ℂ) * u * P.eval u⁻¹)) /
          (α * ((1 - u ^ N) * (Polynomial.derivative Q).eval u⁻¹)) := by ring
    _ = _ := mul_div_mul_left _ _ hα

/-- Totalized-division guard for `residueAmplitude`: when `u ^ N = 1` (on-grid delay), the
denominator vanishes and the totalized Lean division returns `0`. -/
theorem residueAmplitude_onGrid_zero (N : ℕ) (P Q : ℂ[X]) (u : ℂ) (hu : u ^ N = 1) :
    residueAmplitude N P Q u = 0 := by
  rw [residueAmplitude_def, hu, sub_self, zero_mul, div_zero]

/-- Sharp wrapped delay inversion recovering $\tau_k \in [0, \tau)$ from the Prony node
$u_k = \exp(-2\pi i \tau_k / \tau)$, accounting for the principal-branch discontinuity at
$\tau_k = \tau / 2$. -/
noncomputable def delayFromNode (τ : ℝ) (u : ℂ) : ℝ :=
  let t := -(τ / (2 * Real.pi)) * (Complex.log u).im
  if 0 ≤ t then t else t + τ

theorem delayFromNode_def (τ : ℝ) (u : ℂ) :
    delayFromNode τ u =
      let t := -(τ / (2 * Real.pi)) * (Complex.log u).im
      if 0 ≤ t then t else t + τ := by
  unfold delayFromNode; rfl

private lemma log_exp_prony_angle_half_open {τ τk : ℝ} (hτ : 0 < τ)
    (hlo : -τ / 2 < τk) (hhi : τk < τ / 2) :
    -(τ / (2 * Real.pi)) *
        (Complex.log (Complex.exp (-2 * Real.pi * Complex.I * (τk : ℂ) / (τ : ℂ)))).im = τk := by
  have hre : (-2 * Real.pi * Complex.I * (τk : ℂ) / (τ : ℂ)) =
      (((-(2 * Real.pi * τk / τ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hzim : ((((-(2 * Real.pi * τk / τ) : ℝ) : ℂ) * Complex.I)).im =
      -(2 * Real.pi * τk / τ) := by rw [Complex.mul_I_im, Complex.ofReal_re]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hneg_pi : -Real.pi < ((((-(2 * Real.pi * τk / τ) : ℝ) : ℂ) * Complex.I)).im := by
    rw [hzim]; have : 2 * Real.pi * τk / τ < Real.pi := by rw [div_lt_iff₀ hτ]; nlinarith
    linarith
  have hle_pi : ((((-(2 * Real.pi * τk / τ) : ℝ) : ℂ) * Complex.I)).im ≤ Real.pi := by
    rw [hzim]; have : -Real.pi < 2 * Real.pi * τk / τ := by rw [lt_div_iff₀ hτ]; nlinarith
    linarith
  rw [hre, Complex.log_exp hneg_pi hle_pi, hzim]; field_simp [hτ.ne', hpi.ne']

private lemma log_exp_prony_angle_upper_half {τ τk : ℝ} (hτ : 0 < τ)
    (hlo : τ / 2 ≤ τk) (hhi : τk < τ) :
    -(τ / (2 * Real.pi)) *
        (Complex.log (Complex.exp (-2 * Real.pi * Complex.I * (τk : ℂ) / (τ : ℂ)))).im =
      τk - τ := by
  let z' : ℂ := ((2 * Real.pi * (1 - τk / τ) : ℝ) : ℂ) * Complex.I
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (τk : ℂ) / (τ : ℂ)) = Complex.exp z' := by
    have hdiff : -2 * Real.pi * Complex.I * (τk : ℂ) / (τ : ℂ) =
        z' - (2 * Real.pi * Complex.I) := by
      simp only [z']; push_cast; field_simp [hτ.ne']; ring
    rw [hdiff, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hzim : z'.im = 2 * Real.pi * (1 - τk / τ) := by simp [z']
  have hpi : 0 < Real.pi := Real.pi_pos
  have hneg_pi : -Real.pi < z'.im := by
    rw [hzim]; have : 0 < 1 - τk / τ := by rw [sub_pos, div_lt_one hτ]; exact hhi
    nlinarith
  have hle_pi : z'.im ≤ Real.pi := by
    rw [hzim]; have : (1 : ℝ) / 2 ≤ τk / τ := by rw [le_div_iff₀ hτ]; linarith
    nlinarith
  rw [hexp, Complex.log_exp hneg_pi hle_pi, hzim]; field_simp [hτ.ne', hpi.ne']; ring

/-- On the open half-period interval `(-τ / 2, τ / 2)`, the un-wrapped principal-branch log
formula `-(τ / (2π)) Im(log(exp(-2π i τk / τ)))` recovers `τk` exactly. -/
theorem delay_log_estimate_half_interval {τ τk : ℝ} (hτ : 0 < τ)
    (hmem : τk ∈ Set.Ioo (-τ / 2) (τ / 2)) :
    -(τ / (2 * Real.pi)) *
        (Complex.log (Complex.exp (-2 * Real.pi * Complex.I * (τk : ℂ) / (τ : ℂ)))).im = τk :=
  log_exp_prony_angle_half_open hτ hmem.1 hmem.2

/-- Disproof of the un-wrapped principal-branch delay inversion on `[τ / 2, τ)`: for every `τ > 0`
and `τk ∈ [τ / 2, τ)`, `-(τ / (2π)) Im(log(exp(-2π i τk / τ))) = τk - τ ≠ τk`. -/
theorem delay_log_estimate_false {τ τk : ℝ} (hτ : 0 < τ) (hmem : τk ∈ Set.Ico (τ / 2) τ) :
    -(τ / (2 * Real.pi)) *
        (Complex.log (Complex.exp (-2 * Real.pi * Complex.I * (τk : ℂ) / (τ : ℂ)))).im ≠ τk := by
  rw [log_exp_prony_angle_upper_half hτ hmem.1 hmem.2]; linarith

/-- Concrete numerical counterexample (`τ = 4, τk = 3`) refuting the un-wrapped principal-branch
delay formula. -/
theorem delay_log_estimate_counterexample :
    -(4 / (2 * Real.pi)) *
        (Complex.log (Complex.exp (-2 * Real.pi * Complex.I * (3 : ℂ) / (4 : ℂ)))).im ≠ 3 :=
  delay_log_estimate_false (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Sharp recovery theorem for `delayFromNode`: on the full period `[0, τ)` with `0 < τ`,
`delayFromNode τ (exp(-2π i τk / τ)) = τk`. -/
theorem delayFromNode_pronyNodes {τ τk : ℝ} (hτ : 0 < τ) (hmem : τk ∈ Set.Ico 0 τ) :
    delayFromNode τ (Complex.exp (-2 * Real.pi * Complex.I * (τk : ℂ) / (τ : ℂ))) = τk := by
  rw [delayFromNode_def]; dsimp only
  by_cases hhalf : τk < τ / 2
  · rw [log_exp_prony_angle_half_open hτ (by linarith [hmem.1]) hhalf]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hmem.1 h
  · push Not at hhalf
    rw [log_exp_prony_angle_upper_half hτ hhalf hmem.2,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hmem.2])]
    ring

/-! ### 5. Sub-problem P2 least-squares optimality and singular guard -/

/-- When `gramMatrix (Matrix.circulant d)` is invertible, `p2LeastSquaresUpdate d g` is a
Euclidean least-squares solution to `Matrix.circulant d *ᵥ φ = g`. -/
theorem p2LeastSquaresUpdate_isLeastSquaresSol {N : ℕ} (d g : Fin N → ℂ)
    (hG : IsUnit (gramMatrix (Matrix.circulant d))) :
    (Matrix.circulant d).IsLeastSquaresSol (WithLp.toLp 2 g)
      (WithLp.toLp 2 (p2LeastSquaresUpdate d g)) := by
  classical
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    p2LeastSquaresUpdate_def, ← gramMatrix_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mulVec]

/-- Optimality and uniqueness of the sub-problem P2 least-squares kernel update
`p2LeastSquaresUpdate d g` when `gramMatrix (Matrix.circulant d)` is invertible. -/
theorem p2LeastSquaresUpdate_isLeastSquares {N : ℕ} (d g : Fin N → ℂ)
    (hG : IsUnit (gramMatrix (Matrix.circulant d))) :
    (Matrix.circulant d).IsLeastSquaresSol (WithLp.toLp 2 g)
        (WithLp.toLp 2 (p2LeastSquaresUpdate d g)) ∧
      circConv (p2LeastSquaresUpdate d g) d = g ∧
      globalObjective g (p2LeastSquaresUpdate d g) d = 0 ∧
      (∀ φ : Fin N → ℂ, globalObjective g (p2LeastSquaresUpdate d g) d ≤ globalObjective g φ d) ∧
      (∀ φ : Fin N → ℂ,
        globalObjective g φ d ≤ globalObjective g (p2LeastSquaresUpdate d g) d →
          φ = p2LeastSquaresUpdate d g) := by
  classical
  have hsol := p2LeastSquaresUpdate_isLeastSquaresSol d g hG
  have hdet : IsUnit ((Matrix.circulant d)ᴴ * Matrix.circulant d).det := by
    rw [← gramMatrix_def]; exact (Matrix.isUnit_iff_isUnit_det _).mp hG
  rw [Matrix.det_mul] at hdet
  have hTd : IsUnit (Matrix.circulant d) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdet)
  have hTh : IsUnit (Matrix.circulant d)ᴴ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)
  have hnorm : ((Matrix.circulant d)ᴴ * Matrix.circulant d) *ᵥ p2LeastSquaresUpdate d g =
      (Matrix.circulant d)ᴴ *ᵥ g := by
    simpa only [WithLp.ofLp_toLp] using Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hsol
  have hTmul : Matrix.circulant d *ᵥ p2LeastSquaresUpdate d g = g := by
    have hdiff : (Matrix.circulant d)ᴴ *ᵥ (Matrix.circulant d *ᵥ p2LeastSquaresUpdate d g - g) =
        0 := by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
    have hz : Matrix.circulant d *ᵥ p2LeastSquaresUpdate d g - g = 0 := calc
      _ = ((Matrix.circulant d)ᴴ⁻¹ * (Matrix.circulant d)ᴴ) *ᵥ
            (Matrix.circulant d *ᵥ p2LeastSquaresUpdate d g - g) := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTh),
              Matrix.one_mulVec]
      _ = (Matrix.circulant d)ᴴ⁻¹ *ᵥ 0 := by rw [← Matrix.mulVec_mulVec, hdiff]
      _ = 0 := Matrix.mulVec_zero _
    exact sub_eq_zero.mp hz
  have hcirc : circConv (p2LeastSquaresUpdate d g) d = g := by
    rw [circConv_comm, circConv_def, hTmul]
  have hobj0 : globalObjective g (p2LeastSquaresUpdate d g) d = 0 :=
    (globalObjective_eq_zero_iff g (p2LeastSquaresUpdate d g) d).mpr hcirc
  refine ⟨hsol, hcirc, hobj0, fun φ ↦ hobj0 ▸ globalObjective_nonneg g φ d, fun φ hle ↦ ?_⟩
  have hobjφ : globalObjective g φ d = 0 :=
    le_antisymm (hle.trans hobj0.le) (globalObjective_nonneg g φ d)
  have hcircφ : Matrix.circulant d *ᵥ φ = g := by
    rw [← circConv_def, ← circConv_comm]; exact (globalObjective_eq_zero_iff g φ d).mp hobjφ
  calc φ = ((Matrix.circulant d)⁻¹ * Matrix.circulant d) *ᵥ φ := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTd), Matrix.one_mulVec]
    _ = (Matrix.circulant d)⁻¹ *ᵥ g := by rw [← Matrix.mulVec_mulVec, hcircφ]
    _ = ((Matrix.circulant d)⁻¹ * Matrix.circulant d) *ᵥ p2LeastSquaresUpdate d g := by
          conv_lhs => rw [← hTmul, Matrix.mulVec_mulVec]
    _ = p2LeastSquaresUpdate d g := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTd), Matrix.one_mulVec]

/-- Singular-Gram counterexample showing the necessity of `IsUnit (gramMatrix (Matrix.circulant d))`
for `p2LeastSquaresUpdate`: when `d = ![1, -1]` is singular, the totalized inverse yields `0`,
which is strictly suboptimal relative to `![1, 0]`. -/
theorem p2LeastSquaresUpdate_singular_counterexample :
    let d : Fin 2 → ℂ := ![1, -1]
    let g : Fin 2 → ℂ := ![1, -1]
    ¬ IsUnit (gramMatrix (Matrix.circulant d)) ∧
      p2LeastSquaresUpdate d g = 0 ∧
      globalObjective g (![1, 0]) d < globalObjective g (p2LeastSquaresUpdate d g) d := by
  dsimp only
  let d : Fin 2 → ℂ := ![1, -1]; let g : Fin 2 → ℂ := ![1, -1]
  have hdet0 : (gramMatrix (Matrix.circulant d)).det = 0 := by
    rw [gramMatrix_def, Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [d, Matrix.circulant_apply, Matrix.conjTranspose_apply]
  have hnotunit : ¬ IsUnit (gramMatrix (Matrix.circulant d)) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]; exact not_isUnit_zero
  have hinv0 : (gramMatrix (Matrix.circulant d))⁻¹ = 0 := by
    rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
  have hp2 : p2LeastSquaresUpdate d g = 0 := by
    rw [p2LeastSquaresUpdate_def, hinv0, Matrix.zero_mulVec]
  have hobj1 : globalObjective g (![1, 0]) d = 0 := by
    rw [globalObjective_eq_zero_iff]; ext i; fin_cases i <;> simp [circConv_apply, d, g]
  have hobj2 : globalObjective g (p2LeastSquaresUpdate d g) d = 2 := by
    rw [hp2, globalObjective_def, Fin.sum_univ_two]; simp [circConv_apply, g]; norm_num
  refine ⟨hnotunit, hp2, ?_⟩; rw [hobj1, hobj2]; norm_num

/-! ### 6. Non-vacuity witness (`N = 3, K = 1`) -/

private lemma isUnit_gram_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : IsUnit M) : IsUnit (gramMatrix M) := by
  rw [gramMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hdetH : IsUnit Mᴴ.det := by rw [Matrix.det_conjTranspose]; exact hdet.map (starRingEnd ℂ)
  exact hdetH.mul hdet

/-- Joint intended-domain non-vacuity witness (`N = 3, K = 1`) demonstrating that the unconstrained
Gram matrix `gramMatrix C` is singular while the KKT saddle-point matrix `kktMatrix C x0` is
invertible and both P1 and P2 updates recover the exact ground truth with zero global objective. -/
theorem optimization_nonvacuous :
    ∃ (φ : Fin 3 → ℂ) (q0 : Fin 2 → ℂ) (pTrue : Fin 1 → ℂ),
      let dTrue : Fin 3 → ℂ :=
        fun n ↦ evalPolyVec pTrue (xi 3 n.val) / evalPolyVec q0 (xi 3 n.val)
      let g := circConv φ dTrue
      let d0 := p1InitialEstimate φ g
      let C := p1MatC φ d0 q0
      let x0 := Sum.elim q0 (0 : Fin 1 → ℂ)
      IsUnit (gramMatrix (Matrix.circulant φ)) ∧ d0 = dTrue ∧ ¬ IsUnit (gramMatrix C) ∧
      IsUnit (kktMatrix C x0) ∧
      ((kktMatrix C x0)⁻¹ *ᵥ kktRhs C (p1Residual φ g d0)) ∘ Sum.inl = Sum.elim q0 pTrue ∧
      parsevalInner q0 q0 = 1 ∧ IsUnit (gramMatrix (Matrix.circulant dTrue)) ∧
      p2LeastSquaresUpdate dTrue g = φ ∧ globalObjective g φ dTrue = 0 := by
  let φ : Fin 3 → ℂ := ![2, 1, 0]
  let q0 : Fin 2 → ℂ := ![(4 : ℂ) / 5, -(3 : ℂ) / 5]
  let pTrue : Fin 1 → ℂ := ![1]
  refine ⟨φ, q0, pTrue, ?_⟩; dsimp only
  set dTrue : Fin 3 → ℂ :=
    fun n ↦ evalPolyVec pTrue (xi 3 n.val) / evalPolyVec q0 (xi 3 n.val)
  set g := circConv φ dTrue; set d0 := p1InitialEstimate φ g
  set C := p1MatC φ d0 q0; set x0 := Sum.elim q0 (0 : Fin 1 → ℂ)
  have hTφ : IsUnit (Matrix.circulant φ) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (Matrix.circulant φ).det = 9 := by
      rw [Matrix.det_fin_three]; simp [Matrix.circulant_apply, φ]; norm_num
    rw [hdet]; exact Ne.isUnit (by norm_num)
  have hGφ : IsUnit (gramMatrix (Matrix.circulant φ)) := isUnit_gram_of_isUnit _ hTφ
  have hd0 : d0 = dTrue := ((p1InitialEstimate_isLeastSquares φ g hGφ).2.2.2 dTrue (by
    rw [(globalObjective_eq_zero_iff g φ dTrue).mpr rfl]; exact globalObjective_nonneg g φ _)).symm
  have hq_eval : ∀ z : ℂ, evalPolyVec q0 z = (4 - 3 * z) / 5 := fun z ↦ by
    simp [evalPolyVec_apply, Fin.sum_univ_two, q0]; ring
  have hq0_ne : ∀ n : Fin 3, evalPolyVec q0 (xi 3 n.val) ≠ 0 := fun n heq ↦ by
    have h1 : (4 : ℂ) = 3 * xi 3 n.val := sub_eq_zero.mp (by
      rw [hq_eval] at heq; exact (div_eq_zero_iff.mp heq).resolve_right (by norm_num))
    have hnorm := congrArg norm h1
    have hxi_norm : ‖xi 3 n.val‖ = 1 := by
      rw [xi_def]
      have harg : (2 * Real.pi * Complex.I * ((n.val : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) =
          (((2 * Real.pi * (n.val : ℝ) / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hxi_norm, mul_one] at hnorm; norm_num at hnorm
  have hp_eval : ∀ z : ℂ, evalPolyVec pTrue z = 1 := fun z ↦ by simp [evalPolyVec_apply, pTrue]
  have hres0 : p1Residual φ g d0 = 0 := by rw [p1Residual_def, hd0, ← circConv_def, sub_self]
  have hC_self : C *ᵥ Sum.elim q0 pTrue = 0 := by
    have hlin := p1Linear_eq_ratio_of_self φ g d0 q0 pTrue hq0_ne
    have hdiff : p1MatA φ d0 q0 *ᵥ q0 - p1MatB φ q0 *ᵥ pTrue = 0 := by
      have hlin' : p1Residual φ g d0 + (p1MatA φ d0 q0 *ᵥ q0 - p1MatB φ q0 *ᵥ pTrue) = 0 := by
        rw [← add_sub_assoc, hlin]; exact sub_self g
      simpa [hres0] using hlin'
    have hmul := p1MatC_mulVec_eq φ d0 q0 q0 pTrue
    rw [hdiff] at hmul; exact neg_eq_zero.mp hmul
  have hnotC : ¬ IsUnit (gramMatrix C) := fun hGC ↦ by
    have hmul0 : gramMatrix C *ᵥ Sum.elim q0 pTrue = 0 := by
      rw [gramMatrix_def, ← Matrix.mulVec_mulVec, hC_self, Matrix.mulVec_zero]
    have h0 := congrArg ((gramMatrix C)⁻¹ *ᵥ ·) hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hGC),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    have h00 := congrFun h0 (Sum.inl 0); simp [q0] at h00
  have hnorm_q0 : ∑ i : Fin 2, star (q0 i) * q0 i = 1 := by
    rw [Fin.sum_univ_two]; norm_num [q0]
  have hpars : parsevalInner q0 q0 = 1 := by rw [parsevalInner_eq_dotProduct, hnorm_q0]
  have hxi1_ne : xi 3 (1 : ℤ) ≠ 1 := fun heq ↦ by
    have h1 := congrArg Complex.re heq; rw [xi_def] at h1
    have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) =
        (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h1
    have hval : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    linarith
  have hUkkt : IsUnit (kktMatrix C x0) := by
    rw [isUnit_kktMatrix_iff]
    refine ⟨fun hx ↦ by have h0 := congrFun hx (Sum.inl 0); simp [x0, q0] at h0,
      fun v hCv horth ↦ ?_⟩
    let q' : Fin 2 → ℂ := v ∘ Sum.inl; let p' : Fin 1 → ℂ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim q' p' := by ext i; rcases i with i | i <;> rfl
    rw [hv_eq] at hCv horth
    have hneg : p1MatA φ d0 q0 *ᵥ q' - p1MatB φ q0 *ᵥ p' = 0 := by
      have := p1MatC_mulVec_eq φ d0 q0 q' p'; rw [hCv, neg_zero] at this; exact this.symm
    have hcirc_v : Matrix.circulant φ *ᵥ (fun n ↦
        (d0 n * evalPolyVec q' (xi 3 n.val) - evalPolyVec p' (xi 3 n.val)) /
          evalPolyVec q0 (xi 3 n.val)) = 0 := by
      ext m; have hm := p1Linear_residual_eq φ g d0 q0 q' p' m
      rw [congrFun hneg m, Pi.zero_apply, add_zero] at hm
      have hsum0 := left_eq_add.mp hm
      simpa [Matrix.mulVec, dotProduct] using hsum0
    have hratio0 := congrArg ((Matrix.circulant φ)⁻¹ *ᵥ ·) hcirc_v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hTφ),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hratio0
    have hpoly0 : ∀ n : Fin 3,
        evalPolyVec pTrue (xi 3 n.val) * evalPolyVec q' (xi 3 n.val) -
          evalPolyVec p' (xi 3 n.val) * evalPolyVec q0 (xi 3 n.val) = 0 := fun n ↦ by
      have hn := congrFun hratio0 n; rw [Pi.zero_apply, hd0] at hn; dsimp only [dTrue] at hn
      have h1 := (div_eq_zero_iff.mp hn).resolve_right (hq0_ne n)
      have h2 := congrArg (· * evalPolyVec q0 (xi 3 n.val)) h1
      rwa [sub_mul, mul_right_comm, div_mul_cancel₀ _ (hq0_ne n), zero_mul] at h2
    have h0 := hpoly0 0; have h1 := hpoly0 1
    simp only [Fin.val_zero, Nat.cast_zero, xi_zero, Fin.val_one, Nat.cast_one, hp_eval,
      one_mul, evalPolyVec_apply, Fin.sum_univ_two, Fin.sum_univ_one, pow_zero, pow_one,
      mul_one] at h0 h1
    have hcoeff1 : q' 1 - p' 0 * q0 1 = 0 := (mul_eq_zero.mp (by
      calc (q' 1 - p' 0 * q0 1) * (xi 3 1 - 1)
          = (q' 0 + q' 1 * xi 3 1 - p' 0 * (q0 0 + q0 1 * xi 3 1)) -
              (q' 0 + q' 1 - p' 0 * (q0 0 + q0 1)) := by ring
        _ = 0 := by rw [h1, h0, sub_self])).resolve_right (sub_ne_zero.mpr hxi1_ne)
    have hq'1 : q' 1 = p' 0 * q0 1 := sub_eq_zero.mp hcoeff1
    have hq'0 : q' 0 = p' 0 * q0 0 := sub_eq_zero.mp (by
      calc q' 0 - p' 0 * q0 0
          = (q' 0 + q' 1 - p' 0 * (q0 0 + q0 1)) - (q' 1 - p' 0 * q0 1) := by ring
        _ = 0 := by rw [h0, hcoeff1, sub_self])
    have hp'0 : p' 0 = 0 := by
      have hnorm1 : star (q0 0) * q0 0 + star (q0 1) * q0 1 = 1 := by
        simpa [Fin.sum_univ_two] using hnorm_q0
      have horth_q : star (q0 0) * q' 0 + star (q0 1) * q' 1 = 0 := by
        simpa [x0, Fintype.sum_sum_type, Fin.sum_univ_two] using horth
      have hsum1 : (star (q0 0) * q0 0 + star (q0 1) * q0 1) * p' 0 = 0 := by
        calc _ = star (q0 0) * (p' 0 * q0 0) + star (q0 1) * (p' 0 * q0 1) := by ring
          _ = star (q0 0) * q' 0 + star (q0 1) * q' 1 := by rw [← hq'0, ← hq'1]
          _ = 0 := horth_q
      rwa [hnorm1, one_mul] at hsum1
    have hp' : p' = 0 := funext fun k ↦ by fin_cases k; exact hp'0
    have hq' : q' = 0 := funext fun k ↦ by fin_cases k <;> simp [hq'0, hq'1, hp'0]
    rw [hv_eq, hq', hp']; ext i; rcases i with i | i <;> rfl
  have hkkt_rec :
      ((kktMatrix C x0)⁻¹ *ᵥ kktRhs C (p1Residual φ g d0)) ∘ Sum.inl = Sum.elim q0 pTrue := by
    refine ((kkt_unique_minimizer C x0 (p1Residual φ g d0) hUkkt).2.2 (Sum.elim q0 pTrue)
      ((parsevalInner_eq_one_iff_sum q0 q0 pTrue).mp hpars) ?_).symm
    rw [hres0, hC_self]
    simp only [Pi.zero_apply, sub_self, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hTd : IsUnit (Matrix.circulant dTrue) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    let ω : ℂ := xi 3 1
    have hω3 : ω ^ 3 = 1 := by
      simp only [ω, xi_def, ← Complex.exp_nat_mul]
      rw [show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
    have hωsum : 1 + ω + ω ^ 2 = 0 := (mul_eq_zero.mp (by
      rw [show (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 by ring, hω3, sub_self])).resolve_left
      (sub_ne_zero.mpr hxi1_ne)
    have hω2 : ω ^ 2 = -1 - ω := by rw [eq_sub_of_add_eq' hωsum]; ring
    have hxi2 : xi 3 2 = ω ^ 2 := by
      simp only [ω, xi_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h41 : 4 - 3 * ω ≠ 0 := fun h ↦ hq0_ne 1 (by
      change evalPolyVec q0 ω = 0; rw [hq_eval, h, zero_div])
    have h42 : 4 - 3 * ω ^ 2 ≠ 0 := fun h ↦ hq0_ne 2 (by
      change evalPolyVec q0 (xi 3 2) = 0; rw [hxi2, hq_eval, h, zero_div])
    have hd0v : dTrue 0 = 5 := by
      simp only [dTrue, Fin.val_zero, Nat.cast_zero, xi_zero, hp_eval, hq_eval]; norm_num
    have hd1v : dTrue 1 = (35 + 15 * ω) / 37 := by
      simp only [dTrue, Fin.val_one, Nat.cast_one, hp_eval]; change 1 / evalPolyVec q0 ω = _
      rw [hq_eval, one_div_div, div_eq_div_iff h41 (by norm_num)]
      calc 5 * 37 = 185 := by norm_num
        _ = (35 + 15 * ω) * (4 - 3 * ω) := by ring_nf; rw [hω2]; ring
    have hd2v : dTrue 2 = (20 - 15 * ω) / 37 := by
      simp only [dTrue, show (2 : Fin 3).val = 2 from rfl, hp_eval]
      change 1 / evalPolyVec q0 (xi 3 2) = _
      rw [hxi2, hq_eval, one_div_div, div_eq_div_iff h42 (by norm_num)]
      calc 5 * 37 = 185 := by norm_num
        _ = (20 - 15 * ω) * (4 - 3 * ω ^ 2) := by ring_nf; simp only [hω3, hω2]; ring
    have hdet : (Matrix.circulant dTrue).det = 5832000 / 50653 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.circulant_apply]
      rw [show (0 - 0 : Fin 3) = 0 from rfl, show (0 - 1 : Fin 3) = 2 from rfl,
        show (0 - 2 : Fin 3) = 1 from rfl, show (1 - 0 : Fin 3) = 1 from rfl,
        show (1 - 1 : Fin 3) = 0 from rfl, show (1 - 2 : Fin 3) = 2 from rfl,
        show (2 - 0 : Fin 3) = 2 from rfl, show (2 - 1 : Fin 3) = 1 from rfl,
        show (2 - 2 : Fin 3) = 0 from rfl, hd0v, hd1v, hd2v]
      ring_nf; simp only [hω2]; ring
    rw [hdet]; exact Ne.isUnit (by norm_num)
  have hGd : IsUnit (gramMatrix (Matrix.circulant dTrue)) := isUnit_gram_of_isUnit _ hTd
  have hp2 := (p2LeastSquaresUpdate_isLeastSquares dTrue g hGd).2.2.2.2 φ (by
    rw [(globalObjective_eq_zero_iff g φ dTrue).mpr rfl]; exact globalObjective_nonneg g _ _)
  exact ⟨hGφ, hd0, hnotC, hUkkt, hkkt_rec, hpars, hGd, hp2.symm,
    (globalObjective_eq_zero_iff g φ dTrue).mpr rfl⟩

end Papers.arxiv_2411_00893
