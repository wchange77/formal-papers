module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailin Xu, Hongxia Wang, Renmin Han,
   and Huanshui Zhang, "A novel algorithm for optimizing bundle adjustment in image sequence
   alignment", arXiv:2411.06343 (v2, 2025-04-01), https://arxiv.org/abs/2411.06343v2.
   Original paper copyright (c) 2024-2025 Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui
   Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical models, algorithms, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Papers.arxiv_2411_06343.OptimalControlAlgorithm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# OCA Q-Superlinear Convergence, Algorithm 3 Bisection, and Adaptive Weight Theory

Formalization of the convergence theory and adaptive scalar weight bisection of Section 3.2
(*Optimal control algorithm*, Algorithm 2, Algorithm 3, lines 299 & 334–393) of Hailin Xu,
Hongxia Wang, Renmin Han, and Huanshui Zhang, *A novel algorithm for optimizing bundle adjustment
in image sequence alignment* (`arXiv:2411.06343v2`), under standard Lean axioms:

1. **Exact quadratic and nonlinear `C^2` local Q-superlinear convergence**: exact
   triangular-exponent error on positive definite quadratics
   (`ocaTrajectory_quadratic_sub`, `convergesQSuperlinearlyTo_ocaTrajectory_quadratic`) and local
   Q-superlinear convergence around any `C^2` strongly convex critical point via the
   Stein–Lyapunov contraction norm (`exists_ball_convergesQSuperlinearlyTo_ocaTrajectory`).
2. **Adaptive scalar OCA and Algorithm 3 weight bisection
   (`Papers.arxiv_2411_06343.ocaAdaptiveTrajectory`,
   `Papers.arxiv_2411_06343.ocaTrialCost`, `Papers.arxiv_2411_06343.ocaBisectionLoop`,
   `Papers.arxiv_2411_06343.ocaBisectionWeight`, `Papers.arxiv_2411_06343.OCA3State`,
   `Papers.arxiv_2411_06343.ocaAlg3Step`, `Papers.arxiv_2411_06343.ocaAlg3Trajectory`)**:
   uniform ball
   invariance and Q-superlinear convergence for bounded positive weights, terminating
   `0.1`-bisection loop, weight positivity and monotonicity, Algorithm 3 local Q-superlinear
   convergence, and a smooth `1`-D strongly convex counterexample to line 392's varying-Hessian
   spectral-radius monotonicity (`alg3_spectralRadius_not_antitone_counterexample`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2411_06343`:

- `ocaOuterStep_quadratic_sub`, `ocaTrajectory_quadratic_sub`,
  `convergesQSuperlinearlyTo_ocaTrajectory_quadratic`,
  `exists_ball_convergesQSuperlinearlyTo_ocaTrajectory`.
- `ocaAdaptiveTrajectory`, `ocaAdaptiveTrajectory_def`, `ocaAdaptiveTrajectory_zero`,
  `ocaAdaptiveTrajectory_succ`, `ocaAdaptiveTrajectory_const`,
  `exists_ball_convergesQSuperlinearlyTo_ocaAdaptiveTrajectory`.
- `ocaTrialCost`, `ocaTrialCost_def`, `ocaBisectionLoop`, `ocaBisectionWeight`,
  `ocaBisectionWeight_def`, `ocaBisectionWeight_mem_Ioo`, `ocaBisectionWeight_pos_and_le`,
  `OCA3State`, `ocaAlg3Step`, `ocaAlg3Step_def`, `ocaAlg3Trajectory`,
  `ocaAlg3Trajectory_def`, `ocaAlg3Trajectory_zero`, `ocaAlg3Trajectory_succ`,
  `ocaAlg3Trajectory_one`, `ocaAlg3Trajectory_x_eq_ocaAdaptiveTrajectory`,
  `ocaAlg3Trajectory_lam_pos`, `ocaAlg3Trajectory_lam_antitone_from_one`,
  `ocaAlg3Trajectory_lam_antitone`,
  `exists_ball_convergesQSuperlinearlyTo_ocaAlg3Trajectory`,
  `alg3_spectralRadius_not_antitone_counterexample`.

## Source correspondence

In `main.tex`, Section 3.2 (lines 299 & 334–393):
- Q-superlinear convergence (line 299): `ocaOuterStep_quadratic_sub`,
  `ocaTrajectory_quadratic_sub`, `convergesQSuperlinearlyTo_ocaTrajectory_quadratic`,
  `exists_ball_convergesQSuperlinearlyTo_ocaTrajectory`.
- Algorithm 3 adaptive bisection and convergence (lines 335–393): `ocaAdaptiveTrajectory`,
  `exists_ball_convergesQSuperlinearlyTo_ocaAdaptiveTrajectory`, `ocaTrialCost`,
  `ocaBisectionWeight`, `OCA3State`, `ocaAlg3Step`, `ocaAlg3Trajectory`,
  `ocaAlg3Trajectory_lam_pos`, `ocaAlg3Trajectory_lam_antitone`,
  `exists_ball_convergesQSuperlinearlyTo_ocaAlg3Trajectory`.

## Formalization Notes

- **Lines 354 & 392**: Line 354 omits the subscript `k` on the second `R` in
  `g_j(x_k) = [R_k + H(x_k)]^{-1} [∇ f(x_k) + R g_{j-1}(x_k)]`. Line 392 asserts that antitone
  `λ_k` yields antitone `ρ((R_k + H(x_k))^{-1} R_k)`; this fails when `H(x_k)` varies along a
  smooth strongly convex quartic trajectory (`alg3_spectralRadius_not_antitone_counterexample`).
  Local Q-superlinear convergence still holds via uniform contraction below `lamMax = max λ_0 λ_1`
  (`exists_ball_convergesQSuperlinearlyTo_ocaAlg3Trajectory`).
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators ComplexOrder ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2411_06343

private lemma isHermitian_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA

private lemma isSymm_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-! ### 1. Exact quadratic and nonlinear `C^2` local Q-superlinear convergence of OCA -/

section Convergence

open scoped Matrix.Norms.L2Operator

/-- **Exact one-step quadratic error recurrence for OCA**: on
`f(x) = (1 / 2) * (x - xStar)ᵀ H (x - xStar) + c` with `R.PosDef` and `H.PosDef`,
`ocaOuterStep R f k x - xStar = Matrix.toEuclideanLin (ocaIterMatrix R H ^ (k + 1)) (x - xStar)`. -/
theorem ocaOuterStep_quadratic_sub {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.PosDef) (xStar : EuclideanSpace ℝ (Fin n)) (c : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ocaOuterStep R (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ((y - xStar).ofLp ⬝ᵥ (H *ᵥ (y - xStar).ofLp)) + c) k x - xStar =
      Matrix.toEuclideanLin (ocaIterMatrix R H ^ (k + 1)) (x - xStar) := by
  have hsymm := isSymm_of_isHermitian hH.isHermitian
  have hdetH := H.isUnit_iff_isUnit_det.mp hH.isUnit
  rw [ocaOuterStep_eq_sub, hessianMatrix_quadratic hsymm xStar c x,
    gradient_quadratic hsymm xStar c x]
  apply WithLp.ofLp_injective 2
  have hg : (Matrix.toEuclideanLin H (x - xStar)).ofLp = H *ᵥ (x - xStar).ofLp := rfl
  rw [WithLp.ofLp_sub, WithLp.ofLp_sub, hg, WithLp.ofLp_toLp,
    ocaDir_eq_one_sub_pow_mul_inv (hR.add hH).isUnit hH.isUnit _ k]
  have hassoc : (1 - ocaIterMatrix R H ^ (k + 1)) *ᵥ (H⁻¹ *ᵥ (H *ᵥ (x - xStar).ofLp)) =
      (1 - ocaIterMatrix R H ^ (k + 1)) *ᵥ (x - xStar).ofLp := by
    rw [mulVec_mulVec (x - xStar).ofLp H⁻¹ H, nonsing_inv_mul H hdetH, one_mulVec]
  rw [hassoc, sub_mulVec, one_mulVec]
  change x.ofLp - ((x - xStar).ofLp - ocaIterMatrix R H ^ (k + 1) *ᵥ (x - xStar).ofLp) -
      xStar.ofLp = ocaIterMatrix R H ^ (k + 1) *ᵥ (x - xStar).ofLp
  rw [WithLp.ofLp_sub]
  abel

/-- **Exact triangular-exponent trajectory error formula on quadratics**: on
`f(x) = (1 / 2) * (x - xStar)ᵀ H (x - xStar) + c` with `R.PosDef` and `H.PosDef`,
`ocaTrajectory R f x₀ k - xStar =
Matrix.toEuclideanLin (ocaIterMatrix R H ^ (k * (k + 1) / 2)) (x₀ - xStar)`. -/
theorem ocaTrajectory_quadratic_sub {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.PosDef) (xStar : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ocaTrajectory R (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ((y - xStar).ofLp ⬝ᵥ (H *ᵥ (y - xStar).ofLp)) + c) x₀ k - xStar =
      Matrix.toEuclideanLin (ocaIterMatrix R H ^ (k * (k + 1) / 2)) (x₀ - xStar) := by
  induction k with
  | zero =>
    simp only [ocaTrajectory_zero, Nat.zero_mul, Nat.zero_div, pow_zero]
    apply WithLp.ofLp_injective 2; simp
  | succ k ih =>
    rw [ocaTrajectory_succ, ocaOuterStep_quadratic_sub hR hH xStar c k, ih]
    have htri : (k + 1) * (k + 1 + 1) / 2 = (k + 1) + k * (k + 1) / 2 := by
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_comm]
    rw [htri, pow_add]
    apply WithLp.ofLp_injective 2
    rw [show (k + 1 : ℕ) = k + 1 from rfl]
    change (ocaIterMatrix R H ^ k * ocaIterMatrix R H ^ 1) *ᵥ
        ((ocaIterMatrix R H ^ (k * (k + 1) / 2)) *ᵥ (x₀ - xStar).ofLp) =
      (ocaIterMatrix R H ^ (k + 1 + k * (k + 1) / 2)) *ᵥ (x₀ - xStar).ofLp
    rw [mulVec_mulVec, ← pow_add, ← pow_add]

/-- **Global Q-superlinear convergence of OCA on positive definite quadratics**: for any
`R.PosDef`, `H.PosDef`, `xStar`, `c`, and initial guess `x₀`, `ocaTrajectory R f x₀` converges
Q-superlinearly to `xStar`. -/
theorem convergesQSuperlinearlyTo_ocaTrajectory_quadratic {n : ℕ}
    {R H : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (hH : H.PosDef)
    (xStar : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Optimization.ConvergesQSuperlinearlyTo
      (ocaTrajectory R (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ((y - xStar).ofLp ⬝ᵥ (H *ᵥ (y - xStar).ofLp)) + c) x₀) xStar := by
  set T := ocaIterMatrix R H
  have hrho : spectralRadius ℂ (T.map Complex.ofReal) < 1 :=
    (posDef_iff_spectralRadius_ocaIterMatrix_lt_one (isSymm_of_isHermitian hH.isHermitian)
      hR (hR.add hH)).mp hH
  have hpowC : Tendsto (fun m : ℕ ↦ (T.map Complex.ofReal) ^ m) atTop (𝓝 0) :=
    (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one (T.map Complex.ofReal)).mpr hrho
  have hnorm_le : ∀ M : Matrix (Fin n) (Fin n) ℝ, ‖M‖ ≤ ‖M.map Complex.ofReal‖ := fun M ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let vc : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ (v i : ℂ))
    have hvc_norm : ‖vc‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [vc, EuclideanSpace.norm_sq_eq, Complex.norm_real]
    have hmv : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v‖ =
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofReal) vc‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (M.map Complex.ofReal) vc) i) =
          (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v) i : ℝ) : ℂ) := by
        change ((M.map Complex.ofReal) *ᵥ vc.ofLp) i = ((M *ᵥ v.ofLp) i : ℂ)
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vc]
        push_cast; rfl
      rw [hre, Complex.norm_real]
    have hle_c := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofReal)).le_opNorm vc
    rw [Matrix.l2_opNorm_toEuclideanCLM, hvc_norm, ← hmv] at hle_c
    exact hle_c
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hnorm_tendsto : Tendsto (fun k : ℕ ↦ ‖T ^ (k + 1)‖) atTop (𝓝 0) := by
    have hpow_norm := tendsto_zero_iff_norm_tendsto_zero.mp hpowC
    have hreal : Tendsto (fun m : ℕ ↦ ‖T ^ m‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
        have hle := hnorm_le (T ^ m)
        change ‖T ^ m‖ ≤ ‖φ (T ^ m)‖ at hle
        rwa [map_pow] at hle) hpow_norm
    exact hreal.comp (tendsto_add_atTop_nat 1)
  refine Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul hnorm_tendsto
    (Eventually.of_forall fun k ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ocaTrajectory_succ, ocaOuterStep_quadratic_sub hR hH xStar c k]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (T ^ (k + 1))).le_opNorm _

private lemma contDiffAt_two_hessian_props {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar) :
    HasFDerivAt (gradient f) (Optimization.gradHessian f xStar) xStar ∧
      Tendsto (fun x ↦ ‖hessianMatrix f x - hessianMatrix f xStar‖) (𝓝 xStar) (𝓝 0) ∧
      (∀ᶠ x in 𝓝 xStar, (hessianMatrix f x).IsSymm) := by
  have hf_fderiv : ContDiffAt ℝ 1 (fderiv ℝ f) xStar := hf.fderiv_right (m := 1) le_rfl
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
  have hg_contDiff : ContDiffAt ℝ 1 (gradient f) xStar :=
    e.contDiff.comp_contDiffAt xStar hf_fderiv
  have hg_fderiv : HasFDerivAt (gradient f) (Optimization.gradHessian f xStar) xStar :=
    Optimization.hasFDerivAt_gradHessian hg_contDiff.differentiableAt_one
  have hH_cont := hg_contDiff.continuousAt_fderiv one_ne_zero
  have hnorm_H : Tendsto (fun x ↦ ‖hessianMatrix f x - hessianMatrix f xStar‖) (𝓝 xStar) (𝓝 0) := by
    have hclm : Tendsto (fun x ↦ ‖Optimization.gradHessian f x - Optimization.gradHessian f xStar‖)
        (𝓝 xStar) (𝓝 0) := by
      have hdiff : Tendsto (fun x ↦ fderiv ℝ (gradient f) x - Optimization.gradHessian f xStar)
          (𝓝 xStar) (𝓝 0) := by
        have hsub0 : Optimization.gradHessian f xStar - Optimization.gradHessian f xStar = 0 :=
          sub_self _
        rw [← hsub0, Optimization.gradHessian_def f xStar]
        exact hH_cont.tendsto.sub tendsto_const_nhds
      simpa only [Optimization.gradHessian_def, norm_zero] using hdiff.norm
    refine hclm.congr fun x ↦ ?_
    rw [← toEuclideanCLM_hessianMatrix f x, ← toEuclideanCLM_hessianMatrix f xStar, ← map_sub]
    exact Matrix.l2_opNorm_toEuclideanCLM _
  exact ⟨hg_fderiv, hnorm_H, (hf.eventually (by simp)).mono fun _ hx ↦ isSymm_hessianMatrix hx⟩

private lemma posDef_and_inv_sub_bound_of_norm_sub_lt {n : ℕ} (hn : 0 < n)
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef) :
    ∃ δ_M > 0, ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → ‖M - M₀‖ < δ_M →
      (M - (1 / 2 : ℝ) • M₀).PosSemidef ∧ M.PosDef ∧
        ‖M⁻¹‖ ≤ 2 * ‖M₀⁻¹‖ ∧ ‖M⁻¹ - M₀⁻¹‖ ≤ 2 * ‖M₀⁻¹‖ ^ 2 * ‖M - M₀‖ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let q₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp)
  have hq₀_cont : Continuous q₀ := by simp only [q₀, dotProduct, mulVec]; fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩ hq₀_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by
    have : u₀ = 0 := WithLp.ofLp_injective 2 h; simp [this] at hu₀_norm
  have hμ_pos : 0 < q₀ u₀ := hM₀.re_dotProduct_pos hu₀_ne
  have hq₀_lb : ∀ u : EuclideanSpace ℝ (Fin n), q₀ u₀ * ‖u‖ ^ 2 ≤ q₀ u := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp [q₀]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hle : q₀ u₀ ≤ q₀ (‖u‖⁻¹ • u) :=
        hu₀_min (by simp [norm_smul, hnorm_pos.ne'])
      have hscale : q₀ (‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * q₀ u := by
        simp only [q₀, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hscale] at hle
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hnorm_pos
      calc q₀ u₀ * ‖u‖ ^ 2 = ‖u‖ ^ 2 * q₀ u₀ := mul_comm _ _
        _ ≤ ‖u‖ ^ 2 * ((‖u‖ ^ 2)⁻¹ * q₀ u) := mul_le_mul_of_nonneg_left hle hsq_pos.le
        _ = q₀ u := by field_simp [hsq_pos.ne']
  refine ⟨min (q₀ u₀ / 2) (1 / (2 * ‖M₀⁻¹‖ + 1)),
    lt_min (half_pos hμ_pos) (by positivity), fun M hM_symm hM_dist_min ↦ ?_⟩
  have hM_dist : ‖M - M₀‖ < q₀ u₀ / 2 := hM_dist_min.trans_le (min_le_left _ _)
  have hM_inv_dist : ‖M - M₀‖ < 1 / (2 * ‖M₀⁻¹‖ + 1) := hM_dist_min.trans_le (min_le_right _ _)
  have hhalf_psd : (M - (1 / 2 : ℝ) • M₀).PosSemidef := by
    have hherm : (M - (1 / 2 : ℝ) • M₀).IsHermitian :=
      (isHermitian_of_isSymm hM_symm).sub
        (hM₀.isHermitian.smul (isSelfAdjoint_iff.mpr (by simp : star (1 / 2 : ℝ) = 1 / 2)))
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hsplit : star v ⬝ᵥ ((M - (1 / 2 : ℝ) • M₀) *ᵥ v) =
        (1 / 2 : ℝ) * q₀ u + ⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M - M₀) u⟫_ℝ := by
      change star v ⬝ᵥ ((M - (1 / 2 : ℝ) • M₀) *ᵥ v) =
        (1 / 2 : ℝ) * q₀ u + ⟪u, Matrix.toEuclideanLin (M - M₀) u⟫_ℝ
      rw [star_trivial, inner_toEuclideanLin_eq_dotProduct (M - M₀) u u]
      simp only [q₀, u, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have hcs : |⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M - M₀) u⟫_ℝ| ≤
        ‖M - M₀‖ * ‖u‖ ^ 2 := by
      calc |⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M - M₀) u⟫_ℝ|
          ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M - M₀) u‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖M - M₀‖ * ‖u‖) := mul_le_mul_of_nonneg_left
            ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M - M₀)).le_opNorm u) (norm_nonneg u)
        _ = ‖M - M₀‖ * ‖u‖ ^ 2 := by ring
    have hlb1 := (abs_le.mp hcs).1
    have hlb2 := hq₀_lb u
    have hdist_le : ‖M - M₀‖ * ‖u‖ ^ 2 ≤ (q₀ u₀ / 2) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM_dist.le (sq_nonneg ‖u‖)
    rw [hsplit]; linarith
  have hhalf_pd : ((1 / 2 : ℝ) • M₀).PosDef := hM₀.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hM_pd : M.PosDef := by
    rw [show M = (1 / 2 : ℝ) • M₀ + (M - (1 / 2 : ℝ) • M₀) by abel]
    exact hhalf_pd.add_posSemidef hhalf_psd
  have hres : M⁻¹ - M₀⁻¹ = M⁻¹ * (M₀ - M) * M₀⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M⁻¹ M₀ M₀⁻¹,
      mul_nonsing_inv M₀ (M₀.isUnit_iff_isUnit_det.mp hM₀.isUnit), Matrix.mul_one,
      nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM_pd.isUnit), Matrix.one_mul]
  have hMinv_le : ‖M⁻¹‖ ≤ 2 * ‖M₀⁻¹‖ := by
    have h1 : ‖M⁻¹ - M₀⁻¹‖ ≤ ‖M⁻¹‖ * ‖M - M₀‖ * ‖M₀⁻¹‖ := by
      rw [hres]
      have hmul := (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (l2_opNorm_mul M⁻¹ (M₀ - M)) (norm_nonneg M₀⁻¹))
      rwa [norm_sub_rev M₀ M] at hmul
    have h2 : ‖M - M₀‖ * ‖M₀⁻¹‖ ≤ 1 / 2 := by
      have hden_pos : 0 < 2 * ‖M₀⁻¹‖ + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hM_inv_dist.le (norm_nonneg M₀⁻¹)
      calc ‖M - M₀‖ * ‖M₀⁻¹‖ ≤ (1 / (2 * ‖M₀⁻¹‖ + 1)) * ‖M₀⁻¹‖ := hmul
        _ ≤ 1 / 2 := by rw [one_div_mul_eq_div, div_le_div_iff₀ hden_pos zero_lt_two]; linarith
    have htri : ‖M⁻¹‖ ≤ ‖M₀⁻¹‖ + ‖M⁻¹ - M₀⁻¹‖ := by simpa using norm_add_le M₀⁻¹ (M⁻¹ - M₀⁻¹)
    have hhalf : ‖M⁻¹‖ * ‖M - M₀‖ * ‖M₀⁻¹‖ ≤ (1 / 2) * ‖M⁻¹‖ := by
      rw [mul_assoc]; nlinarith [norm_nonneg M⁻¹]
    linarith
  have hsub_le : ‖M⁻¹ - M₀⁻¹‖ ≤ 2 * ‖M₀⁻¹‖ ^ 2 * ‖M - M₀‖ := by
    rw [hres]
    have h1 := (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul M⁻¹ (M₀ - M))
      (norm_nonneg M₀⁻¹))
    rw [norm_sub_rev M₀ M] at h1
    calc ‖M⁻¹ * (M₀ - M) * M₀⁻¹‖ ≤ ‖M⁻¹‖ * ‖M - M₀‖ * ‖M₀⁻¹‖ := h1
      _ ≤ (2 * ‖M₀⁻¹‖) * ‖M - M₀‖ * ‖M₀⁻¹‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMinv_le (norm_nonneg _))
            (norm_nonneg _)
      _ = 2 * ‖M₀⁻¹‖ ^ 2 * ‖M - M₀‖ := by ring
  exact ⟨hhalf_psd, hM_pd, hMinv_le, hsub_le⟩

private lemma ocaOuterStep_nonlinear_decomp {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x xStar : EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hRH : IsUnit (R + hessianMatrix f x)) (hHx : IsUnit (hessianMatrix f x)) :
    ocaOuterStep R f k x - xStar =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (ocaIterMatrix R (hessianMatrix f x) ^ (k + 1)) (x - xStar) +
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (1 - ocaIterMatrix R (hessianMatrix f x) ^ (k + 1))
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x)⁻¹
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) (x - xStar) -
            gradient f x)) := by
  set H := hessianMatrix f x
  set T := ocaIterMatrix R H
  have hdetH := H.isUnit_iff_isUnit_det.mp hHx
  rw [ocaOuterStep_eq_sub]
  apply WithLp.ofLp_injective 2
  change (x - WithLp.toLp 2 (ocaDir R H (gradient f x).ofLp k) - xStar).ofLp =
    (T ^ (k + 1)) *ᵥ (x - xStar).ofLp +
      (1 - T ^ (k + 1)) *ᵥ (H⁻¹ *ᵥ (H *ᵥ (x - xStar).ofLp - (gradient f x).ofLp))
  have hHH : H⁻¹ *ᵥ (H *ᵥ (x - xStar).ofLp) = (x - xStar).ofLp := by
    rw [mulVec_mulVec (x - xStar).ofLp H⁻¹ H, nonsing_inv_mul H hdetH, one_mulVec]
  rw [WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_toLp,
    ocaDir_eq_one_sub_pow_mul_inv hRH hHx (gradient f x).ofLp k, mulVec_sub,
    hHH, sub_mulVec, one_mulVec, sub_mulVec, one_mulVec, mulVec_sub, WithLp.ofLp_sub]
  change x.ofLp - (H⁻¹ *ᵥ (∇ f x).ofLp - T ^ (k + 1) *ᵥ (H⁻¹ *ᵥ (∇ f x).ofLp)) - xStar.ofLp =
    T ^ (k + 1) *ᵥ (x.ofLp - xStar.ofLp) +
      ((x.ofLp - xStar.ofLp - H⁻¹ *ᵥ (∇ f x).ofLp) -
        (T ^ (k + 1) *ᵥ (x.ofLp - xStar.ofLp) - T ^ (k + 1) *ᵥ (H⁻¹ *ᵥ (∇ f x).ofLp)))
  abel

private lemma oca_local_superlinear_core {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f xStar) (hgrad : gradient f xStar = 0)
    (hH : (hessianMatrix f xStar).PosDef)
    (S Sinv : Matrix (Fin n) (Fin n) ℝ) (hSSinv : S * Sinv = 1) (hSinvS : Sinv * S = 1)
    {q0 : ℝ} (hq0_pos : 0 < q0) (hq0_lt : q0 < 1)
    {P_mat : Matrix (Fin n) (Fin n) ℝ → Prop}
    {R_set : Matrix (Fin n) (Fin n) ℝ → Prop}
    (hP_nhds : ∀ᶠ x in 𝓝 xStar, P_mat (hessianMatrix f x))
    (hMat_bound : ∀ {R M : Matrix (Fin n) (Fin n) ℝ}, R_set R → P_mat M → M.IsSymm →
      M.PosDef ∧ (R + M).PosDef ∧ ‖S * ocaIterMatrix R M * Sinv‖ ≤ q0) :
    ∃ δ > 0, ∃ δ₁ ≥ δ, ∀ (Rseq : ℕ → Matrix (Fin n) (Fin n) ℝ),
      (∀ k, R_set (Rseq k)) →
      ∀ x₀ ∈ Metric.ball xStar δ,
      let traj : ℕ → EuclideanSpace ℝ (Fin n) :=
        Nat.rec x₀ (fun k x ↦ ocaOuterStep (Rseq k) f k x)
      (∀ k, traj k ∈ Metric.ball xStar δ₁) ∧
      Optimization.ConvergesQSuperlinearlyTo traj xStar := by
  have hS_norm_pos : 0 < ‖S‖ := by
    by_contra hle
    have h0 : S = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg S))
    rw [h0, Matrix.zero_mul] at hSSinv
    simpa using congr_fun (congr_fun hSSinv ⟨0, hn⟩) ⟨0, hn⟩
  have hSinv_norm_pos : 0 < ‖Sinv‖ := by
    by_contra hle
    have h0 : Sinv = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg Sinv))
    rw [h0, Matrix.mul_zero] at hSSinv
    simpa using congr_fun (congr_fun hSSinv ⟨0, hn⟩) ⟨0, hn⟩
  set H0 := hessianMatrix f xStar
  obtain ⟨hg_fderiv, hnorm_H, hev_symm⟩ := contDiffAt_two_hessian_props hf
  obtain ⟨δ_H, hδ_H_pos, hH_pert⟩ := posDef_and_inv_sub_bound_of_norm_sub_lt hn hH
  let LS := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S
  let LSinv := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Sinv
  have hLSinv_LS : ∀ v : EuclideanSpace ℝ (Fin n), LSinv (LS v) = v := fun v ↦ by
    apply WithLp.ofLp_injective 2
    change Sinv *ᵥ (S *ᵥ v.ofLp) = v.ofLp
    rw [mulVec_mulVec, hSinvS, one_mulVec]
  have hLS_conj : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      LS (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v) =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (S * M * Sinv) (LS v) := fun M v ↦ by
    apply WithLp.ofLp_injective 2
    change S *ᵥ (M *ᵥ v.ofLp) = (S * M * Sinv) *ᵥ (S *ᵥ v.ofLp)
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (S * M) Sinv S, hSinvS, Matrix.mul_one]
  have hconj_pow : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (m : ℕ),
      S * (M ^ m) * Sinv = (S * M * Sinv) ^ m := fun M m ↦ by
    induction m with
    | zero => simp [hSSinv]
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Sinv S (M * Sinv), hSinvS, Matrix.one_mul]
  have hrem_small : ∀ θ > 0, ∀ᶠ x in 𝓝 xStar,
      (hessianMatrix f x).IsSymm ∧ P_mat (hessianMatrix f x) ∧
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x)⁻¹
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) (x - xStar) -
          gradient f x)‖ ≤ θ * ‖x - xStar‖ := by
    intro θ hθ
    let C_inv : ℝ := 2 * ‖H0⁻¹‖ + 1
    have hCinv_pos : 0 < C_inv := by positivity
    let ε_H : ℝ := min δ_H (θ / (2 * C_inv))
    have hev_H : ∀ᶠ x in 𝓝 xStar, ‖hessianMatrix f x - H0‖ < ε_H :=
      hnorm_H.eventually (gt_mem_nhds (lt_min hδ_H_pos (div_pos hθ (by positivity))))
    have hev_grad := hg_fderiv.isLittleO.bound (show 0 < θ / (2 * C_inv) by positivity)
    filter_upwards [hev_symm, hP_nhds, hev_H, hev_grad] with x hx_symm hx_P hx_H hx_grad
    obtain ⟨_, _, hHx_inv_le, _⟩ :=
      hH_pert (hessianMatrix f x) hx_symm (hx_H.trans_le (min_le_left _ _))
    have hsplit_g : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) (x - xStar) -
        gradient f x =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x - H0) (x - xStar) -
          (gradient f x - gradient f xStar - Optimization.gradHessian f xStar (x - xStar)) := by
      have hsub : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x - H0))
          (x - xStar) =
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x)) (x - xStar) -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H0) (x - xStar) := by
        apply WithLp.ofLp_injective 2
        change (hessianMatrix f x - H0) *ᵥ (x - xStar).ofLp =
          hessianMatrix f x *ᵥ (x - xStar).ofLp - H0 *ᵥ (x - xStar).ofLp
        rw [sub_mulVec]
      rw [hsub, toEuclideanCLM_hessianMatrix f xStar, hgrad, sub_zero]
      abel
    have hH_part : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x - H0)
        (x - xStar)‖ ≤ (θ / (2 * C_inv)) * ‖x - xStar‖ := by
      have h1 := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (hessianMatrix f x - H0)).le_opNorm (x - xStar)
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hx_H.le.trans (min_le_right _ _)) (norm_nonneg _))
    have hsum_g : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) (x - xStar) -
        gradient f x‖ ≤ (θ / C_inv) * ‖x - xStar‖ := by
      rw [hsplit_g]
      refine (norm_sub_le _ _).trans ?_
      have h3 := add_le_add hH_part hx_grad
      have hadd : θ / (2 * C_inv) * ‖x - xStar‖ + θ / (2 * C_inv) * ‖x - xStar‖ =
          (θ / C_inv) * ‖x - xStar‖ := by field_simp [hCinv_pos.ne']; ring
      exact h3.trans_eq hadd
    have hinv_op := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x)⁻¹).le_opNorm
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) (x - xStar) - gradient f x)
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hinv_op
    have hinv_C : ‖(hessianMatrix f x)⁻¹‖ ≤ C_inv := by dsimp only [C_inv]; linarith
    refine ⟨hx_symm, hx_P, ?_⟩
    calc _ ≤ ‖(hessianMatrix f x)⁻¹‖ *
            ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) (x - xStar) -
              gradient f x‖ := hinv_op
      _ ≤ C_inv * ((θ / C_inv) * ‖x - xStar‖) :=
          mul_le_mul hinv_C hsum_g (norm_nonneg _) hCinv_pos.le
      _ = θ * ‖x - xStar‖ := by field_simp [hCinv_pos.ne']
  let step_S_bound : ∀ {R : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {θ : ℝ}
      (k : ℕ), R_set R → (hessianMatrix f x).IsSymm → P_mat (hessianMatrix f x) →
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x)⁻¹
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) (x - xStar) -
          gradient f x)‖ ≤ θ * ‖x - xStar‖ → 0 ≤ θ →
      ‖LS (ocaOuterStep R f k x - xStar)‖ ≤
        (q0 ^ (k + 1) + 2 * ‖S‖ * ‖Sinv‖ * θ) * ‖LS (x - xStar)‖ := by
    intro R x θ k hR_set hx_symm hx_P hwx hθ_nn
    obtain ⟨hHx, hRHx, hBx⟩ := hMat_bound hR_set hx_P hx_symm
    rw [ocaOuterStep_nonlinear_decomp k hRHx.isUnit hHx.isUnit, map_add]
    set w := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x)⁻¹
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) (x - xStar) - gradient f x)
    set Bx := S * ocaIterMatrix R (hessianMatrix f x) * Sinv
    have hterm1 : ‖LS (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (ocaIterMatrix R (hessianMatrix f x) ^ (k + 1)) (x - xStar))‖ ≤
        q0 ^ (k + 1) * ‖LS (x - xStar)‖ := by
      rw [hLS_conj, hconj_pow]
      have h1 := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Bx ^ (k + 1))).le_opNorm
        (LS (x - xStar))
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
      have hpow : ‖Bx ^ (k + 1)‖ ≤ q0 ^ (k + 1) :=
        (norm_pow_le' Bx (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg Bx) hBx (k + 1))
      exact h1.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    have hterm2 : ‖LS (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (1 - ocaIterMatrix R (hessianMatrix f x) ^ (k + 1)) w)‖ ≤
        2 * ‖S‖ * ‖Sinv‖ * θ * ‖LS (x - xStar)‖ := by
      have h1T : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (1 - ocaIterMatrix R (hessianMatrix f x) ^ (k + 1))) w =
          w - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (ocaIterMatrix R (hessianMatrix f x) ^ (k + 1)) w := by
        rw [map_sub, sub_apply]
        congr 1; apply WithLp.ofLp_injective 2; simp
      rw [h1T, map_sub, hLS_conj (ocaIterMatrix R (hessianMatrix f x) ^ (k + 1)) w, hconj_pow]
      have h1 := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Bx ^ (k + 1))).le_opNorm (LS w)
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
      have hpow_le_one : ‖Bx ^ (k + 1)‖ ≤ 1 :=
        (norm_pow_le' Bx (Nat.succ_pos k)).trans
          ((pow_le_pow_left₀ (norm_nonneg Bx) hBx (k + 1)).trans (pow_le_one₀ hq0_pos.le hq0_lt.le))
      have hsub_w : ‖LS w - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Bx ^ (k + 1)) (LS w)‖ ≤
          2 * ‖LS w‖ := by
        refine (norm_sub_le _ _).trans ?_
        linarith [h1.trans (mul_le_of_le_one_left (norm_nonneg (LS w)) hpow_le_one)]
      have hLSw : ‖LS w‖ ≤ ‖S‖ * ‖w‖ := by
        simpa [LS, Matrix.l2_opNorm_toEuclideanCLM] using LS.le_opNorm w
      have he_S : ‖x - xStar‖ ≤ ‖Sinv‖ * ‖LS (x - xStar)‖ := by
        conv_lhs => rw [← hLSinv_LS (x - xStar)]
        simpa [LSinv, Matrix.l2_opNorm_toEuclideanCLM] using LSinv.le_opNorm (LS (x - xStar))
      calc _ ≤ 2 * ‖LS w‖ := hsub_w
        _ ≤ 2 * (‖S‖ * ‖w‖) := mul_le_mul_of_nonneg_left hLSw zero_le_two
        _ ≤ 2 * (‖S‖ * (θ * ‖x - xStar‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwx hS_norm_pos.le) zero_le_two
        _ ≤ 2 * (‖S‖ * (θ * (‖Sinv‖ * ‖LS (x - xStar)‖))) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_S hθ_nn) hS_norm_pos.le)
            zero_le_two
        _ = 2 * ‖S‖ * ‖Sinv‖ * θ * ‖LS (x - xStar)‖ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  let θ₀ : ℝ := ((1 - q0) / 4) / (2 * ‖S‖ * ‖Sinv‖)
  have hθ₀_pos : 0 < θ₀ := div_pos (by linarith) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp (hrem_small θ₀ hθ₀_pos)
  let ρ : ℝ := δ₁ / ‖Sinv‖
  have hρ_pos : 0 < ρ := div_pos hδ₁_pos hSinv_norm_pos
  let δ : ℝ := min δ₁ (ρ / ‖S‖)
  refine ⟨δ, lt_min hδ₁_pos (div_pos hρ_pos hS_norm_pos), δ₁, min_le_left _ _,
    fun Rseq hRseq x₀ hx₀ ↦ ?_⟩
  dsimp only
  set traj : ℕ → EuclideanSpace ℝ (Fin n) := Nat.rec x₀ (fun k x ↦ ocaOuterStep (Rseq k) f k x)
  let q_lin : ℝ := (1 + q0) / 2
  have hq_pos : 0 < q_lin := by dsimp only [q_lin]; linarith
  have hq_lt : q_lin < 1 := by dsimp only [q_lin]; linarith
  have hx₀_S : ‖LS (x₀ - xStar)‖ < ρ := by
    have h1 : ‖LS (x₀ - xStar)‖ ≤ ‖S‖ * ‖x₀ - xStar‖ := by
      simpa [LS, Matrix.l2_opNorm_toEuclideanCLM] using LS.le_opNorm (x₀ - xStar)
    calc ‖LS (x₀ - xStar)‖ ≤ ‖S‖ * ‖x₀ - xStar‖ := h1
      _ < ‖S‖ * (ρ / ‖S‖) :=
          mul_lt_mul_of_pos_left ((Metric.mem_ball.mp hx₀).trans_le (min_le_right _ _)) hS_norm_pos
      _ = ρ := mul_div_cancel₀ ρ hS_norm_pos.ne'
  have hS_to_ball : ∀ x : EuclideanSpace ℝ (Fin n), ‖LS (x - xStar)‖ < ρ →
      x ∈ Metric.ball xStar δ₁ := fun x hxS ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; conv_lhs => rw [← hLSinv_LS (x - xStar)]
    have h1 : ‖LSinv (LS (x - xStar))‖ ≤ ‖Sinv‖ * ‖LS (x - xStar)‖ := by
      simpa [LSinv, Matrix.l2_opNorm_toEuclideanCLM] using LSinv.le_opNorm (LS (x - xStar))
    calc ‖LSinv (LS (x - xStar))‖ ≤ ‖Sinv‖ * ‖LS (x - xStar)‖ := h1
      _ < ‖Sinv‖ * ρ := mul_lt_mul_of_pos_left hxS hSinv_norm_pos
      _ = δ₁ := mul_div_cancel₀ δ₁ hSinv_norm_pos.ne'
  have htraj_S : ∀ k : ℕ, ‖LS (traj k - xStar)‖ ≤ q_lin ^ k * ‖LS (x₀ - xStar)‖ ∧
      ‖LS (traj k - xStar)‖ < ρ := fun k ↦ by
    induction k with
    | zero => simpa [traj] using hx₀_S
    | succ k ih =>
      obtain ⟨hx_symm, hx_P, hwx⟩ := hball₁ _ (hS_to_ball _ ih.2)
      have hstep := step_S_bound k (hRseq k) hx_symm hx_P hwx hθ₀_pos.le
      have hrate : q0 ^ (k + 1) + 2 * ‖S‖ * ‖Sinv‖ * θ₀ ≤ q_lin := by
        have hpow_le : q0 ^ (k + 1) ≤ q0 := by
          simpa using pow_le_pow_of_le_one hq0_pos.le hq0_lt.le (Nat.succ_pos k)
        have hθ_eq : 2 * ‖S‖ * ‖Sinv‖ * θ₀ = (1 - q0) / 4 := by
          dsimp only [θ₀]; field_simp [hS_norm_pos.ne', hSinv_norm_pos.ne']
        dsimp only [q_lin]; linarith
      have hle_next : ‖LS (traj (k + 1) - xStar)‖ ≤ q_lin ^ (k + 1) * ‖LS (x₀ - xStar)‖ := by
        change ‖LS (ocaOuterStep (Rseq k) f k (traj k) - xStar)‖ ≤ _
        calc ‖LS (ocaOuterStep (Rseq k) f k (traj k) - xStar)‖
            ≤ q_lin * ‖LS (traj k - xStar)‖ :=
              hstep.trans (mul_le_mul_of_nonneg_right hrate (norm_nonneg _))
          _ ≤ q_lin * (q_lin ^ k * ‖LS (x₀ - xStar)‖) := mul_le_mul_of_nonneg_left ih.1 hq_pos.le
          _ = q_lin ^ (k + 1) * ‖LS (x₀ - xStar)‖ := by rw [pow_succ', mul_assoc]
      refine ⟨hle_next, hle_next.trans_lt (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (pow_le_one₀ hq_pos.le hq_lt.le) (norm_nonneg _))
        (by simpa using hx₀_S))⟩
  have htraj_tendsto : Tendsto traj atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).mul_const
        ‖LS (x₀ - xStar)‖).const_mul ‖Sinv‖)
    conv_lhs => rw [← hLSinv_LS (traj k - xStar)]
    have h1 : ‖LSinv (LS (traj k - xStar))‖ ≤ ‖Sinv‖ * ‖LS (traj k - xStar)‖ := by
      simpa [LSinv, Matrix.l2_opNorm_toEuclideanCLM] using LSinv.le_opNorm (LS (traj k - xStar))
    rw [← map_sub LS x₀ xStar]
    exact h1.trans (mul_le_mul_of_nonneg_left (htraj_S k).1 hSinv_norm_pos.le)
  refine ⟨fun k ↦ hS_to_ball _ (htraj_S k).2, ?_⟩
  rw [Optimization.convergesQSuperlinearlyTo_iff]
  intro r hr
  let κ : ℝ := ‖Sinv‖ * ‖S‖
  have hκ_pos : 0 < κ := mul_pos hSinv_norm_pos hS_norm_pos
  let θ_r : ℝ := (r / 2) / (2 * κ ^ 2)
  have hθ_r_pos : 0 < θ_r := div_pos (half_pos hr) (by positivity)
  have hev_k := htraj_tendsto.eventually (hrem_small θ_r hθ_r_pos)
  have hpow_zero : Tendsto (fun k : ℕ ↦ κ * q0 ^ (k + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0_pos.le hq0_lt).comp
      (tendsto_add_atTop_nat 1)).const_mul κ
  have hev_pow : ∀ᶠ k in atTop, κ * q0 ^ (k + 1) ≤ r / 2 :=
    (hpow_zero.eventually (gt_mem_nhds (half_pos hr))).mono fun _ hk ↦ hk.le
  filter_upwards [hev_k, hev_pow] with k ⟨hx_symm, hx_P, hwx⟩ hk_pow
  rw [dist_eq_norm, dist_eq_norm]
  change ‖ocaOuterStep (Rseq k) f k (traj k) - xStar‖ ≤ r * ‖traj k - xStar‖
  have hstep := step_S_bound k (hRseq k) hx_symm hx_P hwx hθ_r_pos.le
  have hLSe : ‖LS (traj k - xStar)‖ ≤ ‖S‖ * ‖traj k - xStar‖ := by
    simpa [LS, Matrix.l2_opNorm_toEuclideanCLM] using LS.le_opNorm (traj k - xStar)
  have hnext_e : ‖ocaOuterStep (Rseq k) f k (traj k) - xStar‖ ≤
      ‖Sinv‖ * ‖LS (ocaOuterStep (Rseq k) f k (traj k) - xStar)‖ := by
    conv_lhs => rw [← hLSinv_LS (ocaOuterStep (Rseq k) f k (traj k) - xStar)]
    simpa [LSinv, Matrix.l2_opNorm_toEuclideanCLM] using
      LSinv.le_opNorm (LS (ocaOuterStep (Rseq k) f k (traj k) - xStar))
  have hcoef_le : ‖Sinv‖ * (q0 ^ (k + 1) + 2 * ‖S‖ * ‖Sinv‖ * θ_r) * ‖S‖ ≤ r := by
    have h2θ : ‖Sinv‖ * (2 * ‖S‖ * ‖Sinv‖ * θ_r) * ‖S‖ = r / 2 := by
      dsimp only [θ_r, κ]; field_simp [hS_norm_pos.ne', hSinv_norm_pos.ne']
    have hpow_eq : ‖Sinv‖ * q0 ^ (k + 1) * ‖S‖ = κ * q0 ^ (k + 1) := by dsimp only [κ]; ring
    linarith
  have hcoef_nn : 0 ≤ q0 ^ (k + 1) + 2 * ‖S‖ * ‖Sinv‖ * θ_r := by positivity
  calc ‖ocaOuterStep (Rseq k) f k (traj k) - xStar‖
      ≤ ‖Sinv‖ * ‖LS (ocaOuterStep (Rseq k) f k (traj k) - xStar)‖ := hnext_e
    _ ≤ ‖Sinv‖ * ((q0 ^ (k + 1) + 2 * ‖S‖ * ‖Sinv‖ * θ_r) * ‖LS (traj k - xStar)‖) :=
        mul_le_mul_of_nonneg_left hstep hSinv_norm_pos.le
    _ ≤ ‖Sinv‖ * ((q0 ^ (k + 1) + 2 * ‖S‖ * ‖Sinv‖ * θ_r) * (‖S‖ * ‖traj k - xStar‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLSe hcoef_nn) hSinv_norm_pos.le
    _ = (‖Sinv‖ * (q0 ^ (k + 1) + 2 * ‖S‖ * ‖Sinv‖ * θ_r) * ‖S‖) * ‖traj k - xStar‖ := by ring
    _ ≤ r * ‖traj k - xStar‖ := mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)

/-- **Main local Q-superlinear convergence theorem for OCA**: around any `C^2` critical point
`xStar` (`gradient f xStar = 0`) with `(hessianMatrix f xStar).PosDef` and `R.PosDef`, there exist
radii `0 < δ ≤ δ₁` such that for every `x₀ ∈ Metric.ball xStar δ`, the trajectory
`ocaTrajectory R f x₀` stays inside `Metric.ball xStar δ₁` for all `k` and converges
Q-superlinearly to `xStar`. -/
theorem exists_ball_convergesQSuperlinearlyTo_ocaTrajectory {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hgrad : gradient f xStar = 0)
    (hH : (hessianMatrix f xStar).PosDef) (hR : R.PosDef) :
    ∃ δ > 0, ∃ δ₁ ≥ δ, ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ k, ocaTrajectory R f x₀ k ∈ Metric.ball xStar δ₁) ∧
      Optimization.ConvergesQSuperlinearlyTo (ocaTrajectory R f x₀) xStar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, 1, le_rfl, fun x₀ _ ↦ ⟨fun k ↦ ?_, fun r hr ↦ ?_⟩⟩
    · rw [Subsingleton.elim (ocaTrajectory R f x₀ k) xStar]; exact Metric.mem_ball_self zero_lt_one
    · refine Eventually.of_forall fun k ↦ ?_
      rw [Subsingleton.elim (ocaTrajectory R f x₀ (k + 1)) xStar,
        Subsingleton.elim (ocaTrajectory R f x₀ k) xStar, dist_self, mul_zero]
  · set H0 := hessianMatrix f xStar
    let hH0h := hH.isHermitian
    let U : Matrix (Fin n) (Fin n) ℝ := (hH0h.eigenvectorUnitary : Matrix _ _ ℝ)
    have hU : U ∈ unitaryGroup (Fin n) ℝ := hH0h.eigenvectorUnitary.prop
    let S : Matrix (Fin n) (Fin n) ℝ :=
      U * diagonal (fun i ↦ Real.sqrt (hH0h.eigenvalues i)) * star U
    let Sinv : Matrix (Fin n) (Fin n) ℝ :=
      U * diagonal (fun i ↦ (Real.sqrt (hH0h.eigenvalues i))⁻¹) * star U
    have hS_symm : S.IsSymm := by
      rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
      simp [S, star_eq_conjTranspose, Matrix.mul_assoc]
    have hSinv_symm : Sinv.IsSymm := by
      rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
      simp [Sinv, star_eq_conjTranspose, Matrix.mul_assoc]
    have hSSinv : S * Sinv = 1 := by
      dsimp only [S, Sinv]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, Unitary.star_mul_self_of_mem hU, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
      have hd : (diagonal fun i ↦ Real.sqrt (hH0h.eigenvalues i) *
          (Real.sqrt (hH0h.eigenvalues i))⁻¹) = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hH.eigenvalues_pos i)).ne']
        · simp [hij]
      rw [hd, Matrix.one_mul, Unitary.mul_star_self_of_mem hU]
    have hSinvS : Sinv * S = 1 := by
      have ht := congr_arg Matrix.transpose hSSinv
      rwa [transpose_mul, hSinv_symm.eq, hS_symm.eq, transpose_one] at ht
    have hSS_eq : S * S = H0 := by
      have hspec : H0 = U * diagonal hH0h.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hH0h.spectral_theorem
      conv_rhs => rw [hspec]
      dsimp only [S]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, Unitary.star_mul_self_of_mem hU, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hH.eigenvalues_pos i).le]
      · simp [hij]
    set T0 := ocaIterMatrix R H0
    set B0 := S * T0 * Sinv
    have hB0_lt : ‖B0‖ < 1 := by
      have hstein := posDef_stein_oca_pow hR hH 1 zero_lt_one; rw [pow_one] at hstein
      have hcong : Sinvᴴ * (H0 - T0ᴴ * H0 * T0) * Sinv = 1 - B0ᴴ * B0 := by
        have hSh : Sᴴ = S := isHermitian_of_isSymm hS_symm
        have hSinvh : Sinvᴴ = Sinv := isHermitian_of_isSymm hSinv_symm
        have h1 : Sinv * H0 * Sinv = 1 := by
          calc Sinv * H0 * Sinv = Sinv * (S * S) * Sinv := by rw [hSS_eq]
            _ = (Sinv * S) * (S * Sinv) := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hSinvS, hSSinv, Matrix.one_mul]
        have h2 : B0ᴴ * B0 = Sinv * (T0ᴴ * H0 * T0) * Sinv := by
          calc B0ᴴ * B0 = (S * T0 * Sinv)ᴴ * (S * T0 * Sinv) := rfl
            _ = Sinvᴴ * (S * T0)ᴴ * (S * T0 * Sinv) := by rw [conjTranspose_mul]
            _ = Sinvᴴ * (T0ᴴ * Sᴴ) * (S * T0 * Sinv) := by rw [conjTranspose_mul S T0]
            _ = Sinv * (T0ᴴ * S) * (S * T0 * Sinv) := by rw [hSinvh, hSh]
            _ = Sinv * (T0ᴴ * (S * S) * T0) * Sinv := by simp only [Matrix.mul_assoc]
            _ = Sinv * (T0ᴴ * H0 * T0) * Sinv := by rw [hSS_eq]
        rw [hSinvh, Matrix.mul_sub, Matrix.sub_mul, h1, h2]
      have h1B_pd : (1 - B0ᴴ * B0).PosDef := by
        rw [← hcong]
        exact hstein.conjTranspose_mul_mul_same
          (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr ⟨S, hSinvS⟩))
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      obtain ⟨v, hv_norm, hv_eig, _⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self B0
      have hv_ne : v.ofLp ≠ 0 := fun hz ↦ by
        have : v = 0 := WithLp.ofLp_injective 2 hz; simp [this] at hv_norm
      have hpos := h1B_pd.re_dotProduct_pos hv_ne
      have heval : v.ofLp ⬝ᵥ ((1 - B0ᴴ * B0) *ᵥ v.ofLp) = 1 - ‖B0‖ ^ 2 := by
        rw [← inner_toEuclideanLin_eq_dotProduct, map_sub, LinearMap.sub_apply,
          show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v from by
            apply WithLp.ofLp_injective 2; simp,
          hv_eig, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow,
          mul_one]
        simp
      have hpos' : 0 < v.ofLp ⬝ᵥ ((1 - B0ᴴ * B0) *ᵥ v.ofLp) := by simpa using hpos
      rw [heval] at hpos'; nlinarith [norm_nonneg B0]
    let η : ℝ := max ((1 + ‖B0‖) / 2) (1 / 2)
    have hη_pos : 0 < η := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hη_lt : η < 1 := max_lt (by linarith) (by norm_num)
    have hS_norm_pos : 0 < ‖S‖ := by
      by_contra hle
      have h0 : S = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg S))
      rw [h0, Matrix.zero_mul] at hSSinv
      simpa using congr_fun (congr_fun hSSinv ⟨0, hn⟩) ⟨0, hn⟩
    have hSinv_norm_pos : 0 < ‖Sinv‖ := by
      by_contra hle
      have h0 : Sinv = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg Sinv))
      rw [h0, Matrix.mul_zero] at hSSinv
      simpa using congr_fun (congr_fun hSSinv ⟨0, hn⟩) ⟨0, hn⟩
    obtain ⟨δ_H, hδ_H_pos, hH_pert⟩ := posDef_and_inv_sub_bound_of_norm_sub_lt hn hH
    obtain ⟨δ_RH, hδ_RH_pos, hRH_pert⟩ := posDef_and_inv_sub_bound_of_norm_sub_lt hn (hR.add hH)
    let C_B : ℝ := ‖S‖ * (2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ + 1) * ‖Sinv‖
    have hCB_pos : 0 < C_B := mul_pos (mul_pos hS_norm_pos (by positivity)) hSinv_norm_pos
    let ε : ℝ := min (min δ_H δ_RH) ((η - ‖B0‖) / C_B)
    have hε_pos : 0 < ε := lt_min (lt_min hδ_H_pos hδ_RH_pos)
      (div_pos (by have : (1 + ‖B0‖) / 2 ≤ η := le_max_left _ _; linarith) hCB_pos)
    have hP_nhds : ∀ᶠ x in 𝓝 xStar, ‖hessianMatrix f x - H0‖ < ε :=
      (contDiffAt_two_hessian_props hf).2.1.eventually (gt_mem_nhds hε_pos)
    obtain ⟨δ, hδ, δ₁, hδ₁, hcore⟩ := oca_local_superlinear_core hn hf hgrad hH S Sinv hSSinv hSinvS
      hη_pos hη_lt (P_mat := fun M ↦ ‖M - H0‖ < ε) (R_set := fun M ↦ M = R) hP_nhds
      (fun {R' M} hR' hM_lt hM_symm ↦ by
        rw [hR']
        have hMdH : ‖M - H0‖ < δ_H := hM_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have hMdRH : ‖(R + M) - (R + H0)‖ < δ_RH := by
          rw [add_sub_add_left_eq_sub]
          exact hM_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        obtain ⟨_, hM_pd, _, _⟩ := hH_pert M hM_symm hMdH
        obtain ⟨_, hRM_pd, _, hRM_sub⟩ :=
          hRH_pert (R + M) ((isSymm_of_isHermitian hR.isHermitian).add hM_symm) hMdRH
        rw [add_sub_add_left_eq_sub] at hRM_sub
        refine ⟨hM_pd, hRM_pd, ?_⟩
        set Tx := ocaIterMatrix R M
        have hTx_sub : ‖Tx - T0‖ ≤ 2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ * ‖M - H0‖ := by
          rw [show Tx - T0 = ((R + M)⁻¹ - (R + H0)⁻¹) * R from by
            dsimp only [Tx, T0]; rw [ocaIterMatrix_def, ocaIterMatrix_def, Matrix.sub_mul]]
          calc ‖((R + M)⁻¹ - (R + H0)⁻¹) * R‖ ≤ ‖(R + M)⁻¹ - (R + H0)⁻¹‖ * ‖R‖ :=
              l2_opNorm_mul _ _
            _ ≤ (2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖M - H0‖) * ‖R‖ :=
                mul_le_mul_of_nonneg_right hRM_sub (norm_nonneg R)
            _ = 2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ * ‖M - H0‖ := by ring
        have hB_sub : ‖S * Tx * Sinv - B0‖ ≤ C_B * ‖M - H0‖ := by
          rw [show S * Tx * Sinv - B0 = S * (Tx - T0) * Sinv by
            dsimp only [B0]; rw [Matrix.mul_sub, Matrix.sub_mul]]
          have h1 := (l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul S (Tx - T0)) (norm_nonneg Sinv))
          have h2 : ‖S‖ * ‖Tx - T0‖ * ‖Sinv‖ ≤
              ‖S‖ * (2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ * ‖M - H0‖) * ‖Sinv‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTx_sub (norm_nonneg S))
              (norm_nonneg Sinv)
          have h3 : 2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ * ‖M - H0‖ ≤
              (2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ + 1) * ‖M - H0‖ := by nlinarith [norm_nonneg (M - H0)]
          have h4 : ‖S‖ * (2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ * ‖M - H0‖) * ‖Sinv‖ ≤
              C_B * ‖M - H0‖ := by
            dsimp only [C_B]
            calc ‖S‖ * (2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ * ‖M - H0‖) * ‖Sinv‖
                ≤ ‖S‖ * ((2 * ‖(R + H0)⁻¹‖ ^ 2 * ‖R‖ + 1) * ‖M - H0‖) * ‖Sinv‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (norm_nonneg S))
                    (norm_nonneg Sinv)
              _ = _ := by ring
          exact h1.trans (h2.trans h4)
        have hCB_mul : C_B * ‖M - H0‖ ≤ η - ‖B0‖ :=
          (mul_le_mul_of_nonneg_left (hM_lt.le.trans (min_le_right _ _)) hCB_pos.le).trans_eq
            (mul_div_cancel₀ _ hCB_pos.ne')
        have htri : ‖S * Tx * Sinv‖ ≤ ‖B0‖ + ‖S * Tx * Sinv - B0‖ := by
          simpa using norm_add_le B0 (S * Tx * Sinv - B0)
        linarith)
    refine ⟨δ, hδ, δ₁, hδ₁, fun x₀ hx₀ ↦ ?_⟩
    simpa only [← ocaTrajectory_def R f x₀] using hcore (fun _ ↦ R) (fun _ ↦ rfl) x₀ hx₀

end Convergence

/-! ### 2. Adaptive scalar OCA, Algorithm 3 bisection update, and convergence preservation -/

section AdaptiveAndAlgorithm3

open scoped Matrix.Norms.L2Operator

/-- Adaptive scalar-weight OCA trajectory with step-dependent weight sequence `lam : ℕ → ℝ`:
`x₀` at `k = 0`, and `ocaOuterStep (lam k • 1) f k (ocaAdaptiveTrajectory lam f x₀ k)` at
`k + 1`. -/
noncomputable def ocaAdaptiveTrajectory {n : ℕ} (lam : ℕ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => ocaOuterStep (lam k • 1) f k (ocaAdaptiveTrajectory lam f x₀ k)

/-- Structural `Nat.rec` characterization of `Papers.arxiv_2411_06343.ocaAdaptiveTrajectory`. -/
theorem ocaAdaptiveTrajectory_def {n : ℕ} (lam : ℕ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ocaAdaptiveTrajectory lam f x₀ =
      Nat.rec x₀ (fun k x ↦ ocaOuterStep (lam k • 1) f k x) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ocaAdaptiveTrajectory, ih]

/-- Initial iterate `ocaAdaptiveTrajectory lam f x₀ 0 = x₀`. -/
@[simp, grind =]
theorem ocaAdaptiveTrajectory_zero {n : ℕ} (lam : ℕ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ocaAdaptiveTrajectory lam f x₀ 0 = x₀ :=
  rfl

/-- Successor step of `Papers.arxiv_2411_06343.ocaAdaptiveTrajectory`. -/
@[simp, grind =]
theorem ocaAdaptiveTrajectory_succ {n : ℕ} (lam : ℕ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ocaAdaptiveTrajectory lam f x₀ (k + 1) =
      ocaOuterStep (lam k • 1) f k (ocaAdaptiveTrajectory lam f x₀ k) :=
  rfl

/-- Constant scalar weights `fun _ ↦ c` recover the constant-weight trajectory
`ocaTrajectory (c • 1) f x₀`. -/
@[simp]
theorem ocaAdaptiveTrajectory_const {n : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ocaAdaptiveTrajectory (fun _ ↦ c) f x₀ = ocaTrajectory (c • 1) f x₀ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- **Uniform local Q-superlinear convergence for adaptive scalar OCA**: around any `C^2` critical
point `xStar` (`gradient f xStar = 0`) with `(hessianMatrix f xStar).PosDef` and any upper bound
`0 < lamMax`, there exist radii `0 < δ ≤ δ₁` depending only on `(f, xStar, lamMax)` (and **not**
on the weight sequence `lam`) such that for EVERY sequence `lam : ℕ → ℝ` with
`∀ k, 0 < lam k ∧ lam k ≤ lamMax` and EVERY `x₀ ∈ Metric.ball xStar δ`,
`ocaAdaptiveTrajectory lam f x₀` stays in `Metric.ball xStar δ₁` and converges Q-superlinearly
to `xStar`. -/
theorem exists_ball_convergesQSuperlinearlyTo_ocaAdaptiveTrajectory {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} {lamMax : ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hgrad : gradient f xStar = 0)
    (hH : (hessianMatrix f xStar).PosDef) (hlamMax : 0 < lamMax) :
    ∃ δ > 0, ∃ δ₁ ≥ δ, ∀ (lam : ℕ → ℝ), (∀ k, 0 < lam k ∧ lam k ≤ lamMax) →
      ∀ x₀ ∈ Metric.ball xStar δ,
        (∀ k, ocaAdaptiveTrajectory lam f x₀ k ∈ Metric.ball xStar δ₁) ∧
        Optimization.ConvergesQSuperlinearlyTo (ocaAdaptiveTrajectory lam f x₀) xStar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, 1, le_rfl, fun lam _ x₀ _ ↦ ⟨fun k ↦ ?_, fun r hr ↦ ?_⟩⟩
    · rw [Subsingleton.elim (ocaAdaptiveTrajectory lam f x₀ k) xStar]
      exact Metric.mem_ball_self zero_lt_one
    · refine Eventually.of_forall fun k ↦ ?_
      rw [Subsingleton.elim (ocaAdaptiveTrajectory lam f x₀ (k + 1)) xStar,
        Subsingleton.elim (ocaAdaptiveTrajectory lam f x₀ k) xStar, dist_self, mul_zero]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    set H0 := hessianMatrix f xStar
    let hH0h := hH.isHermitian
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH0h.eigenvalues
    let μ_min : ℝ := hH0h.eigenvalues i_min
    have hμ_min_pos : 0 < μ_min := hH.eigenvalues_pos i_min
    let q0 : ℝ := lamMax / (lamMax + μ_min / 2)
    have hq0_pos : 0 < q0 := div_pos hlamMax (by linarith)
    have hq0_lt : q0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hH0_half_pd : ((1 / 2 : ℝ) • H0).PosDef := hH.smul (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨δ_H, hδ_H_pos, hH_pert⟩ := posDef_and_inv_sub_bound_of_norm_sub_lt hn hH
    have hP_nhds : ∀ᶠ x in 𝓝 xStar, ‖hessianMatrix f x - H0‖ < δ_H :=
      (contDiffAt_two_hessian_props hf).2.1.eventually (gt_mem_nhds hδ_H_pos)
    obtain ⟨δ, hδ, δ₁, hδ₁, hcore⟩ := oca_local_superlinear_core hn hf hgrad hH 1 1
      (Matrix.one_mul 1) (Matrix.one_mul 1) hq0_pos hq0_lt
      (P_mat := fun M ↦ ‖M - H0‖ < δ_H) (R_set := fun R ↦ ∃ c, 0 < c ∧ c ≤ lamMax ∧ R = c • 1)
      hP_nhds (fun {R M} ⟨c, hc0, hcM, hRc⟩ hM_lt hM_symm ↦ by
        subst hRc
        obtain ⟨hM_psd, hM_pd, _, _⟩ := hH_pert M hM_symm hM_lt
        have hcM_pd : (c • 1 + M).PosDef := (PosDef.one.smul hc0).add hM_pd
        have hloew := l2_opNorm_ocaIterMatrix_smul_one_anti_loewner hc0 hcM hH0_half_pd hM_psd
        have hnorm_half : ‖ocaIterMatrix (lamMax • 1) ((1 / 2 : ℝ) • H0)‖ ≤ q0 := by
          have hle_min : ∀ i : Fin n, μ_min ≤ hH0h.eigenvalues i := fun i ↦ by
            rw [show μ_min = Finset.univ.inf' Finset.univ_nonempty hH0h.eigenvalues from
              hi_min.symm]
            exact Finset.inf'_le _ (Finset.mem_univ i)
          simpa [q0, div_eq_mul_inv, mul_comm, one_div] using
            l2_opNorm_ocaIterMatrix_smul_one_smul_le_of_le_eigenvalues hn hH hlamMax
              (by norm_num : (0 : ℝ) < 1 / 2) hμ_min_pos hle_min
        simpa [Matrix.one_mul, Matrix.mul_one] using ⟨hM_pd, hcM_pd, hloew.trans hnorm_half⟩)
    refine ⟨δ, hδ, δ₁, hδ₁, fun lam hlam x₀ hx₀ ↦ ?_⟩
    simpa only [← ocaAdaptiveTrajectory_def lam f x₀] using
      hcore (fun k ↦ lam k • 1) (fun k ↦ ⟨lam k, (hlam k).1, (hlam k).2, rfl⟩) x₀ hx₀

/-- Trial objective value `f (ocaOuterStep (c • 1) f k x)` in Algorithm 3 (lines 360–367). -/
noncomputable def ocaTrialCost {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) : ℝ :=
  f (ocaOuterStep (c • 1) f k x)

/-- Definitional formula for `Papers.arxiv_2411_06343.ocaTrialCost`. -/
theorem ocaTrialCost_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ocaTrialCost f k x c = f (ocaOuterStep (c • 1) f k x) :=
  rfl

private lemma bisection_clog_step {a b : ℝ} (h : (1 / 10 : ℝ) < b - a) {m : ℕ}
    (hm : Nat.clog 2 (Nat.ceil (10 * max 0 (b - a))) ≤ m + 1) :
    Nat.clog 2 (Nat.ceil (10 * max 0 ((b - a) / 2))) ≤ m := by
  have hdiff_pos : 0 < b - a := lt_trans (by norm_num) h
  have hgt1 : (1 : ℝ) < 10 * (b - a) := by linarith
  have hceil_ge2 : 2 ≤ Nat.ceil (10 * (b - a)) := by
    have := Nat.lt_ceil.mpr (show ((1 : ℕ) : ℝ) < 10 * (b - a) by simpa using hgt1)
    omega
  have hmax_full : max 0 (b - a) = b - a := max_eq_right hdiff_pos.le
  have hmax_half : max 0 ((b - a) / 2) = (b - a) / 2 := max_eq_right (by linarith)
  rw [hmax_half]
  rw [hmax_full, Nat.clog_of_two_le (by decide : 1 < 2) hceil_ge2] at hm
  have hle_m : Nat.clog 2 ((Nat.ceil (10 * (b - a)) + 1) / 2) ≤ m := by
    have hadd_eq : Nat.ceil (10 * (b - a)) + 2 - 1 = Nat.ceil (10 * (b - a)) + 1 := by omega
    rw [hadd_eq] at hm
    omega
  refine le_trans (Nat.clog_mono_right 2 ?_) hle_m
  rw [Nat.ceil_le]
  have hle_c : 10 * ((b - a) / 2) ≤ ((Nat.ceil (10 * (b - a)) : ℝ) / 2) := by
    have := Nat.le_ceil (10 * (b - a)); linarith
  have hdiv_cast : ((Nat.ceil (10 * (b - a)) : ℝ) / 2) ≤
      ((Nat.ceil (10 * (b - a)) + 1) / 2 : ℕ) := by
    have hm2 := Nat.div_add_mod (Nat.ceil (10 * (b - a)) + 1) 2
    have hmod : (Nat.ceil (10 * (b - a)) + 1) % 2 ≤ 1 := by omega
    have hreal : ((Nat.ceil (10 * (b - a)) + 1 : ℕ) : ℝ) =
        2 * (((Nat.ceil (10 * (b - a)) + 1) / 2 : ℕ) : ℝ) +
          (((Nat.ceil (10 * (b - a)) + 1) % 2 : ℕ) : ℝ) := by
      exact_mod_cast hm2.symm
    have hmod_r : (((Nat.ceil (10 * (b - a)) + 1) % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast hmod
    push_cast at hreal
    linarith
  exact hle_c.trans hdiv_cast

/-- Well-founded bisection loop for Algorithm 3 (lines 363–378) starting from interval `(a, b)`
with incumbent trial cost `cost₁` and current candidate `cCur`: while `b - a > 1 / 10`, tests the
midpoint `c = (b + a) / 2` and sets `b := c` if `cost₁ > cost₂`, `a := c` if `cost₁ < cost₂`,
or exits immediately returning `c` if `cost₁ = cost₂`. Termination is guaranteed by
`Nat.clog 2 ...` since `b - a` halves on each recursive step. -/
noncomputable def ocaBisectionLoop {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (a b cost₁ cCur : ℝ) : ℝ :=
  if h : (1 / 10 : ℝ) < b - a then
    let c := (b + a) / 2
    let cost₂ := ocaTrialCost f k x c
    if cost₁ > cost₂ then
      ocaBisectionLoop f k x a c cost₂ c
    else if cost₁ < cost₂ then
      ocaBisectionLoop f k x c b cost₂ c
    else
      c
  else
    cCur
termination_by Nat.clog 2 (Nat.ceil (10 * max 0 (b - a)))
decreasing_by
  · have hgt1 : (1 : ℝ) < 10 * max 0 (b - a) := by
      rw [max_eq_right (lt_trans (by norm_num) h).le]; linarith
    have hceil_ge2 : 2 ≤ Nat.ceil (10 * max 0 (b - a)) := by
      have := Nat.lt_ceil.mpr (show ((1 : ℕ) : ℝ) < 10 * max 0 (b - a) by simpa using hgt1)
      omega
    have hpos := Nat.clog_pos (by decide : 1 < 2) hceil_ge2
    have hle : Nat.clog 2 (Nat.ceil (10 * max 0 (b - a))) ≤
        (Nat.clog 2 (Nat.ceil (10 * max 0 (b - a))) - 1) + 1 := by omega
    rw [show c - a = (b - a) / 2 by dsimp [c]; ring]
    exact (bisection_clog_step h hle).trans_lt (by omega)
  · have hgt1 : (1 : ℝ) < 10 * max 0 (b - a) := by
      rw [max_eq_right (lt_trans (by norm_num) h).le]; linarith
    have hceil_ge2 : 2 ≤ Nat.ceil (10 * max 0 (b - a)) := by
      have := Nat.lt_ceil.mpr (show ((1 : ℕ) : ℝ) < 10 * max 0 (b - a) by simpa using hgt1)
      omega
    have hpos := Nat.clog_pos (by decide : 1 < 2) hceil_ge2
    have hle : Nat.clog 2 (Nat.ceil (10 * max 0 (b - a))) ≤
        (Nat.clog 2 (Nat.ceil (10 * max 0 (b - a))) - 1) + 1 := by omega
    rw [show b - c = (b - a) / 2 by dsimp [c]; ring]
    exact (bisection_clog_step h hle).trans_lt (by omega)

private lemma ocaBisectionLoop_mem_Icc_and_Ioo {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ (m : ℕ) (a b cost₁ cCur : ℝ),
      Nat.clog 2 (Nat.ceil (10 * max 0 (b - a))) ≤ m →
      a < b → cCur ∈ Set.Icc a b →
      ocaBisectionLoop f k x a b cost₁ cCur ∈ Set.Icc a b ∧
        ((1 / 10 : ℝ) < b - a → ocaBisectionLoop f k x a b cost₁ cCur ∈ Set.Ioo a b) := by
  intro m
  induction m with
  | zero =>
    intro a b cost₁ cCur hm hab hcCur
    rw [ocaBisectionLoop]
    split_ifs with h
    · exfalso
      have hgt1 : (1 : ℝ) < 10 * max 0 (b - a) := by
        rw [max_eq_right (sub_pos.mpr hab).le]; linarith
      have hceil_ge2 : 2 ≤ Nat.ceil (10 * max 0 (b - a)) := by
        have := Nat.lt_ceil.mpr (show ((1 : ℕ) : ℝ) < 10 * max 0 (b - a) by simpa using hgt1)
        omega
      have hpos := Nat.clog_pos (by decide : 1 < 2) hceil_ge2
      omega
    · exact ⟨hcCur, fun h' ↦ absurd h' h⟩
  | succ m ih =>
    intro a b cost₁ cCur hm hab hcCur
    rw [ocaBisectionLoop]
    by_cases h : (1 / 10 : ℝ) < b - a
    · rw [dite_eq_left h]; dsimp only
      by_cases h1 : cost₁ > ocaTrialCost f k x ((b + a) / 2)
      · rw [ite_eq_left h1]
        have hsub : Nat.clog 2 (Nat.ceil (10 * max 0 ((b + a) / 2 - a))) ≤ m := by
          rw [show (b + a) / 2 - a = (b - a) / 2 by ring]; exact bisection_clog_step h hm
        have hrec := (ih a ((b + a) / 2) (ocaTrialCost f k x ((b + a) / 2)) ((b + a) / 2)
          hsub (by linarith) ⟨by linarith, le_rfl⟩).1
        refine ⟨⟨hrec.1, hrec.2.trans (by linarith)⟩, fun _ ↦ ?_⟩
        by_cases hmid : (1 / 10 : ℝ) < (b + a) / 2 - a
        · have hoo := (ih a ((b + a) / 2) (ocaTrialCost f k x ((b + a) / 2)) ((b + a) / 2)
            hsub (by linarith) ⟨by linarith, le_rfl⟩).2 hmid
          exact ⟨hoo.1, hoo.2.trans (by linarith)⟩
        · rw [ocaBisectionLoop, dite_eq_right hmid]
          exact ⟨by linarith, by linarith⟩
      · rw [ite_eq_right h1]
        by_cases h2 : cost₁ < ocaTrialCost f k x ((b + a) / 2)
        · rw [ite_eq_left h2]
          have hsub : Nat.clog 2 (Nat.ceil (10 * max 0 (b - (b + a) / 2))) ≤ m := by
            rw [show b - (b + a) / 2 = (b - a) / 2 by ring]; exact bisection_clog_step h hm
          have hrec := (ih ((b + a) / 2) b (ocaTrialCost f k x ((b + a) / 2)) ((b + a) / 2)
            hsub (by linarith) ⟨le_rfl, by linarith⟩).1
          refine ⟨⟨(by linarith : a ≤ (b + a) / 2).trans hrec.1, hrec.2⟩, fun _ ↦ ?_⟩
          by_cases hmid : (1 / 10 : ℝ) < b - (b + a) / 2
          · have hoo := (ih ((b + a) / 2) b (ocaTrialCost f k x ((b + a) / 2)) ((b + a) / 2)
              hsub (by linarith) ⟨le_rfl, by linarith⟩).2 hmid
            exact ⟨(by linarith : a < (b + a) / 2).trans hoo.1, hoo.2⟩
          · rw [ocaBisectionLoop, dite_eq_right hmid]
            exact ⟨by linarith, by linarith⟩
        · rw [ite_eq_right h2]
          exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · rw [dite_eq_right h]; exact ⟨hcCur, fun h' ↦ absurd h' h⟩

/-- Adaptive weight produced by Algorithm 3's bisection procedure from `lamPrev`: initializes
`a = 0`, `b = lamPrev`, `cost₁ = ocaTrialCost f k x lamPrev`, and runs `ocaBisectionLoop`
starting with candidate `lamPrev` (returning `lamPrev` immediately when `lamPrev ≤ 1 / 10`). -/
noncomputable def ocaBisectionWeight {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (lamPrev : ℝ) : ℝ :=
  ocaBisectionLoop f k x 0 lamPrev (ocaTrialCost f k x lamPrev) lamPrev

/-- Definitional formula for `Papers.arxiv_2411_06343.ocaBisectionWeight`. -/
theorem ocaBisectionWeight_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (lamPrev : ℝ) :
    ocaBisectionWeight f k x lamPrev =
      ocaBisectionLoop f k x 0 lamPrev (ocaTrialCost f k x lamPrev) lamPrev :=
  rfl

/-- When `1 / 10 < lamPrev`, `ocaBisectionWeight f k x lamPrev` lies strictly inside
`Set.Ioo 0 lamPrev`. -/
theorem ocaBisectionWeight_mem_Ioo {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {lamPrev : ℝ} (h : (1 / 10 : ℝ) < lamPrev) :
    ocaBisectionWeight f k x lamPrev ∈ Set.Ioo 0 lamPrev := by
  rw [ocaBisectionWeight_def]
  exact (ocaBisectionLoop_mem_Icc_and_Ioo f k x
    (Nat.clog 2 (Nat.ceil (10 * max 0 (lamPrev - 0)))) 0 lamPrev
    (ocaTrialCost f k x lamPrev) lamPrev le_rfl (by linarith) ⟨by linarith, le_rfl⟩).2
    (by simpa using h)

/-- Whenever `0 < lamPrev`, `0 < ocaBisectionWeight f k x lamPrev` and
`ocaBisectionWeight f k x lamPrev ≤ lamPrev`. -/
theorem ocaBisectionWeight_pos_and_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {lamPrev : ℝ} (h : 0 < lamPrev) :
    0 < ocaBisectionWeight f k x lamPrev ∧ ocaBisectionWeight f k x lamPrev ≤ lamPrev := by
  by_cases hgt : (1 / 10 : ℝ) < lamPrev
  · have hmem := ocaBisectionWeight_mem_Ioo f k x hgt; exact ⟨hmem.1, hmem.2.le⟩
  · rw [ocaBisectionWeight_def, ocaBisectionLoop, dite_eq_right (by simpa using hgt)]
    exact ⟨h, le_rfl⟩

/-- State of Algorithm 3 at iteration `k`, recording the current iterate `x` and control weight
`lam`. -/
@[ext]
structure OCA3State (n : ℕ) where
  /-- Current parameter iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current scalar control weight `λ_k`. -/
  lam : ℝ

/-- One iteration of Algorithm 3 (`arXiv:2411.06343v2`, lines 341–383) advancing from state
`(x_k, λ_k)` to `(x_{k+1}, λ_{k+1})`: computes `x_{k+1} = ocaOuterStep (s.lam • 1) f k s.x`, and
sets `λ_1 = lam₁` when `k = 0` or `λ_{k+1} = ocaBisectionWeight f (k + 1) x_{k+1} s.lam` when
`k ≥ 1`. -/
noncomputable def ocaAlg3Step {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (lam₁ : ℝ)
    (k : ℕ) (s : OCA3State n) : OCA3State n :=
  let xNext := ocaOuterStep (s.lam • 1) f k s.x
  let lamNext := if k = 0 then lam₁ else ocaBisectionWeight f (k + 1) xNext s.lam
  ⟨xNext, lamNext⟩

/-- Definitional formula for `Papers.arxiv_2411_06343.ocaAlg3Step`. -/
theorem ocaAlg3Step_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (lam₁ : ℝ)
    (k : ℕ) (s : OCA3State n) :
    ocaAlg3Step f lam₁ k s =
      ⟨ocaOuterStep (s.lam • 1) f k s.x,
        if k = 0 then lam₁ else ocaBisectionWeight f (k + 1)
          (ocaOuterStep (s.lam • 1) f k s.x) s.lam⟩ :=
  rfl

/-- Adaptive Algorithm 3 trajectory starting from `(x₀, lam₀)` with `k = 1` initial weight `lam₁`:
`0 => ⟨x₀, lam₀⟩`, and `k + 1 => ocaAlg3Step f lam₁ k (ocaAlg3Trajectory f x₀ lam₀ lam₁ k)`. -/
noncomputable def ocaAlg3Trajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ lam₁ : ℝ) : ℕ → OCA3State n
  | 0 => ⟨x₀, lam₀⟩
  | k + 1 => ocaAlg3Step f lam₁ k (ocaAlg3Trajectory f x₀ lam₀ lam₁ k)

/-- Structural `Nat.rec` characterization of `Papers.arxiv_2411_06343.ocaAlg3Trajectory`. -/
theorem ocaAlg3Trajectory_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ lam₁ : ℝ) :
    ocaAlg3Trajectory f x₀ lam₀ lam₁ =
      Nat.rec ⟨x₀, lam₀⟩ (fun k s ↦ ocaAlg3Step f lam₁ k s) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [ocaAlg3Trajectory, ih]

/-- Initial state `ocaAlg3Trajectory f x₀ lam₀ lam₁ 0 = ⟨x₀, lam₀⟩`. -/
@[simp, grind =]
theorem ocaAlg3Trajectory_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ lam₁ : ℝ) :
    ocaAlg3Trajectory f x₀ lam₀ lam₁ 0 = ⟨x₀, lam₀⟩ :=
  rfl

/-- Successor step of `Papers.arxiv_2411_06343.ocaAlg3Trajectory`. -/
@[simp, grind =]
theorem ocaAlg3Trajectory_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ lam₁ : ℝ) (k : ℕ) :
    ocaAlg3Trajectory f x₀ lam₀ lam₁ (k + 1) =
      ocaAlg3Step f lam₁ k (ocaAlg3Trajectory f x₀ lam₀ lam₁ k) :=
  rfl

/-- Step-1 evaluation `ocaAlg3Trajectory f x₀ lam₀ lam₁ 1 = ⟨ocaOuterStep (lam₀ • 1) f 0 x₀, lam₁⟩`.
-/
theorem ocaAlg3Trajectory_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ lam₁ : ℝ) :
    ocaAlg3Trajectory f x₀ lam₀ lam₁ 1 = ⟨ocaOuterStep (lam₀ • 1) f 0 x₀, lam₁⟩ := by
  simp [ocaAlg3Step_def]

/-- The `x`-coordinate trajectory of `ocaAlg3Trajectory` coincides with
`ocaAdaptiveTrajectory (fun j ↦ (ocaAlg3Trajectory f x₀ lam₀ lam₁ j).lam) f x₀`. -/
theorem ocaAlg3Trajectory_x_eq_ocaAdaptiveTrajectory {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ lam₁ : ℝ)
    (k : ℕ) :
    (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).x =
      ocaAdaptiveTrajectory (fun j ↦ (ocaAlg3Trajectory f x₀ lam₀ lam₁ j).lam) f x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ocaAlg3Trajectory_succ, ocaAlg3Step_def, ocaAdaptiveTrajectory_succ, ih]

/-- Positivity of the adaptive weights along `ocaAlg3Trajectory`: whenever `0 < lam₀` and
`0 < lam₁`, `(ocaAlg3Trajectory f x₀ lam₀ lam₁ k).lam > 0` for every `k : ℕ`. -/
theorem ocaAlg3Trajectory_lam_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam₀ lam₁ : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁)
    (k : ℕ) :
    0 < (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).lam := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    rcases k with rfl | k
    · simpa [ocaAlg3Step_def] using h₁
    · rw [ocaAlg3Trajectory_succ, ocaAlg3Step_def]; dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      exact (ocaBisectionWeight_pos_and_le f (k + 2) _ ih).1

/-- For `0 < lam₁`, the adaptive weights in `ocaAlg3Trajectory` are non-increasing from `k = 1`
onward: `(ocaAlg3Trajectory f x₀ lam₀ lam₁ (k + 1)).lam ≤ (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).lam`
for every `k ≥ 1`. -/
theorem ocaAlg3Trajectory_lam_antitone_from_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) {lam₁ : ℝ} (h₁ : 0 < lam₁)
    {k : ℕ} (hk : 1 ≤ k) :
    (ocaAlg3Trajectory f x₀ lam₀ lam₁ (k + 1)).lam ≤
      (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).lam := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpos : ∀ j : ℕ, 0 < (ocaAlg3Trajectory f x₀ lam₀ lam₁ (j + 1)).lam := fun j ↦ by
    induction j with
    | zero => simpa [ocaAlg3Step_def] using h₁
    | succ j ih =>
      rw [ocaAlg3Trajectory_succ, ocaAlg3Step_def]; dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero j)]
      exact (ocaBisectionWeight_pos_and_le f (j + 2) _ ih).1
  rw [show m + 1 + 1 = (m + 1) + 1 by rfl, ocaAlg3Trajectory_succ, ocaAlg3Step_def]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero m)]
  exact (ocaBisectionWeight_pos_and_le f (m + 2) _ (hpos m)).2

/-- Whenever `0 < lam₁` and `lam₁ ≤ lam₀`, the full adaptive weight sequence
`fun k ↦ (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).lam` is antitone (`k₁ ≤ k₂ → lam k₂ ≤ lam k₁`). -/
theorem ocaAlg3Trajectory_lam_antitone {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam₀ lam₁ : ℝ} (h₁ : 0 < lam₁) (hle : lam₁ ≤ lam₀) :
    Antitone (fun k ↦ (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).lam) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases k with rfl | k
  · simpa [ocaAlg3Step_def] using hle
  · exact ocaAlg3Trajectory_lam_antitone_from_one f x₀ lam₀ h₁ (Nat.succ_pos k)

/-- **Local Q-superlinear convergence preservation for Algorithm 3**: around any `C^2` critical
point `xStar` (`gradient f xStar = 0`) with `(hessianMatrix f xStar).PosDef` and any positive
initial weights `0 < lam₀`, `0 < lam₁`, there exist radii `0 < δ ≤ δ₁` such that for every
`x₀ ∈ Metric.ball xStar δ`, the Algorithm 3 iterates `(ocaAlg3Trajectory f x₀ lam₀ lam₁ k).x`
remain in `Metric.ball xStar δ₁` and converge Q-superlinearly to `xStar`. -/
theorem exists_ball_convergesQSuperlinearlyTo_ocaAlg3Trajectory {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} {lam₀ lam₁ : ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hgrad : gradient f xStar = 0)
    (hH : (hessianMatrix f xStar).PosDef) (h₀ : 0 < lam₀) (h₁ : 0 < lam₁) :
    ∃ δ > 0, ∃ δ₁ ≥ δ, ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ k, (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).x ∈ Metric.ball xStar δ₁) ∧
      Optimization.ConvergesQSuperlinearlyTo
        (fun k ↦ (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).x) xStar := by
  let lamMax : ℝ := max lam₀ lam₁
  have hlamMax : 0 < lamMax := lt_of_lt_of_le h₀ (le_max_left _ _)
  obtain ⟨δ, hδ, δ₁, hδ₁, hconv⟩ :=
    exists_ball_convergesQSuperlinearlyTo_ocaAdaptiveTrajectory hf hgrad hH hlamMax
  refine ⟨δ, hδ, δ₁, hδ₁, fun x₀ hx₀ ↦ ?_⟩
  let lamSeq : ℕ → ℝ := fun k ↦ (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).lam
  have hlam_bound : ∀ k : ℕ, 0 < lamSeq k ∧ lamSeq k ≤ lamMax := fun k ↦ by
    refine ⟨ocaAlg3Trajectory_lam_pos f x₀ h₀ h₁ k, ?_⟩
    rcases k with rfl | k
    · exact le_max_left _ _
    · have hanti : Antitone (fun m : ℕ ↦ lamSeq (m + 1)) := antitone_nat_of_succ_le fun j ↦
        ocaAlg3Trajectory_lam_antitone_from_one f x₀ lam₀ h₁ (Nat.succ_pos j)
      have hle1 : lamSeq (k + 1) ≤ lamSeq 1 := hanti (Nat.zero_le k)
      have h1_eq : lamSeq 1 = lam₁ := by
        simp only [lamSeq, ocaAlg3Trajectory_one]
      exact hle1.trans (h1_eq ▸ le_max_right _ _)
  have hx_eq : (fun k ↦ (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).x) =
      ocaAdaptiveTrajectory lamSeq f x₀ :=
    funext (ocaAlg3Trajectory_x_eq_ocaAdaptiveTrajectory f x₀ lam₀ lam₁)
  have hres := hconv lamSeq hlam_bound x₀ hx₀
  refine ⟨fun k ↦ ?_, ?_⟩
  · change (fun m ↦ (ocaAlg3Trajectory f x₀ lam₀ lam₁ m).x) k ∈ Metric.ball xStar δ₁
    rw [hx_eq]; exact hres.1 k
  · rw [hx_eq]; exact hres.2

/-! ### Line 392 varying-Hessian spectral-radius discrepancy counterexample -/

private lemma gradient_quartic_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + (y 0) ^ 4) x =
      WithLp.toLp 2 ![x 0 + 4 * (x 0) ^ 3] := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + (y 0) ^ 4
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + t ^ 4)
      ((1 / 2 : ℝ) * ((2 : ℕ) * (x 0) ^ (2 - 1)) + (4 : ℕ) * (x 0) ^ (4 - 1)) (x 0) :=
    HasDerivAt.fun_add (HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_pow 2 (x 0)))
      (hasDerivAt_pow 4 (x 0))
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + t ^ 4) (x 0 + 4 * (x 0) ^ 3) (x 0) := by
    have h2 : (1 / 2 : ℝ) * ((2 : ℕ) * (x 0) ^ (2 - 1)) + (4 : ℕ) * (x 0) ^ (4 - 1) =
        x 0 + 4 * (x 0) ^ 3 := by norm_num; ring
    exact h2 ▸ h1
  have hfd : HasFDerivAt f ((x 0 + 4 * (x 0) ^ 3) • L) x := by
    have hcomp := hd.hasFDerivAt.comp x L.hasFDerivAt
    rw [show (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + t ^ 4) ∘ (L : EuclideanSpace ℝ (Fin 1) → ℝ) = f by
      ext y; rfl] at hcomp
    refine hcomp.congr_fderiv ?_; ext v; simp [L, smul_eq_mul, mul_comm]
  have hgrad_at : HasGradientAt f (WithLp.toLp 2 ![x 0 + 4 * (x 0) ^ 3]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_; ext v
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      smul_apply, L, PiLp.proj_apply, smul_eq_mul]
    ring
  exact hgrad_at.gradient

private lemma hessianMatrix_quartic_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + (y 0) ^ 4) x =
      Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ) + 12 * (x 0) ^ 2) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  apply hessianMatrix_eq_of_hasFDerivAt_gradient
  rw [show gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + (y 0) ^ 4) =
    fun y ↦ WithLp.toLp 2 ![y 0 + 4 * (y 0) ^ 3] from funext gradient_quartic_fin_one]
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t + 4 * t ^ 3]
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ WithLp.toLp 2 ![t]
      map_add' := fun a b ↦ by ext i; fin_cases i; simp
      map_smul' := fun r a ↦ by ext i; fin_cases i; simp
      cont := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i; exact continuous_id) }
  have hd : HasDerivAt φ (WithLp.toLp 2 ![1 + 12 * (x 0) ^ 2]) (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 4 * t ^ 3)
        (1 + 4 * ((3 : ℕ) * (x 0) ^ (3 - 1))) (x 0) :=
      HasDerivAt.fun_add (hasDerivAt_id (x 0))
        (HasDerivAt.const_mul (4 : ℝ) (hasDerivAt_pow 3 (x 0)))
    have hpoly : HasDerivAt (fun t : ℝ ↦ t + 4 * t ^ 3) (1 + 12 * (x 0) ^ 2) (x 0) := by
      have h2 : (1 : ℝ) + 4 * ((3 : ℕ) * (x 0) ^ (3 - 1)) = 1 + 12 * (x 0) ^ 2 := by
        norm_num; ring
      exact h2 ▸ h1
    refine (e.hasFDerivAt.comp_hasDerivAt (x 0) hpoly).congr_deriv ?_; ext i; fin_cases i; simp [e]
  have hcomp := hd.hasFDerivAt.comp x L.hasFDerivAt
  rw [show φ ∘ (L : EuclideanSpace ℝ (Fin 1) → ℝ) =
    fun y : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![y 0 + 4 * (y 0) ^ 3] by
      ext y i; fin_cases i; simp [φ, L]] at hcomp
  refine hcomp.congr_fderiv ?_; ext v i; fin_cases i
  simp [L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]


/-- **Line 392 varying-Hessian discrepancy counterexample (`arXiv:2411.06343v2`)**:
on `EuclideanSpace ℝ (Fin 1)` with smooth strongly convex quartic
`f(x) = (1 / 2) * (x 0) ^ 2 + (x 0) ^ 4`, initial point `x₀ = ![1]`, and weights
`lam₀ = lam₁ = 1 / 5`:
1. `f` is `C^∞` and `(hessianMatrix f x).PosDef` everywhere;
2. The adaptive weight sequence `lam k = (ocaAlg3Trajectory f x₀ lam₀ lam₁ k).lam` is strictly
   positive and antitone (`1 / 5, 1 / 5, 1 / 10, …`), and `(lam k • 1 + hessianMatrix f x_k).PosDef`
   at every `k`;
3. Yet the actual varying-Hessian spectral radius `ρ((R_k + H(x_k))⁻¹ R_k)` **strictly increases**
   both from `k = 0` to `k = 1` and from `k = 1` to `k = 2`. -/
theorem alg3_spectralRadius_not_antitone_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) ^ 4
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let lam₀ : ℝ := 1 / 5
    let lam₁ : ℝ := 1 / 5
    let traj := ocaAlg3Trajectory f x₀ lam₀ lam₁
    ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x, (hessianMatrix f x).PosDef) ∧
      Antitone (fun k ↦ (traj k).lam) ∧
      (∀ k, ((traj k).lam • 1 + hessianMatrix f (traj k).x).PosDef) ∧
      spectralRadius ℂ ((ocaIterMatrix ((traj 0).lam • 1)
          (hessianMatrix f (traj 0).x)).map Complex.ofReal) <
        spectralRadius ℂ ((ocaIterMatrix ((traj 1).lam • 1)
          (hessianMatrix f (traj 1).x)).map Complex.ofReal) ∧
      spectralRadius ℂ ((ocaIterMatrix ((traj 1).lam • 1)
          (hessianMatrix f (traj 1).x)).map Complex.ofReal) <
        spectralRadius ℂ ((ocaIterMatrix ((traj 2).lam • 1)
          (hessianMatrix f (traj 2).x)).map Complex.ofReal) := by
  intro f x₀ lam₀ lam₁ traj
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_const.mul (L.contDiff.pow 2)).add (L.contDiff.pow 4)
  have hH_pd : ∀ x, (hessianMatrix f x).PosDef := fun x ↦ by
    rw [hessianMatrix_quartic_fin_one,
      show Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ) + 12 * (x 0) ^ 2) =
        diagonal (fun _ : Fin 1 ↦ (1 : ℝ) + 12 * (x 0) ^ 2) by
        ext i j; fin_cases i; fin_cases j; simp]
    exact PosDef.diagonal fun _ ↦ by positivity
  have hlam_anti : Antitone (fun k ↦ (traj k).lam) :=
    ocaAlg3Trajectory_lam_antitone f x₀ (by norm_num) le_rfl
  have hRH_pd : ∀ k, ((traj k).lam • 1 + hessianMatrix f (traj k).x).PosDef := fun k ↦
    (PosDef.one.smul (ocaAlg3Trajectory_lam_pos f x₀ (by norm_num) (by norm_num) k)).add
      (hH_pd (traj k).x)
  have hstep_val : ∀ (c : ℝ) (hc : 0 < c) (k : ℕ) (u : ℝ),
      (ocaOuterStep (c • 1) f k (WithLp.toLp 2 ![u])) 0 =
        u - (1 - (c / (c + (1 + 12 * u ^ 2))) ^ (k + 1)) *
          ((u + 4 * u ^ 3) / (1 + 12 * u ^ 2)) := by
    intro c hc k u
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![u]
    have hx0 : x 0 = u := rfl
    have hH_x : hessianMatrix f x = diagonal (fun _ : Fin 1 ↦ 1 + 12 * u ^ 2) := by
      rw [hessianMatrix_quartic_fin_one, hx0]; ext i j; fin_cases i; fin_cases j; simp
    have hH_x_pd : (hessianMatrix f x).PosDef := hH_pd x
    have hcH_pd : (c • 1 + hessianMatrix f x).PosDef := (PosDef.one.smul hc).add hH_x_pd
    have hHinv : (hessianMatrix f x)⁻¹ = diagonal (fun _ : Fin 1 ↦ (1 + 12 * u ^ 2)⁻¹) := by
      rw [hH_x]; apply Matrix.inv_eq_right_inv; rw [diagonal_mul_diagonal]
      ext i j; fin_cases i; fin_cases j; simp [mul_inv_cancel₀ (by positivity : 1 + 12 * u ^ 2 ≠ 0)]
    have hcH_inv : (c • 1 + hessianMatrix f x)⁻¹ =
        diagonal (fun _ : Fin 1 ↦ (c + (1 + 12 * u ^ 2))⁻¹) := by
      rw [hH_x]; apply Matrix.inv_eq_right_inv
      rw [show c • (1 : Matrix (Fin 1) (Fin 1) ℝ) + diagonal (fun _ : Fin 1 ↦ 1 + 12 * u ^ 2) =
        diagonal (fun _ : Fin 1 ↦ c + (1 + 12 * u ^ 2)) by ext i j; fin_cases i; fin_cases j; simp,
        diagonal_mul_diagonal]
      ext i j; fin_cases i; fin_cases j
      simp [mul_inv_cancel₀ (by positivity : c + (1 + 12 * u ^ 2) ≠ 0)]
    have hT : ocaIterMatrix (c • 1) (hessianMatrix f x) =
        diagonal (fun _ : Fin 1 ↦ c / (c + (1 + 12 * u ^ 2))) := by
      rw [ocaIterMatrix_def, hcH_inv, mul_smul_one]
      ext i j; fin_cases i; fin_cases j; simp [div_eq_mul_inv, mul_comm]
    rw [ocaOuterStep_eq_sub, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp,
      ocaDir_eq_one_sub_pow_mul_inv hcH_pd.isUnit hH_x_pd.isUnit, hT, diagonal_pow,
      gradient_quartic_fin_one, hx0, hHinv]
    simp only [mulVec_diagonal, sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.cons_val_zero,
      Pi.pow_apply, div_eq_mul_inv]
    ring
  have hrho_val : ∀ (c : ℝ) (hc : 0 < c) (u : ℝ),
      spectralRadius ℂ ((ocaIterMatrix (c • 1)
        (hessianMatrix f (WithLp.toLp 2 ![u]))).map Complex.ofReal) =
        ENNReal.ofReal (c / (c + (1 + 12 * u ^ 2))) := by
    intro c hc u
    have hH_x : hessianMatrix f (WithLp.toLp 2 ![u]) =
        diagonal (fun _ : Fin 1 ↦ 1 + 12 * u ^ 2) := by
      rw [hessianMatrix_quartic_fin_one]; ext i j; fin_cases i; fin_cases j; rfl
    have hcH_inv : (c • 1 + hessianMatrix f (WithLp.toLp 2 ![u]))⁻¹ =
        diagonal (fun _ : Fin 1 ↦ (c + (1 + 12 * u ^ 2))⁻¹) := by
      rw [hH_x]; apply Matrix.inv_eq_right_inv
      rw [show c • (1 : Matrix (Fin 1) (Fin 1) ℝ) + diagonal (fun _ : Fin 1 ↦ 1 + 12 * u ^ 2) =
        diagonal (fun _ : Fin 1 ↦ c + (1 + 12 * u ^ 2)) by ext i j; fin_cases i; fin_cases j; simp,
        diagonal_mul_diagonal]
      ext i j; fin_cases i; fin_cases j
      simp [mul_inv_cancel₀ (by positivity : c + (1 + 12 * u ^ 2) ≠ 0)]
    have hT : ocaIterMatrix (c • 1) (hessianMatrix f (WithLp.toLp 2 ![u])) =
        diagonal (fun _ : Fin 1 ↦ c / (c + (1 + 12 * u ^ 2))) := by
      rw [ocaIterMatrix_def, hcH_inv, mul_smul_one]
      ext i j; fin_cases i; fin_cases j; simp [div_eq_mul_inv, mul_comm]
    have hsymm_H : (hessianMatrix f (WithLp.toLp 2 ![u])).IsSymm := by
      rw [hessianMatrix_quartic_fin_one]; ext i j; rfl
    rw [spectralRadius_ocaIterMatrix_smul_one_eq_ofReal_norm hsymm_H c, hT,
      l2_opNorm_diagonal, pi_norm_const,
      Real.norm_of_nonneg (div_nonneg hc.le (by positivity))]
  have hx0_eq : (traj 0).x = WithLp.toLp 2 ![1] := rfl
  have hlam0_eq : (traj 0).lam = 1 / 5 := rfl
  have hx1_val : (traj 1).x 0 = 41 / 66 := by
    change (ocaOuterStep ((1 / 5 : ℝ) • 1) f 0 (WithLp.toLp 2 ![1])) 0 = 41 / 66
    rw [hstep_val (1 / 5) (by norm_num) 0 1]; norm_num
  have hx1_eq : (traj 1).x = WithLp.toLp 2 ![41 / 66] := by ext i; fin_cases i; exact hx1_val
  have hlam1_eq : (traj 1).lam = 1 / 5 := by simp [traj, ocaAlg3Step_def, lam₁]
  have hx2_val : (traj 2).x 0 = 7560300247 / 22175978022 := by
    rw [show traj 2 = ocaAlg3Step f lam₁ 1 (traj 1) from rfl, ocaAlg3Step_def, hx1_eq, hlam1_eq]
    dsimp only; rw [hstep_val (1 / 5) (by norm_num) 1 (41 / 66)]; norm_num
  have hx2_eq : (traj 2).x = WithLp.toLp 2 ![7560300247 / 22175978022] := by
    ext i; fin_cases i; exact hx2_val
  have hlam2_eq : (traj 2).lam = 1 / 10 := by
    rw [show traj 2 = ocaAlg3Step f lam₁ 1 (traj 1) from rfl, ocaAlg3Step_def, hlam1_eq]; dsimp only
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ocaBisectionWeight_def,
      show ocaOuterStep ((1 / 5 : ℝ) • 1) f 1 (traj 1).x =
        WithLp.toLp 2 ![7560300247 / 22175978022] from hx2_eq,
      ocaBisectionLoop,
      dite_eq_left (by norm_num : (1 / 10 : ℝ) < 1 / 5 - 0),
      show (1 / 5 + 0 : ℝ) / 2 = 1 / 10 by norm_num]
    have hcost_lt : ocaTrialCost f 2 (WithLp.toLp 2 ![7560300247 / 22175978022]) (1 / 10) <
        ocaTrialCost f 2 (WithLp.toLp 2 ![7560300247 / 22175978022]) (1 / 5) := by
      have hcost : ∀ c : ℝ, ocaTrialCost f 2 (WithLp.toLp 2 ![7560300247 / 22175978022]) c =
          f (WithLp.toLp 2 ![((ocaOuterStep (c • 1) f 2
            (WithLp.toLp 2 ![7560300247 / 22175978022])) 0)]) := fun c ↦ by
        rw [ocaTrialCost_def]; congr 1; ext i; fin_cases i; rfl
      rw [hcost (1 / 5), hcost (1 / 10)]
      dsimp only [f]
      rw [hstep_val (1 / 5) (by norm_num) 2 (7560300247 / 22175978022),
        hstep_val (1 / 10) (by norm_num) 2 (7560300247 / 22175978022)]
      simp only [Matrix.cons_val_zero]
      set u2 : ℝ := 7560300247 / 22175978022
      let stepU : ℝ → ℝ := fun c ↦
        u2 - (1 - (c / (c + (1 + 12 * u2 ^ 2))) ^ 3) * ((u2 + 4 * u2 ^ 3) / (1 + 12 * u2 ^ 2))
      have hmono_g : stepU (1 / 10) < stepU (1 / 5) := by
        dsimp only [stepU]
        have hr_lt : (1 / 10 : ℝ) / (1 / 10 + (1 + 12 * u2 ^ 2)) <
            (1 / 5 : ℝ) / (1 / 5 + (1 + 12 * u2 ^ 2)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hpow_lt := pow_lt_pow_left₀ hr_lt (by positivity) (by decide : 3 ≠ 0)
        have hN_pos : (0 : ℝ) < (u2 + 4 * u2 ^ 3) / (1 + 12 * u2 ^ 2) := by positivity
        nlinarith
      have hstep10_pos : 0 < stepU (1 / 10) := by
        dsimp only [stepU]
        have h1 : (u2 + 4 * u2 ^ 3) / (1 + 12 * u2 ^ 2) < u2 := by
          rw [div_lt_iff₀ (by positivity)]; dsimp only [u2]; norm_num
        have h_den : 0 < 1 / 10 + (1 + 12 * u2 ^ 2) := by positivity
        have h_div : (1 / 10 : ℝ) / (1 / 10 + (1 + 12 * u2 ^ 2)) ≤ 1 :=
          (div_le_one h_den).mpr (by linarith [sq_nonneg u2])
        have h3 : ((1 / 10 : ℝ) / (1 / 10 + (1 + 12 * u2 ^ 2))) ^ 3 ≤ 1 :=
          pow_le_one₀ (by positivity) h_div
        have h4 : (1 - ((1 / 10 : ℝ) / (1 / 10 + (1 + 12 * u2 ^ 2))) ^ 3) *
            ((u2 + 4 * u2 ^ 3) / (1 + 12 * u2 ^ 2)) ≤ 1 * ((u2 + 4 * u2 ^ 3) / (1 + 12 * u2 ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (show 0 ≤ (1 / 10 : ℝ) /
            (1 / 10 + (1 + 12 * u2 ^ 2)) by positivity) 3]) (by positivity)
        linarith
      have hsq : (stepU (1 / 10)) ^ 2 < (stepU (1 / 5)) ^ 2 :=
        pow_lt_pow_left₀ hmono_g hstep10_pos.le (by decide)
      have h4 : (stepU (1 / 10)) ^ 4 < (stepU (1 / 5)) ^ 4 :=
        pow_lt_pow_left₀ hmono_g hstep10_pos.le (by decide)
      change (1 / 2 : ℝ) * (stepU (1 / 10)) ^ 2 + (stepU (1 / 10)) ^ 4 <
        (1 / 2 : ℝ) * (stepU (1 / 5)) ^ 2 + (stepU (1 / 5)) ^ 4
      linarith
    rw [ite_eq_left hcost_lt, ocaBisectionLoop,
      dite_eq_right (by norm_num : ¬ (1 / 10 : ℝ) < 1 / 10 - 0)]
  refine ⟨hf_smooth, hH_pd, hlam_anti, hRH_pd, ?_, ?_⟩
  · rw [hx0_eq, hlam0_eq, hx1_eq, hlam1_eq,
      hrho_val (1 / 5) (by norm_num) 1, hrho_val (1 / 5) (by norm_num) (41 / 66)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · rw [hx1_eq, hlam1_eq, hx2_eq, hlam2_eq,
      hrho_val (1 / 5) (by norm_num) (41 / 66),
      hrho_val (1 / 10) (by norm_num) (7560300247 / 22175978022)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end AdaptiveAndAlgorithm3

end Papers.arxiv_2411_06343
