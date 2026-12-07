module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.IterationComplexity

/-!
# Function-Evaluation Complexity Bounds

Formalization of the cumulative function-evaluation counter and $\varepsilon$-stationarity /
$\varepsilon$-optimality evaluation-complexity bounds in the second part of Section 5.2
(`SubSec:IterCompArm`, lines 813–849) of O. P. Ferreira, M. V. Lemes, and L. F. Prudente,
*"On the inexact scaled gradient projection method"* (`arXiv:2106.04786v1`), proved under
standard Lean axioms:

- Cumulative objective function evaluation count
  $N_k = 1 + \sum_{\ell=0}^k (j(\ell) + 1)$ (`evalCount`, `evalCount_zero`, `evalCount_succ`) and
  per-iteration logarithmic upper bound
  $N_k \le 1 + (k + 1) [\log(\tau_{\min}) / \log(\bar{\omega}) + 1]$ (`evalCount_le`).
- $\mathcal{O}(1 / \varepsilon^2)$ evaluation complexity to reach $\|w^k - x^k\| \le \varepsilon$
  (`exists_eps_stationary_evalCount_le`).
- Repaired $\mathcal{O}(1 / \varepsilon)$ convex objective evaluation complexity to reach
  $f(x^k) - f^* \le \varepsilon$ under Combettes–Vũ summable metric growth
  $D_{k+1} \le (1 + \eta_k) D_k$ (`exists_eps_optimal_evalCount_le_metricGrowth`), together with
  its exact Loewner-antitone specialization $D_{k+1} \le D_k$ (`exists_eps_optimal_evalCount_le`).

## Main declarations

- `Papers.arxiv_2106_04786.evalCount`, `Papers.arxiv_2106_04786.evalCount_zero`,
  `Papers.arxiv_2106_04786.evalCount_succ`, `Papers.arxiv_2106_04786.evalCount_le`.
- `Papers.arxiv_2106_04786.exists_eps_stationary_evalCount_le`.
- `Papers.arxiv_2106_04786.exists_eps_optimal_evalCount_le_metricGrowth`,
  `Papers.arxiv_2106_04786.exists_eps_optimal_evalCount_le`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 5.2
  (`SubSec:IterCompArm`, lines 813–849):
  - Lemma 22 (`SGPMNonMon4Junho2021.tex:817–827`): `evalCount`, `evalCount_le`.
  - Theorem 23 (`SGPMNonMon4Junho2021.tex:831–839`): `exists_eps_stationary_evalCount_le`.
  - Theorem 24 (`SGPMNonMon4Junho2021.tex:841–848`): `exists_eps_optimal_evalCount_le_metricGrowth`,
    `exists_eps_optimal_evalCount_le`.

## Formalization Notes

- Section 5.2 (Theorem 24 at `SGPMNonMon4Junho2021.tex:841`): inherits the metric-growth
  telescoping step from Theorem 21 (`SGPMNonMon4Junho2021.tex:793`). Without controlling metric
  growth between $D_k$ and $D_{k+1}$, the printed $\mathcal{O}(1 / \varepsilon)$ evaluation bound
  fails for trajectories with $D_k \in \mathcal{D}_\mu$ (see `ComplexityCounterexamples.lean`).
  Theorem `exists_eps_optimal_evalCount_le_metricGrowth` proves the bound under
  $D_{k+1} \le (1 + \eta_k) D_k$ ($\eta_k \ge 0$, $\sum_j \eta_j < \infty$), and
  `exists_eps_optimal_evalCount_le` specializes to $D_{k+1} \le D_k$.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### 1. Cumulative Function Evaluation Count and Logarithmic Upper Bound -/

section EvalCount

/-- Cumulative number of objective function evaluations
$N_k = 1 + \sum_{\ell=0}^k (j(\ell) + 1)$ performed through iteration $k \ge 0$ of an inexact
scaled gradient trajectory. -/
@[nolint defsWithUnderscore]
def evalCount (traj : InexProjSGPTrajectory n) (k : ℕ) : ℕ :=
  1 + ∑ l ∈ Finset.range (k + 1), (traj.backtrackCount l + 1)

/-- Definitional expansion of `evalCount`. -/
theorem evalCount_def (traj : InexProjSGPTrajectory n) (k : ℕ) :
    evalCount traj k = 1 + ∑ l ∈ Finset.range (k + 1), (traj.backtrackCount l + 1) := by rfl

/-- Evaluation count after iteration `0`. -/
@[simp, grind =]
theorem evalCount_zero (traj : InexProjSGPTrajectory n) :
    evalCount traj 0 = 2 + traj.backtrackCount 0 := by
  rw [evalCount_def, Finset.sum_range_one]
  omega

/-- Single-step recurrence for `evalCount`. -/
@[simp, grind =]
theorem evalCount_succ (traj : InexProjSGPTrajectory n) (k : ℕ) :
    evalCount traj (k + 1) = evalCount traj k + (traj.backtrackCount (k + 1) + 1) := by
  rw [evalCount_def, evalCount_def, Finset.sum_range_succ, add_assoc]

private lemma one_le_log_tauMin_div_log_omegaHi_add_one {p : InexProjSGPParameters}
    (hp : p.IsAdmissible) {L : ℝ} (hL : 0 < L) :
    1 ≤ Real.log (tauMinConst p L) / Real.log p.omegaHi + 1 := by
  have hlog_tau : Real.log (tauMinConst p L) ≤ 0 :=
    Real.log_nonpos (tauMinConst_pos hp hL).le (tauMinConst_le_one p L)
  have hlog_omega : Real.log p.omegaHi < 0 :=
    Real.log_neg hp.omegaHi_pos hp.omegaHi_lt_one
  have hdiv_nn : 0 ≤ Real.log (tauMinConst p L) / Real.log p.omegaHi :=
    div_nonneg_of_nonpos hlog_tau hlog_omega.le
  linarith

/-- Upper bound on the cumulative number of objective evaluations through iteration $k \ge 0$ when
$\nabla f$ is $L$-Lipschitz continuous on $C$ with $L > 0$:
$N_k \le 1 + (k + 1) [\log(\tau_{\min}) / \log(\bar{\omega}) + 1]$. -/
theorem evalCount_le {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (k : ℕ) :
    (evalCount traj k : ℝ) ≤
      1 + ((k : ℝ) + 1) * (Real.log (tauMinConst p L) / Real.log p.omegaHi + 1) := by
  have hp := h.params_admissible
  have htauMin := tauMinConst_pos hp hL_pos
  have hlog_omega : Real.log p.omegaHi < 0 := Real.log_neg hp.omegaHi_pos hp.omegaHi_lt_one
  have hj_le : ∀ l : ℕ, (traj.backtrackCount l : ℝ) ≤
      Real.log (tauMinConst p L) / Real.log p.omegaHi := fun l ↦ by
    have hpow : tauMinConst p L ≤ p.omegaHi ^ (traj.backtrackCount l) :=
      (tauMinConst_le_tau h hC_ne hC_closed hC_conv hdiff hL_pos hlip l).trans (h.tau_le_pow l)
    have hlog := Real.log_le_log htauMin hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff_of_neg hlog_omega).mpr hlog
  rw [evalCount_def]
  push_cast
  have hsum : ∑ l ∈ Finset.range (k + 1), ((traj.backtrackCount l : ℝ) + 1) ≤
      ∑ _l ∈ Finset.range (k + 1), (Real.log (tauMinConst p L) / Real.log p.omegaHi + 1) :=
    Finset.sum_le_sum fun l _ ↦ by linarith [hj_le l]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

end EvalCount

/-! ### 2. Stationarity and Convex Optimality Function-Evaluation Complexity -/

section ComplexityBounds

/-- $\mathcal{O}(1 / \varepsilon^2)$ objective-evaluation complexity bound to attain
$\|w^k - x^k\| \le \varepsilon$ for any $\varepsilon > 0$ under summable non-monotonicity
tolerances, $L$-Lipschitz $\nabla f$ on $C$, and bounded-below objective on $C$. -/
theorem exists_eps_stationary_evalCount_le {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hnu_sum : Summable traj.nu) (hbdd : BddBelow (f '' C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ‖traj.w k - traj.x k‖ ≤ ε ∧
      (evalCount traj k : ℝ) ≤
        1 + (2 * p.alphaMax * p.mu * (f (traj.x 0) - optimalValue f C + ∑' j, traj.nu j) /
            (p.sigma * tauMinConst p L) * (1 / ε ^ 2) + 1) *
          (Real.log (tauMinConst p L) / Real.log p.omegaHi + 1) := by
  have hp := h.params_admissible
  have htauMin := tauMinConst_pos hp hL_pos
  set M := 2 * p.alphaMax * p.mu * (f (traj.x 0) - optimalValue f C + ∑' j, traj.nu j) /
    (p.sigma * tauMinConst p L)
  have hM_nn : 0 ≤ M := by
    have hopt := optimalValue_le_of_mem hbdd (h.x_mem hC_conv 0)
    have hnu : 0 ≤ ∑' j, traj.nu j := tsum_nonneg h.nu_nonneg
    have hmu := zero_lt_one.trans_le hp.one_le_mu
    have hnum : 0 ≤ 2 * p.alphaMax * p.mu *
        (f (traj.x 0) - optimalValue f C + ∑' j, traj.nu j) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.alphaMax_pos.le) hmu.le) (by linarith)
    exact div_nonneg hnum (mul_pos hp.sigma_pos htauMin).le
  set N : ℕ := Nat.floor (M / ε ^ 2) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : M / ε ^ 2 < N := by push_cast [N]; exact Nat.lt_floor_add_one (M / ε ^ 2)
  have hN_le : (N : ℝ) ≤ M * (1 / ε ^ 2) + 1 := by
    push_cast [N]
    have hfl : (Nat.floor (M / ε ^ 2) : ℝ) ≤ M / ε ^ 2 :=
      Nat.floor_le (div_nonneg hM_nn (sq_pos_of_pos hε).le)
    have hdiv : M / ε ^ 2 = M * (1 / ε ^ 2) := div_eq_mul_one_div M (ε ^ 2)
    linarith
  have hne := Finset.nonempty_range_iff.mpr hN_pos.ne'
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' hne (fun r ↦ ‖traj.w r - traj.x r‖)
  have hk_lt : k < N := Finset.mem_range.mp hk_mem
  have hmin := min_stationarity_residual_le h hC_ne hC_closed hC_conv hdiff hL_pos hlip hnu_sum
    hbdd hN_pos
  have hwk_le : ‖traj.w k - traj.x k‖ ≤ Real.sqrt M / Real.sqrt N := by
    simpa only [← hk_eq] using hmin
  have hsqrt_le : Real.sqrt M / Real.sqrt N ≤ ε := by
    have hN_cast_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_cast_pos), ← Real.sqrt_sq hε.le,
      ← Real.sqrt_mul (sq_nonneg ε)]
    exact Real.sqrt_le_sqrt (((div_le_iff₀ (sq_pos_of_pos hε)).mp hN_gt.le).trans_eq (by ring))
  have hk_eval := evalCount_le h hC_ne hC_closed hC_conv hdiff hL_pos hlip k
  have hk1_le : (k : ℝ) + 1 ≤ M * (1 / ε ^ 2) + 1 := by
    have hk_nat : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk_lt
    exact hk_nat.trans hN_le
  have hlog_pos := one_le_log_tauMin_div_log_omegaHi_add_one hp hL_pos
  have hmul_le := mul_le_mul_of_nonneg_right hk1_le
    (by linarith : 0 ≤ Real.log (tauMinConst p L) / Real.log p.omegaHi + 1)
  exact ⟨k, hwk_le.trans hsqrt_le, hk_eval.trans (by linarith)⟩

/-- $\mathcal{O}(1 / \varepsilon)$ objective-evaluation complexity bound to attain
$f(x^k) - f^* \le \varepsilon$ for convex $f$ on $C$ and `xStar ∈ solutionSet f C` under
$\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections, summable non-monotonicity tolerances,
$L$-Lipschitz $\nabla f$ on $C$, and Combettes–Vũ summable metric growth
`traj.D (k + 1) ≤ (1 + η k) • traj.D k`. -/
theorem exists_eps_optimal_evalCount_le_metricGrowth {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_conv : ConvexOn ℝ C f)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hD_grow : ∀ k, traj.D (k + 1) ≤ (1 + η k) • traj.D k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet f C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, f (traj.x k) - optimalValue f C ≤ ε ∧
      (evalCount traj k : ℝ) ≤
        1 + (Real.exp (∑' j, η j) *
            (Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
              xiConst p * (f (traj.x 0) - optimalValue f C + ∑' j, traj.nu j)) /
            (2 * p.alphaMin * tauMinConst p L) * (1 / ε) + 1) *
          (Real.log (tauMinConst p L) / Real.log p.omegaHi + 1) := by
  have hp := h.params_admissible
  have htauMin := tauMinConst_pos hp hL_pos
  have hbdd : BddBelow (f '' C) := bddBelow_image_of_solutionSet_nonempty ⟨xStar, hxStar⟩
  set M := Real.exp (∑' j, η j) *
    (Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
      xiConst p * (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k)) /
    (2 * p.alphaMin * tauMinConst p L)
  have hM_nn : 0 ≤ M := by
    have hopt := optimalValue_le_of_mem hbdd (h.x_mem hC_conv 0)
    have hnu : 0 ≤ ∑' k, traj.nu k := tsum_nonneg h.nu_nonneg
    have hnum : 0 ≤ Real.exp (∑' j, η j) *
        (Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
          xiConst p * (f (traj.x 0) - optimalValue f C + ∑' j, traj.nu j)) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _)
        (mul_nonneg (xiConst_pos hp).le (by linarith)))
    exact div_nonneg hnum (mul_pos (mul_pos two_pos hp.alphaMin_pos) htauMin).le
  set N : ℕ := Nat.floor (M / ε) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : M / ε < N := by push_cast [N]; exact Nat.lt_floor_add_one (M / ε)
  have hN_le : (N : ℝ) ≤ M * (1 / ε) + 1 := by
    push_cast [N]
    have hfl : (Nat.floor (M / ε) : ℝ) ≤ M / ε := Nat.floor_le (div_nonneg hM_nn hε.le)
    have hdiv : M / ε = M * (1 / ε) := div_eq_mul_one_div M ε
    linarith
  have hne := Finset.nonempty_range_iff.mpr hN_pos.ne'
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun r ↦ f (traj.x r) - optimalValue f C)
  have hk_lt : k < N := Finset.mem_range.mp hk_mem
  have hmin := min_obj_sub_optimalValue_le_metricGrowth h hC_ne hC_closed hC_conv hf_conv hdiff
    hL_pos hlip hA1 hnu_sum hη_nn hη_sum hD_grow hxStar hN_pos
  have hfk_le : f (traj.x k) - optimalValue f C ≤ M / N := by
    simpa only [← hk_eq] using hmin
  have hM_div_N : M / N ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    exact ((div_le_iff₀ hε).mp hN_gt.le).trans_eq (mul_comm _ _)
  have hk_eval := evalCount_le h hC_ne hC_closed hC_conv hdiff hL_pos hlip k
  have hk1_le : (k : ℝ) + 1 ≤ M * (1 / ε) + 1 := by
    have hk_nat : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk_lt
    exact hk_nat.trans hN_le
  have hlog_pos := one_le_log_tauMin_div_log_omegaHi_add_one hp hL_pos
  have hmul_le := mul_le_mul_of_nonneg_right hk1_le
    (by linarith : 0 ≤ Real.log (tauMinConst p L) / Real.log p.omegaHi + 1)
  exact ⟨k, hfk_le.trans hM_div_N, hk_eval.trans (by linarith)⟩

/-- Specialization of `exists_eps_optimal_evalCount_le_metricGrowth` to Loewner-antitone metric
sequences `traj.D (k + 1) ≤ traj.D k`, yielding unit metric-growth prefactor. -/
theorem exists_eps_optimal_evalCount_le {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_conv : ConvexOn ℝ C f)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) (hD_anti : ∀ k, traj.D (k + 1) ≤ traj.D k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet f C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, f (traj.x k) - optimalValue f C ≤ ε ∧
      (evalCount traj k : ℝ) ≤
        1 + ((Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
              xiConst p * (f (traj.x 0) - optimalValue f C + ∑' j, traj.nu j)) /
            (2 * p.alphaMin * tauMinConst p L) * (1 / ε) + 1) *
          (Real.log (tauMinConst p L) / Real.log p.omegaHi + 1) := by
  simpa only [tsum_zero, Real.exp_zero, one_mul] using
    exists_eps_optimal_evalCount_le_metricGrowth h hC_ne hC_closed hC_conv hf_conv hdiff hL_pos
      hlip hA1 hnu_sum (fun _ ↦ le_rfl) summable_zero
      (fun k ↦ by simp only [add_zero, one_smul]; exact hD_anti k) hxStar hε

end ComplexityBounds

end Papers.arxiv_2106_04786
