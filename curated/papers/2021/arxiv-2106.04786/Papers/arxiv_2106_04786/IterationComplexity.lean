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

public import Papers.arxiv_2106_04786.FullConvergence

/-!
# Iteration-Complexity Bounds

Formalization of the stepsize lower bound and outer-iteration complexity estimates in the first
part of Section 5.2 (`SubSec:IterCompArm`, lines 720–811) of O. P. Ferreira, M. V. Lemes, and
L. F. Prudente, *"On the inexact scaled gradient projection method"* (`arXiv:2106.04786v1`),
proved under standard Lean axioms:

- Safeguarded backtracking stepsize lower bound
  $\tau_{\min} := \min\{1, \underline{\omega}(1 - \sigma) / (\alpha_{\max} \mu L)\} > 0$
  (`tauMinConst`, `tauMinConst_pos`, `tauMinConst_le_tau`) under $L$-Lipschitz continuity of
  $\nabla f$ on $C$.
- Sublinear $\mathcal{O}(1 / \sqrt{N})$ stationarity-residual bound
  (`stationarity_residual_sum_le`, `min_stationarity_residual_le`) under summable non-monotonicity
  tolerances $\sum_k \nu_k < \infty$ and $L$-Lipschitz $\nabla f$ on $C$.
- Repaired $\mathcal{O}(1 / N)$ convex objective suboptimality bound under Combettes–Vũ summable
  metric growth $D_{k+1} \le (1 + \eta_k) D_k$ (`min_obj_sub_optimalValue_le_metricGrowth`) with
  factor $\exp(\sum_{j=0}^\infty \eta_j)$, together with its exact Loewner-antitone specialization
  $D_{k+1} \le D_k$ (`min_obj_sub_optimalValue_le`).

## Main declarations

- `Papers.arxiv_2106_04786.tauMinConst`, `Papers.arxiv_2106_04786.tauMinConst_pos`,
  `Papers.arxiv_2106_04786.tauMinConst_le_one`, `Papers.arxiv_2106_04786.tauMinConst_le_tau`.
- `Papers.arxiv_2106_04786.stationarity_residual_sum_le`,
  `Papers.arxiv_2106_04786.min_stationarity_residual_le`.
- `Papers.arxiv_2106_04786.min_obj_sub_optimalValue_le_metricGrowth`,
  `Papers.arxiv_2106_04786.min_obj_sub_optimalValue_le`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 5.2
  (`SubSec:IterCompArm`, lines 720–811):
  - Assumption **A3**, Eq. (39), Lemma 19 (`SGPMNonMon4Junho2021.tex:724–764`):
    `tauMinConst`, `tauMinConst_pos`, `tauMinConst_le_tau`.
  - Theorem 20 (`SGPMNonMon4Junho2021.tex:768–789`): `stationarity_residual_sum_le`,
    `min_stationarity_residual_le`.
  - Theorem 21 (`SGPMNonMon4Junho2021.tex:793–810`): `min_obj_sub_optimalValue_le_metricGrowth`,
    `min_obj_sub_optimalValue_le`.

## Formalization Notes

- Section 5.2 (Theorem 21 at `SGPMNonMon4Junho2021.tex:793`, proof step at line 803): the proof
  replaces $\|x^{k+1} - x^*\|_{D_k}^2$ from Lemma 14 by $\|x^{k+1} - x^*\|_{D_{k+1}}^2$ to
  telescope the sum over $k = 0, \ldots, N - 1$. Without controlling metric growth between $D_k$
  and $D_{k+1}$, the printed $\mathcal{O}(1 / N)$ constant fails for trajectories with
  $D_k \in \mathcal{D}_\mu$ (see `ComplexityCounterexamples.lean`). Theorem
  `min_obj_sub_optimalValue_le_metricGrowth` proves the bound under $D_{k+1} \le (1 + \eta_k) D_k$
  ($\eta_k \ge 0$, $\sum_j \eta_j < \infty$), and `min_obj_sub_optimalValue_le` specializes to
  $D_{k+1} \le D_k$.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### 1. Safeguarded Stepsize Lower Bound -/

section StepsizeBound

/-- Positive stepsize lower bound
$\tau_{\min} := \min\{1, \underline{\omega}(1 - \sigma) / (\alpha_{\max} \mu L)\}$ associated with
inexact scaled gradient parameters `p` and gradient Lipschitz constant `L`. -/
@[nolint defsWithUnderscore]
noncomputable def tauMinConst (p : InexProjSGPParameters) (L : ℝ) : ℝ :=
  min 1 (p.omegaLo * (1 - p.sigma) / (p.alphaMax * p.mu * L))

/-- Definitional expansion of `tauMinConst`. -/
theorem tauMinConst_def (p : InexProjSGPParameters) (L : ℝ) :
    tauMinConst p L = min 1 (p.omegaLo * (1 - p.sigma) / (p.alphaMax * p.mu * L)) := by rfl

/-- Strict positivity of `tauMinConst p L` for admissible parameters `p` and `0 < L`. -/
theorem tauMinConst_pos {p : InexProjSGPParameters} (hp : p.IsAdmissible) {L : ℝ} (hL : 0 < L) :
    0 < tauMinConst p L := by
  rw [tauMinConst_def]
  refine lt_min zero_lt_one (div_pos (mul_pos hp.omegaLo_pos (sub_pos.mpr hp.sigma_lt_one)) ?_)
  exact mul_pos (mul_pos hp.alphaMax_pos (zero_lt_one.trans_le hp.one_le_mu)) hL

/-- Upper bound `tauMinConst p L ≤ 1`. -/
theorem tauMinConst_le_one (p : InexProjSGPParameters) (L : ℝ) : tauMinConst p L ≤ 1 := by
  rw [tauMinConst_def]
  exact min_le_left 1 (p.omegaLo * (1 - p.sigma) / (p.alphaMax * p.mu * L))

private lemma inner_gradient_le_neg_inv_mu_alphaMax {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (k : ℕ) :
    ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ ≤
      -(1 / (2 * p.alphaMax * p.mu)) * ‖traj.w k - traj.x k‖ ^ 2 := by
  have hp := h.params_admissible
  have hdesc_le := inner_gradient_sub_le_neg_weightedNorm_sq hp.one_le_mu (h.D_mem k)
    hC_ne hC_closed hC_conv (h.x_mem hC_conv k) (h.alpha_pos k) (h.zeta_pos k).le
    (h.w_mem_inexactProjP k)
  have hnorm_wx := norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet hp.one_le_mu
    (h.D_mem k) (traj.w k - traj.x k)
  have hmu_pos : 0 < p.mu := zero_lt_one.trans_le hp.one_le_mu
  have hwn_lower : (1 / p.mu) * ‖traj.w k - traj.x k‖ ^ 2 ≤
      Matrix.weightedNorm (traj.D k) (traj.w k - traj.x k) ^ 2 := by
    rw [show (1 / p.mu) * ‖traj.w k - traj.x k‖ ^ 2 = ‖traj.w k - traj.x k‖ ^ 2 / p.mu by ring]
    exact (div_le_iff₀' hmu_pos).mpr hnorm_wx
  have halpha_inv : (1 / (2 * p.alphaMax)) *
      Matrix.weightedNorm (traj.D k) (traj.w k - traj.x k) ^ 2 ≤
      (1 / (2 * traj.alpha k)) * Matrix.weightedNorm (traj.D k) (traj.w k - traj.x k) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (mul_pos two_pos (h.alpha_pos k))
        (by linarith [(h.alpha_bounds k).2]))
      (sq_nonneg _)
  have h1 : (1 / (2 * p.alphaMax * p.mu)) * ‖traj.w k - traj.x k‖ ^ 2 ≤
      (1 / (2 * p.alphaMax)) * Matrix.weightedNorm (traj.D k) (traj.w k - traj.x k) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hwn_lower
      (one_div_nonneg.mpr (mul_nonneg two_pos.le hp.alphaMax_pos.le))
    rwa [show (1 / (2 * p.alphaMax)) * ((1 / p.mu) * ‖traj.w k - traj.x k‖ ^ 2) =
      (1 / (2 * p.alphaMax * p.mu)) * ‖traj.w k - traj.x k‖ ^ 2 by ring] at hmul
  linarith

/-- Uniform lower bound $\tau_{\min} \le \tau_k$ on every accepted backtracking stepsize along an
infinite inexact scaled gradient run when $\nabla f$ is $L$-Lipschitz continuous on $C$ with
$L > 0$. -/
theorem tauMinConst_le_tau {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (k : ℕ) :
    tauMinConst p L ≤ traj.tau k := by
  have hp := h.params_admissible
  rcases eq_or_lt_of_le (h.tau_le_one k) with htau1 | htau_lt
  · exact (tauMinConst_le_one p L).trans_eq htau1.symm
  · obtain ⟨htp_pos, htp_le_div, hfail⟩ := h.tauPrev_le_div_of_lt_one htau_lt
    have htp_le_one : traj.tauPrev k ≤ 1 := htp_le_div.trans (min_le_left _ _)
    have htp_le_tau : traj.tauPrev k ≤ traj.tau k / p.omegaLo :=
      htp_le_div.trans (min_le_right _ _)
    have htrial_mem : traj.x k + traj.tauPrev k • (traj.w k - traj.x k) ∈ C := by
      have hcomb := hC_conv (h.x_mem hC_conv k) (h.w_mem k)
        (sub_nonneg.mpr htp_le_one) htp_pos.le (sub_add_cancel 1 (traj.tauPrev k))
      rwa [show (1 - traj.tauPrev k) • traj.x k + traj.tauPrev k • traj.w k =
        traj.x k + traj.tauPrev k • (traj.w k - traj.x k) by
        rw [sub_smul, one_smul, smul_sub]; abel] at hcomb
    have hdes := descent_lemma_lipschitzOn hC_conv hdiff hlip (h.x_mem hC_conv k) htrial_mem
    have hdiff_eq : traj.x k + traj.tauPrev k • (traj.w k - traj.x k) - traj.x k =
        traj.tauPrev k • (traj.w k - traj.x k) := by abel
    have hnorm_eq : ‖traj.x k - (traj.x k + traj.tauPrev k • (traj.w k - traj.x k))‖ ^ 2 =
        traj.tauPrev k ^ 2 * ‖traj.w k - traj.x k‖ ^ 2 := by
      rw [norm_sub_rev, hdiff_eq, norm_smul, Real.norm_of_nonneg htp_pos.le, mul_pow]
    rw [hdiff_eq, real_inner_smul_right, hnorm_eq] at hdes
    have hcomb1 : 0 < traj.tauPrev k *
        ((1 - p.sigma) * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
          (L / 2) * traj.tauPrev k * ‖traj.w k - traj.x k‖ ^ 2) := by
      linarith [h.nu_nonneg k]
    have hcomb2 : 0 < (1 - p.sigma) * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ +
        (L / 2) * traj.tauPrev k * ‖traj.w k - traj.x k‖ ^ 2 :=
      pos_of_mul_pos_right hcomb1 htp_pos.le
    have hgrad_wx := inner_gradient_le_neg_inv_mu_alphaMax h hC_ne hC_closed hC_conv k
    have hmu_pos : 0 < p.mu := zero_lt_one.trans_le hp.one_le_mu
    have hmul_sig : (1 - p.sigma) * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ ≤
        -((1 - p.sigma) / (2 * p.alphaMax * p.mu)) * ‖traj.w k - traj.x k‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hgrad_wx (sub_nonneg.mpr hp.sigma_lt_one.le)).trans_eq (by ring)
    have hcomb3 : 0 < (-(1 - p.sigma) / (2 * p.alphaMax * p.mu) + (L / 2) * traj.tauPrev k) *
        ‖traj.w k - traj.x k‖ ^ 2 := by
      have heq : -((1 - p.sigma) / (2 * p.alphaMax * p.mu)) * ‖traj.w k - traj.x k‖ ^ 2 +
          (L / 2) * traj.tauPrev k * ‖traj.w k - traj.x k‖ ^ 2 =
          (-(1 - p.sigma) / (2 * p.alphaMax * p.mu) + (L / 2) * traj.tauPrev k) *
            ‖traj.w k - traj.x k‖ ^ 2 := by ring
      linarith
    have hpos_coef := pos_of_mul_pos_left hcomb3 (sq_nonneg _)
    have htp_gt : (1 - p.sigma) / (p.alphaMax * p.mu * L) < traj.tauPrev k := by
      rw [div_lt_iff₀ (mul_pos (mul_pos hp.alphaMax_pos hmu_pos) hL_pos)]
      have hmul := (mul_lt_mul_iff_right₀ (mul_pos two_pos (mul_pos hp.alphaMax_pos hmu_pos))).mpr
        hpos_coef
      have hsimp : (-(1 - p.sigma) / (2 * p.alphaMax * p.mu) + (L / 2) * traj.tauPrev k) *
          (2 * (p.alphaMax * p.mu)) =
          traj.tauPrev k * (p.alphaMax * p.mu * L) - (1 - p.sigma) := by
        field_simp [hp.alphaMax_pos.ne', hmu_pos.ne']; ring
      linarith
    have htau_gt : p.omegaLo * (1 - p.sigma) / (p.alphaMax * p.mu * L) < traj.tau k := by
      have h1 := mul_lt_mul_of_pos_left htp_gt hp.omegaLo_pos
      have h2 := (le_div_iff₀ hp.omegaLo_pos).mp htp_le_tau
      have heq : p.omegaLo * ((1 - p.sigma) / (p.alphaMax * p.mu * L)) =
          p.omegaLo * (1 - p.sigma) / (p.alphaMax * p.mu * L) := by ring
      linarith
    rw [tauMinConst_def]
    exact (min_le_right _ _).trans htau_gt.le

end StepsizeBound

/-! ### 2. Stationarity-Residual and Convex Objective Iteration Complexity -/

section OuterComplexity

/-- Finite-sum squared stationarity-residual bound along an infinite inexact scaled gradient run
with summable non-monotonicity tolerances and $L$-Lipschitz gradient on $C$:
$\sum_{k=0}^{N-1} \|w^k - x^k\|^2 \le \frac{2 \alpha_{\max} \mu [f(x^0) - f^* +
\sum_{k=0}^\infty \nu_k]}{\sigma \tau_{\min}}$. -/
theorem stationarity_residual_sum_le {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hnu_sum : Summable traj.nu) (hbdd : BddBelow (f '' C)) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖traj.w k - traj.x k‖ ^ 2 ≤
      2 * p.alphaMax * p.mu * (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k) /
        (p.sigma * tauMinConst p L) := by
  have hp := h.params_admissible
  have htauMin := tauMinConst_pos hp hL_pos
  have hmu_pos : 0 < p.mu := zero_lt_one.trans_le hp.one_le_mu
  have hstep : ∀ k, p.sigma * tauMinConst p L / (2 * p.alphaMax * p.mu) *
      ‖traj.w k - traj.x k‖ ^ 2 ≤ f (traj.x k) - f (traj.x (k + 1)) + traj.nu k := fun k ↦ by
    have hgrad := inner_gradient_le_neg_inv_mu_alphaMax h hC_ne hC_closed hC_conv k
    have htau_k := tauMinConst_le_tau h hC_ne hC_closed hC_conv hdiff hL_pos hlip k
    have hgap := h.armijo_descent_gap_pos hC_ne hC_closed hC_conv k
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htau_k hp.sigma_pos.le)
      (neg_nonneg.mpr (h.inner_gradient_sub_neg hC_ne hC_closed hC_conv k).le)
    have h2 : (1 / (2 * p.alphaMax * p.mu)) * ‖traj.w k - traj.x k‖ ^ 2 ≤
        -⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hp.sigma_pos.le htauMin.le)
    have heq : p.sigma * tauMinConst p L *
        ((1 / (2 * p.alphaMax * p.mu)) * ‖traj.w k - traj.x k‖ ^ 2) =
        p.sigma * tauMinConst p L / (2 * p.alphaMax * p.mu) * ‖traj.w k - traj.x k‖ ^ 2 := by
      ring
    linarith [hgap.2]
  have hsum_le : (p.sigma * tauMinConst p L / (2 * p.alphaMax * p.mu)) *
      ∑ k ∈ Finset.range N, ‖traj.w k - traj.x k‖ ^ 2 ≤
      f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k
    have htel : ∑ k ∈ Finset.range N, (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) =
        (f (traj.x 0) - f (traj.x N)) + ∑ k ∈ Finset.range N, traj.nu k := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ f (traj.x k)) N]
    linarith [optimalValue_le_of_mem hbdd (h.x_mem hC_conv N),
      hnu_sum.sum_le_tsum (Finset.range N) fun k _ ↦ h.nu_nonneg k]
  rw [le_div_iff₀ (mul_pos hp.sigma_pos htauMin)]
  have hmul := (mul_le_mul_iff_right₀ (mul_pos (mul_pos two_pos hp.alphaMax_pos) hmu_pos)).mpr
    hsum_le
  have hlhs_eq : (p.sigma * tauMinConst p L / (2 * p.alphaMax * p.mu)) *
      (∑ k ∈ Finset.range N, ‖traj.w k - traj.x k‖ ^ 2) * (2 * p.alphaMax * p.mu) =
      (∑ k ∈ Finset.range N, ‖traj.w k - traj.x k‖ ^ 2) * (p.sigma * tauMinConst p L) := by
    field_simp [hp.alphaMax_pos.ne', hmu_pos.ne']
  have hrhs_eq : (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k) * (2 * p.alphaMax * p.mu) =
      2 * p.alphaMax * p.mu * (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k) := by ring
  linarith

/-- Sublinear $\mathcal{O}(1 / \sqrt{N})$ minimum stationarity-residual bound over the first
$N \ge 1$ iterations under summable non-monotonicity tolerances and $L$-Lipschitz gradient on
$C$. -/
theorem min_stationarity_residual_le {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hnu_sum : Summable traj.nu) (hbdd : BddBelow (f '' C)) {N : ℕ} (hN : 0 < N) :
    Finset.inf' (Finset.range N) (Finset.nonempty_range_iff.mpr hN.ne')
        (fun k ↦ ‖traj.w k - traj.x k‖) ≤
      Real.sqrt (2 * p.alphaMax * p.mu *
          (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k) / (p.sigma * tauMinConst p L)) /
        Real.sqrt N := by
  have hne := Finset.nonempty_range_iff.mpr hN.ne'
  set m := Finset.inf' (Finset.range N) hne (fun k ↦ ‖traj.w k - traj.x k‖)
  have hm_nn : 0 ≤ m := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ ‖traj.w k - traj.x k‖)
    dsimp only [m]; rw [hk]; exact norm_nonneg _
  have hm_sq : (N : ℝ) * m ^ 2 ≤ ∑ k ∈ Finset.range N, ‖traj.w k - traj.x k‖ ^ 2 := by
    have hsum := Finset.sum_le_sum (s := Finset.range N) fun k hk ↦
      pow_le_pow_left₀ hm_nn (Finset.inf'_le (fun r ↦ ‖traj.w r - traj.x r‖) hk) 2
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum
  have hbound := hm_sq.trans (stationarity_residual_sum_le h hC_ne hC_closed hC_conv hdiff hL_pos
    hlip hnu_sum hbdd N)
  set M := 2 * p.alphaMax * p.mu *
    (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k) / (p.sigma * tauMinConst p L)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt := Real.sqrt_le_sqrt ((le_div_iff₀ hN_pos).mpr (by linarith) : m ^ 2 ≤ M / N)
  rwa [Real.sqrt_sq hm_nn, Real.sqrt_div' M hN_pos.le] at hsqrt

private lemma finset_prod_one_add_le_exp {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + η j) ≤ Real.exp (∑' j, η j) := by
  have hprod_le : ∏ j ∈ Finset.range k, (1 + η j) ≤ ∏ j ∈ Finset.range k, Real.exp (η j) :=
    Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hη_nn j]) fun j _ ↦ by
      linarith [Real.add_one_le_exp (η j)]
  rw [← Real.exp_sum] at hprod_le
  exact hprod_le.trans (Real.exp_le_exp.mpr (hη_sum.sum_le_tsum (Finset.range k)
    fun j _ ↦ hη_nn j))

private lemma weighted_obj_sub_optimalValue_step_le {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_conv : ConvexOn ℝ C f)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hD_grow : ∀ k, traj.D (k + 1) ≤ (1 + η k) • traj.D k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet f C) (k : ℕ) :
    let w : ℕ → ℝ := fun m ↦ (∏ j ∈ Finset.range m, (1 + η j))⁻¹
    (Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) *
        (f (traj.x k) - optimalValue f C) ≤
      w k * Matrix.weightedNorm (traj.D k) (traj.x k - xStar) ^ 2 -
        w (k + 1) * Matrix.weightedNorm (traj.D (k + 1)) (traj.x (k + 1) - xStar) ^ 2 +
        xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) := by
  intro w
  have hp := h.params_admissible
  have htauMin := tauMinConst_pos hp hL_pos
  have hbdd : BddBelow (f '' C) := bddBelow_image_of_solutionSet_nonempty ⟨xStar, hxStar⟩
  have hopt_eq : optimalValue f C = f xStar := optimalValue_eq_of_mem_solutionSet hxStar
  have hw_pos : ∀ m, 0 < w m := fun m ↦
    inv_pos.mpr (Finset.prod_pos fun j _ ↦ by linarith [hη_nn j])
  have hw_le_one : w k ≤ 1 :=
    inv_le_one_of_one_le₀ (Finset.one_le_prod₀ fun j _ ↦ by linarith [hη_nn j])
  have hw_ge_exp : (Real.exp (∑' j, η j))⁻¹ ≤ w k :=
    inv_anti₀ (Finset.prod_pos fun j _ ↦ by linarith [hη_nn j])
      (finset_prod_one_add_le_exp hη_nn hη_sum k)
  have hw_succ : w (k + 1) * (1 + η k) = w k := by
    dsimp only [w]
    rw [Finset.prod_range_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by linarith [hη_nn k]),
      mul_one]
  have hxk := h.weightedNorm_sub_succ_sq_le hC_ne hC_closed hC_conv hA1
    (mem_solutionSet_iff.mp hxStar).1 k
  have hconv := convexOn_add_inner_gradient_le hf_conv (h.x_mem hC_conv k)
    (mem_solutionSet_iff.mp hxStar).1 (hdiff (traj.x k) (h.x_mem hC_conv k))
  have hgrad_neg : ⟪gradient f (traj.x k), xStar - traj.x k⟫_ℝ ≤
      -(f (traj.x k) - optimalValue f C) := by linarith
  have hcoeff_le : 2 * p.alphaMin * tauMinConst p L ≤ 2 * traj.alpha k * traj.tau k :=
    mul_le_mul (by linarith [(h.alpha_bounds k).1])
      (tauMinConst_le_tau h hC_ne hC_closed hC_conv hdiff hL_pos hlip k) htauMin.le
      (mul_nonneg two_pos.le (h.alpha_pos k).le)
  have hopt_nn : 0 ≤ f (traj.x k) - optimalValue f C :=
    sub_nonneg.mpr (optimalValue_le_of_mem hbdd (h.x_mem hC_conv k))
  have h2at_term : 2 * traj.alpha k * traj.tau k *
      ⟪gradient f (traj.x k), xStar - traj.x k⟫_ℝ ≤
      -(2 * p.alphaMin * tauMinConst p L) * (f (traj.x k) - optimalValue f C) := by
    have h1 := mul_le_mul_of_nonneg_left hgrad_neg
      (mul_nonneg (mul_nonneg two_pos.le (h.alpha_pos k).le) (h.tau_pos k).le)
    have h2 := mul_le_mul_of_nonneg_right hcoeff_le hopt_nn
    linarith
  have hcomb_k : 2 * p.alphaMin * tauMinConst p L * (f (traj.x k) - optimalValue f C) ≤
      Matrix.weightedNorm (traj.D k) (traj.x k - xStar) ^ 2 -
        Matrix.weightedNorm (traj.D k) (traj.x (k + 1) - xStar) ^ 2 +
        xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) := by linarith
  have hmul_w := mul_le_mul_of_nonneg_left hcomb_k (hw_pos k).le
  have hDk_psd := (posDef_of_mem_scaledMatrixSet hp.one_le_mu (h.D_mem k)).posSemidef
  have hDk1_psd := (posDef_of_mem_scaledMatrixSet hp.one_le_mu (h.D_mem (k + 1))).posSemidef
  have h1η_nn : 0 ≤ 1 + η k := by linarith [hη_nn k]
  have hloew : w (k + 1) * Matrix.weightedNorm (traj.D (k + 1)) (traj.x (k + 1) - xStar) ^ 2 ≤
      w k * Matrix.weightedNorm (traj.D k) (traj.x (k + 1) - xStar) ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left
      (Matrix.weightedNorm_sq_le_of_le hDk1_psd (hDk_psd.smul h1η_nn) (hD_grow k)
        (traj.x (k + 1) - xStar))
      (hw_pos (k + 1)).le
    rw [Matrix.weightedNorm_smul_sq_of_posSemidef h1η_nn hDk_psd, ← mul_assoc, hw_succ] at hle
    exact hle
  have hgap := h.armijo_descent_gap_pos hC_ne hC_closed hC_conv k
  have hdiff_nn : 0 ≤ f (traj.x k) - f (traj.x (k + 1)) + traj.nu k := by
    linarith [hgap.1, hgap.2]
  have hw_xi : w k * (xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k)) ≤
      xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) :=
    mul_le_of_le_one_left (mul_nonneg (xiConst_pos hp).le hdiff_nn) hw_le_one
  have hlhs_w : (Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) *
      (f (traj.x k) - optimalValue f C) ≤
      w k * (2 * p.alphaMin * tauMinConst p L * (f (traj.x k) - optimalValue f C)) := by
    have hcoef_nn : 0 ≤ 2 * p.alphaMin * tauMinConst p L * (f (traj.x k) - optimalValue f C) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.alphaMin_pos.le) htauMin.le) hopt_nn
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hw_ge_exp hcoef_nn
  nlinarith

/-- Sublinear $\mathcal{O}(1 / N)$ convex objective suboptimality bound over the first $N \ge 1$
iterations under $\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections, summable
non-monotonicity tolerances, $L$-Lipschitz $\nabla f$ on $C$, and Combettes–Vũ summable metric
growth `traj.D (k + 1) ≤ (1 + η k) • traj.D k`: for any `xStar ∈ solutionSet f C`,
$\min_{0 \le k < N} (f(x^k) - f^*) \le \exp(\sum_j \eta_j) (\|x^0 - x^*\|_{D_0}^2 +
\xi [f(x^0) - f^* + \sum_k \nu_k]) / (2 \alpha_{\min} \tau_{\min} N)$. -/
theorem min_obj_sub_optimalValue_le_metricGrowth {traj : InexProjSGPTrajectory n}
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
    {N : ℕ} (hN : 0 < N) :
    Finset.inf' (Finset.range N) (Finset.nonempty_range_iff.mpr hN.ne')
        (fun k ↦ f (traj.x k) - optimalValue f C) ≤
      Real.exp (∑' j, η j) *
        (Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
          xiConst p * (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k)) /
        (2 * p.alphaMin * tauMinConst p L) / N := by
  have hp := h.params_admissible
  have htauMin := tauMinConst_pos hp hL_pos
  have hbdd : BddBelow (f '' C) := bddBelow_image_of_solutionSet_nonempty ⟨xStar, hxStar⟩
  let w : ℕ → ℝ := fun k ↦ (∏ j ∈ Finset.range k, (1 + η j))⁻¹
  have hw0 : w 0 = 1 := by simp [w]
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    inv_pos.mpr (Finset.prod_pos fun j _ ↦ by linarith [hη_nn j])
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
    weighted_obj_sub_optimalValue_step_le h hC_ne hC_closed hC_conv hf_conv hdiff hL_pos hlip
      hA1 hη_nn hη_sum hD_grow hxStar k
  have htel1 : ∑ k ∈ Finset.range N,
      (w k * Matrix.weightedNorm (traj.D k) (traj.x k - xStar) ^ 2 -
        w (k + 1) * Matrix.weightedNorm (traj.D (k + 1)) (traj.x (k + 1) - xStar) ^ 2) =
      Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 -
        w N * Matrix.weightedNorm (traj.D N) (traj.x N - xStar) ^ 2 := by
    rw [Finset.sum_range_sub'
      (fun k ↦ w k * Matrix.weightedNorm (traj.D k) (traj.x k - xStar) ^ 2) N, hw0, one_mul]
  have htel2 : ∑ k ∈ Finset.range N, (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) =
      (f (traj.x 0) - f (traj.x N)) + ∑ k ∈ Finset.range N, traj.nu k := by
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ f (traj.x k)) N]
  have hsplit : ∑ k ∈ Finset.range N,
      (w k * Matrix.weightedNorm (traj.D k) (traj.x k - xStar) ^ 2 -
        w (k + 1) * Matrix.weightedNorm (traj.D (k + 1)) (traj.x (k + 1) - xStar) ^ 2 +
        xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k)) =
      Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 -
        w N * Matrix.weightedNorm (traj.D N) (traj.x N - xStar) ^ 2 +
        xiConst p * ((f (traj.x 0) - f (traj.x N)) + ∑ k ∈ Finset.range N, traj.nu k) := by
    rw [Finset.sum_add_distrib, htel1, ← Finset.mul_sum, htel2]
  dsimp only at hsum
  rw [hsplit] at hsum
  have hopt_N := optimalValue_le_of_mem hbdd (h.x_mem hC_conv N)
  have hnu_N := hnu_sum.sum_le_tsum (Finset.range N) fun k _ ↦ h.nu_nonneg k
  have hwn_N_nn : 0 ≤ w N * Matrix.weightedNorm (traj.D N) (traj.x N - xStar) ^ 2 :=
    mul_nonneg (hw_pos N).le (sq_nonneg _)
  have hsum_le : ∑ k ∈ Finset.range N,
      (Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) *
        (f (traj.x k) - optimalValue f C) ≤
      Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
        xiConst p * (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k) := by
    nlinarith [(xiConst_pos hp).le]
  have hne := Finset.nonempty_range_iff.mpr hN.ne'
  set m := Finset.inf' (Finset.range N) hne (fun k ↦ f (traj.x k) - optimalValue f C)
  have hfactor_nn : 0 ≤ (Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) :=
    mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg two_pos.le hp.alphaMin_pos.le) htauMin.le)
  have hm_sum : (N : ℝ) * ((Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) * m) ≤
      ∑ k ∈ Finset.range N,
        (Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) *
          (f (traj.x k) - optimalValue f C) := by
    rw [show (N : ℝ) * ((Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) * m) =
      ∑ _k ∈ Finset.range N,
        (Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) * m by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun r ↦ f (traj.x r) - optimalValue f C) hk) hfactor_nn
  have htot := hm_sum.trans hsum_le
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN),
    le_div_iff₀ (mul_pos (mul_pos two_pos hp.alphaMin_pos) htauMin)]
  have hmul := mul_le_mul_of_nonneg_left htot (Real.exp_pos (∑' j, η j)).le
  have hsimp : Real.exp (∑' j, η j) *
      ((N : ℝ) * ((Real.exp (∑' j, η j))⁻¹ * (2 * p.alphaMin * tauMinConst p L) * m)) =
      m * (N : ℝ) * (2 * p.alphaMin * tauMinConst p L) := by
    field_simp [(Real.exp_pos (∑' j, η j)).ne']
  linarith

/-- Specialization of `min_obj_sub_optimalValue_le_metricGrowth` to Loewner-antitone metric
sequences `traj.D (k + 1) ≤ traj.D k`, yielding unit metric-growth prefactor. -/
theorem min_obj_sub_optimalValue_le {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_conv : ConvexOn ℝ C f)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) (hD_anti : ∀ k, traj.D (k + 1) ≤ traj.D k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet f C)
    {N : ℕ} (hN : 0 < N) :
    Finset.inf' (Finset.range N) (Finset.nonempty_range_iff.mpr hN.ne')
        (fun k ↦ f (traj.x k) - optimalValue f C) ≤
      (Matrix.weightedNorm (traj.D 0) (traj.x 0 - xStar) ^ 2 +
          xiConst p * (f (traj.x 0) - optimalValue f C + ∑' k, traj.nu k)) /
        (2 * p.alphaMin * tauMinConst p L) / N := by
  simpa only [tsum_zero, Real.exp_zero, one_mul] using
    min_obj_sub_optimalValue_le_metricGrowth h hC_ne hC_closed hC_conv hf_conv hdiff hL_pos hlip
      hA1 hnu_sum (fun _ ↦ le_rfl) summable_zero
      (fun k ↦ by simp only [add_zero, one_smul]; exact hD_anti k) hxStar hN

end OuterComplexity

end Papers.arxiv_2106_04786
