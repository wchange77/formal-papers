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

public import Papers.arxiv_2106_04786.PartialConvergence

/-!
# Full Asymptotic Convergence Analysis

Formalization of the full asymptotic convergence theory in Section 5.1 (`SubSec:CAnalysisAF`,
lines 614–718) of O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact scaled
gradient projection method"* (`arXiv:2106.04786v1`), proved under standard Lean axioms:

- Step-scaling ratio constant $\xi := 2 \alpha_{\max} / \sigma > 0$ (`xiConst`) and auxiliary
  sublevel set $U := \{x \in C : \forall k \in \mathbb{N},\, f(x) \le f(x^k) + \nu_k\}$
  (`auxiliaryLevelSet`).
- Basic variable-metric quadratic inequality `weightedNorm_sub_succ_sq_le` under the
  $\mathcal{R}_{C,\gamma_k}^{D_k}$-projection rule with $\gamma_k = (1 - \zeta_k) / 2$.
- Repaired full asymptotic convergence under convex $f$, $\gamma_k = (1 - \zeta_k) / 2$ inexact
  projections in $\mathcal{R}_{C,\gamma_k}^{D_k}$, summable non-monotonicity tolerances
  $\sum_{k=0}^\infty \nu_k < \infty$, and the Combettes–Vũ summable metric-growth condition
  $D_{k+1} \le (1 + \eta_k) D_k$ ($\eta_k \ge 0$, $\sum_{k=0}^\infty \eta_k < \infty$), together
  with Loewner-antitone specializations $D_{k+1} \le D_k$:
  - Variable-metric quasi-Fejér convergence toward $U$
    (`isQuasiFejerConvergent_auxiliaryLevelSet`,
    `isQuasiFejerConvergent_auxiliaryLevelSet_of_antitone`).
  - Convergence to a stationary point when $U \neq \varnothing$
    (`tendsto_stationary_of_auxiliaryLevelSet_nonempty`,
    `tendsto_stationary_of_auxiliaryLevelSet_nonempty_of_antitone`).
  - Unboundedness, emptiness of $\Omega^*$, and infimum attainment when $(x^k)$ has no cluster
    points (`no_clusterPt_properties`, `no_clusterPt_properties_of_antitone`).
  - Full convergence to a stationary point when $(x^k)$ has at least one cluster point
    (`tendsto_stationary_of_mapClusterPt`, `tendsto_stationary_of_mapClusterPt_of_antitone`).
  - Full convergence to an optimal solution in $\Omega^*$ when $\Omega^* \neq \varnothing$
    (`tendsto_solutionSet_of_solutionSet_nonempty`,
    `tendsto_solutionSet_of_solutionSet_nonempty_of_antitone`).

## Main declarations

- `Papers.arxiv_2106_04786.xiConst`, `Papers.arxiv_2106_04786.xiConst_pos`,
  `Papers.arxiv_2106_04786.auxiliaryLevelSet`,
  `Papers.arxiv_2106_04786.solutionSet_subset_auxiliaryLevelSet`,
  `Papers.arxiv_2106_04786.InexProjSGPTrajectory.IsAlgRun.weightedNorm_sub_succ_sq_le`.
- `Papers.arxiv_2106_04786.isQuasiFejerConvergent_auxiliaryLevelSet`,
  `Papers.arxiv_2106_04786.isQuasiFejerConvergent_auxiliaryLevelSet_of_antitone`.
- `Papers.arxiv_2106_04786.tendsto_stationary_of_auxiliaryLevelSet_nonempty`,
  `Papers.arxiv_2106_04786.tendsto_stationary_of_auxiliaryLevelSet_nonempty_of_antitone`.
- `Papers.arxiv_2106_04786.no_clusterPt_properties`,
  `Papers.arxiv_2106_04786.no_clusterPt_properties_of_antitone`.
- `Papers.arxiv_2106_04786.tendsto_stationary_of_mapClusterPt`,
  `Papers.arxiv_2106_04786.tendsto_stationary_of_mapClusterPt_of_antitone`.
- `Papers.arxiv_2106_04786.tendsto_solutionSet_of_solutionSet_nonempty`,
  `Papers.arxiv_2106_04786.tendsto_solutionSet_of_solutionSet_nonempty_of_antitone`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 5.1
  (`SubSec:CAnalysisAF`, lines 614–718):
  - Assumptions **A1**, **A2**, Eq. (34) (`SGPMNonMon4Junho2021.tex:618–634`):
    `xiConst`, `xiConst_pos`.
  - Lemma 14, Eq. (35) (`SGPMNonMon4Junho2021.tex:638–675`):
    `InexProjSGPTrajectory.IsAlgRun.weightedNorm_sub_succ_sq_le`.
  - Auxiliary sublevel set $U$ (`SGPMNonMon4Junho2021.tex:678–680`): `auxiliaryLevelSet`,
    `mem_auxiliaryLevelSet_iff_le_ciInf`, `solutionSet_subset_auxiliaryLevelSet`.
  - Corollary 15 (`SGPMNonMon4Junho2021.tex:682–695`): `isQuasiFejerConvergent_auxiliaryLevelSet`,
    `isQuasiFejerConvergent_auxiliaryLevelSet_of_antitone`,
    `tendsto_stationary_of_auxiliaryLevelSet_nonempty`,
    `tendsto_stationary_of_auxiliaryLevelSet_nonempty_of_antitone`.
  - Theorem 16 (`SGPMNonMon4Junho2021.tex:697–702`): `no_clusterPt_properties`,
    `no_clusterPt_properties_of_antitone`.
  - Corollary 17 (`SGPMNonMon4Junho2021.tex:704–709`): `tendsto_stationary_of_mapClusterPt`,
    `tendsto_stationary_of_mapClusterPt_of_antitone`.
  - Theorem 18 (`SGPMNonMon4Junho2021.tex:711–716`): `tendsto_solutionSet_of_solutionSet_nonempty`,
    `tendsto_solutionSet_of_solutionSet_nonempty_of_antitone`.

## Formalization Notes

- Section 5.1 (Corollary 15 at `SGPMNonMon4Junho2021.tex:682`, Theorem 16 at line 697,
  Corollary 17 at line 704, and Theorem 18 at line 711): Lemma 14 bounds
  $\|x^{k+1} - x\|_{D_k}^2$ in terms of $\|x^k - x\|_{D_k}^2$ (both in the $D_k$-metric),
  whereas variable-metric quasi-Fejér convergence (Definition 1, `SGPMNonMon4Junho2021.tex:130–132`)
  compares $\|x^{k+1} - x\|_{D_{k+1}}^2$ against $\|x^k - x\|_{D_k}^2$. Without controlling
  metric growth between $D_k$ and $D_{k+1}$, all four convergence claims fail for sequences
  $D_k \in \mathcal{D}_\mu$ (see `README.md#formalization-notes`). All four results are proved here
  under the Combettes–Vũ summable metric-growth hypothesis $D_{k+1} \le (1 + \eta_k) D_k$
  ($\eta_k \ge 0$, $\sum_{k=0}^\infty \eta_k < \infty$), together with Loewner-antitone
  specializations $D_{k+1} \le D_k$.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### 1. Basic Quadratic Inequality and Auxiliary Sublevel Set -/

section BasicInequality

/-- Positive step-scaling ratio constant $\xi := 2 \alpha_{\max} / \sigma$ associated with
inexact scaled gradient parameters. -/
@[nolint defsWithUnderscore]
noncomputable def xiConst (p : InexProjSGPParameters) : ℝ :=
  2 * p.alphaMax / p.sigma

/-- Definitional expansion of `xiConst`. -/
theorem xiConst_def (p : InexProjSGPParameters) : xiConst p = 2 * p.alphaMax / p.sigma := by rfl

/-- Strict positivity of `xiConst p` for admissible parameters `p`. -/
theorem xiConst_pos {p : InexProjSGPParameters} (hp : p.IsAdmissible) : 0 < xiConst p := by
  rw [xiConst_def]
  exact div_pos (mul_pos two_pos hp.alphaMax_pos) hp.sigma_pos

/-- Auxiliary sublevel set $U = \{x \in C : \forall k \in \mathbb{N},\, f(x) \le f(x^k) + \nu_k\}$
associated with an inexact scaled gradient trajectory. -/
@[nolint defsWithUnderscore]
def auxiliaryLevelSet (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (traj : InexProjSGPTrajectory n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | ∀ k : ℕ, f x ≤ f (traj.x k) + traj.nu k}

/-- Definitional expansion of `auxiliaryLevelSet`. -/
theorem auxiliaryLevelSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (traj : InexProjSGPTrajectory n) :
    auxiliaryLevelSet f C traj = {x ∈ C | ∀ k : ℕ, f x ≤ f (traj.x k) + traj.nu k} := by rfl

/-- Membership characterization for `auxiliaryLevelSet`. -/
@[grind =]
theorem mem_auxiliaryLevelSet_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {traj : InexProjSGPTrajectory n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ auxiliaryLevelSet f C traj ↔ x ∈ C ∧ ∀ k : ℕ, f x ≤ f (traj.x k) + traj.nu k := by
  rfl

/-- Characterization of `auxiliaryLevelSet` via `⨅ k, (f (traj.x k) + traj.nu k)` when the
augmented objective sequence is bounded below. -/
theorem mem_auxiliaryLevelSet_iff_le_ciInf {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {traj : InexProjSGPTrajectory n}
    (hbdd : BddBelow (Set.range fun k ↦ f (traj.x k) + traj.nu k))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ auxiliaryLevelSet f C traj ↔ x ∈ C ∧ f x ≤ ⨅ k : ℕ, f (traj.x k) + traj.nu k := by
  rw [mem_auxiliaryLevelSet_iff, le_ciInf_iff hbdd]

/-- Every global minimizer of $f$ over $C$ belongs to `auxiliaryLevelSet f C traj` along an
infinite inexact scaled gradient run. -/
theorem solutionSet_subset_auxiliaryLevelSet {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_conv : Convex ℝ C) :
    solutionSet f C ⊆ auxiliaryLevelSet f C traj := by
  intro x hx
  rw [mem_solutionSet_iff] at hx
  rw [mem_auxiliaryLevelSet_iff]
  refine ⟨hx.1, fun k ↦ ?_⟩
  have hmin : f x ≤ f (traj.x k) := hx.2 (h.x_mem hC_conv k)
  linarith [h.nu_nonneg k]

private lemma neg_inner_toEuclideanLin_le_of_mem_inexactProjR
    {D : Matrix (Fin n) (Fin n) ℝ} (hD_pos : D.PosDef)
    {C : Set (EuclideanSpace ℝ (Fin n))} {xk w g : EuclideanSpace ℝ (Fin n)}
    {α γ : ℝ} (hw : w ∈ inexactProjR C D γ xk (xk - α • D⁻¹.toEuclideanLin g))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    -⟪D.toEuclideanLin (w - xk), x - xk⟫_ℝ ≤
      α * ⟪g, x - w⟫_ℝ - (1 - γ) * Matrix.weightedNorm D (w - xk) ^ 2 := by
  set zk := xk - α • D⁻¹.toEuclideanLin g
  have hvi := (mem_inexactProjR_iff.mp hw).2 x hx
  have hD_inv : D.toEuclideanLin (D⁻¹.toEuclideanLin g) = g := by
    have hmul : D * D⁻¹ = 1 :=
      Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_pos.isUnit)
    rw [← Matrix.mul_toEuclideanLin_apply, hmul]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hzk_id : D.toEuclideanLin (zk - w) = -(D.toEuclideanLin (w - xk)) - α • g := by
    have hzsub : zk - w = -(w - xk) - α • D⁻¹.toEuclideanLin g := by simp only [zk]; abel
    rw [hzsub, map_sub, map_neg, map_smul, hD_inv]
  have hdot_w : ⟪D.toEuclideanLin (w - xk), w - xk⟫_ℝ = Matrix.weightedNorm D (w - xk) ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef,
      Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian]
  rw [hzk_id, inner_sub_left, inner_neg_left, real_inner_smul_left] at hvi
  have hleft_split : ⟪D.toEuclideanLin (w - xk), x - w⟫_ℝ =
      ⟪D.toEuclideanLin (w - xk), x - xk⟫_ℝ - Matrix.weightedNorm D (w - xk) ^ 2 := by
    rw [show x - w = (x - xk) - (w - xk) by abel, inner_sub_right, hdot_w]
  rw [hleft_split] at hvi
  linarith

/-- Single-step $D_k$-weighted quadratic distance inequality along an infinite inexact scaled
gradient run using $\mathcal{R}_{C,\gamma_k}^{D_k}$-projections with
$\gamma_k = (1 - \zeta_k) / 2$: for every $x \in C$ and $k \in \mathbb{N}$,
$\|x^{k+1} - x\|_{D_k}^2 \le \|x^k - x\|_{D_k}^2 + 2 \alpha_k \tau_k \langle \nabla f(x^k),
x - x^k \rangle + \xi [f(x^k) - f(x^{k+1}) + \nu_k]$. -/
theorem InexProjSGPTrajectory.IsAlgRun.weightedNorm_sub_succ_sq_le
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (k : ℕ) :
    Matrix.weightedNorm (traj.D k) (traj.x (k + 1) - x) ^ 2 ≤
      Matrix.weightedNorm (traj.D k) (traj.x k - x) ^ 2 +
        2 * traj.alpha k * traj.tau k * ⟪gradient f (traj.x k), x - traj.x k⟫_ℝ +
        xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) := by
  have hp := h.params_admissible
  have hD_pos := posDef_of_mem_scaledMatrixSet hp.one_le_mu (h.D_mem k)
  have hexp : Matrix.weightedNorm (traj.D k) (traj.x (k + 1) - x) ^ 2 =
      Matrix.weightedNorm (traj.D k) (traj.x k - x) ^ 2 +
        traj.tau k ^ 2 * Matrix.weightedNorm (traj.D k) (traj.w k - traj.x k) ^ 2 -
        2 * traj.tau k *
          ⟪(traj.D k).toEuclideanLin (traj.w k - traj.x k), x - traj.x k⟫_ℝ := by
    have hdiff : traj.x (k + 1) - x = (traj.x k - x) + traj.tau k • (traj.w k - traj.x k) := by
      rw [h.x_succ k]; abel
    rw [hdiff, Matrix.weightedNorm_add_sq_of_posSemidef hD_pos.posSemidef,
      Matrix.weightedNorm_smul, mul_pow, sq_abs, real_inner_smul_right,
      ← Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian (traj.x k - x) (traj.w k - traj.x k),
      real_inner_comm]
    have hswap : ⟪(traj.D k).toEuclideanLin (traj.w k - traj.x k), traj.x k - x⟫_ℝ =
        -⟪(traj.D k).toEuclideanLin (traj.w k - traj.x k), x - traj.x k⟫_ℝ := by
      rw [show traj.x k - x = -(x - traj.x k) by abel, inner_neg_right]
    rw [hswap]; ring
  have hvi_simp := neg_inner_toEuclideanLin_le_of_mem_inexactProjR hD_pos (hA1 k) hx
  have hcoef : traj.tau k ^ 2 - 2 * traj.tau k * (1 - (1 - traj.zeta k) / 2) ≤ 0 := by
    have hinner_nn : 0 ≤ 2 * (1 - (1 - traj.zeta k) / 2) - traj.tau k := by
      linarith [h.zeta_bounds k, h.tau_le_one k, hp.zetaMin_pos]
    rw [show traj.tau k ^ 2 - 2 * traj.tau k * (1 - (1 - traj.zeta k) / 2) =
      -(traj.tau k * (2 * (1 - (1 - traj.zeta k) / 2) - traj.tau k)) by ring]
    exact neg_nonpos.mpr (mul_nonneg (h.tau_pos k).le hinner_nn)
  have hstep1 : Matrix.weightedNorm (traj.D k) (traj.x (k + 1) - x) ^ 2 ≤
      Matrix.weightedNorm (traj.D k) (traj.x k - x) ^ 2 +
        2 * traj.tau k * traj.alpha k * ⟪gradient f (traj.x k), x - traj.w k⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hvi_simp (mul_nonneg two_pos.le (h.tau_pos k).le)
    have hdrop := mul_nonpos_of_nonpos_of_nonneg hcoef
      (sq_nonneg (Matrix.weightedNorm (traj.D k) (traj.w k - traj.x k)))
    linarith
  have hsplit : ⟪gradient f (traj.x k), x - traj.w k⟫_ℝ =
      ⟪gradient f (traj.x k), x - traj.x k⟫_ℝ -
        ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hgap := h.armijo_descent_gap_pos hC_ne hC_closed hC_conv k
  have halpha_le :
      2 * traj.alpha k * (-traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ) ≤
        2 * p.alphaMax * ((f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) / p.sigma) := by
    have hneg_desc : 0 ≤ -traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ := by
      have hdesc := h.inner_gradient_sub_neg hC_ne hC_closed hC_conv k
      rw [neg_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (h.tau_pos k).le hdesc.le)
    have htau_desc_le : -traj.tau k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ ≤
        (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) / p.sigma := by
      rw [le_div_iff₀ hp.sigma_pos]; linarith [hgap.2]
    exact (mul_le_mul_of_nonneg_right (by linarith [(h.alpha_bounds k).2]) hneg_desc).trans
      (mul_le_mul_of_nonneg_left htau_desc_le (by linarith [hp.alphaMax_pos]))
  rw [hsplit] at hstep1
  have hxi_eq : 2 * p.alphaMax * ((f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) / p.sigma) =
      xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k) := by rw [xiConst_def]; ring
  linarith

end BasicInequality

/-! ### 2. Full Asymptotic Convergence Under Summable Metric Growth -/

section FullConvergence

private lemma auxiliaryLevelSet_eps0_summable {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hnu_sum : Summable traj.nu)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ auxiliaryLevelSet f C traj) :
    let ε₀ : ℕ → ℝ := fun k ↦
      2 * p.alphaMax * traj.nu k + xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k)
    (∀ k, 0 ≤ ε₀ k) ∧ Summable ε₀ := by
  intro ε₀
  have hp := h.params_admissible
  have hε0_nn : ∀ k, 0 ≤ ε₀ k := fun k ↦ by
    have hgap := h.armijo_descent_gap_pos hC_ne hC_closed hC_conv k
    have h1 : 0 ≤ f (traj.x k) - f (traj.x (k + 1)) + traj.nu k := by linarith [hgap.1, hgap.2]
    exact add_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.alphaMax_pos.le) (h.nu_nonneg k))
      (mul_nonneg (xiConst_pos hp).le h1)
  refine ⟨hε0_nn, ?_⟩
  let c : ℝ := (2 * p.alphaMax + xiConst p) * (∑' j, traj.nu j) +
    xiConst p * (f (traj.x 0) - f w + ∑' j, traj.nu j)
  refine summable_of_sum_range_le hε0_nn (c := c) fun N ↦ ?_
  have hsum_nu := hnu_sum.sum_le_tsum (Finset.range N) fun k _ ↦ h.nu_nonneg k
  have htel := Finset.sum_range_sub' (fun k ↦ f (traj.x k)) N
  have hw_le := (mem_auxiliaryLevelSet_iff.mp hw).2 N
  have hnu_N := hnu_sum.le_tsum N fun j _ ↦ h.nu_nonneg j
  have hf_bd : f (traj.x 0) - f (traj.x N) ≤ f (traj.x 0) - f w + ∑' j, traj.nu j := by linarith
  have hsplit : ∑ k ∈ Finset.range N, ε₀ k =
      2 * p.alphaMax * ∑ k ∈ Finset.range N, traj.nu k +
        xiConst p * (∑ k ∈ Finset.range N, (f (traj.x k) - f (traj.x (k + 1))) +
          ∑ k ∈ Finset.range N, traj.nu k) := by
    simp only [ε₀, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, htel]
  nlinarith [(xiConst_pos hp).le, hp.alphaMax_pos]

private lemma mapClusterPt_of_subseq_tendsto {E : Type*} [TopologicalSpace E]
    {u : ℕ → E} {xBar : E} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 xBar)) :
    MapClusterPt xBar atTop u :=
  mapClusterPt_iff_frequently.mpr fun s hs ↦ by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j₁, hj₁⟩ :=
      Filter.eventually_atTop.mp (hφ_lim.eventually (eventually_mem_set.mpr hs))
    obtain ⟨j₂, hj₂⟩ := tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop N
    exact ⟨φ (max j₁ j₂), hj₂ _ (le_max_right j₁ j₂), hj₁ _ (le_max_left j₁ j₂)⟩

private lemma mem_auxiliaryLevelSet_of_subseq_tendsto {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_cont : Continuous f)
    (hnu_zero : Tendsto traj.nu atTop (𝓝 0))
    {xBar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (fun j ↦ traj.x (φ j)) atTop (𝓝 xBar)) :
    xBar ∈ auxiliaryLevelSet f C traj := by
  have hxBar_mem : xBar ∈ C :=
    hC_closed.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun j ↦ h.x_mem hC_conv (φ j))
  rw [mem_auxiliaryLevelSet_iff]
  refine ⟨hxBar_mem, fun k ↦ ?_⟩
  have hanti := h.antitone_obj_add_nu hC_ne hC_closed hC_conv
  have hsub : Tendsto (fun j ↦ f (traj.x (φ j)) + traj.nu (φ j)) atTop (𝓝 (f xBar)) := by
    have hf_sub : Tendsto (fun j ↦ f (traj.x (φ j))) atTop (𝓝 (f xBar)) :=
      (hf_cont.tendsto xBar).comp hφ_lim
    have hnu_sub : Tendsto (fun j ↦ traj.nu (φ j)) atTop (𝓝 0) :=
      hnu_zero.comp hφ_mono.tendsto_atTop
    simpa only [add_zero] using hf_sub.add hnu_sub
  obtain ⟨j₀, hj₀⟩ := tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop k
  exact le_of_tendsto hsub (Filter.eventually_atTop.mpr ⟨j₀, fun j hj ↦ hanti (hj₀ j hj)⟩)

/-- Variable-metric quasi-Fejér convergence of `traj.x` toward `auxiliaryLevelSet f C traj` with
respect to `(traj.D k)` for a convex objective on `C`, assuming
$\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections, summable non-monotonicity tolerances
`traj.nu`, and Combettes–Vũ summable metric growth `traj.D (k + 1) ≤ (1 + η k) • traj.D k`. -/
theorem isQuasiFejerConvergent_auxiliaryLevelSet {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_conv : ConvexOn ℝ C f)
    (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hD_grow : ∀ k, traj.D (k + 1) ≤ (1 + η k) • traj.D k) :
    IsQuasiFejerConvergent traj.x (auxiliaryLevelSet f C traj) traj.D := by
  rw [isQuasiFejerConvergent_iff]
  intro w hw
  have hp := h.params_admissible
  have hw_mem := (mem_auxiliaryLevelSet_iff.mp hw).1
  obtain ⟨hε0_nn, hε0_sum⟩ := auxiliaryLevelSet_eps0_summable h hC_ne hC_closed hC_conv hnu_sum hw
  let ε₀ : ℕ → ℝ := fun k ↦
    2 * p.alphaMax * traj.nu k + xiConst p * (f (traj.x k) - f (traj.x (k + 1)) + traj.nu k)
  have hrec0 : ∀ k,
      Matrix.weightedNorm (traj.D k) (traj.x (k + 1) - w) ^ 2 ≤
        Matrix.weightedNorm (traj.D k) (traj.x k - w) ^ 2 + ε₀ k := fun k ↦ by
    have hxk := h.weightedNorm_sub_succ_sq_le hC_ne hC_closed hC_conv hA1 hw_mem k
    have hconv_ineq := convexOn_add_inner_gradient_le hf_conv (h.x_mem hC_conv k) hw_mem
      (hf_diff (traj.x k) (h.x_mem hC_conv k))
    have hgrad_le : ⟪gradient f (traj.x k), w - traj.x k⟫_ℝ ≤ traj.nu k := by
      linarith [(mem_auxiliaryLevelSet_iff.mp hw).2 k]
    have h2at_nn : 0 ≤ 2 * traj.alpha k * traj.tau k :=
      mul_nonneg (mul_nonneg two_pos.le (h.alpha_pos k).le) (h.tau_pos k).le
    have h2at_le : 2 * traj.alpha k * traj.tau k ≤ 2 * p.alphaMax := by
      have h1 := mul_le_mul_of_nonneg_left (h.tau_le_one k)
        (mul_nonneg two_pos.le (h.alpha_pos k).le)
      linarith [(h.alpha_bounds k).2]
    have hterm : 2 * traj.alpha k * traj.tau k * ⟪gradient f (traj.x k), w - traj.x k⟫_ℝ ≤
        2 * p.alphaMax * traj.nu k :=
      (mul_le_mul_of_nonneg_left hgrad_le h2at_nn).trans
        (mul_le_mul_of_nonneg_right h2at_le (h.nu_nonneg k))
    dsimp only [ε₀]; linarith
  have hrec_eta : ∀ k,
      Matrix.weightedNorm (traj.D (k + 1)) (traj.x (k + 1) - w) ^ 2 ≤
        (1 + η k) * Matrix.weightedNorm (traj.D k) (traj.x k - w) ^ 2 + (1 + η k) * ε₀ k :=
    fun k ↦ by
      have hDk_psd := (posDef_of_mem_scaledMatrixSet hp.one_le_mu (h.D_mem k)).posSemidef
      have hDk1_psd := (posDef_of_mem_scaledMatrixSet hp.one_le_mu (h.D_mem (k + 1))).posSemidef
      have h1η_nn : 0 ≤ 1 + η k := by linarith [hη_nn k]
      have hloew : Matrix.weightedNorm (traj.D (k + 1)) (traj.x (k + 1) - w) ^ 2 ≤
          (1 + η k) * Matrix.weightedNorm (traj.D k) (traj.x (k + 1) - w) ^ 2 :=
        (Matrix.weightedNorm_sq_le_of_le hDk1_psd (hDk_psd.smul h1η_nn) (hD_grow k) _).trans_eq
          (Matrix.weightedNorm_smul_sq_of_posSemidef h1η_nn hDk_psd _)
      exact (hloew.trans (mul_le_mul_of_nonneg_left (hrec0 k) h1η_nn)).trans_eq (by ring)
  let H : ℝ := ∑' j, η j
  have hη_le : ∀ k, η k ≤ H := fun k ↦ hη_sum.le_tsum k fun j _ ↦ hη_nn j
  have h1ε_sum : Summable (fun k ↦ (1 + η k) * ε₀ k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by linarith [hη_nn k]) (hε0_nn k))
      (fun k ↦ mul_le_mul_of_nonneg_right (by linarith [hη_le k]) (hε0_nn k))
      (hε0_sum.mul_left (1 + H))
  let u : ℕ → ℝ := fun k ↦ Matrix.weightedNorm (traj.D k) (traj.x k - w) ^ 2
  obtain ⟨M, hM⟩ := robbins_siegmund_bddAbove (u := u) (α := η) (b := 0)
    (ε := fun k ↦ (1 + η k) * ε₀ k) (sq_nonneg _) hη_nn (fun _ ↦ le_rfl)
    (fun k ↦ mul_nonneg (by linarith [hη_nn k]) (hε0_nn k))
    (fun k ↦ by simp only [Pi.zero_apply, sub_zero, u]; exact hrec_eta k) hη_sum h1ε_sum
  have hM_nn : 0 ≤ M := (sq_nonneg _).trans (hM (mem_range_self 0))
  refine ⟨fun k ↦ η k * M + (1 + η k) * ε₀ k, fun k ↦ ?_, (hη_sum.mul_right M).add h1ε_sum,
    fun k ↦ ?_⟩
  · exact add_nonneg (mul_nonneg (hη_nn k) hM_nn)
      (mul_nonneg (by linarith [hη_nn k]) (hε0_nn k))
  · have hηu : η k * u k ≤ η k * M := mul_le_mul_of_nonneg_left (hM (mem_range_self k)) (hη_nn k)
    dsimp only [u] at hηu; linarith [hrec_eta k]

/-- Specialization of `isQuasiFejerConvergent_auxiliaryLevelSet` to Loewner-antitone metric
sequences `traj.D (k + 1) ≤ traj.D k`. -/
theorem isQuasiFejerConvergent_auxiliaryLevelSet_of_antitone {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_conv : ConvexOn ℝ C f)
    (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) (hD_anti : ∀ k, traj.D (k + 1) ≤ traj.D k) :
    IsQuasiFejerConvergent traj.x (auxiliaryLevelSet f C traj) traj.D := by
  exact isQuasiFejerConvergent_auxiliaryLevelSet h hC_ne hC_closed hC_conv hf_conv hf_diff hA1
    hnu_sum (fun _ ↦ le_rfl) summable_zero
    (fun k ↦ by simp only [add_zero, one_smul]; exact hD_anti k)

/-- Full convergence to a stationary point when `auxiliaryLevelSet f C traj` is nonempty, for a
continuously differentiable objective convex on `C` under $\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$
inexact projections, summable non-monotonicity tolerances, and Combettes–Vũ summable metric
growth. -/
theorem tendsto_stationary_of_auxiliaryLevelSet_nonempty {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) (hf_conv : ConvexOn ℝ C f)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hD_grow : ∀ k, traj.D (k + 1) ≤ (1 + η k) • traj.D k)
    (hU_ne : (auxiliaryLevelSet f C traj).Nonempty) :
    ∃ xBar : EuclideanSpace ℝ (Fin n),
      IsStationaryPoint f C xBar ∧ Tendsto traj.x atTop (𝓝 xBar) := by
  have hp := h.params_admissible
  have hqf := isQuasiFejerConvergent_auxiliaryLevelSet h hC_ne hC_closed hC_conv hf_conv
    (fun z _ ↦ hf_diff z) hA1 hnu_sum hη_nn hη_sum hD_grow
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (hqf.isBounded_range hp.one_le_mu h.D_mem hU_ne)
  obtain ⟨xBar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR (traj.x k) (mem_range_self k)
  have hclust := mapClusterPt_of_subseq_tendsto hφ_mono hφ_lim
  have hnu_zero : Tendsto traj.nu atTop (𝓝 0) := hnu_sum.tendsto_atTop_zero
  have hxBar_U := mem_auxiliaryLevelSet_of_subseq_tendsto h hC_ne hC_closed hC_conv
    hf_diff.continuous hnu_zero hφ_mono hφ_lim
  exact ⟨xBar,
    isStationaryPoint_of_mapClusterPt_of_tendsto_nu_zero h hC_ne hC_closed hC_conv hf_diff
      hf_grad_cont hnu_zero hclust,
    hqf.tendsto_of_mapClusterPt hp.one_le_mu h.D_mem hxBar_U hclust⟩

/-- Specialization of `tendsto_stationary_of_auxiliaryLevelSet_nonempty` to Loewner-antitone
metric sequences `traj.D (k + 1) ≤ traj.D k`. -/
theorem tendsto_stationary_of_auxiliaryLevelSet_nonempty_of_antitone
    {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) (hf_conv : ConvexOn ℝ C f)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) (hD_anti : ∀ k, traj.D (k + 1) ≤ traj.D k)
    (hU_ne : (auxiliaryLevelSet f C traj).Nonempty) :
    ∃ xBar : EuclideanSpace ℝ (Fin n),
      IsStationaryPoint f C xBar ∧ Tendsto traj.x atTop (𝓝 xBar) := by
  exact tendsto_stationary_of_auxiliaryLevelSet_nonempty h hC_ne hC_closed hC_conv hf_diff
    hf_grad_cont hf_conv hA1 hnu_sum (fun _ ↦ le_rfl) summable_zero
    (fun k ↦ by simp only [add_zero, one_smul]; exact hD_anti k) hU_ne

/-- Asymptotic behavior when `(traj.x k)` has no cluster points: for a continuously
differentiable objective convex on `C` under $\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact
projections, summable non-monotonicity tolerances, and Combettes–Vũ summable metric growth,
`solutionSet f C = ∅`, `‖traj.x k‖ → +∞`, and `(f (traj.x k))` attains values strictly below
every `f y` (`y ∈ C`) — yielding `sInf (Set.range (fun k ↦ f (traj.x k))) = optimalValue f C`
when `f` is bounded below on `C`, and `f (traj.x k) → -∞` otherwise. -/
theorem no_clusterPt_properties {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) (hf_conv : ConvexOn ℝ C f)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hD_grow : ∀ k, traj.D (k + 1) ≤ (1 + η k) • traj.D k)
    (h_no_clust : ∀ xBar : EuclideanSpace ℝ (Fin n), ¬ MapClusterPt xBar atTop traj.x) :
    solutionSet f C = ∅ ∧
      Tendsto (fun k ↦ ‖traj.x k‖) atTop atTop ∧
      (∀ y ∈ C, ∃ k : ℕ, f (traj.x k) < f y) ∧
      (BddBelow (f '' C) → sInf (Set.range fun k ↦ f (traj.x k)) = optimalValue f C) ∧
      (¬ BddBelow (f '' C) → Tendsto (fun k ↦ f (traj.x k)) atTop atBot) := by
  have hU_empty : auxiliaryLevelSet f C traj = ∅ := by
    by_contra hne
    obtain ⟨xBar, -, hlim⟩ := tendsto_stationary_of_auxiliaryLevelSet_nonempty h hC_ne hC_closed
      hC_conv hf_diff hf_grad_cont hf_conv hA1 hnu_sum hη_nn hη_sum hD_grow
      (Set.nonempty_iff_ne_empty.mpr hne)
    exact h_no_clust xBar hlim.mapClusterPt
  have hsol_empty : solutionSet f C = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hxU := solutionSet_subset_auxiliaryLevelSet h hC_conv hx
    rw [hU_empty] at hxU
    exact Set.notMem_empty x hxU
  have hnorm_top : Tendsto (fun k ↦ ‖traj.x k‖) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    by_contra hnot
    push Not at hnot
    have hinf : ∀ N : ℕ, ∃ k ≥ N, ‖traj.x k‖ < R := hnot
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
      fun _ prev ↦ Classical.choose (hinf (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      (Classical.choose_spec (hinf (ψ m + 1))).1
    have hψ_bd : ∀ m, traj.x (ψ m) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
      fun m ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        cases m with
        | zero => exact (Classical.choose_spec (hinf 0)).2.le
        | succ m => exact (Classical.choose_spec (hinf (ψ m + 1))).2.le
    obtain ⟨xBar, _, ρ, hρ_mono, hρ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hψ_bd
    exact h_no_clust xBar (mapClusterPt_of_subseq_tendsto (hψ_mono.comp hρ_mono) hρ_lim)
  have hlt_all : ∀ y ∈ C, ∃ k : ℕ, f (traj.x k) < f y := by
    intro y hy
    have hy_not : y ∉ auxiliaryLevelSet f C traj := by rw [hU_empty]; exact Set.notMem_empty y
    rw [mem_auxiliaryLevelSet_iff] at hy_not
    push Not at hy_not
    obtain ⟨k, hk⟩ := hy_not hy
    exact ⟨k, by linarith [h.nu_nonneg k]⟩
  refine ⟨hsol_empty, hnorm_top, hlt_all, ?_, ?_⟩
  · intro hbdd
    have hbdd_seq : BddBelow (Set.range fun k ↦ f (traj.x k)) := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, by rintro _ ⟨k, rfl⟩; exact hM ⟨traj.x k, h.x_mem hC_conv k, rfl⟩⟩
    apply le_antisymm
    · rw [optimalValue_def]
      refine le_csInf (hC_ne.image f) ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := hlt_all y hy
      exact (csInf_le hbdd_seq ⟨k, rfl⟩).trans hk.le
    · rw [optimalValue_def]
      refine le_csInf ⟨f (traj.x 0), 0, rfl⟩ ?_
      rintro _ ⟨k, rfl⟩
      exact csInf_le hbdd ⟨traj.x k, h.x_mem hC_conv k, rfl⟩
  · intro hnot_bdd
    rw [tendsto_atTop_atBot]
    intro M
    have hnot_lb : ¬ ∃ y, ∀ z ∈ f '' C, y ≤ z := hnot_bdd
    push Not at hnot_lb
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := hnot_lb M
    have hy_not : y ∉ auxiliaryLevelSet f C traj := by rw [hU_empty]; exact Set.notMem_empty y
    rw [mem_auxiliaryLevelSet_iff] at hy_not
    push Not at hy_not
    obtain ⟨k₀, hk₀⟩ := hy_not hy
    have hanti := h.antitone_obj_add_nu hC_ne hC_closed hC_conv
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have h1 := hanti hk
    dsimp only at h1
    linarith [h.nu_nonneg k]

/-- Specialization of `no_clusterPt_properties` to Loewner-antitone metric sequences
`traj.D (k + 1) ≤ traj.D k`. -/
theorem no_clusterPt_properties_of_antitone {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) (hf_conv : ConvexOn ℝ C f)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) (hD_anti : ∀ k, traj.D (k + 1) ≤ traj.D k)
    (h_no_clust : ∀ xBar : EuclideanSpace ℝ (Fin n), ¬ MapClusterPt xBar atTop traj.x) :
    solutionSet f C = ∅ ∧
      Tendsto (fun k ↦ ‖traj.x k‖) atTop atTop ∧
      (∀ y ∈ C, ∃ k : ℕ, f (traj.x k) < f y) ∧
      (BddBelow (f '' C) → sInf (Set.range fun k ↦ f (traj.x k)) = optimalValue f C) ∧
      (¬ BddBelow (f '' C) → Tendsto (fun k ↦ f (traj.x k)) atTop atBot) := by
  exact no_clusterPt_properties h hC_ne hC_closed hC_conv hf_diff hf_grad_cont hf_conv hA1
    hnu_sum (fun _ ↦ le_rfl) summable_zero
    (fun k ↦ by simp only [add_zero, one_smul]; exact hD_anti k) h_no_clust

/-- Full convergence to a stationary point when `(traj.x k)` possesses at least one cluster point,
for a continuously differentiable objective convex on `C` under
$\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections, summable non-monotonicity tolerances,
and Combettes–Vũ summable metric growth. -/
theorem tendsto_stationary_of_mapClusterPt {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) (hf_conv : ConvexOn ℝ C f)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hD_grow : ∀ k, traj.D (k + 1) ≤ (1 + η k) • traj.D k)
    (h_clust : ∃ xBar : EuclideanSpace ℝ (Fin n), MapClusterPt xBar atTop traj.x) :
    ∃ xBar : EuclideanSpace ℝ (Fin n),
      IsStationaryPoint f C xBar ∧ Tendsto traj.x atTop (𝓝 xBar) := by
  obtain ⟨xBar, hxBar_clust⟩ := h_clust
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxBar_clust.tendsto_subseq
  have hxBar_U := mem_auxiliaryLevelSet_of_subseq_tendsto h hC_ne hC_closed hC_conv
    hf_diff.continuous hnu_sum.tendsto_atTop_zero hφ_mono hφ_lim
  exact tendsto_stationary_of_auxiliaryLevelSet_nonempty h hC_ne hC_closed hC_conv hf_diff
    hf_grad_cont hf_conv hA1 hnu_sum hη_nn hη_sum hD_grow ⟨xBar, hxBar_U⟩

/-- Specialization of `tendsto_stationary_of_mapClusterPt` to Loewner-antitone metric sequences
`traj.D (k + 1) ≤ traj.D k`. -/
theorem tendsto_stationary_of_mapClusterPt_of_antitone {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) (hf_conv : ConvexOn ℝ C f)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) (hD_anti : ∀ k, traj.D (k + 1) ≤ traj.D k)
    (h_clust : ∃ xBar : EuclideanSpace ℝ (Fin n), MapClusterPt xBar atTop traj.x) :
    ∃ xBar : EuclideanSpace ℝ (Fin n),
      IsStationaryPoint f C xBar ∧ Tendsto traj.x atTop (𝓝 xBar) := by
  exact tendsto_stationary_of_mapClusterPt h hC_ne hC_closed hC_conv hf_diff hf_grad_cont hf_conv
    hA1 hnu_sum (fun _ ↦ le_rfl) summable_zero
    (fun k ↦ by simp only [add_zero, one_smul]; exact hD_anti k) h_clust

/-- Full convergence to an optimal solution in `solutionSet f C` whenever `solutionSet f C` is
nonempty, for a continuously differentiable objective convex on `C` under
$\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ inexact projections, summable non-monotonicity tolerances,
and Combettes–Vũ summable metric growth. -/
theorem tendsto_solutionSet_of_solutionSet_nonempty {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) (hf_conv : ConvexOn ℝ C f)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hD_grow : ∀ k, traj.D (k + 1) ≤ (1 + η k) • traj.D k)
    (hsol : (solutionSet f C).Nonempty) :
    ∃ xStar ∈ solutionSet f C, Tendsto traj.x atTop (𝓝 xStar) := by
  obtain ⟨xSol, hxSol⟩ := hsol
  have hU_ne : (auxiliaryLevelSet f C traj).Nonempty :=
    ⟨xSol, solutionSet_subset_auxiliaryLevelSet h hC_conv hxSol⟩
  obtain ⟨xBar, hxBar_stat, hxBar_lim⟩ :=
    tendsto_stationary_of_auxiliaryLevelSet_nonempty h hC_ne hC_closed hC_conv hf_diff
      hf_grad_cont hf_conv hA1 hnu_sum hη_nn hη_sum hD_grow hU_ne
  exact ⟨xBar, hxBar_stat.mem_solutionSet_of_convexOn hf_conv (hf_diff xBar), hxBar_lim⟩

/-- Specialization of `tendsto_solutionSet_of_solutionSet_nonempty` to Loewner-antitone metric
sequences `traj.D (k + 1) ≤ traj.D k`. -/
theorem tendsto_solutionSet_of_solutionSet_nonempty_of_antitone
    {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f)) (hf_conv : ConvexOn ℝ C f)
    (hA1 : ∀ k : ℕ, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
      (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))))
    (hnu_sum : Summable traj.nu) (hD_anti : ∀ k, traj.D (k + 1) ≤ traj.D k)
    (hsol : (solutionSet f C).Nonempty) :
    ∃ xStar ∈ solutionSet f C, Tendsto traj.x atTop (𝓝 xStar) := by
  exact tendsto_solutionSet_of_solutionSet_nonempty h hC_ne hC_closed hC_conv hf_diff hf_grad_cont
    hf_conv hA1 hnu_sum (fun _ ↦ le_rfl) summable_zero
    (fun k ↦ by simp only [add_zero, one_smul]; exact hD_anti k) hsol

end FullConvergence

end Papers.arxiv_2106_04786
