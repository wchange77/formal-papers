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

public import Papers.arxiv_2106_04786.Algorithm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Partial Asymptotic Convergence Analysis

Formalization of the general partial asymptotic convergence theory in Section 4
(`Sec:PartialConvRes`, lines 498–565) of O. P. Ferreira, M. V. Lemes, and L. F. Prudente,
*"On the inexact scaled gradient projection method"* (`arXiv:2106.04786v1`), proved under
standard Lean axioms:

- Non-monotone descent inequality (`le:fkvk`):
  $0 \le \delta_{k+1} [f(x^k) + \nu_k - f(x^{k+1})] \le
  (f(x^k) + \nu_k) - (f(x^{k+1}) + \nu_{k+1})$
  and antitonicity of $(f(x^k) + \nu_k)_{k \in \mathbb{N}}$.
- Partial convergence (`pr:statArm`): when $\nu_k \to 0$, an execution of Algorithm 2
  either stops in finitely many iterations at a stationary point or
  generates an infinite sequence $(x^k)_{k \in \mathbb{N}}$ whose cluster points are all
  stationary for minimizing $f$ over $C$ (without requiring bounded sublevel sets).
- Summability and vanishing of $\nu_k$ (`cr:fkvk`): when $\delta_{\min} > 0$ and $f$ is bounded
  below on $C$ (e.g. when $\Omega^* \neq \varnothing$), $\sum_{k=0}^\infty \nu_k < \infty$ and
  $\nu_k \to 0$.

## Main declarations

- `Papers.arxiv_2106_04786.InexProjSGPTrajectory.IsAlgRun.delta_mul_sub_le_sub_add_nu`,
  `Papers.arxiv_2106_04786.InexProjSGPTrajectory.IsAlgRun.antitone_obj_add_nu`.
- `Papers.arxiv_2106_04786.summable_nu_of_deltaMin_pos`,
  `Papers.arxiv_2106_04786.tendsto_nu_zero_of_deltaMin_pos`,
  `Papers.arxiv_2106_04786.summable_and_tendsto_nu_of_solutionSet_nonempty`.
- `Papers.arxiv_2106_04786.isStationaryPoint_of_mapClusterPt_of_tendsto_nu_zero`,
  `Papers.arxiv_2106_04786.partial_convergence_of_tendsto_nu_zero`,
  `Papers.arxiv_2106_04786.partial_convergence_finite_or_infinite`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 4:
  - Lemma 10 (`SGPMNonMon4Junho2021.tex:500–503`):
    `InexProjSGPTrajectory.IsAlgRun.delta_mul_sub_le_sub_add_nu`,
    `InexProjSGPTrajectory.IsAlgRun.antitone_obj_add_nu`.
  - Proposition 11 (`SGPMNonMon4Junho2021.tex:520–522`):
    `isStationaryPoint_of_mapClusterPt_of_tendsto_nu_zero`,
    `partial_convergence_of_tendsto_nu_zero`, `partial_convergence_finite_or_infinite`.
  - Corollary 12 (`SGPMNonMon4Junho2021.tex:561–563`): `summable_nu_of_deltaMin_pos`,
    `tendsto_nu_zero_of_deltaMin_pos`, `summable_and_tendsto_nu_of_solutionSet_nonempty`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### 1. Non-Monotone Lyapunov Decrease (`le:fkvk`) and Summability (`cr:fkvk`) -/

section DescentAndSummability

/-- Non-monotone descent inequality along an infinite inexact scaled gradient run:
$0 \le \delta_{k+1}[f(x^k) + \nu_k - f(x^{k+1})] \le
(f(x^k) + \nu_k) - (f(x^{k+1}) + \nu_{k+1})$. -/
theorem InexProjSGPTrajectory.IsAlgRun.delta_mul_sub_le_sub_add_nu
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (k : ℕ) :
    0 ≤ traj.delta (k + 1) * (f (traj.x k) + traj.nu k - f (traj.x (k + 1))) ∧
      traj.delta (k + 1) * (f (traj.x k) + traj.nu k - f (traj.x (k + 1))) ≤
        (f (traj.x k) + traj.nu k) - (f (traj.x (k + 1)) + traj.nu (k + 1)) := by
  have hgap := h.armijo_descent_gap_pos hC_ne hC_closed hC_conv k
  have hdiff_nn : 0 ≤ f (traj.x k) + traj.nu k - f (traj.x (k + 1)) := hgap.1.le.trans hgap.2
  have hdelta_nn : 0 ≤ traj.delta (k + 1) :=
    h.params_admissible.deltaMin_nonneg.trans (h.delta_bounds k).1
  refine ⟨mul_nonneg hdelta_nn hdiff_nn, ?_⟩
  linarith [h.nu_succ_le k]

/-- Antitonicity of the augmented objective sequence $k \mapsto f(x^k) + \nu_k$ along an
infinite inexact scaled gradient run. -/
theorem InexProjSGPTrajectory.IsAlgRun.antitone_obj_add_nu
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) :
    Antitone (fun k ↦ f (traj.x k) + traj.nu k) :=
  antitone_nat_of_succ_le fun k ↦ by
    linarith [h.delta_mul_sub_le_sub_add_nu hC_ne hC_closed hC_conv k]

/-- Summability of the non-monotonicity tolerances: if $\delta_{\min} > 0$ and $f$ is bounded
below on $C$, then $\sum_{k=0}^\infty \nu_k < \infty$. -/
theorem summable_nu_of_deltaMin_pos {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hdelta : 0 < p.deltaMin)
    (hbdd : BddBelow (f '' C)) :
    Summable traj.nu := by
  have hnu_succ_sum : Summable (fun k ↦ traj.nu (k + 1)) := by
    let c : ℝ :=
      (1 - p.deltaMin) / p.deltaMin * (f (traj.x 0) + traj.nu 0 - optimalValue f C)
    refine summable_of_sum_range_le (fun k ↦ h.nu_nonneg (k + 1)) (c := c) fun N ↦ ?_
    have hstep : ∀ k, traj.nu (k + 1) ≤ (1 - p.deltaMin) / p.deltaMin *
        ((f (traj.x k) + traj.nu k) - (f (traj.x (k + 1)) + traj.nu (k + 1))) := fun k ↦ by
      have hgap := h.armijo_descent_gap_pos hC_ne hC_closed hC_conv k
      have hdiff_nn : 0 ≤ f (traj.x k) + traj.nu k - f (traj.x (k + 1)) := hgap.1.le.trans hgap.2
      have hdb := h.delta_bounds k
      have hnu_k1 : traj.nu (k + 1) ≤
          (1 - p.deltaMin) * (f (traj.x k) + traj.nu k - f (traj.x (k + 1))) :=
        (h.nu_succ_le k).trans (mul_le_mul_of_nonneg_right (by linarith [hdb.1]) hdiff_nn)
      have hlyap := (h.delta_mul_sub_le_sub_add_nu hC_ne hC_closed hC_conv k).2
      have hdel_lo : p.deltaMin * (f (traj.x k) + traj.nu k - f (traj.x (k + 1))) ≤
          traj.delta (k + 1) * (f (traj.x k) + traj.nu k - f (traj.x (k + 1))) :=
        mul_le_mul_of_nonneg_right hdb.1 hdiff_nn
      rw [div_mul_eq_mul_div, le_div_iff₀ hdelta]
      nlinarith [h.params_admissible.deltaMin_lt_one]
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k
    have htel := Finset.sum_range_sub' (fun k ↦ f (traj.x k) + traj.nu k) N
    have hopt_le : optimalValue f C ≤ f (traj.x N) + traj.nu N := by
      linarith [optimalValue_le_of_mem hbdd (h.x_mem hC_conv N), h.nu_nonneg N]
    have hcoeff_nn : 0 ≤ (1 - p.deltaMin) / p.deltaMin :=
      div_nonneg (sub_nonneg.mpr h.params_admissible.deltaMin_lt_one.le) hdelta.le
    calc ∑ k ∈ Finset.range N, traj.nu (k + 1)
        ≤ (1 - p.deltaMin) / p.deltaMin * ∑ k ∈ Finset.range N,
            ((f (traj.x k) + traj.nu k) - (f (traj.x (k + 1)) + traj.nu (k + 1))) := by
          rw [Finset.mul_sum]; exact hsum_le
      _ = (1 - p.deltaMin) / p.deltaMin *
            ((f (traj.x 0) + traj.nu 0) - (f (traj.x N) + traj.nu N)) := by rw [htel]
      _ ≤ c := mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
  exact (summable_nat_add_iff 1).mp hnu_succ_sum

/-- Vanishing of the non-monotonicity tolerances: if $\delta_{\min} > 0$ and $f$ is bounded
below on $C$, then $\nu_k \to 0$ as $k \to \infty$. -/
theorem tendsto_nu_zero_of_deltaMin_pos {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hdelta : 0 < p.deltaMin)
    (hbdd : BddBelow (f '' C)) :
    Tendsto traj.nu atTop (𝓝 0) :=
  (summable_nu_of_deltaMin_pos h hC_ne hC_closed hC_conv hdelta hbdd).tendsto_atTop_zero

/-- Summability and vanishing of the non-monotonicity tolerances $\nu_k$ when
$\delta_{\min} > 0$ and the solution set of minimizing $f$ over $C$ is nonempty. -/
theorem summable_and_tendsto_nu_of_solutionSet_nonempty {traj : InexProjSGPTrajectory n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : InexProjSGPParameters} (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hdelta : 0 < p.deltaMin)
    (hsol : (solutionSet f C).Nonempty) :
    Summable traj.nu ∧ Tendsto traj.nu atTop (𝓝 0) :=
  let hbdd := bddBelow_image_of_solutionSet_nonempty hsol
  ⟨summable_nu_of_deltaMin_pos h hC_ne hC_closed hC_conv hdelta hbdd,
    tendsto_nu_zero_of_deltaMin_pos h hC_ne hC_closed hC_conv hdelta hbdd⟩

end DescentAndSummability

/-! ### 2. Partial Convergence to Stationary Points (`pr:statArm`) -/

section PartialConvergence

private lemma tendsto_of_antitone_subseq {a : ℕ → ℝ} {φ : ℕ → ℕ} (hanti : Antitone a)
    (hφ : StrictMono φ) {L : ℝ} (hlim : Tendsto (fun j ↦ a (φ j)) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  have hle_L : ∀ k : ℕ, L ≤ a k := fun k ↦ by
    have hev : ∀ᶠ j in atTop, a (φ j) ≤ a k := by
      filter_upwards [eventually_ge_atTop k] with j hj
      exact hanti (hj.trans (hφ.id_le j))
    exact le_of_tendsto hlim hev
  have hbdd : BddBelow (Set.range a) := ⟨L, by rintro _ ⟨k, rfl⟩; exact hle_L k⟩
  have hfull := tendsto_atTop_ciInf hanti hbdd
  rwa [tendsto_nhds_unique (hfull.comp hφ.tendsto_atTop) hlim] at hfull

private lemma continuous_toEuclideanLin_eval' (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin v) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp <| continuous_pi fun i ↦ ?_
  suffices ∀ s : Finset (Fin n),
      Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j ∈ s, M i j * v.ofLp j) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((continuous_id.matrix_elem i a).mul continuous_const).add ih

private lemma inv_toEuclideanLin_sub_eq {μ : ℝ} (hμ : 1 ≤ μ)
    {D₁ D₂ : Matrix (Fin n) (Fin n) ℝ} (hD₁ : D₁ ∈ scaledMatrixSet n μ)
    (hD₂ : D₂ ∈ scaledMatrixSet n μ) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    D₁⁻¹.toEuclideanLin v₁ - D₂⁻¹.toEuclideanLin v₂ =
      D₁⁻¹.toEuclideanLin (v₁ - v₂) +
        D₁⁻¹.toEuclideanLin ((D₂ - D₁).toEuclideanLin (D₂⁻¹.toEuclideanLin v₂)) := by
  have h1 := posDef_of_mem_scaledMatrixSet hμ hD₁
  have h2 := posDef_of_mem_scaledMatrixSet hμ hD₂
  have hmul1 : D₁⁻¹ * D₁ = 1 :=
    Matrix.nonsing_inv_mul D₁ ((Matrix.isUnit_iff_isUnit_det D₁).mp h1.isUnit)
  have hmul2 : D₂ * D₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D₂ ((Matrix.isUnit_iff_isUnit_det D₂).mp h2.isUnit)
  have hmat : D₁⁻¹ * (D₂ - D₁) * D₂⁻¹ = D₁⁻¹ - D₂⁻¹ := by
    calc D₁⁻¹ * (D₂ - D₁) * D₂⁻¹
        = D₁⁻¹ * (D₂ * D₂⁻¹) - (D₁⁻¹ * D₁) * D₂⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc D₁⁻¹ D₂ D₂⁻¹]
      _ = D₁⁻¹ - D₂⁻¹ := by rw [hmul2, hmul1, Matrix.mul_one, Matrix.one_mul]
  have hlin : D₁⁻¹.toEuclideanLin ((D₂ - D₁).toEuclideanLin (D₂⁻¹.toEuclideanLin v₂)) =
      (D₁⁻¹ - D₂⁻¹).toEuclideanLin v₂ := by
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply, hmat]
  rw [hlin, map_sub, map_sub]
  simp only [LinearMap.sub_apply]
  abel

private lemma norm_toEuclideanLin_le_mu {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖D.toEuclideanLin v‖ ≤ μ * ‖v‖ := by
  have hD_psd := (posDef_of_mem_scaledMatrixSet hμ hD).posSemidef
  have hDk_op : @Norm.norm (Matrix (Fin n) (Fin n) ℝ)
      Matrix.instL2OpNormedAddCommGroup.toNorm D ≤ μ := by
    open scoped Matrix.Norms.L2Operator in
    calc ‖D‖ ≤ ‖μ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
          Matrix.l2_opNorm_le_of_le hD_psd (mem_scaledMatrixSet_iff.mp hD).2
      _ = μ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hμ)]
      _ ≤ μ * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (zero_le_one.trans hμ)
      _ = μ := mul_one μ
  exact (Matrix.norm_toEuclideanLin_le D v).trans
    (mul_le_mul_of_nonneg_right hDk_op (norm_nonneg _))

private lemma tendsto_weightedNorm_sq {μ : ℝ} (hμ : 1 ≤ μ)
    {D : ℕ → Matrix (Fin n) (Fin n) ℝ} {DBar : Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ m, D m ∈ scaledMatrixSet n μ) (hD_lim : Tendsto D atTop (𝓝 DBar))
    {v : ℕ → EuclideanSpace ℝ (Fin n)} {vBar : EuclideanSpace ℝ (Fin n)}
    (hv_lim : Tendsto v atTop (𝓝 vBar)) :
    Tendsto (fun m ↦ Matrix.weightedNorm (D m) (v m) ^ 2) atTop
      (𝓝 (Matrix.weightedNorm DBar vBar ^ 2)) := by
  have hDBar : DBar ∈ scaledMatrixSet n μ :=
    (isClosed_scaledMatrixSet n μ).mem_of_tendsto hD_lim (Eventually.of_forall hD)
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hDBar
  have hlin_lim : Tendsto (fun m ↦ (D m).toEuclideanLin (v m)) atTop
      (𝓝 (DBar.toEuclideanLin vBar)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hbd : ∀ m, ‖(D m).toEuclideanLin (v m) - DBar.toEuclideanLin vBar‖ ≤
        μ * ‖v m - vBar‖ + ‖(D m - DBar).toEuclideanLin vBar‖ := fun m ↦ by
      have heq : (D m).toEuclideanLin (v m) - DBar.toEuclideanLin vBar =
          (D m).toEuclideanLin (v m - vBar) + (D m - DBar).toEuclideanLin vBar := by
        simp only [map_sub, LinearMap.sub_apply]; abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_toEuclideanLin_le_mu hμ (hD m) _) le_rfl)
    have h1 : Tendsto (fun m ↦ μ * ‖v m - vBar‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul μ
    have h2 : Tendsto (fun m ↦ ‖(D m - DBar).toEuclideanLin vBar‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun m ↦ D m - DBar) atTop (𝓝 0) := by
        simpa only [sub_self] using hD_lim.sub_const DBar
      have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin vBar = 0 := by simp
      have hlin := ((continuous_toEuclideanLin_eval' vBar).tendsto 0).comp hsub
      rw [h0] at hlin
      exact tendsto_zero_iff_norm_tendsto_zero.mp hlin
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa only [add_zero] using h1.add h2)
  have hsq_eq : ∀ m, Matrix.weightedNorm (D m) (v m) ^ 2 =
      ⟪v m, (D m).toEuclideanLin (v m)⟫_ℝ := fun m ↦
    Matrix.weightedNorm_sq_of_posSemidef (posDef_of_mem_scaledMatrixSet hμ (hD m)).posSemidef _
  simp_rw [hsq_eq, Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef]
  exact hv_lim.inner hlin_lim

private lemma exists_nonneg_norm_le_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {uBar : E} (hu : Tendsto u atTop (𝓝 uBar)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ‖u j‖ ≤ M := by
  have hlim : Tendsto (fun j ↦ ‖u j‖) atTop (𝓝 ‖uBar‖) :=
    continuous_norm.continuousAt.tendsto.comp hu
  obtain ⟨M, hM⟩ := hlim.isBoundedUnder_le
  rw [eventually_map, eventually_atTop] at hM
  obtain ⟨J, hJ⟩ := hM
  let S : Finset ℝ := insert (max 0 M) ((Finset.range J).image fun j ↦ ‖u j‖)
  refine ⟨S.max' (Finset.insert_nonempty _ _), ?_, fun j ↦ ?_⟩
  · exact (le_max_left 0 M).trans (Finset.le_max' S _ (Finset.mem_insert_self _ _))
  · by_cases hj : j < J
    · exact Finset.le_max' S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
    · exact (hJ j (not_lt.mp hj)).trans
        ((le_max_right 0 M).trans (Finset.le_max' S _ (Finset.mem_insert_self _ _)))

section SubseqHelpers

variable {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}

private lemma exists_closedBall_mem_w_subseq
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hf_grad_cont : Continuous (gradient f))
    {xBar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hφ_x : Tendsto (fun j ↦ traj.x (φ j)) atTop (𝓝 xBar)) :
    ∃ R : ℝ, ∀ j, traj.w (φ j) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  obtain ⟨G, hG_nn, hG_bd⟩ := exists_nonneg_norm_le_of_tendsto
    ((hf_grad_cont.tendsto xBar).comp hφ_x)
  obtain ⟨X, _, hX_bd⟩ := exists_nonneg_norm_le_of_tendsto hφ_x
  refine ⟨X + 2 * p.mu * p.alphaMax * p.mu * G, fun j ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  set k := φ j
  set zk := traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))
  have hmu1 : 1 ≤ p.mu := h.params_admissible.one_le_mu
  have hmu_nn : 0 ≤ p.mu := zero_le_one.trans hmu1
  have hproj_le := exactProj_weightedNorm_sq_le hmu1 (h.D_mem k) hC_ne hC_closed hC_conv zk
    (h.x_mem hC_conv k)
  have hwn_le : Matrix.weightedNorm (traj.D k) (traj.w k - zk) ^ 2 ≤
      Matrix.weightedNorm (traj.D k) (traj.x k - zk) ^ 2 := by
    nlinarith [(mem_inexactProjP_iff.mp (h.w_mem_inexactProjP k)).2, h.zeta_bounds k,
      (h.zeta_pos k).le]
  have hnorm_w_z : ‖traj.w k - zk‖ ≤ p.mu * ‖traj.x k - zk‖ := by
    have h1 := norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet hmu1 (h.D_mem k)
      (traj.w k - zk)
    have h2 := (weightedNorm_sq_bounds_of_mem_scaledMatrixSet hmu1 (h.D_mem k) (traj.x k - zk)).2
    have hsq : ‖traj.w k - zk‖ ^ 2 ≤ (p.mu * ‖traj.x k - zk‖) ^ 2 := by
      calc ‖traj.w k - zk‖ ^ 2
          ≤ p.mu * Matrix.weightedNorm (traj.D k) (traj.w k - zk) ^ 2 := h1
        _ ≤ p.mu * Matrix.weightedNorm (traj.D k) (traj.x k - zk) ^ 2 :=
            mul_le_mul_of_nonneg_left hwn_le hmu_nn
        _ ≤ p.mu * (p.mu * ‖traj.x k - zk‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hmu_nn
        _ = (p.mu * ‖traj.x k - zk‖) ^ 2 := by ring
    nlinarith [norm_nonneg (traj.w k - zk), mul_nonneg hmu_nn (norm_nonneg (traj.x k - zk))]
  have hxz_norm : ‖traj.x k - zk‖ ≤ p.alphaMax * p.mu * G := by
    have heq : traj.x k - zk =
        traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k)) := by
      simp only [zk]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (h.alpha_pos k).le]
    have hlin := norm_toEuclideanLin_le_mu hmu1 (inv_mem_scaledMatrixSet hmu1 (h.D_mem k))
      (gradient f (traj.x k))
    calc traj.alpha k * ‖(traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k))‖
        ≤ p.alphaMax * (p.mu * ‖gradient f (traj.x k)‖) :=
          mul_le_mul (h.alpha_bounds k).2 hlin (norm_nonneg _) h.params_admissible.alphaMax_pos.le
      _ ≤ p.alphaMax * (p.mu * G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG_bd j) hmu_nn)
            h.params_admissible.alphaMax_pos.le
      _ = p.alphaMax * p.mu * G := by ring
  have hw_tri : ‖traj.w k‖ ≤ ‖traj.w k - zk‖ + ‖traj.x k - zk‖ + ‖traj.x k‖ := by
    have hid : traj.w k = (traj.w k - zk) - (traj.x k - zk) + traj.x k := by abel
    exact (congrArg norm hid).le.trans
      ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
  have hprod_le : (p.mu + 1) * (p.alphaMax * p.mu * G) ≤ 2 * p.mu * p.alphaMax * p.mu * G := by
    have hnn : 0 ≤ p.alphaMax * p.mu * G :=
      mul_nonneg (mul_nonneg h.params_admissible.alphaMax_pos.le hmu_nn) hG_nn
    nlinarith
  have hstep_sum : ‖traj.w k - zk‖ + ‖traj.x k - zk‖ ≤ (p.mu + 1) * (p.alphaMax * p.mu * G) := by
    nlinarith
  linarith [hX_bd j]

private lemma exists_mvt_of_tau_lt_one
    (h : traj.IsAlgRun f C p) (hf_diff : Differentiable ℝ f) {k : ℕ} (hm : traj.tau k < 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ min 1 (traj.tau k / p.omegaLo) ∧
      p.sigma * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ <
        ⟪gradient f (traj.x k + s • (traj.w k - traj.x k)), traj.w k - traj.x k⟫_ℝ := by
  obtain ⟨hp1, hp2, hfail⟩ := h.tauPrev_le_div_of_lt_one hm
  let g : ℝ → ℝ := fun t ↦ f (traj.x k + (t * traj.tauPrev k) • (traj.w k - traj.x k))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (traj.tauPrev k * ⟪gradient f (traj.x k +
        (t * traj.tauPrev k) • (traj.w k - traj.x k)), traj.w k - traj.x k⟫_ℝ) t := fun t ↦ by
    have hsc : HasDerivAt (fun s : ℝ ↦ s * traj.tauPrev k) (traj.tauPrev k) t := by
      simpa using (hasDerivAt_id t).mul_const (traj.tauPrev k)
    have hline : HasDerivAt (fun s : ℝ ↦ traj.x k + (s * traj.tauPrev k) • (traj.w k - traj.x k))
        (traj.tauPrev k • (traj.w k - traj.x k)) t := by
      simpa using (hsc.smul_const (traj.w k - traj.x k)).const_add (traj.x k)
    simpa only [g, Function.comp_def, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_right] using (hf_diff _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  have hg_cont : ContinuousOn g (Icc 0 1) := fun t _ ↦
    (hg_deriv t).continuousAt.continuousWithinAt
  obtain ⟨xi, hxi, hslope⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one hg_cont
    (fun t _ ↦ hg_deriv t)
  have hg0 : g 0 = f (traj.x k) := by simp [g]
  have hg1 : g 1 = f (traj.x k + traj.tauPrev k • (traj.w k - traj.x k)) := by simp [g]
  rw [hg1, hg0, sub_zero, div_one] at hslope
  have hlt_mul : p.sigma * traj.tauPrev k * ⟪gradient f (traj.x k), traj.w k - traj.x k⟫_ℝ <
      traj.tauPrev k * ⟪gradient f (traj.x k +
        (xi * traj.tauPrev k) • (traj.w k - traj.x k)), traj.w k - traj.x k⟫_ℝ := by
    linarith [h.nu_nonneg k]
  exact ⟨xi * traj.tauPrev k, mul_nonneg hxi.1.le hp1.le,
    (mul_le_of_le_one_left hp1.le hxi.2.le).trans hp2, by nlinarith⟩

private lemma inner_gradient_sub_nonneg_of_tendsto_tau_zero
    (h : traj.IsAlgRun f C p) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f))
    {xBar wBar : EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℕ}
    (hψ_x : Tendsto (fun m ↦ traj.x (ψ m)) atTop (𝓝 xBar))
    (hψ_w : Tendsto (fun m ↦ traj.w (ψ m)) atTop (𝓝 wBar))
    (hψ_tau : Tendsto (fun m ↦ traj.tau (ψ m)) atTop (𝓝 0)) :
    0 ≤ ⟪gradient f xBar, wBar - xBar⟫_ℝ := by
  classical
  have hψ_inner :
      Tendsto (fun m ↦ ⟪gradient f (traj.x (ψ m)), traj.w (ψ m) - traj.x (ψ m)⟫_ℝ) atTop
        (𝓝 ⟪gradient f xBar, wBar - xBar⟫_ℝ) :=
    ((hf_grad_cont.tendsto xBar).comp hψ_x).inner (hψ_w.sub hψ_x)
  have hlt1 : ∀ᶠ m in atTop, traj.tau (ψ m) < 1 := (tendsto_order.mp hψ_tau).2 1 zero_lt_one
  have htau_hat_zero : Tendsto (fun m ↦ min 1 (traj.tau (ψ m) / p.omegaLo)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m ↦ traj.tau (ψ m) / p.omegaLo) atTop (𝓝 0) := by
      simpa only [zero_div] using hψ_tau.div_const p.omegaLo
    simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv
  let s : ℕ → ℝ := fun m ↦
    if hm : traj.tau (ψ m) < 1 then Classical.choose (exists_mvt_of_tau_lt_one h hf_diff hm)
    else 0
  have hs_nn : ∀ m, 0 ≤ s m := fun m ↦ by
    dsimp only [s]; split_ifs with hm
    · exact (Classical.choose_spec (exists_mvt_of_tau_lt_one h hf_diff hm)).1
    · exact le_rfl
  have hs_le : ∀ m, s m ≤ max 0 (min 1 (traj.tau (ψ m) / p.omegaLo)) := fun m ↦ by
    dsimp only [s]; split_ifs with hm
    · exact (Classical.choose_spec (exists_mvt_of_tau_lt_one h hf_diff hm)).2.1.trans
        (le_max_right _ _)
    · exact le_max_left _ _
  have hs_zero : Tendsto s atTop (𝓝 0) := squeeze_zero hs_nn hs_le
    (by simpa only [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max htau_hat_zero)
  have hc_lim : Tendsto (fun m ↦ traj.x (ψ m) + s m • (traj.w (ψ m) - traj.x (ψ m)))
      atTop (𝓝 xBar) := by
    simpa only [zero_smul, add_zero] using hψ_x.add (hs_zero.smul (hψ_w.sub hψ_x))
  have hrhs_lim :
      Tendsto (fun m ↦ ⟪gradient f (traj.x (ψ m) + s m • (traj.w (ψ m) - traj.x (ψ m))),
        traj.w (ψ m) - traj.x (ψ m)⟫_ℝ) atTop (𝓝 ⟪gradient f xBar, wBar - xBar⟫_ℝ) :=
    ((hf_grad_cont.tendsto xBar).comp hc_lim).inner (hψ_w.sub hψ_x)
  have hlhs_lim :
      Tendsto (fun m ↦ p.sigma * ⟪gradient f (traj.x (ψ m)), traj.w (ψ m) - traj.x (ψ m)⟫_ℝ)
        atTop (𝓝 (p.sigma * ⟪gradient f xBar, wBar - xBar⟫_ℝ)) :=
    tendsto_const_nhds.mul hψ_inner
  have hev_lt : ∀ᶠ m in atTop,
      p.sigma * ⟪gradient f (traj.x (ψ m)), traj.w (ψ m) - traj.x (ψ m)⟫_ℝ ≤
        ⟪gradient f (traj.x (ψ m) + s m • (traj.w (ψ m) - traj.x (ψ m))),
          traj.w (ψ m) - traj.x (ψ m)⟫_ℝ := by
    filter_upwards [hlt1] with m hm
    have heq : s m = Classical.choose (exists_mvt_of_tau_lt_one h hf_diff hm) := by simp [s, hm]
    exact heq ▸ (Classical.choose_spec (exists_mvt_of_tau_lt_one h hf_diff hm)).2.2.le
  have hsig_le := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev_lt
  nlinarith [h.params_admissible.sigma_lt_one]

private lemma mem_inexactProjP_of_subseq_tendsto
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hf_grad_cont : Continuous (gradient f))
    {xBar wBar : EuclideanSpace ℝ (Fin n)} {DBar : Matrix (Fin n) (Fin n) ℝ}
    {alphaBar zetaBar : ℝ} {ψ : ℕ → ℕ}
    (hDBar_mem : DBar ∈ scaledMatrixSet n p.mu)
    (hψ_x : Tendsto (fun m ↦ traj.x (ψ m)) atTop (𝓝 xBar))
    (hψ_D : Tendsto (fun m ↦ traj.D (ψ m)) atTop (𝓝 DBar))
    (hψ_alpha : Tendsto (fun m ↦ traj.alpha (ψ m)) atTop (𝓝 alphaBar))
    (hψ_zeta : Tendsto (fun m ↦ traj.zeta (ψ m)) atTop (𝓝 zetaBar))
    (hψ_w : Tendsto (fun m ↦ traj.w (ψ m)) atTop (𝓝 wBar)) :
    wBar ∈ inexactProjP C DBar zetaBar xBar
      (xBar - alphaBar • DBar⁻¹.toEuclideanLin (gradient f xBar)) := by
  have hmu1 := h.params_admissible.one_le_mu
  have hwBar_mem : wBar ∈ C :=
    hC_closed.mem_of_tendsto hψ_w (Eventually.of_forall fun m ↦ h.w_mem (ψ m))
  have hψ_grad : Tendsto (fun m ↦ gradient f (traj.x (ψ m))) atTop (𝓝 (gradient f xBar)) :=
    (hf_grad_cont.tendsto xBar).comp hψ_x
  let z : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    traj.x (ψ m) -
      traj.alpha (ψ m) • (traj.D (ψ m))⁻¹.toEuclideanLin (gradient f (traj.x (ψ m)))
  let zBar : EuclideanSpace ℝ (Fin n) := xBar - alphaBar • DBar⁻¹.toEuclideanLin (gradient f xBar)
  have hz_lim : Tendsto z atTop (𝓝 zBar) := by
    let vBar : EuclideanSpace ℝ (Fin n) := DBar⁻¹.toEuclideanLin (gradient f xBar)
    have hDinv_lim :
        Tendsto (fun m ↦ (traj.D (ψ m))⁻¹.toEuclideanLin (gradient f (traj.x (ψ m))))
          atTop (𝓝 vBar) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hbd : ∀ m, ‖(traj.D (ψ m))⁻¹.toEuclideanLin (gradient f (traj.x (ψ m))) - vBar‖ ≤
          p.mu * ‖gradient f (traj.x (ψ m)) - gradient f xBar‖ +
            p.mu * ‖(DBar - traj.D (ψ m)).toEuclideanLin vBar‖ := fun m ↦ by
        dsimp only [vBar]
        rw [inv_toEuclideanLin_sub_eq hmu1 (h.D_mem (ψ m)) hDBar_mem]
        have hinv := inv_mem_scaledMatrixSet hmu1 (h.D_mem (ψ m))
        exact (norm_add_le _ _).trans (add_le_add
          (norm_toEuclideanLin_le_mu hmu1 hinv _) (norm_toEuclideanLin_le_mu hmu1 hinv _))
      have hterm1 :
          Tendsto (fun m ↦ p.mu * ‖gradient f (traj.x (ψ m)) - gradient f xBar‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hψ_grad).const_mul p.mu
      have hterm2 :
          Tendsto (fun m ↦ p.mu * ‖(DBar - traj.D (ψ m)).toEuclideanLin vBar‖) atTop (𝓝 0) := by
        have hsub : Tendsto (fun m ↦ DBar - traj.D (ψ m)) atTop (𝓝 0) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := DBar)).sub hψ_D
        have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin vBar = 0 := by simp
        have hlin : Tendsto (fun m ↦ (DBar - traj.D (ψ m)).toEuclideanLin vBar) atTop (𝓝 0) := by
          simpa only [Function.comp_def, h0] using
            ((continuous_toEuclideanLin_eval' vBar).tendsto 0).comp hsub
        simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hlin).const_mul p.mu
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd
        (by simpa only [add_zero] using hterm1.add hterm2)
    exact hψ_x.sub (hψ_alpha.smul hDinv_lim)
  have hp_lim :
      Tendsto (fun m ↦ exactProj C (traj.D (ψ m)) (z m)) atTop (𝓝 (exactProj C DBar zBar)) :=
    tendsto_exactProj_of_tendsto hmu1 hC_ne hC_closed hC_conv (fun m ↦ h.D_mem (ψ m)) hψ_D hz_lim
  have hw_sq := tendsto_weightedNorm_sq hmu1 (fun m ↦ h.D_mem (ψ m)) hψ_D (hψ_w.sub hz_lim)
  have hp_sq := tendsto_weightedNorm_sq hmu1 (fun m ↦ h.D_mem (ψ m)) hψ_D (hp_lim.sub hz_lim)
  have hx_sq := tendsto_weightedNorm_sq hmu1 (fun m ↦ h.D_mem (ψ m)) hψ_D (hψ_x.sub hz_lim)
  have hrhs :
      Tendsto (fun m ↦
        traj.zeta (ψ m) *
          Matrix.weightedNorm (traj.D (ψ m)) (exactProj C (traj.D (ψ m)) (z m) - z m) ^ 2 +
          (1 - traj.zeta (ψ m)) * Matrix.weightedNorm (traj.D (ψ m)) (traj.x (ψ m) - z m) ^ 2)
        atTop
        (𝓝 (zetaBar * Matrix.weightedNorm DBar (exactProj C DBar zBar - zBar) ^ 2 +
          (1 - zetaBar) * Matrix.weightedNorm DBar (xBar - zBar) ^ 2)) :=
    (hψ_zeta.mul hp_sq).add ((tendsto_const_nhds.sub hψ_zeta).mul hx_sq)
  exact mem_inexactProjP_iff.mpr ⟨hwBar_mem, le_of_tendsto_of_tendsto hw_sq hrhs
    (Eventually.of_forall fun m ↦ (mem_inexactProjP_iff.mp (h.w_mem_inexactProjP (ψ m))).2)⟩

end SubseqHelpers

/-- Cluster-point stationarity for an infinite inexact scaled gradient trajectory: assuming
$\nu_k \to 0$, every cluster point of $(x^k)_{k \in \mathbb{N}}$ is stationary for minimizing
$f$ over $C$. -/
theorem isStationaryPoint_of_mapClusterPt_of_tendsto_nu_zero
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f))
    (hnu_zero : Tendsto traj.nu atTop (𝓝 0))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar_clust : MapClusterPt xBar atTop traj.x) :
    IsStationaryPoint f C xBar := by
  obtain ⟨φ, hφ_mono, hφ_x⟩ := hxBar_clust.tendsto_subseq
  have hxBar_mem : xBar ∈ C :=
    hC_closed.mem_of_tendsto hφ_x (Eventually.of_forall fun j ↦ h.x_mem hC_conv (φ j))
  have hfull_obj_add_nu : Tendsto (fun k ↦ f (traj.x k) + traj.nu k) atTop (𝓝 (f xBar)) := by
    have hf_sub : Tendsto (fun j ↦ f (traj.x (φ j))) atTop (𝓝 (f xBar)) :=
      (hf_diff.continuous.tendsto xBar).comp hφ_x
    have hnu_sub : Tendsto (fun j ↦ traj.nu (φ j)) atTop (𝓝 0) :=
      hnu_zero.comp hφ_mono.tendsto_atTop
    have hsub : Tendsto (fun j ↦ f (traj.x (φ j)) + traj.nu (φ j)) atTop (𝓝 (f xBar)) := by
      simpa only [add_zero] using hf_sub.add hnu_sub
    exact tendsto_of_antitone_subseq (h.antitone_obj_add_nu hC_ne hC_closed hC_conv) hφ_mono hsub
  have hfull_obj : Tendsto (fun k ↦ f (traj.x k)) atTop (𝓝 (f xBar)) := by
    simpa only [add_sub_cancel_right, sub_zero] using hfull_obj_add_nu.sub hnu_zero
  obtain ⟨R, hw_sub_bd⟩ := exists_closedBall_mem_w_subseq h hC_ne hC_closed hC_conv
    hf_grad_cont hφ_x
  let K : Set (Matrix (Fin n) (Fin n) ℝ × ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin n)) :=
    scaledMatrixSet n p.mu ×ˢ (Icc p.alphaMin p.alphaMax ×ˢ
      (Icc p.zetaMin 1 ×ˢ (Icc 0 1 ×ˢ Metric.closedBall 0 R)))
  have hK_cpt : IsCompact K :=
    (isCompact_scaledMatrixSet n h.params_admissible.one_le_mu).prod
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 R))))
  let seq : ℕ → Matrix (Fin n) (Fin n) ℝ × ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (traj.D (φ j), traj.alpha (φ j), traj.zeta (φ j), traj.tau (φ j), traj.w (φ j))
  have hseq_mem : ∀ j, seq j ∈ K := fun j ↦
    ⟨h.D_mem (φ j), h.alpha_bounds (φ j), h.zeta_bounds (φ j),
      ⟨(h.tau_pos (φ j)).le, h.tau_le_one (φ j)⟩, hw_sub_bd j⟩
  have _instFC : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨⟨DBar, alphaBar, zetaBar, tauBar, wBar⟩, hbar_mem, ρ, hρ_mono, hρ_lim⟩ :=
    hK_cpt.tendsto_subseq hseq_mem
  have hDBar_mem : DBar ∈ scaledMatrixSet n p.mu := hbar_mem.1
  have halphaBar_pos : 0 < alphaBar := h.params_admissible.alphaMin_pos.trans_le hbar_mem.2.1.1
  have hzetaBar_pos : 0 < zetaBar := h.params_admissible.zetaMin_pos.trans_le hbar_mem.2.2.1.1
  have htauBar_nn : 0 ≤ tauBar := hbar_mem.2.2.2.1.1
  let ψ : ℕ → ℕ := φ ∘ ρ
  have hψ_mono : StrictMono ψ := hφ_mono.comp hρ_mono
  have hψ_x : Tendsto (fun m ↦ traj.x (ψ m)) atTop (𝓝 xBar) := hφ_x.comp hρ_mono.tendsto_atTop
  have hψ_D : Tendsto (fun m ↦ traj.D (ψ m)) atTop (𝓝 DBar) :=
    (continuous_fst.tendsto _).comp hρ_lim
  have hψ_alpha : Tendsto (fun m ↦ traj.alpha (ψ m)) atTop (𝓝 alphaBar) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hρ_lim
  have hψ_zeta : Tendsto (fun m ↦ traj.zeta (ψ m)) atTop (𝓝 zetaBar) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hρ_lim
  have hψ_tau : Tendsto (fun m ↦ traj.tau (ψ m)) atTop (𝓝 tauBar) :=
    ((continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _).comp hρ_lim
  have hψ_w : Tendsto (fun m ↦ traj.w (ψ m)) atTop (𝓝 wBar) :=
    ((continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _).comp hρ_lim
  have hψ_inner :
      Tendsto (fun m ↦ ⟪gradient f (traj.x (ψ m)), traj.w (ψ m) - traj.x (ψ m)⟫_ℝ) atTop
        (𝓝 ⟪gradient f xBar, wBar - xBar⟫_ℝ) :=
    ((hf_grad_cont.tendsto xBar).comp hψ_x).inner (hψ_w.sub hψ_x)
  have hinner_nonneg : 0 ≤ ⟪gradient f xBar, wBar - xBar⟫_ℝ := by
    rcases htauBar_nn.eq_or_lt with htau0 | htau_pos
    · exact inner_gradient_sub_nonneg_of_tendsto_tau_zero h hf_diff hf_grad_cont hψ_x hψ_w
        (htau0 ▸ hψ_tau)
    · have hgap_lim :
          Tendsto (fun m ↦ -p.sigma * traj.tau (ψ m) *
            ⟪gradient f (traj.x (ψ m)), traj.w (ψ m) - traj.x (ψ m)⟫_ℝ) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ f (traj.x (ψ m)) + traj.nu (ψ m) - f (traj.x (ψ m + 1)))
            atTop (𝓝 (f xBar - f xBar)) :=
          (hfull_obj_add_nu.comp hψ_mono.tendsto_atTop).sub
            (hfull_obj.comp ((tendsto_add_atTop_nat 1).comp hψ_mono.tendsto_atTop))
        rw [sub_self] at h1
        exact squeeze_zero
          (fun m ↦ (h.armijo_descent_gap_pos hC_ne hC_closed hC_conv (ψ m)).1.le)
          (fun m ↦ (h.armijo_descent_gap_pos hC_ne hC_closed hC_conv (ψ m)).2) h1
      have hgap_lim' :
          Tendsto (fun m ↦ -p.sigma * traj.tau (ψ m) *
            ⟪gradient f (traj.x (ψ m)), traj.w (ψ m) - traj.x (ψ m)⟫_ℝ) atTop
            (𝓝 (-p.sigma * tauBar * ⟪gradient f xBar, wBar - xBar⟫_ℝ)) :=
        (tendsto_const_nhds.mul hψ_tau).mul hψ_inner
      have heq := tendsto_nhds_unique hgap_lim' hgap_lim
      have hprod_ne : -p.sigma * tauBar ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr h.params_admissible.sigma_pos.ne') htau_pos.ne'
      exact (eq_zero_of_ne_zero_of_mul_left_eq_zero hprod_ne heq).ge
  have hwBar_inex := mem_inexactProjP_of_subseq_tendsto h hC_ne hC_closed hC_conv hf_grad_cont
    hDBar_mem hψ_x hψ_D hψ_alpha hψ_zeta hψ_w
  exact isStationaryPoint_of_nonneg_inner_gradient h.params_admissible.one_le_mu hDBar_mem
    hC_ne hC_closed hC_conv hxBar_mem halphaBar_pos hzetaBar_pos hwBar_inex hinner_nonneg

/-- Universal cluster-point stationarity for an infinite inexact scaled gradient trajectory
with vanishing non-monotonicity tolerances $\nu_k \to 0$. -/
theorem partial_convergence_of_tendsto_nu_zero
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}
    (h : traj.IsAlgRun f C p) (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (gradient f))
    (hnu_zero : Tendsto traj.nu atTop (𝓝 0)) :
    ∀ xBar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xBar atTop traj.x → IsStationaryPoint f C xBar :=
  fun _ hxBar ↦ isStationaryPoint_of_mapClusterPt_of_tendsto_nu_zero h hC_ne hC_closed hC_conv
    hf_diff hf_grad_cont hnu_zero hxBar

/-- Partial asymptotic convergence under vanishing non-monotonicity tolerances $\nu_k \to 0$:
an execution either terminates finitely at a stationary point of minimizing $f$ over $C$, or
generates an infinite sequence whose cluster points are all stationary for minimizing $f$
over $C$. -/
theorem partial_convergence_finite_or_infinite
    {traj : InexProjSGPTrajectory n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : InexProjSGPParameters}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (gradient f))
    (hnu_zero : Tendsto traj.nu atTop (𝓝 0))
    (hrun : (∃ K : ℕ, traj.IsFiniteStop f C p K) ∨ traj.IsAlgRun f C p) :
    (∃ K : ℕ, traj.IsFiniteStop f C p K ∧ IsStationaryPoint f C (traj.x K)) ∨
      (traj.IsAlgRun f C p ∧
        ∀ xBar : EuclideanSpace ℝ (Fin n),
          MapClusterPt xBar atTop traj.x → IsStationaryPoint f C xBar) := by
  rcases hrun with ⟨K, hstop⟩ | hinf
  · exact Or.inl ⟨K, hstop, hstop.isStationaryPoint hC_ne hC_closed hC_conv⟩
  · exact Or.inr ⟨hinf, partial_convergence_of_tendsto_nu_zero hinf hC_ne hC_closed hC_conv
      hf_diff hf_grad_cont hnu_zero⟩

end PartialConvergence

end Papers.arxiv_2106_04786
