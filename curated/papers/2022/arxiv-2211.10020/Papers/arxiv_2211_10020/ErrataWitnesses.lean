module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliaokeawawa Cothren, Gianluca Bianchin,
   Sarah Dean, Emiliano Dall'Anese, "Perception-Based Sampled-Data Optimization of Dynamical
   Systems", arXiv:2211.10020 (v3), https://arxiv.org/abs/2211.10020. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10020.SampledTransient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Discrepancy Witnesses (`arXiv:2211.10020v3`)

This module proves genuine-carrier counterexamples under standard Lean axioms for the eight minor,
repairable mathematical discrepancies documented in `README.md#formalization-notes` for
Cothren, Bianchin, Dean, and Dall'Anese,
*Perception-Based Sampled-Data Optimization of Dynamical Systems* (`arXiv:2211.10020v3`,
`main-corrected-2.tex`).

## Main declarations

- `Papers.arxiv_2211_10020.erratum_thm1_literal_k_zero_counterexample`: Note 1
  (`main-corrected-2.tex:567, 889`) — homogeneous exponent `c_{M_1}^{k+1}` vs. `c_{M_1}^k` on a
  genuine sampled closed-loop plant satisfying Assumptions 1–5, Eq. (10), and
  `∀ j, ‖M_1^j‖₂ ≤ r_{M_1} c_{M_1}^j`.
- `Papers.arxiv_2211_10020.erratum_geometric_series_factor_counterexample`: Note 2
  (`main-corrected-2.tex:575, 865, 892–898`) — finite geometric-series factor
  `c_{M_1} / (1 + c_{M_1})` vs. `1 / (1 - c_{M_1})`.
- `Papers.arxiv_2211_10020.erratum_m1m2Bounds_unshifted_counterexample`: Note 3
  (`main-corrected-2.tex:870–882`) — unshifted Lyapunov comparability Eq. (28) on
  a genuine plant satisfying Assumptions 1 and 3.
- `Papers.arxiv_2211_10020.erratum_M1_schur_large_coupling_counterexample`: Note 4
  (`main-corrected-2.tex:827–831`) — Schur stability of `M_1` failing under Assumptions 1–5,
  `d_1 \le d_2`, `\tau > 0`, and Eq. (10) on a genuine linear plant.
- `Papers.arxiv_2211_10020.erratum_part1a_postUpdate_counterexample`: Note 5
  (`main-corrected-2.tex:709–713`) — post-update control-jump factor `c_w \ell_{h_u} \sqrt{d_1}` in
  Appendix A Part 1.a on a genuine linear plant satisfying Assumptions 1 and 3.
- `Papers.arxiv_2211_10020.erratum_compositeGrad_lipschitz_nonlinear_counterexample`: Note 6
  (`main-corrected-2.tex:408`) — composite gradient Lipschitz constant
  `\ell = \ell_u + \ell_{h_u}^2 \ell_x` failing for nonlinear `h_u(u) = \sin u` under Assumptions 1
  and 5.
- `Papers.arxiv_2211_10020.erratum_sigma_w_sqrt_dropped_counterexample`: Note 7
  (`main-corrected-2.tex:300, 567, 711, 814, 899`) — dropped square root in `\sigma_w(\bar w)` vs.
  `\sqrt{\sigma_w(\bar w)}` on a disturbed linear plant with quadratic `\sigma_w(r) = r^2`.
- `Papers.arxiv_2211_10020.erratum_M3_paper_vanishes_counterexample`: Note 8
  (`main-corrected-2.tex:544–547`) — printed `M_3` (`stabilityVectorM3Paper`) vanishing identically
  when `\ell_x = 0` or `\ell_{h_u} = 0` on a genuinely disturbed plant.
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_10020

section DiscrepancyWitnesses

/-- Helper: powers of `diag(0, 1 / 2)` equal `Matrix.single 1 1 ((1 / 2) ^ (j + 1))`. -/
private theorem pow_diag_zero_half (j : ℕ) :
    (stabilityMatrixM1 0 (1 / 2) 1 0 0 1) ^ (j + 1) =
      Matrix.single (1 : Fin 2) (1 : Fin 2) ((1 / 2 : ℝ) ^ (j + 1)) := by
  induction j with
  | zero =>
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [stabilityMatrixM1_def, Matrix.single]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, stabilityMatrixM1_def, Matrix.single, pow_succ]

/-- Helper: `‖M₁ ^ j‖₂ ≤ 1 * (1 / 2) ^ j` for all `j : ℕ` on `M₁ = diag(0, 1 / 2)`. -/
private theorem l2OpNorm_pow_diag_zero_half_le (j : ℕ) :
    Matrix.l2OpNorm ((stabilityMatrixM1 0 (1 / 2) 1 0 0 1) ^ j) ≤ 1 * (1 / 2 : ℝ) ^ j := by
  cases j with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, Matrix.l2OpNorm_one]
  | succ m =>
    rw [pow_diag_zero_half, Matrix.l2OpNorm_single, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]

/-- **Discrepancy witness 1**: in Theorem 1 (`\eqref{eq:transient_sampled}`,
`main-corrected-2.tex:567, 889`), on the genuine scalar linear plant `f(x, u, w) = -x` with
`h(u, w) = 0` (`\ell_{h_u} = \ell_{h_w} = 0`), `V(\tilde x, u, w) = \|\tilde x\|^2`
(`d_1 = d_2 = 1, d_3 = 2`), `\nabla\phi(u) = u`, `\nabla\psi(x) = 0`
(`\ell_u = 1, \ell_x = 0, \mu = 1, \ell = 1`), `U_c = [-1, 1]`, `W_c = \{0\}`,
`q = p = \hat p = \mathrm{id}` (`\bar\varepsilon = 0`), `\tau = \log 2` (`c_w = 1/2`),
`\eta = 1` (`c_P = 0`), `x_k = (1/2)^k`, `u_k = u_k^* = x_k^* = 0`, all of Assumptions 1–5,
`\eqref{eq:conditions_thm1}`, `IsSampledClosedLoopSequence`, and the Schur decay bound
`\|M_1^j\|_2 \le r_{M_1} c_{M_1}^j` (`r_{M_1} = 1 \ge 1`, `c_{M_1} = 1/2`) hold, yet at `k = 0`
the literal `c_{M_1}^{k+1}` bound fails (`1 \le 1/2`), whereas the repaired `c_{M_1}^k` bound
holds (`1 \le 1`). -/
theorem erratum_thm1_literal_k_zero_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ -x
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let V : ℝ → ℝ → ℝ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
    let U_c : Set ℝ := Metric.closedBall 0 1
    let W_c : Set ℝ := {0}
    let w : ℝ → ℝ := fun _ ↦ 0
    let grad_ϕ : ℝ → ℝ → ℝ := fun _ u ↦ u
    let grad_ψ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let H : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ 0
    let τ : ℝ := Real.log 2
    let η : ℝ := 1
    let x_seq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let u_seq : ℕ → ℝ := fun _ ↦ 0
    let x_star : ℕ → ℝ := fun _ ↦ 0
    let u_star : ℕ → ℝ := fun _ ↦ 0
    let M₁ := stabilityMatrixM1 (projGradContractionFactor η 1 1)
      (lyapunovDecayFactor 1 1 2 τ) η 0 0 1
    let m₁ : ℝ := min 1 (Real.sqrt 1)
    let m₂ : ℝ := max 1 (Real.sqrt 1)
    let r_M1 : ℝ := 1
    let c_M1 : ℝ := 1 / 2
    IsSteadyStateEquilibriumMap f univ univ univ h (fun _ ↦ 0) (fun _ ↦ 0) 0 0 ∧
      IsCompactDisturbanceSignal univ W_c w ∧
      IsPlantLyapunovFunction f univ univ univ h V 1 1 2 id ∧
      IsPerceptionObservationPair univ (id : ℝ → ℝ) id 0 ∧
      IsStronglyMonotoneCostPair univ U_c univ univ grad_ϕ grad_ψ H h 1 0 0 1 ∧
      SatisfiesThm1Conditions 1 1 2 1 (compositeLipschitzConst 1 0 0) τ η ∧
      IsSampledClosedLoopSequence f univ U_c univ id id grad_ϕ grad_ψ H τ η w
        x_seq u_seq x_seq ∧
      1 ≤ r_M1 ∧ c_M1 ∈ Ico (0 : ℝ) 1 ∧
      (∀ j : ℕ, Matrix.l2OpNorm (M₁ ^ j) ≤ r_M1 * c_M1 ^ j) ∧
      ¬ (‖sampledTrackingError x_seq x_star u_seq u_star 0‖ ≤
          (r_M1 * m₂ / m₁) * c_M1 ^ (0 + 1) *
            ‖sampledTrackingError x_seq x_star u_seq u_star 0‖) ∧
      (‖sampledTrackingError x_seq x_star u_seq u_star 0‖ ≤
          (r_M1 * m₂ / m₁) * c_M1 ^ 0 *
            ‖sampledTrackingError x_seq x_star u_seq u_star 0‖) := by
  intro f h V U_c W_c w grad_ϕ grad_ψ H τ η x_seq u_seq x_star u_star M₁ m₁ m₂ r_M1 c_M1
  have hτ_pos : 0 < τ := Real.log_pos one_lt_two
  have hcw : lyapunovDecayFactor 1 1 2 τ = 1 / 2 := by
    rw [lyapunovDecayFactor_apply]
    have hexp : -2 * τ / 2 = -Real.log 2 := by dsimp [τ]; ring
    rw [div_self one_ne_zero, Real.sqrt_one, mul_one, hexp, Real.exp_neg,
      Real.exp_log zero_lt_two]
    ring
  have hcP : projGradContractionFactor η 1 1 = 0 := by
    rw [projGradContractionFactor_apply]
    dsimp [η]
    norm_num
  have hM₁_eq : M₁ = stabilityMatrixM1 0 (1 / 2) 1 0 0 1 := by
    dsimp [M₁, η]
    rw [hcP, hcw]
  have hz0 : ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ = 1 := by
    have hsq : ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ ^ 2 = 1 := by
      rw [sampledTrackingError_def, WithLp.prod_norm_sq_eq_of_L2]
      simp [x_seq, x_star, u_seq, u_star]
    nlinarith [norm_nonneg (sampledTrackingError x_seq x_star u_seq u_star 0)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [isSteadyStateEquilibriumMap_iff]
    refine ⟨contDiff_const.contDiffOn, fun _ _ _ _ ↦ ⟨trivial, by simp [f, h]⟩,
      fun _ _ _ _ x _ hfx ↦ neg_eq_zero.mp hfx, fun _ _ _ _ ↦ by simp [h],
      (LipschitzWith.const 0).lipschitzOnWith, (LipschitzWith.const 0).lipschitzOnWith⟩
  · rw [isCompactDisturbanceSignal_iff]
    exact ⟨subset_univ _, isCompact_singleton, continuousOn_const, fun _ _ ↦ rfl⟩
  · rw [isPlantLyapunovFunction_iff]
    refine ⟨zero_lt_one, zero_lt_one, zero_lt_two, ODE.isClassK_id, ?_, ?_, ?_⟩
    · have hcont : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2) := contDiff_fst.pow 2
      simpa [V, h, Real.norm_eq_abs, sq_abs] using hcont.contDiffOn
    · intro x _ u _ _ _
      simp [V, h]
    · intro t₀ t₁ u x w_sig w' _ _ hx_cont _ _ hderiv
      refine ⟨?_, fun t ↦ -2 * ‖x t‖ ^ 2, ?_⟩
      · have hc : ContinuousOn (fun t ↦ x t ^ 2) (Icc t₀ t₁) := hx_cont.pow 2
        simpa [V, h, Real.norm_eq_abs, sq_abs] using hc
      · intro t ht
        have hxd : HasDerivAt x (-x t) t := by simpa [f] using (hderiv t ht).1
        have hsq : HasDerivAt (fun s ↦ x s ^ 2) (2 * x t ^ (2 - 1) * -x t) t := hxd.pow 2
        refine ⟨?_, ?_⟩
        · have heq : (fun s ↦ V (x s - h u (w_sig s)) u (w_sig s)) = fun s ↦ x s ^ 2 := by
            funext s
            simp [V, h, Real.norm_eq_abs, sq_abs]
          rw [heq]
          convert hsq using 1
          simp only [Real.norm_eq_abs, sq_abs]
          ring
        · simp only [V, h, sub_zero, id_eq]
          linarith [norm_nonneg (w' t)]
  · rw [isPerceptionObservationPair_iff]
    exact ⟨le_rfl, fun K _ hK ↦ by simpa using hK, fun _ _ ↦ by simp⟩
  · rw [isStronglyMonotoneCostPair_iff]
    refine ⟨zero_le_one, le_rfl, le_rfl, zero_lt_one,
      fun _ u₁ _ u₂ _ ↦ by simp [grad_ϕ],
      fun _ _ _ _ _ ↦ by simp [grad_ψ],
      ?_, subset_univ _, convex_closedBall 0 1, fun _ _ ↦ by simp [H]⟩
    intro t _ _
    rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
    intro u₁ _ u₂ _
    rw [trueCompositeGrad_apply, trueCompositeGrad_apply]
    simp [grad_ϕ, grad_ψ, H]
  · rw [satisfiesThm1Conditions_iff, compositeLipschitzConst_apply]
    refine ⟨?_, ?_⟩
    · simp only [div_self one_ne_zero, Real.log_one, mul_zero]
      exact hτ_pos
    · dsimp [η]
      constructor <;> norm_num
  · rw [isSampledClosedLoopSequence_iff]
    refine ⟨hτ_pos, zero_lt_one, Metric.mem_closedBall_self zero_le_one, ?_, fun _ ↦ rfl, ?_⟩
    · intro k
      rw [isIntervalPlantFlow_iff]
      refine ⟨fun s ↦ Real.exp (-s), ?_, ?_, (Real.continuous_exp.comp continuous_neg).continuousOn,
        fun _ _ ↦ ⟨trivial, trivial⟩, fun s _ ↦ ?_⟩
      · dsimp [x_seq, τ]
        rw [samplingTime_def]
        have h1 : -((k : ℝ) * Real.log 2) = (-Real.log 2) * (k : ℝ) := by ring
        rw [h1, Real.exp_mul, Real.exp_neg, Real.exp_log zero_lt_two, Real.rpow_natCast, one_div]
      · dsimp [x_seq, τ]
        rw [samplingTime_def]
        have h1 : -((k : ℝ) * Real.log 2 + Real.log 2) = (-Real.log 2) * ((k + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [h1, Real.exp_mul, Real.exp_neg, Real.exp_log zero_lt_two, Real.rpow_natCast, one_div]
      · simpa [f] using (hasDerivAt_neg s).exp
    · intro k
      dsimp [u_seq, η]
      rw [projectedGradStep_apply, sampledGradMap_apply]
      simp only [grad_ϕ, grad_ψ, H, map_zero, add_zero, smul_zero, sub_zero]
      exact (Optimization.metricProj_eq_self (Metric.mem_closedBall_self zero_le_one)).symm
  · intro j
    rw [hM₁_eq]
    exact l2OpNorm_pow_diag_zero_half_le j
  · rw [hz0]
    dsimp [r_M1, c_M1, m₁, m₂]
    norm_num
  · rw [hz0]
    dsimp [r_M1, c_M1, m₁, m₂]
    norm_num

/-- **Discrepancy witness 2**: in Appendix Part 2 (`\eqref{eq:MIN_5}`, line 844) and Theorem 1
(line 558), the printed geometric-series coefficient `c_{M_1} / (1 + c_{M_1})` is strictly smaller
than the finite geometric sum `\sum_{s=0}^{k-1} c_{M_1}^s` for every `c_{M_1} \in [0, 1)` and
`k \ge 1`, whereas `1 / (1 - c_{M_1})` is a valid upper bound. -/
theorem erratum_geometric_series_factor_counterexample {c_M1 : ℝ} (hc : c_M1 ∈ Ico 0 1) :
    ∀ k : ℕ, 1 ≤ k → ¬ (∑ j ∈ Finset.range k, c_M1 ^ j ≤ c_M1 / (1 + c_M1)) := by
  intro k hk hle
  have h1_le : (1 : ℝ) ≤ ∑ j ∈ Finset.range k, c_M1 ^ j := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    calc (1 : ℝ) = c_M1 ^ 0 := (pow_zero c_M1).symm
      _ ≤ ∑ j ∈ Finset.range k, c_M1 ^ j :=
          Finset.single_le_sum (fun j _ ↦ pow_nonneg hc.1 j) h0
  have hpos : 0 < 1 + c_M1 := by linarith [hc.1]
  have hlt : c_M1 / (1 + c_M1) < 1 := (div_lt_one hpos).mpr (by linarith)
  linarith

/-- Helper: Assumption 1 verification for the linear plant `f(x, u, w) = -(x - u)` with
`h(u, w) = u`. -/
private theorem isSteadyState_linear_sub_u :
    IsSteadyStateEquilibriumMap (fun x u _ : ℝ ↦ -(x - u)) univ univ univ (fun u _ ↦ u)
      id (fun _ ↦ 0) 1 0 := by
  rw [isSteadyStateEquilibriumMap_iff]
  refine ⟨contDiff_fst.contDiffOn, fun u _ w _ ↦ ⟨trivial, by simp⟩,
    fun u _ w _ x _ hfx ↦ sub_eq_zero.mp (neg_eq_zero.mp hfx), fun _ _ _ _ ↦ by simp,
    LipschitzWith.id.lipschitzOnWith, (LipschitzWith.const 0).lipschitzOnWith⟩

/-- Helper: Assumption 3 verification for the linear plant `f(x, u, w) = -(x - u)` with
`h(u, w) = u`, `V(\tilde x, u, w) = \|\tilde x\|^2`, `d_1 = d_2 = 1`, `d_3 = 2`, `\sigma_w = id`. -/
private theorem isPlantLyapunov_linear_sub_u :
    IsPlantLyapunovFunction (fun x u _ : ℝ ↦ -(x - u)) univ univ univ (fun u _ ↦ u)
      (fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2) 1 1 2 id := by
  rw [isPlantLyapunovFunction_iff]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_two, ODE.isClassK_id, ?_, ?_, ?_⟩
  · have hcont : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (p.1 - p.2.1) ^ 2) :=
      (contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).pow 2
    simpa [Real.norm_eq_abs, sq_abs] using hcont.contDiffOn
  · intro x _ u _ _ _
    simp
  · intro t₀ t₁ u x w w' _ _ hx_cont _ _ hderiv
    refine ⟨?_, fun t ↦ -2 * ‖x t - u‖ ^ 2, ?_⟩
    · have hc : ContinuousOn (fun t ↦ (x t - u) ^ 2) (Icc t₀ t₁) :=
        (hx_cont.sub continuousOn_const).pow 2
      simpa [Real.norm_eq_abs, sq_abs] using hc
    · intro t ht
      have hxd : HasDerivAt (fun s ↦ x s - u) (-(x t - u)) t := by
        simpa using (hderiv t ht).1.sub_const u
      have hsq : HasDerivAt (fun s ↦ (x s - u) ^ 2) (2 * (x t - u) ^ (2 - 1) * -(x t - u)) t :=
        hxd.pow 2
      refine ⟨?_, ?_⟩
      · have heq : (fun s ↦ ‖x s - u‖ ^ 2) = fun s ↦ (x s - u) ^ 2 := by
          funext s
          simp [Real.norm_eq_abs, sq_abs]
        rw [heq]
        convert hsq using 1
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      · simp only [id_eq]
        linarith [norm_nonneg (w' t)]

/-- **Discrepancy witness 3**: in `\eqref{eq:m1m2Bounds}` (`main-corrected-2.tex:870–882`), on the
genuine linear plant `f(x, u, w) = -(x - u)` with `h(u, w) = u` (`\ell_{h_u} = 1, \ell_{h_w} = 0`),
`V(\tilde x, u, w) = \|\tilde x\|^2` (`d_1 = d_2 = 1, d_3 = 2`), `x_k = u_k = 1`, `w_k = 0`, and
`u_k^* = x_k^* = 0`, Assumptions 1 and 3 hold and `W_k = 0`, yet
`m_1 \|z_k\| = \sqrt{2} > 1 = \|\omega_k\|`,
refuting the unshifted lower bound `m_1 \|z_k\| \le \|\omega_k\|` (`m_1 = \min\{1, \sqrt{d_1}\}`),
whereas the shifted bound `m1_m2_shifted_tracking_norm_bounds` holds. -/
theorem erratum_m1m2Bounds_unshifted_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun x u _ ↦ -(x - u)
    let h : ℝ → ℝ → ℝ := fun u _ ↦ u
    let V : ℝ → ℝ → ℝ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
    let x_seq : ℕ → ℝ := fun _ ↦ 1
    let u_seq : ℕ → ℝ := fun _ ↦ 1
    let x_star : ℕ → ℝ := fun _ ↦ 0
    let u_star : ℕ → ℝ := fun _ ↦ 0
    let m₁ : ℝ := min 1 (Real.sqrt 1)
    let W_0 : ℝ := Real.sqrt (V (x_seq 0 - h (u_seq 0) 0) (u_seq 0) 0)
    IsSteadyStateEquilibriumMap f univ univ univ h id (fun _ ↦ 0) 1 0 ∧
      IsPlantLyapunovFunction f univ univ univ h V 1 1 2 id ∧
      x_star 0 = h (u_star 0) 0 ∧
      ¬ (m₁ * ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ ≤
          ‖omegaVec (u_seq 0 - u_star 0) W_0‖) := by
  intro f h V x_seq u_seq x_star u_star m₁ W_0
  refine ⟨isSteadyState_linear_sub_u, isPlantLyapunov_linear_sub_u, rfl, ?_⟩
  · have hm₁ : m₁ = 1 := by dsimp [m₁]; norm_num
    have hW0 : W_0 = 0 := by simp [W_0, V, h, x_seq, u_seq]
    have hnorm_z : ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ ^ 2 = 2 := by
      rw [sampledTrackingError_def, WithLp.prod_norm_sq_eq_of_L2]
      simp [x_seq, x_star, u_seq, u_star]
      norm_num
    have hnorm_ω : ‖omegaVec (u_seq 0 - u_star 0) W_0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, omegaVec_zero, omegaVec_one, hW0]
      simp [u_seq, u_star]
    intro hle
    rw [hm₁, one_mul] at hle
    have hsq : ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ ^ 2 ≤
        ‖omegaVec (u_seq 0 - u_star 0) W_0‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith

/-- **Discrepancy witness 4**: in Appendix Part 2 (`main-corrected-2.tex:827–831`), the conditions
`\eqref{eq:conditions_thm1}` (`\tau > \frac{1}{d_3}\log(d_2 / d_1)` and
`\eta \in (0, 2\mu / \ell^2)`) together with Assumptions 1–5, `d_1 \le d_2`, and `\tau > 0` do
not by themselves imply Schur stability of `M_1`: on the genuine linear plant
`f(x, u, w) = -(x - u)` with `h(u, w) = u` (`\ell_{h_u} = 1, \ell_{h_w} = 0`),
`V(\tilde x, u, w) = \|\tilde x\|^2` (`d_1 = d_2 = 1, d_3 = 2`), `\nabla\phi = 0`,
`\nabla\psi(x) = x` (`\ell_u = 0, \ell_x = 1, \mu = \ell = 1`), `\tau = \log(10 / 9) > 0`
(`c_w = 9 / 10`), and `\eta = 1` (`c_P = 0`), all of Assumptions 1–5, `d_1 \le d_2`, `\tau > 0`,
and `\eqref{eq:conditions_thm1}` hold, yet
`1 + \det(M_1) = 19 / 100 < 171 / 100 = \mathrm{tr}(M_1)`. -/
theorem erratum_M1_schur_large_coupling_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun x u _ ↦ -(x - u)
    let h : ℝ → ℝ → ℝ := fun u _ ↦ u
    let V : ℝ → ℝ → ℝ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
    let U_c : Set ℝ := Metric.closedBall 0 1
    let W_c : Set ℝ := {0}
    let w : ℝ → ℝ := fun _ ↦ 0
    let grad_ϕ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let grad_ψ : ℝ → ℝ → ℝ := fun _ x ↦ x
    let H : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let d₁ : ℝ := 1
    let d₂ : ℝ := 1
    let d₃ : ℝ := 2
    let ℓ_u : ℝ := 0
    let ℓ_x : ℝ := 1
    let ℓ_hu : ℝ := 1
    let μ : ℝ := 1
    let ℓ : ℝ := compositeLipschitzConst ℓ_u ℓ_hu ℓ_x
    let τ : ℝ := Real.log (10 / 9)
    let η : ℝ := 1
    let M₁ := stabilityMatrixM1 (projGradContractionFactor η μ ℓ)
      (lyapunovDecayFactor d₁ d₂ d₃ τ) η ℓ_x ℓ_hu d₁
    IsSteadyStateEquilibriumMap f univ univ univ h id (fun _ ↦ 0) 1 0 ∧
      IsCompactDisturbanceSignal univ W_c w ∧
      IsPlantLyapunovFunction f univ univ univ h V d₁ d₂ d₃ id ∧
      IsPerceptionObservationPair univ (id : ℝ → ℝ) id 0 ∧
      IsStronglyMonotoneCostPair univ U_c univ univ grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ ∧
      (∀ u : ℝ, HasFDerivAt (fun u' ↦ h u' 0) (H u) u) ∧
      0 < d₁ ∧ d₁ ≤ d₂ ∧ 0 < d₃ ∧ 0 < τ ∧ 0 < μ ∧ μ ≤ ℓ ∧
      SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η ∧
      1 + M₁.det < M₁.trace := by
  intro f h V U_c W_c w grad_ϕ grad_ψ H d₁ d₂ d₃ ℓ_u ℓ_x ℓ_hu μ ℓ τ η M₁
  have hτ_pos : 0 < τ := Real.log_pos (by norm_num)
  have hℓ : ℓ = 1 := by
    dsimp [ℓ, ℓ_u, ℓ_hu, ℓ_x]
    rw [compositeLipschitzConst_apply]
    norm_num
  refine ⟨isSteadyState_linear_sub_u, ?_, isPlantLyapunov_linear_sub_u, ?_, ?_, ?_,
    zero_lt_one, le_rfl, zero_lt_two, hτ_pos, zero_lt_one, by rw [hℓ], ?_, ?_⟩
  · rw [isCompactDisturbanceSignal_iff]
    exact ⟨subset_univ _, isCompact_singleton, continuousOn_const, fun _ _ ↦ rfl⟩
  · rw [isPerceptionObservationPair_iff]
    exact ⟨le_rfl, fun K _ hK ↦ by simpa using hK, fun _ _ ↦ by simp⟩
  · rw [isStronglyMonotoneCostPair_iff]
    refine ⟨le_rfl, zero_le_one, zero_le_one, zero_lt_one,
      fun _ _ _ _ _ ↦ by simp [grad_ϕ, ℓ_u],
      fun _ x₁ _ x₂ _ ↦ by simp [grad_ψ, ℓ_x],
      ?_, subset_univ _, convex_closedBall 0 1,
      fun _ _ ↦ by simp [H, ℓ_hu]⟩
    intro t _ _
    rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
    intro u₁ _ u₂ _
    rw [trueCompositeGrad_apply, trueCompositeGrad_apply]
    have hadj : ∀ y : ℝ, ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ) y = y := by
      intro y
      have h1 := ContinuousLinearMap.adjoint_inner_left (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) y
      simpa using h1
    simp [grad_ϕ, grad_ψ, H, h, hadj, μ]
  · intro u
    dsimp [h, H]
    exact hasFDerivAt_id u
  · rw [satisfiesThm1Conditions_iff, hℓ]
    refine ⟨?_, ?_⟩
    · simp only [d₁, d₂, div_self one_ne_zero, Real.log_one, mul_zero]
      exact hτ_pos
    · dsimp [η, μ]
      constructor <;> norm_num
  · have h_cw : lyapunovDecayFactor d₁ d₂ d₃ τ = 9 / 10 := by
      rw [lyapunovDecayFactor_apply]
      have hexp : -d₃ * τ / 2 = -Real.log (10 / 9) := by dsimp [d₃, τ]; ring
      rw [show d₂ / d₁ = 1 by dsimp [d₁, d₂]; norm_num, Real.sqrt_one, mul_one, hexp,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10 / 9)]
      norm_num
    have h_cp : projGradContractionFactor η μ ℓ = 0 := by
      rw [projGradContractionFactor_apply, hℓ]
      dsimp [η, μ]
      norm_num
    dsimp [M₁]
    rw [trace_stabilityMatrixM1, det_stabilityMatrixM1 zero_lt_one, h_cw, h_cp]
    dsimp [η, ℓ_x, ℓ_hu]
    norm_num

/-- **Discrepancy witness 5**: in Appendix Part 1.a (`main-corrected-2.tex`, lines 709–713), for the
post-update Lyapunov value `W_k := \sqrt{V(x_k - h(u_k, w_k), u_k, w_k)}` along the linear plant
`f(x, u, w) = -(x - u)` with `h(u, w) = u` (`\ell_{h_u} = 1`), `V(\tilde x, u, w) = \|\tilde x\|^2`
(`d_1 = d_2 = 1, d_3 = 2`), `\tau = \log 2` (`c_w = 1/2`), `w \equiv 0`, `x_0 = u_0 = 0`,
`x_1 = 0`, and `u_1 = 1`, Assumptions 1 and 3 and `IsIntervalPlantFlow` all hold, yet the literal
inequality `W_1 \le c_w W_0 + c_w \ell_{h_u} \sqrt{d_1} \|u_1 - u_0\| + \sqrt{\tau} \sigma_w'(0)`
fails (`1 \le 1/2`), whereas the repaired bound `part1a_postUpdate_lyapunov_decay_le` holds. -/
theorem erratum_part1a_postUpdate_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun x u _ ↦ -(x - u)
    let h : ℝ → ℝ → ℝ := fun u _ ↦ u
    let V : ℝ → ℝ → ℝ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
    let τ : ℝ := Real.log 2
    IsSteadyStateEquilibriumMap f univ univ univ h id (fun _ ↦ 0) 1 0 ∧
      IsPlantLyapunovFunction f univ univ univ h V 1 1 2 id ∧
      IsIntervalPlantFlow f univ univ τ 0 0 0 (fun _ ↦ 0) 0 ∧
      ¬ (Real.sqrt (V ((0 : ℝ) - h 1 0) 1 0) ≤
        lyapunovDecayFactor 1 1 2 τ * Real.sqrt (V ((0 : ℝ) - h 0 0) 0 0) +
          lyapunovDecayFactor 1 1 2 τ * 1 * Real.sqrt 1 * ‖(1 : ℝ) - 0‖ +
          Real.sqrt τ * Real.sqrt (id 0)) := by
  intro f h V τ
  refine ⟨isSteadyState_linear_sub_u, isPlantLyapunov_linear_sub_u, ?_, ?_⟩
  · rw [isIntervalPlantFlow_iff]
    refine ⟨fun _ ↦ 0, rfl, rfl, continuousOn_const, fun _ _ ↦ ⟨trivial, trivial⟩, fun t _ ↦ ?_⟩
    simpa [f] using hasDerivAt_const t (0 : ℝ)
  · have h_cw : lyapunovDecayFactor 1 1 2 τ = 1 / 2 := by
      rw [lyapunovDecayFactor_apply]
      have hexp : -2 * τ / 2 = -Real.log 2 := by dsimp [τ]; ring
      rw [div_self one_ne_zero, Real.sqrt_one, mul_one, hexp, Real.exp_neg,
        Real.exp_log zero_lt_two]
      ring
    simp only [V, h, id_eq, sub_self, sub_zero, zero_sub, norm_neg, norm_one, norm_zero,
      one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_one,
      Real.sqrt_zero, mul_zero, add_zero, h_cw]
    norm_num

/-- Helper: the adjoint of `c • id` on `ℝ` acts by multiplication by `c`. -/
private theorem adjoint_smul_id_apply (c y : ℝ) :
    ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℝ ℝ) y = c * y := by
  have h := ContinuousLinearMap.adjoint_inner_left (c • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) y
  simpa [mul_comm] using h

/-- **Discrepancy witness 6**: at `main-corrected-2.tex:408`, the paper asserts that Assumptions 1
and 5 alone imply `u \mapsto \nabla\phi(u, t) + \partial_u h(u, w)^\top \nabla\psi(h(u, w), t)` is
`\ell`-Lipschitz with `\ell := \ell_u + \ell_{h_u}^2 \ell_x`. On the nonlinear plant
`f(x, u, w) = -(x - \sin u)` with `h(u, w) = \sin u` (`\ell_{h_u} = 1, \ell_{h_w} = 0`), exact
Jacobian `H(u) = \cos u \cdot \mathrm{id}`, `\nabla\phi(t, u) = 10 u` (`\ell_u = 10`), and
`\nabla\psi(t, x) = -2` (`\ell_x = 0`), Assumptions 1 and 5 hold with `\mu = 8` and
`\ell = 10 + 1^2 \cdot 0 = 10`, yet at `u_1 = \pi, u_2 = 0` the composite gradient changes by
`10\pi + 4 > 10\pi = \ell |u_1 - u_2|`. -/
theorem erratum_compositeGrad_lipschitz_nonlinear_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun x u _ ↦ -(x - Real.sin u)
    let h : ℝ → ℝ → ℝ := fun u _ ↦ Real.sin u
    let H : ℝ → (ℝ →L[ℝ] ℝ) := fun u ↦ Real.cos u • ContinuousLinearMap.id ℝ ℝ
    let grad_ϕ : ℝ → ℝ → ℝ := fun _ u ↦ 10 * u
    let grad_ψ : ℝ → ℝ → ℝ := fun _ _ ↦ -2
    IsSteadyStateEquilibriumMap f univ univ univ h Real.sin (fun _ ↦ 0) 1 0 ∧
      (∀ u : ℝ, HasFDerivAt (fun u' ↦ h u' 0) (H u) u) ∧
      IsStronglyMonotoneCostPair univ univ univ univ grad_ϕ grad_ψ H h 10 0 1 8 ∧
      ¬ (‖trueCompositeGrad grad_ϕ grad_ψ H h 0 0 Real.pi -
            trueCompositeGrad grad_ϕ grad_ψ H h 0 0 0‖ ≤
          compositeLipschitzConst 10 1 0 * ‖Real.pi - (0 : ℝ)‖) := by
  intro f h H grad_ϕ grad_ψ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSteadyStateEquilibriumMap_iff]
    refine ⟨(Real.contDiff_sin.comp contDiff_fst).contDiffOn,
      fun u _ _ _ ↦ ⟨trivial, by simp [f, h]⟩,
      fun u _ _ _ x _ hfx ↦ sub_eq_zero.mp (neg_eq_zero.mp hfx),
      fun _ _ _ _ ↦ by simp [h],
      Real.lipschitzWith_sin.lipschitzOnWith, (LipschitzWith.const 0).lipschitzOnWith⟩
  · intro u
    have hd : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
    have hfd := hd.hasFDerivAt
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ (Real.cos u) = H u := by
      ext
      simp [H]
    rwa [hlin] at hfd
  · rw [isStronglyMonotoneCostPair_iff]
    refine ⟨by norm_num, le_rfl, zero_le_one, by norm_num, ?_, ?_, ?_,
      subset_univ _, convex_univ, ?_⟩
    · intro _ u₁ _ u₂ _
      dsimp [grad_ϕ]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    · intro _ _ _ _ _
      simp [grad_ψ]
    · intro _ _ _
      rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
      intro u₁ _ u₂ _
      rw [trueCompositeGrad_apply, trueCompositeGrad_apply]
      dsimp [grad_ϕ, grad_ψ, H]
      rw [adjoint_smul_id_apply, adjoint_smul_id_apply]
      have hcos : |Real.cos u₁ - Real.cos u₂| ≤ |u₁ - u₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul u₁ u₂
      have hprod : |(Real.cos u₁ - Real.cos u₂) * (u₁ - u₂)| ≤ (u₁ - u₂) ^ 2 := by
        rw [abs_mul, ← sq_abs]
        nlinarith [abs_nonneg (u₁ - u₂)]
      have hbound : (Real.cos u₁ - Real.cos u₂) * (u₁ - u₂) ≤ (u₁ - u₂) ^ 2 :=
        (abs_le.mp hprod).2
      simp only [conj_trivial, sq_abs]
      nlinarith
    · intro u _
      dsimp [H]
      calc ‖Real.cos u • ContinuousLinearMap.id ℝ ℝ‖
          = ‖Real.cos u‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
        _ ≤ 1 * 1 := mul_le_mul (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one u)
            ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · rw [trueCompositeGrad_apply, trueCompositeGrad_apply, compositeLipschitzConst_apply]
    dsimp [grad_ϕ, grad_ψ, H]
    rw [adjoint_smul_id_apply, adjoint_smul_id_apply, Real.cos_pi, Real.cos_zero]
    simp only [mul_zero, sub_zero]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlhs : |10 * Real.pi + -1 * -2 - (0 + 1 * -2)| = 10 * Real.pi + 4 := by
      rw [abs_of_pos (by linarith)]
      ring
    rw [hlhs, abs_of_pos hpi]
    linarith

/-- Helper: quadratic Lyapunov verification on the disturbed plant `f(x, u, w) = -(x - w)` with
`h(u, w) = w`, `V(\tilde x, u, w) = \|\tilde x\|^2`, `d_1 = d_2 = d_3 = 1`,
and `\sigma_w(r) = r^2`. -/
private theorem isPlantLyapunov_disturbed_quadratic :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ w ↦ -(x - w)
    let h : ℝ → ℝ → ℝ := fun _ w ↦ w
    let V : ℝ → ℝ → ℝ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
    IsPlantLyapunovFunction f univ univ univ h V 1 1 1 (fun r ↦ r ^ 2) := by
  intro f h V
  rw [isPlantLyapunovFunction_iff]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, ODE.isClassK_pow two_ne_zero, ?_, ?_, ?_⟩
  · have hcont : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (p.1 - p.2.2) ^ 2) :=
      (contDiff_fst.sub (contDiff_snd.comp contDiff_snd)).pow 2
    simpa [V, h, Real.norm_eq_abs, sq_abs] using hcont.contDiffOn
  · intro x _ _ _ w _
    simp [V, h]
  · intro t₀ t₁ u x w w' _ _ hx_cont hw_cont _ hderiv
    refine ⟨?_, fun t ↦ 2 * (x t - w t) * (-(x t - w t) - w' t), ?_⟩
    · have hc : ContinuousOn (fun t ↦ (x t - w t) ^ 2) (Icc t₀ t₁) := (hx_cont.sub hw_cont).pow 2
      simpa [V, h, Real.norm_eq_abs, sq_abs] using hc
    · intro t ht
      have hxd : HasDerivAt (fun s ↦ x s - w s) (-(x t - w t) - w' t) t :=
        (hderiv t ht).1.sub (hderiv t ht).2
      have hsq : HasDerivAt (fun s ↦ (x s - w s) ^ 2)
          (2 * (x t - w t) ^ (2 - 1) * (-(x t - w t) - w' t)) t := hxd.pow 2
      refine ⟨?_, ?_⟩
      · have heq : (fun s ↦ V (x s - h u (w s)) u (w s)) = fun s ↦ (x s - w s) ^ 2 := by
          funext s
          simp [V, h, Real.norm_eq_abs, sq_abs]
        rw [heq]
        convert hsq using 1
        ring
      · simp only [V, h, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ((x t - w t) + w' t)]

/-- **Discrepancy witness 7**: in Section 2.1 (`main-corrected-2.tex:300`) and Theorem 1
(`\eqref{eq:transient_sampled}`, `main-corrected-2.tex:567, 899`), the disturbance term is printed
with `\sigma_w(\bar w)` rather than `\sigma_w'(\bar w) = \sqrt{\sigma_w(\bar w)}`. On the
disturbed linear plant `f(x, u, w) = -(x - w)` with `h(u, w) = w`
(`\ell_{h_u} = 0, \ell_{h_w} = 1`),
`V(\tilde x, u, w) = \|\tilde x\|^2` (`d_1 = d_2 = d_3 = 1`), and `\sigma_w(r) = r^2`
(`ODE.IsClassK \sigma_w`), Assumptions 1 and 3 hold, yet for EVERY choice of constants
`k, a, \gamma > 0`, there exist `\varepsilon > 0`, a continuous disturbance `w` with
`\dot w \equiv \varepsilon` on `(0, 1)`, and an exact plant trajectory `x` starting at equilibrium
`x(0) = h(0, w(0))` such that
`\|x(1) - h(0, w(1))\| > k \|x(0) - h(0, w(0))\| e^{-a} + \gamma \sigma_w(\varepsilon)`,
showing that the un-square-rooted `\sigma_w(\bar w)` bound fails while `constant_input_iss_bound`
with `\sqrt{\sigma_w(\bar w)}` holds. -/
theorem erratum_sigma_w_sqrt_dropped_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ w ↦ -(x - w)
    let h : ℝ → ℝ → ℝ := fun _ w ↦ w
    let V : ℝ → ℝ → ℝ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
    let σ_w : ℝ → ℝ := fun r ↦ r ^ 2
    IsSteadyStateEquilibriumMap f univ univ univ h (fun _ ↦ 0) id 0 1 ∧
      IsPlantLyapunovFunction f univ univ univ h V 1 1 1 σ_w ∧
      ∀ k a γ : ℝ, 0 < k → 0 < a → 0 < γ →
        ∃ (ε : ℝ) (x w : ℝ → ℝ),
          0 < ε ∧
          IsCompactDisturbanceSignal univ (Icc 0 ε) w ∧
          ContinuousOn x (Icc 0 1) ∧
          x 0 = h 0 (w 0) ∧
          (∀ s ∈ Ioo (0 : ℝ) 1,
            HasDerivAt x (f (x s) 0 (w s)) s ∧ HasDerivAt w ε s) ∧
          ¬ (‖x 1 - h 0 (w 1)‖ ≤
              k * ‖x 0 - h 0 (w 0)‖ * Real.exp (-a * 1) + γ * σ_w ε) := by
  intro f h V σ_w
  refine ⟨?_, isPlantLyapunov_disturbed_quadratic, ?_⟩
  · rw [isSteadyStateEquilibriumMap_iff]
    refine ⟨contDiff_snd.contDiffOn, fun _ _ w _ ↦ ⟨trivial, by simp [f, h]⟩,
      fun _ _ w _ x _ hfx ↦ sub_eq_zero.mp (neg_eq_zero.mp hfx), fun _ _ _ _ ↦ by simp [h],
      (LipschitzWith.const 0).lipschitzOnWith, LipschitzWith.id.lipschitzOnWith⟩
  · intro k a γ _ _ hγ
    set ε : ℝ := min (1 / 2) (1 / (4 * γ))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hγε : γ * ε ≤ 1 / 4 := by
      have h1 : ε ≤ 1 / (4 * γ) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hγ)
      have h3 : γ * (1 / (4 * γ)) = 1 / 4 := by field_simp [ne_of_gt hγ]
      linarith
    refine ⟨ε, fun s ↦ ε * (s - 1 + Real.exp (-s)), fun s ↦ ε * min (max s 0) 1, hε_pos,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [isCompactDisturbanceSignal_iff]
      refine ⟨subset_univ _, isCompact_Icc, ?_, fun t _ ↦ ?_⟩
      · exact (continuous_const.mul ((continuous_id.max continuous_const).min
          continuous_const)).continuousOn
      · constructor
        · exact mul_nonneg (le_of_lt hε_pos) (le_min (le_max_right t 0) zero_le_one)
        · exact mul_le_of_le_one_right (le_of_lt hε_pos) (min_le_right _ 1)
    · exact (continuous_const.mul ((continuous_id.sub continuous_const).add
        (Real.continuous_exp.comp continuous_neg))).continuousOn
    · simp [h]
    · intro s hs
      have hmin : min (max s 0) 1 = s := by
        rw [max_eq_left (le_of_lt hs.1), min_eq_left (le_of_lt hs.2)]
      constructor
      · have hd1 : HasDerivAt (fun t : ℝ ↦ t - 1 + Real.exp (-t)) (1 + -Real.exp (-s)) s := by
          have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := (hasDerivAt_id s).sub_const 1
          have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
            simpa using (hasDerivAt_neg s).exp
          exact hsub.add hexp
        convert hd1.const_mul ε using 1
        simp only [f, hmin]
        ring
      · have hev : (fun t : ℝ ↦ ε * min (max t 0) 1) =ᶠ[𝓝 s] fun t : ℝ ↦ ε * t := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
          rw [max_eq_left (le_of_lt ht.1), min_eq_left (le_of_lt ht.2)]
        have hd : HasDerivAt (fun t : ℝ ↦ ε * t) ε s := by
          simpa using (hasDerivAt_id s).const_mul ε
        exact hd.congr_of_eventuallyEq hev
    · have hexp_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
        have h2 : (2 : ℝ) < Real.exp 1 := by
          have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
          linarith
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have h1 : ‖ε * (1 - 1 + Real.exp (-1)) - h 0 (ε * min (max 1 0) 1)‖ =
          ε * (1 - Real.exp (-1)) := by
        have hsub : ε * (1 - 1 + Real.exp (-1)) - h 0 (ε * min (max 1 0) 1) =
            -(ε * (1 - Real.exp (-1))) := by
          simp only [h, max_eq_left zero_le_one, min_self]
          ring
        rw [hsub, norm_neg, Real.norm_eq_abs, abs_of_pos (mul_pos hε_pos (by linarith))]
      have h0 : ‖ε * (0 - 1 + Real.exp (-0)) - h 0 (ε * min (max 0 0) 1)‖ = 0 := by
        simp [h]
      rw [h1, h0]
      dsimp [σ_w]
      have hmul : γ * ε ^ 2 ≤ (1 / 4) * ε := by nlinarith
      nlinarith

/-- **Discrepancy witness 8**: in Section 4 (`main-corrected-2.tex:544–547`), the printed
disturbance
sensitivity vector `M_3` (`stabilityVectorM3Paper`) vanishes identically whenever `\ell_x = 0` or
`\ell_{h_u} = 0`. On the disturbed linear plant `f(x, u, w) = -(x - w)` with `h(u, w) = w`
(`\ell_{h_u} = 0, \ell_{h_w} = 1`), `V(\tilde x, u, w) = \|\tilde x\|^2` (`d_1 = d_2 = d_3 = 1`,
`\sigma_w(r) = r^2`), `\nabla\phi(u) = u`, `\nabla\psi(x) = 0` (`\ell_u = 1, \ell_x = 0, \mu = 1,
\ell = 1`), `U_c = [-1, 1]`, `W_c = [0, 1]`, `w(s) = \min(\max(s, 0), 1)`,
`q = p = \hat p = \mathrm{id}`
(`\bar\varepsilon = 0`), `\tau = 1`, `\eta = 1`, `x_0 = 0`, `x_1 = e^{-1}`, and
`u_0 = u_1 = u_0^* = u_1^* = 0`, all of Assumptions 1–5, `\eqref{eq:conditions_thm1}`, and
`IsIntervalPlantFlow` hold with `\|z_0\| = 0`, `\Delta u^* = 0`, and `M_3^{\mathrm{paper}} = 0`,
yet `\|z_1\| = 1 - e^{-1} > 0`, refuting Theorem 1 with printed `M_3` for every `b \in \mathbb{R}`
(with or without `\sqrt{\cdot}` on `\sigma_w`). -/
theorem erratum_M3_paper_vanishes_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ w ↦ -(x - w)
    let h : ℝ → ℝ → ℝ := fun _ w ↦ w
    let V : ℝ → ℝ → ℝ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
    let σ_w : ℝ → ℝ := fun r ↦ r ^ 2
    let U_c : Set ℝ := Metric.closedBall 0 1
    let W_c : Set ℝ := Icc 0 1
    let w : ℝ → ℝ := fun s ↦ min (max s 0) 1
    let grad_ϕ : ℝ → ℝ → ℝ := fun _ u ↦ u
    let grad_ψ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let H : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ 0
    let τ : ℝ := 1
    let η : ℝ := 1
    let c_w : ℝ := lyapunovDecayFactor 1 1 1 τ
    let x_seq : ℕ → ℝ := fun k ↦ if k = 0 then 0 else Real.exp (-1)
    let u_seq : ℕ → ℝ := fun _ ↦ 0
    let u_star : ℕ → ℝ := fun _ ↦ 0
    let x_star : ℕ → ℝ := fun k ↦ h (u_star k) (w (samplingTime τ k))
    IsSteadyStateEquilibriumMap f univ univ univ h (fun _ ↦ 0) id 0 1 ∧
      IsCompactDisturbanceSignal univ W_c w ∧
      IsPlantLyapunovFunction f univ univ univ h V 1 1 1 σ_w ∧
      IsPerceptionObservationPair univ (id : ℝ → ℝ) id 0 ∧
      IsStronglyMonotoneCostPair univ U_c univ univ grad_ϕ grad_ψ H h 1 0 0 1 ∧
      SatisfiesThm1Conditions 1 1 1 1 (compositeLipschitzConst 1 0 0) τ η ∧
      IsIntervalPlantFlow f univ univ τ 0 (x_seq 0) (u_seq 0) w (x_seq 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt w 1 s) ∧
      ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ = 0 ∧
      stabilityVectorM3Paper c_w η 0 0 1 τ = 0 ∧
      ∀ b : ℝ,
        ¬ (‖sampledTrackingError x_seq x_star u_seq u_star 1‖ ≤
            b * ‖stabilityVectorM3Paper c_w η 0 0 1 τ‖ * Real.sqrt (σ_w 1)) := by
  intro f h V σ_w U_c W_c w grad_ϕ grad_ψ H τ η c_w x_seq u_seq u_star x_star
  refine ⟨?_, ?_, isPlantLyapunov_disturbed_quadratic, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSteadyStateEquilibriumMap_iff]
    refine ⟨contDiff_snd.contDiffOn, fun _ _ w₀ _ ↦ ⟨trivial, by simp [f, h]⟩,
      fun _ _ w₀ _ x _ hfx ↦ sub_eq_zero.mp (neg_eq_zero.mp hfx), fun _ _ _ _ ↦ by simp [h],
      (LipschitzWith.const 0).lipschitzOnWith, LipschitzWith.id.lipschitzOnWith⟩
  · rw [isCompactDisturbanceSignal_iff]
    refine ⟨subset_univ _, isCompact_Icc,
      ((continuous_id.max continuous_const).min continuous_const).continuousOn,
      fun t _ ↦ ⟨le_min (le_max_right t 0) zero_le_one, min_le_right _ 1⟩⟩
  · rw [isPerceptionObservationPair_iff]
    exact ⟨le_rfl, fun K _ hK ↦ by simpa using hK, fun _ _ ↦ by simp⟩
  · rw [isStronglyMonotoneCostPair_iff]
    refine ⟨zero_le_one, le_rfl, le_rfl, zero_lt_one,
      fun _ u₁ _ u₂ _ ↦ by simp [grad_ϕ],
      fun _ _ _ _ _ ↦ by simp [grad_ψ],
      ?_, subset_univ _, convex_closedBall 0 1, fun _ _ ↦ by simp [H]⟩
    intro t _ _
    rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
    intro u₁ _ u₂ _
    rw [trueCompositeGrad_apply, trueCompositeGrad_apply]
    simp [grad_ϕ, grad_ψ, H]
  · rw [satisfiesThm1Conditions_iff, compositeLipschitzConst_apply]
    refine ⟨?_, ?_⟩
    · simp only [div_self one_ne_zero, Real.log_one, mul_zero]
      exact zero_lt_one
    · dsimp [η]
      constructor <;> norm_num
  · rw [isIntervalPlantFlow_iff]
    refine ⟨fun s ↦ s - 1 + Real.exp (-s), ?_, ?_,
      ((continuous_id.sub continuous_const).add
        (Real.continuous_exp.comp continuous_neg)).continuousOn,
      fun _ _ ↦ ⟨trivial, trivial⟩, fun s hs ↦ ?_⟩
    · simp [x_seq]
    · simp [x_seq, τ]
    · have hmin : w s = s := by
        dsimp [w]
        rw [max_eq_left (le_of_lt hs.1), min_eq_left (le_of_lt (by simpa [τ] using hs.2))]
      have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      convert hsub.add hexp using 1
      simp only [f, hmin]
      ring
  · intro s hs
    have hev : w =ᶠ[𝓝 s] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      dsimp [w]
      rw [max_eq_left (le_of_lt ht.1), min_eq_left (le_of_lt ht.2)]
    exact (hasDerivAt_id s).congr_of_eventuallyEq hev
  · rw [sampledTrackingError_def]
    have hsq : ‖WithLp.toLp 2 (x_seq 0 - x_star 0, u_seq 0 - u_star 0)‖ ^ 2 = 0 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [x_seq, x_star, u_seq, u_star, h, w, samplingTime_def]
    nlinarith [norm_nonneg (WithLp.toLp 2 (x_seq 0 - x_star 0, u_seq 0 - u_star 0))]
  · ext i
    fin_cases i <;> simp [stabilityVectorM3Paper_def]
  · intro b
    have hM3 : stabilityVectorM3Paper c_w η 0 0 1 τ = 0 := by
      ext i
      fin_cases i <;> simp [stabilityVectorM3Paper_def]
    rw [hM3, norm_zero, mul_zero, zero_mul]
    have hpos : 0 < ‖sampledTrackingError x_seq x_star u_seq u_star 1‖ := by
      have hlt : Real.exp (-1 : ℝ) < 1 := by
        have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        rw [Real.exp_neg]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      have hx1 : x_seq 1 - x_star 1 = Real.exp (-1) - 1 := by
        simp [x_seq, x_star, h, w, τ, samplingTime_def]
      have hsq : 0 < ‖sampledTrackingError x_seq x_star u_seq u_star 1‖ ^ 2 := by
        rw [sampledTrackingError_def, WithLp.prod_norm_sq_eq_of_L2, hx1]
        have hu1 : u_seq 1 - u_star 1 = 0 := by simp [u_seq, u_star]
        rw [hu1]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, add_zero]
        have hne : Real.exp (-1 : ℝ) - 1 ≠ 0 := by linarith
        exact pow_pos (norm_pos_iff.mpr hne) 2
      nlinarith [norm_nonneg (sampledTrackingError x_seq x_star u_seq u_star 1)]
    linarith

end DiscrepancyWitnesses

end Papers.arxiv_2211_10020
