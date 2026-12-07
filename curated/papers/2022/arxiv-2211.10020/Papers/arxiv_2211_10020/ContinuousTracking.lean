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
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous-Time Sampled-Data Tracking Analysis and Autonomous Driving Example

This module formalizes Section 4 (Part 2, lines 586–624: continuous-time sampled-data tracking
error, inter-sample trajectory bounds, Theorem 2 `\label{thm:main-resultPerception}`, special
cases, and Remark 3) and Section 5 (`\label{S:numerical-example}`, lines 626–676: autonomous
driving unicycle kinematics, polar tracking error coordinates, stabilizing feedback controller,
obstacle-free polyhedral workspace, log-barrier waypoint cost, and concrete intended-domain joint
non-vacuity) of Cothren, Bianchin, Dean, and Dall'Anese,
*Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`, `main-corrected-2.tex`).

## Main declarations

- `Papers.arxiv_2211_10020.continuousTrackingError`,
  `Papers.arxiv_2211_10020.continuousTrackingError_samplingTime`,
  `Papers.arxiv_2211_10020.continuousTrackingError_eq_of_mem_Ico`,
  `Papers.arxiv_2211_10020.intersample_tracking_error_bound`,
  `Papers.arxiv_2211_10020.geometric_decay_le_continuous_exp`: continuous-time tracking error
  `z(t) = (x(t) - x^*(t), u(t) - u^*(t))` and inter-sample trajectory bounds (lines 587, 623).
- `Papers.arxiv_2211_10020.isClassK_sqrt_comp`,
  `Papers.arxiv_2211_10020.isClassKInf_add_linear`,
  `Papers.arxiv_2211_10020.thm2_continuous_perception_transient_bound`,
  `Papers.arxiv_2211_10020.thm2_subcase_exact_state_observation`,
  `Papers.arxiv_2211_10020.thm2_subcase_time_invariant_exact_observation`,
  `Papers.arxiv_2211_10020.thm2_remark_nn_uniform_approx_customization`: Theorem 2
  (`\label{thm:main-resultPerception}`, Eq. (12), `\eqref{eq:transient}`, lines 590–600),
  special cases (i) and (ii) (lines 605–606), and Remark 3 (lines 609–612).
- `Papers.arxiv_2211_10020.unicycleVectorField`,
  `Papers.arxiv_2211_10020.polarErrorVectorField`,
  `Papers.arxiv_2211_10020.unicycleStabilizingForwardVel`,
  `Papers.arxiv_2211_10020.unicycleStabilizingAngularVel`,
  `Papers.arxiv_2211_10020.closedLoopPolarErrorField`,
  `Papers.arxiv_2211_10020.polarErrorVectorField_stabilizing_eq`,
  `Papers.arxiv_2211_10020.polarLyapunov`,
  `Papers.arxiv_2211_10020.polarLyapunov_deriv_le_neg_two_kappa_cos_sq`: Section 5 unicycle
  kinematics, polar error coordinates, and stabilizing low-level controller Eq. (13)
  (`\eqref{eq:constants-for-uni-dynamics}`, lines 629–637).
- `Papers.arxiv_2211_10020.obstacleNormal`,
  `Papers.arxiv_2211_10020.freeWorkspace`,
  `Papers.arxiv_2211_10020.convex_freeWorkspace`,
  `Papers.arxiv_2211_10020.isClosed_freeWorkspace`,
  `Papers.arxiv_2211_10020.barrierWeight`,
  `Papers.arxiv_2211_10020.waypointBarrierCost`,
  `Papers.arxiv_2211_10020.waypointBarrierGrad`,
  `Papers.arxiv_2211_10020.isStronglyMonotoneOperatorOn_waypointBarrierGrad`,
  `Papers.arxiv_2211_10020.autonomous_driving_joint_nonvacuity`: Section 5 obstacle-free
  polyhedral workspace `\mathcal{F}_k(x_k)`, log-barrier waypoint-tracking objective `\psi_k(x)`
  (lines 639–649), and concrete 2D intended-domain joint non-vacuity theorem.

## Source correspondence

- `main-corrected-2.tex`, lines 586–676:
  Theorem 2 (`\label{thm:main-resultPerception}`), Eq. (12) (`\label{eq:transient}`),
  `\label{S:numerical-example}`, Eq. (13) (`\label{eq:constants-for-uni-dynamics}`).
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_10020

/-! ### Section 4 (Part 2): Continuous-Time Sampled-Data Tracking Bound (`\eqref{eq:transient}`) -/

section ContinuousTrackingAnalysis

variable {E_x E_u E_w E_z : Type*}
  [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

/-- Continuous-time tracking error vector
`z(t) := (x(t) - x^*(t), u(t) - u^*(t)) \in \mathrm{WithLp}\ 2\ (E_x \times E_u)`, where
`u(t) = u_k`, `u^*(t) = u^*_k`, and `x^*(t) = x^*_k` are piecewise-constant on each sampling
interval `[k \tau, (k + 1) \tau)` (`main-corrected-2.tex`, line 587). -/
noncomputable def continuousTrackingError (τ : ℝ)
    (x : ℝ → E_x) (x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u) (t : ℝ) :
    WithLp 2 (E_x × E_u) :=
  WithLp.toLp 2 (x t - zohControl τ x_star t, zohControl τ u_seq t - zohControl τ u_star t)

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
theorem continuousTrackingError_def (τ : ℝ)
    (x : ℝ → E_x) (x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u) (t : ℝ) :
    continuousTrackingError τ x x_star u_seq u_star t =
      WithLp.toLp 2
        (x t - zohControl τ x_star t, zohControl τ u_seq t - zohControl τ u_star t) := by
  rfl

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
@[simp] theorem norm_continuousTrackingError_sq (τ : ℝ)
    (x : ℝ → E_x) (x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u) (t : ℝ) :
    ‖continuousTrackingError τ x x_star u_seq u_star t‖ ^ 2 =
      ‖x t - zohControl τ x_star t‖ ^ 2 + ‖zohControl τ u_seq t - zohControl τ u_star t‖ ^ 2 := by
  simp [continuousTrackingError, WithLp.prod_norm_sq_eq_of_L2]

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- On the sampling interval `[k \tau, (k + 1) \tau)` with `\tau > 0`, the continuous-time tracking
error equals `(x(t) - x^*_k, u_k - u^*_k)` (`main-corrected-2.tex`, line 587). -/
theorem continuousTrackingError_eq_of_mem_Ico {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ → E_x) (x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :
    continuousTrackingError τ x x_star u_seq u_star t =
      WithLp.toLp 2 (x t - x_star k, u_seq k - u_star k) := by
  rw [continuousTrackingError_def, zohControl_eq_of_mem_Ico hτ x_star ht,
    zohControl_eq_of_mem_Ico hτ u_seq ht, zohControl_eq_of_mem_Ico hτ u_star ht]

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- At sampling instants `t_k = k \tau` (`\tau > 0`), the continuous-time tracking error coincides
with the discrete-time sampled tracking error `z_k`. -/
@[simp] theorem continuousTrackingError_samplingTime {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ → E_x) (x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u) (k : ℕ) :
    continuousTrackingError τ x x_star u_seq u_star (samplingTime τ k) =
      sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star k := by
  rw [continuousTrackingError_def, sampledTrackingError_def,
    zohControl_samplingTime hτ, zohControl_samplingTime hτ, zohControl_samplingTime hτ]

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- **Inter-sample uniform trajectory bound** (`main-corrected-2.tex`, lines 621–624):
if `t \in [k \tau, (k + 1) \tau)` (`\tau > 0`) and on `[k \tau, t]` the plant state satisfies the
constant-control Lyapunov deviation bound
`\|x(t) - h(u_k, w(t))\| \le \sqrt{d_2 / d_1} \|x_k - h(u_k, w_k)\| + \gamma_0`
with `\|h(u_k, w_k) - x_k^*\| \le \ell_{h_u} \|u_k - u_k^*\|` and
`\|h(u_k, w(t)) - h(u_k, w_k)\| \le \delta_w`, then the continuous-time tracking error `z(t)`
is bounded in terms of the sampled tracking error `z_k`:
`\|z(t)\| \le (1 + \sqrt{d_2 / d_1} + (\sqrt{d_2 / d_1} + 1) \ell_{h_u}) \|z_k\|`
`+ \gamma_0 + \delta_w`. -/
theorem intersample_tracking_error_bound
    {τ d₁ d₂ ℓ_hu γ₀ δ_w : ℝ} (hτ : 0 < τ) (hℓ_hu : 0 ≤ ℓ_hu)
    {x : ℝ → E_x} {x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u}
    {h_uk_wt h_uk_wk : E_x} {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ))
    (h_lyap : ‖x t - h_uk_wt‖ ≤
      Real.sqrt (d₂ / d₁) * ‖x (samplingTime τ k) - h_uk_wk‖ + γ₀)
    (h_wt_wk : ‖h_uk_wt - h_uk_wk‖ ≤ δ_w)
    (h_uk_star : ‖h_uk_wk - x_star k‖ ≤ ℓ_hu * ‖u_seq k - u_star k‖) :
    ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      (1 + Real.sqrt (d₂ / d₁) + (Real.sqrt (d₂ / d₁) + 1) * ℓ_hu) *
        ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star k‖ +
      γ₀ + δ_w := by
  set x_k := x (samplingTime τ k)
  set z_k := sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star k
  have h_zt_eq := continuousTrackingError_eq_of_mem_Ico hτ x x_star u_seq u_star ht
  have h_zt_le : ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      ‖x t - x_star k‖ + ‖u_seq k - u_star k‖ := by
    rw [h_zt_eq, ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (x t - x_star k, u_seq k - u_star k))),
      ← Real.sqrt_sq (add_nonneg (norm_nonneg (x t - x_star k)) (norm_nonneg (u_seq k - u_star k)))]
    apply Real.sqrt_le_sqrt
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    have h_cross : 0 ≤ 2 * ‖x t - x_star k‖ * ‖u_seq k - u_star k‖ := by positivity
    linarith
  have h_xk_le_zk : ‖x_k - x_star k‖ ≤ ‖z_k‖ := by
    nth_rw 1 [← Real.sqrt_sq (norm_nonneg (x_k - x_star k))]
    rw [norm_sampledTrackingError]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖u_seq k - u_star k‖])
  have h_uk_le_zk : ‖u_seq k - u_star k‖ ≤ ‖z_k‖ := by
    nth_rw 1 [← Real.sqrt_sq (norm_nonneg (u_seq k - u_star k))]
    rw [norm_sampledTrackingError]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x_k - x_star k‖])
  have h_xk_eq_err : ‖x_k - h_uk_wk‖ ≤ ‖x_k - x_star k‖ + ℓ_hu * ‖u_seq k - u_star k‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub x_k (x_star k) h_uk_wk
    rw [norm_sub_rev (x_star k) h_uk_wk] at h1
    exact h1.trans (add_le_add_right h_uk_star _)
  have h_xt_star : ‖x t - x_star k‖ ≤
      ‖x t - h_uk_wt‖ + ‖h_uk_wt - h_uk_wk‖ + ‖h_uk_wk - x_star k‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (x t) h_uk_wt (x_star k)
    have h2 := norm_sub_le_norm_sub_add_norm_sub h_uk_wt h_uk_wk (x_star k)
    linarith
  have h_sqrt_nonneg : 0 ≤ Real.sqrt (d₂ / d₁) := Real.sqrt_nonneg _
  have h_lyap' : ‖x t - h_uk_wt‖ ≤
      Real.sqrt (d₂ / d₁) * (‖x_k - x_star k‖ + ℓ_hu * ‖u_seq k - u_star k‖) + γ₀ :=
    h_lyap.trans (add_le_add_left (mul_le_mul_of_nonneg_left h_xk_eq_err h_sqrt_nonneg) _)
  have h_xk_mul : Real.sqrt (d₂ / d₁) * ‖x_k - x_star k‖ ≤ Real.sqrt (d₂ / d₁) * ‖z_k‖ :=
    mul_le_mul_of_nonneg_left h_xk_le_zk h_sqrt_nonneg
  have h_uk_mul : (Real.sqrt (d₂ / d₁) + 1) * ℓ_hu * ‖u_seq k - u_star k‖ ≤
      (Real.sqrt (d₂ / d₁) + 1) * ℓ_hu * ‖z_k‖ :=
    mul_le_mul_of_nonneg_left h_uk_le_zk (by positivity)
  linarith

private lemma sqrt_add_le_sqrt_add_sqrt'' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  apply Real.sqrt_le_sqrt
  have h_cross : 0 ≤ 2 * Real.sqrt a * Real.sqrt b :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ Real.sqrt a ^ 2 + 2 * Real.sqrt a * Real.sqrt b + Real.sqrt b ^ 2 := by linarith
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

/-- **Inter-sample plant trajectory bound** (`main-corrected-2.tex`, lines 621–624):
for any closed-loop perception trajectory `IsPerceptionClosedLoopTrajectory` satisfying
Assumptions 1–3 with `\|\dot w(s)\| \le \bar w` on `[0, t]`, at any `t \in [k \tau, (k + 1) \tau)`
the continuous-time tracking error is bounded by
`\|z(t)\| \le (1 + \sqrt{d_2/d_1} + (\sqrt{d_2/d_1} + 1)\ell_{h_u}) \|z_k\|`
`+ \sqrt{\tau / d_1} \sqrt{\sigma_w(\bar w)} + \ell_{h_w} \tau \bar w`. -/
theorem intersample_plant_tracking_bound
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ}
    {q : E_x → E_z} {p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {τ η w_bar : ℝ}
    {w w' : ℝ → E_w} {x : ℝ → E_x} {x_star : ℕ → E_x}
    {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z}
    (htraj : IsPerceptionClosedLoopTrajectory f X U_c W q p_hat grad_ϕ grad_ψ H τ η
      w x u_seq ζ_seq)
    (hUc_sub : U_c ⊆ U)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hw_sig : IsCompactDisturbanceSignal W W_c w)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hw_bar : 0 ≤ w_bar) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ))
    (hu_star_mem : u_star k ∈ U) (hx_star_eq : x_star k = h (u_star k) (w (samplingTime τ k)))
    (hw_deriv : ∀ s ∈ Icc 0 t, HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Icc 0 t, ‖w' s‖ ≤ w_bar) :
    ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      (1 + Real.sqrt (d₂ / d₁) + (Real.sqrt (d₂ / d₁) + 1) * (ℓ_hu : ℝ)) *
        ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star k‖ +
      Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) + (ℓ_hw : ℝ) * τ * w_bar := by
  rcases isPerceptionClosedLoopTrajectory_iff.mp htraj with
    ⟨hτ, _, _, hx_cont, hmem_all, hderiv_all, _, _⟩
  rcases isCompactDisturbanceSignal_iff.mp hw_sig with ⟨_, _, hw_cont, _⟩
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, hd₃, hσ, _, hquad, hlyap⟩
  set t₀ := samplingTime τ k
  have ht₀_nonneg : 0 ≤ t₀ := by
    dsimp [t₀]; rw [samplingTime_def]
    exact mul_nonneg (Nat.cast_nonneg k) (le_of_lt hτ)
  have ht₀_le : t₀ ≤ t := by
    simpa [t₀, samplingTime_def] using ht.1
  have ht_sub_le : t - t₀ ≤ τ := by
    have h2 : t < ((k : ℝ) + 1) * τ := by simpa [Nat.cast_add] using ht.2
    dsimp [t₀]; rw [samplingTime_def]; linarith
  have hIcc_sub : Icc t₀ t ⊆ Ici 0 := fun s hs ↦ le_trans ht₀_nonneg hs.1
  have hIcc_0t : Icc t₀ t ⊆ Icc 0 t := fun s hs ↦ ⟨le_trans ht₀_nonneg hs.1, hs.2⟩
  have huk_mem : u_seq k ∈ U := by
    have h1 := (hmem_all t₀ ht₀_nonneg).2.1
    rw [zohControl_samplingTime hτ] at h1
    exact hUc_sub h1
  have hmem_Icc : ∀ s ∈ Icc t₀ t, x s ∈ X ∧ w s ∈ W := fun s hs ↦
    ⟨(hmem_all s (hIcc_sub hs)).1, (hmem_all s (hIcc_sub hs)).2.2⟩
  have hderiv_Ioo : ∀ s ∈ Ioo t₀ t,
      HasDerivAt x (f (x s) (u_seq k) (w s)) s ∧ HasDerivAt w (w' s) s := by
    intro s hs
    have hs_oo : s ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)) := by
      refine ⟨hs.1, lt_trans hs.2 ?_⟩
      simpa [samplingTime_def, add_mul] using ht.2
    have hdx := hderiv_all k s hs_oo
    have hs_Ico : s ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) :=
      ⟨le_of_lt (by simpa [samplingTime_def] using hs_oo.1),
        by simpa [samplingTime_def, add_mul] using hs_oo.2⟩
    rw [zohControl_eq_of_mem_Ico hτ u_seq hs_Ico] at hdx
    exact ⟨hdx, hw_deriv s (hIcc_0t (Ioo_subset_Icc_self hs))⟩
  rcases hlyap ht₀_le huk_mem (hx_cont.mono hIcc_sub) (hw_cont.mono hIcc_sub) hmem_Icc
      hderiv_Ioo with ⟨hv_cont, v', hv_all⟩
  have hVt := lyapunov_diff_ineq_interval_bound hd₃ hσ ht₀_le hw_bar hv_cont
    (fun s hs ↦ (hv_all s hs).1) (fun s hs ↦ (hv_all s hs).2)
    (fun s hs ↦ hw_bound s (hIcc_0t (Ioo_subset_Icc_self hs)))
  have hmem0 := hmem_Icc t₀ (left_mem_Icc.mpr ht₀_le)
  have hmemt := hmem_Icc t (right_mem_Icc.mpr ht₀_le)
  have hq0 := (hquad (x t₀) hmem0.1 (u_seq k) huk_mem (w t₀) hmem0.2).2
  have hqt := (hquad (x t) hmemt.1 (u_seq k) huk_mem (w t) hmemt.2).1
  have hV0_nonneg : 0 ≤ V (x t₀ - h (u_seq k) (w t₀)) (u_seq k) (w t₀) :=
    le_trans (mul_nonneg (le_of_lt hd₁) (sq_nonneg _))
      (hquad (x t₀) hmem0.1 (u_seq k) huk_mem (w t₀) hmem0.2).1
  have hexp_le : Real.exp (-d₃ * (t - t₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hV_le : V (x t - h (u_seq k) (w t)) (u_seq k) (w t) ≤
      d₂ * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 + τ * σ_w w_bar := by
    have h1 : V (x t₀ - h (u_seq k) (w t₀)) (u_seq k) (w t₀) * Real.exp (-d₃ * (t - t₀)) ≤
        d₂ * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 := by
      calc V (x t₀ - h (u_seq k) (w t₀)) (u_seq k) (w t₀) * Real.exp (-d₃ * (t - t₀))
          ≤ V (x t₀ - h (u_seq k) (w t₀)) (u_seq k) (w t₀) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le hV0_nonneg
        _ ≤ d₂ * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 := by linarith
    have h2 : (t - t₀) * σ_w w_bar ≤ τ * σ_w w_bar :=
      mul_le_mul_of_nonneg_right ht_sub_le (hσ.nonneg hw_bar)
    linarith
  have h_lyap : ‖x t - h (u_seq k) (w t)‖ ≤
      Real.sqrt (d₂ / d₁) * ‖x t₀ - h (u_seq k) (w t₀)‖ +
        Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) := by
    have hsq_le : ‖x t - h (u_seq k) (w t)‖ ^ 2 ≤
        (d₂ / d₁) * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 + (τ / d₁) * σ_w w_bar := by
      have h1 : d₁ * ‖x t - h (u_seq k) (w t)‖ ^ 2 ≤
          d₂ * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 + τ * σ_w w_bar := le_trans hqt hV_le
      have h2 := (div_le_div_iff_of_pos_right hd₁).mpr h1
      calc ‖x t - h (u_seq k) (w t)‖ ^ 2
          = (d₁ * ‖x t - h (u_seq k) (w t)‖ ^ 2) / d₁ := by
            rw [mul_div_cancel_left₀ _ (ne_of_gt hd₁)]
        _ ≤ (d₂ * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 + τ * σ_w w_bar) / d₁ := h2
        _ = (d₂ / d₁) * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 + (τ / d₁) * σ_w w_bar := by ring
    have hA : 0 ≤ (d₂ / d₁) * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 := by positivity
    have hB : 0 ≤ (τ / d₁) * σ_w w_bar :=
      mul_nonneg (div_nonneg (le_of_lt hτ) (le_of_lt hd₁)) (hσ.nonneg hw_bar)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    calc Real.sqrt (‖x t - h (u_seq k) (w t)‖ ^ 2)
        ≤ Real.sqrt ((d₂ / d₁) * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2 + (τ / d₁) * σ_w w_bar) :=
          Real.sqrt_le_sqrt hsq_le
      _ ≤ Real.sqrt ((d₂ / d₁) * ‖x t₀ - h (u_seq k) (w t₀)‖ ^ 2) +
            Real.sqrt ((τ / d₁) * σ_w w_bar) := sqrt_add_le_sqrt_add_sqrt'' hA hB
      _ = Real.sqrt (d₂ / d₁) * ‖x t₀ - h (u_seq k) (w t₀)‖ +
            Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) := by
          rw [Real.sqrt_mul (div_nonneg (le_of_lt hd₂) (le_of_lt hd₁)),
            Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_mul (div_nonneg (le_of_lt hτ) (le_of_lt hd₁))]
  have hw_sub : ‖w t - w t₀‖ ≤ w_bar * τ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hw_deriv s hs).hasDerivWithinAt) hw_bound (convex_Icc 0 t)
      ⟨ht₀_nonneg, ht₀_le⟩ ⟨le_trans ht₀_nonneg ht₀_le, le_rfl⟩
    have hnorm_t : ‖t - t₀‖ = t - t₀ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₀_le)]
    rw [hnorm_t] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left ht_sub_le hw_bar)
  have h_wt_wk : ‖h (u_seq k) (w t) - h (u_seq k) (w t₀)‖ ≤ (ℓ_hw : ℝ) * τ * w_bar := by
    have h1 := hh.norm_sub_right_le huk_mem hmemt.2 hmem0.2
    calc ‖h (u_seq k) (w t) - h (u_seq k) (w t₀)‖
        ≤ (ℓ_hw : ℝ) * ‖w t - w t₀‖ := h1
      _ ≤ (ℓ_hw : ℝ) * (w_bar * τ) := mul_le_mul_of_nonneg_left hw_sub (NNReal.coe_nonneg ℓ_hw)
      _ = (ℓ_hw : ℝ) * τ * w_bar := by ring
  have h_uk_star : ‖h (u_seq k) (w t₀) - x_star k‖ ≤ (ℓ_hu : ℝ) * ‖u_seq k - u_star k‖ := by
    rw [hx_star_eq]
    exact hh.norm_sub_left_le huk_mem hu_star_mem hmem0.2
  exact intersample_tracking_error_bound hτ (NNReal.coe_nonneg ℓ_hu) ht h_lyap h_wt_wk h_uk_star

/-- Discrete-to-continuous exponential decay bridge: for `t \in [k \tau, (k + 1) \tau)` with
`\tau > 0` and `c \in (0, 1)`,
`c^k \le c^{-1} \exp(-((-\log c) / \tau) t)`. -/
theorem geometric_decay_le_continuous_exp {τ c t : ℝ} {k : ℕ}
    (hτ : 0 < τ) (hc0 : 0 < c) (hc1 : c < 1)
    (ht : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :
    c ^ k ≤ c⁻¹ * Real.exp (-((-Real.log c) / τ) * t) := by
  have hlog_neg : Real.log c < 0 := Real.log_neg hc0 hc1
  have h_t_lt : t < ((k : ℝ) + 1) * τ := by
    simpa [Nat.cast_add] using ht.2
  have h_div_lt : t / τ - 1 < (k : ℝ) := by
    have h1 : t / τ < (k : ℝ) + 1 := (div_lt_iff₀ hτ).mpr h_t_lt
    linarith
  have h_mul_le : (k : ℝ) * Real.log c ≤ (t / τ - 1) * Real.log c :=
    le_of_lt (mul_lt_mul_of_neg_right h_div_lt hlog_neg)
  have h_ck : c ^ k = Real.exp ((k : ℝ) * Real.log c) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hc0, mul_comm]
  have h_cinv : c⁻¹ = Real.exp (-Real.log c) := by
    rw [Real.exp_neg, Real.exp_log hc0]
  rw [h_ck, h_cinv, ← Real.exp_add, Real.exp_le_exp]
  have h_eq : (t / τ - 1) * Real.log c = -Real.log c + -(-Real.log c / τ) * t := by ring
  linarith

/-- If `\sigma_w \in \mathcal{K}`, then `r \mapsto \sqrt{\sigma_w(r)}` is also in `\mathcal{K}`
(`main-corrected-2.tex`, line 711). -/
theorem isClassK_sqrt_comp {σ_w : ℝ → ℝ} (hσ : ODE.IsClassK σ_w) :
    ODE.IsClassK (fun r ↦ Real.sqrt (σ_w r)) := by
  rw [ODE.isClassK_iff]
  refine ⟨Real.continuous_sqrt.comp_continuousOn hσ.continuousOn, ?_, ?_⟩
  · simp [hσ.map_zero]
  · intro r₁ hr₁ r₂ hr₂ hlt
    exact Real.sqrt_lt_sqrt (hσ.nonneg hr₁) (hσ.strictMonoOn hr₁ hr₂ hlt)

/-- If `\gamma_0 \in \mathcal{K}` and `c > 0`, then `r \mapsto \gamma_0(r) + c r` belongs to
`\mathcal{K}_\infty`. -/
theorem isClassKInf_add_linear {γ₀ : ℝ → ℝ} {c : ℝ}
    (hγ₀ : ODE.IsClassK γ₀) (hc : 0 < c) :
    ODE.IsClassKInf (fun r ↦ γ₀ r + c * r) := by
  rw [ODE.isClassKInf_def]
  refine ⟨hγ₀.add (ODE.isClassK_mul_left hc), ?_⟩
  apply Filter.tendsto_atTop_mono' atTop _ (ODE.isClassKInf_mul_left hc).tendsto_atTop
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
  linarith [hγ₀.nonneg hr]

/-- **Theorem 2** (`\label{thm:main-resultPerception}`, `\eqref{eq:transient}`, lines 577–588):
end-to-end continuous-time transient tracking error bound for the perception-based sampled-data
closed-loop system `\eqref{eq:closedloop_perception}`. Under Assumptions 1–5, the step-size and
sampling-period condition `\eqref{eq:conditions_thm1}`, and the small-gain condition
`2 c_w \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)`, there exist parameter-dependent functions
`\beta \in \mathcal{KL}` and `\gamma_w, \gamma_u, \gamma_p \in \mathcal{K}_\infty` such that every
continuous-time closed-loop perception trajectory `IsPerceptionClosedLoopTrajectory` satisfies
`\|z(t)\| \le \beta(\|z(0)\|, t) + \gamma_w(\bar w) + \gamma_u(\Delta_u^*)`
`+ \gamma_p(e_{\mathrm{NN}} + \bar\varepsilon)` for all `t \ge 0`. -/
theorem thm2_continuous_perception_transient_bound
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z} {p p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η ε_bar e_NN : ℝ} {σ_w : ℝ → ℝ}
    (hτ : 0 < τ) (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hp : IsPerceptionObservationPair X q p ε_bar)
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x (ℓ_hu : ℝ) μ)
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ)
    (hcond : SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η)
    (hsg : 2 * lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 <
      (1 - projGradContractionFactor η μ ℓ) * (1 - lyapunovDecayFactor d₁ d₂ d₃ τ))
    (hNN : ∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) :
    ∃ (β : ℝ → ℝ → ℝ) (γ_w γ_u γ_p : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf γ_w ∧ ODE.IsClassKInf γ_u ∧ ODE.IsClassKInf γ_p ∧
      ∀ {w w' : ℝ → E_w} {x : ℝ → E_x} {x_star : ℕ → E_x}
        {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z} {w_bar Δu_star t : ℝ},
        IsPerceptionClosedLoopTrajectory f X U_c W q p_hat grad_ϕ grad_ψ H τ η w x u_seq ζ_seq →
        IsCompactDisturbanceSignal W W_c w →
        0 ≤ t → 0 ≤ w_bar → 0 ≤ Δu_star → 0 ≤ e_NN + ε_bar →
        (∀ s ∈ Icc 0 t, HasDerivAt w (w' s) s) →
        (∀ s ∈ Icc 0 t, ‖w' s‖ ≤ w_bar) →
        (∀ j ≤ ⌊t / τ⌋₊, q (x (samplingTime τ j)) ∈ Q ∧ p_hat (q (x (samplingTime τ j))) ∈ X) →
        (∀ j ≤ ⌊t / τ⌋₊,
          GameTheory.IsVariationalInequalitySol U_c
            (trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ j) (w (samplingTime τ j)))
            (u_star j) ∧
            x_star j = h (u_star j) (w (samplingTime τ j))) →
        (∀ s < ⌊t / τ⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ Δu_star) →
        ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
          β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
            γ_w w_bar + γ_u Δu_star + γ_p (e_NN + ε_bar) := by
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, _, hσ, _, _, _⟩
  rcases isStronglyMonotoneCostPair_iff.mp hcost with ⟨_, _, _, _, _, _, _, hUc_sub, _, _⟩
  rcases thm1_sampled_transient_bound (W_c := W_c) hU_ne hU_closed hh hV hp hcost hlip hμℓ hcond
      hsg hNN with ⟨r_M1, hr_M1, c_M1, hc_M1, _, hthm1⟩
  set c_P := projGradContractionFactor η μ ℓ
  set M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
  set M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
  set m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
  set m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
  set b := r_M1 / (m₁ * (1 - c_M1))
  set C_inter := 1 + Real.sqrt (d₂ / d₁) + (Real.sqrt (d₂ / d₁) + 1) * (ℓ_hu : ℝ)
  let β : ℝ → ℝ → ℝ := fun r t ↦
    (C_inter * (r_M1 * m₂ / m₁) * c_M1⁻¹) * r * Real.exp (-((-Real.log c_M1) / τ) * t)
  let γ_w : ℝ → ℝ := fun r ↦
    (C_inter * b * ‖M₃‖ + Real.sqrt (τ / d₁)) * Real.sqrt (σ_w r) + ((ℓ_hw : ℝ) * τ + 1) * r
  let γ_u : ℝ → ℝ := fun r ↦ (C_inter * b * Matrix.l2OpNorm M₂ + 1) * r
  let γ_p : ℝ → ℝ := fun r ↦ (C_inter * b * Matrix.l2OpNorm M₂ + 1) * r
  have hm₁_pos : 0 < m₁ :=
    div_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr hd₁)) (by positivity)
  have hm₂_pos : 0 < m₂ :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (Real.sqrt d₂))) (by positivity)
  have hb_pos : 0 < b := div_pos hr_M1 (mul_pos hm₁_pos (sub_pos.mpr hc_M1.2))
  have hC_inter_pos : 0 < C_inter := by dsimp [C_inter]; positivity
  have hC_beta_pos : 0 < C_inter * (r_M1 * m₂ / m₁) * c_M1⁻¹ :=
    mul_pos (mul_pos hC_inter_pos (div_pos (mul_pos hr_M1 hm₂_pos) hm₁_pos)) (inv_pos.mpr hc_M1.1)
  have h_rate_pos : 0 < (-Real.log c_M1) / τ :=
    div_pos (neg_pos.mpr (Real.log_neg hc_M1.1 hc_M1.2)) hτ
  have hβ_KL : ODE.IsClassKL β := ODE.isClassKL_mul_exp hC_beta_pos h_rate_pos
  have h_Cw_pos : 0 < C_inter * b * ‖M₃‖ + Real.sqrt (τ / d₁) := by
    have h1 : 0 ≤ C_inter * b * ‖M₃‖ := by positivity
    have h2 : 0 < Real.sqrt (τ / d₁) := Real.sqrt_pos.mpr (div_pos hτ hd₁)
    linarith
  have hγ_w_KInf : ODE.IsClassKInf γ_w :=
    isClassKInf_add_linear ((isClassK_sqrt_comp hσ).const_mul h_Cw_pos) (by positivity)
  have h_Cup_pos : 0 < C_inter * b * Matrix.l2OpNorm M₂ + 1 := by
    have h1 : 0 ≤ C_inter * b * Matrix.l2OpNorm M₂ :=
      mul_nonneg (mul_nonneg (le_of_lt hC_inter_pos) (le_of_lt hb_pos)) (Matrix.l2OpNorm_nonneg M₂)
    linarith
  have hγ_u_KInf : ODE.IsClassKInf γ_u := ODE.isClassKInf_mul_left h_Cup_pos
  have hγ_p_KInf : ODE.IsClassKInf γ_p := ODE.isClassKInf_mul_left h_Cup_pos
  refine ⟨β, γ_w, γ_u, γ_p, hβ_KL, hγ_w_KInf, hγ_u_KInf, hγ_p_KInf, ?_⟩
  intro w w' x x_star u_seq u_star ζ_seq w_bar Δu_star t
    htraj hw_sig ht hw_bar hΔu he_p hw_deriv hw_bound hQ_mem hu_star hΔu_le
  set k := ⌊t / τ⌋₊
  have ht_Ico : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
    have h_div_nonneg : 0 ≤ t / τ := div_nonneg ht (le_of_lt hτ)
    refine ⟨(le_div_iff₀ hτ).mp (Nat.floor_le h_div_nonneg), ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
  have hkτ_le_t : samplingTime τ k ≤ t := by simpa [samplingTime_def] using ht_Ico.1
  have hIoo_sub : Ioo 0 (samplingTime τ k) ⊆ Icc 0 t :=
    fun s hs ↦ ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) hkτ_le_t⟩
  have h_zk := hthm1 htraj.to_isSampledClosedLoopSequence hw_sig hw_bar
    (fun s hs ↦ hw_deriv s (hIoo_sub hs)) (fun s hs ↦ hw_bound s (hIoo_sub hs))
    hQ_mem hu_star hΔu_le
  have h_zt := intersample_plant_tracking_bound htraj hUc_sub hh hw_sig hV hw_bar ht_Ico
    (hUc_sub (hu_star k le_rfl).1.1) (hu_star k le_rfl).2 hw_deriv hw_bound
  have h_z0_eq : ‖continuousTrackingError τ x x_star u_seq u_star 0‖ =
      ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star 0‖ := by
    have h0 := continuousTrackingError_samplingTime hτ x x_star u_seq u_star 0
    rw [samplingTime_zero] at h0
    exact congrArg norm h0
  have h_decay := geometric_decay_le_continuous_exp hτ hc_M1.1 hc_M1.2 ht_Ico
  have h_omega_tri : ‖omegaVec Δu_star (e_NN + ε_bar)‖ ≤ Δu_star + (e_NN + ε_bar) := by
    rw [← Real.sqrt_sq (norm_nonneg (omegaVec Δu_star (e_NN + ε_bar))),
      ← Real.sqrt_sq (add_nonneg hΔu he_p)]
    apply Real.sqrt_le_sqrt
    rw [norm_omegaVec_sq]
    nlinarith
  have h_hom_le :
      C_inter * ((r_M1 * m₂ / m₁) * c_M1 ^ k *
        ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star 0‖) ≤
      β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t := by
    rw [h_z0_eq]
    dsimp [β]
    have h_coeff_nonneg : 0 ≤ C_inter * (r_M1 * m₂ / m₁) *
        ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star 0‖ := by
      positivity
    have h1 := mul_le_mul_of_nonneg_left h_decay h_coeff_nonneg
    linarith
  have h_M2_nonneg : 0 ≤ C_inter * b * Matrix.l2OpNorm M₂ :=
    mul_nonneg (mul_nonneg (le_of_lt hC_inter_pos) (le_of_lt hb_pos)) (Matrix.l2OpNorm_nonneg M₂)
  have h_omega_mul :
      C_inter * (b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_star (e_NN + ε_bar)‖) ≤
      C_inter * b * Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) := by
    have h1 := mul_le_mul_of_nonneg_left h_omega_tri h_M2_nonneg
    linarith
  have h_zk_mul := mul_le_mul_of_nonneg_left h_zk (le_of_lt hC_inter_pos)
  dsimp [γ_w, γ_u, γ_p]
  linarith

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- **Section 4 Sub-case (i)** (`main-corrected-2.tex`, lines 605–606): when the state `x(t)` is
observed without error (`e_{\mathrm{NN}} = 0` and `\bar\varepsilon = 0`), the perception term
`\gamma_p(0) = 0` vanishes and `\eqref{eq:transient}` reduces to
`\|z(t)\| \le \beta(\|z(0)\|, t) + \gamma_w(\bar w) + \gamma_u(\Delta_u^*)`. -/
theorem thm2_subcase_exact_state_observation
    {β : ℝ → ℝ → ℝ} {γ_w γ_u γ_p : ℝ → ℝ}
    (hγ_p : ODE.IsClassKInf γ_p)
    {τ t w_bar Δu_star : ℝ}
    {x : ℝ → E_x} {x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u}
    (htrans : ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
        γ_w w_bar + γ_u Δu_star + γ_p 0) :
    ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
        γ_w w_bar + γ_u Δu_star := by
  rwa [hγ_p.isClassK.map_zero, add_zero] at htrans

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- **Section 4 Sub-case (ii)** (`main-corrected-2.tex`, lines 606–608): when the state `x(t)` is
observed without error (`e_{\mathrm{NN}} + \bar\varepsilon = 0`) and the optimization problem and
disturbance are time-invariant (`\Delta_u^* = 0` and `\bar w = 0`), `\eqref{eq:transient}` reduces
to asymptotic `\mathcal{KL}` convergence `\|z(t)\| \le \beta(\|z(0)\|, t)`. -/
theorem thm2_subcase_time_invariant_exact_observation
    {β : ℝ → ℝ → ℝ} {γ_w γ_u γ_p : ℝ → ℝ}
    (hγ_w : ODE.IsClassKInf γ_w) (hγ_u : ODE.IsClassKInf γ_u) (hγ_p : ODE.IsClassKInf γ_p)
    {τ t : ℝ}
    {x : ℝ → E_x} {x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u}
    (htrans : ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
        γ_w 0 + γ_u 0 + γ_p 0) :
    ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t := by
  rwa [hγ_w.isClassK.map_zero, hγ_u.isClassK.map_zero, hγ_p.isClassK.map_zero,
    add_zero, add_zero, add_zero] at htrans

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- **Remarks 3 & 4** (`main-corrected-2.tex`, lines 609–612): for any neural network estimator
`\hat p` (such as a residual network in Remark 3 or a feedforward network in Remark 4) whose
uniform approximation error `e_{\mathrm{NN}}` on `\mathcal{Q}` is bounded by an architecture- or
training-dependent quantity `B_{\mathrm{net}}` (`0 \le e_{\mathrm{NN}} \le B_{\mathrm{net}}`),
monotonicity of `\gamma_p \in \mathcal{K}_\infty` customizes the transient bound
`\eqref{eq:transient}` by replacing `e_{\mathrm{NN}}` with `B_{\mathrm{net}}`. -/
theorem thm2_remark_nn_uniform_approx_customization
    {β : ℝ → ℝ → ℝ} {γ_w γ_u γ_p : ℝ → ℝ}
    (hγ_p : ODE.IsClassKInf γ_p)
    {τ t w_bar Δu_star e_NN B_net ε_bar : ℝ}
    (he_NN : 0 ≤ e_NN) (hε_bar : 0 ≤ ε_bar) (hB : e_NN ≤ B_net)
    {x : ℝ → E_x} {x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u}
    (htrans : ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
        γ_w w_bar + γ_u Δu_star + γ_p (e_NN + ε_bar)) :
    ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
      β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
        γ_w w_bar + γ_u Δu_star + γ_p (B_net + ε_bar) := by
  have h_mono : γ_p (e_NN + ε_bar) ≤ γ_p (B_net + ε_bar) :=
    hγ_p.isClassK.monotoneOn
      (show 0 ≤ e_NN + ε_bar by linarith)
      (show 0 ≤ B_net + ε_bar by linarith)
      (show e_NN + ε_bar ≤ B_net + ε_bar by linarith)
  linarith

end ContinuousTrackingAnalysis

/-! ### Section 5: Example on Autonomous Driving (`\label{S:numerical-example}`, lines 617–663) -/

section AutonomousDrivingExample

/-- Unicycle kinematics `\dot a = v \cos \theta, \dot b = v \sin \theta, \dot \theta = \omega`
for state `x = (a, b, \theta) \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 3)` and
controllable forward/angular velocity inputs `(v, \omega)` (`main-corrected-2.tex`,
lines 629–630). -/
noncomputable def unicycleVectorField (v ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => v * Real.cos (x 2)
    | 1 => v * Real.sin (x 2)
    | 2 => ω

theorem unicycleVectorField_def (v ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unicycleVectorField v ω x =
      WithLp.toLp 2 fun i ↦
        match i with
        | 0 => v * Real.cos (x 2)
        | 1 => v * Real.sin (x 2)
        | 2 => ω := by
  rfl

@[simp] theorem unicycleVectorField_zero (v ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unicycleVectorField v ω x 0 = v * Real.cos (x 2) := by
  rfl

@[simp] theorem unicycleVectorField_one (v ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unicycleVectorField v ω x 1 = v * Real.sin (x 2) := by
  rfl

@[simp] theorem unicycleVectorField_two (v ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unicycleVectorField v ω x 2 = ω := by
  rfl

/-- Open-loop polar tracking-error dynamics `\dot \xi = -v \cos \phi` and
`\dot \phi = \frac{v}{\xi} \sin \phi - \omega` (`main-corrected-2.tex`, line 633). -/
noncomputable def polarErrorVectorField (v ω ξ ϕ : ℝ) : ℝ × ℝ :=
  (-v * Real.cos ϕ, (v / ξ) * Real.sin ϕ - ω)

theorem polarErrorVectorField_def (v ω ξ ϕ : ℝ) :
    polarErrorVectorField v ω ξ ϕ = (-v * Real.cos ϕ, (v / ξ) * Real.sin ϕ - ω) := by
  rfl

/-- Stabilizing forward velocity feedback law `v = \kappa \xi \cos \phi` in
`\eqref{eq:constants-for-uni-dynamics}` (`main-corrected-2.tex`, line 636). -/
noncomputable def unicycleStabilizingForwardVel (κ ξ ϕ : ℝ) : ℝ :=
  κ * ξ * Real.cos ϕ

theorem unicycleStabilizingForwardVel_def (κ ξ ϕ : ℝ) :
    unicycleStabilizingForwardVel κ ξ ϕ = κ * ξ * Real.cos ϕ := by
  rfl

@[simp] theorem unicycleStabilizingForwardVel_apply (κ ξ ϕ : ℝ) :
    unicycleStabilizingForwardVel κ ξ ϕ = κ * ξ * Real.cos ϕ := by
  rfl

/-- Stabilizing angular velocity feedback law
`\omega = \kappa (\cos \phi + 1) \sin \phi + \kappa \phi` in
`\eqref{eq:constants-for-uni-dynamics}` (`main-corrected-2.tex`, line 636). -/
noncomputable def unicycleStabilizingAngularVel (κ ϕ : ℝ) : ℝ :=
  κ * (Real.cos ϕ + 1) * Real.sin ϕ + κ * ϕ

theorem unicycleStabilizingAngularVel_def (κ ϕ : ℝ) :
    unicycleStabilizingAngularVel κ ϕ = κ * (Real.cos ϕ + 1) * Real.sin ϕ + κ * ϕ := by
  rfl

@[simp] theorem unicycleStabilizingAngularVel_apply (κ ϕ : ℝ) :
    unicycleStabilizingAngularVel κ ϕ = κ * (Real.cos ϕ + 1) * Real.sin ϕ + κ * ϕ := by
  rfl

/-- Closed-loop polar error vector field under the stabilizing feedback law
`\eqref{eq:constants-for-uni-dynamics}`:
`\dot \xi = -\kappa \xi \cos^2 \phi` and `\dot \phi = -\kappa \sin \phi - \kappa \phi`
(`main-corrected-2.tex`, lines 633–638). -/
noncomputable def closedLoopPolarErrorField (κ ξ ϕ : ℝ) : ℝ × ℝ :=
  (-κ * ξ * Real.cos ϕ ^ 2, -κ * Real.sin ϕ - κ * ϕ)

theorem closedLoopPolarErrorField_def (κ ξ ϕ : ℝ) :
    closedLoopPolarErrorField κ ξ ϕ = (-κ * ξ * Real.cos ϕ ^ 2, -κ * Real.sin ϕ - κ * ϕ) := by
  rfl

/-- Substituting the stabilizing control law `\eqref{eq:constants-for-uni-dynamics}` into the polar
error dynamics (`\xi \ne 0`) yields `closedLoopPolarErrorField` (`main-corrected-2.tex`,
lines 633–638). -/
theorem polarErrorVectorField_stabilizing_eq {κ ξ ϕ : ℝ} (hξ : ξ ≠ 0) :
    polarErrorVectorField
      (unicycleStabilizingForwardVel κ ξ ϕ)
      (unicycleStabilizingAngularVel κ ϕ) ξ ϕ =
    closedLoopPolarErrorField κ ξ ϕ := by
  rw [polarErrorVectorField_def, closedLoopPolarErrorField_def,
    unicycleStabilizingForwardVel_apply, unicycleStabilizingAngularVel_apply]
  ext <;> dsimp
  · ring
  · field_simp [hξ]
    ring

/-- The origin `(\xi, \phi) = (0, 0)` is an equilibrium point of the closed-loop polar error
dynamics (`main-corrected-2.tex`, line 638). -/
@[simp] theorem closedLoopPolarErrorField_zero (κ : ℝ) :
    closedLoopPolarErrorField κ 0 0 = (0, 0) := by
  simp [closedLoopPolarErrorField]

/-- Quadratic Lyapunov function `V_{\mathrm{polar}}(\xi, \phi) := \frac{1}{2} (\xi^2 + \phi^2)` for
the closed-loop polar error dynamics (`main-corrected-2.tex`, line 638). -/
noncomputable def polarLyapunov (ξ ϕ : ℝ) : ℝ :=
  (1 / 2) * (ξ ^ 2 + ϕ ^ 2)

theorem polarLyapunov_def (ξ ϕ : ℝ) :
    polarLyapunov ξ ϕ = (1 / 2) * (ξ ^ 2 + ϕ ^ 2) := by
  rfl

@[simp] theorem polarLyapunov_apply (ξ ϕ : ℝ) :
    polarLyapunov ξ ϕ = (1 / 2) * (ξ ^ 2 + ϕ ^ 2) := by
  rfl

/-- Lie derivative of `polarLyapunov` along `closedLoopPolarErrorField κ`:
`\dot V_{\mathrm{polar}}(\xi, \phi) = -\kappa \xi^2 \cos^2 \phi - \kappa \phi \sin \phi`
`- \kappa \phi^2` satisfies
`\dot V_{\mathrm{polar}}(\xi, \phi) \le -2 \kappa \cos^2 \phi V_{\mathrm{polar}}(\xi, \phi)`
whenever `\phi \sin \phi \ge 0` (in particular for all `\phi \in [-\pi, \pi]`). -/
theorem polarLyapunov_deriv_le_neg_two_kappa_cos_sq {κ ξ ϕ : ℝ}
    (hκ : 0 < κ) (hϕ : 0 ≤ ϕ * Real.sin ϕ) :
    ξ * (closedLoopPolarErrorField κ ξ ϕ).1 + ϕ * (closedLoopPolarErrorField κ ξ ϕ).2 ≤
      -2 * κ * Real.cos ϕ ^ 2 * polarLyapunov ξ ϕ := by
  rw [closedLoopPolarErrorField_def, polarLyapunov_apply]
  dsimp
  have hcos_le : Real.cos ϕ ^ 2 ≤ 1 := Real.cos_sq_le_one ϕ
  have h_phi_sq : κ * ϕ ^ 2 * Real.cos ϕ ^ 2 ≤ κ * ϕ ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hcos_le (by positivity)
  have h_phi_sin : 0 ≤ κ * (ϕ * Real.sin ϕ) := mul_nonneg (le_of_lt hκ) hϕ
  linarith

/-- Inward normal vector `a_k^{(i)}(x_k) := x^{(i)} - x_k` pointing from the vehicle position `x_k`
toward the `i`-th obstacle center `x^{(i)}` (`main-corrected-2.tex`, line 644). -/
def obstacleNormal (x_obs x_k : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x_obs - x_k

theorem obstacleNormal_def (x_obs x_k : EuclideanSpace ℝ (Fin 2)) :
    obstacleNormal x_obs x_k = x_obs - x_k := by
  rfl

@[simp] theorem obstacleNormal_apply (x_obs x_k : EuclideanSpace ℝ (Fin 2)) :
    obstacleNormal x_obs x_k = x_obs - x_k := by
  rfl

/-- Obstacle-free polyhedral workspace at sampling time `k \tau`:
`\mathcal{F}_k(x_k) := \{x \in \mathbb{R}^2 : \forall i, \langle a_k^{(i)}(x_k), x\rangle`
`- b^{(i)}(x_k) \ge 0\}` (`main-corrected-2.tex`, lines 640–645). -/
def freeWorkspace {M : ℕ} (x_obs : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ)
    (x_k : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin M, 0 ≤ ⟪obstacleNormal (x_obs i) x_k, x⟫_ℝ - b i}

theorem freeWorkspace_def {M : ℕ} (x_obs : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ)
    (x_k : EuclideanSpace ℝ (Fin 2)) :
    freeWorkspace x_obs b x_k =
      {x | ∀ i : Fin M, 0 ≤ ⟪obstacleNormal (x_obs i) x_k, x⟫_ℝ - b i} := by
  rfl

@[simp] theorem mem_freeWorkspace_iff {M : ℕ} {x_obs : Fin M → EuclideanSpace ℝ (Fin 2)}
    {b : Fin M → ℝ} {x_k x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ freeWorkspace x_obs b x_k ↔
      ∀ i : Fin M, 0 ≤ ⟪obstacleNormal (x_obs i) x_k, x⟫_ℝ - b i :=
  Iff.rfl

/-- The obstacle-free polyhedral workspace `\mathcal{F}_k(x_k)` is convex
(`main-corrected-2.tex`, lines 640–645). -/
theorem convex_freeWorkspace {M : ℕ} (x_obs : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ)
    (x_k : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (freeWorkspace x_obs b x_k) := by
  intro x hx y hy α β hα hβ hαβ i
  rw [mem_freeWorkspace_iff] at hx hy
  have hxi := hx i
  have hyi := hy i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 : 0 ≤ α * (⟪obstacleNormal (x_obs i) x_k, x⟫_ℝ - b i) := mul_nonneg hα hxi
  have h2 : 0 ≤ β * (⟪obstacleNormal (x_obs i) x_k, y⟫_ℝ - b i) := mul_nonneg hβ hyi
  have h_b : b i = (α + β) * b i := by rw [hαβ, one_mul]
  linarith

/-- The obstacle-free polyhedral workspace `\mathcal{F}_k(x_k)` is closed
(`main-corrected-2.tex`, lines 640–645). -/
theorem isClosed_freeWorkspace {M : ℕ} (x_obs : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ)
    (x_k : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (freeWorkspace x_obs b x_k) := by
  have h_eq : freeWorkspace x_obs b x_k =
      ⋂ i : Fin M, {x | 0 ≤ ⟪obstacleNormal (x_obs i) x_k, x⟫_ℝ - b i} := by
    ext x
    simp [freeWorkspace]
  rw [h_eq]
  refine isClosed_iInter fun i ↦ ?_
  exact isClosed_le continuous_const
    ((continuous_const.inner continuous_id).sub continuous_const)

/-- Exponentially decaying barrier tuning parameter `\lambda_k := 1 / \exp(0.1 k) > 0` used in the
autonomous driving simulations (`main-corrected-2.tex`, line 652). -/
noncomputable def barrierWeight (k : ℕ) : ℝ :=
  1 / Real.exp ((1 / 10 : ℝ) * (k : ℝ))

theorem barrierWeight_def (k : ℕ) :
    barrierWeight k = 1 / Real.exp ((1 / 10 : ℝ) * (k : ℝ)) := by
  rfl

theorem barrierWeight_pos (k : ℕ) : 0 < barrierWeight k := by
  rw [barrierWeight_def]
  exact div_pos zero_lt_one (Real.exp_pos _)

/-- Waypoint-tracking objective with logarithmic obstacle-avoidance barrier
`\psi_k(x) := \frac{1}{2} \|x - x_{d,k}\|^2`
`- \lambda_k \sum_{i=1}^M \log(b^{(i)}(x_k) - a^{(i)}(x_k)^\top x)`
(`main-corrected-2.tex`, lines 649–652). -/
noncomputable def waypointBarrierCost {M : ℕ} (x_d : EuclideanSpace ℝ (Fin 2))
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ) (lam_k : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ‖x - x_d‖ ^ 2 - lam_k * ∑ i : Fin M, Real.log (b i - ⟪a i, x⟫_ℝ)

theorem waypointBarrierCost_def {M : ℕ} (x_d : EuclideanSpace ℝ (Fin 2))
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ) (lam_k : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    waypointBarrierCost x_d a b lam_k x =
      (1 / 2) * ‖x - x_d‖ ^ 2 - lam_k * ∑ i : Fin M, Real.log (b i - ⟪a i, x⟫_ℝ) := by
  rfl

/-- Gradient of the waypoint-tracking log-barrier objective `\psi_k`:
`\nabla \psi_k(x) = (x - x_{d,k})`
`+ \lambda_k \sum_{i=1}^M \frac{1}{b^{(i)}(x_k) - a^{(i)}(x_k)^\top x} a^{(i)}(x_k)`
(`main-corrected-2.tex`, line 650). -/
noncomputable def waypointBarrierGrad {M : ℕ} (x_d : EuclideanSpace ℝ (Fin 2))
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ) (lam_k : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x - x_d) + lam_k • ∑ i : Fin M, (1 / (b i - ⟪a i, x⟫_ℝ)) • a i

theorem waypointBarrierGrad_def {M : ℕ} (x_d : EuclideanSpace ℝ (Fin 2))
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ) (lam_k : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    waypointBarrierGrad x_d a b lam_k x =
      (x - x_d) + lam_k • ∑ i : Fin M, (1 / (b i - ⟪a i, x⟫_ℝ)) • a i := by
  rfl

/-- On the strict log-barrier domain
`\{x \in \mathbb{R}^2 : \forall i, \langle a^{(i)}, x\rangle < b^{(i)}\}` with `\lambda_k \ge 0`,
the waypoint-tracking log-barrier gradient `waypointBarrierGrad` is `1`-strongly monotone
(`main-corrected-2.tex`, lines 397–401, 649–652). -/
theorem isStronglyMonotoneOperatorOn_waypointBarrierGrad {M : ℕ}
    (x_d : EuclideanSpace ℝ (Fin 2))
    (a : Fin M → EuclideanSpace ℝ (Fin 2)) (b : Fin M → ℝ) {lam_k : ℝ} (hlam : 0 ≤ lam_k) :
    GameTheory.IsStronglyMonotoneOperatorOn
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin M, ⟪a i, x⟫_ℝ < b i} 1
      (waypointBarrierGrad x_d a b lam_k) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x hx y hy
  rw [waypointBarrierGrad_def, waypointBarrierGrad_def]
  have h_sub :
      ((x - x_d) + lam_k • ∑ i : Fin M, (1 / (b i - ⟪a i, x⟫_ℝ)) • a i) -
        ((y - x_d) + lam_k • ∑ i : Fin M, (1 / (b i - ⟪a i, y⟫_ℝ)) • a i) =
      (x - y) + lam_k • ∑ i : Fin M,
        ((1 / (b i - ⟪a i, x⟫_ℝ) - 1 / (b i - ⟪a i, y⟫_ℝ)) • a i) := by
    simp only [sub_smul, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [h_sub, inner_add_left, real_inner_self_eq_norm_sq, inner_smul_left, RCLike.conj_to_real,
    sum_inner]
  have h_sum_nonneg : 0 ≤ ∑ i ∈ Finset.univ,
      ⟪(1 / (b i - ⟪a i, x⟫_ℝ) - 1 / (b i - ⟪a i, y⟫_ℝ)) • a i, x - y⟫_ℝ := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    have hsx : 0 < b i - ⟪a i, x⟫_ℝ := sub_pos.mpr (hx i)
    have hsy : 0 < b i - ⟪a i, y⟫_ℝ := sub_pos.mpr (hy i)
    have h_id : (1 / (b i - ⟪a i, x⟫_ℝ) - 1 / (b i - ⟪a i, y⟫_ℝ)) *
        (⟪a i, x⟫_ℝ - ⟪a i, y⟫_ℝ) =
        (⟪a i, x⟫_ℝ - ⟪a i, y⟫_ℝ) ^ 2 / ((b i - ⟪a i, x⟫_ℝ) * (b i - ⟪a i, y⟫_ℝ)) := by
      have hsx_ne : b i - ⟪a i, x⟫_ℝ ≠ 0 := ne_of_gt hsx
      have hsy_ne : b i - ⟪a i, y⟫_ℝ ≠ 0 := ne_of_gt hsy
      field_simp [hsx_ne, hsy_ne]
      ring
    rw [h_id]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hsx) (le_of_lt hsy))
  have h_bar_nonneg : 0 ≤ lam_k * ∑ i ∈ Finset.univ,
      ⟪(1 / (b i - ⟪a i, x⟫_ℝ) - 1 / (b i - ⟪a i, y⟫_ℝ)) • a i, x - y⟫_ℝ :=
    mul_nonneg hlam h_sum_nonneg
  linarith

/-- **Intended-domain joint non-vacuity theorem**: on the 2D planar vehicle state space
`\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)`, the stabilized planar tracking plant
`f(x, u, w) = -(x - u)` (`\kappa = 1`), steady-state map `h(u, w) = u` (`\ell_{h_u} = 1`,
`\ell_{h_w} = 0`), quadratic Lyapunov function `V(\tilde x, u, w) = \|\tilde x\|^2`
(`d_1 = d_2 = 1`, `d_3 = 2`), waypoint-tracking cost `\phi(u) = 0`,
`\psi(x) = \frac{1}{2}\|x - x_d\|^2` (`\mu = 1, \ell_u = 0, \ell_x = 1, \ell = 1`), compact control
ball `\mathcal{U}_c = \mathrm{closedBall}\ 0\ 1`, compact disturbance set `\mathcal{W}_c = \{0\}`,
observation pair `q = p = \mathrm{id}` (`\bar\varepsilon = 0`), sampling period `\tau = \log 4`,
and step size `\eta = 1` jointly satisfy Assumptions 1–6, the Theorem 1 step-size and
sampling-period conditions `\eqref{eq:conditions_thm1}`, and the repaired small-gain condition
`2 c_w \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)` with `c_P = 0` and `c_w = 1 / 4`. -/
theorem autonomous_driving_joint_nonvacuity
    (x_d : EuclideanSpace ℝ (Fin 2)) :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let f : E₂ → E₂ → E₂ → E₂ := fun x u _ ↦ -(x - u)
    let h : E₂ → E₂ → E₂ := fun u _ ↦ u
    let V : E₂ → E₂ → E₂ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
    let U_c : Set E₂ := Metric.closedBall 0 1
    let W_c : Set E₂ := {0}
    let grad_ϕ : ℝ → E₂ → E₂ := fun _ _ ↦ 0
    let grad_ψ : ℝ → E₂ → E₂ := fun _ x ↦ x - x_d
    let H : E₂ → (E₂ →L[ℝ] E₂) := fun _ ↦ ContinuousLinearMap.id ℝ E₂
    IsSteadyStateEquilibriumMap f univ univ univ h id (fun _ ↦ 0) 1 0 ∧
      IsCompactDisturbanceSignal univ W_c (fun _ ↦ 0) ∧
      IsPlantLyapunovFunction f univ univ univ h V 1 1 2 id ∧
      IsPerceptionObservationPair univ (id : E₂ → E₂) id 0 ∧
      IsStronglyMonotoneCostPair univ U_c univ univ grad_ϕ grad_ψ H h 0 1 1 1 ∧
      IsTrainingSetInDomain h U_c W_c (1 / 2) 1 2 (fun _ : Fin 1 ↦ (0 : E₂)) ∧
      SatisfiesThm1Conditions 1 1 2 1 (compositeLipschitzConst 0 1 1) (Real.log 4) 1 ∧
      projGradContractionFactor 1 1 (compositeLipschitzConst 0 1 1) = 0 ∧
      lyapunovDecayFactor 1 1 2 (Real.log 4) = 1 / 4 ∧
      2 * lyapunovDecayFactor 1 1 2 (Real.log 4) * 1 * 1 * (1 : ℝ) ^ 2 <
        (1 - projGradContractionFactor 1 1 (compositeLipschitzConst 0 1 1)) *
          (1 - lyapunovDecayFactor 1 1 2 (Real.log 4)) := by
  intro E₂ f h V U_c W_c grad_ϕ grad_ψ H
  have hcw : lyapunovDecayFactor 1 1 2 (Real.log 4) = 1 / 4 := by
    rw [lyapunovDecayFactor_apply]
    have hexp : -2 * Real.log 4 / 2 = -Real.log 4 := by ring
    rw [div_self one_ne_zero, Real.sqrt_one, mul_one, hexp, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    ring
  have hcP : projGradContractionFactor 1 1 (compositeLipschitzConst 0 1 1) = 0 := by
    rw [projGradContractionFactor_apply, compositeLipschitzConst_apply]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hcP, hcw, ?_⟩
  · rw [isSteadyStateEquilibriumMap_iff]
    refine ⟨contDiff_fst.contDiffOn, ?_, ?_, ?_, LipschitzWith.id.lipschitzOnWith,
      (LipschitzWith.const 0).lipschitzOnWith⟩
    · intro u _ w _
      exact ⟨trivial, by simp [f, h]⟩
    · intro u _ w _ x _ hfx
      have h1 : x - u = 0 := neg_eq_zero.mp hfx
      exact sub_eq_zero.mp h1
    · intro u _ w _
      simp [h]
  · rw [isCompactDisturbanceSignal_iff]
    exact ⟨subset_univ _, isCompact_singleton, continuousOn_const, fun _ _ ↦ rfl⟩
  · rw [isPlantLyapunovFunction_iff]
    refine ⟨zero_lt_one, zero_lt_one, zero_lt_two, ODE.isClassK_id, ?_, ?_, ?_⟩
    · have h_eq : (fun p : E₂ × E₂ × E₂ ↦ V (p.1 - h p.2.1 p.2.2) p.2.1 p.2.2) =
          fun p ↦ ⟪p.1 - p.2.1, p.1 - p.2.1⟫_ℝ := by
        ext p
        simp [V, h]
      rw [h_eq]
      have hdiff : ContDiff ℝ 1 (fun p : E₂ × E₂ × E₂ ↦ p.1 - p.2.1) :=
        contDiff_fst.sub (contDiff_fst.comp contDiff_snd)
      exact (ContDiff.inner ℝ hdiff hdiff).contDiffOn
    · intro x _ u _ w _
      simp [V]
    · intro t₀ t₁ u x w w' _ _ hx_cont _ _ hderiv
      refine ⟨?_, fun t ↦ -2 * ‖x t - u‖ ^ 2, ?_⟩
      · have h_eq : (fun t ↦ V (x t - h u (w t)) u (w t)) = fun t ↦ ‖x t - u‖ ^ 2 := rfl
        rw [h_eq]
        exact (hx_cont.sub continuousOn_const).norm.pow 2
      · intro t ht
        have hx_d : HasDerivAt (fun s ↦ x s - u) (-(x t - u)) t := by
          simpa [f] using (hderiv t ht).1.sub_const u
        have hV_d : HasDerivAt (fun s ↦ ‖x s - u‖ ^ 2) (-2 * ‖x t - u‖ ^ 2) t := by
          have h_in := HasDerivAt.inner ℝ hx_d hx_d
          have h_fn : (fun s ↦ ⟪x s - u, x s - u⟫_ℝ) = fun s ↦ ‖x s - u‖ ^ 2 := by
            ext s
            exact real_inner_self_eq_norm_sq (x s - u)
          have h_val : ⟪x t - u, -(x t - u)⟫_ℝ + ⟪-(x t - u), x t - u⟫_ℝ =
              -2 * ‖x t - u‖ ^ 2 := by
            rw [inner_neg_right, inner_neg_left, real_inner_self_eq_norm_sq]
            ring
          rwa [h_fn, h_val] at h_in
        refine ⟨hV_d, ?_⟩
        have hwn : 0 ≤ ‖w' t‖ := norm_nonneg _
        dsimp [V, h]
        linarith
  · rw [isPerceptionObservationPair_iff]
    refine ⟨le_rfl, fun K _ hK ↦ by simpa using hK, fun x _ ↦ by simp⟩
  · rw [isStronglyMonotoneCostPair_iff]
    refine ⟨le_rfl, zero_le_one, zero_le_one, zero_lt_one, ?_, ?_, ?_,
      subset_univ _, convex_closedBall 0 1, ?_⟩
    · intro _ _ _ _ _
      simp [grad_ϕ]
    · intro _ x₁ _ x₂ _
      dsimp [grad_ψ]
      rw [one_mul, sub_sub_sub_cancel_right]
    · intro t w _
      rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
      intro u₁ _ u₂ _
      rw [trueCompositeGrad_apply, trueCompositeGrad_apply]
      dsimp [grad_ϕ, grad_ψ, H, h]
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, zero_add,
        sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq, one_mul, le_rfl]
    · intro _ _
      exact ContinuousLinearMap.norm_id_le
  · rw [isTrainingSetInDomain_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ ?_⟩
    rw [closedThickenedEquilibriumSet_def]
    refine ⟨0, ?_, 0, Metric.mem_closedBall_self zero_le_one, add_zero 0⟩
    rw [mem_equilibriumSet_iff]
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, 0, rfl, rfl⟩
  · rw [satisfiesThm1Conditions_iff, compositeLipschitzConst_apply]
    refine ⟨?_, ?_⟩
    · simp only [div_self one_ne_zero, Real.log_one, mul_zero]
      exact Real.log_pos (by norm_num : (1 : ℝ) < 4)
    · constructor <;> norm_num
  · rw [hcw, hcP]
    norm_num

end AutonomousDrivingExample

end Papers.arxiv_2211_10020
