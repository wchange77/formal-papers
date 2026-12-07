module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas H. Barbara, Ruigang Wang, Ian R.
   Manchester, "Learning Over Contracting and Lipschitz Closed-Loops for Partially-Observed
   Nonlinear Systems (Extended Version)", arXiv:2304.06193 (v1),
   https://arxiv.org/abs/2304.06193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06193.AuxiliaryLemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential Convergence of Contracting Systems (`arXiv:2304.06193v1`, Appendix: `proof.tex`)

This module formalizes **Lemma 5 (`lem:exp-convergence`)** from the Appendix (`proof.tex` lines
64–118) of `arXiv:2304.06193v1`, together with an unbounded `k`-step block-contraction extension:
* **Part 1 (Lemma 5, bounded inputs)**: `contDiff_one_lipschitzOn_closedBall`,
  `v_convergence_explicit_ne`, `v_convergence_explicit_eq`, `lem_exp_convergence_uniform_rate`,
  and `lem_exp_convergence`.
* **Part 2 (Unbounded block-contraction convergence)**: `norm_stateTraj_block_step`,
  `lem_exp_convergence_unbounded`, `lem_exp_convergence_right_unbounded`, and
  `lem_exp_convergence_single_unbounded`, eliminating the `IsBoundedSignal` hypotheses via a
  `k`-step contraction argument built on `lem_contracting_uniform`, `exists_pow_mul_le_half`, and
  `norm_stateTraj_sub_le_of_lipschitz`.
-/

public section

namespace Papers.arxiv_2304_06193

/-! ## Part 1: Lemma 5 (`lem:exp-convergence`, `proof.tex` lines 64–118) -/

/-- A `C¹` scalar function on a proper real normed vector space (such as `ℝ^n × ℝ^n`) is
Lipschitz continuous on every closed ball `Metric.closedBall 0 R`. -/
theorem contDiff_one_lipschitzOn_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {V : E → ℝ} (hV : ContDiff ℝ 1 V) (R : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ p₁ p₂ : E, ‖p₁‖ ≤ R → ‖p₂‖ ≤ R → |V p₁ - V p₂| ≤ γ * ‖p₁ - p₂‖ := by
  let R₀ : ℝ := max R 0
  have hcont : Continuous (fun x : E => ‖fderiv ℝ V x‖) := (hV.continuous_fderiv one_ne_zero).norm
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall (0 : E) R₀).exists_isMaxOn
    ⟨0, by simp [R₀]⟩ hcont.continuousOn
  refine ⟨‖fderiv ℝ V x_max‖ + 1, by positivity, fun p₁ p₂ hp₁ hp₂ => ?_⟩
  have hmem : ∀ p : E, ‖p‖ ≤ R → p ∈ Metric.closedBall (0 : E) R₀ := fun p hp =>
    Metric.mem_closedBall.mpr
      (by simpa only [dist_zero_right] using le_trans hp (le_max_left R 0))
  have hmvt := (convex_closedBall (0 : E) R₀).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hV.differentiable one_ne_zero) x) hx_max (hmem p₂ hp₂) (hmem p₁ hp₁)
  rw [Real.norm_eq_abs] at hmvt
  exact le_trans hmvt (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Analytic upper bound for the scalar recurrence `V_{t+1} ≤ α V_t + b̄ a^t` (`proof.tex`
lines 96–103) in the distinct-rate case `α ≠ a`. -/
theorem v_convergence_explicit_ne {Vseq : ℕ → ℝ} {α a b_bar : ℝ} (hα₀ : 0 ≤ α) (hne : α ≠ a)
    (hstep : ∀ t : ℕ, Vseq (t + 1) ≤ α * Vseq t + b_bar * a ^ t) (t : ℕ) :
    Vseq t ≤ α ^ t * Vseq 0 + b_bar * ((α ^ t - a ^ t) / (α - a)) := by
  have hne_sub : α - a ≠ 0 := sub_ne_zero.mpr hne
  induction t with
  | zero => simp
  | succ t ih =>
    calc Vseq (t + 1) ≤ α * Vseq t + b_bar * a ^ t := hstep t
      _ ≤ α * (α ^ t * Vseq 0 + b_bar * ((α ^ t - a ^ t) / (α - a))) + b_bar * a ^ t :=
          add_le_add (mul_le_mul_of_nonneg_left ih hα₀) le_rfl
      _ = α ^ (t + 1) * Vseq 0 + b_bar * ((α ^ (t + 1) - a ^ (t + 1)) / (α - a)) := by
          field_simp [hne_sub]; ring

/-- Analytic upper bound for the scalar recurrence `V_{t+1} ≤ α V_t + b̄ α^t` (`proof.tex`
lines 111–112) in the equal-rate case `α = a`. -/
theorem v_convergence_explicit_eq {Vseq : ℕ → ℝ} {α b_bar : ℝ} (hα₀ : 0 ≤ α)
    (hstep : ∀ t : ℕ, Vseq (t + 1) ≤ α * Vseq t + b_bar * α ^ t) (t : ℕ) :
    Vseq (t + 1) ≤ α ^ (t + 1) * Vseq 0 + b_bar * ((t + 1 : ℝ) * α ^ t) := by
  induction t with
  | zero =>
    calc Vseq (0 + 1) ≤ α * Vseq 0 + b_bar * α ^ 0 := hstep 0
      _ = α ^ (0 + 1) * Vseq 0 + b_bar * (((0 : ℕ) + 1 : ℝ) * α ^ 0) := by simp
  | succ t ih =>
    calc Vseq (t + 1 + 1) ≤ α * Vseq (t + 1) + b_bar * α ^ (t + 1) := hstep (t + 1)
      _ ≤ α * (α ^ (t + 1) * Vseq 0 + b_bar * ((t + 1 : ℝ) * α ^ t)) + b_bar * α ^ (t + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hα₀) le_rfl
      _ = α ^ (t + 1 + 1) * Vseq 0 + b_bar * (((t + 1 : ℕ) + 1 : ℝ) * α ^ (t + 1)) := by
          push_cast; ring

private theorem outputTraj_exp_of_stateTraj_exp {n m₁ m₂ p : ℕ} {T : System n (m₁ + m₂) p}
    {L_h β₁ σ₁ b a : ℝ}
    (hh : IsLipschitzMapWith L_h (fun xur : Euc n × Euc (m₁ + m₂) => T.h xur.1 xur.2))
    (hβ₁ : 0 ≤ β₁) (hσ₁₀ : 0 ≤ σ₁) (hb : 0 ≤ b) (ha₀ : 0 ≤ a)
    {r : Signal m₂} {u v : Signal m₁} (huv : ∀ t : ℕ, ‖u t - v t‖ ≤ b * a ^ t)
    {x₀ z₀ : Euc n} (t : ℕ)
    (hx : ‖T.stateTraj x₀ (vecPairSignal u r) t - T.stateTraj z₀ (vecPairSignal v r) t‖ ≤
      β₁ * σ₁ ^ t) :
    ‖T.outputTraj x₀ (vecPairSignal u r) t - T.outputTraj z₀ (vecPairSignal v r) t‖ ≤
      L_h * (β₁ + b) * (max σ₁ a) ^ t := by
  have hLh_nonneg : 0 ≤ L_h := le_of_lt ((isLipschitzMapWith_def _ _).mp hh).1
  have hout := norm_map2_sub_le_add hh (T.stateTraj x₀ (vecPairSignal u r) t)
    (T.stateTraj z₀ (vecPairSignal v r) t) (vecPair (u t) (r t)) (vecPair (v t) (r t))
  rw [norm_vecPair_sub_same_right] at hout
  have hσ₁_pow : σ₁ ^ t ≤ (max σ₁ a) ^ t := pow_le_pow_left₀ hσ₁₀ (le_max_left σ₁ a) t
  have ha_pow : a ^ t ≤ (max σ₁ a) ^ t := pow_le_pow_left₀ ha₀ (le_max_right σ₁ a) t
  rw [System.outputTraj_apply, System.outputTraj_apply, vecPairSignal_apply, vecPairSignal_apply]
  calc ‖T.h (T.stateTraj x₀ (vecPairSignal u r) t) (vecPair (u t) (r t)) -
        T.h (T.stateTraj z₀ (vecPairSignal v r) t) (vecPair (v t) (r t))‖
      ≤ L_h * ‖T.stateTraj x₀ (vecPairSignal u r) t -
          T.stateTraj z₀ (vecPairSignal v r) t‖ + L_h * ‖u t - v t‖ := hout
    _ ≤ L_h * (β₁ * σ₁ ^ t) + L_h * (b * a ^ t) :=
        add_le_add (mul_le_mul_of_nonneg_left hx hLh_nonneg)
          (mul_le_mul_of_nonneg_left (huv t) hLh_nonneg)
    _ ≤ L_h * (β₁ * (max σ₁ a) ^ t) + L_h * (b * (max σ₁ a) ^ t) := add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ₁_pow hβ₁) hLh_nonneg)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_pow hb) hLh_nonneg)
    _ = L_h * (β₁ + b) * (max σ₁ a) ^ t := by ring

/-- Uniform-rate form of **Lemma 5 (`lem:exp-convergence`)**, where the convergence rates
`σ₁, σ₂ ∈ [0, 1)` depend only on the contracting system `T` and input decay rate `a ∈ [0, 1)`
(independent of the particular bounded signals `r, u, v` and initial conditions `x₀, z₀`). -/
theorem lem_exp_convergence_uniform_rate {n m₁ m₂ p : ℕ} {T : System n (m₁ + m₂) p}
    (hT : IsContracting T)
    (hf : IsLipschitzMap (fun xur : Euc n × Euc (m₁ + m₂) => T.f xur.1 xur.2))
    (hh : IsLipschitzMap (fun xur : Euc n × Euc (m₁ + m₂) => T.h xur.1 xur.2))
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∃ (σ₁ σ₂ : ℝ),
      0 ≤ σ₁ ∧ σ₁ < 1 ∧ 0 ≤ σ₂ ∧ σ₂ < 1 ∧
      ∀ (r : Signal m₂), IsBoundedSignal r →
        ∀ (u v : Signal m₁), IsBoundedSignal u → IsBoundedSignal v →
          ∀ (b : ℝ), 0 < b → (∀ t : ℕ, ‖u t - v t‖ ≤ b * a ^ t) →
            ∀ (x₀ z₀ : Euc n),
              ∃ (β₁ β₂ : ℝ), 0 < β₁ ∧ 0 < β₂ ∧
                ∀ t : ℕ,
                  ‖T.stateTraj x₀ (vecPairSignal u r) t -
                    T.stateTraj z₀ (vecPairSignal v r) t‖ ≤ β₁ * σ₁ ^ t ∧
                  ‖T.outputTraj x₀ (vecPairSignal u r) t -
                    T.outputTraj z₀ (vecPairSignal v r) t‖ ≤ β₂ * σ₂ ^ t := by
  obtain ⟨stateBound, _, hsb_bound⟩ := lem_bounded_states_uniform hT hf
  rcases (isContracting_iff_step T).mp hT with
    ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, _, hα₁, hV_bounds, hV_step⟩
  rw [isLipschitzMap_def] at hf hh
  rcases hf with ⟨L_f, hLf⟩; rcases hh with ⟨L_h, hLh⟩
  have hLf_pos : 0 < L_f := ((isLipschitzMapWith_def _ _).mp hLf).1
  have hLh_pos : 0 < L_h := ((isLipschitzMapWith_def _ _).mp hLh).1
  let α_tilde : ℝ := (max α a + 1) / 2
  have hmax_lt : max α a < 1 := max_lt hα₁ ha₁
  have hα_tilde_gt : max α a < α_tilde := by dsimp [α_tilde]; linarith
  have hα_le_tilde : α ≤ α_tilde := le_of_lt (lt_of_le_of_lt (le_max_left α a) hα_tilde_gt)
  have ha_lt_tilde : a < α_tilde := lt_of_le_of_lt (le_max_right α a) hα_tilde_gt
  have hα_tilde_lt : α_tilde < 1 := by dsimp [α_tilde]; linarith
  have hα_tilde_pos : 0 < α_tilde := lt_of_le_of_lt ha₀ ha_lt_tilde
  let σ₁ : ℝ := Real.sqrt α_tilde
  have hσ₁_nonneg : 0 ≤ σ₁ := Real.sqrt_nonneg _
  have hσ₁_lt : σ₁ < 1 := by
    dsimp [σ₁]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hα_tilde_pos) hα_tilde_lt
  refine ⟨σ₁, max σ₁ a, hσ₁_nonneg, hσ₁_lt, le_trans hσ₁_nonneg (le_max_left _ _),
    max_lt hσ₁_lt ha₁, ?_⟩
  intro r hr u v hu hv b hb huv x₀ z₀
  rw [isBoundedSignal_def] at hr hu hv
  rcases hr with ⟨M_r, hMr_pos, hr_le⟩
  rcases hu with ⟨M_u, hMu_pos, hu_le⟩; rcases hv with ⟨M_v, hMv_pos, hv_le⟩
  let M_in : ℝ := max M_u M_v + M_r
  have hM_in_pos : 0 < M_in := by positivity
  have hpair_le : ∀ w : Signal m₁, (∀ t : ℕ, ‖w t‖ ≤ max M_u M_v) →
      ∀ t : ℕ, ‖vecPairSignal w r t‖ ≤ M_in := fun w hw t => by
    rw [vecPairSignal_apply]
    exact le_trans (norm_vecPair_le_add _ _) (add_le_add (hw t) (hr_le t))
  have hur_le := hpair_le u (fun t => le_trans (hu_le t) (le_max_left _ _))
  have hvr_le := hpair_le v (fun t => le_trans (hv_le t) (le_max_right _ _))
  let R_ball : ℝ := L_f * (max (stateBound x₀ M_in) (stateBound z₀ M_in) + M_in) + ‖T.f 0 0‖
  obtain ⟨γ_V, hγ_pos, hγ_V⟩ := contDiff_one_lipschitzOn_closedBall hV R_ball
  let b_bar : ℝ := b * γ_V * L_f
  have hsub_pos : 0 < α_tilde - a := sub_pos.mpr ha_lt_tilde
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let C₀ : ℝ := (c₂ / c₁) * ‖x₀ - z₀‖ ^ 2 + b_bar / (c₁ * (α_tilde - a))
  let β₁ : ℝ := Real.sqrt C₀ + 1
  have hβ₁_pos : 0 < β₁ := by dsimp [β₁, C₀, b_bar]; positivity
  refine ⟨β₁, L_h * (β₁ + b), hβ₁_pos, by positivity, fun t => ?_⟩
  have hx_bound := hsb_bound x₀ M_in (le_of_lt hM_in_pos) (vecPairSignal u r) hur_le
  have hz_bound := hsb_bound z₀ M_in (le_of_lt hM_in_pos) (vecPairSignal v r) hvr_le
  have hf_ball : ∀ (s : Euc n) (w : Euc (m₁ + m₂)),
      ‖s‖ ≤ max (stateBound x₀ M_in) (stateBound z₀ M_in) →
      ‖w‖ ≤ M_in → ‖T.f s w‖ ≤ R_ball := fun s w hs hw => by
    have h1 := norm_map2_sub_le_add hLf s 0 w 0; simp only [sub_zero] at h1
    have h2 : ‖T.f s w‖ ≤ ‖T.f s w - T.f 0 0‖ + ‖T.f 0 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (T.f s w - T.f 0 0) (T.f 0 0)
    dsimp [R_ball]; nlinarith
  have hV_rec : ∀ k : ℕ,
      V (T.stateTraj x₀ (vecPairSignal u r) (k + 1),
         T.stateTraj z₀ (vecPairSignal v r) (k + 1)) ≤
        α_tilde * V (T.stateTraj x₀ (vecPairSignal u r) k,
                     T.stateTraj z₀ (vecPairSignal v r) k) + b_bar * a ^ k := fun k => by
    let xk := T.stateTraj x₀ (vecPairSignal u r) k
    let zk := T.stateTraj z₀ (vecPairSignal v r) k
    let p₁ : Euc n × Euc n := (T.f xk (vecPair (u k) (r k)), T.f zk (vecPair (v k) (r k)))
    let p₂ : Euc n × Euc n := (T.f xk (vecPair (u k) (r k)), T.f zk (vecPair (u k) (r k)))
    have hp_norm : ∀ (a₁ a₂ : Euc n) (w₁ w₂ : Signal m₁),
        (∀ s, ‖vecPairSignal w₁ r s‖ ≤ M_in) → (∀ s, ‖vecPairSignal w₂ r s‖ ≤ M_in) →
        ‖a₁‖ ≤ max (stateBound x₀ M_in) (stateBound z₀ M_in) →
        ‖a₂‖ ≤ max (stateBound x₀ M_in) (stateBound z₀ M_in) →
        ‖((T.f a₁ (vecPair (w₁ k) (r k)), T.f a₂ (vecPair (w₂ k) (r k))) : Euc n × Euc n)‖ ≤
          R_ball := fun a₁ a₂ w₁ w₂ hw₁ hw₂ ha₁' ha₂' => by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨hf_ball a₁ _ ha₁' (by simpa only [vecPairSignal_apply] using hw₁ k),
        hf_ball a₂ _ ha₂' (by simpa only [vecPairSignal_apply] using hw₂ k)⟩
    have hf_diff :
        ‖T.f zk (vecPair (v k) (r k)) - T.f zk (vecPair (u k) (r k))‖ ≤ L_f * (b * a ^ k) := by
      have h1 := norm_map2_sub_le_add hLf zk zk (vecPair (v k) (r k)) (vecPair (u k) (r k))
      rw [sub_self, norm_zero, mul_zero, zero_add, norm_vecPair_sub_same_right,
        norm_sub_rev (v k) (u k)] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (huv k) (le_of_lt hLf_pos))
    have hΔV_bound : V p₁ - V p₂ ≤ b_bar * a ^ k := calc
      V p₁ - V p₂ ≤ |V p₁ - V p₂| := le_abs_self _
      _ ≤ γ_V * ‖p₁ - p₂‖ := hγ_V p₁ p₂
          (hp_norm xk zk u v hur_le hvr_le (le_trans (hx_bound k) (le_max_left _ _))
            (le_trans (hz_bound k) (le_max_right _ _)))
          (hp_norm xk zk u u hur_le hur_le (le_trans (hx_bound k) (le_max_left _ _))
            (le_trans (hz_bound k) (le_max_right _ _)))
      _ ≤ γ_V * (L_f * (b * a ^ k)) := by
          have hp_diff : ‖p₁ - p₂‖ =
              ‖T.f zk (vecPair (v k) (r k)) - T.f zk (vecPair (u k) (r k))‖ := by
            simp [p₁, p₂, Prod.norm_def]
          rw [hp_diff]; exact mul_le_mul_of_nonneg_left hf_diff (le_of_lt hγ_pos)
      _ = b_bar * a ^ k := by dsimp [b_bar]; ring
    have hV_nonneg : 0 ≤ V (xk, zk) := le_trans (by positivity) (hV_bounds xk zk).1
    have hV_p₂ : V p₂ ≤ α_tilde * V (xk, zk) := le_trans (hV_step xk zk (vecPair (u k) (r k)))
      (mul_le_mul_of_nonneg_right hα_le_tilde hV_nonneg)
    rw [System.stateTraj_succ, System.stateTraj_succ, vecPairSignal_apply, vecPairSignal_apply]
    change V p₁ ≤ α_tilde * V (xk, zk) + b_bar * a ^ k
    linarith
  have hVt := v_convergence_explicit_ne
    (Vseq := fun k => V (T.stateTraj x₀ (vecPairSignal u r) k,
                         T.stateTraj z₀ (vecPairSignal v r) k))
    (le_of_lt hα_tilde_pos) (ne_of_gt ha_lt_tilde) hV_rec t
  simp only [System.stateTraj_zero] at hVt
  let xt := T.stateTraj x₀ (vecPairSignal u r) t
  let zt := T.stateTraj z₀ (vecPairSignal v r) t
  have hlow := (hV_bounds xt zt).1
  have hhigh := (hV_bounds x₀ z₀).2
  have hb_bar_pos : 0 < b_bar := by dsimp [b_bar]; positivity
  have hquot_le : (α_tilde ^ t - a ^ t) / (α_tilde - a) ≤ α_tilde ^ t / (α_tilde - a) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg ha₀ t]) (le_of_lt hsub_pos)
  have hstate_sq : ‖xt - zt‖ ^ 2 ≤ C₀ * α_tilde ^ t := by
    rw [← div_le_div_iff_of_pos_right hc₁, mul_div_cancel_left₀ _ (ne_of_gt hc₁)] at hlow
    calc ‖xt - zt‖ ^ 2 ≤ V (xt, zt) / c₁ := hlow
      _ ≤ (α_tilde ^ t * V (x₀, z₀) +
            b_bar * ((α_tilde ^ t - a ^ t) / (α_tilde - a))) / c₁ :=
          div_le_div_of_nonneg_right hVt (le_of_lt hc₁)
      _ ≤ (α_tilde ^ t * (c₂ * ‖x₀ - z₀‖ ^ 2) + b_bar * (α_tilde ^ t / (α_tilde - a))) / c₁ :=
          div_le_div_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left hhigh (pow_nonneg (le_of_lt hα_tilde_pos) t))
            (mul_le_mul_of_nonneg_left hquot_le (le_of_lt hb_bar_pos))) (le_of_lt hc₁)
      _ = C₀ * α_tilde ^ t := by dsimp [C₀]; field_simp [ne_of_gt hc₁, ne_of_gt hsub_pos]
  have hstate_conv : ‖xt - zt‖ ≤ β₁ * σ₁ ^ t := by
    have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hpow_sq : (σ₁ ^ t) ^ 2 = α_tilde ^ t := by
      dsimp [σ₁]; rw [← pow_mul, mul_comm t 2, pow_mul, Real.sq_sqrt (le_of_lt hα_tilde_pos)]
    have hsqrt : ‖xt - zt‖ ≤ Real.sqrt C₀ * σ₁ ^ t := by
      rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hσ₁_nonneg t))]
      exact Real.sqrt_le_sqrt (by
        calc ‖xt - zt‖ ^ 2 ≤ C₀ * α_tilde ^ t := hstate_sq
          _ = (Real.sqrt C₀ * σ₁ ^ t) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC₀_nonneg, hpow_sq])
    exact le_trans hsqrt (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hσ₁_nonneg t))
  exact ⟨hstate_conv, outputTraj_exp_of_stateTraj_exp hLh (le_of_lt hβ₁_pos) hσ₁_nonneg
    (le_of_lt hb) ha₀ huv t hstate_conv⟩

/-- **Lemma 5 (`lem:exp-convergence`, `proof.tex` lines 64–80)**:
For a contracting system `T` with Lipschitz dynamics `f, h`, fixed bounded input `r`, and
bounded exponentially converging inputs `u, v` (`‖u_t - v_t‖ ≤ b a^t`), the state and output
trajectories exponentially converge to each other with overshoots `β₁, β₂ : ℝ^n × ℝ^n → ℝ⁺`
and decay rates `σ₁, σ₂ ∈ [0, 1)`. -/
theorem lem_exp_convergence {n m₁ m₂ p : ℕ} {T : System n (m₁ + m₂) p}
    (hT : IsContracting T)
    (hf : IsLipschitzMap (fun xur : Euc n × Euc (m₁ + m₂) => T.f xur.1 xur.2))
    (hh : IsLipschitzMap (fun xur : Euc n × Euc (m₁ + m₂) => T.h xur.1 xur.2))
    {r : Signal m₂} (hr : IsBoundedSignal r)
    {u v : Signal m₁} (hu : IsBoundedSignal u) (hv : IsBoundedSignal v)
    {b a : ℝ} (hb : 0 < b) (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (huv : ∀ t : ℕ, ‖u t - v t‖ ≤ b * a ^ t) :
    ∃ (β₁ β₂ : Euc n × Euc n → ℝ) (σ₁ σ₂ : ℝ),
      (∀ x₀ z₀ : Euc n, 0 < β₁ (x₀, z₀) ∧ 0 < β₂ (x₀, z₀)) ∧
      0 ≤ σ₁ ∧ σ₁ < 1 ∧ 0 ≤ σ₂ ∧ σ₂ < 1 ∧
      ∀ (x₀ z₀ : Euc n) (t : ℕ),
        ‖T.stateTraj x₀ (vecPairSignal u r) t -
          T.stateTraj z₀ (vecPairSignal v r) t‖ ≤ β₁ (x₀, z₀) * σ₁ ^ t ∧
        ‖T.outputTraj x₀ (vecPairSignal u r) t -
          T.outputTraj z₀ (vecPairSignal v r) t‖ ≤ β₂ (x₀, z₀) * σ₂ ^ t := by
  obtain ⟨σ₁, σ₂, hσ₁₀, hσ₁₁, hσ₂₀, hσ₂₁, hunif⟩ :=
    lem_exp_convergence_uniform_rate hT hf hh ha₀ ha₁
  have hex : ∀ p : Euc n × Euc n,
      ∃ (β₁ β₂ : ℝ), 0 < β₁ ∧ 0 < β₂ ∧ ∀ t : ℕ,
        ‖T.stateTraj p.1 (vecPairSignal u r) t -
          T.stateTraj p.2 (vecPairSignal v r) t‖ ≤ β₁ * σ₁ ^ t ∧
        ‖T.outputTraj p.1 (vecPairSignal u r) t -
          T.outputTraj p.2 (vecPairSignal v r) t‖ ≤ β₂ * σ₂ ^ t :=
    fun p => hunif r hr u v hu hv b hb huv p.1 p.2
  refine ⟨fun p => (hex p).choose, fun p => (hex p).choose_spec.choose, σ₁, σ₂,
    fun x₀ z₀ => ⟨(hex (x₀, z₀)).choose_spec.choose_spec.1,
      (hex (x₀, z₀)).choose_spec.choose_spec.2.1⟩,
    hσ₁₀, hσ₁₁, hσ₂₀, hσ₂₁, fun x₀ z₀ t =>
      (hex (x₀, z₀)).choose_spec.choose_spec.2.2 t⟩

/-! ## Part 2: Unbounded `k`-Step Block-Contraction Convergence -/

private theorem norm_vecPairSignal_shift_sub_le {m₁ m₂ : ℕ} (r : Signal m₂) {u v : Signal m₁}
    {b a : ℝ} (hb : 0 ≤ b) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (huv : ∀ s : ℕ, ‖u s - v s‖ ≤ b * a ^ s) (t s : ℕ) :
    ‖vecPairSignal u r (t + s) - vecPairSignal v r (t + s)‖ ≤ b * a ^ t := by
  rw [vecPairSignal_apply, vecPairSignal_apply, norm_vecPair_sub_same_right]
  calc ‖u (t + s) - v (t + s)‖ ≤ b * a ^ (t + s) := huv (t + s)
    _ = (b * a ^ t) * a ^ s := by rw [pow_add]; ring
    _ ≤ (b * a ^ t) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ ha₀ ha₁) (mul_nonneg hb (pow_nonneg ha₀ t))
    _ = b * a ^ t := mul_one _

/-- `k`-step block contraction inequality without any boundedness assumptions on `r, u, v`:
choosing `k` so that `β σ^k ≤ 1 / 2` in `lem_contracting_uniform`, we obtain
`‖x_{t+k} - z_{t+k}‖ ≤ (1 / 2) ‖x_t - z_t‖ + C_k b a^t` for all `t ∈ ℕ`. -/
theorem norm_stateTraj_block_step {n m₁ m₂ p : ℕ} (T : System n (m₁ + m₂) p)
    {β σ L_f : ℝ}
    (hunif : ∀ (w : Signal (m₁ + m₂)) (a₀ b₀ : Euc n) (s : ℕ),
      ‖T.stateTraj a₀ w s - T.stateTraj b₀ w s‖ ≤ β * σ ^ s * ‖a₀ - b₀‖)
    (k : ℕ) (hk_half : β * σ ^ k ≤ 1 / 2)
    (hf : IsLipschitzMapWith L_f (fun xur : Euc n × Euc (m₁ + m₂) => T.f xur.1 xur.2))
    (r : Signal m₂) {u v : Signal m₁} {b a : ℝ} (hb : 0 ≤ b) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (huv : ∀ s : ℕ, ‖u s - v s‖ ≤ b * a ^ s) (x₀ z₀ : Euc n) (t : ℕ) :
    ‖T.stateTraj x₀ (vecPairSignal u r) (t + k) -
      T.stateTraj z₀ (vecPairSignal v r) (t + k)‖ ≤
      (1 / 2 : ℝ) * ‖T.stateTraj x₀ (vecPairSignal u r) t -
        T.stateTraj z₀ (vecPairSignal v r) t‖ +
        (∑ j ∈ Finset.range k, L_f ^ (j + 1)) * b * a ^ t := by
  rw [T.stateTraj_add x₀ (vecPairSignal u r) t k, T.stateTraj_add z₀ (vecPairSignal v r) t k]
  let xt := T.stateTraj x₀ (vecPairSignal u r) t
  let zt := T.stateTraj z₀ (vecPairSignal v r) t
  let ut : Signal (m₁ + m₂) := fun s => vecPairSignal u r (t + s)
  let vt : Signal (m₁ + m₂) := fun s => vecPairSignal v r (t + s)
  have h1 : ‖T.stateTraj xt ut k - T.stateTraj zt ut k‖ ≤ (1 / 2 : ℝ) * ‖xt - zt‖ :=
    le_trans (hunif ut xt zt k) (mul_le_mul_of_nonneg_right hk_half (norm_nonneg _))
  have h2 := norm_stateTraj_sub_le_of_lipschitz T hf zt zt k
    (fun s _ => norm_vecPairSignal_shift_sub_le r hb ha₀ ha₁ huv t s)
  simp only [sub_self, norm_zero, mul_zero, zero_add] at h2
  calc ‖T.stateTraj xt ut k - T.stateTraj zt vt k‖
      ≤ ‖T.stateTraj xt ut k - T.stateTraj zt ut k‖ +
          ‖T.stateTraj zt ut k - T.stateTraj zt vt k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 / 2 : ℝ) * ‖xt - zt‖ +
          (∑ j ∈ Finset.range k, L_f ^ (j + 1)) * (b * a ^ t) := add_le_add h1 h2
    _ = (1 / 2 : ℝ) * ‖xt - zt‖ +
          (∑ j ∈ Finset.range k, L_f ^ (j + 1)) * b * a ^ t := by ring

/-- Unbounded exponential convergence for contracting systems with Lipschitz `f, h`:
holds for ALL inputs `r : Signal m₂` and `u, v : Signal m₁` without any `IsBoundedSignal`
hypotheses, with uniform rates `σ₁, σ₂ ∈ [0, 1)` and overshoot functions
`β₁, β₂ : ℝ^n × ℝ^n → ℝ → ℝ` depending only on `T, a`, the initial conditions `(x₀, z₀)`,
and the input-difference prefactor `b` (independent of `r, u, v`). -/
theorem lem_exp_convergence_unbounded {n m₁ m₂ p : ℕ} {T : System n (m₁ + m₂) p}
    (hT : IsContracting T)
    (hf : IsLipschitzMap (fun xur : Euc n × Euc (m₁ + m₂) => T.f xur.1 xur.2))
    (hh : IsLipschitzMap (fun xur : Euc n × Euc (m₁ + m₂) => T.h xur.1 xur.2))
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∃ (σ₁ σ₂ : ℝ) (β₁ β₂ : Euc n × Euc n → ℝ → ℝ),
      0 ≤ σ₁ ∧ σ₁ < 1 ∧ 0 ≤ σ₂ ∧ σ₂ < 1 ∧
      (∀ (x₀ z₀ : Euc n) (b : ℝ), 0 < b → 0 ≤ β₁ (x₀, z₀) b ∧ 0 ≤ β₂ (x₀, z₀) b) ∧
      ∀ (r : Signal m₂) (u v : Signal m₁) (b : ℝ),
        0 < b → (∀ t : ℕ, ‖u t - v t‖ ≤ b * a ^ t) →
        ∀ (x₀ z₀ : Euc n) (t : ℕ),
          ‖T.stateTraj x₀ (vecPairSignal u r) t -
            T.stateTraj z₀ (vecPairSignal v r) t‖ ≤ β₁ (x₀, z₀) b * σ₁ ^ t ∧
          ‖T.outputTraj x₀ (vecPairSignal u r) t -
            T.outputTraj z₀ (vecPairSignal v r) t‖ ≤ β₂ (x₀, z₀) b * σ₂ ^ t := by
  obtain ⟨β, σ, _, hσ₀, hσ₁, hunif⟩ := lem_contracting_uniform hT
  obtain ⟨k, hk₁, hk_half⟩ := exists_pow_mul_le_half β hσ₀ hσ₁
  rw [isLipschitzMap_def] at hf hh
  rcases hf with ⟨L_f, hLf⟩; rcases hh with ⟨L_h, hLh⟩
  have hLf_pos : 0 < L_f := ((isLipschitzMapWith_def _ _).mp hLf).1
  have hLh_pos : 0 < L_h := ((isLipschitzMapWith_def _ _).mp hLh).1
  let C_k : ℝ := ∑ j ∈ Finset.range k, L_f ^ (j + 1)
  let B_k : ℝ := ∑ j ∈ Finset.range k, L_f ^ j
  have hCk_nonneg : 0 ≤ C_k := Finset.sum_nonneg (fun j _ => by positivity)
  have hBk_nonneg : 0 ≤ B_k := Finset.sum_nonneg (fun j _ => by positivity)
  have hak_nonneg : 0 ≤ a ^ k := pow_nonneg ha₀ k
  have hak_lt_one : a ^ k < 1 := pow_lt_one₀ ha₀ ha₁ (by omega)
  let α_blk : ℝ := (max (1 / 2 : ℝ) (a ^ k) + 1) / 2
  have hmax_lt_one : max (1 / 2 : ℝ) (a ^ k) < 1 := max_lt (by norm_num) hak_lt_one
  have hmax_lt_blk : max (1 / 2 : ℝ) (a ^ k) < α_blk := by dsimp [α_blk]; linarith
  have hhalf_le_blk : (1 / 2 : ℝ) ≤ α_blk :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmax_lt_blk)
  have hak_lt_blk : a ^ k < α_blk := lt_of_le_of_lt (le_max_right _ _) hmax_lt_blk
  have hα_blk_lt_one : α_blk < 1 := by dsimp [α_blk]; linarith
  have hα_blk_pos : 0 < α_blk := by linarith
  have hsub_pos : 0 < α_blk - a ^ k := sub_pos.mpr hak_lt_blk
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let σ₁ : ℝ := α_blk ^ ((k : ℝ)⁻¹)
  have hσ₁_nonneg : 0 ≤ σ₁ := le_of_lt (Real.rpow_pos_of_pos hα_blk_pos _)
  have hσ₁_lt_one : σ₁ < 1 :=
    Real.rpow_lt_one (le_of_lt hα_blk_pos) hα_blk_lt_one (inv_pos.mpr hk_real_pos)
  have hσ₁_pow_k : σ₁ ^ k = α_blk := by
    dsimp [σ₁]
    rw [← Real.rpow_natCast (α_blk ^ (k : ℝ)⁻¹) k, ← Real.rpow_mul (le_of_lt hα_blk_pos),
      inv_mul_cancel₀ (ne_of_gt hk_real_pos), Real.rpow_one]
  let D : Euc n × Euc n → ℝ → ℝ := fun p b => ‖p.1 - p.2‖ + C_k * b / (α_blk - a ^ k)
  let β₁ : Euc n × Euc n → ℝ → ℝ := fun p b => (B_k * D p b + C_k * b) * α_blk⁻¹
  let β₂ : Euc n × Euc n → ℝ → ℝ := fun p b => L_h * (β₁ p b + b)
  have hD_nonneg : ∀ (x₀ z₀ : Euc n) (b : ℝ), 0 < b → 0 ≤ D (x₀, z₀) b := fun x₀ z₀ b hb =>
    add_nonneg (norm_nonneg _)
      (div_nonneg (mul_nonneg hCk_nonneg (le_of_lt hb)) (le_of_lt hsub_pos))
  have hβ₁_nonneg : ∀ (x₀ z₀ : Euc n) (b : ℝ), 0 < b → 0 ≤ β₁ (x₀, z₀) b := fun x₀ z₀ b hb =>
    mul_nonneg (add_nonneg (mul_nonneg hBk_nonneg (hD_nonneg x₀ z₀ b hb))
      (mul_nonneg hCk_nonneg (le_of_lt hb))) (inv_nonneg.mpr (le_of_lt hα_blk_pos))
  refine ⟨σ₁, max σ₁ a, β₁, β₂, hσ₁_nonneg, hσ₁_lt_one, le_trans hσ₁_nonneg (le_max_left _ _),
    max_lt hσ₁_lt_one ha₁, fun x₀ z₀ b hb => ⟨hβ₁_nonneg x₀ z₀ b hb,
      mul_nonneg (le_of_lt hLh_pos) (add_nonneg (hβ₁_nonneg x₀ z₀ b hb) (le_of_lt hb))⟩, ?_⟩
  intro r u v b hb huv x₀ z₀ t
  let x := T.stateTraj x₀ (vecPairSignal u r)
  let z := T.stateTraj z₀ (vecPairSignal v r)
  let W : ℕ → ℝ := fun m => ‖x (m * k) - z (m * k)‖
  have hW_rec : ∀ m : ℕ, W (m + 1) ≤ α_blk * W m + (C_k * b) * (a ^ k) ^ m := fun m => by
    dsimp [W]; rw [Nat.succ_mul]
    have hstep := norm_stateTraj_block_step T hunif k hk_half hLf r
      (le_of_lt hb) ha₀ (le_of_lt ha₁) huv x₀ z₀ (m * k)
    have h1 := mul_le_mul_of_nonneg_right hhalf_le_blk (norm_nonneg (x (m * k) - z (m * k)))
    have h2 : C_k * b * a ^ (m * k) = (C_k * b) * (a ^ k) ^ m := by
      rw [mul_comm m k, pow_mul, mul_assoc]
    linarith
  have hW_bound : ∀ m : ℕ, W m ≤ D (x₀, z₀) b * α_blk ^ m := fun m => by
    have hne_rec := v_convergence_explicit_ne (Vseq := W) (le_of_lt hα_blk_pos)
      (ne_of_gt hak_lt_blk) hW_rec m
    have hW0 : W 0 = ‖x₀ - z₀‖ := by simp [W, x, z]
    have hquot : (α_blk ^ m - (a ^ k) ^ m) / (α_blk - a ^ k) ≤ α_blk ^ m / (α_blk - a ^ k) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg hak_nonneg m]) (le_of_lt hsub_pos)
    calc W m ≤ α_blk ^ m * W 0 + (C_k * b) * ((α_blk ^ m - (a ^ k) ^ m) / (α_blk - a ^ k)) :=
          hne_rec
      _ ≤ α_blk ^ m * ‖x₀ - z₀‖ + (C_k * b) * (α_blk ^ m / (α_blk - a ^ k)) := by
          rw [hW0]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hquot
            (mul_nonneg hCk_nonneg (le_of_lt hb)))
      _ = D (x₀, z₀) b * α_blk ^ m := by dsimp [D]; ring
  have hstate_conv : ‖x t - z t‖ ≤ β₁ (x₀, z₀) b * σ₁ ^ t := by
    let m : ℕ := t / k; let rem : ℕ := t % k
    have hdiv : m * k + rem = t := by dsimp [m, rem]; rw [mul_comm, Nat.div_add_mod]
    have hrem_lt : rem < k := Nat.mod_lt t (by omega)
    have hLrem : L_f ^ rem ≤ B_k :=
      Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_range.mpr hrem_lt)
    have hCrem : ∑ j ∈ Finset.range rem, L_f ^ (j + 1) ≤ C_k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hrem_lt))
        (fun j _ _ => by positivity)
    have ht_le : t ≤ k * (m + 1) := by
      calc t = m * k + rem := hdiv.symm
        _ ≤ m * k + k := Nat.add_le_add_left (le_of_lt hrem_lt) _
        _ = k * (m + 1) := by ring
    have hpow_σ₁ : α_blk ^ m * α_blk ≤ σ₁ ^ t := by
      calc α_blk ^ m * α_blk = α_blk ^ (m + 1) := (pow_succ α_blk m).symm
        _ = (σ₁ ^ k) ^ (m + 1) := by rw [hσ₁_pow_k]
        _ = σ₁ ^ (k * (m + 1)) := by rw [← pow_mul]
        _ ≤ σ₁ ^ t := pow_le_pow_of_le_one hσ₁_nonneg (le_of_lt hσ₁_lt_one) ht_le
    have hαm_le : α_blk ^ m ≤ α_blk⁻¹ * σ₁ ^ t := by
      calc α_blk ^ m = (α_blk ^ m * α_blk) * α_blk⁻¹ := by field_simp [ne_of_gt hα_blk_pos]
        _ ≤ σ₁ ^ t * α_blk⁻¹ :=
            mul_le_mul_of_nonneg_right hpow_σ₁ (inv_nonneg.mpr (le_of_lt hα_blk_pos))
        _ = α_blk⁻¹ * σ₁ ^ t := mul_comm _ _
    have hamk_le : a ^ (m * k) ≤ α_blk ^ m := by
      rw [mul_comm m k, pow_mul]; exact pow_le_pow_left₀ hak_nonneg (le_of_lt hak_lt_blk) m
    have hrem_step := norm_stateTraj_sub_le_of_lipschitz T hLf (x (m * k)) (z (m * k)) rem
      (fun s _ => norm_vecPairSignal_shift_sub_le r (le_of_lt hb) ha₀
        (le_of_lt ha₁) huv (m * k) s)
    have hxt_eq : x t = T.stateTraj (x (m * k)) (fun s => vecPairSignal u r (m * k + s)) rem := by
      dsimp [x]; conv_lhs => rw [← hdiv, T.stateTraj_add x₀ (vecPairSignal u r) (m * k) rem]
    have hzt_eq : z t = T.stateTraj (z (m * k)) (fun s => vecPairSignal v r (m * k + s)) rem := by
      dsimp [z]; conv_lhs => rw [← hdiv, T.stateTraj_add z₀ (vecPairSignal v r) (m * k) rem]
    calc ‖x t - z t‖
        ≤ L_f ^ rem * W m + (∑ j ∈ Finset.range rem, L_f ^ (j + 1)) * (b * a ^ (m * k)) := by
          rw [hxt_eq, hzt_eq]; exact hrem_step
      _ ≤ B_k * (D (x₀, z₀) b * α_blk ^ m) + C_k * (b * α_blk ^ m) :=
          add_le_add (mul_le_mul hLrem (hW_bound m) (norm_nonneg _) hBk_nonneg)
            (mul_le_mul hCrem (mul_le_mul_of_nonneg_left hamk_le (le_of_lt hb))
              (mul_nonneg (le_of_lt hb) (pow_nonneg ha₀ (m * k))) hCk_nonneg)
      _ = (B_k * D (x₀, z₀) b + C_k * b) * α_blk ^ m := by ring
      _ ≤ (B_k * D (x₀, z₀) b + C_k * b) * (α_blk⁻¹ * σ₁ ^ t) := mul_le_mul_of_nonneg_left hαm_le
          (add_nonneg (mul_nonneg hBk_nonneg (hD_nonneg x₀ z₀ b hb))
            (mul_nonneg hCk_nonneg (le_of_lt hb)))
      _ = β₁ (x₀, z₀) b * σ₁ ^ t := by dsimp [β₁]; ring
  exact ⟨hstate_conv, outputTraj_exp_of_stateTraj_exp hLh (hβ₁_nonneg x₀ z₀ b hb) hσ₁_nonneg
    (le_of_lt hb) ha₀ huv t hstate_conv⟩

private noncomputable def compInputSystem {n m₁ m₂ p : ℕ} (T : System n m₁ p)
    (φ : Euc m₂ → Euc m₁) : System n m₂ p where
  f x u := T.f x (φ u)
  h x u := T.h x (φ u)

private theorem compInputSystem_stateTraj {n m₁ m₂ p : ℕ} (T : System n m₁ p)
    (φ : Euc m₂ → Euc m₁) (x₀ : Euc n) {u' : Signal m₂} {u : Signal m₁}
    (hφ : ∀ t : ℕ, φ (u' t) = u t) (t : ℕ) :
    (compInputSystem T φ).stateTraj x₀ u' t = T.stateTraj x₀ u t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [System.stateTraj_succ, System.stateTraj_succ, ih]; simp [compInputSystem, hφ t]

private theorem compInputSystem_outputTraj {n m₁ m₂ p : ℕ} (T : System n m₁ p)
    (φ : Euc m₂ → Euc m₁) (x₀ : Euc n) {u' : Signal m₂} {u : Signal m₁}
    (hφ : ∀ t : ℕ, φ (u' t) = u t) (t : ℕ) :
    (compInputSystem T φ).outputTraj x₀ u' t = T.outputTraj x₀ u t := by
  rw [System.outputTraj_apply, System.outputTraj_apply, compInputSystem_stateTraj T φ x₀ hφ t]
  simp [compInputSystem, hφ t]

private theorem compInputSystem_isContracting {n m₁ m₂ p : ℕ} {T : System n m₁ p}
    (hT : IsContracting T) (φ : Euc m₂ → Euc m₁) : IsContracting (compInputSystem T φ) := by
  rw [isContracting_iff_step] at hT ⊢
  rcases hT with ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, hbounds, hstep⟩
  exact ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, hbounds, fun x₁ x₂ u => hstep x₁ x₂ (φ u)⟩

private theorem isLipschitzMap_compInput {n m₁ m₂ q : ℕ} {g : Euc n → Euc m₁ → Euc q}
    {φ : Euc m₂ → Euc m₁} (hφ : ∀ a b : Euc m₂, ‖φ a - φ b‖ ≤ ‖a - b‖)
    (hg : IsLipschitzMap (fun xu : Euc n × Euc m₁ => g xu.1 xu.2)) :
    IsLipschitzMap (fun xu' : Euc n × Euc m₂ => g xu'.1 (φ xu'.2)) := by
  rw [isLipschitzMap_def] at hg ⊢; rcases hg with ⟨L, hL⟩
  rw [isLipschitzMapWith_def] at hL; rcases hL with ⟨hL_pos, hL⟩
  refine ⟨L, ?_⟩; rw [isLipschitzMapWith_def]; refine ⟨hL_pos, fun a₁ b₁ => ?_⟩
  calc ‖g a₁.1 (φ a₁.2) - g b₁.1 (φ b₁.2)‖
      ≤ L * max ‖a₁.1 - b₁.1‖ ‖φ a₁.2 - φ b₁.2‖ := hL (a₁.1, φ a₁.2) (b₁.1, φ b₁.2)
    _ ≤ L * max ‖a₁.1 - b₁.1‖ ‖a₁.2 - b₁.2‖ :=
        mul_le_mul_of_nonneg_left (max_le_max_left _ (hφ a₁.2 b₁.2)) (le_of_lt hL_pos)
    _ = L * ‖a₁ - b₁‖ := by rw [Prod.norm_def]; rfl

/-- Right-input unbounded exponential convergence: same conclusion as
`lem_exp_convergence_unbounded`, with the fixed signal `r` in the first input slot and
exponentially converging signals `u, v` in the second input slot, and overshoot functions
`β₁, β₂` independent of `r, u, v`. -/
theorem lem_exp_convergence_right_unbounded {n m₁ m₂ p : ℕ} {T : System n (m₁ + m₂) p}
    (hT : IsContracting T)
    (hf : IsLipschitzMap (fun xru : Euc n × Euc (m₁ + m₂) => T.f xru.1 xru.2))
    (hh : IsLipschitzMap (fun xru : Euc n × Euc (m₁ + m₂) => T.h xru.1 xru.2))
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∃ (σ₁ σ₂ : ℝ) (β₁ β₂ : Euc n × Euc n → ℝ → ℝ),
      0 ≤ σ₁ ∧ σ₁ < 1 ∧ 0 ≤ σ₂ ∧ σ₂ < 1 ∧
      (∀ (x₀ z₀ : Euc n) (b : ℝ), 0 < b → 0 ≤ β₁ (x₀, z₀) b ∧ 0 ≤ β₂ (x₀, z₀) b) ∧
      ∀ (r : Signal m₁) (u v : Signal m₂) (b : ℝ),
        0 < b → (∀ t : ℕ, ‖u t - v t‖ ≤ b * a ^ t) →
        ∀ (x₀ z₀ : Euc n) (t : ℕ),
          ‖T.stateTraj x₀ (vecPairSignal r u) t -
            T.stateTraj z₀ (vecPairSignal r v) t‖ ≤ β₁ (x₀, z₀) b * σ₁ ^ t ∧
          ‖T.outputTraj x₀ (vecPairSignal r u) t -
            T.outputTraj z₀ (vecPairSignal r v) t‖ ≤ β₂ (x₀, z₀) b * σ₂ ^ t := by
  let φ : Euc (m₂ + m₁) → Euc (m₁ + m₂) := fun ur => vecPair (vecSnd ur) (vecFst ur)
  have hφ_lip : ∀ a₁ b₁ : Euc (m₂ + m₁), ‖φ a₁ - φ b₁‖ ≤ ‖a₁ - b₁‖ := fun a₁ b₁ => by
    have hswap : ∀ w : Euc (m₂ + m₁), ‖φ w‖ = ‖w‖ := fun w => by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg w)]
      congr 1; rw [norm_vecPair_sq, norm_sq_eq_vecFst_add_vecSnd, add_comm]
    have hsub : φ a₁ - φ b₁ = φ (a₁ - b₁) := by simp [φ, vecPair_sub]
    rw [hsub, hswap]
  have hφ_sig : ∀ (r : Signal m₁) (w : Signal m₂) (t : ℕ),
      φ (vecPairSignal w r t) = vecPairSignal r w t := fun r w t => by simp [φ]
  obtain ⟨σ₁, σ₂, β₁, β₂, hσ₁₀, hσ₁₁, hσ₂₀, hσ₂₁, hβ_nn, hconv⟩ :=
    lem_exp_convergence_unbounded (compInputSystem_isContracting hT φ)
      (isLipschitzMap_compInput hφ_lip hf) (isLipschitzMap_compInput hφ_lip hh) ha₀ ha₁
  refine ⟨σ₁, σ₂, β₁, β₂, hσ₁₀, hσ₁₁, hσ₂₀, hσ₂₁, hβ_nn, fun r u v b hb huv x₀ z₀ t => ?_⟩
  simpa only [compInputSystem_stateTraj T φ _ (hφ_sig r u),
    compInputSystem_stateTraj T φ _ (hφ_sig r v),
    compInputSystem_outputTraj T φ _ (hφ_sig r u),
    compInputSystem_outputTraj T φ _ (hφ_sig r v)] using hconv r u v b hb huv x₀ z₀ t

/-- Single-input unbounded exponential convergence for a contracting system `T : System n m p`
with Lipschitz `f, h`, derived from `lem_exp_convergence_unbounded` via `m + 0` extension,
with overshoot functions `β₁, β₂` independent of `u, v`. -/
theorem lem_exp_convergence_single_unbounded {n m p : ℕ} {T : System n m p}
    (hT : IsContracting T)
    (hf : IsLipschitzMap (fun xu : Euc n × Euc m => T.f xu.1 xu.2))
    (hh : IsLipschitzMap (fun xu : Euc n × Euc m => T.h xu.1 xu.2))
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∃ (σ₁ σ₂ : ℝ) (β₁ β₂ : Euc n × Euc n → ℝ → ℝ),
      0 ≤ σ₁ ∧ σ₁ < 1 ∧ 0 ≤ σ₂ ∧ σ₂ < 1 ∧
      (∀ (x₀ z₀ : Euc n) (b : ℝ), 0 < b → 0 ≤ β₁ (x₀, z₀) b ∧ 0 ≤ β₂ (x₀, z₀) b) ∧
      ∀ (u v : Signal m) (b : ℝ),
        0 < b → (∀ t : ℕ, ‖u t - v t‖ ≤ b * a ^ t) →
        ∀ (x₀ z₀ : Euc n) (t : ℕ),
          ‖T.stateTraj x₀ u t - T.stateTraj z₀ v t‖ ≤ β₁ (x₀, z₀) b * σ₁ ^ t ∧
          ‖T.outputTraj x₀ u t - T.outputTraj z₀ v t‖ ≤ β₂ (x₀, z₀) b * σ₂ ^ t := by
  have hφ_lip : ∀ a₁ b₁ : Euc (m + 0), ‖vecFst a₁ - vecFst b₁‖ ≤ ‖a₁ - b₁‖ := fun a₁ b₁ => by
    rw [← vecFst_sub]; exact norm_vecFst_le _
  have hφ_sig : ∀ (w : Signal m) (t : ℕ), vecFst (vecPairSignal w (0 : Signal 0) t) = w t :=
    fun w t => by simp
  obtain ⟨σ₁, σ₂, β₁, β₂, hσ₁₀, hσ₁₁, hσ₂₀, hσ₂₁, hβ_nn, hconv⟩ :=
    lem_exp_convergence_unbounded (compInputSystem_isContracting hT vecFst)
      (isLipschitzMap_compInput hφ_lip hf) (isLipschitzMap_compInput hφ_lip hh) ha₀ ha₁
  refine ⟨σ₁, σ₂, β₁, β₂, hσ₁₀, hσ₁₁, hσ₂₀, hσ₂₁, hβ_nn, fun u v b hb huv x₀ z₀ t => ?_⟩
  simpa only [compInputSystem_stateTraj T vecFst _ (hφ_sig u),
    compInputSystem_stateTraj T vecFst _ (hφ_sig v),
    compInputSystem_outputTraj T vecFst _ (hφ_sig u),
    compInputSystem_outputTraj T vecFst _ (hφ_sig v)] using hconv 0 u v b hb huv x₀ z₀ t

end Papers.arxiv_2304_06193
