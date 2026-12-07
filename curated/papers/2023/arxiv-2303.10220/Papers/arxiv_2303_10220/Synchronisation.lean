module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar Malangadan, Gaurav Raina, and Debayani
   Ghosh, "Synchronisation in TCP networks with Drop-Tail Queues", arXiv:2303.10220 (v1),
   https://arxiv.org/abs/2303.10220. Dedicated to the public domain (2023) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10220.CoupledFluid
public import PaperLib.Dynamics.Flow.CoupledOscillator.EarlStrogatz
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Synchronisation and Spectral Stability of Coupled TCP Phase Oscillators

Formalization of Sections 5.1 and 5.2 of Nizar Malangadan, Gaurav Raina, and Debayani Ghosh,
*Synchronisation in TCP networks with Drop-Tail Queues* (`arXiv:2303.10220v1`,
`template.tex`). All results in this module are proved under
standard Lean axioms.

## Main declarations

- **Synchronised Trajectories & Kuramoto Order Parameter**: `syncPhaseTrajectory`,
  `hasDerivAt_syncPhaseTrajectory`, `kuramotoMeanField_two_eq_cos_mul_exp`,
  `kuramotoMeanField_syncPhaseTrajectory`, `kuramotoOrderParam_syncPhaseTrajectory_abs`,
  `kuramotoOrderParam_syncPhaseTrajectory`, `phaseCoherence_strictAntiOn_Icc`,
  `cos_half_lt_cos_half_of_lt`.
- **Small-Buffer Synchronisation & Genuine Linearization**: `smallEquallyCoupledRHS_sub_eq`,
  `small_phase_diff_steady_state`, `smallEquallyCoupledRHS_sub_syncPhaseTrajectory`,
  `thm1_small_buffer_synchronisation`, `small_buffer_synchronisation_iff`,
  `thm1_small_buffer_synchronisation_equal_freq`, `small_sync_omega_of_zero_phase`,
  `proof_line1091_ne_relOmega2_of_nc_ne_one`, `smallSyncLinA`, `smallSyncLinB`,
  `smallSyncInPhaseLinA`, `smallSyncInPhaseLinB`, `hasDerivAt_smallEquallyCoupledRHS_sync`,
  `hasDerivAt_smallEquallyCoupledRHS_inPhase`, `IsSmallSyncSpectrallyStable`,
  `IsSmallInPhaseSpectrallyStable`, `smallEquallyCoupledRHS_inPhase_eq_earlStrogatzRHS`,
  `isEarlStrogatzSpectrallyStable_small_iff`, `isSmallInPhaseSpectrallyStable_of_two_mul_le`,
  `neg_mul_cos_pos_of_isSmallInPhaseSpectrallyStable`,
  `not_isSmallInPhaseSpectrallyStable_of_core_le_edge`,
  `not_isSmallInPhaseSpectrallyStable_hopf_witness`.
- **Small-Buffer Critical Coupling & High-Coupling Limits**: `small_critical_coupling_lower_bound`,
  `not_exists_small_sync_of_lt_critical`, `small_large_coupling_sin_phi_tendsto_zero`,
  `small_large_coupling_phi_tendsto_zero`, `small_high_coupling_freq_eq_pi_div_tau`,
  `small_large_coupling_omega_tendsto_pi_div_tau`.
- **Intermediate-Buffer Synchronisation & Earl--Strogatz Stability**:
  `interEquallyCoupledRHS_sub_eq`, `inter_phase_diff_steady_state`,
  `thm2_inter_buffer_synchronisation`, `inter_buffer_synchronisation_iff`,
  `thm2_inter_buffer_synchronisation_equal_freq`, `inter_sync_omega_of_zero_phase`,
  `interEquallyCoupledRHS_eq_earlStrogatzRHS`, `interSyncLinA`, `interSyncLinB`,
  `hasDerivAt_interEquallyCoupledRHS_sync`, `hasDerivAt_interEquallyCoupledRHS_inPhase`,
  `IsInterSyncSpectrallyStable`, `IsInterInPhaseSpectrallyStable`,
  `isInterInPhaseSpectrallyStable_iff`, `not_isInterSyncSpectrallyStable_outOfPhase_witness`,
  `inter_critical_coupling_lower_bound`, `not_exists_inter_sync_of_lt_critical`,
  `inter_large_coupling_sin_phi_tendsto_zero`, `inter_large_coupling_phi_tendsto_zero`,
  `inter_high_coupling_freq_eq_pi_div_tau`, `inter_large_coupling_omega_tendsto_pi_div_tau`.

## Source correspondence

- Section 5.1, Theorem 5.1.1, Eqs. (29)--(32) (`\label{eq:relOmega1}`, lines 1029--1135):
  `syncPhaseTrajectory`, `kuramotoMeanField_syncPhaseTrajectory`,
  `kuramotoOrderParam_syncPhaseTrajectory`, `phaseCoherence_strictAntiOn_Icc`,
  `smallEquallyCoupledRHS_sub_eq`, `small_phase_diff_steady_state`,
  `small_buffer_synchronisation_iff`, `thm1_small_buffer_synchronisation`,
  `thm1_small_buffer_synchronisation_equal_freq`, `smallSyncLinA`, `smallSyncLinB`,
  `smallSyncInPhaseLinA`, `smallSyncInPhaseLinB`, `hasDerivAt_smallEquallyCoupledRHS_sync`,
  `hasDerivAt_smallEquallyCoupledRHS_inPhase`, `IsSmallInPhaseSpectrallyStable`,
  `smallEquallyCoupledRHS_inPhase_eq_earlStrogatzRHS`,
  `isEarlStrogatzSpectrallyStable_small_iff`, `isSmallInPhaseSpectrallyStable_of_two_mul_le`,
  `neg_mul_cos_pos_of_isSmallInPhaseSpectrallyStable`,
  `not_isSmallInPhaseSpectrallyStable_of_core_le_edge`,
  `not_isSmallInPhaseSpectrallyStable_hopf_witness`, `small_critical_coupling_lower_bound`,
  `small_large_coupling_sin_phi_tendsto_zero`, `small_high_coupling_freq_eq_pi_div_tau`,
  `small_large_coupling_omega_tendsto_pi_div_tau`.
- Section 5.2, Theorem 5.2.1, Eqs. (34)--(38) (`\label{eq:relIntermediateOmega1}`,
  lines 1176--1273):
  `interEquallyCoupledRHS_sub_eq`, `inter_phase_diff_steady_state`,
  `inter_buffer_synchronisation_iff`, `thm2_inter_buffer_synchronisation`,
  `thm2_inter_buffer_synchronisation_equal_freq`, `interEquallyCoupledRHS_eq_earlStrogatzRHS`,
  `interSyncLinA`, `interSyncLinB`, `hasDerivAt_interEquallyCoupledRHS_sync`,
  `hasDerivAt_interEquallyCoupledRHS_inPhase`, `IsInterSyncSpectrallyStable`,
  `IsInterInPhaseSpectrallyStable`, `isInterInPhaseSpectrallyStable_iff`,
  `not_isInterSyncSpectrallyStable_outOfPhase_witness`, `inter_critical_coupling_lower_bound`,
  `inter_large_coupling_sin_phi_tendsto_zero`, `inter_high_coupling_freq_eq_pi_div_tau`,
  `inter_large_coupling_omega_tendsto_pi_div_tau`.

## Formalization Notes

1. Proof of Theorem 5.1.1 (line 1091): unnumbered display omits $n_c$ in $\frac{K_s B}{2 n_c}$;
   see `proof_line1091_ne_relOmega2_of_nc_ne_one`.
2. Theorem 5.1.1, Eq. (31): $K_s (B / n_c - b / n_e) \cos(\Omega \tau) < 0$ is necessary and
   sufficient for the in-phase Earl--Strogatz surrogate
   (`isEarlStrogatzSpectrallyStable_small_iff`) and sufficient on the full two-oscillator DDE when
   $0 \le b / n_e$ and $2 (b / n_e) \le B / n_c$ (`isSmallInPhaseSpectrallyStable_of_two_mul_le`),
   but insufficient when $B / n_c < 2 (b / n_e)$: we prove both a real positive anti-phase
   eigenvalue obstruction (`not_isSmallInPhaseSpectrallyStable_of_core_le_edge`) and a purely
   imaginary anti-phase Hopf root (`not_isSmallInPhaseSpectrallyStable_hopf_witness`).
3. Theorem 5.2.1, Eq. (36): $2 K_i \cos(\Omega \tau) < 0$ is exact iff for the in-phase
   ($\phi_0 = 0$) state (`isInterInPhaseSpectrallyStable_iff`), matching lines 1245--1265, but
   fails for out-of-phase states such as $\phi_0 = 2\pi / 3$
   (`not_isInterSyncSpectrallyStable_outOfPhase_witness`).
-/

public noncomputable section

namespace Papers.arxiv_2303_10220

open PaperLib PaperLib.Dynamics Dynamics Matrix

/-! ### Synchronised Phase Trajectories and Kuramoto Order Parameter -/

/-- Phase-locked synchronised trajectory $\theta_1(t) = \Omega t$,
$\theta_2(t) = \Omega t - \phi_0$. -/
def syncPhaseTrajectory (Ω ϕ₀ : ℝ) (m : Fin 2) (t : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => Ω * t
  | ⟨1, _⟩ => Ω * t - ϕ₀

/-- Definitional unfolding of `syncPhaseTrajectory`. -/
theorem syncPhaseTrajectory_def (Ω ϕ₀ : ℝ) (m : Fin 2) (t : ℝ) :
    syncPhaseTrajectory Ω ϕ₀ m t =
      match m with
      | ⟨0, _⟩ => Ω * t
      | ⟨1, _⟩ => Ω * t - ϕ₀ := by rfl

/-- First oscillator phase $\theta_1(t) = \Omega t$ in `syncPhaseTrajectory`. -/
@[simp]
theorem syncPhaseTrajectory_zero (Ω ϕ₀ t : ℝ) :
    syncPhaseTrajectory Ω ϕ₀ 0 t = Ω * t := by rfl

/-- Second oscillator phase $\theta_2(t) = \Omega t - \phi_0$ in `syncPhaseTrajectory`. -/
@[simp]
theorem syncPhaseTrajectory_one (Ω ϕ₀ t : ℝ) :
    syncPhaseTrajectory Ω ϕ₀ 1 t = Ω * t - ϕ₀ := by rfl

/-- Constant phase difference $\theta_1(t) - \theta_2(t) = \phi_0$ along `syncPhaseTrajectory`. -/
theorem syncPhaseTrajectory_sub (Ω ϕ₀ t : ℝ) :
    syncPhaseTrajectory Ω ϕ₀ 0 t - syncPhaseTrajectory Ω ϕ₀ 1 t = ϕ₀ := by
  simp [syncPhaseTrajectory_zero, syncPhaseTrajectory_one]

/-- Each oscillator in `syncPhaseTrajectory Ω ϕ₀` has instantaneous frequency $\Omega$. -/
theorem hasDerivAt_syncPhaseTrajectory (Ω ϕ₀ : ℝ) (m : Fin 2) (t : ℝ) :
    HasDerivAt (syncPhaseTrajectory Ω ϕ₀ m) Ω t := by
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · have hfn : syncPhaseTrajectory Ω ϕ₀ 0 = fun s : ℝ ↦ Ω * s :=
      funext (syncPhaseTrajectory_zero Ω ϕ₀)
    rw [hfn]; simpa using (hasDerivAt_id t).const_mul Ω
  · have hfn : syncPhaseTrajectory Ω ϕ₀ 1 = fun s : ℝ ↦ Ω * s - ϕ₀ :=
      funext (syncPhaseTrajectory_one Ω ϕ₀)
    rw [hfn]; simpa using ((hasDerivAt_id t).const_mul Ω).sub_const ϕ₀

/-- Two-oscillator Kuramoto mean-field factorization:
$\frac{1}{2}(e^{i\theta_1} + e^{i\theta_2}) =
\cos((\theta_1 - \theta_2)/2) e^{i(\theta_1 + \theta_2)/2}$. -/
theorem kuramotoMeanField_two_eq_cos_mul_exp (θ₁ θ₂ : ℝ) :
    Dynamics.kuramotoMeanField 2 ![θ₁, θ₂] =
      (Real.cos ((θ₁ - θ₂) / 2) : ℂ) *
        Complex.exp (Complex.I * (((θ₁ + θ₂) / 2 : ℝ) : ℂ)) := by
  rw [Dynamics.kuramotoMeanField_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  have h1 : (θ₁ : ℂ) = (((θ₁ + θ₂) / 2 : ℝ) : ℂ) + (((θ₁ - θ₂) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : (θ₂ : ℂ) = (((θ₁ + θ₂) / 2 : ℝ) : ℂ) - (((θ₁ - θ₂) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, mul_add Complex.I, mul_sub Complex.I, Complex.exp_add, Complex.exp_sub,
    Complex.ofReal_cos, Complex.cos]
  have hI1 : (((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I =
      Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ) := mul_comm _ _
  have hI2 : -(((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I =
      -(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ)) := by ring
  rw [hI1, hI2, Complex.exp_neg]
  have hexp_ne : Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  field_simp [hexp_ne]; push_cast; ring

/-- Kuramoto complex mean field along `syncPhaseTrajectory Ω ϕ₀`. -/
theorem kuramotoMeanField_syncPhaseTrajectory (Ω ϕ₀ t : ℝ) :
    Dynamics.kuramotoMeanField 2 (fun m ↦ syncPhaseTrajectory Ω ϕ₀ m t) =
      (Real.cos (ϕ₀ / 2) : ℂ) * Complex.exp (Complex.I * ((Ω * t - ϕ₀ / 2 : ℝ) : ℂ)) := by
  have hvec : (fun m : Fin 2 ↦ syncPhaseTrajectory Ω ϕ₀ m t) = ![Ω * t, Ω * t - ϕ₀] := by
    ext m; fin_cases m <;> rfl
  rw [hvec, kuramotoMeanField_two_eq_cos_mul_exp]
  have hsub : (Ω * t - (Ω * t - ϕ₀)) / 2 = ϕ₀ / 2 := by ring
  have hadd : (Ω * t + (Ω * t - ϕ₀)) / 2 = Ω * t - ϕ₀ / 2 := by ring
  rw [hsub, hadd]

/-- Scalar Kuramoto order parameter along `syncPhaseTrajectory Ω ϕ₀` equals $|\cos(\phi_0/2)|$. -/
theorem kuramotoOrderParam_syncPhaseTrajectory_abs (Ω ϕ₀ t : ℝ) :
    Dynamics.kuramotoOrderParam 2 (fun m ↦ syncPhaseTrajectory Ω ϕ₀ m t) =
      |Real.cos (ϕ₀ / 2)| := by
  rw [Dynamics.kuramotoOrderParam_def, kuramotoMeanField_syncPhaseTrajectory, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hunit : ‖Complex.exp (Complex.I * ((Ω * t - ϕ₀ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [hunit, mul_one]

/-- For $\phi_0 \in [-\pi, \pi]$, the Kuramoto phase coherence along `syncPhaseTrajectory Ω ϕ₀`
equals $r(t) = \cos(\phi_0 / 2)$. -/
theorem kuramotoOrderParam_syncPhaseTrajectory
    {Ω ϕ₀ : ℝ} (hϕ : ϕ₀ ∈ Set.Icc (-Real.pi) Real.pi) (t : ℝ) :
    Dynamics.kuramotoOrderParam 2 (fun m ↦ syncPhaseTrajectory Ω ϕ₀ m t) =
      Real.cos (ϕ₀ / 2) := by
  rw [kuramotoOrderParam_syncPhaseTrajectory_abs, abs_of_nonneg]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hϕ.1], by linarith [hϕ.2]⟩

/-- Phase coherence $\phi_0 \mapsto \cos(\phi_0 / 2)$ is strictly decreasing on $[0, \pi]$. -/
theorem phaseCoherence_strictAntiOn_Icc :
    StrictAntiOn (fun ϕ₀ : ℝ ↦ Real.cos (ϕ₀ / 2)) (Set.Icc 0 Real.pi) := by
  intro ϕ₁ hϕ₁ ϕ₂ hϕ₂ hlt
  have hπ : 0 ≤ Real.pi := Real.pi_pos.le
  exact Real.strictAntiOn_cos ⟨by linarith [hϕ₁.1], by linarith [hϕ₁.2]⟩
    ⟨by linarith [hϕ₂.1], by linarith [hϕ₂.2]⟩ (by linarith)

/-- Decreasing the phase difference within $[0, \pi]$ strictly increases phase coherence. -/
theorem cos_half_lt_cos_half_of_lt {ϕ₁ ϕ₂ : ℝ}
    (h1 : 0 ≤ ϕ₁) (h12 : ϕ₁ < ϕ₂) (h2 : ϕ₂ ≤ Real.pi) :
    Real.cos (ϕ₂ / 2) < Real.cos (ϕ₁ / 2) :=
  phaseCoherence_strictAntiOn_Icc ⟨h1, (h12.trans_le h2).le⟩ ⟨h1.trans h12.le, h2⟩ h12

/-! ### Private Calculus and Asymptotic Helpers -/

private lemma hasDerivAt_sin_phase_diff {θ₀ : Fin 2 → ℝ → ℝ} {η : Fin 2 → ℝ → ℝ}
    (j m : Fin 2) (t τ : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ Real.sin ((θ₀ j (t - τ) + ε * η j (t - τ)) - (θ₀ m t + ε * η m t)))
      (Real.cos (θ₀ j (t - τ) - θ₀ m t) * (η j (t - τ) - η m t)) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ θ₀ j (t - τ) + ε * η j (t - τ)) (η j (t - τ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η j (t - τ))).const_add (θ₀ j (t - τ))
  have h2 : HasDerivAt (fun ε : ℝ ↦ θ₀ m t + ε * η m t) (η m t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η m t)).const_add (θ₀ m t)
  have hsin := Real.hasDerivAt_sin
    ((θ₀ j (t - τ) + 0 * η j (t - τ)) - (θ₀ m t + 0 * η m t))
  simpa [Function.comp_def] using hsin.comp (0 : ℝ) (h1.sub h2)

private lemma tendsto_const_div_atTop_zero (C : ℝ) :
    Filter.Tendsto (fun K : ℝ ↦ C / K) Filter.atTop (nhds 0) := by
  simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C

private lemma tendsto_sin_phi_zero_of_balance {α ω₁ ω₂ τ c₀ : ℝ} {Ω ϕ₀ : ℝ → ℝ}
    (hα : 0 < α) (hc₀ : 0 < c₀)
    (hbal : ∀ᶠ K in Filter.atTop,
      K * α * Real.sin (ϕ₀ K) * Real.cos (Ω K * τ) = ω₂ - ω₁)
    (hcos : ∀ᶠ K in Filter.atTop, c₀ ≤ |Real.cos (Ω K * τ)|) :
    Filter.Tendsto (fun K ↦ Real.sin (ϕ₀ K)) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_zero (|ω₂ - ω₁| / (α * c₀)))
  filter_upwards [hbal, hcos, Filter.eventually_gt_atTop (0 : ℝ)] with K hK hc hKpos
  rw [Real.norm_eq_abs]
  have hden_pos : 0 < K * α * |Real.cos (Ω K * τ)| :=
    mul_pos (mul_pos hKpos hα) (lt_of_lt_of_le hc₀ hc)
  have habs : |K * α * Real.sin (ϕ₀ K) * Real.cos (Ω K * τ)| = |ω₂ - ω₁| := by rw [hK]
  rw [abs_mul, abs_mul, abs_of_pos (mul_pos hKpos hα)] at habs
  have hsin_eq : |Real.sin (ϕ₀ K)| = |ω₂ - ω₁| / (K * α * |Real.cos (Ω K * τ)|) := by
    rw [eq_div_iff hden_pos.ne']; linarith
  rw [hsin_eq, div_div, mul_comm (α * c₀) K]
  have hle_den : K * (α * c₀) ≤ K * α * |Real.cos (Ω K * τ)| := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hc (mul_pos hKpos hα).le
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hKpos (mul_pos hα hc₀)) hle_den

private lemma tendsto_phi_zero_of_sin_tendsto_zero {ϕ₀ : ℝ → ℝ}
    (hsin : Filter.Tendsto (fun K ↦ Real.sin (ϕ₀ K)) Filter.atTop (nhds 0))
    (hmem : ∀ᶠ K in Filter.atTop, ϕ₀ K ∈ Set.Icc 0 (Real.pi / 2)) :
    Filter.Tendsto ϕ₀ Filter.atTop (nhds 0) := by
  have harcsin : Filter.Tendsto (fun K ↦ Real.arcsin (Real.sin (ϕ₀ K))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.arcsin_zero] using (Real.continuous_arcsin.tendsto 0).comp hsin
  refine harcsin.congr' ?_
  filter_upwards [hmem] with K hK
  exact Real.arcsin_sin (by linarith [hK.1, Real.pi_pos]) hK.2

private lemma tendsto_pi_div_tau_of_freq_eq {γ τ ω : ℝ} {Ω : ℝ → ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ)
    (hmem : ∀ᶠ K in Filter.atTop,
      Ω K ∈ Set.Icc (Real.pi / (2 * τ)) (3 * Real.pi / (2 * τ)))
    (hfreq : ∀ᶠ K in Filter.atTop, Ω K = ω + K * γ * Real.sin (Ω K * τ)) :
    Filter.Tendsto Ω Filter.atTop (nhds (Real.pi / τ)) := by
  set M : ℝ := 3 * Real.pi / (2 * τ) + |ω|
  have hsin_zero : Filter.Tendsto (fun K ↦ Real.sin (Ω K * τ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_zero (M / γ))
    filter_upwards [hmem, hfreq, Filter.eventually_gt_atTop (0 : ℝ)] with K hK hEq hKpos
    rw [Real.norm_eq_abs]
    have hKγ : 0 < K * γ := mul_pos hKpos hγ
    have hsin_eq : |Real.sin (Ω K * τ)| = |Ω K - ω| / (K * γ) := by
      have habs := congrArg abs (show K * γ * Real.sin (Ω K * τ) = Ω K - ω by linarith)
      rw [abs_mul, abs_of_pos hKγ] at habs
      rw [eq_div_iff hKγ.ne', mul_comm, habs]
    rw [hsin_eq, div_div, mul_comm γ K]
    have hΩ_nonneg : 0 ≤ Ω K := le_trans (by positivity) hK.1
    have hΩ_le : |Ω K - ω| ≤ M := by
      calc |Ω K - ω| ≤ |Ω K| + |ω| := abs_sub (Ω K) ω
        _ = Ω K + |ω| := by rw [abs_of_nonneg hΩ_nonneg]
        _ ≤ 3 * Real.pi / (2 * τ) + |ω| := by linarith [hK.2]
    exact div_le_div_of_nonneg_right hΩ_le hKγ.le
  have harcsin : Filter.Tendsto (fun K ↦ Real.arcsin (Real.sin (Ω K * τ)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.arcsin_zero] using
      (Real.continuous_arcsin.tendsto 0).comp hsin_zero
  have hdiff : Filter.Tendsto (fun K ↦ Real.pi - Ω K * τ) Filter.atTop (nhds 0) := by
    refine harcsin.congr' ?_
    filter_upwards [hmem] with K hK
    have hlow : Real.pi / 2 ≤ Ω K * τ := by
      have := mul_le_mul_of_nonneg_right hK.1 hτ.le
      have hsimp : Real.pi / (2 * τ) * τ = Real.pi / 2 := by field_simp [hτ.ne']
      linarith
    have hhigh : Ω K * τ ≤ 3 * Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_right hK.2 hτ.le
      have hsimp : 3 * Real.pi / (2 * τ) * τ = 3 * Real.pi / 2 := by field_simp [hτ.ne']
      linarith
    rw [← Real.sin_pi_sub]
    exact Real.arcsin_sin (by linarith) (by linarith)
  have hprod : Filter.Tendsto (fun K ↦ (Real.pi - (Real.pi - Ω K * τ)) / τ)
      Filter.atTop (nhds ((Real.pi - 0) / τ)) :=
    (tendsto_const_nhds.sub hdiff).div_const τ
  simpa [sub_sub_cancel, mul_div_cancel_right₀ _ hτ.ne'] using hprod

/-! ### Section 5.1: Small-Buffer Synchronisation (Theorem 5.1.1) -/

/-- Exact phase-difference identity for the small-buffer equally coupled phase-oscillator model. -/
theorem smallEquallyCoupledRHS_sub_eq
    (ω τ : Fin 2 → ℝ) (B n_c b n_e K_s : ℝ) (θ : Fin 2 → ℝ → ℝ) (t : ℝ) :
    smallEquallyCoupledRHS ω τ B n_c b n_e K_s θ 0 t -
      smallEquallyCoupledRHS ω τ B n_c b n_e K_s θ 1 t =
    (ω 0 - ω 1) -
      K_s * (B / (2 * n_c) - b / n_e) *
        (Real.sin (θ 0 (t - τ 0) - θ 0 t) - Real.sin (θ 1 (t - τ 1) - θ 1 t)) -
      (K_s * B / (2 * n_c)) *
        (Real.sin (θ 1 (t - τ 1) - θ 0 t) - Real.sin (θ 0 (t - τ 0) - θ 1 t)) := by
  simp only [smallEquallyCoupledRHS_def, Fin.sum_univ_two]; ring

/-- Trigonometric steady-state identity:
$\sin(-\Omega \tau - \phi_0) - \sin(-\Omega \tau + \phi_0) = -2 \sin \phi_0 \cos(\Omega \tau)$. -/
theorem small_phase_diff_steady_state (Ω τ ϕ₀ : ℝ) :
    Real.sin (-Ω * τ - ϕ₀) - Real.sin (-Ω * τ + ϕ₀) =
      -2 * Real.sin ϕ₀ * Real.cos (Ω * τ) := by
  rw [Real.sin_sub, Real.sin_add]
  have hneg : -Ω * τ = -(Ω * τ) := by ring
  rw [hneg, Real.cos_neg]; ring

/-- Evaluation of `smallEquallyCoupledRHS` for $m = 0$ along `syncPhaseTrajectory Ω ϕ₀`. -/
@[simp]
theorem smallEquallyCoupledRHS_syncPhaseTrajectory_zero
    (ω₁ ω₂ τ B n_c b n_e K_s Ω ϕ₀ t : ℝ) :
    smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
      (syncPhaseTrajectory Ω ϕ₀) 0 t =
    ω₁ + K_s * (B / (2 * n_c) - b / n_e) * Real.sin (Ω * τ) +
      (K_s * B / (2 * n_c)) * Real.sin (Ω * τ + ϕ₀) := by
  simp only [smallEquallyCoupledRHS_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    syncPhaseTrajectory_zero, syncPhaseTrajectory_one]
  have h0 : Ω * (t - τ) - Ω * t = -(Ω * τ) := by ring
  have h1 : Ω * (t - τ) - ϕ₀ - Ω * t = -(Ω * τ + ϕ₀) := by ring
  rw [h0, h1, Real.sin_neg, Real.sin_neg]; ring

/-- Evaluation of `smallEquallyCoupledRHS` for $m = 1$ along `syncPhaseTrajectory Ω ϕ₀`. -/
@[simp]
theorem smallEquallyCoupledRHS_syncPhaseTrajectory_one
    (ω₁ ω₂ τ B n_c b n_e K_s Ω ϕ₀ t : ℝ) :
    smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
      (syncPhaseTrajectory Ω ϕ₀) 1 t =
    ω₂ + K_s * (B / (2 * n_c) - b / n_e) * Real.sin (Ω * τ) +
      (K_s * B / (2 * n_c)) * Real.sin (Ω * τ - ϕ₀) := by
  simp only [smallEquallyCoupledRHS_def, Fin.sum_univ_two, Matrix.cons_val_one,
    Matrix.cons_val_zero, syncPhaseTrajectory_zero, syncPhaseTrajectory_one]
  have h0 : Ω * (t - τ) - (Ω * t - ϕ₀) = -(Ω * τ - ϕ₀) := by ring
  have h1 : Ω * (t - τ) - ϕ₀ - (Ω * t - ϕ₀) = -(Ω * τ) := by ring
  rw [h0, h1, Real.sin_neg, Real.sin_neg]; ring

/-- Along `syncPhaseTrajectory Ω ϕ₀` with equal delay $\tau$, the small-buffer phase-difference
right-hand side collapses to
$(\omega_1 - \omega_2) + K_s \frac{B}{n_c} \sin\phi_0 \cos(\Omega\tau)$. -/
theorem smallEquallyCoupledRHS_sub_syncPhaseTrajectory
    (ω₁ ω₂ τ B n_c b n_e K_s Ω ϕ₀ t : ℝ) :
    smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
        (syncPhaseTrajectory Ω ϕ₀) 0 t -
      smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
        (syncPhaseTrajectory Ω ϕ₀) 1 t =
    (ω₁ - ω₂) + K_s * (B / n_c) * Real.sin ϕ₀ * Real.cos (Ω * τ) := by
  rw [smallEquallyCoupledRHS_sub_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, syncPhaseTrajectory_zero,
    syncPhaseTrajectory_one]
  have h0 : Ω * (t - τ) - Ω * t = -Ω * τ := by ring
  have h1 : Ω * (t - τ) - ϕ₀ - (Ω * t - ϕ₀) = -Ω * τ := by ring
  have h2 : Ω * (t - τ) - ϕ₀ - Ω * t = -Ω * τ - ϕ₀ := by ring
  have h3 : Ω * (t - τ) - (Ω * t - ϕ₀) = -Ω * τ + ϕ₀ := by ring
  rw [h0, h1, h2, h3, sub_self, mul_zero, sub_zero, small_phase_diff_steady_state]; ring

/-- Sufficiency of the small-buffer phase-locking balance and collective frequency equations. -/
theorem thm1_small_buffer_synchronisation
    {ω₁ ω₂ τ B n_c b n_e K_s Ω ϕ₀ : ℝ}
    (h1 : K_s * (B / n_c) * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁)
    (h2 : Ω = ω₁ + K_s * (B / (2 * n_c) - b / n_e) * Real.sin (Ω * τ) +
      (K_s * B / (2 * n_c)) * Real.sin (Ω * τ + ϕ₀))
    (m : Fin 2) (t : ℝ) :
    HasDerivAt (syncPhaseTrajectory Ω ϕ₀ m)
      (smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
        (syncPhaseTrajectory Ω ϕ₀) m t) t := by
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · rw [smallEquallyCoupledRHS_syncPhaseTrajectory_zero, ← h2]
    exact hasDerivAt_syncPhaseTrajectory Ω ϕ₀ 0 t
  · have hsub := smallEquallyCoupledRHS_sub_syncPhaseTrajectory ω₁ ω₂ τ B n_c b n_e K_s Ω ϕ₀ t
    rw [smallEquallyCoupledRHS_syncPhaseTrajectory_zero, ← h2] at hsub
    have hrhs : smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
        (syncPhaseTrajectory Ω ϕ₀) 1 t = Ω := by linarith
    rw [hrhs]; exact hasDerivAt_syncPhaseTrajectory Ω ϕ₀ 1 t

/-- Exact characterization of phase-locked synchronised trajectories of the small-buffer coupled
phase-oscillator model with common delay $\tau$. -/
theorem small_buffer_synchronisation_iff
    (ω₁ ω₂ τ B n_c b n_e K_s Ω ϕ₀ : ℝ) :
    (∀ m : Fin 2, ∀ t : ℝ,
      HasDerivAt (syncPhaseTrajectory Ω ϕ₀ m)
        (smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
          (syncPhaseTrajectory Ω ϕ₀) m t) t) ↔
      K_s * (B / n_c) * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁ ∧
      Ω = ω₁ + K_s * (B / (2 * n_c) - b / n_e) * Real.sin (Ω * τ) +
        (K_s * B / (2 * n_c)) * Real.sin (Ω * τ + ϕ₀) := by
  constructor
  · intro h
    have h0_raw := (hasDerivAt_syncPhaseTrajectory Ω ϕ₀ 0 0).unique (h 0 0)
    have h1_raw := (hasDerivAt_syncPhaseTrajectory Ω ϕ₀ 1 0).unique (h 1 0)
    have hsub := smallEquallyCoupledRHS_sub_syncPhaseTrajectory ω₁ ω₂ τ B n_c b n_e K_s Ω ϕ₀ 0
    have h0 : Ω = ω₁ + K_s * (B / (2 * n_c) - b / n_e) * Real.sin (Ω * τ) +
        (K_s * B / (2 * n_c)) * Real.sin (Ω * τ + ϕ₀) := by
      simpa [smallEquallyCoupledRHS_syncPhaseTrajectory_zero] using h0_raw
    exact ⟨by linarith, h0⟩
  · rintro ⟨h1, h2⟩ m t
    exact thm1_small_buffer_synchronisation h1 h2 m t

/-- In-phase ($\phi_0 = 0$) equal-frequency specialization of small-buffer synchronisation. -/
theorem thm1_small_buffer_synchronisation_equal_freq
    {ω τ B n_c b n_e K_s Ω : ℝ}
    (hΩ : Ω = ω + K_s * (B / n_c - b / n_e) * Real.sin (Ω * τ))
    (m : Fin 2) (t : ℝ) :
    HasDerivAt (syncPhaseTrajectory Ω 0 m)
      (smallEquallyCoupledRHS (fun _ ↦ ω) (fun _ ↦ τ) B n_c b n_e K_s
        (syncPhaseTrajectory Ω 0) m t) t := by
  have hω : (fun _ : Fin 2 ↦ ω) = ![ω, ω] := by ext i; fin_cases i <;> rfl
  rw [hω]
  refine thm1_small_buffer_synchronisation (by simp) ?_ m t
  calc Ω = ω + K_s * (B / n_c - b / n_e) * Real.sin (Ω * τ) := hΩ
    _ = _ := by rw [add_zero]; ring

/-- In the in-phase limit ($\phi_0 = 0$), the small-buffer collective frequency expression
simplifies to $\omega + K_s(B/n_c - b/n_e)\sin(\Omega\tau)$. -/
theorem small_sync_omega_of_zero_phase (ω τ B n_c b n_e K_s Ω : ℝ) :
    ω + K_s * (B / (2 * n_c) - b / n_e) * Real.sin (Ω * τ) +
      (K_s * B / (2 * n_c)) * Real.sin (Ω * τ + 0) =
    ω + K_s * (B / n_c - b / n_e) * Real.sin (Ω * τ) := by
  rw [add_zero]; ring

/-- Erratum witness for the unnumbered proof display omitting $n_c$ in $\frac{K_s B}{2 n_c}$:
whenever $K_s, B, n_c \neq 0$, $n_c \neq 1$, and $\sin(\Omega\tau + \phi_0) \neq 0$, the formula
with $\frac{K_s B}{2}$ differs from the true right-hand side with $\frac{K_s B}{2n_c}$. -/
theorem proof_line1091_ne_relOmega2_of_nc_ne_one
    {ω τ B n_c b n_e K_s Ω ϕ₀ : ℝ}
    (hK : K_s ≠ 0) (hB : B ≠ 0) (hnc0 : n_c ≠ 0) (hnc1 : n_c ≠ 1)
    (hsin : Real.sin (Ω * τ + ϕ₀) ≠ 0) :
    ω + K_s * (B / (2 * n_c) - b / n_e) * Real.sin (Ω * τ) +
      (K_s * B / 2) * Real.sin (Ω * τ + ϕ₀) ≠
    ω + K_s * (B / (2 * n_c) - b / n_e) * Real.sin (Ω * τ) +
      (K_s * B / (2 * n_c)) * Real.sin (Ω * τ + ϕ₀) := by
  intro heq
  have hsub : ((K_s * B / 2) - (K_s * B / (2 * n_c))) * Real.sin (Ω * τ + ϕ₀) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with hcoeff | hsin0
  · have hdiv : K_s * B / 2 = (K_s * B / 2) / n_c := by rw [div_div]; linarith
    have hKB2 : K_s * B / 2 ≠ 0 := div_ne_zero (mul_ne_zero hK hB) two_ne_zero
    exact hnc1 (mul_left_cancel₀ hKB2 (((eq_div_iff hnc0).mp hdiv).trans (mul_one _).symm))
  · exact hsin hsin0

/-! ### Genuine Linearization and Spectral Stability for Small Buffers -/

/-- Instantaneous linearization matrix $A$ of the small-buffer model around
`syncPhaseTrajectory Ω ϕ₀`. -/
def smallSyncLinA (K_s B n_c b n_e Ω τ ϕ₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![K_s * (B / (2 * n_c) - b / n_e) * Real.cos (Ω * τ) +
          K_s * (B / (2 * n_c)) * Real.cos (Ω * τ + ϕ₀), 0],
      ![0, K_s * (B / (2 * n_c) - b / n_e) * Real.cos (Ω * τ) +
          K_s * (B / (2 * n_c)) * Real.cos (Ω * τ - ϕ₀)]]

/-- Definitional unfolding of `smallSyncLinA`. -/
theorem smallSyncLinA_def (K_s B n_c b n_e Ω τ ϕ₀ : ℝ) :
    smallSyncLinA K_s B n_c b n_e Ω τ ϕ₀ =
      Matrix.of
        ![![K_s * (B / (2 * n_c) - b / n_e) * Real.cos (Ω * τ) +
              K_s * (B / (2 * n_c)) * Real.cos (Ω * τ + ϕ₀), 0],
          ![0, K_s * (B / (2 * n_c) - b / n_e) * Real.cos (Ω * τ) +
              K_s * (B / (2 * n_c)) * Real.cos (Ω * τ - ϕ₀)]] := by rfl

/-- Delayed linearization matrix $B$ of the small-buffer model around
`syncPhaseTrajectory Ω ϕ₀`. -/
def smallSyncLinB (K_s B n_c b n_e Ω τ ϕ₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-(K_s * (B / (2 * n_c) - b / n_e) * Real.cos (Ω * τ)),
        -(K_s * (B / (2 * n_c)) * Real.cos (Ω * τ + ϕ₀))],
      ![-(K_s * (B / (2 * n_c)) * Real.cos (Ω * τ - ϕ₀)),
        -(K_s * (B / (2 * n_c) - b / n_e) * Real.cos (Ω * τ))]]

/-- Definitional unfolding of `smallSyncLinB`. -/
theorem smallSyncLinB_def (K_s B n_c b n_e Ω τ ϕ₀ : ℝ) :
    smallSyncLinB K_s B n_c b n_e Ω τ ϕ₀ =
      Matrix.of
        ![![-(K_s * (B / (2 * n_c) - b / n_e) * Real.cos (Ω * τ)),
            -(K_s * (B / (2 * n_c)) * Real.cos (Ω * τ + ϕ₀))],
          ![-(K_s * (B / (2 * n_c)) * Real.cos (Ω * τ - ϕ₀)),
            -(K_s * (B / (2 * n_c) - b / n_e) * Real.cos (Ω * τ))]] := by rfl

/-- Instantaneous in-phase ($\phi_0 = 0$) linearization matrix for the small-buffer model. -/
def smallSyncInPhaseLinA (K_s B n_c b n_e Ω τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Dynamics.symmTwoOscLinA
    (-K_s * (B / n_c) * Real.cos (Ω * τ)) (K_s * (b / n_e) * Real.cos (Ω * τ))

/-- Definitional unfolding of `smallSyncInPhaseLinA`. -/
theorem smallSyncInPhaseLinA_def (K_s B n_c b n_e Ω τ : ℝ) :
    smallSyncInPhaseLinA K_s B n_c b n_e Ω τ =
      Dynamics.symmTwoOscLinA
        (-K_s * (B / n_c) * Real.cos (Ω * τ)) (K_s * (b / n_e) * Real.cos (Ω * τ)) := by rfl

/-- Delayed in-phase ($\phi_0 = 0$) linearization matrix for the small-buffer model. -/
def smallSyncInPhaseLinB (K_s B n_c b n_e Ω τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Dynamics.symmTwoOscLinB
    (-K_s * (B / n_c) * Real.cos (Ω * τ)) (K_s * (b / n_e) * Real.cos (Ω * τ))

/-- Definitional unfolding of `smallSyncInPhaseLinB`. -/
theorem smallSyncInPhaseLinB_def (K_s B n_c b n_e Ω τ : ℝ) :
    smallSyncInPhaseLinB K_s B n_c b n_e Ω τ =
      Dynamics.symmTwoOscLinB
        (-K_s * (B / n_c) * Real.cos (Ω * τ)) (K_s * (b / n_e) * Real.cos (Ω * τ)) := by rfl

/-- At $\phi_0 = 0$, `smallSyncLinA` coincides with `smallSyncInPhaseLinA`. -/
@[simp]
theorem smallSyncLinA_zero (K_s B n_c b n_e Ω τ : ℝ) :
    smallSyncLinA K_s B n_c b n_e Ω τ 0 = smallSyncInPhaseLinA K_s B n_c b n_e Ω τ := by
  ext i j
  rw [smallSyncLinA_def, smallSyncInPhaseLinA_def, Dynamics.symmTwoOscLinA_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- At $\phi_0 = 0$, `smallSyncLinB` coincides with `smallSyncInPhaseLinB`. -/
@[simp]
theorem smallSyncLinB_zero (K_s B n_c b n_e Ω τ : ℝ) :
    smallSyncLinB K_s B n_c b n_e Ω τ 0 = smallSyncInPhaseLinB K_s B n_c b n_e Ω τ := by
  ext i j
  rw [smallSyncLinB_def, smallSyncInPhaseLinB_def, Dynamics.symmTwoOscLinB_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact Fréchet/directional linearization of `smallEquallyCoupledRHS` around
`syncPhaseTrajectory Ω ϕ₀`. -/
theorem hasDerivAt_smallEquallyCoupledRHS_sync
    (ω₁ ω₂ τ B n_c b n_e K_s Ω ϕ₀ : ℝ) (η : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
          (fun j s ↦ syncPhaseTrajectory Ω ϕ₀ j s + ε * η j s) m t)
      ((smallSyncLinA K_s B n_c b n_e Ω τ ϕ₀ *ᵥ (fun j ↦ η j t) +
        smallSyncLinB K_s B n_c b n_e Ω τ ϕ₀ *ᵥ (fun j ↦ η j (t - τ))) m) 0 := by
  have hfn :
      (fun ε : ℝ ↦
        smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
          (fun j s ↦ syncPhaseTrajectory Ω ϕ₀ j s + ε * η j s) m t) =
      (fun ε : ℝ ↦
        ![ω₁, ω₂] m -
          (B / (2 * n_c)) * K_s *
            (Real.sin ((syncPhaseTrajectory Ω ϕ₀ 0 (t - τ) + ε * η 0 (t - τ)) -
                (syncPhaseTrajectory Ω ϕ₀ m t + ε * η m t)) +
              Real.sin ((syncPhaseTrajectory Ω ϕ₀ 1 (t - τ) + ε * η 1 (t - τ)) -
                (syncPhaseTrajectory Ω ϕ₀ m t + ε * η m t))) +
          (b / n_e) * K_s *
            Real.sin ((syncPhaseTrajectory Ω ϕ₀ m (t - τ) + ε * η m (t - τ)) -
              (syncPhaseTrajectory Ω ϕ₀ m t + ε * η m t))) := by
    ext ε; rw [smallEquallyCoupledRHS_def, Fin.sum_univ_two]
  rw [hfn]
  have hd0 := hasDerivAt_sin_phase_diff (θ₀ := syncPhaseTrajectory Ω ϕ₀) (η := η) 0 m t τ
  have hd1 := hasDerivAt_sin_phase_diff (θ₀ := syncPhaseTrajectory Ω ϕ₀) (η := η) 1 m t τ
  have hdm := hasDerivAt_sin_phase_diff (θ₀ := syncPhaseTrajectory Ω ϕ₀) (η := η) m m t τ
  refine ((((hd0.add hd1).const_mul ((B / (2 * n_c)) * K_s)).const_sub (![ω₁, ω₂] m)).add
    (hdm.const_mul ((b / n_e) * K_s))).congr_deriv ?_
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smallSyncLinA_def,
      smallSyncLinB_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      syncPhaseTrajectory_zero, syncPhaseTrajectory_one]
    have h00 : Ω * (t - τ) - Ω * t = -(Ω * τ) := by ring
    have h10 : Ω * (t - τ) - ϕ₀ - Ω * t = -(Ω * τ + ϕ₀) := by ring
    rw [h00, h10, Real.cos_neg, Real.cos_neg]; ring
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smallSyncLinA_def,
      smallSyncLinB_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      syncPhaseTrajectory_zero, syncPhaseTrajectory_one]
    have h01 : Ω * (t - τ) - (Ω * t - ϕ₀) = -(Ω * τ - ϕ₀) := by ring
    have h11 : Ω * (t - τ) - ϕ₀ - (Ω * t - ϕ₀) = -(Ω * τ) := by ring
    rw [h01, h11, Real.cos_neg, Real.cos_neg]; ring

/-- Exact directional linearization of `smallEquallyCoupledRHS` around the in-phase trajectory
$\theta_j(s) = \Omega s$. -/
theorem hasDerivAt_smallEquallyCoupledRHS_inPhase
    (ω₁ ω₂ τ B n_c b n_e K_s Ω : ℝ) (η : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        smallEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) B n_c b n_e K_s
          (fun j s ↦ Ω * s + ε * η j s) m t)
      ((smallSyncInPhaseLinA K_s B n_c b n_e Ω τ *ᵥ (fun j ↦ η j t) +
        smallSyncInPhaseLinB K_s B n_c b n_e Ω τ *ᵥ (fun j ↦ η j (t - τ))) m) 0 := by
  have h0 := hasDerivAt_smallEquallyCoupledRHS_sync ω₁ ω₂ τ B n_c b n_e K_s Ω 0 η m t
  rw [smallSyncLinA_zero, smallSyncLinB_zero] at h0
  refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  have hfun : (fun j s ↦ syncPhaseTrajectory Ω 0 j s + ε * η j s) =
      (fun j s ↦ Ω * s + ε * η j s) := by ext j s; fin_cases j <;> simp
  rw [hfun]

/-- Spectral synchronisation stability of the small-buffer model around
`syncPhaseTrajectory Ω ϕ₀`. -/
def IsSmallSyncSpectrallyStable (K_s B n_c b n_e Ω τ ϕ₀ : ℝ) : Prop :=
  Dynamics.IsDelaySyncSpectrallyStable
    (smallSyncLinA K_s B n_c b n_e Ω τ ϕ₀) (smallSyncLinB K_s B n_c b n_e Ω τ ϕ₀) τ

/-- Definitional unfolding of `IsSmallSyncSpectrallyStable`. -/
theorem isSmallSyncSpectrallyStable_def (K_s B n_c b n_e Ω τ ϕ₀ : ℝ) :
    IsSmallSyncSpectrallyStable K_s B n_c b n_e Ω τ ϕ₀ =
      Dynamics.IsDelaySyncSpectrallyStable
        (smallSyncLinA K_s B n_c b n_e Ω τ ϕ₀) (smallSyncLinB K_s B n_c b n_e Ω τ ϕ₀) τ := by rfl

/-- Spectral synchronisation stability of the small-buffer model around the in-phase ($\phi_0 = 0$)
synchronised trajectory. -/
def IsSmallInPhaseSpectrallyStable (K_s B n_c b n_e Ω τ : ℝ) : Prop :=
  Dynamics.IsDelaySyncSpectrallyStable
    (smallSyncInPhaseLinA K_s B n_c b n_e Ω τ) (smallSyncInPhaseLinB K_s B n_c b n_e Ω τ) τ

/-- Definitional unfolding of `IsSmallInPhaseSpectrallyStable`. -/
theorem isSmallInPhaseSpectrallyStable_def (K_s B n_c b n_e Ω τ : ℝ) :
    IsSmallInPhaseSpectrallyStable K_s B n_c b n_e Ω τ =
      Dynamics.IsDelaySyncSpectrallyStable
        (smallSyncInPhaseLinA K_s B n_c b n_e Ω τ)
        (smallSyncInPhaseLinB K_s B n_c b n_e Ω τ) τ := by rfl

/-- At $\phi_0 = 0$, `IsSmallSyncSpectrallyStable` coincides with `IsSmallInPhaseSpectrallyStable`.
-/
@[simp]
theorem isSmallSyncSpectrallyStable_zero_iff (K_s B n_c b n_e Ω τ : ℝ) :
    IsSmallSyncSpectrallyStable K_s B n_c b n_e Ω τ 0 ↔
      IsSmallInPhaseSpectrallyStable K_s B n_c b n_e Ω τ := by
  rw [isSmallSyncSpectrallyStable_def, isSmallInPhaseSpectrallyStable_def,
    smallSyncLinA_zero, smallSyncLinB_zero]

/-- Along any in-phase trajectory $\theta_1 = \theta_2 = \vartheta$, the small-buffer equally
coupled model coincides with the $n = 2$ Earl--Strogatz delayed coupled oscillator model with
effective coupling strength $K = -K_s (B / n_c - b / n_e)$ and $f = \sin$. -/
theorem smallEquallyCoupledRHS_inPhase_eq_earlStrogatzRHS
    (ω₀ τ₀ B n_c b n_e K_s : ℝ) (ϑ : ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    Dynamics.earlStrogatzRHS ω₀ (-K_s * (B / n_c - b / n_e)) τ₀ Real.sin (fun _ ↦ ϑ) m t =
      smallEquallyCoupledRHS (fun _ ↦ ω₀) (fun _ ↦ τ₀) B n_c b n_e K_s (fun _ ↦ ϑ) m t := by
  rw [Dynamics.earlStrogatzRHS_def, smallEquallyCoupledRHS_def, Fin.sum_univ_two,
    Fintype.card_fin]
  push_cast; ring

/-- For the Earl--Strogatz all-to-all surrogate with $K = -K_s (B / n_c - b / n_e)$ and $\tau > 0$,
spectral synchronisation stability is equivalent to
$K_s (B / n_c - b / n_e) \cos(\Omega \tau) < 0$. -/
theorem isEarlStrogatzSpectrallyStable_small_iff
    {K_s B n_c b n_e Ω τ : ℝ} (hτ : 0 < τ) :
    Dynamics.IsEarlStrogatzSpectrallyStable (Fin 2)
        (-K_s * (B / n_c - b / n_e)) Ω τ Real.sin ↔
      K_s * (B / n_c - b / n_e) * Real.cos (Ω * τ) < 0 := by
  rw [Dynamics.isEarlStrogatzSpectrallyStable_iff (by norm_num) hτ,
    (Real.hasDerivAt_sin (-Ω * τ)).deriv]
  have hneg : -Ω * τ = -(Ω * τ) := by ring
  rw [hneg, Real.cos_neg]
  constructor <;> intro h <;> linarith

/-- Delay-independent sufficient spectral stability criterion for the full two-oscillator
small-buffer DDE at the in-phase state: whenever $\tau > 0$, $K_s \cos(\Omega \tau) < 0$,
$B / n_c > 0$, $b / n_e \ge 0$, and $2 (b / n_e) \le B / n_c$, all nontrivial characteristic roots
lie strictly in the open left half-plane. -/
theorem isSmallInPhaseSpectrallyStable_of_two_mul_le
    {K_s B n_c b n_e Ω τ : ℝ}
    (hτ : 0 < τ) (hKcos : K_s * Real.cos (Ω * τ) < 0)
    (hB : 0 < B / n_c) (hb : 0 ≤ b / n_e) (h2b : 2 * (b / n_e) ≤ B / n_c) :
    IsSmallInPhaseSpectrallyStable K_s B n_c b n_e Ω τ := by
  rw [isSmallInPhaseSpectrallyStable_def, smallSyncInPhaseLinA_def, smallSyncInPhaseLinB_def]
  set a : ℝ := -K_s * (B / n_c) * Real.cos (Ω * τ)
  set c : ℝ := K_s * (b / n_e) * Real.cos (Ω * τ)
  have ha : 0 < a := by
    rw [show a = (B / n_c) * -(K_s * Real.cos (Ω * τ)) by simp only [a]; ring]
    exact mul_pos hB (neg_pos.mpr hKcos)
  have hc_nonpos : c ≤ 0 := by
    rw [show c = (b / n_e) * (K_s * Real.cos (Ω * τ)) by simp only [c]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos hb hKcos.le
  have hα : 0 < a + c := by
    rw [show a + c = (B / n_c - b / n_e) * -(K_s * Real.cos (Ω * τ)) by simp only [a, c]; ring]
    exact mul_pos (by linarith) (neg_pos.mpr hKcos)
  have hc_abs : |c| ≤ a + c := by
    rw [abs_of_nonpos hc_nonpos]
    have hnn : 0 ≤ (B / n_c - 2 * (b / n_e)) * -(K_s * Real.cos (Ω * τ)) :=
      mul_nonneg (by linarith) (neg_pos.mpr hKcos).le
    have hdiff : a + c - (-c) = (B / n_c - 2 * (b / n_e)) * -(K_s * Real.cos (Ω * τ)) := by
      simp only [a, c]; ring
    linarith
  exact Dynamics.isDelaySyncSpectrallyStable_symmTwoOsc_of_le hτ hα hc_abs ha

/-- Necessary condition for full two-oscillator in-phase spectral stability of the small-buffer
model: if $\tau > 0$ and the in-phase state is spectrally stable, then
$K_s (B / n_c) \cos(\Omega \tau) < 0$. -/
theorem neg_mul_cos_pos_of_isSmallInPhaseSpectrallyStable
    {K_s B n_c b n_e Ω τ : ℝ} (hτ : 0 < τ)
    (hstab : IsSmallInPhaseSpectrallyStable K_s B n_c b n_e Ω τ) :
    K_s * (B / n_c) * Real.cos (Ω * τ) < 0 := by
  by_contra hnot
  push Not at hnot
  set a : ℝ := -K_s * (B / n_c) * Real.cos (Ω * τ)
  set c : ℝ := K_s * (b / n_e) * Real.cos (Ω * τ)
  have ha_nonpos : a ≤ 0 := by simp only [a]; linarith
  set h : ℝ → ℝ := fun x ↦ x + (a + c) - c * Real.exp (-x * τ)
  have hh0 : h 0 ≤ 0 := by
    simp only [h, zero_add, neg_zero, zero_mul, Real.exp_zero, mul_one]; linarith
  set x₁ : ℝ := |a + c| + |c| + 1
  have hx₁_pos : 0 < x₁ := by positivity
  have hh1 : 0 ≤ h x₁ := by
    have hexp_le : Real.exp (-x₁ * τ) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have hc_bound : c * Real.exp (-x₁ * τ) ≤ |c| :=
      calc c * Real.exp (-x₁ * τ) ≤ |c| * Real.exp (-x₁ * τ) :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg c)
        _ = |c| := mul_one _
    have hac : -(a + c) ≤ |a + c| := neg_le_abs (a + c)
    simp only [h, x₁] at *; linarith
  obtain ⟨x, hx_mem, hhx⟩ :=
    intermediate_value_Icc hx₁_pos.le (by fun_prop : Continuous h).continuousOn ⟨hh0, hh1⟩
  rw [isSmallInPhaseSpectrallyStable_def, smallSyncInPhaseLinA_def, smallSyncInPhaseLinB_def,
    Dynamics.isDelaySyncSpectrallyStable_iff] at hstab
  set v : Fin 2 → ℂ := ![1, -1]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have := congrFun hv0 0; simp [v] at this
  have hnt : ¬ ((x : ℂ) = 0 ∧ ∀ i j : Fin 2, v i = v j) := by
    rintro ⟨_, hconst⟩; have h01 := hconst 0 1; simp [v] at h01; norm_num at h01
  have hchar : ODE.delayCharMatrix (Dynamics.symmTwoOscLinA a c) (Dynamics.symmTwoOscLinB a c)
      τ (x : ℂ) *ᵥ v = 0 := by
    rw [Dynamics.symmTwoOsc_delayCharMatrix_mulVec_zero_iff]
    refine ⟨by simp [v], ?_⟩
    have hroot : (x : ℂ) + ((a + c : ℝ) : ℂ) -
        (c : ℂ) * Complex.exp (-(x : ℂ) * (τ : ℂ)) = 0 := by
      have hcoe : -(x : ℂ) * (τ : ℂ) = ((-x * τ : ℝ) : ℂ) := by push_cast; ring
      rw [hcoe, ← Complex.ofReal_exp]
      exact_mod_cast hhx
    rw [hroot, zero_mul]
  have hre := hstab (x : ℂ) v hv_ne hchar hnt
  rw [Complex.ofReal_re] at hre
  linarith [hx_mem.1]

/-- Case-1 erratum witness for the small-buffer stability condition when $B / n_c < b / n_e$:
the scalar inequality holds yet the full two-oscillator DDE is spectrally unstable. -/
theorem not_isSmallInPhaseSpectrallyStable_of_core_le_edge :
    (1 : ℝ) * (1 / 1 - 2 / 1) * Real.cos (2 * Real.pi * 1) < 0 ∧
      ¬ IsSmallInPhaseSpectrallyStable 1 1 1 2 1 (2 * Real.pi) 1 := by
  refine ⟨by rw [mul_one, Real.cos_two_pi]; norm_num, fun hstab ↦ ?_⟩
  have hpos := neg_mul_cos_pos_of_isSmallInPhaseSpectrallyStable one_pos hstab
  rw [mul_one, Real.cos_two_pi] at hpos
  norm_num at hpos

/-- Case-1 Hopf-root erratum witness for the small-buffer stability condition when
$b / n_e < B / n_c < 2 (b / n_e)$: all parameters are strictly positive and the scalar criterion
holds, yet $z = i\sqrt{3}$ is an exact purely imaginary anti-phase characteristic root. -/
theorem not_isSmallInPhaseSpectrallyStable_hopf_witness :
    0 < 2 * Real.pi / (3 * Real.sqrt 3) ∧
      (1 : ℝ) * (3 / 1 - 2 / 1) *
        Real.cos ((3 * Real.sqrt 3 / 2) * (2 * Real.pi / (3 * Real.sqrt 3))) < 0 ∧
      ¬ IsSmallInPhaseSpectrallyStable 1 3 1 2 1
        (3 * Real.sqrt 3 / 2) (2 * Real.pi / (3 * Real.sqrt 3)) := by
  set τ : ℝ := 2 * Real.pi / (3 * Real.sqrt 3)
  set Ω : ℝ := 3 * Real.sqrt 3 / 2
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hΩτ : Ω * τ = Real.pi := by simp only [Ω, τ]; field_simp [hsqrt3_pos.ne']
  refine ⟨by positivity, by rw [hΩτ, Real.cos_pi]; norm_num, fun hstab ↦ ?_⟩
  rw [isSmallInPhaseSpectrallyStable_def, smallSyncInPhaseLinA_def, smallSyncInPhaseLinB_def,
    Dynamics.isDelaySyncSpectrallyStable_iff] at hstab
  set z : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
  set v : Fin 2 → ℂ := ![1, -1]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have := congrFun hv0 0; simp [v] at this
  have hnt : ¬ (z = 0 ∧ ∀ i j : Fin 2, v i = v j) := by
    rintro ⟨_, hconst⟩; have h01 := hconst 0 1; simp [v] at h01; norm_num at h01
  have harg : -z * (τ : ℂ) = (((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    have hr : -(Real.sqrt 3 * τ) = -2 * Real.pi / 3 := by simp only [τ]; field_simp [hsqrt3_pos.ne']
    calc -z * (τ : ℂ) = (((-(Real.sqrt 3 * τ) : ℝ) : ℂ) * Complex.I) := by
          simp only [z]; push_cast; ring
      _ = (((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by rw [hr]
  have hcos_val : Real.cos (-2 * Real.pi / 3) = -(1 / 2) := by
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin_val : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring,
      Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hexp : Complex.exp (-z * (τ : ℂ)) =
      (-(1 / 2 : ℂ) + (-(Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_val, hsin_val]
    push_cast; ring
  have hchar :
      ODE.delayCharMatrix
        (Dynamics.symmTwoOscLinA (-1 * (3 / 1) * Real.cos (Ω * τ))
          (1 * (2 / 1) * Real.cos (Ω * τ)))
        (Dynamics.symmTwoOscLinB (-1 * (3 / 1) * Real.cos (Ω * τ))
          (1 * (2 / 1) * Real.cos (Ω * τ)))
        τ z *ᵥ v = 0 := by
    rw [Dynamics.symmTwoOsc_delayCharMatrix_mulVec_zero_iff]
    refine ⟨by simp [v], ?_⟩
    rw [hΩτ, Real.cos_pi, hexp]
    have hfactor :
        z + ((-1 * (3 / 1) * -1 + 1 * (2 / 1) * -1 : ℝ) : ℂ) -
          ((1 * (2 / 1) * -1 : ℝ) : ℂ) *
            (-(1 / 2 : ℂ) + (-(Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
      simp only [z]; push_cast; ring
    rw [hfactor, zero_mul]
  have hre := hstab z v hv_ne hchar hnt
  have hzre : z.re = 0 := by simp [z]
  linarith

/-! ### Section 5.1 Discussion: Critical Coupling and High-Coupling Limits -/

/-- Frequency-detuning lower bound for small-buffer phase locking:
$|\omega_2 - \omega_1| \le |K_s (B / n_c)|$. -/
theorem small_critical_coupling_lower_bound
    {ω₁ ω₂ τ B n_c K_s Ω ϕ₀ : ℝ}
    (h1 : K_s * (B / n_c) * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁) :
    |ω₂ - ω₁| ≤ |K_s * (B / n_c)| := by
  rw [← h1, abs_mul, abs_mul]
  calc |K_s * (B / n_c)| * |Real.sin ϕ₀| * |Real.cos (Ω * τ)|
      ≤ |K_s * (B / n_c)| * 1 * 1 := by
        gcongr
        · exact Real.abs_sin_le_one ϕ₀
        · exact Real.abs_cos_le_one (Ω * τ)
    _ = |K_s * (B / n_c)| := by ring

/-- Below the critical coupling threshold $K_{c_s} = n_c |\omega_2 - \omega_1| / B$, no pair
$(\Omega, \phi_0)$ solves the small-buffer phase-locking balance equation. -/
theorem not_exists_small_sync_of_lt_critical
    {ω₁ ω₂ τ B n_c K_s : ℝ}
    (hB : 0 < B) (hnc : 0 < n_c) (hK_nonneg : 0 ≤ K_s)
    (hK_lt : K_s < n_c * |ω₂ - ω₁| / B) :
    ¬ ∃ Ω ϕ₀ : ℝ, K_s * (B / n_c) * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁ := by
  rintro ⟨Ω, ϕ₀, h1⟩
  have hbound := small_critical_coupling_lower_bound h1
  rw [abs_of_nonneg (mul_nonneg hK_nonneg (div_nonneg hB.le hnc.le))] at hbound
  have hle : n_c * |ω₂ - ω₁| / B ≤ K_s := by
    rw [div_le_iff₀ hB]
    have hmul := mul_le_mul_of_nonneg_left hbound hnc.le
    have hsimp : n_c * (K_s * (B / n_c)) = K_s * B := by field_simp [hnc.ne']
    linarith
  linarith

/-- As $K_s \to +\infty$ with $B / n_c > 0$ and $|\cos(\Omega \tau)| \ge c_0 > 0$,
$\sin \phi_0(K_s) \to 0$. -/
theorem small_large_coupling_sin_phi_tendsto_zero
    {B n_c ω₁ ω₂ τ c₀ : ℝ} {Ω ϕ₀ : ℝ → ℝ}
    (hB : 0 < B / n_c) (hc₀ : 0 < c₀)
    (hbal : ∀ᶠ K_s in Filter.atTop,
      K_s * (B / n_c) * Real.sin (ϕ₀ K_s) * Real.cos (Ω K_s * τ) = ω₂ - ω₁)
    (hcos : ∀ᶠ K_s in Filter.atTop, c₀ ≤ |Real.cos (Ω K_s * τ)|) :
    Filter.Tendsto (fun K_s ↦ Real.sin (ϕ₀ K_s)) Filter.atTop (nhds 0) :=
  tendsto_sin_phi_zero_of_balance hB hc₀ hbal hcos

/-- As $K_s \to +\infty$, if additionally $\phi_0(K_s) \in [0, \pi / 2]$ eventually, then
$\phi_0(K_s) \to 0$. -/
theorem small_large_coupling_phi_tendsto_zero
    {B n_c ω₁ ω₂ τ c₀ : ℝ} {Ω ϕ₀ : ℝ → ℝ}
    (hB : 0 < B / n_c) (hc₀ : 0 < c₀)
    (hbal : ∀ᶠ K_s in Filter.atTop,
      K_s * (B / n_c) * Real.sin (ϕ₀ K_s) * Real.cos (Ω K_s * τ) = ω₂ - ω₁)
    (hcos : ∀ᶠ K_s in Filter.atTop, c₀ ≤ |Real.cos (Ω K_s * τ)|)
    (hmem : ∀ᶠ K_s in Filter.atTop, ϕ₀ K_s ∈ Set.Icc 0 (Real.pi / 2)) :
    Filter.Tendsto ϕ₀ Filter.atTop (nhds 0) :=
  tendsto_phi_zero_of_sin_tendsto_zero
    (small_large_coupling_sin_phi_tendsto_zero hB hc₀ hbal hcos) hmem

/-- At $\Omega = \pi / \tau$ ($\tau > 0$), $\sin(\Omega \tau) = 0$, $\cos(\Omega \tau) = -1$,
the in-phase frequency equation holds at $\omega = \pi / \tau$, and the scalar stability
inequality holds whenever $K_s (B / n_c - b / n_e) > 0$. -/
theorem small_high_coupling_freq_eq_pi_div_tau
    {K_s B n_c b n_e τ : ℝ}
    (hτ : 0 < τ) (hKγ : 0 < K_s * (B / n_c - b / n_e)) :
    Real.sin ((Real.pi / τ) * τ) = 0 ∧
      Real.cos ((Real.pi / τ) * τ) = -1 ∧
      K_s * (B / n_c - b / n_e) * Real.cos ((Real.pi / τ) * τ) < 0 ∧
      Real.pi / τ = Real.pi / τ +
        K_s * (B / n_c - b / n_e) * Real.sin ((Real.pi / τ) * τ) := by
  have hπ : (Real.pi / τ) * τ = Real.pi := div_mul_cancel₀ Real.pi hτ.ne'
  refine ⟨by rw [hπ, Real.sin_pi], by rw [hπ, Real.cos_pi],
    by rw [hπ, Real.cos_pi]; linarith, by rw [hπ, Real.sin_pi, mul_zero, add_zero]⟩

/-- Large-coupling frequency asymptotics for the small-buffer in-phase branch: any solution family
$\Omega(K_s) \in [\pi / (2\tau), 3\pi / (2\tau)]$ of
$\Omega = \omega + K_s (B / n_c - b / n_e) \sin(\Omega \tau)$ converges to $\pi / \tau$ as
$K_s \to +\infty$. -/
theorem small_large_coupling_omega_tendsto_pi_div_tau
    {B n_c b n_e τ ω : ℝ} {Ω : ℝ → ℝ}
    (hγ : 0 < B / n_c - b / n_e) (hτ : 0 < τ)
    (hmem : ∀ᶠ K_s in Filter.atTop,
      Ω K_s ∈ Set.Icc (Real.pi / (2 * τ)) (3 * Real.pi / (2 * τ)))
    (hfreq : ∀ᶠ K_s in Filter.atTop,
      Ω K_s = ω + K_s * (B / n_c - b / n_e) * Real.sin (Ω K_s * τ)) :
    Filter.Tendsto Ω Filter.atTop (nhds (Real.pi / τ)) :=
  tendsto_pi_div_tau_of_freq_eq hγ hτ hmem hfreq

/-! ### Section 5.2: Intermediate-Buffer Synchronisation (Theorem 5.2.1) -/

/-- Exact phase-difference identity for the intermediate-buffer equally coupled model. -/
theorem interEquallyCoupledRHS_sub_eq
    (ω τ : Fin 2 → ℝ) (K_i : ℝ) (θ : Fin 2 → ℝ → ℝ) (t : ℝ) :
    interEquallyCoupledRHS ω τ K_i θ 0 t -
      interEquallyCoupledRHS ω τ K_i θ 1 t =
    (ω 0 - ω 1) -
      K_i * (Real.sin (θ 0 (t - τ 0) - θ 0 t) - Real.sin (θ 1 (t - τ 1) - θ 1 t)) -
      K_i * (Real.sin (θ 1 (t - τ 1) - θ 0 t) - Real.sin (θ 0 (t - τ 0) - θ 1 t)) := by
  simp only [interEquallyCoupledRHS_def, Fin.sum_univ_two]; ring

/-- Evaluation of `interEquallyCoupledRHS` for $m = 0$ along `syncPhaseTrajectory Ω ϕ₀`. -/
@[simp]
theorem interEquallyCoupledRHS_syncPhaseTrajectory_zero
    (ω₁ ω₂ τ K_i Ω ϕ₀ t : ℝ) :
    interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
      (syncPhaseTrajectory Ω ϕ₀) 0 t =
    ω₁ + K_i * Real.sin (Ω * τ) + K_i * Real.sin (Ω * τ + ϕ₀) := by
  simp only [interEquallyCoupledRHS_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    syncPhaseTrajectory_zero, syncPhaseTrajectory_one]
  have h0 : Ω * (t - τ) - Ω * t = -(Ω * τ) := by ring
  have h1 : Ω * (t - τ) - ϕ₀ - Ω * t = -(Ω * τ + ϕ₀) := by ring
  rw [h0, h1, Real.sin_neg, Real.sin_neg]; ring

/-- Evaluation of `interEquallyCoupledRHS` for $m = 1$ along `syncPhaseTrajectory Ω ϕ₀`. -/
@[simp]
theorem interEquallyCoupledRHS_syncPhaseTrajectory_one
    (ω₁ ω₂ τ K_i Ω ϕ₀ t : ℝ) :
    interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
      (syncPhaseTrajectory Ω ϕ₀) 1 t =
    ω₂ + K_i * Real.sin (Ω * τ) + K_i * Real.sin (Ω * τ - ϕ₀) := by
  simp only [interEquallyCoupledRHS_def, Fin.sum_univ_two, Matrix.cons_val_one,
    Matrix.cons_val_zero, syncPhaseTrajectory_zero, syncPhaseTrajectory_one]
  have h0 : Ω * (t - τ) - (Ω * t - ϕ₀) = -(Ω * τ - ϕ₀) := by ring
  have h1 : Ω * (t - τ) - ϕ₀ - (Ω * t - ϕ₀) = -(Ω * τ) := by ring
  rw [h0, h1, Real.sin_neg, Real.sin_neg]; ring

/-- Along `syncPhaseTrajectory Ω ϕ₀` with equal delay $\tau$, the intermediate-buffer
phase-difference right-hand side collapses to
$(\omega_1 - \omega_2) + 2 K_i \sin\phi_0 \cos(\Omega\tau)$. -/
theorem inter_phase_diff_steady_state
    (ω₁ ω₂ τ K_i Ω ϕ₀ t : ℝ) :
    interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
        (syncPhaseTrajectory Ω ϕ₀) 0 t -
      interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
        (syncPhaseTrajectory Ω ϕ₀) 1 t =
    (ω₁ - ω₂) + 2 * K_i * Real.sin ϕ₀ * Real.cos (Ω * τ) := by
  rw [interEquallyCoupledRHS_sub_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, syncPhaseTrajectory_zero,
    syncPhaseTrajectory_one]
  have h0 : Ω * (t - τ) - Ω * t = -Ω * τ := by ring
  have h1 : Ω * (t - τ) - ϕ₀ - (Ω * t - ϕ₀) = -Ω * τ := by ring
  have h2 : Ω * (t - τ) - ϕ₀ - Ω * t = -Ω * τ - ϕ₀ := by ring
  have h3 : Ω * (t - τ) - (Ω * t - ϕ₀) = -Ω * τ + ϕ₀ := by ring
  rw [h0, h1, h2, h3, sub_self, mul_zero, sub_zero, small_phase_diff_steady_state]; ring

/-- Sufficiency of the intermediate-buffer phase-locking balance and collective frequency
equations. -/
theorem thm2_inter_buffer_synchronisation
    {ω₁ ω₂ τ K_i Ω ϕ₀ : ℝ}
    (h1 : 2 * K_i * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁)
    (h2 : Ω = ω₁ + K_i * Real.sin (Ω * τ) + K_i * Real.sin (Ω * τ + ϕ₀))
    (m : Fin 2) (t : ℝ) :
    HasDerivAt (syncPhaseTrajectory Ω ϕ₀ m)
      (interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
        (syncPhaseTrajectory Ω ϕ₀) m t) t := by
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · rw [interEquallyCoupledRHS_syncPhaseTrajectory_zero, ← h2]
    exact hasDerivAt_syncPhaseTrajectory Ω ϕ₀ 0 t
  · have hsub := inter_phase_diff_steady_state ω₁ ω₂ τ K_i Ω ϕ₀ t
    rw [interEquallyCoupledRHS_syncPhaseTrajectory_zero, ← h2] at hsub
    have hrhs : interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
        (syncPhaseTrajectory Ω ϕ₀) 1 t = Ω := by linarith
    rw [hrhs]; exact hasDerivAt_syncPhaseTrajectory Ω ϕ₀ 1 t

/-- Exact characterization of phase-locked synchronised trajectories of the intermediate-buffer
coupled phase-oscillator model with common delay $\tau$. -/
theorem inter_buffer_synchronisation_iff
    (ω₁ ω₂ τ K_i Ω ϕ₀ : ℝ) :
    (∀ m : Fin 2, ∀ t : ℝ,
      HasDerivAt (syncPhaseTrajectory Ω ϕ₀ m)
        (interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
          (syncPhaseTrajectory Ω ϕ₀) m t) t) ↔
      2 * K_i * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁ ∧
      Ω = ω₁ + K_i * Real.sin (Ω * τ) + K_i * Real.sin (Ω * τ + ϕ₀) := by
  constructor
  · intro h
    have h0_raw := (hasDerivAt_syncPhaseTrajectory Ω ϕ₀ 0 0).unique (h 0 0)
    have h1_raw := (hasDerivAt_syncPhaseTrajectory Ω ϕ₀ 1 0).unique (h 1 0)
    have hsub := inter_phase_diff_steady_state ω₁ ω₂ τ K_i Ω ϕ₀ 0
    have h0 : Ω = ω₁ + K_i * Real.sin (Ω * τ) + K_i * Real.sin (Ω * τ + ϕ₀) := by
      simpa [interEquallyCoupledRHS_syncPhaseTrajectory_zero] using h0_raw
    exact ⟨by linarith, h0⟩
  · rintro ⟨h1, h2⟩ m t
    exact thm2_inter_buffer_synchronisation h1 h2 m t

/-- In-phase ($\phi_0 = 0$) equal-frequency specialization of intermediate-buffer synchronisation.
-/
theorem thm2_inter_buffer_synchronisation_equal_freq
    {ω τ K_i Ω : ℝ}
    (hΩ : Ω = ω + 2 * K_i * Real.sin (Ω * τ))
    (m : Fin 2) (t : ℝ) :
    HasDerivAt (syncPhaseTrajectory Ω 0 m)
      (interEquallyCoupledRHS (fun _ ↦ ω) (fun _ ↦ τ) K_i
        (syncPhaseTrajectory Ω 0) m t) t := by
  have hω : (fun _ : Fin 2 ↦ ω) = ![ω, ω] := by ext i; fin_cases i <;> rfl
  rw [hω]
  refine thm2_inter_buffer_synchronisation (by simp) ?_ m t
  calc Ω = ω + 2 * K_i * Real.sin (Ω * τ) := hΩ
    _ = _ := by rw [add_zero]; ring

/-- In the in-phase limit ($\phi_0 = 0$), the intermediate-buffer collective frequency expression
simplifies to $\omega + 2 K_i \sin(\Omega\tau)$. -/
theorem inter_sync_omega_of_zero_phase (ω τ K_i Ω : ℝ) :
    ω + K_i * Real.sin (Ω * τ) + K_i * Real.sin (Ω * τ + 0) =
      ω + 2 * K_i * Real.sin (Ω * τ) := by
  rw [add_zero]; ring

/-! ### Exact Earl--Strogatz Reduction and Genuine Spectral Stability for Intermediate Buffers -/

/-- Exact identification of the intermediate-buffer equally coupled model with the $n = 2$
Earl--Strogatz delayed coupled oscillator model at $K = -2 K_i$ and $f = \sin$. -/
theorem interEquallyCoupledRHS_eq_earlStrogatzRHS
    (ω₀ K_i τ₀ : ℝ) (θ : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    Dynamics.earlStrogatzRHS ω₀ (-2 * K_i) τ₀ Real.sin θ m t =
      interEquallyCoupledRHS (fun _ ↦ ω₀) (fun _ ↦ τ₀) K_i θ m t := by
  rw [Dynamics.earlStrogatzRHS_def, interEquallyCoupledRHS_def, Fintype.card_fin]
  push_cast; ring

/-- Instantaneous linearization matrix $A$ of the intermediate-buffer model around
`syncPhaseTrajectory Ω ϕ₀`. -/
def interSyncLinA (K_i Ω τ ϕ₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![K_i * Real.cos (Ω * τ) + K_i * Real.cos (Ω * τ + ϕ₀), 0],
      ![0, K_i * Real.cos (Ω * τ) + K_i * Real.cos (Ω * τ - ϕ₀)]]

/-- Definitional unfolding of `interSyncLinA`. -/
theorem interSyncLinA_def (K_i Ω τ ϕ₀ : ℝ) :
    interSyncLinA K_i Ω τ ϕ₀ =
      Matrix.of
        ![![K_i * Real.cos (Ω * τ) + K_i * Real.cos (Ω * τ + ϕ₀), 0],
          ![0, K_i * Real.cos (Ω * τ) + K_i * Real.cos (Ω * τ - ϕ₀)]] := by rfl

/-- Delayed linearization matrix $B$ of the intermediate-buffer model around
`syncPhaseTrajectory Ω ϕ₀`. -/
def interSyncLinB (K_i Ω τ ϕ₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-(K_i * Real.cos (Ω * τ)), -(K_i * Real.cos (Ω * τ + ϕ₀))],
      ![-(K_i * Real.cos (Ω * τ - ϕ₀)), -(K_i * Real.cos (Ω * τ))]]

/-- Definitional unfolding of `interSyncLinB`. -/
theorem interSyncLinB_def (K_i Ω τ ϕ₀ : ℝ) :
    interSyncLinB K_i Ω τ ϕ₀ =
      Matrix.of
        ![![-(K_i * Real.cos (Ω * τ)), -(K_i * Real.cos (Ω * τ + ϕ₀))],
          ![-(K_i * Real.cos (Ω * τ - ϕ₀)), -(K_i * Real.cos (Ω * τ))]] := by rfl

/-- At $\phi_0 = 0$, `interSyncLinA` coincides with `Dynamics.earlStrogatzLinA` at $K = -2 K_i$.
-/
@[simp]
theorem interSyncLinA_zero (K_i Ω τ : ℝ) :
    interSyncLinA K_i Ω τ 0 =
      Dynamics.earlStrogatzLinA (ι := Fin 2) (-2 * K_i) Ω τ Real.sin := by
  ext i j
  rw [interSyncLinA_def, Dynamics.earlStrogatzLinA_apply, (Real.hasDerivAt_sin (-Ω * τ)).deriv]
  have hneg : -Ω * τ = -(Ω * τ) := by ring
  rw [hneg, Real.cos_neg]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- At $\phi_0 = 0$, `interSyncLinB` coincides with `Dynamics.earlStrogatzLinB` at $K = -2 K_i$.
-/
@[simp]
theorem interSyncLinB_zero (K_i Ω τ : ℝ) :
    interSyncLinB K_i Ω τ 0 =
      Dynamics.earlStrogatzLinB (ι := Fin 2) (-2 * K_i) Ω τ Real.sin := by
  ext i j
  rw [interSyncLinB_def, Dynamics.earlStrogatzLinB_apply, (Real.hasDerivAt_sin (-Ω * τ)).deriv,
    Fintype.card_fin]
  have hneg : -Ω * τ = -(Ω * τ) := by ring
  rw [hneg, Real.cos_neg]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact Fréchet/directional linearization of `interEquallyCoupledRHS` around
`syncPhaseTrajectory Ω ϕ₀`. -/
theorem hasDerivAt_interEquallyCoupledRHS_sync
    (ω₁ ω₂ τ K_i Ω ϕ₀ : ℝ) (η : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
          (fun j s ↦ syncPhaseTrajectory Ω ϕ₀ j s + ε * η j s) m t)
      ((interSyncLinA K_i Ω τ ϕ₀ *ᵥ (fun j ↦ η j t) +
        interSyncLinB K_i Ω τ ϕ₀ *ᵥ (fun j ↦ η j (t - τ))) m) 0 := by
  have hfn :
      (fun ε : ℝ ↦
        interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
          (fun j s ↦ syncPhaseTrajectory Ω ϕ₀ j s + ε * η j s) m t) =
      (fun ε : ℝ ↦
        ![ω₁, ω₂] m -
          K_i *
            (Real.sin ((syncPhaseTrajectory Ω ϕ₀ 0 (t - τ) + ε * η 0 (t - τ)) -
                (syncPhaseTrajectory Ω ϕ₀ m t + ε * η m t)) +
              Real.sin ((syncPhaseTrajectory Ω ϕ₀ 1 (t - τ) + ε * η 1 (t - τ)) -
                (syncPhaseTrajectory Ω ϕ₀ m t + ε * η m t)))) := by
    ext ε; rw [interEquallyCoupledRHS_def, Fin.sum_univ_two]
  rw [hfn]
  have hd0 := hasDerivAt_sin_phase_diff (θ₀ := syncPhaseTrajectory Ω ϕ₀) (η := η) 0 m t τ
  have hd1 := hasDerivAt_sin_phase_diff (θ₀ := syncPhaseTrajectory Ω ϕ₀) (η := η) 1 m t τ
  refine (((hd0.add hd1).const_mul K_i).const_sub (![ω₁, ω₂] m)).congr_deriv ?_
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, interSyncLinA_def,
      interSyncLinB_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      syncPhaseTrajectory_zero, syncPhaseTrajectory_one]
    have h00 : Ω * (t - τ) - Ω * t = -(Ω * τ) := by ring
    have h10 : Ω * (t - τ) - ϕ₀ - Ω * t = -(Ω * τ + ϕ₀) := by ring
    rw [h00, h10, Real.cos_neg, Real.cos_neg]; ring
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, interSyncLinA_def,
      interSyncLinB_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      syncPhaseTrajectory_zero, syncPhaseTrajectory_one]
    have h01 : Ω * (t - τ) - (Ω * t - ϕ₀) = -(Ω * τ - ϕ₀) := by ring
    have h11 : Ω * (t - τ) - ϕ₀ - (Ω * t - ϕ₀) = -(Ω * τ) := by ring
    rw [h01, h11, Real.cos_neg, Real.cos_neg]; ring

/-- Exact directional linearization of `interEquallyCoupledRHS` around the in-phase trajectory
$\theta_j(s) = \Omega s$, matching `Dynamics.earlStrogatzLinA` and `Dynamics.earlStrogatzLinB`. -/
theorem hasDerivAt_interEquallyCoupledRHS_inPhase
    (ω₁ ω₂ τ K_i Ω : ℝ) (η : Fin 2 → ℝ → ℝ) (m : Fin 2) (t : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        interEquallyCoupledRHS ![ω₁, ω₂] (fun _ ↦ τ) K_i
          (fun j s ↦ Ω * s + ε * η j s) m t)
      ((Dynamics.earlStrogatzLinA (ι := Fin 2) (-2 * K_i) Ω τ Real.sin *ᵥ (fun j ↦ η j t) +
        Dynamics.earlStrogatzLinB (ι := Fin 2) (-2 * K_i) Ω τ Real.sin *ᵥ
          (fun j ↦ η j (t - τ))) m) 0 := by
  have h0 := hasDerivAt_interEquallyCoupledRHS_sync ω₁ ω₂ τ K_i Ω 0 η m t
  rw [interSyncLinA_zero, interSyncLinB_zero] at h0
  refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  have hfun : (fun j s ↦ syncPhaseTrajectory Ω 0 j s + ε * η j s) =
      (fun j s ↦ Ω * s + ε * η j s) := by ext j s; fin_cases j <;> simp
  rw [hfun]

/-- Spectral synchronisation stability of the intermediate-buffer model around
`syncPhaseTrajectory Ω ϕ₀`. -/
def IsInterSyncSpectrallyStable (K_i Ω τ ϕ₀ : ℝ) : Prop :=
  Dynamics.IsDelaySyncSpectrallyStable
    (interSyncLinA K_i Ω τ ϕ₀) (interSyncLinB K_i Ω τ ϕ₀) τ

/-- Definitional unfolding of `IsInterSyncSpectrallyStable`. -/
theorem isInterSyncSpectrallyStable_def (K_i Ω τ ϕ₀ : ℝ) :
    IsInterSyncSpectrallyStable K_i Ω τ ϕ₀ =
      Dynamics.IsDelaySyncSpectrallyStable
        (interSyncLinA K_i Ω τ ϕ₀) (interSyncLinB K_i Ω τ ϕ₀) τ := by rfl

/-- Spectral synchronisation stability of the intermediate-buffer model around the in-phase
($\phi_0 = 0$) synchronised trajectory. -/
def IsInterInPhaseSpectrallyStable (K_i Ω τ : ℝ) : Prop :=
  Dynamics.IsDelaySyncSpectrallyStable
    (interSyncLinA K_i Ω τ 0) (interSyncLinB K_i Ω τ 0) τ

/-- Definitional unfolding of `IsInterInPhaseSpectrallyStable`. -/
theorem isInterInPhaseSpectrallyStable_def (K_i Ω τ : ℝ) :
    IsInterInPhaseSpectrallyStable K_i Ω τ =
      Dynamics.IsDelaySyncSpectrallyStable
        (interSyncLinA K_i Ω τ 0) (interSyncLinB K_i Ω τ 0) τ := by rfl

/-- At $\phi_0 = 0$, `IsInterSyncSpectrallyStable` coincides with `IsInterInPhaseSpectrallyStable`.
-/
@[simp]
theorem isInterSyncSpectrallyStable_zero_iff (K_i Ω τ : ℝ) :
    IsInterSyncSpectrallyStable K_i Ω τ 0 ↔ IsInterInPhaseSpectrallyStable K_i Ω τ := by rfl

/-- Necessary and sufficient spectral stability criterion for the intermediate-buffer in-phase
synchronised state ($\tau > 0$): `IsInterInPhaseSpectrallyStable K_i Ω τ ↔ 2 K_i cos(Ωτ) < 0`. -/
theorem isInterInPhaseSpectrallyStable_iff {K_i Ω τ : ℝ} (hτ : 0 < τ) :
    IsInterInPhaseSpectrallyStable K_i Ω τ ↔ 2 * K_i * Real.cos (Ω * τ) < 0 := by
  rw [isInterInPhaseSpectrallyStable_def, interSyncLinA_zero, interSyncLinB_zero,
    ← Dynamics.isEarlStrogatzSpectrallyStable_def,
    Dynamics.isEarlStrogatzSpectrallyStable_iff (by norm_num) hτ,
    (Real.hasDerivAt_sin (-Ω * τ)).deriv]
  have hneg : -Ω * τ = -(Ω * τ) := by ring
  rw [hneg, Real.cos_neg]
  constructor <;> intro h <;> linarith

/-- Case-1 out-of-phase erratum witness for the intermediate-buffer stability condition:
with $K_i = 1$, $\Omega = \pi$, $\tau = 1$, and $\phi_0 = 2\pi / 3 \in (0, \pi)$, Eq. (36) holds
yet the full two-oscillator linearization admits a real positive anti-phase eigenvalue. -/
theorem not_isInterSyncSpectrallyStable_outOfPhase_witness :
    0 < 2 * Real.pi / 3 ∧
      2 * Real.pi / 3 < Real.pi ∧
      2 * (1 : ℝ) * Real.cos (Real.pi * 1) < 0 ∧
      ¬ IsInterSyncSpectrallyStable 1 Real.pi 1 (2 * Real.pi / 3) := by
  refine ⟨by positivity, by linarith [Real.pi_pos],
    by rw [mul_one, mul_one, Real.cos_pi]; norm_num, fun hstab ↦ ?_⟩
  rw [isInterSyncSpectrallyStable_def, Dynamics.isDelaySyncSpectrallyStable_iff] at hstab
  have hcos_p : Real.cos (Real.pi * 1 + 2 * Real.pi / 3) = 1 / 2 := by
    rw [show Real.pi * 1 + 2 * Real.pi / 3 = (Real.pi - Real.pi / 3) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hcos_m : Real.cos (Real.pi * 1 - 2 * Real.pi / 3) = 1 / 2 := by
    rw [show Real.pi * 1 - 2 * Real.pi / 3 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  set h : ℝ → ℝ := fun x ↦ x + 1 / 2 - (3 / 2) * Real.exp (-x)
  have hh0 : h 0 ≤ 0 := by simp [h]; norm_num
  have hh1 : 0 ≤ h 1 := by
    have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [h]; linarith
  obtain ⟨x, hx_mem, hhx⟩ :=
    intermediate_value_Icc zero_le_one (by fun_prop : Continuous h).continuousOn ⟨hh0, hh1⟩
  set v : Fin 2 → ℂ := ![1, -1]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have := congrFun hv0 0; simp [v] at this
  have hnt : ¬ ((x : ℂ) = 0 ∧ ∀ i j : Fin 2, v i = v j) := by
    rintro ⟨_, hconst⟩; have h01 := hconst 0 1; simp [v] at h01; norm_num at h01
  have hchar : ODE.delayCharMatrix (interSyncLinA 1 Real.pi 1 (2 * Real.pi / 3))
      (interSyncLinB 1 Real.pi 1 (2 * Real.pi / 3)) 1 (x : ℂ) *ᵥ v = 0 := by
    ext i
    rw [ODE.delayCharMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcos_0 : Real.cos (Real.pi * 1) = -1 := by rw [mul_one, Real.cos_pi]
    have hhxC : ((x : ℝ) : ℂ) + (1 / 2 : ℂ) - (3 / 2 : ℂ) * Complex.exp (-(x : ℂ)) = 0 := by
      have h0 : ((x + 1 / 2 - (3 / 2) * Real.exp (-x) : ℝ) : ℂ) = ((0 : ℝ) : ℂ) :=
        congrArg Complex.ofReal hhx
      push_cast at h0
      exact h0
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply, interSyncLinA_def, interSyncLinB_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.coe_algebraMap,
        Pi.zero_apply, v, hcos_0, hcos_p]
      norm_num
      linear_combination -hhxC
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply, interSyncLinA_def, interSyncLinB_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.coe_algebraMap,
        Pi.zero_apply, v, hcos_0, hcos_m]
      norm_num
      linear_combination hhxC
  have hre := hstab (x : ℂ) v hv_ne hchar hnt
  rw [Complex.ofReal_re] at hre
  linarith [hx_mem.1]

/-! ### Section 5.2 Discussion: Critical Coupling and High-Coupling Limits -/

/-- Frequency-detuning lower bound for intermediate-buffer phase locking:
$|\omega_2 - \omega_1| \le 2 |K_i|$. -/
theorem inter_critical_coupling_lower_bound
    {ω₁ ω₂ τ K_i Ω ϕ₀ : ℝ}
    (h1 : 2 * K_i * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁) :
    |ω₂ - ω₁| ≤ 2 * |K_i| := by
  rw [← h1, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
  calc 2 * |K_i| * |Real.sin ϕ₀| * |Real.cos (Ω * τ)|
      ≤ 2 * |K_i| * 1 * 1 := by
        gcongr
        · exact Real.abs_sin_le_one ϕ₀
        · exact Real.abs_cos_le_one (Ω * τ)
    _ = 2 * |K_i| := by ring

/-- Below the critical coupling threshold $K_{c_i} = |\omega_2 - \omega_1| / 2$, no pair
$(\Omega, \phi_0)$ solves the intermediate-buffer phase-locking balance equation. -/
theorem not_exists_inter_sync_of_lt_critical
    {ω₁ ω₂ τ K_i : ℝ}
    (hK_nonneg : 0 ≤ K_i) (hK_lt : K_i < |ω₂ - ω₁| / 2) :
    ¬ ∃ Ω ϕ₀ : ℝ, 2 * K_i * Real.sin ϕ₀ * Real.cos (Ω * τ) = ω₂ - ω₁ := by
  rintro ⟨Ω, ϕ₀, h1⟩
  have hbound := inter_critical_coupling_lower_bound h1
  rw [abs_of_nonneg hK_nonneg] at hbound
  linarith

/-- As $K_i \to +\infty$ with $|\cos(\Omega \tau)| \ge c_0 > 0$, $\sin \phi_0(K_i) \to 0$. -/
theorem inter_large_coupling_sin_phi_tendsto_zero
    {ω₁ ω₂ τ c₀ : ℝ} {Ω ϕ₀ : ℝ → ℝ}
    (hc₀ : 0 < c₀)
    (hbal : ∀ᶠ K_i in Filter.atTop,
      2 * K_i * Real.sin (ϕ₀ K_i) * Real.cos (Ω K_i * τ) = ω₂ - ω₁)
    (hcos : ∀ᶠ K_i in Filter.atTop, c₀ ≤ |Real.cos (Ω K_i * τ)|) :
    Filter.Tendsto (fun K_i ↦ Real.sin (ϕ₀ K_i)) Filter.atTop (nhds 0) := by
  refine tendsto_sin_phi_zero_of_balance (ω₁ := ω₁) (ω₂ := ω₂) two_pos hc₀ ?_ hcos
  filter_upwards [hbal] with K_i hK
  linarith

/-- As $K_i \to +\infty$, if additionally $\phi_0(K_i) \in [0, \pi / 2]$ eventually, then
$\phi_0(K_i) \to 0$. -/
theorem inter_large_coupling_phi_tendsto_zero
    {ω₁ ω₂ τ c₀ : ℝ} {Ω ϕ₀ : ℝ → ℝ}
    (hc₀ : 0 < c₀)
    (hbal : ∀ᶠ K_i in Filter.atTop,
      2 * K_i * Real.sin (ϕ₀ K_i) * Real.cos (Ω K_i * τ) = ω₂ - ω₁)
    (hcos : ∀ᶠ K_i in Filter.atTop, c₀ ≤ |Real.cos (Ω K_i * τ)|)
    (hmem : ∀ᶠ K_i in Filter.atTop, ϕ₀ K_i ∈ Set.Icc 0 (Real.pi / 2)) :
    Filter.Tendsto ϕ₀ Filter.atTop (nhds 0) :=
  tendsto_phi_zero_of_sin_tendsto_zero
    (inter_large_coupling_sin_phi_tendsto_zero hc₀ hbal hcos) hmem

/-- At $\Omega = \pi / \tau$ ($\tau > 0$), $\sin(\Omega \tau) = 0$, $\cos(\Omega \tau) = -1$,
the in-phase state is spectrally stable for every $K_i > 0$, and the in-phase frequency equation
holds at $\omega = \pi / \tau$. -/
theorem inter_high_coupling_freq_eq_pi_div_tau
    {K_i τ : ℝ} (hτ : 0 < τ) (hK : 0 < K_i) :
    Real.sin ((Real.pi / τ) * τ) = 0 ∧
      Real.cos ((Real.pi / τ) * τ) = -1 ∧
      IsInterInPhaseSpectrallyStable K_i (Real.pi / τ) τ ∧
      Real.pi / τ = Real.pi / τ + 2 * K_i * Real.sin ((Real.pi / τ) * τ) := by
  have hπ : (Real.pi / τ) * τ = Real.pi := div_mul_cancel₀ Real.pi hτ.ne'
  refine ⟨by rw [hπ, Real.sin_pi], by rw [hπ, Real.cos_pi],
    by rw [isInterInPhaseSpectrallyStable_iff hτ, hπ, Real.cos_pi]; linarith,
    by rw [hπ, Real.sin_pi, mul_zero, add_zero]⟩

/-- Large-coupling frequency asymptotics for the intermediate-buffer in-phase branch: any solution
family $\Omega(K_i) \in [\pi / (2\tau), 3\pi / (2\tau)]$ of
$\Omega = \omega + 2 K_i \sin(\Omega \tau)$ converges to $\pi / \tau$ as $K_i \to +\infty$. -/
theorem inter_large_coupling_omega_tendsto_pi_div_tau
    {τ ω : ℝ} {Ω : ℝ → ℝ}
    (hτ : 0 < τ)
    (hmem : ∀ᶠ K_i in Filter.atTop,
      Ω K_i ∈ Set.Icc (Real.pi / (2 * τ)) (3 * Real.pi / (2 * τ)))
    (hfreq : ∀ᶠ K_i in Filter.atTop,
      Ω K_i = ω + 2 * K_i * Real.sin (Ω K_i * τ)) :
    Filter.Tendsto Ω Filter.atTop (nhds (Real.pi / τ)) := by
  refine tendsto_pi_div_tau_of_freq_eq (ω := ω) two_pos hτ hmem ?_
  filter_upwards [hfreq] with K_i hK
  linarith

end Papers.arxiv_2303_10220
