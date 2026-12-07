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

public import Papers.arxiv_2211_10020.Controller
public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Sampled-Data Closed-Loop Stability and Appendix Part 1 Inequalities

This module formalizes Section 4 (Part 1, lines 513–577) and Appendix A Parts 1.a–1.d
(lines 689–803) of Cothren, Bianchin, Dean, and Dall'Anese,
*Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`, `main-corrected-2.tex`).

## Main declarations

- `Papers.arxiv_2211_10020.IsIntervalPlantFlow`,
  `Papers.arxiv_2211_10020.IsSampledClosedLoopSequence`,
  `Papers.arxiv_2211_10020.IsPerceptionClosedLoopTrajectory.to_isSampledClosedLoopSequence`:
  the sampled-time counterpart Eq. (6) (`\eqref{eq:closedloop_sampled}`) of the perception-based
  closed-loop system.
- `Papers.arxiv_2211_10020.sampledTrackingError`,
  `Papers.arxiv_2211_10020.lyapunovDecayFactor`,
  `Papers.arxiv_2211_10020.projGradContractionFactor`,
  `Papers.arxiv_2211_10020.stabilityMatrixM1`,
  `Papers.arxiv_2211_10020.stabilityMatrixM2`,
  `Papers.arxiv_2211_10020.stabilityVectorM3`,
  `Papers.arxiv_2211_10020.stabilityVectorM3Paper`,
  `Papers.arxiv_2211_10020.repairedStabilityMatrixM1`,
  `Papers.arxiv_2211_10020.repairedStabilityMatrixM2`,
  `Papers.arxiv_2211_10020.repairedStabilityVectorM3`: tracking error `z_k`, contraction factors
  `c_w` and `c_P`, matrices `M_1, M_2, M_3` (Eqs. (7)–(9), lines 531–548), and the repaired
  post-update system matrices `\widetilde M_1, \widetilde M_2, \widetilde M_3` (see
  `README.md#formalization-notes`).
- `Papers.arxiv_2211_10020.SatisfiesThm1Conditions`,
  `Papers.arxiv_2211_10020.lyapunovDecayFactor_lt_one_iff`,
  `Papers.arxiv_2211_10020.projGradContractionFactor_mem_Ico`,
  `Papers.arxiv_2211_10020.trace_lt_one_add_det_stabilityMatrixM1_iff`,
  `Papers.arxiv_2211_10020.trace_lt_one_add_det_repairedStabilityMatrixM1_iff`: step-size,
  sampling-period, and exact Jury Schur stability conditions (Eq. (10),
  `\eqref{eq:conditions_thm1}`,
  lines 557–561, 827–831).
- `Papers.arxiv_2211_10020.part1a_preUpdate_lyapunov_decay_le`,
  `Papers.arxiv_2211_10020.part1a_postUpdate_lyapunov_decay_le`,
  `Papers.arxiv_2211_10020.part1b_state_deviation_le`,
  `Papers.arxiv_2211_10020.projectedGradStep_contraction`,
  `Papers.arxiv_2211_10020.projectedGradStep_state_sensitivity`,
  `Papers.arxiv_2211_10020.part1b_control_increment_bound`,
  `Papers.arxiv_2211_10020.part1c_control_tracking_bound`,
  `Papers.arxiv_2211_10020.part1d_postUpdate_summary_bounds`: Appendix A Parts 1.a–1.d
  (Eq. (14) `\eqref{eq:lyap-Florian-As2-bound}`, Eq. (18) `\eqref{eq:summary}`, lines 697–803).

## Source correspondence

- `main-corrected-2.tex`, lines 513–577 and 689–803:
  `\label{sec:stability}`, Eq. (6) (`\label{eq:closedloop_sampled}`),
  Eq. (7) (`\label{eq:matrixM}`), Eq. (10) (`\label{eq:conditions_thm1}`),
  Eq. (14) (`\label{eq:lyap-Florian-As2-bound}`), Eq. (18) (`\label{eq:summary}`).
  See `README.md#formalization-notes` for the eight minor repairable formula discrepancies
  documented and proved in `ErrataWitnesses.lean`.
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_10020

/-! ### Sampled-Time Closed-Loop System (`\eqref{eq:closedloop_sampled}`) -/

section SampledSystem

variable {E_x E_u E_w E_z : Type*}
  [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

/-- Sampled flow relation `x₁ = F(x₀, v, w)` over a sampling interval `[t₀, t₀ + \tau]` for the
continuous-time plant `\dot X(t) = f(X(t), v, w(t))` with constant control `v`
(`main-corrected-2.tex`, lines 517–527). -/
def IsIntervalPlantFlow (f : E_x → E_u → E_w → E_x) (X : Set E_x) (W : Set E_w)
    (τ t₀ : ℝ) (x₀ : E_x) (v : E_u) (w : ℝ → E_w) (x₁ : E_x) : Prop :=
  ∃ sol : ℝ → E_x,
    sol t₀ = x₀ ∧ sol (t₀ + τ) = x₁ ∧
      ContinuousOn sol (Icc t₀ (t₀ + τ)) ∧
      (∀ t ∈ Icc t₀ (t₀ + τ), sol t ∈ X ∧ w t ∈ W) ∧
      ∀ t ∈ Ioo t₀ (t₀ + τ), HasDerivAt sol (f (sol t) v (w t)) t

omit [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
theorem isIntervalPlantFlow_def (f : E_x → E_u → E_w → E_x) (X : Set E_x) (W : Set E_w)
    (τ t₀ : ℝ) (x₀ : E_x) (v : E_u) (w : ℝ → E_w) (x₁ : E_x) :
    IsIntervalPlantFlow f X W τ t₀ x₀ v w x₁ =
      (∃ sol : ℝ → E_x,
        sol t₀ = x₀ ∧ sol (t₀ + τ) = x₁ ∧
          ContinuousOn sol (Icc t₀ (t₀ + τ)) ∧
          (∀ t ∈ Icc t₀ (t₀ + τ), sol t ∈ X ∧ w t ∈ W) ∧
          ∀ t ∈ Ioo t₀ (t₀ + τ), HasDerivAt sol (f (sol t) v (w t)) t) := by
  rfl

omit [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
@[simp] theorem isIntervalPlantFlow_iff {f : E_x → E_u → E_w → E_x} {X : Set E_x} {W : Set E_w}
    {τ t₀ : ℝ} {x₀ : E_x} {v : E_u} {w : ℝ → E_w} {x₁ : E_x} :
    IsIntervalPlantFlow f X W τ t₀ x₀ v w x₁ ↔
      ∃ sol : ℝ → E_x,
        sol t₀ = x₀ ∧ sol (t₀ + τ) = x₁ ∧
          ContinuousOn sol (Icc t₀ (t₀ + τ)) ∧
          (∀ t ∈ Icc t₀ (t₀ + τ), sol t ∈ X ∧ w t ∈ W) ∧
          ∀ t ∈ Ioo t₀ (t₀ + τ), HasDerivAt sol (f (sol t) v (w t)) t :=
  Iff.rfl

/-- Discrete-time sampled closed-loop system `\eqref{eq:closedloop_sampled}` (lines 501–509) at
sampling instants `t_k = k \tau`. -/
def IsSampledClosedLoopSequence (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U_c : Set E_u) (W : Set E_w)
    (q : E_x → E_z) (p_hat : E_z → E_x)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ)
    (w : ℝ → E_w) (x_seq : ℕ → E_x) (u_seq : ℕ → E_u) (ζ_seq : ℕ → E_z) : Prop :=
  0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
    (∀ k : ℕ,
      IsIntervalPlantFlow f X W τ (samplingTime τ k) (x_seq k) (u_seq k) w (x_seq (k + 1))) ∧
    (∀ k : ℕ, ζ_seq k = q (x_seq k)) ∧
    ∀ k : ℕ, u_seq (k + 1) =
      projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (p_hat (ζ_seq (k + 1)))

theorem isSampledClosedLoopSequence_def (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U_c : Set E_u) (W : Set E_w)
    (q : E_x → E_z) (p_hat : E_z → E_x)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ)
    (w : ℝ → E_w) (x_seq : ℕ → E_x) (u_seq : ℕ → E_u) (ζ_seq : ℕ → E_z) :
    IsSampledClosedLoopSequence f X U_c W q p_hat grad_ϕ grad_ψ H τ η w x_seq u_seq ζ_seq =
      (0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
        (∀ k : ℕ,
          IsIntervalPlantFlow f X W τ (samplingTime τ k) (x_seq k) (u_seq k) w (x_seq (k + 1))) ∧
        (∀ k : ℕ, ζ_seq k = q (x_seq k)) ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k)
            (p_hat (ζ_seq (k + 1)))) := by
  rfl

@[simp] theorem isSampledClosedLoopSequence_iff {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U_c : Set E_u} {W : Set E_w}
    {q : E_x → E_z} {p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {τ η : ℝ}
    {w : ℝ → E_w} {x_seq : ℕ → E_x} {u_seq : ℕ → E_u} {ζ_seq : ℕ → E_z} :
    IsSampledClosedLoopSequence f X U_c W q p_hat grad_ϕ grad_ψ H τ η w x_seq u_seq ζ_seq ↔
      0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
        (∀ k : ℕ,
          IsIntervalPlantFlow f X W τ (samplingTime τ k) (x_seq k) (u_seq k) w (x_seq (k + 1))) ∧
        (∀ k : ℕ, ζ_seq k = q (x_seq k)) ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k)
            (p_hat (ζ_seq (k + 1))) :=
  Iff.rfl

/-- Sampling any continuous-time closed-loop perception trajectory
`\eqref{eq:closedloop_perception}` at times `t_k = k \tau` yields a discrete-time sampled
closed-loop sequence `\eqref{eq:closedloop_sampled}` (`main-corrected-2.tex`, lines 513–527). -/
theorem IsPerceptionClosedLoopTrajectory.to_isSampledClosedLoopSequence
    {f : E_x → E_u → E_w → E_x} {X : Set E_x} {U_c : Set E_u} {W : Set E_w}
    {q : E_x → E_z} {p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {τ η : ℝ}
    {w : ℝ → E_w} {x : ℝ → E_x} {u_seq : ℕ → E_u} {ζ_seq : ℕ → E_z}
    (htraj : IsPerceptionClosedLoopTrajectory f X U_c W q p_hat grad_ϕ grad_ψ H τ η
      w x u_seq ζ_seq) :
    IsSampledClosedLoopSequence f X U_c W q p_hat grad_ϕ grad_ψ H τ η
      w (fun k ↦ x (samplingTime τ k)) u_seq ζ_seq := by
  rw [isPerceptionClosedLoopTrajectory_iff] at htraj
  rcases htraj with ⟨hτ, hη, hu0, hx_cont, hmem, hderiv, hζ, hu⟩
  rw [isSampledClosedLoopSequence_iff]
  refine ⟨hτ, hη, hu0, ?_, hζ, hu⟩
  intro k
  rw [isIntervalPlantFlow_iff]
  have hk_nonneg : 0 ≤ samplingTime τ k := by
    rw [samplingTime_def]
    exact mul_nonneg (Nat.cast_nonneg k) (le_of_lt hτ)
  have hsub_Ici : Icc (samplingTime τ k) (samplingTime τ k + τ) ⊆ Ici 0 :=
    fun t ht ↦ le_trans hk_nonneg ht.1
  refine ⟨x, rfl, by rw [samplingTime_succ], hx_cont.mono hsub_Ici, ?_, ?_⟩
  · intro t ht
    rcases hmem t (hsub_Ici ht) with ⟨hx_mem, _, hw_mem⟩
    exact ⟨hx_mem, hw_mem⟩
  · intro t ht
    have ht_oo : t ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)) := by
      rwa [samplingTime_succ]
    have hd := hderiv k t ht_oo
    have ht_Ico : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
      refine ⟨le_of_lt ?_, ?_⟩
      · simpa [samplingTime_def] using ht_oo.1
      · simpa [samplingTime_def, add_mul] using ht_oo.2
    rwa [zohControl_eq_of_mem_Ico hτ u_seq ht_Ico] at hd

/-- Sampled tracking error vector
`z_k := (x_k - x_k^*, u_k - u_k^*) \in \mathrm{WithLp}\ 2\ (E_x \times E_u)` equipped with the
Euclidean product norm `\|z_k\| = \sqrt{\|x_k - x_k^*\|^2 + \|u_k - u_k^*\|^2}`
(`main-corrected-2.tex`, line 530). -/
def sampledTrackingError (x_seq x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u) (k : ℕ) :
    WithLp 2 (E_x × E_u) :=
  WithLp.toLp 2 (x_seq k - x_star k, u_seq k - u_star k)

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
theorem sampledTrackingError_def (x_seq x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u) (k : ℕ) :
    sampledTrackingError x_seq x_star u_seq u_star k =
      WithLp.toLp 2 (x_seq k - x_star k, u_seq k - u_star k) := by
  rfl

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
@[simp] theorem norm_sampledTrackingError_sq (x_seq x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u)
    (k : ℕ) :
    ‖sampledTrackingError x_seq x_star u_seq u_star k‖ ^ 2 =
      ‖x_seq k - x_star k‖ ^ 2 + ‖u_seq k - u_star k‖ ^ 2 := by
  simp [sampledTrackingError, WithLp.prod_norm_sq_eq_of_L2]

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
theorem norm_sampledTrackingError (x_seq x_star : ℕ → E_x) (u_seq u_star : ℕ → E_u) (k : ℕ) :
    ‖sampledTrackingError x_seq x_star u_seq u_star k‖ =
      Real.sqrt (‖x_seq k - x_star k‖ ^ 2 + ‖u_seq k - u_star k‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sampledTrackingError_sq]

end SampledSystem

/-! ### Contraction Constants and System Matrices `M_1, M_2, M_3` (lines 512–543) -/

section StabilityMatrices

/-- Plant Lyapunov inter-sample decay factor `c_w := e^{-d_3 \tau / 2} \sqrt{d_2 / d_1}`
(`main-corrected-2.tex`, lines 536, 712). -/
noncomputable def lyapunovDecayFactor (d₁ d₂ d₃ τ : ℝ) : ℝ :=
  Real.exp (-d₃ * τ / 2) * Real.sqrt (d₂ / d₁)

theorem lyapunovDecayFactor_def (d₁ d₂ d₃ τ : ℝ) :
    lyapunovDecayFactor d₁ d₂ d₃ τ = Real.exp (-d₃ * τ / 2) * Real.sqrt (d₂ / d₁) := by
  rfl

@[simp] theorem lyapunovDecayFactor_apply (d₁ d₂ d₃ τ : ℝ) :
    lyapunovDecayFactor d₁ d₂ d₃ τ = Real.exp (-d₃ * τ / 2) * Real.sqrt (d₂ / d₁) := by
  rfl

theorem lyapunovDecayFactor_nonneg (d₁ d₂ d₃ τ : ℝ) :
    0 ≤ lyapunovDecayFactor d₁ d₂ d₃ τ :=
  mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)

theorem lyapunovDecayFactor_pos {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (d₃ τ : ℝ) :
    0 < lyapunovDecayFactor d₁ d₂ d₃ τ :=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (div_pos hd₂ hd₁))

/-- Equivalence between the sampling-period condition `\tau > \frac{1}{d_3} \log(d_2 / d_1)` in
`\eqref{eq:conditions_thm1}` (lines 541, 808) and the strict contraction property `c_w < 1`. -/
theorem lyapunovDecayFactor_lt_one_iff {d₁ d₂ d₃ τ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) :
    lyapunovDecayFactor d₁ d₂ d₃ τ < 1 ↔ (1 / d₃) * Real.log (d₂ / d₁) < τ := by
  rw [lyapunovDecayFactor_apply]
  have hdiv : 0 < d₂ / d₁ := div_pos hd₂ hd₁
  have hsqrt : Real.sqrt (d₂ / d₁) = Real.exp (Real.log (d₂ / d₁) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv]
    ring_nf
  rw [hsqrt, ← Real.exp_add, Real.exp_lt_one_iff]
  constructor
  · intro hlt
    have h1 : Real.log (d₂ / d₁) < d₃ * τ := by linarith
    rw [one_div, inv_mul_lt_iff₀ hd₃]
    exact h1
  · intro hlt
    rw [one_div, inv_mul_lt_iff₀ hd₃] at hlt
    linarith

/-- Projected-gradient contraction factor `c_P := \sqrt{1 - \eta (2 \mu - \eta \ell^2)}`
(`main-corrected-2.tex`, line 536). -/
noncomputable def projGradContractionFactor (η μ ℓ : ℝ) : ℝ :=
  Real.sqrt (1 - η * (2 * μ - η * ℓ ^ 2))

theorem projGradContractionFactor_def (η μ ℓ : ℝ) :
    projGradContractionFactor η μ ℓ = Real.sqrt (1 - η * (2 * μ - η * ℓ ^ 2)) := by
  rfl

@[simp] theorem projGradContractionFactor_apply (η μ ℓ : ℝ) :
    projGradContractionFactor η μ ℓ = Real.sqrt (1 - η * (2 * μ - η * ℓ ^ 2)) := by
  rfl

theorem projGradContractionFactor_nonneg (η μ ℓ : ℝ) :
    0 ≤ projGradContractionFactor η μ ℓ :=
  Real.sqrt_nonneg _

/-- Under the step-size condition `\eta \in (0, 2 \mu / \ell^2)` in `\eqref{eq:conditions_thm1}`
(line 542) with `0 < \mu \le \ell`, the discriminant `1 - \eta (2 \mu - \eta \ell^2)` is
non-negative and strictly less than `1`, so `c_P \in [0, 1)` (`main-IFAC-LC-v5.tex`, line 810). -/
theorem projGradContractionFactor_mem_Ico {η μ ℓ : ℝ}
    (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) (hη : η ∈ Ioo 0 (2 * μ / ℓ ^ 2)) :
    projGradContractionFactor η μ ℓ ∈ Ico 0 1 := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le hμ hμℓ
  have hℓ2 : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
  rcases hη with ⟨hη_pos, hη_lt⟩
  have h_inner_pos : 0 < 2 * μ - η * ℓ ^ 2 := by
    have hmul : η * ℓ ^ 2 < 2 * μ := (lt_div_iff₀ hℓ2).mp hη_lt
    linarith
  have h_rad_lt : 1 - η * (2 * μ - η * ℓ ^ 2) < 1 := by nlinarith
  have h_rad_nonneg : 0 ≤ 1 - η * (2 * μ - η * ℓ ^ 2) := by
    have h_comp : 1 - η * (2 * μ - η * ℓ ^ 2) =
        (1 - η * μ) ^ 2 + η ^ 2 * (ℓ ^ 2 - μ ^ 2) := by ring
    have h_diff_nonneg : 0 ≤ ℓ ^ 2 - μ ^ 2 := by nlinarith
    have h_term2_nonneg : 0 ≤ η ^ 2 * (ℓ ^ 2 - μ ^ 2) :=
      mul_nonneg (sq_nonneg η) h_diff_nonneg
    nlinarith [sq_nonneg (1 - η * μ)]
  rw [projGradContractionFactor_apply, mem_Ico]
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  calc Real.sqrt (1 - η * (2 * μ - η * ℓ ^ 2))
      < Real.sqrt 1 := Real.sqrt_lt_sqrt h_rad_nonneg h_rad_lt
    _ = 1 := Real.sqrt_one

/-- Step-size and sampling-period conditions `\eqref{eq:conditions_thm1}` of Theorem 1
(`main-corrected-2.tex`, lines 557–561):
`\tau > \frac{1}{d_3} \log(d_2 / d_1)` and `\eta \in (0, 2 \mu / \ell^2)`. -/
def SatisfiesThm1Conditions (d₁ d₂ d₃ μ ℓ τ η : ℝ) : Prop :=
  (1 / d₃) * Real.log (d₂ / d₁) < τ ∧ η ∈ Ioo 0 (2 * μ / ℓ ^ 2)

theorem satisfiesThm1Conditions_def (d₁ d₂ d₃ μ ℓ τ η : ℝ) :
    SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η =
      ((1 / d₃) * Real.log (d₂ / d₁) < τ ∧ η ∈ Ioo 0 (2 * μ / ℓ ^ 2)) := by
  rfl

@[simp] theorem satisfiesThm1Conditions_iff {d₁ d₂ d₃ μ ℓ τ η : ℝ} :
    SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η ↔
      (1 / d₃) * Real.log (d₂ / d₁) < τ ∧ η ∈ Ioo 0 (2 * μ / ℓ ^ 2) :=
  Iff.rfl

/-- System transition matrix `M_1 \in \mathbb{R}^{2 \times 2}` (`\eqref{eq:matrixM}`,
lines 514–517):
`M_1 = \begin{bmatrix} c_P & \eta \ell_x \ell_{h_u} c_w / \sqrt{d_1} \\
c_w \ell_{h_u} \sqrt{d_1} (1 + c_P) & c_w (1 + c_w \eta \ell_x \ell_{h_u}^2) \end{bmatrix}`. -/
noncomputable def stabilityMatrixM1 (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c_P
    | 0, 1 => η * ℓ_x * ℓ_hu * c_w / Real.sqrt d₁
    | 1, 0 => c_w * ℓ_hu * Real.sqrt d₁ * (1 + c_P)
    | 1, 1 => c_w * (1 + c_w * η * ℓ_x * ℓ_hu ^ 2)

theorem stabilityMatrixM1_def (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => c_P
        | 0, 1 => η * ℓ_x * ℓ_hu * c_w / Real.sqrt d₁
        | 1, 0 => c_w * ℓ_hu * Real.sqrt d₁ * (1 + c_P)
        | 1, 1 => c_w * (1 + c_w * η * ℓ_x * ℓ_hu ^ 2) := by
  rfl

@[simp] theorem stabilityMatrixM1_zero_zero (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁ 0 0 = c_P := by
  rfl

@[simp] theorem stabilityMatrixM1_zero_one (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁ 0 1 = η * ℓ_x * ℓ_hu * c_w / Real.sqrt d₁ := by
  rfl

@[simp] theorem stabilityMatrixM1_one_zero (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁ 1 0 = c_w * ℓ_hu * Real.sqrt d₁ * (1 + c_P) := by
  rfl

@[simp] theorem stabilityMatrixM1_one_one (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁ 1 1 = c_w * (1 + c_w * η * ℓ_x * ℓ_hu ^ 2) := by
  rfl

/-- Input sensitivity matrix `M_2 \in \mathbb{R}^{2 \times 2}` (`main-corrected-2.tex`,
lines 538–543):
`M_2 = \begin{bmatrix} 1 & \eta \ell_x \ell_{h_u} \\
c_w \ell_{h_u} \sqrt{d_1} (c_P + 1) & c_w \sqrt{d_1} \ell_{h_u} \eta \ell_x \ell_{h_u}
\end{bmatrix}`. -/
noncomputable def stabilityMatrixM2 (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => η * ℓ_x * ℓ_hu
    | 1, 0 => c_w * ℓ_hu * Real.sqrt d₁ * (c_P + 1)
    | 1, 1 => c_w * Real.sqrt d₁ * ℓ_hu * η * ℓ_x * ℓ_hu

theorem stabilityMatrixM2_def (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM2 c_P c_w η ℓ_x ℓ_hu d₁ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => η * ℓ_x * ℓ_hu
        | 1, 0 => c_w * ℓ_hu * Real.sqrt d₁ * (c_P + 1)
        | 1, 1 => c_w * Real.sqrt d₁ * ℓ_hu * η * ℓ_x * ℓ_hu := by
  rfl

@[simp] theorem stabilityMatrixM2_zero_zero (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM2 c_P c_w η ℓ_x ℓ_hu d₁ 0 0 = 1 := by
  rfl

@[simp] theorem stabilityMatrixM2_zero_one (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM2 c_P c_w η ℓ_x ℓ_hu d₁ 0 1 = η * ℓ_x * ℓ_hu := by
  rfl

@[simp] theorem stabilityMatrixM2_one_zero (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM2 c_P c_w η ℓ_x ℓ_hu d₁ 1 0 = c_w * ℓ_hu * Real.sqrt d₁ * (c_P + 1) := by
  rfl

@[simp] theorem stabilityMatrixM2_one_one (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    stabilityMatrixM2 c_P c_w η ℓ_x ℓ_hu d₁ 1 1 =
      c_w * Real.sqrt d₁ * ℓ_hu * η * ℓ_x * ℓ_hu := by
  rfl

/-- Disturbance sensitivity vector `M_3 \in \mathbb{R}^2` as printed in Section 4
(`main-corrected-2.tex`, lines 544–547). -/
noncomputable def stabilityVectorM3Paper (c_w η ℓ_x ℓ_hu d₁ τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => c_w * η * ℓ_x * ℓ_hu ^ 2 * (Real.sqrt τ + 1)
    | 1 => (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * Real.sqrt τ

theorem stabilityVectorM3Paper_def (c_w η ℓ_x ℓ_hu d₁ τ : ℝ) :
    stabilityVectorM3Paper c_w η ℓ_x ℓ_hu d₁ τ =
      WithLp.toLp 2 fun i ↦
        match i with
        | 0 => c_w * η * ℓ_x * ℓ_hu ^ 2 * (Real.sqrt τ + 1)
        | 1 => (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * Real.sqrt τ := by
  rfl

/-- Disturbance sensitivity vector `M_3 \in \mathbb{R}^2` matching the Appendix system summary
`\eqref{eq:summary}` (lines 766, 772) for `\omega_k = [\|u_k - u_k^*\|, W_k]^\top`:
`M_3 = \begin{bmatrix} \frac{\eta \ell_x \ell_{h_u}}{\sqrt{d_1}} \sqrt{\tau} \\
\sqrt{\tau} (1 + c_w \eta \ell_x \ell_{h_u}^2) \end{bmatrix}`. -/
noncomputable def stabilityVectorM3 (c_w η ℓ_x ℓ_hu d₁ τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * Real.sqrt τ
    | 1 => Real.sqrt τ * (1 + c_w * η * ℓ_x * ℓ_hu ^ 2)

theorem stabilityVectorM3_def (c_w η ℓ_x ℓ_hu d₁ τ : ℝ) :
    stabilityVectorM3 c_w η ℓ_x ℓ_hu d₁ τ =
      WithLp.toLp 2 fun i ↦
        match i with
        | 0 => (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * Real.sqrt τ
        | 1 => Real.sqrt τ * (1 + c_w * η * ℓ_x * ℓ_hu ^ 2) := by
  rfl

@[simp] theorem stabilityVectorM3_zero (c_w η ℓ_x ℓ_hu d₁ τ : ℝ) :
    stabilityVectorM3 c_w η ℓ_x ℓ_hu d₁ τ 0 =
      (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * Real.sqrt τ := by
  rfl

@[simp] theorem stabilityVectorM3_one (c_w η ℓ_x ℓ_hu d₁ τ : ℝ) :
    stabilityVectorM3 c_w η ℓ_x ℓ_hu d₁ τ 1 =
      Real.sqrt τ * (1 + c_w * η * ℓ_x * ℓ_hu ^ 2) := by
  rfl

/-- Determinant of `M_1`: when `d_1 > 0`,
`\det(M_1) = c_P c_w - c_w^2 \eta \ell_x \ell_{h_u}^2`. -/
theorem det_stabilityMatrixM1 {c_P c_w η ℓ_x ℓ_hu d₁ : ℝ} (hd₁ : 0 < d₁) :
    (stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁).det =
      c_P * c_w - c_w ^ 2 * η * ℓ_x * ℓ_hu ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [stabilityMatrixM1_zero_zero, stabilityMatrixM1_zero_one,
    stabilityMatrixM1_one_zero, stabilityMatrixM1_one_one]
  have hsqrt : Real.sqrt d₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd₁)
  field_simp [hsqrt]
  ring

/-- Trace of `M_1`: `\mathrm{tr}(M_1) = c_P + c_w (1 + c_w \eta \ell_x \ell_{h_u}^2)`. -/
theorem trace_stabilityMatrixM1 (c_P c_w η ℓ_x ℓ_hu d₁ : ℝ) :
    (stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁).trace =
      c_P + c_w * (1 + c_w * η * ℓ_x * ℓ_hu ^ 2) := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Jury / Perron–Frobenius positive-determinant Schur condition `\mathrm{tr}(M_1) < 1 + \det(M_1)`
(i.e. `\det(I - M_1) > 0`) for the non-negative `2 \times 2` matrix `M_1` (lines 806–810):
for `d_1 > 0`, `\mathrm{tr}(M_1) < 1 + \det(M_1)` holds if and only if
`2 c_w^2 \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)`. -/
theorem trace_lt_one_add_det_stabilityMatrixM1_iff {c_P c_w η ℓ_x ℓ_hu d₁ : ℝ} (hd₁ : 0 < d₁) :
    (stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁).trace <
      1 + (stabilityMatrixM1 c_P c_w η ℓ_x ℓ_hu d₁).det ↔
      2 * c_w ^ 2 * η * ℓ_x * ℓ_hu ^ 2 < (1 - c_P) * (1 - c_w) := by
  rw [trace_stabilityMatrixM1, det_stabilityMatrixM1 hd₁]
  constructor <;> intro h <;> linarith

/-- Repaired post-update transition matrix `\widetilde M_1 \in \mathbb{R}^{2 \times 2}` matching
Assumption 3 for `W_k := \sqrt{V(x_k - h(u_k, w_k), u_k, w_k)}`:
`\widetilde M_1 = \begin{bmatrix} c_P & \eta \ell_x \ell_{h_u} e^{-d_3 \tau / 2} / \sqrt{d_1} \\
\sqrt{d_2} \ell_{h_u} (1 + c_P) & c_w (1 + \eta \ell_x \ell_{h_u}^2) \end{bmatrix}`. -/
noncomputable def repairedStabilityMatrixM1 (c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c_P
    | 0, 1 => η * ℓ_x * ℓ_hu * Real.exp (-d₃ * τ / 2) / Real.sqrt d₁
    | 1, 0 => Real.sqrt d₂ * ℓ_hu * (1 + c_P)
    | 1, 1 => lyapunovDecayFactor d₁ d₂ d₃ τ * (1 + η * ℓ_x * ℓ_hu ^ 2)

theorem repairedStabilityMatrixM1_def (c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => c_P
        | 0, 1 => η * ℓ_x * ℓ_hu * Real.exp (-d₃ * τ / 2) / Real.sqrt d₁
        | 1, 0 => Real.sqrt d₂ * ℓ_hu * (1 + c_P)
        | 1, 1 => lyapunovDecayFactor d₁ d₂ d₃ τ * (1 + η * ℓ_x * ℓ_hu ^ 2) := by
  rfl

@[simp] theorem repairedStabilityMatrixM1_zero_zero (c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu 0 0 = c_P := by
  rfl

@[simp] theorem repairedStabilityMatrixM1_zero_one (c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu 0 1 =
      η * ℓ_x * ℓ_hu * Real.exp (-d₃ * τ / 2) / Real.sqrt d₁ := by
  rfl

@[simp] theorem repairedStabilityMatrixM1_one_zero (c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu 1 0 =
      Real.sqrt d₂ * ℓ_hu * (1 + c_P) := by
  rfl

@[simp] theorem repairedStabilityMatrixM1_one_one (c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu 1 1 =
      lyapunovDecayFactor d₁ d₂ d₃ τ * (1 + η * ℓ_x * ℓ_hu ^ 2) := by
  rfl

/-- All entries of `repairedStabilityMatrixM1` are non-negative for non-negative parameters. -/
theorem repairedStabilityMatrixM1_nonneg {c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ}
    (hc_P : 0 ≤ c_P) (hη : 0 ≤ η) (hℓ_x : 0 ≤ ℓ_x) (hℓ_hu : 0 ≤ ℓ_hu) :
    ∀ i j, 0 ≤ repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    repairedStabilityMatrixM1_zero_zero, repairedStabilityMatrixM1_zero_one,
    repairedStabilityMatrixM1_one_zero, repairedStabilityMatrixM1_one_one]
  · exact hc_P
  · positivity
  · positivity
  · exact mul_nonneg (lyapunovDecayFactor_nonneg d₁ d₂ d₃ τ) (by positivity)

/-- Determinant of `repairedStabilityMatrixM1`: when `d₁ > 0` and `d₂ > 0`,
`\det(\widetilde M_1) = c_P c_w - c_w \eta \ell_x \ell_{h_u}^2`. -/
theorem det_repairedStabilityMatrixM1 {c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu).det =
      lyapunovDecayFactor d₁ d₂ d₃ τ * (c_P - η * ℓ_x * ℓ_hu ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [repairedStabilityMatrixM1_zero_zero, repairedStabilityMatrixM1_zero_one,
    repairedStabilityMatrixM1_one_zero, repairedStabilityMatrixM1_one_one,
    lyapunovDecayFactor_apply, Real.sqrt_div (le_of_lt hd₂)]
  have hsqrt : Real.sqrt d₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd₁)
  field_simp [hsqrt]
  ring

/-- Trace of `repairedStabilityMatrixM1`. -/
theorem trace_repairedStabilityMatrixM1 (c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ) :
    (repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu).trace =
      c_P + lyapunovDecayFactor d₁ d₂ d₃ τ * (1 + η * ℓ_x * ℓ_hu ^ 2) := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Exact Jury small-gain condition `\mathrm{tr}(\widetilde M_1) < 1 + \det(\widetilde M_1)`
for `repairedStabilityMatrixM1`: for `d₁ > 0` and `d₂ > 0`, this holds if and only if
`2 c_w \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)`. -/
theorem trace_lt_one_add_det_repairedStabilityMatrixM1_iff {c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu).trace <
      1 + (repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x ℓ_hu).det ↔
      2 * lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * ℓ_hu ^ 2 <
        (1 - c_P) * (1 - lyapunovDecayFactor d₁ d₂ d₃ τ) := by
  rw [trace_repairedStabilityMatrixM1, det_repairedStabilityMatrixM1 hd₁ hd₂]
  constructor <;> intro h <;> linarith

/-- Repaired post-update input sensitivity matrix `\widetilde M_2 \in \mathbb{R}^{2 \times 2}`
matching Assumption 3 for `W_k := \sqrt{V(x_k - h(u_k, w_k), u_k, w_k)}`. -/
noncomputable def repairedStabilityMatrixM2 (c_P d₂ η ℓ_x ℓ_hu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => η * ℓ_x * ℓ_hu
    | 1, 0 => Real.sqrt d₂ * ℓ_hu * (c_P + 1)
    | 1, 1 => Real.sqrt d₂ * ℓ_hu * η * ℓ_x * ℓ_hu

theorem repairedStabilityMatrixM2_def (c_P d₂ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM2 c_P d₂ η ℓ_x ℓ_hu =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => η * ℓ_x * ℓ_hu
        | 1, 0 => Real.sqrt d₂ * ℓ_hu * (c_P + 1)
        | 1, 1 => Real.sqrt d₂ * ℓ_hu * η * ℓ_x * ℓ_hu := by
  rfl

@[simp] theorem repairedStabilityMatrixM2_zero_zero (c_P d₂ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM2 c_P d₂ η ℓ_x ℓ_hu 0 0 = 1 := by
  rfl

@[simp] theorem repairedStabilityMatrixM2_zero_one (c_P d₂ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM2 c_P d₂ η ℓ_x ℓ_hu 0 1 = η * ℓ_x * ℓ_hu := by
  rfl

@[simp] theorem repairedStabilityMatrixM2_one_zero (c_P d₂ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM2 c_P d₂ η ℓ_x ℓ_hu 1 0 = Real.sqrt d₂ * ℓ_hu * (c_P + 1) := by
  rfl

@[simp] theorem repairedStabilityMatrixM2_one_one (c_P d₂ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityMatrixM2 c_P d₂ η ℓ_x ℓ_hu 1 1 =
      Real.sqrt d₂ * ℓ_hu * η * ℓ_x * ℓ_hu := by
  rfl

/-- Repaired post-update disturbance sensitivity vector `\widetilde M_3 \in \mathbb{R}^2`
matching Assumption 3 for `W_k := \sqrt{V(x_k - h(u_k, w_k), u_k, w_k)}`. -/
noncomputable def repairedStabilityVectorM3 (d₁ d₂ τ η ℓ_x ℓ_hu : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * Real.sqrt τ
    | 1 => Real.sqrt (d₂ / d₁) * Real.sqrt τ * (1 + η * ℓ_x * ℓ_hu ^ 2)

theorem repairedStabilityVectorM3_def (d₁ d₂ τ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x ℓ_hu =
      WithLp.toLp 2 fun i ↦
        match i with
        | 0 => (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * Real.sqrt τ
        | 1 => Real.sqrt (d₂ / d₁) * Real.sqrt τ * (1 + η * ℓ_x * ℓ_hu ^ 2) := by
  rfl

@[simp] theorem repairedStabilityVectorM3_zero (d₁ d₂ τ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x ℓ_hu 0 =
      (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * Real.sqrt τ := by
  rfl

@[simp] theorem repairedStabilityVectorM3_one (d₁ d₂ τ η ℓ_x ℓ_hu : ℝ) :
    repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x ℓ_hu 1 =
      Real.sqrt (d₂ / d₁) * Real.sqrt τ * (1 + η * ℓ_x * ℓ_hu ^ 2) := by
  rfl

end StabilityMatrices

/-! ### Appendix Parts 1.a–1.d: Intermediate Lyapunov and Projected-Gradient Bounds -/

section AppendixPart1

variable {E_x E_u E_w : Type*}
  [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w]

private lemma sqrt_add_le_sqrt_add_sqrt' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  apply Real.sqrt_le_sqrt
  have h_cross : 0 ≤ 2 * Real.sqrt a * Real.sqrt b :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ Real.sqrt a ^ 2 + 2 * Real.sqrt a * Real.sqrt b + Real.sqrt b ^ 2 := by linarith
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

omit [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]
  [NormedSpace ℝ E_w] in
/-- **Appendix Part 1.a** (`\eqref{eq:lyap-Florian-As2-bound}`, lines 684–700): if `v : ℝ → ℝ`
is non-negative and satisfies the Lyapunov differential inequality
`\dot v(s) \le -d_3 v(s) + \sigma_w(\|\dot w(s)\|)` on `[t_0, t_0 + \tau]` with `0 < d_1 \le d_2`
and `\|\dot w(s)\| \le \bar w`, then `W(t) := \sqrt{v(t)}` satisfies
`W(t_0 + \tau) \le c_w W(t_0) + \sqrt{\tau} \sqrt{\sigma_w(\bar w)}`. -/
theorem part1a_lyapunov_decay_le {v v' : ℝ → ℝ} {w' : ℝ → E_w} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ}
    {t₀ τ w_bar : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hd₃ : 0 < d₃)
    (hσ : ODE.IsClassK σ_w) (hτ : 0 ≤ τ) (hw_bar : 0 ≤ w_bar) (hv0 : 0 ≤ v t₀)
    (hv_cont : ContinuousOn v (Icc t₀ (t₀ + τ)))
    (hv_deriv : ∀ s ∈ Ioo t₀ (t₀ + τ), HasDerivAt v (v' s) s)
    (hv_ineq : ∀ s ∈ Ioo t₀ (t₀ + τ), v' s ≤ -d₃ * v s + σ_w ‖w' s‖)
    (hw_bound : ∀ s ∈ Ioo t₀ (t₀ + τ), ‖w' s‖ ≤ w_bar) :
    Real.sqrt (v (t₀ + τ)) ≤
      lyapunovDecayFactor d₁ d₂ d₃ τ * Real.sqrt (v t₀) +
        Real.sqrt τ * Real.sqrt (σ_w w_bar) := by
  have ht : t₀ ≤ t₀ + τ := le_add_of_nonneg_right hτ
  have hbound := lyapunov_diff_ineq_interval_bound hd₃ hσ ht hw_bar hv_cont hv_deriv
    hv_ineq hw_bound
  rw [add_sub_cancel_left] at hbound
  have hA : 0 ≤ v t₀ * Real.exp (-d₃ * τ) := mul_nonneg hv0 (Real.exp_nonneg _)
  have hB : 0 ≤ τ * σ_w w_bar := mul_nonneg hτ (hσ.nonneg hw_bar)
  have h_sqrt_le : Real.sqrt (v (t₀ + τ)) ≤
      Real.sqrt (v t₀) * Real.exp (-d₃ * τ / 2) + Real.sqrt τ * Real.sqrt (σ_w w_bar) := by
    calc Real.sqrt (v (t₀ + τ))
        ≤ Real.sqrt (v t₀ * Real.exp (-d₃ * τ) + τ * σ_w w_bar) := Real.sqrt_le_sqrt hbound
      _ ≤ Real.sqrt (v t₀ * Real.exp (-d₃ * τ)) + Real.sqrt (τ * σ_w w_bar) :=
          sqrt_add_le_sqrt_add_sqrt' hA hB
      _ = Real.sqrt (v t₀) * Real.exp (-d₃ * τ / 2) + Real.sqrt τ * Real.sqrt (σ_w w_bar) := by
          congr 1
          · rw [Real.sqrt_mul hv0]
            congr 1
            have hexp : Real.exp (-d₃ * τ) = Real.exp (-d₃ * τ / 2) ^ 2 := by
              rw [sq, ← Real.exp_add]
              ring_nf
            rw [hexp, Real.sqrt_sq (Real.exp_nonneg _)]
          · exact Real.sqrt_mul hτ _
  have h_ratio : 1 ≤ Real.sqrt (d₂ / d₁) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hd₁).mpr hd₁₂)
  have h_cw_ge : Real.exp (-d₃ * τ / 2) ≤ lyapunovDecayFactor d₁ d₂ d₃ τ := by
    rw [lyapunovDecayFactor_apply]
    exact le_mul_of_one_le_right (Real.exp_nonneg _) h_ratio
  have h_term1 : Real.sqrt (v t₀) * Real.exp (-d₃ * τ / 2) ≤
      lyapunovDecayFactor d₁ d₂ d₃ τ * Real.sqrt (v t₀) := by
    rw [mul_comm (lyapunovDecayFactor d₁ d₂ d₃ τ)]
    exact mul_le_mul_of_nonneg_left h_cw_ge (Real.sqrt_nonneg _)
  linarith

omit [CompleteSpace E_x] [CompleteSpace E_u] in
/-- **Appendix Part 1.a pre-update Lyapunov decay** (lines 684–696): along a constant-input plant
interval flow `IsIntervalPlantFlow f X W τ t₀ x_k u_k w x_next` satisfying Assumption 3 with
`\|\dot w(s)\| \le \bar w` on `(t₀, t₀ + \tau)`, the pre-update Lyapunov value satisfies
`\sqrt{V(x_{k+1} - h(u_k, w_{k+1}), u_k, w_{k+1})} \le e^{-d_3 \tau / 2} W_k`
`+ \sqrt{\tau} \sqrt{\sigma_w(\bar w)}`. -/
theorem part1a_preUpdate_lyapunov_decay_le
    {f : E_x → E_u → E_w → E_x} {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {V : E_x → E_u → E_w → ℝ} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ}
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    {t₀ τ w_bar : ℝ} (hτ : 0 ≤ τ) (hw_bar : 0 ≤ w_bar)
    {x_k x_next : E_x} {u_k : E_u} (hu_k : u_k ∈ U) {w w' : ℝ → E_w}
    (hflow : IsIntervalPlantFlow f X W τ t₀ x_k u_k w x_next)
    (hw_cont : ContinuousOn w (Icc t₀ (t₀ + τ)))
    (hw_deriv : ∀ s ∈ Ioo t₀ (t₀ + τ), HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo t₀ (t₀ + τ), ‖w' s‖ ≤ w_bar) :
    Real.sqrt (V (x_next - h u_k (w (t₀ + τ))) u_k (w (t₀ + τ))) ≤
      Real.exp (-d₃ * τ / 2) * Real.sqrt (V (x_k - h u_k (w t₀)) u_k (w t₀)) +
        Real.sqrt τ * Real.sqrt (σ_w w_bar) := by
  rw [isPlantLyapunovFunction_iff] at hV
  rcases hV with ⟨hd₁, _, hd₃, hσ, _, hquad, hlyap⟩
  rw [isIntervalPlantFlow_iff] at hflow
  rcases hflow with ⟨sol, hsol0, hsol1, hsol_cont, hsol_mem, hsol_deriv⟩
  have ht : t₀ ≤ t₀ + τ := le_add_of_nonneg_right hτ
  rcases hlyap ht hu_k hsol_cont hw_cont hsol_mem
      (fun s hs ↦ ⟨hsol_deriv s hs, hw_deriv s hs⟩) with ⟨hv_cont, v', hv_all⟩
  have hbound := lyapunov_diff_ineq_interval_bound hd₃ hσ ht hw_bar hv_cont
    (fun s hs ↦ (hv_all s hs).1) (fun s hs ↦ (hv_all s hs).2) hw_bound
  rw [add_sub_cancel_left, hsol0, hsol1] at hbound
  have hmem0 := hsol_mem t₀ (left_mem_Icc.mpr ht)
  rw [hsol0] at hmem0
  have hv0 : 0 ≤ V (x_k - h u_k (w t₀)) u_k (w t₀) :=
    le_trans (mul_nonneg (le_of_lt hd₁) (sq_nonneg _))
      (hquad x_k hmem0.1 u_k hu_k (w t₀) hmem0.2).1
  have hA : 0 ≤ V (x_k - h u_k (w t₀)) u_k (w t₀) * Real.exp (-d₃ * τ) :=
    mul_nonneg hv0 (Real.exp_nonneg _)
  have hB : 0 ≤ τ * σ_w w_bar := mul_nonneg hτ (hσ.nonneg hw_bar)
  calc Real.sqrt (V (x_next - h u_k (w (t₀ + τ))) u_k (w (t₀ + τ)))
      ≤ Real.sqrt (V (x_k - h u_k (w t₀)) u_k (w t₀) * Real.exp (-d₃ * τ) +
          τ * σ_w w_bar) := Real.sqrt_le_sqrt hbound
    _ ≤ Real.sqrt (V (x_k - h u_k (w t₀)) u_k (w t₀) * Real.exp (-d₃ * τ)) +
          Real.sqrt (τ * σ_w w_bar) := sqrt_add_le_sqrt_add_sqrt' hA hB
    _ = Real.exp (-d₃ * τ / 2) * Real.sqrt (V (x_k - h u_k (w t₀)) u_k (w t₀)) +
          Real.sqrt τ * Real.sqrt (σ_w w_bar) := by
        congr 1
        · rw [Real.sqrt_mul hv0, mul_comm]
          congr 1
          have hexp : Real.exp (-d₃ * τ) = Real.exp (-d₃ * τ / 2) ^ 2 := by
            rw [sq, ← Real.exp_add]
            ring_nf
          rw [hexp, Real.sqrt_sq (Real.exp_nonneg _)]
        · exact Real.sqrt_mul hτ _

omit [CompleteSpace E_x] [CompleteSpace E_u] in
/-- **Appendix Part 1.a post-update Lyapunov bound** (repaired from line 698; see
`README.md#formalization-notes`):
under Assumptions 1 and 3, switching the control input from `u_k` to `u_{k+1}` at `t₀ + \tau`
yields
`W_{k+1} \le c_w W_k + \sqrt{d_2} \ell_{h_u} \|u_{k+1} - u_k\|`
`+ \sqrt{d_2 / d_1} \sqrt{\tau} \sqrt{\sigma_w(\bar w)}`. -/
theorem part1a_postUpdate_lyapunov_decay_le
    {f : E_x → E_u → E_w → E_x} {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ}
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    {t₀ τ w_bar : ℝ} (hτ : 0 ≤ τ) (hw_bar : 0 ≤ w_bar)
    {x_k x_next : E_x} {u_k u_next : E_u} (hu_k : u_k ∈ U) (hu_next : u_next ∈ U)
    {w w' : ℝ → E_w}
    (hflow : IsIntervalPlantFlow f X W τ t₀ x_k u_k w x_next)
    (hw_cont : ContinuousOn w (Icc t₀ (t₀ + τ)))
    (hw_deriv : ∀ s ∈ Ioo t₀ (t₀ + τ), HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo t₀ (t₀ + τ), ‖w' s‖ ≤ w_bar) :
    Real.sqrt (V (x_next - h u_next (w (t₀ + τ))) u_next (w (t₀ + τ))) ≤
      lyapunovDecayFactor d₁ d₂ d₃ τ * Real.sqrt (V (x_k - h u_k (w t₀)) u_k (w t₀)) +
        Real.sqrt d₂ * (ℓ_hu : ℝ) * ‖u_next - u_k‖ +
        Real.sqrt (d₂ / d₁) * Real.sqrt τ * Real.sqrt (σ_w w_bar) := by
  have hpre := part1a_preUpdate_lyapunov_decay_le hV hτ hw_bar hu_k hflow hw_cont hw_deriv hw_bound
  rw [isIntervalPlantFlow_iff] at hflow
  rcases hflow with ⟨sol, _, hsol1, _, hsol_mem, _⟩
  have hmem1 := hsol_mem (t₀ + τ) (right_mem_Icc.mpr (le_add_of_nonneg_right hτ))
  rw [hsol1] at hmem1
  rw [isPlantLyapunovFunction_iff] at hV
  rcases hV with ⟨hd₁, hd₂, _, _, _, hquad, _⟩
  have hhigh := (hquad x_next hmem1.1 u_next hu_next (w (t₀ + τ)) hmem1.2).2
  have hlow := (hquad x_next hmem1.1 u_k hu_k (w (t₀ + τ)) hmem1.2).1
  have hW_next_le : Real.sqrt (V (x_next - h u_next (w (t₀ + τ))) u_next (w (t₀ + τ))) ≤
      Real.sqrt d₂ * ‖x_next - h u_next (w (t₀ + τ))‖ := by
    calc Real.sqrt (V (x_next - h u_next (w (t₀ + τ))) u_next (w (t₀ + τ)))
        ≤ Real.sqrt (d₂ * ‖x_next - h u_next (w (t₀ + τ))‖ ^ 2) := Real.sqrt_le_sqrt hhigh
      _ = Real.sqrt d₂ * ‖x_next - h u_next (w (t₀ + τ))‖ := by
          rw [Real.sqrt_mul (le_of_lt hd₂), Real.sqrt_sq (norm_nonneg _)]
  have h_dev_le : ‖x_next - h u_k (w (t₀ + τ))‖ ≤
      (1 / Real.sqrt d₁) * Real.sqrt (V (x_next - h u_k (w (t₀ + τ))) u_k (w (t₀ + τ))) := by
    have h1 : Real.sqrt (d₁ * ‖x_next - h u_k (w (t₀ + τ))‖ ^ 2) ≤
        Real.sqrt (V (x_next - h u_k (w (t₀ + τ))) u_k (w (t₀ + τ))) := Real.sqrt_le_sqrt hlow
    rw [Real.sqrt_mul (le_of_lt hd₁), Real.sqrt_sq (norm_nonneg _)] at h1
    exact (le_div_iff₀' (Real.sqrt_pos.mpr hd₁)).mpr h1 |>.trans_eq (by ring)
  have h_tri : ‖x_next - h u_next (w (t₀ + τ))‖ ≤
      ‖x_next - h u_k (w (t₀ + τ))‖ + (ℓ_hu : ℝ) * ‖u_next - u_k‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub x_next (h u_k (w (t₀ + τ)))
      (h u_next (w (t₀ + τ)))
    have h2 : ‖h u_k (w (t₀ + τ)) - h u_next (w (t₀ + τ))‖ ≤ (ℓ_hu : ℝ) * ‖u_next - u_k‖ := by
      rw [norm_sub_rev (h u_k (w (t₀ + τ))) (h u_next (w (t₀ + τ)))]
      exact hh.norm_sub_left_le hu_next hu_k hmem1.2
    linarith
  have h_ratio_eq : Real.sqrt d₂ * (1 / Real.sqrt d₁) = Real.sqrt (d₂ / d₁) := by
    rw [Real.sqrt_div (le_of_lt hd₂)]
    ring
  calc Real.sqrt (V (x_next - h u_next (w (t₀ + τ))) u_next (w (t₀ + τ)))
      ≤ Real.sqrt d₂ * ‖x_next - h u_next (w (t₀ + τ))‖ := hW_next_le
    _ ≤ Real.sqrt d₂ * (‖x_next - h u_k (w (t₀ + τ))‖ + (ℓ_hu : ℝ) * ‖u_next - u_k‖) :=
        mul_le_mul_of_nonneg_left h_tri (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt d₂ *
          ((1 / Real.sqrt d₁) *
              (Real.exp (-d₃ * τ / 2) * Real.sqrt (V (x_k - h u_k (w t₀)) u_k (w t₀)) +
                Real.sqrt τ * Real.sqrt (σ_w w_bar)) +
            (ℓ_hu : ℝ) * ‖u_next - u_k‖) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        have hstep := h_dev_le.trans (mul_le_mul_of_nonneg_left hpre (by positivity))
        linarith
    _ = lyapunovDecayFactor d₁ d₂ d₃ τ * Real.sqrt (V (x_k - h u_k (w t₀)) u_k (w t₀)) +
          Real.sqrt d₂ * (ℓ_hu : ℝ) * ‖u_next - u_k‖ +
          Real.sqrt (d₂ / d₁) * Real.sqrt τ * Real.sqrt (σ_w w_bar) := by
        rw [lyapunovDecayFactor_apply, ← h_ratio_eq]
        ring

omit [CompleteSpace E_x] [CompleteSpace E_u] in
/-- **Appendix Part 1.b state deviation bound** (`main-corrected-2.tex`, Appendix A):
under Assumption 3,
`\|x_{k+1} - h(u_k, w_{k+1})\| \le \frac{1}{\sqrt{d_1}} W(x_{k+1}, u_k, w_{k+1})`,
so if `W(x_{k+1}, u_k, w_{k+1}) \le c_{\mathrm{dec}} W_k + \sqrt{\tau} \sigma_w'(\bar w)`, then
`\|x_{k+1} - h(u_k, w_{k+1})\| \le \frac{1}{\sqrt{d_1}}`
`\cdot (c_{\mathrm{dec}} W_k + \sqrt{\tau} \sigma_w'(\bar w))`. -/
theorem part1b_state_deviation_le {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {V : E_x → E_u → E_w → ℝ} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ}
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    {x_next : E_x} (hx : x_next ∈ X) {u : E_u} (hu : u ∈ U) {w_next : E_w} (hw : w_next ∈ W)
    {c_dec W_k τ σ_prime : ℝ}
    (hW_step : Real.sqrt (V (x_next - h u w_next) u w_next) ≤
      c_dec * W_k + Real.sqrt τ * σ_prime) :
    ‖x_next - h u w_next‖ ≤
      (1 / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime) := by
  rw [isPlantLyapunovFunction_iff] at hV
  rcases hV with ⟨hd₁, _, _, _, _, hquad, _⟩
  have hlow := (hquad x_next hx u hu w_next hw).1
  have hsqrt_d1_pos : 0 < Real.sqrt d₁ := Real.sqrt_pos.mpr hd₁
  have h_norm_le : ‖x_next - h u w_next‖ ≤
      (1 / Real.sqrt d₁) * Real.sqrt (V (x_next - h u w_next) u w_next) := by
    have h1 : Real.sqrt (d₁ * ‖x_next - h u w_next‖ ^ 2) ≤
        Real.sqrt (V (x_next - h u w_next) u w_next) := Real.sqrt_le_sqrt hlow
    rw [Real.sqrt_mul (le_of_lt hd₁), Real.sqrt_sq (norm_nonneg _)] at h1
    exact (le_div_iff₀' hsqrt_d1_pos).mpr h1 |>.trans_eq (by ring)
  exact h_norm_le.trans (mul_le_mul_of_nonneg_left hW_step (by positivity))

omit [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
/-- **Appendix Part 1.b projected-gradient sensitivity to state estimate** (lines 715–718):
`\|T_{k+1}(u, x_1) - T_{k+1}(u, x_2)\| \le \eta \ell_x \ell_{h_u} \|x_1 - x_2\|`. -/
theorem projectedGradStep_state_sensitivity
    {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ τ η : ℝ} (hη : 0 ≤ η)
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ)
    (k : ℕ) {u : E_u} (hu : u ∈ U) {x₁ x₂ : E_x} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    ‖projectedGradStep U_c grad_ϕ grad_ψ H τ η k u x₁ -
        projectedGradStep U_c grad_ϕ grad_ψ H τ η k u x₂‖ ≤
      η * ℓ_x * ℓ_hu * ‖x₁ - x₂‖ := by
  have h1 := (Optimization.lipschitzWith_one_metricProj U_c).dist_le_mul
    (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x₁)
    (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x₂)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
  have hsub : (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x₁) -
      (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x₂) =
        -(η • (approxCompositeGrad grad_ϕ grad_ψ H (samplingTime τ k) u x₁ -
          approxCompositeGrad grad_ϕ grad_ψ H (samplingTime τ k) u x₂)) := by
    rw [sampledGradMap_def, sampledGradMap_def, smul_sub]
    abel
  have h2 := norm_approxCompositeGrad_sub_right_le hcost (samplingTime τ k) hu hx₁ hx₂
  rw [projectedGradStep_def, projectedGradStep_def]
  calc ‖Optimization.metricProj U_c (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x₁) -
          Optimization.metricProj U_c (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x₂)‖
      ≤ ‖(u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x₁) -
          (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x₂)‖ := h1
    _ = η * ‖approxCompositeGrad grad_ϕ grad_ψ H (samplingTime τ k) u x₁ -
          approxCompositeGrad grad_ϕ grad_ψ H (samplingTime τ k) u x₂‖ := by
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη]
    _ ≤ η * (ℓ_x * ℓ_hu * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left h2 hη
    _ = η * ℓ_x * ℓ_hu * ‖x₁ - x₂‖ := by ring

omit [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
/-- **Appendix Part 1.b projected-gradient contraction at steady state** (lines 732–735):
when the exact steady-state composite gradient is `\mu`-strongly monotone and `\ell`-Lipschitz on
`U` and `\eta \ge 0` satisfies `0 \le 1 - \eta (2 \mu - \eta \ell^2)`,
`\|T_k(u, h(u, w)) - T_k(y, h(y, w))\| \le c_P \|u - y\|`. -/
theorem projectedGradStep_contraction
    {U U_c : Set E_u} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {μ ℓ τ η : ℝ} (hη : 0 ≤ η) (h_rad : 0 ≤ 1 - η * (2 * μ - η * ℓ ^ 2))
    (hstrong : ∀ t, ∀ w ∈ W,
      GameTheory.IsStronglyMonotoneOperatorOn U μ (trueCompositeGrad grad_ϕ grad_ψ H h t w))
    (hlip : ∀ t, ∀ w ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (k : ℕ) {w : E_w} (hw : w ∈ W) {u y : E_u} (hu : u ∈ U) (hy : y ∈ U) :
    ‖projectedGradStep U_c grad_ϕ grad_ψ H τ η k u (h u w) -
        projectedGradStep U_c grad_ϕ grad_ψ H τ η k y (h y w)‖ ≤
      projGradContractionFactor η μ ℓ * ‖u - y‖ := by
  set G := trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ k) w
  set d := ‖projectedGradStep U_c grad_ϕ grad_ψ H τ η k u (h u w) -
      projectedGradStep U_c grad_ϕ grad_ψ H τ η k y (h y w)‖
  have hd_le : d ≤ ‖(u - y) - η • (G u - G y)‖ := by
    have h1 := (Optimization.lipschitzWith_one_metricProj U_c).dist_le_mul
      (u - η • G u) (y - η • G y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
    have hrew : (u - η • G u) - (y - η • G y) = (u - y) - η • (G u - G y) := by
      rw [smul_sub]
      abel
    rw [hrew] at h1
    dsimp only [d, G]
    rw [projectedGradStep_def, projectedGradStep_def, sampledGradMap_def, sampledGradMap_def,
      ← trueCompositeGrad_def, ← trueCompositeGrad_def]
    exact h1
  have hG_lip := hlip (samplingTime τ k) w hw u hu y hy
  have hG_sq : ‖G u - G y‖ ^ 2 ≤ ℓ ^ 2 * ‖u - y‖ ^ 2 := by
    have h0 := norm_nonneg (G u - G y)
    nlinarith
  have hG_str := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp
    (hstrong (samplingTime τ k) w hw)) u hu y hy
  have hd_sq : d ^ 2 ≤ (1 - η * (2 * μ - η * ℓ ^ 2)) * ‖u - y‖ ^ 2 := by
    have h1 : d ^ 2 ≤ ‖(u - y) - η • (G u - G y)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    have hexp : ‖(u - y) - η • (G u - G y)‖ ^ 2 =
        ‖u - y‖ ^ 2 - 2 * (η * ⟪G u - G y, u - y⟫_ℝ) + η ^ 2 * ‖G u - G y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u - y), norm_smul,
        Real.norm_of_nonneg hη, mul_pow]
    nlinarith [sq_nonneg η]
  have hrhs_nonneg : 0 ≤ projGradContractionFactor η μ ℓ * ‖u - y‖ :=
    mul_nonneg (projGradContractionFactor_nonneg η μ ℓ) (norm_nonneg _)
  have hrhs_sq : (projGradContractionFactor η μ ℓ * ‖u - y‖) ^ 2 =
      (1 - η * (2 * μ - η * ℓ ^ 2)) * ‖u - y‖ ^ 2 := by
    rw [projGradContractionFactor_apply, mul_pow, Real.sq_sqrt h_rad]
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  nlinarith

omit [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
/-- **Appendix Part 1.c** (lines 751–760): bound on the control tracking error
`\|u_{k+1} - u_{k+1}^*\|` at step `k + 1`:
`\|u_{k+1} - u_{k+1}^*\| \le \frac{\eta \ell_x \ell_{h_u}}{\sqrt{d_1}}`
`\cdot (c_{\mathrm{dec}} W_k + \sqrt{\tau} \sigma_w'(\bar w))`
`+ \eta \ell_x \ell_{h_u} \|e_{x, k+1}\|`
`+ c_P (\|u_{k+1}^* - u_k^*\| + \|u_k - u_k^*\|)`. -/
theorem part1c_control_tracking_bound
    {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ ℓ τ η d₁ c_dec W_k σ_prime : ℝ}
    (hη : 0 ≤ η) (h_rad : 0 ≤ 1 - η * (2 * μ - η * ℓ ^ 2))
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ)
    (hlip : ∀ t, ∀ w ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    {k : ℕ} {w_next : E_w} (hw_next : w_next ∈ W)
    {u_k u_next u_star_k u_star_next : E_u}
    (hu_k : u_k ∈ U) (hu_star_next : u_star_next ∈ U)
    {x_next x_hat_next : E_x} (hx_hat_next : x_hat_next ∈ X)
    (hh_uk : h u_k w_next ∈ X)
    (hu_next : u_next = projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) u_k x_hat_next)
    (hu_star_fp : projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1)
      u_star_next (h u_star_next w_next) = u_star_next)
    (hx_dev : ‖x_next - h u_k w_next‖ ≤
      (1 / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime)) :
    ‖u_next - u_star_next‖ ≤
      (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime) +
        η * ℓ_x * ℓ_hu * ‖x_hat_next - x_next‖ +
        projGradContractionFactor η μ ℓ *
          (‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖) := by
  have hcost' := hcost
  rcases (isStronglyMonotoneCostPair_iff.mp hcost) with
    ⟨_, hℓ_x, hℓ_hu, _, _, _, hstrong, _, _, _⟩
  set T_hat := projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) u_k x_hat_next
  set T_uk := projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) u_k (h u_k w_next)
  set T_ustar := projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1)
    u_star_next (h u_star_next w_next)
  have h_split : u_next - u_star_next = (T_hat - T_uk) + (T_uk - T_ustar) := by
    rw [hu_next, ← hu_star_fp]
    abel
  have h_sens := projectedGradStep_state_sensitivity (τ := τ) hη hcost' (k + 1)
    hu_k hx_hat_next hh_uk
  have h_xhat_split : ‖x_hat_next - h u_k w_next‖ ≤
      ‖x_next - h u_k w_next‖ + ‖x_hat_next - x_next‖ := by
    calc ‖x_hat_next - h u_k w_next‖
        = ‖(x_next - h u_k w_next) + (x_hat_next - x_next)‖ := by congr 1; abel
      _ ≤ ‖x_next - h u_k w_next‖ + ‖x_hat_next - x_next‖ := norm_add_le _ _
  have h_coeff_nonneg : 0 ≤ η * ℓ_x * ℓ_hu := mul_nonneg (mul_nonneg hη hℓ_x) hℓ_hu
  have h_term1 : ‖T_hat - T_uk‖ ≤
      (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime) +
        η * ℓ_x * ℓ_hu * ‖x_hat_next - x_next‖ := by
    calc ‖T_hat - T_uk‖
        ≤ η * ℓ_x * ℓ_hu * ‖x_hat_next - h u_k w_next‖ := h_sens
      _ ≤ η * ℓ_x * ℓ_hu * (‖x_next - h u_k w_next‖ + ‖x_hat_next - x_next‖) :=
          mul_le_mul_of_nonneg_left h_xhat_split h_coeff_nonneg
      _ ≤ η * ℓ_x * ℓ_hu *
            ((1 / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime) +
              ‖x_hat_next - x_next‖) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hx_dev _) h_coeff_nonneg
      _ = (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime) +
            η * ℓ_x * ℓ_hu * ‖x_hat_next - x_next‖ := by ring
  have h_contr := projectedGradStep_contraction (U_c := U_c) (τ := τ) hη h_rad hstrong hlip
    (k + 1) hw_next hu_k hu_star_next
  have h_u_split : ‖u_k - u_star_next‖ ≤ ‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖ := by
    calc ‖u_k - u_star_next‖
        = ‖(u_k - u_star_k) - (u_star_next - u_star_k)‖ := by congr 1; abel
      _ ≤ ‖u_k - u_star_k‖ + ‖u_star_next - u_star_k‖ := norm_sub_le _ _
      _ = ‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖ := add_comm _ _
  have h_term2 : ‖T_uk - T_ustar‖ ≤
      projGradContractionFactor η μ ℓ * (‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖) :=
    h_contr.trans (mul_le_mul_of_nonneg_left h_u_split (projGradContractionFactor_nonneg η μ ℓ))
  calc ‖u_next - u_star_next‖
      = ‖(T_hat - T_uk) + (T_uk - T_ustar)‖ := by rw [h_split]
    _ ≤ ‖T_hat - T_uk‖ + ‖T_uk - T_ustar‖ := norm_add_le _ _
    _ ≤ (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime) +
          η * ℓ_x * ℓ_hu * ‖x_hat_next - x_next‖ +
          projGradContractionFactor η μ ℓ *
            (‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖) := by linarith

omit [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] in
/-- **Appendix Part 1.b** (`\eqref{eq:u_diff_bound}`, lines 743–749): bound on the control
increment `\|u_{k+1} - u_k\|`:
`\|u_{k+1} - u_k\| \le \frac{\eta \ell_x \ell_{h_u}}{\sqrt{d_1}}`
`\cdot (c_{\mathrm{dec}} W_k + \sqrt{\tau} \sigma_w'(\bar w))`
`+ \eta \ell_x \ell_{h_u} \|e_{x, k+1}\|`
`+ (c_P + 1)(\|u_{k+1}^* - u_k^*\| + \|u_k - u_k^*\|)`. -/
theorem part1b_control_increment_bound
    {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ ℓ τ η d₁ c_dec W_k σ_prime : ℝ}
    (hη : 0 ≤ η) (h_rad : 0 ≤ 1 - η * (2 * μ - η * ℓ ^ 2))
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ)
    (hlip : ∀ t, ∀ w ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    {k : ℕ} {w_next : E_w} (hw_next : w_next ∈ W)
    {u_k u_next u_star_k u_star_next : E_u}
    (hu_k : u_k ∈ U) (hu_star_next : u_star_next ∈ U)
    {x_next x_hat_next : E_x} (hx_hat_next : x_hat_next ∈ X)
    (hh_uk : h u_k w_next ∈ X)
    (hu_next : u_next = projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) u_k x_hat_next)
    (hu_star_fp : projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1)
      u_star_next (h u_star_next w_next) = u_star_next)
    (hx_dev : ‖x_next - h u_k w_next‖ ≤
      (1 / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime)) :
    ‖u_next - u_k‖ ≤
      (η * ℓ_x * ℓ_hu / Real.sqrt d₁) * (c_dec * W_k + Real.sqrt τ * σ_prime) +
        η * ℓ_x * ℓ_hu * ‖x_hat_next - x_next‖ +
        (projGradContractionFactor η μ ℓ + 1) *
          (‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖) := by
  have h1c := part1c_control_tracking_bound (u_star_k := u_star_k) hη h_rad hcost hlip hw_next
    hu_k hu_star_next hx_hat_next hh_uk hu_next hu_star_fp hx_dev
  have h_tri : ‖u_next - u_k‖ ≤
      ‖u_next - u_star_next‖ + ‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖ := by
    calc ‖u_next - u_k‖
        = ‖(u_next - u_star_next) + (u_star_next - u_star_k) - (u_k - u_star_k)‖ := by
          congr 1; abel
      _ ≤ ‖(u_next - u_star_next) + (u_star_next - u_star_k)‖ + ‖u_k - u_star_k‖ :=
          norm_sub_le _ _
      _ ≤ ‖u_next - u_star_next‖ + ‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖ :=
          add_le_add_left (norm_add_le _ _) _
  linarith

/-- **Appendix Part 1.d** (`\eqref{eq:summary}`, lines 762–777, repaired for post-update `W_{k+1}`):
combining Parts 1.a, 1.b, and 1.c along a single sampling interval `[k \tau, (k + 1) \tau]` yields
the coupled one-step inequalities for `\|u_{k+1} - u_{k+1}^*\|` and `W_{k+1}`. -/
theorem part1d_postUpdate_summary_bounds
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {d₁ d₂ d₃ : ℝ} {σ_w : ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {ℓ_u ℓ_x μ ℓ τ η w_bar : ℝ}
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x (ℓ_hu : ℝ) μ)
    (hlip : ∀ t, ∀ w ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hτ : 0 ≤ τ) (hη : 0 ≤ η) (h_rad : 0 ≤ 1 - η * (2 * μ - η * ℓ ^ 2)) (hw_bar : 0 ≤ w_bar)
    {k : ℕ} {x_k x_next x_hat_next : E_x} {u_k u_next u_star_k u_star_next : E_u}
    {w w' : ℝ → E_w}
    (hu_k : u_k ∈ U) (hu_next : u_next ∈ U) (hu_star_next : u_star_next ∈ U)
    (hx_hat_next : x_hat_next ∈ X)
    (hflow : IsIntervalPlantFlow f X W τ (samplingTime τ k) x_k u_k w x_next)
    (hw_cont : ContinuousOn w (Icc (samplingTime τ k) (samplingTime τ k + τ)))
    (hw_deriv : ∀ s ∈ Ioo (samplingTime τ k) (samplingTime τ k + τ), HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo (samplingTime τ k) (samplingTime τ k + τ), ‖w' s‖ ≤ w_bar)
    (hu_next_eq : u_next = projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) u_k x_hat_next)
    (hu_star_fp : projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1)
      u_star_next (h u_star_next (w (samplingTime τ (k + 1)))) = u_star_next) :
    let W_k := Real.sqrt (V (x_k - h u_k (w (samplingTime τ k))) u_k (w (samplingTime τ k)))
    let W_next := Real.sqrt (V (x_next - h u_next (w (samplingTime τ (k + 1))))
      u_next (w (samplingTime τ (k + 1))))
    let c_P := projGradContractionFactor η μ ℓ
    let c_w := lyapunovDecayFactor d₁ d₂ d₃ τ
    let σ_prime := Real.sqrt (σ_w w_bar)
    ‖u_next - u_star_next‖ ≤
        (η * ℓ_x * (ℓ_hu : ℝ) / Real.sqrt d₁) *
            (Real.exp (-d₃ * τ / 2) * W_k + Real.sqrt τ * σ_prime) +
          η * ℓ_x * (ℓ_hu : ℝ) * ‖x_hat_next - x_next‖ +
          c_P * (‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖) ∧
      W_next ≤
        c_w * (1 + η * ℓ_x * (ℓ_hu : ℝ) ^ 2) * W_k +
          Real.sqrt (d₂ / d₁) * Real.sqrt τ * (1 + η * ℓ_x * (ℓ_hu : ℝ) ^ 2) * σ_prime +
          Real.sqrt d₂ * (ℓ_hu : ℝ) * (c_P + 1) * ‖u_k - u_star_k‖ +
          Real.sqrt d₂ * (ℓ_hu : ℝ) * η * ℓ_x * (ℓ_hu : ℝ) * ‖x_hat_next - x_next‖ +
          Real.sqrt d₂ * (ℓ_hu : ℝ) * (c_P + 1) * ‖u_star_next - u_star_k‖ := by
  intro W_k W_next c_P c_w σ_prime
  have hpre := part1a_preUpdate_lyapunov_decay_le hV hτ hw_bar hu_k hflow hw_cont hw_deriv hw_bound
  have hpost := part1a_postUpdate_lyapunov_decay_le hh hV hτ hw_bar hu_k hu_next hflow
    hw_cont hw_deriv hw_bound
  have hmem1 : x_next ∈ X ∧ w (samplingTime τ (k + 1)) ∈ W := by
    rw [isIntervalPlantFlow_iff] at hflow
    rcases hflow with ⟨sol, _, hsol1, _, hsol_mem, _⟩
    have hm := hsol_mem (samplingTime τ k + τ) (right_mem_Icc.mpr (le_add_of_nonneg_right hτ))
    rw [hsol1, ← samplingTime_succ] at hm
    exact hm
  rw [← samplingTime_succ] at hpre hpost
  have hh_uk : h u_k (w (samplingTime τ (k + 1))) ∈ X :=
    (isSteadyStateEquilibriumMap_iff.mp hh).2.1 u_k hu_k _ hmem1.2 |>.1
  have hx_dev := part1b_state_deviation_le hV hmem1.1 hu_k hmem1.2 hpre
  have h1c := part1c_control_tracking_bound (u_star_k := u_star_k) hη h_rad hcost hlip hmem1.2
    hu_k hu_star_next hx_hat_next hh_uk hu_next_eq hu_star_fp hx_dev
  have h1b := part1b_control_increment_bound (u_star_k := u_star_k) hη h_rad hcost hlip hmem1.2
    hu_k hu_star_next hx_hat_next hh_uk hu_next_eq hu_star_fp hx_dev
  refine ⟨h1c, ?_⟩
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, _, _, _, _, _⟩
  have hcoeff_nonneg : 0 ≤ Real.sqrt d₂ * (ℓ_hu : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (NNReal.coe_nonneg ℓ_hu)
  have hmul := mul_le_mul_of_nonneg_left h1b hcoeff_nonneg
  have hsqrt_ne : Real.sqrt d₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd₁)
  have h_alg :
      c_w * W_k +
        Real.sqrt d₂ * (ℓ_hu : ℝ) *
          ((η * ℓ_x * (ℓ_hu : ℝ) / Real.sqrt d₁) *
              (Real.exp (-d₃ * τ / 2) * W_k + Real.sqrt τ * σ_prime) +
            η * ℓ_x * (ℓ_hu : ℝ) * ‖x_hat_next - x_next‖ +
            (c_P + 1) * (‖u_star_next - u_star_k‖ + ‖u_k - u_star_k‖)) +
        Real.sqrt (d₂ / d₁) * Real.sqrt τ * σ_prime =
      c_w * (1 + η * ℓ_x * (ℓ_hu : ℝ) ^ 2) * W_k +
        Real.sqrt (d₂ / d₁) * Real.sqrt τ * (1 + η * ℓ_x * (ℓ_hu : ℝ) ^ 2) * σ_prime +
        Real.sqrt d₂ * (ℓ_hu : ℝ) * (c_P + 1) * ‖u_k - u_star_k‖ +
        Real.sqrt d₂ * (ℓ_hu : ℝ) * η * ℓ_x * (ℓ_hu : ℝ) * ‖x_hat_next - x_next‖ +
        Real.sqrt d₂ * (ℓ_hu : ℝ) * (c_P + 1) * ‖u_star_next - u_star_k‖ := by
    dsimp only [c_w]
    rw [lyapunovDecayFactor_apply, Real.sqrt_div (le_of_lt hd₂)]
    field_simp [hsqrt_ne]
    ring
  linarith

end AppendixPart1

end Papers.arxiv_2211_10020
