module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03955.LyapunovDescent

/-!
# Stochastic Penalty Convergence and Iteration Complexity

This module derives the $\varepsilon$-KKT convergence bounds and explicit $O(\varepsilon^{-7}
\delta^{-3})$ iteration complexity of Algorithm 1 (`penaltyRun`) from `arXiv:2410.03955v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.integrable_uniformFin_histPrefix`: integrability on the randomized
  horizon product space `Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T`.
* `Papers.arxiv_2410_03955.penaltyMultiplier`: dual multiplier
  $\boldsymbol{\lambda}(w) = \frac{\beta}{m} [\mathbf{h}(w)]_+$ with nonnegativity,
  stationarity, and complementarity identities.
* `Papers.arxiv_2410_03955.norm_grad_next_sq_le`,
  `Papers.arxiv_2410_03955.norm_posPartVec_sq_le_of_jacobianReg`: per-step stationarity
  and feasibility bounds under $L$-smoothness and Jacobian regularity.
* `Papers.arxiv_2410_03955.integral_lyapunovValue_feasible_init_le`: initial Lyapunov bound
  at a feasible initialization $w^0$ ($h_k(w^0) \le 0$).
* `Papers.arxiv_2410_03955.penaltyRun_kkt_convergence`: general randomized-iterate KKT
  residual convergence theorem for `penaltyRun`.
* `Papers.arxiv_2410_03955.isKKTSolution_iff_kktResiduals_zero`,
  `Papers.arxiv_2410_03955.isKKTSolution_of_penaltyMultiplier_residuals_zero`,
  `Papers.arxiv_2410_03955.exists_isKKTSolution_active_witness`: exact `IsKKTSolution` /
  `IsKKTPoint` bridge from vanishing KKT residuals and non-degenerate active KKT witness.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Theorem 1 (`\label{theorem}`, lines 826--834, 2084--2094) and Appendix B.3
    (`\label{proof_thm}`, lines 2181--2280).

## Formalization notes

* Uses the repaired tracking constants (`10`, `6`, `8`, $L_{\nabla f} = \tau / c_g^2$, bounded
  $C_h$) from Lemmas 5 and 8 and makes explicit the $O(\varepsilon)$ problem-constant scaling on
  feasibility and complementarity under $\beta = 1 / (\varepsilon \delta)$ (alongside a strong
  unit-constant $\le \varepsilon$ guarantee under scaled $\beta$); see
  `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

/-! ### 1. Randomized Horizon Integrability and Dual Multiplier API -/

section MultiplierAndPrefix

universe v

/-- Integrability of time-indexed prefix-projected functionals on
`Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T` under
`Measure.uniformOfFinset (Finset.univ : Finset (Fin T))` times
`histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) T`. -/
theorem integrable_uniformFin_histPrefix {Ω₀ Ξ : Type v}
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc T : ℕ} (hb₀n : b₀ ≤ n₀) (hbcm : bc ≤ m)
    (φ : ∀ t : Fin T, Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1) → ℝ)
    (hiφ : ∀ t : Fin T,
      Integrable (φ t) (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) (t.1 + 1))) :
    Integrable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
        φ q.1 (histPrefix (Nat.succ_le_of_lt q.1.2) q.2))
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
        (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) T)) := by
  let ν := stepMeasure n₀ b₀ m bc μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure hb₀n hbcm μ
  refine integrable_uniformOfFinset_univ_prod fun t ↦ ?_
  exact (measurePreserving_histPrefix μ₀ ν (Nat.succ_le_of_lt t.2)).integrable_comp_of_integrable
    (hiφ t)

/-- Dual multiplier $\boldsymbol{\lambda}(w) = \frac{\beta}{m} [\mathbf{h}(w)]_+$ produced by the
quadratic penalty gradient $\nabla H(w) = \nabla \mathbf{h}(w) \boldsymbol{\lambda}(w)$. -/
noncomputable def penaltyMultiplier {W : Type*} {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ)
    (w : W) : Fin m → ℝ :=
  fun k ↦ (β / (m : ℝ)) * max (h k w) 0

theorem penaltyMultiplier_def {W : Type*} {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (w : W) :
    penaltyMultiplier β h w = fun k ↦ (β / (m : ℝ)) * max (h k w) 0 := by rfl

@[simp]
theorem penaltyMultiplier_apply {W : Type*} {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (w : W)
    (k : Fin m) :
    penaltyMultiplier β h w k = (β / (m : ℝ)) * max (h k w) 0 := by rfl

/-- Nonnegativity of `penaltyMultiplier` whenever `0 ≤ β`. -/
theorem penaltyMultiplier_nonneg {W : Type*} {m : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (h : Fin m → W → ℝ) (w : W) (k : Fin m) : 0 ≤ penaltyMultiplier β h w k := by
  rw [penaltyMultiplier_apply]
  exact mul_nonneg (div_nonneg hβ (Nat.cast_nonneg m)) (le_max_right _ _)

/-- Exact KKT stationarity identity: $\nabla F(w) + \nabla \mathbf{h}(w) \boldsymbol{\lambda}(w) =
\nabla \Phi(w)$ for $\boldsymbol{\lambda}(w) = \frac{\beta}{m} [\mathbf{h}(w)]_+$. -/
theorem compositionalGrad_add_jacobianLinComb_penaltyMultiplier {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n₀ m : ℕ} (τ β : ℝ)
    (g₁ g₂ : Fin n₀ → W → ℝ) (gradG₁ gradG₂ : Fin n₀ → W → W)
    (h : Fin m → W → ℝ) (gradH : Fin m → W → W) (w : W) :
    compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w +
        jacobianLinComb gradH w (penaltyMultiplier β h w) =
      penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w := by
  rw [penalizedGrad_apply, quadPenaltyGrad_apply, jacobianLinComb_apply, jacobianLinComb_apply,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [penaltyMultiplier_apply, smul_smul]

/-- Componentwise complementarity identity: $\lambda_k(w) h_k(w) = \frac{\beta}{m} [h_k(w)]_+^2$. -/
theorem penaltyMultiplier_mul_constraint_eq {W : Type*} {m : ℕ} (β : ℝ)
    (h : Fin m → W → ℝ) (w : W) (k : Fin m) :
    penaltyMultiplier β h w k * h k w = (β / (m : ℝ)) * max (h k w) 0 ^ 2 := by
  rw [penaltyMultiplier_apply]
  rcases le_or_gt (h k w) 0 with hk | hk
  · simp [max_eq_right hk]
  · simp [max_eq_left hk.le, sq, mul_assoc]

/-- Componentwise positive-part complementarity identity:
$\lambda_k(w) [h_k(w)]_+ = \frac{\beta}{m} [h_k(w)]_+^2$. -/
theorem penaltyMultiplier_mul_posPart_eq {W : Type*} {m : ℕ} (β : ℝ)
    (h : Fin m → W → ℝ) (w : W) (k : Fin m) :
    penaltyMultiplier β h w k * max (h k w) 0 = (β / (m : ℝ)) * max (h k w) 0 ^ 2 := by
  rw [penaltyMultiplier_apply, sq, mul_assoc]

/-- Inner-product complementarity identity against $[\mathbf{h}(w)]_+$:
$\sum_{k=1}^m \lambda_k(w) [h_k(w)]_+ = \frac{\beta}{m} \|[\mathbf{h}(w)]_+\|^2$. -/
theorem sum_penaltyMultiplier_mul_posPart {W : Type*} {m : ℕ} (β : ℝ)
    (h : Fin m → W → ℝ) (w : W) :
    ∑ k : Fin m, penaltyMultiplier β h w k * max (h k w) 0 =
      (β / (m : ℝ)) * ‖posPartVec (fun k ↦ h k w)‖ ^ 2 := by
  simp_rw [penaltyMultiplier_mul_posPart_eq]
  rw [← Finset.mul_sum, norm_posPartVec_sq]

/-- Exact sum complementarity identity against $h_k(w)$:
$\sum_{k=1}^m \lambda_k(w) h_k(w) = \frac{\beta}{m} \|[\mathbf{h}(w)]_+\|^2$. -/
theorem sum_penaltyMultiplier_mul_constraint {W : Type*} {m : ℕ} (β : ℝ)
    (h : Fin m → W → ℝ) (w : W) :
    ∑ k : Fin m, penaltyMultiplier β h w k * h k w =
      (β / (m : ℝ)) * ‖posPartVec (fun k ↦ h k w)‖ ^ 2 := by
  simp_rw [penaltyMultiplier_mul_constraint_eq]
  rw [← Finset.mul_sum, norm_posPartVec_sq]

/-- Absolute complementarity sum identity for `0 ≤ β`:
$\sum_{k=1}^m |\lambda_k(w) h_k(w)| = \frac{\beta}{m} \|[\mathbf{h}(w)]_+\|^2$. -/
theorem sum_abs_penaltyMultiplier_mul_constraint {W : Type*} {m : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (h : Fin m → W → ℝ) (w : W) :
    ∑ k : Fin m, |penaltyMultiplier β h w k * h k w| =
      (β / (m : ℝ)) * ‖posPartVec (fun k ↦ h k w)‖ ^ 2 := by
  have hterm : ∀ k : Fin m, |penaltyMultiplier β h w k * h k w| =
      (β / (m : ℝ)) * max (h k w) 0 ^ 2 := fun k ↦ by
    rw [penaltyMultiplier_mul_constraint_eq, abs_of_nonneg (by positivity)]
  simp_rw [hterm]
  rw [← Finset.mul_sum, norm_posPartVec_sq]

end MultiplierAndPrefix

/-! ### 2. Per-Step KKT Residual Inequalities and Feasible Initialization Bound -/

section StepKKTBounds

/-- Three-term Cauchy--Schwarz inequality in any real inner product space:
$\|a + b + c\|^2 \le 3 (\|a\|^2 + \|b\|^2 + \|c\|^2)$. -/
theorem norm_add_three_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖b - c‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖c - a‖ ^ 2 := sq_nonneg _
  have hab : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  have hbc : ‖b - c‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, c⟫_ℝ + ‖c‖ ^ 2 := norm_sub_sq_real b c
  have hca : ‖c - a‖ ^ 2 = ‖c‖ ^ 2 - 2 * ⟪c, a⟫_ℝ + ‖a‖ ^ 2 := norm_sub_sq_real c a
  have hsum : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪a, c⟫_ℝ + 2 * ⟪b, c⟫_ℝ := by
    rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]
    ring
  have hcomm : ⟪c, a⟫_ℝ = ⟪a, c⟫_ℝ := real_inner_comm _ _
  linarith

/-- One-step stationarity bound: for `wNext = w - η • v`, `L`-smoothness of `gradΦ`, and
`L * η ≤ 1`, $\|\nabla \Phi(w_{\mathrm{next}})\|^2 \le 6 (\eta^{-2}\|w_{\mathrm{next}} - w\|^2 +
\|\nabla \Phi(w) - v\|^2)$. -/
theorem norm_grad_next_sq_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L η : ℝ} (hη0 : 0 < η) (hηL : L * η ≤ 1) {Φ : W → ℝ} {gradΦ : W → W}
    (hsm : TauCeti.HasLipschitzGrad L Φ gradΦ) (w v : W) :
    let wNext := w - η • v
    ‖gradΦ wNext‖ ^ 2 ≤ 6 * (η⁻¹ ^ 2 * ‖wNext - w‖ ^ 2 + ‖gradΦ w - v‖ ^ 2) := by
  intro wNext
  have hv : η⁻¹ • (w - wNext) = v := by
    have heq : w - wNext = η • v := by simp [wNext]
    rw [heq, inv_smul_smul₀ hη0.ne']
  have hdecomp : gradΦ wNext =
      (gradΦ wNext - gradΦ w) + (gradΦ w - v) + η⁻¹ • (w - wNext) := by
    rw [hv]; abel
  have h3 := norm_add_three_sq_le (gradΦ wNext - gradΦ w) (gradΦ w - v) (η⁻¹ • (w - wNext))
  rw [← hdecomp] at h3
  have hL : L ≤ η⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hη0).mpr hηL
  have hlip : ‖gradΦ wNext - gradΦ w‖ ^ 2 ≤ η⁻¹ ^ 2 * ‖wNext - w‖ ^ 2 := by
    have h1 := hsm.lipschitz wNext w
    have h2 : ‖gradΦ wNext - gradΦ w‖ ≤ η⁻¹ * ‖wNext - w‖ :=
      h1.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [mul_pow] at hsq
  have hstep : ‖η⁻¹ • (w - wNext)‖ ^ 2 = η⁻¹ ^ 2 * ‖wNext - w‖ ^ 2 := by
    rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη0), mul_pow]
  linarith [sq_nonneg ‖gradΦ w - v‖]

/-- Feasibility residual squared bound from Jacobian regularity:
if $\delta \|[\mathbf{h}(w)]_+\| \le \|\nabla \mathbf{h}(w) [\mathbf{h}(w)]_+\|$, then
$\|[\mathbf{h}(w)]_+\|^2 \le \frac{2 m^2}{\beta^2 \delta^2} ((2 (\tau / c_g) L_g)^2 +
\|\nabla \Phi(w)\|^2)$. -/
theorem norm_posPartVec_sq_le_of_jacobianReg {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n₀ m : ℕ} (hn₀ : 0 < n₀) (hm : 0 < m)
    {τ β δ L_g L_dg c_g C_g : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β) (hδ : 0 < δ)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (h : Fin m → W → ℝ) (gradH : Fin m → W → W) (w : W)
    (hjac : δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
      ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) :
    ‖posPartVec (fun k ↦ h k w)‖ ^ 2 ≤
      (2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2)) *
        ((2 * (τ / c_g) * L_g) ^ 2 + ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w‖ ^ 2) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hjac_sq : δ ^ 2 * ‖posPartVec (fun k ↦ h k w)‖ ^ 2 ≤
      ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hjac 2
    rwa [mul_pow] at h1
  have hgradH_eq : ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖ ^ 2 =
      ((m : ℝ) ^ 2 / β ^ 2) * ‖quadPenaltyGrad β h gradH w‖ ^ 2 := by
    have hsmul : jacobianLinComb gradH w (fun k ↦ max (h k w) 0) =
        ((m : ℝ) / β) • quadPenaltyGrad β h gradH w := by
      rw [quadPenaltyGrad_apply, smul_smul]
      have hne : ((m : ℝ) / β) * (β / (m : ℝ)) = 1 := by field_simp
      rw [hne, one_smul]
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hmR hβ), mul_pow, div_pow]
  have hsub : quadPenaltyGrad β h gradH w =
      penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w +
        (-compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w) := by
    rw [penalizedGrad_apply]; abel
  have hsplit : ‖quadPenaltyGrad β h gradH w‖ ^ 2 ≤
      2 * ((2 * (τ / c_g) * L_g) ^ 2 +
        ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w‖ ^ 2) := by
    have h2 := norm_add_sq_le_two (penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w)
      (-compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w)
    rw [← hsub, norm_neg] at h2
    have hbd := (compositionalObj_abs_and_grad_le hn₀ hτ hregG w).2
    have hsqF : ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w‖ ^ 2 ≤ (2 * (τ / c_g) * L_g) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    linarith
  have hmul : δ ^ 2 * ‖posPartVec (fun k ↦ h k w)‖ ^ 2 ≤
      ((m : ℝ) ^ 2 / β ^ 2) * (2 * ((2 * (τ / c_g) * L_g) ^ 2 +
        ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w‖ ^ 2)) :=
    hjac_sq.trans (hgradH_eq ▸ mul_le_mul_of_nonneg_left hsplit (by positivity))
  have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (δ ^ 2)⁻¹)
  have hlhs : (δ ^ 2)⁻¹ * (δ ^ 2 * ‖posPartVec (fun k ↦ h k w)‖ ^ 2) =
      ‖posPartVec (fun k ↦ h k w)‖ ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hδ.ne'), one_mul]
  have hrhs : (δ ^ 2)⁻¹ * (((m : ℝ) ^ 2 / β ^ 2) * (2 * ((2 * (τ / c_g) * L_g) ^ 2 +
        ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w‖ ^ 2))) =
      (2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2)) *
        ((2 * (τ / c_g) * L_g) ^ 2 + ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w‖ ^ 2) := by
    field_simp
  rwa [hlhs, hrhs] at hdiv

/-- Initial Lyapunov potential bound at a feasible initialization $w^0$ ($h_k(w^0) \le 0$ for all
$k$) with $u_k^0 = h_k(w^0)$, $v_2^0 = 0$, and $u_{1i}^0, u_{2i}^0 \in [c_g, C_g]$:
establishes `IntegrablePenaltyVariances` and bounds
$\mathbb{E}[Y(init)] + C_F$ independently of $\beta$ and $\gamma_2$. -/
theorem integral_lyapunovValue_feasible_init_le {W Ω₀ : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {n₀ b₀ m bc : ℕ} (hn₀ : 0 < n₀) (hb₀ : 0 < b₀) (hm : 0 < m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g L_h L_dh C_h σ_dg σ_dh : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hη0 : 0 ≤ η) (hγ₁0 : 0 < γ₁) (hγ₂0 : 0 < γ₂)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    {w₀ : W} (hw₀ : ∀ k : Fin m, h k w₀ ≤ 0)
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hinit_w : ∀ ω₀, (init ω₀).w = w₀)
    (hinit_v2 : ∀ ω₀, (init ω₀).v₂ = 0)
    (hinit_u : ∀ ω₀ k, (init ω₀).u k = h k w₀)
    (hinit_u₁ : ∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g)
    (hinit_u₂ : ∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g)
    (hinit_m : MeasurablePenaltyIter init)
    (hinit_v1 : Integrable (fun ω₀ ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀)) μ₀) :
    let L_df := τ / c_g ^ 2
    let C_dg := σ_dg + L_g
    let C_F := max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|)
    let Y := fun st ↦ lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
      g₁ g₂ gradG₁ gradG₂ h gradH st
    IntegrablePenaltyVariances μ₀ τ β g₁ g₂ gradG₁ gradG₂ h gradH init ∧
    ∫ ω₀, Y (init ω₀) ∂μ₀ + C_F ≤
      2 * C_F + (4 * η / θ) * (∫ ω₀, gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) ∂μ₀) +
        (320 * (η / (γ₁ * (b₀ : ℝ))) * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ)) * (C_g - c_g) ^ 2 := by
  intro L_df C_dg C_F Y
  have hgradH0 : quadPenaltyGrad β h gradH w₀ = 0 := by
    have hsum0 : ∑ k : Fin m, max (h k w₀) 0 • gradH k w₀ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [max_eq_right (hw₀ k), zero_smul]
    rw [quadPenaltyGrad_apply, jacobianLinComb_apply, hsum0, smul_zero]
  have hdh0 : ∀ ω₀, gradVarH β h gradH (init ω₀) = 0 := fun ω₀ ↦ by
    rw [gradVarH_apply, hinit_w ω₀, hinit_v2 ω₀, hgradH0, sub_self, norm_zero,
      zero_pow two_ne_zero]
  have hvh0 : ∀ ω₀, valVarH h (init ω₀) = 0 := fun ω₀ ↦ by
    simp [valVarH_apply, hinit_w ω₀, hinit_u ω₀]
  have hn₀R : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  have hval1_le : ∀ ω₀, valVarG1 g₁ (init ω₀) ≤ (C_g - c_g) ^ 2 := fun ω₀ ↦ by
    rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp hregG with ⟨_, _, _, _, _, _, _, hbdd₁, _⟩
    rw [valVarG1_apply]
    calc (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, ((init ω₀).u₁ i - g₁ i (init ω₀).w) ^ 2
        ≤ (n₀ : ℝ)⁻¹ * ∑ _ : Fin n₀, (C_g - c_g) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have h1 := hinit_u₁ ω₀ i
          have h2 := hbdd₁ i (init ω₀).w
          have habs : |(init ω₀).u₁ i - g₁ i (init ω₀).w| ≤ C_g - c_g :=
            abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (C_g - c_g) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn₀R.ne']
  have hval2_le : ∀ ω₀, valVarG2 g₂ (init ω₀) ≤ (C_g - c_g) ^ 2 := fun ω₀ ↦ by
    rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp hregG with ⟨_, _, _, _, _, _, _, _, hbdd₂⟩
    rw [valVarG2_apply]
    calc (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, ((init ω₀).u₂ i - g₂ i (init ω₀).w) ^ 2
        ≤ (n₀ : ℝ)⁻¹ * ∑ _ : Fin n₀, (C_g - c_g) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have h1 := hinit_u₂ ω₀ i
          have h2 := hbdd₂ i (init ω₀).w
          have habs : |(init ω₀).u₂ i - g₂ i (init ω₀).w| ≤ C_g - c_g :=
            abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (C_g - c_g) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn₀R.ne']
  rcases measurablePenaltyIter_iff.mp hinit_m with ⟨hw, _, _, hu₁, hu₂, _⟩
  rcases continuous_score_grad hregG with ⟨hg₁c, hg₂c, _, _⟩
  have hm_v1 : Measurable (fun ω₀ ↦ valVarG1 g₁ (init ω₀)) := by
    simp_rw [valVarG1_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hu₁ i).sub ((hg₁c i).measurable.comp hw)).pow_const 2)
  have hm_v2 : Measurable (fun ω₀ ↦ valVarG2 g₂ (init ω₀)) := by
    simp_rw [valVarG2_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hu₂ i).sub ((hg₂c i).measurable.comp hw)).pow_const 2)
  have hi_dh : Integrable (fun ω₀ ↦ gradVarH β h gradH (init ω₀)) μ₀ := by
    simp_rw [hdh0]
    exact integrable_const (0 : ℝ)
  have hi_vh : Integrable (fun ω₀ ↦ valVarH h (init ω₀)) μ₀ := by
    simp_rw [hvh0]
    exact integrable_const (0 : ℝ)
  have hi_v1 : Integrable (fun ω₀ ↦ valVarG1 g₁ (init ω₀)) μ₀ :=
    Integrable.of_bound hm_v1.aestronglyMeasurable ((C_g - c_g) ^ 2)
      (Filter.Eventually.of_forall fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (valVarG1_nonneg _ _)]; exact hval1_le ω₀)
  have hi_v2 : Integrable (fun ω₀ ↦ valVarG2 g₂ (init ω₀)) μ₀ :=
    Integrable.of_bound hm_v2.aestronglyMeasurable ((C_g - c_g) ^ 2)
      (Filter.Eventually.of_forall fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (valVarG2_nonneg _ _)]; exact hval2_le ω₀)
  have hi_all : IntegrablePenaltyVariances μ₀ τ β g₁ g₂ gradG₁ gradG₂ h gradH init :=
    integrablePenaltyVariances_iff.mpr ⟨hinit_v1, hi_dh, hi_v1, hi_v2, hi_vh⟩
  refine ⟨hi_all, ?_⟩
  have hi_Y : Integrable (fun ω₀ ↦ Y (init ω₀)) μ₀ :=
    integrable_lyapunovValue b₀ bc hn₀ hm hτ hβ hregG hregH hinit_m hi_all
  have hint_c0 : Integrable (fun _ : Ω₀ ↦ C_F) μ₀ := integrable_const C_F
  have hint_c2 : Integrable (fun ω₀ ↦
      (4 * η / θ) * gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀)) μ₀ := hinit_v1.const_mul _
  have hint_c1 : Integrable (fun ω₀ ↦
      C_F + (4 * η / θ) * gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀)) μ₀ := hint_c0.add hint_c2
  have hint_c3 : Integrable (fun _ : Ω₀ ↦
      (320 * (η / (γ₁ * (b₀ : ℝ))) * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ)) * (C_g - c_g) ^ 2) μ₀ :=
    integrable_const _
  have hup_int : Integrable (fun ω₀ ↦
      C_F + (4 * η / θ) * gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) +
        (320 * (η / (γ₁ * (b₀ : ℝ))) * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ)) * (C_g - c_g) ^ 2) μ₀ :=
    hint_c1.add hint_c3
  have hpt : ∀ ω₀, Y (init ω₀) ≤
      C_F + (4 * η / θ) * gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) +
        (320 * (η / (γ₁ * (b₀ : ℝ))) * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ)) * (C_g - c_g) ^ 2 := by
    intro ω₀
    have hdrop := lyapunovValue_le_drop_contract (b₀ := b₀) (bc := bc) (τ := τ) (β := β)
      (γ₁ := γ₁) (γ₂ := γ₂) (θ := θ) (L_g := L_g) (c_g := c_g) (L_h := L_h) (σ_dg := σ_dg)
      (σ_dh := σ_dh) hη0 hγ₁0.le hγ₂0.le g₁ g₂ gradG₁ gradG₂ h gradH (init ω₀)
    have hphi : penalizedObjective τ β g₁ g₂ h (init ω₀).w ≤ C_F := by
      rw [penalizedObjective_apply, hinit_w ω₀, quadPenaltyTerm_eq_zero_of_feasible β hw₀, add_zero]
      exact (abs_le.mp (compositionalObj_abs_and_grad_le hn₀ hτ hregG w₀).1).2
    have hval12 : (160 * η * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
          (valVarG1 g₁ (init ω₀) + valVarG2 g₂ (init ω₀)) ≤
        (320 * (η / (γ₁ * (b₀ : ℝ))) * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ)) * (C_g - c_g) ^ 2 := by
      have hcoef : 160 * η * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ)) =
          160 * (η / (γ₁ * (b₀ : ℝ))) * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ) := by ring
      rw [hcoef]
      have hsum : valVarG1 g₁ (init ω₀) + valVarG2 g₂ (init ω₀) ≤ 2 * (C_g - c_g) ^ 2 := by
        linarith [hval1_le ω₀, hval2_le ω₀]
      have hle := mul_le_mul_of_nonneg_left hsum
        (by positivity : 0 ≤ 160 * (η / (γ₁ * (b₀ : ℝ))) * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ))
      linarith
    rw [hdh0 ω₀, hvh0 ω₀, add_zero, mul_zero, add_zero] at hdrop
    change Y (init ω₀) ≤ _
    linarith
  have hm_int := integral_mono hi_Y hup_int hpt
  rw [integral_add hint_c1 hint_c3, integral_add hint_c0 hint_c2,
    integral_const_mul, integral_const, integral_const] at hm_int
  simp only [probReal_univ, smul_eq_mul, one_mul] at hm_int
  linarith

end StepKKTBounds

/-! ### 3. General Randomized-Iterate KKT Convergence Theorem -/

section GeneralConvergence

universe u v

private lemma le_one_add_sq (x : ℝ) : x ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

/-- **General randomized-iterate KKT convergence bound** for `penaltyRun`: under
`ScoreSmoothBounded`, `ConstraintSmoothBounded`, `EstimatorVarianceBound`, admissible step sizes,
and Jacobian regularity along iterations `1, ..., T`, selecting $\hat{t}$ uniformly from `Fin T`
and setting $\boldsymbol{\lambda} = \frac{\beta}{m}[\mathbf{h}(w^{\hat{t}})]_+ \ge 0$ guarantees
explicit expected stationarity, feasibility, and complementarity bounds on the product
probability space `Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T`. -/
theorem penaltyRun_kkt_convergence {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k T : ℕ} (hT : 0 < T) (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ β δ γ₁ γ₂ θ η L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 < β) (hδ : 0 < δ) (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    (hγ₁0 : 0 < γ₁) (hγ₁5 : γ₁ ≤ 1 / 5) (hγ₂0 : 0 < γ₂) (hγ₂5 : γ₂ ≤ 1 / 5) (hη0 : 0 < η)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    (hest₁ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₁ (g₁ i) (gradG₁ i) (gHat₁ i) (gradGHat₁ i))
    (hest₂ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₂ (g₂ i) (gradG₂ i) (gHat₂ i) (gradGHat₂ i))
    (hestH : ∀ k : Fin m,
      EstimatorVarianceBound μ σ_h σ_dh b_k (h k) (gradH k) (hHat k) (gradHHat k))
    (hmg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₁ i p.1 p.2))
    (hmg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₂ i p.1 p.2))
    (hmgg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₁ i p.1 p.2))
    (hmgg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₂ i p.1 p.2))
    (hmh : ∀ k, Measurable (fun p : W × Ξ ↦ hHat k p.1 p.2))
    (hmgh : ∀ k, Measurable (fun p : W × Ξ ↦ gradHHat k p.1 p.2))
    (hinit_u₁ : ∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g)
    (hinit_u₂ : ∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g)
    (hbdd_g₁ : ∀ i w ξ, gHat₁ i w ξ ∈ Set.Icc c_g C_g)
    (hbdd_g₂ : ∀ i w ξ, gHat₂ i w ξ ∈ Set.Icc c_g C_g)
    (hinit_m : MeasurablePenaltyIter init)
    (hinit_int : IntegrablePenaltyVariances μ₀ τ β g₁ g₂ gradG₁ gradG₂ h gradH init)
    (hγ₁_θ : γ₁ ≤ 5 * (n₀ : ℝ) * θ / (3 * (b₀ : ℝ)))
    (hγ₂_θ : γ₂ ≤ 5 * (m : ℝ) * θ / (3 * (bc : ℝ)))
    (hη_L : 12 * (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) +
      β * (L_dh * C_h + L_h ^ 2)) * η ≤ 1)
    (hη_F : 8 * √3 * (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2)) * η ≤ θ)
    (hη_H : 8 * √3 * (β * (L_dh * C_h + L_h ^ 2)) * η ≤ θ)
    (hη_g : 80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) * η ≤ γ₁ * (b₀ : ℝ))
    (hη_h : 40 * √6 * β * L_h * (σ_dh + L_h) * (m : ℝ) * η ≤ γ₂ * (bc : ℝ))
    {R_bound : ℝ}
    (hR : (24 / (η * (T : ℝ))) *
          (∫ ω₀, lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
            g₁ g₂ gradG₁ gradG₂ h gradH (init ω₀) ∂μ₀ +
            max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|)) +
        (768 * θ * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) /
            (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) +
          15360 * γ₁ * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 / (Nat.min b₁ b₂ : ℝ) +
          192 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) +
          3840 * γ₂ * β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 / (b_k : ℝ)) ≤ R_bound)
    (hjac : ∀ (t : Fin T) (ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1)),
      let w := (penaltyRun (b₀ := b₀) (bc := bc)
        τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init (t.1 + 1) ω).w
      δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
        ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) :
    let ν := stepMeasure n₀ b₀ m bc μ
    let run := penaltyRun (b₀ := b₀) (bc := bc)
      τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init
    let P_out := (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
      (histMeasure μ₀ ν T)
    let wOut : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T → W :=
      fun q ↦ (run (q.1.1 + 1) (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)).w
    let lam : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T → Fin m → ℝ :=
      fun q ↦ penaltyMultiplier β h (wOut q)
    let G_F : ℝ := 2 * (τ / c_g) * L_g
    (∀ q k, 0 ≤ lam q k) ∧
    Integrable (fun q ↦ ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
      jacobianLinComb gradH (wOut q) (lam q)‖) P_out ∧
    Integrable (fun q ↦ ‖posPartVec (fun k ↦ h k (wOut q))‖) P_out ∧
    Integrable (fun q ↦ ∑ k : Fin m, lam q k * max (h k (wOut q)) 0) P_out ∧
    Integrable (fun q ↦ ∑ k : Fin m, |lam q k * h k (wOut q)|) P_out ∧
    ∫ q, ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
        jacobianLinComb gradH (wOut q) (lam q)‖ ∂P_out ≤ √(6 * R_bound) ∧
    ∫ q, ‖posPartVec (fun k ↦ h k (wOut q))‖ ∂P_out ≤
      √(2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2) * (G_F ^ 2 + 6 * R_bound)) ∧
    ∫ q, (∑ k : Fin m, lam q k * max (h k (wOut q)) 0) ∂P_out ≤
      (2 * (m : ℝ) / (β * δ ^ 2)) * (G_F ^ 2 + 6 * R_bound) ∧
    ∫ q, (∑ k : Fin m, |lam q k * h k (wOut q)|) ∂P_out ≤
      (2 * (m : ℝ) / (β * δ ^ 2)) * (G_F ^ 2 + 6 * R_bound) := by
  intro ν run P_out wOut lam G_F
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb₀1) hb₀n
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hbc1) hbcm
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure hb₀n hbcm μ
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  have : IsProbabilityMeasure P_out := by dsimp only [P_out]; infer_instance
  have havg := penaltyRun_avg_grad_step_le hT hb₀1 hb₀n hbc1 hbcm hτ hβ.le hθ0 hθ3
    hγ₁0 hγ₁5 hγ₂0 hγ₂5 hη0 hregG hregH hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh
    hinit_u₁ hinit_u₂ hbdd_g₁ hbdd_g₂ hinit_m hinit_int hγ₁_θ hγ₂_θ hη_L hη_F hη_H hη_g hη_h
  rcases havg with ⟨hi_step, hi_err, havg_le⟩
  have havg_R : (T : ℝ)⁻¹ * ∑ t : Fin T,
      (η⁻¹ ^ 2 * ∫ p, ‖(run (t.1 + 1) p).w - (run t.1 p.1).w‖ ^ 2
          ∂(histMeasure μ₀ ν (t.1 + 1)) +
        ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 ω).w -
          ((run t.1 ω).v₁ + (run t.1 ω).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν t.1)) ≤ R_bound :=
    havg_le.trans hR
  have hm_run := fun k ↦
    penaltyRun_measurablePenaltyIter b₀ bc τ β γ₁ γ₂ θ η hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh hinit_m k
  have hgradΦ_cont : Continuous (penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH) :=
    continuous_penalizedGrad hn₀ hm hτ hβ.le hregG hregH
  have hsmΦ := hasLipschitzGrad_penalizedObjective hn₀ hm hτ hβ.le hregG hregH
  have hLη : (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) +
      β * (L_dh * C_h + L_h ^ 2)) * η ≤ 1 := by
    have hsm_nn : 0 ≤ 2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) +
        β * (L_dh * C_h + L_h ^ 2) := hsmΦ.nonneg
    nlinarith [hη_L, hsm_nn]
  have h_pt_grad : ∀ (t : ℕ) (p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1)),
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t + 1) p).w‖ ^ 2 ≤
        6 * (η⁻¹ ^ 2 * ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2 +
          ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t p.1).w -
            ((run t p.1).v₁ + (run t p.1).v₂)‖ ^ 2) := fun t p ↦ by
    have hw_eq : (run (t + 1) p).w =
        (run t p.1).w - η • ((run t p.1).v₁ + (run t p.1).v₂) := by
      rcases p with ⟨hist, draw⟩
      simp [run, penaltyRun_succ, penaltyStep_w]
    simpa only [hw_eq] using norm_grad_next_sq_le hη0 hLη hsmΦ (run t p.1).w
      ((run t p.1).v₁ + (run t p.1).v₂)
  have hi_err_pull : ∀ t : ℕ, Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1) ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t p.1).w -
        ((run t p.1).v₁ + (run t p.1).v₂)‖ ^ 2) (histMeasure μ₀ ν (t + 1)) := fun t ↦ by
    dsimp only [run, ν]
    rw [histMeasure_succ]
    exact (measurePreserving_fst (μ := histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) t)
      (ν := stepMeasure n₀ b₀ m bc μ)).integrable_comp_of_integrable (hi_err t)
  have hm_grad_sq_slice : ∀ t : ℕ, Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1) ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t + 1) p).w‖ ^ 2) := fun t ↦ by
    rcases measurablePenaltyIter_iff.mp (hm_run (t + 1)) with ⟨hw, _, _, _, _, _⟩
    exact (continuous_norm.measurable.comp (hgradΦ_cont.measurable.comp hw)).pow_const 2
  have hi_grad_sq_slice : ∀ t : ℕ, Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1) ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t + 1) p).w‖ ^ 2)
      (histMeasure μ₀ ν (t + 1)) := fun t ↦ by
    refine ((hi_step t).add (hi_err_pull t)).const_mul 6 |>.mono'
      (hm_grad_sq_slice t).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h_pt_grad t p
  have hi_grad_sq_out : Integrable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ ^ 2) P_out :=
    integrable_uniformFin_histPrefix hb₀n hbcm
      (fun t p ↦ ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t.1 + 1) p).w‖ ^ 2)
      (fun t ↦ hi_grad_sq_slice t.1)
  have hint_grad_sq_le : ∫ q,
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ ^ 2 ∂P_out ≤ 6 * R_bound := by
    have hid := integral_uniformFin_histPrefix (T := T) hb₀n hbcm
      (fun t p ↦ ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t.1 + 1) p).w‖ ^ 2)
      (fun t ↦ hm_grad_sq_slice t.1) (fun t ↦ hi_grad_sq_slice t.1)
    change ∫ q, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ ^ 2 ∂P_out = _ at hid
    rw [hid]
    have hslice_le : ∀ t : Fin T,
        ∫ p, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t.1 + 1) p).w‖ ^ 2
          ∂(histMeasure μ₀ ν (t.1 + 1)) ≤
        6 * (η⁻¹ ^ 2 * ∫ p, ‖(run (t.1 + 1) p).w - (run t.1 p.1).w‖ ^ 2
            ∂(histMeasure μ₀ ν (t.1 + 1)) +
          ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 ω).w -
            ((run t.1 ω).v₁ + (run t.1 ω).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν t.1)) := fun t ↦ by
      let fStep : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1) → ℝ := fun p ↦
        η⁻¹ ^ 2 * ‖(run (t.1 + 1) p).w - (run t.1 p.1).w‖ ^ 2
      let fErr : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1) → ℝ := fun p ↦
        ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 p.1).w -
          ((run t.1 p.1).v₁ + (run t.1 p.1).v₂)‖ ^ 2
      have hi_step_t : Integrable fStep (histMeasure μ₀ ν (t.1 + 1)) := hi_step t.1
      have hi_err_t : Integrable fErr (histMeasure μ₀ ν (t.1 + 1)) := hi_err_pull t.1
      have hmono_raw : ∫ p, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t.1 + 1) p).w‖ ^ 2
            ∂(histMeasure μ₀ ν (t.1 + 1)) ≤
          ∫ p, (6 : ℝ) * (fStep + fErr) p ∂(histMeasure μ₀ ν (t.1 + 1)) :=
        integral_mono (hi_grad_sq_slice t.1) ((hi_step_t.add hi_err_t).const_mul 6)
          (h_pt_grad t.1)
      have hrhs_eq : ∫ p, (6 : ℝ) * (fStep + fErr) p ∂(histMeasure μ₀ ν (t.1 + 1)) =
          6 * (η⁻¹ ^ 2 * ∫ p, ‖(run (t.1 + 1) p).w - (run t.1 p.1).w‖ ^ 2
              ∂(histMeasure μ₀ ν (t.1 + 1)) +
            ∫ p, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 p.1).w -
              ((run t.1 p.1).v₁ + (run t.1 p.1).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν (t.1 + 1))) := by
        rw [integral_const_mul]
        simp only [Pi.add_apply]
        rw [integral_add hi_step_t hi_err_t]
        dsimp only [fStep, fErr]
        rw [integral_const_mul]
      have hmono := hmono_raw.trans_eq hrhs_eq
      have hpull_eq : ∫ p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1),
          ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 p.1).w -
            ((run t.1 p.1).v₁ + (run t.1 p.1).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν (t.1 + 1)) =
          ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 ω).w -
            ((run t.1 ω).v₁ + (run t.1 ω).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν t.1) := by
        have hi_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t.1 ×
            StepDraw n₀ b₀ m bc Ξ ↦
            ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 p.1).w -
              ((run t.1 p.1).v₁ + (run t.1 p.1).v₂)‖ ^ 2) ((histMeasure μ₀ ν t.1).prod ν) := by
          dsimp only [run, ν]
          rwa [← histMeasure_succ]
        have hsucc : histMeasure μ₀ ν (t.1 + 1) = (histMeasure μ₀ ν t.1).prod ν := by
          dsimp only [ν]
          exact histMeasure_succ μ₀ (stepMeasure n₀ b₀ m bc μ) t.1
        rw [hsucc]
        refine (integral_prod _ hi_prod).trans ?_
        dsimp only
        simp_rw [integral_const, probReal_univ, one_smul]
      rwa [hpull_eq] at hmono
    calc (T : ℝ)⁻¹ * ∑ t : Fin T,
          ∫ p, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t.1 + 1) p).w‖ ^ 2
            ∂(histMeasure μ₀ ν (t.1 + 1))
        ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, 6 * (η⁻¹ ^ 2 * ∫ p, ‖(run (t.1 + 1) p).w - (run t.1 p.1).w‖ ^ 2
              ∂(histMeasure μ₀ ν (t.1 + 1)) +
            ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 ω).w -
              ((run t.1 ω).v₁ + (run t.1 ω).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν t.1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hslice_le t) (by positivity)
      _ = 6 * ((T : ℝ)⁻¹ * ∑ t : Fin T,
            (η⁻¹ ^ 2 * ∫ p, ‖(run (t.1 + 1) p).w - (run t.1 p.1).w‖ ^ 2
                ∂(histMeasure μ₀ ν (t.1 + 1)) +
              ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 ω).w -
                ((run t.1 ω).v₁ + (run t.1 ω).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν t.1))) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 6 * R_bound := mul_le_mul_of_nonneg_left havg_R (by norm_num)
  have hm_grad_out : Measurable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖) := by
    have hm_t : ∀ t : Fin T, Measurable (fun ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
        ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH
          (run (t.1 + 1) (histPrefix (Nat.succ_le_of_lt t.2) ω)).w‖) := fun t ↦ by
      rcases measurablePenaltyIter_iff.mp (hm_run (t.1 + 1)) with ⟨hw, _, _, _, _, _⟩
      exact (continuous_norm.measurable.comp (hgradΦ_cont.measurable.comp hw)).comp
        (measurePreserving_histPrefix μ₀ ν (Nat.succ_le_of_lt t.2)).measurable
    exact measurable_from_prod_countable_right hm_t
  have hi_grad_out : Integrable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖) P_out := by
    have hint_1 : Integrable (fun _ : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦ (1 : ℝ))
        P_out := integrable_const 1
    refine (hint_1.add hi_grad_sq_out).mono' hm_grad_out.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [Pi.add_apply]
    exact le_one_add_sq _
  have hm_pos_slice : ∀ t : ℕ, Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1) ↦
      ‖posPartVec (fun k ↦ h k (run (t + 1) p).w)‖) := fun t ↦ by
    rcases measurablePenaltyIter_iff.mp (hm_run (t + 1)) with ⟨hw, _, _, _, _, _⟩
    exact continuous_norm.measurable.comp
      ((continuous_posPartVec_constraint hregH).measurable.comp hw)
  have hm_pos_out : Measurable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ‖posPartVec (fun k ↦ h k (wOut q))‖) :=
    measurable_from_prod_countable_right fun t ↦
      (hm_pos_slice t.1).comp (measurePreserving_histPrefix μ₀ ν (Nat.succ_le_of_lt t.2)).measurable
  have hpos_sq_bd : ∀ w : W, ‖posPartVec (fun k ↦ h k w)‖ ^ 2 ≤ (m : ℝ) * C_h ^ 2 := fun w ↦ by
    rcases (constraintSmoothBounded_def _ _ _ _ _).mp hregH with ⟨_, hC_h, _, _, hbdd⟩
    rw [norm_posPartVec_sq]
    calc ∑ k : Fin m, max (h k w) 0 ^ 2
        ≤ ∑ _ : Fin m, C_h ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (le_max_right _ _) (max_le ((le_abs_self _).trans (hbdd k w)) hC_h) 2
      _ = (m : ℝ) * C_h ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hi_pos_sq_out : Integrable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ‖posPartVec (fun k ↦ h k (wOut q))‖ ^ 2) P_out :=
    Integrable.of_bound (hm_pos_out.pow_const 2).aestronglyMeasurable ((m : ℝ) * C_h ^ 2)
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpos_sq_bd (wOut q))
  have hi_pos_out : Integrable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ‖posPartVec (fun k ↦ h k (wOut q))‖) P_out := by
    have hint_1 : Integrable (fun _ : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦ (1 : ℝ))
        P_out := integrable_const 1
    refine (hint_1.add hi_pos_sq_out).mono' hm_pos_out.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [Pi.add_apply]
    exact le_one_add_sq _
  have hstat_eq : (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
        jacobianLinComb gradH (wOut q) (lam q)‖) =
      fun q ↦ ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ := by
    ext q; rw [compositionalGrad_add_jacobianLinComb_penaltyMultiplier]
  have hcomp_eq₁ : (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ∑ k : Fin m, lam q k * max (h k (wOut q)) 0) =
      fun q ↦ (β / (m : ℝ)) * ‖posPartVec (fun k ↦ h k (wOut q))‖ ^ 2 := by
    ext q; exact sum_penaltyMultiplier_mul_posPart β h (wOut q)
  have hcomp_eq₂ : (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      ∑ k : Fin m, |lam q k * h k (wOut q)|) =
      fun q ↦ (β / (m : ℝ)) * ‖posPartVec (fun k ↦ h k (wOut q))‖ ^ 2 := by
    ext q; exact sum_abs_penaltyMultiplier_mul_constraint hβ.le h (wOut q)
  have hi_comp : Integrable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
      (β / (m : ℝ)) * ‖posPartVec (fun k ↦ h k (wOut q))‖ ^ 2) P_out :=
    hi_pos_sq_out.const_mul _
  have hpos_sq_int_le : ∫ q, ‖posPartVec (fun k ↦ h k (wOut q))‖ ^ 2 ∂P_out ≤
      (2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2)) * (G_F ^ 2 + 6 * R_bound) := by
    have hpt_pos : ∀ q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T,
        ‖posPartVec (fun k ↦ h k (wOut q))‖ ^ 2 ≤
          (2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2)) *
            (G_F ^ 2 + ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ ^ 2) := fun q ↦
      norm_posPartVec_sq_le_of_jacobianReg hn₀ hm hτ hβ hδ hregG h gradH (wOut q)
        (hjac q.1 (histPrefix (Nat.succ_le_of_lt q.1.2) q.2))
    have hi_const_grad : Integrable (fun q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
        G_F ^ 2 + ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ ^ 2) P_out :=
      (integrable_const (G_F ^ 2)).add hi_grad_sq_out
    have hm_pos := integral_mono hi_pos_sq_out (hi_const_grad.const_mul _) hpt_pos
    rw [integral_const_mul,
      integral_add (f := fun _ ↦ G_F ^ 2)
        (g := fun q ↦ ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ ^ 2)
        (integrable_const _) hi_grad_sq_out,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hm_pos
    exact hm_pos.trans (mul_le_mul_of_nonneg_left (add_le_add_right hint_grad_sq_le _)
      (by positivity))
  have hstat_le : ∫ q, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ ∂P_out ≤
      √(6 * R_bound) := by
    have hcs := cauchy_schwarz_prob_sq hi_grad_out hi_grad_sq_out
    have hle : (∫ q, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (wOut q)‖ ∂P_out) ^ 2 ≤
        6 * R_bound := hcs.trans hint_grad_sq_le
    exact Real.le_sqrt_of_sq_le hle
  have hpos_le : ∫ q, ‖posPartVec (fun k ↦ h k (wOut q))‖ ∂P_out ≤
      √(2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2) * (G_F ^ 2 + 6 * R_bound)) := by
    have hcs := cauchy_schwarz_prob_sq hi_pos_out hi_pos_sq_out
    exact Real.le_sqrt_of_sq_le (hcs.trans hpos_sq_int_le)
  have hcomp_le : ∫ q, (β / (m : ℝ)) * ‖posPartVec (fun k ↦ h k (wOut q))‖ ^ 2 ∂P_out ≤
      (2 * (m : ℝ) / (β * δ ^ 2)) * (G_F ^ 2 + 6 * R_bound) := by
    rw [integral_const_mul]
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hmul := mul_le_mul_of_nonneg_left hpos_sq_int_le (by positivity : 0 ≤ β / (m : ℝ))
    have hrew : (β / (m : ℝ)) * ((2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2)) * (G_F ^ 2 + 6 * R_bound)) =
        (2 * (m : ℝ) / (β * δ ^ 2)) * (G_F ^ 2 + 6 * R_bound) := by
      field_simp
    rwa [hrew] at hmul
  refine ⟨fun q k ↦ penaltyMultiplier_nonneg hβ.le h (wOut q) k, ?_, hi_pos_out, ?_, ?_, ?_,
    hpos_le, ?_, ?_⟩
  · simpa only [hstat_eq] using hi_grad_out
  · simpa only [hcomp_eq₁] using hi_comp
  · simpa only [hcomp_eq₂] using hi_comp
  · simpa only [hstat_eq] using hstat_le
  · simpa only [hcomp_eq₁] using hcomp_le
  · simpa only [hcomp_eq₂] using hcomp_le

/-- Exact KKT solutions (`IsKKTSolution`) are equivalent to the existence of a nonnegative
multiplier vector `lam` for which the three KKT residual functionals bounded in
`penaltyRun_kkt_convergence` (stationarity, positive-part feasibility, and complementarity sum)
all vanish simultaneously. -/
theorem isKKTSolution_iff_kktResiduals_zero {W : Type*} [NormedAddCommGroup W] [Module ℝ W]
    {m : ℕ} {gradF : W → W} {h : Fin m → W → ℝ} {gradH : Fin m → W → W} {w : W} :
    IsKKTSolution gradF h gradH w ↔
      ∃ lam : Fin m → ℝ, (∀ k : Fin m, 0 ≤ lam k) ∧
        ‖gradF w + jacobianLinComb gradH w lam‖ = 0 ∧
        ‖posPartVec (fun k ↦ h k w)‖ = 0 ∧
        ∑ k : Fin m, |lam k * h k w| = 0 := by
  rw [isKKTSolution_iff]
  constructor
  · rintro ⟨lam, hnn, hstat, hfeas, hcompl⟩
    refine ⟨lam, hnn, ?_, ?_, ?_⟩
    · rw [hstat, norm_zero]
    · rw [← sq_eq_zero_iff, norm_posPartVec_sq]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [max_eq_right (hfeas k), zero_pow two_ne_zero]
    · exact Finset.sum_eq_zero fun k _ ↦ by simp [hcompl k]
  · rintro ⟨lam, hnn, hstat, hfeas, hcompl⟩
    have hpos_sq : ∑ k : Fin m, max (h k w) 0 ^ 2 = 0 := by
      rw [← norm_posPartVec_sq, hfeas, zero_pow two_ne_zero]
    have hpos_zero : ∀ k : Fin m, max (h k w) 0 ^ 2 = 0 := fun k ↦
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _) |>.mp hpos_sq k
        (Finset.mem_univ k)
    have hcomp_zero : ∀ k : Fin m, |lam k * h k w| = 0 := fun k ↦
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg _) |>.mp hcompl k
        (Finset.mem_univ k)
    refine ⟨lam, hnn, norm_eq_zero.mp hstat, fun k ↦ ?_, fun k ↦ abs_eq_zero.mp (hcomp_zero k)⟩
    have hmk : max (h k w) 0 = 0 := sq_eq_zero_iff.mp (hpos_zero k)
    exact (le_max_left (h k w) 0).trans hmk.le

/-- If `penaltyMultiplier β h w` achieves zero penalized gradient and zero constraint violation
at `w`, then `w` is an exact `IsKKTSolution` (and hence an exact `IsKKTPoint` of `retentionNLP`
under `ScoreSmoothBounded` and `ConstraintSmoothBounded`). -/
theorem isKKTSolution_of_penaltyMultiplier_residuals_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {n₀ m : ℕ} (hn₀ : 0 < n₀)
    {τ β L_g L_dg c_g C_g L_h L_dh C_h : ℝ} (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W} {w : W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    (hstat : ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w +
      jacobianLinComb gradH w (penaltyMultiplier β h w)‖ = 0)
    (hfeas : ‖posPartVec (fun k ↦ h k w)‖ = 0) :
    IsKKTSolution (compositionalGrad τ g₁ g₂ gradG₁ gradG₂) h gradH w ∧
      (retentionNLP (compositionalObj τ g₁ g₂) h).IsKKTPoint w Empty.elim
        (penaltyMultiplier β h w) := by
  have hpos_sq : ‖posPartVec (fun k ↦ h k w)‖ ^ 2 = 0 := by rw [hfeas, zero_pow two_ne_zero]
  have hcomp : ∑ k : Fin m, |penaltyMultiplier β h w k * h k w| = 0 := by
    rw [sum_abs_penaltyMultiplier_mul_constraint hβ h w, hpos_sq, mul_zero]
  have hkkt : IsKKTSolution (compositionalGrad τ g₁ g₂ gradG₁ gradG₂) h gradH w :=
    isKKTSolution_iff_kktResiduals_zero.mpr
      ⟨penaltyMultiplier β h w, penaltyMultiplier_nonneg hβ h w, hstat, hfeas, hcomp⟩
  have hF := (hasLipschitzGrad_compositionalObj hn₀ hτ hregG).hasFDerivAt w
  have hh : ∀ k : Fin m, HasGradientAt (h k) (gradH k w) w := fun k ↦ by
    have hd := (constraintSmoothBounded_def _ _ _ _ _).mp hregH
    exact (hasGradientAt_iff_hasFDerivAt).mpr ((hd.2.2.2.1 k).hasFDerivAt w)
  have hF_grad : HasGradientAt (compositionalObj τ g₁ g₂)
      (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w) w :=
    hasGradientAt_iff_hasFDerivAt.mpr hF
  refine ⟨hkkt, ?_⟩
  have hsum_pos : ∑ k : Fin m, max (h k w) 0 ^ 2 = 0 :=
    (norm_posPartVec_sq (fun j ↦ h j w)).symm.trans hpos_sq
  have hfeas_le : ∀ k : Fin m, h k w ≤ 0 := fun k ↦ by
    have h0 : max (h k w) 0 ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _) |>.mp hsum_pos k
        (Finset.mem_univ k)
    exact (le_max_left (h k w) 0).trans (sq_eq_zero_iff.mp h0).le
  refine ((retentionNLP (compositionalObj τ g₁ g₂) h).isKKTPoint_iff_gradient w Empty.elim
    (penaltyMultiplier β h w)).mpr ?_
  refine ⟨⟨fun e ↦ e.elim, fun k ↦ by
      rw [retentionNLP_ineqCon]
      exact neg_nonneg.mpr (hfeas_le k)⟩,
    penaltyMultiplier_nonneg hβ h w, fun k ↦ by
      simp [retentionNLP_ineqCon, penaltyMultiplier_apply, max_eq_right (hfeas_le k)], ?_⟩
  have hgF : gradient (compositionalObj τ g₁ g₂) w =
      compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w := hF_grad.gradient
  have hgH : ∀ k : Fin m, gradient (fun x ↦ -h k x) w = -gradH k w := fun k ↦ by
    have hd : HasGradientAt (fun x ↦ -h k x) (-gradH k w) w := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hh k)).neg
    exact hd.gradient
  simp only [retentionNLP_obj, hgF, Fintype.sum_empty, sub_zero]
  have hsum : (∑ j : Fin m, penaltyMultiplier β h w j •
      gradient (fun x ↦ (retentionNLP (compositionalObj τ g₁ g₂) h).ineqCon j x) w) =
      -jacobianLinComb gradH w (penaltyMultiplier β h w) := by
    simp only [retentionNLP_ineqCon, hgH, smul_neg, Finset.sum_neg_distrib, jacobianLinComb_apply]
  rw [hsum, sub_neg_eq_add]
  exact norm_eq_zero.mp hstat

/-- Unconditional non-degenerate active KKT witness (`IsKKTSolution` and `IsKKTPoint`) with
strictly positive multiplier $\lambda_0 = 1$, active constraint $h_0(0) = 0$, and non-zero
gradients $\nabla F(0) = 1$ and $\nabla h_0(0) = -1$. -/
theorem exists_isKKTSolution_active_witness :
    ∃ (g₁ g₂ gradG₁ gradG₂ : Fin 1 → ℝ → ℝ) (h gradH : Fin 1 → ℝ → ℝ)
      (w : ℝ) (lam : Fin 1 → ℝ),
      ScoreSmoothBounded 1 1 1 3 g₁ g₂ gradG₁ gradG₂ ∧
      ConstraintSmoothBounded 1 1 1 h gradH ∧
      compositionalGrad 1 g₁ g₂ gradG₁ gradG₂ w = 1 ∧
      gradH 0 w = -1 ∧
      h 0 w = 0 ∧
      0 < lam 0 ∧
      IsKKTSolution (compositionalGrad 1 g₁ g₂ gradG₁ gradG₂) h gradH w ∧
      (retentionNLP (compositionalObj 1 g₁ g₂) h).IsKKTPoint w Empty.elim lam := by
  let g : Fin 1 → ℝ → ℝ := fun _ w ↦ 2 + Real.sin w
  let dg : Fin 1 → ℝ → ℝ := fun _ w ↦ Real.cos w
  let h : Fin 1 → ℝ → ℝ := fun _ w ↦ -Real.sin w
  let dh : Fin 1 → ℝ → ℝ := fun _ w ↦ -Real.cos w
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hsin_lip : ∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ 1 * |x - y| := fun x y ↦ by
    simpa using Real.abs_sin_sub_sin_le x y
  have hcos_lip : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ 1 * |x - y| := fun x y ↦ by
    simpa using Real.abs_cos_sub_cos_le x y
  have hsm_g : TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ 2 + Real.sin w) Real.cos := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · exact ((Real.hasDerivAt_sin w).const_add 2).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply])
    · simpa [Real.norm_eq_abs] using hcos_lip x y
  have hsm_h : TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ -Real.sin w) (fun w ↦ -Real.cos w) := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · exact (Real.hasDerivAt_sin w).neg.hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply])
    · rw [Real.norm_eq_abs, neg_sub_neg, abs_sub_comm]
      simpa using hcos_lip x y
  have hregG : ScoreSmoothBounded 1 1 1 3 g g dg dg := by
    refine (scoreSmoothBounded_def 1 1 1 3 g g dg dg).mpr ⟨zero_le_one, one_pos, by norm_num,
      fun _ x y ↦ ?_, fun _ x y ↦ ?_, fun _ ↦ hsm_g, fun _ ↦ hsm_g, fun _ w ↦ ?_, fun _ w ↦ ?_⟩
    · simpa [g, Real.norm_eq_abs] using hsin_lip x y
    · simpa [g, Real.norm_eq_abs] using hsin_lip x y
    · have hb := Real.sin_mem_Icc w; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · have hb := Real.sin_mem_Icc w; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hregH : ConstraintSmoothBounded 1 1 1 h dh := by
    refine (constraintSmoothBounded_def 1 1 1 h dh).mpr ⟨zero_le_one, zero_le_one,
      fun _ x y ↦ ?_, fun _ ↦ hsm_h, fun _ w ↦ ?_⟩
    · simp only [h, neg_sub_neg, Real.norm_eq_abs]
      rw [abs_sub_comm]
      simpa using hsin_lip x y
    · have hb := Real.sin_mem_Icc w; rw [abs_le]; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hgradF0 : compositionalGrad 1 g g dg dg 0 = 1 := by
    simp [compositionalGrad_apply, g, dg]; norm_num
  have hkkt : IsKKTSolution (compositionalGrad 1 g g dg dg) h dh 0 := by
    rw [isKKTSolution_iff]
    refine ⟨lam, fun _ ↦ zero_le_one, ?_, fun _ ↦ by simp [h], fun _ ↦ by simp [h]⟩
    rw [hgradF0, jacobianLinComb_apply]
    simp [dh, lam]
  have hF0 : HasGradientAt (compositionalObj 1 g g) (compositionalGrad 1 g g dg dg 0) 0 :=
    hasGradientAt_iff_hasFDerivAt.mpr
      ((hasLipschitzGrad_compositionalObj one_pos zero_le_one hregG).hasFDerivAt 0)
  have hh0 : ∀ k : Fin 1, HasGradientAt (h k) (dh k 0) 0 := fun _ ↦
    hasGradientAt_iff_hasFDerivAt.mpr (hsm_h.hasFDerivAt 0)
  have hnlp : (retentionNLP (compositionalObj 1 g g) h).IsKKTPoint 0 Empty.elim lam := by
    refine ((retentionNLP (compositionalObj 1 g g) h).isKKTPoint_iff_gradient 0 Empty.elim lam).mpr
      ⟨⟨fun e ↦ e.elim, fun _ ↦ by simp [retentionNLP_ineqCon, h]⟩, fun _ ↦ zero_le_one,
        fun _ ↦ by simp [retentionNLP_ineqCon, h], ?_⟩
    have hgF : gradient (compositionalObj 1 g g) 0 = 1 := hF0.gradient.trans hgradF0
    have hgH : ∀ k : Fin 1, gradient (fun x ↦ -h k x) 0 = 1 := fun k ↦ by
      have hd : HasGradientAt (fun x ↦ -h k x) (-dh k 0) 0 := by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (hasGradientAt_iff_hasFDerivAt.mp (hh0 k)).neg
      simpa [dh] using hd.gradient
    have hcon : (fun x ↦ (retentionNLP (compositionalObj 1 g g) h).ineqCon 0 x) =
        fun x ↦ -h 0 x := funext fun x ↦ retentionNLP_ineqCon _ _ 0 x
    simp [retentionNLP_obj, hgF, hcon, hgH 0, lam]
  exact ⟨g, g, dg, dg, h, dh, 0, lam, hregG, hregH, hgradF0, by simp [dh], by simp [h],
    one_pos, hkkt, hnlp⟩

end GeneralConvergence

end Papers.arxiv_2410_03955
