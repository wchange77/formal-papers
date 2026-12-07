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

public import Papers.arxiv_2410_03955.Schedule

/-!
# Iteration Complexity Guarantees for the Retention Penalty Algorithm (Theorem 1)

This module instantiates the general KKT convergence theorem `penaltyRun_kkt_convergence` of
`Convergence.lean` with the explicit hyperparameter schedule of `Schedule.lean` to prove
Theorem 1 of `arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.penaltyRun_scaled_kkt_complexity`: full parametric convergence and
  iteration-complexity guarantee for arbitrary penalty prefactor `0 < c_β`.
* `Papers.arxiv_2410_03955.theorem3_retention_penalty_complexity`: Theorem 1
  under the paper's schedule $\beta = 1 / (\varepsilon \delta)$ (`c_β = 1`), yielding
  $T \le C \varepsilon^{-7} \delta^{-3} + 1$, expected stationarity $\le \varepsilon$, expected
  feasibility $\le \sqrt{2 (G_F^2 + \varepsilon^2)}\, m\, \varepsilon$, and expected complementarity
  $\le (2 m (G_F^2 + \varepsilon^2) / \delta)\, \varepsilon$.
* `Papers.arxiv_2410_03955.theorem3_unit_kkt_of_scaled_beta`: strong unit-constant
  $\le \varepsilon$ KKT guarantee for all three KKT residuals when `0 < ε ≤ 1` and `0 < δ ≤ 1`
  under scaled $\beta = c_\beta / (\varepsilon \delta)$, at iteration cost
  $T \le C_{\mathrm{unit}} \varepsilon^{-7} \delta^{-6} + 1$.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Theorem 1 (`\label{theorem}`, lines 826--834, 2084--2094) and Appendix B.3
    (`\label{proof_thm}`, lines 2181--2280): `penaltyRun_scaled_kkt_complexity`,
    `theorem3_retention_penalty_complexity`, `theorem3_unit_kkt_of_scaled_beta`.

## Formalization notes

* Uses the repaired tracking constants (`10`, `6`, `8`, $L_{\nabla f} = \tau / c_g^2$, bounded
  $C_h$) and separates the paper's exact $\beta = 1 / (\varepsilon \delta)$ guarantee (which leaves
  problem-constant $O(\varepsilon)$ prefactors on feasibility and complementarity) from the
  scaled-$\beta$ guarantee achieving literal $\le \varepsilon$ on all three KKT residuals; joint
  non-vacuity witnesses for both theorems live in `ComplexityWitness.lean`. See
  `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

section MainTheorem3

universe u v

/-- **Parametric Theorem 1 (Scaled Penalty Schedule)**: under `ScoreSmoothBounded`,
`ConstraintSmoothBounded`, `EstimatorVarianceBound`, a feasible initialization $w^0$
(`h k w₀ ≤ 0`), and Jacobian regularity along iterations `1, ..., T`, running `penaltyRun` with
`paperBeta`, `paperTheta`, `paperGamma`, `paperEta`, and `paperIterations` guarantees expected
stationarity $\le \varepsilon$, expected feasibility
$\le (\sqrt{2 (G_F^2 + \varepsilon^2)}\, m / c_\beta)\, \varepsilon$, and both expected
complementarity residuals $\le (2 m (G_F^2 + \varepsilon^2) / (c_\beta \delta))\, \varepsilon$,
in at most $C \max(1, \varepsilon^{-1})^7 \max(1, \delta^{-1})^3 + 1$ iterations. -/
theorem penaltyRun_scaled_kkt_complexity {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀) (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ δ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε : ℝ}
    (hτ : 0 ≤ τ) (hcβ : 0 < c_β) (hε : 0 < ε) (hδ : 0 < δ)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    {w₀ : W} (hw₀ : ∀ k : Fin m, h k w₀ ≤ 0)
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hinit_w : ∀ ω₀, (init ω₀).w = w₀)
    (hinit_v2 : ∀ ω₀, (init ω₀).v₂ = 0)
    (hinit_u : ∀ ω₀ k, (init ω₀).u k = h k w₀)
    (hinit_u₁ : ∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g)
    (hinit_u₂ : ∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g)
    (hinit_m : MeasurablePenaltyIter init)
    (hinit_v1 : Integrable (fun ω₀ ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀)) μ₀)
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
    (hbdd_g₁ : ∀ i w ξ, gHat₁ i w ξ ∈ Set.Icc c_g C_g)
    (hbdd_g₂ : ∀ i w ξ, gHat₂ i w ξ ∈ Set.Icc c_g C_g)
    (hjac :
      let β := paperBeta c_β ε δ
      let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
      let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
      let η := paperEta n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
      let initVarF := ∫ ω₀, gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) ∂μ₀
      let T := paperIterations n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF
      ∀ (t : Fin T) (ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1)),
        let w := (penaltyRun (b₀ := b₀) (bc := bc)
          τ β γ γ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init (t.1 + 1) ω).w
        δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
          ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) :
    let β := paperBeta c_β ε δ
    let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
    let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
    let η := paperEta n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
    let initVarF := ∫ ω₀, gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) ∂μ₀
    let T := paperIterations n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF
    let C := paperScaledComplexityConst n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β initVarF
    let P_out := (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
      (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) T)
    let wOut : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T → W := fun q ↦
      (penaltyRun (b₀ := b₀) (bc := bc) τ β γ γ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
        init (q.1.1 + 1) (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)).w
    let lam : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T → Fin m → ℝ :=
      fun q ↦ penaltyMultiplier β h (wOut q)
    let G_F : ℝ := 2 * (τ / c_g) * L_g
    0 < T ∧
    (T : ℝ) ≤ C * (max 1 ε⁻¹) ^ 7 * (max 1 δ⁻¹) ^ 3 + 1 ∧
    (∀ q k, 0 ≤ lam q k) ∧
    Integrable (fun q ↦ ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
      jacobianLinComb gradH (wOut q) (lam q)‖) P_out ∧
    Integrable (fun q ↦ ‖posPartVec (fun k ↦ h k (wOut q))‖) P_out ∧
    Integrable (fun q ↦ ∑ k : Fin m, lam q k * max (h k (wOut q)) 0) P_out ∧
    Integrable (fun q ↦ ∑ k : Fin m, |lam q k * h k (wOut q)|) P_out ∧
    ∫ q, ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
        jacobianLinComb gradH (wOut q) (lam q)‖ ∂P_out ≤ ε ∧
    ∫ q, ‖posPartVec (fun k ↦ h k (wOut q))‖ ∂P_out ≤
      (√(2 * (G_F ^ 2 + ε ^ 2)) * (m : ℝ) / c_β) * ε ∧
    ∫ q, (∑ k : Fin m, lam q k * max (h k (wOut q)) 0) ∂P_out ≤
      (2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / (c_β * δ)) * ε ∧
    ∫ q, (∑ k : Fin m, |lam q k * h k (wOut q)|) ∂P_out ≤
      (2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / (c_β * δ)) * ε := by
  intro β θ γ η initVarF T C P_out wOut lam G_F
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb₀1) hb₀n
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hbc1) hbcm
  rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp hregG with
    ⟨hL_g, hc_g, _, _, _, hsmG₁, _, _, _⟩
  rcases (constraintSmoothBounded_def _ _ _ _ _).mp hregH with ⟨hL_h, hC_h, _, hsmH, _⟩
  have hL_dg : 0 ≤ L_dg := (hsmG₁ ⟨0, hn₀⟩).nonneg
  have hL_dh : 0 ≤ L_dh := (hsmH ⟨0, hm⟩).nonneg
  rcases (estimatorVarianceBound_iff).mp (hest₁ ⟨0, hn₀⟩) with ⟨hσ_g, hσ_dg, hb₁, _⟩
  rcases (estimatorVarianceBound_iff).mp (hest₂ ⟨0, hn₀⟩) with ⟨_, _, hb₂, _⟩
  rcases (estimatorVarianceBound_iff).mp (hestH ⟨0, hm⟩) with ⟨hσ_h, hσ_dh, hbk, _⟩
  have hinit_nn : 0 ≤ initVarF :=
    integral_nonneg fun ω₀ ↦ gradVarF_nonneg τ g₁ g₂ gradG₁ gradG₂ (init ω₀)
  have hβ0 : 0 < β := paperBeta_pos hcβ hε hδ
  have hθ0 : 0 < θ := paperTheta_pos hb₀1 hbc1 hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ hε hδ
  have hθ3 : θ ≤ 1 / 3 := paperTheta_le_third b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
  have hγ0 : 0 < γ := paperGamma_pos hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk τ L_g c_g L_h C_h σ_g σ_dg σ_h
    σ_dh c_β ε δ hε hδ
  have hγ5 : γ ≤ 1 / 5 := paperGamma_le_fifth n₀ b₀ m bc b₁ b₂ b_k
    τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  have hη0 : 0 < η := paperEta_pos hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk hτ hc_g hL_g hL_dg hL_h hL_dh
    hC_h hσ_dg hσ_dh hcβ hε hδ
  have hT_pos : 0 < T := paperIterations_pos n₀ b₀ m bc b₁ b₂ b_k
    τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF
  have hγ₁_θ : γ ≤ 5 * (n₀ : ℝ) * θ / (3 * (b₀ : ℝ)) :=
    paperGamma_le_theta_n0 n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  have hγ₂_θ : γ ≤ 5 * (m : ℝ) * θ / (3 * (bc : ℝ)) :=
    paperGamma_le_theta_m n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  obtain ⟨hη_L, hη_F, hη_H, hη_g, hη_h⟩ :=
    paperEta_admissible (n₀ := n₀) (m := m) (σ_g := σ_g) (σ_h := σ_h) hb₀1 hbc1 hb₁ hb₂ hbk
      hτ hc_g hL_g hL_dg hL_h hL_dh hC_h hσ_dg hσ_dh hcβ hε hδ
  obtain ⟨hinit_int, hinit_le⟩ := integral_lyapunovValue_feasible_init_le (b₀ := b₀) (bc := bc)
    (θ := θ) (σ_dg := σ_dg) (σ_dh := σ_dh)
    hn₀ hb₀1 hm hτ hβ0.le hη0.le hγ0 hγ0 hregG hregH hw₀ hinit_w hinit_v2 hinit_u hinit_u₁
    hinit_u₂ hinit_m hinit_v1
  have hη_le_θ : η ≤ θ := paperEta_le_theta τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  have hη_le_γ : η ≤ γ := paperEta_le_gamma τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
  have hY0_le_I₀ :
      ∫ ω₀, lyapunovValue b₀ bc τ β γ γ θ η L_g c_g L_h σ_dg σ_dh
        g₁ g₂ gradG₁ gradG₂ h gradH (init ω₀) ∂μ₀ +
      max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) ≤
        paperInitLyapBound n₀ b₀ τ L_g c_g C_g σ_dg initVarF := by
    have hη_θ_div : η / θ ≤ 1 := (div_le_one hθ0).mpr hη_le_θ
    have hη_γ_div : η / γ ≤ 1 := (div_le_one hγ0).mpr hη_le_γ
    have hterm1 : (4 * η / θ) * initVarF ≤ 4 * initVarF := by
      have hrew : 4 * η / θ = 4 * (η / θ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by linarith only [hη_θ_div]) hinit_nn
    have hterm2 : (320 * (η / (γ * (b₀ : ℝ))) * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 *
          (n₀ : ℝ)) * (C_g - c_g) ^ 2 ≤
        (320 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (n₀ : ℝ) / (b₀ : ℝ)) *
          (C_g - c_g) ^ 2 := by
      have hb₀R : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr hb₀1
      have hrew : 320 * (η / (γ * (b₀ : ℝ))) * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 *
            (n₀ : ℝ) =
          (η / γ) * (320 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (n₀ : ℝ) / (b₀ : ℝ)) := by
        ring
      rw [hrew, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hη_γ_div
    have hinit_le' :
        ∫ ω₀, lyapunovValue b₀ bc τ β γ γ θ η L_g c_g L_h σ_dg σ_dh
          g₁ g₂ gradG₁ gradG₂ h gradH (init ω₀) ∂μ₀ +
        max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) ≤
          2 * max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) +
            (4 * η / θ) * initVarF +
            (320 * (η / (γ * (b₀ : ℝ))) * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 *
              (n₀ : ℝ)) * (C_g - c_g) ^ 2 := hinit_le
    rw [paperInitLyapBound_def]
    linarith only [hinit_le', hterm1, hterm2]
  have hinit_term : (24 / (η * (T : ℝ))) *
      (∫ ω₀, lyapunovValue b₀ bc τ β γ γ θ η L_g c_g L_h σ_dg σ_dh
          g₁ g₂ gradG₁ gradG₂ h gradH (init ω₀) ∂μ₀ +
        max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|)) ≤ ε ^ 2 / 30 := by
    let I₀ := paperInitLyapBound n₀ b₀ τ L_g c_g C_g σ_dg initVarF
    have hT_ceil : 720 * I₀ / (η * ε ^ 2) ≤ (T : ℝ) := by
      have hc_nat : Nat.ceil (720 * I₀ / (η * ε ^ 2)) ≤ T := by
        dsimp only [T]
        rw [paperIterations_def]
        exact le_max_right 1 _
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hc_nat)
    have hT_R : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hI_div : 24 * I₀ / (η * (T : ℝ)) ≤ ε ^ 2 / 30 := by
      have h720 : 720 * I₀ ≤ (T : ℝ) * (η * ε ^ 2) := (div_le_iff₀ (by positivity)).mp hT_ceil
      rw [div_le_iff₀ (by positivity)]
      linarith only [h720]
    calc (24 / (η * (T : ℝ))) *
          (∫ ω₀, lyapunovValue b₀ bc τ β γ γ θ η L_g c_g L_h σ_dg σ_dh
              g₁ g₂ gradG₁ gradG₂ h gradH (init ω₀) ∂μ₀ +
            max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|))
        ≤ (24 / (η * (T : ℝ))) * I₀ := mul_le_mul_of_nonneg_left hY0_le_I₀ (by positivity)
      _ = 24 * I₀ / (η * (T : ℝ)) := by ring
      _ ≤ ε ^ 2 / 30 := hI_div
  have hnoise_term := paperNoise_le (n₀ := n₀) (m := m)
    (τ := τ) (c_g := c_g) (C_h := C_h) (σ_g := σ_g) (σ_h := σ_h)
    hb₀1 hbc1 hb₁ hb₂ hbk hL_g hL_h hσ_dg hσ_dh hcβ hε hδ
  have hR_bound : (24 / (η * (T : ℝ))) *
        (∫ ω₀, lyapunovValue b₀ bc τ β γ γ θ η L_g c_g L_h σ_dg σ_dh
            g₁ g₂ gradG₁ gradG₂ h gradH (init ω₀) ∂μ₀ +
          max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|)) +
      (768 * θ * (τ / c_g) ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) +
        15360 * γ * σ_g ^ 2 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 / (Nat.min b₁ b₂ : ℝ) +
        192 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) +
        3840 * γ * β ^ 2 * σ_h ^ 2 * (σ_dh + L_h) ^ 2 / (b_k : ℝ)) ≤ ε ^ 2 / 6 := by
    linarith only [hinit_term, hnoise_term]
  have hkkt := penaltyRun_kkt_convergence hT_pos hb₀1 hb₀n hbc1 hbcm hτ hβ0 hδ hθ0 hθ3
    hγ0 hγ5 hγ0 hγ5 hη0 hregG hregH hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh
    hinit_u₁ hinit_u₂ hbdd_g₁ hbdd_g₂ hinit_m hinit_int hγ₁_θ hγ₂_θ hη_L hη_F hη_H hη_g hη_h
    hR_bound hjac
  rcases hkkt with ⟨hlam_nn, hi_stat, hi_pos, hi_comp1, hi_comp2, hstat, hpos, hcomp1, hcomp2⟩
  have hT_bound := paperIterations_le (C_g := C_g) (σ_g := σ_g) (σ_h := σ_h)
    hb₀1 hb₀n hbc1 hbcm hb₁ hb₂ hbk hτ hc_g hL_g hL_dg
    hL_h hL_dh hC_h hσ_dg hσ_dh hinit_nn hcβ hε hδ
  refine ⟨hT_pos, hT_bound, hlam_nn, hi_stat, hi_pos, hi_comp1, hi_comp2, ?_, ?_, ?_, ?_⟩
  · have h6 : √(6 * (ε ^ 2 / 6)) = ε := by
      have h6_eq : 6 * (ε ^ 2 / 6) = ε ^ 2 := by ring
      rw [h6_eq, Real.sqrt_sq hε.le]
    exact hstat.trans_eq h6
  · have hfeas_eq :
        √(2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2) * (G_F ^ 2 + 6 * (ε ^ 2 / 6))) =
          (√(2 * (G_F ^ 2 + ε ^ 2)) * (m : ℝ) / c_β) * ε := by
      have hrew : 2 * (m : ℝ) ^ 2 / (β ^ 2 * δ ^ 2) * (G_F ^ 2 + 6 * (ε ^ 2 / 6)) =
          2 * (G_F ^ 2 + ε ^ 2) * ((m : ℝ) / c_β * ε) ^ 2 := by
        dsimp only [β]
        rw [paperBeta_def]
        field_simp
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring
    exact hpos.trans_eq hfeas_eq
  · have hcomp_eq :
        (2 * (m : ℝ) / (β * δ ^ 2)) * (G_F ^ 2 + 6 * (ε ^ 2 / 6)) =
          (2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / (c_β * δ)) * ε := by
      dsimp only [β]
      rw [paperBeta_def]
      field_simp
    exact hcomp1.trans_eq hcomp_eq
  · have hcomp_eq :
        (2 * (m : ℝ) / (β * δ ^ 2)) * (G_F ^ 2 + 6 * (ε ^ 2 / 6)) =
          (2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / (c_β * δ)) * ε := by
      dsimp only [β]
      rw [paperBeta_def]
      field_simp
    exact hcomp2.trans_eq hcomp_eq

/-- **Theorem 1**: with the paper's exact penalty $\beta = 1 / (\varepsilon
\delta)$ (`c_β = 1`) and `0 < ε ≤ 1`, `0 < δ ≤ 1`, `penaltyRun` finds an expected
$O(\varepsilon)$-KKT solution (with explicit problem-constant factors on feasibility and
complementarity and $\le \varepsilon$ on stationarity) in at most
$C \varepsilon^{-7} \delta^{-3} + 1$ iterations. -/
theorem theorem3_retention_penalty_complexity {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀) (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ δ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh ε : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    {w₀ : W} (hw₀ : ∀ k : Fin m, h k w₀ ≤ 0)
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hinit_w : ∀ ω₀, (init ω₀).w = w₀)
    (hinit_v2 : ∀ ω₀, (init ω₀).v₂ = 0)
    (hinit_u : ∀ ω₀ k, (init ω₀).u k = h k w₀)
    (hinit_u₁ : ∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g)
    (hinit_u₂ : ∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g)
    (hinit_m : MeasurablePenaltyIter init)
    (hinit_v1 : Integrable (fun ω₀ ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀)) μ₀)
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
    (hbdd_g₁ : ∀ i w ξ, gHat₁ i w ξ ∈ Set.Icc c_g C_g)
    (hbdd_g₂ : ∀ i w ξ, gHat₂ i w ξ ∈ Set.Icc c_g C_g)
    (hjac :
      let β := paperBeta 1 ε δ
      let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh 1 ε δ
      let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 ε δ
      let η := paperEta n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ
      let initVarF := ∫ ω₀, gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) ∂μ₀
      let T := paperIterations n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ initVarF
      ∀ (t : Fin T) (ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1)),
        let w := (penaltyRun (b₀ := b₀) (bc := bc)
          τ β γ γ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init (t.1 + 1) ω).w
        δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
          ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) :
    let β := paperBeta 1 ε δ
    let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh 1 ε δ
    let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 ε δ
    let η := paperEta n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ
    let initVarF := ∫ ω₀, gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) ∂μ₀
    let T := paperIterations n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ initVarF
    let C := paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF
    let P_out := (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
      (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) T)
    let wOut : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T → W := fun q ↦
      (penaltyRun (b₀ := b₀) (bc := bc) τ β γ γ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
        init (q.1.1 + 1) (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)).w
    let G_F : ℝ := 2 * (τ / c_g) * L_g
    0 < T ∧
    (T : ℝ) ≤ C * ε⁻¹ ^ 7 * δ⁻¹ ^ 3 + 1 ∧
    (∀ q k, 0 ≤ penaltyMultiplier β h (wOut q) k) ∧
    Integrable (fun q ↦ ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
      jacobianLinComb gradH (wOut q) (penaltyMultiplier β h (wOut q))‖) P_out ∧
    Integrable (fun q ↦ ‖posPartVec (fun k ↦ h k (wOut q))‖) P_out ∧
    Integrable (fun q ↦ ∑ k : Fin m,
      penaltyMultiplier β h (wOut q) k * max (h k (wOut q)) 0) P_out ∧
    Integrable (fun q ↦ ∑ k : Fin m, |penaltyMultiplier β h (wOut q) k * h k (wOut q)|) P_out ∧
    ∫ q, ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
        jacobianLinComb gradH (wOut q) (penaltyMultiplier β h (wOut q))‖ ∂P_out ≤ ε ∧
    ∫ q, ‖posPartVec (fun k ↦ h k (wOut q))‖ ∂P_out ≤
      √(2 * (G_F ^ 2 + ε ^ 2)) * (m : ℝ) * ε ∧
    ∫ q, (∑ k : Fin m, penaltyMultiplier β h (wOut q) k * max (h k (wOut q)) 0) ∂P_out ≤
      (2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / δ) * ε ∧
    ∫ q, (∑ k : Fin m, |penaltyMultiplier β h (wOut q) k * h k (wOut q)|) ∂P_out ≤
      (2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / δ) * ε := by
  have hgen := penaltyRun_scaled_kkt_complexity hb₀1 hb₀n hbc1 hbcm hτ one_pos hε hδ
    hw₀ hinit_w hinit_v2 hinit_u hinit_u₁ hinit_u₂ hinit_m hinit_v1 hregG hregH
    hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh hbdd_g₁ hbdd_g₂ hjac
  have hMε : max 1 ε⁻¹ = ε⁻¹ := max_eq_right ((one_le_inv₀ hε).mpr hε1)
  have hMδ : max 1 δ⁻¹ = δ⁻¹ := max_eq_right ((one_le_inv₀ hδ).mpr hδ1)
  simpa only [paperComplexityConst_def, hMε, hMδ, div_one, one_mul] using hgen

/-- **Strong Unit-Constant Theorem 1 (`c_β = paperUnitBetaScale m τ L_g c_g δ`)**: when
`0 < ε ≤ 1` and `0 < δ ≤ 1`, scaling $\beta = c_\beta / (\varepsilon \delta)$ achieves literal
$\le \varepsilon$ bounds for all three expected KKT residuals (stationarity, feasibility, and both
complementarity forms) with iteration count $T \le C_{\mathrm{unit}} \varepsilon^{-7} \delta^{-6}
+ 1$, where $C_{\mathrm{unit}}$ is independent of $\varepsilon$ and $\delta$. -/
theorem theorem3_unit_kkt_of_scaled_beta {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀) (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ δ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh ε : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    {w₀ : W} (hw₀ : ∀ k : Fin m, h k w₀ ≤ 0)
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hinit_w : ∀ ω₀, (init ω₀).w = w₀)
    (hinit_v2 : ∀ ω₀, (init ω₀).v₂ = 0)
    (hinit_u : ∀ ω₀ k, (init ω₀).u k = h k w₀)
    (hinit_u₁ : ∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g)
    (hinit_u₂ : ∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g)
    (hinit_m : MeasurablePenaltyIter init)
    (hinit_v1 : Integrable (fun ω₀ ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀)) μ₀)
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
    (hbdd_g₁ : ∀ i w ξ, gHat₁ i w ξ ∈ Set.Icc c_g C_g)
    (hbdd_g₂ : ∀ i w ξ, gHat₂ i w ξ ∈ Set.Icc c_g C_g)
    (hjac :
      let c_β := paperUnitBetaScale m τ L_g c_g δ
      let β := paperBeta c_β ε δ
      let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
      let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
      let η := paperEta n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
      let initVarF := ∫ ω₀, gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) ∂μ₀
      let T := paperIterations n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF
      ∀ (t : Fin T) (ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1)),
        let w := (penaltyRun (b₀ := b₀) (bc := bc)
          τ β γ γ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init (t.1 + 1) ω).w
        δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
          ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) :
    let c_β := paperUnitBetaScale m τ L_g c_g δ
    let β := paperBeta c_β ε δ
    let θ := paperTheta b₀ b₁ b₂ bc b_k τ L_g c_g L_h C_h σ_dg σ_dh c_β ε δ
    let γ := paperGamma n₀ b₀ m bc b₁ b₂ b_k τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh c_β ε δ
    let η := paperEta n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ
    let initVarF := ∫ ω₀, gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) ∂μ₀
    let T := paperIterations n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β ε δ initVarF
    let C_unit := paperUnitComplexityConst n₀ b₀ m bc b₁ b₂ b_k
      τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF
    let P_out := (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
      (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) T)
    let wOut (q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T) : W :=
      (penaltyRun (b₀ := b₀) (bc := bc) τ β γ γ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
        init (q.1.1 + 1) (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)).w
    let lam (q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T) : Fin m → ℝ :=
      penaltyMultiplier β h (wOut q)
    0 < T ∧
    (T : ℝ) ≤ C_unit * ε⁻¹ ^ 7 * δ⁻¹ ^ 6 + 1 ∧
    (∀ q k, 0 ≤ lam q k) ∧
    Integrable (fun q ↦ ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
      jacobianLinComb gradH (wOut q) (lam q)‖) P_out ∧
    Integrable (fun q ↦ ‖posPartVec (fun k ↦ h k (wOut q))‖) P_out ∧
    Integrable (fun q ↦ ∑ k : Fin m, lam q k * max (h k (wOut q)) 0) P_out ∧
    Integrable (fun q ↦ ∑ k : Fin m, |lam q k * h k (wOut q)|) P_out ∧
    ∫ q, ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wOut q) +
        jacobianLinComb gradH (wOut q) (lam q)‖ ∂P_out ≤ ε ∧
    ∫ q, ‖posPartVec (fun k ↦ h k (wOut q))‖ ∂P_out ≤ ε ∧
    ∫ q, (∑ k : Fin m, lam q k * max (h k (wOut q)) 0) ∂P_out ≤ ε ∧
    ∫ q, (∑ k : Fin m, |lam q k * h k (wOut q)|) ∂P_out ≤ ε := by
  intro c_β β θ γ η initVarF T C_unit P_out wOut lam
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb₀1) hb₀n
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hbc1) hbcm
  rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp hregG with
    ⟨hL_g, hc_g, _, _, _, hsmG₁, _, _, _⟩
  rcases (constraintSmoothBounded_def _ _ _ _ _).mp hregH with ⟨hL_h, hC_h, _, hsmH, _⟩
  have hL_dg : 0 ≤ L_dg := (hsmG₁ ⟨0, hn₀⟩).nonneg
  have hL_dh : 0 ≤ L_dh := (hsmH ⟨0, hm⟩).nonneg
  rcases (estimatorVarianceBound_iff).mp (hest₁ ⟨0, hn₀⟩) with ⟨hσ_g, hσ_dg, hb₁, _⟩
  rcases (estimatorVarianceBound_iff).mp (hest₂ ⟨0, hn₀⟩) with ⟨_, _, hb₂, _⟩
  rcases (estimatorVarianceBound_iff).mp (hestH ⟨0, hm⟩) with ⟨hσ_h, hσ_dh, hbk, _⟩
  have hinit_nn : 0 ≤ initVarF :=
    integral_nonneg fun ω₀ ↦ gradVarF_nonneg τ g₁ g₂ gradG₁ gradG₂ (init ω₀)
  have hcβ1 : 1 ≤ c_β := one_le_paperUnitBetaScale m τ L_g c_g δ
  have hcβ0 : 0 < c_β := lt_of_lt_of_le zero_lt_one hcβ1
  have hgen := penaltyRun_scaled_kkt_complexity hb₀1 hb₀n hbc1 hbcm hτ hcβ0 hε hδ
    hw₀ hinit_w hinit_v2 hinit_u hinit_u₁ hinit_u₂ hinit_m hinit_v1 hregG hregH
    hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh hbdd_g₁ hbdd_g₂ hjac
  rcases hgen with ⟨hT0, hT_le, hlam, hi_stat, hi_pos, hi_c1, hi_c2, hstat, hpos, hc1, hc2⟩
  set G_F := 2 * (τ / c_g) * L_g
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hcomp_bound : (2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / (c_β * δ)) * ε ≤ ε := by
    have hc3 : 2 * (m : ℝ) * (G_F ^ 2 + 1) / δ ≤ c_β :=
      comp_le_paperUnitBetaScale m τ L_g c_g δ
    have hnum : 2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) ≤ 2 * (m : ℝ) * (G_F ^ 2 + 1) := by
      have hm0 : 0 ≤ 2 * (m : ℝ) := by positivity
      nlinarith
    have h_c_le : 2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / δ ≤ c_β :=
      (div_le_div_of_nonneg_right hnum hδ.le).trans hc3
    have hfac : 2 * (m : ℝ) * (G_F ^ 2 + ε ^ 2) / (c_β * δ) ≤ 1 := by
      rw [← div_div]
      exact (div_le_one hδ).mpr
        (by rw [div_le_iff₀ hcβ0]; linarith only [(div_le_iff₀ hδ).mp h_c_le])
    exact mul_le_of_le_one_left hε.le hfac
  refine ⟨hT0, ?_, hlam, hi_stat, hi_pos, hi_c1, hi_c2, hstat, ?_, hc1.trans hcomp_bound,
    hc2.trans hcomp_bound⟩
  · have hMε : max 1 ε⁻¹ = ε⁻¹ := max_eq_right ((one_le_inv₀ hε).mpr hε1)
    have hMδ : max 1 δ⁻¹ = δ⁻¹ := max_eq_right ((one_le_inv₀ hδ).mpr hδ1)
    rw [hMε, hMδ] at hT_le
    set K_β := max 1 (max (√(2 * (G_F ^ 2 + 1)) * (m : ℝ)) (2 * (m : ℝ) * (G_F ^ 2 + 1)))
    have hcβ_le : c_β ≤ K_β * δ⁻¹ := paperUnitBetaScale_le m τ L_g c_g hδ hδ1
    have hcβ3 : c_β ^ 3 ≤ K_β ^ 3 * δ⁻¹ ^ 3 := by
      have := pow_le_pow_left₀ hcβ0.le hcβ_le 3
      rwa [mul_pow] at this
    have hC_cube := paperScaledComplexityConst_le_mul_cube (n₀ := n₀) (m := m)
      (C_g := C_g) (σ_g := σ_g) (σ_h := σ_h)
      hb₀1 hbc1 hb₁ hb₂ hbk hτ hc_g hL_g hL_dg hL_h hL_dh hC_h hσ_dg hσ_dh
      hinit_nn hcβ1
    have hC1_nn : 0 ≤ paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF :=
      paperComplexityConst_nonneg hb₀1 hbc1 hb₁ hb₂ hbk hτ hc_g hL_g hL_dg hL_h hL_dh hC_h
        hσ_dg hσ_dh hinit_nn
    calc (T : ℝ)
        ≤ paperScaledComplexityConst n₀ b₀ m bc b₁ b₂ b_k
              τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh c_β initVarF *
            ε⁻¹ ^ 7 * δ⁻¹ ^ 3 + 1 := hT_le
      _ ≤ (paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
              τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF * c_β ^ 3) *
            ε⁻¹ ^ 7 * δ⁻¹ ^ 3 + 1 := by
          gcongr
      _ ≤ (paperComplexityConst n₀ b₀ m bc b₁ b₂ b_k
              τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh initVarF *
            (K_β ^ 3 * δ⁻¹ ^ 3)) * ε⁻¹ ^ 7 * δ⁻¹ ^ 3 + 1 := by
          gcongr
      _ = C_unit * ε⁻¹ ^ 7 * δ⁻¹ ^ 6 + 1 := by
          dsimp only [C_unit]
          rw [paperUnitComplexityConst_def]
          ring
  · have hsq_le : √(2 * (G_F ^ 2 + ε ^ 2)) ≤ √(2 * (G_F ^ 2 + 1)) :=
      Real.sqrt_le_sqrt (by linarith only [hε2])
    have h_m_le : √(2 * (G_F ^ 2 + ε ^ 2)) * (m : ℝ) ≤ c_β := by
      have hc2 : √(2 * (G_F ^ 2 + 1)) * (m : ℝ) ≤ c_β :=
        sqrt_le_paperUnitBetaScale m τ L_g c_g δ
      exact (mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _)).trans hc2
    have hfac : √(2 * (G_F ^ 2 + ε ^ 2)) * (m : ℝ) / c_β ≤ 1 :=
      (div_le_one hcβ0).mpr h_m_le
    exact hpos.trans (mul_le_of_le_one_left hε.le hfac)

end MainTheorem3

end Papers.arxiv_2410_03955
