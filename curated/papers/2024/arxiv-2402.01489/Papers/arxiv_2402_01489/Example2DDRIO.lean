module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_01489.Example2D
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Distributionally Robust Inverse Optimization in the Two-Dimensional Example

This module formalizes the Wasserstein distributionally robust sub-optimality loss
$\ell_{\mathrm{DR\text{-}S}}$ and proves via Kantorovich–Rubinstein duality that $\theta_u$
remains an optimal (and, for mixed samples, unique optimal) solution to $\mathbf{DRIO}$ in the
two-dimensional motivating example, both for expected loss and for general normalized nonnegative
risk functionals.

## Main declarations

* `Papers.arxiv_2402_01489.drioSubOptLoss`, `drioSubOptLoss_def`: $p$-Wasserstein
  distributionally robust sub-optimality loss.
* `Papers.arxiv_2402_01489.example2DEmpiricalMeasure`, `example2DEmpiricalMeasure_def`,
  `isProbabilityMeasure_example2DEmpiricalMeasure`: empirical sample probability measure on
  $\mathbb{R}^2$.
* `Papers.arxiv_2402_01489.example2D_subOptLoss_lipschitzWith` and
  `example2D_drioSubOptLoss_eq`: $1$-Lipschitzness of the sub-optimality loss and exact evaluation
  $\ell_{\mathrm{DR\text{-}S}}(\theta) = \mathbb{E}_{\hat{\mathbb{P}}}[\ell_{\mathrm{S}}] + r$.
* `Papers.arxiv_2402_01489.example2D_drio_optimal` and `example2D_drio_optimal_empirical`:
  optimality (and uniqueness for mixed samples) of $\theta_u$ under Wasserstein distributionally
  robust IO.
* `Papers.arxiv_2402_01489.drioRiskSubOptLoss`, `drioRiskSubOptLoss_def`, and
  `example2D_drio_optimal_general_risk`: extension to arbitrary normalized nonnegative risk
  functionals $\rho^{\mathbb{Q}}$ over Wasserstein balls supported on $\{(0, 1), (u, 0)\}$.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`):

* Section 2.3 (`subsec:risk_averse_pipeline`): Remark on distributionally robust IO.
* Appendix A.3 (`sec:alter_robust`): distributionally robust sub-optimality loss
  (`eq:dro_io_loss`) and Lemma `lemma:2d_exp_drio_asy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_01489

/-! ### Distributionally Robust Inverse Optimization (`eq:dro_io_loss`, `lemma:2d_exp_drio_asy`) -/

/-- The Wasserstein distributionally robust sub-optimality loss
$\ell_{\mathrm{DR\text{-}S}}(\theta) = \sup_{\mathbb{Q} \in \mathfrak{B}^p_r(\hat{\mathbb{P}})}
\mathbb{E}_{\mathbb{Q}}[\ell_{\mathrm{S}}(\hat{x}, \mathcal{X}^{\mathrm{OPT}}(\theta, u))]$
over probability measures with finite $p$-th moment within $p$-Wasserstein radius $r \ge 0$ of
$\hat{\mathbb{P}}$. -/
def drioSubOptLoss (P : ForwardProblem 2 (EuclideanSpace ℝ (Fin 2)) Unit)
    (pHat : Measure (EuclideanSpace ℝ (Fin 2))) (p : ℝ≥0∞) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun Q : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ∫ x, P.subOptLoss θ () x ∂Q) ''
    {Q | IsProbabilityMeasure Q ∧ TauCeti.HasFiniteMoment p Q ∧
      TauCeti.wassersteinEDist p Q pHat ≤ ENNReal.ofReal r})

lemma drioSubOptLoss_def (P : ForwardProblem 2 (EuclideanSpace ℝ (Fin 2)) Unit)
    (pHat : Measure (EuclideanSpace ℝ (Fin 2))) (p : ℝ≥0∞) (r : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    drioSubOptLoss P pHat p r θ =
      sSup ((fun Q : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ∫ x, P.subOptLoss θ () x ∂Q) ''
        {Q | IsProbabilityMeasure Q ∧ TauCeti.HasFiniteMoment p Q ∧
          TauCeti.wassersteinEDist p Q pHat ≤ ENNReal.ofReal r}) := rfl

/-- The empirical probability measure $\frac{1}{N} \sum_{k=1}^N \delta_{\hat{x}_k}$ on
$\mathbb{R}^2$ associated with a finite dataset of $N$ observed decisions. -/
def example2DEmpiricalMeasure {N : ℕ} (xHat : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ k : Fin N, Measure.dirac (xHat k)

lemma example2DEmpiricalMeasure_def {N : ℕ} (xHat : Fin N → EuclideanSpace ℝ (Fin 2)) :
    example2DEmpiricalMeasure xHat = ((N : ℝ≥0∞)⁻¹) • ∑ k : Fin N, Measure.dirac (xHat k) := rfl

/-- For $N \ge 1$, the empirical measure of $N$ observed decisions is a probability measure. -/
lemma isProbabilityMeasure_example2DEmpiricalMeasure {N : ℕ} (hN : 1 ≤ N)
    (xHat : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (example2DEmpiricalMeasure xHat) := by
  refine ⟨?_⟩
  rw [example2DEmpiricalMeasure_def, smul_apply, smul_eq_mul, sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)

/-- For $\theta \in \Theta$ and $u > 1$, the sub-optimality loss
$x \mapsto \ell_{\mathrm{S}}(x, \mathcal{X}^{\mathrm{OPT}}(\theta, u))$ is $1$-Lipschitz on
$\mathbb{R}^2$. -/
lemma example2D_subOptLoss_lipschitzWith {u : ℝ} (hu : 1 < u)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ example2DThetaSet) :
    LipschitzWith 1 (fun x ↦ (example2DProblem u).subOptLoss θ () x) := by
  rcases hθ with ⟨δ, hδ, rfl⟩
  have hθ_norm : ‖example2DTheta δ‖ = 1 := example2DTheta_norm δ
  obtain ⟨xMin, hxMin⟩ : ∃ xMin, xMin ∈ (example2DProblem u).optSet (example2DTheta δ) () := by
    by_cases hle : δ ≤ example2DDeltaU u
    · exact ⟨example2DX01, example2DX01_mem_optSet hu ⟨hδ.1, hle⟩⟩
    · exact ⟨example2DXu0 u, example2DXu0_mem_optSet hu ⟨(not_le.mp hle).le, hδ.2⟩⟩
  have hform : ∀ x, (example2DProblem u).subOptLoss (example2DTheta δ) () x =
      inner ℝ (example2DTheta δ) x - (example2DProblem u).obj (example2DTheta δ) xMin := by
    intro x
    rw [subOptLoss_eq_sub_of_mem_optSet _ hxMin, example2DProblem_obj_eq_inner]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, hform, Real.dist_eq, sub_sub_sub_cancel_right]
  rw [← inner_sub_right]
  calc
    |inner ℝ (example2DTheta δ) (x - y)| ≤ ‖example2DTheta δ‖ * ‖x - y‖ :=
      abs_real_inner_le_norm _ _
    _ = dist x y := by rw [hθ_norm, one_mul, dist_eq_norm]

private lemma hasFiniteMoment_one_of_le {X : Type*} [MeasurableSpace X] [EDist X]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) : TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_def] at hμ ⊢
  obtain ⟨x₀, hx₀⟩ := hμ
  exact ⟨x₀, hx₀.mono_exponent hp⟩

/-- Exact evaluation of the $p$-Wasserstein distributionally robust sub-optimality loss for any
$1 \le p \le \infty$, radius $r \ge 0$, and $\theta \in \Theta$:
$\ell_{\mathrm{DR\text{-}S}}(\theta) = \mathbb{E}_{\hat{\mathbb{P}}}[\ell_{\mathrm{S}}] + r$. -/
theorem example2D_drioSubOptLoss_eq {u : ℝ} (hu : 1 < u)
    {pHat : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure pHat]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpHat : TauCeti.HasFiniteMoment p pHat)
    {r : ℝ} (hr : 0 ≤ r) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ example2DThetaSet) :
    drioSubOptLoss (example2DProblem u) pHat p r θ =
      (∫ x, (example2DProblem u).subOptLoss θ () x ∂pHat) + r := by
  have hlip := example2D_subOptLoss_lipschitzWith hu hθ
  have hpHat1 : TauCeti.HasFiniteMoment 1 pHat := hasFiniteMoment_one_of_le hp hpHat
  have hint_pHat : Integrable (fun x ↦ (example2DProblem u).subOptLoss θ () x) pHat :=
    hpHat1.integrable_of_lipschitzWith hlip
  have hθ_norm : ‖θ‖ = 1 := by
    rcases hθ with ⟨δ, _, rfl⟩
    exact example2DTheta_norm δ
  have hub : ∀ Q ∈ {Q : Measure (EuclideanSpace ℝ (Fin 2)) |
      IsProbabilityMeasure Q ∧ TauCeti.HasFiniteMoment p Q ∧
        TauCeti.wassersteinEDist p Q pHat ≤ ENNReal.ofReal r},
      ∫ x, (example2DProblem u).subOptLoss θ () x ∂Q ≤
        (∫ x, (example2DProblem u).subOptLoss θ () x ∂pHat) + r := by
    rintro Q ⟨hQ_prob, hQ_mom, hW⟩
    have hQ1 : TauCeti.HasFiniteMoment 1 Q := hasFiniteMoment_one_of_le hp hQ_mom
    have hint_Q : Integrable (fun x ↦ (example2DProblem u).subOptLoss θ () x) Q :=
      hQ1.integrable_of_lipschitzWith hlip
    have hKR := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip hint_Q hint_pHat
    have hW1 : TauCeti.wassersteinEDist 1 Q pHat ≤ TauCeti.wassersteinEDist p Q pHat :=
      TauCeti.wassersteinEDist_mono_exponent hp Q pHat
    have hofReal : ENNReal.ofReal
        (∫ x, (example2DProblem u).subOptLoss θ () x ∂Q -
          ∫ x, (example2DProblem u).subOptLoss θ () x ∂pHat) ≤ ENNReal.ofReal r :=
      hKR.trans (hW1.trans hW)
    rw [ENNReal.ofReal_le_ofReal_iff hr] at hofReal
    linarith
  set T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + r • θ
  have hT_iso : Isometry T := fun x y ↦ by simp [T, edist_dist, dist_eq_norm]
  have hT_cont : Continuous T := hT_iso.continuous
  have hT_meas : Measurable T := hT_cont.measurable
  set QStar : Measure (EuclideanSpace ℝ (Fin 2)) := pHat.map T
  have hQStar_prob : IsProbabilityMeasure QStar :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have hQStar_mom : TauCeti.HasFiniteMoment p QStar :=
    hpHat.map (fun _ ↦ measurable_edist_right) hT_meas hT_iso.lipschitzWith
  have hQStar_W : TauCeti.wassersteinEDist p QStar pHat ≤ ENNReal.ofReal r := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist hT_meas.aemeasurable p).trans_eq ?_
    have hed : (fun x : EuclideanSpace ℝ (Fin 2) ↦ edist x (T x)) =
        fun _ ↦ ENNReal.ofReal r := by
      funext x
      rw [edist_dist, dist_eq_norm]
      have hsub : x - T x = -(r • θ) := by simp [T]
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hθ_norm, mul_one]
    rw [hed, eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero pHat)]
    simp [measure_univ]
  have hQStar_mem : QStar ∈ {Q : Measure (EuclideanSpace ℝ (Fin 2)) |
      IsProbabilityMeasure Q ∧ TauCeti.HasFiniteMoment p Q ∧
        TauCeti.wassersteinEDist p Q pHat ≤ ENNReal.ofReal r} :=
    ⟨hQStar_prob, hQStar_mom, hQStar_W⟩
  have hQStar_int : ∫ x, (example2DProblem u).subOptLoss θ () x ∂QStar =
      (∫ x, (example2DProblem u).subOptLoss θ () x ∂pHat) + r := by
    rw [integral_map hT_meas.aemeasurable hlip.continuous.aestronglyMeasurable]
    rcases hθ with ⟨δ, hδ, rfl⟩
    obtain ⟨xMin, hxMin⟩ : ∃ xMin, xMin ∈ (example2DProblem u).optSet (example2DTheta δ) () := by
      by_cases hle : δ ≤ example2DDeltaU u
      · exact ⟨example2DX01, example2DX01_mem_optSet hu ⟨hδ.1, hle⟩⟩
      · exact ⟨example2DXu0 u, example2DXu0_mem_optSet hu ⟨(not_le.mp hle).le, hδ.2⟩⟩
    have hshift : ∀ x, (example2DProblem u).subOptLoss (example2DTheta δ) () (T x) =
        (example2DProblem u).subOptLoss (example2DTheta δ) () x + r := by
      intro x
      rw [subOptLoss_eq_sub_of_mem_optSet _ hxMin, subOptLoss_eq_sub_of_mem_optSet _ hxMin]
      simp_rw [example2DProblem_obj_eq_inner]
      simp only [T, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        example2DTheta_norm, one_pow, mul_one]
      ring
    simp_rw [hshift]
    rw [integral_add hint_pHat (integrable_const r), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [drioSubOptLoss_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨QStar, hQStar_mem, rfl⟩⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hub Q hQ
  · refine le_csSup ?_ ⟨QStar, hQStar_mem, hQStar_int⟩
    refine ⟨(∫ x, (example2DProblem u).subOptLoss θ () x ∂pHat) + r, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact hub Q hQ

private lemma example2D_subOptLoss_nonneg_ae {u : ℝ} (hu : 1 < u)
    {pHat : Measure (EuclideanSpace ℝ (Fin 2))}
    (hsupp : ∀ᵐ x ∂pHat, x = example2DX01 ∨ x = example2DXu0 u)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ example2DThetaSet) :
    ∀ᵐ x ∂pHat, 0 ≤ (example2DProblem u).subOptLoss θ () x := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  filter_upwards [hsupp] with x hx
  rcases hx with rfl | rfl
  · exact example2D_subOptLoss_nonneg hθ (example2DX01_feasible hu.le)
  · exact example2D_subOptLoss_nonneg hθ (example2DXu0_feasible hu0.le)

/-- For any probability measure $\hat{\mathbb{P}}$ supported on $\{(0, 1), (u, 0)\}$, any
Wasserstein order $1 \le p \le \infty$, and any radius $r \ge 0$, $\theta_u$ is an optimal solution
to the distributionally robust inverse optimization problem $\mathbf{DRIO}$. When both $(0, 1)$
and $(u, 0)$ carry positive probability under $\hat{\mathbb{P}}$, $\theta_u$ is the unique
optimal solution in $\Theta$. -/
theorem example2D_drio_optimal {u : ℝ} (hu : 1 < u)
    {pHat : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure pHat]
    (hsupp : ∀ᵐ x ∂pHat, x = example2DX01 ∨ x = example2DXu0 u)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r) :
    (∀ θ ∈ example2DThetaSet,
      drioSubOptLoss (example2DProblem u) pHat p r (example2DThetaU u) ≤
        drioSubOptLoss (example2DProblem u) pHat p r θ) ∧
      (0 < pHat {example2DX01} → 0 < pHat {example2DXu0 u} →
        ∀ θ ∈ example2DThetaSet,
          drioSubOptLoss (example2DProblem u) pHat p r θ ≤
            drioSubOptLoss (example2DProblem u) pHat p r (example2DThetaU u) →
          θ = example2DThetaU u) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hpHat_mom : TauCeti.HasFiniteMoment p pHat := by
    classical
    refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := {example2DX01, example2DXu0 u})
      example2DX01 ?_
    filter_upwards [hsupp] with x hx
    simpa using hx
  have hpHat1 : TauCeti.HasFiniteMoment 1 pHat := hasFiniteMoment_one_of_le hp hpHat_mom
  have hθU_mem : example2DThetaU u ∈ example2DThetaSet := example2DThetaU_mem_example2DThetaSet hu0
  have hθU_val : drioSubOptLoss (example2DProblem u) pHat p r (example2DThetaU u) = r := by
    rw [example2D_drioSubOptLoss_eq hu hp hpHat_mom hr hθU_mem]
    have hae0 : (fun x ↦ (example2DProblem u).subOptLoss (example2DThetaU u) () x) =ᵐ[pHat] 0 := by
      filter_upwards [hsupp] with x hx
      rcases hx with rfl | rfl
      · exact example2D_subOptLoss_thetaU_x01 hu
      · exact example2D_subOptLoss_thetaU_xu0 hu
    simp [integral_congr_ae hae0]
  refine ⟨fun θ hθ ↦ ?_, fun hpos1 hpos2 θ hθ hle ↦ ?_⟩
  · rw [hθU_val, example2D_drioSubOptLoss_eq hu hp hpHat_mom hr hθ]
    linarith [integral_nonneg_of_ae (example2D_subOptLoss_nonneg_ae hu hsupp hθ)]
  · rw [hθU_val, example2D_drioSubOptLoss_eq hu hp hpHat_mom hr hθ] at hle
    have hint : Integrable (fun x ↦ (example2DProblem u).subOptLoss θ () x) pHat :=
      hpHat1.integrable_of_lipschitzWith (example2D_subOptLoss_lipschitzWith hu hθ)
    have hae_nonneg := example2D_subOptLoss_nonneg_ae hu hsupp hθ
    have hint_eq : ∫ x, (example2DProblem u).subOptLoss θ () x ∂pHat = 0 :=
      le_antisymm (by linarith) (integral_nonneg_of_ae hae_nonneg)
    have hae_zero : (fun x ↦ (example2DProblem u).subOptLoss θ () x) =ᵐ[pHat] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint).mp hint_eq
    have h01 : (example2DProblem u).subOptLoss θ () example2DX01 = 0 := by
      by_contra hne
      have hsub : {example2DX01} ⊆
          {x | (example2DProblem u).subOptLoss θ () x ≠ 0} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hne
      have h0 : pHat {example2DX01} = 0 := measure_mono_null hsub (ae_iff.mp hae_zero)
      exact hpos1.ne' h0
    have hu0' : (example2DProblem u).subOptLoss θ () (example2DXu0 u) = 0 := by
      by_contra hne
      have hsub : {example2DXu0 u} ⊆
          {x | (example2DProblem u).subOptLoss θ () x ≠ 0} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hne
      have h0 : pHat {example2DXu0 u} = 0 := measure_mono_null hsub (ae_iff.mp hae_zero)
      exact hpos2.ne' h0
    have hpair := (example2D_empiricalLoss_eq_zero_iff hu one_pos one_pos one_pos hθ).2
    refine hpair.mp ?_
    rw [h01, hu0']
    ring

/-- For any finite sample $\hat{x}_1, \dots, \hat{x}_N \in \{(0, 1), (u, 0)\}$ ($N \ge 1$),
$\theta_u$ minimizes the Wasserstein distributionally robust sub-optimality loss of the empirical
measure `example2DEmpiricalMeasure xHat`. -/
theorem example2D_drio_optimal_empirical {u : ℝ} (hu : 1 < u) {N : ℕ} (hN : 1 ≤ N)
    (xHat : Fin N → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ k, xHat k = example2DX01 ∨ xHat k = example2DXu0 u)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r) :
    ∀ θ ∈ example2DThetaSet,
      drioSubOptLoss (example2DProblem u) (example2DEmpiricalMeasure xHat) p r
          (example2DThetaU u) ≤
        drioSubOptLoss (example2DProblem u) (example2DEmpiricalMeasure xHat) p r θ := by
  let _ : IsProbabilityMeasure (example2DEmpiricalMeasure xHat) :=
    isProbabilityMeasure_example2DEmpiricalMeasure hN xHat
  have hsupp : ∀ᵐ x ∂(example2DEmpiricalMeasure xHat), x = example2DX01 ∨ x = example2DXu0 u := by
    rw [ae_iff, example2DEmpiricalMeasure_def, smul_apply, smul_eq_mul, sum_apply]
    have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) |
        ¬(x = example2DX01 ∨ x = example2DXu0 u)} :=
      ((measurableSet_singleton _).union (measurableSet_singleton _)).compl
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        Measure.dirac (xHat k) {x | ¬(x = example2DX01 ∨ x = example2DXu0 u)} = 0 := by
      intro k _
      rw [Measure.dirac_apply' _ hs]
      rcases hx k with hk | hk <;> simp [hk]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  exact (example2D_drio_optimal hu hsupp hp hr).1

/-- Distributionally robust sub-optimality loss with a general risk functional $\rho^{\mathbb{Q}}$
over probability measures supported on `supp` within the $p$-Wasserstein ball around
$\hat{\mathbb{P}}$. -/
def drioRiskSubOptLoss (P : ForwardProblem 2 (EuclideanSpace ℝ (Fin 2)) Unit)
    (pHat : Measure (EuclideanSpace ℝ (Fin 2))) (p : ℝ≥0∞) (r : ℝ)
    (supp : Set (EuclideanSpace ℝ (Fin 2)))
    (ρ : Measure (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun Q : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ρ Q (fun x ↦ P.subOptLoss θ () x)) ''
    {Q | IsProbabilityMeasure Q ∧ (∀ᵐ x ∂Q, x ∈ supp) ∧
      TauCeti.wassersteinEDist p Q pHat ≤ ENNReal.ofReal r})

lemma drioRiskSubOptLoss_def (P : ForwardProblem 2 (EuclideanSpace ℝ (Fin 2)) Unit)
    (pHat : Measure (EuclideanSpace ℝ (Fin 2))) (p : ℝ≥0∞) (r : ℝ)
    (supp : Set (EuclideanSpace ℝ (Fin 2)))
    (ρ : Measure (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    drioRiskSubOptLoss P pHat p r supp ρ θ =
      sSup ((fun Q : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ρ Q (fun x ↦ P.subOptLoss θ () x)) ''
        {Q | IsProbabilityMeasure Q ∧ (∀ᵐ x ∂Q, x ∈ supp) ∧
          TauCeti.wassersteinEDist p Q pHat ≤ ENNReal.ofReal r}) := rfl

/-- For any normalized nonnegative risk functional $\rho^{\mathbb{Q}}$ (e.g., expectation, VaR, or
CVaR) and any ambiguity set of probability measures supported on $\{(0, 1), (u, 0)\}$ around
$\hat{\mathbb{P}}$, $\theta_u$ achieves zero risk loss and minimizes `drioRiskSubOptLoss` over
$\Theta$. -/
theorem example2D_drio_optimal_general_risk {u : ℝ} (hu : 1 < u)
    {pHat : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure pHat]
    (hsupp : ∀ᵐ x ∂pHat, x ∈ ({example2DX01, example2DXu0 u} : Set (EuclideanSpace ℝ (Fin 2))))
    {p : ℝ≥0∞} {r : ℝ}
    (ρ : Measure (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ)
    (hρ_zero : ∀ Q f, IsProbabilityMeasure Q → (∀ᵐ x ∂Q, f x = 0) → ρ Q f = 0)
    (hρ_nonneg : ∀ Q f, IsProbabilityMeasure Q → (∀ᵐ x ∂Q, 0 ≤ f x) → 0 ≤ ρ Q f)
    (hρ_bdd : ∀ θ ∈ example2DThetaSet, BddAbove
      ((fun Q : Measure (EuclideanSpace ℝ (Fin 2)) ↦
          ρ Q (fun x ↦ (example2DProblem u).subOptLoss θ () x)) ''
        {Q | IsProbabilityMeasure Q ∧
          (∀ᵐ x ∂Q, x ∈ ({example2DX01, example2DXu0 u} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
          TauCeti.wassersteinEDist p Q pHat ≤ ENNReal.ofReal r})) :
    drioRiskSubOptLoss (example2DProblem u) pHat p r {example2DX01, example2DXu0 u} ρ
        (example2DThetaU u) = 0 ∧
      ∀ θ ∈ example2DThetaSet,
        drioRiskSubOptLoss (example2DProblem u) pHat p r {example2DX01, example2DXu0 u} ρ
            (example2DThetaU u) ≤
          drioRiskSubOptLoss (example2DProblem u) pHat p r {example2DX01, example2DXu0 u} ρ θ := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {example2DX01, example2DXu0 u}
  set ℬ : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
    {Q | IsProbabilityMeasure Q ∧ (∀ᵐ x ∂Q, x ∈ S) ∧
      TauCeti.wassersteinEDist p Q pHat ≤ ENNReal.ofReal r}
  have hpHat_mem : pHat ∈ ℬ := by
    refine ⟨inferInstance, hsupp, ?_⟩
    rw [TauCeti.wassersteinEDist_self]
    exact bot_le
  have hθU_zero : drioRiskSubOptLoss (example2DProblem u) pHat p r S ρ (example2DThetaU u) = 0 := by
    rw [drioRiskSubOptLoss_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, ⟨pHat, hpHat_mem, ?_⟩⟩ ?_
      · refine hρ_zero pHat _ inferInstance ?_
        filter_upwards [hsupp] with x hx
        rcases hx with rfl | rfl
        · exact example2D_subOptLoss_thetaU_x01 hu
        · exact example2D_subOptLoss_thetaU_xu0 hu
      · rintro _ ⟨Q, ⟨hQ_prob, hQ_supp, -⟩, rfl⟩
        have hae0 : (fun x ↦ (example2DProblem u).subOptLoss (example2DThetaU u) () x) =ᵐ[Q] 0 := by
          filter_upwards [hQ_supp] with x hx
          rcases hx with rfl | rfl
          · exact example2D_subOptLoss_thetaU_x01 hu
          · exact example2D_subOptLoss_thetaU_xu0 hu
        exact (hρ_zero Q _ hQ_prob hae0).le
    · refine le_csSup (hρ_bdd (example2DThetaU u)
          (example2DThetaU_mem_example2DThetaSet (zero_lt_one.trans hu)))
        ⟨pHat, hpHat_mem, ?_⟩
      refine hρ_zero pHat _ inferInstance ?_
      filter_upwards [hsupp] with x hx
      rcases hx with rfl | rfl
      · exact example2D_subOptLoss_thetaU_x01 hu
      · exact example2D_subOptLoss_thetaU_xu0 hu
  refine ⟨hθU_zero, fun θ hθ ↦ ?_⟩
  rw [hθU_zero, drioRiskSubOptLoss_def]
  have hpHat_nonneg : 0 ≤ ρ pHat (fun x ↦ (example2DProblem u).subOptLoss θ () x) :=
    hρ_nonneg pHat _ inferInstance (example2D_subOptLoss_nonneg_ae hu hsupp hθ)
  exact hpHat_nonneg.trans (le_csSup (hρ_bdd θ hθ) ⟨pHat, hpHat_mem, rfl⟩)

end Papers.arxiv_2402_01489
