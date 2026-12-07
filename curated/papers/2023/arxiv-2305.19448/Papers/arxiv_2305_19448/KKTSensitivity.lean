module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19448.NLPSensitivity

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Parametric KKT Sensitivity Theorem, Linear Predictor, and Compact Lipschitz Bounds

Formalization of the first-order parametric sensitivity predictor, Fiacco's implicit-function KKT
sensitivity theorem under $g(w, p) \le 0$, the repaired KKT sensitivity linear system and its
1D counterexample, and compact-domain global Lipschitz upgrades from Section 4.4 (and Section 5
Lipschitz prerequisites) of Zawadi Mdoe, Dinesh Krishnamoorthy, and Johannes Jäschke, *Stability
Properties of the Adaptive Horizon Multi-Stage MPC* (`arXiv:2305.19448v1`,
`manuscript.tex`), proved under standard Lean axioms.

## Main declarations

- **First-order Taylor sensitivity predictor**: `linearSensitivityApprox`,
  `linearSensitivityApprox_def`, `linearSensitivityApprox_apply`, `linearSensitivityApprox_self`,
  `linearSensitivityApprox_isLittleO`, `linearSensitivityApprox_isBigO`,
  `linearSensitivityApprox_quadratic_bound`.
- **Compact-domain global Lipschitz upgrades**:
  `exists_global_lipschitz_of_local_lipschitzOn_compact`,
  `exists_local_lipschitz_of_contDiffAt_one`,
  `exists_global_lipschitz_of_contDiffAt_one_compact`,
  `lipschitz_solution_and_value_of_kkt_branch_compact`.
- **Parametric KKT sensitivity and repaired linear system**:
  `repaired_kkt_sensitivity_active_sum_eq`, `repaired_kkt_sensitivity_gradient_eq`,
  `exists_leCon_kkt_sensitivity_of_licq_ssosc_sc`,
  `exists_leCon_kkt_sensitivity_of_contDiffAt_succ`,
  `exists_kktMatrixSens_sign_counterexample_fin_one`.

## Source correspondence

- `manuscript.tex` (`arXiv:2305.19448v1`):
  - Section 4.4 (`\label{thm:IFTtoKKT}`, lines 588–604; writing objective $J$ where line 591
    prints $F$, with $1 \le k$ so $k + 1 \ge 2$):
    `exists_leCon_kkt_sensitivity_of_licq_ssosc_sc`,
    `exists_leCon_kkt_sensitivity_of_contDiffAt_succ`,
    `exists_global_lipschitz_of_local_lipschitzOn_compact`,
    `exists_local_lipschitz_of_contDiffAt_one`,
    `exists_global_lipschitz_of_contDiffAt_one_compact`,
    `lipschitz_solution_and_value_of_kkt_branch_compact`.
  - Section 4.4 (`\label{eq:KKTmatrixsens}`, Equation (14), lines 606–623):
    `repaired_kkt_sensitivity_active_sum_eq`, `repaired_kkt_sensitivity_gradient_eq`,
    `exists_kktMatrixSens_sign_counterexample_fin_one`.
  - Section 4.4 (`\label{eq:nlpsenslinearapprox}`, Equation (15), lines 624–631):
    `linearSensitivityApprox`, `linearSensitivityApprox_isLittleO`,
    `linearSensitivityApprox_isBigO`, `linearSensitivityApprox_quadratic_bound`.

## Formalization Notes

- **Equation (14) KKT sensitivity right-hand side (`\label{eq:KKTmatrixsens}`, lines 606–622 of
  `arXiv:2305.19448v1`)**: The displayed right-hand side
  $[\nabla_{wp}^2 \mathcal{L},\; \nabla h^\top,\; \nabla g_{\mathcal{A}}^\top]^\top$ omits the
  minus signs on all three blocks and omits the parameter-derivative subscript $p$ on the
  constraint blocks. Differentiating $\nabla_w \mathcal{L}(w^\star(p), \lambda^\star(p),
  \mu^\star(p), p) = 0$, $h(w^\star(p), p) = 0$, and $g_{\mathcal{A}}(w^\star(p), p) = 0$ at $p_0$
  yields $[-\nabla_{wp}^2 \mathcal{L},\; -\nabla_p h^\top,\; -\nabla_p g_{\mathcal{A}}^\top]^\top$,
  proved in `repaired_kkt_sensitivity_gradient_eq` and witnessed against the unnegated formula on
  `EuclideanSpace ℝ (Fin 1)` in `exists_kktMatrixSens_sign_counterexample_fin_one`.
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2305_19448

open Optimization

/-! ## Section 4.4: First-Order Linear Sensitivity Predictor -/

section LinearSensitivityPredictor

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- First-order affine sensitivity approximation $w_0 + D_p w^\star(p_0)(p - p_0)$ of a parametric
primal solution around reference parameter `p₀`. -/
def linearSensitivityApprox (w₀ : E) (Dw_p₀ : P →L[ℝ] E) (p₀ p : P) : E := w₀ + Dw_p₀ (p - p₀)

/-- Unfolding identity for `linearSensitivityApprox`. -/
theorem linearSensitivityApprox_def :
    (linearSensitivityApprox : E → (P →L[ℝ] E) → P → P → E) =
      fun w₀ Dw_p₀ p₀ p ↦ w₀ + Dw_p₀ (p - p₀) := by rfl

/-- Pointwise evaluation of `linearSensitivityApprox`. -/
@[simp, grind =] lemma linearSensitivityApprox_apply (w₀ : E) (Dw_p₀ : P →L[ℝ] E) (p₀ p : P) :
    linearSensitivityApprox w₀ Dw_p₀ p₀ p = w₀ + Dw_p₀ (p - p₀) := by rfl

/-- Exactness of `linearSensitivityApprox` at the reference parameter `p₀`. -/
theorem linearSensitivityApprox_self (w₀ : E) (Dw_p₀ : P →L[ℝ] E) (p₀ : P) :
    linearSensitivityApprox w₀ Dw_p₀ p₀ p₀ = w₀ := by simp

/-- Little-`o` first-order residual bound for `linearSensitivityApprox` when `wStar` has Fréchet
derivative `Dw_p₀` at `p₀`. -/
theorem linearSensitivityApprox_isLittleO {wStar : P → E} {Dw_p₀ : P →L[ℝ] E} {p₀ : P}
    (hfd : HasFDerivAt wStar Dw_p₀ p₀) :
    (fun p ↦ wStar p - linearSensitivityApprox (wStar p₀) Dw_p₀ p₀ p) =o[𝓝 p₀]
      fun p ↦ p - p₀ := by
  simpa only [linearSensitivityApprox_apply, sub_add_eq_sub_sub] using hfd.isLittleO

/-- Big-`O` residual bound for `linearSensitivityApprox` when `wStar` has Fréchet derivative
`Dw_p₀` at `p₀`. -/
theorem linearSensitivityApprox_isBigO {wStar : P → E} {Dw_p₀ : P →L[ℝ] E} {p₀ : P}
    (hfd : HasFDerivAt wStar Dw_p₀ p₀) :
    (fun p ↦ wStar p - linearSensitivityApprox (wStar p₀) Dw_p₀ p₀ p) =O[𝓝 p₀]
      fun p ↦ p - p₀ := (linearSensitivityApprox_isLittleO hfd).isBigO

/-- Quadratic Taylor approximation bound $\mathcal{O}(\|p - p_0\|^2)$ for
`linearSensitivityApprox` when `wStar` is $C^2$ at `p₀`. -/
theorem linearSensitivityApprox_quadratic_bound {wStar : P → E} {p₀ : P}
    (hcd : ContDiffAt ℝ 2 wStar p₀) : ∃ C > 0, ∀ᶠ p in 𝓝 p₀,
      ‖wStar p - linearSensitivityApprox (wStar p₀) (fderiv ℝ wStar p₀) p₀ p‖ ≤
        C * ‖p - p₀‖ ^ 2 := by
  have hfd1 := hcd.fderiv_right (m := 1) (by norm_num)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1
    ((hcd.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (Asymptotics.isLittleO_iff.1
    (hfd1.differentiableAt one_ne_zero).hasFDerivAt.isLittleO zero_lt_one)
  let M := ‖fderiv ℝ (fderiv ℝ wStar) p₀‖ + 1
  refine ⟨M, by positivity, Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun p hp ↦ ?_⟩⟩
  rw [linearSensitivityApprox_apply, sub_add_eq_sub_sub]; let v := p - p₀
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hp
  let φ : ℝ → E := fun t ↦ wStar (p₀ + t • v) - wStar p₀ - t • fderiv ℝ wStar p₀ v
  have hdt : ∀ {t r : ℝ}, t ∈ Icc (0 : ℝ) 1 → min r₁ r₂ ≤ r → dist (p₀ + t • v) p₀ < r := by
    intro t r ht hr; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ wStar (p₀ + t • v) v - fderiv ℝ wStar p₀ v) t := fun t ht ↦
    ((((hb₁ (hdt ht (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t (by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p₀)).sub_const
      (wStar p₀)).fun_sub (by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (fderiv ℝ wStar p₀ v)))
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ wStar (p₀ + t • v) v - fderiv ℝ wStar p₀ v‖ ≤ M * ‖v‖ ^ 2 := fun t ht ↦ by
    have h1 := hb₂ (hdt ht (min_le_right _ _)); rw [add_sub_cancel_left] at h1
    have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.2
    have h2 : ‖fderiv ℝ wStar (p₀ + t • v) - fderiv ℝ wStar p₀‖ ≤
        ‖fderiv ℝ wStar (p₀ + t • v) - fderiv ℝ wStar p₀ - fderiv ℝ (fderiv ℝ wStar) p₀ (t • v)‖ +
          ‖fderiv ℝ (fderiv ℝ wStar) p₀ (t • v)‖ := by
      simpa using norm_add_le
        (fderiv ℝ wStar (p₀ + t • v) - fderiv ℝ wStar p₀ - fderiv ℝ (fderiv ℝ wStar) p₀ (t • v))
        (fderiv ℝ (fderiv ℝ wStar) p₀ (t • v))
    have h3 := (fderiv ℝ (fderiv ℝ wStar) p₀).le_opNorm (t • v)
    have hop : ‖fderiv ℝ wStar (p₀ + t • v) - fderiv ℝ wStar p₀‖ ≤ M * ‖v‖ := by
      have hsum : ‖fderiv ℝ wStar (p₀ + t • v) - fderiv ℝ wStar p₀‖ ≤
          (1 + ‖fderiv ℝ (fderiv ℝ wStar) p₀‖) * ‖t • v‖ := by linarith
      exact (hsum.trans (mul_le_mul_of_nonneg_left htv (by positivity))).trans_eq (by ring)
    calc ‖(fderiv ℝ wStar (p₀ + t • v) - fderiv ℝ wStar p₀) v‖
        ≤ ‖fderiv ℝ wStar (p₀ + t • v) - fderiv ℝ wStar p₀‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg v)
      _ = M * ‖v‖ ^ 2 := by ring
  simpa [φ, v] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbd (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

end LinearSensitivityPredictor

/-! ## Compact-Domain Global Lipschitz Upgrades -/

section CompactLipschitz

/-- Any map between seminormed additive groups that is locally Lipschitz on a compact set `K` admits
a uniform positive global Lipschitz constant `L_glob > 0` across all pairs `p, q ∈ K`. -/
theorem exists_global_lipschitz_of_local_lipschitzOn_compact {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : Set E} (hK : IsCompact K)
    {φ : E → F} (hloc : ∀ p₀ ∈ K, ∃ U ∈ 𝓝 p₀, ∃ L > (0 : ℝ), ∀ p ∈ U ∩ K, ∀ q ∈ U ∩ K,
      ‖φ p - φ q‖ ≤ L * ‖p - q‖) :
    ∃ L_glob > (0 : ℝ), ∀ p ∈ K, ∀ q ∈ K, ‖φ p - φ q‖ ≤ L_glob * ‖p - q‖ := by
  classical
  by_cases hne : K.Nonempty
  · have hball : ∀ c ∈ K, ∃ r > (0 : ℝ), ∃ L > (0 : ℝ),
        ∀ p ∈ Metric.ball c r ∩ K, ∀ q ∈ Metric.ball c r ∩ K,
          ‖φ p - φ q‖ ≤ L * ‖p - q‖ := fun c hc ↦ by
      obtain ⟨U, hU, L, hL, hUL⟩ := hloc c hc
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨r, hr, L, hL, fun p hp q hq ↦ hUL p ⟨hsub hp.1, hp.2⟩ q ⟨hsub hq.1, hq.2⟩⟩
    let r : E → ℝ := fun c ↦ if hc : c ∈ K then (hball c hc).choose else 1
    let L : E → ℝ := fun c ↦ if hc : c ∈ K then (hball c hc).choose_spec.2.choose else 1
    have hr_pos : ∀ c ∈ K, 0 < r c := fun c hc ↦ by
      simp only [r, hc, ↓reduceDIte]; exact (hball c hc).choose_spec.1
    have hL_pos : ∀ c ∈ K, 0 < L c := fun c hc ↦ by
      simp only [L, hc, ↓reduceDIte]; exact (hball c hc).choose_spec.2.choose_spec.1
    have hrL_lip : ∀ c ∈ K, ∀ p ∈ Metric.ball c (r c) ∩ K,
        ∀ q ∈ Metric.ball c (r c) ∩ K, ‖φ p - φ q‖ ≤ L c * ‖p - q‖ := fun c hc ↦ by
      simp only [r, L, hc, ↓reduceDIte]; exact (hball c hc).choose_spec.2.choose_spec.2
    obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun c ↦ Metric.ball c (r c / 2))
      fun c hc ↦ Metric.ball_mem_nhds c (half_pos (hr_pos c hc))
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨c, hct, _⟩ := Set.mem_iUnion₂.1 (hcov hx₀)
      exact ⟨c, hct⟩
    let M : ℝ := t.sup' ht_ne fun c ↦ ‖φ c‖ + L c * r c
    have hM_bd : ∀ p ∈ K, ‖φ p‖ ≤ M := fun p hp ↦ by
      obtain ⟨c, hct, hp_half⟩ := Set.mem_iUnion₂.1 (hcov hp)
      have hcK : c ∈ K := htK c hct; have hrc : 0 < r c := hr_pos c hcK
      have hp_half' : p ∈ Metric.ball c (r c / 2) := hp_half
      have hp_r : p ∈ Metric.ball c (r c) ∩ K :=
        ⟨Metric.ball_subset_ball (by linarith) hp_half', hp⟩
      have hpc := hrL_lip c hcK p hp_r c ⟨Metric.mem_ball_self hrc, hcK⟩
      have hdist : ‖p - c‖ ≤ r c := by
        have hd : dist p c < r c / 2 := Metric.mem_ball.1 hp_half'
        rw [← dist_eq_norm]; linarith
      have h1 : ‖φ p‖ ≤ ‖φ c‖ + ‖φ p - φ c‖ := by simpa using norm_add_le (φ c) (φ p - φ c)
      have h2 : ‖φ c‖ + ‖φ p - φ c‖ ≤ ‖φ c‖ + L c * r c := by
        linarith [mul_le_mul_of_nonneg_left hdist (hL_pos c hcK).le]
      exact (h1.trans h2).trans (Finset.le_sup' (fun d ↦ ‖φ d‖ + L d * r d) hct)
    let r_min : ℝ := t.inf' ht_ne fun c ↦ r c / 2
    have hr_min_pos : 0 < r_min :=
      (Finset.lt_inf'_iff ht_ne).2 fun c hct ↦ half_pos (hr_pos c (htK c hct))
    let L_max : ℝ := t.sup' ht_ne L; let L_glob : ℝ := max 1 (max L_max (2 * M / r_min))
    refine ⟨L_glob, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p hp q hq ↦ ?_⟩
    by_cases hsmall : ‖p - q‖ < r_min
    · obtain ⟨c, hct, hp_half⟩ := Set.mem_iUnion₂.1 (hcov hp)
      have hcK : c ∈ K := htK c hct; have hp_half' : p ∈ Metric.ball c (r c / 2) := hp_half
      have hmin_le : r_min ≤ r c / 2 := Finset.inf'_le (fun d ↦ r d / 2) hct
      have hp_d : dist p c < r c / 2 := Metric.mem_ball.1 hp_half'
      have hq_d : dist q c < r c := by
        calc dist q c ≤ dist q p + dist p c := dist_triangle q p c
          _ = ‖p - q‖ + dist p c := by rw [dist_comm q p, dist_eq_norm]
          _ < r c / 2 + r c / 2 := by linarith
          _ = r c := add_halves (r c)
      have hstep := hrL_lip c hcK p ⟨Metric.ball_subset_ball
        (by linarith [hr_pos c hcK]) hp_half', hp⟩ q ⟨Metric.mem_ball.2 hq_d, hq⟩
      have hL_le : L c ≤ L_glob :=
        (Finset.le_sup' L hct).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact hstep.trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
    · push Not at hsmall
      have h1 : ‖φ p - φ q‖ ≤ 2 * M := by
        calc ‖φ p - φ q‖ ≤ ‖φ p‖ + ‖φ q‖ := norm_sub_le (φ p) (φ q)
          _ ≤ M + M := add_le_add (hM_bd p hp) (hM_bd q hq)
          _ = 2 * M := by ring
      have hM_nonneg : 0 ≤ 2 * M := by linarith [norm_nonneg (φ p), hM_bd p hp]
      have h2 : 2 * M ≤ (2 * M / r_min) * ‖p - q‖ := by
        calc 2 * M = (2 * M / r_min) * r_min := (div_mul_cancel₀ _ hr_min_pos.ne').symm
          _ ≤ (2 * M / r_min) * ‖p - q‖ :=
            mul_le_mul_of_nonneg_left hsmall (div_nonneg hM_nonneg hr_min_pos.le)
      have hdiv_le : 2 * M / r_min ≤ L_glob := (le_max_right _ _).trans (le_max_right _ _)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _))
  · exact ⟨1, zero_lt_one, fun p hp _ _ ↦ absurd ⟨p, hp⟩ hne⟩

/-- Every map `φ` that is $C^1$ at `p₀` is locally two-point Lipschitz on a neighborhood of `p₀`
by the mean value inequality on open balls. -/
theorem exists_local_lipschitz_of_contDiffAt_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {p₀ : E}
    (hcd : ContDiffAt ℝ 1 φ p₀) :
    ∃ U ∈ 𝓝 p₀, ∃ L > (0 : ℝ), ∀ p ∈ U, ∀ q ∈ U, ‖φ p - φ q‖ ≤ L * ‖p - q‖ := by
  have hdiff_ev : ∀ᶠ x in 𝓝 p₀, DifferentiableAt ℝ φ x :=
    (hcd.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hnorm_ev : ∀ᶠ x in 𝓝 p₀, ‖fderiv ℝ φ x‖ ≤ ‖fderiv ℝ φ p₀‖ + 1 :=
    ((hcd.fderiv_right (m := 0) (by norm_num)).continuousAt.norm.eventually
      (Iio_mem_nhds (lt_add_one ‖fderiv ℝ φ p₀‖))).mono fun _ hx ↦ le_of_lt hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hdiff_ev.and hnorm_ev)
  refine ⟨Metric.ball p₀ r, Metric.ball_mem_nhds p₀ hr, ‖fderiv ℝ φ p₀‖ + 1, by positivity,
    fun p hp q hq ↦ ?_⟩
  refine Convex.norm_image_sub_le_of_norm_fderivWithin_le
    (fun x hx ↦ (hball hx).1.differentiableWithinAt) (fun x hx ↦ ?_) (convex_ball p₀ r) hq hp
  rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hx) (hball hx).1]
  exact (hball hx).2

/-- Any map `φ` that is $C^1$ at every point of a compact set `K` is globally Lipschitz on `K` with
a positive constant `L_glob > 0`. -/
theorem exists_global_lipschitz_of_contDiffAt_one_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K)
    {φ : E → F} (hcd : ∀ p₀ ∈ K, ContDiffAt ℝ 1 φ p₀) :
    ∃ L_glob > (0 : ℝ), ∀ p ∈ K, ∀ q ∈ K, ‖φ p - φ q‖ ≤ L_glob * ‖p - q‖ :=
  exists_global_lipschitz_of_local_lipschitzOn_compact hK fun p₀ hp₀ ↦ by
    obtain ⟨U, hU, L, hL, hUL⟩ := exists_local_lipschitz_of_contDiffAt_one (hcd p₀ hp₀)
    exact ⟨U, hU, L, hL, fun p hp q hq ↦ hUL p hp.1 q hq.1⟩

end CompactLipschitz

/-! ## Section 4.4: Parametric KKT Sensitivity Theorem and Repaired System -/

section SensitivityTheorem

variable {nw np ne ni : ℕ}

private noncomputable def packPrimalDualCLM (nw ne ni : ℕ) :
    EuclideanSpace ℝ (Fin nw) × (Fin ne → ℝ) × (Fin ni → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (nw + ne + ni)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s ↦ packPrimalDual s.1 (WithLp.toLp 2 s.2.1) (WithLp.toLp 2 s.2.2)
      map_add' := fun _ _ ↦ by simp [packPrimalDual_add]
      map_smul' := fun _ _ ↦ by simp [packPrimalDual_smul] }

private lemma fderiv_comp_toDualInv {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] (f : P → StrongDual ℝ E)
    (p₀ dp : P) : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f p₀ dp) =
      fderiv ℝ (fun p ↦ (InnerProductSpace.toDual ℝ E).symm (f p)) p₀ dp := by
  let toDualInv : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  let toDual : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  change toDualInv (fderiv ℝ f p₀ dp) = fderiv ℝ (fun p ↦ toDualInv (f p)) p₀ dp
  by_cases hf : DifferentiableAt ℝ f p₀
  · exact (toDualInv.hasFDerivAt.comp p₀ hf.hasFDerivAt).fderiv ▸ rfl
  · have hnot : ¬ DifferentiableAt ℝ (fun p ↦ toDualInv (f p)) p₀ := fun hcomp ↦ by
      have hback : (fun p ↦ toDual (toDualInv (f p))) = f := by
        ext p v
        change (InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm (f p))) v = f p v
        rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
      have hd := (toDual.hasFDerivAt.comp p₀ hcomp.hasFDerivAt).differentiableAt
      change DifferentiableAt ℝ (fun p ↦ toDual (toDualInv (f p))) p₀ at hd
      rw [hback] at hd; exact hf hd
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]; simp

/-- Restricts an inequality-multiplier sensitivity sum over `Fin ni` to `leConActiveSet g w₀ p₀`
whenever inactive multiplier derivatives vanish. -/
theorem repaired_kkt_sensitivity_active_sum_eq
    (g : Fin ni → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    {w₀ : EuclideanSpace ℝ (Fin nw)} {p₀ : EuclideanSpace ℝ (Fin np)}
    [DecidablePred fun j : Fin ni ↦ j ∈ leConActiveSet g w₀ p₀]
    (dmu : Fin ni → ℝ) (hoff : ∀ j, j ∉ leConActiveSet g w₀ p₀ → dmu j = 0)
    {M : Type*} [AddCommMonoid M] [Module ℝ M] (v : Fin ni → M) :
    (∑ j ∈ (leConActiveSet g w₀ p₀).toFinset, dmu j • v j) = ∑ j : Fin ni, dmu j • v j :=
  Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
    rw [Set.mem_toFinset] at hj; rw [hoff j hj, zero_smul]

/-- Converts the Fréchet-dual parametric KKT sensitivity system into Euclidean gradient and inner
product form with the negated parameter-derivative right-hand side
$[-\nabla^2_{wp}\mathcal{L},\; -\nabla_p h^\top,\; -\nabla_p g_{\mathcal{A}}^\top]^\top$. -/
theorem repaired_kkt_sensitivity_gradient_eq
    (J : EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    (h : Fin ne → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    (g : Fin ni → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    {w₀ : EuclideanSpace ℝ (Fin nw)} {p₀ : EuclideanSpace ℝ (Fin np)}
    {lam₀ : Fin ne → ℝ} {mu₀ : Fin ni → ℝ} {dw : EuclideanSpace ℝ (Fin nw)}
    {dlam : Fin ne → ℝ} {dmu : Fin ni → ℝ} {dp : EuclideanSpace ℝ (Fin np)}
    (hstat : leConLagrangianSecondDeriv J h g w₀ lam₀ mu₀ p₀ dw +
        (∑ i, dlam i • fderiv ℝ (fun w ↦ h i (w, p₀)) w₀) +
        (∑ j, dmu j • fderiv ℝ (fun w ↦ g j (w, p₀)) w₀) =
      -fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) p₀ dp)
    (heq : ∀ i, fderiv ℝ (fun w ↦ h i (w, p₀)) w₀ dw = -fderiv ℝ (fun p ↦ h i (w₀, p)) p₀ dp)
    (hineq : ∀ j ∈ leConActiveSet g w₀ p₀,
      fderiv ℝ (fun w ↦ g j (w, p₀)) w₀ dw = -fderiv ℝ (fun p ↦ g j (w₀, p)) p₀ dp) :
    (fderiv ℝ (fun w ↦ ∇ (fun y ↦ leConLagrangian J h g y lam₀ mu₀ p₀) w) w₀ dw +
        (∑ i, dlam i • ∇ (fun w ↦ h i (w, p₀)) w₀) +
        (∑ j, dmu j • ∇ (fun w ↦ g j (w, p₀)) w₀) =
      -fderiv ℝ (fun p ↦ ∇ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) p₀ dp) ∧
    (∀ i, ⟪∇ (fun w ↦ h i (w, p₀)) w₀, dw⟫_ℝ = -⟪∇ (fun p ↦ h i (w₀, p)) p₀, dp⟫_ℝ) ∧
    (∀ j ∈ leConActiveSet g w₀ p₀,
      ⟪∇ (fun w ↦ g j (w, p₀)) w₀, dw⟫_ℝ = -⟪∇ (fun p ↦ g j (w₀, p)) p₀, dp⟫_ℝ) := by
  refine ⟨?_, fun i ↦ by simpa [gradient] using heq i,
    fun j hj ↦ by simpa [gradient] using hineq j hj⟩
  have h1 := congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nw))).symm hstat
  simp only [map_add, map_sum, map_smul, map_neg] at h1
  rw [leConLagrangianSecondDeriv_def, fderiv_comp_toDualInv, fderiv_comp_toDualInv] at h1
  simpa [gradient] using h1

/-- Parametric KKT sensitivity under $g(w, p) \le 0$ for jointly $C^2$ problem functions satisfying
`HasLeConLICQ`, `IsLeConKKTPoint`, `HasLeConStrictComplementarity`, and `HasLeConSSOSC` at
`(w₀, p₀)`: establishes isolated local optimality and multiplier uniqueness, locally unique
differentiable primal-dual solution branches with constant active set and persisting LICQ/SC/SSOSC,
local Lipschitz bounds for the packed primal-dual trajectory `sStar` and optimal value, the
linearized KKT sensitivity derivative equations, envelope differentiability, and little-`o`
first-order predictor accuracy. -/
theorem exists_leCon_kkt_sensitivity_of_licq_ssosc_sc
    (J : EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    (h : Fin ne → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    (g : Fin ni → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    {w₀ : EuclideanSpace ℝ (Fin nw)} {p₀ : EuclideanSpace ℝ (Fin np)}
    {lam₀ : Fin ne → ℝ} {mu₀ : Fin ni → ℝ} (hf : ContDiffAt ℝ 2 J (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ 2 (h i) (w₀, p₀)) (hIneq : ∀ j, ContDiffAt ℝ 2 (g j) (w₀, p₀))
    (hlicq : HasLeConLICQ h g w₀ p₀) (hkkt : IsLeConKKTPoint J h g w₀ lam₀ mu₀ p₀)
    (hstrict : HasLeConStrictComplementarity g w₀ mu₀ p₀)
    (hssosc : HasLeConSSOSC J h g w₀ lam₀ mu₀ p₀) :
    ∃ (wStar : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nw))
      (lamEqStar : EuclideanSpace ℝ (Fin np) → Fin ne → ℝ)
      (muIneqStar : EuclideanSpace ℝ (Fin np) → Fin ni → ℝ)
      (U : Set (EuclideanSpace ℝ (Fin np))) (V : Set (EuclideanSpace ℝ (Fin nw))),
      let sStar : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin (nw + ne + ni)) :=
        fun p ↦ packPrimalDual (wStar p) (WithLp.toLp 2 (lamEqStar p))
          (WithLp.toLp 2 (muIneqStar p))
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ w₀ ∈ V ∧
      IsIsolatedLocalMinOn (fun w ↦ J (w, p₀)) (leConFeasibleSet h g p₀) w₀ ∧
      (∀ lam mu, IsLeConKKTPoint J h g w₀ lam mu p₀ → lam = lam₀ ∧ mu = mu₀) ∧
      wStar p₀ = w₀ ∧ lamEqStar p₀ = lam₀ ∧ muIneqStar p₀ = mu₀ ∧ DifferentiableOn ℝ wStar U ∧
      DifferentiableOn ℝ lamEqStar U ∧ DifferentiableOn ℝ muIneqStar U ∧
      DifferentiableOn ℝ sStar U ∧ HasFDerivAt wStar (fderiv ℝ wStar p₀) p₀ ∧
      HasFDerivAt lamEqStar (fderiv ℝ lamEqStar p₀) p₀ ∧
      HasFDerivAt muIneqStar (fderiv ℝ muIneqStar p₀) p₀ ∧
      HasFDerivAt sStar (fderiv ℝ sStar p₀) p₀ ∧
      (∀ p ∈ U, wStar p ∈ V ∧ leConActiveSet g (wStar p) p = leConActiveSet g w₀ p₀ ∧
        (∀ j, j ∉ leConActiveSet g w₀ p₀ → muIneqStar p j = 0) ∧
        IsLeConKKTPoint J h g (wStar p) (lamEqStar p) (muIneqStar p) p ∧
        HasLeConLICQ h g (wStar p) p ∧ HasLeConStrictComplementarity g (wStar p) (muIneqStar p) p ∧
        HasLeConSSOSC J h g (wStar p) (lamEqStar p) (muIneqStar p) p ∧
        IsIsolatedLocalMinOn (fun w ↦ J (w, p)) (leConFeasibleSet h g p) (wStar p) ∧
        (∀ w ∈ V, ∀ lam mu, IsLeConKKTPoint J h g w lam mu p →
          w = wStar p ∧ lam = lamEqStar p ∧ mu = muIneqStar p)) ∧
      (∃ L_s > 0, ∃ L_v > 0, ∃ δ > 0, ∀ p ∈ Metric.ball p₀ δ,
        ‖wStar p - w₀‖ + ‖lamEqStar p - lam₀‖ + ‖muIneqStar p - mu₀‖ ≤ L_s * ‖p - p₀‖ ∧
        ‖sStar p - sStar p₀‖ ≤ L_s * ‖p - p₀‖ ∧
        |J (wStar p, p) - J (w₀, p₀)| ≤ L_v * ‖p - p₀‖) ∧
      (∀ dp : EuclideanSpace ℝ (Fin np),
        (leConLagrangianSecondDeriv J h g w₀ lam₀ mu₀ p₀ (fderiv ℝ wStar p₀ dp) +
            (∑ i : Fin ne, fderiv ℝ lamEqStar p₀ dp i • fderiv ℝ (fun w ↦ h i (w, p₀)) w₀) +
            (∑ j : Fin ni, fderiv ℝ muIneqStar p₀ dp j • fderiv ℝ (fun w ↦ g j (w, p₀)) w₀) =
          -fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) p₀ dp) ∧
        (∀ i : Fin ne, fderiv ℝ (fun w ↦ h i (w, p₀)) w₀ (fderiv ℝ wStar p₀ dp) =
          -fderiv ℝ (fun p ↦ h i (w₀, p)) p₀ dp) ∧
        (∀ j ∈ leConActiveSet g w₀ p₀, fderiv ℝ (fun w ↦ g j (w, p₀)) w₀ (fderiv ℝ wStar p₀ dp) =
          -fderiv ℝ (fun p ↦ g j (w₀, p)) p₀ dp) ∧
        (∀ j, j ∉ leConActiveSet g w₀ p₀ → fderiv ℝ muIneqStar p₀ dp j = 0)) ∧
      HasFDerivAt (fun p ↦ J (wStar p, p))
        (fderiv ℝ (fun p ↦ leConLagrangian J h g w₀ lam₀ mu₀ p) p₀) p₀ ∧
      (fun p ↦ wStar p - linearSensitivityApprox w₀ (fderiv ℝ wStar p₀) p₀ p) =o[𝓝 p₀]
        fun p ↦ p - p₀ := by
  classical
  let Q := ParametricNonlinearProgram.ofLeCon J h g
  obtain ⟨wStar, muNegStar, muIneqStar, U, V, hU_open, hp₀_U, hV_open, hw₀_V,
      hisol₀, huniq₀, hw_p₀, hmuNeg_p₀, hmuIneq_p₀, hw_diff, hmuNeg_diff, hmuIneq_diff,
      hw_fd, hmuNeg_fd, hmuIneq_fd, hU_prop, hLip, hSens, hEnv⟩ :=
    Q.exists_kkt_sensitivity_of_licq_ssosc_sc hf hEq (fun j ↦ (hIneq j).neg)
      ((hasLICQ_atParam_ofLeCon_iff J h g w₀ p₀).2 hlicq)
      ((isKKTPoint_atParam_ofLeCon_iff J h g w₀ lam₀ mu₀ p₀).2 hkkt)
      ((hasStrictComplementarity_atParam_ofLeCon_iff J h g w₀ mu₀ p₀).2 hstrict)
      (hssosc.to_hasSSOSC J h g)
  let lamEqStar : EuclideanSpace ℝ (Fin np) → Fin ne → ℝ := fun p ↦ -muNegStar p
  let sStar : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin (nw + ne + ni)) :=
    fun p ↦ packPrimalDual (wStar p) (WithLp.toLp 2 (lamEqStar p)) (WithLp.toLp 2 (muIneqStar p))
  have hlam_p₀ : lamEqStar p₀ = lam₀ := by simp [lamEqStar, hmuNeg_p₀]
  have hlam_fd : HasFDerivAt lamEqStar (fderiv ℝ lamEqStar p₀) p₀ := by
    have h1 := hmuNeg_fd.neg
    rw [show -fderiv ℝ muNegStar p₀ = fderiv ℝ lamEqStar p₀ from h1.fderiv.symm] at h1; exact h1
  have hlam_fd_eq : fderiv ℝ lamEqStar p₀ = -fderiv ℝ muNegStar p₀ := hmuNeg_fd.neg.fderiv
  have hs_eq : sStar = fun p ↦ packPrimalDualCLM nw ne ni (wStar p, lamEqStar p, muIneqStar p) :=
    rfl
  have hs_diff : DifferentiableOn ℝ sStar U := by
    rw [hs_eq]; exact (packPrimalDualCLM nw ne ni).differentiable.comp_differentiableOn
      (hw_diff.prodMk (hmuNeg_diff.neg.prodMk hmuIneq_diff))
  have hs_fd : HasFDerivAt sStar (fderiv ℝ sStar p₀) p₀ :=
    ((packPrimalDualCLM nw ne ni).differentiableAt.comp p₀ (hw_fd.differentiableAt.prodMk
      (hlam_fd.differentiableAt.prodMk hmuIneq_fd.differentiableAt))).hasFDerivAt
  have hlin_o : (fun p ↦ wStar p - linearSensitivityApprox w₀ (fderiv ℝ wStar p₀) p₀ p) =o[𝓝 p₀]
      fun p ↦ p - p₀ := by simpa [hw_p₀] using linearSensitivityApprox_isLittleO hw_fd
  refine ⟨wStar, lamEqStar, muIneqStar, U, V, hU_open, hp₀_U, hV_open, hw₀_V, ?_, ?_, hw_p₀,
    hlam_p₀, hmuIneq_p₀, hw_diff, hmuNeg_diff.neg, hmuIneq_diff, hs_diff,
    hw_fd, hlam_fd, hmuIneq_fd, hs_fd, fun p hp ↦ ?_, ?_, fun dp ↦ ?_, ?_, hlin_o⟩
  · have hobj : (Q.atParam p₀).obj = fun w ↦ J (w, p₀) := by
      ext w; simp only [Q, ParametricNonlinearProgram.atParam_obj,
        ParametricNonlinearProgram.ofLeCon_obj]
    rwa [hobj, feasibleSet_atParam_ofLeCon_eq] at hisol₀
  · intro lam mu hk
    have h1 := huniq₀ (-lam) mu ((isKKTPoint_atParam_ofLeCon_iff J h g w₀ lam mu p₀).2 hk)
    exact ⟨neg_inj.1 (by simpa using h1.1), h1.2⟩
  · obtain ⟨hpV, hact, hzero, hkkt_p, hlicq_p, hsc_p, hssosc_p, hisol_p, huniq_p⟩ := hU_prop p hp
    have hsc_p' : HasLeConStrictComplementarity g (wStar p) (muIneqStar p) p :=
      (hasStrictComplementarity_atParam_ofLeCon_iff J h g (wStar p) (muIneqStar p) p).1 hsc_p
    have hobj_p : (Q.atParam p).obj = fun w ↦ J (w, p) := by
      ext w; simp only [Q, ParametricNonlinearProgram.atParam_obj,
        ParametricNonlinearProgram.ofLeCon_obj]
    refine ⟨hpV, by rwa [activeSet_atParam_ofLeCon_eq, activeSet_atParam_ofLeCon_eq] at hact,
      fun j hj ↦ hzero j (by rwa [activeSet_atParam_ofLeCon_eq]),
      (isKKTPoint_atParam_ofLeCon_iff J h g _ _ _ p).1
        (by convert hkkt_p using 2; simp [lamEqStar]),
      (hasLICQ_atParam_ofLeCon_iff J h g (wStar p) p).1 hlicq_p, hsc_p',
      (hasSSOSC_atParam_ofLeCon_iff_of_sc J h g hsc_p').1
        (by convert hssosc_p using 2; simp [lamEqStar]),
      by rwa [hobj_p, feasibleSet_atParam_ofLeCon_eq] at hisol_p, fun w hwV lam mu hkw ↦ ?_⟩
    have h1 := huniq_p w hwV (-lam) mu ((isKKTPoint_atParam_ofLeCon_iff J h g w lam mu p).2 hkw)
    exact ⟨h1.1, neg_inj.1 (by simpa [lamEqStar] using h1.2.1), h1.2.2⟩
  · obtain ⟨Ls0, hLs0, Lv, hLv, δ, hδ, hball⟩ := hLip
    let K := ‖packPrimalDualCLM nw ne ni‖ + 1; let Ls := max Ls0 (K * Ls0)
    refine ⟨Ls, lt_of_lt_of_le hLs0 (le_max_left _ _), Lv, hLv, δ, hδ, fun p hp ↦ ?_⟩
    obtain ⟨hs_bd, hv_bd⟩ := hball p hp
    have hlam_norm : ‖lamEqStar p - lam₀‖ = ‖muNegStar p - (-lam₀)‖ := by
      rw [show lamEqStar p - lam₀ = -(muNegStar p - (-lam₀)) by simp [lamEqStar]; abel, norm_neg]
    have hsum_bd : ‖wStar p - w₀‖ + ‖lamEqStar p - lam₀‖ + ‖muIneqStar p - mu₀‖ ≤
        Ls0 * ‖p - p₀‖ := by simpa [hlam_norm] using hs_bd
    have hs_diff_eq : sStar p - sStar p₀ =
        packPrimalDualCLM nw ne ni (wStar p - w₀, lamEqStar p - lam₀, muIneqStar p - mu₀) := by
      rw [hs_eq, ← map_sub]; congr 1; ext <;> simp [hw_p₀, hlam_p₀, hmuIneq_p₀]
    have hprod_le : ‖(wStar p - w₀, lamEqStar p - lam₀, muIneqStar p - mu₀)‖ ≤
        ‖wStar p - w₀‖ + ‖lamEqStar p - lam₀‖ + ‖muIneqStar p - mu₀‖ := by
      simp only [Prod.norm_def]
      exact max_le
        (by linarith [norm_nonneg (lamEqStar p - lam₀), norm_nonneg (muIneqStar p - mu₀)])
        (max_le (by linarith [norm_nonneg (wStar p - w₀), norm_nonneg (muIneqStar p - mu₀)])
          (by linarith [norm_nonneg (wStar p - w₀), norm_nonneg (lamEqStar p - lam₀)]))
    have hs_bundle : ‖sStar p - sStar p₀‖ ≤ Ls * ‖p - p₀‖ := by
      rw [hs_diff_eq]
      calc ‖packPrimalDualCLM nw ne ni (wStar p - w₀, lamEqStar p - lam₀, muIneqStar p - mu₀)‖
          ≤ ‖packPrimalDualCLM nw ne ni‖ *
              ‖(wStar p - w₀, lamEqStar p - lam₀, muIneqStar p - mu₀)‖ :=
            (packPrimalDualCLM nw ne ni).le_opNorm _
        _ ≤ K * (‖wStar p - w₀‖ + ‖lamEqStar p - lam₀‖ + ‖muIneqStar p - mu₀‖) :=
            mul_le_mul (by linarith) hprod_le (norm_nonneg _) (by positivity)
        _ ≤ K * (Ls0 * ‖p - p₀‖) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ ≤ Ls * ‖p - p₀‖ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    exact ⟨hsum_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      hs_bundle, hv_bd⟩
  · obtain ⟨hstat, heq, hineq, hoff⟩ := hSens dp
    have hsum_act : ∑ j : Fin ni, fderiv ℝ muIneqStar p₀ dp j •
          fderiv ℝ ((Q.atParam p₀).ineqCon j) w₀ =
        -∑ j : Fin ni, fderiv ℝ muIneqStar p₀ dp j • fderiv ℝ (fun w ↦ g j (w, p₀)) w₀ := by
      dsimp only [Q]; simp_rw [fderiv_atParam_ofLeCon_ineqCon, smul_neg, Finset.sum_neg_distrib]
    have hsum_eq : ∑ i : Fin ne, fderiv ℝ muNegStar p₀ dp i •
          fderiv ℝ ((Q.atParam p₀).eqCon i) w₀ =
        -∑ i : Fin ne, fderiv ℝ lamEqStar p₀ dp i • fderiv ℝ (fun w ↦ h i (w, p₀)) w₀ := by
      dsimp only [Q]; simp_rw [fderiv_atParam_ofLeCon_eqCon]
      rw [show fderiv ℝ muNegStar p₀ = -fderiv ℝ lamEqStar p₀ from by rw [hlam_fd_eq, neg_neg]]
      simp only [neg_apply, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    have hlag_p : (fun p ↦ fderiv ℝ (fun w ↦ (Q.atParam p).lagrangian w (-lam₀) mu₀) w₀) =
        fun p ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀ := by
      ext p v; rw [show (fun w ↦ (Q.atParam p).lagrangian w (-lam₀) mu₀) =
        fun w ↦ leConLagrangian J h g w lam₀ mu₀ p from
          funext fun w ↦ lagrangian_atParam_ofLeCon_eq J h g w lam₀ mu₀ p]
    refine ⟨?_, fun i ↦ ?_, fun j hj ↦ ?_,
      fun j hj ↦ hoff j (by rwa [activeSet_atParam_ofLeCon_eq])⟩
    · rw [lagrangianSecondDeriv_atParam_ofLeCon_eq, hsum_eq, hsum_act, hlag_p] at hstat
      exact eq_neg_of_add_eq_zero_left (by abel_nf at hstat ⊢; exact hstat)
    · have hi := heq i; dsimp only [Q] at hi; rw [fderiv_atParam_ofLeCon_eqCon] at hi
      exact eq_neg_of_add_eq_zero_left hi
    · have hij := hineq j (by rwa [activeSet_atParam_ofLeCon_eq]); dsimp only [Q] at hij
      rw [fderiv_atParam_ofLeCon_ineqCon, neg_apply] at hij
      have hp_neg : (fun p ↦ (ParametricNonlinearProgram.ofLeCon J h g).ineqCon j (w₀, p)) =
          -fun p ↦ g j (w₀, p) := rfl
      rw [hp_neg, fderiv_neg, neg_apply] at hij; linarith
  · have hlag_p : (fun p ↦ (Q.atParam p).lagrangian w₀ (-lam₀) mu₀) =
        fun p ↦ leConLagrangian J h g w₀ lam₀ mu₀ p :=
      funext fun p ↦ lagrangian_atParam_ofLeCon_eq J h g w₀ lam₀ mu₀ p
    simpa only [Q, ParametricNonlinearProgram.ofLeCon_obj, hlag_p] using hEnv

/-- Higher-order regularity specialization of `exists_leCon_kkt_sensitivity_of_licq_ssosc_sc` for
jointly $C^{k+1}$ problem data with $1 \le k$. -/
theorem exists_leCon_kkt_sensitivity_of_contDiffAt_succ {k : ℕ} (hk : 1 ≤ k)
    (J : EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    (h : Fin ne → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    (g : Fin ni → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    {w₀ : EuclideanSpace ℝ (Fin nw)} {p₀ : EuclideanSpace ℝ (Fin np)}
    {lam₀ : Fin ne → ℝ} {mu₀ : Fin ni → ℝ}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) J (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (h i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (g j) (w₀, p₀))
    (hlicq : HasLeConLICQ h g w₀ p₀) (hkkt : IsLeConKKTPoint J h g w₀ lam₀ mu₀ p₀)
    (hstrict : HasLeConStrictComplementarity g w₀ mu₀ p₀)
    (hssosc : HasLeConSSOSC J h g w₀ lam₀ mu₀ p₀) :
    ∃ (wStar : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nw))
      (lamEqStar : EuclideanSpace ℝ (Fin np) → Fin ne → ℝ)
      (muIneqStar : EuclideanSpace ℝ (Fin np) → Fin ni → ℝ)
      (U : Set (EuclideanSpace ℝ (Fin np))) (V : Set (EuclideanSpace ℝ (Fin nw))),
      let sStar : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin (nw + ne + ni)) :=
        fun p ↦ packPrimalDual (wStar p) (WithLp.toLp 2 (lamEqStar p))
          (WithLp.toLp 2 (muIneqStar p))
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ w₀ ∈ V ∧
      IsIsolatedLocalMinOn (fun w ↦ J (w, p₀)) (leConFeasibleSet h g p₀) w₀ ∧
      (∀ lam mu, IsLeConKKTPoint J h g w₀ lam mu p₀ → lam = lam₀ ∧ mu = mu₀) ∧
      wStar p₀ = w₀ ∧ lamEqStar p₀ = lam₀ ∧ muIneqStar p₀ = mu₀ ∧ DifferentiableOn ℝ wStar U ∧
      DifferentiableOn ℝ lamEqStar U ∧ DifferentiableOn ℝ muIneqStar U ∧
      DifferentiableOn ℝ sStar U ∧ HasFDerivAt wStar (fderiv ℝ wStar p₀) p₀ ∧
      HasFDerivAt lamEqStar (fderiv ℝ lamEqStar p₀) p₀ ∧
      HasFDerivAt muIneqStar (fderiv ℝ muIneqStar p₀) p₀ ∧
      HasFDerivAt sStar (fderiv ℝ sStar p₀) p₀ ∧
      (∀ p ∈ U, wStar p ∈ V ∧ leConActiveSet g (wStar p) p = leConActiveSet g w₀ p₀ ∧
        (∀ j, j ∉ leConActiveSet g w₀ p₀ → muIneqStar p j = 0) ∧
        IsLeConKKTPoint J h g (wStar p) (lamEqStar p) (muIneqStar p) p ∧
        HasLeConLICQ h g (wStar p) p ∧ HasLeConStrictComplementarity g (wStar p) (muIneqStar p) p ∧
        HasLeConSSOSC J h g (wStar p) (lamEqStar p) (muIneqStar p) p ∧
        IsIsolatedLocalMinOn (fun w ↦ J (w, p)) (leConFeasibleSet h g p) (wStar p) ∧
        (∀ w ∈ V, ∀ lam mu, IsLeConKKTPoint J h g w lam mu p →
          w = wStar p ∧ lam = lamEqStar p ∧ mu = muIneqStar p)) ∧
      (∃ L_s > 0, ∃ L_v > 0, ∃ δ > 0, ∀ p ∈ Metric.ball p₀ δ,
        ‖wStar p - w₀‖ + ‖lamEqStar p - lam₀‖ + ‖muIneqStar p - mu₀‖ ≤ L_s * ‖p - p₀‖ ∧
        ‖sStar p - sStar p₀‖ ≤ L_s * ‖p - p₀‖ ∧
        |J (wStar p, p) - J (w₀, p₀)| ≤ L_v * ‖p - p₀‖) ∧
      (∀ dp : EuclideanSpace ℝ (Fin np),
        (leConLagrangianSecondDeriv J h g w₀ lam₀ mu₀ p₀ (fderiv ℝ wStar p₀ dp) +
            (∑ i : Fin ne, fderiv ℝ lamEqStar p₀ dp i • fderiv ℝ (fun w ↦ h i (w, p₀)) w₀) +
            (∑ j : Fin ni, fderiv ℝ muIneqStar p₀ dp j • fderiv ℝ (fun w ↦ g j (w, p₀)) w₀) =
          -fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) p₀ dp) ∧
        (∀ i : Fin ne, fderiv ℝ (fun w ↦ h i (w, p₀)) w₀ (fderiv ℝ wStar p₀ dp) =
          -fderiv ℝ (fun p ↦ h i (w₀, p)) p₀ dp) ∧
        (∀ j ∈ leConActiveSet g w₀ p₀, fderiv ℝ (fun w ↦ g j (w, p₀)) w₀ (fderiv ℝ wStar p₀ dp) =
          -fderiv ℝ (fun p ↦ g j (w₀, p)) p₀ dp) ∧
        (∀ j, j ∉ leConActiveSet g w₀ p₀ → fderiv ℝ muIneqStar p₀ dp j = 0)) ∧
      HasFDerivAt (fun p ↦ J (wStar p, p))
        (fderiv ℝ (fun p ↦ leConLagrangian J h g w₀ lam₀ mu₀ p) p₀) p₀ ∧
      (fun p ↦ wStar p - linearSensitivityApprox w₀ (fderiv ℝ wStar p₀) p₀ p) =o[𝓝 p₀]
        fun p ↦ p - p₀ := by
  have hle : (2 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 2 ≤ k + 1)
  exact exists_leCon_kkt_sensitivity_of_licq_ssosc_sc J h g (hf.of_le hle)
    (fun i ↦ (hEq i).of_le hle) (fun j ↦ (hIneq j).of_le hle) hlicq hkkt hstrict hssosc

/-- Compact-domain global Lipschitz bridge from Theorem 3: if
`(wStar, lamStar, muStar)` is a primal-dual KKT branch continuous in `wStar` over a compact set
`K`, and `(J, h, g)` are $C^2$ satisfying LICQ, SC, and SSOSC everywhere on `K`, then `wStar` and
the optimal value `p ↦ J (wStar p, p)` are globally Lipschitz on `K`. -/
theorem lipschitz_solution_and_value_of_kkt_branch_compact
    (J : EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    (h : Fin ne → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    (g : Fin ni → EuclideanSpace ℝ (Fin nw) × EuclideanSpace ℝ (Fin np) → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin np))} (hK : IsCompact K)
    {wStar : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nw)}
    {lamStar : EuclideanSpace ℝ (Fin np) → Fin ne → ℝ}
    {muStar : EuclideanSpace ℝ (Fin np) → Fin ni → ℝ}
    (hw_cont : ContinuousOn wStar K) (hJ : ContDiff ℝ 2 J) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hkkt : ∀ p ∈ K, IsLeConKKTPoint J h g (wStar p) (lamStar p) (muStar p) p)
    (hlicq : ∀ p ∈ K, HasLeConLICQ h g (wStar p) p)
    (hsc : ∀ p ∈ K, HasLeConStrictComplementarity g (wStar p) (muStar p) p)
    (hssosc : ∀ p ∈ K, HasLeConSSOSC J h g (wStar p) (lamStar p) (muStar p) p) :
    ∃ Ls > (0 : ℝ), ∃ Lv > (0 : ℝ), ∀ p ∈ K, ∀ q ∈ K,
      ‖wStar p - wStar q‖ ≤ Ls * ‖p - q‖ ∧
        |J (wStar p, p) - J (wStar q, q)| ≤ Lv * ‖p - q‖ := by
  classical
  let Qp := ParametricNonlinearProgram.ofLeCon J h g
  let φ := fun p ↦ (wStar p, J (wStar p, p))
  obtain ⟨L, hL, hLip⟩ := exists_global_lipschitz_of_local_lipschitzOn_compact hK (φ := φ)
    fun p₀ hp₀ ↦ by
    let w₀ := wStar p₀; let μ₀ := -lamStar p₀; let lam₀ := muStar p₀
    have hkkt₀ := (isKKTPoint_atParam_ofLeCon_iff J h g w₀ (lamStar p₀) lam₀ p₀).2 (hkkt p₀ hp₀)
    have hlicq₀ := (hasLICQ_atParam_ofLeCon_iff J h g w₀ p₀).2 (hlicq p₀ hp₀)
    have hsc₀ := (hasStrictComplementarity_atParam_ofLeCon_iff J h g w₀ lam₀ p₀).2 (hsc p₀ hp₀)
    let A := {j : Fin ni // j ∈ (Qp.atParam p₀).activeSet w₀}
    let Z := EuclideanSpace ℝ (Fin nw) × (Fin ne → ℝ) × (A → ℝ)
    let z₀ : Z := (w₀, μ₀, fun a ↦ lam₀ a.1)
    let G_pz : EuclideanSpace ℝ (Fin np) × Z → _ :=
      fun pz ↦ Qp.activeKKTMap Subtype.val (pz.2, pz.1)
    have hIneqQ : ∀ j, ContDiffAt ℝ 2 (Qp.ineqCon j) (w₀, p₀) := fun j ↦ (hg j).neg.contDiffAt
    have hG_cd : ContDiffAt ℝ 1 G_pz (p₀, z₀) := (Qp.activeKKTMap_contDiffAt Subtype.val
      hJ.contDiffAt (fun i ↦ (hh i).contDiffAt) (fun a ↦ hIneqQ a.1)).comp (p₀, z₀)
        (contDiffAt_snd.prodMk contDiffAt_fst)
    have hG₀ : G_pz (p₀, z₀) = 0 := by
      have hfeas := ((Qp.atParam p₀).isFeasible_iff w₀).1
        (((Qp.atParam p₀).isKKTPoint_iff w₀ μ₀ lam₀).1 hkkt₀).1
      have hsum_lam : ∑ a : A, lam₀ a.1 • fderiv ℝ ((Qp.atParam p₀).ineqCon a.1) w₀ =
          ∑ j : Fin ni, lam₀ j • fderiv ℝ ((Qp.atParam p₀).ineqCon j) w₀ := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun j ↦ j ∈ (Qp.atParam p₀).activeSet w₀)
          (fun _ ↦ by simp) (fun j ↦ lam₀ j • fderiv ℝ ((Qp.atParam p₀).ineqCon j) w₀)]
        exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
          rw [hkkt₀.lam_eq_zero_of_not_mem_activeSet
            (fun hm ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm⟩)), zero_smul]
      dsimp only [G_pz, z₀]; rw [ParametricNonlinearProgram.activeKKTMap_apply]
      exact Prod.ext (hsum_lam ▸ hkkt₀.stationarity) (Prod.ext (funext fun i ↦ hfeas.1 i)
        (funext fun a ↦ ((Qp.atParam p₀).mem_activeSet_iff).1 a.2))
    have hDF_inv : (fderiv ℝ G_pz (p₀, z₀) ∘L .inr ℝ _ Z).IsInvertible := by
      have heq := ((hG_cd.differentiableAt one_ne_zero).hasFDerivAt.comp z₀
        ((hasFDerivAt_const p₀ z₀).prodMk (hasFDerivAt_id z₀))).fderiv
      have hinr : ContinuousLinearMap.prod (0 : Z →L[ℝ] EuclideanSpace ℝ (Fin np)) (.id ℝ Z) =
          .inr ℝ _ Z := ContinuousLinearMap.ext fun _ ↦ rfl
      rw [hinr] at heq; rw [← heq]; exact Qp.activeKKTMap_fst_fderiv_isInvertible Subtype.val
        Subtype.val_injective hJ.contDiffAt (fun i ↦ (hh i).contDiffAt) hIneqQ Subtype.range_coe
        hlicq₀ hkkt₀ ((hssosc p₀ hp₀).to_hasSSOSC J h g) fun _ ↦ rfl
    let zImp := hG_cd.implicitFunction one_ne_zero hDF_inv; let wImp := fun p ↦ (zImp p).1
    let lamImp : EuclideanSpace ℝ (Fin np) → Fin ni → ℝ :=
      fun p j ↦ if hj : j ∈ (Qp.atParam p₀).activeSet w₀ then (zImp p).2.2 ⟨j, hj⟩ else 0
    have hwImp_cd := contDiffAt_fst.comp p₀ (hG_cd.contDiffAt_implicitFunction one_ne_zero hDF_inv)
    have hφImp_cd : ContDiffAt ℝ 1 (fun p ↦ (wImp p, J (wImp p, p))) p₀ :=
      hwImp_cd.prodMk ((hJ.of_le (by norm_num)).contDiffAt.comp p₀ (hwImp_cd.prodMk contDiffAt_id))
    have heqv : ∀ᶠ pz in 𝓝 (p₀, z₀), Qp.activeKKTMap Subtype.val (pz.2, pz.1) = 0 ↔
        zImp pz.1 = pz.2 := by
      filter_upwards [hG_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hDF_inv] with pz h
      change G_pz pz = G_pz (p₀, z₀) ↔ zImp pz.1 = pz.2 at h; rwa [hG₀] at h
    obtain ⟨U₁, hU₁, V₁, hV₁, huniq⟩ := Qp.exists_nhds_unique_isKKTPoint Subtype.val
      Subtype.val_injective hJ.contDiffAt (fun i ↦ (hh i).contDiffAt) hIneqQ Subtype.range_coe
      hlicq₀ hkkt₀ hsc₀ (fun _ ↦ rfl) (wStar := wImp) (muStar := fun p ↦ (zImp p).2.1)
      (lamStar := lamImp) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ a ↦ by simp [lamImp, a.2])
      (fun _ j hj ↦ by simp [lamImp, hj]) heqv
    obtain ⟨Ul, hUl, Ll, hLl, hLipL⟩ := exists_local_lipschitz_of_contDiffAt_one hφImp_cd
    obtain ⟨U₂, hU₂, hK_V₁⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((hw_cont p₀ hp₀).eventually hV₁)
    refine ⟨U₁ ∩ U₂ ∩ Ul, inter_mem (inter_mem hU₁ hU₂) hUl, Ll, hLl, fun p hp q hq ↦ ?_⟩
    have hpw : wStar p = wImp p := (huniq p hp.1.1.1 (wStar p) (hK_V₁ ⟨hp.1.1.2, hp.2⟩)
      (-lamStar p) (muStar p) ((isKKTPoint_atParam_ofLeCon_iff J h g _ _ _ p).2 (hkkt p hp.2))).1
    have hqw : wStar q = wImp q := (huniq q hq.1.1.1 (wStar q) (hK_V₁ ⟨hq.1.1.2, hq.2⟩)
      (-lamStar q) (muStar q) ((isKKTPoint_atParam_ofLeCon_iff J h g _ _ _ q).2 (hkkt q hq.2))).1
    simpa only [φ, hpw, hqw] using hLipL p hp.1.2 q hq.1.2
  refine ⟨L, hL, L, hL, fun p hp q hq ↦ ⟨(le_max_left _ _).trans (hLip p hp q hq), ?_⟩⟩
  simpa only [φ, Prod.snd_sub, Real.norm_eq_abs] using (le_max_right _ _).trans (hLip p hp q hq)

end SensitivityTheorem

/-! ## Section 4.4: 1D Sign Counterexample for the Unnegated KKT Sensitivity RHS -/

section Counterexample

private abbrev R1 := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev proj1 : StrongDual ℝ R1 := EuclideanSpace.proj (𝕜 := ℝ) 0
private lemma proj1_apply (x : R1) : proj1 x = x 0 := rfl

/-- Smooth 1D parametric quadratic program $J(w, p) = \frac{1}{2}\|w - p\|^2$ subject to
$h_0(w, p) = w_0 - p_0 = 0$ on `EuclideanSpace ℝ (Fin 1)` satisfying LICQ, KKT, strict
complementarity, and SSOSC at $p_0 = 0$ with $w^\star(p) = p$, $\lambda^\star(p) = 0$, and
$D_p w^\star(0)(1) = 1$: the negated parameter-derivative sensitivity equations hold, whereas the
unnegated right-hand side fails ($1 \ne -1$). -/
theorem exists_kktMatrixSens_sign_counterexample_fin_one :
    ∃ (J : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (h : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 0 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (w₀ p₀ : EuclideanSpace ℝ (Fin 1)) (lam₀ : Fin 1 → ℝ) (mu₀ : Fin 0 → ℝ)
      (wStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (lamEqStar : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) (dp : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ J ∧ (∀ i, ContDiff ℝ ⊤ (h i)) ∧ HasLeConLICQ h g w₀ p₀ ∧
      IsLeConKKTPoint J h g w₀ lam₀ mu₀ p₀ ∧ HasLeConStrictComplementarity g w₀ mu₀ p₀ ∧
      HasLeConSSOSC J h g w₀ lam₀ mu₀ p₀ ∧
      (∀ p, IsLeConKKTPoint J h g (wStar p) (lamEqStar p) Fin.elim0 p) ∧
      HasFDerivAt wStar (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) p₀ ∧
      fderiv ℝ wStar p₀ dp = dp ∧ dp 0 = 1 ∧
      (leConLagrangianSecondDeriv J h g w₀ lam₀ mu₀ p₀ (fderiv ℝ wStar p₀ dp) +
          (∑ i : Fin 1, fderiv ℝ lamEqStar p₀ dp i • fderiv ℝ (fun w ↦ h i (w, p₀)) w₀) =
        -fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) p₀ dp) ∧
      (fderiv ℝ (fun w ↦ h 0 (w, p₀)) w₀ (fderiv ℝ wStar p₀ dp) =
        -fderiv ℝ (fun p ↦ h 0 (w₀, p)) p₀ dp) ∧
      (leConLagrangianSecondDeriv J h g w₀ lam₀ mu₀ p₀ (fderiv ℝ wStar p₀ dp) +
          (∑ i : Fin 1, fderiv ℝ lamEqStar p₀ dp i • fderiv ℝ (fun w ↦ h i (w, p₀)) w₀) ≠
        fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) p₀ dp) ∧
      (fderiv ℝ (fun w ↦ h 0 (w, p₀)) w₀ (fderiv ℝ wStar p₀ dp) ≠
        fderiv ℝ (fun p ↦ h 0 (w₀, p)) p₀ dp) := by
  let J : R1 × R1 → ℝ := fun wp ↦ (1 / 2 : ℝ) * ‖wp.1 - wp.2‖ ^ 2
  let h : Fin 1 → R1 × R1 → ℝ := fun _ wp ↦ wp.1 0 - wp.2 0
  let g : Fin 0 → R1 × R1 → ℝ := Fin.elim0
  let w₀ : R1 := 0; let p₀ : R1 := 0; let lam₀ : Fin 1 → ℝ := 0; let mu₀ : Fin 0 → ℝ := Fin.elim0
  let wStar : R1 → R1 := id; let lamEqStar : R1 → Fin 1 → ℝ := fun _ ↦ 0; let dp : R1 := !₂[1]
  have hJ_eq : J = fun wp : R1 × R1 ↦ (1 / 2 : ℝ) * (wp.1 0 - wp.2 0) ^ 2 := by
    ext ⟨w, p⟩; simp [J, EuclideanSpace.norm_sq_eq]
  have hcoord : ContDiff ℝ ⊤ (fun wp : R1 × R1 ↦ wp.1 0 - wp.2 0) :=
    (proj1.comp (.fst ℝ R1 R1)).contDiff.sub (proj1.comp (.snd ℝ R1 R1)).contDiff
  have hf_w : ∀ p w : R1, fderiv ℝ (fun y ↦ J (y, p)) w = (w 0 - p 0) • proj1 := fun p w ↦ by
    rw [show (fun y : R1 ↦ J (y, p)) = fun y : R1 ↦ (1 / 2 : ℝ) * (y 0 - p 0) ^ 2 from
      funext fun y ↦ congr_fun hJ_eq (y, p)]
    exact (((proj1.hasFDerivAt.sub_const (p 0)).pow 2).const_mul (1 / 2 : ℝ) |>.congr_fderiv
      (by ext v; simp; ring)).fderiv
  have hh_w : ∀ p w : R1, fderiv ℝ (fun y ↦ h 0 (y, p)) w = proj1 := fun p w ↦
    (proj1.hasFDerivAt.sub_const (p 0)).fderiv
  have hh_p : ∀ w p : R1, fderiv ℝ (fun q ↦ h 0 (w, q)) p = -proj1 := fun w p ↦
    (((hasFDerivAt_const (w 0) p).sub proj1.hasFDerivAt).congr_fderiv (by ext v; simp)).fderiv
  have hlicq : HasLeConLICQ h g w₀ p₀ := by
    rw [hasLeConLICQ_iff_forall_sum_eq_zero]; intro dlam _ _ hsum
    have hsum' : dlam 0 • proj1 = 0 := by simpa [hh_w] using hsum
    have h0' := congr_arg (fun L : StrongDual ℝ R1 ↦ L dp) hsum'
    rw [smul_apply, proj1_apply, show dp 0 = 1 from rfl, smul_eq_mul, mul_one, zero_apply] at h0'
    exact ⟨funext fun i ↦ by fin_cases i; exact h0', funext fun x ↦ Fin.elim0 x⟩
  have hkkt_all : ∀ p, IsLeConKKTPoint J h g (wStar p) (lamEqStar p) Fin.elim0 p := fun p ↦
    (isLeConKKTPoint_iff J h g (wStar p) (lamEqStar p) Fin.elim0 p).2
      ⟨(isLeConFeasible_iff h g (wStar p) p).2 ⟨fun _ ↦ by simp [h, wStar], fun j ↦ Fin.elim0 j⟩,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, by simp [wStar, lamEqStar, hf_w]⟩
  have hkkt₀ : IsLeConKKTPoint J h g w₀ lam₀ mu₀ p₀ := by
    simpa [w₀, p₀, lam₀, mu₀, wStar, lamEqStar, Matrix.empty_eq] using hkkt_all p₀
  have hssosc : HasLeConSSOSC J h g w₀ lam₀ mu₀ p₀ :=
    (hasLeConSSOSC_iff J h g w₀ lam₀ mu₀ p₀).2 fun q hq hne ↦ by
      have hq0 : q 0 = 0 := by
        simpa [hh_w, proj1_apply] using
          (mem_leConStrongActiveKernel_iff h g w₀ mu₀ p₀ q).1 hq |>.1 0
      exact absurd (by ext i; fin_cases i; exact hq0) hne
  have hL_w : (fun y : R1 ↦ fderiv ℝ (fun z ↦ leConLagrangian J h g z lam₀ mu₀ p₀) y) =
      fun y : R1 ↦ (y 0) • proj1 := funext fun y ↦ by
    rw [show (fun z : R1 ↦ leConLagrangian J h g z lam₀ mu₀ p₀) = fun z : R1 ↦ J (z, p₀) from
      funext fun z ↦ by simp [leConLagrangian_apply, lam₀], hf_w]; simp [p₀]
  have hL2 : leConLagrangianSecondDeriv J h g w₀ lam₀ mu₀ p₀ = proj1.smulRight proj1 := by
    rw [leConLagrangianSecondDeriv_def, hL_w]
    simpa [one_smul] using (proj1.hasFDerivAt.smul_const proj1).fderiv
  have hL_wp : fderiv ℝ (fun p ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) p₀ =
      -(proj1.smulRight proj1) := by
    rw [show (fun p : R1 ↦ fderiv ℝ (fun w ↦ leConLagrangian J h g w lam₀ mu₀ p) w₀) =
      fun p : R1 ↦ (-p 0) • proj1 from funext fun p ↦ by
        rw [show (fun w : R1 ↦ leConLagrangian J h g w lam₀ mu₀ p) = fun w : R1 ↦ J (w, p) from
          funext fun w ↦ by simp [leConLagrangian_apply, lam₀], hf_w]; simp [w₀]]
    exact ((proj1.hasFDerivAt.neg.smul_const proj1).congr_fderiv (by ext x v; simp)).fderiv
  have hw_fd : HasFDerivAt wStar (.id ℝ R1) p₀ := hasFDerivAt_id p₀
  have hlam_fd : fderiv ℝ lamEqStar p₀ = 0 := fderiv_const_apply (0 : Fin 1 → ℝ)
  refine ⟨J, h, g, w₀, p₀, lam₀, mu₀, wStar, lamEqStar, dp,
    by rw [hJ_eq]; exact contDiff_const.mul (hcoord.pow 2), fun _ ↦ hcoord, hlicq, hkkt₀,
    (hasLeConStrictComplementarity_iff g w₀ mu₀ p₀).2 fun j _ ↦ Fin.elim0 j, hssosc, hkkt_all,
    hw_fd, by rw [hw_fd.fderiv]; rfl, rfl, by rw [hw_fd.fderiv, hlam_fd, hL2, hL_wp]; simp,
    by rw [hw_fd.fderiv, hh_w, hh_p]; simp, ?_, ?_⟩
  · rw [hw_fd.fderiv, hlam_fd, hL2, hL_wp]
    intro heq; have hv := congr_arg (fun L : StrongDual ℝ R1 ↦ L dp) heq
    simp [show dp 0 = 1 from rfl] at hv; norm_num at hv
  · rw [hw_fd.fderiv, hh_w, hh_p]; intro heq; simp [show dp 0 = 1 from rfl] at heq; norm_num at heq
end Counterexample
end Papers.arxiv_2305_19448
