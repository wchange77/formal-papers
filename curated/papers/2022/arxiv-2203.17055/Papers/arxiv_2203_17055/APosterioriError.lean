module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, Benjamin Unger,
   "Certified machine learning: A posteriori error estimation for physics-informed neural
   networks", arXiv:2203.17055 (v1), https://arxiv.org/abs/2203.17055, DOI:
   https://doi.org/10.1109/IJCNN55064.2022.9892569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17055.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A Posteriori Error Bounds for Physics-Informed Neural Networks

Rigorous a posteriori upper bounds on the machine learning prediction error
$e(t) = x(t) - \hat{x}(t)$ for initial value problems $\dot{x}(t) = f(t, x(t))$,
$x(0) = x_0$:

- `Papers.arxiv_2203_17055.ode_solution_unique`: Uniqueness of solutions under a spatial
  Lipschitz condition (`eq::flow_map`).
- `Papers.arxiv_2203_17055.norm_predictionError_le_timeDepLipschitz`: Time-dependent
  Lipschitz error bound with exponent $\int_0^t \ell(s)\,\mathrm{d}s$ (Remark 3.2).
- `Papers.arxiv_2203_17055.thm_core_result`,
  `Papers.arxiv_2203_17055.thm_core_result_residual_norm`: Core a posteriori error bound
  $\|e(t)\| \le \mathrm{e}^{Lt}\|x_0 - \hat{x}(0)\| + I(t, \delta)$ (`thm::core_result`).
- `Papers.arxiv_2203_17055.linear_isLipschitzRHS`,
  `Papers.arxiv_2203_17055.linear_error_dynamics`,
  `Papers.arxiv_2203_17055.linear_error_variation_of_constants`: Linear error ODE
  $\dot{e}(t) = A e(t) - \mathcal{R}_{\hat{\varphi}}(t)$ and variation-of-constants formula.
- `Papers.arxiv_2203_17055.exists_matrix_exp_growth_bound`,
  `Papers.arxiv_2203_17055.thm_linear_rhs_of_exp_bound`,
  `Papers.arxiv_2203_17055.thm_linear_rhs`: Refined linear error bound (`thm::linear_rhs`).
- `Papers.arxiv_2203_17055.norm_exp_le_cond_mul_exp_spectralAbscissa`,
  `Papers.arxiv_2203_17055.thm_linear_rhs_spectralAbscissa_unitary`: Diagonalizable
  specialization using the spectral abscissa $\alpha(A)$ (`eq::spectral_abscissa`).

## Source correspondence

- `arXiv:2203.17055v1` (`HilU22.tex`), Sections II–III (`eq::flow_map`, `thm::core_result`,
  `eq::fund_lemma_stat`, Remark 3.2, `thm::linear_rhs`, `eq::ode_errorDynamics`,
  `eq::improvedErrLinear`, `eq::spectral_abscissa`, lines 151–276).

## Formalization Notes

- In `arXiv:2203.17055v1` (`HilU22.tex`), `eq::ode_errorDynamics` (line 254) and the subsequent
  variation-of-constants display (line 260) write $+ \mathcal{R}_{\hat{\varphi}}(t)$ instead of
  $- \mathcal{R}_{\hat{\varphi}}(t)$. Since $e(t) = x(t) - \hat{x}(t)$ (`eq::ml_error`) and
  $\mathcal{R}_{\hat{\varphi}}(t) = \dot{\hat{x}}(t) - f(t, \hat{x}(t))$ (`eq::residual`),
  subtracting $\dot{\hat{x}} = A\hat{x} + \mathcal{R}_{\hat{\varphi}}$ from $\dot{x} = Ax$
  yields $\dot{e}(t) = A e(t) - \mathcal{R}_{\hat{\varphi}}(t)$ and
  $e(t) = \mathrm{e}^{At}(x_0 - \hat{x}_0) -
  \int_0^t \exp(A(t-s))\mathcal{R}_{\hat{\varphi}}(s)\,\mathrm{d}s$.
  The norm inequality `eq::improvedErrLinear` (`thm::linear_rhs`) is unaffected.
-/

public section

namespace Papers.arxiv_2203_17055

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### Uniqueness of solutions to the initial value problem -/

/-- Under a uniform spatial Lipschitz condition on $f$, any two classical solutions of the
initial value problem $\dot{x}(t) = f(t, x(t))$, $x(0) = x_0$ agree on $\mathbb{T}$. -/
theorem ode_solution_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tf : WithTop ℝ} {f : ℝ → E → E} {L : ℝ} {x₀ : E} {x₁ x₂ : ℝ → E}
    (hf : IsLipschitzRHS tf f L)
    (hx₁ : IsODESolution tf f x₀ x₁) (hx₂ : IsODESolution tf f x₀ x₂) :
    ∀ t ∈ timeInterval tf, x₁ t = x₂ t := by
  rw [isLipschitzRHS_def] at hf; rw [isODESolution_def] at hx₁ hx₂
  intro t ht
  have ht0 : 0 ≤ t := (mem_timeInterval_iff.mp ht).1
  have hsub : Icc (0 : ℝ) t ⊆ timeInterval tf := Icc_zero_subset_timeInterval ht
  let d : ℝ → E := fun s => x₁ s - x₂ s
  let d' : ℝ → E := fun s => deriv x₁ s - deriv x₂ s
  have hd_cont : ContinuousOn d (Icc (0 : ℝ) t) := fun s hs =>
    ((hx₁.2.1 s (hsub hs)).sub (hx₂.2.1 s (hsub hs))).continuousAt.continuousWithinAt
  have hd_deriv : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt d (d' s) (Ici s) s := fun s hs =>
    ((hx₁.2.1 s (hsub (Ico_subset_Icc_self hs))).hasDerivAt.fun_sub
      (hx₂.2.1 s (hsub (Ico_subset_Icc_self hs))).hasDerivAt).hasDerivWithinAt
  have hd_bound : ∀ s ∈ Ico (0 : ℝ) t, ‖d' s‖ ≤ L * ‖d s‖ := by
    intro s hs
    have hs_mem : s ∈ timeInterval tf := hsub (Ico_subset_Icc_self hs)
    have hdiff : d' s = f s (x₁ s) - f s (x₂ s) := by
      simp [d', hx₁.2.2.2 s hs_mem, hx₂.2.2.2 s hs_mem]
    rw [hdiff]; exact hf.2.2 s hs_mem (x₁ s) (x₂ s)
  exact sub_eq_zero.mp <| eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hd_cont hd_deriv (by simp [d, hx₁.1, hx₂.1]) hd_bound t (right_mem_Icc.mpr ht0)

/-! ### Core a posteriori error bounds -/

private lemma continuousOn_primitive_zero_Icc {g : ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (hg : ContinuousOn g (Icc (0 : ℝ) t)) :
    ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, g s) (Icc (0 : ℝ) t) := by
  have hint : IntegrableOn g (uIcc (0 : ℝ) t) volume := by
    rw [uIcc_of_le ht0]; exact hg.integrableOn_Icc
  simpa [uIcc_of_le ht0] using intervalIntegral.continuousOn_primitive_interval hint

private lemma hasDerivAt_primitive_zero_Ioo {g : ℝ → ℝ} {t r : ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) t)) (hr : r ∈ Ioo (0 : ℝ) t) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g r) r := by
  have hcontOn : ContinuousOn g (Ioo (0 : ℝ) t) := hg.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcontOn r hr)
    (hcontOn.continuousAt (Ioo_mem_nhds hr.1 hr.2))

private lemma norm_sub_zero_le_integral_norm_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {e : ℝ → E} {r : ℝ} (hr0 : 0 ≤ r)
    (he_diff : ∀ s ∈ Icc (0 : ℝ) r, DifferentiableAt ℝ e s)
    (hderiv_cont : ContinuousOn (deriv e) (Icc (0 : ℝ) r)) :
    ‖e r‖ ≤ ‖e 0‖ + ∫ s in (0 : ℝ)..r, ‖deriv e s‖ := by
  rcases eq_or_ne (e r) 0 with her0 | her_ne
  · rw [her0, norm_zero]
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..r, ‖deriv e s‖ :=
      intervalIntegral.integral_nonneg (μ := volume) hr0 fun s _ => norm_nonneg _
    linarith [norm_nonneg (e 0)]
  · obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector ℝ (e r) (norm_ne_zero_iff.mpr her_ne)
    rw [RCLike.ofReal_real_eq_id, id_eq] at hφ_eq
    have hφ_int : IntervalIntegrable (fun s => φ (deriv e s)) volume (0 : ℝ) r :=
      (φ.continuous.comp_continuousOn hderiv_cont).intervalIntegrable_of_Icc hr0
    have hftc : ∫ s in (0 : ℝ)..r, φ (deriv e s) = φ (e r) - φ (e 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs =>
        φ.hasFDerivAt.comp_hasDerivAt s (he_diff s (uIcc_of_le hr0 ▸ hs)).hasDerivAt) hφ_int
    have hφ_e0 : φ (e 0) ≤ ‖e 0‖ :=
      (Real.le_norm_self _).trans ((φ.le_opNorm _).trans_eq (by rw [hφ_norm, one_mul]))
    have hφ_int_le : ∫ s in (0 : ℝ)..r, φ (deriv e s) ≤ ∫ s in (0 : ℝ)..r, ‖deriv e s‖ :=
      intervalIntegral.integral_mono_on hr0 hφ_int
        ((continuous_norm.comp_continuousOn hderiv_cont).intervalIntegrable_of_Icc hr0)
        fun s _ => (Real.le_norm_self _).trans
          ((φ.le_opNorm _).trans_eq (by rw [hφ_norm, one_mul]))
    rw [← hφ_eq]
    linarith

/-- Time-dependent Lipschitz a posteriori error bound: when $\|f(t, x) - f(t, y)\| \le \ell(t)
\|x - y\|$ with continuous $\ell(t) \ge 0$, the prediction error $e(t) = x(t) - \hat{x}(t)$
satisfies $\|e(t)\| \le \mathrm{e}^{L(t)}\|x_0 - \hat{x}(0)\| + \int_0^t
\mathrm{e}^{L(t) - L(s)}\delta(s)\,\mathrm{d}s$ where $L(t) = \int_0^t \ell(u)\,\mathrm{d}u$. -/
theorem norm_predictionError_le_timeDepLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {tf : WithTop ℝ} {f : ℝ → E → E} {ℓ δ : ℝ → ℝ} {x₀ : E} {x xhat : ℝ → E}
    (hf : IsTimeDepLipschitzRHS tf f ℓ)
    (hx : IsODESolution tf f x₀ x) (hxhat : IsSmoothCandidate tf xhat)
    (hδ_cont : ContinuousOn δ (timeInterval tf))
    (hδ : ∀ s ∈ timeInterval tf, ‖odeResidual f xhat s‖ ≤ δ s) :
    ∀ t ∈ timeInterval tf,
      ‖predictionError x xhat t‖ ≤
        Real.exp (∫ u in (0 : ℝ)..t, ℓ u) * ‖x₀ - xhat 0‖ +
          ∫ s in (0 : ℝ)..t,
            Real.exp ((∫ u in (0 : ℝ)..t, ℓ u) - ∫ u in (0 : ℝ)..s, ℓ u) * δ s := by
  rw [isTimeDepLipschitzRHS_def] at hf
  rw [isODESolution_def] at hx
  rw [isSmoothCandidate_def] at hxhat
  intro t ht
  have ht0 : 0 ≤ t := (mem_timeInterval_iff.mp ht).1
  have hsub : Icc (0 : ℝ) t ⊆ timeInterval tf := Icc_zero_subset_timeInterval ht
  let e : ℝ → E := predictionError x xhat
  let L_int : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..r, ℓ u
  let U : ℝ → ℝ := fun r =>
    ‖x₀ - xhat 0‖ + (∫ s in (0 : ℝ)..r, δ s) + ∫ s in (0 : ℝ)..r, ℓ s * ‖e s‖
  have hℓ_cont : ContinuousOn ℓ (Icc (0 : ℝ) t) := hf.2.1.mono hsub
  have hδ_cont' : ContinuousOn δ (Icc (0 : ℝ) t) := hδ_cont.mono hsub
  have he_eq : e = fun u => x u - xhat u := funext fun u => predictionError_apply x xhat u
  have he_diff : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ e s := fun s hs => by
    rw [he_eq]; exact (hx.2.1 s (hsub hs)).sub (hxhat.1 s (hsub hs))
  have he_cont : ContinuousOn e (Icc (0 : ℝ) t) := fun s hs =>
    (he_diff s hs).continuousAt.continuousWithinAt
  have hℓe_cont : ContinuousOn (fun s => ℓ s * ‖e s‖) (Icc (0 : ℝ) t) :=
    hℓ_cont.mul (continuous_norm.comp_continuousOn he_cont)
  have hderiv_e_pt : ∀ s ∈ Icc (0 : ℝ) t, deriv e s = deriv x s - deriv xhat s := by
    intro s hs
    rw [he_eq]
    exact ((hx.2.1 s (hsub hs)).hasDerivAt.fun_sub (hxhat.1 s (hsub hs)).hasDerivAt).deriv
  have hderiv_e_cont : ContinuousOn (deriv e) (Icc (0 : ℝ) t) :=
    ((hx.2.2.1.sub hxhat.2).mono hsub).congr hderiv_e_pt
  have he_le_U : ∀ r ∈ Icc (0 : ℝ) t, ‖e r‖ ≤ U r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hsub_r : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_right hr.2
    have her_le := norm_sub_zero_le_integral_norm_deriv hr0
      (fun s hs => he_diff s (hsub_r hs)) (hderiv_e_cont.mono hsub_r)
    have he0_norm : ‖e 0‖ = ‖x₀ - xhat 0‖ := by simp [e, predictionError_apply, hx.1]
    have hpt : ∀ s ∈ Icc (0 : ℝ) r, ‖deriv e s‖ ≤ δ s + ℓ s * ‖e s‖ := by
      intro s hs
      have hs_mem : s ∈ timeInterval tf := hsub (hsub_r hs)
      rw [hderiv_e_pt s (hsub_r hs), hx.2.2.2 s hs_mem]
      calc ‖f s (x s) - deriv xhat s‖
        _ = ‖(f s (x s) - f s (xhat s)) - odeResidual f xhat s‖ := by
            rw [odeResidual_apply]; congr 1; abel
        _ ≤ ‖f s (x s) - f s (xhat s)‖ + ‖odeResidual f xhat s‖ := norm_sub_le _ _
        _ ≤ ℓ s * ‖x s - xhat s‖ + δ s :=
            add_le_add (hf.2.2.2 s hs_mem (x s) (xhat s)) (hδ s hs_mem)
        _ = δ s + ℓ s * ‖e s‖ := by simp [e, predictionError_apply, add_comm]
    have hi1 : IntervalIntegrable (fun s => ‖deriv e s‖) volume (0 : ℝ) r :=
      ((continuous_norm.comp_continuousOn hderiv_e_cont).mono hsub_r).intervalIntegrable_of_Icc hr0
    have hi2 : IntervalIntegrable δ volume (0 : ℝ) r :=
      (hδ_cont'.mono hsub_r).intervalIntegrable_of_Icc hr0
    have hi3 : IntervalIntegrable (fun s => ℓ s * ‖e s‖) volume (0 : ℝ) r :=
      (hℓe_cont.mono hsub_r).intervalIntegrable_of_Icc hr0
    have hint_le : ∫ s in (0 : ℝ)..r, ‖deriv e s‖ ≤
        (∫ s in (0 : ℝ)..r, δ s) + ∫ s in (0 : ℝ)..r, ℓ s * ‖e s‖ :=
      (intervalIntegral.integral_mono_on hr0 hi1 (hi2.add hi3) hpt).trans_eq
        (intervalIntegral.integral_add hi2 hi3)
    dsimp only [U]; linarith [he0_norm]
  have hL_cont := continuousOn_primitive_zero_Icc ht0 hℓ_cont
  have hU_cont : ContinuousOn U (Icc (0 : ℝ) t) :=
    (continuousOn_const.add (continuousOn_primitive_zero_Icc ht0 hδ_cont')).add
      (continuousOn_primitive_zero_Icc ht0 hℓe_cont)
  have hwt_cont : ContinuousOn (fun s => Real.exp (-L_int s) * δ s) (Icc (0 : ℝ) t) :=
    (Real.continuous_exp.comp_continuousOn hL_cont.neg).mul hδ_cont'
  let Φ : ℝ → ℝ := fun r => Real.exp (-L_int r) * U r - ∫ s in (0 : ℝ)..r, Real.exp (-L_int s) * δ s
  have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) t) :=
    ((Real.continuous_exp.comp_continuousOn hL_cont.neg).mul hU_cont).sub
      (continuousOn_primitive_zero_Icc ht0 hwt_cont)
  have hΦ_deriv : ∀ r ∈ interior (Icc (0 : ℝ) t),
      HasDerivAt Φ (Real.exp (-L_int r) * ℓ r * (‖e r‖ - U r)) r := by
    intro r hr
    rw [interior_Icc] at hr
    have hdExp : HasDerivAt (fun u => Real.exp (-L_int u)) (Real.exp (-L_int r) * (-ℓ r)) r :=
      (hasDerivAt_primitive_zero_Ioo hℓ_cont hr).neg.exp
    have hdU : HasDerivAt U (δ r + ℓ r * ‖e r‖) r := by
      have hd01 := (hasDerivAt_const r ‖x₀ - xhat 0‖).fun_add
        (hasDerivAt_primitive_zero_Ioo hδ_cont' hr)
      simpa [U] using hd01.fun_add (hasDerivAt_primitive_zero_Ioo hℓe_cont hr)
    refine ((hdExp.mul hdU).fun_sub (hasDerivAt_primitive_zero_Ioo hwt_cont hr)).congr_deriv ?_
    ring
  have hΦ_anti : AntitoneOn Φ (Icc (0 : ℝ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) t) hΦ_cont
      (fun r hr => (hΦ_deriv r hr).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
    rw [(hΦ_deriv r hr).deriv]; rw [interior_Icc] at hr
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le (hf.2.2.1 r (hsub (Ioo_subset_Icc_self hr))))
      (sub_nonpos.mpr (he_le_U r (Ioo_subset_Icc_self hr)))
  have hΦ_le : Φ t ≤ ‖x₀ - xhat 0‖ := by
    have h0 : Φ 0 = ‖x₀ - xhat 0‖ := by simp [Φ, L_int, U]
    exact h0 ▸ hΦ_anti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  have hUt_le : U t ≤ Real.exp (L_int t) * ‖x₀ - xhat 0‖ +
      ∫ s in (0 : ℝ)..t, Real.exp (L_int t - L_int s) * δ s := by
    have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hΦ_le) (Real.exp_pos (L_int t)).le
    have hcancel : Real.exp (L_int t) * (Real.exp (-L_int t) * U t) = U t := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hcancel, mul_add, ← intervalIntegral.integral_const_mul] at hmul
    refine hmul.trans_eq ?_
    congr 1
    exact intervalIntegral.integral_congr fun s _ => by
      rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  exact (he_le_U t (right_mem_Icc.mpr ht0)).trans hUt_le

/-- Core a posteriori error bound: under a uniform spatial Lipschitz condition with constant
$L > 0$ and continuous residual envelope $\delta$ satisfying $\|\mathcal{R}_{\hat{\varphi}}(s)\|
\le \delta(s)$, the prediction error obeys
$\|e(t)\| \le \mathrm{e}^{Lt}\|x_0 - \hat{x}(0)\| + I(t, \delta)$ for all $t \in \mathbb{T}$. -/
theorem thm_core_result {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tf : WithTop ℝ} {f : ℝ → E → E} {L : ℝ} {δ : ℝ → ℝ} {x₀ : E} {x xhat : ℝ → E}
    (hf : IsLipschitzRHS tf f L)
    (hx : IsODESolution tf f x₀ x) (hxhat : IsSmoothCandidate tf xhat)
    (hδ_cont : ContinuousOn δ (timeInterval tf))
    (hδ : ∀ s ∈ timeInterval tf, ‖odeResidual f xhat s‖ ≤ δ s) :
    ∀ t ∈ timeInterval tf,
      ‖predictionError x xhat t‖ ≤ Real.exp (L * t) * ‖x₀ - xhat 0‖ + errorIntegral L δ t := by
  intro t ht
  have htd := norm_predictionError_le_timeDepLipschitz hf.toTimeDep hx hxhat hδ_cont hδ t ht
  rw [errorIntegral_def]
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ L, sub_zero, ← mul_sub] using htd

/-- Specialization of the core a posteriori error bound using the residual norm itself,
$\delta(t) = \|\mathcal{R}_{\hat{\varphi}}(t)\|$. -/
theorem thm_core_result_residual_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tf : WithTop ℝ} {f : ℝ → E → E} {L : ℝ} {x₀ : E} {x xhat : ℝ → E}
    (hf : IsLipschitzRHS tf f L)
    (hx : IsODESolution tf f x₀ x) (hxhat : IsSmoothCandidate tf xhat) :
    ∀ t ∈ timeInterval tf,
      ‖predictionError x xhat t‖ ≤
        Real.exp (L * t) * ‖x₀ - xhat 0‖ + errorIntegral L (fun s => ‖odeResidual f xhat s‖) t := by
  have hf' := (isLipschitzRHS_def tf f L).mp hf
  have hxhat' := (isSmoothCandidate_def tf xhat).mp hxhat
  have hxhat_cont : ContinuousOn xhat (timeInterval tf) := fun s hs =>
    (hxhat'.1 s hs).continuousAt.continuousWithinAt
  have hf_xhat_cont : ContinuousOn (fun s => f s (xhat s)) (timeInterval tf) :=
    hf'.2.1.comp (continuousOn_id.prodMk hxhat_cont) fun s hs => ⟨hs, mem_univ _⟩
  have hres_cont : ContinuousOn (fun s => ‖odeResidual f xhat s‖) (timeInterval tf) := by
    simp only [odeResidual_apply]
    exact continuous_norm.comp_continuousOn (hxhat'.2.sub hf_xhat_cont)
  exact thm_core_result hf hx hxhat hres_cont (fun _ _ => le_rfl)

/-! ### Linear time-invariant right-hand sides and refined semigroup bounds -/

/-- A linear time-invariant right-hand side $f(t, x) = A x$ on $\mathbb{R}^n$ satisfies the
uniform Lipschitz condition with constant $\max\{\|A\|, 1\} > 0$. -/
theorem linear_isLipschitzRHS {n : ℕ} (tf : WithTop ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLipschitzRHS tf
      (fun _ (x : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x)
      (max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ 1) := by
  rw [isLipschitzRHS_def]
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp continuous_snd).continuousOn, ?_⟩
  intro _ _ x y
  rw [← map_sub]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- For a linear time-invariant system $\dot{x}(t) = A x(t)$, the prediction error
$e(t) = x(t) - \hat{x}(t)$ solves the inhomogeneous linear ODE
$\dot{e}(t) = A e(t) - \mathcal{R}_{\hat{\varphi}}(t)$, $e(0) = x_0 - \hat{x}(0)$. -/
theorem linear_error_dynamics {n : ℕ} {tf : WithTop ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x xhat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsODESolution tf
      (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y) x₀ x)
    (hxhat : IsSmoothCandidate tf xhat) :
    IsODESolution tf
      (fun t e =>
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) e -
          odeResidual
            (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y)
            xhat t)
      (x₀ - xhat 0) (predictionError x xhat) := by
  rw [isODESolution_def] at hx ⊢; rw [isSmoothCandidate_def] at hxhat
  have he_eq : predictionError x xhat = fun u => x u - xhat u :=
    funext fun u => predictionError_apply x xhat u
  rw [he_eq]
  refine ⟨by simp [hx.1], fun t ht => (hx.2.1 t ht).sub (hxhat.1 t ht),
    (hx.2.2.1.sub hxhat.2).congr fun t ht =>
      ((hx.2.1 t ht).hasDerivAt.fun_sub (hxhat.1 t ht).hasDerivAt).deriv, fun t ht => ?_⟩
  rw [((hx.2.1 t ht).hasDerivAt.fun_sub (hxhat.1 t ht).hasDerivAt).deriv,
    hx.2.2.2 t ht, odeResidual_apply, map_sub]
  abel

private lemma continuousOn_odeResidual_linear {n : ℕ} {tf : WithTop ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) {xhat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxhat : IsSmoothCandidate tf xhat) :
    ContinuousOn
      (odeResidual
        (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y)
        xhat)
      (timeInterval tf) := by
  have hxhat' := (isSmoothCandidate_def tf xhat).mp hxhat
  have heq :
      odeResidual (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y)
          xhat = fun s => deriv xhat s - (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (xhat s) :=
    funext fun s => odeResidual_apply _ xhat s
  rw [heq]
  exact hxhat'.2.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp_continuousOn
    fun s hs => (hxhat'.1 s hs).continuousAt.continuousWithinAt)

/-- Variation-of-constants representation for the prediction error of a linear time-invariant
system $\dot{x}(t) = A x(t)$:
$e(t) = \mathrm{e}^{At}(x_0 - \hat{x}(0)) - \int_0^t \mathrm{e}^{A(t-s)}
\mathcal{R}_{\hat{\varphi}}(s)\,\mathrm{d}s$. -/
theorem linear_error_variation_of_constants {n : ℕ} {tf : WithTop ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x xhat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsODESolution tf
      (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y) x₀ x)
    (hxhat : IsSmoothCandidate tf xhat) :
    ∀ t ∈ timeInterval tf,
      predictionError x xhat t =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))) (x₀ - xhat 0) -
          ∫ s in (0 : ℝ)..t,
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • A)))
              (odeResidual
                (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y)
                xhat s) := by
  have herr := (isODESolution_def _ _ _ _).mp (linear_error_dynamics A hx hxhat)
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let e : ℝ → EuclideanSpace ℝ (Fin n) := predictionError x xhat
  let r : ℝ → EuclideanSpace ℝ (Fin n) := odeResidual (fun _ y => T y) xhat
  have hexp_clm : ∀ u : ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (u • A)) = NormedSpace.exp (u • T) :=
    fun u => by rw [Matrix.toEuclideanCLM_exp_rclike, map_smul]
  intro t ht
  have ht0 : 0 ≤ t := (mem_timeInterval_iff.mp ht).1
  have hsub : Icc (0 : ℝ) t ⊆ timeInterval tf := Icc_zero_subset_timeInterval ht
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s => NormedSpace.exp ((t - s) • T) (e s)
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt g (-NormedSpace.exp ((t - s) • T) (r s)) s := by
    intro s hs
    have hs_mem : s ∈ timeInterval tf := hsub hs
    have hde : HasDerivAt e (T (e s) - r s) s := by
      simpa [e, r, T, herr.2.2.2 s hs_mem] using (herr.2.1 s hs_mem).hasDerivAt
    have hd_sub : HasDerivAt (fun u => t - u) (-1) s := by
      simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
    have hd_exp : HasDerivAt (fun u => NormedSpace.exp ((t - u) • T))
        ((-1 : ℝ) • (NormedSpace.exp ((t - s) • T) * T)) s :=
      (hasDerivAt_exp_smul_const T (t - s)).scomp s hd_sub
    refine (hd_exp.clm_apply hde).congr_deriv ?_
    simp only [neg_smul, one_smul, neg_apply]
    change -NormedSpace.exp ((t - s) • T) (T (e s)) +
      NormedSpace.exp ((t - s) • T) (T (e s) - r s) = -NormedSpace.exp ((t - s) • T) (r s)
    rw [map_sub]; abel
  have hint_cont :
      ContinuousOn (fun s => -NormedSpace.exp ((t - s) • T) (r s)) (Icc (0 : ℝ) t) := by
    have hexp_cont : Continuous fun s : ℝ => NormedSpace.exp ((t - s) • T) :=
      (differentiable_exp_smul_const ℝ T).continuous.comp (continuous_const.sub continuous_id)
    exact (hexp_cont.continuousOn.clm_apply
      ((continuousOn_odeResidual_linear A hxhat).mono hsub)).neg
  have hftc : ∫ s in (0 : ℝ)..t, -NormedSpace.exp ((t - s) • T) (r s) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hg_deriv s (uIcc_of_le ht0 ▸ hs)) (hint_cont.intervalIntegrable_of_Icc ht0)
  rw [intervalIntegral.integral_neg] at hftc
  have hgt : g t = e t := by simp [g]
  have hg0 : g 0 = NormedSpace.exp (t • T) (x₀ - xhat 0) := by
    have he0 : e 0 = x₀ - xhat 0 := herr.1
    simp [g, he0]
  have heq_t : e t = NormedSpace.exp (t • T) (x₀ - xhat 0) -
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • T) (r s) := by
    rw [hgt, hg0] at hftc
    have h1 := sub_eq_iff_eq_add'.mp hftc.symm
    rwa [← sub_eq_add_neg] at h1
  simpa only [hexp_clm, e, r, T] using heq_t

/-- Existence of exponential semigroup growth constants $\alpha \in \mathbb{R}$ and $\beta > 0$
such that $\|\exp(t A)\| \le \beta \mathrm{e}^{\alpha t}$ for all $t \ge 0$. -/
theorem exists_matrix_exp_growth_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ α : ℝ, ∃ β : ℝ, 0 < β ∧ ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ β * Real.exp (α * t) :=
  ⟨A.reactivity, 1, zero_lt_one, fun t ht => by
    simpa [mul_comm t] using Matrix.l2_opNorm_exp_le_exp_smul_reactivity A ht⟩

/-- Quantitative linear a posteriori error bound for any semigroup growth parameters
$(\alpha, \beta)$ with $\beta \ge 0$ and $\|\exp(tA)\| \le \beta \mathrm{e}^{\alpha t}$ for
$t \ge 0$. -/
theorem thm_linear_rhs_of_exp_bound {n : ℕ} {tf : WithTop ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    {α β : ℝ} (hβ : 0 ≤ β)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ β * Real.exp (α * t))
    {δ : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x xhat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsODESolution tf
      (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y) x₀ x)
    (hxhat : IsSmoothCandidate tf xhat)
    (hδ_cont : ContinuousOn δ (timeInterval tf))
    (hδ : ∀ s ∈ timeInterval tf,
      ‖odeResidual
        (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y)
        xhat s‖ ≤ δ s) :
    ∀ t ∈ timeInterval tf,
      ‖predictionError x xhat t‖ ≤
        β * (Real.exp (α * t) * ‖x₀ - xhat 0‖ + errorIntegral α δ t) := by
  intro t ht
  have ht0 : 0 ≤ t := (mem_timeInterval_iff.mp ht).1
  have hsub : Icc (0 : ℝ) t ⊆ timeInterval tf := Icc_zero_subset_timeInterval ht
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let r := odeResidual (fun _ y => T y) xhat
  rw [linear_error_variation_of_constants A hx hxhat t ht, errorIntegral_def]
  have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))) (x₀ - xhat 0)‖ ≤
      (β * Real.exp (α * t)) * ‖x₀ - xhat 0‖ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))).le_opNorm _).trans
      (by rw [Matrix.l2_opNorm_toEuclideanCLM]
          exact mul_le_mul_of_nonneg_right (hexp t ht0) (norm_nonneg _))
  have hint_cont : ContinuousOn
      (fun s => ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • A))) (r s)‖)
      (Icc (0 : ℝ) t) := by
    have hclm_cont : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
    have hexp_cont : Continuous fun s : ℝ =>
        Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • A)) :=
      hclm_cont.comp
        ((differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id))
    exact continuous_norm.comp_continuousOn
      (hexp_cont.continuousOn.clm_apply ((continuousOn_odeResidual_linear A hxhat).mono hsub))
  have h2 : ‖∫ s in (0 : ℝ)..t,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • A))) (r s)‖ ≤
      β * ∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * δ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm ht0).trans ?_
    refine intervalIntegral.integral_mono_on ht0 (hint_cont.intervalIntegrable_of_Icc ht0)
      ((continuousOn_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
        (hδ_cont.mono hsub))).intervalIntegrable_of_Icc ht0) fun s hs => ?_
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • A))).le_opNorm _).trans <| by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact (mul_le_mul (hexp (t - s) (sub_nonneg.mpr hs.2)) (hδ s (hsub hs))
        (norm_nonneg _) (mul_nonneg hβ (Real.exp_pos _).le)).trans_eq (by ring)
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Refined linear a posteriori error theorem: for any linear time-invariant system
$\dot{x}(t) = A x(t)$, there exist $\alpha \in \mathbb{R}$ and $\beta > 0$ such that
$\|e(t)\| \le \beta (\mathrm{e}^{\alpha t}\|x_0 - \hat{x}(0)\| +
\int_0^t \mathrm{e}^{\alpha(t-s)}\delta(s)\,\mathrm{d}s)$. -/
theorem thm_linear_rhs {n : ℕ} {tf : WithTop ℝ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ α : ℝ, ∃ β : ℝ, 0 < β ∧
      ∀ {δ : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x xhat : ℝ → EuclideanSpace ℝ (Fin n)},
        IsODESolution tf
          (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y) x₀ x →
        IsSmoothCandidate tf xhat →
        ContinuousOn δ (timeInterval tf) →
        (∀ s ∈ timeInterval tf,
          ‖odeResidual
            (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y)
            xhat s‖ ≤ δ s) →
        ∀ t ∈ timeInterval tf,
          ‖predictionError x xhat t‖ ≤
            β * (Real.exp (α * t) * ‖x₀ - xhat 0‖ + errorIntegral α δ t) := by
  obtain ⟨α, β, hβ, hexp⟩ := exists_matrix_exp_growth_bound A
  exact ⟨α, β, hβ, fun hx hxhat hδ_cont hδ =>
    thm_linear_rhs_of_exp_bound A hβ.le hexp hx hxhat hδ_cont hδ⟩

/-! ### Spectral abscissa bound for diagonalizable linear systems -/

/-- For a diagonalizable real matrix $P^{-1} A P = \mathrm{diag}(d_1, \dots, d_n)$ over
$\mathbb{C}$, the matrix exponential satisfies $\|\exp(t A)\| \le \|P\|\,\|P^{-1}\|
\mathrm{e}^{t \alpha(A)}$ for all $t \ge 0$, where $\alpha(A)$ is the spectral abscissa. -/
theorem norm_exp_le_cond_mul_exp_spectralAbscissa {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ)
    (hdiag : (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.toComplex * (P : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal d)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ ≤
      (‖(P : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖) *
        Real.exp (t * A.spectralAbscissa) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  have hA_conj : A.toComplex =
      (P : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    have h1 : (P : Matrix (Fin n) (Fin n) ℂ) *
        ((↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.toComplex * (P : Matrix (Fin n) (Fin n) ℂ)) *
        (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) = A.toComplex := by simp [Matrix.mul_assoc]
    rw [← h1, hdiag]
  have hexp_eq : NormedSpace.exp ((t : ℂ) • A.toComplex) =
      (P : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i => NormedSpace.exp ((t : ℂ) * d i)) *
        (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hA_conj, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul,
      NormedSpace.exp_units_conj, Matrix.exp_diagonal]
    have hpi : NormedSpace.exp ((t : ℂ) • d) = fun i => NormedSpace.exp ((t : ℂ) * d i) :=
      funext fun i => by simp [Pi.smul_apply]
    rw [hpi]
  have hspec_mem : ∀ i : Fin n, d i ∈ spectrum ℂ A.toComplex := by
    intro i
    rw [Matrix.mem_spectrum_iff_charpoly_eval_eq_zero]
    have hchar : A.toComplex.charpoly = (Matrix.diagonal d).charpoly := by
      have hc := Matrix.charpoly_units_conj P⁻¹ A.toComplex
      rw [Matrix.inv_eq_right_inv (by simp : (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * ↑P = 1)] at hc
      rw [← hdiag, hc]
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hdiag_norm : ‖fun i => NormedSpace.exp ((t : ℂ) * d i)‖ ≤
      Real.exp (t * A.spectralAbscissa) := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => ?_
    rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (Matrix.re_le_spectralAbscissa (hspec_mem i)) ht
  have htoC : (t • A).toComplex = (t : ℂ) • A.toComplex := by
    simpa using Matrix.toComplex_smul_real t A
  have hmul_norm : ‖(P : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i => NormedSpace.exp ((t : ℂ) * d i)) *
      (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖ ≤
      (‖(P : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖) *
        ‖fun i => NormedSpace.exp ((t : ℂ) * d i)‖ :=
    (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans_eq <| by
        rw [Matrix.l2_opNorm_diagonal]; ring
  rw [← Matrix.l2_opNorm_toComplex, Matrix.toComplex_exp, htoC, hexp_eq]
  exact hmul_norm.trans
    (mul_le_mul_of_nonneg_left hdiag_norm (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Spectral abscissa error bound for a linear system diagonalizable by a well-conditioned
eigenbasis with $\|P\| \le 1$ and $\|P^{-1}\| \le 1$, attaining $\beta = 1$ and
$\alpha = \alpha(A)$. -/
theorem thm_linear_rhs_spectralAbscissa_unitary {n : ℕ} {tf : WithTop ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ)
    (hdiag : (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.toComplex * (P : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal d)
    (hP : ‖(P : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1)
    (hPinv : ‖(↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1)
    {δ : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x xhat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsODESolution tf
      (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y) x₀ x)
    (hxhat : IsSmoothCandidate tf xhat)
    (hδ_cont : ContinuousOn δ (timeInterval tf))
    (hδ : ∀ s ∈ timeInterval tf,
      ‖odeResidual
        (fun _ (y : EuclideanSpace ℝ (Fin n)) => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y)
        xhat s‖ ≤ δ s) :
    ∀ t ∈ timeInterval tf,
      ‖predictionError x xhat t‖ ≤
        1 * (Real.exp (A.spectralAbscissa * t) * ‖x₀ - xhat 0‖ +
          errorIntegral A.spectralAbscissa δ t) := by
  refine thm_linear_rhs_of_exp_bound A zero_le_one (fun t ht => ?_) hx hxhat hδ_cont hδ
  have hcond : ‖(P : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
    nlinarith [norm_nonneg (P : Matrix (Fin n) (Fin n) ℂ),
      norm_nonneg (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)]
  rw [mul_comm A.spectralAbscissa t]
  exact (norm_exp_le_cond_mul_exp_spectralAbscissa A P d hdiag ht).trans
    (mul_le_mul_of_nonneg_right hcond (Real.exp_pos _).le)

end Papers.arxiv_2203_17055
