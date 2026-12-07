module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoji Toyota and Yuto Miyatake, "Bayesian
   Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering",
   arXiv:2607.26552v1
   (2026-07-29), https://arxiv.org/abs/2607.26552v1. Original paper copyright (c) 2026 the
   author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.Probability.Tightness
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.Variational

/-!
# Markov Prior on Discretization Error Mean and Convergence Rate

Formalization of Section 3 and Appendix C of Shoji Toyota and Yuto Miyatake,
*Bayesian Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering*
(`arXiv:2607.26552v1`), covering:
- Section 3.1: local and global discretization errors, one-step global error decomposition,
  the Banach-space integral Mean Value Theorem, and first-order Taylor/variational expansions of
  the exact ODE flow justifying Eq. (14);
- Sections 3.2–3.3 and Appendix C: the Markov prior recursion Eq. (15) on operator-valued and
  matrix-valued transitions, the expectation bound `norm_markovPriorState_expectation_le`, Markov
  tail bounds, the uniform convergence-in-probability rate $\mu_{t_i} =
  \mathcal{O}_p(h^{\min(a,b)})$
  of Theorem 3.1 (using the intended normed Condition (II) `‖L m‖ ≤ C_L * h ^ (a + 1)` and
  denominator `C_M`, together with `IsTightFamily` specializations), and verification of
  Condition (I) for Gaussian scalar multiples of the identity.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_26552`:

- `localError`, `localError_eq_neg_localTruncationDefect`, `globalError`, `globalError_succ_eq`,
  `sub_eq_integral_fderiv`, `norm_flowOfLipschitz_sub_taylor1_le`,
  `fderiv_flowOfLipschitz_sub_taylor1_isLittleO`, `globalError_succ_eq_integral_fderiv`.
- `markovPriorState`, `markovPriorMatrixState`, `ofLp_markovPriorMatrixState_succ`,
  `norm_markovPriorState_expectation_le`, `norm_markovPriorMatrixState_expectation_le`,
  `prob_markovPriorState_div_ge_le`, `prob_markovPriorMatrixState_div_ge_le`,
  `tendsto_sup_prob_markovPriorState`, `tendsto_sup_prob_markovPriorMatrixState`,
  `isTightFamily_markovPriorState`, `isTightFamily_markovPriorMatrixState`,
  `integrable_norm_one_sub_scalarGaussian`, `expectation_norm_one_sub_scalarGaussian_le`.

## Source correspondence

- Section 3.1 (Local Propagation of the Global Error):
  - Local and global error definitions and one-step decomposition: `localError`,
    `localError_eq_neg_localTruncationDefect`, `globalError`, `globalError_succ_eq`.
  - Mean Value Theorem and Eq. (14) flow expansions: `sub_eq_integral_fderiv`,
    `norm_flowOfLipschitz_sub_taylor1_le`, `fderiv_flowOfLipschitz_sub_taylor1_isLittleO`,
    `globalError_succ_eq_integral_fderiv`.
- Sections 3.2–3.3 (Eqs. (15)–(16), Theorem 3.1): `markovPriorState`, `markovPriorMatrixState`,
  `tendsto_sup_prob_markovPriorState`, `tendsto_sup_prob_markovPriorMatrixState`,
  `isTightFamily_markovPriorState`, `isTightFamily_markovPriorMatrixState`.
- Section 4 (`M_{i,j} = m_{i,j} I`, `m_{i,j} ~ N(α, β²)`):
  `integrable_norm_one_sub_scalarGaussian`, `expectation_norm_one_sub_scalarGaussian_le`.
- Appendix C (Proof of Theorem 3.1): `norm_markovPriorState_expectation_le`,
  `norm_markovPriorMatrixState_expectation_le`, `prob_markovPriorState_div_ge_le`,
  `prob_markovPriorMatrixState_div_ge_le`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26552

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### Section 3.1: Local Propagation of the Global Error -/

section Algebraic

variable {E : Type*} [AddCommGroup E]

/-- Single-step local discretization error `L(h, x) = φ h x - ψ h x` between exact flow `φ` and
numerical solver `ψ`. -/
def localError (φ ψ : ℝ → E → E) (h : ℝ) (x : E) : E := φ h x - ψ h x

/-- Definitional unfolding of `localError`. -/
lemma localError_def (φ ψ : ℝ → E → E) :
    localError φ ψ = fun h x ↦ φ h x - ψ h x := rfl

/-- Evaluation formula for `localError`. -/
@[simp, grind =] lemma localError_apply (φ ψ : ℝ → E → E) (h : ℝ) (x : E) :
    localError φ ψ h x = φ h x - ψ h x := rfl

/-- The local error `φ h x - ψ h x` is the negation of `localTruncationDefect ψ φ h x`. -/
theorem localError_eq_neg_localTruncationDefect (φ ψ : ℝ → E → E) (h : ℝ) (x : E) :
    localError φ ψ h x = -localTruncationDefect ψ φ h x := by
  simp [localError_apply, localTruncationDefect_apply]

/-- Global discretization error `G = xExact - xNum` between exact and numerical states. -/
def globalError (xExact xNum : E) : E := xExact - xNum

/-- Definitional unfolding of `globalError`. -/
lemma globalError_def (xExact xNum : E) :
    globalError xExact xNum = xExact - xNum := rfl

/-- Evaluation formula for `globalError`. -/
@[simp, grind =] lemma globalError_apply (xExact xNum : E) :
    globalError xExact xNum = xExact - xNum := rfl

/-- One-step decomposition of the global error: if `xExact' = φ h xExact` and `xNum' = ψ h xNum`,
then `globalError xExact' xNum' = (φ h xExact - φ h xNum) + localError φ ψ h xNum`. -/
theorem globalError_succ_eq (φ ψ : ℝ → E → E) (h : ℝ) {xExact xNum xExact' xNum' : E}
    (hxExact : xExact' = φ h xExact) (hxNum : xNum' = ψ h xNum) :
    globalError xExact' xNum' = (φ h xExact - φ h xNum) + localError φ ψ h xNum := by
  rw [hxExact, hxNum, globalError_apply, localError_apply, sub_add_sub_cancel]

end Algebraic

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integral Mean Value Theorem on a Banach space: if `φ : E → E` is Fréchet differentiable with
derivative `Dφ` along the segment `{u + θ • v | θ ∈ [0, 1]}` and `θ ↦ Dφ (u + θ • v)` is
continuous on `[0, 1]`, then `φ (u + v) - φ u = (∫ θ in (0 : ℝ)..1, Dφ (u + θ • v)) v`. -/
theorem sub_eq_integral_fderiv {φ : E → E} {Dφ : E → (E →L[ℝ] E)} {u v : E}
    (hφ : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt φ (Dφ (u + θ • v)) (u + θ • v))
    (hcont : ContinuousOn (fun θ : ℝ ↦ Dφ (u + θ • v)) (Set.Icc 0 1)) :
    φ (u + v) - φ u = (∫ θ in (0 : ℝ)..1, Dφ (u + θ • v)) v := by
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Dφ (u + θ • v)) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hint_v : IntervalIntegrable (fun θ : ℝ ↦ Dφ (u + θ • v) v) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn hcont).intervalIntegrable_of_Icc
      zero_le_one
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ φ (u + t • v)) (Dφ (u + θ • v) v) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le zero_le_one] at hθ
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v θ := by
      simpa using ((hasDerivAt_id θ).smul_const v).const_add u
    exact (hφ θ hθ).comp_hasDerivAt θ hline
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_v
  rw [ContinuousLinearMap.intervalIntegral_apply hint v, hftc]
  simp

private lemma norm_flowOfLipschitz_sub_self_le {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖TauCeti.flowOfLipschitz v hv τ x - x‖ ≤ τ * ‖v x‖ * Real.exp (K * τ) := by
  let φ : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz v hv s x
  have hφ_cont : Continuous φ :=
    (TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const
  have hg_cont : ContinuousOn (fun s ↦ ‖φ s - x‖) (Set.Icc 0 τ) :=
    (hφ_cont.sub continuous_const).norm.continuousOn
  have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      ‖φ s - x‖ ≤ τ * ‖v x‖ + (K : ℝ) * ∫ u in (0 : ℝ)..s, ‖φ u - x‖ := by
    intro s hs
    have heq : φ s - x = ∫ u in (0 : ℝ)..s, v (φ u) := by
      dsimp only [φ]
      rw [sub_eq_iff_eq_add']
      exact TauCeti.flowOfLipschitz_eq_add_integral hv x s
    have hcont_v : Continuous (fun u ↦ v (φ u)) := hv.continuous.comp hφ_cont
    have hcont_n : Continuous (fun u ↦ ‖φ u - x‖) := (hφ_cont.sub continuous_const).norm
    have hcont_r : Continuous (fun u ↦ ‖v x‖ + (K : ℝ) * ‖φ u - x‖) :=
      continuous_const.add (continuous_const.mul hcont_n)
    have h1 : ‖φ s - x‖ ≤ ∫ u in (0 : ℝ)..s, ‖v (φ u)‖ := by
      rw [heq]
      exact intervalIntegral.norm_integral_le_integral_norm hs.1
    have h2 : ∫ u in (0 : ℝ)..s, ‖v (φ u)‖ ≤
        ∫ u in (0 : ℝ)..s, (‖v x‖ + (K : ℝ) * ‖φ u - x‖) := by
      refine intervalIntegral.integral_mono_on hs.1
        (hcont_v.norm.intervalIntegrable 0 s) (hcont_r.intervalIntegrable 0 s) fun u _ ↦ ?_
      calc ‖v (φ u)‖
          = ‖(v (φ u) - v x) + v x‖ := by abel_nf
        _ ≤ ‖v (φ u) - v x‖ + ‖v x‖ := norm_add_le _ _
        _ ≤ (K : ℝ) * ‖φ u - x‖ + ‖v x‖ := by
            gcongr; simpa [dist_eq_norm] using hv.dist_le_mul (φ u) x
        _ = ‖v x‖ + (K : ℝ) * ‖φ u - x‖ := add_comm _ _
    have h3 : ∫ u in (0 : ℝ)..s, (‖v x‖ + (K : ℝ) * ‖φ u - x‖) =
        s * ‖v x‖ + (K : ℝ) * ∫ u in (0 : ℝ)..s, ‖φ u - x‖ := by
      have hc_int : IntervalIntegrable (fun _ : ℝ ↦ ‖v x‖) volume 0 s := intervalIntegrable_const
      have hk_int : IntervalIntegrable (fun u : ℝ ↦ (K : ℝ) * ‖φ u - x‖) volume 0 s :=
        (continuous_const.mul hcont_n).intervalIntegrable 0 s
      rw [intervalIntegral.integral_add hc_int hk_int, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, intervalIntegral.integral_const_mul]
    have h4 : s * ‖v x‖ ≤ τ * ‖v x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hg_cont K.2 hg_bound τ ⟨hτ, le_rfl⟩
  rw [sub_zero] at hgron
  exact hgron

/-- First-order Taylor remainder bound for the flow `TauCeti.flowOfLipschitz v hv` of a globally
`K`-Lipschitz vector field `v` (`0 ≤ h`):
`‖φ_h(x) - (x + h • v x)‖ ≤ K * ‖v x‖ * exp (K * h) * (h ^ 2 / 2)`. -/
theorem norm_flowOfLipschitz_sub_taylor1_le {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) {h : ℝ} (hh : 0 ≤ h) :
    ‖TauCeti.flowOfLipschitz v hv h x - (x + h • v x)‖ ≤
      K * ‖v x‖ * Real.exp (K * h) * (h ^ 2 / 2) := by
  let φ : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz v hv τ x
  have hφ_cont : Continuous φ :=
    (TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const
  have hsplit : φ h - (x + h • v x) = ∫ τ in (0 : ℝ)..h, (v (φ τ) - v x) := by
    have hv_int : IntervalIntegrable (fun τ : ℝ ↦ v (φ τ)) volume 0 h :=
      (hv.continuous.comp hφ_cont).intervalIntegrable 0 h
    have hc_int : IntervalIntegrable (fun _ : ℝ ↦ v x) volume 0 h := intervalIntegrable_const
    rw [intervalIntegral.integral_sub hv_int hc_int, intervalIntegral.integral_const, sub_zero]
    have hfl : φ h = x + ∫ τ in (0 : ℝ)..h, v (φ τ) :=
      TauCeti.flowOfLipschitz_eq_add_integral hv x h
    rw [hfl]
    abel
  rw [hsplit]
  have hbound : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      ‖v (φ τ) - v x‖ ≤ K * ‖v x‖ * Real.exp (K * h) * τ := by
    intro τ hτ
    have hexp : Real.exp (K * τ) ≤ Real.exp (K * h) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 K.2)
    calc ‖v (φ τ) - v x‖
        ≤ (K : ℝ) * ‖φ τ - x‖ := by simpa [dist_eq_norm] using hv.dist_le_mul (φ τ) x
      _ ≤ (K : ℝ) * (τ * ‖v x‖ * Real.exp (K * τ)) :=
          mul_le_mul_of_nonneg_left (norm_flowOfLipschitz_sub_self_le hv x hτ.1) K.2
      _ ≤ (K : ℝ) * (τ * ‖v x‖ * Real.exp (K * h)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp (mul_nonneg hτ.1 (norm_nonneg _))) K.2
      _ = K * ‖v x‖ * Real.exp (K * h) * τ := by ring
  calc ‖∫ τ in (0 : ℝ)..h, (v (φ τ) - v x)‖
      ≤ ∫ τ in (0 : ℝ)..h, ‖v (φ τ) - v x‖ := intervalIntegral.norm_integral_le_integral_norm hh
    _ ≤ ∫ τ in (0 : ℝ)..h, K * ‖v x‖ * Real.exp (K * h) * τ :=
        intervalIntegral.integral_mono_on hh
          (((hv.continuous.comp hφ_cont).sub continuous_const).norm.intervalIntegrable 0 h)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 h) hbound
    _ = K * ‖v x‖ * Real.exp (K * h) * (h ^ 2 / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring

/-- First-order asymptotic expansion of the spatial derivative of `TauCeti.flowOfLipschitz` for a
globally Lipschitz `C^1` vector field:
`Dφ_h(x) = id + h • Dv(x) + o(h)` as `h → 0`. -/
theorem fderiv_flowOfLipschitz_sub_taylor1_isLittleO {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (x : E) :
    (fun h : ℝ ↦
        fderiv ℝ (TauCeti.flowOfLipschitz v hv h) x -
          (ContinuousLinearMap.id ℝ E + h • fderiv ℝ v x)) =o[𝓝 0]
      id := by
  let g : ℝ → (E →L[ℝ] E) := fun τ ↦
    (fderiv ℝ v (TauCeti.flowOfLipschitz v hv τ x)).comp
      (fderiv ℝ (TauCeti.flowOfLipschitz v hv τ) x)
  have hg_cont : Continuous g := by
    have h1 : Continuous fun τ : ℝ ↦ fderiv ℝ v (TauCeti.flowOfLipschitz v hv τ x) :=
      (hvs.continuous_fderiv one_ne_zero).comp
        ((TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const)
    exact h1.clm_comp (TauCeti.continuous_fderiv_flowOfLipschitz hv hvs x)
  have hg0 : g 0 = fderiv ℝ v x := by
    have h0 : fderiv ℝ (TauCeti.flowOfLipschitz v hv 0) x = ContinuousLinearMap.id ℝ E := by
      have hmap0 : TauCeti.flowOfLipschitz v hv 0 = id :=
        funext ((TauCeti.flowOfLipschitz v hv).map_zero_apply)
      rw [hmap0, fderiv_id]
    dsimp only [g]
    rw [Flow.map_zero_apply, h0, ContinuousLinearMap.comp_id]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont0 : ContinuousAt g 0 := hg_cont.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont0 c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
  have hdiff : fderiv ℝ (TauCeti.flowOfLipschitz v hv h) x -
      (ContinuousLinearMap.id ℝ E + h • fderiv ℝ v x) =
      ∫ τ in (0 : ℝ)..h, (g τ - g 0) := by
    have hvar := TauCeti.fderiv_flowOfLipschitz_eq_id_add_integral hv hvs x h
    have hsub : ∫ τ in (0 : ℝ)..h, (g τ - g 0) =
        (∫ τ in (0 : ℝ)..h, g τ) - ∫ _ in (0 : ℝ)..h, g 0 :=
      intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 h) intervalIntegrable_const
    rw [hsub, intervalIntegral.integral_const, sub_zero, hg0, hvar]
    abel
  rw [hdiff]
  have hbound : ∀ τ ∈ Set.uIoc (0 : ℝ) h, ‖g τ - g 0‖ ≤ c := by
    intro τ hτ
    have hτ_ball : dist τ 0 < δ := by
      have hle : dist τ 0 ≤ dist h 0 := by
        have hu := Set.uIoc_subset_uIcc hτ
        simpa [Real.dist_eq] using Real.dist_le_of_mem_uIcc hu Set.left_mem_uIcc
      exact hle.trans_lt (by simpa [Metric.mem_ball] using hh)
    rw [← dist_eq_norm]
    exact (hδ hτ_ball).le
  calc ‖∫ τ in (0 : ℝ)..h, (g τ - g 0)‖
      ≤ c * |h - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = c * ‖id h‖ := by rw [sub_zero, id_eq, Real.norm_eq_abs]

/-- Integral Mean Value Theorem form of one-step global error propagation for the flow
`TauCeti.flowOfLipschitz v hv` of a globally Lipschitz `C^1` vector field `v`:
`G' = (∫ θ in (0 : ℝ)..1, Dφ_h(xNum + θ • G)) G + L(h, xNum)`. -/
theorem globalError_succ_eq_integral_fderiv {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (ψ : ℝ → E → E) (h : ℝ)
    {xExact xNum xExact' xNum' : E}
    (hxExact : xExact' = TauCeti.flowOfLipschitz v hv h xExact)
    (hxNum : xNum' = ψ h xNum) :
    globalError xExact' xNum' =
      (∫ θ in (0 : ℝ)..1,
          fderiv ℝ (TauCeti.flowOfLipschitz v hv h) (xNum + θ • globalError xExact xNum))
        (globalError xExact xNum) +
        localError (TauCeti.flowOfLipschitz v hv) ψ h xNum := by
  have h1 := globalError_succ_eq (TauCeti.flowOfLipschitz v hv) ψ h hxExact hxNum
  have hdiff : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (TauCeti.flowOfLipschitz v hv h)
        (fderiv ℝ (TauCeti.flowOfLipschitz v hv h) (xNum + θ • globalError xExact xNum))
        (xNum + θ • globalError xExact xNum) :=
    fun θ _ ↦ (TauCeti.differentiable_flowOfLipschitz_apply hv hvs h _).hasFDerivAt
  have hcont_fderiv : Continuous (fderiv ℝ (TauCeti.flowOfLipschitz v hv h)) :=
    (TauCeti.contDiff_flowOfLipschitz_apply 0 v hv (by simpa using hvs) h).continuous_fderiv
      one_ne_zero
  have hcont : ContinuousOn
      (fun θ : ℝ ↦
        fderiv ℝ (TauCeti.flowOfLipschitz v hv h) (xNum + θ • globalError xExact xNum))
      (Set.Icc 0 1) :=
    (hcont_fderiv.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hmvt := sub_eq_integral_fderiv hdiff hcont
  have hadd : xNum + globalError xExact xNum = xExact := by simp [globalError_apply]
  rw [hadd] at hmvt
  rw [h1, hmvt]

end Analytic

/-! ### Sections 3.2–3.3 & Appendix C: Markov Prior and Convergence Rate -/

section MarkovPriorDef

variable {Ω E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- Recursive state sequence of the affine Markov prior:
`μ_{m+1}(ω) = M_m(ω)(μ_m(ω)) + L_m`, starting from `μ₀`. -/
def markovPriorState (M : ℕ → Ω → (E →L[ℝ] E)) (L : ℕ → E) (μ₀ : Ω → E) : ℕ → Ω → E
  | 0 => μ₀
  | m + 1 => fun ω ↦ M m ω (markovPriorState M L μ₀ m ω) + L m

/-- Definitional unfolding of `markovPriorState`. -/
lemma markovPriorState_def (M : ℕ → Ω → (E →L[ℝ] E)) (L : ℕ → E) (μ₀ : Ω → E) (m : ℕ) :
    markovPriorState M L μ₀ m = match m with
      | 0 => μ₀
      | k + 1 => fun ω ↦ M k ω (markovPriorState M L μ₀ k ω) + L k := by
  cases m <;> rfl

/-- Initial state `m = 0` of `markovPriorState`. -/
@[simp, grind =] lemma markovPriorState_zero (M : ℕ → Ω → (E →L[ℝ] E)) (L : ℕ → E)
    (μ₀ : Ω → E) : markovPriorState M L μ₀ 0 = μ₀ := rfl

/-- One-step Markov prior transition `μ_{m+1}(ω) = M_m(ω)(μ_m(ω)) + L_m`. -/
@[simp, grind =] lemma markovPriorState_succ (M : ℕ → Ω → (E →L[ℝ] E)) (L : ℕ → E)
    (μ₀ : Ω → E) (m : ℕ) (ω : Ω) :
    markovPriorState M L μ₀ (m + 1) ω = M m ω (markovPriorState M L μ₀ m ω) + L m := rfl

end MarkovPriorDef

section MarkovPriorMatrixDef

variable {Ω : Type*} {dX : ℕ}

/-- Matrix-transition specialization of `markovPriorState` on `EuclideanSpace ℝ (Fin dX)` via
`Matrix.toEuclideanCLM`. -/
noncomputable def markovPriorMatrixState (M : ℕ → Ω → Matrix (Fin dX) (Fin dX) ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin dX)) (μ₀ : Ω → EuclideanSpace ℝ (Fin dX)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin dX) :=
  markovPriorState (fun m ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M m ω)) L μ₀

/-- Definitional unfolding of `markovPriorMatrixState`. -/
lemma markovPriorMatrixState_def (M : ℕ → Ω → Matrix (Fin dX) (Fin dX) ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin dX)) (μ₀ : Ω → EuclideanSpace ℝ (Fin dX)) :
    markovPriorMatrixState M L μ₀ =
      markovPriorState (fun m ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M m ω)) L μ₀ := rfl

/-- Initial state `m = 0` of `markovPriorMatrixState`. -/
@[simp, grind =] lemma markovPriorMatrixState_zero (M : ℕ → Ω → Matrix (Fin dX) (Fin dX) ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin dX)) (μ₀ : Ω → EuclideanSpace ℝ (Fin dX)) :
    markovPriorMatrixState M L μ₀ 0 = μ₀ := rfl

/-- One-step transition of `markovPriorMatrixState`. -/
@[simp, grind =] lemma markovPriorMatrixState_succ (M : ℕ → Ω → Matrix (Fin dX) (Fin dX) ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin dX)) (μ₀ : Ω → EuclideanSpace ℝ (Fin dX)) (m : ℕ) (ω : Ω) :
    markovPriorMatrixState M L μ₀ (m + 1) ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (M m ω) (markovPriorMatrixState M L μ₀ m ω) + L m := rfl

/-- Underlying `Fin dX → ℝ` vector recurrence of `markovPriorMatrixState`. -/
theorem ofLp_markovPriorMatrixState_succ (M : ℕ → Ω → Matrix (Fin dX) (Fin dX) ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin dX)) (μ₀ : Ω → EuclideanSpace ℝ (Fin dX)) (m : ℕ) (ω : Ω) :
    (markovPriorMatrixState M L μ₀ (m + 1) ω).ofLp =
      M m ω *ᵥ (markovPriorMatrixState M L μ₀ m ω).ofLp + (L m).ofLp := by
  simp [markovPriorMatrixState_succ]

end MarkovPriorMatrixDef

section MatrixHelpers

private lemma continuous_toEuclideanCLM {dX : ℕ} :
    Continuous (Matrix.toEuclideanCLM (n := Fin dX) (𝕜 := ℝ) :
      Matrix (Fin dX) (Fin dX) ℝ →
        (EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dX))) :=
  ({ toFun := Matrix.toEuclideanCLM (n := Fin dX) (𝕜 := ℝ)
     map_add' := map_add _
     map_smul' := map_smul _ } :
    Matrix (Fin dX) (Fin dX) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dX))).continuous_of_finiteDimensional

private lemma aemeasurable_toEuclideanCLM_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {dX : ℕ} {M : Ω → Matrix (Fin dX) (Fin dX) ℝ} (hM : AEMeasurable M P) :
    AEStronglyMeasurable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω)) P :=
  (continuous_toEuclideanCLM.measurable.comp_aemeasurable hM).aestronglyMeasurable

private lemma norm_id_sub_toEuclideanCLM_eq {dX : ℕ} (A : Matrix (Fin dX) (Fin dX) ℝ) :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dX)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ =
      ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub, map_one]
  rfl

private lemma indepFun_norm_toEuclideanCLM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {dX : ℕ} {M : Ω → Matrix (Fin dX) (Fin dX) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} (h : IndepFun M X P) :
    IndepFun (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω)‖) (fun ω ↦ ‖X ω‖) P :=
  h.comp (continuous_norm.comp continuous_toEuclideanCLM).measurable continuous_norm.measurable

end MatrixHelpers

section ExpectationAndTailBounds

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma markovPriorState_bound_aux
    {M : ℕ → Ω → (E →L[ℝ] E)} {L : ℕ → E} {μ₀ : Ω → E}
    {h C_M C_L a : ℝ} (hh_pos : 0 < h) (hC_M : 0 ≤ C_M) {n : ℕ}
    (hM_meas : ∀ m < n, AEStronglyMeasurable (M m) P) (hμ₀_meas : AEStronglyMeasurable μ₀ P)
    (hI : ∀ m < n,
      Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ E - M m ω‖) P ∧
        ∫ ω, ‖ContinuousLinearMap.id ℝ E - M m ω‖ ∂P ≤ C_M * h)
    (hII : ∀ m < n, ‖L m‖ ≤ C_L * h ^ (a + 1))
    (hIII_int : Integrable (fun ω ↦ ‖μ₀ ω‖) P)
    (hIV : ∀ m < n,
      IndepFun (fun ω ↦ ‖M m ω‖) (fun ω ↦ ‖markovPriorState M L μ₀ m ω‖) P) :
    ∀ m ≤ n,
      AEStronglyMeasurable (markovPriorState M L μ₀ m) P ∧
        Integrable (fun ω ↦ ‖markovPriorState M L μ₀ m ω‖) P ∧
        ∫ ω, ‖markovPriorState M L μ₀ m ω‖ ∂P ≤
          (1 + C_M * h) ^ m * (∫ ω, ‖μ₀ ω‖ ∂P) +
            C_L * h ^ (a + 1) * ∑ l ∈ Finset.range m, (1 + C_M * h) ^ l := by
  intro m hm
  induction m with
  | zero =>
      refine ⟨hμ₀_meas, hIII_int, ?_⟩
      simp
  | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      obtain ⟨hXm_meas, hXm_int, hXm_le⟩ := ih hm_lt.le
      have hX_succ_meas : AEStronglyMeasurable (markovPriorState M L μ₀ (m + 1)) P := by
        have happly : AEStronglyMeasurable
            (fun ω ↦ M m ω (markovPriorState M L μ₀ m ω)) P :=
          _root_.isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            ((hM_meas m hm_lt).prodMk hXm_meas)
        have hsum : AEStronglyMeasurable
            (fun ω ↦ M m ω (markovPriorState M L μ₀ m ω) + L m) P :=
          happly.add aestronglyMeasurable_const
        exact hsum.congr (Eventually.of_forall fun ω ↦ (markovPriorState_succ M L μ₀ m ω).symm)
      have hMm_norm_meas : AEStronglyMeasurable (fun ω ↦ ‖M m ω‖) P :=
        continuous_norm.comp_aestronglyMeasurable (hM_meas m hm_lt)
      have hXm_norm_meas : AEStronglyMeasurable (fun ω ↦ ‖markovPriorState M L μ₀ m ω‖) P :=
        continuous_norm.comp_aestronglyMeasurable hXm_meas
      have hMm_int : Integrable (fun ω ↦ ‖M m ω‖) P := by
        refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hI m hm_lt).1) hMm_norm_meas ?_
        refine Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hsplit : M m ω =
            ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.id ℝ E - M m ω) := by
          abel
        calc ‖M m ω‖
            ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E - M m ω‖ := by
              conv_lhs => rw [hsplit]
              exact norm_sub_le _ _
          _ ≤ 1 + ‖ContinuousLinearMap.id ℝ E - M m ω‖ :=
              add_le_add ContinuousLinearMap.norm_id_le le_rfl
      have hMm_exp : ∫ ω, ‖M m ω‖ ∂P ≤ 1 + C_M * h := by
        calc ∫ ω, ‖M m ω‖ ∂P
            ≤ ∫ ω, (1 + ‖ContinuousLinearMap.id ℝ E - M m ω‖) ∂P := by
              refine integral_mono hMm_int ((integrable_const (1 : ℝ)).add (hI m hm_lt).1)
                fun ω ↦ ?_
              have hsplit : M m ω =
                  ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.id ℝ E - M m ω) := by
                abel
              calc ‖M m ω‖
                  ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E - M m ω‖ := by
                    conv_lhs => rw [hsplit]
                    exact norm_sub_le _ _
                _ ≤ 1 + ‖ContinuousLinearMap.id ℝ E - M m ω‖ :=
                    add_le_add ContinuousLinearMap.norm_id_le le_rfl
          _ = 1 + ∫ ω, ‖ContinuousLinearMap.id ℝ E - M m ω‖ ∂P := by
              rw [integral_add (integrable_const 1) (hI m hm_lt).1, integral_const]
              simp
          _ ≤ 1 + C_M * h := add_le_add le_rfl (hI m hm_lt).2
      have hprod_int :
          Integrable (fun ω ↦ ‖M m ω‖ * ‖markovPriorState M L μ₀ m ω‖) P :=
        (hIV m hm_lt).integrable_mul hMm_int hXm_int
      have hprod_exp :
          ∫ ω, ‖M m ω‖ * ‖markovPriorState M L μ₀ m ω‖ ∂P =
            (∫ ω, ‖M m ω‖ ∂P) * ∫ ω, ‖markovPriorState M L μ₀ m ω‖ ∂P :=
        (hIV m hm_lt).integral_fun_mul_eq_mul_integral hMm_norm_meas hXm_norm_meas
      have hX_succ_norm_meas :
          AEStronglyMeasurable (fun ω ↦ ‖markovPriorState M L μ₀ (m + 1) ω‖) P :=
        continuous_norm.comp_aestronglyMeasurable hX_succ_meas
      have hdom_int :
          Integrable (fun ω ↦ ‖M m ω‖ * ‖markovPriorState M L μ₀ m ω‖ + ‖L m‖) P :=
        hprod_int.add (integrable_const _)
      have hpt_le : ∀ ω,
          ‖markovPriorState M L μ₀ (m + 1) ω‖ ≤
            ‖M m ω‖ * ‖markovPriorState M L μ₀ m ω‖ + ‖L m‖ := fun ω ↦ by
        rw [markovPriorState_succ]
        exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl)
      have hX_succ_int : Integrable (fun ω ↦ ‖markovPriorState M L μ₀ (m + 1) ω‖) P := by
        refine Integrable.mono' hdom_int hX_succ_norm_meas (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt_le ω
      have hX_succ_exp :
          ∫ ω, ‖markovPriorState M L μ₀ (m + 1) ω‖ ∂P ≤
            (1 + C_M * h) * (∫ ω, ‖markovPriorState M L μ₀ m ω‖ ∂P) + C_L * h ^ (a + 1) := by
        have hstep1 : ∫ ω, ‖markovPriorState M L μ₀ (m + 1) ω‖ ∂P ≤
            ∫ ω, (‖M m ω‖ * ‖markovPriorState M L μ₀ m ω‖ + ‖L m‖) ∂P :=
          integral_mono hX_succ_int hdom_int hpt_le
        rw [integral_add hprod_int (integrable_const _), integral_const, probReal_univ,
          one_smul, hprod_exp] at hstep1
        have hX_nonneg : 0 ≤ ∫ ω, ‖markovPriorState M L μ₀ m ω‖ ∂P :=
          integral_nonneg fun _ ↦ norm_nonneg _
        exact hstep1.trans
          (add_le_add (mul_le_mul_of_nonneg_right hMm_exp hX_nonneg) (hII m hm_lt))
      have h1CM : 0 ≤ 1 + C_M * h := add_nonneg zero_le_one (mul_nonneg hC_M hh_pos.le)
      refine ⟨hX_succ_meas, hX_succ_int, ?_⟩
      calc ∫ ω, ‖markovPriorState M L μ₀ (m + 1) ω‖ ∂P
          ≤ (1 + C_M * h) * (∫ ω, ‖markovPriorState M L μ₀ m ω‖ ∂P) + C_L * h ^ (a + 1) :=
            hX_succ_exp
        _ ≤ (1 + C_M * h) *
              ((1 + C_M * h) ^ m * (∫ ω, ‖μ₀ ω‖ ∂P) +
                C_L * h ^ (a + 1) * ∑ l ∈ Finset.range m, (1 + C_M * h) ^ l) +
              C_L * h ^ (a + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hXm_le h1CM) le_rfl
        _ = (1 + C_M * h) ^ (m + 1) * (∫ ω, ‖μ₀ ω‖ ∂P) +
              C_L * h ^ (a + 1) * ∑ l ∈ Finset.range (m + 1), (1 + C_M * h) ^ l := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
            ring

/-- Expectation bound for the Markov prior state at observation time `t_i = i * Δt` (`Δt = k * h`):
under operator-perturbation, normed local-error, initial-moment, and step-independence bounds
together with a.e. strong measurability of `M` and `μ₀`,
`‖markovPriorState M L μ₀ (i * k)‖` is integrable and bounded by
`(exp (C_M * (i * Δt)) * C_μ + C_L * (exp (C_M * (i * Δt)) - 1) / C_M) * h ^ min a b`. -/
theorem norm_markovPriorState_expectation_le
    {M : ℕ → Ω → (E →L[ℝ] E)} {L : ℕ → E} {μ₀ : Ω → E}
    {h C_M C_L C_μ Δt a b : ℝ} {k i : ℕ}
    (hh_pos : 0 < h) (hh_le : h ≤ 1) (hC_M : 0 < C_M) (hC_L : 0 ≤ C_L) (hC_μ : 0 ≤ C_μ)
    (hΔt : (k : ℝ) * h = Δt)
    (hM_meas : ∀ m < i * k, AEStronglyMeasurable (M m) P) (hμ₀_meas : AEStronglyMeasurable μ₀ P)
    (hI : ∀ m < i * k,
      Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ E - M m ω‖) P ∧
        ∫ ω, ‖ContinuousLinearMap.id ℝ E - M m ω‖ ∂P ≤ C_M * h)
    (hII : ∀ m < i * k, ‖L m‖ ≤ C_L * h ^ (a + 1))
    (hIII : Integrable (fun ω ↦ ‖μ₀ ω‖) P ∧ ∫ ω, ‖μ₀ ω‖ ∂P ≤ C_μ * h ^ b)
    (hIV : ∀ m < i * k,
      IndepFun (fun ω ↦ ‖M m ω‖) (fun ω ↦ ‖markovPriorState M L μ₀ m ω‖) P) :
    Integrable (fun ω ↦ ‖markovPriorState M L μ₀ (i * k) ω‖) P ∧
      ∫ ω, ‖markovPriorState M L μ₀ (i * k) ω‖ ∂P ≤
        (Real.exp (C_M * (i * Δt)) * C_μ +
          C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M) * h ^ min a b := by
  obtain ⟨_, hint, hle⟩ := markovPriorState_bound_aux hh_pos hC_M.le hM_meas hμ₀_meas hI hII
    hIII.1 hIV (i * k) le_rfl
  refine ⟨hint, ?_⟩
  have h1CM_nn : 0 ≤ 1 + C_M * h := add_nonneg zero_le_one (mul_nonneg hC_M.le hh_pos.le)
  have hpow_exp : (1 + C_M * h) ^ (i * k) ≤ Real.exp (C_M * (i * Δt)) := by
    calc (1 + C_M * h) ^ (i * k)
        ≤ (Real.exp (C_M * h)) ^ (i * k) :=
          pow_le_pow_left₀ h1CM_nn (by linarith [Real.add_one_le_exp (C_M * h)]) _
      _ = Real.exp (((i * k : ℕ) : ℝ) * (C_M * h)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (C_M * (i * Δt)) := by
          rw [Nat.cast_mul, ← hΔt]
          ring_nf
  have hgeom_sum : h * ∑ l ∈ Finset.range (i * k), (1 + C_M * h) ^ l ≤
      (Real.exp (C_M * (i * Δt)) - 1) / C_M := by
    have hne : 1 + C_M * h ≠ 1 := by linarith [mul_pos hC_M hh_pos]
    rw [geom_sum_eq hne]
    have hident : h * (((1 + C_M * h) ^ (i * k) - 1) / (1 + C_M * h - 1)) =
        ((1 + C_M * h) ^ (i * k) - 1) / C_M := by
      have hh0 : h ≠ 0 := hh_pos.ne'
      have hCM0 : C_M ≠ 0 := hC_M.ne'
      field_simp
      ring
    rw [hident]
    exact div_le_div_of_nonneg_right (by linarith) hC_M.le
  have hpow_a : h ^ a ≤ h ^ min a b :=
    Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le (min_le_left a b)
  have hpow_b : h ^ b ≤ h ^ min a b :=
    Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le (min_le_right a b)
  have hΔt_nn : 0 ≤ Δt := hΔt ▸ mul_nonneg (Nat.cast_nonneg k) hh_pos.le
  have hexp_ge_one : 1 ≤ Real.exp (C_M * (i * Δt)) :=
    Real.one_le_exp (mul_nonneg hC_M.le (mul_nonneg (Nat.cast_nonneg i) hΔt_nn))
  have hrpow_split : h ^ (a + 1) = h ^ a * h := by
    rw [Real.rpow_add hh_pos, Real.rpow_one]
  calc ∫ ω, ‖markovPriorState M L μ₀ (i * k) ω‖ ∂P
      ≤ (1 + C_M * h) ^ (i * k) * (∫ ω, ‖μ₀ ω‖ ∂P) +
          C_L * h ^ (a + 1) * ∑ l ∈ Finset.range (i * k), (1 + C_M * h) ^ l := hle
    _ = (1 + C_M * h) ^ (i * k) * (∫ ω, ‖μ₀ ω‖ ∂P) +
          C_L * h ^ a * (h * ∑ l ∈ Finset.range (i * k), (1 + C_M * h) ^ l) := by
        rw [hrpow_split]; ring
    _ ≤ Real.exp (C_M * (i * Δt)) * (C_μ * h ^ b) +
          C_L * h ^ a * ((Real.exp (C_M * (i * Δt)) - 1) / C_M) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hpow_exp hIII.2 (integral_nonneg fun _ ↦ norm_nonneg _)
            (Real.exp_pos _).le
        · exact mul_le_mul_of_nonneg_left hgeom_sum
            (mul_nonneg hC_L (Real.rpow_nonneg hh_pos.le a))
    _ = (Real.exp (C_M * (i * Δt)) * C_μ) * h ^ b +
          (C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M) * h ^ a := by ring
    _ ≤ (Real.exp (C_M * (i * Δt)) * C_μ) * h ^ min a b +
          (C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M) * h ^ min a b := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left hpow_b (mul_nonneg (Real.exp_pos _).le hC_μ)
        · exact mul_le_mul_of_nonneg_left hpow_a
            (div_nonneg (mul_nonneg hC_L (sub_nonneg.mpr hexp_ge_one)) hC_M.le)
    _ = (Real.exp (C_M * (i * Δt)) * C_μ +
          C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M) * h ^ min a b := by ring

/-- Matrix specialization of `norm_markovPriorState_expectation_le` on `EuclideanSpace ℝ (Fin dX)`,
deriving `AEStronglyMeasurable` and norm independence automatically from `AEMeasurable` and
matrix/state `IndepFun`. -/
theorem norm_markovPriorMatrixState_expectation_le {dX : ℕ}
    {M : ℕ → Ω → Matrix (Fin dX) (Fin dX) ℝ}
    {L : ℕ → EuclideanSpace ℝ (Fin dX)} {μ₀ : Ω → EuclideanSpace ℝ (Fin dX)}
    {h C_M C_L C_μ Δt a b : ℝ} {k i : ℕ}
    (hh_pos : 0 < h) (hh_le : h ≤ 1) (hC_M : 0 < C_M) (hC_L : 0 ≤ C_L) (hC_μ : 0 ≤ C_μ)
    (hΔt : (k : ℝ) * h = Δt)
    (hM_meas : ∀ m < i * k, AEMeasurable (M m) P) (hμ₀_meas : AEMeasurable μ₀ P)
    (hI : ∀ m < i * k,
      Integrable (fun ω ↦ ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - M m ω‖) P ∧
        ∫ ω, ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - M m ω‖ ∂P ≤ C_M * h)
    (hII : ∀ m < i * k, ‖L m‖ ≤ C_L * h ^ (a + 1))
    (hIII : Integrable (fun ω ↦ ‖μ₀ ω‖) P ∧ ∫ ω, ‖μ₀ ω‖ ∂P ≤ C_μ * h ^ b)
    (hIV : ∀ m < i * k, IndepFun (M m) (markovPriorMatrixState M L μ₀ m) P) :
    Integrable (fun ω ↦ ‖markovPriorMatrixState M L μ₀ (i * k) ω‖) P ∧
      ∫ ω, ‖markovPriorMatrixState M L μ₀ (i * k) ω‖ ∂P ≤
        (Real.exp (C_M * (i * Δt)) * C_μ +
          C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M) * h ^ min a b :=
  norm_markovPriorState_expectation_le hh_pos hh_le hC_M hC_L hC_μ hΔt
    (fun m hm ↦ aemeasurable_toEuclideanCLM_comp (hM_meas m hm)) hμ₀_meas.aestronglyMeasurable
    (fun m hm ↦ by simpa only [norm_id_sub_toEuclideanCLM_eq] using hI m hm)
    hII hIII (fun m hm ↦ indepFun_norm_toEuclideanCLM (hIV m hm))

/-- Markov-inequality tail bound for the rescaled Markov prior state
`(h ^ min a b)⁻¹ • markovPriorState M L μ₀ (i * k) ω` at any threshold `ε > 0`. -/
theorem prob_markovPriorState_div_ge_le
    {M : ℕ → Ω → (E →L[ℝ] E)} {L : ℕ → E} {μ₀ : Ω → E}
    {h C_M C_L C_μ Δt a b ε : ℝ} {k i : ℕ}
    (hh_pos : 0 < h) (hh_le : h ≤ 1) (hC_M : 0 < C_M) (hC_L : 0 ≤ C_L) (hC_μ : 0 ≤ C_μ)
    (hΔt : (k : ℝ) * h = Δt) (hε : 0 < ε)
    (hM_meas : ∀ m < i * k, AEStronglyMeasurable (M m) P) (hμ₀_meas : AEStronglyMeasurable μ₀ P)
    (hI : ∀ m < i * k,
      Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ E - M m ω‖) P ∧
        ∫ ω, ‖ContinuousLinearMap.id ℝ E - M m ω‖ ∂P ≤ C_M * h)
    (hII : ∀ m < i * k, ‖L m‖ ≤ C_L * h ^ (a + 1))
    (hIII : Integrable (fun ω ↦ ‖μ₀ ω‖) P ∧ ∫ ω, ‖μ₀ ω‖ ∂P ≤ C_μ * h ^ b)
    (hIV : ∀ m < i * k,
      IndepFun (fun ω ↦ ‖M m ω‖) (fun ω ↦ ‖markovPriorState M L μ₀ m ω‖) P) :
    P.real {ω | ε ≤ ‖(h ^ min a b)⁻¹ • markovPriorState M L μ₀ (i * k) ω‖} ≤
      (Real.exp (C_M * (i * Δt)) * C_μ +
        C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M) / ε := by
  obtain ⟨hint, hle⟩ := norm_markovPriorState_expectation_le hh_pos hh_le hC_M hC_L hC_μ hΔt
    hM_meas hμ₀_meas hI hII hIII hIV
  have hr_pos : 0 < h ^ min a b := Real.rpow_pos_of_pos hh_pos (min a b)
  let Z : Ω → ℝ := fun ω ↦ ‖(h ^ min a b)⁻¹ • markovPriorState M L μ₀ (i * k) ω‖
  have hZ_eq : Z = fun ω ↦ (h ^ min a b)⁻¹ * ‖markovPriorState M L μ₀ (i * k) ω‖ := by
    ext ω
    simp [Z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  have hZ_int : Integrable Z P := by
    rw [hZ_eq]
    exact hint.const_mul _
  have hZ_exp : ∫ ω, Z ω ∂P ≤
      Real.exp (C_M * (i * Δt)) * C_μ + C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M := by
    rw [hZ_eq, integral_const_mul]
    calc (h ^ min a b)⁻¹ * ∫ ω, ‖markovPriorState M L μ₀ (i * k) ω‖ ∂P
        ≤ (h ^ min a b)⁻¹ *
            ((Real.exp (C_M * (i * Δt)) * C_μ +
              C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M) * h ^ min a b) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr_pos.le)
      _ = Real.exp (C_M * (i * Δt)) * C_μ +
            C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M := by
          have hr_ne : h ^ min a b ≠ 0 := hr_pos.ne'
          field_simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ norm_nonneg _) hZ_int ε
  rw [le_div_iff₀' hε]
  exact hmarkov.trans hZ_exp

/-- Matrix specialization of `prob_markovPriorState_div_ge_le` on `EuclideanSpace ℝ (Fin dX)`. -/
theorem prob_markovPriorMatrixState_div_ge_le {dX : ℕ}
    {M : ℕ → Ω → Matrix (Fin dX) (Fin dX) ℝ}
    {L : ℕ → EuclideanSpace ℝ (Fin dX)} {μ₀ : Ω → EuclideanSpace ℝ (Fin dX)}
    {h C_M C_L C_μ Δt a b ε : ℝ} {k i : ℕ}
    (hh_pos : 0 < h) (hh_le : h ≤ 1) (hC_M : 0 < C_M) (hC_L : 0 ≤ C_L) (hC_μ : 0 ≤ C_μ)
    (hΔt : (k : ℝ) * h = Δt) (hε : 0 < ε)
    (hM_meas : ∀ m < i * k, AEMeasurable (M m) P) (hμ₀_meas : AEMeasurable μ₀ P)
    (hI : ∀ m < i * k,
      Integrable (fun ω ↦ ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - M m ω‖) P ∧
        ∫ ω, ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - M m ω‖ ∂P ≤ C_M * h)
    (hII : ∀ m < i * k, ‖L m‖ ≤ C_L * h ^ (a + 1))
    (hIII : Integrable (fun ω ↦ ‖μ₀ ω‖) P ∧ ∫ ω, ‖μ₀ ω‖ ∂P ≤ C_μ * h ^ b)
    (hIV : ∀ m < i * k, IndepFun (M m) (markovPriorMatrixState M L μ₀ m) P) :
    P.real {ω | ε ≤ ‖(h ^ min a b)⁻¹ • markovPriorMatrixState M L μ₀ (i * k) ω‖} ≤
      (Real.exp (C_M * (i * Δt)) * C_μ +
        C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M) / ε :=
  prob_markovPriorState_div_ge_le hh_pos hh_le hC_M hC_L hC_μ hΔt hε
    (fun m hm ↦ aemeasurable_toEuclideanCLM_comp (hM_meas m hm)) hμ₀_meas.aestronglyMeasurable
    (fun m hm ↦ by simpa only [norm_id_sub_toEuclideanCLM_eq] using hI m hm)
    hII hIII (fun m hm ↦ indepFun_norm_toEuclideanCLM (hIV m hm))

end ExpectationAndTailBounds

section ConvergenceRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Convergence rate of the Markov prior**: under uniform operator-perturbation, normed
local-error, initial-moment, and step-independence bounds over subdivisions `k : ℕ` with
`h k = Δt / k ≤ 1` (i.e., `Δt ≤ k`), the rescaled state `(h k ^ min a b)⁻¹ • μ_{i k}` is uniformly
tight in probability:
`lim_{ε → ∞} sup_{Δt ≤ k} P_k(‖(h_k^{min(a,b)})⁻¹ μ_{i k}‖ ≥ ε) = 0`. -/
theorem tendsto_sup_prob_markovPriorState
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {M : ∀ k, ℕ → Ω k → (E →L[ℝ] E)} {L : ℕ → ℕ → E} {μ₀ : ∀ k, Ω k → E}
    {h : ℕ → ℝ} {C_M C_L C_μ Δt a b : ℝ} {i : ℕ}
    (hΔt : 0 < Δt) (hC_M : 0 < C_M) (hC_L : 0 ≤ C_L) (hC_μ : 0 ≤ C_μ)
    (hh : ∀ k : ℕ, Δt ≤ (k : ℝ) → h k = Δt / k)
    (hM_meas : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k, AEStronglyMeasurable (M k m) (P k))
    (hμ₀_meas : ∀ k : ℕ, Δt ≤ (k : ℝ) → AEStronglyMeasurable (μ₀ k) (P k))
    (hI : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k,
      Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ E - M k m ω‖) (P k) ∧
        ∫ ω, ‖ContinuousLinearMap.id ℝ E - M k m ω‖ ∂(P k) ≤ C_M * h k)
    (hII : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k, ‖L k m‖ ≤ C_L * h k ^ (a + 1))
    (hIII : ∀ k : ℕ, Δt ≤ (k : ℝ) →
      Integrable (fun ω ↦ ‖μ₀ k ω‖) (P k) ∧ ∫ ω, ‖μ₀ k ω‖ ∂(P k) ≤ C_μ * h k ^ b)
    (hIV : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k,
      IndepFun (fun ω ↦ ‖M k m ω‖) (fun ω ↦ ‖markovPriorState (M k) (L k) (μ₀ k) m ω‖) (P k)) :
    Tendsto
      (fun ε : ℝ ↦ ⨆ (k : ℕ) (_ : Δt ≤ (k : ℝ)),
        (P k).real {ω | ε ≤ ‖(h k ^ min a b)⁻¹ • markovPriorState (M k) (L k) (μ₀ k) (i * k) ω‖})
      atTop (𝓝 0) := by
  let c : ℝ := Real.exp (C_M * (i * Δt)) * C_μ + C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M
  have hexp_ge : 1 ≤ Real.exp (C_M * (i * Δt)) :=
    Real.one_le_exp (mul_nonneg hC_M.le (mul_nonneg (Nat.cast_nonneg i) hΔt.le))
  have hc_nn : 0 ≤ c := add_nonneg (mul_nonneg (Real.exp_pos _).le hC_μ)
    (div_nonneg (mul_nonneg hC_L (sub_nonneg.mpr hexp_ge)) hC_M.le)
  have hlim : Tendsto (fun ε : ℝ ↦ c / ε) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨1, fun ε _ ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun ε hε ↦ ?_⟩)
  · obtain ⟨k₀, hk₀⟩ := exists_nat_ge Δt
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ⨆ (_ : Δt ≤ (k : ℝ)),
        (P k).real {ω | ε ≤ ‖(h k ^ min a b)⁻¹ •
          markovPriorState (M k) (L k) (μ₀ k) (i * k) ω‖}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases hk : Δt ≤ (k : ℝ)
      · dsimp only
        rw [ciSup_pos hk]
        exact measureReal_le_one
      · simp [hk]
    have hpos_k0 :
        (P k₀).real {ω | ε ≤ ‖(h k₀ ^ min a b)⁻¹ •
            markovPriorState (M k₀) (L k₀) (μ₀ k₀) (i * k₀) ω‖} =
          ⨆ (_ : Δt ≤ (k₀ : ℝ)),
            (P k₀).real {ω | ε ≤ ‖(h k₀ ^ min a b)⁻¹ •
              markovPriorState (M k₀) (L k₀) (μ₀ k₀) (i * k₀) ω‖} :=
      (ciSup_pos hk₀ (f := fun _ : Δt ≤ (k₀ : ℝ) ↦
        (P k₀).real {ω | ε ≤ ‖(h k₀ ^ min a b)⁻¹ •
          markovPriorState (M k₀) (L k₀) (μ₀ k₀) (i * k₀) ω‖})).symm
    calc (0 : ℝ)
        ≤ (P k₀).real {ω | ε ≤ ‖(h k₀ ^ min a b)⁻¹ •
            markovPriorState (M k₀) (L k₀) (μ₀ k₀) (i * k₀) ω‖} := measureReal_nonneg
      _ = ⨆ (_ : Δt ≤ (k₀ : ℝ)),
            (P k₀).real {ω | ε ≤ ‖(h k₀ ^ min a b)⁻¹ •
              markovPriorState (M k₀) (L k₀) (μ₀ k₀) (i * k₀) ω‖} := hpos_k0
      _ ≤ ⨆ (k : ℕ) (_ : Δt ≤ (k : ℝ)),
            (P k).real {ω | ε ≤ ‖(h k ^ min a b)⁻¹ •
              markovPriorState (M k) (L k) (μ₀ k) (i * k) ω‖} := le_ciSup hbdd k₀
  · have hε_pos : 0 < ε := lt_of_lt_of_le zero_lt_one hε
    refine ciSup_le fun k ↦ ?_
    by_cases hk : Δt ≤ (k : ℝ)
    · rw [ciSup_pos hk]
      have hk_pos : (0 : ℝ) < k := hΔt.trans_le hk
      have hhk_eq : h k = Δt / k := hh k hk
      have hhk_pos : 0 < h k := hhk_eq ▸ div_pos hΔt hk_pos
      have hhk_le : h k ≤ 1 := hhk_eq ▸ (div_le_one hk_pos).mpr hk
      have hhk_mul : (k : ℝ) * h k = Δt := by
        rw [hhk_eq]
        exact mul_div_cancel₀ Δt hk_pos.ne'
      exact prob_markovPriorState_div_ge_le hhk_pos hhk_le hC_M hC_L hC_μ hhk_mul hε_pos
        (hM_meas k hk) (hμ₀_meas k hk) (hI k hk) (hII k hk) (hIII k hk) (hIV k hk)
    · simp [hk, div_nonneg hc_nn hε_pos.le]

/-- Matrix-state specialization of `tendsto_sup_prob_markovPriorState` on
`EuclideanSpace ℝ (Fin dX)`. -/
theorem tendsto_sup_prob_markovPriorMatrixState {dX : ℕ}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {M : ∀ k, ℕ → Ω k → Matrix (Fin dX) (Fin dX) ℝ}
    {L : ℕ → ℕ → EuclideanSpace ℝ (Fin dX)}
    {μ₀ : ∀ k, Ω k → EuclideanSpace ℝ (Fin dX)}
    {h : ℕ → ℝ} {C_M C_L C_μ Δt a b : ℝ} {i : ℕ}
    (hΔt : 0 < Δt) (hC_M : 0 < C_M) (hC_L : 0 ≤ C_L) (hC_μ : 0 ≤ C_μ)
    (hh : ∀ k : ℕ, Δt ≤ (k : ℝ) → h k = Δt / k)
    (hM_meas : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k, AEMeasurable (M k m) (P k))
    (hμ₀_meas : ∀ k : ℕ, Δt ≤ (k : ℝ) → AEMeasurable (μ₀ k) (P k))
    (hI : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k,
      Integrable (fun ω ↦ ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - M k m ω‖) (P k) ∧
        ∫ ω, ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - M k m ω‖ ∂(P k) ≤ C_M * h k)
    (hII : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k, ‖L k m‖ ≤ C_L * h k ^ (a + 1))
    (hIII : ∀ k : ℕ, Δt ≤ (k : ℝ) →
      Integrable (fun ω ↦ ‖μ₀ k ω‖) (P k) ∧ ∫ ω, ‖μ₀ k ω‖ ∂(P k) ≤ C_μ * h k ^ b)
    (hIV : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k,
      IndepFun (M k m) (markovPriorMatrixState (M k) (L k) (μ₀ k) m) (P k)) :
    Tendsto
      (fun ε : ℝ ↦ ⨆ (k : ℕ) (_ : Δt ≤ (k : ℝ)),
        (P k).real {ω | ε ≤ ‖(h k ^ min a b)⁻¹ •
          markovPriorMatrixState (M k) (L k) (μ₀ k) (i * k) ω‖})
      atTop (𝓝 0) :=
  tendsto_sup_prob_markovPriorState hΔt hC_M hC_L hC_μ hh
    (fun k hk m hm ↦ aemeasurable_toEuclideanCLM_comp (hM_meas k hk m hm))
    (fun k hk ↦ (hμ₀_meas k hk).aestronglyMeasurable)
    (fun k hk m hm ↦ by simpa only [norm_id_sub_toEuclideanCLM_eq] using hI k hk m hm)
    hII hIII (fun k hk m hm ↦ indepFun_norm_toEuclideanCLM (hIV k hk m hm))

/-- `IsTightFamily` convergence-rate formulation for `markovPriorState` on a common probability
space `(Ω, P)` along `atTop`: `(h k ^ min a b)⁻¹ • markovPriorState ... (i * k)` is tight as
`k → ∞`. -/
theorem isTightFamily_markovPriorState
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → ℕ → Ω → (E →L[ℝ] E)} {L : ℕ → ℕ → E} {μ₀ : ℕ → Ω → E}
    {h : ℕ → ℝ} {C_M C_L C_μ Δt a b : ℝ} {i : ℕ}
    (hΔt : 0 < Δt) (hC_M : 0 < C_M) (hC_L : 0 ≤ C_L) (hC_μ : 0 ≤ C_μ)
    (hh : ∀ k : ℕ, Δt ≤ (k : ℝ) → h k = Δt / k)
    (hM_meas : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k, AEStronglyMeasurable (M k m) P)
    (hμ₀_meas : ∀ k : ℕ, Δt ≤ (k : ℝ) → AEStronglyMeasurable (μ₀ k) P)
    (hI : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k,
      Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ E - M k m ω‖) P ∧
        ∫ ω, ‖ContinuousLinearMap.id ℝ E - M k m ω‖ ∂P ≤ C_M * h k)
    (hII : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k, ‖L k m‖ ≤ C_L * h k ^ (a + 1))
    (hIII : ∀ k : ℕ, Δt ≤ (k : ℝ) →
      Integrable (fun ω ↦ ‖μ₀ k ω‖) P ∧ ∫ ω, ‖μ₀ k ω‖ ∂P ≤ C_μ * h k ^ b)
    (hIV : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k,
      IndepFun (fun ω ↦ ‖M k m ω‖) (fun ω ↦ ‖markovPriorState (M k) (L k) (μ₀ k) m ω‖) P) :
    IsTightFamily P atTop
      (fun k ω ↦ (h k ^ min a b)⁻¹ • markovPriorState (M k) (L k) (μ₀ k) (i * k) ω) := by
  intro ε hε
  let c : ℝ := Real.exp (C_M * (i * Δt)) * C_μ + C_L * (Real.exp (C_M * (i * Δt)) - 1) / C_M
  have hexp_ge : 1 ≤ Real.exp (C_M * (i * Δt)) :=
    Real.one_le_exp (mul_nonneg hC_M.le (mul_nonneg (Nat.cast_nonneg i) hΔt.le))
  have hc_nn : 0 ≤ c := add_nonneg (mul_nonneg (Real.exp_pos _).le hC_μ)
    (div_nonneg (mul_nonneg hC_L (sub_nonneg.mpr hexp_ge)) hC_M.le)
  let B : ℝ := c / ε + 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge Δt
  refine ⟨B, hB_pos.le, eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩⟩
  have hΔtk : Δt ≤ (k : ℝ) := hk₀.trans (Nat.cast_le.mpr hk)
  have hk_pos : (0 : ℝ) < k := hΔt.trans_le hΔtk
  have hhk_eq : h k = Δt / k := hh k hΔtk
  have hhk_pos : 0 < h k := hhk_eq ▸ div_pos hΔt hk_pos
  have hhk_le : h k ≤ 1 := hhk_eq ▸ (div_le_one hk_pos).mpr hΔtk
  have hhk_mul : (k : ℝ) * h k = Δt := by
    rw [hhk_eq]
    exact mul_div_cancel₀ Δt hk_pos.ne'
  have htail := prob_markovPriorState_div_ge_le hhk_pos hhk_le hC_M hC_L hC_μ hhk_mul hB_pos
    (hM_meas k hΔtk) (hμ₀_meas k hΔtk) (hI k hΔtk) (hII k hΔtk) (hIII k hΔtk) (hIV k hΔtk)
  have hsub :
      P {ω | B < ‖(h k ^ min a b)⁻¹ • markovPriorState (M k) (L k) (μ₀ k) (i * k) ω‖} ≤
        P {ω | B ≤ ‖(h k ^ min a b)⁻¹ • markovPriorState (M k) (L k) (μ₀ k) (i * k) ω‖} :=
    measure_mono fun _ hω ↦ le_of_lt (Set.mem_ofPred_eq.mp hω)
  refine hsub.trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
  rw [div_le_iff₀ hB_pos]
  have hc_eq : c / ε * ε = c := div_mul_cancel₀ c hε.ne'
  nlinarith

/-- Matrix-state `IsTightFamily` convergence-rate specialization of `isTightFamily_markovPriorState`
on a common probability space `(Ω, P)` along `atTop`. -/
theorem isTightFamily_markovPriorMatrixState {dX : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → ℕ → Ω → Matrix (Fin dX) (Fin dX) ℝ}
    {L : ℕ → ℕ → EuclideanSpace ℝ (Fin dX)}
    {μ₀ : ℕ → Ω → EuclideanSpace ℝ (Fin dX)}
    {h : ℕ → ℝ} {C_M C_L C_μ Δt a b : ℝ} {i : ℕ}
    (hΔt : 0 < Δt) (hC_M : 0 < C_M) (hC_L : 0 ≤ C_L) (hC_μ : 0 ≤ C_μ)
    (hh : ∀ k : ℕ, Δt ≤ (k : ℝ) → h k = Δt / k)
    (hM_meas : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k, AEMeasurable (M k m) P)
    (hμ₀_meas : ∀ k : ℕ, Δt ≤ (k : ℝ) → AEMeasurable (μ₀ k) P)
    (hI : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k,
      Integrable (fun ω ↦ ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - M k m ω‖) P ∧
        ∫ ω, ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - M k m ω‖ ∂P ≤ C_M * h k)
    (hII : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k, ‖L k m‖ ≤ C_L * h k ^ (a + 1))
    (hIII : ∀ k : ℕ, Δt ≤ (k : ℝ) →
      Integrable (fun ω ↦ ‖μ₀ k ω‖) P ∧ ∫ ω, ‖μ₀ k ω‖ ∂P ≤ C_μ * h k ^ b)
    (hIV : ∀ k : ℕ, Δt ≤ (k : ℝ) → ∀ m < i * k,
      IndepFun (M k m) (markovPriorMatrixState (M k) (L k) (μ₀ k) m) P) :
    IsTightFamily P atTop
      (fun k ω ↦ (h k ^ min a b)⁻¹ • markovPriorMatrixState (M k) (L k) (μ₀ k) (i * k) ω) :=
  isTightFamily_markovPriorState hΔt hC_M hC_L hC_μ hh
    (fun k hk m hm ↦ aemeasurable_toEuclideanCLM_comp (hM_meas k hk m hm))
    (fun k hk ↦ (hμ₀_meas k hk).aestronglyMeasurable)
    (fun k hk m hm ↦ by simpa only [norm_id_sub_toEuclideanCLM_eq] using hI k hk m hm)
    hII hIII (fun k hk m hm ↦ indepFun_norm_toEuclideanCLM (hIV k hk m hm))

end ConvergenceRate

section GaussianConditionOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrability of `‖1 - m ω • 1‖` for a scalar Gaussian multiplier `m ~ N(α, β^2)`. -/
theorem integrable_norm_one_sub_scalarGaussian {dX : ℕ} {m : Ω → ℝ} {α β : ℝ}
    (hm : HasLaw m (gaussianReal α (NNReal.mk (β ^ 2) (sq_nonneg β))) P) :
    Integrable
      (fun ω ↦ ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ)‖)
      P := by
  have hm_int : Integrable m P := hm.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hsub_int : Integrable (fun ω ↦ |1 - m ω|) P := ((integrable_const 1).sub hm_int).norm
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ)‖) P := by
    have hlin : Continuous (fun r : ℝ ↦
        (1 : EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dX)) -
          r • (1 : EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dX))) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hcont : Continuous
        (fun r : ℝ ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((1 : Matrix (Fin dX) (Fin dX) ℝ) - r • (1 : Matrix (Fin dX) (Fin dX) ℝ))‖) := by
      simpa only [map_sub, map_smul, map_one] using hlin.norm
    have heq :
        (fun ω ↦
          ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ)‖) =
        fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ))‖ := by
      ext ω; exact (Matrix.l2_opNorm_toEuclideanCLM _).symm
    rw [heq]
    exact (hcont.measurable.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  refine hsub_int.mono hmeas (Eventually.of_forall fun ω ↦ ?_)
  have h1 : (1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ) =
      (1 - m ω) • (1 : Matrix (Fin dX) (Fin dX) ℝ) := by
    rw [sub_smul, one_smul]
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (abs_nonneg _), h1,
    ← Matrix.l2_opNorm_toEuclideanCLM, map_smul, map_one, norm_smul, Real.norm_eq_abs]
  calc |1 - m ω| * ‖(1 : EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dX))‖
      ≤ |1 - m ω| * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
    _ = |1 - m ω| := mul_one _

/-- Operator-norm expectation bound for scalar-multiple Gaussian transitions `M = m • I` with
`m ~ N(α, β^2)` (`0 ≤ β`): `∫ ω, ‖I - m ω • I‖ ∂P ≤ |1 - α| + β`. -/
theorem expectation_norm_one_sub_scalarGaussian_le {dX : ℕ} {m : Ω → ℝ} {α β : ℝ}
    (hβ : 0 ≤ β) (hm : HasLaw m (gaussianReal α (NNReal.mk (β ^ 2) (sq_nonneg β))) P) :
    ∫ ω, ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ)‖ ∂P ≤
      |1 - α| + β := by
  have hm_mem2 : MemLp m 2 P := hm.memLp (memLp_id_gaussianReal 2)
  have hdiff_mem2 : MemLp (fun ω ↦ m ω - α) 2 P := hm_mem2.sub (memLp_const α)
  have hdiff_abs_int : Integrable (fun ω ↦ |m ω - α|) P :=
    (hdiff_mem2.integrable one_le_two).norm
  have hdiff_sq_int : Integrable (fun ω ↦ (m ω - α) ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hdiff_mem2.integrable_sq
  have hmat_int : Integrable
      (fun ω ↦ ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ)‖) P :=
    integrable_norm_one_sub_scalarGaussian hm
  have hdom_int : Integrable (fun ω ↦ |1 - α| + |m ω - α|) P :=
    (integrable_const _).add hdiff_abs_int
  have hpt : ∀ ω,
      ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ)‖ ≤
        |1 - α| + |m ω - α| := fun ω ↦ by
    have h1 : (1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ) =
        (1 - m ω) • (1 : Matrix (Fin dX) (Fin dX) ℝ) := by
      rw [sub_smul, one_smul]
    calc ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ)‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((1 - m ω) • (1 : Matrix (Fin dX) (Fin dX) ℝ))‖ := by
          rw [h1, Matrix.l2_opNorm_toEuclideanCLM]
      _ = |1 - m ω| *
            ‖(1 : EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dX))‖ := by
          rw [map_smul, map_one, norm_smul, Real.norm_eq_abs]
      _ ≤ |1 - m ω| * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ = |(1 - α) - (m ω - α)| := by rw [mul_one]; ring_nf
      _ ≤ |1 - α| + |m ω - α| := abs_sub _ _
  have hmean : ∫ ω, m ω ∂P = α := by
    rw [hm.integral_eq, integral_id_gaussianReal]
  have hvar : ∫ ω, (m ω - α) ^ 2 ∂P = β ^ 2 := by
    have hv := hm.variance_eq
    rw [variance_id_gaussianReal, NNReal.coe_mk] at hv
    rw [variance_eq_integral hm.aemeasurable, hmean] at hv
    exact hv
  let c : ℝ := ∫ ω, |m ω - α| ∂P
  have hc_nonneg : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have hsq_nonneg : 0 ≤ ∫ ω, (|m ω - α| - c) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp_sq : (fun ω ↦ (|m ω - α| - c) ^ 2) =
      fun ω ↦ (m ω - α) ^ 2 - 2 * c * |m ω - α| + c ^ 2 := by
    ext ω
    rw [sub_sq, sq_abs]
    ring
  have hcs : c ^ 2 ≤ β ^ 2 := by
    have hint1 : Integrable (fun ω ↦ (m ω - α) ^ 2 - 2 * c * |m ω - α|) P :=
      hdiff_sq_int.sub (hdiff_abs_int.const_mul _)
    rw [hexp_sq, integral_add hint1 (integrable_const (c ^ 2)),
      integral_sub hdiff_sq_int (hdiff_abs_int.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hvar] at hsq_nonneg
    change 0 ≤ β ^ 2 - 2 * c * c + c ^ 2 at hsq_nonneg
    linarith
  have hc_le : c ≤ β := (sq_le_sq₀ hc_nonneg hβ).mp hcs
  calc ∫ ω, ‖(1 : Matrix (Fin dX) (Fin dX) ℝ) - m ω • (1 : Matrix (Fin dX) (Fin dX) ℝ)‖ ∂P
      ≤ ∫ ω, (|1 - α| + |m ω - α|) ∂P := integral_mono hmat_int hdom_int hpt
    _ = |1 - α| + c := by
        rw [integral_add (integrable_const _) hdiff_abs_int, integral_const, probReal_univ,
          one_smul]
    _ ≤ |1 - α| + β := add_le_add le_rfl hc_le

end GaussianConditionOne

end Papers.arxiv_2607_26552
