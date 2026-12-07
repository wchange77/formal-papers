module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangyi Wang, Jiaxu Liu, Song Chen, Chao
   Xu, Shengze Cai, "Learning Provable Neural Network Observer for Uncertain Dynamical Systems",
   arXiv:2609.30819 (v2), https://arxiv.org/abs/2609.30819. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_30819.ObserverSystem
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Pointwise Lyapunov Stability, Local Stability Radii, and Uniform Radius Lower Bounds

Formalization of the pointwise Lyapunov decrease criterion (Lemma 1), zero-violation Stage I
consequence (Lemma 3), Lipschitz regularity assumption (Assumption 1), explicit quadratic local
stability radius (Theorem 1), and uniform positive lower bound on certified radii over compact
error-state domains (Corollary 1) from Sections 2–3 and Appendix C of `arXiv:2609.30819v2`
(*Learning Provable Neural Network Observer for Uncertain Dynamical Systems* by Zhangyi Wang,
Jiaxu Liu, Song Chen, Chao Xu, and Shengze Cai).

## Main declarations

- `hasDerivAt_quadLyapunov_along_errorDynamics`, `lyapunov_deriv_le_neg_mul`,
  `quadLyapunov_exp_decay_of_pointwise`, `quadLyapunov_local_exp_decay_of_pointwise`,
  `observer_quadLyapunov_exp_decay_of_pointwise`:
  pointwise Lyapunov inequality `F_V(η, θ) ≤ 0` implies `V̇ ≤ -ρ V` and exponential decay along
  error trajectories (Lemma 1).
- `lyapunovUpperBound_le_neg_of_pointLoss_eq_zero`,
  `lyapunovUpperBound_le_neg_of_pointLyapunovLoss_le`: vanishing empirical violation in Stage I
  implies strict decrease `F_V(η_i, θ^*) ≤ -ξ < 0` at every sample (Lemma 3).
- `radiusLinearCoeff`, `radiusQuadCoeff`, `localStabilityRadius`,
  `localStabilityRadius_pos`, `quadratic_eq_zero_of_localStabilityRadius`,
  `lyapunovUpperBound_nonpos_on_closedBall`, `lyapunovUpperBound_nonpos_on_ball`,
  `lyapunov_deriv_le_neg_mul_on_closedBall`, `quadLyapunov_exp_decay_Icc_on_closedBall`:
  quadratic growth bound on `F_V(η, θ) - F_V(η_s, θ)`, explicit local stability radius `r_s`,
  and Lyapunov decrease / finite-interval exponential decay inside the certified neighborhood
  (Theorem 1, Eq. (9)).
- `uniformStabilityRadius`, `uniformStabilityRadius_pos`,
  `uniformStabilityRadius_le_localStabilityRadius`, `exists_uniform_localStabilityRadius`:
  uniform strictly positive lower bound `r_min > 0` across all samples in a compact domain `X`
  (Corollary 1).

## Source correspondence

- `main.tex`, Section `sec-pro` (Lemma `thm-lyapunov`,
  Equation (4) `eqn-Point`), Section `sec-analysis` (Lemma `lem-local`, Assumption `asp-lip`,
  Theorem `thm-local_radius` Eq. (9), Corollary `cor-rad`), and Appendix `prf-all`
  (`prf-lem-local`, `prf-local_radius`, `prf-rad` Eqs. (22)–(29)).

## Formalization Notes

None in this module; see `Papers/arxiv-2609.30819/README.md` (`#formalization-notes`) for the
disturbance-and-margin conditions refining Remark 3 (`Θ_LMI ⊆ Θ_point`).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2609_30819

/-! ### 1. Pointwise Lyapunov Criterion and Trajectory Decay (Lemma 1) -/

section PointwiseLyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma two_mul_inner_mulVec_add_mul_quadLyapunov (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ρ : ℝ) (η : EuclideanSpace ℝ ι) :
    2 * ⟪(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η,
        (EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ η.ofLp)⟫_ℝ +
      ρ * quadLyapunov P η =
      ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε + ρ • P)) η⟫_ℝ := by
  rw [quadLyapunov_def]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial]
  have hsym : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial P, hP.eq]
  have h0 : (Aε *ᵥ η.ofLp) ⬝ᵥ (P *ᵥ η.ofLp) = (P *ᵥ η.ofLp) ⬝ᵥ (Aε *ᵥ η.ofLp) :=
    dotProduct_comm _ _
  have h1 : ((Aεᵀ * P) *ᵥ η.ofLp) ⬝ᵥ η.ofLp = (P *ᵥ η.ofLp) ⬝ᵥ (Aε *ᵥ η.ofLp) := by
    rw [dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
  have h2 : ((P * Aε) *ᵥ η.ofLp) ⬝ᵥ η.ofLp = (P *ᵥ η.ofLp) ⬝ᵥ (Aε *ᵥ η.ofLp) := by
    rw [dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hsym]
  have h3 : ((ρ • P) *ᵥ η.ofLp) ⬝ᵥ η.ofLp = ρ * ((P *ᵥ η.ofLp) ⬝ᵥ η.ofLp) := by
    rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
  have h4 : ((EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ η.ofLp)).ofLp = Aε *ᵥ η.ofLp := rfl
  rw [h4, Matrix.add_mulVec, Matrix.add_mulVec, add_dotProduct, add_dotProduct, h0, h1, h2, h3]
  ring

private noncomputable def errorLyapunovDeriv (Aε P : Matrix ι ι ℝ)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ε : ℝ)
    (η w : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) : ℝ :=
  ((2 : ℝ) • innerSL ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) (η τ)))
    ((EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ (η τ).ofLp) - ν (η τ) + ε • w τ)

private lemma errorLyapunovDeriv_le (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ρ ε Mw : ℝ) (hε : 0 ≤ ε) (η w : ℝ → EuclideanSpace ℝ ι) (τ : ℝ)
    (hw : ‖w τ‖ ≤ Mw) :
    errorLyapunovDeriv Aε P ν ε η w τ ≤
      -ρ * quadLyapunov P (η τ) + lyapunovUpperBound Aε P ν ρ ε Mw (η τ) := by
  simp only [errorLyapunovDeriv, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_add_right, inner_sub_right, inner_smul_right,
    lyapunovUpperBound_eq_of_isHermitian Aε hP ν ρ ε Mw (η τ)]
  set pη : EuclideanSpace ℝ ι := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) (η τ)
  have hquad := two_mul_inner_mulVec_add_mul_quadLyapunov Aε hP ρ (η τ)
  have hcomm : ⟪pη, ν (η τ)⟫_ℝ = ⟪ν (η τ), pη⟫_ℝ := real_inner_comm _ _
  have hw_inner : ⟪pη, w τ⟫_ℝ ≤ Mw * ‖pη‖ := by
    calc ⟪pη, w τ⟫_ℝ ≤ ‖pη‖ * ‖w τ‖ := real_inner_le_norm _ _
      _ ≤ ‖pη‖ * Mw := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = Mw * ‖pη‖ := mul_comm _ _
  have hw_scaled : 2 * ε * ⟪pη, w τ⟫_ℝ ≤ 2 * ε * Mw * ‖pη‖ := by
    have h2ε : 0 ≤ 2 * ε := by positivity
    calc 2 * ε * ⟪pη, w τ⟫_ℝ ≤ 2 * ε * (Mw * ‖pη‖) :=
          mul_le_mul_of_nonneg_left hw_inner h2ε
      _ = 2 * ε * Mw * ‖pη‖ := by ring
  linarith

/-- Along any solution `η` of `η̇ = A_ε η - ν(η) + ε w`, the derivative of `V(η) = ηᵀ P η`
satisfies `V̇(η(τ)) + ρ V(η(τ)) ≤ F_V(η(τ), θ)` whenever `P` is symmetric, `0 ≤ ε`, and
`‖w(τ)‖ ≤ M_w`. -/
theorem hasDerivAt_quadLyapunov_along_errorDynamics (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ρ ε Mw : ℝ) (hε : 0 ≤ ε) {η w : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hη : HasDerivAt η
      ((EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ (η τ).ofLp) - ν (η τ) + ε • w τ) τ)
    (hw : ‖w τ‖ ≤ Mw) :
    ∃ dV : ℝ, HasDerivAt (fun t ↦ quadLyapunov P (η t)) dV τ ∧
      dV ≤ -ρ * quadLyapunov P (η τ) + lyapunovUpperBound Aε P ν ρ ε Mw (η τ) :=
  ⟨errorLyapunovDeriv Aε P ν ε η w τ,
    (hasFDerivAt_quadLyapunov hP (η τ)).comp_hasDerivAt τ hη,
    errorLyapunovDeriv_le Aε hP ν ρ ε Mw hε η w τ hw⟩

/-- **Lemma 1 (Pointwise Lyapunov decrease criterion)**: if `F_V(η(τ), θ) ≤ 0`, `P` is
symmetric, `0 ≤ ε`, and `‖w(τ)‖ ≤ M_w`, then the time derivative of `V(η) = ηᵀ P η` satisfies
`V̇(η(τ)) ≤ -ρ V(η(τ))`. -/
theorem lyapunov_deriv_le_neg_mul (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ρ ε Mw : ℝ) (hε : 0 ≤ ε) {η w : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hη : HasDerivAt η
      ((EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ (η τ).ofLp) - ν (η τ) + ε • w τ) τ)
    (hw : ‖w τ‖ ≤ Mw) (hFV : lyapunovUpperBound Aε P ν ρ ε Mw (η τ) ≤ 0) :
    ∃ dV : ℝ, HasDerivAt (fun t ↦ quadLyapunov P (η t)) dV τ ∧
      dV ≤ -ρ * quadLyapunov P (η τ) := by
  obtain ⟨dV, hdV, hle⟩ :=
    hasDerivAt_quadLyapunov_along_errorDynamics Aε hP ν ρ ε Mw hε hη hw
  exact ⟨dV, hdV, by linarith⟩

/-- **Exponential stability from pointwise Lyapunov inequality (Lemma 1 trajectory form)**:
if `η` stays in `D` on `[t₀, ∞)`, `‖w(τ)‖ ≤ M_w`, and `F_V(z, θ) ≤ 0` for all `z ∈ D`, then
`V(η(t)) ≤ V(η(t₀)) exp(-ρ (t - t₀))` for all `t ≥ t₀`. -/
theorem quadLyapunov_exp_decay_of_pointwise (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ρ ε Mw : ℝ) (hε : 0 ≤ ε) {D : Set (EuclideanSpace ℝ ι)}
    {η w : ℝ → EuclideanSpace ℝ ι} {t₀ : ℝ}
    (hη_mem : ∀ τ ≥ t₀, η τ ∈ D)
    (hη_ode : ∀ τ ≥ t₀, HasDerivAt η
      ((EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ (η τ).ofLp) - ν (η τ) + ε • w τ) τ)
    (hw : ∀ τ ≥ t₀, ‖w τ‖ ≤ Mw)
    (hFV : ∀ z ∈ D, lyapunovUpperBound Aε P ν ρ ε Mw z ≤ 0)
    {t : ℝ} (ht : t₀ ≤ t) :
    quadLyapunov P (η t) ≤ quadLyapunov P (η t₀) * Real.exp (-ρ * (t - t₀)) := by
  have hV_cont : ContinuousOn (fun s ↦ quadLyapunov P (η s)) (Ici t₀) := fun τ hτ ↦
    ((continuous_quadLyapunov P).continuousAt.comp (hη_ode τ hτ).continuousAt).continuousWithinAt
  have hV_deriv : ∀ τ ∈ Ici t₀, HasDerivWithinAt (fun s ↦ quadLyapunov P (η s))
      (errorLyapunovDeriv Aε P ν ε η w τ) (Ici τ) τ := fun τ hτ ↦
    ((hasFDerivAt_quadLyapunov hP (η τ)).comp_hasDerivAt τ (hη_ode τ hτ)).hasDerivWithinAt
  have hV_le : ∀ τ ∈ Ici t₀, errorLyapunovDeriv Aε P ν ε η w τ ≤ -ρ * quadLyapunov P (η τ) :=
    fun τ hτ ↦ by
      linarith [errorLyapunovDeriv_le Aε hP ν ρ ε Mw hε η w τ (hw τ hτ),
        hFV (η τ) (hη_mem τ hτ)]
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht

/-- **Local sublevel invariance and exponential decay (Lemma 1 local form)**: if `P` is positive
definite, `0 < ρ`, `c > 0`, `{z | V(z) ≤ c} ⊆ D`, `F_V(z, θ) ≤ 0` on `D`, and `V(η(t₀)) ≤ c`,
then `V(η(t)) ≤ c` and `V(η(t)) ≤ V(η(t₀)) exp(-ρ (t - t₀))` for all `t ≥ t₀`. -/
theorem quadLyapunov_local_exp_decay_of_pointwise (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {ρ ε Mw c : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε) (hc : 0 < c)
    {D : Set (EuclideanSpace ℝ ι)} (hsub : {z | quadLyapunov P z ≤ c} ⊆ D)
    {η w : ℝ → EuclideanSpace ℝ ι} {t₀ : ℝ}
    (hη_ode : ∀ τ ≥ t₀, HasDerivAt η
      ((EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ (η τ).ofLp) - ν (η τ) + ε • w τ) τ)
    (hw : ∀ τ ≥ t₀, ‖w τ‖ ≤ Mw)
    (hFV : ∀ z ∈ D, lyapunovUpperBound Aε P ν ρ ε Mw z ≤ 0)
    (hinit : quadLyapunov P (η t₀) ≤ c) {t : ℝ} (ht : t₀ ≤ t) :
    quadLyapunov P (η t) ≤ c ∧
      quadLyapunov P (η t) ≤ quadLyapunov P (η t₀) * Real.exp (-ρ * (t - t₀)) := by
  have hV_cont : ContinuousOn (fun s ↦ quadLyapunov P (η s)) (Ici t₀) := fun τ hτ ↦
    ((continuous_quadLyapunov P).continuousAt.comp (hη_ode τ hτ).continuousAt).continuousWithinAt
  have hV_deriv : ∀ τ ∈ Ici t₀, HasDerivWithinAt (fun s ↦ quadLyapunov P (η s))
      (errorLyapunovDeriv Aε P ν ε η w τ) (Ici τ) τ := fun τ hτ ↦
    ((hasFDerivAt_quadLyapunov hP.isHermitian (η τ)).comp_hasDerivAt τ
      (hη_ode τ hτ)).hasDerivWithinAt
  have hV_le : ∀ τ ∈ Ici t₀, quadLyapunov P (η τ) ≤ c →
      errorLyapunovDeriv Aε P ν ε η w τ ≤ -ρ * quadLyapunov P (η τ) := fun τ hτ hVc ↦ by
    linarith [errorLyapunovDeriv_le Aε hP.isHermitian ν ρ ε Mw hε η w τ (hw τ hτ),
      hFV (η τ) (hsub hVc)]
  exact ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hρ hc hV_cont hV_deriv hinit hV_le ht

end PointwiseLyapunov

/-- **Observer stretched-time exponential decay from pointwise inequality (Lemma 1 + Section 2)**:
for any `obs : ObserverConfig nIn nU nOut nDist`, plant trajectory `x`, observer estimates
`(x̂_1, x̂_2)`, and disturbance `K` with `‖K̇(t)‖ ≤ M_w`, if the pointwise inequality
`F_V(η, θ) ≤ 0` holds on an invariant sublevel `{z | V(z) ≤ c} ⊆ D`, then the stretched-time
error trajectory `η(τ) = (ε⁻¹ (x(ε τ) - x̂_1(ε τ)), K(ε τ) - x̂_2(ε τ))` satisfies
`V(η(τ)) ≤ V(η(τ₀)) exp(-ρ (τ - τ₀))` for all `τ ≥ τ₀`. -/
theorem observer_quadLyapunov_exp_decay_of_pointwise {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist) (heps : 0 < obs.eps)
    {P : Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ} (hP : P.PosDef)
    {ρ Mw c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    {D : Set (EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist))}
    (hsub : {z | quadLyapunov P z ≤ c} ⊆ D)
    {x xHat1 : ℝ → EuclideanSpace ℝ (Fin nIn)}
    {disturbance distDot xHat2 : ℝ → EuclideanSpace ℝ (Fin nDist)}
    {u : ℝ → EuclideanSpace ℝ (Fin nU)} {τ₀ : ℝ}
    (hx : ∀ τ ≥ τ₀, ∀ i, HasDerivAt (fun t ↦ (x t).ofLp i)
      ((obs.plant.A *ᵥ (x (obs.eps * τ)).ofLp +
        obs.plant.B *ᵥ (u (obs.eps * τ)).ofLp +
        obs.plant.Bω *ᵥ (disturbance (obs.eps * τ)).ofLp) i) (obs.eps * τ))
    (hxHat1 : ∀ τ ≥ τ₀, ∀ i, HasDerivAt (fun t ↦ (xHat1 t).ofLp i)
      ((obs.plant.A *ᵥ (xHat1 (obs.eps * τ)).ofLp +
        obs.plant.B *ᵥ (u (obs.eps * τ)).ofLp +
        obs.plant.Bω *ᵥ (xHat2 (obs.eps * τ)).ofLp) i +
        (obs.stateNet.eval ((EuclideanSpace.equiv (Fin obs.stateNet.inDim) ℝ).symm
          (fun k ↦ (obs.eps⁻¹ • (obs.plant.C *ᵥ (x (obs.eps * τ)).ofLp -
            obs.plant.C *ᵥ (xHat1 (obs.eps * τ)).ofLp))
            (Fin.cast obs.stateNet_in k)))).ofLp
          (Fin.cast obs.stateNet_out.symm i)) (obs.eps * τ))
    (hxHat2 : ∀ τ ≥ τ₀, ∀ j, HasDerivAt (fun t ↦ (xHat2 t).ofLp j)
      (obs.eps⁻¹ * (obs.distNet.eval ((EuclideanSpace.equiv (Fin obs.distNet.inDim) ℝ).symm
        (fun k ↦ (obs.eps⁻¹ • (obs.plant.C *ᵥ (x (obs.eps * τ)).ofLp -
          obs.plant.C *ᵥ (xHat1 (obs.eps * τ)).ofLp))
          (Fin.cast obs.distNet_in k)))).ofLp
        (Fin.cast obs.distNet_out.symm j)) (obs.eps * τ))
    (hdist : ∀ τ ≥ τ₀, ∀ j, HasDerivAt (fun t ↦ (disturbance t).ofLp j)
      ((distDot (obs.eps * τ)).ofLp j) (obs.eps * τ))
    (hdistDot_bd : ∀ τ ≥ τ₀, ‖distDot (obs.eps * τ)‖ ≤ Mw)
    (hFV : ∀ z ∈ D,
      lyapunovUpperBound (errorStateMatrix obs) P (observerNonlinearity obs) ρ obs.eps Mw z ≤ 0)
    (hinit : quadLyapunov P ((EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
      (Sum.elim (fun i ↦ obs.eps⁻¹ * ((x (obs.eps * τ₀)).ofLp i - (xHat1 (obs.eps * τ₀)).ofLp i))
        (fun j ↦ (disturbance (obs.eps * τ₀)).ofLp j - (xHat2 (obs.eps * τ₀)).ofLp j))) ≤ c)
    {τ : ℝ} (hτ : τ₀ ≤ τ) :
    let η : ℝ → EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist) := fun s ↦
      (EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
        (Sum.elim (fun i ↦ obs.eps⁻¹ * ((x (obs.eps * s)).ofLp i - (xHat1 (obs.eps * s)).ofLp i))
          (fun j ↦ (disturbance (obs.eps * s)).ofLp j - (xHat2 (obs.eps * s)).ofLp j))
    quadLyapunov P (η τ) ≤ c ∧
      quadLyapunov P (η τ) ≤ quadLyapunov P (η τ₀) * Real.exp (-ρ * (τ - τ₀)) := by
  intro η
  let w : ℝ → EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist) := fun s ↦
    (EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
      (Sum.elim 0 (fun j ↦ (distDot (obs.eps * s)).ofLp j))
  have hw : ∀ s ≥ τ₀, ‖w s‖ ≤ Mw := fun s hs ↦ by
    have hnorm : ‖w s‖ = ‖distDot (obs.eps * s)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_sum_type]
      simp [w]
    rw [hnorm]
    exact hdistDot_bd s hs
  exact quadLyapunov_local_exp_decay_of_pointwise (errorStateMatrix obs) hP
    (observerNonlinearity obs) hρ heps.le hc hsub
    (fun s hs ↦ observerErrorDynamics_eq obs heps.ne' (hx s hs) (hxHat1 s hs) (hxHat2 s hs)
      (hdist s hs))
    hw hFV hinit hτ

/-! ### 2. Zero-Violation Stage I Loss Implication (Lemma 3) -/

section ZeroViolationLoss

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 3 (Strict pointwise Lyapunov decrease at zero-violation samples)**: if `0 < N` and
the empirical violation term `(1 / N) ∑_{i=1}^N [F_V(η_i, θ^*) + ξ]_+` equals `0`, then
`F_V(η_i, θ^*) ≤ -ξ` (and `< 0` when `0 < ξ`) for every sample `η_i`. -/
theorem lyapunovUpperBound_le_neg_of_pointLoss_eq_zero (Aε P : Matrix ι ι ℝ)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ρ ε Mw ξ : ℝ) {N : ℕ} (hN : 0 < N)
    (samples : Fin N → EuclideanSpace ℝ ι)
    (hzero : ((1 : ℝ) / N) *
      (∑ i : Fin N, max 0 (lyapunovUpperBound Aε P ν ρ ε Mw (samples i) + ξ)) = 0) :
    ∀ i : Fin N, lyapunovUpperBound Aε P ν ρ ε Mw (samples i) ≤ -ξ := by
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / N := by positivity
  have hsum_zero :
      (∑ i : Fin N, max 0 (lyapunovUpperBound Aε P ν ρ ε Mw (samples i) + ξ)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hinv_pos.ne'
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ max 0 (lyapunovUpperBound Aε P ν ρ ε Mw (samples i) + ξ) :=
    fun i _ ↦ le_max_left 0 _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hsum_zero
  intro i
  have hi : max 0 (lyapunovUpperBound Aε P ν ρ ε Mw (samples i) + ξ) = 0 :=
    hsum_zero i (Finset.mem_univ i)
  have hle : lyapunovUpperBound Aε P ν ρ ε Mw (samples i) + ξ ≤ 0 :=
    (le_max_right 0 _).trans_eq hi
  linarith

/-- Strict negativity corollary of Lemma 3 when `0 < ξ`. -/
theorem lyapunovUpperBound_lt_zero_of_pointLoss_eq_zero (Aε P : Matrix ι ι ℝ)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ρ ε Mw ξ : ℝ) (hξ : 0 < ξ)
    {N : ℕ} (hN : 0 < N) (samples : Fin N → EuclideanSpace ℝ ι)
    (hzero : ((1 : ℝ) / N) *
      (∑ i : Fin N, max 0 (lyapunovUpperBound Aε P ν ρ ε Mw (samples i) + ξ)) = 0) :
    ∀ i : Fin N, lyapunovUpperBound Aε P ν ρ ε Mw (samples i) < 0 := fun i ↦
  lt_of_le_of_lt
    (lyapunovUpperBound_le_neg_of_pointLoss_eq_zero Aε P ν ρ ε Mw ξ hN samples hzero i)
    (neg_lt_zero.mpr hξ)

/-- **Lemma 3 in terms of `pointLyapunovLoss`**: if `0 < N` and
`L_point(θ^*) ≤ γ ‖θ^*‖^2`, then `F_V(η_i, θ^*) ≤ -ξ` for every sample `η_i`. -/
theorem lyapunovUpperBound_le_neg_of_pointLyapunovLoss_le {Θ : Type*}
    (Aε P : Matrix ι ι ℝ) (ν : Θ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (paramNormSq : Θ → ℝ) (ρ ε Mw ξ γ : ℝ) {N : ℕ} (hN : 0 < N)
    (samples : Fin N → EuclideanSpace ℝ ι) (theta : Θ)
    (hloss : pointLyapunovLoss Aε P ν paramNormSq ρ ε Mw ξ γ samples theta ≤
      γ * paramNormSq theta) :
    ∀ i : Fin N, lyapunovUpperBound Aε P (ν theta) ρ ε Mw (samples i) ≤ -ξ := by
  rw [pointLyapunovLoss_def] at hloss
  have hnonneg : 0 ≤ ((1 : ℝ) / N) *
      (∑ i : Fin N, max 0 (lyapunovUpperBound Aε P (ν theta) ρ ε Mw (samples i) + ξ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ le_max_left 0 _)
  have hzero : ((1 : ℝ) / N) *
      (∑ i : Fin N, max 0 (lyapunovUpperBound Aε P (ν theta) ρ ε Mw (samples i) + ξ)) = 0 :=
    le_antisymm (by linarith) hnonneg
  exact lyapunovUpperBound_le_neg_of_pointLoss_eq_zero Aε P (ν theta) ρ ε Mw ξ hN samples hzero

end ZeroViolationLoss

/-! ### 3. Local Stability Radius under Lipschitz Continuity (Assumption 1 & Theorem 1) -/

private lemma isHermitian_lyapunovQ {ι : Type*} [Fintype ι] (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ρ : ℝ) :
    (Aεᵀ * P + P * Aε + ρ • P).IsHermitian := by
  ext i j
  have hp : ∀ a b : ι, P a b = P b a := fun a b ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrArg (fun M : Matrix ι ι ℝ ↦ M b a) hP.eq
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
  rw [add_comm (∑ x, Aε x j * P x i)]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, hp j k]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, hp k i]
  · rw [hp j i]

section LocalRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear coefficient `C_1(η_s) = 2‖Q η_s‖ + 2‖P η_s‖ L_ν + 2‖P ν(η_s)‖ + 2 ε M_w ‖P‖` in the
local quadratic growth bound for `F_V(η, θ) - F_V(η_s, θ)` (Theorem 1). -/
noncomputable def radiusLinearCoeff (Aε P : Matrix ι ι ℝ)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ρ ε Mw Lν : ℝ)
    (ηs : EuclideanSpace ℝ ι) : ℝ :=
  2 * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε + ρ • P)) ηs‖ +
    2 * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) ηs‖ * Lν +
    2 * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) (ν ηs)‖ +
    2 * ε * Mw * ‖P‖

/-- Definitional equality for `radiusLinearCoeff`. -/
theorem radiusLinearCoeff_def (Aε P : Matrix ι ι ℝ)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ρ ε Mw Lν : ℝ)
    (ηs : EuclideanSpace ℝ ι) :
    radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs =
      2 * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε + ρ • P)) ηs‖ +
        2 * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) ηs‖ * Lν +
        2 * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) (ν ηs)‖ +
        2 * ε * Mw * ‖P‖ := rfl

/-- Quadratic coefficient `C_2 = ‖Q‖ + 2‖P‖ L_ν` in the local quadratic growth bound for
`F_V(η, θ) - F_V(η_s, θ)` (Theorem 1). -/
noncomputable def radiusQuadCoeff (Aε P : Matrix ι ι ℝ) (ρ Lν : ℝ) : ℝ :=
  ‖Aεᵀ * P + P * Aε + ρ • P‖ + 2 * ‖P‖ * Lν

/-- Definitional equality for `radiusQuadCoeff`. -/
theorem radiusQuadCoeff_def (Aε P : Matrix ι ι ℝ) (ρ Lν : ℝ) :
    radiusQuadCoeff Aε P ρ Lν = ‖Aεᵀ * P + P * Aε + ρ • P‖ + 2 * ‖P‖ * Lν := rfl

/-- Nonnegativity of `radiusLinearCoeff`. -/
theorem radiusLinearCoeff_nonneg (Aε P : Matrix ι ι ℝ)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ρ : ℝ) {ε Mw Lν : ℝ}
    (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hLν : 0 ≤ Lν) (ηs : EuclideanSpace ℝ ι) :
    0 ≤ radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs := by
  rw [radiusLinearCoeff_def]
  positivity

/-- Nonnegativity of `radiusQuadCoeff`. -/
theorem radiusQuadCoeff_nonneg (Aε P : Matrix ι ι ℝ) (ρ : ℝ) {Lν : ℝ} (hLν : 0 ≤ Lν) :
    0 ≤ radiusQuadCoeff Aε P ρ Lν := by
  rw [radiusQuadCoeff_def]
  positivity

/-- **Quadratic local increment bound (Appendix C.2)**: under Assumption 1
(`‖ν(η) - ν(η_s)‖ ≤ L_ν ‖η - η_s‖`),
`F_V(η, θ) - F_V(η_s, θ) ≤ C_1(η_s) ‖η - η_s‖ + C_2 ‖η - η_s‖²`. -/
theorem lyapunovUpperBound_sub_le (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {ρ ε Mw Lν : ℝ} (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hLν : 0 ≤ Lν)
    {η ηs : EuclideanSpace ℝ ι} (hLip : ‖ν η - ν ηs‖ ≤ Lν * ‖η - ηs‖) :
    lyapunovUpperBound Aε P ν ρ ε Mw η - lyapunovUpperBound Aε P ν ρ ε Mw ηs ≤
      radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs * ‖η - ηs‖ +
        radiusQuadCoeff Aε P ρ Lν * ‖η - ηs‖ ^ 2 := by
  rw [lyapunovUpperBound_eq_of_isHermitian Aε hP ν ρ ε Mw η,
    lyapunovUpperBound_eq_of_isHermitian Aε hP ν ρ ε Mw ηs,
    radiusLinearCoeff_def, radiusQuadCoeff_def]
  set Q := Aεᵀ * P + P * Aε + ρ • P
  set clmQ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q
  set clmP := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P
  set ζ := η - ηs
  have hη : η = ηs + ζ := by rw [add_comm, sub_add_cancel]
  have hQ : Q.IsHermitian := isHermitian_lyapunovQ Aε hP ρ
  have hadjQ : ⟪ζ, clmQ ηs⟫_ℝ = ⟪clmQ ηs, ζ⟫_ℝ := real_inner_comm _ _
  have hadjQ' : ⟪ηs, clmQ ζ⟫_ℝ = ⟪clmQ ηs, ζ⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_left
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q) ηs ζ
    rw [Matrix.adjoint_toEuclideanCLM, hQ.eq] at h
    simpa [clmQ, real_inner_comm] using h
  have hquad_eq : ⟪η, clmQ η⟫_ℝ - ⟪ηs, clmQ ηs⟫_ℝ =
      2 * ⟪clmQ ηs, ζ⟫_ℝ + ⟪ζ, clmQ ζ⟫_ℝ := by
    conv_lhs => rw [hη, map_add, inner_add_left, inner_add_right, inner_add_right, hadjQ, hadjQ']
    ring
  have hquad_le : ⟪η, clmQ η⟫_ℝ - ⟪ηs, clmQ ηs⟫_ℝ ≤
      2 * ‖clmQ ηs‖ * ‖ζ‖ + ‖Q‖ * ‖ζ‖ ^ 2 := by
    rw [hquad_eq]
    have h1 : ⟪clmQ ηs, ζ⟫_ℝ ≤ ‖clmQ ηs‖ * ‖ζ‖ := real_inner_le_norm _ _
    have h2 : ⟪ζ, clmQ ζ⟫_ℝ ≤ ‖Q‖ * ‖ζ‖ ^ 2 := by
      calc ⟪ζ, clmQ ζ⟫_ℝ ≤ ‖ζ‖ * ‖clmQ ζ‖ := real_inner_le_norm _ _
        _ ≤ ‖ζ‖ * (‖clmQ‖ * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left (clmQ.le_opNorm ζ) (norm_nonneg _)
        _ = ‖Q‖ * ‖ζ‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
    linarith
  set dν := ν η - ν ηs
  have hν : ν η = dν + ν ηs := (sub_add_cancel (ν η) (ν ηs)).symm
  have hadjP : ⟪ν ηs, clmP ζ⟫_ℝ = ⟪clmP (ν ηs), ζ⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_left
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) (ν ηs) ζ
    rw [Matrix.adjoint_toEuclideanCLM, hP.eq] at h
    simpa [clmP, real_inner_comm] using h
  have hnonlin_eq : -2 * ⟪ν η, clmP η⟫_ℝ + 2 * ⟪ν ηs, clmP ηs⟫_ℝ =
      -2 * ⟪dν, clmP ηs⟫_ℝ - 2 * ⟪clmP (ν ηs), ζ⟫_ℝ - 2 * ⟪dν, clmP ζ⟫_ℝ := by
    have hterm : ⟪ν η, clmP η⟫_ℝ =
        ⟪dν, clmP ηs⟫_ℝ + ⟪clmP (ν ηs), ζ⟫_ℝ + ⟪dν, clmP ζ⟫_ℝ + ⟪ν ηs, clmP ηs⟫_ℝ := by
      conv_lhs =>
        rw [hν, hη, map_add, inner_add_left, inner_add_right, inner_add_right, hadjP]
      ring
    linarith
  have hnonlin_le : -2 * ⟪ν η, clmP η⟫_ℝ + 2 * ⟪ν ηs, clmP ηs⟫_ℝ ≤
      (2 * ‖clmP ηs‖ * Lν + 2 * ‖clmP (ν ηs)‖) * ‖ζ‖ + (2 * ‖P‖ * Lν) * ‖ζ‖ ^ 2 := by
    rw [hnonlin_eq]
    have h1 : -⟪dν, clmP ηs⟫_ℝ ≤ ‖clmP ηs‖ * Lν * ‖ζ‖ := by
      calc -⟪dν, clmP ηs⟫_ℝ ≤ |⟪dν, clmP ηs⟫_ℝ| := neg_le_abs _
        _ ≤ ‖dν‖ * ‖clmP ηs‖ := abs_real_inner_le_norm _ _
        _ ≤ (Lν * ‖ζ‖) * ‖clmP ηs‖ :=
            mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
        _ = ‖clmP ηs‖ * Lν * ‖ζ‖ := by ring
    have h2 : -⟪clmP (ν ηs), ζ⟫_ℝ ≤ ‖clmP (ν ηs)‖ * ‖ζ‖ := by
      calc -⟪clmP (ν ηs), ζ⟫_ℝ ≤ |⟪clmP (ν ηs), ζ⟫_ℝ| := neg_le_abs _
        _ ≤ ‖clmP (ν ηs)‖ * ‖ζ‖ := abs_real_inner_le_norm _ _
    have h3 : -⟪dν, clmP ζ⟫_ℝ ≤ ‖P‖ * Lν * ‖ζ‖ ^ 2 := by
      calc -⟪dν, clmP ζ⟫_ℝ ≤ |⟪dν, clmP ζ⟫_ℝ| := neg_le_abs _
        _ ≤ ‖dν‖ * ‖clmP ζ‖ := abs_real_inner_le_norm _ _
        _ ≤ (Lν * ‖ζ‖) * (‖clmP‖ * ‖ζ‖) :=
            mul_le_mul hLip (clmP.le_opNorm ζ) (norm_nonneg _) (by positivity)
        _ = ‖P‖ * Lν * ‖ζ‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
    linarith
  have hdist_le : 2 * ε * Mw * ‖clmP η‖ - 2 * ε * Mw * ‖clmP ηs‖ ≤
      2 * ε * Mw * ‖P‖ * ‖ζ‖ := by
    have hdiff : ‖clmP η‖ - ‖clmP ηs‖ ≤ ‖P‖ * ‖ζ‖ := by
      calc ‖clmP η‖ - ‖clmP ηs‖ ≤ ‖clmP η - clmP ηs‖ := norm_sub_norm_le _ _
        _ = ‖clmP ζ‖ := by rw [← map_sub]
        _ ≤ ‖clmP‖ * ‖ζ‖ := clmP.le_opNorm ζ
        _ = ‖P‖ * ‖ζ‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
    have hcoeff : 0 ≤ 2 * ε * Mw := by positivity
    calc 2 * ε * Mw * ‖clmP η‖ - 2 * ε * Mw * ‖clmP ηs‖
        = (2 * ε * Mw) * (‖clmP η‖ - ‖clmP ηs‖) := by ring
      _ ≤ (2 * ε * Mw) * (‖P‖ * ‖ζ‖) := mul_le_mul_of_nonneg_left hdiff hcoeff
      _ = 2 * ε * Mw * ‖P‖ * ‖ζ‖ := by ring
  linarith

/-- Explicit local stability radius `r_s` from Theorem 1:
- `(-C_1 + √(C_1^2 - 4 C_2 F_V)) / (2 C_2)` when `C_2 > 0`,
- `-F_V / C_1` when `C_2 = 0` and `C_1 > 0`,
- `1` in the degenerate case `C_2 = 0` and `C_1 = 0`. -/
noncomputable def localStabilityRadius (C1 C2 fv : ℝ) : ℝ :=
  if 0 < C2 then (-C1 + Real.sqrt (C1 ^ 2 - 4 * C2 * fv)) / (2 * C2)
  else if 0 < C1 then (-fv) / C1
  else 1

/-- Definitional equality for `localStabilityRadius`. -/
theorem localStabilityRadius_def (C1 C2 fv : ℝ) :
    localStabilityRadius C1 C2 fv =
      if 0 < C2 then (-C1 + Real.sqrt (C1 ^ 2 - 4 * C2 * fv)) / (2 * C2)
      else if 0 < C1 then (-fv) / C1
      else 1 := rfl

/-- Strictly positive local stability radius `r_s > 0` whenever `C_1 ≥ 0`, `C_2 ≥ 0`, and
`F_V < 0` (Theorem 1). -/
theorem localStabilityRadius_pos {C1 C2 fv : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hfv : fv < 0) :
    0 < localStabilityRadius C1 C2 fv := by
  rw [localStabilityRadius_def]
  by_cases hC2_pos : 0 < C2
  · simp only [hC2_pos, ↓reduceIte]
    have hlt : C1 ^ 2 < C1 ^ 2 - 4 * C2 * fv := by nlinarith
    have hsqrt : C1 < Real.sqrt (C1 ^ 2 - 4 * C2 * fv) := by
      calc C1 = Real.sqrt (C1 ^ 2) := (Real.sqrt_sq hC1).symm
        _ < Real.sqrt (C1 ^ 2 - 4 * C2 * fv) := Real.sqrt_lt_sqrt (sq_nonneg C1) hlt
    exact div_pos (by linarith) (by positivity)
  · have hC2_eq : C2 = 0 := le_antisymm (not_lt.mp hC2_pos) hC2
    simp only [hC2_eq, lt_self_iff_false, ↓reduceIte]
    split_ifs with hC1_pos
    · exact div_pos (neg_pos.mpr hfv) hC1_pos
    · exact zero_lt_one

/-- When `C_2 > 0`, `r_s = localStabilityRadius C_1 C_2 F_V` is the positive root of
`C_2 r_s^2 + C_1 r_s + F_V = 0` (Equation (9) of Theorem 1). -/
theorem quadratic_eq_zero_of_localStabilityRadius {C1 C2 fv : ℝ} (hC2 : 0 < C2) (hfv : fv ≤ 0) :
    C2 * (localStabilityRadius C1 C2 fv) ^ 2 + C1 * (localStabilityRadius C1 C2 fv) + fv = 0 := by
  rw [localStabilityRadius_def]
  simp only [hC2, ↓reduceIte]
  set s := Real.sqrt (C1 ^ 2 - 4 * C2 * fv)
  have hs : s ^ 2 = C1 ^ 2 - 4 * C2 * fv := Real.sq_sqrt (by nlinarith)
  field_simp [hC2.ne']
  nlinarith

/-- For every `0 ≤ d ≤ r_s`, the quadratic polynomial `C_2 d^2 + C_1 d + F_V` is nonpositive. -/
theorem quadratic_le_zero_of_le_localStabilityRadius {C1 C2 fv d : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hfv : fv < 0)
    (hd0 : 0 ≤ d) (hdr : d ≤ localStabilityRadius C1 C2 fv) :
    C2 * d ^ 2 + C1 * d + fv ≤ 0 := by
  by_cases hC2_pos : 0 < C2
  · set r := localStabilityRadius C1 C2 fv
    have hroot := quadratic_eq_zero_of_localStabilityRadius (C1 := C1) hC2_pos hfv.le
    have hsq : d ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hdr
    nlinarith
  · have hC2_eq : C2 = 0 := le_antisymm (not_lt.mp hC2_pos) hC2
    rw [hC2_eq, zero_mul, zero_add]
    by_cases hC1_pos : 0 < C1
    · have hr : localStabilityRadius C1 C2 fv = (-fv) / C1 := by
        rw [localStabilityRadius_def]
        simp only [hC2_eq, lt_self_iff_false, ↓reduceIte, hC1_pos]
      rw [hr] at hdr
      have hmul : C1 * d ≤ -fv := (le_div_iff₀' hC1_pos).mp hdr
      linarith
    · have hC1_eq : C1 = 0 := le_antisymm (not_lt.mp hC1_pos) hC1
      rw [hC1_eq, zero_mul, zero_add]
      exact hfv.le

/-- **Theorem 1 (Explicit local stability radius on closed balls)**: under Assumption 1 on `X`,
if `F_V(η_s, θ) < 0` at `η_s ∈ X`, then `r_s = localStabilityRadius C_1(η_s) C_2 F_V(η_s, θ) > 0`
and `F_V(η, θ) ≤ 0` for all `η ∈ closedBall η_s r_s ∩ X`. -/
theorem lyapunovUpperBound_nonpos_on_closedBall (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {ρ ε Mw Lν : ℝ} (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hLν : 0 ≤ Lν)
    {X : Set (EuclideanSpace ℝ ι)}
    (hLip : ∀ η₁ ∈ X, ∀ η₂ ∈ X, ‖ν η₁ - ν η₂‖ ≤ Lν * ‖η₁ - η₂‖)
    {ηs : EuclideanSpace ℝ ι} (hηs : ηs ∈ X)
    (hfv : lyapunovUpperBound Aε P ν ρ ε Mw ηs < 0) :
    let r_s := localStabilityRadius
      (radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs)
      (radiusQuadCoeff Aε P ρ Lν)
      (lyapunovUpperBound Aε P ν ρ ε Mw ηs)
    0 < r_s ∧ ∀ η ∈ Metric.closedBall ηs r_s ∩ X,
      lyapunovUpperBound Aε P ν ρ ε Mw η ≤ 0 := by
  intro r_s
  have hC1 : 0 ≤ radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs :=
    radiusLinearCoeff_nonneg Aε P ν ρ hε hMw hLν ηs
  have hC2 : 0 ≤ radiusQuadCoeff Aε P ρ Lν := radiusQuadCoeff_nonneg Aε P ρ hLν
  refine ⟨localStabilityRadius_pos hC1 hC2 hfv, fun η hη ↦ ?_⟩
  have hdist : ‖η - ηs‖ ≤ r_s := by simpa [dist_eq_norm] using hη.1
  have hinc := lyapunovUpperBound_sub_le Aε hP ν (ρ := ρ) hε hMw hLν (hLip η hη.2 ηs hηs)
  have hquad := quadratic_le_zero_of_le_localStabilityRadius hC1 hC2 hfv (norm_nonneg _) hdist
  linarith

/-- **Theorem 1 (Open-ball form `B(η_s, r_s) ∩ X`)**: under Assumption 1 on `X`, if
`F_V(η_s, θ) < 0` at `η_s ∈ X`, then `r_s > 0` and `F_V(η, θ) ≤ 0` for all
`η ∈ ball η_s r_s ∩ X`. -/
theorem lyapunovUpperBound_nonpos_on_ball (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {ρ ε Mw Lν : ℝ} (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hLν : 0 ≤ Lν)
    {X : Set (EuclideanSpace ℝ ι)}
    (hLip : ∀ η₁ ∈ X, ∀ η₂ ∈ X, ‖ν η₁ - ν η₂‖ ≤ Lν * ‖η₁ - η₂‖)
    {ηs : EuclideanSpace ℝ ι} (hηs : ηs ∈ X)
    (hfv : lyapunovUpperBound Aε P ν ρ ε Mw ηs < 0) :
    let r_s := localStabilityRadius
      (radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs)
      (radiusQuadCoeff Aε P ρ Lν)
      (lyapunovUpperBound Aε P ν ρ ε Mw ηs)
    0 < r_s ∧ ∀ η ∈ Metric.ball ηs r_s ∩ X,
      lyapunovUpperBound Aε P ν ρ ε Mw η ≤ 0 := by
  obtain ⟨hr, hcb⟩ :=
    lyapunovUpperBound_nonpos_on_closedBall Aε hP ν hε hMw hLν hLip hηs hfv
  exact ⟨hr, fun η hη ↦ hcb η ⟨Metric.ball_subset_closedBall hη.1, hη.2⟩⟩

/-- **Combined Theorem 1 + Lemma 1 (Pointwise ODE decrease inside the certified neighborhood)**:
at any point `η(τ) ∈ closedBall η_s r_s ∩ X` around a sample `η_s ∈ X` with `F_V(η_s, θ) < 0`,
the time derivative of `V(η(τ))` along the error ODE satisfies `V̇(η(τ)) ≤ -ρ V(η(τ))`
(Appendix C.2). -/
theorem lyapunov_deriv_le_neg_mul_on_closedBall (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {ρ ε Mw Lν : ℝ} (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hLν : 0 ≤ Lν)
    {X : Set (EuclideanSpace ℝ ι)}
    (hLip : ∀ η₁ ∈ X, ∀ η₂ ∈ X, ‖ν η₁ - ν η₂‖ ≤ Lν * ‖η₁ - η₂‖)
    {ηs : EuclideanSpace ℝ ι} (hηs : ηs ∈ X)
    (hfv : lyapunovUpperBound Aε P ν ρ ε Mw ηs < 0)
    {η w : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hmem : η τ ∈ Metric.closedBall ηs (localStabilityRadius
      (radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs)
      (radiusQuadCoeff Aε P ρ Lν)
      (lyapunovUpperBound Aε P ν ρ ε Mw ηs)) ∩ X)
    (hη_ode : HasDerivAt η
      ((EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ (η τ).ofLp) - ν (η τ) + ε • w τ) τ)
    (hw : ‖w τ‖ ≤ Mw) :
    ∃ dV : ℝ, HasDerivAt (fun t ↦ quadLyapunov P (η t)) dV τ ∧
      dV ≤ -ρ * quadLyapunov P (η τ) :=
  lyapunov_deriv_le_neg_mul Aε hP ν ρ ε Mw hε hη_ode hw
    ((lyapunovUpperBound_nonpos_on_closedBall Aε hP ν hε hMw hLν hLip hηs hfv).2 (η τ) hmem)

/-- **Combined Theorem 1 + Lemma 1 (Finite-interval exponential decay inside the certified
neighborhood)**: whenever a trajectory `η` remains in `closedBall η_s r_s ∩ X` throughout a time
interval `[t₀, t₁]`, `V(η(t)) ≤ V(η(t₀)) exp(-ρ (t - t₀))` for all `t ∈ [t₀, t₁]`. -/
theorem quadLyapunov_exp_decay_Icc_on_closedBall (Aε : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {ρ ε Mw Lν : ℝ} (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hLν : 0 ≤ Lν)
    {X : Set (EuclideanSpace ℝ ι)}
    (hLip : ∀ η₁ ∈ X, ∀ η₂ ∈ X, ‖ν η₁ - ν η₂‖ ≤ Lν * ‖η₁ - η₂‖)
    {ηs : EuclideanSpace ℝ ι} (hηs : ηs ∈ X)
    (hfv : lyapunovUpperBound Aε P ν ρ ε Mw ηs < 0)
    {η w : ℝ → EuclideanSpace ℝ ι} {t₀ t₁ : ℝ}
    (hη_mem : ∀ τ ∈ Icc t₀ t₁, η τ ∈ Metric.closedBall ηs (localStabilityRadius
      (radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs)
      (radiusQuadCoeff Aε P ρ Lν)
      (lyapunovUpperBound Aε P ν ρ ε Mw ηs)) ∩ X)
    (hη_ode : ∀ τ ∈ Icc t₀ t₁, HasDerivAt η
      ((EuclideanSpace.equiv ι ℝ).symm (Aε *ᵥ (η τ).ofLp) - ν (η τ) + ε • w τ) τ)
    (hw : ∀ τ ∈ Icc t₀ t₁, ‖w τ‖ ≤ Mw)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    quadLyapunov P (η t) ≤ quadLyapunov P (η t₀) * Real.exp (-ρ * (t - t₀)) := by
  have hV_cont : ContinuousOn (fun s ↦ quadLyapunov P (η s)) (Icc t₀ t₁) := fun τ hτ ↦
    ((continuous_quadLyapunov P).continuousAt.comp (hη_ode τ hτ).continuousAt).continuousWithinAt
  have hV_deriv : ∀ τ ∈ Ico t₀ t₁, HasDerivWithinAt (fun s ↦ quadLyapunov P (η s))
      (errorLyapunovDeriv Aε P ν ε η w τ) (Ici τ) τ := fun τ hτ ↦
    ((hasFDerivAt_quadLyapunov hP (η τ)).comp_hasDerivAt τ
      (hη_ode τ (Ico_subset_Icc_self hτ))).hasDerivWithinAt
  have hcb := (lyapunovUpperBound_nonpos_on_closedBall Aε hP ν hε hMw hLν hLip hηs hfv).2
  have hV_le : ∀ τ ∈ Ico t₀ t₁,
      errorLyapunovDeriv Aε P ν ε η w τ ≤ -ρ * quadLyapunov P (η τ) := fun τ hτ ↦ by
    have hτ_cc := Ico_subset_Icc_self hτ
    linarith [errorLyapunovDeriv_le Aε hP ν ρ ε Mw hε η w τ (hw τ hτ_cc),
      hcb (η τ) (hη_mem τ hτ_cc)]
  simpa only [← neg_mul] using
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le ht

end LocalRadius

/-! ### 4. Uniform Positive Lower Bound on Local Radii (Corollary 1) -/

section UniformRadius

/-- Uniform lower bound `r_min` from Corollary 1:
- `(-C̄_1 + √(C̄_1^2 + 4 C_2 ξ)) / (2 C_2)` when `C_2 > 0`,
- `min 1 (ξ / C̄_1)` when `C_2 = 0` and `C̄_1 > 0`,
- `1` when `C_2 = 0` and `C̄_1 = 0`. -/
noncomputable def uniformStabilityRadius (C1_bar C2 ξ : ℝ) : ℝ :=
  if 0 < C2 then (-C1_bar + Real.sqrt (C1_bar ^ 2 + 4 * C2 * ξ)) / (2 * C2)
  else if 0 < C1_bar then min 1 (ξ / C1_bar)
  else 1

/-- Definitional equality for `uniformStabilityRadius`. -/
theorem uniformStabilityRadius_def (C1_bar C2 ξ : ℝ) :
    uniformStabilityRadius C1_bar C2 ξ =
      if 0 < C2 then (-C1_bar + Real.sqrt (C1_bar ^ 2 + 4 * C2 * ξ)) / (2 * C2)
      else if 0 < C1_bar then min 1 (ξ / C1_bar)
      else 1 := rfl

/-- Strict positivity `r_min > 0` of `uniformStabilityRadius` whenever `C̄_1 ≥ 0`, `C_2 ≥ 0`,
and `ξ > 0` (Corollary 1). -/
theorem uniformStabilityRadius_pos {C1_bar C2 ξ : ℝ}
    (hC1 : 0 ≤ C1_bar) (hC2 : 0 ≤ C2) (hξ : 0 < ξ) :
    0 < uniformStabilityRadius C1_bar C2 ξ := by
  rw [uniformStabilityRadius_def]
  by_cases hC2_pos : 0 < C2
  · simp only [hC2_pos, ↓reduceIte]
    have hlt : C1_bar ^ 2 < C1_bar ^ 2 + 4 * C2 * ξ := by nlinarith
    have hsqrt : C1_bar < Real.sqrt (C1_bar ^ 2 + 4 * C2 * ξ) := by
      calc C1_bar = Real.sqrt (C1_bar ^ 2) := (Real.sqrt_sq hC1).symm
        _ < Real.sqrt (C1_bar ^ 2 + 4 * C2 * ξ) := Real.sqrt_lt_sqrt (sq_nonneg C1_bar) hlt
    exact div_pos (by linarith) (by positivity)
  · have hC2_eq : C2 = 0 := le_antisymm (not_lt.mp hC2_pos) hC2
    simp only [hC2_eq, lt_self_iff_false, ↓reduceIte]
    split_ifs with hC1_pos
    · exact lt_min zero_lt_one (div_pos hξ hC1_pos)
    · exact zero_lt_one

/-- Monotonicity comparison `uniformStabilityRadius C̄_1 C_2 ξ ≤ localStabilityRadius C_1 C_2 F_V`
whenever `0 ≤ C_1 ≤ C̄_1`, `0 ≤ C_2`, `0 < ξ`, and `F_V ≤ -ξ` (Appendix C.3). -/
theorem uniformStabilityRadius_le_localStabilityRadius {C1 C1_bar C2 fv ξ : ℝ}
    (hC1 : 0 ≤ C1) (hC1_le : C1 ≤ C1_bar) (hC2 : 0 ≤ C2) (hξ : 0 < ξ) (hfv : fv ≤ -ξ) :
    uniformStabilityRadius C1_bar C2 ξ ≤ localStabilityRadius C1 C2 fv := by
  rw [uniformStabilityRadius_def, localStabilityRadius_def]
  by_cases hC2_pos : 0 < C2
  · simp only [hC2_pos, ↓reduceIte]
    set s₀ := Real.sqrt (C1 ^ 2 + 4 * C2 * ξ)
    set s₁ := Real.sqrt (C1 ^ 2 - 4 * C2 * fv)
    set s₂ := Real.sqrt (C1_bar ^ 2 + 4 * C2 * ξ)
    have hC1_bar : 0 ≤ C1_bar := hC1.trans hC1_le
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
    have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
    have hs₀_sq : s₀ ^ 2 = C1 ^ 2 + 4 * C2 * ξ := Real.sq_sqrt (by positivity)
    have hs₂_sq : s₂ ^ 2 = C1_bar ^ 2 + 4 * C2 * ξ := Real.sq_sqrt (by positivity)
    have hrat₀ : (-C1 + s₀) / (2 * C2) = (2 * ξ) / (C1 + s₀) := by
      have hden : C1 + s₀ ≠ 0 := by linarith
      field_simp [hC2_pos.ne', hden]
      nlinarith [hs₀_sq]
    have hrat₂ : (-C1_bar + s₂) / (2 * C2) = (2 * ξ) / (C1_bar + s₂) := by
      have hden : C1_bar + s₂ ≠ 0 := by linarith
      field_simp [hC2_pos.ne', hden]
      nlinarith [hs₂_sq]
    have hs₀_le_s₂ : s₀ ≤ s₂ := by
      refine Real.sqrt_le_sqrt ?_
      have hsq : C1 ^ 2 ≤ C1_bar ^ 2 := sq_le_sq' (by linarith) hC1_le
      linarith
    have hs₀_le_s₁ : s₀ ≤ s₁ := by
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    calc (-C1_bar + s₂) / (2 * C2) = (2 * ξ) / (C1_bar + s₂) := hrat₂
      _ ≤ (2 * ξ) / (C1 + s₀) := by gcongr
      _ = (-C1 + s₀) / (2 * C2) := hrat₀.symm
      _ ≤ (-C1 + s₁) / (2 * C2) := by gcongr
  · have hC2_eq : C2 = 0 := le_antisymm (not_lt.mp hC2_pos) hC2
    simp only [hC2_pos, ↓reduceIte]
    by_cases hC1_bar_pos : 0 < C1_bar
    · simp only [hC1_bar_pos, ↓reduceIte]
      by_cases hC1_pos : 0 < C1
      · simp only [hC1_pos, ↓reduceIte]
        exact (min_le_right 1 (ξ / C1_bar)).trans
          (div_le_div₀ (by linarith) (by linarith) hC1_pos hC1_le)
      · simp only [hC1_pos, ↓reduceIte, min_le_left]
    · have hC1_bar_eq : C1_bar = 0 := le_antisymm (not_lt.mp hC1_bar_pos) (hC1.trans hC1_le)
      have hC1_eq : C1 = 0 := le_antisymm (by linarith) hC1
      simp [hC1_bar_eq, hC1_eq]

/-- **Corollary 1 (Uniform positive lower bound on local stability radii)**: on a compact domain
`X` where `ν` is `L_ν`-Lipschitz, there exists a constant `r_min > 0` independent of `η_s` such
that every `η_s ∈ X` satisfying `F_V(η_s, θ) ≤ -ξ` admits a local stability radius `r_s ≥ r_min`
(and hence `F_V(η, θ) ≤ 0` on `closedBall η_s r_min ∩ X`). -/
theorem exists_uniform_localStabilityRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {ρ ε Mw Lν ξ : ℝ}
    (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hLν : 0 ≤ Lν) (hξ : 0 < ξ)
    {X : Set (EuclideanSpace ℝ ι)} (hX : IsCompact X)
    (hLip : ∀ η₁ ∈ X, ∀ η₂ ∈ X, ‖ν η₁ - ν η₂‖ ≤ Lν * ‖η₁ - η₂‖) :
    ∃ r_min > 0,
      (∀ ηs ∈ X, lyapunovUpperBound Aε P ν ρ ε Mw ηs ≤ -ξ →
        r_min ≤ localStabilityRadius
          (radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs)
          (radiusQuadCoeff Aε P ρ Lν)
          (lyapunovUpperBound Aε P ν ρ ε Mw ηs)) ∧
      (∀ ηs ∈ X, lyapunovUpperBound Aε P ν ρ ε Mw ηs ≤ -ξ →
        ∀ η ∈ Metric.closedBall ηs r_min ∩ X,
          lyapunovUpperBound Aε P ν ρ ε Mw η ≤ 0) := by
  obtain ⟨Rη0, hRη0⟩ := hX.isBounded.exists_norm_le
  set Rη := max Rη0 0
  have hRη_nonneg : 0 ≤ Rη := le_max_right Rη0 0
  have hRη_bd : ∀ η ∈ X, ‖η‖ ≤ Rη := fun η hη ↦ (hRη0 η hη).trans (le_max_left Rη0 0)
  have hν_cont : ContinuousOn ν X := by
    rw [Metric.continuousOn_iff]
    intro η hη δ hδ
    refine ⟨δ / (Lν + 1), div_pos hδ (by positivity), fun η' hη' hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖ν η' - ν η‖ ≤ Lν * ‖η' - η‖ := hLip η' hη' η hη
      _ ≤ (Lν + 1) * ‖η' - η‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Lν + 1) * (δ / (Lν + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = δ := by field_simp [show Lν + 1 ≠ 0 by positivity]
  obtain ⟨Rν0, hRν0⟩ := (hX.image_of_continuousOn hν_cont).isBounded.exists_norm_le
  set Rν := max Rν0 0
  have hRν_nonneg : 0 ≤ Rν := le_max_right Rν0 0
  have hRν_bd : ∀ η ∈ X, ‖ν η‖ ≤ Rν :=
    fun η hη ↦ (hRν0 (ν η) ⟨η, hη, rfl⟩).trans (le_max_left Rν0 0)
  set Q := Aεᵀ * P + P * Aε + ρ • P
  set C1_bar := 2 * ‖Q‖ * Rη + 2 * ‖P‖ * Lν * Rη + 2 * ‖P‖ * Rν + 2 * ε * Mw * ‖P‖
  set C2 := radiusQuadCoeff Aε P ρ Lν
  have hC1_bar_nonneg : 0 ≤ C1_bar := by positivity
  have hC2_nonneg : 0 ≤ C2 := radiusQuadCoeff_nonneg Aε P ρ hLν
  set r_min := uniformStabilityRadius C1_bar C2 ξ
  have hr_min_pos : 0 < r_min := uniformStabilityRadius_pos hC1_bar_nonneg hC2_nonneg hξ
  have hC1_le : ∀ ηs ∈ X, radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs ≤ C1_bar := fun ηs hηs ↦ by
    rw [radiusLinearCoeff_def]
    have h1 : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q) ηs‖ ≤ ‖Q‖ * Rη := by
      calc ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q) ηs‖
          ≤ ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q)‖ * ‖ηs‖ :=
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q).le_opNorm ηs
        _ = ‖Q‖ * ‖ηs‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ ‖Q‖ * Rη := mul_le_mul_of_nonneg_left (hRη_bd ηs hηs) (norm_nonneg Q)
    have h2 : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) ηs‖ ≤ ‖P‖ * Rη := by
      calc ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) ηs‖
          ≤ ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P)‖ * ‖ηs‖ :=
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).le_opNorm ηs
        _ = ‖P‖ * ‖ηs‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ ‖P‖ * Rη := mul_le_mul_of_nonneg_left (hRη_bd ηs hηs) (norm_nonneg P)
    have h3 : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) (ν ηs)‖ ≤ ‖P‖ * Rν := by
      calc ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) (ν ηs)‖
          ≤ ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P)‖ * ‖ν ηs‖ :=
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).le_opNorm (ν ηs)
        _ = ‖P‖ * ‖ν ηs‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ ‖P‖ * Rν := mul_le_mul_of_nonneg_left (hRν_bd ηs hηs) (norm_nonneg P)
    have h2Lν : 0 ≤ 2 * Lν := by positivity
    have hmul2 : 2 * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) ηs‖ * Lν ≤
        2 * ‖P‖ * Lν * Rη := by
      calc 2 * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) ηs‖ * Lν
          = (2 * Lν) * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) ηs‖ := by ring
        _ ≤ (2 * Lν) * (‖P‖ * Rη) := mul_le_mul_of_nonneg_left h2 h2Lν
        _ = 2 * ‖P‖ * Lν * Rη := by ring
    linarith
  have hr_le : ∀ ηs ∈ X, lyapunovUpperBound Aε P ν ρ ε Mw ηs ≤ -ξ →
      r_min ≤ localStabilityRadius
        (radiusLinearCoeff Aε P ν ρ ε Mw Lν ηs) C2
        (lyapunovUpperBound Aε P ν ρ ε Mw ηs) := fun ηs hηs hfv ↦
    uniformStabilityRadius_le_localStabilityRadius
      (radiusLinearCoeff_nonneg Aε P ν ρ hε hMw hLν ηs) (hC1_le ηs hηs) hC2_nonneg hξ hfv
  refine ⟨r_min, hr_min_pos, hr_le, fun ηs hηs hfv η hη ↦ ?_⟩
  have hfv_lt : lyapunovUpperBound Aε P ν ρ ε Mw ηs < 0 := lt_of_le_of_lt hfv (neg_lt_zero.mpr hξ)
  have hcb := (lyapunovUpperBound_nonpos_on_closedBall Aε hP ν hε hMw hLν hLip hηs hfv_lt).2
  exact hcb η ⟨Metric.closedBall_subset_closedBall (hr_le ηs hηs hfv) hη.1, hη.2⟩

/-- **Corollary 1 (Finite-sample minimum radius `r_min = min_{1 ≤ s ≤ N} r_s ≥ r̲ > 0`)**: for
any nonempty finite sample set `{η_s}_{s=1}^N ⊂ X` with `F_V(η_s, θ) ≤ -ξ`, the minimum local
stability radius is bounded below by the sample-independent constant `r̲ > 0`. -/
theorem min_localStabilityRadius_ge_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {ρ ε Mw Lν ξ : ℝ}
    (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hLν : 0 ≤ Lν) (hξ : 0 < ξ)
    {X : Set (EuclideanSpace ℝ ι)} (hX : IsCompact X)
    (hLip : ∀ η₁ ∈ X, ∀ η₂ ∈ X, ‖ν η₁ - ν η₂‖ ≤ Lν * ‖η₁ - η₂‖) :
    ∃ r_underline > 0, ∀ {N : ℕ} [NeZero N] (samples : Fin N → EuclideanSpace ℝ ι),
      (∀ s : Fin N, samples s ∈ X) →
      (∀ s : Fin N, lyapunovUpperBound Aε P ν ρ ε Mw (samples s) ≤ -ξ) →
      r_underline ≤ Finset.univ.inf' Finset.univ_nonempty (fun s : Fin N ↦
        localStabilityRadius
          (radiusLinearCoeff Aε P ν ρ ε Mw Lν (samples s))
          (radiusQuadCoeff Aε P ρ Lν)
          (lyapunovUpperBound Aε P ν ρ ε Mw (samples s))) := by
  obtain ⟨r_underline, hr_pos, hr_le, _⟩ :=
    exists_uniform_localStabilityRadius Aε hP ν hε hMw hLν hξ hX hLip
  refine ⟨r_underline, hr_pos, fun {N} _ samples hsX hsfv ↦ ?_⟩
  exact Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦
    hr_le (samples s) (hsX s) (hsfv s)

end UniformRadius

end Papers.arxiv_2609_30819
