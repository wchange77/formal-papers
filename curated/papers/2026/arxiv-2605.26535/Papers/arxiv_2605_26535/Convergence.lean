module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahe Huang, Sihan Xu, Sharvaree Vadgama,
   Rose Yu, "Recursive Flow Matching", arXiv:2605.26535 (v1), https://arxiv.org/abs/2605.26535.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import Papers.arxiv_2605_26535.TruncationError

import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Trajectory Convergence and Marginal Preservation (Proposition B.1 & Theorem B.2)

This module formalizes the probabilistic and measure-theoretic results of Recursive Flow Matching
from Appendix B (`appendix:proof`) of `arXiv:2605.26535v1`: trajectory convergence to the
conditional expectation (`prop:convergence`), primary marginal generation via the
continuity equation, and marginal preservation of the secondary trajectory (`thm:marginal`)
proved directly from `TauCeti.IsContinuityEquation` and uniqueness of Lipschitz flows
(`MeasureTheory.eq_map_flow_of_isContinuityEquation`).

## Main declarations

* `Papers.arxiv_2605_26535.condExp_l2_pythagorean`,
  `Papers.arxiv_2605_26535.condExp_l2_minimal`,
  `Papers.arxiv_2605_26535.condExp_l2_eq_min_iff_ae_eq`: $L^2$ Pythagorean decomposition and
  uniqueness of conditional expectation $\mu[f \mid m]$ as the global $L^2$ regression minimizer.
* `Papers.arxiv_2605_26535.trajectory_convergence_primary`,
  `Papers.arxiv_2605_26535.trajectory_convergence_secondary`,
  `Papers.arxiv_2605_26535.trajectory_convergence_consistency_zero`,
  `Papers.arxiv_2605_26535.trajectory_convergence_totalLoss`: formalization of Proposition B.1
  (`prop:convergence`, `eq:vfm`, `eq:vsec_opt`), establishing both forward
  and converse optimality of $\mathcal{L}_{\mathrm{pri}}$, $\mathcal{L}_{\mathrm{sec}}$, and
  $\mathcal{L}_{\mathrm{total}}$ together with automatic vanishing of $\mathcal{L}_{\mathrm{cons}}$.
* `Papers.arxiv_2605_26535.primary_isContinuityEquation`,
  `Papers.arxiv_2605_26535.primary_marginal_generation`,
  `Papers.arxiv_2605_26535.primary_marginal_generation_timeDependentFlow`: proof that the
  optimal primary conditional expectation velocity field solves `TauCeti.IsContinuityEquation` and
  generates the exact interpolant marginal path $p_t = \mathrm{Law}((1 - t) X_0 + t X_1)$ for all
  $t \in [0, 1]$ (`prop:convergence`).
* `Papers.arxiv_2605_26535.secondary_ode_rescaled_solution`,
  `Papers.arxiv_2605_26535.secondary_ode_unique_eq_rescaled_primary`,
  `Papers.arxiv_2605_26535.secondary_isContinuityEquation`,
  `Papers.arxiv_2605_26535.secondary_marginal_preservation`,
  `Papers.arxiv_2605_26535.secondary_marginal_endpoints`,
  `Papers.arxiv_2605_26535.secondary_marginal_preservation_timeDependentFlow`: formalization of
  Theorem B.2 (`thm:marginal`, `eq:secondary_ode`, `eq:marginal_form`),
  proving that the secondary trajectory ODE flow generates
  $q_\tau^{(\alpha)} = \mathrm{Law}((1 - \alpha \tau) X_0 + \alpha \tau X_1)$ for all
  $\tau \in [0, 1]$, with $q_0^{(\alpha)} = p_0$ and $q_1^{(\alpha)} = p_\alpha$.

## Source correspondence

* `appendix/02Additional_Proof.tex:4-29` (`prop:convergence`, `eq:vfm`,
  `eq:vsec_opt`): trajectory convergence of primary, secondary, consistency, and total
  objectives, and primary marginal path generation.
* `appendix/02Additional_Proof.tex:31-64` (`thm:marginal`, `eq:secondary_ode`,
  `eq:marginal_form`): continuity equation and marginal preservation of the secondary
  trajectory ODE.
-/

public section

namespace Papers.arxiv_2605_26535

open MeasureTheory Filter Function
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Appendix B: $L^2$ Conditional Regression Optimality and Proposition B.1 -/

section ConditionalExpectationL2

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

omit [CompleteSpace E] in
/-- Auxiliary lemma relating the squared $L^2(\mu)$ norm of an `Lp` element `G : Ω →₂[μ] E` to the
Bochner integral of the squared pointwise norm of any a.e.-equal representative `g : Ω → E`. -/
private lemma l2_norm_sq_eq_integral_norm_sq (G : Ω →₂[μ] E) {g : Ω → E}
    (hG : (G : Ω → E) =ᵐ[μ] g) :
    ‖G‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hG.mono fun ω hω ↦ ?_)
  dsimp only
  rw [hω, real_inner_self_eq_norm_sq]

/-- **$L^2$ Pythagorean Decomposition for Conditional Expectation**:
For any finite measure $\mu$, sub-$\sigma$-algebra $m \le m_0$, target random variable
$f \in L^2(\mu; E)$, and $m$-measurable predictor $w \in L^2(\mu; E)$,
$$\int_\Omega \|w(\omega) - f(\omega)\|^2 \, d\mu(\omega)
  = \int_\Omega \|w(\omega) - \mu[f \mid m](\omega)\|^2 \, d\mu(\omega)
    + \int_\Omega \|\mu[f \mid m](\omega) - f(\omega)\|^2 \, d\mu(\omega).$$ -/
theorem condExp_l2_pythagorean [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {f w : Ω → E} (hf : MemLp f 2 μ) (hw : MemLp w 2 μ)
    (hw_meas : AEStronglyMeasurable[m] w μ) :
    ∫ ω, ‖w ω - f ω‖ ^ 2 ∂μ =
      (∫ ω, ‖w ω - μ[f | m] ω‖ ^ 2 ∂μ) + ∫ ω, ‖μ[f | m] ω - f ω‖ ^ 2 ∂μ := by
  have : Fact (m ≤ m₀) := ⟨hm⟩
  set F : Ω →₂[μ] E := hf.toLp f
  set W : Ω →₂[μ] E := hw.toLp w
  set K : Submodule ℝ (Ω →₂[μ] E) := lpMeas E ℝ m 2 μ
  set P : Ω →₂[μ] E := K.starProjection F
  have hF_ae : (F : Ω → E) =ᵐ[μ] f := hf.coeFn_toLp
  have hW_ae : (W : Ω → E) =ᵐ[μ] w := hw.coeFn_toLp
  have hP_ae : (P : Ω → E) =ᵐ[μ] μ[f | m] := hf.condExpL2_ae_eq_condExp hm
  have hWF : ‖W - F‖ ^ 2 = ∫ ω, ‖w ω - f ω‖ ^ 2 ∂μ :=
    l2_norm_sq_eq_integral_norm_sq (W - F) ((Lp.coeFn_sub W F).trans (hW_ae.sub hF_ae))
  have hWP : ‖W - P‖ ^ 2 = ∫ ω, ‖w ω - μ[f | m] ω‖ ^ 2 ∂μ :=
    l2_norm_sq_eq_integral_norm_sq (W - P) ((Lp.coeFn_sub W P).trans (hW_ae.sub hP_ae))
  have hPF : ‖P - F‖ ^ 2 = ∫ ω, ‖μ[f | m] ω - f ω‖ ^ 2 ∂μ :=
    l2_norm_sq_eq_integral_norm_sq (P - F) ((Lp.coeFn_sub P F).trans (hP_ae.sub hF_ae))
  rw [← hWF, ← hWP, ← hPF]
  have hW_mem : W ∈ K := by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact hw_meas.congr hW_ae.symm
  have hP_mem : P ∈ K := K.starProjection_apply_mem F
  have hWP_mem : W - P ∈ K := K.sub_mem hW_mem hP_mem
  have horth : ⟪F - P, W - P⟫_ℝ = 0 := K.starProjection_inner_eq_zero F (W - P) hWP_mem
  have horth' : ⟪W - P, P - F⟫_ℝ = 0 := by
    rw [real_inner_comm, ← neg_sub F P, inner_neg_left, horth, neg_zero]
  have hsplit : W - F = (W - P) + (P - F) := by abel
  rw [hsplit, norm_add_sq_real, horth', mul_zero, add_zero]

/-- **Global $L^2$ Optimality of Conditional Expectation**:
The conditional expectation $\mu[f \mid m]$ minimizes the expected squared error
$\int_\Omega \|w(\omega) - f(\omega)\|^2 \, d\mu(\omega)$ over all $m$-measurable predictors
$w \in L^2(\mu; E)$. -/
theorem condExp_l2_minimal [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {f w : Ω → E} (hf : MemLp f 2 μ) (hw : MemLp w 2 μ)
    (hw_meas : AEStronglyMeasurable[m] w μ) :
    ∫ ω, ‖μ[f | m] ω - f ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖w ω - f ω‖ ^ 2 ∂μ := by
  rw [condExp_l2_pythagorean hm hf hw hw_meas]
  have hnonneg : 0 ≤ ∫ ω, ‖w ω - μ[f | m] ω‖ ^ 2 ∂μ :=
    integral_nonneg (fun _ ↦ sq_nonneg _)
  linarith

/-- **Uniqueness of the $L^2$ Conditional Regression Minimizer**:
An $m$-measurable predictor $w \in L^2(\mu; E)$ achieves the minimum expected squared error
$\int_\Omega \|\mu[f \mid m](\omega) - f(\omega)\|^2 \, d\mu(\omega)$ if and only if
$w =^{\mathrm{a.e.}}_{\mu} \mu[f \mid m]$. -/
theorem condExp_l2_eq_min_iff_ae_eq [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {f w : Ω → E} (hf : MemLp f 2 μ) (hw : MemLp w 2 μ)
    (hw_meas : AEStronglyMeasurable[m] w μ) :
    (∫ ω, ‖w ω - f ω‖ ^ 2 ∂μ = ∫ ω, ‖μ[f | m] ω - f ω‖ ^ 2 ∂μ) ↔
      w =ᵐ[μ] μ[f | m] := by
  have : Fact (m ≤ m₀) := ⟨hm⟩
  set F : Ω →₂[μ] E := hf.toLp f
  set W : Ω →₂[μ] E := hw.toLp w
  set P : Ω →₂[μ] E := (lpMeas E ℝ m 2 μ).starProjection F
  have hW_ae : (W : Ω → E) =ᵐ[μ] w := hw.coeFn_toLp
  have hP_ae : (P : Ω → E) =ᵐ[μ] μ[f | m] := hf.condExpL2_ae_eq_condExp hm
  have hWP : ‖W - P‖ ^ 2 = ∫ ω, ‖w ω - μ[f | m] ω‖ ^ 2 ∂μ :=
    l2_norm_sq_eq_integral_norm_sq (W - P) ((Lp.coeFn_sub W P).trans (hW_ae.sub hP_ae))
  rw [condExp_l2_pythagorean hm hf hw hw_meas, ← hWP]
  constructor
  · intro heq
    have hsq0 : ‖W - P‖ ^ 2 = 0 := by linarith
    have hWP_eq : W = P := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    exact hW_ae.symm.trans ((Lp.ext_iff.mp hWP_eq).trans hP_ae)
  · intro hae
    have hWP_eq : W = P := Lp.ext (hW_ae.trans (hae.trans hP_ae.symm))
    simp [hWP_eq]

/-- **Trajectory Convergence, Part (i): Primary Conditional Regression Optimality**
(`\label{prop:convergence}`, `\label{eq:vfm}`, `appendix/02Additional_Proof.tex:4-11`):
For random variables $X_0, X_1 : \Omega \to E$ on a finite measure space $(\Omega, m_0, \mu)$ and
any sub-$\sigma$-algebra $m \le m_0$ (in particular $m = \sigma(X_t)$), the conditional expectation
$\mu[X_1 - X_0 \mid m]$ is the unique (up to $\mu$-a.e. equality) global minimizer of the primary
Flow Matching regression objective
$\mathcal{L}_{\mathrm{pri}}(W) = \int_\Omega \|W(\omega) - (X_1(\omega) - X_0(\omega))\|^2 \,
d\mu(\omega)$ over $m$-measurable $L^2$ velocity predictors $W$. -/
theorem trajectory_convergence_primary [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X₀ X₁ W : Ω → E} (hX₀ : MemLp X₀ 2 μ) (hX₁ : MemLp X₁ 2 μ)
    (hW : MemLp W 2 μ) (hW_meas : AEStronglyMeasurable[m] W μ) :
    let VStar := fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)
    (∫ ω, ‖μ[VStar | m] ω - VStar ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖W ω - VStar ω‖ ^ 2 ∂μ) ∧
      ((∫ ω, ‖W ω - VStar ω‖ ^ 2 ∂μ = ∫ ω, ‖μ[VStar | m] ω - VStar ω‖ ^ 2 ∂μ) ↔
        W =ᵐ[μ] μ[VStar | m]) := by
  have hV_eq : (fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)) = X₁ - X₀ := by
    ext ω; exact targetVelocity_def (X₀ ω) (X₁ ω)
  have hV : MemLp (fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)) 2 μ := hV_eq ▸ (hX₁.sub hX₀)
  exact ⟨condExp_l2_minimal hm hV hW hW_meas, condExp_l2_eq_min_iff_ae_eq hm hV hW hW_meas⟩

/-- **Trajectory Convergence, Part (ii): Secondary Conditional Regression Scaling**
(`\label{prop:convergence}`, `\label{eq:vsec_opt}`, `appendix/02Additional_Proof.tex:12-16`):
For any scale $\alpha \in \mathbb{R}$, the unique $L^2$ global minimizer of the secondary loss
$\mathcal{L}_{\mathrm{sec}}(W_{\mathrm{sec}}, \alpha) = \int_\Omega \|W_{\mathrm{sec}}(\omega)
- \alpha (X_1(\omega) - X_0(\omega))\|^2 \, d\mu(\omega)$ over $m$-measurable $L^2$ predictors
$W_{\mathrm{sec}}$ satisfies
$$\mu[\alpha (X_1 - X_0) \mid m] =^{\mathrm{a.e.}}_{\mu} \alpha \, \mu[X_1 - X_0 \mid m].$$ -/
theorem trajectory_convergence_secondary [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X₀ X₁ Wsec : Ω → E} (hX₀ : MemLp X₀ 2 μ) (hX₁ : MemLp X₁ 2 μ)
    (hWsec : MemLp Wsec 2 μ) (hWsec_meas : AEStronglyMeasurable[m] Wsec μ) (α : ℝ) :
    let VStar := fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)
    (∫ ω, ‖μ[α • VStar | m] ω - α • VStar ω‖ ^ 2 ∂μ ≤
      ∫ ω, ‖Wsec ω - α • VStar ω‖ ^ 2 ∂μ) ∧
      (μ[α • VStar | m] =ᵐ[μ] α • μ[VStar | m]) ∧
      ((∫ ω, ‖Wsec ω - α • VStar ω‖ ^ 2 ∂μ =
          ∫ ω, ‖μ[α • VStar | m] ω - α • VStar ω‖ ^ 2 ∂μ) ↔
        Wsec =ᵐ[μ] α • μ[VStar | m]) := by
  intro VStar
  have hV_eq : VStar = X₁ - X₀ := by
    ext ω; exact targetVelocity_def (X₀ ω) (X₁ ω)
  have hV : MemLp VStar 2 μ := hV_eq ▸ (hX₁.sub hX₀)
  have hαV : MemLp (α • VStar) 2 μ := hV.const_smul α
  have hsmul : μ[α • VStar | m] =ᵐ[μ] α • μ[VStar | m] := condExp_smul α VStar m
  refine ⟨condExp_l2_minimal hm hαV hWsec hWsec_meas, hsmul, ?_⟩
  have hiff := condExp_l2_eq_min_iff_ae_eq hm hαV hWsec hWsec_meas
  dsimp only [Pi.smul_apply] at hiff
  rw [hiff]
  exact ⟨fun h ↦ h.trans hsmul, fun h ↦ h.trans hsmul.symm⟩

/-- **Trajectory Convergence, Part (iii): Automatic Vanishing of Consistency Loss and Per-Scale
Trajectory Optimality** (`\label{prop:convergence}`, `appendix/02Additional_Proof.tex:12-16,23-28`):
If a velocity network $v_{\theta^*}$ achieves the conditional expectation optimum across recursive
scales $i \in \{1, \dots, D\}$, then every cross-scale consistency loss
$\mathcal{L}_{\mathrm{cons}}^{(i)}$ vanishes $\mu$-a.e., and $v_{\theta^*}$ globally minimizes the
expected trajectory supervision loss at every scale. -/
theorem trajectory_convergence_consistency_zero [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X₀ X₁ : Ω → E} (hX₀ : MemLp X₀ 2 μ) (hX₁ : MemLp X₁ 2 μ)
    (vOpt v : VelocityField E) (t α : ℝ) (D : ℕ)
    (hvOpt : ∀ i ∈ Finset.Icc 1 D,
      (fun ω ↦ predictedVelocity vOpt (X₀ ω) (X₁ ω) t α i) =ᵐ[μ]
        fun ω ↦ recursiveScale α i • μ[fun ω' ↦ targetVelocity (X₀ ω') (X₁ ω') | m] ω)
    (hv_Lp : ∀ i ∈ Finset.Icc 1 D,
      MemLp (fun ω ↦ predictedVelocity v (X₀ ω) (X₁ ω) t α i) 2 μ)
    (hv_meas : ∀ i ∈ Finset.Icc 1 D,
      AEStronglyMeasurable[m] (fun ω ↦ predictedVelocity v (X₀ ω) (X₁ ω) t α i) μ) :
      (∀ i ∈ Finset.Icc 2 D,
        (fun ω ↦ consLoss vOpt (X₀ ω) (X₁ ω) t α i) =ᵐ[μ] 0) ∧
      (∀ i ∈ Finset.Icc 1 D,
        ∫ ω, trajLoss vOpt (X₀ ω) (X₁ ω) t α i ∂μ ≤
          ∫ ω, trajLoss v (X₀ ω) (X₁ ω) t α i ∂μ) := by
  set VStar : Ω → E := fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)
  have hV_eq : VStar = X₁ - X₀ := by
    ext ω; exact targetVelocity_def (X₀ ω) (X₁ ω)
  have hV : MemLp VStar 2 μ := hV_eq ▸ (hX₁.sub hX₀)
  constructor
  · intro i hi
    have hi1 : i ∈ Finset.Icc 1 D :=
      Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hi).1], (Finset.mem_Icc.mp hi).2⟩
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 D :=
      Finset.mem_Icc.mpr
        ⟨le_rfl, by linarith [(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2]⟩
    filter_upwards [hvOpt i hi1, hvOpt 1 h1_mem] with ω hωi hω1
    rw [consLoss_def, hωi, hω1, recursiveScale_one, one_smul, sub_self, norm_zero, sq, zero_mul]
    rfl
  · intro i hi
    set scale_i := recursiveScale α i
    have hscaleV : MemLp (scale_i • VStar) 2 μ := hV.const_smul scale_i
    have hsmul : μ[scale_i • VStar | m] =ᵐ[μ] scale_i • μ[VStar | m] :=
      condExp_smul scale_i VStar m
    have hmin := condExp_l2_minimal hm hscaleV (hv_Lp i hi) (hv_meas i hi)
    have hcongr1 :
        (∫ ω, trajLoss vOpt (X₀ ω) (X₁ ω) t α i ∂μ) =
          ∫ ω, ‖μ[scale_i • VStar | m] ω - (scale_i • VStar) ω‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hvOpt i hi, hsmul] with ω hω1 hω2
      rw [trajLoss_def, hω1, hω2]
      rfl
    have hcongr2 :
        (∫ ω, trajLoss v (X₀ ω) (X₁ ω) t α i ∂μ) =
          ∫ ω, ‖predictedVelocity v (X₀ ω) (X₁ ω) t α i - (scale_i • VStar) ω‖ ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [trajLoss_def]
      rfl
    rw [hcongr1, hcongr2]
    exact hmin

/-- **Global Optimality and Uniqueness of the Total RecFM Objective**
(`\label{prop:convergence}`, `\label{eq:training_objective}`,
`appendix/02Additional_Proof.tex:4-29`):
For any non-negative consistency weight $\lambda \ge 0$ and recursion depth $D \ge 1$, the
conditional-expectation optimum $v_{\theta^*}$ globally minimizes the expected total objective
$\mathbb{E}[\mathcal{L}_{\mathrm{total}}]$ over all $m$-measurable $L^2$ velocity networks $v$;
conversely, any $m$-measurable $L^2$ global minimizer $v$ of
$\mathbb{E}[\mathcal{L}_{\mathrm{total}}]$ necessarily recovers
$\hat{v}^{(1)} =^{\mathrm{a.e.}} \mu[X_1 - X_0 \mid m]$ (`\label{eq:vfm}`),
$\hat{v}^{(i)} =^{\mathrm{a.e.}} \alpha^{(i)} \hat{v}^{(1)}$ (`\label{eq:vsec_opt}`), and
$\mathcal{L}_{\mathrm{cons}}^{(i)} =^{\mathrm{a.e.}} 0$. -/
theorem trajectory_convergence_totalLoss [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X₀ X₁ : Ω → E} (hX₀ : MemLp X₀ 2 μ) (hX₁ : MemLp X₁ 2 μ)
    (vOpt v : VelocityField E) (t α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {D : ℕ} (hD : 1 ≤ D)
    (hvOpt : ∀ i ∈ Finset.Icc 1 D,
      (fun ω ↦ predictedVelocity vOpt (X₀ ω) (X₁ ω) t α i) =ᵐ[μ]
        fun ω ↦ recursiveScale α i • μ[fun ω' ↦ targetVelocity (X₀ ω') (X₁ ω') | m] ω)
    (hv_Lp : ∀ i ∈ Finset.Icc 1 D,
      MemLp (fun ω ↦ predictedVelocity v (X₀ ω) (X₁ ω) t α i) 2 μ)
    (hv_meas : ∀ i ∈ Finset.Icc 1 D,
      AEStronglyMeasurable[m] (fun ω ↦ predictedVelocity v (X₀ ω) (X₁ ω) t α i) μ) :
    let VStar := fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)
    (∫ ω, totalLoss vOpt (X₀ ω) (X₁ ω) t α lam D ∂μ ≤
      ∫ ω, totalLoss v (X₀ ω) (X₁ ω) t α lam D ∂μ) ∧
      ((∫ ω, totalLoss v (X₀ ω) (X₁ ω) t α lam D ∂μ =
          ∫ ω, totalLoss vOpt (X₀ ω) (X₁ ω) t α lam D ∂μ) →
        ((fun ω ↦ predictedVelocity v (X₀ ω) (X₁ ω) t α 1) =ᵐ[μ] μ[VStar | m]) ∧
        (∀ i ∈ Finset.Icc 1 D,
          (fun ω ↦ predictedVelocity v (X₀ ω) (X₁ ω) t α i) =ᵐ[μ]
            fun ω ↦ recursiveScale α i • predictedVelocity v (X₀ ω) (X₁ ω) t α 1) ∧
        (∀ i ∈ Finset.Icc 2 D,
          (fun ω ↦ consLoss v (X₀ ω) (X₁ ω) t α i) =ᵐ[μ] 0)) := by
  intro VStar
  have hV_eq : VStar = X₁ - X₀ := by ext ω; exact targetVelocity_def (X₀ ω) (X₁ ω)
  have hV : MemLp VStar 2 μ := hV_eq ▸ (hX₁.sub hX₀)
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, hD⟩
  have hcond_Lp : MemLp (μ[VStar | m]) 2 μ := by
    have : Fact (m ≤ m₀) := ⟨hm⟩
    exact ((lpMeas E ℝ m 2 μ).starProjection (hV.toLp VStar) |> Lp.memLp).ae_eq
      (hV.condExpL2_ae_eq_condExp hm)
  have htrajOpt_int : ∀ i ∈ Finset.Icc 1 D,
      Integrable (fun ω ↦ trajLoss vOpt (X₀ ω) (X₁ ω) t α i) μ := by
    intro i hi
    have hmem : MemLp (fun ω ↦ predictedVelocity vOpt (X₀ ω) (X₁ ω) t α i -
        recursiveScale α i • VStar ω) 2 μ :=
      ((hcond_Lp.const_smul (recursiveScale α i)).ae_eq (hvOpt i hi).symm).sub
        (hV.const_smul (recursiveScale α i))
    simpa only [trajLoss_def, Pi.sub_apply, Pi.smul_apply] using hmem.norm.integrable_sq
  have htrajV_int : ∀ i ∈ Finset.Icc 1 D,
      Integrable (fun ω ↦ trajLoss v (X₀ ω) (X₁ ω) t α i) μ := by
    intro i hi
    simpa only [trajLoss_def, Pi.sub_apply, Pi.smul_apply] using
      ((hv_Lp i hi).sub (hV.const_smul (recursiveScale α i))).norm.integrable_sq
  have hconsV_int : ∀ i ∈ Finset.Icc 2 D,
      Integrable (fun ω ↦ consLoss v (X₀ ω) (X₁ ω) t α i) μ := by
    intro i hi
    have hi1 : i ∈ Finset.Icc 1 D :=
      Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hi).1], (Finset.mem_Icc.mp hi).2⟩
    simpa only [consLoss_def, Pi.sub_apply, Pi.smul_apply] using
      ((hv_Lp i hi1).sub ((hv_Lp 1 h1_mem).const_smul (recursiveScale α i))).norm.integrable_sq
  obtain ⟨hcons0, htraj_le⟩ :=
    trajectory_convergence_consistency_zero hm hX₀ hX₁ vOpt v t α D hvOpt hv_Lp hv_meas
  have hconsOpt_int : ∀ i ∈ Finset.Icc 2 D,
      Integrable (fun ω ↦ consLoss vOpt (X₀ ω) (X₁ ω) t α i) μ := by
    intro i hi
    exact (integrable_zero Ω ℝ μ).congr (hcons0 i hi).symm
  have hfin_int : ∀ (s : Finset ℕ) (F : ℕ → Ω → ℝ),
      (∀ i ∈ s, Integrable (F i) μ) → Integrable (fun ω ↦ ∑ i ∈ s, F i ω) μ := by
    intro s F hF
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hfin_sum : ∀ (s : Finset ℕ) (F : ℕ → Ω → ℝ),
      (∀ i ∈ s, Integrable (F i) μ) →
        (∫ ω, ∑ i ∈ s, F i ω ∂μ) = ∑ i ∈ s, ∫ ω, F i ω ∂μ := by
    intro s F hF
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hF a (Finset.mem_insert_self a s))
        (hfin_int s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
  have htotOpt : ∫ ω, totalLoss vOpt (X₀ ω) (X₁ ω) t α lam D ∂μ =
      ∑ i ∈ Finset.Icc 1 D, ∫ ω, trajLoss vOpt (X₀ ω) (X₁ ω) t α i ∂μ := by
    simp_rw [totalLoss_def]
    rw [integral_add (hfin_int _ _ htrajOpt_int)
        ((hfin_int _ _ hconsOpt_int).const_mul lam),
      hfin_sum _ _ htrajOpt_int, integral_const_mul,
      hfin_sum _ _ hconsOpt_int]
    have hsum0 : (∑ i ∈ Finset.Icc 2 D, ∫ ω, consLoss vOpt (X₀ ω) (X₁ ω) t α i ∂μ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [integral_congr_ae (hcons0 i hi), Pi.zero_def, integral_zero]
    rw [hsum0, mul_zero, add_zero]
  have htotV : ∫ ω, totalLoss v (X₀ ω) (X₁ ω) t α lam D ∂μ =
      (∑ i ∈ Finset.Icc 1 D, ∫ ω, trajLoss v (X₀ ω) (X₁ ω) t α i ∂μ) +
        lam * ∑ i ∈ Finset.Icc 2 D, ∫ ω, consLoss v (X₀ ω) (X₁ ω) t α i ∂μ := by
    simp_rw [totalLoss_def]
    rw [integral_add (hfin_int _ _ htrajV_int)
        ((hfin_int _ _ hconsV_int).const_mul lam),
      hfin_sum _ _ htrajV_int, integral_const_mul,
      hfin_sum _ _ hconsV_int]
  have hconsV_nonneg : 0 ≤ lam * ∑ i ∈ Finset.Icc 2 D, ∫ ω, consLoss v (X₀ ω) (X₁ ω) t α i ∂μ :=
    mul_nonneg hlam
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ consLoss_nonneg _ _ _ _ _ _)
  have hsum_le : (∑ i ∈ Finset.Icc 1 D, ∫ ω, trajLoss vOpt (X₀ ω) (X₁ ω) t α i ∂μ) ≤
      ∑ i ∈ Finset.Icc 1 D, ∫ ω, trajLoss v (X₀ ω) (X₁ ω) t α i ∂μ :=
    Finset.sum_le_sum htraj_le
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hsum_eq : (∑ i ∈ Finset.Icc 1 D, ∫ ω, trajLoss vOpt (X₀ ω) (X₁ ω) t α i ∂μ) =
      ∑ i ∈ Finset.Icc 1 D, ∫ ω, trajLoss v (X₀ ω) (X₁ ω) t α i ∂μ := by
    linarith
  have hterm_eq : ∀ i ∈ Finset.Icc 1 D,
      ∫ ω, trajLoss v (X₀ ω) (X₁ ω) t α i ∂μ = ∫ ω, trajLoss vOpt (X₀ ω) (X₁ ω) t α i ∂μ := by
    have h := (Finset.sum_eq_sum_iff_of_le htraj_le).mp hsum_eq
    exact fun i hi ↦ (h i hi).symm
  have hv_ae : ∀ i ∈ Finset.Icc 1 D,
      (fun ω ↦ predictedVelocity v (X₀ ω) (X₁ ω) t α i) =ᵐ[μ]
        fun ω ↦ recursiveScale α i • μ[VStar | m] ω := by
    intro i hi
    set scale_i := recursiveScale α i
    have hscaleV : MemLp (scale_i • VStar) 2 μ := hV.const_smul scale_i
    have hsmul : μ[scale_i • VStar | m] =ᵐ[μ] scale_i • μ[VStar | m] :=
      condExp_smul scale_i VStar m
    have hcongrOpt : ∫ ω, trajLoss vOpt (X₀ ω) (X₁ ω) t α i ∂μ =
        ∫ ω, ‖μ[scale_i • VStar | m] ω - (scale_i • VStar) ω‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hvOpt i hi, hsmul] with ω hω1 hω2
      rw [trajLoss_def, hω1, hω2]; rfl
    have hcongrV : ∫ ω, trajLoss v (X₀ ω) (X₁ ω) t α i ∂μ =
        ∫ ω, ‖predictedVelocity v (X₀ ω) (X₁ ω) t α i - (scale_i • VStar) ω‖ ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [trajLoss_def]; rfl
    have hmin_eq : ∫ ω, ‖predictedVelocity v (X₀ ω) (X₁ ω) t α i - (scale_i • VStar) ω‖ ^ 2 ∂μ =
        ∫ ω, ‖μ[scale_i • VStar | m] ω - (scale_i • VStar) ω‖ ^ 2 ∂μ := by
      rw [← hcongrV, ← hcongrOpt, hterm_eq i hi]
    exact ((condExp_l2_eq_min_iff_ae_eq hm hscaleV (hv_Lp i hi) (hv_meas i hi)).mp hmin_eq).trans
      hsmul
  have hv1 : (fun ω ↦ predictedVelocity v (X₀ ω) (X₁ ω) t α 1) =ᵐ[μ] μ[VStar | m] := by
    filter_upwards [hv_ae 1 h1_mem] with ω hω
    simpa [recursiveScale_one] using hω
  refine ⟨hv1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · filter_upwards [hv_ae i hi, hv1] with ω hωi hω1
    rw [hωi, hω1]
  · have hi1 : i ∈ Finset.Icc 1 D :=
      Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hi).1], (Finset.mem_Icc.mp hi).2⟩
    filter_upwards [hv_ae i hi1, hv1] with ω hωi hω1
    rw [consLoss_def, hωi, hω1, sub_self, norm_zero, sq, zero_mul]
    rfl

end ConditionalExpectationL2

/-! ### Appendix B: Secondary Interpolant, Trajectory Rescaling, and Continuity Equation -/

section SecondaryInterpolantAndODE

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The candidate secondary interpolant random variable
$\tilde{X}_\tau^{(\alpha)}(\omega) = (1 - \alpha \tau) X_0(\omega) + \alpha \tau X_1(\omega)$
(`appendix/02Additional_Proof.tex:52`). -/
def secondaryInterpolantRV (X₀ X₁ : Ω → E) (α τ : ℝ) (ω : Ω) : E :=
  linearInterpolant (X₀ ω) (X₁ ω) (α * τ)

theorem secondaryInterpolantRV_def (X₀ X₁ : Ω → E) (α τ : ℝ) (ω : Ω) :
    secondaryInterpolantRV X₀ X₁ α τ ω = linearInterpolant (X₀ ω) (X₁ ω) (α * τ) := by
  rfl

@[simp]
theorem secondaryInterpolantRV_zero (X₀ X₁ : Ω → E) (α : ℝ) :
    secondaryInterpolantRV X₀ X₁ α 0 = X₀ := by
  ext ω
  simp [secondaryInterpolantRV]

@[simp]
theorem secondaryInterpolantRV_one (X₀ X₁ : Ω → E) (α : ℝ) :
    secondaryInterpolantRV X₀ X₁ α 1 = fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) α := by
  ext ω
  simp [secondaryInterpolantRV]

/-- The time derivative with respect to $\tau$ of the candidate secondary interpolant path
$\tau \mapsto \tilde{X}_\tau^{(\alpha)}(\omega)$ is $\alpha (X_1(\omega) - X_0(\omega))$
(`appendix/02Additional_Proof.tex:53`). -/
theorem hasDerivAt_secondaryInterpolantRV (X₀ X₁ : Ω → E) (α τ : ℝ) (ω : Ω) :
    HasDerivAt (fun s ↦ secondaryInterpolantRV X₀ X₁ α s ω)
      (α • targetVelocity (X₀ ω) (X₁ ω)) τ :=
  hasDerivAt_secondaryInterpolant (X₀ ω) (X₁ ω) α τ

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- The interpolant marginal probability distribution
$p_t = \mathrm{Law}((1 - t) X_0 + t X_1) = \mu \circ X_t^{-1}$ on $E$ at time fraction
$t \in \mathbb{R}$. -/
noncomputable def interpolantMarginal [MeasurableSpace E] (X₀ X₁ : Ω → E) (μ : Measure Ω)
    (t : ℝ) : Measure E :=
  Measure.map (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) μ

theorem interpolantMarginal_def [MeasurableSpace E] (X₀ X₁ : Ω → E) (μ : Measure Ω) (t : ℝ) :
    interpolantMarginal X₀ X₁ μ t =
      Measure.map (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) μ := by
  rfl

@[simp]
theorem interpolantMarginal_zero [MeasurableSpace E] (X₀ X₁ : Ω → E) (μ : Measure Ω) :
    interpolantMarginal X₀ X₁ μ 0 = Measure.map X₀ μ := by
  simp [interpolantMarginal]

/-- **Time-Rescaled Primary Trajectory Solves the Secondary ODE** (`\label{eq:secondary_ode}`,
`appendix/02Additional_Proof.tex:33-38,58-61`):
If $v_{\theta^*}$ satisfies `IsCrossScaleConsistent` and $\psi : \mathbb{R} \to E$ solves the
primary trajectory ODE $\dot{\psi}(t) = v_{\theta^*}(\psi(t), t, 1)$ on $[0, \alpha]$
($\alpha \in (0, 1]$), then the time-rescaled trajectory $\tau \mapsto \psi(\alpha \tau)$ solves
the secondary trajectory ODE $\frac{dx}{d\tau} = v_{\theta^*}(x(\tau), \tau, \alpha)$ on $[0, 1]$
with initial value $\psi(0)$. -/
theorem secondary_ode_rescaled_solution {vOpt : VelocityField E}
    (hv_cons : IsCrossScaleConsistent vOpt) {ψ : ℝ → E} {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) α, HasDerivAt ψ (vOpt (ψ t) t 1) t) :
    (ψ (α * 0) = ψ 0) ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ ψ (α * s)) (vOpt (ψ (α * τ)) τ α) τ := by
  refine ⟨by simp, fun τ hτ ↦ ?_⟩
  have hατ_mem : α * τ ∈ Set.Icc (0 : ℝ) α :=
    ⟨mul_nonneg hα.1.le hτ.1, mul_le_of_le_one_right hα.1.le hτ.2⟩
  have h1 : HasDerivAt ψ (vOpt (ψ (α * τ)) (α * τ) 1) (α * τ) := hψ (α * τ) hατ_mem
  have h2 : HasDerivAt (fun s : ℝ ↦ α * s) α τ := by
    simpa using (hasDerivAt_id τ).const_mul α
  have hcomp : HasDerivAt (fun s ↦ ψ (α * s)) (α • vOpt (ψ (α * τ)) (α * τ) 1) τ :=
    h1.scomp τ h2
  have hcons := (isCrossScaleConsistent_iff vOpt).mp hv_cons
  have hscale := hcons (ψ (α * τ)) α hα (α * τ) hατ_mem
  rw [mul_div_cancel_left₀ τ hα.1.ne'] at hscale
  rwa [← hscale] at hcomp

/-- **Uniqueness of the Secondary Trajectory ODE under Uniform Lipschitz Continuity**
(`\label{thm:marginal}`, `\label{eq:secondary_ode}`, `appendix/02Additional_Proof.tex:33-38,62`):
If $v_{\theta^*}(\cdot, t, \alpha)$ is uniformly $K$-Lipschitz in $x$ and satisfies
`IsCrossScaleConsistent`, then for any $\alpha \in (0, 1]$, any solution $x : \mathbb{R} \to E$ of
the secondary trajectory ODE $\frac{dx}{d\tau} = v_{\theta^*}(x(\tau), \tau, \alpha)$ on $[0, 1]$
with $x(0) = \psi(0)$ coincides on $[0, 1]$ with the time-rescaled primary trajectory
$\tau \mapsto \psi(\alpha \tau)$. -/
theorem secondary_ode_unique_eq_rescaled_primary {vOpt : VelocityField E}
    (hv_cons : IsCrossScaleConsistent vOpt) {K : ℝ≥0}
    (hLip : ∀ τ α : ℝ, LipschitzWith K (fun x : E ↦ vOpt x τ α))
    {ψ x : ℝ → E} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) α, HasDerivAt ψ (vOpt (ψ t) t 1) t)
    (hx : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt x (vOpt (x τ) τ α) τ)
    (hinit : x 0 = ψ 0) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, x τ = ψ (α * τ) := by
  obtain ⟨h0, hψ_sec⟩ := secondary_ode_rescaled_solution hv_cons hα hψ
  have hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1) :=
    fun τ hτ ↦ (hx τ hτ).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn (fun s ↦ ψ (α * s)) (Set.Icc (0 : ℝ) 1) :=
    fun τ hτ ↦ (hψ_sec τ hτ).continuousAt.continuousWithinAt
  have hx_right : ∀ τ ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt x (vOpt (x τ) τ α) (Set.Ici τ) τ :=
    fun τ hτ ↦ (hx τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt
  have hψ_right : ∀ τ ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ ψ (α * s)) (vOpt (ψ (α * τ)) τ α) (Set.Ici τ) τ :=
    fun τ hτ ↦ (hψ_sec τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt
  have hdist0 : dist (x 0) (ψ (α * 0)) ≤ (0 : ℝ) := by
    rw [h0, hinit, dist_self]
  have hgron := dist_le_of_trajectories_ODE (v := fun τ y ↦ vOpt y τ α)
    (fun τ ↦ hLip τ α) hx_cont hx_right hψ_cont hψ_right hdist0
  intro τ hτ
  have hle := hgron τ hτ
  rw [zero_mul] at hle
  exact dist_le_zero.mp hle

end SecondaryInterpolantAndODE

/-! ### Continuity Equation and Marginal Preservation (Proposition B.1 & Theorem B.2) -/

section MarginalGenerationAndPreservation

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Slicewise Conditional Expectation Solves the Continuity Equation**:
Given a jointly measurable family of absolutely continuous curves $\gamma(\omega, t)$ with
velocities $V(\omega, t)$ of finite expected length on $(a, b)$, any jointly measurable velocity
field $u(t, x)$ that coincides $\mu$-a.e. with the slicewise conditional expectation
$\mu[V(\cdot, t) \mid \sigma(\gamma(\cdot, t))]$ for almost every $t \in (a, b)$ solves
`TauCeti.IsContinuityEquation (fun t ↦ μ.map (γ · t)) u a b`. -/
private lemma isContinuityEquation_of_ae_condExp [IsFiniteMeasure μ] {a b : ℝ}
    {γ V : Ω → ℝ → E} {u : ℝ → E → E}
    (hγ : Measurable (uncurry γ)) (hV : Measurable (uncurry V)) (hu : Measurable (uncurry u))
    (hac : ∀ᵐ ω ∂μ, AbsolutelyContinuousOnInterval (γ ω) a b)
    (hderiv : ∀ᵐ ω ∂μ, ∀ᵐ t, t ∈ Set.Ioo a b → HasDerivAt (γ ω) (V ω t) t)
    (hint : ∫⁻ ω, (∫⁻ t in Set.Ioo a b, ‖V ω t‖ₑ) ∂μ < ∞)
    (hcond : ∀ᵐ t ∂volume.restrict (Set.Ioo a b),
      (fun ω ↦ u t (γ ω t)) =ᵐ[μ]
        μ[fun ω ↦ V ω t | MeasurableSpace.comap (fun ω ↦ γ ω t) inferInstance]) :
    TauCeti.IsContinuityEquation (fun t ↦ μ.map (γ · t)) u a b := by
  obtain ⟨w, hw_ce, hw_eq, _⟩ :=
    TauCeti.exists_isContinuityEquation_map μ hγ hV hac hderiv hint
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  set ν := (volume.restrict (Set.Ioo a b)).prod μ with hν
  set G : ℝ × Ω → ℝ × E := fun q ↦ (q.1, γ q.2 q.1)
  have hG : Measurable G := measurable_fst.prodMk (hγ.comp measurable_swap)
  have hγt : ∀ t : ℝ, Measurable (γ · t) := fun t ↦ hγ.comp measurable_prodMk_right
  set W : ℝ × Ω → E := fun q ↦ V q.2 q.1
  have hW : Measurable W := hV.comp measurable_swap
  have hWint : Integrable W ν := by
    refine ⟨hW.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hν, lintegral_prod _ hW.eNorm.aemeasurable,
      lintegral_lintegral_swap (f := fun t ω ↦ ‖V ω t‖ₑ) hW.eNorm.aemeasurable]
    exact hint
  set U : ℝ × Ω → E := fun q ↦ u q.1 (γ q.2 q.1)
  have hU_meas : Measurable U := hu.comp hG
  have hU_sm : StronglyMeasurable[MeasurableSpace.comap G inferInstance] U :=
    hu.stronglyMeasurable.comp_measurable (comap_measurable G)
  have hUint : Integrable U ν := by
    refine ⟨hU_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hν, lintegral_prod _ hU_meas.eNorm.aemeasurable]
    have hslice : ∀ᵐ t ∂volume.restrict (Set.Ioo a b),
        ∫⁻ ω, ‖u t (γ ω t)‖ₑ ∂μ ≤ ∫⁻ ω, ‖V ω t‖ₑ ∂μ := by
      filter_upwards [hcond] with t ht
      have hcongr : ∫⁻ ω, ‖u t (γ ω t)‖ₑ ∂μ =
          ∫⁻ ω, ‖μ[fun ω' ↦ V ω' t |
            MeasurableSpace.comap (fun ω' ↦ γ ω' t) inferInstance] ω‖ₑ ∂μ :=
        lintegral_congr_ae (ht.mono fun ω hω ↦ congrArg (‖·‖ₑ) hω)
      rw [hcongr]
      have h1 := TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (μ := μ)
        (m := MeasurableSpace.comap (fun ω' ↦ γ ω' t) inferInstance) (fun ω' ↦ V ω' t) le_rfl
      simpa using h1
    calc ∫⁻ t in Set.Ioo a b, ∫⁻ ω, ‖u t (γ ω t)‖ₑ ∂μ
        ≤ ∫⁻ t in Set.Ioo a b, ∫⁻ ω, ‖V ω t‖ₑ ∂μ := lintegral_mono_ae hslice
      _ = ∫⁻ ω, (∫⁻ t in Set.Ioo a b, ‖V ω t‖ₑ) ∂μ :=
          lintegral_lintegral_swap (f := fun t ω ↦ ‖V ω t‖ₑ) hW.eNorm.aemeasurable
      _ < ∞ := hint
  have hU_cond : U =ᵐ[ν] ν[W | MeasurableSpace.comap G inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG.comap_le hWint
      (fun s _ _ ↦ hUint.integrableOn) (fun s hs _ ↦ ?_) hU_sm.aestronglyMeasurable
    rcases hs with ⟨A, hA, rfl⟩
    rw [← integral_indicator (hG hA), ← integral_indicator (hG hA)]
    have hU_ind : Integrable ((G ⁻¹' A).indicator U) ν := hUint.indicator (hG hA)
    have hW_ind : Integrable ((G ⁻¹' A).indicator W) ν := hWint.indicator (hG hA)
    rw [hν, integral_prod _ hU_ind, integral_prod _ hW_ind]
    have hW_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), Integrable (fun ω ↦ V ω t) μ :=
      hWint.prod_right_ae
    refine integral_congr_ae ?_
    filter_upwards [hcond, hW_slice] with t ht hVt
    let At : Set E := {x | (t, x) ∈ A}
    have hAt : MeasurableSet At := hA.preimage measurable_prodMk_left
    have hpre_eq : ∀ ω, ((G ⁻¹' A).indicator U) (t, ω) =
        ((γ · t) ⁻¹' At).indicator (fun ω' ↦ u t (γ ω' t)) ω := fun ω ↦ by
      by_cases hmem : (t, γ ω t) ∈ A <;> simp [At, G, U, hmem]
    have hpre_eqW : ∀ ω, ((G ⁻¹' A).indicator W) (t, ω) =
        ((γ · t) ⁻¹' At).indicator (fun ω' ↦ V ω' t) ω := fun ω ↦ by
      by_cases hmem : (t, γ ω t) ∈ A <;> simp [At, G, W, hmem]
    simp_rw [hpre_eq, hpre_eqW, integral_indicator ((hγt t) hAt)]
    rw [setIntegral_congr_ae ((hγt t) hAt) (ht.mono fun ω hω _ ↦ hω)]
    exact setIntegral_condExp (hγt t).comap_le hVt ⟨At, hAt, rfl⟩
  have hUW : U =ᵐ[ν] fun q ↦ w q.1 (γ q.2 q.1) := by
    rwa [← hw_eq] at hU_cond
  have hae_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo a b),
      (fun ω ↦ u t (γ ω t)) =ᵐ[μ] fun ω ↦ w t (γ ω t) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hU_meas
      (hw_ce.measurable_velocity.comp hG))).mp hUW
  have hvw : ∀ᵐ t, t ∈ Set.Ioo a b → w t =ᵐ[μ.map (γ · t)] u t := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_slice] with t ht
    have hmeq : MeasurableSet {x : E | w t x = u t x} :=
      measurableSet_eq_fun (hw_ce.measurable_velocity.comp measurable_prodMk_left)
        (hu.comp measurable_prodMk_left)
    exact (ae_map_iff (hγt t).aemeasurable hmeq).mpr ht.symm
  exact hw_ce.congr hu hvw

/-- The interpolant marginal packaged as a `FiniteMeasure E`. -/
private noncomputable def interpolantFiniteMeasure
    (X₀ X₁ : Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] (t : ℝ) : FiniteMeasure E :=
  ⟨interpolantMarginal X₀ X₁ μ t, by
    rw [interpolantMarginal_def]
    exact Measure.isFiniteMeasure_map μ (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t)⟩

/-- The linear interpolant marginal curve $t \mapsto \mathrm{Law}((1 - t) X_0 + t X_1)$ is narrowly
continuous as a map $\mathbb{R} \to \mathrm{FiniteMeasure}\ E$. -/
private lemma continuous_interpolantFiniteMeasure [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁) :
    Continuous (interpolantFiniteMeasure X₀ X₁ μ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmeas_t : ∀ t : ℝ, Measurable (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) := fun t ↦ by
    simp_rw [linearInterpolant_def]
    exact (hX₀.const_smul (1 - t)).add (hX₁.const_smul t)
  have hmap : ∀ t : ℝ, ∫ x, f x ∂(interpolantFiniteMeasure X₀ X₁ μ t : Measure E) =
      ∫ ω, f (linearInterpolant (X₀ ω) (X₁ ω) t) ∂μ := fun t ↦ by
    change ∫ x, f x ∂interpolantMarginal X₀ X₁ μ t = _
    rw [interpolantMarginal_def]
    exact integral_map (hmeas_t t).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [hmap]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun t ↦ (f.continuous.measurable.comp (hmeas_t t)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
    (integrable_const ‖f‖)
    (Eventually.of_forall fun ω ↦ ?_)
  have hcont : Continuous (fun t : ℝ ↦ f (linearInterpolant (X₀ ω) (X₁ ω) t)) := by
    simp_rw [linearInterpolant_def]
    exact f.continuous.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  exact hcont.continuousAt

/-- **Proposition B.1 — Primary Continuity Equation** (`\label{prop:convergence}`,
`\label{eq:vfm}`, `appendix/02Additional_Proof.tex:8-11,20-22`):
For measurable random variables $X_0, X_1 : \Omega \to E$ on a finite measure space $(\Omega, \mu)$
with finite first moment $\int_\Omega \|X_1 - X_0\| \, d\mu < \infty$, any jointly measurable
primary velocity field $v_{\theta^*}(\cdot, \cdot, 1)$ satisfying the conditional-expectation
identity $v_{\theta^*}(X_t, t, 1) =^{\mathrm{a.e.}} \mu[X_1 - X_0 \mid \sigma(X_t)]$ for almost
every $t \in (0, 1)$ solves `TauCeti.IsContinuityEquation` for the interpolant marginal path
$p_t = \mathrm{Law}((1 - t) X_0 + t X_1)$ on $(0, 1)$. -/
theorem primary_isContinuityEquation [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞)
    {vOpt : VelocityField E} (hv_meas : Measurable (fun p : ℝ × E ↦ vOpt p.2 p.1 1))
    (hvfm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance]) :
    TauCeti.IsContinuityEquation (interpolantMarginal X₀ X₁ μ) (fun t x ↦ vOpt x t 1) 0 1 := by
  have hγ : Measurable (uncurry fun ω t ↦ linearInterpolant (X₀ ω) (X₁ ω) t) := by
    have hfun : (uncurry fun ω t ↦ linearInterpolant (X₀ ω) (X₁ ω) t) =
        fun p : Ω × ℝ ↦ (1 - p.2) • X₀ p.1 + p.2 • X₁ p.1 := by
      ext p; exact linearInterpolant_def (X₀ p.1) (X₁ p.1) p.2
    rw [hfun]
    exact ((measurable_const.sub measurable_snd).smul (hX₀.comp measurable_fst)).add
      (measurable_snd.smul (hX₁.comp measurable_fst))
  have hV : Measurable (uncurry fun ω (_ : ℝ) ↦ targetVelocity (X₀ ω) (X₁ ω)) := by
    have hfun : (uncurry fun ω (_ : ℝ) ↦ targetVelocity (X₀ ω) (X₁ ω)) =
        fun p : Ω × ℝ ↦ X₁ p.1 - X₀ p.1 := by
      ext p; exact targetVelocity_def (X₀ p.1) (X₁ p.1)
    rw [hfun]
    exact (hX₁.sub hX₀).comp measurable_fst
  have hv_meas' : Measurable (uncurry fun t x ↦ vOpt x t 1) := by
    have hfun : (uncurry fun t x ↦ vOpt x t 1) = fun p : ℝ × E ↦ vOpt p.2 p.1 1 := by
      ext ⟨t, x⟩; rfl
    rwa [hfun]
  have hac : ∀ᵐ ω ∂μ,
      AbsolutelyContinuousOnInterval (fun t ↦ linearInterpolant (X₀ ω) (X₁ ω) t) 0 1 :=
    Eventually.of_forall fun ω ↦ by
      have hcd : ContDiff ℝ 1 fun t : ℝ ↦ linearInterpolant (X₀ ω) (X₁ ω) t := by
        have hfun : (fun t : ℝ ↦ linearInterpolant (X₀ ω) (X₁ ω) t) =
            fun t : ℝ ↦ (1 - t) • X₀ ω + t • X₁ ω := by
          ext t; exact linearInterpolant_def (X₀ ω) (X₁ ω) t
        rw [hfun]
        exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
          (contDiff_id.smul contDiff_const)
      exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hderiv : ∀ᵐ ω ∂μ, ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ linearInterpolant (X₀ ω) (X₁ ω) s) (targetVelocity (X₀ ω) (X₁ ω)) t :=
    Eventually.of_forall fun ω ↦ Eventually.of_forall fun t _ ↦
      hasDerivAt_linearInterpolant (X₀ ω) (X₁ ω) t
  have hint' : ∫⁻ ω, (∫⁻ _ in Set.Ioo (0 : ℝ) 1, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ) ∂μ < ∞ := by
    simpa [MeasureTheory.setLIntegral_const, Real.volume_Ioo] using hint
  have hce := isContinuityEquation_of_ae_condExp hγ hV hv_meas' hac hderiv hint' hvfm
  have hmap_eq : (fun t ↦ μ.map (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t)) =
      interpolantMarginal X₀ X₁ μ := by
    funext t; exact (interpolantMarginal_def X₀ X₁ μ t).symm
  rwa [hmap_eq] at hce

/-- **Proposition B.1 — Primary Marginal Path Generation** (`\label{prop:convergence}`,
`appendix/02Additional_Proof.tex:8-11,22`):
If the optimal primary velocity field $v_{\theta^*}(\cdot, \cdot, 1)$ is jointly continuous,
uniformly $L$-Lipschitz in $x$, and recovers $\mu[X_1 - X_0 \mid \sigma(X_t)]$ for almost every
$t \in (0, 1)$, then its ODE flow $\Phi$ generates the exact interpolant marginal path
$p_t = \mathrm{Law}((1 - t) X_0 + t X_1)$ for every $t \in [0, 1]$:
$$\mathrm{Measure.map}\ (\Phi_{0, t})\ p_0 = p_t.$$ -/
theorem primary_marginal_generation [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞)
    {vOpt : VelocityField E} {L : ℝ≥0}
    (hv_cont : Continuous (fun p : ℝ × E ↦ vOpt p.2 p.1 1))
    (hv_lip : ∀ t : ℝ, LipschitzWith L (fun x : E ↦ vOpt x t 1))
    (hvfm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance])
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (vOpt (Φ s τ x) τ 1) τ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Measure.map (Φ 0 t) (Measure.map X₀ μ) = interpolantMarginal X₀ X₁ μ t := by
  have hce := primary_isContinuityEquation hX₀ hX₁ hint hv_cont.measurable hvfm
  have hν_cont : ContinuousOn (interpolantFiniteMeasure X₀ X₁ μ) (Set.Icc (0 : ℝ) 1) :=
    (continuous_interpolantFiniteMeasure hX₀ hX₁).continuousOn
  have hv_cont' : Continuous (uncurry fun t x ↦ vOpt x t 1) := by
    have hfun : (uncurry fun t x ↦ vOpt x t 1) = fun p : ℝ × E ↦ vOpt p.2 p.1 1 := by
      ext ⟨t, x⟩; rfl
    rwa [hfun]
  intro t ht
  have heq := MeasureTheory.eq_map_flow_of_isContinuityEquation (a := 0) (b := 1)
    (ν := interpolantFiniteMeasure X₀ X₁ μ)
    hv_cont' hv_lip hΦ_id hΦ_deriv hce hν_cont ht
  simpa [interpolantFiniteMeasure] using heq.symm

/-- Canonical `TauCeti.timeDependentFlow` version of `primary_marginal_generation` requiring no
external flow map parameter when the primary suspension $(t, x) \mapsto (1, v_{\theta^*}(x, t, 1))$
is Lipschitz (`\label{prop:convergence}`). -/
theorem primary_marginal_generation_timeDependentFlow [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞)
    {vOpt : VelocityField E} {K : ℝ≥0}
    (hv_susp : LipschitzWith K (TauCeti.timeDependentSuspension (fun t x ↦ vOpt x t 1)))
    (hvfm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance]) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Measure.map (TauCeti.timeDependentFlow (fun t x ↦ vOpt x t 1) hv_susp 0 t)
        (Measure.map X₀ μ) = interpolantMarginal X₀ X₁ μ t := by
  have hv_cont : Continuous (fun p : ℝ × E ↦ vOpt p.2 p.1 1) := by
    have h := continuous_snd.comp hv_susp.continuous
    have heq : (Prod.snd ∘ TauCeti.timeDependentSuspension (fun t x ↦ vOpt x t 1)) =
        fun p : ℝ × E ↦ vOpt p.2 p.1 1 := by
      ext ⟨t, x⟩; simp [TauCeti.timeDependentSuspension_apply]
    rwa [heq] at h
  have hv_lip : ∀ t : ℝ, LipschitzWith K (fun x : E ↦ vOpt x t 1) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h := hv_susp.dist_le_mul (t, x) (t, y)
    simpa [TauCeti.timeDependentSuspension_apply, Prod.dist_eq] using h
  exact primary_marginal_generation hX₀ hX₁ hint hv_cont hv_lip hvfm
    (TauCeti.timeDependentFlow_self _ hv_susp)
    (fun s x τ ↦ TauCeti.hasDerivAt_timeDependentFlow _ hv_susp s τ x)

/-- **Theorem B.2 — Secondary Continuity Equation** (`\label{thm:marginal}`,
`appendix/02Additional_Proof.tex:51-62`):
For any $\alpha \in (0, 1]$, under Proposition B.1 (`\label{eq:vfm}` for almost every $t \in (0, 1)$
and `IsCrossScaleConsistent vOpt`), the candidate secondary interpolant marginal path
$\tau \mapsto \mathrm{Law}((1 - \alpha \tau) X_0 + \alpha \tau X_1)$ solves
`TauCeti.IsContinuityEquation` with the secondary velocity field
$v_{\theta^*}(\cdot, \cdot, \alpha)$ on $(0, 1)$. -/
theorem secondary_isContinuityEquation [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞)
    {vOpt : VelocityField E} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hv_cons : IsCrossScaleConsistent vOpt)
    (hv_meas : Measurable (fun p : ℝ × E ↦ vOpt p.2 p.1 α))
    (hvfm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance]) :
    TauCeti.IsContinuityEquation
      (fun τ ↦ Measure.map (secondaryInterpolantRV X₀ X₁ α τ) μ)
      (fun τ x ↦ vOpt x τ α) 0 1 := by
  have hγ : Measurable (uncurry fun ω τ ↦ secondaryInterpolantRV X₀ X₁ α τ ω) := by
    have hfun : (uncurry fun ω τ ↦ secondaryInterpolantRV X₀ X₁ α τ ω) =
        fun p : Ω × ℝ ↦ (1 - α * p.2) • X₀ p.1 + (α * p.2) • X₁ p.1 := by
      ext p; rw [uncurry_apply_pair, secondaryInterpolantRV_def, linearInterpolant_def]
    rw [hfun]
    exact ((measurable_const.sub (measurable_const.mul measurable_snd)).smul
      (hX₀.comp measurable_fst)).add
      ((measurable_const.mul measurable_snd).smul (hX₁.comp measurable_fst))
  have hV : Measurable (uncurry fun ω (_ : ℝ) ↦ α • targetVelocity (X₀ ω) (X₁ ω)) := by
    have hfun : (uncurry fun ω (_ : ℝ) ↦ α • targetVelocity (X₀ ω) (X₁ ω)) =
        fun p : Ω × ℝ ↦ α • (X₁ p.1 - X₀ p.1) := by
      ext p; rw [uncurry_apply_pair, targetVelocity_def]
    rw [hfun]
    exact ((hX₁.sub hX₀).const_smul α).comp measurable_fst
  have hv_meas' : Measurable (uncurry fun τ x ↦ vOpt x τ α) := by
    have hfun : (uncurry fun τ x ↦ vOpt x τ α) = fun p : ℝ × E ↦ vOpt p.2 p.1 α := by
      ext ⟨τ, x⟩; rfl
    rwa [hfun]
  have hac : ∀ᵐ ω ∂μ,
      AbsolutelyContinuousOnInterval (fun τ ↦ secondaryInterpolantRV X₀ X₁ α τ ω) 0 1 :=
    Eventually.of_forall fun ω ↦ by
      have hcd : ContDiff ℝ 1 fun τ : ℝ ↦ secondaryInterpolantRV X₀ X₁ α τ ω := by
        have hfun : (fun τ : ℝ ↦ secondaryInterpolantRV X₀ X₁ α τ ω) =
            fun τ : ℝ ↦ (1 - α * τ) • X₀ ω + (α * τ) • X₁ ω := by
          ext τ; rw [secondaryInterpolantRV_def, linearInterpolant_def]
        rw [hfun]
        exact ((contDiff_const.sub (contDiff_const.mul contDiff_id)).smul contDiff_const).add
          ((contDiff_const.mul contDiff_id).smul contDiff_const)
      exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hderiv : ∀ᵐ ω ∂μ, ∀ᵐ τ, τ ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ secondaryInterpolantRV X₀ X₁ α s ω)
        (α • targetVelocity (X₀ ω) (X₁ ω)) τ :=
    Eventually.of_forall fun ω ↦ Eventually.of_forall fun τ _ ↦
      hasDerivAt_secondaryInterpolantRV X₀ X₁ α τ ω
  have hint' : ∫⁻ ω, (∫⁻ _ in Set.Ioo (0 : ℝ) 1, ‖α • targetVelocity (X₀ ω) (X₁ ω)‖ₑ) ∂μ < ∞ := by
    have hsmul : ∀ ω, ‖α • targetVelocity (X₀ ω) (X₁ ω)‖ₑ =
        ‖α‖ₑ * ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ := fun ω ↦ eNorm_smul α _
    simp_rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      mul_one, hsmul]
    rw [lintegral_const_mul' ‖α‖ₑ _ eNorm_lt_top.ne]
    exact ENNReal.mul_lt_top eNorm_lt_top hint
  -- Pull back the a.e. condition `hvfm` along the scaling map `τ ↦ α * τ`
  have hqmp : QuasiMeasurePreserving (fun τ : ℝ ↦ α * τ) volume volume := by
    refine ⟨(measurable_id.const_mul α).aemeasurable, ?_⟩
    rw [Real.map_volume_mul_left hα.1.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hvfm_full : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance] :=
    (ae_restrict_iff' measurableSet_Ioo).mp hvfm
  have hvfm_scaled : ∀ᵐ τ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (secondaryInterpolantRV X₀ X₁ α τ ω) τ α) =ᵐ[μ]
        μ[fun ω ↦ α • targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ secondaryInterpolantRV X₀ X₁ α τ ω) inferInstance] := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hqmp.ae hvfm_full] with τ hτ hτ_mem
    have hατ_Ioo : α * τ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hα.1 hτ_mem.1, (mul_lt_of_lt_one_right hα.1 hτ_mem.2).trans_le hα.2⟩
    have hατ_Icc : α * τ ∈ Set.Icc (0 : ℝ) α :=
      ⟨hατ_Ioo.1.le, mul_le_of_le_one_right hα.1.le hτ_mem.2.le⟩
    have hcond_t := hτ hατ_Ioo
    have hsmul : μ[fun ω ↦ α • targetVelocity (X₀ ω) (X₁ ω) |
        MeasurableSpace.comap (fun ω ↦ secondaryInterpolantRV X₀ X₁ α τ ω) inferInstance] =ᵐ[μ]
        α • μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ secondaryInterpolantRV X₀ X₁ α τ ω) inferInstance] :=
      condExp_smul α (fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)) _
    have hcons := (isCrossScaleConsistent_iff vOpt).mp hv_cons
    filter_upwards [hcond_t, hsmul] with ω hω1 hω2
    rw [hω2, Pi.smul_apply]
    have hω1' : vOpt (secondaryInterpolantRV X₀ X₁ α τ ω) (α * τ) 1 =
        μ[fun ω' ↦ targetVelocity (X₀ ω') (X₁ ω') |
          MeasurableSpace.comap (fun ω' ↦ secondaryInterpolantRV X₀ X₁ α τ ω') inferInstance] ω :=
      hω1
    rw [← hω1']
    have hsc := hcons (secondaryInterpolantRV X₀ X₁ α τ ω) α hα (α * τ) hατ_Icc
    rwa [mul_div_cancel_left₀ τ hα.1.ne'] at hsc
  exact isContinuityEquation_of_ae_condExp hγ hV hv_meas' hac hderiv hint' hvfm_scaled

/-- **Theorem B.2 — Marginal Preservation of the Secondary Trajectory** (`\label{thm:marginal}`,
`\label{eq:secondary_ode}`, `appendix/02Additional_Proof.tex:31-64`):
Let $v_{\theta^*}$ be as in Proposition B.1 (`\label{eq:vfm}` for almost every $t \in (0, 1)$ and
`IsCrossScaleConsistent vOpt`), and assume that for a fixed $\alpha \in (0, 1]$,
$(\tau, x) \mapsto v_{\theta^*}(x, \tau, \alpha)$ is jointly continuous and uniformly
$K$-Lipschitz in $x$. Let $\Phi^{(\alpha)}$ be the flow of the secondary trajectory ODE
$$\frac{dx}{d\tau} = v_{\theta^*}(x, \tau, \alpha), \qquad x(0) \sim p_0.$$
Then for every $\tau \in [0, 1]$, the induced probability path
$q_\tau^{(\alpha)} = \mathrm{Measure.map}\ (\Phi_{0, \tau}^{(\alpha)})\ p_0$ coincides with the
marginal distribution of $(1 - \alpha \tau) X_0 + \alpha \tau X_1$. -/
theorem secondary_marginal_preservation [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞)
    {vOpt : VelocityField E} {K : ℝ≥0} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hv_cons : IsCrossScaleConsistent vOpt)
    (hv_cont : Continuous (fun p : ℝ × E ↦ vOpt p.2 p.1 α))
    (hv_lip : ∀ τ : ℝ, LipschitzWith K (fun x : E ↦ vOpt x τ α))
    (hvfm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance])
    {Φsec : ℝ → ℝ → E → E} (hΦsec_id : ∀ s x, Φsec s s x = x)
    (hΦsec_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φsec s r x) (vOpt (Φsec s τ x) τ α) τ) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      Measure.map (Φsec 0 τ) (Measure.map X₀ μ) =
        Measure.map (secondaryInterpolantRV X₀ X₁ α τ) μ := by
  have hce := secondary_isContinuityEquation hX₀ hX₁ hint hα hv_cons hv_cont.measurable hvfm
  let ν : ℝ → FiniteMeasure E := fun τ ↦ interpolantFiniteMeasure X₀ X₁ μ (α * τ)
  have hν_cont : ContinuousOn ν (Set.Icc (0 : ℝ) 1) :=
    ((continuous_interpolantFiniteMeasure hX₀ hX₁).comp
      (continuous_const.mul continuous_id)).continuousOn
  have hce' : TauCeti.IsContinuityEquation (fun τ ↦ (ν τ : Measure E))
      (fun τ x ↦ vOpt x τ α) 0 1 := by
    have hfun : (fun τ ↦ (ν τ : Measure E)) =
        fun τ ↦ Measure.map (secondaryInterpolantRV X₀ X₁ α τ) μ := by
      funext τ
      change interpolantMarginal X₀ X₁ μ (α * τ) = _
      rw [interpolantMarginal_def]
      rfl
    rwa [hfun]
  have hv_cont' : Continuous (uncurry fun τ x ↦ vOpt x τ α) := by
    have hfun : (uncurry fun τ x ↦ vOpt x τ α) = fun p : ℝ × E ↦ vOpt p.2 p.1 α := by
      ext ⟨τ, x⟩; rfl
    rwa [hfun]
  intro τ hτ
  have heq := MeasureTheory.eq_map_flow_of_isContinuityEquation (a := 0) (b := 1) (ν := ν)
    hv_cont' hv_lip hΦsec_id hΦsec_deriv hce' hν_cont hτ
  have h0 : (ν 0 : Measure E) = Measure.map X₀ μ := by
    change interpolantMarginal X₀ X₁ μ (α * 0) = Measure.map X₀ μ
    simp
  have hτ_eq : (ν τ : Measure E) = Measure.map (secondaryInterpolantRV X₀ X₁ α τ) μ := by
    change interpolantMarginal X₀ X₁ μ (α * τ) = _
    rw [interpolantMarginal_def]
    rfl
  rw [h0, hτ_eq] at heq
  exact heq.symm

/-- **Theorem B.2 — Endpoint Marginals of the Secondary Trajectory** (`\label{thm:marginal}`,
`\label{eq:marginal_form}`, `appendix/02Additional_Proof.tex:44-48`):
Under the hypotheses of `secondary_marginal_preservation`, the secondary probability path
$q_\tau^{(\alpha)} = \mathrm{Measure.map}\ (\Phi_{0, \tau}^{(\alpha)})\ p_0$ satisfies
$$q_0^{(\alpha)} = p_0, \qquad q_1^{(\alpha)} = p_\alpha,$$
where $p_0 = \mathrm{Measure.map}\ X_0\ \mu$ and $p_\alpha = \mathrm{Measure.map}\ ((1 - \alpha) X_0
+ \alpha X_1)\ \mu$. -/
theorem secondary_marginal_endpoints [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞)
    {vOpt : VelocityField E} {K : ℝ≥0} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hv_cons : IsCrossScaleConsistent vOpt)
    (hv_cont : Continuous (fun p : ℝ × E ↦ vOpt p.2 p.1 α))
    (hv_lip : ∀ τ : ℝ, LipschitzWith K (fun x : E ↦ vOpt x τ α))
    (hvfm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance])
    {Φsec : ℝ → ℝ → E → E} (hΦsec_id : ∀ s x, Φsec s s x = x)
    (hΦsec_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φsec s r x) (vOpt (Φsec s τ x) τ α) τ) :
    (Measure.map (Φsec 0 0) (Measure.map X₀ μ) = Measure.map X₀ μ) ∧
      (Measure.map (Φsec 0 1) (Measure.map X₀ μ) = interpolantMarginal X₀ X₁ μ α) := by
  have hpres := secondary_marginal_preservation hX₀ hX₁ hint hα hv_cons hv_cont hv_lip hvfm
    hΦsec_id hΦsec_deriv
  refine ⟨?_, ?_⟩
  · simpa using hpres 0 ⟨le_rfl, zero_le_one⟩
  · simpa [interpolantMarginal] using hpres 1 ⟨zero_le_one, le_rfl⟩

/-- Canonical `TauCeti.timeDependentFlow` version of Theorem B.2 (`\label{thm:marginal}`) requiring
no external flow map parameter when the secondary suspension
$(\tau, x) \mapsto (1, v_{\theta^*}(x, \tau, \alpha))$ is Lipschitz. -/
theorem secondary_marginal_preservation_timeDependentFlow [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞)
    {vOpt : VelocityField E} {K : ℝ≥0} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hv_cons : IsCrossScaleConsistent vOpt)
    (hv_susp : LipschitzWith K (TauCeti.timeDependentSuspension (fun τ x ↦ vOpt x τ α)))
    (hvfm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance]) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      Measure.map (TauCeti.timeDependentFlow (fun τ x ↦ vOpt x τ α) hv_susp 0 τ)
        (Measure.map X₀ μ) = Measure.map (secondaryInterpolantRV X₀ X₁ α τ) μ := by
  have hv_cont : Continuous (fun p : ℝ × E ↦ vOpt p.2 p.1 α) := by
    have h := continuous_snd.comp hv_susp.continuous
    have heq : (Prod.snd ∘ TauCeti.timeDependentSuspension (fun τ x ↦ vOpt x τ α)) =
        fun p : ℝ × E ↦ vOpt p.2 p.1 α := by
      ext ⟨τ, x⟩; simp [TauCeti.timeDependentSuspension_apply]
    rwa [heq] at h
  have hv_lip : ∀ τ : ℝ, LipschitzWith K (fun x : E ↦ vOpt x τ α) := by
    intro τ
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h := hv_susp.dist_le_mul (τ, x) (τ, y)
    simpa [TauCeti.timeDependentSuspension_apply, Prod.dist_eq] using h
  exact secondary_marginal_preservation hX₀ hX₁ hint hα hv_cons hv_cont hv_lip hvfm
    (TauCeti.timeDependentFlow_self _ hv_susp)
    (fun s x τ ↦ TauCeti.hasDerivAt_timeDependentFlow _ hv_susp s τ x)

end MarginalGenerationAndPreservation

/-! ### Pointwise Weak Continuity Pairings (Hilbert-Space Form) -/

section WeakContinuityPairing

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Secondary Marginal Velocity Field Identity** (`appendix/02Additional_Proof.tex:54-61`):
If $v_{\theta^*}$ satisfies `eq:vfm` at $t = \alpha \tau$ and `IsCrossScaleConsistent`, then for
$\alpha \in (0, 1]$ and $\tau \in [0, 1]$, the conditional expectation of
$\frac{d\tilde{X}_\tau^{(\alpha)}}{d\tau} = \alpha (X_1 - X_0)$ given $m$ coincides $\mu$-a.e. with
$v_{\theta^*}(\tilde{X}_\tau^{(\alpha)}, \tau, \alpha)
= \alpha v_{\theta^*}(\tilde{X}_\tau^{(\alpha)}, \alpha \tau, 1)$. -/
theorem secondary_marginal_velocity_eq
    {X₀ X₁ : Ω → E} {vOpt : VelocityField E} {α τ : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hv_cons : IsCrossScaleConsistent vOpt)
    (hvfm : (fun ω ↦ vOpt (secondaryInterpolantRV X₀ X₁ α τ ω) (α * τ) 1) =ᵐ[μ]
      μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) | m]) :
    μ[fun ω ↦ α • targetVelocity (X₀ ω) (X₁ ω) | m] =ᵐ[μ]
      fun ω ↦ vOpt (secondaryInterpolantRV X₀ X₁ α τ ω) τ α := by
  have hsmul :
      μ[fun ω ↦ α • targetVelocity (X₀ ω) (X₁ ω) | m] =ᵐ[μ]
        α • μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) | m] :=
    condExp_smul α (fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)) m
  have hcons := (isCrossScaleConsistent_iff vOpt).mp hv_cons
  have hατ : α * τ ∈ Set.Icc (0 : ℝ) α :=
    ⟨mul_nonneg hα.1.le hτ.1, mul_le_of_le_one_right hα.1.le hτ.2⟩
  filter_upwards [hsmul, hvfm] with ω hω1 hω2
  rw [hω1, Pi.smul_apply, ← hω2]
  have hscale := hcons (secondaryInterpolantRV X₀ X₁ α τ ω) α hα (α * τ) hατ
  rw [mul_div_cancel_left₀ τ hα.1.ne'] at hscale
  exact hscale.symm

/-- **Instantaneous Test-Field Pairing for the Secondary Marginal Path**
(`appendix/02Additional_Proof.tex:52-63`):
For any test field $g : E \to E$, $\alpha \in (0, 1]$, and $\tau \in [0, 1]$, the expected pairing
$\mathbb{E}[\langle g(\tilde{X}_\tau^{(\alpha)}), \alpha (X_1 - X_0) \rangle]$ equals
$\int_E \langle g(x), v_{\theta^*}(x, \tau, \alpha) \rangle \, dp_{\alpha \tau}(x)$. -/
theorem secondary_marginal_weak_continuity_equation [MeasurableSpace E]
    (hm : m ≤ m₀) [IsFiniteMeasure μ]
    {X₀ X₁ : Ω → E} {vOpt : VelocityField E} {g : E → E} {α τ : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hX_meas : AEMeasurable (secondaryInterpolantRV X₀ X₁ α τ) μ)
    (hg_Xm : AEStronglyMeasurable[m] (fun ω ↦ g (secondaryInterpolantRV X₀ X₁ α τ ω)) μ)
    (hV_int : Integrable (fun ω ↦ α • targetVelocity (X₀ ω) (X₁ ω)) μ)
    (hpair_int : Integrable
      (fun ω ↦ ⟪g (secondaryInterpolantRV X₀ X₁ α τ ω),
        α • targetVelocity (X₀ ω) (X₁ ω)⟫_ℝ) μ)
    (hv_int : Integrable (fun x ↦ ⟪g x, vOpt x τ α⟫_ℝ) (interpolantMarginal X₀ X₁ μ (α * τ)))
    (hv_cons : IsCrossScaleConsistent vOpt)
    (hvfm : (fun ω ↦ vOpt (secondaryInterpolantRV X₀ X₁ α τ ω) (α * τ) 1) =ᵐ[μ]
      μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) | m]) :
    ∫ ω, ⟪g (secondaryInterpolantRV X₀ X₁ α τ ω), α • targetVelocity (X₀ ω) (X₁ ω)⟫_ℝ ∂μ =
      ∫ x, ⟪g x, vOpt x τ α⟫_ℝ ∂(interpolantMarginal X₀ X₁ μ (α * τ)) := by
  have hpull :
      μ[fun ω ↦ ⟪g (secondaryInterpolantRV X₀ X₁ α τ ω),
          α • targetVelocity (X₀ ω) (X₁ ω)⟫_ℝ | m] =ᵐ[μ]
        fun ω ↦ ⟪g (secondaryInterpolantRV X₀ X₁ α τ ω),
          μ[fun ω' ↦ α • targetVelocity (X₀ ω') (X₁ ω') | m] ω⟫_ℝ :=
    condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hg_Xm hpair_int hV_int
  have hvel := secondary_marginal_velocity_eq hα hτ hv_cons hvfm
  have htower :
      ∫ ω, ⟪g (secondaryInterpolantRV X₀ X₁ α τ ω), α • targetVelocity (X₀ ω) (X₁ ω)⟫_ℝ ∂μ =
        ∫ ω, μ[fun ω' ↦ ⟪g (secondaryInterpolantRV X₀ X₁ α τ ω'),
          α • targetVelocity (X₀ ω') (X₁ ω')⟫_ℝ | m] ω ∂μ :=
    (integral_condExp hm).symm
  rw [htower]
  have hcongr :
      (∫ ω, μ[fun ω' ↦ ⟪g (secondaryInterpolantRV X₀ X₁ α τ ω'),
          α • targetVelocity (X₀ ω') (X₁ ω')⟫_ℝ | m] ω ∂μ) =
        ∫ ω, ⟪g (secondaryInterpolantRV X₀ X₁ α τ ω),
          vOpt (secondaryInterpolantRV X₀ X₁ α τ ω) τ α⟫_ℝ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hpull, hvel] with ω hω1 hω2
    rw [hω1, hω2]
  rw [hcongr, interpolantMarginal]
  exact (integral_map hX_meas hv_int.aestronglyMeasurable).symm

end WeakContinuityPairing

end Papers.arxiv_2605_26535

end
