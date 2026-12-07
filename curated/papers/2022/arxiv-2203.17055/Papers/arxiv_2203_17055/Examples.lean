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
public import Papers.arxiv_2203_17055.APosterioriError
public import Papers.arxiv_2203_17055.QuadratureAndPinn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Numerical Benchmark Examples: 1D Linear ODE and 4D Inverted Pendulum

Formalization of the two application benchmarks in Section V of Hillebrecht & Unger
(`arXiv:2203.17055v1`, `HilU22.tex:444-586`):

1. **1D Linear ODE with Fixed Initial Condition** (`§V-A`, `eq::exampleprob`):
   $\dot{x}(t) = -2x(t)$, $x(0) = 2$, with exact solution $x(t) = 2\mathrm{e}^{-2t}$, Lipschitz
   constant $L = 2$, spectral abscissa $\alpha(A) = -2$, strict improvement of the linear bound
   (`thm::linear_rhs`) over the general Lipschitz bound (`thm::core_result`), and joint
   non-vacuity on $\tanh$-activated candidates.
2. **4D Nonlinear Inverted Pendulum on a Cart** (`§V-B`, `eq::ODE_inv_pendulum`):
   Parameter specification (`m = 0.3553`, `a = 0.42`, `J = 0.0361`, `g = 9.81`, `d = 0.005`),
   $C^\infty$ regularity, explicit global spatial Lipschitz constant
   $L(u) = 1 + \frac{m a (g + |u|) + d}{J + m a^2}$, and instantiation of the a posteriori error
   estimates (`thm::core_result` and `lemma::trpz_rule`).

## Main declarations

- **1D linear benchmark (`§V-A`, `eq::exampleprob`)**: `example1RHS`, `example1ExactSol`,
  `example1_isODESolution`, `example1_isLipschitzRHS`, `example1Matrix`,
  `example1Matrix_eq_rhs`, `example1Matrix_spectralAbscissa`, `example1Matrix_exp_bound`,
  `example1_improved_bound`, `example1_linear_strictly_tighter`, `example1TanhCandidate`,
  `example1TanhCandidate_isSmoothCandidate`, `example1TanhCandidate_bounds`.
- **4D inverted pendulum (`§V-B`, `eq::ODE_inv_pendulum`)**: `InvertedPendulumParams`,
  `paperPendulumParams`, `pendulumDenom`, `pendulumRHS`, `pendulumLipschitzConst`,
  `pendulumRHS_contDiff`, `pendulumRHS_isLipschitzRHS`, `pendulum_a_posteriori_bound`,
  `pendulum_trpz_bound`.
-/

public section

namespace Papers.arxiv_2203_17055

open Set MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology

/-! ### Helper linear equivalences for `EuclideanSpace ℝ (Fin n)` -/

private noncomputable def toLpCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap

private lemma hasDerivAt_constLp1 {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => g s))
      (WithLp.toLp 2 (fun _ : Fin 1 => g')) t := by
  have heq : (fun s : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => g s)) =
      fun s : ℝ => g s • (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ)) := by ext s i; simp
  have heq' : WithLp.toLp 2 (fun _ : Fin 1 => g') =
      g' • (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ)) := by ext i; simp
  rw [heq, heq']; exact hg.smul_const _

private lemma hasDerivAt_tanh_real (t : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have hdiv := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  rw [show Real.tanh = fun s => Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
  refine hdiv.congr_deriv ?_
  have hid : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq t
  rw [hid]

/-! ### Example 1: 1D Linear ODE with Fixed Initial Condition (`§V-A`, `eq::exampleprob`) -/

/-- Right-hand side $f(t, x) = -2x$ of the 1D linear benchmark ODE (`eq::exampleprob`). -/
def example1RHS (_t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => -2 * x 0)

theorem example1RHS_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    example1RHS t x = WithLp.toLp 2 (fun _ => -2 * x 0) := by simp [example1RHS]

@[simp]
theorem example1RHS_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    example1RHS t x i = -2 * x 0 := by simp [example1RHS]

/-- Exact solution $x(t) = 2\mathrm{e}^{-2t}$ of the 1D linear benchmark IVP (`eq::exampleprob`). -/
noncomputable def example1ExactSol (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => 2 * Real.exp (-2 * t))

theorem example1ExactSol_def (t : ℝ) :
    example1ExactSol t = WithLp.toLp 2 (fun _ => 2 * Real.exp (-2 * t)) := by
  simp [example1ExactSol]

@[simp]
theorem example1ExactSol_apply (t : ℝ) (i : Fin 1) :
    example1ExactSol t i = 2 * Real.exp (-2 * t) := by simp [example1ExactSol]

private lemma hasDerivAt_exp_neg2 (t : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * Real.exp (-2 * s)) (-4 * Real.exp (-2 * t)) t := by
  have hmul : HasDerivAt (fun s : ℝ => (-2 : ℝ) * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  refine (((Real.hasDerivAt_exp (-2 * t)).comp t hmul).const_mul 2).congr_deriv ?_
  ring

private lemma hasDerivAt_example1ExactSol (t : ℝ) :
    HasDerivAt example1ExactSol (WithLp.toLp 2 fun _ => -4 * Real.exp (-2 * t)) t := by
  rw [show example1ExactSol = fun s : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => 2 * Real.exp (-2 * s))
    from funext example1ExactSol_def]
  exact hasDerivAt_constLp1 (hasDerivAt_exp_neg2 t)

/-- Verification that $x(t) = 2\mathrm{e}^{-2t}$ is a classical $C^1$ solution on $[0, \infty)$
to $\dot{x}(t) = -2x(t)$, $x(0) = 2$. -/
theorem example1_isODESolution :
    IsODESolution ⊤ example1RHS (WithLp.toLp 2 fun _ => 2) example1ExactSol := by
  rw [isODESolution_def]
  have hderiv_eq :
      deriv example1ExactSol = fun t => WithLp.toLp 2 fun _ => -4 * Real.exp (-2 * t) :=
    funext fun t => (hasDerivAt_example1ExactSol t).deriv
  refine ⟨by ext i; simp, fun t _ => (hasDerivAt_example1ExactSol t).differentiableAt, ?_, ?_⟩
  · rw [hderiv_eq]
    exact ((toLpCLM 1).continuous.comp (continuous_pi fun _ => by fun_prop)).continuousOn
  · intro t _; rw [hderiv_eq]; ext i; simp; ring

/-- The 1D linear right-hand side $f(t, x) = -2x$ satisfies the standing Lipschitz condition
on $\mathbb{T} = [0, \infty)$ with constant $L = 2$. -/
theorem example1_isLipschitzRHS : IsLipschitzRHS ⊤ example1RHS 2 := by
  rw [isLipschitzRHS_def]
  refine ⟨by norm_num, ?_, ?_⟩
  · have hcont : Continuous (example1RHS 0) :=
      (toLpCLM 1).continuous.comp
        (continuous_pi fun _ => continuous_const.mul (coordCLM 0).continuous)
    exact (hcont.comp continuous_snd).continuousOn
  · intro t _ x y
    have hdiff : example1RHS t x - example1RHS t y = (-2 : ℝ) • (x - y) := by
      ext i; fin_cases i; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
    rw [hdiff, norm_smul, Real.norm_of_nonpos (by norm_num)]
    norm_num

/-- System matrix $A = [-2] \in \mathbb{R}^{1 \times 1}$ for the 1D linear benchmark ODE. -/
def example1Matrix : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => (-2 : ℝ)

theorem example1Matrix_def : example1Matrix = Matrix.of fun _ _ => (-2 : ℝ) := by
  simp [example1Matrix]

@[simp]
theorem example1Matrix_apply (i j : Fin 1) : example1Matrix i j = -2 := by simp [example1Matrix]

private lemma example1Matrix_eq_zero_add_smul :
    example1Matrix =
      (0 : Matrix (Fin 1) (Fin 1) ℝ) + (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Identification of `example1RHS` with the Euclidean linear map induced by `example1Matrix`. -/
theorem example1Matrix_eq_rhs (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    example1RHS t x = (Matrix.toEuclideanCLM (𝕜 := ℝ) example1Matrix) x := by
  ext i; fin_cases i
  simp [Matrix.toEuclideanCLM, Matrix.toLin_apply, Matrix.mulVec, dotProduct]

/-- The spectral abscissa of $A = [-2]$ is $\alpha(A) = -2$. -/
theorem example1Matrix_spectralAbscissa : example1Matrix.spectralAbscissa = -2 := by
  have h := Matrix.spectralAbscissa_add_ofReal_smul_one (0 : Matrix (Fin 1) (Fin 1) ℝ) (-2 : ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  rwa [← example1Matrix_eq_zero_add_smul, Matrix.spectralAbscissa_zero, zero_add] at h

/-- Semigroup exponential bound $\|\exp(t A)\| \le 1 \cdot \mathrm{e}^{-2t}$ for $t \ge 0$,
corresponding to $\alpha = -2$ and $\beta = 1$ in `HilU22.tex:481`. -/
theorem example1Matrix_exp_bound :
    ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • example1Matrix)‖ ≤ 1 * Real.exp (-2 * t) := by
  have hreac : example1Matrix.reactivity = -2 := by
    have h := Matrix.reactivity_add_ofReal_smul_one (0 : Matrix (Fin 1) (Fin 1) ℝ) (-2 : ℝ)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rwa [← example1Matrix_eq_zero_add_smul, Matrix.reactivity_zero, zero_add] at h
  intro t ht
  rw [one_mul, mul_comm (-2 : ℝ) t, ← hreac]
  exact Matrix.l2_opNorm_exp_le_exp_smul_reactivity example1Matrix ht

/-- Refined linear a posteriori error bound (`thm::linear_rhs`) for the 1D benchmark problem
with $\alpha = -2$ and $\beta = 1$:
$\|e(t)\| \le \mathrm{e}^{-2t}\|x_0 - \hat{x}(0)\| +
\int_0^t \mathrm{e}^{-2(t-s)}\delta(s)\,\mathrm{d}s$. -/
theorem example1_improved_bound {xhat : ℝ → EuclideanSpace ℝ (Fin 1)} {δ : ℝ → ℝ}
    (hxhat : IsSmoothCandidate ⊤ xhat)
    (hδ_cont : ContinuousOn δ (timeInterval ⊤))
    (hδ : ∀ s ∈ timeInterval ⊤, ‖odeResidual example1RHS xhat s‖ ≤ δ s) :
    ∀ t : ℝ, 0 ≤ t →
      ‖predictionError example1ExactSol xhat t‖ ≤
        Real.exp (-2 * t) * ‖(WithLp.toLp 2 fun _ => 2) - xhat 0‖ + errorIntegral (-2) δ t := by
  have hrhs_eq : example1RHS = fun _ (y : EuclideanSpace ℝ (Fin 1)) =>
      (Matrix.toEuclideanCLM (𝕜 := ℝ) example1Matrix) y :=
    funext fun t => funext fun x => example1Matrix_eq_rhs t x
  have hbound := thm_linear_rhs_of_exp_bound example1Matrix zero_le_one example1Matrix_exp_bound
    (hrhs_eq ▸ example1_isODESolution) hxhat hδ_cont (hrhs_eq ▸ hδ)
  intro t ht
  simpa only [one_mul] using hbound t (mem_timeInterval_iff.mpr ⟨ht, WithTop.coe_lt_top t⟩)

/-- Strict improvement of the linear spectral-abscissa bound ($\alpha = -2, \beta = 1$) over the
general Lipschitz bound ($L = 2$) for all $t > 0$ whenever either the initial error is nonzero
or the residual envelope is strictly positive at $t$. -/
theorem example1_linear_strictly_tighter {x₀ xhat₀ : EuclideanSpace ℝ (Fin 1)} {δ : ℝ → ℝ}
    {t : ℝ} (ht : 0 < t)
    (hδ_cont : ContinuousOn δ (Icc (0 : ℝ) t))
    (hδ_nonneg : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ δ s)
    (hpos : 0 < ‖x₀ - xhat₀‖ ∨ 0 < δ t) :
    Real.exp (-2 * t) * ‖x₀ - xhat₀‖ + errorIntegral (-2) δ t <
      Real.exp (2 * t) * ‖x₀ - xhat₀‖ + errorIntegral 2 δ t := by
  have hexp_lt : Real.exp (-2 * t) < Real.exp (2 * t) := Real.exp_lt_exp.mpr (by linarith)
  have hinit_le : Real.exp (-2 * t) * ‖x₀ - xhat₀‖ ≤ Real.exp (2 * t) * ‖x₀ - xhat₀‖ :=
    mul_le_mul_of_nonneg_right hexp_lt.le (norm_nonneg _)
  have hcont (a : ℝ) : ContinuousOn (fun s => Real.exp (a * (t - s)) * δ s) (Icc (0 : ℝ) t) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hδ_cont
  have hpt_le : ∀ s ∈ Icc (0 : ℝ) t,
      Real.exp (-2 * (t - s)) * δ s ≤ Real.exp (2 * (t - s)) * δ s :=
    fun s hs => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [hs.2])) (hδ_nonneg s hs)
  have hint_le : errorIntegral (-2) δ t ≤ errorIntegral 2 δ t := by
    rw [errorIntegral_def, errorIntegral_def]
    exact intervalIntegral.integral_mono_on ht.le
      ((hcont (-2)).intervalIntegrable_of_Icc ht.le)
      ((hcont 2).intervalIntegrable_of_Icc ht.le) hpt_le
  rcases hpos with hx0 | hδt
  · linarith [mul_lt_mul_of_pos_right hexp_lt hx0]
  · have hnhds1 : Ioo (0 : ℝ) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht
    have hnhds2 : {s : ℝ | 0 < δ s} ∈ 𝓝[<] t :=
      nhdsWithin_le_of_mem hnhds1 (nhdsWithin_mono t Ioo_subset_Icc_self
        ((hδ_cont t (right_mem_Icc.mpr ht.le)).preimage_mem_nhdsWithin (Ioi_mem_nhds hδt)))
    obtain ⟨s, hs_ioo, hs_pos⟩ := (nhdsLT_neBot t).nonempty_of_mem (inter_mem hnhds1 hnhds2)
    have hint_lt : errorIntegral (-2) δ t < errorIntegral 2 δ t := by
      rw [errorIntegral_def, errorIntegral_def]
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
        (hcont (-2)) (hcont 2) (fun s hs => hpt_le s (Ioc_subset_Icc_self hs))
        ⟨s, Ioo_subset_Icc_self hs_ioo,
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith [hs_ioo.2])) hs_pos⟩
    linarith

/-- Parametric $\tanh$-activated candidate trajectory $\hat{x}_c(t) = 2\mathrm{e}^{-2t} +
c \tanh(t)$ for the 1D benchmark problem (`HilU22.tex:457`). -/
noncomputable def example1TanhCandidate (c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => 2 * Real.exp (-2 * t) + c * Real.tanh t)

theorem example1TanhCandidate_def (c t : ℝ) :
    example1TanhCandidate c t =
      WithLp.toLp 2 (fun _ => 2 * Real.exp (-2 * t) + c * Real.tanh t) := by
  simp [example1TanhCandidate]

@[simp]
theorem example1TanhCandidate_apply (c t : ℝ) (i : Fin 1) :
    example1TanhCandidate c t i = 2 * Real.exp (-2 * t) + c * Real.tanh t := by
  simp [example1TanhCandidate]

private lemma hasDerivAt_example1TanhCandidate (c t : ℝ) :
    HasDerivAt (example1TanhCandidate c)
      (WithLp.toLp 2 fun _ => -4 * Real.exp (-2 * t) + c * (1 / Real.cosh t ^ 2)) t := by
  rw [show example1TanhCandidate c =
      fun s : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => 2 * Real.exp (-2 * s) + c * Real.tanh s)
    from funext (example1TanhCandidate_def c)]
  exact hasDerivAt_constLp1 ((hasDerivAt_exp_neg2 t).add ((hasDerivAt_tanh_real t).const_mul c))

/-- Every $\tanh$-activated candidate $\hat{x}_c(t) = 2\mathrm{e}^{-2t} + c \tanh(t)$ is
continuously differentiable on $\mathbb{T} = [0, \infty)$. -/
theorem example1TanhCandidate_isSmoothCandidate (c : ℝ) :
    IsSmoothCandidate ⊤ (example1TanhCandidate c) := by
  rw [isSmoothCandidate_def]
  have hderiv_eq : deriv (example1TanhCandidate c) =
      fun t => WithLp.toLp 2 fun _ => -4 * Real.exp (-2 * t) + c * (1 / Real.cosh t ^ 2) :=
    funext fun t => (hasDerivAt_example1TanhCandidate c t).deriv
  refine ⟨fun t _ => (hasDerivAt_example1TanhCandidate c t).differentiableAt, ?_⟩
  rw [hderiv_eq]
  have hcosh_ne : ∀ t : ℝ, Real.cosh t ^ 2 ≠ 0 := fun t => pow_ne_zero 2 (Real.cosh_pos t).ne'
  exact ((toLpCLM 1).continuous.comp
    (continuous_pi fun _ => by fun_prop (disch := assumption))).continuousOn

/-- Joint instantiation of `thm_core_result` and `thm_linear_rhs_of_exp_bound` on the
$\tanh$-activated candidate $\hat{x}_c(t) = 2\mathrm{e}^{-2t} + c \tanh(t)$ with smooth residual
envelope $\delta(t) = \sqrt{\|\mathcal{R}(t)\|^2 + \mu^2}$ (`eq::smoothening`). -/
theorem example1TanhCandidate_bounds (c μ : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ‖predictionError example1ExactSol (example1TanhCandidate c) t‖ ≤
      Real.exp (2 * t) * ‖(WithLp.toLp 2 fun _ => 2) - example1TanhCandidate c 0‖ +
        errorIntegral 2
          (smoothResidualBound (odeResidual example1RHS (example1TanhCandidate c)) μ) t ∧
    ‖predictionError example1ExactSol (example1TanhCandidate c) t‖ ≤
      Real.exp (-2 * t) * ‖(WithLp.toLp 2 fun _ => 2) - example1TanhCandidate c 0‖ +
        errorIntegral (-2)
          (smoothResidualBound (odeResidual example1RHS (example1TanhCandidate c)) μ) t := by
  have hsmooth := example1TanhCandidate_isSmoothCandidate c
  have hsmooth' := (isSmoothCandidate_def ⊤ (example1TanhCandidate c)).mp hsmooth
  have hf_cont := ((isLipschitzRHS_def ⊤ example1RHS 2).mp example1_isLipschitzRHS).2.1
  have hres_cont :
      ContinuousOn (odeResidual example1RHS (example1TanhCandidate c)) (timeInterval ⊤) := by
    rw [show odeResidual example1RHS (example1TanhCandidate c) =
        fun s => deriv (example1TanhCandidate c) s - example1RHS s (example1TanhCandidate c s)
      from funext fun s => odeResidual_apply _ _ s]
    exact hsmooth'.2.sub (hf_cont.comp (continuousOn_id.prodMk fun s hs =>
      (hsmooth'.1 s hs).continuousAt.continuousWithinAt) fun s hs => ⟨hs, mem_univ _⟩)
  have hδ_cont :
      ContinuousOn (smoothResidualBound (odeResidual example1RHS (example1TanhCandidate c)) μ)
        (timeInterval ⊤) := by
    rw [show smoothResidualBound (odeResidual example1RHS (example1TanhCandidate c)) μ =
        fun s => Real.sqrt (‖odeResidual example1RHS (example1TanhCandidate c) s‖ ^ 2 + μ ^ 2)
      from funext fun s => smoothResidualBound_def _ μ s]
    exact (((continuous_norm.comp_continuousOn hres_cont).pow 2).add continuousOn_const).sqrt
  have hδ_le : ∀ s ∈ timeInterval ⊤,
      ‖odeResidual example1RHS (example1TanhCandidate c) s‖ ≤
        smoothResidualBound (odeResidual example1RHS (example1TanhCandidate c)) μ s :=
    fun s _ => norm_le_smoothResidualBound _ μ s
  have ht_mem : t ∈ timeInterval ⊤ := mem_timeInterval_iff.mpr ⟨ht, WithTop.coe_lt_top t⟩
  exact ⟨thm_core_result example1_isLipschitzRHS example1_isODESolution hsmooth hδ_cont hδ_le
      t ht_mem,
    example1_improved_bound hsmooth hδ_cont hδ_le t ht⟩

/-! ### Example 2: 4D Nonlinear Inverted Pendulum on a Cart (`§V-B`, `eq::ODE_inv_pendulum`) -/

/-- Physical parameters of the inverted pendulum on a cart (`HilU22.tex:523,543`):
cart/pendulum mass $m > 0$, center-of-mass distance $a > 0$, moment of inertia $J > 0$,
gravitational acceleration $\mathsf{g} > 0$, and friction coefficient $d > 0$. -/
structure InvertedPendulumParams where
  /-- Mass $m$ of the pendulum/cart system. -/
  m : ℝ
  /-- Distance $a$ from the pivot to the center of mass. -/
  a : ℝ
  /-- Mass moment of inertia $J$. -/
  J : ℝ
  /-- Gravitational acceleration $\mathsf{g}$. -/
  g : ℝ
  /-- Damping / friction coefficient $d$. -/
  d : ℝ
  hm : 0 < m
  ha : 0 < a
  hJ : 0 < J
  hg : 0 < g
  hd : 0 < d

/-- Exact physical parameter values used in Section V-B of Hillebrecht & Unger
(`HilU22.tex:523,543`): $m = 0.3553\,\mathrm{kg}$, $a = 0.42\,\mathrm{m}$,
$J = 0.0361\,\mathrm{kg}/\mathrm{m}^2$, $\mathsf{g} = 9.81\,\mathrm{m}/\mathrm{s}^2$,
$d = 0.005\,\mathrm{Nms}$. -/
def paperPendulumParams : InvertedPendulumParams :=
  ⟨0.3553, 0.42, 0.0361, 9.81, 0.005,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Effective inertia denominator $J + m a^2$ in `eq::ODE_inv_pendulum`. -/
def pendulumDenom (p : InvertedPendulumParams) : ℝ := p.J + p.m * p.a ^ 2

theorem pendulumDenom_def (p : InvertedPendulumParams) :
    pendulumDenom p = p.J + p.m * p.a ^ 2 := by simp [pendulumDenom]

/-- The denominator $J + m a^2$ is strictly positive. -/
theorem pendulumDenom_pos (p : InvertedPendulumParams) : 0 < pendulumDenom p := by
  rw [pendulumDenom_def]; linarith [p.hJ, mul_nonneg p.hm.le (sq_nonneg p.a)]

/-- Right-hand side of the 4D inverted pendulum ODE `eq::ODE_inv_pendulum` on state
$x = (\phi, \dot{\phi}, s, \dot{s})^\top \in \mathbb{R}^4$ with constant cart acceleration $u$. -/
noncomputable def pendulumRHS (p : InvertedPendulumParams) (u : ℝ) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => match i with
    | 0 => x 1
    | 1 => (p.m * p.g * p.a * Real.sin (x 0) - p.d * x 1 + p.m * p.a * Real.cos (x 0) * u) /
        pendulumDenom p
    | 2 => x 3
    | 3 => u

@[simp]
theorem pendulumRHS_apply_zero (p : InvertedPendulumParams) (u t : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : pendulumRHS p u t x 0 = x 1 := by simp [pendulumRHS]

@[simp]
theorem pendulumRHS_apply_one (p : InvertedPendulumParams) (u t : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    pendulumRHS p u t x 1 =
      (p.m * p.g * p.a * Real.sin (x 0) - p.d * x 1 + p.m * p.a * Real.cos (x 0) * u) /
        pendulumDenom p := by simp [pendulumRHS]

@[simp]
theorem pendulumRHS_apply_two (p : InvertedPendulumParams) (u t : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : pendulumRHS p u t x 2 = x 3 := by simp [pendulumRHS]

@[simp]
theorem pendulumRHS_apply_three (p : InvertedPendulumParams) (u t : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : pendulumRHS p u t x 3 = u := by simp [pendulumRHS]

/-- Explicit global spatial Lipschitz constant
$L(u) = 1 + \frac{m a (\mathsf{g} + |u|) + d}{J + m a^2}$ for the inverted pendulum ODE. -/
noncomputable def pendulumLipschitzConst (p : InvertedPendulumParams) (u : ℝ) : ℝ :=
  1 + (p.m * p.a * (p.g + |u|) + p.d) / pendulumDenom p

theorem pendulumLipschitzConst_def (p : InvertedPendulumParams) (u : ℝ) :
    pendulumLipschitzConst p u =
      1 + (p.m * p.a * (p.g + |u|) + p.d) / pendulumDenom p := by simp [pendulumLipschitzConst]

/-- The global Lipschitz constant $L(u)$ of the inverted pendulum ODE is strictly positive. -/
theorem pendulumLipschitzConst_pos (p : InvertedPendulumParams) (u : ℝ) :
    0 < pendulumLipschitzConst p u := by
  rw [pendulumLipschitzConst_def]
  have hnum : 0 ≤ p.m * p.a * (p.g + |u|) + p.d :=
    add_nonneg (mul_nonneg (mul_nonneg p.hm.le p.ha.le) (add_nonneg p.hg.le (abs_nonneg u)))
      p.hd.le
  linarith [div_nonneg hnum (pendulumDenom_pos p).le]

/-- For every fixed control $u \in \mathbb{R}$ and time $t \in \mathbb{R}$, the inverted pendulum
vector field $x \mapsto f(t, x)$ is $C^\infty$ on $\mathbb{R}^4$. -/
theorem pendulumRHS_contDiff (p : InvertedPendulumParams) (u t : ℝ) :
    ContDiff ℝ ⊤ (pendulumRHS p u t) := by
  let g : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ := fun x i => match i with
    | 0 => x 1
    | 1 => (p.m * p.g * p.a * Real.sin (x 0) - p.d * x 1 + p.m * p.a * Real.cos (x 0) * u) /
        pendulumDenom p
    | 2 => x 3
    | 3 => u
  rw [show pendulumRHS p u t = toLpCLM 4 ∘ g from by ext x i; fin_cases i <;> simp [g, toLpCLM]]
  refine (toLpCLM 4).contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (coordCLM 1).contDiff
  · exact (((contDiff_const.mul (Real.contDiff_sin.comp (coordCLM 0).contDiff)).sub
      (contDiff_const.mul (coordCLM 1).contDiff)).add
      ((contDiff_const.mul (Real.contDiff_cos.comp (coordCLM 0).contDiff)).mul
        contDiff_const)).div_const _
  · exact (coordCLM 3).contDiff
  · exact contDiff_const

private lemma abs_pendulum_component_one_sub_le (p : InvertedPendulumParams) (u : ℝ)
    (x y : EuclideanSpace ℝ (Fin 4)) :
    |pendulumRHS p u 0 x 1 - pendulumRHS p u 0 y 1| ≤
      ((p.m * p.a * (p.g + |u|) + p.d) / pendulumDenom p) * ‖x - y‖ := by
  have hD : 0 < pendulumDenom p := pendulumDenom_pos p
  have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
  have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
  have hx0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) (0 : Fin 4)
  have hx1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) (1 : Fin 4)
  have ht1 : |p.m * p.g * p.a * (Real.sin (x 0) - Real.sin (y 0))| ≤
      p.m * p.g * p.a * ‖x - y‖ := by
    rw [abs_mul, abs_of_pos (mul_pos (mul_pos p.hm p.hg) p.ha)]
    exact mul_le_mul_of_nonneg_left (hsin.trans hx0) (mul_pos (mul_pos p.hm p.hg) p.ha).le
  have ht2 : |p.d * (x 1 - y 1)| ≤ p.d * ‖x - y‖ := by
    rw [abs_mul, abs_of_pos p.hd]; exact mul_le_mul_of_nonneg_left hx1 p.hd.le
  have ht3 : |p.m * p.a * u * (Real.cos (x 0) - Real.cos (y 0))| ≤
      p.m * p.a * |u| * ‖x - y‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos p.hm, abs_of_pos p.ha]
    exact mul_le_mul_of_nonneg_left (hcos.trans hx0)
      (mul_nonneg (mul_nonneg p.hm.le p.ha.le) (abs_nonneg u))
  have hnum_bound :
      |(p.m * p.g * p.a * Real.sin (x 0) - p.d * x 1 + p.m * p.a * Real.cos (x 0) * u) -
        (p.m * p.g * p.a * Real.sin (y 0) - p.d * y 1 + p.m * p.a * Real.cos (y 0) * u)| ≤
      (p.m * p.a * (p.g + |u|) + p.d) * ‖x - y‖ := by
    set t1 := p.m * p.g * p.a * (Real.sin (x 0) - Real.sin (y 0))
    set t2 := p.d * (x 1 - y 1)
    set t3 := p.m * p.a * u * (Real.cos (x 0) - Real.cos (y 0))
    have heq : (p.m * p.g * p.a * Real.sin (x 0) - p.d * x 1 + p.m * p.a * Real.cos (x 0) * u) -
        (p.m * p.g * p.a * Real.sin (y 0) - p.d * y 1 + p.m * p.a * Real.cos (y 0) * u) =
        (t1 - t2) + t3 := by dsimp [t1, t2, t3]; ring
    rw [heq]
    have htri : |(t1 - t2) + t3| ≤ |t1| + |t2| + |t3| :=
      (abs_add_le (t1 - t2) t3).trans (add_le_add (abs_sub t1 t2) le_rfl)
    linarith [show (p.m * p.a * (p.g + |u|) + p.d) * ‖x - y‖ =
      p.m * p.g * p.a * ‖x - y‖ + p.d * ‖x - y‖ + p.m * p.a * |u| * ‖x - y‖ by ring]
  simp only [pendulumRHS_apply_one, ← sub_div, abs_div, abs_of_pos hD]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum_bound hD.le

/-- The 4D inverted pendulum right-hand side satisfies the standing global spatial Lipschitz
condition on every time interval $\mathbb{T} = [0, t_{\mathrm{f}})$ with Lipschitz constant
$L(u) = 1 + \frac{m a (\mathsf{g} + |u|) + d}{J + m a^2}$. -/
theorem pendulumRHS_isLipschitzRHS (p : InvertedPendulumParams) (u : ℝ) (tf : WithTop ℝ) :
    IsLipschitzRHS tf (pendulumRHS p u) (pendulumLipschitzConst p u) := by
  rw [isLipschitzRHS_def]
  refine ⟨pendulumLipschitzConst_pos p u,
    ((pendulumRHS_contDiff p u 0).continuous.comp continuous_snd).continuousOn, ?_⟩
  intro t _ x y
  change ‖pendulumRHS p u 0 x - pendulumRHS p u 0 y‖ ≤ pendulumLipschitzConst p u * ‖x - y‖
  set d := pendulumRHS p u 0 x - pendulumRHS p u 0 y
  set K := (p.m * p.a * (p.g + |u|) + p.d) / pendulumDenom p
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg p.hm.le p.ha.le)
      (add_nonneg p.hg.le (abs_nonneg u))) p.hd.le) (pendulumDenom_pos p).le
  have hd1 : |d 1| ≤ K * ‖x - y‖ := abs_pendulum_component_one_sub_le p u x y
  have hd1_sq : (d 1) ^ 2 ≤ K ^ 2 * ‖x - y‖ ^ 2 := by
    calc (d 1) ^ 2 = |d 1| ^ 2 := (sq_abs _).symm
      _ ≤ (K * ‖x - y‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (d 1)]) hd1
      _ = K ^ 2 * ‖x - y‖ ^ 2 := by ring
  have hnorm_d : ‖d‖ ^ 2 = (x 1 - y 1) ^ 2 + (d 1) ^ 2 + (x 3 - y 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [d, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hnorm_xy : ‖x - y‖ ^ 2 =
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hsq_le : ‖d‖ ^ 2 ≤ ((1 + K) * ‖x - y‖) ^ 2 := by
    have h13 : (x 1 - y 1) ^ 2 + (x 3 - y 3) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 2 - y 2)]
    have hK_sq : 1 + K ^ 2 ≤ (1 + K) ^ 2 := by nlinarith
    calc ‖d‖ ^ 2 = ((x 1 - y 1) ^ 2 + (x 3 - y 3) ^ 2) + (d 1) ^ 2 := by linarith
      _ ≤ ‖x - y‖ ^ 2 + K ^ 2 * ‖x - y‖ ^ 2 := add_le_add h13 hd1_sq
      _ = (1 + K ^ 2) * ‖x - y‖ ^ 2 := by ring
      _ ≤ (1 + K) ^ 2 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right hK_sq (sq_nonneg _)
      _ = ((1 + K) * ‖x - y‖) ^ 2 := by ring
  have hle : ‖d‖ ≤ (1 + K) * ‖x - y‖ := by
    nlinarith [norm_nonneg d, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + K) (norm_nonneg (x - y))]
  simpa [pendulumLipschitzConst_def, K] using hle

/-- Certified a posteriori error bound (`thm::core_result`) for the 4D inverted pendulum
on a cart (`eq::ODE_inv_pendulum`) with constant control input $u$ on $\mathbb{T}$. -/
theorem pendulum_a_posteriori_bound (p : InvertedPendulumParams) (u : ℝ) {tf : WithTop ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} {x xhat : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ → ℝ}
    (hx : IsODESolution tf (pendulumRHS p u) x₀ x)
    (hxhat : IsSmoothCandidate tf xhat)
    (hδ_cont : ContinuousOn δ (timeInterval tf))
    (hδ : ∀ s ∈ timeInterval tf, ‖odeResidual (pendulumRHS p u) xhat s‖ ≤ δ s) :
    ∀ t ∈ timeInterval tf,
      ‖predictionError x xhat t‖ ≤
        Real.exp (pendulumLipschitzConst p u * t) * ‖x₀ - xhat 0‖ +
          errorIntegral (pendulumLipschitzConst p u) δ t :=
  thm_core_result (pendulumRHS_isLipschitzRHS p u tf) hx hxhat hδ_cont hδ

/-- Certified composite trapezoidal quadrature error bound (`lemma::trpz_rule`) for the 4D
inverted pendulum on a cart (`eq::ODE_inv_pendulum`). -/
theorem pendulum_trpz_bound (p : InvertedPendulumParams) (u : ℝ) {tf : WithTop ℝ}
    {K t : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)} {x xhat : ℝ → EuclideanSpace ℝ (Fin 4)}
    {δ : ℝ → ℝ} {n : ℕ}
    (hx : IsODESolution tf (pendulumRHS p u) x₀ x)
    (hxhat : IsSmoothCandidate tf xhat)
    (hδ : ContDiffOn ℝ 3 δ (timeInterval tf))
    (hδ_bound : ∀ s ∈ timeInterval tf, ‖odeResidual (pendulumRHS p u) xhat s‖ ≤ δ s)
    (hK : ∀ s ∈ timeInterval tf,
      ‖iteratedDerivWithin 2 (fun v => Real.exp (-pendulumLipschitzConst p u * v) * δ v)
        (timeInterval tf) s‖ ≤ K)
    (ht : t ∈ timeInterval tf) (hn : 0 < n) :
    ‖xhat t - x t‖ ≤
      Real.exp (pendulumLipschitzConst p u * t) * ‖x₀ - xhat 0‖ +
        trapezoidalErrorApprox (pendulumLipschitzConst p u) δ n t +
        trapezoidalIntegrationError (pendulumLipschitzConst p u) K n t :=
  lemma_trpz_rule (pendulumRHS_isLipschitzRHS p u tf) hx hxhat hδ hδ_bound hK ht hn

/-! ### Compiling counterexamples for source statement discrepancies -/

/-- Counterexample to the sign of the residual forcing term in `HilU22.tex:254,260`
(`eq::ode_errorDynamics`): for $n = 1$, $A = 0$, $x(t) \equiv 0$, and $\hat{x}(t) = t$, we have
$e(t) = x(t) - \hat{x}(t) = -t$ and $\mathcal{R}_{\hat{\varphi}}(t) = 1$, so
$\dot{e}(t) = -1 = A e(t) - \mathcal{R}_{\hat{\varphi}}(t) \neq A e(t) +
\mathcal{R}_{\hat{\varphi}}(t) = 1$. -/
theorem errata_linear_error_dynamics_sign :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ y => (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    let xhat : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => t • e₁
    deriv (predictionError x xhat) 0 =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (predictionError x xhat 0) - odeResidual f xhat 0 ∧
      deriv (predictionError x xhat) 0 ≠
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (predictionError x xhat 0) +
          odeResidual f xhat 0 := by
  intro A f x e₁ xhat
  have hx : IsODESolution ⊤ f 0 x := by
    rw [isODESolution_def]
    refine ⟨rfl, fun _ _ => differentiableAt_const 0, ?_, fun t _ => ?_⟩
    · exact (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 1)))).congr fun t _ => by simp [x]
    · simp [x, f, A]
  have hderiv_xhat : ∀ t : ℝ, HasDerivAt xhat e₁ t := fun t => by
    simpa [xhat] using (hasDerivAt_id t).smul_const e₁
  have hxhat : IsSmoothCandidate ⊤ xhat := by
    rw [isSmoothCandidate_def]
    refine ⟨fun t _ => (hderiv_xhat t).differentiableAt, ?_⟩
    exact continuousOn_const.congr fun t _ => (hderiv_xhat t).deriv
  have hdyn := linear_error_dynamics A hx hxhat
  rw [isODESolution_def] at hdyn
  have h0 : (0 : ℝ) ∈ timeInterval ⊤ := by simp
  have heq : deriv (predictionError x xhat) 0 =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (predictionError x xhat 0) - odeResidual f xhat 0 :=
    hdyn.2.2.2 0 h0
  have hres : odeResidual f xhat 0 = e₁ := by
    rw [odeResidual_apply, (hderiv_xhat 0).deriv]
    simp [f, A, xhat]
  refine ⟨heq, fun hplus => ?_⟩
  have hsub :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) (predictionError x xhat 0) + odeResidual f xhat 0) -
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) (predictionError x xhat 0) -
          odeResidual f xhat 0) = 0 := by
    rw [← hplus, ← heq, sub_self]
  have halg :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) (predictionError x xhat 0) + odeResidual f xhat 0) -
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) (predictionError x xhat 0) -
          odeResidual f xhat 0) = (2 : ℝ) • odeResidual f xhat 0 := by
    rw [two_smul]
    abel
  rw [halg, hres] at hsub
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hsub
  simp [e₁] at hcomp

/-- Counterexample showing that a non-normal diagonalizable matrix can exhibit transient growth
$\|\exp(tA)\|_2 > \mathrm{e}^{t \alpha(A)}$ (`HilU22.tex:272-276`, `eq::spectral_abscissa`): for
$A = \begin{pmatrix} 0 & 2 \\ 0 & -1 \end{pmatrix}$ (which is diagonalizable with eigenvalues
$0$ and $-1$, hence spectral abscissa $\alpha(A) = 0$), at $t = 1$ we have
$\|\exp(1 \cdot A)\|_2 > 1 = 1 \cdot \mathrm{e}^{0 \cdot 1}$. -/
theorem errata_nonnormal_diagonalizable_transient_growth :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j => if i = 0 ∧ j = 1 then (2 : ℝ) else if i = 1 ∧ j = 1 then -1 else 0
    A.spectralAbscissa = 0 ∧
      1 * Real.exp (A.spectralAbscissa * 1) < ‖NormedSpace.exp ((1 : ℝ) • A)‖ := by
  intro A
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  have hspec : A.spectralAbscissa = 0 := by
    rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly]
    have hchar :
        A.charpoly = (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C (-1)) := by
      rw [Matrix.charpoly_fin_two]
      simp [A, Matrix.trace, Matrix.det_fin_two]
      ring
    have hset :
        Complex.re '' {z : ℂ | Polynomial.aeval z A.charpoly = 0} = {0, -1} := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, hchar, map_mul, map_sub, Polynomial.aeval_X,
        map_zero, map_neg, map_one, sub_zero, mul_eq_zero, sub_eq_zero,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz | hz, rfl⟩
        · left; simp [hz]
        · right; simp [hz]
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨-1, Or.inr rfl, rfl⟩
    rw [hset]
    apply le_antisymm
    · refine csSup_le (by simp) ?_
      rintro x (rfl | rfl) <;> norm_num
    · exact le_csSup ⟨0, by rintro x (rfl | rfl) <;> norm_num⟩ (by simp)
  refine ⟨hspec, ?_⟩
  rw [hspec, zero_mul, Real.exp_zero, mul_one, one_smul]
  let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    { val := Matrix.of fun i j => if i = 0 ∧ j = 1 then (-2 : ℝ) else if i = j then 1 else 0
      inv := Matrix.of fun i j => if i = 0 ∧ j = 1 then (2 : ℝ) else if i = j then 1 else 0
      val_inv := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  let d : Fin 2 → ℝ := fun i => if i = 0 then 0 else -1
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hA_eq : A = (P : Matrix (Fin 2) (Fin 2) ℝ) * D * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, P, D, d, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]
  have hexp_A : NormedSpace.exp A =
      (P : Matrix (Fin 2) (Fin 2) ℝ) * NormedSpace.exp D *
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hA_eq, NormedSpace.exp_units_conj]
  have hexp_D : NormedSpace.exp D = Matrix.diagonal (fun i => Real.exp (d i)) := by
    rw [Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Real.exp_eq_exp_ℝ]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i => if i = 0 then (0 : ℝ) else 1)
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Fin.sum_univ_two]
  have hAv_sq : 1 < ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A)) v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM, hexp_A, hexp_D, v,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, P, Matrix.diagonal, d,
      Real.norm_eq_abs, sq_abs, ↓reduceIte, one_ne_zero]
    norm_num
    have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    nlinarith
  have hAv_gt : 1 < ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A)) v‖ := by
    nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A)) v)]
  have hop : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A)) v‖ ≤
      ‖NormedSpace.exp A‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ _
  rw [hv_norm, mul_one] at hop
  linarith

/-- Counterexample showing that the unsquared $\mu$ in `HilU22.tex:462` (`eq::smoothening`) fails
to upper-bound $|\mathcal{R}(t)|$ when $\mu < 0$ (unlike $\sqrt{\|\mathcal{R}(t)\|^2 + \mu^2}$ in
`eq::delta_construction`, `HilU22.tex:313`): for residual magnitude $r = 1$ and $\mu = -1/2$,
$\sqrt{r^2 + \mu} = \sqrt{1/2} < 1 = r$, whereas $\sqrt{r^2 + \mu^2} = \sqrt{5}/2 > 1$. -/
theorem errata_unsquared_mu_smoothening :
    let r : ℝ := 1
    let μ : ℝ := -1 / 2
    Real.sqrt (r ^ 2 + μ) < |r| ∧ |r| ≤ Real.sqrt (r ^ 2 + μ ^ 2) := by
  intro r μ
  constructor
  · have h1 : Real.sqrt (r ^ 2 + μ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num [r, μ]
    simpa [r] using h1
  · have h2 : (1 : ℝ) ≤ Real.sqrt (r ^ 2 + μ ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num [r, μ])]
      norm_num [r, μ]
    simpa [r] using h2

end Papers.arxiv_2203_17055
