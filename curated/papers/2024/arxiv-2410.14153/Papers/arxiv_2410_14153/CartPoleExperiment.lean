module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Dusit Niyato,
   Daniel Quevedo, Branka Vucetic, Yonghui Li, "Wireless Human-Machine Collaboration in Industry
   5.0", arXiv:2410.14153 (v1), https://arxiv.org/abs/2410.14153. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_14153.Defs

/-!
# Proof of Concept Experiment: Wireless Collaborative Cart-Pole System

Formalization of Section IV of Pang et al.: cart-pole physical constants, coupled nonlinear
dynamics, unique acceleration solutions, weight disturbance dynamics, human and machine control
policies, exact Euler feedback linearization (plus refutation of the line-621 prose typo),
collaborative performance cost, non-Lyapunov thresholded cost, and quantized human Markov model.

## Main declarations

* `cartPoleMp`, `cartPoleMc`, `cartPoleGravity`, `cartPoleLp`, `cartPoleInertia`,
  `cartPoleDampingC`, `cartPoleDampingB`, `cartPoleTs`, `cartPoleEta`, `cartPoleInitState`.
* `cartPoleRotationalEq`, `cartPoleHorizontalEq`, `cartPoleGamma`, `cartPoleGamma₀`,
  `cartPoleGamma_pos`, `cartPoleDdotTheta`, `cartPoleDdotX`, `cartPole_accel_eqs_iff`.
* `cartPoleWeightNext`, `cartPoleHumanPolicy`, `cartPoleWeightNext_of_human_closed`,
  `cartPoleNextState`, `cartPoleMachinePolicy`, `cartPole_euler_angle_decay`,
  `cartPole_euler_prose_typo_ne`.
* `cartPolePerfMatrix`, `cartPolePerfCost_eq`, `cartPoleThresholdCost`,
  `not_isLyapunovLike_cartPoleThresholdCost`.
* `cartPoleHumanLags`, `cartPoleHumanMatrix`, `cartPoleHumanStationary`,
  `cartPole_whmc_stability_criteria_lt_one`, `cartPole_humanOnly_stability_criteria_gt_one`.

## Source correspondence

* `Human_Machine_Collaboration.tex` (`arXiv:2410.14153v1`), Section IV-A, Section IV-B
  (Definition 2), and Section IV-C (`\label{eq:DefinedV}`,
  estimated quantized Markov chain).

## Formalization notes

* Line 621 writes $\dot{\theta}(t+1) = (\dot{\theta}(t) + T_s \ddot{\theta}(t)) T_s$ with an
  extra factor of $T_s$, under which `\label{eq:ExpControl}` fails $\theta(t+1) = \eta\theta(t)$
  (`cartPole_euler_prose_typo_ne`), whereas $\dot{\theta}(t+1) = \dot{\theta}(t) +
  T_s\ddot{\theta}(t)$ satisfies $\theta(t+1) = \eta\theta(t)$ (`cartPole_euler_angle_decay`).
* Lines 675–680 report $(0.3723, 0.6277)$ for the stationary distribution of $\mathbf{M}$, a
  four-decimal rounding of $(4404 / 11828, 7424 / 11828)$.
-/

public section

namespace Papers.arxiv_2410_14153

open ProbabilityTheory Matrix

/-! ### Physical Parameters and Initial State (Section IV-A) -/

section Parameters

/-- Pendulum pole mass $M_p = 2\,\mathrm{kg}$. -/
def cartPoleMp : ℝ := 2
lemma cartPoleMp_def : cartPoleMp = 2 := by rfl
/-- Strict positivity of the cart-pole pendulum mass `cartPoleMp`. -/
lemma cartPoleMp_pos : 0 < cartPoleMp := by rw [cartPoleMp_def]; norm_num

/-- Cart mass $M_c = 10\,\mathrm{kg}$. -/
def cartPoleMc : ℝ := 10
lemma cartPoleMc_def : cartPoleMc = 10 := by rfl

/-- Gravitational acceleration $g = 9.8\,\mathrm{m/s}^2$. -/
def cartPoleGravity : ℝ := 9.8
lemma cartPoleGravity_def : cartPoleGravity = 9.8 := by rfl

/-- Pendulum pole length $L_p = 6\,\mathrm{m}$. -/
def cartPoleLp : ℝ := 6
lemma cartPoleLp_def : cartPoleLp = 6 := by rfl
/-- Strict positivity of the cart-pole pendulum length `cartPoleLp`. -/
lemma cartPoleLp_pos : 0 < cartPoleLp := by rw [cartPoleLp_def]; norm_num

/-- Point-mass moment of inertia $I = M_p L_p^2 / 4$ about the center of the pole. -/
noncomputable def cartPoleInertia (Mp Lp : ℝ) : ℝ := Mp * Lp ^ 2 / 4
lemma cartPoleInertia_def : cartPoleInertia = fun Mp Lp ↦ Mp * Lp ^ 2 / 4 := by rfl

@[simp, grind =]
lemma cartPoleInertia_apply (Mp Lp : ℝ) : cartPoleInertia Mp Lp = Mp * Lp ^ 2 / 4 := by rfl

/-- Strict positivity of `cartPoleInertia Mp Lp` for positive `Mp` and `Lp`. -/
lemma cartPoleInertia_pos {Mp Lp : ℝ} (hMp : 0 < Mp) (hLp : 0 < Lp) :
    0 < cartPoleInertia Mp Lp := by rw [cartPoleInertia_apply]; positivity

/-- Pendulum rotational damping coefficient $c = 0.1$. -/
def cartPoleDampingC : ℝ := 0.1
lemma cartPoleDampingC_def : cartPoleDampingC = 0.1 := by rfl

/-- Cart translational damping coefficient $b = 0.1$. -/
def cartPoleDampingB : ℝ := 0.1
lemma cartPoleDampingB_def : cartPoleDampingB = 0.1 := by rfl

/-- Sampling period $T_s = 0.05\,\mathrm{s}$. -/
def cartPoleTs : ℝ := 0.05
lemma cartPoleTs_def : cartPoleTs = 0.05 := by rfl
lemma cartPoleTs_ne_zero : cartPoleTs ≠ 0 := by rw [cartPoleTs_def]; norm_num

/-- Target angle decay factor $\eta = 0.7 \in (0, 1)$. -/
def cartPoleEta : ℝ := 0.7
lemma cartPoleEta_def : cartPoleEta = 0.7 := by rfl

/-- Initial state $\mathbf{x}(0) = (0, 0, \pi/6, 0, 5)^\top \in \mathbb{R}^5$. -/
noncomputable def cartPoleInitState : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![0, 0, Real.pi / 6, 0, 5]
lemma cartPoleInitState_def :
    cartPoleInitState = WithLp.toLp 2 ![0, 0, Real.pi / 6, 0, 5] := by rfl

@[simp, grind =]
lemma cartPoleInitState_apply (i : Fin 5) :
    cartPoleInitState i = (![0, 0, Real.pi / 6, 0, 5] : Fin 5 → ℝ) i := by rfl

end Parameters

/-! ### Coupled Nonlinear Cart-Pole Dynamics (Equation 28) -/

section PlantDynamics

/-- Rotational dynamics (pendulum equation) in `\label{eq:plantDynamics}`. -/
def cartPoleRotationalEq (Mp g Lp I c θ dθ ddθ ddx : ℝ) : Prop :=
  2 * Mp * g * Lp * Real.sin θ =
    (2 * I + Mp * Lp ^ 2) * ddθ + Mp * Lp * Real.cos θ * ddx + 2 * c * dθ
lemma cartPoleRotationalEq_iff (Mp g Lp I c θ dθ ddθ ddx : ℝ) :
    cartPoleRotationalEq Mp g Lp I c θ dθ ddθ ddx ↔
      2 * Mp * g * Lp * Real.sin θ =
        (2 * I + Mp * Lp ^ 2) * ddθ + Mp * Lp * Real.cos θ * ddx + 2 * c * dθ := by rfl

/-- Horizontal force balance (cart equation) in `\label{eq:plantDynamics}`. -/
def cartPoleHorizontalEq (Mp Mc Lp b mc θ dx dθ ddθ ddx uM : ℝ) : Prop :=
  Mp * Lp * Real.sin θ * dθ ^ 2 =
    (Mc + Mp + mc) * ddx + b * dx + Mp * Lp * Real.cos θ * ddθ - uM
lemma cartPoleHorizontalEq_iff (Mp Mc Lp b mc θ dx dθ ddθ ddx uM : ℝ) :
    cartPoleHorizontalEq Mp Mc Lp b mc θ dx dθ ddθ ddx uM ↔
      Mp * Lp * Real.sin θ * dθ ^ 2 =
        (Mc + Mp + mc) * ddx + b * dx + Mp * Lp * Real.cos θ * ddθ - uM := by rfl

/-- Coupled inertia determinant
$\Gamma = (M_c + M_p + m_c)(2I + M_p L_p^2) - (M_p L_p \cos\theta)^2$. -/
noncomputable def cartPoleGamma (Mp Mc Lp I mc θ : ℝ) : ℝ :=
  (Mc + Mp + mc) * (2 * I + Mp * Lp ^ 2) - (Mp * Lp * Real.cos θ) ^ 2
lemma cartPoleGamma_def (Mp Mc Lp I mc θ : ℝ) :
    cartPoleGamma Mp Mc Lp I mc θ =
      (Mc + Mp + mc) * (2 * I + Mp * Lp ^ 2) - (Mp * Lp * Real.cos θ) ^ 2 := by rfl

/-- Nominal coupled inertia determinant $\Gamma_0$ at $m_c = 0$. -/
noncomputable def cartPoleGamma₀ (Mp Mc Lp I θ : ℝ) : ℝ := cartPoleGamma Mp Mc Lp I 0 θ
lemma cartPoleGamma₀_def (Mp Mc Lp I θ : ℝ) :
    cartPoleGamma₀ Mp Mc Lp I θ = cartPoleGamma Mp Mc Lp I 0 θ := by rfl

@[simp, grind =]
lemma cartPoleGamma₀_apply (Mp Mc Lp I θ : ℝ) :
    cartPoleGamma₀ Mp Mc Lp I θ =
      (Mc + Mp) * (2 * I + Mp * Lp ^ 2) - (Mp * Lp * Real.cos θ) ^ 2 := by
  simp [cartPoleGamma₀_def, cartPoleGamma_def]

/-- Sum-of-squares decomposition of `cartPoleGamma` via $\sin^2\theta + \cos^2\theta = 1$. -/
lemma cartPoleGamma_eq (Mp Mc Lp I mc θ : ℝ) :
    cartPoleGamma Mp Mc Lp I mc θ =
      (Mc + mc) * (2 * I + Mp * Lp ^ 2) + 2 * Mp * I + (Mp * Lp * Real.sin θ) ^ 2 := by
  have htrig : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
  rw [cartPoleGamma_def, mul_pow, mul_pow, htrig]; ring

/-- Strict positivity of `cartPoleGamma` when $M_p > 0$, $M_c \ge 0$, $m_c \ge 0$, and $I > 0$. -/
theorem cartPoleGamma_pos {Mp Mc Lp I mc θ : ℝ}
    (hMp : 0 < Mp) (hMc : 0 ≤ Mc) (hmc : 0 ≤ mc) (hI : 0 < I) :
    0 < cartPoleGamma Mp Mc Lp I mc θ := by
  rw [cartPoleGamma_eq]; positivity

/-- Strict positivity of `cartPoleGamma` instantiated at `cartPoleInertia Mp Lp`. -/
theorem cartPoleGamma_pos_of_inertia {Mp Mc Lp mc θ : ℝ}
    (hMp : 0 < Mp) (hMc : 0 ≤ Mc) (hmc : 0 ≤ mc) (hLp : 0 < Lp) :
    0 < cartPoleGamma Mp Mc Lp (cartPoleInertia Mp Lp) mc θ :=
  cartPoleGamma_pos hMp hMc hmc (cartPoleInertia_pos hMp hLp)

/-- Strict positivity of nominal `cartPoleGamma₀` instantiated at `cartPoleInertia Mp Lp`. -/
theorem cartPoleGamma₀_pos_of_inertia {Mp Mc Lp θ : ℝ}
    (hMp : 0 < Mp) (hMc : 0 ≤ Mc) (hLp : 0 < Lp) :
    0 < cartPoleGamma₀ Mp Mc Lp (cartPoleInertia Mp Lp) θ :=
  cartPoleGamma_pos_of_inertia hMp hMc le_rfl hLp

/-- Closed-form angular acceleration $\ddot{\theta}$ from `\label{eq:plantDynamics}`. -/
noncomputable def cartPoleDdotTheta (Mp Mc g Lp I c b mc θ dx dθ uM : ℝ) : ℝ :=
  ((Mc + Mp + mc) * (2 * Mp * g * Lp * Real.sin θ - 2 * c * dθ) -
    Mp * Lp * Real.cos θ * (uM - b * dx + Mp * Lp * Real.sin θ * dθ ^ 2)) /
    cartPoleGamma Mp Mc Lp I mc θ
lemma cartPoleDdotTheta_def (Mp Mc g Lp I c b mc θ dx dθ uM : ℝ) :
    cartPoleDdotTheta Mp Mc g Lp I c b mc θ dx dθ uM =
      ((Mc + Mp + mc) * (2 * Mp * g * Lp * Real.sin θ - 2 * c * dθ) -
        Mp * Lp * Real.cos θ * (uM - b * dx + Mp * Lp * Real.sin θ * dθ ^ 2)) /
        cartPoleGamma Mp Mc Lp I mc θ := by rfl

/-- Closed-form cart acceleration $\ddot{x}$ from `\label{eq:plantDynamics}`. -/
noncomputable def cartPoleDdotX (Mp Mc g Lp I c b mc θ dx dθ uM : ℝ) : ℝ :=
  ((2 * I + Mp * Lp ^ 2) * (uM - b * dx + Mp * Lp * Real.sin θ * dθ ^ 2) -
    Mp * Lp * Real.cos θ * (2 * Mp * g * Lp * Real.sin θ - 2 * c * dθ)) /
    cartPoleGamma Mp Mc Lp I mc θ
lemma cartPoleDdotX_def (Mp Mc g Lp I c b mc θ dx dθ uM : ℝ) :
    cartPoleDdotX Mp Mc g Lp I c b mc θ dx dθ uM =
      ((2 * I + Mp * Lp ^ 2) * (uM - b * dx + Mp * Lp * Real.sin θ * dθ ^ 2) -
        Mp * Lp * Real.cos θ * (2 * Mp * g * Lp * Real.sin θ - 2 * c * dθ)) /
        cartPoleGamma Mp Mc Lp I mc θ := by rfl

/-- When `cartPoleGamma Mp Mc Lp I mc θ ≠ 0`, the coupled cart-pole dynamics hold iff
$(\ddot{\theta}, \ddot{x})$ equals `(cartPoleDdotTheta ..., cartPoleDdotX ...)`. -/
theorem cartPole_accel_eqs_iff {Mp Mc g Lp I c b mc θ dx dθ ddθ ddx uM : ℝ}
    (hΓ : cartPoleGamma Mp Mc Lp I mc θ ≠ 0) :
    (cartPoleRotationalEq Mp g Lp I c θ dθ ddθ ddx ∧
      cartPoleHorizontalEq Mp Mc Lp b mc θ dx dθ ddθ ddx uM) ↔
      (ddθ = cartPoleDdotTheta Mp Mc g Lp I c b mc θ dx dθ uM ∧
        ddx = cartPoleDdotX Mp Mc g Lp I c b mc θ dx dθ uM) := by
  constructor
  · rintro ⟨hRot, hHor⟩
    rw [cartPoleRotationalEq_iff] at hRot; rw [cartPoleHorizontalEq_iff] at hHor
    constructor
    · rw [cartPoleDdotTheta_def, eq_div_iff hΓ, cartPoleGamma_def]
      linear_combination -(Mc + Mp + mc) * hRot + (Mp * Lp * Real.cos θ) * hHor
    · rw [cartPoleDdotX_def, eq_div_iff hΓ, cartPoleGamma_def]
      linear_combination -(2 * I + Mp * Lp ^ 2) * hHor + (Mp * Lp * Real.cos θ) * hRot
  · rintro ⟨rfl, rfl⟩
    rw [cartPoleRotationalEq_iff, cartPoleHorizontalEq_iff,
      cartPoleDdotTheta_def, cartPoleDdotX_def]
    constructor <;> · field_simp [hΓ]; rw [cartPoleGamma_def]; ring

end PlantDynamics

/-! ### Weight Disturbance Update and Plant Transition (Equation 29) -/

section WeightAndTransition

/-- Unknown cart weight update `\label{eq:NoiseUpdate}`. -/
noncomputable def cartPoleWeightNext (mc uH w : ℝ) : ℝ :=
  if mc ≠ 0 then mc + uH else mc + w
lemma cartPoleWeightNext_def (mc uH w : ℝ) :
    cartPoleWeightNext mc uH w = if mc ≠ 0 then mc + uH else mc + w := by rfl

lemma cartPoleWeightNext_of_ne_zero {mc : ℝ} (hmc : mc ≠ 0) (uH w : ℝ) :
    cartPoleWeightNext mc uH w = mc + uH := by simp [cartPoleWeightNext_def, hmc]

@[simp, grind =]
lemma cartPoleWeightNext_zero (uH w : ℝ) : cartPoleWeightNext 0 uH w = w := by
  simp [cartPoleWeightNext_def]

/-- Human weight-removal control policy $f_H(\mathbf{x}(t)) = -m_c(t)$. -/
def cartPoleHumanPolicy (x : EuclideanSpace ℝ (Fin 5)) : ℝ := -(x 4)
lemma cartPoleHumanPolicy_def :
    cartPoleHumanPolicy = fun x : EuclideanSpace ℝ (Fin 5) ↦ -(x 4) := by rfl

@[simp, grind =]
lemma cartPoleHumanPolicy_apply (x : EuclideanSpace ℝ (Fin 5)) :
    cartPoleHumanPolicy x = -(x 4) := by rfl

/-- Applying $u_H = -m_c$ when $m_c \neq 0$ eliminates the weight disturbance on the next step. -/
theorem cartPoleWeightNext_of_human_closed {mc uH w : ℝ}
    (hmc : mc ≠ 0) (huH : uH = -mc) :
    cartPoleWeightNext mc uH w = 0 := by
  rw [cartPoleWeightNext_of_ne_zero hmc, huH, add_neg_cancel]

/-- Single-step semi-implicit Euler discretized plant map matching `plantTrajectory`. -/
noncomputable def cartPoleNextState (Mp Mc g Lp I c b Ts : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (uH uM w : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  let ddθ := cartPoleDdotTheta Mp Mc g Lp I c b (x 4) (x 2) (x 1) (x 3) uM
  let ddx := cartPoleDdotX Mp Mc g Lp I c b (x 4) (x 2) (x 1) (x 3) uM
  let dx_next := x 1 + Ts * ddx
  let dθ_next := x 3 + Ts * ddθ
  WithLp.toLp 2
    ![dx_next * Ts + x 0, dx_next, dθ_next * Ts + x 2, dθ_next,
      cartPoleWeightNext (x 4) uH w]
lemma cartPoleNextState_def (Mp Mc g Lp I c b Ts : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (uH uM w : ℝ) :
    cartPoleNextState Mp Mc g Lp I c b Ts x uH uM w =
      let ddθ := cartPoleDdotTheta Mp Mc g Lp I c b (x 4) (x 2) (x 1) (x 3) uM
      let ddx := cartPoleDdotX Mp Mc g Lp I c b (x 4) (x 2) (x 1) (x 3) uM
      WithLp.toLp 2
        ![(x 1 + Ts * ddx) * Ts + x 0, x 1 + Ts * ddx,
          (x 3 + Ts * ddθ) * Ts + x 2, x 3 + Ts * ddθ,
          cartPoleWeightNext (x 4) uH w] := by rfl

@[simp, grind =]
lemma cartPoleNextState_two (Mp Mc g Lp I c b Ts : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (uH uM w : ℝ) :
    cartPoleNextState Mp Mc g Lp I c b Ts x uH uM w 2 =
      (x 3 + Ts * cartPoleDdotTheta Mp Mc g Lp I c b (x 4) (x 2) (x 1) (x 3) uM) * Ts +
        x 2 := by rfl

@[simp, grind =]
lemma cartPoleNextState_four (Mp Mc g Lp I c b Ts : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (uH uM w : ℝ) :
    cartPoleNextState Mp Mc g Lp I c b Ts x uH uM w 4 =
      cartPoleWeightNext (x 4) uH w := by rfl

end WeightAndTransition

/-! ### Machine Inverse-Dynamics Control Policy and Euler Linearization (Equation 31) -/

section MachinePolicy

/-- Machine inverse-dynamics control policy $f_M(\mathbf{x})$ in `\label{eq:ExpControl}`
designed assuming $m_c = 0$ to achieve $\theta(t+1) = \eta \theta(t)$. -/
noncomputable def cartPoleMachinePolicy (Mp Mc g Lp I c b Ts η : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  2 * Mp * g * Lp * Real.sin (x 2) * (Mc + Mp) / (Mp * Lp * Real.cos (x 2)) -
    2 * c * x 3 * (Mc + Mp) / (Mp * Lp * Real.cos (x 2)) +
    b * x 1 - Mp * Lp * x 3 ^ 2 * Real.sin (x 2) -
    (η - 1) * x 2 * cartPoleGamma₀ Mp Mc Lp I (x 2) / (Ts ^ 2 * Mp * Lp * Real.cos (x 2)) +
    x 3 * cartPoleGamma₀ Mp Mc Lp I (x 2) / (Ts * Mp * Lp * Real.cos (x 2))
lemma cartPoleMachinePolicy_def (Mp Mc g Lp I c b Ts η : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    cartPoleMachinePolicy Mp Mc g Lp I c b Ts η x =
      2 * Mp * g * Lp * Real.sin (x 2) * (Mc + Mp) / (Mp * Lp * Real.cos (x 2)) -
        2 * c * x 3 * (Mc + Mp) / (Mp * Lp * Real.cos (x 2)) +
        b * x 1 - Mp * Lp * x 3 ^ 2 * Real.sin (x 2) -
        (η - 1) * x 2 * cartPoleGamma₀ Mp Mc Lp I (x 2) / (Ts ^ 2 * Mp * Lp * Real.cos (x 2)) +
        x 3 * cartPoleGamma₀ Mp Mc Lp I (x 2) / (Ts * Mp * Lp * Real.cos (x 2)) := by rfl

/-- Closed-form angular acceleration induced by `cartPoleMachinePolicy` when $m_c = 0$. -/
theorem cartPoleDdotTheta_machinePolicy {Mp Mc g Lp I c b Ts η : ℝ}
    {x : EuclideanSpace ℝ (Fin 5)}
    (hΓ : cartPoleGamma₀ Mp Mc Lp I (x 2) ≠ 0)
    (hMp : Mp ≠ 0) (hLp : Lp ≠ 0) (hTs : Ts ≠ 0) (hcos : Real.cos (x 2) ≠ 0) :
    cartPoleDdotTheta Mp Mc g Lp I c b 0 (x 2) (x 1) (x 3)
        (cartPoleMachinePolicy Mp Mc g Lp I c b Ts η x) =
      (η - 1) * x 2 / Ts ^ 2 - x 3 / Ts := by
  have hΓ' : cartPoleGamma Mp Mc Lp I 0 (x 2) ≠ 0 := by rwa [← cartPoleGamma₀_def]
  rw [cartPoleDdotTheta_def, cartPoleMachinePolicy_def, cartPoleGamma₀_def]
  field_simp [hΓ', hMp, hLp, hTs, hcos]; ring

/-- Exact Euler feedback-linearization theorem: with $m_c = 0$ and the consistent Euler update
$\dot{\theta}_{\text{next}} = \dot{\theta} + T_s \ddot{\theta}$,
$\theta_{\text{next}} = \dot{\theta}_{\text{next}} T_s + \theta$, the machine policy
`\label{eq:ExpControl}` achieves $\theta_{\text{next}} = \eta \theta$ identically. -/
theorem cartPole_euler_angle_decay {Mp Mc g Lp I c b Ts η mc : ℝ}
    {x : EuclideanSpace ℝ (Fin 5)}
    (hΓ : cartPoleGamma₀ Mp Mc Lp I (x 2) ≠ 0)
    (hMp : Mp ≠ 0) (hLp : Lp ≠ 0) (hTs : Ts ≠ 0) (hcos : Real.cos (x 2) ≠ 0)
    (hmc : mc = 0) :
    let ddθ := cartPoleDdotTheta Mp Mc g Lp I c b mc (x 2) (x 1) (x 3)
      (cartPoleMachinePolicy Mp Mc g Lp I c b Ts η x)
    let dθ_next := x 3 + Ts * ddθ
    let θ_next := dθ_next * Ts + x 2
    θ_next = η * x 2 := by
  subst hmc; dsimp only
  rw [cartPoleDdotTheta_machinePolicy hΓ hMp hLp hTs hcos]
  field_simp [hTs]; ring

/-- When $m_c = 0$, evaluating `cartPoleNextState` under `cartPoleMachinePolicy` produces
$\theta_{\mathrm{next}} = \eta \theta$. -/
theorem cartPoleNextState_angle_of_machine {Mp Mc g Lp I c b Ts η : ℝ}
    {x : EuclideanSpace ℝ (Fin 5)} {uH w : ℝ}
    (hΓ : cartPoleGamma₀ Mp Mc Lp I (x 2) ≠ 0)
    (hMp : Mp ≠ 0) (hLp : Lp ≠ 0) (hTs : Ts ≠ 0) (hcos : Real.cos (x 2) ≠ 0)
    (hx4 : x 4 = 0) :
    cartPoleNextState Mp Mc g Lp I c b Ts x uH
        (cartPoleMachinePolicy Mp Mc g Lp I c b Ts η x) w 2 =
      η * x 2 := by
  rw [cartPoleNextState_two]
  exact cartPole_euler_angle_decay hΓ hMp hLp hTs hcos hx4

/-- Closed-loop `plantTrajectory` connection when the machine loop is closed and
`traj t 4 = 0`. -/
theorem cartPole_plantTrajectory_angle_of_closed {Mp Mc g Lp I c b Ts η : ℝ}
    {traj : ℕ → EuclideanSpace ℝ (Fin 5)} {x₀ : EuclideanSpace ℝ (Fin 5)}
    {uH w : ℕ → ℝ} {ζSC ζCA : ℕ → Bool} {t : ℕ}
    (htraj : traj = plantTrajectory (cartPoleNextState Mp Mc g Lp I c b Ts) x₀ uH
      (machineControlInput (cartPoleMachinePolicy Mp Mc g Lp I c b Ts η) traj ζSC ζCA) w)
    (hSC : ζSC t = true) (hCA : ζCA t = true)
    (hΓ : cartPoleGamma₀ Mp Mc Lp I (traj t 2) ≠ 0)
    (hMp : Mp ≠ 0) (hLp : Lp ≠ 0) (hTs : Ts ≠ 0) (hcos : Real.cos (traj t 2) ≠ 0)
    (hmc : traj t 4 = 0) :
    traj (t + 1) 2 = η * traj t 2 := by
  conv_lhs => rw [htraj, plantTrajectory_succ]
  rw [← htraj, machineControlInput_of_closed _ _ hSC hCA]
  exact cartPoleNextState_angle_of_machine hΓ hMp hLp hTs hcos hmc

/-- Refutation of the line-621 prose typo: under
$\dot{\theta}_{\mathrm{next}} = (\dot{\theta} + T_s \ddot{\theta}) T_s$ at $(0, 0, \pi/6, 0, 0)$
with $T_s = 0.05$ and $\eta = 0.7$, $\theta_{\mathrm{next}} \neq \eta \theta$. -/
theorem cartPole_euler_prose_typo_ne :
    let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, Real.pi / 6, 0, 0]
    let ddθ := cartPoleDdotTheta cartPoleMp cartPoleMc cartPoleGravity cartPoleLp
      (cartPoleInertia cartPoleMp cartPoleLp) cartPoleDampingC cartPoleDampingB 0
      (x 2) (x 1) (x 3)
      (cartPoleMachinePolicy cartPoleMp cartPoleMc cartPoleGravity cartPoleLp
        (cartPoleInertia cartPoleMp cartPoleLp) cartPoleDampingC cartPoleDampingB
        cartPoleTs cartPoleEta x)
    let dθ_next := (x 3 + cartPoleTs * ddθ) * cartPoleTs
    let θ_next := dθ_next * cartPoleTs + x 2
    θ_next ≠ cartPoleEta * x 2 := by
  intro x ddθ dθ_next θ_next
  have hx2 : x 2 = Real.pi / 6 := rfl
  have hx3 : x 3 = 0 := rfl
  have hcos : Real.cos (x 2) ≠ 0 := by rw [hx2, Real.cos_pi_div_six]; positivity
  have hMc : 0 ≤ cartPoleMc := by rw [cartPoleMc_def]; norm_num
  have hΓ :
      cartPoleGamma₀ cartPoleMp cartPoleMc cartPoleLp
        (cartPoleInertia cartPoleMp cartPoleLp) (x 2) ≠ 0 :=
    (cartPoleGamma₀_pos_of_inertia cartPoleMp_pos hMc cartPoleLp_pos).ne'
  have hddθ : ddθ = (cartPoleEta - 1) * x 2 / cartPoleTs ^ 2 - x 3 / cartPoleTs :=
    cartPoleDdotTheta_machinePolicy hΓ cartPoleMp_pos.ne' cartPoleLp_pos.ne'
      cartPoleTs_ne_zero hcos
  have hθ : θ_next = ((cartPoleEta - 1) * cartPoleTs + 1) * (Real.pi / 6) := by
    dsimp only [θ_next, dθ_next]
    rw [hddθ, hx3, hx2]
    have hTs : cartPoleTs ≠ 0 := cartPoleTs_ne_zero
    field_simp [hTs]; ring
  rw [hθ, hx2, cartPoleEta_def, cartPoleTs_def]
  intro hEq
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

end MachinePolicy

/-! ### Collaborative Performance and Thresholded Cost (Sections IV-B and IV-C) -/

section PerformanceAndThreshold

/-- Diagonal state-penalty matrix $\mathbf{P} = \mathrm{diag}(0, 0, 1, 0, 0)$ for $\theta$. -/
def cartPolePerfMatrix : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![0, 0, 1, 0, 0]
lemma cartPolePerfMatrix_def :
    cartPolePerfMatrix = Matrix.diagonal ![0, 0, 1, 0, 0] := by rfl

/-- Collaborative control performance cost `controlPerformanceCost cartPolePerfMatrix x` equals
$\theta^2 = (x_2)^2$. -/
theorem cartPolePerfCost_eq (x : EuclideanSpace ℝ (Fin 5)) :
    controlPerformanceCost cartPolePerfMatrix x = (x 2) ^ 2 := by
  rw [cartPolePerfMatrix_def, controlPerformanceCost_diagonal, Fin.sum_univ_five]; norm_num

/-- Thresholded evaluation cost `\label{eq:DefinedV}`:
$V(\theta) = |\theta|$ for $|\theta| \ge 0.05$, and $0$ otherwise. -/
noncomputable def cartPoleThresholdCost (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  if 0.05 ≤ |x 2| then |x 2| else 0
lemma cartPoleThresholdCost_def :
    cartPoleThresholdCost = fun x : EuclideanSpace ℝ (Fin 5) ↦
      if 0.05 ≤ |x 2| then |x 2| else 0 := by rfl

@[simp, grind =]
lemma cartPoleThresholdCost_apply (x : EuclideanSpace ℝ (Fin 5)) :
    cartPoleThresholdCost x = if 0.05 ≤ |x 2| then |x 2| else 0 := by rfl

/-- `cartPoleThresholdCost` is not `IsLyapunovLike`: at $\mathbf{x} = (0, 0, 0.01, 0, 0) \neq 0$,
`cartPoleThresholdCost x = 0`, violating strict positivity away from the origin. -/
theorem not_isLyapunovLike_cartPoleThresholdCost :
    ¬ IsLyapunovLike cartPoleThresholdCost := by
  intro hLyap
  let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 0.01, 0, 0]
  have hx2 : x 2 = 0.01 := rfl
  have hx_ne : x ≠ 0 := by
    intro h0
    have h2 : x 2 = (0 : EuclideanSpace ℝ (Fin 5)) 2 := by rw [h0]
    simp only [hx2, PiLp.zero_apply] at h2; linarith
  have hpos : 0 < cartPoleThresholdCost x := hLyap.pos_of_ne_zero x hx_ne
  have hval : cartPoleThresholdCost x = 0 := by rw [cartPoleThresholdCost_apply, hx2]; norm_num
  linarith

end PerformanceAndThreshold

/-! ### Quantized Human Markov Lag Model (Section IV-C) -/

section HumanMarkovModel

/-- Quantized two-state human control lag steps $\{3, 7\}$ ($0.15\,\mathrm{s}$ and
$0.35\,\mathrm{s}$ at $T_s = 0.05\,\mathrm{s}$). -/
def cartPoleHumanLags : Fin 2 → ℕ := fun i ↦ if i = 0 then 3 else 7
lemma cartPoleHumanLags_def :
    cartPoleHumanLags = fun i : Fin 2 ↦ if i = 0 then 3 else 7 := by rfl

@[simp, grind =]
lemma cartPoleHumanLags_apply (i : Fin 2) :
    cartPoleHumanLags i = if i = 0 then 3 else 7 := by rfl

/-- Physical quantized human control lag durations $0.15\,\mathrm{s}$ and $0.35\,\mathrm{s}$ at
sampling period $T_s = 0.05\,\mathrm{s}$. -/
lemma cartPoleHumanLags_times :
    (cartPoleHumanLags 0 : ℝ) * cartPoleTs = 0.15 ∧
      (cartPoleHumanLags 1 : ℝ) * cartPoleTs = 0.35 := by
  simp only [cartPoleHumanLags_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  rw [cartPoleTs_def]; constructor <;> norm_num

/-- Estimated two-state human lag transition matrix from Section IV-C. -/
def cartPoleHumanMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0.2576 | 0, 1 => 0.7424 | 1, 0 => 0.4404 | 1, 1 => 0.5596
lemma cartPoleHumanMatrix_def :
    cartPoleHumanMatrix =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (0.2576 : ℝ) | 0, 1 => 0.7424 | 1, 0 => 0.4404 | 1, 1 => 0.5596 := by rfl

@[simp, grind =]
lemma cartPoleHumanMatrix_apply (i j : Fin 2) :
    cartPoleHumanMatrix i j =
      match i, j with
      | 0, 0 => (0.2576 : ℝ) | 0, 1 => 0.7424 | 1, 0 => 0.4404 | 1, 1 => 0.5596 := by rfl

/-- Exact stationary distribution $(4404/11828, 7424/11828)$ of `cartPoleHumanMatrix`. -/
noncomputable def cartPoleHumanStationary : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 4404 / 11828 else 7424 / 11828
lemma cartPoleHumanStationary_def :
    cartPoleHumanStationary =
      fun i : Fin 2 ↦ if i = 0 then (4404 / 11828 : ℝ) else 7424 / 11828 := by rfl

@[simp, grind =]
lemma cartPoleHumanStationary_apply (i : Fin 2) :
    cartPoleHumanStationary i = if i = 0 then 4404 / 11828 else 7424 / 11828 := by rfl

/-- `cartPoleHumanMatrix` is row-stochastic (`ProbabilityTheory.IsStochasticMatrix`). -/
theorem cartPoleHumanMatrix_isStochasticMatrix :
    IsStochasticMatrix cartPoleHumanMatrix := by
  rw [isStochasticMatrix_iff]
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- `cartPoleHumanStationary` is a probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem cartPoleHumanStationary_isProbDist : IsProbDist cartPoleHumanStationary := by
  rw [isProbDist_iff]
  constructor
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

/-- `cartPoleHumanStationary` is a stationary distribution for `cartPoleHumanMatrix`. -/
theorem cartPoleHumanStationary_isStationaryMeasure :
    IsStationaryMeasure cartPoleHumanMatrix cartPoleHumanStationary := by
  rw [isStationaryMeasure_iff]
  ext j; fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two]

/-- `cartPoleHumanStationary` is the unique stationary probability distribution of
`cartPoleHumanMatrix`. -/
theorem cartPoleHumanStationary_unique {π : Fin 2 → ℝ}
    (hDist : IsProbDist π) (hStat : IsStationaryMeasure cartPoleHumanMatrix π) :
    π = cartPoleHumanStationary := by
  have hsum : π 0 + π 1 = 1 := by
    have hs := hDist.sum_eq_one; rwa [Fin.sum_univ_two] at hs
  have hstat0 : (π ᵥ* cartPoleHumanMatrix) 0 = π 0 := congr_fun hStat 0
  simp only [vecMul, dotProduct, Fin.sum_univ_two, cartPoleHumanMatrix_apply] at hstat0
  have hπ0 : π 0 = 4404 / 11828 := by linarith
  have hπ1 : π 1 = 7424 / 11828 := by linarith
  ext i
  fin_cases i
  · simpa using hπ0
  · simpa using hπ1

/-- `cartPoleHumanStationary` matches $(0.3723, 0.6277)$ within $10^{-4}$. -/
theorem cartPoleHumanStationary_approx :
    |cartPoleHumanStationary 0 - 0.3723| < 1e-4 ∧
      |cartPoleHumanStationary 1 - 0.6277| < 1e-4 := by
  simp only [cartPoleHumanStationary_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  norm_num

/-- Section IV-C.3 (`\label{CaseStudy:StabilityCheck}`, lines 682--685): for the cart-pole WHMC
parameters ($\alpha_{HM} = 0.5271$, $\alpha_H = 1.0196$, $\alpha_M = 0.7949$, $\alpha = 1.0134$)
and $0 \le \bar{p}_M \le 0.93$, both the corrected `(l - 1)`-exponent and Eq. (20) `l`-exponent
stability criteria are strictly less than `1` for any cycle-length PMF `z`. -/
theorem cartPole_whmc_stability_criteria_lt_one {pBarM : ℝ} (hp0 : 0 ≤ pBarM)
    (hp_hi : pBarM ≤ 93 / 100) {z : ℕ → ℝ} (hz_nn : ∀ l, 0 ≤ z l) (hz_sum : HasSum z 1) :
    humanStepFactor 0.5271 1.0196 pBarM *
        (∑' l : ℕ, (machineStepFactor 0.7949 1.0134 pBarM) ^ (l - 1) * z l) < 1 ∧
      (∑' l : ℕ, (machineStepFactor 0.7949 1.0134 pBarM) ^ l * z l) *
        humanStepFactor 0.5271 1.0196 pBarM < 1 := by
  let Ω := machineStepFactor 0.7949 1.0134 pBarM
  let Λ := humanStepFactor 0.5271 1.0196 pBarM
  have hΩ0 : 0 ≤ Ω := by dsimp [Ω]; rw [machineStepFactor_def]; linarith
  have hΩ1 : Ω ≤ 1 := by dsimp [Ω]; rw [machineStepFactor_def]; linarith
  have hΛ0 : 0 ≤ Λ := by dsimp [Λ]; rw [humanStepFactor_def]; linarith
  have hΛ1 : Λ < 1 := by dsimp [Λ]; rw [humanStepFactor_def]; linarith
  have htsum_le (e : ℕ → ℕ) : (∑' l : ℕ, Ω ^ e l * z l) ≤ 1 := by
    have hle (l : ℕ) : Ω ^ e l * z l ≤ z l :=
      mul_le_of_le_one_left (hz_nn l) (pow_le_one₀ hΩ0 hΩ1)
    have hs : Summable (fun l : ℕ ↦ Ω ^ e l * z l) :=
      Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (pow_nonneg hΩ0 _) (hz_nn l)) hle hz_sum.summable
    exact (hs.tsum_le_tsum hle hz_sum.summable).trans_eq hz_sum.tsum_eq
  refine ⟨?_, ?_⟩
  · have h1 : Λ * (∑' l : ℕ, Ω ^ (l - 1) * z l) ≤ Λ * 1 :=
      mul_le_mul_of_nonneg_left (htsum_le (· - 1)) hΛ0
    dsimp [Ω, Λ] at h1 hΛ1; linarith
  · have h2 : (∑' l : ℕ, Ω ^ l * z l) * Λ ≤ 1 * Λ :=
      mul_le_mul_of_nonneg_right (htsum_le id) hΛ0
    dsimp [Ω, Λ] at h2 hΛ1; linarith

/-- Section IV-C.3 (`\label{CaseStudy:StabilityCheck}`, lines 682--685): under human-only control
($\bar{p}_M = 1$, so $\Omega = \alpha = 1.0134$ and $\Lambda = \alpha_H = 1.0196$), both the
corrected `(l - 1)`-exponent and Eq. (20) `l`-exponent stability criteria exceed `1` for any
cycle-length PMF `z` supported on `l ≥ 3`. -/
theorem cartPole_humanOnly_stability_criteria_gt_one {z : ℕ → ℝ} (hz_nn : ∀ l, 0 ≤ z l)
    (hz_sum : HasSum z 1) (hz_supp : ∀ l < 3, z l = 0)
    (hsum_l : Summable (fun l : ℕ ↦ (1.0134 : ℝ) ^ l * z l)) :
    1 < (1.0196 : ℝ) * (∑' l : ℕ, (1.0134 : ℝ) ^ (l - 1) * z l) ∧
      1 < (1.0196 : ℝ) * (∑' l : ℕ, (1.0134 : ℝ) ^ l * z l) := by
  let c : ℝ := 1.0134
  have hc1 : (1 : ℝ) ≤ c := by norm_num [c]
  have hle1 (l : ℕ) : z l ≤ c ^ (l - 1) * z l := by
    by_cases hl : l < 3
    · rw [hz_supp l hl, mul_zero]
    · exact le_mul_of_one_le_left (hz_nn l) (one_le_pow₀ hc1)
  have hle2 (l : ℕ) : c ^ (l - 1) * z l ≤ c ^ l * z l :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (Nat.sub_le l 1)) (hz_nn l)
  have hsum_l1 : Summable (fun l : ℕ ↦ c ^ (l - 1) * z l) :=
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (pow_nonneg (by norm_num [c]) _) (hz_nn l))
      hle2 hsum_l
  have h1 : 1 ≤ ∑' l : ℕ, c ^ (l - 1) * z l :=
    hz_sum.tsum_eq ▸ hz_sum.summable.tsum_le_tsum hle1 hsum_l1
  have h2 : ∑' l : ℕ, c ^ (l - 1) * z l ≤ ∑' l : ℕ, c ^ l * z l :=
    hsum_l1.tsum_le_tsum hle2 hsum_l
  exact ⟨by dsimp [c] at h1; linarith, by dsimp [c] at h1 h2; linarith⟩

end HumanMarkovModel

end Papers.arxiv_2410_14153
