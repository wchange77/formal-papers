module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunmei Chen, Chi Ding, Xiaojing Ye,
   "Transferable Optimization Network for Cross-Domain Image Reconstruction", arXiv:2603.07831
   (v1), https://arxiv.org/abs/2603.07831. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07831.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified ELDA Algorithm, Line Search, and Fixed-`ε` Convergence (`arXiv:2603.07831v1`)

Formalization of Section `4.1` (`\label{subsec:elda}`) and Lemma `4.5` (`\label{lemma2}`) of
Yunmei Chen, Chi Ding, and Xiaojing Ye, *Transferable Optimization Network for Cross-Domain Image
Reconstruction* (`arXiv:2603.07831v1`), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Subproblems `(4.7)`–`(4.11)` & `u`/`v` conditions**: `eldaBeta`, `eldaUpdateZ`, `eldaUpdateU`,
  `uSubproblemObj`, `isMinOn_uSubproblemObj_iff`, `uCond1`, `uCond2`, `uCond`,
  `norm_grad_sq_le_of_uCond`, `vSubproblemObj`, `isMinOn_vSubproblemObj_iff`, `vCond`.
* **Line search & Eq. `(4.13)` (`\label{eq:lmax}`)**: `exists_lineSearch_vCond`,
  `vLineSearchCount`, `vLineSearchCount_spec`, `lmaxFormula`, `lemma2_lineSearch_bound`,
  `lemma2_lineSearch_bound_of_ge`, `lemma2_stepsize_lower_bound`, `lemma2_vBranch_grad_sq_le`,
  `not_le_lmaxFormula_of_small_step`.
* **Algorithm `1` (`\label{alg:elda}`) & Figure `1` (`\label{fig:flowchart}`)**: `eldaStep`,
  `eldaSeq`, `eldaSeq_snd_eq_of_sigma_zero`, `eldaSeq_snd_pos`, `eldaSeq_snd_antitone`.
* **Fixed-`ε` convergence & Eq. `(4.14)` (`\label{mink}`)**: `repairedConst`, `literalConst`,
  `lemma2_oneStep_decay`, `lemma2_sum_grad_sq_le`, `lemma2_grad_tendsto_zero`,
  `lemma2_min_iter_bound`, `lemma2_min_iter_bound_of_ge`, `not_lemma2_min_iter_bound_of_small_step`.

## Source correspondence & formalization notes

Eqs. `(4.7)`–`(4.11)` (`\label{eq:elda-subproblems}`–`\label{eq:v-condition}`) correspond to
`uSubproblemObj`, `eldaBeta`, `eldaUpdateZ`, `eldaUpdateU`, `uCond`, `vSubproblemObj`, and `vCond`;
Algorithm `1` and Figure `1` to `eldaStep` and `eldaSeq`; Eq. `(4.13)` (`\label{eq:lmax}`) to
`lmaxFormula`, `lemma2_lineSearch_bound`, `lemma2_lineSearch_bound_of_ge`, and
`not_le_lmaxFormula_of_small_step`; Eqs. `(4.23)`–`(4.26)` (`\label{phi-decay}`–`\label{add-e-2}`)
to `repairedConst`, `literalConst`, `lemma2_oneStep_decay`, and `lemma2_sum_grad_sq_le`; and
Eq. `(4.14)` (`\label{mink}`) to `lemma2_min_iter_bound`, `lemma2_min_iter_bound_of_ge`, and
`not_lemma2_min_iter_bound_of_small_step`. Because `lmaxFormula` is negative when
`ᾱ (L_ε/2 + η_3/ε) < ρ`, `vLineSearchCount ≤ max 0 ℓ_max` and the `v`-stepsize lower bound is
`min ᾱ (ρ / (L_ε/2 + η_3/ε))`, giving `repairedConst` in general and `literalConst` under
`ρ / (L_ε/2 + η_3/ε) ≤ ᾱ`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_07831

/-! ### 1. Subproblems and `u`/`v` Acceptance Conditions -/

section Subproblems

/-- Combined proximal step size $\beta_t := \frac{\alpha_t \gamma_t}{\alpha_t + \gamma_t}$. -/
def eldaBeta (α_t γ_t : ℝ) : ℝ := α_t * γ_t / (α_t + γ_t)

/-- Definitional unfolding of `eldaBeta`. -/
theorem eldaBeta_def (α_t γ_t : ℝ) :
    eldaBeta α_t γ_t = α_t * γ_t / (α_t + γ_t) := by unfold eldaBeta; rfl

/-- Evaluation formula for `eldaBeta`. -/
@[simp, grind =] theorem eldaBeta_apply (α_t γ_t : ℝ) :
    eldaBeta α_t γ_t = α_t * γ_t / (α_t + γ_t) := by unfold eldaBeta; rfl

section NormedConditions

variable {H : Type*} [NormedAddCommGroup H]

/-- First acceptance criterion for the $\mathbf{u}$-candidate, requiring
$\|\nabla \phi_\varepsilon(\mathbf{x})\| \le \eta_1^{-1} \|\mathbf{u} - \mathbf{x}\|$. -/
def uCond1 (grad_phi : H → H) (η₁ : ℝ) (x u : H) : Prop := ‖grad_phi x‖ ≤ η₁⁻¹ * ‖u - x‖

/-- Definitional unfolding of `uCond1`. -/
theorem uCond1_def (grad_phi : H → H) (η₁ : ℝ) (x u : H) :
    uCond1 grad_phi η₁ x u = (‖grad_phi x‖ ≤ η₁⁻¹ * ‖u - x‖) := by unfold uCond1; rfl

/-- Characterization of `uCond1`. -/
@[simp, grind =] theorem uCond1_iff {grad_phi : H → H} {η₁ : ℝ} {x u : H} :
    uCond1 grad_phi η₁ x u ↔ ‖grad_phi x‖ ≤ η₁⁻¹ * ‖u - x‖ := by unfold uCond1; rfl

/-- Second acceptance criterion for the $\mathbf{u}$-candidate, requiring sufficient decrease
$\phi_\varepsilon(\mathbf{u}) - \phi_\varepsilon(\mathbf{x}) \le
-\frac{\eta_2}{2}\|\mathbf{u} - \mathbf{x}\|^2$. -/
def uCond2 (phi : H → ℝ) (η₂ : ℝ) (x u : H) : Prop :=
  phi u - phi x ≤ -(η₂ / 2) * ‖u - x‖ ^ 2

/-- Definitional unfolding of `uCond2`. -/
theorem uCond2_def (phi : H → ℝ) (η₂ : ℝ) (x u : H) :
    uCond2 phi η₂ x u = (phi u - phi x ≤ -(η₂ / 2) * ‖u - x‖ ^ 2) := by unfold uCond2; rfl

/-- Characterization of `uCond2`. -/
@[simp, grind =] theorem uCond2_iff {phi : H → ℝ} {η₂ : ℝ} {x u : H} :
    uCond2 phi η₂ x u ↔ phi u - phi x ≤ -(η₂ / 2) * ‖u - x‖ ^ 2 := by unfold uCond2; rfl

/-- Joint acceptance condition for the $\mathbf{u}$-branch combining `uCond1` and `uCond2`. -/
def uCond (phi : H → ℝ) (grad_phi : H → H) (η₁ η₂ : ℝ) (x u : H) : Prop :=
  uCond1 grad_phi η₁ x u ∧ uCond2 phi η₂ x u

/-- Definitional unfolding of `uCond`. -/
theorem uCond_def (phi : H → ℝ) (grad_phi : H → H) (η₁ η₂ : ℝ) (x u : H) :
    uCond phi grad_phi η₁ η₂ x u = (uCond1 grad_phi η₁ x u ∧ uCond2 phi η₂ x u) := by
  unfold uCond; rfl

/-- Characterization of `uCond`. -/
@[simp, grind =] theorem uCond_iff {phi : H → ℝ} {grad_phi : H → H} {η₁ η₂ : ℝ} {x u : H} :
    uCond phi grad_phi η₁ η₂ x u ↔
      ‖grad_phi x‖ ≤ η₁⁻¹ * ‖u - x‖ ∧ phi u - phi x ≤ -(η₂ / 2) * ‖u - x‖ ^ 2 := by
  unfold uCond uCond1 uCond2; rfl

/-- Gradient-norm decay bound implied by `uCond`. -/
theorem norm_grad_sq_le_of_uCond {phi : H → ℝ} {grad_phi : H → H} {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) {x u : H} (hu : uCond phi grad_phi η₁ η₂ x u) :
    ‖grad_phi x‖ ^ 2 ≤ (2 / (η₁ ^ 2 * η₂)) * (phi x - phi u) := by
  rw [uCond_iff] at hu
  have h1' : η₁ * ‖grad_phi x‖ ≤ ‖u - x‖ := by
    simpa [mul_assoc, hη₁.ne'] using mul_le_mul_of_nonneg_left hu.1 hη₁.le
  have hsq : η₁ ^ 2 * ‖grad_phi x‖ ^ 2 ≤ ‖u - x‖ ^ 2 := by
    have hp := mul_le_mul h1' h1' (mul_nonneg hη₁.le (norm_nonneg _)) (norm_nonneg _)
    nlinarith
  have hcomb : (η₁ ^ 2 * η₂ / 2) * ‖grad_phi x‖ ^ 2 ≤ phi x - phi u :=
    calc (η₁ ^ 2 * η₂ / 2) * ‖grad_phi x‖ ^ 2 = (η₂ / 2) * (η₁ ^ 2 * ‖grad_phi x‖ ^ 2) := by ring
      _ ≤ (η₂ / 2) * ‖u - x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ phi x - phi u := by linarith [hu.2]
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 / (η₁ ^ 2 * η₂))
  rw [show (2 / (η₁ ^ 2 * η₂)) * ((η₁ ^ 2 * η₂ / 2) * ‖grad_phi x‖ ^ 2) = ‖grad_phi x‖ ^ 2 by
    field_simp [hη₁.ne', hη₂.ne']] at hmul
  exact hmul

/-- Line-search sufficient decrease condition for the $\mathbf{v}$-candidate:
$\phi_\varepsilon(\mathbf{v}) - \phi_\varepsilon(\mathbf{x}) \le
-\frac{\eta_3}{\varepsilon}\|\mathbf{v} - \mathbf{x}\|^2$. -/
def vCond (phi : H → ℝ) (η₃ ε : ℝ) (x v : H) : Prop :=
  phi v - phi x ≤ -(η₃ / ε) * ‖v - x‖ ^ 2

/-- Definitional unfolding of `vCond`. -/
theorem vCond_def (phi : H → ℝ) (η₃ ε : ℝ) (x v : H) :
    vCond phi η₃ ε x v = (phi v - phi x ≤ -(η₃ / ε) * ‖v - x‖ ^ 2) := by unfold vCond; rfl

/-- Characterization of `vCond`. -/
@[simp, grind =] theorem vCond_iff {phi : H → ℝ} {η₃ ε : ℝ} {x v : H} :
    vCond phi η₃ ε x v ↔ phi v - phi x ≤ -(η₃ / ε) * ‖v - x‖ ^ 2 := by unfold vCond; rfl

end NormedConditions

section InnerSubproblems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Intermediate gradient step
$\mathbf{z}_{t+1} = \mathbf{x}_t - \alpha_t \nabla f(\mathbf{x}_t)$. -/
def eldaUpdateZ (grad_f : H → H) (α_t : ℝ) (x : H) : H := x - α_t • grad_f x

/-- Definitional unfolding of `eldaUpdateZ`. -/
theorem eldaUpdateZ_def (grad_f : H → H) (α_t : ℝ) (x : H) :
    eldaUpdateZ grad_f α_t x = x - α_t • grad_f x := by unfold eldaUpdateZ; rfl

/-- Evaluation formula for `eldaUpdateZ`. -/
@[simp, grind =] theorem eldaUpdateZ_apply (grad_f : H → H) (α_t : ℝ) (x : H) :
    eldaUpdateZ grad_f α_t x = x - α_t • grad_f x := by unfold eldaUpdateZ; rfl

/-- Full $\mathbf{u}$-module update
$\mathbf{u}_{t+1} = \mathbf{z}_{t+1} - \beta_t \nabla r_{\varepsilon_t}(\mathbf{z}_{t+1})$. -/
def eldaUpdateU (grad_f grad_r_eps : H → H) (α_t γ_t : ℝ) (x : H) : H :=
  let z := eldaUpdateZ grad_f α_t x
  z - eldaBeta α_t γ_t • grad_r_eps z

/-- Definitional unfolding of `eldaUpdateU`. -/
theorem eldaUpdateU_def (grad_f grad_r_eps : H → H) (α_t γ_t : ℝ) (x : H) :
    eldaUpdateU grad_f grad_r_eps α_t γ_t x =
      eldaUpdateZ grad_f α_t x -
        eldaBeta α_t γ_t • grad_r_eps (eldaUpdateZ grad_f α_t x) := by unfold eldaUpdateU; rfl

/-- Evaluation formula for `eldaUpdateU`. -/
@[simp, grind =] theorem eldaUpdateU_apply (grad_f grad_r_eps : H → H) (α_t γ_t : ℝ) (x : H) :
    eldaUpdateU grad_f grad_r_eps α_t γ_t x =
      (x - α_t • grad_f x) -
        (α_t * γ_t / (α_t + γ_t)) • grad_r_eps (x - α_t • grad_f x) := by
  unfold eldaUpdateU eldaUpdateZ eldaBeta; rfl

/-- Surrogate objective minimized by the $\mathbf{u}$-subproblem:
$r_\varepsilon(\mathbf{z}) + \langle \nabla r_\varepsilon(\mathbf{z}),
\mathbf{u} - \mathbf{z}\rangle +
(\frac{1}{2\gamma_t} + \frac{1}{2\alpha_t})\|\mathbf{u} - \mathbf{z}\|^2$. -/
def uSubproblemObj (r_eps_z : ℝ) (grad_r_eps_z : H) (α_t γ_t : ℝ) (z u : H) : ℝ :=
  r_eps_z + ⟪grad_r_eps_z, u - z⟫ + (1 / (2 * γ_t) + 1 / (2 * α_t)) * ‖u - z‖ ^ 2

/-- Definitional unfolding of `uSubproblemObj`. -/
theorem uSubproblemObj_def (r_eps_z : ℝ) (grad_r_eps_z : H) (α_t γ_t : ℝ) (z u : H) :
    uSubproblemObj r_eps_z grad_r_eps_z α_t γ_t z u =
      r_eps_z + ⟪grad_r_eps_z, u - z⟫ + (1 / (2 * γ_t) + 1 / (2 * α_t)) * ‖u - z‖ ^ 2 := by
  unfold uSubproblemObj; rfl

/-- Evaluation formula for `uSubproblemObj`. -/
@[simp, grind =] theorem uSubproblemObj_apply (r_eps_z : ℝ) (grad_r_eps_z : H) (α_t γ_t : ℝ)
    (z u : H) :
    uSubproblemObj r_eps_z grad_r_eps_z α_t γ_t z u =
      r_eps_z + ⟪grad_r_eps_z, u - z⟫ + (1 / (2 * γ_t) + 1 / (2 * α_t)) * ‖u - z‖ ^ 2 := by
  unfold uSubproblemObj; rfl

private theorem quadratic_min_identity {c : ℝ} {g z u : H} {s : ℝ} (hs : s ≠ 0) :
    c + ⟪g, u - z⟫ + (1 / (2 * s)) * ‖u - z‖ ^ 2 =
      c - (s / 2) * ‖g‖ ^ 2 + (1 / (2 * s)) * ‖u - (z - s • g)‖ ^ 2 := by
  have hnorm : ‖u - (z - s • g)‖ ^ 2 =
      ‖u - z‖ ^ 2 + 2 * s * ⟪g, u - z⟫ + s ^ 2 * ‖g‖ ^ 2 := by
    rw [show u - (z - s • g) = (u - z) + s • g by abel]
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm]
    ring
  rw [hnorm]; field_simp [hs]; ring

private theorem isMinOn_quadratic_iff {c : ℝ} {g z uStar : H} {s : ℝ} (hs : 0 < s) :
    IsMinOn (fun u ↦ c + ⟪g, u - z⟫ + (1 / (2 * s)) * ‖u - z‖ ^ 2) Set.univ uStar ↔
      uStar = z - s • g := by
  let u₀ : H := z - s • g
  have hid : ∀ u : H, c + ⟪g, u - z⟫ + (1 / (2 * s)) * ‖u - z‖ ^ 2 =
      c - (s / 2) * ‖g‖ ^ 2 + (1 / (2 * s)) * ‖u - u₀‖ ^ 2 := fun u ↦ quadratic_min_identity hs.ne'
  rw [isMinOn_iff]; refine ⟨fun hmin ↦ ?_, fun h u _ ↦ ?_⟩
  · have hle := hmin u₀ (Set.mem_univ u₀)
    have hsub : ‖u₀ - u₀‖ ^ 2 = 0 := by simp
    rw [hid uStar, hid u₀, hsub, mul_zero, add_zero] at hle
    have hnorm : ‖uStar - u₀‖ ^ 2 ≤ 0 :=
      (mul_le_mul_iff_right₀ (by positivity : 0 < 1 / (2 * s))).1 (by linarith)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm (sq_nonneg _))))
  · rw [h]; have hsub : ‖(z - s • g) - u₀‖ ^ 2 = 0 := by simp [u₀]
    rw [hid (z - s • g), hid u, hsub, mul_zero, add_zero]
    linarith [show 0 ≤ (1 / (2 * s)) * ‖u - u₀‖ ^ 2 by positivity]

/-- Equivalence between the variational $\mathbf{u}$-subproblem and the closed-form residual
gradient update with step size `eldaBeta α_t γ_t`. -/
theorem isMinOn_uSubproblemObj_iff {r_eps_z : ℝ} {grad_r_eps_z z uStar : H} {α_t γ_t : ℝ}
    (hα : 0 < α_t) (hγ : 0 < γ_t) :
    IsMinOn (uSubproblemObj r_eps_z grad_r_eps_z α_t γ_t z) Set.univ uStar ↔
      uStar = z - eldaBeta α_t γ_t • grad_r_eps_z := by
  have hβ : 0 < eldaBeta α_t γ_t := by rw [eldaBeta_apply]; positivity
  have hcoeff : 1 / (2 * γ_t) + 1 / (2 * α_t) = 1 / (2 * eldaBeta α_t γ_t) := by
    rw [eldaBeta_apply]; field_simp [hα.ne', hγ.ne', (add_pos hα hγ).ne']
  rw [show uSubproblemObj r_eps_z grad_r_eps_z α_t γ_t z =
      fun u ↦ r_eps_z + ⟪grad_r_eps_z, u - z⟫ + (1 / (2 * eldaBeta α_t γ_t)) * ‖u - z‖ ^ 2 from
    funext fun u ↦ by rw [uSubproblemObj_apply, hcoeff]]
  exact isMinOn_quadratic_iff hβ

/-- Surrogate objective minimized by the $\mathbf{v}$-subproblem:
$\phi_\varepsilon(\mathbf{x}) + \langle \nabla \phi_\varepsilon(\mathbf{x}),
\mathbf{v} - \mathbf{x}\rangle + \frac{1}{2\bar{\alpha}_t}\|\mathbf{v} - \mathbf{x}\|^2$. -/
def vSubproblemObj (phi_x : ℝ) (grad_phi_x : H) (α_bar_t : ℝ) (x v : H) : ℝ :=
  phi_x + ⟪grad_phi_x, v - x⟫ + (1 / (2 * α_bar_t)) * ‖v - x‖ ^ 2

/-- Definitional unfolding of `vSubproblemObj`. -/
theorem vSubproblemObj_def (phi_x : ℝ) (grad_phi_x : H) (α_bar_t : ℝ) (x v : H) :
    vSubproblemObj phi_x grad_phi_x α_bar_t x v =
      phi_x + ⟪grad_phi_x, v - x⟫ + (1 / (2 * α_bar_t)) * ‖v - x‖ ^ 2 := by
  unfold vSubproblemObj; rfl

/-- Evaluation formula for `vSubproblemObj`. -/
@[simp, grind =] theorem vSubproblemObj_apply (phi_x : ℝ) (grad_phi_x : H) (α_bar_t : ℝ)
    (x v : H) :
    vSubproblemObj phi_x grad_phi_x α_bar_t x v =
      phi_x + ⟪grad_phi_x, v - x⟫ + (1 / (2 * α_bar_t)) * ‖v - x‖ ^ 2 := by
  unfold vSubproblemObj; rfl

/-- Equivalence between the variational $\mathbf{v}$-subproblem and the gradient descent step. -/
theorem isMinOn_vSubproblemObj_iff {phi_x : ℝ} {grad_phi_x x vStar : H} {α_bar_t : ℝ}
    (hα : 0 < α_bar_t) :
    IsMinOn (vSubproblemObj phi_x grad_phi_x α_bar_t x) Set.univ vStar ↔
      vStar = x - α_bar_t • grad_phi_x := by
  rw [show vSubproblemObj phi_x grad_phi_x α_bar_t x =
      fun v ↦ phi_x + ⟪grad_phi_x, v - x⟫ + (1 / (2 * α_bar_t)) * ‖v - x‖ ^ 2 from
    funext fun v ↦ vSubproblemObj_apply phi_x grad_phi_x α_bar_t x v]
  exact isMinOn_quadratic_iff hα

end InnerSubproblems

end Subproblems

/-! ### 2. Backtracking Line Search and Iteration Bound -/

section LineSearch

/-- Logarithmic line-search step-count formula
$\lfloor \log(\bar\alpha(L_\varepsilon/2 + \eta_3/\varepsilon)) / \log(1/\rho) \rfloor + 1$. -/
def lmaxFormula (αbar L_eps η₃ ε ρ : ℝ) : ℤ :=
  Int.floor (Real.log (αbar * (L_eps / 2 + η₃ / ε)) / Real.log (1 / ρ)) + 1

/-- Definitional unfolding of `lmaxFormula`. -/
theorem lmaxFormula_def (αbar L_eps η₃ ε ρ : ℝ) :
    lmaxFormula αbar L_eps η₃ ε ρ =
      Int.floor (Real.log (αbar * (L_eps / 2 + η₃ / ε)) / Real.log (1 / ρ)) + 1 := by
  unfold lmaxFormula; rfl

/-- Evaluation formula for `lmaxFormula`. -/
@[simp, grind =] theorem lmaxFormula_apply (αbar L_eps η₃ ε ρ : ℝ) :
    lmaxFormula αbar L_eps η₃ ε ρ =
      Int.floor (Real.log (αbar * (L_eps / 2 + η₃ / ε)) / Real.log (1 / ρ)) + 1 := by
  unfold lmaxFormula; rfl

section LineSearchNormed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Number of backtracking reductions $\ell_t \in \mathbb{N}$ in the $\mathbf{v}$-branch. -/
noncomputable def vLineSearchCount (phi : H → ℝ) (grad_phi : H → H)
    (αbar ρ η₃ ε : ℝ) (x : H) : ℕ :=
  @dite ℕ (∃ l : ℕ, vCond phi η₃ ε x (x - (αbar * ρ ^ l) • grad_phi x))
    (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) fun _ ↦ 0

/-- Definitional unfolding of `vLineSearchCount`. -/
theorem vLineSearchCount_def (phi : H → ℝ) (grad_phi : H → H)
    (αbar ρ η₃ ε : ℝ) (x : H) :
    vLineSearchCount phi grad_phi αbar ρ η₃ ε x =
      @dite ℕ (∃ l : ℕ, vCond phi η₃ ε x (x - (αbar * ρ ^ l) • grad_phi x))
        (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) fun _ ↦ 0 := by
  unfold vLineSearchCount; rfl

/-- Specification of `vLineSearchCount`: minimal natural exponent satisfying `vCond`. -/
theorem vLineSearchCount_spec {phi : H → ℝ} {grad_phi : H → H} {αbar ρ η₃ ε : ℝ} {x : H}
    (hex : ∃ l : ℕ, vCond phi η₃ ε x (x - (αbar * ρ ^ l) • grad_phi x)) :
    vCond phi η₃ ε x
        (x - (αbar * ρ ^ vLineSearchCount phi grad_phi αbar ρ η₃ ε x) • grad_phi x) ∧
      ∀ m : ℕ, m < vLineSearchCount phi grad_phi αbar ρ η₃ ε x →
        ¬ vCond phi η₃ ε x (x - (αbar * ρ ^ m) • grad_phi x) := by
  rw [vLineSearchCount_def, dite_eq_left hex]
  exact ⟨@Nat.find_spec _ (Classical.decPred _) hex,
    fun m hm ↦ @Nat.find_min _ (Classical.decPred _) hex m hm⟩

private theorem vLineSearchCount_le {phi : H → ℝ} {grad_phi : H → H} {αbar ρ η₃ ε : ℝ} {x : H}
    {l : ℕ} (hl : vCond phi η₃ ε x (x - (αbar * ρ ^ l) • grad_phi x)) :
    vLineSearchCount phi grad_phi αbar ρ η₃ ε x ≤ l := by
  classical
  rw [vLineSearchCount_def, dite_eq_left ⟨l, hl⟩]; exact Nat.find_le hl

end LineSearchNormed

section LineSearchInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem vCond_of_step_le {L_eps s η₃ ε : ℝ} {phi : H → ℝ} {grad_phi : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps phi grad_phi) (hs : 0 < s)
    (hη₃ : 0 < η₃) (hε : 0 < ε) (hle : s ≤ 1 / (L_eps / 2 + η₃ / ε)) (x : H) :
    vCond phi η₃ ε x (x - s • grad_phi x) := by
  set v := x - s • grad_phi x
  have hL := hsmooth.nonneg
  have hden : 0 < L_eps / 2 + η₃ / ε := by positivity
  have hinv : L_eps / 2 + η₃ / ε ≤ 1 / s :=
    (le_div_iff₀ hs).2 (by simpa [mul_comm] using (le_div_iff₀ hden).1 hle)
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x v
  have hinner : ⟪grad_phi x, v - x⟫ = -(1 / s) * ‖v - x‖ ^ 2 := by
    rw [show v - x = -(s • grad_phi x) by dsimp only [v]; abel, inner_neg_right,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, mul_pow]
    field_simp [hs.ne']
  rw [hinner] at hquad
  rw [vCond_iff]
  exact (by linarith : phi v - phi x ≤ (L_eps / 2 - 1 / s) * ‖v - x‖ ^ 2).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

private theorem step_gt_of_not_vCond {L_eps s η₃ ε : ℝ} {phi : H → ℝ} {grad_phi : H → H} {x : H}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps phi grad_phi) (hs : 0 < s)
    (hη₃ : 0 < η₃) (hε : 0 < ε) (hnot : ¬ vCond phi η₃ ε x (x - s • grad_phi x)) :
    1 / (L_eps / 2 + η₃ / ε) < s := by
  by_contra! hle; exact hnot (vCond_of_step_le hsmooth hs hη₃ hε hle x)

/-- Finite termination of backtracking line search on the sufficient decrease condition `vCond`. -/
theorem exists_lineSearch_vCond {L_eps αbar ρ η₃ ε : ℝ} {phi : H → ℝ} {grad_phi : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps phi grad_phi) (hαbar : 0 < αbar)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη₃ : 0 < η₃) (hε : 0 < ε) (x : H) :
    ∃ l : ℕ, vCond phi η₃ ε x (x - (αbar * ρ ^ l) • grad_phi x) := by
  have hL := hsmooth.nonneg
  have htend : Tendsto (fun l : ℕ ↦ αbar * ρ ^ l) atTop (𝓝 (αbar * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
  rw [mul_zero] at htend
  obtain ⟨l, hl⟩ :=
    (htend.eventually (Iic_mem_nhds (by positivity : 0 < 1 / (L_eps / 2 + η₃ / ε)))).exists
  exact ⟨l, vCond_of_step_le hsmooth (mul_pos hαbar (pow_pos hρ0 l)) hη₃ hε hl x⟩

/-- Repaired backtracking line-search count bound `vLineSearchCount ≤ max 0 (lmaxFormula ...)`
valid for all `ᾱ > 0`. -/
theorem lemma2_lineSearch_bound {L_eps αbar ρ η₃ ε : ℝ} {phi : H → ℝ} {grad_phi : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps phi grad_phi) (hαbar : 0 < αbar)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη₃ : 0 < η₃) (hε : 0 < ε) (x : H) :
    (vLineSearchCount phi grad_phi αbar ρ η₃ ε x : ℤ) ≤
      max 0 (lmaxFormula αbar L_eps η₃ ε ρ) := by
  have hL := hsmooth.nonneg; have hden : 0 < L_eps / 2 + η₃ / ε := by positivity
  have hM : 0 < αbar * (L_eps / 2 + η₃ / ε) := by positivity
  have hlog_inv : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ0 hρ1)
  by_cases hk : lmaxFormula αbar L_eps η₃ ε ρ ≤ 0
  · rw [lmaxFormula_apply] at hk
    have hdiv_lt : Real.log (αbar * (L_eps / 2 + η₃ / ε)) / Real.log (1 / ρ) < 0 := by
      simpa only [Int.cast_zero] using Int.floor_lt.1 (by omega : Int.floor _ < 0)
    have hlogM : Real.log (αbar * (L_eps / 2 + η₃ / ε)) < 0 :=
      (div_neg_iff.1 hdiv_lt).elim (fun h ↦ absurd h.2 (not_lt.2 hlog_inv.le)) (fun h ↦ h.1)
    have hle0 : αbar * ρ ^ (0 : ℕ) ≤ 1 / (L_eps / 2 + η₃ / ε) := by
      rw [pow_zero, mul_one]; exact (le_div_iff₀ hden).2 ((Real.log_neg_iff hM).1 hlogM).le
    rw [Nat.eq_zero_of_le_zero
        (vLineSearchCount_le (vCond_of_step_le hsmooth (by simpa using hαbar) hη₃ hε hle0 x)),
      Int.natCast_zero]
    exact le_max_left 0 _
  · set l : ℕ := (lmaxFormula αbar L_eps η₃ ε ρ).toNat
    have hl_coe : (l : ℤ) = lmaxFormula αbar L_eps η₃ ε ρ :=
      Int.toNat_of_nonneg (lt_of_not_ge hk).le
    have hlt_real : Real.log (αbar * (L_eps / 2 + η₃ / ε)) / Real.log (1 / ρ) < (l : ℝ) := by
      have h1 := Int.lt_floor_add_one (Real.log (αbar * (L_eps / 2 + η₃ / ε)) / Real.log (1 / ρ))
      have h2 : ((l : ℤ) : ℝ) = ((lmaxFormula αbar L_eps η₃ ε ρ : ℤ) : ℝ) := by rw [hl_coe]
      rw [lmaxFormula_apply] at h2; push_cast at h2 ⊢; linarith
    have hlog_le : Real.log (αbar * (L_eps / 2 + η₃ / ε)) ≤ -Real.log (ρ ^ l) := by
      rw [← show (l : ℝ) * Real.log (1 / ρ) = -Real.log (ρ ^ l) by
        rw [Real.log_pow, one_div, Real.log_inv]; ring]
      exact ((div_lt_iff₀ hlog_inv).1 hlt_real).le
    have hpow_pos : 0 < ρ ^ l := pow_pos hρ0 l
    have hle_step : αbar * ρ ^ l ≤ 1 / (L_eps / 2 + η₃ / ε) := (le_div_iff₀ hden).2 (by
      linarith [(Real.log_nonpos_iff (mul_pos hM hpow_pos).le).1
        (by rw [Real.log_mul hM.ne' hpow_pos.ne']; linarith)])
    have hcnt : (vLineSearchCount phi grad_phi αbar ρ η₃ ε x : ℤ) ≤ l :=
      Int.ofNat_le.2 (vLineSearchCount_le
        (vCond_of_step_le hsmooth (mul_pos hαbar hpow_pos) hη₃ hε hle_step x))
    rw [hl_coe] at hcnt; exact hcnt.trans (le_max_right 0 _)

/-- Unclamped logarithmic line-search count bound `(vLineSearchCount : ℤ) ≤ lmaxFormula ...`
under the side condition $\rho \le \bar\alpha (L_\varepsilon / 2 + \eta_3 / \varepsilon)$. -/
theorem lemma2_lineSearch_bound_of_ge {L_eps αbar ρ η₃ ε : ℝ} {phi : H → ℝ} {grad_phi : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps phi grad_phi) (hαbar : 0 < αbar)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη₃ : 0 < η₃) (hε : 0 < ε)
    (hge : ρ ≤ αbar * (L_eps / 2 + η₃ / ε)) (x : H) :
    (vLineSearchCount phi grad_phi αbar ρ η₃ ε x : ℤ) ≤ lmaxFormula αbar L_eps η₃ ε ρ := by
  have hlog_inv : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ0 hρ1)
  have hlog_le := Real.log_le_log hρ0 hge
  rw [show Real.log ρ = -Real.log (1 / ρ) by rw [one_div, Real.log_inv, neg_neg]] at hlog_le
  have hdiv : (-1 : ℝ) ≤ Real.log (αbar * (L_eps / 2 + η₃ / ε)) / Real.log (1 / ρ) :=
    (le_div_iff₀ hlog_inv).2 (by linarith)
  have hfl : (-1 : ℤ) ≤ Int.floor (Real.log (αbar * (L_eps / 2 + η₃ / ε)) / Real.log (1 / ρ)) :=
    Int.le_floor.2 (by exact_mod_cast hdiv)
  have hlmax_nonneg : 0 ≤ lmaxFormula αbar L_eps η₃ ε ρ := by rw [lmaxFormula_apply]; omega
  exact (lemma2_lineSearch_bound hsmooth hαbar hρ0 hρ1 hη₃ hε x).trans_eq
    (max_eq_right hlmax_nonneg)

/-- Repaired lower bound on the backtracking stepsize $\bar\alpha \rho^{\ell_t}$. -/
theorem lemma2_stepsize_lower_bound {L_eps αbar ρ η₃ ε : ℝ} {phi : H → ℝ} {grad_phi : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps phi grad_phi) (hαbar : 0 < αbar)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη₃ : 0 < η₃) (hε : 0 < ε) (x : H) :
    min αbar (ρ / (L_eps / 2 + η₃ / ε)) ≤
      αbar * ρ ^ (vLineSearchCount phi grad_phi αbar ρ η₃ ε x) := by
  have hspec := vLineSearchCount_spec (exists_lineSearch_vCond hsmooth hαbar hρ0 hρ1 hη₃ hε x)
  cases hcnt : vLineSearchCount phi grad_phi αbar ρ η₃ ε x with
  | zero => rw [pow_zero, mul_one]; exact min_le_left _ _
  | succ m =>
    have hmul := mul_lt_mul_of_pos_right (step_gt_of_not_vCond hsmooth
      (mul_pos hαbar (pow_pos hρ0 m)) hη₃ hε (hspec.2 m (by omega))) hρ0
    rw [show 1 / (L_eps / 2 + η₃ / ε) * ρ = ρ / (L_eps / 2 + η₃ / ε) by ring,
      show αbar * ρ ^ m * ρ = αbar * ρ ^ (m + 1) by rw [pow_succ]; ring] at hmul
    exact (min_le_right _ _).trans hmul.le

/-- Gradient-norm decrease bound across the backtracking $\mathbf{v}$-branch. -/
theorem lemma2_vBranch_grad_sq_le {L_eps αbar ρ η₃ ε : ℝ} {phi : H → ℝ} {grad_phi : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps phi grad_phi) (hαbar : 0 < αbar)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη₃ : 0 < η₃) (hε : 0 < ε) (x : H) :
    ‖grad_phi x‖ ^ 2 ≤
      max (ε / (η₃ * αbar ^ 2)) (ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2)) *
        (phi x - phi (x -
          (αbar * ρ ^ (vLineSearchCount phi grad_phi αbar ρ η₃ ε x)) • grad_phi x)) := by
  have hL := hsmooth.nonneg
  have hv := (vLineSearchCount_spec (exists_lineSearch_vCond hsmooth hαbar hρ0 hρ1 hη₃ hε x)).1
  set s := αbar * ρ ^ (vLineSearchCount phi grad_phi αbar ρ η₃ ε x)
  have hs : 0 < s := mul_pos hαbar (pow_pos hρ0 _)
  rw [vCond_iff, show (x - s • grad_phi x) - x = -(s • grad_phi x) by abel, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs, mul_pow] at hv
  have hdiff_ge : (η₃ / ε) * (s ^ 2 * ‖grad_phi x‖ ^ 2) ≤ phi x - phi (x - s • grad_phi x) := by
    linarith
  have hgrad_le : ‖grad_phi x‖ ^ 2 ≤ (ε / (η₃ * s ^ 2)) * (phi x - phi (x - s • grad_phi x)) := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge (by positivity : 0 ≤ ε / (η₃ * s ^ 2))
    rw [show (ε / (η₃ * s ^ 2)) * ((η₃ / ε) * (s ^ 2 * ‖grad_phi x‖ ^ 2)) =
        ‖grad_phi x‖ ^ 2 by field_simp [hη₃.ne', hε.ne', hs.ne']] at hmul
    exact hmul
  have hsmin := lemma2_stepsize_lower_bound hsmooth hαbar hρ0 hρ1 hη₃ hε x
  set smin := min αbar (ρ / (L_eps / 2 + η₃ / ε))
  have hsmin_pos : 0 < smin := by positivity
  have hcoeff_s : ε / (η₃ * s ^ 2) ≤ ε / (η₃ * smin ^ 2) :=
    div_le_div_of_nonneg_left hε.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsmin_pos.le hsmin 2) hη₃.le)
  have hcoeff_max : ε / (η₃ * smin ^ 2) ≤
      max (ε / (η₃ * αbar ^ 2)) (ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2)) := by
    rcases min_cases αbar (ρ / (L_eps / 2 + η₃ / ε)) with ⟨h1, _⟩ | ⟨h2, _⟩
    · dsimp only [smin]; rw [h1]; exact le_max_left _ _
    · dsimp only [smin]; rw [h2]; have hden : 0 < L_eps / 2 + η₃ / ε := by positivity
      rw [show ε / (η₃ * (ρ / (L_eps / 2 + η₃ / ε)) ^ 2) =
          ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2) by field_simp [hη₃.ne', hρ0.ne', hden.ne']]
      exact le_max_right _ _
  exact hgrad_le.trans (mul_le_mul_of_nonneg_right (hcoeff_s.trans hcoeff_max)
    (le_trans (by positivity : 0 ≤ (η₃ / ε) * (s ^ 2 * ‖grad_phi x‖ ^ 2)) hdiff_ge))

/-- Counterexample showing that when `ᾱ (L_ε/2 + η_3/ε) < ρ`,
`lmaxFormula < 0 ≤ vLineSearchCount`. -/
theorem not_le_lmaxFormula_of_small_step :
    ∃ (αbar L_eps η₃ ε ρ : ℝ) (phi : ℝ → ℝ) (grad_phi : ℝ → ℝ) (x : ℝ),
      0 < αbar ∧ 0 ≤ L_eps ∧ 0 < η₃ ∧ 0 < ε ∧ 0 < ρ ∧ ρ < 1 ∧
        TauCeti.HasLipschitzGrad L_eps phi grad_phi ∧
        lmaxFormula αbar L_eps η₃ ε ρ < (vLineSearchCount phi grad_phi αbar ρ η₃ ε x : ℤ) := by
  refine ⟨1 / 10, 1, 1, 1, 1 / 2, (fun z : ℝ ↦ ‖z‖ ^ 2 / 2), id, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    TauCeti.hasLipschitzGrad_half_norm_sq, ?_⟩
  have hdiv : Real.log (3 / 20) / Real.log 2 < -1 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num)), neg_one_mul, ← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hfl : Int.floor (Real.log ((1 / 10 : ℝ) * (1 / 2 + 1 / 1)) /
      Real.log (1 / (1 / 2 : ℝ))) < -1 := by
    rw [show (1 / 10 : ℝ) * (1 / 2 + 1 / 1) = 3 / 20 by norm_num,
      show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
    exact Int.floor_lt.2 (by exact_mod_cast hdiv)
  have hlmax : lmaxFormula (1 / 10) 1 1 1 (1 / 2) ≤ -1 := by rw [lmaxFormula_apply]; omega
  have : (0 : ℤ) ≤ _ := Int.natCast_nonneg
    (vLineSearchCount (fun z : ℝ ↦ ‖z‖ ^ 2 / 2) id (1 / 10) (1 / 2) 1 1 1)
  omega

end LineSearchInner

end LineSearch

/-! ### 3. Algorithm Trajectory and Fixed-`ε` Convergence -/

section Constants

/-- Repaired gradient-to-descent factor valid for all initial backtracking stepsizes `ᾱ > 0`. -/
def repairedConst (L_eps αbar η₁ η₂ η₃ ρ ε : ℝ) : ℝ :=
  max (ε / (η₃ * αbar ^ 2))
    (max (ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2)) (2 / (η₁ ^ 2 * η₂)))

/-- Definitional unfolding of `repairedConst`. -/
theorem repairedConst_def (L_eps αbar η₁ η₂ η₃ ρ ε : ℝ) :
    repairedConst L_eps αbar η₁ η₂ η₃ ρ ε = max (ε / (η₃ * αbar ^ 2))
      (max (ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2)) (2 / (η₁ ^ 2 * η₂))) := by
  unfold repairedConst; rfl

/-- Evaluation formula for `repairedConst`. -/
@[simp, grind =] theorem repairedConst_apply (L_eps αbar η₁ η₂ η₃ ρ ε : ℝ) :
    repairedConst L_eps αbar η₁ η₂ η₃ ρ ε = max (ε / (η₃ * αbar ^ 2))
      (max (ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2)) (2 / (η₁ ^ 2 * η₂))) := by
  unfold repairedConst; rfl

/-- Gradient-to-descent factor
$\max\{\varepsilon(L_\varepsilon / 2 + \eta_3 / \varepsilon)^2 / (\eta_3 \rho^2),\,
2 / (\eta_1^2 \eta_2)\}$ valid when
$\rho / (L_\varepsilon / 2 + \eta_3 / \varepsilon) \le \bar\alpha$. -/
def literalConst (L_eps η₁ η₂ η₃ ρ ε : ℝ) : ℝ :=
  max (ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2)) (2 / (η₁ ^ 2 * η₂))

/-- Definitional unfolding of `literalConst`. -/
theorem literalConst_def (L_eps η₁ η₂ η₃ ρ ε : ℝ) :
    literalConst L_eps η₁ η₂ η₃ ρ ε =
      max (ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2)) (2 / (η₁ ^ 2 * η₂)) := by
  unfold literalConst; rfl

/-- Evaluation formula for `literalConst`. -/
@[simp, grind =] theorem literalConst_apply (L_eps η₁ η₂ η₃ ρ ε : ℝ) :
    literalConst L_eps η₁ η₂ η₃ ρ ε =
      max (ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2)) (2 / (η₁ ^ 2 * η₂)) := by
  unfold literalConst; rfl

/-- When `ρ / (L_ε/2 + η_3/ε) ≤ ᾱ`, `repairedConst` reduces to `literalConst`. -/
theorem repairedConst_eq_literalConst_of_ge {L_eps αbar η₁ η₂ η₃ ρ ε : ℝ}
    (hL : 0 ≤ L_eps) (hη₃ : 0 < η₃) (hρ : 0 < ρ) (hε : 0 < ε)
    (hge : ρ / (L_eps / 2 + η₃ / ε) ≤ αbar) :
    repairedConst L_eps αbar η₁ η₂ η₃ ρ ε = literalConst L_eps η₁ η₂ η₃ ρ ε := by
  have hden : 0 < L_eps / 2 + η₃ / ε := by positivity
  have hαbar_pos : 0 < αbar := lt_of_lt_of_le (by positivity) hge
  have hle : ε / (η₃ * αbar ^ 2) ≤ ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2) := by
    rw [show ε * (L_eps / 2 + η₃ / ε) ^ 2 / (η₃ * ρ ^ 2) =
        ε / (η₃ * (ρ / (L_eps / 2 + η₃ / ε)) ^ 2) by field_simp [hη₃.ne', hρ.ne', hden.ne']]
    exact div_le_div_of_nonneg_left hε.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hge 2) hη₃.le)
  rw [repairedConst_apply, literalConst_apply]
  exact max_eq_right (hle.trans (le_max_left _ _))

private theorem repairedConst_nonneg {L_eps αbar η₁ η₂ η₃ ρ ε : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) : 0 ≤ repairedConst L_eps αbar η₁ η₂ η₃ ρ ε := by
  rw [repairedConst_apply]
  exact le_trans (by positivity : 0 ≤ 2 / (η₁ ^ 2 * η₂))
    ((le_max_right _ _).trans (le_max_right _ _))

end Constants

section AlgorithmAndLemma2

variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H₂]

section StepAndSeq

variable {d₁ : ℕ} (f : H → ℝ) (grad_f : H → H)
  (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (grad_r : ℝ → H → H)
  (α γStep : ℕ → ℝ) (αbar η₁ η₂ η₃ γ ρ σ : ℝ)

/-- One iteration of Modified ELDA, returning `(x_{t+1}, ε_{t+1})`. -/
noncomputable def eldaStep (t : ℕ) (x : H) (ε : ℝ) : H × ℝ :=
  let u := eldaUpdateU grad_f (grad_r ε) (α t) (γStep t) x
  let grad_phi := fun z ↦ grad_f z + grad_r ε z
  let x_next := @ite H (uCond (smoothedObj f q ε) grad_phi η₁ η₂ x u)
    (Classical.propDecidable _) u
    (x - (αbar * ρ ^ vLineSearchCount (smoothedObj f q ε) grad_phi αbar ρ η₃ ε x) • grad_phi x)
  (x_next, @ite ℝ (‖grad_phi x_next‖ < σ * γ * ε) (Classical.propDecidable _) (γ * ε) ε)

/-- Definitional unfolding of `eldaStep`. -/
theorem eldaStep_def (t : ℕ) (x : H) (ε : ℝ) :
    eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t x ε =
      let u := eldaUpdateU grad_f (grad_r ε) (α t) (γStep t) x
      let grad_phi := fun z ↦ grad_f z + grad_r ε z
      let x_next := @ite H (uCond (smoothedObj f q ε) grad_phi η₁ η₂ x u)
        (Classical.propDecidable _) u
        (x - (αbar * ρ ^ vLineSearchCount (smoothedObj f q ε) grad_phi αbar ρ η₃ ε x) •
          grad_phi x)
      (x_next, @ite ℝ (‖grad_phi x_next‖ < σ * γ * ε) (Classical.propDecidable _) (γ * ε) ε) := by
  unfold eldaStep; rfl

/-- First component `x_{t+1}` of `eldaStep`. -/
theorem eldaStep_fst (t : ℕ) (x : H) (ε : ℝ) :
    (eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t x ε).1 =
      @ite H (uCond (smoothedObj f q ε) (fun z ↦ grad_f z + grad_r ε z) η₁ η₂ x
          (eldaUpdateU grad_f (grad_r ε) (α t) (γStep t) x))
        (Classical.propDecidable _)
        (eldaUpdateU grad_f (grad_r ε) (α t) (γStep t) x)
        (x - (αbar * ρ ^ vLineSearchCount (smoothedObj f q ε)
          (fun z ↦ grad_f z + grad_r ε z) αbar ρ η₃ ε x) • (grad_f x + grad_r ε x)) := by
  unfold eldaStep; rfl

/-- Second component `ε_{t+1}` of `eldaStep`. -/
theorem eldaStep_snd (t : ℕ) (x : H) (ε : ℝ) :
    (eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t x ε).2 =
      @ite ℝ (‖grad_f (eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t x ε).1 +
          grad_r ε (eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t x ε).1‖ <
          σ * γ * ε)
        (Classical.propDecidable _) (γ * ε) ε := by unfold eldaStep; rfl

/-- Full infinite trajectory `t ↦ (x_t, ε_t)` generated by `eldaStep` from `(x₀, ε₀)`. -/
noncomputable def eldaSeq (x₀ : H) (ε₀ : ℝ) : ℕ → H × ℝ :=
  Nat.rec (x₀, ε₀) fun t s ↦ eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t s.1 s.2

/-- Initial state of `eldaSeq`. -/
@[simp, grind =] theorem eldaSeq_zero (x₀ : H) (ε₀ : ℝ) :
    eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0 = (x₀, ε₀) := by
  unfold eldaSeq; rfl

/-- Recursive step of `eldaSeq`. -/
@[simp, grind =] theorem eldaSeq_succ (x₀ : H) (ε₀ : ℝ) (t : ℕ) :
    eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1) =
      eldaStep f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ t
        (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1
        (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2 := by
  unfold eldaSeq; rfl

/-- When `σ = 0`, the smoothing parameter remains constant along `eldaSeq`. -/
theorem eldaSeq_snd_eq_of_sigma_zero (x₀ : H) (ε₀ : ℝ) (hσ : σ = 0) (t : ℕ) :
    (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2 = ε₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [eldaSeq_succ, eldaStep_snd, ih, hσ, zero_mul, zero_mul]
    exact ite_eq_right_iff.2 fun h ↦ absurd h (not_lt_of_ge (norm_nonneg _))

/-- Positivity of the smoothing parameter `ε_t` along `eldaSeq`. -/
theorem eldaSeq_snd_pos (x₀ : H) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hγ : 0 < γ) (t : ℕ) :
    0 < (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2 := by
  induction t with
  | zero => simpa using hε₀
  | succ t ih => rw [eldaSeq_succ, eldaStep_snd]; split_ifs; exacts [mul_pos hγ ih, ih]

/-- Monotonic non-increase (`Antitone`) of the smoothing parameter `ε_t` along `eldaSeq`. -/
theorem eldaSeq_snd_antitone (x₀ : H) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Antitone fun t ↦ (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2 := by
  have hnonneg : ∀ t : ℕ,
      0 ≤ (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2 := fun t ↦ by
    induction t with
    | zero => simpa using hε₀.le
    | succ t ih => rw [eldaSeq_succ, eldaStep_snd]; split_ifs; exacts [mul_nonneg hγ0 ih, ih]
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [eldaSeq_succ, eldaStep_snd]; split_ifs; exacts [mul_le_of_le_one_left (hnonneg t) hγ1, le_rfl]

end StepAndSeq

section Lemma2FixedEps

variable {d₁ : ℕ} {f : H → ℝ} {grad_f : H → H}
  {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} {grad_r : ℝ → H → H}
  (α γStep : ℕ → ℝ) {αbar η₁ η₂ η₃ : ℝ} (γ : ℝ) {ρ σ : ℝ}
  (x₀ : H) {ε₀ L_eps : ℝ}

/-- One-step objective decrease and squared gradient-norm bound in the fixed-`ε` regime
(`σ = 0`). -/
theorem lemma2_oneStep_decay
    (hsmooth : TauCeti.HasLipschitzGrad L_eps (smoothedObj f q ε₀)
      (fun x ↦ grad_f x + grad_r ε₀ x))
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) (t : ℕ) :
    (smoothedObj f q ε₀
        (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 -
      smoothedObj f q ε₀
        (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1 ≤
      -min (η₂ / 2) (η₃ / ε₀) *
        ‖(eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 -
          (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1‖ ^ 2) ∧
    ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1 +
        grad_r ε₀ (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1‖ ^ 2 ≤
      repairedConst L_eps αbar η₁ η₂ η₃ ρ ε₀ *
        (smoothedObj f q ε₀
            (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1 -
          smoothedObj f q ε₀
            (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1) := by
  classical
  rw [eldaSeq_succ, eldaSeq_snd_eq_of_sigma_zero f grad_f q grad_r α γStep αbar η₁ η₂ η₃
    γ ρ σ x₀ ε₀ hσ t, eldaStep_fst]
  set x_t := (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1
  set grad_phi : H → H := fun z ↦ grad_f z + grad_r ε₀ z
  set u := eldaUpdateU grad_f (grad_r ε₀) (α t) (γStep t) x_t
  by_cases hu : uCond (smoothedObj f q ε₀) grad_phi η₁ η₂ x_t u
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hu h]
    have hdiff : 0 ≤ smoothedObj f q ε₀ x_t - smoothedObj f q ε₀ u := by
      linarith [(uCond_iff.1 hu).2, show 0 ≤ (η₂ / 2) * ‖u - x_t‖ ^ 2 by positivity]
    have hconst : 2 / (η₁ ^ 2 * η₂) ≤ repairedConst L_eps αbar η₁ η₂ η₃ ρ ε₀ := by
      rw [repairedConst_apply]; exact (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨(uCond_iff.1 hu).2.trans (mul_le_mul_of_nonneg_right
        (by linarith [min_le_left (η₂ / 2) (η₃ / ε₀)]) (sq_nonneg _)),
      (norm_grad_sq_le_of_uCond hη₁ hη₂ hu).trans (mul_le_mul_of_nonneg_right hconst hdiff)⟩
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hu]
    set v := x_t - (αbar * ρ ^ vLineSearchCount (smoothedObj f q ε₀) grad_phi
      αbar ρ η₃ ε₀ x_t) • grad_phi x_t
    have hv := vCond_iff.1 (vLineSearchCount_spec
      (exists_lineSearch_vCond hsmooth hαbar hρ0 hρ1 hη₃ hε₀ x_t)).1
    have hdiff : 0 ≤ smoothedObj f q ε₀ x_t - smoothedObj f q ε₀ v := by
      linarith [show 0 ≤ (η₃ / ε₀) * ‖v - x_t‖ ^ 2 by positivity]
    have hconst : max (ε₀ / (η₃ * αbar ^ 2))
        (ε₀ * (L_eps / 2 + η₃ / ε₀) ^ 2 / (η₃ * ρ ^ 2)) ≤
          repairedConst L_eps αbar η₁ η₂ η₃ ρ ε₀ := by
      rw [repairedConst_apply]
      exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right
        (by linarith [min_le_right (η₂ / 2) (η₃ / ε₀)]) (sq_nonneg _)),
      (lemma2_vBranch_grad_sq_le hsmooth hαbar hρ0 hρ1 hη₃ hε₀ x_t).trans
        (mul_le_mul_of_nonneg_right hconst hdiff)⟩

/-- Telescoping finite sum bound on squared gradient norms `∑_{t=0}^T ‖∇φ_{ε₀}(x_t)‖^2`. -/
theorem lemma2_sum_grad_sq_le {phiStar : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps (smoothedObj f q ε₀)
      (fun x ↦ grad_f x + grad_r ε₀ x))
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1),
        ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1 +
          grad_r ε₀
            (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1‖ ^ 2 ≤
      repairedConst L_eps αbar η₁ η₂ η₃ ρ ε₀ *
        (smoothedObj f q ε₀ x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2) := by
  let x : ℕ → H := fun t ↦ (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1
  have hsum : ∑ t ∈ Finset.range (T + 1), ‖grad_f (x t) + grad_r ε₀ (x t)‖ ^ 2 ≤
      repairedConst L_eps αbar η₁ η₂ η₃ ρ ε₀ * ∑ t ∈ Finset.range (T + 1),
        (smoothedObj f q ε₀ (x t) - smoothedObj f q ε₀ (x (t + 1))) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦
      (lemma2_oneStep_decay α γStep γ x₀ hsmooth hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ t).2
  rw [Finset.sum_range_sub' (fun t ↦ smoothedObj f q ε₀ (x t)) (T + 1)] at hsum
  simp only [x, eldaSeq_zero] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (by linarith [hbound (x (T + 1)), lowerObj_le_smoothedObj_add f q hε₀ (x (T + 1))])
    (repairedConst_nonneg hη₁ hη₂))

/-- Vanishing gradient norm $\|\nabla \phi_{\varepsilon_0}(\mathbf{x}_t)\| \to 0$ as $t \to \infty$
in the fixed-`ε` regime. -/
theorem lemma2_grad_tendsto_zero {phiStar : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps (smoothedObj f q ε₀)
      (fun x ↦ grad_f x + grad_r ε₀ x))
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) :
    Tendsto (fun t ↦
        ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1 +
          grad_r ε₀ (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1‖)
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun t ↦
    ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1 +
      grad_r ε₀ (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1‖ ^ 2
  have ha_bound : ∀ N : ℕ, ∑ t ∈ Finset.range N, a t ≤
      repairedConst L_eps αbar η₁ η₂ η₃ ρ ε₀ *
        (smoothedObj f q ε₀ x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2) := fun N ↦ by
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (repairedConst_nonneg hη₁ hη₂)
        (by linarith [hbound x₀, lowerObj_le_smoothedObj_add f q hε₀ x₀])
    | succ T =>
      exact lemma2_sum_grad_sq_le α γStep γ x₀ hsmooth hbound hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ T
  have hsqrt : Tendsto (fun t ↦ √(a t)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp
      (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) ha_bound).tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Repaired fixed-`ε` iteration-complexity bound: existence of `t` with
`‖∇φ_{ε₀}(x_{t+1})‖ < η` and $O(\eta^{-2})$ upper bound on `Nat.find` with `repairedConst`. -/
theorem lemma2_min_iter_bound {phiStar η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps (smoothedObj f q ε₀)
      (fun x ↦ grad_f x + grad_r ε₀ x))
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) (hη : 0 < η) :
    ∃ hex : ∃ t : ℕ,
        ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 +
          grad_r ε₀
            (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1‖ < η,
      (@Nat.find _ (Classical.decPred _) hex : ℝ) ≤
        repairedConst L_eps αbar η₁ η₂ η₃ ρ ε₀ *
          (smoothedObj f q ε₀ x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2) / η ^ 2 := by
  have hex : ∃ t : ℕ,
      ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 +
        grad_r ε₀
          (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1‖ < η :=
    (((lemma2_grad_tendsto_zero α γStep γ x₀ hsmooth hbound hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ).comp
      (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hη)).exists
  let g : ℕ → ℝ := fun j ↦
    ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ j).1 +
      grad_r ε₀ (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ j).1‖ ^ 2
  set τ := @Nat.find _ (Classical.decPred _) hex
  have h1 : (τ : ℝ) * η ^ 2 ≤ ∑ k ∈ Finset.range τ, g (k + 1) :=
    calc (τ : ℝ) * η ^ 2 = ∑ _k ∈ Finset.range τ, η ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range τ, g (k + 1) := Finset.sum_le_sum fun k hk ↦ by
          simpa only [g, sq] using mul_self_le_mul_self hη.le
            (le_of_not_gt (@Nat.find_min _ (Classical.decPred _) hex k (Finset.mem_range.1 hk)))
  have hsum_τ : (τ : ℝ) * η ^ 2 ≤ ∑ j ∈ Finset.range (τ + 1), g j := by
    rw [Finset.sum_range_succ' g τ]; exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨hex, (le_div_iff₀ (sq_pos_of_pos hη)).2 (hsum_τ.trans (lemma2_sum_grad_sq_le
    α γStep γ x₀ hsmooth hbound hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ τ))⟩

/-- Fixed-`ε` iteration-complexity bound using `literalConst` under the sharp stepsize condition
`ρ / (L_{ε₀}/2 + η_3/ε₀) ≤ ᾱ`. -/
theorem lemma2_min_iter_bound_of_ge {phiStar η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_eps (smoothedObj f q ε₀)
      (fun x ↦ grad_f x + grad_r ε₀ x))
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) (hη : 0 < η)
    (hge : ρ / (L_eps / 2 + η₃ / ε₀) ≤ αbar) :
    ∃ hex : ∃ t : ℕ,
        ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 +
          grad_r ε₀
            (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1‖ < η,
      (@Nat.find _ (Classical.decPred _) hex : ℝ) ≤
        literalConst L_eps η₁ η₂ η₃ ρ ε₀ *
          (smoothedObj f q ε₀ x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2) / η ^ 2 := by
  obtain ⟨hex, hbd⟩ := lemma2_min_iter_bound α γStep γ x₀ hsmooth hbound
    hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ hη
  rw [repairedConst_eq_literalConst_of_ge hsmooth.nonneg hη₃ hρ0 hε₀ hge] at hbd
  exact ⟨hex, hbd⟩

end Lemma2FixedEps

/-- Counterexample showing that for small `ᾱ` (e.g. `ᾱ = 1/1000` on `H = ℝ`, `H₂ = ℝ`, `d₁ = 1`,
`f(x) = x^2/2`, `q = 0`), `Nat.find` exceeds the `literalConst` iteration-complexity bound. -/
theorem not_lemma2_min_iter_bound_of_small_step :
    ∃ (f : ℝ → ℝ) (grad_f : ℝ → ℝ)
      (q : ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (grad_r : ℝ → ℝ → ℝ)
      (α γStep : ℕ → ℝ) (αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ L_eps phiStar η : ℝ),
      0 < αbar ∧ 0 < η₁ ∧ 0 < η₂ ∧ 0 < η₃ ∧ 0 < γ ∧ γ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      σ = 0 ∧ 0 < ε₀ ∧ 0 ≤ L_eps ∧ 0 < η ∧
      (∀ t : ℕ, 0 < α t) ∧ (∀ t : ℕ, 0 < γStep t) ∧
      TauCeti.HasLipschitzGrad L_eps f grad_f ∧
      HasStackedLipschitzJac 0 1 q ∧
      (∀ ε : ℝ, 0 < ε → ∀ x : ℝ, HasFDerivAt (smoothedReg q ε) (innerSL ℝ (grad_r ε x)) x) ∧
      TauCeti.HasLipschitzGrad L_eps (smoothedObj f q ε₀) (fun x ↦ grad_f x + grad_r ε₀ x) ∧
      IsMinOn (lowerObj f q) Set.univ 0 ∧ lowerObj f q 0 = phiStar ∧
      (∀ x : ℝ, phiStar ≤ lowerObj f q x) ∧
      ¬ ∃ hex : ∃ t : ℕ,
          ‖grad_f (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 +
            grad_r ε₀
              (eldaSeq f grad_f q grad_r α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1‖ < η,
        (@Nat.find _ (Classical.decPred _) hex : ℝ) ≤
          literalConst L_eps η₁ η₂ η₃ ρ ε₀ *
            (smoothedObj f q ε₀ x₀ - phiStar + ((1 : ℕ) : ℝ) * ε₀ / 2) / η ^ 2 := by
  classical
  let f : ℝ → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let q : ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := fun _ ↦ 0
  let grad_r : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let α : ℕ → ℝ := fun _ ↦ 1
  have hsmooth_f : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hfx : ∀ x : ℝ, fderiv ℝ q x = 0 :=
    fun x ↦ (hasFDerivAt_const (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) x).fderiv
  have hjac : HasStackedLipschitzJac 0 1 q := by
    rw [hasStackedLipschitzJac_iff]
    exact ⟨le_rfl, zero_lt_one, fun x ↦ (hasFDerivAt_const _ x).differentiableAt,
      fun x y ↦ by simp [hfx x, hfx y], fun x ↦ by simp [hfx x]⟩
  have hreg_zero : ∀ ε : ℝ, 0 < ε → ∀ x : ℝ, smoothedReg q ε x = 0 := fun ε hε x ↦ by
    rw [smoothedReg_def, Finset.univ_unique]
    simp [q, vectorHuber_of_norm_le (by simp [hε.le] : ‖(0 : ℝ)‖ ≤ ε)]
  have hgrad_r : ∀ ε : ℝ, 0 < ε → ∀ x : ℝ,
      HasFDerivAt (smoothedReg q ε) (innerSL ℝ (grad_r ε x)) x := fun ε hε x ↦ by
    rw [show smoothedReg q ε = fun _ : ℝ ↦ 0 from funext (hreg_zero ε hε)]
    simpa [grad_r] using hasFDerivAt_const (0 : ℝ) x
  have hsm_obj : smoothedObj f q 1 = f := by
    ext x; rw [smoothedObj_def, hreg_zero 1 zero_lt_one, add_zero]
  have hsmooth : TauCeti.HasLipschitzGrad 1 (smoothedObj f q 1)
      (fun x ↦ id x + grad_r 1 x) := by rw [hsm_obj]; simpa [grad_r] using hsmooth_f
  have hlow_eq : ∀ x : ℝ, lowerObj f q x = f x := fun x ↦ by rw [lowerObj_apply]; simp [q]
  have hmin0 : IsMinOn (lowerObj f q) Set.univ 0 := by
    rw [isMinOn_iff]; intro x _; rw [hlow_eq x, hlow_eq 0]; dsimp only [f]
    rw [show ‖(0 : ℝ)‖ ^ 2 / 2 = 0 by norm_num]; positivity
  have hminval : lowerObj f q 0 = 0 := by rw [hlow_eq 0]; dsimp only [f]; norm_num
  refine ⟨f, id, q, grad_r, α, α, 1 / 1000, 2, 2, 1, 1 / 2, 1 / 2, 0, 1, 1, 1, 0, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, by norm_num, by norm_num, by norm_num, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, hsmooth_f, hjac, hgrad_r, hsmooth, hmin0, hminval,
    fun x ↦ by rw [← hminval]; exact hmin0 (Set.mem_univ x), ?_⟩
  have hcnt0 : ∀ x : ℝ, vLineSearchCount (smoothedObj f q 1)
      (fun z ↦ id z + grad_r 1 z) (1 / 1000) (1 / 2) 1 1 x = 0 := fun x ↦
    Nat.eq_zero_of_le_zero (vLineSearchCount_le (vCond_of_step_le hsmooth
      (by norm_num : (0 : ℝ) < (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (0 : ℕ)) (η₃ := 1) (ε := 1)
      (by norm_num) (by norm_num) (by norm_num) x))
  have hseq : ∀ t : ℕ,
      (eldaSeq f id q grad_r α α (1 / 1000) 2 2 1 (1 / 2) (1 / 2) 0 1 1 t).1 =
        (999 / 1000 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [eldaSeq_succ, eldaSeq_snd_eq_of_sigma_zero f id q grad_r α α
        (1 / 1000) 2 2 1 (1 / 2) (1 / 2) 0 1 1 rfl t, ih, eldaStep_fst]
      have hnotu : ¬ uCond (smoothedObj f q 1) (fun z ↦ id z + grad_r 1 z) 2 2
          ((999 / 1000 : ℝ) ^ t)
          (eldaUpdateU id (grad_r 1) (α t) (α t) ((999 / 1000 : ℝ) ^ t)) := by
        rw [show eldaUpdateU id (grad_r 1) (α t) (α t) ((999 / 1000 : ℝ) ^ t) = 0 by
            simp [eldaUpdateU_apply, grad_r, α], uCond_iff]
        intro ⟨h1, _⟩
        have hpos : (0 : ℝ) < (999 / 1000 : ℝ) ^ t := by positivity
        simp only [id_eq, grad_r, add_zero, zero_sub, norm_neg, Real.norm_eq_abs,
          abs_of_pos hpos] at h1
        linarith
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hnotu, hcnt0 _, pow_zero, mul_one]
      simp only [id_eq, grad_r, add_zero, smul_eq_mul]; rw [pow_succ']; ring
  rintro ⟨hex, hbd⟩
  have hnot_lt : ∀ t : ℕ, t ≤ 36 →
      ¬ ‖id (eldaSeq f id q grad_r α α (1 / 1000) 2 2 1 (1 / 2) (1 / 2) 0 1 1 (t + 1)).1 +
          grad_r 1 (eldaSeq f id q grad_r α α (1 / 1000) 2 2 1 (1 / 2) (1 / 2) 0 1 1 (t + 1)).1‖
        < (1 / 2 : ℝ) := fun t ht ↦ by
    rw [hseq (t + 1)]
    simp only [id_eq, grad_r, add_zero, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (999 / 1000 : ℝ) ^ (t + 1))]
    have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -(1 / 1000)) (t + 1)
    rw [show (1 : ℝ) + (-(1 / 1000 : ℝ)) = 999 / 1000 by norm_num] at hbern
    have ht_real : ((t + 1 : ℕ) : ℝ) ≤ 37 := by exact_mod_cast Nat.succ_le_succ ht
    linarith
  have hge37 : 37 ≤ @Nat.find _ (Classical.decPred _) hex := by
    by_contra! hlt
    exact hnot_lt _ (by omega) (@Nat.find_spec _ (Classical.decPred _) hex)
  have hrhs : literalConst 1 2 2 1 (1 / 2) 1 *
      (smoothedObj f q 1 1 - 0 + ((1 : ℕ) : ℝ) * 1 / 2) / (1 / 2 : ℝ) ^ 2 = 36 := by
    simp only [literalConst_apply, hsm_obj, f, norm_one]; norm_num
  have h37 : (37 : ℝ) ≤ (@Nat.find _ (Classical.decPred _) hex : ℝ) := by exact_mod_cast hge37
  linarith

end AlgorithmAndLemma2

end Papers.arxiv_2603_07831
