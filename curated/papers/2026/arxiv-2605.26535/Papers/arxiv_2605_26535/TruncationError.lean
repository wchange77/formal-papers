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

public import Papers.arxiv_2605_26535.Defs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncation Error Reduction, Cross-Scale Coherence PDE, and Shortcut Comparison

This module formalizes the theoretical analysis of trajectory acceleration, multi-step Euler
discretization error, the cross-scale coherence partial differential equation, and the comparison
between Recursive Flow Matching and Shortcut Models from `arXiv:2605.26535v1`.

## Main declarations

* `Papers.arxiv_2605_26535.temporalVelocityDeriv`,
  `Papers.arxiv_2605_26535.spatialVelocityJacobian`,
  `Papers.arxiv_2605_26535.scaleVelocityDeriv`,
  `Papers.arxiv_2605_26535.advectiveAcceleration`,
  `Papers.arxiv_2605_26535.trajectoryAcceleration`: the partial derivatives
  $\partial_t v_\theta(x, t, 1)$, $\nabla_x v_\theta(x, t, 1)$, $\partial_\alpha v_\theta(x, t, 1)$,
  advective term $(\nabla_x v_\theta) v_\theta$, and total trajectory acceleration
  $\mathbf{a}(x, t) = \partial_t v_\theta(x, t, 1)
  + (\nabla_x v_\theta(x, t, 1)) v_\theta(x, t, 1)$.
* `Papers.arxiv_2605_26535.hasDerivAt_velocity_along_trajectory`: chain-rule identity showing
  that along any solution $\dot{\psi}(t) = v_\theta(\psi(t), t, 1)$, the second derivative
  $\ddot{\psi}(t)$ equals $\mathbf{a}(\psi(t), t)$.
* `Papers.arxiv_2605_26535.norm_euler_local_truncation_le`: single-step Euler local truncation
  error bound $\|\psi(s + h) - (\psi(s) + h v_\theta(\psi(s), s, 1))\| \le \frac{h^2}{2} A$.
* `Papers.arxiv_2605_26535.euler_truncation_error_bound`,
  `Papers.arxiv_2605_26535.euler_truncation_error_bound_sSup`: global $K$-step Euler truncation
  error bound (`thm:truncation`, `eq:euler`):
  $$\|\psi(1) - \hat{\psi}_1\| \le \frac{h}{2} \frac{e^L - 1}{L}
    \sup_{t \in [0, 1]} \|\mathbf{a}(\psi_t, t)\|$$
  where $h = 1 / K$ and $L = \sup_{t \in [0, 1], x} \|\nabla_x v_\theta(x, t, 1)\|_{\mathrm{op}}$.
* `Papers.arxiv_2605_26535.consistencyResidualEps`,
  `Papers.arxiv_2605_26535.hasDerivAt_consistencyResidualEps_zero`,
  `Papers.arxiv_2605_26535.crossScale_coherence_pde`: Taylor expansion of the consistency residual
  at $\alpha = 1 - \epsilon$ and derivation of the cross-scale coherence condition
  $t \, \partial_t v_\theta(x, t, 1) + v_\theta(x, t, 1) = \partial_\alpha v_\theta(x, t, 1)$
  (`eq:pde`, `eq:recfm-infinitesimal`), together with the resulting bounds on
  $\|\partial_t v_\theta(x, t, 1)\|$ and $\|\mathbf{a}(x, t)\|$.
* `Papers.arxiv_2605_26535.IsShortcutConsistent`,
  `Papers.arxiv_2605_26535.shortcutResidual`,
  `Papers.arxiv_2605_26535.hasDerivAt_shortcutResidual_zero`,
  `Papers.arxiv_2605_26535.exists_crossScaleConsistent_not_shortcutConsistent`: formalization of
  Shortcut Model compositional consistency (`eq:shortcut-consistency`), its $d \to 0^+$
  infinitesimal expansion involving the spatial Jacobian $(\nabla_x v_\theta) v_\theta$, and the
  structural separation between RecFM and Shortcut consistency.

## Source correspondence

* `sec/03method.tex:105-116` (`thm:truncation`, `eq:euler`, `eq:pde`) and
  `appendix/02Additional_Proof.tex:65-78`: truncation error reduction via trajectory straightening,
  discrete Grönwall Euler bound, Taylor expansion of the cross-scale consistency residual, and
  cross-scale coherence PDE.
* `appendix/08shortcut.tex:4-25` (`app:shortcut-recfm`,
  `eq:shortcut-consistency`, `eq:recfm-consistency`,
  `eq:recfm-infinitesimal`): Shortcut Models vs. RecFM consistency conditions, structural
  separation, and infinitesimal Taylor expansions.
-/

public section

namespace Papers.arxiv_2605_26535

/-! ### Section 3.3: Trajectory Acceleration and Chain-Rule Decomposition -/

section TrajectoryAcceleration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Temporal partial derivative $\partial_t v_\theta(x, t, 1)$ of the primary velocity field at
scale $\alpha = 1$. -/
noncomputable def temporalVelocityDeriv (v : VelocityField E) (x : E) (t : ℝ) : E :=
  deriv (fun s : ℝ ↦ v x s 1) t

theorem temporalVelocityDeriv_def (v : VelocityField E) (x : E) (t : ℝ) :
    temporalVelocityDeriv v x t = deriv (fun s : ℝ ↦ v x s 1) t := by
  rfl

/-- Spatial Fréchet derivative (Jacobian) $\nabla_x v_\theta(x, t, 1) \in \mathcal{L}(E, E)$ of the
primary velocity field at scale $\alpha = 1$. -/
noncomputable def spatialVelocityJacobian (v : VelocityField E) (x : E) (t : ℝ) : E →L[ℝ] E :=
  fderiv ℝ (fun y : E ↦ v y t 1) x

theorem spatialVelocityJacobian_def (v : VelocityField E) (x : E) (t : ℝ) :
    spatialVelocityJacobian v x t = fderiv ℝ (fun y : E ↦ v y t 1) x := by
  rfl

/-- Scale partial derivative $\partial_\alpha v_\theta(x, t, 1)$ of the velocity network at
$\alpha = 1$. -/
noncomputable def scaleVelocityDeriv (v : VelocityField E) (x : E) (t : ℝ) : E :=
  deriv (fun α : ℝ ↦ v x t α) 1

theorem scaleVelocityDeriv_def (v : VelocityField E) (x : E) (t : ℝ) :
    scaleVelocityDeriv v x t = deriv (fun α : ℝ ↦ v x t α) 1 := by
  rfl

/-- Advective component $(\nabla_x v_\theta(x, t, 1)) v_\theta(x, t, 1)$ of the trajectory
acceleration (`sec/03method.tex:107,111`). -/
noncomputable def advectiveAcceleration (v : VelocityField E) (x : E) (t : ℝ) : E :=
  spatialVelocityJacobian v x t (v x t 1)

theorem advectiveAcceleration_def (v : VelocityField E) (x : E) (t : ℝ) :
    advectiveAcceleration v x t = spatialVelocityJacobian v x t (v x t 1) := by
  rfl

/-- Total trajectory acceleration
$\mathbf{a}(x, t) = \partial_t v_\theta(x, t, 1) + (\nabla_x v_\theta(x, t, 1)) v_\theta(x, t, 1)$
decomposed into temporal and advective components (`sec/03method.tex:107,111`). -/
noncomputable def trajectoryAcceleration (v : VelocityField E) (x : E) (t : ℝ) : E :=
  temporalVelocityDeriv v x t + advectiveAcceleration v x t

theorem trajectoryAcceleration_def (v : VelocityField E) (x : E) (t : ℝ) :
    trajectoryAcceleration v x t =
      temporalVelocityDeriv v x t + advectiveAcceleration v x t := by
  rfl

/-- Triangle-inequality bound decomposing the trajectory acceleration norm into the temporal
derivative norm and the operator-norm advective bound:
$\|\mathbf{a}(x, t)\| \le \|\partial_t v_\theta(x, t, 1)\|
+ \|\nabla_x v_\theta(x, t, 1)\|_{\mathrm{op}} \|v_\theta(x, t, 1)\|$. -/
theorem norm_trajectoryAcceleration_le (v : VelocityField E) (x : E) (t : ℝ) :
    ‖trajectoryAcceleration v x t‖ ≤
      ‖temporalVelocityDeriv v x t‖ + ‖spatialVelocityJacobian v x t‖ * ‖v x t 1‖ := by
  calc
    ‖trajectoryAcceleration v x t‖
      ≤ ‖temporalVelocityDeriv v x t‖ + ‖advectiveAcceleration v x t‖ :=
      norm_add_le _ _
    _ ≤ ‖temporalVelocityDeriv v x t‖ + ‖spatialVelocityJacobian v x t‖ * ‖v x t 1‖ := by
      gcongr
      exact ContinuousLinearMap.le_opNorm (spatialVelocityJacobian v x t) (v x t 1)

/-- Along any differentiable trajectory $\psi : \mathbb{R} \to E$ satisfying the primary flow ODE
$\dot{\psi}(t) = v_\theta(\psi(t), t, 1)$, if $(y, s) \mapsto v_\theta(y, s, 1)$ is Fréchet
differentiable at $(\psi(t), t)$, then the time derivative of the velocity $s \mapsto
v_\theta(\psi(s), s, 1)$ (i.e. the trajectory acceleration $\ddot{\psi}(t)$) equals
$\mathbf{a}(\psi(t), t) = \partial_t v_\theta(\psi(t), t, 1) +
(\nabla_x v_\theta(\psi(t), t, 1)) v_\theta(\psi(t), t, 1)$. -/
theorem hasDerivAt_velocity_along_trajectory (v : VelocityField E) (ψ : ℝ → E) (t : ℝ)
    (hψ : HasDerivAt ψ (v (ψ t) t 1) t)
    (hv : DifferentiableAt ℝ (fun p : E × ℝ ↦ v p.1 p.2 1) (ψ t, t)) :
    HasDerivAt (fun s : ℝ ↦ v (ψ s) s 1) (trajectoryAcceleration v (ψ t) t) t := by
  let F : E × ℝ → E := fun p ↦ v p.1 p.2 1
  set L := fderiv ℝ F (ψ t, t)
  have hFL : HasFDerivAt F L (ψ t, t) := hv.hasFDerivAt
  have hx : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) (ψ t) :=
    (hasFDerivAt_id (ψ t)).prodMk (hasFDerivAt_const t (ψ t))
  have hvx := hFL.comp (ψ t) hx
  have hjac : spatialVelocityJacobian v (ψ t) t = L.comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    hvx.fderiv
  have ht : HasDerivAt (fun s : ℝ ↦ (ψ t, s)) (0, (1 : ℝ)) t :=
    (hasDerivAt_const t (ψ t)).prodMk (hasDerivAt_id t)
  have hvt := hFL.comp_hasDerivAt_of_eq t ht rfl
  have htemp : temporalVelocityDeriv v (ψ t) t = L (0, 1) :=
    hvt.deriv
  have hcurve : HasDerivAt (fun s : ℝ ↦ (ψ s, s)) (v (ψ t) t 1, (1 : ℝ)) t :=
    hψ.prodMk (hasDerivAt_id t)
  have hcomp := hFL.comp_hasDerivAt_of_eq t hcurve rfl
  have hsplit : (v (ψ t) t 1, (1 : ℝ)) = (0, (1 : ℝ)) + (v (ψ t) t 1, (0 : ℝ)) := by
    ext <;> simp
  have hL : L (v (ψ t) t 1, 1) = trajectoryAcceleration v (ψ t) t := by
    rw [hsplit, map_add, trajectoryAcceleration, htemp, advectiveAcceleration, hjac]
    rfl
  rw [hL] at hcomp
  exact hcomp

/-- For any constant scaled velocity field $v(x, t, \alpha) = \alpha v^*$, the trajectory
acceleration vanishes identically. -/
@[simp]
theorem trajectoryAcceleration_const (vStar : E) (x : E) (t : ℝ) :
    trajectoryAcceleration (fun _ _ α ↦ α • vStar) x t = 0 := by
  have ht : temporalVelocityDeriv (fun _ _ α ↦ α • vStar) x t = 0 := by
    dsimp [temporalVelocityDeriv]
    exact deriv_const t ((1 : ℝ) • vStar)
  have hx : spatialVelocityJacobian (fun _ _ α ↦ α • vStar) x t = 0 := by
    dsimp [spatialVelocityJacobian]
    exact fderiv_const_apply ((1 : ℝ) • vStar)
  simp [trajectoryAcceleration, advectiveAcceleration, ht, hx]

end TrajectoryAcceleration

/-! ### Section 3.3 & Appendix B: Local and Global $K$-Step Euler Truncation Error Bound -/

section EulerTruncationError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Single-Step Euler Local Truncation Error Bound**: If $\psi : \mathbb{R} \to E$ satisfies
$\dot{\psi}(u) = v_\theta(\psi(u), u, 1)$ and $\ddot{\psi}(u) = \mathbf{a}(\psi(u), u)$ on
$[s, s + h]$ ($h \ge 0$) with $\|\mathbf{a}(\psi(u), u)\| \le A$, then the single-step Euler local
truncation error is bounded by $\frac{h^2}{2} A$ (`appendix/02Additional_Proof.tex:67-68`). -/
theorem norm_euler_local_truncation_le (v : VelocityField E) (ψ : ℝ → E) {s h A : ℝ}
    (hh : 0 ≤ h)
    (hψ : ∀ u ∈ Set.Icc s (s + h), HasDerivAt ψ (v (ψ u) u 1) u)
    (ha : ∀ u ∈ Set.Icc s (s + h),
      HasDerivAt (fun r : ℝ ↦ v (ψ r) r 1) (trajectoryAcceleration v (ψ u) u) u)
    (hA : ∀ u ∈ Set.Icc s (s + h), ‖trajectoryAcceleration v (ψ u) u‖ ≤ A) :
    ‖ψ (s + h) - (ψ s + h • v (ψ s) s 1)‖ ≤ (h ^ 2 / 2) * A := by
  have hvel_bound : ∀ u ∈ Set.Icc s (s + h), ‖v (ψ u) u 1 - v (ψ s) s 1‖ ≤ A * (u - s) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu ↦ (ha u hu).hasDerivWithinAt) (fun u hu ↦ ?_)
    exact hA u (Set.Ico_subset_Icc_self hu)
  let f : ℝ → E := fun u ↦ ψ u - ψ s - (u - s) • v (ψ s) s 1
  let f' : ℝ → E := fun u ↦ v (ψ u) u 1 - v (ψ s) s 1
  let B : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * A * (u - s) ^ 2
  let B' : ℝ → ℝ := fun u ↦ A * (u - s)
  have hf_deriv : ∀ u ∈ Set.Icc s (s + h), HasDerivAt f (f' u) u := by
    intro u hu
    have h1 : HasDerivAt (fun r : ℝ ↦ ψ r - ψ s) (v (ψ u) u 1 - 0) u :=
      (hψ u hu).sub (hasDerivAt_const u (ψ s))
    rw [sub_zero] at h1
    have hsub : HasDerivAt (fun r : ℝ ↦ r - s) (1 - 0) u :=
      (hasDerivAt_id u).sub (hasDerivAt_const u s)
    rw [sub_zero] at hsub
    have h2 : HasDerivAt (fun r : ℝ ↦ (r - s) • v (ψ s) s 1) ((1 : ℝ) • v (ψ s) s 1) u :=
      hsub.smul_const (v (ψ s) s 1)
    rw [one_smul] at h2
    exact h1.sub h2
  have hf_cont : ContinuousOn f (Set.Icc s (s + h)) :=
    fun u hu ↦ (hf_deriv u hu).continuousAt.continuousWithinAt
  have hf_right : ∀ u ∈ Set.Ico s (s + h), HasDerivWithinAt f (f' u) (Set.Ici u) u :=
    fun u hu ↦ (hf_deriv u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt
  have hfs : ‖f s‖ ≤ B s := by
    simp [f, B]
  have hB_deriv : ∀ u : ℝ, HasDerivAt B (B' u) u := by
    intro u
    have hsub : HasDerivAt (fun r : ℝ ↦ r - s) (1 - 0) u :=
      (hasDerivAt_id u).sub (hasDerivAt_const u s)
    rw [sub_zero] at hsub
    have hsq : HasDerivAt (fun r : ℝ ↦ (r - s) * (r - s))
        (1 * (u - s) + (u - s) * 1) u :=
      hsub.mul hsub
    have hsq_fun : (fun r : ℝ ↦ (r - s) * (r - s)) = (fun r : ℝ ↦ (r - s) ^ 2) := by
      ext r; ring
    rw [hsq_fun] at hsq
    have hmul : HasDerivAt (fun r : ℝ ↦ ((1 / 2 : ℝ) * A) * (r - s) ^ 2)
        (((1 / 2 : ℝ) * A) * (1 * (u - s) + (u - s) * 1)) u :=
      hsq.const_mul ((1 / 2 : ℝ) * A)
    have hB_val : ((1 / 2 : ℝ) * A) * (1 * (u - s) + (u - s) * 1) = B' u := by
      dsimp [B']; ring
    rw [hB_val] at hmul
    exact hmul
  have hbound : ∀ u ∈ Set.Ico s (s + h), ‖f' u‖ ≤ B' u :=
    fun u hu ↦ hvel_bound u (Set.Ico_subset_Icc_self hu)
  have hsh_mem : s + h ∈ Set.Icc s (s + h) := ⟨le_add_of_nonneg_right hh, le_rfl⟩
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    hf_cont hf_right hfs hB_deriv hbound hsh_mem
  have hfeq : f (s + h) = ψ (s + h) - (ψ s + h • v (ψ s) s 1) := by
    dsimp [f]
    rw [add_sub_cancel_left, sub_sub]
  have hBeq : B (s + h) = (h ^ 2 / 2) * A := by
    dsimp [B]
    ring
  rwa [hfeq, hBeq] at hres

/-- If the spatial Jacobian operator norm satisfies $\|\nabla_x v_\theta(x, t, 1)\|_{\mathrm{op}}
\le L$ for all $x \in E$, then $v_\theta(\cdot, t, 1)$ is $L$-Lipschitz on $E$. -/
theorem norm_velocity_sub_le_of_spatialVelocityJacobian_le (v : VelocityField E) (t L : ℝ)
    (hdiff : ∀ x : E, DifferentiableAt ℝ (fun y : E ↦ v y t 1) x)
    (hL : ∀ x : E, ‖spatialVelocityJacobian v x t‖ ≤ L) (x y : E) :
    ‖v y t 1 - v x t 1‖ ≤ L * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun z _ ↦ hdiff z) (fun z _ ↦ hL z) convex_univ (Set.mem_univ x) (Set.mem_univ y)

/-- Closed-form geometric-series bound for the discrete Grönwall recurrence when $a > 0$:
$b \sum_{j=0}^{k-1} (1 + a)^j = b \frac{(1 + a)^k - 1}{a} \le b \frac{e^{k a} - 1}{a}$. -/
private lemma geom_sum_le_exp_div {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) :
    b * (∑ j ∈ Finset.range k, (1 + a) ^ j) ≤ b * ((Real.exp ((k : ℝ) * a) - 1) / a) := by
  have hne : 1 + a ≠ 1 := by linarith
  have hsum : (∑ j ∈ Finset.range k, (1 + a) ^ j) = ((1 + a) ^ k - 1) / a := by
    have hg := geom_sum_eq hne k
    simpa [add_sub_cancel_left] using hg
  rw [hsum]
  gcongr
  have hexp1 : 1 + a ≤ Real.exp a := by
    linarith [Real.add_one_le_exp a]
  have hpow : (1 + a) ^ k ≤ (Real.exp a) ^ k :=
    pow_le_pow_left₀ (by linarith) hexp1 k
  have hexp_mul : (Real.exp a) ^ k = Real.exp ((k : ℝ) * a) := by
    rw [← Real.exp_nat_mul]
  linarith

/-- Stepwise error bound for the $k$-th step of uniform forward Euler integration with step size
$h \ge 0$:
$$\|\psi(k h) - \hat{\psi}_k\| \le \frac{h^2}{2} A \sum_{j=0}^{k-1} (1 + h L)^j.$$ -/
theorem norm_forwardEulerTrajectory_sub_le_geom_sum (v : VelocityField E) (ψ : ℝ → E)
    {h L A : ℝ} {K : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) ((K : ℝ) * h), HasDerivAt ψ (v (ψ t) t 1) t)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) ((K : ℝ) * h),
      HasDerivAt (fun r : ℝ ↦ v (ψ r) r 1) (trajectoryAcceleration v (ψ t) t) t)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) ((K : ℝ) * h), ‖trajectoryAcceleration v (ψ t) t‖ ≤ A)
    (hLip : ∀ t ∈ Set.Icc (0 : ℝ) ((K : ℝ) * h), ∀ x y : E, ‖v y t 1 - v x t 1‖ ≤ L * ‖y - x‖) :
    ∀ k ≤ K,
      ‖ψ ((k : ℝ) * h) - forwardEulerTrajectory v (ψ 0) h k‖ ≤
        (h ^ 2 / 2 * A) * ∑ j ∈ Finset.range k, (1 + h * L) ^ j := by
  intro k hk
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk_le : k ≤ K := Nat.le_of_succ_le hk
    have ihk := ih hk_le
    set yk := forwardEulerTrajectory v (ψ 0) h k
    set tk := (k : ℝ) * h
    have htk_nonneg : 0 ≤ tk := mul_nonneg (Nat.cast_nonneg k) hh
    have htk1_le : tk + h ≤ (K : ℝ) * h := by
      have : ((k + 1 : ℕ) : ℝ) * h ≤ (K : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh
      push_cast at this
      linarith
    have hsub_Icc : Set.Icc tk (tk + h) ⊆ Set.Icc (0 : ℝ) ((K : ℝ) * h) := by
      intro u hu
      exact ⟨htk_nonneg.trans hu.1, hu.2.trans htk1_le⟩
    have hloc : ‖ψ (tk + h) - (ψ tk + h • v (ψ tk) tk 1)‖ ≤ (h ^ 2 / 2) * A :=
      norm_euler_local_truncation_le v ψ hh
        (fun u hu ↦ hψ u (hsub_Icc hu))
        (fun u hu ↦ ha u (hsub_Icc hu))
        (fun u hu ↦ hA u (hsub_Icc hu))
    have htk_mem : tk ∈ Set.Icc (0 : ℝ) ((K : ℝ) * h) :=
      hsub_Icc ⟨le_rfl, le_add_of_nonneg_right hh⟩
    have hlip_step : ‖v (ψ tk) tk 1 - v yk tk 1‖ ≤ L * ‖ψ tk - yk‖ :=
      hLip tk htk_mem yk (ψ tk)
    have h_next : ((k + 1 : ℕ) : ℝ) * h = tk + h := by
      dsimp [tk]; push_cast; ring
    rw [h_next, forwardEulerTrajectory_succ]
    have hdecomp :
        ψ (tk + h) - (yk + h • v yk tk 1) =
          (ψ tk - yk) + h • (v (ψ tk) tk 1 - v yk tk 1) +
            (ψ (tk + h) - (ψ tk + h • v (ψ tk) tk 1)) := by
      rw [smul_sub]
      abel
    have htri1 := norm_add_le
      ((ψ tk - yk) + h • (v (ψ tk) tk 1 - v yk tk 1))
      (ψ (tk + h) - (ψ tk + h • v (ψ tk) tk 1))
    have htri2 := norm_add_le (ψ tk - yk) (h • (v (ψ tk) tk 1 - v yk tk 1))
    rw [← hdecomp] at htri1
    have hnorm2 : ‖h • (v (ψ tk) tk 1 - v yk tk 1)‖ ≤ h * (L * ‖ψ tk - yk‖) := by
      rw [norm_smul, Real.norm_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left hlip_step hh
    have hstep_rec :
        ‖ψ (tk + h) - (yk + h • v yk tk 1)‖ ≤
          (1 + h * L) * ‖ψ tk - yk‖ + (h ^ 2 / 2 * A) := by
      linarith
    have h1hL : 0 ≤ 1 + h * L := by positivity
    have hmul_ih :
        (1 + h * L) * ‖ψ tk - yk‖ ≤
          (1 + h * L) * ((h ^ 2 / 2 * A) * ∑ j ∈ Finset.range k, (1 + h * L) ^ j) :=
      mul_le_mul_of_nonneg_left ihk h1hL
    rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one]
    have hsum_shift :
        (1 + h * L) * ((h ^ 2 / 2 * A) * ∑ j ∈ Finset.range k, (1 + h * L) ^ j) =
          (h ^ 2 / 2 * A) * ∑ j ∈ Finset.range k, (1 + h * L) ^ (j + 1) := by
      rw [mul_left_comm (1 + h * L) (h ^ 2 / 2 * A), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [pow_succ']
    linarith

/-- **Truncation Error Reduction via Trajectory Straightening, Part (i)** (`\label{thm:truncation}`,
`\label{eq:euler}`, `sec/03method.tex:105-111`, `appendix/02Additional_Proof.tex:66-68`):
For an exact primary trajectory $\psi : \mathbb{R} \to E$ of $\dot{\psi}_t = v_\theta(\psi_t, t, 1)$
on $[0, 1]$ with spatial Jacobian operator norm bounded by
$L \ge \|\nabla_x v_\theta(x, t, 1)\|_{\mathrm{op}}$ ($L > 0$) and trajectory acceleration bounded
by $A \ge \|\mathbf{a}(\psi_t, t)\|$ on $[0, 1]$, the $K$-step forward Euler approximation
$\hat{\psi}_1$ with step size $h = 1 / K$ ($K \ge 1$) satisfies
$$\|\psi(1) - \hat{\psi}_1\| \le \frac{h}{2} \frac{e^L - 1}{L} A.$$ -/
theorem euler_truncation_error_bound (v : VelocityField E) (ψ : ℝ → E)
    {K : ℕ} (hK : 1 ≤ K) {L A : ℝ} (hL : 0 < L) (hA_nonneg : 0 ≤ A)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (v (ψ t) t 1) t)
    (hv_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun p : E × ℝ ↦ v p.1 p.2 1) (ψ t, t))
    (hx_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, DifferentiableAt ℝ (fun y : E ↦ v y t 1) x)
    (hL_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖spatialVelocityJacobian v x t‖ ≤ L)
    (hA_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖trajectoryAcceleration v (ψ t) t‖ ≤ A) :
    let h := (1 : ℝ) / (K : ℝ)
    ‖ψ 1 - forwardEulerTrajectory v (ψ 0) h K‖ ≤
      (h / 2) * ((Real.exp L - 1) / L) * A := by
  intro h
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hh_pos : 0 < h := div_pos one_pos hK_pos
  have hKh : (K : ℝ) * h = 1 := mul_one_div_cancel hK_pos.ne'
  have ha : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ v (ψ r) r 1) (trajectoryAcceleration v (ψ t) t) t :=
    fun t ht ↦ hasDerivAt_velocity_along_trajectory v ψ t (hψ t ht) (hv_diff t ht)
  have hLip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : E, ‖v y t 1 - v x t 1‖ ≤ L * ‖y - x‖ :=
    fun t ht x y ↦
      norm_velocity_sub_le_of_spatialVelocityJacobian_le v t L (hx_diff t ht) (hL_bound t ht) x y
  have hgeom := norm_forwardEulerTrajectory_sub_le_geom_sum v ψ hh_pos.le hL.le
    (by rwa [hKh]) (by rwa [hKh]) (by rwa [hKh]) (by rwa [hKh]) K le_rfl
  rw [hKh] at hgeom
  have hb_nonneg : 0 ≤ h ^ 2 / 2 * A := by positivity
  have hexp := geom_sum_le_exp_div (mul_pos hh_pos hL) hb_nonneg K
  have hK_mul : (K : ℝ) * (h * L) = L := by
    rw [← mul_assoc, hKh, one_mul]
  rw [hK_mul] at hexp
  have halg : (h ^ 2 / 2 * A) * ((Real.exp L - 1) / (h * L)) =
      (h / 2) * ((Real.exp L - 1) / L) * A := by
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
  linarith

/-- Supremum version of `euler_truncation_error_bound` stated directly with
$\sup_{t \in [0, 1]} \|\mathbf{a}(\psi_t, t)\|$ (`\label{eq:euler}`, `sec/03method.tex:109`). -/
theorem euler_truncation_error_bound_sSup (v : VelocityField E) (ψ : ℝ → E)
    {K : ℕ} (hK : 1 ≤ K) {L : ℝ} (hL : 0 < L)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (v (ψ t) t 1) t)
    (hv_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun p : E × ℝ ↦ v p.1 p.2 1) (ψ t, t))
    (hx_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, DifferentiableAt ℝ (fun y : E ↦ v y t 1) x)
    (hL_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖spatialVelocityJacobian v x t‖ ≤ L)
    (hbdd : BddAbove ((fun t : ℝ ↦ ‖trajectoryAcceleration v (ψ t) t‖) '' Set.Icc (0 : ℝ) 1)) :
    let h := (1 : ℝ) / (K : ℝ)
    ‖ψ 1 - forwardEulerTrajectory v (ψ 0) h K‖ ≤
      (h / 2) * ((Real.exp L - 1) / L) *
        sSup ((fun t : ℝ ↦ ‖trajectoryAcceleration v (ψ t) t‖) '' Set.Icc (0 : ℝ) 1) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hA_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖trajectoryAcceleration v (ψ t) t‖ ≤
        sSup ((fun t : ℝ ↦ ‖trajectoryAcceleration v (ψ t) t‖) '' Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ le_csSup hbdd (Set.mem_image_of_mem _ ht)
  have hA_nonneg :
      0 ≤ sSup ((fun t : ℝ ↦ ‖trajectoryAcceleration v (ψ t) t‖) '' Set.Icc (0 : ℝ) 1) :=
    (norm_nonneg _).trans (hA_bound 0 h0_mem)
  exact euler_truncation_error_bound v ψ hK hL hA_nonneg hψ hv_diff hx_diff hL_bound hA_bound

/-- Zero-Lipschitz limit case ($L = 0$, corresponding to $\lim_{L \to 0^+} \frac{e^L - 1}{L} = 1$)
of the $K$-step forward Euler truncation error bound (`\label{thm:truncation}`, `\label{eq:euler}`):
when the spatial Jacobian vanishes identically on $[0, 1]$,
$\|\psi(1) - \hat{\psi}_1\| \le \frac{h}{2} A$. -/
theorem euler_truncation_error_bound_zero_lip (v : VelocityField E) (ψ : ℝ → E)
    {K : ℕ} (hK : 1 ≤ K) {A : ℝ}
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (v (ψ t) t 1) t)
    (hv_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun p : E × ℝ ↦ v p.1 p.2 1) (ψ t, t))
    (hx_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, DifferentiableAt ℝ (fun y : E ↦ v y t 1) x)
    (hL0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, spatialVelocityJacobian v x t = 0)
    (hA_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖trajectoryAcceleration v (ψ t) t‖ ≤ A) :
    let h := (1 : ℝ) / (K : ℝ)
    ‖ψ 1 - forwardEulerTrajectory v (ψ 0) h K‖ ≤ (h / 2) * A := by
  intro h
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hh_pos : 0 < h := div_pos one_pos hK_pos
  have hKh : (K : ℝ) * h = 1 := mul_one_div_cancel hK_pos.ne'
  have ha : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ v (ψ r) r 1) (trajectoryAcceleration v (ψ t) t) t :=
    fun t ht ↦ hasDerivAt_velocity_along_trajectory v ψ t (hψ t ht) (hv_diff t ht)
  have hLip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : E, ‖v y t 1 - v x t 1‖ ≤ (0 : ℝ) * ‖y - x‖ :=
    fun t ht x y ↦ norm_velocity_sub_le_of_spatialVelocityJacobian_le v t 0
      (hx_diff t ht) (fun z ↦ by rw [hL0 t ht z, norm_zero]) x y
  have hgeom := norm_forwardEulerTrajectory_sub_le_geom_sum v ψ hh_pos.le le_rfl
    (by rwa [hKh]) (by rwa [hKh]) (by rwa [hKh]) (by rwa [hKh]) K le_rfl
  rw [hKh] at hgeom
  simp only [mul_zero, add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hgeom
  have halg : h ^ 2 / 2 * A * (K : ℝ) = (h / 2) * A := by
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    dsimp [h]
    field_simp
  linarith

/-- Literal supremum-Lipschitz form of Theorem 3.1 (`\label{thm:truncation}`, `\label{eq:euler}`,
`sec/03method.tex:109-111`), setting
$L = \sup_{(t, x) \in [0, 1] \times E} \|\nabla_x v_\theta(x, t, 1)\|_{\mathrm{op}}$. -/
theorem euler_truncation_error_bound_sSup_lip (v : VelocityField E) (ψ : ℝ → E)
    {K : ℕ} (hK : 1 ≤ K)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (v (ψ t) t 1) t)
    (hv_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun p : E × ℝ ↦ v p.1 p.2 1) (ψ t, t))
    (hx_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, DifferentiableAt ℝ (fun y : E ↦ v y t 1) x)
    (hL_bdd : BddAbove
      ((fun p : ℝ × E ↦ ‖spatialVelocityJacobian v p.2 p.1‖) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)))
    (hL_pos : 0 < sSup
      ((fun p : ℝ × E ↦ ‖spatialVelocityJacobian v p.2 p.1‖) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)))
    (hA_bdd : BddAbove ((fun t : ℝ ↦ ‖trajectoryAcceleration v (ψ t) t‖) '' Set.Icc (0 : ℝ) 1)) :
    let h := (1 : ℝ) / (K : ℝ)
    let L := sSup
      ((fun p : ℝ × E ↦ ‖spatialVelocityJacobian v p.2 p.1‖) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    ‖ψ 1 - forwardEulerTrajectory v (ψ 0) h K‖ ≤
      (h / 2) * ((Real.exp L - 1) / L) *
        sSup ((fun t : ℝ ↦ ‖trajectoryAcceleration v (ψ t) t‖) '' Set.Icc (0 : ℝ) 1) := by
  refine euler_truncation_error_bound_sSup v ψ hK hL_pos hψ hv_diff hx_diff ?_ hA_bdd
  intro t ht x
  exact le_csSup hL_bdd ⟨(t, x), ⟨ht, Set.mem_univ x⟩, rfl⟩

end EulerTruncationError

/-! ### Section 3.3 & Appendix B/H: Cross-Scale Coherence PDE via Taylor Expansion -/

section CrossScaleCoherencePDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $\epsilon$-parameterized cross-scale consistency residual
$R(\epsilon) = v_\theta(x, t / (1 - \epsilon), 1 - \epsilon) - (1 - \epsilon) v_\theta(x, t, 1)$
around scale $\alpha = 1 - \epsilon$ (`appendix/02Additional_Proof.tex:70-75`,
`appendix/08shortcut.tex:16-19`). -/
noncomputable def consistencyResidualEps (v : VelocityField E) (x : E) (t ε : ℝ) : E :=
  v x (t / (1 - ε)) (1 - ε) - (1 - ε) • v x t 1

theorem consistencyResidualEps_def (v : VelocityField E) (x : E) (t ε : ℝ) :
    consistencyResidualEps v x t ε = v x (t / (1 - ε)) (1 - ε) - (1 - ε) • v x t 1 := by
  rfl

@[simp]
theorem consistencyResidualEps_zero (v : VelocityField E) (x : E) (t : ℝ) :
    consistencyResidualEps v x t 0 = 0 := by
  simp [consistencyResidualEps]

/-- **First-Order Taylor Expansion of the Cross-Scale Consistency Residual**
(`appendix/02Additional_Proof.tex:70-76`, `appendix/08shortcut.tex:16-20`):
If $(s, \alpha) \mapsto v_\theta(x, s, \alpha)$ is Fréchet differentiable at $(t, 1)$, then the
derivative at $\epsilon = 0$ of the consistency residual
$v_\theta(x, t / (1 - \epsilon), 1 - \epsilon) - (1 - \epsilon) v_\theta(x, t, 1)$ is
$$t \, \partial_t v_\theta(x, t, 1) + v_\theta(x, t, 1) - \partial_\alpha v_\theta(x, t, 1).$$ -/
theorem hasDerivAt_consistencyResidualEps_zero (v : VelocityField E) (x : E) (t : ℝ)
    (hv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ v x p.1 p.2) (t, 1)) :
    HasDerivAt (consistencyResidualEps v x t)
      (t • temporalVelocityDeriv v x t + v x t 1 - scaleVelocityDeriv v x t) 0 := by
  let G : ℝ × ℝ → E := fun p ↦ v x p.1 p.2
  set M := fderiv ℝ G (t, 1)
  have hM : HasFDerivAt G M (t, 1) := hv.hasFDerivAt
  have ht_path : HasDerivAt (fun s : ℝ ↦ (s, (1 : ℝ))) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℝ))
  have hvt := hM.comp_hasDerivAt_of_eq t ht_path rfl
  have htemp : temporalVelocityDeriv v x t = M (1, 0) :=
    hvt.deriv
  have hα_path : HasDerivAt (fun α : ℝ ↦ (t, α)) (0, 1) 1 :=
    (hasDerivAt_const (1 : ℝ) t).prodMk (hasDerivAt_id (1 : ℝ))
  have hvα := hM.comp_hasDerivAt_of_eq 1 hα_path rfl
  have hscale : scaleVelocityDeriv v x t = M (0, 1) :=
    hvα.deriv
  have h1sub : HasDerivAt (fun ε : ℝ ↦ 1 - ε) (-1) 0 := by
    have hsub : HasDerivAt (fun ε : ℝ ↦ 1 - ε) (0 - 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    rwa [zero_sub] at hsub
  have hdiv : HasDerivAt (fun ε : ℝ ↦ t / (1 - ε)) t 0 := by
    have hq := (hasDerivAt_const (0 : ℝ) t).div h1sub (by norm_num)
    have hval : (0 * (1 - (0 : ℝ)) - t * -1) / (1 - (0 : ℝ)) ^ 2 = t := by ring
    rwa [hval] at hq
  have hcurve : HasDerivAt (fun ε : ℝ ↦ (t / (1 - ε), 1 - ε)) (t, -1) 0 :=
    hdiv.prodMk h1sub
  have hcurve0 : (t, (1 : ℝ)) = (t / (1 - (0 : ℝ)), 1 - (0 : ℝ)) := by
    ext <;> simp
  have hcomp := hM.comp_hasDerivAt_of_eq 0 hcurve hcurve0
  have hsmul : HasDerivAt (fun ε : ℝ ↦ (1 - ε) • v x t 1) ((-1 : ℝ) • v x t 1) 0 :=
    h1sub.smul_const (v x t 1)
  have hsub : HasDerivAt (consistencyResidualEps v x t) (M (t, -1) - (-1 : ℝ) • v x t 1) 0 :=
    hcomp.sub hsmul
  have hM_split : (t, (-1 : ℝ)) = t • ((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hderiv_eq :
      M (t, -1) - (-1 : ℝ) • v x t 1 =
        t • temporalVelocityDeriv v x t + v x t 1 - scaleVelocityDeriv v x t := by
    rw [hM_split, map_sub, map_smul, ← htemp, ← hscale, neg_one_smul, sub_neg_eq_add,
      sub_add_eq_add_sub]
  rwa [hderiv_eq] at hsub

/-- **Truncation Error Reduction via Trajectory Straightening, Part (ii): Cross-Scale Coherence
PDE** (`\label{thm:truncation}`, `\label{eq:pde}`, `\label{eq:recfm-infinitesimal}`,
`sec/03method.tex:111-115`, `appendix/02Additional_Proof.tex:70-77`,
`appendix/08shortcut.tex:16-20`):
If $v_\theta$ satisfies cross-scale consistency on the physical domain
($v_\theta(x, t / \alpha, \alpha) = \alpha v_\theta(x, t, 1)$ for $\alpha \in (0, 1]$ and
$t \in [0, \alpha]$) and $(s, \alpha) \mapsto v_\theta(x, s, \alpha)$ is differentiable at
$(t, 1)$ for $t \in [0, 1)$, then $v_\theta$ satisfies the cross-scale coherence partial
differential equation
$$t \, \partial_t v_\theta(x, t, 1) + v_\theta(x, t, 1) = \partial_\alpha v_\theta(x, t, 1).$$ -/
theorem crossScale_coherence_pde {v : VelocityField E} (hv_cons : IsCrossScaleConsistent v)
    (x : E) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hv_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ v x p.1 p.2) (t, 1)) :
    t • temporalVelocityDeriv v x t + v x t 1 = scaleVelocityDeriv v x t := by
  have hd1 := (hasDerivAt_consistencyResidualEps_zero v x t hv_diff).hasDerivWithinAt
    (s := Set.Ici (0 : ℝ))
  have hcons := (isCrossScaleConsistent_iff v).mp hv_cons
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hev : consistencyResidualEps v x t =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] fun _ ↦ (0 : E) := by
    filter_upwards [Ico_mem_nhdsGE h1t] with ε hε
    have hα : 1 - ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [ht.1, hε.2], by linarith [hε.1]⟩
    have htα : t ∈ Set.Icc (0 : ℝ) (1 - ε) := ⟨ht.1, by linarith [hε.2]⟩
    dsimp [consistencyResidualEps]
    rw [hcons x (1 - ε) hα t htα, sub_self]
  have hd0 : HasDerivWithinAt (consistencyResidualEps v x t) 0 (Set.Ici (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : E)).congr_of_eventuallyEq hev
      (consistencyResidualEps_zero v x t)
  have heq : t • temporalVelocityDeriv v x t + v x t 1 - scaleVelocityDeriv v x t = 0 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici (0 : ℝ)) hd1 hd0
  exact sub_eq_zero.mp heq

/-- Boundary extension of the cross-scale coherence PDE (`\label{eq:pde}`) to $t = 1$ by left
continuity of the velocity and its partial derivatives on $[0, 1]$. -/
theorem crossScale_coherence_pde_at_one {v : VelocityField E} (hv_cons : IsCrossScaleConsistent v)
    (x : E)
    (hv_diff : ∀ t ∈ Set.Ico (0 : ℝ) 1, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ v x p.1 p.2) (t, 1))
    (hcont_v : ContinuousWithinAt (fun t : ℝ ↦ v x t 1) (Set.Iio 1) 1)
    (hcont_t : ContinuousWithinAt (temporalVelocityDeriv v x) (Set.Iio 1) 1)
    (hcont_a : ContinuousWithinAt (scaleVelocityDeriv v x) (Set.Iio 1) 1) :
    (1 : ℝ) • temporalVelocityDeriv v x 1 + v x 1 1 = scaleVelocityDeriv v x 1 := by
  have hlhs : Filter.Tendsto (fun t : ℝ ↦ t • temporalVelocityDeriv v x t + v x t 1)
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds ((1 : ℝ) • temporalVelocityDeriv v x 1 + v x 1 1)) :=
    (continuousWithinAt_id.smul hcont_t).add hcont_v
  have hev : (fun t : ℝ ↦ t • temporalVelocityDeriv v x t + v x t 1) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      scaleVelocityDeriv v x := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact crossScale_coherence_pde hv_cons x ⟨ht.1.le, ht.2⟩ (hv_diff t ⟨ht.1.le, ht.2⟩)
  exact tendsto_nhds_unique (hlhs.congr' hev) hcont_a

/-- Under the cross-scale coherence PDE (`\label{eq:pde}`), for $t \ne 0$, the temporal derivative
is explicitly determined by the scale derivative and velocity via
$\partial_t v_\theta(x, t, 1) = t^{-1} (\partial_\alpha v_\theta(x, t, 1) - v_\theta(x, t, 1))$. -/
theorem temporalVelocityDeriv_eq_of_crossScale_coherence_pde (v : VelocityField E) (x : E)
    {t : ℝ} (ht : t ≠ 0)
    (hpde : t • temporalVelocityDeriv v x t + v x t 1 = scaleVelocityDeriv v x t) :
    temporalVelocityDeriv v x t = t⁻¹ • (scaleVelocityDeriv v x t - v x t 1) := by
  have h1 : t • temporalVelocityDeriv v x t = scaleVelocityDeriv v x t - v x t 1 :=
    eq_sub_of_add_eq hpde
  rw [← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- Under the cross-scale coherence PDE (`\label{eq:pde}`), for $t > 0$, the temporal derivative
norm is bounded by
$\|\partial_t v_\theta(x, t, 1)\| \le \frac{\|\partial_\alpha v_\theta(x, t, 1)\| +
\|v_\theta(x, t, 1)\|}{t}$ (`sec/03method.tex:115`, `appendix/02Additional_Proof.tex:77`). -/
theorem norm_temporalVelocityDeriv_le_of_crossScale_coherence_pde (v : VelocityField E) (x : E)
    {t : ℝ} (ht : 0 < t)
    (hpde : t • temporalVelocityDeriv v x t + v x t 1 = scaleVelocityDeriv v x t) :
    ‖temporalVelocityDeriv v x t‖ ≤ (‖scaleVelocityDeriv v x t‖ + ‖v x t 1‖) / t := by
  rw [temporalVelocityDeriv_eq_of_crossScale_coherence_pde v x ht.ne' hpde, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), div_eq_inv_mul]
  gcongr
  exact norm_sub_le _ _

/-- Under the cross-scale coherence PDE (`\label{eq:pde}`), for $t > 0$, the total trajectory
acceleration norm is bounded in terms of $\|\partial_\alpha v_\theta(x, t, 1)\|$,
$\|v_\theta(x, t, 1)\|$, and $\|\nabla_x v_\theta(x, t, 1)\|_{\mathrm{op}}$
(`sec/03method.tex:115`). -/
theorem norm_trajectoryAcceleration_le_of_crossScale_coherence_pde (v : VelocityField E) (x : E)
    {t : ℝ} (ht : 0 < t)
    (hpde : t • temporalVelocityDeriv v x t + v x t 1 = scaleVelocityDeriv v x t) :
    ‖trajectoryAcceleration v x t‖ ≤
      (‖scaleVelocityDeriv v x t‖ + ‖v x t 1‖) / t +
        ‖spatialVelocityJacobian v x t‖ * ‖v x t 1‖ := by
  have h1 := norm_trajectoryAcceleration_le v x t
  have h2 := norm_temporalVelocityDeriv_le_of_crossScale_coherence_pde v x ht hpde
  linarith

end CrossScaleCoherencePDE

/-! ### Appendix H: Shortcut Models vs. Recursive Flow Matching -/

section ShortcutComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-hand side $x + 2 d \, v_\theta(x, t, 2 d)$ of the Shortcut Model compositional consistency
condition (`\label{eq:shortcut-consistency}`, `appendix/08shortcut.tex:6`). -/
def shortcutDoubleStep (v : VelocityField E) (x : E) (t d : ℝ) : E :=
  x + (2 * d) • v x t (2 * d)

theorem shortcutDoubleStep_def (v : VelocityField E) (x : E) (t d : ℝ) :
    shortcutDoubleStep v x t d = x + (2 * d) • v x t (2 * d) := by
  rfl

/-- Right-hand side $(x + d \, v_\theta(x, t, d)) + d \, v_\theta(x + d \, v_\theta(x, t, d),
t + d, d)$ of the Shortcut Model compositional consistency condition
(`\label{eq:shortcut-consistency}`, `appendix/08shortcut.tex:6`). -/
def shortcutTwoSingleSteps (v : VelocityField E) (x : E) (t d : ℝ) : E :=
  (x + d • v x t d) + d • v (x + d • v x t d) (t + d) d

theorem shortcutTwoSingleSteps_def (v : VelocityField E) (x : E) (t d : ℝ) :
    shortcutTwoSingleSteps v x t d =
      (x + d • v x t d) + d • v (x + d • v x t d) (t + d) d := by
  rfl

/-- A velocity network $v_\theta(x, t, d)$ satisfies the Shortcut Model compositional consistency
condition (`\label{eq:shortcut-consistency}`, `appendix/08shortcut.tex:5-8`) on the physical
time-step domain if a single step of size $2 d$ equals two consecutive steps of size $d$ for all
$x \in E$, $t \ge 0$, and $d > 0$ with $t + 2 d \le 1$. -/
def IsShortcutConsistent (v : VelocityField E) : Prop :=
  ∀ (x : E) (t d : ℝ), 0 ≤ t → 0 < d → t + 2 * d ≤ 1 →
    shortcutDoubleStep v x t d = shortcutTwoSingleSteps v x t d

theorem isShortcutConsistent_iff (v : VelocityField E) :
    IsShortcutConsistent v ↔
      ∀ (x : E) (t d : ℝ), 0 ≤ t → 0 < d → t + 2 * d ≤ 1 →
        shortcutDoubleStep v x t d = shortcutTwoSingleSteps v x t d := by
  rfl

/-- Normalized velocity residual
$S(d) = v_\theta(x + d \, v_\theta(x, t, d), t + d, d) + v_\theta(x, t, d) - 2 v_\theta(x, t, 2 d)$
of the Shortcut Model compositional condition (`appendix/08shortcut.tex:6,21`). -/
def shortcutResidual (v : VelocityField E) (x : E) (t d : ℝ) : E :=
  v (x + d • v x t d) (t + d) d + v x t d - (2 : ℝ) • v x t (2 * d)

theorem shortcutResidual_def (v : VelocityField E) (x : E) (t d : ℝ) :
    shortcutResidual v x t d =
      v (x + d • v x t d) (t + d) d + v x t d - (2 : ℝ) • v x t (2 * d) := by
  rfl

@[simp]
theorem shortcutResidual_zero (v : VelocityField E) (x : E) (t : ℝ) :
    shortcutResidual v x t 0 = 0 := by
  simp [shortcutResidual, two_smul]

/-- The difference between two single steps of size $d$ and one double step of size $2 d$ is
$d$ times `shortcutResidual v x t d`. -/
theorem shortcutTwoSingleSteps_sub_shortcutDoubleStep (v : VelocityField E) (x : E) (t d : ℝ) :
    shortcutTwoSingleSteps v x t d - shortcutDoubleStep v x t d =
      d • shortcutResidual v x t d := by
  dsimp [shortcutTwoSingleSteps, shortcutDoubleStep, shortcutResidual]
  rw [smul_sub, smul_add, ← mul_smul, mul_comm d 2]
  abel

/-- A velocity network satisfies Shortcut compositional consistency on the physical domain if and
only if `shortcutResidual v x t d = 0` for all $t \ge 0$, $d > 0$ with $t + 2 d \le 1$. -/
theorem isShortcutConsistent_iff_shortcutResidual_eq_zero (v : VelocityField E) :
    IsShortcutConsistent v ↔
      ∀ (x : E) (t d : ℝ), 0 ≤ t → 0 < d → t + 2 * d ≤ 1 → shortcutResidual v x t d = 0 := by
  constructor
  · intro hv x t d ht hd htd
    have hsub : shortcutTwoSingleSteps v x t d - shortcutDoubleStep v x t d = 0 :=
      sub_eq_zero.mpr (hv x t d ht hd htd).symm
    rw [shortcutTwoSingleSteps_sub_shortcutDoubleStep] at hsub
    exact (smul_eq_zero.mp hsub).resolve_left hd.ne'
  · intro hv x t d ht hd htd
    apply eq_of_sub_eq_zero
    rw [← neg_eq_zero, neg_sub, shortcutTwoSingleSteps_sub_shortcutDoubleStep,
      hv x t d ht hd htd, smul_zero]

/-- **Infinitesimal $d \to 0^+$ Expansion of the Shortcut Condition**
(`appendix/08shortcut.tex:21`):
If $(y, s, d) \mapsto v_\theta(y, s, d)$ is Fréchet differentiable at $(x, t, 0)$, then the
first-order Taylor derivative at $d = 0$ of `shortcutResidual v x t` is
$$\partial_t v_\theta(x, t, 0) + (\nabla_x v_\theta(x, t, 0)) v_\theta(x, t, 0)
  - 2 \partial_d v_\theta(x, t, 0),$$
which explicitly couples the constraint to the spatial Jacobian
$(\nabla_x v_\theta) v_\theta$. -/
theorem hasDerivAt_shortcutResidual_zero (v : VelocityField E) (x : E) (t : ℝ)
    (hv : DifferentiableAt ℝ (fun p : E × ℝ × ℝ ↦ v p.1 p.2.1 p.2.2) (x, t, 0)) :
    HasDerivAt (shortcutResidual v x t)
      (deriv (fun s : ℝ ↦ v x s 0) t +
        fderiv ℝ (fun y : E ↦ v y t 0) x (v x t 0) -
        (2 : ℝ) • deriv (fun d : ℝ ↦ v x t d) 0) 0 := by
  let H : E × ℝ × ℝ → E := fun p ↦ v p.1 p.2.1 p.2.2
  set K := fderiv ℝ H (x, t, 0)
  have hK : HasFDerivAt H K (x, t, 0) := hv.hasFDerivAt
  have hx_path : HasFDerivAt (fun y : E ↦ (y, (t, (0 : ℝ))))
      (ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (t, (0 : ℝ)) x)
  have hvx := hK.comp x hx_path
  have hjac : fderiv ℝ (fun y : E ↦ v y t 0) x = K.comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) :=
    hvx.fderiv
  have ht_path : HasDerivAt (fun s : ℝ ↦ (x, (s, (0 : ℝ)))) (0, (1, 0)) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
  have hvt := hK.comp_hasDerivAt_of_eq t ht_path rfl
  have htemp : deriv (fun s : ℝ ↦ v x s 0) t = K (0, (1, 0)) :=
    hvt.deriv
  have hd_path : HasDerivAt (fun d : ℝ ↦ (x, (t, d))) (0, (0, 1)) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
  have hvd : HasDerivAt (fun d : ℝ ↦ v x t d) (K (0, (0, 1))) 0 :=
    hK.comp_hasDerivAt_of_eq 0 hd_path rfl
  have hscale : deriv (fun d : ℝ ↦ v x t d) 0 = K (0, (0, 1)) :=
    hvd.deriv
  have hstep_x : HasDerivAt (fun d : ℝ ↦ x + d • v x t d) (v x t 0) 0 := by
    have hsmul : HasDerivAt (fun d : ℝ ↦ d • v x t d)
        ((0 : ℝ) • K (0, (0, 1)) + (1 : ℝ) • v x t 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul hvd
    rw [zero_smul, one_smul, zero_add] at hsmul
    have hadd : HasDerivAt (fun d : ℝ ↦ x + d • v x t d) (0 + v x t 0) 0 :=
      (hasDerivAt_const (0 : ℝ) x).add hsmul
    rwa [zero_add] at hadd
  have hstep_t : HasDerivAt (fun d : ℝ ↦ t + d) 1 0 := by
    have hadd : HasDerivAt (fun d : ℝ ↦ t + d) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) t).add (hasDerivAt_id (0 : ℝ))
    rwa [zero_add] at hadd
  have hcurve1 : HasDerivAt (fun d : ℝ ↦ (x + d • v x t d, (t + d, d)))
      (v x t 0, (1, 1)) 0 :=
    hstep_x.prodMk (hstep_t.prodMk (hasDerivAt_id (0 : ℝ)))
  have hcurve1_0 : (x, (t, (0 : ℝ))) = (x + (0 : ℝ) • v x t 0, (t + (0 : ℝ), (0 : ℝ))) := by
    ext <;> simp
  have hterm1 : HasDerivAt (fun d : ℝ ↦ v (x + d • v x t d) (t + d) d)
      (K (v x t 0, (1, 1))) 0 :=
    hK.comp_hasDerivAt_of_eq 0 hcurve1 hcurve1_0
  have h2d : HasDerivAt (fun d : ℝ ↦ (2 : ℝ) * d) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hcurve3 : HasDerivAt (fun d : ℝ ↦ (x, (t, (2 : ℝ) * d))) (0, (0, 2)) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_const (0 : ℝ) t).prodMk h2d)
  have hcurve3_0 : (x, (t, (0 : ℝ))) = (x, (t, (2 : ℝ) * (0 : ℝ))) := by
    ext <;> simp
  have hterm3 : HasDerivAt (fun d : ℝ ↦ (2 : ℝ) • v x t (2 * d))
      ((2 : ℝ) • K (0, (0, 2))) 0 :=
    (hK.comp_hasDerivAt_of_eq 0 hcurve3 hcurve3_0).const_smul (2 : ℝ)
  have htot : HasDerivAt (shortcutResidual v x t)
      (K (v x t 0, (1, 1)) + K (0, (0, 1)) - (2 : ℝ) • K (0, (0, 2))) 0 :=
    (hterm1.add hvd).sub hterm3
  have hsplit1 : (v x t 0, ((1 : ℝ), (1 : ℝ))) =
      ((0 : E), ((1 : ℝ), (0 : ℝ))) + (v x t 0, ((0 : ℝ), (0 : ℝ))) +
        ((0 : E), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  have hsplit3 :
      ((0 : E), ((0 : ℝ), (2 : ℝ))) = (2 : ℝ) • ((0 : E), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  have hK_eq :
      K (v x t 0, (1, 1)) + K (0, (0, 1)) - (2 : ℝ) • K (0, (0, 2)) =
        deriv (fun s : ℝ ↦ v x s 0) t +
          fderiv ℝ (fun y : E ↦ v y t 0) x (v x t 0) -
          (2 : ℝ) • deriv (fun d : ℝ ↦ v x t d) 0 := by
    rw [hsplit1, map_add, map_add, hsplit3, map_smul, htemp, hscale, hjac]
    change K (0, (1, 0)) + K (v x t 0, (0, 0)) + K (0, (0, 1)) + K (0, (0, 1)) -
        (2 : ℝ) • (2 : ℝ) • K (0, (0, 1)) =
      K (0, (1, 0)) + K (v x t 0, (0, 0)) - (2 : ℝ) • K (0, (0, 1))
    rw [two_smul, two_smul]
    abel
  rwa [hK_eq] at htot

/-- **Infinitesimal Shortcut PDE** (`appendix/08shortcut.tex:21`):
Under Shortcut compositional consistency (`IsShortcutConsistent`), taking $d \to 0^+$ at any
$t \in [0, 1)$ yields the leading-order spatial-Jacobian constraint
$$\partial_t v_\theta(x, t, 0) + (\nabla_x v_\theta(x, t, 0)) v_\theta(x, t, 0)
  = 2 \, \partial_d v_\theta(x, t, 0).$$ -/
theorem shortcut_infinitesimal_pde {v : VelocityField E} (hv_sc : IsShortcutConsistent v)
    (x : E) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hv_diff : DifferentiableAt ℝ (fun p : E × ℝ × ℝ ↦ v p.1 p.2.1 p.2.2) (x, t, 0)) :
    deriv (fun s : ℝ ↦ v x s 0) t + fderiv ℝ (fun y : E ↦ v y t 0) x (v x t 0) =
      (2 : ℝ) • deriv (fun d : ℝ ↦ v x t d) 0 := by
  have hd1 := (hasDerivAt_shortcutResidual_zero v x t hv_diff).hasDerivWithinAt
    (s := Set.Ici (0 : ℝ))
  have hres := (isShortcutConsistent_iff_shortcutResidual_eq_zero v).mp hv_sc
  have hpos : 0 < (1 - t) / 2 := by linarith [ht.2]
  have hev : shortcutResidual v x t =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] fun _ ↦ (0 : E) := by
    filter_upwards [Ico_mem_nhdsGE hpos] with d hd
    rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
    · exact shortcutResidual_zero v x t
    · exact hres x t d ht.1 hd_pos (by linarith [hd.2])
  have hd0 : HasDerivWithinAt (shortcutResidual v x t) 0 (Set.Ici (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : E)).congr_of_eventuallyEq hev
      (shortcutResidual_zero v x t)
  exact sub_eq_zero.mp ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici (0 : ℝ)) hd1 hd0)

/-- **Structural Separation Between RecFM and Shortcut Consistency** (`appendix/08shortcut.tex:14`):
The linear scale-proportional spatial velocity field $v(x, t, \alpha) = \alpha x$ satisfies RecFM
cross-scale consistency (`IsCrossScaleConsistent`) identically on the entire physical domain and
has non-zero spatial Jacobian $\nabla_x v(x, t, 1) = \mathrm{id} \neq 0$, yet violates Shortcut
compositional consistency (`IsShortcutConsistent`) at the interior step $(t, d) = (0, 1 / 4)$ on
every nontrivial normed space $E$ under every parameterization convention: directly as $v$, as the
unscaled primary velocity $(x, t, d) \mapsto v(x, t, 1)$, and as the scale-normalized RecFM
velocity $(x, t, d) \mapsto d^{-1} v(x, t / d, d)$. -/
theorem exists_crossScaleConsistent_not_shortcutConsistent [Nontrivial E] :
    ∃ v : VelocityField E,
      IsCrossScaleConsistent v ∧
      ¬ IsShortcutConsistent v ∧
      ¬ IsShortcutConsistent (fun x t _ ↦ v x t 1) ∧
      ¬ IsShortcutConsistent (fun x t d ↦ d⁻¹ • v x (t / d) d) ∧
      ∃ x t, spatialVelocityJacobian v x t ≠ 0 := by
  let v : VelocityField E := fun x _ α ↦ α • x
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨v, ?_, ?_, ?_, ?_, x, 0, ?_⟩
  · rw [isCrossScaleConsistent_iff]
    intro y α _ t _
    simp [v]
  · intro hsc
    have h1 := (isShortcutConsistent_iff_shortcutResidual_eq_zero v).mp hsc x 0 (1 / 4)
      le_rfl (by norm_num) (by norm_num)
    have hval : shortcutResidual v x 0 (1 / 4) = (-31 / 64 : ℝ) • x := by
      dsimp [shortcutResidual, v]
      rw [smul_add, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul, ← sub_smul]
      congr 1
      norm_num
    rw [hval, smul_eq_zero] at h1
    exact hx (h1.resolve_left (by norm_num))
  · intro hsc
    have h1 := (isShortcutConsistent_iff_shortcutResidual_eq_zero (fun y t _ ↦ v y t 1)).mp
      hsc x 0 (1 / 4) le_rfl (by norm_num) (by norm_num)
    have hval : shortcutResidual (fun y t _ ↦ v y t 1) x 0 (1 / 4) = (1 / 4 : ℝ) • x := by
      dsimp [shortcutResidual, v]
      module
    rw [hval, smul_eq_zero] at h1
    exact hx (h1.resolve_left (by norm_num))
  · intro hsc
    have h1 := (isShortcutConsistent_iff_shortcutResidual_eq_zero
      (fun y t d ↦ d⁻¹ • v y (t / d) d)).mp hsc x 0 (1 / 4) le_rfl (by norm_num) (by norm_num)
    have hval : shortcutResidual (fun y t d ↦ d⁻¹ • v y (t / d) d) x 0 (1 / 4) =
        (1 / 4 : ℝ) • x := by
      dsimp [shortcutResidual, v]
      simp only [smul_smul]
      have h14 : (1 / 4 : ℝ)⁻¹ * (1 / 4 : ℝ) = 1 := by norm_num
      have h12 : (2 * (1 / 4 : ℝ))⁻¹ * (2 * (1 / 4 : ℝ)) = 1 := by norm_num
      rw [h14, h12]
      module
    rw [hval, smul_eq_zero] at h1
    exact hx (h1.resolve_left (by norm_num))
  · have hjac : spatialVelocityJacobian v x 0 = ContinuousLinearMap.id ℝ E := by
      rw [spatialVelocityJacobian_def]
      have hlin : (fun y : E ↦ v y 0 1) = ⇑(ContinuousLinearMap.id ℝ E) := by
        ext y; simp [v]
      rw [hlin]
      exact (ContinuousLinearMap.id ℝ E).fderiv
    intro hzero
    rw [hjac] at hzero
    have hval := congrArg (fun L ↦ L x) hzero
    simp only [ContinuousLinearMap.id_apply, zero_apply] at hval
    exact hx hval

/-- At a spatially and temporally constant optimal-transport velocity field, straight-line
trajectories simultaneously satisfy RecFM cross-scale consistency (in its scaled parameterization
$v(x, t, \alpha) = \alpha v^*$), the cross-scale coherence PDE (`\label{eq:recfm-infinitesimal}`)
for all $t \in [0, 1]$, and Shortcut compositional consistency (in its step-size parameterization
$v(x, t, d) = v^*$) (`appendix/08shortcut.tex:21`). -/
theorem constVelocity_satisfies_recfm_and_shortcut (vStar : E) :
    IsCrossScaleConsistent (fun _ _ α ↦ α • vStar) ∧
      (∀ (x : E) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        t • temporalVelocityDeriv (fun _ _ α ↦ α • vStar) x t +
          (fun (_ : E) (_ α : ℝ) ↦ α • vStar) x t 1 =
          scaleVelocityDeriv (fun _ _ α ↦ α • vStar) x t) ∧
      IsShortcutConsistent (fun _ _ _ ↦ vStar) := by
  have hcons : IsCrossScaleConsistent (fun _ _ α ↦ α • vStar) := by
    rw [isCrossScaleConsistent_iff]
    intro _ _ _ _ _
    simp
  refine ⟨hcons, fun x t ht ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have htemp : temporalVelocityDeriv (fun _ _ α ↦ α • vStar) x = fun _ ↦ 0 := by
        ext s; dsimp [temporalVelocityDeriv]; exact deriv_const s ((1 : ℝ) • vStar)
      have hscale : scaleVelocityDeriv (fun _ _ α ↦ α • vStar) x = fun _ ↦ vStar := by
        ext s; dsimp [scaleVelocityDeriv]
        simpa using ((hasDerivAt_id (1 : ℝ)).smul_const vStar).deriv
      exact crossScale_coherence_pde_at_one hcons x
        (fun s _ ↦ differentiableAt_snd.smul_const vStar)
        continuousWithinAt_const
        (by rw [htemp]; exact continuousWithinAt_const)
        (by rw [hscale]; exact continuousWithinAt_const)
    · exact crossScale_coherence_pde hcons x ⟨ht.1, ht_lt⟩
        (differentiableAt_snd.smul_const vStar)
  · rw [isShortcutConsistent_iff]
    intro x t d _ _ _
    dsimp [shortcutDoubleStep, shortcutTwoSingleSteps]
    rw [add_assoc, ← add_smul, two_mul]

end ShortcutComparison

end Papers.arxiv_2605_26535

end
