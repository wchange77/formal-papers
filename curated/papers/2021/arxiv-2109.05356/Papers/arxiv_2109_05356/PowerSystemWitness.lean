module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyank Srivastava, Guido Cavraro, Jorge
   Cortes, "Agent-Supervisor Coordination for Decentralized Event-Triggered Optimization",
   arXiv:2109.05356 (v1), https://arxiv.org/abs/2109.05356, DOI:
   https://doi.org/10.1109/LCSYS.2021.3135510. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05356.UnconstrainedExistence
public import Papers.arxiv_2109_05356.ConstrainedExistence

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Power Distribution Coupling Model and IEEE 37-Bus 5-Generator Witness

This module formalizes the linearized substation power-flow coupling model from Section VI of
`arXiv:2109.05356v1` and constructs a concrete 5-generator non-vacuity witness based on the
IEEE 37-bus test feeder parameters:

1. **Linearized substation power balance and gradient chain rule**: defines `substationPowerFlow`
   ($x_0(x) = -\sum_{i=1}^n x_i + c$) and `powerCouplingCost` ($g(x) = f_0(x_0(x))$), proves the
   coordinate gradient identity $\nabla_{x_i} g(x) = -f_0'(x_0(x))$, and transfers convexity,
   smoothness, and local Lipschitz continuity of $\nabla g$ from the substation cost $f_0$.
2. **Concrete 5-generator IEEE 37-bus polynomial witness**: instantiates quadratic polynomial
   generation costs $f_0(r) = f_i(r) = \frac{1}{2} r^2$ at initial active demand $c = 2$,
   parameters $\lambda = 0.2$ and $\sigma = 0.9$, and box capacities
   $\overline{x} = (0.7, 1, 0.8, 0.5, 0.3)$, jointly inhabiting `UnconstrainedAssumptions`,
   `ConstrainedAssumptions`, `prop_trigger`, `prop_zeno`, `prop_trigger_constraints`, and
   `prop_zeno_constraints` with distinct unconstrained (`(1/3, ..., 1/3)`) and constrained
   (`(17/50, 17/50, 17/50, 17/50, 3/10)`) global optimizers.

## Main declarations

- `substationPowerFlow`, `substationPowerFlow_def`, `powerCouplingCost`, `powerCouplingCost_def`:
  linearized substation power balance and induced coupling cost.
- `hasGradientAt_powerCouplingCost`, `gradient_powerCouplingCost`,
  `gradient_powerCouplingCost_apply`, `convexOn_powerCouplingCost`, `contDiff_powerCouplingCost`,
  `locallyLipschitz_gradient_powerCouplingCost`: chain rule and structural regularity transfer.
- `ieee37LocalCost`, `ieee37SubstationCost`, `ieee37CouplingCost`, `ieee37CapBounds`,
  `ieee37ConstraintSets`, `ieee37UnconstrainedOptimizer`, `ieee37ConstrainedOptimizer`:
  concrete 5-generator power-injection model and optimizers.
- `ieee37_unconstrainedAssumptions`, `ieee37_constrainedAssumptions`,
  `ieee37_constrained_nontrivial`, `ieee37_unconstrained_execution_witness`,
  `ieee37_constrained_execution_witness`: joint non-vacuity and execution witnesses.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.05356v1`, Section VI and
Figure 1):

- Equation (16) (``) and chain rule: `substationPowerFlow`,
  `powerCouplingCost`, `hasGradientAt_powerCouplingCost`, `gradient_powerCouplingCost`,
  `gradient_powerCouplingCost_apply`, `convexOn_powerCouplingCost`, `contDiff_powerCouplingCost`,
  `locallyLipschitz_gradient_powerCouplingCost`.
- Figure 1 (``) and Section VI parameters ($n = 5$ generators, $c = 2$,
  $\lambda = 0.2$, $\sigma = 0.9$, $\overline{x} = (0.7, 1, 0.8, 0.5, 0.3)$):
  `ieee37_unconstrainedAssumptions`, `ieee37_constrainedAssumptions`,
  `ieee37_constrained_nontrivial`, `ieee37_unconstrained_execution_witness`,
  `ieee37_constrained_execution_witness`.

## Formalization Notes

In `main.tex` (`arXiv:2109.05356v1`), the caption of Figure 1
(``) writes $\gamma = 0.9$ for the triggering parameter denoted $\sigma$ in
Sections IV–V (``, ``).
-/

@[expose] public section

namespace Papers.arxiv_2109_05356

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section SubstationPowerFlowModel

/-- Linearized substation net active power flow `x₀(x) = -∑ i, x i + c` under negligible power
line losses, where `c` is determined by the aggregate grid load. -/
def substationPowerFlow {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i : Fin n, x i) + c

/-- Definitional unfolding of `substationPowerFlow`. -/
lemma substationPowerFlow_def {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    substationPowerFlow c x = -(∑ i : Fin n, x i) + c :=
  rfl

/-- Substation-induced coupling cost `g(x) = f₀(substationPowerFlow c x)`. -/
def powerCouplingCost {n : ℕ} (f₀ : ℝ → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f₀ (substationPowerFlow c x)

/-- Definitional unfolding of `powerCouplingCost`. -/
lemma powerCouplingCost_def {n : ℕ} (f₀ : ℝ → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    powerCouplingCost f₀ c x = f₀ (substationPowerFlow c x) :=
  rfl

private lemma hasGradientAt_substationPowerFlow {n : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (substationPowerFlow c) (WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ))) x := by
  let minusOnes : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ))
  have hfn : (fun z : EuclideanSpace ℝ (Fin n) ↦ inner ℝ minusOnes z + c) =
      substationPowerFlow c := by
    ext z
    simp [minusOnes, substationPowerFlow_def, PiLp.inner_apply, Finset.sum_neg_distrib]
  rw [hasGradientAt_iff_hasFDerivAt, ← hfn]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) minusOnes =
      (innerSL ℝ minusOnes : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual]
  exact (innerSL ℝ minusOnes).hasFDerivAt.add_const c

/-- Chain rule for the substation-induced coupling cost: if `f₀` is differentiable at
`substationPowerFlow c x`, then `powerCouplingCost f₀ c` admits gradient
`WithLp.toLp 2 (fun _ ↦ -deriv f₀ (substationPowerFlow c x))` at `x`. -/
theorem hasGradientAt_powerCouplingCost {n : ℕ} {f₀ : ℝ → ℝ} (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf₀ : DifferentiableAt ℝ f₀ (substationPowerFlow c x)) :
    HasGradientAt (powerCouplingCost f₀ c)
      (WithLp.toLp 2 (fun _ : Fin n ↦ -deriv f₀ (substationPowerFlow c x))) x := by
  have hchain := hf₀.hasDerivAt.comp_hasFDerivAt x
    (hasGradientAt_substationPowerFlow c x).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsmul : deriv f₀ (substationPowerFlow c x) •
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ))) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 (fun _ : Fin n ↦ -deriv f₀ (substationPowerFlow c x))) := by
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply]; ring
  rwa [← hsmul]

/-- Gradient evaluation `gradient (powerCouplingCost f₀ c) x` when `f₀` is differentiable at
`substationPowerFlow c x`. -/
theorem gradient_powerCouplingCost {n : ℕ} {f₀ : ℝ → ℝ} (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf₀ : DifferentiableAt ℝ f₀ (substationPowerFlow c x)) :
    gradient (powerCouplingCost f₀ c) x =
      WithLp.toLp 2 (fun _ : Fin n ↦ -deriv f₀ (substationPowerFlow c x)) :=
  (hasGradientAt_powerCouplingCost c hf₀).gradient

/-- Coordinatewise chain-rule formula `∇_{x_i} g(x) = -f₀'(x₀(x))`. -/
theorem gradient_powerCouplingCost_apply {n : ℕ} {f₀ : ℝ → ℝ} (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf₀ : DifferentiableAt ℝ f₀ (substationPowerFlow c x))
    (i : Fin n) :
    gradient (powerCouplingCost f₀ c) x i = -deriv f₀ (substationPowerFlow c x) := by
  rw [gradient_powerCouplingCost c hf₀]

/-- Convexity transfer: if the substation cost `f₀` is globally convex on `ℝ`, then
`powerCouplingCost f₀ c` is convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_powerCouplingCost {n : ℕ} {f₀ : ℝ → ℝ} (c : ℝ)
    (hf₀ : ConvexOn ℝ Set.univ f₀) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (powerCouplingCost f₀ c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : substationPowerFlow c (a • x + b • y) =
      a * substationPowerFlow c x + b * substationPowerFlow c y := by
    simp only [substationPowerFlow_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc -(a * ∑ i : Fin n, x i + b * ∑ i : Fin n, y i) + c
        = -(a * ∑ i : Fin n, x i + b * ∑ i : Fin n, y i) + (a + b) * c := by rw [hab, one_mul]
      _ = a * (-(∑ i : Fin n, x i) + c) + b * (-(∑ i : Fin n, y i) + c) := by ring
  simpa only [powerCouplingCost_def, haff, smul_eq_mul] using
    hf₀.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Smoothness transfer: if `f₀` is `C^m` on `ℝ`, then `powerCouplingCost f₀ c` is `C^m` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_powerCouplingCost {n : ℕ} {m : WithTop ℕ∞} {f₀ : ℝ → ℝ} (c : ℝ)
    (hf₀ : ContDiff ℝ m f₀) :
    ContDiff ℝ m (powerCouplingCost (n := n) f₀ c) := by
  have hlin : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ -(∑ i : Fin n, x i) + c) :=
    (ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).neg.add contDiff_const
  exact hf₀.comp hlin

/-- Local Lipschitz transfer for the coupling gradient: if `f₀` is `C^2` on `ℝ`, then
`gradient (powerCouplingCost f₀ c)` is locally Lipschitz everywhere on `EuclideanSpace ℝ (Fin n)`.
-/
theorem locallyLipschitz_gradient_powerCouplingCost {n : ℕ} {f₀ : ℝ → ℝ} (c : ℝ)
    (hf₀ : ContDiff ℝ 2 f₀) :
    ∀ z : EuclideanSpace ℝ (Fin n),
      ∃ r > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L (gradient (powerCouplingCost f₀ c)) (Metric.ball z r) := by
  have hf₀_diff : Differentiable ℝ f₀ := hf₀.differentiable two_ne_zero
  have hd1 := ((contDiff_succ_iff_deriv (n := 1)).mp hf₀).2.2
  have hd2_cont : Continuous (deriv (deriv f₀)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hd1).2.2.continuous
  intro z
  let a₀ : ℝ := substationPowerFlow c z - Real.sqrt n
  let b₀ : ℝ := substationPowerFlow c z + Real.sqrt n
  have hab₀ : a₀ ≤ b₀ := by dsimp [a₀, b₀]; linarith [Real.sqrt_nonneg n]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := a₀) (b := b₀)).bddAbove_image hd2_cont.norm.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hd_lip : LipschitzOnWith M.toNNReal (deriv f₀) (Icc a₀ b₀) :=
    (convex_Icc a₀ b₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun r _ ↦ (hd1.differentiable one_ne_zero).differentiableAt)
      fun r hr ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn]
        exact (hM₀ (mem_image_of_mem _ hr)).trans (le_max_left M₀ 0)
  refine ⟨1, zero_lt_one, ((n : ℝ) * M).toNNReal,
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  have hcs : ∀ w : EuclideanSpace ℝ (Fin n), |∑ i : Fin n, w i| ≤ Real.sqrt n * ‖w‖ := fun w ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ w i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h1
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (norm_nonneg w),
      ← Real.sqrt_mul (Nat.cast_nonneg n), EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_le_sqrt h1
  have hx_mem : ∀ u ∈ Metric.ball z 1, substationPowerFlow c u ∈ Icc a₀ b₀ := fun u hu ↦ by
    have hdiff : |substationPowerFlow c u - substationPowerFlow c z| ≤ Real.sqrt n * ‖u - z‖ := by
      have hsub :
          substationPowerFlow c u - substationPowerFlow c z = -(∑ i : Fin n, (u - z) i) := by
        simp only [substationPowerFlow_def, PiLp.sub_apply, Finset.sum_sub_distrib]; ring
      rw [hsub, abs_neg]; exact hcs (u - z)
    have hball : ‖u - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hle_sqrt : |substationPowerFlow c u - substationPowerFlow c z| ≤ Real.sqrt n :=
      hdiff.trans (mul_le_of_le_one_right (Real.sqrt_nonneg n) hball.le)
    rw [abs_le] at hle_sqrt
    exact ⟨by dsimp [a₀]; linarith, by dsimp [b₀]; linarith⟩
  have hderiv_diff : |deriv f₀ (substationPowerFlow c x) - deriv f₀ (substationPowerFlow c y)| ≤
      M * (Real.sqrt n * ‖x - y‖) := by
    have hlip := hd_lip.dist_le_mul (substationPowerFlow c x) (hx_mem x hx)
      (substationPowerFlow c y) (hx_mem y hy)
    rw [Real.dist_eq, Real.coe_toNNReal M hM_nn] at hlip
    have hsub : substationPowerFlow c x - substationPowerFlow c y = -(∑ i : Fin n, (x - y) i) := by
      simp only [substationPowerFlow_def, PiLp.sub_apply, Finset.sum_sub_distrib]; ring
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hM_nn)
    rw [Real.dist_eq, hsub, abs_neg]; exact hcs (x - y)
  rw [dist_eq_norm, gradient_powerCouplingCost c (hf₀_diff _),
    gradient_powerCouplingCost c (hf₀_diff _), Real.coe_toNNReal _ (by positivity)]
  have hnorm_eq : ‖WithLp.toLp 2 (fun _ : Fin n ↦ -deriv f₀ (substationPowerFlow c x)) -
      WithLp.toLp 2 (fun _ : Fin n ↦ -deriv f₀ (substationPowerFlow c y))‖ =
      Real.sqrt n * |deriv f₀ (substationPowerFlow c x) - deriv f₀ (substationPowerFlow c y)| := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n,
        ‖(WithLp.toLp 2 (fun _ : Fin n ↦ -deriv f₀ (substationPowerFlow c x)) -
          WithLp.toLp 2 (fun _ : Fin n ↦ -deriv f₀ (substationPowerFlow c y))) i‖ ^ 2 =
        (n : ℝ) *
          (deriv f₀ (substationPowerFlow c x) - deriv f₀ (substationPowerFlow c y)) ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      congr 1; ring
    rw [hsum, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]
  rw [hnorm_eq]
  calc Real.sqrt n * |deriv f₀ (substationPowerFlow c x) - deriv f₀ (substationPowerFlow c y)|
      ≤ Real.sqrt n * (M * (Real.sqrt n * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hderiv_diff (Real.sqrt_nonneg n)
    _ = (Real.sqrt n * Real.sqrt n) * M * ‖x - y‖ := by ring
    _ = ((n : ℝ) * M) * ‖x - y‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

end SubstationPowerFlowModel

section IEEE37Witness

/-- Quadratic generator power-injection cost `f_i(r) = (1 / 2) * r ^ 2` for `i : Fin 5`. -/
noncomputable def ieee37LocalCost (_ : Fin 5) (r : ℝ) : ℝ := (1 / 2 : ℝ) * r ^ 2

/-- Definitional unfolding of `ieee37LocalCost`. -/
lemma ieee37LocalCost_def (i : Fin 5) (r : ℝ) :
    ieee37LocalCost i r = (1 / 2 : ℝ) * r ^ 2 :=
  rfl

/-- Quadratic substation import cost `f₀(r) = (1 / 2) * r ^ 2`. -/
noncomputable def ieee37SubstationCost (r : ℝ) : ℝ := (1 / 2 : ℝ) * r ^ 2

/-- Definitional unfolding of `ieee37SubstationCost`. -/
lemma ieee37SubstationCost_def (r : ℝ) :
    ieee37SubstationCost r = (1 / 2 : ℝ) * r ^ 2 :=
  rfl

/-- Substation-induced coupling cost for the 5-generator IEEE 37-bus witness at `c = 2`. -/
noncomputable def ieee37CouplingCost : EuclideanSpace ℝ (Fin 5) → ℝ :=
  powerCouplingCost ieee37SubstationCost 2

/-- Definitional unfolding of `ieee37CouplingCost`. -/
lemma ieee37CouplingCost_def (x : EuclideanSpace ℝ (Fin 5)) :
    ieee37CouplingCost x = powerCouplingCost ieee37SubstationCost 2 x :=
  rfl

/-- Generator capacity upper bounds `(0.7, 1, 0.8, 0.5, 0.3)` MW for the 5-generator witness. -/
noncomputable def ieee37CapBounds : Fin 5 → ℝ := ![7 / 10, 1, 4 / 5, 1 / 2, 3 / 10]

/-- Local capacity box intervals `[0, ieee37CapBounds i]` for the 5 generators. -/
noncomputable def ieee37ConstraintSets (i : Fin 5) : Set ℝ := Set.Icc 0 (ieee37CapBounds i)

/-- Exact unconstrained optimizer `x^* = (1/3, 1/3, 1/3, 1/3, 1/3)` at demand `c = 2`. -/
noncomputable def ieee37UnconstrainedOptimizer : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 / 3 : ℝ))

/-- Exact constrained optimizer `x^* = (17/50, 17/50, 17/50, 17/50, 3/10)` where generator 5
saturates at its capacity upper bound `0.3`. -/
noncomputable def ieee37ConstrainedOptimizer : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![17 / 50, 17 / 50, 17 / 50, 17 / 50, 3 / 10]

private lemma half_sq_convexOn : ConvexOn ℝ Set.univ (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) :=
  ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    dsimp only
    have h0 : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (1 / 2 : ℝ) * (a * u + b * v) ^ 2 =
        (1 / 2) * (a + b) * (a * u ^ 2 + b * v ^ 2) - (1 / 2) * (a * b * (u - v) ^ 2) := by ring
    simp only [smul_eq_mul]; rw [hid, hab]; linarith⟩

private lemma ieee37LocalCost_deriv (i : Fin 5) : deriv (ieee37LocalCost i) = id := by
  ext r
  have h : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) r r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ))
  exact h.deriv

private lemma ieee37SubstationCost_deriv : deriv ieee37SubstationCost = id := by
  ext r
  have h : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) r r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ))
  exact h.deriv

private lemma ieee37_objective_sq_identity (xStar y : EuclideanSpace ℝ (Fin 5)) :
    separableCost ieee37LocalCost y + ieee37CouplingCost y -
      (separableCost ieee37LocalCost xStar + ieee37CouplingCost xStar) =
    (∑ i : Fin 5, (xStar i - (2 - ∑ j : Fin 5, xStar j)) * (y i - xStar i)) +
      (1 / 2 : ℝ) * ∑ i : Fin 5, (y i - xStar i) ^ 2 +
      (1 / 2 : ℝ) * (∑ i : Fin 5, (y i - xStar i)) ^ 2 := by
  simp only [separableCost_def, ieee37LocalCost_def, ieee37CouplingCost_def,
    powerCouplingCost_def, ieee37SubstationCost_def, substationPowerFlow_def]
  have hy_split : ∀ i : Fin 5, y i ^ 2 - xStar i ^ 2 =
      2 * xStar i * (y i - xStar i) + (y i - xStar i) ^ 2 := fun i ↦ by ring
  have hsum_d : -(∑ i : Fin 5, y i) + 2 =
      (-(∑ i : Fin 5, xStar i) + 2) - ∑ i : Fin 5, (y i - xStar i) := by
    simp only [Finset.sum_sub_distrib]; ring
  calc (∑ i : Fin 5, (1 / 2 : ℝ) * y i ^ 2) + (1 / 2 : ℝ) * (-(∑ i : Fin 5, y i) + 2) ^ 2 -
        ((∑ i : Fin 5, (1 / 2 : ℝ) * xStar i ^ 2) +
          (1 / 2 : ℝ) * (-(∑ i : Fin 5, xStar i) + 2) ^ 2)
      = (1 / 2 : ℝ) * (∑ i : Fin 5, (y i ^ 2 - xStar i ^ 2)) +
          (1 / 2 : ℝ) * ((-(∑ i : Fin 5, y i) + 2) ^ 2 -
            (-(∑ i : Fin 5, xStar i) + 2) ^ 2) := by
          simp only [← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    _ = (1 / 2 : ℝ) * (∑ i : Fin 5, (2 * xStar i * (y i - xStar i) + (y i - xStar i) ^ 2)) +
          (1 / 2 : ℝ) * (-2 * (2 - ∑ j : Fin 5, xStar j) * (∑ i : Fin 5, (y i - xStar i)) +
            (∑ i : Fin 5, (y i - xStar i)) ^ 2) := by
          rw [hsum_d]; simp_rw [hy_split]; ring
    _ = (∑ i : Fin 5, xStar i * (y i - xStar i)) -
          (∑ i : Fin 5, (2 - ∑ j : Fin 5, xStar j) * (y i - xStar i)) +
          (1 / 2 : ℝ) * ∑ i : Fin 5, (y i - xStar i) ^ 2 +
          (1 / 2 : ℝ) * (∑ i : Fin 5, (y i - xStar i)) ^ 2 := by
          have hs1 : (1 / 2 : ℝ) * ∑ i : Fin 5, 2 * xStar i * (y i - xStar i) =
              ∑ i : Fin 5, xStar i * (y i - xStar i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hs2 : ∑ i : Fin 5, (2 - ∑ j : Fin 5, xStar j) * (y i - xStar i) =
              (2 - ∑ j : Fin 5, xStar j) * ∑ i : Fin 5, (y i - xStar i) := by
            rw [← Finset.mul_sum]
          rw [Finset.sum_add_distrib, mul_add, mul_add, hs1, hs2]; ring
    _ = _ := by rw [← Finset.sum_sub_distrib]; simp_rw [← sub_mul]

private lemma ieee37CouplingCost_lipschitz :
    LipschitzWith 5 (gradient ieee37CouplingCost) := by
  have hf₀_diff : Differentiable ℝ ieee37SubstationCost :=
    ((contDiff_id.pow 2).const_smul (1 / 2 : ℝ)).differentiable two_ne_zero
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  rw [show ieee37CouplingCost = powerCouplingCost ieee37SubstationCost 2 from rfl,
    gradient_powerCouplingCost 2 (hf₀_diff _), gradient_powerCouplingCost 2 (hf₀_diff _),
    ieee37SubstationCost_deriv]
  simp only [id_eq, substationPowerFlow_def]
  have hnorm_diff :
      ‖WithLp.toLp 2 (fun _ : Fin 5 ↦ -(-(∑ i : Fin 5, x i) + 2)) -
        WithLp.toLp 2 (fun _ : Fin 5 ↦ -(-(∑ i : Fin 5, y i) + 2))‖ =
      Real.sqrt 5 * |∑ i : Fin 5, (x - y) i| := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin 5,
        ‖(WithLp.toLp 2 (fun _ : Fin 5 ↦ -(-(∑ i : Fin 5, x i) + 2)) -
          WithLp.toLp 2 (fun _ : Fin 5 ↦ -(-(∑ i : Fin 5, y i) + 2))) k‖ ^ 2 =
        5 * (∑ i : Fin 5, (x - y) i) ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      congr 1; ring
    rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  have hcs : |∑ i : Fin 5, (x - y) i| ≤ Real.sqrt 5 * ‖x - y‖ := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ (x - y) i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, Nat.cast_ofNat,
      nsmul_eq_mul, mul_one] at h1
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (norm_nonneg (x - y)),
      ← Real.sqrt_mul (by norm_num), EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_le_sqrt h1
  rw [hnorm_diff]
  calc Real.sqrt 5 * |∑ i : Fin 5, (x - y) i|
      ≤ Real.sqrt 5 * (Real.sqrt 5 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg 5)
    _ = (Real.sqrt 5 * Real.sqrt 5) * ‖x - y‖ := by ring
    _ = 5 * ‖x - y‖ := by norm_num

/-- `UnconstrainedAssumptions` holds for the 5-generator IEEE 37-bus quadratic instance at
optimizer `ieee37UnconstrainedOptimizer`. -/
theorem ieee37_unconstrainedAssumptions :
    UnconstrainedAssumptions ieee37LocalCost ieee37CouplingCost ieee37UnconstrainedOptimizer := by
  refine ⟨fun _ ↦ half_sq_convexOn, convexOn_powerCouplingCost 2 half_sq_convexOn,
    fun _ ↦ (contDiff_id.pow 2).const_smul (1 / 2 : ℝ),
    contDiff_powerCouplingCost 2 ((contDiff_id.pow 2).const_smul (1 / 2 : ℝ)),
    locallyLipschitz_gradient_powerCouplingCost 2 ((contDiff_id.pow 2).const_smul (1 / 2 : ℝ)),
    fun y hy ↦ ?_⟩
  have hid := ieee37_objective_sq_identity ieee37UnconstrainedOptimizer y
  have hlin : ∀ i : Fin 5,
      ieee37UnconstrainedOptimizer i - (2 - ∑ j : Fin 5, ieee37UnconstrainedOptimizer j) = 0 :=
    fun i ↦ by
      simp [ieee37UnconstrainedOptimizer, Finset.sum_const]
      norm_num
  simp only [hlin, zero_mul, Finset.sum_const_zero, zero_add] at hid
  have hex : ∃ i₀ : Fin 5, y i₀ ≠ ieee37UnconstrainedOptimizer i₀ := by
    by_contra hall; push Not at hall; exact hy (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos1 : 0 < (1 / 2 : ℝ) * ∑ i : Fin 5, (y i - ieee37UnconstrainedOptimizer i) ^ 2 :=
    mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩)
  have hpos2 : 0 ≤ (1 / 2 : ℝ) * (∑ i : Fin 5, (y i - ieee37UnconstrainedOptimizer i)) ^ 2 :=
    by positivity
  linarith

/-- `ConstrainedAssumptions` holds for the 5-generator IEEE 37-bus quadratic instance under the
capacity box constraints `ieee37ConstraintSets` at optimizer `ieee37ConstrainedOptimizer`. -/
theorem ieee37_constrainedAssumptions :
    ConstrainedAssumptions ieee37LocalCost ieee37CouplingCost ieee37ConstraintSets
      ieee37ConstrainedOptimizer := by
  have hmem : ieee37ConstrainedOptimizer ∈ Optimization.productSet ieee37ConstraintSets := by
    intro i; fin_cases i <;>
      simp [ieee37ConstraintSets, ieee37CapBounds, ieee37ConstrainedOptimizer] <;> norm_num
  refine ⟨fun _ ↦ half_sq_convexOn, convexOn_powerCouplingCost 2 half_sq_convexOn,
    fun _ ↦ (contDiff_id.pow 2).const_smul (1 / 2 : ℝ),
    contDiff_powerCouplingCost 2 ((contDiff_id.pow 2).const_smul (1 / 2 : ℝ)),
    locallyLipschitz_gradient_powerCouplingCost 2 ((contDiff_id.pow 2).const_smul (1 / 2 : ℝ)),
    fun i ↦ ⟨⟨0, le_rfl, by fin_cases i <;> simp [ieee37CapBounds] <;> norm_num⟩,
      isCompact_Icc, convex_Icc 0 (ieee37CapBounds i)⟩, hmem, fun y hy hne ↦ ?_⟩
  have hid := ieee37_objective_sq_identity ieee37ConstrainedOptimizer y
  have hsum_star : ∑ j : Fin 5, ieee37ConstrainedOptimizer j = 83 / 50 := by
    simp only [Fin.sum_univ_five, ieee37ConstrainedOptimizer]
    change (17 / 50 : ℝ) + 17 / 50 + 17 / 50 + 17 / 50 + 3 / 10 = 83 / 50
    norm_num
  have hlin_sum : ∑ i : Fin 5,
      (ieee37ConstrainedOptimizer i - (2 - ∑ j : Fin 5, ieee37ConstrainedOptimizer j)) *
        (y i - ieee37ConstrainedOptimizer i) =
      -(1 / 25 : ℝ) * (y 4 - 3 / 10) := by
    rw [Fin.sum_univ_five, hsum_star]
    simp only [ieee37ConstrainedOptimizer]
    change (17 / 50 - (2 - 83 / 50)) * (y 0 - 17 / 50) +
        (17 / 50 - (2 - 83 / 50)) * (y 1 - 17 / 50) +
        (17 / 50 - (2 - 83 / 50)) * (y 2 - 17 / 50) +
        (17 / 50 - (2 - 83 / 50)) * (y 3 - 17 / 50) +
        (3 / 10 - (2 - 83 / 50)) * (y 4 - 3 / 10) = -(1 / 25) * (y 4 - 3 / 10)
    ring
  have hy4 : y 4 ≤ 3 / 10 := by simpa [ieee37ConstraintSets, ieee37CapBounds] using (hy 4).2
  have hvi_nn : 0 ≤ -(1 / 25 : ℝ) * (y 4 - 3 / 10) := by linarith
  have hex : ∃ i₀ : Fin 5, y i₀ ≠ ieee37ConstrainedOptimizer i₀ := by
    by_contra hall; push Not at hall; exact hne (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos1 : 0 < (1 / 2 : ℝ) * ∑ i : Fin 5, (y i - ieee37ConstrainedOptimizer i) ^ 2 :=
    mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩)
  have hpos2 : 0 ≤ (1 / 2 : ℝ) * (∑ i : Fin 5, (y i - ieee37ConstrainedOptimizer i)) ^ 2 :=
    by positivity
  rw [hlin_sum] at hid; linarith

/-- Non-degeneracy of the IEEE 37-bus witness: the unconstrained optimizer violates generator 5's
capacity upper bound `0.3`, so the two optimizers are distinct, while the zero initial state `0`
is feasible and distinct from `ieee37ConstrainedOptimizer`. -/
theorem ieee37_constrained_nontrivial :
    ieee37UnconstrainedOptimizer ∉ Optimization.productSet ieee37ConstraintSets ∧
    ieee37UnconstrainedOptimizer ≠ ieee37ConstrainedOptimizer ∧
    (0 : EuclideanSpace ℝ (Fin 5)) ∈ Optimization.productSet ieee37ConstraintSets ∧
    (0 : EuclideanSpace ℝ (Fin 5)) ≠ ieee37ConstrainedOptimizer := by
  have hnot : ieee37UnconstrainedOptimizer ∉ Optimization.productSet ieee37ConstraintSets := by
    intro hmem
    have h4 : ieee37UnconstrainedOptimizer 4 ≤ ieee37CapBounds 4 := (hmem 4).2
    simp only [ieee37UnconstrainedOptimizer, ieee37CapBounds] at h4
    change (1 / 3 : ℝ) ≤ 3 / 10 at h4
    norm_num at h4
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 5)) ∈ Optimization.productSet ieee37ConstraintSets := by
    intro i; fin_cases i <;> simp [ieee37ConstraintSets, ieee37CapBounds] <;> norm_num
  have h0_ne : (0 : EuclideanSpace ℝ (Fin 5)) ≠ ieee37ConstrainedOptimizer := fun h ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 5)) 0 = ieee37ConstrainedOptimizer 0 := congrArg (· 0) h
    simp only [PiLp.zero_apply, ieee37ConstrainedOptimizer] at h0
    change (0 : ℝ) = 17 / 50 at h0
    norm_num at h0
  exact ⟨hnot, fun heq ↦ hnot (heq ▸ ieee37_constrainedAssumptions.2.2.2.2.2.2.1), h0_mem, h0_ne⟩

/-- Unconstrained IEEE 37-bus execution witness at `x₀ = 0`, `lam = 1 / 5`, `σ = 9 / 10`, `L_f = 1`,
and `L_g = 5`: proves existence of an unconstrained event-triggered trajectory satisfying
`prop_trigger` and `prop_zeno` with explicit MIET `5 * log(59 / 50)` and convergence to
`ieee37UnconstrainedOptimizer`. -/
theorem ieee37_unconstrained_execution_witness :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℕ → ℝ) (K : Option ℕ),
      x 0 = 0 ∧
      LipschitzOnWith (5 : ℝ).toNNReal (gradient ieee37CouplingCost)
        (sublevelSet ieee37LocalCost ieee37CouplingCost 0) ∧
      unconstrainedHessBound ieee37LocalCost
        (sublevelSet ieee37LocalCost ieee37CouplingCost 0) 1 ∧
      IsUnconstrainedEventTriggeredTrajectory ieee37LocalCost ieee37CouplingCost
        (1 / 5) (9 / 10) 5 x t K ∧
      (∀ k, stageActive K k →
        5 * Real.log (59 / 50) ≤ t (k + 1) - t k) ∧
      Tendsto x atTop (nhds ieee37UnconstrainedOptimizer) := by
  have hLg_lip : LipschitzOnWith (5 : ℝ).toNNReal (gradient ieee37CouplingCost)
      (sublevelSet ieee37LocalCost ieee37CouplingCost 0) := by
    simpa using ieee37CouplingCost_lipschitz.lipschitzOnWith
  have hLf : unconstrainedHessBound ieee37LocalCost
      (sublevelSet ieee37LocalCost ieee37CouplingCost 0) 1 :=
    ⟨zero_le_one, fun i y _ ↦ by rw [ieee37LocalCost_deriv i]; simp⟩
  obtain ⟨x, t, K, hx₀, htraj⟩ := exists_unconstrainedEventTriggeredTrajectory
    ieee37_unconstrainedAssumptions (lam := 1 / 5) (σ := 9 / 10) (L_g := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 (by simpa using hLg_lip)
  have hLg_x0 : LipschitzOnWith (5 : ℝ).toNNReal (gradient ieee37CouplingCost)
      (sublevelSet ieee37LocalCost ieee37CouplingCost (x 0)) := by rwa [hx₀]
  have hLf_x0 : unconstrainedHessBound ieee37LocalCost
      (sublevelSet ieee37LocalCost ieee37CouplingCost (x 0)) 1 := by rwa [hx₀]
  have hz := prop_zeno ieee37_unconstrainedAssumptions (lam := 1 / 5) (σ := 9 / 10) (L_f := 1)
    (L_g := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLg_x0 hLf_x0 htraj
  have hmiet_eq : sharpUnconstrainedMIET (1 / 5) (9 / 10) 1 5 = 5 * Real.log (59 / 50) := by
    rw [sharpUnconstrainedMIET_def]; norm_num
  exact ⟨x, t, K, hx₀, hLg_lip, hLf, htraj,
    fun k hk ↦ hmiet_eq ▸ hz.2.1 k hk, hz.2.2⟩

/-- Constrained IEEE 37-bus execution witness at `x₀ = 0`, `lam = 1 / 5`, `σ = 9 / 10`,
`barH = 1`, and `barL_g = 5`: verifies `lam * barH = 1 / 5 < 1` and proves existence of a
constrained event-triggered trajectory satisfying `prop_trigger_constraints` and
`prop_zeno_constraints` with anytime box feasibility, MIET `log(19 / 10)`, and convergence to
`ieee37ConstrainedOptimizer`. -/
theorem ieee37_constrained_execution_witness :
    constrainedHessBound ieee37LocalCost ieee37ConstraintSets = 1 ∧
    (1 / 5 : ℝ) * constrainedHessBound ieee37LocalCost ieee37ConstraintSets < 1 ∧
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℕ → ℝ) (K : Option ℕ),
      x 0 = 0 ∧
      LipschitzOnWith (5 : ℝ).toNNReal (gradient ieee37CouplingCost)
        (Optimization.productSet ieee37ConstraintSets) ∧
      IsConstrainedEventTriggeredTrajectory ieee37LocalCost ieee37CouplingCost
        ieee37ConstraintSets (1 / 5) (9 / 10) 5 x t K ∧
      (∀ k, stageActive K k → Real.log (19 / 10) ≤ t (k + 1) - t k) ∧
      (∀ s ≥ 0, x s ∈ Optimization.productSet ieee37ConstraintSets) ∧
      Tendsto x atTop (nhds ieee37ConstrainedOptimizer) := by
  have hH_eq : constrainedHessBound ieee37LocalCost ieee37ConstraintSets = 1 := by
    rw [constrainedHessBound_def, dite_eq_left (by norm_num : 0 < 5)]
    have hconst : ∀ i : Fin 5,
        sSup (Set.image (fun r ↦ deriv (deriv (ieee37LocalCost i)) r)
          (ieee37ConstraintSets i)) = 1 := fun i ↦ by
      have himg : Set.image (fun r ↦ deriv (deriv (ieee37LocalCost i)) r)
          (ieee37ConstraintSets i) = {1} := by
        ext y
        simp only [ieee37LocalCost_deriv, Set.mem_image, Set.mem_singleton_iff]
        have hid : ∀ r : ℝ, deriv id r = 1 := fun r ↦ congrFun deriv_id' r
        refine ⟨fun ⟨w, _, h⟩ ↦ by rw [← h, hid w], fun h ↦ ⟨0, ?_, by rw [hid 0, h]⟩⟩
        fin_cases i <;> simp [ieee37ConstraintSets, ieee37CapBounds] <;> norm_num
      rw [himg, csSup_singleton]
    simp_rw [hconst]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin 5 ↦ (1 : ℝ)) (Finset.mem_univ (0 : Fin 5)))
  have hlam_lt : (1 / 5 : ℝ) * constrainedHessBound ieee37LocalCost ieee37ConstraintSets < 1 := by
    rw [hH_eq]; norm_num
  have hbarL_lip : LipschitzOnWith (5 : ℝ).toNNReal (gradient ieee37CouplingCost)
      (Optimization.productSet ieee37ConstraintSets) := by
    simpa using ieee37CouplingCost_lipschitz.lipschitzOnWith
  obtain ⟨x, t, K, hx₀, htraj⟩ := exists_constrainedEventTriggeredTrajectory
    ieee37_constrainedAssumptions.2.2.1 ieee37_constrainedAssumptions.2.2.2.2.2.1
    (lam := 1 / 5) (σ := 9 / 10) (barL_g := 5)
    (by norm_num) (by norm_num) (by norm_num) 0 ieee37_constrained_nontrivial.2.2.1
  have hz := prop_zeno_constraints ieee37_constrainedAssumptions
    (lam := 1 / 5) (σ := 9 / 10) (barL_g := 5) (by norm_num) hbarL_lip
    (by norm_num) hlam_lt ⟨by norm_num, by norm_num⟩
    (hx₀ ▸ ieee37_constrained_nontrivial.2.2.1) htraj
  have hmiet_eq : sharpConstrainedMIET (1 / 5) (9 / 10) 5 = Real.log (19 / 10) := by
    rw [sharpConstrainedMIET_def]; norm_num
  exact ⟨hH_eq, hlam_lt, x, t, K, hx₀, hbarL_lip, htraj,
    fun k hk ↦ hmiet_eq ▸ (hz.2.1 (by norm_num)).2 k hk, hz.2.2.1, hz.2.2.2⟩

end IEEE37Witness

end Papers.arxiv_2109_05356
