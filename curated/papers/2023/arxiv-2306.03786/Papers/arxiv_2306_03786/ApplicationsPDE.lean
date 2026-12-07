module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Residual-based error bound for physics-informed neural networks",
   arXiv:2306.03786 (v1), https://arxiv.org/abs/2306.03786v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Papers.arxiv_2306_03786.Operators
public import Papers.arxiv_2306_03786.LinearPDE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 7.4 First-Order Linear PDE Verification Models

This module formalizes the Section 7.4 first-order linear PDE verification models
(`section:experiment-attractor`, `eq:attractor`, `eq:hard-to-solve-characteristics`,
`ms.tex:653–712`, and Figure 5a `assets/characteristics.pdf`) of Shuheng Liu, Xiyue Huang, and
Pavlos Protopapas, *Residual-Based Error Bound for Physics-Informed Neural Networks*
(`arXiv:2306.03786v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_03786.attractorCharCurve`,
  `Papers.arxiv_2306_03786.attractorCharCurve_def`,
  `Papers.arxiv_2306_03786.attractorCharCurve_apply`,
  `Papers.arxiv_2306_03786.attractorCharCurve_eq_polar`,
  `Papers.arxiv_2306_03786.attractorCharCurve_isIntegralCurve`,
  `Papers.arxiv_2306_03786.attractorCharCurve_mem_unitSquare`,
  `Papers.arxiv_2306_03786.mem_frontier_unitSquare_iff`: explicit spiral characteristic curves
  for the Section 7.4.1 attractor PDE, polar representation, forward invariance on $[-1, 1]^2$,
  and boundary characterization.
* `Papers.arxiv_2306_03786.sec741_attractor_reach_or_eq`,
  `Papers.arxiv_2306_03786.sec741_attractor_pde_bound`,
  `Papers.arxiv_2306_03786.sec741_attractor_const_bound`,
  `Papers.arxiv_2306_03786.sec741_attractor_witness`: phase-portrait reachability or
  equilibrium on $[-1, 1]^2$, characteristic and constant error bounds for `eq:attractor`, and a
  concrete non-degenerate witness.
* `Papers.arxiv_2306_03786.sec742_outflow_pde_data`,
  `Papers.arxiv_2306_03786.sec742_inflow_pde_const_bound`,
  `Papers.arxiv_2306_03786.sec742_inflow_witness`: Section 7.4.2 nonlinear-characteristic PDE
  data, inflow-boundary constant error bound for `eq:hard-to-solve-characteristics`, and a
  concrete non-degenerate witness.

## Source correspondence

* `ms.tex` Section 7.4.1 (`eq:attractor`, `fig:characteristics`, `ms.tex:653–688`): spiral
  attractor PDE $(-x - y)\partial_x v + (x - y)\partial_y v + v = 3x - 2y$ on $[-1, 1]^2$.
* `ms.tex` Section 7.4.2 (`eq:hard-to-solve-characteristics`, `ms.tex:689–712`): inflow-boundary
  constant bound for $(x^2 + y^2 + 1)\partial_x v + (x^2 - y^2 + 2)\partial_y v + (3 - 2x)v =
  6 - 4x$ on $[-1, 1]^2$.

## Formalization Notes

None in this module (see `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`)
for paper-level errata).
-/

public section

namespace Papers.arxiv_2306_03786

open Set Filter
open scoped Topology

/-! ### Section 7.4: First-Order Linear PDE Verification Models -/

/-- Explicit spiral characteristic curve
$\gamma(s) = \bigl(e^{-s}(x_0\cos s - y_0\sin s),\; e^{-s}(x_0\sin s + y_0\cos s)\bigr)$
for the Section 7.4.1 attractor PDE (`eq:attractor`, `ms.tex:682`). -/
@[nolint defsWithUnderscore]
noncomputable def attractorCharCurve (p₀ : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  (Real.exp (-s) * (p₀.1 * Real.cos s - p₀.2 * Real.sin s),
    Real.exp (-s) * (p₀.1 * Real.sin s + p₀.2 * Real.cos s))

/-- Function-level defining formula for `attractorCharCurve`. -/
theorem attractorCharCurve_def (p₀ : ℝ × ℝ) :
    attractorCharCurve p₀ = fun s : ℝ ↦
      (Real.exp (-s) * (p₀.1 * Real.cos s - p₀.2 * Real.sin s),
        Real.exp (-s) * (p₀.1 * Real.sin s + p₀.2 * Real.cos s)) := by
  rfl

/-- Pointwise evaluation of `attractorCharCurve`. -/
@[simp, grind =]
theorem attractorCharCurve_apply (p₀ : ℝ × ℝ) (s : ℝ) :
    attractorCharCurve p₀ s =
      (Real.exp (-s) * (p₀.1 * Real.cos s - p₀.2 * Real.sin s),
        Real.exp (-s) * (p₀.1 * Real.sin s + p₀.2 * Real.cos s)) := by
  rfl

/-- Polar representation of `attractorCharCurve p₀ s` for $p_0 \neq (0, 0)$ (`ms.tex:682`):
$x(s) = R_0 e^{-s} \cos(s + \theta_0)$ and $y(s) = R_0 e^{-s} \sin(s + \theta_0)$, where
$R_0 = \sqrt{x_0^2 + y_0^2}$ and $\theta_0 = \mathrm{arctan2}(y_0, x_0)$. -/
theorem attractorCharCurve_eq_polar {p₀ : ℝ × ℝ} (_hp₀ : p₀ ≠ (0, 0)) (s : ℝ) :
    let R₀ : ℝ := Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)
    let θ₀ : ℝ := Real.arctan2 p₀.2 p₀.1
    attractorCharCurve p₀ s =
      (R₀ * Real.exp (-s) * Real.cos (s + θ₀), R₀ * Real.exp (-s) * Real.sin (s + θ₀)) := by
  intro R₀ θ₀
  have hcos : R₀ * Real.cos θ₀ = p₀.1 := Real.norm_mul_cos_arctan2 p₀.2 p₀.1
  have hsin : R₀ * Real.sin θ₀ = p₀.2 := Real.norm_mul_sin_arctan2 p₀.2 p₀.1
  rw [attractorCharCurve_apply, Real.cos_add, Real.sin_add]
  ext <;> dsimp only
  · calc
      Real.exp (-s) * (p₀.1 * Real.cos s - p₀.2 * Real.sin s)
          = Real.exp (-s) *
              ((R₀ * Real.cos θ₀) * Real.cos s - (R₀ * Real.sin θ₀) * Real.sin s) := by
            rw [hcos, hsin]
      _ = R₀ * Real.exp (-s) * (Real.cos s * Real.cos θ₀ - Real.sin s * Real.sin θ₀) := by ring
  · calc
      Real.exp (-s) * (p₀.1 * Real.sin s + p₀.2 * Real.cos s)
          = Real.exp (-s) *
              ((R₀ * Real.cos θ₀) * Real.sin s + (R₀ * Real.sin θ₀) * Real.cos s) := by
            rw [hcos, hsin]
      _ = R₀ * Real.exp (-s) * (Real.sin s * Real.cos θ₀ + Real.cos s * Real.sin θ₀) := by ring

/-- `attractorCharCurve p₀` starts at $p_0$ and is an integral curve of the characteristic vector
field $(a(x, y), b(x, y)) = (-x - y, x - y)$ on $[0, s^*]$ for any $s^* \ge 0$
(`ms.tex:682`). -/
theorem attractorCharCurve_isIntegralCurve (p₀ : ℝ × ℝ) (sStar : ℝ) :
    attractorCharCurve p₀ 0 = p₀ ∧
      IsIntegralCurveOn (attractorCharCurve p₀)
        (charVecField (fun p ↦ -p.1 - p.2) (fun p ↦ p.1 - p.2)) (Icc 0 sStar) := by
  refine ⟨by simp [attractorCharCurve_apply], fun s _ ↦ ?_⟩
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
    convert (hasDerivAt_neg s).exp using 1
    ring
  have hx_trig : HasDerivAt (fun τ : ℝ ↦ p₀.1 * Real.cos τ - p₀.2 * Real.sin τ)
      (p₀.1 * (-Real.sin s) - p₀.2 * Real.cos s) s :=
    ((Real.hasDerivAt_cos s).const_mul p₀.1).sub ((Real.hasDerivAt_sin s).const_mul p₀.2)
  have hy_trig : HasDerivAt (fun τ : ℝ ↦ p₀.1 * Real.sin τ + p₀.2 * Real.cos τ)
      (p₀.1 * Real.cos s + p₀.2 * (-Real.sin s)) s :=
    ((Real.hasDerivAt_sin s).const_mul p₀.1).add ((Real.hasDerivAt_cos s).const_mul p₀.2)
  have hx : HasDerivAt
      (fun τ : ℝ ↦ Real.exp (-τ) * (p₀.1 * Real.cos τ - p₀.2 * Real.sin τ))
      (-(attractorCharCurve p₀ s).1 - (attractorCharCurve p₀ s).2) s := by
    convert hexp.mul hx_trig using 1
    simp only [attractorCharCurve_apply]
    ring
  have hy : HasDerivAt
      (fun τ : ℝ ↦ Real.exp (-τ) * (p₀.1 * Real.sin τ + p₀.2 * Real.cos τ))
      ((attractorCharCurve p₀ s).1 - (attractorCharCurve p₀ s).2) s := by
    convert hexp.mul hy_trig using 1
    simp only [attractorCharCurve_apply]
    ring
  simpa [attractorCharCurve_def, charVecField_apply] using (hx.prodMk hy).hasDerivWithinAt

/-- Forward invariance of $\Omega = [-1, 1]^2$ along `attractorCharCurve p₀` for all
$s \ge 0$ (`ms.tex:676–688`). -/
theorem attractorCharCurve_mem_unitSquare {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    attractorCharCurve p₀ s ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  have hx₀ : |p₀.1| ≤ 1 := abs_le.mpr hp₀.1
  have hy₀ : |p₀.2| ≤ 1 := abs_le.mpr hp₀.2
  have htrig : Real.exp (-s) * (|Real.cos s| + |Real.sin s|) ≤ 1 := by
    rcases le_or_gt 1 s with hs1 | hs1
    · have hcs : |Real.cos s| + |Real.sin s| ≤ 2 := by
        linarith [Real.abs_cos_le_one s, Real.abs_sin_le_one s]
      have hexp : 2 ≤ Real.exp s := by
        linarith [Real.add_one_le_exp s]
      have hmul :
          Real.exp (-s) * (|Real.cos s| + |Real.sin s|) ≤ Real.exp (-s) * Real.exp s :=
        mul_le_mul_of_nonneg_left (hcs.trans hexp) (Real.exp_pos _).le
      simpa [← Real.exp_add] using hmul
    · have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      let g : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * (Real.cos τ + Real.sin τ)
      let D : Set ℝ := interior (Icc (0 : ℝ) 1)
      have hg_cont : ContinuousOn g (Icc 0 1) :=
        ((Real.continuous_exp.comp continuous_neg).mul
          (Real.continuous_cos.add Real.continuous_sin)).continuousOn
      have hg_deriv :
          ∀ τ ∈ D, HasDerivWithinAt g (-2 * Real.exp (-τ) * Real.sin τ) D τ := by
        intro τ _
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-τ)) τ := by
          convert (hasDerivAt_neg τ).exp using 1
          ring
        have hcs : HasDerivAt (fun x : ℝ ↦ Real.cos x + Real.sin x)
            (-Real.sin τ + Real.cos τ) τ :=
          (Real.hasDerivAt_cos τ).add (Real.hasDerivAt_sin τ)
        have hd := hexp.mul hcs
        convert hd.hasDerivWithinAt using 1
        ring
      have hg_nonpos : ∀ τ ∈ D, -2 * Real.exp (-τ) * Real.sin τ ≤ 0 := by
        intro τ hτ
        dsimp only [D] at hτ
        rw [interior_Icc] at hτ
        have hτ_pi : τ ≤ Real.pi := hτ.2.le.trans (by linarith [Real.pi_gt_three])
        have hsin : 0 ≤ Real.sin τ := Real.sin_nonneg_of_nonneg_of_le_pi hτ.1.le hτ_pi
        have hexp_pos : 0 ≤ Real.exp (-τ) := (Real.exp_pos _).le
        nlinarith
      have hanti : AntitoneOn g (Icc (0 : ℝ) 1) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hg_cont hg_deriv hg_nonpos
      have hgs_le : g s ≤ g 0 := hanti (left_mem_Icc.mpr zero_le_one) ⟨hs, hs1.le⟩ hs
      have hg0 : g 0 = 1 := by simp [g]
      have hsin_s : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs (hs1.le.trans (by linarith [Real.pi_gt_three]))
      have hcos_s : 0 ≤ Real.cos s :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], hs1.le.trans hpi2⟩
      dsimp only [g] at hgs_le
      rw [abs_of_nonneg hcos_s, abs_of_nonneg hsin_s]
      exact hgs_le.trans_eq hg0
  have h1 : |(attractorCharCurve p₀ s).1| ≤ 1 := by
    rw [attractorCharCurve_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-s) * |p₀.1 * Real.cos s - p₀.2 * Real.sin s|
          ≤ Real.exp (-s) * (|p₀.1 * Real.cos s| + |p₀.2 * Real.sin s|) := by
            gcongr
            exact abs_sub _ _
      _ = Real.exp (-s) * (|p₀.1| * |Real.cos s| + |p₀.2| * |Real.sin s|) := by
            rw [abs_mul, abs_mul]
      _ ≤ Real.exp (-s) * (1 * |Real.cos s| + 1 * |Real.sin s|) := by
            gcongr
      _ = Real.exp (-s) * (|Real.cos s| + |Real.sin s|) := by ring
      _ ≤ 1 := htrig
  have h2 : |(attractorCharCurve p₀ s).2| ≤ 1 := by
    rw [attractorCharCurve_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-s) * |p₀.1 * Real.sin s + p₀.2 * Real.cos s|
          ≤ Real.exp (-s) * (|p₀.1 * Real.sin s| + |p₀.2 * Real.cos s|) := by
            gcongr
            exact abs_add_le _ _
      _ = Real.exp (-s) * (|p₀.1| * |Real.sin s| + |p₀.2| * |Real.cos s|) := by
            rw [abs_mul, abs_mul]
      _ ≤ Real.exp (-s) * (1 * |Real.sin s| + 1 * |Real.cos s|) := by
            gcongr
      _ = Real.exp (-s) * (|Real.cos s| + |Real.sin s|) := by ring
      _ ≤ 1 := htrig
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

/-- Characterization of the boundary $\partial[-1, 1]^2$ in terms of the four boundary segments
$x = \pm 1, y \in [-1, 1]$ and $y = \pm 1, x \in [-1, 1]$ (`ms.tex:680`). -/
theorem mem_frontier_unitSquare_iff (p : ℝ × ℝ) :
    p ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ↔
      ((p.1 = -1 ∨ p.1 = 1) ∧ p.2 ∈ Icc (-1 : ℝ) 1) ∨
        (p.1 ∈ Icc (-1 : ℝ) 1 ∧ (p.2 = -1 ∨ p.2 = 1)) := by
  have hcl : closure (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    (isClosed_Icc.prod isClosed_Icc).closure_eq
  have hint : interior (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [interior_prod_eq, interior_Icc]
  rw [frontier, hcl, hint, Set.mem_sdiff, mem_prod, mem_prod, mem_Icc, mem_Icc, mem_Ioo, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnot⟩
    by_cases hx : -1 < p.1 ∧ p.1 < 1
    · have hy : ¬(-1 < p.2 ∧ p.2 < 1) := fun h ↦ hnot ⟨hx, h⟩
      refine Or.inr ⟨⟨hx1, hx2⟩, ?_⟩
      rcases eq_or_lt_of_le hy1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hy2 with h2 | h2
        · exact Or.inr h2
        · exact False.elim (hy ⟨h, h2⟩)
    · refine Or.inl ⟨?_, ⟨hy1, hy2⟩⟩
      rcases eq_or_lt_of_le hx1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hx2 with h2 | h2
        · exact Or.inr h2
        · exact False.elim (hx ⟨h, h2⟩)
  · rintro (⟨h1 | h1, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, h2 | h2⟩)
    · refine ⟨⟨⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩, fun h ↦ by linarith [h.1.1]⟩
    · refine ⟨⟨⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩, fun h ↦ by linarith [h.1.2]⟩
    · refine ⟨⟨⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.2.1]⟩
    · refine ⟨⟨⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.2.2]⟩

private lemma attractorCharCurve_add (p : ℝ × ℝ) (u s : ℝ) :
    attractorCharCurve (attractorCharCurve p u) s = attractorCharCurve p (u + s) := by
  ext <;> simp only [attractorCharCurve_apply, Real.cos_add, Real.sin_add]
  · rw [show -(u + s) = -s + -u by ring, Real.exp_add]
    ring
  · rw [show -(u + s) = -s + -u by ring, Real.exp_add]
    ring

private lemma attractorCharCurve_normSq (p : ℝ × ℝ) (u : ℝ) :
    (attractorCharCurve p u).1 ^ 2 + (attractorCharCurve p u).2 ^ 2 =
      Real.exp (-2 * u) * (p.1 ^ 2 + p.2 ^ 2) := by
  simp only [attractorCharCurve_apply]
  have htrig : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
  have hexp : Real.exp (-u) ^ 2 = Real.exp (-2 * u) := by
    rw [sq, ← Real.exp_add, show -u + -u = -2 * u by ring]
  calc
    (Real.exp (-u) * (p.1 * Real.cos u - p.2 * Real.sin u)) ^ 2 +
        (Real.exp (-u) * (p.1 * Real.sin u + p.2 * Real.cos u)) ^ 2
        = Real.exp (-u) ^ 2 * ((p.1 ^ 2 + p.2 ^ 2) * (Real.cos u ^ 2 + Real.sin u ^ 2)) := by
          ring
    _ = Real.exp (-2 * u) * (p.1 ^ 2 + p.2 ^ 2) := by rw [htrig, mul_one, hexp]

/-- Phase-portrait reachability property on $\Omega = [-1, 1]^2$ for the Section 7.4.1 spiral
attractor (`fig:characteristics`, Figure 5a, `assets/characteristics.pdf`): every point
$p \in [-1, 1]^2$ is either the equilibrium $(0, 0)$ of $(-x - y, x - y)$ or is reached in
$[-1, 1]^2$ along a forward characteristic curve `attractorCharCurve p₀` starting at some
$p_0 \in \partial[-1, 1]^2$. -/
theorem sec741_attractor_reach_or_eq {p : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    p = (0, 0) ∨
      ∃ p₀ ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), ∃ sStar : ℝ,
        0 ≤ sStar ∧ attractorCharCurve p₀ sStar = p ∧
        ∀ s ∈ Icc 0 sStar, attractorCharCurve p₀ s ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  by_cases hp0 : p = (0, 0)
  · exact Or.inl hp0
  · refine Or.inr ?_
    let γ_back : ℝ → ℝ × ℝ := fun τ ↦ attractorCharCurve p (-τ)
    let M : ℝ → ℝ := fun τ ↦ max |(γ_back τ).1| |(γ_back τ).2|
    have hγ_cont : Continuous γ_back := by
      rw [show γ_back = fun τ ↦
          (Real.exp τ * (p.1 * Real.cos (-τ) - p.2 * Real.sin (-τ)),
            Real.exp τ * (p.1 * Real.sin (-τ) + p.2 * Real.cos (-τ))) from by
        ext τ <;> simp only [γ_back, attractorCharCurve_apply, neg_neg]]
      fun_prop
    have hM_cont : Continuous M :=
      (continuous_fst.comp hγ_cont).abs.max (continuous_snd.comp hγ_cont).abs
    have hM_nonneg : ∀ τ : ℝ, 0 ≤ M τ := fun τ ↦ le_max_of_le_left (abs_nonneg _)
    have hr2_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle
      have hnonpos : p.1 ^ 2 + p.2 ^ 2 ≤ 0 := le_of_not_gt hle
      have h1 : p.1 = 0 := sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg p.2]) (sq_nonneg p.1))
      have h2 : p.2 = 0 := sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg p.1]) (sq_nonneg p.2))
      exact hp0 (Prod.ext h1 h2)
    let T₀ : ℝ := 1 / (p.1 ^ 2 + p.2 ^ 2)
    have hT₀_pos : 0 < T₀ := one_div_pos.mpr hr2_pos
    have hM_T₀ : 1 ≤ M T₀ := by
      have hexp : 1 + 2 * T₀ ≤ Real.exp (2 * T₀) := by
        linarith [Real.add_one_le_exp (2 * T₀)]
      have hnormSq : (γ_back T₀).1 ^ 2 + (γ_back T₀).2 ^ 2 =
          Real.exp (2 * T₀) * (p.1 ^ 2 + p.2 ^ 2) := by
        dsimp only [γ_back]
        rw [attractorCharCurve_normSq, show -2 * -T₀ = 2 * T₀ by ring]
      have hsq_le : (γ_back T₀).1 ^ 2 + (γ_back T₀).2 ^ 2 ≤ 2 * (M T₀) ^ 2 := by
        have h1 : (γ_back T₀).1 ^ 2 ≤ (M T₀) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (γ_back T₀).1, hM_nonneg T₀])
            (le_max_left _ _)
        have h2 : (γ_back T₀).2 ^ 2 ≤ (M T₀) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (γ_back T₀).2, hM_nonneg T₀])
            (le_max_right _ _)
        linarith
      have hmul : (1 + 2 * T₀) * (p.1 ^ 2 + p.2 ^ 2) ≤
          Real.exp (2 * T₀) * (p.1 ^ 2 + p.2 ^ 2) :=
        mul_le_mul_of_nonneg_right hexp hr2_pos.le
      have hval : (1 + 2 * T₀) * (p.1 ^ 2 + p.2 ^ 2) = (p.1 ^ 2 + p.2 ^ 2) + 2 := by
        dsimp only [T₀]
        rw [add_mul, one_mul, mul_assoc, one_div_mul_cancel hr2_pos.ne', mul_one]
      have hMsq : 1 < (M T₀) ^ 2 := by linarith
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [hM_nonneg T₀]
    let S : Set ℝ := {τ ∈ Icc 0 T₀ | 1 ≤ M τ}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hM_cont)
    have hS_ne : S.Nonempty := ⟨T₀, ⟨hT₀_pos.le, le_rfl⟩, hM_T₀⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hτ ↦ hτ.1.1⟩
    let τStar : ℝ := sInf S
    have hτStar_mem : τStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτStar_ge : 0 ≤ τStar := hτStar_mem.1.1
    have hτStar_le : τStar ≤ T₀ := hτStar_mem.1.2
    have hM_lt : ∀ τ ∈ Ico 0 τStar, M τ < 1 := by
      intro τ hτ
      have hnot : τ ∉ S := notMem_of_lt_csInf hτ.2 hS_bdd
      have hIcc : τ ∈ Icc 0 T₀ := ⟨hτ.1, hτ.2.le.trans hτStar_le⟩
      exact lt_of_not_ge fun hge ↦ hnot ⟨hIcc, hge⟩
    have hM_zero : M 0 ≤ 1 := by
      have hγ0 : γ_back 0 = p := by
        dsimp only [γ_back]
        rw [neg_zero]
        exact (attractorCharCurve_isIntegralCurve p 0).1
      rw [show M 0 = max |(γ_back 0).1| |(γ_back 0).2| from rfl, hγ0]
      exact max_le (abs_le.mpr hp.1) (abs_le.mpr hp.2)
    have hM_le : M τStar ≤ 1 := by
      rcases eq_or_lt_of_le hτStar_ge with h0 | hpos
      · exact h0 ▸ hM_zero
      · by_contra hgt
        have hlt : 1 < M τStar := lt_of_not_ge hgt
        have hnhds : {τ : ℝ | 1 < M τ} ∈ 𝓝 τStar :=
          hM_cont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let τ₁ : ℝ := max 0 (τStar - δ / 2)
        have hτ₁_mem : τ₁ ∈ Ico 0 τStar :=
          ⟨le_max_left _ _, max_lt hpos (by linarith)⟩
        have hτ₁_dist : τ₁ ∈ Metric.ball τStar δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          refine ⟨?_, ?_⟩
          · have : τStar - δ / 2 ≤ τ₁ := le_max_right _ _
            linarith
          · have : τ₁ < τStar := hτ₁_mem.2
            linarith
        exact (hM_lt τ₁ hτ₁_mem).not_ge (hball hτ₁_dist).le
    have hM_eq : M τStar = 1 := le_antisymm hM_le hτStar_mem.2
    have hflow : ∀ s : ℝ, attractorCharCurve (γ_back τStar) s = γ_back (τStar - s) := by
      intro s
      dsimp only [γ_back]
      rw [attractorCharCurve_add]
      congr 1
      ring
    refine ⟨γ_back τStar, ?_, τStar, hτStar_ge, ?_, ?_⟩
    · rw [mem_frontier_unitSquare_iff]
      have h1 : |(γ_back τStar).1| ≤ 1 := (le_max_left _ _).trans hM_le
      have h2 : |(γ_back τStar).2| ≤ 1 := (le_max_right _ _).trans hM_le
      rcases le_total |(γ_back τStar).1| |(γ_back τStar).2| with hle | hle
      · have heq : |(γ_back τStar).2| = 1 := (max_eq_right hle).symm.trans hM_eq
        rcases (abs_eq zero_le_one).mp heq with hy | hy
        · exact Or.inr ⟨abs_le.mp h1, Or.inr hy⟩
        · exact Or.inr ⟨abs_le.mp h1, Or.inl hy⟩
      · have heq : |(γ_back τStar).1| = 1 := (max_eq_left hle).symm.trans hM_eq
        rcases (abs_eq zero_le_one).mp heq with hx | hx
        · exact Or.inl ⟨Or.inr hx, abs_le.mp h2⟩
        · exact Or.inl ⟨Or.inl hx, abs_le.mp h2⟩
    · rw [hflow, sub_self]
      dsimp only [γ_back]
      rw [neg_zero]
      exact (attractorCharCurve_isIntegralCurve p 0).1
    · intro s hs
      rw [hflow]
      have hτs : τStar - s ∈ Icc 0 τStar := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hM_τs : M (τStar - s) ≤ 1 := by
        rcases eq_or_lt_of_le hτs.2 with heq | hlt
        · rw [heq]; exact hM_le
        · exact (hM_lt _ ⟨hτs.1, hlt⟩).le
      exact ⟨abs_le.mp ((le_max_left _ _).trans hM_τs),
        abs_le.mp ((le_max_right _ _).trans hM_τs)⟩

private lemma sec741_exact_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * q.1 + 3 * q.2)
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 3)

private lemma sec741_exact_pde_eq (p : ℝ × ℝ) :
    firstOrderPdeOp (fun q ↦ -q.1 - q.2) (fun q ↦ q.1 - q.2) (fun _ ↦ 1)
      (fun q ↦ 2 * q.1 + 3 * q.2) p = 3 * p.1 - 2 * p.2 := by
  simp only [firstOrderPdeOp_apply, (sec741_exact_hasFDerivAt p).fderiv,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- Section 7.4.1 spiral attractor PDE verification (`eq:attractor`, `ms.tex:676–688`,
Algorithm 6): on $\Omega = [-1, 1]^2$, $v(x, y) = 2x + 3y$ solves
$(-x - y)v_x + (x - y)v_y + v = 3x - 2y$ and matches the Dirichlet boundary constraints on
$\Gamma = \partial[-1, 1]^2$, and along any characteristic curve starting at $p_0 \in \Gamma$
the general characteristic error bound holds for any differentiable candidate $u$ on $\Omega$
matching $v$ on $\Gamma$. -/
theorem sec741_attractor_pde_bound {u r : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, DifferentiableAt ℝ u p)
    (hr_cont : ContinuousOn r (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hbc : ∀ p ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), u p = 2 * p.1 + 3 * p.2)
    (hu_eq : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      firstOrderPdeOp (fun q ↦ -q.1 - q.2) (fun q ↦ q.1 - q.2) (fun _ ↦ 1) u p =
        (3 * p.1 - 2 * p.2) + r p)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    {sStar : ℝ} (hsStar : 0 ≤ sStar) :
    let v : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2
    (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      firstOrderPdeOp (fun q ↦ -q.1 - q.2) (fun q ↦ q.1 - q.2) (fun _ ↦ 1) v p =
        3 * p.1 - 2 * p.2) ∧
      |errFun u v (attractorCharCurve p₀ sStar)| ≤
        charGeneralBound (fun _ ↦ 1) r (attractorCharCurve p₀) sStar := by
  intro v
  have hΩ_closed : IsClosed (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isClosed_Icc.prod isClosed_Icc
  have hp₀_mem : p₀ ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := hΩ_closed.frontier_subset hp₀
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) sStar,
      attractorCharCurve p₀ s ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hs ↦ attractorCharCurve_mem_unitSquare hp₀_mem hs.1
  obtain ⟨hγ0, hγ⟩ := attractorCharCurve_isIntegralCurve p₀ sStar
  have hγ0_mem : attractorCharCurve p₀ 0 ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [hγ0]
    exact hp₀
  refine ⟨fun p _ ↦ sec741_exact_pde_eq p, ?_⟩
  exact abs_errFun_le_charGeneralBound (f := fun q : ℝ × ℝ ↦ 3 * q.1 - 2 * q.2) hsStar hγ
    hγ0_mem hbc
    (fun s hs ↦ hu _ (hγ_mem s hs))
    (fun s _ ↦ (sec741_exact_hasFDerivAt _).differentiableAt)
    continuousOn_const
    (hr_cont.comp hγ.continuousOn hγ_mem)
    (fun s _ ↦ sec741_exact_pde_eq _)
    (fun s hs ↦ hu_eq _ (hγ_mem s hs))

/-- Uniform constant error bound for the Section 7.4.1 spiral attractor PDE (`eq:attractor`,
`ms.tex:676–688`) combining `sec741_attractor_reach_or_eq` with Algorithm 5
(`abs_errFun_le_constBound_sSup_of_isCompact`). -/
theorem sec741_attractor_const_bound {u r : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, DifferentiableAt ℝ u p)
    (hr_cont : ContinuousOn r (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hbc : ∀ p ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), u p = 2 * p.1 + 3 * p.2)
    (hu_eq : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      firstOrderPdeOp (fun q ↦ -q.1 - q.2) (fun q ↦ q.1 - q.2) (fun _ ↦ 1) u p =
        (3 * p.1 - 2 * p.2) + r p) :
    ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      |errFun u (fun q ↦ 2 * q.1 + 3 * q.2) p| ≤
        sSup ((fun q ↦ |r q|) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  simpa only [div_one] using abs_errFun_le_constBound_sSup_of_isCompact
    (isCompact_Icc.prod isCompact_Icc) (fun _ _ ↦ zero_lt_one) continuousOn_const hr_cont
    hu (fun p _ ↦ (sec741_exact_hasFDerivAt p).differentiableAt)
    (fun p _ ↦ sec741_exact_pde_eq p) hu_eq hbc fun p hp ↦ by
      rcases sec741_attractor_reach_or_eq hp with rfl | ⟨p₀, hp₀, sStar, hsStar, hγ_end, hγ_mem⟩
      · exact Or.inl ⟨by norm_num, by norm_num⟩
      · exact Or.inr ⟨sStar, attractorCharCurve p₀, hsStar,
          by rw [(attractorCharCurve_isIntegralCurve p₀ sStar).1]; exact hp₀,
          hγ_end, hγ_mem, (attractorCharCurve_isIntegralCurve p₀ sStar).2⟩

/-- Section 7.4.2 outflow PDE verification (`eq:hard-to-solve-characteristics`,
`ms.tex:691–702`): on $\Omega = [-1, 1]^2$, $v(x, y) = 2$ solves
$(x^2 + y^2 + 1)v_x + (x^2 - y^2 + 2)v_y + (3 - 2x)v = 6 - 4x$ with Dirichlet conditions
$v(-1, y) = 2$ and $v(x, 1) = 2$, and the reaction coefficient $c(x, y) = 3 - 2x \ge 1 > 0$ is
strictly positive everywhere on $\Omega$. -/
theorem sec742_outflow_pde_data :
    let Ω : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    let Γ : Set (ℝ × ℝ) := ({(-1 : ℝ)} ×ˢ Icc (-1 : ℝ) 1) ∪ (Icc (-1 : ℝ) 1 ×ˢ {(1 : ℝ)})
    let a : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2 + 1
    let b : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2 + 2
    let c : ℝ × ℝ → ℝ := fun p ↦ 3 - 2 * p.1
    let f : ℝ × ℝ → ℝ := fun p ↦ 6 - 4 * p.1
    let v : ℝ × ℝ → ℝ := fun _ ↦ 2
    (∀ p ∈ Ω, 1 ≤ c p) ∧
      (∀ p ∈ Γ, v p = 2) ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p) := by
  intro Ω Γ a b c f v
  refine ⟨fun p hp ↦ by dsimp only [c]; linarith [hp.1.2], fun _ _ ↦ rfl, fun p _ ↦ ?_⟩
  simp only [firstOrderPdeOp_apply, v, fderiv_const_apply, zero_apply,
    mul_zero, add_zero, zero_add, c, f]
  ring

/-- Non-vacuity witness for Section 7.4.1 (`eq:attractor`, `ms.tex:676–688`): the polynomial
candidate $u(x, y) = 2x + 3y + (1 - x^2)(1 - y^2)$ matches the Dirichlet data on
$\partial[-1, 1]^2$, has nonzero residual $r(0, 0) = 1 \ne 0$, and satisfies
`sec741_attractor_pde_bound` along `attractorCharCurve (1, 0)`. -/
theorem sec741_attractor_witness :
    ∃ (u r : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (sStar : ℝ),
      p₀ ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧ 0 ≤ sStar ∧
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, DifferentiableAt ℝ u p) ∧
      ContinuousOn r (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ p ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), u p = 2 * p.1 + 3 * p.2) ∧
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        firstOrderPdeOp (fun q ↦ -q.1 - q.2) (fun q ↦ q.1 - q.2) (fun _ ↦ 1) u p =
          (3 * p.1 - 2 * p.2) + r p) ∧
      r (0, 0) ≠ 0 ∧
      |errFun u (fun p ↦ 2 * p.1 + 3 * p.2) (attractorCharCurve p₀ sStar)| ≤
        charGeneralBound (fun _ ↦ 1) r (attractorCharCurve p₀) sStar := by
  let u : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2 + (1 - p.1 ^ 2) * (1 - p.2 ^ 2)
  have hu_fd : ∀ p : ℝ × ℝ, HasFDerivAt u
      ((2 - 2 * p.1 * (1 - p.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 - 2 * p.2 * (1 - p.1 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p ↦ by
    have h1x : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1 ^ 2)
        ((-2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      refine ((((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2).const_sub (1 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [smul_eq_mul]
    have h1y : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.2 ^ 2)
        ((-2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      refine ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2).const_sub (1 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [smul_eq_mul]
    have hlin1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * q.1)
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 2
    have hlin2 : HasFDerivAt (fun q : ℝ × ℝ ↦ 3 * q.2)
        ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 3
    refine ((hlin1.fun_add hlin2).fun_add (h1x.fun_mul h1y)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul]; ring
  let r : ℝ × ℝ → ℝ := fun p ↦
    firstOrderPdeOp (fun q ↦ -q.1 - q.2) (fun q ↦ q.1 - q.2) (fun _ ↦ 1) u p -
      (3 * p.1 - 2 * p.2)
  have hr_eq : ∀ p : ℝ × ℝ, r p = (-p.1 - p.2) * (2 - 2 * p.1 * (1 - p.2 ^ 2)) +
      (p.1 - p.2) * (3 - 2 * p.2 * (1 - p.1 ^ 2)) + u p - (3 * p.1 - 2 * p.2) := fun p ↦ by
    simp only [r, firstOrderPdeOp_apply, (hu_fd p).fderiv, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    ring
  have hr_cont : Continuous r := by
    rw [show r = _ from funext hr_eq]; fun_prop
  have hp₀ : (1, 0) ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (mem_frontier_unitSquare_iff (1, 0)).mpr (Or.inl ⟨Or.inr rfl, by norm_num, by norm_num⟩)
  have hbc : ∀ p ∈ frontier (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), u p = 2 * p.1 + 3 * p.2 := by
    intro p hp
    rcases (mem_frontier_unitSquare_iff p).mp hp with ⟨h1 | h1, _⟩ | ⟨_, h2 | h2⟩
    · simp [u, h1]
    · simp [u, h1]
    · simp [u, h2]
    · simp [u, h2]
  have hu_eq : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      firstOrderPdeOp (fun q ↦ -q.1 - q.2) (fun q ↦ q.1 - q.2) (fun _ ↦ 1) u p =
        (3 * p.1 - 2 * p.2) + r p := fun p _ ↦ by dsimp only [r]; ring
  refine ⟨u, r, (1, 0), 1, hp₀, zero_le_one, fun p _ ↦ (hu_fd p).differentiableAt,
    hr_cont.continuousOn, hbc, hu_eq, by rw [hr_eq]; norm_num [u],
    (sec741_attractor_pde_bound (fun p _ ↦ (hu_fd p).differentiableAt)
      hr_cont.continuousOn hbc hu_eq hp₀ zero_le_one).2⟩

private lemma abs_cl_sub_cl_le (z₁ z₂ : ℝ) :
    |max (-1 : ℝ) (min 1 z₁) - max (-1 : ℝ) (min 1 z₂)| ≤ |z₁ - z₂| := by
  have hmax : ∀ a b c : ℝ, |max a b - max a c| ≤ |b - c| := fun a b c ↦ by
    simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (b - c), neg_le_abs (b - c)]
  have hmin : ∀ a b c : ℝ, |min a b - min a c| ≤ |b - c| := fun a b c ↦ by
    simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (b - c), neg_le_abs (b - c)]
  exact (hmax (-1) (min 1 z₁) (min 1 z₂)).trans (hmin 1 z₁ z₂)

/-- Section 7.4.2 inflow-boundary constant PDE bound (`eq:hard-to-solve-characteristics`,
`ms.tex:691–702`): on $\Omega = [-1, 1]^2$, if Dirichlet boundary data $u = v$ is prescribed on
the inflow boundary $\Gamma_{\mathrm{in}} = (\{-1\} \times [-1, 1]) \cup ([-1, 1] \times \{-1\})$,
then every $p \in \Omega$ is reached by a forward characteristic curve of
$(x^2 + y^2 + 1, x^2 - y^2 + 2)$ starting in $\Gamma_{\mathrm{in}}$, and any $u, v$ solving
$(x^2 + y^2 + 1)w_x + (x^2 - y^2 + 2)w_y + (3 - 2x)w = f$ with residual $r$ satisfies
$|u(p) - v(p)| \le \sup_{q \in \Omega} |r(q) / (3 - 2q_1)|$ everywhere on $\Omega$. -/
theorem sec742_inflow_pde_const_bound {u v f r : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, DifferentiableAt ℝ u p)
    (hv : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, DifferentiableAt ℝ v p)
    (hr_cont : ContinuousOn r (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hv_eq : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      firstOrderPdeOp (fun q ↦ q.1 ^ 2 + q.2 ^ 2 + 1) (fun q ↦ q.1 ^ 2 - q.2 ^ 2 + 2)
        (fun q ↦ 3 - 2 * q.1) v p = f p)
    (hu_eq : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      firstOrderPdeOp (fun q ↦ q.1 ^ 2 + q.2 ^ 2 + 1) (fun q ↦ q.1 ^ 2 - q.2 ^ 2 + 2)
        (fun q ↦ 3 - 2 * q.1) u p = f p + r p)
    (hbc : ∀ p ∈ ({(-1 : ℝ)} ×ˢ Icc (-1 : ℝ) 1) ∪ (Icc (-1 : ℝ) 1 ×ˢ {(-1 : ℝ)}), u p = v p) :
    let Ω : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    let Γin : Set (ℝ × ℝ) := ({(-1 : ℝ)} ×ˢ Icc (-1 : ℝ) 1) ∪ (Icc (-1 : ℝ) 1 ×ˢ {(-1 : ℝ)})
    let a : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 + q.2 ^ 2 + 1
    let b : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 - q.2 ^ 2 + 2
    let c : ℝ × ℝ → ℝ := fun q ↦ 3 - 2 * q.1
    (∀ p ∈ Ω, ∃ (sStar : ℝ) (γ : ℝ → ℝ × ℝ),
      0 ≤ sStar ∧ γ 0 ∈ Γin ∧ γ sStar = p ∧
      (∀ s ∈ Icc 0 sStar, γ s ∈ Ω) ∧
      IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar)) ∧
      ∀ p ∈ Ω, |errFun u v p| ≤ sSup ((fun q ↦ |r q / c q|) '' Ω) := by
  intro Ω Γin a b c
  let cl : ℝ → ℝ := fun z ↦ max (-1 : ℝ) (min 1 z)
  let V : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ q ↦ (a (cl q.1, cl q.2), b (cl q.1, cl q.2))
  have hcl_mem : ∀ z : ℝ, cl z ∈ Icc (-1 : ℝ) 1 := fun z ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hV_eq_on : ∀ q ∈ Ω, V 0 q = (a q, b q) := fun q hq ↦ by
    dsimp only [V, cl]; rw [min_eq_right hq.1.2, max_eq_right hq.1.1,
      min_eq_right hq.2.2, max_eq_right hq.2.1]
  have hV_ge_one : ∀ q : ℝ × ℝ, 1 ≤ (V 0 q).1 ∧ 1 ≤ (V 0 q).2 := fun q ↦ by
    have hysq : (cl q.2) ^ 2 ≤ 1 := by nlinarith [(hcl_mem q.2).1, (hcl_mem q.2).2]
    dsimp only [V, a, b]
    exact ⟨by linarith [sq_nonneg (cl q.1), sq_nonneg (cl q.2)], by linarith [sq_nonneg (cl q.1)]⟩
  have hV_norm : ∀ q : ℝ × ℝ, ‖V 0 q‖ ≤ ((3 : NNReal) : ℝ) := fun q ↦ by
    have hxsq : (cl q.1) ^ 2 ≤ 1 := by nlinarith [(hcl_mem q.1).1, (hcl_mem q.1).2]
    have hysq : (cl q.2) ^ 2 ≤ 1 := by nlinarith [(hcl_mem q.2).1, (hcl_mem q.2).2]
    have h1 : |(V 0 q).1| ≤ 3 := by
      rw [abs_le]; dsimp only [V, a]
      constructor <;> nlinarith [sq_nonneg (cl q.1), sq_nonneg (cl q.2)]
    have h2 : |(V 0 q).2| ≤ 3 := by
      rw [abs_le]; dsimp only [V, b]
      constructor <;> nlinarith [sq_nonneg (cl q.1), sq_nonneg (cl q.2)]
    rw [Prod.norm_def]; exact max_le (by simpa using h1) (by simpa using h2)
  have hV_lip : LipschitzWith 4 (V 0) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq_le : ∀ z₁ z₂ : ℝ, |z₁ - z₂| ≤ ‖p - q‖ →
        |(cl z₁) ^ 2 - (cl z₂) ^ 2| ≤ 2 * ‖p - q‖ := fun z₁ z₂ hdz ↦ by
      have hsum : |cl z₁ + cl z₂| ≤ 2 := abs_le.mpr
        ⟨by linarith [(hcl_mem z₁).1, (hcl_mem z₂).1],
         by linarith [(hcl_mem z₁).2, (hcl_mem z₂).2]⟩
      rw [show (cl z₁) ^ 2 - (cl z₂) ^ 2 = (cl z₁ + cl z₂) * (cl z₁ - cl z₂) by ring, abs_mul]
      exact mul_le_mul hsum ((abs_cl_sub_cl_le z₁ z₂).trans hdz) (abs_nonneg _) (by norm_num)
    have hxsq := hsq_le p.1 q.1 (by simpa using norm_fst_le (p - q))
    have hysq := hsq_le p.2 q.2 (by simpa using norm_snd_le (p - q))
    have h1 : |(V 0 p).1 - (V 0 q).1| ≤ 4 * ‖p - q‖ := by
      rw [show (V 0 p).1 - (V 0 q).1 =
          ((cl p.1) ^ 2 - (cl q.1) ^ 2) + ((cl p.2) ^ 2 - (cl q.2) ^ 2) by
        dsimp only [V, a]; ring]
      exact (abs_add_le _ _).trans (by linarith)
    have h2 : |(V 0 p).2 - (V 0 q).2| ≤ 4 * ‖p - q‖ := by
      rw [show (V 0 p).2 - (V 0 q).2 =
          ((cl p.1) ^ 2 - (cl q.1) ^ 2) - ((cl p.2) ^ 2 - (cl q.2) ^ 2) by
        dsimp only [V, b]; ring]
      exact (abs_sub _ _).trans (by linarith)
    rw [Prod.norm_def]; exact max_le (by simpa using h1) (by simpa using h2)
  have hreach : ∀ p ∈ Ω, ∃ (sStar : ℝ) (γ : ℝ → ℝ × ℝ),
      0 ≤ sStar ∧ γ 0 ∈ Γin ∧ γ sStar = p ∧
      (∀ s ∈ Icc 0 sStar, γ s ∈ Ω) ∧
      IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar) := by
    intro p hp
    have hPL : IsPicardLindelof V (tmin := -2) (tmax := 0) ⟨0, by norm_num⟩
        p (6 : NNReal) 0 3 4 :=
      ⟨fun _ _ ↦ hV_lip.lipschitzOnWith, fun _ _ ↦ continuousOn_const,
        fun _ _ q _ ↦ hV_norm q, by norm_num⟩
    obtain ⟨α, hα0, hα_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hα_val : α 0 = p := hα0
    have hα_cont : ContinuousOn α (Icc (-2 : ℝ) 0) :=
      fun t ht ↦ (hα_deriv t ht).continuousWithinAt
    have hmono_aux : ∀ (clm : ℝ × ℝ →L[ℝ] ℝ), (∀ q, 1 ≤ clm (V 0 q)) →
        MonotoneOn (fun t ↦ clm (α t) - t) (Icc (-2 : ℝ) 0) := fun clm hge ↦
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-2 : ℝ) 0)
        ((clm.continuous.comp_continuousOn hα_cont).sub continuousOn_id)
        (fun t ht ↦ ((clm.hasFDerivAt.comp_hasDerivWithinAt t
          (hα_deriv t (interior_subset ht))).sub (hasDerivAt_id' t).hasDerivWithinAt).mono
          interior_subset)
        (fun t _ ↦ by linarith [hge (α t)])
    have hg1 := hmono_aux (ContinuousLinearMap.fst ℝ ℝ ℝ) fun q ↦ (hV_ge_one q).1
    have hg2 := hmono_aux (ContinuousLinearMap.snd ℝ ℝ ℝ) fun q ↦ (hV_ge_one q).2
    have hα1_mono : MonotoneOn (fun t ↦ (α t).1) (Icc (-2 : ℝ) 0) :=
      fun _ h₁ _ h₂ hle ↦ by
        have h := hg1 h₁ h₂ hle
        simp only [ContinuousLinearMap.coe_fst'] at h
        linarith
    have hα2_mono : MonotoneOn (fun t ↦ (α t).2) (Icc (-2 : ℝ) 0) :=
      fun _ h₁ _ h₂ hle ↦ by
        have h := hg2 h₁ h₂ hle
        simp only [ContinuousLinearMap.coe_snd'] at h
        linarith
    have hm_cont : ContinuousOn (fun t ↦ min (α t).1 (α t).2) (Icc (-2 : ℝ) 0) :=
      ContinuousOn.inf (continuous_fst.comp_continuousOn hα_cont)
        (continuous_snd.comp_continuousOn hα_cont)
    have hneg2 : (-2 : ℝ) ∈ Icc (-2 : ℝ) 0 := by norm_num
    have hzero : (0 : ℝ) ∈ Icc (-2 : ℝ) 0 := by norm_num
    have hm_lo : min (α (-2)).1 (α (-2)).2 ≤ -1 := min_le_of_left_le
      (by have := hg1 hneg2 hzero (by norm_num); simp [hα_val] at this; linarith [hp.1.2])
    have hm_hi : (-1 : ℝ) ≤ min (α 0).1 (α 0).2 := by
      rw [hα_val]; exact le_min hp.1.1 hp.2.1
    obtain ⟨tStar, htStar_mem, htStar_eq⟩ :=
      intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 0) hm_cont ⟨hm_lo, hm_hi⟩
    have htStar_min : min (α tStar).1 (α tStar).2 = -1 := htStar_eq
    let sStar : ℝ := -tStar
    let γ : ℝ → ℝ × ℝ := fun s ↦ α (tStar + s)
    have hγ_mem_Icc : ∀ s ∈ Icc 0 sStar, tStar + s ∈ Icc (-2 : ℝ) 0 := fun s hs ↦
      ⟨by linarith [htStar_mem.1, hs.1], by linarith [hs.2]⟩
    have hγ0_mem : γ 0 ∈ Γin := by
      have h1_le : (α tStar).1 ≤ 1 :=
        (hα1_mono htStar_mem hzero htStar_mem.2).trans (by dsimp only; rw [hα_val]; exact hp.1.2)
      have h2_le : (α tStar).2 ≤ 1 :=
        (hα2_mono htStar_mem hzero htStar_mem.2).trans (by dsimp only; rw [hα_val]; exact hp.2.2)
      change α (tStar + 0) ∈ Γin; rw [add_zero]
      rcases min_eq_iff.mp htStar_min with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl ⟨h1, ⟨htStar_min ▸ min_le_right _ _, h2_le⟩⟩
      · exact Or.inr ⟨⟨htStar_min ▸ min_le_left _ _, h1_le⟩, h2⟩
    have hγ_in_Ω : ∀ s ∈ Icc 0 sStar, γ s ∈ Ω := fun s hs ↦
      ⟨⟨(htStar_min ▸ min_le_left _ _).trans (hα1_mono htStar_mem (hγ_mem_Icc s hs)
          (by linarith [hs.1])),
        (hα1_mono (hγ_mem_Icc s hs) hzero (by linarith [hs.2])).trans
          (by dsimp only; rw [hα_val]; exact hp.1.2)⟩,
       ⟨(htStar_min ▸ min_le_right _ _).trans (hα2_mono htStar_mem (hγ_mem_Icc s hs)
          (by linarith [hs.1])),
        (hα2_mono (hγ_mem_Icc s hs) hzero (by linarith [hs.2])).trans
          (by dsimp only; rw [hα_val]; exact hp.2.2)⟩⟩
    have hγ_int : IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar) := fun s hs ↦ by
      have hshift : HasDerivWithinAt (fun x : ℝ ↦ tStar + x) 1 (Icc 0 sStar) s := by
        simpa using ((hasDerivAt_id' s).const_add tStar).hasDerivWithinAt
      have hcomp := (hα_deriv (tStar + s) (hγ_mem_Icc s hs)).scomp s hshift
        fun x hx ↦ hγ_mem_Icc x hx
      rw [one_smul, show V (tStar + s) (α (tStar + s)) = charVecField a b s (γ s) from by
        simpa [charVecField_apply] using hV_eq_on (γ s) (hγ_in_Ω s hs)] at hcomp
      exact hcomp
    exact ⟨sStar, γ, neg_nonneg.mpr htStar_mem.2, hγ0_mem,
      by dsimp only [γ, sStar]; rw [add_neg_cancel, hα_val], hγ_in_Ω, hγ_int⟩
  refine ⟨hreach, abs_errFun_le_constBound_sSup_of_isCompact (isCompact_Icc.prod isCompact_Icc)
    (fun p hp ↦ by dsimp only [c]; linarith [hp.1.2])
    (continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn hr_cont
    hu hv hv_eq hu_eq hbc fun p hp ↦ Or.inr (hreach p hp)⟩

/-- Concrete non-degenerate witness for `sec742_inflow_pde_const_bound` (`ms.tex:691–702`):
with $v(x, y) = 2$ and $u(x, y) = 2 + (x + 1)(y + 1)$, $u$ matches $v$ on the inflow boundary
$\Gamma_{\mathrm{in}} = (\{-1\} \times [-1, 1]) \cup ([-1, 1] \times \{-1\})$, has nonzero
residual $r(1, 1) \ne 0$ and nontrivial error $u(1, 1) - v(1, 1) = 4 \ne 0$, and satisfies all
conclusions of `sec742_inflow_pde_const_bound`. -/
theorem sec742_inflow_witness :
    let Ω : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    let Γin : Set (ℝ × ℝ) := ({(-1 : ℝ)} ×ˢ Icc (-1 : ℝ) 1) ∪ (Icc (-1 : ℝ) 1 ×ˢ {(-1 : ℝ)})
    let a : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 + q.2 ^ 2 + 1
    let b : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 - q.2 ^ 2 + 2
    let c : ℝ × ℝ → ℝ := fun q ↦ 3 - 2 * q.1
    let f : ℝ × ℝ → ℝ := fun q ↦ 6 - 4 * q.1
    let v : ℝ × ℝ → ℝ := fun _ ↦ 2
    ∃ (u r : ℝ × ℝ → ℝ),
      (∀ p ∈ Ω, DifferentiableAt ℝ u p) ∧
      (∀ p ∈ Ω, DifferentiableAt ℝ v p) ∧
      ContinuousOn r Ω ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p) ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p) ∧
      (∀ p ∈ Γin, u p = v p) ∧
      r (1, 1) ≠ 0 ∧
      errFun u v (1, 1) = 4 ∧
      errFun u v (1, 1) ≠ 0 ∧
      (∀ p ∈ Ω, ∃ (sStar : ℝ) (γ : ℝ → ℝ × ℝ),
        0 ≤ sStar ∧ γ 0 ∈ Γin ∧ γ sStar = p ∧
        (∀ s ∈ Icc 0 sStar, γ s ∈ Ω) ∧
        IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar)) ∧
      ∀ p ∈ Ω, |errFun u v p| ≤ sSup ((fun q ↦ |r q / c q|) '' Ω) := by
  intro Ω Γin a b c f v
  let u : ℝ × ℝ → ℝ := fun p ↦ 2 + (p.1 + 1) * (p.2 + 1)
  have hu_fd : ∀ p : ℝ × ℝ, HasFDerivAt u
      ((p.2 + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 + 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p ↦ by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add_const (1 : ℝ)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 + 1) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add_const (1 : ℝ)
    refine ((h1.fun_mul h2).const_add (2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul]
    ring
  let r : ℝ × ℝ → ℝ := fun p ↦ firstOrderPdeOp a b c u p - f p
  have hr_eq : ∀ p : ℝ × ℝ,
      r p = a p * (p.2 + 1) + b p * (p.1 + 1) + c p * u p - f p := fun p ↦ by
    simp only [r, firstOrderPdeOp_apply, (hu_fd p).fderiv, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
  have hr_cont : Continuous r := by
    rw [show r = _ from funext hr_eq]
    fun_prop
  have hu : ∀ p ∈ Ω, DifferentiableAt ℝ u p := fun p _ ↦ (hu_fd p).differentiableAt
  have hv : ∀ p ∈ Ω, DifferentiableAt ℝ v p := fun p _ ↦ differentiableAt_const 2
  have hv_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p := fun p _ ↦ by
    simp only [firstOrderPdeOp_apply, v, fderiv_const_apply, zero_apply,
      mul_zero, add_zero, zero_add, c, f]
    ring
  have hu_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p := fun p _ ↦ by
    dsimp only [r]; ring
  have hbc : ∀ p ∈ Γin, u p = v p := by
    intro p hp
    rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp only [mem_singleton_iff] at h1
      simp only [u, v, h1, neg_add_cancel, zero_mul, add_zero]
    · simp only [mem_singleton_iff] at h2
      simp only [u, v, h2, neg_add_cancel, mul_zero, add_zero]
  have hbound := sec742_inflow_pde_const_bound hu hv hr_cont.continuousOn hv_eq hu_eq hbc
  refine ⟨u, r, hu, hv, hr_cont.continuousOn, hv_eq, hu_eq, hbc, ?_, ?_, ?_, hbound.1, hbound.2⟩
  · rw [hr_eq]; norm_num [a, b, c, f, u]
  · norm_num [errFun_apply, u, v]
  · norm_num [errFun_apply, u, v]

end Papers.arxiv_2306_03786
