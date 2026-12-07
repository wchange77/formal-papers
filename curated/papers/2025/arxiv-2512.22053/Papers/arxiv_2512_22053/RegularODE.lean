/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Regular Parameter-Dependent ODEs and Cauchy Solutions

Regularity, Cauchy solution predicates, two-sided uniqueness, canonical solution selection, and
$C^1$ trajectory regularity for the parameter-dependent ODE system
$$\dot{x}(t) = f(t, x(t), p(t)), \qquad t \in [0, T], \quad x(0) = x_0,$$
with state $x(t) \in \mathbb{R}^n$, parameter $p(t) \in \mathbb{R}^l$, and open domain
$D \subseteq \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^l$, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_22053.IsRegularField`, `Papers.arxiv_2512_22053.isRegularField_def`,
  `Papers.arxiv_2512_22053.isRegularField_iff`, `Papers.arxiv_2512_22053.IsRegularField.isOpen`,
  `Papers.arxiv_2512_22053.IsRegularField.continuousOn`,
  `Papers.arxiv_2512_22053.IsRegularField.differentiableAt_snd`,
  `Papers.arxiv_2512_22053.IsRegularField.continuousOn_fderiv_snd`,
  `Papers.arxiv_2512_22053.IsRegularField.differentiableAt_state`,
  `Papers.arxiv_2512_22053.IsRegularField.differentiableAt_param`,
  `Papers.arxiv_2512_22053.IsRegularField.fderiv_state_eq`,
  `Papers.arxiv_2512_22053.IsRegularField.fderiv_param_eq`,
  `Papers.arxiv_2512_22053.IsRegularField.continuousOn_of_sol`.
* `Papers.arxiv_2512_22053.IsCauchySolOn`, `Papers.arxiv_2512_22053.isCauchySolOn_def`,
  `Papers.arxiv_2512_22053.isCauchySolOn_iff`,
  `Papers.arxiv_2512_22053.IsCauchySolOn.zero_eq`,
  `Papers.arxiv_2512_22053.IsCauchySolOn.mem_domain`,
  `Papers.arxiv_2512_22053.IsCauchySolOn.hasDerivWithinAt`,
  `Papers.arxiv_2512_22053.IsCauchySolOn.continuousOn`.
* `Papers.arxiv_2512_22053.eqOn_Icc_of_isCauchySolOn_at`,
  `Papers.arxiv_2512_22053.eqOn_Icc_of_isCauchySolOn`,
  `Papers.arxiv_2512_22053.cauchySol`, `Papers.arxiv_2512_22053.cauchySol_def`,
  `Papers.arxiv_2512_22053.isCauchySolOn_cauchySol`,
  `Papers.arxiv_2512_22053.cauchySol_zero`,
  `Papers.arxiv_2512_22053.cauchySol_mem_domain`,
  `Papers.arxiv_2512_22053.hasDerivWithinAt_cauchySol`,
  `Papers.arxiv_2512_22053.cauchySol_eqOn_of_isCauchySolOn`,
  `Papers.arxiv_2512_22053.continuousOn_cauchySol`,
  `Papers.arxiv_2512_22053.contDiffOn_cauchySol`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 101–107: joint continuity and continuous $(x, p)$-differentiability of
    $f(t, x, p)$ on the open domain $D \subseteq \mathbb{R}^{1+n+l}$ (`IsRegularField`).
  * Lines 113–125: Cauchy problem $\dot{x} = f(t, x, p(t))$ with $x(0) = x_0$, trajectory
    containment in $D$, uniqueness, and canonical solution $x(t, \{p\})$ on $[0, T]$
    (`IsCauchySolOn`, `eqOn_Icc_of_isCauchySolOn_at`, `eqOn_Icc_of_isCauchySolOn`,
    `cauchySol`, `contDiffOn_cauchySol`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2512_22053

/-! ## Regular ODE Vector Fields and Cauchy Solutions -/

section RegularFieldDefs

variable {n l : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)))

/-- Regularity predicate for `f(t, x, p)` on `D ⊆ ℝ × ℝⁿ × ℝˡ`: `D` is open, `f` is jointly
continuous on `D`, differentiable in `(x, p)` on `D`, and its `(x, p)`-derivative is continuous. -/
@[nolint defsWithUnderscore]
def IsRegularField : Prop :=
  IsOpen D ∧ ContinuousOn f D ∧ (∀ z ∈ D, DifferentiableAt ℝ (fun w ↦ f (z.1, w)) z.2) ∧
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (fun w ↦ f (z.1, w)) z.2) D

/-- Definitional unfolding of `Papers.arxiv_2512_22053.IsRegularField`. -/
theorem isRegularField_def : IsRegularField f D =
    (IsOpen D ∧ ContinuousOn f D ∧ (∀ z ∈ D, DifferentiableAt ℝ (fun w ↦ f (z.1, w)) z.2) ∧
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
        fderiv ℝ (fun w ↦ f (z.1, w)) z.2) D) := by rfl

/-- Characterization of `Papers.arxiv_2512_22053.IsRegularField`. -/
@[grind =] theorem isRegularField_iff {f : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))} :
    IsRegularField f D ↔
      IsOpen D ∧ ContinuousOn f D ∧ (∀ z ∈ D, DifferentiableAt ℝ (fun w ↦ f (z.1, w)) z.2) ∧
        ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
          fderiv ℝ (fun w ↦ f (z.1, w)) z.2) D := by rfl

/-- Solution predicate for $\dot{x}(t) = f(t, x(t), p(t))$ on $[0, T]$ with $x(0) = x_0$ and
$(t, x(t), p(t)) \in D$ for all $t \in [0, T]$. -/
@[nolint defsWithUnderscore]
def IsCauchySolOn (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin l))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, (t, x t, p t) ∈ D) ∧
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (t, x t, p t)) (Set.Icc 0 T) t

/-- Definitional unfolding of `Papers.arxiv_2512_22053.IsCauchySolOn`. -/
theorem isCauchySolOn_def (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin l)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCauchySolOn f D x₀ T p x = (x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, (t, x t, p t) ∈ D) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (t, x t, p t)) (Set.Icc 0 T) t) := by rfl

/-- Characterization of `Papers.arxiv_2512_22053.IsCauchySolOn`. -/
@[grind =] theorem isCauchySolOn_iff {f : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin l)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsCauchySolOn f D x₀ T p x ↔ x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, (t, x t, p t) ∈ D) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f (t, x t, p t)) (Set.Icc 0 T) t := by rfl

/-- Canonical solution curve of `IsCauchySolOn f D x₀ T p`, selected via `Classical.choose` when
a solution exists and defaulting to the constant curve `x₀` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def cauchySol (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin l)) : ℝ → EuclideanSpace ℝ (Fin n) :=
  @dite (ℝ → EuclideanSpace ℝ (Fin n)) (∃ x, IsCauchySolOn f D x₀ T p x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ _ ↦ x₀)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.cauchySol`. -/
theorem cauchySol_def (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin l)) : cauchySol f D x₀ T p =
      @dite (ℝ → EuclideanSpace ℝ (Fin n)) (∃ x, IsCauchySolOn f D x₀ T p x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ _ ↦ x₀) := by rfl

end RegularFieldDefs

section RegularFieldAPI

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}

/-- Openness of the domain `D` of a regular ODE vector field. -/
theorem IsRegularField.isOpen (hf : IsRegularField f D) : IsOpen D := by
  exact (isRegularField_iff.mp hf).1

/-- Joint continuity of a regular ODE vector field on `D`. -/
theorem IsRegularField.continuousOn (hf : IsRegularField f D) : ContinuousOn f D := by
  exact (isRegularField_iff.mp hf).2.1

/-- Joint differentiability in `(x, p)` of a regular ODE vector field on `D`. -/
theorem IsRegularField.differentiableAt_snd (hf : IsRegularField f D)
    {z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)} (hz : z ∈ D) :
    DifferentiableAt ℝ (fun w ↦ f (z.1, w)) z.2 := by
  exact (isRegularField_iff.mp hf).2.2.1 z hz

/-- Joint continuity of the `(x, p)`-Fréchet derivative of a regular ODE vector field on `D`. -/
theorem IsRegularField.continuousOn_fderiv_snd (hf : IsRegularField f D) :
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (fun w ↦ f (z.1, w)) z.2) D := by
  exact (isRegularField_iff.mp hf).2.2.2

/-- Partial differentiability of a regular ODE vector field in the state variable `x`. -/
theorem IsRegularField.differentiableAt_state (hf : IsRegularField f D)
    {z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)} (hz : z ∈ D) :
    DifferentiableAt ℝ (fun y ↦ f (z.1, y, z.2.2)) z.2.1 :=
  ((hf.differentiableAt_snd hz).hasFDerivAt.comp (g := fun w ↦ f (z.1, w)) z.2.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.2.1 z.2.2)).differentiableAt

/-- Partial differentiability of a regular ODE vector field in the parameter variable `p`. -/
theorem IsRegularField.differentiableAt_param (hf : IsRegularField f D)
    {z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)} (hz : z ∈ D) :
    DifferentiableAt ℝ (fun q ↦ f (z.1, z.2.1, q)) z.2.2 :=
  ((hf.differentiableAt_snd hz).hasFDerivAt.comp (g := fun w ↦ f (z.1, w)) z.2.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.2.1 z.2.2)).differentiableAt

/-- Relation between the state partial Fréchet derivative and the joint `(x, p)`-derivative. -/
theorem IsRegularField.fderiv_state_eq (hf : IsRegularField f D)
    {z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)} (hz : z ∈ D) :
    fderiv ℝ (fun y ↦ f (z.1, y, z.2.2)) z.2.1 =
      (fderiv ℝ (fun w ↦ f (z.1, w)) z.2).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l))) :=
  ((hf.differentiableAt_snd hz).hasFDerivAt.comp (g := fun w ↦ f (z.1, w)) z.2.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.2.1 z.2.2)).fderiv

/-- Relation between the parameter partial Fréchet derivative and the joint `(x, p)`-derivative. -/
theorem IsRegularField.fderiv_param_eq (hf : IsRegularField f D)
    {z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)} (hz : z ∈ D) :
    fderiv ℝ (fun q ↦ f (z.1, z.2.1, q)) z.2.2 =
      (fderiv ℝ (fun w ↦ f (z.1, w)) z.2).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin l))) :=
  ((hf.differentiableAt_snd hz).hasFDerivAt.comp (g := fun w ↦ f (z.1, w)) z.2.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.2.1 z.2.2)).fderiv

end RegularFieldAPI

section CauchySolAPI

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin l)}

/-- Initial-value identity `x 0 = x₀` for a Cauchy solution satisfying `IsCauchySolOn`. -/
theorem IsCauchySolOn.zero_eq {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsCauchySolOn f D x₀ T p x) : x 0 = x₀ := by
  exact (isCauchySolOn_iff.mp hx).1

/-- Trajectory containment `(t, x t, p t) ∈ D` on `[0, T]` for `IsCauchySolOn`. -/
theorem IsCauchySolOn.mem_domain {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsCauchySolOn f D x₀ T p x) (t : ℝ) (ht : t ∈ Set.Icc 0 T) : (t, x t, p t) ∈ D := by
  exact (isCauchySolOn_iff.mp hx).2.1 t ht

/-- Differential equation `HasDerivWithinAt x (f (t, x t, p t)) (Set.Icc 0 T) t` for
`IsCauchySolOn`. -/
theorem IsCauchySolOn.hasDerivWithinAt {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsCauchySolOn f D x₀ T p x) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt x (f (t, x t, p t)) (Set.Icc 0 T) t := by
  exact (isCauchySolOn_iff.mp hx).2.2 t ht

/-- Any Cauchy solution satisfying `IsCauchySolOn` is continuous on `[0, T]`. -/
theorem IsCauchySolOn.continuousOn {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsCauchySolOn f D x₀ T p x) : ContinuousOn x (Set.Icc 0 T) :=
  fun t ht ↦ (hx.hasDerivWithinAt t ht).continuousWithinAt

/-- Joint continuity of `t ↦ f (t, x t, p t)` on `[0, T]` along a Cauchy solution. -/
theorem IsRegularField.continuousOn_of_sol {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : IsRegularField f D) (hp : ContinuousOn p (Set.Icc 0 T))
    (hx : IsCauchySolOn f D x₀ T p x) :
    ContinuousOn (fun t ↦ f (t, x t, p t)) (Set.Icc 0 T) :=
  hf.continuousOn.comp (continuousOn_id.prodMk (hx.continuousOn.prodMk hp)) hx.mem_domain

private lemma local_eq_near_of_eq_at
    {x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)} {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : IsRegularField f D) (hp : ContinuousOn p (Set.Icc 0 T))
    (hx₁ : IsCauchySolOn f D x₁₀ T p x₁) (hx₂ : IsCauchySolOn f D x₂₀ T p x₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (heq : x₁ t₀ = x₂ t₀) :
    ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, |t - t₀| < δ → x₁ t = x₂ t := by
  let z₀ := (t₀, x₁ t₀, p t₀)
  let Df : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ fderiv ℝ (fun w ↦ f (z.1, w)) z.2
  have hz₀ : z₀ ∈ D := hx₁.mem_domain t₀ ht₀
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hf.isOpen z₀ hz₀
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp
    (hf.continuousOn_fderiv_snd.continuousAt (hf.isOpen.mem_nhds hz₀)) 1 one_pos
  let r : ℝ := min r₀ r₁; have hr : 0 < r := lt_min hr₀ hr₁; let K : ℝ := ‖Df z₀‖ + 1
  have hDf_bound : ∀ z ∈ Metric.ball z₀ r, z ∈ D ∧ ‖Df z‖ ≤ K := fun z hz ↦ by
    refine ⟨hball₀ (Metric.ball_subset_ball (min_le_left _ _) hz), ?_⟩
    have hz₁ : ‖Df z - Df z₀‖ < 1 := by
      rw [← dist_eq_norm]; exact hball₁ (Metric.ball_subset_ball (min_le_right _ _) hz)
    have htri := norm_add_le (Df z - Df z₀) (Df z₀); simp only [sub_add_cancel] at htri; linarith
  have hmem₁ : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, (t, x₁ t, p t) ∈ Metric.ball z₀ r :=
    ((continuousOn_id.prodMk (hx₁.continuousOn.prodMk hp)) t₀ ht₀).eventually
      ((Metric.isOpen_ball (x := z₀) (ε := r)).mem_nhds (Metric.mem_ball_self (x := z₀) hr))
  have hmem₂ : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, (t, x₂ t, p t) ∈ Metric.ball z₀ r :=
    ((continuousOn_id.prodMk (hx₂.continuousOn.prodMk hp)) t₀ ht₀).eventually
      ((Metric.isOpen_ball (x := z₀) (ε := r)).mem_nhds
        (by simpa [z₀, heq] using Metric.mem_ball_self (x := z₀) hr))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hmem₁.and hmem₂)
  refine ⟨δ / 2, half_pos hδ, fun t ht hdist ↦ ?_⟩
  let a := max 0 (t₀ - δ / 2); let b := min T (t₀ + δ / 2)
  have hab_sub : Set.Icc a b ⊆ Set.Icc 0 T := fun s hs ↦
    ⟨(le_max_left 0 _).trans hs.1, hs.2.trans (min_le_left T _)⟩
  have hbound : ∀ s ∈ Set.Icc a b,
      ‖f (s, x₁ s, p s) - f (s, x₂ s, p s)‖ ≤ K * ‖x₁ s - x₂ s‖ + 0 := fun s hs ↦ by
    have hs_dist : dist s t₀ < δ := by
      have hs1 := (le_max_right 0 _).trans hs.1; have hs2 := hs.2.trans (min_le_right T _)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hs_balls := hδ_ball ⟨Metric.mem_ball.mpr hs_dist, hab_sub hs⟩
    have hm₁ := Metric.mem_ball.mp hs_balls.1; rw [Prod.dist_eq, max_lt_iff] at hm₁
    have hm₂ := Metric.mem_ball.mp hs_balls.2; rw [Prod.dist_eq, max_lt_iff] at hm₂
    have hzw : ∀ w ∈ Metric.ball z₀.2 r, (s, w) ∈ Metric.ball z₀ r := fun w hw ↦
      Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hm₁.1 (Metric.mem_ball.mp hw))
    have hmvt := (convex_ball z₀.2 r).norm_image_sub_le_of_norm_fderiv_le
      (f := fun w ↦ f (s, w)) (C := K)
      (fun w hw ↦ hf.differentiableAt_snd (hDf_bound (s, w) (hzw w hw)).1)
      (fun w hw ↦ (hDf_bound (s, w) (hzw w hw)).2)
      (Metric.mem_ball.mpr hm₂.2) (Metric.mem_ball.mpr hm₁.2)
    have hnorm_w : ‖(x₁ s, p s) - (x₂ s, p s)‖ = ‖x₁ s - x₂ s‖ := by simp [Prod.norm_def]
    rw [hnorm_w] at hmvt; linarith
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0)
    (⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩ : t₀ ∈ Set.Icc a b)
    (fun s hs ↦ ((hx₁.hasDerivWithinAt s (hab_sub hs)).sub
      (hx₂.hasDerivWithinAt s (hab_sub hs))).mono hab_sub)
    (by simp [heq]) hbound t ⟨max_le ht.1 (by linarith [(abs_lt.mp hdist).1]),
      le_min ht.2 (by linarith [(abs_lt.mp hdist).2])⟩
  rw [gronwallBound_ε0_δ0] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

private lemma eq_at_of_eqOn_nhds {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {J : Set ℝ} {t' : ℝ}
    (hc₁ : ContinuousWithinAt x₁ J t') (hc₂ : ContinuousWithinAt x₂ J t')
    (hmem : t' ∈ closure J) (hagree : Set.EqOn x₁ x₂ J) : x₁ t' = x₂ t' := by
  have : (𝓝[J] t').NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact tendsto_nhds_unique hc₁ (hc₂.congr' (eventuallyEq_nhdsWithin_of_eqOn hagree.symm))

/-- Two-sided uniqueness of Cauchy solutions on `[0, T]`: if two solutions of the same regular
parameter-dependent ODE with the same continuous parameter `p` agree at any point `τ ∈ [0, T]`,
then they agree everywhere on `[0, T]`. -/
theorem eqOn_Icc_of_isCauchySolOn_at
    {x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)} {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : IsRegularField f D) (hp : ContinuousOn p (Set.Icc 0 T))
    (hx₁ : IsCauchySolOn f D x₁₀ T p x₁) (hx₂ : IsCauchySolOn f D x₂₀ T p x₂)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (heq : x₁ τ = x₂ τ) : Set.EqOn x₁ x₂ (Set.Icc 0 T) := by
  intro t ht; by_contra hne
  rcases lt_trichotomy τ t with hlt | rfl | hgt
  · let S := {s ∈ Set.Icc τ t | x₁ s ≠ x₂ s}
    have hSne : S.Nonempty := ⟨t, ⟨hlt.le, le_rfl⟩, hne⟩
    have hSbdd : BddBelow S := ⟨τ, fun _ hs ↦ hs.1.1⟩
    let t' := sInf S
    have ht'_ge : τ ≤ t' := le_csInf hSne fun _ hs ↦ hs.1.1
    have ht'_le : t' ≤ t := csInf_le hSbdd ⟨⟨hlt.le, le_rfl⟩, hne⟩
    have ht'_Icc : t' ∈ Set.Icc 0 T := ⟨hτ.1.trans ht'_ge, ht'_le.trans ht.2⟩
    have heq_t' : x₁ t' = x₂ t' := by
      rcases ht'_ge.eq_or_lt with hτt' | hτt'
      · rwa [← hτt']
      · have hsub : Set.Ico τ t' ⊆ Set.Icc 0 T := fun s hs ↦
          ⟨hτ.1.trans hs.1, hs.2.le.trans (ht'_le.trans ht.2)⟩
        exact eq_at_of_eqOn_nhds ((hx₁.continuousOn t' ht'_Icc).mono hsub)
          ((hx₂.continuousOn t' ht'_Icc).mono hsub)
          (by rw [closure_Ico hτt'.ne]; exact ⟨ht'_ge, le_rfl⟩) fun s hs ↦ by
            by_contra h
            exact hs.2.not_ge (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans ht'_le⟩, h⟩)
    obtain ⟨δ, hδ, hlocal⟩ := local_eq_near_of_eq_at hf hp hx₁ hx₂ ht'_Icc heq_t'
    obtain ⟨u, huS, hu_lt⟩ := (csInf_lt_iff hSbdd hSne).mp (lt_add_of_pos_right t' hδ)
    exact huS.2 (hlocal u ⟨hτ.1.trans huS.1.1, huS.1.2.trans ht.2⟩ (by
      rw [abs_of_nonneg (sub_nonneg.mpr (csInf_le hSbdd huS))]; linarith))
  · exact hne heq
  · let S := {s ∈ Set.Icc t τ | x₁ s ≠ x₂ s}
    have hSne : S.Nonempty := ⟨t, ⟨le_rfl, hgt.le⟩, hne⟩
    have hSbdd : BddAbove S := ⟨τ, fun _ hs ↦ hs.1.2⟩
    let t' := sSup S
    have ht'_ge : t ≤ t' := le_csSup hSbdd ⟨⟨le_rfl, hgt.le⟩, hne⟩
    have ht'_le : t' ≤ τ := csSup_le hSne fun _ hs ↦ hs.1.2
    have ht'_Icc : t' ∈ Set.Icc 0 T := ⟨ht.1.trans ht'_ge, ht'_le.trans hτ.2⟩
    have heq_t' : x₁ t' = x₂ t' := by
      rcases ht'_le.eq_or_lt with ht'τ | ht'τ
      · rwa [ht'τ]
      · have hsub : Set.Ioc t' τ ⊆ Set.Icc 0 T := fun s hs ↦
          ⟨(ht.1.trans ht'_ge).trans hs.1.le, hs.2.trans hτ.2⟩
        exact eq_at_of_eqOn_nhds ((hx₁.continuousOn t' ht'_Icc).mono hsub)
          ((hx₂.continuousOn t' ht'_Icc).mono hsub)
          (by rw [closure_Ioc ht'τ.ne]; exact ⟨le_rfl, ht'_le⟩) fun s hs ↦ by
            by_contra h
            exact hs.1.not_ge (le_csSup hSbdd ⟨⟨ht'_ge.trans hs.1.le, hs.2⟩, h⟩)
    obtain ⟨δ, hδ, hlocal⟩ := local_eq_near_of_eq_at hf hp hx₁ hx₂ ht'_Icc heq_t'
    obtain ⟨u, huS, hu_gt⟩ := (lt_csSup_iff hSbdd hSne).mp (sub_lt_self t' hδ)
    exact huS.2 (hlocal u ⟨ht.1.trans huS.1.1, huS.1.2.trans hτ.2⟩ (by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_csSup hSbdd huS))]; linarith))

/-- Uniqueness of Cauchy solutions on `[0, T]` with the same initial datum `x₀` at `0`. -/
theorem eqOn_Icc_of_isCauchySolOn {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 < T) (hf : IsRegularField f D) (hp : ContinuousOn p (Set.Icc 0 T))
    (hx₁ : IsCauchySolOn f D x₀ T p x₁) (hx₂ : IsCauchySolOn f D x₀ T p x₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 T) :=
  eqOn_Icc_of_isCauchySolOn_at hf hp hx₁ hx₂ (Set.left_mem_Icc.mpr hT.le)
    (hx₁.zero_eq.trans hx₂.zero_eq.symm)

/-- Whenever a solution exists, `cauchySol` satisfies `IsCauchySolOn`. -/
theorem isCauchySolOn_cauchySol (hx : ∃ x, IsCauchySolOn f D x₀ T p x) :
    IsCauchySolOn f D x₀ T p (cauchySol f D x₀ T p) := by
  rw [cauchySol_def, dite_eq_left hx]; exact Classical.choose_spec hx

/-- Whenever a Cauchy solution exists, `cauchySol` satisfies the initial condition at `0`. -/
@[simp] theorem cauchySol_zero (hx : ∃ x, IsCauchySolOn f D x₀ T p x) :
    cauchySol f D x₀ T p 0 = x₀ :=
  (isCauchySolOn_cauchySol hx).zero_eq

/-- Whenever a Cauchy solution exists, `(t, cauchySol ... t, p t) ∈ D` on `[0, T]`. -/
theorem cauchySol_mem_domain (hx : ∃ x, IsCauchySolOn f D x₀ T p x)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) : (t, cauchySol f D x₀ T p t, p t) ∈ D :=
  (isCauchySolOn_cauchySol hx).mem_domain t ht

/-- Whenever a Cauchy solution exists, `cauchySol` has derivative `f(t, cauchySol t, p t)`
within `[0, T]`. -/
theorem hasDerivWithinAt_cauchySol (hx : ∃ x, IsCauchySolOn f D x₀ T p x)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (cauchySol f D x₀ T p) (f (t, cauchySol f D x₀ T p t, p t))
      (Set.Icc 0 T) t :=
  (isCauchySolOn_cauchySol hx).hasDerivWithinAt t ht

/-- Any Cauchy solution agrees on `[0, T]` with the canonical `cauchySol`. -/
theorem cauchySol_eqOn_of_isCauchySolOn {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 < T) (hf : IsRegularField f D) (hp : ContinuousOn p (Set.Icc 0 T))
    (hx : IsCauchySolOn f D x₀ T p x) : Set.EqOn (cauchySol f D x₀ T p) x (Set.Icc 0 T) :=
  eqOn_Icc_of_isCauchySolOn hT hf hp (isCauchySolOn_cauchySol ⟨x, hx⟩) hx

/-- Continuity of `cauchySol` on `[0, T]` whenever a Cauchy solution exists. -/
theorem continuousOn_cauchySol (hx : ∃ x, IsCauchySolOn f D x₀ T p x) :
    ContinuousOn (cauchySol f D x₀ T p) (Set.Icc 0 T) :=
  (isCauchySolOn_cauchySol hx).continuousOn

/-- Every Cauchy solution on `[0, T]` (`0 < T`) is `C¹` on `[0, T]`. -/
theorem contDiffOn_cauchySol (hT : 0 < T) (hf : IsRegularField f D)
    (hp : ContinuousOn p (Set.Icc 0 T)) (hx : ∃ x, IsCauchySolOn f D x₀ T p x) :
    ContDiffOn ℝ 1 (cauchySol f D x₀ T p) (Set.Icc 0 T) := by
  have hsol := isCauchySolOn_cauchySol hx
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  rw [contDiffOn_one_iff_derivWithin huniq]
  refine ⟨fun t ht ↦ (hsol.hasDerivWithinAt t ht).differentiableWithinAt, ?_⟩
  exact (hf.continuousOn_of_sol hp hsol).congr fun t ht ↦
    (hsol.hasDerivWithinAt t ht).derivWithin (huniq t ht)

end CauchySolAPI

end Papers.arxiv_2512_22053
