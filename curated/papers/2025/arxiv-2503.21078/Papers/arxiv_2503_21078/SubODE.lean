module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.TaylorRecurrence

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Sub-ODE Operators, Differential Convolution Recurrences, and Basepoint Invariance

Formalization of the abstract sub-ODE operator theory in Section 2 of Nedialkov and Pryce,
*Sub-ODEs Simplify Taylor Series Algorithms for
Ordinary Differential Equations* (`arXiv:2503.21078v1`). Replaces nonlinear elementary compositions
`v = g ∘ u` by auxiliary differential equations `v' = u' • h(u, v)` with built-in initial values
`v(t₀) = γ(u(t₀))`, yielding quadratic-cost Taylor recurrences via `taylorDdot`.

## Main declarations

* Sub-ODE generators & operators: `Papers.arxiv_2503_21078.IsSubODEGenerator`,
  `Papers.arxiv_2503_21078.IsIndefiniteSubODE`, `Papers.arxiv_2503_21078.IsDefiniteSubODE`,
  `Papers.arxiv_2503_21078.isIndefiniteSubODE_iff_deriv_eventuallyEq`,
  `Papers.arxiv_2503_21078.isIndefiniteSubODE_of_eventuallyEq_comp`,
  `Papers.arxiv_2503_21078.isDefiniteSubODE_of_eventuallyEq_comp`,
  `Papers.arxiv_2503_21078.subODEScenario_of_split`.
* Uniqueness, basepoint invariance & counterexample:
  `Papers.arxiv_2503_21078.IsDefiniteSubODE.eventuallyEq_comp`,
  `Papers.arxiv_2503_21078.IsDefiniteSubODE.eventuallyEq_comp_of_lipschitzWith`,
  `Papers.arxiv_2503_21078.subODE_unique_comp_on_Ioo`,
  `Papers.arxiv_2503_21078.subODE_basepoint_invariance_Ioo`,
  `Papers.arxiv_2503_21078.exists_basepoint_dependent_isDefiniteSubODE`.
* Taylor recurrence & strict lower-order non-self-referentiality:
  `Papers.arxiv_2503_21078.taylorDdot_congr_lt`,
  `Papers.arxiv_2503_21078.taylorDdotStep_congr_le`,
  `Papers.arxiv_2503_21078.taylorDdot_update_of_le`,
  `Papers.arxiv_2503_21078.IsDefiniteSubODE.taylorCoeff_zero_eq`,
  `Papers.arxiv_2503_21078.IsIndefiniteSubODE.taylorCoeff_succ`,
  `Papers.arxiv_2503_21078.IsIndefiniteSubODE.taylorCoeff_eq_taylorDdot`,
  `Papers.arxiv_2503_21078.IsIndefiniteSubODE.taylorCoeff_eq_sum_Icc`,
  `Papers.arxiv_2503_21078.IsDefiniteSubODE.taylorCoeff_zero_and_eq_taylorDdot`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* `\label{eq:huv}`,
  `\label{eq:huvscenario}`: `IsSubODEGenerator`, `IsIndefiniteSubODE`, `IsDefiniteSubODE`,
  `isIndefiniteSubODE_of_eventuallyEq_comp`, `isDefiniteSubODE_of_eventuallyEq_comp`,
  `subODEScenario_of_split`, `IsDefiniteSubODE.eventuallyEq_comp`,
  `subODE_basepoint_invariance_Ioo`, `exists_basepoint_dependent_isDefiniteSubODE`.
* `\label{ss:subode_ok}`, `\label{eq:ddot1}` (lines 716–723, 784–796): `taylorDdot_congr_lt`,
  `taylorDdot_update_of_le`, `IsDefiniteSubODE.taylorCoeff_zero_eq`,
  `IsIndefiniteSubODE.taylorCoeff_eq_taylorDdot`, `IsIndefiniteSubODE.taylorCoeff_eq_sum_Icc`.

## Formalization Notes

None (in `\label{eq:hode1}` at line 761, `\mathrm{d}u / \mathrm{d}v = h(u, v)` is a typographical
inversion of `\mathrm{d}v / \mathrm{d}u = h(u, v)` from `\label{eq:huv}` at line 590).
-/

@[expose] public section

open scoped Topology NNReal ContDiff

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Sub-ODE generators, indefinite/definite operators, and chain-rule lifting -/

section SubODEOperator

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A base function `g : 𝕜 → E` is a sub-ODE generator for `h : 𝕜 → E → E` on `D : Set 𝕜` if `g`
solves the differential equation `g'(u) = h(u, g(u))` at every `u ∈ D`. -/
def IsSubODEGenerator (g : 𝕜 → E) (h : 𝕜 → E → E) (D : Set 𝕜) : Prop :=
  ∀ u ∈ D, HasDerivAt g (h u (g u)) u
theorem isSubODEGenerator_def (g : 𝕜 → E) (h : 𝕜 → E → E) (D : Set 𝕜) :
    IsSubODEGenerator g h D = ∀ u ∈ D, HasDerivAt g (h u (g u)) u := rfl
@[simp, grind =] theorem isSubODEGenerator_iff {g : 𝕜 → E} {h : 𝕜 → E → E} {D : Set 𝕜} :
    IsSubODEGenerator g h D ↔ ∀ u ∈ D, HasDerivAt g (h u (g u)) u := Iff.rfl

/-- Restricting the domain `D` preserves `IsSubODEGenerator`. -/
theorem IsSubODEGenerator.mono {g : 𝕜 → E} {h : 𝕜 → E → E} {D₁ D₂ : Set 𝕜}
    (hg : IsSubODEGenerator g h D₂) (hsub : D₁ ⊆ D₂) : IsSubODEGenerator g h D₁ :=
  fun u hu ↦ hg u (hsub hu)

/-- Pointwise `deriv` identity for a sub-ODE generator `g` on `D`. -/
theorem IsSubODEGenerator.deriv_eq {g : 𝕜 → E} {h : 𝕜 → E → E} {D : Set 𝕜}
    (hg : IsSubODEGenerator g h D) {u : 𝕜} (hu : u ∈ D) : deriv g u = h u (g u) :=
  (hg u hu).deriv

/-- Indefinite sub-ODE relation `v = h ⊙ u` near a basepoint `t₀ : 𝕜`: `v` satisfies
`HasDerivAt v (deriv u t • h (u t) (v t)) t` eventually in `𝓝 t₀`. -/
def IsIndefiniteSubODE (h : 𝕜 → E → E) (u : 𝕜 → 𝕜) (v : 𝕜 → E) (t₀ : 𝕜) : Prop :=
  ∀ᶠ t in 𝓝 t₀, HasDerivAt v (deriv u t • h (u t) (v t)) t
theorem isIndefiniteSubODE_def (h : 𝕜 → E → E) (u : 𝕜 → 𝕜) (v : 𝕜 → E) (t₀ : 𝕜) :
    IsIndefiniteSubODE h u v t₀ =
      ∀ᶠ t in 𝓝 t₀, HasDerivAt v (deriv u t • h (u t) (v t)) t := rfl
@[simp, grind =] theorem isIndefiniteSubODE_iff {h : 𝕜 → E → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜} :
    IsIndefiniteSubODE h u v t₀ ↔
      ∀ᶠ t in 𝓝 t₀, HasDerivAt v (deriv u t • h (u t) (v t)) t := Iff.rfl

/-- Every solution of `IsIndefiniteSubODE h u v t₀` satisfies
`deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h (u t) (v t)`. -/
theorem IsIndefiniteSubODE.deriv_eventuallyEq {h : 𝕜 → E → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hv : IsIndefiniteSubODE h u v t₀) :
    deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h (u t) (v t) :=
  hv.mono fun _ ht ↦ ht.deriv

/-- Unconditional decomposition of `IsIndefiniteSubODE` into local differentiability of `v` and
eventual equality of `deriv v`. -/
theorem isIndefiniteSubODE_iff_differentiableAt_and_deriv
    {h : 𝕜 → E → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜} :
    IsIndefiniteSubODE h u v t₀ ↔
      (∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 v t) ∧
        (deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h (u t) (v t)) :=
  ⟨fun hv ↦ ⟨hv.mono fun _ ht ↦ ht.differentiableAt, hv.deriv_eventuallyEq⟩,
    fun ⟨hd, heq⟩ ↦ (hd.and heq).mono fun _ ⟨htd, hte⟩ ↦ htd.hasDerivAt.congr_deriv hte⟩

/-- When `v` is differentiable near `t₀`, `IsIndefiniteSubODE h u v t₀` is equivalent to
`deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h (u t) (v t)`. -/
theorem isIndefiniteSubODE_iff_deriv_eventuallyEq {h : 𝕜 → E → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 v t) :
    IsIndefiniteSubODE h u v t₀ ↔ (deriv v =ᶠ[𝓝 t₀] fun t ↦ deriv u t • h (u t) (v t)) := by
  rw [isIndefiniteSubODE_iff_differentiableAt_and_deriv, and_iff_right hdiff]

/-- Germ invariance of `IsIndefiniteSubODE` under eventual equality of `u` and `v` in `𝓝 t₀`. -/
theorem isIndefiniteSubODE_congr_nhds {h : 𝕜 → E → E} {u₁ u₂ : 𝕜 → 𝕜} {v₁ v₂ : 𝕜 → E} {t₀ : 𝕜}
    (hu : u₁ =ᶠ[𝓝 t₀] u₂) (hv : v₁ =ᶠ[𝓝 t₀] v₂) :
    IsIndefiniteSubODE h u₁ v₁ t₀ ↔ IsIndefiniteSubODE h u₂ v₂ t₀ := by
  have transfer : ∀ {ua ub : 𝕜 → 𝕜} {va vb : 𝕜 → E},
      ua =ᶠ[𝓝 t₀] ub → va =ᶠ[𝓝 t₀] vb → IsIndefiniteSubODE h ua va t₀ →
        IsIndefiniteSubODE h ub vb t₀ := by
    intro ua ub va vb hua hva hsub
    filter_upwards [hsub, hua, hua.deriv, hva, hva.symm.eventually_nhds] with t ht hut hdu hvt hvnh
    rw [← hdu, ← hut, ← hvt]; exact ht.congr_of_eventuallyEq hvnh
  exact ⟨transfer hu hv, transfer hu.symm hv.symm⟩

/-- Definite sub-ODE relation `v = h ⊙_γ u` at `t₀ : 𝕜`, combining `IsIndefiniteSubODE h u v t₀`
with the built-in initial value `v t₀ = γ (u t₀)` for an arbitrary map `γ : 𝕜 → E`. -/
def IsDefiniteSubODE (h : 𝕜 → E → E) (γ : 𝕜 → E) (u : 𝕜 → 𝕜) (v : 𝕜 → E) (t₀ : 𝕜) : Prop :=
  IsIndefiniteSubODE h u v t₀ ∧ v t₀ = γ (u t₀)
theorem isDefiniteSubODE_def (h : 𝕜 → E → E) (γ : 𝕜 → E) (u : 𝕜 → 𝕜) (v : 𝕜 → E) (t₀ : 𝕜) :
    IsDefiniteSubODE h γ u v t₀ = (IsIndefiniteSubODE h u v t₀ ∧ v t₀ = γ (u t₀)) := rfl
@[simp, grind =]
theorem isDefiniteSubODE_iff {h : 𝕜 → E → E} {γ : 𝕜 → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜} :
    IsDefiniteSubODE h γ u v t₀ ↔ IsIndefiniteSubODE h u v t₀ ∧ v t₀ = γ (u t₀) := Iff.rfl
theorem IsDefiniteSubODE.isIndefiniteSubODE
    {h : 𝕜 → E → E} {γ : 𝕜 → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hv : IsDefiniteSubODE h γ u v t₀) : IsIndefiniteSubODE h u v t₀ := hv.1
theorem IsDefiniteSubODE.initial_eq {h : 𝕜 → E → E} {γ : 𝕜 → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hv : IsDefiniteSubODE h γ u v t₀) : v t₀ = γ (u t₀) := hv.2

/-- Germ invariance of `IsDefiniteSubODE` under eventual equality of `u` and `v` in `𝓝 t₀`. -/
theorem isDefiniteSubODE_congr_nhds {h : 𝕜 → E → E} {γ : 𝕜 → E} {u₁ u₂ : 𝕜 → 𝕜} {v₁ v₂ : 𝕜 → E}
    {t₀ : 𝕜} (hu : u₁ =ᶠ[𝓝 t₀] u₂) (hv : v₁ =ᶠ[𝓝 t₀] v₂) :
    IsDefiniteSubODE h γ u₁ v₁ t₀ ↔ IsDefiniteSubODE h γ u₂ v₂ t₀ := by
  rw [isDefiniteSubODE_iff, isDefiniteSubODE_iff, isIndefiniteSubODE_congr_nhds hu hv,
    hu.eq_of_nhds, hv.eq_of_nhds]

/-- **Chain-rule lifting for indefinite sub-ODEs.** If `γ` satisfies `γ'(u(t)) = h(u(t), γ(u(t)))`
and `u` is differentiable near `t₀`, then any `v =ᶠ[𝓝 t₀] γ ∘ u` satisfies
`IsIndefiniteSubODE h u v t₀`. -/
theorem isIndefiniteSubODE_of_eventuallyEq_comp
    {h : 𝕜 → E → E} {γ : 𝕜 → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (h (u t) (γ (u t))) (u t))
    (hu : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 u t) (hv : v =ᶠ[𝓝 t₀] fun t ↦ γ (u t)) :
    IsIndefiniteSubODE h u v t₀ := by
  rw [isIndefiniteSubODE_congr_nhds Filter.EventuallyEq.rfl hv]
  filter_upwards [hγ, hu] with t htγ htu using htγ.scomp t htu.hasDerivAt

/-- **Chain-rule lifting for definite sub-ODEs.** If `γ` satisfies `γ'(u(t)) = h(u(t), γ(u(t)))`
and `u` is differentiable near `t₀`, then any `v =ᶠ[𝓝 t₀] γ ∘ u` satisfies
`IsDefiniteSubODE h γ u v t₀`. -/
theorem isDefiniteSubODE_of_eventuallyEq_comp
    {h : 𝕜 → E → E} {γ : 𝕜 → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (h (u t) (γ (u t))) (u t))
    (hu : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 u t) (hv : v =ᶠ[𝓝 t₀] fun t ↦ γ (u t)) :
    IsDefiniteSubODE h γ u v t₀ :=
  ⟨isIndefiniteSubODE_of_eventuallyEq_comp hγ hu hv, hv.eq_of_nhds⟩

/-- Composing a sub-ODE generator `γ` on `D` with a locally differentiable scalar map `u` landing in
`D` near `t₀` solves `IsIndefiniteSubODE h u (γ ∘ u) t₀`. -/
theorem IsSubODEGenerator.isIndefiniteSubODE_comp
    {γ : 𝕜 → E} {h : 𝕜 → E → E} {D : Set 𝕜} (hγ : IsSubODEGenerator γ h D)
    {u : 𝕜 → 𝕜} {t₀ : 𝕜} (huD : ∀ᶠ t in 𝓝 t₀, u t ∈ D)
    (hu : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 u t) :
    IsIndefiniteSubODE h u (fun t ↦ γ (u t)) t₀ :=
  isIndefiniteSubODE_of_eventuallyEq_comp (huD.mono fun t ht ↦ hγ (u t) ht) hu
    Filter.EventuallyEq.rfl

/-- Composing a sub-ODE generator `γ` on `D` with a locally differentiable scalar map `u` landing in
`D` near `t₀` solves `IsDefiniteSubODE h γ u (γ ∘ u) t₀`. -/
theorem IsSubODEGenerator.isDefiniteSubODE_comp
    {γ : 𝕜 → E} {h : 𝕜 → E → E} {D : Set 𝕜} (hγ : IsSubODEGenerator γ h D)
    {u : 𝕜 → 𝕜} {t₀ : 𝕜} (huD : ∀ᶠ t in 𝓝 t₀, u t ∈ D)
    (hu : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 u t) :
    IsDefiniteSubODE h γ u (fun t ↦ γ (u t)) t₀ :=
  ⟨hγ.isIndefiniteSubODE_comp huD hu, rfl⟩

/-- **Sub-ODE decomposition scenario.** If `x : 𝕜 → F` satisfies `x'(t) = f₂(t, g(f₁(t, x(t))))`
near `t₀` where `g` generates `h` on `D` and `u(t) = f₁(t, x(t))` is differentiable and valued in
`D` near `t₀`, then `v = g ∘ u` and `xHat(t) = f₂(t, v(t))` satisfy `IsDefiniteSubODE h g u v t₀`
and `x'(t) = xHat(t)` near `t₀`. -/
theorem subODEScenario_of_split {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f₁ : 𝕜 → F → 𝕜} {g : 𝕜 → E} {h : 𝕜 → E → E} {D : Set 𝕜} {f₂ : 𝕜 → E → F}
    {x : 𝕜 → F} {t₀ : 𝕜} (hg : IsSubODEGenerator g h D)
    (hx : ∀ᶠ t in 𝓝 t₀, HasDerivAt x (f₂ t (g (f₁ t (x t)))) t)
    (huD : ∀ᶠ t in 𝓝 t₀, f₁ t (x t) ∈ D)
    (hu : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 (fun s ↦ f₁ s (x s)) t) :
    IsDefiniteSubODE h g (fun t ↦ f₁ t (x t)) (fun t ↦ g (f₁ t (x t))) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, HasDerivAt x (f₂ t (g (f₁ t (x t)))) t :=
  ⟨hg.isDefiniteSubODE_comp huD hu, hx⟩

end SubODEOperator

/-! ### Uniqueness, basepoint invariance, and basepoint-dependence counterexample over `ℝ` -/

section RealUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local germ uniqueness for `IsDefiniteSubODE`.** Over `ℝ`, if `v` solves
`IsDefiniteSubODE h γ u v t₀` where `γ` satisfies `γ'(u(t)) = h(u(t), γ(u(t)))` near `t₀`, `u` is
differentiable near `t₀`, and `y ↦ deriv u t • h (u t) y` is eventually `LipschitzOnWith K` on
`s t` containing `v t` and `γ (u t)`, then `v =ᶠ[𝓝 t₀] γ ∘ u`. -/
theorem IsDefiniteSubODE.eventuallyEq_comp
    {h : ℝ → E → E} {γ : ℝ → E} {u : ℝ → ℝ} {v : ℝ → E} {s : ℝ → Set E} {K : ℝ≥0} {t₀ : ℝ}
    (hv : IsDefiniteSubODE h γ u v t₀)
    (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (h (u t) (γ (u t))) (u t))
    (hu : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ u t)
    (hlip : ∀ᶠ t in 𝓝 t₀, LipschitzOnWith K (fun y ↦ deriv u t • h (u t) y) (s t))
    (hvs : ∀ᶠ t in 𝓝 t₀, v t ∈ s t) (hγs : ∀ᶠ t in 𝓝 t₀, γ (u t) ∈ s t) :
    v =ᶠ[𝓝 t₀] fun t ↦ γ (u t) :=
  ODE_solution_unique_of_eventually hlip (hv.1.and hvs)
    ((isIndefiniteSubODE_of_eventuallyEq_comp hγ hu Filter.EventuallyEq.rfl).and hγs) hv.2

/-- Convenience local germ uniqueness for `IsDefiniteSubODE` when `h (u t)` is eventually globally
Lipschitz with constant `K` near `t₀` and `u` is `C^1` at `t₀`. -/
theorem IsDefiniteSubODE.eventuallyEq_comp_of_lipschitzWith
    {h : ℝ → E → E} {γ : ℝ → E} {u : ℝ → ℝ} {v : ℝ → E} {K : ℝ≥0} {t₀ : ℝ}
    (hv : IsDefiniteSubODE h γ u v t₀)
    (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (h (u t) (γ (u t))) (u t))
    (hu : ContDiffAt ℝ 1 u t₀) (hlip : ∀ᶠ t in 𝓝 t₀, LipschitzWith K (h (u t))) :
    v =ᶠ[𝓝 t₀] fun t ↦ γ (u t) := by
  have hu_diff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ u t :=
    (hu.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero
  have hdu_cont : ContinuousAt (deriv u) t₀ :=
    (hu.derivWithin (m := 0) (by norm_num)).continuousAt
  have hdu_bdd : ∀ᶠ t in 𝓝 t₀, ‖deriv u t‖ ≤ (‖deriv u t₀‖₊ + 1 : ℝ≥0) := by
    have hlt : ‖deriv u t₀‖ < (‖deriv u t₀‖₊ + 1 : ℝ≥0) := by push_cast; linarith
    exact (hdu_cont.norm.eventually (gt_mem_nhds hlt)).mono fun _ ht ↦ ht.le
  refine hv.eventuallyEq_comp (s := fun _ ↦ Set.univ) (K := (‖deriv u t₀‖₊ + 1) * K) hγ hu_diff ?_
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
  filter_upwards [hlip, hdu_bdd] with t hlt hbt
  refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
  rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
  calc ‖deriv u t‖ * dist (h (u t) x) (h (u t) y)
      ≤ (‖deriv u t₀‖₊ + 1 : ℝ≥0) * (K * dist x y) :=
        mul_le_mul hbt (hlt.dist_le_mul x y) dist_nonneg (by positivity)
    _ = ↑((‖deriv u t₀‖₊ + 1) * K) * dist x y := by push_cast; ring

/-- **Interval uniqueness for sub-ODE trajectories on `Set.Ioo a b`.** If `γ` generates `h` on `U`,
`u` maps `Set.Ioo a b` differentiably into `U`, `v` solves `v' = u' • h(u, v)` on `Set.Ioo a b`
with `v t₀ = γ (u t₀)` at `t₀ ∈ Set.Ioo a b`, and `y ↦ deriv u t • h (u t) y` is `LipschitzOnWith K`
on `s t` for `t ∈ Set.Ioo a b`, then `Set.EqOn v (γ ∘ u) (Set.Ioo a b)`. -/
theorem subODE_unique_comp_on_Ioo
    {h : ℝ → E → E} {γ : ℝ → E} {U : Set ℝ} {u : ℝ → ℝ} {v : ℝ → E}
    {s : ℝ → Set E} {K : ℝ≥0} {a b t₀ : ℝ}
    (hγ : IsSubODEGenerator γ h U) (hu_mem : Set.MapsTo u (Set.Ioo a b) U)
    (hu_diff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ u t)
    (hlip : ∀ t ∈ Set.Ioo a b, LipschitzOnWith K (fun y ↦ deriv u t • h (u t) y) (s t))
    (hγs : ∀ t ∈ Set.Ioo a b, γ (u t) ∈ s t)
    (hv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (deriv u t • h (u t) (v t)) t ∧ v t ∈ s t)
    (ht₀ : t₀ ∈ Set.Ioo a b) (hinit : v t₀ = γ (u t₀)) :
    Set.EqOn v (fun t ↦ γ (u t)) (Set.Ioo a b) :=
  ODE_solution_unique_of_mem_Ioo hlip ht₀ hv
    (fun t ht ↦ ⟨(hγ (u t) (hu_mem ht)).scomp t (hu_diff t ht).hasDerivAt, hγs t ht⟩) hinit

/-- **Basepoint invariance of definite sub-ODEs on an interval.** When `γ` generates `h` on `U`,
any two sub-ODE trajectories `v₁, v₂` on `Set.Ioo a b` initialized via `v₁ t₁ = γ (u t₁)` and
`v₂ t₂ = γ (u t₂)` at possibly distinct basepoints `t₁, t₂ ∈ Set.Ioo a b` both equal `γ ∘ u` on
`Set.Ioo a b`, and hence coincide with each other across the entire interval. -/
theorem subODE_basepoint_invariance_Ioo
    {h : ℝ → E → E} {γ : ℝ → E} {U : Set ℝ} {u : ℝ → ℝ} {v₁ v₂ : ℝ → E}
    {s : ℝ → Set E} {K : ℝ≥0} {a b t₁ t₂ : ℝ}
    (hγ : IsSubODEGenerator γ h U) (hu_mem : Set.MapsTo u (Set.Ioo a b) U)
    (hu_diff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ u t)
    (hlip : ∀ t ∈ Set.Ioo a b, LipschitzOnWith K (fun y ↦ deriv u t • h (u t) y) (s t))
    (hγs : ∀ t ∈ Set.Ioo a b, γ (u t) ∈ s t)
    (hv₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt v₁ (deriv u t • h (u t) (v₁ t)) t ∧ v₁ t ∈ s t)
    (hv₂ : ∀ t ∈ Set.Ioo a b, HasDerivAt v₂ (deriv u t • h (u t) (v₂ t)) t ∧ v₂ t ∈ s t)
    (ht₁ : t₁ ∈ Set.Ioo a b) (ht₂ : t₂ ∈ Set.Ioo a b)
    (hinit₁ : v₁ t₁ = γ (u t₁)) (hinit₂ : v₂ t₂ = γ (u t₂)) :
    Set.EqOn v₁ (fun t ↦ γ (u t)) (Set.Ioo a b) ∧
      Set.EqOn v₂ (fun t ↦ γ (u t)) (Set.Ioo a b) ∧ Set.EqOn v₁ v₂ (Set.Ioo a b) := by
  have heq₁ := subODE_unique_comp_on_Ioo hγ hu_mem hu_diff hlip hγs hv₁ ht₁ hinit₁
  have heq₂ := subODE_unique_comp_on_Ioo hγ hu_mem hu_diff hlip hγs hv₂ ht₂ hinit₂
  exact ⟨heq₁, heq₂, heq₁.trans heq₂.symm⟩

/-- **Basepoint-dependence counterexample for non-generator `γ`.** For `h(u, v) = v`, `u = id`, and
the constant non-generator `γ(u) = 1`, the global trajectories `v₀(t) = exp t` (at `t₀ = 0`) and
`v₁(t) = exp(t - 1)` (at `t₀ = 1`) satisfy `IsDefiniteSubODE` at `0` and `1` yet `v₀ 0 ≠ v₁ 0`. -/
theorem exists_basepoint_dependent_isDefiniteSubODE :
    ¬ IsSubODEGenerator (fun _ : ℝ ↦ (1 : ℝ)) (fun _ v ↦ v) Set.univ ∧
      IsDefiniteSubODE (fun _ v : ℝ ↦ v) (fun _ ↦ 1) id Real.exp 0 ∧
      IsDefiniteSubODE (fun _ v : ℝ ↦ v) (fun _ ↦ 1) id (fun t ↦ Real.exp (t - 1)) 1 ∧
      Real.exp 0 ≠ Real.exp ((0 : ℝ) - 1) := by
  refine ⟨fun hgen ↦ ?_,
    ⟨Filter.Eventually.of_forall fun t ↦ by simpa [deriv_id''] using Real.hasDerivAt_exp t,
      by simp⟩,
    ⟨Filter.Eventually.of_forall fun t ↦ by
      simpa [deriv_id''] using ((hasDerivAt_id' t).sub_const (1 : ℝ)).exp, by simp⟩, ?_⟩
  · have h0 := (hgen 0 (Set.mem_univ 0)).deriv; rw [deriv_const] at h0; exact zero_ne_one h0
  · rw [Real.exp_zero, zero_sub]; exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne'

end RealUniqueness

/-! ### Taylor recurrences and strict lower-order non-self-referentiality -/

section TaylorDdotCongr

variable {𝕜 E : Type*} [DivisionSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- **Strict lower-order dependency of `taylorDdot` (non-self-referentiality).** For any `k : ℕ`,
`taylorDdot U H k` depends on `U` only at indices `1 ≤ i ≤ k` and on `H` strictly below `k`
(`0 ≤ j < k`), so `v_k` never references the `k`-th coefficient `H k`. -/
theorem taylorDdot_congr_lt {U₁ U₂ : ℕ → 𝕜} {H₁ H₂ : ℕ → E} {k : ℕ}
    (hU : ∀ i, 1 ≤ i → i ≤ k → U₁ i = U₂ i) (hH : ∀ j < k, H₁ j = H₂ j) :
    taylorDdot U₁ H₁ k = taylorDdot U₂ H₂ k := by
  rw [taylorDdot_def, taylorDdot_def]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [hU i hi.1 hi.2, hH (k - i) (by omega)]

/-- Step-form congruence for `taylorDdotStep`: `taylorDdotStep U H k` depends on `U` only on
`1 ≤ i ≤ k + 1` and on `H` only on `0 ≤ j ≤ k`. -/
theorem taylorDdotStep_congr_le {U₁ U₂ : ℕ → 𝕜} {H₁ H₂ : ℕ → E} {k : ℕ}
    (hU : ∀ i, 1 ≤ i → i ≤ k + 1 → U₁ i = U₂ i) (hH : ∀ j ≤ k, H₁ j = H₂ j) :
    taylorDdotStep U₁ H₁ k = taylorDdotStep U₂ H₂ k := by
  rw [taylorDdotStep_def, taylorDdotStep_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hU (j + 1) (by omega) (by omega), hH (k - j) (Nat.sub_le k j)]

/-- Modifying `H` at any index `m ≥ k` leaves `taylorDdot U H k` unchanged. -/
@[simp] theorem taylorDdot_update_of_le (U : ℕ → 𝕜) (H : ℕ → E) {k m : ℕ} (hkm : k ≤ m) (y : E) :
    taylorDdot U (Function.update H m y) k = taylorDdot U H k :=
  taylorDdot_congr_lt (fun _ _ _ ↦ rfl) fun _ hj ↦ Function.update_of_ne (by omega) y H

end TaylorDdotCongr

section SubODETaylor

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Zeroth-order Taylor identity for a definite sub-ODE: `(v)_0 = γ((u)_0)`. -/
theorem IsDefiniteSubODE.taylorCoeff_zero_eq
    {h : 𝕜 → E → E} {γ : 𝕜 → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hv : IsDefiniteSubODE h γ u v t₀) :
    taylorCoeff 0 v t₀ = γ (taylorCoeff 0 u t₀) := by simpa using hv.2

variable [CharZero 𝕜]

/-- Step-form Taylor coefficient recurrence for an indefinite sub-ODE at order `k + 1`. -/
theorem IsIndefiniteSubODE.taylorCoeff_succ {k : ℕ}
    {h : 𝕜 → E → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hv : IsIndefiniteSubODE h u v t₀) (hu : ContDiffAt 𝕜 (k + 1 : ℕ) u t₀)
    (hh : ContDiffAt 𝕜 k (fun s ↦ h (u s) (v s)) t₀) :
    taylorCoeff (k + 1) v t₀ =
      taylorDdotStep (fun j ↦ taylorCoeff j u t₀)
        (fun j ↦ taylorCoeff j (fun s ↦ h (u s) (v s)) t₀) k :=
  taylorCoeff_succ_of_deriv_eq_smul' (by simpa only [Nat.cast_add, Nat.cast_one] using hu)
    hh hv.deriv_eventuallyEq

/-- Positive-order `taylorDdot` recurrence for an indefinite sub-ODE: for `1 ≤ k`,
`taylorCoeff k v t₀ = taylorDdot ((u)_•) ((h(u, v))_•) k`. -/
theorem IsIndefiniteSubODE.taylorCoeff_eq_taylorDdot {k : ℕ}
    {h : 𝕜 → E → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hv : IsIndefiniteSubODE h u v t₀) (hk : 1 ≤ k) (hu : ContDiffAt 𝕜 k u t₀)
    (hh : ContDiffAt 𝕜 (k - 1 : ℕ) (fun s ↦ h (u s) (v s)) t₀) :
    taylorCoeff k v t₀ =
      taylorDdot (fun j ↦ taylorCoeff j u t₀)
        (fun j ↦ taylorCoeff j (fun s ↦ h (u s) (v s)) t₀) k := by
  rw [taylorDdot_def]; exact taylorCoeff_of_deriv_eq_smul_Icc' hk hu hh hv.deriv_eventuallyEq

/-- Explicit `Finset.Icc 1 k` summation form of the indefinite sub-ODE Taylor recurrence:
`(v)_k = k⁻¹ • ∑ i ∈ Finset.Icc 1 k, (i * (u)_i) • (h(u, v))_{k - i}` for `1 ≤ k`. -/
theorem IsIndefiniteSubODE.taylorCoeff_eq_sum_Icc {k : ℕ}
    {h : 𝕜 → E → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hv : IsIndefiniteSubODE h u v t₀) (hk : 1 ≤ k) (hu : ContDiffAt 𝕜 k u t₀)
    (hh : ContDiffAt 𝕜 (k - 1 : ℕ) (fun s ↦ h (u s) (v s)) t₀) :
    taylorCoeff k v t₀ =
      ((k : 𝕜)⁻¹) • ∑ i ∈ Finset.Icc 1 k,
        ((i : 𝕜) * taylorCoeff i u t₀) • taylorCoeff (k - i) (fun s ↦ h (u s) (v s)) t₀ :=
  taylorCoeff_of_deriv_eq_smul_Icc' hk hu hh hv.deriv_eventuallyEq

/-- Complete recurrence characterization of a definite sub-ODE up to order `N`: the `0`-th Taylor
coefficient equals `γ((u)_0)` and all positive coefficients `1 ≤ k ≤ N` obey `taylorDdot`. -/
theorem IsDefiniteSubODE.taylorCoeff_zero_and_eq_taylorDdot {N : ℕ}
    {h : 𝕜 → E → E} {γ : 𝕜 → E} {u : 𝕜 → 𝕜} {v : 𝕜 → E} {t₀ : 𝕜}
    (hv : IsDefiniteSubODE h γ u v t₀) (hu : ContDiffAt 𝕜 N u t₀)
    (hh : ContDiffAt 𝕜 (N - 1 : ℕ) (fun s ↦ h (u s) (v s)) t₀) :
    taylorCoeff 0 v t₀ = γ (taylorCoeff 0 u t₀) ∧
      ∀ k, 1 ≤ k → k ≤ N →
        taylorCoeff k v t₀ =
          taylorDdot (fun j ↦ taylorCoeff j u t₀)
            (fun j ↦ taylorCoeff j (fun s ↦ h (u s) (v s)) t₀) k :=
  ⟨hv.taylorCoeff_zero_eq, fun _ hk1 hkN ↦
    hv.1.taylorCoeff_eq_taylorDdot hk1 (hu.of_le (by norm_cast))
      (hh.of_le (by norm_cast; omega))⟩

end SubODETaylor

end Papers.arxiv_2503_21078
