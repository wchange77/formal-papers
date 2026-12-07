module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Cangelosi, Matthias
   Heinkenschloss, "Sensitivity of ODE Solutions and Quantities of Interest with Respect to
   Component Functions in the Dynamics", arXiv:2411.09655, https://arxiv.org/abs/2411.09655,
   DOI: https://doi.org/10.1137/25m1729563. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CaratheodoryNemytskii
public import Papers.arxiv_2411_09655.ProblemSetting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fréchet Differentiability of Dynamics and Lagrangian Nemytskii Operators

This module formalizes the Fréchet differential calculus of the coupled right-hand side Nemytskii
superposition operator $\mathbf{F}_k(x, g)(t) := f(t, x(t), g(t, x(t)))$ acting from
$L^\infty(I; \mathbb{R}^\iota) \times \mathcal{G}^k(I; \mathbb{R}^\iota, \mathbb{R}^\kappa)$ into
$L^\infty(I; \mathbb{R}^\iota)$, together with the linearized coefficient families
$\mathbf{A}(t), \mathbf{B}(t)$ and the running-cost (Lagrangian) superposition operator
$\mathbf{L}_k(x, g)(t) := l(t, x(t), g(t, x(t)))$ into $L^\infty(I; \mathbb{R})$.

## Main declarations

* `Papers.arxiv_2411_09655.HasC1LocLipPartials`,
  `Papers.arxiv_2411_09655.HasDynamicsC1Assumptions`,
  `Papers.arxiv_2411_09655.HasLagrangianC1Assumptions`,
  `Papers.arxiv_2411_09655.hasLagrangianC1Assumptions_of_growth_top`,
  `Papers.arxiv_2411_09655.hasLagrangianC1Assumptions_quadraticTracking`: $C^1$ local
  Lipschitz partial-derivative predicates and bridges to `MeasureTheory.IsCaratheodoryC1LocLip`.
* `Papers.arxiv_2411_09655.StateLpTop`, `Papers.arxiv_2411_09655.dynamicsSuperposition`,
  `Papers.arxiv_2411_09655.isComponentW1InfSol_iff_dynamicsSuperposition`,
  `Papers.arxiv_2411_09655.linearizedStateCLM`, `Papers.arxiv_2411_09655.linearizedCompCLM`,
  `Papers.arxiv_2411_09655.aestronglyMeasurable_linearizedStateCLM`,
  `Papers.arxiv_2411_09655.exists_ae_norm_linearizedStateCLM_le`,
  `Papers.arxiv_2411_09655.aestronglyMeasurable_linearizedCompCLM`,
  `Papers.arxiv_2411_09655.exists_ae_norm_linearizedCompCLM_le`,
  `Papers.arxiv_2411_09655.linearizedCompMulLpTopL`: coupled right-hand side superposition and
  $L^\infty$ linearized operator families $\mathbf{A}, \mathbf{B}$.
* `Papers.arxiv_2411_09655.HasLocLipPartialJacobian`,
  `Papers.arxiv_2411_09655.dynamicsSuperpositionFDeriv`,
  `Papers.arxiv_2411_09655.hasFDerivAt_dynamicsSuperposition_one`,
  `Papers.arxiv_2411_09655.fderiv_dynamicsSuperposition_one_ae`: pointwise Fréchet
  differentiability of $\mathbf{F}_1$ under local Lipschitz spatial Jacobian on $g$.
* `Papers.arxiv_2411_09655.hasFDerivAt_dynamicsSuperposition_two`,
  `Papers.arxiv_2411_09655.contDiff_one_dynamicsSuperposition_two`,
  `Papers.arxiv_2411_09655.fderiv_dynamicsSuperposition_two_ae`,
  `Papers.arxiv_2411_09655.exists_lipschitzOnWith_fderiv_dynamicsSuperposition_two`,
  `Papers.arxiv_2411_09655.locallyLipschitz_fderiv_dynamicsSuperposition_two`: global $C^1$
  Fréchet differentiability and locally Lipschitz derivative of $\mathbf{F}_2$.
* `Papers.arxiv_2411_09655.lagrangianSuperposition`, `Papers.arxiv_2411_09655.gradX`,
  `Papers.arxiv_2411_09655.gradG`, `Papers.arxiv_2411_09655.memLp_gradX_comp`,
  `Papers.arxiv_2411_09655.memLp_gradG_comp`,
  `Papers.arxiv_2411_09655.memLp_gradX_add_adjoint_gradG_comp`,
  `Papers.arxiv_2411_09655.contDiff_one_lagrangianSuperposition_two`,
  `Papers.arxiv_2411_09655.fderiv_lagrangianSuperposition_two_ae`: running-cost Nemytskii
  operator $\mathbf{L}_2$ and Euclidean gradient-adjoint derivative formula.
* `Papers.arxiv_2411_09655.embedPassDynamics`,
  `Papers.arxiv_2411_09655.hasDynamicsC1Assumptions_embedPassDynamics`,
  `Papers.arxiv_2411_09655.not_hasDynamicsC1Assumptions_unboundedStateDynamics`,
  `Papers.arxiv_2411_09655.fderiv_ne_zero_dynamicsSuperposition_witness`,
  `Papers.arxiv_2411_09655.fderiv_ne_zero_lagrangianSuperposition_witness`,
  `Papers.arxiv_2411_09655.exists_and_exists_not_hasLocLipPartialJacobian`,
  `Papers.arxiv_2411_09655.not_hasC1LocLipPartials_invTimeLinear`: `[Nontrivial]`
  positive and negative witnesses on `Fin 2` and `Fin 1` over `(0, 1)`.

## Source correspondence

* `M172956.tex`:
  - `\label{sec:frechet-differentiability-rhs}`, `\label{eq:F-superposition}`
    (`M172956.tex:255–310`):
    `StateLpTop`, `dynamicsSuperposition`, `dynamicsSuperposition_castLE`,
    `isComponentW1InfSol_iff_dynamicsSuperposition`.
  - `\label{as:assumption1}` (`M172956.tex:321–338`): `HasC1LocLipPartials`,
    `HasDynamicsC1Assumptions`, `HasLagrangianC1Assumptions`,
    `HasDynamicsC1Assumptions.isCaratheodoryC1LocLip`.
  - `\label{thm:F-Frechet_point}`, `\label{sec:sensitivity_proof}` (`M172956.tex:343–358`,
    `1182–1330`): `HasLocLipPartialJacobian`, `dynamicsSuperpositionFDeriv`,
    `hasFDerivAt_dynamicsSuperposition_one`, `fderiv_dynamicsSuperposition_one_ae`.
  - `\label{thm:F-Frechet_global}`, `\label{sec:sensitivity_proof}` (`M172956.tex:366–371`,
    `1334–1426`): `contDiff_one_dynamicsSuperposition_two`,
    `fderiv_dynamicsSuperposition_two_ae`,
    `exists_lipschitzOnWith_fderiv_dynamicsSuperposition_two`,
    `locallyLipschitz_fderiv_dynamicsSuperposition_two`.
  - `\label{eq:shorthand}` (`M172956.tex:407–413`): `linearizedStateCLM`, `linearizedCompCLM`,
    `aestronglyMeasurable_linearizedStateCLM`, `exists_ae_norm_linearizedStateCLM_le`,
    `aestronglyMeasurable_linearizedCompCLM`, `exists_ae_norm_linearizedCompCLM_le`,
    `linearizedCompMulLpTopL`.
  - `\label{eq:l-superposition}`, `\label{eq:l-Frechet_deriv}` (`M172956.tex:542–566`):
    `lagrangianSuperposition`, `gradX`, `gradG`, `contDiff_one_lagrangianSuperposition_two`,
    `fderiv_lagrangianSuperposition_two_ae`.

## Formalization Notes

* **`M172956.tex:1303–1305`**: the appendix proof of
  `\label{thm:F-Frechet_point}` applies the local Lipschitz constant $L_g^1$ of $g_x$ to the
  arbitrary perturbation Jacobian $\delta g_x$ for $\delta g \in (\mathcal{G}^1(I))^{n_g}$ (refuted
  in `Papers.arxiv_2411_09655.Errata.appendix_frechet_step_counterexample`). The theorem statement
  `\label{thm:F-Frechet_point}` itself holds unaltered (`hasFDerivAt_dynamicsSuperposition_one`)
  because $\|\delta g(t, x(t) + \delta x(t)) - \delta g(t, x(t))\| \le \|\delta g\|_{\mathcal{G}^1}
  \|\delta x(t)\|$ suffices directly for `\eqref{eq:r_23_bound}`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2411_09655

/-! ### 1. Smoothness and local Lipschitz partial-derivative assumptions -/

section KernelAssumptions

variable {ι κ G : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Carathéodory $C^1$ regularity, essential boundedness of partial derivatives at `(0, 0)`, and
ball-wise uniform Lipschitz continuity of partial derivatives on `Ioo t₀ t_f` for a kernel
`f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → G`. -/
def HasC1LocLipPartials (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → G) : Prop :=
  ((∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ContDiff ℝ 1 (Function.uncurry (f t))) ∧
    (∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f)))) ∧
  (∃ K > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
    ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K) ∧
  (∀ R > 0, ∃ L > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
    ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
    ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
    ∀ y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R,
    ∀ y₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R,
      ‖fderiv ℝ (fun x ↦ f t x y₁) x₁ - fderiv ℝ (fun x ↦ f t x y₂) x₂‖ +
        ‖fderiv ℝ (fun y ↦ f t x₁ y) y₁ - fderiv ℝ (fun y ↦ f t x₂ y) y₂‖ ≤
        L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))

theorem hasC1LocLipPartials_def (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → G) :
    HasC1LocLipPartials t₀ t_f f =
      (((∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ContDiff ℝ 1 (Function.uncurry (f t))) ∧
        (∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f)))) ∧
      (∃ K > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
        ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K) ∧
      (∀ R > 0, ∃ L > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
        ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        ∀ y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R,
        ∀ y₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R,
          ‖fderiv ℝ (fun x ↦ f t x y₁) x₁ - fderiv ℝ (fun x ↦ f t x y₂) x₂‖ +
            ‖fderiv ℝ (fun y ↦ f t x₁ y) y₁ - fderiv ℝ (fun y ↦ f t x₂ y) y₂‖ ≤
            L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))) := rfl

section C1LocLipAccessors

variable {t₀ t_f : ℝ} {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → G}

@[simp, grind =]
theorem hasC1LocLipPartials_iff :
    HasC1LocLipPartials t₀ t_f f ↔
      ((∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ContDiff ℝ 1 (Function.uncurry (f t))) ∧
        (∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f)))) ∧
      (∃ K > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
        ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K) ∧
      (∀ R > 0, ∃ L > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
        ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        ∀ y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R,
        ∀ y₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R,
          ‖fderiv ℝ (fun x ↦ f t x y₁) x₁ - fderiv ℝ (fun x ↦ f t x y₂) x₂‖ +
            ‖fderiv ℝ (fun y ↦ f t x₁ y) y₁ - fderiv ℝ (fun y ↦ f t x₂ y) y₂‖ ≤
            L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := Iff.rfl

theorem HasC1LocLipPartials.ae_contDiff (hf : HasC1LocLipPartials t₀ t_f f) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ContDiff ℝ 1 (Function.uncurry (f t)) := hf.1.1

theorem HasC1LocLipPartials.aestronglyMeasurable (hf : HasC1LocLipPartials t₀ t_f f)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f)) := hf.1.2 x y

theorem HasC1LocLipPartials.exists_pos_ae_norm_fderiv_zero_le
    (hf : HasC1LocLipPartials t₀ t_f f) :
    ∃ K > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K := hf.2.1

theorem HasC1LocLipPartials.exists_pos_ae_fderiv_lipschitz_closedBall
    (hf : HasC1LocLipPartials t₀ t_f f) {R : ℝ} (hR : 0 < R) :
    ∃ L > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      ∀ y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R,
      ∀ y₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R,
        ‖fderiv ℝ (fun x ↦ f t x y₁) x₁ - fderiv ℝ (fun x ↦ f t x y₂) x₂‖ +
          ‖fderiv ℝ (fun y ↦ f t x₁ y) y₁ - fderiv ℝ (fun y ↦ f t x₂ y) y₂‖ ≤
          L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := hf.2.2 R hR

/-- Equivalence between requiring `K > 0` and allowing an arbitrary real bound `K : ℝ` in the
origin partial-derivative bound. -/
theorem exists_pos_ae_norm_fderiv_zero_le_iff_exists :
    (∃ K > 0, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K) ↔
    (∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K) := by
  refine ⟨fun ⟨K, _, hK⟩ ↦ ⟨K, hK⟩, fun ⟨K, hK⟩ ↦ ⟨max K 1, by positivity, ?_⟩⟩
  exact hK.mono fun _ ht ↦ ⟨ht.1.trans (le_max_left K 1), ht.2.trans (le_max_left K 1)⟩

/-- Bridge from `HasC1LocLipPartials t₀ t_f f` and `MemLp (fun t ↦ f t 0 0) ⊤` to
`MeasureTheory.IsCaratheodoryC1LocLip`. -/
theorem HasC1LocLipPartials.isCaratheodoryC1LocLip (hf : HasC1LocLipPartials t₀ t_f f)
    (hf0 : MemLp (fun t ↦ f t 0 0) ⊤ (volume.restrict (Ioo t₀ t_f))) :
    MeasureTheory.IsCaratheodoryC1LocLip (volume.restrict (Ioo t₀ t_f)) f := by
  rw [MeasureTheory.isCaratheodoryC1LocLip_iff]
  obtain ⟨K, _, hK⟩ := hf.exists_pos_ae_norm_fderiv_zero_le
  refine ⟨hf0, hf.ae_contDiff, hf.aestronglyMeasurable, ⟨K, hK⟩, fun R hR ↦ ?_⟩
  obtain ⟨L, _, hL⟩ := hf.exists_pos_ae_fderiv_lipschitz_closedBall hR
  exact ⟨L, hL⟩

/-- Exact equivalence between `MeasureTheory.IsCaratheodoryC1LocLip` on `Ioo t₀ t_f` and the
conjunction of `MemLp (fun t ↦ f t 0 0) ⊤` with `HasC1LocLipPartials t₀ t_f f`. -/
theorem isCaratheodoryC1LocLip_iff_memLp_and_hasC1LocLipPartials :
    MeasureTheory.IsCaratheodoryC1LocLip (volume.restrict (Ioo t₀ t_f)) f ↔
      MemLp (fun t ↦ f t 0 0) ⊤ (volume.restrict (Ioo t₀ t_f)) ∧
        HasC1LocLipPartials t₀ t_f f := by
  refine ⟨fun hf ↦ ⟨hf.memLp_zero_zero, ⟨hf.ae_contDiff, hf.aestronglyMeasurable⟩,
    exists_pos_ae_norm_fderiv_zero_le_iff_exists.mpr hf.exists_ae_norm_fderiv_zero_le,
    fun R hR ↦ ?_⟩, fun ⟨hf0, hf⟩ ↦ hf.isCaratheodoryC1LocLip hf0⟩
  obtain ⟨L, hL⟩ := hf.exists_ae_fderiv_lipschitz_closedBall hR
  refine ⟨max L 1, by positivity, hL.mono fun t ht x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  exact (ht x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 1) (by positivity))

end C1LocLipAccessors

end KernelAssumptions

section DynamicsAndLagrangianAssumptions

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Full bundled smoothness and well-posedness hypothesis on the ODE dynamics
`f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι`, combining
`HasDynamicsIVPAssumptions t₀ t_f f` and `HasC1LocLipPartials t₀ t_f f`. -/
def HasDynamicsC1Assumptions (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) : Prop :=
  HasDynamicsIVPAssumptions t₀ t_f f ∧ HasC1LocLipPartials t₀ t_f f

theorem hasDynamicsC1Assumptions_def (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) :
    HasDynamicsC1Assumptions t₀ t_f f =
      (HasDynamicsIVPAssumptions t₀ t_f f ∧ HasC1LocLipPartials t₀ t_f f) := rfl

@[simp, grind =]
theorem hasDynamicsC1Assumptions_iff {t₀ t_f : ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι} :
    HasDynamicsC1Assumptions t₀ t_f f ↔
      HasDynamicsIVPAssumptions t₀ t_f f ∧ HasC1LocLipPartials t₀ t_f f := Iff.rfl

theorem HasDynamicsC1Assumptions.ivpAssumptions {t₀ t_f : ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) : HasDynamicsIVPAssumptions t₀ t_f f := hf.1

theorem HasDynamicsC1Assumptions.c1LocLipPartials {t₀ t_f : ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) : HasC1LocLipPartials t₀ t_f f := hf.2

/-- Under `HasDynamicsC1Assumptions t₀ t_f f`, the origin section `t ↦ f t 0 0` belongs to
`L^\infty(Ioo t₀ t_f)` because `‖f t 0 0‖ ≤ m_f t * (1 + 0) = m_f t` and `m_f ∈ L^\infty`. -/
theorem HasDynamicsC1Assumptions.memLp_top_zero_zero {t₀ t_f : ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    MemLp (fun t ↦ f t 0 0) ⊤ (volume.restrict (Ioo t₀ t_f)) := by
  obtain ⟨m_f, _, hfg, _, hmf_top⟩ := hasDynamicsIVPAssumptions_iff.mp hf.ivpAssumptions
  refine hmf_top.mono' (hfg.aestronglyMeasurable 0 0) ?_
  filter_upwards [hfg.ae_norm_le] with t ht
  simpa only [norm_zero, add_zero, mul_one] using ht 0 0

/-- Bridge from `HasDynamicsC1Assumptions t₀ t_f f` to `MeasureTheory.IsCaratheodoryC1LocLip`. -/
theorem HasDynamicsC1Assumptions.isCaratheodoryC1LocLip {t₀ t_f : ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    MeasureTheory.IsCaratheodoryC1LocLip (volume.restrict (Ioo t₀ t_f)) f :=
  hf.c1LocLipPartials.isCaratheodoryC1LocLip hf.memLp_top_zero_zero

/-- Smoothness and origin-$L^\infty$ hypothesis for a scalar running-cost Lagrangian
`l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ`. -/
def HasLagrangianC1Assumptions (t₀ t_f : ℝ)
    (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) : Prop :=
  MemLp (fun t ↦ l t 0 0) ⊤ (volume.restrict (Ioo t₀ t_f)) ∧ HasC1LocLipPartials t₀ t_f l

theorem hasLagrangianC1Assumptions_def (t₀ t_f : ℝ)
    (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) :
    HasLagrangianC1Assumptions t₀ t_f l =
      (MemLp (fun t ↦ l t 0 0) ⊤ (volume.restrict (Ioo t₀ t_f)) ∧ HasC1LocLipPartials t₀ t_f l) :=
  rfl

@[simp, grind =]
theorem hasLagrangianC1Assumptions_iff {t₀ t_f : ℝ}
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} :
    HasLagrangianC1Assumptions t₀ t_f l ↔
      MemLp (fun t ↦ l t 0 0) ⊤ (volume.restrict (Ioo t₀ t_f)) ∧
        HasC1LocLipPartials t₀ t_f l := Iff.rfl

theorem HasLagrangianC1Assumptions.memLp_top_zero_zero {t₀ t_f : ℝ}
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) :
    MemLp (fun t ↦ l t 0 0) ⊤ (volume.restrict (Ioo t₀ t_f)) := hl.1

theorem HasLagrangianC1Assumptions.c1LocLipPartials {t₀ t_f : ℝ}
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) : HasC1LocLipPartials t₀ t_f l := hl.2

/-- Bridge from `HasLagrangianC1Assumptions t₀ t_f l` to
`MeasureTheory.IsCaratheodoryC1LocLip`. -/
theorem HasLagrangianC1Assumptions.isCaratheodoryC1LocLip {t₀ t_f : ℝ}
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) :
    MeasureTheory.IsCaratheodoryC1LocLip (volume.restrict (Ioo t₀ t_f)) l :=
  hl.c1LocLipPartials.isCaratheodoryC1LocLip hl.memLp_top_zero_zero

/-- Any scalar kernel `l` satisfying `HasC1LocLipPartials t₀ t_f l` together with the scalar
growth bound `‖l t x y‖ ≤ m_l t * (1 + ‖y‖)` for `m_l ∈ L^\infty(Ioo t₀ t_f)` (in particular, the
scalar analogue of `HasDynamicsC1Assumptions`) satisfies `HasLagrangianC1Assumptions t₀ t_f l`. -/
theorem hasLagrangianC1Assumptions_of_growth_top {t₀ t_f : ℝ}
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} {m_l : ℝ → ℝ}
    (hm_top : MemLp m_l ⊤ (volume.restrict (Ioo t₀ t_f)))
    (hl_growth : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x y, ‖l t x y‖ ≤ m_l t * (1 + ‖y‖))
    (hl_c1 : HasC1LocLipPartials t₀ t_f l) :
    HasLagrangianC1Assumptions t₀ t_f l := by
  refine ⟨hm_top.mono' (hl_c1.aestronglyMeasurable 0 0) ?_, hl_c1⟩
  filter_upwards [hl_growth] with t ht
  simpa only [norm_zero, add_zero, mul_one] using ht 0 0

/-- Quadratic state-tracking Lagrangians `(t, x, _y) ↦ (P x - v_star t) ^ 2` with
`P : EuclideanSpace ℝ ι →L[ℝ] ℝ` and target signal `v_star ∈ L^\infty(Ioo t₀ t_f)` satisfy
`HasLagrangianC1Assumptions t₀ t_f` even though they grow quadratically in `x`. -/
theorem hasLagrangianC1Assumptions_quadraticTracking {t₀ t_f : ℝ}
    (P : EuclideanSpace ℝ ι →L[ℝ] ℝ) {v_star : ℝ → ℝ}
    (hv : MemLp v_star ⊤ (volume.restrict (Ioo t₀ t_f))) :
    HasLagrangianC1Assumptions (κ := κ) t₀ t_f (fun t x _ ↦ (P x - v_star t) ^ 2) := by
  let μ := volume.restrict (Ioo t₀ t_f)
  let vLp := hv.toLp v_star
  have hfx : ∀ (t : ℝ) (x : EuclideanSpace ℝ ι),
      fderiv ℝ (fun u ↦ (P u - v_star t) ^ 2) x = (2 * (P x - v_star t)) • P := fun t x ↦ by
    have hd : HasFDerivAt (fun u ↦ P u - v_star t) P x := P.hasFDerivAt.sub_const (v_star t)
    have hmul : HasFDerivAt (fun u ↦ (P u - v_star t) ^ 2)
        ((P x - v_star t) • P + (P x - v_star t) • P) x :=
      (hd.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ sq (P u - v_star t))
    rw [← add_smul, ← two_mul] at hmul
    exact hmul.fderiv
  have h00 : MemLp (fun t ↦ (P 0 - v_star t) ^ 2) ⊤ μ := by
    refine memLp_top_of_bound
      ((continuous_pow 2).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub hv.aestronglyMeasurable))
      (‖vLp‖ ^ 2) ?_
    filter_upwards [hv.coeFn_toLp, Lp.ae_norm_le_norm_top vLp] with t hcoe hnorm
    rw [map_zero, zero_sub, neg_sq, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (by rwa [← hcoe]) 2
  refine ⟨h00, ⟨ae_of_all μ fun t ↦ ((P.contDiff.comp contDiff_fst).sub contDiff_const).pow 2,
      fun x _ ↦ (continuous_pow 2).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub hv.aestronglyMeasurable)⟩,
    ⟨2 * ‖vLp‖ * ‖P‖ + 1, by positivity, ?_⟩,
    fun R _ ↦ ⟨2 * ‖P‖ ^ 2 + 1, by positivity, ae_of_all μ fun t x₁ _ x₂ _ y₁ _ y₂ _ ↦ ?_⟩⟩
  · filter_upwards [hv.coeFn_toLp, Lp.ae_norm_le_norm_top vLp] with t hcoe hnorm
    have hy0 : fderiv ℝ (fun _ : EuclideanSpace ℝ κ ↦ (P 0 - v_star t) ^ 2) 0 = 0 :=
      fderiv_const_apply ((P 0 - v_star t) ^ 2)
    rw [hy0, norm_zero, hfx t 0, map_zero, zero_sub]
    have hvt : |v_star t| ≤ ‖vLp‖ := by rwa [← Real.norm_eq_abs, ← hcoe]
    have hb : ‖(2 * -v_star t) • P‖ ≤ 2 * ‖vLp‖ * ‖P‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvt (by norm_num)) (norm_nonneg P)
    exact ⟨hb.trans (by linarith), by positivity⟩
  · rw [hfx t x₁, hfx t x₂, fderiv_const_apply, fderiv_const_apply, sub_self, norm_zero, add_zero,
      ← sub_smul, show 2 * (P x₁ - v_star t) - 2 * (P x₂ - v_star t) = 2 * P (x₁ - x₂) by
        rw [map_sub]; ring,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.norm_eq_abs]
    have h1 : 2 * ‖P (x₁ - x₂)‖ * ‖P‖ ≤ 2 * ‖P‖ ^ 2 * ‖x₁ - x₂‖ := by
      calc
        2 * ‖P (x₁ - x₂)‖ * ‖P‖ ≤ 2 * (‖P‖ * ‖x₁ - x₂‖) * ‖P‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (P.le_opNorm _) (by norm_num)) (norm_nonneg P)
        _ = 2 * ‖P‖ ^ 2 * ‖x₁ - x₂‖ := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)))

end DynamicsAndLagrangianAssumptions

/-! ### 2. Dynamics superposition operator $\mathbf{F}_k$ and linearized coefficients -/

/-- The state trajectory space $L^\infty((t_0, t_f); \mathbb{R}^\iota)$. -/
noncomputable abbrev StateLpTop (t₀ t_f : ℝ) (ι : Type*) [Fintype ι] :=
  MeasureTheory.Lp (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo t₀ t_f))

section FiniteDimCLMMeasurable

/-- Finite-dimensional operator-valued measurability criterion: a family
`T : Ω → (EuclideanSpace ℝ α →L[ℝ] H)` is `AEStronglyMeasurable` whenever all vector evaluations
`t ↦ T t v` are `AEStronglyMeasurable`. -/
private lemma aestronglyMeasurable_clm_of_apply {Ω α H : Type*} [MeasurableSpace Ω] [Finite α]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure Ω}
    {T : Ω → (EuclideanSpace ℝ α →L[ℝ] H)}
    (hT : ∀ v : EuclideanSpace ℝ α, AEStronglyMeasurable (fun t ↦ T t v) μ) :
    AEStronglyMeasurable T μ := by
  classical
  cases nonempty_fintype α
  let projCLM (i : α) : EuclideanSpace ℝ α →L[ℝ] ℝ := EuclideanSpace.proj i
  let smulProj (i : α) : H →L[ℝ] (EuclideanSpace ℝ α →L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (projCLM i).smulRight z
        map_add' := fun z₁ z₂ ↦ by
          ext v; rw [ContinuousLinearMap.smulRight_apply, add_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, smul_add]
        map_smul' := fun c z ↦ by
          ext v; rw [RingHom.id_apply, ContinuousLinearMap.smulRight_apply,
            FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
            smul_comm] }
      ‖projCLM i‖
      fun z ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg _) (norm_nonneg z)) fun v ↦ by
          rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply, norm_smul]
          exact (mul_le_mul_of_nonneg_right ((projCLM i).le_opNorm v) (norm_nonneg z)).trans_eq
            (by ring)
  have hsum : AEStronglyMeasurable
      (fun t ↦ ∑ i : α, smulProj i (T t (EuclideanSpace.single i (1 : ℝ)))) μ :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (smulProj i).continuous.comp_aestronglyMeasurable
        (hT (EuclideanSpace.single i (1 : ℝ)))).congr
      (ae_of_all μ fun t ↦ Finset.sum_apply t _ _)
  refine hsum.congr (ae_of_all μ fun t ↦ ?_)
  ext v : 1
  simp only [smulProj, projCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, ← map_smul, ← map_sum]
  congr 1
  exact PiLp.ext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]

private lemma exists_ae_norm_fderiv_comp_le {t₀ t_f : ℝ} {ι κ G : Type*}
    [Fintype ι] [Fintype κ] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → G}
    (hf : MeasureTheory.IsCaratheodoryC1LocLip (volume.restrict (Ioo t₀ t_f)) f)
    (x : StateLpTop t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ k) :
    ∃ Rf : ℝ, 0 ≤ Rf ∧ ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ‖fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t)‖ ≤ Rf ∧
        ‖fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t))‖ ≤ Rf := by
  let R : ℝ := ‖x‖ + ‖g‖ + 1
  obtain ⟨Rf, hRf0, hRf⟩ := hf.exists_ae_norm_fderiv_le_closedBall (R := R) (by positivity)
  refine ⟨Rf, hRf0, ?_⟩
  filter_upwards [hRf, Lp.ae_norm_le_norm_top x,
    MeasureTheory.CaratheodoryCk.ae_norm_rep_le g] with t ht hx hg
  exact ht (x t) (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg g])
    (g.rep t (x t))
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hg (x t), norm_nonneg x])

end FiniteDimCLMMeasurable

section DynamicsSuperpositionAndLinearization

variable {t₀ t_f : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coupled right-hand side Nemytskii superposition operator
`StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ k → StateLpTop t₀ t_f ι` sending `(x, g)` to the
$L^\infty$ equivalence class of `t ↦ f t (x t) (g.rep t (x t))`. -/
noncomputable def dynamicsSuperposition (t₀ t_f : ℝ) (k : ℕ)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ k → StateLpTop t₀ t_f ι :=
  MeasureTheory.caratheodoryNemytskiiLp (volume.restrict (Ioo t₀ t_f)) k
    hf.isCaratheodoryC1LocLip

theorem dynamicsSuperposition_def (t₀ t_f : ℝ) (k : ℕ)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    dynamicsSuperposition t₀ t_f k hf =
      MeasureTheory.caratheodoryNemytskiiLp (volume.restrict (Ioo t₀ t_f)) k
        hf.isCaratheodoryC1LocLip := rfl

/-- Almost-everywhere evaluation of `dynamicsSuperposition t₀ t_f k hf (x, g)` on `Ioo t₀ t_f`. -/
theorem coeFn_dynamicsSuperposition {k : ℕ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    dynamicsSuperposition t₀ t_f k hf (x, g) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ f t (x t) (g.rep t (x t)) :=
  MeasureTheory.coeFn_caratheodoryNemytskiiLp hf.isCaratheodoryC1LocLip x g

/-- Compatibility of `dynamicsSuperposition` with `MeasureTheory.CaratheodoryCk.castLE`. -/
@[simp, grind =]
theorem dynamicsSuperposition_castLE {k l : ℕ} (hkl : k ≤ l)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ l) :
    dynamicsSuperposition t₀ t_f k hf (x, MeasureTheory.CaratheodoryCk.castLE hkl g) =
      dynamicsSuperposition t₀ t_f l hf (x, g) :=
  MeasureTheory.caratheodoryNemytskiiLp_castLE hkl hf.isCaratheodoryC1LocLip x g

/-- Operator-equation characterization of $W^{1,\infty}$ IVP solutions in terms of
`dynamicsSuperposition`: `u` satisfies `IsComponentW1InfSol ht x₀ f g.rep u` if and only if
`vecDerivLpL t₀ t_f ι u = dynamicsSuperposition t₀ t_f k hf (vecValueLpL t₀ t_f ι u, g)` and
`vecEvalLeftL ht ι u = x₀`. -/
theorem isComponentW1InfSol_iff_dynamicsSuperposition (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    {k : ℕ} {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (g : ComponentSpace t₀ t_f ι κ k)
    (u : Sobolev.W1InfVec t₀ t_f ι) :
    IsComponentW1InfSol ht x₀ f g.rep u ↔
      Sobolev.vecDerivLpL t₀ t_f ι u =
          dynamicsSuperposition t₀ t_f k hf (Sobolev.vecValueLpL t₀ t_f ι u, g) ∧
        Sobolev.vecEvalLeftL ht ι u = x₀ := by
  rw [isComponentW1InfSol_iff, Lp.ext_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h.trans (coeFn_dynamicsSuperposition hf (Sobolev.vecValueLpL t₀ t_f ι u) g).symm
  · exact h.trans (coeFn_dynamicsSuperposition hf (Sobolev.vecValueLpL t₀ t_f ι u) g)

/-- Pointwise linearized state operator family
`A(t) = f_x(t, x(t), g(t, x(t))) + f_g(t, x(t), g(t, x(t))) ∘ g_x(t, x(t))` along `(x, g)`. -/
noncomputable def linearizedStateCLM {k : ℕ}
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : ℝ → EuclideanSpace ℝ ι) (g : ComponentSpace t₀ t_f ι κ k) :
    ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  fun t ↦ fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) +
    (fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t))).comp (fderiv ℝ (g.rep t) (x t))

theorem linearizedStateCLM_def {k : ℕ}
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : ℝ → EuclideanSpace ℝ ι) (g : ComponentSpace t₀ t_f ι κ k) :
    linearizedStateCLM f x g = fun t ↦
      fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) +
        (fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t))).comp (fderiv ℝ (g.rep t) (x t)) := rfl

@[simp, grind =]
theorem linearizedStateCLM_apply {k : ℕ}
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : ℝ → EuclideanSpace ℝ ι) (g : ComponentSpace t₀ t_f ι κ k)
    (t : ℝ) (v : EuclideanSpace ℝ ι) :
    linearizedStateCLM f x g t v =
      fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) v +
        fderiv ℝ (fun w ↦ f t (x t) w) (g.rep t (x t)) (fderiv ℝ (g.rep t) (x t) v) := rfl

/-- Pointwise linearized component operator family `B(t) = f_g(t, x(t), g(t, x(t)))` along
`(x, g)`. -/
noncomputable def linearizedCompCLM {k : ℕ}
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : ℝ → EuclideanSpace ℝ ι) (g : ComponentSpace t₀ t_f ι κ k) :
    ℝ → (EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :=
  fun t ↦ fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t))

theorem linearizedCompCLM_def {k : ℕ}
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : ℝ → EuclideanSpace ℝ ι) (g : ComponentSpace t₀ t_f ι κ k) :
    linearizedCompCLM f x g = fun t ↦ fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) := rfl

@[simp, grind =]
theorem linearizedCompCLM_apply {k : ℕ}
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : ℝ → EuclideanSpace ℝ ι) (g : ComponentSpace t₀ t_f ι κ k)
    (t : ℝ) (w : EuclideanSpace ℝ κ) :
    linearizedCompCLM f x g t w = fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) w := rfl

/-- Almost-everywhere strong measurability of `linearizedCompCLM f x g` on `Ioo t₀ t_f`. -/
theorem aestronglyMeasurable_linearizedCompCLM {k : ℕ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    AEStronglyMeasurable (linearizedCompCLM f x g) (volume.restrict (Ioo t₀ t_f)) :=
  aestronglyMeasurable_clm_of_apply fun w ↦
    hf.isCaratheodoryC1LocLip.aestronglyMeasurable_fderiv_snd_comp (Lp.aestronglyMeasurable x)
      (MeasureTheory.CaratheodoryCk.memLp_rep_comp x g).aestronglyMeasurable
      (aestronglyMeasurable_const (b := w))

/-- Almost-everywhere strong measurability of `linearizedStateCLM f x g` on `Ioo t₀ t_f` when
`1 ≤ k`. -/
theorem aestronglyMeasurable_linearizedStateCLM {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    AEStronglyMeasurable (linearizedStateCLM f x g) (volume.restrict (Ioo t₀ t_f)) := by
  refine aestronglyMeasurable_clm_of_apply fun v ↦ ?_
  have hx_m := Lp.aestronglyMeasurable x
  have hg_m := (MeasureTheory.CaratheodoryCk.memLp_rep_comp x g).aestronglyMeasurable
  have hgv_m : AEStronglyMeasurable (fun t ↦ fderiv ℝ (g.rep t) (x t) v)
      (volume.restrict (Ioo t₀ t_f)) := by
    simpa only [iteratedFDeriv_one_apply] using
      MeasureTheory.CaratheodoryCk.aestronglyMeasurable_iteratedFDeriv_rep_apply hk g x hx_m
        (fun _ _ ↦ v) (fun _ ↦ aestronglyMeasurable_const (b := v))
  exact (hf.isCaratheodoryC1LocLip.aestronglyMeasurable_fderiv_fst_comp hx_m hg_m
    (aestronglyMeasurable_const (b := v))).add
    (hf.isCaratheodoryC1LocLip.aestronglyMeasurable_fderiv_snd_comp hx_m hg_m hgv_m)

/-- Essential operator-norm boundedness of `linearizedCompCLM f x g` on `Ioo t₀ t_f`. -/
theorem exists_ae_norm_linearizedCompCLM_le {k : ℕ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ‖linearizedCompCLM f x g t‖ ≤ K := by
  obtain ⟨Rf, _, hRf⟩ := exists_ae_norm_fderiv_comp_le hf.isCaratheodoryC1LocLip x g
  exact ⟨Rf, hRf.mono fun _ ht ↦ ht.2⟩

/-- Essential operator-norm boundedness of `linearizedStateCLM f x g` on `Ioo t₀ t_f` when
`1 ≤ k`. -/
theorem exists_ae_norm_linearizedStateCLM_le {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ‖linearizedStateCLM f x g t‖ ≤ K := by
  obtain ⟨Rf, hRf0, hRf⟩ := exists_ae_norm_fderiv_comp_le hf.isCaratheodoryC1LocLip x g
  refine ⟨Rf * (1 + ‖g‖), ?_⟩
  filter_upwards [hRf, MeasureTheory.CaratheodoryCk.ae_norm_fderiv_rep_le hk g] with
    t ⟨hfx, hfy⟩ hgx
  have hcomp : ‖(fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t))).comp
      (fderiv ℝ (g.rep t) (x t))‖ ≤ Rf * ‖g‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hfy (hgx (x t)) (norm_nonneg _) hRf0)
  exact (norm_add_le _ _).trans ((add_le_add hfx hcomp).trans_eq (by ring))

/-- Bounded linear $L^\infty$ multiplication operator `w ↦ (t ↦ B(t) w(t))` induced by
`linearizedCompCLM f x g`. -/
noncomputable def linearizedCompMulLpTopL {k : ℕ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    MeasureTheory.Lp (EuclideanSpace ℝ κ) ⊤ (volume.restrict (Ioo t₀ t_f)) →L[ℝ]
      StateLpTop t₀ t_f ι :=
  let hmeas := aestronglyMeasurable_linearizedCompCLM hf x g
  let hbdd := exists_ae_norm_linearizedCompCLM_le hf x g
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)).holderL
    (volume.restrict (Ioo t₀ t_f)) ⊤ ⊤ ⊤
    ((memLp_top_of_bound hmeas hbdd.choose hbdd.choose_spec).toLp (linearizedCompCLM f x g))

/-- Almost-everywhere evaluation of `linearizedCompMulLpTopL hf x g w`. -/
theorem coeFn_linearizedCompMulLpTopL {k : ℕ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k)
    (w : MeasureTheory.Lp (EuclideanSpace ℝ κ) ⊤ (volume.restrict (Ioo t₀ t_f))) :
    linearizedCompMulLpTopL hf x g w =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedCompCLM f x g t (w t) := by
  let hmeas := aestronglyMeasurable_linearizedCompCLM hf x g
  let hbdd := exists_ae_norm_linearizedCompCLM_le hf x g
  let hB_lp := memLp_top_of_bound hmeas hbdd.choose hbdd.choose_spec
  filter_upwards [(ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)).coeFn_holder (r := ⊤)
      (hB_lp.toLp (linearizedCompCLM f x g)) w,
    hB_lp.coeFn_toLp] with t hhold htoLp
  simpa only [linearizedCompMulLpTopL, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.id_apply, htoLp] using hhold

end DynamicsSuperpositionAndLinearization

/-! ### 3. Pointwise Fréchet differentiability of $\mathbf{F}_1$ -/

section PointwiseDynamicsDifferentiability

variable {t₀ t_f : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Local Lipschitz condition on the spatial Jacobian `x ↦ fderiv ℝ (g.rep t) x` over bounded
closed balls around `0`, uniformly for a.e. `t ∈ Ioo t₀ t_f`. -/
def HasLocLipPartialJacobian (g : ComponentSpace t₀ t_f ι κ 1) : Prop :=
  ∀ R > 0, ∃ L : ℝ, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
    ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
    ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      ‖fderiv ℝ (g.rep t) x₁ - fderiv ℝ (g.rep t) x₂‖ ≤ L * ‖x₁ - x₂‖

theorem hasLocLipPartialJacobian_def (g : ComponentSpace t₀ t_f ι κ 1) :
    HasLocLipPartialJacobian g =
      (∀ R > 0, ∃ L : ℝ, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
        ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
          ‖fderiv ℝ (g.rep t) x₁ - fderiv ℝ (g.rep t) x₂‖ ≤ L * ‖x₁ - x₂‖) := rfl

@[simp, grind =]
theorem hasLocLipPartialJacobian_iff {g : ComponentSpace t₀ t_f ι κ 1} :
    HasLocLipPartialJacobian g ↔
      ∀ R > 0, ∃ L : ℝ, ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
        ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
          ‖fderiv ℝ (g.rep t) x₁ - fderiv ℝ (g.rep t) x₂‖ ≤ L * ‖x₁ - x₂‖ := Iff.rfl

/-- Every `g : ComponentSpace t₀ t_f ι κ k` with `2 ≤ k` satisfies `HasLocLipPartialJacobian`
upon restriction via `MeasureTheory.CaratheodoryCk.castLE`. -/
theorem hasLocLipPartialJacobian_castLE {k : ℕ} (hk : 2 ≤ k) (g : ComponentSpace t₀ t_f ι κ k) :
    HasLocLipPartialJacobian (MeasureTheory.CaratheodoryCk.castLE (by omega : 1 ≤ k) g) :=
  fun _ _ ↦ ⟨‖g‖, by
    filter_upwards [MeasureTheory.CaratheodoryCk.rep_castLE_ae (by omega : 1 ≤ k) g,
      MeasureTheory.CaratheodoryCk.ae_norm_fderiv_rep_sub_le hk g] with t hrep hlip x₁ _ x₂ _
    rw [show (MeasureTheory.CaratheodoryCk.castLE (by omega : 1 ≤ k) g).rep t = g.rep t from
      funext hrep]
    exact hlip x₁ x₂⟩

/-- Continuous linear Fréchet derivative operator of `dynamicsSuperposition t₀ t_f k hf` at
`(x, g)` when `1 ≤ k`. -/
noncomputable def dynamicsSuperpositionFDeriv (t₀ t_f : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    (StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ k) →L[ℝ] StateLpTop t₀ t_f ι :=
  MeasureTheory.caratheodoryNemytskiiFDeriv (volume.restrict (Ioo t₀ t_f)) hk
    hf.isCaratheodoryC1LocLip x g

theorem dynamicsSuperpositionFDeriv_def (t₀ t_f : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    dynamicsSuperpositionFDeriv t₀ t_f hk hf x g =
      MeasureTheory.caratheodoryNemytskiiFDeriv (volume.restrict (Ioo t₀ t_f)) hk
        hf.isCaratheodoryC1LocLip x g := rfl

/-- Almost-everywhere evaluation of `dynamicsSuperpositionFDeriv` in terms of `linearizedStateCLM`
and `linearizedCompCLM`. -/
theorem coeFn_dynamicsSuperpositionFDeriv {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) (δx : StateLpTop t₀ t_f ι)
    (δg : ComponentSpace t₀ t_f ι κ k) :
    dynamicsSuperpositionFDeriv t₀ t_f hk hf x g (δx, δg) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedStateCLM f x g t (δx t) + linearizedCompCLM f x g t (δg.rep t (x t)) :=
  MeasureTheory.coeFn_caratheodoryNemytskiiFDeriv hk hf.isCaratheodoryC1LocLip x g δx δg

/-- State-direction action `(δx, 0)` of `dynamicsSuperpositionFDeriv` equals
`t ↦ linearizedStateCLM f x g t (δx t)` a.e. on `Ioo t₀ t_f`. -/
theorem coeFn_dynamicsSuperpositionFDeriv_inl {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) (δx : StateLpTop t₀ t_f ι) :
    dynamicsSuperpositionFDeriv t₀ t_f hk hf x g (δx, 0) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedStateCLM f x g t (δx t) :=
  MeasureTheory.coeFn_caratheodoryNemytskiiFDeriv_inl hk hf.isCaratheodoryC1LocLip x g δx

/-- Component-direction action `(0, δg)` of `dynamicsSuperpositionFDeriv` equals
`t ↦ linearizedCompCLM f x g t (δg.rep t (x t))` a.e. on `Ioo t₀ t_f`. -/
theorem coeFn_dynamicsSuperpositionFDeriv_inr {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g δg : ComponentSpace t₀ t_f ι κ k) :
    dynamicsSuperpositionFDeriv t₀ t_f hk hf x g (0, δg) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedCompCLM f x g t (δg.rep t (x t)) :=
  MeasureTheory.coeFn_caratheodoryNemytskiiFDeriv_inr hk hf.isCaratheodoryC1LocLip x g δg

/-- Compatibility of `dynamicsSuperpositionFDeriv` with `MeasureTheory.CaratheodoryCk.castLE`. -/
@[simp, grind =]
theorem dynamicsSuperpositionFDeriv_castLE {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x δx : StateLpTop t₀ t_f ι)
    (g δg : ComponentSpace t₀ t_f ι κ l) :
    dynamicsSuperpositionFDeriv t₀ t_f hk hf x (MeasureTheory.CaratheodoryCk.castLE hkl g)
        (δx, MeasureTheory.CaratheodoryCk.castLE hkl δg) =
      dynamicsSuperpositionFDeriv t₀ t_f (hk.trans hkl) hf x g (δx, δg) :=
  MeasureTheory.caratheodoryNemytskiiFDeriv_castLE hk hkl hf.isCaratheodoryC1LocLip x δx g δg

/-- **Pointwise Fréchet differentiability of $\mathbf{F}_1$.**
Under `HasDynamicsC1Assumptions t₀ t_f f` and `HasLocLipPartialJacobian g`, the superposition
operator
`dynamicsSuperposition t₀ t_f 1 hf` has Fréchet derivative
`dynamicsSuperpositionFDeriv t₀ t_f le_rfl hf x g` at `(x, g)`. -/
theorem hasFDerivAt_dynamicsSuperposition_one
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    {g : ComponentSpace t₀ t_f ι κ 1} (hg : HasLocLipPartialJacobian g) :
    HasFDerivAt (dynamicsSuperposition t₀ t_f 1 hf)
      (dynamicsSuperpositionFDeriv t₀ t_f le_rfl hf x g) (x, g) :=
  MeasureTheory.hasFDerivAt_caratheodoryNemytskiiLp_of_locLip le_rfl hf.isCaratheodoryC1LocLip x g
    hg

/-- Pointwise Fréchet differentiability predicate `DifferentiableAt ℝ` for
`dynamicsSuperposition t₀ t_f 1 hf` at `(x, g)` when `HasLocLipPartialJacobian g`. -/
theorem differentiableAt_dynamicsSuperposition_one
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    {g : ComponentSpace t₀ t_f ι κ 1} (hg : HasLocLipPartialJacobian g) :
    DifferentiableAt ℝ (dynamicsSuperposition t₀ t_f 1 hf) (x, g) :=
  (hasFDerivAt_dynamicsSuperposition_one hf x hg).differentiableAt

/-- Explicit almost-everywhere formula for `fderiv ℝ (dynamicsSuperposition t₀ t_f 1 hf) (x, g)`
when `HasLocLipPartialJacobian g`. -/
theorem fderiv_dynamicsSuperposition_one_ae
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    {g : ComponentSpace t₀ t_f ι κ 1} (hg : HasLocLipPartialJacobian g)
    (δx : StateLpTop t₀ t_f ι) (δg : ComponentSpace t₀ t_f ι κ 1) :
    fderiv ℝ (dynamicsSuperposition t₀ t_f 1 hf) (x, g) (δx, δg) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedStateCLM f x g t (δx t) + linearizedCompCLM f x g t (δg.rep t (x t)) := by
  rw [(hasFDerivAt_dynamicsSuperposition_one hf x hg).fderiv]
  exact coeFn_dynamicsSuperpositionFDeriv le_rfl hf x g δx δg

end PointwiseDynamicsDifferentiability

/-! ### 4. Global $C^1$ Fréchet differentiability of $\mathbf{F}_2$ -/

section GlobalDynamicsDifferentiability

variable {t₀ t_f : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unconditional Fréchet differentiability of `dynamicsSuperposition t₀ t_f 2 hf` at every
`(x, g) : StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2`. -/
theorem hasFDerivAt_dynamicsSuperposition_two
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (dynamicsSuperposition t₀ t_f 2 hf)
      (dynamicsSuperpositionFDeriv t₀ t_f (by decide) hf x g) (x, g) :=
  MeasureTheory.hasFDerivAt_caratheodoryNemytskiiLp (by decide) hf.isCaratheodoryC1LocLip x g

/-- Partial Fréchet derivative of `x' ↦ dynamicsSuperposition t₀ t_f 2 hf (x', g)`. -/
theorem hasFDerivAt_dynamicsSuperposition_two_fst
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (fun x' ↦ dynamicsSuperposition t₀ t_f 2 hf (x', g))
      ((dynamicsSuperpositionFDeriv t₀ t_f (by decide) hf x g).comp
        (ContinuousLinearMap.inl ℝ (StateLpTop t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2))) x :=
  MeasureTheory.hasFDerivAt_caratheodoryNemytskiiLp_fst (by decide) hf.isCaratheodoryC1LocLip x g

/-- Partial Fréchet derivative of `g' ↦ dynamicsSuperposition t₀ t_f 2 hf (x, g')`. -/
theorem hasFDerivAt_dynamicsSuperposition_two_snd
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (fun g' ↦ dynamicsSuperposition t₀ t_f 2 hf (x, g'))
      ((dynamicsSuperpositionFDeriv t₀ t_f (by decide) hf x g).comp
        (ContinuousLinearMap.inr ℝ (StateLpTop t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2))) g :=
  MeasureTheory.hasFDerivAt_caratheodoryNemytskiiLp_snd (by decide) hf.isCaratheodoryC1LocLip x g

@[simp]
theorem fderiv_dynamicsSuperposition_two
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (dynamicsSuperposition t₀ t_f 2 hf) (x, g) =
      dynamicsSuperpositionFDeriv t₀ t_f (by decide) hf x g :=
  (hasFDerivAt_dynamicsSuperposition_two hf x g).fderiv

/-- **Global continuous Fréchet differentiability of $\mathbf{F}_2$.**
Under `HasDynamicsC1Assumptions t₀ t_f f`, `dynamicsSuperposition t₀ t_f 2 hf` is `ContDiff ℝ 1` on
`StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2`. -/
theorem contDiff_one_dynamicsSuperposition_two
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    ContDiff ℝ 1 (dynamicsSuperposition t₀ t_f 2 hf) :=
  MeasureTheory.contDiff_one_caratheodoryNemytskiiLp (by decide) hf.isCaratheodoryC1LocLip

/-- Explicit almost-everywhere formula for `fderiv ℝ (dynamicsSuperposition t₀ t_f 2 hf) (x, g)`. -/
theorem fderiv_dynamicsSuperposition_two_ae
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) (δx : StateLpTop t₀ t_f ι)
    (δg : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (dynamicsSuperposition t₀ t_f 2 hf) (x, g) (δx, δg) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedStateCLM f x g t (δx t) + linearizedCompCLM f x g t (δg.rep t (x t)) := by
  rw [fderiv_dynamicsSuperposition_two]
  exact coeFn_dynamicsSuperpositionFDeriv (by decide) hf x g δx δg

/-- Bounded-ball Lipschitz continuity of the Fréchet derivative of
`dynamicsSuperposition t₀ t_f 2 hf` on `Metric.closedBall 0 R` for every `R > 0`. -/
theorem exists_lipschitzOnWith_fderiv_dynamicsSuperposition_two
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ (dynamicsSuperposition t₀ t_f 2 hf))
      (Metric.closedBall (0 : StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2) R) := by
  rw [show fderiv ℝ (dynamicsSuperposition t₀ t_f 2 hf) =
      fun p : StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 ↦
        MeasureTheory.caratheodoryNemytskiiFDeriv (volume.restrict (Ioo t₀ t_f)) (by decide)
          hf.isCaratheodoryC1LocLip p.1 p.2 from
    funext fun p ↦ fderiv_dynamicsSuperposition_two hf p.1 p.2]
  exact MeasureTheory.exists_lipschitzOnWith_caratheodoryNemytskiiFDeriv (by decide)
    hf.isCaratheodoryC1LocLip hR

/-- **Local Lipschitz continuity of the Fréchet derivative of $\mathbf{F}_2$.** -/
theorem locallyLipschitz_fderiv_dynamicsSuperposition_two
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    LocallyLipschitz (fderiv ℝ (dynamicsSuperposition t₀ t_f 2 hf)) := by
  rw [show fderiv ℝ (dynamicsSuperposition t₀ t_f 2 hf) =
      fun p : StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 ↦
        MeasureTheory.caratheodoryNemytskiiFDeriv (volume.restrict (Ioo t₀ t_f)) (by decide)
          hf.isCaratheodoryC1LocLip p.1 p.2 from
    funext fun p ↦ fderiv_dynamicsSuperposition_two hf p.1 p.2]
  exact MeasureTheory.locallyLipschitz_caratheodoryNemytskiiFDeriv (by decide)
    hf.isCaratheodoryC1LocLip

end GlobalDynamicsDifferentiability

/-! ### 5. Running-cost Lagrangian superposition $\mathbf{L}_2$ and Euclidean gradients -/

section GradX

variable {ι κ : Type*} [Fintype ι]

/-- Partial Euclidean gradient $\nabla_x l(t, x, y) \in \mathbb{R}^\iota$ dual to
`fderiv ℝ (fun u ↦ l t u y) x`. -/
noncomputable def gradX (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (fderiv ℝ (fun u ↦ l t u y) x)

theorem gradX_def (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    gradX l t x y =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (fderiv ℝ (fun u ↦ l t u y) x) := rfl

@[simp, grind =]
theorem inner_gradX_left (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x δx : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪gradX l t x y, δx⟫_ℝ = fderiv ℝ (fun u ↦ l t u y) x δx :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =]
theorem inner_gradX_right (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x δx : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪δx, gradX l t x y⟫_ℝ = fderiv ℝ (fun u ↦ l t u y) x δx := by
  rw [real_inner_comm, inner_gradX_left]

@[simp]
theorem norm_gradX (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ‖gradX l t x y‖ = ‖fderiv ℝ (fun u ↦ l t u y) x‖ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map _

end GradX

section GradG

variable {ι κ : Type*} [Fintype κ]

/-- Partial Euclidean gradient $\nabla_g l(t, x, y) \in \mathbb{R}^\kappa$ dual to
`fderiv ℝ (fun v ↦ l t x v) y`. -/
noncomputable def gradG (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).symm (fderiv ℝ (fun v ↦ l t x v) y)

theorem gradG_def (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    gradG l t x y =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).symm (fderiv ℝ (fun v ↦ l t x v) y) := rfl

@[simp, grind =]
theorem inner_gradG_left (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (y δy : EuclideanSpace ℝ κ) :
    ⟪gradG l t x y, δy⟫_ℝ = fderiv ℝ (fun v ↦ l t x v) y δy :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =]
theorem inner_gradG_right (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (y δy : EuclideanSpace ℝ κ) :
    ⟪δy, gradG l t x y⟫_ℝ = fderiv ℝ (fun v ↦ l t x v) y δy := by
  rw [real_inner_comm, inner_gradG_left]

@[simp]
theorem norm_gradG (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ‖gradG l t x y‖ = ‖fderiv ℝ (fun v ↦ l t x v) y‖ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).symm.norm_map _

end GradG

section LagrangianSuperposition

variable {t₀ t_f : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Running-cost (Lagrangian) Nemytskii superposition operator
`StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ k → Lp ℝ ⊤ (volume.restrict (Ioo t₀ t_f))`
sending `(x, g)` to the $L^\infty$ equivalence class of `t ↦ l t (x t) (g.rep t (x t))`. -/
noncomputable def lagrangianSuperposition (t₀ t_f : ℝ) (k : ℕ)
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) :
    StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ k →
      MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ioo t₀ t_f)) :=
  MeasureTheory.caratheodoryNemytskiiLp (volume.restrict (Ioo t₀ t_f)) k
    hl.isCaratheodoryC1LocLip

theorem lagrangianSuperposition_def (t₀ t_f : ℝ) (k : ℕ)
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) :
    lagrangianSuperposition t₀ t_f k hl =
      MeasureTheory.caratheodoryNemytskiiLp (volume.restrict (Ioo t₀ t_f)) k
        hl.isCaratheodoryC1LocLip := rfl

/-- Almost-everywhere evaluation of `lagrangianSuperposition t₀ t_f k hl (x, g)` on `Ioo t₀ t_f`. -/
theorem coeFn_lagrangianSuperposition {k : ℕ}
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    lagrangianSuperposition t₀ t_f k hl (x, g) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ l t (x t) (g.rep t (x t)) :=
  MeasureTheory.coeFn_caratheodoryNemytskiiLp hl.isCaratheodoryC1LocLip x g

/-- Compatibility of `lagrangianSuperposition` with `MeasureTheory.CaratheodoryCk.castLE`. -/
@[simp, grind =]
theorem lagrangianSuperposition_castLE {k m : ℕ} (hkm : k ≤ m)
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ m) :
    lagrangianSuperposition t₀ t_f k hl (x, MeasureTheory.CaratheodoryCk.castLE hkm g) =
      lagrangianSuperposition t₀ t_f m hl (x, g) :=
  MeasureTheory.caratheodoryNemytskiiLp_castLE hkm hl.isCaratheodoryC1LocLip x g

/-- Essential boundedness and strong measurability (`MemLp · ⊤`) of
`t ↦ gradX l t (x t) (g.rep t (x t))` along `(x, g)`. -/
theorem memLp_gradX_comp {k : ℕ} {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    MemLp (fun t ↦ gradX l t (x t) (g.rep t (x t))) ⊤ (volume.restrict (Ioo t₀ t_f)) := by
  have hm_clm : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun u ↦ l t u (g.rep t (x t))) (x t))
      (volume.restrict (Ioo t₀ t_f)) :=
    aestronglyMeasurable_clm_of_apply fun v ↦
      hl.isCaratheodoryC1LocLip.aestronglyMeasurable_fderiv_fst_comp (Lp.aestronglyMeasurable x)
        (MeasureTheory.CaratheodoryCk.memLp_rep_comp x g).aestronglyMeasurable
        (aestronglyMeasurable_const (b := v))
  obtain ⟨Rl, _, hRl⟩ := exists_ae_norm_fderiv_comp_le hl.isCaratheodoryC1LocLip x g
  exact memLp_top_of_bound
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp_aestronglyMeasurable
      hm_clm) Rl (hRl.mono fun t ht ↦ by rw [norm_gradX]; exact ht.1)

/-- Essential boundedness and strong measurability (`MemLp · ⊤`) of
`t ↦ gradG l t (x t) (g.rep t (x t))` along `(x, g)`. -/
theorem memLp_gradG_comp {k : ℕ} {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    MemLp (fun t ↦ gradG l t (x t) (g.rep t (x t))) ⊤ (volume.restrict (Ioo t₀ t_f)) := by
  have hm_clm : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun v ↦ l t (x t) v) (g.rep t (x t)))
      (volume.restrict (Ioo t₀ t_f)) :=
    aestronglyMeasurable_clm_of_apply fun w ↦
      hl.isCaratheodoryC1LocLip.aestronglyMeasurable_fderiv_snd_comp (Lp.aestronglyMeasurable x)
        (MeasureTheory.CaratheodoryCk.memLp_rep_comp x g).aestronglyMeasurable
        (aestronglyMeasurable_const (b := w))
  obtain ⟨Rl, _, hRl⟩ := exists_ae_norm_fderiv_comp_le hl.isCaratheodoryC1LocLip x g
  exact memLp_top_of_bound
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).symm.continuous.comp_aestronglyMeasurable
      hm_clm) Rl (hRl.mono fun t ht ↦ by rw [norm_gradG]; exact ht.2)

/-- Essential boundedness and strong measurability (`MemLp · ⊤`) of the combined adjoint gradient
source `t ↦ gradX l t (x t) (g.rep t (x t)) + (fderiv ℝ (g.rep t) (x t)).adjoint
(gradG l t (x t) (g.rep t (x t)))` when `1 ≤ k`. -/
theorem memLp_gradX_add_adjoint_gradG_comp {k : ℕ} (hk : 1 ≤ k)
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ k) :
    MemLp (fun t ↦ gradX l t (x t) (g.rep t (x t)) +
      (fderiv ℝ (g.rep t) (x t)).adjoint (gradG l t (x t) (g.rep t (x t)))) ⊤
      (volume.restrict (Ioo t₀ t_f)) := by
  refine (memLp_gradX_comp hl x g).add ?_
  have hgx_m : AEStronglyMeasurable (fun t ↦ fderiv ℝ (g.rep t) (x t))
      (volume.restrict (Ioo t₀ t_f)) :=
    aestronglyMeasurable_clm_of_apply fun v ↦ by
      simpa only [iteratedFDeriv_one_apply] using
        MeasureTheory.CaratheodoryCk.aestronglyMeasurable_iteratedFDeriv_rep_apply hk g x
          (Lp.aestronglyMeasurable x) (fun _ _ ↦ v) (fun _ ↦ aestronglyMeasurable_const (b := v))
  have hadj_m : AEStronglyMeasurable
      (fun t ↦ (fderiv ℝ (g.rep t) (x t)).adjoint (gradG l t (x t) (g.rep t (x t))))
      (volume.restrict (Ioo t₀ t_f)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hgx_m).prodMk
        (memLp_gradG_comp hl x g).aestronglyMeasurable)
  refine MemLp.of_le_mul (memLp_gradG_comp hl x g) hadj_m (c := ‖g‖) ?_
  filter_upwards [MeasureTheory.CaratheodoryCk.ae_norm_fderiv_rep_le hk g] with t hbd
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right (hbd (x t)) (norm_nonneg _)

/-- **Global continuous Fréchet differentiability of $\mathbf{L}_2$.**
Under `HasLagrangianC1Assumptions t₀ t_f l`, `lagrangianSuperposition t₀ t_f 2 hl` is
`ContDiff ℝ 1` on `StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2`. -/
theorem contDiff_one_lagrangianSuperposition_two
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) :
    ContDiff ℝ 1 (lagrangianSuperposition t₀ t_f 2 hl) :=
  MeasureTheory.contDiff_one_caratheodoryNemytskiiLp (by decide) hl.isCaratheodoryC1LocLip

/-- Unconditional `HasFDerivAt` for `lagrangianSuperposition t₀ t_f 2 hl` at `(x, g)`. -/
theorem hasFDerivAt_lagrangianSuperposition_two
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (lagrangianSuperposition t₀ t_f 2 hl)
      (MeasureTheory.caratheodoryNemytskiiFDeriv (volume.restrict (Ioo t₀ t_f)) (by decide)
        hl.isCaratheodoryC1LocLip x g) (x, g) :=
  MeasureTheory.hasFDerivAt_caratheodoryNemytskiiLp (by decide) hl.isCaratheodoryC1LocLip x g

/-- Local Lipschitz continuity of `fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl)`. -/
theorem locallyLipschitz_fderiv_lagrangianSuperposition_two
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) :
    LocallyLipschitz (fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl)) := by
  rw [show fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl) =
      fun p : StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 ↦
        MeasureTheory.caratheodoryNemytskiiFDeriv (volume.restrict (Ioo t₀ t_f)) (by decide)
          hl.isCaratheodoryC1LocLip p.1 p.2 from
    funext fun p ↦ (hasFDerivAt_lagrangianSuperposition_two hl p.1 p.2).fderiv]
  exact MeasureTheory.locallyLipschitz_caratheodoryNemytskiiFDeriv (by decide)
    hl.isCaratheodoryC1LocLip

/-- **Euclidean gradient-adjoint Fréchet derivative formula for $\mathbf{L}_2$.**
Almost everywhere on `Ioo t₀ t_f`, the derivative
`fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl) (x, g) (δx, δg)` evaluates to
`⟪∇_x l + g_x^* ∇_g l, δx(t)⟫_ℝ + ⟪∇_g l, δg(t, x(t))⟫_ℝ`. -/
theorem fderiv_lagrangianSuperposition_two_ae
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x : StateLpTop t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) (δx : StateLpTop t₀ t_f ι)
    (δg : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl) (x, g) (δx, δg)
      =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦
        ⟪gradX l t (x t) (g.rep t (x t)) +
            (fderiv ℝ (g.rep t) (x t)).adjoint (gradG l t (x t) (g.rep t (x t))),
          δx t⟫_ℝ +
        ⟪gradG l t (x t) (g.rep t (x t)), δg.rep t (x t)⟫_ℝ := by
  rw [(hasFDerivAt_lagrangianSuperposition_two hl x g).fderiv]
  filter_upwards [MeasureTheory.coeFn_caratheodoryNemytskiiFDeriv (by decide)
    hl.isCaratheodoryC1LocLip x g δx δg] with t ht
  rw [ht, inner_add_left, inner_gradX_left, ContinuousLinearMap.adjoint_inner_left,
    inner_gradG_left, inner_gradG_left]

end LagrangianSuperposition

/-! ### 6. Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 1` over `(0, 1)` -/

section Witnesses

local instance instIsFiniteMeasureNemytskiiUnitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma ae_neBot_unitInterval : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
  ae_neBot.mpr fun h0 ↦ by
    have hm : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).ne' hm

/-- Isometric coordinate embedding `y ↦ (y 0, 0)` from `EuclideanSpace ℝ (Fin 1)` into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def embedFin1ToFin2CLM :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then EuclideanSpace.proj 0 else 0)

theorem embedFin1ToFin2CLM_def :
    embedFin1ToFin2CLM = (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then EuclideanSpace.proj 0 else 0) := rfl

private lemma norm_embedFin1ToFin2CLM_apply (y : EuclideanSpace ℝ (Fin 1)) :
    ‖embedFin1ToFin2CLM y‖ = ‖y‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_one]
  simp [embedFin1ToFin2CLM]

private lemma opNorm_embedFin1ToFin2CLM_le : ‖embedFin1ToFin2CLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul, norm_embedFin1ToFin2CLM_apply]

/-- Coupled dynamics `(t, _x, y) ↦ (y 0, 0)` embedding `EuclideanSpace ℝ (Fin 1)` into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def embedPassDynamics :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ y ↦ embedFin1ToFin2CLM y

theorem embedPassDynamics_def :
    embedPassDynamics = fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2))
      (y : EuclideanSpace ℝ (Fin 1)) ↦ embedFin1ToFin2CLM y := rfl

@[simp, grind =]
theorem embedPassDynamics_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) :
    embedPassDynamics t x y = embedFin1ToFin2CLM y := rfl

/-- Positive `[Nontrivial]` witness: `embedPassDynamics` satisfies `HasDynamicsC1Assumptions 0 1` on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasDynamicsC1Assumptions_embedPassDynamics :
    HasDynamicsC1Assumptions 0 1 embedPassDynamics := by
  have hfx : ∀ t x y, fderiv ℝ (fun u ↦ embedPassDynamics t u y) x = 0 :=
    fun _ x _ ↦ (hasFDerivAt_const (𝕜 := ℝ) _ x).fderiv
  have hfy : ∀ t x y, fderiv ℝ (fun v ↦ embedPassDynamics t x v) y = embedFin1ToFin2CLM :=
    fun _ _ _ ↦ embedFin1ToFin2CLM.hasFDerivAt.fderiv
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 1,
      ⟨ae_of_all _ fun _ ↦ embedFin1ToFin2CLM.continuous.comp continuous_snd,
        fun _ _ ↦ aestronglyMeasurable_const, memLp_const 1, ae_of_all _ fun _ _ y ↦ by
          rw [embedPassDynamics_apply, norm_embedFin1ToFin2CLM_apply, one_mul]; linarith⟩,
      ⟨memLp_const 1, ae_of_all _ fun _ x₁ x₂ y₁ y₂ ↦ by
        rw [embedPassDynamics_apply, embedPassDynamics_apply, ← map_sub,
          norm_embedFin1ToFin2CLM_apply, one_mul]
        exact le_add_of_nonneg_left (norm_nonneg (x₁ - x₂))⟩,
      memLp_top_const 1⟩,
    ⟨⟨ae_of_all _ fun _ ↦ embedFin1ToFin2CLM.contDiff.comp contDiff_snd,
      fun _ _ ↦ aestronglyMeasurable_const⟩,
    ⟨1, zero_lt_one, ae_of_all _ fun _ ↦ by
      rw [hfx, hfy]; exact ⟨by simp, opNorm_embedFin1ToFin2CLM_le⟩⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, ae_of_all _ fun _ _ _ _ _ _ _ _ _ ↦ by
      rw [hfx, hfx, hfy, hfy]
      simp only [sub_self, norm_zero, add_zero, one_mul]
      positivity⟩⟩⟩

/-- Separation witness: `unboundedStateDynamics` satisfies `HasC1LocLipPartials 0 1` on
`EuclideanSpace ℝ (Fin 2)`, yet refutes `HasDynamicsC1Assumptions 0 1`. -/
theorem not_hasDynamicsC1Assumptions_unboundedStateDynamics :
    HasC1LocLipPartials (ι := Fin 2) (κ := Fin 2) 0 1 unboundedStateDynamics ∧
      ¬ HasDynamicsC1Assumptions (ι := Fin 2) (κ := Fin 2) 0 1 unboundedStateDynamics := by
  have hfx : ∀ t x y, fderiv ℝ (fun u ↦ unboundedStateDynamics t u y) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun _ x _ ↦ (hasFDerivAt_id (𝕜 := ℝ) x).fderiv
  have hfy : ∀ t x y, fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2) ↦ unboundedStateDynamics t x v) y =
      0 := fun _ _ y ↦ (hasFDerivAt_const (𝕜 := ℝ) _ y).fderiv
  refine ⟨⟨⟨ae_of_all _ fun _ ↦ contDiff_fst, fun _ _ ↦ aestronglyMeasurable_const⟩,
    ⟨1, zero_lt_one, ae_of_all _ fun _ ↦ by
      rw [hfx, hfy]; exact ⟨ContinuousLinearMap.norm_id_le, by simp⟩⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, ae_of_all _ fun _ _ _ _ _ _ _ _ _ ↦ by
      rw [hfx, hfx, hfy, hfy]
      simp only [sub_self, norm_zero, add_zero, one_mul]
      positivity⟩⟩,
    fun h ↦ not_hasDynamicsIVPAssumptions_unboundedStateDynamics.2 h.ivpAssumptions⟩

/-- Concrete non-zero Fréchet derivative witness for `dynamicsSuperposition 0 1 2` on
`StateLpTop 0 1 (Fin 2) × ComponentSpace 0 1 (Fin 2) (Fin 1) 2`. -/
theorem fderiv_ne_zero_dynamicsSuperposition_witness :
    let hf := hasDynamicsC1Assumptions_embedPassDynamics
    ContDiff ℝ 1 (dynamicsSuperposition 0 1 2 hf) ∧
      ∃ (x δx : StateLpTop 0 1 (Fin 2)) (g δg : ComponentSpace 0 1 (Fin 2) (Fin 1) 2),
        fderiv ℝ (dynamicsSuperposition 0 1 2 hf) (x, g) (δx, δg) ≠ 0 := by
  let hf := hasDynamicsC1Assumptions_embedPassDynamics
  refine ⟨contDiff_one_dynamicsSuperposition_two hf, ?_⟩
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let hpre_u₁ :=
    MeasureTheory.isPreCaratheodoryCk_const (E := EuclideanSpace ℝ (Fin 2)) μ₀ 2 u₁
  let δg : ComponentSpace 0 1 (Fin 2) (Fin 1) 2 :=
    MeasureTheory.CaratheodoryCk.mkOfPre (fun _ _ ↦ u₁) hpre_u₁
  refine ⟨0, 0, 0, δg, fun hzero ↦ ?_⟩
  have hne := ae_neBot_unitInterval
  have hae : ∀ᵐ _ : ℝ ∂μ₀, (1 : ℝ) = 0 := by
    rw [fderiv_dynamicsSuperposition_two hf 0 0] at hzero
    filter_upwards [coeFn_dynamicsSuperpositionFDeriv_inr (by decide) hf 0 0 δg,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) ⊤ μ₀,
      MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae _ hpre_u₁] with t hFD h0 hδg
    have hlhs : (dynamicsSuperpositionFDeriv 0 1 (by decide) hf 0 0 (0, δg)) t 0 = 0 := by
      rw [hzero, h0, Pi.zero_apply, PiLp.zero_apply]
    have hfy0 : fderiv ℝ (fun v ↦ embedPassDynamics t ((0 : StateLpTop 0 1 (Fin 2)) t) v)
        ((0 : ComponentSpace 0 1 (Fin 2) (Fin 1) 2).rep t ((0 : StateLpTop 0 1 (Fin 2)) t)) =
        embedFin1ToFin2CLM := embedFin1ToFin2CLM.hasFDerivAt.fderiv
    rw [hFD, linearizedCompCLM_apply, hfy0, hδg ((0 : StateLpTop 0 1 (Fin 2)) t)] at hlhs
    simp [embedFin1ToFin2CLM, u₁] at hlhs
  exact one_ne_zero hae.exists.choose_spec

/-- Concrete `[Nontrivial]` witness for `HasLagrangianC1Assumptions` (quadratic tracking
Lagrangian `(x 0 - 1) ^ 2`) with non-zero Fréchet derivative on `(0, 1)`, paired with a negative
witness refuting `HasLagrangianC1Assumptions`. -/
theorem fderiv_ne_zero_lagrangianSuperposition_witness :
    let l : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x _ ↦ (EuclideanSpace.proj 0 x - 1) ^ 2
    let hl : HasLagrangianC1Assumptions 0 1 l :=
      hasLagrangianC1Assumptions_quadraticTracking (EuclideanSpace.proj 0) (memLp_top_const 1)
    ContDiff ℝ 1 (lagrangianSuperposition 0 1 2 hl) ∧
      (∃ (x δx : StateLpTop 0 1 (Fin 2)) (g δg : ComponentSpace 0 1 (Fin 2) (Fin 1) 2),
        fderiv ℝ (lagrangianSuperposition 0 1 2 hl) (x, g) (δx, δg) ≠ 0) ∧
      (∃ l_bad : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ,
        ¬ HasLagrangianC1Assumptions 0 1 l_bad) := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let l : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ x _ ↦ (p₀ x - 1) ^ 2
  let hl : HasLagrangianC1Assumptions 0 1 l :=
    hasLagrangianC1Assumptions_quadraticTracking p₀ (memLp_top_const 1)
  refine ⟨contDiff_one_lagrangianSuperposition_two hl, ?_,
    ⟨fun t _ _ ↦ MeasureTheory.invTimeKernelWitness t 0 0, fun hbad ↦
      MeasureTheory.not_isCaratheodoryC1LocLip_invTimeKernelWitness
        ⟨hbad.memLp_top_zero_zero, ae_of_all _ fun _ ↦ contDiff_const,
          fun _ _ ↦ hbad.c1LocLipPartials.aestronglyMeasurable 0 0,
          ⟨0, ae_of_all _ fun _ ↦ by simp [fderiv_const_apply]⟩,
          fun _ _ ↦ ⟨0, ae_of_all _ fun _ _ _ _ _ _ _ _ _ ↦ by simp [fderiv_const_apply]⟩⟩⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let δx : StateLpTop 0 1 (Fin 2) := (memLp_top_const e₀).toLp (fun _ ↦ e₀)
  refine ⟨0, δx, 0, 0, fun hzero ↦ ?_⟩
  have hne := ae_neBot_unitInterval
  have hae : ∀ᵐ _ : ℝ ∂μ₀, (-2 : ℝ) = 0 := by
    filter_upwards [fderiv_lagrangianSuperposition_two_ae hl 0 0 δx 0,
      Lp.coeFn_zero ℝ ⊤ μ₀, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) ⊤ μ₀,
      MeasureTheory.CaratheodoryCk.rep_zero_ae
        (μ := μ₀) (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 1)) (k := 2),
      (memLp_top_const e₀).coeFn_toLp (μ := μ₀)] with t hFD h0R h0x hg0 hδx
    have hlhs : (fderiv ℝ (lagrangianSuperposition 0 1 2 hl) (0, 0) (δx, 0)) t = 0 := by
      rw [hzero, h0R, Pi.zero_apply]
    have hg_fn : (0 : ComponentSpace 0 1 (Fin 2) (Fin 1) 2).rep t =
        (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) := funext hg0
    have hdx_val : fderiv ℝ (fun u ↦ l t u 0) 0 e₀ = -2 := by
      have hd : HasFDerivAt (fun u ↦ p₀ u - (1 : ℝ)) p₀ 0 := p₀.hasFDerivAt.sub_const 1
      have hmul : HasFDerivAt (fun u ↦ (p₀ u - (1 : ℝ)) ^ 2)
          ((p₀ 0 - 1) • p₀ + (p₀ 0 - 1) • p₀) 0 :=
        (hd.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ sq (p₀ u - 1))
      change fderiv ℝ (fun u ↦ (p₀ u - (1 : ℝ)) ^ 2) 0 e₀ = -2
      rw [hmul.fderiv]; norm_num [p₀, e₀]
    rw [hFD, h0x, Pi.zero_apply, hg_fn, Pi.zero_apply, hδx] at hlhs
    simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left, fderiv_zero, Pi.zero_apply,
      zero_apply, inner_zero_right, add_zero, inner_gradX_left, hdx_val] at hlhs
    exact hlhs
  exact (by norm_num : (-2 : ℝ) ≠ 0) hae.exists.choose_spec

/-- Positive and negative `[Nontrivial]` witnesses for `HasLocLipPartialJacobian` on
`ComponentSpace 0 1 (Fin 2) (Fin 1) 1`: every smooth order-`2` component satisfies it, while the
oscillating order-`1` witness `(t, x) ↦ scaledFreqSinWitness t (x 0)` refutes it. -/
theorem exists_and_exists_not_hasLocLipPartialJacobian :
    (∃ g_pos : ComponentSpace 0 1 (Fin 2) (Fin 1) 1,
      g_pos ≠ 0 ∧ HasLocLipPartialJacobian g_pos) ∧
    (∃ g_neg : ComponentSpace 0 1 (Fin 2) (Fin 1) 1, ¬ HasLocLipPartialJacobian g_neg) := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hu₁ : ‖u₁‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; norm_num [u₁]
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num [e₀]
  have hpe_le : ‖p₀.smulRight u₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, hu₁, mul_one, one_mul, Real.norm_eq_abs]
      exact PiLp.norm_apply_le x 0
  let g₂ : ComponentSpace 0 1 (Fin 2) (Fin 1) 2 :=
    MeasureTheory.CaratheodoryCk.mkOfPre (fun _ _ ↦ u₁)
      (MeasureTheory.isPreCaratheodoryCk_const μ₀ 2 u₁)
  have hg₂_ne : MeasureTheory.CaratheodoryCk.castLE (by decide : 1 ≤ 2) g₂ ≠ 0 := by
    rw [MeasureTheory.CaratheodoryCk.castLE_mkOfPre, ne_eq,
      MeasureTheory.CaratheodoryCk.mkOfPre_eq_zero_iff]
    intro hae
    have hne := ae_neBot_unitInterval
    have hu0 : u₁ 0 = 0 := congrArg (fun v ↦ v 0) (hae.exists.choose_spec 0)
    simp [u₁] at hu0
  refine ⟨⟨_, hg₂_ne, hasLocLipPartialJacobian_castLE (by decide) g₂⟩, ?_⟩
  let h_osc : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun t x ↦ MeasureTheory.scaledFreqSinWitness t (p₀ x) • u₁
  have h1d := MeasureTheory.isPreCaratheodoryCk_one_and_not_two_scaledFreqSinWitness.1
  have hfderiv_osc : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (h_osc t) x = Real.cos (p₀ x / t) • p₀.smulRight u₁ := fun {t} ht x ↦ by
    have hd : HasDerivAt (MeasureTheory.scaledFreqSinWitness t) (Real.cos (p₀ x / t)) (p₀ x) := by
      rw [show MeasureTheory.scaledFreqSinWitness t = fun s : ℝ ↦ t * Real.sin (s / t) by
        ext s; simp [MeasureTheory.scaledFreqSinWitness_def, ht]]
      have hmul := (((hasDerivAt_id (p₀ x)).div_const t).sin).const_mul t
      simpa only [id_eq, show t * (Real.cos (p₀ x / t) * (1 / t)) = Real.cos (p₀ x / t) by
        field_simp [ht.1.ne']] using hmul
    exact (((hd.comp_hasFDerivAt x p₀.hasFDerivAt).smul_const u₁).congr_fderiv
      (by ext v; simp [mul_smul])).fderiv
  have hpre_osc : MeasureTheory.IsPreCaratheodoryCk μ₀ 1 h_osc := by
    refine ⟨h1d.ae_contDiff.mono fun t hc ↦ (hc.comp p₀.contDiff).smul contDiff_const,
      fun x ↦ (h1d.aestronglyMeasurable (p₀ x)).smul_const u₁, fun n hn ↦ ?_⟩
    refine (essSup_le_of_ae_le 1 ?_).trans_lt ENNReal.one_lt_top
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine iSup_le fun x ↦ ?_
    rw [← ofReal_norm]
    interval_cases n
    · rw [norm_iteratedFDeriv_zero]
      simp only [h_osc, MeasureTheory.scaledFreqSinWitness_def, ht, ↓reduceIte, norm_smul, hu₁,
        mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        ht.1.le).trans (by linarith [ht.2]))).trans_eq ENNReal.ofReal_one
    · rw [norm_iteratedFDeriv_one, hfderiv_osc ht x, norm_smul, Real.norm_eq_abs]
      exact (ENNReal.ofReal_le_ofReal ((mul_le_mul (Real.abs_cos_le_one _) hpe_le
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans_eq ENNReal.ofReal_one
  refine ⟨MeasureTheory.CaratheodoryCk.mkOfPre h_osc hpre_osc, fun hlip ↦ ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨L, hL⟩ := hlip Real.pi hpi
  have hLpi_pos : 0 < (max L 0 + 1) * Real.pi := mul_pos (by positivity) hpi
  let δ : ℝ := min (1 / 2) (1 / ((max L 0 + 1) * Real.pi))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr hLpi_pos)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hae_osc_lip : ∀ᵐ t ∂μ₀, ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Real.pi,
      ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Real.pi,
        ‖fderiv ℝ (h_osc t) x₁ - fderiv ℝ (h_osc t) x₂‖ ≤ L * ‖x₁ - x₂‖ := by
    filter_upwards [MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae h_osc hpre_osc, hL] with
      t hrep ht x₁ hx₁ x₂ hx₂
    rw [← funext hrep]; exact ht x₁ hx₁ x₂ hx₂
  have hsub : Ioo (0 : ℝ) δ ⊆ {t : ℝ |
      ¬ ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Real.pi,
        ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Real.pi,
          ‖fderiv ℝ (h_osc t) x₁ - fderiv ℝ (h_osc t) x₂‖ ≤ L * ‖x₁ - x₂‖} := by
    intro t ht hbd
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hδ_lt1⟩
    have hpit_nonneg : 0 ≤ Real.pi * t := mul_nonneg hpi.le ht.1.le
    have hx_ball : (Real.pi * t) • e₀ ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Real.pi := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg hpit_nonneg]
      exact (mul_le_mul_of_nonneg_left ht_mem.2.le hpi.le).trans_eq (mul_one Real.pi)
    have h0_ball : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 Real.pi :=
      Metric.mem_closedBall_self hpi.le
    have hval := hbd ((Real.pi * t) • e₀) hx_ball 0 h0_ball
    rw [hfderiv_osc ht_mem ((Real.pi * t) • e₀), hfderiv_osc ht_mem 0, sub_zero] at hval
    have hp_val : p₀ ((Real.pi * t) • e₀) = Real.pi * t := by simp [p₀, e₀]
    rw [hp_val, mul_div_cancel_right₀ Real.pi ht.1.ne', Real.cos_pi, map_zero, zero_div,
      Real.cos_zero, ← sub_smul] at hval
    have hlow : 2 ≤ ‖((-1 : ℝ) - 1) • p₀.smulRight u₁‖ := by
      have h_app := ((-1 - 1 : ℝ) • p₀.smulRight u₁).le_opNorm e₀
      rw [he₀, mul_one] at h_app
      refine le_trans ?_ h_app
      rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
        norm_smul, norm_smul, hu₁, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      norm_num [p₀, e₀]
    have hup : L * ‖(Real.pi * t) • e₀‖ ≤ 1 := by
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hpit_nonneg]
      have ht_bd : t ≤ 1 / ((max L 0 + 1) * Real.pi) := ht.2.le.trans (min_le_right _ _)
      have hmul : (max L 0 + 1) * (Real.pi * t) ≤ 1 := by
        calc
          (max L 0 + 1) * (Real.pi * t) = ((max L 0 + 1) * Real.pi) * t := by ring
          _ ≤ ((max L 0 + 1) * Real.pi) * (1 / ((max L 0 + 1) * Real.pi)) :=
              mul_le_mul_of_nonneg_left ht_bd hLpi_pos.le
          _ = 1 := mul_one_div_cancel hLpi_pos.ne'
      have hL_le : L * (Real.pi * t) ≤ (max L 0 + 1) * (Real.pi * t) :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left L 0]) hpit_nonneg
      exact hL_le.trans hmul
    linarith
  have hnull : μ₀ (Ioo (0 : ℝ) δ) = 0 := measure_mono_null hsub (ae_iff.mp hae_osc_lip)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hδ_lt1.le), Real.volume_Ioo,
    sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr hδ_pos).ne' hnull

/-- Negative `[Nontrivial]` witness for `HasC1LocLipPartials`: the smooth linear-in-state kernel
`(t, x, _y) ↦ t⁻¹ * x 0` vanishes at `(0, 0)` and is $C^\infty$ in `(x, y)` for every `t`, yet
refutes `HasC1LocLipPartials 0 1` because its origin partial derivative `t⁻¹` is essentially
unbounded on `(0, 1)`. -/
theorem not_hasC1LocLipPartials_invTimeLinear :
    ¬ HasC1LocLipPartials (ι := Fin 2) (κ := Fin 1) 0 1
        (fun t x _ ↦ t⁻¹ * EuclideanSpace.proj 0 x) := by
  intro hc
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num [e₀]
  obtain ⟨K, hK_pos, hK⟩ := hc.exists_pos_ae_norm_fderiv_zero_le
  let δ : ℝ := min (1 / 2) ((K + 1)⁻¹)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (inv_pos.mpr (by positivity))
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsub : Ioo (0 : ℝ) δ ⊆ {t : ℝ |
      ¬ (‖fderiv ℝ (fun x ↦ t⁻¹ * p₀ x) 0‖ ≤ K ∧
        ‖fderiv ℝ (fun (_ : EuclideanSpace ℝ (Fin 1)) ↦ t⁻¹ * p₀ 0) 0‖ ≤ K)} :=
    fun t ht ⟨hk, _⟩ ↦ by
    have hd : fderiv ℝ (fun x ↦ t⁻¹ * p₀ x) 0 = t⁻¹ • p₀ :=
      (t⁻¹ • p₀).hasFDerivAt.fderiv
    have ht_inv : K + 1 < t⁻¹ :=
      (lt_inv_comm₀ ht.1 (by positivity)).mp (ht.2.trans_le (min_le_right _ _))
    have happ := (t⁻¹ • p₀).le_opNorm e₀
    rw [he₀, mul_one, ← hd, hd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at happ
    have hp0e : p₀ e₀ = 1 := by simp [p₀, e₀]
    rw [hp0e, mul_one, Real.norm_of_nonneg (inv_pos.mpr ht.1).le] at happ
    rw [hd] at hk
    linarith
  have hnull : μ₀ (Ioo (0 : ℝ) δ) = 0 := measure_mono_null hsub (ae_iff.mp hK)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hδ_lt1.le), Real.volume_Ioo,
    sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr hδ_pos).ne' hnull

end Witnesses

end Papers.arxiv_2411_09655
