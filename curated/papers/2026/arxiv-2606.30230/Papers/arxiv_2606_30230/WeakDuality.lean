/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Floor van Maarschalkerwaart, Subhadip
   Mukherjee, Christoph Brune, Marcello Carioni, "A Distributionally Robust Framework for
   Learned Reconstructions in Inverse Problems", arXiv:2606.30230,
   https://arxiv.org/abs/2606.30230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30230.Defs
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod

/-!
# Weak Duality and Dual Functional Foundations for Structured W-DRO

This module formalizes the dual feasible set $\Delta_{G,\ell,c}$, the dual objective
$J(\lambda, h)$ and dual value $J$, weak duality (`prop:weakduality`), and the convex-analytic
preparatory lemmas from Section 3 (`Sections/Strong_duality.tex`,
lines 5–62) and Appendix B (`Sections/Duality_proof.tex`,
lines 10–212, 242–246) of Floor van Maarschalkerwaart, Subhadip Mukherjee, Christoph Brune, and
Marcello Carioni, *A Distributionally Robust Framework for Learned Reconstructions in Inverse
Problems* (`arXiv:2606.30230`).

## Main declarations

- **Dual feasible set, dual objective, and weak duality**:
  - `OptimalTransport.dualFeasibleSet`, `OptimalTransport.dualFeasibleSet_def`,
    `OptimalTransport.mem_dualFeasibleSet_iff`.
  - `OptimalTransport.structuredWdroDualObj`, `OptimalTransport.structuredWdroDualObj_def`,
    `OptimalTransport.le_structuredWdroDualObj`, `OptimalTransport.structuredWdroDualObj_le`.
  - `OptimalTransport.structuredWdroDualObjEReal`,
    `OptimalTransport.structuredWdroDualObjEReal_def`,
    `OptimalTransport.le_structuredWdroDualObjEReal`,
    `OptimalTransport.structuredWdroDualObjEReal_le`,
    `OptimalTransport.structuredWdroDualObjEReal_eq_coe_structuredWdroDualObj`.
  - `OptimalTransport.structuredWdroDualReal`, `OptimalTransport.structuredWdroDualReal_def`,
    `OptimalTransport.structuredWdroDualReal_le`, `OptimalTransport.le_structuredWdroDualReal`.
  - `OptimalTransport.structuredWdroDual`, `OptimalTransport.structuredWdroDual_def`,
    `OptimalTransport.structuredWdroDual_le`, `OptimalTransport.le_structuredWdroDual`,
    `OptimalTransport.bddBelow_structuredWdroDualObj_of_nonempty`,
    `OptimalTransport.structuredWdroDual_eq_coe_structuredWdroDualReal`.
  - `OptimalTransport.structuredWdroPrimal_le_structuredWdroDual`,
    `OptimalTransport.structuredWdroPrimalReal_le_structuredWdroDualReal`.
- **Dual domain $B$, decomposition set $D(g)$, convex functional $\Theta$, and conjugate bound**:
  - `OptimalTransport.strongDualityDomainB`, `OptimalTransport.strongDualityDomainB_def`,
    `OptimalTransport.mem_strongDualityDomainB_iff`,
    `OptimalTransport.convex_strongDualityDomainB`,
    `OptimalTransport.const_add_one_mem_interior_strongDualityDomainB`,
    `OptimalTransport.sSup_add_one_mem_interior_strongDualityDomainB`,
    `OptimalTransport.exists_mem_interior_strongDualityDomainB`.
  - `OptimalTransport.dualDecompSet`, `OptimalTransport.dualDecompSet_def`,
    `OptimalTransport.mem_dualDecompSet_iff`, `OptimalTransport.zero_mem_dualDecompSet`,
    `OptimalTransport.convexComb_mem_dualDecompSet`.
  - `OptimalTransport.dualValueTheta`, `OptimalTransport.dualValueTheta_def`,
    `OptimalTransport.bddBelow_dualObj_image_dualDecompSet`,
    `OptimalTransport.dualValueTheta_le`, `OptimalTransport.le_dualValueTheta`,
    `OptimalTransport.convexOn_structuredWdroDualObj`,
    `OptimalTransport.convexOn_dualValueTheta`, `OptimalTransport.convex_epigraph_dualValueTheta`.
  - `OptimalTransport.mem_dualFeasibleSet_of_mem_dualDecompSet`,
    `OptimalTransport.structuredWdroDualReal_le_dualValueTheta`,
    `OptimalTransport.structuredWdroDualReal_le_sInf_dualValueTheta`.
  - `OptimalTransport.iInf_coe_strongDual_apply_strongDualityDomainB_eq_bot`,
    `OptimalTransport.exists_continuous_nonneg_integral_neg_of_not_nonneg`,
    `OptimalTransport.iInf_coe_integral_signedMeasure_strongDualityDomainB_eq_bot`.

## Source correspondence

- `Sections/Strong_duality.tex` (`lines 5–62`):
  - Dual feasible set $\Delta_{G,\ell,c}$ (`lines 15–18`): `OptimalTransport.dualFeasibleSet`.
  - Weak duality Proposition `\label{prop:weakduality}` (`lines 42–62`):
    `OptimalTransport.structuredWdroPrimal_le_structuredWdroDual`,
    `OptimalTransport.structuredWdroPrimalReal_le_structuredWdroDualReal`.
- `Sections/Duality_proof.tex` (`lines 10–212`, `242–246`):
  - Dual objective $J(\lambda, h)$ and $J$ (`lines 10–14`):
    `OptimalTransport.structuredWdroDualObj`, `OptimalTransport.structuredWdroDualObjEReal`,
    `OptimalTransport.structuredWdroDualReal`, `OptimalTransport.structuredWdroDual`.
  - Set $B$ (`\label{eq:B}`, `lines 20–24`): `OptimalTransport.strongDualityDomainB`.
  - Decomposition set $D(g)$ and functional $\Theta$ (`lines 25–33`):
    `OptimalTransport.dualDecompSet`, `OptimalTransport.dualValueTheta`.
  - Convexity of $\Theta$ (`lines 36–73`): `OptimalTransport.convexOn_dualValueTheta`,
    `OptimalTransport.convex_epigraph_dualValueTheta`.
  - Non-empty interior of $B$ (`\label{lemma:fenchel-requirements}`, `lines 75–109`):
    `OptimalTransport.const_add_one_mem_interior_strongDualityDomainB`,
    `OptimalTransport.sSup_add_one_mem_interior_strongDualityDomainB`,
    `OptimalTransport.exists_mem_interior_strongDualityDomainB`.
  - Support-function divergence for non-positive functionals and signed measures
    (`\label{lemma:B-conjugate}`, `lines 198–212`):
    `OptimalTransport.iInf_coe_strongDual_apply_strongDualityDomainB_eq_bot`,
    `OptimalTransport.iInf_coe_integral_signedMeasure_strongDualityDomainB_eq_bot`.
  - Initial dual bound `\eqref{eq:initialest}` (`lines 242–246`):
    `OptimalTransport.mem_dualFeasibleSet_of_mem_dualDecompSet`,
    `OptimalTransport.structuredWdroDualReal_le_sInf_dualValueTheta`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_30230

namespace OptimalTransport

/-! ### Private integration helpers on compact spaces -/

section Helpers

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S]

private lemma fiber_integrable_of_continuous (π : Kernel S S) [IsMarkovKernel π]
    {f : S × S → ℝ} (hf : Continuous f) (s : S) :
    Integrable (fun r ↦ f (s, r)) (π s) :=
  (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace

private lemma outer_integrable_of_continuous (π : Kernel S S) [IsMarkovKernel π]
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {f : S × S → ℝ} (hf : Continuous f) :
    Integrable (fun s ↦ ∫ r, f (s, r) ∂(π s)) μ₀ := by
  have hf_meas : Measurable f := hf.measurable_prod_of_sigmaCompact_of_compact
  have hsm : StronglyMeasurable (fun s ↦ ∫ r, f (s, r) ∂(π s)) :=
    hf_meas.stronglyMeasurable.integral_kernel_prod_right'
  let fMap : C(S × S, ℝ) := ⟨f, hf⟩
  refine (integrable_const ‖fMap‖).mono' hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  calc ‖∫ r, f (s, r) ∂(π s)‖
    _ ≤ ∫ r, ‖f (s, r)‖ ∂(π s) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖fMap‖ ∂(π s) :=
      integral_mono (fiber_integrable_of_continuous π hf s).norm (integrable_const _)
        fun r ↦ fMap.norm_coe_le_norm (s, r)
    _ = ‖fMap‖ := by simp

private lemma kernel_double_integral_le_norm (π : Kernel S S) [IsMarkovKernel π]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (f : C(S × S, ℝ)) :
    ∫ s, ∫ r, f (s, r) ∂(π s) ∂μ₀ ≤ μ₀.real Set.univ * ‖f‖ := by
  calc ∫ s, ∫ r, f (s, r) ∂(π s) ∂μ₀
    _ ≤ ∫ _, ‖f‖ ∂μ₀ := by
      refine integral_mono (outer_integrable_of_continuous π f.continuous) (integrable_const _)
        fun s ↦ ?_
      calc ∫ r, f (s, r) ∂(π s)
        _ ≤ ∫ _, ‖f‖ ∂(π s) :=
          integral_mono (fiber_integrable_of_continuous π f.continuous s) (integrable_const _)
            fun r ↦ f.apply_le_norm (s, r)
        _ = ‖f‖ := by simp
    _ = μ₀.real Set.univ * ‖f‖ := by simp

private lemma bddAbove_kernel_double_integral (K : S → Set (ProbabilityMeasure S))
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (f : C(S × S, ℝ)) :
    BddAbove ((fun π : Kernel S S ↦ ∫ s, ∫ r, f (s, r) ∂(π s) ∂μ₀) ''
      {π | IsKernelInFamily K μ₀ π}) := by
  refine ⟨μ₀.real Set.univ * ‖f‖, ?_⟩
  rintro - ⟨π, hπ, rfl⟩
  have hmk : IsMarkovKernel π := hπ.isMarkovKernel
  exact kernel_double_integral_le_norm π μ₀ f

private lemma kernel_double_integral_add (π : Kernel S S) [IsMarkovKernel π]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {f g : S × S → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ s, ∫ r, (f (s, r) + g (s, r)) ∂(π s) ∂μ₀ =
      ∫ s, ∫ r, f (s, r) ∂(π s) ∂μ₀ + ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀ := by
  have h1 : (fun s ↦ ∫ r, (f (s, r) + g (s, r)) ∂(π s)) =
      fun s ↦ (∫ r, f (s, r) ∂(π s)) + (∫ r, g (s, r) ∂(π s)) := by
    ext s
    exact integral_add (fiber_integrable_of_continuous π hf s)
      (fiber_integrable_of_continuous π hg s)
  rw [h1]
  exact integral_add (outer_integrable_of_continuous π hf)
    (outer_integrable_of_continuous π hg)

private lemma kernel_double_integral_sub (π : Kernel S S) [IsMarkovKernel π]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {f g : S × S → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ s, ∫ r, (f (s, r) - g (s, r)) ∂(π s) ∂μ₀ =
      ∫ s, ∫ r, f (s, r) ∂(π s) ∂μ₀ - ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀ := by
  have h1 : (fun s ↦ ∫ r, (f (s, r) - g (s, r)) ∂(π s)) =
      fun s ↦ (∫ r, f (s, r) ∂(π s)) - (∫ r, g (s, r) ∂(π s)) := by
    ext s
    exact integral_sub (fiber_integrable_of_continuous π hf s)
      (fiber_integrable_of_continuous π hg s)
  rw [h1]
  exact integral_sub (outer_integrable_of_continuous π hf)
    (outer_integrable_of_continuous π hg)

omit [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S] in
private lemma kernel_double_integral_const_mul (π : Kernel S S)
    (μ₀ : Measure S) (a : ℝ) (f : S × S → ℝ) :
    ∫ s, ∫ r, (a * f (s, r)) ∂(π s) ∂μ₀ = a * ∫ s, ∫ r, f (s, r) ∂(π s) ∂μ₀ := by
  have h1 : (fun s ↦ ∫ r, (a * f (s, r)) ∂(π s)) =
      fun s ↦ a * (∫ r, f (s, r) ∂(π s)) := by
    ext s
    exact integral_const_mul a _
  rw [h1]
  exact integral_const_mul a _

private lemma kernel_double_integral_linearComb (π : Kernel S S) [IsMarkovKernel π]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (a b : ℝ) {f g : S × S → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ s, ∫ r, (a * f (s, r) + b * g (s, r)) ∂(π s) ∂μ₀ =
      a * ∫ s, ∫ r, f (s, r) ∂(π s) ∂μ₀ + b * ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀ := by
  rw [kernel_double_integral_add π μ₀ (f := fun p ↦ a * f p) (g := fun p ↦ b * g p)
      (continuous_const.mul hf) (continuous_const.mul hg),
    kernel_double_integral_const_mul, kernel_double_integral_const_mul]

private lemma kernel_double_integral_mono (π : Kernel S S) [IsMarkovKernel π]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {f g : S × S → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ p, f p ≤ g p) :
    ∫ s, ∫ r, f (s, r) ∂(π s) ∂μ₀ ≤ ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀ :=
  integral_mono (outer_integrable_of_continuous π hf) (outer_integrable_of_continuous π hg)
    fun s ↦ integral_mono (fiber_integrable_of_continuous π hf s)
      (fiber_integrable_of_continuous π hg s) fun r ↦ hle (s, r)

end Helpers

/-! ### Dual feasible set, dual objective, and weak duality -/

section DualAndWeakDuality

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The dual feasible set $\Delta_{G,\ell,c}$ in $\mathbb{R}_+ \times C(S \times S, \mathbb{R})$,
consisting of pairs $(\lambda, h)$ with $\lambda \ge 0$ satisfying
$\int_S \int_S (\ell(r) - \lambda c(s,r))\,d\pi_s(r)\,d\mu_0(s) \le
\int_S \int_S h(s,r)\,d\pi_s(r)\,d\mu_0(s)$ for every kernel $\pi$ in the admissible family
`OptimalTransport.IsKernelInFamily K μ₀`. -/
def dualFeasibleSet (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (μ₀ : Measure S)
    (loss : S → ℝ) : Set (ℝ × C(S × S, ℝ)) :=
  {p | 0 ≤ p.1 ∧ ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
    ∫ s, ∫ r, (loss r - p.1 * c (s, r)) ∂(π s) ∂μ₀ ≤
      ∫ s, ∫ r, p.2 (s, r) ∂(π s) ∂μ₀}

/-- Defining equality for `OptimalTransport.dualFeasibleSet`. -/
theorem dualFeasibleSet_def (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (μ₀ : Measure S)
    (loss : S → ℝ) :
    dualFeasibleSet K c μ₀ loss =
      {p | 0 ≤ p.1 ∧ ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
        ∫ s, ∫ r, (loss r - p.1 * c (s, r)) ∂(π s) ∂μ₀ ≤
          ∫ s, ∫ r, p.2 (s, r) ∂(π s) ∂μ₀} :=
  rfl

/-- Membership characterization for `OptimalTransport.dualFeasibleSet`. -/
@[simp]
theorem mem_dualFeasibleSet_iff {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ}
    {μ₀ : Measure S} {loss : S → ℝ} {p : ℝ × C(S × S, ℝ)} :
    p ∈ dualFeasibleSet K c μ₀ loss ↔
      0 ≤ p.1 ∧ ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
        ∫ s, ∫ r, (loss r - p.1 * c (s, r)) ∂(π s) ∂μ₀ ≤
          ∫ s, ∫ r, p.2 (s, r) ∂(π s) ∂μ₀ :=
  Iff.rfl

/-- A continuous loss always admits the dual feasible pair `(0, (s, r) ↦ loss r)`. -/
theorem zero_snd_mem_dualFeasibleSet (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ)
    (μ₀ : Measure S) {loss : S → ℝ} (hloss : Continuous loss) :
    ((0 : ℝ), ⟨fun p : S × S ↦ loss p.2, hloss.comp continuous_snd⟩) ∈
      dualFeasibleSet K c μ₀ loss := by
  refine ⟨le_rfl, fun π _ ↦ ?_⟩
  simp

/-- Real-valued dual objective $J(\lambda, h) := \lambda \varepsilon +
\sup_{\pi : S \to K_s} \int_S \int_S h(s,r)\,d\pi_s(r)\,d\mu_0(s)$. -/
def structuredWdroDualObj (K : S → Set (ProbabilityMeasure S)) (ε : ℝ) (μ₀ : Measure S)
    (lam : ℝ) (h : C(S × S, ℝ)) : ℝ :=
  lam * ε +
    sSup ((fun π : Kernel S S ↦ ∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀) ''
      {π | IsKernelInFamily K μ₀ π})

/-- Defining formula for `OptimalTransport.structuredWdroDualObj`. -/
theorem structuredWdroDualObj_def (K : S → Set (ProbabilityMeasure S)) (ε : ℝ) (μ₀ : Measure S)
    (lam : ℝ) (h : C(S × S, ℝ)) :
    structuredWdroDualObj K ε μ₀ lam h =
      lam * ε +
        sSup ((fun π : Kernel S S ↦ ∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀) ''
          {π | IsKernelInFamily K μ₀ π}) :=
  rfl

/-- Every admissible kernel in `OptimalTransport.IsKernelInFamily K μ₀` bounds
`OptimalTransport.structuredWdroDualObj` from below on compact spaces. -/
theorem le_structuredWdroDualObj [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} (ε : ℝ) {μ₀ : Measure S} [IsFiniteMeasure μ₀]
    (lam : ℝ) (h : C(S × S, ℝ)) {π : Kernel S S} (hπ : IsKernelInFamily K μ₀ π) :
    lam * ε + ∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ ≤ structuredWdroDualObj K ε μ₀ lam h := by
  rw [structuredWdroDualObj_def]
  exact add_le_add_right (le_csSup (bddAbove_kernel_double_integral K μ₀ h) ⟨π, hπ, rfl⟩) _

/-- Any uniform real upper bound over a nonempty family `OptimalTransport.IsKernelInFamily K μ₀`
bounds `OptimalTransport.structuredWdroDualObj` from above. -/
theorem structuredWdroDualObj_le {K : S → Set (ProbabilityMeasure S)} (ε : ℝ) {μ₀ : Measure S}
    (lam : ℝ) (h : C(S × S, ℝ)) (hne : {π : Kernel S S | IsKernelInFamily K μ₀ π}.Nonempty)
    {a : ℝ}
    (ha : ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
      lam * ε + ∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ ≤ a) :
    structuredWdroDualObj K ε μ₀ lam h ≤ a := by
  rw [structuredWdroDualObj_def, ← le_sub_iff_add_le']
  refine csSup_le (hne.image _) ?_
  rintro - ⟨π, hπ, rfl⟩
  exact le_sub_iff_add_le'.2 (ha π hπ)

/-- Extended-real-valued dual objective $J(\lambda, h) \in \overline{\mathbb{R}}$. -/
def structuredWdroDualObjEReal (K : S → Set (ProbabilityMeasure S)) (ε : ℝ) (μ₀ : Measure S)
    (lam : ℝ) (h : C(S × S, ℝ)) : EReal :=
  ((lam * ε : ℝ) : EReal) +
    ⨆ π ∈ {π : Kernel S S | IsKernelInFamily K μ₀ π},
      ((∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ : ℝ) : EReal)

/-- Defining formula for `OptimalTransport.structuredWdroDualObjEReal`. -/
theorem structuredWdroDualObjEReal_def (K : S → Set (ProbabilityMeasure S)) (ε : ℝ)
    (μ₀ : Measure S) (lam : ℝ) (h : C(S × S, ℝ)) :
    structuredWdroDualObjEReal K ε μ₀ lam h =
      ((lam * ε : ℝ) : EReal) +
        ⨆ π ∈ {π : Kernel S S | IsKernelInFamily K μ₀ π},
          ((∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ : ℝ) : EReal) :=
  rfl

/-- Every admissible kernel bounds `OptimalTransport.structuredWdroDualObjEReal` from below. -/
theorem le_structuredWdroDualObjEReal {K : S → Set (ProbabilityMeasure S)} (ε : ℝ)
    {μ₀ : Measure S} (lam : ℝ) (h : C(S × S, ℝ)) {π : Kernel S S}
    (hπ : IsKernelInFamily K μ₀ π) :
    ((lam * ε + ∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ : ℝ) : EReal) ≤
      structuredWdroDualObjEReal K ε μ₀ lam h := by
  rw [structuredWdroDualObjEReal_def, EReal.coe_add]
  refine add_le_add_right ?_ _
  exact le_iSup₂ (f := fun π _ ↦ ((∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ : ℝ) : EReal)) π hπ

/-- Any uniform extended-real upper bound over `OptimalTransport.IsKernelInFamily K μ₀` bounds
`OptimalTransport.structuredWdroDualObjEReal` from above. -/
theorem structuredWdroDualObjEReal_le {K : S → Set (ProbabilityMeasure S)} (ε : ℝ)
    {μ₀ : Measure S} (lam : ℝ) (h : C(S × S, ℝ)) {a : EReal}
    (ha : ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
      ((lam * ε : ℝ) : EReal) + ((∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ : ℝ) : EReal) ≤ a) :
    structuredWdroDualObjEReal K ε μ₀ lam h ≤ a := by
  rw [structuredWdroDualObjEReal_def]
  by_cases hne : ∃ π : Kernel S S, IsKernelInFamily K μ₀ π
  · have hle : ⨆ π ∈ {π : Kernel S S | IsKernelInFamily K μ₀ π},
        ((∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ : ℝ) : EReal) ≤ a - ((lam * ε : ℝ) : EReal) := by
      refine iSup₂_le fun π hπ ↦ ?_
      rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
        add_comm]
      exact ha π hπ
    rwa [add_comm,
      ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  · have hbot : (⨆ π ∈ {π : Kernel S S | IsKernelInFamily K μ₀ π},
        ((∫ s, ∫ r, h (s, r) ∂(π s) ∂μ₀ : ℝ) : EReal)) = ⊥ :=
      iSup_eq_bot.2 fun π ↦ iSup_eq_bot.2 fun hπ ↦ False.elim (hne ⟨π, hπ⟩)
    rw [hbot, EReal.add_bot]
    exact bot_le

/-- When the admissible kernel family is nonempty on a compact space,
`OptimalTransport.structuredWdroDualObjEReal` equals the coercion of
`OptimalTransport.structuredWdroDualObj`. -/
theorem structuredWdroDualObjEReal_eq_coe_structuredWdroDualObj [CompactSpace S]
    [OpensMeasurableSpace S] {K : S → Set (ProbabilityMeasure S)} (ε : ℝ) {μ₀ : Measure S}
    [IsFiniteMeasure μ₀] (lam : ℝ) (h : C(S × S, ℝ))
    (hne : {π : Kernel S S | IsKernelInFamily K μ₀ π}.Nonempty) :
    structuredWdroDualObjEReal K ε μ₀ lam h = (structuredWdroDualObj K ε μ₀ lam h : EReal) := by
  refine le_antisymm ?_ ?_
  · refine structuredWdroDualObjEReal_le ε lam h fun π hπ ↦ ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_structuredWdroDualObj ε lam h hπ
  · have ⟨π₀, hπ₀⟩ := hne
    have hbot : ⊥ < structuredWdroDualObjEReal K ε μ₀ lam h :=
      lt_of_lt_of_le (EReal.bot_lt_coe _) (le_structuredWdroDualObjEReal ε lam h hπ₀)
    obtain ⟨M, hM⟩ := bddAbove_kernel_double_integral K μ₀ h
    have htop : structuredWdroDualObjEReal K ε μ₀ lam h < ⊤ := by
      refine lt_of_le_of_lt ?_ (EReal.coe_lt_top (lam * ε + M))
      refine structuredWdroDualObjEReal_le ε lam h fun π hπ ↦ ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact add_le_add_right (hM ⟨π, hπ, rfl⟩) _
    have hcoe : structuredWdroDualObjEReal K ε μ₀ lam h =
        ((structuredWdroDualObjEReal K ε μ₀ lam h).toReal : EReal) :=
      (EReal.coe_toReal htop.ne hbot.ne').symm
    rw [hcoe, EReal.coe_le_coe_iff]
    refine structuredWdroDualObj_le ε lam h hne fun π hπ ↦ ?_
    rw [← EReal.coe_le_coe_iff, ← hcoe, EReal.coe_add]
    exact le_structuredWdroDualObjEReal ε lam h hπ

/-- Real-valued structured W-DRO dual problem
$J := \inf_{(\lambda, h) \in \Delta_{G,\ell,c}} J(\lambda, h)$. -/
def structuredWdroDualReal (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (loss : S → ℝ) : ℝ :=
  sInf ((fun p : ℝ × C(S × S, ℝ) ↦ structuredWdroDualObj K ε μ₀ p.1 p.2) ''
    dualFeasibleSet K c μ₀ loss)

/-- Defining formula for `OptimalTransport.structuredWdroDualReal`. -/
theorem structuredWdroDualReal_def (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (loss : S → ℝ) :
    structuredWdroDualReal K c ε μ₀ loss =
      sInf ((fun p : ℝ × C(S × S, ℝ) ↦ structuredWdroDualObj K ε μ₀ p.1 p.2) ''
        dualFeasibleSet K c μ₀ loss) :=
  rfl

/-- Every dual feasible pair bounds `OptimalTransport.structuredWdroDualReal` from above when the
dual objective image is bounded below. -/
theorem structuredWdroDualReal_le {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {loss : S → ℝ}
    (hbdd : BddBelow ((fun p : ℝ × C(S × S, ℝ) ↦ structuredWdroDualObj K ε μ₀ p.1 p.2) ''
      dualFeasibleSet K c μ₀ loss))
    {p : ℝ × C(S × S, ℝ)} (hp : p ∈ dualFeasibleSet K c μ₀ loss) :
    structuredWdroDualReal K c ε μ₀ loss ≤ structuredWdroDualObj K ε μ₀ p.1 p.2 :=
  csInf_le hbdd ⟨p, hp, rfl⟩

/-- Any uniform real lower bound over a nonempty `OptimalTransport.dualFeasibleSet` bounds
`OptimalTransport.structuredWdroDualReal` from below. -/
theorem le_structuredWdroDualReal {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {loss : S → ℝ} (hnon : (dualFeasibleSet K c μ₀ loss).Nonempty) {a : ℝ}
    (h : ∀ p ∈ dualFeasibleSet K c μ₀ loss, a ≤ structuredWdroDualObj K ε μ₀ p.1 p.2) :
    a ≤ structuredWdroDualReal K c ε μ₀ loss := by
  refine le_csInf (hnon.image _) ?_
  rintro - ⟨p, hp, rfl⟩
  exact h p hp

/-- Extended-real-valued structured W-DRO dual problem
$J := \inf_{(\lambda, h) \in \Delta_{G,\ell,c}} J(\lambda, h)$ in $\overline{\mathbb{R}}$. -/
def structuredWdroDual (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (loss : S → ℝ) : EReal :=
  ⨅ p ∈ dualFeasibleSet K c μ₀ loss, structuredWdroDualObjEReal K ε μ₀ p.1 p.2

/-- Defining formula for `OptimalTransport.structuredWdroDual`. -/
theorem structuredWdroDual_def (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (loss : S → ℝ) :
    structuredWdroDual K c ε μ₀ loss =
      ⨅ p ∈ dualFeasibleSet K c μ₀ loss, structuredWdroDualObjEReal K ε μ₀ p.1 p.2 :=
  rfl

/-- Every dual feasible pair bounds `OptimalTransport.structuredWdroDual` from above. -/
theorem structuredWdroDual_le {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {loss : S → ℝ} {p : ℝ × C(S × S, ℝ)}
    (hp : p ∈ dualFeasibleSet K c μ₀ loss) :
    structuredWdroDual K c ε μ₀ loss ≤ structuredWdroDualObjEReal K ε μ₀ p.1 p.2 :=
  iInf₂_le p hp

/-- Any uniform extended-real lower bound over `OptimalTransport.dualFeasibleSet` bounds
`OptimalTransport.structuredWdroDual` from below. -/
theorem le_structuredWdroDual {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {loss : S → ℝ} {a : EReal}
    (h : ∀ p ∈ dualFeasibleSet K c μ₀ loss, a ≤ structuredWdroDualObjEReal K ε μ₀ p.1 p.2) :
    a ≤ structuredWdroDual K c ε μ₀ loss :=
  le_iInf₂ h

/-- Pointwise weak-duality inequality: on a compact space with finite $\mu_0$ and continuous
`loss`, any $\pi \in \Omega_{K,c,\varepsilon}$ and $(\lambda, h) \in \Delta_{G,\ell,c}$ satisfy
$\mathbb{E}_{\pi[\mu_0]}[\ell] \le \lambda \varepsilon + \int_S \int_S h\,d\pi_s\,d\mu_0$. -/
private lemma expectedKernelLoss_le_dual_pointwise [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ} {μ₀ : Measure S}
    [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    {π : Kernel S S} (hK : IsKernelInFamily K μ₀ π)
    (hc_fib : ∀ᵐ s ∂μ₀, Integrable (fun r ↦ c (s, r)) (π s))
    (hc_out : Integrable (fun s ↦ ∫ r, c (s, r) ∂(π s)) μ₀)
    (hcost : ∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀ ≤ ε)
    {p : ℝ × C(S × S, ℝ)} (hp : p ∈ dualFeasibleSet K c μ₀ loss) :
    expectedKernelLoss π μ₀ loss ≤ p.1 * ε + ∫ s, ∫ r, p.2 (s, r) ∂(π s) ∂μ₀ := by
  have hmk : IsMarkovKernel π := hK.isMarkovKernel
  obtain ⟨hlam, hfeas⟩ := (mem_dualFeasibleSet_iff).1 hp
  have hpi := hfeas π hK
  have hloss_fib : ∀ s, Integrable (fun r ↦ loss r) (π s) := fun s ↦
    fiber_integrable_of_continuous π (hloss.comp continuous_snd) s
  have hloss_out : Integrable (fun s ↦ ∫ r, loss r ∂(π s)) μ₀ :=
    outer_integrable_of_continuous π (hloss.comp continuous_snd)
  have hsub_fib : ∀ᵐ s ∂μ₀,
      ∫ r, (loss r - p.1 * c (s, r)) ∂(π s) =
        (∫ r, loss r ∂(π s)) - p.1 * (∫ r, c (s, r) ∂(π s)) := by
    filter_upwards [hc_fib] with s hs
    rw [integral_sub (hloss_fib s) (hs.const_mul p.1), integral_const_mul]
  have hsub_eq : ∫ s, ∫ r, (loss r - p.1 * c (s, r)) ∂(π s) ∂μ₀ =
      expectedKernelLoss π μ₀ loss - p.1 * ∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀ := by
    rw [integral_congr_ae hsub_fib, integral_sub hloss_out (hc_out.const_mul p.1),
      integral_const_mul, expectedKernelLoss_def]
  rw [hsub_eq] at hpi
  have hslack : 0 ≤ p.1 * (ε - ∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀) :=
    mul_nonneg hlam (sub_nonneg.2 hcost)
  linarith

/-- Whenever `OptimalTransport.structuredWdroBall K c ε μ₀` is nonempty on a compact space with
continuous `loss`, the real dual objective image over `OptimalTransport.dualFeasibleSet` is
bounded below by the expected loss of any feasible kernel. -/
theorem bddBelow_structuredWdroDualObj_of_nonempty [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ} {μ₀ : Measure S}
    [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    BddBelow ((fun p : ℝ × C(S × S, ℝ) ↦ structuredWdroDualObj K ε μ₀ p.1 p.2) ''
      dualFeasibleSet K c μ₀ loss) := by
  obtain ⟨π₀, hπ₀⟩ := hΩ
  obtain ⟨hK, hc_fib, hc_out, hcost⟩ := (mem_structuredWdroBall_iff).1 hπ₀
  refine ⟨expectedKernelLoss π₀ μ₀ loss, ?_⟩
  rintro - ⟨p, hp, rfl⟩
  exact (expectedKernelLoss_le_dual_pointwise hloss hK hc_fib hc_out hcost hp).trans
    (le_structuredWdroDualObj ε p.1 p.2 hK)

/-- Whenever `OptimalTransport.structuredWdroBall K c ε μ₀` is nonempty on a compact space with
continuous `loss`, `OptimalTransport.structuredWdroDual` equals the coercion of
`OptimalTransport.structuredWdroDualReal`. -/
theorem structuredWdroDual_eq_coe_structuredWdroDualReal [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ} {μ₀ : Measure S}
    [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    structuredWdroDual K c ε μ₀ loss = (structuredWdroDualReal K c ε μ₀ loss : EReal) := by
  obtain ⟨π₀, hπ₀⟩ := hΩ
  have hK : IsKernelInFamily K μ₀ π₀ := (mem_structuredWdroBall_iff.1 hπ₀).1
  have hne_K : {π : Kernel S S | IsKernelInFamily K μ₀ π}.Nonempty := ⟨π₀, hK⟩
  have hne_Δ : (dualFeasibleSet K c μ₀ loss).Nonempty :=
    ⟨_, zero_snd_mem_dualFeasibleSet K c μ₀ hloss⟩
  have hbdd := bddBelow_structuredWdroDualObj_of_nonempty hloss ⟨π₀, hπ₀⟩
  refine le_antisymm ?_ ?_
  · have ⟨p₀, hp₀⟩ := hne_Δ
    have htop : structuredWdroDual K c ε μ₀ loss < ⊤ := by
      refine lt_of_le_of_lt (structuredWdroDual_le hp₀) ?_
      rw [structuredWdroDualObjEReal_eq_coe_structuredWdroDualObj ε p₀.1 p₀.2 hne_K]
      exact EReal.coe_lt_top _
    obtain ⟨M, hM⟩ := hbdd
    have hbot : ⊥ < structuredWdroDual K c ε μ₀ loss := by
      refine lt_of_lt_of_le (EReal.bot_lt_coe M) (le_structuredWdroDual fun p hp ↦ ?_)
      rw [structuredWdroDualObjEReal_eq_coe_structuredWdroDualObj ε p.1 p.2 hne_K,
        EReal.coe_le_coe_iff]
      exact hM ⟨p, hp, rfl⟩
    have hcoe : structuredWdroDual K c ε μ₀ loss =
        ((structuredWdroDual K c ε μ₀ loss).toReal : EReal) :=
      (EReal.coe_toReal htop.ne hbot.ne').symm
    rw [hcoe, EReal.coe_le_coe_iff]
    refine le_structuredWdroDualReal hne_Δ fun p hp ↦ ?_
    rw [← EReal.coe_le_coe_iff, ← hcoe,
      ← structuredWdroDualObjEReal_eq_coe_structuredWdroDualObj ε p.1 p.2 hne_K]
    exact structuredWdroDual_le hp
  · refine le_structuredWdroDual fun p hp ↦ ?_
    rw [structuredWdroDualObjEReal_eq_coe_structuredWdroDualObj ε p.1 p.2 hne_K,
      EReal.coe_le_coe_iff]
    exact structuredWdroDualReal_le hbdd hp

/-- **Weak duality** in $\overline{\mathbb{R}}$ for structured W-DRO on a compact space with
measurable opens, finite reference measure $\mu_0$, and continuous cost $c$ and loss $\ell$:
$I_{\Omega_{K,c,\varepsilon}} \le J$. Requires neither nonemptiness of the ambiguity ball nor
definiteness of $c$. -/
theorem structuredWdroPrimal_le_structuredWdroDual [CompactSpace S] [OpensMeasurableSpace S]
    (K : S → Set (ProbabilityMeasure S)) {c : S × S → ℝ} (hc : Continuous c) (ε : ℝ)
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss) :
    structuredWdroPrimal K c ε μ₀ loss ≤ structuredWdroDual K c ε μ₀ loss := by
  refine structuredWdroPrimal_le fun π hπ ↦ le_structuredWdroDual fun p hp ↦ ?_
  obtain ⟨hK, hcost⟩ := (mem_structuredWdroBall_iff_of_continuous hc).1 hπ
  have hmk : IsMarkovKernel π := hK.isMarkovKernel
  have hc_fib : ∀ᵐ s ∂μ₀, Integrable (fun r ↦ c (s, r)) (π s) :=
    .of_forall fun s ↦ fiber_integrable_of_continuous π hc s
  have hc_out : Integrable (fun s ↦ ∫ r, c (s, r) ∂(π s)) μ₀ :=
    outer_integrable_of_continuous π hc
  exact le_trans
    (EReal.coe_le_coe_iff.2 (expectedKernelLoss_le_dual_pointwise hloss hK hc_fib hc_out hcost hp))
    (le_structuredWdroDualObjEReal ε p.1 p.2 hK)

/-- **Weak duality** in $\mathbb{R}$ for structured W-DRO when the ambiguity ball
`OptimalTransport.structuredWdroBall K c ε μ₀` is nonempty. -/
theorem structuredWdroPrimalReal_le_structuredWdroDualReal [CompactSpace S]
    [OpensMeasurableSpace S] {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ}
    (hc : Continuous c) {ε : ℝ} {μ₀ : Measure S} [IsFiniteMeasure μ₀] {loss : S → ℝ}
    (hloss : Continuous loss) (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    structuredWdroPrimalReal K c ε μ₀ loss ≤ structuredWdroDualReal K c ε μ₀ loss := by
  rw [← EReal.coe_le_coe_iff,
    ← structuredWdroPrimal_eq_coe_structuredWdroPrimalReal hΩ
      (bddAbove_expectedKernelLoss_of_continuous K c ε μ₀ hloss),
    ← structuredWdroDual_eq_coe_structuredWdroDualReal hloss hΩ]
  exact structuredWdroPrimal_le_structuredWdroDual K hc ε μ₀ hloss

end DualAndWeakDuality

/-! ### Strong-duality convex domain $B$, decomposition set $D(g)$, and functional $\Theta$ -/

section ConvexPrep

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The convex domain $B \subseteq C(S \times S, \mathbb{R})$ of test functions $g$ majorizing the
loss $\ell$ in expectation under every kernel $\pi$ in `OptimalTransport.IsKernelInFamily K μ₀`. -/
def strongDualityDomainB (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S)
    (loss : S → ℝ) : Set C(S × S, ℝ) :=
  {g | ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
    ∫ s, ∫ r, loss r ∂(π s) ∂μ₀ ≤ ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀}

/-- Defining equality for `OptimalTransport.strongDualityDomainB`. -/
theorem strongDualityDomainB_def (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S)
    (loss : S → ℝ) :
    strongDualityDomainB K μ₀ loss =
      {g | ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
        ∫ s, ∫ r, loss r ∂(π s) ∂μ₀ ≤ ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀} :=
  rfl

/-- Membership characterization for `OptimalTransport.strongDualityDomainB`. -/
@[simp]
theorem mem_strongDualityDomainB_iff {K : S → Set (ProbabilityMeasure S)} {μ₀ : Measure S}
    {loss : S → ℝ} {g : C(S × S, ℝ)} :
    g ∈ strongDualityDomainB K μ₀ loss ↔
      ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
        ∫ s, ∫ r, loss r ∂(π s) ∂μ₀ ≤ ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀ :=
  Iff.rfl

/-- On a compact space with finite $\mu_0$, `OptimalTransport.strongDualityDomainB` is convex. -/
theorem convex_strongDualityDomainB [CompactSpace S] [OpensMeasurableSpace S]
    (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    (loss : S → ℝ) :
    Convex ℝ (strongDualityDomainB K μ₀ loss) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_strongDualityDomainB_iff] at hg₁ hg₂ ⊢
  intro π hπ
  have hmk : IsMarkovKernel π := hπ.isMarkovKernel
  have hlin : ∫ s, ∫ r, (a • g₁ + b • g₂) (s, r) ∂(π s) ∂μ₀ =
      a * (∫ s, ∫ r, g₁ (s, r) ∂(π s) ∂μ₀) + b * (∫ s, ∫ r, g₂ (s, r) ∂(π s) ∂μ₀) := by
    have hpt : (fun p : S × S ↦ (a • g₁ + b • g₂) p) =
        fun p ↦ a * g₁ p + b * g₂ p := rfl
    simp_rw [hpt]
    exact kernel_double_integral_linearComb π μ₀ a b g₁.continuous g₂.continuous
  rw [hlin]
  calc ∫ s, ∫ r, loss r ∂(π s) ∂μ₀
    _ = a * (∫ s, ∫ r, loss r ∂(π s) ∂μ₀) + b * (∫ s, ∫ r, loss r ∂(π s) ∂μ₀) := by
      rw [← add_mul, hab, one_mul]
    _ ≤ a * (∫ s, ∫ r, g₁ (s, r) ∂(π s) ∂μ₀) + b * (∫ s, ∫ r, g₂ (s, r) ∂(π s) ∂μ₀) :=
      add_le_add (mul_le_mul_of_nonneg_left (hg₁ π hπ) ha)
        (mul_le_mul_of_nonneg_left (hg₂ π hπ) hb)

/-- Any constant function `M + 1` with `∀ r, loss r ≤ M` belongs to the topological interior of
`OptimalTransport.strongDualityDomainB` when `loss` is continuous on compact `S`. -/
theorem const_add_one_mem_interior_strongDualityDomainB [CompactSpace S] [OpensMeasurableSpace S]
    (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {loss : S → ℝ} (hloss : Continuous loss) {M : ℝ} (hM : ∀ r : S, loss r ≤ M) :
    ContinuousMap.const (S × S) (M + 1) ∈ interior (strongDualityDomainB K μ₀ loss) := by
  refine mem_interior.2 ⟨Metric.ball (ContinuousMap.const (S × S) (M + 1)) (1 / 2), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  intro η hη
  rw [Metric.mem_ball, dist_eq_norm] at hη
  rw [mem_strongDualityDomainB_iff]
  intro π hπ
  have hmk : IsMarkovKernel π := hπ.isMarkovKernel
  refine kernel_double_integral_mono π μ₀ (hloss.comp continuous_snd) η.continuous fun p ↦ ?_
  have hdist : |η p - (M + 1)| < 1 / 2 :=
    (ContinuousMap.norm_coe_le_norm (η - ContinuousMap.const (S × S) (M + 1)) p).trans_lt hη
  have hlow : M + 1 / 2 < η p := by linarith [(abs_lt.1 hdist).1]
  exact (hM p.2).trans (by linarith)

/-- On a compact space with measurable opens, the constant function `sSup (Set.range loss) + 1`
belongs to the interior of `OptimalTransport.strongDualityDomainB`. -/
theorem sSup_add_one_mem_interior_strongDualityDomainB [CompactSpace S] [OpensMeasurableSpace S]
    (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {loss : S → ℝ} (hloss : Continuous loss) :
    ContinuousMap.const (S × S) (sSup (Set.range loss) + 1) ∈
      interior (strongDualityDomainB K μ₀ loss) := by
  let lossMap : C(S, ℝ) := ⟨loss, hloss⟩
  have hbdd : BddAbove (Set.range loss) := ⟨‖lossMap‖, by
    rintro - ⟨r, rfl⟩
    exact lossMap.apply_le_norm r⟩
  exact const_add_one_mem_interior_strongDualityDomainB K μ₀ hloss
    fun r ↦ le_csSup hbdd ⟨r, rfl⟩

/-- On a compact space with measurable opens, finite $\mu_0$, and continuous `loss`,
`OptimalTransport.strongDualityDomainB` has nonempty interior. -/
theorem exists_mem_interior_strongDualityDomainB [CompactSpace S] [OpensMeasurableSpace S]
    (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {loss : S → ℝ} (hloss : Continuous loss) :
    ∃ g : C(S × S, ℝ), g ∈ interior (strongDualityDomainB K μ₀ loss) :=
  let lossMap : C(S, ℝ) := ⟨loss, hloss⟩
  ⟨ContinuousMap.const (S × S) (‖lossMap‖ + 1),
    const_add_one_mem_interior_strongDualityDomainB K μ₀ hloss fun r ↦ lossMap.apply_le_norm r⟩

/-- The dual decomposition set $D(g) \subseteq \mathbb{R}_+ \times C(S \times S, \mathbb{R})$
consisting of pairs $(\lambda, h)$ with $\lambda \ge 0$ such that
$\int_S \int_S g\,d\pi_s\,d\mu_0 = \int_S \int_S (h + \lambda c)\,d\pi_s\,d\mu_0$ for all
admissible kernels $\pi$. -/
def dualDecompSet (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (μ₀ : Measure S)
    (g : C(S × S, ℝ)) : Set (ℝ × C(S × S, ℝ)) :=
  {p | 0 ≤ p.1 ∧ ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
    ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀ =
      ∫ s, ∫ r, (p.2 (s, r) + p.1 * c (s, r)) ∂(π s) ∂μ₀}

/-- Defining equality for `OptimalTransport.dualDecompSet`. -/
theorem dualDecompSet_def (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (μ₀ : Measure S)
    (g : C(S × S, ℝ)) :
    dualDecompSet K c μ₀ g =
      {p | 0 ≤ p.1 ∧ ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
        ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀ =
          ∫ s, ∫ r, (p.2 (s, r) + p.1 * c (s, r)) ∂(π s) ∂μ₀} :=
  rfl

/-- Membership characterization for `OptimalTransport.dualDecompSet`. -/
@[simp]
theorem mem_dualDecompSet_iff {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ}
    {μ₀ : Measure S} {g : C(S × S, ℝ)} {p : ℝ × C(S × S, ℝ)} :
    p ∈ dualDecompSet K c μ₀ g ↔
      0 ≤ p.1 ∧ ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
        ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀ =
          ∫ s, ∫ r, (p.2 (s, r) + p.1 * c (s, r)) ∂(π s) ∂μ₀ :=
  Iff.rfl

/-- `(0, g)` always belongs to `OptimalTransport.dualDecompSet K c μ₀ g`. -/
theorem zero_mem_dualDecompSet (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ)
    (μ₀ : Measure S) (g : C(S × S, ℝ)) :
    ((0 : ℝ), g) ∈ dualDecompSet K c μ₀ g := by
  simp

/-- Convex combinations of elements of `OptimalTransport.dualDecompSet` at `g₁` and `g₂` belong
to `OptimalTransport.dualDecompSet` at `t • g₁ + (1 - t) • g₂`. -/
theorem convexComb_mem_dualDecompSet [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {g₁ g₂ : C(S × S, ℝ)}
    {lam₁ lam₂ : ℝ} {h₁ h₂ : C(S × S, ℝ)}
    (hp₁ : (lam₁, h₁) ∈ dualDecompSet K c μ₀ g₁) (hp₂ : (lam₂, h₂) ∈ dualDecompSet K c μ₀ g₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * lam₁ + (1 - t) * lam₂, t • h₁ + (1 - t) • h₂) ∈
      dualDecompSet K c μ₀ (t • g₁ + (1 - t) • g₂) := by
  obtain ⟨hlam₁, heq₁⟩ := (mem_dualDecompSet_iff).1 hp₁
  obtain ⟨hlam₂, heq₂⟩ := (mem_dualDecompSet_iff).1 hp₂
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  refine ⟨add_nonneg (mul_nonneg ht0 hlam₁) (mul_nonneg h1t hlam₂), fun π hπ ↦ ?_⟩
  have hmk : IsMarkovKernel π := hπ.isMarkovKernel
  have hcomb : ∀ p : S × S,
      (t • h₁ + (1 - t) • h₂) p + (t * lam₁ + (1 - t) * lam₂) * c p =
        t * (h₁ p + lam₁ * c p) + (1 - t) * (h₂ p + lam₂ * c p) := fun p ↦ by
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have hlhs : ∫ s, ∫ r, (t • g₁ + (1 - t) • g₂) (s, r) ∂(π s) ∂μ₀ =
      t * (∫ s, ∫ r, g₁ (s, r) ∂(π s) ∂μ₀) +
        (1 - t) * (∫ s, ∫ r, g₂ (s, r) ∂(π s) ∂μ₀) := by
    have hg : (fun p : S × S ↦ (t • g₁ + (1 - t) • g₂) p) =
        fun p ↦ t * g₁ p + (1 - t) * g₂ p := rfl
    simp_rw [hg]
    exact kernel_double_integral_linearComb π μ₀ t (1 - t) g₁.continuous g₂.continuous
  have hrhs : ∫ s, ∫ r,
      ((t • h₁ + (1 - t) • h₂) (s, r) + (t * lam₁ + (1 - t) * lam₂) * c (s, r)) ∂(π s) ∂μ₀ =
      t * (∫ s, ∫ r, (h₁ (s, r) + lam₁ * c (s, r)) ∂(π s) ∂μ₀) +
        (1 - t) * (∫ s, ∫ r, (h₂ (s, r) + lam₂ * c (s, r)) ∂(π s) ∂μ₀) := by
    simp_rw [hcomb]
    exact kernel_double_integral_linearComb π μ₀ t (1 - t)
      (h₁.continuous.add (continuous_const.mul hc))
      (h₂.continuous.add (continuous_const.mul hc))
  rw [hlhs, hrhs, heq₁ π hπ, heq₂ π hπ]

/-- The infimal dual value functional $\Theta(g) := \inf_{(\lambda, h) \in D(g)} J(\lambda, h)$
on $C(S \times S, \mathbb{R})$. -/
def dualValueTheta (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (g : C(S × S, ℝ)) : ℝ :=
  sInf ((fun p : ℝ × C(S × S, ℝ) ↦ structuredWdroDualObj K ε μ₀ p.1 p.2) ''
    dualDecompSet K c μ₀ g)

/-- Defining formula for `OptimalTransport.dualValueTheta`. -/
theorem dualValueTheta_def (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (g : C(S × S, ℝ)) :
    dualValueTheta K c ε μ₀ g =
      sInf ((fun p : ℝ × C(S × S, ℝ) ↦ structuredWdroDualObj K ε μ₀ p.1 p.2) ''
        dualDecompSet K c μ₀ g) :=
  rfl

/-- Whenever `OptimalTransport.structuredWdroBall K c ε μ₀` is nonempty on a compact space, the
image of `OptimalTransport.structuredWdroDualObj` over `OptimalTransport.dualDecompSet K c μ₀ g`
is bounded below. -/
theorem bddBelow_dualObj_image_dualDecompSet [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ} {μ₀ : Measure S}
    [IsFiniteMeasure μ₀] (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) (g : C(S × S, ℝ)) :
    BddBelow ((fun p : ℝ × C(S × S, ℝ) ↦ structuredWdroDualObj K ε μ₀ p.1 p.2) ''
      dualDecompSet K c μ₀ g) := by
  obtain ⟨π₀, hπ₀⟩ := hΩ
  obtain ⟨hK, hc_fib, hc_out, hcost⟩ := (mem_structuredWdroBall_iff).1 hπ₀
  have hmk : IsMarkovKernel π₀ := hK.isMarkovKernel
  refine ⟨∫ s, ∫ r, g (s, r) ∂(π₀ s) ∂μ₀, ?_⟩
  rintro - ⟨p, hp, rfl⟩
  obtain ⟨hlam, heq⟩ := (mem_dualDecompSet_iff).1 hp
  have hg_eq : ∫ s, ∫ r, g (s, r) ∂(π₀ s) ∂μ₀ =
      ∫ s, ∫ r, p.2 (s, r) ∂(π₀ s) ∂μ₀ + p.1 * ∫ s, ∫ r, c (s, r) ∂(π₀ s) ∂μ₀ := by
    rw [heq π₀ hK]
    have hfib : ∀ᵐ s ∂μ₀,
        ∫ r, (p.2 (s, r) + p.1 * c (s, r)) ∂(π₀ s) =
          (∫ r, p.2 (s, r) ∂(π₀ s)) + p.1 * (∫ r, c (s, r) ∂(π₀ s)) := by
      filter_upwards [hc_fib] with s hs
      rw [integral_add (fiber_integrable_of_continuous π₀ p.2.continuous s) (hs.const_mul p.1),
        integral_const_mul]
    rw [integral_congr_ae hfib,
      integral_add (outer_integrable_of_continuous π₀ p.2.continuous) (hc_out.const_mul p.1),
      integral_const_mul]
  have hslack : 0 ≤ p.1 * (ε - ∫ s, ∫ r, c (s, r) ∂(π₀ s) ∂μ₀) :=
    mul_nonneg hlam (sub_nonneg.2 hcost)
  calc ∫ s, ∫ r, g (s, r) ∂(π₀ s) ∂μ₀
    _ ≤ p.1 * ε + ∫ s, ∫ r, p.2 (s, r) ∂(π₀ s) ∂μ₀ := by linarith
    _ ≤ structuredWdroDualObj K ε μ₀ p.1 p.2 := le_structuredWdroDualObj ε p.1 p.2 hK

/-- Any decomposition pair in `OptimalTransport.dualDecompSet K c μ₀ g` bounds
`OptimalTransport.dualValueTheta` from above when `OptimalTransport.structuredWdroBall` is
nonempty. -/
theorem dualValueTheta_le [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ} {μ₀ : Measure S}
    [IsFiniteMeasure μ₀] (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) {g : C(S × S, ℝ)}
    {p : ℝ × C(S × S, ℝ)} (hp : p ∈ dualDecompSet K c μ₀ g) :
    dualValueTheta K c ε μ₀ g ≤ structuredWdroDualObj K ε μ₀ p.1 p.2 :=
  csInf_le (bddBelow_dualObj_image_dualDecompSet hΩ g) ⟨p, hp, rfl⟩

/-- Any uniform real lower bound on `OptimalTransport.structuredWdroDualObj` over
`OptimalTransport.dualDecompSet K c μ₀ g` bounds `OptimalTransport.dualValueTheta` from below. -/
theorem le_dualValueTheta {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {g : C(S × S, ℝ)} {a : ℝ}
    (h : ∀ p ∈ dualDecompSet K c μ₀ g, a ≤ structuredWdroDualObj K ε μ₀ p.1 p.2) :
    a ≤ dualValueTheta K c ε μ₀ g := by
  refine le_csInf ((Set.Nonempty.image _ ⟨_, zero_mem_dualDecompSet K c μ₀ g⟩)) ?_
  rintro - ⟨p, hp, rfl⟩
  exact h p hp

/-- The real dual objective $(\lambda, h) \mapsto J(\lambda, h)$ is convex on
$\mathbb{R} \times C(S \times S, \mathbb{R})$ whenever the admissible kernel family is
nonempty. -/
theorem convexOn_structuredWdroDualObj [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} (ε : ℝ) {μ₀ : Measure S} [IsFiniteMeasure μ₀]
    (hne : {π : Kernel S S | IsKernelInFamily K μ₀ π}.Nonempty) :
    ConvexOn ℝ Set.univ (fun p : ℝ × C(S × S, ℝ) ↦ structuredWdroDualObj K ε μ₀ p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  refine structuredWdroDualObj_le ε (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 hne
    fun π hπ ↦ ?_
  have hmk : IsMarkovKernel π := hπ.isMarkovKernel
  have hlin : (a • p₁ + b • p₂).1 * ε +
        ∫ s, ∫ r, (a • p₁ + b • p₂).2 (s, r) ∂(π s) ∂μ₀ =
      a * (p₁.1 * ε + ∫ s, ∫ r, p₁.2 (s, r) ∂(π s) ∂μ₀) +
        b * (p₂.1 * ε + ∫ s, ∫ r, p₂.2 (s, r) ∂(π s) ∂μ₀) := by
    have hpt : (fun q : S × S ↦ (a • p₁.2 + b • p₂.2) q) =
        fun q ↦ a * p₁.2 q + b * p₂.2 q := rfl
    change (a * p₁.1 + b * p₂.1) * ε +
        ∫ s, ∫ r, (a • p₁.2 + b • p₂.2) (s, r) ∂(π s) ∂μ₀ = _
    simp_rw [hpt]
    exact congrArg (_ + ·) (kernel_double_integral_linearComb π μ₀ a b
      p₁.2.continuous p₂.2.continuous) |>.trans (by ring)
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_structuredWdroDualObj ε p₁.1 p₁.2 hπ) ha)
    (mul_le_mul_of_nonneg_left (le_structuredWdroDualObj ε p₂.1 p₂.2 hπ) hb)

/-- Whenever `OptimalTransport.structuredWdroBall K c ε μ₀` is nonempty on a compact space with
continuous cost `c`, the dual value functional `OptimalTransport.dualValueTheta` is convex on
`Set.univ : Set C(S × S, ℝ)`. -/
theorem convexOn_dualValueTheta [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) {ε : ℝ}
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    ConvexOn ℝ Set.univ (dualValueTheta K c ε μ₀) := by
  obtain ⟨π₀, hπ₀⟩ := hΩ
  have hne_K : {π : Kernel S S | IsKernelInFamily K μ₀ π}.Nonempty :=
    ⟨π₀, (mem_structuredWdroBall_iff.1 hπ₀).1⟩
  have hJ := convexOn_structuredWdroDualObj ε hne_K
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt₁ : dualValueTheta K c ε μ₀ g₁ < dualValueTheta K c ε μ₀ g₁ + δ :=
    lt_add_of_pos_right _ hδ
  have hlt₂ : dualValueTheta K c ε μ₀ g₂ < dualValueTheta K c ε μ₀ g₂ + δ :=
    lt_add_of_pos_right _ hδ
  rw [dualValueTheta_def] at hlt₁ hlt₂
  obtain ⟨_, ⟨⟨lam₁, h₁⟩, hp₁, rfl⟩, hJ₁⟩ :=
    exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨_, zero_mem_dualDecompSet K c μ₀ g₁⟩) hlt₁
  obtain ⟨_, ⟨⟨lam₂, h₂⟩, hp₂, rfl⟩, hJ₂⟩ :=
    exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨_, zero_mem_dualDecompSet K c μ₀ g₂⟩) hlt₂
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  have ha1 : a ≤ 1 := by linarith
  have hp₃ : (a * lam₁ + b * lam₂, a • h₁ + b • h₂) ∈ dualDecompSet K c μ₀ (a • g₁ + b • g₂) := by
    rw [hb_eq]
    exact convexComb_mem_dualDecompSet hc hp₁ hp₂ ha ha1
  have hconv := hJ.2 (Set.mem_univ (lam₁, h₁)) (Set.mem_univ (lam₂, h₂)) ha hb hab
  have hcomb_eq : a • (lam₁, h₁) + b • (lam₂, h₂) = (a * lam₁ + b * lam₂, a • h₁ + b • h₂) := rfl
  rw [hcomb_eq] at hconv
  calc dualValueTheta K c ε μ₀ (a • g₁ + b • g₂)
    _ ≤ structuredWdroDualObj K ε μ₀ (a * lam₁ + b * lam₂) (a • h₁ + b • h₂) :=
      dualValueTheta_le ⟨π₀, hπ₀⟩ hp₃
    _ ≤ a * structuredWdroDualObj K ε μ₀ lam₁ h₁ +
          b * structuredWdroDualObj K ε μ₀ lam₂ h₂ := hconv
    _ ≤ a * (dualValueTheta K c ε μ₀ g₁ + δ) + b * (dualValueTheta K c ε μ₀ g₂ + δ) :=
      add_le_add (mul_le_mul_of_nonneg_left hJ₁.le ha) (mul_le_mul_of_nonneg_left hJ₂.le hb)
    _ = a * dualValueTheta K c ε μ₀ g₁ + b * dualValueTheta K c ε μ₀ g₂ + δ := by
      have hsum : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
      linarith

/-- The extended-real epigraph `{p : C(S × S, ℝ) × ℝ | (dualValueTheta K c ε μ₀ p.1 : EReal) ≤ p.2}`
is convex under `hΩ : (structuredWdroBall K c ε μ₀).Nonempty` and `hc : Continuous c`. -/
theorem convex_epigraph_dualValueTheta [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) {ε : ℝ}
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    Convex ℝ {p : C(S × S, ℝ) × ℝ | (dualValueTheta K c ε μ₀ p.1 : EReal) ≤ (p.2 : EReal)} := by
  simpa only [EReal.coe_le_coe_iff, Set.mem_univ, true_and] using
    (convexOn_dualValueTheta hc hΩ).convex_epigraph

/-- Pointwise dual-decomposition inclusion: if $g \in B$ and $(\lambda, h) \in D(g)$, then
$(\lambda, h) \in \Delta_{G,\ell,c}$. -/
theorem mem_dualFeasibleSet_of_mem_dualDecompSet [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c)
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    {g : C(S × S, ℝ)} {p : ℝ × C(S × S, ℝ)}
    (hg : g ∈ strongDualityDomainB K μ₀ loss) (hp : p ∈ dualDecompSet K c μ₀ g) :
    p ∈ dualFeasibleSet K c μ₀ loss := by
  obtain ⟨hlam, heq⟩ := (mem_dualDecompSet_iff).1 hp
  refine ⟨hlam, fun π hπ ↦ ?_⟩
  have hmk : IsMarkovKernel π := hπ.isMarkovKernel
  have hB := (mem_strongDualityDomainB_iff.1 hg) π hπ
  have hD := heq π hπ
  rw [kernel_double_integral_sub π μ₀ (f := fun q ↦ loss q.2) (g := fun q ↦ p.1 * c q)
      (hloss.comp continuous_snd) (continuous_const.mul hc),
    kernel_double_integral_const_mul]
  rw [kernel_double_integral_add π μ₀ (f := p.2) (g := fun q ↦ p.1 * c q)
      p.2.continuous (continuous_const.mul hc),
    kernel_double_integral_const_mul] at hD
  linarith

/-- For every $g \in B$, `OptimalTransport.structuredWdroDualReal ≤ dualValueTheta K c ε μ₀ g`. -/
theorem structuredWdroDualReal_le_dualValueTheta [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) {ε : ℝ}
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) {g : C(S × S, ℝ)}
    (hg : g ∈ strongDualityDomainB K μ₀ loss) :
    structuredWdroDualReal K c ε μ₀ loss ≤ dualValueTheta K c ε μ₀ g :=
  le_dualValueTheta fun _ hp ↦ structuredWdroDualReal_le
    (bddBelow_structuredWdroDualObj_of_nonempty hloss hΩ)
    (mem_dualFeasibleSet_of_mem_dualDecompSet hc hloss hg hp)

/-- Initial dual estimate: $J \le \inf_{g \in B} \Theta(g)$. -/
theorem structuredWdroDualReal_le_sInf_dualValueTheta [CompactSpace S] [OpensMeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) {ε : ℝ}
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    structuredWdroDualReal K c ε μ₀ loss ≤
      sInf (dualValueTheta K c ε μ₀ '' strongDualityDomainB K μ₀ loss) := by
  obtain ⟨g₀, hg₀⟩ := exists_mem_interior_strongDualityDomainB K μ₀ hloss
  refine le_csInf (Set.Nonempty.image _ ⟨g₀, interior_subset hg₀⟩) ?_
  rintro - ⟨g, hg, rfl⟩
  exact structuredWdroDualReal_le_dualValueTheta hc hloss hΩ hg

/-! ### Support functional divergence on $B$ (`lemma:B-conjugate`) -/

/-- If a continuous linear functional $\psi \in C(S \times S, \mathbb{R})^*$ takes a strictly
negative value on some nonnegative continuous function $f \ge 0$, then
$\inf_{g \in B} \psi(g) = -\infty$ in $\overline{\mathbb{R}}$. -/
theorem iInf_coe_strongDual_apply_strongDualityDomainB_eq_bot [CompactSpace S]
    [OpensMeasurableSpace S] (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    {ψ : StrongDual ℝ C(S × S, ℝ)} (hψ : ∃ f : C(S × S, ℝ), 0 ≤ f ∧ ψ f < 0) :
    (⨅ g ∈ strongDualityDomainB K μ₀ loss, (ψ g : EReal)) = ⊥ := by
  obtain ⟨f, hf0, hf_neg⟩ := hψ
  let lossMap : C(S, ℝ) := ⟨loss, hloss⟩
  let c₀ : C(S × S, ℝ) := ContinuousMap.const (S × S) (‖lossMap‖ + 1)
  let gseq : ℕ → C(S × S, ℝ) := fun n ↦ (n : ℝ) • f + c₀
  have hg_mem : ∀ n : ℕ, gseq n ∈ strongDualityDomainB K μ₀ loss := by
    intro n π hπ
    have hmk : IsMarkovKernel π := hπ.isMarkovKernel
    refine kernel_double_integral_mono π μ₀ (hloss.comp continuous_snd) (gseq n).continuous
      fun p ↦ ?_
    have hfn : 0 ≤ (n : ℝ) * f p := mul_nonneg (Nat.cast_nonneg n) (hf0 p)
    have hloss_le : loss p.2 ≤ ‖lossMap‖ := lossMap.apply_le_norm p.2
    change loss p.2 ≤ (n : ℝ) * f p + (‖lossMap‖ + 1)
    linarith
  rw [EReal.eq_bot_iff_forall_lt]
  intro R
  have hneg_pos : 0 < -ψ f := neg_pos.2 hf_neg
  obtain ⟨n, hn⟩ := exists_nat_gt ((ψ c₀ - R) / (-ψ f))
  have hmul : ψ c₀ - R < (n : ℝ) * (-ψ f) := (div_lt_iff₀ hneg_pos).1 hn
  have hval : ψ (gseq n) < R := by
    have hlin : ψ (gseq n) = (n : ℝ) * ψ f + ψ c₀ := by
      simp [gseq, map_add, map_smul, smul_eq_mul]
    linarith
  exact lt_of_le_of_lt
    (iInf₂_le (f := fun g _ ↦ (ψ g : EReal)) (gseq n) (hg_mem n))
    (EReal.coe_lt_coe_iff.2 hval)

/-- On a compact Hausdorff Borel space with a signed measure `μ` of regular variation that is not
nonnegative (`¬ 0 ≤ μ`), there exists a nonnegative continuous function $f \ge 0$ with
$\int f\,d\mu^+ - \int f\,d\mu^- < 0$. -/
theorem exists_continuous_nonneg_integral_neg_of_not_nonneg {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [T2Space α] [MeasurableSpace α] [BorelSpace α]
    (μ : SignedMeasure α) [μ.variation.Regular] (hμ : ¬ 0 ≤ μ) :
    ∃ f : C(α, ℝ), 0 ≤ f ∧
      ∫ x, f x ∂μ.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.toJordanDecomposition.negPart < 0 := by
  let j := μ.toJordanDecomposition
  have hneg_ne : j.negPart ≠ 0 := by
    intro h0
    apply hμ
    intro s hs
    have hj : μ = j.posPart.toSignedMeasure := by
      calc μ = j.toSignedMeasure := μ.toSignedMeasure_toJordanDecomposition.symm
        _ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure := rfl
        _ = j.posPart.toSignedMeasure := by simp [h0]
    rw [hj, Measure.toSignedMeasure_apply_measurable hs]
    exact measureReal_nonneg
  have hneg_pos : 0 < j.negPart Set.univ :=
    pos_iff_ne_zero.2 (Measure.measure_univ_eq_zero.not.2 hneg_ne)
  obtain ⟨Ξ, hΞ_meas, hΞ_pos, hΞ_neg⟩ := j.mutuallySingular
  have hv : j.posPart + j.negPart = μ.variation := SignedMeasure.totalVariation_eq_variation μ
  have hreg_pos : j.posPart.Regular :=
    (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_right le_rfl)).regular
  have hreg_neg : j.negPart.Regular :=
    (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_left le_rfl)).regular
  have hneg_Ξ : 0 < j.negPart Ξ := by
    have huniv : j.negPart Set.univ = j.negPart Ξ + j.negPart Ξᶜ := by
      rw [← measure_union disjoint_compl_right hΞ_meas.compl, Set.union_compl_self]
    rw [hΞ_neg, add_zero] at huniv
    rwa [← huniv]
  obtain ⟨C, hC_sub, hC_comp, hC_pos⟩ :=
    hΞ_meas.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hneg_Ξ
  have hC_posPart : j.posPart C = 0 := measure_mono_null hC_sub hΞ_pos
  have hC_neg_lt_top : j.negPart C ≠ ⊤ := measure_ne_top _ _
  have hC_real_pos : 0 < (j.negPart).real C := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hC_pos.ne' hC_neg_lt_top
  obtain ⟨O, hC_O, hO_open, hO_lt⟩ :=
    C.exists_isOpen_lt_of_lt (μ := j.posPart) (ENNReal.ofReal ((j.negPart).real C))
      (by rwa [hC_posPart, ENNReal.ofReal_pos])
  have hO_lt_real : (j.posPart).real O < (j.negPart).real C := by
    rw [measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hO_lt
  have hdisj : Disjoint Oᶜ C := disjoint_compl_left.mono_right hC_O
  obtain ⟨f, h0f, hf1, hfcc⟩ :=
    exists_continuous_zero_one_of_isClosed hO_open.isClosed_compl hC_comp.isClosed hdisj
  have hf_nonneg : (0 : C(α, ℝ)) ≤ f := fun x ↦ (hfcc x).1
  have hf_le_ind : ∀ x, f x ≤ Set.indicator O (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hx : x ∈ O
    · simp [hx, (hfcc x).2]
    · simp [hx, h0f hx]
  have hC_ind_le : ∀ x, Set.indicator C (fun _ ↦ (1 : ℝ)) x ≤ f x := fun x ↦ by
    by_cases hx : x ∈ C
    · simp [hx, hf1 hx]
    · simp [hx, (hfcc x).1]
  have hpos_le : ∫ x, f x ∂j.posPart ≤ (j.posPart).real O := by
    calc ∫ x, f x ∂j.posPart
      _ ≤ ∫ x, Set.indicator O (fun _ ↦ (1 : ℝ)) x ∂j.posPart :=
        integral_mono (f.integrable j.posPart)
          ((integrable_const (1 : ℝ)).indicator hO_open.measurableSet) hf_le_ind
      _ = (j.posPart).real O := by simp [integral_indicator hO_open.measurableSet]
  have hneg_ge : (j.negPart).real C ≤ ∫ x, f x ∂j.negPart := by
    calc (j.negPart).real C
      _ = ∫ x, Set.indicator C (fun _ ↦ (1 : ℝ)) x ∂j.negPart := by
        simp [integral_indicator hC_comp.measurableSet]
      _ ≤ ∫ x, f x ∂j.negPart :=
        integral_mono ((integrable_const (1 : ℝ)).indicator hC_comp.measurableSet)
          (f.integrable j.negPart) hC_ind_le
  exact ⟨f, hf_nonneg, by linarith⟩

/-- Signed-measure version of the support-function divergence lemma on compact Polish spaces:
if $\mu$ is a finite signed Borel measure on $S \times S$ that is not nonnegative, then
$\inf_{g \in B} \int_{S \times S} g\,d\mu = -\infty$ in $\overline{\mathbb{R}}$. -/
theorem iInf_coe_integral_signedMeasure_strongDualityDomainB_eq_bot [CompactSpace S]
    [PolishSpace S] [BorelSpace S] (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    {μ : SignedMeasure (S × S)} (hμ : ¬ 0 ≤ μ) :
    (⨅ g ∈ strongDualityDomainB K μ₀ loss,
      ((VectorMeasure.integralContinuousMap μ g : ℝ) : EReal)) = ⊥ := by
  have : μ.variation.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ.variation
  obtain ⟨f, hf0, hf_neg⟩ := exists_continuous_nonneg_integral_neg_of_not_nonneg μ hμ
  have hneg' : VectorMeasure.integralContinuousMap μ f < 0 := by
    rw [VectorMeasure.integralContinuousMap_apply,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
        (f.integrable μ.variation)]
    exact hf_neg
  exact iInf_coe_strongDual_apply_strongDualityDomainB_eq_bot K μ₀ hloss ⟨f, hf0, hneg'⟩

end ConvexPrep

end OptimalTransport

end Papers.arxiv_2606_30230
