module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Qi, "Optimal Depth of Neural
   Networks", arXiv:2506.16862 (v1), https://arxiv.org/abs/2506.16862. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.OptimalStopping.SnellEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2506_16862.FiniteHorizonPolicy
public import Papers.arxiv_2506_16862.ResNetProcess
public import TauCeti.Probability.Process.StoppedValue

import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Infinite-Horizon Optimal Stopping and Finiteness of Optimal Expected Depth

This module formalizes Section 4.2 (`\label{thm:finiteness}`, `\eqref{eq:value_decomposition}`)
and Appendix A.3 (`\eqref{eq:appendix_value_decomp}`) of Qian Qi, *"Optimal Depth of Neural
Networks"* (`arXiv:2506.16862v1`).

For a fixed pre-trained Residual Network `h_{l+1} = h_l + f_l(h_l)` over an input probability
space `(Ω, P)` taking values in a real normed space `E`, with utility function `g : E → ℝ` and
per-layer computational cost `c > 0`:

* `IsInfiniteStoppingTime`: infinite-horizon stopping times `τ : Ω → ℕ` with
  `{x | τ x = l} ∈ ℱ l` for every `l : ℕ`, with `isInfiniteStoppingTime_def`,
  `@[simp, grind =] isInfiniteStoppingTime_iff`, `isInfiniteStoppingTime_const`,
  `isInfiniteStoppingTime_of_isFiniteStoppingTime`, `isInfiniteStoppingTime_iff_isStoppingTime`,
  and `measurable_of_isInfiniteStoppingTime`.
* `expectedReward_eq_expectedUtility_sub_cost_mul_expectedDepth` and `lintegral_cost_mul_eq_sub`:
  Bochner and unconditional Lebesgue (`∫⁻`) value function decompositions separating stopped
  utility `E[g(h_τ)]` and depth cost `c * E[τ]`.
* `infiniteHorizonBound` and `infiniteResnetOptimalStoppingTime`: constructive infinite-horizon
  optimal stopping time `τ^*` defined as the earliest maximizer of `rewardProcess h₀ f g c l x`
  over `l ∈ Finset.Icc 0 (infiniteHorizonBound gMin gMax c)`, with adaptedness
  (`isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime`), pointwise global optimality over
  all `k : ℕ` (`rewardProcess_le_infiniteResnetOptimalStoppingTime`), global expected-reward
  attainment (`isGreatest_expectedReward_infiniteResnetOptimalStoppingTime` and
  `expectedReward_le_infiniteResnetOptimalStoppingTime`), and finite-to-infinite horizon
  stabilization (`infiniteResnetOptimalStoppingTime_ae_eq_resnetOptimalStoppingTime`).
* `expected_stoppingTime_le_of_optimal` and `finiteness_of_expected_optimal_depth`: finiteness of
  the optimal expected depth `E[τ^*] < ∞`, `Integrable (fun x ↦ (τ^* x : ℝ)) P`,
  `∫⁻ x, (τ^* x : ℝ≥0∞) ∂P < ⊤`, and the explicit upper bound
  `∫ x, (τ^* x : ℝ) ∂P ≤ (gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ)` under
  Assumption A1 (`IsBoundedUtility`) and negative expected utility drift.
* `exists_infiniteHorizon_witness`: non-degenerate input-adaptive witness on
  `EuclideanSpace ℝ (Fin 2)` over the fair-coin probability space on `Bool` with
  `τ^* true ≠ τ^* false`.

## Main declarations

* `Papers.arxiv_2506_16862.IsInfiniteStoppingTime`
* `Papers.arxiv_2506_16862.isInfiniteStoppingTime_iff_isStoppingTime`
* `Papers.arxiv_2506_16862.measurable_of_isInfiniteStoppingTime`
* `Papers.arxiv_2506_16862.expectedReward_eq_expectedUtility_sub_cost_mul_expectedDepth`
* `Papers.arxiv_2506_16862.lintegral_cost_mul_eq_sub`
* `Papers.arxiv_2506_16862.infiniteHorizonBound`
* `Papers.arxiv_2506_16862.infiniteResnetOptimalStoppingTime`
* `Papers.arxiv_2506_16862.isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime`
* `Papers.arxiv_2506_16862.rewardProcess_le_infiniteResnetOptimalStoppingTime`
* `Papers.arxiv_2506_16862.expectedReward_le_infiniteResnetOptimalStoppingTime`
* `Papers.arxiv_2506_16862.isGreatest_expectedReward_infiniteResnetOptimalStoppingTime`
* `Papers.arxiv_2506_16862.expected_stoppingTime_le_of_optimal`
* `Papers.arxiv_2506_16862.finiteness_of_expected_optimal_depth`
* `Papers.arxiv_2506_16862.finiteness_of_expected_optimal_depth_of_hasCompactLipschitzTrajectory`
* `Papers.arxiv_2506_16862.infiniteResnetOptimalStoppingTime_ae_eq_resnetOptimalStoppingTime`
* `Papers.arxiv_2506_16862.exists_infiniteHorizon_witness`

## Source correspondence

All labels and equation numbers below refer to `neurips_2025.tex`:

* Section 4.2 (`\label{thm:finiteness}`, `\eqref{eq:value_decomposition}`) and Appendix A.3
  (`\eqref{eq:appendix_value_decomp}`):
  `IsInfiniteStoppingTime`, `isInfiniteStoppingTime_def`, `isInfiniteStoppingTime_iff`,
  `isInfiniteStoppingTime_const`, `isInfiniteStoppingTime_of_isFiniteStoppingTime`,
  `isInfiniteStoppingTime_iff_isStoppingTime`, `measurable_of_isInfiniteStoppingTime`,
  `expectedReward_eq_expectedUtility_sub_cost_mul_expectedDepth`, `lintegral_cost_mul_eq_sub`,
  `infiniteHorizonBound`, `infiniteHorizonBound_def`, `infiniteResnetOptimalStoppingTime`,
  `infiniteResnetOptimalStoppingTime_def`, `infiniteResnetOptimalStoppingTime_le`,
  `isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime`,
  `rewardProcess_le_infiniteResnetOptimalStoppingTime`,
  `expectedReward_le_infiniteResnetOptimalStoppingTime`,
  `isGreatest_expectedReward_infiniteResnetOptimalStoppingTime`,
  `expected_stoppingTime_le_of_optimal`, `finiteness_of_expected_optimal_depth`,
  `finiteness_of_expected_optimal_depth_of_hasCompactLipschitzTrajectory`,
  `finiteness_of_expected_optimal_depth_of_lipschitzWith`,
  `infiniteResnetOptimalStoppingTime_ae_eq_resnetOptimalStoppingTime`,
  `exists_infiniteHorizon_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2506_16862

/-! ### Infinite-horizon stopping times -/

section InfiniteStoppingTimes

/-- An infinite-horizon stopping time `τ : Ω → ℕ` with respect to a discrete-time filtration
`ℱ` satisfies `{x | τ x = l} ∈ ℱ l` for every layer `l : ℕ`. -/
def IsInfiniteStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (τ : Ω → ℕ) : Prop :=
  ∀ l, MeasurableSet[ℱ l] {x | τ x = l}

/-- Definitional unfolding of `IsInfiniteStoppingTime`. -/
theorem isInfiniteStoppingTime_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (τ : Ω → ℕ) :
    IsInfiniteStoppingTime ℱ τ = (∀ l, MeasurableSet[ℱ l] {x | τ x = l}) :=
  rfl

/-- Level-set characterization of `IsInfiniteStoppingTime`. -/
@[simp, grind =]
theorem isInfiniteStoppingTime_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → ℕ} :
    IsInfiniteStoppingTime ℱ τ ↔ ∀ l, MeasurableSet[ℱ l] {x | τ x = l} :=
  Iff.rfl

/-- Any deterministic layer `k : ℕ` defines an infinite-horizon stopping time. -/
theorem isInfiniteStoppingTime_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    IsInfiniteStoppingTime ℱ (fun _ ↦ k) := by
  intro l
  by_cases hkl : k = l
  · subst hkl; simp
  · have hemp : {x : Ω | k = l} = ∅ := by ext; simp [hkl]
    rw [hemp]
    exact @MeasurableSet.empty _ (ℱ l)

/-- Every finite-horizon stopping time `IsFiniteStoppingTime ℱ L τ` is an infinite-horizon
stopping time `IsInfiniteStoppingTime ℱ τ`. -/
theorem isInfiniteStoppingTime_of_isFiniteStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {L : ℕ} {τ : Ω → ℕ} (hτ : IsFiniteStoppingTime ℱ L τ) :
    IsInfiniteStoppingTime ℱ τ := by
  obtain ⟨hbound, heq⟩ := isFiniteStoppingTime_iff.mp hτ
  intro l
  rcases le_or_gt l L with hlL | hLl
  · exact heq l hlL
  · have hemp : {x : Ω | τ x = l} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact (lt_of_le_of_lt (hbound x) hLl).ne
    rw [hemp]
    exact @MeasurableSet.empty _ (ℱ l)

/-- Any infinite-horizon stopping time bounded pointwise by `L` is a finite stopping time with
horizon `L`. -/
theorem isFiniteStoppingTime_of_isInfiniteStoppingTime_of_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {L : ℕ} {τ : Ω → ℕ}
    (hτ : IsInfiniteStoppingTime ℱ τ) (hle : ∀ x, τ x ≤ L) :
    IsFiniteStoppingTime ℱ L τ :=
  ⟨hle, fun l _ ↦ hτ l⟩

/-- Equivalence between `IsInfiniteStoppingTime ℱ τ` for `τ : Ω → ℕ` and
`MeasureTheory.IsStoppingTime ℱ (fun x ↦ (τ x : WithTop ℕ))`. -/
theorem isInfiniteStoppingTime_iff_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → ℕ} :
    IsInfiniteStoppingTime ℱ τ ↔
      MeasureTheory.IsStoppingTime ℱ (fun x ↦ (τ x : WithTop ℕ)) := by
  rw [isInfiniteStoppingTime_iff]
  change (∀ l, MeasurableSet[ℱ l] {x | τ x = l}) ↔
    ∀ l, MeasurableSet[ℱ l] {ω : Ω | (τ ω : WithTop ℕ) ≤ (l : WithTop ℕ)}
  constructor
  · intro heq l
    have hunion : {ω : Ω | (τ ω : WithTop ℕ) ≤ (l : WithTop ℕ)} =
        ⋃ k ∈ Finset.Iic l, {x : Ω | τ x = k} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Iic, exists_prop,
        exists_eq_right']
      exact WithTop.coe_le_coe
    rw [hunion]
    exact Finset.measurableSet_biUnion _ fun k hk ↦ ℱ.mono (Finset.mem_Iic.mp hk) _ (heq k)
  · intro hstop l
    have hst : MeasureTheory.IsStoppingTime ℱ (fun x ↦ (τ x : WithTop ℕ)) := hstop
    have heq : {x : Ω | τ x = l} = {x : Ω | (τ x : WithTop ℕ) = (l : WithTop ℕ)} := by
      ext x
      simp
    rw [heq]
    exact hst.measurableSet_eq l

/-- Every infinite-horizon stopping time `τ : Ω → ℕ` is measurable with respect to the ambient
measurable space `mΩ`. -/
theorem measurable_of_isInfiniteStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → ℕ} (hτ : IsInfiniteStoppingTime ℱ τ) :
    Measurable τ := by
  intro s _
  have hpre : τ ⁻¹' s = ⋃ l : ℕ, ⋃ (_ : l ∈ s), {x | τ x = l} := by
    ext x
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun _ ↦ ℱ.le l _ (hτ l)

private lemma measurable_eval_stoppingTime {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ l, Measurable (X l)) {τ : Ω → ℕ} (hτ : Measurable τ) :
    Measurable (fun x ↦ X (τ x) x) := by
  intro s hs
  have hpre : (fun x ↦ X (τ x) x) ⁻¹' s = ⋃ l : ℕ, {x | τ x = l} ∩ X l ⁻¹' s := by
    ext x
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun l ↦ (hτ (measurableSet_singleton l)).inter (hX l hs)

end InfiniteStoppingTimes

/-! ### Value function decomposition -/

section ValueDecomposition

/-- Bochner expected-reward decomposition `E[Y_τ] = E[g(h_τ)] - c * E[τ]` when both the stopped
utility `fun x ↦ g (h_{τ x} x)` and the stopping depth `fun x ↦ (τ x : ℝ)` are `P`-integrable.
-/
theorem expectedReward_eq_expectedUtility_sub_cost_mul_expectedDepth
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (τ : Ω → ℕ)
    (hg_int : Integrable (fun x ↦ g (resnetState h₀ f (τ x) x)) P)
    (hτ_int : Integrable (fun x ↦ (τ x : ℝ)) P) :
    ∫ x, rewardProcess h₀ f g c (τ x) x ∂P =
      ∫ x, g (resnetState h₀ f (τ x) x) ∂P - c * ∫ x, (τ x : ℝ) ∂P := by
  simp_rw [rewardProcess_apply]
  rw [integral_sub hg_int (hτ_int.const_mul c), integral_const_mul]

/-- Unconditional Lebesgue (`∫⁻`) value decomposition under bounded utility `g ≤ gMax` and
nonnegative layer cost `0 ≤ c`, avoiding Bochner totalization defaults before integrability of
`τ` is established. -/
theorem lintegral_cost_mul_eq_sub {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) {gMin gMax : ℝ}
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 ≤ c)
    (τ : Ω → ℕ) (hτ : Measurable τ) :
    ∫⁻ x, ENNReal.ofReal (gMax - rewardProcess h₀ f g c (τ x) x) ∂P =
      ∫⁻ x, ENNReal.ofReal (gMax - g (resnetState h₀ f (τ x) x)) ∂P +
        ENNReal.ofReal c * ∫⁻ x, (τ x : ℝ≥0∞) ∂P := by
  have hpt :
      (fun x ↦ ENNReal.ofReal (gMax - rewardProcess h₀ f g c (τ x) x)) =
        (fun x ↦ ENNReal.ofReal (gMax - g (resnetState h₀ f (τ x) x)) +
          ENNReal.ofReal c * (τ x : ℝ≥0∞)) := by
    ext x
    have hg_le : g (resnetState h₀ f (τ x) x) ≤ gMax :=
      (isBoundedUtility_iff.mp hg_bdd (resnetState h₀ f (τ x) x)).2
    have hsub_nonneg : 0 ≤ gMax - g (resnetState h₀ f (τ x) x) := sub_nonneg.mpr hg_le
    have hmul_nonneg : 0 ≤ c * (τ x : ℝ) := mul_nonneg hc (Nat.cast_nonneg (τ x))
    rw [rewardProcess_apply]
    have harith : gMax - (g (resnetState h₀ f (τ x) x) - c * (τ x : ℝ)) =
        (gMax - g (resnetState h₀ f (τ x) x)) + c * (τ x : ℝ) := by ring
    rw [harith, ENNReal.ofReal_add hsub_nonneg hmul_nonneg,
      ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast]
  have hτ_enn : Measurable (fun x ↦ (τ x : ℝ≥0∞)) := measurable_from_top.comp hτ
  have hmeas_cost : Measurable (fun x ↦ ENNReal.ofReal c * (τ x : ℝ≥0∞)) :=
    measurable_const.mul hτ_enn
  rw [hpt, lintegral_add_right _ hmeas_cost, lintegral_const_mul _ hτ_enn]

/-- Extended-nonnegative upper bound on `ENNReal.ofReal c * ∫⁻ x, (τ x : ℝ≥0∞) ∂P` in terms of
`∫⁻ x, ENNReal.ofReal (gMax - rewardProcess h₀ f g c (τ x) x) ∂P`. -/
theorem ennreal_cost_mul_lintegral_le {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) {gMin gMax : ℝ}
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 ≤ c)
    (τ : Ω → ℕ) (hτ : Measurable τ) :
    ENNReal.ofReal c * ∫⁻ x, (τ x : ℝ≥0∞) ∂P ≤
      ∫⁻ x, ENNReal.ofReal (gMax - rewardProcess h₀ f g c (τ x) x) ∂P := by
  rw [lintegral_cost_mul_eq_sub P h₀ f g hg_bdd hc τ hτ]
  exact le_add_self

end ValueDecomposition

/-! ### Constructive infinite-horizon optimal stopping time and global optimality -/

section ConstructiveOptimalStopping

/-- Effective horizon bound `Nat.ceil ((gMax - gMin) / c) + 1` beyond which no layer can
outperform stopping at layer `0` when `gMin ≤ g ≤ gMax` and `c > 0`. -/
noncomputable def infiniteHorizonBound (gMin gMax c : ℝ) : ℕ :=
  Nat.ceil ((gMax - gMin) / c) + 1

/-- Definitional unfolding of `infiniteHorizonBound`. -/
theorem infiniteHorizonBound_def (gMin gMax c : ℝ) :
    infiniteHorizonBound gMin gMax c = Nat.ceil ((gMax - gMin) / c) + 1 :=
  rfl

/-- `infiniteHorizonBound gMin gMax c` is strictly positive for all parameters. -/
theorem infiniteHorizonBound_pos (gMin gMax c : ℝ) :
    0 < infiniteHorizonBound gMin gMax c :=
  Nat.succ_pos _

/-- Constructive infinite-horizon optimal stopping time `τ^*`, defined as the earliest maximizer
of `rewardProcess h₀ f g c l x` over `l ∈ Finset.Icc 0 (infiniteHorizonBound gMin gMax c)`. -/
noncomputable def infiniteResnetOptimalStoppingTime {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (gMin gMax c : ℝ) (x : Ω) : ℕ := by
  classical
  exact ({l ∈ Finset.Icc 0 (infiniteHorizonBound gMin gMax c) |
    ∀ j : ℕ, j ≤ infiniteHorizonBound gMin gMax c →
      rewardProcess h₀ f g c j x ≤ rewardProcess h₀ f g c l x}).min'
    (by
      obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image
        (Finset.Icc 0 (infiniteHorizonBound gMin gMax c))
        (fun l ↦ rewardProcess h₀ f g c l x)
        ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
      exact ⟨l, Finset.mem_filter.mpr
        ⟨hl, fun j hj ↦ hmax j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)⟩⟩)

/-- Explicit unfolding of `infiniteResnetOptimalStoppingTime`. -/
theorem infiniteResnetOptimalStoppingTime_def {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (gMin gMax c : ℝ) (x : Ω) :
    infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x = by
      classical
      exact ({l ∈ Finset.Icc 0 (infiniteHorizonBound gMin gMax c) |
        ∀ j : ℕ, j ≤ infiniteHorizonBound gMin gMax c →
          rewardProcess h₀ f g c j x ≤ rewardProcess h₀ f g c l x}).min'
        (by
          obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image
            (Finset.Icc 0 (infiniteHorizonBound gMin gMax c))
            (fun l ↦ rewardProcess h₀ f g c l x)
            ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
          exact ⟨l, Finset.mem_filter.mpr
            ⟨hl, fun j hj ↦ hmax j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)⟩⟩) := by
  simp only [infiniteResnetOptimalStoppingTime]

/-- Characterization of `infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x = l` as being the
earliest maximizer of `rewardProcess h₀ f g c · x` on `[0, infiniteHorizonBound gMin gMax c]`. -/
theorem infiniteResnetOptimalStoppingTime_eq_iff {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (gMin gMax c : ℝ) (x : Ω) (l : ℕ) :
    infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x = l ↔
      l ≤ infiniteHorizonBound gMin gMax c ∧
      (∀ j ≤ infiniteHorizonBound gMin gMax c,
        rewardProcess h₀ f g c j x ≤ rewardProcess h₀ f g c l x) ∧
      (∀ j < l, rewardProcess h₀ f g c j x < rewardProcess h₀ f g c l x) := by
  classical
  let N := infiniteHorizonBound gMin gMax c
  let S : Finset ℕ := {k ∈ Finset.Icc 0 N |
    ∀ j : ℕ, j ≤ N → rewardProcess h₀ f g c j x ≤ rewardProcess h₀ f g c k x}
  have hS : S.Nonempty := by
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Icc 0 N)
      (fun k ↦ rewardProcess h₀ f g c k x) ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
    exact ⟨k, Finset.mem_filter.mpr
      ⟨hk, fun j hj ↦ hmax j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)⟩⟩
  change S.min' hS = l ↔
    l ≤ N ∧
    (∀ j ≤ N, rewardProcess h₀ f g c j x ≤ rewardProcess h₀ f g c l x) ∧
    (∀ j < l, rewardProcess h₀ f g c j x < rewardProcess h₀ f g c l x)
  constructor
  · intro hmin
    have hlS : l ∈ S := hmin ▸ Finset.min'_mem S hS
    obtain ⟨hl_icc, hl_max⟩ := Finset.mem_filter.mp hlS
    have hlN : l ≤ N := (Finset.mem_Icc.mp hl_icc).2
    refine ⟨hlN, hl_max, fun j hj ↦ ?_⟩
    by_contra hle
    rw [not_lt] at hle
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj.le.trans hlN⟩,
        fun k hk ↦ (hl_max k hk).trans hle⟩
    have hmin_le : S.min' hS ≤ j := Finset.min'_le S j hjS
    omega
  · rintro ⟨hlN, hl_max, hl_lt⟩
    have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le l, hlN⟩, hl_max⟩
    refine le_antisymm (Finset.min'_le S l hlS) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hmS : S.min' hS ∈ S := Finset.min'_mem S hS
    have hm_max := (Finset.mem_filter.mp hmS).2 l hlN
    exact (hl_lt (S.min' hS) hlt).not_ge hm_max

/-- `infiniteResnetOptimalStoppingTime` is bounded above by `infiniteHorizonBound gMin gMax c`. -/
theorem infiniteResnetOptimalStoppingTime_le {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (gMin gMax c : ℝ) (x : Ω) :
    infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x ≤
      infiniteHorizonBound gMin gMax c :=
  ((infiniteResnetOptimalStoppingTime_eq_iff h₀ f g gMin gMax c x _).mp rfl).1

private lemma le_infiniteResnetOptimalStoppingTime_of_le {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (gMin gMax c : ℝ) (x : Ω)
    {j : ℕ} (hj : j ≤ infiniteHorizonBound gMin gMax c) :
    rewardProcess h₀ f g c j x ≤
      rewardProcess h₀ f g c (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x :=
  ((infiniteResnetOptimalStoppingTime_eq_iff h₀ f g gMin gMax c x _).mp rfl).2.1 j hj

private lemma lt_infiniteResnetOptimalStoppingTime_of_lt {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (gMin gMax c : ℝ) (x : Ω)
    {j : ℕ} (hj : j < infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) :
    rewardProcess h₀ f g c j x <
      rewardProcess h₀ f g c (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x :=
  ((infiniteResnetOptimalStoppingTime_eq_iff h₀ f g gMin gMax c x _).mp rfl).2.2 j hj

/-- Every ResNet hidden state `resnetState h₀ f k` is measurable with respect to the initial
filtration σ-algebra `resnetFiltration h₀ f hh₀ hf 0`. -/
theorem measurable_resnetState_filtration_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (k : ℕ) :
    Measurable[resnetFiltration h₀ f hh₀ hf 0] (resnetState h₀ f k) := by
  induction k with
  | zero =>
    exact measurable_resnetState_filtration h₀ f hh₀ hf 0
  | succ m ih =>
    rw [resnetState_succ_eq_comp]
    exact (measurable_id.add (hf m)).comp ih

private lemma measurable_resnetState_filtration_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (k l : ℕ) :
    Measurable[resnetFiltration h₀ f hh₀ hf l] (resnetState h₀ f k) := by
  have hle : resnetFiltration h₀ f hh₀ hf 0 ≤ resnetFiltration h₀ f hh₀ hf l :=
    (resnetFiltration h₀ f hh₀ hf).mono (Nat.zero_le l)
  exact (measurable_resnetState_filtration_zero h₀ f hh₀ hf k).mono hle le_rfl

private lemma measurableSet_le_of_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {x | u x ≤ v x} :=
  measurableSet_le hu hv

private lemma measurableSet_lt_of_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {x | u x < v x} :=
  measurableSet_lt hu hv

/-- `infiniteResnetOptimalStoppingTime` is an infinite-horizon stopping time with respect to
`resnetFiltration h₀ f hh₀ hf` whenever `h₀`, all `f l`, and `g` are measurable. -/
theorem isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀)
    (hf : ∀ l, Measurable (f l)) (g : E → ℝ) (hg : Measurable g) (gMin gMax c : ℝ) :
    IsInfiniteStoppingTime (resnetFiltration h₀ f hh₀ hf)
      (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c) := by
  intro l
  set N := infiniteHorizonBound gMin gMax c
  rcases le_or_gt l N with hlN | hNl
  · have hset :
        {x : Ω | infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x = l} =
          (⋂ j ∈ Finset.Icc 0 N,
            {x : Ω | rewardProcess h₀ f g c j x ≤ rewardProcess h₀ f g c l x}) ∩
          (⋂ j ∈ Finset.Iio l,
            {x : Ω | rewardProcess h₀ f g c j x < rewardProcess h₀ f g c l x}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Icc,
        Finset.mem_Iio, zero_le, true_and]
      exact (infiniteResnetOptimalStoppingTime_eq_iff h₀ f g gMin gMax c x l).trans
        (and_iff_right hlN)
    rw [hset]
    have hY : ∀ m, Measurable[resnetFiltration h₀ f hh₀ hf l] (rewardProcess h₀ f g c m) :=
      fun m ↦ (hg.comp (measurable_resnetState_filtration_le h₀ f hh₀ hf m l)).sub
        measurable_const
    refine MeasurableSet.inter ?_ ?_
    · exact Finset.measurableSet_biInter _ fun j _ ↦
        @measurableSet_le_of_measurable Ω (resnetFiltration h₀ f hh₀ hf l) _ _ (hY j) (hY l)
    · exact Finset.measurableSet_biInter _ fun j _ ↦
        @measurableSet_lt_of_measurable Ω (resnetFiltration h₀ f hh₀ hf l) _ _ (hY j) (hY l)
  · have hemp : {x : Ω | infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x = l} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact (lt_of_le_of_lt
        (infiniteResnetOptimalStoppingTime_le h₀ f g gMin gMax c x) hNl).ne
    rw [hemp]
    exact @MeasurableSet.empty _ (resnetFiltration h₀ f hh₀ hf l)

private lemma measurable_indicator_compact_lipschitz {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} {g : E → ℝ} {Kg : NNReal}
    (hK : IsCompact K) (hlip : LipschitzOnWith Kg g K) :
    Measurable (K.indicator g) := by
  have hK_closed : IsClosed K := hK.isClosed
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hdom : Measurable (K.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.mp hlip.continuousOn).measurable
  have hemb : MeasurableEmbedding (Subtype.val : K → E) :=
    hK_closed.isClosedEmbedding_subtypeVal.measurableEmbedding
  intro s hs
  have himg_eq : Subtype.val '' ((K.domRestrict g) ⁻¹' s) = K ∩ g ⁻¹' s := by
    ext v
    simp only [Set.mem_image, Set.mem_preimage, Set.domRestrict_apply, Set.mem_inter_iff,
      Subtype.exists, exists_prop]
    exact ⟨fun ⟨a, ha, has, hav⟩ ↦ hav ▸ ⟨ha, has⟩, fun ⟨hv, hvs⟩ ↦ ⟨v, hv, hvs, rfl⟩⟩
  have hKs : MeasurableSet (K ∩ g ⁻¹' s) := by
    rw [← himg_eq]
    exact hemb.measurableSet_image.mpr (hdom hs)
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : (K.indicator g) ⁻¹' s = Kᶜ ∪ (K ∩ g ⁻¹' s) := by
      ext v
      by_cases hv : v ∈ K <;> simp [hv, Set.indicator_of_mem, Set.indicator_of_notMem, h0]
    rw [hpre]
    exact hK_meas.compl.union hKs
  · have hpre : (K.indicator g) ⁻¹' s = K ∩ g ⁻¹' s := by
      ext v
      by_cases hv : v ∈ K <;> simp [hv, Set.indicator_of_mem, Set.indicator_of_notMem, h0]
    rw [hpre]
    exact hKs

private lemma infiniteResnetOptimalStoppingTime_indicator_eq {Ω E : Type*} [Add E]
    [TopologicalSpace E] [PseudoMetricSpace E] {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ}
    {K : Set E} {Kg : NNReal} (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg)
    (gMin gMax c : ℝ) :
    infiniteResnetOptimalStoppingTime h₀ f (K.indicator g) gMin gMax c =
      infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c := by
  have hrew : ∀ l x, rewardProcess h₀ f (K.indicator g) c l x = rewardProcess h₀ f g c l x := by
    intro l x
    rw [rewardProcess_apply, rewardProcess_apply,
      Set.indicator_of_mem ((hasCompactLipschitzTrajectory_iff.mp hA2).2.1 l x)]
  ext x
  rw [infiniteResnetOptimalStoppingTime_eq_iff h₀ f (K.indicator g) gMin gMax c x]
  refine ⟨infiniteResnetOptimalStoppingTime_le h₀ f g gMin gMax c x, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩
  · rw [hrew j x, hrew _ x]
    exact le_infiniteResnetOptimalStoppingTime_of_le h₀ f g gMin gMax c x hj
  · rw [hrew j x, hrew _ x]
    exact lt_infiniteResnetOptimalStoppingTime_of_lt h₀ f g gMin gMax c x hj

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), `infiniteResnetOptimalStoppingTime` is
an infinite-horizon stopping time without requiring global measurability of `g`. -/
theorem isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime_of_hasCompactLipschitzTrajectory
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ}
    {K : Set E} {Kg : NNReal} (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (gMin gMax c : ℝ) :
    IsInfiniteStoppingTime (resnetFiltration h₀ f hh₀ hf)
      (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c) := by
  obtain ⟨hK, _, hlip⟩ := hasCompactLipschitzTrajectory_iff.mp hA2
  have hgK : Measurable (K.indicator g) :=
    measurable_indicator_compact_lipschitz hK hlip
  rw [← infiniteResnetOptimalStoppingTime_indicator_eq hA2 gMin gMax c]
  exact isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime h₀ f hh₀ hf (K.indicator g)
    hgK gMin gMax c

/-- Pointwise global optimality of `infiniteResnetOptimalStoppingTime`: under Assumption A1
(`IsBoundedUtility g gMin gMax`) and `0 < c`, `τ^*` maximizes `rewardProcess h₀ f g c k x` over
all layers `k : ℕ`. -/
theorem rewardProcess_le_infiniteResnetOptimalStoppingTime {Ω E : Type*} [Add E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) (k : ℕ) (x : Ω) :
    rewardProcess h₀ f g c k x ≤
      rewardProcess h₀ f g c (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x := by
  rcases le_or_gt k (infiniteHorizonBound gMin gMax c) with hk | hk
  · exact le_infiniteResnetOptimalStoppingTime_of_le h₀ f g gMin gMax c x hk
  · rw [infiniteHorizonBound_def] at hk
    have hceil_lt : (gMax - gMin) / c < (k : ℝ) := by
      have h1 : (gMax - gMin) / c ≤ (Nat.ceil ((gMax - gMin) / c) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((gMax - gMin) / c) : ℝ) < (k : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((gMax - gMin) / c) < k)
      exact lt_of_le_of_lt h1 h2
    have hmul_lt : gMax - gMin < c * (k : ℝ) := (div_lt_iff₀' hc).mp hceil_lt
    have hk_lt_0 : rewardProcess h₀ f g c k x < rewardProcess h₀ f g c 0 x := by
      rw [rewardProcess_apply, rewardProcess_apply, Nat.cast_zero, mul_zero, sub_zero]
      have hk_max : g (resnetState h₀ f k x) ≤ gMax :=
        (isBoundedUtility_iff.mp hg_bdd (resnetState h₀ f k x)).2
      have h0_min : gMin ≤ g (resnetState h₀ f 0 x) :=
        (isBoundedUtility_iff.mp hg_bdd (resnetState h₀ f 0 x)).1
      linarith
    exact hk_lt_0.le.trans
      (le_infiniteResnetOptimalStoppingTime_of_le h₀ f g gMin gMax c x (Nat.zero_le _))

/-- Under Assumption A1 (`IsBoundedUtility`), `infiniteResnetOptimalStoppingTime` attains
strictly smaller values than `infiniteHorizonBound gMin gMax c` whenever `0 < c`. -/
theorem infiniteResnetOptimalStoppingTime_le_ceil {Ω E : Type*} [Add E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) (x : Ω) :
    infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x ≤
      Nat.ceil ((gMax - gMin) / c) := by
  have hle := infiniteResnetOptimalStoppingTime_le h₀ f g gMin gMax c x
  rw [infiniteHorizonBound_def] at hle
  by_contra hgt
  rw [not_le] at hgt
  have heq : infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x =
      Nat.ceil ((gMax - gMin) / c) + 1 := by omega
  have hlt := lt_infiniteResnetOptimalStoppingTime_of_lt h₀ f g gMin gMax c x
    (by omega : 0 < infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x)
  rw [heq, rewardProcess_apply, rewardProcess_apply, Nat.cast_zero, mul_zero, sub_zero] at hlt
  have h1 : (gMax - gMin) / c ≤ (Nat.ceil ((gMax - gMin) / c) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil ((gMax - gMin) / c) : ℝ) <
      ((Nat.ceil ((gMax - gMin) / c) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
  have hmul : gMax - gMin < c * ((Nat.ceil ((gMax - gMin) / c) + 1 : ℕ) : ℝ) :=
    (div_lt_iff₀' hc).mp (lt_of_le_of_lt h1 h2)
  have hmax := (isBoundedUtility_iff.mp hg_bdd
    (resnetState h₀ f (Nat.ceil ((gMax - gMin) / c) + 1) x)).2
  have hmin := (isBoundedUtility_iff.mp hg_bdd (resnetState h₀ f 0 x)).1
  linarith

private lemma integrable_stopped_rewardProcess_of_measurable {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Add E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c)
    (hY_meas : Measurable (fun x ↦ rewardProcess h₀ f g c
      (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x)) :
    Integrable (fun x ↦ rewardProcess h₀ f g c
      (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x) P := by
  let N := infiniteHorizonBound gMin gMax c
  refine Integrable.of_bound hY_meas.aestronglyMeasurable
    (max |gMin| |gMax| + c * (N : ℝ)) (ae_of_all P fun x ↦ ?_)
  set τx := infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x
  obtain ⟨hmin, hmax⟩ := isBoundedUtility_iff.mp hg_bdd (resnetState h₀ f τx x)
  have hg_norm : ‖g (resnetState h₀ f τx x)‖ ≤ max |gMin| |gMax| := by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hmax.trans ((le_abs_self gMax).trans (le_max_right _ _))⟩
    calc
      -max |gMin| |gMax| ≤ -|gMin| := neg_le_neg (le_max_left _ _)
      _ ≤ gMin := neg_abs_le gMin
      _ ≤ g (resnetState h₀ f τx x) := hmin
  have hτ_le : (τx : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (infiniteResnetOptimalStoppingTime_le h₀ f g gMin gMax c x)
  have hcost_norm : ‖c * (τx : ℝ)‖ ≤ c * (N : ℝ) := by
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (Nat.cast_nonneg τx))]
    exact mul_le_mul_of_nonneg_left hτ_le hc.le
  calc
    ‖rewardProcess h₀ f g c τx x‖
      = ‖g (resnetState h₀ f τx x) - c * (τx : ℝ)‖ := rfl
    _ ≤ ‖g (resnetState h₀ f τx x)‖ + ‖c * (τx : ℝ)‖ := norm_sub_le _ _
    _ ≤ max |gMin| |gMax| + c * (N : ℝ) := add_le_add hg_norm hcost_norm

/-- The stopped reward process at `infiniteResnetOptimalStoppingTime` is `P`-integrable under
Assumption A1 (`IsBoundedUtility`) and `0 < c`. -/
theorem integrable_stopped_rewardProcess_infiniteResnetOptimalStoppingTime
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x ↦ rewardProcess h₀ f g c
      (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x) P := by
  have hτ_meas := measurable_of_isInfiniteStoppingTime
    (isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime h₀ f hh₀ hf g hg gMin gMax c)
  exact integrable_stopped_rewardProcess_of_measurable P hg_bdd hc
    (measurable_eval_stoppingTime (measurable_rewardProcess hh₀ hf hg c) hτ_meas)

/-- Under Assumptions A1 and A2, the stopped reward process at `infiniteResnetOptimalStoppingTime`
is `P`-integrable without requiring global measurability of `g`. -/
theorem integrable_stopped_rewardProcess_of_hasCompactLipschitzTrajectory
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg)
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x ↦ rewardProcess h₀ f g c
      (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x) P := by
  obtain ⟨hK, htraj, hlip⟩ := hasCompactLipschitzTrajectory_iff.mp hA2
  have hgK : Measurable (K.indicator g) :=
    measurable_indicator_compact_lipschitz hK hlip
  have hτ_meas := measurable_of_isInfiniteStoppingTime
    (isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime_of_hasCompactLipschitzTrajectory
      hh₀ hf hA2 gMin gMax c)
  have hY_meas : Measurable (fun x ↦ rewardProcess h₀ f g c
      (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x) := by
    have hfun :
        (fun x ↦ rewardProcess h₀ f (K.indicator g) c
          (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x) =
        fun x ↦ rewardProcess h₀ f g c
          (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x := by
      ext x
      rw [rewardProcess_apply, rewardProcess_apply, Set.indicator_of_mem (htraj _ x)]
    rw [← hfun]
    exact measurable_eval_stoppingTime (measurable_rewardProcess hh₀ hf hgK c) hτ_meas
  exact integrable_stopped_rewardProcess_of_measurable P hg_bdd hc hY_meas

/-- Global expected-reward optimality of `infiniteResnetOptimalStoppingTime`: for every random
time `τ : Ω → ℕ` with `P`-integrable stopped reward (without assuming `τ` is integrable),
`E[Y_τ] ≤ E[Y_{τ^*}]`. -/
theorem expectedReward_le_infiniteResnetOptimalStoppingTime
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c)
    (τ : Ω → ℕ) (hτ_int : Integrable (fun x ↦ rewardProcess h₀ f g c (τ x) x) P) :
    ∫ x, rewardProcess h₀ f g c (τ x) x ∂P ≤
      ∫ x, rewardProcess h₀ f g c
        (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x ∂P :=
  integral_mono hτ_int
    (integrable_stopped_rewardProcess_infiniteResnetOptimalStoppingTime P hh₀ hf hg hg_bdd hc)
    (fun x ↦ rewardProcess_le_infiniteResnetOptimalStoppingTime hg_bdd hc (τ x) x)

/-- Global expected-reward attainment: `infiniteResnetOptimalStoppingTime` attains the maximum
expected reward over all infinite-horizon stopping times `τ` with `P`-integrable stopped reward.
-/
theorem isGreatest_expectedReward_infiniteResnetOptimalStoppingTime
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) :
    IsGreatest
      ((fun τ : Ω → ℕ ↦ ∫ x, rewardProcess h₀ f g c (τ x) x ∂P) ''
        {τ | IsInfiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) τ ∧
          Integrable (fun x ↦ rewardProcess h₀ f g c (τ x) x) P})
      (∫ x, rewardProcess h₀ f g c
        (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x ∂P) := by
  refine ⟨⟨infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c,
    ⟨isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime h₀ f hh₀ hf g hg gMin gMax c,
     integrable_stopped_rewardProcess_infiniteResnetOptimalStoppingTime P hh₀ hf hg hg_bdd hc⟩,
    rfl⟩, ?_⟩
  rintro y ⟨τ, ⟨_, hτ_int⟩, rfl⟩
  exact expectedReward_le_infiniteResnetOptimalStoppingTime P hh₀ hf hg hg_bdd hc τ hτ_int

/-- Under Assumptions A1 and A2, `infiniteResnetOptimalStoppingTime` attains the maximum expected
reward over all infinite-horizon stopping times with `P`-integrable stopped reward without
requiring global measurability of `g`. -/
theorem isGreatest_expectedReward_infiniteResnetOptimalStoppingTime_of_A2
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg)
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) :
    IsGreatest
      ((fun τ : Ω → ℕ ↦ ∫ x, rewardProcess h₀ f g c (τ x) x ∂P) ''
        {τ | IsInfiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) τ ∧
          Integrable (fun x ↦ rewardProcess h₀ f g c (τ x) x) P})
      (∫ x, rewardProcess h₀ f g c
        (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x ∂P) := by
  have hopt_int :=
    integrable_stopped_rewardProcess_of_hasCompactLipschitzTrajectory
      P hh₀ hf hA2 hg_bdd hc
  refine ⟨⟨infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c,
    ⟨isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime_of_hasCompactLipschitzTrajectory
      hh₀ hf hA2 gMin gMax c, hopt_int⟩, rfl⟩, ?_⟩
  rintro y ⟨τ, ⟨_, hτ_int⟩, rfl⟩
  exact integral_mono hτ_int hopt_int
    (fun x ↦ rewardProcess_le_infiniteResnetOptimalStoppingTime hg_bdd hc (τ x) x)

end ConstructiveOptimalStopping

/-! ### Finiteness of optimal expected depth -/

section FinitenessOfExpectedDepth

private lemma stoppingTime_integrability_and_bound_of_measurable {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) {gMin gMax : ℝ}
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) (L₀ : ℕ)
    (hgL₀_int : Integrable (fun x ↦ g (resnetState h₀ f L₀ x)) P)
    (τ : Ω → ℕ) (hτ_meas : Measurable τ)
    (hYτ_int : Integrable (fun x ↦ rewardProcess h₀ f g c (τ x) x) P)
    (hopt : ∫ x, rewardProcess h₀ f g c L₀ x ∂P ≤ ∫ x, rewardProcess h₀ f g c (τ x) x ∂P) :
    Integrable (fun x ↦ (τ x : ℝ)) P ∧
    ∫ x, (τ x : ℝ) ∂P ≤ (gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ) ∧
    ∫⁻ x, (τ x : ℝ≥0∞) ∂P < ⊤ := by
  let φ : Ω → ℝ := fun x ↦ gMax - rewardProcess h₀ f g c (τ x) x
  have hφ_nonneg : ∀ x, 0 ≤ φ x := by
    intro x
    have hg_le : g (resnetState h₀ f (τ x) x) ≤ gMax :=
      (isBoundedUtility_iff.mp hg_bdd (resnetState h₀ f (τ x) x)).2
    have hmul_nonneg : 0 ≤ c * (τ x : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg (τ x))
    dsimp only [φ]
    rw [rewardProcess_apply]
    linarith
  have hφ_int : Integrable φ P := (integrable_const gMax).sub hYτ_int
  have hlint_eq :
      ∫⁻ x, ENNReal.ofReal (gMax - rewardProcess h₀ f g c (τ x) x) ∂P =
        ENNReal.ofReal (gMax - ∫ x, rewardProcess h₀ f g c (τ x) x ∂P) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all P hφ_nonneg)]
    congr 1
    rw [integral_sub (integrable_const gMax) hYτ_int, integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hYL₀_eq :
      ∫ x, rewardProcess h₀ f g c L₀ x ∂P =
        ∫ x, g (resnetState h₀ f L₀ x) ∂P - c * (L₀ : ℝ) := by
    simp_rw [rewardProcess_apply]
    rw [integral_sub hgL₀_int (integrable_const _), integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hsub_le :
      gMax - ∫ x, rewardProcess h₀ f g c (τ x) x ∂P ≤
        gMax - (∫ x, g (resnetState h₀ f L₀ x) ∂P - c * (L₀ : ℝ)) := by
    linarith [hopt, hYL₀_eq]
  have hmul_le :
      ENNReal.ofReal c * ∫⁻ x, (τ x : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (gMax - (∫ x, g (resnetState h₀ f L₀ x) ∂P - c * (L₀ : ℝ))) :=
    (ennreal_cost_mul_lintegral_le P h₀ f g hg_bdd hc.le τ hτ_meas).trans
      (hlint_eq.le.trans (ENNReal.ofReal_le_ofReal hsub_le))
  have hmul_lt_top : ENNReal.ofReal c * ∫⁻ x, (τ x : ℝ≥0∞) ∂P < ⊤ :=
    lt_of_le_of_lt hmul_le ENNReal.ofReal_lt_top
  have hlint_lt_top : ∫⁻ x, (τ x : ℝ≥0∞) ∂P < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hmul_lt_top
    exact lt_irrefl ⊤ hmul_lt_top
  have hτ_int : Integrable (fun x ↦ (τ x : ℝ)) P := by
    have hmeas_real : Measurable (fun x ↦ (τ x : ℝ)) := measurable_from_top.comp hτ_meas
    refine ⟨hmeas_real.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖(τ x : ℝ)‖₊ ∂P < ⊤
    have hnn : (fun x ↦ (‖(τ x : ℝ)‖₊ : ℝ≥0∞)) = fun x ↦ (τ x : ℝ≥0∞) := by
      ext x
      simp
    rwa [hnn]
  have hgτ_int : Integrable (fun x ↦ g (resnetState h₀ f (τ x) x)) P := by
    have hfun : (fun x ↦ g (resnetState h₀ f (τ x) x)) =
        (fun x ↦ rewardProcess h₀ f g c (τ x) x) + fun x ↦ c * (τ x : ℝ) := by
      ext x
      rw [Pi.add_apply, rewardProcess_apply]
      ring
    rw [hfun]
    exact hYτ_int.add (hτ_int.const_mul c)
  have hdecomp := expectedReward_eq_expectedUtility_sub_cost_mul_expectedDepth
    P h₀ f g c τ hgτ_int hτ_int
  have hgτ_le : ∫ x, g (resnetState h₀ f (τ x) x) ∂P ≤ gMax := by
    calc
      ∫ x, g (resnetState h₀ f (τ x) x) ∂P
        ≤ ∫ _ : Ω, gMax ∂P :=
          integral_mono hgτ_int (integrable_const gMax)
            (fun x ↦ (isBoundedUtility_iff.mp hg_bdd (resnetState h₀ f (τ x) x)).2)
      _ = gMax := by
          rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
            one_mul]
  have hcost_mul_le :
      c * ∫ x, (τ x : ℝ) ∂P ≤ gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P + c * (L₀ : ℝ) := by
    linarith [hopt, hYL₀_eq, hdecomp, hgτ_le]
  have hbound :
      ∫ x, (τ x : ℝ) ∂P ≤ (gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ) := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hc]
    calc
      (∫ x, (τ x : ℝ) ∂P - (L₀ : ℝ)) * c
        = c * ∫ x, (τ x : ℝ) ∂P - c * (L₀ : ℝ) := by ring
      _ ≤ gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P := sub_le_iff_le_add.mpr hcost_mul_le
  exact ⟨hτ_int, hbound, hlint_lt_top⟩

/-- General-filtration Theorem on finiteness of expected stopping depth: for any filtration `ℱ`
and any `τ : Ω → ℕ` satisfying `IsInfiniteStoppingTime ℱ τ` whose expected reward dominates
stopping at deterministic layer `L₀`, `(fun x ↦ (τ x : ℝ))` is `P`-integrable and satisfies the
exact upper bound `E[τ] ≤ (gMax - E[g(h_{L₀})]) / c + L₀` (proved via `lintegral` without
assuming integrability of `τ` upfront). -/
theorem expected_stoppingTime_le_of_optimal {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] [Add E] (ℱ : Filtration ℕ mΩ)
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) {gMin gMax : ℝ}
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) (L₀ : ℕ)
    (hgL₀_int : Integrable (fun x ↦ g (resnetState h₀ f L₀ x)) P)
    (τ : Ω → ℕ) (hτ : IsInfiniteStoppingTime ℱ τ)
    (hYτ_int : Integrable (fun x ↦ rewardProcess h₀ f g c (τ x) x) P)
    (hopt : ∫ x, rewardProcess h₀ f g c L₀ x ∂P ≤ ∫ x, rewardProcess h₀ f g c (τ x) x ∂P) :
    Integrable (fun x ↦ (τ x : ℝ)) P ∧
    ∫ x, (τ x : ℝ) ∂P ≤ (gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ) ∧
    ∫⁻ x, (τ x : ℝ≥0∞) ∂P < ⊤ :=
  stoppingTime_integrability_and_bound_of_measurable P h₀ f g hg_bdd hc L₀ hgL₀_int τ
    (measurable_of_isInfiniteStoppingTime hτ) hYτ_int hopt

/-- Under negative expected utility drift from layer `L₀` onward, the deterministic expected
stopping reward strictly decreases at every step `l ≥ L₀`. -/
theorem expectedReward_succ_lt_of_drift {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L₀ : ℕ)
    (hg_int : ∀ l, Integrable (fun x ↦ g (resnetState h₀ f l x)) P)
    (hdrift : ∀ l ≥ L₀,
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c)
    {l : ℕ} (hl : L₀ ≤ l) :
    ∫ x, rewardProcess h₀ f g c (l + 1) x ∂P < ∫ x, rewardProcess h₀ f g c l x ∂P := by
  have hY_int : ∀ m, Integrable (rewardProcess h₀ f g c m) P :=
    fun m ↦ (hg_int m).sub (integrable_const _)
  have hdiff_int :
      Integrable (fun x ↦ g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) P :=
    (hg_int (l + 1)).sub (hg_int l)
  have hsub_lt :
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) - c) ∂P < 0 := by
    rw [integral_sub hdiff_int (integrable_const c),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      sub_lt_zero]
    exact hdrift l hl
  have hrew :
      ∫ x, (rewardProcess h₀ f g c (l + 1) x - rewardProcess h₀ f g c l x) ∂P =
        ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) - c) ∂P := by
    congr 1
    ext x
    rw [rewardProcess_apply, rewardProcess_apply]
    push_cast
    ring
  rw [← sub_lt_zero, ← integral_sub (hY_int (l + 1)) (hY_int l), hrew]
  exact hsub_lt

/-- Under negative expected utility drift from layer `L₀` onward, stopping at layer `L₀` achieves
expected reward at least as large as stopping at any deterministic layer `l ≥ L₀`. -/
theorem expectedReward_le_of_drift {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L₀ : ℕ)
    (hg_int : ∀ l, Integrable (fun x ↦ g (resnetState h₀ f l x)) P)
    (hdrift : ∀ l ≥ L₀,
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c)
    {l : ℕ} (hl : L₀ ≤ l) :
    ∫ x, rewardProcess h₀ f g c l x ∂P ≤ ∫ x, rewardProcess h₀ f g c L₀ x ∂P := by
  induction hl with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (expectedReward_succ_lt_of_drift P h₀ f g c L₀ hg_int hdrift hm).le.trans ih

/-- Under negative expected utility drift from layer `L₀` onward, the supremum of deterministic
expected stopping rewards over `Set.Ici L₀` is attained at layer `L₀`. -/
theorem iSup_expectedReward_Ici_eq_of_drift {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L₀ : ℕ)
    (hg_int : ∀ l, Integrable (fun x ↦ g (resnetState h₀ f l x)) P)
    (hdrift : ∀ l ≥ L₀,
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c) :
    (⨆ l : Set.Ici L₀, ∫ x, rewardProcess h₀ f g c l.1 x ∂P) =
      ∫ x, rewardProcess h₀ f g c L₀ x ∂P := by
  refine le_antisymm
    (ciSup_le fun l ↦ expectedReward_le_of_drift P h₀ f g c L₀ hg_int hdrift l.2)
    (le_ciSup (f := fun l : Set.Ici L₀ ↦ ∫ x, rewardProcess h₀ f g c l.1 x ∂P)
      ⟨∫ x, rewardProcess h₀ f g c L₀ x ∂P,
        by rintro y ⟨l, rfl⟩; exact expectedReward_le_of_drift P h₀ f g c L₀ hg_int hdrift l.2⟩
      ⟨L₀, Set.mem_Ici.mpr le_rfl⟩)

private lemma integrable_utility_of_isBoundedUtility {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) (l : ℕ) :
    Integrable (fun x ↦ g (resnetState h₀ f l x)) P := by
  have hfun : (fun x ↦ g (resnetState h₀ f l x)) = rewardProcess h₀ f g 0 l := by
    ext x
    simp [rewardProcess_apply]
  rw [hfun]
  exact integrable_rewardProcess_of_isBoundedUtility P hh₀ hf hg hg_bdd 0 l

/-- Finiteness of optimal expected depth (direct negative-drift version): under Assumption A1
(`IsBoundedUtility g gMin gMax`), `0 < c`, and negative expected utility drift from layer `L₀`,
the constructive infinite-horizon optimal stopping time `τ^*` satisfies:
(a) `Integrable (fun x ↦ (τ^* x : ℝ)) P`,
(b) `∫ x, (τ^* x : ℝ) ∂P ≤ (gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ)`, and
(c) `∫⁻ x, (τ^* x : ℝ≥0∞) ∂P < ⊤`. -/
theorem finiteness_of_expected_optimal_depth {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c) (L₀ : ℕ)
    (hdrift : ∀ l ≥ L₀,
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c) :
    Integrable (fun x ↦ (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ)) P ∧
    ∫ x, (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ) ∂P ≤
      (gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ) ∧
    ∫⁻ x, (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ≥0∞) ∂P < ⊤ := by
  have hg_int := integrable_utility_of_isBoundedUtility P hh₀ hf hg hg_bdd
  have hsup_eq := iSup_expectedReward_Ici_eq_of_drift P h₀ f g c L₀ hg_int hdrift
  have hopt :
      ∫ x, rewardProcess h₀ f g c L₀ x ∂P ≤
        ∫ x, rewardProcess h₀ f g c
          (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x ∂P := by
    rw [← hsup_eq]
    exact ciSup_le fun l ↦
      expectedReward_le_infiniteResnetOptimalStoppingTime P hh₀ hf hg hg_bdd hc
        (fun _ ↦ l.1) (integrable_rewardProcess_of_isBoundedUtility P hh₀ hf hg hg_bdd c l.1)
  exact expected_stoppingTime_le_of_optimal P (resnetFiltration h₀ f hh₀ hf) h₀ f g hg_bdd hc L₀
    (hg_int L₀) (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c)
    (isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime h₀ f hh₀ hf g hg gMin gMax c)
    (integrable_stopped_rewardProcess_infiniteResnetOptimalStoppingTime P hh₀ hf hg hg_bdd hc)
    hopt

/-- Finiteness of optimal expected depth (Lipschitz and residual-norm version under Assumptions A1
and A2): if `HasCompactLipschitzTrajectory h₀ f g K Kg`, `IsBoundedUtility g gMin gMax`,
`∫ x, ‖f l (h_l(x))‖ ∂P ≤ δ` for all `l ≥ L₀`, and `(Kg : ℝ) * δ < c`, then `τ^*` satisfies
`Integrable (fun x ↦ (τ^* x : ℝ)) P`, the exact depth bound
`(gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ)`, and
`∫⁻ x, (τ^* x : ℝ≥0∞) ∂P < ⊤`. -/
theorem finiteness_of_expected_optimal_depth_of_hasCompactLipschitzTrajectory
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg)
    (hg_bdd : IsBoundedUtility g gMin gMax) (L₀ : ℕ) (δ c : ℝ)
    (hres : ∀ l ≥ L₀, ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P ≤ δ)
    (hc : (Kg : ℝ) * δ < c) :
    Integrable (fun x ↦ (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ)) P ∧
    ∫ x, (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ) ∂P ≤
      (gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ) ∧
    ∫⁻ x, (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ≥0∞) ∂P < ⊤ := by
  have hδ_nonneg : 0 ≤ δ :=
    (integral_nonneg fun x ↦ norm_nonneg (f L₀ (resnetState h₀ f L₀ x))).trans (hres L₀ le_rfl)
  have hc_pos : 0 < c := lt_of_le_of_lt (mul_nonneg Kg.coe_nonneg hδ_nonneg) hc
  have hgL₀_int : Integrable (fun x ↦ g (resnetState h₀ f L₀ x)) P :=
    integrable_utility_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 L₀
  have hYL₀_int : Integrable (rewardProcess h₀ f g c L₀) P :=
    integrable_rewardProcess_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 c L₀
  have hτ_int :=
    integrable_stopped_rewardProcess_of_hasCompactLipschitzTrajectory
      P hh₀ hf hA2 hg_bdd hc_pos
  have hopt :
      ∫ x, rewardProcess h₀ f g c L₀ x ∂P ≤
        ∫ x, rewardProcess h₀ f g c
          (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x) x ∂P :=
    integral_mono hYL₀_int hτ_int
      (fun x ↦ rewardProcess_le_infiniteResnetOptimalStoppingTime hg_bdd hc_pos L₀ x)
  exact expected_stoppingTime_le_of_optimal P (resnetFiltration h₀ f hh₀ hf) h₀ f g hg_bdd
    hc_pos L₀ hgL₀_int (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c)
    (isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime_of_hasCompactLipschitzTrajectory
      hh₀ hf hA2 gMin gMax c)
    hτ_int hopt

/-- Finiteness of optimal expected depth (global `LipschitzWith` and residual-norm version under
Assumption A1): if `g` is globally `Kg`-Lipschitz, `IsBoundedUtility g gMin gMax`,
`fun x ↦ ‖f l (h_l(x))‖` is `P`-integrable with `∫ x, ‖f l (h_l(x))‖ ∂P ≤ δ` for all `l ≥ L₀`,
and `(Kg : ℝ) * δ < c`, then `τ^*` satisfies `Integrable (fun x ↦ (τ^* x : ℝ)) P`, the exact
depth bound `(gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ)`, and
`∫⁻ x, (τ^* x : ℝ≥0∞) ∂P < ⊤`. -/
theorem finiteness_of_expected_optimal_depth_of_lipschitzWith
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {Kg : NNReal} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg_lip : LipschitzWith Kg g)
    (hg_bdd : IsBoundedUtility g gMin gMax) (L₀ : ℕ) (δ c : ℝ)
    (hint_res : ∀ l ≥ L₀, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P)
    (hres : ∀ l ≥ L₀, ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P ≤ δ)
    (hc : (Kg : ℝ) * δ < c) :
    Integrable (fun x ↦ (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ)) P ∧
    ∫ x, (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ) ∂P ≤
      (gMax - ∫ x, g (resnetState h₀ f L₀ x) ∂P) / c + (L₀ : ℝ) ∧
    ∫⁻ x, (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : ℝ≥0∞) ∂P < ⊤ := by
  have hδ_nonneg : 0 ≤ δ :=
    (integral_nonneg fun x ↦ norm_nonneg (f L₀ (resnetState h₀ f L₀ x))).trans (hres L₀ le_rfl)
  have hc_pos : 0 < c := lt_of_le_of_lt (mul_nonneg Kg.coe_nonneg hδ_nonneg) hc
  have hdrift := negative_expected_utility_drift_of_lipschitzWith
    P hh₀ hf hg_lip L₀ δ c hint_res hres hc
  exact finiteness_of_expected_optimal_depth P hh₀ hf hg_lip.continuous.measurable
    hg_bdd hc_pos L₀ hdrift

end FinitenessOfExpectedDepth

/-! ### Finite-to-infinite horizon stabilization -/

section HorizonStabilization

private lemma le_deterministicValueFn_resnetState {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) {L l m : ℕ}
    (hlm : l ≤ m) (hmL : m ≤ L) (x : Ω) :
    rewardProcess h₀ f g c m x ≤
      deterministicValueFn f g c L l (resnetState h₀ f l x) := by
  suffices ∀ d k, k ≤ m → m - k = d →
      rewardProcess h₀ f g c m x ≤
        deterministicValueFn f g c L k (resnetState h₀ f k x) from
    this (m - l) l hlm rfl
  intro d
  induction d with
  | zero =>
    intro k _ hsub
    have hk : k = m := by omega
    subst hk
    rw [rewardProcess_apply]
    exact le_deterministicValueFn f g c L k (resnetState h₀ f k x)
  | succ _ ih =>
    intro k _ hsub
    have hkl : k < L := by omega
    calc
      rewardProcess h₀ f g c m x
        ≤ deterministicValueFn f g c L (k + 1) (resnetState h₀ f (k + 1) x) :=
          ih (k + 1) (by omega) (by omega)
      _ ≤ max (rewardProcess h₀ f g c k x)
            (deterministicValueFn f g c L (k + 1) (resnetState h₀ f (k + 1) x)) :=
          le_max_right _ _
      _ = deterministicValueFn f g c L k (resnetState h₀ f k x) := by
          rw [deterministicValueFn_of_lt f g c hkl, rewardProcess_apply, resnetState_succ]

private lemma exists_eq_deterministicValueFn_resnetState {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) {L l : ℕ} (hl : l ≤ L) (x : Ω) :
    ∃ m ∈ Finset.Icc l L,
      deterministicValueFn f g c L l (resnetState h₀ f l x) =
        rewardProcess h₀ f g c m x := by
  suffices ∀ d k, k ≤ L → L - k = d →
      ∃ m ∈ Finset.Icc k L,
        deterministicValueFn f g c L k (resnetState h₀ f k x) =
          rewardProcess h₀ f g c m x from
    this (L - l) l hl rfl
  intro d
  induction d with
  | zero =>
    intro k _ hsub
    have hk : k = L := by omega
    subst hk
    exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
      by rw [deterministicValueFn_self, rewardProcess_apply]⟩
  | succ _ ih =>
    intro k _ hsub
    have hkL : k < L := by omega
    obtain ⟨m₁, hm₁, heq₁⟩ := ih (k + 1) hkL (by omega)
    have hm₁_le : k + 1 ≤ m₁ ∧ m₁ ≤ L := Finset.mem_Icc.mp hm₁
    rw [deterministicValueFn_of_lt f g c hkL, ← resnetState_succ, heq₁, ← rewardProcess_apply]
    rcases le_total (rewardProcess h₀ f g c m₁ x) (rewardProcess h₀ f g c k x) with hle | hle
    · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkL.le⟩, max_eq_left hle⟩
    · exact ⟨m₁, Finset.mem_Icc.mpr ⟨(Nat.le_succ k).trans hm₁_le.1, hm₁_le.2⟩,
        max_eq_right hle⟩

private lemma eventually_forall_le_of_forall_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ) {Q : ℕ → Ω → Prop}
    (hQ : ∀ l ≤ L, ∀ᵐ x ∂P, Q l x) :
    ∀ᵐ x ∂P, ∀ l ≤ L, Q l x := by
  induction L with
  | zero =>
    filter_upwards [hQ 0 le_rfl] with x hx l hl
    obtain rfl : l = 0 := by omega
    exact hx
  | succ N ih =>
    have ih' := ih (fun l hl ↦ hQ l (hl.trans (Nat.le_succ N)))
    filter_upwards [ih', hQ (N + 1) le_rfl] with x hx_le hx_succ l hl
    rcases lt_or_eq_of_le hl with hlt | rfl
    · exact hx_le l (Nat.lt_succ_iff.mp hlt)
    · exact hx_succ

private lemma infiniteResnetOptimalStoppingTime_ae_eq_of_snell_ae {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) {gMin gMax : ℝ} (hg_bdd : IsBoundedUtility g gMin gMax)
    {c : ℝ} (hc : 0 < c) {L : ℕ} (hL : infiniteHorizonBound gMin gMax c ≤ L)
    (hsnell : ∀ l ≤ L,
      resnetSnellEnvelope h₀ f hh₀ hf g c P L l =ᵐ[P]
        fun x ↦ deterministicValueFn f g c L l (resnetState h₀ f l x)) :
    infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c =ᵐ[P]
      fun x ↦ (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA := by
  have hae := eventually_forall_le_of_forall_ae P L hsnell
  filter_upwards [hae] with x hx
  set τ_inf := infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x
  let s : Finset ℕ := {l ∈ Finset.Icc 0 L |
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x}
  have hs : s.Nonempty := ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le L, le_rfl⟩,
    resnetSnellEnvelope_self h₀ f hh₀ hf g c P L x⟩⟩
  have hfin_eq : (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA = s.min' hs := by
    have hcoe := resnetOptimalStoppingTime_eq_min_eq h₀ f hh₀ hf g c P L x
    exact congrArg WithTop.untopA hcoe
  rw [hfin_eq]
  have hτ_inf_le : τ_inf ≤ L :=
    (infiniteResnetOptimalStoppingTime_le h₀ f g gMin gMax c x).trans hL
  have hτ_inf_mem : τ_inf ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le τ_inf, hτ_inf_le⟩, ?_⟩
    rw [hx τ_inf hτ_inf_le]
    obtain ⟨m, _, hm_eq⟩ := exists_eq_deterministicValueFn_resnetState h₀ f g c hτ_inf_le x
    exact le_antisymm
      (hm_eq.le.trans (rewardProcess_le_infiniteResnetOptimalStoppingTime hg_bdd hc m x))
      (by rw [rewardProcess_apply]; exact le_deterministicValueFn f g c L τ_inf _)
  have hfin_le : s.min' hs ≤ τ_inf := Finset.min'_le s τ_inf hτ_inf_mem
  refine le_antisymm ?_ hfin_le
  by_contra hlt
  rw [not_le] at hlt
  have hmin_mem : s.min' hs ∈ s := Finset.min'_mem s hs
  have hmin_le : s.min' hs ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmin_mem).1).2
  have hmin_eq :
      resnetSnellEnvelope h₀ f hh₀ hf g c P L (s.min' hs) x =
        rewardProcess h₀ f g c (s.min' hs) x :=
    (Finset.mem_filter.mp hmin_mem).2
  have hdom :
      rewardProcess h₀ f g c τ_inf x ≤ rewardProcess h₀ f g c (s.min' hs) x := by
    calc
      rewardProcess h₀ f g c τ_inf x
        ≤ deterministicValueFn f g c L (s.min' hs) (resnetState h₀ f (s.min' hs) x) :=
          le_deterministicValueFn_resnetState h₀ f g c hlt.le hτ_inf_le x
      _ = resnetSnellEnvelope h₀ f hh₀ hf g c P L (s.min' hs) x := (hx (s.min' hs) hmin_le).symm
      _ = rewardProcess h₀ f g c (s.min' hs) x := hmin_eq
  exact (lt_infiniteResnetOptimalStoppingTime_of_lt h₀ f g gMin gMax c x hlt).not_ge hdom

/-- Finite-to-infinite horizon stabilization: for every horizon
`L ≥ infiniteHorizonBound gMin gMax c`, the constructive infinite-horizon optimal stopping time
`infiniteResnetOptimalStoppingTime` agrees `P`-almost everywhere with the untopped finite-horizon
optimal stopping time `(resnetOptimalStoppingTime h₀ f hh₀ hf g c P L ·).untopA`. -/
theorem infiniteResnetOptimalStoppingTime_ae_eq_resnetOptimalStoppingTime
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) {gMin gMax : ℝ} (hg_bdd : IsBoundedUtility g gMin gMax)
    {c : ℝ} (hc : 0 < c) {L : ℕ} (hL : infiniteHorizonBound gMin gMax c ≤ L) :
    infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c =ᵐ[P]
      fun x ↦ (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA :=
  infiniteResnetOptimalStoppingTime_ae_eq_of_snell_ae P h₀ f hh₀ hf g hg_bdd hc hL
    (fun _ hl ↦ resnetSnellEnvelope_ae_eq_deterministicValueFn_of_isBoundedUtility
      P hh₀ hf hg hg_bdd c hl)

/-- Under Assumptions A1 and A2, `infiniteResnetOptimalStoppingTime` agrees `P`-almost everywhere
with `(resnetOptimalStoppingTime h₀ f hh₀ hf g c P L ·).untopA` for all
`L ≥ infiniteHorizonBound gMin gMax c` without requiring global measurability of `g`. -/
theorem infiniteResnetOptimalStoppingTime_ae_eq_resnetOptimalStoppingTime_of_A2
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) {K : Set E} {Kg : NNReal}
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) {gMin gMax : ℝ}
    (hg_bdd : IsBoundedUtility g gMin gMax) {c : ℝ} (hc : 0 < c)
    {L : ℕ} (hL : infiniteHorizonBound gMin gMax c ≤ L) :
    infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c =ᵐ[P]
      fun x ↦ (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA :=
  infiniteResnetOptimalStoppingTime_ae_eq_of_snell_ae P h₀ f hh₀ hf g hg_bdd hc hL
    (fun _ hl ↦ resnetSnellEnvelope_ae_eq_deterministicValueFn_of_hasCompactLipschitzTrajectory
      P hh₀ hf hA2 c hl)

/-- `WithTop ℕ`-valued stabilization: for `L ≥ infiniteHorizonBound gMin gMax c`,
`(infiniteResnetOptimalStoppingTime · : WithTop ℕ)` agrees `P`-almost everywhere with
`resnetOptimalStoppingTime h₀ f hh₀ hf g c P L`. -/
theorem coe_infiniteResnetOptimalStoppingTime_ae_eq_resnetOptimalStoppingTime
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) {gMin gMax : ℝ} (hg_bdd : IsBoundedUtility g gMin gMax)
    {c : ℝ} (hc : 0 < c) {L : ℕ} (hL : infiniteHorizonBound gMin gMax c ≤ L) :
    (fun x ↦ (infiniteResnetOptimalStoppingTime h₀ f g gMin gMax c x : WithTop ℕ)) =ᵐ[P]
      resnetOptimalStoppingTime h₀ f hh₀ hf g c P L := by
  have hae := infiniteResnetOptimalStoppingTime_ae_eq_resnetOptimalStoppingTime
    P h₀ f hh₀ hf g hg hg_bdd hc hL
  filter_upwards [hae] with x hx
  have hle := resnetOptimalStoppingTime_le h₀ f hh₀ hf g c P L x
  have hne : resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hle
  cases h : resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x with
  | top => exact absurd h hne
  | coe n =>
    rw [h] at hx
    exact congrArg Nat.cast hx

end HorizonStabilization

/-! ### Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def infWitnessMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure infWitnessMeasure :=
  ⟨by
    simp only [infWitnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem, Set.mem_univ, smul_eq_mul, mul_one, one_div,
      ENNReal.inv_two_add_inv_two]⟩

private noncomputable def infWitnessH0 (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[1, 0] else !₂[0, 0]

private noncomputable def infWitnessResidual (l : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 4 : ℝ) ^ l • v

private noncomputable def infWitnessUtility (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min 3 ‖v‖

private noncomputable def infWitnessTrueScale : ℕ → ℝ
  | 0 => 1
  | l + 1 => (1 + (1 / 4 : ℝ) ^ l) * infWitnessTrueScale l

private lemma infWitnessTrueScale_nonneg (l : ℕ) : 0 ≤ infWitnessTrueScale l := by
  induction l with
  | zero => norm_num [infWitnessTrueScale]
  | succ k ih =>
    rw [infWitnessTrueScale]
    exact mul_nonneg (by positivity) ih

private lemma infWitnessTrueScale_le (l : ℕ) :
    infWitnessTrueScale l ≤ 3 - 2 * (1 / 2 : ℝ) ^ l := by
  induction l with
  | zero => norm_num [infWitnessTrueScale]
  | succ k ih =>
    rw [infWitnessTrueScale, pow_succ']
    set r : ℝ := (1 / 2 : ℝ) ^ k
    have hr_nonneg : 0 ≤ r := by positivity
    have hquarter : (1 / 4 : ℝ) ^ k = r ^ 2 := by
      dsimp only [r]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hquarter]
    have hmul : (1 + r ^ 2) * infWitnessTrueScale k ≤ (1 + r ^ 2) * (3 - 2 * r) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hid : (3 - 2 * (1 / 2 * r)) - (1 + r ^ 2) * (3 - 2 * r) =
        r * (1 - r) * (1 - 2 * r) := by ring
    have hpoly : 0 ≤ r * (1 - r) * (1 - 2 * r) := by
      rcases k with _ | _ | m
      · norm_num [r]
      · norm_num [r]
      · have hm : r ≤ 1 / 4 := by
          dsimp only [r]
          have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num) (by omega : 2 ≤ m + 2)
          norm_num at hpow ⊢
          exact hpow
        have h1 : 0 ≤ 1 - r := by linarith
        have h2 : 0 ≤ 1 - 2 * r := by linarith
        exact mul_nonneg (mul_nonneg hr_nonneg h1) h2
    linarith

private lemma infWitnessState_false (l : ℕ) :
    resnetState infWitnessH0 infWitnessResidual l false = 0 := by
  induction l with
  | zero =>
    ext i
    fin_cases i <;> simp [infWitnessH0]
  | succ k ih =>
    rw [resnetState_succ, ih, infWitnessResidual, smul_zero, add_zero]

private lemma infWitnessState_true (l : ℕ) :
    resnetState infWitnessH0 infWitnessResidual l true =
      infWitnessTrueScale l • !₂[1, 0] := by
  induction l with
  | zero =>
    simp [infWitnessH0, infWitnessTrueScale]
  | succ k ih =>
    rw [resnetState_succ, ih, infWitnessResidual, smul_smul, ← add_smul, infWitnessTrueScale]
    congr 1
    ring

private lemma norm_infWitness_unit : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma norm_infWitnessState_true (l : ℕ) :
    ‖resnetState infWitnessH0 infWitnessResidual l true‖ = infWitnessTrueScale l := by
  rw [infWitnessState_true, norm_smul, norm_infWitness_unit, mul_one,
    Real.norm_of_nonneg (infWitnessTrueScale_nonneg l)]

private lemma norm_infWitnessState_le (l : ℕ) (b : Bool) :
    ‖resnetState infWitnessH0 infWitnessResidual l b‖ ≤ 3 := by
  cases b
  · rw [infWitnessState_false, norm_zero]
    norm_num
  · rw [norm_infWitnessState_true]
    exact (infWitnessTrueScale_le l).trans (by
      have hpos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ l := by positivity
      linarith)

private lemma infWitness_optimal_true :
    infiniteResnetOptimalStoppingTime infWitnessH0 infWitnessResidual infWitnessUtility
      0 3 (1 / 2) true = 1 := by
  rw [infiniteResnetOptimalStoppingTime_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [infiniteHorizonBound_def]
    omega
  · intro j _
    rw [rewardProcess_apply, rewardProcess_apply, infWitnessUtility, infWitnessUtility,
      min_eq_right (norm_infWitnessState_le 1 true), min_eq_right (norm_infWitnessState_le j true),
      norm_infWitnessState_true 1, norm_infWitnessState_true j]
    have hs1 : infWitnessTrueScale 1 = 2 := by norm_num [infWitnessTrueScale]
    rw [hs1]
    rcases j with _ | _ | _ | m
    · norm_num [infWitnessTrueScale]
    · norm_num [infWitnessTrueScale]
    · norm_num [infWitnessTrueScale]
    · have hle := infWitnessTrueScale_le (m + 3)
      have hpos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (m + 3) := by positivity
      have hm_cast : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 3)
      linarith
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [rewardProcess_apply, rewardProcess_apply, infWitnessUtility, infWitnessUtility,
      norm_infWitnessState_true 0, norm_infWitnessState_true 1]
    norm_num [infWitnessTrueScale]

private lemma infWitness_optimal_false :
    infiniteResnetOptimalStoppingTime infWitnessH0 infWitnessResidual infWitnessUtility
      0 3 (1 / 2) false = 0 := by
  rw [infiniteResnetOptimalStoppingTime_eq_iff]
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · intro j _
    rw [rewardProcess_apply, rewardProcess_apply, infWitnessState_false, infWitnessState_false,
      infWitnessUtility, norm_zero]
    norm_num
  · intro j hj
    omega

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` over the fair-coin input
probability space on `Bool`: constructs a non-constant initial representation `h₀`, non-zero
decaying residual maps `f`, compact closed ball `K`, and bounded Lipschitz utility `g` satisfying
Assumptions A1 and A2, negative expected utility drift, `IsInfiniteStoppingTime`, global
expected-reward attainment (`IsGreatest`), non-constant input-adaptive stopping (`τ^* true = 1`
and `τ^* false = 0`), `Integrable (fun x ↦ (τ^* x : ℝ)) P`, `∫⁻ x, (τ^* x : ℝ≥0∞) ∂P < ⊤`,
and the exact expected-depth upper bound. -/
theorem exists_infiniteHorizon_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (h₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))),
      let τ := infiniteResnetOptimalStoppingTime h₀ f g 0 3 (1 / 2)
      h₀ true ≠ h₀ false ∧
      f 0 (h₀ true) ≠ 0 ∧
      IsBoundedUtility g 0 3 ∧
      HasCompactLipschitzTrajectory h₀ f g K 1 ∧
      IsInfiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) τ ∧
      τ true = 1 ∧
      τ false = 0 ∧
      τ true ≠ τ false ∧
      IsGreatest
        ((fun σ : Bool → ℕ ↦ ∫ x, rewardProcess h₀ f g (1 / 2) (σ x) x ∂P) ''
          {σ | IsInfiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) σ ∧
            Integrable (fun x ↦ rewardProcess h₀ f g (1 / 2) (σ x) x) P})
        (∫ x, rewardProcess h₀ f g (1 / 2) (τ x) x ∂P) ∧
      Integrable (fun x ↦ (τ x : ℝ)) P ∧
      ∫ x, (τ x : ℝ) ∂P ≤
        (3 - ∫ x, g (resnetState h₀ f 2 x) ∂P) / (1 / 2 : ℝ) + (2 : ℝ) ∧
      ∫⁻ x, (τ x : ℝ≥0∞) ∂P < ⊤ := by
  have hh₀ : Measurable infWitnessH0 := Measurable.of_discrete
  have hf : ∀ l, Measurable (infWitnessResidual l) :=
    fun l ↦ (continuous_const_smul ((1 / 4 : ℝ) ^ l)).measurable
  have hg : Measurable infWitnessUtility :=
    (continuous_const.min continuous_norm).measurable
  have hne_h0 : infWitnessH0 true ≠ infWitnessH0 false := by
    intro heq
    have h0 : infWitnessH0 true 0 = infWitnessH0 false 0 := congrArg (fun v ↦ v 0) heq
    norm_num [infWitnessH0] at h0
  have hne_f0 : infWitnessResidual 0 (infWitnessH0 true) ≠ 0 := by
    intro heq
    have h0 : infWitnessResidual 0 (infWitnessH0 true) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun v ↦ v 0) heq
    norm_num [infWitnessResidual, infWitnessH0] at h0
  have hbdd : IsBoundedUtility infWitnessUtility 0 3 := fun v ↦
    ⟨le_min (by norm_num) (norm_nonneg v), min_le_left _ _⟩
  have hA2 : HasCompactLipschitzTrajectory infWitnessH0 infWitnessResidual infWitnessUtility
      (Metric.closedBall 0 3) 1 := by
    refine ⟨isCompact_closedBall 0 3,
      fun l b ↦ (mem_closedBall_zero_iff).mpr (norm_infWitnessState_le l b), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have hu3 : ‖u‖ ≤ 3 := mem_closedBall_zero_iff.mp hu
    have hv3 : ‖v‖ ≤ 3 := mem_closedBall_zero_iff.mp hv
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, infWitnessUtility, min_eq_right hu3,
      min_eq_right hv3]
    exact (abs_norm_sub_norm_le u v).trans_eq (dist_eq_norm u v).symm
  have hres : ∀ l ≥ 2,
      ∫ x, ‖infWitnessResidual l (resnetState infWitnessH0 infWitnessResidual l x)‖
        ∂infWitnessMeasure ≤ (1 / 4 : ℝ) := by
    intro l hl
    have hint := integrable_norm_residual_of_hasCompactLipschitzTrajectory
      infWitnessMeasure hh₀ hf hA2 l
    have hpt : ∀ x,
        ‖infWitnessResidual l (resnetState infWitnessH0 infWitnessResidual l x)‖ ≤
          (1 / 4 : ℝ) := by
      intro x
      rw [infWitnessResidual, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpow : (1 / 4 : ℝ) ^ l ≤ (1 / 16 : ℝ) := by
        have hle := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hl
        norm_num at hle ⊢
        exact hle
      calc
        (1 / 4 : ℝ) ^ l * ‖resnetState infWitnessH0 infWitnessResidual l x‖
          ≤ (1 / 16 : ℝ) * 3 :=
            mul_le_mul hpow (norm_infWitnessState_le l x) (norm_nonneg _) (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    calc
      ∫ x, ‖infWitnessResidual l (resnetState infWitnessH0 infWitnessResidual l x)‖
          ∂infWitnessMeasure
        ≤ ∫ _ : Bool, (1 / 4 : ℝ) ∂infWitnessMeasure :=
            integral_mono hint (integrable_const _) hpt
      _ = (1 / 4 : ℝ) := by
            rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
              one_mul]
  have hstop := isInfiniteStoppingTime_infiniteResnetOptimalStoppingTime
    infWitnessH0 infWitnessResidual hh₀ hf infWitnessUtility hg 0 3 (1 / 2)
  have hgreat := isGreatest_expectedReward_infiniteResnetOptimalStoppingTime
    infWitnessMeasure hh₀ hf hg hbdd (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨hint_depth, hbound_depth, hlint_depth⟩ :=
    finiteness_of_expected_optimal_depth_of_hasCompactLipschitzTrajectory
      infWitnessMeasure hh₀ hf hA2 hbdd 2 (1 / 4) (1 / 2) hres (by norm_num)
  exact ⟨infWitnessMeasure, inferInstance, infWitnessH0, infWitnessResidual, hh₀, hf,
    infWitnessUtility, Metric.closedBall 0 3, hne_h0, hne_f0, hbdd, hA2, hstop,
    infWitness_optimal_true, infWitness_optimal_false,
    by rw [infWitness_optimal_true, infWitness_optimal_false]; decide,
    hgreat, hint_depth, hbound_depth, hlint_depth⟩

end Witnesses

end Papers.arxiv_2506_16862
