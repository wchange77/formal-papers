module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2209_03811.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution

/-!
# Existence and Uniqueness of Multi-Agent Performative Stable Solutions (`arXiv:2209.03811v1`)

Expected-gradient Lipschitz continuity (`Lemma 2`, `main.tex:514`), the repeated risk minimization
map `\mathcal{M}`, and the necessary and sufficient sensitivity threshold `\epsilon_{\mathrm{avg}} <
\mu / L` for existence and uniqueness of the multi-agent performative stable (`Multi-PS`) fixed
point (`Proposition 1`, `main.tex:393`) of Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent
Performative Prediction with Greedy Deployment and Consensus Seeking Agents* (`arXiv:2209.03811v1`,
2022-09-08).

## Main declarations

* Expected-gradient continuity (`Lemma 2`, `main.tex:514`):
  `Papers.arxiv_2209_03811.norm_expectedGrad_sub_le`,
  `Papers.arxiv_2209_03811.norm_avgExpectedGrad_sub_le`,
  `Papers.arxiv_2209_03811.hasLipschitzGrad_avgExpectedLoss`.
* Repeated risk minimization map & Multi-PS characterization:
  `Papers.arxiv_2209_03811.existsUnique_isMinOn_avgExpectedLoss`,
  `Papers.arxiv_2209_03811.multiAgentMap`, `Papers.arxiv_2209_03811.multiAgentMap_isMinOn`,
  `Papers.arxiv_2209_03811.multiAgentMap_eq_iff`,
  `Papers.arxiv_2209_03811.avgExpectedGrad_multiAgentMap_eq_zero`,
  `Papers.arxiv_2209_03811.sum_expectedGrad_multiAgentMap_eq_zero`,
  `Papers.arxiv_2209_03811.isFixedPt_multiAgentMap_iff_avgExpectedGrad_eq_zero`,
  `Papers.arxiv_2209_03811.norm_multiAgentMap_sub_le`.
* `Proposition 1` (contraction & unique fixed point vs. Gaussian divergence above threshold):
  `Papers.arxiv_2209_03811.contractingWith_multiAgentMap`,
  `Papers.arxiv_2209_03811.existsUnique_isFixedPt_multiAgentMap`,
  `Papers.arxiv_2209_03811.exists_gaussian_instance_multiAgentMap_diverge`.

## Source correspondence

* Section 3 & Appendix A: `Proposition 1` (`main.tex:393`, Eq. (11) at `main.tex:395`), Eq. (4)
  (`main.tex:284`), `Lemma 2` (`main.tex:514`, Eq. (20) at `main.tex:517`), and Eq. (29)
  (`main.tex:842`).
-/

public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2209_03811

/-! ### 1. Continuity of Expected Gradients (`Lemma 2`, `main.tex:514`) -/

section ExpectedGradContinuity

variable {d n : ℕ} {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]

/-- **Continuity of `\nabla f_i`** (`Lemma 2`, `main.tex:514`, Eq. (20) at `main.tex:517`): under
`HasExpectedGradient`, joint `L`-smoothness (`A2`), and `ε`-sensitivity (`A3`) on a space with
measurable extended distance,
`‖expectedGrad D g i θ₀ θ - expectedGrad D g i θ₁ θ'‖ ≤ L * ‖θ₀ - θ₁‖ + L * ε i * ‖θ - θ'‖`. -/
theorem norm_expectedGrad_sub_le
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (i : Fin n) (θ₀ θ₁ θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖expectedGrad D g i θ₀ θ - expectedGrad D g i θ₁ θ'‖ ≤
      L * ‖θ₀ - θ₁‖ + L * ε i * ‖θ - θ'‖ := by
  have hPθ : IsProbabilityMeasure (D i θ) := hgrad.1 i θ
  have h1 : ‖expectedGrad D g i θ₀ θ - expectedGrad D g i θ₁ θ‖ ≤ L * ‖θ₀ - θ₁‖ := by
    rw [expectedGrad_def, expectedGrad_def]
    exact Performative.norm_integral_sub_integral_le_of_pointwise
      (fun z ↦ by simpa only [dist_self, add_zero] using hsmooth.2.2 θ₀ θ₁ z z)
      (hgrad.2.2.1 i θ₀ θ) (hgrad.2.2.1 i θ₁ θ)
  have h2 : ‖expectedGrad D g i θ₁ θ - expectedGrad D g i θ₁ θ'‖ ≤ L * ε i * ‖θ - θ'‖ := by
    rw [expectedGrad_def, expectedGrad_def]
    have hlip_z : ∀ z₁ z₂ : Z, ‖g θ₁ z₁ - g θ₁ z₂‖ ≤ L * dist z₁ z₂ := fun z₁ z₂ ↦ by
      simpa only [sub_self, norm_zero, zero_add] using hsmooth.2.2 θ₁ θ₁ z₁ z₂
    have hkr := Performative.norm_integral_grad_sub_le_of_isEpsilonSensitive
      (g := g) (x := θ₁) (hsens i).2 hsmooth.1.le hlip_z hd
      (hgrad.2.2.1 i θ₁ θ) (hgrad.2.2.1 i θ₁ θ')
    rwa [dist_eq_norm] at hkr
  calc ‖expectedGrad D g i θ₀ θ - expectedGrad D g i θ₁ θ'‖
      = ‖(expectedGrad D g i θ₀ θ - expectedGrad D g i θ₁ θ) +
          (expectedGrad D g i θ₁ θ - expectedGrad D g i θ₁ θ')‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖expectedGrad D g i θ₀ θ - expectedGrad D g i θ₁ θ‖ +
          ‖expectedGrad D g i θ₁ θ - expectedGrad D g i θ₁ θ'‖ := norm_add_le _ _
    _ ≤ L * ‖θ₀ - θ₁‖ + L * ε i * ‖θ - θ'‖ := add_le_add h1 h2

/-- Network-averaged expected gradient Lipschitz bound: under `[NeZero n]`, `HasExpectedGradient`,
`A2`, and `A3`,
`‖avgExpectedGrad D g θ₀ θ - avgExpectedGrad D g θ₁ θ'‖` is at most
`L * ‖θ₀ - θ₁‖ + L * avgSensitivity ε * ‖θ - θ'‖`. -/
theorem norm_avgExpectedGrad_sub_le [NeZero n]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (θ₀ θ₁ θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖avgExpectedGrad D g θ₀ θ - avgExpectedGrad D g θ₁ θ'‖ ≤
      L * ‖θ₀ - θ₁‖ + L * avgSensitivity ε * ‖θ - θ'‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [avgExpectedGrad_def, avgExpectedGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (expectedGrad D g i θ₀ θ - expectedGrad D g i θ₁ θ')‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖expectedGrad D g i θ₀ θ - expectedGrad D g i θ₁ θ'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (L * ‖θ₀ - θ₁‖ + L * ε i * ‖θ - θ'‖) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_expectedGrad_sub_le hgrad hsmooth hsens hd i _ _ _ _)
          (inv_nonneg.mpr hn_pos.le)
    _ = L * ‖θ₀ - θ₁‖ + L * avgSensitivity ε * ‖θ - θ'‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, avgSensitivity_def]
        have hsum_ε : ∑ i : Fin n, L * ε i * ‖θ - θ'‖ =
            L * (∑ i : Fin n, ε i) * ‖θ - θ'‖ := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hsum_ε]
        field_simp [hn_pos.ne']

/-- For any fixed deployed vector `θbar`, `avgExpectedLoss D ℓ · θbar` has `L`-Lipschitz gradient
`avgExpectedGrad D g · θbar` (`TauCeti.HasLipschitzGrad`). -/
theorem hasLipschitzGrad_avgExpectedLoss [NeZero n]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hgrad : HasExpectedGradient D ℓ g) (hsmooth : IsJointlySmoothLoss L ℓ g)
    (θbar : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad L (fun x ↦ avgExpectedLoss D ℓ x θbar)
      (fun x ↦ avgExpectedGrad D g x θbar) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨hsmooth.1.le, fun x ↦ hgrad.hasFDerivAt_avg x θbar, fun x y ↦ ?_⟩
  dsimp only
  rw [avgExpectedGrad_def, avgExpectedGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hi : ∀ i : Fin n, ‖expectedGrad D g i x θbar - expectedGrad D g i y θbar‖ ≤ L * ‖x - y‖ :=
    fun i ↦ by
      have hP : IsProbabilityMeasure (D i θbar) := hgrad.1 i θbar
      rw [expectedGrad_def, expectedGrad_def]
      exact Performative.norm_integral_sub_integral_le_of_pointwise
        (fun z ↦ by simpa only [dist_self, add_zero] using hsmooth.2.2 x y z z)
        (hgrad.2.2.1 i x θbar) (hgrad.2.2.1 i y θbar)
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (expectedGrad D g i x θbar - expectedGrad D g i y θbar)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖expectedGrad D g i x θbar - expectedGrad D g i y θbar‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i) (inv_nonneg.mpr hn_pos.le)
    _ = L * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_pos.ne']

end ExpectedGradContinuity

/-! ### 2. Repeated Risk Minimization Map & Proposition 1 (`main.tex:393`) -/

section ExistenceAndUniqueness

variable {d n : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Under `A1` (`IsExpectedStronglyConvex D ℓ μ`), for every deployed decision `θ`, the network
expected loss `θ' ↦ avgExpectedLoss D ℓ θ' θ` admits a unique global minimizer on `ℝ^d`. -/
theorem existsUnique_isMinOn_avgExpectedLoss
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : ℝ}
    (hsc : IsExpectedStronglyConvex D ℓ μ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∃! θStar : EuclideanSpace ℝ (Fin d),
      IsMinOn (fun θ' ↦ avgExpectedLoss D ℓ θ' θ) Set.univ θStar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hsc.1 (hsc.2 θ)

/-- The multi-agent repeated risk minimization map `\mathcal{M}(\theta)` (Eq. (11) at
`main.tex:395`), mapping a deployed decision vector `θ` to the unique global minimizer of
`θ' ↦ avgExpectedLoss D ℓ θ' θ`. -/
@[nolint defsWithUnderscore]
noncomputable def multiAgentMap
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : ℝ}
    (hsc : IsExpectedStronglyConvex D ℓ μ) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (existsUnique_isMinOn_avgExpectedLoss hsc θ).choose

/-- `multiAgentMap hsc θ` globally minimizes `θ' ↦ avgExpectedLoss D ℓ θ' θ`. -/
theorem multiAgentMap_isMinOn
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : ℝ}
    (hsc : IsExpectedStronglyConvex D ℓ μ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun θ' ↦ avgExpectedLoss D ℓ θ' θ) Set.univ (multiAgentMap hsc θ) :=
  (existsUnique_isMinOn_avgExpectedLoss hsc θ).choose_spec.1

/-- Uniqueness characterization for `multiAgentMap hsc θ`. -/
theorem multiAgentMap_eq_iff
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : ℝ}
    (hsc : IsExpectedStronglyConvex D ℓ μ) {θ θStar : EuclideanSpace ℝ (Fin d)} :
    multiAgentMap hsc θ = θStar ↔
      IsMinOn (fun θ' ↦ avgExpectedLoss D ℓ θ' θ) Set.univ θStar :=
  ⟨fun h ↦ h ▸ multiAgentMap_isMinOn hsc θ,
    fun h ↦ ((existsUnique_isMinOn_avgExpectedLoss hsc θ).choose_spec.2 θStar h).symm⟩

/-- First-order optimality of `multiAgentMap hsc θ`: the averaged expected gradient vanishes at
`multiAgentMap hsc θ`. -/
theorem avgExpectedGrad_multiAgentMap_eq_zero
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ) (θ : EuclideanSpace ℝ (Fin d)) :
    avgExpectedGrad D g (multiAgentMap hsc θ) θ = 0 := by
  have hmin := multiAgentMap_isMinOn hsc θ
  have hloc : IsLocalMin (fun x ↦ avgExpectedLoss D ℓ x θ) (multiAgentMap hsc θ) :=
    Filter.Eventually.of_forall fun y ↦ hmin (Set.mem_univ y)
  have hf0 := hloc.hasFDerivAt_eq_zero (hgrad.hasFDerivAt_avg (multiAgentMap hsc θ) θ)
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

/-- Sum-of-gradients optimality condition (`main.tex:810-811`): when `[NeZero n]`,
`∑ i, expectedGrad D g i (multiAgentMap hsc θ) θ = 0`. -/
theorem sum_expectedGrad_multiAgentMap_eq_zero [NeZero n]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, expectedGrad D g i (multiAgentMap hsc θ) θ = 0 := by
  have h0 := avgExpectedGrad_multiAgentMap_eq_zero hgrad hsc θ
  rw [avgExpectedGrad_def, smul_eq_zero] at h0
  exact h0.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)))

/-- Characterization of Multi-PS fixed points (Eq. (4) at `main.tex:284` and `main.tex:392`):
`θps` is a fixed point of `multiAgentMap hsc` if and only if `avgExpectedGrad D g θps θps = 0`. -/
theorem isFixedPt_multiAgentMap_iff_avgExpectedGrad_eq_zero
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ) (θps : EuclideanSpace ℝ (Fin d)) :
    IsFixedPt (multiAgentMap hsc) θps ↔ avgExpectedGrad D g θps θps = 0 := by
  rw [IsFixedPt, multiAgentMap_eq_iff]
  have hconv : ConvexOn ℝ Set.univ (fun x ↦ avgExpectedLoss D ℓ x θps) :=
    strongConvexOn_zero.mp ((hsc.2 θps).mono hsc.1.le)
  exact PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn hconv
    (fun x ↦ PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (hgrad.hasFDerivAt_avg x θps)) θps

/-- Lipschitz modulus of `\mathcal{M}` (Eq. (29) at `main.tex:842`): under `A1`--`A3`,
`‖multiAgentMap hsc θ - multiAgentMap hsc θ'‖ ≤ (avgSensitivity ε * L / μ) * ‖θ - θ'‖`. -/
theorem norm_multiAgentMap_sub_le [NeZero n] [PseudoMetricSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {μ L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖multiAgentMap hsc θ - multiAgentMap hsc θ'‖ ≤
      (avgSensitivity ε * L / μ) * ‖θ - θ'‖ := by
  let x₁ := multiAgentMap hsc θ
  let x₂ := multiAgentMap hsc θ'
  have hopt₁ : Performative.IsFirstOrderOptimalOn Set.univ
      (fun x ↦ avgExpectedGrad D g x θ) x₁ :=
    Performative.isFirstOrderOptimalOn_of_isMinOn convex_univ (Set.mem_univ x₁)
      (multiAgentMap_isMinOn hsc θ) (hgrad.hasFDerivAt_avg x₁ θ)
  have hopt₂ : Performative.IsFirstOrderOptimalOn Set.univ
      (fun x ↦ avgExpectedGrad D g x θ') x₂ :=
    Performative.isFirstOrderOptimalOn_of_isMinOn convex_univ (Set.mem_univ x₂)
      (multiAgentMap_isMinOn hsc θ') (hgrad.hasFDerivAt_avg x₂ θ')
  have hshift : ‖avgExpectedGrad D g x₂ θ - avgExpectedGrad D g x₂ θ'‖ ≤
      L * avgSensitivity ε * ‖θ - θ'‖ := by
    simpa only [sub_self, norm_zero, mul_zero, zero_add] using
      norm_avgExpectedGrad_sub_le hgrad hsmooth hsens hd x₂ x₂ θ θ'
  have hbound := Performative.norm_sub_le_of_isFirstOrderOptimalOn_strongConvex
    hsc.1 (hsc.2 θ) (hgrad.hasFDerivAt_avg x₁ θ) (hgrad.hasFDerivAt_avg x₂ θ)
    hopt₁ hopt₂ hshift
  calc ‖x₁ - x₂‖ ≤ (L * avgSensitivity ε * ‖θ - θ'‖) / μ := hbound
    _ = (avgSensitivity ε * L / μ) * ‖θ - θ'‖ := by ring

/-- **Proposition 1, Part 1 (Contraction of `\mathcal{M}`, `main.tex:393`)**: under `A1`--`A3`
and `avgSensitivity ε < μ / L`, `\mathcal{M}` is a strict contraction on `ℝ^d` with contraction
factor `Real.toNNReal (avgSensitivity ε * L / μ) < 1`. -/
theorem contractingWith_multiAgentMap [NeZero n] [PseudoMetricSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {μ L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hε_lt : avgSensitivity ε < μ / L) :
    ContractingWith (Real.toNNReal (avgSensitivity ε * L / μ)) (multiAgentMap hsc) := by
  have hε_nn : 0 ≤ avgSensitivity ε := avgSensitivity_nonneg fun i ↦ (hsens i).1.le
  have hK_nn : 0 ≤ avgSensitivity ε * L / μ :=
    div_nonneg (mul_nonneg hε_nn hsmooth.1.le) hsc.1.le
  have hK_lt : avgSensitivity ε * L / μ < 1 := by
    rw [div_lt_one hsc.1]
    exact (lt_div_iff₀ hsmooth.1).mp hε_lt
  refine ⟨(Real.toNNReal_lt_one).mpr hK_lt, LipschitzWith.of_dist_le_mul fun θ θ' ↦ ?_⟩
  rw [Real.coe_toNNReal _ hK_nn, dist_eq_norm, dist_eq_norm]
  exact norm_multiAgentMap_sub_le hgrad hsc hsmooth hsens hd θ θ'

/-- **Proposition 1, Part 1 (Unique Multi-PS Fixed Point, `main.tex:393`)**: under `A1`--`A3`
and `avgSensitivity ε < μ / L`, `\mathcal{M}` admits a unique fixed point `θps = \mathcal{M}(θps)`,
and iterates `\mathcal{M}^T(θ₀)` from every starting point `θ₀` converge to `θps`. -/
theorem existsUnique_isFixedPt_multiAgentMap [NeZero n] [PseudoMetricSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {μ L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hε_lt : avgSensitivity ε < μ / L) :
    ∃! θps : EuclideanSpace ℝ (Fin d),
      IsFixedPt (multiAgentMap hsc) θps ∧
        ∀ θ₀ : EuclideanSpace ℝ (Fin d),
          Tendsto (fun T : ℕ ↦ (multiAgentMap hsc)^[T] θ₀) atTop (𝓝 θps) := by
  have hcontr := contractingWith_multiAgentMap hgrad hsc hsmooth hsens hd hε_lt
  let θps := ContractingWith.fixedPoint (multiAgentMap hsc) hcontr
  refine ⟨θps, ⟨hcontr.fixedPoint_isFixedPt, fun θ₀ ↦ hcontr.tendsto_iterate_fixedPoint θ₀⟩, ?_⟩
  rintro θ' ⟨hfix', _⟩
  exact hcontr.fixedPoint_unique hfix'

/-! ### 3. Converse Above Sensitivity Threshold (`Proposition 1, Part 2`) -/

private lemma affine_iterate_tendsto_norm_atTop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} (ha : 1 ≤ a) {b x : E}
    (hcase : (a = 1 ∧ b ≠ 0) ∨ (1 < a ∧ (a - 1) • x + b ≠ 0)) :
    Tendsto (fun T : ℕ ↦ ‖(fun y : E ↦ a • y + b)^[T] x‖) atTop atTop := by
  rcases hcase with ⟨rfl, hb⟩ | ⟨ha_gt, hne⟩
  · have hit : ∀ T : ℕ, (fun y : E ↦ (1 : ℝ) • y + b)^[T] x = x + (T : ℝ) • b := by
      intro T
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Function.iterate_succ_apply', ih, one_smul, Nat.cast_succ, add_smul, one_smul,
          add_assoc]
    simp_rw [hit]
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have htop : Tendsto (fun T : ℕ ↦ (T : ℝ) * ‖b‖ - ‖x‖) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-‖x‖)
        (Tendsto.atTop_mul_const hb_pos tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono (fun T ↦ ?_) htop
    have htri := norm_add_le (-x) (x + (T : ℝ) • b)
    rw [neg_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg T)] at htri
    linarith
  · have ha1 : a - 1 ≠ 0 := (sub_pos.mpr ha_gt).ne'
    let c : E := (a - 1)⁻¹ • b
    have hit : ∀ T : ℕ, (fun y : E ↦ a • y + b)^[T] x = a ^ T • (x + c) - c := by
      intro T
      induction T with
      | zero => simp [c]
      | succ T ih =>
        rw [Function.iterate_succ_apply', ih, smul_sub, smul_smul, ← pow_succ']
        have hstep : a • c - b = c := by
          have h1 : a * (a - 1)⁻¹ - 1 = (a - 1)⁻¹ := by
            field_simp [ha1]
            ring
          calc a • c - b = (a * (a - 1)⁻¹) • b - (1 : ℝ) • b := by
                dsimp [c]; rw [smul_smul, one_smul]
            _ = (a * (a - 1)⁻¹ - 1) • b := (sub_smul _ _ b).symm
            _ = c := by rw [h1]
        calc a ^ (T + 1) • (x + c) - a • c + b
            = a ^ (T + 1) • (x + c) - (a • c - b) := by abel
          _ = a ^ (T + 1) • (x + c) - c := by rw [hstep]
    simp_rw [hit]
    have hxc_ne : x + c ≠ 0 := by
      intro h0
      apply hne
      have hsm := congrArg ((a - 1) • ·) h0
      simp only [c, smul_add, smul_smul, mul_inv_cancel₀ ha1, one_smul, smul_zero] at hsm
      exact hsm
    have hxc_pos : 0 < ‖x + c‖ := norm_pos_iff.mpr hxc_ne
    have hpow : Tendsto (fun T : ℕ ↦ a ^ T) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt ha_gt
    have htop : Tendsto (fun T : ℕ ↦ a ^ T * ‖x + c‖ - ‖c‖) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-‖c‖) (hpow.atTop_mul_const hxc_pos)
    refine tendsto_atTop_mono (fun T ↦ ?_) htop
    have htri := norm_add_le (a ^ T • (x + c) - c) c
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) T)] at htri
    linarith

private noncomputable def gaussianShiftLoss (d : ℕ) [NeZero d]
    (μ L : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z : ℝ) : ℝ :=
  (μ / 2) * ‖θ - (L / μ * z) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ ^ 2

private noncomputable def gaussianShiftGrad (d : ℕ) [NeZero d]
    (μ L : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z : ℝ) : EuclideanSpace ℝ (Fin d) :=
  μ • (θ - (L / μ * z) • EuclideanSpace.single (0 : Fin d) (1 : ℝ))

private noncomputable def gaussianShiftDist (d n : ℕ) [NeZero d]
    (μ₀ : Fin n → ℝ) (ε : Fin n → ℝ) (i : Fin n) (θ : EuclideanSpace ℝ (Fin d)) :
    Measure ℝ :=
  gaussianReal (μ₀ i + ε i * θ (0 : Fin d)) 1

private lemma isProbabilityMeasure_gaussianShiftDist {d n : ℕ} [NeZero d]
    (μ₀ : Fin n → ℝ) (ε : Fin n → ℝ) (i : Fin n) (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (gaussianShiftDist d n μ₀ ε i θ) := by
  dsimp [gaussianShiftDist]
  infer_instance

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_univ (E := E))
  | insert i t hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i t, f j x) =
        f i + fun x ↦ ∑ j ∈ t, f j x := by
      ext x; simp [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma gaussianShift_properties {d n : ℕ} [NeZero d] [NeZero n]
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i) (μ₀ : Fin n → ℝ) :
    HasExpectedGradient (gaussianShiftDist d n μ₀ ε) (gaussianShiftLoss d μ L)
        (gaussianShiftGrad d μ L) ∧
      IsExpectedStronglyConvex (gaussianShiftDist d n μ₀ ε) (gaussianShiftLoss d μ L) μ ∧
      IsJointlySmoothLoss L (gaussianShiftLoss d μ L) (gaussianShiftGrad d μ L) ∧
      IsAgentSensitive (gaussianShiftDist d n μ₀ ε) ε := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hid_L2 : ∀ m : ℝ, MemLp (fun z : ℝ ↦ z) 2 (gaussianReal m 1) :=
    fun m ↦ memLp_id_gaussianReal 2
  have hid_L1 : ∀ m : ℝ, Integrable (fun z : ℝ ↦ z) (gaussianReal m 1) :=
    fun m ↦ (hid_L2 m).integrable one_le_two
  have hsub_sq_int : ∀ m : ℝ, Integrable (fun z : ℝ ↦ (z - m) ^ 2) (gaussianReal m 1) :=
    fun m ↦ ((hid_L2 m).sub (memLp_const m)).integrable_sq
  have hint_var : ∀ m : ℝ, ∫ z : ℝ, (z - m) ^ 2 ∂(gaussianReal m 1) = 1 := fun m ↦ by
    have hv := variance_fun_id_gaussianReal (μ := m) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  have hint_sub_zero : ∀ m : ℝ, ∫ z : ℝ, (z - m) ∂(gaussianReal m 1) = 0 := fun m ↦ by
    rw [integral_sub (hid_L1 m) (integrable_const m), integral_id_gaussianReal,
      integral_const, probReal_univ, one_smul, sub_self]
  have hloss_expand : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (m z : ℝ),
      gaussianShiftLoss d μ L θ' z =
        ((μ / 2) * ‖θ' - (L / μ * m) • e₀‖ ^ 2 -
          L * ⟪θ' - (L / μ * m) • e₀, e₀⟫_ℝ * (z - m)) +
          (L ^ 2 / (2 * μ)) * (z - m) ^ 2 := fun θ' m z ↦ by
    change (μ / 2) * ‖θ' - (L / μ * z) • e₀‖ ^ 2 = _
    have hsplit : θ' - (L / μ * z) • e₀ =
        (θ' - (L / μ * m) • e₀) - (L / μ * (z - m)) • e₀ := by
      rw [mul_sub, sub_smul]
      abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    field_simp [hμ.ne']
  have hloss_int : ∀ i θ' θbar,
      Integrable (gaussianShiftLoss d μ L θ') (gaussianShiftDist d n μ₀ ε i θbar) := by
    intro i θ' θbar
    let m := μ₀ i + ε i * θbar 0
    change Integrable (gaussianShiftLoss d μ L θ') (gaussianReal m 1)
    have heq : gaussianShiftLoss d μ L θ' = fun z ↦
        ((μ / 2) * ‖θ' - (L / μ * m) • e₀‖ ^ 2 -
          L * ⟪θ' - (L / μ * m) • e₀, e₀⟫_ℝ * (z - m)) +
          (L ^ 2 / (2 * μ)) * (z - m) ^ 2 := funext (hloss_expand θ' m)
    rw [heq]
    exact ((integrable_const _).sub (((hid_L1 m).sub (integrable_const m)).const_mul _)).add
      ((hsub_sq_int m).const_mul _)
  have hexp_loss : ∀ i θ' θbar,
      agentExpectedLoss (gaussianShiftDist d n μ₀ ε) (gaussianShiftLoss d μ L) i θ' θbar =
        (μ / 2) * ‖θ' - (L / μ * (μ₀ i + ε i * θbar 0)) • e₀‖ ^ 2 + L ^ 2 / (2 * μ) := by
    intro i θ' θbar
    let m := μ₀ i + ε i * θbar 0
    rw [agentExpectedLoss_def]
    change ∫ z, gaussianShiftLoss d μ L θ' z ∂(gaussianReal m 1) =
      (μ / 2) * ‖θ' - (L / μ * m) • e₀‖ ^ 2 + L ^ 2 / (2 * μ)
    have h1 : Integrable (fun _ : ℝ ↦ (μ / 2) * ‖θ' - (L / μ * m) • e₀‖ ^ 2)
        (gaussianReal m 1) := integrable_const _
    have h2 : Integrable (fun z : ℝ ↦ L * ⟪θ' - (L / μ * m) • e₀, e₀⟫_ℝ * (z - m))
        (gaussianReal m 1) := ((hid_L1 m).sub (integrable_const m)).const_mul _
    have h3 : Integrable (fun z : ℝ ↦ (L ^ 2 / (2 * μ)) * (z - m) ^ 2) (gaussianReal m 1) :=
      (hsub_sq_int m).const_mul _
    have h12 : Integrable (fun z : ℝ ↦ (μ / 2) * ‖θ' - (L / μ * m) • e₀‖ ^ 2 -
        L * ⟪θ' - (L / μ * m) • e₀, e₀⟫_ℝ * (z - m)) (gaussianReal m 1) := h1.sub h2
    simp_rw [hloss_expand θ' m]
    rw [integral_add h12 h3, integral_sub h1 h2, integral_const, probReal_univ,
      one_smul, integral_const_mul, hint_sub_zero m, mul_zero, sub_zero, integral_const_mul,
      hint_var m, mul_one]
  have hgrad_rewrite : ∀ (θ' : EuclideanSpace ℝ (Fin d)),
      gaussianShiftGrad d μ L θ' = fun z : ℝ ↦ μ • θ' - z • (L • e₀) := fun θ' ↦ by
    ext z k
    change (μ • (θ' - (L / μ * z) • e₀)) k = (μ • θ' - z • (L • e₀)) k
    simp only [smul_sub, smul_smul, PiLp.sub_apply, PiLp.smul_apply]
    field_simp [hμ.ne']
  have hgrad_int : ∀ i θ' θbar,
      Integrable (gaussianShiftGrad d μ L θ') (gaussianShiftDist d n μ₀ ε i θbar) := by
    intro i θ' θbar
    let m := μ₀ i + ε i * θbar 0
    change Integrable (gaussianShiftGrad d μ L θ') (gaussianReal m 1)
    rw [hgrad_rewrite θ']
    exact (integrable_const _).sub ((hid_L1 m).smul_const (L • e₀))
  have hexp_grad : ∀ i θ' θbar,
      expectedGrad (gaussianShiftDist d n μ₀ ε) (gaussianShiftGrad d μ L) i θ' θbar =
        μ • (θ' - (L / μ * (μ₀ i + ε i * θbar 0)) • e₀) := by
    intro i θ' θbar
    let m := μ₀ i + ε i * θbar 0
    rw [expectedGrad_def]
    change ∫ z, gaussianShiftGrad d μ L θ' z ∂(gaussianReal m 1) =
      μ • (θ' - (L / μ * m) • e₀)
    rw [hgrad_rewrite θ', integral_sub (integrable_const _) ((hid_L1 m).smul_const (L • e₀)),
      integral_const, probReal_univ, one_smul, integral_smul_const, integral_id_gaussianReal]
    ext k
    simp only [smul_sub, smul_smul, PiLp.sub_apply, PiLp.smul_apply]
    field_simp [hμ.ne']
  have hfderiv_quad : ∀ (c : EuclideanSpace ℝ (Fin d)) (C : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun y ↦ (μ / 2) * ‖y - c‖ ^ 2 + C) (innerSL ℝ (μ • (x - c))) x := by
    intro c C x
    have hnorm := ((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub (hasFDerivAt_const c x)))
    have hmul : HasFDerivAt (fun y ↦ (μ / 2) * ‖y - c‖ ^ 2 + C)
        ((μ / 2) • (2 • innerSL ℝ (x - c)) ∘SL
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - 0)) x := by
      simpa [Function.comp_def, smul_eq_mul] using
        (HasFDerivAt.const_smul hnorm (μ / 2)).add_const C
    refine hmul.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_zero,
      smul_apply, nsmul_eq_mul, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hgrad_ax : HasExpectedGradient (gaussianShiftDist d n μ₀ ε) (gaussianShiftLoss d μ L)
      (gaussianShiftGrad d μ L) := by
    refine ⟨isProbabilityMeasure_gaussianShiftDist μ₀ ε, hloss_int, hgrad_int, fun i θ' θbar ↦ ?_⟩
    have heq_f : (fun x ↦ agentExpectedLoss (gaussianShiftDist d n μ₀ ε)
        (gaussianShiftLoss d μ L) i x θbar) =
        fun x ↦ (μ / 2) * ‖x - (L / μ * (μ₀ i + ε i * θbar 0)) • e₀‖ ^ 2 + L ^ 2 / (2 * μ) :=
      funext fun x ↦ hexp_loss i x θbar
    rw [heq_f, hexp_grad i θ' θbar]
    exact hfderiv_quad _ _ θ'
  have hsc_point : ∀ (c : EuclideanSpace ℝ (Fin d)),
      StrongConvexOn Set.univ μ (fun x : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖x - c‖ ^ 2) := by
    intro c
    rw [strongConvexOn_iff_convex]
    have hlin : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (μ / 2) * ‖x - c‖ ^ 2 - μ / 2 * ‖x‖ ^ 2) =
        fun x ↦ innerSL ℝ (-(μ • c)) x + (μ / 2) * ‖c‖ ^ 2 := by
      ext x
      rw [norm_sub_sq_real, innerSL_apply_apply, inner_neg_left, real_inner_smul_left,
        real_inner_comm c x]
      ring
    rw [hlin]
    exact ((innerSL ℝ (-(μ • c))).toLinearMap.convexOn convex_univ).add_const _
  have hsc_ax : IsExpectedStronglyConvex (gaussianShiftDist d n μ₀ ε)
      (gaussianShiftLoss d μ L) μ := by
    refine ⟨hμ, fun θbar ↦ ?_⟩
    have hagent : ∀ z : ℝ, StrongConvexOn Set.univ μ (fun x ↦ gaussianShiftLoss d μ L x z) :=
      fun z ↦ hsc_point _
    have h_each : ∀ i : Fin n, StrongConvexOn Set.univ μ
        (fun x ↦ agentExpectedLoss (gaussianShiftDist d n μ₀ ε)
          (gaussianShiftLoss d μ L) i x θbar) := fun i ↦ by
      have hP : IsProbabilityMeasure (gaussianShiftDist d n μ₀ ε i θbar) :=
        isProbabilityMeasure_gaussianShiftDist μ₀ ε i θbar
      simp only [agentExpectedLoss_def]
      exact Performative.strongConvexOn_integral convex_univ hagent
        (fun x _ ↦ hloss_int i x θbar)
    rw [strongConvexOn_iff_convex]
    have hconv_sum : ConvexOn ℝ Set.univ (fun x ↦
        ∑ i : Fin n, (agentExpectedLoss (gaussianShiftDist d n μ₀ ε)
          (gaussianShiftLoss d μ L) i x θbar - μ / 2 * ‖x‖ ^ 2)) :=
      convexOn_finset_sum Finset.univ fun i _ ↦ strongConvexOn_iff_convex.mp (h_each i)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsmul := hconv_sum.smul (inv_nonneg.mpr hn_pos.le)
    refine hsmul.congr fun x _ ↦ ?_
    simp only [smul_eq_mul, avgExpectedLoss_def, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hsmooth_ax : IsJointlySmoothLoss L (gaussianShiftLoss d μ L)
      (gaussianShiftGrad d μ L) := by
    refine ⟨hL, fun θ z ↦ ?_, fun θ θ' z z' ↦ ?_⟩
    · simpa only [gaussianShiftLoss, gaussianShiftGrad, add_zero] using
        hfderiv_quad ((L / μ * z) • e₀) 0 θ
    · change ‖μ • (θ - (L / μ * z) • e₀) - μ • (θ' - (L / μ * z') • e₀)‖ ≤ _
      have hrew : μ • (θ - (L / μ * z) • e₀) - μ • (θ' - (L / μ * z') • e₀) =
          μ • (θ - θ') - (L * (z - z')) • e₀ := by
        ext k
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hμ.ne']
        ring
      rw [hrew]
      calc ‖μ • (θ - θ') - (L * (z - z')) • e₀‖
          ≤ ‖μ • (θ - θ')‖ + ‖(L * (z - z')) • e₀‖ := norm_sub_le _ _
        _ = μ * ‖θ - θ'‖ + L * dist z z' := by
            rw [norm_smul, Real.norm_of_nonneg hμ.le, norm_smul, he₀_norm, mul_one,
              Real.norm_eq_abs, abs_mul, abs_of_pos hL, Real.dist_eq]
        _ ≤ L * (‖θ - θ'‖ + dist z z') := by nlinarith [norm_nonneg (θ - θ')]
  have hsens_ax : IsAgentSensitive (gaussianShiftDist d n μ₀ ε) ε := by
    intro i
    refine ⟨hε i, (hε i).le, fun θ θ' ↦ ?_⟩
    dsimp [gaussianShiftDist]
    let a : ℝ := ε i * (θ' 0 - θ 0)
    have hshift_eq : gaussianReal (μ₀ i + ε i * θ' 0) 1 =
        (gaussianReal (μ₀ i + ε i * θ 0) 1).map (· + a) := by
      rw [gaussianReal_map_add_const]
      congr 1
      dsimp [a]
      ring
    rw [hshift_eq, TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist le_rfl,
      Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [a]
    rw [abs_mul, abs_of_pos (hε i), dist_eq_norm, norm_sub_rev]
    refine mul_le_mul_of_nonneg_left ?_ (hε i).le
    have hproj : |(θ' - θ) 0| ≤ ‖θ' - θ‖ := PiLp.norm_apply_le (θ' - θ) 0
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hproj
  exact ⟨hgrad_ax, hsc_ax, hsmooth_ax, hsens_ax⟩

/-- **Proposition 1, Part 2 (Divergence When `\epsilon_{\mathrm{avg}} \ge \mu / L`,
`main.tex:393`)**: for any `[NeZero d]`, `[NeZero n]`, `0 < μ ≤ L`, and agent sensitivities
`ε : Fin n → ℝ` with `0 < ε i` and `μ / L ≤ avgSensitivity ε`, there exist a `1`-dimensional
Gaussian location-shift family `(Z = ℝ, D, ℓ, g)` satisfying `HasExpectedGradient`, `A1`, `A2`,
and `A3` (with the exact given `μ`, `L`, `ε`) and an initial vector `θ₀` such that
`‖(multiAgentMap hsc)^[T] θ₀‖ → ∞` as `T → ∞`. -/
theorem exists_gaussian_instance_multiAgentMap_diverge {d n : ℕ} [NeZero d] [NeZero n]
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i) (hε_ge : μ / L ≤ avgSensitivity ε) :
    ∃ (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure ℝ)
      (ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (hsc : IsExpectedStronglyConvex D ℓ μ)
      (θ₀ : EuclideanSpace ℝ (Fin d)),
      HasExpectedGradient D ℓ g ∧
        IsJointlySmoothLoss L ℓ g ∧
        IsAgentSensitive D ε ∧
        Tendsto (fun T : ℕ ↦ ‖(multiAgentMap hsc)^[T] θ₀‖) atTop atTop := by
  let μ₀ : Fin n → ℝ := fun _ ↦ 1
  obtain ⟨hgrad, hsc, hsmooth, hsens⟩ :=
    gaussianShift_properties (d := d) hμ hL hμL hε μ₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hM_form : ∀ θ : EuclideanSpace ℝ (Fin d),
      multiAgentMap hsc θ = (L / μ * (1 + avgSensitivity ε * θ 0)) • e₀ := by
    intro θ
    rw [multiAgentMap_eq_iff]
    let θStar : EuclideanSpace ℝ (Fin d) := (L / μ * (1 + avgSensitivity ε * θ 0)) • e₀
    have hconv : ConvexOn ℝ Set.univ
        (fun x ↦ avgExpectedLoss (gaussianShiftDist d n μ₀ ε) (gaussianShiftLoss d μ L) x θ) :=
      strongConvexOn_zero.mp ((hsc.2 θ).mono hsc.1.le)
    rw [PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn hconv
      (fun x ↦ PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
        (hgrad.hasFDerivAt_avg x θ))]
    dsimp only
    rw [avgExpectedGrad_def]
    have hexp_g : ∀ i : Fin n,
        expectedGrad (gaussianShiftDist d n μ₀ ε) (gaussianShiftGrad d μ L) i θStar θ =
          (L * (1 + avgSensitivity ε * θ 0) - L * (1 + ε i * θ 0)) • e₀ := by
      intro i
      rw [expectedGrad_def]
      have hid_L1 : Integrable (fun z : ℝ ↦ z)
          (gaussianReal (1 + ε i * θ 0) 1) :=
        (memLp_id_gaussianReal 2).integrable one_le_two
      have heq : gaussianShiftGrad d μ L θStar = fun z : ℝ ↦ μ • θStar - z • (L • e₀) := by
        ext z k
        change (μ • (θStar - (L / μ * z) • e₀)) k = (μ • θStar - z • (L • e₀)) k
        simp only [smul_sub, smul_smul, PiLp.sub_apply, PiLp.smul_apply]
        field_simp [hμ.ne']
      change ∫ z, gaussianShiftGrad d μ L θStar z ∂(gaussianReal (1 + ε i * θ 0) 1) = _
      rw [heq, integral_sub (integrable_const _) (hid_L1.smul_const (L • e₀)),
        integral_const, probReal_univ, one_smul, integral_smul_const, integral_id_gaussianReal]
      ext k
      simp only [θStar, smul_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hμ.ne']
    have hsum_g : ∑ i : Fin n,
        expectedGrad (gaussianShiftDist d n μ₀ ε) (gaussianShiftGrad d μ L) i θStar θ =
        (∑ i : Fin n, (L * (1 + avgSensitivity ε * θ 0) - L * (1 + ε i * θ 0))) • e₀ := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ hexp_g i
    rw [hsum_g]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hsum_zero : ∑ i : Fin n,
        (L * (1 + avgSensitivity ε * θ 0) - L * (1 + ε i * θ 0)) = 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, avgSensitivity_def]
      field_simp [hn_ne]
      ring
    rw [hsum_zero, zero_smul, smul_zero]
  let a : ℝ := L / μ * avgSensitivity ε
  have ha_ge : 1 ≤ a := by
    dsimp [a]
    have h1 := (div_le_iff₀ hL).mp hε_ge
    rw [div_mul_eq_mul_div, one_le_div hμ]
    linarith
  have hit_e₀ : ∀ T : ℕ,
      (multiAgentMap hsc)^[T] 0 =
        ((fun s : ℝ ↦ a * s + L / μ)^[T] 0) • e₀ := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hM_form]
      have he0_0 : e₀ 0 = 1 := by simp [e₀]
      simp only [PiLp.smul_apply, he0_0, smul_eq_mul, mul_one]
      congr 1
      dsimp [a]
      ring
  refine ⟨gaussianShiftDist d n μ₀ ε, gaussianShiftLoss d μ L, gaussianShiftGrad d μ L, hsc, 0,
    hgrad, hsmooth, hsens, ?_⟩
  have h1d : Tendsto (fun T : ℕ ↦ ‖(fun s : ℝ ↦ a • s + L / μ)^[T] (0 : ℝ)‖) atTop atTop := by
    refine affine_iterate_tendsto_norm_atTop ha_ge ?_
    rcases ha_ge.eq_or_lt with ha_eq | ha_gt
    · exact Or.inl ⟨ha_eq.symm, div_ne_zero hL.ne' hμ.ne'⟩
    · refine Or.inr ⟨ha_gt, ?_⟩
      simp only [smul_zero, zero_add]
      exact div_ne_zero hL.ne' hμ.ne'
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine h1d.congr fun T ↦ ?_
  rw [hit_e₀ T, norm_smul, he₀_norm, mul_one]
  rfl

end ExistenceAndUniqueness

end Papers.arxiv_2209_03811
