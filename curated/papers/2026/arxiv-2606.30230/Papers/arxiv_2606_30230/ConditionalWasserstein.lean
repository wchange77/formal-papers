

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

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.OptimalTransport.Stability

/-!
# Conditional Wasserstein Distance and Comparison of DRO Bounds

Formalization of Section 4.2 Corollary (`\label{cor:w-cond}`), the Remark on
$W \le W_{\mathrm{cond}}$ (`Sections/Regularization.tex`,
lines 129–146), Appendix C (`Sections/App_conditional_wass.tex`),
and Section 5 (`Sections/Comparison_methods.tex`) of
Floor van Maarschalkerwaart, Subhadip Mukherjee, Christoph Brune, and Marcello Carioni,
*A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems*
(`arXiv:2606.30230`).

## Main declarations

- **Conditional cost and conditional Wasserstein distances**:
  `OptimalTransport.condTransportCostYX`, `OptimalTransport.condWassersteinJoint`,
  `OptimalTransport.condWasserstein`.
- **Closed-graph upper hemicontinuity and measurable optimal coupling selection**:
  `OptimalTransport.upperHemicontinuous_of_isClosed_graph_of_compactSpace`,
  `OptimalTransport.couplingSet`,
  `OptimalTransport.exists_measurable_optPlan_of_compact`,
  `OptimalTransport.exists_measurable_optPlan_of_lowerSemicontinuous`.
- **Conditional Wasserstein equivalence (`\label{cor:w-cond}`) and $W \le W_{\mathrm{cond}}$**:
  `OptimalTransport.condWassersteinJoint_lt_top_iff`,
  `OptimalTransport.condWassersteinJoint_eq_condWasserstein`,
  `OptimalTransport.condWassersteinJoint_toReal_eq_integral`,
  `OptimalTransport.condWassersteinJoint_lt_top_iff_euclideanSubset`,
  `OptimalTransport.condWassersteinJoint_eq_condWasserstein_euclideanSubset`,
  `OptimalTransport.condWassersteinJoint_toReal_eq_integral_euclideanSubset`,
  `OptimalTransport.transportCost_sq_le_condWasserstein`,
  `OptimalTransport.transportCost_sq_le_condWasserstein_euclideanSubset`,
  `OptimalTransport.strictWitnessMu0`, `OptimalTransport.strictWitnessMu1`,
  `OptimalTransport.strictWitness_joint_eq_one`,
  `OptimalTransport.strictWitness_cond_eq_four`,
  `OptimalTransport.exists_transportCost_lt_condWasserstein`.
- **Comparison of DRO bounds and Section 5 operator bounds**:
  `OptimalTransport.jointVsCondGap`,
  `OptimalTransport.condRiskBound_le_jointRiskBound`,
  `OptimalTransport.condRiskBound_lt_jointRiskBound`,
  `OptimalTransport.jointVsCondGap_eq_relDiff`,
  `OptimalTransport.jointVsCondGap_nonneg`,
  `OptimalTransport.jointVsCondGap_pos`,
  `OptimalTransport.antitoneOn_jointVsCondGap_lipschitz`,
  `OptimalTransport.antitoneOn_jointVsCondGap_fidelity`,
  `OptimalTransport.tendsto_jointVsCondGap_atTop`,
  `OptimalTransport.diagLinearCLM`, `OptimalTransport.diagOp`, `OptimalTransport.diagInv`,
  `OptimalTransport.diagInv_diagOp`, `OptimalTransport.diagOp_diagInv`,
  `OptimalTransport.norm_diagInv`, `OptimalTransport.lipschitzWith_diagInv`,
  `OptimalTransport.le_lipschitz_diagInv`,
  `OptimalTransport.tikhonovMultiplier_le`,
  `OptimalTransport.tikhonovMultiplier_at_sqrt`,
  `OptimalTransport.tikhonovMultiplier_complex_norm_le`.

## Source correspondence

- `Sections/Regularization.tex` (lines 121–146) and
  `Sections/App_conditional_wass.tex`:
  - Conditional cost `\eqref{eq:cond-cost}`: `OptimalTransport.condTransportCostYX`.
  - Conditional Wasserstein equivalence Corollary `\label{cor:w-cond}` (i) and (ii):
    `OptimalTransport.condWassersteinJoint_lt_top_iff`,
    `OptimalTransport.condWassersteinJoint_eq_condWasserstein`,
    `OptimalTransport.condWassersteinJoint_toReal_eq_integral`,
    `OptimalTransport.condWassersteinJoint_lt_top_iff_euclideanSubset`,
    `OptimalTransport.condWassersteinJoint_eq_condWasserstein_euclideanSubset`,
    `OptimalTransport.condWassersteinJoint_toReal_eq_integral_euclideanSubset`.
  - Remark on $W \le W_{\mathrm{cond}}$ and strictness (line 145):
    `OptimalTransport.transportCost_sq_le_condWasserstein`,
    `OptimalTransport.transportCost_sq_le_condWasserstein_euclideanSubset`,
    `OptimalTransport.strictWitness_joint_eq_one`,
    `OptimalTransport.strictWitness_cond_eq_four`,
    `OptimalTransport.exists_transportCost_lt_condWasserstein`.
- `Sections/Comparison_methods.tex`:
  - Joint vs. $P(Y|X)$ DRO bounds and percentage gap `\label{fig:gap}`:
    `OptimalTransport.jointVsCondGap`,
    `OptimalTransport.condRiskBound_le_jointRiskBound`,
    `OptimalTransport.condRiskBound_lt_jointRiskBound`,
    `OptimalTransport.jointVsCondGap_eq_relDiff`,
    `OptimalTransport.jointVsCondGap_nonneg`,
    `OptimalTransport.jointVsCondGap_pos`,
    `OptimalTransport.antitoneOn_jointVsCondGap_lipschitz`,
    `OptimalTransport.antitoneOn_jointVsCondGap_fidelity`,
    `OptimalTransport.tendsto_jointVsCondGap_atTop`.
  - Diagonal forward operator and exact inverse Lipschitz constant (line 16):
    `OptimalTransport.diagOp`, `OptimalTransport.diagInv`,
    `OptimalTransport.diagInv_diagOp`, `OptimalTransport.diagOp_diagInv`,
    `OptimalTransport.norm_diagInv`, `OptimalTransport.lipschitzWith_diagInv`,
    `OptimalTransport.le_lipschitz_diagInv`.
  - Tikhonov Fourier deconvolution multiplier bound (line 20):
    `OptimalTransport.tikhonovMultiplier_le`,
    `OptimalTransport.tikhonovMultiplier_at_sqrt`,
    `OptimalTransport.tikhonovMultiplier_complex_norm_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2606_30230

namespace OptimalTransport

/-! ### Conditional transport cost and conditional Wasserstein distance -/

section ConditionalCostDefs

/-- Conditional transport cost $c_{Y|X}((x, y), (u, v))$ equal to $c_Y(y, v)$ when $x = u$ and
$\infty$ otherwise, forbidding transport across distinct $X$-coordinates. -/
def condTransportCostYX {X Y : Type*} (cY : Y × Y → ℝ≥0∞)
    (p : (X × Y) × (X × Y)) : ℝ≥0∞ :=
  have := Classical.propDecidable (p.1.1 = p.2.1)
  if p.1.1 = p.2.1 then cY (p.1.2, p.2.2) else ⊤

/-- Definitional formula for `OptimalTransport.condTransportCostYX`. -/
lemma condTransportCostYX_def {X Y : Type*} (cY : Y × Y → ℝ≥0∞)
    (p : (X × Y) × (X × Y)) :
    condTransportCostYX cY p =
      (have := Classical.propDecidable (p.1.1 = p.2.1)
       if p.1.1 = p.2.1 then cY (p.1.2, p.2.2) else ⊤) := rfl

/-- Evaluation of `OptimalTransport.condTransportCostYX` on pairs sharing the same first
coordinate. -/
@[simp, grind =]
lemma condTransportCostYX_mk_same {X Y : Type*} (cY : Y × Y → ℝ≥0∞) (x : X) (y v : Y) :
    condTransportCostYX cY ((x, y), (x, v)) = cY (y, v) := by
  rw [condTransportCostYX_def]; simp

/-- Evaluation of `OptimalTransport.condTransportCostYX` when the first coordinates agree. -/
lemma condTransportCostYX_of_eq {X Y : Type*} {cY : Y × Y → ℝ≥0∞}
    {p : (X × Y) × (X × Y)} (h : p.1.1 = p.2.1) :
    condTransportCostYX cY p = cY (p.1.2, p.2.2) := by
  rw [condTransportCostYX_def]; simp [h]

/-- Evaluation of `OptimalTransport.condTransportCostYX` when the first coordinates differ. -/
lemma condTransportCostYX_of_ne {X Y : Type*} {cY : Y × Y → ℝ≥0∞}
    {p : (X × Y) × (X × Y)} (h : p.1.1 ≠ p.2.1) :
    condTransportCostYX cY p = ⊤ := by
  rw [condTransportCostYX_def]; simp [h]

/-- Pointwise dominance of the second-coordinate cost by `OptimalTransport.condTransportCostYX`. -/
lemma le_condTransportCostYX {X Y : Type*} (cY : Y × Y → ℝ≥0∞) (p : (X × Y) × (X × Y)) :
    cY (p.1.2, p.2.2) ≤ condTransportCostYX cY p := by
  by_cases h : p.1.1 = p.2.1
  · rw [condTransportCostYX_of_eq h]
  · rw [condTransportCostYX_of_ne h]; exact le_top

/-- Monotonicity of `OptimalTransport.condTransportCostYX` in the fiber cost $c_Y$. -/
@[gcongr]
lemma condTransportCostYX_mono {X Y : Type*} {c₁ c₂ : Y × Y → ℝ≥0∞} (h : c₁ ≤ c₂) :
    condTransportCostYX (X := X) c₁ ≤ condTransportCostYX (X := X) c₂ := fun p ↦ by
  by_cases hp : p.1.1 = p.2.1
  · rw [condTransportCostYX_of_eq hp, condTransportCostYX_of_eq hp]; exact h (p.1.2, p.2.2)
  · rw [condTransportCostYX_of_ne hp, condTransportCostYX_of_ne hp]

/-- Measurability of `OptimalTransport.condTransportCostYX` when the first factor has measurable
equality and $c_Y$ is measurable. -/
lemma measurable_condTransportCostYX {X Y : Type*} [MeasurableSpace X] [MeasurableEq X]
    [MeasurableSpace Y] {cY : Y × Y → ℝ≥0∞} (hcY : Measurable cY) :
    Measurable (condTransportCostYX (X := X) cY) := by
  classical
  have hdiag : MeasurableSet {p : (X × Y) × (X × Y) | p.1.1 = p.2.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hcY' : Measurable (fun p : (X × Y) × (X × Y) ↦ cY (p.1.2, p.2.2)) :=
    hcY.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hfun : condTransportCostYX (X := X) cY = fun p ↦
      if p ∈ {q : (X × Y) × (X × Y) | q.1.1 = q.2.1} then cY (p.1.2, p.2.2) else ⊤ := by
    ext p; by_cases hp : p.1.1 = p.2.1 <;> simp [condTransportCostYX_def, hp]
  rw [hfun]; exact Measurable.ite hdiag hcY' measurable_const

/-- Lower semicontinuity of `OptimalTransport.condTransportCostYX` when the first factor is
Hausdorff and the fiber cost $c_Y$ is lower semicontinuous. -/
lemma lowerSemicontinuous_condTransportCostYX {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {cY : Y × Y → ℝ≥0∞} (hcY : LowerSemicontinuous cY) :
    LowerSemicontinuous (condTransportCostYX (X := X) cY) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha
  · have huniv : (condTransportCostYX (X := X) cY ⁻¹' Set.Iic ⊤) = Set.univ := by ext p; simp
    rw [huniv]; exact isClosed_univ
  · have heq : (condTransportCostYX (X := X) cY ⁻¹' Set.Iic a) =
        {p : (X × Y) × (X × Y) | p.1.1 = p.2.1} ∩
          ((fun p : (X × Y) × (X × Y) ↦ cY (p.1.2, p.2.2)) ⁻¹' Set.Iic a) := by
      ext p; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
      by_cases hp : p.1.1 = p.2.1
      · simp [condTransportCostYX_of_eq hp, hp]
      · simp [condTransportCostYX_of_ne hp, hp, not_le.mpr ha]
    rw [heq]
    have h1 : IsClosed {p : (X × Y) × (X × Y) | p.1.1 = p.2.1} :=
      isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
    have h2 : LowerSemicontinuous (fun p : (X × Y) × (X × Y) ↦ cY (p.1.2, p.2.2)) :=
      hcY.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    exact h1.inter (lowerSemicontinuous_iff_isClosed_preimage.mp h2 a)

/-- Joint-space conditional transport cost $W_{c_{Y|X}}(\mu_0, \mu)$ obtained by evaluating
`TauCeti.transportCost` with `OptimalTransport.condTransportCostYX cY`. -/
def condWassersteinJoint {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (cY : Y × Y → ℝ≥0∞) (μ₀ μ : Measure (X × Y)) : ℝ≥0∞ :=
  TauCeti.transportCost (condTransportCostYX cY) μ₀ μ

/-- Definitional formula for `OptimalTransport.condWassersteinJoint`. -/
lemma condWassersteinJoint_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (cY : Y × Y → ℝ≥0∞) (μ₀ μ : Measure (X × Y)) :
    condWassersteinJoint cY μ₀ μ = TauCeti.transportCost (condTransportCostYX cY) μ₀ μ := rfl

/-- Every coupling of $\mu_0$ and $\mu$ bounds `OptimalTransport.condWassersteinJoint` from
above. -/
lemma condWassersteinJoint_le_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {cY : Y × Y → ℝ≥0∞} {π : Measure ((X × Y) × (X × Y))} {μ₀ μ : Measure (X × Y)}
    (hπ : TauCeti.IsCoupling π μ₀ μ) :
    condWassersteinJoint cY μ₀ μ ≤ ∫⁻ p, condTransportCostYX cY p ∂π :=
  TauCeti.transportCost_le_lintegral hπ _

/-- A lower bound valid on every coupling of $\mu_0$ and $\mu$ bounds
`OptimalTransport.condWassersteinJoint` from below. -/
lemma le_condWassersteinJoint {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {cY : Y × Y → ℝ≥0∞} {μ₀ μ : Measure (X × Y)} {a : ℝ≥0∞}
    (h : ∀ π, TauCeti.IsCoupling π μ₀ μ → a ≤ ∫⁻ p, condTransportCostYX cY p ∂π) :
    a ≤ condWassersteinJoint cY μ₀ μ :=
  TauCeti.le_transportCost h

/-- Order characterization for `OptimalTransport.condWassersteinJoint`. -/
lemma condWassersteinJoint_lt_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {cY : Y × Y → ℝ≥0∞} {μ₀ μ : Measure (X × Y)} {a : ℝ≥0∞} :
    condWassersteinJoint cY μ₀ μ < a ↔
      ∃ π, TauCeti.IsCoupling π μ₀ μ ∧ ∫⁻ p, condTransportCostYX cY p ∂π < a :=
  TauCeti.transportCost_lt_iff

/-- Monotonicity of `OptimalTransport.condWassersteinJoint` in the fiber cost $c_Y$. -/
@[gcongr]
lemma condWassersteinJoint_mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c₁ c₂ : Y × Y → ℝ≥0∞} (h : c₁ ≤ c₂) (μ₀ μ : Measure (X × Y)) :
    condWassersteinJoint c₁ μ₀ μ ≤ condWassersteinJoint c₂ μ₀ μ :=
  TauCeti.transportCost_mono (condTransportCostYX_mono h)

/-- Conditional Wasserstein distance $W_{\mathrm{cond}}(\mu_0, \mu)$ obtained by integrating the
fiberwise transport cost between conditional kernels $\mu_0(\cdot \mid x)$ and
$\mu(\cdot \mid x)$ against the first marginal $\mu_0 \circ \mathrm{proj}_X^{-1}$. -/
def condWasserstein {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (cY : Y × Y → ℝ≥0∞)
    (μ₀ μ : Measure (X × Y)) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ] : ℝ≥0∞ :=
  ∫⁻ x, TauCeti.transportCost cY (μ₀.condKernel x) (μ.condKernel x) ∂(μ₀.map Prod.fst)

/-- Definitional formula for `OptimalTransport.condWasserstein`. -/
lemma condWasserstein_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (cY : Y × Y → ℝ≥0∞)
    (μ₀ μ : Measure (X × Y)) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ] :
    condWasserstein cY μ₀ μ =
      ∫⁻ x, TauCeti.transportCost cY (μ₀.condKernel x) (μ.condKernel x) ∂(μ₀.map Prod.fst) := rfl

/-- Monotonicity of `OptimalTransport.condWasserstein` in the fiber cost $c_Y$. -/
@[gcongr]
lemma condWasserstein_mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {c₁ c₂ : Y × Y → ℝ≥0∞} (h : c₁ ≤ c₂)
    (μ₀ μ : Measure (X × Y)) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ] :
    condWasserstein c₁ μ₀ μ ≤ condWasserstein c₂ μ₀ μ := by
  rw [condWasserstein_def, condWasserstein_def]
  exact lintegral_mono fun _ ↦ TauCeti.transportCost_mono h

/-- `OptimalTransport.condWasserstein` vanishes on the diagonal when the fiber cost vanishes on
the diagonal. -/
@[simp]
lemma condWasserstein_self {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {cY : Y × Y → ℝ≥0∞} (hdiag : ∀ y, cY (y, y) = 0)
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    condWasserstein cY μ μ = 0 := by
  rw [condWasserstein_def]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ nonpos_iff_eq_zero.mp ?_)
  calc
    TauCeti.transportCost cY (μ.condKernel x) (μ.condKernel x)
      ≤ ∫⁻ q, cY q ∂(μ.condKernel x).diagonalCoupling :=
        TauCeti.transportCost_le_lintegral (Measure.isCoupling_diagonalCoupling _) _
    _ = ∫⁻ q, cY q ∂((μ.condKernel x).map fun y ↦ (y, y)) := by
        rw [(μ.condKernel x).measurePreserving_diagonal.map_eq]
    _ ≤ ∫⁻ y, cY (y, y) ∂(μ.condKernel x) :=
        lintegral_map_le _ (measurable_id.prodMk measurable_id).aemeasurable
    _ = 0 := lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall hdiag)

end ConditionalCostDefs

/-! ### Closed-graph upper hemicontinuity and measurable optimal coupling selection -/

section OptimalCouplingSelection

/-- Any correspondence into a compact topological space whose graph is closed in the product
topology is upper hemicontinuous. -/
theorem upperHemicontinuous_of_isClosed_graph_of_compactSpace {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [CompactSpace β] {Γ : α → Set β}
    (hclosed : IsClosed (SetValuedMap.graph Γ)) :
    UpperHemicontinuous Γ := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x U hU hxU
  have hcover : ∀ b : β, ∃ V : Set α, ∃ W : Set β,
      IsOpen V ∧ x ∈ V ∧ IsOpen W ∧
        (b ∈ Uᶜ → b ∈ W ∧ (V ×ˢ W) ∩ SetValuedMap.graph Γ = ∅) := by
    intro b
    by_cases hb : b ∈ Uᶜ
    · have hnot : (x, b) ∈ (SetValuedMap.graph Γ)ᶜ := fun hmem ↦
        hb (hxU (SetValuedMap.mem_graph_iff.mp hmem))
      obtain ⟨V, W, hVo, hWo, hxV, hbW, hVW⟩ :=
        isOpen_prod_iff.mp hclosed.isOpen_compl x b hnot
      exact ⟨V, W, hVo, hxV, hWo, fun _ ↦ ⟨hbW, by
        ext ⟨a, c⟩; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hac hcg ↦ hVW hac hcg⟩⟩
    · exact ⟨Set.univ, Set.univ, isOpen_univ, mem_univ x, isOpen_univ, fun h ↦ (hb h).elim⟩
  choose V W hVo hxV hWo hspec using hcover
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover_image
    (fun b _ ↦ hWo b) (fun b hb ↦ mem_biUnion hb (hspec b hb).1)
  have hVopen : IsOpen (⋂ b ∈ s, V b) := hs_fin.isOpen_biInter fun b _ ↦ hVo b
  have hVmem : x ∈ ⋂ b ∈ s, V b := mem_iInter₂.mpr fun b _ ↦ hxV b
  filter_upwards [hVopen.mem_nhds hVmem] with x' hx' b hb
  by_contra hbU
  obtain ⟨b₀, hb₀s, hbW⟩ := mem_iUnion₂.mp (hs_cov hbU)
  have hmem_inter : (x', b) ∈ (V b₀ ×ˢ W b₀) ∩ SetValuedMap.graph Γ :=
    ⟨⟨mem_iInter₂.mp hx' b₀ hb₀s, hbW⟩, SetValuedMap.mem_graph_iff.mpr hb⟩
  rw [(hspec b₀ (hs_sub hb₀s)).2] at hmem_inter
  exact hmem_inter

/-- The set of probability couplings of a pair $(\alpha, \beta)$ of probability measures on $Y$. -/
def couplingSet {Y : Type*} [MeasurableSpace Y]
    (q : ProbabilityMeasure Y × ProbabilityMeasure Y) : Set (ProbabilityMeasure (Y × Y)) :=
  {γ : ProbabilityMeasure (Y × Y) | γ.map Prod.fst = q.1 ∧ γ.map Prod.snd = q.2}

/-- Definitional formula for `OptimalTransport.couplingSet`. -/
lemma couplingSet_def {Y : Type*} [MeasurableSpace Y]
    (q : ProbabilityMeasure Y × ProbabilityMeasure Y) :
    couplingSet q =
      {γ : ProbabilityMeasure (Y × Y) | γ.map Prod.fst = q.1 ∧ γ.map Prod.snd = q.2} := rfl

/-- Membership characterization for `OptimalTransport.couplingSet`. -/
@[simp, grind =]
lemma mem_couplingSet_iff {Y : Type*} [MeasurableSpace Y]
    {q : ProbabilityMeasure Y × ProbabilityMeasure Y} {γ : ProbabilityMeasure (Y × Y)} :
    γ ∈ couplingSet q ↔ γ.map Prod.fst = q.1 ∧ γ.map Prod.snd = q.2 := Iff.rfl

/-- Equivalence between `OptimalTransport.couplingSet` and `TauCeti.IsCoupling`. -/
lemma mem_couplingSet_iff_isCoupling {Y : Type*} [MeasurableSpace Y]
    {q : ProbabilityMeasure Y × ProbabilityMeasure Y} {γ : ProbabilityMeasure (Y × Y)} :
    γ ∈ couplingSet q ↔ TauCeti.IsCoupling γ.toMeasure q.1.toMeasure q.2.toMeasure :=
  TauCeti.isCoupling_toMeasure_iff.symm

/-- Nonemptiness of the fiber `OptimalTransport.couplingSet q`, witnessed by the product
coupling. -/
lemma couplingSet_nonempty {Y : Type*} [MeasurableSpace Y]
    (q : ProbabilityMeasure Y × ProbabilityMeasure Y) : (couplingSet q).Nonempty :=
  ⟨(TauCeti.Coupling.prod q.1 q.2).1,
    mem_couplingSet_iff_isCoupling.mpr (TauCeti.Coupling.prod q.1 q.2).2⟩

/-- Closedness of the graph of `OptimalTransport.couplingSet` in the product weak topology. -/
lemma isClosed_graph_couplingSet {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    IsClosed (SetValuedMap.graph (couplingSet (Y := Y))) := by
  let proj : (ProbabilityMeasure Y × ProbabilityMeasure Y) × ProbabilityMeasure (Y × Y) →
      (ProbabilityMeasure Y × ProbabilityMeasure Y) ×
        (ProbabilityMeasure Y × ProbabilityMeasure Y) :=
    fun p ↦ (p.1, (p.2.map Prod.fst, p.2.map Prod.snd))
  have hproj_cont : Continuous proj := continuous_fst.prodMk
    ((ProbabilityMeasure.continuous_map continuous_fst).comp continuous_snd |>.prodMk
      ((ProbabilityMeasure.continuous_map continuous_snd).comp continuous_snd))
  have h_eq : SetValuedMap.graph (couplingSet (Y := Y)) =
      proj ⁻¹' Set.diagonal (ProbabilityMeasure Y × ProbabilityMeasure Y) := by
    ext ⟨q, γ⟩
    simp only [SetValuedMap.mem_graph_iff, mem_couplingSet_iff, mem_preimage,
      Set.mem_diagonal_iff, proj, Prod.ext_iff, eq_comm]
  rw [h_eq]; exact isClosed_diagonal.preimage hproj_cont

/-- Upper hemicontinuity of `OptimalTransport.couplingSet` when $Y$ is compact Polish Borel. -/
lemma upperHemicontinuous_couplingSet_of_compactSpace {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    UpperHemicontinuous (couplingSet (Y := Y)) :=
  upperHemicontinuous_of_isClosed_graph_of_compactSpace isClosed_graph_couplingSet

/-- Compactness of each coupling fiber `OptimalTransport.couplingSet q` on a Polish Borel
space. -/
lemma isCompact_couplingSet {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (q : ProbabilityMeasure Y × ProbabilityMeasure Y) :
    IsCompact (couplingSet q) := by
  have heq : couplingSet q =
      {γ : ProbabilityMeasure (Y × Y) |
        TauCeti.IsCoupling γ.toMeasure q.1.toMeasure q.2.toMeasure} := by
    ext γ; exact mem_couplingSet_iff_isCoupling
  rw [heq]; exact TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace q.1 q.2

/-- Upper hemicontinuity of `OptimalTransport.couplingSet` on an arbitrary Polish Borel space. -/
lemma upperHemicontinuous_couplingSet {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    UpperHemicontinuous (couplingSet (Y := Y)) := by
  refine (MeasureTheory.upperHemicontinuous_and_isCompact_iff_seq.mpr ?_).1
  intro q u hu γ hγ
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hu
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hu
  have ht1 : IsTightMeasureSet ((fun n ↦ ((u n).1 : Measure Y)) '' Set.univ) :=
    (TauCeti.isTightMeasureSet_range_of_tendsto hu1).subset
      (by rintro _ ⟨n, -, rfl⟩; exact ⟨n, rfl⟩)
  have ht2 : IsTightMeasureSet ((fun n ↦ ((u n).2 : Measure Y)) '' Set.univ) :=
    (TauCeti.isTightMeasureSet_range_of_tendsto hu2).subset
      (by rintro _ ⟨n, -, rfl⟩; exact ⟨n, rfl⟩)
  have hfeas : ∀ᶠ n in atTop,
      TauCeti.IsCoupling (γ n).toMeasure (u n).1.toMeasure (u n).2.toMeasure :=
    Eventually.of_forall fun n ↦ mem_couplingSet_iff_isCoupling.mp (hγ n)
  obtain ⟨l', γ₀, _, hle, hconv, hγ₀⟩ := TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet
    ⟨Set.univ, univ_mem, ht1⟩ ⟨Set.univ, univ_mem, ht2⟩ hu1 hu2 hfeas
  obtain ⟨φ, hφ, hφ_lim⟩ := (hconv.mapClusterPt.mono hle).tendsto_subseq
  exact ⟨γ₀, mem_couplingSet_iff_isCoupling.mpr hγ₀, φ, hφ, hφ_lim⟩

/-- Measurable optimal coupling selection on a nonempty compact Polish Borel space $Y$ for a
continuous nonnegative cost $c_Y : Y \times Y \to \mathbb{R}$, via upper semicontinuous maximum
selection. -/
theorem exists_measurable_optPlan_of_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {cY : Y × Y → ℝ} (hcY_cont : Continuous cY) (hcY_nonneg : ∀ q, 0 ≤ cY q) :
    ∃ optPlan : ProbabilityMeasure Y × ProbabilityMeasure Y → ProbabilityMeasure (Y × Y),
      Measurable optPlan ∧
      ∀ q, TauCeti.IsOptimalCoupling (fun p ↦ ENNReal.ofReal (cY p))
        (optPlan q).toMeasure q.1.toMeasure q.2.toMeasure := by
  let f_bcf : (Y × Y) →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact (Y × Y) ℝ ⟨cY, hcY_cont⟩
  let F : (ProbabilityMeasure Y × ProbabilityMeasure Y) → ProbabilityMeasure (Y × Y) → ℝ :=
    fun _ γ ↦ - ∫ p, f_bcf p ∂(γ : Measure (Y × Y))
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : (ProbabilityMeasure Y × ProbabilityMeasure Y) ×
        ProbabilityMeasure (Y × Y) ↦ - ∫ z, f_bcf z ∂(p.2 : Measure (Y × Y)))
    exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f_bcf).comp
      continuous_snd).neg
  obtain ⟨σ, hσ_meas, hσ_max, hσ_mem, _⟩ :=
    MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous
      (couplingSet_nonempty (Y := Y)) (isCompact_couplingSet (Y := Y))
      upperHemicontinuous_couplingSet_of_compactSpace hF_cont.upperSemicontinuous
  refine ⟨σ, hσ_meas, fun q ↦ ?_⟩
  rw [TauCeti.isOptimalCoupling_iff]
  refine ⟨mem_couplingSet_iff_isCoupling.mp (hσ_mem q), fun π hπ ↦ ?_⟩
  have hπprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let π_pm : ProbabilityMeasure (Y × Y) := ⟨π, hπprob⟩
  have hmax := isMaxOn_iff.mp (hσ_max q).2 π_pm (mem_couplingSet_iff_isCoupling.mpr hπ)
  have hint_le : ∫ p, cY p ∂(σ q).toMeasure ≤ ∫ p, cY p ∂π := by
    change - ∫ p, f_bcf p ∂π ≤ - ∫ p, f_bcf p ∂(σ q).toMeasure at hmax
    simpa [f_bcf] using neg_le_neg_iff.mp hmax
  have hfb_nn : ∀ p, 0 ≤ f_bcf p := fun p ↦ hcY_nonneg p
  change ∫⁻ z, ENNReal.ofReal (f_bcf z) ∂(σ q).toMeasure ≤ ∫⁻ z, ENNReal.ofReal (f_bcf z) ∂π
  rw [← ofReal_integral_eq_lintegral_ofReal (f_bcf.integrable _) (Eventually.of_forall hfb_nn),
    ← ofReal_integral_eq_lintegral_ofReal (f_bcf.integrable _) (Eventually.of_forall hfb_nn)]
  exact ENNReal.ofReal_le_ofReal hint_le

private lemma upperSemicontinuous_neg_coe_ereal {A : Type*} [TopologicalSpace A]
    {g : A → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    UpperSemicontinuous (fun a ↦ -((g a : ℝ≥0∞) : EReal)) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  have heq : ((fun a ↦ -((g a : ℝ≥0∞) : EReal)) ⁻¹' Set.Iio c) =
      {a | -c < ((g a : ℝ≥0∞) : EReal)} := by
    ext a; simp only [mem_preimage, mem_Iio, mem_ofPred_eq]; exact EReal.neg_lt_comm
  rw [heq]
  set d : EReal := -c
  induction d using EReal.rec with
  | bot =>
    have huniv : {a : A | (⊥ : EReal) < ((g a : ℝ≥0∞) : EReal)} = Set.univ := by
      ext a; simp [bot_lt_iff_ne_bot]
    rw [huniv]; exact isOpen_univ
  | top =>
    have hemp : {a : A | (⊤ : EReal) < ((g a : ℝ≥0∞) : EReal)} = ∅ := by ext a; simp
    rw [hemp]; exact isOpen_empty
  | coe r =>
    by_cases hr : r < 0
    · have huniv : {a : A | (r : EReal) < ((g a : ℝ≥0∞) : EReal)} = Set.univ := by
        ext a; simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr) (EReal.coe_ennreal_nonneg _)
      rw [huniv]; exact isOpen_univ
    · have hset : {a : A | (r : EReal) < ((g a : ℝ≥0∞) : EReal)} =
          g ⁻¹' Set.Ioi (ENNReal.ofReal r) := by
        ext a; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]
        have hcoe : ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (le_of_not_gt hr)]
        rw [← hcoe, EReal.coe_ennreal_lt_coe_ennreal_iff]
      rw [hset]; exact lowerSemicontinuous_iff_isOpen_preimage.mp hg (ENNReal.ofReal r)

/-- Measurable optimal coupling selection on any nonempty Polish Borel space $Y$ for an
arbitrary lower semicontinuous cost $c_Y : Y \times Y \to [0, \infty]$. -/
theorem exists_measurable_optPlan_of_lowerSemicontinuous {Y : Type*} [TopologicalSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {cY : Y × Y → ℝ≥0∞} (hcY : LowerSemicontinuous cY) :
    ∃ optPlan : ProbabilityMeasure Y × ProbabilityMeasure Y → ProbabilityMeasure (Y × Y),
      Measurable optPlan ∧
      ∀ q, TauCeti.IsOptimalCoupling cY (optPlan q).toMeasure q.1.toMeasure q.2.toMeasure := by
  let _ : PseudoMetricSpace (Y × Y) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Y × Y)
  have hlsc := TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hcY
  let F : (ProbabilityMeasure Y × ProbabilityMeasure Y) → ProbabilityMeasure (Y × Y) → EReal :=
    fun _ γ ↦ -((∫⁻ p, cY p ∂(γ : Measure (Y × Y)) : ℝ≥0∞) : EReal)
  have hF_usc : UpperSemicontinuous (Function.uncurry F) :=
    (upperSemicontinuous_neg_coe_ereal hlsc).comp continuous_snd
  obtain ⟨σ, hσ_meas, hσ_max, hσ_mem, _⟩ :=
    MeasureTheory.exists_measurable_mem_erealArgmaxCorrespondence
      (couplingSet_nonempty (Y := Y)) (isCompact_couplingSet (Y := Y))
      upperHemicontinuous_couplingSet hF_usc
  refine ⟨σ, hσ_meas, fun q ↦ ?_⟩
  rw [TauCeti.isOptimalCoupling_iff]
  refine ⟨mem_couplingSet_iff_isCoupling.mp (hσ_mem q), fun π hπ ↦ ?_⟩
  let π_pm : ProbabilityMeasure (Y × Y) := ⟨π, hπ.isProbabilityMeasure⟩
  have hmax : -((∫⁻ p, cY p ∂π : ℝ≥0∞) : EReal) ≤
      -((∫⁻ p, cY p ∂(σ q).toMeasure : ℝ≥0∞) : EReal) :=
    isMaxOn_iff.mp (hσ_max q).2 π_pm (mem_couplingSet_iff_isCoupling.mpr hπ)
  rwa [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hmax

end OptimalCouplingSelection

/-! ### Conditional Wasserstein equivalence and $W \le W_{\mathrm{cond}}$ -/

section ConditionalWassersteinEquivalence

private lemma ae_fst_eq_snd_of_lintegral_condTransportCostYX_lt_top
    {X Y : Type*} [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Y]
    {cY : Y × Y → ℝ≥0∞} {π : Measure ((X × Y) × (X × Y))}
    (hfin : ∫⁻ p, condTransportCostYX cY p ∂π < ⊤) :
    ∀ᵐ p ∂π, p.1.1 = p.2.1 := by
  let S : Set ((X × Y) × (X × Y)) := {p | p.1.1 ≠ p.2.1}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).compl
  have h_le : ∫⁻ p in S, (⊤ : ℝ≥0∞) ∂π ≤ ∫⁻ p, condTransportCostYX cY p ∂π :=
    (setLIntegral_congr_fun hS fun p hp ↦ (condTransportCostYX_of_ne hp).symm).trans_le
      (setLIntegral_le_lintegral _ _)
  have h_top : (⊤ : ℝ≥0∞) * π S < ⊤ := by rw [setLIntegral_const] at h_le; exact h_le.trans_lt hfin
  have hS_zero : π S = 0 := by
    by_contra hne; rw [ENNReal.top_mul hne] at h_top; exact lt_irrefl ⊤ h_top
  rw [ae_iff]; exact hS_zero

private lemma isCoupling_compProd_embed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst)
    (πY : Kernel X (Y × Y)) [IsMarkovKernel πY]
    (hπY_coup : ∀ x, TauCeti.IsCoupling (πY x) (μ₀.condKernel x) (μ.condKernel x)) :
    TauCeti.IsCoupling
      (((μ₀.map Prod.fst) ⊗ₘ πY).map (fun p : X × (Y × Y) ↦ ((p.1, p.2.1), (p.1, p.2.2))))
      μ₀ μ := by
  let embed : X × (Y × Y) → (X × Y) × (X × Y) := fun p ↦ ((p.1, p.2.1), (p.1, p.2.2))
  have hembed : Measurable embed :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine ⟨?_, ?_⟩
  · change (((μ₀.map Prod.fst) ⊗ₘ πY).map embed).map Prod.fst = μ₀
    rw [Measure.map_map measurable_fst hembed,
      show Prod.fst ∘ embed = Prod.map id Prod.fst from rfl, ← Measure.compProd_map measurable_fst]
    have hker : πY.map Prod.fst = μ₀.condKernel := by
      ext x s hs; rw [Kernel.map_apply _ measurable_fst]
      exact congrArg (fun m : Measure Y ↦ m s) (hπY_coup x).fst_eq
    rw [hker]; exact Measure.disintegrate μ₀ μ₀.condKernel
  · change (((μ₀.map Prod.fst) ⊗ₘ πY).map embed).map Prod.snd = μ
    rw [Measure.map_map measurable_snd hembed,
      show Prod.snd ∘ embed = Prod.map id Prod.snd from rfl, ← Measure.compProd_map measurable_snd]
    have hker : πY.map Prod.snd = μ.condKernel := by
      ext x s hs; rw [Kernel.map_apply _ measurable_snd]
      exact congrArg (fun m : Measure Y ↦ m s) (hπY_coup x).snd_eq
    rw [hker, h_fst]; exact Measure.disintegrate μ μ.condKernel

/-- Disintegration lower bound: whenever $\mu_0$ and $\mu$ share the same $X$-marginal and $c_Y$
is measurable, `OptimalTransport.condWasserstein` is bounded above by
`OptimalTransport.condWassersteinJoint`. -/
lemma condWasserstein_le_condWassersteinJoint {X Y : Type*} [MeasurableSpace X] [MeasurableEq X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {cY : Y × Y → ℝ≥0∞} (hcY : Measurable cY)
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst) :
    condWasserstein cY μ₀ μ ≤ condWassersteinJoint cY μ₀ μ := by
  refine le_condWassersteinJoint fun π hπ ↦ ?_
  by_cases htop : ∫⁻ p, condTransportCostYX cY p ∂π = ⊤
  · rw [htop]; exact le_top
  · have hae := ae_fst_eq_snd_of_lintegral_condTransportCostYX_lt_top (lt_top_iff_ne_top.mpr htop)
    have hπprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let proj : (X × Y) × (X × Y) → X × (Y × Y) := fun p ↦ (p.1.1, (p.1.2, p.2.2))
    have hproj : Measurable proj :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    let σ : Measure (X × (Y × Y)) := π.map proj
    have hσ_fst : σ.fst = μ₀.map Prod.fst := by
      change σ.map Prod.fst = μ₀.map Prod.fst
      rw [Measure.map_map measurable_fst hproj,
        show Prod.fst ∘ proj = Prod.fst ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_fst measurable_fst]
      have hπfst : π.map Prod.fst = μ₀ := hπ.fst_eq
      rw [hπfst]
    let κ : Kernel X (Y × Y) := σ.condKernel
    have hσ_dis : (μ₀.map Prod.fst) ⊗ₘ κ = σ := by rw [← hσ_fst]; exact Measure.disintegrate σ κ
    have hκ_fst_eq : (μ₀.map Prod.fst) ⊗ₘ (κ.map Prod.fst) = μ₀ := by
      rw [Measure.compProd_map measurable_fst, hσ_dis,
        Measure.map_map (measurable_id.prodMap measurable_fst) hproj,
        show Prod.map id Prod.fst ∘ proj = Prod.fst from rfl]
      exact hπ.fst_eq
    have hκ_snd_eq : (μ.map Prod.fst) ⊗ₘ (κ.map Prod.snd) = μ := by
      rw [← h_fst, Measure.compProd_map measurable_snd, hσ_dis,
        Measure.map_map (measurable_id.prodMap measurable_snd) hproj]
      have hae_snd : (Prod.map id Prod.snd ∘ proj) =ᵐ[π] Prod.snd := by
        filter_upwards [hae] with p hp; ext <;> simp [proj, hp]
      rw [Measure.map_congr hae_snd]; exact hπ.snd_eq
    have hκ_fst_ae : ∀ᵐ x ∂(μ₀.map Prod.fst), (κ x).map Prod.fst = μ₀.condKernel x := by
      filter_upwards [eq_condKernel_of_measure_eq_compProd (ρ := μ₀) _ hκ_fst_eq.symm] with x hx
      simpa only [Kernel.map_apply _ measurable_fst] using hx
    have hκ_snd_ae : ∀ᵐ x ∂(μ₀.map Prod.fst), (κ x).map Prod.snd = μ.condKernel x := by
      have huniq := eq_condKernel_of_measure_eq_compProd (ρ := μ) (κ.map Prod.snd) hκ_snd_eq.symm
      change ∀ᵐ x ∂(μ.map Prod.fst), (κ.map Prod.snd) x = μ.condKernel x at huniq
      rw [← h_fst] at huniq
      filter_upwards [huniq] with x hx
      simpa only [Kernel.map_apply _ measurable_snd] using hx
    have hκ_coup : ∀ᵐ x ∂(μ₀.map Prod.fst),
        TauCeti.IsCoupling (κ x) (μ₀.condKernel x) (μ.condKernel x) := by
      filter_upwards [hκ_fst_ae, hκ_snd_ae] with x hx₁ hx₂; exact ⟨hx₁, hx₂⟩
    calc
      condWasserstein cY μ₀ μ
        = ∫⁻ x, TauCeti.transportCost cY (μ₀.condKernel x) (μ.condKernel x) ∂(μ₀.map Prod.fst) :=
          condWasserstein_def cY μ₀ μ
      _ ≤ ∫⁻ x, (∫⁻ q, cY q ∂(κ x)) ∂(μ₀.map Prod.fst) :=
          lintegral_mono_ae (hκ_coup.mono fun x hx ↦ TauCeti.transportCost_le_lintegral hx cY)
      _ = ∫⁻ r, cY r.2 ∂((μ₀.map Prod.fst) ⊗ₘ κ) :=
          (Measure.lintegral_compProd (hcY.comp measurable_snd)).symm
      _ = ∫⁻ p, cY (p.1.2, p.2.2) ∂π := by
          rw [hσ_dis]; exact lintegral_map (f := fun r : X × (Y × Y) ↦ cY r.2)
            (hcY.comp measurable_snd) hproj
      _ ≤ ∫⁻ p, condTransportCostYX cY p ∂π := lintegral_mono fun p ↦ le_condTransportCostYX cY p

private lemma measurable_condKernel_pm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    Measurable (fun x ↦ (⟨ρ.condKernel x, inferInstance⟩ : ProbabilityMeasure Y)) :=
  (Kernel.measurable ρ.condKernel).subtype_mk

private lemma condWassersteinJoint_le_condWasserstein_of_optPlan
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {cY : Y × Y → ℝ≥0∞} (hcY : Measurable cY)
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst)
    {optPlan : ProbabilityMeasure Y × ProbabilityMeasure Y → ProbabilityMeasure (Y × Y)}
    (hopt_meas : Measurable optPlan)
    (hopt_coup : ∀ q,
      TauCeti.IsOptimalCoupling cY (optPlan q).toMeasure q.1.toMeasure q.2.toMeasure) :
    condWassersteinJoint cY μ₀ μ ≤ condWasserstein cY μ₀ μ := by
  let f₀ : X → ProbabilityMeasure Y := fun x ↦ ⟨μ₀.condKernel x, inferInstance⟩
  let f₁ : X → ProbabilityMeasure Y := fun x ↦ ⟨μ.condKernel x, inferInstance⟩
  let πY : Kernel X (Y × Y) :=
    ⟨fun x ↦ (optPlan (f₀ x, f₁ x)).toMeasure, measurable_subtype_coe.comp (hopt_meas.comp
      ((measurable_condKernel_pm μ₀).prodMk (measurable_condKernel_pm μ)))⟩
  have hπY_markov : IsMarkovKernel πY :=
    ⟨fun x ↦ by change IsProbabilityMeasure (optPlan (f₀ x, f₁ x)).toMeasure; infer_instance⟩
  let embed : X × (Y × Y) → (X × Y) × (X × Y) := fun p ↦ ((p.1, p.2.1), (p.1, p.2.2))
  have hembed : Measurable embed :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hπ := isCoupling_compProd_embed h_fst πY fun x ↦ (hopt_coup (f₀ x, f₁ x)).toIsCoupling
  calc
    condWassersteinJoint cY μ₀ μ
      ≤ ∫⁻ p, condTransportCostYX cY p ∂(((μ₀.map Prod.fst) ⊗ₘ πY).map embed) :=
        condWassersteinJoint_le_lintegral hπ
    _ ≤ ∫⁻ p, condTransportCostYX cY (embed p) ∂((μ₀.map Prod.fst) ⊗ₘ πY) :=
        lintegral_map_le _ hembed.aemeasurable
    _ = ∫⁻ p, cY p.2 ∂((μ₀.map Prod.fst) ⊗ₘ πY) :=
        lintegral_congr fun p ↦ condTransportCostYX_mk_same cY p.1 p.2.1 p.2.2
    _ = ∫⁻ x, (∫⁻ q, cY q ∂(πY x)) ∂(μ₀.map Prod.fst) :=
        Measure.lintegral_compProd (hcY.comp measurable_snd)
    _ = ∫⁻ x, TauCeti.transportCost cY (μ₀.condKernel x) (μ.condKernel x) ∂(μ₀.map Prod.fst) :=
        lintegral_congr fun x ↦ (hopt_coup (f₀ x, f₁ x)).lintegral_eq
    _ = condWasserstein cY μ₀ μ := (condWasserstein_def cY μ₀ μ).symm

/-- For Polish Borel spaces $X$ and compact Polish Borel $Y$ and a continuous nonnegative cost
$c_Y : Y \times Y \to \mathbb{R}$, the joint conditional transport cost $W_{c_{Y|X}}(\mu_0, \mu)$
between probability measures $\mu_0$ and $\mu$ is finite if and only if $\mu_0$ and $\mu$ have
the same $X$-marginal. -/
theorem condWassersteinJoint_lt_top_iff
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {cY : Y × Y → ℝ} (hcY_cont : Continuous cY) (hcY_nonneg : ∀ q, 0 ≤ cY q)
    (μ₀ μ : Measure (X × Y)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    condWassersteinJoint (fun q ↦ ENNReal.ofReal (cY q)) μ₀ μ < ⊤ ↔
      μ₀.map Prod.fst = μ.map Prod.fst := by
  have hXY_ne : Nonempty (X × Y) := by
    by_contra hemp
    have : IsEmpty (X × Y) := not_nonempty_iff.mp hemp
    have h0 : μ₀ Set.univ = 0 := by
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set (X × Y)), measure_empty]
    exact one_ne_zero ((measure_univ : μ₀ Set.univ = 1).symm.trans h0)
  have hY_ne : Nonempty Y := ⟨hXY_ne.some.2⟩
  refine ⟨fun hlt ↦ ?_, fun h_fst ↦ ?_⟩
  · obtain ⟨π, hπ, hπlt⟩ := condWassersteinJoint_lt_iff.mp hlt
    have hae := ae_fst_eq_snd_of_lintegral_condTransportCostYX_lt_top hπlt
    have heq1 : μ₀.map Prod.fst = π.map (fun p ↦ p.1.1) := by
      rw [← hπ.fst_eq, Measure.fst, Measure.map_map measurable_fst measurable_fst]; rfl
    have heq2 : μ.map Prod.fst = π.map (fun p ↦ p.2.1) := by
      rw [← hπ.snd_eq, Measure.snd, Measure.map_map measurable_fst measurable_snd]; rfl
    rw [heq1, heq2]; exact Measure.map_congr hae
  · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcY_cont.continuousOn
    have hm_meas : Measurable (fun x : X ↦ (μ₀.condKernel x).prod (μ.condKernel x)) :=
      ProbabilityMeasure.measurable_fun_prod.comp
        ((measurable_condKernel_pm μ₀).prodMk (measurable_condKernel_pm μ))
    let πY : Kernel X (Y × Y) := ⟨fun x ↦ (μ₀.condKernel x).prod (μ.condKernel x), hm_meas⟩
    have hπY_markov : IsMarkovKernel πY :=
      ⟨fun x ↦ by
        change IsProbabilityMeasure ((μ₀.condKernel x).prod (μ.condKernel x)); infer_instance⟩
    let embed : X × (Y × Y) → (X × Y) × (X × Y) := fun p ↦ ((p.1, p.2.1), (p.1, p.2.2))
    have hembed : Measurable embed :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hπ := isCoupling_compProd_embed h_fst πY fun x ↦ TauCeti.isCoupling_prod _ _
    have hcY_bound : ∀ q : Y × Y, ENNReal.ofReal (cY q) ≤ ENNReal.ofReal M := fun q ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := hM q (mem_univ q)
      rwa [Real.norm_eq_abs, abs_of_nonneg (hcY_nonneg q)] at hle
    have hle_M : condWassersteinJoint (fun q ↦ ENNReal.ofReal (cY q)) μ₀ μ ≤ ENNReal.ofReal M :=
      calc
        condWassersteinJoint (fun q ↦ ENNReal.ofReal (cY q)) μ₀ μ
          ≤ ∫⁻ p, condTransportCostYX (fun q ↦ ENNReal.ofReal (cY q)) p
              ∂(((μ₀.map Prod.fst) ⊗ₘ πY).map embed) := condWassersteinJoint_le_lintegral hπ
        _ ≤ ∫⁻ p, condTransportCostYX (fun q ↦ ENNReal.ofReal (cY q)) (embed p)
              ∂((μ₀.map Prod.fst) ⊗ₘ πY) := lintegral_map_le _ hembed.aemeasurable
        _ = ∫⁻ p, ENNReal.ofReal (cY p.2) ∂((μ₀.map Prod.fst) ⊗ₘ πY) :=
            lintegral_congr fun p ↦ condTransportCostYX_mk_same _ p.1 p.2.1 p.2.2
        _ ≤ ∫⁻ _, ENNReal.ofReal M ∂((μ₀.map Prod.fst) ⊗ₘ πY) :=
            lintegral_mono fun p ↦ hcY_bound p.2
        _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]
    exact hle_M.trans_lt ENNReal.ofReal_lt_top

/-- For Polish Borel spaces $X$ and compact Polish Borel $Y$, a continuous nonnegative cost
$c_Y : Y \times Y \to \mathbb{R}$, and probability measures $\mu_0$ and $\mu$ with the same
$X$-marginal, the joint conditional transport cost $W_{c_{Y|X}}(\mu_0, \mu)$ equals the
conditional Wasserstein distance $W_{\mathrm{cond}}(\mu_0, \mu)$. -/
theorem condWassersteinJoint_eq_condWasserstein
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {cY : Y × Y → ℝ} (hcY_cont : Continuous cY) (hcY_nonneg : ∀ q, 0 ≤ cY q)
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst) :
    condWassersteinJoint (fun q ↦ ENNReal.ofReal (cY q)) μ₀ μ =
      condWasserstein (fun q ↦ ENNReal.ofReal (cY q)) μ₀ μ := by
  obtain ⟨optPlan, hopt_meas, hopt_coup⟩ :=
    exists_measurable_optPlan_of_compact hcY_cont hcY_nonneg
  have hcY_meas : Measurable (fun q ↦ ENNReal.ofReal (cY q)) :=
    (ENNReal.continuous_ofReal.comp hcY_cont).measurable
  exact le_antisymm
    (condWassersteinJoint_le_condWasserstein_of_optPlan hcY_meas h_fst hopt_meas hopt_coup)
    (condWasserstein_le_condWassersteinJoint hcY_meas h_fst)

private lemma measurable_transportCost_condKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {cY : Y × Y → ℝ≥0∞} (hcY : LowerSemicontinuous cY)
    (μ₀ μ : Measure (X × Y)) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ] :
    Measurable fun x : X ↦ TauCeti.transportCost cY (μ₀.condKernel x) (μ.condKernel x) :=
  (TauCeti.lowerSemicontinuous_transportCost hcY).measurable.comp
    ((measurable_condKernel_pm μ₀).prodMk (measurable_condKernel_pm μ))

/-- Real-valued Bochner-integral identity for `OptimalTransport.condWassersteinJoint` and
`OptimalTransport.condWasserstein` on Polish Borel $X$ and compact Polish Borel $Y$ with
continuous nonnegative fiber cost. -/
theorem condWassersteinJoint_toReal_eq_integral
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {cY : Y × Y → ℝ} (hcY_cont : Continuous cY) (hcY_nonneg : ∀ q, 0 ≤ cY q)
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst) :
    (condWassersteinJoint (fun q ↦ ENNReal.ofReal (cY q)) μ₀ μ).toReal =
      ∫ x, (TauCeti.transportCost (fun q ↦ ENNReal.ofReal (cY q))
        (μ₀.condKernel x) (μ.condKernel x)).toReal ∂(μ₀.map Prod.fst) := by
  rw [condWassersteinJoint_eq_condWasserstein hcY_cont hcY_nonneg h_fst, condWasserstein_def]
  have hcY_lsc : LowerSemicontinuous (fun q ↦ ENNReal.ofReal (cY q)) :=
    (ENNReal.continuous_ofReal.comp hcY_cont).lowerSemicontinuous
  have htc_meas := measurable_transportCost_condKernel hcY_lsc μ₀ μ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcY_cont.continuousOn
  have hbound : ∀ x : X,
      TauCeti.transportCost (fun q ↦ ENNReal.ofReal (cY q)) (μ₀.condKernel x) (μ.condKernel x) ≤
        ENNReal.ofReal M := fun x ↦ by
    have hc_le : ∀ q : Y × Y, ENNReal.ofReal (cY q) ≤ ENNReal.ofReal M := fun q ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := hM q (mem_univ q)
      rwa [Real.norm_eq_abs, abs_of_nonneg (hcY_nonneg q)] at hle
    calc
      TauCeti.transportCost (fun q ↦ ENNReal.ofReal (cY q)) (μ₀.condKernel x) (μ.condKernel x)
        ≤ ∫⁻ q, ENNReal.ofReal (cY q) ∂((μ₀.condKernel x).prod (μ.condKernel x)) :=
          TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod _ _) _
      _ ≤ ∫⁻ _, ENNReal.ofReal M ∂((μ₀.condKernel x).prod (μ.condKernel x)) :=
          lintegral_mono hc_le
      _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]
  exact (integral_toReal htc_meas.aemeasurable
    (Eventually.of_forall fun x ↦ (hbound x).trans_lt ENNReal.ofReal_lt_top)).symm

private lemma compact_polish_of_isCompact {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsCompact S) : CompactSpace S ∧ PolishSpace S :=
  ⟨isCompact_iff_compactSpace.mp hS, hS.isClosed.polishSpace⟩

private lemma continuous_subtype_sub_sq {m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m))) :
    Continuous (fun q : Y × Y ↦ ‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2) :=
  ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).norm.pow 2

/-- Specialization of part (i) of the conditional Wasserstein equivalence to compact subsets
$X \subseteq \mathbb{R}^n$ and $Y \subseteq \mathbb{R}^m$ with squared Euclidean cost
$c_Y(y, v) = \|y - v\|_2^2$. -/
theorem condWassersteinJoint_lt_top_iff_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y)
    (μ₀ μ : Measure (X × Y)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    condWassersteinJoint
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))
        μ₀ μ < ⊤ ↔
      μ₀.map Prod.fst = μ.map Prod.fst := by
  have _ : PolishSpace X := hX.isClosed.polishSpace
  obtain ⟨_, _⟩ := compact_polish_of_isCompact hY
  exact condWassersteinJoint_lt_top_iff (continuous_subtype_sub_sq Y) (fun _ ↦ sq_nonneg _) μ₀ μ

/-- Specialization of part (ii) of the conditional Wasserstein equivalence to compact subsets
$X \subseteq \mathbb{R}^n$ and $Y \subseteq \mathbb{R}^m$ with squared Euclidean cost
$c_Y(y, v) = \|y - v\|_2^2$. -/
theorem condWassersteinJoint_eq_condWasserstein_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) [Nonempty Y]
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst) :
    condWassersteinJoint
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))
        μ₀ μ =
      @condWasserstein X Y _ _ ⟨inferInstance, inferInstance, hY.isClosed.polishSpace⟩ _
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))
        μ₀ μ _ _ := by
  have _ : PolishSpace X := hX.isClosed.polishSpace
  obtain ⟨_, _⟩ := compact_polish_of_isCompact hY
  exact condWassersteinJoint_eq_condWasserstein (continuous_subtype_sub_sq Y)
    (fun _ ↦ sq_nonneg _) h_fst

/-- Real-valued Bochner-integral specialization of the conditional Wasserstein equivalence to
compact subsets $X \subseteq \mathbb{R}^n$ and $Y \subseteq \mathbb{R}^m$ with squared Euclidean
cost $c_Y(y, v) = \|y - v\|_2^2$. -/
theorem condWassersteinJoint_toReal_eq_integral_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) [Nonempty Y]
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst) :
    (condWassersteinJoint
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))
        μ₀ μ).toReal =
      ∫ x, (TauCeti.transportCost
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))
        (@Measure.condKernel X Y _ _ ⟨inferInstance, inferInstance, hY.isClosed.polishSpace⟩
          _ μ₀ _ x)
        (@Measure.condKernel X Y _ _ ⟨inferInstance, inferInstance, hY.isClosed.polishSpace⟩
          _ μ _ x)).toReal ∂(μ₀.map Prod.fst) := by
  have _ : PolishSpace X := hX.isClosed.polishSpace
  obtain ⟨_, _⟩ := compact_polish_of_isCompact hY
  exact condWassersteinJoint_toReal_eq_integral (continuous_subtype_sub_sq Y)
    (fun _ ↦ sq_nonneg _) h_fst

/-- General Polish-space equivalence between `OptimalTransport.condWassersteinJoint` and
`OptimalTransport.condWasserstein` for any lower semicontinuous cost $c_Y$ when $\mu_0$ and
$\mu$ share the same $X$-marginal. -/
theorem condWassersteinJoint_eq_condWasserstein_of_polishSpace
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {cY : Y × Y → ℝ≥0∞} (hcY : LowerSemicontinuous cY)
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst) :
    condWassersteinJoint cY μ₀ μ = condWasserstein cY μ₀ μ := by
  obtain ⟨optPlan, hopt_meas, hopt_coup⟩ :=
    exists_measurable_optPlan_of_lowerSemicontinuous hcY
  exact le_antisymm
    (condWassersteinJoint_le_condWasserstein_of_optPlan hcY.measurable h_fst hopt_meas hopt_coup)
    (condWasserstein_le_condWassersteinJoint hcY.measurable h_fst)

/-- Remark on $W \le W_{\mathrm{cond}}$: for probability measures $\mu_0$ and $\mu$ on a product
of Polish normed Borel spaces $E \times F$ sharing the same $E$-marginal, the joint quadratic
transport cost is bounded above by the conditional Wasserstein distance. -/
theorem transportCost_sq_le_condWasserstein
    {E F : Type*} [NormedAddCommGroup E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    {μ₀ μ : Measure (E × F)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst) :
    TauCeti.transportCost
        (fun p : (E × F) × (E × F) ↦
          ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)) μ₀ μ ≤
      condWasserstein (fun q : F × F ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) μ₀ μ := by
  have hcY_cont : Continuous (fun q : F × F ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) :=
    ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm.pow 2)
  rw [← condWassersteinJoint_eq_condWasserstein_of_polishSpace hcY_cont.lowerSemicontinuous h_fst]
  refine TauCeti.transportCost_mono fun p ↦ ?_
  by_cases hp : p.1.1 = p.2.1
  · rw [condTransportCostYX_of_eq hp, hp, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  · rw [condTransportCostYX_of_ne hp]; exact le_top

/-- Compact Euclidean subset specialization of $W \le W_{\mathrm{cond}}$ for
$X \subseteq \mathbb{R}^n$ and $Y \subseteq \mathbb{R}^m$. -/
theorem transportCost_sq_le_condWasserstein_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) [Nonempty Y]
    {μ₀ μ : Measure (X × Y)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (h_fst : μ₀.map Prod.fst = μ.map Prod.fst) :
    TauCeti.transportCost
        (fun p : (X × Y) × (X × Y) ↦
          ENNReal.ofReal
            (‖(p.1.1 : EuclideanSpace ℝ (Fin n)) - p.2.1‖ ^ 2 +
              ‖(p.1.2 : EuclideanSpace ℝ (Fin m)) - p.2.2‖ ^ 2)) μ₀ μ ≤
      @condWasserstein X Y _ _ ⟨inferInstance, inferInstance, hY.isClosed.polishSpace⟩ _
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))
        μ₀ μ _ _ := by
  rw [← condWassersteinJoint_eq_condWasserstein_euclideanSubset hX hY h_fst]
  refine TauCeti.transportCost_mono fun p ↦ ?_
  by_cases hp : p.1.1 = p.2.1
  · rw [condTransportCostYX_of_eq hp, hp, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  · rw [condTransportCostYX_of_ne hp]; exact le_top

/-- First probability distribution $\mu_0 = \tfrac{1}{2}\delta_{(0,0)} + \tfrac{1}{2}\delta_{(1,2)}$
on $\mathbb{R} \times \mathbb{R}$ for the strict-inequality witness $W < W_{\mathrm{cond}}$. -/
def strictWitnessMu0 : Measure (ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 2)

/-- Second probability distribution $\mu = \tfrac{1}{2}\delta_{(0,2)} + \tfrac{1}{2}\delta_{(1,0)}$
on $\mathbb{R} \times \mathbb{R}$ for the strict-inequality witness $W < W_{\mathrm{cond}}$. -/
def strictWitnessMu1 : Measure (ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 2) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 0)

/-- Definitional formula for `OptimalTransport.strictWitnessMu0`. -/
lemma strictWitnessMu0_def :
    strictWitnessMu0 =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 2) := rfl

/-- Definitional formula for `OptimalTransport.strictWitnessMu1`. -/
lemma strictWitnessMu1_def :
    strictWitnessMu1 =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 2) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 0) := rfl

/-- `OptimalTransport.strictWitnessMu0` is a probability measure on $\mathbb{R} \times \mathbb{R}$.
-/
instance instIsProbabilityMeasureStrictWitnessMu0 : IsProbabilityMeasure strictWitnessMu0 :=
  ⟨by simp [strictWitnessMu0_def, ENNReal.inv_two_add_inv_two]⟩

/-- `OptimalTransport.strictWitnessMu1` is a probability measure on $\mathbb{R} \times \mathbb{R}$.
-/
instance instIsProbabilityMeasureStrictWitnessMu1 : IsProbabilityMeasure strictWitnessMu1 :=
  ⟨by simp [strictWitnessMu1_def, ENNReal.inv_two_add_inv_two]⟩

private def twoPointProb (x₀ x₁ y₀ y₁ : ℝ) : Measure (ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₀, y₀) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₁, y₁)

private instance instIsFiniteMeasureTwoPointProb (x₀ x₁ y₀ y₁ : ℝ) :
    IsFiniteMeasure (twoPointProb x₀ x₁ y₀ y₁) :=
  ⟨by simp [twoPointProb, ENNReal.inv_two_add_inv_two]⟩

private lemma twoPointProb_map_fst (x₀ x₁ y₀ y₁ : ℝ) :
    (twoPointProb x₀ x₁ y₀ y₁).map Prod.fst =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁ := by
  rw [twoPointProb, Measure.map_add _ _ measurable_fst,
    Measure.map_smul (2⁻¹ : ℝ≥0∞) measurable_fst.aemeasurable,
    Measure.map_smul (2⁻¹ : ℝ≥0∞) measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]

/-- Both witness distributions on $\mathbb{R} \times \mathbb{R}$ share the same $X$-marginal
$\tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1$. -/
lemma strictWitness_map_fst_eq :
    strictWitnessMu0.map Prod.fst = strictWitnessMu1.map Prod.fst := by
  change (twoPointProb 0 1 0 2).map Prod.fst = (twoPointProb 0 1 2 0).map Prod.fst
  rw [twoPointProb_map_fst, twoPointProb_map_fst]

private lemma twoPointProb_condKernel_left {x₀ x₁ y₀ y₁ : ℝ} (hne : x₀ ≠ x₁) :
    (twoPointProb x₀ x₁ y₀ y₁).condKernel x₀ = Measure.dirac y₀ := by
  have hfst : (twoPointProb x₀ x₁ y₀ y₁).fst {x₀} = 2⁻¹ := by
    change ((twoPointProb x₀ x₁ y₀ y₁).map Prod.fst) {x₀} = 2⁻¹
    rw [twoPointProb_map_fst, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton x₀),
      Measure.dirac_apply' _ (MeasurableSet.singleton x₀)]
    simp [hne.symm]
  have hne0 : (twoPointProb x₀ x₁ y₀ y₁).fst {x₀} ≠ 0 := by rw [hfst]; norm_num
  ext s hs
  rw [Measure.condKernel_apply_of_ne_zero hne0 s, hfst]
  simp only [twoPointProb, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ ((MeasurableSet.singleton x₀).prod hs)]
  have h1 : (x₁, y₁) ∉ ({x₀} : Set ℝ) ×ˢ s := by simp [hne.symm]
  rw [Set.indicator_of_notMem h1, mul_zero, add_zero]
  by_cases hy : y₀ ∈ s
  · have hm : (x₀, y₀) ∈ ({x₀} : Set ℝ) ×ˢ s := by simp [hy]
    rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one,
      ENNReal.inv_mul_cancel (by simp) (by simp)]
    simp [Measure.dirac_apply' _ hs, hy]
  · have hm : (x₀, y₀) ∉ ({x₀} : Set ℝ) ×ˢ s := by simp [hy]
    rw [Set.indicator_of_notMem hm, mul_zero, mul_zero]
    simp [Measure.dirac_apply' _ hs, hy]

private lemma condKernel_eq_of_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {ρ₁ ρ₂ : Measure (X × Y)}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) (x : X) :
    ρ₁.condKernel x = ρ₂.condKernel x := by
  subst h; rfl

/-- Exact value $W_{\mathrm{cond}}(\mu_0, \mu) = 4$ for the strict-inequality witness on
$\mathbb{R} \times \mathbb{R}$. -/
theorem strictWitness_cond_eq_four :
    condWasserstein (fun q : ℝ × ℝ ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2))
      strictWitnessMu0 strictWitnessMu1 = 4 := by
  let cY : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)
  have hcY_cont : Continuous cY :=
    ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm.pow 2)
  have htc_meas := measurable_transportCost_condKernel hcY_cont.lowerSemicontinuous
    strictWitnessMu0 strictWitnessMu1
  have h00 : strictWitnessMu0.condKernel 0 = Measure.dirac 0 :=
    (condKernel_eq_of_eq rfl 0).trans
      (twoPointProb_condKernel_left (x₀ := 0) (x₁ := 1) (y₀ := 0) (y₁ := 2) (by norm_num))
  have h01 : strictWitnessMu0.condKernel 1 = Measure.dirac 2 := by
    have h01eq : strictWitnessMu0 = twoPointProb 1 0 2 0 :=
      strictWitnessMu0_def.trans (add_comm _ _)
    exact (condKernel_eq_of_eq h01eq 1).trans
      (twoPointProb_condKernel_left (x₀ := 1) (x₁ := 0) (y₀ := 2) (y₁ := 0) (by norm_num))
  have h10 : strictWitnessMu1.condKernel 0 = Measure.dirac 2 :=
    (condKernel_eq_of_eq rfl 0).trans
      (twoPointProb_condKernel_left (x₀ := 0) (x₁ := 1) (y₀ := 2) (y₁ := 0) (by norm_num))
  have h11 : strictWitnessMu1.condKernel 1 = Measure.dirac 0 := by
    have h11eq : strictWitnessMu1 = twoPointProb 1 0 0 2 :=
      strictWitnessMu1_def.trans (add_comm _ _)
    exact (condKernel_eq_of_eq h11eq 1).trans
      (twoPointProb_condKernel_left (x₀ := 1) (x₁ := 0) (y₀ := 0) (y₁ := 2) (by norm_num))
  have hfst0 : strictWitnessMu0.map Prod.fst =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) :=
    twoPointProb_map_fst 0 1 0 2
  rw [condWasserstein_def, hfst0, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ htc_meas, lintegral_dirac' _ htc_meas,
    h00, h01, h10, h11, TauCeti.transportCost_dirac_dirac hcY_cont.measurable,
    TauCeti.transportCost_dirac_dirac hcY_cont.measurable]
  have hc02 : cY (0, 2) = 4 := by simp [cY]; norm_num
  have hc20 : cY (2, 0) = 4 := by simp [cY]; norm_num
  rw [hc02, hc20, smul_eq_mul, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- Exact value $W(\mu_0, \mu) = 1$ for the strict-inequality witness on
$\mathbb{R} \times \mathbb{R}$. -/
theorem strictWitness_joint_eq_one :
    TauCeti.transportCost
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2))
        strictWitnessMu0 strictWitnessMu1 = 1 := by
  let cXY : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)
  have hcXY_meas : Measurable cXY :=
    (ENNReal.continuous_ofReal.comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm.pow 2
        |>.add (((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd)).norm.pow 2))).measurable
  let π : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac ((0, 0), (1, 0)) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1, 2), (0, 2))
  have hπ_fst : π.fst = strictWitnessMu0 := by
    change π.map Prod.fst = strictWitnessMu0
    rw [Measure.map_add _ _ measurable_fst,
      Measure.map_smul (2⁻¹ : ℝ≥0∞) measurable_fst.aemeasurable,
      Measure.map_smul (2⁻¹ : ℝ≥0∞) measurable_fst.aemeasurable,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst, strictWitnessMu0_def]
  have hπ_snd : π.snd = strictWitnessMu1 := by
    change π.map Prod.snd = strictWitnessMu1
    rw [Measure.map_add _ _ measurable_snd,
      Measure.map_smul (2⁻¹ : ℝ≥0∞) measurable_snd.aemeasurable,
      Measure.map_smul (2⁻¹ : ℝ≥0∞) measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd,
      strictWitnessMu1_def, add_comm]
  have hupper : TauCeti.transportCost cXY strictWitnessMu0 strictWitnessMu1 ≤ 1 := by
    refine (TauCeti.transportCost_le_lintegral ⟨hπ_fst, hπ_snd⟩ cXY).trans_eq ?_
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hcXY_meas, lintegral_dirac' _ hcXY_meas]
    have h1 : cXY ((0, 0), (1, 0)) = 1 := by simp [cXY]
    have h2 : cXY ((1, 2), (0, 2)) = 1 := by simp [cXY]
    rw [h1, h2]; simp only [smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
  have hlower : 1 ≤ TauCeti.transportCost cXY strictWitnessMu0 strictWitnessMu1 := by
    refine TauCeti.le_transportCost fun σ hσ ↦ ?_
    have hσprob : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
    let A : Set (ℝ × ℝ) := {(0, 0), (1, 2)}
    let B : Set (ℝ × ℝ) := {(0, 2), (1, 0)}
    have hA_meas : MeasurableSet A := (MeasurableSet.singleton (1, 2)).insert (0, 0)
    have hB_meas : MeasurableSet B := (MeasurableSet.singleton (1, 0)).insert (0, 2)
    have hA_compl : strictWitnessMu0 Aᶜ = 0 := by
      rw [strictWitnessMu0_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hA_meas.compl, Measure.dirac_apply' _ hA_meas.compl]; simp [A]
    have hB_compl : strictWitnessMu1 Bᶜ = 0 := by
      rw [strictWitnessMu1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hB_meas.compl, Measure.dirac_apply' _ hB_meas.compl]; simp [B]
    have hAB_compl : σ (A ×ˢ B)ᶜ = 0 := by
      have hsub : (A ×ˢ B)ᶜ ⊆ Aᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Bᶜ := by
        rintro ⟨x, y⟩ hxy
        by_cases hx : x ∈ A
        · right; exact ⟨trivial, fun hy ↦ hxy ⟨hx, hy⟩⟩
        · left; exact ⟨hx, trivial⟩
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
      rw [hσ.measure_prod_univ hA_meas.compl, hσ.measure_univ_prod hB_meas.compl,
        hA_compl, hB_compl, add_zero]
    have hcost_ge : ∀ᵐ p ∂σ, (1 : ℝ≥0∞) ≤ cXY p := by
      filter_upwards [ae_iff.mpr hAB_compl] with p hp
      rcases hp with ⟨hpA, hpB⟩
      simp only [A, B, mem_insert_iff, mem_singleton_iff] at hpA hpB
      rcases hpA with hA | hA <;> rcases hpB with hB | hB <;>
        simp [cXY, hA, hB] <;> norm_num
    calc
      (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂σ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ p, cXY p ∂σ := lintegral_mono_ae hcost_ge
  exact le_antisymm hupper hlower

/-- Strict separation witness on $\mathbb{R} \times \mathbb{R}$: there exist probability
measures $\mu_0, \mu \in \mathcal{P}(\mathbb{R} \times \mathbb{R})$ with common $X$-marginal
such that $W(\mu_0, \mu) < W_{\mathrm{cond}}(\mu_0, \mu)$. -/
theorem exists_transportCost_lt_condWasserstein :
    ∃ (μ₀ μ : ProbabilityMeasure (ℝ × ℝ)),
      (μ₀ : Measure (ℝ × ℝ)).map Prod.fst = (μ : Measure (ℝ × ℝ)).map Prod.fst ∧
      TauCeti.transportCost
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
            ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2))
          (μ₀ : Measure (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) <
        condWasserstein (fun q : ℝ × ℝ ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2))
          (μ₀ : Measure (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) := by
  refine ⟨⟨strictWitnessMu0, inferInstance⟩, ⟨strictWitnessMu1, inferInstance⟩,
    strictWitness_map_fst_eq, ?_⟩
  change TauCeti.transportCost _ strictWitnessMu0 strictWitnessMu1 <
    condWasserstein _ strictWitnessMu0 strictWitnessMu1
  rw [strictWitness_joint_eq_one, strictWitness_cond_eq_four]; norm_num

end ConditionalWassersteinEquivalence

/-! ### Comparison of DRO bounds and Section 5 operator Lipschitz constants -/

section ComparisonOfBounds

/-- Percentage relative gap $100 \cdot (\sqrt{\mathrm{joint}} - \sqrt{P(Y|X)}) /
\sqrt{\mathrm{joint}}$ between the joint DRO bound and the $P(Y|X)$-DRO bound for fidelity
$F \ge 0$, inverse Lipschitz constant $L_G \ge 0$, and Wasserstein radius $\varepsilon \ge 0$. -/
def jointVsCondGap (F L_G ε : ℝ) : ℝ :=
  100 * (Real.sqrt ε * (Real.sqrt (1 + L_G ^ 2) - L_G)) / (F + Real.sqrt (ε * (1 + L_G ^ 2)))

/-- Definitional formula for `OptimalTransport.jointVsCondGap`. -/
lemma jointVsCondGap_def (F L_G ε : ℝ) :
    jointVsCondGap F L_G ε =
      100 * (Real.sqrt ε * (Real.sqrt (1 + L_G ^ 2) - L_G)) /
        (F + Real.sqrt (ε * (1 + L_G ^ 2))) := rfl

private lemma sqrt_one_add_sq_sub_self_pos (L_G : ℝ) : 0 < Real.sqrt (1 + L_G ^ 2) - L_G := by
  have hsqrt : |L_G| < Real.sqrt (1 + L_G ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_one_add _)
  linarith [le_abs_self L_G]

private lemma sqrt_one_add_sq_sub_eq_inv {L_G : ℝ} (hL : 0 ≤ L_G) :
    Real.sqrt (1 + L_G ^ 2) - L_G = 1 / (Real.sqrt (1 + L_G ^ 2) + L_G) := by
  have hpos : 0 < Real.sqrt (1 + L_G ^ 2) + L_G :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hL
  refine eq_div_of_mul_eq hpos.ne' ?_
  have hsq : (Real.sqrt (1 + L_G ^ 2)) ^ 2 = 1 + L_G ^ 2 := Real.sq_sqrt (by positivity)
  linarith [show (Real.sqrt (1 + L_G ^ 2) - L_G) * (Real.sqrt (1 + L_G ^ 2) + L_G) =
    (Real.sqrt (1 + L_G ^ 2)) ^ 2 - L_G ^ 2 by ring]

/-- The $P(Y|X)$-DRO worst-case risk bound is never larger than the joint DRO worst-case risk
bound for nonnegative fidelity $F$, Lipschitz constant $L_G$, and Wasserstein radius
$\varepsilon$. -/
theorem condRiskBound_le_jointRiskBound {F L_G ε : ℝ}
    (hF : 0 ≤ F) (hL : 0 ≤ L_G) (hε : 0 ≤ ε) :
    (F + L_G * Real.sqrt ε) ^ 2 ≤ (F + Real.sqrt (ε * (1 + L_G ^ 2))) ^ 2 := by
  have hmul : L_G * Real.sqrt ε ≤ Real.sqrt (ε * (1 + L_G ^ 2)) :=
    calc
      L_G * Real.sqrt ε = Real.sqrt (L_G ^ 2) * Real.sqrt ε := by rw [Real.sqrt_sq hL]
      _ = Real.sqrt (ε * L_G ^ 2) := by rw [← Real.sqrt_mul (sq_nonneg L_G), mul_comm]
      _ ≤ Real.sqrt (ε * (1 + L_G ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε)
  exact pow_le_pow_left₀ (add_nonneg hF (mul_nonneg hL (Real.sqrt_nonneg ε)))
    (add_le_add_right hmul F) 2

/-- When $\varepsilon > 0$, the $P(Y|X)$-DRO worst-case risk bound is strictly smaller than the
joint DRO worst-case risk bound for every $F \ge 0$ and $L_G \ge 0$. -/
theorem condRiskBound_lt_jointRiskBound {F L_G ε : ℝ}
    (hF : 0 ≤ F) (hL : 0 ≤ L_G) (hε : 0 < ε) :
    (F + L_G * Real.sqrt ε) ^ 2 < (F + Real.sqrt (ε * (1 + L_G ^ 2))) ^ 2 := by
  have hmul : L_G * Real.sqrt ε < Real.sqrt (ε * (1 + L_G ^ 2)) :=
    calc
      L_G * Real.sqrt ε = Real.sqrt (L_G ^ 2) * Real.sqrt ε := by rw [Real.sqrt_sq hL]
      _ = Real.sqrt (ε * L_G ^ 2) := by rw [← Real.sqrt_mul (sq_nonneg L_G), mul_comm]
      _ < Real.sqrt (ε * (1 + L_G ^ 2)) :=
        Real.sqrt_lt_sqrt (mul_nonneg hε.le (sq_nonneg L_G))
          (mul_lt_mul_of_pos_left (lt_one_add (L_G ^ 2)) hε)
  exact pow_lt_pow_left₀ (add_lt_add_right hmul F)
    (add_nonneg hF (mul_nonneg hL (Real.sqrt_nonneg ε))) two_ne_zero

/-- Exact algebraic identity expressing `OptimalTransport.jointVsCondGap` as the percentage
relative difference between the square roots of the joint and $P(Y|X)$ risk bounds. -/
theorem jointVsCondGap_eq_relDiff {F L_G ε : ℝ}
    (hF : 0 ≤ F) (hL : 0 ≤ L_G) (hε : 0 ≤ ε) :
    100 * (Real.sqrt ((F + Real.sqrt (ε * (1 + L_G ^ 2))) ^ 2) -
        Real.sqrt ((F + L_G * Real.sqrt ε) ^ 2)) /
        Real.sqrt ((F + Real.sqrt (ε * (1 + L_G ^ 2))) ^ 2) =
      jointVsCondGap F L_G ε := by
  have h1 : 0 ≤ F + Real.sqrt (ε * (1 + L_G ^ 2)) := add_nonneg hF (Real.sqrt_nonneg _)
  have h2 : 0 ≤ F + L_G * Real.sqrt ε := add_nonneg hF (mul_nonneg hL (Real.sqrt_nonneg ε))
  rw [Real.sqrt_sq h1, Real.sqrt_sq h2, jointVsCondGap_def, Real.sqrt_mul hε (1 + L_G ^ 2)]
  ring

/-- Nonnegativity of `OptimalTransport.jointVsCondGap` for $F \ge 0$. -/
theorem jointVsCondGap_nonneg {F L_G ε : ℝ} (hF : 0 ≤ F) :
    0 ≤ jointVsCondGap F L_G ε := by
  rw [jointVsCondGap_def]
  exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg ε)
    (sqrt_one_add_sq_sub_self_pos L_G).le)) (add_nonneg hF (Real.sqrt_nonneg _))

/-- Strict positivity of `OptimalTransport.jointVsCondGap` when $\varepsilon > 0$ and $F \ge 0$. -/
theorem jointVsCondGap_pos {F L_G ε : ℝ} (hF : 0 ≤ F) (hε : 0 < ε) :
    0 < jointVsCondGap F L_G ε := by
  rw [jointVsCondGap_def]
  exact div_pos (mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr hε)
    (sqrt_one_add_sq_sub_self_pos L_G)))
    (add_pos_of_nonneg_of_pos hF (Real.sqrt_pos.mpr (mul_pos hε (by positivity))))

/-- For fixed $F \ge 0$ and $\varepsilon \ge 0$, the percentage gap
`OptimalTransport.jointVsCondGap` is antitone in the Lipschitz constant $L_G \ge 0$. -/
theorem antitoneOn_jointVsCondGap_lipschitz {F ε : ℝ} (hF : 0 ≤ F) (hε : 0 ≤ ε) :
    AntitoneOn (fun L_G ↦ jointVsCondGap F L_G ε) (Set.Ici 0) := by
  intro L₁ hL₁ L₂ hL₂ hle
  rw [mem_Ici] at hL₁ hL₂; dsimp only
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp [jointVsCondGap_def]
  · rw [jointVsCondGap_def, jointVsCondGap_def]
    have hsub_le : Real.sqrt (1 + L₂ ^ 2) - L₂ ≤ Real.sqrt (1 + L₁ ^ 2) - L₁ := by
      rw [sqrt_one_add_sq_sub_eq_inv hL₁, sqrt_one_add_sq_sub_eq_inv hL₂]
      refine one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity))
        hL₁) (add_le_add (Real.sqrt_le_sqrt (by gcongr)) hle)
    have hnum_le : 100 * (Real.sqrt ε * (Real.sqrt (1 + L₂ ^ 2) - L₂)) ≤
        100 * (Real.sqrt ε * (Real.sqrt (1 + L₁ ^ 2) - L₁)) := by gcongr
    have hnum_nn : 0 ≤ 100 * (Real.sqrt ε * (Real.sqrt (1 + L₁ ^ 2) - L₁)) :=
      mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg ε)
        (sqrt_one_add_sq_sub_self_pos L₁).le)
    have hden_pos : 0 < F + Real.sqrt (ε * (1 + L₁ ^ 2)) :=
      add_pos_of_nonneg_of_pos hF (Real.sqrt_pos.mpr (mul_pos hε_pos (by positivity)))
    exact div_le_div₀ hnum_nn hnum_le hden_pos (by gcongr)

/-- For fixed $L_G$ and $\varepsilon \ge 0$, the percentage gap `OptimalTransport.jointVsCondGap`
is antitone in the fidelity $F \ge 0$. -/
theorem antitoneOn_jointVsCondGap_fidelity {L_G ε : ℝ} (hε : 0 ≤ ε) :
    AntitoneOn (fun F ↦ jointVsCondGap F L_G ε) (Set.Ici 0) := by
  intro F₁ hF₁ F₂ hF₂ hle
  rw [mem_Ici] at hF₁ hF₂; dsimp only
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp [jointVsCondGap_def]
  · rw [jointVsCondGap_def, jointVsCondGap_def]
    have hnum_nn : 0 ≤ 100 * (Real.sqrt ε * (Real.sqrt (1 + L_G ^ 2) - L_G)) :=
      mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg ε)
        (sqrt_one_add_sq_sub_self_pos L_G).le)
    have hden_pos : 0 < F₁ + Real.sqrt (ε * (1 + L_G ^ 2)) :=
      add_pos_of_nonneg_of_pos hF₁ (Real.sqrt_pos.mpr (mul_pos hε_pos (by positivity)))
    exact div_le_div_of_nonneg_left hnum_nn hden_pos (add_le_add_left hle _)

/-- Asymptotic vanishing of `OptimalTransport.jointVsCondGap`: as the Lipschitz constant
$L_G \to \infty$, the percentage gap between the joint and $P(Y|X)$ bounds converges to $0$. -/
theorem tendsto_jointVsCondGap_atTop (F ε : ℝ) :
    Tendsto (fun L_G ↦ jointVsCondGap F L_G ε) atTop (𝓝 0) := by
  by_cases hε : ε ≤ 0
  · have hzero : (fun L_G ↦ jointVsCondGap F L_G ε) = fun _ ↦ 0 := by
      ext L_G; simp [jointVsCondGap_def, Real.sqrt_eq_zero_of_nonpos hε]
    rw [hzero]; exact tendsto_const_nhds
  · have hε_pos : 0 < ε := lt_of_not_ge hε
    have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    let L₀ : ℝ := max 1 (2 * |F| / Real.sqrt ε + 1)
    have hbound : ∀ᶠ L_G in atTop,
        0 ≤ jointVsCondGap F L_G ε ∧ jointVsCondGap F L_G ε ≤ 200 / L_G := by
      filter_upwards [eventually_ge_atTop L₀] with L_G hL
      have hL_pos : 0 < L_G := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
      have hL1 : 1 ≤ L_G := (le_max_left _ _).trans hL
      have hLF : 2 * |F| / Real.sqrt ε ≤ L_G :=
        (le_trans (by linarith) (le_max_right 1 _)).trans hL
      have hden_ge_sqrt : Real.sqrt ε * L_G ≤ Real.sqrt (ε * (1 + L_G ^ 2)) :=
        calc
          Real.sqrt ε * L_G = Real.sqrt ε * Real.sqrt (L_G ^ 2) := by rw [Real.sqrt_sq hL_pos.le]
          _ = Real.sqrt (ε * L_G ^ 2) := (Real.sqrt_mul hε_pos.le _).symm
          _ ≤ Real.sqrt (ε * (1 + L_G ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
              hε_pos.le)
      have hprod_ge : 2 * |F| ≤ Real.sqrt ε * L_G := by rwa [div_le_iff₀' hsε_pos] at hLF
      have hden_ge : Real.sqrt ε / 2 ≤ F + Real.sqrt (ε * (1 + L_G ^ 2)) := by
        have hF_abs : -|F| ≤ F := neg_abs_le F
        have h1 : Real.sqrt ε / 2 ≤ Real.sqrt ε * L_G / 2 := by nlinarith
        linarith
      have hden_pos : 0 < F + Real.sqrt (ε * (1 + L_G ^ 2)) :=
        lt_of_lt_of_le (half_pos hsε_pos) hden_ge
      have hsub_le : Real.sqrt (1 + L_G ^ 2) - L_G ≤ 1 / L_G := by
        rw [sqrt_one_add_sq_sub_eq_inv hL_pos.le]
        exact one_div_le_one_div_of_le hL_pos (by linarith [Real.sqrt_nonneg (1 + L_G ^ 2)])
      refine ⟨?_, ?_⟩
      · rw [jointVsCondGap_def]
        exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hsε_pos.le
          (sqrt_one_add_sq_sub_self_pos L_G).le)) hden_pos.le
      · rw [jointVsCondGap_def]
        calc
          100 * (Real.sqrt ε * (Real.sqrt (1 + L_G ^ 2) - L_G)) /
              (F + Real.sqrt (ε * (1 + L_G ^ 2)))
            ≤ 100 * (Real.sqrt ε * (1 / L_G)) / (Real.sqrt ε / 2) :=
              div_le_div₀ (mul_nonneg (by norm_num) (mul_nonneg hsε_pos.le (by positivity)))
                (by gcongr) (half_pos hsε_pos) hden_ge
          _ = 200 / L_G := by
              have hsne : Real.sqrt ε ≠ 0 := hsε_pos.ne'
              field_simp; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id)
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-! ### Diagonal inverse problem operator and Tikhonov deconvolution bound -/

/-- Diagonal continuous linear operator on $\mathbb{R}^{100}$ multiplying coordinate $k$ by
$w_k$. -/
def diagLinearCLM (w : Fin 100 → ℝ) :
    EuclideanSpace ℝ (Fin 100) →L[ℝ] EuclideanSpace ℝ (Fin 100) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin 100 ↦ w k * x k
      map_add' := fun x y ↦ by ext k; simp [mul_add]
      map_smul' := fun c x ↦ by ext k; simp; ring }
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ |w k|)
    (fun x ↦ by
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ |w k|
      have hM_nn : 0 ≤ M := le_trans (abs_nonneg (w 0))
        (Finset.le_sup' (fun k : Fin 100 ↦ |w k|) (Finset.mem_univ (0 : Fin 100)))
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg x)),
        EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      change (w k * x k) ^ 2 ≤ M ^ 2 * (x k) ^ 2
      rw [mul_pow]
      have hk2 : w k ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (w k)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (fun k : Fin 100 ↦ |w k|) (Finset.mem_univ k)) 2
      exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg (x k)))

/-- Coordinate evaluation of `OptimalTransport.diagLinearCLM`. -/
@[simp, grind =]
lemma diagLinearCLM_apply (w : Fin 100 → ℝ) (x : EuclideanSpace ℝ (Fin 100)) (k : Fin 100) :
    diagLinearCLM w x k = w k * x k := rfl

/-- Diagonal forward operator $H : \mathbb{R}^{100} \to \mathbb{R}^{100}$ defined coordinatewise
by $(Hx)_k = (1 + k)^{-p} x_k$ for $k = 0, \dots, 99$. -/
def diagOp (p : ℝ) : EuclideanSpace ℝ (Fin 100) →L[ℝ] EuclideanSpace ℝ (Fin 100) :=
  diagLinearCLM fun k ↦ (1 + (k : ℝ)) ^ (-p)

/-- Exact inverse operator $G : \mathbb{R}^{100} \to \mathbb{R}^{100}$ of
`OptimalTransport.diagOp`, defined coordinatewise by $(Gy)_k = (1 + k)^p y_k$ for
$k = 0, \dots, 99$. -/
def diagInv (p : ℝ) : EuclideanSpace ℝ (Fin 100) →L[ℝ] EuclideanSpace ℝ (Fin 100) :=
  diagLinearCLM fun k ↦ (1 + (k : ℝ)) ^ p

/-- Coordinate evaluation of `OptimalTransport.diagOp`. -/
@[simp, grind =]
lemma diagOp_apply (p : ℝ) (x : EuclideanSpace ℝ (Fin 100)) (k : Fin 100) :
    diagOp p x k = (1 + (k : ℝ)) ^ (-p) * x k := rfl

/-- Coordinate evaluation of `OptimalTransport.diagInv`. -/
@[simp, grind =]
lemma diagInv_apply (p : ℝ) (y : EuclideanSpace ℝ (Fin 100)) (k : Fin 100) :
    diagInv p y k = (1 + (k : ℝ)) ^ p * y k := rfl

/-- Left inverse identity: `OptimalTransport.diagInv p` is an exact left inverse of
`OptimalTransport.diagOp p`. -/
@[simp]
theorem diagInv_diagOp (p : ℝ) (x : EuclideanSpace ℝ (Fin 100)) :
    diagInv p (diagOp p x) = x := by
  ext k; rw [diagInv_apply, diagOp_apply, ← mul_assoc,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (k : ℝ))]; simp

/-- Right inverse identity: `OptimalTransport.diagInv p` is an exact right inverse of
`OptimalTransport.diagOp p`. -/
@[simp]
theorem diagOp_diagInv (p : ℝ) (y : EuclideanSpace ℝ (Fin 100)) :
    diagOp p (diagInv p y) = y := by
  ext k; rw [diagOp_apply, diagInv_apply, ← mul_assoc,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (k : ℝ))]; simp

/-- Exact operator norm (minimal Lipschitz constant) of `OptimalTransport.diagInv p` for
$p \ge 0$: $\|G\|_{\mathrm{op}} = 100^p$. -/
theorem norm_diagInv {p : ℝ} (hp : 0 ≤ p) :
    ‖diagInv p‖ = (100 : ℝ) ^ p := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg y)),
      EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [diagInv_apply, mul_pow]
    have hk_le : 1 + (k : ℝ) ≤ 100 := by
      have hk_nat : (k : ℕ) + 1 ≤ 100 := k.isLt
      exact_mod_cast (by linarith : (1 : ℕ) + k ≤ 100)
    have hsq_le : ((1 + (k : ℝ)) ^ p) ^ 2 ≤ ((100 : ℝ) ^ p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) hk_le hp) 2
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (y k))
  · let e : EuclideanSpace ℝ (Fin 100) := EuclideanSpace.single (99 : Fin 100) (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e]
      rw [← Real.sqrt_sq (norm_nonneg e), hsq, Real.sqrt_one]
    have himg_sq : ‖diagInv p e‖ ^ 2 = ((100 : ℝ) ^ p) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ k : Fin 100, (diagInv p e k) ^ 2 =
          if k = (99 : Fin 100) then ((100 : ℝ) ^ p) ^ 2 else 0 := fun k ↦ by
        rw [diagInv_apply]
        by_cases hk : k = 99
        · subst hk; simp only [e, ↓reduceIte, PiLp.single_eq_same, mul_one]; norm_num
        · simp [e, hk]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have himg_norm : ‖diagInv p e‖ = (100 : ℝ) ^ p := by
      rw [← Real.sqrt_sq (norm_nonneg _), himg_sq, Real.sqrt_sq (by positivity)]
    have hle := (diagInv p).le_opNorm e
    rwa [he_norm, mul_one, himg_norm] at hle

/-- Global Lipschitz bound `LipschitzWith` for `OptimalTransport.diagInv p` with constant $100^p$
when $p \ge 0$. -/
theorem lipschitzWith_diagInv {p : ℝ} (hp : 0 ≤ p) :
    LipschitzWith ⟨(100 : ℝ) ^ p, by positivity⟩ (diagInv p) := by
  have hnn : ‖diagInv p‖₊ = ⟨(100 : ℝ) ^ p, by positivity⟩ :=
    Subtype.ext (by simp [norm_diagInv hp])
  simpa only [hnn] using (diagInv p).lipschitzWith

/-- Minimality of the Lipschitz constant $100^p$ for `OptimalTransport.diagInv p` ($p \ge 0$). -/
theorem le_lipschitz_diagInv {p : ℝ} (hp : 0 ≤ p) {L : ℝ}
    (hL : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 100), ‖diagInv p y₁ - diagInv p y₂‖ ≤ L * ‖y₁ - y₂‖) :
    (100 : ℝ) ^ p ≤ L := by
  have hle : ‖diagInv p‖ ≤ L := by
    refine ContinuousLinearMap.opNorm_le_bound _ ?_ (fun y ↦ ?_)
    · have h1 := hL (EuclideanSpace.single (99 : Fin 100) 1) 0
      simp only [sub_zero, map_zero] at h1
      have hpos : 0 < ‖EuclideanSpace.single (99 : Fin 100) (1 : ℝ)‖ := by
        rw [norm_pos_iff]; intro heq
        have h99 := congrArg (fun v : EuclideanSpace ℝ (Fin 100) ↦ v 99) heq; simp at h99
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hpos
    · simpa only [sub_zero, map_zero] using hL y 0
  rwa [norm_diagInv hp] at hle

/-- Tikhonov Fourier deconvolution multiplier bound on $\mathbb{R}$: for $\alpha > 0$ and
$z \in \mathbb{R}$, $|z| / (z^2 + \alpha) \le 1 / (2\sqrt{\alpha})$. -/
theorem tikhonovMultiplier_le {α : ℝ} (hα : 0 < α) (z : ℝ) :
    |z| / (z ^ 2 + α) ≤ 1 / (2 * Real.sqrt α) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 ≤ (|z| - Real.sqrt α) ^ 2 := sq_nonneg _
  have hsq_a : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  nlinarith [sq_abs z]

/-- Exact attainment of the Tikhonov deconvolution bound at $z = \sqrt{\alpha}$ for
$\alpha > 0$. -/
theorem tikhonovMultiplier_at_sqrt {α : ℝ} (hα : 0 < α) :
    |Real.sqrt α| / ((Real.sqrt α) ^ 2 + α) = 1 / (2 * Real.sqrt α) := by
  rw [abs_of_nonneg (Real.sqrt_nonneg α), Real.sq_sqrt hα.le]
  have hsq : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  field_simp; rw [Real.sq_sqrt hα.le]; ring

/-- Complex Fourier-multiplier form of the Tikhonov deconvolution bound: for $\alpha > 0$ and
$w \in \mathbb{C}$, $\|w / (\|w\|^2 + \alpha)\| \le 1 / (2\sqrt{\alpha})$. -/
theorem tikhonovMultiplier_complex_norm_le {α : ℝ} (hα : 0 < α) (w : ℂ) :
    ‖w / ((‖w‖ ^ 2 + α : ℝ) : ℂ)‖ ≤ 1 / (2 * Real.sqrt α) := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simpa only [abs_of_nonneg (norm_nonneg w)] using tikhonovMultiplier_le hα ‖w‖

end ComparisonOfBounds

end OptimalTransport

end Papers.arxiv_2606_30230
