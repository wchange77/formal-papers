module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02206.ProblemEquivalences
public import PaperLib.Probability.Distributions.UniformSimulation

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Randomization Reduction for RA-DPO (Appendices A.1, A.4, A.5)

This module formalizes the two randomization-reduction results of Appendix A of Zheng and Jin
(2026), *"Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and Conformal
Prediction"* (`arXiv:2607.02206v1`):

* **Two-seed to single-seed reduction (Theorem A.1)**: the two-seed randomized
  program `RA-DPO-Rand-2` (allowing separate exogenous uniform seeds
  $\Xi_1, \Xi_2 \sim \mathrm{Unif}(0, 1)$ with arbitrary coupling $(\Xi_1, \Xi_2) \perp (X, Y)$)
  has the same optimal value as the single-seed program `RA-DPO-Rand`, with
  bidirectional optimal-solution transfer via universal Borel simulation on $[0, 1]^2$.
* **Level-set non-randomization of optimal policies (Proposition A.2)**: for any
  feasible or optimal solution $(\nu, \pi)$ of `RA-DPO-Rand`, replacing $\pi$ by
  the deterministic conditional exceedance probability maximizer
  $\tilde{\pi}(x, \xi) = a^*(x, \nu(x, \xi))$ yields a feasible or optimal solution
  $(\nu, \tilde{\pi})$ that depends on the seed $\xi$ only through $\nu(x, \xi)$.

## Main declarations

* `Papers.arxiv_2607_02206.universal_simulation`: Lemma B.1,
  universal Borel simulation of any probability law on `[0, 1]^2` from a single uniform seed.
* `Papers.arxiv_2607_02206.IsFeasibleRADPOTwoSeed`,
  `Papers.arxiv_2607_02206.optRADPOTwoSeed`,
  `Papers.arxiv_2607_02206.IsOptimalRADPOTwoSeed`: feasibility, `EReal` optimal value, and
  optimality predicate for `RA-DPO-Rand-2`.
* `Papers.arxiv_2607_02206.exists_feasibleRADPORand_of_twoSeed`,
  `Papers.arxiv_2607_02206.exists_feasibleRADPORand_of_RADPOTwoSeed`,
  `Papers.arxiv_2607_02206.feasibleRADPOTwoSeed_of_RADPORand`: bidirectional feasibility and
  objective-preserving realization transfer.
* `Papers.arxiv_2607_02206.optRADPOTwoSeed_eq_optRADPORand`,
  `Papers.arxiv_2607_02206.exists_optimalRADPORand_of_optimalRADPOTwoSeed`,
  `Papers.arxiv_2607_02206.optimalRADPOTwoSeed_of_optimalRADPORand`: Theorem
  A.1.
* `Papers.arxiv_2607_02206.condUtilGeProb`, `Papers.arxiv_2607_02206.condOptAction`,
  `Papers.arxiv_2607_02206.measurable_condUtilGeProb`,
  `Papers.arxiv_2607_02206.measurable_condOptAction`: conditional exceedance probability
  $p(x, a, t) = \mathbb{P}(u(a, Y(a)) \ge t \mid X = x)$ and measurable deterministic argmax
  selector $a^*(x, t)$.
* `Papers.arxiv_2607_02206.exists_levelSetInvariant_feasibleRADPORand`,
  `Papers.arxiv_2607_02206.exists_levelSetInvariant_optimalRADPORand`: Proposition
  A.2.

## Source correspondence

* `06_appendix.tex`:
  - Lemma B.1 (`06_appendix.tex:855-860`): `universal_simulation`.
  - Eq. (RA-DPO-Rand-2) (`06_appendix.tex:19-27`): `IsFeasibleRADPOTwoSeed`,
    `optRADPOTwoSeed`, `IsOptimalRADPOTwoSeed`.
  - Theorem A.1 (`06_appendix.tex:47-50`, proof `06_appendix.tex:853-927`):
    `exists_feasibleRADPORand_of_twoSeed`, `exists_feasibleRADPORand_of_RADPOTwoSeed`,
    `feasibleRADPOTwoSeed_of_RADPORand`, `optRADPOTwoSeed_eq_optRADPORand`,
    `exists_optimalRADPORand_of_optimalRADPOTwoSeed`, `optimalRADPOTwoSeed_of_optimalRADPORand`.
  - Proposition A.2 (`06_appendix.tex:55-63`, proof
    `06_appendix.tex:928-1004`): `condUtilGeProb`, `condOptAction`,
    `exists_levelSetInvariant_feasibleRADPORand`, `exists_levelSetInvariant_optimalRADPORand`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02206

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators unitInterval

section TwoSeedEquivalence

universe u v

/-- **Lemma B.1** (`06_appendix.tex:855-860`):
for any Borel probability measure `μ` on `[0, 1]^2` (`unitInterval × unitInterval`), there exists
a Borel measurable map `T : unitInterval → unitInterval × unitInterval` (depending only on `μ`)
such that whenever `Ξ` is standard uniform on `[0, 1]`, `T ∘ Ξ` has law `μ`, and whenever `Ξ` is
independent of a random element `Z`, `T ∘ Ξ` is also independent of `Z`. -/
theorem universal_simulation (μ : Measure (unitInterval × unitInterval))
    [IsProbabilityMeasure μ] :
    ∃ T : unitInterval → unitInterval × unitInterval,
      Measurable T ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {Ξ : Ω → unitInterval},
        HasLaw Ξ (volume : Measure unitInterval) P → HasLaw (T ∘ Ξ) μ P) ∧
      (∀ {Ω : Type u} {β : Type v} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
        {Ξ : Ω → unitInterval} {Z : Ω → β},
        IndepFun Ξ Z P → IndepFun (T ∘ Ξ) Z P) :=
  ⟨borelSimulator μ, measurable_borelSimulator μ,
    fun hΞ ↦ hasLaw_borelSimulator μ hΞ,
    fun hIndep ↦ indepFun_borelSimulator μ hIndep⟩

variable {Ω Ω₂ 𝒳 𝒜 𝒴 : Type*}

/-- Feasibility predicate for two-seed randomized `RA-DPO` (Eq. (RA-DPO-Rand-2)). -/
@[nolint defsWithUnderscore]
def IsFeasibleRADPOTwoSeed [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (Ξ₁ Ξ₂ : Ω → unitInterval)
    (π : 𝒳 → unitInterval → 𝒜) (ν : 𝒳 → unitInterval → ℝ) : Prop :=
  HasLaw Ξ₁ volume P ∧ HasLaw Ξ₂ volume P ∧
    IndepFun (fun ω ↦ (Ξ₁ ω, Ξ₂ ω)) (fun ω ↦ (X ω, Y ω)) P ∧
    Measurable (Function.uncurry π) ∧ Measurable (Function.uncurry ν) ∧
    (∀ x ξ, ν x ξ ≤ u_max) ∧ Integrable (fun ω ↦ ν (X ω) (Ξ₁ ω)) P ∧
    ENNReal.ofReal (1 - α) ≤
      P {ω | ν (X ω) (Ξ₁ ω) ≤ u (π (X ω) (Ξ₂ ω)) (Y ω (π (X ω) (Ξ₂ ω)))}

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsFeasibleRADPOTwoSeed`. -/
theorem isFeasibleRADPOTwoSeed_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (Ξ₁ Ξ₂ : Ω → unitInterval)
    (π : 𝒳 → unitInterval → 𝒜) (ν : 𝒳 → unitInterval → ℝ) :
    IsFeasibleRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π ν ↔
      HasLaw Ξ₁ volume P ∧ HasLaw Ξ₂ volume P ∧
        IndepFun (fun ω ↦ (Ξ₁ ω, Ξ₂ ω)) (fun ω ↦ (X ω, Y ω)) P ∧
        Measurable (Function.uncurry π) ∧ Measurable (Function.uncurry ν) ∧
        (∀ x ξ, ν x ξ ≤ u_max) ∧ Integrable (fun ω ↦ ν (X ω) (Ξ₁ ω)) P ∧
        ENNReal.ofReal (1 - α) ≤
          P {ω | ν (X ω) (Ξ₁ ω) ≤ u (π (X ω) (Ξ₂ ω)) (Y ω (π (X ω) (Ξ₂ ω)))} := by
  rfl

/-- Optimal value of two-seed `RA-DPO-Rand-2` in `EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def optRADPOTwoSeed [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) : EReal :=
  sSup {v : EReal | ∃ Ξ₁ Ξ₂ π ν, IsFeasibleRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π ν ∧
    v = ((∫ ω, ν (X ω) (Ξ₁ ω) ∂P : ℝ) : EReal)}

/-- Definitional equality for `Papers.arxiv_2607_02206.optRADPOTwoSeed`. -/
theorem optRADPOTwoSeed_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) :
    optRADPOTwoSeed u u_max X Y P α =
      sSup {v : EReal | ∃ Ξ₁ Ξ₂ π ν, IsFeasibleRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π ν ∧
        v = ((∫ ω, ν (X ω) (Ξ₁ ω) ∂P : ℝ) : EReal)} := by
  rfl

/-- Any feasible `(Ξ₁, Ξ₂, π, ν)` for two-seed `RA-DPO-Rand-2` has objective at most
`optRADPOTwoSeed`. -/
theorem le_optRADPOTwoSeed_of_feasible [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    {P : Measure Ω} {α : ℝ} {Ξ₁ Ξ₂ : Ω → unitInterval}
    {π : 𝒳 → unitInterval → 𝒜} {ν : 𝒳 → unitInterval → ℝ}
    (h : IsFeasibleRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π ν) :
    ((∫ ω, ν (X ω) (Ξ₁ ω) ∂P : ℝ) : EReal) ≤ optRADPOTwoSeed u u_max X Y P α :=
  le_sSup ⟨Ξ₁, Ξ₂, π, ν, h, rfl⟩

/-- Optimality predicate for two-seed `RA-DPO-Rand-2`. -/
@[nolint defsWithUnderscore]
def IsOptimalRADPOTwoSeed [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (Ξ₁ Ξ₂ : Ω → unitInterval)
    (π : 𝒳 → unitInterval → 𝒜) (ν : 𝒳 → unitInterval → ℝ) : Prop :=
  IsFeasibleRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π ν ∧
    ((∫ ω, ν (X ω) (Ξ₁ ω) ∂P : ℝ) : EReal) = optRADPOTwoSeed u u_max X Y P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsOptimalRADPOTwoSeed`. -/
theorem isOptimalRADPOTwoSeed_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (Ξ₁ Ξ₂ : Ω → unitInterval)
    (π : 𝒳 → unitInterval → 𝒜) (ν : 𝒳 → unitInterval → ℝ) :
    IsOptimalRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π ν ↔
      IsFeasibleRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π ν ∧
        ((∫ ω, ν (X ω) (Ξ₁ ω) ∂P : ℝ) : EReal) = optRADPOTwoSeed u u_max X Y P α := by
  rfl

/-- Step 1 of Theorem A.1 (cross-space realization transfer): from any
two-seed feasible realization `(Ξ₁, Ξ₂, π₂, ν₂)` on `(Ω₂, P₂)` whose data `(X₂, Y₂)` share the
law of `(X, Y)` on `(Ω, P)`, universal Borel simulation on `[0, 1]^2` constructs a single-seed
feasible realization `(π₁, ν₁)` on `(Ω, P, Ξ)` with identical expected utility. -/
theorem exists_feasibleRADPORand_of_twoSeed [MeasurableSpace Ω] [MeasurableSpace Ω₂]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Finite 𝒜]
    [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_max : ℝ}
    {P : Measure Ω} {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴}
    (hY : ∀ a, Measurable fun ω ↦ Y ω a) {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {P₂ : Measure Ω₂} {X₂ : Ω₂ → 𝒳}
    {Y₂ : Ω₂ → 𝒜 → 𝒴}
    (hXY_law : HasLaw (fun ω ↦ (X₂ ω, Y₂ ω)) (P.map fun ω ↦ (X ω, Y ω)) P₂)
    {α : ℝ} {Ξ₁ Ξ₂ : Ω₂ → unitInterval} {π₂ : 𝒳 → unitInterval → 𝒜}
    {ν₂ : 𝒳 → unitInterval → ℝ}
    (hfeas : IsFeasibleRADPOTwoSeed u u_max X₂ Y₂ P₂ α Ξ₁ Ξ₂ π₂ ν₂) :
    ∃ (π₁ : 𝒳 → unitInterval → 𝒜) (ν₁ : 𝒳 → unitInterval → ℝ),
      IsFeasibleRADPORand u u_max X Y Ξ P α π₁ ν₁ ∧
        (∫ ω, ν₁ (X ω) (Ξ ω) ∂P) = ∫ ω, ν₂ (X₂ ω) (Ξ₁ ω) ∂P₂ := by
  rw [isFeasibleRADPOTwoSeed_def] at hfeas
  obtain ⟨hΞ₁_law, hΞ₂_law, h_indep₂, hπ₂, hν₂, hν₂_le, hν₂_int, hcov₂⟩ := hfeas
  have : IsProbabilityMeasure P := hΞ_law.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hΞ₁_law.isProbabilityMeasure
  have hY_meas : Measurable Y := measurable_pi_iff.mpr hY
  have hXY_meas : Measurable fun ω ↦ (X ω, Y ω) := hX.prodMk hY_meas
  have hΞ₁₂_ae : AEMeasurable (fun ω ↦ (Ξ₁ ω, Ξ₂ ω)) P₂ :=
    hΞ₁_law.aemeasurable.prodMk hΞ₂_law.aemeasurable
  let μ : Measure (unitInterval × unitInterval) := P₂.map fun ω ↦ (Ξ₁ ω, Ξ₂ ω)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hΞ₁₂_ae).mpr ‹_›
  obtain ⟨T₁, T₂, hT₁, hT₂, hT_law, hT_indep⟩ :=
    exists_pair_unitInterval_hasLaw_indepFun μ hΞ_law hΞ_indep
  let π₁ : 𝒳 → unitInterval → 𝒜 := fun x ξ ↦ π₂ x (T₂ ξ)
  let ν₁ : 𝒳 → unitInterval → ℝ := fun x ξ ↦ ν₂ x (T₁ ξ)
  have hπ₁_meas : Measurable (Function.uncurry π₁) :=
    hπ₂.comp (measurable_fst.prodMk (hT₂.comp measurable_snd))
  have hν₁_meas : Measurable (Function.uncurry ν₁) :=
    hν₂.comp (measurable_fst.prodMk (hT₁.comp measurable_snd))
  let f₁ : Ω → (𝒳 × (𝒜 → 𝒴)) × (unitInterval × unitInterval) :=
    fun ω ↦ ((X ω, Y ω), (T₁ (Ξ ω), T₂ (Ξ ω)))
  let f₂ : Ω₂ → (𝒳 × (𝒜 → 𝒴)) × (unitInterval × unitInterval) :=
    fun ω ↦ ((X₂ ω, Y₂ ω), (Ξ₁ ω, Ξ₂ ω))
  have hf₁_ae : AEMeasurable f₁ P := hXY_meas.aemeasurable.prodMk hT_law.aemeasurable
  have hf₂_ae : AEMeasurable f₂ P₂ := hXY_law.aemeasurable.prodMk hΞ₁₂_ae
  have h_map_eq : P.map f₁ = P₂.map f₂ := by
    have h1 : P.map f₁ = (P.map fun ω ↦ (X ω, Y ω)).prod μ := by
      rw [hT_indep.symm.map_prod_eq_prod_map_map hXY_meas.aemeasurable hT_law.aemeasurable,
        hT_law.map_eq]
    have h2 : P₂.map f₂ = (P.map fun ω ↦ (X ω, Y ω)).prod μ := by
      rw [h_indep₂.symm.map_prod_eq_prod_map_map hXY_law.aemeasurable hΞ₁₂_ae,
        hXY_law.map_eq]
    exact h1.trans h2.symm
  let g : (𝒳 × (𝒜 → 𝒴)) × (unitInterval × unitInterval) → ℝ := fun q ↦ ν₂ q.1.1 q.2.1
  have hg_meas : Measurable g :=
    hν₂.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hg_int₂ : Integrable g (P₂.map f₂) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hf₂_ae).mpr hν₂_int
  have hg_int₁ : Integrable g (P.map f₁) := h_map_eq ▸ hg_int₂
  have hν₁_int : Integrable (fun ω ↦ ν₁ (X ω) (Ξ ω)) P :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hf₁_ae).mp hg_int₁
  have hint_eq : (∫ ω, ν₁ (X ω) (Ξ ω) ∂P) = ∫ ω, ν₂ (X₂ ω) (Ξ₁ ω) ∂P₂ := by
    calc (∫ ω, ν₁ (X ω) (Ξ ω) ∂P)
        = ∫ q, g q ∂(P.map f₁) :=
            (integral_map hf₁_ae hg_meas.aestronglyMeasurable).symm
      _ = ∫ q, g q ∂(P₂.map f₂) := by rw [h_map_eq]
      _ = ∫ ω, ν₂ (X₂ ω) (Ξ₁ ω) ∂P₂ :=
            integral_map hf₂_ae hg_meas.aestronglyMeasurable
  let E : Set ((𝒳 × (𝒜 → 𝒴)) × (unitInterval × unitInterval)) :=
    {q | ν₂ q.1.1 q.2.1 ≤ u (π₂ q.1.1 q.2.2) (q.1.2 (π₂ q.1.1 q.2.2))}
  have hE_meas : MeasurableSet E := by
    have h_act_meas : Measurable
        (fun q : (𝒳 × (𝒜 → 𝒴)) × (unitInterval × unitInterval) ↦ π₂ q.1.1 q.2.2) :=
      hπ₂.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have h_util_meas : Measurable
        (fun q : (𝒳 × (𝒜 → 𝒴)) × (unitInterval × unitInterval) ↦
          u (π₂ q.1.1 q.2.2) (q.1.2 (π₂ q.1.1 q.2.2))) :=
      measurable_realizedUtility hu
        (fun a ↦ (measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)) h_act_meas
    exact measurableSet_le hg_meas h_util_meas
  have hcov₁ : ENNReal.ofReal (1 - α) ≤
      P {ω | ν₁ (X ω) (Ξ ω) ≤ u (π₁ (X ω) (Ξ ω)) (Y ω (π₁ (X ω) (Ξ ω)))} := by
    have h_prob_eq :
        P {ω | ν₁ (X ω) (Ξ ω) ≤ u (π₁ (X ω) (Ξ ω)) (Y ω (π₁ (X ω) (Ξ ω)))} =
          P₂ {ω | ν₂ (X₂ ω) (Ξ₁ ω) ≤ u (π₂ (X₂ ω) (Ξ₂ ω)) (Y₂ ω (π₂ (X₂ ω) (Ξ₂ ω)))} := by
      calc P {ω | ν₁ (X ω) (Ξ ω) ≤ u (π₁ (X ω) (Ξ ω)) (Y ω (π₁ (X ω) (Ξ ω)))}
          = P (f₁ ⁻¹' E) := rfl
        _ = (P.map f₁) E := (Measure.map_apply_of_aemeasurable hf₁_ae hE_meas).symm
        _ = (P₂.map f₂) E := by rw [h_map_eq]
        _ = P₂ (f₂ ⁻¹' E) := Measure.map_apply_of_aemeasurable hf₂_ae hE_meas
        _ = P₂ {ω | ν₂ (X₂ ω) (Ξ₁ ω) ≤ u (π₂ (X₂ ω) (Ξ₂ ω)) (Y₂ ω (π₂ (X₂ ω) (Ξ₂ ω)))} := rfl
    rw [h_prob_eq]
    exact hcov₂
  refine ⟨π₁, ν₁, ?_, hint_eq⟩
  rw [isFeasibleRADPORand_def]
  exact ⟨hπ₁_meas, hν₁_meas, fun x ξ ↦ hν₂_le x (T₁ ξ), hν₁_int, hcov₁⟩

/-- Step 1 of Theorem A.1 specialized to a single probability space `(Ω, P)`. -/
theorem exists_feasibleRADPORand_of_RADPOTwoSeed [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Finite 𝒜] [MeasurableSpace 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_max : ℝ} {P : Measure Ω}
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {Ξ₁ Ξ₂ : Ω → unitInterval} {π₂ : 𝒳 → unitInterval → 𝒜} {ν₂ : 𝒳 → unitInterval → ℝ}
    (hfeas : IsFeasibleRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π₂ ν₂) :
    ∃ (π₁ : 𝒳 → unitInterval → 𝒜) (ν₁ : 𝒳 → unitInterval → ℝ),
      IsFeasibleRADPORand u u_max X Y Ξ P α π₁ ν₁ ∧
        (∫ ω, ν₁ (X ω) (Ξ ω) ∂P) = ∫ ω, ν₂ (X ω) (Ξ₁ ω) ∂P := by
  have hXY_meas : Measurable fun ω ↦ (X ω, Y ω) := hX.prodMk (measurable_pi_iff.mpr hY)
  have hXY_law : HasLaw (fun ω ↦ (X ω, Y ω)) (P.map fun ω ↦ (X ω, Y ω)) P :=
    ⟨hXY_meas.aemeasurable, rfl⟩
  exact exists_feasibleRADPORand_of_twoSeed hu hX hY hΞ_law hΞ_indep hXY_law hfeas

/-- Step 2 of Theorem A.1: any feasible single-seed realization `(π₁, ν₁)`
with seed `Ξ` embeds into the two-seed program via the diagonal coupling `Ξ₁ = Ξ₂ = Ξ`. -/
theorem feasibleRADPOTwoSeed_of_RADPORand [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ}
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {P : Measure Ω} {Ξ : Ω → unitInterval}
    (hΞ_law : HasLaw Ξ volume P) (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {π₁ : 𝒳 → unitInterval → 𝒜} {ν₁ : 𝒳 → unitInterval → ℝ}
    (hfeas : IsFeasibleRADPORand u u_max X Y Ξ P α π₁ ν₁) :
    IsFeasibleRADPOTwoSeed u u_max X Y P α Ξ Ξ π₁ ν₁ := by
  rw [isFeasibleRADPORand_def] at hfeas
  obtain ⟨hπ₁, hν₁, hν₁_le, hν₁_int, hcov₁⟩ := hfeas
  rw [isFeasibleRADPOTwoSeed_def]
  have h_diag_indep : IndepFun (fun ω ↦ (Ξ ω, Ξ ω)) (fun ω ↦ (X ω, Y ω)) P := by
    simpa [Function.comp_def] using
      hΞ_indep.comp (measurable_id.prodMk measurable_id) measurable_id
  exact ⟨hΞ_law, hΞ_law, h_diag_indep, hπ₁, hν₁, hν₁_le, hν₁_int, hcov₁⟩

/-- **Theorem A.1** (objective equality): two-seed `RA-DPO-Rand-2` and
single-seed `RA-DPO-Rand` attain the exact same optimal value in `EReal`. -/
theorem optRADPOTwoSeed_eq_optRADPORand [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Finite 𝒜] [MeasurableSpace 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) (u_max : ℝ) {P : Measure Ω}
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) (α : ℝ) :
    optRADPOTwoSeed u u_max X Y P α = optRADPORand u u_max X Y Ξ P α := by
  refine le_antisymm ?_ ?_
  · rw [optRADPOTwoSeed_def]
    refine sSup_le ?_
    rintro _ ⟨Ξ₁, Ξ₂, π₂, ν₂, hfeas, rfl⟩
    obtain ⟨π₁, ν₁, hfeas₁, hint_eq⟩ :=
      exists_feasibleRADPORand_of_RADPOTwoSeed hu hX hY hΞ_law hΞ_indep hfeas
    rw [← hint_eq]
    exact le_optRADPORand_of_feasible hfeas₁
  · rw [optRADPORand_def]
    refine sSup_le ?_
    rintro _ ⟨π₁, ν₁, hfeas, rfl⟩
    exact le_optRADPOTwoSeed_of_feasible
      (feasibleRADPOTwoSeed_of_RADPORand hΞ_law hΞ_indep hfeas)

/-- **Theorem A.1** (two-seed to single-seed optimal-realization transfer):
from any optimal realization `(Ξ₁, Ξ₂, π₂, ν₂)` of `RA-DPO-Rand-2`, there exists an optimal
realization `(π₁, ν₁)` of `RA-DPO-Rand` with seed `Ξ` achieving the same expected utility. -/
theorem exists_optimalRADPORand_of_optimalRADPOTwoSeed [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Finite 𝒜] [MeasurableSpace 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_max : ℝ} {P : Measure Ω}
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {Ξ₁ Ξ₂ : Ω → unitInterval} {π₂ : 𝒳 → unitInterval → 𝒜} {ν₂ : 𝒳 → unitInterval → ℝ}
    (hopt : IsOptimalRADPOTwoSeed u u_max X Y P α Ξ₁ Ξ₂ π₂ ν₂) :
    ∃ (π₁ : 𝒳 → unitInterval → 𝒜) (ν₁ : 𝒳 → unitInterval → ℝ),
      IsOptimalRADPORand u u_max X Y Ξ P α π₁ ν₁ ∧
        (∫ ω, ν₁ (X ω) (Ξ ω) ∂P) = ∫ ω, ν₂ (X ω) (Ξ₁ ω) ∂P := by
  rw [isOptimalRADPOTwoSeed_def] at hopt
  obtain ⟨π₁, ν₁, hfeas₁, hint_eq⟩ :=
    exists_feasibleRADPORand_of_RADPOTwoSeed hu hX hY hΞ_law hΞ_indep hopt.1
  refine ⟨π₁, ν₁, (isOptimalRADPORand_def u u_max X Y Ξ P α π₁ ν₁).mpr ⟨hfeas₁, ?_⟩, hint_eq⟩
  rw [hint_eq, hopt.2, optRADPOTwoSeed_eq_optRADPORand hu u_max hX hY hΞ_law hΞ_indep α]

/-- **Theorem A.1** (single-seed to two-seed optimal-realization transfer):
any optimal realization `(π₁, ν₁)` of `RA-DPO-Rand` with seed `Ξ` induces an optimal
realization `(Ξ, Ξ, π₁, ν₁)` of `RA-DPO-Rand-2` with the exact same objective. -/
theorem optimalRADPOTwoSeed_of_optimalRADPORand [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Finite 𝒜] [MeasurableSpace 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_max : ℝ} {P : Measure Ω}
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {π₁ : 𝒳 → unitInterval → 𝒜} {ν₁ : 𝒳 → unitInterval → ℝ}
    (hopt : IsOptimalRADPORand u u_max X Y Ξ P α π₁ ν₁) :
    IsOptimalRADPOTwoSeed u u_max X Y P α Ξ Ξ π₁ ν₁ := by
  rw [isOptimalRADPORand_def] at hopt
  rw [isOptimalRADPOTwoSeed_def]
  exact ⟨feasibleRADPOTwoSeed_of_RADPORand hΞ_law hΞ_indep hopt.1,
    hopt.2.trans (optRADPOTwoSeed_eq_optRADPORand hu u_max hX hY hΞ_law hΞ_indep α).symm⟩

end TwoSeedEquivalence

section LevelSetReduction

variable {Ω 𝒳 𝒜 𝒴 : Type*}

/-- Conditional exceedance probability $p(x, a, t) := \kappa(x)(\{y \mid t \le u(a, y(a))\})$
for a Markov kernel $\kappa : \mathcal{X} \rightsquigarrow (\mathcal{A} \to \mathcal{Y})$. -/
@[nolint defsWithUnderscore]
noncomputable def condUtilGeProb [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (u : 𝒜 → 𝒴 → ℝ) (κ : Kernel 𝒳 (𝒜 → 𝒴)) (x : 𝒳) (a : 𝒜) (t : ℝ) : ℝ :=
  (κ x {y : 𝒜 → 𝒴 | t ≤ u a (y a)}).toReal

/-- Definitional equality for `Papers.arxiv_2607_02206.condUtilGeProb`. -/
theorem condUtilGeProb_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (u : 𝒜 → 𝒴 → ℝ) (κ : Kernel 𝒳 (𝒜 → 𝒴)) (x : 𝒳) (a : 𝒜) (t : ℝ) :
    condUtilGeProb u κ x a t = (κ x {y : 𝒜 → 𝒴 | t ≤ u a (y a)}).toReal := by
  rfl

/-- Deterministic threshold-indexed action selector
$a^*(x, t) \in \arg\max_{a \in \mathcal{A}} p(x, a, t)$ using canonical smallest-index
tie-breaking `finiteArgmax`. -/
@[nolint defsWithUnderscore]
noncomputable def condOptAction [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (κ : Kernel 𝒳 (𝒜 → 𝒴)) (x : 𝒳) (t : ℝ) : 𝒜 :=
  finiteArgmax fun a ↦ condUtilGeProb u κ x a t

/-- Definitional equality for `Papers.arxiv_2607_02206.condOptAction`. -/
theorem condOptAction_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (κ : Kernel 𝒳 (𝒜 → 𝒴)) (x : 𝒳) (t : ℝ) :
    condOptAction u κ x t = finiteArgmax fun a ↦ condUtilGeProb u κ x a t := by
  rfl

/-- `condOptAction u κ x t` maximizes `condUtilGeProb u κ x · t` over all `a : 𝒜`. -/
theorem condUtilGeProb_le_condOptAction [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (κ : Kernel 𝒳 (𝒜 → 𝒴))
    (x : 𝒳) (a : 𝒜) (t : ℝ) :
    condUtilGeProb u κ x a t ≤ condUtilGeProb u κ x (condOptAction u κ x t) t := by
  rw [condOptAction_def]
  exact le_apply_finiteArgmax (fun a' ↦ condUtilGeProb u κ x a' t) a

/-- Joint measurability of `(x, t) ↦ condUtilGeProb u κ x a t` for any s-finite kernel `κ`. -/
theorem measurable_condUtilGeProb [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsSFiniteKernel κ] (a : 𝒜) :
    Measurable fun p : 𝒳 × ℝ ↦ condUtilGeProb u κ p.1 a p.2 := by
  let κ' : Kernel (𝒳 × ℝ) (𝒜 → 𝒴) := κ.comap Prod.fst measurable_fst
  let E : Set ((𝒳 × ℝ) × (𝒜 → 𝒴)) := {q | q.1.2 ≤ u a (q.2 a)}
  have hE : MeasurableSet E := measurableSet_le
    (measurable_snd.comp measurable_fst)
    ((hu a).comp ((measurable_pi_apply a).comp measurable_snd))
  have h_meas_enn : Measurable fun p : 𝒳 × ℝ ↦ κ p.1 {y : 𝒜 → 𝒴 | p.2 ≤ u a (y a)} := by
    have h_eq : (fun p : 𝒳 × ℝ ↦ κ p.1 {y : 𝒜 → 𝒴 | p.2 ≤ u a (y a)}) =
        fun p : 𝒳 × ℝ ↦ κ' p (Prod.mk p ⁻¹' E) := by
      ext p
      dsimp only [κ', E]
      rw [Kernel.comap_apply]
      rfl
    rw [h_eq]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ') hE
  exact ENNReal.measurable_toReal.comp h_meas_enn

/-- Joint measurability of `(x, t) ↦ condOptAction u κ x t` for any s-finite kernel `κ`. -/
theorem measurable_condOptAction [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsSFiniteKernel κ] :
    Measurable (Function.uncurry (condOptAction u κ)) := by
  have h_eq : Function.uncurry (condOptAction u κ) =
      fun p : 𝒳 × ℝ ↦ finiteArgmax fun a ↦ condUtilGeProb u κ p.1 a p.2 := rfl
  rw [h_eq]
  exact measurable_finiteArgmax fun a ↦ measurable_condUtilGeProb hu κ a

private lemma measure_event_eq_lintegral_condDistrib_rand [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Finite 𝒜] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴}
    (hY : ∀ a, Measurable fun ω ↦ Y ω a) {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P)
    {E : Set ((𝒳 × unitInterval) × (𝒜 → 𝒴))} (hE : MeasurableSet E) :
    P {ω | ((X ω, Ξ ω), Y ω) ∈ E} =
      ∫⁻ ω, condDistrib Y X P (X ω) (Prod.mk (X ω, Ξ ω) ⁻¹' E) ∂P := by
  let κ : Kernel 𝒳 (𝒜 → 𝒴) := condDistrib Y X P
  let κ' : Kernel (𝒳 × unitInterval) (𝒜 → 𝒴) := κ.comap Prod.fst measurable_fst
  have hY_meas : Measurable Y := measurable_pi_iff.mpr hY
  have hXY_meas : Measurable fun ω ↦ (X ω, Y ω) := hX.prodMk hY_meas
  have hXΞ_ae : AEMeasurable (fun ω ↦ (X ω, Ξ ω)) P :=
    hX.aemeasurable.prodMk hΞ_law.aemeasurable
  have hX_indep_Ξ : IndepFun X Ξ P := by
    simpa [Function.comp_def] using hΞ_indep.symm.comp measurable_fst measurable_id
  have h_map_XΞ : P.map (fun ω ↦ (X ω, Ξ ω)) = (P.map X).prod volume := by
    rw [hX_indep_Ξ.map_prod_eq_prod_map_map hX.aemeasurable hΞ_law.aemeasurable, hΞ_law.map_eq]
  have h_meas_fn : Measurable fun p : 𝒳 × unitInterval ↦ κ p.1 (Prod.mk p ⁻¹' E) := by
    have h_eq : (fun p : 𝒳 × unitInterval ↦ κ p.1 (Prod.mk p ⁻¹' E)) =
        fun p ↦ κ' p (Prod.mk p ⁻¹' E) := by
      ext p
      dsimp only [κ']
      rw [Kernel.comap_apply]
    rw [h_eq]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ') hE
  let f_swap : (𝒳 × (𝒜 → 𝒴)) × unitInterval → (𝒳 × unitInterval) × (𝒜 → 𝒴) :=
    fun q ↦ ((q.1.1, q.2), q.1.2)
  have hf_swap : Measurable f_swap :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have h_map_prod : P.map (fun ω ↦ ((X ω, Y ω), Ξ ω)) = ((P.map X) ⊗ₘ κ).prod volume := by
    rw [hΞ_indep.symm.map_prod_eq_prod_map_map hXY_meas.aemeasurable hΞ_law.aemeasurable,
      compProd_map_condDistrib hX.aemeasurable hY_meas.aemeasurable, hΞ_law.map_eq]
  calc P {ω | ((X ω, Ξ ω), Y ω) ∈ E}
      = P ((fun ω ↦ ((X ω, Y ω), Ξ ω)) ⁻¹' (f_swap ⁻¹' E)) := rfl
    _ = (P.map fun ω ↦ ((X ω, Y ω), Ξ ω)) (f_swap ⁻¹' E) :=
          (Measure.map_apply_of_aemeasurable
            (hXY_meas.aemeasurable.prodMk hΞ_law.aemeasurable) (hf_swap hE)).symm
    _ = (((P.map X) ⊗ₘ κ).prod volume) (f_swap ⁻¹' E) := by rw [h_map_prod]
    _ = ∫⁻ ξ : unitInterval,
          ((P.map X) ⊗ₘ κ) ((fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy, ξ)) ⁻¹' (f_swap ⁻¹' E)) ∂volume :=
          Measure.prod_apply_symm (hf_swap hE)
    _ = ∫⁻ ξ : unitInterval, ∫⁻ x : 𝒳, κ x (Prod.mk (x, ξ) ⁻¹' E) ∂(P.map X) ∂volume := by
          refine lintegral_congr fun ξ ↦ ?_
          have hsec : MeasurableSet
              ((fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy, ξ)) ⁻¹' (f_swap ⁻¹' E)) :=
            measurable_prodMk_right (hf_swap hE)
          exact Measure.compProd_apply (μ := P.map X) (κ := κ) hsec
    _ = ∫⁻ p : 𝒳 × unitInterval, κ p.1 (Prod.mk p ⁻¹' E) ∂((P.map X).prod volume) :=
          (lintegral_prod_symm (fun p : 𝒳 × unitInterval ↦ κ p.1 (Prod.mk p ⁻¹' E))
            h_meas_fn.aemeasurable).symm
    _ = ∫⁻ p : 𝒳 × unitInterval, κ p.1 (Prod.mk p ⁻¹' E) ∂(P.map fun ω ↦ (X ω, Ξ ω)) := by
          rw [h_map_XΞ]
    _ = ∫⁻ ω, κ (X ω) (Prod.mk (X ω, Ξ ω) ⁻¹' E) ∂P :=
          lintegral_map' h_meas_fn.aemeasurable hXΞ_ae

private lemma coverage_le_condOptAction_coverage [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P)
    {π : 𝒳 → unitInterval → 𝒜} (hπ : Measurable (Function.uncurry π))
    {ν : 𝒳 → unitInterval → ℝ} (hν : Measurable (Function.uncurry ν)) :
    P {ω | ν (X ω) (Ξ ω) ≤ u (π (X ω) (Ξ ω)) (Y ω (π (X ω) (Ξ ω)))} ≤
      P {ω | ν (X ω) (Ξ ω) ≤
        u (condOptAction u (condDistrib Y X P) (X ω) (ν (X ω) (Ξ ω)))
          (Y ω (condOptAction u (condDistrib Y X P) (X ω) (ν (X ω) (Ξ ω))))} := by
  let κ : Kernel 𝒳 (𝒜 → 𝒴) := condDistrib Y X P
  let πTilde : 𝒳 → unitInterval → 𝒜 := fun x ξ ↦ condOptAction u κ x (ν x ξ)
  have hπTilde : Measurable (Function.uncurry πTilde) :=
    (measurable_condOptAction hu κ).comp (measurable_fst.prodMk hν)
  let mkEvent : (𝒳 → unitInterval → 𝒜) → Set ((𝒳 × unitInterval) × (𝒜 → 𝒴)) :=
    fun π' ↦ {q | ν q.1.1 q.1.2 ≤ u (π' q.1.1 q.1.2) (q.2 (π' q.1.1 q.1.2))}
  have h_event_meas : ∀ π' : 𝒳 → unitInterval → 𝒜, Measurable (Function.uncurry π') →
      MeasurableSet (mkEvent π') := fun π' hπ' ↦ by
    have h_util : Measurable fun q : (𝒳 × unitInterval) × (𝒜 → 𝒴) ↦
        u (π' q.1.1 q.1.2) (q.2 (π' q.1.1 q.1.2)) :=
      measurable_realizedUtility hu (fun a ↦ (measurable_pi_apply a).comp measurable_snd)
        (hπ'.comp measurable_fst)
    exact measurableSet_le (hν.comp measurable_fst) h_util
  rw [show {ω | ν (X ω) (Ξ ω) ≤ u (π (X ω) (Ξ ω)) (Y ω (π (X ω) (Ξ ω)))} =
      {ω | ((X ω, Ξ ω), Y ω) ∈ mkEvent π} from rfl,
    show {ω | ν (X ω) (Ξ ω) ≤ u (πTilde (X ω) (Ξ ω)) (Y ω (πTilde (X ω) (Ξ ω)))} =
      {ω | ((X ω, Ξ ω), Y ω) ∈ mkEvent πTilde} from rfl]
  rw [measure_event_eq_lintegral_condDistrib_rand hX hY hΞ_law hΞ_indep (h_event_meas π hπ),
    measure_event_eq_lintegral_condDistrib_rand hX hY hΞ_law hΞ_indep (h_event_meas πTilde hπTilde)]
  refine lintegral_mono fun ω ↦ ?_
  have hle_real : condUtilGeProb u κ (X ω) (π (X ω) (Ξ ω)) (ν (X ω) (Ξ ω)) ≤
      condUtilGeProb u κ (X ω) (πTilde (X ω) (Ξ ω)) (ν (X ω) (Ξ ω)) :=
    condUtilGeProb_le_condOptAction u κ (X ω) (π (X ω) (Ξ ω)) (ν (X ω) (Ξ ω))
  rw [condUtilGeProb_def, condUtilGeProb_def, ENNReal.toReal_le_toReal
    (measure_ne_top (κ (X ω)) _) (measure_ne_top (κ (X ω)) _)] at hle_real
  exact hle_real

/-- Feasibility-level form of Proposition A.2: any feasible pair `(π, ν)`
for `RA-DPO-Rand` admits a policy `πTilde` that is feasible with the same `ν` and
depends on `ξ` only through `ν x ξ`. -/
theorem exists_levelSetInvariant_feasibleRADPORand [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Finite 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_max : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴}
    (hY : ∀ a, Measurable fun ω ↦ Y ω a) {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {π : 𝒳 → unitInterval → 𝒜} {ν : 𝒳 → unitInterval → ℝ}
    (hfeas : IsFeasibleRADPORand u u_max X Y Ξ P α π ν) :
    ∃ πTilde : 𝒳 → unitInterval → 𝒜,
      IsFeasibleRADPORand u u_max X Y Ξ P α πTilde ν ∧
        ∀ x ξ ξ', ν x ξ = ν x ξ' → πTilde x ξ = πTilde x ξ' := by
  let _ := Fintype.ofFinite 𝒜
  rw [isFeasibleRADPORand_def] at hfeas
  obtain ⟨hπ, hν, hν_le, hν_int, hcov⟩ := hfeas
  let πTilde : 𝒳 → unitInterval → 𝒜 := fun x ξ ↦ condOptAction u (condDistrib Y X P) x (ν x ξ)
  have hπTilde : Measurable (Function.uncurry πTilde) :=
    (measurable_condOptAction hu (condDistrib Y X P)).comp (measurable_fst.prodMk hν)
  have hcov' : ENNReal.ofReal (1 - α) ≤
      P {ω | ν (X ω) (Ξ ω) ≤ u (πTilde (X ω) (Ξ ω)) (Y ω (πTilde (X ω) (Ξ ω)))} :=
    hcov.trans (coverage_le_condOptAction_coverage hu hX hY hΞ_law hΞ_indep hπ hν)
  refine ⟨πTilde, (isFeasibleRADPORand_def u u_max X Y Ξ P α πTilde ν).mpr
    ⟨hπTilde, hν, hν_le, hν_int, hcov'⟩, fun x ξ ξ' heq ↦ ?_⟩
  simp only [πTilde, heq]

/-- **Proposition A.2**: for any optimal solution `(π, ν)` to
`RA-DPO-Rand`, there exists an optimal solution `(πTilde, ν)` such that
`ν x ξ = ν x ξ' → πTilde x ξ = πTilde x ξ'` for all `x`, `ξ`, `ξ'`. -/
theorem exists_levelSetInvariant_optimalRADPORand [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Finite 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_max : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴}
    (hY : ∀ a, Measurable fun ω ↦ Y ω a) {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {π : 𝒳 → unitInterval → 𝒜} {ν : 𝒳 → unitInterval → ℝ}
    (hopt : IsOptimalRADPORand u u_max X Y Ξ P α π ν) :
    ∃ πTilde : 𝒳 → unitInterval → 𝒜,
      IsOptimalRADPORand u u_max X Y Ξ P α πTilde ν ∧
        ∀ x ξ ξ', ν x ξ = ν x ξ' → πTilde x ξ = πTilde x ξ' := by
  rw [isOptimalRADPORand_def] at hopt
  obtain ⟨πTilde, hfeas', h_inv⟩ :=
    exists_levelSetInvariant_feasibleRADPORand hu hX hY hΞ_law hΞ_indep hopt.1
  exact ⟨πTilde, (isOptimalRADPORand_def u u_max X Y Ξ P α πTilde ν).mpr ⟨hfeas', hopt.2⟩,
    h_inv⟩

private lemma nonvacuity_equiSeed_and_nonRandomized :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool) (Y : Ω → Bool → Bool) (Ξ : Ω → unitInterval)
      (u : Bool → Bool → ℝ) (π : Bool → unitInterval → Bool) (ν : Bool → unitInterval → ℝ),
      HasLaw Ξ volume P ∧ IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P ∧
      optRADPOTwoSeed u 1 X Y P 0 = optRADPORand u 1 X Y Ξ P 0 ∧
      IsOptimalRADPORand u 1 X Y Ξ P 0 π ν ∧
      (∀ x ξ ξ', ν x ξ = ν x ξ' → π x ξ = π x ξ') := by
  let P₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP₀_univ : P₀ Set.univ = 1 := by
    simp [P₀, ENNReal.inv_two_add_inv_two]
  have hP₀ : IsProbabilityMeasure P₀ := ⟨hP₀_univ⟩
  let P : Measure (Bool × unitInterval) := P₀.prod volume
  have hP : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure P₀ volume
  let X : Bool × unitInterval → Bool := Prod.fst
  let Y : Bool × unitInterval → Bool → Bool := fun ω _ ↦ ω.1
  let Ξ : Bool × unitInterval → unitInterval := Prod.snd
  let u : Bool → Bool → ℝ := fun a y ↦ if a = y then 1 else 0
  let π : Bool → unitInterval → Bool := fun x _ ↦ x
  let ν : Bool → unitInterval → ℝ := fun _ _ ↦ 1
  have hX : Measurable X := measurable_fst
  have hY : ∀ a : Bool, Measurable fun ω : Bool × unitInterval ↦ Y ω a := fun _ ↦ measurable_fst
  have hu : ∀ a : Bool, Measurable (u a) := fun _ ↦ measurable_of_finite _
  have hΞ_law : HasLaw Ξ volume P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hP₀_law : HasLaw Prod.fst P₀ P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have h_fst_snd_indep : IndepFun (Prod.fst : Bool × unitInterval → Bool)
      (Prod.snd : Bool × unitInterval → unitInterval) P := by
    rw [indepFun_iff_hasLaw_prodMk_prod hP₀_law hΞ_law]
    exact ⟨(measurable_fst.prodMk measurable_snd).aemeasurable, Measure.map_id⟩
  have hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P := by
    have hf : Measurable fun x : Bool ↦ (x, fun _ : Bool ↦ x) :=
      measurable_id.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    have h := h_fst_snd_indep.symm.comp measurable_id hf
    simpa [Function.comp_def, Ξ, X, Y] using h
  have h_opt_eq : optRADPOTwoSeed u 1 X Y P 0 = optRADPORand u 1 X Y Ξ P 0 :=
    optRADPOTwoSeed_eq_optRADPORand hu 1 hX hY hΞ_law hΞ_indep 0
  have h_feas : IsFeasibleRADPORand u 1 X Y Ξ P 0 π ν := by
    rw [isFeasibleRADPORand_def]
    refine ⟨measurable_fst, measurable_const, fun _ _ ↦ le_rfl, integrable_const 1, ?_⟩
    have hset : {ω : Bool × unitInterval | ν (X ω) (Ξ ω) ≤
        u (π (X ω) (Ξ ω)) (Y ω (π (X ω) (Ξ ω)))} = Set.univ := by
      ext ω
      simp [ν, π, X, Y, u]
    rw [hset, measure_univ, sub_zero, ENNReal.ofReal_one]
  have h_int : (∫ ω, ν (X ω) (Ξ ω) ∂P) = 1 := by simp [ν, probReal_univ]
  have h_opt_val : optRADPORand u 1 X Y Ξ P 0 = (1 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [optRADPORand_def]
      refine sSup_le ?_
      rintro _ ⟨_, ν', hfeas', rfl⟩
      rw [isFeasibleRADPORand_def] at hfeas'
      have h_le : (∫ ω, ν' (X ω) (Ξ ω) ∂P) ≤ ∫ _ : Bool × unitInterval, (1 : ℝ) ∂P :=
        integral_mono hfeas'.2.2.2.1 (integrable_const 1) fun ω ↦ hfeas'.2.2.1 _ _
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h_le
      exact EReal.coe_le_coe_iff.mpr h_le
    · simpa [h_int] using le_optRADPORand_of_feasible h_feas
  have h_opt : IsOptimalRADPORand u 1 X Y Ξ P 0 π ν := by
    rw [isOptimalRADPORand_def, h_int, h_opt_val]
    exact ⟨h_feas, rfl⟩
  obtain ⟨πTilde, h_opt', h_inv⟩ :=
    exists_levelSetInvariant_optimalRADPORand hu hX hY hΞ_law hΞ_indep h_opt
  exact ⟨Bool × unitInterval, inferInstance, P, hP, X, Y, Ξ, u, πTilde, ν, hΞ_law, hΞ_indep,
    h_opt_eq, h_opt', h_inv⟩

end LevelSetReduction

end Papers.arxiv_2607_02206
