module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanawat Sornwanee, "Full Conformal
   Prediction under Stochastic Non-Conformity Measure", arXiv:2606.28730,
   https://arxiv.org/abs/2606.28730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Notation
public import Papers.arxiv_2606_28730.PermutationPValue

/-!
# Stochastic Non-Conformity Measures, Conditional Symmetry, and Conformal Validity

This module formalizes full conformal prediction under stochastic non-conformity score families in
standard Lean axioms: leave-one-out stochastic score tuples (`StochasticScoreFamily`,
`jointScoreAlg`), stochastic conformal $p$-values (`stochasticConformalPValue`), stochastic
confidence sets (`stochasticConfidenceSet`), universal conformal validity (`IsConformalValid`),
permutation equivariance in joint distribution (`IsPermEquivariantInJointDist`), the five symmetry
and independence classes (`IsPermInvariantInDist`, `IsDetPermInvariant`, `IsASPermInvariant`,
`IsIndepPermInvariantInDist`, `IsCondIndepPermInvariantInDist`) and their inclusion hierarchy, the
validity of full conformal prediction under conditional independence and permutation invariance in
distribution, and the non-necessity of `IsCondIndepPermInvariantInDist` via `uniformPermScore`.

## Main declarations

- `StochasticScoreFamily`, `jointScoreAlg`, `stochasticConformalPValue`, `stochasticConfidenceSet`,
  `IsConformalValid`, `isConformalValid_iff_forall_prod`, `IsConformalValid.isValidPValue`,
  `IsConformalValid.isValidPValue_prod`
- `IsPermEquivariantInJointDist`, `isExchangeable_prod_of_isPermEquivariantInJointDist`,
  `isExchangeable_of_isPermEquivariantInJointDist`,
  `isValidPValue_conformalRankPValue_prod_of_isPermEquivariantInJointDist`,
  `isValidPValue_conformalRankPValue_of_isPermEquivariantInJointDist`
- `IsRandomizedAlgSymmetric`, `scoreOfRandomizedAlg`, `IsPermInvariantInDist`,
  `IsRandomizedAlgSymmetric.isPermInvariantInDist_scoreOfRandomizedAlg`,
  `IsDetPermInvariant`, `isDetPermInvariant_iff_exists_isFirstNPermInvariant`, `firstNSymmetrize`,
  `IsASPermInvariant`, `IsIndepPermInvariantInDist`
- `CondSymmGiven`, `CondIndepLeaveOneOutGiven`, `IsCondIndepPermInvariantInDist`,
  `IsCondIndepPermInvariantInDist.of_witness`, `condSymmGiven_iff_map_prod_eq`,
  `isCondIndepPermInvariantInDist_iff_condDistrib_iCondIndepFun`
- `IsDetPermInvariant.isASPermInvariant`, `IsDetPermInvariant.isIndepPermInvariantInDist`,
  `IsDetPermInvariant.isASPermInvariant_and_isIndepPermInvariantInDist`,
  `IsASPermInvariant.isCondIndepPermInvariantInDist`,
  `IsIndepPermInvariantInDist.isCondIndepPermInvariantInDist`,
  `isCondIndepPermInvariantInDist_of_or`, `IsCondIndepPermInvariantInDist.isPermInvariantInDist`
- `IsASPermInvariant.ae_jointScoreAlg_comp_perm`,
  `IsCondIndepPermInvariantInDist.isPermEquivariantInJointDist_jointScoreAlg`,
  `IsCondIndepPermInvariantInDist.isConformalValid`,
  `IsCondIndepPermInvariantInDist.isValidPValue_stochasticConformalPValue_prod`,
  `IsCondIndepPermInvariantInDist.isValidPValue_stochasticConformalPValue`,
  `IsCondIndepPermInvariantInDist.measureReal_mem_stochasticConfidenceSet_ge_prod`,
  `IsCondIndepPermInvariantInDist.measureReal_mem_stochasticConfidenceSet_ge`,
  `IsDetPermInvariant.isConformalValid`, `IsASPermInvariant.isConformalValid`,
  `IsIndepPermInvariantInDist.isConformalValid`
- `uniformPermScore`, `isPermEquivariantInJointDist_uniformPermScore`,
  `isConformalValid_uniformPermScore`, `not_isCondIndepPermInvariantInDist_uniformPermScore`

## Source correspondence

- `main.tex`, Section 2 (lines 114–179) and Algorithm 2: stochastic score family $T =
  \{T_i\}_{i=1}^{N+1}$, joint score algorithm,
  stochastic conformal $p$-value, conformal validity across exchangeable data laws, and randomized
  training algorithm symmetry.
- `main.tex`, Sections 4–5 (lines 230–337), Equations (1)–(4),
  Definition 1, Theorem 1, Figure 1, and line 334: deterministic (`DT`), almost-sure (`AS`),
  independent
  and distributionally symmetric (`I&D`), conditionally independent and distributionally symmetric
  (`CI&D`), and distributionally symmetric (`D`) classes, their inclusion hierarchy, and
  non-necessity of `CI&D`.
- `main.tex`, Appendix B (`\label{appendix:Equi}`, lines 404–549):
  Definition 2, Lemma 2,
  Corollary 2, almost-sure joint equivariance (line 488), and
  Lemma 3.
- `main.tex`, Appendix C (`\label{appendix:proof}`, lines 550–556):
  proof of Theorem 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28730

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

/-! ### 1. Stochastic Non-Conformity Scores, Conformal p-Values, and Conformal Validity -/

/-- Family of coordinate-indexed stochastic non-conformity score functions
$T = \{T_i : \mathcal{Z}^{N+1} \times \Omega \to \mathcal{S}\}_{i=1}^{N+1}$. -/
abbrev StochasticScoreFamily (N : ℕ) (𝒵 Ω 𝒮 : Type*) :=
  Fin (N + 1) → (Fin (N + 1) → 𝒵) → Ω → 𝒮

/-- Joint leave-one-out stochastic score map $A(z; \omega)_i = T_i(z_{-i}, z_i; \omega)$. -/
def jointScoreAlg {N : ℕ} {𝒵 Ω 𝒮 : Type*} (T : StochasticScoreFamily N 𝒵 Ω 𝒮)
    (z : Fin (N + 1) → 𝒵) (ω : Ω) : Fin (N + 1) → 𝒮 :=
  fun i ↦ T i (leaveOneOutVec z i) ω
/-- Definitional unfolding of `jointScoreAlg`. -/
lemma jointScoreAlg_def {N : ℕ} {𝒵 Ω 𝒮 : Type*} (T : StochasticScoreFamily N 𝒵 Ω 𝒮)
    (z : Fin (N + 1) → 𝒵) (ω : Ω) :
    jointScoreAlg T z ω = fun i ↦ T i (leaveOneOutVec z i) ω := rfl
/-- Coordinate evaluation of `jointScoreAlg`. -/
@[simp, grind =]
lemma jointScoreAlg_apply {N : ℕ} {𝒵 Ω 𝒮 : Type*} (T : StochasticScoreFamily N 𝒵 Ω 𝒮)
    (z : Fin (N + 1) → 𝒵) (ω : Ω) (i : Fin (N + 1)) :
    jointScoreAlg T z ω i = T i (leaveOneOutVec z i) ω := rfl

/-- Stochastic conformal $p$-value
$\frac{1}{N+1}\bigl(1 + \sum_{i=1}^N \mathbf{1}_{S_i(\omega) \le S_{N+1}(\omega)}\bigr)$
associated with $S(\omega) = \mathrm{jointScoreAlg}\,T\,z\,\omega$. -/
noncomputable def stochasticConformalPValue {N : ℕ} {𝒵 Ω 𝒮 : Type*} [LE 𝒮]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (z : Fin (N + 1) → 𝒵) (ω : Ω) : ℝ :=
  conformalRankPValue (jointScoreAlg T z) ω
/-- Definitional unfolding of `stochasticConformalPValue`. -/
lemma stochasticConformalPValue_def {N : ℕ} {𝒵 Ω 𝒮 : Type*} [LE 𝒮]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (z : Fin (N + 1) → 𝒵) :
    stochasticConformalPValue T z = conformalRankPValue (jointScoreAlg T z) := rfl
/-- Pointwise evaluation of `stochasticConformalPValue`. -/
@[simp, grind =]
lemma stochasticConformalPValue_apply {N : ℕ} {𝒵 Ω 𝒮 : Type*} [LE 𝒮]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (z : Fin (N + 1) → 𝒵) (ω : Ω) :
    stochasticConformalPValue T z ω = conformalRankPValue (jointScoreAlg T z) ω := rfl

private lemma conformalRankPValue_eq_of_apply_eq {N : ℕ} {𝒮 : Type*} [LE 𝒮] {Ω₁ Ω₂ : Type*}
    {S₁ : Ω₁ → Fin (N + 1) → 𝒮} {S₂ : Ω₂ → Fin (N + 1) → 𝒮} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (h : S₁ ω₁ = S₂ ω₂) : conformalRankPValue S₁ ω₁ = conformalRankPValue S₂ ω₂ := by
  classical simp only [conformalRankPValue_apply, h]

/-- Rewriting `stochasticConformalPValue T (Z a) (W a)` as a single `conformalRankPValue` evaluated
at $a$. -/
theorem stochasticConformalPValue_comp_eq_conformalRankPValue {N : ℕ} {α 𝒵 Ω 𝒮 : Type*} [LE 𝒮]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (Z : α → Fin (N + 1) → 𝒵) (W : α → Ω) (a : α) :
    stochasticConformalPValue T (Z a) (W a) =
      conformalRankPValue (fun a' ↦ jointScoreAlg T (Z a') (W a')) a :=
  conformalRankPValue_eq_of_apply_eq rfl

/-- Full conformal prediction confidence set at miscoverage level $\alpha$ for a stochastic score
family $T$ and algorithmic randomness realization $\omega \in \Omega$. -/
def stochasticConfidenceSet {N : ℕ} {𝒳 𝒴 Ω 𝒮 : Type*} [LE 𝒮]
    (T : StochasticScoreFamily N (𝒳 × 𝒴) Ω 𝒮) (α : ℝ) (zTrain : Fin N → 𝒳 × 𝒴)
    (xNew : 𝒳) (ω : Ω) : Set 𝒴 :=
  {y : 𝒴 | α ≤ stochasticConformalPValue T (Fin.snoc zTrain (xNew, y)) ω}
/-- Definitional unfolding of `stochasticConfidenceSet`. -/
lemma stochasticConfidenceSet_def {N : ℕ} {𝒳 𝒴 Ω 𝒮 : Type*} [LE 𝒮]
    (T : StochasticScoreFamily N (𝒳 × 𝒴) Ω 𝒮) (α : ℝ) (zTrain : Fin N → 𝒳 × 𝒴)
    (xNew : 𝒳) (ω : Ω) :
    stochasticConfidenceSet T α zTrain xNew ω =
      {y : 𝒴 | α ≤ stochasticConformalPValue T (Fin.snoc zTrain (xNew, y)) ω} := rfl
/-- Membership characterization for `stochasticConfidenceSet`. -/
@[simp, grind =]
lemma mem_stochasticConfidenceSet_iff {N : ℕ} {𝒳 𝒴 Ω 𝒮 : Type*} [LE 𝒮]
    {T : StochasticScoreFamily N (𝒳 × 𝒴) Ω 𝒮} {α : ℝ} {zTrain : Fin N → 𝒳 × 𝒴}
    {xNew : 𝒳} {ω : Ω} {y : 𝒴} :
    y ∈ stochasticConfidenceSet T α zTrain xNew ω ↔
      α ≤ stochasticConformalPValue T (Fin.snoc zTrain (xNew, y)) ω := Iff.rfl

/-- Measurability of `ω ↦ jointScoreAlg T z ω` when every slice `T i u` is measurable in $\omega$.
-/
theorem measurable_jointScoreAlg_right {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    (hT : ∀ i u, Measurable (T i u)) (z : Fin (N + 1) → 𝒵) :
    Measurable (jointScoreAlg T z) :=
  Measurable.of_eval fun i ↦ hT i (leaveOneOutVec z i)

/-- Joint measurability of `Function.uncurry (jointScoreAlg T)` on $\mathcal{Z}^{N+1} \times
\Omega$. -/
theorem measurable_uncurry_jointScoreAlg {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    (hT : ∀ i, Measurable (Function.uncurry (T i))) :
    Measurable (Function.uncurry (jointScoreAlg T)) :=
  Measurable.of_eval fun i ↦
    (hT i).comp (((measurable_leaveOneOutVec i).comp measurable_fst).prodMk measurable_snd)

/-- Measurability of `ω ↦ stochasticConformalPValue T z ω` under `MeasurableLE 𝒮`. -/
theorem measurable_stochasticConformalPValue_right {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [LE 𝒮] [MeasurableLE 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    (hT : ∀ i u, Measurable (T i u)) (z : Fin (N + 1) → 𝒵) :
    Measurable (stochasticConformalPValue T z) :=
  measurable_conformalRankPValue (measurable_jointScoreAlg_right hT z)

/-- Joint measurability of `Function.uncurry (stochasticConformalPValue T)` on
$\mathcal{Z}^{N+1} \times \Omega$ under `MeasurableLE 𝒮`. -/
theorem measurable_uncurry_stochasticConformalPValue {N : ℕ} {𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace Ω] [MeasurableSpace 𝒮] [LE 𝒮] [MeasurableLE 𝒮]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} (hT : ∀ i, Measurable (Function.uncurry (T i))) :
    Measurable (Function.uncurry (stochasticConformalPValue T)) := by
  have h_eq : Function.uncurry (stochasticConformalPValue T) =
      conformalRankPValue (Function.uncurry (jointScoreAlg T)) :=
    funext fun ⟨z, ω⟩ ↦ conformalRankPValue_eq_of_apply_eq rfl
  rw [h_eq]
  exact measurable_conformalRankPValue (measurable_uncurry_jointScoreAlg hT)

private lemma isProbabilityMeasure_map_of_aemeasurable' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by simp [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]⟩

private lemma isExchangeable_id_map {Ω₀ ι α : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    {P : Measure Ω₀} {Z : Ω₀ → ι → α} (hZ_meas : AEMeasurable Z P) (hZ : IsExchangeable Z P) :
    IsExchangeable (id : (ι → α) → ι → α) (P.map Z) := by
  intro π
  let perm : (ι → α) → ι → α := fun z j ↦ z (π j)
  have hperm_meas : Measurable perm := ProbabilityTheory.measurable_comp_perm measurable_id π
  change Measure.map perm (P.map Z) = Measure.map id (P.map Z)
  rw [Measure.map_id, AEMeasurable.map_map_of_aemeasurable hperm_meas.aemeasurable hZ_meas]
  exact hZ π

private lemma isExchangeable_fst_prod {Ω_data Ω ι α : Type*} [MeasurableSpace Ω_data]
    [MeasurableSpace Ω] [MeasurableSpace α] {P_data : Measure Ω_data} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_alg] {Z : Ω_data → ι → α} (hZ_meas : AEMeasurable Z P_data)
    (hZ : IsExchangeable Z P_data) :
    IsExchangeable (fun p : Ω_data × Ω ↦ Z p.1) (P_data.prod P_alg) := by
  intro π
  have hfst : MeasurePreserving (Prod.fst : Ω_data × Ω → Ω_data) (P_data.prod P_alg) P_data :=
    measurePreserving_fst
  have h₁ : AEMeasurable (fun ω_d j ↦ Z ω_d (π j)) ((P_data.prod P_alg).map Prod.fst) := by
    rw [hfst.map_eq]; exact ProbabilityTheory.aemeasurable_comp_perm hZ_meas π
  have h₂ : AEMeasurable Z ((P_data.prod P_alg).map Prod.fst) := by
    rw [hfst.map_eq]; exact hZ_meas
  change Measure.map ((fun ω_d j ↦ Z ω_d (π j)) ∘ Prod.fst) (P_data.prod P_alg) =
    Measure.map (Z ∘ Prod.fst) (P_data.prod P_alg)
  rw [← AEMeasurable.map_map_of_aemeasurable h₁ measurable_fst.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable h₂ measurable_fst.aemeasurable, hfst.map_eq, hZ π]

/-- Universal conformal validity of a stochastic score family $T$ under algorithmic randomness
law $P_{\mathrm{alg}}$: for every exchangeable probability law $\mu_Z$ on $\mathcal{Z}^{N+1}$,
$(z, \omega) \mapsto \mathrm{stochasticConformalPValue}\,T\,z\,\omega$ is a valid $p$-value under
$\mu_Z \otimes P_{\mathrm{alg}}$. -/
def IsConformalValid {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace Ω]
    [LE 𝒮] (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) : Prop :=
  ∀ (μ_Z : Measure (Fin (N + 1) → 𝒵)), IsProbabilityMeasure μ_Z →
    IsExchangeable id μ_Z →
    IsValidPValue
      (fun p : (Fin (N + 1) → 𝒵) × Ω ↦ stochasticConformalPValue T p.1 p.2)
      (μ_Z.prod P_alg)
/-- Definitional unfolding of `IsConformalValid`. -/
lemma isConformalValid_def {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace Ω]
    [LE 𝒮] (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) :
    IsConformalValid T P_alg =
      (∀ (μ_Z : Measure (Fin (N + 1) → 𝒵)), IsProbabilityMeasure μ_Z →
        IsExchangeable id μ_Z →
        IsValidPValue
          (fun p : (Fin (N + 1) → 𝒵) × Ω ↦ stochasticConformalPValue T p.1 p.2)
          (μ_Z.prod P_alg)) := rfl
/-- Characterization of `IsConformalValid`. -/
@[simp, grind =]
lemma isConformalValid_iff {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace Ω]
    [LE 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} :
    IsConformalValid T P_alg ↔
      ∀ (μ_Z : Measure (Fin (N + 1) → 𝒵)), IsProbabilityMeasure μ_Z →
        IsExchangeable id μ_Z →
        IsValidPValue
          (fun p : (Fin (N + 1) → 𝒵) × Ω ↦ stochasticConformalPValue T p.1 p.2)
          (μ_Z.prod P_alg) := Iff.rfl

private lemma uncurry_eq_fun {α β γ : Type*} (g : α → β → γ) :
    Function.uncurry g = fun p : α × β ↦ g p.1 p.2 :=
  funext fun ⟨_, _⟩ ↦ rfl

private lemma comp_pair_eq_fun {Ω₀ α β γ : Type*} (g : α → β → γ) (X : Ω₀ → α) (Y : Ω₀ → β) :
    (fun p : α × β ↦ g p.1 p.2) ∘ (fun ω₀ ↦ (X ω₀, Y ω₀)) = fun ω₀ ↦ g (X ω₀) (Y ω₀) :=
  rfl

/-- Transfer of `IsConformalValid` to an ambient probability space $(\Omega_0, P)$ carrying an
exchangeable data tuple $Z$ and an independent algorithmic randomness realization $W$ with law
$P_{\mathrm{alg}}$. -/
theorem IsConformalValid.isValidPValue {N : ℕ} {Ω₀ 𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace 𝒵] [MeasurableSpace Ω] [LE 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {P_alg : Measure Ω} {P : Measure Ω₀} [IsProbabilityMeasure P]
    (hvalid : IsConformalValid T P_alg)
    (hP_meas : Measurable (Function.uncurry (stochasticConformalPValue T)))
    {Z : Ω₀ → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z P) (hZ : IsExchangeable Z P)
    {W : Ω₀ → Ω} (hW : HasLaw W P_alg P) (hindep : IndepFun Z W P) :
    IsValidPValue (fun ω₀ ↦ stochasticConformalPValue T (Z ω₀) (W ω₀)) P := by
  have hμ_prob : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map_of_aemeasurable' hZ_meas
  have hμ_exch : IsExchangeable id (P.map Z) := isExchangeable_id_map hZ_meas hZ
  have hZW_law : HasLaw (fun ω₀ ↦ (Z ω₀, W ω₀)) ((P.map Z).prod P_alg) P :=
    hindep.hasLaw_prod (hasLaw_map hZ_meas) hW
  have hf_meas : Measurable (fun p : (Fin (N + 1) → 𝒵) × Ω ↦
      stochasticConformalPValue T p.1 p.2) := by
    rwa [uncurry_eq_fun (stochasticConformalPValue T)] at hP_meas
  have hf_law := hasLaw_map (P := (P.map Z).prod P_alg) hf_meas.aemeasurable
  have hcomp_law : HasLaw (fun ω₀ ↦ stochasticConformalPValue T (Z ω₀) (W ω₀))
      (((P.map Z).prod P_alg).map fun p ↦ stochasticConformalPValue T p.1 p.2) P := by
    simpa only [comp_pair_eq_fun (stochasticConformalPValue T) Z W] using hf_law.comp hZW_law
  exact (hvalid (P.map Z) hμ_prob hμ_exch).of_hasLaw hf_law hcomp_law

/-- Transfer of `IsConformalValid` to the product probability space
$(\Omega_{\mathrm{data}} \times \Omega, P_{\mathrm{data}} \otimes P_{\mathrm{alg}})$ for any
exchangeable data random vector $Z : \Omega_{\mathrm{data}} \to \mathcal{Z}^{N+1}$. -/
theorem IsConformalValid.isValidPValue_prod {N : ℕ} {Ω_data 𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace Ω_data] [MeasurableSpace 𝒵] [MeasurableSpace Ω] [LE 𝒮]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_data : Measure Ω_data} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_data] [IsProbabilityMeasure P_alg]
    (hvalid : IsConformalValid T P_alg)
    (hP_meas : Measurable (Function.uncurry (stochasticConformalPValue T)))
    {Z : Ω_data → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z P_data)
    (hZ : IsExchangeable Z P_data) :
    IsValidPValue (fun p : Ω_data × Ω ↦ stochasticConformalPValue T (Z p.1) p.2)
      (P_data.prod P_alg) :=
  hvalid.isValidPValue hP_meas
    (hZ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    (isExchangeable_fst_prod hZ_meas hZ) measurePreserving_snd.hasLaw
    (indepFun_prod₀ hZ_meas aemeasurable_id)

/-- Equivalence between `IsConformalValid T P_alg` and $p$-value validity on
$P_{\mathrm{data}} \otimes P_{\mathrm{alg}}$ across all data probability spaces and exchangeable
data vectors $Z$. -/
theorem isConformalValid_iff_forall_prod.{u} {N : ℕ} {𝒵 : Type u} {Ω 𝒮 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace Ω] [LE 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {P_alg : Measure Ω} [IsProbabilityMeasure P_alg]
    (hP_meas : Measurable (Function.uncurry (stochasticConformalPValue T))) :
    IsConformalValid T P_alg ↔
      ∀ (Ω_data : Type u) [MeasurableSpace Ω_data] (P_data : Measure Ω_data),
        IsProbabilityMeasure P_data →
        ∀ (Z : Ω_data → Fin (N + 1) → 𝒵), AEMeasurable Z P_data → IsExchangeable Z P_data →
          IsValidPValue (fun p : Ω_data × Ω ↦ stochasticConformalPValue T (Z p.1) p.2)
            (P_data.prod P_alg) :=
  ⟨fun hvalid _ _ _ _ _ hZ_meas hZ ↦ hvalid.isValidPValue_prod hP_meas hZ_meas hZ,
    fun hall μ_Z hprob hexch ↦ hall (Fin (N + 1) → 𝒵) μ_Z hprob id measurable_id.aemeasurable hexch⟩

/-! ### 2. Permutation Equivariance in Joint Distribution -/

/-- Permutation equivariance in joint distribution of a stochastic score map
$A : \mathcal{Z}^{N+1} \to \Omega \to \mathcal{S}^{N+1}$ under $P_{\mathrm{alg}}$: for every
$\pi \in S_{N+1}$ and $z \in \mathcal{Z}^{N+1}$, $A(z \circ \pi; \cdot)$ and
$A(z; \cdot) \circ \pi$ have identical pushforward laws under $P_{\mathrm{alg}}$. -/
def IsPermEquivariantInJointDist {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] (A : (Fin (N + 1) → 𝒵) → Ω → Fin (N + 1) → 𝒮)
    (P_alg : Measure Ω) : Prop :=
  ∀ (π : Equiv.Perm (Fin (N + 1))) (z : Fin (N + 1) → 𝒵),
    Measure.map (fun ω ↦ A (fun i ↦ z (π i)) ω) P_alg =
      Measure.map (fun ω i ↦ A z ω (π i)) P_alg
/-- Definitional unfolding of `IsPermEquivariantInJointDist`. -/
lemma isPermEquivariantInJointDist_def {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] (A : (Fin (N + 1) → 𝒵) → Ω → Fin (N + 1) → 𝒮)
    (P_alg : Measure Ω) :
    IsPermEquivariantInJointDist A P_alg =
      (∀ (π : Equiv.Perm (Fin (N + 1))) (z : Fin (N + 1) → 𝒵),
        Measure.map (fun ω ↦ A (fun i ↦ z (π i)) ω) P_alg =
          Measure.map (fun ω i ↦ A z ω (π i)) P_alg) := rfl
/-- Characterization of `IsPermEquivariantInJointDist`. -/
@[simp, grind =]
lemma isPermEquivariantInJointDist_iff {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {A : (Fin (N + 1) → 𝒵) → Ω → Fin (N + 1) → 𝒮} {P_alg : Measure Ω} :
    IsPermEquivariantInJointDist A P_alg ↔
      ∀ (π : Equiv.Perm (Fin (N + 1))) (z : Fin (N + 1) → 𝒵),
        Measure.map (fun ω ↦ A (fun i ↦ z (π i)) ω) P_alg =
          Measure.map (fun ω i ↦ A z ω (π i)) P_alg := Iff.rfl

private lemma isExchangeable_uncurry_prod_of_isPermEquivariantInJointDist {N : ℕ} {𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {μ_Z : Measure (Fin (N + 1) → 𝒵)} {P_alg : Measure Ω} [IsProbabilityMeasure P_alg]
    {A : (Fin (N + 1) → 𝒵) → Ω → Fin (N + 1) → 𝒮}
    (hA_meas : Measurable (Function.uncurry A))
    (hA_eqv : IsPermEquivariantInJointDist A P_alg)
    (hμ_Z : IsExchangeable id μ_Z) :
    IsExchangeable (Function.uncurry A) (μ_Z.prod P_alg) := by
  intro π
  let g : ((Fin (N + 1) → 𝒵) × Ω) → Fin (N + 1) → 𝒮 := fun p j ↦ Function.uncurry A p (π j)
  have hg_meas : Measurable g := ProbabilityTheory.measurable_comp_perm hA_meas π
  have hpermZ_meas : Measurable (fun z : Fin (N + 1) → 𝒵 ↦ fun i ↦ z (π i)) :=
    ProbabilityTheory.measurable_comp_perm measurable_id π
  change Measure.map g (μ_Z.prod P_alg) = Measure.map (Function.uncurry A) (μ_Z.prod P_alg)
  ext E hE
  rw [Measure.map_apply hg_meas hE, Measure.map_apply hA_meas hE,
    Measure.prod_apply (hE.preimage hg_meas), Measure.prod_apply (hE.preimage hA_meas)]
  let fE : (Fin (N + 1) → 𝒵) → ℝ≥0∞ := fun z ↦ P_alg (Prod.mk z ⁻¹' (Function.uncurry A ⁻¹' E))
  have hfE_meas : Measurable fE := measurable_measure_prodMk_left (hE.preimage hA_meas)
  have hslice (z : Fin (N + 1) → 𝒵) :
      P_alg (Prod.mk z ⁻¹' (g ⁻¹' E)) = fE (fun i ↦ z (π i)) := by
    have h₁ : P_alg (Prod.mk z ⁻¹' (g ⁻¹' E)) =
        Measure.map (fun ω i ↦ A z ω (π i)) P_alg E :=
      (Measure.map_apply (hg_meas.comp measurable_prodMk_left) hE).symm
    have h₂ : fE (fun i ↦ z (π i)) =
        Measure.map (fun ω ↦ A (fun i ↦ z (π i)) ω) P_alg E :=
      (Measure.map_apply (hA_meas.comp measurable_prodMk_left) hE).symm
    rw [h₁, h₂, hA_eqv π z]
  simp_rw [hslice]
  have hmap_Z : Measure.map (fun z : Fin (N + 1) → 𝒵 ↦ fun i ↦ z (π i)) μ_Z = μ_Z := by
    simpa [Measure.map_id] using hμ_Z π
  calc ∫⁻ z, fE (fun i ↦ z (π i)) ∂μ_Z
      = ∫⁻ u, fE u ∂Measure.map (fun z : Fin (N + 1) → 𝒵 ↦ fun i ↦ z (π i)) μ_Z :=
          (lintegral_map hfE_meas hpermZ_meas).symm
    _ = ∫⁻ u, fE u ∂μ_Z := by rw [hmap_Z]

/-- Ambient-space preservation of exchangeability: if $A$ is jointly measurable and permutation
equivariant in joint distribution under $P_{\mathrm{alg}}$, $Z$ is exchangeable on $(\Omega_0, P)$,
$W$ has law $P_{\mathrm{alg}}$, and $Z \perp\!\!\!\perp W$, then $\omega_0 \mapsto A(Z(\omega_0);
W(\omega_0))$ is exchangeable under $P$. -/
theorem isExchangeable_of_isPermEquivariantInJointDist {N : ℕ} {Ω₀ 𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝒵] [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {P : Measure Ω₀} {P_alg : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure P_alg]
    {A : (Fin (N + 1) → 𝒵) → Ω → Fin (N + 1) → 𝒮}
    (hA_meas : Measurable (Function.uncurry A))
    (hA_eqv : IsPermEquivariantInJointDist A P_alg)
    {Z : Ω₀ → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z P) (hZ : IsExchangeable Z P)
    {W : Ω₀ → Ω} (hW : HasLaw W P_alg P) (hindep : IndepFun Z W P) :
    IsExchangeable (fun ω₀ ↦ A (Z ω₀) (W ω₀)) P := by
  intro π
  have hZW_law : HasLaw (fun ω₀ ↦ (Z ω₀, W ω₀)) ((P.map Z).prod P_alg) P :=
    hindep.hasLaw_prod (hasLaw_map hZ_meas) hW
  have hexch_prod := isExchangeable_uncurry_prod_of_isPermEquivariantInJointDist
    hA_meas hA_eqv (isExchangeable_id_map hZ_meas hZ)
  let g : ((Fin (N + 1) → 𝒵) × Ω) → Fin (N + 1) → 𝒮 := fun p j ↦ Function.uncurry A p (π j)
  have hg_meas : Measurable g := ProbabilityTheory.measurable_comp_perm hA_meas π
  have hg_ae : AEMeasurable g (P.map fun ω₀ ↦ (Z ω₀, W ω₀)) := by
    rw [hZW_law.map_eq]; exact hg_meas.aemeasurable
  have hA_ae : AEMeasurable (Function.uncurry A) (P.map fun ω₀ ↦ (Z ω₀, W ω₀)) := by
    rw [hZW_law.map_eq]; exact hA_meas.aemeasurable
  change Measure.map (g ∘ fun ω₀ ↦ (Z ω₀, W ω₀)) P =
    Measure.map (Function.uncurry A ∘ fun ω₀ ↦ (Z ω₀, W ω₀)) P
  rw [← AEMeasurable.map_map_of_aemeasurable hg_ae hZW_law.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hA_ae hZW_law.aemeasurable, hZW_law.map_eq]
  exact hexch_prod π

/-- Product-space preservation of exchangeability: if $A$ is jointly measurable and permutation
equivariant in joint distribution under $P_{\mathrm{alg}}$ and $Z$ is exchangeable under
$P_{\mathrm{data}}$, then $(\omega_{\mathrm{data}}, \omega) \mapsto
A(Z(\omega_{\mathrm{data}}); \omega)$ is exchangeable under
$P_{\mathrm{data}} \otimes P_{\mathrm{alg}}$. -/
theorem isExchangeable_prod_of_isPermEquivariantInJointDist {N : ℕ} {Ω_data 𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace Ω_data] [MeasurableSpace 𝒵] [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {P_data : Measure Ω_data} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_data] [IsProbabilityMeasure P_alg]
    {A : (Fin (N + 1) → 𝒵) → Ω → Fin (N + 1) → 𝒮}
    (hA_meas : Measurable (Function.uncurry A))
    (hA_eqv : IsPermEquivariantInJointDist A P_alg)
    {Z : Ω_data → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z P_data)
    (hZ : IsExchangeable Z P_data) :
    IsExchangeable (fun p : Ω_data × Ω ↦ A (Z p.1) p.2) (P_data.prod P_alg) :=
  isExchangeable_of_isPermEquivariantInJointDist hA_meas hA_eqv
    (hZ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    (isExchangeable_fst_prod hZ_meas hZ) measurePreserving_snd.hasLaw
    (indepFun_prod₀ hZ_meas aemeasurable_id)

/-- Product-space rank $p$-value validity from permutation equivariance in joint distribution of
$A$ and exchangeability of $Z$ in a measurable total preorder. -/
theorem isValidPValue_conformalRankPValue_prod_of_isPermEquivariantInJointDist {N : ℕ}
    {Ω_data 𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω_data] [MeasurableSpace 𝒵] [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮]
    {P_data : Measure Ω_data} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_data] [IsProbabilityMeasure P_alg]
    {A : (Fin (N + 1) → 𝒵) → Ω → Fin (N + 1) → 𝒮}
    (hA_meas : Measurable (Function.uncurry A))
    (hA_eqv : IsPermEquivariantInJointDist A P_alg)
    {Z : Ω_data → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z P_data)
    (hZ : IsExchangeable Z P_data) :
    IsValidPValue (conformalRankPValue fun p : Ω_data × Ω ↦ A (Z p.1) p.2)
      (P_data.prod P_alg) :=
  isValidPValue_conformalRankPValue
    (hA_meas.comp_aemeasurable (hZ_meas.prodMap aemeasurable_id))
    (isExchangeable_prod_of_isPermEquivariantInJointDist hA_meas hA_eqv hZ_meas hZ)

/-- Ambient-space rank $p$-value validity from permutation equivariance in joint distribution of
$A$, exchangeability of $Z$, `HasLaw W P_alg P`, and `IndepFun Z W P`. -/
theorem isValidPValue_conformalRankPValue_of_isPermEquivariantInJointDist {N : ℕ}
    {Ω₀ 𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω₀] [MeasurableSpace 𝒵] [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮]
    {P : Measure Ω₀} {P_alg : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P_alg]
    {A : (Fin (N + 1) → 𝒵) → Ω → Fin (N + 1) → 𝒮}
    (hA_meas : Measurable (Function.uncurry A))
    (hA_eqv : IsPermEquivariantInJointDist A P_alg)
    {Z : Ω₀ → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z P) (hZ : IsExchangeable Z P)
    {W : Ω₀ → Ω} (hW : HasLaw W P_alg P) (hindep : IndepFun Z W P) :
    IsValidPValue (conformalRankPValue fun ω₀ ↦ A (Z ω₀) (W ω₀)) P :=
  isValidPValue_conformalRankPValue
    (hA_meas.comp_aemeasurable (hZ_meas.prodMk hW.aemeasurable))
    (isExchangeable_of_isPermEquivariantInJointDist hA_meas hA_eqv hZ_meas hZ hW hindep)

/-! ### 3. Symmetry and Independence Classes for Stochastic Non-Conformity Scores -/

/-- Distributional permutation symmetry of a randomized training algorithm
$\mathcal{A} : \mathcal{Z}^N \to \Omega \to \mathcal{H}$ across permutations $\sigma \in S_N$. -/
def IsRandomizedAlgSymmetric {N : ℕ} {𝒵 Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (𝒜 : (Fin N → 𝒵) → Ω → ℋ) (P_alg : Measure Ω) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (u : Fin N → 𝒵),
    Measure.map (𝒜 (fun k ↦ u (σ k))) P_alg = Measure.map (𝒜 u) P_alg
/-- Definitional unfolding of `IsRandomizedAlgSymmetric`. -/
lemma isRandomizedAlgSymmetric_def {N : ℕ} {𝒵 Ω ℋ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ℋ] (𝒜 : (Fin N → 𝒵) → Ω → ℋ) (P_alg : Measure Ω) :
    IsRandomizedAlgSymmetric 𝒜 P_alg =
      (∀ (σ : Equiv.Perm (Fin N)) (u : Fin N → 𝒵),
        Measure.map (𝒜 (fun k ↦ u (σ k))) P_alg = Measure.map (𝒜 u) P_alg) := rfl
/-- Characterization of `IsRandomizedAlgSymmetric`. -/
@[simp, grind =]
lemma isRandomizedAlgSymmetric_iff {N : ℕ} {𝒵 Ω ℋ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ℋ] {𝒜 : (Fin N → 𝒵) → Ω → ℋ} {P_alg : Measure Ω} :
    IsRandomizedAlgSymmetric 𝒜 P_alg ↔
      ∀ (σ : Equiv.Perm (Fin N)) (u : Fin N → 𝒵),
        Measure.map (𝒜 (fun k ↦ u (σ k))) P_alg = Measure.map (𝒜 u) P_alg := Iff.rfl

/-- Stochastic score family induced by training a randomized algorithm $\mathcal{A}$ on the first
$N$ data entries and evaluating `evalScore` at the $(N+1)$-st entry. -/
def scoreOfRandomizedAlg {N : ℕ} {𝒵 Ω ℋ 𝒮 : Type*} (𝒜 : (Fin N → 𝒵) → Ω → ℋ)
    (evalScore : ℋ → 𝒵 → 𝒮) : StochasticScoreFamily N 𝒵 Ω 𝒮 :=
  fun _ z ω ↦ evalScore (𝒜 (Fin.init z) ω) (z (Fin.last N))
/-- Definitional unfolding of `scoreOfRandomizedAlg`. -/
lemma scoreOfRandomizedAlg_def {N : ℕ} {𝒵 Ω ℋ 𝒮 : Type*} (𝒜 : (Fin N → 𝒵) → Ω → ℋ)
    (evalScore : ℋ → 𝒵 → 𝒮) :
    scoreOfRandomizedAlg 𝒜 evalScore =
      fun _ z ω ↦ evalScore (𝒜 (Fin.init z) ω) (z (Fin.last N)) := rfl
/-- Pointwise evaluation of `scoreOfRandomizedAlg`. -/
@[simp, grind =]
lemma scoreOfRandomizedAlg_apply {N : ℕ} {𝒵 Ω ℋ 𝒮 : Type*} (𝒜 : (Fin N → 𝒵) → Ω → ℋ)
    (evalScore : ℋ → 𝒵 → 𝒮) (i : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (ω : Ω) :
    scoreOfRandomizedAlg 𝒜 evalScore i z ω =
      evalScore (𝒜 (Fin.init z) ω) (z (Fin.last N)) := rfl

/-- Class `D`: permutation invariance in marginal distribution across coordinates $i, j$ and
first-$N$ permutations $\sigma \in S_N$. -/
def IsPermInvariantInDist {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) : Prop :=
  ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
    Measure.map (T i z) P_alg = Measure.map (T j (permuteFirstN σ z)) P_alg
/-- Definitional unfolding of `IsPermInvariantInDist`. -/
lemma isPermInvariantInDist_def {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) :
    IsPermInvariantInDist T P_alg =
      (∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
        Measure.map (T i z) P_alg = Measure.map (T j (permuteFirstN σ z)) P_alg) := rfl
/-- Characterization of `IsPermInvariantInDist`. -/
@[simp, grind =]
lemma isPermInvariantInDist_iff {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} :
    IsPermInvariantInDist T P_alg ↔
      ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
        Measure.map (T i z) P_alg = Measure.map (T j (permuteFirstN σ z)) P_alg := Iff.rfl

/-- Distributional symmetry of a randomized training algorithm $\mathcal{A}$ implies permutation
invariance in distribution (`IsPermInvariantInDist`) of `scoreOfRandomizedAlg 𝒜 evalScore`. -/
theorem IsRandomizedAlgSymmetric.isPermInvariantInDist_scoreOfRandomizedAlg {N : ℕ}
    {𝒵 Ω ℋ 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ] [MeasurableSpace 𝒮]
    {𝒜 : (Fin N → 𝒵) → Ω → ℋ} {P_alg : Measure Ω} (h𝒜 : IsRandomizedAlgSymmetric 𝒜 P_alg)
    (h𝒜_meas : ∀ u, Measurable (𝒜 u)) {evalScore : ℋ → 𝒵 → 𝒮}
    (heval_meas : ∀ z₀, Measurable (fun h ↦ evalScore h z₀)) :
    IsPermInvariantInDist (scoreOfRandomizedAlg 𝒜 evalScore) P_alg := by
  intro i j z σ
  have hinit : Fin.init (permuteFirstN σ z) = fun k ↦ Fin.init z (σ k) := by
    ext k; simp [Fin.init]
  have hcomp₁ : scoreOfRandomizedAlg 𝒜 evalScore i z =
      (fun h ↦ evalScore h (z (Fin.last N))) ∘ 𝒜 (Fin.init z) := rfl
  have hcomp₂ : scoreOfRandomizedAlg 𝒜 evalScore j (permuteFirstN σ z) =
      (fun h ↦ evalScore h (z (Fin.last N))) ∘ 𝒜 (fun k ↦ Fin.init z (σ k)) := by
    ext ω; simp [hinit]
  rw [hcomp₁, hcomp₂, ← Measure.map_map (heval_meas _) (h𝒜_meas _),
    ← Measure.map_map (heval_meas _) (h𝒜_meas _), h𝒜 σ (Fin.init z)]

/-- Class `DT`: deterministic permutation invariance, requiring $(P_{\mathrm{alg}} \otimes
P_{\mathrm{alg}})$-almost-sure equality $T_i(z; \omega) = T_j(\mathrm{permuteFirstN}\,\sigma\,z;
\omega')$. -/
def IsDetPermInvariant {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) : Prop :=
  ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
    ∀ᵐ p ∂(P_alg.prod P_alg), T i z p.1 = T j (permuteFirstN σ z) p.2
/-- Definitional unfolding of `IsDetPermInvariant`. -/
lemma isDetPermInvariant_def {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) :
    IsDetPermInvariant T P_alg =
      (∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
        ∀ᵐ p ∂(P_alg.prod P_alg), T i z p.1 = T j (permuteFirstN σ z) p.2) := rfl
/-- Characterization of `IsDetPermInvariant`. -/
@[simp, grind =]
lemma isDetPermInvariant_iff {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} :
    IsDetPermInvariant T P_alg ↔
      ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
        ∀ᵐ p ∂(P_alg.prod P_alg), T i z p.1 = T j (permuteFirstN σ z) p.2 := Iff.rfl

/-- Characterization of `IsDetPermInvariant` on a probability space via existence of a
deterministic first-$N$ permutation-invariant function $t : \mathcal{Z}^{N+1} \to \mathcal{S}$ with
which every $T_i(z; \cdot)$ agrees $P_{\mathrm{alg}}$-almost everywhere. -/
theorem isDetPermInvariant_iff_exists_isFirstNPermInvariant {N : ℕ} {𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace Ω] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_alg] :
    IsDetPermInvariant T P_alg ↔
      ∃ t : (Fin (N + 1) → 𝒵) → 𝒮,
        IsFirstNPermInvariant t ∧ ∀ i z, ∀ᵐ ω ∂P_alg, T i z ω = t z := by
  have hne : (ae P_alg).NeBot := ae_neBot.mpr (NeZero.ne P_alg)
  refine ⟨fun hDT ↦ ?_, fun ⟨t, ht_inv, ht_ae⟩ i j z σ ↦ ?_⟩
  · have hex (z : Fin (N + 1) → 𝒵) : ∃ s : 𝒮, ∀ᵐ ω ∂P_alg, T 0 z ω = s := by
      have h00 : ∀ᵐ p ∂(P_alg.prod P_alg), T 0 z p.1 = T 0 z p.2 := by
        simpa [permuteFirstN_one] using hDT 0 0 z 1
      obtain ⟨ω₁, hω₁⟩ := (Measure.ae_ae_of_ae_prod h00).exists
      exact ⟨T 0 z ω₁, hω₁.mono fun _ h ↦ h.symm⟩
    let t : (Fin (N + 1) → 𝒵) → 𝒮 := fun z ↦ (hex z).choose
    have ht0 (z : Fin (N + 1) → 𝒵) : ∀ᵐ ω ∂P_alg, T 0 z ω = t z := (hex z).choose_spec
    refine ⟨t, fun σ z ↦ ?_, fun i z ↦ ?_⟩
    · have hσ := Measure.ae_ae_of_ae_prod (hDT 0 0 z σ)
      obtain ⟨ω₁, hω₁_t, hω₁_σ⟩ := ((ht0 z).and hσ).exists
      obtain ⟨ω₂, hω₂_σ, hω₂_t⟩ := (hω₁_σ.and (ht0 (permuteFirstN σ z))).exists
      exact (hω₂_t.symm.trans hω₂_σ.symm).trans hω₁_t
    · have hi0 : ∀ᵐ p ∂(P_alg.prod P_alg), T i z p.1 = T 0 z p.2 := by
        simpa [permuteFirstN_one] using hDT i 0 z 1
      filter_upwards [Measure.ae_ae_of_ae_prod hi0] with ω₁ hω₁
      obtain ⟨ω₂, h₁, h₂⟩ := (hω₁.and (ht0 z)).exists
      exact h₁.trans h₂
  · have h₁ : ∀ᵐ p ∂(P_alg.prod P_alg), T i z p.1 = t z :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ht_ae i z)
    have h₂ : ∀ᵐ p ∂(P_alg.prod P_alg), T j (permuteFirstN σ z) p.2 = t (permuteFirstN σ z) :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ht_ae j (permuteFirstN σ z))
    filter_upwards [h₁, h₂] with p hp₁ hp₂
    rw [hp₁, hp₂, ht_inv σ z]

/-- Symmetrization $\frac{1}{N!}\sum_{\sigma \in S_N} f(\mathrm{permuteFirstN}\,\sigma\,z)$ of a
deterministic real-valued score function $f : \mathcal{Z}^{N+1} \to \mathbb{R}$ over $S_N$. -/
noncomputable def firstNSymmetrize {N : ℕ} {𝒵 : Type*} (f : (Fin (N + 1) → 𝒵) → ℝ)
    (z : Fin (N + 1) → 𝒵) : ℝ :=
  ((Nat.factorial N : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin N), f (permuteFirstN σ z)
/-- Definitional unfolding of `firstNSymmetrize`. -/
lemma firstNSymmetrize_def {N : ℕ} {𝒵 : Type*} (f : (Fin (N + 1) → 𝒵) → ℝ) :
    firstNSymmetrize f = fun z ↦
      ((Nat.factorial N : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin N), f (permuteFirstN σ z) := rfl
/-- Pointwise evaluation of `firstNSymmetrize`. -/
@[simp, grind =]
lemma firstNSymmetrize_apply {N : ℕ} {𝒵 : Type*} (f : (Fin (N + 1) → 𝒵) → ℝ)
    (z : Fin (N + 1) → 𝒵) :
    firstNSymmetrize f z =
      ((Nat.factorial N : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin N), f (permuteFirstN σ z) := rfl

/-- First-$N$ permutation invariance of `firstNSymmetrize f`. -/
theorem isFirstNPermInvariant_firstNSymmetrize {N : ℕ} {𝒵 : Type*}
    (f : (Fin (N + 1) → 𝒵) → ℝ) : IsFirstNPermInvariant (firstNSymmetrize f) := by
  intro τ z
  simp only [firstNSymmetrize_apply, ← permuteFirstN_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) fun ρ ↦ f (permuteFirstN ρ z)

/-- Deterministic permutation invariance (`IsDetPermInvariant`) of the constant-in-$\omega$ score
family induced by `firstNSymmetrize f`. -/
theorem isDetPermInvariant_const_firstNSymmetrize {N : ℕ} {𝒵 Ω : Type*} [MeasurableSpace Ω]
    (f : (Fin (N + 1) → 𝒵) → ℝ) (P_alg : Measure Ω) :
    IsDetPermInvariant (fun _ z (_ : Ω) ↦ firstNSymmetrize f z) P_alg := fun _ _ z σ ↦
  Eventually.of_forall fun _ ↦ (isFirstNPermInvariant_firstNSymmetrize f σ z).symm

/-- Measurability of `firstNSymmetrize f` for measurable $f$. -/
theorem measurable_firstNSymmetrize {N : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {f : (Fin (N + 1) → 𝒵) → ℝ} (hf : Measurable f) :
    Measurable (firstNSymmetrize f) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦
    hf.comp (measurable_permuteFirstN σ))

/-- Class `AS`: almost-sure permutation invariance on the diagonal $\omega \in \Omega$, requiring
$P_{\mathrm{alg}}$-almost-sure equality $T_i(z; \omega) = T_j(\mathrm{permuteFirstN}\,\sigma\,z;
\omega)$. -/
def IsASPermInvariant {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) : Prop :=
  ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
    ∀ᵐ ω ∂P_alg, T i z ω = T j (permuteFirstN σ z) ω
/-- Definitional unfolding of `IsASPermInvariant`. -/
lemma isASPermInvariant_def {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) :
    IsASPermInvariant T P_alg =
      (∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
        ∀ᵐ ω ∂P_alg, T i z ω = T j (permuteFirstN σ z) ω) := rfl
/-- Characterization of `IsASPermInvariant`. -/
@[simp, grind =]
lemma isASPermInvariant_iff {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} :
    IsASPermInvariant T P_alg ↔
      ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
        ∀ᵐ ω ∂P_alg, T i z ω = T j (permuteFirstN σ z) ω := Iff.rfl

/-- Class `I&D`: permutation invariance in distribution together with mutual independence of the
leave-one-out score evaluations $\{T_i(z_{-i}, z_i; \cdot)\}_{i=1}^{N+1}$ under
$P_{\mathrm{alg}}$. -/
def IsIndepPermInvariantInDist {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) : Prop :=
  IsPermInvariantInDist T P_alg ∧
    ∀ z : Fin (N + 1) → 𝒵,
      ProbabilityTheory.iIndepFun (fun i ω ↦ T i (leaveOneOutVec z i) ω) P_alg
/-- Definitional unfolding of `IsIndepPermInvariantInDist`. -/
lemma isIndepPermInvariantInDist_def {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (P_alg : Measure Ω) :
    IsIndepPermInvariantInDist T P_alg =
      (IsPermInvariantInDist T P_alg ∧
        ∀ z : Fin (N + 1) → 𝒵,
          ProbabilityTheory.iIndepFun (fun i ω ↦ T i (leaveOneOutVec z i) ω) P_alg) := rfl
/-- Characterization of `IsIndepPermInvariantInDist`. -/
@[simp, grind =]
lemma isIndepPermInvariantInDist_iff {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} :
    IsIndepPermInvariantInDist T P_alg ↔
      IsPermInvariantInDist T P_alg ∧
        ∀ z : Fin (N + 1) → 𝒵,
          ProbabilityTheory.iIndepFun (fun i ω ↦ T i (leaveOneOutVec z i) ω) P_alg := Iff.rfl

/-! ### 4. Conditional Independence and Permutation Invariance in Distribution (`CI&D`) -/

/-- Conditional distributional permutation symmetry of $T$ given a conditioning variable
$C : \Omega \to \Gamma$: for all $i, j, z, \sigma$ and measurable $B \subseteq \mathcal{S}$, the
conditional probabilities $P_{\mathrm{alg}}(T_i(z) \in B \mid C)$ and
$P_{\mathrm{alg}}(T_j(\mathrm{permuteFirstN}\,\sigma\,z) \in B \mid C)$ agree almost surely. -/
def CondSymmGiven {N : ℕ} {𝒵 Ω 𝒮 Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [mΓ : MeasurableSpace Γ] (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (C : Ω → Γ)
    (P_alg : Measure Ω) : Prop :=
  ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)) (B : Set 𝒮),
    MeasurableSet B →
      P_alg⟦{ω | T i z ω ∈ B} | mΓ.comap C⟧ =ᵐ[P_alg]
        P_alg⟦{ω | T j (permuteFirstN σ z) ω ∈ B} | mΓ.comap C⟧
/-- Definitional unfolding of `CondSymmGiven`. -/
lemma condSymmGiven_def {N : ℕ} {𝒵 Ω 𝒮 Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [mΓ : MeasurableSpace Γ] (T : StochasticScoreFamily N 𝒵 Ω 𝒮) (C : Ω → Γ)
    (P_alg : Measure Ω) :
    CondSymmGiven T C P_alg =
      (∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)) (B : Set 𝒮),
        MeasurableSet B →
          P_alg⟦{ω | T i z ω ∈ B} | mΓ.comap C⟧ =ᵐ[P_alg]
            P_alg⟦{ω | T j (permuteFirstN σ z) ω ∈ B} | mΓ.comap C⟧) := rfl
/-- Characterization of `CondSymmGiven`. -/
@[simp, grind =]
lemma condSymmGiven_iff {N : ℕ} {𝒵 Ω 𝒮 Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [mΓ : MeasurableSpace Γ] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {C : Ω → Γ}
    {P_alg : Measure Ω} :
    CondSymmGiven T C P_alg ↔
      ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)) (B : Set 𝒮),
        MeasurableSet B →
          P_alg⟦{ω | T i z ω ∈ B} | mΓ.comap C⟧ =ᵐ[P_alg]
            P_alg⟦{ω | T j (permuteFirstN σ z) ω ∈ B} | mΓ.comap C⟧ := Iff.rfl

/-- Conditional mutual independence of the leave-one-out score evaluations
$\{T_i(z_{-i}, z_i; \cdot)\}_{i=1}^{N+1}$ given $C : \Omega \to \Gamma$ under
$P_{\mathrm{alg}}$. -/
def CondIndepLeaveOneOutGiven {N : ℕ} {𝒵 Ω 𝒮 Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [mΓ : MeasurableSpace Γ] (T : StochasticScoreFamily N 𝒵 Ω 𝒮)
    (C : Ω → Γ) (P_alg : Measure Ω) : Prop :=
  ∀ (z : Fin (N + 1) → 𝒵) (s : Finset (Fin (N + 1))) (B : Fin (N + 1) → Set 𝒮),
    (∀ i ∈ s, MeasurableSet (B i)) →
      P_alg⟦⋂ i ∈ s, {ω | T i (leaveOneOutVec z i) ω ∈ B i} | mΓ.comap C⟧ =ᵐ[P_alg]
        ∏ i ∈ s, P_alg⟦{ω | T i (leaveOneOutVec z i) ω ∈ B i} | mΓ.comap C⟧
/-- Definitional unfolding of `CondIndepLeaveOneOutGiven`. -/
lemma condIndepLeaveOneOutGiven_def {N : ℕ} {𝒵 Ω 𝒮 Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [mΓ : MeasurableSpace Γ] (T : StochasticScoreFamily N 𝒵 Ω 𝒮)
    (C : Ω → Γ) (P_alg : Measure Ω) :
    CondIndepLeaveOneOutGiven T C P_alg =
      (∀ (z : Fin (N + 1) → 𝒵) (s : Finset (Fin (N + 1))) (B : Fin (N + 1) → Set 𝒮),
        (∀ i ∈ s, MeasurableSet (B i)) →
          P_alg⟦⋂ i ∈ s, {ω | T i (leaveOneOutVec z i) ω ∈ B i} | mΓ.comap C⟧ =ᵐ[P_alg]
            ∏ i ∈ s, P_alg⟦{ω | T i (leaveOneOutVec z i) ω ∈ B i} | mΓ.comap C⟧) := rfl
/-- Characterization of `CondIndepLeaveOneOutGiven`. -/
@[simp, grind =]
lemma condIndepLeaveOneOutGiven_iff {N : ℕ} {𝒵 Ω 𝒮 Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [mΓ : MeasurableSpace Γ] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {C : Ω → Γ} {P_alg : Measure Ω} :
    CondIndepLeaveOneOutGiven T C P_alg ↔
      ∀ (z : Fin (N + 1) → 𝒵) (s : Finset (Fin (N + 1))) (B : Fin (N + 1) → Set 𝒮),
        (∀ i ∈ s, MeasurableSet (B i)) →
          P_alg⟦⋂ i ∈ s, {ω | T i (leaveOneOutVec z i) ω ∈ B i} | mΓ.comap C⟧ =ᵐ[P_alg]
            ∏ i ∈ s, P_alg⟦{ω | T i (leaveOneOutVec z i) ω ∈ B i} | mΓ.comap C⟧ := Iff.rfl

/-- Class `CI&D`: conditional independence and permutation invariance in distribution, asserting
the existence of a measurable conditioning variable $C : \Omega \to \Gamma$ satisfying both
`CondSymmGiven T C P_alg` and `CondIndepLeaveOneOutGiven T C P_alg`. -/
def IsCondIndepPermInvariantInDist.{u} {N : ℕ} {𝒵 : Type*} {Ω : Type u} {𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] (T : StochasticScoreFamily N 𝒵 Ω 𝒮)
    (P_alg : Measure Ω) : Prop :=
  ∃ (Γ : Type u) (mΓ : MeasurableSpace Γ) (C : Ω → Γ),
    @Measurable Ω Γ _ mΓ C ∧
      @CondSymmGiven N 𝒵 Ω 𝒮 Γ _ _ mΓ T C P_alg ∧
      @CondIndepLeaveOneOutGiven N 𝒵 Ω 𝒮 Γ _ _ mΓ T C P_alg
/-- Definitional unfolding of `IsCondIndepPermInvariantInDist`. -/
lemma isCondIndepPermInvariantInDist_def.{u} {N : ℕ} {𝒵 : Type*} {Ω : Type u} {𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] (T : StochasticScoreFamily N 𝒵 Ω 𝒮)
    (P_alg : Measure Ω) :
    IsCondIndepPermInvariantInDist T P_alg =
      (∃ (Γ : Type u) (mΓ : MeasurableSpace Γ) (C : Ω → Γ),
        @Measurable Ω Γ _ mΓ C ∧
          @CondSymmGiven N 𝒵 Ω 𝒮 Γ _ _ mΓ T C P_alg ∧
          @CondIndepLeaveOneOutGiven N 𝒵 Ω 𝒮 Γ _ _ mΓ T C P_alg) := rfl
/-- Characterization of `IsCondIndepPermInvariantInDist`. -/
@[simp, grind =]
lemma isCondIndepPermInvariantInDist_iff.{u} {N : ℕ} {𝒵 : Type*} {Ω : Type u} {𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {P_alg : Measure Ω} :
    IsCondIndepPermInvariantInDist T P_alg ↔
      ∃ (Γ : Type u) (mΓ : MeasurableSpace Γ) (C : Ω → Γ),
        @Measurable Ω Γ _ mΓ C ∧
          @CondSymmGiven N 𝒵 Ω 𝒮 Γ _ _ mΓ T C P_alg ∧
          @CondIndepLeaveOneOutGiven N 𝒵 Ω 𝒮 Γ _ _ mΓ T C P_alg := Iff.rfl

/-- Universe-polymorphic constructor for `IsCondIndepPermInvariantInDist`, transporting an
arbitrary measurable conditioning map $C : \Omega \to \Gamma$ in any universe to
$(\Omega, m_\Gamma.\mathrm{comap}\,C, \mathrm{id})$. -/
theorem IsCondIndepPermInvariantInDist.of_witness.{u, v} {N : ℕ} {𝒵 : Type*} {Ω : Type u}
    {𝒮 : Type*} {Γ : Type v} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [mΓ : MeasurableSpace Γ] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω}
    (C : Ω → Γ) (hC : Measurable C) (hsymm : CondSymmGiven T C P_alg)
    (hindep : CondIndepLeaveOneOutGiven T C P_alg) :
    IsCondIndepPermInvariantInDist T P_alg := by
  refine ⟨Ω, mΓ.comap C, id, ?_, ?_, ?_⟩
  · rw [measurable_iff_comap_le, MeasurableSpace.comap_id]; exact hC.comap_le
  · simpa only [CondSymmGiven, MeasurableSpace.comap_id] using hsymm
  · simpa only [CondIndepLeaveOneOutGiven, MeasurableSpace.comap_id] using hindep

private lemma integral_indicator_const_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real E := by
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]

private lemma setIntegral_condExp_preimage_indicator {Ω 𝒮 Γ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [mΓ : MeasurableSpace Γ] {P_alg : Measure Ω} [IsFiniteMeasure P_alg]
    {C : Ω → Γ} (hC : Measurable C) {Y : Ω → 𝒮} (hY : Measurable Y)
    {A : Set Γ} (hA : MeasurableSet A) {B : Set 𝒮} (hB : MeasurableSet B) :
    ∫ ω in C ⁻¹' A, (P_alg⟦{ω' | Y ω' ∈ B} | mΓ.comap C⟧) ω ∂P_alg =
      P_alg.real (C ⁻¹' A ∩ Y ⁻¹' B) := by
  have hm : mΓ.comap C ≤ mΩ := hC.comap_le
  have hS : MeasurableSet[mΓ.comap C] (C ⁻¹' A) := ⟨A, hA, rfl⟩
  have hYB : MeasurableSet {ω | Y ω ∈ B} := hY hB
  have hint : Integrable ({ω | Y ω ∈ B}.indicator fun _ ↦ (1 : ℝ)) P_alg :=
    (integrable_const (1 : ℝ)).indicator hYB
  rw [setIntegral_condExp hm hint hS, integral_indicator_const_one hYB,
    measureReal_restrict_apply hYB, Set.inter_comm]
  rfl

private lemma forall_condExp_preimage_ae_eq_iff_map_prod_eq {Ω 𝒮 Γ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒮] [mΓ : MeasurableSpace Γ]
    {P_alg : Measure Ω} [IsFiniteMeasure P_alg] {C : Ω → Γ} (hC : Measurable C)
    {Y₁ Y₂ : Ω → 𝒮} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) :
    (∀ B : Set 𝒮, MeasurableSet B →
      P_alg⟦{ω | Y₁ ω ∈ B} | mΓ.comap C⟧ =ᵐ[P_alg]
        P_alg⟦{ω | Y₂ ω ∈ B} | mΓ.comap C⟧) ↔
      P_alg.map (fun ω ↦ (C ω, Y₁ ω)) = P_alg.map (fun ω ↦ (C ω, Y₂ ω)) := by
  have hm : mΓ.comap C ≤ mΩ := hC.comap_le
  rw [Measure.ext_prod_iff]
  refine ⟨fun h {A B} hA hB ↦ ?_, fun hrect B hB ↦ ?_⟩
  · rw [Measure.map_apply (hC.prodMk hY₁) (hA.prod hB),
      Measure.map_apply (hC.prodMk hY₂) (hA.prod hB), mk_preimage_prod, mk_preimage_prod]
    have hint_eq : ∫ ω in C ⁻¹' A, (P_alg⟦{ω' | Y₁ ω' ∈ B} | mΓ.comap C⟧) ω ∂P_alg =
        ∫ ω in C ⁻¹' A, (P_alg⟦{ω' | Y₂ ω' ∈ B} | mΓ.comap C⟧) ω ∂P_alg :=
      integral_congr_ae (ae_restrict_of_ae (h B hB))
    rw [setIntegral_condExp_preimage_indicator hC hY₁ hA hB,
      setIntegral_condExp_preimage_indicator hC hY₂ hA hB] at hint_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hint_eq
  · refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
      (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
      stronglyMeasurable_condExp.aestronglyMeasurable
    rintro S ⟨A, hA, rfl⟩ _
    rw [setIntegral_condExp_preimage_indicator hC hY₁ hA hB,
      setIntegral_condExp_preimage_indicator hC hY₂ hA hB]
    have h_eq := hrect hA hB
    rw [Measure.map_apply (hC.prodMk hY₁) (hA.prod hB),
      Measure.map_apply (hC.prodMk hY₂) (hA.prod hB), mk_preimage_prod, mk_preimage_prod] at h_eq
    simp only [measureReal_def, h_eq]

/-- On a finite measure space, `CondSymmGiven T C P_alg` is equivalent to equality of the joint
pushforward laws of $(C, T_i(z))$ and $(C, T_j(\mathrm{permuteFirstN}\,\sigma\,z))$ for all
$i, j, z, \sigma$. -/
theorem condSymmGiven_iff_map_prod_eq {N : ℕ} {𝒵 Ω 𝒮 Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [mΓ : MeasurableSpace Γ] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {C : Ω → Γ} {P_alg : Measure Ω} [IsFiniteMeasure P_alg] (hC : Measurable C)
    (hT : ∀ i z, Measurable (T i z)) :
    CondSymmGiven T C P_alg ↔
      ∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
        P_alg.map (fun ω ↦ (C ω, T i z ω)) =
          P_alg.map (fun ω ↦ (C ω, T j (permuteFirstN σ z) ω)) := by
  rw [condSymmGiven_iff]
  exact forall₄_congr fun i j z σ ↦
    forall_condExp_preimage_ae_eq_iff_map_prod_eq hC (hT i z) (hT j (permuteFirstN σ z))

/-- On standard Borel spaces $\Omega$ and $\mathcal{S}$ with nonempty $\mathcal{S}$,
`IsCondIndepPermInvariantInDist` is equivalent to almost-everywhere equality of regular conditional
distributions `ProbabilityTheory.condDistrib` together with conditional mutual independence
`ProbabilityTheory.iCondIndepFun`. -/
theorem isCondIndepPermInvariantInDist_iff_condDistrib_iCondIndepFun.{u} {N : ℕ}
    {𝒵 : Type*} {Ω : Type u} {𝒮 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} [IsProbabilityMeasure P_alg]
    (hT : ∀ i z, Measurable (T i z)) :
    IsCondIndepPermInvariantInDist T P_alg ↔
      ∃ (Γ : Type u) (mΓ : MeasurableSpace Γ) (C : Ω → Γ) (hC : @Measurable Ω Γ _ mΓ C),
        (∀ (i j : Fin (N + 1)) (z : Fin (N + 1) → 𝒵) (σ : Equiv.Perm (Fin N)),
          @ProbabilityTheory.condDistrib Ω Γ 𝒮 _ _ _ _ mΓ (T i z) C P_alg _ =ᵐ[
            @Measure.map Ω Γ _ mΓ C P_alg]
            @ProbabilityTheory.condDistrib Ω Γ 𝒮 _ _ _ _ mΓ
              (T j (permuteFirstN σ z)) C P_alg _) ∧
        (∀ z : Fin (N + 1) → 𝒵,
          @ProbabilityTheory.iCondIndepFun Ω (Fin (N + 1)) (mΓ.comap C) _ _ hC.comap_le
            (fun _ ↦ 𝒮) _ (fun i ω ↦ T i (leaveOneOutVec z i) ω) P_alg _) := by
  rw [isCondIndepPermInvariantInDist_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨Γ, mΓ, C, hC, hsymm, hindep⟩
    let _ : MeasurableSpace Γ := mΓ
    refine ⟨Γ, mΓ, C, hC, ?_, ?_⟩
    · intro i j z σ
      have hmap := (condSymmGiven_iff_map_prod_eq hC hT).mp hsymm i j z σ
      rw [condDistrib_ae_eq_iff_measure_eq_compProd hC.aemeasurable (hT i z).aemeasurable,
        compProd_map_condDistrib hC.aemeasurable (hT j (permuteFirstN σ z)).aemeasurable]
      exact hmap
    · intro z
      rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ ↦ inferInstance)
        (fun i ω ↦ T i (leaveOneOutVec z i) ω) (fun i ↦ hT i (leaveOneOutVec z i))]
      exact fun s B hB ↦ hindep z s B hB
  · rintro ⟨Γ, mΓ, C, hC, hcd, hci⟩
    let _ : MeasurableSpace Γ := mΓ
    refine ⟨Γ, mΓ, C, hC, ?_, ?_⟩
    · rw [condSymmGiven_iff_map_prod_eq hC hT]
      intro i j z σ
      have h_eq := (condDistrib_ae_eq_iff_measure_eq_compProd hC.aemeasurable
        (hT i z).aemeasurable _).mp (hcd i j z σ)
      rwa [compProd_map_condDistrib hC.aemeasurable
        (hT j (permuteFirstN σ z)).aemeasurable] at h_eq
    · intro z s B hB
      exact (iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ ↦ inferInstance)
        (fun i ω ↦ T i (leaveOneOutVec z i) ω) (fun i ↦ hT i (leaveOneOutVec z i))).mp
          (hci z) s hB

/-! ### 5. Inclusion Hierarchy Among the Five Symmetry and Independence Classes -/

private lemma iIndepFun_const_family {ι Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ι → 𝒮) :
    ProbabilityTheory.iIndepFun (fun i (_ : Ω) ↦ c i) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h_all : ∀ i ∈ S, c i ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ c i) ⁻¹' sets i) = Set.univ := by
      ext ω; simp only [mem_iInter, mem_preimage, mem_univ, iff_true]; exact h_all
    rw [hinter, measure_univ]
    symm
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hpre : ((fun _ : Ω ↦ c i) ⁻¹' sets i) = Set.univ := by ext; simp [h_all i hi]
    rw [hpre, measure_univ]
  · push Not at h_all
    obtain ⟨i₀, hi₀S, hi₀_not⟩ := h_all
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ c i) ⁻¹' sets i) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hi₀S, hi₀_not⟩
    have hpre₀ : ((fun _ : Ω ↦ c i₀) ⁻¹' sets i₀) = ∅ := by ext; simp [hi₀_not]
    rw [hinter, measure_empty]
    symm
    exact Finset.prod_eq_zero hi₀S (by rw [hpre₀, measure_empty])

/-- Inclusion `DT ⊆ AS`: deterministic permutation invariance implies almost-sure permutation
invariance on a probability space. -/
theorem IsDetPermInvariant.isASPermInvariant {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} [IsProbabilityMeasure P_alg]
    (hDT : IsDetPermInvariant T P_alg) : IsASPermInvariant T P_alg := by
  obtain ⟨t, ht_inv, ht_ae⟩ := isDetPermInvariant_iff_exists_isFirstNPermInvariant.mp hDT
  intro i j z σ
  filter_upwards [ht_ae i z, ht_ae j (permuteFirstN σ z)] with ω h₁ h₂
  rw [h₁, h₂, ht_inv σ z]

/-- Inclusion `DT ⊆ I&D`: deterministic permutation invariance implies permutation invariance in
distribution and mutual independence of leave-one-out score evaluations. -/
theorem IsDetPermInvariant.isIndepPermInvariantInDist {N : ℕ} {𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {P_alg : Measure Ω} [IsProbabilityMeasure P_alg] (hDT : IsDetPermInvariant T P_alg) :
    IsIndepPermInvariantInDist T P_alg := by
  obtain ⟨t, ht_inv, ht_ae⟩ := isDetPermInvariant_iff_exists_isFirstNPermInvariant.mp hDT
  refine ⟨fun i j z σ ↦ ?_, fun z ↦ ?_⟩
  · rw [Measure.map_congr (ht_ae i z), Measure.map_congr (ht_ae j (permuteFirstN σ z)),
      ht_inv σ z]
  · refine (iIndepFun_congr fun i ↦ (ht_ae i (leaveOneOutVec z i)).mono fun _ h ↦ h.symm).mp ?_
    exact iIndepFun_const_family fun i ↦ t (leaveOneOutVec z i)

/-- Combined inclusion `DT ⊆ AS ∩ I&D`. -/
theorem IsDetPermInvariant.isASPermInvariant_and_isIndepPermInvariantInDist {N : ℕ}
    {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} [IsProbabilityMeasure P_alg]
    (hDT : IsDetPermInvariant T P_alg) :
    IsASPermInvariant T P_alg ∧ IsIndepPermInvariantInDist T P_alg :=
  ⟨hDT.isASPermInvariant, hDT.isIndepPermInvariantInDist⟩

/-- Inclusion `AS ⊆ CI&D`, witnessed by conditioning on $C = \mathrm{id}_\Omega$. -/
theorem IsASPermInvariant.isCondIndepPermInvariantInDist {N : ℕ} {𝒵 Ω 𝒮 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {P_alg : Measure Ω} [IsFiniteMeasure P_alg] (hAS : IsASPermInvariant T P_alg)
    (hT : ∀ i z, Measurable (T i z)) :
    IsCondIndepPermInvariantInDist T P_alg := by
  refine IsCondIndepPermInvariantInDist.of_witness (id : Ω → Ω) measurable_id ?_ ?_
  · intro i j z σ B _
    refine condExp_congr_ae ?_
    filter_upwards [hAS i j z σ] with ω hω
    by_cases hBω : T j (permuteFirstN σ z) ω ∈ B <;> simp [Set.indicator, hω, hBω]
  · intro z s B hB
    rw [MeasurableSpace.comap_id]
    have hE (i : Fin (N + 1)) (hi : i ∈ s) :
        MeasurableSet {ω | T i (leaveOneOutVec z i) ω ∈ B i} :=
      hT i (leaveOneOutVec z i) (hB i hi)
    have hInter : MeasurableSet (⋂ i ∈ s, {ω | T i (leaveOneOutVec z i) ω ∈ B i}) :=
      Finset.measurableSet_biInter s hE
    rw [condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator hInter)
      ((integrable_const (1 : ℝ)).indicator hInter)]
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Finset.prod_apply]
    have hfactor (i : Fin (N + 1)) (hi : i ∈ s) :
        (P_alg⟦{ω' | T i (leaveOneOutVec z i) ω' ∈ B i} | mΩ⟧) ω =
          ({ω' | T i (leaveOneOutVec z i) ω' ∈ B i}.indicator fun _ ↦ (1 : ℝ)) ω := by
      rw [condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator (hE i hi))
        ((integrable_const (1 : ℝ)).indicator (hE i hi))]
    rw [Finset.prod_congr rfl hfactor]
    by_cases hmem : ∀ i ∈ s, ω ∈ {ω' | T i (leaveOneOutVec z i) ω' ∈ B i}
    · have hin : ω ∈ ⋂ i ∈ s, {ω' | T i (leaveOneOutVec z i) ω' ∈ B i} :=
        Set.mem_iInter₂.mpr hmem
      rw [indicator_of_mem hin]
      symm
      exact Finset.prod_eq_one fun i hi ↦ indicator_of_mem (hmem i hi) _
    · have hnotin : ω ∉ ⋂ i ∈ s, {ω' | T i (leaveOneOutVec z i) ω' ∈ B i} :=
        fun h ↦ hmem fun i hi ↦ Set.mem_iInter₂.mp h i hi
      push Not at hmem
      obtain ⟨i₀, hi₀, hω₀⟩ := hmem
      rw [indicator_of_notMem hnotin]
      symm
      exact Finset.prod_eq_zero hi₀ (indicator_of_notMem hω₀ _)

private lemma comap_const_unit {Ω : Type*} :
    (inferInstance : MeasurableSpace Unit).comap (fun _ : Ω ↦ ()) = ⊥ := by
  ext s
  simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
  refine ⟨?_, fun h ↦ h.elim (fun hs ↦ ⟨∅, trivial, hs.symm⟩)
    (fun hs ↦ ⟨Set.univ, trivial, hs.symm⟩)⟩
  rintro ⟨t, -, rfl⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact Or.inl rfl
  · rw [Subsingleton.eq_univ_of_nonempty ht]; exact Or.inr rfl

/-- Inclusion `I&D ⊆ CI&D`, witnessed by the non-informative conditioning map
$C(\omega) = ()$. -/
theorem IsIndepPermInvariantInDist.isCondIndepPermInvariantInDist {N : ℕ} {𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {P_alg : Measure Ω} [IsProbabilityMeasure P_alg] (hID : IsIndepPermInvariantInDist T P_alg)
    (hT : ∀ i z, Measurable (T i z)) :
    IsCondIndepPermInvariantInDist T P_alg := by
  refine IsCondIndepPermInvariantInDist.of_witness (fun _ : Ω ↦ ()) measurable_const ?_ ?_
  · intro i j z σ B hB
    have h₁ : MeasurableSet {ω | T i z ω ∈ B} := hT i z hB
    have h₂ : MeasurableSet {ω | T j (permuteFirstN σ z) ω ∈ B} := hT j (permuteFirstN σ z) hB
    rw [comap_const_unit, condExp_bot, condExp_bot,
      integral_indicator_const_one h₁, integral_indicator_const_one h₂]
    have hmap := congr_arg (fun μ : Measure 𝒮 ↦ μ.real B) (hID.1 i j z σ)
    simp only [measureReal_def, Measure.map_apply (hT i z) hB,
      Measure.map_apply (hT j (permuteFirstN σ z)) hB] at hmap
    exact Eventually.of_forall fun _ ↦ hmap
  · intro z s B hB
    rw [comap_const_unit, condExp_bot]
    have hE (i : Fin (N + 1)) (hi : i ∈ s) :
        MeasurableSet {ω | T i (leaveOneOutVec z i) ω ∈ B i} :=
      hT i (leaveOneOutVec z i) (hB i hi)
    have hInter : MeasurableSet (⋂ i ∈ s, {ω | T i (leaveOneOutVec z i) ω ∈ B i}) :=
      Finset.measurableSet_biInter s hE
    rw [integral_indicator_const_one hInter]
    have hind := (hID.2 z).measure_inter_preimage_eq_mul s hB
    have hreal : P_alg.real (⋂ i ∈ s, {ω | T i (leaveOneOutVec z i) ω ∈ B i}) =
        ∏ i ∈ s, P_alg.real {ω | T i (leaveOneOutVec z i) ω ∈ B i} := by
      simp only [measureReal_def, ← ENNReal.toReal_prod]
      exact congr_arg ENNReal.toReal hind
    refine Eventually.of_forall fun ω ↦ ?_
    rw [hreal, Finset.prod_apply]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [condExp_bot, integral_indicator_const_one (hE i hi)]

/-- Combined inclusion `AS ∪ I&D ⊆ CI&D`. -/
theorem isCondIndepPermInvariantInDist_of_or {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_alg]
    (h : IsASPermInvariant T P_alg ∨ IsIndepPermInvariantInDist T P_alg)
    (hT : ∀ i z, Measurable (T i z)) :
    IsCondIndepPermInvariantInDist T P_alg :=
  h.elim (fun hAS ↦ hAS.isCondIndepPermInvariantInDist hT)
    (fun hID ↦ hID.isCondIndepPermInvariantInDist hT)

/-- Inclusion `CI&D ⊆ D`: integrating conditional symmetry over $\Omega$ yields marginal
distributional permutation invariance. -/
theorem IsCondIndepPermInvariantInDist.isPermInvariantInDist {N : ℕ} {𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {P_alg : Measure Ω} [IsFiniteMeasure P_alg]
    (hCID : IsCondIndepPermInvariantInDist T P_alg) (hT : ∀ i z, Measurable (T i z)) :
    IsPermInvariantInDist T P_alg := by
  obtain ⟨Γ, mΓ, C, hC, hsymm, _⟩ := hCID
  let _ : MeasurableSpace Γ := mΓ
  intro i j z σ
  ext B hB
  rw [Measure.map_apply (hT i z) hB, Measure.map_apply (hT j (permuteFirstN σ z)) hB]
  have h₁ := integral_condExp_indicator (μ := P_alg) hC (hT i z hB)
  have h₂ := integral_condExp_indicator (μ := P_alg) hC (hT j (permuteFirstN σ z) hB)
  have hreal : P_alg.real (T i z ⁻¹' B) = P_alg.real (T j (permuteFirstN σ z) ⁻¹' B) :=
    h₁.symm.trans ((integral_congr_ae (hsymm i j z σ B hB)).trans h₂)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-! ### 6. Joint Equivariance of Leave-One-Out Scores and Main Validity Theorem -/

/-- Almost-sure permutation invariance (`IsASPermInvariant`) implies almost-sure permutation
equivariance of `jointScoreAlg T`: for every $\pi \in S_{N+1}$ and $z \in \mathcal{Z}^{N+1}$,
`jointScoreAlg T (z ∘ π) ω = (jointScoreAlg T z ω) ∘ π` for $P_{\mathrm{alg}}$-almost every
$\omega$. -/
theorem IsASPermInvariant.ae_jointScoreAlg_comp_perm {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} (hAS : IsASPermInvariant T P_alg)
    (π : Equiv.Perm (Fin (N + 1))) (z : Fin (N + 1) → 𝒵) :
    ∀ᵐ ω ∂P_alg, jointScoreAlg T (fun i ↦ z (π i)) ω = fun i ↦ jointScoreAlg T z ω (π i) := by
  have hcoord : ∀ i : Fin (N + 1), ∀ᵐ ω ∂P_alg,
      jointScoreAlg T (fun m ↦ z (π m)) ω i = jointScoreAlg T z ω (π i) := by
    intro i
    obtain ⟨σ, hσ⟩ := exists_perm_leaveOneOutVec_comp_perm π i
    exact (hAS (π i) i (leaveOneOutVec z (π i)) σ).mono fun ω h ↦ by
      rw [jointScoreAlg_apply, jointScoreAlg_apply, hσ z, h]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  ext i; exact hω i

private lemma eventuallyEq_finset_prod {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f g : ι → Ω → ℝ} (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∏ i ∈ s, f i) =ᵐ[μ] ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Conditional independence and permutation invariance in distribution (`CI&D`) implies
permutation equivariance in joint distribution of `jointScoreAlg T`. -/
theorem IsCondIndepPermInvariantInDist.isPermEquivariantInJointDist_jointScoreAlg {N : ℕ}
    {𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω} [IsFiniteMeasure P_alg]
    (hCID : IsCondIndepPermInvariantInDist T P_alg) (hT : ∀ i z, Measurable (T i z)) :
    IsPermEquivariantInJointDist (jointScoreAlg T) P_alg := by
  obtain ⟨Γ, mΓ, C, hC, hsymm, hindep⟩ := hCID
  let _ : MeasurableSpace Γ := mΓ
  intro π z
  let zπ : Fin (N + 1) → 𝒵 := fun i ↦ z (π i)
  let L : Ω → Fin (N + 1) → 𝒮 := jointScoreAlg T zπ
  let R : Ω → Fin (N + 1) → 𝒮 := fun ω i ↦ jointScoreAlg T z ω (π i)
  have hL_meas : Measurable L := measurable_jointScoreAlg_right hT zπ
  have hR_meas : Measurable R :=
    ProbabilityTheory.measurable_comp_perm (measurable_jointScoreAlg_right hT z) π
  have hrect (B : Fin (N + 1) → Set 𝒮) (hB : ∀ i, MeasurableSet (B i)) :
      (P_alg.map L) (Set.univ.pi B) = (P_alg.map R) (Set.univ.pi B) := by
    have hRect_meas : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
    rw [Measure.map_apply hL_meas hRect_meas, Measure.map_apply hR_meas hRect_meas]
    have hL_pre : L ⁻¹' Set.univ.pi B =
        ⋂ i ∈ (Finset.univ : Finset (Fin (N + 1))),
          {ω | T i (leaveOneOutVec zπ i) ω ∈ B i} := by
      ext ω; simp [L, jointScoreAlg_apply]
    have hR_pre : R ⁻¹' Set.univ.pi B =
        ⋂ j ∈ (Finset.univ : Finset (Fin (N + 1))),
          {ω | T j (leaveOneOutVec z j) ω ∈ B (π.symm j)} := by
      ext ω
      simp only [mem_preimage, mem_univ_pi, mem_iInter, Finset.mem_univ, forall_true_left,
        mem_ofPred_eq, R, jointScoreAlg_apply]
      exact ⟨fun h j ↦ by simpa using h (π.symm j), fun h i ↦ by simpa using h (π i)⟩
    have hfactor : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))),
        P_alg⟦{ω | T i (leaveOneOutVec zπ i) ω ∈ B i} | mΓ.comap C⟧ =ᵐ[P_alg]
          P_alg⟦{ω | T (π i) (leaveOneOutVec z (π i)) ω ∈ B i} | mΓ.comap C⟧ := by
      intro i _
      obtain ⟨σ, hσ⟩ := exists_perm_leaveOneOutVec_comp_perm π i
      rw [hσ z]
      exact (hsymm (π i) i (leaveOneOutVec z (π i)) σ (B i) (hB i)).symm
    have hprod_eq :
        (∏ i : Fin (N + 1), P_alg⟦{ω | T (π i) (leaveOneOutVec z (π i)) ω ∈ B i} | mΓ.comap C⟧) =
        ∏ j : Fin (N + 1),
          P_alg⟦{ω | T j (leaveOneOutVec z j) ω ∈ B (π.symm j)} | mΓ.comap C⟧ := by
      ext ω
      simp only [Finset.prod_apply]
      have hreidx := Equiv.prod_comp π fun j ↦
        (P_alg⟦{ω' | T j (leaveOneOutVec z j) ω' ∈ B (π.symm j)} | mΓ.comap C⟧) ω
      simpa only [Equiv.symm_apply_apply] using hreidx
    have hcond_ae : P_alg⟦L ⁻¹' Set.univ.pi B | mΓ.comap C⟧ =ᵐ[P_alg]
        P_alg⟦R ⁻¹' Set.univ.pi B | mΓ.comap C⟧ := by
      rw [hL_pre, hR_pre]
      refine (hindep zπ Finset.univ B fun i _ ↦ hB i).trans ?_
      refine (eventuallyEq_finset_prod Finset.univ hfactor).trans ?_
      rw [hprod_eq]
      exact (hindep z Finset.univ (fun j ↦ B (π.symm j)) fun j _ ↦ hB (π.symm j)).symm
    have h₁ := integral_condExp_indicator (μ := P_alg) hC (hL_meas hRect_meas)
    have h₂ := integral_condExp_indicator (μ := P_alg) hC (hR_meas hRect_meas)
    have hreal : P_alg.real (L ⁻¹' Set.univ.pi B) = P_alg.real (R ⁻¹' Set.univ.pi B) :=
      h₁.symm.trans ((integral_congr_ae hcond_ae).trans h₂)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have huniv : (P_alg.map L) Set.univ = (P_alg.map R) Set.univ := by
    rw [Measure.map_apply hL_meas .univ, Measure.map_apply hR_meas .univ, preimage_univ,
      preimage_univ]
  ext s hs
  refine MeasurableSpace.induction_on_inter generateFrom_pi.symm isPiSystem_pi (by simp)
    ?_ ?_ ?_ s hs
  · rintro _ ⟨B, hB, rfl⟩; exact hrect B fun i ↦ hB i (mem_univ i)
  · intro t ht h_eq
    rw [measure_compl ht (measure_ne_top _ _), measure_compl ht (measure_ne_top _ _), h_eq, huniv]
  · intro f h_disj hf h_eq; simp_rw [measure_iUnion h_disj hf, h_eq]

/-- Main conformal validity theorem: if $T$ is conditionally independent and permutation invariant
in distribution (`IsCondIndepPermInvariantInDist T P_alg`) and jointly measurable on a measurable
total preorder $\mathcal{S}$, then $T$ is universally conformally valid (`IsConformalValid T
P_alg`). -/
theorem IsCondIndepPermInvariantInDist.isConformalValid {N : ℕ} {𝒵 Ω 𝒮 : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace Ω] [MeasurableSpace 𝒮] [Preorder 𝒮]
    [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮}
    {P_alg : Measure Ω} [IsProbabilityMeasure P_alg]
    (hCID : IsCondIndepPermInvariantInDist T P_alg)
    (hT : ∀ i, Measurable (Function.uncurry (T i))) :
    IsConformalValid T P_alg := by
  rw [isConformalValid_iff]
  intro μ_Z _ hexch
  have heqv := hCID.isPermEquivariantInJointDist_jointScoreAlg
    fun i _ ↦ (hT i).comp measurable_prodMk_left
  have hvalid := isValidPValue_conformalRankPValue_prod_of_isPermEquivariantInJointDist
    (measurable_uncurry_jointScoreAlg hT) heqv measurable_id.aemeasurable hexch
  have hfn : (fun p : (Fin (N + 1) → 𝒵) × Ω ↦ stochasticConformalPValue T p.1 p.2) =
      conformalRankPValue (fun p : (Fin (N + 1) → 𝒵) × Ω ↦ jointScoreAlg T p.1 p.2) :=
    funext fun _ ↦ conformalRankPValue_eq_of_apply_eq rfl
  rwa [hfn]

/-- Product-space stochastic conformal $p$-value validity under `IsCondIndepPermInvariantInDist`
for an exchangeable data vector $Z$. -/
theorem IsCondIndepPermInvariantInDist.isValidPValue_stochasticConformalPValue_prod {N : ℕ}
    {Ω_data 𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω_data] [MeasurableSpace 𝒵] [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_data : Measure Ω_data} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_data] [IsProbabilityMeasure P_alg]
    (hCID : IsCondIndepPermInvariantInDist T P_alg)
    (hT : ∀ i, Measurable (Function.uncurry (T i)))
    {Z : Ω_data → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z P_data)
    (hZ : IsExchangeable Z P_data) :
    IsValidPValue (fun p : Ω_data × Ω ↦ stochasticConformalPValue T (Z p.1) p.2)
      (P_data.prod P_alg) :=
  (hCID.isConformalValid hT).isValidPValue_prod
    (measurable_uncurry_stochasticConformalPValue hT) hZ_meas hZ

/-- Ambient-space stochastic conformal $p$-value validity under `IsCondIndepPermInvariantInDist`
for exchangeable $Z$, `HasLaw W P_alg P`, and `IndepFun Z W P`. -/
theorem IsCondIndepPermInvariantInDist.isValidPValue_stochasticConformalPValue {N : ℕ}
    {Ω₀ 𝒵 Ω 𝒮 : Type*} [MeasurableSpace Ω₀] [MeasurableSpace 𝒵] [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮]
    {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P : Measure Ω₀} {P_alg : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P_alg]
    (hCID : IsCondIndepPermInvariantInDist T P_alg)
    (hT : ∀ i, Measurable (Function.uncurry (T i)))
    {Z : Ω₀ → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z P) (hZ : IsExchangeable Z P)
    {W : Ω₀ → Ω} (hW : HasLaw W P_alg P) (hindep : IndepFun Z W P) :
    IsValidPValue (fun ω₀ ↦ stochasticConformalPValue T (Z ω₀) (W ω₀)) P :=
  (hCID.isConformalValid hT).isValidPValue
    (measurable_uncurry_stochasticConformalPValue hT) hZ_meas hZ hW hindep

private lemma snoc_init_last_pair {N : ℕ} {𝒳 𝒴 : Type*} (z : Fin (N + 1) → 𝒳 × 𝒴) :
    Fin.snoc (Fin.init z) ((z (Fin.last N)).1, (z (Fin.last N)).2) = z := by
  rw [Prod.mk.eta, Fin.snoc_init_self]

/-- Ambient-space marginal coverage guarantee $\ge 1 - \alpha$ ($\alpha \ge 0$) for
`stochasticConfidenceSet` under `IsCondIndepPermInvariantInDist`. -/
theorem IsCondIndepPermInvariantInDist.measureReal_mem_stochasticConfidenceSet_ge {N : ℕ}
    {Ω₀ 𝒳 𝒴 Ω 𝒮 : Type*} [MeasurableSpace Ω₀] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)]
    [MeasurableLE 𝒮] {T : StochasticScoreFamily N (𝒳 × 𝒴) Ω 𝒮} {P : Measure Ω₀}
    {P_alg : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure P_alg]
    (hCID : IsCondIndepPermInvariantInDist T P_alg)
    (hT : ∀ i, Measurable (Function.uncurry (T i)))
    {Z : Ω₀ → Fin (N + 1) → 𝒳 × 𝒴} (hZ_meas : AEMeasurable Z P) (hZ : IsExchangeable Z P)
    {W : Ω₀ → Ω} (hW : HasLaw W P_alg P) (hindep : IndepFun Z W P) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω₀ : Ω₀ | (Z ω₀ (Fin.last N)).2 ∈
      stochasticConfidenceSet T α (Fin.init (Z ω₀)) (Z ω₀ (Fin.last N)).1 (W ω₀)} := by
  have hvalid := hCID.isValidPValue_stochasticConformalPValue hT hZ_meas hZ hW hindep
  have hf_meas : Measurable (fun p : (Fin (N + 1) → 𝒳 × 𝒴) × Ω ↦
      stochasticConformalPValue T p.1 p.2) := by
    have hm := measurable_uncurry_stochasticConformalPValue hT
    rwa [uncurry_eq_fun (stochasticConformalPValue T)] at hm
  have hP_meas : AEMeasurable (fun ω₀ ↦ stochasticConformalPValue T (Z ω₀) (W ω₀)) P := by
    simpa only [comp_pair_eq_fun (stochasticConformalPValue T) Z W] using
      hf_meas.comp_aemeasurable (hZ_meas.prodMk hW.aemeasurable)
  have hcov := (isValidPValue_iff_forall_measureReal_ge_of_aemeasurable hP_meas).mp hvalid α hα
  have hset : {ω₀ : Ω₀ | (Z ω₀ (Fin.last N)).2 ∈
      stochasticConfidenceSet T α (Fin.init (Z ω₀)) (Z ω₀ (Fin.last N)).1 (W ω₀)} =
      {ω₀ : Ω₀ | α ≤ stochasticConformalPValue T (Z ω₀) (W ω₀)} := by
    ext ω₀
    change (Z ω₀ (Fin.last N)).2 ∈
        stochasticConfidenceSet T α (Fin.init (Z ω₀)) (Z ω₀ (Fin.last N)).1 (W ω₀) ↔
      α ≤ stochasticConformalPValue T (Z ω₀) (W ω₀)
    rw [mem_stochasticConfidenceSet_iff, snoc_init_last_pair]
  rwa [hset]

/-- Product-space marginal coverage guarantee $\ge 1 - \alpha$ ($\alpha \ge 0$) for
`stochasticConfidenceSet` under `IsCondIndepPermInvariantInDist`. -/
theorem IsCondIndepPermInvariantInDist.measureReal_mem_stochasticConfidenceSet_ge_prod {N : ℕ}
    {Ω_data 𝒳 𝒴 Ω 𝒮 : Type*} [MeasurableSpace Ω_data] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)]
    [MeasurableLE 𝒮] {T : StochasticScoreFamily N (𝒳 × 𝒴) Ω 𝒮} {P_data : Measure Ω_data}
    {P_alg : Measure Ω} [IsProbabilityMeasure P_data] [IsProbabilityMeasure P_alg]
    (hCID : IsCondIndepPermInvariantInDist T P_alg)
    (hT : ∀ i, Measurable (Function.uncurry (T i)))
    {Z : Ω_data → Fin (N + 1) → 𝒳 × 𝒴} (hZ_meas : AEMeasurable Z P_data)
    (hZ : IsExchangeable Z P_data) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (P_data.prod P_alg).real {p : Ω_data × Ω | (Z p.1 (Fin.last N)).2 ∈
      stochasticConfidenceSet T α (Fin.init (Z p.1)) (Z p.1 (Fin.last N)).1 p.2} :=
  hCID.measureReal_mem_stochasticConfidenceSet_ge hT
    (hZ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    (isExchangeable_fst_prod hZ_meas hZ) measurePreserving_snd.hasLaw
    (indepFun_prod₀ hZ_meas aemeasurable_id) hα

/-- Conformal validity corollary under deterministic permutation invariance (`DT`). -/
theorem IsDetPermInvariant.isConformalValid {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)]
    [MeasurableLE 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_alg] (hDT : IsDetPermInvariant T P_alg)
    (hT : ∀ i, Measurable (Function.uncurry (T i))) :
    IsConformalValid T P_alg :=
  (hDT.isASPermInvariant.isCondIndepPermInvariantInDist
    fun i _ ↦ (hT i).comp measurable_prodMk_left).isConformalValid hT

/-- Conformal validity corollary under almost-sure permutation invariance (`AS`). -/
theorem IsASPermInvariant.isConformalValid {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)]
    [MeasurableLE 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_alg] (hAS : IsASPermInvariant T P_alg)
    (hT : ∀ i, Measurable (Function.uncurry (T i))) :
    IsConformalValid T P_alg :=
  (hAS.isCondIndepPermInvariantInDist
    fun i _ ↦ (hT i).comp measurable_prodMk_left).isConformalValid hT

/-- Conformal validity corollary under mutual independence and permutation invariance in
distribution (`I&D`). -/
theorem IsIndepPermInvariantInDist.isConformalValid {N : ℕ} {𝒵 Ω 𝒮 : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)]
    [MeasurableLE 𝒮] {T : StochasticScoreFamily N 𝒵 Ω 𝒮} {P_alg : Measure Ω}
    [IsProbabilityMeasure P_alg] (hID : IsIndepPermInvariantInDist T P_alg)
    (hT : ∀ i, Measurable (Function.uncurry (T i))) :
    IsConformalValid T P_alg :=
  (hID.isCondIndepPermInvariantInDist
    fun i _ ↦ (hT i).comp measurable_prodMk_left).isConformalValid hT

/-! ### 7. Non-Necessity of Conditional Independence and Permutation Invariance in Distribution -/

/-- Discrete measurable space structure on finite permutation groups `Equiv.Perm (Fin n)` scoped to
`Papers.arxiv_2606_28730`. -/
scoped instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Singleton measurability on `Equiv.Perm (Fin n)` scoped to `Papers.arxiv_2606_28730`. -/
scoped instance instMeasurableSingletonClassPermFin (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- Uniform random-permutation score family on $N = 2$ ($\mathrm{Fin}\,3$) ignoring the data $z$
and returning $(\pi(i) : \mathbb{R})$ for $\pi \in \mathrm{Perm}(\mathrm{Fin}\,3)$. -/
def uniformPermScore {𝒵 : Type*} : StochasticScoreFamily 2 𝒵 (Equiv.Perm (Fin 3)) ℝ :=
  fun i _ π ↦ ((π i : ℕ) : ℝ)
/-- Definitional unfolding of `uniformPermScore`. -/
lemma uniformPermScore_def {𝒵 : Type*} :
    uniformPermScore (𝒵 := 𝒵) = fun i _ π ↦ ((π i : ℕ) : ℝ) := rfl
/-- Pointwise evaluation of `uniformPermScore`. -/
@[simp, grind =]
lemma uniformPermScore_apply {𝒵 : Type*} (i : Fin 3) (z : Fin 3 → 𝒵) (π : Equiv.Perm (Fin 3)) :
    uniformPermScore i z π = ((π i : ℕ) : ℝ) := rfl

/-- Permutation equivariance in joint distribution of `jointScoreAlg uniformPermScore` under the
uniform probability measure on $\mathrm{Perm}(\mathrm{Fin}\,3)$. -/
theorem isPermEquivariantInJointDist_uniformPermScore {𝒵 : Type*} :
    IsPermEquivariantInJointDist (jointScoreAlg (uniformPermScore (𝒵 := 𝒵)))
      (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))) := by
  intro τ z
  let Φ : Equiv.Perm (Fin 3) → Fin 3 → ℝ := fun ω i ↦ ((ω i : ℕ) : ℝ)
  have hΦ_meas : Measurable Φ := .of_discrete
  have hL : (fun ω : Equiv.Perm (Fin 3) ↦ jointScoreAlg uniformPermScore (fun i ↦ z (τ i)) ω) =
      Φ := rfl
  have hR : (fun (ω : Equiv.Perm (Fin 3)) i ↦ jointScoreAlg uniformPermScore z ω (τ i)) =
      Φ ∘ Equiv.mulRight τ := by
    ext ω i; simp [Φ, Equiv.Perm.mul_apply]
  rw [hL, hR, ← Measure.map_map hΦ_meas Measurable.of_discrete,
    Equiv.map_uniformOn_univ (Equiv.mulRight τ)]

/-- Universal conformal validity (`IsConformalValid`) of `uniformPermScore` under the uniform law
on $\mathrm{Perm}(\mathrm{Fin}\,3)$. -/
theorem isConformalValid_uniformPermScore {𝒵 : Type*} [MeasurableSpace 𝒵] :
    IsConformalValid (uniformPermScore (𝒵 := 𝒵))
      (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))) := by
  rw [isConformalValid_iff]
  intro μ_Z _ hexch
  have hT_meas : ∀ i : Fin 3, Measurable (Function.uncurry (uniformPermScore (𝒵 := 𝒵) i)) :=
    fun i ↦ (Measurable.of_discrete : Measurable fun π : Equiv.Perm (Fin 3) ↦ ((π i : ℕ) : ℝ)).comp
      measurable_snd
  have hvalid := isValidPValue_conformalRankPValue_prod_of_isPermEquivariantInJointDist
    (measurable_uncurry_jointScoreAlg hT_meas) isPermEquivariantInJointDist_uniformPermScore
    measurable_id.aemeasurable hexch
  have hfn : (fun p : (Fin 3 → 𝒵) × Equiv.Perm (Fin 3) ↦
      stochasticConformalPValue uniformPermScore p.1 p.2) =
      conformalRankPValue
        (fun p : (Fin 3 → 𝒵) × Equiv.Perm (Fin 3) ↦ jointScoreAlg uniformPermScore p.1 p.2) :=
    funext fun _ ↦ conformalRankPValue_eq_of_apply_eq rfl
  rwa [hfn]

/-- Non-necessity of `IsCondIndepPermInvariantInDist`: for any nonempty $\mathcal{Z}$, the
conformally valid family `uniformPermScore` is not conditionally independent and permutation
invariant in distribution under the uniform law on $\mathrm{Perm}(\mathrm{Fin}\,3)$. -/
theorem not_isCondIndepPermInvariantInDist_uniformPermScore {𝒵 : Type*} [Nonempty 𝒵] :
    ¬ IsCondIndepPermInvariantInDist (uniformPermScore (𝒵 := 𝒵))
      (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))) := by
  rintro ⟨Γ, mΓ, C, hC, hsymm, hindep⟩
  let _ : MeasurableSpace Γ := mΓ
  let P_alg : Measure (Equiv.Perm (Fin 3)) :=
    ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))
  let z : Fin 3 → 𝒵 := fun _ ↦ Classical.arbitrary 𝒵
  have hz_loo (i : Fin 3) : leaveOneOutVec z i = z := by
    ext m
    refine Fin.lastCases ?_ (fun k ↦ ?_) m
    · rw [leaveOneOutVec_last]
    · rw [leaveOneOutVec_castSucc]
  let E₀ : Set (Equiv.Perm (Fin 3)) := {π | uniformPermScore 0 z π ∈ ({(0 : ℝ)} : Set ℝ)}
  let E₁ : Set (Equiv.Perm (Fin 3)) := {π | uniformPermScore 1 z π ∈ ({(0 : ℝ)} : Set ℝ)}
  have hE₀_iff (π : Equiv.Perm (Fin 3)) : π ∈ E₀ ↔ π 0 = 0 := by
    refine (?_ : π ∈ E₀ ↔ (π 0 : ℕ) = 0).trans ⟨fun h ↦ Fin.ext h, fun h ↦ by rw [h]; rfl⟩
    simp only [E₀, mem_ofPred_eq, mem_singleton_iff, uniformPermScore_apply, Nat.cast_eq_zero]
  have hE₁_iff (π : Equiv.Perm (Fin 3)) : π ∈ E₁ ↔ π 1 = 0 := by
    refine (?_ : π ∈ E₁ ↔ (π 1 : ℕ) = 0).trans ⟨fun h ↦ Fin.ext h, fun h ↦ by rw [h]; rfl⟩
    simp only [E₁, mem_ofPred_eq, mem_singleton_iff, uniformPermScore_apply, Nat.cast_eq_zero]
  have hinter_empty :
      (⋂ i ∈ ({0, 1} : Finset (Fin 3)),
        {π : Equiv.Perm (Fin 3) |
          uniformPermScore i (leaveOneOutVec z i) π ∈ ({(0 : ℝ)} : Set ℝ)}) = ∅ := by
    ext π
    simp only [Finset.mem_insert, Finset.mem_singleton, iInter_iInter_eq_or_left,
      iInter_iInter_eq_left, hz_loo, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro h0 h1
    have h0' : π 0 = 0 := (hE₀_iff π).mp h0
    have h1' : π 1 = 0 := (hE₁_iff π).mp h1
    have heq : (0 : Fin 3) = 1 := π.injective (h0'.trans h1'.symm)
    exact absurd heq (by decide)
  have hprod_pair :
      (∏ i ∈ ({0, 1} : Finset (Fin 3)),
        P_alg⟦{π | uniformPermScore i (leaveOneOutVec z i) π ∈ ({(0 : ℝ)} : Set ℝ)} |
          mΓ.comap C⟧) =
        P_alg⟦E₀ | mΓ.comap C⟧ * P_alg⟦E₁ | mΓ.comap C⟧ := by
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), hz_loo 0, hz_loo 1]
  have hind := hindep z {0, 1} (fun _ ↦ {(0 : ℝ)}) (fun _ _ ↦ measurableSet_singleton 0)
  rw [hinter_empty, Set.indicator_empty', condExp_zero, hprod_pair] at hind
  have hsymm01 : P_alg⟦E₀ | mΓ.comap C⟧ =ᵐ[P_alg] P_alg⟦E₁ | mΓ.comap C⟧ := by
    simpa only [permuteFirstN_one] using hsymm 0 1 z 1 {(0 : ℝ)} (measurableSet_singleton 0)
  have hsq_zero : P_alg⟦E₀ | mΓ.comap C⟧ * P_alg⟦E₀ | mΓ.comap C⟧ =ᵐ[P_alg] 0 :=
    (EventuallyEq.rfl.mul hsymm01).trans hind.symm
  have hcond_zero : P_alg⟦E₀ | mΓ.comap C⟧ =ᵐ[P_alg] 0 := by
    filter_upwards [hsq_zero] with π hπ
    exact mul_self_eq_zero.mp hπ
  have hprob_zero : P_alg.real E₀ = 0 := by
    have h₁ := integral_condExp_indicator (μ := P_alg) hC (.of_discrete : MeasurableSet E₀)
    rw [← h₁, integral_congr_ae hcond_zero]
    simp
  let F : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter fun π : Equiv.Perm (Fin 3) ↦ π 0 = 0
  have hF_coe : (F : Set (Equiv.Perm (Fin 3))) = E₀ := by
    ext π; simp [F, hE₀_iff]
  have hF_card : F.card = 2 := by decide
  have hperm_card : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  have hprob_third : P_alg.real E₀ = 1 / 3 := by
    rw [← hF_coe, Finset.uniformOn_univ_real_finset, hF_card, hperm_card]
    norm_num
  linarith

end Papers.arxiv_2606_28730
