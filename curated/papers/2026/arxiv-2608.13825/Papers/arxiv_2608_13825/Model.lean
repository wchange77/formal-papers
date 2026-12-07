module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Controlled Dynamics and Finite Partition-Based Observations

This module formalizes the measure-restriction primitives, controlled hidden-state dynamics,
exogenous noise independence structure, controlled state-transition kernel, finite measurable
primary and observable partitions, and deterministic-label stochastic observation process under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_13825.restrictMeasure`, `Papers.arxiv_2608_13825.condProbMeasure`:
  measure restriction $\mu|_B(C) = \mu(C \cap B)$ and bundled normalized conditional probability
  measure $\mu^B(C) = \mu(C \cap B) / \mu(B)$ when $\mu(B) > 0$.
* `Papers.arxiv_2608_13825.IsControlledStateDynamics`,
  `Papers.arxiv_2608_13825.ExogenousNoiseIndependence`,
  `Papers.arxiv_2608_13825.stateKernel`: controlled hidden-state recursion
  $X_{t+1} = G(X_t, U_t, \eta_{t+1}, \varepsilon_{t+1})$, exogenous independence structure,
  step-$t$ noise independence from past state-noise history, and the induced Markov transition
  kernel $Q(C \mid x, u)$.
* `Papers.arxiv_2608_13825.PrimaryPartition`,
  `Papers.arxiv_2608_13825.ObservablePartition`,
  `Papers.arxiv_2608_13825.ObservablePartition.obsClassMap`,
  `Papers.arxiv_2608_13825.obsProcess`: finite measurable partition $\mathcal{P}_X$, observable
  classes $O_1, \dots, O_r$ and residual class $O_{r+1}$, deterministic measurable class-label map
  $h : \mathcal{X} \to \mathsf{O}$, and stochastic observation process $Y_t = h(X_t)$.

## Source correspondence

* Section 2.1 (, `arXiv:2608.13825v1`): `restrictMeasure`,
  `condProbMeasure`.
* Section 2.2 (, Assumption 1 ,
  , ): `IsControlledStateDynamics`,
  `ExogenousNoiseIndependence`, `stateKernel`, `stateKernel_apply`, `integral_stateKernel`.
* Section 2.3–2.4: `PrimaryPartition`,
  `ObservablePartition`, `ObservablePartition.obsClassMap`, `obsProcess`, `obsProcess_eq_iff`,
  `setOf_obsProcess_eq`, `indicator_obsProcess_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Measure restriction and normalized conditional probability -/

/-- Restriction $\mu|_B$ of a measure $\mu$ on $\mathcal{X}$ to a subset $B \subseteq \mathcal{X}$,
satisfying $\mu|_B(C) = \mu(C \cap B)$ on measurable sets $C$. -/
noncomputable def restrictMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (B : Set 𝒳) : Measure 𝒳 :=
  μ.restrict B

theorem restrictMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) (B : Set 𝒳) :
    restrictMeasure μ B = μ.restrict B := rfl

@[simp]
theorem restrictMeasure_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) (B : Set 𝒳)
    {C : Set 𝒳} (hC : MeasurableSet C) :
    restrictMeasure μ B C = μ (C ∩ B) :=
  Measure.restrict_apply hC

theorem restrictMeasure_apply_of_measurableSet {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    {B : Set 𝒳} (hB : MeasurableSet B) (C : Set 𝒳) :
    restrictMeasure μ B C = μ (C ∩ B) :=
  Measure.restrict_apply' hB

/-- Normalized restriction $\mu^B \in \mathcal{P}(\mathcal{X})$ of a probability measure $\mu$ to
a set $B$ of positive mass $\mu(B) \neq 0$, defined via `ProbabilityTheory.cond`. -/
noncomputable def condProbMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (B : Set 𝒳) (hB : (μ : Measure 𝒳) B ≠ 0) :
    ProbabilityMeasure 𝒳 :=
  ⟨(μ : Measure 𝒳)[|B], cond_isProbabilityMeasure hB⟩

@[simp, grind =]
theorem coe_condProbMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (B : Set 𝒳) (hB : (μ : Measure 𝒳) B ≠ 0) :
    (condProbMeasure μ B hB : Measure 𝒳) = (μ : Measure 𝒳)[|B] := rfl

theorem condProbMeasure_toMeasure_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (B : Set 𝒳) (hB : (μ : Measure 𝒳) B ≠ 0)
    {C : Set 𝒳} (hC : MeasurableSet C) :
    (condProbMeasure μ B hB : Measure 𝒳) C = (μ : Measure 𝒳) (C ∩ B) / (μ : Measure 𝒳) B := by
  rw [coe_condProbMeasure, cond_apply' hC, inter_comm, ← ENNReal.div_eq_inv_mul]

theorem condProbMeasure_real_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (B : Set 𝒳) (hB : (μ : Measure 𝒳) B ≠ 0)
    {C : Set 𝒳} (hC : MeasurableSet C) :
    (condProbMeasure μ B hB : Measure 𝒳).real C =
      (μ : Measure 𝒳).real (C ∩ B) / (μ : Measure 𝒳).real B := by
  simp only [Measure.real, condProbMeasure_toMeasure_apply μ B hB hC, ENNReal.toReal_div]

theorem condProbMeasure_self {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : ProbabilityMeasure 𝒳) (B : Set 𝒳) (hB : (μ : Measure 𝒳) B ≠ 0) :
    (condProbMeasure μ B hB : Measure 𝒳) B = 1 :=
  cond_apply_self hB (measure_ne_top (μ : Measure 𝒳) B)

theorem integral_condProbMeasure {𝒳 E : Type*} [MeasurableSpace 𝒳]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ProbabilityMeasure 𝒳) (B : Set 𝒳) (hB : (μ : Measure 𝒳) B ≠ 0) (φ : 𝒳 → E) :
    ∫ x, φ x ∂(condProbMeasure μ B hB : Measure 𝒳) =
      ((μ : Measure 𝒳).real B)⁻¹ • ∫ x in B, φ x ∂(μ : Measure 𝒳) := by
  rw [coe_condProbMeasure, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    Measure.real]

theorem setIntegral_condProbMeasure_self {𝒳 E : Type*} [MeasurableSpace 𝒳]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ProbabilityMeasure 𝒳) {B : Set 𝒳} (hBm : MeasurableSet B)
    (hB : (μ : Measure 𝒳) B ≠ 0) (φ : 𝒳 → E) :
    ∫ x in B, φ x ∂(condProbMeasure μ B hB : Measure 𝒳) =
      ∫ x, φ x ∂(condProbMeasure μ B hB : Measure 𝒳) := by
  rw [coe_condProbMeasure, ProbabilityTheory.cond, Measure.restrict_smul,
    Measure.restrict_restrict hBm, inter_self]

/-! ### Controlled hidden-state dynamics, exogenous noise independence, and transition kernel -/

/-- One-step controlled state transition $G(X_t(\omega), U_t(\omega), \eta_t(\omega),
\varepsilon_t(\omega))$. Here `η t` and `ε t` represent the perturbations acting across the
transition from time `t` to `t + 1` (indexed as $\eta_{t+1}, \varepsilon_{t+1}$ in $0$-based
discrete time). -/
def stateStep {Ω 𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (X_t : Ω → 𝒳) (U_t : Ω → 𝒰) (η_t : Ω → E) (ε_t : Ω → V) (ω : Ω) : 𝒳 :=
  G (X_t ω, U_t ω, η_t ω, ε_t ω)

/-- Controlled hidden-state recursion $X_{t+1} = G(X_t, U_t, \eta_{t+1}, \varepsilon_{t+1})$ for
all $t \in \mathbb{N}$, where `η t` and `ε t` denote the step-`(t + 1)` exogenous perturbations
acting after $U_t$ is chosen. -/
def IsControlledStateDynamics {Ω 𝒳 𝒰 E V : Type*} (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (X : ℕ → Ω → 𝒳) (U : ℕ → Ω → 𝒰) (η : ℕ → Ω → E) (ε : ℕ → Ω → V) : Prop :=
  ∀ t : ℕ, ∀ ω : Ω, X (t + 1) ω = G (X t ω, U t ω, η t ω, ε t ω)

theorem IsControlledStateDynamics.step_eq {Ω 𝒳 𝒰 E V : Type*} {G : 𝒳 × 𝒰 × E × V → 𝒳}
    {X : ℕ → Ω → 𝒳} {U : ℕ → Ω → 𝒰} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    (h : IsControlledStateDynamics G X U η ε) (t : ℕ) :
    X (t + 1) = stateStep G (X t) (U t) (η t) (ε t) :=
  funext (h t)

/-- Exogenous perturbation independence structure:
(1) `η` is an i.i.d. sequence with marginal law `ν_η`;
(2) `ε` is an i.i.d. sequence with marginal law `ν_ε`;
(3) the sequences `η` and `ε` are mutually independent; and
(4) the initial state `X₀`, the sequence `η`, and the sequence `ε` are mutually independent.
Here `η t` and `ε t` index the perturbations acting in the transition `X t → X (t + 1)`. -/
structure ExogenousNoiseIndependence {Ω 𝒳 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace E] [MeasurableSpace V]
    (P : Measure Ω) (X₀ : Ω → 𝒳) (η : ℕ → Ω → E) (ε : ℕ → Ω → V)
    (ν_η : Measure E) (ν_ε : Measure V) : Prop where
  /-- The perturbation sequence `η` is independent across time. -/
  indep_η : iIndepFun η P
  /-- Each perturbation `η t` has law `ν_η` under `P`. -/
  hasLaw_η : ∀ t, HasLaw (η t) ν_η P
  /-- The perturbation sequence `ε` is independent across time. -/
  indep_ε : iIndepFun ε P
  /-- Each perturbation `ε t` has law `ν_ε` under `P`. -/
  hasLaw_ε : ∀ t, HasLaw (ε t) ν_ε P
  /-- The full perturbation sequences `η` and `ε` are independent. -/
  indep_η_ε : IndepFun (fun ω t ↦ η t ω) (fun ω t ↦ ε t ω) P
  /-- Mutual independence of the σ-algebras generated by `X₀`, `η`, and `ε`. -/
  indep_init :
    iIndep ![MeasurableSpace.comap X₀ inferInstance,
      MeasurableSpace.comap (fun ω t ↦ η t ω) inferInstance,
      MeasurableSpace.comap (fun ω t ↦ ε t ω) inferInstance] P

/-- Joint past noise-and-initial-state tuple $(X_0, (\eta_s, \varepsilon_s)_{s < t})$. -/
def noiseHistory {Ω 𝒳 E V : Type*} (X₀ : Ω → 𝒳) (η : ℕ → Ω → E) (ε : ℕ → Ω → V)
    (t : ℕ) (ω : Ω) : 𝒳 × (Fin t → E × V) :=
  (X₀ ω, fun s ↦ (η s ω, ε s ω))

/-- Sub-σ-algebra on `Ω` generated by $(X_0, (\eta_s, \varepsilon_s)_{s < t})$. -/
@[instance_reducible]
def noiseHistorySigma {Ω 𝒳 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace E]
    [MeasurableSpace V] (X₀ : Ω → 𝒳) (η : ℕ → Ω → E) (ε : ℕ → Ω → V) (t : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (noiseHistory X₀ η ε t) inferInstance

@[instance_reducible]
private def allNoiseSigma {Ω 𝒳 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace E]
    [MeasurableSpace V] (X₀ : Ω → 𝒳) (η : ℕ → Ω → E) (ε : ℕ → Ω → V) :
    Option (ℕ ⊕ ℕ) → MeasurableSpace Ω
  | none => MeasurableSpace.comap X₀ inferInstance
  | some (Sum.inl s) => MeasurableSpace.comap (η s) inferInstance
  | some (Sum.inr s) => MeasurableSpace.comap (ε s) inferInstance

private theorem iIndep_allNoiseSigma {Ω 𝒳 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace E] [MeasurableSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → 𝒳} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    {ν_η : Measure E} {ν_ε : Measure V}
    (h : ExogenousNoiseIndependence P X₀ η ε ν_η ν_ε) :
    iIndep (allNoiseSigma X₀ η ε) P := by
  classical
  rw [iIndep_iff]
  intro S f hf
  let S₀ : Finset (Option (ℕ ⊕ ℕ)) := if none ∈ S then {none} else ∅
  let S₁ : Finset ℕ := S.biUnion fun | some (Sum.inl s) => {s} | _ => ∅
  let S₂ : Finset ℕ := S.biUnion fun | some (Sum.inr s) => {s} | _ => ∅
  have hinj₁ : Function.Injective (fun s : ℕ ↦ (some (Sum.inl s) : Option (ℕ ⊕ ℕ))) :=
    fun _ _ h' ↦ by injection h' with h'; injection h'
  have hinj₂ : Function.Injective (fun s : ℕ ↦ (some (Sum.inr s) : Option (ℕ ⊕ ℕ))) :=
    fun _ _ h' ↦ by injection h' with h'; injection h'
  have hmem₁ : ∀ s ∈ S₁, some (Sum.inl s) ∈ S := fun s hs ↦ by
    rcases Finset.mem_biUnion.mp hs with ⟨k, hkS, hk⟩
    rcases k with _ | (t | t) <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty] at hk
    exact hk ▸ hkS
  have hmem₂ : ∀ s ∈ S₂, some (Sum.inr s) ∈ S := fun s hs ↦ by
    rcases Finset.mem_biUnion.mp hs with ⟨k, hkS, hk⟩
    rcases k with _ | (t | t) <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty] at hk
    exact hk ▸ hkS
  have hS_eq : S = (S₀ ∪ S₁.image (fun s ↦ some (Sum.inl s))) ∪
      S₂.image (fun s ↦ some (Sum.inr s)) := by
    ext k
    rcases k with _ | (s | s)
    · by_cases hnone : none ∈ S <;> simp [S₀, S₁, S₂, hnone]
    · simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hs
        exact Or.inl (Or.inr ⟨s, Finset.mem_biUnion.mpr ⟨some (Sum.inl s), hs, by simp⟩, rfl⟩)
      · rintro ((hk | ⟨t, ht₁, ht⟩) | ⟨t, _, ht⟩)
        · by_cases hnone : none ∈ S <;> simp [S₀, hnone] at hk
        · injection ht with ht; injection ht with ht; exact ht ▸ hmem₁ t ht₁
        · injection ht with ht; cases ht
    · simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hs
        exact Or.inr ⟨s, Finset.mem_biUnion.mpr ⟨some (Sum.inr s), hs, by simp⟩, rfl⟩
      · rintro ((hk | ⟨t, _, ht⟩) | ⟨t, ht₂, ht⟩)
        · by_cases hnone : none ∈ S <;> simp [S₀, hnone] at hk
        · injection ht with ht; cases ht
        · injection ht with ht; injection ht with ht; exact ht ▸ hmem₂ t ht₂
  have hd01 : Disjoint S₀ (S₁.image (fun s ↦ some (Sum.inl s))) := by
    by_cases hnone : none ∈ S <;> simp [Finset.disjoint_left, S₀, hnone]
  have hd012 : Disjoint (S₀ ∪ S₁.image (fun s ↦ some (Sum.inl s)))
      (S₂.image (fun s ↦ some (Sum.inr s))) := by
    by_cases hnone : none ∈ S <;> simp [Finset.disjoint_left, S₀, hnone]
  let A₀ : Set Ω := ⋂ k ∈ S₀, f k
  let A₁ : Set Ω := ⋂ s ∈ S₁, f (some (Sum.inl s))
  let A₂ : Set Ω := ⋂ s ∈ S₂, f (some (Sum.inr s))
  have hInter : (⋂ k ∈ S, f k) = A₀ ∩ A₁ ∩ A₂ := by
    ext ω
    simp only [mem_iInter, mem_inter_iff, A₀, A₁, A₂]
    constructor
    · intro hω
      refine ⟨⟨fun k hk ↦ hω k ?_, fun s hs ↦ hω _ (hmem₁ s hs)⟩, fun s hs ↦ hω _ (hmem₂ s hs)⟩
      by_cases hnone : none ∈ S <;> simp only [S₀, hnone, ↓reduceIte, Finset.mem_singleton,
        Finset.notMem_empty] at hk
      exact hk ▸ hnone
    · rintro ⟨⟨h₀, h₁⟩, h₂⟩ k hkS
      rcases k with _ | (s | s)
      · exact h₀ none (by simp [S₀, hkS])
      · exact h₁ s (Finset.mem_biUnion.mpr ⟨some (Sum.inl s), hkS, by simp⟩)
      · exact h₂ s (Finset.mem_biUnion.mpr ⟨some (Sum.inr s), hkS, by simp⟩)
  have hA₀_meas : MeasurableSet[MeasurableSpace.comap X₀ inferInstance] A₀ :=
    S₀.measurableSet_biInter fun k hk ↦ by
      by_cases hnone : none ∈ S
      · simp only [S₀, hnone, ↓reduceIte, Finset.mem_singleton] at hk
        subst hk
        simpa [allNoiseSigma] using hf none hnone
      · simp [S₀, hnone] at hk
  have hle₁ : ∀ s, MeasurableSpace.comap (η s) inferInstance ≤
      MeasurableSpace.comap (fun ω t ↦ η t ω) inferInstance := fun s ↦ by
    change MeasurableSpace.comap ((fun g : ℕ → E ↦ g s) ∘ (fun ω t ↦ η t ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply s).comap_le
  have hle₂ : ∀ s, MeasurableSpace.comap (ε s) inferInstance ≤
      MeasurableSpace.comap (fun ω t ↦ ε t ω) inferInstance := fun s ↦ by
    change MeasurableSpace.comap ((fun g : ℕ → V ↦ g s) ∘ (fun ω t ↦ ε t ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply s).comap_le
  have hA₁_meas : MeasurableSet[MeasurableSpace.comap (fun ω t ↦ η t ω) inferInstance] A₁ :=
    S₁.measurableSet_biInter fun s hs ↦ hle₁ s _ (hf (some (Sum.inl s)) (hmem₁ s hs))
  have hA₂_meas : MeasurableSet[MeasurableSpace.comap (fun ω t ↦ ε t ω) inferInstance] A₂ :=
    S₂.measurableSet_biInter fun s hs ↦ hle₂ s _ (hf (some (Sum.inr s)) (hmem₂ s hs))
  have hInit := (iIndep_iff _ _).mp h.indep_init Finset.univ (f := ![A₀, A₁, A₂]) fun i _ ↦ by
    fin_cases i <;> assumption
  have hInter3 : (⋂ i ∈ (Finset.univ : Finset (Fin 3)), (![A₀, A₁, A₂] i)) = A₀ ∩ A₁ ∩ A₂ := by
    ext ω; simp [Fin.forall_fin_succ, inter_assoc]
  have hProd3 : (∏ i ∈ (Finset.univ : Finset (Fin 3)), P (![A₀, A₁, A₂] i)) =
      P A₀ * P A₁ * P A₂ := by
    simp [Fin.prod_univ_three, mul_assoc]
  have hPA₀ : P A₀ = ∏ k ∈ S₀, P (f k) := by
    by_cases hnone : none ∈ S <;> simp [A₀, S₀, hnone]
  have hPA₁ : P A₁ = ∏ s ∈ S₁, P (f (some (Sum.inl s))) :=
    (iIndep_iff _ _).mp h.indep_η.iIndep S₁ fun s hs ↦ hf (some (Sum.inl s)) (hmem₁ s hs)
  have hPA₂ : P A₂ = ∏ s ∈ S₂, P (f (some (Sum.inr s))) :=
    (iIndep_iff _ _).mp h.indep_ε.iIndep S₂ fun s hs ↦ hf (some (Sum.inr s)) (hmem₂ s hs)
  rw [hInter, ← hInter3, hInit, hProd3, hPA₀, hPA₁, hPA₂, hS_eq,
    Finset.prod_union hd012, Finset.prod_union hd01,
    Finset.prod_image hinj₁.injOn, Finset.prod_image hinj₂.injOn]

theorem ExogenousNoiseIndependence.indepFun_step {Ω 𝒳 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace E] [MeasurableSpace V]
    {P : Measure Ω} {X₀ : Ω → 𝒳} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    {ν_η : Measure E} {ν_ε : Measure V}
    (h : ExogenousNoiseIndependence P X₀ η ε ν_η ν_ε) (t : ℕ) :
    IndepFun (η t) (ε t) P :=
  h.indep_η_ε.comp (measurable_pi_apply t) (measurable_pi_apply t)

theorem ExogenousNoiseIndependence.hasLaw_pair {Ω 𝒳 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace E] [MeasurableSpace V]
    {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → 𝒳} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    {ν_η : Measure E} {ν_ε : Measure V}
    (h : ExogenousNoiseIndependence P X₀ η ε ν_η ν_ε) (t : ℕ) :
    HasLaw (fun ω ↦ (η t ω, ε t ω)) (ν_η.prod ν_ε) P :=
  (h.indepFun_step t).hasLaw_prod (h.hasLaw_η t) (h.hasLaw_ε t)

theorem ExogenousNoiseIndependence.map_pair_eq_prod {Ω 𝒳 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace E] [MeasurableSpace V]
    {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → 𝒳} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    {ν_η : Measure E} {ν_ε : Measure V}
    (h : ExogenousNoiseIndependence P X₀ η ε ν_η ν_ε) (t : ℕ) :
    P.map (fun ω ↦ (η t ω, ε t ω)) = ν_η.prod ν_ε :=
  (h.hasLaw_pair t).map_eq

/-- Under the exogenous independence assumption, the step-`t` perturbation pair `(η t, ε t)` is
independent of any sub-σ-algebra `𝒢` dominated by the past initial-state-and-noise σ-algebra
`noiseHistorySigma X₀ η ε t`. -/
theorem ExogenousNoiseIndependence.indep_of_le_noiseHistory {Ω 𝒳 E V : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace E] [MeasurableSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → 𝒳} {η : ℕ → Ω → E} {ε : ℕ → Ω → V}
    {ν_η : Measure E} {ν_ε : Measure V}
    (h : ExogenousNoiseIndependence P X₀ η ε ν_η ν_ε)
    (hX₀ : Measurable X₀) (hη : ∀ s, Measurable (η s)) (hε : ∀ s, Measurable (ε s))
    {t : ℕ} (h𝒢 : 𝒢 ≤ noiseHistorySigma X₀ η ε t) :
    Indep 𝒢 (MeasurableSpace.comap (fun ω ↦ (η t ω, ε t ω)) inferInstance) P := by
  let S_past : Set (Option (ℕ ⊕ ℕ)) :=
    {none} ∪ (fun s ↦ some (Sum.inl s)) '' {s | s < t} ∪
      (fun s ↦ some (Sum.inr s)) '' {s | s < t}
  let T_curr : Set (Option (ℕ ⊕ ℕ)) := {some (Sum.inl t), some (Sum.inr t)}
  have hdisj : Disjoint S_past T_curr := by
    rw [Set.disjoint_left]
    rintro k ((rfl | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) hk <;>
      simp only [T_curr, mem_insert_iff, mem_singleton_iff, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq, Option.some.injEq, false_or, or_false] at hk <;>
      exact hs.ne hk
  have hle_mΩ : ∀ k, allNoiseSigma X₀ η ε k ≤ mΩ := by
    rintro (_ | (s | s))
    · exact hX₀.comap_le
    · exact (hη s).comap_le
    · exact (hε s).comap_le
  have hInd := indep_iSup_of_disjoint hle_mΩ (iIndep_allNoiseSigma h) hdisj
  let mPast : MeasurableSpace Ω := ⨆ k ∈ S_past, allNoiseSigma X₀ η ε k
  have hmPast : Measurable[mPast] (noiseHistory X₀ η ε t) := by
    refine Measurable.prodMk ?_ (measurable_pi_iff.mpr fun s : Fin t ↦ Measurable.prodMk ?_ ?_)
    · have hmem : (none : Option (ℕ ⊕ ℕ)) ∈ S_past := by simp [S_past]
      exact (@Measurable.of_comap_le Ω 𝒳 _ _ X₀ le_rfl).mono
        (le_biSup (allNoiseSigma X₀ η ε) hmem) le_rfl
    · have hmem : (some (Sum.inl (s : ℕ)) : Option (ℕ ⊕ ℕ)) ∈ S_past := by simp [S_past, s.isLt]
      exact (@Measurable.of_comap_le Ω E _ _ (η s) le_rfl).mono
        (le_biSup (allNoiseSigma X₀ η ε) hmem) le_rfl
    · have hmem : (some (Sum.inr (s : ℕ)) : Option (ℕ ⊕ ℕ)) ∈ S_past := by simp [S_past, s.isLt]
      exact (@Measurable.of_comap_le Ω V _ _ (ε s) le_rfl).mono
        (le_biSup (allNoiseSigma X₀ η ε) hmem) le_rfl
  let mCurr : MeasurableSpace Ω := ⨆ k ∈ T_curr, allNoiseSigma X₀ η ε k
  have hmCurr : Measurable[mCurr] (fun ω ↦ (η t ω, ε t ω)) := by
    refine Measurable.prodMk ?_ ?_
    · have hmem : (some (Sum.inl t) : Option (ℕ ⊕ ℕ)) ∈ T_curr := by simp [T_curr]
      exact (@Measurable.of_comap_le Ω E _ _ (η t) le_rfl).mono
        (le_biSup (allNoiseSigma X₀ η ε) hmem) le_rfl
    · have hmem : (some (Sum.inr t) : Option (ℕ ⊕ ℕ)) ∈ T_curr := by simp [T_curr]
      exact (@Measurable.of_comap_le Ω V _ _ (ε t) le_rfl).mono
        (le_biSup (allNoiseSigma X₀ η ε) hmem) le_rfl
  exact indep_of_indep_of_le hInd (h𝒢.trans hmPast.comap_le) hmCurr.comap_le

/-- Controlled state-transition kernel $Q(C \mid x, u) = \int_{\mathsf{E}} \int_{\mathsf{V}}
\mathbf{1}_C(G(x, u, e, v)) \, \nu_\varepsilon(dv) \, \nu_\eta(de)$ on $\mathcal{X}$ given
$\mathcal{X} \times \mathcal{U}$. -/
noncomputable def stateKernel {𝒳 𝒰 E V : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V) :
    Kernel (𝒳 × 𝒰) 𝒳 :=
  Kernel.mapOfMeasurable (Kernel.id ×ₖ Kernel.const (𝒳 × 𝒰) (ν_η.prod ν_ε))
    (fun p : (𝒳 × 𝒰) × (E × V) ↦ G (p.1.1, p.1.2, p.2.1, p.2.2))
    (hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd))))

instance instIsMarkovKernelStateKernel {𝒳 𝒰 E V : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V)
    [IsProbabilityMeasure ν_η] [IsProbabilityMeasure ν_ε] :
    IsMarkovKernel (stateKernel G hG ν_η ν_ε) := by
  rw [stateKernel, Kernel.mapOfMeasurable_eq_map]
  exact Kernel.IsMarkovKernel.map _
    (hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd))))

@[simp]
theorem stateKernel_apply_eq_map {𝒳 𝒰 E V : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V) [IsFiniteMeasure ν_η] [IsFiniteMeasure ν_ε]
    (x : 𝒳) (u : 𝒰) :
    stateKernel G hG ν_η ν_ε (x, u) =
      (ν_η.prod ν_ε).map (fun ev : E × V ↦ G (x, u, ev.1, ev.2)) := by
  have hφ : Measurable (fun p : (𝒳 × 𝒰) × (E × V) ↦ G (p.1.1, p.1.2, p.2.1, p.2.2)) :=
    hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd)))
  rw [stateKernel, Kernel.mapOfMeasurable_eq_map, Kernel.map_apply _ hφ,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hφ measurable_prodMk_left]
  rfl

theorem stateKernel_apply {𝒳 𝒰 E V : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V) [IsFiniteMeasure ν_η] [IsFiniteMeasure ν_ε]
    (x : 𝒳) (u : 𝒰) {C : Set 𝒳} (hC : MeasurableSet C) :
    stateKernel G hG ν_η ν_ε (x, u) C =
      ∫⁻ e, ∫⁻ v, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, e, v)) ∂ν_ε ∂ν_η := by
  have hψ : Measurable (fun ev : E × V ↦ G (x, u, ev.1, ev.2)) :=
    hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [stateKernel_apply_eq_map, Measure.map_apply hψ hC, ← lintegral_indicator_one (hψ hC)]
  have hind : ((fun ev : E × V ↦ G (x, u, ev.1, ev.2)) ⁻¹' C).indicator (1 : E × V → ℝ≥0∞) =
      fun ev : E × V ↦ C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, ev.1, ev.2)) := rfl
  rw [hind]
  exact lintegral_prod (fun ev : E × V ↦ C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, ev.1, ev.2)))
    (measurable_const.indicator (hψ hC)).aemeasurable

theorem lintegral_stateKernel {𝒳 𝒰 E V : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V) [IsFiniteMeasure ν_η] [IsFiniteMeasure ν_ε]
    (x : 𝒳) (u : 𝒰) {φ : 𝒳 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x', φ x' ∂stateKernel G hG ν_η ν_ε (x, u) =
      ∫⁻ e, ∫⁻ v, φ (G (x, u, e, v)) ∂ν_ε ∂ν_η := by
  have hψ : Measurable (fun ev : E × V ↦ G (x, u, ev.1, ev.2)) :=
    hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [stateKernel_apply_eq_map, lintegral_map hφ hψ]
  exact lintegral_prod (fun ev : E × V ↦ φ (G (x, u, ev.1, ev.2))) (hφ.comp hψ).aemeasurable

theorem integral_stateKernel {𝒳 𝒰 E V F : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V) [IsFiniteMeasure ν_η] [IsFiniteMeasure ν_ε]
    (x : 𝒳) (u : 𝒰) {φ : 𝒳 → F} (hφ : Integrable φ (stateKernel G hG ν_η ν_ε (x, u))) :
    ∫ x', φ x' ∂stateKernel G hG ν_η ν_ε (x, u) =
      ∫ e, ∫ v, φ (G (x, u, e, v)) ∂ν_ε ∂ν_η := by
  have hψ : Measurable (fun ev : E × V ↦ G (x, u, ev.1, ev.2)) :=
    hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [stateKernel_apply_eq_map] at hφ ⊢
  rw [integral_map hψ.aemeasurable hφ.aestronglyMeasurable]
  exact integral_prod (fun ev : E × V ↦ φ (G (x, u, ev.1, ev.2)))
    ((integrable_map_measure hφ.aestronglyMeasurable hψ.aemeasurable).mp hφ)

theorem stateKernel_apply_withDensity {𝒳 𝒰 E V : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ref_η : Measure E) (ref_ε : Measure V) [SigmaFinite ref_ε]
    (f_η : E → ℝ≥0∞) (f_ε : V → ℝ≥0∞) (hf_η : Measurable f_η) (hf_ε : Measurable f_ε)
    [IsFiniteMeasure (ref_η.withDensity f_η)] [IsFiniteMeasure (ref_ε.withDensity f_ε)]
    (x : 𝒳) (u : 𝒰) {C : Set 𝒳} (hC : MeasurableSet C) :
    stateKernel G hG (ref_η.withDensity f_η) (ref_ε.withDensity f_ε) (x, u) C =
      ∫⁻ e, ∫⁻ v, f_η e * (f_ε v * C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, e, v)))
        ∂ref_ε ∂ref_η := by
  have hGe : ∀ e, Measurable fun v ↦ C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, e, v)) :=
    fun e ↦ measurable_const.indicator
      (hG.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        measurable_id))) hC)
  have hInt : Measurable fun e ↦
      ∫⁻ v, f_ε v * C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, e, v)) ∂ref_ε := by
    have hJoint : Measurable fun ev : E × V ↦
        f_ε ev.2 * C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, ev.1, ev.2)) :=
      (hf_ε.comp measurable_snd).mul
        (measurable_const.indicator (hG.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)) hC))
    exact hJoint.lintegral_prod_right'
  rw [stateKernel_apply G hG _ _ x u hC]
  simp_rw [lintegral_withDensity_eq_lintegral_mul _ hf_ε (hGe _), Pi.mul_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf_η hInt]
  congr with e
  dsimp only [Pi.mul_apply]
  rw [← lintegral_const_mul (f_η e)
    (f := fun v ↦ f_ε v * C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, e, v))) (hf_ε.mul (hGe e))]

/-! ### Finite measurable primary partition, observable classes, and observation process -/

/-- Finite measurable partition $\mathcal{P}_X = \{A_1, \dots, A_m\}$ of the state space
$\mathcal{X}$. -/
@[ext]
structure PrimaryPartition (𝒳 : Type*) [MeasurableSpace 𝒳] (m : ℕ) where
  /-- The $m$ elementary partition cells. -/
  cell : Fin m → Set 𝒳
  /-- Every cell is Borel measurable. -/
  measurableSet_cell : ∀ i, MeasurableSet (cell i)
  /-- Distinct cells are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (cell i) (cell j)
  /-- The cells cover the whole state space $\mathcal{X}$. -/
  iUnion_eq_univ : (⋃ i, cell i) = Set.univ

theorem PrimaryPartition.existsUnique_mem_cell {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : PrimaryPartition 𝒳 m) (x : 𝒳) :
    ∃! i : Fin m, x ∈ P.cell i := by
  have hx : x ∈ ⋃ i, P.cell i := P.iUnion_eq_univ.symm ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦
    (P.pairwiseDisjoint (Ne.symm hji)).le_bot ⟨hi, hj⟩⟩

theorem PrimaryPartition.sum_indicator_cell {𝒳 E : Type*} [MeasurableSpace 𝒳]
    [AddCommMonoid E] {m : ℕ} (P : PrimaryPartition 𝒳 m) (φ : 𝒳 → E) (x : 𝒳) :
    ∑ i : Fin m, (P.cell i).indicator φ x = φ x := by
  obtain ⟨i₀, hi₀, huniq⟩ := P.existsUnique_mem_cell x
  rw [Finset.sum_eq_single i₀]
  · exact indicator_of_mem hi₀ φ
  · intro j _ hji
    exact indicator_of_notMem (fun hj ↦ hji (huniq j hj)) φ
  · intro hi₀_mem; exact (hi₀_mem (Finset.mem_univ i₀)).elim

theorem PrimaryPartition.sum_measure_inter_cell {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : PrimaryPartition 𝒳 m) (μ : Measure 𝒳) {C : Set 𝒳} (hC : MeasurableSet C) :
    ∑ i : Fin m, μ (C ∩ P.cell i) = μ C := by
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin m)), C ∩ P.cell i) = C := by
    simp only [Finset.mem_univ, iUnion_true]
    rw [← inter_iUnion, P.iUnion_eq_univ, inter_univ]
  conv_rhs => rw [← hcov]
  exact (measure_biUnion_finset
    (fun i _ j _ hij ↦ (P.pairwiseDisjoint hij).mono inter_subset_right inter_subset_right)
    (fun i _ ↦ hC.inter (P.measurableSet_cell i))).symm

/-- Finite measurable partition of $\mathcal{X}$ together with $r$ pairwise disjoint nonempty cell
index groups $J_1, \dots, J_r \subseteq \{1, \dots, m\}$ generating the observable classes
$O_1, \dots, O_r$ and the residual class $O_{r+1} = \mathcal{X} \setminus \bigcup_{j=1}^r O_j$. -/
structure ObservablePartition (𝒳 : Type*) [MeasurableSpace 𝒳] (m r : ℕ)
    extends PrimaryPartition 𝒳 m where
  /-- Nonempty cell-index subsets generating the first $r$ observable classes. -/
  classIndices : Fin r → Finset (Fin m)
  /-- Each explicit observable class index set $J_j$ is nonempty. -/
  classIndices_nonempty : ∀ j, (classIndices j).Nonempty
  /-- Distinct observable class index sets $J_j, J_k$ are disjoint. -/
  pairwiseDisjoint_classIndices : Pairwise fun j k ↦ Disjoint (classIndices j) (classIndices k)

namespace ObservablePartition

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ} (P : ObservablePartition 𝒳 m r)

/-- Residual cell-index set $J_{r+1} = \{1, \dots, m\} \setminus \bigcup_{j=1}^r J_j$. -/
def residualIndices : Finset (Fin m) :=
  Finset.univ \ Finset.biUnion Finset.univ P.classIndices

/-- Extended family of cell-index sets $J_1, \dots, J_r, J_{r+1}$ indexed by `Fin (r + 1)`. -/
def allClassIndices : Fin (r + 1) → Finset (Fin m) :=
  Fin.lastCases P.residualIndices P.classIndices

@[simp]
theorem allClassIndices_castSucc (j : Fin r) :
    P.allClassIndices j.castSucc = P.classIndices j := by
  simp [allClassIndices]

@[simp]
theorem allClassIndices_last :
    P.allClassIndices (Fin.last r) = P.residualIndices := by
  simp [allClassIndices]

/-- Observable classes $O_1, \dots, O_r, O_{r+1}$ indexed by `Fin (r + 1)`, with
$O_j = \bigcup_{i \in J_j} A_i$ for $j < r$ and $O_{r+1} = \mathcal{X} \setminus \bigcup_{j=1}^r
O_j$ at `Fin.last r`. -/
def obsClass : Fin (r + 1) → Set 𝒳 :=
  Fin.lastCases ((⋃ j : Fin r, ⋃ i ∈ P.classIndices j, P.cell i)ᶜ)
    (fun j ↦ ⋃ i ∈ P.classIndices j, P.cell i)

@[simp]
theorem obsClass_castSucc (j : Fin r) :
    P.obsClass j.castSucc = ⋃ i ∈ P.classIndices j, P.cell i := by
  simp [obsClass]

@[simp]
theorem obsClass_last :
    P.obsClass (Fin.last r) = (⋃ j : Fin r, P.obsClass j.castSucc)ᶜ := by
  simp [obsClass]

theorem pairwiseDisjoint_allClassIndices :
    Pairwise fun j k : Fin (r + 1) ↦ Disjoint (P.allClassIndices j) (P.allClassIndices k) := by
  intro j k hjk
  induction j using Fin.lastCases with
  | last =>
    induction k using Fin.lastCases with
    | last => exact (hjk rfl).elim
    | cast k' =>
      simp only [allClassIndices_last, allClassIndices_castSucc, residualIndices,
        Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        not_exists]
      exact fun i hi hk' ↦ hi k' hk'
  | cast j' =>
    induction k using Fin.lastCases with
    | last =>
      simp only [allClassIndices_castSucc, allClassIndices_last, residualIndices,
        Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        not_exists]
      exact fun i hj' hnot ↦ hnot j' hj'
    | cast k' =>
      rw [allClassIndices_castSucc, allClassIndices_castSucc]
      exact P.pairwiseDisjoint_classIndices fun h ↦ hjk (congrArg Fin.castSucc h)

theorem biUnion_allClassIndices_eq_univ :
    Finset.biUnion Finset.univ P.allClassIndices = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  by_cases hi : ∃ j : Fin r, i ∈ P.classIndices j
  · obtain ⟨j, hj⟩ := hi
    exact ⟨j.castSucc, by simpa using hj⟩
  · refine ⟨Fin.last r, ?_⟩
    simpa [residualIndices] using hi

theorem obsClass_eq_biUnion_allClassIndices (j : Fin (r + 1)) :
    P.obsClass j = ⋃ i ∈ P.allClassIndices j, P.cell i := by
  refine Fin.lastCases ?_ (fun j' ↦ by simp) j
  rw [obsClass_last, allClassIndices_last]
  ext x
  obtain ⟨i₀, hi₀, huniq⟩ := P.existsUnique_mem_cell x
  simp only [obsClass_castSucc, mem_compl_iff, mem_iUnion, residualIndices, Finset.mem_sdiff,
    Finset.mem_univ, Finset.mem_biUnion, true_and, not_exists]
  constructor
  · intro hx
    exact ⟨i₀, fun j' hj' ↦ hx j' i₀ hj' hi₀, hi₀⟩
  · rintro ⟨i, hi_not, hxi⟩ j' i' hi' hxi'
    have hi_eq : i = i₀ := huniq i hxi
    have hi'_eq : i' = i₀ := huniq i' hxi'
    exact hi_not j' (hi_eq.symm ▸ hi'_eq ▸ hi')

theorem measurableSet_obsClass (j : Fin (r + 1)) : MeasurableSet (P.obsClass j) := by
  rw [P.obsClass_eq_biUnion_allClassIndices]
  exact (P.allClassIndices j).measurableSet_biUnion fun i _ ↦ P.measurableSet_cell i

theorem pairwiseDisjoint_obsClass :
    Pairwise fun j k : Fin (r + 1) ↦ Disjoint (P.obsClass j) (P.obsClass k) := by
  intro j k hjk
  simp_rw [P.obsClass_eq_biUnion_allClassIndices, disjoint_iUnion_left, disjoint_iUnion_right]
  intro i₁ hi₁ i₂ hi₂
  refine P.pairwiseDisjoint fun h_eq ↦ ?_
  subst h_eq
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint_allClassIndices hjk) hi₁ hi₂

theorem iUnion_obsClass_eq_univ : (⋃ j : Fin (r + 1), P.obsClass j) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : ∃ j : Fin r, x ∈ P.obsClass j.castSucc
  · obtain ⟨j, hj⟩ := hx
    exact ⟨j.castSucc, hj⟩
  · refine ⟨Fin.last r, ?_⟩
    simpa [obsClass_last, mem_iUnion] using hx

/-- The observable classes $(O_1, \dots, O_{r+1})$ viewed as a `PrimaryPartition` of
$\mathcal{X}$. -/
def toObservablePrimaryPartition : PrimaryPartition 𝒳 (r + 1) where
  cell := P.obsClass
  measurableSet_cell := P.measurableSet_obsClass
  pairwiseDisjoint := P.pairwiseDisjoint_obsClass
  iUnion_eq_univ := P.iUnion_obsClass_eq_univ

theorem residualClass_eq_empty_iff :
    P.obsClass (Fin.last r) = ∅ ↔ (⋃ j : Fin r, P.obsClass j.castSucc) = Set.univ := by
  rw [obsClass_last, compl_empty_iff]

theorem existsUnique_mem_obsClass (x : 𝒳) : ∃! j : Fin (r + 1), x ∈ P.obsClass j :=
  P.toObservablePrimaryPartition.existsUnique_mem_cell x

/-- Deterministic class-label map $h : \mathcal{X} \to \mathsf{O}$ sending $x \in \mathcal{X}$ to
the unique observable class index $j \in \{1, \dots, r + 1\}$ with $x \in O_j$. -/
noncomputable def obsClassMap (x : 𝒳) : Fin (r + 1) :=
  (P.toObservablePrimaryPartition.existsUnique_mem_cell x).choose

theorem mem_obsClass_obsClassMap (x : 𝒳) : x ∈ P.obsClass (P.obsClassMap x) :=
  (P.toObservablePrimaryPartition.existsUnique_mem_cell x).choose_spec.1

@[simp]
theorem obsClassMap_eq_iff {x : 𝒳} {j : Fin (r + 1)} :
    P.obsClassMap x = j ↔ x ∈ P.obsClass j := by
  constructor
  · rintro rfl; exact P.mem_obsClass_obsClassMap x
  · intro hj
    exact ((P.toObservablePrimaryPartition.existsUnique_mem_cell x).choose_spec.2 j hj).symm

@[simp]
theorem preimage_obsClassMap_singleton (j : Fin (r + 1)) :
    P.obsClassMap ⁻¹' {j} = P.obsClass j := by
  ext x; simp

theorem preimage_obsClassMap (S : Set (Fin (r + 1))) :
    P.obsClassMap ⁻¹' S = ⋃ j ∈ S, P.obsClass j := by
  ext x
  simp only [mem_preimage, mem_iUnion, exists_prop]
  exact ⟨fun h ↦ ⟨P.obsClassMap x, h, P.mem_obsClass_obsClassMap x⟩,
    fun ⟨j, hjS, hxj⟩ ↦ (P.obsClassMap_eq_iff.mpr hxj).symm ▸ hjS⟩

@[fun_prop]
theorem measurable_obsClassMap : Measurable P.obsClassMap := by
  intro S _
  rw [P.preimage_obsClassMap]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite S) fun j _ ↦ P.measurableSet_obsClass j

end ObservablePartition

/-- Stochastic observation process $Y_t(\omega) = h(X_t(\omega))$ induced by an
`ObservablePartition` and a hidden state process $X$. -/
noncomputable def obsProcess {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (P : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (t : ℕ) (ω : Ω) : Fin (r + 1) :=
  P.obsClassMap (X t ω)

@[simp, grind =]
theorem obsProcess_apply {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (P : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    obsProcess P X t ω = P.obsClassMap (X t ω) := rfl

theorem obsProcess_eq_iff {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (P : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (t : ℕ) (ω : Ω) (j : Fin (r + 1)) :
    obsProcess P X t ω = j ↔ X t ω ∈ P.obsClass j :=
  P.obsClassMap_eq_iff

theorem setOf_obsProcess_eq {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (P : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (t : ℕ) (j : Fin (r + 1)) :
    {ω | obsProcess P X t ω = j} = {ω | X t ω ∈ P.obsClass j} := by
  ext ω; simp

theorem preimage_obsProcess_singleton {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (P : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (t : ℕ) (j : Fin (r + 1)) :
    obsProcess P X t ⁻¹' {j} = X t ⁻¹' P.obsClass j :=
  setOf_obsProcess_eq P X t j

theorem indicator_obsProcess_eq {Ω 𝒳 α : Type*} [MeasurableSpace 𝒳] [Zero α] {m r : ℕ}
    (P : ObservablePartition 𝒳 m r) (X : ℕ → Ω → 𝒳) (c : α) (t : ℕ) (j : Fin (r + 1)) (ω : Ω) :
    {ω' | obsProcess P X t ω' = j}.indicator (fun _ ↦ c) ω =
      (P.obsClass j).indicator (fun _ ↦ c) (X t ω) := by
  by_cases h : X t ω ∈ P.obsClass j <;> simp [h]

theorem measurable_obsProcess {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {m r : ℕ}
    (P : ObservablePartition 𝒳 m r) {X : ℕ → Ω → 𝒳} {t : ℕ} (hX : Measurable (X t)) :
    Measurable (obsProcess P X t) :=
  P.measurable_obsClassMap.comp hX

end Papers.arxiv_2608_13825
