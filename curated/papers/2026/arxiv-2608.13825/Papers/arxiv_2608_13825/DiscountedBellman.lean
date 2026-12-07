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

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import PaperLib.MeasureTheory.Constructions.FilippovSelection
public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Papers.arxiv_2608_13825.InformationState

/-!
# Discounted Optimal Control and Bellman Contraction

Infinite-horizon discounted optimal control for the information-state MDP with $\mathcal{U}(I) =
\mathcal{U}$ under standard Lean axioms: Ionescu–Tulcea trajectory laws for admissible policies on
$\mathcal{I}$, bounded stage costs and filtered costs $g(I, u)$, discounted cost
$J_{\boldsymbol{\gamma}}(I)$ and optimal value $V^*(I)$, the Bellman $\alpha$-contraction
$\mathcal{B}$ on $B_b(\mathcal{I})$ with fixed point $V$, identification $V = V^*$ under
Assumption 5 on standard Borel action spaces via Sainte-Beuve–Aumann measurable selection, and
uniform Markov $\varepsilon$-optimal policies.

## Main declarations

* `Papers.arxiv_2608_13825.InfoTrajStage`, `Papers.arxiv_2608_13825.RandomizedHistoryPolicy`,
  `Papers.arxiv_2608_13825.policyTrajMeasure`, `Papers.arxiv_2608_13825.BoundedStageCost`,
  `Papers.arxiv_2608_13825.policyDiscountedCost`, `Papers.arxiv_2608_13825.MeasurableDPModel`,
  `Papers.arxiv_2608_13825.bellmanOp`, `Papers.arxiv_2608_13825.bellmanFixedPoint`,
  `Papers.arxiv_2608_13825.bellmanFixedPoint_eq_optimalDiscountedValue`,
  `Papers.arxiv_2608_13825.exists_deterministicMarkovPolicy_le_optimalDiscountedValue_add`.

## Source correspondence

* Section 6.1–6.5 (, Assumptions 4–5, Propositions 10–11,
  Theorem 6, `arXiv:2608.13825v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology
universe u

private theorem measurable_sub_prodMk {Ω β γ : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace β]
    [MeasurableSpace γ] {f : Ω → β} {g : Ω → γ} (hf : Measurable[𝒢] f) (hg : Measurable[𝒢] g) :
    Measurable[𝒢] fun ω ↦ (f ω, g ω) := @Measurable.prodMk Ω 𝒢 β γ _ _ f g hf hg
private theorem prob_isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
private theorem integrable_and_abs_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (B : ℝ) (hf_le : ∀ x, |f x| ≤ B) :
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ max B 0 := by
  have hInt : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable (max B 0)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hf_le x).trans (le_max_left B 0))
  refine ⟨hInt, ?_⟩; rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hInt.norm
    (integrable_const (max B 0)) fun x ↦ by
      rw [Real.norm_eq_abs]; exact (hf_le x).trans (le_max_left B 0)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul]))

/-! ### Trajectory stage space and admissible policy hierarchy -/
/-- Stage-$n$ coordinate space ($\mathcal{I}$ at $0$, $\mathcal{U} \times \mathcal{I}$ at $n+1$). -/
@[reducible] def InfoTrajStage {𝒳 : Type u} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (𝒰 : Type u) : ℕ → Type u
  | 0 => InfoSpace Part | _ + 1 => 𝒰 × InfoSpace Part
/-- Coordinatewise Borel $\sigma$-algebra on each trajectory stage `InfoTrajStage Part 𝒰 n`. -/
instance instMeasurableSpaceInfoTrajStage {𝒳 𝒰 : Type u} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {m r : ℕ} (Part : ObservablePartition 𝒳 m r) : ∀ n, MeasurableSpace (InfoTrajStage Part 𝒰 n)
  | 0 => inferInstanceAs (MeasurableSpace (InfoSpace Part))
  | _ + 1 => inferInstanceAs (MeasurableSpace (𝒰 × InfoSpace Part))
section PolicyStructures
variable {𝒳 : Type u} [MeasurableSpace 𝒳] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
  (𝒰 : Type u) [MeasurableSpace 𝒰]
/-- Admissible randomized history-dependent policy $\boldsymbol{\gamma}$ on $\mathcal{I}$. -/
structure RandomizedHistoryPolicy where
  /-- Stage-$t$ randomized action kernel $\gamma_t(\cdot \mid H_t^{\mathrm{I}})$. -/
  kernel : ∀ t : ℕ, Kernel (Π i : Finset.Iic t, InfoTrajStage Part 𝒰 i) 𝒰
  /-- Every stage kernel $\gamma_t$ is a Markov kernel. -/
  isMarkov : ∀ t : ℕ, IsMarkovKernel (kernel t) := by infer_instance
/-- Markov randomized policy $\{\varphi_t\}_{t \ge 0}$ conditioned solely on $I_t$. -/
structure MarkovRandomizedPolicy where
  /-- Stage-$t$ Markov action kernel $\varphi_t(\cdot \mid I)$. -/
  φ : ℕ → Kernel (InfoSpace Part) 𝒰
  /-- Every stage kernel $\varphi_t$ is a Markov kernel. -/
  isMarkov : ∀ t : ℕ, IsMarkovKernel (φ t) := by infer_instance
/-- Stationary randomized policy $\varphi(\cdot \mid I)$ applying one Markov kernel at all $t$. -/
structure StationaryRandomizedPolicy where
  /-- Time-homogeneous Markov action kernel $\varphi(\cdot \mid I)$. -/
  φ : Kernel (InfoSpace Part) 𝒰
  /-- The action kernel $\varphi$ is a Markov kernel. -/
  isMarkov : IsMarkovKernel φ := by infer_instance
/-- Deterministic Markov policy $\{f_t\}_{t \ge 0}$ given by Borel measurable stage selectors. -/
structure DeterministicMarkovPolicy where
  /-- Stage-$t$ Borel measurable action selector $f_t : \mathcal{I} \to \mathcal{U}$. -/
  selector : ℕ → InfoSpace Part → 𝒰
  /-- Each stage selector $f_t$ is Borel measurable. -/
  measurable_selector : ∀ t : ℕ, Measurable (selector t)
/-- Stationary deterministic policy $f : \mathcal{I} \to \mathcal{U}$ with a Borel selector. -/
structure StationaryDeterministicPolicy where
  /-- Time-homogeneous Borel measurable action selector $f : \mathcal{I} \to \mathcal{U}$. -/
  selector : InfoSpace Part → 𝒰
  /-- Borel measurability of the selector $f$. -/
  measurable_selector : Measurable selector
end PolicyStructures
attribute [instance] RandomizedHistoryPolicy.isMarkov MarkovRandomizedPolicy.isMarkov
  StationaryRandomizedPolicy.isMarkov

section TrajectoryAndPolicies
variable {𝒳 𝒰 : Type u} [MeasurableSpace 𝒳] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
/-- Current information state $I_t$ extracted from a trajectory prefix up to stage $t$. -/
def trajPrefixCurrentInfo : ∀ t : ℕ, (Π i : Finset.Iic t, InfoTrajStage Part 𝒰 i) → InfoSpace Part
  | 0, h => h ⟨0, Finset.mem_Iic.mpr le_rfl⟩ | t + 1, h => (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).2
/-- Stage-$t$ information state $I_t$ along a full trajectory $\omega$. -/
def trajState : ℕ → (Π n, InfoTrajStage Part 𝒰 n) → InfoSpace Part
  | 0, ω => ω 0 | t + 1, ω => (ω (t + 1)).2
@[simp, grind =] theorem trajState_zero (ω : Π n, InfoTrajStage Part 𝒰 n) :
    trajState 0 ω = ω 0 := rfl
@[simp, grind =] theorem trajState_succ (t : ℕ) (ω : Π n, InfoTrajStage Part 𝒰 n) :
    trajState (t + 1) ω = (ω (t + 1)).2 := rfl
theorem trajState_eq_trajPrefixCurrentInfo_frestrictLe (t : ℕ) (ω : Π n, InfoTrajStage Part 𝒰 n) :
    trajState t ω = trajPrefixCurrentInfo t (Preorder.frestrictLe t ω) := by cases t <;> rfl
/-- Stage-$t$ control action $U_t$ along a full trajectory $\omega$. -/
def trajAction (t : ℕ) (ω : Π n, InfoTrajStage Part 𝒰 n) : 𝒰 := (ω (t + 1)).1
@[simp, grind =] theorem trajAction_apply (t : ℕ) (ω : Π n, InfoTrajStage Part 𝒰 n) :
    trajAction t ω = (ω (t + 1)).1 := rfl
variable [MeasurableSpace 𝒰]
theorem measurable_trajPrefixCurrentInfo (t : ℕ) :
    Measurable (trajPrefixCurrentInfo (Part := Part) (𝒰 := 𝒰) t) := by
  cases t with
  | zero =>
    exact @measurable_pi_apply (Finset.Iic 0) (fun i ↦ InfoTrajStage Part 𝒰 i) _ ⟨0, by simp⟩
  | succ t =>
    exact measurable_snd.comp (@measurable_pi_apply (Finset.Iic (t + 1))
      (fun i ↦ InfoTrajStage Part 𝒰 i) _ ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩)
theorem measurable_trajState (t : ℕ) : Measurable (trajState (Part := Part) (𝒰 := 𝒰) t) := by
  cases t with
  | zero => exact @measurable_pi_apply ℕ (InfoTrajStage Part 𝒰) _ 0
  | succ t => exact measurable_snd.comp (@measurable_pi_apply ℕ (InfoTrajStage Part 𝒰) _ (t + 1))
theorem measurable_trajAction (t : ℕ) : Measurable (trajAction (Part := Part) (𝒰 := 𝒰) t) :=
  measurable_fst.comp (@measurable_pi_apply ℕ (InfoTrajStage Part 𝒰) _ (t + 1))
@[ext] theorem RandomizedHistoryPolicy.ext {γ₁ γ₂ : RandomizedHistoryPolicy Part 𝒰}
    (h : ∀ t, γ₁.kernel t = γ₂.kernel t) : γ₁ = γ₂ := by cases γ₁; cases γ₂; congr; exact funext h
@[ext] theorem MarkovRandomizedPolicy.ext {π₁ π₂ : MarkovRandomizedPolicy Part 𝒰}
    (h : ∀ t, π₁.φ t = π₂.φ t) : π₁ = π₂ := by cases π₁; cases π₂; congr; exact funext h
@[ext] theorem StationaryRandomizedPolicy.ext {π₁ π₂ : StationaryRandomizedPolicy Part 𝒰}
    (h : π₁.φ = π₂.φ) : π₁ = π₂ := by cases π₁; cases π₂; congr
@[ext] theorem DeterministicMarkovPolicy.ext {π₁ π₂ : DeterministicMarkovPolicy Part 𝒰}
    (h : ∀ t I, π₁.selector t I = π₂.selector t I) : π₁ = π₂ := by
  cases π₁; cases π₂; congr; ext t I; exact h t I
@[ext] theorem StationaryDeterministicPolicy.ext {π₁ π₂ : StationaryDeterministicPolicy Part 𝒰}
    (h : ∀ I, π₁.selector I = π₂.selector I) : π₁ = π₂ := by
  cases π₁; cases π₂; congr; ext I; exact h I
/-- Nonemptiness of `RandomizedHistoryPolicy` when $\mathcal{U}$ is nonempty. -/
instance instNonemptyRandomizedHistoryPolicy [h𝒰 : Nonempty 𝒰] (Part : ObservablePartition 𝒳 m r) :
    Nonempty (RandomizedHistoryPolicy Part 𝒰) :=
  ⟨{ kernel := fun _ ↦ Kernel.const _ (Measure.dirac h𝒰.some) }⟩
/-- Embed a Markov randomized policy into `RandomizedHistoryPolicy` via `trajPrefixCurrentInfo`. -/
noncomputable def MarkovRandomizedPolicy.toRandomizedHistoryPolicy
    (π : MarkovRandomizedPolicy Part 𝒰) : RandomizedHistoryPolicy Part 𝒰 :=
  { kernel := fun t ↦ (π.φ t).comap (trajPrefixCurrentInfo t) (measurable_trajPrefixCurrentInfo t) }
@[simp] theorem MarkovRandomizedPolicy.toRandomizedHistoryPolicy_kernel_apply
    (π : MarkovRandomizedPolicy Part 𝒰) (t : ℕ) (h : Π i : Finset.Iic t, InfoTrajStage Part 𝒰 i) :
    π.toRandomizedHistoryPolicy.kernel t h = π.φ t (trajPrefixCurrentInfo t h) :=
  Kernel.comap_apply _ (measurable_trajPrefixCurrentInfo t) h
/-- View a stationary randomized policy as a `MarkovRandomizedPolicy`. -/
def StationaryRandomizedPolicy.toMarkovRandomizedPolicy (π : StationaryRandomizedPolicy Part 𝒰) :
    MarkovRandomizedPolicy Part 𝒰 := { φ := fun _ ↦ π.φ }
/-- Embed a stationary randomized policy into `RandomizedHistoryPolicy`. -/
noncomputable def StationaryRandomizedPolicy.toRandomizedHistoryPolicy
    (π : StationaryRandomizedPolicy Part 𝒰) : RandomizedHistoryPolicy Part 𝒰 :=
  π.toMarkovRandomizedPolicy.toRandomizedHistoryPolicy
/-- View a deterministic Markov policy as a `MarkovRandomizedPolicy` via Dirac kernels. -/
noncomputable def DeterministicMarkovPolicy.toMarkovRandomizedPolicy
    (π : DeterministicMarkovPolicy Part 𝒰) : MarkovRandomizedPolicy Part 𝒰 :=
  { φ := fun t ↦ Kernel.deterministic (π.selector t) (π.measurable_selector t) }
/-- Embed a deterministic Markov policy into `RandomizedHistoryPolicy`. -/
noncomputable def DeterministicMarkovPolicy.toRandomizedHistoryPolicy
    (π : DeterministicMarkovPolicy Part 𝒰) : RandomizedHistoryPolicy Part 𝒰 :=
  π.toMarkovRandomizedPolicy.toRandomizedHistoryPolicy
@[simp] theorem DeterministicMarkovPolicy.toRandomizedHistoryPolicy_kernel_apply
    (π : DeterministicMarkovPolicy Part 𝒰) (t : ℕ)
    (h : Π i : Finset.Iic t, InfoTrajStage Part 𝒰 i) :
    π.toRandomizedHistoryPolicy.kernel t h =
      Measure.dirac (π.selector t (trajPrefixCurrentInfo t h)) := by
  rw [DeterministicMarkovPolicy.toRandomizedHistoryPolicy,
    MarkovRandomizedPolicy.toRandomizedHistoryPolicy_kernel_apply,
    DeterministicMarkovPolicy.toMarkovRandomizedPolicy, Kernel.deterministic_apply]
/-- View a stationary deterministic policy as a `StationaryRandomizedPolicy` via a Dirac kernel. -/
noncomputable def StationaryDeterministicPolicy.toStationaryRandomizedPolicy
    (π : StationaryDeterministicPolicy Part 𝒰) : StationaryRandomizedPolicy Part 𝒰 :=
  { φ := Kernel.deterministic π.selector π.measurable_selector }
/-- View a stationary deterministic policy as a `DeterministicMarkovPolicy`. -/
def StationaryDeterministicPolicy.toDeterministicMarkovPolicy
    (π : StationaryDeterministicPolicy Part 𝒰) : DeterministicMarkovPolicy Part 𝒰 :=
  { selector := fun _ ↦ π.selector, measurable_selector := fun _ ↦ π.measurable_selector }
/-- Embed a stationary deterministic policy into `RandomizedHistoryPolicy`. -/
noncomputable def StationaryDeterministicPolicy.toRandomizedHistoryPolicy
    (π : StationaryDeterministicPolicy Part 𝒰) : RandomizedHistoryPolicy Part 𝒰 :=
  π.toStationaryRandomizedPolicy.toRandomizedHistoryPolicy
section TrajMeasureAPI
variable (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K]
/-- One-step transition kernel from $H_t^{\mathrm{I}}$ to $(U_t, I_{t+1})$ under $\mathcal{K}$. -/
noncomputable def policyStepKernel (γ : RandomizedHistoryPolicy Part 𝒰) (t : ℕ) :
    Kernel (Π i : Finset.Iic t, InfoTrajStage Part 𝒰 i) (InfoTrajStage Part 𝒰 (t + 1)) :=
  γ.kernel t ⊗ₖ K.comap (fun p ↦ (trajPrefixCurrentInfo t p.1, p.2))
    ((measurable_trajPrefixCurrentInfo t).prodMap measurable_id)
/-- Markov property of the one-step trajectory kernel `policyStepKernel`. -/
instance instIsMarkovKernelPolicyStepKernel (γ : RandomizedHistoryPolicy Part 𝒰) (t : ℕ) :
    IsMarkovKernel (policyStepKernel K γ t) := by dsimp only [policyStepKernel]; infer_instance
/-- Canonical Ionescu–Tulcea trajectory measure $\mathbb{P}_{I_0}^{\boldsymbol{\gamma}}$. -/
noncomputable def policyTrajMeasure (γ : RandomizedHistoryPolicy Part 𝒰) (I₀ : InfoSpace Part) :
    Measure (Π n, InfoTrajStage Part 𝒰 n) :=
  Kernel.trajMeasure (Measure.dirac I₀) (policyStepKernel K γ)
/-- Probability-measure instance for the Ionescu–Tulcea law `policyTrajMeasure`. -/
instance instIsProbabilityMeasurePolicyTrajMeasure (γ : RandomizedHistoryPolicy Part 𝒰)
    (I₀ : InfoSpace Part) : IsProbabilityMeasure (policyTrajMeasure K γ I₀) := by
  dsimp only [policyTrajMeasure]; infer_instance
theorem map_trajState_zero_policyTrajMeasure (γ : RandomizedHistoryPolicy Part 𝒰)
    (I₀ : InfoSpace Part) : (policyTrajMeasure K γ I₀).map (trajState 0) = Measure.dirac I₀ := by
  let e := MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ InfoTrajStage Part 𝒰 i)
  change Measure.map (⇑e ∘ Preorder.frestrictLe 0) (policyTrajMeasure K γ I₀) = Measure.dirac I₀
  rw [← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0), policyTrajMeasure,
    Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map e.measurable e.symm.measurable, MeasurableEquiv.self_comp_symm, Measure.map_id]
theorem integral_trajState_zero_policyTrajMeasure (γ : RandomizedHistoryPolicy Part 𝒰)
    (I₀ : InfoSpace Part) {f : InfoSpace Part → ℝ} (hf : Measurable f) :
    ∫ ω, f (trajState 0 ω) ∂policyTrajMeasure K γ I₀ = f I₀ := by
  rw [← integral_map (measurable_trajState 0).aemeasurable hf.aestronglyMeasurable,
    map_trajState_zero_policyTrajMeasure, integral_dirac' f I₀ hf.stronglyMeasurable]
private theorem map_trajState_eq_map_frestrictLe (μ : Measure (Π n, InfoTrajStage Part 𝒰 n))
    (t : ℕ) :
    μ.map (trajState t) = (μ.map (Preorder.frestrictLe t)).map (trajPrefixCurrentInfo t) := by
  rw [Measure.map_map (measurable_trajPrefixCurrentInfo t) (Preorder.measurable_frestrictLe t),
    show (trajPrefixCurrentInfo (Part := Part) (𝒰 := 𝒰) t ∘ Preorder.frestrictLe t) =
      trajState t from funext fun ω ↦ (trajState_eq_trajPrefixCurrentInfo_frestrictLe t ω).symm]
private theorem compProd_policyStepKernel (γ : RandomizedHistoryPolicy Part 𝒰)
    (I₀ : InfoSpace Part) (t : ℕ) :
    (Measurable fun ω : Π n, InfoTrajStage Part 𝒰 n ↦ (Preorder.frestrictLe t ω, ω (t + 1))) ∧
      ((policyTrajMeasure K γ I₀).map (Preorder.frestrictLe t)) ⊗ₘ policyStepKernel K γ t =
        (policyTrajMeasure K γ I₀).map fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1)) :=
  ⟨(Preorder.measurable_frestrictLe t).prodMk (@measurable_pi_apply ℕ (InfoTrajStage Part 𝒰) _ _),
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure⟩
private theorem integral_step_policyTrajMeasure {g : InfoSpace Part → 𝒰 → ℝ}
    (hg : Measurable (Function.uncurry g)) {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g) (α : ℝ)
    (v : BoundedBorelMap (InfoSpace Part) ℝ) (γ : RandomizedHistoryPolicy Part 𝒰)
    (I₀ : InfoSpace Part) (t : ℕ) :
    ∫ ω, g (trajState t ω) (trajAction t ω) ∂policyTrajMeasure K γ I₀ +
      α * ∫ ω, v (trajState (t + 1) ω) ∂policyTrajMeasure K γ I₀ =
    ∫ h, (∫ u, (g (trajPrefixCurrentInfo t h) u +
        α * ∫ I', v I' ∂K (trajPrefixCurrentInfo t h, u)) ∂γ.kernel t h)
      ∂(policyTrajMeasure K γ I₀).map (Preorder.frestrictLe t) := by
  let μ := policyTrajMeasure K γ I₀; let ν := μ.map (Preorder.frestrictLe t)
  have : IsProbabilityMeasure ν := prob_isProbMap μ (Preorder.measurable_frestrictLe t)
  let Φ : (Π i : Finset.Iic t, InfoTrajStage Part 𝒰 i) × InfoTrajStage Part 𝒰 (t + 1) → ℝ :=
    fun p ↦ g (trajPrefixCurrentInfo t p.1) p.2.1 + α * v p.2.2
  have hΦ_meas : Measurable Φ :=
    (hg.comp (((measurable_trajPrefixCurrentInfo t).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).add
      (measurable_const.mul (v.measurable.comp (measurable_snd.comp measurable_snd)))
  have hΦ_bdd : ∀ p, ‖Φ p‖ ≤ max C_g 0 + |α| * ‖v‖ := fun p ↦ (norm_add_le _ _).trans (by
    rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs]
    exact add_le_add ((hg_le _ _).trans (le_max_left C_g 0))
      (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (abs_nonneg α)))
  have hm_g : Measurable fun ω : Π n, InfoTrajStage Part 𝒰 n ↦ g (trajState t ω) (trajAction t ω) :=
    hg.comp ((measurable_trajState t).prodMk (measurable_trajAction t))
  have hInt_g := (integrable_and_abs_integral_le μ hm_g C_g (fun _ ↦ hg_le _ _)).1
  have hInt_v : Integrable (fun ω ↦ α * v (trajState (t + 1) ω)) μ := by
    have := prob_isProbMap μ (measurable_trajState (t + 1))
    exact ((v.integrable (μ.map (trajState (t + 1)))).comp_measurable
      (measurable_trajState (t + 1))).const_mul α
  obtain ⟨hm_pair, hcomp⟩ := compProd_policyStepKernel K γ I₀ t
  have hlhs : ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ + α * ∫ ω, v (trajState (t + 1) ω) ∂μ =
      ∫ ω, Φ (Preorder.frestrictLe t ω, ω (t + 1)) ∂μ := by
    rw [← integral_const_mul, ← integral_add hInt_g hInt_v]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [Φ]; rw [trajState_eq_trajPrefixCurrentInfo_frestrictLe]; rfl)
  rw [hlhs, ← integral_map hm_pair.aemeasurable hΦ_meas.aestronglyMeasurable, ← hcomp,
    Measure.integral_compProd (Integrable.of_bound hΦ_meas.aestronglyMeasurable _
      (ae_of_all _ hΦ_bdd))]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
  have hm_Φh : Measurable fun q : InfoTrajStage Part 𝒰 (t + 1) ↦ Φ (h, q) :=
    hΦ_meas.comp (measurable_const.prodMk measurable_id)
  rw [policyStepKernel, ProbabilityTheory.integral_compProd (Integrable.of_bound
    hm_Φh.aestronglyMeasurable _ (ae_of_all _ fun q ↦ hΦ_bdd (h, q)))]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only; rw [Kernel.comap_apply]
  dsimp only [Φ]; rw [integral_add (integrable_const _) ((v.integrable _).const_mul α),
    integral_const, probReal_univ, one_smul, integral_const_mul]
theorem map_trajState_succ_deterministicMarkovPolicy (π : DeterministicMarkovPolicy Part 𝒰)
    (I₀ : InfoSpace Part) (t : ℕ) :
    (policyTrajMeasure K π.toRandomizedHistoryPolicy I₀).map (trajState (t + 1)) =
      K ∘ₘ (((policyTrajMeasure K π.toRandomizedHistoryPolicy I₀).map (trajState t)).map
        fun I ↦ (I, π.selector t I)) := by
  let μ := policyTrajMeasure K π.toRandomizedHistoryPolicy I₀
  have : IsProbabilityMeasure (μ.map (Preorder.frestrictLe t)) :=
    prob_isProbMap μ (Preorder.measurable_frestrictLe t)
  obtain ⟨hm_pair, hcomp⟩ := compProd_policyStepKernel K π.toRandomizedHistoryPolicy I₀ t
  have hm_gr : Measurable fun I : InfoSpace Part ↦ (I, π.selector t I) :=
    measurable_id.prodMk (π.measurable_selector t)
  ext D hD; have hm_KD : Measurable fun a : InfoSpace Part ↦ K (a, π.selector t a) D :=
    (K.measurable_coe hD).comp hm_gr
  have hfactor : (trajState (Part := Part) (𝒰 := 𝒰) (t + 1)) =
      ((Prod.snd : 𝒰 × InfoSpace Part → InfoSpace Part) ∘ Prod.snd) ∘
        fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1)) := rfl
  rw [hfactor, ← Measure.map_map (measurable_snd.comp measurable_snd) hm_pair, ← hcomp,
    Measure.map_apply (measurable_snd.comp measurable_snd) hD,
    Measure.compProd_apply ((measurable_snd.comp measurable_snd) hD),
    map_trajState_eq_map_frestrictLe μ t, Measure.bind_apply hD (Kernel.aemeasurable K),
    lintegral_map (K.measurable_coe hD) hm_gr,
    lintegral_map hm_KD (measurable_trajPrefixCurrentInfo t)]
  refine lintegral_congr fun h ↦ ?_
  have hm_Kh : Measurable fun u : 𝒰 ↦ K (trajPrefixCurrentInfo t h, u) D :=
    (K.measurable_coe hD).comp (measurable_const.prodMk measurable_id)
  change (policyStepKernel K π.toRandomizedHistoryPolicy t h) (Prod.snd ⁻¹' D) = _
  rw [policyStepKernel, Kernel.compProd_apply (measurable_snd hD),
    DeterministicMarkovPolicy.toRandomizedHistoryPolicy_kernel_apply]
  simp only [Kernel.comap_apply, preimage_preimage]; exact lintegral_dirac' _ hm_Kh
end TrajMeasureAPI
end TrajectoryAndPolicies

/-! ### Filtered one-stage cost -/
/-- Boundedness and Borel measurability of the hidden-state stage cost $c$. -/
structure BoundedStageCost {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    (c : 𝒳 × 𝒰 → ℝ) where
  /-- Joint Borel measurability of $c$ on $\mathcal{X} \times \mathcal{U}$. -/
  measurable_c : Measurable c
  /-- Uniform bound $C_c$ on $|c(x, u)|$. -/
  bound : ℝ
  /-- Nonnegativity of the stage-cost bound $C_c$. -/
  bound_nonneg : 0 ≤ bound
  /-- Pointwise bound $|c(x, u)| \le C_c$ for all $(x, u) \in \mathcal{X} \times \mathcal{U}$. -/
  abs_le : ∀ x u, |c (x, u)| ≤ bound
section FilteredCostProperties
variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ} {Part : ObservablePartition 𝒳 m r}
theorem abs_filteredCost_le {c : 𝒳 × 𝒰 → ℝ} (hc : BoundedStageCost c) (I : InfoSpace Part)
    (u : 𝒰) : |filteredCost c I u| ≤ hc.bound := by
  have hm : Measurable fun x : 𝒳 ↦ c (x, u) := hc.measurable_c.comp measurable_prodMk_right
  have h := (integrable_and_abs_integral_le (I.belief : Measure 𝒳) hm hc.bound
    (fun x ↦ hc.abs_le x u)).2; rwa [← filteredCost_apply, max_eq_left hc.bound_nonneg] at h
theorem measurable_filteredCost {c : 𝒳 × 𝒰 → ℝ} (hc : BoundedStageCost c) :
    Measurable (Function.uncurry (filteredCost c : InfoSpace Part → 𝒰 → ℝ)) := by
  let κ : Kernel (InfoSpace Part × 𝒰) 𝒳 := (TauCeti.Probability.samplingKernel 𝒳).comap
    (fun p ↦ p.1.belief) (InfoSpace.measurable_belief.comp measurable_fst)
  have hf : StronglyMeasurable fun q : (InfoSpace Part × 𝒰) × 𝒳 ↦ c (q.2, q.1.2) :=
    (hc.measurable_c.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
  simpa only [κ, Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply,
    Function.uncurry_def, filteredCost_apply] using
    (hf.integral_kernel_prod_right' (κ := κ)).measurable
theorem condExp_stageCost_ae_eq_filteredCost_of_bounded
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part) (t : ℕ)
    {c : 𝒳 × 𝒰 → ℝ} (hc : BoundedStageCost c) :
    M.P[fun ω ↦ c (M.X t ω, M.U t ω) | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      fun ω ↦ filteredCost c (infoStateProcess M Z t ω) (M.U t ω) := by
  have hPair_H := measurable_sub_prodMk (measurable_infoStateProcess_ctrlFiltration M Z t)
    (M.admissible.nonanticipative t)
  have hRHS_H : Measurable[ctrlFiltration (obsProcess M.part M.X) M.U t]
      fun ω ↦ filteredCost c (infoStateProcess M Z t ω) (M.U t ω) :=
    fun _ hs ↦ hPair_H (measurable_filteredCost hc hs)
  have hm_lhs : Measurable fun ω ↦ c (M.X t ω, M.U t ω) :=
    hc.measurable_c.comp ((M.measurable_X t).prodMk (M.measurable_U t))
  have hInt_lhs := (integrable_and_abs_integral_le M.P hm_lhs hc.bound (fun _ ↦ hc.abs_le _ _)).1
  have hInt_rhs := (integrable_and_abs_integral_le M.P (hRHS_H.mono (M.ctrlFiltration_le t) le_rfl)
    hc.bound (fun _ ↦ abs_filteredCost_le hc _ _)).1
  let ψ : Ω → ProbabilityMeasure 𝒳 × 𝒰 := fun ω ↦ (M.π t ω, M.U t ω)
  have hψ_H : Measurable[ctrlFiltration (obsProcess M.part M.X) M.U t] ψ :=
    measurable_sub_prodMk (M.isRegular_π t).measurable (M.admissible.nonanticipative t)
  have hψ : Measurable ψ := hψ_H.mono (M.ctrlFiltration_le t) le_rfl
  let κ : Kernel (ProbabilityMeasure 𝒳 × 𝒰) 𝒳 :=
    (TauCeti.Probability.samplingKernel 𝒳).comap Prod.fst measurable_fst
  let F : (ProbabilityMeasure 𝒳 × 𝒰) × 𝒳 → ℝ := fun q ↦ c (q.2, q.1.2)
  have hF : Measurable F := hc.measurable_c.comp (measurable_snd.prodMk
    (measurable_snd.comp measurable_fst))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (M.ctrlFiltration_le t) hInt_lhs
    (fun _ _ _ ↦ hInt_rhs.integrableOn) (fun A hA _ ↦ ?_)
    hRHS_H.stronglyMeasurable.aestronglyMeasurable).symm
  have hcongr : ∫ ω in A, filteredCost c (infoStateProcess M Z t ω) (M.U t ω) ∂M.P =
      ∫ ω in A, (∫ x, c (x, M.U t ω) ∂(M.π t ω : Measure 𝒳)) ∂M.P :=
    setIntegral_congr_ae (M.ctrlFiltration_le t A hA) ((infoStateProcess_belief_ae_eq M Z t).mono
      fun ω hω _ ↦ by dsimp only at hω ⊢; rw [filteredCost_apply, hω])
  rw [hcongr]; let μA : Measure Ω := M.P.restrict A
  have : IsFiniteMeasure (μA.map ψ) := Measure.isFiniteMeasure_map μA ψ
  have hcomp_eq : (μA.map ψ) ⊗ₘ κ = μA.map (fun ω ↦ (ψ ω, M.X t ω)) := by
    refine Measure.ext_prod fun {B} {C} hB hC ↦ ?_; let D : Set Ω := ψ ⁻¹' B ∩ A
    have hD_H : MeasurableSet[ctrlFiltration (obsProcess M.part M.X) M.U t] D := (hψ_H hB).inter hA
    rw [Measure.compProd_apply_prod hB hC, Measure.restrict_map hψ hB,
      lintegral_map (κ.measurable_coe hC) hψ,
      Measure.map_apply (hψ.prodMk (M.measurable_X t)) (hB.prod hC), mk_preimage_prod,
      Measure.restrict_restrict (hψ hB),
      Measure.restrict_apply ((hψ hB).inter (M.measurable_X t hC))]
    have hreal : ∫ ω in D, (M.π t ω : Measure 𝒳).real C ∂M.P = M.P.real (D ∩ M.X t ⁻¹' C) := by
      rw [setIntegral_congr_ae (M.ctrlFiltration_le t D hD_H)
        (((M.isRegular_π t).measureReal_ae_eq_condExp hC).mono fun _ h _ ↦ h)]
      change ∫ ω in D, M.P[(M.X t ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) |
        ctrlFiltration (obsProcess M.part M.X) M.U t] ω ∂M.P = _
      rw [setIntegral_condExp (M.ctrlFiltration_le t)
        ((integrable_const (1 : ℝ)).indicator (M.measurable_X t hC)) hD_H,
        setIntegral_indicator (M.measurable_X t hC), setIntegral_const, smul_eq_mul, mul_one,
        inter_comm]
    simp_rw [Measure.real] at hreal; have hm_C : Measurable fun ω ↦ (M.π t ω : Measure 𝒳) C := by
      simpa only [κ, ψ, Function.comp_def, Kernel.comap_apply,
        TauCeti.Probability.samplingKernel_apply] using (κ.measurable_coe hC).comp hψ
    rw [integral_toReal hm_C.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)] at hreal
    have hfin : (∫⁻ a in D, (M.π t a : Measure 𝒳) C ∂M.P) ≠ ⊤ :=
      ((setLIntegral_le_lintegral _ _).trans_lt
        ((lintegral_mono fun _ ↦ prob_le_one).trans_lt (by simp))).ne
    simp_rw [show ∀ a, κ (ψ a) C = (M.π t a : Measure 𝒳) C from fun a ↦ by
      simp [κ, ψ, TauCeti.Probability.samplingKernel_apply]]
    rw [show (ψ ⁻¹' B ∩ M.X t ⁻¹' C) ∩ A = D ∩ M.X t ⁻¹' C by
      ext ω; simp only [D, mem_inter_iff, mem_preimage]; tauto]
    exact (ENNReal.toReal_eq_toReal_iff' hfin (measure_ne_top M.P _)).mp hreal
  have hF_int : Integrable F ((μA.map ψ) ⊗ₘ κ) := Integrable.of_bound hF.aestronglyMeasurable
    hc.bound (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hc.abs_le _ _)
  have hEqInt : ∫ q, F q ∂((μA.map ψ) ⊗ₘ κ) = ∫ q, F q ∂(μA.map fun ω ↦ (ψ ω, M.X t ω)) :=
    congrArg (fun ν ↦ ∫ q, F q ∂ν) hcomp_eq
  rw [Measure.integral_compProd hF_int, integral_map hψ.aemeasurable
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable,
    integral_map (hψ.prodMk (M.measurable_X t)).aemeasurable hF.aestronglyMeasurable] at hEqInt
  simpa only [μA, F, ψ, κ, Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
    using hEqInt
end FilteredCostProperties

/-! ### Discounted criterion and Banach space of bounded Borel functions -/
/-- Banach space $B_b(\mathcal{I})$ of bounded Borel measurable real-valued functions on
$\mathcal{I}$. -/
abbrev BoundedInfoFn {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) : Type _ := MeasureTheory.BoundedBorelMap (InfoSpace Part) ℝ
theorem summable_discounted_stageCost_pathwise {𝒳 𝒰 : Type u} [MeasurableSpace 𝒳] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} {g : InfoSpace Part → 𝒰 → ℝ} {C_g : ℝ}
    (hg_le : ∀ I u, |g I u| ≤ C_g) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (ω : Π n, InfoTrajStage Part 𝒰 n) :
    Summable fun t : ℕ ↦ α ^ t * g (trajState t ω) (trajAction t ω) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hα₀ hα₁).mul_right C_g) fun t ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα₀ t), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg_le _ _) (pow_nonneg hα₀ t)
section DiscountedCriterion
variable {𝒳 𝒰 : Type u} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r}
/-- Infinite-horizon expected discounted cost $J_{\boldsymbol{\gamma}}(I)$ on $\mathcal{I}$. -/
noncomputable def policyDiscountedCost (g : InfoSpace Part → 𝒰 → ℝ)
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K]
    (α : ℝ) (γ : RandomizedHistoryPolicy Part 𝒰) (I : InfoSpace Part) : ℝ :=
  ∫ ω, (∑' t : ℕ, α ^ t * g (trajState t ω) (trajAction t ω)) ∂policyTrajMeasure K γ I
/-- Optimal infinite-horizon discounted value function $V^*(I) = \inf_{\boldsymbol{\gamma} \in
\Gamma} J_{\boldsymbol{\gamma}}(I)$. -/
noncomputable def optimalDiscountedValue (g : InfoSpace Part → 𝒰 → ℝ)
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K]
    (α : ℝ) (I : InfoSpace Part) : ℝ :=
  ⨅ γ : RandomizedHistoryPolicy Part 𝒰, policyDiscountedCost g K α γ I
private theorem measurable_and_abs_tsum_stageCost_le {g : InfoSpace Part → 𝒰 → ℝ}
    (hg : Measurable (Function.uncurry g)) {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (Measurable fun ω : Π n, InfoTrajStage Part 𝒰 n ↦
        ∑' t : ℕ, α ^ t * g (trajState t ω) (trajAction t ω)) ∧
      ∀ ω : Π n, InfoTrajStage Part 𝒰 n,
        |∑' t : ℕ, α ^ t * g (trajState t ω) (trajAction t ω)| ≤ max C_g 0 / (1 - α) := by
  have hm_t : ∀ t : ℕ, Measurable fun ω : Π n, InfoTrajStage Part 𝒰 n ↦
      α ^ t * g (trajState t ω) (trajAction t ω) := fun t ↦
    measurable_const.mul (hg.comp ((measurable_trajState t).prodMk (measurable_trajAction t)))
  refine ⟨measurable_of_tendsto_metrizable (fun n ↦ Finset.measurable_sum _ fun t _ ↦ hm_t t)
    (tendsto_pi_nhds.mpr fun ω ↦
      (summable_discounted_stageCost_pathwise hg_le hα₀ hα₁ ω).hasSum.tendsto_sum_nat), fun ω ↦ ?_⟩
  rw [← Real.norm_eq_abs]; have hs := summable_discounted_stageCost_pathwise (C_g := max C_g 0)
    (fun I' u ↦ (hg_le I' u).trans (le_max_left C_g 0)) hα₀ hα₁ ω
  exact (norm_tsum_le_tsum_norm hs.norm).trans ((Summable.tsum_le_tsum (fun t ↦ by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα₀ t), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hg_le _ _).trans (le_max_left C_g 0)) (pow_nonneg hα₀ t))
    hs.norm ((summable_geometric_of_lt_one hα₀ hα₁).mul_right (max C_g 0))).trans_eq
    (by rw [tsum_mul_right, tsum_geometric_of_lt_one hα₀ hα₁, div_eq_inv_mul, mul_comm]))
section SeriesFubini
variable {g : InfoSpace Part → 𝒰 → ℝ} (hg : Measurable (Function.uncurry g)) {C_g : ℝ}
  (hg_le : ∀ I u, |g I u| ≤ C_g) (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part))
  [IsMarkovKernel K] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (γ : RandomizedHistoryPolicy Part 𝒰)
  (I : InfoSpace Part)
include hg hg_le hα₀ hα₁
theorem integrable_discounted_stageCost :
    Integrable (fun ω ↦ ∑' t : ℕ, α ^ t * g (trajState t ω) (trajAction t ω))
      (policyTrajMeasure K γ I) :=
  (integrable_and_abs_integral_le (policyTrajMeasure K γ I)
    (measurable_and_abs_tsum_stageCost_le hg hg_le hα₀ hα₁).1 _
    (measurable_and_abs_tsum_stageCost_le hg hg_le hα₀ hα₁).2).1
private theorem hasSum_discounted_stageCost :
    HasSum (fun t : ℕ ↦ α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂policyTrajMeasure K γ I)
      (policyDiscountedCost g K α γ I) := by
  let μ := policyTrajMeasure K γ I; let F : ℕ → (Π n, InfoTrajStage Part 𝒰 n) → ℝ :=
    fun t ω ↦ α ^ t * g (trajState t ω) (trajAction t ω)
  have hF_int : ∀ t, Integrable (F t) μ := fun t ↦ ((integrable_and_abs_integral_le μ
    (hg.comp ((measurable_trajState t).prodMk (measurable_trajAction t))) C_g
    (fun _ ↦ hg_le _ _)).1).const_mul (α ^ t)
  have hF_sum : Summable fun t ↦ ∫ ω, ‖F t ω‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦
      (integral_mono (hF_int t).norm (integrable_const (α ^ t * max C_g 0)) fun ω ↦ by
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα₀ t), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hg_le _ _).trans (le_max_left C_g 0))
          (pow_nonneg hα₀ t)).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
      ((summable_geometric_of_lt_one hα₀ hα₁).mul_right (max C_g 0))
  have hs : Summable fun t ↦ α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ :=
    Summable.of_norm_bounded hF_sum fun t ↦ by
      rw [← integral_const_mul]; exact norm_integral_le_integral_norm (F t)
  have heq : policyDiscountedCost g K α γ I =
      ∑' t : ℕ, α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ := by
    simpa only [policyDiscountedCost, F, integral_const_mul] using
      (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  exact heq ▸ hs.hasSum
theorem policyDiscountedCost_eq_tsum : policyDiscountedCost g K α γ I =
    ∑' t : ℕ, α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂policyTrajMeasure K γ I :=
  (hasSum_discounted_stageCost hg hg_le K hα₀ hα₁ γ I).tsum_eq.symm
end SeriesFubini
section DiscountedBounds
variable {g : InfoSpace Part → 𝒰 → ℝ} (hg : Measurable (Function.uncurry g)) {C_g : ℝ}
  (hC_g : 0 ≤ C_g) (hg_le : ∀ I u, |g I u| ≤ C_g)
  (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K] {α : ℝ}
  (hα₀ : 0 ≤ α) (hα₁ : α < 1)
include hg hC_g hg_le hα₀ hα₁
theorem abs_policyDiscountedCost_le (γ : RandomizedHistoryPolicy Part 𝒰) (I : InfoSpace Part) :
    |policyDiscountedCost g K α γ I| ≤ C_g / (1 - α) := by
  obtain ⟨hm, hb⟩ := measurable_and_abs_tsum_stageCost_le hg hg_le hα₀ hα₁
  have h := (integrable_and_abs_integral_le (policyTrajMeasure K γ I) hm _ hb).2
  rwa [max_eq_left hC_g, max_eq_left (div_nonneg hC_g (sub_nonneg.mpr hα₁.le))] at h
theorem bddBelow_range_policyDiscountedCost (I : InfoSpace Part) :
    BddBelow (Set.range fun γ : RandomizedHistoryPolicy Part 𝒰 ↦ policyDiscountedCost g K α γ I) :=
  ⟨-(C_g / (1 - α)), by
    rintro _ ⟨γ, rfl⟩
    exact neg_le_of_abs_le (abs_policyDiscountedCost_le hg hC_g hg_le K hα₀ hα₁ γ I)⟩
theorem optimalDiscountedValue_le_policyDiscountedCost (γ : RandomizedHistoryPolicy Part 𝒰)
    (I : InfoSpace Part) : optimalDiscountedValue g K α I ≤ policyDiscountedCost g K α γ I :=
  ciInf_le (bddBelow_range_policyDiscountedCost hg hC_g hg_le K hα₀ hα₁ I) γ
theorem abs_optimalDiscountedValue_le [Nonempty 𝒰] (I : InfoSpace Part) :
    |optimalDiscountedValue g K α I| ≤ C_g / (1 - α) := by
  obtain ⟨γ₀⟩ := (inferInstance : Nonempty (RandomizedHistoryPolicy Part 𝒰))
  exact abs_le.mpr ⟨le_ciInf fun γ ↦ neg_le_of_abs_le
    (abs_policyDiscountedCost_le hg hC_g hg_le K hα₀ hα₁ γ I),
    (optimalDiscountedValue_le_policyDiscountedCost hg hC_g hg_le K hα₀ hα₁ γ₀ I).trans
      (le_of_abs_le (abs_policyDiscountedCost_le hg hC_g hg_le K hα₀ hα₁ γ₀ I))⟩
end DiscountedBounds
end DiscountedCriterion

/-! ### Bellman operator, contraction, value equation, and $\varepsilon$-optimal policies -/
/-- Pointwise Bellman operator $(\mathcal{B} v)(I) = \inf_{u \in \mathcal{U}} \{g(I, u) +
\alpha \int_{\mathcal{I}} v(I')\,\mathcal{K}(dI' \mid I, u)\}$. -/
noncomputable def rawBellmanOp {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
    {Part : ObservablePartition 𝒳 m r} (g : InfoSpace Part → 𝒰 → ℝ)
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) (α : ℝ) (v : InfoSpace Part → ℝ)
    (I : InfoSpace Part) : ℝ := ⨅ u : 𝒰, (g I u + α * ∫ I', v I' ∂K (I, u))
theorem rawBellmanOp_infoKernel_eq {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [MeasurableSpace 𝒰] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (g : InfoSpace Part → 𝒰 → ℝ) (α : ℝ) (v : InfoSpace Part → ℝ) (I : InfoSpace Part) :
    rawBellmanOp g (infoKernel Part Q Z) α v I = ⨅ u : 𝒰, (g I u +
      α * ∑ k : NonemptyObsClass Part, infoObsProb Part Q I u k * v (infoUpdate Part Q Z I u k)) :=
  by simp only [rawBellmanOp, integral_infoKernel]
/-- Measurable dynamic-programming model on $\mathcal{I}$ bundling bounded joint measurability of
$g$ and closure of $B_b(\mathcal{I})$ under the Bellman infimum. -/
structure MeasurableDPModel {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (g : InfoSpace Part → 𝒰 → ℝ)
    (K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)) [IsMarkovKernel K] (α : ℝ) where
  /-- Joint Borel measurability of $g : \mathcal{I} \times \mathcal{U} \to \mathbb{R}$. -/
  measurable_g : Measurable (Function.uncurry g)
  /-- Uniform bound on $|g(I, u)|$. -/
  bound : ℝ
  /-- Nonnegativity of the stage-cost bound. -/
  bound_nonneg : 0 ≤ bound
  /-- Pointwise stage-cost bound $|g(I, u)| \le \mathrm{bound}$. -/
  abs_g_le : ∀ I u, |g I u| ≤ bound
  /-- Existence of a bounded Borel measurable version of the Bellman infimum. -/
  exists_measurable_bellman : ∀ v : BoundedBorelMap (InfoSpace Part) ℝ,
    ∃ w : BoundedBorelMap (InfoSpace Part) ℝ, ∀ I, w I = rawBellmanOp g K α v I

section BellmanAndContraction
variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r} {g : InfoSpace Part → 𝒰 → ℝ}
  {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} [IsMarkovKernel K] {α : ℝ}
private theorem abs_actionBellman_le {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    (v : BoundedInfoFn Part) (I : InfoSpace Part) (u : 𝒰) :
    |g I u + α * ∫ I', v I' ∂K (I, u)| ≤ C_g + |α| * ‖v‖ := by
  have hv_le : |∫ I', v I' ∂K (I, u)| ≤ ‖v‖ := max_eq_left (norm_nonneg v) ▸
    (integrable_and_abs_integral_le (K (I, u)) v.measurable ‖v‖ fun x ↦ by
      rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm x).2
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]; exact add_le_add (hg_le I u) (mul_le_mul_of_nonneg_left hv_le (abs_nonneg α)))
private theorem measurable_actionBellman (hg : Measurable (Function.uncurry g))
    (v : BoundedInfoFn Part) :
    Measurable fun p : InfoSpace Part × 𝒰 ↦ g p.1 p.2 + α * ∫ I', v I' ∂K p := hg.add
  (measurable_const.mul
    ((v.measurable.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable)
private theorem bddBelow_range_actionBellman {C_g : ℝ} (hg_le : ∀ I u, |g I u| ≤ C_g)
    (v : BoundedInfoFn Part) (I : InfoSpace Part) :
    BddBelow (Set.range fun u : 𝒰 ↦ g I u + α * ∫ I', v I' ∂K (I, u)) := ⟨-(C_g + |α| * ‖v‖), by
  rintro _ ⟨u, rfl⟩; exact neg_le_of_abs_le (abs_actionBellman_le (K := K) hg_le v I u)⟩
/-- Construct a `MeasurableDPModel` when $\mathcal{U}$ is nonempty and `rawBellmanOp` is Borel. -/
noncomputable def MeasurableDPModel.ofMeasurable [Nonempty 𝒰]
    (hg : Measurable (Function.uncurry g)) (bound : ℝ) (hbound : 0 ≤ bound)
    (habs : ∀ I u, |g I u| ≤ bound)
    (hmeas : ∀ v : BoundedBorelMap (InfoSpace Part) ℝ, Measurable (rawBellmanOp g K α v)) :
    MeasurableDPModel Part g K α where
  measurable_g := hg; bound := bound; bound_nonneg := hbound; abs_g_le := habs
  exists_measurable_bellman v := ⟨BoundedBorelMap.ofFunction (rawBellmanOp g K α v) (hmeas v)
    ⟨bound + |α| * ‖v‖, by positivity, fun I ↦ by
      obtain ⟨u₀⟩ := (inferInstance : Nonempty 𝒰); rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_ciInf fun u ↦ neg_le_of_abs_le (abs_actionBellman_le (K := K) habs v I u),
        (ciInf_le (bddBelow_range_actionBellman (K := K) habs v I) u₀).trans
          (le_of_abs_le (abs_actionBellman_le (K := K) habs v I u₀))⟩⟩,
    fun I ↦ BoundedBorelMap.ofFunction_apply _ _ _ I⟩
/-- Bellman operator $\mathcal{B} : B_b(\mathcal{I}) \to B_b(\mathcal{I})$ on $\mathcal{I}$. -/
noncomputable def bellmanOp (dp : MeasurableDPModel Part g K α)
    (v : BoundedBorelMap (InfoSpace Part) ℝ) : BoundedBorelMap (InfoSpace Part) ℝ :=
  (dp.exists_measurable_bellman v).choose
@[simp, grind =] theorem bellmanOp_apply (dp : MeasurableDPModel Part g K α)
    (v : BoundedBorelMap (InfoSpace Part) ℝ) (I : InfoSpace Part) :
    bellmanOp dp v I = rawBellmanOp g K α v I := (dp.exists_measurable_bellman v).choose_spec I
theorem bellmanOp_le (dp : MeasurableDPModel Part g K α)
    (v : BoundedBorelMap (InfoSpace Part) ℝ) (I : InfoSpace Part) (u : 𝒰) :
    bellmanOp dp v I ≤ g I u + α * ∫ I', v I' ∂K (I, u) := by
  rw [bellmanOp_apply, rawBellmanOp]
  exact ciInf_le (bddBelow_range_actionBellman (K := K) dp.abs_g_le v I) u
theorem le_bellmanOp [Nonempty 𝒰] (dp : MeasurableDPModel Part g K α)
    (v : BoundedBorelMap (InfoSpace Part) ℝ) {I : InfoSpace Part} {b : ℝ}
    (hb : ∀ u : 𝒰, b ≤ g I u + α * ∫ I', v I' ∂K (I, u)) : b ≤ bellmanOp dp v I := by
  rw [bellmanOp_apply, rawBellmanOp]; exact le_ciInf hb
/-- Contraction estimate $\|\mathcal{B} v - \mathcal{B} w\|_\infty \le \alpha \|v - w\|_\infty$. -/
theorem norm_bellmanOp_sub_le (dp : MeasurableDPModel Part g K α) (hα₀ : 0 ≤ α) [Nonempty 𝒰]
    (v w : BoundedInfoFn Part) : ‖bellmanOp dp v - bellmanOp dp w‖ ≤ α * ‖v - w‖ := by
  have hhalf : ∀ v₁ v₂ : BoundedInfoFn Part, ∀ I : InfoSpace Part,
      bellmanOp dp v₁ I - bellmanOp dp v₂ I ≤ α * ‖v₁ - v₂‖ := fun v₁ v₂ I ↦ by
    suffices h : bellmanOp dp v₁ I - α * ‖v₁ - v₂‖ ≤ bellmanOp dp v₂ I by linarith
    refine le_bellmanOp dp v₂ fun u ↦ ?_
    have hint_le : ∫ I', v₁ I' ∂K (I, u) - ∫ I', v₂ I' ∂K (I, u) ≤ ‖v₁ - v₂‖ := by
      rw [← integral_sub (v₁.integrable _) (v₂.integrable _)]
      have h := (integrable_and_abs_integral_le (K (I, u)) (v₁ - v₂).measurable ‖v₁ - v₂‖
        (fun x ↦ by rw [← Real.norm_eq_abs]; exact (v₁ - v₂).norm_coe_le_norm x)).2
      rw [max_eq_left (norm_nonneg _)] at h; exact (le_abs_self _).trans h
    linarith [mul_le_mul_of_nonneg_left hint_le hα₀, bellmanOp_le dp v₁ I u]
  refine (BoundedBorelMap.norm_le (by positivity)).mpr fun I ↦ ?_
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨hhalf v w I, by rw [norm_sub_rev]; exact hhalf w v I⟩
theorem lipschitzWith_bellmanOp (dp : MeasurableDPModel Part g K α) (hα₀ : 0 ≤ α) [Nonempty 𝒰] :
    LipschitzWith (⟨α, hα₀⟩ : ℝ≥0) (bellmanOp dp) := lipschitzWith_iff_dist_le_mul.mpr fun v w ↦ by
  rw [dist_eq_norm, dist_eq_norm]; exact norm_bellmanOp_sub_le dp hα₀ v w
theorem contractingWith_bellmanOp (dp : MeasurableDPModel Part g K α) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    [Nonempty 𝒰] : ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (bellmanOp dp) :=
  ⟨show (⟨α, hα₀⟩ : ℝ≥0) < 1 from Subtype.mk_lt_mk.mpr hα₁, lipschitzWith_bellmanOp dp hα₀⟩
/-- Unique Banach fixed point $V \in B_b(\mathcal{I})$ of the Bellman operator $\mathcal{B}$. -/
noncomputable def bellmanFixedPoint (dp : MeasurableDPModel Part g K α) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    [Nonempty 𝒰] : BoundedBorelMap (InfoSpace Part) ℝ :=
  (contractingWith_bellmanOp dp hα₀ hα₁).fixedPoint (bellmanOp dp)
section FixedPointTheorems
variable (dp : MeasurableDPModel Part g K α) (hα₀ : 0 ≤ α) (hα₁ : α < 1) [Nonempty 𝒰]
include dp hα₀ hα₁
@[simp] theorem bellmanOp_bellmanFixedPoint :
    bellmanOp dp (bellmanFixedPoint dp hα₀ hα₁) = bellmanFixedPoint dp hα₀ hα₁ :=
  (contractingWith_bellmanOp dp hα₀ hα₁).fixedPoint_isFixedPt
theorem rawBellmanOp_bellmanFixedPoint (I : InfoSpace Part) :
    rawBellmanOp g K α (bellmanFixedPoint dp hα₀ hα₁) I = bellmanFixedPoint dp hα₀ hα₁ I := by
  rw [← bellmanOp_apply, bellmanOp_bellmanFixedPoint]
theorem eq_bellmanFixedPoint_of_fixedPoint {v : BoundedBorelMap (InfoSpace Part) ℝ}
    (hv : bellmanOp dp v = v) : v = bellmanFixedPoint dp hα₀ hα₁ :=
  (contractingWith_bellmanOp dp hα₀ hα₁).fixedPoint_unique hv
theorem existsUnique_bellmanFixedPoint :
    ∃! v : BoundedBorelMap (InfoSpace Part) ℝ, bellmanOp dp v = v :=
  ⟨bellmanFixedPoint dp hα₀ hα₁, bellmanOp_bellmanFixedPoint dp hα₀ hα₁,
    fun _ hv ↦ eq_bellmanFixedPoint_of_fixedPoint dp hα₀ hα₁ hv⟩
theorem norm_iterate_bellmanOp_sub_le (v₀ : BoundedBorelMap (InfoSpace Part) ℝ) (n : ℕ) :
    ‖(bellmanOp dp)^[n] v₀ - bellmanFixedPoint dp hα₀ hα₁‖ ≤
      α ^ n * ‖v₀ - bellmanFixedPoint dp hα₀ hα₁‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc,
      ← bellmanOp_bellmanFixedPoint dp hα₀ hα₁]
    exact (norm_bellmanOp_sub_le dp hα₀ _ _).trans (by
      rw [bellmanOp_bellmanFixedPoint]; exact mul_le_mul_of_nonneg_left ih hα₀)
theorem tendsto_iterate_bellmanOp (v₀ : BoundedBorelMap (InfoSpace Part) ℝ) :
    Tendsto (fun n ↦ (bellmanOp dp)^[n] v₀) atTop (𝓝 (bellmanFixedPoint dp hα₀ hα₁)) :=
  (contractingWith_bellmanOp dp hα₀ hα₁).tendsto_iterate_fixedPoint v₀
theorem norm_bellmanFixedPoint_le : ‖bellmanFixedPoint dp hα₀ hα₁‖ ≤ dp.bound / (1 - α) := by
  have hdist := (contractingWith_bellmanOp dp hα₀ hα₁).dist_fixedPoint_le 0
  simp only [dist_zero_left] at hdist; have hB0 : ‖bellmanOp dp 0‖ ≤ dp.bound := by
    refine (BoundedBorelMap.norm_le dp.bound_nonneg).mpr fun I ↦ ?_
    obtain ⟨u₀⟩ := (inferInstance : Nonempty 𝒰); rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_bellmanOp dp 0 fun u ↦ ?_, (bellmanOp_le dp 0 I u₀).trans ?_⟩ <;>
      simp only [BoundedBorelMap.zero_apply, integral_zero, mul_zero, add_zero]
    exacts [neg_le_of_abs_le (dp.abs_g_le I _), le_of_abs_le (dp.abs_g_le I u₀)]
  exact hdist.trans (div_le_div_of_nonneg_right hB0 (sub_nonneg.mpr hα₁.le))
end FixedPointTheorems
end BellmanAndContraction
section ValueEquationAndEpsilonOptimal
variable {𝒳 𝒰 : Type u} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}
  {Part : ObservablePartition 𝒳 m r} {g : InfoSpace Part → 𝒰 → ℝ}
  {K : Kernel (InfoSpace Part × 𝒰) (InfoSpace Part)} [IsMarkovKernel K] {α : ℝ}
private theorem tendsto_pow_mul_integral_boundedBorelMap (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (v : BoundedInfoFn Part) (γ : RandomizedHistoryPolicy Part 𝒰) (I₀ : InfoSpace Part) :
    Tendsto (fun n ↦ α ^ n * ∫ ω, v (trajState n ω) ∂policyTrajMeasure K γ I₀) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n ↦ ?_)
    (by simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const ‖v‖)
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα₀ n), Real.norm_eq_abs]
  have h := (integrable_and_abs_integral_le (policyTrajMeasure K γ I₀)
    (v.measurable.comp (measurable_trajState n)) ‖v‖ (fun _ ↦ by
      rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm _)).2
  rw [max_eq_left (norm_nonneg v)] at h; exact mul_le_mul_of_nonneg_left h (pow_nonneg hα₀ n)
private theorem finite_horizon_deterministicMarkovPolicy_le
    (dp : MeasurableDPModel Part g K α) (hα₀ : 0 ≤ α) (v : BoundedInfoFn Part)
    (π : DeterministicMarkovPolicy Part 𝒰) (I₀ : InfoSpace Part) (δ : ℝ) (n : ℕ)
    (hae : ∀ t < n, ∀ᵐ I ∂(policyTrajMeasure K π.toRandomizedHistoryPolicy I₀).map (trajState t),
      g I (π.selector t I) + α * ∫ I', v I' ∂K (I, π.selector t I) ≤ v I + δ) :
    (∑ t ∈ Finset.range n, α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω)
        ∂policyTrajMeasure K π.toRandomizedHistoryPolicy I₀) +
      α ^ n * ∫ ω, v (trajState n ω) ∂policyTrajMeasure K π.toRandomizedHistoryPolicy I₀ ≤
    v I₀ + ∑ t ∈ Finset.range n, α ^ t * δ := by
  let μ := policyTrajMeasure K π.toRandomizedHistoryPolicy I₀
  have hQ_m := measurable_actionBellman (K := K) (α := α) dp.measurable_g v
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, add_zero, pow_zero, one_mul]
    exact (integral_trajState_zero_policyTrajMeasure K _ I₀ v.measurable).le
  | succ m ihm =>
    have hstep : ∫ ω, g (trajState m ω) (trajAction m ω) ∂μ +
        α * ∫ ω, v (trajState (m + 1) ω) ∂μ ≤ ∫ ω, v (trajState m ω) ∂μ + δ := by
      rw [integral_step_policyTrajMeasure K dp.measurable_g dp.abs_g_le α v _ I₀ m]
      let ν_m := μ.map (trajState m)
      have : IsProbabilityMeasure ν_m := prob_isProbMap μ (measurable_trajState m)
      have hψ_m : Measurable fun I ↦ g I (π.selector m I) + α * ∫ I', v I' ∂K (I, π.selector m I) :=
        hQ_m.comp (measurable_id.prodMk (π.measurable_selector m))
      have hdet : ∫ h, (∫ u, (g (trajPrefixCurrentInfo m h) u +
            α * ∫ I', v I' ∂K (trajPrefixCurrentInfo m h, u))
            ∂π.toRandomizedHistoryPolicy.kernel m h) ∂μ.map (Preorder.frestrictLe m) =
          ∫ I, (g I (π.selector m I) + α * ∫ I', v I' ∂K (I, π.selector m I)) ∂ν_m := by
        rw [show ν_m = (μ.map (Preorder.frestrictLe m)).map (trajPrefixCurrentInfo m) from
          map_trajState_eq_map_frestrictLe μ m,
          integral_map (measurable_trajPrefixCurrentInfo m).aemeasurable hψ_m.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_); dsimp only
        have hm_uh : Measurable fun u : 𝒰 ↦ g (trajPrefixCurrentInfo m h) u +
            α * ∫ I', v I' ∂K (trajPrefixCurrentInfo m h, u) :=
          hQ_m.comp (measurable_const.prodMk measurable_id)
        rw [DeterministicMarkovPolicy.toRandomizedHistoryPolicy_kernel_apply,
          integral_dirac' _ _ hm_uh.stronglyMeasurable]
      rw [hdet]; have hInt_l := (integrable_and_abs_integral_le ν_m hψ_m (dp.bound + |α| * ‖v‖)
        (fun I ↦ abs_actionBellman_le (K := K) dp.abs_g_le v I _)).1
      calc ∫ I, (g I (π.selector m I) + α * ∫ I', v I' ∂K (I, π.selector m I)) ∂ν_m
          ≤ ∫ I, (v I + δ) ∂ν_m := integral_mono_ae hInt_l
              ((v.integrable ν_m).add (integrable_const δ)) (hae m (Nat.lt_succ_self m))
        _ = ∫ ω, v (trajState m ω) ∂μ + δ := by
            rw [integral_add (v.integrable ν_m) (integrable_const δ),
              integral_map (measurable_trajState m).aemeasurable v.measurable.aestronglyMeasurable,
              integral_const, probReal_univ, one_smul]
    have hstep' := mul_le_mul_of_nonneg_left hstep (pow_nonneg hα₀ m)
    rw [mul_add, mul_add] at hstep'; rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ,
      mul_assoc]; linarith [hstep', ihm fun t ht ↦ hae t (Nat.lt_succ_of_lt ht)]
private theorem policyDiscountedCost_deterministicMarkovPolicy_le_of_ae_bellman
    (dp : MeasurableDPModel Part g K α) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (v : BoundedInfoFn Part)
    (π : DeterministicMarkovPolicy Part 𝒰) (I₀ : InfoSpace Part) {δ : ℝ}
    (hae : ∀ t : ℕ, ∀ᵐ I ∂(policyTrajMeasure K π.toRandomizedHistoryPolicy I₀).map (trajState t),
      g I (π.selector t I) + α * ∫ I', v I' ∂K (I, π.selector t I) ≤ v I + δ) :
    policyDiscountedCost g K α π.toRandomizedHistoryPolicy I₀ ≤ v I₀ + δ / (1 - α) := by
  let γ := π.toRandomizedHistoryPolicy
  have hsum_δ : HasSum (fun t : ℕ ↦ α ^ t * δ) (δ / (1 - α)) := by
    simpa [div_eq_inv_mul, mul_comm] using (hasSum_geometric_of_lt_one hα₀ hα₁).mul_right δ
  have htend_l : Tendsto (fun n ↦ (∑ t ∈ Finset.range n, α ^ t * ∫ ω, g (trajState t ω)
      (trajAction t ω) ∂policyTrajMeasure K γ I₀) + α ^ n * ∫ ω, v (trajState n ω)
      ∂policyTrajMeasure K γ I₀) atTop (𝓝 (policyDiscountedCost g K α γ I₀)) := by
    simpa [add_zero] using (hasSum_discounted_stageCost dp.measurable_g dp.abs_g_le K hα₀ hα₁ γ
      I₀).tendsto_sum_nat.add (tendsto_pow_mul_integral_boundedBorelMap hα₀ hα₁ v γ I₀)
  exact le_of_tendsto_of_tendsto htend_l (tendsto_const_nhds.add hsum_δ.tendsto_sum_nat)
    (Filter.Eventually.of_forall fun n ↦
      finite_horizon_deterministicMarkovPolicy_le dp hα₀ v π I₀ δ n fun t _ ↦ hae t)
section ValueEquationTheorems
variable (dp : MeasurableDPModel Part g K α) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
include dp hα₀ hα₁
theorem bellmanFixedPoint_le_policyDiscountedCost [Nonempty 𝒰]
    (γ : RandomizedHistoryPolicy Part 𝒰) (I₀ : InfoSpace Part) :
    bellmanFixedPoint dp hα₀ hα₁ I₀ ≤ policyDiscountedCost g K α γ I₀ := by
  let V := bellmanFixedPoint dp hα₀ hα₁; let μ := policyTrajMeasure K γ I₀
  have hQ_m := measurable_actionBellman (K := K) (α := α) dp.measurable_g V
  have hb0 : 0 ≤ dp.bound + |α| * ‖V‖ := by have := dp.bound_nonneg; positivity
  have hfin : ∀ n : ℕ, V I₀ ≤
      (∑ t ∈ Finset.range n, α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ) +
        α ^ n * ∫ ω, V (trajState n ω) ∂μ := fun n ↦ by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
      exact (integral_trajState_zero_policyTrajMeasure K γ I₀ V.measurable).ge
    | succ n ih =>
      have hstep : ∫ ω, V (trajState n ω) ∂μ ≤
          ∫ ω, g (trajState n ω) (trajAction n ω) ∂μ + α * ∫ ω, V (trajState (n + 1) ω) ∂μ := by
        rw [integral_step_policyTrajMeasure K dp.measurable_g dp.abs_g_le α V γ I₀ n]
        let ν := μ.map (Preorder.frestrictLe n)
        have : IsProbabilityMeasure ν := prob_isProbMap μ (Preorder.measurable_frestrictLe n)
        have hm_V : Measurable fun h : Π i : Finset.Iic n, InfoTrajStage Part 𝒰 i ↦
            V (trajPrefixCurrentInfo n h) := V.measurable.comp (measurable_trajPrefixCurrentInfo n)
        rw [show ∫ ω, V (trajState n ω) ∂μ = ∫ h, V (trajPrefixCurrentInfo n h) ∂ν by
          rw [integral_map (Preorder.measurable_frestrictLe n).aemeasurable
            hm_V.aestronglyMeasurable]
          exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
            dsimp only; rw [trajState_eq_trajPrefixCurrentInfo_frestrictLe])]
        have hm_u : ∀ h : Π i : Finset.Iic n, InfoTrajStage Part 𝒰 i, Measurable fun u : 𝒰 ↦
            g (trajPrefixCurrentInfo n h) u + α * ∫ I', V I' ∂K (trajPrefixCurrentInfo n h, u) :=
          fun h ↦ hQ_m.comp (measurable_const.prodMk measurable_id)
        have hsm : StronglyMeasurable fun h : Π i : Finset.Iic n, InfoTrajStage Part 𝒰 i ↦
            ∫ u, (g (trajPrefixCurrentInfo n h) u +
              α * ∫ I', V I' ∂K (trajPrefixCurrentInfo n h, u)) ∂γ.kernel n h :=
          ((hQ_m.comp (((measurable_trajPrefixCurrentInfo n).comp measurable_fst).prodMk
            measurable_snd)).stronglyMeasurable).integral_kernel_prod_right'
        have hInt_in := (integrable_and_abs_integral_le ν hsm.measurable (dp.bound + |α| * ‖V‖)
          fun h ↦ max_eq_left hb0 ▸ (integrable_and_abs_integral_le (γ.kernel n h) (hm_u h)
            (dp.bound + |α| * ‖V‖) (fun u ↦ abs_actionBellman_le (K := K) dp.abs_g_le V _ u)).2).1
        have hInt_V := (integrable_and_abs_integral_le ν hm_V ‖V‖
          (fun _ ↦ by rw [← Real.norm_eq_abs]; exact V.norm_coe_le_norm _)).1
        refine integral_mono hInt_V hInt_in fun h ↦ ?_
        rw [show V (trajPrefixCurrentInfo n h) = ∫ _, V (trajPrefixCurrentInfo n h) ∂γ.kernel n h
          by rw [integral_const, probReal_univ, one_smul]]
        refine integral_mono (integrable_const _) ((integrable_and_abs_integral_le (γ.kernel n h)
          (hm_u h) (dp.bound + |α| * ‖V‖)
          (fun u ↦ abs_actionBellman_le (K := K) dp.abs_g_le V _ u)).1) fun u ↦ ?_
        have hV := bellmanOp_bellmanFixedPoint dp hα₀ hα₁
        simpa [V, hV] using bellmanOp_le dp V (trajPrefixCurrentInfo n h) u
      have hstep' := mul_le_mul_of_nonneg_left hstep (pow_nonneg hα₀ n)
      rw [mul_add] at hstep'; rw [Finset.sum_range_succ, pow_succ, mul_assoc]; linarith [ih, hstep']
  have htend : Tendsto
      (fun n ↦ (∑ t ∈ Finset.range n, α ^ t * ∫ ω, g (trajState t ω) (trajAction t ω) ∂μ) +
        α ^ n * ∫ ω, V (trajState n ω) ∂μ) atTop (𝓝 (policyDiscountedCost g K α γ I₀)) := by
    simpa [add_zero] using (hasSum_discounted_stageCost dp.measurable_g dp.abs_g_le K hα₀ hα₁ γ
      I₀).tendsto_sum_nat.add (tendsto_pow_mul_integral_boundedBorelMap hα₀ hα₁ V γ I₀)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hfin)
theorem bellmanFixedPoint_le_optimalDiscountedValue [Nonempty 𝒰] (I : InfoSpace Part) :
    bellmanFixedPoint dp hα₀ hα₁ I ≤ optimalDiscountedValue g K α I :=
  le_ciInf fun γ ↦ bellmanFixedPoint_le_policyDiscountedCost dp hα₀ hα₁ γ I
theorem policyDiscountedCost_eq_bellmanFixedPoint_of_stationarySelector [Nonempty 𝒰]
    (f : StationaryDeterministicPolicy Part 𝒰) (hf : ∀ I, g I (f.selector I) +
      α * ∫ I', bellmanFixedPoint dp hα₀ hα₁ I' ∂K (I, f.selector I) =
      bellmanFixedPoint dp hα₀ hα₁ I) (I : InfoSpace Part) :
    policyDiscountedCost g K α f.toRandomizedHistoryPolicy I = bellmanFixedPoint dp hα₀ hα₁ I := by
  refine le_antisymm ?_ (bellmanFixedPoint_le_policyDiscountedCost dp hα₀ hα₁ _ I)
  change policyDiscountedCost g K α f.toDeterministicMarkovPolicy.toRandomizedHistoryPolicy I ≤ _
  simpa using policyDiscountedCost_deterministicMarkovPolicy_le_of_ae_bellman dp hα₀ hα₁
    (bellmanFixedPoint dp hα₀ hα₁) f.toDeterministicMarkovPolicy I (δ := 0) fun _ ↦
      Filter.Eventually.of_forall fun I' ↦ by
        simp only [StationaryDeterministicPolicy.toDeterministicMarkovPolicy, add_zero, hf I']
        exact le_rfl
/-- On any nonempty standard Borel action space $\mathcal{U}$, `bellmanFixedPoint` equals
`optimalDiscountedValue`. -/
theorem bellmanFixedPoint_eq_optimalDiscountedValue [StandardBorelSpace 𝒰] [Nonempty 𝒰]
    (I₀ : InfoSpace Part) : bellmanFixedPoint dp hα₀ hα₁ I₀ = optimalDiscountedValue g K α I₀ := by
  refine le_antisymm (bellmanFixedPoint_le_optimalDiscountedValue dp hα₀ hα₁ I₀) ?_
  let V := bellmanFixedPoint dp hα₀ hα₁; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁; let δ : ℝ := ε * (1 - α)
  have hδ_pos : 0 < δ := mul_pos hε h1α; let U := upgradeStandardBorel 𝒰
  have hSuslin := @IsSuslinSpace.of_polishSpace 𝒰 U.toTopologicalSpace U.toPolishSpace
  let Φ : InfoSpace Part → Set 𝒰 := fun I ↦ {u : 𝒰 | g I u + α * ∫ I', V I' ∂K (I, u) ≤ V I + δ}
  have hG : MeasurableSet (SetValuedMap.graph Φ) :=
    measurableSet_le (measurable_actionBellman (K := K) (α := α) dp.measurable_g V)
      ((V.measurable.comp measurable_fst).add measurable_const)
  have hne : ∀ I : InfoSpace Part, (Φ I).Nonempty := fun I ↦ by
    obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (show rawBellmanOp g K α V I < V I + δ by
      rw [rawBellmanOp_bellmanFixedPoint dp hα₀ hα₁ I]; linarith)
    exact ⟨u, hu.le⟩
  let stepSel : ∀ P : {μ : Measure (InfoSpace Part) // IsProbabilityMeasure μ},
      {f : InfoSpace Part → 𝒰 // Measurable f ∧ ∀ᵐ I ∂P.1, f I ∈ Φ I} := fun P ↦
    let _ : IsProbabilityMeasure P.1 := P.2
    let hsel := @MeasureTheory.exists_measurable_ae_mem_of_measurableSet_graph
      (InfoSpace Part) 𝒰 _ P.1 inferInstance U.toTopologicalSpace hSuslin _ ‹MeasurableSpace 𝒰›
      U.toBorelSpace Φ hG (Filter.Eventually.of_forall hne)
    ⟨hsel.choose, hsel.choose_spec⟩
  let stateLaw : ℕ → {μ : Measure (InfoSpace Part) // IsProbabilityMeasure μ} :=
    Nat.rec ⟨Measure.dirac I₀, inferInstance⟩ fun _ P ↦
      ⟨K ∘ₘ (P.1.map fun I ↦ (I, (stepSel P).1 I)), by
        have : IsProbabilityMeasure P.1 := P.2
        have := prob_isProbMap P.1 (measurable_id.prodMk (stepSel P).2.1); infer_instance⟩
  let π_det : DeterministicMarkovPolicy Part 𝒰 :=
    { selector := fun t ↦ (stepSel (stateLaw t)).1,
      measurable_selector := fun t ↦ (stepSel (stateLaw t)).2.1 }
  have hlaw_eq : ∀ t : ℕ, (policyTrajMeasure K π_det.toRandomizedHistoryPolicy I₀).map
      (trajState t) = (stateLaw t).1 := fun t ↦ by
    induction t with
    | zero => exact map_trajState_zero_policyTrajMeasure K _ I₀
    | succ t ih => rw [map_trajState_succ_deterministicMarkovPolicy K π_det I₀ t, ih]
  exact (optimalDiscountedValue_le_policyDiscountedCost dp.measurable_g dp.bound_nonneg
    dp.abs_g_le K hα₀ hα₁ _ I₀).trans
    ((policyDiscountedCost_deterministicMarkovPolicy_le_of_ae_bellman dp hα₀ hα₁ V π_det I₀
      fun t ↦ by rw [hlaw_eq t]; exact (stepSel (stateLaw t)).2.2).trans_eq
        (by rw [show δ / (1 - α) = ε from mul_div_cancel_right₀ ε h1α.ne']))
theorem optimalDiscountedValue_eq_rawBellmanOp [StandardBorelSpace 𝒰] [Nonempty 𝒰]
    (I : InfoSpace Part) :
    optimalDiscountedValue g K α I = rawBellmanOp g K α (optimalDiscountedValue g K α) I := by
  rw [show optimalDiscountedValue g K α = ⇑(bellmanFixedPoint dp hα₀ hα₁) from
    funext fun I' ↦ (bellmanFixedPoint_eq_optimalDiscountedValue dp hα₀ hα₁ I').symm,
    rawBellmanOp_bellmanFixedPoint]
theorem policyDiscountedCost_eq_optimalDiscountedValue_of_stationarySelector
    [StandardBorelSpace 𝒰] [Nonempty 𝒰] (f : StationaryDeterministicPolicy Part 𝒰)
    (hf : ∀ I, g I (f.selector I) +
      α * ∫ I', optimalDiscountedValue g K α I' ∂K (I, f.selector I) =
      optimalDiscountedValue g K α I) (I : InfoSpace Part) :
    policyDiscountedCost g K α f.toRandomizedHistoryPolicy I = optimalDiscountedValue g K α I := by
  have hfun : optimalDiscountedValue g K α = ⇑(bellmanFixedPoint dp hα₀ hα₁) :=
    funext fun I' ↦ (bellmanFixedPoint_eq_optimalDiscountedValue dp hα₀ hα₁ I').symm
  rw [hfun] at hf ⊢
  exact policyDiscountedCost_eq_bellmanFixedPoint_of_stationarySelector dp hα₀ hα₁ f hf I
theorem exists_deterministicMarkovPolicy_le_bellmanFixedPoint_add [Nonempty 𝒰]
    (hSel : ∀ (ε : ℝ), 0 < ε → ∀ v : BoundedBorelMap (InfoSpace Part) ℝ,
      ∃ f : InfoSpace Part → 𝒰, Measurable f ∧
        ∀ I, g I (f I) + α * ∫ I', v I' ∂K (I, f I) ≤ bellmanOp dp v I + ε)
    {ε : ℝ} (hε : 0 < ε) : ∃ π_det : DeterministicMarkovPolicy Part 𝒰, ∀ I : InfoSpace Part,
      policyDiscountedCost g K α π_det.toRandomizedHistoryPolicy I ≤
        bellmanFixedPoint dp hα₀ hα₁ I + ε := by
  let V := bellmanFixedPoint dp hα₀ hα₁; have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  obtain ⟨f, hf_meas, hf_le⟩ := hSel (ε * (1 - α)) (mul_pos hε h1α) V
  let π_det : DeterministicMarkovPolicy Part 𝒰 :=
    { selector := fun _ ↦ f, measurable_selector := fun _ ↦ hf_meas }
  refine ⟨π_det, fun I₀ ↦ (policyDiscountedCost_deterministicMarkovPolicy_le_of_ae_bellman dp hα₀
    hα₁ V π_det I₀ fun _ ↦ Filter.Eventually.of_forall fun I ↦ ?_).trans_eq
    (by rw [mul_div_cancel_right₀ ε h1α.ne'])⟩
  have hV := bellmanOp_bellmanFixedPoint dp hα₀ hα₁; simpa only [π_det, V, hV] using hf_le I
/-- Under everywhere Borel measurable $\varepsilon$-selectors for $\mathcal{B}$, there exists a
uniform deterministic Markov policy with discounted cost at most $V^*(I) + \varepsilon$. -/
theorem exists_deterministicMarkovPolicy_le_optimalDiscountedValue_add [Nonempty 𝒰]
    (hSel : ∀ (ε : ℝ), 0 < ε → ∀ v : BoundedBorelMap (InfoSpace Part) ℝ,
      ∃ f : InfoSpace Part → 𝒰, Measurable f ∧
        ∀ I, g I (f I) + α * ∫ I', v I' ∂K (I, f I) ≤ bellmanOp dp v I + ε)
    {ε : ℝ} (hε : 0 < ε) : ∃ π_det : DeterministicMarkovPolicy Part 𝒰, ∀ I : InfoSpace Part,
      policyDiscountedCost g K α π_det.toRandomizedHistoryPolicy I ≤
        optimalDiscountedValue g K α I + ε := by
  obtain ⟨π_det, hπ⟩ := exists_deterministicMarkovPolicy_le_bellmanFixedPoint_add dp hα₀ hα₁ hSel hε
  exact ⟨π_det, fun I ↦ (hπ I).trans
    (add_le_add_left (bellmanFixedPoint_le_optimalDiscountedValue dp hα₀ hα₁ I) ε)⟩
end ValueEquationTheorems
end ValueEquationAndEpsilonOptimal

end Papers.arxiv_2608_13825
