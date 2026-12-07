module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Francis Dixon, "Adaptive AI
   Delegation under Uncertainty: A Bayesian Governance Policy for Sequential Decision
   Authority", arXiv:2606.29406 (v1), https://arxiv.org/abs/2606.29406. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.StrongSetOrder
public import PaperLib.Probability.Decision.MarkovDecisionProcess.MeasurableBellman
public import Papers.arxiv_2606_29406.BeliefAtRisk
public import Papers.arxiv_2606_29406.Defs

/-!
# Governance Primitives, Bellman Fixed-Point Existence, and Decision-Epoch Algorithm

Formalization of Assumption 1, the discounted governance
Bellman contraction and stationary-policy existence theorem, supplementary
Bellman operator bounds (`appendix/a_proofs.tex:14-16`), and Algorithm 1
(`appendix/c_computational_algorithm.tex:3-18`) from Matthew Francis Dixon, *"Adaptive AI Delegation
under Uncertainty: A Bayesian Governance Policy for Sequential Decision Authority"*
(`arXiv:2606.29406v1`).

## Main declarations

- `Papers.arxiv_2606_29406.GovernancePrimitives`: state, action, delegation-weight, convex
  admissibility, bounded Borel reward, discount, and Markov transition-kernel primitives, with
  order-embedding and Markov-kernel instance APIs.
- `Papers.arxiv_2606_29406.optimalActionFinset`,
  `Papers.arxiv_2606_29406.optimalWeightFinset`,
  `Papers.arxiv_2606_29406.governanceActionVal`,
  `Papers.arxiv_2606_29406.governanceBellmanOp`,
  `Papers.arxiv_2606_29406.governanceOptimalActions`,
  `Papers.arxiv_2606_29406.governanceOptimalWeights`: governance action-value evaluation,
  optimal Bellman operator, and nonempty finite optimal action and delegation-weight
  correspondences.
- `Papers.arxiv_2606_29406.norm_governanceBellmanOp_sub_le`,
  `Papers.arxiv_2606_29406.contractingWith_governanceBellmanOp`,
  `Papers.arxiv_2606_29406.governanceValueStar`,
  `Papers.arxiv_2606_29406.governanceValueStar_unique`,
  `Papers.arxiv_2606_29406.governanceValueStar_unique_bounded_measurable`,
  `Papers.arxiv_2606_29406.optimalGovernancePolicy`,
  `Papers.arxiv_2606_29406.existence_and_uniqueness_of_governance_value`: supremum-norm
  contraction, unique optimal governance value fixed point, measurable greedy stationary policy,
  and policy-value optimality.
- `Papers.arxiv_2606_29406.AlgorithmStepRecord`,
  `Papers.arxiv_2606_29406.epochGovernanceState`,
  `Papers.arxiv_2606_29406.governanceDecisionEpoch`,
  `Papers.arxiv_2606_29406.governanceDecisionEpoch_invariants`: per-epoch governance-aware
  Bayesian decision process (Steps 1–10 of Algorithm 1) with simplex preservation, convex
  admissibility, and Bellman action optimality.

## Source correspondence

- `sections/08_structural_properties.tex:8-11`:
  `GovernancePrimitives`, `GovernancePrimitives.alpha_mono`,
  `GovernancePrimitives.alpha_strictMono`, `GovernancePrimitives.alpha_injective`,
  `GovernancePrimitives.executedRecommendation_mem_admissible`.
- `sections/08_structural_properties.tex:13-29` and
  `appendix/a_proofs.tex:14-16`: `governanceActionVal`, `governanceBellmanOp`,
  `governanceOptimalActions`, `governanceOptimalWeights`,
  `abs_governanceBellmanOp_sub_le_max_integral`, `abs_governanceBellmanOp_sub_le`,
  `norm_governanceBellmanOp_sub_le`, `contractingWith_governanceBellmanOp`,
  `governanceValueStar`, `governanceBellmanOp_governanceValueStar`,
  `governanceValueStar_unique`, `governanceValueStar_unique_bounded_measurable`,
  `optimalGovernancePolicy`, `optimalGovernancePolicy_mem_optimalActions`,
  `governancePolicyValue_optimalGovernancePolicy`,
  `existence_and_uniqueness_of_governance_value`,
  `existence_of_optimal_measurable_governance_policy`.
- `appendix/c_computational_algorithm.tex:3-18` (Algorithm 1): `AlgorithmStepRecord`,
  `epochGovernanceState`, `governanceDecisionEpoch`,
  `isProbDist_governanceDecisionEpoch_posteriorBelief`,
  `governanceDecisionEpoch_bar_nonneg`,
  `governanceDecisionEpoch_executedRec_mem_admissible`,
  `governanceDecisionEpoch_selectedAction_mem_optimalActions`,
  `governanceDecisionEpoch_invariants`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29406

open MeasureTheory PaperLib.Optimization.ComparativeStatics ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### State, Action, and Utility Governance Primitives -/

section Primitives

/-- State, action, delegation-weight, admissibility, bounded measurable utility, discount, and
Markov transition-kernel primitives (`\label{ass:governance_primitives}`,
`sections/08_structural_properties.tex:8-11`). -/
@[ext]
structure GovernancePrimitives (S G U : Type*) [MeasurableSpace S] [Fintype G] [LinearOrder G]
    [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U] where
  /-- Delegation weight mapping `α : G → [0, 1]` assigning AI authority share to each action. -/
  alpha : G → ℝ
  /-- Every governance action has delegation weight in `[0, 1]`. -/
  alpha_mem_Icc : ∀ g, alpha g ∈ Set.Icc (0 : ℝ) 1
  /-- The linear order on `G` is induced by delegated authority: `g₁ ≤ g₂ ↔ α(g₁) ≤ α(g₂)`. -/
  order_iff_alpha_le : ∀ g₁ g₂ : G, g₁ ≤ g₂ ↔ alpha g₁ ≤ alpha g₂
  /-- Convex admissible recommendation set `𝒰 ⊆ U` in a normed real vector space. -/
  admissible : Set U
  /-- Convexity of the admissible recommendation set `𝒰`. -/
  convex_admissible : Convex ℝ admissible
  /-- Bounded Borel-measurable one-period governance utility `r_G(·, g)` for each action `g`. -/
  rG : G → BoundedBorelMap S ℝ
  /-- Sequential governance discount factor `γ ∈ (0, 1)`. -/
  gamma : ℝ
  /-- Strict positivity `0 < γ` of the governance discount factor. -/
  gamma_pos : 0 < gamma
  /-- Strict sub-unit bound `γ < 1` of the governance discount factor. -/
  gamma_lt_one : gamma < 1
  /-- Action-indexed Markov transition kernel `Q(· | s, g)` on the governance state space `S`. -/
  Q : G → Kernel S S
  /-- Every governance action induces a Markov probability transition kernel on `S`. -/
  isMarkovKernel_Q : ∀ g, IsMarkovKernel (Q g)

namespace GovernancePrimitives

variable {S G U : Type*} [MeasurableSpace S] [Fintype G] [LinearOrder G] [Nonempty G]
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- Markov-kernel instance for the transition kernel `P.Q g` at any governance action `g`. -/
instance instIsMarkovKernel (P : GovernancePrimitives S G U) (g : G) : IsMarkovKernel (P.Q g) :=
  P.isMarkovKernel_Q g

/-- Nonnegativity `0 ≤ α(g)` of every governance delegation weight. -/
theorem alpha_nonneg (P : GovernancePrimitives S G U) (g : G) : 0 ≤ P.alpha g :=
  (P.alpha_mem_Icc g).1

/-- Unit upper bound `α(g) ≤ 1` of every governance delegation weight. -/
theorem alpha_le_one (P : GovernancePrimitives S G U) (g : G) : P.alpha g ≤ 1 :=
  (P.alpha_mem_Icc g).2

/-- Monotonicity of the delegation weight map `α : G → ℝ`. -/
theorem alpha_mono (P : GovernancePrimitives S G U) : Monotone P.alpha :=
  fun g₁ g₂ h ↦ (P.order_iff_alpha_le g₁ g₂).mp h

/-- Strict inequality equivalence `g₁ < g₂ ↔ α(g₁) < α(g₂)` under authority ordering. -/
theorem order_lt_iff_alpha_lt (P : GovernancePrimitives S G U) (g₁ g₂ : G) :
    g₁ < g₂ ↔ P.alpha g₁ < P.alpha g₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, P.order_iff_alpha_le, P.order_iff_alpha_le]

/-- Strict monotonicity of `α : G → ℝ` on the linearly ordered governance action space `G`. -/
theorem alpha_strictMono (P : GovernancePrimitives S G U) : StrictMono P.alpha :=
  fun g₁ g₂ h ↦ (P.order_lt_iff_alpha_lt g₁ g₂).mp h

/-- Injectivity of `α : G → ℝ`: distinct governance actions carry distinct delegation weights. -/
theorem alpha_injective (P : GovernancePrimitives S G U) : Function.Injective P.alpha :=
  P.alpha_strictMono.injective

/-- Nonnegativity `0 ≤ γ` of the governance discount factor. -/
theorem gamma_nonneg (P : GovernancePrimitives S G U) : 0 ≤ P.gamma :=
  P.gamma_pos.le

/-- Positivity `0 < 1 - γ` of the discount gap. -/
theorem one_sub_gamma_pos (P : GovernancePrimitives S G U) : 0 < 1 - P.gamma :=
  sub_pos.mpr P.gamma_lt_one

/-- Admissibility preservation: for any admissible `uAI, uRef ∈ P.admissible` and action `g : G`,
the governed recommendation `executedRecommendation P.alpha g uAI uRef` lies in `P.admissible`. -/
theorem executedRecommendation_mem_admissible (P : GovernancePrimitives S G U) {uAI uRef : U}
    (huAI : uAI ∈ P.admissible) (huRef : uRef ∈ P.admissible) (g : G) :
    executedRecommendation P.alpha g uAI uRef ∈ P.admissible :=
  executedRecommendation_mem_of_convex (P.alpha_mem_Icc g) P.convex_admissible huAI huRef

end GovernancePrimitives

end Primitives

/-! ### Finite Optimal Action and Delegation-Weight Correspondences -/

section OptimalCorrespondences

/-- Finite correspondence `arg max_{g ∈ G} q(g)` of optimal governance actions for an action-value
objective `q : G → ℝ`. -/
def optimalActionFinset {G : Type*} [Fintype G] (q : G → ℝ) : Finset G :=
  argmaxFinset Finset.univ q

lemma optimalActionFinset_def {G : Type*} [Fintype G] (q : G → ℝ) :
    optimalActionFinset q = argmaxFinset Finset.univ q := by
  rfl

@[simp]
theorem mem_optimalActionFinset_iff {G : Type*} [Fintype G] {q : G → ℝ} {g : G} :
    g ∈ optimalActionFinset q ↔ ∀ g' : G, q g' ≤ q g := by
  simp [optimalActionFinset, mem_argmaxFinset_iff]

@[simp]
theorem coe_optimalActionFinset {G : Type*} [Fintype G] (q : G → ℝ) :
    (optimalActionFinset q : Set G) = argmaxSet Set.univ q := by
  rw [optimalActionFinset, coe_argmaxFinset, Finset.coe_univ]

/-- Nonemptiness of the optimal governance action correspondence on a finite nonempty `G`. -/
theorem optimalActionFinset_nonempty {G : Type*} [Fintype G] [Nonempty G] (q : G → ℝ) :
    (optimalActionFinset q).Nonempty :=
  argmaxFinset_nonempty Finset.univ_nonempty q

/-- Finite correspondence `{α(g) | g ∈ arg max_{g' ∈ G} q(g')}` of optimal delegation weights. -/
def optimalWeightFinset {G : Type*} [Fintype G] (α : G → ℝ) (q : G → ℝ) : Finset ℝ := by
  classical exact (optimalActionFinset q).image α

theorem mem_optimalWeightFinset_iff_exists_mem {G : Type*} [Fintype G] {α : G → ℝ} {q : G → ℝ}
    {w : ℝ} : w ∈ optimalWeightFinset α q ↔ ∃ g ∈ optimalActionFinset q, α g = w := by
  classical
  change w ∈ (optimalActionFinset q).image α ↔ _
  exact Finset.mem_image

@[simp]
theorem mem_optimalWeightFinset_iff {G : Type*} [Fintype G] {α : G → ℝ} {q : G → ℝ} {w : ℝ} :
    w ∈ optimalWeightFinset α q ↔ ∃ g : G, (∀ g' : G, q g' ≤ q g) ∧ α g = w := by
  simp [mem_optimalWeightFinset_iff_exists_mem]

theorem coe_optimalWeightFinset_eq_image {G : Type*} [Fintype G] (α : G → ℝ) (q : G → ℝ) :
    (optimalWeightFinset α q : Set ℝ) = α '' (optimalActionFinset q : Set G) := by
  ext w
  simp [mem_optimalWeightFinset_iff, mem_argmaxSet_iff]

@[simp]
theorem coe_optimalWeightFinset {G : Type*} [Fintype G] (α : G → ℝ) (q : G → ℝ) :
    (optimalWeightFinset α q : Set ℝ) = α '' argmaxSet Set.univ q := by
  rw [coe_optimalWeightFinset_eq_image, coe_optimalActionFinset]

/-- Nonemptiness of the optimal delegation-weight correspondence on a finite nonempty `G`. -/
theorem optimalWeightFinset_nonempty {G : Type*} [Fintype G] [Nonempty G] (α : G → ℝ)
    (q : G → ℝ) : (optimalWeightFinset α q).Nonempty := by
  obtain ⟨g, hg⟩ := optimalActionFinset_nonempty q
  exact ⟨α g, mem_optimalWeightFinset_iff_exists_mem.mpr ⟨g, hg, rfl⟩⟩

/-- Under a monotone delegation map `α`, the least optimal delegation weight equals `α` applied to
the least optimal governance action. -/
theorem min'_optimalWeightFinset_eq {G : Type*} [Fintype G] [LinearOrder G] [Nonempty G]
    {α : G → ℝ} (hα : Monotone α) (q : G → ℝ) :
    (optimalWeightFinset α q).min' (optimalWeightFinset_nonempty α q) =
      α ((optimalActionFinset q).min' (optimalActionFinset_nonempty q)) := by
  apply le_antisymm
  · refine Finset.min'_le _ _ (mem_optimalWeightFinset_iff_exists_mem.mpr ?_)
    exact ⟨_, Finset.min'_mem _ (optimalActionFinset_nonempty q), rfl⟩
  · obtain ⟨g, hg, hgw⟩ := mem_optimalWeightFinset_iff_exists_mem.mp
      (Finset.min'_mem (optimalWeightFinset α q) (optimalWeightFinset_nonempty α q))
    exact hgw ▸ hα (Finset.min'_le (optimalActionFinset q) g hg)

/-- Under a monotone delegation map `α`, the greatest optimal delegation weight equals `α` applied
to the greatest optimal governance action. -/
theorem max'_optimalWeightFinset_eq {G : Type*} [Fintype G] [LinearOrder G] [Nonempty G]
    {α : G → ℝ} (hα : Monotone α) (q : G → ℝ) :
    (optimalWeightFinset α q).max' (optimalWeightFinset_nonempty α q) =
      α ((optimalActionFinset q).max' (optimalActionFinset_nonempty q)) := by
  apply le_antisymm
  · obtain ⟨g, hg, hgw⟩ := mem_optimalWeightFinset_iff_exists_mem.mp
      (Finset.max'_mem (optimalWeightFinset α q) (optimalWeightFinset_nonempty α q))
    exact hgw ▸ hα (Finset.le_max' (optimalActionFinset q) g hg)
  · refine Finset.le_max' _ _ (mem_optimalWeightFinset_iff_exists_mem.mpr ?_)
    exact ⟨_, Finset.max'_mem _ (optimalActionFinset_nonempty q), rfl⟩

end OptimalCorrespondences

/-! ### Governance Bellman Operator, Contraction, and Stationary Policy Existence -/

section BellmanOperatorAndFixedPoint

variable {S G U : Type*} [MeasurableSpace S] [Fintype G] [LinearOrder G] [Nonempty G]
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- State-action Bellman evaluation `s ↦ r_G(s, g) + γ ∫ V(s') Q(ds' | s, g)` as a bounded Borel
map on the governance state space `S`. -/
def governanceActionVal (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) (g : G) :
    BoundedBorelMap S ℝ :=
  kernelBellmanActionVal P.Q P.rG P.gamma V g

lemma governanceActionVal_def (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) (g : G) :
    governanceActionVal P V g = kernelBellmanActionVal P.Q P.rG P.gamma V g := by
  rfl

@[simp]
lemma governanceActionVal_apply (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) (g : G)
    (s : S) : governanceActionVal P V g s = P.rG g s + P.gamma * ∫ s', V s' ∂(P.Q g s) := by
  simp [governanceActionVal]

/-- Optimal governance Bellman operator
`(𝒯 V)(s) = max_{g ∈ G} {r_G(s, g) + γ ∫ V(s') Q(ds' | s, g)}`. -/
def governanceBellmanOp (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) :
    BoundedBorelMap S ℝ :=
  kernelOptBellmanOp P.Q P.rG P.gamma V

lemma governanceBellmanOp_def (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) :
    governanceBellmanOp P V = kernelOptBellmanOp P.Q P.rG P.gamma V := by
  rfl

@[simp]
lemma governanceBellmanOp_apply (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ)
    (s : S) : governanceBellmanOp P V s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun g ↦ P.rG g s + P.gamma * ∫ s', V s' ∂(P.Q g s)) := by
  simp [governanceBellmanOp]

theorem governanceBellmanOp_apply_eq_sup'_actionVal (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) (s : S) :
    governanceBellmanOp P V s =
      Finset.univ.sup' Finset.univ_nonempty (fun g ↦ governanceActionVal P V g s) := by
  simp [governanceBellmanOp, governanceActionVal]

/-- Every state-action Bellman evaluation is bounded above by `governanceBellmanOp P V s`. -/
theorem governanceActionVal_le_governanceBellmanOp (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) (g : G) (s : S) :
    governanceActionVal P V g s ≤ governanceBellmanOp P V s :=
  kernelBellmanActionVal_le_kernelOptBellmanOp P.Q P.rG P.gamma V g s

/-- Pointwise monotonicity of `governanceBellmanOp P` on `BoundedBorelMap S ℝ`. -/
theorem governanceBellmanOp_mono (P : GovernancePrimitives S G U) {V W : BoundedBorelMap S ℝ}
    (hVW : ∀ s, V s ≤ W s) (s : S) :
    governanceBellmanOp P V s ≤ governanceBellmanOp P W s :=
  kernelOptBellmanOp_mono P.Q P.rG P.gamma_nonneg hVW s

/-- State-indexed optimal governance action correspondence `arg max_{g ∈ G} Q_V(s, g)`. -/
def governanceOptimalActions (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) (s : S) :
    Finset G :=
  optimalActionFinset (fun g ↦ governanceActionVal P V g s)

lemma governanceOptimalActions_def (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ)
    (s : S) :
    governanceOptimalActions P V s = optimalActionFinset (fun g ↦ governanceActionVal P V g s) := by
  rfl

theorem mem_governanceOptimalActions_iff_actionVal (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) {s : S} {g : G} :
    g ∈ governanceOptimalActions P V s ↔
      ∀ g' : G, governanceActionVal P V g' s ≤ governanceActionVal P V g s := by
  rw [governanceOptimalActions_def, mem_optimalActionFinset_iff]

@[simp]
theorem mem_governanceOptimalActions_iff (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) {s : S} {g : G} :
    g ∈ governanceOptimalActions P V s ↔
      ∀ g' : G, P.rG g' s + P.gamma * ∫ s', V s' ∂(P.Q g' s) ≤
        P.rG g s + P.gamma * ∫ s', V s' ∂(P.Q g s) := by
  simp [governanceOptimalActions_def]

theorem mem_governanceOptimalActions_iff_eq_bellmanOp (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) {s : S} {g : G} :
    g ∈ governanceOptimalActions P V s ↔
      governanceActionVal P V g s = governanceBellmanOp P V s := by
  rw [mem_governanceOptimalActions_iff_actionVal, governanceBellmanOp_apply_eq_sup'_actionVal]
  refine ⟨fun h ↦ le_antisymm (Finset.le_sup' (fun g' ↦ governanceActionVal P V g' s)
    (Finset.mem_univ g)) (Finset.sup'_le Finset.univ_nonempty _ fun g' _ ↦ h g'),
    fun h g' ↦ h ▸ Finset.le_sup' (fun b ↦ governanceActionVal P V b s) (Finset.mem_univ g')⟩

/-- Nonemptiness of the optimal governance action correspondence at every state `s`. -/
theorem governanceOptimalActions_nonempty (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) (s : S) : (governanceOptimalActions P V s).Nonempty :=
  optimalActionFinset_nonempty _

/-- State-indexed optimal delegation-weight correspondence `{α(g) | g ∈ arg max Q_V(s, ·)}`. -/
def governanceOptimalWeights (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) (s : S) :
    Finset ℝ :=
  optimalWeightFinset P.alpha (fun g ↦ governanceActionVal P V g s)

lemma governanceOptimalWeights_def (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ)
    (s : S) :
    governanceOptimalWeights P V s =
      optimalWeightFinset P.alpha (fun g ↦ governanceActionVal P V g s) := by
  rfl

theorem mem_governanceOptimalWeights_iff_exists_mem (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) {s : S} {w : ℝ} :
    w ∈ governanceOptimalWeights P V s ↔
      ∃ g ∈ governanceOptimalActions P V s, P.alpha g = w :=
  mem_optimalWeightFinset_iff_exists_mem

@[simp]
theorem mem_governanceOptimalWeights_iff (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) {s : S} {w : ℝ} :
    w ∈ governanceOptimalWeights P V s ↔
      ∃ g : G, (∀ g' : G, P.rG g' s + P.gamma * ∫ s', V s' ∂(P.Q g' s) ≤
        P.rG g s + P.gamma * ∫ s', V s' ∂(P.Q g s)) ∧ P.alpha g = w := by
  simp [governanceOptimalWeights_def]

theorem coe_governanceOptimalWeights_eq_image (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) (s : S) :
    (governanceOptimalWeights P V s : Set ℝ) =
      P.alpha '' (governanceOptimalActions P V s : Set G) :=
  coe_optimalWeightFinset_eq_image P.alpha _

/-- Nonemptiness of the optimal delegation-weight correspondence at every state `s`. -/
theorem governanceOptimalWeights_nonempty (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) (s : S) : (governanceOptimalWeights P V s).Nonempty :=
  optimalWeightFinset_nonempty P.alpha _

/-- Pointwise integral-difference bound (`sections/08_structural_properties.tex:26-28`):
`|(𝒯 V)(s) - (𝒯 W)(s)| ≤ γ max_{g ∈ G} |∫ (V(s') - W(s')) Q(ds' | s, g)|`. -/
theorem abs_governanceBellmanOp_sub_le_max_integral (P : GovernancePrimitives S G U)
    (V W : BoundedBorelMap S ℝ) (s : S) :
    |governanceBellmanOp P V s - governanceBellmanOp P W s| ≤
      P.gamma * Finset.univ.sup' Finset.univ_nonempty
        (fun g ↦ |∫ s', (V s' - W s') ∂(P.Q g s)|) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun g ↦ |∫ s', (V s' - W s') ∂(P.Q g s)|)
  have hact : ∀ g : G, |governanceActionVal P V g s - governanceActionVal P W g s| ≤
      P.gamma * M := fun g ↦ by
    have hdiff : governanceActionVal P V g s - governanceActionVal P W g s =
        P.gamma * ∫ s', (V s' - W s') ∂(P.Q g s) := by
      have hint : (∫ s', V s' ∂(P.Q g s)) - ∫ s', W s' ∂(P.Q g s) =
          ∫ s', (V s' - W s') ∂(P.Q g s) :=
        (integral_sub (V.integrable (P.Q g s)) (W.integrable (P.Q g s))).symm
      simp only [governanceActionVal_apply]
      linarith [congrArg (P.gamma * ·) hint]
    rw [hdiff, abs_mul, abs_of_nonneg P.gamma_nonneg]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun b ↦ |∫ s', (V s' - W s') ∂(P.Q b s)|) (Finset.mem_univ g))
      P.gamma_nonneg
  rw [abs_le]
  refine ⟨?_, sub_le_iff_le_add'.mpr ?_⟩
  · have hW : governanceBellmanOp P W s ≤ governanceBellmanOp P V s + P.gamma * M := by
      rw [governanceBellmanOp_apply_eq_sup'_actionVal]
      refine Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦ ?_
      linarith [(abs_le.mp (hact g)).1, governanceActionVal_le_governanceBellmanOp P V g s]
    linarith
  · rw [governanceBellmanOp_apply_eq_sup'_actionVal]
    refine Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦ ?_
    linarith [(abs_le.mp (hact g)).2, governanceActionVal_le_governanceBellmanOp P W g s]

/-- Pointwise supremum-norm difference bound `|(𝒯 V)(s) - (𝒯 W)(s)| ≤ γ ‖V - W‖`
(`sections/08_structural_properties.tex:29`). -/
theorem abs_governanceBellmanOp_sub_le (P : GovernancePrimitives S G U)
    (V W : BoundedBorelMap S ℝ) (s : S) :
    |governanceBellmanOp P V s - governanceBellmanOp P W s| ≤ P.gamma * ‖V - W‖ := by
  refine (abs_governanceBellmanOp_sub_le_max_integral P V W s).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦ ?_)
    P.gamma_nonneg
  simpa only [Real.norm_eq_abs, BoundedBorelMap.sub_apply] using
    norm_integral_boundedBorelMap_le (P.Q g) (V - W) s

/-- Supremum-norm Lipschitz contraction inequality `‖𝒯 V - 𝒯 W‖ ≤ γ ‖V - W‖` on bounded Borel
value functions (`\label{thm:existence}`, `sections/08_structural_properties.tex:29`). -/
theorem norm_governanceBellmanOp_sub_le (P : GovernancePrimitives S G U)
    (V W : BoundedBorelMap S ℝ) :
    ‖governanceBellmanOp P V - governanceBellmanOp P W‖ ≤ P.gamma * ‖V - W‖ :=
  norm_kernelOptBellmanOp_sub_le P.Q P.rG P.gamma_nonneg V W

/-- Under `GovernancePrimitives`, the governance Bellman operator `𝒯` is a `γ`-contraction on the
Banach space `BoundedBorelMap S ℝ`. -/
theorem contractingWith_governanceBellmanOp (P : GovernancePrimitives S G U) :
    ContractingWith ⟨P.gamma, P.gamma_nonneg⟩ (governanceBellmanOp P) :=
  contractingWith_kernelOptBellmanOp P.Q P.rG P.gamma_nonneg P.gamma_lt_one

/-- Unique optimal governance value function `V⋆ ∈ BoundedBorelMap S ℝ`. -/
def governanceValueStar (P : GovernancePrimitives S G U) : BoundedBorelMap S ℝ :=
  kernelOptValue P.Q P.rG P.gamma_nonneg P.gamma_lt_one

lemma governanceValueStar_def (P : GovernancePrimitives S G U) :
    governanceValueStar P = kernelOptValue P.Q P.rG P.gamma_nonneg P.gamma_lt_one := by
  rfl

/-- Fixed-point optimality equation `𝒯 V⋆ = V⋆` for `governanceValueStar`. -/
theorem governanceBellmanOp_governanceValueStar (P : GovernancePrimitives S G U) :
    governanceBellmanOp P (governanceValueStar P) = governanceValueStar P :=
  kernelOptBellmanOp_kernelOptValue P.Q P.rG P.gamma_nonneg P.gamma_lt_one

/-- Pointwise Bellman optimality equation at state `s` for `governanceValueStar P`. -/
theorem governanceValueStar_apply_eq_sup' (P : GovernancePrimitives S G U) (s : S) :
    governanceValueStar P s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun g ↦ P.rG g s + P.gamma * ∫ s', governanceValueStar P s' ∂(P.Q g s)) := by
  rw [← DFunLike.congr_fun (governanceBellmanOp_governanceValueStar P) s,
    governanceBellmanOp_apply]

/-- Uniqueness of `governanceValueStar P` in `BoundedBorelMap S ℝ`. -/
theorem governanceValueStar_unique (P : GovernancePrimitives S G U) {V : BoundedBorelMap S ℝ}
    (hV : governanceBellmanOp P V = V) : V = governanceValueStar P :=
  kernelOptValue_unique P.Q P.rG P.gamma_nonneg P.gamma_lt_one hV

/-- Uniqueness of `governanceValueStar P` among all raw bounded measurable functions `v : S → ℝ`
solving the pointwise Bellman fixed-point equation (`appendix/a_proofs.tex:14-16`). -/
theorem governanceValueStar_unique_bounded_measurable (P : GovernancePrimitives S G U) {v : S → ℝ}
    (hv : Measurable v) (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖v s‖ ≤ M)
    (hfp : ∀ s,
      Finset.univ.sup' Finset.univ_nonempty (fun g ↦ P.rG g s + P.gamma * ∫ s', v s' ∂(P.Q g s)) =
        v s)
    (s : S) : v s = governanceValueStar P s :=
  kernelOptValue_unique_fn P.Q P.rG P.gamma_nonneg P.gamma_lt_one hv hbound hfp s

/-- Geometric supremum-norm convergence rate for governance value iteration from any `V₀`. -/
theorem norm_iterate_governanceBellmanOp_sub_le (P : GovernancePrimitives S G U)
    (V₀ : BoundedBorelMap S ℝ) (n : ℕ) :
    ‖(governanceBellmanOp P)^[n] V₀ - governanceValueStar P‖ ≤
      P.gamma ^ n / (1 - P.gamma) * ‖governanceBellmanOp P V₀ - V₀‖ :=
  norm_iterate_kernelOptBellmanOp_sub_le P.Q P.rG P.gamma_nonneg P.gamma_lt_one V₀ n

/-- Conservative greedy governance selector choosing the least-delegation action maximizing
`governanceActionVal P V · s` (`appendix/a_proofs.tex:19` and
`appendix/c_computational_algorithm.tex:12-13`). -/
def greedyGovernanceAction (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) (s : S) : G :=
  kernelGreedyPolicy P.Q P.rG P.gamma V s

lemma greedyGovernanceAction_def (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ)
    (s : S) : greedyGovernanceAction P V s = kernelGreedyPolicy P.Q P.rG P.gamma V s := by
  rfl

/-- `greedyGovernanceAction P V s` belongs to `governanceOptimalActions P V s` at every state
`s`. -/
theorem greedyGovernanceAction_mem_optimalActions (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) (s : S) :
    greedyGovernanceAction P V s ∈ governanceOptimalActions P V s :=
  (mem_governanceOptimalActions_iff_actionVal P V).mpr fun g' ↦
    (isKernelGreedyPolicy_iff.mp (isKernelGreedyPolicy_kernelGreedyPolicy P.Q P.rG P.gamma V)) s g'

/-- `greedyGovernanceAction P V s` equals the least element of `governanceOptimalActions P V s`
under the delegated-authority order. -/
theorem greedyGovernanceAction_eq_min' (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) (s : S) :
    greedyGovernanceAction P V s =
      (governanceOptimalActions P V s).min' (governanceOptimalActions_nonempty P V s) := by
  let m := (governanceOptimalActions P V s).min' (governanceOptimalActions_nonempty P V s)
  have hm : m ∈ governanceOptimalActions P V s :=
    Finset.min'_mem (governanceOptimalActions P V s) (governanceOptimalActions_nonempty P V s)
  rw [greedyGovernanceAction_def, kernelGreedyPolicy_eq_iff]
  refine ⟨(mem_governanceOptimalActions_iff_actionVal P V).mp hm, fun b hb ↦ ?_⟩
  refine lt_of_le_of_ne ((mem_governanceOptimalActions_iff_actionVal P V).mp hm b) fun heq ↦ ?_
  have hb_mem : b ∈ governanceOptimalActions P V s :=
    (mem_governanceOptimalActions_iff_actionVal P V).mpr fun g' ↦
      ((mem_governanceOptimalActions_iff_actionVal P V).mp hm g').trans heq.symm.le
  exact (not_le_of_gt hb) (Finset.min'_le (governanceOptimalActions P V s) b hb_mem)

/-- `greedyGovernanceAction P V s` attains `governanceBellmanOp P V s` at every state `s`. -/
theorem governanceActionVal_greedyGovernanceAction (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) (s : S) :
    governanceActionVal P V (greedyGovernanceAction P V s) s = governanceBellmanOp P V s :=
  kernelBellmanActionVal_kernelGreedyPolicy P.Q P.rG P.gamma V s

/-- Measurability of `greedyGovernanceAction P V : S → G` for any measurable space on `G`. -/
theorem measurable_greedyGovernanceAction [MeasurableSpace G] (P : GovernancePrimitives S G U)
    (V : BoundedBorelMap S ℝ) : Measurable (greedyGovernanceAction P V) :=
  measurable_kernelGreedyPolicy P.Q P.rG P.gamma V

/-- Canonical optimal stationary governance policy `π_G⋆ : S → G` selecting the least-delegation
Bellman-optimal action at each governance state `s`. -/
def optimalGovernancePolicy (P : GovernancePrimitives S G U) : S → G :=
  greedyGovernanceAction P (governanceValueStar P)

lemma optimalGovernancePolicy_def (P : GovernancePrimitives S G U) :
    optimalGovernancePolicy P = greedyGovernanceAction P (governanceValueStar P) := by
  rfl

/-- `optimalGovernancePolicy P s` is the least action in
`governanceOptimalActions P (governanceValueStar P) s`. -/
theorem optimalGovernancePolicy_eq_min' (P : GovernancePrimitives S G U) (s : S) :
    optimalGovernancePolicy P s =
      (governanceOptimalActions P (governanceValueStar P) s).min'
        (governanceOptimalActions_nonempty P (governanceValueStar P) s) :=
  greedyGovernanceAction_eq_min' P (governanceValueStar P) s

/-- Pointwise argmax optimality of `optimalGovernancePolicy P` (`\label{thm:existence}`,
`sections/08_structural_properties.tex:20-22`). -/
theorem optimalGovernancePolicy_mem_optimalActions (P : GovernancePrimitives S G U) (s : S) :
    optimalGovernancePolicy P s ∈ governanceOptimalActions P (governanceValueStar P) s :=
  greedyGovernanceAction_mem_optimalActions P (governanceValueStar P) s

/-- Evaluating `governanceActionVal` along `optimalGovernancePolicy P` gives
`governanceValueStar`. -/
theorem governanceActionVal_optimalGovernancePolicy (P : GovernancePrimitives S G U) (s : S) :
    governanceActionVal P (governanceValueStar P) (optimalGovernancePolicy P s) s =
      governanceValueStar P s := by
  rw [optimalGovernancePolicy_def, governanceActionVal_greedyGovernanceAction,
    DFunLike.congr_fun (governanceBellmanOp_governanceValueStar P) s]

/-- Measurability of the optimal stationary governance policy `optimalGovernancePolicy P`. -/
theorem measurable_optimalGovernancePolicy [MeasurableSpace G] (P : GovernancePrimitives S G U) :
    Measurable (optimalGovernancePolicy P) :=
  measurable_greedyGovernanceAction P (governanceValueStar P)

/-- Stationary policy Bellman evaluation operator `𝒯_π` along a measurable governance policy `π`. -/
def governancePolicyBellmanOp [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (P : GovernancePrimitives S G U) (π : S → G) (hπ : Measurable π)
    (V : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  kernelPolicyBellmanOp P.Q P.rG P.gamma π hπ V

lemma governancePolicyBellmanOp_def [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (P : GovernancePrimitives S G U) (π : S → G) (hπ : Measurable π)
    (V : BoundedBorelMap S ℝ) :
    governancePolicyBellmanOp P π hπ V = kernelPolicyBellmanOp P.Q P.rG P.gamma π hπ V := by
  rfl

/-- Unique discounted value function `V_π ∈ BoundedBorelMap S ℝ` of a measurable stationary
governance policy `π : S → G`. -/
def governancePolicyValue [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (P : GovernancePrimitives S G U) (π : S → G) (hπ : Measurable π) : BoundedBorelMap S ℝ :=
  kernelPolicyValue P.Q P.rG P.gamma_nonneg P.gamma_lt_one π hπ

lemma governancePolicyValue_def [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (P : GovernancePrimitives S G U) (π : S → G) (hπ : Measurable π) :
    governancePolicyValue P π hπ =
      kernelPolicyValue P.Q P.rG P.gamma_nonneg P.gamma_lt_one π hπ := by
  rfl

/-- Every measurable stationary governance policy has value at most `governanceValueStar`. -/
theorem governancePolicyValue_le_governanceValueStar [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (P : GovernancePrimitives S G U) (π : S → G) (hπ : Measurable π) (s : S) :
    governancePolicyValue P π hπ s ≤ governanceValueStar P s :=
  kernelPolicyValue_le_kernelOptValue P.Q P.rG P.gamma_nonneg P.gamma_lt_one π hπ s

/-- The stationary policy value of `optimalGovernancePolicy P` equals `governanceValueStar P`. -/
theorem governancePolicyValue_optimalGovernancePolicy [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (P : GovernancePrimitives S G U) :
    governancePolicyValue P (optimalGovernancePolicy P) (measurable_optimalGovernancePolicy P) =
      governanceValueStar P :=
  kernelPolicyValue_kernelGreedyPolicy P.Q P.rG P.gamma_nonneg P.gamma_lt_one

/-- Existence and uniqueness of the governance value function and optimal stationary governance
policy (`\label{thm:existence}`, `sections/08_structural_properties.tex:13-29`). -/
theorem existence_and_uniqueness_of_governance_value (P : GovernancePrimitives S G U) :
    ContractingWith ⟨P.gamma, P.gamma_nonneg⟩ (governanceBellmanOp P) ∧
      (∃! VStar : BoundedBorelMap S ℝ, governanceBellmanOp P VStar = VStar) ∧
      governanceBellmanOp P (governanceValueStar P) = governanceValueStar P ∧
      ∃ piStar : S → G,
        ∀ s, piStar s ∈ governanceOptimalActions P (governanceValueStar P) s :=
  ⟨contractingWith_governanceBellmanOp P,
    ⟨governanceValueStar P, governanceBellmanOp_governanceValueStar P,
      fun _ hV ↦ governanceValueStar_unique P hV⟩,
    governanceBellmanOp_governanceValueStar P,
    ⟨optimalGovernancePolicy P, optimalGovernancePolicy_mem_optimalActions P⟩⟩

/-- Measurable stationary-policy optimality refinement of `\label{thm:existence}` on discrete
measurable governance action spaces: there exists a measurable stationary policy `piStar : S → G`
lying pointwise in `governanceOptimalActions P (governanceValueStar P)` whose policy value equals
`governanceValueStar P`. -/
theorem existence_of_optimal_measurable_governance_policy [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (P : GovernancePrimitives S G U) :
    ∃ (piStar : S → G) (hpi : Measurable piStar),
      (∀ s, piStar s ∈ governanceOptimalActions P (governanceValueStar P) s) ∧
        governancePolicyValue P piStar hpi = governanceValueStar P :=
  ⟨optimalGovernancePolicy P, measurable_optimalGovernancePolicy P,
    optimalGovernancePolicy_mem_optimalActions P,
    governancePolicyValue_optimalGovernancePolicy P⟩

end BellmanOperatorAndFixedPoint

/-! ### Governance-Aware Bayesian Decision Epoch (Algorithm 1) -/

section ComputationalAlgorithm

/-- Stored per-epoch output tuple `(b_t, g_t, BaR_t, u_t^{Exec})` recorded at Step 10 of the
governance-aware Bayesian decision process (`appendix/c_computational_algorithm.tex:15`). -/
@[ext]
structure AlgorithmStepRecord (X G U : Type*) where
  /-- Updated posterior belief `b_t` over latent states `X`. -/
  posteriorBelief : X → ℝ
  /-- Selected governance action `g_t ∈ G`. -/
  selectedAction : G
  /-- Belief-at-Risk diagnostic `BaR_t`. -/
  bar : ℝ
  /-- Governed executed recommendation `u_t^{Exec} ∈ U`. -/
  executedRec : U

/-- Augmented governance state `s_t^G = (b_t, u_t^{AI}, u_t^{Ref}, BaR_t, c_t, τ_t, η_t)` assembled
in Steps 1–6 of Algorithm 1 (`appendix/c_computational_algorithm.tex:6-11`). -/
def epochGovernanceState {O X U Η : Type*} [Fintype X]
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    GovernanceState X U Η :=
  let out := aiInfer L_ai obs
  let b := bayesFilterStep P_lat out.evidence bPrev
  ⟨b, out.recommendation, uRef, beliefAtRisk loss b bPrev, out.confidence, tau, eta⟩

@[simp]
lemma epochGovernanceState_belief {O X U Η : Type*} [Fintype X]
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    (epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta).belief =
      bayesFilterStep P_lat (L_ai obs).evidence bPrev := by
  simp [epochGovernanceState]

@[simp]
lemma epochGovernanceState_uAI {O X U Η : Type*} [Fintype X]
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    (epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta).uAI =
      (L_ai obs).recommendation := by
  simp [epochGovernanceState]

@[simp]
lemma epochGovernanceState_uRef {O X U Η : Type*} [Fintype X]
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    (epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta).uRef = uRef := by
  rfl

@[simp]
lemma epochGovernanceState_bar {O X U Η : Type*} [Fintype X]
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    (epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta).bar =
      beliefAtRisk loss (bayesFilterStep P_lat (L_ai obs).evidence bPrev) bPrev := by
  simp [epochGovernanceState]

@[simp]
lemma epochGovernanceState_confidence {O X U Η : Type*} [Fintype X]
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    (epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta).confidence =
      (L_ai obs).confidence := by
  simp [epochGovernanceState]

/-- Single decision-epoch execution of the Governance-Aware Bayesian Decision Process
(`appendix/c_computational_algorithm.tex:3-16`, Steps 1–10): receives `obs`, evaluates `L_ai obs`,
propagates `predictiveBelief P_lat bPrev`, updates posterior `b_t` via `bayesUpdate`, computes
`beliefAtRisk`, constructs `s_t^G`, selects the greedy optimal governance action `g_t` with respect
to Bellman value `V`, executes `u_t^{Exec} = α(g_t) u_t^{AI} + (1 - α(g_t)) u_t^{Ref}`, and stores
`(b_t, g_t, BaR_t, u_t^{Exec})`. -/
def governanceDecisionEpoch {O X G U Η : Type*} [Fintype X] [MeasurableSpace U]
    [MeasurableSpace Η] [Fintype G] [LinearOrder G] [Nonempty G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ)
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    AlgorithmStepRecord X G U :=
  let sG := epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta
  let g := greedyGovernanceAction P V sG
  ⟨sG.belief, g, sG.bar, executedRecommendation P.alpha g sG.uAI sG.uRef⟩

lemma governanceDecisionEpoch_def {O X G U Η : Type*} [Fintype X] [MeasurableSpace U]
    [MeasurableSpace Η] [Fintype G] [LinearOrder G] [Nonempty G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ)
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    governanceDecisionEpoch P V L_ai P_lat loss bPrev obs uRef tau eta =
      let sG := epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta
      let g := greedyGovernanceAction P V sG
      ⟨sG.belief, g, sG.bar, executedRecommendation P.alpha g sG.uAI sG.uRef⟩ := by
  rfl

/-- Probability-simplex invariance of Step 4 of Algorithm 1: under a row-stochastic transition
matrix `P_lat` and nonnegative AI evidence with positive marginal likelihood, the stored posterior
belief `b_t` satisfies `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_governanceDecisionEpoch_posteriorBelief {O X G U Η : Type*} [Fintype X]
    [DecidableEq X] [MeasurableSpace U] [MeasurableSpace Η] [Fintype G] [LinearOrder G]
    [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ)
    {L_ai : O → AIOutput X U} {P_lat : Matrix X X ℝ} (hP : P_lat ∈ Matrix.rowStochastic ℝ X)
    (loss : X → ℝ) {bPrev : X → ℝ} (hbPrev : IsProbDist bPrev) {obs : O}
    (hq : ∀ i, 0 ≤ (L_ai obs).evidence i)
    (hpos : 0 < bayesNorm (L_ai obs).evidence (predictiveBelief P_lat bPrev))
    (uRef : U) (tau : ℝ) (eta : Η) :
    IsProbDist
      (governanceDecisionEpoch P V L_ai P_lat loss bPrev obs uRef tau eta).posteriorBelief := by
  rw [governanceDecisionEpoch_def]
  simp only [epochGovernanceState_belief]
  exact isProbDist_bayesFilterStep hP hq hbPrev hpos

/-- Nonnegativity of the stored Belief-at-Risk diagnostic `BaR_t` in Step 5 of Algorithm 1. -/
theorem governanceDecisionEpoch_bar_nonneg {O X G U Η : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace U] [MeasurableSpace Η] [Fintype G] [LinearOrder G] [Nonempty G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] (hK : 2 ≤ Fintype.card X)
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ)
    {L_ai : O → AIOutput X U} {P_lat : Matrix X X ℝ} (hP : P_lat ∈ Matrix.rowStochastic ℝ X)
    {loss : X → ℝ} (hloss : ∀ i, 0 ≤ loss i) {bPrev : X → ℝ} (hbPrev : IsProbDist bPrev)
    {obs : O} (hq : ∀ i, 0 ≤ (L_ai obs).evidence i)
    (hpos : 0 < bayesNorm (L_ai obs).evidence (predictiveBelief P_lat bPrev))
    (hsupp : ∀ i, bPrev i = 0 → bayesFilterStep P_lat (L_ai obs).evidence bPrev i = 0)
    (uRef : U) (tau : ℝ) (eta : Η) :
    0 ≤ (governanceDecisionEpoch P V L_ai P_lat loss bPrev obs uRef tau eta).bar := by
  rw [governanceDecisionEpoch_def]
  simp only [epochGovernanceState_bar]
  exact beliefAtRisk_nonneg hK (isProbDist_bayesFilterStep hP hq hbPrev hpos) hbPrev hsupp hloss

/-- Convex admissibility of Step 9 of Algorithm 1: when both `(L_ai obs).recommendation` and `uRef`
belong to `P.admissible`, the executed recommendation `u_t^{Exec}` belongs to `P.admissible`. -/
theorem governanceDecisionEpoch_executedRec_mem_admissible {O X G U Η : Type*} [Fintype X]
    [MeasurableSpace U] [MeasurableSpace Η] [Fintype G] [LinearOrder G] [Nonempty G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ)
    {L_ai : O → AIOutput X U} (P_lat : Matrix X X ℝ) (loss : X → ℝ) (bPrev : X → ℝ) {obs : O}
    {uRef : U} (huAI : (L_ai obs).recommendation ∈ P.admissible) (huRef : uRef ∈ P.admissible)
    (tau : ℝ) (eta : Η) :
    (governanceDecisionEpoch P V L_ai P_lat loss bPrev obs uRef tau eta).executedRec ∈
      P.admissible := by
  rw [governanceDecisionEpoch_def]
  simp only [epochGovernanceState_uAI, epochGovernanceState_uRef]
  exact P.executedRecommendation_mem_admissible huAI huRef _

/-- Bellman optimality of Step 8 of Algorithm 1: the selected action `g_t` maximizes the Bellman
action-value objective at `epochGovernanceState` (and equals `optimalGovernancePolicy P s_t^G` when
`V = governanceValueStar P`). -/
theorem governanceDecisionEpoch_selectedAction_mem_optimalActions {O X G U Η : Type*} [Fintype X]
    [MeasurableSpace U] [MeasurableSpace Η] [Fintype G] [LinearOrder G] [Nonempty G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ)
    (L_ai : O → AIOutput X U) (P_lat : Matrix X X ℝ) (loss : X → ℝ)
    (bPrev : X → ℝ) (obs : O) (uRef : U) (tau : ℝ) (eta : Η) :
    (governanceDecisionEpoch P V L_ai P_lat loss bPrev obs uRef tau eta).selectedAction ∈
      governanceOptimalActions P V
        (epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta) :=
  greedyGovernanceAction_mem_optimalActions P V _

/-- Joint decision-epoch invariants of Algorithm 1 (`appendix/c_computational_algorithm.tex:3-18`):
each epoch preserves discrete probability distributions (`IsProbDist`), maintains convex
admissibility (`u_t^{Exec} ∈ P.admissible`), selects a Bellman-optimal governance action `g_t`, and
attains the Bellman operator value `(𝒯 V)(s_t^G)`. -/
theorem governanceDecisionEpoch_invariants {O X G U Η : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace U] [MeasurableSpace Η] [Fintype G] [LinearOrder G] [Nonempty G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ)
    {L_ai : O → AIOutput X U} {P_lat : Matrix X X ℝ} (hP : P_lat ∈ Matrix.rowStochastic ℝ X)
    (loss : X → ℝ) {bPrev : X → ℝ} (hbPrev : IsProbDist bPrev) {obs : O}
    (hq : ∀ i, 0 ≤ (L_ai obs).evidence i)
    (hpos : 0 < bayesNorm (L_ai obs).evidence (predictiveBelief P_lat bPrev))
    {uRef : U} (huAI : (L_ai obs).recommendation ∈ P.admissible) (huRef : uRef ∈ P.admissible)
    (tau : ℝ) (eta : Η) :
    let step := governanceDecisionEpoch P V L_ai P_lat loss bPrev obs uRef tau eta
    let sG := epochGovernanceState L_ai P_lat loss bPrev obs uRef tau eta
    IsProbDist step.posteriorBelief ∧
      step.executedRec ∈ P.admissible ∧
      step.selectedAction ∈ governanceOptimalActions P V sG ∧
      governanceActionVal P V step.selectedAction sG = governanceBellmanOp P V sG :=
  ⟨isProbDist_governanceDecisionEpoch_posteriorBelief P V hP loss hbPrev hq hpos uRef tau eta,
    governanceDecisionEpoch_executedRec_mem_admissible P V P_lat loss bPrev huAI huRef tau eta,
    governanceDecisionEpoch_selectedAction_mem_optimalActions P V L_ai P_lat loss bPrev obs uRef
      tau eta,
    governanceActionVal_greedyGovernanceAction P V _⟩

end ComputationalAlgorithm

end Papers.arxiv_2606_29406

end
