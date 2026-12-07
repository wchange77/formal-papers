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

public import Papers.arxiv_2606_29406.BayesianSufficiency
public import Papers.arxiv_2606_29406.BellmanExistence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparative Statics, Confidence Robustness, Appetite Calibration, and Joint POMDP Witness

Formalization of Theorems 3, 4, and 5, governance appetite
calibration, supplementary comparative-statics and
reported-confidence arguments (`appendix/a_proofs.tex:17-19` and `27-29`), and a joint
non-degenerate Bayesian governance POMDP instantiation from Matthew Francis Dixon, *"Adaptive AI
Delegation under Uncertainty: A Bayesian Governance Policy for Sequential Decision Authority"*
(`arXiv:2606.29406v1`).

## Main declarations

- `Papers.arxiv_2606_29406.barPenaltyDiff_eq`,
  `Papers.arxiv_2606_29406.hasDecreasingDifferencesOn_barPenalty`,
  `Papers.arxiv_2606_29406.hasDecreasingDifferencesOn_governanceUtility_withBaR`,
  `Papers.arxiv_2606_29406.bar_monotonicity`,
  `Papers.arxiv_2606_29406.bar_monotonicity_optimalGovernancePolicy`,
  `bar_monotonicity_of_direct_penalty`: Theorem 3 establishing antitonicity of the optimal
  governance action and
  delegation-weight correspondences in Veinott's strong set order as Belief-at-Risk increases.
- `Papers.arxiv_2606_29406.governanceUtility_withConfidence_eq`,
  `Papers.arxiv_2606_29406.integral_inducedGovernanceKernel_withConfidence_eq`,
  `Papers.arxiv_2606_29406.reported_confidence_robustness_of_integral_eq`,
  `Papers.arxiv_2606_29406.reported_confidence_robustness`,
  `reported_confidence_robustness_star`: Theorem 4 establishing invariance of action values,
  optimal action
  correspondences, optimal delegation-weight correspondences, and greedy stationary policies under
  confidence-only perturbations.
- `Papers.arxiv_2606_29406.GovernanceState.withEvidence`,
  `Papers.arxiv_2606_29406.governanceUtility_crossDiff_indep_of_intCost`,
  `Papers.arxiv_2606_29406.adaptive_delegation_bellman`,
  `Papers.arxiv_2606_29406.adaptive_delegation_of_hasIncreasingDifferencesOn`,
  `adaptive_delegation_under_improving_evidence`: Theorem 5 establishing upward monotonicity of
  optimal governance
  actions and delegation weights under improving Bayesian evidence with shared intervention costs
  and fixed reported confidence.
- `Papers.arxiv_2606_29406.GovernanceAppetite.withLambdaBaR`,
  `Papers.arxiv_2606_29406.hasDecreasingDifferencesOn_governanceUtility_lambdaBaR`,
  `Papers.arxiv_2606_29406.appetite_calibration_lambdaBaR_monotonicity`,
  `appetite_calibration_lambdaBaR_optimalGovernancePolicy`: Section 9 comparative statics in the
  Belief-at-Risk penalty `λ_{BaR}`.
- `Papers.arxiv_2606_29406.exists_nondegenerate_adaptive_governance_pomdp`: joint intended-domain
  Bayesian governance POMDP (`X = Fin 2`, `G = Fin 3`, `U = ℝ`, `𝒰 = [-1, 1]`, `γ = 1/2`)
  satisfying `GovernancePrimitives` with strictly positive appetite multipliers and witnessing
  strict multi-step Belief-at-Risk monotonicity, reported-confidence invariance, and strict
  adaptive delegation at the infinite-horizon Bellman fixed point `governanceValueStar`.

## Source correspondence

- `sections/08_structural_properties.tex:56-65` and
  `appendix/a_proofs.tex:17-19`: `barPenaltyDiff_eq`, `hasDecreasingDifferencesOn_barPenalty`,
  `hasDecreasingDifferencesOn_governanceUtility_withBaR`, `bar_monotonicity`,
  `bar_monotonicity_optimalGovernancePolicy`, `bar_monotonicity_of_direct_penalty`.
- `sections/08_structural_properties.tex:68-74` and
  `appendix/a_proofs.tex:27-29`: `governanceUtility_withConfidence_eq`,
  `integral_inducedGovernanceKernel_withConfidence_eq`,
  `reported_confidence_robustness_of_integral_eq`, `reported_confidence_robustness`,
  `reported_confidence_robustness_star`.
- `sections/08_structural_properties.tex:76-82`:
  `GovernanceState.withEvidence`, `governanceUtility_crossDiff_indep_of_intCost`,
  `adaptive_delegation_bellman`, `adaptive_delegation_of_hasIncreasingDifferencesOn`,
  `adaptive_delegation_under_improving_evidence`.
- `sections/09_parameterization.tex:1-9`:
  `GovernanceAppetite.withLambdaBaR`, `hasDecreasingDifferencesOn_governanceUtility_lambdaBaR`,
  `appetite_calibration_lambdaBaR_monotonicity`,
  `appetite_calibration_lambdaBaR_optimalGovernancePolicy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29406

open MeasureTheory PaperLib.Optimization.ComparativeStatics ProbabilityTheory
open scoped BigOperators

/-! ### 1. Belief-at-Risk Monotonicity -/

section BeliefAtRiskMonotonicity

/-- Direct Belief-at-Risk penalty difference between two governance actions `g₁` and `g₂`
(`sections/08_structural_properties.tex:62-64`):
`(-λ_{BaR} α(g₂) BaR) - (-λ_{BaR} α(g₁) BaR) = -λ_{BaR} (α(g₂) - α(g₁)) BaR`. -/
theorem barPenaltyDiff_eq {G : Type*} (lambdaBaR : ℝ) (α : G → ℝ) (g₁ g₂ : G) (bar : ℝ) :
    (-lambdaBaR * α g₂ * bar) - (-lambdaBaR * α g₁ * bar) =
      -lambdaBaR * (α g₂ - α g₁) * bar := by
  ring

/-- When `0 ≤ lambdaBaR` and `α : G → ℝ` is monotone, the direct Belief-at-Risk penalty
`(g, bar) ↦ -lambdaBaR * α g * bar` has decreasing differences on any action/parameter sets
`A × B₀` (`sections/08_structural_properties.tex:61-65`). -/
theorem hasDecreasingDifferencesOn_barPenalty {G : Type*} [Preorder G] {lambdaBaR : ℝ}
    (hlam : 0 ≤ lambdaBaR) {α : G → ℝ} (hα : Monotone α) (A : Set G) (B₀ : Set ℝ) :
    HasDecreasingDifferencesOn (fun g bar ↦ -lambdaBaR * α g * bar) A B₀ := by
  intro g₁ _ g₂ _ bar₁ _ bar₂ _ hg hbar
  have hdiff : 0 ≤ lambdaBaR * (α g₂ - α g₁) * (bar₂ - bar₁) :=
    mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr (hα hg))) (sub_nonneg.mpr hbar)
  linarith

/-- One-period `governanceUtility` has decreasing differences in `(g, BaR)` on `Set.univ × B₀`
whenever `0 ≤ app.lambdaBaR`, `α` is monotone, and expected return and operational risk do not
depend on `BaR` across `B₀`. -/
theorem hasDecreasingDifferencesOn_governanceUtility_withBaR {G X U Η : Type*} [Preorder G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] {app : GovernanceAppetite}
    (hlam : 0 ≤ app.lambdaBaR) {α : G → ℝ} (hα : Monotone α)
    {expectedReturn opRisk : GovernanceState X U Η → U → ℝ} (intCost : G → ℝ)
    (s : GovernanceState X U Η) {B₀ : Set ℝ}
    (hret : ∀ bar ∈ B₀, ∀ u, expectedReturn (s.withBaR bar) u = expectedReturn s u)
    (hrisk : ∀ bar ∈ B₀, ∀ u, opRisk (s.withBaR bar) u = opRisk s u) :
    HasDecreasingDifferencesOn
      (fun g bar ↦ governanceUtility app α expectedReturn opRisk intCost (s.withBaR bar) g)
      Set.univ B₀ := by
  intro g₁ _ g₂ _ bar₁ hbar₁ bar₂ hbar₂ hg hbar
  simp only [governanceUtility_def, GovernanceState.withBaR_uAI, GovernanceState.withBaR_uRef,
    GovernanceState.withBaR_bar, hret bar₁ hbar₁, hret bar₂ hbar₂,
    hrisk bar₁ hbar₁, hrisk bar₂ hbar₂]
  have hpen := hasDecreasingDifferencesOn_barPenalty hlam hα Set.univ B₀
    (Set.mem_univ g₁) (Set.mem_univ g₂) hbar₁ hbar₂ hg hbar
  linarith

/-- **Theorem 3 (Belief-at-Risk monotonicity)**
(`sections/08_structural_properties.tex:56-65` and `appendix/a_proofs.tex:17-19`):
fix all governance state components except `BaR` via `s.withBaR` and suppose the Bellman objective
`(g, bar) ↦ governanceActionVal P V g (s.withBaR bar)` has decreasing differences on
`Set.univ × B₀`. Then for all `bar₁, bar₂ ∈ B₀` with `bar₁ ≤ bar₂`:
1. the optimal governance action correspondence shifts weakly downward in Veinott's strong set
   order: `StrongSetLE (governanceOptimalActions P V (s.withBaR bar₂))
   (governanceOptimalActions P V (s.withBaR bar₁))`,
2. the optimal delegation-weight correspondence shifts weakly downward in Veinott's strong set
   order: `StrongSetLE (governanceOptimalWeights P V (s.withBaR bar₂))
   (governanceOptimalWeights P V (s.withBaR bar₁))`, and
3. both the conservative greedy selector (`greedyGovernanceAction`, i.e. `min'`) and the largest
   optimal action (`max'`), together with their delegated authority weights, are nonincreasing in
   `BaR`. -/
theorem bar_monotonicity {G X U Η : Type*} [Fintype G] [LinearOrder G] [Nonempty G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [MeasurableSpace Η]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ) (s : GovernanceState X U Η) {B₀ : Set ℝ}
    (hdec : HasDecreasingDifferencesOn
      (fun g bar ↦ governanceActionVal P V g (s.withBaR bar)) Set.univ B₀)
    {bar₁ bar₂ : ℝ} (hbar₁ : bar₁ ∈ B₀) (hbar₂ : bar₂ ∈ B₀) (hle : bar₁ ≤ bar₂) :
    StrongSetLE
        (governanceOptimalActions P V (s.withBaR bar₂) : Set G)
        (governanceOptimalActions P V (s.withBaR bar₁) : Set G) ∧
      StrongSetLE
        (governanceOptimalWeights P V (s.withBaR bar₂) : Set ℝ)
        (governanceOptimalWeights P V (s.withBaR bar₁) : Set ℝ) ∧
      greedyGovernanceAction P V (s.withBaR bar₂) ≤
        greedyGovernanceAction P V (s.withBaR bar₁) ∧
      P.alpha (greedyGovernanceAction P V (s.withBaR bar₂)) ≤
        P.alpha (greedyGovernanceAction P V (s.withBaR bar₁)) ∧
      (governanceOptimalActions P V (s.withBaR bar₂)).max'
          (governanceOptimalActions_nonempty P V (s.withBaR bar₂)) ≤
        (governanceOptimalActions P V (s.withBaR bar₁)).max'
          (governanceOptimalActions_nonempty P V (s.withBaR bar₁)) := by
  have hact : StrongSetLE
      (governanceOptimalActions P V (s.withBaR bar₂) : Set G)
      (governanceOptimalActions P V (s.withBaR bar₁) : Set G) := by
    rw [governanceOptimalActions_def, governanceOptimalActions_def, coe_optimalActionFinset,
      coe_optimalActionFinset]
    exact strongSetLE_argmaxSet_of_hasDecreasingDifferencesOn hdec hbar₁ hbar₂ hle
  have hwt : StrongSetLE
      (governanceOptimalWeights P V (s.withBaR bar₂) : Set ℝ)
      (governanceOptimalWeights P V (s.withBaR bar₁) : Set ℝ) := by
    rw [coe_governanceOptimalWeights_eq_image, coe_governanceOptimalWeights_eq_image]
    exact hact.image_of_monotone P.alpha_mono
  have hgreedy : greedyGovernanceAction P V (s.withBaR bar₂) ≤
      greedyGovernanceAction P V (s.withBaR bar₁) := by
    rw [greedyGovernanceAction_eq_min', greedyGovernanceAction_eq_min']
    exact hact.min'_le _ _
  refine ⟨hact, hwt, hgreedy, P.alpha_mono hgreedy, hact.max'_le _ _⟩

/-- Specialization of `bar_monotonicity` to the infinite-horizon optimal value function
`governanceValueStar P` and optimal stationary policy `optimalGovernancePolicy P`. -/
theorem bar_monotonicity_optimalGovernancePolicy {G X U Η : Type*} [Fintype G] [LinearOrder G]
    [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    [MeasurableSpace Η] (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (s : GovernanceState X U Η) {B₀ : Set ℝ}
    (hdec : HasDecreasingDifferencesOn
      (fun g bar ↦ governanceActionVal P (governanceValueStar P) g (s.withBaR bar)) Set.univ B₀)
    {bar₁ bar₂ : ℝ} (hbar₁ : bar₁ ∈ B₀) (hbar₂ : bar₂ ∈ B₀) (hle : bar₁ ≤ bar₂) :
    StrongSetLE
        (governanceOptimalActions P (governanceValueStar P) (s.withBaR bar₂) : Set G)
        (governanceOptimalActions P (governanceValueStar P) (s.withBaR bar₁) : Set G) ∧
      StrongSetLE
        (governanceOptimalWeights P (governanceValueStar P) (s.withBaR bar₂) : Set ℝ)
        (governanceOptimalWeights P (governanceValueStar P) (s.withBaR bar₁) : Set ℝ) ∧
      optimalGovernancePolicy P (s.withBaR bar₂) ≤
        optimalGovernancePolicy P (s.withBaR bar₁) ∧
      P.alpha (optimalGovernancePolicy P (s.withBaR bar₂)) ≤
        P.alpha (optimalGovernancePolicy P (s.withBaR bar₁)) := by
  obtain ⟨hact, hwt, hgreedy, halpha, _⟩ :=
    bar_monotonicity P (governanceValueStar P) s hdec hbar₁ hbar₂ hle
  rw [optimalGovernancePolicy_def]
  exact ⟨hact, hwt, hgreedy, halpha⟩

/-- Second clause of **Theorem 3** (`sections/08_structural_properties.tex:58-65`): if the non-BaR
component `P.rG g (s.withBaR bar) + lambdaBaR * P.alpha g * bar` of one-period governance utility
is independent of `bar ∈ B₀`, and the discounted continuation term does not introduce offsetting
increasing differences larger than `lambdaBaR (α(g₂) - α(g₁))(bar₂ - bar₁)` (with `0 ≤ lambdaBaR`
ensuring the bound is nonnegative whenever continuation differences are nonpositive), then the
Bellman objective has decreasing differences on `Set.univ × B₀` and optimal delegation is
nonincreasing in `BaR`. -/
theorem bar_monotonicity_of_direct_penalty {G X U Η : Type*} [Fintype G] [LinearOrder G]
    [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    [MeasurableSpace Η] (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ) (s : GovernanceState X U Η) {B₀ : Set ℝ}
    (lambdaBaR : ℝ)
    (hrG_decomp : ∀ g : G, ∀ bar₁ ∈ B₀, ∀ bar₂ ∈ B₀,
      P.rG g (s.withBaR bar₁) + lambdaBaR * P.alpha g * bar₁ =
        P.rG g (s.withBaR bar₂) + lambdaBaR * P.alpha g * bar₂)
    (hcont : ∀ g₁ g₂ : G, g₁ < g₂ → ∀ bar₁ ∈ B₀, ∀ bar₂ ∈ B₀, bar₁ < bar₂ →
      P.gamma *
          ((∫ s', V s' ∂(P.Q g₂ (s.withBaR bar₂)) - ∫ s', V s' ∂(P.Q g₁ (s.withBaR bar₂))) -
            (∫ s', V s' ∂(P.Q g₂ (s.withBaR bar₁)) - ∫ s', V s' ∂(P.Q g₁ (s.withBaR bar₁)))) ≤
        lambdaBaR * (P.alpha g₂ - P.alpha g₁) * (bar₂ - bar₁))
    {bar₁ bar₂ : ℝ} (hbar₁ : bar₁ ∈ B₀) (hbar₂ : bar₂ ∈ B₀) (hle : bar₁ ≤ bar₂) :
    StrongSetLE
        (governanceOptimalActions P V (s.withBaR bar₂) : Set G)
        (governanceOptimalActions P V (s.withBaR bar₁) : Set G) ∧
      StrongSetLE
        (governanceOptimalWeights P V (s.withBaR bar₂) : Set ℝ)
        (governanceOptimalWeights P V (s.withBaR bar₁) : Set ℝ) ∧
      greedyGovernanceAction P V (s.withBaR bar₂) ≤
        greedyGovernanceAction P V (s.withBaR bar₁) ∧
      P.alpha (greedyGovernanceAction P V (s.withBaR bar₂)) ≤
        P.alpha (greedyGovernanceAction P V (s.withBaR bar₁)) := by
  have hdec : HasDecreasingDifferencesOn
      (fun g bar ↦ governanceActionVal P V g (s.withBaR bar)) Set.univ B₀ := by
    intro g₁ _ g₂ _ bar₁' hb₁ bar₂' hb₂ hg hbar
    rcases eq_or_lt_of_le hg with rfl | hglt
    · linarith
    rcases eq_or_lt_of_le hbar with rfl | hblt
    · linarith
    have h₁ := hrG_decomp g₁ bar₁' hb₁ bar₂' hb₂
    have h₂ := hrG_decomp g₂ bar₁' hb₁ bar₂' hb₂
    have hc := hcont g₁ g₂ hglt bar₁' hb₁ bar₂' hb₂ hblt
    simp only [governanceActionVal_apply]
    linarith
  obtain ⟨hact, hwt, hgreedy, halpha, _⟩ := bar_monotonicity P V s hdec hbar₁ hbar₂ hle
  exact ⟨hact, hwt, hgreedy, halpha⟩

end BeliefAtRiskMonotonicity

/-! ### 2. Reported-Confidence Robustness -/

section ReportedConfidenceRobustness

/-- Confidence-only perturbations leave `governanceUtility` invariant whenever expected return and
operational risk do not depend on `s.confidence` (`sections/08_structural_properties.tex:72-73`). -/
theorem governanceUtility_withConfidence_eq {G X U Η : Type*} [SeminormedAddCommGroup U]
    [NormedSpace ℝ U] (app : GovernanceAppetite) (α : G → ℝ)
    {expectedReturn opRisk : GovernanceState X U Η → U → ℝ} (intCost : G → ℝ)
    (s : GovernanceState X U Η) (c' : ℝ)
    (hret : ∀ u, expectedReturn (s.withConfidence c') u = expectedReturn s u)
    (hrisk : ∀ u, opRisk (s.withConfidence c') u = opRisk s u) (g : G) :
    governanceUtility app α expectedReturn opRisk intCost (s.withConfidence c') g =
      governanceUtility app α expectedReturn opRisk intCost s g := by
  simp [governanceUtility_def, hret, hrisk]

/-- Under `inducedGovernanceKernel`, if `IsProbDist s.belief` and neither the observation kernel
`κ_obs` nor the recursive state update `Φ` depends on `s.confidence`, then bounded Borel
continuation expectations under `inducedGovernanceKernel` are invariant to `s.withConfidence c'`. -/
theorem integral_inducedGovernanceKernel_withConfidence_eq {G X U Η W : Type*} [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] [MeasurableSpace W]
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (κ_obs : G → Kernel (X × GovernanceState X U Η) W) [∀ g, IsMarkovKernel (κ_obs g)]
    {Φ : G → GovernanceState X U Η → W → GovernanceState X U Η} {g : G}
    (hΦg : Measurable (Function.uncurry (Φ g)))
    {s : GovernanceState X U Η} (hb : IsProbDist s.belief) (c' : ℝ)
    (hκ : ∀ j : X, κ_obs g (j, s.withConfidence c') = κ_obs g (j, s))
    (hΦ_conf : ∀ w : W, Φ g (s.withConfidence c') w = Φ g s w)
    (f : BoundedBorelMap (GovernanceState X U Η) ℝ) :
    ∫ s', f s' ∂(inducedGovernanceKernel P κ_obs Φ g (s.withConfidence c')) =
      ∫ s', f s' ∂(inducedGovernanceKernel P κ_obs Φ g s) := by
  have hb' : IsProbDist (s.withConfidence c').belief := by simpa using hb
  rw [integral_inducedGovernanceKernel hP κ_obs hΦg hb' f,
    integral_inducedGovernanceKernel hP κ_obs hΦg hb f]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hκ j, hΦ_conf]

/-- General expectation-invariance form of **Theorem 4**:
whenever `P.rG g` and the continuation integral `∫ s', V s' ∂(P.Q g ·)` are unchanged under
`s.withConfidence c'` for every action `g`, all action values, Bellman values, optimal action and
delegation-weight correspondences, and greedy governance choices are unchanged. -/
theorem reported_confidence_robustness_of_integral_eq {G X U Η : Type*} [Fintype G]
    [LinearOrder G] [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace U] [MeasurableSpace Η]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ) (s : GovernanceState X U Η) (c' : ℝ)
    (hrG : ∀ g : G, P.rG g (s.withConfidence c') = P.rG g s)
    (hQ_int : ∀ g : G,
      ∫ s', V s' ∂(P.Q g (s.withConfidence c')) = ∫ s', V s' ∂(P.Q g s)) :
    (∀ g : G, governanceActionVal P V g (s.withConfidence c') = governanceActionVal P V g s) ∧
      governanceBellmanOp P V (s.withConfidence c') = governanceBellmanOp P V s ∧
      governanceOptimalActions P V (s.withConfidence c') = governanceOptimalActions P V s ∧
      governanceOptimalWeights P V (s.withConfidence c') = governanceOptimalWeights P V s ∧
      greedyGovernanceAction P V (s.withConfidence c') = greedyGovernanceAction P V s := by
  have hact : ∀ g : G,
      governanceActionVal P V g (s.withConfidence c') = governanceActionVal P V g s := fun g ↦ by
    simp [governanceActionVal_apply, hrG g, hQ_int g]
  have hfun : (fun g ↦ governanceActionVal P V g (s.withConfidence c')) =
      (fun g ↦ governanceActionVal P V g s) := funext hact
  have hbell : governanceBellmanOp P V (s.withConfidence c') = governanceBellmanOp P V s := by
    rw [governanceBellmanOp_apply_eq_sup'_actionVal, governanceBellmanOp_apply_eq_sup'_actionVal,
      hfun]
  have hoptA : governanceOptimalActions P V (s.withConfidence c') =
      governanceOptimalActions P V s := by
    rw [governanceOptimalActions_def, governanceOptimalActions_def, hfun]
  have hoptW : governanceOptimalWeights P V (s.withConfidence c') =
      governanceOptimalWeights P V s := by
    rw [governanceOptimalWeights_def, governanceOptimalWeights_def, hfun]
  have hgreedy : greedyGovernanceAction P V (s.withConfidence c') =
      greedyGovernanceAction P V s := by
    rw [greedyGovernanceAction_eq_min', greedyGovernanceAction_eq_min']
    congr 1
  exact ⟨hact, hbell, hoptA, hoptW, hgreedy⟩

/-- **Theorem 4 (Reported-confidence robustness)**
(`sections/08_structural_properties.tex:68-73` and `appendix/a_proofs.tex:27-29`):
suppose a confidence-only perturbation `s.withConfidence c'` leaves `P.rG g` and `P.Q g` unchanged
at `s` for every governance action `g : G`. Then for every bounded Borel continuation value `V`:
1. every action's Bellman evaluation `governanceActionVal P V g` is unchanged,
2. the optimal Bellman value `governanceBellmanOp P V` is unchanged,
3. the optimal governance action correspondence `governanceOptimalActions P V` is unchanged,
4. the set of optimal delegation weights `governanceOptimalWeights P V` is unchanged, and
5. the greedy governance selector `greedyGovernanceAction P V` is unchanged. -/
theorem reported_confidence_robustness {G X U Η : Type*} [Fintype G] [LinearOrder G] [Nonempty G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [MeasurableSpace Η]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ) (s : GovernanceState X U Η) (c' : ℝ)
    (hrG : ∀ g : G, P.rG g (s.withConfidence c') = P.rG g s)
    (hQ : ∀ g : G, P.Q g (s.withConfidence c') = P.Q g s) :
    (∀ g : G, governanceActionVal P V g (s.withConfidence c') = governanceActionVal P V g s) ∧
      governanceBellmanOp P V (s.withConfidence c') = governanceBellmanOp P V s ∧
      governanceOptimalActions P V (s.withConfidence c') = governanceOptimalActions P V s ∧
      governanceOptimalWeights P V (s.withConfidence c') = governanceOptimalWeights P V s ∧
      greedyGovernanceAction P V (s.withConfidence c') = greedyGovernanceAction P V s :=
  reported_confidence_robustness_of_integral_eq P V s c' hrG fun g ↦ by rw [hQ g]

/-- Specialization of `reported_confidence_robustness_of_integral_eq` to the infinite-horizon
optimal governance value function `governanceValueStar P` and optimal stationary policy
`optimalGovernancePolicy P`. -/
theorem reported_confidence_robustness_star {G X U Η : Type*} [Fintype G] [LinearOrder G]
    [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    [MeasurableSpace Η] (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (s : GovernanceState X U Η) (c' : ℝ)
    (hrG : ∀ g : G, P.rG g (s.withConfidence c') = P.rG g s)
    (hQ_int : ∀ g : G,
      ∫ s', governanceValueStar P s' ∂(P.Q g (s.withConfidence c')) =
        ∫ s', governanceValueStar P s' ∂(P.Q g s)) :
    governanceValueStar P (s.withConfidence c') = governanceValueStar P s ∧
      governanceOptimalActions P (governanceValueStar P) (s.withConfidence c') =
        governanceOptimalActions P (governanceValueStar P) s ∧
      governanceOptimalWeights P (governanceValueStar P) (s.withConfidence c') =
        governanceOptimalWeights P (governanceValueStar P) s ∧
      optimalGovernancePolicy P (s.withConfidence c') = optimalGovernancePolicy P s := by
  obtain ⟨_, hbell, hoptA, hoptW, hgreedy⟩ :=
    reported_confidence_robustness_of_integral_eq P (governanceValueStar P) s c' hrG hQ_int
  have hvstar : governanceValueStar P (s.withConfidence c') = governanceValueStar P s := by
    rw [← DFunLike.congr_fun (governanceBellmanOp_governanceValueStar P) (s.withConfidence c'),
      hbell, DFunLike.congr_fun (governanceBellmanOp_governanceValueStar P) s]
  rw [optimalGovernancePolicy_def]
  exact ⟨hvstar, hoptA, hoptW, hgreedy⟩

end ReportedConfidenceRobustness

/-! ### 3. Adaptive Delegation under Improving Evidence -/

section AdaptiveDelegation

/-- Evidence-environment update of a `GovernanceState` modifying posterior beliefs, AI
recommendation, Belief-at-Risk, reliability, and auxiliary diagnostics while holding reported
confidence `c_t` and reference recommendation `u_t^{Ref}` fixed
(`sections/08_structural_properties.tex:76-79`). -/
def GovernanceState.withEvidence {X U Η : Type*} (s : GovernanceState X U Η)
    (belief' : X → ℝ) (uAI' : U) (bar' reliability' : ℝ) (eta' : Η) : GovernanceState X U Η :=
  { s with
    belief := belief'
    uAI := uAI'
    bar := bar'
    reliability := reliability'
    eta := eta' }

@[simp]
lemma GovernanceState.withEvidence_confidence {X U Η : Type*} (s : GovernanceState X U Η)
    (belief' : X → ℝ) (uAI' : U) (bar' reliability' : ℝ) (eta' : Η) :
    (s.withEvidence belief' uAI' bar' reliability' eta').confidence = s.confidence := by
  rfl

@[simp]
lemma GovernanceState.withEvidence_uRef {X U Η : Type*} (s : GovernanceState X U Η)
    (belief' : X → ℝ) (uAI' : U) (bar' reliability' : ℝ) (eta' : Η) :
    (s.withEvidence belief' uAI' bar' reliability' eta').uRef = s.uRef := by
  rfl

/-- Shared governance intervention costs `intCost : G → ℝ` cancel identically in the cross
difference of `governanceUtility` between any two states `s₀` and `s₁`
(`sections/08_structural_properties.tex:77-79`). -/
theorem governanceUtility_crossDiff_indep_of_intCost {G X U Η : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] (app : GovernanceAppetite) (α : G → ℝ)
    (expectedReturn opRisk : GovernanceState X U Η → U → ℝ) (intCost₁ intCost₂ : G → ℝ)
    (s₀ s₁ : GovernanceState X U Η) (g₁ g₂ : G) :
    (governanceUtility app α expectedReturn opRisk intCost₁ s₁ g₂ -
        governanceUtility app α expectedReturn opRisk intCost₁ s₁ g₁) -
      (governanceUtility app α expectedReturn opRisk intCost₁ s₀ g₂ -
        governanceUtility app α expectedReturn opRisk intCost₁ s₀ g₁) =
    (governanceUtility app α expectedReturn opRisk intCost₂ s₁ g₂ -
        governanceUtility app α expectedReturn opRisk intCost₂ s₁ g₁) -
      (governanceUtility app α expectedReturn opRisk intCost₂ s₀ g₂ -
        governanceUtility app α expectedReturn opRisk intCost₂ s₀ g₁) := by
  simp only [governanceUtility_def]
  ring

/-- **Theorem 5 (Adaptive delegation under improving evidence — Bellman form)**
(`sections/08_structural_properties.tex:76-81`):
if moving from state `s₀` to state `s₁` weakly increases the incremental Bellman value
`Q_e(g₂) - Q_e(g₁)` of higher-delegation actions relative to lower-delegation actions (`g₁ ≤ g₂`),
then:
1. the optimal governance action correspondence under `s₁` dominates that under `s₀` in Veinott's
   strong set order,
2. the optimal delegation-weight correspondence under `s₁` dominates that under `s₀` in Veinott's
   strong set order, and
3. both the conservative greedy selector (`min'`) and largest optimal action (`max'`), together
   with their delegation weights, increase weakly from `s₀` to `s₁`. -/
theorem adaptive_delegation_bellman {S G U : Type*} [MeasurableSpace S] [Fintype G]
    [LinearOrder G] [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ) {s₀ s₁ : S}
    (hinc : ∀ g₁ g₂ : G, g₁ ≤ g₂ →
      governanceActionVal P V g₂ s₀ - governanceActionVal P V g₁ s₀ ≤
        governanceActionVal P V g₂ s₁ - governanceActionVal P V g₁ s₁) :
    StrongSetLE
        (governanceOptimalActions P V s₀ : Set G)
        (governanceOptimalActions P V s₁ : Set G) ∧
      StrongSetLE
        (governanceOptimalWeights P V s₀ : Set ℝ)
        (governanceOptimalWeights P V s₁ : Set ℝ) ∧
      greedyGovernanceAction P V s₀ ≤ greedyGovernanceAction P V s₁ ∧
      P.alpha (greedyGovernanceAction P V s₀) ≤ P.alpha (greedyGovernanceAction P V s₁) ∧
      (governanceOptimalActions P V s₀).max' (governanceOptimalActions_nonempty P V s₀) ≤
        (governanceOptimalActions P V s₁).max' (governanceOptimalActions_nonempty P V s₁) := by
  have hact : StrongSetLE
      (governanceOptimalActions P V s₀ : Set G)
      (governanceOptimalActions P V s₁ : Set G) := by
    rw [governanceOptimalActions_def, governanceOptimalActions_def, coe_optimalActionFinset,
      coe_optimalActionFinset]
    exact strongSetLE_argmaxSet_of_diff_le fun g₁ _ g₂ _ hle ↦ hinc g₁ g₂ hle
  have hwt : StrongSetLE
      (governanceOptimalWeights P V s₀ : Set ℝ)
      (governanceOptimalWeights P V s₁ : Set ℝ) := by
    rw [coe_governanceOptimalWeights_eq_image, coe_governanceOptimalWeights_eq_image]
    exact hact.image_of_monotone P.alpha_mono
  have hgreedy : greedyGovernanceAction P V s₀ ≤ greedyGovernanceAction P V s₁ := by
    rw [greedyGovernanceAction_eq_min', greedyGovernanceAction_eq_min']
    exact hact.min'_le _ _
  refine ⟨hact, hwt, hgreedy, P.alpha_mono hgreedy, hact.max'_le _ _⟩

/-- Parametric family form of **Theorem 5**: over any
partially ordered space `E` of evidence environments `env : E → S`, if
`(g, e) ↦ governanceActionVal P V g (env e)` satisfies `HasIncreasingDifferencesOn` on
`Set.univ × E₀`, then optimal governance actions, optimal delegation weights, and greedy selectors
are monotone in `e ∈ E₀`. -/
theorem adaptive_delegation_of_hasIncreasingDifferencesOn {E S G U : Type*} [PartialOrder E]
    [MeasurableSpace S] [Fintype G] [LinearOrder G] [Nonempty G] [SeminormedAddCommGroup U]
    [NormedSpace ℝ U] (P : GovernancePrimitives S G U) (V : BoundedBorelMap S ℝ)
    {env : E → S} {E₀ : Set E}
    (hinc : HasIncreasingDifferencesOn (fun g e ↦ governanceActionVal P V g (env e)) Set.univ E₀)
    {e₀ e₁ : E} (he₀ : e₀ ∈ E₀) (he₁ : e₁ ∈ E₀) (hle : e₀ ≤ e₁) :
    StrongSetLE
        (governanceOptimalActions P V (env e₀) : Set G)
        (governanceOptimalActions P V (env e₁) : Set G) ∧
      StrongSetLE
        (governanceOptimalWeights P V (env e₀) : Set ℝ)
        (governanceOptimalWeights P V (env e₁) : Set ℝ) ∧
      greedyGovernanceAction P V (env e₀) ≤ greedyGovernanceAction P V (env e₁) ∧
      P.alpha (greedyGovernanceAction P V (env e₀)) ≤
        P.alpha (greedyGovernanceAction P V (env e₁)) := by
  have hdiff : ∀ g₁ g₂ : G, g₁ ≤ g₂ →
      governanceActionVal P V g₂ (env e₀) - governanceActionVal P V g₁ (env e₀) ≤
        governanceActionVal P V g₂ (env e₁) - governanceActionVal P V g₁ (env e₁) := by
    intro g₁ g₂ hg
    have h := hinc (Set.mem_univ g₁) (Set.mem_univ g₂) he₀ he₁ hg hle
    linarith
  obtain ⟨hact, hwt, hgreedy, halpha, _⟩ := adaptive_delegation_bellman P V hdiff
  exact ⟨hact, hwt, hgreedy, halpha⟩

/-- Evidence-environment form of **Theorem 5** (`\label{thm:adaptive_delegation}`,
`sections/08_structural_properties.tex:76-82`): starting from baseline governance state `s₀` and
updating evidence via `s₁ = s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁` (preserving reported confidence
`s₁.confidence = s₀.confidence`) under shared intervention costs `intCost : G → ℝ`, if the
pre-intervention Bellman value (expected return minus operational risk, BaR penalty, and squared
reference deviation, plus discounted continuation) has nondecreasing action increments from `s₀` to
`s₁`, then optimal governance actions and delegation weights shift weakly upward. -/
theorem adaptive_delegation_under_improving_evidence {G X U Η : Type*} [Fintype G]
    [LinearOrder G] [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace U] [MeasurableSpace Η]
    (P : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ)
    (app : GovernanceAppetite) (expectedReturn opRisk : GovernanceState X U Η → U → ℝ)
    (intCost : G → ℝ) (s₀ : GovernanceState X U Η)
    (b₁ : X → ℝ) (uAI₁ : U) (bar₁ rel₁ : ℝ) (eta₁ : Η)
    (hrG₀ : ∀ g : G,
      P.rG g s₀ = governanceUtility app P.alpha expectedReturn opRisk intCost s₀ g)
    (hrG₁ : ∀ g : G,
      P.rG g (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) =
        governanceUtility app P.alpha expectedReturn opRisk intCost
          (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) g)
    (hinc_net : ∀ g₁ g₂ : G, g₁ ≤ g₂ →
      (governanceUtility app P.alpha expectedReturn opRisk 0 s₀ g₂ +
          P.gamma * ∫ s', V s' ∂(P.Q g₂ s₀)) -
        (governanceUtility app P.alpha expectedReturn opRisk 0 s₀ g₁ +
          P.gamma * ∫ s', V s' ∂(P.Q g₁ s₀)) ≤
      (governanceUtility app P.alpha expectedReturn opRisk 0
          (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) g₂ +
          P.gamma * ∫ s', V s' ∂(P.Q g₂ (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁))) -
        (governanceUtility app P.alpha expectedReturn opRisk 0
          (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) g₁ +
          P.gamma * ∫ s', V s' ∂(P.Q g₁ (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁)))) :
    (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁).confidence = s₀.confidence ∧
      StrongSetLE
        (governanceOptimalActions P V s₀ : Set G)
        (governanceOptimalActions P V (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) : Set G) ∧
      StrongSetLE
        (governanceOptimalWeights P V s₀ : Set ℝ)
        (governanceOptimalWeights P V (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) : Set ℝ) ∧
      greedyGovernanceAction P V s₀ ≤
        greedyGovernanceAction P V (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) ∧
      P.alpha (greedyGovernanceAction P V s₀) ≤
        P.alpha (greedyGovernanceAction P V (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁)) := by
  have hbell : ∀ g₁ g₂ : G, g₁ ≤ g₂ →
      governanceActionVal P V g₂ s₀ - governanceActionVal P V g₁ s₀ ≤
        governanceActionVal P V g₂ (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) -
          governanceActionVal P V g₁ (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) := by
    intro g₁ g₂ hg
    have hnet := hinc_net g₁ g₂ hg
    have hcancel := governanceUtility_crossDiff_indep_of_intCost app P.alpha expectedReturn opRisk
      intCost 0 s₀ (s₀.withEvidence b₁ uAI₁ bar₁ rel₁ eta₁) g₁ g₂
    simp only [governanceActionVal_apply, hrG₀, hrG₁]
    linarith
  obtain ⟨hact, hwt, hgreedy, halpha, _⟩ := adaptive_delegation_bellman P V hbell
  exact ⟨rfl, hact, hwt, hgreedy, halpha⟩

end AdaptiveDelegation

/-! ### 4. Governance Appetite Calibration -/

section AppetiteCalibration

/-- Policy calibration update replacing the Belief-at-Risk penalty multiplier `λ_{BaR}` while
fixing `λ_{risk}`, `λ_{dev}`, and `λ_{int}` (`sections/09_parameterization.tex:6-7`). -/
def GovernanceAppetite.withLambdaBaR (app : GovernanceAppetite) (lambdaBaR' : ℝ) :
    GovernanceAppetite :=
  { app with lambdaBaR := lambdaBaR' }

@[simp] lemma GovernanceAppetite.withLambdaBaR_lambdaRisk (app : GovernanceAppetite) (lam' : ℝ) :
    (app.withLambdaBaR lam').lambdaRisk = app.lambdaRisk := by rfl
@[simp] lemma GovernanceAppetite.withLambdaBaR_lambdaBaR (app : GovernanceAppetite) (lam' : ℝ) :
    (app.withLambdaBaR lam').lambdaBaR = lam' := by rfl
@[simp] lemma GovernanceAppetite.withLambdaBaR_lambdaDev (app : GovernanceAppetite) (lam' : ℝ) :
    (app.withLambdaBaR lam').lambdaDev = app.lambdaDev := by rfl
@[simp] lemma GovernanceAppetite.withLambdaBaR_lambdaInt (app : GovernanceAppetite) (lam' : ℝ) :
    (app.withLambdaBaR lam').lambdaInt = app.lambdaInt := by rfl

/-- When `0 ≤ s.bar` and `α` is monotone, one-period `governanceUtility` has decreasing differences
in `(g, λ_{BaR})`: increasing the Belief-at-Risk appetite parameter `λ_{BaR}` raises the marginal
cost of higher delegation without changing the AI model, reference process, or Bayesian filter
(`sections/09_parameterization.tex:6`). -/
theorem hasDecreasingDifferencesOn_governanceUtility_lambdaBaR {G X U Η : Type*} [Preorder G]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] (app : GovernanceAppetite) {α : G → ℝ}
    (hα : Monotone α) (expectedReturn opRisk : GovernanceState X U Η → U → ℝ) (intCost : G → ℝ)
    {s : GovernanceState X U Η} (hbar : 0 ≤ s.bar) (L₀ : Set ℝ) :
    HasDecreasingDifferencesOn
      (fun g lam ↦
        governanceUtility (app.withLambdaBaR lam) α expectedReturn opRisk intCost s g)
      Set.univ L₀ := by
  intro g₁ _ g₂ _ lam₁ _ lam₂ _ hg hlam
  have hprod : 0 ≤ (lam₂ - lam₁) * (α g₂ - α g₁) * s.bar :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr (hα hg))) hbar
  simp only [governanceUtility_def, GovernanceAppetite.withLambdaBaR_lambdaRisk,
    GovernanceAppetite.withLambdaBaR_lambdaBaR, GovernanceAppetite.withLambdaBaR_lambdaDev,
    GovernanceAppetite.withLambdaBaR_lambdaInt]
  linarith

/-- Governance appetite calibration (`sections/09_parameterization.tex:6-7`): for two governance
configurations `P₁, P₂` with identical delegation weights (`P₁.alpha = P₂.alpha`), discount factor
(`P₁.gamma = P₂.gamma`), and transition kernel (`P₁.Q = P₂.Q`) evaluated at continuation value `V`
and state `s` with `0 ≤ s.bar`, increasing `λ_{BaR}` from `lam₁` to `lam₂` shifts the optimal
governance action correspondence and optimal delegation-weight correspondence weakly downward in
Veinott's strong set order. -/
theorem appetite_calibration_lambdaBaR_monotonicity {G X U Η : Type*} [Fintype G] [LinearOrder G]
    [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    [MeasurableSpace Η] (P₁ P₂ : GovernancePrimitives (GovernanceState X U Η) G U)
    (V : BoundedBorelMap (GovernanceState X U Η) ℝ) (app : GovernanceAppetite)
    (expectedReturn opRisk : GovernanceState X U Η → U → ℝ) (intCost : G → ℝ)
    {s : GovernanceState X U Η} (hbar : 0 ≤ s.bar) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hα_eq : P₁.alpha = P₂.alpha) (hγ_eq : P₁.gamma = P₂.gamma)
    (hQ_eq : ∀ g : G, P₁.Q g s = P₂.Q g s)
    (hrG₁ : ∀ g : G, P₁.rG g s =
      governanceUtility (app.withLambdaBaR lam₁) P₁.alpha expectedReturn opRisk intCost s g)
    (hrG₂ : ∀ g : G, P₂.rG g s =
      governanceUtility (app.withLambdaBaR lam₂) P₁.alpha expectedReturn opRisk intCost s g) :
    StrongSetLE
        (governanceOptimalActions P₂ V s : Set G)
        (governanceOptimalActions P₁ V s : Set G) ∧
      StrongSetLE
        (governanceOptimalWeights P₂ V s : Set ℝ)
        (governanceOptimalWeights P₁ V s : Set ℝ) ∧
      greedyGovernanceAction P₂ V s ≤ greedyGovernanceAction P₁ V s ∧
      P₁.alpha (greedyGovernanceAction P₂ V s) ≤ P₁.alpha (greedyGovernanceAction P₁ V s) := by
  have hdiff : ∀ g₁ g₂ : G, g₁ ≤ g₂ →
      governanceActionVal P₂ V g₂ s - governanceActionVal P₂ V g₁ s ≤
        governanceActionVal P₁ V g₂ s - governanceActionVal P₁ V g₁ s := by
    intro g₁ g₂ hg
    have hprod : 0 ≤ (lam₂ - lam₁) * (P₁.alpha g₂ - P₁.alpha g₁) * s.bar :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr (P₁.alpha_mono hg))) hbar
    simp only [governanceActionVal_apply, hrG₁, hrG₂, hγ_eq, hQ_eq, governanceUtility_def,
      GovernanceAppetite.withLambdaBaR_lambdaRisk, GovernanceAppetite.withLambdaBaR_lambdaBaR,
      GovernanceAppetite.withLambdaBaR_lambdaDev, GovernanceAppetite.withLambdaBaR_lambdaInt]
    linarith
  have hact : StrongSetLE
      (governanceOptimalActions P₂ V s : Set G)
      (governanceOptimalActions P₁ V s : Set G) := by
    rw [governanceOptimalActions_def, governanceOptimalActions_def, coe_optimalActionFinset,
      coe_optimalActionFinset]
    exact strongSetLE_argmaxSet_of_diff_le fun g₁ _ g₂ _ hg ↦ hdiff g₁ g₂ hg
  have hwt : StrongSetLE
      (governanceOptimalWeights P₂ V s : Set ℝ)
      (governanceOptimalWeights P₁ V s : Set ℝ) := by
    rw [coe_governanceOptimalWeights_eq_image, coe_governanceOptimalWeights_eq_image, ← hα_eq]
    exact hact.image_of_monotone P₁.alpha_mono
  have hgreedy : greedyGovernanceAction P₂ V s ≤ greedyGovernanceAction P₁ V s := by
    rw [greedyGovernanceAction_eq_min', greedyGovernanceAction_eq_min']
    exact hact.min'_le _ _
  exact ⟨hact, hwt, hgreedy, P₁.alpha_mono hgreedy⟩

/-- Infinite-horizon stationary-policy appetite calibration: when
state transitions `Q` at `s` are exogenous to the current action (`∀ g₁ g₂, P₁.Q g₁ s = P₁.Q g₂ s`
and `P₂.Q g₁ s = P₂.Q g₂ s`), increasing `λ_{BaR}` from `lam₁` to `lam₂` shifts the exact
infinite-horizon Bellman correspondences `governanceOptimalActions P_i (governanceValueStar P_i) s`
and optimal stationary policies `optimalGovernancePolicy P₂ s ≤ optimalGovernancePolicy P₁ s`
downward. -/
theorem appetite_calibration_lambdaBaR_optimalGovernancePolicy {G X U Η : Type*} [Fintype G]
    [LinearOrder G] [Nonempty G] [SeminormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    [MeasurableSpace Η] (P₁ P₂ : GovernancePrimitives (GovernanceState X U Η) G U)
    (app : GovernanceAppetite) (expectedReturn opRisk : GovernanceState X U Η → U → ℝ)
    (intCost : G → ℝ) {s : GovernanceState X U Η} (hbar : 0 ≤ s.bar) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (hα_eq : P₁.alpha = P₂.alpha)
    (hQ₁_exog : ∀ g₁ g₂ : G, P₁.Q g₁ s = P₁.Q g₂ s)
    (hQ₂_exog : ∀ g₁ g₂ : G, P₂.Q g₁ s = P₂.Q g₂ s)
    (hrG₁ : ∀ g : G, P₁.rG g s =
      governanceUtility (app.withLambdaBaR lam₁) P₁.alpha expectedReturn opRisk intCost s g)
    (hrG₂ : ∀ g : G, P₂.rG g s =
      governanceUtility (app.withLambdaBaR lam₂) P₁.alpha expectedReturn opRisk intCost s g) :
    StrongSetLE
        (governanceOptimalActions P₂ (governanceValueStar P₂) s : Set G)
        (governanceOptimalActions P₁ (governanceValueStar P₁) s : Set G) ∧
      StrongSetLE
        (governanceOptimalWeights P₂ (governanceValueStar P₂) s : Set ℝ)
        (governanceOptimalWeights P₁ (governanceValueStar P₁) s : Set ℝ) ∧
      optimalGovernancePolicy P₂ s ≤ optimalGovernancePolicy P₁ s ∧
      P₁.alpha (optimalGovernancePolicy P₂ s) ≤ P₁.alpha (optimalGovernancePolicy P₁ s) := by
  have hdiff : ∀ g₁ g₂ : G, g₁ ≤ g₂ →
      governanceActionVal P₂ (governanceValueStar P₂) g₂ s -
          governanceActionVal P₂ (governanceValueStar P₂) g₁ s ≤
        governanceActionVal P₁ (governanceValueStar P₁) g₂ s -
          governanceActionVal P₁ (governanceValueStar P₁) g₁ s := by
    intro g₁ g₂ hg
    have hprod : 0 ≤ (lam₂ - lam₁) * (P₁.alpha g₂ - P₁.alpha g₁) * s.bar :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr (P₁.alpha_mono hg))) hbar
    have hI₁ : ∫ s', governanceValueStar P₁ s' ∂(P₁.Q g₂ s) =
        ∫ s', governanceValueStar P₁ s' ∂(P₁.Q g₁ s) := by rw [hQ₁_exog g₂ g₁]
    have hI₂ : ∫ s', governanceValueStar P₂ s' ∂(P₂.Q g₂ s) =
        ∫ s', governanceValueStar P₂ s' ∂(P₂.Q g₁ s) := by rw [hQ₂_exog g₂ g₁]
    simp only [governanceActionVal_apply, hrG₁, hrG₂, hI₁, hI₂, governanceUtility_def,
      GovernanceAppetite.withLambdaBaR_lambdaRisk, GovernanceAppetite.withLambdaBaR_lambdaBaR,
      GovernanceAppetite.withLambdaBaR_lambdaDev, GovernanceAppetite.withLambdaBaR_lambdaInt]
    linarith
  have hact : StrongSetLE
      (governanceOptimalActions P₂ (governanceValueStar P₂) s : Set G)
      (governanceOptimalActions P₁ (governanceValueStar P₁) s : Set G) := by
    rw [governanceOptimalActions_def, governanceOptimalActions_def, coe_optimalActionFinset,
      coe_optimalActionFinset]
    exact strongSetLE_argmaxSet_of_diff_le fun g₁ _ g₂ _ hg ↦ hdiff g₁ g₂ hg
  have hwt : StrongSetLE
      (governanceOptimalWeights P₂ (governanceValueStar P₂) s : Set ℝ)
      (governanceOptimalWeights P₁ (governanceValueStar P₁) s : Set ℝ) := by
    rw [coe_governanceOptimalWeights_eq_image, coe_governanceOptimalWeights_eq_image, ← hα_eq]
    exact hact.image_of_monotone P₁.alpha_mono
  have hpol : optimalGovernancePolicy P₂ s ≤ optimalGovernancePolicy P₁ s := by
    rw [optimalGovernancePolicy_eq_min', optimalGovernancePolicy_eq_min']
    exact hact.min'_le _ _
  exact ⟨hact, hwt, hpol, P₁.alpha_mono hpol⟩

end AppetiteCalibration

/-! ### 5. Joint Non-Degenerate Intended-Domain Governance POMDP Instantiation -/

section JointGovernancePOMDPWitness

private def clampReal (lo hi x : ℝ) : ℝ :=
  max lo (min hi x)

private lemma measurable_clampReal (lo hi : ℝ) : Measurable (clampReal lo hi) :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma clampReal_mem_Icc {lo hi : ℝ} (hlo : lo ≤ hi) (x : ℝ) :
    clampReal lo hi x ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩

private lemma clampReal_eq_of_mem {lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    clampReal lo hi x = x := by
  rw [clampReal, min_eq_right hx.2, max_eq_right hx.1]

private def witnessAlpha : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1

private lemma witnessAlpha_mem_Icc (g : Fin 3) : witnessAlpha g ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases g <;> norm_num [witnessAlpha]

private lemma witnessOrder_iff_alpha_le (g₁ g₂ : Fin 3) :
    g₁ ≤ g₂ ↔ witnessAlpha g₁ ≤ witnessAlpha g₂ := by
  fin_cases g₁ <;> fin_cases g₂ <;> norm_num [witnessAlpha]

private def witnessAppetite : GovernanceAppetite where
  lambdaRisk := 1 / 4
  lambdaBaR := 1
  lambdaDev := 1 / 4
  lambdaInt := 1 / 8

private def witnessIntCost : Fin 3 → ℝ
  | 0 => 0
  | _ => 1 / 8

private def witnessExpectedReturn (s : GovernanceState (Fin 2) ℝ Unit) (u : ℝ) : ℝ :=
  clampReal 0 1 s.reliability * clampReal (-1) 1 u

private def witnessOpRisk (_s : GovernanceState (Fin 2) ℝ Unit) (u : ℝ) : ℝ :=
  (clampReal (-1) 1 u) ^ 2

private def witnessClampedState (s : GovernanceState (Fin 2) ℝ Unit) :
    GovernanceState (Fin 2) ℝ Unit :=
  GovernanceState.mk s.belief (clampReal (-1) 1 s.uAI) (clampReal (-1) 1 s.uRef)
    (clampReal 0 4 s.bar) s.confidence (clampReal 0 1 s.reliability) s.eta

private lemma measurable_witnessClampedState : Measurable witnessClampedState :=
  GovernanceState.measurable_mk
    GovernanceState.measurable_belief
    ((measurable_clampReal (-1) 1).comp GovernanceState.measurable_uAI)
    ((measurable_clampReal (-1) 1).comp GovernanceState.measurable_uRef)
    ((measurable_clampReal 0 4).comp GovernanceState.measurable_bar)
    GovernanceState.measurable_confidence
    ((measurable_clampReal 0 1).comp GovernanceState.measurable_reliability)
    GovernanceState.measurable_eta

private def witnessBoundedUtility (g : Fin 3) :
    BoundedBorelMap (GovernanceState (Fin 2) ℝ Unit) ℝ :=
  BoundedBorelMap.ofFunction
    (fun s ↦ governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
      witnessIntCost (witnessClampedState s) g)
    (by
      simp_rw [governanceUtility_def]
      have huExec : Measurable (fun s : GovernanceState (Fin 2) ℝ Unit ↦
          executedRecommendation witnessAlpha g (witnessClampedState s).uAI
            (witnessClampedState s).uRef) := by
        simp only [executedRecommendation_def, smul_eq_mul]
        exact (measurable_const.mul (GovernanceState.measurable_uAI.comp
          measurable_witnessClampedState)).add
          (measurable_const.mul (GovernanceState.measurable_uRef.comp
            measurable_witnessClampedState))
      have hret : Measurable (fun s : GovernanceState (Fin 2) ℝ Unit ↦
          witnessExpectedReturn (witnessClampedState s)
            (executedRecommendation witnessAlpha g (witnessClampedState s).uAI
              (witnessClampedState s).uRef)) :=
        ((measurable_clampReal 0 1).comp
          (GovernanceState.measurable_reliability.comp measurable_witnessClampedState)).mul
          ((measurable_clampReal (-1) 1).comp huExec)
      have hrisk : Measurable (fun s : GovernanceState (Fin 2) ℝ Unit ↦
          witnessOpRisk (witnessClampedState s)
            (executedRecommendation witnessAlpha g (witnessClampedState s).uAI
              (witnessClampedState s).uRef)) :=
        ((measurable_clampReal (-1) 1).comp huExec).pow_const 2
      have hbar : Measurable (fun s : GovernanceState (Fin 2) ℝ Unit ↦
          witnessAppetite.lambdaBaR * witnessAlpha g * (witnessClampedState s).bar) :=
        measurable_const.mul
          (GovernanceState.measurable_bar.comp measurable_witnessClampedState)
      have hdev : Measurable (fun s : GovernanceState (Fin 2) ℝ Unit ↦
          witnessAppetite.lambdaDev *
            ‖executedRecommendation witnessAlpha g (witnessClampedState s).uAI
              (witnessClampedState s).uRef - (witnessClampedState s).uRef‖ ^ 2) :=
        measurable_const.mul
          (((huExec.sub (GovernanceState.measurable_uRef.comp
            measurable_witnessClampedState)).norm).pow_const 2)
      exact (((hret.sub (measurable_const.mul hrisk)).sub hbar).sub hdev).sub measurable_const)
    ⟨10, by norm_num, fun s ↦ by
      have huAI := clampReal_mem_Icc (by norm_num : (-1 : ℝ) ≤ 1) s.uAI
      have huRef := clampReal_mem_Icc (by norm_num : (-1 : ℝ) ≤ 1) s.uRef
      have hbar : (witnessClampedState s).bar ∈ Set.Icc (0 : ℝ) 4 :=
        clampReal_mem_Icc (by norm_num) s.bar
      have hα := witnessAlpha_mem_Icc g
      have huExec : executedRecommendation witnessAlpha g (witnessClampedState s).uAI
          (witnessClampedState s).uRef ∈ Set.Icc (-1 : ℝ) 1 :=
        executedRecommendation_mem_of_convex hα (convex_Icc (-1 : ℝ) 1) huAI huRef
      have hcu : clampReal (-1) 1
          (executedRecommendation witnessAlpha g (witnessClampedState s).uAI
            (witnessClampedState s).uRef) ∈ Set.Icc (-1 : ℝ) 1 :=
        clampReal_mem_Icc (by norm_num) _
      have hcr : clampReal 0 1 (witnessClampedState s).reliability ∈ Set.Icc (0 : ℝ) 1 :=
        clampReal_mem_Icc (by norm_num) _
      have hc : witnessIntCost g ∈ Set.Icc (0 : ℝ) 1 := by
        fin_cases g <;> norm_num [witnessIntCost]
      have hret_bd : -1 ≤ witnessExpectedReturn (witnessClampedState s)
          (executedRecommendation witnessAlpha g (witnessClampedState s).uAI
            (witnessClampedState s).uRef) ∧
          witnessExpectedReturn (witnessClampedState s)
            (executedRecommendation witnessAlpha g (witnessClampedState s).uAI
              (witnessClampedState s).uRef) ≤ 1 := by
        simp only [witnessExpectedReturn]
        exact ⟨by nlinarith [hcr.1, hcr.2, hcu.1, hcu.2],
          by nlinarith [hcr.1, hcr.2, hcu.1, hcu.2]⟩
      have hrisk_bd : 0 ≤ witnessOpRisk (witnessClampedState s)
          (executedRecommendation witnessAlpha g (witnessClampedState s).uAI
            (witnessClampedState s).uRef) ∧
          witnessOpRisk (witnessClampedState s)
            (executedRecommendation witnessAlpha g (witnessClampedState s).uAI
              (witnessClampedState s).uRef) ≤ 1 := by
        simp only [witnessOpRisk]
        exact ⟨sq_nonneg _, by nlinarith [hcu.1, hcu.2]⟩
      have hbar_bd : 0 ≤ witnessAlpha g * (witnessClampedState s).bar ∧
          witnessAlpha g * (witnessClampedState s).bar ≤ 4 :=
        ⟨mul_nonneg hα.1 hbar.1, by nlinarith [hα.1, hα.2, hbar.1, hbar.2]⟩
      have hdev_bd :
          0 ≤ ‖executedRecommendation witnessAlpha g (witnessClampedState s).uAI
              (witnessClampedState s).uRef - (witnessClampedState s).uRef‖ ^ 2 ∧
            ‖executedRecommendation witnessAlpha g (witnessClampedState s).uAI
              (witnessClampedState s).uRef - (witnessClampedState s).uRef‖ ^ 2 ≤ 4 := by
        simp only [Real.norm_eq_abs, sq_abs]
        have hd1 : -2 ≤ executedRecommendation witnessAlpha g (witnessClampedState s).uAI
            (witnessClampedState s).uRef - (witnessClampedState s).uRef := by
          have : (witnessClampedState s).uRef ≤ 1 := huRef.2
          linarith [huExec.1]
        have hd2 : executedRecommendation witnessAlpha g (witnessClampedState s).uAI
            (witnessClampedState s).uRef - (witnessClampedState s).uRef ≤ 2 := by
          have : -1 ≤ (witnessClampedState s).uRef := huRef.1
          linarith [huExec.2]
        exact ⟨sq_nonneg _, by nlinarith⟩
      rw [Real.norm_eq_abs, abs_le]
      simp only [governanceUtility_def, witnessAppetite]
      have hint0 : 0 ≤ witnessIntCost g := hc.1
      have hint1 : witnessIntCost g ≤ 1 := hc.2
      exact ⟨by linarith [hret_bd.1, hrisk_bd.2, hbar_bd.2, hdev_bd.2],
        by linarith [hret_bd.2, hrisk_bd.1, hbar_bd.1, hdev_bd.1]⟩⟩

private lemma witnessBoundedUtility_apply_of_mem (g : Fin 3)
    {s : GovernanceState (Fin 2) ℝ Unit}
    (huAI : s.uAI ∈ Set.Icc (-1 : ℝ) 1) (huRef : s.uRef ∈ Set.Icc (-1 : ℝ) 1)
    (hbar : s.bar ∈ Set.Icc (0 : ℝ) 4) (hrel : s.reliability ∈ Set.Icc (0 : ℝ) 1) :
    witnessBoundedUtility g s =
      governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
        witnessIntCost s g := by
  have hcl : witnessClampedState s = s := by
    ext <;> simp [witnessClampedState, clampReal_eq_of_mem huAI, clampReal_eq_of_mem huRef,
      clampReal_eq_of_mem hbar, clampReal_eq_of_mem hrel]
  simp [witnessBoundedUtility, hcl]

private def witnessLatentMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4

private lemma witnessLatentMatrix_rowStochastic :
    witnessLatentMatrix ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ by simp only [witnessLatentMatrix, Matrix.of_apply]; split_ifs <;> norm_num,
    fun i ↦ ?_⟩
  fin_cases i <;> norm_num [witnessLatentMatrix, Fin.sum_univ_two]

private def witnessLoss : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 0 else 2

private def witnessUpdate (_g : Fin 3) (s : GovernanceState (Fin 2) ℝ Unit)
    (_w : Unit × ℝ × Unit) : GovernanceState (Fin 2) ℝ Unit :=
  let pi := predictiveBelief witnessLatentMatrix s.belief
  GovernanceState.mk pi (1 / 2) 0 (clampReal 0 4 (beliefAtRisk witnessLoss pi s.belief)) (3 / 4)
    (clampReal 0 1 s.reliability) ()

private lemma measurable_uncurry_witnessUpdate (g : Fin 3) :
    Measurable (Function.uncurry (witnessUpdate g)) := by
  have hpi : Measurable (fun p : GovernanceState (Fin 2) ℝ Unit × (Unit × ℝ × Unit) ↦
      predictiveBelief witnessLatentMatrix p.1.belief) :=
    measurable_pi_iff.mpr fun j ↦ by
      simp only [predictiveBelief_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul
          ((measurable_pi_apply i).comp (GovernanceState.measurable_belief.comp measurable_fst))
  exact GovernanceState.measurable_mk hpi measurable_const measurable_const
    ((measurable_clampReal 0 4).comp
      ((measurable_beliefAtRisk witnessLoss).comp
        (hpi.prodMk (GovernanceState.measurable_belief.comp measurable_fst))))
    measurable_const
    ((measurable_clampReal 0 1).comp
      (GovernanceState.measurable_reliability.comp measurable_fst))
    measurable_const

private def witnessObsKernel (_g : Fin 3) :
    Kernel (Fin 2 × GovernanceState (Fin 2) ℝ Unit) (Unit × ℝ × Unit) :=
  Kernel.const _ (Measure.dirac ((), (0 : ℝ), ()))

private instance isMarkovKernel_witnessObsKernel (g : Fin 3) :
    IsMarkovKernel (witnessObsKernel g) := by
  dsimp [witnessObsKernel]
  infer_instance

private def witnessPrimitives :
    GovernancePrimitives (GovernanceState (Fin 2) ℝ Unit) (Fin 3) ℝ where
  alpha := witnessAlpha
  alpha_mem_Icc := witnessAlpha_mem_Icc
  order_iff_alpha_le := witnessOrder_iff_alpha_le
  admissible := Set.Icc (-1 : ℝ) 1
  convex_admissible := convex_Icc (-1 : ℝ) 1
  rG := witnessBoundedUtility
  gamma := 1 / 2
  gamma_pos := by norm_num
  gamma_lt_one := by norm_num
  Q := inducedGovernanceKernel witnessLatentMatrix witnessObsKernel witnessUpdate
  isMarkovKernel_Q := isMarkovKernel_inducedGovernanceKernel witnessLatentMatrix_rowStochastic
    witnessObsKernel measurable_uncurry_witnessUpdate

private lemma witnessPrimitives_actionVal_diff
    (V : BoundedBorelMap (GovernanceState (Fin 2) ℝ Unit) ℝ)
    (s : GovernanceState (Fin 2) ℝ Unit) (g₁ g₂ : Fin 3) :
    governanceActionVal witnessPrimitives V g₂ s -
        governanceActionVal witnessPrimitives V g₁ s =
      witnessPrimitives.rG g₂ s - witnessPrimitives.rG g₁ s := by
  have hQ : witnessPrimitives.Q g₂ = witnessPrimitives.Q g₁ := by
    change inducedGovernanceKernel witnessLatentMatrix witnessObsKernel witnessUpdate g₂ =
      inducedGovernanceKernel witnessLatentMatrix witnessObsKernel witnessUpdate g₁
    rw [inducedGovernanceKernel_def, inducedGovernanceKernel_def]
    rfl
  simp only [governanceActionVal_apply, hQ]
  ring

private lemma witnessUtility_eval {s : GovernanceState (Fin 2) ℝ Unit}
    (huAI : s.uAI = 1) (huRef : s.uRef = 0)
    (hbar : s.bar ∈ Set.Icc (0 : ℝ) 4) (hrel : s.reliability ∈ Set.Icc (0 : ℝ) 1) :
    witnessPrimitives.rG 0 s = 0 ∧
      witnessPrimitives.rG 1 s = (s.reliability - s.bar) * (1 / 2) - 9 / 64 ∧
      witnessPrimitives.rG 2 s = (s.reliability - s.bar) - 33 / 64 := by
  have huAI_mem : s.uAI ∈ Set.Icc (-1 : ℝ) 1 := by simp [huAI]
  have huRef_mem : s.uRef ∈ Set.Icc (-1 : ℝ) 1 := by simp [huRef]
  have h0 : witnessPrimitives.rG 0 s =
      governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
        witnessIntCost s 0 :=
    witnessBoundedUtility_apply_of_mem 0 huAI_mem huRef_mem hbar hrel
  have h1 : witnessPrimitives.rG 1 s =
      governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
        witnessIntCost s 1 :=
    witnessBoundedUtility_apply_of_mem 1 huAI_mem huRef_mem hbar hrel
  have h2 : witnessPrimitives.rG 2 s =
      governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
        witnessIntCost s 2 :=
    witnessBoundedUtility_apply_of_mem 2 huAI_mem huRef_mem hbar hrel
  have hc_rel : clampReal 0 1 s.reliability = s.reliability := clampReal_eq_of_mem hrel
  have hc0 : clampReal (-1) 1 (0 : ℝ) = 0 := clampReal_eq_of_mem (by norm_num)
  have hc12 : clampReal (-1) 1 (1 / 2 : ℝ) = 1 / 2 := clampReal_eq_of_mem (by norm_num)
  have hc1 : clampReal (-1) 1 (1 : ℝ) = 1 := clampReal_eq_of_mem (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, governanceUtility_def]
    simp [executedRecommendation_def, witnessAlpha, witnessAppetite, witnessExpectedReturn,
      witnessOpRisk, witnessIntCost, huAI, huRef, hc_rel, hc0]
  · rw [h1, governanceUtility_def]
    simp only [executedRecommendation_def, witnessAlpha, witnessAppetite, witnessExpectedReturn,
      witnessOpRisk, witnessIntCost, huAI, huRef, smul_eq_mul, mul_one, mul_zero, add_zero,
      sub_zero, hc_rel, hc12, Real.norm_eq_abs]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  · rw [h2, governanceUtility_def]
    simp only [executedRecommendation_def, witnessAlpha, witnessAppetite, witnessExpectedReturn,
      witnessOpRisk, witnessIntCost, huAI, huRef, smul_eq_mul, mul_one, mul_zero, add_zero,
      sub_zero, hc_rel, hc1, Real.norm_eq_abs]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    ring

private lemma witnessUniqueOptimalPolicy {s : GovernanceState (Fin 2) ℝ Unit} {gStar : Fin 3}
    (hstrict : ∀ g : Fin 3, g ≠ gStar → witnessPrimitives.rG g s < witnessPrimitives.rG gStar s) :
    optimalGovernancePolicy witnessPrimitives s = gStar := by
  have hmem := optimalGovernancePolicy_mem_optimalActions witnessPrimitives s
  rw [mem_governanceOptimalActions_iff_actionVal] at hmem
  by_contra hne
  have hle := hmem gStar
  have hdiff := witnessPrimitives_actionVal_diff (governanceValueStar witnessPrimitives) s
    (optimalGovernancePolicy witnessPrimitives s) gStar
  linarith [hstrict _ hne]

/-- **Joint Non-Degenerate Governance POMDP Instantiation**: there exists a concrete Bayesian
governance POMDP `P : GovernancePrimitives (GovernanceState (Fin 2) ℝ Unit) (Fin 3) ℝ` built from a
non-identity two-regime Markov matrix `P_lat ∈ Matrix.rowStochastic ℝ (Fin 2)`, three ordered
governance levels `α = ![0, 1/2, 1]`, nontrivial convex admissible set `[-1, 1]`, strictly positive
appetite multipliers `(λ_{risk}, λ_{BaR}, λ_{dev}, λ_{int})`, and transition kernel
`inducedGovernanceKernel P_lat κ_obs Φ` such that at the infinite-horizon fixed point
`governanceValueStar P` and optimal policy `optimalGovernancePolicy P`:
1. `governanceBellmanOp P` is a `(1/2)`-contraction with unique fixed point `governanceValueStar P`,
2. Proposition 1 holds with distinct fallback `0` and AI recommendation `1` inside `[-1, 1]`,
3. Theorem 3 holds strictly across all three delegation levels as `BaR` increases `0 < 1/2 < 2`:
   `optimalGovernancePolicy P (s.withBaR 2) = 0`,
   `optimalGovernancePolicy P (s.withBaR (1/2)) = 1`, and
   `optimalGovernancePolicy P (s.withBaR 0) = 2`,
4. Theorem 4 holds for all reported-confidence perturbations `c' : ℝ`:
   `optimalGovernancePolicy P (s.withConfidence c') = optimalGovernancePolicy P s` and
   `governanceOptimalWeights P (governanceValueStar P) (s.withConfidence c') =
     governanceOptimalWeights P (governanceValueStar P) s`, and
5. Theorem 5 holds strictly as validation reliability improves from `s₀` (`τ = 0`) to `s` (`τ = 1`)
   at identical reported confidence (`s₀.confidence = s.confidence`) and shared intervention costs:
   `optimalGovernancePolicy P s₀ = 0 < optimalGovernancePolicy P s = 2`. -/
theorem exists_nondegenerate_adaptive_governance_pomdp :
    ∃ (P : GovernancePrimitives (GovernanceState (Fin 2) ℝ Unit) (Fin 3) ℝ)
      (s s₀ : GovernanceState (Fin 2) ℝ Unit),
      IsProbDist s.belief ∧ IsProbDist s₀.belief ∧
      s.uAI ∈ P.admissible ∧ s.uRef ∈ P.admissible ∧ s.uAI ≠ s.uRef ∧
      P.alpha 0 = 0 ∧ P.alpha 1 = 1 / 2 ∧ P.alpha 2 = 1 ∧
      governanceBellmanOp P (governanceValueStar P) = governanceValueStar P ∧
      executedRecommendation P.alpha 0 s.uAI s.uRef = s.uRef ∧
      executedRecommendation P.alpha 2 s.uAI s.uRef = s.uAI ∧
      (∀ g : Fin 3, executedRecommendation P.alpha g s.uAI s.uRef ∈ P.admissible) ∧
      HasDecreasingDifferencesOn
        (fun g bar ↦ governanceActionVal P (governanceValueStar P) g (s.withBaR bar))
        Set.univ (Set.Icc (0 : ℝ) 4) ∧
      optimalGovernancePolicy P (s.withBaR 2) = 0 ∧
      optimalGovernancePolicy P (s.withBaR (1 / 2)) = 1 ∧
      optimalGovernancePolicy P (s.withBaR 0) = 2 ∧
      (∀ c' : ℝ,
        optimalGovernancePolicy P (s.withConfidence c') = optimalGovernancePolicy P s ∧
        governanceOptimalWeights P (governanceValueStar P) (s.withConfidence c') =
          governanceOptimalWeights P (governanceValueStar P) s) ∧
      s₀.confidence = s.confidence ∧
      StrongSetLE
        (governanceOptimalActions P (governanceValueStar P) s₀ : Set (Fin 3))
        (governanceOptimalActions P (governanceValueStar P) s : Set (Fin 3)) ∧
      optimalGovernancePolicy P s₀ < optimalGovernancePolicy P s := by
  let b : Fin 2 → ℝ := binaryPrior (1 / 2)
  have hb : IsProbDist b := isProbDist_binaryPrior (by norm_num) (by norm_num)
  let s : GovernanceState (Fin 2) ℝ Unit := ⟨b, 1, 0, 0, 1 / 2, 1, ()⟩
  let s₀ : GovernanceState (Fin 2) ℝ Unit := ⟨b, 1, 0, 0, 1 / 2, 0, ()⟩
  have hs_opt2 : optimalGovernancePolicy witnessPrimitives (s.withBaR 0) = 2 := by
    refine witnessUniqueOptimalPolicy fun g hg ↦ ?_
    obtain ⟨h0, h1, h2⟩ := witnessUtility_eval (s := s.withBaR 0) (by simp [s]) (by simp [s])
      (by simp) (by simp [s])
    fin_cases g
    · change witnessPrimitives.rG 0 (s.withBaR 0) < witnessPrimitives.rG 2 (s.withBaR 0)
      rw [h0, h2]; norm_num [s]
    · change witnessPrimitives.rG 1 (s.withBaR 0) < witnessPrimitives.rG 2 (s.withBaR 0)
      rw [h1, h2]; norm_num [s]
    · exact False.elim (hg rfl)
  refine ⟨witnessPrimitives, s, s₀, hb, hb, ?_, ?_, ?_, rfl, rfl, rfl,
    governanceBellmanOp_governanceValueStar witnessPrimitives, ?_, ?_, ?_, ?_, ?_, ?_, hs_opt2,
    ?_, rfl, ?_, ?_⟩
  · simp [witnessPrimitives, s]
  · simp [witnessPrimitives, s]
  · norm_num [s]
  · exact executedRecommendation_of_alpha_eq_zero (α := witnessPrimitives.alpha) (g := (0 : Fin 3))
      rfl s.uAI s.uRef
  · exact executedRecommendation_of_alpha_eq_one (α := witnessPrimitives.alpha) (g := (2 : Fin 3))
      rfl s.uAI s.uRef
  · intro g
    exact witnessPrimitives.executedRecommendation_mem_admissible
      (by simp [witnessPrimitives, s]) (by simp [witnessPrimitives, s]) g
  · intro g₁ _ g₂ _ bar₁ hbar₁ bar₂ hbar₂ hg hbar
    have hdiff₁ := witnessPrimitives_actionVal_diff (governanceValueStar witnessPrimitives)
      (s.withBaR bar₁) g₁ g₂
    have hdiff₂ := witnessPrimitives_actionVal_diff (governanceValueStar witnessPrimitives)
      (s.withBaR bar₂) g₁ g₂
    have h_b1 : witnessPrimitives.rG g₁ (s.withBaR bar₁) =
        governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
          witnessIntCost (s.withBaR bar₁) g₁ :=
      witnessBoundedUtility_apply_of_mem g₁ (by simp [s]) (by simp [s])
        (by simpa using hbar₁) (by simp [s])
    have h_b2 : witnessPrimitives.rG g₂ (s.withBaR bar₁) =
        governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
          witnessIntCost (s.withBaR bar₁) g₂ :=
      witnessBoundedUtility_apply_of_mem g₂ (by simp [s]) (by simp [s])
        (by simpa using hbar₁) (by simp [s])
    have h_c1 : witnessPrimitives.rG g₁ (s.withBaR bar₂) =
        governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
          witnessIntCost (s.withBaR bar₂) g₁ :=
      witnessBoundedUtility_apply_of_mem g₁ (by simp [s]) (by simp [s])
        (by simpa using hbar₂) (by simp [s])
    have h_c2 : witnessPrimitives.rG g₂ (s.withBaR bar₂) =
        governanceUtility witnessAppetite witnessAlpha witnessExpectedReturn witnessOpRisk
          witnessIntCost (s.withBaR bar₂) g₂ :=
      witnessBoundedUtility_apply_of_mem g₂ (by simp [s]) (by simp [s])
        (by simpa using hbar₂) (by simp [s])
    have hdec_u := hasDecreasingDifferencesOn_governanceUtility_withBaR (app := witnessAppetite)
      (by norm_num [witnessAppetite]) witnessPrimitives.alpha_mono
      (expectedReturn := witnessExpectedReturn) (opRisk := witnessOpRisk) witnessIntCost s
      (B₀ := Set.Icc (0 : ℝ) 4)
      (fun _ _ _ ↦ by simp [witnessExpectedReturn]) (fun _ _ _ ↦ rfl)
      (Set.mem_univ g₁) (Set.mem_univ g₂) hbar₁ hbar₂ hg hbar
    dsimp only [witnessPrimitives] at hdec_u
    linarith
  · refine witnessUniqueOptimalPolicy fun g hg ↦ ?_
    obtain ⟨h0, h1, h2⟩ := witnessUtility_eval (s := s.withBaR 2) (by simp [s]) (by simp [s])
      (by simp; norm_num) (by simp [s])
    fin_cases g
    · exact False.elim (hg rfl)
    · change witnessPrimitives.rG 1 (s.withBaR 2) < witnessPrimitives.rG 0 (s.withBaR 2)
      rw [h1, h0]; norm_num [s]
    · change witnessPrimitives.rG 2 (s.withBaR 2) < witnessPrimitives.rG 0 (s.withBaR 2)
      rw [h2, h0]; norm_num [s]
  · refine witnessUniqueOptimalPolicy fun g hg ↦ ?_
    obtain ⟨h0, h1, h2⟩ := witnessUtility_eval (s := s.withBaR (1 / 2)) (by simp [s])
      (by simp [s]) (by simp; norm_num) (by simp [s])
    fin_cases g
    · change witnessPrimitives.rG 0 (s.withBaR (1 / 2)) <
        witnessPrimitives.rG 1 (s.withBaR (1 / 2))
      rw [h0, h1]; norm_num [s]
    · exact False.elim (hg rfl)
    · change witnessPrimitives.rG 2 (s.withBaR (1 / 2)) <
        witnessPrimitives.rG 1 (s.withBaR (1 / 2))
      rw [h2, h1]; norm_num [s]
  · intro c'
    have hrG_conf : ∀ g : Fin 3, witnessPrimitives.rG g (s.withConfidence c') =
        witnessPrimitives.rG g s := fun g ↦ by
      have hcl : witnessClampedState (s.withConfidence c') =
          (witnessClampedState s).withConfidence c' := by
        ext <;> simp [witnessClampedState]
      simp [witnessPrimitives, witnessBoundedUtility, hcl, governanceUtility_def,
        witnessExpectedReturn, witnessOpRisk]
    have hQ_conf : ∀ g : Fin 3,
        ∫ s', governanceValueStar witnessPrimitives s'
          ∂(witnessPrimitives.Q g (s.withConfidence c')) =
        ∫ s', governanceValueStar witnessPrimitives s' ∂(witnessPrimitives.Q g s) := fun g ↦
      integral_inducedGovernanceKernel_withConfidence_eq witnessLatentMatrix_rowStochastic
        witnessObsKernel (measurable_uncurry_witnessUpdate g) hb c' (fun _ ↦ rfl)
        (fun _ ↦ by simp [witnessUpdate])
        (governanceValueStar witnessPrimitives)
    obtain ⟨_, _, hoptW, hpol⟩ :=
      reported_confidence_robustness_star witnessPrimitives s c' hrG_conf hQ_conf
    exact ⟨hpol, hoptW⟩
  · have hinc : ∀ g₁ g₂ : Fin 3, g₁ ≤ g₂ →
        governanceActionVal witnessPrimitives (governanceValueStar witnessPrimitives) g₂ s₀ -
            governanceActionVal witnessPrimitives (governanceValueStar witnessPrimitives) g₁ s₀ ≤
          governanceActionVal witnessPrimitives (governanceValueStar witnessPrimitives) g₂ s -
            governanceActionVal witnessPrimitives (governanceValueStar witnessPrimitives) g₁ s := by
      intro g₁ g₂ hg
      rw [witnessPrimitives_actionVal_diff, witnessPrimitives_actionVal_diff]
      obtain ⟨h0_0, h1_0, h2_0⟩ := witnessUtility_eval (s := s₀) rfl rfl (by simp [s₀])
        (by simp [s₀])
      obtain ⟨h0_1, h1_1, h2_1⟩ := witnessUtility_eval (s := s) rfl rfl (by simp [s])
        (by simp [s])
      fin_cases g₁ <;> fin_cases g₂ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hg ⊢
      · linarith
      · rw [h1_0, h0_0, h1_1, h0_1]; norm_num [s₀, s]
      · rw [h2_0, h0_0, h2_1, h0_1]; norm_num [s₀, s]
      · exact False.elim ((by decide : ¬ ((1 : Fin 3) ≤ 0)) hg)
      · linarith
      · rw [h2_0, h1_0, h2_1, h1_1]; norm_num [s₀, s]
      · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 0)) hg)
      · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) hg)
      · linarith
    exact (adaptive_delegation_bellman witnessPrimitives
      (governanceValueStar witnessPrimitives) hinc).1
  · have hs₀_pol : optimalGovernancePolicy witnessPrimitives s₀ = 0 := by
      refine witnessUniqueOptimalPolicy fun g hg ↦ ?_
      obtain ⟨h0, h1, h2⟩ := witnessUtility_eval (s := s₀) rfl rfl (by simp [s₀]) (by simp [s₀])
      fin_cases g
      · exact False.elim (hg rfl)
      · change witnessPrimitives.rG 1 s₀ < witnessPrimitives.rG 0 s₀
        rw [h1, h0]; norm_num [s₀]
      · change witnessPrimitives.rG 2 s₀ < witnessPrimitives.rG 0 s₀
        rw [h2, h0]; norm_num [s₀]
    have hs_eq : s = s.withBaR 0 := by ext <;> simp [s]
    have hs_pol : optimalGovernancePolicy witnessPrimitives s = 2 := by
      simpa [← hs_eq] using hs_opt2
    rw [hs₀_pol, hs_pol]
    decide

end JointGovernancePOMDPWitness

end Papers.arxiv_2606_29406

end
