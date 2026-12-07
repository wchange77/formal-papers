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

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Formal Delegation Primitives, Bayesian Filtering, and Governance Utility

Core definitions, algebraic identities, probability-simplex invariance, and reference-consistency
properties for Matthew Francis Dixon, *"Adaptive AI Delegation under Uncertainty: A Bayesian
Governance Policy for Sequential Decision Authority"* (`arXiv:2606.29406v1`).

## Main declarations

- `Papers.arxiv_2606_29406.AIOutput`, `Papers.arxiv_2606_29406.aiInfer`: three-component AI
  output `(q_t, u_t^{AI}, c_t) = L_θ(O_t)` separating probabilistic evidence, candidate
  recommendation, and reported confidence.
- `Papers.arxiv_2606_29406.executedRecommendation`,
  `Papers.arxiv_2606_29406.executedRecommendation_eq_shrinkage`,
  `Papers.arxiv_2606_29406.reference_consistency_and_admissibility`: convex-combination execution
  rule `u^{Exec} = α(g) u^{AI} + (1 - α(g)) u^{Ref}`, adaptive shrinkage representation, and
  reference fallback / convex admissibility.
- `Papers.arxiv_2606_29406.GovernanceState`: seven-component governance state
  `s_t^G = (b_t, u_t^{AI}, u_t^{Ref}, BaR_t, c_t, τ_t, η_t)` equipped with its canonical product
  measurable structure and BaR / confidence perturbation operators.
- `Papers.arxiv_2606_29406.predictiveBelief`, `Papers.arxiv_2606_29406.bayesNorm`,
  `Papers.arxiv_2606_29406.bayesUpdate`, `Papers.arxiv_2606_29406.bayesFilterStep`: prior
  predictive propagation `Π_t = Pᵀ b_{t-1}` and Bayesian posterior filtering preserving
  `ProbabilityTheory.IsProbDist` (and `Convexity.StdSimplex ℝ X`), together with exact agreement
  with discrete conditional probability on `PMF`.
- `Papers.arxiv_2606_29406.GovernanceAppetite`, `Papers.arxiv_2606_29406.governanceUtility`,
  `Papers.arxiv_2606_29406.discountedGovernanceObjective`: Lagrangian one-period governance
  utility, zero-delegation invariance to Belief-at-Risk, constrained optimality, and finite-horizon
  discounted governance return.

## Source correspondence

- `sections/03_problem_design.tex:12-15` and
  `sections/05_bayesian_pomdp.tex:38-41`: `AIOutput`, `aiInfer`.
- `sections/03_problem_design.tex:25-28`,
  `sections/06_optimal_governance.tex:25-28`,
  `sections/08_structural_properties.tex:44-53`, and
  `appendix/a_proofs.tex:20-25`: `executedRecommendation`,
  `executedRecommendation_eq_shrinkage`, `executedRecommendation_of_alpha_eq_zero`,
  `executedRecommendation_of_alpha_eq_one`, `executedRecommendation_mem_of_convex`,
  `reference_consistency_and_admissibility`.
- `sections/03_problem_design.tex:38-41` and
  `sections/06_optimal_governance.tex:12-15`: `GovernanceState`,
  `GovernanceState.withBaR`, `GovernanceState.withConfidence`.
- `sections/03_problem_design.tex:51-55`:
  `discountedGovernanceObjective`.
- `sections/05_bayesian_pomdp.tex:25-28`,
  `sections/05_bayesian_pomdp.tex:51-54`, and
  `sections/05_bayesian_pomdp.tex:62-65`: `predictiveBelief`,
  `isProbDist_predictiveBelief`, `bayesNorm`, `bayesUpdate`, `isProbDist_bayesUpdate`,
  `bayesFilterStep`, `isProbDist_bayesFilterStep`, `bayesUpdate_eq_pmf_cond`.
- `sections/06_optimal_governance.tex:38-55` and
  `sections/09_parameterization.tex:1-9`: `GovernanceAppetite`,
  `governanceUtility`, `governanceUtility_of_alpha_eq_zero`,
  `governanceUtility_maximizes_constrained_return`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29406

open Convexity Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### AI Inference Outputs and Executed Recommendations -/

section ExecutionAndAdmissibility

/-- Three-part output `(q_t, u_t^{AI}, c_t)` produced by an AI inference map from an observation:
probabilistic evidence `evidence` over latent states `X`, candidate operational recommendation
`recommendation` in `U`, and self-reported confidence `confidence`. -/
@[ext]
structure AIOutput (X U : Type*) where
  /-- Probabilistic evidence vector `q_t` over latent states. -/
  evidence : X → ℝ
  /-- Candidate operational recommendation `u_t^{AI}`. -/
  recommendation : U
  /-- Self-reported confidence score `c_t`. -/
  confidence : ℝ

/-- Evaluation of an AI inference mechanism `L_θ : O → AIOutput X U` on observation `o`. -/
def aiInfer {O X U : Type*} (L : O → AIOutput X U) (o : O) : AIOutput X U :=
  L o

lemma aiInfer_def {O X U : Type*} (L : O → AIOutput X U) (o : O) : aiInfer L o = L o := by
  rfl

@[simp]
lemma aiInfer_evidence {O X U : Type*} (L : O → AIOutput X U) (o : O) :
    (aiInfer L o).evidence = (L o).evidence := by
  rfl

@[simp]
lemma aiInfer_recommendation {O X U : Type*} (L : O → AIOutput X U) (o : O) :
    (aiInfer L o).recommendation = (L o).recommendation := by
  rfl

@[simp]
lemma aiInfer_confidence {O X U : Type*} (L : O → AIOutput X U) (o : O) :
    (aiInfer L o).confidence = (L o).confidence := by
  rfl

variable {G U : Type*}

/-- Governed executed recommendation `u^{Exec} = α(g) • u^{AI} + (1 - α(g)) • u^{Ref}` blending
the AI candidate recommendation `uAI` and the validated reference recommendation `uRef` via the
delegation weight `α g`. -/
def executedRecommendation [AddCommGroup U] [Module ℝ U] (α : G → ℝ) (g : G) (uAI uRef : U) : U :=
  α g • uAI + (1 - α g) • uRef

lemma executedRecommendation_def [AddCommGroup U] [Module ℝ U] (α : G → ℝ) (g : G)
    (uAI uRef : U) :
    executedRecommendation α g uAI uRef = α g • uAI + (1 - α g) • uRef := by
  rfl

/-- Adaptive-shrinkage representation `u^{Exec} = u^{Ref} + α(g) • (u^{AI} - u^{Ref})` toward the
validated reference recommendation (`appendix/a_proofs.tex:21-25`). -/
theorem executedRecommendation_eq_shrinkage [AddCommGroup U] [Module ℝ U] (α : G → ℝ) (g : G)
    (uAI uRef : U) :
    executedRecommendation α g uAI uRef = uRef + α g • (uAI - uRef) := by
  rw [executedRecommendation, sub_smul, one_smul, smul_sub]
  abel

/-- Displacement of the executed recommendation from the reference recommendation equals
`α(g) • (u^{AI} - u^{Ref})`. -/
@[simp]
theorem executedRecommendation_sub_ref [AddCommGroup U] [Module ℝ U] (α : G → ℝ) (g : G)
    (uAI uRef : U) :
    executedRecommendation α g uAI uRef - uRef = α g • (uAI - uRef) := by
  rw [executedRecommendation_eq_shrinkage, add_sub_cancel_left]

/-- Squared norm deviation from the reference recommendation scales by `α(g)^2`. -/
theorem norm_executedRecommendation_sub_ref_sq [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (α : G → ℝ) (g : G) (uAI uRef : U) :
    ‖executedRecommendation α g uAI uRef - uRef‖ ^ 2 = (α g) ^ 2 * ‖uAI - uRef‖ ^ 2 := by
  rw [executedRecommendation_sub_ref, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Zero delegation weight recovers the validated reference recommendation exactly. -/
theorem executedRecommendation_of_alpha_eq_zero [AddCommGroup U] [Module ℝ U] {α : G → ℝ} {g : G}
    (h0 : α g = 0) (uAI uRef : U) :
    executedRecommendation α g uAI uRef = uRef := by
  simp [executedRecommendation, h0]

/-- Unit delegation weight executes the AI recommendation directly. -/
theorem executedRecommendation_of_alpha_eq_one [AddCommGroup U] [Module ℝ U] {α : G → ℝ} {g : G}
    (h1 : α g = 1) (uAI uRef : U) :
    executedRecommendation α g uAI uRef = uAI := by
  simp [executedRecommendation, h1]

/-- Convex admissibility: whenever `α(g) ∈ [0, 1]` and both `u^{AI}` and `u^{Ref}` belong to a
convex admissible decision set `𝒰`, the governed recommendation `u^{Exec}` belongs to `𝒰`. -/
theorem executedRecommendation_mem_of_convex [AddCommGroup U] [Module ℝ U] {α : G → ℝ} {g : G}
    {𝒰 : Set U} (hα : α g ∈ Set.Icc (0 : ℝ) 1) (h𝒰 : Convex ℝ 𝒰) {uAI uRef : U}
    (huAI : uAI ∈ 𝒰) (huRef : uRef ∈ 𝒰) :
    executedRecommendation α g uAI uRef ∈ 𝒰 := by
  rw [executedRecommendation]
  exact h𝒰 huAI huRef hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel _ _)

/-- Reference consistency and admissibility: the executed
recommendation recovers `u^{Ref}` at `α(g) = 0` and `u^{AI}` at `α(g) = 1`, and preserves any
convex admissible set `𝒰` in a normed real vector space whenever `α(g) ∈ [0, 1]` for all `g`. -/
theorem reference_consistency_and_admissibility [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {α : G → ℝ} (hα : ∀ g, α g ∈ Set.Icc (0 : ℝ) 1) {𝒰 : Set U} (h𝒰 : Convex ℝ 𝒰)
    {uAI uRef : U} (huAI : uAI ∈ 𝒰) (huRef : uRef ∈ 𝒰) (g : G) :
    executedRecommendation α g uAI uRef = α g • uAI + (1 - α g) • uRef ∧
      (α g = 0 → executedRecommendation α g uAI uRef = uRef) ∧
      (α g = 1 → executedRecommendation α g uAI uRef = uAI) ∧
      executedRecommendation α g uAI uRef ∈ 𝒰 :=
  ⟨executedRecommendation_def α g uAI uRef,
    fun h0 ↦ executedRecommendation_of_alpha_eq_zero h0 uAI uRef,
    fun h1 ↦ executedRecommendation_of_alpha_eq_one h1 uAI uRef,
    executedRecommendation_mem_of_convex (hα g) h𝒰 huAI huRef⟩

end ExecutionAndAdmissibility

/-! ### Governance State and Product Measurable Structure -/

section GovernanceState

/-- Seven-component governance state `s_t^G = (b_t, u_t^{AI}, u_t^{Ref}, BaR_t, c_t, τ_t, η_t)`
separating posterior beliefs, AI and reference recommendations, Belief-at-Risk, reported AI
confidence, empirical validation reliability, and auxiliary governance diagnostics. -/
@[ext]
structure GovernanceState (X U Η : Type*) where
  /-- Posterior belief vector `b_t` over latent states `X`. -/
  belief : X → ℝ
  /-- Candidate AI recommendation `u_t^{AI}`. -/
  uAI : U
  /-- Independently validated reference recommendation `u_t^{Ref}`. -/
  uRef : U
  /-- Belief-at-Risk governance diagnostic `BaR_t`. -/
  bar : ℝ
  /-- Self-reported AI confidence `c_t`. -/
  confidence : ℝ
  /-- Validation-history statistical reliability diagnostic `τ_t`. -/
  reliability : ℝ
  /-- Additional validation diagnostics `η_t`. -/
  eta : Η

namespace GovernanceState

variable {X U Η : Type*}

/-- Canonical bijection between `GovernanceState X U Η` and its seven-factor product carrier. -/
def equivTuple (X U Η : Type*) :
    GovernanceState X U Η ≃ (X → ℝ) × U × U × ℝ × ℝ × ℝ × Η where
  toFun s := (s.belief, s.uAI, s.uRef, s.bar, s.confidence, s.reliability, s.eta)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _⟩; rfl

@[simp]
lemma equivTuple_apply (s : GovernanceState X U Η) :
    equivTuple X U Η s = (s.belief, s.uAI, s.uRef, s.bar, s.confidence, s.reliability, s.eta) := by
  rfl

@[simp]
lemma equivTuple_symm_apply (p : (X → ℝ) × U × U × ℝ × ℝ × ℝ × Η) :
    (equivTuple X U Η).symm p =
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩ := by
  rfl

/-- Product measurable space structure on `GovernanceState X U Η` induced along `equivTuple`. -/
instance instMeasurableSpace [MeasurableSpace U] [MeasurableSpace Η] :
    MeasurableSpace (GovernanceState X U Η) :=
  MeasurableSpace.comap (equivTuple X U Η) inferInstance

/-- Measurable equivalence between `GovernanceState X U Η` and its seven-factor product space. -/
def measurableEquivTuple (X U Η : Type*) [MeasurableSpace U] [MeasurableSpace Η] :
    GovernanceState X U Η ≃ᵐ (X → ℝ) × U × U × ℝ × ℝ × ℝ × Η where
  toEquiv := equivTuple X U Η
  measurable_toFun := comap_measurable (equivTuple X U Η)
  measurable_invFun := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    convert ht using 1
    ext p
    simp

lemma measurable_belief [MeasurableSpace U] [MeasurableSpace Η] :
    Measurable (GovernanceState.belief : GovernanceState X U Η → X → ℝ) :=
  measurable_fst.comp (measurableEquivTuple X U Η).measurable

lemma measurable_uAI [MeasurableSpace U] [MeasurableSpace Η] :
    Measurable (GovernanceState.uAI : GovernanceState X U Η → U) :=
  (measurable_fst.comp measurable_snd).comp (measurableEquivTuple X U Η).measurable

lemma measurable_uRef [MeasurableSpace U] [MeasurableSpace Η] :
    Measurable (GovernanceState.uRef : GovernanceState X U Η → U) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
    (measurableEquivTuple X U Η).measurable

lemma measurable_bar [MeasurableSpace U] [MeasurableSpace Η] :
    Measurable (GovernanceState.bar : GovernanceState X U Η → ℝ) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    (measurableEquivTuple X U Η).measurable

lemma measurable_confidence [MeasurableSpace U] [MeasurableSpace Η] :
    Measurable (GovernanceState.confidence : GovernanceState X U Η → ℝ) :=
  (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp
    (measurableEquivTuple X U Η).measurable

lemma measurable_reliability [MeasurableSpace U] [MeasurableSpace Η] :
    Measurable (GovernanceState.reliability : GovernanceState X U Η → ℝ) :=
  (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
    (measurableEquivTuple X U Η).measurable

lemma measurable_eta [MeasurableSpace U] [MeasurableSpace Η] :
    Measurable (GovernanceState.eta : GovernanceState X U Η → Η) :=
  (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
    (measurableEquivTuple X U Η).measurable

/-- Assembling a `GovernanceState` from seven measurable component maps is measurable. -/
lemma measurable_mk {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace Η]
    {b : Ω → X → ℝ} {uAI uRef : Ω → U} {bar conf rel : Ω → ℝ} {eta : Ω → Η}
    (hb : Measurable b) (huAI : Measurable uAI) (huRef : Measurable uRef)
    (hbar : Measurable bar) (hconf : Measurable conf) (hrel : Measurable rel)
    (heta : Measurable eta) :
    Measurable (fun ω ↦ GovernanceState.mk (b ω) (uAI ω) (uRef ω) (bar ω) (conf ω) (rel ω)
      (eta ω)) := by
  have hcomp := (measurableEquivTuple X U Η).symm.measurable.comp
    (hb.prodMk (huAI.prodMk (huRef.prodMk (hbar.prodMk (hconf.prodMk (hrel.prodMk heta))))))
  exact hcomp

/-- Perturbation replacing only the Belief-at-Risk coordinate `BaR_t` of a governance state. -/
def withBaR (s : GovernanceState X U Η) (bar' : ℝ) : GovernanceState X U Η :=
  { s with bar := bar' }

@[simp] lemma withBaR_belief (s : GovernanceState X U Η) (bar' : ℝ) :
    (s.withBaR bar').belief = s.belief := by rfl
@[simp] lemma withBaR_uAI (s : GovernanceState X U Η) (bar' : ℝ) :
    (s.withBaR bar').uAI = s.uAI := by rfl
@[simp] lemma withBaR_uRef (s : GovernanceState X U Η) (bar' : ℝ) :
    (s.withBaR bar').uRef = s.uRef := by rfl
@[simp] lemma withBaR_bar (s : GovernanceState X U Η) (bar' : ℝ) :
    (s.withBaR bar').bar = bar' := by rfl
@[simp] lemma withBaR_confidence (s : GovernanceState X U Η) (bar' : ℝ) :
    (s.withBaR bar').confidence = s.confidence := by rfl
@[simp] lemma withBaR_reliability (s : GovernanceState X U Η) (bar' : ℝ) :
    (s.withBaR bar').reliability = s.reliability := by rfl
@[simp] lemma withBaR_eta (s : GovernanceState X U Η) (bar' : ℝ) :
    (s.withBaR bar').eta = s.eta := by rfl
@[simp] lemma withBaR_self (s : GovernanceState X U Η) : s.withBaR s.bar = s := by
  cases s; rfl

lemma measurable_withBaR [MeasurableSpace U] [MeasurableSpace Η] (s : GovernanceState X U Η) :
    Measurable (fun bar' : ℝ ↦ s.withBaR bar') :=
  measurable_mk measurable_const measurable_const measurable_const measurable_id measurable_const
    measurable_const measurable_const

/-- Confidence-only perturbation replacing `c_t` while holding all other governance state
components fixed. -/
def withConfidence (s : GovernanceState X U Η) (c' : ℝ) : GovernanceState X U Η :=
  { s with confidence := c' }

@[simp] lemma withConfidence_belief (s : GovernanceState X U Η) (c' : ℝ) :
    (s.withConfidence c').belief = s.belief := by rfl
@[simp] lemma withConfidence_uAI (s : GovernanceState X U Η) (c' : ℝ) :
    (s.withConfidence c').uAI = s.uAI := by rfl
@[simp] lemma withConfidence_uRef (s : GovernanceState X U Η) (c' : ℝ) :
    (s.withConfidence c').uRef = s.uRef := by rfl
@[simp] lemma withConfidence_bar (s : GovernanceState X U Η) (c' : ℝ) :
    (s.withConfidence c').bar = s.bar := by rfl
@[simp] lemma withConfidence_confidence (s : GovernanceState X U Η) (c' : ℝ) :
    (s.withConfidence c').confidence = c' := by rfl
@[simp] lemma withConfidence_reliability (s : GovernanceState X U Η) (c' : ℝ) :
    (s.withConfidence c').reliability = s.reliability := by rfl
@[simp] lemma withConfidence_eta (s : GovernanceState X U Η) (c' : ℝ) :
    (s.withConfidence c').eta = s.eta := by rfl
@[simp] lemma withConfidence_self (s : GovernanceState X U Η) :
    s.withConfidence s.confidence = s := by
  cases s; rfl

lemma measurable_withConfidence [MeasurableSpace U] [MeasurableSpace Η]
    (s : GovernanceState X U Η) :
    Measurable (fun c' : ℝ ↦ s.withConfidence c') :=
  measurable_mk measurable_const measurable_const measurable_const measurable_const measurable_id
    measurable_const measurable_const

end GovernanceState

end GovernanceState

/-! ### Latent-State Transition Propagation and Bayesian Filtering -/

section BayesianFiltering

variable {X : Type*} [Fintype X]

/-- Prior predictive belief `Π_t = Pᵀ b_{t-1}` propagating the previous posterior belief `b`
through the Markov transition matrix `P`. -/
def predictiveBelief (P : Matrix X X ℝ) (b : X → ℝ) : X → ℝ :=
  Pᵀ *ᵥ b

lemma predictiveBelief_def (P : Matrix X X ℝ) (b : X → ℝ) :
    predictiveBelief P b = Pᵀ *ᵥ b := by
  rfl

@[simp]
lemma predictiveBelief_apply (P : Matrix X X ℝ) (b : X → ℝ) (j : X) :
    predictiveBelief P b j = ∑ i : X, P i j * b i := by
  simp [predictiveBelief, mulVec, dotProduct]

/-- Under the identity transition matrix, the prior predictive belief equals `b`. -/
@[simp]
theorem predictiveBelief_one [DecidableEq X] (b : X → ℝ) :
    predictiveBelief (1 : Matrix X X ℝ) b = b := by
  simp [predictiveBelief]

/-- Row-stochastic transition matrices preserve discrete probability distributions
`ProbabilityTheory.IsProbDist` (and thus `Convexity.StdSimplex ℝ X`). -/
theorem isProbDist_predictiveBelief [DecidableEq X] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {b : X → ℝ} (hb : IsProbDist b) :
    IsProbDist (predictiveBelief P b) := by
  have hPcol : Pᵀ ∈ Matrix.colStochastic ℝ X :=
    Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hP
  rw [isProbDist_iff]
  refine ⟨fun j ↦ Matrix.nonneg_mulVec_of_mem_colStochastic hPcol hb.nonneg j, ?_⟩
  rw [predictiveBelief_def, Matrix.sum_mulVec_of_mem_colStochastic hPcol, hb.sum_eq_one]

/-- Normalizing marginal likelihood `∑ j, q(j) Π(j)` in Bayes' rule. -/
def bayesNorm (q pi : X → ℝ) : ℝ :=
  ∑ j : X, q j * pi j

lemma bayesNorm_def (q pi : X → ℝ) : bayesNorm q pi = ∑ j : X, q j * pi j := by
  rfl

lemma bayesNorm_nonneg {q pi : X → ℝ} (hq : ∀ j, 0 ≤ q j) (hpi : ∀ j, 0 ≤ pi j) :
    0 ≤ bayesNorm q pi :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq j) (hpi j)

lemma bayesNorm_pos_of_exists {q pi : X → ℝ} (hq : ∀ j, 0 ≤ q j) (hpi : ∀ j, 0 ≤ pi j)
    (hex : ∃ j, 0 < q j ∧ 0 < pi j) : 0 < bayesNorm q pi := by
  rcases hex with ⟨j₀, hqj₀, hpij₀⟩
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hq j) (hpi j))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hqj₀ hpij₀⟩

/-- Bayesian belief update `b_t(i) = q_t(i) Π_t(i) / ∑_j q_t(j) Π_t(j)` incorporating AI
probabilistic evidence `q` into predictive belief `pi`. -/
def bayesUpdate (q pi : X → ℝ) (i : X) : ℝ :=
  q i * pi i / bayesNorm q pi

lemma bayesUpdate_def (q pi : X → ℝ) :
    bayesUpdate q pi = fun i ↦ q i * pi i / bayesNorm q pi := by
  rfl

@[simp]
lemma bayesUpdate_apply (q pi : X → ℝ) (i : X) :
    bayesUpdate q pi i = q i * pi i / bayesNorm q pi := by
  rfl

/-- Composite one-step Bayesian filter combining predictive propagation `Π_t = Pᵀ b_{t-1}` and
likelihood reweighting by `q_t`. -/
def bayesFilterStep (P : Matrix X X ℝ) (q b : X → ℝ) : X → ℝ :=
  bayesUpdate q (predictiveBelief P b)

lemma bayesFilterStep_def (P : Matrix X X ℝ) (q b : X → ℝ) :
    bayesFilterStep P q b = bayesUpdate q (predictiveBelief P b) := by
  rfl

@[simp]
lemma bayesFilterStep_apply (P : Matrix X X ℝ) (q b : X → ℝ) (i : X) :
    bayesFilterStep P q b i =
      q i * predictiveBelief P b i / bayesNorm q (predictiveBelief P b) := by
  rfl

/-- When `q` and `pi` are nonnegative with strictly positive normalizing mass `bayesNorm q pi > 0`,
`bayesUpdate q pi` is a valid probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_bayesUpdate {q pi : X → ℝ} (hq : ∀ i, 0 ≤ q i) (hpi : ∀ i, 0 ≤ pi i)
    (hpos : 0 < bayesNorm q pi) :
    IsProbDist (bayesUpdate q pi) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ div_nonneg (mul_nonneg (hq i) (hpi i)) hpos.le, ?_⟩
  simp only [bayesUpdate_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Equivalent `Convexity.StdSimplex ℝ X` simplex-membership guarantee for `bayesUpdate`. -/
theorem bayesUpdate_mem_range_stdSimplex {q pi : X → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hpi : ∀ i, 0 ≤ pi i) (hpos : 0 < bayesNorm q pi) :
    bayesUpdate q pi ∈ Set.range (fun t : StdSimplex ℝ X ↦ (t.weights : X → ℝ)) :=
  isProbDist_iff_mem_stdSimplex.mp (isProbDist_bayesUpdate hq hpi hpos)

/-- One-step Bayesian filtering preserves `ProbabilityTheory.IsProbDist` whenever the normalizing
mass is strictly positive. -/
theorem isProbDist_bayesFilterStep [DecidableEq X] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {q b : X → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hb : IsProbDist b) (hpos : 0 < bayesNorm q (predictiveBelief P b)) :
    IsProbDist (bayesFilterStep P q b) :=
  isProbDist_bayesUpdate hq (isProbDist_predictiveBelief hP hb).nonneg hpos

/-- Uninformative (constant positive) AI evidence leaves any prior probability distribution
unchanged. -/
theorem bayesUpdate_const {c : ℝ} (hc : 0 < c) {pi : X → ℝ} (hpi : IsProbDist pi) :
    bayesUpdate (fun _ ↦ c) pi = pi := by
  ext i
  have hnorm : bayesNorm (fun _ ↦ c) pi = c := by
    rw [bayesNorm_def, ← Finset.mul_sum, hpi.sum_eq_one, mul_one]
  rw [bayesUpdate_apply, hnorm, mul_div_cancel_left₀ _ hc.ne']

/-- Exact agreement of `bayesUpdate` with discrete conditional probability on a `PMF`: if `prior`
is a probability mass function on `X` and `obsKernel : X → PMF O` is an observation likelihood
kernel with positive marginal observation probability `0 < bayesNorm ...` at `o : O`, then
`bayesUpdate` defines a genuine posterior `PMF X` whose mass at each `i : X` equals the Bayes
conditional probability `(prior i * obsKernel i o) / ∑ j, prior j * obsKernel j o`. -/
theorem bayesUpdate_eq_pmf_cond {O : Type*} (prior : PMF X) (obsKernel : X → PMF O) (o : O)
    (hpos : 0 < bayesNorm (fun i ↦ (obsKernel i o).toReal) (fun i ↦ (prior i).toReal)) :
    ∃ posterior : PMF X,
      (∀ i : X, posterior i = (prior i * obsKernel i o) / ∑ j : X, prior j * obsKernel j o) ∧
      ∀ i : X, (posterior i).toReal =
        bayesUpdate (fun x ↦ (obsKernel x o).toReal) (fun x ↦ (prior x).toReal) i := by
  have hprob : IsProbDist
      (bayesUpdate (fun x ↦ (obsKernel x o).toReal) (fun x ↦ (prior x).toReal)) :=
    isProbDist_bayesUpdate (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hpos
  refine ⟨hprob.toPMF, fun i ↦ ?_, fun i ↦ hprob.toReal_toPMF_apply i⟩
  have hterm : ∀ j : X, prior j * obsKernel j o ≠ ⊤ :=
    fun j ↦ ENNReal.mul_ne_top (PMF.apply_ne_top prior j) (PMF.apply_ne_top (obsKernel j) o)
  have hsum_ne_top : (∑ j : X, prior j * obsKernel j o) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ ↦ hterm j
  have htoReal_sum :
      (∑ j : X, prior j * obsKernel j o).toReal =
        bayesNorm (fun x ↦ (obsKernel x o).toReal) (fun x ↦ (prior x).toReal) := by
    rw [ENNReal.toReal_sum (fun j _ ↦ hterm j), bayesNorm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_comm]
  have hdiv_ne_top : ((prior i * obsKernel i o) / ∑ j : X, prior j * obsKernel j o) ≠ ⊤ := by
    refine ENNReal.div_ne_top (hterm i) ?_
    intro h0
    rw [h0, ENNReal.toReal_zero] at htoReal_sum
    linarith
  rw [hprob.toPMF_apply, bayesUpdate_apply, ← htoReal_sum]
  have hmul : (obsKernel i o).toReal * (prior i).toReal = (prior i * obsKernel i o).toReal := by
    rw [ENNReal.toReal_mul, mul_comm]
  rw [hmul, ← ENNReal.toReal_div, ENNReal.ofReal_toReal hdiv_ne_top]

end BayesianFiltering

/-! ### Governance Appetite, One-Period Governance Utility, and Discounted Objective -/

section GovernanceObjective

/-- Institutional governance-appetite multiplier tuple `(λ_{risk}, λ_{BaR}, λ_{dev}, λ_{int})`
parameterizing operational risk aversion, Belief-at-Risk conservatism, reference-process deviation
aversion, and governance intervention cost (`sections/06_optimal_governance.tex:46-55` and
`sections/09_parameterization.tex:1-9`). -/
@[ext]
structure GovernanceAppetite where
  /-- Operational risk penalty multiplier `λ_{risk}`. -/
  lambdaRisk : ℝ
  /-- Belief-at-Risk delegation penalty multiplier `λ_{BaR}`. -/
  lambdaBaR : ℝ
  /-- Squared reference-deviation penalty multiplier `λ_{dev}`. -/
  lambdaDev : ℝ
  /-- Governance intervention cost multiplier `λ_{int}`. -/
  lambdaInt : ℝ

/-- Lagrangian one-period governance utility:
`r^G(s^G, g) = E[R(u^{Exec})] - λ_{risk} Risk(u^{Exec}) - λ_{BaR} α(g) BaR`
`- λ_{dev} ‖u^{Exec} - u^{Ref}‖^2 - λ_{int} C(g)`. -/
def governanceUtility {G X U Η : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (app : GovernanceAppetite) (α : G → ℝ)
    (expectedReturn : GovernanceState X U Η → U → ℝ)
    (opRisk : GovernanceState X U Η → U → ℝ)
    (intCost : G → ℝ) (s : GovernanceState X U Η) (g : G) : ℝ :=
  let uExec := executedRecommendation α g s.uAI s.uRef
  expectedReturn s uExec - app.lambdaRisk * opRisk s uExec - app.lambdaBaR * α g * s.bar -
    app.lambdaDev * ‖uExec - s.uRef‖ ^ 2 - app.lambdaInt * intCost g

lemma governanceUtility_def {G X U Η : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (app : GovernanceAppetite) (α : G → ℝ)
    (expectedReturn : GovernanceState X U Η → U → ℝ)
    (opRisk : GovernanceState X U Η → U → ℝ)
    (intCost : G → ℝ) (s : GovernanceState X U Η) (g : G) :
    governanceUtility app α expectedReturn opRisk intCost s g =
      expectedReturn s (executedRecommendation α g s.uAI s.uRef) -
        app.lambdaRisk * opRisk s (executedRecommendation α g s.uAI s.uRef) -
        app.lambdaBaR * α g * s.bar -
        app.lambdaDev * ‖executedRecommendation α g s.uAI s.uRef - s.uRef‖ ^ 2 -
        app.lambdaInt * intCost g := by
  rfl

/-- At zero delegated authority (`α(g) = 0`), the Belief-at-Risk penalty and reference-deviation
penalty vanish identically, so elevated `BaR_t` incurs zero direct governance penalty when
authority is not delegated to AI (`sections/06_optimal_governance.tex:59`). -/
theorem governanceUtility_of_alpha_eq_zero {G X U Η : Type*} [SeminormedAddCommGroup U]
    [NormedSpace ℝ U] (app : GovernanceAppetite) {α : G → ℝ} {g : G} (h0 : α g = 0)
    (expectedReturn opRisk : GovernanceState X U Η → U → ℝ) (intCost : G → ℝ)
    (s : GovernanceState X U Η) :
    governanceUtility app α expectedReturn opRisk intCost s g =
      expectedReturn s s.uRef - app.lambdaRisk * opRisk s s.uRef - app.lambdaInt * intCost g := by
  rw [governanceUtility_def, executedRecommendation_of_alpha_eq_zero h0, h0]
  simp

/-- Lagrangian constrained-optimization property (`sections/06_optimal_governance.tex:38-44`): any
governance action `gStar` maximizing `governanceUtility` under nonnegative appetite multipliers
maximizes expected return `E_t[R_{t+1}(u^{Exec})]` among all actions `g` whose operational risk,
delegated Belief-at-Risk exposure `α(g) BaR_t`, squared reference deviation, and intervention cost
do not exceed those of `gStar`. -/
theorem governanceUtility_maximizes_constrained_return {G X U Η : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] {app : GovernanceAppetite}
    (hrisk : 0 ≤ app.lambdaRisk) (hbar : 0 ≤ app.lambdaBaR) (hdev : 0 ≤ app.lambdaDev)
    (hint : 0 ≤ app.lambdaInt) {α : G → ℝ}
    {expectedReturn opRisk : GovernanceState X U Η → U → ℝ} {intCost : G → ℝ}
    {s : GovernanceState X U Η} {gStar g : G}
    (hmax : governanceUtility app α expectedReturn opRisk intCost s g ≤
      governanceUtility app α expectedReturn opRisk intCost s gStar)
    (h_op : opRisk s (executedRecommendation α g s.uAI s.uRef) ≤
      opRisk s (executedRecommendation α gStar s.uAI s.uRef))
    (h_bar : α g * s.bar ≤ α gStar * s.bar)
    (h_dev : ‖executedRecommendation α g s.uAI s.uRef - s.uRef‖ ^ 2 ≤
      ‖executedRecommendation α gStar s.uAI s.uRef - s.uRef‖ ^ 2)
    (h_int : intCost g ≤ intCost gStar) :
    expectedReturn s (executedRecommendation α g s.uAI s.uRef) ≤
      expectedReturn s (executedRecommendation α gStar s.uAI s.uRef) := by
  simp only [governanceUtility_def] at hmax
  have h1 : app.lambdaRisk * opRisk s (executedRecommendation α g s.uAI s.uRef) ≤
      app.lambdaRisk * opRisk s (executedRecommendation α gStar s.uAI s.uRef) :=
    mul_le_mul_of_nonneg_left h_op hrisk
  have h2 : app.lambdaBaR * α g * s.bar ≤ app.lambdaBaR * α gStar * s.bar := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h_bar hbar
  have h3 : app.lambdaDev * ‖executedRecommendation α g s.uAI s.uRef - s.uRef‖ ^ 2 ≤
      app.lambdaDev * ‖executedRecommendation α gStar s.uAI s.uRef - s.uRef‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h_dev hdev
  have h4 : app.lambdaInt * intCost g ≤ app.lambdaInt * intCost gStar :=
    mul_le_mul_of_nonneg_left h_int hint
  linarith

/-- Finite-horizon discounted expected governance objective:
`E[∑_{t=0}^T γ^t r_G(s_t^G, π_G(s_t^G))]` on a probability space `(Ω, P)`. -/
def discountedGovernanceObjective {Ω S G : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (γ : ℝ) (rG : S → G → ℝ) (T : ℕ) (sPath : ℕ → Ω → S) (πG : S → G) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.range (T + 1), γ ^ t * rG (sPath t ω) (πG (sPath t ω)) ∂μ

lemma discountedGovernanceObjective_def {Ω S G : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (γ : ℝ) (rG : S → G → ℝ) (T : ℕ) (sPath : ℕ → Ω → S) (πG : S → G) :
    discountedGovernanceObjective μ γ rG T sPath πG =
      ∫ ω, ∑ t ∈ Finset.range (T + 1), γ ^ t * rG (sPath t ω) (πG (sPath t ω)) ∂μ := by
  rfl

end GovernanceObjective

end Papers.arxiv_2606_29406

end
