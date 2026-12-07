module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Lo Bianco, Willem van Jaarsveld,
   Jeroen Middelhuis, Luca Begnardi, Remco Dijkman, "Automated decision-making for dynamic task
   assignment at scale", arXiv:2504.19933 (v1), https://arxiv.org/abs/2504.19933. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy

/-!
# Observation Markov Decision Process and Trajectory Value Functions

Formalizes Section 4.1 and the MDP value-function equations of Section 4.3 of `arXiv:2504.19933v1`
(*DTAP as a Markov Decision Process* and *Actor and Critic Neural Networks*) under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers (`ProbabilityTheory.MDP`, `PMF`, and
`MeasureTheory.Measure`):

- **Observation MDP**: tuple `ObservationMDP (O, A, P, R, γ)` with discount factor `γ ∈ [0, 1]`
  (Definition 4.1).
- **Trajectory state- and action-value functions**: genuine Ionescu–Tulcea trajectory expectations
  `ObservationMDP.valueFunction` (`V^π(o)`, Eq. (2)) and
  `ObservationMDP.actionValueFunction` (`Q^π(o, a)`, Eq. (1)), defined
  via `ProbabilityTheory.MDP.trajMeasure` and `forceFirstAction`.
- **Countable-space `0 ≤ γ ≤ 1` Bellman equations**: exact `tsum` Bellman decompositions
  `ObservationMDP.actionValueFunction_eq_reward_add_discount_tsum` and
  `ObservationMDP.valueFunction_eq_tsum_actionValueFunction` on arbitrary `[Countable O]` and
  `[Countable A]` for any `0 ≤ γ ≤ 1` under `ObservationMDP.HasSummableReturn` (together with
  `counterexample_unbounded_gamma_one_bellman_ne` demonstrating necessity of a convergence
  condition at `γ = 1`).
- **Finite-space Banach fixed-point identifications (`γ < 1`)**: exact one-step Bellman identity
  `Q^π(o, a) = R(o, a) + γ ∑_{o'} P(o' | o, a) V^π(o')`, action-averaging law
  `V^π(o) = ∑_a π(a | o) Q^π(o, a)`, and coincidences with `ProbabilityTheory.randPolicyValue`,
  `ProbabilityTheory.bellmanActionVal`, and `ProbabilityTheory.policyValue` for `γ < 1`.

## Main declarations

- `Papers.arxiv_2504_19933.ObservationMDP`, `Papers.arxiv_2504_19933.forceFirstAction`.
- `Papers.arxiv_2504_19933.ObservationMDP.valueFunction`,
  `Papers.arxiv_2504_19933.ObservationMDP.actionValueFunction`,
  `Papers.arxiv_2504_19933.ObservationMDP.HasSummableReturn`.
- `Papers.arxiv_2504_19933.ObservationMDP.actionValueFunction_eq_reward_add_discount_tsum`,
  `Papers.arxiv_2504_19933.ObservationMDP.valueFunction_eq_tsum_actionValueFunction`,
  `Papers.arxiv_2504_19933.counterexample_unbounded_gamma_one_bellman_ne`,
  `Papers.arxiv_2504_19933.exists_gamma_one_bellman_witness`.
- `Papers.arxiv_2504_19933.ObservationMDP.valueFunction_eq_randPolicyValue`,
  `Papers.arxiv_2504_19933.ObservationMDP.actionValueFunction_eq_reward_add_discount_sum`,
  `Papers.arxiv_2504_19933.ObservationMDP.actionValueFunction_eq_bellmanActionVal`,
  `Papers.arxiv_2504_19933.ObservationMDP.valueFunction_eq_sum_actionValueFunction`,
  `Papers.arxiv_2504_19933.ObservationMDP.valueFunction_pure_eq_actionValueFunction`,
  `Papers.arxiv_2504_19933.ObservationMDP.valueFunction_pure_eq_policyValue`,
  `Papers.arxiv_2504_19933.ObservationMDP.actionValueFunction_pure_eq_policyValue`.

## Source correspondence

Corresponds to `04_method.tex` (`arXiv:2504.19933v1`, L16–52,
L107–120):
- Definition 4.1 (`04_method.tex:21-31`): `ObservationMDP`.
- Eq. (1)–(2) (`04_method.tex:109-120`):
  `forceFirstAction`, `ObservationMDP.valueFunction`, `ObservationMDP.actionValueFunction`, and
  the Bellman / fixed-point theorems.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

universe u v

/-! ### 1. Observation MDP and Trajectory Value Functions (Definition 4.1, Eq. (1)–(2)) -/

/-- Observation-based Markov Decision Process tuple `(O, A, P, R, γ)` with observation space `O`,
action space `A`, transition kernel `P( · | o, a)`, immediate reward `R(o, a)`, and discount
factor `γ ∈ [0, 1]`. -/
@[ext]
structure ObservationMDP (O : Type u) (A : Type v) where
  /-- State-transition probability kernel `P( · | o, a) : PMF O`. -/
  trans : O → A → PMF O
  /-- Immediate reward `R(o, a)` received after taking action `a` in observation `o`. -/
  reward : O → A → ℝ
  /-- Discount factor `γ` weighting future rewards. -/
  discount : ℝ
  /-- Nonnegativity `0 ≤ γ` of the discount factor. -/
  discount_nonneg : 0 ≤ discount
  /-- Upper bound `γ ≤ 1` of the discount factor. -/
  discount_le_one : discount ≤ 1

/-- History-dependent policy playing `PMF.pure a₀` at `t = 0` and following stationary policy `π`
on `h.lastState` at every subsequent step `t + 1`. -/
def forceFirstAction {O A : Type u}
    (π : MDP.StationaryPolicy O A) (a₀ : A) : MDP.HistoryPolicy O A
  | 0, _ => PMF.pure a₀
  | _ + 1, h => π h.lastState

@[simp, grind =] lemma forceFirstAction_zero {O A : Type u}
    (π : MDP.StationaryPolicy O A) (a₀ : A) (h : MDP.History O A 0) :
    forceFirstAction π a₀ 0 h = PMF.pure a₀ := by rfl

@[simp, grind =] lemma forceFirstAction_succ {O A : Type u}
    (π : MDP.StationaryPolicy O A) (a₀ : A) (t : ℕ) (h : MDP.History O A (t + 1)) :
    forceFirstAction π a₀ (t + 1) h = π h.lastState := by rfl

section PurePrefixHelpers

private def histStagePair {O A : Type u} (t : ℕ) (H : MDP.History O A (t + 1)) : O × A :=
  (MDP.History.lastState H.1, H.2.1)

private lemma lastState_trajToHistory {O A : Type u} :
    ∀ (t : ℕ) (ω : ℕ → O × A), (MDP.trajToHistory t ω).lastState = (ω t).1
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma histStagePair_trajToHistory {O A : Type u} (t : ℕ) (ω : ℕ → O × A) :
    histStagePair t (MDP.trajToHistory (t + 1) ω) = ω t := by
  simp [histStagePair, lastState_trajToHistory]

private lemma pure_map_eq {α β : Type*} (a : α) (f : α → β) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  rw [← PMF.bind_pure_comp, PMF.pure_bind]
  rfl

private lemma map_prefixPMF_succ {O A : Type u} {β : Type*}
    (P : O → A → PMF O) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ)
    (f : MDP.History O A (t + 1) → β) :
    (MDP.prefixPMF P π_hist o (t + 1)).map f =
      (MDP.prefixPMF P π_hist o t).bind fun h ↦
        (π_hist t h).bind fun a ↦ (P h.lastState a).map fun o' ↦ f (h, a, o') := by
  rw [MDP.prefixPMF_succ]
  refine (@PMF.map_bind (MDP.History O A t) (MDP.History O A (t + 1)) β
    (MDP.prefixPMF P π_hist o t)
    (fun h ↦ (π_hist t h).bind fun a ↦ (P h.lastState a).map fun o' ↦ (h, a, o')) f).trans ?_
  refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
  refine (@PMF.map_bind A (MDP.History O A (t + 1)) β (π_hist t h)
    (fun a ↦ (P h.lastState a).map fun o' ↦ (h, a, o')) f).trans ?_
  refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
  exact @PMF.map_comp O (MDP.History O A (t + 1)) β (fun o' ↦ (h, a, o')) (P h.lastState a) f

private lemma map_histStagePair_prefixPMF_succ {O A : Type u}
    (P : O → A → PMF O) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ) :
    (MDP.prefixPMF P π_hist o (t + 1)).map (histStagePair t) =
      (MDP.prefixPMF P π_hist o t).bind fun h ↦
        (π_hist t h).map fun a ↦ (h.lastState, a) := by
  rw [map_prefixPMF_succ]
  refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
  rw [← PMF.bind_pure_comp]
  exact PMF.bind_const (P h.lastState a) (PMF.pure (h.lastState, a))

private lemma map_lastState_prefixPMF_succ {O A : Type u}
    (P : O → A → PMF O) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ) :
    (MDP.prefixPMF P π_hist o (t + 1)).map MDP.History.lastState =
      (MDP.prefixPMF P π_hist o t).bind fun h ↦
        (π_hist t h).bind fun a ↦ P h.lastState a := by
  rw [map_prefixPMF_succ]
  refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
  have hid : (fun o' : O ↦ MDP.History.lastState (t := t + 1) (h, a, o')) = id :=
    funext fun o' ↦ MDP.History.lastState_succ h a o'
  rw [hid, PMF.map_id]

private lemma map_lastState_forceFirstAction {O A : Type u}
    (P : O → A → PMF O) (π : MDP.StationaryPolicy O A) (o : O) (a₀ : A) :
    ∀ m : ℕ,
      (MDP.prefixPMF P (forceFirstAction π a₀) o (m + 1)).map MDP.History.lastState =
        (P o a₀).bind fun o' ↦
          (MDP.prefixPMF P π.toHistoryPolicy o' m).map MDP.History.lastState
  | 0 => by
      let h₀ : MDP.History O A 0 := o
      rw [map_lastState_prefixPMF_succ, MDP.prefixPMF_zero]
      refine (PMF.pure_bind h₀ (fun h : MDP.History O A 0 ↦
        (forceFirstAction π a₀ 0 h).bind fun a ↦ P h.lastState a)).trans ?_
      rw [forceFirstAction_zero, PMF.pure_bind, MDP.History.lastState_zero]
      symm
      refine Eq.trans (congrArg (PMF.bind (P o a₀)) (funext fun o' ↦ ?_)) (PMF.bind_pure _)
      let h₀' : MDP.History O A 0 := o'
      rw [MDP.prefixPMF_zero]
      exact (pure_map_eq h₀' MDP.History.lastState).trans
        (congrArg PMF.pure (MDP.History.lastState_zero o'))
  | m + 1 => by
      have step : ∀ (k : ℕ) (π_h : MDP.HistoryPolicy O A) (x : O),
          (∀ h : MDP.History O A k, π_h k h = π h.lastState) →
          (MDP.prefixPMF P π_h x (k + 1)).map MDP.History.lastState =
            ((MDP.prefixPMF P π_h x k).map MDP.History.lastState).bind
              fun s ↦ (π s).bind fun a ↦ P s a := fun k π_h x hpol ↦ by
        rw [map_lastState_prefixPMF_succ, PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun h ↦ by simp [hpol h])
      rw [step (m + 1) (forceFirstAction π a₀) o (fun _ ↦ rfl),
        map_lastState_forceFirstAction P π o a₀ m, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun o' ↦
        (step m π.toHistoryPolicy o' (fun _ ↦ rfl)).symm)

private lemma map_histStagePair_forceFirstAction_succ {O A : Type u}
    (P : O → A → PMF O) (π : MDP.StationaryPolicy O A) (o : O) (a₀ : A) (m : ℕ) :
    (MDP.prefixPMF P (forceFirstAction π a₀) o (m + 2)).map (histStagePair (m + 1)) =
      (P o a₀).bind fun o' ↦
        (MDP.prefixPMF P π.toHistoryPolicy o' (m + 1)).map (histStagePair m) := by
  have step : ∀ (k : ℕ) (π_h : MDP.HistoryPolicy O A) (x : O),
      (∀ h : MDP.History O A k, π_h k h = π h.lastState) →
      (MDP.prefixPMF P π_h x (k + 1)).map (histStagePair k) =
        ((MDP.prefixPMF P π_h x k).map MDP.History.lastState).bind
          fun s ↦ (π s).map fun a ↦ (s, a) := fun k π_h x hpol ↦ by
    rw [map_histStagePair_prefixPMF_succ, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun h ↦ by simp [hpol h])
  rw [step (m + 1) (forceFirstAction π a₀) o (fun _ ↦ rfl),
    map_lastState_forceFirstAction P π o a₀ m, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun o' ↦
    (step m π.toHistoryPolicy o' (fun _ ↦ rfl)).symm)

private lemma sum_toReal_bind_mul_fin {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    ∑ b : β, ((p.bind q) b).toReal * f b =
      ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * f b := by
  have hcoord : ∀ b : β, ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hcoord, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _

private lemma stageRewardBound {O A : Type*} [Finite O] [Finite A] (R : O → A → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ o a, |R o a| ≤ B := by
  cases nonempty_fintype O; cases nonempty_fintype A
  exact ⟨∑ o : O, ∑ a : A, |R o a|,
    Finset.sum_nonneg fun o _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg (R o a),
    fun o a ↦
      (Finset.single_le_sum (fun a' _ ↦ abs_nonneg (R o a')) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (fun o' _ ↦
          Finset.sum_nonneg fun a' _ ↦ abs_nonneg (R o' a')) (Finset.mem_univ o))⟩

private lemma summable_stageExpectation {O A : Type u} [Fintype O] [Fintype A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π_hist : MDP.HistoryPolicy O A) (o : O) :
    Summable (fun t : ℕ ↦ M.discount ^ t *
      ∑ sa : O × A,
        (((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)) sa).toReal *
          M.reward sa.1 sa.2) := by
  obtain ⟨B, _, hR⟩ := stageRewardBound M.reward
  refine ((summable_geometric_of_lt_one M.discount_nonneg hγ₁).mul_right B).of_norm_bounded
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    (pow_nonneg M.discount_nonneg t)
  simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (Finset.sum_le_sum fun sa _ ↦
    mul_le_mul_of_nonneg_left (hR sa.1 sa.2) ENNReal.toReal_nonneg).trans_eq
      (by
        have hsum : ∑ sa, ((PMF.map (histStagePair t)
            (MDP.prefixPMF M.trans π_hist o (t + 1))) sa).toReal = 1 :=
          (PMF.isProbDist_toProbDist _).sum_eq_one
        rw [← Finset.sum_mul, hsum, one_mul])

end PurePrefixHelpers

section ObservationMDPValues

variable {O A : Type u} [MeasurableSpace O] [MeasurableSpace A]
  [MeasurableSingletonClass O] [MeasurableSingletonClass A]

/-- State-value function `V^π(o) = E[∑_{t=0}^∞ γ^t R(o_t, a_t) | o_0 = o, π]` defined as the
trajectory expectation of `MDP.discountedReturn` under `MDP.trajMeasure`. -/
def ObservationMDP.valueFunction [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) : ℝ :=
  ∫ ω, MDP.discountedReturn M.reward M.discount ω
    ∂(MDP.trajMeasure M.trans π.toHistoryPolicy o)

lemma ObservationMDP.valueFunction_def [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) :
    M.valueFunction π = fun o ↦
      ∫ ω, MDP.discountedReturn M.reward M.discount ω
        ∂(MDP.trajMeasure M.trans π.toHistoryPolicy o) := by rfl

@[simp, grind =] lemma ObservationMDP.valueFunction_apply [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) :
    M.valueFunction π o =
      ∫ ω, MDP.discountedReturn M.reward M.discount ω
        ∂(MDP.trajMeasure M.trans π.toHistoryPolicy o) := by rfl

/-- Action-value function `Q^π(o, a) = E[∑_{t=0}^∞ γ^t R(o_t, a_t) | o_0 = o, a_0 = a, π]`
defined as the trajectory expectation under `forceFirstAction π a` starting at `o`. -/
def ObservationMDP.actionValueFunction [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) (a : A) : ℝ :=
  ∫ ω, MDP.discountedReturn M.reward M.discount ω
    ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o)

lemma ObservationMDP.actionValueFunction_def [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) :
    M.actionValueFunction π = fun o a ↦
      ∫ ω, MDP.discountedReturn M.reward M.discount ω
        ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) := by rfl

@[simp, grind =] lemma ObservationMDP.actionValueFunction_apply [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) (a : A) :
    M.actionValueFunction π o a =
      ∫ ω, MDP.discountedReturn M.reward M.discount ω
        ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) := by rfl

private lemma map_eval_trajMeasure_eq_prefixPMF [Countable O] [Countable A]
    (P : O → A → PMF O) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ) :
    (MDP.trajMeasure P π_hist o).map (fun ω ↦ ω t) =
      ((MDP.prefixPMF P π_hist o (t + 1)).map (histStagePair t)).toMeasure := by
  have hmeas : Measurable (histStagePair (O := O) (A := A) t) := measurable_of_countable _
  have hcomp : (fun ω : ℕ → O × A ↦ ω t) = histStagePair t ∘ MDP.trajToHistory (t + 1) :=
    funext fun ω ↦ (histStagePair_trajToHistory t ω).symm
  rw [hcomp, ← Measure.map_map hmeas (MDP.measurable_trajToHistory (t + 1)),
    MDP.map_trajMeasure_eq_prefixPMF P π_hist o (t + 1),
    ← PMF.toMeasure_map (histStagePair t) (MDP.prefixPMF P π_hist o (t + 1)) hmeas]

private lemma integral_discountedReturn_eq_tsum [Fintype O] [Fintype A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π_hist : MDP.HistoryPolicy O A) (o : O) :
    ∫ ω, MDP.discountedReturn M.reward M.discount ω ∂(MDP.trajMeasure M.trans π_hist o) =
      ∑' t : ℕ, M.discount ^ t *
        ∑ sa : O × A,
          (((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)) sa).toReal *
            M.reward sa.1 sa.2 := by
  obtain ⟨B, hB₀, hR⟩ := stageRewardBound M.reward
  let μ := MDP.trajMeasure M.trans π_hist o
  have haes : ∀ t : ℕ,
      AEStronglyMeasurable
        (fun ω : ℕ → O × A ↦ M.discount ^ t * M.reward (ω t).1 (ω t).2) μ := fun t ↦
    (measurable_const.mul ((measurable_of_countable (Function.uncurry M.reward)).comp
      (measurable_pi_apply t))).aestronglyMeasurable
  have hne : ∑' t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ ∂μ ≠ ∞ := by
    have hle : ∀ t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ ∂μ ≤
        ENNReal.ofReal (M.discount ^ t * B) := fun t ↦ by
      have hpt : ∀ ω : ℕ → O × A, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ ≤
          ENNReal.ofReal (M.discount ^ t * B) := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hR _ _) (pow_nonneg M.discount_nonneg t))
      exact (lintegral_mono hpt).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    have hsum_enn : (∑' t : ℕ, ENNReal.ofReal (M.discount ^ t * B)) =
        ENNReal.ofReal (∑' t : ℕ, M.discount ^ t * B) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg M.discount_nonneg t) hB₀)
        ((summable_geometric_of_lt_one M.discount_nonneg hγ₁).mul_right B)).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne ((tsum_le_tsum hle).trans_eq hsum_enn)
  rw [MDP.discountedReturn_def, integral_tsum haes hne]
  refine tsum_congr fun t ↦ ?_
  have hmeas : Measurable (fun sa : O × A ↦ M.discount ^ t * M.reward sa.1 sa.2) :=
    measurable_of_countable _
  have hmap : ∫ ω, M.discount ^ t * M.reward (ω t).1 (ω t).2 ∂μ =
      ∫ sa : O × A, M.discount ^ t * M.reward sa.1 sa.2
        ∂(((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)).toMeasure) := by
    rw [← map_eval_trajMeasure_eq_prefixPMF M.trans π_hist o t,
      integral_map (measurable_pi_apply t).aemeasurable hmeas.aestronglyMeasurable]
  rw [hmap, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On finite observation and action spaces with `γ < 1`, `M.valueFunction π` coincides with the
Banach fixed point `ProbabilityTheory.randPolicyValue`. -/
theorem ObservationMDP.valueFunction_eq_randPolicyValue [Fintype O] [Fintype A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π : MDP.StationaryPolicy O A) (o : O) :
    M.valueFunction π o = randPolicyValue M.trans M.reward M.discount_nonneg hγ₁ π o :=
  MDP.integral_discountedReturn_stationary_eq_randPolicyValue
    M.trans M.reward M.discount_nonneg hγ₁ π o

/-- One-step Bellman decomposition `Q^π(o, a) = R(o, a) + γ ∑_{o'} P(o' | o, a) V^π(o')` of the
trajectory action-value function. -/
theorem ObservationMDP.actionValueFunction_eq_reward_add_discount_sum [Fintype O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π : MDP.StationaryPolicy O A) (o : O) (a : A) :
    M.actionValueFunction π o a =
      M.reward o a + M.discount * ∑ o' : O, (M.trans o a o').toReal * M.valueFunction π o' := by
  cases nonempty_fintype A
  classical
  let gStat : O → ℕ → ℝ := fun o' m ↦
    ∑ sa : O × A,
      (((MDP.prefixPMF M.trans π.toHistoryPolicy o' (m + 1)).map (histStagePair m)) sa).toReal *
        M.reward sa.1 sa.2
  rw [M.actionValueFunction_apply, integral_discountedReturn_eq_tsum M hγ₁ (forceFirstAction π a) o,
    (summable_stageExpectation M hγ₁ (forceFirstAction π a) o).tsum_eq_zero_add,
    pow_zero, one_mul]
  have hzero : ∑ sa : O × A,
      (((MDP.prefixPMF M.trans (forceFirstAction π a) o 1).map (histStagePair 0)) sa).toReal *
        M.reward sa.1 sa.2 = M.reward o a := by
    have hp0 : (MDP.prefixPMF M.trans (forceFirstAction π a) o 1).map (histStagePair 0) =
        PMF.pure (o, a) := by
      let h₀ : MDP.History O A 0 := o
      rw [map_histStagePair_prefixPMF_succ, MDP.prefixPMF_zero]
      refine (PMF.pure_bind h₀ (fun h : MDP.History O A 0 ↦
        (forceFirstAction π a 0 h).map fun a' ↦ (h.lastState, a'))).trans ?_
      rw [forceFirstAction_zero, pure_map_eq]
      exact congrArg (fun x ↦ PMF.pure (x, a)) (MDP.History.lastState_zero o)
    rw [hp0]
    simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  have hsucc : ∀ m : ℕ,
      ∑ sa : O × A, (((MDP.prefixPMF M.trans (forceFirstAction π a) o (m + 2)).map
          (histStagePair (m + 1))) sa).toReal * M.reward sa.1 sa.2 =
        ∑ o' : O, (M.trans o a o').toReal * gStat o' m := fun m ↦ by
    rw [map_histStagePair_forceFirstAction_succ, sum_toReal_bind_mul_fin]
  rw [hzero]; congr 1
  simp_rw [hsucc, pow_succ', mul_assoc]; rw [tsum_mul_left]; congr 1
  have hterm : (fun m : ℕ ↦ M.discount ^ m * ∑ o' : O, (M.trans o a o').toReal * gStat o' m) =
      fun m : ℕ ↦ ∑ o' : O, (M.trans o a o').toReal * (M.discount ^ m * gStat o' m) := by
    ext m; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm, Summable.tsum_finsetSum (fun o' _ ↦
    (summable_stageExpectation M hγ₁ π.toHistoryPolicy o').mul_left (M.trans o a o').toReal)]
  refine Finset.sum_congr rfl fun o' _ ↦ ?_
  rw [tsum_mul_left, M.valueFunction_apply,
    integral_discountedReturn_eq_tsum M hγ₁ π.toHistoryPolicy o']

/-- Identification of `M.actionValueFunction π` with `ProbabilityTheory.bellmanActionVal`
evaluated on `M.valueFunction π`. -/
theorem ObservationMDP.actionValueFunction_eq_bellmanActionVal [Fintype O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π : MDP.StationaryPolicy O A) (o : O) (a : A) :
    M.actionValueFunction π o a =
      bellmanActionVal M.trans M.reward M.discount (M.valueFunction π) o a := by
  rw [M.actionValueFunction_eq_reward_add_discount_sum hγ₁ π o a, bellmanActionVal_def]

/-- Action-averaging relation `V^π(o) = ∑_a π(a | o) Q^π(o, a)` between state and action values. -/
theorem ObservationMDP.valueFunction_eq_sum_actionValueFunction [Finite O] [Fintype A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π : MDP.StationaryPolicy O A) (o : O) :
    M.valueFunction π o = ∑ a : A, (π o a).toReal * M.actionValueFunction π o a := by
  cases nonempty_fintype O
  simp_rw [M.actionValueFunction_eq_bellmanActionVal hγ₁ π o, ← randPolicyBellmanOp_apply,
    funext (M.valueFunction_eq_randPolicyValue hγ₁ π)]
  exact (congr_fun
    (randPolicyBellmanOp_randPolicyValue M.trans M.reward M.discount_nonneg hγ₁ π) o).symm

/-- Under a deterministic stationary policy `o' ↦ PMF.pure (π_det o')`, `V^π(o)` equals
`Q^π(o, π_det(o))`. -/
theorem ObservationMDP.valueFunction_pure_eq_actionValueFunction [Countable O] [Countable A]
    (M : ObservationMDP O A) (π_det : O → A) (o : O) :
    M.valueFunction (fun o' ↦ PMF.pure (π_det o')) o =
      M.actionValueFunction (fun o' ↦ PMF.pure (π_det o')) o (π_det o) := by
  let π : MDP.StationaryPolicy O A := fun o' ↦ PMF.pure (π_det o')
  have htraj : MDP.trajMeasure M.trans π.toHistoryPolicy o =
      MDP.trajMeasure M.trans (forceFirstAction π (π_det o)) o := by
    rw [MDP.trajMeasure_def, MDP.trajMeasure_def]; congr 1
  rw [M.valueFunction_apply, M.actionValueFunction_apply, htraj]

/-- Under a deterministic stationary policy `o' ↦ PMF.pure (π_det o')` on finite spaces with
`γ < 1`, `M.valueFunction` equals `ProbabilityTheory.policyValue`. -/
theorem ObservationMDP.valueFunction_pure_eq_policyValue [Fintype O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1) (π_det : O → A) (o : O) :
    M.valueFunction (fun o' ↦ PMF.pure (π_det o')) o =
      policyValue M.trans M.reward M.discount_nonneg hγ₁ π_det o := by
  cases nonempty_fintype A
  rw [M.valueFunction_eq_randPolicyValue hγ₁,
    congr_fun (randPolicyValue_pure M.trans M.reward M.discount_nonneg hγ₁ π_det) o]

/-- Under a deterministic stationary policy `o' ↦ PMF.pure (π_det o')` on finite spaces with
`γ < 1`, `Q^π(o, π_det(o))` equals `ProbabilityTheory.policyValue`. -/
theorem ObservationMDP.actionValueFunction_pure_eq_policyValue [Fintype O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1) (π_det : O → A) (o : O) :
    M.actionValueFunction (fun o' ↦ PMF.pure (π_det o')) o (π_det o) =
      policyValue M.trans M.reward M.discount_nonneg hγ₁ π_det o := by
  rw [← M.valueFunction_pure_eq_actionValueFunction π_det o,
    M.valueFunction_pure_eq_policyValue hγ₁ π_det o]

end ObservationMDPValues

/-! ### 2. Countable-Space `0 ≤ γ ≤ 1` Bellman Equations (`04_method.tex:109-120`) -/

section CountableBellman

variable {O A : Type u} [MeasurableSpace O] [MeasurableSpace A]
  [MeasurableSingletonClass O] [MeasurableSingletonClass A]

/-- Absolute-integrability / Fubini–Tonelli convergence condition for the infinite-horizon
discounted return series on arbitrary countable spaces and `0 ≤ γ ≤ 1`. -/
def ObservationMDP.HasSummableReturn [Countable O] [Countable A]
    (M : ObservationMDP O A) (π_hist : MDP.HistoryPolicy O A) (o : O) : Prop :=
  ∑' t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
    ∂(MDP.trajMeasure M.trans π_hist o) ≠ ∞

lemma ObservationMDP.hasSummableReturn_def [Countable O] [Countable A]
    (M : ObservationMDP O A) (π_hist : MDP.HistoryPolicy O A) (o : O) :
    M.HasSummableReturn π_hist o ↔
      ∑' t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
        ∂(MDP.trajMeasure M.trans π_hist o) ≠ ∞ := by rfl

/-- On finite observation and action spaces with `γ < 1`, `HasSummableReturn` holds
unconditionally. -/
theorem ObservationMDP.hasSummableReturn_of_finite [Finite O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π_hist : MDP.HistoryPolicy O A) (o : O) :
    M.HasSummableReturn π_hist o := by
  cases nonempty_fintype O
  cases nonempty_fintype A
  obtain ⟨B, hB₀, hR⟩ := stageRewardBound M.reward
  let μ := MDP.trajMeasure M.trans π_hist o
  have hle : ∀ t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ ∂μ ≤
      ENNReal.ofReal (M.discount ^ t * B) := fun t ↦ by
    have hpt : ∀ ω : ℕ → O × A, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ ≤
        ENNReal.ofReal (M.discount ^ t * B) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hR _ _) (pow_nonneg M.discount_nonneg t))
    exact (lintegral_mono hpt).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hsum_enn : (∑' t : ℕ, ENNReal.ofReal (M.discount ^ t * B)) =
      ENNReal.ofReal (∑' t : ℕ, M.discount ^ t * B) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg M.discount_nonneg t) hB₀)
      ((summable_geometric_of_lt_one M.discount_nonneg hγ₁).mul_right B)).symm
  exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne ((tsum_le_tsum hle).trans_eq hsum_enn)

private lemma lintegral_enorm_toMeasure_pmf {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (p : PMF α) (g : α → ℝ) :
    ∫⁻ x, ‖g x‖ₑ ∂p.toMeasure = ∑' x : α, p x * ‖g x‖ₑ := by
  classical
  have hfun : (fun x : α ↦ ‖g x‖ₑ) =
      fun y ↦ ∑' x : α, Set.indicator {x} (fun z ↦ ‖g z‖ₑ) y := funext fun y ↦ by
    rw [← tsum_ite_eq y (fun _ ↦ ‖g y‖ₑ)]
    exact tsum_congr fun x ↦ by by_cases h : x = y <;> simp [h]
  conv_lhs => rw [hfun]
  rw [lintegral_tsum (fun x ↦
    ((measurable_of_countable _).indicator (measurableSet_singleton x)).aemeasurable)]
  refine tsum_congr fun x ↦ ?_
  rw [lintegral_indicator (measurableSet_singleton x), lintegral_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), mul_comm]

private lemma integral_toMeasure_pmf {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (p : PMF α) (g : α → ℝ)
    (hg : ∫⁻ x, ‖g x‖ₑ ∂p.toMeasure ≠ ∞) :
    ∫ x, g x ∂p.toMeasure = ∑' x : α, (p x).toReal * g x := by
  classical
  have hfun : g = fun y ↦ ∑' x : α, Set.indicator {x} g y := funext fun y ↦ by
    rw [← tsum_ite_eq y (fun _ ↦ g y)]
    exact tsum_congr fun x ↦ by by_cases h : x = y <;> simp [h]
  have hne : ∑' x : α, ∫⁻ y, ‖Set.indicator {x} g y‖ₑ ∂p.toMeasure ≠ ∞ := by
    have hnorm : ∀ x : α, ∫⁻ y, ‖Set.indicator {x} g y‖ₑ ∂p.toMeasure = p x * ‖g x‖ₑ := fun x ↦ by
      have hind : (fun y ↦ ‖Set.indicator {x} g y‖ₑ) =
          Set.indicator {x} (fun z ↦ ‖g z‖ₑ) := by
        ext y; by_cases hy : y = x <;> simp [hy]
      rw [hind, lintegral_indicator (measurableSet_singleton x), lintegral_singleton,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), mul_comm]
    simp_rw [hnorm, ← lintegral_enorm_toMeasure_pmf]
    exact hg
  conv_lhs => rw [hfun]
  rw [integral_tsum (fun x ↦
    ((measurable_of_countable _).indicator (measurableSet_singleton x)).aestronglyMeasurable) hne]
  refine tsum_congr fun x ↦ ?_
  rw [integral_indicator (measurableSet_singleton x), integral_singleton,
    Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), smul_eq_mul]

private lemma lintegral_enorm_trajStage_eq [Countable O] [Countable A]
    (M : ObservationMDP O A) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ) :
    ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
        ∂(MDP.trajMeasure M.trans π_hist o) =
      ∑' sa : O × A,
        ((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)) sa *
          ‖M.discount ^ t * M.reward sa.1 sa.2‖ₑ := by
  have hmeas : Measurable (fun sa : O × A ↦ ‖M.discount ^ t * M.reward sa.1 sa.2‖ₑ) :=
    measurable_of_countable _
  rw [← lintegral_map hmeas (measurable_pi_apply t),
    map_eval_trajMeasure_eq_prefixPMF M.trans π_hist o t,
    lintegral_enorm_toMeasure_pmf]

private lemma integral_trajStage_eq [Countable O] [Countable A]
    (M : ObservationMDP O A) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ)
    (ht : ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
      ∂(MDP.trajMeasure M.trans π_hist o) ≠ ∞) :
    ∫ ω, M.discount ^ t * M.reward (ω t).1 (ω t).2
        ∂(MDP.trajMeasure M.trans π_hist o) =
      ∑' sa : O × A,
        (((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)) sa).toReal *
          (M.discount ^ t * M.reward sa.1 sa.2) := by
  have hmeas : Measurable (fun sa : O × A ↦ M.discount ^ t * M.reward sa.1 sa.2) :=
    measurable_of_countable _
  have hmap_norm : ∫⁻ sa : O × A, ‖M.discount ^ t * M.reward sa.1 sa.2‖ₑ
      ∂(((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)).toMeasure) ≠ ∞ := by
    rw [← map_eval_trajMeasure_eq_prefixPMF M.trans π_hist o t,
      lintegral_map (measurable_of_countable _) (measurable_pi_apply t)]
    exact ht
  have hint := integral_map (measurable_pi_apply t).aemeasurable hmeas.aestronglyMeasurable
    (μ := MDP.trajMeasure M.trans π_hist o)
  rw [map_eval_trajMeasure_eq_prefixPMF M.trans π_hist o t] at hint
  rw [← hint, integral_toMeasure_pmf _ _ hmap_norm]

private lemma integral_discountedReturn_eq_tsum_countable [Countable O] [Countable A]
    (M : ObservationMDP O A) (π_hist : MDP.HistoryPolicy O A) (o : O)
    (hsum : M.HasSummableReturn π_hist o) :
    ∫ ω, MDP.discountedReturn M.reward M.discount ω ∂(MDP.trajMeasure M.trans π_hist o) =
      ∑' t : ℕ, ∑' sa : O × A,
        (((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)) sa).toReal *
          (M.discount ^ t * M.reward sa.1 sa.2) := by
  have haes : ∀ t : ℕ,
      AEStronglyMeasurable
        (fun ω : ℕ → O × A ↦ M.discount ^ t * M.reward (ω t).1 (ω t).2)
        (MDP.trajMeasure M.trans π_hist o) := fun t ↦
    (measurable_const.mul ((measurable_of_countable (Function.uncurry M.reward)).comp
      (measurable_pi_apply t))).aestronglyMeasurable
  rw [MDP.discountedReturn_def, integral_tsum haes hsum]
  refine tsum_congr fun t ↦ ?_
  have ht : ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
      ∂(MDP.trajMeasure M.trans π_hist o) ≠ ∞ :=
    ne_top_of_tsum_ne_top hsum t
  exact integral_trajStage_eq M π_hist o t ht

private lemma real_tsum_comm_prod {α β : Type*} (g : α → β → ℝ)
    (hg : Summable (fun p : α × β ↦ g p.1 p.2)) :
    ∑' a : α, ∑' b : β, g a b = ∑' b : β, ∑' a : α, g a b :=
  (Summable.tsum_comm' (f := g) hg
    (fun _a ↦ hg.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))
    (fun _b ↦ hg.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1))).symm

private lemma tsum_pmf_bind_mul_of_tsum_ne_top {α β : Type*}
    (p : PMF α) (q : α → PMF β) (f : β → ℝ)
    (hf : ∑' b : β, ((p.bind q) b) * ‖f b‖ₑ ≠ ∞) :
    Summable (fun ab : α × β ↦ (p ab.1).toReal * (q ab.1 ab.2).toReal * f ab.2) ∧
      ∑' b : β, ((p.bind q) b).toReal * f b =
        ∑' a : α, (p a).toReal * ∑' b : β, (q a b).toReal * f b := by
  have heq : (∑' ab : α × β, p ab.1 * q ab.1 ab.2 * ‖f ab.2‖ₑ) =
      ∑' b : β, ((p.bind q) b) * ‖f b‖ₑ := by
    rw [tsum_prod', tsum_comm]
    refine tsum_congr fun b ↦ ?_
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  have hne_prod : ∑' ab : α × β, p ab.1 * q ab.1 ab.2 * ‖f ab.2‖ₑ ≠ ∞ := heq ▸ hf
  have hsum_norm : Summable (fun ab : α × β ↦
      ‖(p ab.1).toReal * (q ab.1 ab.2).toReal * f ab.2‖) := by
    have htoReal : Summable (fun ab : α × β ↦ (p ab.1 * q ab.1 ab.2 * ‖f ab.2‖ₑ).toReal) :=
      ENNReal.summable_toReal hne_prod
    refine htoReal.congr fun ab ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), norm_mul, norm_mul,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_eq_abs]
  have hsum : Summable (fun ab : α × β ↦ (p ab.1).toReal * (q ab.1 ab.2).toReal * f ab.2) :=
    hsum_norm.of_norm
  refine ⟨hsum, ?_⟩
  have hcoord : ∀ b : β, ((p.bind q) b).toReal * f b =
      ∑' a : α, (p a).toReal * (q a b).toReal * f b := fun b ↦ by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun a ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)), ← tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    rw [ENNReal.toReal_mul]
  simp_rw [hcoord]
  rw [← real_tsum_comm_prod (fun a b ↦ (p a).toReal * (q a b).toReal * f b) hsum]
  refine tsum_congr fun a ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun b ↦ mul_assoc _ _ _

private lemma map_prefixPMF_stationary_eq_bind {O A : Type u}
    (P : O → A → PMF O) (π : MDP.StationaryPolicy O A) (o : O) :
    ∀ t : ℕ, MDP.prefixPMF P π.toHistoryPolicy o (t + 1) =
      (π o).bind fun a ↦ MDP.prefixPMF P (forceFirstAction π a) o (t + 1)
  | 0 => by
    let h₀ : MDP.History O A 0 := o
    have hlhs : MDP.prefixPMF P π.toHistoryPolicy o 1 =
        (π o).bind fun a ↦ (P o a).map fun o' ↦ (h₀, a, o') := by
      rw [MDP.prefixPMF_succ, MDP.prefixPMF_zero]
      refine (PMF.pure_bind h₀ (fun h : MDP.History O A 0 ↦
        (π.toHistoryPolicy 0 h).bind fun a ↦
          (P h.lastState a).map fun o' ↦ (h, a, o'))).trans ?_
      rw [MDP.StationaryPolicy.toHistoryPolicy_apply, MDP.History.lastState_zero]
    have hrhs : ∀ a : A, MDP.prefixPMF P (forceFirstAction π a) o 1 =
        (P o a).map fun o' ↦ (h₀, a, o') := fun a ↦ by
      rw [MDP.prefixPMF_succ, MDP.prefixPMF_zero]
      refine (PMF.pure_bind h₀ (fun h : MDP.History O A 0 ↦
        (forceFirstAction π a 0 h).bind fun a' ↦
          (P h.lastState a').map fun o' ↦ (h, a', o'))).trans ?_
      rw [forceFirstAction_zero, PMF.pure_bind, MDP.History.lastState_zero]
    rw [hlhs]
    exact congrArg (PMF.bind (π o)) (funext fun a ↦ (hrhs a).symm)
  | t + 1 => by
    rw [MDP.prefixPMF_succ, map_prefixPMF_stationary_eq_bind P π o t, PMF.bind_bind]
    refine congrArg (PMF.bind (π o)) (funext fun a ↦ ?_)
    rw [MDP.prefixPMF_succ]
    refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
    rw [forceFirstAction_succ]
    rfl

private lemma map_histStagePair_stationary_eq_bind {O A : Type u}
    (P : O → A → PMF O) (π : MDP.StationaryPolicy O A) (o : O) (t : ℕ) :
    (MDP.prefixPMF P π.toHistoryPolicy o (t + 1)).map (histStagePair t) =
      (π o).bind fun a ↦
        (MDP.prefixPMF P (forceFirstAction π a) o (t + 1)).map (histStagePair t) := by
  rw [map_prefixPMF_stationary_eq_bind, PMF.map_bind]

/-- General countable-space one-step Bellman decomposition for `0 ≤ γ ≤ 1`:
`Q^π(o, a) = R(o, a) + γ ∑'_{o'} P(o' | o, a) V^π(o')`, holding for arbitrary countable
observation and action spaces and any `γ ∈ [0, 1]` whenever `M.HasSummableReturn` holds. -/
theorem ObservationMDP.actionValueFunction_eq_reward_add_discount_tsum [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) (a : A)
    (hsum : M.HasSummableReturn (forceFirstAction π a) o) :
    M.actionValueFunction π o a =
      M.reward o a + M.discount * ∑' o' : O, (M.trans o a o').toReal * M.valueFunction π o' := by
  by_cases hγ₀ : M.discount = 0
  · have hret : ∀ ω : ℕ → O × A,
        MDP.discountedReturn M.reward M.discount ω = M.reward (ω 0).1 (ω 0).2 := fun ω ↦ by
      rw [MDP.discountedReturn_apply, tsum_eq_single 0]
      · simp
      · intro t ht; simp [hγ₀, zero_pow ht]
    simp_rw [M.actionValueFunction_apply, hret, hγ₀, zero_mul, add_zero]
    have h0 : ∫⁻ ω, ‖M.discount ^ 0 * M.reward (ω 0).1 (ω 0).2‖ₑ
        ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) ≠ ∞ :=
      ne_top_of_tsum_ne_top hsum 0
    simp only [pow_zero, one_mul] at h0
    have hint := integral_trajStage_eq M (forceFirstAction π a) o 0 (by simpa using h0)
    simp only [pow_zero, one_mul] at hint
    rw [hint]
    have hp0 : (MDP.prefixPMF M.trans (forceFirstAction π a) o 1).map (histStagePair 0) =
        PMF.pure (o, a) := by
      let h₀ : MDP.History O A 0 := o
      rw [map_histStagePair_prefixPMF_succ, MDP.prefixPMF_zero]
      refine (PMF.pure_bind h₀ (fun h : MDP.History O A 0 ↦
        (forceFirstAction π a 0 h).map fun a' ↦ (h.lastState, a'))).trans ?_
      rw [forceFirstAction_zero, pure_map_eq]
      exact congrArg (fun x ↦ PMF.pure (x, a)) (MDP.History.lastState_zero o)
    rw [hp0, tsum_eq_single (o, a)]
    · simp [PMF.pure_apply]
    · intro sa hsa; simp [PMF.pure_apply, hsa]
  · have hγ_pos : 0 < M.discount := lt_of_le_of_ne M.discount_nonneg (Ne.symm hγ₀)
    have htsum := integral_discountedReturn_eq_tsum_countable M (forceFirstAction π a) o hsum
    rw [M.actionValueFunction_apply, htsum]
    have hsum_raw : ∑' t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
        ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) ≠ ∞ := hsum
    have hsummable_t : Summable fun t : ℕ ↦ ∑' sa : O × A,
        (((MDP.prefixPMF M.trans (forceFirstAction π a) o (t + 1)).map
          (histStagePair t)) sa).toReal * (M.discount ^ t * M.reward sa.1 sa.2) := by
      have hnorm_t : Summable fun t : ℕ ↦ (∑' sa : O × A,
          ((MDP.prefixPMF M.trans (forceFirstAction π a) o (t + 1)).map (histStagePair t)) sa *
            ‖M.discount ^ t * M.reward sa.1 sa.2‖ₑ).toReal := by
        apply ENNReal.summable_toReal
        simpa only [← lintegral_enorm_trajStage_eq] using hsum_raw
      refine hnorm_t.of_norm_bounded fun t ↦ ?_
      rw [Real.norm_eq_abs, ENNReal.tsum_toReal_eq fun sa ↦
        ENNReal.mul_ne_top ((PMF.map _ _).apply_ne_top sa) eNorm_ne_top]
      have hsab : Summable fun sa : O × A ↦
          ‖(((MDP.prefixPMF M.trans (forceFirstAction π a) o (t + 1)).map
            (histStagePair t)) sa).toReal * (M.discount ^ t * M.reward sa.1 sa.2)‖ := by
        have hne_t : ∑' sa : O × A,
            ((MDP.prefixPMF M.trans (forceFirstAction π a) o (t + 1)).map (histStagePair t)) sa *
              ‖M.discount ^ t * M.reward sa.1 sa.2‖ₑ ≠ ∞ := by
          rw [← lintegral_enorm_trajStage_eq]
          exact ne_top_of_tsum_ne_top hsum t
        exact (ENNReal.summable_toReal hne_t).congr fun sa ↦ by
          rw [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
            norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
      refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsab).trans_eq ?_
      refine tsum_congr fun sa ↦ ?_
      rw [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
        norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
    rw [hsummable_t.tsum_eq_zero_add]
    have hzero : ∑' sa : O × A,
        (((MDP.prefixPMF M.trans (forceFirstAction π a) o 1).map (histStagePair 0)) sa).toReal *
          (M.discount ^ 0 * M.reward sa.1 sa.2) = M.reward o a := by
      have hp0 : (MDP.prefixPMF M.trans (forceFirstAction π a) o 1).map (histStagePair 0) =
          PMF.pure (o, a) := by
        let h₀ : MDP.History O A 0 := o
        rw [map_histStagePair_prefixPMF_succ, MDP.prefixPMF_zero]
        refine (PMF.pure_bind h₀ (fun h : MDP.History O A 0 ↦
          (forceFirstAction π a 0 h).map fun a' ↦ (h.lastState, a'))).trans ?_
        rw [forceFirstAction_zero, pure_map_eq]
        exact congrArg (fun x ↦ PMF.pure (x, a)) (MDP.History.lastState_zero o)
      rw [hp0, tsum_eq_single (o, a)]
      · simp [PMF.pure_apply]
      · intro sa hsa; simp [PMF.pure_apply, hsa]
    rw [hzero]
    congr 1
    have hsucc_enn' : ∑' (mo : ℕ × O),
        M.trans o a mo.2 * (ENNReal.ofReal M.discount *
          ∫⁻ ω, ‖M.discount ^ mo.1 * M.reward (ω mo.1).1 (ω mo.1).2‖ₑ
            ∂(MDP.trajMeasure M.trans π.toHistoryPolicy mo.2)) ≠ ∞ := by
      have hsucc_sum : ∑' m : ℕ, ∫⁻ ω, ‖M.discount ^ (m + 1) * M.reward (ω (m + 1)).1
          (ω (m + 1)).2‖ₑ ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) ≠ ∞ := by
        refine ne_top_of_le_ne_top hsum_raw ?_
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        have himg : (∑ m ∈ s, ∫⁻ ω, ‖M.discount ^ (m + 1) * M.reward (ω (m + 1)).1
              (ω (m + 1)).2‖ₑ ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o)) =
            ∑ t ∈ s.image Nat.succ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
              ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
        rw [himg]
        exact sum_le_tsum _
      rw [tsum_prod']
      refine ne_top_of_le_ne_top hsucc_sum (le_of_eq ?_)
      refine tsum_congr fun m ↦ ?_
      have hstage : ∫⁻ ω, ‖M.discount ^ (m + 1) * M.reward (ω (m + 1)).1 (ω (m + 1)).2‖ₑ
          ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) =
          ∑' sa : O × A, ((MDP.prefixPMF M.trans (forceFirstAction π a) o (m + 2)).map
            (histStagePair (m + 1))) sa *
              (ENNReal.ofReal M.discount * ‖M.discount ^ m * M.reward sa.1 sa.2‖ₑ) := by
        have hstep := lintegral_enorm_trajStage_eq M (forceFirstAction π a) o (m + 1)
        refine hstep.trans (tsum_congr fun sa ↦ ?_)
        rw [pow_succ', mul_assoc, eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos hγ_pos]
      rw [hstage, map_histStagePair_forceFirstAction_succ]
      simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun o' ↦ ?_
      have hrew : (∑' sa : O × A, M.trans o a o' *
          ((MDP.prefixPMF M.trans π.toHistoryPolicy o' (m + 1)).map (histStagePair m)) sa *
          (ENNReal.ofReal M.discount * ‖M.discount ^ m * M.reward sa.1 sa.2‖ₑ)) =
          ∑' sa : O × A, (M.trans o a o' * ENNReal.ofReal M.discount) *
            (((MDP.prefixPMF M.trans π.toHistoryPolicy o' (m + 1)).map (histStagePair m)) sa *
              ‖M.discount ^ m * M.reward sa.1 sa.2‖ₑ) := tsum_congr fun _ ↦ by ring
      rw [hrew, ENNReal.tsum_mul_left, mul_assoc, ← lintegral_enorm_trajStage_eq]
    have hhasSum_all : ∀ o' : O, M.trans o a o' ≠ 0 →
        M.HasSummableReturn π.toHistoryPolicy o' := by
      intro o' ho'
      have hcol : ∑' m : ℕ, M.trans o a o' * (ENNReal.ofReal M.discount *
          ∫⁻ ω, ‖M.discount ^ m * M.reward (ω m).1 (ω m).2‖ₑ
            ∂(MDP.trajMeasure M.trans π.toHistoryPolicy o')) ≠ ∞ := by
        have hcomm : ∑' (o'' : O) (m : ℕ),
            M.trans o a o'' * (ENNReal.ofReal M.discount *
              ∫⁻ ω, ‖M.discount ^ m * M.reward (ω m).1 (ω m).2‖ₑ
                ∂(MDP.trajMeasure M.trans π.toHistoryPolicy o'')) ≠ ∞ := by
          have htmp := hsucc_enn'
          rw [tsum_prod', tsum_comm] at htmp
          exact htmp
        exact ne_top_of_tsum_ne_top hcomm o'
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at hcol
      have hdisc_ne : ENNReal.ofReal M.discount ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using hγ_pos
      have hprod_ne : M.trans o a o' * ENNReal.ofReal M.discount ≠ 0 :=
        mul_ne_zero ho' hdisc_ne
      by_contra hinf
      rw [ObservationMDP.HasSummableReturn, not_not] at hinf
      rw [← mul_assoc, hinf, ENNReal.mul_top hprod_ne] at hcol
      exact hcol rfl
    have hterm_eq : ∀ m : ℕ,
        ∑' sa : O × A, (((MDP.prefixPMF M.trans (forceFirstAction π a) o (m + 2)).map
            (histStagePair (m + 1))) sa).toReal * (M.discount ^ (m + 1) * M.reward sa.1 sa.2) =
          M.discount * ∑' o' : O, (M.trans o a o').toReal *
            ∑' sa : O × A, (((MDP.prefixPMF M.trans π.toHistoryPolicy o' (m + 1)).map
              (histStagePair m)) sa).toReal * (M.discount ^ m * M.reward sa.1 sa.2) := by
      intro m
      rw [map_histStagePair_forceFirstAction_succ]
      have hf_ne : ∑' sa : O × A, ((M.trans o a).bind fun o' ↦
          (MDP.prefixPMF M.trans π.toHistoryPolicy o' (m + 1)).map (histStagePair m)) sa *
            ‖M.discount ^ (m + 1) * M.reward sa.1 sa.2‖ₑ ≠ ∞ := by
        rw [← map_histStagePair_forceFirstAction_succ, ← lintegral_enorm_trajStage_eq]
        exact ne_top_of_tsum_ne_top hsum (m + 1)
      have hbind := (tsum_pmf_bind_mul_of_tsum_ne_top (M.trans o a)
        (fun o' ↦ (MDP.prefixPMF M.trans π.toHistoryPolicy o' (m + 1)).map (histStagePair m))
        (fun sa ↦ M.discount ^ (m + 1) * M.reward sa.1 sa.2) hf_ne).2
      rw [hbind, ← tsum_mul_left]
      refine tsum_congr fun o' ↦ ?_
      rw [← mul_assoc, mul_comm M.discount (M.trans o a o').toReal, mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun sa ↦ ?_
      rw [pow_succ']; ring
    simp_rw [hterm_eq]
    have hsummable_mo : Summable fun mo : ℕ × O ↦
        (M.trans o a mo.2).toReal *
          ∑' sa : O × A, (((MDP.prefixPMF M.trans π.toHistoryPolicy mo.2 (mo.1 + 1)).map
            (histStagePair mo.1)) sa).toReal * (M.discount ^ mo.1 * M.reward sa.1 sa.2) := by
      have hnorm_mo : Summable fun mo : ℕ × O ↦
          (M.trans o a mo.2 *
            ∫⁻ ω, ‖M.discount ^ mo.1 * M.reward (ω mo.1).1 (ω mo.1).2‖ₑ
              ∂(MDP.trajMeasure M.trans π.toHistoryPolicy mo.2)).toReal := by
        apply ENNReal.summable_toReal
        have hcomm := hsucc_enn'
        have hmul_eq : (∑' mo : ℕ × O, M.trans o a mo.2 *
            (ENNReal.ofReal M.discount *
              ∫⁻ ω, ‖M.discount ^ mo.1 * M.reward (ω mo.1).1 (ω mo.1).2‖ₑ
                ∂(MDP.trajMeasure M.trans π.toHistoryPolicy mo.2))) =
            ENNReal.ofReal M.discount * ∑' mo : ℕ × O, M.trans o a mo.2 *
              ∫⁻ ω, ‖M.discount ^ mo.1 * M.reward (ω mo.1).1 (ω mo.1).2‖ₑ
                ∂(MDP.trajMeasure M.trans π.toHistoryPolicy mo.2) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ ↦ mul_left_comm _ _ _
        rw [hmul_eq] at hcomm
        have hdisc_ne : ENNReal.ofReal M.discount ≠ 0 := by
          simpa [ENNReal.ofReal_eq_zero] using hγ_pos
        by_contra htop
        rw [htop, ENNReal.mul_top hdisc_ne] at hcomm
        exact hcomm rfl
      refine hnorm_mo.of_norm_bounded fun mo ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases ho' : M.trans o a mo.2 = 0
      · simp [ho']
      · rw [lintegral_enorm_trajStage_eq]
        have hne_tail : ∑' sa : O × A,
            ((MDP.prefixPMF M.trans π.toHistoryPolicy mo.2 (mo.1 + 1)).map
              (histStagePair mo.1)) sa * ‖M.discount ^ mo.1 * M.reward sa.1 sa.2‖ₑ ≠ ∞ := by
          rw [← lintegral_enorm_trajStage_eq]
          exact ne_top_of_tsum_ne_top (hhasSum_all mo.2 ho') mo.1
        have hsab : Summable fun sa : O × A ↦
            ‖(((MDP.prefixPMF M.trans π.toHistoryPolicy mo.2 (mo.1 + 1)).map
              (histStagePair mo.1)) sa).toReal * (M.discount ^ mo.1 * M.reward sa.1 sa.2)‖ :=
          (ENNReal.summable_toReal hne_tail).congr fun sa ↦ by
            rw [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
              norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
        have hle_abs : |∑' sa : O × A,
              (((MDP.prefixPMF M.trans π.toHistoryPolicy mo.2 (mo.1 + 1)).map
                (histStagePair mo.1)) sa).toReal * (M.discount ^ mo.1 * M.reward sa.1 sa.2)| ≤
            (∑' sa : O × A,
              ((MDP.prefixPMF M.trans π.toHistoryPolicy mo.2 (mo.1 + 1)).map
                (histStagePair mo.1)) sa * ‖M.discount ^ mo.1 * M.reward sa.1 sa.2‖ₑ).toReal := by
          refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsab).trans_eq ?_
          rw [ENNReal.tsum_toReal_eq fun sa ↦
            ENNReal.mul_ne_top ((PMF.map _ _).apply_ne_top sa) eNorm_ne_top]
          refine tsum_congr fun sa ↦ ?_
          rw [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
            norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
        rw [ENNReal.toReal_mul]
        exact mul_le_mul_of_nonneg_left hle_abs ENNReal.toReal_nonneg
    rw [tsum_mul_left]
    congr 1
    rw [real_tsum_comm_prod (fun m o' ↦
      (M.trans o a o').toReal *
        ∑' sa : O × A, (((MDP.prefixPMF M.trans π.toHistoryPolicy o' (m + 1)).map
          (histStagePair m)) sa).toReal * (M.discount ^ m * M.reward sa.1 sa.2)) hsummable_mo]
    refine tsum_congr fun o' ↦ ?_
    by_cases ho' : M.trans o a o' = 0
    · simp [ho']
    · rw [tsum_mul_left, M.valueFunction_apply,
        integral_discountedReturn_eq_tsum_countable M π.toHistoryPolicy o' (hhasSum_all o' ho')]

/-- General countable-space action-averaging relation for `0 ≤ γ ≤ 1`:
`V^π(o) = ∑'_a π(a | o) Q^π(o, a)`, holding for arbitrary countable observation and action
spaces and any `γ ∈ [0, 1]` whenever `M.HasSummableReturn π.toHistoryPolicy o` holds. -/
theorem ObservationMDP.valueFunction_eq_tsum_actionValueFunction [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O)
    (hsum : M.HasSummableReturn π.toHistoryPolicy o) :
    M.valueFunction π o = ∑' a : A, (π o a).toReal * M.actionValueFunction π o a := by
  have htsum := integral_discountedReturn_eq_tsum_countable M π.toHistoryPolicy o hsum
  rw [M.valueFunction_apply, htsum]
  have heq_enn : ∑' (ta : ℕ × A),
      π o ta.2 * ∫⁻ ω, ‖M.discount ^ ta.1 * M.reward (ω ta.1).1 (ω ta.1).2‖ₑ
        ∂(MDP.trajMeasure M.trans (forceFirstAction π ta.2) o) ≠ ∞ := by
    rw [tsum_prod']
    refine ne_top_of_le_ne_top hsum (le_of_eq ?_)
    refine tsum_congr fun t ↦ ?_
    rw [lintegral_enorm_trajStage_eq, map_histStagePair_stationary_eq_bind]
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [lintegral_enorm_trajStage_eq, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ ↦ (mul_assoc _ _ _).symm
  have hhasSum_act : ∀ a : A, π o a ≠ 0 → M.HasSummableReturn (forceFirstAction π a) o := by
    intro a ha
    have hcol : ∑' t : ℕ, π o a *
        ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
          ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) ≠ ∞ := by
      have hcomm : ∑' (a' : A) (t : ℕ), π o a' *
          ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
            ∂(MDP.trajMeasure M.trans (forceFirstAction π a') o) ≠ ∞ := by
        have htmp := heq_enn
        rw [tsum_prod', tsum_comm] at htmp
        exact htmp
      exact ne_top_of_tsum_ne_top hcomm a
    rw [ENNReal.tsum_mul_left] at hcol
    by_contra hinf
    rw [ObservationMDP.HasSummableReturn, not_not] at hinf
    rw [hinf, ENNReal.mul_top ha] at hcol
    exact hcol rfl
  have hterm_eq : ∀ t : ℕ,
      ∑' sa : O × A, (((MDP.prefixPMF M.trans π.toHistoryPolicy o (t + 1)).map
          (histStagePair t)) sa).toReal * (M.discount ^ t * M.reward sa.1 sa.2) =
        ∑' a : A, (π o a).toReal * ∑' sa : O × A,
          (((MDP.prefixPMF M.trans (forceFirstAction π a) o (t + 1)).map
            (histStagePair t)) sa).toReal * (M.discount ^ t * M.reward sa.1 sa.2) := fun t ↦ by
    rw [map_histStagePair_stationary_eq_bind]
    have hf_ne : ∑' sa : O × A, ((π o).bind fun a ↦
        (MDP.prefixPMF M.trans (forceFirstAction π a) o (t + 1)).map (histStagePair t)) sa *
          ‖M.discount ^ t * M.reward sa.1 sa.2‖ₑ ≠ ∞ := by
      rw [← map_histStagePair_stationary_eq_bind, ← lintegral_enorm_trajStage_eq]
      exact ne_top_of_tsum_ne_top hsum t
    exact (tsum_pmf_bind_mul_of_tsum_ne_top (π o)
      (fun a ↦ (MDP.prefixPMF M.trans (forceFirstAction π a) o (t + 1)).map (histStagePair t))
      (fun sa ↦ M.discount ^ t * M.reward sa.1 sa.2) hf_ne).2
  simp_rw [hterm_eq]
  have hsummable_ta : Summable fun ta : ℕ × A ↦
      (π o ta.2).toReal * ∑' sa : O × A,
        (((MDP.prefixPMF M.trans (forceFirstAction π ta.2) o (ta.1 + 1)).map
          (histStagePair ta.1)) sa).toReal * (M.discount ^ ta.1 * M.reward sa.1 sa.2) := by
    have hnorm_ta : Summable fun ta : ℕ × A ↦
        (π o ta.2 * ∫⁻ ω, ‖M.discount ^ ta.1 * M.reward (ω ta.1).1 (ω ta.1).2‖ₑ
          ∂(MDP.trajMeasure M.trans (forceFirstAction π ta.2) o)).toReal :=
      ENNReal.summable_toReal heq_enn
    refine hnorm_ta.of_norm_bounded fun ta ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases ha : π o ta.2 = 0
    · simp [ha]
    · rw [lintegral_enorm_trajStage_eq]
      have hne_tail : ∑' sa : O × A,
          ((MDP.prefixPMF M.trans (forceFirstAction π ta.2) o (ta.1 + 1)).map
            (histStagePair ta.1)) sa * ‖M.discount ^ ta.1 * M.reward sa.1 sa.2‖ₑ ≠ ∞ := by
        rw [← lintegral_enorm_trajStage_eq]
        exact ne_top_of_tsum_ne_top (hhasSum_act ta.2 ha) ta.1
      have hsab : Summable fun sa : O × A ↦
          ‖(((MDP.prefixPMF M.trans (forceFirstAction π ta.2) o (ta.1 + 1)).map
            (histStagePair ta.1)) sa).toReal * (M.discount ^ ta.1 * M.reward sa.1 sa.2)‖ :=
        (ENNReal.summable_toReal hne_tail).congr fun sa ↦ by
          rw [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
            norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
      have hle_abs : |∑' sa : O × A,
            (((MDP.prefixPMF M.trans (forceFirstAction π ta.2) o (ta.1 + 1)).map
              (histStagePair ta.1)) sa).toReal * (M.discount ^ ta.1 * M.reward sa.1 sa.2)| ≤
          (∑' sa : O × A,
            ((MDP.prefixPMF M.trans (forceFirstAction π ta.2) o (ta.1 + 1)).map
              (histStagePair ta.1)) sa * ‖M.discount ^ ta.1 * M.reward sa.1 sa.2‖ₑ).toReal := by
        refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsab).trans_eq ?_
        rw [ENNReal.tsum_toReal_eq fun sa ↦
          ENNReal.mul_ne_top ((PMF.map _ _).apply_ne_top sa) eNorm_ne_top]
        refine tsum_congr fun sa ↦ ?_
        rw [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
          norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
      rw [ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left hle_abs ENNReal.toReal_nonneg
  rw [real_tsum_comm_prod (fun t a ↦
    (π o a).toReal * ∑' sa : O × A,
      (((MDP.prefixPMF M.trans (forceFirstAction π a) o (t + 1)).map
        (histStagePair t)) sa).toReal * (M.discount ^ t * M.reward sa.1 sa.2)) hsummable_ta]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : π o a = 0
  · simp [ha]
  · rw [tsum_mul_left, M.actionValueFunction_apply,
      integral_discountedReturn_eq_tsum_countable M (forceFirstAction π a) o (hhasSum_act a ha)]

/-- Necessity witness for `HasSummableReturn` / `γ < 1` in Eqs. (1)–(2): on the one-state MDP
with `γ = 1` and constant negative reward `R = -1`, the infinite-horizon series diverges (so
Lean's real `tsum` evaluates `V^π = Q^π = 0`), violating the unguarded Bellman identity
`Q^π(o, a) = R(o, a) + γ ∑_{o'} P(o' | o, a) V^π(o')` (`0 ≠ -1`). -/
theorem counterexample_unbounded_gamma_one_bellman_ne :
    let M : ObservationMDP Unit Unit :=
      { trans := fun _ _ ↦ PMF.pure ()
        reward := fun _ _ ↦ -1
        discount := 1
        discount_nonneg := zero_le_one
        discount_le_one := le_rfl }
    let π : MDP.StationaryPolicy Unit Unit := fun _ ↦ PMF.pure ()
    M.actionValueFunction π () () ≠
      M.reward () () + M.discount *
        ∑ o' : Unit, (M.trans () () o').toReal * M.valueFunction π o' := by
  intro M π
  have hns : ¬ Summable (fun _ : ℕ ↦ (-1 : ℝ)) := fun h ↦ by
    have h0 := tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds
    norm_num at h0
  have hret : ∀ ω : ℕ → Unit × Unit, MDP.discountedReturn M.reward M.discount ω = 0 := fun ω ↦ by
    rw [MDP.discountedReturn_apply]
    simp only [M, one_pow, one_mul]
    exact tsum_eq_zero_of_not_summable hns
  have hV : M.valueFunction π () = 0 := by
    simp_rw [ObservationMDP.valueFunction_apply, hret]
    simp
  have hQ : M.actionValueFunction π () () = 0 := by
    simp_rw [ObservationMDP.actionValueFunction_apply, hret]
    simp
  have hsum_u : (∑ o' : Unit, (M.trans () () o').toReal * M.valueFunction π o') =
      (M.trans () () ()).toReal * M.valueFunction π () := Fintype.sum_unique _
  rw [hQ, hsum_u, hV]
  simp [M]

/-- Non-vacuity witness at `γ = 1` for Eqs. (1)–(2): on the two-state, two-action absorbing MDP
(`false → true` with action-dependent rewards `-1` / `-2`, absorbing `true → true` with reward `0`,
uniform stochastic policy `π`, and `γ = 1`), `HasSummableReturn` holds unconditionally,
`V^π(false) = -3 / 2`, and both countable Bellman equations hold at `γ = 1`. -/
theorem exists_gamma_one_bellman_witness :
    let M : ObservationMDP Bool Bool :=
      { trans := fun _ _ ↦ PMF.pure true
        reward := fun o a ↦ if o then 0 else if a then -2 else -1
        discount := 1
        discount_nonneg := zero_le_one
        discount_le_one := le_rfl }
    let coin : PMF Bool :=
      ⟨fun _ ↦ (2 : ℝ≥0∞)⁻¹, by
        convert hasSum_fintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
        rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]⟩
    let π : MDP.StationaryPolicy Bool Bool := fun _ ↦ coin
    M.HasSummableReturn π.toHistoryPolicy false ∧
      M.HasSummableReturn (forceFirstAction π false) false ∧
      M.actionValueFunction π false false =
        M.reward false false + M.discount *
          ∑' o' : Bool, (M.trans false false o').toReal * M.valueFunction π o' ∧
      M.valueFunction π false =
        ∑' a : Bool, (π false a).toReal * M.actionValueFunction π false a ∧
      M.valueFunction π false = -(3 / 2 : ℝ) := by
  intro M coin π
  have hlast_true : ∀ (π_hist : MDP.HistoryPolicy Bool Bool) (o : Bool) (n : ℕ),
      (MDP.prefixPMF M.trans π_hist o (n + 1)).map MDP.History.lastState = PMF.pure true := by
    intro π_hist o n
    rw [map_lastState_prefixPMF_succ]
    simp [M]
  have hsucc_false : ∀ (π_hist : MDP.HistoryPolicy Bool Bool) (o : Bool) (n : ℕ) (a : Bool),
      ((MDP.prefixPMF M.trans π_hist o (n + 2)).map (histStagePair (n + 1))) (false, a) = 0 := by
    intro π_hist o n a
    rw [map_histStagePair_prefixPMF_succ, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun h ↦ ?_
    by_cases hlast : h.lastState = false
    · have hmap := congrArg (fun p : PMF Bool ↦ p false) (hlast_true π_hist o n)
      rw [PMF.map_apply, PMF.pure_apply] at hmap
      simp only [Bool.false_eq_true, ↓reduceIte] at hmap
      have hle : (MDP.prefixPMF M.trans π_hist o (n + 1)) h ≤
          ∑' h' : MDP.History Bool Bool (n + 1),
            if false = h'.lastState then (MDP.prefixPMF M.trans π_hist o (n + 1)) h' else 0 := by
        convert le_tsum
          (fun h' : MDP.History Bool Bool (n + 1) ↦
            @ite ℝ≥0∞ (false = h'.lastState) (Classical.propDecidable _)
              ((MDP.prefixPMF M.trans π_hist o (n + 1)) h') 0) h
        simp [hlast]
      have hzero : (MDP.prefixPMF M.trans π_hist o (n + 1)) h = 0 := by
        refine le_zero_iff.mp (hle.trans_eq ?_)
        convert hmap
      rw [hzero, zero_mul]
    · simp [PMF.map_apply, hlast]
  have hstage_zero_stat :
      (MDP.prefixPMF M.trans π.toHistoryPolicy false 1).map (histStagePair 0) =
        coin.map fun a ↦ (false, a) := by
    let h₀ : MDP.History Bool Bool 0 := false
    rw [map_histStagePair_prefixPMF_succ, MDP.prefixPMF_zero]
    refine (PMF.pure_bind h₀ (fun h : MDP.History Bool Bool 0 ↦
      (π.toHistoryPolicy 0 h).map fun a ↦ (h.lastState, a))).trans ?_
    rw [MDP.StationaryPolicy.toHistoryPolicy_apply, MDP.History.lastState_zero]
  have hhasSum : ∀ (π_hist : MDP.HistoryPolicy Bool Bool) (o : Bool),
      M.HasSummableReturn π_hist o := by
    intro π_hist o
    rw [ObservationMDP.hasSummableReturn_def]
    have hterm : ∀ t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
        ∂(MDP.trajMeasure M.trans π_hist o) ≤ if t = 0 then 2 else 0 := fun t ↦ by
      rw [lintegral_enorm_trajStage_eq]
      cases t with
      | zero =>
        simp only [↓reduceIte, pow_zero, one_mul]
        have hle_pt : ∀ sa : Bool × Bool, ‖M.reward sa.1 sa.2‖ₑ ≤ 2 := fun ⟨b, a⟩ ↦ by
          cases b <;> cases a <;> simp [M, Real.eNorm_eq_ofReal_abs]
        calc
          ∑' sa : Bool × Bool,
              ((MDP.prefixPMF M.trans π_hist o 1).map (histStagePair 0)) sa *
                ‖M.reward sa.1 sa.2‖ₑ
              ≤ ∑' sa : Bool × Bool,
                  ((MDP.prefixPMF M.trans π_hist o 1).map (histStagePair 0)) sa * 2 :=
                tsum_le_tsum fun sa ↦ mul_le_mul_right (hle_pt sa) _
          _ = 2 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      | succ n =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_zero_iff]
        refine tsum_eq_zero_iff.mpr fun ⟨b, a⟩ ↦ ?_
        cases b
        · rw [hsucc_false π_hist o n a, zero_mul]
        · simp [M]
    have hsum_le : (∑' t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ
        ∂(MDP.trajMeasure M.trans π_hist o)) ≤ 2 := by
      refine (tsum_le_tsum hterm).trans_eq ?_
      exact tsum_eq_single 0 (fun t ht ↦ by simp [ht])
    exact ne_top_of_le_ne_top (by norm_num) hsum_le
  have hV_false : M.valueFunction π false = -(3 / 2 : ℝ) := by
    rw [M.valueFunction_apply,
      integral_discountedReturn_eq_tsum_countable M π.toHistoryPolicy false (hhasSum _ _)]
    have hterm : ∀ t : ℕ, ∑' sa : Bool × Bool,
        (((MDP.prefixPMF M.trans π.toHistoryPolicy false (t + 1)).map
          (histStagePair t)) sa).toReal * (M.discount ^ t * M.reward sa.1 sa.2) =
        if t = 0 then -(3 / 2 : ℝ) else 0 := fun t ↦ by
      cases t with
      | zero =>
        rw [hstage_zero_stat, tsum_fintype, Fintype.sum_prod_type]
        simp only [↓reduceIte, pow_zero, one_mul]
        have hfalse_f : (coin.map fun a ↦ (false, a)) (false, false) = (2 : ℝ≥0∞)⁻¹ := by
          rw [PMF.map_apply, tsum_eq_single false (fun b hb ↦ by simp [hb.symm])]
          simp; rfl
        have hfalse_t : (coin.map fun a ↦ (false, a)) (false, true) = (2 : ℝ≥0∞)⁻¹ := by
          rw [PMF.map_apply, tsum_eq_single true (fun b hb ↦ by simp [hb.symm])]
          simp; rfl
        have htrue_zero : ∀ a : Bool, (coin.map fun x ↦ (false, x)) (true, a) = 0 := fun a ↦ by
          rw [PMF.map_apply]
          simp
        simp only [Fintype.sum_bool, M, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
          hfalse_f, hfalse_t, htrue_zero, ENNReal.toReal_zero]
        norm_num
      | succ n =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [tsum_fintype]
        refine Finset.sum_eq_zero fun ⟨b, a⟩ _ ↦ ?_
        cases b
        · rw [hsucc_false π.toHistoryPolicy false n a, ENNReal.toReal_zero, zero_mul]
        · simp [M]
    simp_rw [hterm]
    exact tsum_eq_single 0 (fun t ht ↦ by simp [ht])
  exact ⟨hhasSum _ _, hhasSum _ _,
    M.actionValueFunction_eq_reward_add_discount_tsum π false false (hhasSum _ _),
    M.valueFunction_eq_tsum_actionValueFunction π false (hhasSum _ _),
    hV_false⟩

end CountableBellman

end Papers.arxiv_2504_19933
